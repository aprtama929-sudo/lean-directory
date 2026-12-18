import FoundraSpendQuota

open LeanSVM LeanSVM.Verify Foundra.SpendQuota

/-- Frame property for both success and failure outcomes. -/
private def Frame {α : Type} (R : UInt64 → Prop) (m : SolanaM α) : Prop :=
  ∀ s t, (∃ a, m s = .ok a t) ∨ (∃ c, m s = .err c t) → memEqOutside t.mem s.mem R

/-- Pure computation: state unchanged on both success and failure. -/
private def Pure' {α : Type} (m : SolanaM α) : Prop :=
  ∀ s t, (∃ a, m s = .ok a t) ∨ (∃ c, m s = .err c t) → t = s

private theorem Pure'.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : Pure' m) (hf : ∀ a, Pure' (f a)) : Pure' (m >>= f) := by
  intro s t h
  cases hm_eq : m s with
  | err c s1 =>
    have ht : t = s1 := by
      rcases h with ⟨a, h⟩ | ⟨c', h⟩ <;> simp [Bind.bind, SolanaM.bind, hm_eq] at h
      exact h.2.symm
    rw [ht]
    exact hm s s1 (Or.inr ⟨c, hm_eq⟩)
  | ok a s1 =>
    have hs1 : s1 = s := hm s s1 (Or.inl ⟨a, hm_eq⟩)
    have h' : (∃ b, f a s1 = .ok b t) ∨ (∃ c, f a s1 = .err c t) := by
      rcases h with ⟨b, h⟩ | ⟨c, h⟩
      · exact Or.inl ⟨b, by simpa [Bind.bind, SolanaM.bind, hm_eq] using h⟩
      · exact Or.inr ⟨c, by simpa [Bind.bind, SolanaM.bind, hm_eq] using h⟩
    rw [hf a s1 t h', hs1]

private theorem Pure'.pure {α : Type} (a : α) : Pure' (Pure.pure a : SolanaM α) := by
  intro s t h
  rcases h with ⟨b, h⟩ | ⟨c, h⟩ <;> simp [Pure.pure, SolanaM.pure] at h
  exact h.2.symm

private theorem Pure'.solanaPure {α : Type} (a : α) : Pure' (SolanaM.pure a) := by
  intro s t h
  rcases h with ⟨b, h⟩ | ⟨c, h⟩ <;> simp [SolanaM.pure] at h
  exact h.2.symm

private theorem Pure'.fail {α : Type} (code : UInt64) : Pure' (SolanaM.fail code : SolanaM α) := by
  intro s t h
  rcases h with ⟨b, h⟩ | ⟨c, h⟩ <;> simp [SolanaM.fail] at h
  exact h.2.symm

private theorem Pure'.require (cond : Bool) (code : UInt64) :
    Pure' (SolanaM.require cond code) := by
  unfold SolanaM.require
  cases cond
  · exact Pure'.fail code
  · exact Pure'.solanaPure ()

private theorem Pure'.ite {α : Type} (c : Prop) [Decidable c] {t e : SolanaM α}
    (ht : Pure' t) (he : Pure' e) : Pure' (if c then t else e) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]
  · exact ht
  · exact he

private theorem Pure'.cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : Pure' t) (he : Pure' e) : Pure' (if b then t else e) := by
  cases b
  · exact he
  · exact ht

private theorem Pure'.rawLoadU8 (ptr : Ptr) : Pure' (rawLoadU8 ptr) := by
  intro s t h
  rcases h with ⟨b, h⟩ | ⟨c, h⟩ <;> simp [LeanSVM.rawLoadU8] at h
  exact h.2.symm

private theorem Pure'.rawLoadU64 (ptr : Ptr) : Pure' (rawLoadU64 ptr) := by
  intro s t h
  rcases h with ⟨b, h⟩ | ⟨c, h⟩ <;> simp [LeanSVM.rawLoadU64] at h
  exact h.2.symm

private theorem Pure'.loadU64 (ptr off : UInt64) : Pure' (loadU64 ptr off) :=
  Pure'.rawLoadU64 _

private theorem Pure'.numAccounts (input : Ptr) : Pure' (Input.numAccounts input) :=
  Pure'.rawLoadU64 _

private theorem Pure'.dataLen (acc : AccountView) : Pure' (AccountView.dataLen acc) :=
  Pure'.rawLoadU64 _

private theorem Pure'.readDataU64 (acc : AccountView) (off : UInt64) :
    Pure' (AccountView.readDataU64 acc off) :=
  Pure'.rawLoadU64 _

private theorem Pure'.isSigner (acc : AccountView) : Pure' (AccountView.isSigner acc) := by
  unfold AccountView.isSigner
  exact Pure'.bind (Pure'.rawLoadU8 _) fun _ => Pure'.pure _

private theorem Pure'.isWritable (acc : AccountView) : Pure' (AccountView.isWritable acc) := by
  unfold AccountView.isWritable
  exact Pure'.bind (Pure'.rawLoadU8 _) fun _ => Pure'.pure _

private theorem Pure'.requireSigner (acc : AccountView) (err : UInt64) :
    Pure' (AccountView.requireSigner acc err) := by
  unfold AccountView.requireSigner
  exact Pure'.bind (Pure'.isSigner acc) fun _ => Pure'.require _ _

private theorem Pure'.requireWritable (acc : AccountView) (err : UInt64) :
    Pure' (AccountView.requireWritable acc err) := by
  unfold AccountView.requireWritable
  exact Pure'.bind (Pure'.isWritable acc) fun _ => Pure'.require _ _

private theorem Pure'.requireNonDup (acc : AccountView) (err : UInt64) :
    Pure' (AccountView.requireNonDup acc err) := by
  unfold AccountView.requireNonDup
  exact Pure'.bind (Pure'.rawLoadU8 _) fun _ => Pure'.require _ _

private theorem Pure'.pubkeyEq (p1 p2 : Ptr) : Pure' (pubkeyEq p1 p2) := by
  unfold LeanSVM.pubkeyEq
  refine Pure'.bind (Pure'.rawLoadU64 _) fun _ =>
    Pure'.bind (Pure'.rawLoadU64 _) fun _ =>
    Pure'.cond _ (Pure'.pure _) ?_
  refine Pure'.bind (Pure'.rawLoadU64 _) fun _ =>
    Pure'.bind (Pure'.rawLoadU64 _) fun _ =>
    Pure'.cond _ (Pure'.pure _) ?_
  refine Pure'.bind (Pure'.rawLoadU64 _) fun _ =>
    Pure'.bind (Pure'.rawLoadU64 _) fun _ =>
    Pure'.cond _ (Pure'.pure _) ?_
  exact Pure'.bind (Pure'.rawLoadU64 _) fun _ =>
    Pure'.bind (Pure'.rawLoadU64 _) fun _ => Pure'.pure _

private theorem Pure'.requireKeyEq (p1 p2 : Ptr) (err : UInt64) :
    Pure' (requireKeyEq p1 p2 err) := by
  unfold LeanSVM.requireKeyEq
  exact Pure'.bind (Pure'.pubkeyEq p1 p2) fun _ => Pure'.require _ _

private theorem Pure'.nextCursor (acc : AccountView) :
    Pure' (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  refine Pure'.bind (Pure'.rawLoadU8 _) fun _ =>
    Pure'.cond _ ?_ (Pure'.pure _)
  exact Pure'.bind (Pure'.rawLoadU64 _) fun _ => Pure'.pure _

private theorem Pure'.skipAccounts (cursor : Ptr) (rem : UInt64) :
    Pure' (Input.skipAccounts cursor rem) := by
  suffices h : ∀ n : Nat, ∀ (cursor : Ptr) (rem : UInt64), rem.toNat = n →
      Pure' (Input.skipAccounts cursor rem) from h rem.toNat cursor rem rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro cursor rem hrem
    unfold Input.skipAccounts
    by_cases h0 : rem = 0
    · simp only [h0, ↓reduceDIte]
      exact Pure'.pure _
    · simp only [h0, ↓reduceDIte]
      refine Pure'.bind (Pure'.nextCursor cursor) fun next => ?_
      apply ih (rem - 1).toNat _ next (rem - 1) rfl
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hpos : 0 < rem.toNat := by
        rcases Nat.eq_zero_or_pos rem.toNat with hz | hp
        · exact absurd (UInt64.toNat_inj.mp (by rw [hz]; rfl)) h0
        · exact hp
      have hsub : (rem - 1).toNat = rem.toNat - 1 := by
        rw [u64_sub_toNat_noWrap (by omega), show (1 : UInt64).toNat = 1 from rfl]
      omega

private theorem Pure'.parse2 (input : Ptr) : Pure' (Input.parse2 input) := by
  unfold Input.parse2
  refine Pure'.bind (Pure'.numAccounts input) fun _ =>
    Pure'.bind (Pure'.require _ _) fun _ =>
    Pure'.bind (Pure'.nextCursor _) fun _ =>
    Pure'.bind (Pure'.nextCursor _) fun _ =>
    Pure'.bind (Pure'.skipAccounts _ _) fun _ =>
    Pure'.bind (Pure'.rawLoadU64 _) fun _ => Pure'.pure _

private theorem Pure'.reserve (budget perRequest reserved expected sequence amount : UInt64) :
    Pure' (reserve budget perRequest reserved expected sequence amount) := by
  unfold Foundra.SpendQuota.reserve
  refine Pure'.ite _ (Pure'.fail _) ?_
  refine Pure'.ite _ (Pure'.fail _) ?_
  refine Pure'.ite _ (Pure'.fail _) ?_
  exact Pure'.ite _ (Pure'.fail _) (Pure'.solanaPure _)

private theorem Frame.of_pure' {α : Type} (R : UInt64 → Prop) {m : SolanaM α}
    (hp : Pure' m) : Frame R m := by
  intro s t h x _
  rw [hp s t h]

private theorem Frame.bind {α β : Type} {R : UInt64 → Prop} {m : SolanaM α}
    {f : α → SolanaM β} (hm : Frame R m) (hf : ∀ a, Frame R (f a)) :
    Frame R (m >>= f) := by
  intro s t h x hx
  cases hm_eq : m s with
  | err c s1 =>
    have ht : t = s1 := by
      rcases h with ⟨a, h⟩ | ⟨c', h⟩ <;> simp [Bind.bind, SolanaM.bind, hm_eq] at h
      exact h.2.symm
    rw [ht]
    exact hm s s1 (Or.inr ⟨c, hm_eq⟩) x hx
  | ok a s1 =>
    have h' : (∃ b, f a s1 = .ok b t) ∨ (∃ c, f a s1 = .err c t) := by
      rcases h with ⟨b, h⟩ | ⟨c, h⟩
      · exact Or.inl ⟨b, by simpa [Bind.bind, SolanaM.bind, hm_eq] using h⟩
      · exact Or.inr ⟨c, by simpa [Bind.bind, SolanaM.bind, hm_eq] using h⟩
    exact (hf a s1 t h' x hx).trans (hm s s1 (Or.inl ⟨a, hm_eq⟩) x hx)

private theorem Frame.ite {α : Type} {R : UInt64 → Prop} (c : Prop) [Decidable c]
    {t e : SolanaM α} (ht : Frame R t) (he : Frame R e) :
    Frame R (if c then t else e) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]
  · exact ht
  · exact he

private theorem Frame.cond {α : Type} {R : UInt64 → Prop} (b : Bool)
    {t e : SolanaM α} (ht : Frame R t) (he : Frame R e) :
    Frame R (if b then t else e) := by
  cases b
  · exact he
  · exact ht

private theorem Frame.fail {α : Type} (R : UInt64 → Prop) (code : UInt64) :
    Frame R (SolanaM.fail code : SolanaM α) :=
  Frame.of_pure' R (Pure'.fail code)

private theorem Frame.of_writesWithin {α : Type} {R : UInt64 → Prop} {m : SolanaM α}
    (hw : WritesWithin R m)
    (hne : ∀ s c t, m s ≠ .err c t) : Frame R m := by
  intro s t h
  rcases h with ⟨a, h⟩ | ⟨c, h⟩
  · exact hw s a t h
  · exact absurd h (hne s c t)

private theorem writeDataU64_frame (quota : AccountView)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (off v : UInt64) (hoff : off.toNat + 8 ≤ 72) :
    Frame (inSpan (AccountView.dataPtr quota) 72)
      (AccountView.writeDataU64 quota off v) := by
  have haddr : quota + (ABI.accDataOffset + off) = AccountView.dataPtr quota + off := by
    rw [AccountView.dataPtr, ← UInt64.add_assoc]
  have htoNat : (AccountView.dataPtr quota + off).toNat =
      (AccountView.dataPtr quota).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hw : WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (AccountView.writeDataU64 quota off v) := by
    refine WritesWithin.weaken (fun x hx => ?_)
      (WritesWithin.writeDataU64 quota off v (by rw [haddr, htoNat]; omega))
    unfold inSpan at hx ⊢
    rw [haddr, htoNat] at hx
    simp only [show (72 : UInt64).toNat = 72 from rfl,
      show (8 : UInt64).toNat = 8 from rfl] at hx ⊢
    omega
  refine Frame.of_writesWithin hw fun s c t h => ?_
  simp [AccountView.writeDataU64, rawStoreU64] at h

private theorem pubkeyCopy_frame (quota authority : AccountView)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    Frame (inSpan (AccountView.dataPtr quota) 72)
      (pubkeyCopy (AccountView.dataPtr quota + authorityOffset)
        (AccountView.keyPtr authority)) := by
  have hauth : authorityOffset.toNat = 8 := rfl
  have htoNat : (AccountView.dataPtr quota + authorityOffset).toNat =
      (AccountView.dataPtr quota).toNat + 8 := by
    rw [u64_add_toNat_noWrap (by omega), hauth]
  have hw : WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (pubkeyCopy (AccountView.dataPtr quota + authorityOffset)
        (AccountView.keyPtr authority)) := by
    refine WritesWithin.weaken (fun x hx => ?_)
      (WritesWithin.pubkeyCopy _ _ (by rw [htoNat]; omega))
    unfold inSpan at hx ⊢
    rw [htoNat] at hx
    simp only [show (72 : UInt64).toNat = 72 from rfl,
      show (32 : UInt64).toNat = 32 from rfl] at hx ⊢
    omega
  refine Frame.of_writesWithin hw fun s c t h => ?_
  simp [pubkeyCopy, Bind.bind, SolanaM.bind, rawLoadU64, rawStoreU64] at h

private theorem initializeQuota_frame (quota authority : AccountView)
    (budget perRequest : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    Frame (inSpan (AccountView.dataPtr quota) 72)
      (initializeQuota quota authority budget perRequest) := by
  unfold initializeQuota
  refine Frame.bind (Frame.of_pure' _ (Pure'.requireSigner quota _)) fun _ =>
    Frame.bind (Frame.of_pure' _ (Pure'.readDataU64 quota 0)) fun _ =>
    Frame.bind (Frame.of_pure' _ (Pure'.require _ _)) fun _ =>
    Frame.bind (Frame.of_pure' _ (Pure'.require _ _)) fun _ =>
    Frame.bind (pubkeyCopy_frame quota authority fits) fun _ =>
    Frame.bind (writeDataU64_frame quota fits _ _ (by decide)) fun _ =>
    Frame.bind (writeDataU64_frame quota fits _ _ (by decide)) fun _ =>
    Frame.bind (writeDataU64_frame quota fits _ _ (by decide)) fun _ =>
    Frame.bind (writeDataU64_frame quota fits _ _ (by decide)) fun _ =>
    writeDataU64_frame quota fits _ _ (by decide)

private theorem reserveQuota_frame (quota authority : AccountView) (sequence amount : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    Frame (inSpan (AccountView.dataPtr quota) 72)
      (reserveQuota quota authority sequence amount) := by
  unfold reserveQuota
  refine Frame.bind (Frame.of_pure' _ (Pure'.readDataU64 quota 0)) fun _ =>
    Frame.bind (Frame.of_pure' _ (Pure'.require _ _)) fun _ =>
    Frame.bind (Frame.of_pure' _ (Pure'.requireKeyEq _ _ _)) fun _ =>
    Frame.bind (Frame.of_pure' _ (Pure'.readDataU64 quota _)) fun _ =>
    Frame.bind (Frame.of_pure' _ (Pure'.readDataU64 quota _)) fun _ =>
    Frame.bind (Frame.of_pure' _ (Pure'.readDataU64 quota _)) fun _ =>
    Frame.bind (Frame.of_pure' _ (Pure'.readDataU64 quota _)) fun _ =>
    Frame.bind (Frame.of_pure' _ (Pure'.reserve _ _ _ _ _ _)) fun _ =>
    Frame.bind (writeDataU64_frame quota fits _ _ (by decide)) fun _ =>
    writeDataU64_frame quota fits _ _ (by decide)

private theorem parse2_fst (input : Ptr) (s s' : SvmState)
    (r : AccountView × AccountView × ByteSlice × Ptr)
    (h : Input.parse2 input s = .ok r s') : r.1 = Input.firstAccount input := by
  unfold Input.parse2 at h
  simp only [bind_ok_iff] at h
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨_, _, _, h⟩ := h
  cases h
  rfl

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  have hw : Frame (inSpan (AccountView.dataPtr (Input.firstAccount input)) 72)
      (entrypoint input) := by
    unfold entrypoint
    refine Frame.bind (Frame.of_pure' _ (Pure'.numAccounts input)) fun _ =>
      Frame.bind (Frame.of_pure' _ (Pure'.require _ _)) fun _ => ?_
    intro s t h
    cases hparse : Input.parse2 input s with
    | err c s1 =>
      have ht : t = s1 := by
        rcases h with ⟨a, h⟩ | ⟨c', h⟩ <;> simp [Bind.bind, SolanaM.bind, hparse] at h
        exact h.2.symm
      rw [ht]
      have hs1 : s1 = s := Pure'.parse2 input s s1 (Or.inr ⟨c, hparse⟩)
      rw [hs1]
      intro x _
      rfl
    | ok r s1 =>
      obtain ⟨quota, authority, ix, programId⟩ := r
      have hquota : quota = Input.firstAccount input := parse2_fst input s s1 _ hparse
      have hs1 : s1 = s := Pure'.parse2 input s s1 (Or.inl ⟨_, hparse⟩)
      subst hquota
      subst hs1
      have h' : (∃ a, ((do
            SolanaM.require (ix.len == 24) Err.invalidInstructionData
            AccountView.requireNonDup (Input.firstAccount input)
            AccountView.requireNonDup authority
            AccountView.requireWritable (Input.firstAccount input)
            AccountView.requireSigner authority
            requireKeyEq (AccountView.ownerPtr (Input.firstAccount input)) programId
              Err.illegalOwner
            let size ← AccountView.dataLen (Input.firstAccount input)
            SolanaM.require (size == quotaSize) Err.invalidAccountData
            let operation ← loadU64 ix.ptr 0
            let first ← loadU64 ix.ptr 8
            let second ← loadU64 ix.ptr 16
            if operation == 1 then
              initializeQuota (Input.firstAccount input) authority first second
            else if operation == 2 then
              reserveQuota (Input.firstAccount input) authority first second
            else SolanaM.fail Err.invalidInstructionData) s1) = .ok a t) ∨
          (∃ c, ((do
            SolanaM.require (ix.len == 24) Err.invalidInstructionData
            AccountView.requireNonDup (Input.firstAccount input)
            AccountView.requireNonDup authority
            AccountView.requireWritable (Input.firstAccount input)
            AccountView.requireSigner authority
            requireKeyEq (AccountView.ownerPtr (Input.firstAccount input)) programId
              Err.illegalOwner
            let size ← AccountView.dataLen (Input.firstAccount input)
            SolanaM.require (size == quotaSize) Err.invalidAccountData
            let operation ← loadU64 ix.ptr 0
            let first ← loadU64 ix.ptr 8
            let second ← loadU64 ix.ptr 16
            if operation == 1 then
              initializeQuota (Input.firstAccount input) authority first second
            else if operation == 2 then
              reserveQuota (Input.firstAccount input) authority first second
            else SolanaM.fail Err.invalidInstructionData) s1) = .err c t) := by
        rcases h with ⟨a, h⟩ | ⟨c, h⟩
        · exact Or.inl ⟨a, by simpa [Bind.bind, SolanaM.bind, hparse] using h⟩
        · exact Or.inr ⟨c, by simpa [Bind.bind, SolanaM.bind, hparse] using h⟩
      refine (Frame.bind (Frame.of_pure' _ (Pure'.require _ _)) fun _ =>
        Frame.bind (Frame.of_pure' _ (Pure'.requireNonDup _ _)) fun _ =>
        Frame.bind (Frame.of_pure' _ (Pure'.requireNonDup _ _)) fun _ =>
        Frame.bind (Frame.of_pure' _ (Pure'.requireWritable _ _)) fun _ =>
        Frame.bind (Frame.of_pure' _ (Pure'.requireSigner _ _)) fun _ =>
        Frame.bind (Frame.of_pure' _ (Pure'.requireKeyEq _ _ _)) fun _ =>
        Frame.bind (Frame.of_pure' _ (Pure'.dataLen _)) fun _ =>
        Frame.bind (Frame.of_pure' _ (Pure'.require _ _)) fun _ =>
        Frame.bind (Frame.of_pure' _ (Pure'.loadU64 _ _)) fun _ =>
        Frame.bind (Frame.of_pure' _ (Pure'.loadU64 _ _)) fun _ =>
        Frame.bind (Frame.of_pure' _ (Pure'.loadU64 _ _)) fun _ =>
        Frame.cond _ (initializeQuota_frame _ _ _ _ fits)
          (Frame.cond _ (reserveQuota_frame _ _ _ _ fits) (Frame.fail _ _))) s1 t h'
  have hnot : ¬ inSpan (AccountView.dataPtr (Input.firstAccount input)) 72 addr := by
    unfold inSpan
    simp only [show (72 : UInt64).toNat = 72 from rfl]
    omega
  unfold SolanaM.runEntry at accepted
  cases hrun : entrypoint input state with
  | err code s' =>
    rw [hrun] at accepted
    cases accepted
    exact hw state result (Or.inr ⟨_, hrun⟩) addr hnot
  | ok a s' =>
    rw [hrun] at accepted
    cases accepted
    exact hw state result (Or.inl ⟨a, hrun⟩) addr hnot
