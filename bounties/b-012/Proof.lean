import FoundraSpendQuota


open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)

    (state result : SvmState)

    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)

    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)

    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :

    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧

      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =

        readPubkey state (AccountView.keyPtr authority) := by
  obtain ⟨after, hafter⟩ : ∃ p, AccountView.nextCursor authority state = .ok p state := by
    simp only [AccountView.nextCursor, Bind.bind, SolanaM.bind, rawLoadU8, rawLoadU64,
      Pure.pure, SolanaM.pure]
    split <;> exact ⟨_, rfl⟩
  by_cases hc : state.readU64 input = 2
  · have hparse : Input.parse2 input state =
        .ok (Input.firstAccount input, authority,
          { ptr := after + 8, len := state.readU64 after }, after + 8 + state.readU64 after) state := by
      simp [Input.parse2, Input.numAccounts, Input.skipAccounts, Bind.bind, SolanaM.bind,
        rawLoadU64, SolanaM.require, SolanaM.pure, Pure.pure, hc, second, hafter]
    unfold SolanaM.runEntry entrypoint at accepted
    simp [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, SolanaM.require,
      SolanaM.pure, SolanaM.fail, hc, hparse] at accepted
    by_cases hlen : state.readU64 after = 24
    · simp [hlen, SolanaM.require, SolanaM.pure, SolanaM.fail] at accepted
      by_cases hnd1 : state.readU8 (Input.firstAccount input) = ABI.nonDupMarker
      · simp [AccountView.requireNonDup, Bind.bind, SolanaM.bind, rawLoadU8, SolanaM.require,
          SolanaM.pure, SolanaM.fail, hnd1] at accepted
        by_cases hnd2 : state.readU8 authority = ABI.nonDupMarker
        · simp [AccountView.requireNonDup, Bind.bind, SolanaM.bind, rawLoadU8, SolanaM.require,
            SolanaM.pure, SolanaM.fail, hnd2] at accepted
          by_cases hw : state.readU8 (Input.firstAccount input + ABI.accIsWritableOffset) = 0
          · simp [AccountView.requireWritable, AccountView.isWritable, Bind.bind, SolanaM.bind,
              rawLoadU8, Pure.pure, SolanaM.require, SolanaM.pure, SolanaM.fail, hw] at accepted
            exact absurd accepted.1 (by decide)
          · simp [AccountView.requireWritable, AccountView.isWritable, Bind.bind, SolanaM.bind,
              rawLoadU8, Pure.pure, SolanaM.require, SolanaM.pure, SolanaM.fail, hw] at accepted
            by_cases hs : state.readU8 (authority + ABI.accIsSignerOffset) = 0
            · simp [AccountView.requireSigner, AccountView.isSigner, Bind.bind, SolanaM.bind,
                rawLoadU8, Pure.pure, SolanaM.require, SolanaM.pure, SolanaM.fail, hs] at accepted
              exact absurd accepted.1 (by decide)
            · simp [AccountView.requireSigner, AccountView.isSigner, Bind.bind, SolanaM.bind,
                rawLoadU8, Pure.pure, SolanaM.require, SolanaM.pure, SolanaM.fail, hs] at accepted
              by_cases hown : readPubkey state (Input.firstAccount input).ownerPtr =
                  readPubkey state (after + 8 + 24)
              · have hreq : requireKeyEq (Input.firstAccount input).ownerPtr
                    (after + 8 + 24) Err.illegalOwner state = .ok () state :=
                  (requireKeyEq_ok_iff _ _ _ _ _).mpr ⟨hown, rfl⟩
                simp [hreq] at accepted
                simp [AccountView.dataLen, rawLoadU64] at accepted
                by_cases hsize : state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) = quotaSize
                · simp [hsize, SolanaM.require, SolanaM.pure, SolanaM.fail] at accepted
                  simp [loadU64, rawLoadU64] at accepted
                  by_cases hop1 : state.readU64 (after + 8) = 1
                  · simp [hop1] at accepted
                    by_cases hqs : state.readU8 (Input.firstAccount input + ABI.accIsSignerOffset) = 0
                    · simp [initializeQuota, AccountView.requireSigner, AccountView.isSigner,
                        Bind.bind, SolanaM.bind, rawLoadU8, Pure.pure, SolanaM.require,
                        SolanaM.pure, SolanaM.fail, hqs] at accepted
                      exact absurd accepted.1 (by decide)
                    · have hinit := initializeQuotaOnce (Input.firstAccount input) authority
                        (state.readU64 (after + 8 + 8)) (state.readU64 (after + 8 + 16)) state hqs
                        (by have h := initialized; simp [AccountView.dataPtr] at h; rw [h]; decide)
                      unfold SolanaM.runEntry at hinit
                      rw [hinit] at accepted
                      exact absurd (congrArg Prod.fst accepted) (by simp [Err.accountAlreadyInitialized])
                  · by_cases hop2 : state.readU64 (after + 8) = 2
                    · simp [hop1, hop2] at accepted
                      by_cases hkey : readPubkey state
                          ((Input.firstAccount input).dataPtr + authorityOffset) =
                          readPubkey state (AccountView.keyPtr authority)
                      · exact ⟨hs, hkey⟩
                      · have hreq2 : requireKeyEq
                            (Input.firstAccount input + ABI.accDataOffset + authorityOffset)
                            (AccountView.keyPtr authority) Err.incorrectProgramId state =
                            .err Err.incorrectProgramId state := by
                          unfold requireKeyEq
                          have hpe : pubkeyEq (Input.firstAccount input + ABI.accDataOffset + authorityOffset)
                              (AccountView.keyPtr authority) state =
                              .ok (decide (readPubkey state
                                (Input.firstAccount input + ABI.accDataOffset + authorityOffset) =
                                readPubkey state (AccountView.keyPtr authority))) state :=
                            (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩
                          simp [Bind.bind, SolanaM.bind, hpe, show ¬ readPubkey state (Input.firstAccount input + ABI.accDataOffset + authorityOffset) = readPubkey state (AccountView.keyPtr authority) from hkey, SolanaM.require, SolanaM.fail]
                        simp [reserveQuota, AccountView.readDataU64, AccountView.dataPtr,
                          Bind.bind, SolanaM.bind, rawLoadU64, SolanaM.require, SolanaM.pure,
                          SolanaM.fail, show state.readU64 (Input.firstAccount input + ABI.accDataOffset) = 1 from initialized, hreq2] at accepted
                        exact absurd accepted.1 (by decide)
                    · simp [hop1, hop2, SolanaM.fail] at accepted
                      exact absurd accepted.1 (by decide)
                · simp [hsize, SolanaM.require, SolanaM.pure, SolanaM.fail] at accepted
                  exact absurd accepted.1 (by decide)
              · have hreq : requireKeyEq (Input.firstAccount input).ownerPtr
                    (after + 8 + 24) Err.illegalOwner state =
                    .err Err.illegalOwner state := by
                  unfold requireKeyEq
                  have hpe : pubkeyEq (Input.firstAccount input).ownerPtr
                      (after + 8 + 24) state =
                      .ok (decide (readPubkey state (Input.firstAccount input).ownerPtr =
                        readPubkey state (after + 8 + 24))) state :=
                    (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩
                  simp [Bind.bind, SolanaM.bind, hpe, hown, SolanaM.require, SolanaM.fail]
                simp [hreq] at accepted
                exact absurd accepted.1 (by decide)
        · simp [AccountView.requireNonDup, Bind.bind, SolanaM.bind, rawLoadU8, SolanaM.require,
            SolanaM.pure, SolanaM.fail, hnd2] at accepted
          exact absurd accepted.1 (by decide)
      · simp [AccountView.requireNonDup, Bind.bind, SolanaM.bind, rawLoadU8, SolanaM.require,
          SolanaM.pure, SolanaM.fail, hnd1] at accepted
        exact absurd accepted.1 (by decide)
    · simp [hlen, SolanaM.require, SolanaM.pure, SolanaM.fail] at accepted
      exact absurd accepted.1 (by decide)
  · simp [SolanaM.runEntry, entrypoint, Input.numAccounts, Bind.bind, SolanaM.bind, rawLoadU64,
      SolanaM.require, SolanaM.pure, SolanaM.fail, hc] at accepted
    exact absurd accepted.1 (by decide)
