import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hs : p.shares = 0
  · have hr0 : p.r0 = 0 := (hempty hs).1
    have hr1 : p.r1 = 0 := (hempty hs).2
    simp only [addLiq, removeLiq, hs, hr0, hr1, ↓reduceIte, Nat.zero_add,
      Nat.min_self]
    constructor <;> apply Nat.div_le_of_le_mul <;> exact Nat.le_refl _
  · have hm0 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) ≤ a0 * p.shares / p.r0 := Nat.min_le_left _ _
    have hm1 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) ≤ a1 * p.shares / p.r1 := Nat.min_le_right _ _
    have key0 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r0 ≤ a0 * p.shares :=
      calc min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r0 ≤ (a0 * p.shares / p.r0) * p.r0 :=
            Nat.mul_le_mul_right _ hm0
        _ ≤ a0 * p.shares := Nat.div_mul_le_self _ _
    have key1 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r1 ≤ a1 * p.shares :=
      calc min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r1 ≤ (a1 * p.shares / p.r1) * p.r1 :=
            Nat.mul_le_mul_right _ hm1
        _ ≤ a1 * p.shares := Nat.div_mul_le_self _ _
    have hmin : min (min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) (p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) = min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) :=
      Nat.min_eq_left (by omega)
    simp only [addLiq, removeLiq, hs, ↓reduceIte, hmin]
    constructor
    · apply Nat.div_le_of_le_mul
      have e1 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * (p.r0 + a0) = min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r0 + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * a0 := Nat.mul_add _ _ _
      have e2 : (p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) * a0 = p.shares * a0 + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * a0 :=
        Nat.add_mul _ _ _
      have e3 : a0 * p.shares = p.shares * a0 := Nat.mul_comm _ _
      omega
    · apply Nat.div_le_of_le_mul
      have e1 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * (p.r1 + a1) = min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r1 + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * a1 := Nat.mul_add _ _ _
      have e2 : (p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) * a1 = p.shares * a1 + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * a1 :=
        Nat.add_mul _ _ _
      have e3 : a1 * p.shares = p.shares * a1 := Nat.mul_comm _ _
      omega
