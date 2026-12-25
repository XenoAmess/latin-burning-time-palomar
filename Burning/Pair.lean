module

public import Burning.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

namespace Burning

/-- Reverse a unit transfer between two residues while preserving both
the number of positive slots and the number of negative slots. -/
theorem rebalance_pair {p : ℕ} [NeZero p] {r s U V W T : ℕ} (hrs : r+1 < s) (hsp : s < p)
    (h1 : (U : ZMod p) - W = ↑(r+1 : ℕ)) (h2 : (V : ZMod p) - T = ↑(s-1 : ℕ)) :
    ∃ U' V' W' T' : ℕ, U' + V' = U + V ∧ W' + T' = W + T ∧
      (U' : ZMod p) - W' = r ∧ (V' : ZMod p) - T' = s := by
  have h₁ := h1.symm
  have h₂ := h2.symm
  have hr : (r : ZMod p) = (U : ZMod p) - W - 1 := by
    rw [← h₁, Nat.cast_succ, add_sub_cancel_right]
  have hs : (s : ZMod p) = (V : ZMod p) - T + 1 := by
    rw [← h₂, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one, sub_add_cancel]
  by_cases ha : 1 ≤ U
  · -- Move one positive slot right.
    refine ⟨U-1, V+1, W, T, by omega, rfl, ?_, ?_⟩
    · rw [hr, Nat.cast_sub ha, Nat.cast_one]
      abel
    · rw [hs, Nat.cast_succ]
      abel
  by_cases hd : 1 ≤ T
  · -- Move one negative slot left.
    refine ⟨U, V, W+1, T-1, rfl, by omega, ?_, ?_⟩
    · rw [hr, Nat.cast_succ]
      abel
    · rw [hs, Nat.cast_sub hd, Nat.cast_one]
      abel
  -- The two coordinates have only negative and only positive slots,
  -- respectively. Swap them, then move s - (r+1) positive slots right.
  obtain rfl : U = 0 := by omega
  obtain rfl : T = 0 := by omega
  simp only [Nat.cast_zero, sub_zero] at h₂ hs
  have hc : s-1 ≤ V := by
    have h := congrArg ZMod.val h₂
    rw [ZMod.val_natCast_of_lt (by omega : s-1 < p), ZMod.val_natCast] at h
    exact h.le.trans (Nat.mod_le V p)
  have hm : s - (r+1) ≤ V := by omega
  refine ⟨V - (s - (r+1)), s - (r+1), 0, W, by omega, by omega, ?_, ?_⟩
  · rw [Nat.cast_sub hm, Nat.cast_sub hrs.le, Nat.cast_succ, Nat.cast_zero, sub_zero, hs]
    abel
  · rw [Nat.cast_sub hrs.le, h₁, Nat.cast_zero]
    abel

end Burning
