module

public import Burning.Basic

@[expose] public section

/-!
Sharp thresholds for sorted allocations. The arithmetic allows any positive
integer H. The propagation theorem uses H = 2^n for round n + 1.
-/

namespace Burning

/-- A sorted allocation of N seeds occupying at least two parts. -/
def Allocation (N a b c : ℕ) : Prop :=
  a ≤ b ∧ b ≤ c ∧ 0 < b ∧ a + b + c = N

/-- The binary deadline criterion for an allocation in nondecreasing order. -/
def Can (H a b c : ℕ) : Prop :=
  if a = 0 then c ≤ (2 * H + 2) / 3 else c ≤ H ∧ b + c ≤ (4 * H + 2) / 3

variable {N H a b c : ℕ}

theorem balanced_allocation (hN : 3 ≤ N) :
    Allocation N (N / 3) ((N + 1) / 3) ((N + 2) / 3) := by
  unfold Allocation
  omega

theorem concentrated_allocation (hN : 3 ≤ N) :
    Allocation N 0 1 (N - 1) := by
  unfold Allocation
  omega

/-- A balanced allocation realizes the best deadline for N seeds. -/
theorem balanced_can_iff (hN : 3 ≤ N) :
    Can H (N / 3) ((N + 1) / 3) ((N + 2) / 3) ↔
      2 * N ≤ 3 * ((4 * H + 2) / 3) := by
  rw [Can, ite_eq_right (show N / 3 ≠ 0 by omega)]
  omega

theorem concentrated_can_iff :
    Can H 0 1 (N - 1) ↔ N - 1 ≤ (2 * H + 2) / 3 := by
  simp [Can]

theorem can_lower_bound (ha : Allocation N a b c) (hc : Can H a b c) :
    2 * N ≤ 3 * ((4 * H + 2) / 3) := by
  unfold Allocation at ha
  unfold Can at hc
  split at hc <;> omega

theorem can_upper_bound (ha : Allocation N a b c) (h : N - 1 ≤ (2 * H + 2) / 3) :
    Can H a b c := by
  unfold Allocation at ha
  unfold Can
  split <;> omega

theorem exists_can_iff (hN : 3 ≤ N) :
    (∃ a b c, Allocation N a b c ∧ Can H a b c) ↔
      2 * N ≤ 3 * ((4 * H + 2) / 3) := by
  constructor
  · rintro ⟨a, b, c, ha, hc⟩
    exact can_lower_bound ha hc
  · intro h
    exact ⟨_, _, _, balanced_allocation hN, (balanced_can_iff hN).mpr h⟩

theorem all_can_iff (hN : 3 ≤ N) :
    (∀ a b c, Allocation N a b c → Can H a b c) ↔
      N - 1 ≤ (2 * H + 2) / 3 := by
  constructor
  · intro h
    exact concentrated_can_iff.mp (h _ _ _ (concentrated_allocation hN))
  · exact fun h _ _ _ ha => can_upper_bound ha h

end Burning
