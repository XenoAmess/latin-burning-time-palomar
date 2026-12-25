module

public import Burning.Common
public import Burning.Extrema
public import Burning.Frontier

@[expose] public section

namespace Burning

/-- Deadline criterion for a sorted ternary allocation, with D penultimate slots. -/
def ThreeCan (D a b c : ℕ) : Prop :=
  if a = 0 then 2*c ≤ D+1
  else a+b+c ≤ D+1 ∧ 2*c ≤ D+D/3 ∧ 2*c+b ≤ (3*D+1)/2

variable {N D a b c n : ℕ}

/-- The two interior slopes control a single occupied block when the other
available colour has no initial seeds. -/
private theorem empty_three_block (c d e : ℕ) :
    (∀ q : ℤ, RangeQ 3 q → topLine 3 c e d q ≤ e) ↔
      2*c ≤ 2*e+d+2 ∧ 2*c ≤ e+2*d+2 := by
  constructor
  · intro h
    have h1 := h 1 (by unfold RangeQ; decide)
    have h2 := h 2 (by unfold RangeQ; decide)
    simp only [topLine, Nat.cast_ofNat, mul_one, one_mul] at h1 h2
    omega
  · intro h q hq
    unfold RangeQ at hq
    have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;>
      simp only [topLine, Nat.cast_ofNat, mul_one, one_mul, mul_zero, zero_mul] <;> omega

private theorem empty_three_pair (b c d e f : ℕ) :
    EmptyCheck 3 b c d e f ↔
      (2*b ≤ 2*e+d+2 ∧ 2*b ≤ e+2*d+2) ∧ (2*c ≤ 2*f+d+2 ∧ 2*c ≤ f+2*d+2) := by
  rw [← empty_three_block, ← empty_three_block]
  exact ⟨fun h => ⟨fun q hq => (h q hq).1, fun q hq => (h q hq).2⟩,
    fun ⟨h1,h2⟩ q hq => ⟨h1 q hq,h2 q hq⟩⟩

theorem three_empty_iff (hbc : b ≤ c) :
    (EmptyCheck 3 b c (diag n) (off n) (off n) ∧
     EmptyCheck 3 b c (off n) (diag n) (off n) ∧
     EmptyCheck 3 b c (off n) (off n) (diag n)) ↔ 2*c ≤ 2^n+1 := by
  rw [empty_three_pair,empty_three_pair,empty_three_pair]
  have hs := diag_add_two_off n
  have hp := diag_parity n
  omega

theorem balanced_threeCan_iff (hN : 3 ≤ N) :
    ThreeCan D (N/3) ((N+1)/3) ((N+2)/3) ↔ N ≤ D+1 := by
  rw [ThreeCan,ite_eq_right (show N/3 ≠ 0 by omega)]
  have hb := balanced_allocation hN
  unfold Allocation at hb
  have hg : (N+2)/3 ≤ N/3+1 := by omega
  by_cases hd : D ≤ 2
  · by_cases hn : N = 3 <;> omega
  · omega

theorem concentrated_threeCan_iff :
    ThreeCan D 0 1 (N-1) ↔ 2*(N-1) ≤ D+1 := by
  simp [ThreeCan]

theorem threeCan_lower_bound (ha : Allocation N a b c) (hc : ThreeCan D a b c) :
    N ≤ D+1 := by
  unfold Allocation at ha
  unfold ThreeCan at hc
  split at hc <;> omega

theorem threeCan_upper_bound (ha : Allocation N a b c) (h : 2*(N-1) ≤ D+1) :
    ThreeCan D a b c := by
  unfold Allocation at ha
  unfold ThreeCan
  split <;> omega

/-- A balanced allocation realizes the earliest possible ternary deadline. -/
theorem exists_threeCan_iff (hN : 3 ≤ N) :
    (∃ a b c, Allocation N a b c ∧ ThreeCan D a b c) ↔ N ≤ D+1 := by
  constructor
  · rintro ⟨a,b,c,ha,hc⟩
    exact threeCan_lower_bound ha hc
  · intro h
    exact ⟨_,_,_,balanced_allocation hN,(balanced_threeCan_iff hN).mpr h⟩

/-- The allocation (0,1,N−1) realizes the latest possible ternary deadline. -/
theorem all_threeCan_iff (hN : 3 ≤ N) :
    (∀ a b c, Allocation N a b c → ThreeCan D a b c) ↔ 2*(N-1) ≤ D+1 := by
  constructor
  · intro h
    exact concentrated_threeCan_iff.mp (h _ _ _ (concentrated_allocation hN))
  · exact fun h _ _ _ ha => threeCan_upper_bound ha h

end Burning
