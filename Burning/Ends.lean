module

public import Burning.Binary
public import Burning.Ternary
public import Burning.TernaryEnds
public import Burning.HeightMono

@[expose] public section

namespace Burning
variable {p a b c n N : ℕ} [NeZero p]

theorem ternary_check (h : Allocation N a b c) :
    Deadline 3 a b c n ↔ ThreeCan (2^n) a b c := by
  rw [Deadline, ThreeCan]
  dsimp only
  split
  · exact three_empty_iff h.2.1
  · next ha => exact ternary_iff (Nat.pos_of_ne_zero ha) h.1 h.2.1 n

omit [NeZero p] in
private theorem empty_iff {d e f : ℕ} :
    EmptyCheck p b c d e f ↔ height p b (e-d) ≤ e ∧ height p c (f-d) ≤ f := by
  have test (j i : ℕ) : (∀ q : ℤ, RangeQ p q → topLine p j i d q ≤ i) ↔
      height p j (i-d) ≤ i := by
    have eq (q : ℤ) : topLine p j i d q = topLine p j (i-d) 0 q := by
      simp only [topLine, add_zero, sub_sub_eq_add_sub, sub_add_eq_add_sub]
    constructor
    · intro h
      obtain ⟨q,hq,e'⟩ := (height_spec p j (i-d)).2
      exact e'.symm.le.trans ((eq q).symm.le.trans (h q hq))
    · intro h q hq
      exact (eq q).le.trans (((height_spec p j (i-d)).1 q hq).trans h)
  rw [← test, ← test]
  exact ⟨fun h => ⟨fun q hq => (h q hq).1, fun q hq => (h q hq).2⟩,
    fun ⟨h,g⟩ q hq => ⟨h q hq,g q hq⟩⟩

def Slow (p c n : ℕ) : Prop :=
  if n%2 = 0 then 3*ht p c + 1 ≤ ((2:ℤ)^n) else 3*gt p c - 1 ≤ ((2:ℤ)^n)

theorem empty_deadline (hbc : b ≤ c) : Deadline p 0 b c n ↔ Slow p c n := by
  simp only [Deadline, ite_true, empty_iff, Slow, sub_self]
  have e := diag_parity n
  have l := diag_add_two_off n
  have h1 := height_mono (p:=p) hbc 0
  have h2 := height_mono (p:=p) hbc 1
  have h3 := height_shift (p:=p) c 0
  have h4 := height_neg_one (p:=p) b
  have h5 := height_neg_one (p:=p) c
  simp only [ht,gt,zero_add] at *
  have eq : (2:ℤ)^n = ((2^n:ℕ):ℤ) := by simp
  split
  · rw [show (diag n:ℤ) - off n = 1 by omega, show (off n:ℤ) - diag n = -1 by omega]
    omega
  · rw [show (diag n:ℤ) - off n = -1 by omega, show (off n:ℤ) - diag n = 1 by omega]
    omega

theorem slow_mono (h : b ≤ c) (hs : Slow p c n) : Slow p b n := by
  have h1 := height_mono (p:=p) h 0
  have h2 := height_mono (p:=p) h 1
  simp only [Slow,ht,gt] at *
  split at hs <;> split <;> omega

end Burning
