module

public import Burning.Family
public import Burning.Example
public import Burning.Ends

@[expose] public section

namespace Burning

theorem imbalanced (h : ℕ) :
    Deadline 11 (11+11*familyU h) (12+11*familyU h) (13+11*familyU h) (7+4*h) ∧
    ¬Deadline 11 (12+11*familyU h) (12+11*familyU h) (12+11*familyU h) (7+4*h) := by
  obtain ⟨a,b,c⟩ := eleven_pass
  simp only [Deadline, ite_eq_right (show 11+11*familyU h ≠ 0 by omega),
    ite_eq_right (show 12+11*familyU h ≠ 0 by omega)]
  exact ⟨⟨family_pass h a, family_pass h b, family_pass h c⟩, fun z => family_fail h z.1⟩

private theorem height11 (c : ℕ) : 30*((c:ℤ)-1) ≤ 11*ht 11 c := by
  have he := (height_spec 11 c 0).1 5 (by unfold RangeQ; decide)
  simp only [topLine, Nat.cast_ofNat] at he
  unfold ht
  omega

theorem earlier_impossible (h : ℕ) {a b c : ℕ} (hA : Allocation (36+33*familyU h) a b c) :
    ¬Deadline 11 a b c (6+4*h) := by
  have hw := family_power h
  rw [show 7+4*h=6+4*h+1 by omega, pow_succ] at hw
  have hd := diag_add_two_off (6+4*h)
  unfold Allocation at hA
  by_cases ha : a = 0
  · subst a
    rw [empty_deadline hA.2.1, Slow, ite_eq_left (by omega),
      show (2:ℤ)^(6+4*h) = ((2^(6+4*h):ℕ):ℤ) by simp]
    have he := height11 c
    omega
  · rw [Deadline]
    dsimp only
    rw [ite_eq_right ha]
    intro hc
    obtain ⟨x,_,_,_,ht⟩ := hc.1 0 (by decide) (by decide) 3 4 4
      (by unfold RangeQ; decide) (by unfold RangeQ; decide) (by unfold RangeQ; decide) (by decide)
    have lower (d v : ℕ) (hv : 0<v) :
        24*((v:ℤ)-1) ≤ 11*topLine 11 v d 0 3 ∧
        24*((v:ℤ)-1) ≤ 11*topLine 11 v d 0 4 := by
      simp only [topLine, Nat.cast_ofNat]; omega
    have h1 := (lower (diag (6+4*h)) a (by omega)).1
    have h2 := (lower (off (6+4*h)) b (by omega)).2
    have h3 := (lower (off (6+4*h)) c (by omega)).2
    simp only [Nat.cast_ofNat, show (11:ℤ)-3-4-4 = 0 by decide, zero_mul] at ht
    omega
end Burning
