module

public import Burning.Criterion
public import Burning.Family
public import Burning.HeightMono

@[expose] public section

/-!
In the round after the equal allocation obstruction, a common tilt
works for every residue and every triple of slopes.
-/
namespace Burning

private theorem next_block (u : ℕ) {d k q : ℤ} (hd : d ≤ 86+80*u)
    (hk : 0 ≤ k) (hq : RangeQ 11 q) :
    topLine 11 (12+11*u) d k q - q*(8+8*u) ≤ 33+30*u := by
  have hq₀ : 0 ≤ q := hq.1
  have hq₁ : 0 ≤ 11-q := by
    have := hq.2
    omega
  have hprod : q*(11-q) ≤ 30 := by
    have h : 0 ≤ (q-5)*(q-6) := by
      by_cases he : q ≤ 5
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    rw [show (q-5)*(q-6) = 30-q*(11-q) by ring] at h
    omega
  let n := 12+11*u
  obtain ⟨z,hz⟩ := topLine_z_attain (p := 11) n (d-k) q
  have he : topLine 11 n (d-k) 0 q = topLine 11 n d k q := by
    simp only [topLine,add_zero,sub_sub_eq_add_sub,sub_add_eq_add_sub]
  rw [he] at hz
  let t := topLine 11 n d k q - q*(8+8*u)
  have ha : t ≤ (n:ℤ)*q - q*z - q*(8+8*u) := by unfold t; omega
  have hb : t ≤ d-k+11*z - q*z - q*(8+8*u) := by unfold t; omega
  have hbound : 11*t ≤ n*(q*(11-q)) := by
    have hdx : d-k ≤ 11*(8+8*(u:ℤ)) := by omega
    calc
      _ = (11-q)*t + q*t := by ring
      _ ≤ (11-q)*((n:ℤ)*q - q*z - q*(8+8*u)) +
          q*(11*(8+8*(u:ℤ))+11*z - q*z - q*(8+8*u)) :=
        add_le_add (mul_le_mul_of_nonneg_left ha hq₁)
          (mul_le_mul_of_nonneg_left (by omega) hq₀)
      _ = _ := by ring
  have hfinal := hbound.trans (mul_le_mul_of_nonneg_left hprod (Int.natCast_nonneg n))
  change t ≤ _
  unfold n at hfinal
  omega

theorem next_eleven (h : ℕ) :
    Deadline 11 (12+11*familyU h) (12+11*familyU h) (12+11*familyU h) (8+4*h) := by
  let u := familyU h
  have ha : AllCheck 11 (12+11*u) (12+11*u) (12+11*u) (86+80*u) (85+80*u) (85+80*u) := by
    intro k hk hk' i j l hi hj hl _
    have h₁ := next_block u (d := 86+80*u) (by omega) hk hi
    have h₂ := next_block u (d := 85+80*u) (by omega) hk hj
    have h₃ := next_block u (d := 85+80*u) (by omega) hk hl
    refine ⟨8+8*u, ?_⟩
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, sub_mul]
    omega
  have hd : diag (8+4*h) = 86+80*u := by
    rw [show 8+4*h = 7+4*h+1 by omega, diag_succ, (family_coeff h).2]
    unfold u
    omega
  have ho : off (8+4*h) = 85+80*u := by
    rw [show 8+4*h = 7+4*h+1 by omega, off_succ, (family_coeff h).1, (family_coeff h).2]
    unfold u
    omega
  simp only [Deadline,hd,ho,ite_eq_right (show 12+11*familyU h ≠ 0 by omega)]
  exact ⟨ha,ha,ha⟩

end Burning
