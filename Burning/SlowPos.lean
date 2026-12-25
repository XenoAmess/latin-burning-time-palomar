module

public import Burning.HeightMono

@[expose] public section

namespace Burning

variable {p : ℕ} [NeZero p]

/-- Shifting the net sum by the common number of expanded slots absorbs
the linear tilt in the intercept. -/
private theorem absorb_tilt (a : ℕ) (d k q x : ℤ) :
    topLine p a d k q - q*x = topLine p a (d - (k + p*x)) 0 q := by
  have hp : (p : ℤ) ≠ 0 := (Int.natCast_pos.mpr (NeZero.pos _)).ne'
  simp only [topLine, add_zero]
  rw [show (a:ℤ)*q - (d-(k+p*x)) = a*q-d+k+p*x by omega,
      Int.add_mul_ediv_left _ _ hp, Int.add_mul_emod_self_left, mul_add]
  omega

/-- The amount by which the zero-net height can grow is bounded by the
positive part of the requested net sum. -/
private theorem tilt_bound (a : ℕ) (d k x : ℤ) {q : ℤ} (hq : RangeQ p q) :
    topLine p a d k q - q*x ≤ ht p a + max (d - (k+p*x)) 0 := by
  rw [absorb_tilt, ht]
  obtain ⟨z,hz⟩ := topLine_z_attain (p := p) a (d - (k+p*x)) q
  have h := height_bound (a := a) (m := 0) hq z
  omega

/-- Choose the largest integer B = k + p*x below the upper endpoint.
The two budget inequalities put it above both lower endpoints. -/
private theorem in_budget {D s h : ℤ} (k : ℤ)
    (hb : s+h+p-1 ≤ D ∧ 3*s+2*p-2 ≤ 2*D) :
    ∃ x : ℤ, h ≤ k+p*x ∧ s ≤ 2*(k+p*x) ∧ k+p*x ≤ D-s := by
  have hp : (0 : ℤ) < p := Int.natCast_pos.mpr (NeZero.pos _)
  have hu := Int.emod_lt_of_pos (D-s-k) hp
  have hl := Int.emod_nonneg (D-s-k) hp.ne'
  have he := Int.emod_add_mul_ediv (D-s-k) p
  exact ⟨(D-s-k)/p, by omega⟩

/-- A common representative B of every residue suffices for all checks.
When the three slot counts differ by at most one, an integral B is at most
all three or at least all three. No ordering of the parts is needed. -/
theorem slow_positive {a b c d e f : ℕ} {h : ℤ}
    (hh : ht p a ≤ h ∧ ht p b ≤ h ∧ ht p c ≤ h)
    (hmin : h ≤ d ∧ h ≤ e ∧ h ≤ f)
    (hclose : d≤e+1 ∧ e≤d+1 ∧ e≤f+1 ∧ f≤e+1 ∧ f≤d+1 ∧ d≤f+1)
    (hbudget : let s := ht p a + ht p b + ht p c
               s + h + p - 1 ≤ (d:ℤ)+e+f ∧ 3*s + 2*p - 2 ≤ 2*((d:ℤ)+e+f)) :
    AllCheck p a b c d e f := by
  intro k _ _ i j l hi hj hl _
  obtain ⟨x,hx,hs,hb⟩ := in_budget (p := p) k hbudget
  have ha := tilt_bound a d k x hi
  have he := tilt_bound b e k x hj
  have hf := tilt_bound c f k x hl
  refine ⟨x, by omega, by omega, by omega, ?_⟩
  rw [sub_mul, sub_mul, sub_mul]
  have hm : (k+p*x ≤ d ∧ k+p*x ≤ e ∧ k+p*x ≤ f) ∨
      (d ≤ k+p*x ∧ e ≤ k+p*x ∧ f ≤ k+p*x) := by omega
  rcases hm with hm|hm <;> omega

end Burning
