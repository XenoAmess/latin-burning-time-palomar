module

public import Burning.FullSlope
public import Burning.BalancedWin
public import Burning.Slacks
public import Burning.Obstruction
public import Burning.EdgeWindow

@[expose] public section
namespace Burning
variable {p N a b c n : ℕ} [Fact p.Prime]

/-- The scale of the first successful deadline and a bound for the spread
of every allocation passing below the sufficient balanced cutoff. -/
theorem deadline_window (hp : 5 ≤ p) (h : Allocation N a b c) (hd : Deadline p a b c n) :
    scale p*((N:ℤ)-3) ≤ (p:ℤ)*2^n ∧
    ((p:ℤ)*2^n < scale p*((N:ℤ)+7) → (c:ℤ)-a < 27*p) := by
  by_cases ha : a = 0
  · subst a
    obtain ⟨hl,hw⟩ := empty_window hp h hd
    exact ⟨hl, fun hu => by have := hw hu; have := h.2.2.2; omega⟩
  have hw := positive_obstruction hp h (by omega) hd
  refine ⟨?_, balance_gap hp h hw⟩
  have hac := h.1.trans h.2.1
  have := mul_nonneg (Int.natCast_nonneg p) (show 0 ≤ (c:ℤ)-a by omega)
  linarith only [this,hw]

omit [Fact p.Prime] in
theorem critical_ranges (hp : 5 ≤ p) {i j l : ℤ} (hs : Critical p i j l) :
    RangeQ p i ∧ RangeQ p j ∧ RangeQ p l := by
  unfold Critical at hs
  unfold RangeQ
  omega

omit [Fact p.Prime] in
private theorem required {d e f : ℕ} (hp : 5 ≤ p) (h : AllCheck p a b c d e f) :
    CriticalCheck p a b c d e f := by
  intro i j l hs k hk hk'
  obtain ⟨hi,hj,hl⟩ := critical_ranges hp hs
  obtain ⟨x,_,_,_,ht⟩ := h k hk hk' i j l hi hj hl hs.1.le
  rw [show (p:ℤ)-i-j-l=0 by have := hs.1; omega, zero_mul, add_zero] at ht
  exact ht

omit [Fact p.Prime] in
theorem critical_necessary (hp : 5 ≤ p) (ha : 0 < a) (hd : Deadline p a b c n) :
    CriticalDeadline p a b c n := by
  simp only [Deadline,ite_eq_right ha.ne'] at hd
  exact ⟨required hp hd.1, required hp hd.2.1, required hp hd.2.2⟩

private theorem reduce_check (hp : 5 ≤ p) (hN : 120*(p:ℤ)^2 ≤ N)
    (hlow : scale p*((N:ℤ)-3) ≤ (p:ℤ)*2^n) (hsum : a+b+c=N)
    (ha : |3*(a:ℤ)-N| ≤ 54*p) (hb : |3*(b:ℤ)-N| ≤ 54*p) (hc : |3*(c:ℤ)-N| ≤ 54*p)
    (h : CriticalCheck p a b c (diag n) (off n) (off n)) :
    AllCheck p a b c (diag n) (off n) (off n) := by
  intro k hk hk' i j l hi hj hl hs
  have he : (2:ℤ)^n = (diag n:ℤ)+off n+off n := by
    have ht : (diag n:ℤ)+2*off n = 2^n := by exact_mod_cast diag_add_two_off n
    omega
  rw [he] at hlow
  have := diag_parity n
  apply safe_slopes hp (by omega) k hi hj hl hs
  · have h₁ := (individual_margin hp hN ha hi).trans hlow
    have h₂ := (individual_margin hp hN hb hj).trans hlow
    have h₃ := (individual_margin hp hN hc hl).trans hlow
    rw [mul_sub]
    omega
  by_cases hcrit : Critical p i j l
  · exact .inr ⟨hcrit.1,h i j l hcrit k hk hk'⟩
  left
  linarith only [gap_margin hp hN ha hb hc hsum hi hj hl hs hcrit,hlow]

/-- Three slope triples per target suffice in the near-balanced range. -/
theorem critical_deadline (hp : 5 ≤ p) (hN : 120*(p:ℤ)^2 ≤ N)
    (hlow : scale p*((N:ℤ)-3) ≤ (p:ℤ)*2^n) (h : Allocation N a b c)
    (hw : (c:ℤ)-a < 27*p) :
    Deadline p a b c n ↔ CriticalDeadline p a b c n := by
  obtain ⟨hab,hbc,_,hs⟩ := h
  have hv : (p:ℤ) ≤ (p:ℤ)^2 := by nlinarith
  have ha : 0 < a := by omega
  refine ⟨critical_necessary hp ha,?_⟩
  rintro ⟨h₁,h₂,h₃⟩
  simp only [Deadline,ite_eq_right ha.ne']
  exact ⟨reduce_check hp hN hlow hs (abs_le.mpr (by omega)) (abs_le.mpr (by omega)) (abs_le.mpr (by omega)) h₁,
    reduce_check hp hN hlow (by omega) (abs_le.mpr (by omega)) (abs_le.mpr (by omega)) (abs_le.mpr (by omega)) h₂,
    reduce_check hp hN hlow (by omega) (abs_le.mpr (by omega)) (abs_le.mpr (by omega)) (abs_le.mpr (by omega)) h₃⟩

end Burning
