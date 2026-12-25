module

public import Burning.WindowDefs
public import Burning.Slopes

@[expose] public section
namespace Burning

private theorem safe_tilt {p a d : ℕ} [NeZero p] {k i x : ℤ}
    (hi : RangeQ p i) (hd : (d:ℤ) ≤ k+p*x) :
    (p:ℤ)*(topLine p a d k i - i*x) ≤ (a:ℤ)*wtQ p i := by
  have h := (topLine_scaled_bounds a d k i hi).2
  unfold wtQ
  linarith only [h, mul_le_mul_of_nonneg_left hd hi.1]

private theorem safe_part {p A d D a w : ℤ} (hp : 0 < p) (hd : D-2 ≤ 3*d)
    (ht : p*A ≤ a*w) (hi : 3*a*w ≤ p*(D-2)) : A ≤ d := by
  apply le_of_mul_le_mul_left _ hp
  linarith only [ht, hi, mul_le_mul_of_nonneg_left hd hp.le]

private theorem safe_total {p A B C i j l d e f k x a b c u v w : ℤ}
    (hp : 0 < p) (hb : 3*(k+p*x) ≤ d+e+f+3*p)
    (ha : p*(A-i*x) ≤ a*u) (hb' : p*(B-j*x) ≤ b*v) (hc : p*(C-l*x) ≤ c*w)
    (ht : 3*(a*u+b*v+c*w)+3*p^2 ≤ 2*p*(d+e+f)) :
    A+B+C+(p-i-j-l)*x ≤ d+e+f-k := by
  apply le_of_mul_le_mul_left _ hp
  linarith only [ha,hb',hc,ht,mul_le_mul_of_nonneg_left hb hp.le]

/-- For each residue choose the first representative at or above the
largest slot count. All linear correction terms in the individual
constraints are then nonpositive. -/
theorem safe_slopes {p a b c d e f : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hclose : d≤e+1 ∧ e≤d+1 ∧ e≤f+1 ∧ f≤e+1 ∧ f≤d+1 ∧ d≤f+1)
    (k : ℤ) {i j l : ℤ} (hi : RangeQ p i) (hj : RangeQ p j) (hl : RangeQ p l)
    (_hs : i+j+l ≤ p)
    (hind : 3*(a:ℤ)*wtQ p i ≤ (p:ℤ)*((d:ℤ)+e+f-2) ∧
        3*(b:ℤ)*wtQ p j ≤ (p:ℤ)*((d:ℤ)+e+f-2) ∧
        3*(c:ℤ)*wtQ p l ≤ (p:ℤ)*((d:ℤ)+e+f-2))
    (ht : 3*((a:ℤ)*wtQ p i + b*wtQ p j + c*wtQ p l) + 3*(p:ℤ)^2 ≤ 2*(p:ℤ)*((d:ℤ)+e+f) ∨
      (i+j+l=p ∧ topLine p a d k i + topLine p b e k j + topLine p c f k l ≤ (d:ℤ)+e+f-k)) :
    ∃ x : ℤ, topLine p a d k i - i*x ≤ d ∧ topLine p b e k j - j*x ≤ e ∧
      topLine p c f k l - l*x ≤ f ∧ topLine p a d k i + topLine p b e k j +
        topLine p c f k l + ((p : ℤ)-i-j-l)*x ≤ (d:ℤ)+e+f-k := by
  have hp' : (0:ℤ) < p := by omega
  let m := max (d:ℤ) (max e f)
  let x := (m-1-k)/p + 1
  have hb : m ≤ k+p*x ∧ k+p*x ≤ m+p-1 := by
    have hu := Int.emod_lt_of_pos (m-1-k) hp'
    have hl' := Int.emod_nonneg (m-1-k) hp'.ne'
    have he := Int.emod_add_mul_ediv (m-1-k) p
    unfold x
    rw [mul_add,mul_one]
    omega
  unfold m at hb
  have ha := safe_tilt (a:=a) (d:=d) (k:=k) (x:=x) hi (by omega)
  have he := safe_tilt (a:=b) (d:=e) (k:=k) (x:=x) hj (by omega)
  have hf := safe_tilt (a:=c) (d:=f) (k:=k) (x:=x) hl (by omega)
  refine ⟨x, safe_part hp' (by omega) ha hind.1, safe_part hp' (by omega) he hind.2.1,
    safe_part hp' (by omega) hf hind.2.2, ?_⟩
  rcases ht with ht|⟨hs,ht⟩
  · exact safe_total hp' (by omega) ha he hf ht
  · rwa [show (p:ℤ)-i-j-l = 0 by omega, zero_mul, add_zero]

variable {p N : ℕ} [Fact p.Prime]

private theorem scale_padding (hp : 5 ≤ p) :
    2*(p:ℤ) ≤ 5*scale p ∧ 3*(p:ℤ)^2 ≤ 10*scale p := by
  have he := scale_eq hp
  have hp' : (5:ℤ) ≤ p := by omega
  constructor <;> nlinarith

private theorem scale_weight (hp : 5 ≤ p) (q : ℤ) : wtQ p q ≤ scale p := by
  have h : wtQ p q ≤ halfProd p := le_halfProd p q
  have h₁ := (halfProd_bounds p).2
  have h₂ := scale_eq hp
  have h₃ := scale_pos hp
  omega

omit [Fact p.Prime] in
private theorem round_up {a : ℕ} {i : ℤ} (ha : 3*a ≤ N+2) (hi : RangeQ p i) :
    3*(a:ℤ)*wtQ p i ≤ ((N:ℤ)+2)*wtQ p i :=
  mul_le_mul_of_nonneg_right (by omega) (mul_nonneg hi.1 (sub_nonneg.mpr hi.2))

private theorem balanced_part {a : ℕ} {i D : ℤ} (hp : 5 ≤ p)
    (ha : 3*a ≤ N+2) (hi : RangeQ p i) (hbig : scale p*((N:ℤ)+7) ≤ (p:ℤ)*D) :
    3*(a:ℤ)*wtQ p i ≤ (p:ℤ)*(D-2) := by
  have h := (round_up ha hi).trans (mul_le_mul_of_nonneg_left (scale_weight hp i)
    (show (0:ℤ) ≤ N+2 by omega))
  linarith only [h, hbig, (scale_padding hp).1]

private theorem balanced_check {a b c d e f : ℕ} (hp : 5 ≤ p)
    (hclose : d≤e+1 ∧ e≤d+1 ∧ e≤f+1 ∧ f≤e+1 ∧ f≤d+1 ∧ d≤f+1)
    (hbig : scale p*((N:ℤ)+7) ≤ (p:ℤ)*((d:ℤ)+e+f))
    (ha : 3*a ≤ N+2) (hb : 3*b ≤ N+2) (hc : 3*c ≤ N+2) :
    AllCheck p a b c d e f := by
  intro k _ _ i j l hi hj hl hs
  refine safe_slopes hp hclose k hi hj hl hs
    ⟨balanced_part hp ha hi hbig, balanced_part hp hb hj hbig,
      balanced_part hp hc hl hbig⟩ (Or.inl ?_)
  have hg := mul_le_mul_of_nonneg_left (slopes_max hp hs).1 (show (0:ℤ) ≤ N+2 by omega)
  linarith only [hbig, hg, round_up ha hi, round_up hb hj, round_up hc hl, (scale_padding hp).2]

/-- At sufficiently large deadlines a balanced allocation always succeeds. -/
theorem balanced_win {n : ℕ} (hp : 5 ≤ p) (hN : 3 ≤ N)
    (hbig : scale p*((N:ℤ)+7) ≤ (p:ℤ)*2^n) :
    Deadline p (N/3) ((N+1)/3) ((N+2)/3) n := by
  have hd := diag_parity n
  have hc : diag n ≤ off n+1 ∧ off n ≤ diag n+1 ∧ off n ≤ off n+1 ∧
      off n ≤ off n+1 ∧ off n ≤ diag n+1 ∧ diag n ≤ off n+1 := by omega
  have he : (2:ℤ)^n = (diag n:ℤ) + off n + off n := by
    have := diag_add_two_off n
    rw [show (2:ℤ)^n = ((2^n:ℕ):ℤ) by simp]
    omega
  rw [he] at hbig
  simp only [Deadline, ite_eq_right (show N/3 ≠ 0 by omega)]
  refine ⟨?_,?_,?_⟩ <;> exact balanced_check hp hc hbig (by omega) (by omega) (by omega)

end Burning
