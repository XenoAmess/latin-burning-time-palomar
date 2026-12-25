module

public import Burning.WindowDefs
public import Burning.HeightMono
public import Burning.FullSlope

@[expose] public section
namespace Burning

private theorem facet_lower {p a d : ℕ} {q k x t : ℤ} (hq : RangeQ p q)
    (h : k+p*t ≤ (d:ℤ)+p*x-a*q) :
    q*(a-x)+q*t ≤ topLine p a d k q := by
  have he := topLine_z_bound a (d-k) hq (x-t)
  have hc : (d:ℤ)-k+p*(x-t) ≥ a*q := by rw [mul_sub]; omega
  rw [min_eq_left hc, mul_sub, mul_comm (a:ℤ) q] at he
  rw [mul_sub,show topLine p a d k q = topLine p a (d-k) 0 q by
    simp only [topLine,add_zero,sub_sub_eq_add_sub,sub_add_eq_add_sub]]
  omega

private theorem facet_upper {p : ℕ} [NeZero p] (a d : ℕ) (k q : ℤ) :
    ∃ x : ℤ, topLine p a d k q ≤ q*(a-x) ∧
      topLine p a d k q + k ≤ q*(a-x)+((d:ℤ)+p*x-a*q) := by
  obtain ⟨x,hx⟩ := topLine_z_attain (p := p) a (d-k) q
  refine ⟨x,?_⟩
  rw [show topLine p a d k q = topLine p a (d-k) 0 q by
    simp only [topLine,add_zero,sub_sub_eq_add_sub,sub_add_eq_add_sub]]
  rw [← hx,mul_sub,mul_comm q (a:ℤ)]
  omega

private theorem facet_at_min {p a b c d e f : ℕ} {i j l : ℤ}
    (hi : RangeQ p i) (hj : RangeQ p j) (hl : RangeQ p l) (hs : i+j+l = p)
    (x y z : ℤ)
    (hc : let k := min ((d:ℤ)+p*x-a*i) (min ((e:ℤ)+p*y-b*j) ((f:ℤ)+p*z-c*l)) % p
          topLine p a d k i + topLine p b e k j + topLine p c f k l ≤ (d:ℤ)+e+f-k) :
    i*(a-x) + j*(b-y) + l*(c-z) +
      min ((d:ℤ)+p*x-a*i) (min ((e:ℤ)+p*y-b*j) ((f:ℤ)+p*z-c*l)) ≤ (d:ℤ)+e+f := by
  let m := min ((d:ℤ)+p*x-a*i) (min ((e:ℤ)+p*y-b*j) ((f:ℤ)+p*z-c*l))
  let k := m % p
  change topLine p a d k i + topLine p b e k j + topLine p c f k l ≤ (d:ℤ)+e+f-k at hc
  let t := m / p
  have hm : k+p*t = m := Int.emod_add_mul_ediv m p
  have ha := facet_lower (a := a) (d := d) (x := x) (t := t) (k := k) hi
    (hm.le.trans (min_le_left _ _))
  have hb := facet_lower (a := b) (d := e) (x := y) (t := t) (k := k) hj
    (hm.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hf := facet_lower (a := c) (d := f) (x := z) (t := t) (k := k) hl
    (hm.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [← hs,add_mul,add_mul] at hm
  change i*(a-x)+j*(b-y)+l*(c-z)+m ≤ (d:ℤ)+e+f
  omega

/-- For slopes summing to p, the common residue can be eliminated.
The forward implication chooses the residue of the smallest of three
breakpoints. For the reverse implication one breakpoint absorbs the
whole residue, using the first bound of `facet_upper` on the other two. -/
theorem tight_iff_facets {p a b c d e f : ℕ} [NeZero p] {i j l : ℤ}
    (hi : RangeQ p i) (hj : RangeQ p j) (hl : RangeQ p l) (hs : i+j+l = p) :
    Tight p a b c d e f i j l ↔
      ∀ x y z : ℤ, i*(a-x) + j*(b-y) + l*(c-z) +
        min ((d:ℤ)+p*x-a*i) (min ((e:ℤ)+p*y-b*j) ((f:ℤ)+p*z-c*l)) ≤ (d:ℤ)+e+f := by
  constructor
  · intro h x y z
    have hp : (0 : ℤ) < p := Int.natCast_pos.mpr (NeZero.pos _)
    apply facet_at_min hi hj hl hs
    exact h _ (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp)
  · intro h k _ _
    obtain ⟨x,ha,ha'⟩ := facet_upper (p := p) a d k i
    obtain ⟨y,hb,hb'⟩ := facet_upper (p := p) b e k j
    obtain ⟨z,hc,hc'⟩ := facet_upper (p := p) c f k l
    specialize h x y z
    omega

/-- The residue of the smallest breakpoint is one of three values,
independent of the choice of integer lifts. Testing these suffices. -/
theorem tight_iff_three {p a b c d e f : ℕ} [NeZero p] {i j l : ℤ}
    (hi : RangeQ p i) (hj : RangeQ p j) (hl : RangeQ p l) (hs : i+j+l = p) :
    Tight p a b c d e f i j l ↔
      ∀ k : ℤ, (k = ((d:ℤ)-a*i)%p ∨ k = ((e:ℤ)-b*j)%p ∨ k = ((f:ℤ)-c*l)%p) →
        topLine p a d k i + topLine p b e k j + topLine p c f k l ≤ (d:ℤ)+e+f-k := by
  constructor
  · intro h k hk
    have hp : (0 : ℤ) < p := Int.natCast_pos.mpr (NeZero.pos _)
    rcases hk with rfl|rfl|rfl <;>
      exact h _ (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp)
  · intro h
    apply (tight_iff_facets hi hj hl hs).mpr
    intro x y z
    apply facet_at_min hi hj hl hs
    apply h
    have shift (d a i x : ℤ) : (d+p*x-a*i)%p = (d-a*i)%p := by
      rw [show d+p*x-a*i = d-a*i+p*x by ring,Int.add_mul_emod_self_left]
    rcases min_choice ((d:ℤ)+p*x-a*i) (min ((e:ℤ)+p*y-b*j) ((f:ℤ)+p*z-c*l)) with he|he
    · exact Or.inl ((congrArg (fun m : ℤ => m % p) he).trans (shift ..))
    · right
      rcases min_choice ((e:ℤ)+p*y-b*j) ((f:ℤ)+p*z-c*l) with hf|hf
      · exact Or.inl ((congrArg (fun m : ℤ => m % p) (he.trans hf)).trans (shift ..))
      · exact Or.inr ((congrArg (fun m : ℤ => m % p) (he.trans hf)).trans (shift ..))

end Burning
