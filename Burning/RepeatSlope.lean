module

public import Burning.Reduced

@[expose] public section
namespace Burning

/-- Translating a lift by its slope times u moves all three breakpoints
by the same amount. The linear part gains twice that amount. -/
private theorem translated_facet {p : ℕ} {i j l u w : ℤ}
    (hw : (wtQ p i + wtQ p j + wtQ p l)*u = 2*w)
    (a b c d e f x y z : ℤ) :
    (i*(a+p*u-(x+i*u)) + j*(b+p*u-(y+j*u)) + l*(c+p*u-(z+l*u)) +
      min (d+w+p*(x+i*u)-(a+p*u)*i)
        (min (e+w+p*(y+j*u)-(b+p*u)*j) (f+w+p*(z+l*u)-(c+p*u)*l)) ≤
        d+w+(e+w)+(f+w)) ↔
    i*(a-x)+j*(b-y)+l*(c-z) +
      min (d+p*x-a*i) (min (e+p*y-b*j) (f+p*z-c*l)) ≤ d+e+f := by
  have he : i*(a+p*u-(x+i*u)) + j*(b+p*u-(y+j*u)) + l*(c+p*u-(z+l*u)) =
      i*(a-x)+j*(b-y)+l*(c-z)+2*w := by
    rw [← hw]
    unfold wtQ
    ring
  have hb (a d i x : ℤ) : d+w+p*(x+i*u)-(a+p*u)*i = d+p*x-a*i+w := by ring
  rw [he,hb,hb,hb,min_add_add_right,min_add_add_right]
  omega

private theorem repeat_check {p u d e d' e' : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hd : (d':ℤ) = d + scale p*u) (he : (e':ℤ) = e + scale p*u) (a b c : ℕ) :
    CriticalCheck p (a+p*u) (b+p*u) (c+p*u) d' e' e' ↔
      CriticalCheck p a b c d e e := by
  unfold CriticalCheck
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun l => ?_
  apply imp_congr_right
  intro hc
  obtain ⟨hi,hj,hl⟩ := critical_ranges hp hc
  have hw : (wtQ p i + wtQ p j + wtQ p l)*(u:ℤ) = 2*(scale p*u) := by
    rw [((slopes_max hp hc.1.le).2.mpr hc),mul_assoc]
  rw [tight_iff_facets hi hj hl hc.1, tight_iff_facets hi hj hl hc.1]
  simp only [Nat.cast_add,Nat.cast_mul,hd,he]
  constructor
  · intro h x y z
    exact (translated_facet hw a b c d e e x y z).mp (h _ _ _)
  · intro h x y z
    have ht := (translated_facet hw a b c d e e (x-i*u) (y-j*u) (z-l*u)).mpr (h _ _ _)
    simpa only [sub_add_cancel] using ht

/-- A common increase of p times u seeds in each part preserves every
critical test when the number of penultimate slots rises by 3 scale(p) u. -/
theorem repeat_critical {p a b c n n' u : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (he : (2:ℤ)^n' = 2^n + 3 * scale p * u) :
    CriticalDeadline p (a+p*u) (b+p*u) (c+p*u) n' ↔ CriticalDeadline p a b c n := by
  have hs (k : ℕ) : (diag k:ℤ)+2*(off k:ℤ) = 2^k := by
    exact_mod_cast diag_add_two_off k
  have hn := hs n
  have hn' := hs n'
  have ht := diag_parity n
  have ht' := diag_parity n'
  rw [mul_assoc] at he
  have hd : (diag n':ℤ) = diag n + scale p*u := by omega
  have ho : (off n':ℤ) = off n + scale p*u := by omega
  exact and_congr (repeat_check hp hd ho a b c)
    (and_congr (repeat_check hp hd ho b c a) (repeat_check hp hd ho c a b))

end Burning
