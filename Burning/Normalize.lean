module

public import Burning.GapDefs
public import Burning.Facets

@[expose] public section
namespace Burning

private def coord (p u a i x : ℤ) := a-3*x+(3*i-p)*u

private theorem coord_congr (p u a i x : ℤ) :
    (coord p u a i x - (a-p*u)) % 3 = 0 := by
  rw [show coord p u a i x - (a-p*u) = 3*(i*u-x) by unfold coord; ring]
  exact Int.mul_emod_right _ _

private theorem coord_range {p u a X : ℤ} (i : ℤ) (h : (X-(a-p*u))%3 = 0) :
    ∃ x : ℤ, X = coord p u a i x := by
  refine ⟨(a-p*u-X)/3+i*u,?_⟩
  rw [show coord p u a i ((a-p*u-X)/3+i*u) = a-p*u-3*((a-p*u-X)/3) by
    unfold coord; ring]
  omega

private theorem coord_cost (p u a i d D x : ℤ) :
    p * coord p u a i x + (3*i-p)*(a-p*u) - (3*d-D) = D-3*(d+p*x-a*i) := by
  unfold coord
  ring

private theorem coord_sum {p i j l : ℤ} (hsp : Split (3*i-p) (3*j-p) (3*l-p))
    (u a b c D x y z : ℤ) :
    2*(p*(a+b+c)-3*D-3*u) + 2*((3*i-p)*(a-p*u)+(3*j-p)*(b-p*u)+(3*l-p)*(c-p*u))
      + (p+(3*i-p))*coord p u a i x + (p+(3*j-p))*coord p u b j y
      + (p+(3*l-p))*coord p u c l z =
      9*(i*(a-x)+j*(b-y)+l*(c-z))-6*D := by
  have he : (3*i-p)^2+(3*j-p)^2+(3*l-p)^2-p*((3*i-p)+(3*j-p)+(3*l-p)) = 6 := by
    rcases hsp with ⟨hi,hj,hl⟩|⟨hi,hj,hl⟩|⟨hi,hj,hl⟩ <;> rw [hi,hj,hl] <;> ring
  unfold coord
  linarith only [congrArg (fun z : ℤ => z*u) he]

private theorem coord_iff {p i j l : ℤ} (hsp : Split (3*i-p) (3*j-p) (3*l-p))
    (u a b c d e f D x y z : ℤ) :
    Face p (p*(a+b+c)-3*D-3*u) (a-p*u) (b-p*u) (c-p*u)
      (3*i-p) (3*j-p) (3*l-p) (coord p u a i x) (coord p u b j y) (coord p u c l z)
      (3*d-D) (3*e-D) (3*f-D) ↔
    i*(a-x)+j*(b-y)+l*(c-z)+min (d+p*x-a*i) (min (e+p*y-b*j) (f+p*z-c*l)) ≤ D := by
  rw [Face,coord_sum hsp,coord_cost,coord_cost,coord_cost]
  omega

/-- Subtracting a common shift from the three part sizes changes the
facet parameters to three independent congruence classes modulo three. -/
theorem tight_iff_faces {p a b c d e f : ℕ} [NeZero p] {i j l : ℤ}
    (hi : RangeQ p i) (hj : RangeQ p j) (hl : RangeQ p l) (hs : i+j+l = p)
    (u : ℤ) (hsp : Split (3*i-p) (3*j-p) (3*l-p)) :
    let D : ℤ := (d:ℤ)+e+f
    let Z : ℤ := (p:ℤ)*((a:ℤ)+b+c)-3*D-3*u
    Tight p a b c d e f i j l ↔ Faces p Z ((a:ℤ)-p*u) ((b:ℤ)-p*u) ((c:ℤ)-p*u)
      (3*i-p) (3*j-p) (3*l-p) (3*d-D) (3*e-D) (3*f-D) := by
  dsimp only
  rw [tight_iff_facets hi hj hl hs]
  constructor
  · intro h X Y Z hX hY hZ
    obtain ⟨x,rfl⟩ := coord_range i hX
    obtain ⟨y,rfl⟩ := coord_range j hY
    obtain ⟨z,rfl⟩ := coord_range l hZ
    exact (coord_iff hsp _ _ _ _ _ _ _ _ _ _ _).mpr (h x y z)
  · intro h x y z
    apply (coord_iff hsp u _ _ _ _ _ _ _ _ _ _).mp
    exact h _ _ _ (coord_congr ..) (coord_congr ..) (coord_congr ..)

end Burning
