module

public import Burning.GapDefs

@[expose] public section
namespace Burning

private theorem face_add {p Z a b c i j l x y z e f g : ℤ} (hs : Split i j l)
    (h : Face p Z a b c i j l x y z e f g) (s : ℤ) :
    Face p Z a b c i j l (x+s) (y+s) (z+s) e f g := by
  have he : i+j+l = 0 := by unfold Split at hs; omega
  unfold Face at h ⊢
  rw [show p*(x+s)+i*a-e = p*x+i*a-e+p*s by ring,
      show p*(y+s)+j*b-f = p*y+j*b-f+p*s by ring,
      show p*(z+s)+l*c-g = p*z+l*c-g+p*s by ring,
      max_add_add_right, max_add_add_right]
  linarith only [h, congrArg (fun t => t*s) he]

private theorem far_face {p Z a b c i j l x y z e f g : ℤ}
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hbudget : 2*Z + 2*(2*c-a-b) - 4*(p-1) ≤ 3*(-c-1))
    (hs : Split i j l) (he : e ≤ 1) (hf : f ≤ 1) (hg : g ≤ 1)
    (hmax : max x (max y z) = 0) (hsum : x+y+z ≤ -4) :
    Face p Z a b c i j l x y z e f g := by
  have ho : i*a+j*b+l*c ≤ 2*c-a-b := by
    rcases hs with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
  have hw : (p+i)*x + (p+j)*y + (p+l)*z ≤ -4*(p-1) := by
    have hu := mul_le_mul_of_nonneg_left hsum (show 0 ≤ p-1 by omega)
    have hx : x ≤ 0 := by omega
    have hy : y ≤ 0 := by omega
    have hz : z ≤ 0 := by omega
    rcases hs with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      linarith only [hu,hx,hy,hz]
  have hr : -c-1 ≤ max (p*x+i*a-e) (max (p*y+j*b-f) (p*z+l*c-g)) := by
    have ht : x = 0 ∨ y = 0 ∨ z = 0 := by omega
    rcases hs with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      rcases ht with rfl|rfl|rfl <;> simp only [mul_zero] <;> omega
  unfold Face
  linarith only [ho,hw,hr,hbudget]

/-- At the winning allocation the normalized coordinates either form the
single close triple (-1,0,0), or have total at most -4. -/
theorem sharp_win {m i j l e f g : ℤ} (hm : 0 ≤ m) (hs : Split i j l) (he : e ≤ 1)
    (hf : f ≤ 1) (hg : g ≤ 1) :
    Faces (192*m+13) (132*m+8) (6*m) (36*m+4) (66*m+4) i j l e f g := by
  intro x y z hx hy hz
  let M := max x (max y z)
  have hc : (x-M = -1 ∧ y-M = 0 ∧ z-M = 0) ∨ (x-M)+(y-M)+(z-M) ≤ -4 := by
    unfold M
    omega
  have hu : max (x-M) (max (y-M) (z-M)) = 0 := by unfold M; omega
  suffices h : Face (192*m+13) (132*m+8) (6*m) (36*m+4) (66*m+4)
      i j l (x-M) (y-M) (z-M) e f g by
    simpa only [sub_add_cancel] using face_add hs h M
  rcases hc with ⟨h₁,h₂,h₃⟩|ht
  · rw [h₁,h₂,h₃]
    unfold Face
    rcases hs with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
  exact far_face (by omega) (by omega) (by omega) (by omega) (by omega) hs he hf hg hu ht

end Burning
