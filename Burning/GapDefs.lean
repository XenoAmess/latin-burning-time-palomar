module

public import Burning.FullSlope

@[expose] public section
namespace Burning

/-- Critical-slope comparison after removal of a common shift. -/
def Face (p Z a b c i j l x y z e f g : ℤ) : Prop :=
  2*Z + 2*(i*a+j*b+l*c) + (p+i)*x + (p+j)*y + (p+l)*z ≤
    3 * max (p*x+i*a-e) (max (p*y+j*b-f) (p*z+l*c-g))

def Faces (p Z a b c i j l e f g : ℤ) : Prop :=
  ∀ x y z : ℤ, (x-a)%3 = 0 → (y-b)%3 = 0 → (z-c)%3 = 0 →
    Face p Z a b c i j l x y z e f g

def Split (i j l : ℤ) : Prop :=
  (i = 2 ∧ j = -1 ∧ l = -1) ∨ (i = -1 ∧ j = 2 ∧ l = -1) ∨ (i = -1 ∧ j = -1 ∧ l = 2)

def FarPhase (p m n u : ℕ) : Prop :=
  p = 192*m+13 ∧ n%2 = 1 ∧
  16*(2:ℤ)^n = 3*(p:ℤ)^2+5 + 16*((p:ℤ)^2-1)*u

end Burning
