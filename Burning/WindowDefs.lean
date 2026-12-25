module

public import Burning.Bounds

@[expose] public section
namespace Burning

def scale (p : ℕ) : ℤ := ((p:ℤ)^2-1)/3
def wtQ (p : ℕ) (i : ℤ) : ℤ := i*(p-i)
def Critical (p : ℕ) (i j l : ℤ) : Prop :=
  i+j+l = p ∧ ((p:ℤ)/3 ≤ i ∧ i ≤ (p:ℤ)/3+1) ∧
  ((p:ℤ)/3 ≤ j ∧ j ≤ (p:ℤ)/3+1) ∧ ((p:ℤ)/3 ≤ l ∧ l ≤ (p:ℤ)/3+1)

variable {p : ℕ} [Fact p.Prime]
theorem scale_cases (hp : 5 ≤ p) :
    (p:ℤ)=3*((p:ℤ)/3)+1 ∨ (p:ℤ)=3*((p:ℤ)/3)+2 := by
  have h : ¬ 3 ∣ p := fun e => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (Fact.out : p.Prime)).mp e
    omega
  omega

theorem scale_eq (hp : 5 ≤ p) : 3*scale p = (p:ℤ)^2-1 := by
  have h : 3 ∣ (p:ℤ)^2-1 := by
    rcases scale_cases hp with e|e
    · refine ⟨((p:ℤ)/3)*(3*((p:ℤ)/3)+2),?_⟩
      nlinarith [congrArg (fun x : ℤ => x^2) e]
    · refine ⟨((p:ℤ)/3)*(3*((p:ℤ)/3)+4)+1,?_⟩
      nlinarith [congrArg (fun x : ℤ => x^2) e]
  unfold scale
  omega

theorem scale_pos (hp : 5 ≤ p) : 0 < scale p := by
  have h := scale_eq hp
  have h' : (5:ℤ) ≤ p := by omega
  nlinarith

end Burning
