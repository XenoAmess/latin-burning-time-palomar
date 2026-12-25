module

public import Burning.GapDefs

@[expose] public section
namespace Burning

private theorem residue_loss {m a b c : ℤ} (hm : 0 ≤ m) (hs : a+b+c = 108*m+8)
    (hu : (b-1-a)%3 = 0) (hv : (b-c)%3 = 0)
    (h : Faces (192*m+13) (132*m+8) a b c 2 (-1) (-1) (-2) 1 1) :
    60*m+4 ≤ c-a ∨ 60*m+4 ≤ b-a := by
  have hh := h (b-1) b b hu (by simp) hv
  unfold Face at hh
  rw [mul_max_of_nonneg _ _ (by decide : (0:ℤ) ≤ 3),
      mul_max_of_nonneg _ _ (by decide : (0:ℤ) ≤ 3),
      le_max_iff, le_max_iff] at hh
  rcases hh with h₁ | h₂ | h₃
  · exfalso
    linarith only [hm,hs,h₁]
  · left
    linarith only [hs,h₂]
  · right
    linarith only [hs,h₃]

/-- At the prescribed phase, the residue sum picks a distinguished block.
The slope comparison for this block alone forces a large size gap. -/
theorem sharp_loss {m a b c : ℤ} (hm : 0 ≤ m) (hs : a+b+c=108*m+8)
    (hab : a≤b) (hbc : b≤c)
    (h₁ : Faces (192*m+13) (132*m+8) a b c 2 (-1) (-1) (-2) 1 1)
    (h₂ : Faces (192*m+13) (132*m+8) b c a 2 (-1) (-1) (-2) 1 1)
    (h₃ : Faces (192*m+13) (132*m+8) c a b 2 (-1) (-1) (-2) 1 1) :
    60*m+4 ≤ c-a := by
  have hd : ((b-1-a)%3=0 ∧ (b-c)%3=0) ∨
      ((c-1-b)%3=0 ∧ (c-a)%3=0) ∨ ((a-1-c)%3=0 ∧ (a-b)%3=0) := by
    rcases (show (b-1-a)%3=0 ∨ (b-1-a)%3=1 ∨ (b-1-a)%3=2 by omega) with ht|ht|ht
    · left
      omega
    · right
      left
      omega
    · right
      right
      omega
  rcases hd with ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩
  · have := residue_loss hm hs hu hv h₁
    omega
  · have := residue_loss hm (show b+c+a = 108*m+8 by omega) hu hv h₂
    omega
  · have := residue_loss hm (show c+a+b = 108*m+8 by omega) hu hv h₃
    omega

end Burning
