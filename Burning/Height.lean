module

public import Burning.Common
public import Burning.Peak

@[expose] public section
namespace Burning

noncomputable def height (p a : ℕ) (m : ℤ) : ℤ :=
  Classical.choose (peak_exists p (topLine p a m 0) 0)

theorem height_spec (p a : ℕ) (m : ℤ) :
    (∀ q, RangeQ p q → topLine p a m 0 q ≤ height p a m) ∧
    ∃ q, RangeQ p q ∧ topLine p a m 0 q = height p a m := by
  obtain ⟨h,g⟩ : Peak p (topLine p a m 0) 0 (height p a m) :=
    Classical.choose_spec (peak_exists p (topLine p a m 0) 0)
  simp only [mul_zero, sub_zero] at h g
  obtain ⟨q,hl,hr,e⟩ := g
  exact ⟨fun i hi => h i hi.1 hi.2, q, ⟨hl,hr⟩, e⟩

noncomputable def ht (p a : ℕ) : ℤ := height p a 0
noncomputable def gt (p a : ℕ) : ℤ := height p a 1

end Burning
