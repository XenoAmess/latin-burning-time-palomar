module

public import Burning.GapDefs

@[expose] public section
namespace Burning

/-- At the chosen phase, the excess over the lower cutoff is
nonnegative, but doubling the cutoff already exceeds the deadline. -/
theorem phase_bounds {p m n u N : ℕ} [Fact p.Prime] (hf : FarPhase p m n u)
    (hu : 40*p ≤ u) (hN : N = 3*p*u+108*m+8) :
    120*(p:ℤ)^2 ≤ N ∧ scale p*((N:ℤ)-3) ≤ (p:ℤ)*2^n ∧
    (p:ℤ)*2^n < scale p*((N:ℤ)+7) ∧ (p:ℤ)*2^n < 2*scale p*((N:ℤ)-3) ∧
    (p:ℤ)*N-3*2^n-3*u = 132*(m:ℤ)+8 := by
  obtain ⟨hp,_,hphase⟩ := hf
  have hp5 : 5 ≤ p := by omega
  have hA := scale_eq hp5
  have hpos := scale_pos hp5
  have h₁ : (p:ℤ) = 192*m+13 := by exact_mod_cast hp
  have h₂ : (N:ℤ) = 3*(p:ℤ)*u+108*m+8 := by exact_mod_cast hN
  have hm : (0:ℤ) ≤ m := by omega
  have hsize : 120*(p:ℤ)^2 ≤ N := by
    have hu' := mul_le_mul_of_nonneg_left (show 40*(p:ℤ) ≤ u by omega)
      (by omega : (0:ℤ) ≤ p)
    linarith only [hu',h₂,hm]
  have excess : (p:ℤ)*N-3*2^n-3*u = 132*(m:ℤ)+8 := by
    rw [h₂, h₁]
    rw [h₁] at hphase
    linarith only [hphase]
  have residual :
      3*((p:ℤ)*2^n - scale p*N) = 108*(m:ℤ)+8 - p*(132*(m:ℤ)+8) := by
    have e₁ := congrArg (fun z : ℤ => (p:ℤ)*z) excess
    have e₂ := congrArg (fun z : ℤ => z*N) hA
    linarith only [e₁,e₂,h₂]
  have lower : scale p*((N:ℤ)-3) ≤ (p:ℤ)*2^n := by
    rw [h₁] at residual hA ⊢
    linarith only [residual,hA,hm,sq_nonneg (m:ℤ)]
  have upper : (p:ℤ)*2^n < scale p*N := by
    rw [h₁] at residual ⊢
    linarith only [residual,hm,sq_nonneg (m:ℤ)]
  have large : 6 < N := by omega
  have gap := mul_lt_mul_of_pos_left (show (6:ℤ) < N by omega) hpos
  exact ⟨hsize, lower, by linarith only [upper,hpos],
    by linarith only [upper,gap], excess⟩

end Burning
