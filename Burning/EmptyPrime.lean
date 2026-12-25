module

public import Burning.Common
public import Burning.TopLine
public import Burning.Cost

@[expose] public section

open scoped Pointwise
namespace Burning
variable {p : ℕ} [NeZero p]
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

omit [Fintype J] [Fintype K] in
/-- With an empty first part every slot of that type must split.
A slot of either occupied type cannot split. -/
private theorem supply_empty [IsEmpty I] (d e f : ℕ)
    (w : I → ZMod p) (v : J → ZMod p) (u : K → ZMod p) :
    Supply d e f w v u ↔
      v ∈ e • units p J + -(d • units p J) ∧ u ∈ f • units p K + -(d • units p K) := by
  constructor
  · rintro ⟨a,b,c,ha,_,_,hw,hv,hu⟩
    obtain ⟨s,t,hs,ht,_⟩ := (signed_units_iff _ _ _ _ _).mp hw
    simp only [Finset.univ_eq_empty,Finset.sum_empty] at hs ht
    have ea : a = d := by omega
    have eb : b = 0 := by omega
    have ec : c = 0 := by omega
    subst a b c
    simpa using And.intro hv hu
  · rintro ⟨hv,hu⟩
    refine ⟨d,0,0,le_rfl,Nat.zero_le _,Nat.zero_le _,?_,by simpa using hv,by simpa using hu⟩
    apply (signed_units_iff _ _ _ _ _).mpr
    exact ⟨0,0,by simp,by simp,fun i => isEmptyElim i⟩

private theorem supply_cost_empty [IsEmpty I] [Nonempty J] [Nonempty K] (d e f : ℕ)
    (w : I → ZMod p) (v : J → ZMod p) (u : K → ZMod p)
    (hv : Valid v e d) (hu : Valid u f d) :
    Supply d e f w v u ↔
      ∀ q : ℤ, RangeQ p q → line v e d q ≤ e ∧ line u f d q ≤ f := by
  rw [supply_empty, cost_iff (x := 0) hv (by simp), cost_iff (x := 0) hu (by simp)]
  simp only [mul_zero,sub_zero]
  constructor
  · exact fun ⟨h1,h2⟩ q hq => ⟨h1 q hq.1 hq.2,h2 q hq.1 hq.2⟩
  · exact fun h => ⟨fun q hl hr => (h q ⟨hl,hr⟩).1,fun q hl hr => (h q ⟨hl,hr⟩).2⟩

/-- A missing part forces the common residue and eliminates the free translation
of the three costs. The remaining two inequalities can be optimized separately. -/
theorem allSupply_empty {p : ℕ} [NeZero p] (I J K : Type)
    [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    [IsEmpty I] [Nonempty J] [Nonempty K] (d e f : ℕ) :
    AllSupply p I J K d e f ↔ EmptyCheck p (Fintype.card J) (Fintype.card K) d e f := by
  constructor
  · intro h q hq
    obtain ⟨v,hv,hev⟩ := topLine_attain J e d q hq
    obtain ⟨u,hu,heu⟩ := topLine_attain K f d q hq
    have hp : (0 : ℤ) < p := Int.natCast_pos.mpr (NeZero.pos _)
    have hs := h ((d : ℤ) % p) (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp)
      0 v u (by rw [Valid,Int.add_emod_emod]; simp [mass])
      (by rwa [Valid,Int.add_emod_emod]) (by rwa [Valid,Int.add_emod_emod])
    rw [← hev, ← heu]
    exact (supply_cost_empty d e f 0 v u hv hu).mp hs q hq
  · intro h k _ _ w v u hw hv hu
    have hkd : (d : ℤ) ≡ k [ZMOD (p : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      apply Int.dvd_of_emod_eq_zero
      simpa [Valid,mass,sub_eq_add_neg,add_comm] using hw
    have hv' : Valid v e d := Eq.trans (hkd.add_left (mass v - e)) hv
    have hu' : Valid u f d := Eq.trans (hkd.add_left (mass u - f)) hu
    apply (supply_cost_empty d e f w v u hv' hu').mpr
    intro q hq
    exact ⟨(topLine_bound hv' hq).trans (h q hq).1, (topLine_bound hu' hq).trans (h q hq).2⟩

end Burning
