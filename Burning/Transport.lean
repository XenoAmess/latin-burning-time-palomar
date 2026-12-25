module

public import Burning.Basic
public import Burning.Units
public import Mathlib.Algebra.Module.Basic

@[expose] public section

/-!
Transport the signed sumset of a seed block to coefficient space. A block
may be empty, so its image under the coordinate sum need only be contained
in the singleton recording the difference of the slot counts.
-/
open scoped Pointwise
namespace Burning
variable {p : ℕ} [NeZero p] {I : Type} [Fintype I] [DecidableEq I]
variable {G : Type} [AddCommGroup G] [Module (ZMod p) G]

def evalBlock (f : I → G) (x : I → ZMod p) : G :=
  ∑ i, x i • f i

theorem eval_iff (f : I → G) (v : G) (u w : ℕ) :
    v ∈ u • Set.range f + -(w • Set.range f) ↔
      ∃ x : I → ZMod p, x ∈ u • units p I + -(w • units p I) ∧
        evalBlock (p := p) f x = v := by
  let e : (I → ZMod p) →+ G := AddMonoidHom.mk' (evalBlock (p:=p) f)
    (fun _ _ => by simp [evalBlock, add_smul, Finset.sum_add_distrib])
  have he : e '' units p I = Set.range f := by
    rw [units, ← Set.range_comp]
    congr 1
    funext i
    change evalBlock (p:=p) f (Pi.single i 1) = f i
    simp [evalBlock, Pi.single_apply]
  change _ ↔ v ∈ e '' (u • units p I + -(w • units p I))
  rw [Set.image_add, Set.image_neg, Set.image_nsmul, Set.image_nsmul, he]

theorem sum_slots {x : I → ZMod p} {u w : ℕ}
    (h : x ∈ u • units p I + -(w • units p I)) :
    (∑ i, x i) = (u : ZMod p) - (w : ZMod p) := by
  have hs := (eval_iff (p:=p) (fun _ : I => (1 : ZMod p)) (∑ i, x i) u w).mpr
    ⟨x, h, by simp [evalBlock]⟩
  have hr : Set.range (fun _ : I => (1 : ZMod p)) ⊆ {(1 : ZMod p)} := by
    rintro _ ⟨_, rfl⟩
    rfl
  have h' := Set.add_subset_add (Set.nsmul_subset_nsmul_left (n:=u) hr)
    (Set.neg_subset_neg.mpr (Set.nsmul_subset_nsmul_left (n:=w) hr)) hs
  simpa [Set.nsmul_singleton, sub_eq_add_neg] using h'

end Burning
