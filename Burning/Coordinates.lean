module

public import Burning.Basis
public import Burning.Transport
public import Burning.Frontier
public import Burning.Slots

@[expose] public section

open scoped Pointwise
namespace Burning

variable {p r : ℕ} [Fact p.Prime]
variable {A B C : Set (V p r)} [Fintype A] [Fintype B] [Fintype C]

def blockValue (x : A → ZMod p) (y : B → ZMod p) (z : C → ZMod p) : V p r :=
  evalBlock Subtype.val x + evalBlock Subtype.val y + evalBlock Subtype.val z

private theorem coords (h : ∃ t, Full A B C t)
    (hc : Nat.card A + Nat.card B + Nat.card C = r+2)
    (x : A → ZMod p) (y : B → ZMod p) (z : C → ZMod p) :
    (seedBasis A B C h hc).equivFun.symm (Sum.elim x (Sum.elim y z)) =
      (blockValue x y z, (∑ i, x i) - (∑ i, z i), (∑ i, y i) - (∑ i, z i)) := by
  rw [Module.Basis.equivFun_symm_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  ext <;> simp [liftSeed, Prod.fst_sum, Prod.snd_sum, sub_eq_add_neg,
    blockValue, evalBlock, add_assoc, Finset.sum_apply]

def Fits {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
    [DecidableEq J] [DecidableEq K] (m l : ℕ)
    (x : I → ZMod p) (y : J → ZMod p) (z : K → ZMod p) : Prop :=
  ∃ a b c : ℕ, a ≤ m ∧ b ≤ l ∧ c ≤ l ∧
    x ∈ (m-a) • units p I + -((b+c) • units p I) ∧
    y ∈ (l-b) • units p J + -((c+a) • units p J) ∧
    z ∈ (l-c) • units p K + -((a+b) • units p K)

def Covers (p : ℕ) [Fact p.Prime] (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] (n : ℕ) : Prop :=
  ∀ (x : I → ZMod p) (y : J → ZMod p) (z : K → ZMod p),
    (∑ i, x i) - (∑ i, z i) = (diag n : ZMod p) - (off n : ZMod p) →
    (∑ i, y i) = (∑ i, z i) → Fits (diag n) (off n) x y z


private theorem eval_part (v : V p r) (u w : ℕ) :
    v ∈ u • A + -(w • A) ↔ ∃ x : A → ZMod p,
    x ∈ u • units p A + -(w • units p A) ∧ evalBlock Subtype.val x = v := by
  have eq : Set.range (Subtype.val : A → V p r) = A := by ext; simp
  simpa only [eq] using eval_iff (p := p) (Subtype.val : A → V p r) v u w

private theorem fits_sums {m l : ℕ} {x : A → ZMod p} {y : B → ZMod p} {z : C → ZMod p}
    (h : Fits m l x y z) :
    (∑ i, x i) - (∑ i, z i) = (m : ZMod p) - l ∧ (∑ i, y i) = (∑ i, z i) := by
  obtain ⟨a,b,c,ha,hb,hc,hx,hy,hz⟩ := h
  rw [sum_slots hx, sum_slots hy, sum_slots hz, Nat.cast_sub ha, Nat.cast_sub hb,
      Nat.cast_sub hc, Nat.cast_add, Nat.cast_add, Nat.cast_add]
  constructor <;> abel

theorem burn_coords (h : ∃ t, Full A B C t)
    (hc : Nat.card A + Nat.card B + Nat.card C = r+2) (ht : two A B C) (n : ℕ) :
    burn A B C (n+1) = Set.univ ↔ Covers p A B C n := by
  rw [burn_eq_univ_iff ht, Set.eq_univ_iff_forall]
  constructor
  · intro e x y z h1 h2
    obtain ⟨a,b,c,ha,hb,hc',hm⟩ := (slots_iff _ _ _ _ _ _ _).mp (e (blockValue x y z))
    obtain ⟨v,hv,w,hw,eq⟩ := Set.mem_add.mp hm
    obtain ⟨s,hs,q,hq,rfl⟩ := Set.mem_add.mp hv
    obtain ⟨x',hx,rfl⟩ := (eval_part _ _ _).mp hs
    obtain ⟨y',hy,rfl⟩ := (eval_part _ _ _).mp hq
    obtain ⟨z',hz,rfl⟩ := (eval_part _ _ _).mp hw
    have hf : Fits (diag n) (off n) x' y' z' := ⟨a,b,c,ha,hb,hc',hx,hy,hz⟩
    obtain ⟨h1',h2'⟩ := fits_sums hf
    change blockValue x' y' z' = _ at eq
    have e' : Sum.elim x' (Sum.elim y' z') = Sum.elim x (Sum.elim y z) := by
      apply (seedBasis A B C h hc).equivFun.symm.injective
      rw [coords, coords, h1', h1, h2', h2, sub_self, sub_self, eq]
    have hx' : x' = x := funext fun i => congrFun e' (.inl i)
    have hy' : y' = y := funext fun i => congrFun e' (.inr (.inl i))
    have hz' : z' = z := funext fun i => congrFun e' (.inr (.inr i))
    rwa [hx',hy',hz'] at hf
  · intro e v
    let ℓ : Lift p r := (v, (diag n : ZMod p) - off n, 0)
    let f := (seedBasis A B C h hc).equivFun ℓ
    let x := fun i => f (.inl i)
    let y := fun i => f (.inr (.inl i))
    let z := fun i => f (.inr (.inr i))
    have he : Sum.elim x (Sum.elim y z) = f := by
      funext i
      rcases i with i | i | i <;> rfl
    have eq := coords h hc x y z
    rw [he, show (seedBasis A B C h hc).equivFun.symm f = ℓ from
      (seedBasis A B C h hc).equivFun.symm_apply_apply ℓ] at eq
    simp only [ℓ, Prod.mk.injEq] at eq
    obtain ⟨a,b,c,ha,hb,hc',hx,hy,hz⟩ :=
      e x y z eq.2.1.symm (sub_eq_zero.mp eq.2.2.symm)
    apply (slots_iff _ _ _ _ _ _ _).mpr
    refine ⟨a,b,c,ha,hb,hc',Set.mem_add.mpr ⟨_,Set.mem_add.mpr
      ⟨_,(eval_part _ _ _).mpr ⟨x,hx,rfl⟩,_,(eval_part _ _ _).mpr ⟨y,hy,rfl⟩,rfl⟩,
      _,(eval_part _ _ _).mpr ⟨z,hz,rfl⟩,eq.1.symm⟩⟩
end Burning
