module

public import Mathlib.Data.Fintype.Order
public import Burning.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Abel

@[expose] public section

open scoped Pointwise
namespace Burning
abbrev V (p r : ℕ) := Fin r → ZMod p
abbrev Lift (p r : ℕ) := V p r × (ZMod p × ZMod p)
variable {p r : ℕ} [Fact p.Prime]

def liftSeed (A B C : Set (V p r)) : A ⊕ B ⊕ C → Lift p r
  | .inl a => (a, 1, 0)
  | .inr (.inl b) => (b, 0, 1)
  | .inr (.inr c) => (c, -1, -1)

/-- Propagation respects every linear invariant satisfied by the three tagged seed families. -/
theorem lift_burn_mem {A B C : Set (V p r)}
    {S : Submodule (ZMod p) (Lift p r)} {i j k : ZMod p × ZMod p} (hijk : i + j + k = 0)
    (ha : ∀ x ∈ A, (x,i) ∈ S) (hb : ∀ y ∈ B, (y,j) ∈ S) (hc : ∀ z ∈ C, (z,k) ∈ S)
    (t : ℕ) : ∀ x ∈ burn A B C t, (x,i) ∈ S := by
  induction t generalizing A B C i j k with
  | zero => exact ha
  | succ t ih =>
    intro x hx
    rw [burn] at hx
    rcases hx with hx | hx
    · exact ih hijk ha hb hc x hx
    · obtain ⟨y, hy, z, hz, hsum⟩ := Set.mem_add.mp (Set.mem_neg.mp hx)
      have hj := ih (show j + k + i = 0 by rw [add_comm, ← add_assoc, hijk]) hb hc ha y hy
      have hk := ih (show k + i + j = 0 by rw [add_assoc, add_comm, hijk]) hc ha hb z hz
      have hi : j + k = -i := eq_neg_of_add_eq_zero_right (by rwa [← add_assoc])
      simpa [Prod.mk_add_mk, hsum, hi] using S.neg_mem (S.add_mem hj hk)

theorem liftSeed_span (A B C : Set (V p r)) (h : ∃ t, Full A B C t) :
    Submodule.span (ZMod p) (Set.range (liftSeed A B C)) = ⊤ := by
  obtain ⟨t, ta, tb, _⟩ := h
  let S := Submodule.span (ZMod p) (Set.range (liftSeed A B C))
  have ha : ∀ x ∈ A, (x, 1, 0) ∈ S :=
    fun x hx => Submodule.subset_span ⟨.inl ⟨x,hx⟩, rfl⟩
  have hb : ∀ x ∈ B, (x, 0, 1) ∈ S :=
    fun x hx => Submodule.subset_span ⟨.inr (.inl ⟨x,hx⟩), rfl⟩
  have hc : ∀ x ∈ C, (x, -1, -1) ∈ S :=
    fun x hx => Submodule.subset_span ⟨.inr (.inr ⟨x,hx⟩), rfl⟩
  have ha' := lift_burn_mem (by simp [Prod.mk_add_mk]) ha hb hc t
  have hb' := lift_burn_mem (by simp [Prod.mk_add_mk]) hb hc ha t
  rw [ta] at ha'
  rw [tb] at hb'
  refine top_unique ?_
  rintro ⟨x,u,v⟩ _
  have hx := S.sub_mem (ha' x trivial) (ha' 0 trivial)
  have hu := S.smul_mem u (ha' 0 trivial)
  have hv := S.smul_mem v (hb' 0 trivial)
  simpa [Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk] using S.add_mem hx (S.add_mem hu hv)

theorem finrank_lift (p r : ℕ) [Fact p.Prime] :
    Module.finrank (ZMod p) (Lift p r) = r + 2 := by
  simp [Lift, V, Module.finrank_prod, Module.finrank_fintype_fun_eq_card]

theorem full_card_ge (A B C : Set (V p r)) (h : ∃ t, Full A B C t) :
    r + 2 ≤ Nat.card A + Nat.card B + Nat.card C := by
  let := Fintype.ofFinite (A ⊕ B ⊕ C)
  have hle := finrank_le_of_span_eq_top (liftSeed_span A B C h)
  rwa [finrank_lift, ← Nat.card_eq_fintype_card, Nat.card_sum, Nat.card_sum, ← add_assoc] at hle

/-- In the equality case the seeds, indexed by their parts, serve as coordinates. -/
noncomputable def seedBasis (A B C : Set (V p r)) (h : ∃ t, Full A B C t)
    (hc : Nat.card A + Nat.card B + Nat.card C = r + 2) :
    Module.Basis (A ⊕ B ⊕ C) (ZMod p) (Lift p r) := by
  letI := Fintype.ofFinite (A ⊕ B ⊕ C)
  apply basisOfTopLeSpanOfCardEqFinrank (liftSeed A B C) (liftSeed_span A B C h).ge
  rwa [finrank_lift, ← Nat.card_eq_fintype_card, Nat.card_sum, Nat.card_sum, ← add_assoc]

@[simp] theorem seedBasis_apply (A B C : Set (V p r)) (h : ∃ t, Full A B C t)
    (hc : Nat.card A + Nat.card B + Nat.card C = r + 2) (i : A ⊕ B ⊕ C) :
    seedBasis A B C h hc i = liftSeed A B C i := by simp [seedBasis]

/-- A spanning family cannot be confined to a single tag. -/
theorem two_of_span {A B C : Set (V p r)}
    (h : Submodule.span (ZMod p) (Set.range (liftSeed A B C)) = ⊤) : two A B C := by
  have tag (x : Lift p r) :
      (¬B.Nonempty → ¬C.Nonempty → x.2.2 = 0) ∧
      (¬C.Nonempty → ¬A.Nonempty → x.2.1 = 0) ∧
      (¬A.Nonempty → ¬B.Nonempty → x.2.1 = x.2.2) := by
    have hx : x ∈ Submodule.span (ZMod p) (Set.range (liftSeed A B C)) :=
      h.symm ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨a|b|c, rfl⟩
      · exact ⟨fun _ _ => rfl, fun _ hn => (hn ⟨a,a.2⟩).elim, fun hn => (hn ⟨a,a.2⟩).elim⟩
      · exact ⟨fun hn => (hn ⟨b,b.2⟩).elim, fun _ _ => rfl, fun _ hn => (hn ⟨b,b.2⟩).elim⟩
      · exact ⟨fun _ hn => (hn ⟨c,c.2⟩).elim, fun hn => (hn ⟨c,c.2⟩).elim, fun _ _ => rfl⟩
    | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    | add x y _ _ ix iy =>
      refine ⟨fun hb hc => ?_, fun hc ha => ?_, fun ha hb => ?_⟩
      · simp [ix.1 hb hc, iy.1 hb hc]
      · simp [ix.2.1 hc ha, iy.2.1 hc ha]
      · simp [ix.2.2 ha hb, iy.2.2 ha hb]
    | smul t x _ ix =>
      refine ⟨fun hb hc => ?_, fun hc ha => ?_, fun ha hb => ?_⟩
      · simp [ix.1 hb hc]
      · simp [ix.2.1 hc ha]
      · simp [ix.2.2 ha hb]
  by_cases ha : A.Nonempty
  · by_cases hb : B.Nonempty
    · exact .inl ⟨ha,hb⟩
    · by_cases hc : C.Nonempty
      · exact .inr (.inr ⟨hc,ha⟩)
      · exact (one_ne_zero ((tag (0,0,1)).1 hb hc)).elim
  · by_cases hb : B.Nonempty
    · by_cases hc : C.Nonempty
      · exact .inr (.inl ⟨hb,hc⟩)
      · exact (one_ne_zero ((tag (0,1,0)).2.1 hc ha)).elim
    · exact (one_ne_zero ((tag (0,1,0)).2.2 ha hb)).elim

theorem two_of_full {A B C : Set (V p r)} (h : ∃ t, Full A B C t) : two A B C :=
  two_of_span (liftSeed_span A B C h)

private theorem burn_mono {G : Type*} [AddCommGroup G] (A B C : Set G) :
    Monotone (burn A B C) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [burn]
  exact Set.subset_union_left

private def reach {G : Type*} [AddCommGroup G] (A B C : Set G) (x : G) : Prop :=
  ∃ t, x ∈ burn A B C t

private theorem reach_seed {G : Type*} [AddCommGroup G] {A B C : Set G} {x : G}
    (h : x ∈ A) : reach A B C x := ⟨0, h⟩

private theorem reach_fire {G : Type*} [AddCommGroup G] {A B C : Set G} {x y : G}
    (hx : reach A B C x) (hy : reach B C A y) : reach C A B (-(x+y)) := by
  obtain ⟨t, ht⟩ := hx
  obtain ⟨u, hu⟩ := hy
  refine ⟨max t u + 1, ?_⟩
  rw [burn]
  exact Or.inr <| Set.neg_mem_neg.mpr <| Set.add_mem_add
    (burn_mono A B C (le_max_left t u) ht) (burn_mono B C A (le_max_right t u) hu)

private theorem reach_point {G : Type*} [AddCommGroup G] {A B C : Set G} (h : two A B C) :
    ∃ x, reach A B C x := by
  rcases h with ⟨⟨x,hx⟩,_⟩ | ⟨⟨y,hy⟩,⟨z,hz⟩⟩ | ⟨_,⟨x,hx⟩⟩
  · exact ⟨x,reach_seed hx⟩
  · exact ⟨_,reach_fire (reach_seed hy) (reach_seed hz)⟩
  · exact ⟨x,reach_seed hx⟩

private theorem reach_full {G : Type*} [AddCommGroup G] [Finite G] {A B C : Set G}
    (ha : ∀ x, reach A B C x) (hb : ∀ x, reach B C A x) (hc : ∀ x, reach C A B x) :
    ∃ t, Full A B C t := by
  unfold reach at ha hb hc
  choose a aa using ha
  choose b bb using hb
  choose c cc using hc
  obtain ⟨t, ht⟩ := Finite.exists_le (fun x => max (max (a x) (b x)) (c x))
  refine ⟨t, Set.eq_univ_of_forall ?_, Set.eq_univ_of_forall ?_, Set.eq_univ_of_forall ?_⟩
  · exact fun x => burn_mono A B C (show a x ≤ t by specialize ht x; omega) (aa x)
  · exact fun x => burn_mono B C A (show b x ≤ t by specialize ht x; omega) (bb x)
  · exact fun x => burn_mono C A B (show c x ≤ t by specialize ht x; omega) (cc x)

/-- Over a prime field, an additive subgroup of the row space is a vector subspace.
Translate by one reachable point in each part to apply this to the eventual closure. -/
theorem full_of_liftSeed_span {A B C : Set (V p r)}
    (h : Submodule.span (ZMod p) (Set.range (liftSeed A B C)) = ⊤) :
    ∃ t, Full A B C t := by
  have h2 := two_of_span h
  obtain ⟨a,ha⟩ := reach_point h2
  obtain ⟨b,hb⟩ := reach_point (A := B) (B := C) (C := A) (Or.rotate h2)
  have hc := reach_fire ha hb
  let H := fun x => reach A B C (a+x)
  have hzero : H 0 := by simpa [H] using ha
  have hmove : ∀ x, H x → reach B C A (b+x) := by
    intro x hx
    convert reach_fire (reach_fire hx hb) ha using 1
    abel
  have hadd : ∀ x y, H x → H y → H (x+y) := by
    intro x y hx hy
    unfold H
    convert reach_fire hb (reach_fire hx (hmove y hy)) using 1
    abel
  have hsmul : ∀ t : ZMod p, ∀ x, H x → H (t • x) := by
    intro t x hx
    have hn : ∀ n : ℕ, H (n • x) := by
      intro n
      induction n with
      | zero => simpa
      | succ n ih => rw [succ_nsmul]; exact hadd _ _ ih hx
    rw [← ZMod.natCast_zmod_val t, Nat.cast_smul_eq_nsmul]
    exact hn _
  let offset : Lift p r → V p r := fun z => z.1 - (z.2.1 • a + z.2.2 • b)
  have inH : ∀ z ∈ Submodule.span (ZMod p) (Set.range (liftSeed A B C)), H (offset z) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨x|y|z,rfl⟩
      · simpa [H,offset,liftSeed] using (reach_seed (B := B) (C := C) x.2)
      · simp [H,offset,liftSeed]
        convert reach_fire hb (reach_fire ha (reach_seed y.2)) using 1
        abel
      · simp [H,offset,liftSeed]
        convert reach_fire (reach_fire (reach_seed z.2) ha) hc using 1
        abel
    | zero => simpa [offset] using hzero
    | add x y _ _ ix iy =>
      have heq : offset (x+y) = offset x + offset y := by
        simp [offset,add_smul]
        abel
      rw [heq]
      exact hadd _ _ ix iy
    | smul t x _ ix =>
      have heq : offset (t • x) = t • offset x := by
        simp [offset,smul_sub,smul_add,smul_smul]
      rw [heq]
      exact hsmul _ _ ix
  have hH : ∀ x, H x := by
    intro x
    simpa [offset] using inH (x,0,0) (by rw [h]; exact Submodule.mem_top)
  apply reach_full
  · intro x
    simpa [H] using hH (x-a)
  · intro x
    simpa using hmove (x-b) (hH _)
  · intro x
    convert reach_fire (hH (-x-a-b)) hb using 1
    abel

theorem full_iff_liftSeed_span (A B C : Set (V p r)) :
    (∃ t, Full A B C t) ↔ Submodule.span (ZMod p) (Set.range (liftSeed A B C)) = ⊤ :=
  ⟨liftSeed_span A B C, full_of_liftSeed_span⟩

theorem realizeAB (p r i j k : ℕ) [Fact p.Prime] (h : i+j+k = r) :
    ∃ A B C : Set (V p r), Nat.card A = i+1 ∧ Nat.card B = j+1 ∧ Nat.card C = k ∧
      0 ∈ A ∧ 0 ∈ B ∧ ∃ t, Full A B C t := by
  let I := Fin i ⊕ Fin j ⊕ Fin k
  let e : Fin r ≃ I := Fintype.equivOfCardEq (by simp [I, ← add_assoc, h])
  let d := (Pi.basisFun (ZMod p) (Fin r)).reindex e
  let f : Fin i → V p r := fun x => d (.inl x)
  let g : Fin j → V p r := fun x => d (.inr (.inl x))
  let u : Fin k → V p r := fun x => d (.inr (.inr x))
  let A := insert 0 (Set.range f)
  let B := insert 0 (Set.range g)
  let C := Set.range u
  have hf : Function.Injective f := d.injective.comp Sum.inl_injective
  have hg : Function.Injective g :=
    d.injective.comp (Sum.inr_injective.comp Sum.inl_injective)
  have hu : Function.Injective u :=
    d.injective.comp (Sum.inr_injective.comp Sum.inr_injective)
  refine ⟨A,B,C,?_,?_,?_,Set.mem_insert _ _,Set.mem_insert _ _,full_of_liftSeed_span ?_⟩
  · have hn : 0 ∉ Set.range f := by
      rintro ⟨x,hx⟩
      exact d.ne_zero _ hx
    rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hn, Set.ncard_range_of_injective hf,
      Nat.card_fin]
  · have hn : 0 ∉ Set.range g := by
      rintro ⟨x,hx⟩
      exact d.ne_zero _ hx
    rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hn, Set.ncard_range_of_injective hg,
      Nat.card_fin]
  · rw [Nat.card_coe_set_eq, Set.ncard_range_of_injective hu, Nat.card_fin]
  let S := Submodule.span (ZMod p) (Set.range (liftSeed A B C))
  have ha : ∀ x ∈ A, (x,1,0) ∈ S :=
    fun x hx => Submodule.subset_span ⟨.inl ⟨x,hx⟩, rfl⟩
  have hb : ∀ x ∈ B, (x,0,1) ∈ S :=
    fun x hx => Submodule.subset_span ⟨.inr (.inl ⟨x,hx⟩), rfl⟩
  have hc : ∀ x ∈ C, (x,-1,-1) ∈ S :=
    fun x hx => Submodule.subset_span ⟨.inr (.inr ⟨x,hx⟩), rfl⟩
  have ha0 := ha 0 (Set.mem_insert _ _)
  have hb0 := hb 0 (Set.mem_insert _ _)
  have hg0 (v : V p r) : (v,0,0) ∈ S := by
    have hv : v ∈ Submodule.span (ZMod p) (Set.range d) :=
      d.span_eq.symm ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨x|y|z,rfl⟩
      · simpa [f,Prod.mk_sub_mk,show ((0,0) : ZMod p × ZMod p) = 0 from rfl] using
          S.sub_mem (ha (f x) (Set.mem_insert_of_mem _ (Set.mem_range_self _))) ha0
      · simpa [g,Prod.mk_sub_mk,show ((0,0) : ZMod p × ZMod p) = 0 from rfl] using
          S.sub_mem (hb (g y) (Set.mem_insert_of_mem _ (Set.mem_range_self _))) hb0
      · simpa [u,Prod.mk_add_mk] using
          S.add_mem (hc (u z) (Set.mem_range_self _)) (S.add_mem ha0 hb0)
    | zero => exact S.zero_mem
    | add x y _ _ ix iy => simpa [Prod.mk_add_mk] using S.add_mem ix iy
    | smul t x _ ix => simpa [Prod.smul_mk] using S.smul_mem t ix
  refine top_unique ?_
  rintro ⟨v,s,t⟩ _
  simpa [Prod.smul_mk,Prod.mk_add_mk] using
    S.add_mem (hg0 v) (S.add_mem (S.smul_mem s ha0) (S.smul_mem t hb0))

/-- Exactly the triples of total size `r+2` having two occupied parts can occur
as sizes of a minimum burning set. -/
theorem realize (p r a b c : ℕ) [Fact p.Prime] (ht : a+b+c = r+2)
    (h2 : (0 < a ∧ 0 < b) ∨ (0 < b ∧ 0 < c) ∨ (0 < c ∧ 0 < a)) :
    ∃ A B C : Set (V p r), Nat.card A = a ∧ Nat.card B = b ∧ Nat.card C = c ∧
      ∃ t, Full A B C t := by
  rcases h2 with ⟨ha,hb⟩ | ⟨hb,hc⟩ | ⟨hc,ha⟩
  · obtain ⟨A,B,C,hA,hB,hC,_,_,ht⟩ := realizeAB p r (a-1) (b-1) c (by omega)
    exact ⟨A,B,C,by omega,by omega,hC,ht⟩
  · obtain ⟨B,C,A,hB,hC,hA,_,_,t,bt,ct,at'⟩ := realizeAB p r (b-1) (c-1) a (by omega)
    exact ⟨A,B,C,hA,by omega,by omega,t,at',bt,ct⟩
  · obtain ⟨C,A,B,hC,hA,hB,_,_,t,ct,at',bt⟩ := realizeAB p r (c-1) (a-1) b (by omega)
    exact ⟨A,B,C,by omega,hB,by omega,t,at',bt,ct⟩

theorem two_cards {A B C : Set (V p r)} (h : two A B C) :
    (0 < Nat.card A ∧ 0 < Nat.card B) ∨ (0 < Nat.card B ∧ 0 < Nat.card C) ∨
      (0 < Nat.card C ∧ 0 < Nat.card A) := by
  have pos {S : Set (V p r)} (hs : S.Nonempty) : 0 < Nat.card S :=
    Nat.card_pos_iff.mpr ⟨hs.to_subtype,inferInstance⟩
  rcases h with ⟨ha,hb⟩ | ⟨hb,hc⟩ | ⟨hc,ha⟩
  · exact .inl ⟨pos ha,pos hb⟩
  · exact .inr (.inl ⟨pos hb,pos hc⟩)
  · exact .inr (.inr ⟨pos hc,pos ha⟩)

/-- Exact minimum over all successful initial triples, including rank zero. -/
theorem minimum_size (p r : ℕ) [Fact p.Prime] :
    IsLeast {n : ℕ | ∃ A B C : Set (V p r),
      Nat.card A + Nat.card B + Nat.card C = n ∧ ∃ t, Full A B C t} (r+2) := by
  constructor
  · obtain ⟨A,B,C,ha,hb,hc,h⟩ := realize p r 1 1 r (by omega) (.inl ⟨by decide,by decide⟩)
    exact ⟨A,B,C,by omega,h⟩
  · rintro n ⟨A,B,C,rfl,h⟩
    exact full_card_ge A B C h

end Burning
