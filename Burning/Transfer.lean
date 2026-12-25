module

public import Burning.Results

@[expose] public section
namespace Burning
variable {p r : ℕ} [Fact p.Prime]

/-- Two fixed zero seeds allow a nonzero seed to move between parts.
The lower bound on the budget rules out an occupied destination. -/
theorem move_seed {A B C : Set (V p r)} (h : Minimum A B C)
    (ha : 0 ∈ A) (hb : 0 ∈ B) {x : V p r} (hx : x ∈ A) (hn : x ≠ 0) :
    x ∉ C ∧ Minimum (A \ {x}) B (insert x C) := by
  have hnew : ∃ t, Full (A \ {x}) B (insert x C) t := by
    apply full_of_liftSeed_span
    let S := Submodule.span (ZMod p) (Set.range (liftSeed (A \ {x}) B (insert x C)))
    rw [← liftSeed_span A B C h.1]
    apply le_antisymm (by rw [liftSeed_span A B C h.1]; exact le_top)
    apply Submodule.span_le.mpr
    have u : ((0 : V p r),1,0) ∈ S :=
      Submodule.subset_span ⟨.inl ⟨0,ha,Ne.symm hn⟩,rfl⟩
    have v : ((0 : V p r),0,1) ∈ S :=
      Submodule.subset_span ⟨.inr (.inl ⟨0,hb⟩),rfl⟩
    have w : (x,-1,-1) ∈ S :=
      Submodule.subset_span ⟨.inr (.inr ⟨x,Set.mem_insert _ _⟩),rfl⟩
    rintro _ ⟨a|b|c,rfl⟩
    · by_cases e : a.val = x
      · change (a.val,1,0) ∈ S
        rw [e]
        simpa [Prod.mk_add_mk] using S.add_mem (S.add_mem w (S.add_mem u v)) u
      · exact Submodule.subset_span ⟨.inl ⟨a.val,a.property,e⟩,rfl⟩
    · exact Submodule.subset_span ⟨.inr (.inl b),rfl⟩
    · exact Submodule.subset_span ⟨.inr (.inr ⟨c.val,Set.mem_insert_of_mem x c.property⟩),rfl⟩
  have hcount := h.2
  have hpos := Nat.card_pos_iff.mpr (show Nonempty A ∧ Finite A from ⟨⟨⟨x,hx⟩⟩,inferInstance⟩)
  have hdiff : Nat.card (A \ {x} : Set (V p r)) = Nat.card A - 1 := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem hx]
  have hfree : x ∉ C := by
    intro e
    have hge := full_card_ge _ _ _ hnew
    rw [Set.insert_eq_of_mem e] at hge
    omega
  refine ⟨hfree,hnew,?_⟩
  have hplus : Nat.card (insert x C : Set (V p r)) = Nat.card C + 1 := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hfree]
  omega

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The two times can be witnessed by sets differing by one transfer. -/
theorem eleven_transfer (h : ℕ) :
    let u := familyU h
    let m := 12+11*u
    let r := 34+33*u
    ∃ (A B C : Set (V 11 r)) (x : V 11 r), 0 ∈ A ∧ 0 ∈ B ∧
      x ∈ A ∧ x ≠ 0 ∧ x ∉ C ∧ Nat.card A = m ∧ Nat.card B = m ∧ Nat.card C = m ∧
      Minimum A B C ∧ Exactly A B C (9+4*h) ∧
      Minimum (A \ {x}) B (insert x C) ∧ Exactly (A \ {x}) B (insert x C) (8+4*h) := by
  let u := familyU h
  let m := 12+11*u
  let r := 34+33*u
  obtain ⟨A,B,C,a,b,c,ha,hb,e⟩ := realizeAB 11 r (11+11*u) (11+11*u) m (by omega)
  have hm : Minimum A B C := ⟨e, by omega⟩
  have hw : ∃ x ∈ A, x ≠ 0 := by
    by_contra! hzero
    have sub : A ⊆ {0} := fun _ hx => hzero _ hx
    have le := Set.ncard_le_ncard sub
    rw [Set.ncard_singleton, ← Nat.card_coe_set_eq] at le
    omega
  obtain ⟨x,hx,hn⟩ := hw
  obtain ⟨free,hm'⟩ := move_seed hm ha hb hx hn
  refine ⟨A,B,C,x,ha,hb,hx,hn,free,by omega,by omega,c,hm,?_,hm',?_⟩
  · have he := full_deadline e hm.2 (by omega) (by omega)
    rw [Exactly, show 9+4*h=8+4*h+1 by omega, exact_succ_iff,
      show 8+4*h=7+4*h+1 by omega, he, he, a, b, c,
      show 11+11*u+1=m by omega, show 7+4*h+1=8+4*h by omega]
    exact ⟨next_eleven h,(imbalanced h).2⟩
  · have hc : Nat.card (insert x C : Set (V 11 r)) = 13+11*u := by
      rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem free, ← Nat.card_coe_set_eq]; omega
    have ha' : Nat.card (A \ {x} : Set (V 11 r)) = 11+11*u := by
      rw [Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem hx, ← Nat.card_coe_set_eq]; omega
    have he := full_deadline hm'.1 hm'.2 (by omega) (by omega)
    rw [Exactly, show 8+4*h=7+4*h+1 by omega, exact_succ_iff]
    refine ⟨(he _).mpr ?_,(eleven_times h).1 _ _ _ hm'⟩
    rw [ha',b,hc,show 11+11*u+1=m by omega]
    exact (imbalanced h).1

end Burning
