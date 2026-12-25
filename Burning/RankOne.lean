module

public import Burning.Results

@[expose] public section
open scoped Pointwise
namespace Burning

/-- The two labelled starting configurations in the introduction. -/
theorem rank_one_example (v : V 2 1) :
    Exactly ({0} : Set (V 2 1)) {0} {1} 1 ∧
    Exactly (Set.univ : Set (V 2 1)) {v} ∅ 2 := by
  have z : -(1 : V 2 1) = 1 := by
    funext i
    exact (show -(1 : ZMod 2) = 1 by decide)
  have u : ({0} : Set (V 2 1)) ∪ {1} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have alt : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
    rcases alt (x 0) with h | h
    · exact Or.inl (show x = 0 by funext i; rw [Fin.eq_zero i]; exact h)
    · exact Or.inr (show x = 1 by funext i; rw [Fin.eq_zero i]; exact h)
  have u' : ({1} : Set (V 2 1)) ∪ {0} = Set.univ := (Set.union_comm _ _).trans u
  have h := Set.univ_add (Set.singleton_nonempty v)
  have g := Set.univ_add (Set.univ_nonempty (α := V 2 1))
  constructor
  · rw [Exactly,exact_succ_iff]
    simp only [Full,burn,Set.singleton_add_singleton,Set.neg_singleton,zero_add,add_zero,
      neg_zero,z,u,u',Set.singleton_ne_univ]
    simp
  · rw [Exactly,exact_succ_iff]
    simp only [Full,burn,Set.empty_add,Set.add_empty,Set.neg_empty,Set.neg_univ,
      Set.union_empty,Set.univ_union,Set.union_univ,h,g,Set.singleton_ne_univ]
    simp

end Burning
