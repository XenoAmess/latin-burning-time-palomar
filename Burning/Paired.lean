module

public import Burning.Common
public import Mathlib.Data.Int.Interval

@[expose] public section

namespace Burning

theorem pair_nonempty (B C : ℤ → ℤ) (m : ℤ) :
    ((Finset.Icc 0 (max 0 m)).image (fun b => B b + C (m-b))).Nonempty :=
  ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩, rfl⟩⟩

/-- The max-plus convolution for a pair of blocks, used only for m ≥ 0. -/
def pairMax (B C : ℤ → ℤ) (m : ℤ) : ℤ :=
  ((Finset.Icc 0 (max 0 m)).image (fun b => B b + C (m-b))).max' (pair_nonempty B C m)

theorem pairMax_spec (B C : ℤ → ℤ) (m : ℤ) (hm : 0 ≤ m) :
    (∀ b, 0 ≤ b → b ≤ m → B b + C (m-b) ≤ pairMax B C m) ∧
      ∃ b, 0 ≤ b ∧ b ≤ m ∧ B b + C (m-b) = pairMax B C m := by
  constructor
  · intro b hb hb'
    unfold pairMax
    apply Finset.le_max'
    exact (Finset.mem_image.mpr ⟨b, Finset.mem_Icc.mpr
      ⟨hb, hb'.trans (le_max_right _ _)⟩, rfl⟩)
  · obtain ⟨b,hb,e⟩ := Finset.mem_image.mp (Finset.max'_mem _ (pair_nonempty B C m))
    rw [Finset.mem_Icc, max_eq_right hm] at hb
    exact ⟨b, hb.1, hb.2, e⟩

/-- Ceiling of (z-d)/a, for a positive slope a. -/
def ceilBound (z d a : ℤ) : ℤ := -((d-z)/a)

theorem ceilBound_le {a : ℤ} (ha : 0 < a) (z d x : ℤ) :
    ceilBound z d a ≤ x ↔ z-a*x ≤ d := by
  rw [ceilBound, neg_le, Int.le_ediv_iff_mul_le ha, neg_mul, mul_comm x a]
  omega

/-- Check all positive slopes of one designated block against the maxima
for pairs of slopes summing to m in the other two blocks. -/
def PairTest (p : ℕ) (d budget : ℤ) (A B C : ℤ → ℤ) : Prop :=
  ∀ a m : ℤ, 0 < a → 0 ≤ m → a+m ≤ p →
    A a + pairMax B C m + ((p:ℤ)-a-m)*ceilBound (A a) d a ≤ budget

def Paired (p : ℕ) (d e f k : ℤ) (A B C : ℤ → ℤ) : Prop :=
  PairTest p d (d+e+f-k) A B C ∧ PairTest p e (d+e+f-k) B C A ∧
    PairTest p f (d+e+f-k) C A B

variable {p : ℕ} {d e f k T : ℤ} {A B C : ℤ → ℤ}

theorem PairTest.iff_triples :
    PairTest p d T A B C ↔
      ∀ a b c : ℤ, 0 < a → 0 ≤ b → 0 ≤ c → a+b+c ≤ p →
        A a + B b + C c + ((p:ℤ)-a-b-c)*ceilBound (A a) d a ≤ T := by
  constructor
  · intro h a b c ha hb hc hsum
    have hu := h a (b+c) ha (by omega) (by omega)
    have hv := (pairMax_spec B C (b+c) (by omega)).1 b hb (by omega)
    rw [add_sub_cancel_left] at hv
    rw [← sub_sub] at hu
    omega
  · intro h a m ha hm hsum
    obtain ⟨b,hb,hb',he⟩ := (pairMax_spec B C m hm).2
    have hu := h a b (m-b) ha hb (by omega) (by omega)
    rw [show (p:ℤ)-a-b-(m-b) = (p:ℤ)-a-m by omega] at hu
    omega

private theorem to_pairs (h : Check p d e f k A B C) :
    PairTest p d (d+e+f-k) A B C := by
  rw [PairTest.iff_triples]
  intro a b c ha hb hc hsum
  obtain ⟨x,hx,_,_,ht⟩ := h a b c ⟨by omega,by omega⟩ ⟨hb,by omega⟩ ⟨hc,by omega⟩ hsum
  have hu := mul_le_mul_of_nonneg_left ((ceilBound_le ha _ _ _).mpr hx)
    (show (0:ℤ) ≤ p-a-b-c by omega)
  omega

private theorem rotate_check (h : Check p d e f k A B C) :
    Check p e f d k B C A := by
  intro b c a hb hc ha hsum
  obtain ⟨x,hx,hy,hz,ht⟩ := h a b c ha hb hc (by omega)
  refine ⟨x,hy,hz,hx,?_⟩
  rw [show (p:ℤ)-b-c-a = (p:ℤ)-a-b-c by omega]
  omega


private theorem recover {a b c A B C w : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hw : 0 ≤ w) (hp : 0 < a+b+c+w)
    (za : a = 0 → A ≤ d) (zb : b = 0 → B ≤ e) (zc : c = 0 → C ≤ f)
    (ha' : 0 < a → w*ceilBound A d a ≤ T)
    (hb' : 0 < b → w*ceilBound B e b ≤ T)
    (hc' : 0 < c → w*ceilBound C f c ≤ T) :
    ∃ x : ℤ, A-a*x ≤ d ∧ B-b*x ≤ e ∧ C-c*x ≤ f ∧ w*x ≤ T := by
  have enough (x : ℤ) (ht : w*x ≤ T)
      (hx : ∀ y, w*y ≤ T → y ≤ x) :
      A-a*x ≤ d ∧ B-b*x ≤ e ∧ C-c*x ≤ f ∧ w*x ≤ T := by
    refine ⟨?_,?_,?_,ht⟩
    · rcases ha.eq_or_lt with h|h
      · simpa [h.symm] using za h.symm
      · exact (ceilBound_le h _ _ _).mp (hx _ (ha' h))
    · rcases hb.eq_or_lt with h|h
      · simpa [h.symm] using zb h.symm
      · exact (ceilBound_le h _ _ _).mp (hx _ (hb' h))
    · rcases hc.eq_or_lt with h|h
      · simpa [h.symm] using zc h.symm
      · exact (ceilBound_le h _ _ _).mp (hx _ (hc' h))
  rcases hw.eq_or_lt with h|h
  · subst w
    simp only [zero_mul] at ha' hb' hc' ⊢
    have ht : 0 ≤ T := by
      rcases (show 0 < a ∨ 0 < b ∨ 0 < c by omega) with u|u|u
      · exact ha' u
      · exact hb' u
      · exact hc' u
    let x := max (ceilBound A d a) (max (ceilBound B e b) (ceilBound C f c))
    refine ⟨x,?_,?_,?_,ht⟩
    · rcases ha.eq_or_lt with h|h
      · simpa [h.symm] using za h.symm
      · exact (ceilBound_le h _ _ _).mp (le_max_left _ _)
    · rcases hb.eq_or_lt with h|h
      · simpa [h.symm] using zb h.symm
      · exact (ceilBound_le h _ _ _).mp ((le_max_left _ _).trans (le_max_right _ _))
    · rcases hc.eq_or_lt with h|h
      · simpa [h.symm] using zc h.symm
      · exact (ceilBound_le h _ _ _).mp ((le_max_right _ _).trans (le_max_right _ _))
  · refine ⟨T/w, enough _ ?_ ?_⟩
    · rw [mul_comm]
      exact Int.ediv_mul_le _ h.ne'
    · intro y hy
      rw [Int.le_ediv_iff_mul_le h, mul_comm]
      exact hy

/-- The three paired scans are equivalent to the full triple scan. -/
theorem check_iff_paired (hp : 0 < p) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hA : A 0 = 0) (hB : B 0 = 0) (hC : C 0 = 0) :
    Check p d e f k A B C ↔ Paired p d e f k A B C := by
  constructor
  · intro h
    refine ⟨to_pairs h, ?_, ?_⟩
    · rw [show d+e+f-k = e+f+d-k by omega]
      exact to_pairs (rotate_check h)
    · rw [show d+e+f-k = f+d+e-k by omega]
      exact to_pairs (rotate_check (rotate_check h))
  · rintro ⟨h₁,h₂,h₃⟩ a b c ⟨ha,_⟩ ⟨hb,_⟩ ⟨hc,_⟩ hsum
    let T := d+e+f-k - (A a + B b + C c)
    let w := (p:ℤ)-a-b-c
    have h₁' (h : 0 < a) : w*ceilBound (A a) d a ≤ T := by
      have hh := PairTest.iff_triples.mp h₁ a b c h hb hc hsum
      unfold T w
      omega
    have h₂' (h : 0 < b) : w*ceilBound (B b) e b ≤ T := by
      have hh := PairTest.iff_triples.mp h₂ b c a h hc ha (by omega)
      rw [show (p:ℤ)-b-c-a = w by unfold w; omega] at hh
      unfold T
      omega
    have h₃' (h : 0 < c) : w*ceilBound (C c) f c ≤ T := by
      have hh := PairTest.iff_triples.mp h₃ c a b h ha hb (by omega)
      rw [show (p:ℤ)-c-a-b = w by unfold w; omega] at hh
      unfold T
      omega
    obtain ⟨x,hx,hy,hz,hs⟩ := recover ha hb hc (show 0 ≤ w by unfold w; omega)
      (by unfold w; omega) (by rintro rfl; omega) (by rintro rfl; omega)
      (by rintro rfl; omega) h₁' h₂' h₃'
    refine ⟨x,hx,hy,hz,?_⟩
    unfold T w at hs
    omega

theorem topLine_zero (p n : ℕ) [NeZero p] (d k : ℤ) : topLine p n d k 0 = 0 := by
  have h : (p:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne p)
  simp [topLine, min_eq_right (Int.emod_nonneg _ h)]

theorem allCheck_iff_paired (p a b c d e f : ℕ) [NeZero p] :
    AllCheck p a b c d e f ↔
      ∀ k : ℤ, 0 ≤ k → k < p → Paired p d e f k
        (topLine p a d k) (topLine p b e k) (topLine p c f k) := by
  unfold AllCheck
  refine forall_congr' fun k => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  exact check_iff_paired (NeZero.pos p) (by omega) (by omega) (by omega)
    (topLine_zero ..) (topLine_zero ..) (topLine_zero ..)

end Burning
