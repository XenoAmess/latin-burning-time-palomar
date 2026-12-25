module

public import Burning.Residues
public import Burning.Dual
public import Burning.Supply
public import Burning.EmptyPrime
public import Burning.Extrema

@[expose] public section

namespace Burning
variable {p : ℕ} [NeZero p]

/-- The worst intercept for a single slope can be attained independently in each part. -/
theorem allSupply_pos (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [Nonempty I] [Nonempty J]
    [Nonempty K] (d e f : ℕ) :
    AllSupply p I J K d e f ↔ AllCheck p (Fintype.card I) (Fintype.card J) (Fintype.card K) d e f := by
  constructor
  · intro h k h0 hp i j l hi hj hl hs
    obtain ⟨w,hw,hw'⟩ := topLine_attain I (d:ℤ) k i hi
    obtain ⟨v,hv,hv'⟩ := topLine_attain J (e:ℤ) k j hj
    obtain ⟨u,hu,hu'⟩ := topLine_attain K (f:ℤ) k l hl
    obtain ⟨x,a,b,c,ha,hb,hc,ha',hb',hc',ht⟩ :=
      (supply_iff hw hv hu).mp (h k h0 hp w v u hw hv hu)
    rw [← hw', ← hv', ← hu']
    exact check_of_peak ha hb hc ha' hb' hc' ht i j l hi hj hl hs
  · intro h k h0 hp w v u hw hv hu
    apply (supply_iff hw hv hu).mpr
    apply dual
    intro i j l hi hj hl hs
    obtain ⟨x,hx⟩ := h k h0 hp i j l hi hj hl hs
    have h₁ := topLine_bound hw hi
    have h₂ := topLine_bound hv hj
    have h₃ := topLine_bound hu hl
    exact ⟨x, by omega⟩

def Deadline (p a b c n : ℕ) : Prop :=
  let m := diag n
  let l := off n
  if a = 0 then
    EmptyCheck p b c m l l ∧ EmptyCheck p b c l m l ∧ EmptyCheck p b c l l m
  else
    AllCheck p a b c m l l ∧ AllCheck p b c a m l l ∧ AllCheck p c a b m l l

variable {p r : ℕ} [Fact p.Prime] {A B C : Set (V p r)}

theorem full_rotate (h : ∃ t, Full A B C t) : ∃ t, Full B C A t := by
  obtain ⟨t, a,b,c⟩ := h
  exact ⟨t,b,c,a⟩

theorem full_supply [Fintype A] [Fintype B] [Fintype C]
    (h : ∃ t, Full A B C t) (hc : Nat.card A + Nat.card B + Nat.card C = r+2) (n : ℕ) :
    Full A B C (n+1) ↔
      AllSupply p A B C (diag n) (off n) (off n) ∧
      AllSupply p B C A (diag n) (off n) (off n) ∧
      AllSupply p C A B (diag n) (off n) (off n) := by
  have h' := full_rotate h
  have h'' := full_rotate h'
  rw [Full, burn_coords h hc (two_of_full h), burn_coords h' (by omega) (two_of_full h'),
      burn_coords h'' (by omega) (two_of_full h''), covers_supply, covers_supply, covers_supply]

theorem full_deadline (h : ∃ t, Full A B C t)
    (hc : Nat.card A + Nat.card B + Nat.card C = r+2)
    (hb : 0 < Nat.card B) (hc' : 0 < Nat.card C) (n : ℕ) :
    Full A B C (n+1) ↔ Deadline p (Nat.card A) (Nat.card B) (Nat.card C) n := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let := Fintype.ofFinite C
  have : Nonempty B := (Nat.card_pos_iff.mp hb).1
  have : Nonempty C := (Nat.card_pos_iff.mp hc').1
  rw [full_supply h hc, Deadline]
  dsimp only
  split
  · next ha =>
    have : IsEmpty A := not_nonempty_iff.mp fun h => by
      have : 0 < Nat.card A := Nat.card_pos_iff.mpr ⟨h,inferInstance⟩
      omega
    rw [Nat.card_eq_fintype_card (α := B), Nat.card_eq_fintype_card (α := C),
      ← allSupply_empty A B C, ← allSupply_empty A B C, ← allSupply_empty A B C]
    exact ⟨fun ⟨x,y,z⟩ => ⟨x,rotate_supply (rotate_supply y),rotate_supply z⟩,
      fun ⟨x,y,z⟩ => ⟨x,rotate_supply y,rotate_supply (rotate_supply z)⟩⟩
  · next ha =>
    have : Nonempty A := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero ha)).1
    simp only [allSupply_pos, Nat.card_eq_fintype_card]

end Burning
