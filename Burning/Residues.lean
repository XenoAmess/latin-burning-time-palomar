module

public import Burning.Common

@[expose] public section

namespace Burning
variable {p : ℕ} [NeZero p]
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
variable {d e f : ℕ}

omit [DecidableEq I] in
theorem valid_iff (w : I → ZMod p) (d k : ℤ) :
    Valid w d k ↔ (∑ i, w i) = (d : ZMod p) - k := by
  rw [Valid, ← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [mass, Int.cast_add, Int.cast_sub, Int.cast_sum, Int.cast_natCast,
    ZMod.natCast_zmod_val]
  rw [← sub_neg_eq_add, sub_eq_zero, sub_eq_iff_eq_add, add_comm, sub_eq_add_neg]

theorem allSupply_any (h : AllSupply p I J K d e f) (k : ℤ)
    (w : I → ZMod p) (v : J → ZMod p) (u : K → ZMod p) (hw : Valid w d k)
    (hv : Valid v e k) (hu : Valid u f k) : Supply d e f w v u := by
  have hp : (0 : ℤ) < p := by exact_mod_cast NeZero.pos p
  apply h (k % p) (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp) w v u
  all_goals simp only [valid_iff, ZMod.intCast_mod] at *; assumption

theorem rotate_supply (h : AllSupply p I J K d e f) : AllSupply p J K I e f d := by
  intro k h0 hp y z x hy hz hx
  obtain ⟨a,b,c,ha,hb,hc,hx',hy',hz'⟩ := h k h0 hp x y z hx hy hz
  exact ⟨b,c,a,hb,hc,ha,hy',hz',hx'⟩

theorem covers_supply {p : ℕ} [Fact p.Prime] (n : ℕ) :
    Covers p I J K n ↔ AllSupply p I J K (diag n) (off n) (off n) := by
  constructor
  · intro h k _ _ x y z hx hy hz
    simp only [valid_iff, Int.cast_natCast] at hx hy hz
    exact h x y z (by rw [hx, hz]; abel) (hy.trans hz.symm)
  · intro h x y z hx hy
    let k : ZMod p := off n - (∑ i, z i)
    apply allSupply_any h k.val
    all_goals simp only [valid_iff, Int.cast_natCast, ZMod.natCast_zmod_val, k]
    · rw [sub_eq_iff_eq_add.mp hx]; abel
    · rw [hy]; abel
    · abel
end Burning
