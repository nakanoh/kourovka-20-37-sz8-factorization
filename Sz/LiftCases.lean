module

public import Sz.LiftWords

@[expose] public section

namespace Sz

/-- The arithmetic inventory of the twenty nonexceptional smaller factors. -/
private theorem sizes (a b : ℕ) (hab : 29120 = a * b) (hle : a ≤ b)
    (he : a ∉ ([35,40,70,80,91,104,140,160] : List ℕ)) :
    a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 8 ∨ a = 16 ∨ a = 32 ∨ a = 64 ∨
    a = 5 ∨ a = 10 ∨ a = 20 ∨ a = 13 ∨ a = 26 ∨ a = 52 ∨
    a = 7 ∨ a = 14 ∨ a = 28 ∨ a = 56 ∨ a = 112 ∨ b = 448 ∨ b = 224 := by
  have ha : a < 171 := by
    by_contra! hh
    have := Nat.mul_le_mul hh (hh.trans hle)
    omega
  have pos : 0 < a := Nat.pos_of_mul_pos_right (hab ▸ (by decide : 0 < 29120))
  have check : ∀ i : Fin 171, 29120 % i.val = 0 →
      i.val ∉ ([35,40,70,80,91,104,140,160] : List ℕ) →
      i.val = 1 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 8 ∨ i.val = 16 ∨
      i.val = 32 ∨ i.val = 64 ∨ i.val = 5 ∨ i.val = 10 ∨ i.val = 20 ∨
      i.val = 13 ∨ i.val = 26 ∨ i.val = 52 ∨ i.val = 7 ∨ i.val = 14 ∨
      i.val = 28 ∨ i.val = 56 ∨ i.val = 112 ∨ 29120 / i.val = 448 ∨ 29120 / i.val = 224 := by
    decide +kernel
  rw [← Nat.div_eq_of_eq_mul_right pos hab]
  exact check ⟨a, ha⟩ (Nat.mod_eq_zero_of_dvd ⟨b, hab⟩) he

/-- Exhaust all subgroup lifts. For each mixed size, the complement in one
of the four subgroups of orders 14, 20, 52 and 448 is a power of two. -/
theorem lifted_of_448 (H : Subgroup Sz8) (hH : Nat.card H = 448)
    (hc : Nat.card Sz8 = 29120) (a b : ℕ) (hab : 29120 = a*b) (hle : a ≤ b)
    (he : a ∉ ([35,40,70,80,91,104,140,160] : List ℕ)) : Pair Sz8 a b := by
  obtain ⟨M, hM⟩ := Small.subgroup14
  obtain ⟨K, hK⟩ := Small.subgroup20
  obtain ⟨L, hL⟩ := Small.subgroup52
  have h := hc.trans hab
  rcases sizes a b hab hle he with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pair_pow 2 0 h
  · exact pair_pow 2 1 h
  · exact pair_pow 2 2 h
  · exact pair_pow 2 3 h
  · exact pair_pow 2 4 h
  · exact pair_pow 2 5 h
  · exact pair_pow 2 6 h
  · exact pair_lift_pow K h 2 hK
  · exact pair_lift_pow K h 1 hK
  · exact pair_of_subgroup h K hK
  · exact pair_lift_pow L h 2 hL
  · exact pair_lift_pow L h 1 hL
  · exact pair_of_subgroup h L hL
  · exact pair_lift_pow M h 1 hM
  · exact pair_of_subgroup h M hM
  · exact pair_lift_pow H h 4 hH
  · exact pair_lift_pow H h 3 hH
  · exact pair_lift_pow H h 2 hH
  · exact pair_symm (pair_of_subgroup (h.trans (Nat.mul_comm _ _)) H hH)
  · exact pair_symm (pair_lift_pow H (h.trans (Nat.mul_comm _ _)) 1 hH)

end Sz
