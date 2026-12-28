module

public import Sz.Order
public import Sz.LiftCases

public section

namespace Sz

/-- The twenty nonexceptional unordered factor pairs, including the unit pair. -/
theorem lifted (hc : Nat.card Sz8 = 29120) (a b : ℕ) (hab : 29120 = a*b) (hle : a ≤ b)
    (he : a ∉ ([35,40,70,80,91,104,140,160] : List ℕ)) : Pair Sz8 a b :=
  lifted_of_448 H (card_H hc) hc a b hab hle he

/-- Combine the eight directly certified pairs with the subgroup lifts.
Inverting the two sets in reverse order handles the opposite orientation. -/
theorem assemble (hc : Nat.card Sz8 = 29120)
    (h35 : Pair Sz8 35 832) (h40 : Pair Sz8 40 728) (h70 : Pair Sz8 70 416)
    (h80 : Pair Sz8 80 364) (h91 : Pair Sz8 91 320) (h104 : Pair Sz8 104 280)
    (h140 : Pair Sz8 140 208) (h160 : Pair Sz8 160 182) : F Sz8 := by
  have small (a b : ℕ) (h : 29120 = a * b) (le : a ≤ b) : Pair Sz8 a b := by
    by_cases he : a ∈ ([35,40,70,80,91,104,140,160] : List ℕ)
    · have pos : 0 < a := Nat.pos_of_mul_pos_right (h ▸ (by decide : 0 < 29120))
      rw [← Nat.div_eq_of_eq_mul_right pos h]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact h35
      · exact h40
      · exact h70
      · exact h80
      · exact h91
      · exact h104
      · exact h140
      · exact h160
    · exact lifted hc a b h le he
  intro a b h
  rw [hc] at h
  rcases le_total a b with le|le
  · exact small a b h le
  · exact pair_symm (small b a (h.trans (Nat.mul_comm _ _)) le)

end Sz
