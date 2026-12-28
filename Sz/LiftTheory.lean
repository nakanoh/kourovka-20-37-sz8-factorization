module

public import Sz.Base
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Algebra.Group.Pointwise.Set.Card

@[expose] public section

namespace Sz
open scoped Pointwise
open Subgroup

variable {G : Type} [Group G] {a b c : ℕ}

/-- Inverting a product reverses the two factors. -/
theorem pair_symm (h : Pair G a b) : Pair G b a := by
  obtain ⟨A, B, ha, hb, hab⟩ := h
  exact ⟨B⁻¹, A⁻¹, (Set.ncard_inv _).trans hb, (Set.ncard_inv _).trans ha, by
    rw [← mul_inv_rev, hab, Set.inv_univ]⟩

variable [Finite G]

/-- The right cosets of a subgroup give a factorization. -/
theorem pair_of_subgroup (hab : Nat.card G = a * b)
    (H : Subgroup G) (ha : Nat.card H = a) : Pair G a b := by
  obtain ⟨B, hB, -⟩ := H.exists_isComplement_right 1
  refine ⟨H, B, ha, ?_, hB.mul_eq⟩
  apply Nat.eq_of_mul_eq_mul_left (n := Nat.card H) Nat.card_pos
  exact hB.card_mul_card.trans (by rw [hab, ha])

/-- Lift a factorization inside a subgroup by taking a right transversal.
The upper bound on the second set is attained because the product is surjective. -/
theorem pair_lift (H : Subgroup G) (hab : Nat.card G = a * b)
    (hac : Nat.card H = a * c) (h : Pair H a c) : Pair G a b := by
  obtain ⟨A, C, ha, hc, hAC⟩ := h
  obtain ⟨R, hR, -⟩ := H.exists_isComplement_right 1
  let S := H.subtype '' A
  let U := H.subtype '' C
  have hs : Nat.card S = a := (Set.ncard_image_of_injective A H.subtype_injective).trans ha
  have hu : Nat.card U = c := (Set.ncard_image_of_injective C H.subtype_injective).trans hc
  have surj : S * (U * R) = Set.univ := by
    have su : S * U = H := by
      unfold S U
      rw [← Set.image_mul, hAC]
      simp
    rw [← mul_assoc, su, hR.mul_eq]
  have pos : 0 < a := Nat.pos_of_mul_pos_right (hac ▸ Nat.card_pos (α := H))
  refine ⟨S, U * R, hs, ?_, surj⟩
  apply Nat.eq_of_mul_eq_mul_left pos
  change a * Nat.card (U * R) = a * b
  rw [← hab]
  apply le_antisymm
  · calc
      a * Nat.card (U * R) ≤ a * (Nat.card U * Nat.card R) :=
        Nat.mul_le_mul_left a Set.natCard_mul_le
      _ = Nat.card G := by rw [hu, ← mul_assoc, ← hac]; exact hR.card_mul_card
  · have hl := Set.natCard_mul_le (s := S) (t := U * R)
    rw [surj, Nat.card_univ, hs] at hl
    exact hl

/-- A prime-power factor follows directly from Sylow's theorem. -/
theorem pair_pow (p n : ℕ) [Fact p.Prime] (hab : Nat.card G = p ^ n * b) :
    Pair G (p ^ n) b := by
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) p
    (n := n) (by rw [hab]; exact dvd_mul_right _ _)
  exact pair_of_subgroup hab K hK

/-- If the complementary factor inside a subgroup is a power of two,
use a Sylow sub-subgroup, exchange the factors, and lift. -/
theorem pair_lift_pow (H : Subgroup G) (hab : Nat.card G = a * b)
    (n : ℕ) (hac : Nat.card H = a * 2 ^ n) : Pair G a b :=
  pair_lift H hab hac (pair_symm (pair_pow 2 n (hac.trans (Nat.mul_comm _ _))))

/-- Two cyclic groups of coprime order, the second normalizing the first.
Lagrange gives the lower bound and the product formula gives the upper bound. -/
theorem cyclic_join_card {x y : G} (hx : orderOf x = a) (hy : orderOf y = b)
    (cop : Nat.Coprime a b) (k : ℕ) (conj : y * x * y⁻¹ = x ^ k) :
    Nat.card ↥(zpowers x ⊔ zpowers y) = a * b := by
  have hn : zpowers y ≤ normalizer (zpowers x : Set G) := by
    rw [zpowers_le, mem_normalizer_iff_map_conj_eq]
    apply eq_of_le_of_card_ge
    · rw [MonoidHom.map_zpowers, zpowers_le]
      change y * x * y⁻¹ ∈ zpowers x
      rw [conj]
      exact pow_mem (mem_zpowers _) _
    · exact (card_map_of_injective (MulAut.conj y).injective).symm.le
  have h1 := (Nat.card_zpowers x).trans hx
  have h2 := (Nat.card_zpowers y).trans hy
  apply le_antisymm
  · change Nat.card ↥(↑(zpowers x ⊔ zpowers y : Subgroup G) : Set G) ≤ a * b
    rw [coe_mul_of_right_le_normalizer_left _ _ hn, ← h1, ← h2]
    exact Set.natCard_mul_le
  · apply Nat.le_of_dvd Nat.card_pos
    apply cop.mul_dvd_of_dvd_of_dvd
    · rw [← h1]; exact card_dvd_of_le le_sup_left
    · rw [← h2]; exact card_dvd_of_le le_sup_right

end Sz
