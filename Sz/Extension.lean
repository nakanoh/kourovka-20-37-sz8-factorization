module

public import Sz.Base
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Mathlib.Algebra.GCDMonoid.Nat

/-!
# Extensions and the conditional ceiling

The arithmetic of an extension and the induction on the order are uniform.
The small simple group inputs occur only as hypotheses of the two corollaries.
-/

public section

namespace Sz

open scoped Pointwise

/-- A covering product whose two upper bounds multiply to the order must
attain both bounds. This avoids any uniqueness assumption on the lifts. -/
private theorem pair_of_cover {G : Type} [Group G] [Finite G] {a b : ℕ}
    (h : Nat.card G = a * b) (A B : Set G) (ha : A.ncard ≤ a) (hb : B.ncard ≤ b)
    (hc : A * B = Set.univ) : Pair G a b := by
  have hle : (A * B).ncard ≤ A.ncard * B.ncard :=
    Set.ncard_image2_le A.toFinite B.toFinite
  rw [hc, Set.ncard_univ, h] at hle
  have hp : 0 < a * b := h ▸ Nat.card_pos (α := G)
  refine ⟨A, B, ha.eq_of_not_lt ?_, hb.eq_of_not_lt ?_, hc⟩
  · exact fun hlt => hle.not_gt <| Nat.mul_lt_mul_of_lt_of_le hlt hb (Nat.pos_of_mul_pos_left hp)
  · rw [mul_comm a, mul_comm A.ncard] at hle
    exact fun hlt => hle.not_gt <| Nat.mul_lt_mul_of_lt_of_le hlt ha (Nat.pos_of_mul_pos_right hp)

/-- BGV's extension step. Split the order of the normal subgroup across
the requested factors. Insert the two factors of the normal subgroup
between chosen representatives of the two quotient sets. -/
theorem extension {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hN : F N) (hQ : F (G ⧸ N)) : F G := by
  intro a b h
  have hd : Nat.card N ∣ a * b := h ▸ N.card_subgroup_dvd_card
  obtain ⟨c, e, ⟨u, rfl⟩, ⟨v, rfl⟩, hce⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  have huv : Nat.card (G ⧸ N) = u * v := by
    apply Nat.mul_right_cancel (Nat.card_pos (α := N))
    rw [← N.card_eq_card_quotient_mul_card_subgroup, h, hce, mul_mul_mul_comm c,
      mul_comm (c * e)]
  obtain ⟨C, E, hC, hE, hCE⟩ := hN c e hce
  obtain ⟨U, V, hU, hV, hUV⟩ := hQ u v huv
  obtain ⟨r, hr⟩ := (QuotientGroup.mk'_surjective N).hasRightInverse
  refine pair_of_cover h (Set.image2 (fun x (t : N) => r x * (t : G)) U C)
      (Set.image2 (fun (t : N) y => (t : G) * r y) E V) ?_ ?_ ?_
  · rw [mul_comm c, ← hU, ← hC]
    exact Set.ncard_image2_le U.toFinite C.toFinite
  · rw [← hE, ← hV]
    exact Set.ncard_image2_le E.toFinite V.toFinite
  apply Set.eq_univ_iff_forall.mpr
  intro g
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_mul.mp
    (Set.eq_univ_iff_forall.mp hUV (QuotientGroup.mk' N g))
  have hm : (r x)⁻¹ * g * (r y)⁻¹ ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' N _ = 1
    rw [map_mul, map_mul, map_inv, map_inv, hr x, hr y, ← hxy,
      inv_mul_cancel_left, mul_inv_cancel]
  obtain ⟨t, ht, w, hw, htw⟩ := Set.mem_mul.mp (Set.eq_univ_iff_forall.mp hCE ⟨_, hm⟩)
  refine Set.mem_mul.mpr ⟨_, Set.mem_image2.mpr ⟨x, hx, t, ht, rfl⟩,
    _, Set.mem_image2.mpr ⟨w, hw, y, hy, rfl⟩, ?_⟩
  rw [mul_assoc, ← mul_assoc (t : G), ← N.coe_mul, htw]
  simp only [mul_assoc, inv_mul_cancel, mul_one, mul_inv_cancel_left]

/-- Transporting both subsets through an isomorphism preserves their product. -/
theorem F_of_equiv {G H : Type} [Group G] [Group H] (e : G ≃* H) (hf : F H) : F G := by
  intro a b hab
  rw [Nat.card_congr e.toEquiv] at hab
  obtain ⟨A, B, ha, hb, h⟩ := hf a b hab
  refine ⟨e.symm '' A, e.symm '' B, ?_, ?_, ?_⟩
  · exact (Set.ncard_image_of_injective A e.symm.injective).trans ha
  · exact (Set.ncard_image_of_injective B e.symm.injective).trans hb
  · rw [← Set.image_mul, h, Set.image_univ_of_surjective e.symm.surjective]

private theorem F_prime (G : Type) [Group G] (hp : (Nat.card G).Prime) : F G := by
  intro a b h
  rw [h] at hp
  rcases Nat.prime_mul_iff.mp hp with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · rw [mul_one] at h
    exact ⟨Set.univ, {1}, (Set.ncard_univ G).trans h, Set.ncard_singleton _,
      Set.univ_mul (Set.singleton_nonempty _)⟩
  · rw [one_mul] at h
    exact ⟨{1}, Set.univ, Set.ncard_singleton _, (Set.ncard_univ G).trans h,
      Set.mul_univ (Set.singleton_nonempty _)⟩

/-- Reduction to finite simple groups of order at most the chosen bound.
The simple abelian case follows from the prime order theorem. -/
theorem reduce_to_simple (k : ℕ)
    (hs : ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
      ¬ IsMulCommutative G → Nat.card G ≤ k → F G)
    (G : Type) [Group G] [Finite G] (hk : Nat.card G ≤ k) : F G := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_cases ht : Nat.card G = 1
    · intro a b hab
      have hab1 := hab.symm.trans ht
      obtain rfl : a = 1 := Nat.eq_one_of_mul_eq_one_right hab1
      obtain rfl : b = 1 := Nat.eq_one_of_mul_eq_one_left hab1
      exact ⟨Set.univ, {1}, (Set.ncard_univ G).trans ht, Set.ncard_singleton _,
        Set.univ_mul (Set.singleton_nonempty _)⟩
    have hntr : Nontrivial G :=
      Finite.one_lt_card_iff_nontrivial.mp (lt_of_le_of_ne Nat.card_pos (Ne.symm ht))
    by_cases hsimple : IsSimpleGroup G
    · by_cases comm : IsMulCommutative G
      · exact F_prime G (Group.is_simple_iff_prime_card.mp hsimple)
      exact hs G comm hk
    rw [isSimpleGroup_iff] at hsimple
    obtain ⟨N, hN⟩ := not_forall.mp (fun h => hsimple ⟨hntr, h⟩)
    obtain ⟨hnormal, hn0⟩ := not_forall.mp hN
    have : Nontrivial N := N.nontrivial_iff_ne_bot.mpr fun h => hn0 (.inl h)
    have : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr fun h => hn0 (.inr h)
    have hltN : Nat.card N < Nat.card G := by
      rw [N.card_eq_card_quotient_mul_card_subgroup]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right
        (Finite.one_lt_card (α := G ⧸ N)) (Nat.card_pos (α := N))
    have hltQ : Nat.card (G ⧸ N) < Nat.card G := by
      rw [N.card_eq_card_quotient_mul_card_subgroup]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left
        (Finite.one_lt_card (α := N)) (Nat.card_pos (α := G ⧸ N))
    exact extension N (ih _ (hltN.trans_eq hn) N (hltN.le.trans hk) rfl)
      (ih _ (hltQ.trans_eq hn) (G ⧸ N) (hltQ.le.trans hk) rfl)

/-- The order bound uses three explicit inputs in addition to the Suzuki case.
Order 20160 covers both isomorphism types through the universal quantifier. -/
theorem ceiling (hSz : F Sz8)
    (hsmall : ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G], Nat.card G ≤ 10000 → F G)
    (hclass : ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
      ¬ IsMulCommutative G → 10000 < Nat.card G → Nat.card G ≤ 58799 →
      (Nat.card G = 29120 ∧ Nonempty (G ≃* Sz8)) ∨
      Nat.card G ∈ ([12180,14880,20160,25308,25920,32736,34440,39732,51888] : List ℕ))
    (hother : ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
      Nat.card G ∈ ([12180,14880,20160,25308,25920,32736,34440,39732,51888] : List ℕ) → F G)
    (G : Type) [Group G] [Finite G] (hb : Nat.card G ≤ 58799) : F G := by
  refine reduce_to_simple 58799 ?_ G hb
  intro H _ _ _ hcomm hle
  by_cases h : Nat.card H ≤ 10000
  · exact hsmall H h
  rcases hclass H hcomm (lt_of_not_ge h) hle with ⟨_, ⟨e⟩⟩ | hm
  · exact F_of_equiv e hSz
  exact hother H hm

/-- The group itself can have any finite order. Only the nonabelian
composition factors of the given subnormal series have a size constraint.
Entries of the sequence beyond index n are immaterial. -/
theorem series_ceiling (hSz : F Sz8)
    (hsmall : ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G], Nat.card G ≤ 10000 → F G)
    (hclass : ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
      ¬ IsMulCommutative G → 10000 < Nat.card G → Nat.card G ≤ 58799 →
      (Nat.card G = 29120 ∧ Nonempty (G ≃* Sz8)) ∨
      Nat.card G ∈ ([12180,14880,20160,25308,25920,32736,34440,39732,51888] : List ℕ))
    (hother : ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
      Nat.card G ∈ ([12180,14880,20160,25308,25920,32736,34440,39732,51888] : List ℕ) → F G)
    (G : Type) [Group G] [Finite G] (n : ℕ) (S : ℕ → Subgroup G)
    (h0 : S 0 = ⊥) (ht : S n = ⊤)
    (hsub : ∀ i < n, S i ≤ S (i + 1))
    (hnormal : ∀ i < n, ((S i).subgroupOf (S (i + 1))).Normal)
    (hfactors : ∀ i (hi : i < n),
      letI := hnormal i hi
      let Q := (S (i + 1)) ⧸ ((S i).subgroupOf (S (i + 1)))
      IsSimpleGroup Q ∧ (IsMulCommutative Q ∨ Nat.card Q ≤ 58799)) : F G := by
  have all : ∀ j ≤ n, F (S j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [h0]
      exact ceiling hSz hsmall hclass hother _ (by rw [Subgroup.card_bot]; decide)
    | succ i ih =>
      intro hi
      have hn := hnormal i hi
      obtain ⟨hsimple, hsize⟩ := hfactors i hi
      apply extension ((S i).subgroupOf (S (i + 1)))
      · exact F_of_equiv (Subgroup.subgroupOfEquivOfLe (hsub i hi)) (ih (Nat.le_of_lt hi))
      rcases hsize with comm | hbound
      · exact F_prime _ (Group.is_simple_iff_prime_card.mp hsimple)
      exact ceiling hSz hsmall hclass hother _ hbound
  have h := all n le_rfl
  rw [ht] at h
  exact F_of_equiv Subgroup.topEquiv.symm h

end Sz
