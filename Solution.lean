module

public import Sz.Ovoid
public import Sz.Extension
public import Sz.Lift
public import Sz.Coverage
public import Sz.Direct35
public import Sz.Direct40
public import Sz.Direct70
public import Sz.Direct80
public import Sz.Direct91
public import Sz.Direct104
public import Sz.Direct140
public import Sz.Direct160

public section

namespace Sz.Result
open scoped Pointwise
open Sz

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem ovoid_generators :
    Ovoid.agrees T Ovoid.shift ∧ Ovoid.agrees D Ovoid.diag ∧ Ovoid.agrees J Ovoid.rev :=
  Ovoid.match_tables

theorem order : Nat.card Sz8 = 29120 :=
  Cert.P70.result.1

theorem words_70 : Exact 70 416 Cert.P70.left Cert.P70.right :=
  Cert.P70.result.2

theorem words_140 : Exact 208 140 Cert.P140.left Cert.P140.right :=
  Cert.P140.result.2

theorem pair_35 : Pair Sz8 35 832 :=
  Cert.P35.result.2.pair

theorem pair_40 : Pair Sz8 40 728 :=
  Cert.P40.result.2.pair

theorem pair_70 : Pair Sz8 70 416 :=
  Cert.P70.result.2.pair

theorem pair_80 : Pair Sz8 80 364 :=
  Cert.P80.result.2.pair

theorem pair_91 : Pair Sz8 91 320 :=
  pair_symm Cert.P91.result.2.pair

theorem pair_104 : Pair Sz8 104 280 :=
  Cert.P104.result.2.pair

theorem pair_140 : Pair Sz8 140 208 :=
  pair_symm Cert.P140.result.2.pair

theorem pair_160 : Pair Sz8 160 182 :=
  Cert.P160.result.2.pair

theorem subgroups :
    (∃ U : Subgroup Sz8, Nat.card U = 448) ∧
    (∃ U : Subgroup Sz8, Nat.card U = 14) ∧
    (∃ U : Subgroup Sz8, Nat.card U = 52) ∧
    (∃ U : Subgroup Sz8, Nat.card U = 20) :=
  ⟨⟨H, card_H order⟩, Small.subgroup14, Small.subgroup52, Small.subgroup20⟩

theorem subgroup_lift {G : Type} [Group G] [Finite G] (M : Subgroup G) {a b c : ℕ}
    (hab : Nat.card G = a*b) (hac : Nat.card M = a*c) (h : Pair M a c) : Pair G a b :=
  pair_lift M hab hac h

theorem twenty_lifts (a b : ℕ) (hab : 29120 = a*b) (hle : a ≤ b)
    (he : a ∉ ([35,40,70,80,91,104,140,160] : List ℕ)) : Pair Sz8 a b :=
  lifted order a b hab hle he

theorem sz8_all :
    ∀ a b : ℕ, Nat.card Sz8 = a * b →
      ∃ A B : Set Sz8, A.ncard = a ∧ B.ncard = b ∧ A * B = Set.univ :=
  assemble order pair_35 pair_40 pair_70 pair_80 pair_91 pair_104 pair_140 pair_160

theorem inventory :
    let sizes : List ℕ :=
      [1,2,4,5,7,8,10,13,14,16,20,26,28,32,35,40,52,56,64,65,70,80,91,104,112,130,140,160]
    sizes.length = 28 ∧ sizes.Nodup ∧
      (∀ a b : ℕ, 29120 = a*b → a ≤ b → a ∈ sizes) ∧
      (∀ a ∈ sizes, Pair Sz8 a (29120 / a)) := by
  let sizes : List ℕ :=
    [1,2,4,5,7,8,10,13,14,16,20,26,28,32,35,40,52,56,64,65,70,80,91,104,112,130,140,160]
  have hd : ∀ i : Fin 171, 29120 % i.val = 0 → i.val ∈ sizes := by unfold sizes; decide +kernel
  have hm : ∀ a ∈ sizes, 29120 = a * (29120/a) := by unfold sizes; decide +kernel
  refine ⟨by decide, by decide, ?_, fun a h => sz8_all _ _ (order.trans (hm a h))⟩
  intro a b hab hle
  have ha : a < 171 := by
    by_contra! hh
    have := Nat.mul_le_mul hh (hh.trans hle)
    omega
  exact hd ⟨a,ha⟩ (Nat.mod_eq_zero_of_dvd ⟨b,hab⟩)

theorem audit_arithmetic : Coverage.Report :=
  Coverage.report

theorem row_reduction (hsmall : ∀ (H : Type) [Group H] [Finite H] [IsSimpleGroup H],
    Nat.card H ≤ 10000 → F H) (G : Type) [Group G] [Finite G] (r : Coverage.Row)
    (hr : r ∈ Coverage.rows) (h : Coverage.Evidence G r) : F G :=
  Coverage.from_row hsmall G r hr h

theorem normal_extension {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hN : F N) (hQ : F (G ⧸ N)) : F G :=
  extension N hN hQ

theorem conditional_order_bound
    (hsmall : ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G], Nat.card G ≤ 10000 → F G)
    (hclass : ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
      ¬ IsMulCommutative G → 10000 < Nat.card G → Nat.card G ≤ 58799 →
      (Nat.card G = 29120 ∧ Nonempty (G ≃* Sz8)) ∨
      Nat.card G ∈ ([12180,14880,20160,25308,25920,32736,34440,39732,51888] : List ℕ))
    (hother : ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
      Nat.card G ∈ ([12180,14880,20160,25308,25920,32736,34440,39732,51888] : List ℕ) →
      ∃ r ∈ Coverage.rows, Coverage.Evidence G r)
    (G : Type) [Group G] [Finite G] (hb : Nat.card G ≤ 58799) : F G :=
  ceiling sz8_all hsmall hclass (fun H _ _ _ hm => by
    obtain ⟨r, hr, he⟩ := hother H hm
    exact row_reduction hsmall H r hr he) G hb

theorem conditional_factor_bound
    (hsmall : ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G], Nat.card G ≤ 10000 → F G)
    (hclass : ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
      ¬ IsMulCommutative G → 10000 < Nat.card G → Nat.card G ≤ 58799 →
      (Nat.card G = 29120 ∧ Nonempty (G ≃* Sz8)) ∨
      Nat.card G ∈ ([12180,14880,20160,25308,25920,32736,34440,39732,51888] : List ℕ))
    (hother : ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
      Nat.card G ∈ ([12180,14880,20160,25308,25920,32736,34440,39732,51888] : List ℕ) →
      ∃ r ∈ Coverage.rows, Coverage.Evidence G r)
    (G : Type) [Group G] [Finite G] (n : ℕ) (S : ℕ → Subgroup G)
    (h0 : S 0 = ⊥) (ht : S n = ⊤)
    (hsub : ∀ i < n, S i ≤ S (i + 1))
    (hnormal : ∀ i < n, ((S i).subgroupOf (S (i + 1))).Normal)
    (hfactors : ∀ i (hi : i < n),
      letI := hnormal i hi
      let Q := (S (i + 1)) ⧸ ((S i).subgroupOf (S (i + 1)))
      IsSimpleGroup Q ∧ (IsMulCommutative Q ∨ Nat.card Q ≤ 58799)) : F G :=
  series_ceiling sz8_all hsmall hclass (fun H _ _ _ hm => by
    obtain ⟨r, hr, he⟩ := hother H hm
    exact row_reduction hsmall H r hr he) G n S h0 ht hsub hnormal hfactors

end Sz.Result
