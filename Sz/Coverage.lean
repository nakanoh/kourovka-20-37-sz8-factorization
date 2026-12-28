module

public import Sz.LiftTheory
public import Sz.Extension

@[expose] public section
namespace Sz.Coverage

/-- Order, available subgroup orders, and the direct smaller factors. -/
abbrev Row := ℕ × List ℕ × List ℕ

def rows : List Row := [
  (12180, [406, 30, 28, 60], [21, 35, 42, 70, 84, 87, 105]),
  (14880, [465, 30, 32, 60, 24], [40, 48, 62, 80, 120]),
  (20160, [2520], []),
  (20160, [960, 360, 168], [35, 70, 140]),
  (25308, [666, 36, 38, 12], [57, 148]),
  (25920, [960, 648, 576], []),
  (29120, [448, 14, 52, 20], [35, 40, 70, 80, 91, 104, 140, 160]),
  (32736, [992, 66, 62], [12, 24, 44, 48, 88, 93, 96, 176]),
  (34440, [820, 40, 42, 24, 60], [28, 35, 56, 70, 105, 120, 123, 140]),
  (39732, [903, 42, 44, 12], [28, 33, 66, 77, 84, 86, 154, 172]),
  (51888, [1081, 46, 48], [69, 92, 94, 138, 141, 184, 188])]

def divisors (r : Row) : List ℕ :=
  (List.range 243).filter (fun a => decide (0 < a ∧ a*a ≤ r.1 ∧ r.1 % a = 0))

def missing (r : Row) : List ℕ :=
  (divisors r).filter (fun a =>
    r.2.1.all (fun d => decide (d % a ≠ 0 ∧ d % (r.1/a) ≠ 0)))

/-- Independent of the existence of groups and of the classification. -/
def Report : Prop :=
  rows.length = 11 ∧
  (rows.map (fun r => r.2.1.length)).sum = 39 ∧
  (rows.map (fun r => (divisors r).length)).sum = 313 ∧
  (rows.map (fun r => r.2.2.length)).sum = 56 ∧
  (rows.map (fun r => (divisors r).length - r.2.2.length)).sum = 257 ∧
  (rows.map (fun r => r.2.2.length * r.1)).sum = 1722196 ∧
  ∀ r ∈ rows, r.1 ≤ 58799 ∧ (∀ d ∈ r.2.1, d ≤ 10000) ∧ missing r = r.2.2

/-- Exactly the finite evidence used for a row outside the Suzuki proof. -/
def Evidence (G : Type) [Group G] (r : Row) : Prop :=
  Nat.card G = r.1 ∧
  (∀ d ∈ r.2.1, ∃ M : Subgroup G, Nat.card M = d) ∧
  (∀ a ∈ r.2.2, Pair G a (r.1/a))

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem report : Report := by unfold Report; decide +kernel

theorem from_row (hsmall : ∀ (H : Type) [Group H] [Finite H] [IsSimpleGroup H],
    Nat.card H ≤ 10000 → F H) (G : Type) [Group G] [Finite G] (r : Row)
    (hr : r ∈ rows) (h : Evidence G r) : F G := by
  obtain ⟨hc, hsub, hdir⟩ := h
  obtain ⟨hu, hd, hm⟩ := report.2.2.2.2.2.2 r hr
  have small (a b : ℕ) (hab : Nat.card G = a*b) (hle : a ≤ b) : Pair G a b := by
    have hsize := hc.symm.trans hab
    have ha : 0 < a := Nat.pos_of_mul_pos_right (hab ▸ Nat.card_pos (α := G))
    have hdv : r.1 / a = b := Nat.div_eq_of_eq_mul_right ha hsize
    have ha2 : a*a ≤ r.1 := hsize.symm ▸ Nat.mul_le_mul_left a hle
    have ha243 : a < 243 := by
      by_contra! hge
      have hsq := Nat.mul_le_mul hge hge
      omega
    have hin : a ∈ divisors r := List.mem_filter.mpr
      ⟨List.mem_range.mpr ha243, decide_eq_true ⟨ha,ha2,Nat.mod_eq_zero_of_dvd ⟨b,hsize⟩⟩⟩
    by_cases he : a ∈ r.2.2
    · exact hdv ▸ hdir a he
    rw [← hm, missing, List.mem_filter] at he
    have hc' := fun hall => he ⟨hin, hall⟩
    simp only [List.all_eq_true, decide_eq_true_eq, hdv] at hc'
    obtain ⟨d,hh'⟩ := not_forall.mp hc'
    obtain ⟨hmem,hh⟩ := not_forall.mp hh'
    obtain ⟨M,hM⟩ := hsub d hmem
    have hf := reduce_to_simple 10000 (fun H _ _ _ _ hle => hsmall H hle) M
      (hM.trans_le (hd d hmem))
    by_cases h₁ : d % a = 0
    · obtain ⟨c,e⟩ := Nat.dvd_of_mod_eq_zero h₁
      exact pair_lift M hab (hM.trans e) (hf _ _ (hM.trans e))
    · have h₂ : d % b = 0 := Classical.byContradiction fun h₂ => hh ⟨h₁,h₂⟩
      obtain ⟨c,e⟩ := Nat.dvd_of_mod_eq_zero h₂
      exact pair_symm (pair_lift M (hab.trans (Nat.mul_comm _ _)) (hM.trans e)
        (hf _ _ (hM.trans e)))
  intro a b hab
  rcases le_total a b with le|le
  · exact small _ _ hab le
  · exact pair_symm (small _ _ (hab.trans (Nat.mul_comm _ _)) le)

end Sz.Coverage
