module

public import Sz.Base

@[expose] public section
namespace Sz
open scoped Pointwise

def Exact (a b : ℕ) (l r : ℕ → Sz8) : Prop :=
  let A := Set.range (fun i : Fin a => l i.val)
  let B := Set.range (fun j : Fin b => r j.val)
  A.ncard = a ∧ B.ncard = b ∧ A * B = Set.univ

theorem Exact.pair {a b : ℕ} {l r : ℕ → Sz8} (h : Exact a b l r) : Pair Sz8 a b :=
  ⟨Set.range (fun i : Fin a => l i.val), Set.range (fun j : Fin b => r j.val), h⟩

namespace Cert

def t : Sz8 := ⟨T, Subgroup.subset_closure (by simp)⟩
def d : Sz8 := ⟨D, Subgroup.subset_closure (by simp)⟩
def j : Sz8 := ⟨J, Subgroup.subset_closure (by simp)⟩

def scan (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && scan f n

theorem scan_spec {f : ℕ → Bool} {n : ℕ} :
    scan f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨he, hl⟩ i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h
      · exact he
      · exact hl _ h
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

def code (dec : ℕ → ℕ → ℕ → ℕ) (g : Sz8) : ℕ :=
  dec (g.val 64).val (g.val 0).val (g.val 8).val

/-- Cached images: all 65 images on the left, and just 64, 0 and 8
on the right. Both are checked against words in the generators. -/
def entry (s x : ℕ) := Nat.mod (Nat.shiftRight s (Nat.mul 8 x)) 256

def row (dec : ℕ → ℕ → ℕ → ℕ) (lhs rhs b i : ℕ) : Bool :=
  scan (fun k => Nat.beq (dec
    (entry lhs (Nat.add (Nat.mul 65 i) (entry rhs (Nat.mul 3 k))))
    (entry lhs (Nat.add (Nat.mul 65 i) (entry rhs (Nat.add (Nat.mul 3 k) 1))))
    (entry lhs (Nat.add (Nat.mul 65 i) (entry rhs (Nat.add (Nat.mul 3 k) 2)))))
    (Nat.add (Nat.mul 1024 i) k)) b

def part (f : ℕ → Bool) (start count : ℕ) :=
  scan (fun i => f (start+i)) count

theorem join {f : ℕ → Bool} {i n m : ℕ}
    (h : part f i n = true) (k : part f (i+n) m = true) :
    part f i (n+m) = true := by
  apply scan_spec.mpr
  intro j hj
  by_cases h' : j < n
  · exact scan_spec.mp h j h'
  · have t : j - n < m := by omega
    have hx : f (i+n+(j-n)) = true := scan_spec.mp k _ t
    rwa [show i+n+(j-n) = i+j by omega] at hx

/-- Decoding is a left inverse of the ordered product table. It need not
have any specified behavior on triples that do not arise. -/
theorem certify {a b : ℕ} (l r : ℕ → Sz8)
    (upper : Nat.card Sz8 ≤ 29120) (hab : a*b = 29120) (hb : b ≤ 1024)
    (dec : ℕ → ℕ → ℕ → ℕ)
    (lhs rhs : ℕ)
    (hl : ∀ i : Fin a, ∀ w : Fin 65,
      ((l i.val).val w).val = entry lhs (65*i.val+w.val))
    (hr : ∀ i : Fin b, ((r i.val).val 64).val = entry rhs (3*i.val) ∧
      ((r i.val).val 0).val = entry rhs (3*i.val+1) ∧
      ((r i.val).val 8).val = entry rhs (3*i.val+2))
    (h : part (row dec lhs rhs b) 0 a = true) :
    Nat.card Sz8 = 29120 ∧ Exact a b l r := by
  let g : Fin a × Fin b → Sz8 := fun x => l x.1.val * r x.2.val
  have hidx (x : Fin a × Fin b) : code dec (g x) = 1024*x.1.val + x.2.val := by
    have q : row dec lhs rhs b (0+x.1.val) = true := scan_spec.mp h _ x.1.isLt
    rw [Nat.zero_add] at q
    change dec (((l x.1.val).val ((r x.2.val).val 64))).val
      (((l x.1.val).val ((r x.2.val).val 0))).val
      (((l x.1.val).val ((r x.2.val).val 8))).val = _
    rw [hl, hl, hl, (hr x.2).1, (hr x.2).2.1, (hr x.2).2.2]
    exact Nat.beq_eq.mp ((scan_spec.mp q) x.2.val x.2.isLt)
  have inj : Function.Injective g := by
    intro x y he
    have hh := (hidx x).symm.trans ((congrArg (code dec) he).trans (hidx y))
    apply Prod.ext <;> apply Fin.ext <;> omega
  let := Fintype.ofFinite Sz8
  have le := Fintype.card_le_of_injective g inj
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod,
    Nat.card_fin, Nat.card_fin, hab] at le
  have hc := Nat.le_antisymm upper le
  have bij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod,
      Nat.card_fin, Nat.card_fin, hab, hc]⟩
  have h₁ : Function.Injective (fun i : Fin a => l i.val) := by
    intro i k he
    have bp : 0 < b := Nat.pos_of_mul_pos_left (by rw [hab]; decide : 0 < a*b)
    exact congrArg Prod.fst (inj (a₁ := (i, ⟨0,bp⟩)) (a₂ := (k, ⟨0,bp⟩))
      (congrArg (· * r 0) he))
  have h₂ : Function.Injective (fun i : Fin b => r i.val) := by
    intro i k he
    have ap : 0 < a := Nat.pos_of_mul_pos_right (by rw [hab]; decide : 0 < a*b)
    exact congrArg Prod.snd (inj (a₁ := (⟨0,ap⟩,i)) (a₂ := (⟨0,ap⟩,k))
      (congrArg (l 0 * ·) he))
  refine ⟨hc, (Set.ncard_range_of_injective h₁).trans (Nat.card_fin _),
    (Set.ncard_range_of_injective h₂).trans (Nat.card_fin _), Set.eq_univ_iff_forall.mpr ?_⟩
  intro z
  obtain ⟨x, hx⟩ := bij.surjective z
  exact Set.mem_mul.mpr ⟨_, ⟨x.1,rfl⟩, _, ⟨x.2,rfl⟩, hx⟩

end Cert
end Sz
