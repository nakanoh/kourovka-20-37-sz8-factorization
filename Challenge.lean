module

public import Sz.Base
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.QuotientGroup.Finite

@[expose] public section

namespace Sz
open scoped Pointwise

def Exact (a b : ℕ) (l r : ℕ → Sz8) : Prop :=
  let A := Set.range (fun i : Fin a => l i.val)
  let B := Set.range (fun j : Fin b => r j.val)
  A.ncard = a ∧ B.ncard = b ∧ A * B = Set.univ

namespace Cert

def t : Sz8 := ⟨T, Subgroup.subset_closure (by simp)⟩
def d : Sz8 := ⟨D, Subgroup.subset_closure (by simp)⟩
def j : Sz8 := ⟨J, Subgroup.subset_closure (by simp)⟩

end Cert
end Sz

namespace Sz.Cert.P70

def xs (x : ℕ) : Sz8 :=
(bif Nat.ble x 1 then
(bif Nat.ble x 0 then
1
else
t * j)
else
(bif Nat.ble x 2 then
t * j * d * t * j * d * t * t * d
else
(bif Nat.ble x 3 then
t * d * t * t * j * d * t * d * j * t
else
d * j * t * d * t * t * t * d * j * t * t * d)))

def ys (x : ℕ) : Sz8 :=
(bif Nat.ble x 15 then
(bif Nat.ble x 7 then
(bif Nat.ble x 3 then
(bif Nat.ble x 1 then
(bif Nat.ble x 0 then
1
else
j * t * j * t * j)
else
(bif Nat.ble x 2 then
j * t * t
else
j * t * t * j))
else
(bif Nat.ble x 5 then
(bif Nat.ble x 4 then
t * j * t * t * j
else
t * d * d * d * t)
else
(bif Nat.ble x 6 then
t * j * d * j * t
else
t * j * d * d * j * t)))
else
(bif Nat.ble x 11 then
(bif Nat.ble x 9 then
(bif Nat.ble x 8 then
t * t * j * d * t * d
else
t * t * j * d * d * t * d * d)
else
(bif Nat.ble x 10 then
t * j * t * t * d * j * t * d * d * t
else
t * t * d * t * t * t * j))
else
(bif Nat.ble x 13 then
(bif Nat.ble x 12 then
t * t * d * d * t * t * t * j
else
t * t * d * t * d * t * d * d * j)
else
(bif Nat.ble x 14 then
d * t * j * d * t * t
else
d * d * t * j * d * d * t * t))))
else
(bif Nat.ble x 23 then
(bif Nat.ble x 19 then
(bif Nat.ble x 17 then
(bif Nat.ble x 16 then
d * d * d * d * t * d * d * d * j * t * t
else
j * t * d * d * t * d * j * t * j)
else
(bif Nat.ble x 18 then
d * d * j * t * t * t * d * j * t * j
else
j * t * d * t * j * d * d * d * t * j))
else
(bif Nat.ble x 21 then
(bif Nat.ble x 20 then
t * d * t * t * d * t * d * d
else
t * d * t * t * d * t * j * d * j * t)
else
(bif Nat.ble x 22 then
d * t * t * d * d * t * j * d * j
else
t * j * d * t)))
else
(bif Nat.ble x 27 then
(bif Nat.ble x 25 then
(bif Nat.ble x 24 then
t * j * d * d * t
else
t * d * d * d * j * t)
else
(bif Nat.ble x 26 then
t * j * d * j * t * j * d
else
d * t * d * t * d * t * t * j))
else
(bif Nat.ble x 29 then
(bif Nat.ble x 28 then
t * d * d * d * t * d * d * d * j
else
d * d * t * t * d * t)
else
(bif Nat.ble x 30 then
t * t * j * d * j * t * t * t
else
d * t * t * d * d * d * d * t)))))

def left (i : ℕ) : Sz8 :=
  (d) ^ (i / 10) * (j) ^ (i / 5 % 2) * xs (i % 5)

def right (i : ℕ) : Sz8 :=
  ys (i / 13) * (d * t * j * d * t * j * d * t * d) ^ (i % 13)

end Sz.Cert.P70

namespace Sz.Cert.P140

def xs (x : ℕ) : Sz8 :=
(bif Nat.ble x 1 then
(bif Nat.ble x 0 then
1
else
t * j * t * j * d * t * t * j * d * d)
else
(bif Nat.ble x 2 then
t * d * d * t * d * j * t * d * j * t * d
else
t * j * t * d * d * j * t * t * t * d * j))

def ys (x : ℕ) : Sz8 :=
(bif Nat.ble x 9 then
(bif Nat.ble x 4 then
(bif Nat.ble x 1 then
(bif Nat.ble x 0 then
j * t * t
else
t * t * j)
else
(bif Nat.ble x 2 then
j * t * j * d * t
else
(bif Nat.ble x 3 then
t * d * t * t * j
else
j * t * j)))
else
(bif Nat.ble x 6 then
(bif Nat.ble x 5 then
t * d * j * t * t
else
j)
else
(bif Nat.ble x 7 then
t * t
else
(bif Nat.ble x 8 then
t * t * d * d * d * t
else
d * j * t * d * t))))
else
(bif Nat.ble x 14 then
(bif Nat.ble x 11 then
(bif Nat.ble x 10 then
t * t * d * j * t * j
else
d * d * t * t * d * d * d * j * t)
else
(bif Nat.ble x 12 then
t * j * d * t * d * j * t * d * t
else
(bif Nat.ble x 13 then
d * d * d * t * t * d * j * t * d * t * t
else
d * d * j * t * t)))
else
(bif Nat.ble x 16 then
(bif Nat.ble x 15 then
d * t * j * t * d * t * j * d * t * d * t
else
t * j * d * d * t * t * j * d * d * t)
else
(bif Nat.ble x 17 then
d * j * t * d * d * j * t * j * d * t
else
(bif Nat.ble x 18 then
d * t * j * t * d * d * t * d * j * t
else
t * d * d * j * t * d * j * t * j * t)))))

def left (i : ℕ) : Sz8 :=
  (t * j * d) ^ (i / 16) * (d * t * d * t * j * d * d * t * t) ^ (i / 4 % 4) * xs (i % 4)

def right (i : ℕ) : Sz8 :=
  ys (i / 7) * (d) ^ (i % 7)

end Sz.Cert.P140

namespace Sz.Ovoid

/-- Multiply by t modulo t³+t+1. Elements are stored as 3-bit coefficients. -/
def xt (a : ℕ) : ℕ := if a < 4 then 2*a else (2*a) ^^^ 11

def mul (a b : ℕ) : ℕ :=
  (a * (b%2)) ^^^ (xt a * (b/2%2)) ^^^ (xt (xt a) * (b/4%2))

def sq (a : ℕ) := mul a a
def fourth (a : ℕ) := sq (sq a)
def sixth (a : ℕ) := mul (sq a) (fourth a)

abbrev V := ℕ × ℕ × ℕ × ℕ

def point (i : Fin 65) : V :=
  if i.val = 64 then (0,0,0,1) else
    let x := i.val/8
    let y := i.val%8
    (1,x,y,sixth x ^^^ mul x y ^^^ fourth y)

def scale (a : ℕ) : V → V
  | (u,x,y,z) => (mul a u,mul a x,mul a y,mul a z)

def shift : V → V
  | (u,x,y,z) => (u,x ^^^ u,y ^^^ x,z ^^^ x ^^^ y ^^^ u)

def diag : V → V
  | (u,x,y,z) => (u,mul 2 x,mul (mul 2 (fourth 2)) y,mul (sixth 2) z)

def rev : V → V
  | (u,x,y,z) => (z,y,x,u)

def lead : V → ℕ
  | (u,_,_,z) => if u = 0 then z else u

/-- Projective agreement checked without division, including the point at infinity. -/
def agrees (g : P) (f : V → V) : Prop :=
  ∀ i : Fin 65,
    let w := f (point i)
    0 < lead w ∧ lead w < 8 ∧ w = scale (lead w) (point (g i))

end Sz.Ovoid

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

end Sz.Coverage

namespace Sz.Result
open scoped Pointwise
open Sz

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem ovoid_generators :
    Ovoid.agrees T Ovoid.shift ∧ Ovoid.agrees D Ovoid.diag ∧ Ovoid.agrees J Ovoid.rev := by
  sorry

theorem order : Nat.card Sz8 = 29120 := by
  sorry

theorem words_70 : Exact 70 416 Cert.P70.left Cert.P70.right := by
  sorry

theorem words_140 : Exact 208 140 Cert.P140.left Cert.P140.right := by
  sorry

theorem pair_35 : Pair Sz8 35 832 := by
  sorry

theorem pair_40 : Pair Sz8 40 728 := by
  sorry

theorem pair_70 : Pair Sz8 70 416 := by
  sorry

theorem pair_80 : Pair Sz8 80 364 := by
  sorry

theorem pair_91 : Pair Sz8 91 320 := by
  sorry

theorem pair_104 : Pair Sz8 104 280 := by
  sorry

theorem pair_140 : Pair Sz8 140 208 := by
  sorry

theorem pair_160 : Pair Sz8 160 182 := by
  sorry

theorem subgroups :
    (∃ U : Subgroup Sz8, Nat.card U = 448) ∧
    (∃ U : Subgroup Sz8, Nat.card U = 14) ∧
    (∃ U : Subgroup Sz8, Nat.card U = 52) ∧
    (∃ U : Subgroup Sz8, Nat.card U = 20) := by
  sorry

theorem subgroup_lift {G : Type} [Group G] [Finite G] (M : Subgroup G) {a b c : ℕ}
    (hab : Nat.card G = a*b) (hac : Nat.card M = a*c) (h : Pair M a c) : Pair G a b := by
  sorry

theorem twenty_lifts (a b : ℕ) (hab : 29120 = a*b) (hle : a ≤ b)
    (he : a ∉ ([35,40,70,80,91,104,140,160] : List ℕ)) : Pair Sz8 a b := by
  sorry

theorem sz8_all :
    ∀ a b : ℕ, Nat.card Sz8 = a * b →
      ∃ A B : Set Sz8, A.ncard = a ∧ B.ncard = b ∧ A * B = Set.univ := by
  sorry

theorem inventory :
    let sizes : List ℕ :=
      [1,2,4,5,7,8,10,13,14,16,20,26,28,32,35,40,52,56,64,65,70,80,91,104,112,130,140,160]
    sizes.length = 28 ∧ sizes.Nodup ∧
      (∀ a b : ℕ, 29120 = a*b → a ≤ b → a ∈ sizes) ∧
      (∀ a ∈ sizes, Pair Sz8 a (29120 / a)) := by
  sorry

theorem audit_arithmetic : Coverage.Report := by
  sorry

theorem row_reduction (hsmall : ∀ (H : Type) [Group H] [Finite H] [IsSimpleGroup H],
    Nat.card H ≤ 10000 → F H) (G : Type) [Group G] [Finite G] (r : Coverage.Row)
    (hr : r ∈ Coverage.rows) (h : Coverage.Evidence G r) : F G := by
  sorry

theorem normal_extension {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hN : F N) (hQ : F (G ⧸ N)) : F G := by
  sorry

theorem conditional_order_bound
    (hsmall : ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G], Nat.card G ≤ 10000 → F G)
    (hclass : ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
      ¬ IsMulCommutative G → 10000 < Nat.card G → Nat.card G ≤ 58799 →
      (Nat.card G = 29120 ∧ Nonempty (G ≃* Sz8)) ∨
      Nat.card G ∈ ([12180,14880,20160,25308,25920,32736,34440,39732,51888] : List ℕ))
    (hother : ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
      Nat.card G ∈ ([12180,14880,20160,25308,25920,32736,34440,39732,51888] : List ℕ) →
      ∃ r ∈ Coverage.rows, Coverage.Evidence G r)
    (G : Type) [Group G] [Finite G] (hb : Nat.card G ≤ 58799) : F G := by
  sorry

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
      IsSimpleGroup Q ∧ (IsMulCommutative Q ∨ Nat.card Q ≤ 58799)) : F G := by
  sorry

end Sz.Result
