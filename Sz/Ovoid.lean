module

public import Sz.Base

@[expose] public section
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

instance (g : P) (f : V → V) : Decidable (agrees g f) := by unfold agrees; infer_instance

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem match_tables : agrees T shift ∧ agrees D diag ∧ agrees J rev := by decide +kernel

end Sz.Ovoid
