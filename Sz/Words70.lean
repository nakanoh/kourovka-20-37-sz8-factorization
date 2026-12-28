module

public import Sz.Check

@[expose] public section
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
