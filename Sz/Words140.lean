module

public import Sz.Check

@[expose] public section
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
