module

public import Sz.Check

@[expose] public section
namespace Sz.Cert.P104

def left (x : ℕ) : Sz8 :=
(bif Nat.ble x 51 then
(bif Nat.ble x 25 then
(bif Nat.ble x 12 then
(bif Nat.ble x 5 then
(bif Nat.ble x 2 then
(bif Nat.ble x 0 then
1
else
(bif Nat.ble x 1 then
d * j * t * t * d * t * d * j
else
j * t * j * d * t * j * d * j * t * j))
else
(bif Nat.ble x 3 then
t * t * d * d * j * t * d * t * t * j
else
(bif Nat.ble x 4 then
t * t * t * d * j * t * d * j * t * t * t * d
else
d * d * d * j * t * j * t * d * t * t * j)))
else
(bif Nat.ble x 8 then
(bif Nat.ble x 6 then
t * t * t * j * d * t * t * t * d * t * d
else
(bif Nat.ble x 7 then
t * t * d * d * d * j * t * d * d * d
else
t * j * d * t * t * t * d * j * t * j * t * j))
else
(bif Nat.ble x 10 then
(bif Nat.ble x 9 then
t * d * t * j * t * d * j * t * j * d * j
else
t * j * t * j * d * t * t * d * d * t)
else
(bif Nat.ble x 11 then
j * d * t * t * t * j * d * t * t * t
else
t * d * t * j * d * t * t * d * t * d))))
else
(bif Nat.ble x 18 then
(bif Nat.ble x 15 then
(bif Nat.ble x 13 then
t * d * d * t * j * t * d * d * t * j * t * t
else
(bif Nat.ble x 14 then
d * j * t * j * d * t * d * t * d * j
else
t * j * d * d * d * t * j * t * d * t))
else
(bif Nat.ble x 16 then
t * j * d * t * j * d
else
(bif Nat.ble x 17 then
t * j * t * d * t * j
else
d * d * t * d * d * j * t * d * t * j * t * t)))
else
(bif Nat.ble x 21 then
(bif Nat.ble x 19 then
d * d * d * t * d * j * t * d * t * j * d * j
else
(bif Nat.ble x 20 then
t * j * t * d * t * d * j * t * t * t * d
else
t * d * d * d * t * d * j * t * t * d * d * t))
else
(bif Nat.ble x 23 then
(bif Nat.ble x 22 then
t * j * d * t * j * d * t * j * d
else
t * j * d * t * j * t * d * t * j)
else
(bif Nat.ble x 24 then
t * t * d * d * t * j * t * j * d * d * j * t * d
else
d * d * t * j * t * d * t)))))
else
(bif Nat.ble x 38 then
(bif Nat.ble x 31 then
(bif Nat.ble x 28 then
(bif Nat.ble x 26 then
d * j * t * d * t * j * t * d * d * t * t * d
else
(bif Nat.ble x 27 then
t * t * t * d * j * t * j * t * j
else
t * j * t * d * j * t * t * t * d * j * t))
else
(bif Nat.ble x 29 then
d * j * t * d * d * t * j * t * d * j * t
else
(bif Nat.ble x 30 then
d * t * j * t * t * d * t * t * t * d * d * j
else
j * d * t * t * d * j * t * j * t * j)))
else
(bif Nat.ble x 34 then
(bif Nat.ble x 32 then
t * t * j * d * t * t * d * j * t * d * d
else
(bif Nat.ble x 33 then
t * t * d * t * j * t * d * t * d * d * j
else
j * d * t * d * d * d * j * t * d * d * d))
else
(bif Nat.ble x 36 then
(bif Nat.ble x 35 then
t * d * d * d * t * j * t * d * t * t * j
else
t * j * t * j * d * d * t * d * j * t * d * j * t)
else
(bif Nat.ble x 37 then
t * j * t * d * t * d * j * t * t * d
else
t * t * t * d * j * t * j * t * d * j * t * d))))
else
(bif Nat.ble x 44 then
(bif Nat.ble x 41 then
(bif Nat.ble x 39 then
j * d * d * t * j * d * t * t * d * t * d
else
(bif Nat.ble x 40 then
j * d * t * t * j * d * t * t * t * d * d
else
d * d * t * j * t * d * t * t * j * d * t * j * d))
else
(bif Nat.ble x 42 then
t * j * t * d * j * t * d * t * j * d * t
else
(bif Nat.ble x 43 then
j * t * d * d * t * d * j * t * j * d * d
else
j * t * t * j * d * t * j * t * t * d * j)))
else
(bif Nat.ble x 47 then
(bif Nat.ble x 45 then
d * t * t * d * t * j * t * d * t * d * t * d
else
(bif Nat.ble x 46 then
j * t * d * t * j * d * t * j * t * d * t * t
else
t * d * t * d * j * t * d * j * t * t * t * d * j))
else
(bif Nat.ble x 49 then
(bif Nat.ble x 48 then
j * t * t * t * d * t * j * d * d * t * t
else
t * t * d * t * j * t * t * d * d * t * d)
else
(bif Nat.ble x 50 then
d * t * j * t * t * d * d * t * d * d
else
t * d * j * t * j * d * t * j * d * t * j * t * d))))))
else
(bif Nat.ble x 77 then
(bif Nat.ble x 64 then
(bif Nat.ble x 57 then
(bif Nat.ble x 54 then
(bif Nat.ble x 52 then
d * j * t * d * d * d * j * t * j * t * j * d
else
(bif Nat.ble x 53 then
d * d * t * d * d * d * t * j * t * d * j
else
d * t * j * d * d * d * t * t * d * t * j * t * t))
else
(bif Nat.ble x 55 then
j * d * j * t * j * d * t * t * d * d * t
else
(bif Nat.ble x 56 then
j * t * t * t * d * d * t * j * d * t * t
else
t * t * j * d * t * j * d * t * j * t * d * j)))
else
(bif Nat.ble x 60 then
(bif Nat.ble x 58 then
d * d * t * j * t * d * t * t * j * d
else
(bif Nat.ble x 59 then
t * t * t * j * d * t * t * t * d * d
else
d * d * t * d * j * t * j * t * d * j))
else
(bif Nat.ble x 62 then
(bif Nat.ble x 61 then
t * t * d * d * t * j * t * j * d * j
else
t * j * d * d * t * j * t * j * d * t * d * t)
else
(bif Nat.ble x 63 then
d * d * t * t * t * j * d * t * d
else
d * d * j * t * j * t * d * d * j * t * j * t))))
else
(bif Nat.ble x 70 then
(bif Nat.ble x 67 then
(bif Nat.ble x 65 then
t * d * d * j * t * j * d * t * t * t * d * t
else
(bif Nat.ble x 66 then
d * t * j * t * j * d * t * d * t
else
j * t * d * t * t * d * j * t * j * d))
else
(bif Nat.ble x 68 then
d * d * t * j * d * t * j * t * d * t * j
else
(bif Nat.ble x 69 then
t * t * t * d * d * t * d * j * t * d * t * d
else
t * d * j * t * d * t * j * d * t * j * t * t * j)))
else
(bif Nat.ble x 73 then
(bif Nat.ble x 71 then
t * j * t * d * j * t * j * d * t * d * t * t
else
(bif Nat.ble x 72 then
d * d * t * t * d * t * d * j * t * j * t * d * d
else
t * t * j * d * t * t * d * d * t * j * t * d * d))
else
(bif Nat.ble x 75 then
(bif Nat.ble x 74 then
j * d * t * t * t
else
j * d * t * j * t * d * j * t * t * d * d * j)
else
(bif Nat.ble x 76 then
t * d * j * t * d * d * j * t * t * d
else
t * t * t * d * d * t * d * j * t * d * d)))))
else
(bif Nat.ble x 90 then
(bif Nat.ble x 83 then
(bif Nat.ble x 80 then
(bif Nat.ble x 78 then
d * d * t * t * t * j * d * t * t * t * d
else
(bif Nat.ble x 79 then
t * t * d * d * j * t * d * j * t * d
else
d * t * t * t * d * t * j * t * d * d))
else
(bif Nat.ble x 81 then
j * t * d * t * j * d * t * j * d * t * t
else
(bif Nat.ble x 82 then
t * d * j * t * d * d * t * j * t * t
else
t * j * t * j * d * d * t * d * t)))
else
(bif Nat.ble x 86 then
(bif Nat.ble x 84 then
d * t * d * t * d * j * t * d * t * d * j
else
(bif Nat.ble x 85 then
t * j * t * d * t * d * j * t * d
else
d * t * j * t * d * d * t * j * t * d * j))
else
(bif Nat.ble x 88 then
(bif Nat.ble x 87 then
t * d * j * t * j * d * t * j * d * t * j * d
else
d * t * t * j * d * t * t * d * d * t * t)
else
(bif Nat.ble x 89 then
d * d * t * t * t * j * d * t * t * d
else
j * d * j * t * d * j * t * t * t * d * j * t))))
else
(bif Nat.ble x 96 then
(bif Nat.ble x 93 then
(bif Nat.ble x 91 then
j * t * d * t * j * t * j * d * t * t * d * d
else
(bif Nat.ble x 92 then
j * d * j * t * j * d * d * t * d * t
else
d * t * d * t * j * d * d * t * t))
else
(bif Nat.ble x 94 then
j * d * j * t * d * j * t * d * t * j * d * t
else
(bif Nat.ble x 95 then
t * j * d * t * d * j * t * d * d * j * t * t * d
else
t * j * t * j * d * t * t * j * d * d * t)))
else
(bif Nat.ble x 99 then
(bif Nat.ble x 97 then
t * d * j * t * j * t * d * t * j * t * j * d * d
else
(bif Nat.ble x 98 then
d * t * j * t * d * t * d * t * j * t * t
else
d * j * t * d * t * j * d * t * d * j))
else
(bif Nat.ble x 101 then
(bif Nat.ble x 100 then
t * j * t * j * d * t * d * j * t * d * d * t
else
t * t * t * j * d * d * t * t * j * d * d * t)
else
(bif Nat.ble x 102 then
t * j * d
else
j * d * j * t * d * t * j)))))))

def right (x : ℕ) : Sz8 :=
(bif Nat.ble x 139 then
(bif Nat.ble x 69 then
(bif Nat.ble x 34 then
(bif Nat.ble x 16 then
(bif Nat.ble x 7 then
(bif Nat.ble x 3 then
(bif Nat.ble x 1 then
(bif Nat.ble x 0 then
j * d * d * t * t * d * d * t * j
else
j * d * d * t * t * d * d * j)
else
(bif Nat.ble x 2 then
d * j * t * t * d * d * t * j
else
j * t * j * t * j * d * d * d))
else
(bif Nat.ble x 5 then
(bif Nat.ble x 4 then
d * d * t * j * t * t * j * d * t * d * t * j
else
d * d * j * t * j * d * t * d * t * j)
else
(bif Nat.ble x 6 then
d * t * d * t * t * j * d * t * j * t * d
else
d * t * d * t * j * d * t * j * t * d * t)))
else
(bif Nat.ble x 11 then
(bif Nat.ble x 9 then
(bif Nat.ble x 8 then
d * d * t * t * d * d * j * t * j * d * d * d
else
d * d * t * j * t * t * j * d * t * d * j)
else
(bif Nat.ble x 10 then
d * d * j * t * j * d * t * d * j
else
d * d * t * t * d * d * j * t * t * t * d * j))
else
(bif Nat.ble x 13 then
(bif Nat.ble x 12 then
j * d * t * d * j * t * d * t * d * t * d * j
else
t * t * d * t * t * t * j * d * d * t * d * t * t)
else
(bif Nat.ble x 14 then
j * d * t * j * d * d * t * j * d * d
else
(bif Nat.ble x 15 then
j * d * t * j * d * d * t * d * d * j
else
t * t * d * t * t * d * j * t * j * t * j * d * d)))))
else
(bif Nat.ble x 25 then
(bif Nat.ble x 20 then
(bif Nat.ble x 18 then
(bif Nat.ble x 17 then
d * d * j * t * d * t * j * t * d * d * t
else
d * d * j * t * j * d * t * d * j * t * j * t)
else
(bif Nat.ble x 19 then
t * t * d * j * t * d * d * j * t * t * j * d
else
t * t * t * j * d * t * t * t * j * d * t * d))
else
(bif Nat.ble x 22 then
(bif Nat.ble x 21 then
d * d * j * t * j * d * t * d * j * t * t * t
else
t * d * t * t * j * d * t * t * j * d * d * j)
else
(bif Nat.ble x 23 then
d * d * j * t * j * d * t * d * t * t * t
else
(bif Nat.ble x 24 then
d * t * j * t * t * j * d * t * j * d * d * d
else
t * j * d * d * d * t * j * t * d * j * t * t))))
else
(bif Nat.ble x 29 then
(bif Nat.ble x 27 then
(bif Nat.ble x 26 then
t * j * t * d * j * t * d * d * d * j * t
else
d * t * t * j * d * d * t * d * t * j)
else
(bif Nat.ble x 28 then
d * t * t * j * d * d * t * d * j
else
t * t * j * d * d * t * j * t * d * d * t * j))
else
(bif Nat.ble x 31 then
(bif Nat.ble x 30 then
d * j * t * d * j * t * t * d * t * d * t * j
else
t * d * d * d * d)
else
(bif Nat.ble x 32 then
t * d * d * d * j * t * j * d * d * d
else
(bif Nat.ble x 33 then
t * j * t * j * t * d * t * t * d * j
else
t * j * t * j * d * d * t * t * d * j))))))
else
(bif Nat.ble x 51 then
(bif Nat.ble x 42 then
(bif Nat.ble x 38 then
(bif Nat.ble x 36 then
(bif Nat.ble x 35 then
t * t * t * j * d * t * d * j
else
t * t * t * j * d * t * j * d * t * d * t * j * t)
else
(bif Nat.ble x 37 then
d * j * t * d * j * t * j * t * j * d * d * j
else
t * d * j * t * d * t * d * j * t * t * t))
else
(bif Nat.ble x 40 then
(bif Nat.ble x 39 then
j * t * t * d * d * t * j * t * j * d * j
else
d * d * d * t * d * j * t * d * t * d)
else
(bif Nat.ble x 41 then
t * j * d * t * d * j * t * d * t * d * t * j
else
j * d * t * j * d * d * t * j * t * d * t)))
else
(bif Nat.ble x 46 then
(bif Nat.ble x 44 then
(bif Nat.ble x 43 then
t * t * t * j * d * t * d * d * j * t * j
else
d * j * t * j * d * t * j * t * j * d * j)
else
(bif Nat.ble x 45 then
t * d * d * t * j * d * d * t * d * j * t * d
else
d * d * j * t * j * d * t * d * j * t))
else
(bif Nat.ble x 48 then
(bif Nat.ble x 47 then
t * j * t * d * t * d * d * j * t * d
else
d * d * t * j * t * d * t * j * d * t * j * d)
else
(bif Nat.ble x 49 then
d * t * j * t * d * j * t * j * d * t * d * t * j
else
(bif Nat.ble x 50 then
j * d * d * t * t * j * d * t * t * t
else
j * t * d * t * j * d * d * t * d * d * t)))))
else
(bif Nat.ble x 60 then
(bif Nat.ble x 55 then
(bif Nat.ble x 53 then
(bif Nat.ble x 52 then
t * j * d * t * d * j * t * d * t * d * j * t
else
t * t * d * t * t * t * d * j * t * d * d * t * d)
else
(bif Nat.ble x 54 then
t * d * d * d * t * j * t * t * d * t * j * t * d
else
t * d * t * t * t * j * d * d * t * d * j * t * d))
else
(bif Nat.ble x 57 then
(bif Nat.ble x 56 then
t * t * j * d * d * t * j * d * t * t * d
else
j * t * t * d * d * t * j * t * j * d * t * t)
else
(bif Nat.ble x 58 then
t * t * d * t * t * t * j * d * d * t * d * t
else
(bif Nat.ble x 59 then
d * d * j * t * j * d * t * d * t * t
else
d * d * t * j * t * d * t))))
else
(bif Nat.ble x 64 then
(bif Nat.ble x 62 then
(bif Nat.ble x 61 then
d * t * j * t * d * t * t * j * d * j
else
t * t * t * j * d * t * d * d * j * t * d * j)
else
(bif Nat.ble x 63 then
t * d * t * d * j * t * j * t * j * d * d * j * t
else
d * d * t * j * t * d * t * j * d * j))
else
(bif Nat.ble x 66 then
(bif Nat.ble x 65 then
j * t * d * t * j * d * t * j * t * d * d
else
t * j * t * d * t * d * d * j * t)
else
(bif Nat.ble x 67 then
t * t * t * d * j * t * d * d * j * t * j * d * d
else
(bif Nat.ble x 68 then
t * t * t * d * j * t * d * j * t * d * d * t * j
else
j * d * t * t * t * j * d * t * d * d)))))))
else
(bif Nat.ble x 104 then
(bif Nat.ble x 86 then
(bif Nat.ble x 77 then
(bif Nat.ble x 73 then
(bif Nat.ble x 71 then
(bif Nat.ble x 70 then
t * j * d * t * t * j * d * t * j * d * j * t
else
t * j * d * d * t * j * d * t * t * t * d * j)
else
(bif Nat.ble x 72 then
t * t * d * t * t * d * d * j * t * d * t
else
t * d * t * t * d * j * t * d * t * t * d * j))
else
(bif Nat.ble x 75 then
(bif Nat.ble x 74 then
d * t * d * d * d * t * d * j * t * d * d * t
else
d * t * d * d * d * j * t * d * j)
else
(bif Nat.ble x 76 then
d * j * t * t * j * d * t * t * j * d
else
d * t * j * d * t * t * t * d * d * t * j)))
else
(bif Nat.ble x 81 then
(bif Nat.ble x 79 then
(bif Nat.ble x 78 then
t * t * d * j * t * t * j * d * d * j
else
d * t * j * d * t * j * t * d * d * t * j * d)
else
(bif Nat.ble x 80 then
d * t * j * d * t * d * j * t * t * t * d * j
else
t * d * d * d * j * t * j * t * d * d * d))
else
(bif Nat.ble x 83 then
(bif Nat.ble x 82 then
t * t * d * t * d * d * d * j * t * t * j * d
else
d * t * j * d * t * j * t * d * d * t * d * t * j)
else
(bif Nat.ble x 84 then
j * d * t * j * d * j * t * j * t * d * t * j
else
(bif Nat.ble x 85 then
d * t * t * d * t * j * t * d * j * t * j * d * j
else
t * d * d * t * d * j * t * d * j * t * d * d)))))
else
(bif Nat.ble x 95 then
(bif Nat.ble x 90 then
(bif Nat.ble x 88 then
(bif Nat.ble x 87 then
j * t * d * t * j * d * d * t * d * d
else
d * t * j * d * t * d * d * j * t * d * j)
else
(bif Nat.ble x 89 then
d * t * t * j * d * d * t * d * t * t
else
d * t * t * d * j * t * j * t * d * d * t * d))
else
(bif Nat.ble x 92 then
(bif Nat.ble x 91 then
t * t * d * t * d * j * t * j * d * t * j * d
else
j * d * t * j * d * d * t * j * d * d * t)
else
(bif Nat.ble x 93 then
t * j * t * d * j * t * t * d * t * d * d
else
(bif Nat.ble x 94 then
d * t * t * j * d * d * t * d * j * t
else
d * j * t * d * j * t * d * d * j * t * d))))
else
(bif Nat.ble x 99 then
(bif Nat.ble x 97 then
(bif Nat.ble x 96 then
t * t * t * j * d * t * j * d * t * j * d * j
else
d * d * j * t * d * t * j * t * d * d * t * t)
else
(bif Nat.ble x 98 then
t * t * j * d * t * d * j * t * d * d * d
else
t * t * t * j * d * t * j * d * t * d))
else
(bif Nat.ble x 101 then
(bif Nat.ble x 100 then
t * d * t * j * d * j * t * j * t * d * d * j
else
d * j * t * t * d * d * t * t * t)
else
(bif Nat.ble x 102 then
t * t * j * d * t * j * t * d * t * t * d
else
(bif Nat.ble x 103 then
t * t * d * t * t * t * j * d * d * t * d * j
else
d * d * t * j * t * d * t * t * d))))))
else
(bif Nat.ble x 121 then
(bif Nat.ble x 112 then
(bif Nat.ble x 108 then
(bif Nat.ble x 106 then
(bif Nat.ble x 105 then
t * t * t * d * d * t * j * t * t * d * t * d
else
d * d * t * j * t * d * t * j * t * t)
else
(bif Nat.ble x 107 then
t * t * t * d * t * j * d * d * t * d * d * d * t
else
d * t * j * t * d * j * t * j * d))
else
(bif Nat.ble x 110 then
(bif Nat.ble x 109 then
d * t * t * t * j * d * d * d * t * d * d * j
else
d * d * d * j * t * t * d * j * t * d * d * j)
else
(bif Nat.ble x 111 then
t * t * d * d * d * d * t * j * t * d * j * t
else
t * j * d * t * d * t * j * t * d * t * d)))
else
(bif Nat.ble x 116 then
(bif Nat.ble x 114 then
(bif Nat.ble x 113 then
d * d * t * j * t * d * t * t * d * j * t * t
else
d * d * t * j * t * d * t * t * d * t * d * d)
else
(bif Nat.ble x 115 then
t * j * d * j * t * t * d * j * t * d * d * t
else
d * t * d * t * j * t * d * d * j * t * d * d))
else
(bif Nat.ble x 118 then
(bif Nat.ble x 117 then
t * t * t * d * j * t * t * j * d * t * j * d * d * d
else
t * j * d * t * d * t * j * t * d * t * d * t)
else
(bif Nat.ble x 119 then
d * d * d * j * t * t * d * j * t * d * d * t
else
(bif Nat.ble x 120 then
t * j * d * d * d * t * j * t * d * j * t * d * t
else
t * j * t * j * d * d * t * j * t * t * d * j)))))
else
(bif Nat.ble x 130 then
(bif Nat.ble x 125 then
(bif Nat.ble x 123 then
(bif Nat.ble x 122 then
t * d * t * t * t * j * d * t * t * j * d
else
t * d * j * t * j * t * j * d * t * t * j * d)
else
(bif Nat.ble x 124 then
t * d * t * j * t * d * d * j * t * t * j * d
else
t * d * t * j * t * j * d * t * d * j))
else
(bif Nat.ble x 127 then
(bif Nat.ble x 126 then
j * d * t * j * d * t * j * d * d * d * t * d * j
else
t * t * t * j * d * t * d * t * t)
else
(bif Nat.ble x 128 then
j * t * t * d * t * j * t * t * j * d * d
else
(bif Nat.ble x 129 then
j * d * t * t * d * j * t * t * d * d * t
else
t * d * t * j * d * d * t * j * t * j * d))))
else
(bif Nat.ble x 134 then
(bif Nat.ble x 132 then
(bif Nat.ble x 131 then
j * d * t * t * d * j * t * j * t * j * d * t * t
else
d * t * j * t * d * j * t * d * j * t * d * d)
else
(bif Nat.ble x 133 then
j * d * t * j * d * d * j * t * j * t * j * d
else
d * t * j * d * t * j * t * d * d))
else
(bif Nat.ble x 136 then
(bif Nat.ble x 135 then
d * d * j * t * t * j * d * t * j * d
else
t * d * j * t * d * t * d * t * j * t * t)
else
(bif Nat.ble x 137 then
d * d * t * d * d * j * t * t * t * d * j
else
(bif Nat.ble x 138 then
d * d * t * j * d * d * t * t * d * d * d * j
else
j * t * t * d * j * t * j * t * j * d * d))))))))
else
(bif Nat.ble x 209 then
(bif Nat.ble x 174 then
(bif Nat.ble x 156 then
(bif Nat.ble x 147 then
(bif Nat.ble x 143 then
(bif Nat.ble x 141 then
(bif Nat.ble x 140 then
t * d * j * t * d * t * d * j * t * d
else
d * t * j * d * t * d * d * j * t * d)
else
(bif Nat.ble x 142 then
t * d * d * t * j * t * d * j * t * d * t
else
d * d * j * t * t * d * j * t * t * d * d * j))
else
(bif Nat.ble x 145 then
(bif Nat.ble x 144 then
t * t * t * j * d * t * j * t * j * d * t * j
else
d * d * j * t * t * j * d * j)
else
(bif Nat.ble x 146 then
j * d * t * j * t * t * d * t * d * t
else
d * d * j * t * t * j * d * t * j)))
else
(bif Nat.ble x 151 then
(bif Nat.ble x 149 then
(bif Nat.ble x 148 then
t * t * t * d * d * t * j * t * d * d * t * d * t
else
j * d * t * j * d * d * t * d * d * t * t)
else
(bif Nat.ble x 150 then
d * d * t * t * d * d * j * t * d * t * d * t * t
else
t * t * d * d * d * t * d * d * j * t * t * d))
else
(bif Nat.ble x 153 then
(bif Nat.ble x 152 then
t * t * d * j * t * d * t * j * d * t * d * d * t * t
else
d * d * t * j * t * d * j * t * j)
else
(bif Nat.ble x 154 then
d * t * t * d * d * t * j * t * d * j * t
else
(bif Nat.ble x 155 then
t * d * t * t * j * d * t * t * j * d * d * t * t
else
d * t * t * d * t * j * t * d * j * t * j * d)))))
else
(bif Nat.ble x 165 then
(bif Nat.ble x 160 then
(bif Nat.ble x 158 then
(bif Nat.ble x 157 then
t * t * t * j * d * j * t * j * t * d * d * t * j
else
d * d * j * t * j * t * d * d * t * j * t * d)
else
(bif Nat.ble x 159 then
j * d * t * t * j * d * d * t * t * j * d * t
else
t * j * d * j * t * j * t * d * t * j * d))
else
(bif Nat.ble x 162 then
(bif Nat.ble x 161 then
t * d * t * j * d * j * t * j * t * d * d * j * t
else
j * d * t * t * d * j * t * t * j * d * d * j)
else
(bif Nat.ble x 163 then
t * j * d * j * t * j * t * d * d * d * j
else
(bif Nat.ble x 164 then
t * j * d * j * t * j * d * t * t * j * d
else
t * t * j * d * d * t * j * t * j * d * d * t * t * t))))
else
(bif Nat.ble x 169 then
(bif Nat.ble x 167 then
(bif Nat.ble x 166 then
t * d * d * t * j * d * t * j * t * d * d * t
else
d * j * t * t * t * d * t * j * t * j * d)
else
(bif Nat.ble x 168 then
j * d * t * t * t * j * d * t * d * d * j * t
else
j * t * d * d * t * d * t * j * t * d * j * t * d))
else
(bif Nat.ble x 171 then
(bif Nat.ble x 170 then
d * t * t * d * j * t * t * j * d * t * j
else
d * d * t * j * d * t * j * d * t * j)
else
(bif Nat.ble x 172 then
j * d * j * t * d * d * j * t * d * t * j * d
else
(bif Nat.ble x 173 then
j * d * t * t * d * j * t * t * j * d * d
else
d * t * d * t * d * t * j * t * d * d))))))
else
(bif Nat.ble x 191 then
(bif Nat.ble x 182 then
(bif Nat.ble x 178 then
(bif Nat.ble x 176 then
(bif Nat.ble x 175 then
j * d * t * t * t * j * d * t * d * d * j * t * t
else
j * d * j * t * j * t * j * d * d * d)
else
(bif Nat.ble x 177 then
t * t * j * d * j * t * j * d * t * d * j
else
t * j * t * j * t * d * t * t * d * j * t * j * t))
else
(bif Nat.ble x 180 then
(bif Nat.ble x 179 then
t * d * j * t * d * j * t * t * d * j * t * d
else
d * t * t * d * d * t * j * t * d * d * d * t)
else
(bif Nat.ble x 181 then
t * j * t * d * j * t * j * t * d * d * j
else
t * j * d * t * t * j * d * t * t * d * d)))
else
(bif Nat.ble x 186 then
(bif Nat.ble x 184 then
(bif Nat.ble x 183 then
j * t * d * t * j * t * j * d * t * t * d * j
else
d * d * j * t * d * t * j * t * d * d * j)
else
(bif Nat.ble x 185 then
t * j * d * t * t * j * d * t * j * d * t * j
else
t * j * d * t * t * j * d * t * j * d * d * j))
else
(bif Nat.ble x 188 then
(bif Nat.ble x 187 then
j * d * j * t * j * t * d * d * d * d
else
t * j * d * t * t * j * d * t * j * d * j)
else
(bif Nat.ble x 189 then
t * t * j * d * t * t * t * d * d * j * t * d * j
else
(bif Nat.ble x 190 then
d * t * t * d * j * t * j * t * d * d * t * d * t
else
d * t * t * j * d * t * t * d * d * t * d * d)))))
else
(bif Nat.ble x 200 then
(bif Nat.ble x 195 then
(bif Nat.ble x 193 then
(bif Nat.ble x 192 then
d * t * d * j * t * t * d * t * d * d * d
else
d * t * j * t * t * d * t * j * t * d * j * t * d)
else
(bif Nat.ble x 194 then
t * d * t * d * j * t * t * d * j * t * d * d
else
t * d * t * d * t * d * j * t * d * t * d * j * t))
else
(bif Nat.ble x 197 then
(bif Nat.ble x 196 then
t * d * d * t * j * t * d * d * j * t * j * d
else
d * d * j * t * j * d * t * d * j * t * t * j)
else
(bif Nat.ble x 198 then
t * t * t * j * d * j * t * j * t * d * d * t
else
(bif Nat.ble x 199 then
t * t * t * j * d * t * j * t * j * d * j * t
else
d * d * t * j * d * t * j * d * t * t * t))))
else
(bif Nat.ble x 204 then
(bif Nat.ble x 202 then
(bif Nat.ble x 201 then
t * d * d * t * t * t * j * d * t * t * j * d * d
else
d * d * j * t * j * d * t * d * j * t * j)
else
(bif Nat.ble x 203 then
t * t * j * d * d * j * t * j * t * j * d * j * t
else
d * t * j * d * t * d * t * j * t * d * t))
else
(bif Nat.ble x 206 then
(bif Nat.ble x 205 then
t * t * t * j * d * t * d * j * t * j * t
else
d * d * t * j * t * d * j * t * t * t)
else
(bif Nat.ble x 207 then
t * t * d * d * d * d * t * j * t * d * t * j
else
(bif Nat.ble x 208 then
t * j * d * d * j * t * j * t * j * d * d * j
else
t * d * j * t * d * t * d * j * t * j)))))))
else
(bif Nat.ble x 244 then
(bif Nat.ble x 226 then
(bif Nat.ble x 217 then
(bif Nat.ble x 213 then
(bif Nat.ble x 211 then
(bif Nat.ble x 210 then
t * j * d * t * t * j * d * d * t * t * d
else
d * j * t * d * d * j * t * d * j * t * t * j * d * t)
else
(bif Nat.ble x 212 then
t * d * t * t * d * d * j * t * d * d * d * j * t
else
j * t * j * d * t * j * t * j * d * d * d))
else
(bif Nat.ble x 215 then
(bif Nat.ble x 214 then
d * t * t * t * j * d * d * d * t * d * d * t * t
else
d * t * j * t * d * j * t * j * d * t * j * t)
else
(bif Nat.ble x 216 then
d * j * t * d * d * j * t * d * t * d * t * d
else
j * t * j * d * d * t * d * j * t * j * t * d)))
else
(bif Nat.ble x 221 then
(bif Nat.ble x 219 then
(bif Nat.ble x 218 then
t * t * t * d * t * d * t * d * j * t * d * t
else
t * d * t * j * t * j * d * t * d * t * t)
else
(bif Nat.ble x 220 then
j * d * t * j * d * d * t * j * t * d
else
d * t * d * t * d * j * t * j * d * d * j))
else
(bif Nat.ble x 223 then
(bif Nat.ble x 222 then
d * t * j * t * d * t * j * t * t * j * d * d * t
else
d * d * d * j * t * d * t * t * j * d * t)
else
(bif Nat.ble x 224 then
d * t * j * d * t * t * t * d * d * j * t
else
(bif Nat.ble x 225 then
d * d * j * t * t * j * d * t * t * t
else
t * t * d * t * j * t * d * d * t * d * j * t * j)))))
else
(bif Nat.ble x 235 then
(bif Nat.ble x 230 then
(bif Nat.ble x 228 then
(bif Nat.ble x 227 then
t * t * d * t * j * t * d * d * t * d
else
t * d * t * d * t * t * t * j * d * t * d * j)
else
(bif Nat.ble x 229 then
j * d * d * t * t * d * j * t * t * j * d
else
t * d * t * d * j * t * j * t * j * d * d * j))
else
(bif Nat.ble x 232 then
(bif Nat.ble x 231 then
t * j * d * t * d * j * t * d * t * d
else
d * t * t * t * j * d * d * d * t * d * d * t)
else
(bif Nat.ble x 233 then
j * t * j * d * t * d * d * d * j * t * t * d
else
(bif Nat.ble x 234 then
j * d * d * j * t * j * d * t * j * d
else
d * j * t * d * j * t * j * t * j * d * d * j * t))))
else
(bif Nat.ble x 239 then
(bif Nat.ble x 237 then
(bif Nat.ble x 236 then
d * t * t * d * d * t * j * t * d * t * t * t
else
d * j * t * t * d * d * j * t)
else
(bif Nat.ble x 238 then
d * d * d * t * d * j * t * d * t * d * j * t
else
d * t * t * j * d * d * t * d * t * t * t))
else
(bif Nat.ble x 241 then
(bif Nat.ble x 240 then
d * t * j * d * d * t * d * d * j * t * j * d * t
else
d * t * t * d * j * t * t * j * d * j * t)
else
(bif Nat.ble x 242 then
d * t * j * t * d * j * t * j * d * t
else
(bif Nat.ble x 243 then
t * d * t * t * d * t * j * t * d * t * j * t * d
else
d * j * t * j * d * t * t * t * d * t))))))
else
(bif Nat.ble x 261 then
(bif Nat.ble x 252 then
(bif Nat.ble x 248 then
(bif Nat.ble x 246 then
(bif Nat.ble x 245 then
d * d * j * t * t * j * d * t * j * t * j
else
d * d * j * t * j * d * t * d * t)
else
(bif Nat.ble x 247 then
t * d * t * t * j * d * t * t * d * d * t * t
else
d * d * j * t * j * d * t * d * t * j * t * j))
else
(bif Nat.ble x 250 then
(bif Nat.ble x 249 then
j * d * j * t * j * t * d * d * d * d * t
else
d * d * j * t * t * d * j * t * t * d * d)
else
(bif Nat.ble x 251 then
t * d * j * t * d * d * t * j * d * t * t * d
else
t * j * d * d * t * j * d * t * t * t * d)))
else
(bif Nat.ble x 256 then
(bif Nat.ble x 254 then
(bif Nat.ble x 253 then
t * j * d * t * t * j * d * t * j * d * t
else
d * j * t * j * d * t * j * t * j * d)
else
(bif Nat.ble x 255 then
t * t * t * j * d * t * d * j * t * d * t
else
t * d * j * t * t * d * t * j * t * d * j))
else
(bif Nat.ble x 258 then
(bif Nat.ble x 257 then
t * d * d * d * d * t * j * t
else
t * d * t * d * t * d * j * t * d * t * d * j)
else
(bif Nat.ble x 259 then
d * t * j * d * t * t * j * d * d * t * d
else
(bif Nat.ble x 260 then
t * j * d * d * d * t * j * t * d
else
t * t * d * j * t * j * d * d * t * t * d * d)))))
else
(bif Nat.ble x 270 then
(bif Nat.ble x 265 then
(bif Nat.ble x 263 then
(bif Nat.ble x 262 then
j * d * t * j * d * j * t * j * t * d
else
t * d * j * t * d * t * d * t)
else
(bif Nat.ble x 264 then
t * d * t * d * j * t * t * d * j * t * d * d * t
else
t * t * t * j * d * t * d * d * j * t * t * t))
else
(bif Nat.ble x 267 then
(bif Nat.ble x 266 then
t * t * d * t * j * t * d * t * d * d * d * t
else
t * j * t * d * t * t * d * d * j * t * d * j * t)
else
(bif Nat.ble x 268 then
d * d * t * j * d * t * j * d * j * t
else
(bif Nat.ble x 269 then
t * d * t * t * j * d * t * j * d * t * d
else
d * j * t * d * d * j * t * j * t * j * d))))
else
(bif Nat.ble x 274 then
(bif Nat.ble x 272 then
(bif Nat.ble x 271 then
t * j * d * d * d * t * t
else
d * d * j * t * t * j * d * t * t)
else
(bif Nat.ble x 273 then
t * d * j * t * d * j * t * d * t * j * d * t
else
j * d * d * t * t * j * d * d * t * d * t))
else
(bif Nat.ble x 276 then
(bif Nat.ble x 275 then
t * d * d * j * t * d * j * t * j * t * j * d
else
t * d * t * t * t * d * j * t * j * t * d * d)
else
(bif Nat.ble x 277 then
j * d * d * t * t * d * d * t * j * t * d
else
(bif Nat.ble x 278 then
d * d * j * t * t * j * d * j * t
else
t * d * d * d * d * t * t * j)))))))))

end Sz.Cert.P104
