module

public import Sz.Check

@[expose] public section
namespace Sz.Cert.P80

def left (x : ℕ) : Sz8 :=
(bif Nat.ble x 39 then
(bif Nat.ble x 19 then
(bif Nat.ble x 9 then
(bif Nat.ble x 4 then
(bif Nat.ble x 1 then
(bif Nat.ble x 0 then
1
else
j * t * j)
else
(bif Nat.ble x 2 then
j * t * t * j
else
(bif Nat.ble x 3 then
t * j * t * j * t
else
t * t)))
else
(bif Nat.ble x 6 then
(bif Nat.ble x 5 then
j * t * j * t * j
else
j * t)
else
(bif Nat.ble x 7 then
t * j * t * t
else
(bif Nat.ble x 8 then
t * t * d * j * t * j * t * d * j
else
j * d * t * t * t * j * d * t * d * t))))
else
(bif Nat.ble x 14 then
(bif Nat.ble x 11 then
(bif Nat.ble x 10 then
j * d * d * t * j * d * t * d * d * j
else
d * j * t * j * t * d * j)
else
(bif Nat.ble x 12 then
d * t * t * j * d * t * t * d * d * t * j
else
(bif Nat.ble x 13 then
d * t * t * d * t * j * t * j * t
else
t * j * t * t * j)))
else
(bif Nat.ble x 16 then
(bif Nat.ble x 15 then
t * j * t * j
else
t)
else
(bif Nat.ble x 17 then
j * t * t
else
(bif Nat.ble x 18 then
t * j * t
else
j * t * t * t)))))
else
(bif Nat.ble x 29 then
(bif Nat.ble x 24 then
(bif Nat.ble x 21 then
(bif Nat.ble x 20 then
t * t * t
else
j * t * j * t)
else
(bif Nat.ble x 22 then
t * j * d * t * t * t * j * d * t * d * t
else
(bif Nat.ble x 23 then
t * t * t * d * j * t * j * t * d * j
else
t * j * d * d * t * j * d * t * d * d * j)))
else
(bif Nat.ble x 26 then
(bif Nat.ble x 25 then
t * d * t * t * j * d * t * t * d * d * t * j
else
t * d * j * t * j * t * d * j)
else
(bif Nat.ble x 27 then
t * d * t * t * d * t * j * t * j * t
else
(bif Nat.ble x 28 then
d * j * t * d * t * t * d * d * j * t * t
else
d * t * j * d * d * d * t * j * t * d * j))))
else
(bif Nat.ble x 34 then
(bif Nat.ble x 31 then
(bif Nat.ble x 30 then
j * t * t * t * d * j * t * j * t * d * j
else
j * t * d * d * t * j * d * t * d * d * j)
else
(bif Nat.ble x 32 then
t * d * d * t * j * d * t * j * d * t * d
else
(bif Nat.ble x 33 then
j * d * t * j * t * t * d * d * j * t
else
t * d * j * t * d * t * t * d * d * j * t * t)))
else
(bif Nat.ble x 36 then
(bif Nat.ble x 35 then
d * d * t * j * d * t * j * d * t * d
else
d * j * t * d * t * t * j * d * t * d * j)
else
(bif Nat.ble x 37 then
t * j * t * d * d * t * j * d * t * d * d * j
else
(bif Nat.ble x 38 then
j * t * d * t * t * d * j * t * t * d * d
else
t * j * d * t * j * t * t * d * d * j * t))))))
else
(bif Nat.ble x 59 then
(bif Nat.ble x 49 then
(bif Nat.ble x 44 then
(bif Nat.ble x 41 then
(bif Nat.ble x 40 then
d * d * t * j * d * t * d * d * j
else
j * t * t * d * j * t * j * t * d * j)
else
(bif Nat.ble x 42 then
d * t * t * t * j * d * t * d * t
else
(bif Nat.ble x 43 then
t * t * d * d * t * j * d * t * d * d * j
else
t * d * t * j * t * t * d * d * j * t)))
else
(bif Nat.ble x 46 then
(bif Nat.ble x 45 then
d * t * t * t * j * d * t * j * d * t
else
t * t * d * d * t * d * d * j * t * d * d * d)
else
(bif Nat.ble x 47 then
t * t * t * j * d * j * t * j * t * d * j
else
(bif Nat.ble x 48 then
t * t * j * d * t * t * d * j * t * t * d * d
else
d * d * t * d * d * j * t * d * d * d))))
else
(bif Nat.ble x 54 then
(bif Nat.ble x 51 then
(bif Nat.ble x 50 then
t * j * d * j * t * j * t * d * j
else
j * d * t * t * d * j * t * t * d * d)
else
(bif Nat.ble x 52 then
d * j * t * d * d * d * j * t * t
else
(bif Nat.ble x 53 then
t * t * d * t * t * d * j * t * t * d * d
else
j * t * d * j * t * j * t * d * j)))
else
(bif Nat.ble x 56 then
(bif Nat.ble x 55 then
t * t * d * j * t * d * d * d * j * t * t
else
j * t * j * d * j * t * j * t * d * j)
else
(bif Nat.ble x 57 then
d * t * t * d * j * t * t * d * d
else
(bif Nat.ble x 58 then
j * d * t * t * d * t * j * t * j * t
else
d * j * t * j * d * d * t * d * j * t * d)))))
else
(bif Nat.ble x 69 then
(bif Nat.ble x 64 then
(bif Nat.ble x 61 then
(bif Nat.ble x 60 then
j * d * j * t * j * t * d * j
else
t * d * d * t * d * d * j * t * d * d * d)
else
(bif Nat.ble x 62 then
t * j * d * t * t * d * j * t * t * d * d
else
(bif Nat.ble x 63 then
t * t * j * d * j * t * j * t * d * j
else
t * d * j * t * d * d * d * j * t * t)))
else
(bif Nat.ble x 66 then
(bif Nat.ble x 65 then
t * j * t * d * j * t * j * t * d * j
else
j * d * t * t * t * j * d * t * j * d * t)
else
(bif Nat.ble x 67 then
t * t * t * d * j * t * d * d * d * j * t * t
else
(bif Nat.ble x 68 then
t * d * t * t * d * j * t * t * d * d
else
t * j * t * j * d * j * t * j * t * d * j))))
else
(bif Nat.ble x 74 then
(bif Nat.ble x 71 then
(bif Nat.ble x 70 then
d * t * j * t * t * d * d * j * t
else
t * d * d * t * j * d * t * d * d * j)
else
(bif Nat.ble x 72 then
t * d * t * t * t * j * d * t * d * t
else
(bif Nat.ble x 73 then
t * t * d * t * j * t * t * d * d * j * t
else
t * t * t * d * d * t * j * d * t * d * d * j)))
else
(bif Nat.ble x 76 then
(bif Nat.ble x 75 then
t * d * t * t * t * j * d * t * j * d * t
else
t * t * t * j)
else
(bif Nat.ble x 77 then
t * j
else
(bif Nat.ble x 78 then
j
else
t * t * j)))))))

def right (x : ℕ) : Sz8 :=
(bif Nat.ble x 181 then
(bif Nat.ble x 90 then
(bif Nat.ble x 44 then
(bif Nat.ble x 21 then
(bif Nat.ble x 10 then
(bif Nat.ble x 4 then
(bif Nat.ble x 1 then
(bif Nat.ble x 0 then
d * d * d
else
d)
else
(bif Nat.ble x 2 then
d * d * d * j * t * d * j
else
(bif Nat.ble x 3 then
d * d * j * t * d * d * t * t * j * d
else
j * t * d * t * d * t * d * j)))
else
(bif Nat.ble x 7 then
(bif Nat.ble x 5 then
j * t * d * t * t * d * t * d * d * j
else
(bif Nat.ble x 6 then
d * d * d * j * t * d * d * j
else
j * d * t * t * t * j * d))
else
(bif Nat.ble x 8 then
j * t * d * d * d * t * d * d * j
else
(bif Nat.ble x 9 then
t * t * j * d * d * t * t * j * d
else
j * t * j * d * d * d * t * t * j))))
else
(bif Nat.ble x 15 then
(bif Nat.ble x 12 then
(bif Nat.ble x 11 then
t * t * d * j * t * d * d * t * j * d
else
d * d * d * j * t * d * j * t * j * d)
else
(bif Nat.ble x 13 then
d * d * d * j * t * j * d * t * d * t * t * j
else
(bif Nat.ble x 14 then
d * d * d * j * t * d * d * j * t * j * d * d
else
t * j * d * d * d * t * t * d * j * t * t)))
else
(bif Nat.ble x 18 then
(bif Nat.ble x 16 then
d * d * d * j * t * d * d * j * t * j * d
else
(bif Nat.ble x 17 then
d * t * j * d * d * t * d * j * t * j * t * j
else
d * d * t * j * t * t * d * t * t * t))
else
(bif Nat.ble x 19 then
d * d * d * t * j * t * t * j * d * t * d * j
else
(bif Nat.ble x 20 then
t * t * d * d * t * t * j * d * t * t * d * j
else
d * d * t * t * d)))))
else
(bif Nat.ble x 32 then
(bif Nat.ble x 26 then
(bif Nat.ble x 23 then
(bif Nat.ble x 22 then
t * j * d * t * j * t * t * j * d * t * d
else
d * d * d * d * t * t * d * j * t * d)
else
(bif Nat.ble x 24 then
d * d * j * t * d * d * d * j * t * t * j * d
else
(bif Nat.ble x 25 then
d * d * j * t * j * d * t * j * d * d
else
t * d * d * t * d * d * j * t * d * j * t * d)))
else
(bif Nat.ble x 29 then
(bif Nat.ble x 27 then
d * t * j * d * d * t * j * t * d * t * t
else
(bif Nat.ble x 28 then
t * j * d * d * t * d * j * t
else
d * t * d * t * j * d * t * t * d * t * d))
else
(bif Nat.ble x 30 then
t * d * d * t * j * t * d * j * t * t * d * d
else
(bif Nat.ble x 31 then
d * t * d * d * t * j * t * d * d * j * t
else
d * t * d * t * d * j * t * d * t * j * d * t))))
else
(bif Nat.ble x 38 then
(bif Nat.ble x 35 then
(bif Nat.ble x 33 then
j * d * t * d * j * t * d * d * t * j
else
(bif Nat.ble x 34 then
j * d * t * j * d * t * d * t * j
else
d * d * t * j * d * d * t * d * j * t * d * d * d))
else
(bif Nat.ble x 36 then
j * t * d * j * t * d * j * t * d * d * t * t
else
(bif Nat.ble x 37 then
t * t * j * d * t * d * j * t * d * j
else
t * t * d * t * d * t * t * j * d * t * t)))
else
(bif Nat.ble x 41 then
(bif Nat.ble x 39 then
d * t * d * d * j * t * d * j * t * d * d * t
else
(bif Nat.ble x 40 then
j * d * d * j * t * t * d
else
t * j * d * t * j * t * d * d * d * j * t * j * t))
else
(bif Nat.ble x 42 then
t * t * d * j * t * d * t * j * d * t * d * d * t
else
(bif Nat.ble x 43 then
t * j * t * j * t * d * t * t * t
else
j * d * d * t * d * d * j * t * t * j))))))
else
(bif Nat.ble x 67 then
(bif Nat.ble x 55 then
(bif Nat.ble x 49 then
(bif Nat.ble x 46 then
(bif Nat.ble x 45 then
d * t * t * j * d * t * d
else
j * d * d * t * j * d * t * d * t * t * j * d)
else
(bif Nat.ble x 47 then
d * d * t * t * d * d * j * t * d
else
(bif Nat.ble x 48 then
t * t * d * j * t * d * d
else
t * t * d * j * t * d * j * t * t * d * t * d * t * j)))
else
(bif Nat.ble x 52 then
(bif Nat.ble x 50 then
t * d * d * t * d * j * t * t * d * t * d
else
(bif Nat.ble x 51 then
d * t * t * j * d * t * d * t * j * d
else
t * j * d * j * t * j * t * d * t * d * t))
else
(bif Nat.ble x 53 then
t * t * j * d * d * t
else
(bif Nat.ble x 54 then
j * t * t * j * d * t * d * t * j
else
t * j * d * d * t * d * d * t * d * t * j))))
else
(bif Nat.ble x 61 then
(bif Nat.ble x 58 then
(bif Nat.ble x 56 then
t * d * t * j * t * j * t * d * d
else
(bif Nat.ble x 57 then
j * t * t * t
else
t * t * t * j * d * j))
else
(bif Nat.ble x 59 then
j * t * j * t * j * d * t * t * t * d * d * j
else
(bif Nat.ble x 60 then
t * t * t * d * d * j * t * j * d
else
t * j * t * d * t * j * d * d * t * j * t)))
else
(bif Nat.ble x 64 then
(bif Nat.ble x 62 then
t * t * t * d * d * j * t * j * d * t * j * d
else
(bif Nat.ble x 63 then
d * d * t * j * d * d * t * d * j * t * j * t
else
j * t * t * d * d * j * t * j * t * d * d))
else
(bif Nat.ble x 65 then
j * d * t * t * j * d * d * t * t * d * t
else
(bif Nat.ble x 66 then
t * j * t * j * d * t * d * t * j * t * j * t * d * j
else
t * t * d * t * j * t * j * d * j * t * d * d)))))
else
(bif Nat.ble x 78 then
(bif Nat.ble x 72 then
(bif Nat.ble x 69 then
(bif Nat.ble x 68 then
t * j * t * d * t * t * d * j * t * d * j * t
else
d * t * d * d * j * t * t * t)
else
(bif Nat.ble x 70 then
j * t * t * d * j * t * j * t * d * t
else
(bif Nat.ble x 71 then
t * t * d * j * t * d * j * t * t * t
else
t * d * d * j * t * j * d * d * t * j)))
else
(bif Nat.ble x 75 then
(bif Nat.ble x 73 then
j * d * d * d * t * t * d * j * t * t * d
else
(bif Nat.ble x 74 then
t * t * d * j * t * j * t * d * d * t * d
else
t * j * d * t * d * d * d * d))
else
(bif Nat.ble x 76 then
t * d * t * t * d * t * j * t * t * d * d
else
(bif Nat.ble x 77 then
d * d * j * t * d * j * t * d * d * t
else
t * t * d * d * j * t * j * d * t * d * j * t * d))))
else
(bif Nat.ble x 84 then
(bif Nat.ble x 81 then
(bif Nat.ble x 79 then
t * j * d * t * j * d * t * d * t * d * t * j
else
(bif Nat.ble x 80 then
j * t * d * t * j * d * t * j * t
else
t * j * d * d * d * t * j * d * d * t * d * d * j))
else
(bif Nat.ble x 82 then
d * t * j * t * d * d * d * t * t * d * j * t
else
(bif Nat.ble x 83 then
t * t * t * j * d * t * j * d * d * d * t * j
else
t * d * t * t * t * d * j * t * d * t * j * t)))
else
(bif Nat.ble x 87 then
(bif Nat.ble x 85 then
d * t * j * t * d * t * t * d * j * t * j
else
(bif Nat.ble x 86 then
t * t * t * j * d * t * j * d * t * j * d * d
else
j * t * j * d * t * j * d * d * t * t * d))
else
(bif Nat.ble x 88 then
t * j * d * d * t * d * j * t * t * j * d
else
(bif Nat.ble x 89 then
t * t * t * d * t * t * d * j * t * t * d * j
else
j * d * d * j * t * j * d * t * t * t)))))))
else
(bif Nat.ble x 135 then
(bif Nat.ble x 112 then
(bif Nat.ble x 101 then
(bif Nat.ble x 95 then
(bif Nat.ble x 92 then
(bif Nat.ble x 91 then
t * j * t * t * d * t * j * t * d * d * t * t
else
t * t * t * j * d * d * t * d * j * t * j)
else
(bif Nat.ble x 93 then
t * d * j * t * j * t * d * t * t * t * d * j
else
(bif Nat.ble x 94 then
t * d * t * t * d * d * j * t * d * d * d * j
else
d * t * j * t * d * t * t * d * d * j)))
else
(bif Nat.ble x 98 then
(bif Nat.ble x 96 then
d * t * d * d * j * t * d * t * d * t * j
else
(bif Nat.ble x 97 then
d * t * j * d * t * t * d * j
else
d * t * j * d * j))
else
(bif Nat.ble x 99 then
d * t * d * d
else
(bif Nat.ble x 100 then
d * t * d * d * d
else
d * t * j * d * t * j * d * j * t * j * d))))
else
(bif Nat.ble x 106 then
(bif Nat.ble x 103 then
(bif Nat.ble x 102 then
d * j * t * t * j * d * t * t * j
else
d * t * j * d * t * j * d)
else
(bif Nat.ble x 104 then
d * t * j * d * t * j * d * t * j * d
else
(bif Nat.ble x 105 then
t * j * d * t * d * t * d * j * t * t * d * j
else
t * d * t * d * d * j * t * d * d * j * t)))
else
(bif Nat.ble x 109 then
(bif Nat.ble x 107 then
d * t * d * t * j * t * j * t * d * t * t * t
else
(bif Nat.ble x 108 then
t * t * d * t
else
j * d * t * j * d * j * t * j * t * j * d * d))
else
(bif Nat.ble x 110 then
d * t * j * d * t * j * d * j
else
(bif Nat.ble x 111 then
d * j * t * j * d * j * t * j * t * d * j * t
else
t * t * d * t * j * t * d * d * d * j)))))
else
(bif Nat.ble x 123 then
(bif Nat.ble x 117 then
(bif Nat.ble x 114 then
(bif Nat.ble x 113 then
d * d * d * j * t * d * d * t * t * t
else
d * t * j * d * t * j * d * t * j * d * d * d)
else
(bif Nat.ble x 115 then
t * t * d * t * j * t * d * t * d * d * j
else
(bif Nat.ble x 116 then
j * t * d * t * j * d * t * j * t * t * j * d
else
j * d * d * t * j * d * t * d * t)))
else
(bif Nat.ble x 120 then
(bif Nat.ble x 118 then
t * d * t * t * j * d * t * t * d * t * d
else
(bif Nat.ble x 119 then
t * t * d * d * t * t * j * d * t * t * d
else
d * d * j * t * d * j * t * j * t * d * t * d))
else
(bif Nat.ble x 121 then
j * t * t * j * d * t * d * t * j * t * j * d
else
(bif Nat.ble x 122 then
j * d * t * d * t * j * t * d * t * d * d
else
t * d * d * d * t * d * d * j * t * t * j * d))))
else
(bif Nat.ble x 129 then
(bif Nat.ble x 126 then
(bif Nat.ble x 124 then
t * j * t * t * j * d * t * j * t * d * j
else
(bif Nat.ble x 125 then
t * d * t * d * d * d * j * t * j * t * d * t * d
else
t * t * d * t * d * d * j * t * d * d))
else
(bif Nat.ble x 127 then
j * t * j * d * t * j * d * t * d * j * t * j
else
(bif Nat.ble x 128 then
t * t * d * d * t * j * t * j * d * d * d * t * t
else
t * d * d * d * t * d * d * j * t * t * j)))
else
(bif Nat.ble x 132 then
(bif Nat.ble x 130 then
t * j * t * t * j * d * t * j * d * d * d * t * d * j
else
(bif Nat.ble x 131 then
d * t * d * j * t * j * t * d * t * t * t * j
else
d * t * d * t * d * j * t * t * j * d * d * t * d))
else
(bif Nat.ble x 133 then
j * t * d * d * d * d * t * t
else
(bif Nat.ble x 134 then
t * t * t * d * t * j * d * j * t
else
t * d * t * j * d * t * j * t * d * j * t * d * d * j))))))
else
(bif Nat.ble x 158 then
(bif Nat.ble x 146 then
(bif Nat.ble x 140 then
(bif Nat.ble x 137 then
(bif Nat.ble x 136 then
t * j * t * d * t * d * t * j * d * t * j
else
t * d * t * j * d * t * t * d * j * t * j * d * d)
else
(bif Nat.ble x 138 then
t * t * d * t * d * t * t * j * d * t * d * d * d
else
(bif Nat.ble x 139 then
t * t * d * d * t * j * d * t * j * t * d * t * d
else
j * d * t * d * j * t * d * d * d * d)))
else
(bif Nat.ble x 143 then
(bif Nat.ble x 141 then
j * d * t * d * j * t * j * t * j * d * d
else
(bif Nat.ble x 142 then
j * t * t * d * t * d * d * j * t * d * d * d
else
t * d * d * d * t * d * d * j * t))
else
(bif Nat.ble x 144 then
j * t * d * d * d * t * d * d * j * t * j * d
else
(bif Nat.ble x 145 then
t * d * d * j * t * t * j * d * t * d * t
else
t * d * t * t * d * d * j * t * j * t * d * d))))
else
(bif Nat.ble x 152 then
(bif Nat.ble x 149 then
(bif Nat.ble x 147 then
d * d * d * t * j * t * d * t * d
else
(bif Nat.ble x 148 then
d * d * d * j * t * j * d * t * d * j * t * d
else
j * d * t * t * j * d * t * t * t))
else
(bif Nat.ble x 150 then
d * d * t * j * t * d * j * t
else
(bif Nat.ble x 151 then
d * j * t * j * t * d * d * j * t * d * t * j
else
t * t * d * d * j * t * j * d * t * t * t * d * d)))
else
(bif Nat.ble x 155 then
(bif Nat.ble x 153 then
d * t * t * t * j * d * t * d * t * t * t * j
else
(bif Nat.ble x 154 then
d * t * j * t * j * d * d * d * t * t * j
else
d * d * d * t * j * d * t * d * t * j * d))
else
(bif Nat.ble x 156 then
d * d * d * t * j * t * t * d * d * t * j
else
(bif Nat.ble x 157 then
j * t * d * t * t * t * d * j * t * d * d * t * d
else
d * d * t * j * d * d * t * d * d * t * j * t)))))
else
(bif Nat.ble x 169 then
(bif Nat.ble x 163 then
(bif Nat.ble x 160 then
(bif Nat.ble x 159 then
d * d * d * t * j * t * d * t * d * t * d * j
else
d * d * d * t * j * t * d * d * d * j)
else
(bif Nat.ble x 161 then
t * t * t * d * t * d * j * t * d
else
(bif Nat.ble x 162 then
t * d * j * t * t * t * d * t * j * t * d * t
else
j * d * d * j * t * j * t * d * j * t * t)))
else
(bif Nat.ble x 166 then
(bif Nat.ble x 164 then
j * d * j * t * j * d * d * t * t
else
(bif Nat.ble x 165 then
t * d * t * j * t * d * t * j
else
d * d * j * t * d * d * t))
else
(bif Nat.ble x 167 then
t * d * t * j * d * d * t * j * d
else
(bif Nat.ble x 168 then
d * d * d * j * t * j * t * d * d * d
else
t * t * t * j * d * t * j * d * t * t * d * d * d))))
else
(bif Nat.ble x 175 then
(bif Nat.ble x 172 then
(bif Nat.ble x 170 then
d * d * t * d * j * t * d * t * t * d
else
(bif Nat.ble x 171 then
t * d * t * j * d * d * t * t * j * d
else
d * d * d * t * j * t * d * j * t * t * j))
else
(bif Nat.ble x 173 then
t * t * t * d * t * d * j * t * d * t * j * d
else
(bif Nat.ble x 174 then
t * t * t * d * t * j * t * d * t * t * d * j
else
d * d * d * t * j * d * t * d)))
else
(bif Nat.ble x 178 then
(bif Nat.ble x 176 then
d * t * j * t * d * t * t * t * d * j * t * d * j
else
(bif Nat.ble x 177 then
d * t * j * t * d * t * t * t * d * d
else
d * t * t * d * d * t * j * d * t))
else
(bif Nat.ble x 179 then
j * t * d * t * d * d * d * t * j * t * d
else
(bif Nat.ble x 180 then
j * t * d * d * t * j * d * t * j * d * j
else
t * d * t * j * d * d * t * d))))))))
else
(bif Nat.ble x 272 then
(bif Nat.ble x 226 then
(bif Nat.ble x 203 then
(bif Nat.ble x 192 then
(bif Nat.ble x 186 then
(bif Nat.ble x 183 then
(bif Nat.ble x 182 then
d * t * j * d * t * j * t * t
else
t * t * d * j * t * j * t * d * t * t)
else
(bif Nat.ble x 184 then
d * t * j * d * t * t * d * j * t * j * d
else
(bif Nat.ble x 185 then
t * d * t * j * d * d * t
else
d * t * j * d * t * t * d * d * j * t * t * j * d)))
else
(bif Nat.ble x 189 then
(bif Nat.ble x 187 then
j * t * t * d * t * d * j * t * d * t * t * j
else
(bif Nat.ble x 188 then
d * d * t * d * t * j * d * t * t * t * d
else
d * t * d * t * t * j * d * t * d * t * j * t * d))
else
(bif Nat.ble x 190 then
t * d * t * d * d * d * t * j * t * t
else
(bif Nat.ble x 191 then
d * d * t * j * t * t * j
else
t * d * d * j * t * j * d * d * j * t))))
else
(bif Nat.ble x 197 then
(bif Nat.ble x 194 then
(bif Nat.ble x 193 then
j * t * d * t * j * d * d * t * j * d * t
else
d * d * t * d * j * t * d * t * j * d)
else
(bif Nat.ble x 195 then
d * d * j * t * t * j * d * t * t * t * j * d
else
(bif Nat.ble x 196 then
d * t * t * d * j * t * t * d * j * t * d * d * t
else
t * t * d * d * t * j * t * t * d * d * d * j)))
else
(bif Nat.ble x 200 then
(bif Nat.ble x 198 then
d * j * t * d * d * j * t * d * t * j * d * t
else
(bif Nat.ble x 199 then
j * t * d * d * d * j * t * j * t * d * j
else
t * d * j * t * d * d * t * d * t * j * t * t))
else
(bif Nat.ble x 201 then
d * t * d * t * d * t * j * t * j * d * t
else
(bif Nat.ble x 202 then
t * t * d * d * j * t * j * t * d * d * d
else
t * t * d * j * t * d * d * t * j * d * t * j * d)))))
else
(bif Nat.ble x 214 then
(bif Nat.ble x 208 then
(bif Nat.ble x 205 then
(bif Nat.ble x 204 then
d * d * t * d * j * t * d
else
d * t * j * d * t * t * d * d * j * t)
else
(bif Nat.ble x 206 then
d * d * j * t * t * t
else
(bif Nat.ble x 207 then
t * j * d * d * d * t * j * d * t * t
else
j * d * t * d * d * j * t * d * t * d * t)))
else
(bif Nat.ble x 211 then
(bif Nat.ble x 209 then
d * t * d * j * t * d * t * t * d * d
else
(bif Nat.ble x 210 then
j * t * d * d * j * t * t * d * j * t
else
t * t * j * d * t * d * d * d * t * j * t))
else
(bif Nat.ble x 212 then
t * d * t * j * d * d * t * t * j * d * d * t * t
else
(bif Nat.ble x 213 then
t * d * j * t * d * d * t * d * j * t * t * d
else
d * t * d * d * d * t * d * j * t * d))))
else
(bif Nat.ble x 220 then
(bif Nat.ble x 217 then
(bif Nat.ble x 215 then
j * d * t * d * j * t * d * d * d * j * t * t * t
else
(bif Nat.ble x 216 then
t * j * d * t * t * d * j * t * j * d * d * d
else
d * d * t * t * j * d * t * d * d * d * t * d))
else
(bif Nat.ble x 218 then
d * d * t * d * d * j * t * d * j * t * j
else
(bif Nat.ble x 219 then
d * t * j * d * t * j * t * d * d * t * d * t
else
t * j * t * d * t * j * t * j * d * j)))
else
(bif Nat.ble x 223 then
(bif Nat.ble x 221 then
j * d * t * j * d * t * t * d * t * d
else
(bif Nat.ble x 222 then
t * j * t * d * j * t * j * t * j * d * j
else
t * t * d * d * t * j * d * t * j * t * d * t * d * j))
else
(bif Nat.ble x 224 then
d * t * j * t * d * d * d * t * j * t * d * d
else
(bif Nat.ble x 225 then
t * d * d * t * j * d * d * t * t * d * d
else
t * d * t * j * t * j * d * t * t * d * j * t))))))
else
(bif Nat.ble x 249 then
(bif Nat.ble x 237 then
(bif Nat.ble x 231 then
(bif Nat.ble x 228 then
(bif Nat.ble x 227 then
t * d * t * j * t * d * t * j * t * j * d
else
t * d * j * t * j * d * t * d * t * t)
else
(bif Nat.ble x 229 then
j * d * d * d * t * t * d * t * j * t * t
else
(bif Nat.ble x 230 then
t * t * d * t * j * t * d * d * t * t * d
else
t * j * d * t * d * j * t * t * d * t)))
else
(bif Nat.ble x 234 then
(bif Nat.ble x 232 then
j * d * j * t * j * t * d * d * t * j * d
else
(bif Nat.ble x 233 then
t * d * t * t * d * j * t * t * t * d * j * t * j
else
t * j * t * d * j * t * j * d * d * d * t))
else
(bif Nat.ble x 235 then
j * d * j * t * j * t * d * d * j
else
(bif Nat.ble x 236 then
j * d * j * t * d * j * t * d * t * d * j
else
t * d * t * d * t * t * j * d * d * t * d * t))))
else
(bif Nat.ble x 243 then
(bif Nat.ble x 240 then
(bif Nat.ble x 238 then
j * d * t * t
else
(bif Nat.ble x 239 then
j * t * j * t * j * d * d * t * d * d
else
t * j * d * t * d * d * d * j * t * t * t))
else
(bif Nat.ble x 241 then
t * d * j * t * t * j * d * t * d * j * t * t
else
(bif Nat.ble x 242 then
d * t * d * j * t * t * d * t * d * t * t
else
t * d * j * t * j * d * t * t * d * d * t * t)))
else
(bif Nat.ble x 246 then
(bif Nat.ble x 244 then
t * d * d * t * d * d * d * j * t * d * d * d
else
(bif Nat.ble x 245 then
d * t * t * d * t * j * t * j * d * d * t * j * t
else
t * d * t * j * t * t * d * t * j * t * d * j))
else
(bif Nat.ble x 247 then
j * t * d * d * d * t * d * j * t * t * j * d * j
else
(bif Nat.ble x 248 then
j * d * d * j * t * t * d * t * j * t * d * d
else
t * d * t * t * d * t * d * j * t * t * d * j)))))
else
(bif Nat.ble x 260 then
(bif Nat.ble x 254 then
(bif Nat.ble x 251 then
(bif Nat.ble x 250 then
t * j * t * j * d * t * t * d * j * t * j
else
d * t * t * t * j * d * d * d * t * t * d)
else
(bif Nat.ble x 252 then
d * t * j * t * d * d * d * t * t * d * t
else
(bif Nat.ble x 253 then
t * d * t * d * d * d * j * t * t * t * d
else
t * d * t * t * d * t * j * t * d * t * d * t * j)))
else
(bif Nat.ble x 257 then
(bif Nat.ble x 255 then
d * t * d * j * t * j * d * t * t * d * t * d
else
(bif Nat.ble x 256 then
d * t * t * j * d * t * d * t * j * t * d
else
j * d * t * t * t * j * d * t * j * d))
else
(bif Nat.ble x 258 then
j * d * d * t * d * d * t * d
else
(bif Nat.ble x 259 then
t * d * d * j * t * t * d * j * t * t * d * j
else
t * j * d * t * t * t * d * t * j * t * d * t * t))))
else
(bif Nat.ble x 266 then
(bif Nat.ble x 263 then
(bif Nat.ble x 261 then
d * d * j * t * d * j * t * t * j * d * j
else
(bif Nat.ble x 262 then
j * d * j * t * j * t * d * d
else
d * t * d * j * t * d * d * d * j * t * t * t * d))
else
(bif Nat.ble x 264 then
j * t * d * t * d * t * t * j * d * t * d * t * d
else
(bif Nat.ble x 265 then
t * d * d * t * d * j * t * j * d * t * j * d * d * d
else
t * j * d * j * t * d * t * j * t * d * d)))
else
(bif Nat.ble x 269 then
(bif Nat.ble x 267 then
t * d * t * t * d * t * d * d * j * t
else
(bif Nat.ble x 268 then
j * d * j * t * j * d * t * d
else
t * d * d * t * d * j * t * d * j * t * j))
else
(bif Nat.ble x 270 then
t * d * t * d * d * d * j * t * t * d
else
(bif Nat.ble x 271 then
t * j * d * t * j * d * d * t * d * d * j * t * d
else
d * t * d * t * j * d * t * d * j * t)))))))
else
(bif Nat.ble x 317 then
(bif Nat.ble x 294 then
(bif Nat.ble x 283 then
(bif Nat.ble x 277 then
(bif Nat.ble x 274 then
(bif Nat.ble x 273 then
d * d * j * t * d * t * t * d * j * t * d * d
else
t * t * j * d * d * d * t * j * d * t * t * d)
else
(bif Nat.ble x 275 then
t * j * d * j * t * j * d * t * t * d * j * t
else
(bif Nat.ble x 276 then
d * t * t * j * d * d * j * t
else
j * t * j * d * t * t * d * d * d * t)))
else
(bif Nat.ble x 280 then
(bif Nat.ble x 278 then
d * d * d * j * t * t * d * t * d * d
else
(bif Nat.ble x 279 then
d * j * t * d * t * d * j * t * t * d * t * t
else
t * t * t * j * d * d * t * t * t))
else
(bif Nat.ble x 281 then
j * d * t * j * d * d * t * d * j * t * d * d
else
(bif Nat.ble x 282 then
d * d * j * t * d * t * t
else
t * d * d * t * d * t * j * t * d * t * j))))
else
(bif Nat.ble x 288 then
(bif Nat.ble x 285 then
(bif Nat.ble x 284 then
t * t * d * d * j * t * t * d * j * t * d * d
else
d * j * t * j * d * t * t * d * t * d)
else
(bif Nat.ble x 286 then
d * t * d * j * t * j * t * d * t * d * t
else
(bif Nat.ble x 287 then
t * j * t * j * d * j * t * d * j * t * t
else
t * d * d * d * j * t * j * d * t * t)))
else
(bif Nat.ble x 291 then
(bif Nat.ble x 289 then
d * t * j * t * d * t * j * d * d * t * d
else
(bif Nat.ble x 290 then
d * t * d * t * j * d * t * d * d * d * d
else
d * d * t * d * j * t * j * d * t * d * t * t))
else
(bif Nat.ble x 292 then
t * t * d * t * d * d * j * t * d * j * t * t * t
else
(bif Nat.ble x 293 then
j * d * t * d * j * t * d * d * t
else
d * t * t * j * d * t * d * t * j * d * t * j * d)))))
else
(bif Nat.ble x 305 then
(bif Nat.ble x 299 then
(bif Nat.ble x 296 then
(bif Nat.ble x 295 then
d * d * d * t * j * t * d * t * d * t * d * d
else
t * d * t * j * d * j * t * d * j * t * d * d * t)
else
(bif Nat.ble x 297 then
d * d * t * d * t * j * d * d * d * t * t
else
(bif Nat.ble x 298 then
t * d * t * d * j * t * t * d * d * j * t * d
else
d * t * d * d * d * t * d * j * t * t * d * t)))
else
(bif Nat.ble x 302 then
(bif Nat.ble x 300 then
j * d * d * t * j * d * t * t * d * d * d * t
else
(bif Nat.ble x 301 then
t * t * j * d * t * d * j * t * d * d * t * t * t
else
d * t * d * t * d * t * j * t * j * t * d * d))
else
(bif Nat.ble x 303 then
j * t * j * d * t * t * d * j * t * d * d
else
(bif Nat.ble x 304 then
d * t * d * t * t * j * d * t * d * d * t
else
d * t * d * j * t * t * t))))
else
(bif Nat.ble x 311 then
(bif Nat.ble x 308 then
(bif Nat.ble x 306 then
j * t * d * t * t * t * d * j * t * j * t * d
else
(bif Nat.ble x 307 then
t * t * j * d * d * t * j * d * t * t * t
else
d * t * d * j * t * j * t * j * d * j))
else
(bif Nat.ble x 309 then
d * d * j * t * d * d * d * j * t
else
(bif Nat.ble x 310 then
t * t * t * d * d * j * t * j * d * t * d * t
else
d * t * d * t * d * j * t * j * t * j * d * d)))
else
(bif Nat.ble x 314 then
(bif Nat.ble x 312 then
t * j * d * d * j * t * j * t * d * d * d * j
else
(bif Nat.ble x 313 then
t * j * d * d * t * t * d * d * d * d
else
t * t * j * d * d * t * t * t * d * t * j * t))
else
(bif Nat.ble x 315 then
d * j * t * d * j * t * t * d * t * d
else
(bif Nat.ble x 316 then
j * d * d * t * j * t * t
else
t * d * d * t * t * d * j * t * d * d * t))))))
else
(bif Nat.ble x 340 then
(bif Nat.ble x 328 then
(bif Nat.ble x 322 then
(bif Nat.ble x 319 then
(bif Nat.ble x 318 then
j * d * d * j * t
else
j * t * j * d * j * t * j * t * d * d * t)
else
(bif Nat.ble x 320 then
t * t * d * j * t * t * d * d * j * t * d
else
(bif Nat.ble x 321 then
t * j * t * d * d * t * d * j * t * j * t * d
else
t * d * j * t * j * t * j * d * j * t * t)))
else
(bif Nat.ble x 325 then
(bif Nat.ble x 323 then
t * j * t * j * d * d * j * t * d * j * t
else
(bif Nat.ble x 324 then
t * t * t * d * t * d * t * j * t * j * d * d
else
j * t * d * t * d * j * t * d * j * t * d * d * j))
else
(bif Nat.ble x 326 then
t * t * t * d * t * d * t * j * t * d * d * d * j
else
(bif Nat.ble x 327 then
t * t * d * t * j * t * t * d * d * d * j * t
else
t * d * j * t * t * d * t * j * d * d * t * j))))
else
(bif Nat.ble x 334 then
(bif Nat.ble x 331 then
(bif Nat.ble x 329 then
d * d * t * j * t * j * d * t * j * d * t
else
(bif Nat.ble x 330 then
t * d * d * t * d * d * j * t * d * d * j * t
else
d * t * j * d * d * t * j * t * t))
else
(bif Nat.ble x 332 then
t * d * t * d * t * d * j * t * d * t * j * d * d
else
(bif Nat.ble x 333 then
t * d * t * d * t * j * d * t * j * d * d * d
else
d * j * t * t * d * j * t * d * j * t * t)))
else
(bif Nat.ble x 337 then
(bif Nat.ble x 335 then
t * j * t * d * d * j * t * j * t * d * t * j
else
(bif Nat.ble x 336 then
t * t * d * j * t * j * t * d * t * t * t * d * t
else
t * d * d * t * t * d * d * j * t * t * d * d))
else
(bif Nat.ble x 338 then
j * t * d * t * j * t * t * j * d * t * t * d
else
(bif Nat.ble x 339 then
d * d * t * t * t * d * j * t * t * d * d
else
d * j * t * d * t * j * d * d * t * t * j)))))
else
(bif Nat.ble x 351 then
(bif Nat.ble x 345 then
(bif Nat.ble x 342 then
(bif Nat.ble x 341 then
d * j * t * d * t * j * t * d * d * d * j
else
d * d * t * d * t * j * t * d * t * d * j)
else
(bif Nat.ble x 343 then
d * t * t * d * t * j * t * j * d * d * d * t
else
(bif Nat.ble x 344 then
j * t * d * j * t * d * d * t * j * t
else
d * j * t * d * j * t * t * d * j * t * t * j)))
else
(bif Nat.ble x 348 then
(bif Nat.ble x 346 then
j * d * d * t * j * t * j * d * t * j * d * d
else
(bif Nat.ble x 347 then
d * d * j * t * t * j * d * t * t
else
d * t * j * d * d * t * t * t))
else
(bif Nat.ble x 349 then
j * t * t * j * d * d * t * j * d * t * t * t * d
else
(bif Nat.ble x 350 then
j * d * t * d * j * t * j * t * d * d * d
else
t * j * d * j * t * d * d * j * t * d * j * t))))
else
(bif Nat.ble x 357 then
(bif Nat.ble x 354 then
(bif Nat.ble x 352 then
t * t * d * t * t * j * d
else
(bif Nat.ble x 353 then
t * d * t * d * d * d * t * d * j
else
t * t * t * j * d * j * t * j * d))
else
(bif Nat.ble x 355 then
d * t * j * d
else
(bif Nat.ble x 356 then
t * t * t * d * d * j
else
d * t * j * d * j * t * j * d)))
else
(bif Nat.ble x 360 then
(bif Nat.ble x 358 then
t * d * t * j * d * d
else
(bif Nat.ble x 359 then
j * d * d * j * t * t * j * d
else
d * d * d * t * j * d))
else
(bif Nat.ble x 361 then
t * t * t * d * t * d * j
else
(bif Nat.ble x 362 then
d * d * t * t * d * d * d * j
else
d * d * t * d * t * t * j)))))))))

end Sz.Cert.P80
