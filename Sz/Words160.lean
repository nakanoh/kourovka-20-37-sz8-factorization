module

public import Sz.Check

@[expose] public section
namespace Sz.Cert.P160

def left (x : ℕ) : Sz8 :=
(bif Nat.ble x 79 then
(bif Nat.ble x 39 then
(bif Nat.ble x 19 then
(bif Nat.ble x 9 then
(bif Nat.ble x 4 then
(bif Nat.ble x 1 then
(bif Nat.ble x 0 then
1
else
t * t)
else
(bif Nat.ble x 2 then
d * d * d * t * t * d * d * d * d
else
(bif Nat.ble x 3 then
d * d * t * t * j * d * d * j
else
j * d * j * t * t * d)))
else
(bif Nat.ble x 6 then
(bif Nat.ble x 5 then
t * t * j * d * j * t * t * d
else
t * t * d * t * t * j * d * j)
else
(bif Nat.ble x 7 then
d * t * t * j * d * j
else
(bif Nat.ble x 8 then
t
else
t * t * t))))
else
(bif Nat.ble x 14 then
(bif Nat.ble x 11 then
(bif Nat.ble x 10 then
t * d * d * d * t * t * d * d * d * d
else
t * d * d * t * t * j * d * d * j)
else
(bif Nat.ble x 12 then
t * j * d * j * t * t * d
else
(bif Nat.ble x 13 then
t * t * t * j * d * j * t * t * d
else
t * t * t * d * t * t * j * d * j)))
else
(bif Nat.ble x 16 then
(bif Nat.ble x 15 then
t * d * t * t * j * d * j
else
d * t * j * d * j)
else
(bif Nat.ble x 17 then
t * t * d * t * j * d * j
else
(bif Nat.ble x 18 then
t * d * t * t * t * j * d * j * t
else
t * d * d * d * t * d * d * d * d)))))
else
(bif Nat.ble x 29 then
(bif Nat.ble x 24 then
(bif Nat.ble x 21 then
(bif Nat.ble x 20 then
t * t * t * d * t * j * d * j * t
else
t * d * t * j * d * j * t)
else
(bif Nat.ble x 22 then
t * t * d * t * t * t * j * d * j
else
(bif Nat.ble x 23 then
d * t * t * t * j * d * j
else
d * d * d * t * d * d * d * d)))
else
(bif Nat.ble x 26 then
(bif Nat.ble x 25 then
d * t * t * t * j * d * j * t
else
t * d * t * j * d * j)
else
(bif Nat.ble x 27 then
t * t * t * d * t * j * d * j
else
(bif Nat.ble x 28 then
t * t * t * d * t * t * t * j * d * j
else
t * d * t * t * t * j * d * j))))
else
(bif Nat.ble x 34 then
(bif Nat.ble x 31 then
(bif Nat.ble x 30 then
d * t * j * d * j * t
else
t * t * d * t * j * d * j * t)
else
(bif Nat.ble x 32 then
d * t * d * t * j * t * j * d * t * t * t
else
(bif Nat.ble x 33 then
d * d * t * d * d * j * t * d * t * j * d
else
t * d * t * j * t * j * d * j * t * t)))
else
(bif Nat.ble x 36 then
(bif Nat.ble x 35 then
d * d * t * d * d * d * j * t * j
else
d * t * d * t * j * d * t * j * t * d * d * d)
else
(bif Nat.ble x 37 then
t * t * d * t * d * t * j * t * j * d * t * t * t
else
(bif Nat.ble x 38 then
t * t * t * d * t * j * t * j * d * j * t * t
else
d * t * t * d * t * d * d * d * j * t))))))
else
(bif Nat.ble x 59 then
(bif Nat.ble x 49 then
(bif Nat.ble x 44 then
(bif Nat.ble x 41 then
(bif Nat.ble x 40 then
d * j * t * t * d * t * j * d * d * t
else
t * j * d * d * t * t * t * d * j * t * t * d)
else
(bif Nat.ble x 42 then
t * t * d * d * j * t * t * t * d * j * t * j
else
(bif Nat.ble x 43 then
t * t * t * j * d * j * t * j * d * t
else
t * d * t * d * j * t * d * t * d * j * t * t)))
else
(bif Nat.ble x 46 then
(bif Nat.ble x 45 then
j * t * d * j * t * t * j * d * t
else
d * d * j * t * t * t * d * j * t * j)
else
(bif Nat.ble x 47 then
t * j * d * j * t * j * d * t
else
(bif Nat.ble x 48 then
d * t * t * d * j * t * t * t * d * j * t * j
else
d * t * d * d * d * t * d * j * t))))
else
(bif Nat.ble x 54 then
(bif Nat.ble x 51 then
(bif Nat.ble x 50 then
d * t * t * t * d * t * j * t * d * t * t * t
else
t * j * d * d * t * j * t * t * d * j * t * t * d)
else
(bif Nat.ble x 52 then
j * t * d * t * d * t * d * j * t * t * d
else
(bif Nat.ble x 53 then
t * j * d * j * t * j * d * t * j
else
d * d * t * d * d * j * t * j * d * t * j * d)))
else
(bif Nat.ble x 56 then
(bif Nat.ble x 55 then
d * j * t * j * t * d * t * j * d * d * t
else
t * t * t * d * t * j * t * d * j * t * t)
else
(bif Nat.ble x 57 then
d * d * t * d * d * d * j * t
else
(bif Nat.ble x 58 then
j * d * t * j * d * t * d * d * d * t * j * t
else
d * t * d * t * j * d * t * t * d * d * d)))))
else
(bif Nat.ble x 69 then
(bif Nat.ble x 64 then
(bif Nat.ble x 61 then
(bif Nat.ble x 60 then
t * d * t * j * t * d * j * t * t
else
t * t * d * d * t * d * d * d * j * t)
else
(bif Nat.ble x 62 then
j * t * j * d * t * j * t * t * d * d * d * d
else
(bif Nat.ble x 63 then
t * d * t * j * t * d * t * d * j * t * d * j
else
t * d * t * t * d * j * t * t * t * d * j * t * j)))
else
(bif Nat.ble x 66 then
(bif Nat.ble x 65 then
j * d * j * t * j * d * t * j
else
j * d * j * t * d * j * t * d * d * t * d * j)
else
(bif Nat.ble x 67 then
j * d * j * t * j * d * t * t * d * t * d * j
else
(bif Nat.ble x 68 then
t * j * t * d * t * d * t * d * j * t * t * d
else
t * t * j * d * j * t * j * d * t * j))))
else
(bif Nat.ble x 74 then
(bif Nat.ble x 71 then
(bif Nat.ble x 70 then
t * d * j * t * j * t * d * t * j * d * d * t
else
j * d * d * t * j * t * t * d * j * t * t * d)
else
(bif Nat.ble x 72 then
d * t * j * t * d * j * t * t
else
(bif Nat.ble x 73 then
t * d * d * t * d * d * d * j * t
else
t * d * t * d * t * j * d * t * t * d * d * d)))
else
(bif Nat.ble x 76 then
(bif Nat.ble x 75 then
d * t * j * t * d * t * d * j * t * d * j
else
t * t * d * t * j * t * d * j * t * t)
else
(bif Nat.ble x 77 then
t * t * t * d * d * t * d * d * d * j * t
else
(bif Nat.ble x 78 then
t * t * d * t * j * t * d * t * d * j * t * d * j
else
t * j * t * j * d * t * j * t * t * d * d * d * d)))))))
else
(bif Nat.ble x 119 then
(bif Nat.ble x 99 then
(bif Nat.ble x 89 then
(bif Nat.ble x 84 then
(bif Nat.ble x 81 then
(bif Nat.ble x 80 then
t * d * d * t * d * d * j * t * d * t * j * d
else
t * d * t * d * t * j * t * j * d * t * t * t)
else
(bif Nat.ble x 82 then
t * t * d * t * j * t * j * d * j * t * t
else
(bif Nat.ble x 83 then
t * d * d * t * d * d * d * j * t * j
else
d * t * j * t * j * d * t * d * j * t * d * j)))
else
(bif Nat.ble x 86 then
(bif Nat.ble x 85 then
d * t * d * j * t * j * d * t * d * j * t * t
else
d * t * j * t * j * d * j * t * t)
else
(bif Nat.ble x 87 then
d * d * t * d * d * t * d * t * j * t
else
(bif Nat.ble x 88 then
d * t * d * j * t * d * t * d * j * t * t
else
t * d * j * t * t * d * t * j * d * d * t))))
else
(bif Nat.ble x 94 then
(bif Nat.ble x 91 then
(bif Nat.ble x 90 then
d * t * d * j * t * j * t * d * t * j * d * j
else
j * d * j * t * j * d * t)
else
(bif Nat.ble x 92 then
t * j * t * d * j * t * t * j * d * t
else
(bif Nat.ble x 93 then
j * d * d * t * t * t * d * j * t * t * d
else
t * d * d * j * t * t * t * d * j * t * j)))
else
(bif Nat.ble x 96 then
(bif Nat.ble x 95 then
t * t * j * d * j * t * j * d * t
else
t * t * t * d * j * t * d * j * t * t)
else
(bif Nat.ble x 97 then
d * d * d * d * t * d * j * t * j
else
(bif Nat.ble x 98 then
t * t * d * d * t * j * t * d * t * t * t
else
d * d * d * d * t * j * t * d * t * j * d)))))
else
(bif Nat.ble x 109 then
(bif Nat.ble x 104 then
(bif Nat.ble x 101 then
(bif Nat.ble x 100 then
t * d * j * t * d * j * t * t
else
t * j * d * d * j * t * j * t)
else
(bif Nat.ble x 102 then
t * j * d * t * j * t * t * j * d * t * t
else
(bif Nat.ble x 103 then
d * d * t * j * t * d * t * t * t
else
t * d * d * t * t * j * d * t * d * j * t * t)))
else
(bif Nat.ble x 106 then
(bif Nat.ble x 105 then
t * t * d * t * d * t * d * d * d * j * t
else
d * d * t * j * t * j * d * t * t * t)
else
(bif Nat.ble x 107 then
j * t * d * t * t * j * d * d * t
else
(bif Nat.ble x 108 then
t * j * d * d * d * t * j * t * t * d * t * d
else
d * t * d * t * d * d * d * j * t))))
else
(bif Nat.ble x 114 then
(bif Nat.ble x 111 then
(bif Nat.ble x 110 then
j * t * j * d * t * t * j * d * d * t
else
t * t * d * d * t * j * t * j * d * t * t * t)
else
(bif Nat.ble x 112 then
t * j * d * t * t * d * d * j * t * t
else
(bif Nat.ble x 113 then
d * d * t * j * d * t * t * d * d * d
else
j * d * d * t * d * j * t * j * t * d * t * d * d)))
else
(bif Nat.ble x 116 then
(bif Nat.ble x 115 then
d * d * d * t * t * d * t * d * j * t
else
t * j * d * t * t * t * j * d * t * t)
else
(bif Nat.ble x 117 then
t * t * t * j * d * t * t * d * d * j * t * t
else
(bif Nat.ble x 118 then
t * d * d * j * t * j * t * d * t * j * d * j
else
d * t * d * t * d * d * d * j * t * j))))))
else
(bif Nat.ble x 139 then
(bif Nat.ble x 129 then
(bif Nat.ble x 124 then
(bif Nat.ble x 121 then
(bif Nat.ble x 120 then
d * t * t * d * t * j * t * d * t * t * t
else
t * d * d * j * t * j * d * t * d * j * t * t)
else
(bif Nat.ble x 122 then
t * d * j * t * j * d * j * t * t
else
(bif Nat.ble x 123 then
d * d * d * d * t * d * j * t
else
d * d * t * t * t * j * d * t * t * d * d * d)))
else
(bif Nat.ble x 126 then
(bif Nat.ble x 125 then
d * t * j * t * t * d * t * j * d * d * t
else
t * t * t * d * j * t * j * d * j * t * t)
else
(bif Nat.ble x 127 then
t * j * d * d * j * t * j * t * j
else
(bif Nat.ble x 128 then
j * d * d * j * t * j * d * t * d * t * j * d
else
t * d * t * t * d * t * j * t * d * t * t * t))))
else
(bif Nat.ble x 134 then
(bif Nat.ble x 131 then
(bif Nat.ble x 130 then
t * t * d * j * t * j * d * j * t * t
else
j * d * d * j * t * j * t * j)
else
(bif Nat.ble x 132 then
d * j * t * j * d * t * d * j * t * d * j
else
(bif Nat.ble x 133 then
d * d * j * t * j * d * t * d * j * t * t
else
d * j * t * j * d * j * t * t)))
else
(bif Nat.ble x 136 then
(bif Nat.ble x 135 then
t * t * j * d * d * j * t * j * t * j
else
j * d * t * t * t * j * d * t * t)
else
(bif Nat.ble x 137 then
t * t * j * d * t * t * d * d * j * t * t
else
(bif Nat.ble x 138 then
d * d * j * t * j * t * d * t * j * d * j
else
t * d * d * d * t * t * d * t * d * j * t)))))
else
(bif Nat.ble x 149 then
(bif Nat.ble x 144 then
(bif Nat.ble x 141 then
(bif Nat.ble x 140 then
j * d * t * t * d * d * j * t * t
else
t * t * j * d * t * t * t * j * d * t * t)
else
(bif Nat.ble x 142 then
t * t * d * d * j * t * j * t * d * t * j * d * j
else
(bif Nat.ble x 143 then
d * d * d * d * t * t * d * t * j * t
else
j * d * d * d * t * j * t * t * d * t * d)))
else
(bif Nat.ble x 146 then
(bif Nat.ble x 145 then
d * d * d * t * t * d * d * t * j * t
else
t * j * t * d * t * t * j * d * d * t)
else
(bif Nat.ble x 147 then
t * d * d * t * j * t * j * d * t * t * t
else
(bif Nat.ble x 148 then
d * d * t * t * j * d * t * d * j * t * t
else
t * d * t * d * t * d * d * d * j * t))))
else
(bif Nat.ble x 154 then
(bif Nat.ble x 151 then
(bif Nat.ble x 150 then
d * j * t * d * d * j * t * j * t * j * d * d
else
t * j * t * j * d * t * t * j * d * d * t)
else
(bif Nat.ble x 152 then
d * j * t * d * j * t * t
else
(bif Nat.ble x 153 then
j * d * d * j * t * j * t
else
j * d * t * j * t * t * j * d * t * t)))
else
(bif Nat.ble x 156 then
(bif Nat.ble x 155 then
d * j * t * d * t * d * j * t * d * j
else
t * t * d * j * t * d * j * t * t)
else
(bif Nat.ble x 157 then
t * t * j * d * d * j * t * j * t
else
(bif Nat.ble x 158 then
t * d * d * t * j * t * d * t * t * t
else
t * t * j * d * t * j * t * t * j * d * t * t))))))))

def right (x : ℕ) : Sz8 :=
(bif Nat.ble x 90 then
(bif Nat.ble x 44 then
(bif Nat.ble x 21 then
(bif Nat.ble x 10 then
(bif Nat.ble x 4 then
(bif Nat.ble x 1 then
(bif Nat.ble x 0 then
1
else
j * t * t * j)
else
(bif Nat.ble x 2 then
d * j * t * d * t * t * j * d * d
else
(bif Nat.ble x 3 then
j * t * t * d * t * t * t * j * d * d
else
d * j * t * t * d * t * d * t * j)))
else
(bif Nat.ble x 7 then
(bif Nat.ble x 5 then
j * t * j * t * d * d * t * t * j * d
else
(bif Nat.ble x 6 then
d * d * j * t * d * t * j * t * j * t
else
d * d * j * t * j * t * d * t * t * d * t * j))
else
(bif Nat.ble x 8 then
t * t * t * j * d * d * d * t * t * d * t
else
(bif Nat.ble x 9 then
d * d * t * t * j * d * t * j * d * t * j
else
j * d * j * t * t * d * j * t * t * j * d))))
else
(bif Nat.ble x 15 then
(bif Nat.ble x 12 then
(bif Nat.ble x 11 then
t * j * t * j * d * t * j * d * t * j * t
else
j * d * j * t * t * d * j * t)
else
(bif Nat.ble x 13 then
j * d * t * t * t * j * d * t * t * t
else
(bif Nat.ble x 14 then
d * d * j * t * j * t * d * d * j * t * d * t * t
else
t * d * t * j * d * t * t * d * t * d)))
else
(bif Nat.ble x 18 then
(bif Nat.ble x 16 then
t * j * d * t * j * t * d * d * d * t * j * t
else
(bif Nat.ble x 17 then
j * d * t * d * j * t * j * d * j * t * d * d
else
d * j * t * d * d * j * t * d * d * t * j))
else
(bif Nat.ble x 19 then
t * d
else
(bif Nat.ble x 20 then
j * t * t * j * d * j
else
t * j * d * t * j * d)))))
else
(bif Nat.ble x 32 then
(bif Nat.ble x 26 then
(bif Nat.ble x 23 then
(bif Nat.ble x 22 then
t * j * t * d * t * d * t * j * d
else
t * j * t * d * j * t * t * j)
else
(bif Nat.ble x 24 then
t * t * t * j * d * t * t * d * d * j
else
(bif Nat.ble x 25 then
t * t * t * j * d * d * t * j
else
d * t * j * d * d * t * d * d * j * t * d)))
else
(bif Nat.ble x 29 then
(bif Nat.ble x 27 then
t * t * t * d * t * j * t * t * d * t * j * t
else
(bif Nat.ble x 28 then
d * j * t * d * t * t * d * d * d * j * t * t
else
t * j * d * t * j * d * t * j * d))
else
(bif Nat.ble x 30 then
t * d * t * d * t * j * d * t * t * d * t * d
else
(bif Nat.ble x 31 then
t * t * j * d * t * d * t * t * j * d * t * d * d
else
t * d * t * t * d * j * t))))
else
(bif Nat.ble x 38 then
(bif Nat.ble x 35 then
(bif Nat.ble x 33 then
j * t * t * d * t * t * t
else
(bif Nat.ble x 34 then
t * t * t * d * j * t * j * t * d * d * d * j
else
t * t * t * d * t * j * t * t))
else
(bif Nat.ble x 36 then
t * t * t * j * d * d * t * j * t * j * d
else
(bif Nat.ble x 37 then
t * d * t * j * t * t * j * d * t * j * d
else
t * d * t * t * d * j * t * t * j * d)))
else
(bif Nat.ble x 41 then
(bif Nat.ble x 39 then
d * t * d * j * t * j * d * d * j * t * d * j
else
(bif Nat.ble x 40 then
d * t * j * t * d * d * d * t * d * j
else
t * d * t * j * t * j * d * t * t * t))
else
(bif Nat.ble x 42 then
d * t * j * t * j * d * j * t * j * d * d
else
(bif Nat.ble x 43 then
d * t * j * t * j * d * d * j * t * j * d
else
d * t * j * d * d * t * t * j * d))))))
else
(bif Nat.ble x 67 then
(bif Nat.ble x 55 then
(bif Nat.ble x 49 then
(bif Nat.ble x 46 then
(bif Nat.ble x 45 then
t * t * d * j * t * t * d * j * t * d * d * j
else
t * t * j * d * t * t * d * j * t * d * d)
else
(bif Nat.ble x 47 then
t * t * d * t * d * d * j * t * d * d * j
else
(bif Nat.ble x 48 then
j * t * d * t * d * t * t * j * d * t * d
else
j * t * t * t * d * t * d * j * t * t * d * j)))
else
(bif Nat.ble x 52 then
(bif Nat.ble x 50 then
j * d * t * d * t * j * t * d * t * d
else
(bif Nat.ble x 51 then
t * d * t * d * t * j * t * d * d * t * t
else
j * d * d * t * j * t * j * d * j * t * d))
else
(bif Nat.ble x 53 then
d * t * d * j * t * j * t * d * d * d * t * j
else
(bif Nat.ble x 54 then
d * t * j * d * d * t * j * d * d * t * j
else
t * j * t * d * t * d * t * j * d * t * j * d))))
else
(bif Nat.ble x 61 then
(bif Nat.ble x 58 then
(bif Nat.ble x 56 then
t * t * d * t * d * j * t * d * t * d * t * j * t
else
(bif Nat.ble x 57 then
d * t * j * d * d * t
else
j * d * d * t * j * d * t * t * d * t * d))
else
(bif Nat.ble x 59 then
d * t * d * t * j * t * t * d * d * t * j * t
else
(bif Nat.ble x 60 then
d * d * j * t * d * j * t * j * t * d
else
t * d * t * t * d * t * d * j * t * d * j * t)))
else
(bif Nat.ble x 64 then
(bif Nat.ble x 62 then
d * t * j * t * j * d * d * j
else
(bif Nat.ble x 63 then
j * t * d * d * j * t * t * d * j * t * j
else
t * d * d * t * j * t * j * d * d * d * t * t))
else
(bif Nat.ble x 65 then
d * d * d * t * j * t * d * d * t * j * d
else
(bif Nat.ble x 66 then
t * d * t * d * t * t * j * d * d * t * d * d * j
else
t * j * d * d * d * t * t * d * j * t * d * t)))))
else
(bif Nat.ble x 78 then
(bif Nat.ble x 72 then
(bif Nat.ble x 69 then
(bif Nat.ble x 68 then
t * d * t * d * t * t * j * d * t * d * j
else
t * d * t * d * j * t * j * t * d * t * t * j)
else
(bif Nat.ble x 70 then
t * d * d * t * t * j * d * t * t * j * d * t * j
else
(bif Nat.ble x 71 then
d * d * d * t * j * t * d * d
else
t * d * t * d * d * d * j * t * t * d * j)))
else
(bif Nat.ble x 75 then
(bif Nat.ble x 73 then
t * d * t * j * t * t * j * d
else
(bif Nat.ble x 74 then
t * t * d * t * j * t * d * d * j * t * d * t
else
t * d * t * j * d * t * j * d))
else
(bif Nat.ble x 76 then
t * t * d * t * j * t * t * d * d * t * d
else
(bif Nat.ble x 77 then
d * d * t * t * d * t * j * t * d * t * d * t * j
else
t * d * t * j * d * t * j * d * t * j * d))))
else
(bif Nat.ble x 84 then
(bif Nat.ble x 81 then
(bif Nat.ble x 79 then
t * t * t * d * j * t * t * d
else
(bif Nat.ble x 80 then
t * t * t * j * d * t * t * d * j * t
else
t * d * t * t * d * j * t * j * d * t * t * t))
else
(bif Nat.ble x 82 then
t * d * j * t * j * t * d * t * d * j * t * t
else
(bif Nat.ble x 83 then
d * d * d * t * d * d * d * t * t
else
j * t * d * j * t * j * d * t * j * d * t * t)))
else
(bif Nat.ble x 87 then
(bif Nat.ble x 85 then
d * d * t * j * t * j * d * t * d * t * d
else
(bif Nat.ble x 86 then
d * t * t * t * d * d * j * t * d * d * j * t
else
t * d * t * j * t))
else
(bif Nat.ble x 88 then
t * d * j * t * j * t * j * d * t * t * j * d
else
(bif Nat.ble x 89 then
d * d * t * d * j * t * t * d * t * j * t * t * d
else
t * t * t * d * d * t * j * t * d * j * t)))))))
else
(bif Nat.ble x 135 then
(bif Nat.ble x 112 then
(bif Nat.ble x 101 then
(bif Nat.ble x 95 then
(bif Nat.ble x 92 then
(bif Nat.ble x 91 then
j * d * t * j * d * t * j * d * d * d * t * d * j
else
d * t * j * d * d * d * t * t * d * t * j * t * t)
else
(bif Nat.ble x 93 then
d * t * t * d * j * t * t * t * d * t * t * d
else
(bif Nat.ble x 94 then
t * j * d * t * j * t * d * j * t * d * d * d
else
d * d * t * d * d * j * t * j * d * d * d * t * d)))
else
(bif Nat.ble x 98 then
(bif Nat.ble x 96 then
d * d * t * j * t * d * t * d * t * j
else
(bif Nat.ble x 97 then
t * d * t * j * d * d * d * t * j * t * t
else
j * t * d * t * d * t * j * d * t * j * t * t))
else
(bif Nat.ble x 99 then
d * t * j * t * j * t * d * t * d * d
else
(bif Nat.ble x 100 then
d * t * j * t * d * t * t * d * t * d * j * t
else
j * d * j * t * d * t * j * d * t * d * d * j))))
else
(bif Nat.ble x 106 then
(bif Nat.ble x 103 then
(bif Nat.ble x 102 then
d * t * d * j * t * d * t * t * j * d * d * j
else
t * t * t * j * d * t * t * d * j * t * t * j * d)
else
(bif Nat.ble x 104 then
d * t * d * d * t * j * t * t * j * d * t * d
else
(bif Nat.ble x 105 then
d * d * j * t * t * j * d * t * d * j * t
else
t * d * t * j * d * t * d * j * t * d * t)))
else
(bif Nat.ble x 109 then
(bif Nat.ble x 107 then
t * t * t * d * t * d * t * j * d * t * j * d * j * t
else
(bif Nat.ble x 108 then
j * t * t * d * d * t * j * t * j * d * t * d
else
t * d * t * j * t * d * t * j * d * t * j))
else
(bif Nat.ble x 110 then
d * d * t * d * t * j * d * d * t * j * t
else
(bif Nat.ble x 111 then
j * d * d * t * d * d * j * t * d * t * j * d * t
else
t * t * j * d * t * t * j * d * t * j)))))
else
(bif Nat.ble x 123 then
(bif Nat.ble x 117 then
(bif Nat.ble x 114 then
(bif Nat.ble x 113 then
t * j * t * d * j * t * j * d * t * d * t * t
else
d * d * t * t * d * t * d * j * t * j * t * d * d)
else
(bif Nat.ble x 115 then
t * j * d * t * j * d * t * t * d * t * d
else
(bif Nat.ble x 116 then
j * d * d * t * t * t * d * j * t * d * d * d
else
t * j * t * d * j * t * j * t * d * d * j)))
else
(bif Nat.ble x 120 then
(bif Nat.ble x 118 then
t * j * d * t * d * t * t * t * j * d * t * t
else
(bif Nat.ble x 119 then
j * t * j * t * d * d * t
else
j * t * d * t * j * t * j * d * t * j))
else
(bif Nat.ble x 121 then
j * d * t * t * t
else
(bif Nat.ble x 122 then
t * d * t * d * j * t * j * t * d * j * t * d
else
t * t * t * d * d * t * d * j * t * d * j))))
else
(bif Nat.ble x 129 then
(bif Nat.ble x 126 then
(bif Nat.ble x 124 then
j * d * d * d * t * j * d * t * t
else
(bif Nat.ble x 125 then
t * d * j * t * j * d * t * j * d * t * d
else
t * j * d * d * d * t * j * d * d * t * j * t))
else
(bif Nat.ble x 127 then
t * t * j * d * t * j * t * j * d * j * t * d * t
else
(bif Nat.ble x 128 then
t * d * t * j * t * t * j * d * j * t
else
d * t * j * d * d * t * j * d * t * t * t)))
else
(bif Nat.ble x 132 then
(bif Nat.ble x 130 then
d * t * j * t * j * d * d * j * t * d * t * t
else
(bif Nat.ble x 131 then
t * d * t * d * j * t * d * j * t * d * d * d
else
j * d * t * d * j * t * d * j * t * j * t))
else
(bif Nat.ble x 133 then
t * d * j * t * j * t * d * d * j * t * d
else
(bif Nat.ble x 134 then
t * d * j * t * j * t * d * d * j * t * d * d
else
t * d * j * t * d * t * t * t * d * j * t * t * d))))))
else
(bif Nat.ble x 158 then
(bif Nat.ble x 146 then
(bif Nat.ble x 140 then
(bif Nat.ble x 137 then
(bif Nat.ble x 136 then
d * t * d * d * j * t * d * d * j * t * d * t
else
j * t * d * t * t * t * d * t)
else
(bif Nat.ble x 138 then
t * d * t * d * j * t * j * d * d * t * t * d
else
(bif Nat.ble x 139 then
d * t * j * d * d * d * t * d * d * t * t
else
t * d * t * d * t * d * j * t * d * d * j * t * d)))
else
(bif Nat.ble x 143 then
(bif Nat.ble x 141 then
d * j * t * t * d * t * d * j * t
else
(bif Nat.ble x 142 then
t * j * d * t * d * d * d * t * j * t * d * t
else
j * t * j * d * t * d * j * t * t * d * j))
else
(bif Nat.ble x 144 then
d * t * j * d * t * j * t * d * t * t
else
(bif Nat.ble x 145 then
d * d * d * d * t * d * d * j * t * d * d * d
else
d * d * t * d * d * j * t * d * d * j * t))))
else
(bif Nat.ble x 152 then
(bif Nat.ble x 149 then
(bif Nat.ble x 147 then
j * t * t * j * d * d * t * t * t
else
(bif Nat.ble x 148 then
j * t * t * d * d * t * d * j * t * t * d
else
t * j * d * d * t * j * t * d * d * t * j * t))
else
(bif Nat.ble x 150 then
j * t * d * t * d * j * t * j * d * t * d * d
else
(bif Nat.ble x 151 then
d * d * t * j * t * t * j * d * t * d * t * d
else
j * t * t * d * t * j * d * d * t * d * t * t)))
else
(bif Nat.ble x 155 then
(bif Nat.ble x 153 then
j * d * d * j * t * j * d * t * t * d * t * j
else
(bif Nat.ble x 154 then
t * t * t * d * t * d * t * d * j * t * d * d
else
t * d * j * t * j * t * j * d * t))
else
(bif Nat.ble x 156 then
t * d * j * t * j * t * j * d * t * j * d * j
else
(bif Nat.ble x 157 then
t * t * t * d * t * d * t * j * t * j * d * d * j
else
t * d * d * t * t * t * j * d * t * t * d)))))
else
(bif Nat.ble x 169 then
(bif Nat.ble x 163 then
(bif Nat.ble x 160 then
(bif Nat.ble x 159 then
d * d * j * t * d * t * d * t
else
d * t * t * d * d * j * t * j * d * t * t)
else
(bif Nat.ble x 161 then
d * t * d * d * j * t * d * t * t * d * t
else
(bif Nat.ble x 162 then
t * j * t * j * d * t * d * d * j * t * d * d * j
else
t * t * t * d * d * t * d * j * t * d * d * t * t * t)))
else
(bif Nat.ble x 166 then
(bif Nat.ble x 164 then
j * d * t * t * t * j * d * t * j * t * t
else
(bif Nat.ble x 165 then
d * t * d * j * t * t * d * d * j * t * d
else
t * j * t * j * d * t * t * d * j * t * d * d))
else
(bif Nat.ble x 167 then
t * d * t * d * t * d * j * t * d * d * t * t * j
else
(bif Nat.ble x 168 then
t * j * t * d * t * d
else
t * j * d * t * d * t * d * j * t * d * d))))
else
(bif Nat.ble x 175 then
(bif Nat.ble x 172 then
(bif Nat.ble x 170 then
j * t * d * d * j * t * j * t * d * d * d
else
(bif Nat.ble x 171 then
j * t * t * d * d * t * d * t * j * t * t
else
j * d * d * t * j * t * j * d * t * t * j))
else
(bif Nat.ble x 173 then
t * j * d * d * t * j * d * t * t * t * j * d * t
else
(bif Nat.ble x 174 then
d * t * t * t * j * d * t * t * d * d * t * d
else
t * t * t * j * d * d * t * d * t * t * t)))
else
(bif Nat.ble x 178 then
(bif Nat.ble x 176 then
t * j * t * d * t * t * d * d * j * t * d * d * t
else
(bif Nat.ble x 177 then
d * d * d * t * j * t * d * j * t * t * t
else
t * d * d * j * t * d * t * t * j * d * t * j))
else
(bif Nat.ble x 179 then
d * d * d * t * t * d * t * d * j
else
(bif Nat.ble x 180 then
t * d * t * j * d
else
t * j * d))))))))

end Sz.Cert.P160
