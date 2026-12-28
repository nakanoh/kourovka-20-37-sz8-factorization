module

public import Sz.Check

@[expose] public section
namespace Sz.Cert.P40

def left (x : ℕ) : Sz8 :=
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
d * d * t * t * j * d * d * t * j * d * d * j
else
d * d * t * t * j * d * d * t * d * d * j))))
else
(bif Nat.ble x 14 then
(bif Nat.ble x 11 then
(bif Nat.ble x 10 then
t * j * t * t * j
else
t * j * t * j)
else
(bif Nat.ble x 12 then
t
else
(bif Nat.ble x 13 then
j * t * t
else
t * j * t)))
else
(bif Nat.ble x 16 then
(bif Nat.ble x 15 then
j * t * t * t
else
t * t * t)
else
(bif Nat.ble x 17 then
j * t * j * t
else
(bif Nat.ble x 18 then
t * d * d * t * t * j * d * d * t * j * d * d * j
else
t * d * d * t * t * j * d * d * t * d * d * j)))))
else
(bif Nat.ble x 29 then
(bif Nat.ble x 24 then
(bif Nat.ble x 21 then
(bif Nat.ble x 20 then
t * t * d * d * j * t * j * t * d * j * t * j
else
d * d * j * t * j * t * d * j * t * j)
else
(bif Nat.ble x 22 then
t * t * t * d * d * j * t * j * t * d * j * t * j
else
(bif Nat.ble x 23 then
t * d * d * j * t * j * t * d * j * t * j
else
d * t * d * j * t * j * t * d * d * j * t * j * t)))
else
(bif Nat.ble x 26 then
(bif Nat.ble x 25 then
t * j * d * d * j * t * j * t * d * j * t * j
else
d * d * t * d * j * t * j * t * d * d * d * t)
else
(bif Nat.ble x 27 then
d * d * j * t * j * t * d * j * t * d * d * d
else
(bif Nat.ble x 28 then
t * d * j * t * j * d * t * j * d * t * d * t * j
else
d * j * t * d * j * t * t * d * j * t * t * d))))
else
(bif Nat.ble x 34 then
(bif Nat.ble x 31 then
(bif Nat.ble x 30 then
j * d * d * t * t * j * d * d * t * d * d * j
else
d * j * t * j * d * t * j * d * t * d * t * j)
else
(bif Nat.ble x 32 then
d * j * t * j * d * d * t * d * t * j * t * d
else
(bif Nat.ble x 33 then
j * t * d * d * j * t * j * t * d * j * t * j
else
j * d * d * j * t * j * t * d * j * t * j)))
else
(bif Nat.ble x 36 then
(bif Nat.ble x 35 then
t * t * j * d * d * j * t * j * t * d * j * t * j
else
t * t * t * j)
else
(bif Nat.ble x 37 then
t * j
else
(bif Nat.ble x 38 then
j
else
t * t * j))))))

def right (x : ℕ) : Sz8 :=
(bif Nat.ble x 363 then
(bif Nat.ble x 181 then
(bif Nat.ble x 90 then
(bif Nat.ble x 44 then
(bif Nat.ble x 21 then
(bif Nat.ble x 10 then
(bif Nat.ble x 4 then
(bif Nat.ble x 1 then
(bif Nat.ble x 0 then
j * t * d * t * t * t * j
else
d * j * t * d * t * t * t * j)
else
(bif Nat.ble x 2 then
d * j * t * t * d * t * j
else
(bif Nat.ble x 3 then
d * j * t * j * d
else
j * t * d * t * d * t * j * d)))
else
(bif Nat.ble x 7 then
(bif Nat.ble x 5 then
j * t * t * j * d * d * j * t * j * d
else
(bif Nat.ble x 6 then
j * d * t * j
else
t * j * t * j * t * d))
else
(bif Nat.ble x 8 then
d * d * j * t * t * t * d * d * t * j * d
else
(bif Nat.ble x 9 then
d * j * t * j * d * d
else
j * d * d * t * t * j))))
else
(bif Nat.ble x 15 then
(bif Nat.ble x 12 then
(bif Nat.ble x 11 then
t * d * t * d * d * j * t * t
else
d * t * j * t * j * t)
else
(bif Nat.ble x 13 then
t * t * j * d * d * t * d * d * d * t * t * j
else
(bif Nat.ble x 14 then
t * t * d * j * t * j * d * d * d
else
d * t * d * j * t * j * d * j * t * t * t)))
else
(bif Nat.ble x 18 then
(bif Nat.ble x 16 then
j * t * d * j * t * t * j
else
(bif Nat.ble x 17 then
j * t * d * d * j * t * d * t * t * t * j
else
j * t * j * t * j * d * d * d))
else
(bif Nat.ble x 19 then
t * j * t * t * d * d
else
(bif Nat.ble x 20 then
j * t * j * d * t * d * j * t * t * t * d * d
else
t * j * d * t * t * t * d * t * d)))))
else
(bif Nat.ble x 32 then
(bif Nat.ble x 26 then
(bif Nat.ble x 23 then
(bif Nat.ble x 22 then
t * t * d * d * j * t * d * j * t * t * j
else
t * t * j * d * t * j * d * t * d * t * t * t)
else
(bif Nat.ble x 24 then
t * j * t * d * j * t * d * d * t * d * j * t
else
(bif Nat.ble x 25 then
d * d * t * t * d * d
else
t * j * d * d * j * t * j * t * d * t * t * t)))
else
(bif Nat.ble x 29 then
(bif Nat.ble x 27 then
t * d * j * t * j * t * d * d * t * d
else
(bif Nat.ble x 28 then
d * t * j * t * t * d * t * t * t
else
d * d * t * t * d * d * j * t * j * d))
else
(bif Nat.ble x 30 then
d * d * t * t * d * d * j * t * j * d * d * d
else
(bif Nat.ble x 31 then
t * t * d * d * d * j * t * d * d * j * t * j
else
j * t * d * t * j * t * d * d * t * d))))
else
(bif Nat.ble x 38 then
(bif Nat.ble x 35 then
(bif Nat.ble x 33 then
j * d * t * t * d * t * d * d * j * t * t
else
(bif Nat.ble x 34 then
t * d * d * j * t * j * d * t * d * j * t
else
d * t * t * d * j * t * d * d * j * t * d * j))
else
(bif Nat.ble x 36 then
j * d * t * d * j * t * t * d * d * d * t * j
else
(bif Nat.ble x 37 then
j * d * t * d * j * t * d * d * d * j
else
j * d * t * j * t * j * d)))
else
(bif Nat.ble x 41 then
(bif Nat.ble x 39 then
d * t * t * d * j * t * d * d
else
(bif Nat.ble x 40 then
d * t * t * d * j * t * j * t * d * d * t * j
else
j * d * t * j * t * d * t * d * d * d * t * j))
else
(bif Nat.ble x 42 then
t * j * t * d * t * j * d * j * t * j * t * d
else
(bif Nat.ble x 43 then
t * d * j * t * j * d * t * t * t
else
j * d * t * d * j * t * d * t * d * j))))))
else
(bif Nat.ble x 67 then
(bif Nat.ble x 55 then
(bif Nat.ble x 49 then
(bif Nat.ble x 46 then
(bif Nat.ble x 45 then
j * d * d * d * t * j * d * t * t * d * j
else
t * t * d * t * t * d * t * j * t * t * d * d)
else
(bif Nat.ble x 47 then
t * d * d * t * j * d * t * d * t * d * t * t
else
(bif Nat.ble x 48 then
t * t * j * d * t * j * d * t * j
else
t * d * d * d * t * j * t * d * d * t * t * t)))
else
(bif Nat.ble x 52 then
(bif Nat.ble x 50 then
t * t * d * t * t * d * j * t * d
else
(bif Nat.ble x 51 then
t * t * j * d * t * j * t * j * d * d
else
d * j * t * j * d * t * j * t * t * d * d * t * d))
else
(bif Nat.ble x 53 then
j * d * t * d * j * t * j * d * j * t
else
(bif Nat.ble x 54 then
d * t * t * j * d * t
else
j * t * t * j * d * t * j * t * d * j * t * t))))
else
(bif Nat.ble x 61 then
(bif Nat.ble x 58 then
(bif Nat.ble x 56 then
j * d * d * t * j * d * d * t * d * j
else
(bif Nat.ble x 57 then
d * d * j * t * j * d * t * d * t * j * t * d
else
t * t * d * t * t * d * j * t * t * j))
else
(bif Nat.ble x 59 then
d * t * t * j * d * t * j * d * t * d * t * j * d
else
(bif Nat.ble x 60 then
d * d * t * j * d * t * t * t * d * t
else
t * t * d * t * j * t * t * d * d * d)))
else
(bif Nat.ble x 64 then
(bif Nat.ble x 62 then
t * t * d * t * t * d * j * t * d * t * d * j
else
(bif Nat.ble x 63 then
t * t * d * t * j * t * t
else
d * t * t))
else
(bif Nat.ble x 65 then
d * t * t * d
else
(bif Nat.ble x 66 then
d * t * t * d * d
else
d * t * j * t * t * d)))))
else
(bif Nat.ble x 78 then
(bif Nat.ble x 72 then
(bif Nat.ble x 69 then
(bif Nat.ble x 68 then
j * t * t * d * t * j * t * d * d * t * t
else
d * t * t * j * d * t * t * t * d * t * j)
else
(bif Nat.ble x 70 then
d * t * j * t * t * j * d * t * j * d
else
(bif Nat.ble x 71 then
d * t * t * j * d * t * t * j * d
else
d * t * j * t * t * j * d * j)))
else
(bif Nat.ble x 75 then
(bif Nat.ble x 73 then
t * d * t * d * j * t * j * d * d * d * t
else
(bif Nat.ble x 74 then
d * j * t * j * d * t * j * d
else
d * t * t * d * d * j * t * t * d * j))
else
(bif Nat.ble x 76 then
t * j * t * t * d * j * t * t * t
else
(bif Nat.ble x 77 then
d * j * t * j * t * d * t * j * d
else
d * t * t * d * d * d * j * t * t * d * t * j))))
else
(bif Nat.ble x 84 then
(bif Nat.ble x 81 then
(bif Nat.ble x 79 then
d * j * t * j * d * d * t * j * d
else
(bif Nat.ble x 80 then
d * t * t * d * d * d * j * t * t * j
else
d * j * t * j * t * j * d * j * t * j))
else
(bif Nat.ble x 82 then
d * j * t * d * j * t * t * j * d
else
(bif Nat.ble x 83 then
d * t * t * d * j * t * d * d * t * j * d
else
d * j * t * j * d * d * t * t * j * d * d)))
else
(bif Nat.ble x 87 then
(bif Nat.ble x 85 then
t * j * t * t * d * d * t * j * d
else
(bif Nat.ble x 86 then
t * j * d * d * t * t * d * j
else
t * j * d * t * d * t * t * j * d))
else
(bif Nat.ble x 88 then
t * j * t * d * d * d * j
else
(bif Nat.ble x 89 then
j * t * t * j * d * d * j
else
t * j * d * d * t * d * d * t * j)))))))
else
(bif Nat.ble x 135 then
(bif Nat.ble x 112 then
(bif Nat.ble x 101 then
(bif Nat.ble x 95 then
(bif Nat.ble x 92 then
(bif Nat.ble x 91 then
j * t * t * j * d * d * t * j
else
t * j * t * j * d * j * t * d * d * j)
else
(bif Nat.ble x 93 then
t * d * j * t * d * d * t * d * t * t * j
else
(bif Nat.ble x 94 then
t * d * d * j * t * t * d * j
else
t * d * j * t * t * d * d * t * j * d)))
else
(bif Nat.ble x 98 then
(bif Nat.ble x 96 then
t * d * d * j * t * d * t * t * j * d
else
(bif Nat.ble x 97 then
t * d * d * d * j * t * d * d * d * j
else
t * d * j * t * t * j * d))
else
(bif Nat.ble x 99 then
j * t * t
else
(bif Nat.ble x 100 then
t * t * t * j * d * d * t * d * t * j
else
t * j * t * d * d * j * t * j * d * d))))
else
(bif Nat.ble x 106 then
(bif Nat.ble x 103 then
(bif Nat.ble x 102 then
j * t * j * t * d * j * t * j
else
j * t * t * t * d * d * j * t * d * t * j)
else
(bif Nat.ble x 104 then
j * t * j * t * j * d * t * t * j * d
else
(bif Nat.ble x 105 then
t * t * t * d * j * t * d * d * t * j
else
t * j * t * j * t * d * t * j * d)))
else
(bif Nat.ble x 109 then
(bif Nat.ble x 107 then
j * d * t * j * d * t * t * j * d * t
else
(bif Nat.ble x 108 then
t * j * t * d * d * t * j * t * j * d * d * t
else
t * t * t * d * d * t * t * j * d * t * d * t * j))
else
(bif Nat.ble x 110 then
d * t * j * t * j * d * j * t * j * t * j * d
else
(bif Nat.ble x 111 then
t * d * d * t * j * t * t * d * t * t * t
else
d * j * t * d * t * j * t * d)))))
else
(bif Nat.ble x 123 then
(bif Nat.ble x 117 then
(bif Nat.ble x 114 then
(bif Nat.ble x 113 then
t * d * d * d * j * t * j * d * d * d * t * d * j
else
t * d * j * t * j * d * t * d * j * t * d * t * d)
else
(bif Nat.ble x 115 then
t * d * j * t * d * t * d * t * j * t
else
(bif Nat.ble x 116 then
d * j * t * j * t * d * d * t * j * d * t * j
else
d * j * t * d * t * t * t * d * j * t * t * j)))
else
(bif Nat.ble x 120 then
(bif Nat.ble x 118 then
j * t * j * t * d * d * j * t * j * t
else
(bif Nat.ble x 119 then
t * d * d * t * t
else
t * d * d * t * t * d))
else
(bif Nat.ble x 121 then
t * j * d * t * j * d * t * d * j * t * j * t
else
(bif Nat.ble x 122 then
t * t * d * j * t * d * j * t * j * t * j * d * j
else
t * d * d * t * t * j * d * d * t * d * d * j))))
else
(bif Nat.ble x 129 then
(bif Nat.ble x 126 then
(bif Nat.ble x 124 then
t * d * t * j * d * d * t * j * t * d * t * t
else
(bif Nat.ble x 125 then
d * t * d * t * j * t * t * j * d * t * t
else
t * d * d * t * t * d * d * j * t * t * j))
else
(bif Nat.ble x 127 then
t * j * d * t * j * d * t * d * t * t * j
else
(bif Nat.ble x 128 then
d * d * t * d * j * t * j * t * d * t * d
else
t * j * d * t * d * d)))
else
(bif Nat.ble x 132 then
(bif Nat.ble x 130 then
t * j * d * t * j * t * t * d * d * d * t * j
else
(bif Nat.ble x 131 then
t * j * d * t * d * d * j * t * d * t * j
else
t * j * d * t * j * t * t * d * d * t * j))
else
(bif Nat.ble x 133 then
t * j * d * t * j * t * d * d * t * t * j
else
(bif Nat.ble x 134 then
t * t * d * t * j * t * d * t * t * d
else
j * t * d * t * j * d * t * j * t))))))
else
(bif Nat.ble x 158 then
(bif Nat.ble x 146 then
(bif Nat.ble x 140 then
(bif Nat.ble x 137 then
(bif Nat.ble x 136 then
d * t * j * t * d * t * t * d * d * d
else
d * j * t * j * d * j * t * t * t)
else
(bif Nat.ble x 138 then
t * t * t * j * d * t * j * d * t * d * t * j * d
else
(bif Nat.ble x 139 then
t * d * d * t * d * j * t * j * t * d * d * t * d
else
d * t * t * j * d * t * t * t)))
else
(bif Nat.ble x 143 then
(bif Nat.ble x 141 then
j * t * t * d * t * j * t * d * d
else
(bif Nat.ble x 142 then
j * d * d * j * t * j * d * t * j * t * d
else
d * t * j * d * t * d * t * d * t))
else
(bif Nat.ble x 144 then
t * d * t * t * d * t * t * d * j * t
else
(bif Nat.ble x 145 then
t * d * t * j * t * t * d * t * d * t
else
t * d * d * t * t * d * d * j * t * d))))
else
(bif Nat.ble x 152 then
(bif Nat.ble x 149 then
(bif Nat.ble x 147 then
t * d * t * j * t * t * d * t * d * t * d
else
(bif Nat.ble x 148 then
d * t * t * j * d * t * t * j * d * t * j * d
else
j * d * t * j * t * d * d * d * j * t * j * t))
else
(bif Nat.ble x 150 then
t * d * t * j * t * t * j * d * t * t * j * d
else
(bif Nat.ble x 151 then
t * d * j * t * j * d * t * d * t * t * j
else
d * t * j * d * t * t * d * j * t * t)))
else
(bif Nat.ble x 155 then
(bif Nat.ble x 153 then
t * d * j * t * j * t * d * t * j
else
(bif Nat.ble x 154 then
t * d * j * t
else
t * d * j * t * j * d * d * t * d * t * j))
else
(bif Nat.ble x 156 then
d * j * t * t * t * d * t * t * t
else
(bif Nat.ble x 157 then
d * d * t * d * t * j * d * t * j * d * j * t
else
j * d * t * j * t * d * d * d * t * j * t)))))
else
(bif Nat.ble x 169 then
(bif Nat.ble x 163 then
(bif Nat.ble x 160 then
(bif Nat.ble x 159 then
j * d * t * j * d * t * j * d * t
else
d * t * d * d * d * t * d * j * t * d * d * t)
else
(bif Nat.ble x 161 then
d * t * j * t * t * j
else
(bif Nat.ble x 162 then
d * t * d * d * j * t * d * t * d * t * j
else
t * d * t * j * t * t * d * d * t)))
else
(bif Nat.ble x 166 then
(bif Nat.ble x 164 then
d * t * j * t * d * d * d * t * j
else
(bif Nat.ble x 165 then
d * t * d * d * j * t * d * t * t * t * j
else
d * t * d * j * t * j * d * j * t * j * d))
else
(bif Nat.ble x 167 then
d * t * j * t * d * t * d * t * d * d * j
else
(bif Nat.ble x 168 then
d * t * d * d * j * t * j * d * d
else
d * t * d * j * t * d * d * t * d * j))))
else
(bif Nat.ble x 175 then
(bif Nat.ble x 172 then
(bif Nat.ble x 170 then
d * t * d * j * t * j * d
else
(bif Nat.ble x 171 then
d * t * j * t * t * j * d
else
d * t * d * j * t * d * t * d * t * d * j))
else
(bif Nat.ble x 173 then
d * t * j * d * d * t * d * d * t * d * t * j
else
(bif Nat.ble x 174 then
d * j * t * t * j * d * t * j * d * d
else
d * t * d * d * j * t * j * d)))
else
(bif Nat.ble x 178 then
(bif Nat.ble x 176 then
d * t * d * j * t * t * d * t * t * d * t * j
else
(bif Nat.ble x 177 then
d * t * j * t * d * t * d * t * t * j * d
else
d * t * j * t * j * d * j * t * j))
else
(bif Nat.ble x 179 then
d * t * d * j * t * d * t * t * j * d * d
else
(bif Nat.ble x 180 then
d * t * j * t * t * d * t * j * d
else
d * t * d * j * t * j * d * d))))))))
else
(bif Nat.ble x 272 then
(bif Nat.ble x 226 then
(bif Nat.ble x 203 then
(bif Nat.ble x 192 then
(bif Nat.ble x 186 then
(bif Nat.ble x 183 then
(bif Nat.ble x 182 then
t * d * t * d * j * t * d * d * t * t * t
else
t * j * t * j * t * d * t * d * j * t * d)
else
(bif Nat.ble x 184 then
t * t * j * d * t * t * d * t * j * t * t * d
else
(bif Nat.ble x 185 then
t * t * d * t * j * t * d * d * t * t * d * j
else
t * t * d * t * j * t * d * t * d * t * t * j)))
else
(bif Nat.ble x 189 then
(bif Nat.ble x 187 then
t * t * d * j * t * t * d
else
(bif Nat.ble x 188 then
t * t * d * t * j * t * d * t * t * d * t * j * d
else
t * t * d * t * d * j * t * d * t * j))
else
(bif Nat.ble x 190 then
t * j * d * t * d * t
else
(bif Nat.ble x 191 then
t * j * d * t * d * t * j * t * d * d * t * j
else
t * t * d * j * t * t * d * j * t * j))))
else
(bif Nat.ble x 197 then
(bif Nat.ble x 194 then
(bif Nat.ble x 193 then
t * t * d * t * j * t * d * d * t * d * j
else
d * t * t * d * t * j * t * j * d * j * t * d * d)
else
(bif Nat.ble x 195 then
j * t * d * t * j * d * t * j * t * t * j * d
else
(bif Nat.ble x 196 then
d * t * d * d * j * t * j * d * d * t * t * j
else
d * d * t * d * j * t * d * d * j * t * t)))
else
(bif Nat.ble x 200 then
(bif Nat.ble x 198 then
d * t * d * d * j * t * j * d * t * j * d
else
(bif Nat.ble x 199 then
j * d * t * j * t * t * d * d * t * d
else
d * t * d * d * j * t * j * d * d * t * j * d))
else
(bif Nat.ble x 201 then
t * d * j * t * t * d * t * j * t * t
else
(bif Nat.ble x 202 then
d * t * t * t * j * d * d * t * d * j * t * j
else
d * t * t * d * d * j * t * d * t * d * t * t)))))
else
(bif Nat.ble x 214 then
(bif Nat.ble x 208 then
(bif Nat.ble x 205 then
(bif Nat.ble x 204 then
d * t * d * j * t * j * d * t * j * d
else
d * t * d * j * t * d * j * t * d * j)
else
(bif Nat.ble x 206 then
t * d * d * d * t * j * t * d * j
else
(bif Nat.ble x 207 then
t * t * d * d * t * j * t * j * d * d * d * t * t
else
t * j * d * j * t * j * d * t * d * t * j * t)))
else
(bif Nat.ble x 211 then
(bif Nat.ble x 209 then
t * d * j * t * t * d * t * t * d * d
else
(bif Nat.ble x 210 then
t * t * t * d * d * t * j * t * d * t * t * d * t
else
t * d * j * t * t * d * j * t * d * d))
else
(bif Nat.ble x 212 then
d * t * d * t * t * j * d * t * d * t * j * d
else
(bif Nat.ble x 213 then
t * t * j * d * d * t * j * d * t * d * t * d
else
d * t * d * j * t * j * d * j))))
else
(bif Nat.ble x 220 then
(bif Nat.ble x 217 then
(bif Nat.ble x 215 then
d * t * j * d * d * t * d
else
(bif Nat.ble x 216 then
t * d * t * j * d * j * t * j * t * d * d * d * d
else
d * t * d * t * t * j * d * t * d))
else
(bif Nat.ble x 218 then
d * j * t * j * t * d * d * t * j * d * t
else
(bif Nat.ble x 219 then
j * d * j * t * j * d * t * j * t * j * d * d * j
else
t * j * t * d * t * d * t * d * j * t * j)))
else
(bif Nat.ble x 223 then
(bif Nat.ble x 221 then
t * j * t * d * t * d * t * d * d
else
(bif Nat.ble x 222 then
t * t * d * j * t * t * d * j * t * d * d * t
else
d * t * d * t * t * j * d * t * j * d * d * j))
else
(bif Nat.ble x 224 then
t * t * t * j * d * t * j * d * t * d
else
(bif Nat.ble x 225 then
t * d * t * j * d * t * j * t * d
else
d * t * t * t * d * j * t * j * d * j))))))
else
(bif Nat.ble x 249 then
(bif Nat.ble x 237 then
(bif Nat.ble x 231 then
(bif Nat.ble x 228 then
(bif Nat.ble x 227 then
t * j * t * d * t * d * t * d * j * t * d * j
else
d * t * j * t * j * d * t * j * t * d * d * t)
else
(bif Nat.ble x 229 then
t * j * t * d * j * t * j * d * d * d * t * t
else
(bif Nat.ble x 230 then
d * t * d * d * d * t * t * d * d
else
j * d * t * d * t * t * j * d * t * d * t * j)))
else
(bif Nat.ble x 234 then
(bif Nat.ble x 232 then
t * t * d * t * t * t * d * t * j * t * t * d * d
else
(bif Nat.ble x 233 then
d * d * d * d * t * j * d * d * d * t * d * d * t
else
t * d * t * j * d * t * t * d * d * d))
else
(bif Nat.ble x 235 then
t * d * t * t * d * j * t * t * t * d * t * t
else
(bif Nat.ble x 236 then
t * j * t * d * d * d * j * t * j * t * d * d
else
t * t * d * d * t * j * t * t * d * t * t))))
else
(bif Nat.ble x 243 then
(bif Nat.ble x 240 then
(bif Nat.ble x 238 then
d * d * d * d * t * j * d * d * t * t * d
else
(bif Nat.ble x 239 then
d * d * d * t * j * t * d * t * j * t * j * d
else
d * t * d * t * j * d * d * d * t * t * d * t))
else
(bif Nat.ble x 241 then
d * d * d * j * t * j * d * t * d * j * t * d * d
else
(bif Nat.ble x 242 then
t * d * t * t * d * d * t * j * t * d * d
else
j * d * t * j * d * d * t * j * d * d * j * t)))
else
(bif Nat.ble x 246 then
(bif Nat.ble x 244 then
d * d * t * j * t * d * j * t
else
(bif Nat.ble x 245 then
d * t * j * t
else
t * j * t * j * d * t * t * d * j * t * t))
else
(bif Nat.ble x 247 then
d * t * t * t * j * d * t * d * t * t * t * j * d
else
(bif Nat.ble x 248 then
t * t * d * d * t * j * t * d * t * t * d
else
t * d * t * j * t * d * t * j * t * d * d)))))
else
(bif Nat.ble x 260 then
(bif Nat.ble x 254 then
(bif Nat.ble x 251 then
(bif Nat.ble x 250 then
t * t * d * t * j * d * d * d * t * d
else
d * j * t * j * t * d)
else
(bif Nat.ble x 252 then
d * d * t * d * d * t * j * t * t * j
else
(bif Nat.ble x 253 then
t * j * d * d * t * d * j * t * j * d * t
else
d * t * t * t * d * d * j * t * j * d)))
else
(bif Nat.ble x 257 then
(bif Nat.ble x 255 then
d * t * t * t * j * d * t * j * d * d * d
else
(bif Nat.ble x 256 then
d * t * t * t * j * d * t * j * d
else
d * j * t * t * t * d * j * t * d * d * t * j))
else
(bif Nat.ble x 258 then
d * j * t * j * t
else
(bif Nat.ble x 259 then
j * d * t * t * d * d * t * j * t * t
else
j * t * d * d * j * t * d * d * j * t * j * t))))
else
(bif Nat.ble x 266 then
(bif Nat.ble x 263 then
(bif Nat.ble x 261 then
d * d * d * t * j * d * t * d * d * d * j
else
(bif Nat.ble x 262 then
d * d * t * t * t * d * d * j * t * d * d * t
else
t * d * t * t * j * d * d * t * d * t * t))
else
(bif Nat.ble x 264 then
d * t * d * t * d * j * t * t * d * t * d
else
(bif Nat.ble x 265 then
t * d * t * d * d * j * t * d * t * j * t * j * t
else
d * j * t * t * d * j * t * j * d * d * j)))
else
(bif Nat.ble x 269 then
(bif Nat.ble x 267 then
d * d * d * t * j * t * d * t * j
else
(bif Nat.ble x 268 then
d * d * t * d * t * j * t * t * d * d * t * d
else
d * d * t * d * t * j * t * d * d * j * t * d * t))
else
(bif Nat.ble x 270 then
t * j * t * d * t * j * d * t * j * d * j
else
(bif Nat.ble x 271 then
d * d * d * t * d * j * t * j * d
else
t * j * t * j * d * t * j * d * t * j * t * t)))))))
else
(bif Nat.ble x 317 then
(bif Nat.ble x 294 then
(bif Nat.ble x 283 then
(bif Nat.ble x 277 then
(bif Nat.ble x 274 then
(bif Nat.ble x 273 then
d * d * t * t * d * j * t * t * t
else
d * t * d * j * t * j * d * d * t * t * t)
else
(bif Nat.ble x 275 then
t * j * d * d * t * j * t * j * d * t * t
else
(bif Nat.ble x 276 then
t * d * t * d * j * t * j * d * t * d * t * j
else
d * t * t * d * j * t * d * t * j * d * t * d)))
else
(bif Nat.ble x 280 then
(bif Nat.ble x 278 then
d * j * t * t * d * d * j * t * d * t * d
else
(bif Nat.ble x 279 then
t * d * t * d * j * t * d * j * t * j * d
else
t * t * d * d * d * t * d * d))
else
(bif Nat.ble x 281 then
j * d * j * t * d * j * t * t * d * d * t * t
else
(bif Nat.ble x 282 then
j * t * j * t * j * d * t
else
t * j * d * d * j * t * j * t * d * d * t))))
else
(bif Nat.ble x 288 then
(bif Nat.ble x 285 then
(bif Nat.ble x 284 then
d * t * t * d * d * t * d * d * j * t * d * d
else
t * t * d * j * t * t * d * j * t * j * t * j * d)
else
(bif Nat.ble x 286 then
j * d * t * j * t * j * d * d * t * t * t
else
(bif Nat.ble x 287 then
t * d * j * t * t * j * d * t * j * d
else
t * d * t * j * d * d * t * d * d * j)))
else
(bif Nat.ble x 291 then
(bif Nat.ble x 289 then
d * j * t * d * d * j * t * t * d * j * t
else
(bif Nat.ble x 290 then
t * d * t * j * t * d * t * t * d * t * j
else
j * d * t * d * t * j * d * t * d * j))
else
(bif Nat.ble x 292 then
t * d * t * d * d * d * j * t * d * d * d * j
else
(bif Nat.ble x 293 then
t * d * t * j * t * t * d * d * t * t * j * d
else
t * d * d * j * t * t * j * d * d * t * d * d)))))
else
(bif Nat.ble x 305 then
(bif Nat.ble x 299 then
(bif Nat.ble x 296 then
(bif Nat.ble x 295 then
t * d * t * d * j * t * d * j
else
t * d * j * t * t * d * d)
else
(bif Nat.ble x 297 then
t * d * t * d * j * t * t * j
else
(bif Nat.ble x 298 then
d * d * d * j * t * j * t * d
else
t * d * t * j * d * d * t * t * j * d)))
else
(bif Nat.ble x 302 then
(bif Nat.ble x 300 then
t * d * t * j * d * t * t * t * j
else
(bif Nat.ble x 301 then
t * t * t * d * t * d * j * t * d * t * t * t * j
else
t * t * t * d * t * j * d * j))
else
(bif Nat.ble x 303 then
j * d * d * t * d * j * t * d * d * t
else
(bif Nat.ble x 304 then
d * j * t * j * d * t * t * j * d * j
else
j * d * t * d * d * j * t * j * d * d * j))))
else
(bif Nat.ble x 311 then
(bif Nat.ble x 308 then
(bif Nat.ble x 306 then
d * t * j * t * j * d * t * t * t
else
(bif Nat.ble x 307 then
t * j * t * d * d * t * j * d * t * d * t * d * t
else
t * d * t * j * d * t * j * d * t * j))
else
(bif Nat.ble x 309 then
d * j * t * d * t * t * d * j * t * t * j
else
(bif Nat.ble x 310 then
t * t * t * d * t * j * t * j * d * d * d * t * j
else
d * j * t * d * j * t)))
else
(bif Nat.ble x 314 then
(bif Nat.ble x 312 then
d * t * j * t * d * t * j * t * j * d * t * j
else
(bif Nat.ble x 313 then
t * d * j * t * j * t * d * d * j * t * t * j
else
t * d * t * j * t * d * d * j * t * j * d * d))
else
(bif Nat.ble x 315 then
t * d * t * t * t * d * d * j * t * d * t * j
else
(bif Nat.ble x 316 then
t * t * d * d * t * j * t * d * d * d * t * j * t
else
t * d * j * t * j * t * d * d * d))))))
else
(bif Nat.ble x 340 then
(bif Nat.ble x 328 then
(bif Nat.ble x 322 then
(bif Nat.ble x 319 then
(bif Nat.ble x 318 then
t * j * t * j * d * t * t * j * d * t * d
else
t * d * j * t * j * t * d * d * d * d)
else
(bif Nat.ble x 320 then
t * d * t * t * t * j * d * d * t * t * j
else
(bif Nat.ble x 321 then
t * j * d * t * j * t * t * d * d * j * t
else
t * d * t * t * j * d * t * j * d * t * j * d * t)))
else
(bif Nat.ble x 325 then
(bif Nat.ble x 323 then
d * d * t * t * j * d * t * d * d * d * t * t
else
(bif Nat.ble x 324 then
j * t * t * d * t * j * t * d * d * t * j
else
j * t * d * d * d * t * j * t * d * d * d * d))
else
(bif Nat.ble x 326 then
t * d * d * t * t * j * d * t * t * t
else
(bif Nat.ble x 327 then
t * d * j * t * j * t * d * t * t * d * j * t * t
else
t * j * d * d * t * j * t * d * j * t * t * d))))
else
(bif Nat.ble x 334 then
(bif Nat.ble x 331 then
(bif Nat.ble x 329 then
j * t * j * d * t * t * d * j * t * j * d * j * t
else
(bif Nat.ble x 330 then
t * d * j * t * t * d * j * t * t * t
else
d * t * j * d * t * t * d * j * t * d * d * j))
else
(bif Nat.ble x 332 then
d * j * t * d * j * t * j * d * t * d * j * t
else
(bif Nat.ble x 333 then
d * t * t * j * d * t * j * t * j * d * t
else
j * t * t * d * t * j * t * d * d * t * j * d)))
else
(bif Nat.ble x 337 then
(bif Nat.ble x 335 then
t * d * t * j * d * d * t
else
(bif Nat.ble x 336 then
d * d * d * t * d * d * j * t * d * d * d * d
else
d * j * t * j * t * j * d * t * t * t))
else
(bif Nat.ble x 338 then
j * d * t * j * d * d * t * t
else
(bif Nat.ble x 339 then
t * j * d * t * d * j * t * j * d * d * j
else
j * t * d * t * d * j * t * t * d * d)))))
else
(bif Nat.ble x 351 then
(bif Nat.ble x 345 then
(bif Nat.ble x 342 then
(bif Nat.ble x 341 then
t * j * d * t * d * j * t * j * d * t * j
else
t * d * t * d * j * t * d * t * d * j * t * j * t)
else
(bif Nat.ble x 343 then
d * t * t * d * d * t
else
(bif Nat.ble x 344 then
t * d * t * t * j * d * t * d * t * j * d * t * d
else
t * t * t * d * t * t * t * d * j * t * d)))
else
(bif Nat.ble x 348 then
(bif Nat.ble x 346 then
j * t * d * t * d * j * t * t * j * d * j
else
(bif Nat.ble x 347 then
d * d * t * d * j * t * j * t * d * j * t * d * d
else
j * t * d * t * d * t * j * d * t * j * d))
else
(bif Nat.ble x 349 then
j * t * j * t * d * t * j * d * d * d * t * d * j
else
(bif Nat.ble x 350 then
j * t * d * t * d * t * j * t * t * j
else
d * d * t * d * t * j * d * t * t * t))))
else
(bif Nat.ble x 357 then
(bif Nat.ble x 354 then
(bif Nat.ble x 352 then
t * d * t * j * t * d * t * d * j * t * d * t * d
else
(bif Nat.ble x 353 then
d * t * j * d * j * t * j * t * d * d * d
else
d * d * t * j * d * t * d * t * j * d))
else
(bif Nat.ble x 355 then
t * d * t * d * j * t * t * d * j * t * t * d
else
(bif Nat.ble x 356 then
d * d * t * d * d
else
d * t * d * j * t * j * d * t * t * d * d * d)))
else
(bif Nat.ble x 360 then
(bif Nat.ble x 358 then
t * j * d * t * d * j * t * d * d * d * j * t
else
(bif Nat.ble x 359 then
d * j * t * d * j * t * t * d * d * t
else
d * j * t * d * j * t * j * d * t * t * t))
else
(bif Nat.ble x 361 then
d * d * t * d * j * t * t * d * d * d * j
else
(bif Nat.ble x 362 then
j * t * t * d * j * t * d * d
else
d * t * t * d * d * j * t * d * j * t * j * t)))))))))
else
(bif Nat.ble x 545 then
(bif Nat.ble x 454 then
(bif Nat.ble x 408 then
(bif Nat.ble x 385 then
(bif Nat.ble x 374 then
(bif Nat.ble x 368 then
(bif Nat.ble x 365 then
(bif Nat.ble x 364 then
d * t * j * t * d * t * d * t
else
d * d * j * t * j * t * d * t * t * d * t * d)
else
(bif Nat.ble x 366 then
t * d * d * j * t * d * t
else
(bif Nat.ble x 367 then
t * d * d * j * t * d * j * t * t * d * d
else
t * t * d * d * t * j * t * t * d * t * t * t * j * d)))
else
(bif Nat.ble x 371 then
(bif Nat.ble x 369 then
t * t * d * d * t * j * d * j
else
(bif Nat.ble x 370 then
t * j * d * t * j * t * j * d * t * t * t * j * d
else
t * j * d * t * j * t * j * d * t * t * d * j))
else
(bif Nat.ble x 372 then
j * t * j * t * d * j * t * j * t * j * d
else
(bif Nat.ble x 373 then
t * t * d * d * t * j * t * t * d * d * j
else
d * d * d * t * j * d * d * t * j * d * d * j * t))))
else
(bif Nat.ble x 379 then
(bif Nat.ble x 376 then
(bif Nat.ble x 375 then
t * j * d * t * j * t * d * d * d
else
j * d * t * t * j * d * d * t * t * d * t * j * t)
else
(bif Nat.ble x 377 then
j * t * d * d * d * j * t * j * t * d * j
else
(bif Nat.ble x 378 then
d * j * t * j * d * t * j * d * t * d
else
d * t * t * d * t * d * d * j * t * d)))
else
(bif Nat.ble x 382 then
(bif Nat.ble x 380 then
d * j * t * j * t * j * d * t * d * t * d
else
(bif Nat.ble x 381 then
d * t * d * j * t * t * d * j * t * j * d * j
else
t * t * d * d * t * j * t * d))
else
(bif Nat.ble x 383 then
t * j * t * j * d * j * t * j * t * j * d * t
else
(bif Nat.ble x 384 then
t * d * d * j * t * d * t * t * d * j * t * d * d
else
d * d * d * t * j * d * t * t * d * t * d)))))
else
(bif Nat.ble x 396 then
(bif Nat.ble x 390 then
(bif Nat.ble x 387 then
(bif Nat.ble x 386 then
d * t * d * t * t * t * d * d * j * t * d * t
else
j * t * d * d * d * t * t * d * d)
else
(bif Nat.ble x 388 then
t * d * d * d * j * t * t * d * t * j * t * j
else
(bif Nat.ble x 389 then
t * d * j * t * d * d * t * d * j * t * d
else
t * t * d * j * t * d * d * j * t * t * j * d * j)))
else
(bif Nat.ble x 393 then
(bif Nat.ble x 391 then
d * t * d * t * j * t * d * j * t * t * t
else
(bif Nat.ble x 392 then
d * d * t * t * t * d * j * t * t * d * d * j
else
t * j * d * d * d * t * j * d * t * t))
else
(bif Nat.ble x 394 then
t * t * t * d * d * j * t * d * t * t * d * j * t
else
(bif Nat.ble x 395 then
t * j * d * j * t * j * d * t * j * t * j * d * d
else
j * d * j * t * d * j * t * t * d * d))))
else
(bif Nat.ble x 402 then
(bif Nat.ble x 399 then
(bif Nat.ble x 397 then
t * d * t * j * d * t * d * t * d * j * t
else
(bif Nat.ble x 398 then
d * d * t * t * t
else
t * d * t * j * d * t * d * t * d * j * t * d))
else
(bif Nat.ble x 400 then
d * t * d * t * j * t * d * t * j * t * d
else
(bif Nat.ble x 401 then
d * d * j * t * j * t * d * j * t * d * j
else
d * d * j * t * t * t * d * d)))
else
(bif Nat.ble x 405 then
(bif Nat.ble x 403 then
d * t * t * d * j * t * t * t
else
(bif Nat.ble x 404 then
t * d * d * d * t * j * t * d * d * t * d
else
t * j * t * j * d * t * j * d * t * j * t * d * t))
else
(bif Nat.ble x 406 then
d * d * j * t * d * j * t * j * t * d * t * t
else
(bif Nat.ble x 407 then
t * t * t * j * d * t * t * j * d * d * t * t * j
else
j * t * t * j * d * t * t * t))))))
else
(bif Nat.ble x 431 then
(bif Nat.ble x 419 then
(bif Nat.ble x 413 then
(bif Nat.ble x 410 then
(bif Nat.ble x 409 then
d * t * t * d * t * j * t * d * j * t * t * d * j
else
d * t * t * d * j * t * t * t * d)
else
(bif Nat.ble x 411 then
t * d * d * j * t * t * d * j * t * d * t
else
(bif Nat.ble x 412 then
t * t * t * j * d * t * t * d * d * d
else
d * t * t * d * t * d * j * t * j * t * d * j)))
else
(bif Nat.ble x 416 then
(bif Nat.ble x 414 then
t * d * t * t * d * j * t * d * t * t * d * j * t
else
(bif Nat.ble x 415 then
t * j * d * j * t * j * d * t * d * d * d * j
else
j * d * t * d * d * d * j * t * j * t * d))
else
(bif Nat.ble x 417 then
t * j * d * j * t * j * d * j
else
(bif Nat.ble x 418 then
j * t * d * t * j * t * d * t * j * d * j
else
t * j * d * t * t * j * d * d * t * d * j))))
else
(bif Nat.ble x 425 then
(bif Nat.ble x 422 then
(bif Nat.ble x 420 then
t * d * d * t * j * d * t * j * t * d * d * t
else
(bif Nat.ble x 421 then
d * d * d * t * d * j * t * d * d * t * d
else
j * t * d * t * t * j * d * d * t * j))
else
(bif Nat.ble x 423 then
t * d * t * t * d * j * t * d * j * t * t
else
(bif Nat.ble x 424 then
d * t * j * t * d * d * d * j * t * t * t * d
else
d * t * t * d * j * t * t * d * j * t * j * t * d)))
else
(bif Nat.ble x 428 then
(bif Nat.ble x 426 then
j * d * d * t * j * t * d * d * j * t * d * d
else
(bif Nat.ble x 427 then
j * t * d * t * t * d * j * t * j
else
t * t * d * t * t * d * t * d))
else
(bif Nat.ble x 429 then
d * t * j * d * t * j * d * t * d
else
(bif Nat.ble x 430 then
d * t * d * t * j * d * t * j * t * t
else
t * j * d * t * d * j * t * j * t * d * d * d * j * t)))))
else
(bif Nat.ble x 442 then
(bif Nat.ble x 436 then
(bif Nat.ble x 433 then
(bif Nat.ble x 432 then
t * d * d * t * j * t * j * d * d * t * d * j * t
else
t * t * d * t * j * t * t * d * t)
else
(bif Nat.ble x 434 then
d * t * t * d * t * j * t * j
else
(bif Nat.ble x 435 then
d * j * t * d * j * t * t * d * j * t * j * t
else
d * t * t * d * t * j * t * d * t * j)))
else
(bif Nat.ble x 439 then
(bif Nat.ble x 437 then
d * t * t * d * t * j * t * j * d
else
(bif Nat.ble x 438 then
d * d * t * d * t * j * t * j * t * d * t * t * t
else
j * t * t * d * t * j * t * d * t * t * d * t))
else
(bif Nat.ble x 440 then
j * t * j * d * t * j * t * t * d * d * d * d
else
(bif Nat.ble x 441 then
d * d * t * j * d * t * d * t * j * t * j * t
else
d * t * t * d * t * d * d))))
else
(bif Nat.ble x 448 then
(bif Nat.ble x 445 then
(bif Nat.ble x 443 then
t * d * j * t * j * d * t * d * j * t * d
else
(bif Nat.ble x 444 then
d * d * t * j * d * t * d * d * j * t * d * j
else
j * t * j * d * j * t * j * t * j * d * d))
else
(bif Nat.ble x 446 then
d * d * t * j * d * t * d
else
(bif Nat.ble x 447 then
j * d * d * t * d * d * j * t * j * d * j
else
j * d * j * t * d * d * j * t * d * t * j * d)))
else
(bif Nat.ble x 451 then
(bif Nat.ble x 449 then
t * d * t * t * d * t * j * t
else
(bif Nat.ble x 450 then
t * j * d * t * j * t * j * d * t * d * d
else
j * t * t * j * d * d * t * d * d * d))
else
(bif Nat.ble x 452 then
j * t * t * j * d * d * t * j * t * j * d
else
(bif Nat.ble x 453 then
j * d * j * t * j * d * d * t * t * j
else
d * t * j * t * t * j * d * d * t * t * t)))))))
else
(bif Nat.ble x 499 then
(bif Nat.ble x 476 then
(bif Nat.ble x 465 then
(bif Nat.ble x 459 then
(bif Nat.ble x 456 then
(bif Nat.ble x 455 then
d * t * d * d * t * t * d * j * t * d * d * t
else
t * j * t * j * d * t * j * t * d * t * d)
else
(bif Nat.ble x 457 then
j * d * t * t * j * d * t * j * d * j * t * j
else
(bif Nat.ble x 458 then
t * d * j * t * j * d * d * t * j * t * j * d * d
else
t * j * t * t * j * d * d * t * d * d * t)))
else
(bif Nat.ble x 462 then
(bif Nat.ble x 460 then
t * t * j * d * t * j * t * t * d * d
else
(bif Nat.ble x 461 then
t * t * j * d * t * t * j * d * t * t * j * d * d
else
d * j * t * j * d * d * t * t * t * d))
else
(bif Nat.ble x 463 then
t * j * t * d * t * j * t * d * t * d * j * t * j
else
(bif Nat.ble x 464 then
d * t * d * j * t * t * d * t * d * t * t
else
j * t * j * d * d * t * j * t * j * d * t))))
else
(bif Nat.ble x 470 then
(bif Nat.ble x 467 then
(bif Nat.ble x 466 then
j * t * d * t * j * d * d * d * t * d * d
else
d * t * d * t * j * d * t * j * d * t * t)
else
(bif Nat.ble x 468 then
t * d * j * t * j * d * t * j * d * t * j * t * t
else
(bif Nat.ble x 469 then
t * d * t * d * t * j * t * t * j * d * d * t * d
else
t * j * t * d * t * t * j * d * j)))
else
(bif Nat.ble x 473 then
(bif Nat.ble x 471 then
d * d * t * j * d * d * t * j * t * t
else
(bif Nat.ble x 472 then
t * d * t * j * d * t * j * d * t * j * t * j * d
else
j * d * t * t * t * j * d * t * j * d * t))
else
(bif Nat.ble x 474 then
t * t * d * d * j * t * j * t * d * d * j * t
else
(bif Nat.ble x 475 then
d * t * d * t * d * j * t * t * d * j * t * t * j
else
d * t * d * t * d * j * t * t * d * d)))))
else
(bif Nat.ble x 487 then
(bif Nat.ble x 481 then
(bif Nat.ble x 478 then
(bif Nat.ble x 477 then
d * d * d * j * t * t * j * d * t * t
else
t * d * j * t * d * t * t * t * d * j * t * d)
else
(bif Nat.ble x 479 then
j * t * d * t * j * t * d
else
(bif Nat.ble x 480 then
d * t * t * d * j * t * d * t
else
d * d * t * j * d * d * t * j * t * d * d)))
else
(bif Nat.ble x 484 then
(bif Nat.ble x 482 then
t * d * t * t * d * t * j * t * t * j * d
else
(bif Nat.ble x 483 then
t * t * d * t * j * t * d * t * d * d * d * d
else
j * t * d * t * j * t * j * d * d * t * t * j))
else
(bif Nat.ble x 485 then
t * j * t * d * t * d * t * d * j * t * t * t
else
(bif Nat.ble x 486 then
d * d * d * j * t * j * d * d * t * j * d * t
else
j * d * t * t * d * d * t * j * t))))
else
(bif Nat.ble x 493 then
(bif Nat.ble x 490 then
(bif Nat.ble x 488 then
j * t * t * d * t * j * t * d * j * t * t * t
else
(bif Nat.ble x 489 then
d * d * d * d * t * j * t * d * t * j * t
else
j * t * t * d * d * t * j * t * t * d * t))
else
(bif Nat.ble x 491 then
t * t * j * d * t * t * d * j * t * j * t
else
(bif Nat.ble x 492 then
j * d * t * j * t * j * d * t * j * d
else
j * d * t * t * t * j * d * t * t * j)))
else
(bif Nat.ble x 496 then
(bif Nat.ble x 494 then
j * d * t * t * t * j * d * t * d * j
else
(bif Nat.ble x 495 then
t * d * d * t * j * t * j * d * j * t * j
else
t * d * d * t * j * t * t * j))
else
(bif Nat.ble x 497 then
t * d * d * t * d * j * t * d * d * d * j
else
(bif Nat.ble x 498 then
j * d * t * j * t * j * d * d * t * t * j * d * d
else
t * d * d * j * t * t * d * j * t * j * d))))))
else
(bif Nat.ble x 522 then
(bif Nat.ble x 510 then
(bif Nat.ble x 504 then
(bif Nat.ble x 501 then
(bif Nat.ble x 500 then
j * d * t * j * t * j * d * j
else
d * d * t * t * t * j * d * t * t * d * d * t)
else
(bif Nat.ble x 502 then
j * d * t * j * d * d * t * d * d * t * d * t
else
(bif Nat.ble x 503 then
j * t * d * t * j * t * d * d * j * t * d * d
else
t * t * j * d * t * j * t * j * d * d * t * j * d)))
else
(bif Nat.ble x 507 then
(bif Nat.ble x 505 then
j * t * t * d * d * t * d * d * j * t * d * d
else
(bif Nat.ble x 506 then
t * t * d * d * j * t * d * t * d
else
j * t * t * d * t * d * j * t * t * t * d * d * t))
else
(bif Nat.ble x 508 then
d * t * t * j * d * t * j * d * t * t * t
else
(bif Nat.ble x 509 then
t * d * t * j * t * d * t * d * j * t * t * d
else
t * t * d * d * j * t * d * t * j * d * t * d * j))))
else
(bif Nat.ble x 516 then
(bif Nat.ble x 513 then
(bif Nat.ble x 511 then
t * d * t * j * t * t * j * d * t
else
(bif Nat.ble x 512 then
d * d * j * t * d * t * t * j * d * d * t * d
else
t * t * t * d * d * t * j * t * j * d * j))
else
(bif Nat.ble x 514 then
d * t * j * t * j * d * d * t * t * j * d * d * j
else
(bif Nat.ble x 515 then
t * j * d * t * j * t * j * d * t * t
else
t * t * d * d * t * j * t * j * d * t * d * t * t)))
else
(bif Nat.ble x 519 then
(bif Nat.ble x 517 then
t * t * t * j * d * d * t * d * t * j * t * j * d
else
(bif Nat.ble x 518 then
t * d * t * d * j * t * t * d * t * j * t * t
else
t * d * j * t * j * t * d * d * d * j * t * t * t))
else
(bif Nat.ble x 520 then
d * t * d * d * d * t * j * t * d * t * d * t
else
(bif Nat.ble x 521 then
t * t * t * d * d * t * j * t * j * d * d * j
else
j * t * t * t * d * t * j * t * d * d * t)))))
else
(bif Nat.ble x 533 then
(bif Nat.ble x 527 then
(bif Nat.ble x 524 then
(bif Nat.ble x 523 then
t * t * d * t * t * j * d * d * t * t
else
t * t * j * d * j * t * j * d * t * j * t * j)
else
(bif Nat.ble x 525 then
d * t * j * t * t * d * t * t * t * d * t
else
(bif Nat.ble x 526 then
j * t * d * d * t * j * d * t * t * t * d
else
t * d * t * d * j * t * d * j * t * d * d * d * d)))
else
(bif Nat.ble x 530 then
(bif Nat.ble x 528 then
j * t * t * d * d * t * j * t * d * d * j * t * t
else
(bif Nat.ble x 529 then
j * d * j * t * d * d * j * t * d
else
d * d * d * t * d * j * t * j * d * j * t))
else
(bif Nat.ble x 531 then
t * t * j * d * d * j * t * j * t * j * d * j * t
else
(bif Nat.ble x 532 then
t * j * d * t * d * j * t * t * t
else
d * d * t * t * t * j * d * t * t * t))))
else
(bif Nat.ble x 539 then
(bif Nat.ble x 536 then
(bif Nat.ble x 534 then
t * d * d * j * t * t * j * d * j * t
else
(bif Nat.ble x 535 then
t * d * d * t * d * t * j * t * d * t * j * d
else
t * d * d * t * d * t * j * d * t * d * t * j))
else
(bif Nat.ble x 537 then
j * t * j * t * d * d * t * j * t * t * d
else
(bif Nat.ble x 538 then
d * d * d * t * j * t * t * d * j * t * t
else
t * d * t * j * t * d * t * d * t * j * t * t)))
else
(bif Nat.ble x 542 then
(bif Nat.ble x 540 then
t * t * t * d * t * j * d * d * t * t * t
else
(bif Nat.ble x 541 then
t * t * d * d * j * t * t * d * j * t
else
t * j * d * d * t * j * t * d * d * d * d))
else
(bif Nat.ble x 543 then
t * j * d * d * t * t * t * d
else
(bif Nat.ble x 544 then
j * t * d * t * t * d * d * j * t * d * d * t
else
d * t * j * d * t * t * t * d * d * t * d))))))))
else
(bif Nat.ble x 636 then
(bif Nat.ble x 590 then
(bif Nat.ble x 567 then
(bif Nat.ble x 556 then
(bif Nat.ble x 550 then
(bif Nat.ble x 547 then
(bif Nat.ble x 546 then
d * t * j * t * j * d * d * t * d * j * t * j
else
t * d * d * d * t * j * t * t * d * d * t * d)
else
(bif Nat.ble x 548 then
t * j * t * d * d * j * t * j * t * j * d * j
else
(bif Nat.ble x 549 then
t * d * t * t * d * j * t * d * t * d * t
else
t * d * t * t * d * j * t * d * t * d * t * d)))
else
(bif Nat.ble x 553 then
(bif Nat.ble x 551 then
t * d * t * j * t * j * d * d * t * d * j * t * t
else
(bif Nat.ble x 552 then
d * d * t * j * t * t * d * d * t * d
else
d * t * t * t * d * t))
else
(bif Nat.ble x 554 then
t * t * d * t * j * t * d * j * t * t * d * j * t
else
(bif Nat.ble x 555 then
t * d * d * t * d * t * j * t * j * d * d * j
else
d * t * j * t * t * d * t * d * d * j * t))))
else
(bif Nat.ble x 561 then
(bif Nat.ble x 558 then
(bif Nat.ble x 557 then
d * t * j * t * t * d * t * d * d * j * t * d
else
t * d * d * t * d * t * j * t * d)
else
(bif Nat.ble x 559 then
d * t * j * d * t * d * t * j * t * t
else
(bif Nat.ble x 560 then
d * t * d * d * j * t * d * t * j * t * d
else
j * t * j * d * d * t * t * d * d * d * d)))
else
(bif Nat.ble x 564 then
(bif Nat.ble x 562 then
t * t * d * d * t * d * t * j * t * d * t * d
else
(bif Nat.ble x 563 then
t * t * d * d * t * j * t * t * d * d * t * d * d
else
t * d * d * d * d * t * d * d * d * t))
else
(bif Nat.ble x 565 then
j * d * d * t * j * d * t * j * t * d * t * j * t
else
(bif Nat.ble x 566 then
t * j * t * d * j * t * d * t
else
d * t * t * j * d * t * j * d * t * d)))))
else
(bif Nat.ble x 578 then
(bif Nat.ble x 572 then
(bif Nat.ble x 569 then
(bif Nat.ble x 568 then
t * t * d * t * t * t * d * j * t * t
else
j * t * j * d * t * d * j * t * d * d * t * j)
else
(bif Nat.ble x 570 then
t * t * t * d * d * j * t * d * t * d * t
else
(bif Nat.ble x 571 then
d * j * t * d * d * d * j * t * t * t * d
else
t * t * d * t * d * t * d * j * t * t * d * t * j)))
else
(bif Nat.ble x 575 then
(bif Nat.ble x 573 then
d * t * t * t * j * d * t * d * t * t
else
(bif Nat.ble x 574 then
t * d * t * d * j * t * t * d * d * j * t * d
else
d * d * t * t * d * t * j * t * d * t * t * d * t))
else
(bif Nat.ble x 576 then
d * t * t * d * j * t * j * t * d * t * t
else
(bif Nat.ble x 577 then
t * j * d * j * t * j * t * d * t * j * t * t
else
t * t * d * t * d * t * j * t * d * d * d * j))))
else
(bif Nat.ble x 584 then
(bif Nat.ble x 581 then
(bif Nat.ble x 579 then
t * j * d * t * j * d * j * t * j * t * j * d * j
else
(bif Nat.ble x 580 then
d * j * t * t * d * t * j * t * j * d
else
t * d * t * j * t * j * d * d * t * d * t * t))
else
(bif Nat.ble x 582 then
t * t * j * d * d * t * j * t * j * d * d * t * t
else
(bif Nat.ble x 583 then
t * t * d * d * t * j * t * t * j * d * d * t
else
d * t * d * t * j * d * t * j * d * j * t * j)))
else
(bif Nat.ble x 587 then
(bif Nat.ble x 585 then
t * t * t * j * d * t * j * d * j * t * j * t
else
(bif Nat.ble x 586 then
t * d * j * t * j * d * d * t * j * t * t
else
d * t * j * d * t * t * d * t * j * t * t))
else
(bif Nat.ble x 588 then
d * t * d * t * j * d * d * t * j * d
else
(bif Nat.ble x 589 then
d * t * j * t * d * j * t * t * d * d * t * d
else
j * t * j * t * d * j * t * t * d * d * t * d))))))
else
(bif Nat.ble x 613 then
(bif Nat.ble x 601 then
(bif Nat.ble x 595 then
(bif Nat.ble x 592 then
(bif Nat.ble x 591 then
j * t * d * t * j * t * d * t * j * d
else
t * d * d * j * t * j * t * d * t * j * t * d * j)
else
(bif Nat.ble x 593 then
t * t * d * t * d * j * t * t * d * t * j * t
else
(bif Nat.ble x 594 then
j * t * d * j * t * t * j * d * t * j
else
j * t * d * t * d)))
else
(bif Nat.ble x 598 then
(bif Nat.ble x 596 then
d * t * d * t * j * d * t * t * d * d * j
else
(bif Nat.ble x 597 then
d * t * t * d * t * j * t * d * t * t * t
else
j * t * d * j * t * d * j * t * t * t * d * t))
else
(bif Nat.ble x 599 then
d * t * d * t * j * t * d * d
else
(bif Nat.ble x 600 then
t * j * d * t * d * j * t * j * t * d * t * d * d
else
j * t * t * d * t * j * t * d * t * d * t * t))))
else
(bif Nat.ble x 607 then
(bif Nat.ble x 604 then
(bif Nat.ble x 602 then
t * d * j * t * t * d * t * j * t * d * j * t * d
else
(bif Nat.ble x 603 then
j * d * j * t * j * t * d * d * j * t * d
else
d * j * t * d * t * t * d * t * d))
else
(bif Nat.ble x 605 then
t * t * j * d * t * j * t * d * d * d * t * d * d
else
(bif Nat.ble x 606 then
t * j * t * d * d * t * d * j * t
else
d * t * t * d * t * j * t * d * t * j * t * d)))
else
(bif Nat.ble x 610 then
(bif Nat.ble x 608 then
d * t * j * t * d * t * j * d * j * t
else
(bif Nat.ble x 609 then
t * t * t * j * d * t * j * t * j * d * d * t * t
else
t * j * d * d * j * t * j * t * j))
else
(bif Nat.ble x 611 then
d * j * t * j * t * j * d * j * t * t
else
(bif Nat.ble x 612 then
d * j * t * j * t * j * d * t * d * j * t * t * j
else
j * d * j * t * j * t * d * t * j * d * j)))))
else
(bif Nat.ble x 624 then
(bif Nat.ble x 618 then
(bif Nat.ble x 615 then
(bif Nat.ble x 614 then
t * t * d * t * d * t * j * t * j * d * d * j
else
t * j * t * d * j * t * d * t * j * t)
else
(bif Nat.ble x 616 then
t * j * t * t * d * d * d * j * t * d
else
(bif Nat.ble x 617 then
d * d * j * t * j * d * t * j * t * d * j * t * t
else
t * j * d * d * j * t)))
else
(bif Nat.ble x 621 then
(bif Nat.ble x 619 then
j * t * d * d * j * t * j * t * j * d * t * t
else
(bif Nat.ble x 620 then
t * d * t * d * t * j * t * d
else
j * d * d * j * t * j * d * t * d * t * j))
else
(bif Nat.ble x 622 then
t * d * t * d * j * t * j * t * d * d * d
else
(bif Nat.ble x 623 then
j * d * d * j * t * d * j * t * d * d * t * j
else
j * d * d * j * t * d))))
else
(bif Nat.ble x 630 then
(bif Nat.ble x 627 then
(bif Nat.ble x 625 then
t * d * d * t * t * d * d * j * t * j * t
else
(bif Nat.ble x 626 then
t * j * d * d * t * j * d * t * j * t
else
t * d * t * d * t * d * j * t * d * d * j * t * j))
else
(bif Nat.ble x 628 then
d * j * t * d * t * t * d * j * t * d * d
else
(bif Nat.ble x 629 then
d * t * j * d * j * t * j * t * d * t * t
else
j * d * t * j * d * t * d * t * d * t * t)))
else
(bif Nat.ble x 633 then
(bif Nat.ble x 631 then
t * j * d * t * t * j * d * t * j * d * t
else
(bif Nat.ble x 632 then
d * d * t * j * d * d * t * j * t * d * t
else
d * j * t * j * d * t * j * d * t * j * d))
else
(bif Nat.ble x 634 then
t * j * d * t * j * d * t * d * j * t * d
else
(bif Nat.ble x 635 then
j * d * d * t * j * t * d * d * t * j * t
else
d * t * j * t * d * d * t * d * j * t * t * d)))))))
else
(bif Nat.ble x 681 then
(bif Nat.ble x 658 then
(bif Nat.ble x 647 then
(bif Nat.ble x 641 then
(bif Nat.ble x 638 then
(bif Nat.ble x 637 then
t * j * t * j * d * t * j * d * d * t * j
else
d * d * j * t * d * t * d * t * d)
else
(bif Nat.ble x 639 then
j * t * t * d * d * d * t
else
(bif Nat.ble x 640 then
t * d * j * t * t * d * j * t * t * d
else
d * j * t * j * d * d * j * t * j * t * j)))
else
(bif Nat.ble x 644 then
(bif Nat.ble x 642 then
j * d * t * t * d * d * j * t * t
else
(bif Nat.ble x 643 then
t * j * t * t * d * j * t * j * d * t * t
else
t * j * t * d * t * j * d * t * j * d * d * d))
else
(bif Nat.ble x 645 then
t * d * d * t * d * d * j * t * d * d * j * t
else
(bif Nat.ble x 646 then
t * j * t * d * t * j * t * t * j * d * d
else
d * t * j * d * d * t * t * d * d * d * d))))
else
(bif Nat.ble x 652 then
(bif Nat.ble x 649 then
(bif Nat.ble x 648 then
d * t * j * d * d * t * t * d * d * d
else
t * d * t * d * t * d * j * t * t * j)
else
(bif Nat.ble x 650 then
t * d * d * t * d * j * t * d * d * t * j * t
else
(bif Nat.ble x 651 then
t * d * t * d * t * j * t * d * d * t * d * j
else
d * t * j * d * d * j * t * j * t * d * d * d * j)))
else
(bif Nat.ble x 655 then
(bif Nat.ble x 653 then
j * d * t * t * d * d * j * t * t * d
else
(bif Nat.ble x 654 then
t * d * t * d * t * d
else
t * d * d * d * t * t * d * t * j * t * d * d * j))
else
(bif Nat.ble x 656 then
t * j * t * d * d * j * t * j * t * d * d * t * j
else
(bif Nat.ble x 657 then
d * t * j * t * d * d * t * d * t * j * t * t
else
d * d * t * d * j * t * t * t)))))
else
(bif Nat.ble x 669 then
(bif Nat.ble x 663 then
(bif Nat.ble x 660 then
(bif Nat.ble x 659 then
j * d * d * j * t * d * j * t * d * d * d * d
else
t * j * d * t * d * j * t * d * d * t)
else
(bif Nat.ble x 661 then
t * t * d * t * j * t * j * d * j * t * d * t
else
(bif Nat.ble x 662 then
d * j * t * t * d * j * t * d * t
else
j * t * j * d * j * t * d * d * t)))
else
(bif Nat.ble x 666 then
(bif Nat.ble x 664 then
j * t * d * j * t * d * d * j * t * t
else
(bif Nat.ble x 665 then
t * t * d * d * t * d * t * j * t * d * j * t * t * j
else
d * t * t * d * d * t * j * d * t * t * t))
else
(bif Nat.ble x 667 then
t * d * d * t * d * d * j * t * d * j * t * t
else
(bif Nat.ble x 668 then
d * t * j * t * d * d * t * j * t * d * d * d
else
d * d * t * t * t * d * t * j * t * d * j))))
else
(bif Nat.ble x 675 then
(bif Nat.ble x 672 then
(bif Nat.ble x 670 then
d * j * t * j * t * d * t * d * t * j * t
else
(bif Nat.ble x 671 then
t * d * j * t * j * t * d * t * j * t * j * d
else
d * d * t * j * t * t * d * t * t * d * d * t))
else
(bif Nat.ble x 673 then
d * d * d * d * t * t * d * t
else
(bif Nat.ble x 674 then
t * d * j * t * j * t * d * t * j * t * d * j
else
j * t * d * j * t * d * d * j * t * j * t)))
else
(bif Nat.ble x 678 then
(bif Nat.ble x 676 then
j * t * d * t * j * t * j * d * d * j * t * d
else
(bif Nat.ble x 677 then
d * j * t * d * t * j * t * d * t * j * d
else
t * t * j * d * j * t * j * t * j * d * j * t))
else
(bif Nat.ble x 679 then
j * d * d * t * j * t * j * d * t * j
else
(bif Nat.ble x 680 then
t * d * t * j * t * d * t * j * d * t * d
else
t * d * t * j * d * d * t * t * d * t * d * d))))))
else
(bif Nat.ble x 704 then
(bif Nat.ble x 692 then
(bif Nat.ble x 686 then
(bif Nat.ble x 683 then
(bif Nat.ble x 682 then
t * d * t * j * d * d * t * t * d * j * t * t
else
t * d * t * t * d * d * j * t * j * d * d * t)
else
(bif Nat.ble x 684 then
t * t * d * d * d * j * t * d * j * t * d * d
else
(bif Nat.ble x 685 then
d * d * t * d * t * j * t * d * t * j * d * d
else
j * d * d * t * j * t * j * d * t * j * d * d)))
else
(bif Nat.ble x 689 then
(bif Nat.ble x 687 then
d * d * t * j * d * t * t * d * j * t * d
else
(bif Nat.ble x 688 then
j * d * d * j * t * j * t * d
else
j * d * t * j * d * t * j * t * d * d * t * t))
else
(bif Nat.ble x 690 then
d * d * t * d * t
else
(bif Nat.ble x 691 then
d * t * t * t * d * t * j * d * d * t * t
else
t * j * d * d * t * d * t * j * t * d * j * t * j))))
else
(bif Nat.ble x 698 then
(bif Nat.ble x 695 then
(bif Nat.ble x 693 then
j * d * t * d * j * t * j * t * d * d
else
(bif Nat.ble x 694 then
t * t * d * d * t * d * t * j * t * d * d * j
else
t * t * d * t * d * j * t * j * d * d * t * t))
else
(bif Nat.ble x 696 then
d * t * d * d * t * d * t * j * t * d * t * j
else
(bif Nat.ble x 697 then
j * d * t * d * t * t * t
else
t * d * d * j * t * d * j * t * j * t * j * d * d)))
else
(bif Nat.ble x 701 then
(bif Nat.ble x 699 then
t * t * j * d * d * d * t * d * d * t
else
(bif Nat.ble x 700 then
j * d * t * j * t * d * d * t * j * d * t * j
else
d * t * j * d * d * j * t * j * t * d))
else
(bif Nat.ble x 702 then
t * t * d * t * j * t * d * t * d * j * t * d
else
(bif Nat.ble x 703 then
j * d * t * j * t * d * d * t * d * d
else
d * j * t * d * t * j * d * t * j * d * t * t)))))
else
(bif Nat.ble x 715 then
(bif Nat.ble x 709 then
(bif Nat.ble x 706 then
(bif Nat.ble x 705 then
t * d * d * d * d * t * d * j
else
t * t * d * d * t * t * t * j)
else
(bif Nat.ble x 707 then
d * t * t * t * d * t * t * j * d
else
(bif Nat.ble x 708 then
d * t * t * d * t * j
else
d * t * d * d * j)))
else
(bif Nat.ble x 712 then
(bif Nat.ble x 710 then
d * t * t * t * d * d * j
else
(bif Nat.ble x 711 then
d * t * t * d * d * d * d * t * d * j
else
d * j))
else
(bif Nat.ble x 713 then
d * t * d * d * d * t * j
else
(bif Nat.ble x 714 then
d * t * t * t * j * d
else
t * d * t * d * t * t * t * j))))
else
(bif Nat.ble x 721 then
(bif Nat.ble x 718 then
(bif Nat.ble x 716 then
t * t * d * t * t * d * t * t * j
else
(bif Nat.ble x 717 then
d * t * t * t * j * d * d * d
else
d * d * d * t * d * j))
else
(bif Nat.ble x 719 then
t * d * d * t * d * t * t * t * j
else
(bif Nat.ble x 720 then
d * d * t * t * d * d * j
else
d * t * t * d * t * j * d)))
else
(bif Nat.ble x 724 then
(bif Nat.ble x 722 then
d * t * d * j
else
(bif Nat.ble x 723 then
t * j * d * d * j * t * t * j * d
else
d * t * d * t * j * d * d))
else
(bif Nat.ble x 725 then
t * d * d * t * t * t * j * d
else
(bif Nat.ble x 726 then
d * t * t * d * d * t * j * d
else
d * t * j * d * d * j * t * t * j))))))))))

end Sz.Cert.P40
