import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1

-- Credit: @William7743
/-
A finite certificate for the endpoint case with red 106, 119, 120, 136, 138, 142.

Seed records the prescribed colors and three forbidden patterns. The last pattern
is a blue block of length fourteen whose next point is 217. Excluding every such
block gives the third family of clauses, without adjoining a new point to r.

Each step below forbids a tuple of colors. Under those temporary assumptions,
R and B recover forced colors from the forbidden patterns or earlier steps.
The final step has no temporary assumptions. The search used Lingeling via PySAT.
Fields t, l and e exclude red triples, blue runs of length 15 and endpoint runs.
A variable x106 is a proof about the color of position 106.
Every inference is given explicitly as a Lean term.
-/
namespace OMA.Endpoint119

theorem R {b : Bool} (h : b = false → False) : b = true := by
  cases b <;> simp_all

theorem B {b : Bool} (h : b = true → False) : b = false := by
  cases b <;> simp_all

structure Seed (r : ℕ → Bool) : Prop where
  t : ∀ a d : ℕ, decide (0 < d ∧ a + 2*d < 217) = true →
    r (a + 0*d) = true → r (a + 1*d) = true → r (a + 2*d) = true → False
  l : ∀ a d : ℕ, decide (0 < d ∧ a + 14*d < 217) = true →
    r (a + 0*d) = false → r (a + 1*d) = false → r (a + 2*d) = false → r (a + 3*d) = false → r (a + 4*d) = false → r (a + 5*d) = false → r (a + 6*d) = false → r (a + 7*d) = false → r (a + 8*d) = false → r (a + 9*d) = false → r (a + 10*d) = false → r (a + 11*d) = false → r (a + 12*d) = false → r (a + 13*d) = false → r (a + 14*d) = false → False
  e : ∀ a d : ℕ, decide (0 < d ∧ a + 14*d = 217) = true →
    r (a + 0*d) = false → r (a + 1*d) = false → r (a + 2*d) = false → r (a + 3*d) = false → r (a + 4*d) = false → r (a + 5*d) = false → r (a + 6*d) = false → r (a + 7*d) = false → r (a + 8*d) = false → r (a + 9*d) = false → r (a + 10*d) = false → r (a + 11*d) = false → r (a + 12*d) = false → r (a + 13*d) = false → False
  x106 : r 106=true
  x119 : r 119=true
  x120 : r 120=true
  x136 : r 136=true
  x138 : r 138=true
  x142 : r 142=true
  x108 : r 108=false
  x109 : r 109=false
  x110 : r 110=false
  x111 : r 111=false
  x112 : r 112=false
  x113 : r 113=false
  x114 : r 114=false
  x115 : r 115=false
  x116 : r 116=false
  x117 : r 117=false
  x118 : r 118=false
  x30 : r 30=false
  x36 : r 36=false
  x52 : r 52=false
  x103 : r 103=false
  x126 : r 126=false
  x154 : r 154=false
  x186 : r 186=false
  x198 : r 198=false
  x210 : r 210=false

structure Fixed (r : ℕ → Bool) : Prop where
  t : ∀ a d : ℕ, decide (0 < d ∧ a + 2*d < 217) = true →
    r (a + 0*d) = true → r (a + 1*d) = true → r (a + 2*d) = true → False
  l : ∀ a d : ℕ, decide (0 < d ∧ a + 14*d < 217) = true →
    r (a + 0*d) = false → r (a + 1*d) = false → r (a + 2*d) = false → r (a + 3*d) = false → r (a + 4*d) = false → r (a + 5*d) = false → r (a + 6*d) = false → r (a + 7*d) = false → r (a + 8*d) = false → r (a + 9*d) = false → r (a + 10*d) = false → r (a + 11*d) = false → r (a + 12*d) = false → r (a + 13*d) = false → r (a + 14*d) = false → False
  e : ∀ a d : ℕ, decide (0 < d ∧ a + 14*d = 217) = true →
    r (a + 0*d) = false → r (a + 1*d) = false → r (a + 2*d) = false → r (a + 3*d) = false → r (a + 4*d) = false → r (a + 5*d) = false → r (a + 6*d) = false → r (a + 7*d) = false → r (a + 8*d) = false → r (a + 9*d) = false → r (a + 10*d) = false → r (a + 11*d) = false → r (a + 12*d) = false → r (a + 13*d) = false → False
  x106 : r 106=true
  x119 : r 119=true
  x120 : r 120=true
  x136 : r 136=true
  x138 : r 138=true
  x142 : r 142=true
  x108 : r 108=false
  x109 : r 109=false
  x110 : r 110=false
  x111 : r 111=false
  x112 : r 112=false
  x113 : r 113=false
  x114 : r 114=false
  x115 : r 115=false
  x116 : r 116=false
  x117 : r 117=false
  x118 : r 118=false
  x30 : r 30=false
  x36 : r 36=false
  x52 : r 52=false
  x103 : r 103=false
  x126 : r 126=false
  x154 : r 154=false
  x186 : r 186=false
  x198 : r 198=false
  x210 : r 210=false
  x178 : r 178=false
  x70 : r 70=false
  x170 : r 170=false
  x74 : r 74=false
  x166 : r 166=false
  x76 : r 76=false
  x124 : r 124=false
  x122 : r 122=false
  x121 : r 121=false
  x134 : r 134=false
  x92 : r 92=false
  x132 : r 132=false
  x93 : r 93=false
  x165 : r 165=false
  x96 : r 96=false
  x157 : r 157=false
  x100 : r 100=false
  x153 : r 153=false
  x102 : r 102=false
  x164 : r 164=false
  x98 : r 98=false
  x156 : r 156=false
  x152 : r 152=false
  x104 : r 104=false
  x131 : r 131=false
  x129 : r 129=false
  x128 : r 128=false
  x148 : r 148=false
  x130 : r 130=false
  x139 : r 139=false
  x140 : r 140=false
  x137 : r 137=false
  x146 : r 146=false

variable {r : ℕ → Bool}

theorem propagate (h : Seed r) : Fixed r :=
  let x178 := B fun u => h.t 106 36 rfl h.x106 h.x142 u
  let x70 := B fun u => h.t 70 36 rfl u h.x106 h.x142
  let x170 := B fun u => h.t 106 32 rfl h.x106 h.x138 u
  let x74 := B fun u => h.t 74 32 rfl u h.x106 h.x138
  let x166 := B fun u => h.t 106 30 rfl h.x106 h.x136 u
  let x76 := B fun u => h.t 76 30 rfl u h.x106 h.x136
  let x124 := B fun u => h.t 106 18 rfl h.x106 u h.x142
  let x122 := B fun u => h.t 106 16 rfl h.x106 u h.x138
  let x121 := B fun u => h.t 106 15 rfl h.x106 u h.x136
  let x134 := B fun u => h.t 106 14 rfl h.x106 h.x120 u
  let x92 := B fun u => h.t 92 14 rfl u h.x106 h.x120
  let x132 := B fun u => h.t 106 13 rfl h.x106 h.x119 u
  let x93 := B fun u => h.t 93 13 rfl u h.x106 h.x119
  let x165 := B fun u => h.t 119 23 rfl h.x119 h.x142 u
  let x96 := B fun u => h.t 96 23 rfl u h.x119 h.x142
  let x157 := B fun u => h.t 119 19 rfl h.x119 h.x138 u
  let x100 := B fun u => h.t 100 19 rfl u h.x119 h.x138
  let x153 := B fun u => h.t 119 17 rfl h.x119 h.x136 u
  let x102 := B fun u => h.t 102 17 rfl u h.x119 h.x136
  let x164 := B fun u => h.t 120 22 rfl h.x120 h.x142 u
  let x98 := B fun u => h.t 98 22 rfl u h.x120 h.x142
  let x156 := B fun u => h.t 120 18 rfl h.x120 h.x138 u
  let x152 := B fun u => h.t 120 16 rfl h.x120 h.x136 u
  let x104 := B fun u => h.t 104 16 rfl u h.x120 h.x136
  let x131 := B fun u => h.t 120 11 rfl h.x120 u h.x142
  let x129 := B fun u => h.t 120 9 rfl h.x120 u h.x138
  let x128 := B fun u => h.t 120 8 rfl h.x120 u h.x136
  let x148 := B fun u => h.t 136 6 rfl h.x136 h.x142 u
  let x130 := B fun u => h.t 130 6 rfl u h.x136 h.x142
  let x139 := B fun u => h.t 136 3 rfl h.x136 u h.x142
  let x140 := B fun u => h.t 136 2 rfl h.x136 h.x138 u
  let x137 := B fun u => h.t 136 1 rfl h.x136 u h.x138
  let x146 := B fun u => h.t 138 4 rfl h.x138 h.x142 u
  ⟨h.t, h.l, h.e, h.x106, h.x119, h.x120, h.x136, h.x138, h.x142, h.x108, h.x109, h.x110, h.x111, h.x112, h.x113, h.x114, h.x115, h.x116, h.x117, h.x118, h.x30, h.x36, h.x52, h.x103, h.x126, h.x154, h.x186, h.x198, h.x210, x178, x70, x170, x74, x166, x76, x124, x122, x121, x134, x92, x132, x93, x165, x96, x157, x100, x153, x102, x164, x98, x156, x152, x104, x131, x129, x128, x148, x130, x139, x140, x137, x146⟩

theorem s0 (h : Fixed r) : r 175=true → r 141=true → False :=
  fun x175 x141 =>
  let x176 := B fun u => h.t 106 35 rfl h.x106 x141 u
  let x158 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176
  h.t 141 17 rfl x141 x158 x175

theorem s1 (h : Fixed r) : r 91=false → r 95=false → r 94=false → r 97=false → r 99=false → r 101=false → False :=
  fun x91 x95 x94 x97 x99 x101 =>
  let x90 := R fun u => h.l 90 1 rfl u x91 h.x92 h.x93 x94 x95 h.x96 x97 h.x98 x99 h.x100 x101 h.x102 h.x103 h.x104
  let x105 := R fun u => h.l 91 1 rfl x91 h.x92 h.x93 x94 x95 h.x96 x97 h.x98 x99 h.x100 x101 h.x102 h.x103 h.x104 u
  h.t 90 15 rfl x90 x105 h.x120

theorem s2 (h : Fixed r) : r 86=false → r 89=false → r 91=true → r 141=false → r 145=true → r 167=false → r 64=false → r 50=false → False :=
  fun x86 x89 x91 x141 x145 x167 x64 x50 =>
  let x158 := R fun u => h.l 86 6 rfl x86 h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170
  let x24 := B fun u => h.t 24 67 rfl u x91 x158
  let x37 := B fun u => h.t 37 54 rfl u x91 x145
  let x63 := B fun u => h.t 63 28 rfl u x91 h.x119
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x193 := B fun u => h.t 91 51 rfl x91 h.x142 u
  let x206 := R fun u => h.l 24 13 rfl x24 x37 x50 x63 h.x76 x89 h.x102 h.x115 h.x128 x141 h.x154 x167 x180 x193 u
  let x34 := B fun u => h.t 34 86 rfl u h.x120 x206
  let x44 := B fun u => h.t 44 47 rfl u x91 h.x138
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x84 := B fun u => h.t 84 61 rfl u x145 x206
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x68 := R fun u => h.l 68 6 rfl u h.x74 x80 x86 h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152
  let x94 := B fun u => h.t 68 26 rfl x68 u h.x120
  let x144 := B fun u => h.t 68 38 rfl x68 h.x106 u
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  h.l 34 10 rfl x34 x44 x54 x64 h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174

theorem s3 (h : Fixed r) : r 158=true → r 94=false → r 91=true → r 184=false → r 64=false → r 84=false → False :=
  fun x158 x94 x91 x184 x64 x84 =>
  let x44 := B fun u => h.t 44 47 rfl u x91 h.x138
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x144 := R fun u => h.l 44 10 rfl x44 x54 x64 h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 u h.x154 h.x164 x174 x184
  let x172 := B fun u => h.t 144 14 rfl x144 x158 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x68 := R fun u => h.l 68 8 rfl u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  h.t 68 38 rfl x68 h.x106 x144

theorem s4 (h : Fixed r) : r 147=false → r 155=false → r 91=true → r 94=false → r 123=true → r 97=false → r 101=false → r 125=false → r 133=false → r 141=false → False :=
  fun x147 x155 x91 x94 x123 x97 x101 x125 x133 x141 =>
  let x149 := B fun u => h.t 91 29 rfl x91 h.x120 u
  let x161 := B fun u => h.t 123 19 rfl x123 h.x142 u
  let x145 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 u x149 h.x153 h.x157 x161 h.x165
  let x184 := B fun u => h.t 106 39 rfl h.x106 x145 u
  let x89 := B fun u => h.t 89 17 rfl u h.x106 x123
  let x105 := B fun u => h.t 91 14 rfl x91 u h.x119
  let x85 := R fun u => h.l 85 4 rfl u x89 h.x93 x97 x101 x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141
  let x64 := B fun u => h.t 64 21 rfl u x85 h.x106
  let x167 := B fun u => h.t 123 22 rfl x123 x145 u
  let x50 := B fun u => h.t 50 35 rfl u x85 h.x120
  let x86 := R fun u => s2 h u x89 x91 x141 x145 x167 x64 x50
  let x84 := B fun u => h.t 84 1 rfl u x85 x86
  let x158 := B fun u => s3 h u x94 x91 x184 x64 x84
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x6 := B fun u => h.t 6 85 rfl u x91 x176
  let x51 := B fun u => h.t 51 34 rfl u x85 h.x119
  let x66 := B fun u => h.t 66 20 rfl u x86 h.x106
  let x81 := B fun u => h.t 81 5 rfl u x86 x91
  let x171 := B fun u => h.t 119 26 rfl h.x119 x145 u
  let x143 := R fun u => h.l 128 3 rfl h.x128 h.x131 h.x134 h.x137 h.x140 u h.x146 x149 h.x152 x155 x158 x161 h.x164 x167 h.x170
  let x201 := B fun u => h.t 85 58 rfl x85 x143 u
  let x216 := B fun u => h.t 136 40 rfl h.x136 x176 u
  let x21 := R fun u => h.l 6 15 rfl x6 u h.x36 x51 x66 x81 h.x96 h.x111 h.x126 x141 h.x156 x171 h.x186 x201 x216
  let x150 := B fun u => h.t 136 7 rfl h.x136 x143 u
  let x159 := B fun u => h.t 142 17 rfl h.x142 u x176
  let x160 := B fun u => h.t 86 37 rfl x86 x123 u
  let x151 := R fun u => h.l 147 1 rfl x147 h.x148 x149 x150 u h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159 x160 x161
  h.t 21 65 rfl x21 x86 x151

set_option maxHeartbeats 800000 in
theorem s5 (h : Fixed r) : r 135=false → r 123=true → r 94=false → r 101=false → r 125=false → r 155=false → r 147=false → r 133=false → r 97=false → r 99=false → r 95=false → False :=
  fun x135 x123 x94 x101 x125 x155 x147 x133 x97 x99 x95 =>
  let x91 := R fun u => s1 h u x95 x94 x97 x99 x101
  let x141 := R fun u => s4 h x147 x155 x91 x94 x123 x97 x101 x125 x133 u
  let x176 := B fun u => h.t 106 35 rfl h.x106 x141 u
  let x158 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x44 := B fun u => h.t 44 47 rfl u x91 h.x138
  let x62 := B fun u => h.t 62 29 rfl u x91 h.x120
  let x71 := B fun u => h.t 71 35 rfl u h.x106 x141
  let x89 := B fun u => h.t 89 17 rfl u h.x106 x123
  let x107 := B fun u => h.t 91 16 rfl x91 u x123
  let x143 := B fun u => h.t 141 1 rfl x141 h.x142 u
  let x161 := B fun u => h.t 123 19 rfl x123 h.x142 u
  let x53 := R fun u => h.l 44 9 rfl x44 u x62 x71 x80 x89 h.x98 x107 h.x116 x125 h.x134 x143 h.x152 x161 h.x170
  let x86 := B fun u => h.t 53 33 rfl x53 u h.x119
  let x68 := R fun u => h.l 68 6 rfl u h.x74 x80 x86 h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152
  let x83 := B fun u => h.t 53 15 rfl x53 x68 u
  let x77 := R fun u => h.l 74 3 rfl h.x74 u x80 x83 x86 x89 h.x92 x95 h.x98 x101 h.x104 x107 h.x110 h.x113 h.x116
  let x34 := B fun u => h.t 34 43 rfl u x77 h.x120
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x172 := B fun u => h.t 68 52 rfl x68 h.x120 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x204 := B fun u => h.t 68 68 rfl x68 h.x136 u
  let x188 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196 x204
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x144 := B fun u => h.t 138 3 rfl h.x138 x141 u
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x64 := R fun u => h.l 34 10 rfl x34 x44 x54 u h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174
  let x5 := B fun u => h.t 5 59 rfl u x64 x123
  let x18 := B fun u => h.t 18 59 rfl u x77 h.x136
  let x31 := B fun u => h.t 31 46 rfl u x77 x123
  let x35 := B fun u => h.t 35 42 rfl u x77 h.x119
  let x48 := B fun u => h.t 48 29 rfl u x77 h.x106
  let x87 := B fun u => h.t 68 19 rfl x68 u h.x106
  let x191 := B fun u => h.t 91 50 rfl x91 x141 u
  let x61 := R fun u => h.e 35 13 rfl x35 x48 u h.x74 x87 h.x100 h.x113 h.x126 h.x139 h.x152 h.x165 h.x178 x191 x204
  let x57 := B fun u => h.t 53 4 rfl x53 u x61
  let x187 := B fun u => h.t 53 67 rfl x53 h.x120 u
  h.l 5 13 rfl x5 x18 x31 x44 x57 h.x70 x83 h.x96 h.x109 h.x122 x135 h.x148 x161 x174 x187

theorem s6 (h : Fixed r) : r 95=true → r 133=false → r 155=false → r 147=false → r 125=false → r 123=true → False :=
  fun x95 x133 x155 x147 x125 x123 =>
  let x143 := B fun u => h.t 95 24 rfl x95 h.x119 u
  let x145 := B fun u => h.t 95 25 rfl x95 h.x120 u
  let x149 := B fun u => h.t 123 13 rfl x123 h.x136 u
  let x161 := B fun u => h.t 123 19 rfl x123 h.x142 u
  let x141 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 u x145 x149 h.x153 h.x157 x161 h.x165
  let x144 := B fun u => h.t 138 3 rfl h.x138 x141 u
  let x158 := R fun u => h.l 122 3 rfl h.x122 x125 h.x128 h.x131 h.x134 h.x137 h.x140 x143 h.x146 x149 h.x152 x155 u x161 h.x164
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x151 := B fun u => h.t 95 28 rfl x95 x123 u
  h.l 143 1 rfl x143 x144 x145 h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157

theorem s7 (h : Fixed r) : r 84=false → r 94=false → r 147=false → r 141=true → r 159=false → r 101=true → r 44=false → r 151=true → False :=
  fun x84 x94 x147 x141 x159 x101 x44 x151 =>
  let x144 := B fun u => h.t 138 3 rfl h.x138 x141 u
  let x176 := B fun u => h.t 106 35 rfl h.x106 x141 u
  let x182 := B fun u => h.t 120 31 rfl h.x120 x151 u
  let x158 := R fun u => h.l 98 6 rfl h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176 x182
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x162 := B fun u => h.t 120 21 rfl h.x120 x141 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x64 := B fun u => h.t 64 37 rfl u x101 h.x138
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x34 := R fun u => h.l 34 10 rfl u x44 x54 x64 h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174
  let x168 := B fun u => h.t 34 67 rfl x34 x101 u
  let x171 := B fun u => h.t 101 35 rfl x101 h.x136 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x183 := B fun u => h.t 119 32 rfl h.x119 x151 u
  let x177 := R fun u => h.l 144 3 rfl x144 x147 x150 h.x153 h.x156 x159 x162 h.x165 x168 x171 x174 u x180 x183 h.x186
  let x60 := B fun u => h.t 60 41 rfl u x101 h.x142
  let x71 := B fun u => h.t 71 35 rfl u h.x106 x141
  let x82 := B fun u => h.t 82 19 rfl u x101 h.x120
  let x181 := B fun u => h.t 101 40 rfl x101 x141 u
  let x184 := R fun u => h.l 44 10 rfl x44 x54 x64 h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 u
  let x68 := R fun u => h.l 52 8 rfl h.x52 x60 u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x172 := B fun u => h.t 68 52 rfl x68 h.x120 u
  let x196 := B fun u => h.t 106 45 rfl h.x106 x151 u
  let x204 := B fun u => h.t 68 68 rfl x68 h.x136 u
  let x188 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196 x204
  let x192 := B fun u => h.t 184 4 rfl x184 x188 u
  let x214 := B fun u => h.t 68 73 rfl x68 x141 u
  let x203 := R fun u => h.l 60 11 rfl x60 x71 x82 h.x93 h.x104 h.x115 h.x126 h.x137 h.x148 x159 h.x170 x181 x192 u x214
  h.t 151 26 rfl x151 x177 x203

set_option maxHeartbeats 800000 in
theorem s8 (h : Fixed r) : r 141=true → r 133=false → r 155=false → r 94=false → r 125=false → r 123=true → False :=
  fun x141 x133 x155 x94 x125 x123 =>
  let x176 := B fun u => h.t 106 35 rfl h.x106 x141 u
  let x158 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x71 := B fun u => h.t 71 35 rfl u h.x106 x141
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x89 := B fun u => h.t 89 17 rfl u h.x106 x123
  let x143 := B fun u => h.t 141 1 rfl x141 h.x142 u
  let x161 := B fun u => h.t 123 19 rfl x123 h.x142 u
  let x144 := B fun u => h.t 138 3 rfl h.x138 x141 u
  let x135 := B fun u => h.t 135 3 rfl u h.x138 x141
  let x147 := B fun u => h.t 136 11 rfl h.x136 u x158
  let x97 := B fun u => h.t 97 22 rfl u h.x119 x141
  let x99 := B fun u => h.t 99 21 rfl u h.x120 x141
  let x95 := B fun u => s6 h u x133 x155 x147 x125 x123
  let x101 := R fun u => s5 h x135 x123 x94 u x125 x155 x147 x133 x97 x99 x95
  let x145 := B fun u => h.t 101 22 rfl x101 x123 u
  let x149 := B fun u => h.t 123 13 rfl x123 h.x136 u
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x151 := R fun u => h.l 143 1 rfl x143 x144 x145 h.x146 x147 h.x148 x149 x150 u h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x179 := B fun u => h.t 123 28 rfl x123 x151 u
  let x159 := B fun u => h.t 123 18 rfl x123 x141 u
  let x44 := B fun u => h.t 44 57 rfl u x101 x158
  let x84 := R fun u => s7 h u x94 x147 x141 x159 x101 x44 x151
  let x188 := B fun u => h.t 84 52 rfl x84 h.x136 u
  let x197 := B fun u => h.t 119 39 rfl h.x119 x158 u
  let x107 := R fun u => h.l 71 9 rfl x71 x80 x89 h.x98 u h.x116 x125 h.x134 x143 h.x152 x161 h.x170 x179 x188 x197
  let x63 := B fun u => h.t 63 44 rfl u x107 x151
  let x72 := B fun u => h.t 72 35 rfl u x107 h.x142
  let x49 := B fun u => h.t 49 35 rfl u x84 h.x119
  let x60 := B fun u => h.t 60 41 rfl u x101 h.x142
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x181 := B fun u => h.t 101 40 rfl x101 x141 u
  let x192 := B fun u => h.t 84 54 rfl x84 h.x138 u
  let x203 := R fun u => h.l 49 11 rfl x49 x60 x71 x82 h.x93 h.x104 h.x115 h.x126 h.x137 h.x148 x159 h.x170 x181 x192 u
  let x81 := B fun u => h.t 81 61 rfl u h.x142 x203
  let x27 := B fun u => h.t 27 57 rfl u x84 x141
  let x38 := R fun u => h.l 27 11 rfl x27 u x49 x60 x71 x82 h.x93 h.x104 h.x115 h.x126 h.x137 h.x148 x159 h.x170 x181
  let x90 := B fun u => h.t 38 52 rfl x38 u h.x142
  let x162 := B fun u => h.t 120 21 rfl h.x120 x141 u
  let x171 := B fun u => h.t 101 35 rfl x101 h.x136 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  h.l 54 9 rfl x54 x63 x72 x81 x90 x99 h.x108 h.x117 h.x126 x135 x144 h.x153 x162 x171 x180

theorem s9 (h : Fixed r) : r 179=false → r 94=false → r 127=false → r 125=false → r 123=true → r 95=false → r 101=false → r 62=false → r 49=false → r 188=false → r 192=false → r 23=false → r 206=false → r 143=false → r 88=false → r 80=false → r 197=false → r 10=false → False :=
  fun x179 x94 x127 x125 x123 x95 x101 x62 x49 x188 x192 x23 x206 x143 x88 x80 x197 x10 =>
  let x75 := R fun u => h.l 10 13 rfl x10 x23 h.x36 x49 x62 u x88 x101 h.x114 x127 h.x140 h.x153 h.x166 x179 x192
  let x89 := B fun u => h.t 89 17 rfl u h.x106 x123
  let x161 := B fun u => h.t 123 19 rfl x123 h.x142 u
  let x107 := R fun u => h.l 80 9 rfl x80 x89 h.x98 u h.x116 x125 h.x134 x143 h.x152 x161 h.x170 x179 x188 x197 x206
  let x91 := B fun u => h.t 91 16 rfl u x107 x123
  let x99 := B fun u => h.t 75 24 rfl x75 u x123
  let x97 := R fun u => s1 h x91 x95 x94 u x99 x101
  h.t 75 22 rfl x75 x97 h.x119

theorem s10 (h : Fixed r) : r 133=false → r 144=false → r 155=false → r 135=false → r 94=false → r 125=false → r 147=false → r 127=false → r 84=true → r 143=false → False :=
  fun x133 x144 x155 x135 x94 x125 x147 x127 x84 x143 =>
  let x123 := R fun u => h.l 121 1 rfl h.x121 h.x122 u h.x124 x125 h.x126 x127 h.x128 h.x129 h.x130 h.x131 h.x132 x133 h.x134 x135
  let x141 := B fun u => s8 h u x133 x155 x94 x125 x123
  let x149 := B fun u => h.t 123 13 rfl x123 h.x136 u
  let x161 := B fun u => h.t 123 19 rfl x123 h.x142 u
  let x145 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 u x149 h.x153 h.x157 x161 h.x165
  let x101 := B fun u => h.t 101 22 rfl u x123 x145
  let x95 := B fun u => h.t 84 11 rfl x84 u h.x106
  let x62 := B fun u => h.t 62 22 rfl u x84 h.x106
  let x49 := B fun u => h.t 49 35 rfl u x84 h.x119
  let x188 := B fun u => h.t 84 52 rfl x84 h.x136 u
  let x192 := B fun u => h.t 84 54 rfl x84 h.x138 u
  let x23 := B fun u => h.t 23 61 rfl u x84 x145
  let x206 := B fun u => h.t 84 61 rfl x84 x145 u
  let x158 := R fun u => h.l 122 3 rfl h.x122 x125 h.x128 h.x131 h.x134 h.x137 h.x140 x143 h.x146 x149 h.x152 x155 u x161 h.x164
  let x88 := B fun u => h.t 88 35 rfl u x123 x158
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x197 := B fun u => h.t 119 39 rfl h.x119 x158 u
  let x10 := B fun u => h.t 10 74 rfl u x84 x158
  let x179 := R fun u => s9 h u x94 x127 x125 x123 x95 x101 x62 x49 x188 x192 x23 x206 x143 x88 x80 x197 x10
  let x97 := B fun u => h.t 97 41 rfl u h.x138 x179
  let x99 := R fun u => s5 h x135 x123 x94 x101 x125 x155 x147 x133 x97 u x95
  let x56 := B fun u => h.t 56 43 rfl u x99 h.x142
  let x67 := B fun u => h.t 67 39 rfl u h.x106 x145
  let x78 := B fun u => h.t 78 21 rfl u x99 h.x120
  let x89 := B fun u => h.t 89 17 rfl u h.x106 x123
  let x177 := B fun u => h.t 99 39 rfl x99 h.x138 u
  let x105 := B fun u => h.t 105 37 rfl u h.x142 x179
  let x85 := R fun u => h.l 85 4 rfl u x89 h.x93 x97 x101 x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141
  let x199 := B fun u => h.t 85 57 rfl x85 h.x142 u
  h.l 56 11 rfl x56 x67 x78 x89 h.x100 h.x111 h.x122 x133 x144 x155 h.x166 x177 x188 x199 h.x210

theorem s11 (h : Fixed r) : r 125=false → r 133=false → r 144=false → r 155=false → r 135=false → r 94=false → r 147=false → r 127=false → r 84=true → False :=
  fun x125 x133 x144 x155 x135 x94 x147 x127 x84 =>
  let x123 := R fun u => h.l 121 1 rfl h.x121 h.x122 u h.x124 x125 h.x126 x127 h.x128 h.x129 h.x130 h.x131 h.x132 x133 h.x134 x135
  let x141 := B fun u => s8 h u x133 x155 x94 x125 x123
  let x149 := B fun u => h.t 123 13 rfl x123 h.x136 u
  let x161 := B fun u => h.t 123 19 rfl x123 h.x142 u
  let x145 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 u x149 h.x153 h.x157 x161 h.x165
  let x101 := B fun u => h.t 101 22 rfl u x123 x145
  let x143 := R fun u => s10 h x133 x144 x155 x135 x94 x125 x147 x127 x84 u
  let x97 := B fun u => h.t 97 23 rfl u h.x120 x143
  let x95 := B fun u => h.t 84 11 rfl x84 u h.x106
  let x99 := R fun u => s5 h x135 x123 x94 x101 x125 x155 x147 x133 x97 u x95
  let x56 := B fun u => h.t 56 43 rfl u x99 h.x142
  let x67 := B fun u => h.t 67 39 rfl u h.x106 x145
  let x78 := B fun u => h.t 78 21 rfl u x99 h.x120
  let x89 := B fun u => h.t 89 17 rfl u h.x106 x123
  let x177 := B fun u => h.t 99 39 rfl x99 h.x138 u
  let x188 := B fun u => h.t 84 52 rfl x84 h.x136 u
  let x199 := R fun u => h.l 56 11 rfl x56 x67 x78 x89 h.x100 h.x111 h.x122 x133 x144 x155 h.x166 x177 x188 u h.x210
  let x85 := B fun u => h.t 85 57 rfl u h.x142 x199
  let x105 := R fun u => h.l 85 4 rfl x85 x89 h.x93 x97 x101 u h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141
  let x69 := B fun u => h.t 69 37 rfl u h.x106 x143
  let x77 := B fun u => h.t 77 61 rfl u h.x138 x199
  let x173 := B fun u => h.t 99 37 rfl x99 h.x136 u
  let x181 := R fun u => h.l 69 8 rfl x69 x77 x85 h.x93 x101 h.x109 h.x117 x125 x133 x141 x149 h.x157 h.x165 x173 u
  h.t 105 38 rfl x105 x143 x181

theorem s12 (h : Fixed r) : r 174=true → r 161=false → r 163=false → r 188=true → False :=
  fun x174 x161 x163 x188 =>
  let x155 := B fun u => h.t 136 19 rfl h.x136 u x174
  let x158 := B fun u => h.t 142 16 rfl h.x142 u x174
  let x160 := B fun u => h.t 160 14 rfl u x174 x188
  let x162 := B fun u => h.t 136 26 rfl h.x136 u x188
  let x159 := R fun u => h.l 152 1 rfl h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 u x160 x161 x162 x163 h.x164 h.x165 h.x166
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  h.t 142 17 rfl h.x142 x159 x176

theorem s13 (h : Fixed r) : r 194=true → r 135=false → r 94=false → r 144=false → r 84=false → r 69=false → r 99=true → r 91=false → r 188=true → r 47=false → r 32=false → r 25=false → r 58=false → r 80=false → False :=
  fun x194 x135 x94 x144 x84 x69 x99 x91 x188 x47 x32 x25 x58 x80 =>
  let x4 := B fun u => h.t 4 95 rfl u x99 x194
  let x18 := B fun u => h.t 18 88 rfl u h.x106 x194
  let x46 := B fun u => h.t 46 74 rfl u h.x120 x194
  let x60 := B fun u => h.t 60 39 rfl u x99 h.x138
  let x88 := B fun u => h.t 88 50 rfl u h.x138 x188
  let x168 := B fun u => h.t 142 26 rfl h.x142 u x194
  let x14 := R fun u => h.l 14 11 rfl u x25 h.x36 x47 x58 x69 x80 x91 h.x102 h.x113 h.x124 x135 h.x146 h.x157 x168
  let x78 := B fun u => h.t 78 21 rfl u x99 h.x120
  let x82 := B fun u => h.t 82 56 rfl u h.x138 x194
  let x90 := B fun u => h.t 90 52 rfl u h.x142 x194
  let x86 := R fun u => h.l 74 2 rfl h.x74 h.x76 x78 x80 x82 x84 u x88 x90 h.x92 x94 h.x96 h.x98 h.x100 h.x102
  let x158 := B fun u => h.t 14 72 rfl x14 x86 u
  let x68 := R fun u => h.l 52 8 rfl h.x52 x60 u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x172 := B fun u => h.t 68 52 rfl x68 h.x120 u
  let x200 := B fun u => h.t 188 6 rfl x188 x194 u
  h.l 4 14 rfl x4 x18 x32 x46 x60 h.x74 x88 h.x102 h.x116 h.x130 x144 x158 x172 h.x186 x200

theorem s14 (h : Fixed r) : r 174=true → r 161=false → r 163=false → r 188=true → False :=
  fun x174 x161 x163 x188 =>
  s12 h x174 x161 x163 x188

set_option maxHeartbeats 800000 in
theorem s15 (h : Fixed r) : r 84=false → r 144=false → r 94=false → r 135=false → r 123=true → r 125=false → r 133=false → r 155=false → r 147=false → r 143=true → False :=
  fun x84 x144 x94 x135 x123 x125 x133 x155 x147 x143 =>
  let x141 := B fun u => h.t 141 1 rfl u h.x142 x143
  let x149 := B fun u => h.t 123 13 rfl x123 h.x136 u
  let x161 := B fun u => h.t 123 19 rfl x123 h.x142 u
  let x145 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 u x149 h.x153 h.x157 x161 h.x165
  let x101 := B fun u => h.t 101 22 rfl u x123 x145
  let x97 := B fun u => h.t 97 23 rfl u h.x120 x143
  let x95 := B fun u => h.t 95 24 rfl u h.x119 x143
  let x99 := R fun u => s5 h x135 x123 x94 x101 x125 x155 x147 x133 x97 u x95
  let x89 := B fun u => h.t 89 17 rfl u h.x106 x123
  let x60 := B fun u => h.t 60 39 rfl u x99 h.x138
  let x68 := R fun u => h.l 52 8 rfl h.x52 x60 u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x105 := B fun u => h.t 68 37 rfl x68 u h.x142
  let x85 := R fun u => h.l 85 4 rfl u x89 h.x93 x97 x101 x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141
  let x64 := B fun u => h.t 64 21 rfl u x85 h.x106
  let x163 := B fun u => h.t 123 20 rfl x123 x143 u
  let x172 := B fun u => h.t 68 52 rfl x68 h.x120 u
  let x180 := B fun u => h.t 106 37 rfl h.x106 x143 u
  let x188 := R fun u => h.l 76 8 rfl h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u
  let x174 := B fun u => s14 h u x161 x163 x188
  let x184 := B fun u => h.t 106 39 rfl h.x106 x145 u
  let x204 := B fun u => h.t 68 68 rfl x68 h.x136 u
  let x194 := R fun u => h.l 64 10 rfl x64 h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 x184 u x204
  let x4 := B fun u => h.t 4 95 rfl u x99 x194
  let x18 := B fun u => h.t 18 88 rfl u h.x106 x194
  let x32 := B fun u => h.t 32 53 rfl u x85 h.x138
  let x46 := B fun u => h.t 46 74 rfl u h.x120 x194
  let x88 := B fun u => h.t 88 50 rfl u h.x138 x188
  let x69 := B fun u => h.t 69 37 rfl u h.x106 x143
  let x91 := B fun u => s4 h x147 x155 u x94 x123 x97 x101 x125 x133 x141
  let x47 := B fun u => h.t 47 38 rfl u x85 x123
  let x25 := B fun u => h.t 25 60 rfl u x85 x145
  let x58 := B fun u => h.t 58 65 rfl u x123 x188
  let x80 := R fun u => s13 h x194 x135 x94 x144 x84 x69 x99 x91 x188 x47 x32 x25 x58 u
  let x158 := B fun u => h.t 80 39 rfl x80 h.x119 u
  let x200 := B fun u => h.t 188 6 rfl x188 x194 u
  h.l 4 14 rfl x4 x18 x32 x46 x60 h.x74 x88 h.x102 h.x116 h.x130 x144 x158 x172 h.x186 x200

theorem s16 (h : Fixed r) : r 64=false → r 94=false → r 184=false → r 144=false → r 84=false → r 174=false → r 54=false → r 204=false → False :=
  fun x64 x94 x184 x144 x84 x174 x54 x204 =>
  let x44 := R fun u => h.l 44 10 rfl u x54 x64 h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 x184
  let x194 := R fun u => h.l 64 10 rfl x64 h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 x184 u x204
  h.t 44 75 rfl x44 h.x119 x194

theorem s17 (h : Fixed r) : r 68=true → r 133=false → r 125=false → r 89=false → r 141=false → r 101=false → r 67=false → r 184=false → r 84=false → r 174=false → r 193=false → r 54=false → False :=
  fun x68 x133 x125 x89 x141 x101 x67 x184 x84 x174 x193 x54 =>
  let x94 := B fun u => h.t 68 26 rfl x68 u h.x120
  let x144 := B fun u => h.t 68 38 rfl x68 h.x106 u
  let x204 := B fun u => h.t 68 68 rfl x68 h.x136 u
  let x64 := R fun u => s16 h u x94 x184 x144 x84 x174 x54 x204
  let x85 := B fun u => h.t 64 21 rfl x64 u h.x106
  let x105 := B fun u => h.t 68 37 rfl x68 u h.x142
  let x97 := R fun u => h.l 85 4 rfl x85 x89 h.x93 u x101 x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141
  let x175 := R fun u => h.l 67 9 rfl x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 u x184 x193
  h.t 97 39 rfl x97 h.x136 x175

set_option maxHeartbeats 800000 in
theorem s18 (h : Fixed r) : r 94=false → r 125=false → r 133=false → r 155=false → r 135=false → r 147=false → r 127=false → r 144=false → False :=
  fun x94 x125 x133 x155 x135 x147 x127 x144 =>
  let x123 := R fun u => h.l 121 1 rfl h.x121 h.x122 u h.x124 x125 h.x126 x127 h.x128 h.x129 h.x130 h.x131 h.x132 x133 h.x134 x135
  let x141 := B fun u => s8 h u x133 x155 x94 x125 x123
  let x149 := B fun u => h.t 123 13 rfl x123 h.x136 u
  let x161 := B fun u => h.t 123 19 rfl x123 h.x142 u
  let x145 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 u x149 h.x153 h.x157 x161 h.x165
  let x184 := B fun u => h.t 106 39 rfl h.x106 x145 u
  let x84 := B fun u => s11 h x125 x133 x144 x155 x135 x94 x147 x127 u
  let x143 := B fun u => s15 h x84 x144 x94 x135 x123 x125 x133 x155 x147 u
  let x158 := R fun u => h.l 122 3 rfl h.x122 x125 h.x128 h.x131 h.x134 h.x137 h.x140 x143 h.x146 x149 h.x152 x155 u x161 h.x164
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x89 := B fun u => h.t 89 17 rfl u h.x106 x123
  let x101 := B fun u => h.t 101 22 rfl u x123 x145
  let x67 := B fun u => h.t 67 39 rfl u h.x106 x145
  let x193 := B fun u => h.t 123 35 rfl x123 x158 u
  let x68 := B fun u => s17 h u x133 x125 x89 x141 x101 x67 x184 x84 x174 x193 x54
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x86 := R fun u => h.l 68 6 rfl x68 h.x74 x80 u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152
  let x204 := B fun u => h.t 86 59 rfl x86 x145 u
  let x64 := R fun u => s16 h u x94 x184 x144 x84 x174 x54 x204
  let x22 := B fun u => h.t 22 42 rfl u x64 h.x106
  let x60 := R fun u => h.l 52 8 rfl h.x52 u x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x83 := B fun u => h.t 60 23 rfl x60 u h.x106
  let x90 := B fun u => h.t 60 30 rfl x60 u h.x120
  let x160 := B fun u => h.t 86 37 rfl x86 x123 u
  let x167 := B fun u => h.t 123 22 rfl x123 x145 u
  let x97 := R fun u => h.l 76 7 rfl h.x76 x83 x90 u h.x104 h.x111 h.x118 x125 h.x132 h.x139 h.x146 h.x153 x160 x167 x174
  let x31 := B fun u => h.t 31 33 rfl u x64 x97
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x172 := R fun u => h.l 68 8 rfl x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 u x180
  let x40 := B fun u => h.t 40 66 rfl u h.x106 x172
  let x49 := B fun u => h.t 49 37 rfl u x86 x123
  let x58 := B fun u => h.t 58 39 rfl u x97 h.x136
  let x85 := B fun u => h.t 64 21 rfl x64 u h.x106
  h.l 22 9 rfl x22 x31 x40 x49 x58 x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148

theorem s19 (h : Fixed r) : r 155=false → r 133=false → r 135=false → r 94=false → r 147=false → r 127=false → r 125=false → False :=
  fun x155 x133 x135 x94 x147 x127 x125 =>
  let x144 := R fun u => s18 h x94 x125 x133 x155 x135 x147 x127 u
  let x143 := B fun u => h.t 142 1 rfl h.x142 u x144
  let x123 := R fun u => h.l 121 1 rfl h.x121 h.x122 u h.x124 x125 h.x126 x127 h.x128 h.x129 h.x130 h.x131 h.x132 x133 h.x134 x135
  let x149 := B fun u => h.t 123 13 rfl x123 h.x136 u
  let x161 := B fun u => h.t 123 19 rfl x123 h.x142 u
  let x158 := R fun u => h.l 122 3 rfl h.x122 x125 h.x128 h.x131 h.x134 h.x137 h.x140 x143 h.x146 x149 h.x152 x155 u x161 h.x164
  let x172 := B fun u => h.t 144 14 rfl x144 x158 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x68 := B fun u => h.t 68 38 rfl u h.x106 x144
  let x84 := R fun u => h.l 68 8 rfl x68 h.x76 u h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  let x188 := B fun u => h.t 84 52 rfl x84 h.x136 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x86 := R fun u => h.l 68 6 rfl x68 h.x74 x80 u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152
  let x141 := B fun u => s8 h u x133 x155 x94 x125 x123
  let x169 := B fun u => h.t 119 25 rfl h.x119 x144 u
  let x145 := R fun u => h.l 113 4 rfl h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 u x149 h.x153 h.x157 x161 h.x165 x169
  let x204 := B fun u => h.t 86 59 rfl x86 x145 u
  h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 x188 x196 x204

theorem s20 (h : Fixed r) : r 194=true → r 125=true → r 32=false → r 188=false → r 200=false → r 68=false → r 158=true → False :=
  fun x194 x125 x32 x188 x200 x68 x158 =>
  let x44 := B fun u => h.t 44 75 rfl u h.x119 x194
  let x56 := B fun u => h.t 56 69 rfl u x125 x194
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x176 := B fun u => h.t 158 18 rfl x158 u x194
  h.l 32 12 rfl x32 x44 x56 x68 x80 h.x92 h.x104 h.x116 h.x128 h.x140 h.x152 h.x164 x176 x188 x200

theorem s21 (h : Fixed r) : r 184=false → r 62=false → r 188=false → r 192=false → r 200=false → r 204=false → r 68=false → r 196=false → r 80=false → r 54=false → r 202=false → r 206=false → r 208=false → r 78=false → r 66=false → r 194=false → False :=
  fun x184 x62 x188 x192 x200 x204 x68 x196 x80 x54 x202 x206 x208 x78 x66 x194 =>
  let x86 := R fun u => h.l 68 6 rfl x68 h.x74 x80 u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152
  let x190 := B fun u => h.t 86 52 rfl x86 h.x138 u
  let x182 := R fun u => h.l 182 2 rfl u x184 h.x186 x188 x190 x192 x194 x196 h.x198 x200 x202 x204 x206 x208 h.x210
  let x56 := B fun u => h.t 56 63 rfl u h.x119 x182
  let x58 := B fun u => h.t 58 62 rfl u h.x120 x182
  let x212 := R fun u => h.l 184 2 rfl x184 h.x186 x188 x190 x192 x194 x196 h.x198 x200 x202 x204 x206 x208 h.x210 u
  let x60 := B fun u => h.t 60 76 rfl u h.x136 x212
  let x64 := B fun u => h.t 64 74 rfl u h.x138 x212
  let x72 := B fun u => h.t 72 70 rfl u h.x142 x212
  h.l 52 2 rfl h.x52 x54 x56 x58 x60 x62 x64 x66 x68 h.x70 x72 h.x74 h.x76 x78 x80

theorem s22 (h : Fixed r) : r 149=true → r 84=true → r 204=false → r 196=false → r 86=true → r 202=false → r 206=false → r 208=false → r 194=false → False :=
  fun x149 x84 x204 x196 x86 x202 x206 x208 x194 =>
  let x188 := B fun u => h.t 84 52 rfl x84 h.x136 u
  let x190 := B fun u => h.t 86 52 rfl x86 h.x138 u
  let x192 := B fun u => h.t 106 43 rfl h.x106 x149 u
  let x200 := B fun u => h.t 84 58 rfl x84 h.x142 u
  let x212 := B fun u => h.t 86 63 rfl x86 x149 u
  let x214 := B fun u => h.t 84 65 rfl x84 x149 u
  h.l 186 2 rfl h.x186 x188 x190 x192 x194 x196 h.x198 x200 x202 x204 x206 x208 h.x210 x212 x214

set_option maxHeartbeats 800000 in
theorem s23 (h : Fixed r) : r 147=false → r 135=false → r 155=false → r 161=false → r 84=true → r 204=false → r 68=false → r 125=true → r 158=true → False :=
  fun x147 x135 x155 x161 x84 x204 x68 x125 x158 =>
  let x62 := B fun u => h.t 62 22 rfl u x84 h.x106
  let x188 := B fun u => h.t 84 52 rfl x84 h.x136 u
  let x192 := B fun u => h.t 84 54 rfl x84 h.x138 u
  let x200 := B fun u => h.t 84 58 rfl x84 h.x142 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x172 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 u x180 x188 x196 x204
  let x202 := B fun u => h.t 142 30 rfl h.x142 x172 u
  let x206 := B fun u => h.t 138 34 rfl h.x138 x172 u
  let x208 := B fun u => h.t 136 36 rfl h.x136 x172 u
  let x78 := B fun u => h.t 78 47 rfl u x125 x172
  let x66 := B fun u => h.t 66 53 rfl u h.x119 x172
  let x32 := B fun u => h.t 32 52 rfl u x84 h.x136
  let x194 := B fun u => s20 h u x125 x32 x188 x200 x68 x158
  let x184 := R fun u => s21 h u x62 x188 x192 x200 x204 x68 x196 x80 x54 x202 x206 x208 x78 x66 x194
  let x145 := B fun u => h.t 106 39 rfl h.x106 u x184
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x160 := B fun u => h.t 136 24 rfl h.x136 u x184
  let x86 := R fun u => h.l 68 6 rfl x68 h.x74 x80 u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152
  let x149 := B fun u => s22 h u x84 x204 x196 x86 x202 x206 x208 x194
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x163 := B fun u => h.t 142 21 rfl h.x142 u x184
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x143 := R fun u => h.l 143 1 rfl u x144 x145 h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x167 := B fun u => h.t 119 24 rfl h.x119 x143 u
  let x171 := B fun u => h.t 158 13 rfl x158 u x184
  let x173 := B fun u => h.t 143 15 rfl x143 x158 u
  let x169 := R fun u => h.l 145 2 rfl x145 x147 x149 x151 h.x153 x155 h.x157 x159 x161 x163 h.x165 x167 u x171 x173
  let x175 := B fun u => h.t 169 3 rfl x169 x172 u
  let x190 := B fun u => h.t 86 52 rfl x86 h.x138 u
  let x195 := B fun u => h.t 143 26 rfl x143 x169 u
  let x185 := R fun u => h.l 130 5 rfl h.x130 x135 h.x140 x145 x150 x155 x160 h.x165 h.x170 x175 x180 u x190 x195 x200
  let x43 := B fun u => h.t 43 41 rfl u x84 x125
  let x56 := B fun u => h.t 56 64 rfl u h.x120 x184
  let x69 := B fun u => h.t 69 37 rfl u h.x106 x143
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x95 := B fun u => h.t 84 11 rfl x84 u h.x106
  let x199 := B fun u => h.t 169 15 rfl x169 x184 u
  let x212 := R fun u => h.l 30 13 rfl h.x30 x43 x56 x69 x82 x95 h.x108 h.x121 h.x134 x147 x160 x173 h.x186 x199 u
  h.t 158 27 rfl x158 x185 x212

theorem s24 (h : Fixed r) : r 184=true → r 155=false → r 147=false → r 151=false → r 159=false → r 158=false → r 149=false → False :=
  fun x184 x155 x147 x151 x159 x158 x149 =>
  let x160 := B fun u => h.t 136 24 rfl h.x136 u x184
  let x161 := B fun u => h.t 138 23 rfl h.x138 u x184
  let x150 := R fun u => h.l 147 1 rfl x147 h.x148 x149 u x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159 x160 x161
  let x163 := B fun u => h.t 142 21 rfl h.x142 u x184
  let x162 := R fun u => h.l 152 1 rfl h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159 x160 x161 u x163 h.x164 h.x165 h.x166
  h.t 138 12 rfl h.x138 x150 x162

theorem s25 (h : Fixed r) : r 182=true → r 155=false → r 161=false → r 158=false → r 149=false → False :=
  fun x182 x155 x161 x158 x149 =>
  let x151 := B fun u => h.t 120 31 rfl h.x120 u x182
  let x159 := B fun u => h.t 136 23 rfl h.x136 u x182
  let x160 := B fun u => h.t 138 22 rfl h.x138 u x182
  let x162 := B fun u => h.t 142 20 rfl h.x142 u x182
  let x150 := R fun u => h.l 148 1 rfl h.x148 x149 u x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159 x160 x161 x162
  let x163 := R fun u => h.l 152 1 rfl h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159 x160 x161 x162 u h.x164 h.x165 h.x166
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  h.t 150 13 rfl x150 x163 x176

theorem s26 (h : Fixed r) : r 84=true → r 158=false → r 174=false → r 194=false → r 149=false → r 135=false → r 147=false → r 151=false → r 155=false → r 159=false → r 161=false → r 150=true → False :=
  fun x84 x158 x174 x194 x149 x135 x147 x151 x155 x159 x161 x150 =>
  let x143 := B fun u => h.t 136 7 rfl h.x136 u x150
  let x167 := R fun u => h.l 128 3 rfl h.x128 h.x131 h.x134 h.x137 h.x140 x143 h.x146 x149 h.x152 x155 x158 x161 h.x164 u h.x170
  let x133 := B fun u => h.t 133 17 rfl u x150 x167
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x141 := B fun u => h.t 106 35 rfl h.x106 u x176
  let x145 := R fun u => h.l 133 2 rfl x133 x135 h.x137 h.x139 x141 x143 u x147 x149 x151 h.x153 x155 h.x157 x159 x161
  let x162 := B fun u => h.t 138 12 rfl h.x138 x150 u
  let x182 := B fun u => s25 h u x155 x161 x158 x149
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x190 := B fun u => h.t 86 52 rfl x86 h.x138 u
  let x202 := B fun u => h.t 150 26 rfl x150 x176 u
  let x214 := B fun u => h.t 86 64 rfl x86 x150 u
  let x206 := R fun u => h.l 158 4 rfl x158 x162 h.x166 h.x170 x174 h.x178 x182 h.x186 x190 x194 h.x198 x202 u h.x210 x214
  h.t 84 61 rfl x84 x145 x206

theorem s27 (h : Fixed r) : r 204=false → r 135=false → r 147=false → r 125=true → r 158=false → r 155=false → r 161=false → r 84=true → r 174=false → r 194=false → r 149=false → False :=
  fun x204 x135 x147 x125 x158 x155 x161 x84 x174 x194 x149 =>
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x150 := B fun u => s26 h x84 x158 x174 x194 x149 x135 x147 x151 x155 x159 x161 u
  let x145 := R fun u => h.l 145 1 rfl u h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159
  let x105 := B fun u => h.t 105 20 rfl u x125 x145
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x160 := R fun u => h.l 147 1 rfl x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159 u x161
  let x123 := B fun u => h.t 86 37 rfl x86 u x160
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x141 := B fun u => h.t 106 35 rfl h.x106 u x176
  let x171 := B fun u => h.t 119 26 rfl h.x119 x145 u
  let x99 := R fun u => h.l 87 6 rfl x87 h.x93 u x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 x171
  let x78 := B fun u => h.t 78 41 rfl u h.x119 x160
  let x168 := B fun u => h.t 160 8 rfl x160 u x176
  let x195 := B fun u => h.t 125 35 rfl x125 x160 u
  let x177 := R fun u => h.l 78 9 rfl x78 x87 h.x96 x105 h.x114 x123 h.x132 x141 x150 x159 x168 u h.x186 x195 x204
  h.t 99 39 rfl x99 h.x138 x177

theorem s28 (h : Fixed r) : r 149=true → r 155=false → r 125=true → r 95=false → r 204=false → r 161=false → r 158=false → r 85=false → r 88=false → False :=
  fun x149 x155 x125 x95 x204 x161 x158 x85 x88 =>
  let x123 := B fun u => h.t 123 13 rfl u h.x136 x149
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x179 := B fun u => h.t 119 30 rfl h.x119 x149 u
  let x172 := R fun u => h.l 88 7 rfl x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151 x158 h.x165 u x179 h.x186
  let x78 := B fun u => h.t 78 47 rfl u x125 x172
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x141 := B fun u => h.t 106 35 rfl h.x106 u x176
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x160 := B fun u => h.t 138 11 rfl h.x138 x149 u
  let x162 := B fun u => h.t 136 13 rfl h.x136 x149 u
  let x163 := R fun u => h.l 152 1 rfl h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159 x160 x161 x162 u h.x164 h.x165 h.x166
  let x150 := B fun u => h.t 150 13 rfl u x163 x176
  let x168 := B fun u => h.t 168 4 rfl u x172 x176
  let x177 := B fun u => h.t 149 14 rfl x149 x163 u
  let x195 := B fun u => h.t 149 23 rfl x149 x172 u
  let x105 := R fun u => h.l 78 9 rfl x78 x87 h.x96 u h.x114 x123 h.x132 x141 x150 x159 x168 x177 h.x186 x195 x204
  let x63 := B fun u => h.t 63 43 rfl u h.x106 x149
  let x173 := B fun u => h.t 125 24 rfl x125 x149 u
  let x184 := B fun u => h.t 142 21 rfl h.x142 x163 u
  let x206 := B fun u => h.t 138 34 rfl h.x138 x172 u
  let x107 := R fun u => h.e 63 11 rfl x63 h.x74 x85 h.x96 u h.x118 h.x129 h.x140 x151 x162 x173 x184 x195 x206
  h.t 105 1 rfl x105 h.x106 x107

theorem s29 (h : Fixed r) : r 204=false → r 125=true → r 147=false → r 155=false → r 161=false → r 135=false → r 84=true → r 174=false → r 158=false → False :=
  fun x204 x125 x147 x155 x161 x135 x84 x174 x158 =>
  let x95 := B fun u => h.t 84 11 rfl x84 u h.x106
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x85 := B fun u => h.t 84 1 rfl x84 u x86
  let x88 := B fun u => h.t 84 2 rfl x84 x86 u
  let x149 := B fun u => s28 h u x155 x125 x95 x204 x161 x158 x85 x88
  let x194 := R fun u => s27 h x204 x135 x147 x125 x158 x155 x161 x84 x174 u x149
  let x78 := B fun u => h.t 78 58 rfl u h.x136 x194
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x150 := B fun u => h.t 106 44 rfl h.x106 u x194
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x145 := R fun u => h.l 145 1 rfl u h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159
  let x105 := B fun u => h.t 105 20 rfl u x125 x145
  let x160 := R fun u => h.l 147 1 rfl x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159 u x161
  let x123 := B fun u => h.t 86 37 rfl x86 u x160
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x141 := B fun u => h.t 106 35 rfl h.x106 u x176
  let x168 := B fun u => h.t 142 26 rfl h.x142 u x194
  let x177 := B fun u => h.t 160 17 rfl x160 u x194
  let x195 := B fun u => h.t 125 35 rfl x125 x160 u
  h.l 78 9 rfl x78 x87 h.x96 x105 h.x114 x123 h.x132 x141 x150 x159 x168 x177 h.x186 x195 x204

theorem s30 (h : Fixed r) : r 204=false → r 155=false → r 135=false → r 147=false → r 84=true → r 125=true → r 161=false → r 158=true → False :=
  fun x204 x155 x135 x147 x84 x125 x161 x158 =>
  let x68 := R fun u => s23 h x147 x135 x155 x161 x84 x204 u x125 x158
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x188 := B fun u => h.t 84 52 rfl x84 h.x136 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x172 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 u x180 x188 x196 x204
  h.t 68 52 rfl x68 h.x120 x172

theorem s31 (h : Fixed r) : r 150=false → r 155=false → r 147=false → r 125=true → r 204=false → r 161=false → r 158=false → r 174=true → r 149=false → False :=
  fun x150 x155 x147 x125 x204 x161 x158 x174 x149 =>
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x160 := R fun u => h.l 147 1 rfl x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159 u x161
  let x78 := B fun u => h.t 78 41 rfl u h.x119 x160
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x145 := R fun u => h.l 145 1 rfl u h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159
  let x105 := B fun u => h.t 105 20 rfl u x125 x145
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x123 := B fun u => h.t 86 37 rfl x86 u x160
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x141 := B fun u => h.t 106 35 rfl h.x106 u x176
  let x168 := B fun u => h.t 160 8 rfl x160 u x176
  let x167 := B fun u => h.t 160 7 rfl x160 u x174
  let x143 := R fun u => h.l 128 3 rfl h.x128 h.x131 h.x134 h.x137 h.x140 u h.x146 x149 h.x152 x155 x158 x161 h.x164 x167 h.x170
  let x177 := B fun u => h.t 143 17 rfl x143 x160 u
  let x195 := B fun u => h.t 125 35 rfl x125 x160 u
  h.l 78 9 rfl x78 x87 h.x96 x105 h.x114 x123 h.x132 x141 x150 x159 x168 x177 h.x186 x195 x204

theorem s32 (h : Fixed r) : r 161=false → r 155=false → r 135=false → r 147=false → r 125=true → r 84=true → r 204=false → False :=
  fun x161 x155 x135 x147 x125 x84 x204 =>
  let x158 := B fun u => s30 h x204 x155 x135 x147 x84 x125 x161 u
  let x174 := R fun u => s29 h x204 x125 x147 x155 x161 x135 x84 u x158
  let x95 := B fun u => h.t 84 11 rfl x84 u h.x106
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x85 := B fun u => h.t 84 1 rfl x84 u x86
  let x88 := B fun u => h.t 84 2 rfl x84 x86 u
  let x149 := B fun u => s28 h u x155 x125 x95 x204 x161 x158 x85 x88
  let x150 := R fun u => s31 h u x155 x147 x125 x204 x161 x158 x174 x149
  let x143 := B fun u => h.t 136 7 rfl h.x136 u x150
  let x167 := R fun u => h.l 128 3 rfl h.x128 h.x131 h.x134 h.x137 h.x140 x143 h.x146 x149 h.x152 x155 x158 x161 h.x164 u h.x170
  let x180 := B fun u => h.t 120 30 rfl h.x120 x150 u
  let x182 := B fun u => s25 h u x155 x161 x158 x149
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x184 := B fun u => s24 h u x155 x147 x151 x159 x158 x149
  let x188 := B fun u => h.t 84 52 rfl x84 h.x136 u
  let x190 := B fun u => h.t 86 52 rfl x86 h.x138 u
  let x192 := B fun u => h.t 84 54 rfl x84 h.x138 u
  let x194 := B fun u => h.t 106 44 rfl h.x106 x150 u
  let x200 := B fun u => h.t 84 58 rfl x84 h.x142 u
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x202 := B fun u => h.t 150 26 rfl x150 x176 u
  let x206 := B fun u => h.t 142 32 rfl h.x142 x174 u
  let x196 := R fun u => h.l 178 2 rfl h.x178 x180 x182 x184 h.x186 x188 x190 x192 x194 u h.x198 x200 x202 x204 x206
  h.t 138 29 rfl h.x138 x167 x196

set_option maxHeartbeats 800000 in
theorem s33 (h : Fixed r) : r 94=false → r 147=false → r 133=false → r 155=false → r 84=true → r 158=false → r 135=false → r 125=true → r 161=true → r 145=true → False :=
  fun x94 x147 x133 x155 x84 x158 x135 x125 x161 x145 =>
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x34 := B fun u => h.t 34 52 rfl u x86 h.x138
  let x67 := B fun u => h.t 67 39 rfl u h.x106 x145
  let x88 := B fun u => h.t 84 2 rfl x84 x86 u
  let x95 := B fun u => h.t 84 11 rfl x84 u h.x106
  let x123 := B fun u => h.t 123 19 rfl u h.x142 x161
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x81 := R fun u => h.l 67 7 rfl x67 h.x74 u x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151 x158 h.x165
  let x56 := B fun u => h.t 56 25 rfl u x81 h.x106
  let x78 := B fun u => h.t 78 3 rfl u x81 x84
  let x89 := B fun u => h.t 89 36 rfl u x125 x161
  let x177 := B fun u => h.t 145 16 rfl x145 x161 u
  let x188 := B fun u => h.t 84 52 rfl x84 h.x136 u
  let x45 := R fun u => h.l 34 11 rfl x34 u x56 x67 x78 x89 h.x100 h.x111 h.x122 x133 x144 x155 h.x166 x177 x188
  let x4 := B fun u => h.t 4 41 rfl u x45 x86
  let x17 := B fun u => h.t 17 64 rfl u x81 x145
  let x43 := B fun u => h.t 43 41 rfl u x84 x125
  let x105 := B fun u => h.t 105 20 rfl u x125 x145
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x141 := B fun u => h.t 106 35 rfl h.x106 u x176
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x171 := B fun u => h.t 119 26 rfl h.x119 x145 u
  let x99 := R fun u => h.l 93 6 rfl h.x93 u x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 x171 x177
  let x69 := B fun u => h.t 69 15 rfl u x84 x99
  let x82 := B fun u => h.t 82 2 rfl u x84 x86
  let x173 := B fun u => h.t 99 37 rfl x99 h.x136 u
  let x160 := R fun u => h.l 4 13 rfl x4 x17 h.x30 x43 x56 x69 x82 x95 h.x108 h.x121 h.x134 x147 u x173 h.x186
  let x85 := B fun u => h.t 84 1 rfl x84 u x86
  let x184 := B fun u => h.t 106 39 rfl h.x106 x145 u
  let x193 := B fun u => h.t 45 74 rfl x45 h.x119 u
  let x202 := B fun u => h.t 120 41 rfl h.x120 x161 u
  let x175 := R fun u => h.l 76 9 rfl h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 u x184 x193 x202
  h.t 145 15 rfl x145 x160 x175

theorem s34 (h : Fixed r) : r 204=false → r 125=true → r 135=false → r 133=false → r 147=false → r 155=false → r 94=false → r 84=true → r 158=false → False :=
  fun x204 x125 x135 x133 x147 x155 x94 x84 x158 =>
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x88 := B fun u => h.t 84 2 rfl x84 x86 u
  let x95 := B fun u => h.t 84 11 rfl x84 u h.x106
  let x161 := R fun u => s32 h u x155 x135 x147 x125 x84 x204
  let x123 := B fun u => h.t 123 19 rfl u h.x142 x161
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x141 := B fun u => h.t 106 35 rfl h.x106 u x176
  let x143 := B fun u => h.t 125 18 rfl x125 u x161
  let x145 := B fun u => s33 h x94 x147 x133 x155 x84 x158 x135 x125 x161 u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x149 := R fun u => h.l 131 2 rfl h.x131 x133 x135 h.x137 h.x139 x141 x143 x145 x147 u x151 h.x153 x155 h.x157 x159
  let x179 := B fun u => h.t 119 30 rfl h.x119 x149 u
  let x172 := R fun u => h.l 88 7 rfl x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151 x158 h.x165 u x179 h.x186
  let x78 := B fun u => h.t 78 47 rfl u x125 x172
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x63 := B fun u => h.t 63 43 rfl u h.x106 x149
  let x85 := B fun u => h.t 84 1 rfl x84 u x86
  let x162 := B fun u => h.t 136 13 rfl h.x136 x149 u
  let x173 := B fun u => h.t 125 24 rfl x125 x149 u
  let x184 := B fun u => h.t 138 23 rfl h.x138 x161 u
  let x195 := B fun u => h.t 149 23 rfl x149 x172 u
  let x206 := B fun u => h.t 138 34 rfl h.x138 x172 u
  let x107 := R fun u => h.e 63 11 rfl x63 h.x74 x85 h.x96 u h.x118 h.x129 h.x140 x151 x162 x173 x184 x195 x206
  let x105 := B fun u => h.t 105 1 rfl u h.x106 x107
  let x150 := B fun u => h.t 150 11 rfl u x161 x172
  let x168 := B fun u => h.t 168 4 rfl u x172 x176
  let x177 := B fun u => h.t 107 35 rfl x107 h.x142 u
  h.l 78 9 rfl x78 x87 h.x96 x105 h.x114 x123 h.x132 x141 x150 x159 x168 x177 h.x186 x195 x204

theorem s35 (h : Fixed r) : r 125=true → r 135=false → r 133=false → r 147=false → r 155=false → r 94=false → r 84=true → r 204=false → False :=
  fun x125 x135 x133 x147 x155 x94 x84 x204 =>
  let x161 := R fun u => s32 h u x155 x135 x147 x125 x84 x204
  let x184 := B fun u => h.t 138 23 rfl h.x138 x161 u
  let x62 := B fun u => h.t 62 22 rfl u x84 h.x106
  let x188 := B fun u => h.t 84 52 rfl x84 h.x136 u
  let x192 := B fun u => h.t 84 54 rfl x84 h.x138 u
  let x200 := B fun u => h.t 84 58 rfl x84 h.x142 u
  let x158 := R fun u => s34 h x204 x125 x135 x133 x147 x155 x94 x84 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x172 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 u x180 x188 x196 x204
  let x68 := B fun u => h.t 68 52 rfl u h.x120 x172
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x202 := B fun u => h.t 120 41 rfl h.x120 x161 u
  let x206 := B fun u => h.t 138 34 rfl h.x138 x172 u
  let x208 := B fun u => h.t 136 36 rfl h.x136 x172 u
  let x78 := B fun u => h.t 78 47 rfl u x125 x172
  let x66 := B fun u => h.t 66 53 rfl u h.x119 x172
  let x194 := R fun u => s21 h x184 x62 x188 x192 x200 x204 x68 x196 x80 x54 x202 x206 x208 x78 x66 u
  let x32 := B fun u => h.t 32 52 rfl u x84 h.x136
  s20 h x194 x125 x32 x188 x200 x68 x158

theorem s36 (h : Fixed r) : r 149=true → r 133=false → r 94=false → r 125=true → r 95=false → r 62=false → r 49=false → r 86=true → r 85=false → r 88=false → r 145=false → r 10=false → False :=
  fun x149 x133 x94 x125 x95 x62 x49 x86 x85 x88 x145 x10 =>
  let x91 := B fun u => h.t 91 29 rfl u h.x120 x149
  let x23 := B fun u => h.t 23 63 rfl u x86 x149
  let x101 := B fun u => h.t 101 24 rfl u x125 x149
  let x127 := B fun u => h.t 127 11 rfl u h.x138 x149
  let x179 := B fun u => h.t 119 30 rfl h.x119 x149 u
  let x192 := B fun u => h.t 106 43 rfl h.x106 x149 u
  let x75 := R fun u => h.l 10 13 rfl x10 x23 h.x36 x49 x62 u x88 x101 h.x114 x127 h.x140 h.x153 h.x166 x179 x192
  let x97 := B fun u => h.t 75 11 rfl x75 x86 u
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x163 := B fun u => h.t 75 44 rfl x75 h.x119 u
  let x79 := R fun u => h.l 79 6 rfl u x85 x91 x97 h.x103 h.x109 h.x115 h.x121 x127 x133 h.x139 x145 x151 h.x157 x163
  let x99 := R fun u => s1 h x91 x95 x94 x97 u x101
  h.t 79 20 rfl x79 x99 h.x119

theorem s37 (h : Fixed r) : r 101=true → r 127=false → r 125=true → r 84=true → r 72=false → r 107=false → r 97=false → False :=
  fun x101 x127 x125 x84 x72 x107 x97 =>
  let x67 := B fun u => h.t 67 17 rfl u x84 x101
  let x77 := B fun u => h.t 77 24 rfl u x101 x125
  let x82 := B fun u => h.t 82 19 rfl u x101 h.x120
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  h.l 67 5 rfl x67 x72 x77 x82 x87 h.x92 x97 h.x102 x107 h.x112 h.x117 h.x122 x127 h.x132 h.x137

theorem s38 (h : Fixed r) : r 91=false → r 133=false → r 94=false → r 127=false → r 151=false → r 95=false → r 86=true → r 85=false → r 145=false → r 97=false → r 101=false → False :=
  fun x91 x133 x94 x127 x151 x95 x86 x85 x145 x97 x101 =>
  let x99 := R fun u => s1 h x91 x95 x94 x97 u x101
  let x73 := B fun u => h.t 73 13 rfl u x86 x99
  let x79 := R fun u => h.l 73 6 rfl x73 u x85 x91 x97 h.x103 h.x109 h.x115 h.x121 x127 x133 h.x139 x145 x151 h.x157
  h.t 79 20 rfl x79 x99 h.x119

theorem s39 (h : Fixed r) : r 99=true → r 125=true → r 84=true → r 80=false → r 72=false → r 68=false → r 69=false → r 91=true → r 75=false → False :=
  fun x99 x125 x84 x80 x72 x68 x69 x91 x75 =>
  let x48 := B fun u => h.t 48 36 rfl u x84 h.x120
  let x86 := R fun u => h.l 68 6 rfl x68 h.x74 x80 u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152
  let x53 := B fun u => h.t 53 33 rfl u x86 h.x119
  let x63 := B fun u => h.t 63 28 rfl u x91 h.x119
  let x73 := B fun u => h.t 73 26 rfl u x99 x125
  let x78 := B fun u => h.t 78 21 rfl u x99 h.x120
  let x83 := B fun u => h.t 83 8 rfl u x91 x99
  let x88 := B fun u => h.t 84 2 rfl x84 x86 u
  let x58 := R fun u => h.l 48 5 rfl x48 x53 u x63 x68 x73 x78 x83 x88 h.x93 h.x98 h.x103 h.x108 h.x113 h.x118
  let x77 := B fun u => h.t 77 7 rfl u x84 x91
  let x79 := B fun u => h.t 79 20 rfl u x99 h.x119
  let x81 := B fun u => h.t 81 5 rfl u x86 x91
  let x82 := B fun u => h.t 82 2 rfl u x84 x86
  let x71 := R fun u => h.l 69 1 rfl x69 h.x70 u x72 x73 h.x74 x75 h.x76 x77 x78 x79 x80 x81 x82 x83
  h.t 58 13 rfl x58 x71 x84

theorem s40 (h : Fixed r) : r 99=false → r 135=false → r 147=false → r 159=false → r 87=false → r 144=false → r 171=false → r 162=false → r 72=false → r 180=false → r 54=false → r 143=true → r 81=false → r 105=false → r 63=false → r 193=false → r 24=false → r 67=true → r 50=false → False :=
  fun x99 x135 x147 x159 x87 x144 x171 x162 x72 x180 x54 x143 x81 x105 x63 x193 x24 x67 x50 =>
  let x141 := B fun u => h.t 141 1 rfl u h.x142 x143
  let x123 := R fun u => h.l 87 6 rfl x87 h.x93 x99 x105 h.x111 h.x117 u h.x129 x135 x141 x147 h.x153 x159 h.x165 x171
  let x11 := B fun u => h.t 11 56 rfl u x67 x123
  let x90 := R fun u => h.l 54 9 rfl x54 x63 x72 x81 u x99 h.x108 h.x117 h.x126 x135 x144 h.x153 x162 x171 x180
  let x37 := B fun u => h.t 37 53 rfl u x90 x143
  let x167 := B fun u => h.t 119 24 rfl h.x119 x143 u
  let x89 := R fun u => h.l 11 13 rfl x11 x24 x37 x50 x63 h.x76 u h.x102 h.x115 h.x128 x141 h.x154 x167 x180 x193
  h.t 89 17 rfl x89 h.x106 x123

set_option maxHeartbeats 800000 in
theorem s41 (h : Fixed r) : r 127=false → r 84=true → r 135=false → r 147=false → r 133=false → r 94=false → r 155=false → r 158=true → False :=
  fun x127 x84 x135 x147 x133 x94 x155 x158 =>
  let x125 := R fun u => s19 h x155 x133 x135 x94 x147 x127 u
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x95 := B fun u => h.t 84 11 rfl x84 u h.x106
  let x204 := R fun u => s35 h x125 x135 x133 x147 x155 x94 x84 u
  let x68 := B fun u => h.t 68 68 rfl u h.x136 x204
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x86 := R fun u => h.l 68 6 rfl x68 h.x74 x80 u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152
  let x85 := B fun u => h.t 84 1 rfl x84 u x86
  let x145 := B fun u => h.t 86 59 rfl x86 u x204
  let x144 := B fun u => h.t 84 60 rfl x84 u x204
  let x62 := B fun u => h.t 62 22 rfl u x84 h.x106
  let x49 := B fun u => h.t 49 35 rfl u x84 h.x119
  let x88 := B fun u => h.t 84 2 rfl x84 x86 u
  let x10 := B fun u => h.t 10 74 rfl u x84 x158
  let x149 := B fun u => s36 h u x133 x94 x125 x95 x62 x49 x86 x85 x88 x145 x10
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x143 := R fun u => h.l 143 1 rfl u x144 x145 h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x97 := B fun u => h.t 97 23 rfl u h.x120 x143
  let x72 := B fun u => h.t 72 66 rfl u h.x138 x204
  let x107 := B fun u => h.t 107 18 rfl u x125 x143
  let x101 := B fun u => s37 h u x127 x125 x84 x72 x107 x97
  let x91 := R fun u => s38 h u x133 x94 x127 x151 x95 x86 x85 x145 x97 x101
  let x63 := B fun u => h.t 63 28 rfl u x91 h.x119
  let x40 := B fun u => h.t 40 51 rfl u x91 h.x142
  let x53 := B fun u => h.t 53 33 rfl u x86 h.x119
  let x66 := B fun u => h.t 66 20 rfl u x86 h.x106
  let x57 := B fun u => h.t 57 34 rfl u x91 x125
  let x77 := B fun u => h.t 77 7 rfl u x84 x91
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x67 := R fun u => h.l 57 5 rfl x57 x62 u x72 x77 x82 x87 h.x92 x97 h.x102 x107 h.x112 h.x117 h.x122 x127
  let x79 := B fun u => h.t 67 12 rfl x67 u x91
  let x105 := B fun u => h.t 91 14 rfl x91 u h.x119
  let x183 := B fun u => h.t 67 58 rfl x67 x125 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x209 := B fun u => h.t 67 71 rfl x67 h.x138 u
  let x27 := R fun u => h.l 27 13 rfl u x40 x53 x66 x79 h.x92 x105 h.x118 h.x131 x144 h.x157 h.x170 x183 x196 x209
  let x73 := B fun u => h.t 27 46 rfl x27 u h.x119
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x171 := B fun u => h.t 138 33 rfl h.x138 u x204
  let x162 := B fun u => h.t 120 42 rfl h.x120 u x204
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x81 := B fun u => h.t 81 5 rfl u x86 x91
  let x193 := B fun u => h.t 91 51 rfl x91 h.x142 u
  let x24 := B fun u => h.t 24 67 rfl u x91 x158
  let x50 := B fun u => h.t 50 17 rfl u x67 x84
  let x99 := R fun u => s40 h u x135 x147 x159 x87 x144 x171 x162 x72 x180 x54 x143 x81 x105 x63 x193 x24 x67 x50
  let x78 := B fun u => h.t 78 21 rfl u x99 h.x120
  let x83 := B fun u => h.t 67 16 rfl x67 u x99
  let x69 := B fun u => h.t 69 37 rfl u h.x106 x143
  let x75 := R fun u => s39 h x99 x125 x84 x80 x72 x68 x69 x91 u
  let x123 := B fun u => h.t 75 24 rfl x75 x99 u
  h.l 63 5 rfl x63 x68 x73 x78 x83 x88 h.x93 h.x98 h.x103 h.x108 h.x113 h.x118 x123 h.x128 x133

theorem s42 (h : Fixed r) : r 149=false → r 133=false → r 155=false → r 135=false → r 147=false → r 151=false → r 159=false → r 145=false → r 158=false → False :=
  fun x149 x133 x155 x135 x147 x151 x159 x145 x158 =>
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x141 := B fun u => h.t 106 35 rfl h.x106 u x176
  let x150 := R fun u => h.l 145 1 rfl x145 h.x146 x147 h.x148 x149 u x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159
  let x143 := B fun u => h.t 136 7 rfl h.x136 u x150
  h.l 131 2 rfl h.x131 x133 x135 h.x137 h.x139 x141 x143 x145 x147 x149 x151 h.x153 x155 h.x157 x159

theorem s43 (h : Fixed r) : r 84=true → r 133=false → r 155=false → r 135=false → r 94=false → r 147=false → r 127=false → False :=
  fun x84 x133 x155 x135 x94 x147 x127 =>
  let x125 := R fun u => s19 h x155 x133 x135 x94 x147 x127 u
  let x43 := B fun u => h.t 43 41 rfl u x84 x125
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x158 := B fun u => s41 h x127 x84 x135 x147 x133 x94 x155 u
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x204 := R fun u => s35 h x125 x135 x133 x147 x155 x94 x84 u
  let x145 := B fun u => h.t 86 59 rfl x86 u x204
  let x149 := R fun u => s42 h u x133 x155 x135 x147 x151 x159 x145 x158
  let x91 := B fun u => h.t 91 29 rfl u h.x120 x149
  let x95 := B fun u => h.t 84 11 rfl x84 u h.x106
  let x85 := B fun u => h.t 84 1 rfl x84 u x86
  let x101 := B fun u => h.t 101 24 rfl u x125 x149
  let x97 := R fun u => s38 h x91 x133 x94 x127 x151 x95 x86 x85 x145 u x101
  let x56 := B fun u => h.t 56 41 rfl u x97 h.x138
  let x19 := B fun u => h.t 19 65 rfl u x84 x149
  let x63 := B fun u => h.t 63 43 rfl u h.x106 x149
  let x62 := B fun u => h.t 62 22 rfl u x84 h.x106
  let x49 := B fun u => h.t 49 35 rfl u x84 h.x119
  let x88 := B fun u => h.t 84 2 rfl x84 x86 u
  let x10 := R fun u => s36 h x149 x133 x94 x125 x95 x62 x49 x86 x85 x88 x145 u
  let x107 := B fun u => h.t 10 97 rfl x10 u x204
  let x162 := B fun u => h.t 120 42 rfl h.x120 u x204
  let x173 := B fun u => h.t 142 31 rfl h.x142 u x204
  let x41 := R fun u => h.l 19 11 rfl x19 h.x30 u h.x52 x63 h.x74 x85 h.x96 x107 h.x118 h.x129 h.x140 x151 x162 x173
  let x69 := B fun u => h.t 41 28 rfl x41 u x97
  let x82 := B fun u => h.t 82 2 rfl u x84 x86
  let x160 := B fun u => h.t 138 11 rfl h.x138 x149 u
  let x199 := B fun u => h.t 41 79 rfl x41 h.x120 u
  let x212 := B fun u => h.t 86 63 rfl x86 x149 u
  h.l 30 13 rfl h.x30 x43 x56 x69 x82 x95 h.x108 h.x121 h.x134 x147 x160 x173 h.x186 x199 x212

theorem s44 (h : Fixed r) : r 168=true → r 135=false → r 147=false → r 151=false → r 159=false → r 87=false → r 97=true → r 149=true → r 158=false → False :=
  fun x168 x135 x147 x151 x159 x87 x97 x149 x158 =>
  let x88 := B fun u => h.t 88 9 rfl u x97 h.x106
  let x123 := B fun u => h.t 123 13 rfl u h.x136 x149
  let x144 := B fun u => h.t 120 24 rfl h.x120 u x168
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x172 := B fun u => h.t 168 4 rfl x168 u x176
  let x179 := B fun u => h.t 119 30 rfl h.x119 x149 u
  let x95 := R fun u => h.l 88 7 rfl x88 u h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151 x158 h.x165 x172 x179 h.x186
  let x99 := B fun u => h.t 95 2 rfl x95 x97 u
  let x200 := B fun u => h.t 136 32 rfl h.x136 x168 u
  let x193 := R fun u => h.l 102 7 rfl h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151 x158 h.x165 x172 x179 h.x186 u x200
  let x105 := B fun u => h.t 105 44 rfl u x149 x193
  let x141 := B fun u => h.t 97 22 rfl x97 h.x119 u
  let x171 := B fun u => h.t 149 22 rfl x149 u x193
  h.l 87 6 rfl x87 h.x93 x99 x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 x171

set_option maxHeartbeats 800000 in
theorem s45 (h : Fixed r) : r 158=false → r 135=false → r 94=false → r 147=false → r 125=true → r 84=false → r 97=true → r 149=true → False :=
  fun x158 x135 x94 x147 x125 x84 x97 x149 =>
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x58 := B fun u => h.t 58 39 rfl u x97 h.x136
  let x69 := B fun u => h.t 69 28 rfl u x97 x125
  let x91 := B fun u => h.t 91 29 rfl u h.x120 x149
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x168 := B fun u => s44 h u x135 x147 x151 x159 x87 x97 x149 x158
  let x179 := B fun u => h.t 119 30 rfl h.x119 x149 u
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x190 := B fun u => h.t 86 52 rfl x86 h.x138 u
  let x201 := B fun u => h.t 97 52 rfl x97 x149 u
  let x212 := B fun u => h.t 86 63 rfl x86 x149 u
  let x80 := R fun u => h.l 58 11 rfl x58 x69 u x91 h.x102 h.x113 h.x124 x135 h.x146 h.x157 x168 x179 x190 x201 x212
  let x24 := B fun u => h.t 24 56 rfl u x80 h.x136
  let x34 := B fun u => h.t 34 52 rfl u x86 h.x138
  let x54 := B fun u => h.t 54 26 rfl u x80 h.x106
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x64 := B fun u => h.t 64 56 rfl u h.x120 x176
  let x44 := R fun u => h.l 24 10 rfl x24 x34 u x54 x64 h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164
  let x150 := B fun u => h.t 44 53 rfl x44 x97 u
  let x160 := B fun u => h.t 138 11 rfl h.x138 x149 u
  let x162 := B fun u => h.t 136 13 rfl h.x136 x149 u
  let x172 := R fun u => h.l 144 2 rfl x144 h.x146 h.x148 x150 h.x152 h.x154 h.x156 x158 x160 x162 h.x164 h.x166 x168 h.x170 u
  let x68 := B fun u => h.t 68 52 rfl u h.x120 x172
  let x60 := R fun u => h.l 52 8 rfl h.x52 u x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x63 := B fun u => h.t 63 43 rfl u h.x106 x149
  let x78 := B fun u => h.t 78 47 rfl u x125 x172
  let x83 := B fun u => h.t 80 3 rfl x80 u x86
  let x88 := B fun u => h.t 88 9 rfl u x97 h.x106
  let x123 := B fun u => h.t 123 13 rfl u h.x136 x149
  let x73 := R fun u => h.l 58 5 rfl x58 x63 x68 u x78 x83 x88 h.x93 h.x98 h.x103 h.x108 h.x113 h.x118 x123 h.x128
  h.t 60 13 rfl x60 x73 x86

theorem s46 (h : Fixed r) : r 184=true → r 155=false → r 135=false → r 147=false → r 127=false → r 151=false → r 159=false → r 143=false → r 175=false → r 179=false → r 123=false → r 158=true → r 167=false → False :=
  fun x184 x155 x135 x147 x127 x151 x159 x143 x175 x179 x123 x158 x167 =>
  let x163 := B fun u => h.t 142 21 rfl h.x142 u x184
  let x171 := R fun u => h.l 123 4 rfl x123 x127 h.x131 x135 h.x139 x143 x147 x151 x155 x159 x163 x167 u x175 x179
  h.t 158 13 rfl x158 x171 x184

theorem s47 (h : Fixed r) : r 171=false → r 155=false → r 135=false → r 147=false → r 127=false → r 151=false → r 159=false → r 84=false → r 143=false → r 69=false → r 58=false → r 175=false → r 179=false → r 149=true → r 201=false → r 158=true → False :=
  fun x171 x155 x135 x147 x127 x151 x159 x84 x143 x69 x58 x175 x179 x149 x201 x158 =>
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x91 := B fun u => h.t 91 29 rfl u h.x120 x149
  let x123 := B fun u => h.t 123 13 rfl u h.x136 x149
  let x167 := B fun u => h.t 149 9 rfl x149 x158 u
  let x163 := R fun u => h.l 123 4 rfl x123 x127 h.x131 x135 h.x139 x143 x147 x151 x155 x159 u x167 x171 x175 x179
  let x168 := B fun u => h.t 158 5 rfl x158 x163 u
  let x190 := B fun u => h.t 136 27 rfl h.x136 x163 u
  let x212 := R fun u => h.l 58 11 rfl x58 x69 x80 x91 h.x102 h.x113 h.x124 x135 h.x146 h.x157 x168 x179 x190 x201 u
  let x60 := B fun u => h.t 60 76 rfl u h.x136 x212
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x188 := B fun u => h.t 138 25 rfl h.x138 x163 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x172 := R fun u => h.l 84 8 rfl x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 u x180 x188 x196
  let x68 := B fun u => h.t 68 52 rfl u h.x120 x172
  h.l 52 8 rfl h.x52 x60 x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164

theorem s48 (h : Fixed r) : r 94=false → r 155=false → r 135=false → r 147=false → r 127=false → r 145=false → r 133=false → r 97=true → False :=
  fun x94 x155 x135 x147 x127 x145 x133 x97 =>
  let x125 := R fun u => s19 h x155 x133 x135 x94 x147 x127 u
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x143 := B fun u => h.t 97 23 rfl x97 h.x120 u
  let x175 := B fun u => h.t 97 39 rfl x97 h.x136 u
  let x179 := B fun u => h.t 97 41 rfl x97 h.x138 u
  let x141 := B fun u => h.t 97 22 rfl x97 h.x119 u
  let x149 := R fun u => h.l 131 2 rfl h.x131 x133 x135 h.x137 h.x139 x141 x143 x145 x147 u x151 h.x153 x155 h.x157 x159
  let x123 := B fun u => h.t 97 26 rfl x97 u x149
  let x84 := B fun u => s43 h u x133 x155 x135 x94 x147 x127
  let x158 := R fun u => s45 h u x135 x94 x147 x125 x84 x97 x149
  let x167 := B fun u => h.t 149 9 rfl x149 x158 u
  let x184 := B fun u => s46 h u x155 x135 x147 x127 x151 x159 x143 x175 x179 x123 x158 x167
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x69 := B fun u => h.t 69 28 rfl u x97 x125
  let x58 := B fun u => h.t 58 39 rfl u x97 h.x136
  let x201 := B fun u => h.t 97 52 rfl x97 x149 u
  let x171 := R fun u => s47 h u x155 x135 x147 x127 x151 x159 x84 x143 x69 x58 x175 x179 x149 x201 x158
  let x204 := B fun u => h.t 138 33 rfl h.x138 x171 u
  let x64 := R fun u => s16 h u x94 x184 x144 x84 x174 x54 x204
  let x67 := B fun u => h.t 67 52 rfl u h.x119 x171
  let x193 := B fun u => h.t 149 22 rfl x149 x171 u
  let x85 := R fun u => h.l 67 9 rfl x67 h.x76 u x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184 x193
  h.t 64 21 rfl x64 x85 h.x106

theorem s49 (h : Fixed r) : r 95=true → r 151=false → r 149=true → r 173=false → r 184=false → r 85=false → False :=
  fun x95 x151 x149 x173 x184 x85 =>
  let x63 := B fun u => h.t 63 43 rfl u h.x106 x149
  let x107 := B fun u => h.t 95 12 rfl x95 u h.x119
  let x162 := B fun u => h.t 136 13 rfl h.x136 x149 u
  let x41 := R fun u => h.l 30 11 rfl h.x30 u h.x52 x63 h.x74 x85 h.x96 x107 h.x118 h.x129 h.x140 x151 x162 x173 x184
  h.t 41 54 rfl x41 x95 x149

theorem s50 (h : Fixed r) : r 85=false → r 133=false → r 94=false → r 127=false → r 125=true → r 145=false → r 97=false → r 149=true → r 184=false → False :=
  fun x85 x133 x94 x127 x125 x145 x97 x149 x184 =>
  let x91 := B fun u => h.t 91 29 rfl u h.x120 x149
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x173 := B fun u => h.t 125 24 rfl x125 x149 u
  let x95 := B fun u => s49 h u x151 x149 x173 x184 x85
  let x101 := B fun u => h.t 101 24 rfl u x125 x149
  let x99 := R fun u => s1 h x91 x95 x94 x97 u x101
  let x73 := B fun u => h.t 73 26 rfl u x99 x125
  let x79 := B fun u => h.t 79 20 rfl u x99 h.x119
  h.l 73 6 rfl x73 x79 x85 x91 x97 h.x103 h.x109 h.x115 h.x121 x127 x133 h.x139 x145 x151 h.x157

theorem s51 (h : Fixed r) : r 64=false → r 184=false → r 174=false → r 54=false → r 84=false → r 144=false → r 94=false → False :=
  fun x64 x184 x174 x54 x84 x144 x94 =>
  let x44 := R fun u => h.l 44 10 rfl u x54 x64 h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 x184
  let x194 := R fun u => h.l 54 10 rfl x54 x64 h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 x184 u
  h.t 44 75 rfl x44 h.x119 x194

theorem s52 (h : Fixed r) : r 184=false → r 133=false → r 94=false → r 127=false → r 125=true → r 84=false → r 145=false → r 97=false → r 174=false → r 54=false → r 149=true → False :=
  fun x184 x133 x94 x127 x125 x84 x145 x97 x174 x54 x149 =>
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x64 := R fun u => s51 h u x184 x174 x54 x84 x144 x94
  let x85 := R fun u => s50 h u x133 x94 x127 x125 x145 x97 x149 x184
  h.t 64 21 rfl x64 x85 h.x106

theorem s53 (h : Fixed r) : r 45=false → r 34=false → r 56=false → r 133=false → r 144=false → r 155=false → r 149=true → r 168=false → r 105=false → r 150=false → r 123=false → r 87=false → r 159=false → r 84=false → r 90=false → r 88=false → r 80=false → r 82=false → r 94=false → r 99=true → False :=
  fun x45 x34 x56 x133 x144 x155 x149 x168 x105 x150 x123 x87 x159 x84 x90 x88 x80 x82 x94 x99 =>
  let x78 := B fun u => h.t 78 21 rfl u x99 h.x120
  let x86 := R fun u => h.l 74 2 rfl h.x74 h.x76 x78 x80 x82 x84 u x88 x90 h.x92 x94 h.x96 h.x98 h.x100 h.x102
  let x23 := B fun u => h.t 23 63 rfl u x86 x149
  let x89 := B fun u => h.t 89 30 rfl u h.x119 x149
  let x177 := B fun u => h.t 99 39 rfl x99 h.x138 u
  let x67 := R fun u => h.l 23 11 rfl x23 x34 x45 x56 u x78 x89 h.x100 h.x111 h.x122 x133 x144 x155 h.x166 x177
  let x60 := B fun u => h.t 60 39 rfl u x99 h.x138
  let x68 := R fun u => h.l 52 8 rfl h.x52 x60 u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x141 := B fun u => h.t 99 21 rfl x99 h.x120 u
  let x69 := R fun u => h.l 60 9 rfl x60 u x78 x87 h.x96 x105 h.x114 x123 h.x132 x141 x150 x159 x168 x177 h.x186
  h.t 67 1 rfl x67 x68 x69

theorem s54 (h : Fixed r) : r 184=true → r 155=false → r 135=false → r 147=false → r 127=false → r 179=false → r 123=false → r 158=true → r 97=false → r 94=false → r 133=false → r 149=true → r 85=true → False :=
  fun x184 x155 x135 x147 x127 x179 x123 x158 x97 x94 x133 x149 x85 =>
  let x125 := R fun u => h.l 121 1 rfl h.x121 h.x122 x123 h.x124 u h.x126 x127 h.x128 h.x129 h.x130 h.x131 h.x132 x133 h.x134 x135
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x34 := B fun u => h.t 34 51 rfl u x85 h.x136
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x64 := B fun u => h.t 64 21 rfl u x85 h.x106
  let x84 := B fun u => s43 h u x133 x155 x135 x94 x147 x127
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x44 := R fun u => h.l 34 10 rfl x34 u x54 x64 h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174
  let x90 := B fun u => h.t 44 46 rfl x44 u h.x136
  let x91 := B fun u => h.t 91 29 rfl u h.x120 x149
  let x45 := B fun u => h.t 45 40 rfl u x85 x125
  let x56 := B fun u => h.t 56 64 rfl u h.x120 x184
  let x168 := B fun u => h.t 44 62 rfl x44 h.x106 u
  let x105 := B fun u => h.t 85 20 rfl x85 u x125
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x88 := B fun u => h.t 88 48 rfl u h.x136 x184
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x99 := B fun u => s53 h x45 x34 x56 x133 x144 x155 x149 x168 x105 x150 x123 x87 x159 x84 x90 x88 x80 x82 x94 u
  let x101 := B fun u => h.t 101 24 rfl u x125 x149
  let x95 := R fun u => h.l 90 1 rfl x90 x91 h.x92 h.x93 x94 u h.x96 x97 h.x98 x99 h.x100 x101 h.x102 h.x103 h.x104
  let x143 := B fun u => h.t 95 24 rfl x95 h.x119 u
  let x171 := B fun u => h.t 158 13 rfl x158 u x184
  let x141 := R fun u => h.l 87 6 rfl x87 h.x93 x99 x105 h.x111 h.x117 x123 h.x129 x135 u x147 h.x153 x159 h.x165 x171
  let x175 := B fun u => s0 h u x141
  let x167 := B fun u => h.t 149 9 rfl x149 x158 u
  s46 h x184 x155 x135 x147 x127 x151 x159 x143 x175 x179 x123 x158 x167

set_option maxHeartbeats 800000 in
theorem s55 (h : Fixed r) : r 135=false → r 155=false → r 147=false → r 127=false → r 179=false → r 123=false → r 158=true → r 94=false → r 145=false → r 133=false → r 149=true → False :=
  fun x135 x155 x147 x127 x179 x123 x158 x94 x145 x133 x149 =>
  let x91 := B fun u => h.t 91 29 rfl u h.x120 x149
  let x97 := B fun u => s48 h x94 x155 x135 x147 x127 x145 x133 u
  let x125 := R fun u => h.l 121 1 rfl h.x121 h.x122 x123 h.x124 u h.x126 x127 h.x128 h.x129 h.x130 h.x131 h.x132 x133 h.x134 x135
  let x84 := B fun u => s43 h u x133 x155 x135 x94 x147 x127
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x184 := R fun u => s52 h u x133 x94 x127 x125 x84 x145 x97 x174 x54 x149
  let x85 := B fun u => s54 h x184 x155 x135 x147 x127 x179 x123 x158 x97 x94 x133 x149 u
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x163 := B fun u => h.t 142 21 rfl h.x142 u x184
  let x79 := R fun u => h.l 79 6 rfl u x85 x91 x97 h.x103 h.x109 h.x115 h.x121 x127 x133 h.x139 x145 x151 h.x157 x163
  let x99 := B fun u => h.t 79 20 rfl x79 u h.x119
  let x101 := B fun u => h.t 101 24 rfl u x125 x149
  let x95 := R fun u => s1 h x91 u x94 x97 x99 x101
  let x41 := B fun u => h.t 41 54 rfl u x95 x149
  let x63 := B fun u => h.t 63 43 rfl u h.x106 x149
  let x169 := R fun u => h.l 85 6 rfl x85 x91 x97 h.x103 h.x109 h.x115 h.x121 x127 x133 h.x139 x145 x151 h.x157 x163 u
  let x107 := B fun u => h.t 107 31 rfl u h.x138 x169
  let x162 := B fun u => h.t 136 13 rfl h.x136 x149 u
  let x173 := B fun u => h.t 125 24 rfl x125 x149 u
  let x19 := R fun u => h.l 19 11 rfl u h.x30 x41 h.x52 x63 h.x74 x85 h.x96 x107 h.x118 h.x129 h.x140 x151 x162 x173
  let x49 := B fun u => h.t 19 30 rfl x19 u x79
  let x71 := B fun u => h.t 71 49 rfl u h.x120 x169
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x181 := B fun u => h.t 95 43 rfl x95 h.x138 u
  let x192 := B fun u => h.t 106 43 rfl h.x106 x149 u
  let x203 := B fun u => h.t 95 54 rfl x95 x149 u
  let x60 := R fun u => h.l 49 11 rfl x49 u x71 x82 h.x93 h.x104 h.x115 h.x126 h.x137 h.x148 x159 h.x170 x181 x192 x203
  let x72 := B fun u => h.t 19 53 rfl x19 u x125
  let x81 := B fun u => h.t 81 44 rfl u x125 x169
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x171 := B fun u => h.t 158 13 rfl x158 u x184
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x189 := B fun u => h.t 149 20 rfl x149 x169 u
  let x90 := R fun u => h.l 72 9 rfl x72 x81 u x99 h.x108 h.x117 h.x126 x135 x144 h.x153 x162 x171 x180 x189 h.x198
  h.t 60 30 rfl x60 x90 h.x120

theorem s56 (h : Fixed r) : r 184=true → r 155=false → r 147=false → r 151=false → r 159=false → r 84=false → r 158=true → r 149=false → r 173=false → r 95=false → r 167=false → r 69=false → False :=
  fun x184 x155 x147 x151 x159 x84 x158 x149 x173 x95 x167 x69 =>
  let x145 := B fun u => h.t 106 39 rfl h.x106 u x184
  let x161 := B fun u => h.t 138 23 rfl h.x138 u x184
  let x163 := B fun u => h.t 142 21 rfl h.x142 u x184
  let x171 := B fun u => h.t 158 13 rfl x158 u x184
  let x169 := R fun u => h.l 145 2 rfl x145 x147 x149 x151 h.x153 x155 h.x157 x159 x161 x163 h.x165 x167 u x171 x173
  let x43 := B fun u => h.t 43 63 rfl u h.x106 x169
  let x56 := B fun u => h.t 56 64 rfl u h.x120 x184
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x160 := B fun u => h.t 136 24 rfl h.x136 u x184
  let x199 := B fun u => h.t 169 15 rfl x169 x184 u
  let x212 := R fun u => h.l 30 13 rfl h.x30 x43 x56 x69 x82 x95 h.x108 h.x121 h.x134 x147 x160 x173 h.x186 x199 u
  let x60 := B fun u => h.t 60 76 rfl u h.x136 x212
  let x17 := R fun u => h.l 17 13 rfl u h.x30 x43 x56 x69 x82 x95 h.x108 h.x121 h.x134 x147 x160 x173 h.x186 x199
  let x68 := B fun u => h.t 17 51 rfl x17 u h.x119
  h.l 52 8 rfl h.x52 x60 x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164

theorem s57 (h : Fixed r) : r 68=false → r 133=false → r 94=false → r 127=false → r 125=true → r 84=false → r 145=false → r 97=false → r 180=false → r 80=false → r 95=false → r 64=true → False :=
  fun x68 x133 x94 x127 x125 x84 x145 x97 x180 x80 x95 x64 =>
  let x86 := R fun u => h.l 68 6 rfl x68 h.x74 x80 u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152
  let x75 := B fun u => h.t 64 11 rfl x64 u x86
  let x172 := R fun u => h.l 68 8 rfl x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 u x180
  let x78 := B fun u => h.t 78 47 rfl u x125 x172
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x85 := B fun u => h.t 64 21 rfl x64 u h.x106
  let x101 := B fun u => h.t 64 37 rfl x64 u h.x138
  let x91 := R fun u => s38 h u x133 x94 x127 x151 x95 x86 x85 x145 x97 x101
  let x81 := B fun u => h.t 81 5 rfl u x86 x91
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x60 := R fun u => h.l 52 8 rfl h.x52 u x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x90 := B fun u => h.t 60 30 rfl x60 u h.x120
  let x99 := B fun u => h.t 60 39 rfl x60 u h.x138
  let x105 := B fun u => h.t 91 14 rfl x91 u h.x119
  h.l 75 3 rfl x75 x78 x81 x84 x87 x90 h.x93 h.x96 x99 h.x102 x105 h.x108 h.x111 h.x114 h.x117

theorem s58 (h : Fixed r) : r 85=false → r 184=false → r 107=false → r 151=false → r 162=false → r 173=false → r 105=false → r 141=false → r 123=false → r 87=false → r 135=false → r 147=false → r 159=false → r 95=false → r 97=false → r 101=false → r 94=false → r 99=false → False :=
  fun x85 x184 x107 x151 x162 x173 x105 x141 x123 x87 x135 x147 x159 x95 x97 x101 x94 x99 =>
  let x171 := R fun u => h.l 87 6 rfl x87 h.x93 x99 x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 u
  let x41 := B fun u => h.t 41 65 rfl u h.x106 x171
  let x91 := R fun u => h.l 91 1 rfl u h.x92 h.x93 x94 x95 h.x96 x97 h.x98 x99 h.x100 x101 h.x102 h.x103 h.x104 x105
  let x63 := B fun u => h.t 63 28 rfl u x91 h.x119
  let x81 := R fun u => h.l 81 6 rfl u x87 h.x93 x99 x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165
  let x195 := B fun u => h.t 81 57 rfl x81 h.x138 u
  h.l 41 11 rfl x41 h.x52 x63 h.x74 x85 h.x96 x107 h.x118 h.x129 h.x140 x151 x162 x173 x184 x195

set_option maxHeartbeats 800000 in
theorem s59 (h : Fixed r) : r 94=false → r 123=false → r 145=false → r 127=false → r 133=false → r 135=false → r 147=false → r 155=false → r 158=true → r 179=false → False :=
  fun x94 x123 x145 x127 x133 x135 x147 x155 x158 x179 =>
  let x125 := R fun u => h.l 121 1 rfl h.x121 h.x122 x123 h.x124 u h.x126 x127 h.x128 h.x129 h.x130 h.x131 h.x132 x133 h.x134 x135
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x149 := B fun u => s55 h x135 x155 x147 x127 x179 x123 x158 x94 x145 x133 u
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x143 := R fun u => h.l 143 1 rfl u x144 x145 h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x141 := B fun u => h.t 141 1 rfl u h.x142 x143
  let x161 := B fun u => h.t 125 18 rfl x125 x143 u
  let x173 := B fun u => h.t 143 15 rfl x143 x158 u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x84 := B fun u => s43 h u x133 x155 x135 x94 x147 x127
  let x95 := B fun u => h.t 95 24 rfl u h.x119 x143
  let x167 := B fun u => h.t 119 24 rfl h.x119 x143 u
  let x69 := B fun u => h.t 69 37 rfl u h.x106 x143
  let x184 := B fun u => s56 h u x155 x147 x151 x159 x84 x158 x149 x173 x95 x167 x69
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x64 := R fun u => s51 h u x184 x174 x54 x84 x144 x94
  let x85 := B fun u => h.t 64 21 rfl x64 u h.x106
  let x107 := B fun u => h.t 107 18 rfl u x125 x143
  let x97 := B fun u => s48 h x94 x155 x135 x147 x127 x145 x133 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x68 := R fun u => s57 h u x133 x94 x127 x125 x84 x145 x97 x180 x80 x95 x64
  let x172 := B fun u => h.t 68 52 rfl x68 h.x120 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x204 := B fun u => h.t 68 68 rfl x68 h.x136 u
  let x212 := B fun u => h.t 64 74 rfl x64 h.x138 u
  let x188 := R fun u => h.l 100 8 rfl h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196 x204 x212
  let x162 := B fun u => h.t 136 26 rfl h.x136 u x188
  let x105 := B fun u => h.t 68 37 rfl x68 u h.x142
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x101 := B fun u => h.t 64 37 rfl x64 u h.x138
  let x99 := R fun u => s58 h x85 x184 x107 x151 x162 x173 x105 x141 x123 x87 x135 x147 x159 x95 x97 x101 x94 u
  let x177 := B fun u => h.t 99 39 rfl x99 h.x138 u
  let x73 := B fun u => h.t 73 26 rfl u x99 x125
  let x79 := B fun u => h.t 79 20 rfl u x99 h.x119
  let x91 := R fun u => h.l 73 6 rfl x73 x79 x85 u x97 h.x103 h.x109 h.x115 h.x121 x127 x133 h.x139 x145 x151 h.x157
  let x181 := B fun u => h.t 91 45 rfl x91 h.x136 u
  let x185 := B fun u => h.t 99 43 rfl x99 h.x142 u
  let x169 := R fun u => h.l 129 4 rfl h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157 x161 h.x165 u x173 x177 x181 x185
  let x43 := B fun u => h.t 43 63 rfl u h.x106 x169
  let x56 := B fun u => h.t 56 43 rfl u x99 h.x142
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x60 := B fun u => h.t 60 4 rfl u x64 x68
  let x78 := B fun u => h.t 78 21 rfl u x99 h.x120
  let x168 := R fun u => h.l 60 9 rfl x60 x69 x78 x87 h.x96 x105 h.x114 x123 h.x132 x141 x150 x159 u x177 h.x186
  let x194 := B fun u => h.t 142 26 rfl h.x142 x168 u
  let x214 := R fun u => h.l 74 10 rfl h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 x184 x194 x204 u
  let x160 := B fun u => h.t 106 54 rfl h.x106 u x214
  let x63 := B fun u => h.t 63 28 rfl u x91 h.x119
  let x195 := B fun u => h.t 91 52 rfl x91 x143 u
  let x41 := R fun u => h.l 41 11 rfl u h.x52 x63 h.x74 x85 h.x96 x107 h.x118 h.x129 h.x140 x151 x162 x173 x184 x195
  let x199 := B fun u => h.t 41 79 rfl x41 h.x120 u
  h.l 30 13 rfl h.x30 x43 x56 x69 x82 x95 h.x108 h.x121 h.x134 x147 x160 x173 h.x186 x199 x212

set_option maxHeartbeats 800000 in
theorem s60 (h : Fixed r) : r 147=false → r 94=false → r 145=false → r 133=false → r 127=false → r 135=false → r 155=false → r 158=true → r 123=false → False :=
  fun x147 x94 x145 x133 x127 x135 x155 x158 x123 =>
  let x125 := R fun u => h.l 121 1 rfl h.x121 h.x122 x123 h.x124 u h.x126 x127 h.x128 h.x129 h.x130 h.x131 h.x132 x133 h.x134 x135
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x179 := R fun u => s59 h x94 x123 x145 x127 x133 x135 x147 x155 x158 u
  let x149 := B fun u => h.t 119 30 rfl h.x119 u x179
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x143 := R fun u => h.l 143 1 rfl u x144 x145 h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x141 := B fun u => h.t 141 1 rfl u h.x142 x143
  let x161 := B fun u => h.t 143 18 rfl x143 u x179
  let x173 := B fun u => h.t 143 15 rfl x143 x158 u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x84 := B fun u => s43 h u x133 x155 x135 x94 x147 x127
  let x95 := B fun u => h.t 95 24 rfl u h.x119 x143
  let x167 := B fun u => h.t 119 24 rfl h.x119 x143 u
  let x69 := B fun u => h.t 69 37 rfl u h.x106 x143
  let x184 := B fun u => s56 h u x155 x147 x151 x159 x84 x158 x149 x173 x95 x167 x69
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x64 := R fun u => s51 h u x184 x174 x54 x84 x144 x94
  let x85 := B fun u => h.t 64 21 rfl x64 u h.x106
  let x107 := B fun u => h.t 107 36 rfl u x143 x179
  let x97 := B fun u => s48 h x94 x155 x135 x147 x127 x145 x133 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x68 := R fun u => s57 h u x133 x94 x127 x125 x84 x145 x97 x180 x80 x95 x64
  let x172 := B fun u => h.t 68 52 rfl x68 h.x120 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x204 := B fun u => h.t 68 68 rfl x68 h.x136 u
  let x212 := B fun u => h.t 64 74 rfl x64 h.x138 u
  let x188 := R fun u => h.l 100 8 rfl h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196 x204 x212
  let x162 := B fun u => h.t 136 26 rfl h.x136 u x188
  let x105 := B fun u => h.t 105 37 rfl u h.x142 x179
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x101 := B fun u => h.t 64 37 rfl x64 u h.x138
  let x99 := R fun u => s58 h x85 x184 x107 x151 x162 x173 x105 x141 x123 x87 x135 x147 x159 x95 x97 x101 x94 u
  let x177 := B fun u => h.t 99 39 rfl x99 h.x138 u
  let x73 := B fun u => h.t 73 26 rfl u x99 x125
  let x79 := B fun u => h.t 79 20 rfl u x99 h.x119
  let x91 := R fun u => h.l 73 6 rfl x73 x79 x85 u x97 h.x103 h.x109 h.x115 h.x121 x127 x133 h.x139 x145 x151 h.x157
  let x181 := B fun u => h.t 91 45 rfl x91 h.x136 u
  let x185 := B fun u => h.t 99 43 rfl x99 h.x142 u
  let x169 := R fun u => h.l 129 4 rfl h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157 x161 h.x165 u x173 x177 x181 x185
  let x43 := B fun u => h.t 43 63 rfl u h.x106 x169
  let x56 := B fun u => h.t 56 43 rfl u x99 h.x142
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x60 := B fun u => h.t 60 4 rfl u x64 x68
  let x78 := B fun u => h.t 78 21 rfl u x99 h.x120
  let x168 := R fun u => h.l 60 9 rfl x60 x69 x78 x87 h.x96 x105 h.x114 x123 h.x132 x141 x150 x159 u x177 h.x186
  let x194 := B fun u => h.t 142 26 rfl h.x142 x168 u
  let x214 := R fun u => h.l 74 10 rfl h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 x184 x194 x204 u
  let x160 := B fun u => h.t 106 54 rfl h.x106 u x214
  let x63 := B fun u => h.t 63 28 rfl u x91 h.x119
  let x195 := B fun u => h.t 91 52 rfl x91 x143 u
  let x41 := R fun u => h.l 41 11 rfl u h.x52 x63 h.x74 x85 h.x96 x107 h.x118 h.x129 h.x140 x151 x162 x173 x184 x195
  let x199 := B fun u => h.t 41 79 rfl x41 h.x120 u
  h.l 30 13 rfl h.x30 x43 x56 x69 x82 x95 h.x108 h.x121 h.x134 x147 x160 x173 h.x186 x199 x212

theorem s61 (h : Fixed r) : r 99=true → r 133=false → r 127=false → r 151=false → r 145=false → r 97=false → r 180=false → r 89=false → r 193=false → r 163=false → r 167=false → r 85=false → r 68=true → r 11=false → r 50=false → r 24=false → False :=
  fun x99 x133 x127 x151 x145 x97 x180 x89 x193 x163 x167 x85 x68 x11 x50 x24 =>
  let x37 := B fun u => h.t 37 31 rfl u x68 x99
  let x141 := B fun u => h.t 99 21 rfl x99 h.x120 u
  let x63 := R fun u => h.l 11 13 rfl x11 x24 x37 x50 u h.x76 x89 h.x102 h.x115 h.x128 x141 h.x154 x167 x180 x193
  let x79 := B fun u => h.t 79 20 rfl u x99 h.x119
  let x91 := R fun u => h.l 79 6 rfl x79 x85 u x97 h.x103 h.x109 h.x115 h.x121 x127 x133 h.x139 x145 x151 h.x157 x163
  h.t 63 28 rfl x63 x91 h.x119

set_option maxHeartbeats 800000 in
theorem s62 (h : Fixed r) : r 94=false → r 133=false → r 127=false → r 145=false → r 155=false → r 147=false → r 135=false → r 158=true → False :=
  fun x94 x133 x127 x145 x155 x147 x135 x158 =>
  let x125 := R fun u => s19 h x155 x133 x135 x94 x147 x127 u
  let x84 := B fun u => s43 h u x133 x155 x135 x94 x147 x127
  let x97 := B fun u => s48 h x94 x155 x135 x147 x127 x145 x133 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x123 := R fun u => s60 h x147 x94 x145 x133 x127 x135 x155 x158 u
  let x149 := B fun u => h.t 123 13 rfl x123 h.x136 u
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x143 := R fun u => h.l 143 1 rfl u x144 x145 h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x95 := B fun u => h.t 95 24 rfl u h.x119 x143
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x173 := B fun u => h.t 143 15 rfl x143 x158 u
  let x167 := B fun u => h.t 119 24 rfl h.x119 x143 u
  let x69 := B fun u => h.t 69 37 rfl u h.x106 x143
  let x184 := B fun u => s56 h u x155 x147 x151 x159 x84 x158 x149 x173 x95 x167 x69
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x64 := R fun u => s51 h u x184 x174 x54 x84 x144 x94
  let x68 := R fun u => s57 h u x133 x94 x127 x125 x84 x145 x97 x180 x80 x95 x64
  let x11 := B fun u => h.t 11 57 rfl u x68 x125
  let x172 := B fun u => h.t 68 52 rfl x68 h.x120 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x204 := B fun u => h.t 68 68 rfl x68 h.x136 u
  let x212 := B fun u => h.t 64 74 rfl x64 h.x138 u
  let x188 := R fun u => h.l 100 8 rfl h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196 x204 x212
  let x24 := B fun u => h.t 24 82 rfl u h.x106 x188
  let x89 := B fun u => h.t 89 17 rfl u h.x106 x123
  let x193 := B fun u => h.t 123 35 rfl x123 x158 u
  let x163 := B fun u => h.t 123 20 rfl x123 x143 u
  let x85 := B fun u => h.t 64 21 rfl x64 u h.x106
  let x50 := B fun u => h.t 50 69 rfl u h.x119 x188
  let x99 := B fun u => s61 h u x133 x127 x151 x145 x97 x180 x89 x193 x163 x167 x85 x68 x11 x50 x24
  let x101 := B fun u => h.t 64 37 rfl x64 u h.x138
  let x91 := R fun u => s1 h u x95 x94 x97 x99 x101
  let x37 := B fun u => h.t 37 27 rfl u x64 x91
  let x63 := B fun u => h.t 63 28 rfl u x91 h.x119
  let x141 := B fun u => h.t 141 1 rfl u h.x142 x143
  h.l 11 13 rfl x11 x24 x37 x50 x63 h.x76 x89 h.x102 h.x115 h.x128 x141 h.x154 x167 x180 x193

theorem s63 (h : Fixed r) : r 184=true → r 155=false → r 159=false → r 158=false → r 162=false → False :=
  fun x184 x155 x159 x158 x162 =>
  let x160 := B fun u => h.t 136 24 rfl h.x136 u x184
  let x161 := B fun u => h.t 138 23 rfl h.x138 u x184
  let x163 := B fun u => h.t 142 21 rfl h.x142 u x184
  h.l 152 1 rfl h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159 x160 x161 x162 x163 h.x164 h.x165 h.x166

theorem s64 (h : Fixed r) : r 176=true → r 163=false → r 145=false → r 127=false → r 133=false → r 184=false → r 149=true → r 94=false → r 125=true → r 97=false → r 135=false → r 147=false → r 99=false → False :=
  fun x176 x163 x145 x127 x133 x184 x149 x94 x125 x97 x135 x147 x99 =>
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x85 := R fun u => s50 h u x133 x94 x127 x125 x145 x97 x149 x184
  let x105 := B fun u => h.t 85 20 rfl x85 u x125
  let x123 := B fun u => h.t 123 13 rfl u h.x136 x149
  let x141 := B fun u => h.t 106 35 rfl h.x106 u x176
  let x159 := B fun u => h.t 142 17 rfl h.x142 u x176
  let x81 := R fun u => h.l 81 6 rfl u x87 h.x93 x99 x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165
  let x24 := B fun u => h.t 24 57 rfl u x81 h.x138
  let x37 := B fun u => h.t 37 44 rfl u x81 x125
  let x50 := B fun u => h.t 50 35 rfl u x85 h.x120
  let x63 := B fun u => h.t 63 43 rfl u h.x106 x149
  let x89 := B fun u => h.t 89 30 rfl u h.x119 x149
  let x91 := B fun u => h.t 91 29 rfl u h.x120 x149
  let x101 := B fun u => h.t 101 24 rfl u x125 x149
  let x95 := R fun u => s1 h x91 u x94 x97 x99 x101
  let x155 := B fun u => h.t 95 30 rfl x95 x125 u
  let x158 := B fun u => s62 h x94 x133 x127 x145 x155 x147 x135 u
  let x160 := B fun u => h.t 138 11 rfl h.x138 x149 u
  let x162 := B fun u => h.t 136 13 rfl h.x136 x149 u
  let x161 := R fun u => h.l 152 1 rfl h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159 x160 u x162 x163 h.x164 h.x165 h.x166
  let x180 := B fun u => h.t 142 19 rfl h.x142 x161 u
  let x171 := R fun u => h.l 87 6 rfl x87 h.x93 x99 x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 u
  let x193 := B fun u => h.t 149 22 rfl x149 x171 u
  let x206 := B fun u => h.t 136 35 rfl h.x136 x171 u
  let x167 := R fun u => h.l 24 13 rfl x24 x37 x50 x63 h.x76 x89 h.x102 h.x115 h.x128 x141 h.x154 u x180 x193 x206
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x169 := B fun u => h.t 81 44 rfl x81 x125 u
  let x181 := B fun u => h.t 95 43 rfl x95 h.x138 u
  let x187 := B fun u => h.t 85 51 rfl x85 h.x136 u
  let x199 := B fun u => h.t 85 57 rfl x85 h.x142 u
  let x175 := R fun u => h.l 115 6 rfl h.x115 h.x121 x127 x133 h.x139 x145 x151 h.x157 x163 x169 u x181 x187 x193 x199
  h.t 167 4 rfl x167 x171 x175

set_option maxHeartbeats 800000 in
theorem s65 (h : Fixed r) : r 135=false → r 147=false → r 133=false → r 155=false → r 145=false → r 127=false → r 94=false → r 163=false → False :=
  fun x135 x147 x133 x155 x145 x127 x94 x163 =>
  let x158 := B fun u => s62 h x94 x133 x127 x145 x155 x147 x135 u
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x125 := R fun u => s19 h x155 x133 x135 x94 x147 x127 u
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x149 := R fun u => s42 h u x133 x155 x135 x147 x151 x159 x145 x158
  let x23 := B fun u => h.t 23 63 rfl u x86 x149
  let x34 := B fun u => h.t 34 52 rfl u x86 h.x138
  let x97 := B fun u => s48 h x94 x155 x135 x147 x127 x145 x133 u
  let x162 := B fun u => h.t 136 13 rfl h.x136 x149 u
  let x184 := B fun u => s63 h u x155 x159 x158 x162
  let x85 := R fun u => s50 h u x133 x94 x127 x125 x145 x97 x149 x184
  let x45 := B fun u => h.t 45 40 rfl u x85 x125
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x99 := R fun u => s64 h x176 x163 x145 x127 x133 x184 x149 x94 x125 x97 x135 x147 u
  let x56 := B fun u => h.t 56 43 rfl u x99 h.x142
  let x78 := B fun u => h.t 78 21 rfl u x99 h.x120
  let x89 := B fun u => h.t 89 30 rfl u h.x119 x149
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x177 := B fun u => h.t 99 39 rfl x99 h.x138 u
  let x67 := R fun u => h.l 23 11 rfl x23 x34 x45 x56 u x78 x89 h.x100 h.x111 h.x122 x133 x144 x155 h.x166 x177
  let x35 := B fun u => h.t 35 32 rfl u x67 x99
  let x48 := B fun u => h.t 48 19 rfl u x67 x86
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x160 := B fun u => h.t 138 11 rfl h.x138 x149 u
  let x161 := R fun u => h.l 152 1 rfl h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159 x160 u x162 x163 h.x164 h.x165 h.x166
  let x191 := B fun u => h.t 161 15 rfl x161 x176 u
  let x60 := B fun u => h.t 60 39 rfl u x99 h.x138
  let x84 := B fun u => s43 h u x133 x155 x135 x94 x147 x127
  let x68 := R fun u => h.l 52 8 rfl h.x52 x60 u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x204 := B fun u => h.t 68 68 rfl x68 h.x136 u
  let x61 := R fun u => h.e 35 13 rfl x35 x48 u h.x74 x87 h.x100 h.x113 h.x126 h.x139 h.x152 h.x165 h.x178 x191 x204
  let x105 := B fun u => h.t 85 20 rfl x85 u x125
  let x123 := B fun u => h.t 123 13 rfl u h.x136 x149
  let x141 := B fun u => h.t 106 35 rfl h.x106 u x176
  let x171 := B fun u => h.t 67 52 rfl x67 h.x119 u
  let x183 := B fun u => h.t 67 58 rfl x67 x125 u
  let x189 := R fun u => h.l 105 6 rfl x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 x171 x177 x183 u
  h.t 61 64 rfl x61 x125 x189

theorem s66 (h : Fixed r) : r 67=true → r 135=false → r 147=false → r 125=true → r 141=false → r 123=false → r 105=false → r 189=false → r 177=false → False :=
  fun x67 x135 x147 x125 x141 x123 x105 x189 x177 =>
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x171 := B fun u => h.t 67 52 rfl x67 h.x119 u
  let x183 := R fun u => h.l 105 6 rfl x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 x171 x177 u x189
  h.t 67 58 rfl x67 x125 x183

theorem s67 (h : Fixed r) : r 99=true → r 133=false → r 155=false → r 144=false → r 34=false → r 23=false → r 89=false → r 45=false → r 67=false → False :=
  fun x99 x133 x155 x144 x34 x23 x89 x45 x67 =>
  let x56 := B fun u => h.t 56 43 rfl u x99 h.x142
  let x78 := B fun u => h.t 78 21 rfl u x99 h.x120
  let x177 := B fun u => h.t 99 39 rfl x99 h.x138 u
  h.l 23 11 rfl x23 x34 x45 x56 x67 x78 x89 h.x100 h.x111 h.x122 x133 x144 x155 h.x166 x177

set_option maxHeartbeats 800000 in
theorem s68 (h : Fixed r) : r 145=false → r 133=false → r 155=false → r 135=false → r 94=false → r 147=false → r 127=false → False :=
  fun x145 x133 x155 x135 x94 x147 x127 =>
  let x125 := R fun u => s19 h x155 x133 x135 x94 x147 x127 u
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x158 := B fun u => s62 h x94 x133 x127 x145 x155 x147 x135 u
  let x149 := R fun u => s42 h u x133 x155 x135 x147 x151 x159 x145 x158
  let x91 := B fun u => h.t 91 29 rfl u h.x120 x149
  let x97 := B fun u => s48 h x94 x155 x135 x147 x127 x145 x133 u
  let x163 := R fun u => s65 h x135 x147 x133 x155 x145 x127 x94 u
  let x144 := B fun u => h.t 125 19 rfl x125 u x163
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x34 := B fun u => h.t 34 52 rfl u x86 h.x138
  let x23 := B fun u => h.t 23 63 rfl u x86 x149
  let x89 := B fun u => h.t 89 30 rfl u h.x119 x149
  let x184 := B fun u => h.t 142 21 rfl h.x142 x163 u
  let x85 := R fun u => s50 h u x133 x94 x127 x125 x145 x97 x149 x184
  let x45 := B fun u => h.t 45 40 rfl u x85 x125
  let x141 := B fun u => h.t 119 22 rfl h.x119 u x163
  let x123 := B fun u => h.t 123 13 rfl u h.x136 x149
  let x105 := B fun u => h.t 85 20 rfl x85 u x125
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x189 := B fun u => h.t 163 13 rfl x163 x176 u
  let x177 := B fun u => h.t 149 14 rfl x149 x163 u
  let x67 := B fun u => s66 h u x135 x147 x125 x141 x123 x105 x189 x177
  let x99 := B fun u => s67 h u x133 x155 x144 x34 x23 x89 x45 x67
  let x101 := B fun u => h.t 101 24 rfl u x125 x149
  let x95 := R fun u => h.l 91 1 rfl x91 h.x92 h.x93 x94 u h.x96 x97 h.x98 x99 h.x100 x101 h.x102 h.x103 h.x104 x105
  let x171 := R fun u => h.l 93 6 rfl h.x93 x99 x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 u x177
  let x19 := B fun u => h.t 19 76 rfl u x95 x171
  let x49 := B fun u => h.t 49 57 rfl u h.x106 x163
  let x64 := B fun u => h.t 64 56 rfl u h.x120 x176
  let x79 := B fun u => h.t 79 46 rfl u x125 x171
  let x87 := B fun u => h.t 87 38 rfl u x125 x163
  let x81 := R fun u => h.l 81 6 rfl u x87 h.x93 x99 x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165
  let x169 := B fun u => h.t 81 44 rfl x81 x125 u
  let x199 := B fun u => h.t 85 57 rfl x85 h.x142 u
  let x214 := B fun u => h.t 138 38 rfl h.x138 x176 u
  let x4 := R fun u => h.l 4 15 rfl u x19 x34 x49 x64 x79 x94 h.x109 h.x124 h.x139 h.x154 x169 x184 x199 x214
  let x150 := B fun u => h.t 150 13 rfl u x163 x176
  let x195 := B fun u => h.t 81 57 rfl x81 h.x138 u
  let x204 := B fun u => h.t 138 33 rfl h.x138 x171 u
  let x213 := B fun u => h.t 85 64 rfl x85 x149 u
  let x168 := R fun u => h.l 87 9 rfl x87 h.x96 x105 h.x114 x123 h.x132 x141 x150 x159 u x177 h.x186 x195 x204 x213
  h.t 4 82 rfl x4 x86 x168

theorem s69 (h : Fixed r) : r 68=false → r 125=true → r 84=false → r 105=false → r 99=false → r 180=false → r 80=false → r 75=false → r 91=true → False :=
  fun x68 x125 x84 x105 x99 x180 x80 x75 x91 =>
  let x60 := R fun u => h.l 52 8 rfl h.x52 u x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x172 := R fun u => h.l 68 8 rfl x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 u x180
  let x78 := B fun u => h.t 78 47 rfl u x125 x172
  let x86 := R fun u => h.l 68 6 rfl x68 h.x74 x80 u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152
  let x81 := B fun u => h.t 81 5 rfl u x86 x91
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x90 := R fun u => h.l 75 3 rfl x75 x78 x81 x84 x87 u h.x93 h.x96 x99 h.x102 x105 h.x108 h.x111 h.x114 h.x117
  h.t 60 30 rfl x60 x90 h.x120

theorem s70 (h : Fixed r) : r 158=true → r 94=false → r 125=true → r 84=false → r 105=false → r 95=false → r 67=false → r 184=false → r 99=false → r 141=false → r 123=true → r 101=false → r 167=false → r 85=false → False :=
  fun x158 x94 x125 x84 x105 x95 x67 x184 x99 x141 x123 x101 x167 x85 =>
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x193 := B fun u => h.t 123 35 rfl x123 x158 u
  let x175 := R fun u => h.l 67 9 rfl x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 u x184 x193
  let x75 := B fun u => h.t 75 50 rfl u x125 x175
  let x97 := B fun u => h.t 97 39 rfl u h.x136 x175
  let x91 := R fun u => s1 h u x95 x94 x97 x99 x101
  let x68 := R fun u => s69 h u x125 x84 x105 x99 x180 x80 x75 x91
  let x11 := B fun u => h.t 11 57 rfl u x68 x125
  let x24 := B fun u => h.t 24 67 rfl u x91 x158
  let x37 := B fun u => h.t 37 69 rfl u h.x106 x175
  let x63 := B fun u => h.t 63 56 rfl u h.x119 x175
  let x89 := B fun u => h.t 89 17 rfl u h.x106 x123
  let x50 := R fun u => h.l 11 13 rfl x11 x24 x37 u x63 h.x76 x89 h.x102 h.x115 h.x128 x141 h.x154 x167 x180 x193
  let x172 := B fun u => h.t 68 52 rfl x68 h.x120 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x204 := B fun u => h.t 68 68 rfl x68 h.x136 u
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x64 := R fun u => s51 h u x184 x174 x54 x84 x144 x94
  let x212 := B fun u => h.t 64 74 rfl x64 h.x138 u
  let x188 := R fun u => h.l 100 8 rfl h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196 x204 x212
  h.t 50 69 rfl x50 h.x119 x188

theorem s71 (h : Fixed r) : r 158=false → r 155=false → r 147=false → r 151=false → r 123=true → r 167=false → False :=
  fun x158 x155 x147 x151 x123 x167 =>
  let x149 := B fun u => h.t 123 13 rfl x123 h.x136 u
  let x161 := B fun u => h.t 123 19 rfl x123 h.x142 u
  let x143 := R fun u => h.l 128 3 rfl h.x128 h.x131 h.x134 h.x137 h.x140 u h.x146 x149 h.x152 x155 x158 x161 h.x164 x167 h.x170
  let x150 := B fun u => h.t 136 7 rfl h.x136 x143 u
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x159 := B fun u => h.t 142 17 rfl h.x142 u x176
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x160 := B fun u => h.t 86 37 rfl x86 x123 u
  h.l 147 1 rfl x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159 x160 x161

theorem s72 (h : Fixed r) : r 141=false → r 155=false → r 135=false → r 94=false → r 147=false → r 125=true → r 84=false → r 145=true → r 99=false → False :=
  fun x141 x155 x135 x94 x147 x125 x84 x145 x99 =>
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x105 := B fun u => h.t 105 20 rfl u x125 x145
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x171 := B fun u => h.t 119 26 rfl h.x119 x145 u
  let x123 := R fun u => h.l 87 6 rfl x87 h.x93 x99 x105 h.x111 h.x117 u h.x129 x135 x141 x147 h.x153 x159 h.x165 x171
  let x167 := B fun u => h.t 123 22 rfl x123 x145 u
  let x158 := R fun u => s71 h u x155 x147 x151 x123 x167
  let x95 := B fun u => h.t 95 25 rfl u h.x120 x145
  let x67 := B fun u => h.t 67 39 rfl u h.x106 x145
  let x184 := B fun u => h.t 106 39 rfl h.x106 x145 u
  let x101 := B fun u => h.t 101 22 rfl u x123 x145
  let x85 := R fun u => s70 h x158 x94 x125 x84 x105 x95 x67 x184 x99 x141 x123 x101 x167 u
  let x64 := B fun u => h.t 64 21 rfl u x85 h.x106
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  s51 h x64 x184 x174 x54 x84 x144 x94

theorem s73 (h : Fixed r) : r 99=false → r 155=false → r 135=false → r 94=false → r 147=false → r 125=true → r 84=false → r 145=true → False :=
  fun x99 x155 x135 x94 x147 x125 x84 x145 =>
  let x95 := B fun u => h.t 95 25 rfl u h.x120 x145
  let x141 := R fun u => s72 h u x155 x135 x94 x147 x125 x84 x145 x99
  let x97 := B fun u => h.t 97 22 rfl u h.x119 x141
  let x184 := B fun u => h.t 106 39 rfl h.x106 x145 u
  let x176 := B fun u => h.t 106 35 rfl h.x106 x141 u
  let x158 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x64 := R fun u => s51 h u x184 x174 x54 x84 x144 x94
  let x101 := B fun u => h.t 64 37 rfl x64 u h.x138
  let x91 := R fun u => s1 h u x95 x94 x97 x99 x101
  let x67 := B fun u => h.t 67 39 rfl u h.x106 x145
  let x85 := B fun u => h.t 64 21 rfl x64 u h.x106
  let x175 := B fun u => s0 h u x141
  let x193 := R fun u => h.l 67 9 rfl x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184 u
  h.t 91 51 rfl x91 h.x142 x193

set_option maxHeartbeats 800000 in
theorem s74 (h : Fixed r) : r 81=true → r 94=false → r 87=false → r 144=false → r 84=false → r 145=true → r 105=false → r 99=true → r 158=true → False :=
  fun x81 x94 x87 x144 x84 x145 x105 x99 x158 =>
  let x60 := B fun u => h.t 60 39 rfl u x99 h.x138
  let x68 := R fun u => h.l 52 8 rfl h.x52 x60 u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x172 := B fun u => h.t 68 52 rfl x68 h.x120 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x204 := B fun u => h.t 68 68 rfl x68 h.x136 u
  let x184 := B fun u => h.t 106 39 rfl h.x106 x145 u
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x64 := R fun u => s51 h u x184 x174 x54 x84 x144 x94
  let x212 := B fun u => h.t 64 74 rfl x64 h.x138 u
  let x188 := R fun u => h.l 100 8 rfl h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196 x204 x212
  let x50 := B fun u => h.t 50 69 rfl u h.x119 x188
  let x55 := B fun u => h.t 55 13 rfl u x68 x81
  let x42 := B fun u => h.t 42 39 rfl u x81 h.x120
  let x66 := B fun u => h.t 64 2 rfl x64 u x68
  let x72 := B fun u => h.t 64 4 rfl x64 x68 u
  let x78 := B fun u => h.t 78 21 rfl u x99 h.x120
  let x90 := B fun u => h.t 81 9 rfl x81 u x99
  let x48 := R fun u => h.l 30 6 rfl h.x30 h.x36 x42 u x54 x60 x66 x72 x78 x84 x90 h.x96 h.x102 h.x108 h.x114
  let x58 := B fun u => h.t 48 10 rfl x48 u x68
  let x67 := B fun u => h.t 67 39 rfl u h.x106 x145
  let x85 := B fun u => h.t 64 21 rfl x64 u h.x106
  let x175 := R fun u => h.l 58 9 rfl x58 x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 u x184
  let x65 := B fun u => h.t 65 55 rfl u h.x120 x175
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x88 := B fun u => h.t 48 20 rfl x48 x68 u
  let x86 := R fun u => h.l 76 2 rfl h.x76 x78 x80 x82 x84 u x88 x90 h.x92 x94 h.x96 h.x98 h.x100 h.x102 h.x104
  let x75 := B fun u => h.t 64 11 rfl x64 u x86
  let x95 := B fun u => h.t 95 25 rfl u h.x120 x145
  let x45 := R fun u => h.l 45 5 rfl u x50 x55 x60 x65 h.x70 x75 x80 x85 x90 x95 h.x100 x105 h.x110 h.x115
  let x32 := B fun u => h.t 32 16 rfl u x48 x64
  let x37 := B fun u => h.t 37 31 rfl u x68 x99
  let x47 := B fun u => h.t 47 17 rfl u x64 x81
  let x62 := B fun u => h.t 62 37 rfl u x99 h.x136
  let x77 := B fun u => h.t 48 29 rfl x48 u h.x106
  let x97 := B fun u => h.t 97 39 rfl u h.x136 x175
  let x57 := R fun u => h.l 32 5 rfl x32 x37 x42 x47 h.x52 u x62 x67 x72 x77 x82 x87 h.x92 x97 h.x102
  let x4 := B fun u => h.t 4 77 rfl u x81 x158
  let x17 := B fun u => h.t 17 64 rfl u x81 x145
  let x43 := B fun u => h.t 43 38 rfl u x81 h.x119
  let x56 := B fun u => h.t 56 25 rfl u x81 h.x106
  let x147 := B fun u => h.t 136 11 rfl h.x136 u x158
  let x160 := B fun u => h.t 145 15 rfl x145 u x175
  let x173 := B fun u => h.t 99 37 rfl x99 h.x136 u
  let x69 := R fun u => h.l 4 13 rfl x4 x17 h.x30 x43 x56 u x82 x95 h.x108 h.x121 h.x134 x147 x160 x173 h.x186
  h.t 45 12 rfl x45 x57 x69

theorem s75 (h : Fixed r) : r 158=true → r 94=false → r 151=false → r 87=false → r 144=false → r 84=false → r 145=true → r 105=false → r 99=true → r 11=false → False :=
  fun x158 x94 x151 x87 x144 x84 x145 x105 x99 x11 =>
  let x60 := B fun u => h.t 60 39 rfl u x99 h.x138
  let x68 := R fun u => h.l 52 8 rfl h.x52 x60 u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x172 := B fun u => h.t 68 52 rfl x68 h.x120 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x204 := B fun u => h.t 68 68 rfl x68 h.x136 u
  let x184 := B fun u => h.t 106 39 rfl h.x106 x145 u
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x64 := R fun u => s51 h u x184 x174 x54 x84 x144 x94
  let x212 := B fun u => h.t 64 74 rfl x64 h.x138 u
  let x188 := R fun u => h.l 100 8 rfl h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196 x204 x212
  let x24 := B fun u => h.t 24 82 rfl u h.x106 x188
  let x37 := B fun u => h.t 37 31 rfl u x68 x99
  let x50 := B fun u => h.t 50 69 rfl u h.x119 x188
  let x53 := B fun u => h.t 53 46 rfl u x99 x145
  let x67 := B fun u => h.t 67 39 rfl u h.x106 x145
  let x81 := B fun u => s74 h u x94 x87 x144 x84 x145 x105 x99 x158
  let x88 := B fun u => h.t 88 50 rfl u h.x138 x188
  let x95 := B fun u => h.t 95 25 rfl u h.x120 x145
  let x123 := R fun u => h.l 53 7 rfl x53 x60 x67 h.x74 x81 x88 x95 h.x102 h.x109 h.x116 u h.x130 h.x137 x144 x151
  let x89 := B fun u => h.t 89 17 rfl u h.x106 x123
  let x141 := B fun u => h.t 99 21 rfl x99 h.x120 u
  let x167 := B fun u => h.t 123 22 rfl x123 x145 u
  let x193 := B fun u => h.t 123 35 rfl x123 x158 u
  let x63 := R fun u => h.l 11 13 rfl x11 x24 x37 x50 u h.x76 x89 h.x102 h.x115 h.x128 x141 h.x154 x167 x180 x193
  let x58 := B fun u => h.t 58 65 rfl u x123 x188
  let x85 := B fun u => h.t 64 21 rfl x64 u h.x106
  let x175 := R fun u => h.l 58 9 rfl x58 x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 u x184
  h.t 63 56 rfl x63 h.x119 x175

theorem s76 (h : Fixed r) : r 85=false → r 133=false → r 155=false → r 94=false → r 127=false → r 87=false → r 144=false → r 84=false → r 145=true → r 79=false → r 78=false → r 73=false → r 60=false → r 177=false → r 56=false → r 77=false → r 66=false → r 34=false → r 54=false → r 175=false → r 44=true → False :=
  fun x85 x133 x155 x94 x127 x87 x144 x84 x145 x79 x78 x73 x60 x177 x56 x77 x66 x34 x54 x175 x44 =>
  let x67 := B fun u => h.t 67 39 rfl u h.x106 x145
  let x184 := B fun u => h.t 106 39 rfl h.x106 x145 u
  let x193 := R fun u => h.l 67 9 rfl x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184 u
  let x45 := B fun u => h.t 45 74 rfl u h.x119 x193
  let x58 := R fun u => h.l 58 9 rfl u x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184
  let x89 := B fun u => h.t 58 31 rfl x58 u h.x120
  let x23 := R fun u => h.l 23 11 rfl u x34 x45 x56 x67 x78 x89 h.x100 h.x111 h.x122 x133 x144 x155 h.x166 x177
  let x72 := B fun u => h.t 44 14 rfl x44 x58 u
  let x82 := B fun u => h.t 44 38 rfl x44 u h.x120
  let x97 := B fun u => h.t 97 48 rfl u x145 x193
  let x107 := R fun u => h.l 67 5 rfl x67 x72 x77 x82 x87 h.x92 x97 h.x102 u h.x112 h.x117 h.x122 x127 h.x132 h.x137
  let x69 := B fun u => h.t 69 38 rfl u x107 x145
  let x75 := B fun u => h.t 44 31 rfl x44 u h.x106
  let x68 := R fun u => h.l 52 8 rfl h.x52 x60 u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x48 := B fun u => h.t 48 10 rfl u x58 x68
  let x90 := B fun u => h.t 44 46 rfl x44 u h.x136
  let x42 := R fun u => h.l 30 6 rfl h.x30 h.x36 u x48 x54 x60 x66 x72 x78 x84 x90 h.x96 h.x102 h.x108 h.x114
  let x81 := B fun u => h.t 42 39 rfl x42 u h.x120
  let x83 := B fun u => h.t 83 55 rfl u h.x138 x193
  let x91 := B fun u => h.t 44 47 rfl x44 u h.x138
  let x95 := B fun u => h.t 95 25 rfl u h.x120 x145
  let x71 := R fun u => h.l 69 2 rfl x69 u x73 x75 x77 x79 x81 x83 x85 x87 x89 x91 h.x93 x95 x97
  h.t 23 48 rfl x23 x71 h.x119

theorem s77 (h : Fixed r) : r 49=true → r 135=false → r 147=false → r 127=false → r 159=false → r 87=false → r 145=true → r 105=false → r 141=false → r 177=false → r 37=false → r 17=false → r 86=true → r 77=false → r 47=false → False :=
  fun x49 x135 x147 x127 x159 x87 x145 x105 x141 x177 x37 x17 x86 x77 x47 =>
  let x27 := B fun u => h.t 27 59 rfl u x86 x145
  let x67 := B fun u => h.t 67 39 rfl u h.x106 x145
  let x97 := B fun u => h.t 49 48 rfl x49 u x145
  let x123 := B fun u => h.t 49 37 rfl x49 x86 u
  let x171 := B fun u => h.t 119 26 rfl h.x119 x145 u
  let x189 := B fun u => h.t 49 70 rfl x49 h.x119 u
  let x183 := R fun u => h.l 105 6 rfl x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 x171 x177 u x189
  let x107 := B fun u => h.t 107 38 rfl u x145 x183
  let x57 := R fun u => h.l 17 10 rfl x17 x27 x37 x47 u x67 x77 x87 x97 x107 h.x117 x127 h.x137 x147 h.x157
  h.t 57 63 rfl x57 h.x120 x183

theorem s78 (h : Fixed r) : r 54=false → r 133=false → r 155=false → r 94=false → r 127=false → r 159=false → r 87=false → r 144=false → r 84=false → r 145=true → r 99=true → r 73=false → r 176=true → r 77=false → r 66=false → r 34=false → r 27=false → r 49=false → False :=
  fun x54 x133 x155 x94 x127 x159 x87 x144 x84 x145 x99 x73 x176 x77 x66 x34 x27 x49 =>
  let x60 := B fun u => h.t 60 39 rfl u x99 h.x138
  let x68 := R fun u => h.l 52 8 rfl h.x52 x60 u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x16 := B fun u => h.t 16 52 rfl u x68 h.x120
  let x64 := B fun u => h.t 64 56 rfl u h.x120 x176
  let x184 := B fun u => h.t 106 39 rfl h.x106 x145 u
  let x174 := R fun u => s51 h x64 x184 u x54 x84 x144 x94
  let x38 := B fun u => h.t 38 68 rfl u h.x106 x174
  let x79 := B fun u => h.t 79 20 rfl u x99 h.x119
  let x78 := B fun u => h.t 78 21 rfl u x99 h.x120
  let x177 := B fun u => h.t 99 39 rfl x99 h.x138 u
  let x56 := B fun u => h.t 56 43 rfl u x99 h.x142
  let x175 := B fun u => h.t 174 1 rfl x174 u x176
  let x24 := B fun u => h.t 24 75 rfl u x99 x174
  let x44 := R fun u => h.l 24 10 rfl x24 x34 u x54 x64 h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164
  let x85 := R fun u => s76 h u x133 x155 x94 x127 x87 x144 x84 x145 x79 x78 x73 x60 x177 x56 x77 x66 x34 x54 x175 x44
  let x71 := B fun u => h.t 71 14 rfl u x85 x99
  let x82 := B fun u => h.t 44 38 rfl x44 u h.x120
  h.l 16 11 rfl x16 x27 x38 x49 x60 x71 x82 h.x93 h.x104 h.x115 h.x126 h.x137 h.x148 x159 h.x170

theorem s79 (h : Fixed r) : r 85=true → r 133=false → r 125=true → r 67=false → r 99=true → r 16=false → r 27=false → r 49=false → r 54=true → r 82=false → False :=
  fun x85 x133 x125 x67 x99 x16 x27 x49 x54 x82 =>
  let x60 := B fun u => h.t 60 39 rfl u x99 h.x138
  let x71 := B fun u => h.t 71 14 rfl u x85 x99
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x38 := R fun u => h.l 16 11 rfl x16 x27 u x49 x60 x71 x82 h.x93 h.x104 h.x115 h.x126 h.x137 h.x148 x159 h.x170
  let x158 := B fun u => h.t 54 52 rfl x54 h.x106 u
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x22 := B fun u => h.t 22 77 rfl u x99 x176
  let x28 := B fun u => h.t 28 57 rfl u x85 h.x142
  let x34 := B fun u => h.t 34 51 rfl u x85 h.x136
  let x155 := B fun u => h.t 85 35 rfl x85 h.x120 u
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x23 := B fun u => h.t 23 31 rfl u x54 x85
  let x45 := B fun u => h.t 45 40 rfl u x85 x125
  let x89 := R fun u => s67 h x99 x133 x155 x144 x34 x23 u x45 x67
  let x40 := B fun u => h.t 40 49 rfl u x89 h.x138
  let x46 := B fun u => h.t 38 8 rfl x38 u x54
  let x58 := B fun u => h.t 58 31 rfl u x89 h.x120
  let x64 := B fun u => h.t 64 21 rfl u x85 h.x106
  let x94 := B fun u => h.t 89 5 rfl x89 u x99
  let x88 := R fun u => h.l 16 6 rfl x16 x22 x28 x34 x40 x46 h.x52 x58 x64 h.x70 h.x76 x82 u x94 h.x100
  h.t 38 50 rfl x38 x88 h.x138

set_option maxHeartbeats 800000 in
theorem s80 (h : Fixed r) : r 127=false → r 147=false → r 133=false → r 155=false → r 135=false → r 94=false → False :=
  fun x127 x147 x133 x155 x135 x94 =>
  let x125 := R fun u => s19 h x155 x133 x135 x94 x147 x127 u
  let x84 := B fun u => s43 h u x133 x155 x135 x94 x147 x127
  let x145 := R fun u => s68 h u x133 x155 x135 x94 x147 x127
  let x99 := R fun u => s73 h u x155 x135 x94 x147 x125 x84 x145
  let x60 := B fun u => h.t 60 39 rfl u x99 h.x138
  let x68 := R fun u => h.l 52 8 rfl h.x52 x60 u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x172 := B fun u => h.t 68 52 rfl x68 h.x120 u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x73 := B fun u => h.t 73 26 rfl u x99 x125
  let x151 := B fun u => h.t 99 26 rfl x99 x125 u
  let x105 := B fun u => h.t 105 20 rfl u x125 x145
  let x11 := B fun u => h.t 11 57 rfl u x68 x125
  let x158 := B fun u => s75 h u x94 x151 x87 x144 x84 x145 x105 x99 x11
  let x182 := B fun u => h.t 68 57 rfl x68 x125 u
  let x176 := R fun u => h.l 98 6 rfl h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u x182
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x77 := B fun u => h.t 68 9 rfl x68 u x86
  let x66 := B fun u => h.t 66 20 rfl u x86 h.x106
  let x34 := B fun u => h.t 34 52 rfl u x86 h.x138
  let x27 := B fun u => h.t 27 59 rfl u x86 x145
  let x141 := B fun u => h.t 99 21 rfl x99 h.x120 u
  let x177 := B fun u => h.t 99 39 rfl x99 h.x138 u
  let x37 := B fun u => h.t 37 31 rfl u x68 x99
  let x17 := B fun u => h.t 17 51 rfl u x68 h.x119
  let x47 := B fun u => h.t 47 39 rfl u x86 x125
  let x49 := B fun u => s77 h u x135 x147 x127 x159 x87 x145 x105 x141 x177 x37 x17 x86 x77 x47
  let x54 := R fun u => s78 h u x133 x155 x94 x127 x159 x87 x144 x84 x145 x99 x73 x176 x77 x66 x34 x27 x49
  let x40 := B fun u => h.t 40 14 rfl u x54 x68
  let x67 := B fun u => h.t 67 39 rfl u h.x106 x145
  let x16 := B fun u => h.t 16 52 rfl u x68 h.x120
  let x82 := B fun u => h.t 54 14 rfl x54 x68 u
  let x85 := B fun u => s79 h u x133 x125 x67 x99 x16 x27 x49 x54 x82
  let x58 := R fun u => h.l 40 9 rfl x40 x49 u x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166
  let x180 := B fun u => h.t 58 61 rfl x58 h.x119 u
  let x196 := B fun u => h.t 54 71 rfl x54 x125 u
  let x204 := B fun u => h.t 68 68 rfl x68 h.x136 u
  let x188 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196 x204
  let x88 := B fun u => h.t 88 50 rfl u h.x138 x188
  let x95 := B fun u => h.t 95 25 rfl u h.x120 x145
  let x123 := B fun u => h.t 58 65 rfl x58 u x188
  let x48 := B fun u => h.t 48 10 rfl u x58 x68
  let x61 := B fun u => h.t 54 7 rfl x54 u x68
  let x191 := B fun u => h.t 99 46 rfl x99 x145 u
  let x35 := R fun u => h.e 35 13 rfl u x48 x61 h.x74 x87 h.x100 h.x113 h.x126 h.x139 h.x152 h.x165 h.x178 x191 x204
  let x72 := B fun u => h.t 58 14 rfl x58 u x86
  let x97 := B fun u => h.t 58 39 rfl x58 u h.x136
  let x107 := R fun u => h.l 67 5 rfl x67 x72 x77 x82 x87 h.x92 x97 h.x102 u h.x112 h.x117 h.x122 x127 h.x132 h.x137
  let x179 := B fun u => h.t 35 72 rfl x35 x107 u
  h.l 88 7 rfl x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151 x158 h.x165 x172 x179 h.x186

theorem s81 (h : Fixed r) : r 67=false → r 133=false → r 144=false → r 155=false → r 135=false → r 147=false → r 94=false → r 54=true → False :=
  fun x67 x133 x144 x155 x135 x147 x94 x54 =>
  let x158 := B fun u => h.t 54 52 rfl x54 h.x106 u
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x34 := B fun u => h.t 34 52 rfl u x86 h.x138
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x45 := B fun u => h.t 45 41 rfl u x86 x127
  let x85 := B fun u => h.t 85 21 rfl u h.x106 x127
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x159 := B fun u => h.t 142 17 rfl h.x142 u x176
  let x145 := B fun u => h.t 127 9 rfl x127 h.x136 u
  let x151 := R fun u => s42 h x149 x133 x155 x135 x147 u x159 x145 x158
  let x175 := B fun u => h.t 127 24 rfl x127 x151 u
  let x184 := B fun u => h.t 54 65 rfl x54 h.x119 u
  let x58 := R fun u => h.l 58 9 rfl u x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184
  let x56 := B fun u => h.t 54 2 rfl x54 u x58
  let x78 := B fun u => h.t 78 49 rfl u x127 x176
  let x89 := B fun u => h.t 89 31 rfl u h.x120 x151
  let x125 := B fun u => h.t 125 13 rfl u h.x138 x151
  let x141 := B fun u => h.t 106 35 rfl h.x106 u x176
  let x161 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157 u h.x165
  let x193 := R fun u => h.l 67 9 rfl x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184 u
  let x177 := B fun u => h.t 161 16 rfl x161 u x193
  let x23 := R fun u => h.l 23 11 rfl u x34 x45 x56 x67 x78 x89 h.x100 h.x111 h.x122 x133 x144 x155 h.x166 x177
  let x123 := B fun u => h.t 119 4 rfl h.x119 u x127
  let x171 := B fun u => h.t 151 10 rfl x151 x161 u
  let x183 := B fun u => h.t 119 32 rfl h.x119 x151 u
  let x195 := B fun u => h.t 127 34 rfl x127 x161 u
  let x201 := B fun u => h.t 151 25 rfl x151 x176 u
  let x189 := R fun u => h.l 117 6 rfl h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 x171 x177 x183 u x195 x201
  h.t 23 83 rfl x23 h.x106 x189

theorem s82 (h : Fixed r) : r 184=false → r 173=false → r 141=false → r 135=false → r 133=false → r 147=false → r 155=false → r 177=false → r 159=false → r 60=false → r 89=false → r 56=false → r 78=false → r 67=false → r 34=false → r 144=false → r 94=false → r 175=false → False :=
  fun x184 x173 x141 x135 x133 x147 x155 x177 x159 x60 x89 x56 x78 x67 x34 x144 x94 x175 =>
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x85 := B fun u => h.t 85 21 rfl u h.x106 x127
  let x193 := R fun u => h.l 67 9 rfl x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184 u
  let x45 := B fun u => h.t 45 74 rfl u h.x119 x193
  let x188 := R fun u => h.l 34 11 rfl x34 x45 x56 x67 x78 x89 h.x100 h.x111 h.x122 x133 x144 x155 h.x166 x177 u
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x68 := R fun u => h.l 52 8 rfl h.x52 x60 u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x105 := B fun u => h.t 68 37 rfl x68 u h.x142
  let x123 := B fun u => h.t 119 4 rfl h.x119 u x127
  let x183 := B fun u => h.t 183 5 rfl u x188 x193
  let x23 := R fun u => h.l 23 11 rfl u x34 x45 x56 x67 x78 x89 h.x100 h.x111 h.x122 x133 x144 x155 h.x166 x177
  let x189 := B fun u => h.t 23 83 rfl x23 h.x106 u
  let x171 := R fun u => h.l 105 6 rfl x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 u x177 x183 x189
  let x41 := B fun u => h.t 41 65 rfl u h.x106 x171
  let x58 := R fun u => h.l 58 9 rfl u x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184
  let x63 := B fun u => h.t 58 5 rfl x58 u x68
  let x101 := B fun u => h.t 101 35 rfl u h.x136 x171
  let x145 := B fun u => h.t 127 9 rfl x127 h.x136 u
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x125 := R fun u => h.l 101 4 rfl x101 x105 h.x109 h.x113 h.x117 h.x121 u h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x162 := B fun u => h.t 136 26 rfl h.x136 u x188
  let x107 := R fun u => h.l 30 11 rfl h.x30 x41 h.x52 x63 h.x74 x85 h.x96 u h.x118 h.x129 h.x140 x151 x162 x173 x184
  let x143 := R fun u => h.l 131 2 rfl h.x131 x133 x135 h.x137 h.x139 x141 u x145 x147 x149 x151 h.x153 x155 h.x157 x159
  h.t 107 18 rfl x107 x125 x143

theorem s83 (h : Fixed r) : r 184=false → r 144=false → r 94=false → r 133=false → r 135=false → r 155=false → r 147=false → r 177=false → r 78=false → r 159=false → r 56=false → r 67=false → r 34=false → r 99=true → r 89=false → False :=
  fun x184 x144 x94 x133 x135 x155 x147 x177 x78 x159 x56 x67 x34 x99 x89 =>
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x173 := B fun u => h.t 99 37 rfl x99 h.x136 u
  let x141 := B fun u => h.t 99 21 rfl x99 h.x120 u
  let x60 := B fun u => h.t 60 39 rfl u x99 h.x138
  let x175 := R fun u => s82 h x184 x173 x141 x135 x133 x147 x155 x177 x159 x60 x89 x56 x78 x67 x34 x144 x94 u
  let x151 := B fun u => h.t 127 24 rfl x127 u x175
  let x145 := B fun u => h.t 127 9 rfl x127 h.x136 u
  let x158 := R fun u => s42 h x149 x133 x155 x135 x147 x151 x159 x145 u
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x23 := B fun u => h.t 23 76 rfl u x99 x175
  let x45 := R fun u => s67 h x99 x133 x155 x144 x34 x23 x89 u x67
  let x86 := B fun u => h.t 45 41 rfl x45 u x127
  let x68 := R fun u => h.l 68 6 rfl u h.x74 x80 x86 h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152
  let x172 := B fun u => h.t 68 52 rfl x68 h.x120 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x204 := B fun u => h.t 68 68 rfl x68 h.x136 u
  let x212 := B fun u => h.t 138 37 rfl h.x138 x175 u
  let x188 := R fun u => h.l 100 8 rfl h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196 x204 x212
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x87 := B fun u => h.t 68 19 rfl x68 u h.x106
  let x105 := B fun u => h.t 68 37 rfl x68 u h.x142
  let x123 := B fun u => h.t 119 4 rfl h.x119 u x127
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x195 := B fun u => h.t 45 75 rfl x45 h.x120 u
  let x168 := R fun u => h.l 78 9 rfl x78 x87 h.x96 x105 h.x114 x123 h.x132 x141 x150 x159 u x177 h.x186 x195 x204
  let x194 := B fun u => h.t 142 26 rfl h.x142 x168 u
  let x214 := B fun u => h.t 136 39 rfl h.x136 x175 u
  h.l 74 10 rfl h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 x184 x194 x204 x214

theorem s84 (h : Fixed r) : r 133=false → r 135=false → r 177=false → r 67=false → r 94=false → r 184=false → r 155=false → r 147=false → r 144=false → r 159=false → r 78=false → r 56=false → r 34=false → r 99=true → False :=
  fun x133 x135 x177 x67 x94 x184 x155 x147 x144 x159 x78 x56 x34 x99 =>
  let x89 := R fun u => s83 h x184 x144 x94 x133 x135 x155 x147 x177 x78 x159 x56 x67 x34 x99 u
  let x58 := B fun u => h.t 58 31 rfl u x89 h.x120
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x85 := B fun u => h.t 85 21 rfl u h.x106 x127
  let x175 := R fun u => h.l 58 9 rfl x58 x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 u x184
  let x101 := B fun u => h.t 101 37 rfl u h.x138 x175
  let x40 := B fun u => h.t 40 49 rfl u x89 h.x138
  let x49 := R fun u => h.l 40 9 rfl x40 u x58 x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166
  let x9 := B fun u => h.t 9 40 rfl u x49 x89
  let x23 := B fun u => h.t 23 76 rfl u x99 x175
  let x37 := B fun u => h.t 37 69 rfl u h.x106 x175
  let x51 := B fun u => h.t 51 38 rfl u x89 x127
  let x65 := B fun u => h.t 65 55 rfl u h.x120 x175
  let x79 := B fun u => h.t 79 20 rfl u x99 h.x119
  let x149 := B fun u => h.t 89 30 rfl x89 h.x119 u
  let x163 := B fun u => h.t 49 57 rfl x49 h.x106 u
  let x191 := B fun u => h.t 49 71 rfl x49 h.x120 u
  let x205 := B fun u => h.t 49 78 rfl x49 x127 u
  let x107 := R fun u => h.l 9 14 rfl x9 x23 x37 x51 x65 x79 h.x93 u h.x121 x135 x149 x163 x177 x191 x205
  let x105 := B fun u => h.t 105 1 rfl u h.x106 x107
  let x141 := B fun u => h.t 99 21 rfl x99 h.x120 u
  let x145 := B fun u => h.t 127 9 rfl x127 h.x136 u
  let x151 := B fun u => h.t 89 31 rfl x89 h.x120 u
  let x143 := R fun u => h.l 131 2 rfl h.x131 x133 x135 h.x137 h.x139 x141 u x145 x147 x149 x151 h.x153 x155 h.x157 x159
  let x125 := B fun u => h.t 107 18 rfl x107 u x143
  h.l 101 4 rfl x101 x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157

theorem s85 (h : Fixed r) : r 78=false → r 159=false → r 184=false → r 144=false → r 94=false → r 177=false → r 135=false → r 147=false → r 133=false → r 155=false → r 67=false → r 89=true → False :=
  fun x78 x159 x184 x144 x94 x177 x135 x147 x133 x155 x67 x89 =>
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x40 := B fun u => h.t 40 49 rfl u x89 h.x138
  let x58 := B fun u => h.t 58 31 rfl u x89 h.x120
  let x85 := B fun u => h.t 85 21 rfl u h.x106 x127
  let x49 := R fun u => h.l 40 9 rfl x40 u x58 x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166
  let x84 := B fun u => h.t 49 35 rfl x49 u h.x119
  let x149 := B fun u => h.t 89 30 rfl x89 h.x119 u
  let x151 := B fun u => h.t 89 31 rfl x89 h.x120 u
  let x145 := B fun u => h.t 127 9 rfl x127 h.x136 u
  let x158 := R fun u => s42 h x149 x133 x155 x135 x147 x151 x159 x145 u
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x123 := B fun u => h.t 89 17 rfl x89 h.x106 u
  let x175 := R fun u => h.l 58 9 rfl x58 x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 u x184
  let x141 := B fun u => s0 h x175 u
  let x183 := B fun u => h.t 89 47 rfl x89 h.x136 u
  let x189 := B fun u => h.t 49 70 rfl x49 h.x119 u
  let x195 := B fun u => h.t 89 53 rfl x89 h.x142 u
  let x171 := R fun u => h.l 111 6 rfl h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 u x177 x183 x189 x195
  let x204 := B fun u => h.t 138 33 rfl h.x138 x171 u
  let x214 := B fun u => h.t 136 39 rfl h.x136 x175 u
  let x194 := R fun u => h.l 74 10 rfl h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 x184 u x204 x214
  let x60 := B fun u => h.t 60 67 rfl u x127 x194
  let x69 := B fun u => h.t 49 20 rfl x49 u x89
  let x101 := B fun u => h.t 101 37 rfl u h.x138 x175
  let x105 := B fun u => h.t 105 33 rfl u h.x138 x171
  let x125 := R fun u => h.l 101 4 rfl x101 x105 h.x109 h.x113 h.x117 h.x121 u h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157
  let x87 := B fun u => h.t 49 38 rfl x49 u x125
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x168 := B fun u => h.t 142 26 rfl h.x142 u x194
  h.l 60 9 rfl x60 x69 x78 x87 h.x96 x105 h.x114 x123 h.x132 x141 x150 x159 x168 x177 h.x186

theorem s86 (h : Fixed r) : r 99=false → r 135=false → r 147=false → r 159=false → r 94=false → r 177=false → r 133=false → r 155=false → r 175=true → False :=
  fun x99 x135 x147 x159 x94 x177 x133 x155 x175 =>
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x85 := B fun u => h.t 85 21 rfl u h.x106 x127
  let x101 := B fun u => h.t 101 37 rfl u h.x138 x175
  let x141 := B fun u => s0 h x175 u
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x145 := B fun u => h.t 127 9 rfl x127 h.x136 u
  let x151 := B fun u => h.t 127 24 rfl x127 u x175
  let x143 := R fun u => h.l 131 2 rfl h.x131 x133 x135 h.x137 h.x139 x141 u x145 x147 x149 x151 h.x153 x155 h.x157 x159
  let x158 := R fun u => s42 h x149 x133 x155 x135 x147 x151 x159 x145 u
  let x173 := B fun u => h.t 143 15 rfl x143 x158 u
  let x95 := B fun u => h.t 95 24 rfl u h.x119 x143
  let x97 := B fun u => h.t 97 39 rfl u h.x136 x175
  let x91 := R fun u => s1 h u x95 x94 x97 x99 x101
  let x181 := B fun u => h.t 91 45 rfl x91 h.x136 u
  let x189 := B fun u => h.t 127 31 rfl x127 x158 u
  let x197 := B fun u => h.t 119 39 rfl h.x119 x158 u
  let x125 := R fun u => h.l 85 8 rfl x85 h.x93 x101 h.x109 h.x117 u x133 x141 x149 h.x157 h.x165 x173 x181 x189 x197
  let x75 := B fun u => h.t 75 50 rfl u x125 x175
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x105 := B fun u => h.t 91 14 rfl x91 u h.x119
  let x123 := B fun u => h.t 119 4 rfl h.x119 u x127
  let x81 := R fun u => h.l 75 6 rfl x75 u x87 h.x93 x99 x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159
  let x161 := B fun u => h.t 125 18 rfl x125 x143 u
  let x185 := B fun u => h.t 91 47 rfl x91 h.x138 u
  let x193 := B fun u => h.t 91 51 rfl x91 h.x142 u
  let x169 := R fun u => h.l 141 4 rfl x141 x145 x149 h.x153 h.x157 x161 h.x165 u x173 x177 x181 x185 x189 x193 x197
  h.t 81 44 rfl x81 x125 x169

theorem s87 (h : Fixed r) : r 141=false → r 135=false → r 133=false → r 147=false → r 155=false → r 91=false → r 99=false → r 97=false → r 94=false → r 177=false → r 159=false → r 105=false → False :=
  fun x141 x135 x133 x147 x155 x91 x99 x97 x94 x177 x159 x105 =>
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x123 := B fun u => h.t 119 4 rfl h.x119 u x127
  let x171 := R fun u => h.l 93 6 rfl h.x93 x99 x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 u x177
  let x101 := B fun u => h.t 101 35 rfl u h.x136 x171
  let x95 := R fun u => s1 h x91 u x94 x97 x99 x101
  let x143 := B fun u => h.t 95 24 rfl x95 h.x119 u
  let x145 := B fun u => h.t 127 9 rfl x127 h.x136 u
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x125 := R fun u => h.l 101 4 rfl x101 x105 h.x109 h.x113 h.x117 h.x121 u h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  h.l 131 2 rfl h.x131 x133 x135 h.x137 h.x139 x141 x143 x145 x147 x149 x151 h.x153 x155 h.x157 x159

theorem s88 (h : Fixed r) : r 105=true → r 155=false → r 147=false → r 123=false → r 67=false → r 99=false → r 83=false → r 75=false → r 163=false → False :=
  fun x105 x155 x147 x123 x67 x99 x83 x75 x163 =>
  let x91 := B fun u => h.t 91 14 rfl u x105 h.x119
  let x107 := B fun u => h.t 105 1 rfl x105 h.x106 u
  let x171 := B fun u => h.t 105 33 rfl x105 h.x138 u
  let x179 := B fun u => h.t 105 37 rfl x105 h.x142 u
  h.l 67 8 rfl x67 x75 x83 x91 x99 x107 h.x115 x123 h.x131 h.x139 x147 x155 x163 x171 x179

set_option maxHeartbeats 800000 in
theorem s89 (h : Fixed r) : r 94=false → r 133=false → r 184=false → r 144=false → r 147=false → r 155=false → r 135=false → r 177=false → r 159=false → r 67=false → r 56=false → r 78=false → r 34=false → False :=
  fun x94 x133 x184 x144 x147 x155 x135 x177 x159 x67 x56 x78 x34 =>
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x85 := B fun u => h.t 85 21 rfl u h.x106 x127
  let x89 := B fun u => s85 h x78 x159 x184 x144 x94 x177 x135 x147 x133 x155 x67 u
  let x99 := B fun u => s84 h x133 x135 x177 x67 x94 x184 x155 x147 x144 x159 x78 x56 x34 u
  let x175 := B fun u => s86 h x99 x135 x147 x159 x94 x177 x133 x155 u
  let x58 := R fun u => h.l 58 9 rfl u x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184
  let x97 := B fun u => h.t 58 39 rfl x58 u h.x136
  let x193 := R fun u => h.l 67 9 rfl x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184 u
  let x91 := B fun u => h.t 91 51 rfl u h.x142 x193
  let x123 := B fun u => h.t 119 4 rfl h.x119 u x127
  let x83 := B fun u => h.t 83 55 rfl u h.x138 x193
  let x45 := B fun u => h.t 45 74 rfl u h.x119 x193
  let x23 := R fun u => h.l 23 11 rfl u x34 x45 x56 x67 x78 x89 h.x100 h.x111 h.x122 x133 x144 x155 h.x166 x177
  let x75 := B fun u => h.t 23 52 rfl x23 u x127
  let x188 := R fun u => h.l 34 11 rfl x34 x45 x56 x67 x78 x89 h.x100 h.x111 h.x122 x133 x144 x155 h.x166 x177 u
  let x163 := B fun u => h.t 138 25 rfl h.x138 u x188
  let x105 := B fun u => s88 h u x155 x147 x123 x67 x99 x83 x75 x163
  let x141 := R fun u => s87 h u x135 x133 x147 x155 x91 x99 x97 x94 x177 x159 x105
  let x176 := B fun u => h.t 106 35 rfl h.x106 x141 u
  let x182 := B fun u => h.t 58 62 rfl x58 h.x120 u
  let x158 := R fun u => h.l 98 6 rfl h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176 x182
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x54 := B fun u => s81 h x67 x133 x144 x155 x135 x147 x94 u
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x64 := R fun u => s51 h u x184 x174 x54 x84 x144 x94
  let x101 := B fun u => h.t 64 37 rfl x64 u h.x138
  let x143 := B fun u => h.t 141 1 rfl x141 h.x142 u
  let x145 := B fun u => h.t 127 9 rfl x127 h.x136 u
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x151 := R fun u => h.l 143 1 rfl x143 x144 x145 h.x146 x147 h.x148 x149 x150 u h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x125 := B fun u => h.t 125 13 rfl u h.x138 x151
  let x81 := R fun u => h.l 81 4 rfl u x85 x89 h.x93 x97 x101 x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137
  let x35 := B fun u => h.t 35 46 rfl u x81 x127
  let x95 := R fun u => s1 h x91 u x94 x97 x99 x101
  let x48 := B fun u => h.t 48 47 rfl u x95 h.x142
  let x61 := B fun u => h.t 61 66 rfl u x127 x193
  let x87 := B fun u => h.t 23 64 rfl x23 u x151
  let x191 := B fun u => h.t 81 55 rfl x81 h.x136 u
  let x172 := B fun u => h.t 151 21 rfl x151 u x193
  let x180 := B fun u => h.t 58 61 rfl x58 h.x119 u
  let x68 := R fun u => h.l 68 8 rfl u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  let x204 := B fun u => h.t 68 68 rfl x68 h.x136 u
  h.e 35 13 rfl x35 x48 x61 h.x74 x87 h.x100 h.x113 h.x126 h.x139 h.x152 h.x165 h.x178 x191 x204

theorem s90 (h : Fixed r) : r 78=false → r 54=false → r 94=false → r 184=false → r 144=false → r 34=true → False :=
  fun x78 x54 x94 x184 x144 x34 =>
  let x86 := B fun u => h.t 34 52 rfl x34 u h.x138
  let x158 := R fun u => h.l 86 6 rfl x86 h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x68 := R fun u => h.l 68 6 rfl u h.x74 x80 x86 h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152
  let x172 := B fun u => h.t 68 52 rfl x68 h.x120 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x204 := B fun u => h.t 34 85 rfl x34 h.x119 u
  let x188 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196 x204
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x64 := R fun u => s51 h u x184 x174 x54 x84 x144 x94
  let x22 := B fun u => h.t 22 42 rfl u x64 h.x106
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x88 := B fun u => h.t 34 54 rfl x34 u h.x142
  let x90 := R fun u => h.l 76 2 rfl h.x76 x78 x80 x82 x84 x86 x88 u h.x92 x94 h.x96 h.x98 h.x100 h.x102 h.x104
  let x38 := B fun u => h.t 38 26 rfl u x64 x90
  let x46 := B fun u => h.t 46 22 rfl u x68 x90
  let x62 := B fun u => h.t 34 28 rfl x34 u x90
  h.l 22 8 rfl x22 h.x30 x38 x46 x54 x62 h.x70 x78 x86 x94 h.x102 h.x110 h.x118 h.x126 h.x134

theorem s91 (h : Fixed r) : r 85=false → r 67=false → r 82=false → r 94=false → r 56=true → r 174=false → r 105=false → r 89=false → r 133=false → r 184=false → r 150=false → r 145=false → r 149=false → r 144=false → r 147=false → r 155=false → r 141=true → False :=
  fun x85 x67 x82 x94 x56 x174 x105 x89 x133 x184 x150 x145 x149 x144 x147 x155 x141 =>
  let x143 := B fun u => h.t 141 1 rfl x141 h.x142 u
  let x151 := R fun u => h.l 143 1 rfl x143 x144 x145 h.x146 x147 h.x148 x149 x150 u h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x61 := B fun u => h.t 61 45 rfl u h.x106 x151
  let x81 := B fun u => h.t 56 25 rfl x56 u h.x106
  let x97 := B fun u => h.t 97 22 rfl u h.x119 x141
  let x125 := B fun u => h.t 125 13 rfl u h.x138 x151
  let x101 := R fun u => h.l 81 4 rfl x81 x85 x89 h.x93 x97 u x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137
  let x64 := B fun u => h.t 64 37 rfl u x101 h.x138
  let x175 := B fun u => s0 h u x141
  let x193 := R fun u => h.l 67 9 rfl x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184 u
  let x79 := B fun u => h.t 79 57 rfl u h.x136 x193
  let x88 := B fun u => h.t 56 32 rfl x56 u h.x120
  let x91 := B fun u => h.t 91 51 rfl u h.x142 x193
  let x73 := R fun u => h.l 61 3 rfl x61 x64 x67 h.x70 u h.x76 x79 x82 x85 x88 x91 x94 x97 h.x100 h.x103
  let x83 := B fun u => h.t 83 55 rfl u h.x138 x193
  let x160 := B fun u => h.t 142 9 rfl h.x142 x151 u
  let x167 := B fun u => h.t 141 26 rfl x141 u x193
  let x181 := B fun u => h.t 101 40 rfl x101 x141 u
  let x90 := R fun u => h.l 83 7 rfl x83 u x97 h.x104 h.x111 h.x118 x125 h.x132 h.x139 h.x146 h.x153 x160 x167 x174 x181
  h.t 56 17 rfl x56 x73 x90

theorem s92 (h : Fixed r) : r 105=false → r 145=false → r 133=false → r 149=false → r 99=false → r 81=false → r 123=false → r 135=false → r 147=false → r 159=false → r 177=false → r 141=false → False :=
  fun x105 x145 x133 x149 x99 x81 x123 x135 x147 x159 x177 x141 =>
  let x171 := R fun u => h.l 93 6 rfl h.x93 x99 x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 u x177
  let x101 := B fun u => h.t 101 35 rfl u h.x136 x171
  let x87 := R fun u => h.l 81 6 rfl x81 u h.x93 x99 x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165
  let x125 := B fun u => h.t 87 19 rfl x87 h.x106 u
  h.l 101 4 rfl x101 x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157

theorem s93 (h : Fixed r) : r 94=false → r 67=false → r 56=true → r 89=false → r 133=false → r 184=false → r 144=false → r 147=false → r 155=false → r 135=false → r 159=false → r 177=false → r 105=false → False :=
  fun x94 x67 x56 x89 x133 x184 x144 x147 x155 x135 x159 x177 x105 =>
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x85 := B fun u => h.t 85 21 rfl u h.x106 x127
  let x99 := B fun u => h.t 56 43 rfl x56 u h.x142
  let x175 := B fun u => s86 h x99 x135 x147 x159 x94 x177 x133 x155 u
  let x58 := R fun u => h.l 58 9 rfl u x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184
  let x82 := B fun u => h.t 58 24 rfl x58 u h.x106
  let x145 := B fun u => h.t 127 9 rfl x127 h.x136 u
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x81 := B fun u => h.t 56 25 rfl x56 u h.x106
  let x123 := B fun u => h.t 119 4 rfl h.x119 u x127
  let x141 := R fun u => s92 h x105 x145 x133 x149 x99 x81 x123 x135 x147 x159 x177 u
  let x176 := B fun u => h.t 106 35 rfl h.x106 x141 u
  let x182 := B fun u => h.t 56 63 rfl x56 h.x119 u
  let x158 := R fun u => h.l 98 6 rfl h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176 x182
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  s91 h x85 x67 x82 x94 x56 x174 x105 x89 x133 x184 x150 x145 x149 x144 x147 x155 x141

theorem s94 (h : Fixed r) : r 141=true → r 127=true → r 81=false → r 105=true → False :=
  fun x141 x127 x81 x105 =>
  let x176 := B fun u => h.t 106 35 rfl h.x106 x141 u
  let x158 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176
  let x72 := B fun u => h.t 72 33 rfl u x105 h.x138
  let x90 := B fun u => h.t 90 15 rfl u x105 h.x120
  let x99 := B fun u => h.t 99 21 rfl u h.x120 x141
  let x135 := B fun u => h.t 119 8 rfl h.x119 x127 u
  let x144 := B fun u => h.t 138 3 rfl h.x138 x141 u
  let x162 := B fun u => h.t 120 21 rfl h.x120 x141 u
  let x171 := B fun u => h.t 105 33 rfl x105 h.x138 u
  let x189 := B fun u => h.t 127 31 rfl x127 x158 u
  let x180 := R fun u => h.l 72 9 rfl x72 x81 x90 x99 h.x108 h.x117 h.x126 x135 x144 h.x153 x162 x171 u x189 h.x198
  h.t 136 22 rfl h.x136 x158 x180

theorem s95 (h : Fixed r) : r 56=true → r 68=false → r 184=false → r 144=false → r 94=false → r 133=false → r 135=false → r 155=false → r 147=false → r 90=false → r 83=false → r 167=false → r 72=false → r 171=false → r 158=true → False :=
  fun x56 x68 x184 x144 x94 x133 x135 x155 x147 x90 x83 x167 x72 x171 x158 =>
  let x97 := B fun u => h.t 56 41 rfl x56 u h.x138
  let x81 := B fun u => h.t 56 25 rfl x56 u h.x106
  let x99 := B fun u => h.t 56 43 rfl x56 u h.x142
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x189 := B fun u => h.t 127 31 rfl x127 x158 u
  let x162 := R fun u => h.l 72 9 rfl x72 x81 x90 x99 h.x108 h.x117 h.x126 x135 x144 h.x153 u x171 x180 x189 h.x198
  let x160 := B fun u => h.t 158 2 rfl x158 u x162
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x125 := R fun u => h.l 76 7 rfl h.x76 x83 x90 x97 h.x104 h.x111 h.x118 u h.x132 h.x139 h.x146 h.x153 x160 x167 x174
  let x204 := B fun u => h.t 120 42 rfl h.x120 x162 u
  let x84 := B fun u => s35 h x125 x135 x133 x147 x155 x94 u x204
  let x60 := R fun u => h.l 52 8 rfl h.x52 u x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x64 := R fun u => s51 h u x184 x174 x54 x84 x144 x94
  h.t 56 4 rfl x56 x60 x64

theorem s96 (h : Fixed r) : r 133=false → r 159=false → r 155=false → r 135=false → r 147=false → r 144=false → r 94=false → r 67=false → r 177=false → r 78=false → r 184=false → False :=
  fun x133 x159 x155 x135 x147 x144 x94 x67 x177 x78 x184 =>
  let x54 := B fun u => s81 h x67 x133 x144 x155 x135 x147 x94 u
  let x34 := B fun u => s90 h x78 x54 x94 x184 x144 u
  let x56 := R fun u => s89 h x94 x133 x184 x144 x147 x155 x135 x177 x159 x67 u x78 x34
  let x6 := B fun u => h.t 6 50 rfl u x56 h.x106
  let x89 := B fun u => s85 h x78 x159 x184 x144 x94 x177 x135 x147 x133 x155 x67 u
  let x105 := R fun u => s93 h x94 x67 x56 x89 x133 x184 x144 x147 x155 x135 x159 x177 u
  let x68 := B fun u => h.t 68 37 rfl u x105 h.x142
  let x90 := B fun u => h.t 90 15 rfl u x105 h.x120
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x83 := B fun u => h.t 83 22 rfl u x105 x127
  let x167 := B fun u => h.t 105 31 rfl x105 h.x136 u
  let x72 := B fun u => h.t 72 33 rfl u x105 h.x138
  let x171 := B fun u => h.t 105 33 rfl x105 h.x138 u
  let x158 := B fun u => s95 h x56 x68 x184 x144 x94 x133 x135 x155 x147 x90 x83 x167 x72 x171 u
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x149 := B fun u => h.t 105 22 rfl x105 x127 u
  let x145 := B fun u => h.t 127 9 rfl x127 h.x136 u
  let x151 := R fun u => s42 h x149 x133 x155 x135 x147 u x159 x145 x158
  let x21 := B fun u => h.t 21 65 rfl u x86 x151
  let x66 := B fun u => h.t 66 20 rfl u x86 h.x106
  let x81 := B fun u => h.t 56 25 rfl x56 u h.x106
  let x141 := B fun u => s94 h u x127 x81 x105
  let x182 := B fun u => h.t 56 63 rfl x56 h.x119 u
  let x176 := R fun u => h.l 98 6 rfl h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u x182
  let x201 := B fun u => h.t 151 25 rfl x151 x176 u
  let x216 := B fun u => h.t 56 80 rfl x56 h.x136 u
  let x51 := R fun u => h.l 6 15 rfl x6 x21 h.x36 u x66 x81 h.x96 h.x111 h.x126 x141 h.x156 x171 h.x186 x201 x216
  let x125 := B fun u => h.t 125 13 rfl u h.x138 x151
  let x161 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157 u h.x165
  h.t 51 55 rfl x51 h.x106 x161

theorem s97 (h : Fixed r) : r 135=false → r 133=false → r 147=false → r 155=false → r 99=false → r 94=false → r 161=false → r 163=false → r 67=false → r 81=false → r 105=true → False :=
  fun x135 x133 x147 x155 x99 x94 x161 x163 x67 x81 x105 =>
  let x91 := B fun u => h.t 91 14 rfl u x105 h.x119
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x123 := B fun u => h.t 119 4 rfl h.x119 u x127
  let x83 := B fun u => h.t 83 22 rfl u x105 x127
  let x75 := R fun u => s88 h x105 x155 x147 x123 x67 x99 x83 u x163
  let x97 := B fun u => h.t 75 22 rfl x75 u h.x119
  let x101 := B fun u => h.t 75 26 rfl x75 u x127
  let x95 := R fun u => s1 h x91 u x94 x97 x99 x101
  let x141 := B fun u => s94 h u x127 x81 x105
  let x145 := B fun u => h.t 127 9 rfl x127 h.x136 u
  let x149 := B fun u => h.t 105 22 rfl x105 x127 u
  let x125 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 u h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157 x161 h.x165
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x167 := B fun u => h.t 105 31 rfl x105 h.x136 u
  let x143 := R fun u => h.l 139 2 rfl h.x139 x141 u x145 x147 x149 x151 h.x153 x155 h.x157 x159 x161 x163 h.x165 x167
  h.t 95 24 rfl x95 h.x119 x143

set_option maxHeartbeats 800000 in
theorem s98 (h : Fixed r) : r 159=false → r 99=false → r 135=false → r 144=false → r 94=false → r 177=false → r 147=false → r 133=false → r 155=false → r 184=true → r 67=false → r 81=false → False :=
  fun x159 x99 x135 x144 x94 x177 x147 x133 x155 x184 x67 x81 =>
  let x161 := B fun u => h.t 138 23 rfl h.x138 u x184
  let x163 := B fun u => h.t 142 21 rfl h.x142 u x184
  let x105 := B fun u => s97 h x135 x133 x147 x155 x99 x94 x161 x163 x67 x81 u
  let x145 := B fun u => h.t 106 39 rfl h.x106 u x184
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x123 := B fun u => h.t 119 4 rfl h.x119 u x127
  let x141 := R fun u => s92 h x105 x145 x133 x149 x99 x81 x123 x135 x147 x159 x177 u
  let x85 := B fun u => h.t 85 21 rfl u h.x106 x127
  let x143 := B fun u => h.t 141 1 rfl x141 h.x142 u
  let x176 := B fun u => h.t 106 35 rfl h.x106 x141 u
  let x158 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x151 := R fun u => h.l 143 1 rfl x143 x144 x145 h.x146 x147 h.x148 x149 x150 u h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x89 := B fun u => h.t 89 31 rfl u h.x120 x151
  let x97 := B fun u => h.t 97 22 rfl u h.x119 x141
  let x125 := B fun u => h.t 125 13 rfl u h.x138 x151
  let x101 := R fun u => h.l 81 4 rfl x81 x85 x89 h.x93 x97 u x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137
  let x162 := B fun u => h.t 120 21 rfl h.x120 x141 u
  let x171 := B fun u => h.t 158 13 rfl x158 u x184
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x183 := B fun u => h.t 119 32 rfl h.x119 x151 u
  let x189 := B fun u => h.t 127 31 rfl x127 x158 u
  let x168 := R fun u => h.l 147 3 rfl x147 x150 h.x153 h.x156 x159 x162 h.x165 u x171 x174 x177 x180 x183 h.x186 x189
  let x44 := B fun u => h.t 44 62 rfl u h.x106 x168
  let x84 := R fun u => s7 h u x94 x147 x141 x159 x101 x44 x151
  let x49 := B fun u => h.t 49 35 rfl u x84 h.x119
  let x60 := B fun u => h.t 60 41 rfl u x101 h.x142
  let x71 := B fun u => h.t 71 35 rfl u h.x106 x141
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x181 := B fun u => h.t 101 40 rfl x101 x141 u
  let x192 := B fun u => h.t 84 54 rfl x84 h.x138 u
  let x38 := R fun u => h.l 38 11 rfl u x49 x60 x71 x82 h.x93 h.x104 h.x115 h.x126 h.x137 h.x148 x159 h.x170 x181 x192
  let x72 := B fun u => h.t 72 48 rfl u h.x120 x168
  let x90 := R fun u => h.l 72 9 rfl x72 x81 u x99 h.x108 h.x117 h.x126 x135 x144 h.x153 x162 x171 x180 x189 h.x198
  h.t 38 52 rfl x38 x90 h.x142

theorem s99 (h : Fixed r) : r 35=false → r 191=false → r 195=false → r 135=false → r 155=false → r 127=true → r 184=true → r 177=false → r 159=false → r 147=false → r 144=false → r 141=true → False :=
  fun x35 x191 x195 x135 x155 x127 x184 x177 x159 x147 x144 x141 =>
  let x145 := B fun u => h.t 106 39 rfl h.x106 u x184
  let x176 := B fun u => h.t 106 35 rfl h.x106 x141 u
  let x158 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x160 := B fun u => h.t 136 24 rfl h.x136 u x184
  let x175 := B fun u => s0 h u x141
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x143 := B fun u => h.t 141 1 rfl x141 h.x142 u
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x151 := R fun u => h.l 143 1 rfl x143 x144 x145 h.x146 x147 h.x148 x149 x150 u h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x162 := B fun u => h.t 120 21 rfl h.x120 x141 u
  let x171 := B fun u => h.t 158 13 rfl x158 u x184
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x183 := B fun u => h.t 119 32 rfl h.x119 x151 u
  let x189 := B fun u => h.t 127 31 rfl x127 x158 u
  let x168 := R fun u => h.l 147 3 rfl x147 x150 h.x153 h.x156 x159 x162 h.x165 u x171 x174 x177 x180 x183 h.x186 x189
  let x185 := B fun u => h.t 151 17 rfl x151 x168 u
  let x200 := B fun u => h.t 136 32 rfl h.x136 x168 u
  let x190 := R fun u => h.l 130 5 rfl h.x130 x135 h.x140 x145 x150 x155 x160 h.x165 h.x170 x175 x180 x185 u x195 x200
  let x48 := B fun u => h.t 48 71 rfl u h.x119 x190
  let x61 := B fun u => h.t 61 45 rfl u h.x106 x151
  let x87 := B fun u => h.t 87 32 rfl u h.x119 x151
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x86 := B fun u => h.t 86 41 rfl u x127 x168
  let x68 := R fun u => h.l 68 6 rfl u h.x74 x80 x86 h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152
  let x204 := B fun u => h.t 68 68 rfl x68 h.x136 u
  h.e 35 13 rfl x35 x48 x61 h.x74 x87 h.x100 h.x113 h.x126 h.x139 h.x152 h.x165 h.x178 x191 x204

theorem s100 (h : Fixed r) : r 159=false → r 147=false → r 155=false → r 184=true → r 135=false → r 133=false → r 127=true → r 177=false → r 144=false → r 81=true → False :=
  fun x159 x147 x155 x184 x135 x133 x127 x177 x144 x81 =>
  let x145 := B fun u => h.t 106 39 rfl h.x106 u x184
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x35 := B fun u => h.t 35 46 rfl u x81 x127
  let x191 := B fun u => h.t 81 55 rfl x81 h.x136 u
  let x195 := B fun u => h.t 81 57 rfl x81 h.x138 u
  let x141 := B fun u => s99 h x35 x191 x195 x135 x155 x127 x184 x177 x159 x147 x144 u
  let x161 := B fun u => h.t 138 23 rfl h.x138 u x184
  let x125 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 u h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157 x161 h.x165
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x163 := B fun u => h.t 142 21 rfl h.x142 u x184
  let x143 := R fun u => h.l 137 2 rfl h.x137 h.x139 x141 u x145 x147 x149 x151 h.x153 x155 h.x157 x159 x161 x163 h.x165
  let x167 := B fun u => h.t 119 24 rfl h.x119 x143 u
  let x169 := B fun u => h.t 81 44 rfl x81 x125 u
  let x158 := R fun u => s42 h x149 x133 x155 x135 x147 x151 x159 x145 u
  let x171 := B fun u => h.t 158 13 rfl x158 u x184
  let x173 := B fun u => h.t 81 46 rfl x81 x127 u
  h.l 145 2 rfl x145 x147 x149 x151 h.x153 x155 h.x157 x159 x161 x163 h.x165 x167 x169 x171 x173

theorem s101 (h : Fixed r) : r 67=false → r 177=false → r 144=false → r 133=false → r 155=false → r 159=false → r 147=false → r 135=false → r 94=false → r 78=false → False :=
  fun x67 x177 x144 x133 x155 x159 x147 x135 x94 x78 =>
  let x184 := R fun u => s96 h x133 x159 x155 x135 x147 x144 x94 x67 x177 x78 u
  let x56 := B fun u => h.t 56 64 rfl u h.x120 x184
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x81 := B fun u => s100 h x159 x147 x155 x184 x135 x133 x127 x177 x144 u
  let x99 := R fun u => s98 h x159 u x135 x144 x94 x177 x147 x133 x155 x184 x67 x81
  let x60 := B fun u => h.t 60 39 rfl u x99 h.x138
  let x88 := B fun u => h.t 88 48 rfl u h.x136 x184
  let x141 := B fun u => h.t 99 21 rfl x99 h.x120 u
  let x145 := B fun u => h.t 106 39 rfl h.x106 u x184
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x161 := B fun u => h.t 138 23 rfl h.x138 u x184
  let x125 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 u h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157 x161 h.x165
  let x151 := B fun u => h.t 99 26 rfl x99 x125 u
  let x163 := B fun u => h.t 142 21 rfl h.x142 u x184
  let x143 := R fun u => h.l 137 2 rfl h.x137 h.x139 x141 u x145 x147 x149 x151 h.x153 x155 h.x157 x159 x161 x163 h.x165
  let x95 := B fun u => h.t 95 24 rfl u h.x119 x143
  let x123 := B fun u => h.t 119 4 rfl h.x119 u x127
  let x53 := R fun u => h.l 53 7 rfl u x60 x67 h.x74 x81 x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151
  let x89 := B fun u => h.t 53 36 rfl x53 u x125
  let x158 := R fun u => s42 h x149 x133 x155 x135 x147 x151 x159 x145 u
  let x173 := B fun u => h.t 99 37 rfl x99 h.x136 u
  let x167 := B fun u => h.t 119 24 rfl h.x119 x143 u
  let x69 := B fun u => h.t 69 37 rfl u h.x106 x143
  let x84 := R fun u => s56 h x184 x155 x147 x151 x159 u x158 x149 x173 x95 x167 x69
  let x188 := B fun u => h.t 84 52 rfl x84 h.x136 u
  let x171 := B fun u => h.t 158 13 rfl x158 u x184
  let x169 := R fun u => h.l 145 2 rfl x145 x147 x149 x151 h.x153 x155 h.x157 x159 x161 x163 h.x165 x167 u x171 x173
  let x199 := B fun u => h.t 169 15 rfl x169 x184 u
  h.l 56 11 rfl x56 x67 x78 x89 h.x100 h.x111 h.x122 x133 x144 x155 h.x166 x177 x188 x199 h.x210

theorem s102 (h : Fixed r) : r 135=false → r 144=false → r 94=false → r 177=false → r 147=false → r 133=false → r 155=false → r 159=false → r 67=false → r 184=true → False :=
  fun x135 x144 x94 x177 x147 x133 x155 x159 x67 x184 =>
  let x78 := R fun u => s101 h x67 x177 x144 x133 x155 x159 x147 x135 x94 u
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x81 := B fun u => s100 h x159 x147 x155 x184 x135 x133 x127 x177 x144 u
  let x99 := R fun u => s98 h x159 u x135 x144 x94 x177 x147 x133 x155 x184 x67 x81
  h.t 78 21 rfl x78 x99 h.x120

theorem s103 (h : Fixed r) : r 105=true → r 144=false → r 99=false → r 162=false → r 180=false → r 189=false → r 81=false → False :=
  fun x105 x144 x99 x162 x180 x189 x81 =>
  let x72 := B fun u => h.t 72 33 rfl u x105 h.x138
  let x90 := B fun u => h.t 90 15 rfl u x105 h.x120
  let x135 := B fun u => h.t 105 15 rfl x105 h.x120 u
  let x171 := B fun u => h.t 105 33 rfl x105 h.x138 u
  h.l 72 9 rfl x72 x81 x90 x99 h.x108 h.x117 h.x126 x135 x144 h.x153 x162 x171 x180 x189 h.x198

theorem s104 (h : Fixed r) : r 141=true → r 155=false → r 94=false → r 145=false → r 149=false → r 85=false → r 67=false → r 78=true → r 184=false → False :=
  fun x141 x155 x94 x145 x149 x85 x67 x78 x184 =>
  let x143 := B fun u => h.t 141 1 rfl x141 h.x142 u
  let x144 := B fun u => h.t 138 3 rfl h.x138 x141 u
  let x176 := B fun u => h.t 106 35 rfl h.x106 x141 u
  let x158 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176
  let x147 := B fun u => h.t 136 11 rfl h.x136 u x158
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x151 := R fun u => h.l 143 1 rfl x143 x144 x145 h.x146 x147 h.x148 x149 x150 u h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x175 := B fun u => s0 h u x141
  let x193 := R fun u => h.l 67 9 rfl x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184 u
  let x172 := B fun u => h.t 151 21 rfl x151 u x193
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x58 := R fun u => h.l 58 9 rfl u x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184
  let x182 := B fun u => h.t 58 62 rfl x58 h.x120 u
  let x194 := B fun u => h.t 78 58 rfl x78 h.x136 u
  let x204 := B fun u => h.t 78 63 rfl x78 x141 u
  let x214 := B fun u => h.t 58 78 rfl x58 h.x136 u
  let x84 := R fun u => h.l 74 10 rfl h.x74 u x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 x184 x194 x204 x214
  let x188 := B fun u => h.t 84 52 rfl x84 h.x136 u
  let x68 := B fun u => h.t 58 10 rfl x58 u x78
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x86 := R fun u => h.l 68 6 rfl x68 h.x74 x80 u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152
  let x190 := B fun u => h.t 86 52 rfl x86 h.x138 u
  let x192 := B fun u => h.t 84 54 rfl x84 h.x138 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x200 := B fun u => h.t 84 58 rfl x84 h.x142 u
  h.l 172 2 rfl x172 x174 x176 h.x178 x180 x182 x184 h.x186 x188 x190 x192 x194 x196 h.x198 x200

theorem s105 (h : Fixed r) : r 81=false → r 133=false → r 135=false → r 147=false → r 123=false → r 145=false → r 149=false → r 144=false → r 177=false → r 159=false → r 99=false → r 162=false → r 180=false → r 189=false → r 141=false → False :=
  fun x81 x133 x135 x147 x123 x145 x149 x144 x177 x159 x99 x162 x180 x189 x141 =>
  let x105 := B fun u => s103 h u x144 x99 x162 x180 x189 x81
  s92 h x105 x145 x133 x149 x99 x81 x123 x135 x147 x159 x177 x141

theorem s106 (h : Fixed r) : r 184=false → r 85=false → r 67=false → r 94=false → r 214=true → False :=
  fun x184 x85 x67 x94 x214 =>
  let x58 := B fun u => h.t 58 78 rfl u h.x136 x214
  let x175 := B fun u => h.t 136 39 rfl h.x136 u x214
  h.l 58 9 rfl x58 x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184

set_option maxHeartbeats 800000 in
theorem s107 (h : Fixed r) : r 133=false → r 144=false → r 94=false → r 67=false → r 135=false → r 147=false → r 177=false → r 155=false → r 159=false → False :=
  fun x133 x144 x94 x67 x135 x147 x177 x155 x159 =>
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x85 := B fun u => h.t 85 21 rfl u h.x106 x127
  let x78 := R fun u => s101 h x67 x177 x144 x133 x155 x159 x147 x135 x94 u
  let x99 := B fun u => h.t 78 21 rfl x78 u h.x120
  let x175 := B fun u => s86 h x99 x135 x147 x159 x94 x177 x133 x155 u
  let x184 := B fun u => s102 h x135 x144 x94 x177 x147 x133 x155 x159 x67 u
  let x58 := R fun u => h.l 58 9 rfl u x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184
  let x68 := B fun u => h.t 58 10 rfl x58 u x78
  let x176 := B fun u => h.t 78 49 rfl x78 x127 u
  let x158 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x86 := R fun u => h.l 68 6 rfl x68 h.x74 x80 u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152
  let x53 := B fun u => h.t 53 33 rfl u x86 h.x119
  let x193 := R fun u => h.l 67 9 rfl x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184 u
  let x61 := B fun u => h.t 61 66 rfl u x127 x193
  let x123 := B fun u => h.t 119 4 rfl h.x119 u x127
  let x145 := B fun u => h.t 127 9 rfl x127 h.x136 u
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x162 := B fun u => h.t 78 42 rfl x78 h.x120 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x189 := B fun u => h.t 127 31 rfl x127 x158 u
  let x141 := B fun u => s104 h u x155 x94 x145 x149 x85 x67 x78 x184
  let x81 := R fun u => s105 h u x133 x135 x147 x123 x145 x149 x144 x177 x159 x99 x162 x180 x189 x141
  let x84 := B fun u => h.t 78 3 rfl x78 x81 u
  let x60 := R fun u => h.l 52 8 rfl h.x52 u x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x69 := B fun u => h.t 60 9 rfl x60 u x78
  let x101 := B fun u => h.t 60 41 rfl x60 u h.x142
  let x172 := R fun u => h.l 68 8 rfl x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 u x180
  let x125 := B fun u => h.t 78 47 rfl x78 u x172
  let x77 := R fun u => h.l 53 8 rfl x53 x61 x69 u x85 h.x93 x101 h.x109 h.x117 x125 x133 x141 x149 h.x157 h.x165
  let x91 := B fun u => h.t 91 51 rfl u h.x142 x193
  let x97 := B fun u => h.t 58 39 rfl x58 u h.x136
  let x105 := R fun u => s87 h x141 x135 x133 x147 x155 x91 x99 x97 x94 x177 x159 u
  let x83 := B fun u => h.t 83 55 rfl u h.x138 x193
  let x75 := B fun u => h.t 75 3 rfl u x78 x81
  let x163 := R fun u => s88 h x105 x155 x147 x123 x67 x99 x83 x75 u
  h.t 77 43 rfl x77 h.x120 x163

set_option maxHeartbeats 800000 in
theorem s108 (h : Fixed r) : r 81=false → r 89=false → r 199=false → r 67=false → r 177=false → r 144=false → r 133=false → r 155=false → r 54=false → r 94=false → r 127=true → r 125=false → r 158=true → r 167=false → r 160=false → r 175=false → r 184=false → False :=
  fun x81 x89 x199 x67 x177 x144 x133 x155 x54 x94 x127 x125 x158 x167 x160 x175 x184 =>
  let x85 := B fun u => h.t 85 21 rfl u h.x106 x127
  let x58 := R fun u => h.l 58 9 rfl u x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184
  let x97 := B fun u => h.t 58 39 rfl x58 u h.x136
  let x193 := R fun u => h.l 67 9 rfl x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184 u
  let x83 := B fun u => h.t 83 55 rfl u h.x138 x193
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x90 := R fun u => h.l 76 7 rfl h.x76 x83 u x97 h.x104 h.x111 h.x118 x125 h.x132 h.x139 h.x146 h.x153 x160 x167 x174
  let x105 := B fun u => h.t 90 15 rfl x90 u h.x120
  let x101 := R fun u => h.l 81 4 rfl x81 x85 x89 h.x93 x97 u x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137
  let x64 := B fun u => h.t 64 37 rfl u x101 h.x138
  let x84 := R fun u => s51 h x64 x184 x174 x54 u x144 x94
  let x78 := B fun u => h.t 78 6 rfl u x84 x90
  let x188 := B fun u => h.t 84 52 rfl x84 h.x136 u
  let x56 := R fun u => h.l 56 11 rfl u x67 x78 x89 h.x100 h.x111 h.x122 x133 x144 x155 h.x166 x177 x188 x199 h.x210
  let x6 := B fun u => h.t 6 50 rfl u x56 h.x106
  let x135 := B fun u => h.t 119 8 rfl h.x119 x127 u
  let x147 := B fun u => h.t 136 11 rfl h.x136 u x158
  let x159 := R fun u => s107 h x133 x144 x94 x67 x135 x147 x177 x155 u
  let x21 := B fun u => h.t 21 69 rfl u x90 x159
  let x143 := B fun u => h.t 127 16 rfl x127 u x159
  let x145 := B fun u => h.t 127 9 rfl x127 h.x136 u
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x151 := R fun u => h.l 143 1 rfl x143 x144 x145 h.x146 x147 h.x148 x149 x150 u h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x51 := B fun u => h.t 51 50 rfl u x101 x151
  let x66 := B fun u => h.t 66 35 rfl u x101 h.x136
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x141 := B fun u => s91 h x85 x67 x82 x94 x56 x174 x105 x89 x133 x184 x150 x145 x149 x144 x147 x155 u
  let x171 := B fun u => h.t 101 35 rfl x101 h.x136 u
  let x201 := B fun u => h.t 101 50 rfl x101 x151 u
  let x172 := B fun u => h.t 151 21 rfl x151 u x193
  let x176 := B fun u => h.t 159 17 rfl x159 u x193
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x192 := B fun u => h.t 84 54 rfl x84 h.x138 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x200 := B fun u => h.t 84 58 rfl x84 h.x142 u
  let x168 := R fun u => h.l 144 4 rfl x144 h.x148 h.x152 h.x156 x160 h.x164 u x172 x176 x180 x184 x188 x192 x196 x200
  let x216 := B fun u => h.t 120 48 rfl h.x120 x168 u
  h.l 6 15 rfl x6 x21 h.x36 x51 x66 x81 h.x96 h.x111 h.x126 x141 h.x156 x171 h.x186 x201 x216

set_option maxHeartbeats 800000 in
theorem s109 (h : Fixed r) : r 67=false → r 133=false → r 144=false → r 155=false → r 94=false → r 147=false → r 135=false → r 177=false → False :=
  fun x67 x133 x144 x155 x94 x147 x135 x177 =>
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x159 := R fun u => s107 h x133 x144 x94 x67 x135 x147 x177 x155 u
  let x143 := B fun u => h.t 127 16 rfl x127 u x159
  let x145 := B fun u => h.t 127 9 rfl x127 h.x136 u
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x176 := B fun u => h.t 142 17 rfl h.x142 x159 u
  let x182 := B fun u => h.t 136 23 rfl h.x136 x159 u
  let x158 := R fun u => h.l 98 6 rfl h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176 x182
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x151 := R fun u => h.l 143 1 rfl x143 x144 x145 h.x146 x147 h.x148 x149 x150 u h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x61 := B fun u => h.t 61 45 rfl u h.x106 x151
  let x81 := B fun u => h.t 81 39 rfl u h.x120 x159
  let x85 := B fun u => h.t 85 21 rfl u h.x106 x127
  let x89 := B fun u => h.t 89 31 rfl u h.x120 x151
  let x125 := B fun u => h.t 125 17 rfl u h.x142 x159
  let x199 := B fun u => h.t 119 40 rfl h.x119 x159 u
  let x54 := B fun u => s81 h x67 x133 x144 x155 x135 x147 x94 u
  let x167 := B fun u => h.t 151 8 rfl x151 x159 u
  let x160 := B fun u => h.t 158 1 rfl x158 x159 u
  let x175 := B fun u => h.t 127 24 rfl x127 x151 u
  let x184 := R fun u => s108 h x81 x89 x199 x67 x177 x144 x133 x155 x54 x94 x127 x125 x158 x167 x160 x175 u
  let x161 := B fun u => h.t 138 23 rfl h.x138 u x184
  let x141 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 u x145 x149 h.x153 h.x157 x161 h.x165
  let x97 := B fun u => h.t 97 22 rfl u h.x119 x141
  let x105 := B fun u => s94 h x141 x127 x81 u
  let x101 := R fun u => h.l 81 4 rfl x81 x85 x89 h.x93 x97 u x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137
  let x64 := B fun u => h.t 64 37 rfl u x101 h.x138
  let x79 := B fun u => h.t 79 40 rfl u h.x119 x159
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x88 := B fun u => h.t 88 48 rfl u h.x136 x184
  let x53 := B fun u => h.t 53 53 rfl u h.x106 x159
  let x60 := B fun u => h.t 60 41 rfl u x101 h.x142
  let x95 := B fun u => h.t 95 32 rfl u x127 x159
  let x123 := B fun u => h.t 119 4 rfl h.x119 u x127
  let x46 := R fun u => h.l 46 7 rfl u x53 x60 x67 h.x74 x81 x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144
  let x91 := B fun u => h.t 46 45 rfl x46 u h.x136
  let x73 := R fun u => h.l 61 3 rfl x61 x64 x67 h.x70 u h.x76 x79 x82 x85 x88 x91 x94 x97 h.x100 h.x103
  let x27 := B fun u => h.t 27 46 rfl u x73 h.x119
  let x40 := B fun u => h.t 40 33 rfl u x73 h.x106
  let x66 := B fun u => h.t 66 35 rfl u x101 h.x136
  let x183 := B fun u => h.t 119 32 rfl h.x119 x151 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x209 := B fun u => h.t 159 25 rfl x159 x184 u
  h.l 27 13 rfl x27 x40 x53 x66 x79 h.x92 x105 h.x118 h.x131 x144 h.x157 h.x170 x183 x196 x209

theorem s110 (h : Fixed r) : r 94=false → r 147=false → r 81=false → r 105=false → r 85=false → r 133=false → r 177=true → r 145=false → r 149=false → r 144=false → r 155=false → r 141=true → False :=
  fun x94 x147 x81 x105 x85 x133 x177 x145 x149 x144 x155 x141 =>
  let x159 := B fun u => h.t 141 18 rfl x141 u x177
  let x143 := B fun u => h.t 141 1 rfl x141 h.x142 u
  let x176 := B fun u => h.t 106 35 rfl h.x106 x141 u
  let x158 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x151 := R fun u => h.l 143 1 rfl x143 x144 x145 h.x146 x147 h.x148 x149 x150 u h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x89 := B fun u => h.t 89 31 rfl u h.x120 x151
  let x97 := B fun u => h.t 97 22 rfl u h.x119 x141
  let x125 := B fun u => h.t 125 26 rfl u x151 x177
  let x101 := R fun u => h.l 81 4 rfl x81 x85 x89 h.x93 x97 u x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137
  let x44 := B fun u => h.t 44 57 rfl u x101 x158
  let x84 := R fun u => s7 h u x94 x147 x141 x159 x101 x44 x151
  let x49 := B fun u => h.t 49 35 rfl u x84 h.x119
  let x60 := B fun u => h.t 60 41 rfl u x101 h.x142
  let x71 := B fun u => h.t 71 35 rfl u h.x106 x141
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x181 := B fun u => h.t 101 40 rfl x101 x141 u
  let x192 := B fun u => h.t 84 54 rfl x84 h.x138 u
  let x203 := B fun u => h.t 151 26 rfl x151 x177 u
  h.l 49 11 rfl x49 x60 x71 x82 h.x93 h.x104 h.x115 h.x126 h.x137 h.x148 x159 h.x170 x181 x192 x203

theorem s111 (h : Fixed r) : r 135=false → r 147=false → r 133=false → r 94=false → r 144=false → r 155=false → r 184=true → r 67=false → r 81=false → False :=
  fun x135 x147 x133 x94 x144 x155 x184 x67 x81 =>
  let x177 := R fun u => s109 h x67 x133 x144 x155 x94 x147 x135 u
  let x99 := B fun u => h.t 99 39 rfl u h.x138 x177
  let x161 := B fun u => h.t 138 23 rfl h.x138 u x184
  let x163 := B fun u => h.t 142 21 rfl h.x142 u x184
  let x105 := B fun u => s97 h x135 x133 x147 x155 x99 x94 x161 x163 x67 x81 u
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x85 := B fun u => h.t 85 21 rfl u h.x106 x127
  let x145 := B fun u => h.t 106 39 rfl h.x106 u x184
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x141 := B fun u => s110 h x94 x147 x81 x105 x85 x133 x177 x145 x149 x144 x155 u
  let x125 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 u h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157 x161 h.x165
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x123 := B fun u => h.t 119 4 rfl h.x119 u x127
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  h.l 81 6 rfl x81 x87 h.x93 x99 x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165

theorem s112 (h : Fixed r) : r 141=false → r 133=false → r 155=false → r 135=false → r 147=false → r 145=false → r 149=false → r 184=true → r 81=true → r 173=false → False :=
  fun x141 x133 x155 x135 x147 x145 x149 x184 x81 x173 =>
  let x161 := B fun u => h.t 138 23 rfl h.x138 u x184
  let x125 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 u h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157 x161 h.x165
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x159 := B fun u => h.t 81 39 rfl x81 h.x120 u
  let x163 := B fun u => h.t 142 21 rfl h.x142 u x184
  let x143 := R fun u => h.l 137 2 rfl h.x137 h.x139 x141 u x145 x147 x149 x151 h.x153 x155 h.x157 x159 x161 x163 h.x165
  let x167 := B fun u => h.t 119 24 rfl h.x119 x143 u
  let x169 := B fun u => h.t 81 44 rfl x81 x125 u
  let x158 := R fun u => s42 h x149 x133 x155 x135 x147 x151 x159 x145 u
  let x171 := B fun u => h.t 158 13 rfl x158 u x184
  h.l 145 2 rfl x145 x147 x149 x151 h.x153 x155 h.x157 x159 x161 x163 h.x165 x167 x169 x171 x173

theorem s113 (h : Fixed r) : r 84=true → r 147=false → r 67=false → r 107=false → r 77=false → r 61=false → r 35=false → r 191=false → r 160=false → r 56=false → r 81=true → r 173=false → r 97=false → r 82=false → r 4=false → r 151=true → False :=
  fun x84 x147 x67 x107 x77 x61 x35 x191 x160 x56 x81 x173 x97 x82 x4 x151 =>
  let x17 := B fun u => h.t 17 67 rfl u x84 x151
  let x43 := B fun u => h.t 43 38 rfl u x81 h.x119
  let x95 := B fun u => h.t 84 11 rfl x84 u h.x106
  let x69 := R fun u => h.l 4 13 rfl x4 x17 h.x30 x43 x56 u x82 x95 h.x108 h.x121 h.x134 x147 x160 x173 h.x186
  let x57 := B fun u => h.t 57 12 rfl u x69 x81
  let x62 := B fun u => h.t 62 22 rfl u x84 h.x106
  let x87 := B fun u => h.t 87 32 rfl u h.x119 x151
  let x72 := R fun u => h.l 52 5 rfl h.x52 x57 x62 x67 u x77 x82 x87 h.x92 x97 h.x102 x107 h.x112 h.x117 h.x122
  let x48 := B fun u => h.t 48 36 rfl u x84 h.x120
  let x204 := R fun u => h.e 35 13 rfl x35 x48 x61 h.x74 x87 h.x100 h.x113 h.x126 h.x139 h.x152 h.x165 h.x178 x191 u
  h.t 72 66 rfl x72 h.x138 x204

theorem s114 (h : Fixed r) : r 167=true → r 135=false → r 127=true → r 144=false → r 177=true → r 88=false → r 81=true → r 162=false → r 176=false → r 171=false → r 180=false → r 189=false → r 84=false → False :=
  fun x167 x135 x127 x144 x177 x88 x81 x162 x176 x171 x180 x189 x84 =>
  let x99 := B fun u => h.t 99 39 rfl u h.x138 x177
  let x207 := B fun u => h.t 127 40 rfl x127 x167 u
  let x216 := B fun u => h.t 138 39 rfl h.x138 x177 u
  let x90 := R fun u => h.l 90 9 rfl u x99 h.x108 h.x117 h.x126 x135 x144 h.x153 x162 x171 x180 x189 h.x198 x207 x216
  let x44 := B fun u => h.t 44 46 rfl u x90 h.x136
  let x172 := B fun u => h.t 167 5 rfl x167 u x177
  let x68 := R fun u => h.l 68 8 rfl u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  let x55 := B fun u => h.t 55 13 rfl u x68 x81
  let x196 := B fun u => h.t 138 29 rfl h.x138 x167 u
  let x188 := R fun u => h.l 84 8 rfl x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196
  let x66 := B fun u => h.t 66 61 rfl u x127 x188
  let x77 := B fun u => h.t 77 50 rfl u x127 x177
  let x143 := B fun u => h.t 119 24 rfl h.x119 u x167
  let x187 := B fun u => h.t 167 10 rfl x167 x177 u
  h.l 44 11 rfl x44 x55 x66 x77 x88 x99 h.x110 h.x121 h.x132 x143 h.x154 h.x165 x176 x187 h.x198

set_option maxHeartbeats 800000 in
theorem s115 (h : Fixed r) : r 188=true → r 155=false → r 135=false → r 127=true → r 144=false → r 177=true → r 184=true → r 81=true → r 143=false → r 176=false → r 105=false → r 175=false → False :=
  fun x188 x155 x135 x127 x144 x177 x184 x81 x143 x176 x105 x175 =>
  let x43 := B fun u => h.t 43 38 rfl u x81 h.x119
  let x56 := B fun u => h.t 56 25 rfl u x81 h.x106
  let x158 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x95 := B fun u => h.t 95 41 rfl u h.x136 x177
  let x147 := B fun u => h.t 106 41 rfl h.x106 u x188
  let x160 := B fun u => h.t 136 24 rfl h.x136 u x184
  let x173 := B fun u => h.t 158 15 rfl x158 u x188
  let x199 := B fun u => h.t 177 11 rfl x177 x188 u
  let x212 := B fun u => h.t 142 35 rfl h.x142 x177 u
  let x69 := R fun u => h.l 30 13 rfl h.x30 x43 x56 u x82 x95 h.x108 h.x121 h.x134 x147 x160 x173 h.x186 x199 x212
  let x19 := B fun u => h.t 19 50 rfl u x69 h.x119
  let x75 := B fun u => h.t 69 6 rfl x69 u x81
  let x85 := B fun u => h.t 85 21 rfl u h.x106 x127
  let x145 := B fun u => h.t 106 39 rfl h.x106 u x184
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x151 := R fun u => h.l 143 1 rfl x143 x144 x145 h.x146 x147 h.x148 x149 x150 u h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x125 := B fun u => h.t 125 26 rfl u x151 x177
  let x185 := B fun u => h.t 69 58 rfl x69 x127 u
  let x195 := B fun u => h.t 81 57 rfl x81 h.x138 u
  let x215 := B fun u => h.t 69 73 rfl x69 h.x142 u
  let x205 := R fun u => h.l 75 10 rfl x75 x85 x95 x105 h.x115 x125 x135 x145 x155 h.x165 x175 x185 x195 u x215
  let x33 := B fun u => h.t 33 86 rfl u h.x119 x205
  let x61 := B fun u => h.t 61 58 rfl u h.x119 x177
  let x89 := B fun u => h.t 89 31 rfl u h.x120 x151
  let x159 := B fun u => h.t 81 39 rfl x81 h.x120 u
  let x180 := B fun u => h.t 180 4 rfl u x184 x188
  let x190 := R fun u => h.l 125 5 rfl x125 h.x130 x135 h.x140 x145 x150 x155 x160 h.x165 h.x170 x175 x180 x185 u x195
  let x187 := B fun u => h.t 184 3 rfl x184 u x190
  let x133 := B fun u => h.t 133 9 rfl u h.x142 x151
  let x161 := B fun u => h.t 138 23 rfl h.x138 u x184
  let x169 := B fun u => h.t 69 50 rfl x69 h.x119 u
  let x141 := R fun u => h.l 117 4 rfl h.x117 h.x121 x125 h.x129 x133 h.x137 u x145 x149 h.x153 h.x157 x161 h.x165 x169 x173
  let x201 := B fun u => h.t 81 60 rfl x81 x141 u
  let x47 := R fun u => h.l 19 14 rfl x19 x33 u x61 x75 x89 h.x103 h.x117 h.x131 x145 x159 x173 x187 x201 x215
  let x71 := B fun u => h.t 71 67 rfl u h.x138 x205
  let x77 := B fun u => h.t 77 50 rfl u x127 x177
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x86 := B fun u => h.t 86 52 rfl u h.x138 x190
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x94 := B fun u => h.t 69 25 rfl x69 u h.x119
  let x99 := B fun u => h.t 99 39 rfl u h.x138 x177
  let x162 := B fun u => h.t 136 26 rfl h.x136 u x188
  let x171 := B fun u => h.t 158 13 rfl x158 u x184
  let x189 := B fun u => h.t 127 31 rfl x127 x158 u
  let x207 := B fun u => h.t 69 69 rfl x69 h.x138 u
  let x216 := B fun u => h.t 138 39 rfl h.x138 x177 u
  let x90 := R fun u => h.l 90 9 rfl u x99 h.x108 h.x117 h.x126 x135 x144 h.x153 x162 x171 x180 x189 h.x198 x207 x216
  let x44 := B fun u => h.t 44 46 rfl u x90 h.x136
  let x101 := B fun u => s7 h x84 x94 x147 x141 x159 u x44 x151
  let x107 := B fun u => h.t 107 35 rfl u h.x142 x177
  let x83 := R fun u => h.l 71 3 rfl x71 h.x74 x77 x80 u x86 x89 h.x92 x95 h.x98 x101 h.x104 x107 h.x110 h.x113
  h.t 47 36 rfl x47 x83 h.x119

set_option maxHeartbeats 800000 in
theorem s116 (h : Fixed r) : r 155=false → r 135=false → r 144=false → r 147=false → r 67=false → r 133=false → r 94=false → r 184=true → False :=
  fun x155 x135 x144 x147 x67 x133 x94 x184 =>
  let x177 := R fun u => s109 h x67 x133 x144 x155 x94 x147 x135 u
  let x145 := B fun u => h.t 106 39 rfl h.x106 u x184
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x81 := R fun u => s111 h x135 x147 x133 x94 x144 x155 x184 x67 u
  let x173 := B fun u => h.t 81 46 rfl x81 x127 u
  let x141 := R fun u => s112 h u x133 x155 x135 x147 x145 x149 x184 x81 x173
  let x71 := B fun u => h.t 71 35 rfl u h.x106 x141
  let x176 := B fun u => h.t 106 35 rfl h.x106 x141 u
  let x158 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x143 := B fun u => h.t 141 1 rfl x141 h.x142 u
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x151 := R fun u => h.l 143 1 rfl x143 x144 x145 h.x146 x147 h.x148 x149 x150 u h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x89 := B fun u => h.t 89 31 rfl u h.x120 x151
  let x107 := B fun u => h.t 107 35 rfl u h.x142 x177
  let x125 := B fun u => h.t 125 26 rfl u x151 x177
  let x161 := B fun u => h.t 138 23 rfl h.x138 u x184
  let x105 := B fun u => h.t 105 36 rfl u x141 x177
  let x175 := B fun u => s0 h u x141
  let x188 := B fun u => s115 h u x155 x135 x127 x144 x177 x184 x81 x143 x176 x105 x175
  let x197 := B fun u => h.t 119 39 rfl h.x119 x158 u
  let x179 := R fun u => h.l 71 9 rfl x71 x80 x89 h.x98 x107 h.x116 x125 h.x134 x143 h.x152 x161 h.x170 u x188 x197
  let x97 := B fun u => h.t 97 22 rfl u h.x119 x141
  let x160 := B fun u => h.t 136 24 rfl h.x136 u x184
  let x88 := B fun u => h.t 88 48 rfl u h.x136 x184
  let x162 := B fun u => h.t 120 21 rfl h.x120 x141 u
  let x171 := B fun u => h.t 158 13 rfl x158 u x184
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x189 := B fun u => h.t 127 31 rfl x127 x158 u
  let x77 := B fun u => h.t 77 50 rfl u x127 x177
  let x61 := B fun u => h.t 61 58 rfl u h.x119 x177
  let x35 := B fun u => h.t 35 46 rfl u x81 x127
  let x191 := B fun u => h.t 177 7 rfl x177 x184 u
  let x56 := B fun u => h.t 56 64 rfl u h.x120 x184
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x4 := B fun u => h.t 4 77 rfl u x81 x158
  let x84 := B fun u => s113 h u x147 x67 x107 x77 x61 x35 x191 x160 x56 x81 x173 x97 x82 x4 x151
  let x167 := B fun u => s114 h u x135 x127 x144 x177 x88 x81 x162 x176 x171 x180 x189 x84
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x195 := B fun u => h.t 81 57 rfl x81 h.x138 u
  let x181 := R fun u => h.l 97 7 rfl x97 h.x104 h.x111 h.x118 x125 h.x132 h.x139 h.x146 h.x153 x160 x167 x174 u x188 x195
  h.t 177 2 rfl x177 x179 x181

theorem s117 (h : Fixed r) : r 84=false → r 159=false → r 94=false → r 147=false → r 125=false → r 143=false → r 155=false → r 133=false → r 177=true → r 184=false → r 67=false → r 127=true → r 151=true → False :=
  fun x84 x159 x94 x147 x125 x143 x155 x133 x177 x184 x67 x127 x151 =>
  let x145 := B fun u => h.t 127 9 rfl x127 h.x136 u
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x85 := B fun u => h.t 85 21 rfl u h.x106 x127
  let x175 := B fun u => h.t 127 24 rfl x127 x151 u
  let x193 := R fun u => h.l 67 9 rfl x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184 u
  let x161 := B fun u => h.t 161 16 rfl u x177 x193
  let x141 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 u x145 x149 h.x153 h.x157 x161 h.x165
  let x91 := B fun u => h.t 91 51 rfl u h.x142 x193
  let x95 := B fun u => h.t 95 41 rfl u h.x136 x177
  let x58 := R fun u => h.l 58 9 rfl u x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184
  let x97 := B fun u => h.t 58 39 rfl x58 u h.x136
  let x99 := B fun u => h.t 99 39 rfl u h.x138 x177
  let x101 := R fun u => s1 h x91 x95 x94 x97 x99 u
  let x44 := R fun u => s7 h x84 x94 x147 x141 x159 x101 u x151
  let x158 := R fun u => h.l 122 3 rfl h.x122 x125 h.x128 h.x131 h.x134 h.x137 h.x140 x143 h.x146 x149 h.x152 x155 u x161 h.x164
  h.t 44 57 rfl x44 x101 x158

theorem s118 (h : Fixed r) : r 143=false → r 145=false → r 149=false → r 144=false → r 147=false → r 155=false → r 159=false → r 133=false → r 135=false → r 151=false → False :=
  fun x143 x145 x149 x144 x147 x155 x159 x133 x135 x151 =>
  let x150 := R fun u => h.l 143 1 rfl x143 x144 x145 h.x146 x147 h.x148 x149 u x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x158 := R fun u => s42 h x149 x133 x155 x135 x147 x151 x159 x145 u
  h.t 142 8 rfl h.x142 x150 x158

theorem s119 (h : Fixed r) : r 81=true → r 147=false → r 67=false → r 155=false → r 94=false → r 133=false → r 144=false → r 135=false → r 143=false → False :=
  fun x81 x147 x67 x155 x94 x133 x144 x135 x143 =>
  let x159 := B fun u => h.t 81 39 rfl x81 h.x120 u
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x145 := B fun u => h.t 127 9 rfl x127 h.x136 u
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x151 := R fun u => s118 h x143 x145 x149 x144 x147 x155 x159 x133 x135 u
  let x177 := R fun u => s109 h x67 x133 x144 x155 x94 x147 x135 u
  let x125 := B fun u => h.t 125 26 rfl u x151 x177
  let x184 := B fun u => s116 h x155 x135 x144 x147 x67 x133 x94 u
  let x84 := R fun u => s117 h u x159 x94 x147 x125 x143 x155 x133 x177 x184 x67 x127 x151
  let x107 := B fun u => h.t 107 35 rfl u h.x142 x177
  let x77 := B fun u => h.t 77 50 rfl u x127 x177
  let x61 := B fun u => h.t 61 58 rfl u h.x119 x177
  let x35 := B fun u => h.t 35 71 rfl u h.x106 x177
  let x191 := B fun u => h.t 81 55 rfl x81 h.x136 u
  let x160 := B fun u => h.t 142 9 rfl h.x142 x151 u
  let x56 := B fun u => h.t 56 25 rfl u x81 h.x106
  let x173 := B fun u => h.t 81 46 rfl x81 x127 u
  let x85 := B fun u => h.t 85 21 rfl u h.x106 x127
  let x175 := B fun u => h.t 127 24 rfl x127 x151 u
  let x58 := R fun u => h.l 58 9 rfl u x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184
  let x97 := B fun u => h.t 58 39 rfl x58 u h.x136
  let x82 := B fun u => h.t 58 24 rfl x58 u h.x106
  let x4 := R fun u => s113 h x84 x147 x67 x107 x77 x61 x35 x191 x160 x56 x81 x173 x97 x82 u x151
  let x193 := R fun u => h.l 67 9 rfl x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184 u
  let x161 := B fun u => h.t 161 16 rfl u x177 x193
  let x158 := R fun u => h.l 122 3 rfl h.x122 x125 h.x128 h.x131 h.x134 h.x137 h.x140 x143 h.x146 x149 h.x152 x155 u x161 h.x164
  h.t 4 77 rfl x4 x81 x158

theorem s120 (h : Fixed r) : r 151=true → r 94=false → r 127=true → r 67=false → r 177=true → r 184=false → r 141=false → False :=
  fun x151 x94 x127 x67 x177 x184 x141 =>
  let x125 := B fun u => h.t 125 13 rfl u h.x138 x151
  let x133 := B fun u => h.t 133 9 rfl u h.x142 x151
  let x145 := B fun u => h.t 127 9 rfl x127 h.x136 u
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x161 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157 u h.x165
  let x85 := B fun u => h.t 85 21 rfl u h.x106 x127
  let x175 := B fun u => h.t 127 24 rfl x127 x151 u
  let x193 := R fun u => h.l 67 9 rfl x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184 u
  h.t 161 16 rfl x161 x177 x193

set_option maxHeartbeats 800000 in
theorem s121 (h : Fixed r) : r 135=false → r 147=false → r 133=false → r 155=false → r 94=false → r 67=false → r 144=false → r 81=true → False :=
  fun x135 x147 x133 x155 x94 x67 x144 x81 =>
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x35 := B fun u => h.t 35 46 rfl u x81 x127
  let x143 := R fun u => s119 h x81 x147 x67 x155 x94 x133 x144 x135 u
  let x43 := B fun u => h.t 43 38 rfl u x81 h.x119
  let x56 := B fun u => h.t 56 25 rfl u x81 h.x106
  let x69 := B fun u => h.t 69 37 rfl u h.x106 x143
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x150 := B fun u => h.t 136 7 rfl h.x136 x143 u
  let x177 := R fun u => s109 h x67 x133 x144 x155 x94 x147 x135 u
  let x184 := B fun u => s116 h x155 x135 x144 x147 x67 x133 x94 u
  let x141 := B fun u => h.t 141 1 rfl u h.x142 x143
  let x151 := B fun u => s120 h u x94 x127 x67 x177 x184 x141
  let x159 := B fun u => h.t 81 39 rfl x81 h.x120 u
  let x160 := B fun u => h.t 143 17 rfl x143 u x177
  let x158 := R fun u => h.l 146 1 rfl h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 u x159 x160
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x95 := B fun u => h.t 95 24 rfl u h.x119 x143
  let x173 := B fun u => h.t 81 46 rfl x81 x127 u
  let x212 := B fun u => h.t 142 35 rfl h.x142 x177 u
  let x199 := R fun u => h.l 30 13 rfl h.x30 x43 x56 x69 x82 x95 h.x108 h.x121 h.x134 x147 x160 x173 h.x186 u x212
  let x87 := B fun u => h.t 87 56 rfl u x143 x199
  let x99 := B fun u => h.t 99 39 rfl u h.x138 x177
  let x123 := B fun u => h.t 119 4 rfl h.x119 u x127
  let x171 := B fun u => h.t 143 28 rfl x143 u x199
  let x105 := R fun u => h.l 87 6 rfl x87 h.x93 x99 u h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 x171
  let x41 := B fun u => h.t 41 79 rfl u h.x120 x199
  let x63 := B fun u => h.t 63 57 rfl u h.x120 x177
  let x85 := B fun u => h.t 85 21 rfl u h.x106 x127
  let x107 := B fun u => h.t 107 35 rfl u h.x142 x177
  let x195 := B fun u => h.t 81 57 rfl x81 h.x138 u
  let x162 := R fun u => h.l 41 11 rfl x41 h.x52 x63 h.x74 x85 h.x96 x107 h.x118 h.x129 h.x140 x151 u x173 x184 x195
  let x48 := B fun u => h.t 48 57 rfl u x105 x162
  let x61 := B fun u => h.t 61 58 rfl u h.x119 x177
  let x191 := B fun u => h.t 81 55 rfl x81 h.x136 u
  let x204 := B fun u => h.t 120 42 rfl h.x120 x162 u
  h.e 35 13 rfl x35 x48 x61 h.x74 x87 h.x100 h.x113 h.x126 h.x139 h.x152 h.x165 h.x178 x191 x204

theorem s122 (h : Fixed r) : r 125=false → r 133=false → r 184=false → r 67=false → r 94=false → r 177=true → r 151=false → r 147=false → r 155=false → r 127=true → r 143=true → False :=
  fun x125 x133 x184 x67 x94 x177 x151 x147 x155 x127 x143 =>
  let x61 := B fun u => h.t 61 58 rfl u h.x119 x177
  let x69 := B fun u => h.t 69 37 rfl u h.x106 x143
  let x77 := B fun u => h.t 77 50 rfl u x127 x177
  let x85 := B fun u => h.t 85 21 rfl u h.x106 x127
  let x141 := B fun u => h.t 141 1 rfl u h.x142 x143
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x144 := B fun u => h.t 142 1 rfl h.x142 x143 u
  let x145 := B fun u => h.t 127 9 rfl x127 h.x136 u
  let x150 := B fun u => h.t 136 7 rfl h.x136 x143 u
  let x158 := R fun u => h.l 144 1 rfl x144 x145 h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 u
  let x173 := B fun u => h.t 143 15 rfl x143 x158 u
  let x101 := R fun u => h.l 61 8 rfl x61 x69 x77 x85 h.x93 u h.x109 h.x117 x125 x133 x141 x149 h.x157 h.x165 x173
  let x161 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157 u h.x165
  let x193 := B fun u => h.t 161 16 rfl x161 x177 u
  let x175 := R fun u => h.l 67 9 rfl x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 u x184 x193
  h.t 101 37 rfl x101 h.x138 x175

theorem s123 (h : Fixed r) : r 143=false → r 151=false → r 149=false → r 145=false → r 147=false → r 155=false → r 144=false → r 133=false → r 135=false → False :=
  fun x143 x151 x149 x145 x147 x155 x144 x133 x135 =>
  let x141 := R fun u => h.l 129 2 rfl h.x129 h.x131 x133 x135 h.x137 h.x139 u x143 x145 x147 x149 x151 h.x153 x155 h.x157
  let x150 := R fun u => h.l 143 1 rfl x143 x144 x145 h.x146 x147 h.x148 x149 u x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x159 := R fun u => s118 h x143 x145 x149 x144 x147 x155 u x133 x135 x151
  h.t 141 9 rfl x141 x150 x159

theorem s124 (h : Fixed r) : r 133=false → r 144=false → r 135=false → r 147=false → r 155=false → r 67=false → r 94=false → r 151=false → False :=
  fun x133 x144 x135 x147 x155 x67 x94 x151 =>
  let x81 := B fun u => s121 h x135 x147 x133 x155 x94 x67 x144 u
  let x184 := B fun u => s116 h x155 x135 x144 x147 x67 x133 x94 u
  let x177 := R fun u => s109 h x67 x133 x144 x155 x94 x147 x135 u
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x145 := B fun u => h.t 127 9 rfl x127 h.x136 u
  let x143 := R fun u => s123 h u x151 x149 x145 x147 x155 x144 x133 x135
  let x125 := R fun u => s122 h u x133 x184 x67 x94 x177 x151 x147 x155 x127 x143
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x99 := B fun u => h.t 99 39 rfl u h.x138 x177
  let x123 := B fun u => h.t 119 4 rfl h.x119 u x127
  let x141 := B fun u => h.t 141 1 rfl u h.x142 x143
  let x159 := B fun u => h.t 127 16 rfl x127 x143 u
  let x105 := R fun u => h.l 81 6 rfl x81 x87 h.x93 x99 u h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165
  let x180 := B fun u => h.t 106 37 rfl h.x106 x143 u
  let x150 := B fun u => h.t 136 7 rfl h.x136 x143 u
  let x160 := B fun u => h.t 143 17 rfl x143 u x177
  let x161 := B fun u => h.t 125 18 rfl x125 x143 u
  let x158 := R fun u => h.l 147 1 rfl x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 u x159 x160 x161
  let x189 := B fun u => h.t 127 31 rfl x127 x158 u
  let x162 := R fun u => s103 h x105 x144 x99 u x180 x189 x81
  let x35 := B fun u => h.t 35 71 rfl u h.x106 x177
  let x48 := B fun u => h.t 48 57 rfl u x105 x162
  let x61 := B fun u => h.t 61 58 rfl u h.x119 x177
  let x191 := B fun u => h.t 125 33 rfl x125 x158 u
  let x204 := R fun u => h.e 35 13 rfl x35 x48 x61 h.x74 x87 h.x100 h.x113 h.x126 h.x139 h.x152 h.x165 h.x178 x191 u
  h.t 120 42 rfl h.x120 x162 x204

theorem s125 (h : Fixed r) : r 67=false → r 133=false → r 155=false → r 135=false → r 94=false → r 147=false → r 144=false → False :=
  fun x67 x133 x155 x135 x94 x147 x144 =>
  let x81 := B fun u => s121 h x135 x147 x133 x155 x94 x67 x144 u
  let x151 := R fun u => s124 h x133 x144 x135 x147 x155 x67 x94 u
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x177 := R fun u => s109 h x67 x133 x144 x155 x94 x147 x135 u
  let x184 := B fun u => s116 h x155 x135 x144 x147 x67 x133 x94 u
  let x141 := R fun u => s120 h x151 x94 x127 x67 x177 x184 u
  let x105 := B fun u => s94 h x141 x127 x81 u
  let x85 := B fun u => h.t 85 21 rfl u h.x106 x127
  let x145 := B fun u => h.t 127 9 rfl x127 h.x136 u
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  s110 h x94 x147 x81 x105 x85 x133 x177 x145 x149 x144 x155 x141

theorem s126 (h : Fixed r) : r 101=true → r 94=false → r 144=false → r 67=true → r 184=false → r 174=false → r 54=false → False :=
  fun x101 x94 x144 x67 x184 x174 x54 =>
  let x64 := B fun u => h.t 64 37 rfl u x101 h.x138
  let x84 := B fun u => h.t 67 17 rfl x67 u x101
  s51 h x64 x184 x174 x54 x84 x144 x94

theorem s127 (h : Fixed r) : r 143=false → r 67=true → r 97=false → r 94=false → r 85=false → r 133=false → r 144=false → r 184=false → r 149=false → r 155=false → r 177=true → r 151=true → r 141=true → False :=
  fun x143 x67 x97 x94 x85 x133 x144 x184 x149 x155 x177 x151 x141 =>
  let x95 := B fun u => h.t 95 41 rfl u h.x136 x177
  let x99 := B fun u => h.t 99 21 rfl u h.x120 x141
  let x176 := B fun u => h.t 106 35 rfl h.x106 x141 u
  let x182 := B fun u => h.t 120 31 rfl h.x120 x151 u
  let x158 := R fun u => h.l 98 6 rfl h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176 x182
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x101 := B fun u => s126 h u x94 x144 x67 x184 x174 x54
  let x91 := R fun u => s1 h u x95 x94 x97 x99 x101
  let x44 := B fun u => h.t 44 47 rfl u x91 h.x138
  let x147 := B fun u => h.t 136 11 rfl h.x136 u x158
  let x105 := B fun u => h.t 105 36 rfl u x141 x177
  let x145 := B fun u => h.t 67 39 rfl x67 h.x106 u
  let x81 := R fun u => s110 h x94 x147 u x105 x85 x133 x177 x145 x149 x144 x155 x141
  let x53 := B fun u => h.t 53 14 rfl u x67 x81
  let x62 := B fun u => h.t 62 29 rfl u x91 h.x120
  let x71 := B fun u => h.t 71 35 rfl u h.x106 x141
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x89 := B fun u => h.t 89 31 rfl u h.x120 x151
  let x107 := B fun u => h.t 107 35 rfl u h.x142 x177
  let x125 := B fun u => h.t 125 13 rfl u h.x138 x151
  let x161 := B fun u => h.t 141 10 rfl x141 x151 u
  h.l 44 9 rfl x44 x53 x62 x71 x80 x89 h.x98 x107 h.x116 x125 h.x134 x143 h.x152 x161 h.x170

theorem s128 (h : Fixed r) : r 175=false → r 184=false → r 85=false → r 94=false → r 177=true → r 161=true → False :=
  fun x175 x184 x85 x94 x177 x161 =>
  let x202 := B fun u => h.t 120 41 rfl h.x120 x161 u
  let x193 := R fun u => h.l 76 9 rfl h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184 u x202
  h.t 161 16 rfl x161 x177 x193

theorem s129 (h : Fixed r) : r 141=true → r 177=true → r 94=false → r 85=false → r 133=false → r 144=false → r 67=true → r 149=false → r 155=false → r 97=false → r 151=true → r 184=false → False :=
  fun x141 x177 x94 x85 x133 x144 x67 x149 x155 x97 x151 x184 =>
  let x143 := B fun u => h.t 141 1 rfl x141 h.x142 u
  s127 h x143 x67 x97 x94 x85 x133 x144 x184 x149 x155 x177 x151 x141

theorem s130 (h : Fixed r) : r 160=false → r 150=false → r 175=false → r 145=false → r 155=false → r 180=false → r 176=false → r 183=false → r 184=false → r 177=false → r 174=false → r 182=false → r 187=false → r 162=false → r 189=false → r 147=false → r 101=false → r 99=false → r 97=false → r 94=false → r 67=true → r 81=true → False :=
  fun x160 x150 x175 x145 x155 x180 x176 x183 x184 x177 x174 x182 x187 x162 x189 x147 x101 x99 x97 x94 x67 x81 =>
  let x159 := B fun u => h.t 81 39 rfl x81 h.x120 u
  let x171 := B fun u => h.t 67 52 rfl x67 h.x119 u
  let x168 := R fun u => h.l 147 3 rfl x147 x150 h.x153 h.x156 x159 x162 h.x165 u x171 x174 x177 x180 x183 h.x186 x189
  let x173 := B fun u => h.t 67 53 rfl x67 h.x120 u
  let x95 := B fun u => h.t 67 14 rfl x67 x81 u
  let x91 := R fun u => s1 h u x95 x94 x97 x99 x101
  let x181 := B fun u => h.t 91 45 rfl x91 h.x136 u
  let x185 := B fun u => h.t 91 47 rfl x91 h.x138 u
  let x179 := R fun u => h.l 173 1 rfl x173 x174 x175 x176 x177 h.x178 u x180 x181 x182 x183 x184 x185 h.x186 x187
  let x195 := B fun u => h.t 81 57 rfl x81 h.x138 u
  let x200 := B fun u => h.t 136 32 rfl h.x136 x168 u
  let x205 := B fun u => h.t 67 69 rfl x67 h.x136 u
  let x190 := R fun u => h.l 140 5 rfl h.x140 x145 x150 x155 x160 h.x165 h.x170 x175 x180 x185 u x195 x200 x205 h.x210
  h.t 168 11 rfl x168 x179 x190

theorem s131 (h : Fixed r) : r 144=false → r 133=false → r 155=false → r 184=false → r 147=false → r 94=false → r 67=true → r 127=true → r 151=true → r 141=true → False :=
  fun x144 x133 x155 x184 x147 x94 x67 x127 x151 x141 =>
  let x160 := B fun u => h.t 142 9 rfl h.x142 x151 u
  let x176 := B fun u => h.t 106 35 rfl h.x106 x141 u
  let x182 := B fun u => h.t 120 31 rfl h.x120 x151 u
  let x158 := R fun u => h.l 98 6 rfl h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176 x182
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x175 := B fun u => h.t 127 24 rfl x127 x151 u
  let x145 := B fun u => h.t 67 39 rfl x67 h.x106 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x183 := B fun u => h.t 119 32 rfl h.x119 x151 u
  let x85 := B fun u => h.t 85 21 rfl u h.x106 x127
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x97 := B fun u => h.t 97 22 rfl u h.x119 x141
  let x177 := B fun u => s129 h x141 u x94 x85 x133 x144 x67 x149 x155 x97 x151 x184
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x187 := B fun u => h.t 67 60 rfl x67 x127 u
  let x162 := B fun u => h.t 120 21 rfl h.x120 x141 u
  let x189 := B fun u => h.t 127 31 rfl x127 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x101 := B fun u => s126 h u x94 x144 x67 x184 x174 x54
  let x99 := B fun u => h.t 99 21 rfl u h.x120 x141
  let x81 := B fun u => s130 h x160 x150 x175 x145 x155 x180 x176 x183 x184 x177 x174 x182 x187 x162 x189 x147 x101 x99 x97 x94 x67 u
  let x89 := B fun u => h.t 89 31 rfl u h.x120 x151
  let x105 := B fun u => s103 h u x144 x99 x162 x180 x189 x81
  let x125 := B fun u => h.t 125 13 rfl u h.x138 x151
  h.l 81 4 rfl x81 x85 x89 h.x93 x97 x101 x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137

theorem s132 (h : Fixed r) : r 105=true → r 67=true → r 97=false → r 160=false → r 125=false → r 83=false → False :=
  fun x105 x67 x97 x160 x125 x83 =>
  let x86 := B fun u => h.t 67 19 rfl x67 u x105
  let x90 := B fun u => h.t 90 15 rfl u x105 h.x120
  let x167 := B fun u => h.t 105 31 rfl x105 h.x136 u
  let x174 := R fun u => h.l 76 7 rfl h.x76 x83 x90 x97 h.x104 h.x111 h.x118 x125 h.x132 h.x139 h.x146 h.x153 x160 x167 u
  let x158 := B fun u => h.t 142 16 rfl h.x142 u x174
  h.l 86 6 rfl x86 h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170

set_option maxHeartbeats 800000 in
theorem s133 (h : Fixed r) : r 135=false → r 147=false → r 155=false → r 151=true → r 133=false → r 94=false → r 144=false → r 184=false → False :=
  fun x135 x147 x155 x151 x133 x94 x144 x184 =>
  let x67 := R fun u => s125 h u x133 x155 x135 x94 x147 x144
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x97 := B fun u => h.t 67 30 rfl x67 u x127
  let x160 := B fun u => h.t 142 9 rfl h.x142 x151 u
  let x125 := B fun u => h.t 125 13 rfl u h.x138 x151
  let x85 := B fun u => h.t 85 21 rfl u h.x106 x127
  let x175 := B fun u => h.t 127 24 rfl x127 x151 u
  let x141 := B fun u => s131 h x144 x133 x155 x184 x147 x94 x67 x127 x151 u
  let x145 := B fun u => h.t 67 39 rfl x67 h.x106 u
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x161 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157 u h.x165
  let x202 := B fun u => h.t 120 41 rfl h.x120 x161 u
  let x193 := R fun u => h.l 76 9 rfl h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184 u x202
  let x83 := B fun u => h.t 83 55 rfl u h.x138 x193
  let x105 := B fun u => s132 h u x67 x97 x160 x125 x83
  let x101 := R fun u => h.l 101 4 rfl u x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157
  let x19 := B fun u => h.t 19 87 rfl u h.x106 x193
  let x33 := B fun u => h.t 33 34 rfl u x67 x101
  let x47 := B fun u => h.t 47 73 rfl u h.x120 x193
  let x61 := B fun u => h.t 61 45 rfl u h.x106 x151
  let x75 := B fun u => h.t 75 26 rfl u x101 x127
  let x89 := B fun u => h.t 89 31 rfl u h.x120 x151
  let x173 := B fun u => h.t 67 53 rfl x67 h.x120 u
  let x187 := B fun u => h.t 67 60 rfl x67 x127 u
  let x201 := B fun u => h.t 101 50 rfl x101 x151 u
  let x84 := B fun u => h.t 67 17 rfl x67 u x101
  let x172 := B fun u => h.t 151 21 rfl x151 u x193
  let x180 := B fun u => h.t 142 19 rfl h.x142 x161 u
  let x196 := B fun u => h.t 106 45 rfl h.x106 x151 u
  let x188 := R fun u => h.l 84 8 rfl x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196
  let x215 := B fun u => h.t 161 27 rfl x161 x188 u
  let x159 := R fun u => h.l 19 14 rfl x19 x33 x47 x61 x75 x89 h.x103 h.x117 h.x131 x145 u x173 x187 x201 x215
  let x43 := B fun u => h.t 43 58 rfl u x101 x159
  let x60 := B fun u => h.t 60 41 rfl u x101 h.x142
  let x68 := R fun u => h.l 60 8 rfl x60 u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172
  let x69 := B fun u => h.t 67 1 rfl x67 x68 u
  let x82 := B fun u => h.t 82 19 rfl u x101 h.x120
  let x95 := B fun u => h.t 95 32 rfl u x127 x159
  let x199 := B fun u => h.t 119 40 rfl h.x119 x159 u
  let x212 := B fun u => h.t 106 53 rfl h.x106 x159 u
  let x56 := R fun u => h.l 30 13 rfl h.x30 x43 u x69 x82 x95 h.x108 h.x121 h.x134 x147 x160 x173 h.x186 x199 x212
  let x81 := B fun u => h.t 81 39 rfl u h.x120 x159
  let x87 := B fun u => h.t 87 32 rfl u h.x119 x151
  let x123 := B fun u => h.t 119 4 rfl h.x119 u x127
  let x99 := R fun u => h.l 69 6 rfl x69 x75 x81 x87 h.x93 u x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153
  h.t 56 43 rfl x56 x99 h.x142

theorem s134 (h : Fixed r) : r 101=true → r 94=false → r 147=false → r 127=true → r 67=true → r 151=true → r 56=false → r 141=true → r 158=true → False :=
  fun x101 x94 x147 x127 x67 x151 x56 x141 x158 =>
  let x28 := B fun u => h.t 28 39 rfl u x67 h.x106
  let x44 := B fun u => h.t 44 57 rfl u x101 x158
  let x60 := B fun u => h.t 60 41 rfl u x101 h.x142
  let x84 := B fun u => h.t 67 17 rfl x67 u x101
  let x68 := R fun u => h.l 28 8 rfl x28 h.x36 x44 h.x52 x60 u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140
  let x159 := R fun u => s7 h x84 x94 x147 x141 u x101 x44 x151
  let x43 := B fun u => h.t 43 58 rfl u x101 x159
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x95 := B fun u => h.t 95 32 rfl u x127 x159
  let x160 := B fun u => h.t 142 9 rfl h.x142 x151 u
  let x173 := B fun u => h.t 67 53 rfl x67 h.x120 u
  let x199 := B fun u => h.t 119 40 rfl h.x119 x159 u
  let x212 := B fun u => h.t 106 53 rfl h.x106 x159 u
  let x69 := R fun u => h.l 30 13 rfl h.x30 x43 x56 u x82 x95 h.x108 h.x121 h.x134 x147 x160 x173 h.x186 x199 x212
  h.t 67 1 rfl x67 x68 x69

theorem s135 (h : Fixed r) : r 81=false → r 133=false → r 85=false → r 144=false → r 97=false → r 125=false → r 89=false → r 99=false → r 162=false → r 180=false → r 189=false → r 101=false → False :=
  fun x81 x133 x85 x144 x97 x125 x89 x99 x162 x180 x189 x101 =>
  let x105 := R fun u => h.l 81 4 rfl x81 x85 x89 h.x93 x97 x101 u h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137
  s103 h x105 x144 x99 x162 x180 x189 x81

set_option maxHeartbeats 800000 in
theorem s136 (h : Fixed r) : r 151=true → r 155=false → r 94=false → r 147=false → r 144=false → False :=
  fun x151 x155 x94 x147 x144 =>
  let x133 := B fun u => h.t 133 9 rfl u h.x142 x151
  let x135 := B fun u => h.t 119 16 rfl h.x119 u x151
  let x67 := R fun u => s125 h u x133 x155 x135 x94 x147 x144
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x85 := B fun u => h.t 85 21 rfl u h.x106 x127
  let x97 := B fun u => h.t 67 30 rfl x67 u x127
  let x125 := B fun u => h.t 125 13 rfl u h.x138 x151
  let x89 := B fun u => h.t 89 31 rfl u h.x120 x151
  let x184 := R fun u => s133 h x135 x147 x155 x151 x133 x94 x144 u
  let x145 := B fun u => h.t 106 39 rfl h.x106 u x184
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x161 := B fun u => h.t 138 23 rfl h.x138 u x184
  let x141 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 u x145 x149 h.x153 h.x157 x161 h.x165
  let x99 := B fun u => h.t 99 21 rfl u h.x120 x141
  let x162 := B fun u => h.t 120 21 rfl h.x120 x141 u
  let x176 := B fun u => h.t 106 35 rfl h.x106 x141 u
  let x182 := B fun u => h.t 120 31 rfl h.x120 x151 u
  let x158 := R fun u => h.l 98 6 rfl h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176 x182
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x189 := B fun u => h.t 127 31 rfl x127 x158 u
  let x56 := B fun u => h.t 56 64 rfl u h.x120 x184
  let x101 := B fun u => s134 h u x94 x147 x127 x67 x151 x56 x141 x158
  let x81 := R fun u => s135 h u x133 x85 x144 x97 x125 x89 x99 x162 x180 x189 x101
  let x95 := B fun u => h.t 67 14 rfl x67 x81 u
  let x91 := R fun u => s1 h u x95 x94 x97 x99 x101
  let x44 := B fun u => h.t 44 47 rfl u x91 h.x138
  let x53 := B fun u => h.t 53 14 rfl u x67 x81
  let x62 := B fun u => h.t 62 29 rfl u x91 h.x120
  let x71 := B fun u => h.t 71 35 rfl u h.x106 x141
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x35 := B fun u => h.t 35 46 rfl u x81 x127
  let x191 := B fun u => h.t 81 55 rfl x81 h.x136 u
  let x195 := B fun u => h.t 81 57 rfl x81 h.x138 u
  let x159 := B fun u => h.t 81 39 rfl x81 h.x120 u
  let x177 := R fun u => s99 h x35 x191 x195 x135 x155 x127 x184 u x159 x147 x144 x141
  let x107 := B fun u => h.t 107 35 rfl u h.x142 x177
  let x143 := B fun u => h.t 141 1 rfl x141 h.x142 u
  h.l 44 9 rfl x44 x53 x62 x71 x80 x89 h.x98 x107 h.x116 x125 h.x134 x143 h.x152 x161 h.x170

theorem s137 (h : Fixed r) : r 125=true → r 135=false → r 123=false → r 67=true → r 141=false → r 105=false → r 189=false → False :=
  fun x125 x135 x123 x67 x141 x105 x189 =>
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x147 := B fun u => h.t 125 11 rfl x125 h.x136 u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x171 := B fun u => h.t 67 52 rfl x67 h.x119 u
  let x99 := R fun u => h.l 87 6 rfl x87 h.x93 u x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 x171
  let x177 := R fun u => s66 h x67 x135 x147 x125 x141 x123 x105 x189 u
  h.t 99 39 rfl x99 h.x138 x177

theorem s138 (h : Fixed r) : r 144=false → r 133=false → r 155=false → r 135=false → r 94=false → r 147=false → False :=
  fun x144 x133 x155 x135 x94 x147 =>
  let x67 := R fun u => s125 h u x133 x155 x135 x94 x147 x144
  let x151 := B fun u => s136 h u x155 x94 x147 x144
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x145 := B fun u => h.t 67 39 rfl x67 h.x106 u
  let x143 := R fun u => s123 h u x151 x149 x145 x147 x155 x144 x133 x135
  let x105 := B fun u => h.t 67 38 rfl x67 u x143
  let x123 := B fun u => h.t 119 4 rfl h.x119 u x127
  let x141 := B fun u => h.t 141 1 rfl u h.x142 x143
  let x159 := B fun u => h.t 127 16 rfl x127 x143 u
  let x158 := R fun u => s42 h x149 x133 x155 x135 x147 x151 x159 x145 u
  let x189 := B fun u => h.t 127 31 rfl x127 x158 u
  let x125 := B fun u => s137 h u x135 x123 x67 x141 x105 x189
  let x101 := R fun u => h.l 101 4 rfl u x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157
  let x161 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157 u h.x165
  let x184 := B fun u => h.t 138 23 rfl h.x138 x161 u
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  s126 h x101 x94 x144 x67 x184 x174 x54

theorem s139 (h : Fixed r) : r 147=false → r 94=false → r 133=false → r 155=false → r 135=false → False :=
  fun x147 x94 x133 x155 x135 =>
  let x144 := R fun u => s138 h u x133 x155 x135 x94 x147
  let x125 := B fun u => h.t 106 19 rfl h.x106 u x144
  let x141 := B fun u => h.t 138 3 rfl h.x138 u x144
  let x127 := R fun u => s80 h u x147 x133 x155 x135 x94
  let x145 := B fun u => h.t 127 9 rfl x127 h.x136 u
  let x149 := B fun u => h.t 127 11 rfl x127 h.x138 u
  let x161 := B fun u => h.t 127 17 rfl x127 x144 u
  let x169 := B fun u => h.t 119 25 rfl h.x119 x144 u
  h.l 113 4 rfl h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157 x161 h.x165 x169

theorem s140 (h : Fixed r) : r 101=true → r 133=false → r 94=false → r 125=false → r 174=false → r 188=false → r 86=true → r 176=true → r 67=true → r 107=false → False :=
  fun x101 x133 x94 x125 x174 x188 x86 x176 x67 x107 =>
  let x71 := B fun u => h.t 71 15 rfl u x86 x101
  let x60 := B fun u => h.t 60 41 rfl u x101 h.x142
  let x84 := B fun u => h.t 67 17 rfl x67 u x101
  let x68 := R fun u => h.l 52 8 rfl h.x52 x60 u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x144 := B fun u => h.t 68 38 rfl x68 h.x106 u
  let x172 := B fun u => h.t 68 52 rfl x68 h.x120 u
  let x180 := R fun u => h.l 76 8 rfl h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 u x188
  let x184 := B fun u => h.t 176 4 rfl x176 x180 u
  let x54 := R fun u => s126 h x101 x94 x144 x67 x184 x174 u
  let x80 := B fun u => h.t 54 26 rfl x54 u h.x106
  let x141 := B fun u => h.t 106 35 rfl h.x106 u x176
  let x145 := B fun u => h.t 67 39 rfl x67 h.x106 u
  let x161 := B fun u => h.t 142 19 rfl h.x142 u x180
  let x149 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 x145 u h.x153 h.x157 x161 h.x165
  let x89 := B fun u => h.t 89 30 rfl u h.x119 x149
  let x143 := B fun u => h.t 106 37 rfl h.x106 u x180
  let x179 := B fun u => h.t 119 30 rfl h.x119 x149 u
  let x197 := B fun u => h.t 101 48 rfl x101 x149 u
  h.l 71 9 rfl x71 x80 x89 h.x98 x107 h.x116 x125 h.x134 x143 h.x152 x161 h.x170 x179 x188 x197

theorem s141 (h : Fixed r) : r 125=false → r 133=false → r 135=false → r 149=true → False :=
  fun x125 x133 x135 x149 =>
  let x123 := B fun u => h.t 123 13 rfl u h.x136 x149
  let x127 := B fun u => h.t 127 11 rfl u h.x138 x149
  h.l 121 1 rfl h.x121 h.x122 x123 h.x124 x125 h.x126 x127 h.x128 h.x129 h.x130 h.x131 h.x132 x133 h.x134 x135

theorem s142 (h : Fixed r) : r 67=true → r 133=false → r 94=false → r 147=true → r 149=false → False :=
  fun x67 x133 x94 x147 x149 =>
  let x125 := B fun u => h.t 125 11 rfl u h.x136 x147
  let x174 := B fun u => h.t 120 27 rfl h.x120 x147 u
  let x188 := B fun u => h.t 106 41 rfl h.x106 x147 u
  let x158 := B fun u => h.t 136 11 rfl h.x136 x147 u
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x107 := B fun u => h.t 67 40 rfl x67 u x147
  let x101 := B fun u => s140 h u x133 x94 x125 x174 x188 x86 x176 x67 x107
  let x105 := B fun u => h.t 67 19 rfl x67 x86 u
  let x145 := B fun u => h.t 67 39 rfl x67 h.x106 u
  let x141 := R fun u => h.l 101 4 rfl x101 x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 u x145 x149 h.x153 h.x157
  h.t 106 35 rfl h.x106 x141 x176

theorem s143 (h : Fixed r) : r 145=false → r 133=false → r 135=false → r 94=false → r 125=false → r 174=false → r 175=false → r 141=false → r 67=false → r 101=false → False :=
  fun x145 x133 x135 x94 x125 x174 x175 x141 x67 x101 =>
  let x149 := B fun u => s141 h x125 x133 x135 u
  let x105 := R fun u => h.l 101 4 rfl x101 u h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157
  let x161 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157 u h.x165
  let x123 := B fun u => h.t 123 19 rfl u h.x142 x161
  let x127 := R fun u => h.l 121 1 rfl h.x121 h.x122 x123 h.x124 x125 h.x126 u h.x128 h.x129 h.x130 h.x131 h.x132 x133 h.x134 x135
  let x83 := B fun u => h.t 83 22 rfl u x105 x127
  let x90 := B fun u => h.t 90 15 rfl u x105 h.x120
  let x85 := B fun u => h.t 85 21 rfl u h.x106 x127
  let x184 := B fun u => h.t 138 23 rfl h.x138 x161 u
  let x58 := R fun u => h.l 58 9 rfl u x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184
  let x97 := B fun u => h.t 58 39 rfl x58 u h.x136
  let x202 := B fun u => h.t 120 41 rfl h.x120 x161 u
  let x193 := R fun u => h.l 76 9 rfl h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184 u x202
  let x160 := B fun u => h.t 127 33 rfl x127 u x193
  let x167 := B fun u => h.t 105 31 rfl x105 h.x136 u
  h.l 76 7 rfl h.x76 x83 x90 x97 h.x104 h.x111 h.x118 x125 h.x132 h.x139 h.x146 h.x153 x160 x167 x174

theorem s144 (h : Fixed r) : r 145=true → r 133=false → r 155=false → r 135=false → r 147=true → False :=
  fun x145 x133 x155 x135 x147 =>
  let x125 := B fun u => h.t 125 11 rfl u h.x136 x147
  let x127 := B fun u => h.t 127 9 rfl u h.x136 x145
  let x123 := R fun u => h.l 121 1 rfl h.x121 h.x122 u h.x124 x125 h.x126 x127 h.x128 h.x129 h.x130 h.x131 h.x132 x133 h.x134 x135
  let x143 := B fun u => h.t 143 2 rfl u x145 x147
  let x149 := B fun u => h.t 145 2 rfl x145 x147 u
  let x158 := B fun u => h.t 136 11 rfl h.x136 x147 u
  let x167 := B fun u => h.t 123 22 rfl x123 x145 u
  let x161 := R fun u => h.l 128 3 rfl h.x128 h.x131 h.x134 h.x137 h.x140 x143 h.x146 x149 h.x152 x155 x158 u h.x164 x167 h.x170
  h.t 123 19 rfl x123 h.x142 x161

theorem s145 (h : Fixed r) : r 94=false → r 135=false → r 133=false → r 155=false → False :=
  fun x94 x135 x133 x155 =>
  let x147 := R fun u => s139 h u x94 x133 x155 x135
  let x175 := B fun u => h.t 119 28 rfl h.x119 x147 u
  let x125 := B fun u => h.t 125 11 rfl u h.x136 x147
  let x158 := B fun u => h.t 136 11 rfl h.x136 x147 u
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x141 := B fun u => h.t 106 35 rfl h.x106 u x176
  let x145 := B fun u => s144 h u x133 x155 x135 x147
  let x149 := B fun u => s141 h x125 x133 x135 u
  let x161 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157 u h.x165
  let x184 := B fun u => h.t 138 23 rfl h.x138 x161 u
  let x174 := B fun u => h.t 120 27 rfl h.x120 x147 u
  let x67 := B fun u => s142 h u x133 x94 x147 x149
  let x101 := R fun u => s143 h x145 x133 x135 x94 x125 x174 x175 x141 x67 u
  let x193 := B fun u => h.t 101 46 rfl x101 x147 u
  let x202 := B fun u => h.t 120 41 rfl h.x120 x161 u
  let x85 := R fun u => h.l 76 9 rfl h.x76 u x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184 x193 x202
  let x123 := B fun u => h.t 123 19 rfl u h.x142 x161
  let x127 := R fun u => h.l 121 1 rfl h.x121 h.x122 x123 h.x124 x125 h.x126 u h.x128 h.x129 h.x130 h.x131 h.x132 x133 h.x134 x135
  h.t 85 21 rfl x85 h.x106 x127

theorem s146 (h : Fixed r) : r 86=true → r 94=true → r 67=false → r 123=false → r 160=false → r 202=false → r 216=false → r 60=false → r 174=false → False :=
  fun x86 x94 x67 x123 x160 x202 x216 x60 x174 =>
  let x34 := B fun u => h.t 34 52 rfl u x86 h.x138
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x84 := R fun u => h.l 52 8 rfl h.x52 x60 x68 h.x76 u h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x48 := B fun u => h.t 48 36 rfl u x84 h.x120
  let x62 := B fun u => h.t 62 22 rfl u x84 h.x106
  let x90 := B fun u => h.t 86 4 rfl x86 u x94
  let x188 := B fun u => h.t 84 52 rfl x84 h.x136 u
  let x20 := R fun u => h.l 20 14 rfl u x34 x48 x62 h.x76 x90 h.x104 h.x118 h.x132 h.x146 x160 x174 x188 x202 x216
  let x46 := B fun u => h.t 46 48 rfl u x94 h.x142
  let x53 := B fun u => h.t 53 33 rfl u x86 h.x119
  let x88 := B fun u => h.t 84 2 rfl x84 x86 u
  let x95 := B fun u => h.t 84 11 rfl x84 u h.x106
  let x144 := B fun u => h.t 94 25 rfl x94 h.x119 u
  let x81 := R fun u => h.l 46 7 rfl x46 x53 x60 x67 h.x74 u x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144
  h.t 20 61 rfl x20 x81 h.x142

theorem s147 (h : Fixed r) : r 86=false → r 68=false → False :=
  fun x86 x68 =>
  let x80 := R fun u => h.l 68 6 rfl x68 h.x74 u x86 h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152
  let x158 := R fun u => h.l 86 6 rfl x86 h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170
  h.t 80 39 rfl x80 h.x119 x158

theorem s148 (h : Fixed r) : r 101=true → r 155=false → r 135=false → r 94=true → r 67=false → r 125=false → r 123=false → r 127=true → False :=
  fun x101 x155 x135 x94 x67 x125 x123 x127 =>
  let x46 := B fun u => h.t 46 48 rfl u x94 h.x142
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x86 := R fun u => s147 h u x68
  let x53 := B fun u => h.t 53 33 rfl u x86 h.x119
  let x60 := B fun u => h.t 60 41 rfl u x101 h.x142
  let x84 := R fun u => h.l 52 8 rfl h.x52 x60 x68 h.x76 u h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x88 := B fun u => h.t 84 2 rfl x84 x86 u
  let x95 := B fun u => h.t 84 11 rfl x84 u h.x106
  let x144 := B fun u => h.t 94 25 rfl x94 h.x119 u
  let x81 := R fun u => h.l 46 7 rfl x46 x53 x60 x67 h.x74 u x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144
  let x35 := B fun u => h.t 35 46 rfl u x81 x127
  let x45 := B fun u => h.t 45 41 rfl u x86 x127
  let x62 := B fun u => h.t 62 22 rfl u x84 h.x106
  let x69 := B fun u => h.t 69 25 rfl u x94 h.x119
  let x83 := B fun u => h.t 83 18 rfl u x101 h.x119
  let x90 := B fun u => h.t 86 4 rfl x86 u x94
  let x160 := B fun u => h.t 94 33 rfl x94 x127 u
  let x97 := R fun u => h.l 62 7 rfl x62 x69 h.x76 x83 x90 u h.x104 h.x111 h.x118 x125 h.x132 h.x139 h.x146 h.x153 x160
  let x65 := B fun u => h.t 65 16 rfl u x81 x97
  let x75 := B fun u => h.t 75 26 rfl u x101 x127
  let x85 := B fun u => h.t 85 21 rfl u h.x106 x127
  let x105 := B fun u => h.t 97 4 rfl x97 x101 u
  let x145 := B fun u => h.t 127 9 rfl x127 h.x136 u
  let x175 := B fun u => h.t 101 37 rfl x101 h.x138 u
  let x55 := R fun u => h.l 35 10 rfl x35 x45 u x65 x75 x85 x95 x105 h.x115 x125 x135 x145 x155 h.x165 x175
  let x87 := B fun u => h.t 87 7 rfl u x94 x101
  let x99 := B fun u => h.t 97 2 rfl x97 u x101
  let x141 := B fun u => h.t 97 22 rfl x97 h.x119 u
  let x159 := B fun u => h.t 81 39 rfl x81 h.x120 u
  let x171 := B fun u => h.t 101 35 rfl x101 h.x136 u
  let x147 := R fun u => h.l 87 6 rfl x87 h.x93 x99 x105 h.x111 h.x117 x123 h.x129 x135 x141 u h.x153 x159 h.x165 x171
  h.t 55 46 rfl x55 x101 x147

theorem s149 (h : Fixed r) : r 141=false → r 133=false → r 69=false → r 53=false → r 125=false → r 149=false → r 145=false → r 85=false → r 61=false → r 101=false → False :=
  fun x141 x133 x69 x53 x125 x149 x145 x85 x61 x101 =>
  let x77 := R fun u => h.l 53 8 rfl x53 x61 x69 u x85 h.x93 x101 h.x109 h.x117 x125 x133 x141 x149 h.x157 h.x165
  let x161 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157 u h.x165
  h.t 77 42 rfl x77 h.x119 x161

set_option maxHeartbeats 800000 in
theorem s150 (h : Fixed r) : r 123=false → r 133=false → r 155=false → r 135=false → r 67=false → r 125=false → False :=
  fun x123 x133 x155 x135 x67 x125 =>
  let x94 := R fun u => s145 h u x135 x133 x155
  let x69 := B fun u => h.t 69 25 rfl u x94 h.x119
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x86 := R fun u => s147 h u x68
  let x53 := B fun u => h.t 53 33 rfl u x86 h.x119
  let x149 := B fun u => s141 h x125 x133 x135 u
  let x127 := R fun u => h.l 121 1 rfl h.x121 h.x122 x123 h.x124 x125 h.x126 u h.x128 h.x129 h.x130 h.x131 h.x132 x133 h.x134 x135
  let x145 := B fun u => h.t 127 9 rfl x127 h.x136 u
  let x85 := B fun u => h.t 85 21 rfl u h.x106 x127
  let x61 := B fun u => h.t 61 33 rfl u x94 x127
  let x101 := B fun u => s148 h u x155 x135 x94 x67 x125 x123 x127
  let x141 := R fun u => s149 h u x133 x69 x53 x125 x149 x145 x85 x61 x101
  let x143 := B fun u => h.t 141 1 rfl x141 h.x142 u
  let x176 := B fun u => h.t 106 35 rfl h.x106 x141 u
  let x182 := B fun u => h.t 94 44 rfl x94 h.x138 u
  let x188 := B fun u => h.t 94 47 rfl x94 x141 u
  let x158 := R fun u => h.l 104 6 rfl h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176 x182 x188
  let x147 := B fun u => h.t 136 11 rfl h.x136 u x158
  let x144 := B fun u => h.t 94 25 rfl x94 h.x119 u
  let x151 := R fun u => s123 h x143 u x149 x145 x147 x155 x144 x133 x135
  let x89 := B fun u => h.t 89 31 rfl u h.x120 x151
  let x97 := B fun u => h.t 97 22 rfl u h.x119 x141
  let x99 := B fun u => h.t 99 21 rfl u h.x120 x141
  let x162 := B fun u => h.t 120 21 rfl h.x120 x141 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x189 := B fun u => h.t 127 31 rfl x127 x158 u
  let x81 := R fun u => s135 h u x133 x85 x144 x97 x125 x89 x99 x162 x180 x189 x101
  let x91 := B fun u => h.t 81 5 rfl x81 x86 u
  let x71 := B fun u => h.t 71 35 rfl u h.x106 x141
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x107 := B fun u => h.t 94 13 rfl x94 u h.x120
  let x161 := B fun u => h.t 141 10 rfl x141 x151 u
  let x197 := B fun u => h.t 119 39 rfl h.x119 x158 u
  let x179 := R fun u => h.l 71 9 rfl x71 x80 x89 h.x98 x107 h.x116 x125 h.x134 x143 h.x152 x161 h.x170 u x188 x197
  let x105 := B fun u => h.t 105 37 rfl u h.x142 x179
  let x95 := R fun u => h.l 89 2 rfl x89 x91 h.x93 u x97 x99 x101 h.x103 x105 x107 h.x109 h.x111 h.x113 h.x115 h.x117
  let x34 := B fun u => h.t 34 52 rfl u x86 h.x138
  let x45 := B fun u => h.t 45 41 rfl u x86 x127
  let x56 := B fun u => h.t 56 25 rfl u x81 h.x106
  let x78 := B fun u => h.t 78 8 rfl u x86 x94
  let x177 := R fun u => h.l 34 11 rfl x34 x45 x56 x67 x78 x89 h.x100 h.x111 h.x122 x133 x144 x155 h.x166 u x188
  h.t 95 41 rfl x95 h.x136 x177

theorem s151 (h : Fixed r) : r 145=false → r 133=false → r 155=false → r 94=true → r 125=false → r 149=false → r 123=true → False :=
  fun x145 x133 x155 x94 x125 x149 x123 =>
  let x161 := B fun u => h.t 123 19 rfl x123 h.x142 u
  let x141 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 u x145 x149 h.x153 h.x157 x161 h.x165
  let x143 := B fun u => h.t 141 1 rfl x141 h.x142 u
  let x176 := B fun u => h.t 106 35 rfl h.x106 x141 u
  let x182 := B fun u => h.t 94 44 rfl x94 h.x138 u
  let x188 := B fun u => h.t 94 47 rfl x94 x141 u
  let x158 := R fun u => h.l 104 6 rfl h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176 x182 x188
  let x147 := B fun u => h.t 136 11 rfl h.x136 u x158
  let x144 := B fun u => h.t 94 25 rfl x94 h.x119 u
  let x135 := B fun u => h.t 135 3 rfl u h.x138 x141
  let x151 := R fun u => s123 h x143 u x149 x145 x147 x155 x144 x133 x135
  let x71 := B fun u => h.t 71 35 rfl u h.x106 x141
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x89 := B fun u => h.t 89 17 rfl u h.x106 x123
  let x107 := B fun u => h.t 94 13 rfl x94 u h.x120
  let x197 := B fun u => h.t 119 39 rfl h.x119 x158 u
  let x179 := R fun u => h.l 71 9 rfl x71 x80 x89 h.x98 x107 h.x116 x125 h.x134 x143 h.x152 x161 h.x170 u x188 x197
  h.t 123 28 rfl x123 x151 x179

theorem s152 (h : Fixed r) : r 141=true → r 94=true → r 125=false → r 123=true → r 101=false → r 95=false → False :=
  fun x141 x94 x125 x123 x101 x95 =>
  let x89 := B fun u => h.t 89 17 rfl u h.x106 x123
  let x97 := B fun u => h.t 97 22 rfl u h.x119 x141
  let x99 := B fun u => h.t 99 21 rfl u h.x120 x141
  let x105 := B fun u => h.t 105 18 rfl u x123 x141
  let x107 := B fun u => h.t 94 13 rfl x94 u h.x120
  let x91 := R fun u => h.l 89 2 rfl x89 u h.x93 x95 x97 x99 x101 h.x103 x105 x107 h.x109 h.x111 h.x113 h.x115 h.x117
  let x44 := B fun u => h.t 44 47 rfl u x91 h.x138
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x86 := R fun u => s147 h u x68
  let x53 := B fun u => h.t 53 33 rfl u x86 h.x119
  let x62 := B fun u => h.t 62 29 rfl u x91 h.x120
  let x71 := B fun u => h.t 71 35 rfl u h.x106 x141
  let x176 := B fun u => h.t 106 35 rfl h.x106 x141 u
  let x182 := B fun u => h.t 94 44 rfl x94 h.x138 u
  let x158 := R fun u => h.l 98 6 rfl h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176 x182
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x143 := B fun u => h.t 141 1 rfl x141 h.x142 u
  let x161 := B fun u => h.t 123 19 rfl x123 h.x142 u
  h.l 44 9 rfl x44 x53 x62 x71 x80 x89 h.x98 x107 h.x116 x125 h.x134 x143 h.x152 x161 h.x170

theorem s153 (h : Fixed r) : r 179=true → r 133=false → r 69=false → r 68=false → r 90=false → r 125=false → r 89=false → r 160=false → r 101=false → r 167=false → r 141=false → False :=
  fun x179 x133 x69 x68 x90 x125 x89 x160 x101 x167 x141 =>
  let x97 := B fun u => h.t 97 41 rfl u h.x138 x179
  let x83 := R fun u => h.l 69 7 rfl x69 h.x76 u x90 x97 h.x104 h.x111 h.x118 x125 h.x132 h.x139 h.x146 h.x153 x160 x167
  let x60 := B fun u => h.t 60 23 rfl u x83 h.x106
  let x105 := B fun u => h.t 105 37 rfl u h.x142 x179
  let x85 := R fun u => h.l 85 4 rfl u x89 h.x93 x97 x101 x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141
  let x86 := R fun u => s147 h u x68
  let x84 := B fun u => h.t 84 1 rfl u x85 x86
  h.l 52 8 rfl h.x52 x60 x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164

theorem s154 (h : Fixed r) : r 97=false → r 133=false → r 94=true → r 125=false → r 89=false → r 160=false → r 101=false → r 167=false → r 141=false → False :=
  fun x97 x133 x94 x125 x89 x160 x101 x167 x141 =>
  let x69 := B fun u => h.t 69 25 rfl u x94 h.x119
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x86 := R fun u => s147 h u x68
  let x90 := B fun u => h.t 86 4 rfl x86 u x94
  let x83 := R fun u => h.l 69 7 rfl x69 h.x76 u x90 x97 h.x104 h.x111 h.x118 x125 h.x132 h.x139 h.x146 h.x153 x160 x167
  let x60 := B fun u => h.t 60 23 rfl u x83 h.x106
  let x84 := R fun u => h.l 52 8 rfl h.x52 x60 x68 h.x76 u h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x105 := B fun u => h.t 83 11 rfl x83 x94 u
  let x85 := R fun u => h.l 85 4 rfl u x89 h.x93 x97 x101 x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141
  h.t 84 1 rfl x84 x85 x86

set_option maxHeartbeats 800000 in
theorem s155 (h : Fixed r) : r 125=false → r 133=false → r 155=false → r 135=false → r 67=false → False :=
  fun x125 x133 x155 x135 x67 =>
  let x94 := R fun u => s145 h u x135 x133 x155
  let x149 := B fun u => s141 h x125 x133 x135 u
  let x123 := R fun u => s150 h u x133 x155 x135 x67 x125
  let x145 := R fun u => s151 h u x133 x155 x94 x125 x149 x123
  let x43 := B fun u => h.t 43 51 rfl u x94 x145
  let x89 := B fun u => h.t 89 17 rfl u h.x106 x123
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x86 := R fun u => s147 h u x68
  let x160 := B fun u => h.t 86 37 rfl x86 x123 u
  let x101 := B fun u => h.t 101 22 rfl u x123 x145
  let x167 := B fun u => h.t 123 22 rfl x123 x145 u
  let x147 := B fun u => s144 h x145 x133 x155 x135 u
  let x95 := B fun u => s6 h u x133 x155 x147 x125 x123
  let x141 := B fun u => s152 h u x94 x125 x123 x101 x95
  let x97 := R fun u => s154 h u x133 x94 x125 x89 x160 x101 x167 x141
  let x56 := B fun u => h.t 56 41 rfl u x97 h.x138
  let x69 := B fun u => h.t 69 25 rfl u x94 h.x119
  let x82 := B fun u => h.t 82 12 rfl u x94 h.x106
  let x143 := B fun u => h.t 97 23 rfl x97 h.x120 u
  let x161 := B fun u => h.t 123 19 rfl x123 h.x142 u
  let x158 := R fun u => h.l 128 3 rfl h.x128 h.x131 h.x134 h.x137 h.x140 x143 h.x146 x149 h.x152 x155 u x161 h.x164 x167 h.x170
  let x71 := B fun u => h.t 71 26 rfl u x97 x123
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x107 := B fun u => h.t 94 13 rfl x94 u h.x120
  let x90 := B fun u => h.t 86 4 rfl x86 u x94
  let x179 := B fun u => s153 h u x133 x69 x68 x90 x125 x89 x160 x101 x167 x141
  let x197 := B fun u => h.t 119 39 rfl h.x119 x158 u
  let x188 := R fun u => h.l 71 9 rfl x71 x80 x89 h.x98 x107 h.x116 x125 h.x134 x143 h.x152 x161 h.x170 x179 u x197
  let x173 := B fun u => h.t 158 15 rfl x158 u x188
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x172 := R fun u => h.l 68 8 rfl x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 u x180
  let x199 := B fun u => h.t 145 27 rfl x145 x172 u
  let x60 := R fun u => h.l 52 8 rfl h.x52 u x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x212 := B fun u => h.t 60 76 rfl x60 h.x136 u
  h.l 30 13 rfl h.x30 x43 x56 x69 x82 x95 h.x108 h.x121 h.x134 x147 x160 x173 h.x186 x199 x212

theorem s156 (h : Fixed r) : r 60=true → r 94=true → r 67=false → r 125=true → r 97=true → False :=
  fun x60 x94 x67 x125 x97 =>
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x86 := R fun u => s147 h u x68
  let x53 := B fun u => h.t 53 33 rfl u x86 h.x119
  let x58 := B fun u => h.t 58 39 rfl u x97 h.x136
  let x63 := B fun u => h.t 63 31 rfl u x94 x125
  let x73 := B fun u => h.t 60 13 rfl x60 u x86
  let x78 := B fun u => h.t 78 8 rfl u x86 x94
  let x83 := B fun u => h.t 60 23 rfl x60 u h.x106
  let x88 := B fun u => h.t 88 9 rfl u x97 h.x106
  let x48 := R fun u => h.l 48 5 rfl u x53 x58 x63 x68 x73 x78 x83 x88 h.x93 h.x98 h.x103 h.x108 h.x113 h.x118
  let x10 := B fun u => h.t 10 38 rfl u x48 x86
  let x23 := B fun u => h.t 23 37 rfl u x60 x97
  let x123 := R fun u => h.l 53 5 rfl x53 x58 x63 x68 x73 x78 x83 x88 h.x93 h.x98 h.x103 h.x108 h.x113 h.x118 u
  let x49 := B fun u => h.t 49 37 rfl u x86 x123
  let x75 := B fun u => h.t 75 22 rfl u x97 h.x119
  let x101 := B fun u => h.t 60 41 rfl x60 u h.x142
  let x127 := B fun u => h.t 119 4 rfl h.x119 x123 u
  let x179 := B fun u => h.t 97 41 rfl x97 h.x138 u
  let x192 := B fun u => h.t 48 72 rfl x48 h.x120 u
  let x62 := R fun u => h.l 10 13 rfl x10 x23 h.x36 x49 u x75 x88 x101 h.x114 x127 h.x140 h.x153 h.x166 x179 x192
  let x65 := B fun u => h.t 65 29 rfl u x94 x123
  let x66 := B fun u => h.t 66 20 rfl u x86 h.x106
  let x69 := B fun u => h.t 69 25 rfl u x94 h.x119
  let x71 := B fun u => h.t 71 26 rfl u x97 x123
  let x72 := B fun u => h.t 48 12 rfl x48 x60 u
  let x77 := B fun u => h.t 60 17 rfl x60 u x94
  let x64 := R fun u => h.l 64 1 rfl u x65 x66 x67 x68 x69 h.x70 x71 x72 x73 h.x74 x75 h.x76 x77 x78
  h.t 60 2 rfl x60 x62 x64

theorem s157 (h : Fixed r) : r 123=true → r 133=false → r 155=false → r 135=false → r 125=true → r 141=false → r 143=false → r 84=true → False :=
  fun x123 x133 x155 x135 x125 x141 x143 x84 =>
  let x147 := B fun u => h.t 125 11 rfl x125 h.x136 u
  let x149 := B fun u => h.t 123 13 rfl x123 h.x136 u
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x161 := B fun u => h.t 123 19 rfl x123 h.x142 u
  let x145 := R fun u => h.l 133 2 rfl x133 x135 h.x137 h.x139 x141 x143 u x147 x149 x151 h.x153 x155 h.x157 x159 x161
  let x204 := R fun u => s32 h x161 x155 x135 x147 x125 x84 u
  let x86 := B fun u => h.t 86 59 rfl u x145 x204
  let x94 := R fun u => s145 h u x135 x133 x155
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  s147 h x86 x68

set_option maxHeartbeats 800000 in
theorem s158 (h : Fixed r) : r 97=true → r 133=false → r 155=false → r 135=false → r 67=false → r 89=false → False :=
  fun x97 x133 x155 x135 x67 x89 =>
  let x56 := B fun u => h.t 56 41 rfl u x97 h.x138
  let x94 := R fun u => s145 h u x135 x133 x155
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x86 := R fun u => s147 h u x68
  let x78 := B fun u => h.t 78 8 rfl u x86 x94
  let x125 := R fun u => s155 h u x133 x155 x135 x67
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x60 := B fun u => s156 h u x94 x67 x125 x97
  let x84 := R fun u => h.l 52 8 rfl h.x52 x60 x68 h.x76 u h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x188 := B fun u => h.t 84 52 rfl x84 h.x136 u
  let x49 := B fun u => h.t 49 35 rfl u x84 h.x119
  let x71 := B fun u => h.t 71 13 rfl u x84 x97
  let x82 := B fun u => h.t 82 12 rfl u x94 h.x106
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x192 := B fun u => h.t 84 54 rfl x84 h.x138 u
  let x53 := B fun u => h.t 53 33 rfl u x86 h.x119
  let x88 := B fun u => h.t 88 9 rfl u x97 h.x106
  let x95 := B fun u => h.t 84 11 rfl x84 u h.x106
  let x141 := B fun u => h.t 97 22 rfl x97 h.x119 u
  let x143 := B fun u => h.t 97 23 rfl x97 h.x120 u
  let x123 := B fun u => s157 h u x133 x155 x135 x125 x141 x143 x84
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x81 := R fun u => h.l 53 7 rfl x53 x60 x67 h.x74 u x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151
  let x203 := B fun u => h.t 81 61 rfl x81 h.x142 u
  let x181 := R fun u => h.l 49 11 rfl x49 x60 x71 x82 h.x93 h.x104 h.x115 h.x126 h.x137 h.x148 x159 h.x170 u x192 x203
  let x13 := B fun u => h.t 13 84 rfl u x97 x181
  let x26 := B fun u => h.t 26 58 rfl u x84 h.x142
  let x65 := B fun u => h.t 65 16 rfl u x81 x97
  let x91 := B fun u => h.t 91 3 rfl u x94 x97
  let x169 := B fun u => h.t 81 44 rfl x81 x125 u
  let x182 := B fun u => h.t 94 44 rfl x94 h.x138 u
  let x195 := B fun u => h.t 81 57 rfl x81 h.x138 u
  let x39 := R fun u => h.l 13 13 rfl x13 x26 u h.x52 x65 x78 x91 h.x104 h.x117 h.x130 x143 h.x156 x169 x182 x195
  let x199 := B fun u => h.t 39 80 rfl x39 h.x119 u
  let x177 := R fun u => h.l 56 11 rfl x56 x67 x78 x89 h.x100 h.x111 h.x122 x133 x144 x155 h.x166 u x188 x199 h.x210
  let x35 := B fun u => h.t 35 71 rfl u h.x106 x177
  let x48 := B fun u => h.t 48 36 rfl u x84 h.x120
  let x61 := B fun u => h.t 61 58 rfl u h.x119 x177
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x191 := B fun u => h.t 81 55 rfl x81 h.x136 u
  let x149 := B fun u => h.t 39 55 rfl x39 x94 u
  let x147 := B fun u => h.t 125 11 rfl x125 h.x136 u
  let x145 := R fun u => s123 h x143 x151 x149 u x147 x155 x144 x133 x135
  let x204 := B fun u => h.t 86 59 rfl x86 x145 u
  h.e 35 13 rfl x35 x48 x61 h.x74 x87 h.x100 h.x113 h.x126 h.x139 h.x152 h.x165 h.x178 x191 x204

theorem s159 (h : Fixed r) : r 162=false → r 173=false → r 85=false → r 171=false → r 161=false → r 145=false → r 149=false → r 155=false → r 141=false → r 133=false → r 135=false → r 125=true → r 81=true → False :=
  fun x162 x173 x85 x171 x161 x145 x149 x155 x141 x133 x135 x125 x81 =>
  let x147 := B fun u => h.t 125 11 rfl x125 h.x136 u
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x159 := B fun u => h.t 81 39 rfl x81 h.x120 u
  let x143 := R fun u => h.l 133 2 rfl x133 x135 h.x137 h.x139 x141 u x145 x147 x149 x151 h.x153 x155 h.x157 x159 x161
  let x167 := B fun u => h.t 119 24 rfl h.x119 x143 u
  let x169 := B fun u => h.t 81 44 rfl x81 x125 u
  let x163 := R fun u => h.l 145 2 rfl x145 x147 x149 x151 h.x153 x155 h.x157 x159 x161 u h.x165 x167 x169 x171 x173
  let x94 := R fun u => s145 h u x135 x133 x155
  let x63 := B fun u => h.t 63 31 rfl u x94 x125
  let x107 := B fun u => h.t 107 18 rfl u x125 x143
  let x184 := B fun u => s112 h x141 x133 x155 x135 x147 x145 x149 u x81 x173
  let x195 := B fun u => h.t 81 57 rfl x81 h.x138 u
  let x206 := R fun u => h.e 63 11 rfl x63 h.x74 x85 h.x96 x107 h.x118 h.x129 h.x140 x151 x162 x173 x184 x195 u
  h.t 120 43 rfl h.x120 x163 x206

theorem s160 (h : Fixed r) : r 135=false → r 123=false → r 67=false → r 149=false → r 155=false → r 141=false → r 133=false → r 84=true → r 161=false → False :=
  fun x135 x123 x67 x149 x155 x141 x133 x84 x161 =>
  let x94 := R fun u => s145 h u x135 x133 x155
  let x125 := R fun u => s155 h u x133 x155 x135 x67
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x86 := R fun u => s147 h u x68
  let x147 := B fun u => h.t 125 11 rfl x125 h.x136 u
  let x204 := R fun u => s32 h x161 x155 x135 x147 x125 x84 u
  let x145 := B fun u => h.t 86 59 rfl x86 u x204
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x143 := R fun u => s123 h u x151 x149 x145 x147 x155 x144 x133 x135
  let x45 := B fun u => h.t 45 49 rfl u x94 x143
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x158 := R fun u => s42 h x149 x133 x155 x135 x147 x151 x159 x145 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x63 := B fun u => h.t 63 31 rfl u x94 x125
  let x72 := B fun u => h.t 72 66 rfl u h.x138 x204
  let x162 := B fun u => h.t 120 42 rfl h.x120 u x204
  let x173 := B fun u => h.t 142 31 rfl h.x142 u x204
  let x85 := B fun u => h.t 84 1 rfl x84 u x86
  let x171 := B fun u => h.t 138 33 rfl h.x138 u x204
  let x81 := B fun u => s159 h x162 x173 x85 x171 x161 x145 x149 x155 x141 x133 x135 x125 u
  let x90 := B fun u => h.t 86 4 rfl x86 u x94
  let x53 := B fun u => h.t 53 33 rfl u x86 h.x119
  let x88 := B fun u => h.t 84 2 rfl x84 x86 u
  let x95 := B fun u => h.t 84 11 rfl x84 u h.x106
  let x60 := R fun u => h.l 53 7 rfl x53 u x67 h.x74 x81 x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151
  let x99 := B fun u => h.t 60 39 rfl x60 u h.x138
  h.l 45 9 rfl x45 x54 x63 x72 x81 x90 x99 h.x108 h.x117 h.x126 x135 x144 h.x153 x162 x171

theorem s161 (h : Fixed r) : r 89=false → r 133=false → r 155=false → r 67=false → r 141=false → r 123=false → r 135=false → r 84=true → r 149=false → False :=
  fun x89 x133 x155 x67 x141 x123 x135 x84 x149 =>
  let x125 := R fun u => s155 h u x133 x155 x135 x67
  let x161 := R fun u => s160 h x135 x123 x67 x149 x155 x141 x133 x84 u
  let x143 := B fun u => h.t 125 18 rfl x125 u x161
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x147 := B fun u => h.t 125 11 rfl x125 h.x136 u
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x145 := R fun u => s123 h x143 x151 x149 u x147 x155 x144 x133 x135
  let x105 := B fun u => h.t 105 20 rfl u x125 x145
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x171 := B fun u => h.t 119 26 rfl h.x119 x145 u
  let x177 := B fun u => h.t 145 16 rfl x145 x161 u
  let x99 := R fun u => h.l 93 6 rfl h.x93 u x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 x171 x177
  let x94 := R fun u => s145 h u x135 x133 x155
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x86 := R fun u => s147 h u x68
  let x34 := B fun u => h.t 34 52 rfl u x86 h.x138
  let x23 := B fun u => h.t 23 61 rfl u x84 x145
  let x45 := R fun u => s67 h x99 x133 x155 x144 x34 x23 x89 u x67
  let x77 := B fun u => h.t 77 42 rfl u h.x119 x161
  let x82 := B fun u => h.t 82 12 rfl u x94 h.x106
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x97 := B fun u => s158 h u x133 x155 x135 x67 x89
  let x107 := B fun u => h.t 94 13 rfl x94 u h.x120
  let x127 := B fun u => h.t 127 9 rfl u h.x136 x145
  let x72 := R fun u => h.l 67 5 rfl x67 u x77 x82 x87 h.x92 x97 h.x102 x107 h.x112 h.x117 h.x122 x127 h.x132 h.x137
  h.t 45 27 rfl x45 x72 x99

theorem s162 (h : Fixed r) : r 123=false → r 67=false → r 155=false → r 135=false → r 133=false → r 141=false → r 89=false → r 84=true → False :=
  fun x123 x67 x155 x135 x133 x141 x89 x84 =>
  let x94 := R fun u => s145 h u x135 x133 x155
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x86 := R fun u => s147 h u x68
  let x125 := R fun u => s150 h x123 x133 x155 x135 x67 u
  let x47 := B fun u => h.t 47 39 rfl u x86 x125
  let x147 := B fun u => h.t 125 11 rfl x125 h.x136 u
  let x149 := R fun u => s161 h x89 x133 x155 x67 x141 x123 x135 x84 u
  let x204 := B fun u => h.t 94 55 rfl x94 x149 u
  let x161 := R fun u => s32 h u x155 x135 x147 x125 x84 x204
  let x77 := B fun u => h.t 77 42 rfl u h.x119 x161
  let x82 := B fun u => h.t 82 12 rfl u x94 h.x106
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x97 := B fun u => s158 h u x133 x155 x135 x67 x89
  let x107 := B fun u => h.t 94 13 rfl x94 u h.x120
  let x127 := B fun u => h.t 127 11 rfl u h.x138 x149
  let x72 := R fun u => h.l 67 5 rfl x67 u x77 x82 x87 h.x92 x97 h.x102 x107 h.x112 h.x117 h.x122 x127 h.x132 h.x137
  let x58 := B fun u => h.t 58 14 rfl u x72 x86
  let x69 := B fun u => h.t 69 25 rfl u x94 h.x119
  let x63 := B fun u => h.t 63 43 rfl u h.x106 x149
  let x85 := B fun u => h.t 84 1 rfl x84 u x86
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x162 := B fun u => h.t 136 13 rfl h.x136 x149 u
  let x173 := B fun u => h.t 125 24 rfl x125 x149 u
  let x184 := B fun u => h.t 138 23 rfl h.x138 x161 u
  let x41 := R fun u => h.l 30 11 rfl h.x30 u h.x52 x63 h.x74 x85 h.x96 x107 h.x118 h.x129 h.x140 x151 x162 x173 x184
  let x80 := B fun u => h.t 41 39 rfl x41 u h.x119
  let x91 := B fun u => h.t 91 29 rfl u h.x120 x149
  let x168 := B fun u => h.t 72 48 rfl x72 h.x120 u
  let x179 := B fun u => h.t 119 30 rfl h.x119 x149 u
  let x190 := B fun u => h.t 94 48 rfl x94 h.x142 u
  h.l 36 11 rfl h.x36 x47 x58 x69 x80 x91 h.x102 h.x113 h.x124 x135 h.x146 h.x157 x168 x179 x190

theorem s163 (h : Fixed r) : r 149=true → r 82=false → r 107=false → r 69=false → r 190=false → r 86=true → r 67=false → r 87=false → r 47=false → r 97=false → r 77=false → r 88=true → False :=
  fun x149 x82 x107 x69 x190 x86 x67 x87 x47 x97 x77 x88 =>
  let x127 := B fun u => h.t 127 11 rfl u h.x138 x149
  let x72 := R fun u => h.l 67 5 rfl x67 u x77 x82 x87 h.x92 x97 h.x102 x107 h.x112 h.x117 h.x122 x127 h.x132 h.x137
  let x58 := B fun u => h.t 58 14 rfl u x72 x86
  let x80 := B fun u => h.t 72 8 rfl x72 u x88
  let x91 := B fun u => h.t 91 29 rfl u h.x120 x149
  let x135 := B fun u => h.t 135 7 rfl u h.x142 x149
  let x179 := B fun u => h.t 119 30 rfl h.x119 x149 u
  let x168 := R fun u => h.l 36 11 rfl h.x36 x47 x58 x69 x80 x91 h.x102 h.x113 h.x124 x135 h.x146 h.x157 u x179 x190
  h.t 72 48 rfl x72 h.x120 x168

theorem s164 (h : Fixed r) : r 161=true → r 155=false → r 94=true → r 125=true → r 14=false → r 172=true → r 150=false → r 40=false → r 196=false → r 149=false → False :=
  fun x161 x155 x94 x125 x14 x172 x150 x40 x196 x149 =>
  let x27 := B fun u => h.t 27 67 rfl u x94 x161
  let x66 := B fun u => h.t 66 53 rfl u h.x119 x172
  let x79 := B fun u => h.t 79 41 rfl u h.x120 x161
  let x143 := B fun u => h.t 125 18 rfl x125 u x161
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x147 := B fun u => h.t 125 11 rfl x125 h.x136 u
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x145 := R fun u => h.l 143 1 rfl x143 x144 u h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x105 := B fun u => h.t 105 20 rfl u x125 x145
  let x183 := B fun u => h.t 161 11 rfl x161 x172 u
  let x53 := R fun u => h.l 14 13 rfl x14 x27 x40 u x66 x79 h.x92 x105 h.x118 h.x131 x144 h.x157 h.x170 x183 x196
  let x68 := B fun u => h.t 68 52 rfl u h.x120 x172
  let x86 := R fun u => s147 h u x68
  h.t 53 33 rfl x53 x86 h.x119

theorem s165 (h : Fixed r) : r 145=true → r 135=false → r 125=true → r 141=false → r 123=false → r 99=false → False :=
  fun x145 x135 x125 x141 x123 x99 =>
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x147 := B fun u => h.t 125 11 rfl x125 h.x136 u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x171 := B fun u => h.t 119 26 rfl h.x119 x145 u
  let x105 := R fun u => h.l 87 6 rfl x87 h.x93 x99 u h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 x171
  h.t 105 20 rfl x105 x125 x145

set_option maxHeartbeats 800000 in
theorem s166 (h : Fixed r) : r 67=false → r 89=false → r 133=false → r 155=false → r 135=false → r 141=false → r 123=false → False :=
  fun x67 x89 x133 x155 x135 x141 x123 =>
  let x94 := R fun u => s145 h u x135 x133 x155
  let x125 := R fun u => s155 h u x133 x155 x135 x67
  let x63 := B fun u => h.t 63 31 rfl u x94 x125
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x84 := B fun u => s162 h x123 x67 x155 x135 x133 x141 x89 u
  let x60 := R fun u => h.l 52 8 rfl h.x52 u x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x86 := R fun u => s147 h u x68
  let x73 := B fun u => h.t 60 13 rfl x60 u x86
  let x78 := B fun u => h.t 78 8 rfl u x86 x94
  let x83 := B fun u => h.t 60 23 rfl x60 u h.x106
  let x88 := R fun u => h.l 63 5 rfl x63 x68 x73 x78 x83 u h.x93 h.x98 h.x103 h.x108 h.x113 h.x118 x123 h.x128 x133
  let x57 := B fun u => h.t 57 31 rfl u x88 h.x119
  let x82 := B fun u => h.t 82 12 rfl u x94 h.x106
  let x107 := B fun u => h.t 94 13 rfl x94 u h.x120
  let x69 := B fun u => h.t 69 25 rfl u x94 h.x119
  let x190 := B fun u => h.t 94 48 rfl x94 h.x142 u
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x47 := B fun u => h.t 47 39 rfl u x86 x125
  let x97 := B fun u => s158 h u x133 x155 x135 x67 x89
  let x77 := B fun u => h.t 60 17 rfl x60 u x94
  let x149 := B fun u => s163 h u x82 x107 x69 x190 x86 x67 x87 x47 x97 x77 x88
  let x147 := B fun u => h.t 125 11 rfl x125 h.x136 u
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x99 := B fun u => h.t 60 39 rfl x60 u h.x138
  let x145 := B fun u => s165 h u x135 x125 x141 x123 x99
  let x158 := R fun u => s42 h x149 x133 x155 x135 x147 x151 x159 x145 u
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x180 := B fun u => h.t 60 60 rfl x60 h.x120 u
  let x182 := B fun u => h.t 94 44 rfl x94 h.x138 u
  let x184 := B fun u => h.t 88 48 rfl x88 h.x136 u
  let x188 := B fun u => h.t 88 50 rfl x88 h.x138 u
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x143 := R fun u => s123 h u x151 x149 x145 x147 x155 x144 x133 x135
  let x192 := B fun u => h.t 94 49 rfl x94 x143 u
  let x32 := B fun u => h.t 32 28 rfl u x60 x88
  let x200 := B fun u => h.t 86 57 rfl x86 x143 u
  let x194 := B fun u => s20 h u x125 x32 x188 x200 x68 x158
  let x196 := B fun u => h.t 88 54 rfl x88 h.x142 u
  let x172 := R fun u => h.l 68 8 rfl x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 u x180
  let x202 := B fun u => h.t 142 30 rfl h.x142 x172 u
  let x176 := R fun u => h.l 174 2 rfl x174 u h.x178 x180 x182 x184 h.x186 x188 x190 x192 x194 x196 h.x198 x200 x202
  let x62 := B fun u => h.t 62 57 rfl u h.x119 x176
  let x206 := B fun u => h.t 138 34 rfl h.x138 x172 u
  let x208 := B fun u => h.t 136 36 rfl h.x136 x172 u
  let x212 := B fun u => h.t 60 76 rfl x60 h.x136 u
  let x204 := R fun u => h.l 184 2 rfl x184 h.x186 x188 x190 x192 x194 x196 h.x198 x200 x202 u x206 x208 h.x210 x212
  let x72 := B fun u => h.t 72 66 rfl u h.x138 x204
  h.l 52 5 rfl h.x52 x57 x62 x67 x72 x77 x82 x87 h.x92 x97 h.x102 x107 h.x112 h.x117 h.x122

theorem s167 (h : Fixed r) : r 105=true → r 82=false → r 125=true → r 97=false → r 123=true → r 145=false → r 163=false → False :=
  fun x105 x82 x125 x97 x123 x145 x163 =>
  let x72 := B fun u => h.t 72 33 rfl u x105 h.x138
  let x85 := B fun u => h.t 85 20 rfl u x105 x125
  let x91 := B fun u => h.t 91 14 rfl u x105 h.x119
  let x127 := B fun u => h.t 119 4 rfl h.x119 x123 u
  let x133 := B fun u => h.t 105 14 rfl x105 h.x119 u
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x169 := R fun u => h.l 85 6 rfl x85 x91 x97 h.x103 h.x109 h.x115 h.x121 x127 x133 h.x139 x145 x151 h.x157 x163 u
  let x77 := B fun u => h.t 77 46 rfl u x123 x169
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x107 := B fun u => h.t 105 1 rfl x105 h.x106 u
  let x67 := R fun u => h.l 67 5 rfl u x72 x77 x82 x87 h.x92 x97 h.x102 x107 h.x112 h.x117 h.x122 x127 h.x132 h.x137
  let x68 := B fun u => h.t 68 37 rfl u x105 h.x142
  let x86 := R fun u => s147 h u x68
  h.t 67 19 rfl x67 x86 x105

theorem s168 (h : Fixed r) : r 77=true → r 155=false → r 94=true → r 125=true → r 123=true → r 145=false → r 173=false → r 167=false → False :=
  fun x77 x155 x94 x125 x123 x145 x173 x167 =>
  let x147 := B fun u => h.t 125 11 rfl x125 h.x136 u
  let x149 := B fun u => h.t 123 13 rfl x123 h.x136 u
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x161 := B fun u => h.t 77 42 rfl x77 h.x119 u
  let x163 := B fun u => h.t 77 43 rfl x77 h.x120 u
  let x169 := B fun u => h.t 77 46 rfl x77 x123 u
  let x171 := R fun u => h.l 145 2 rfl x145 x147 x149 x151 h.x153 x155 h.x157 x159 x161 x163 h.x165 x167 x169 u x173
  let x135 := B fun u => h.t 77 29 rfl x77 h.x106 u
  let x60 := B fun u => h.t 60 17 rfl u x77 x94
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x84 := R fun u => h.l 52 8 rfl h.x52 x60 x68 h.x76 u h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x204 := R fun u => s32 h x161 x155 x135 x147 x125 x84 u
  h.t 138 33 rfl h.x138 x171 x204

set_option maxHeartbeats 800000 in
theorem s169 (h : Fixed r) : r 145=false → r 133=false → r 155=false → r 135=false → r 67=false → r 141=false → r 89=false → r 123=true → False :=
  fun x145 x133 x155 x135 x67 x141 x89 x123 =>
  let x94 := R fun u => s145 h u x135 x133 x155
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x86 := R fun u => s147 h u x68
  let x49 := B fun u => h.t 49 37 rfl u x86 x123
  let x149 := B fun u => h.t 123 13 rfl x123 h.x136 u
  let x161 := B fun u => h.t 123 19 rfl x123 h.x142 u
  let x125 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 u h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157 x161 h.x165
  let x147 := B fun u => h.t 125 11 rfl x125 h.x136 u
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x158 := R fun u => s42 h x149 x133 x155 x135 x147 x151 x159 x145 u
  let x14 := B fun u => h.t 14 72 rfl u x86 x158
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x143 := R fun u => s123 h u x151 x149 x145 x147 x155 x144 x133 x135
  let x173 := B fun u => h.t 143 15 rfl x143 x158 u
  let x167 := B fun u => h.t 119 24 rfl h.x119 x143 u
  let x77 := B fun u => s168 h u x155 x94 x125 x123 x145 x173 x167
  let x82 := B fun u => h.t 82 12 rfl u x94 h.x106
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x97 := B fun u => s158 h u x133 x155 x135 x67 x89
  let x107 := B fun u => h.t 94 13 rfl x94 u h.x120
  let x127 := B fun u => h.t 119 4 rfl h.x119 x123 u
  let x72 := R fun u => h.l 67 5 rfl x67 u x77 x82 x87 h.x92 x97 h.x102 x107 h.x112 h.x117 h.x122 x127 h.x132 h.x137
  let x25 := B fun u => h.t 25 47 rfl u x72 h.x119
  let x47 := B fun u => h.t 47 39 rfl u x86 x125
  let x58 := B fun u => h.t 58 14 rfl u x72 x86
  let x69 := B fun u => h.t 69 25 rfl u x94 h.x119
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x168 := B fun u => h.t 72 48 rfl x72 h.x120 u
  let x91 := R fun u => h.l 14 11 rfl x14 x25 h.x36 x47 x58 x69 x80 u h.x102 h.x113 h.x124 x135 h.x146 h.x157 x168
  let x57 := B fun u => h.t 57 34 rfl u x91 x125
  let x65 := B fun u => h.t 65 29 rfl u x94 x123
  let x204 := B fun u => h.t 72 66 rfl x72 h.x138 u
  let x84 := B fun u => s32 h x161 x155 x135 x147 x125 u x204
  let x60 := R fun u => h.l 52 8 rfl h.x52 u x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x73 := B fun u => h.t 60 13 rfl x60 u x86
  let x81 := B fun u => h.t 81 5 rfl u x86 x91
  let x163 := B fun u => h.t 123 20 rfl x123 x143 u
  let x105 := B fun u => s167 h u x82 x125 x97 x123 x145 x163
  h.l 49 8 rfl x49 x57 x65 x73 x81 x89 x97 x105 h.x113 h.x121 h.x129 h.x137 x145 h.x153 x161

theorem s170 (h : Fixed r) : r 89=false → r 133=false → r 155=false → r 135=false → r 67=false → r 141=false → r 101=false → False :=
  fun x89 x133 x155 x135 x67 x141 x101 =>
  let x123 := R fun u => s166 h x67 x89 x133 x155 x135 x141 u
  let x145 := R fun u => s169 h u x133 x155 x135 x67 x141 x89 x123
  let x95 := B fun u => h.t 95 25 rfl u h.x120 x145
  let x97 := B fun u => s158 h u x133 x155 x135 x67 x89
  let x94 := R fun u => s145 h u x135 x133 x155
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x161 := B fun u => h.t 123 19 rfl x123 h.x142 u
  let x147 := B fun u => s144 h x145 x133 x155 x135 u
  let x125 := R fun u => s155 h u x133 x155 x135 x67
  let x86 := R fun u => s147 h u x68
  let x204 := B fun u => h.t 86 59 rfl x86 x145 u
  let x84 := B fun u => s32 h x161 x155 x135 x147 x125 u x204
  let x60 := R fun u => h.l 52 8 rfl h.x52 u x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x99 := B fun u => h.t 60 39 rfl x60 u h.x138
  let x105 := B fun u => h.t 105 20 rfl u x125 x145
  let x107 := B fun u => h.t 94 13 rfl x94 u h.x120
  let x91 := R fun u => h.l 89 2 rfl x89 u h.x93 x95 x97 x99 x101 h.x103 x105 x107 h.x109 h.x111 h.x113 h.x115 h.x117
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x167 := B fun u => h.t 123 22 rfl x123 x145 u
  let x158 := R fun u => s71 h u x155 x147 x151 x123 x167
  let x24 := B fun u => h.t 24 67 rfl u x91 x158
  let x37 := B fun u => h.t 37 54 rfl u x91 x145
  let x50 := B fun u => h.t 50 44 rfl u x94 h.x138
  let x63 := B fun u => h.t 63 31 rfl u x94 x125
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x193 := B fun u => h.t 123 35 rfl x123 x158 u
  let x172 := R fun u => h.l 68 8 rfl x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 u x180
  let x206 := B fun u => h.t 138 34 rfl h.x138 x172 u
  h.l 24 13 rfl x24 x37 x50 x63 h.x76 x89 h.x102 h.x115 h.x128 x141 h.x154 x167 x180 x193 x206

set_option maxHeartbeats 800000 in
theorem s171 (h : Fixed r) : r 89=true → r 133=false → r 155=false → r 135=false → r 67=false → r 141=false → False :=
  fun x89 x133 x155 x135 x67 x141 =>
  let x94 := R fun u => s145 h u x135 x133 x155
  let x125 := R fun u => s155 h u x133 x155 x135 x67
  let x63 := B fun u => h.t 63 31 rfl u x94 x125
  let x72 := B fun u => h.t 72 17 rfl u x89 h.x106
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x84 := B fun u => h.t 84 5 rfl u x89 x94
  let x60 := R fun u => h.l 52 8 rfl h.x52 u x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x77 := B fun u => h.t 60 17 rfl x60 u x94
  let x82 := B fun u => h.t 82 12 rfl u x94 h.x106
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x97 := B fun u => s156 h x60 x94 x67 x125 u
  let x107 := B fun u => h.t 89 18 rfl x89 u x125
  let x127 := R fun u => h.l 67 5 rfl x67 x72 x77 x82 x87 h.x92 x97 h.x102 x107 h.x112 h.x117 h.x122 u h.x132 h.x137
  let x85 := B fun u => h.t 85 21 rfl u h.x106 x127
  let x151 := B fun u => h.t 89 31 rfl x89 h.x120 u
  let x86 := R fun u => s147 h u x68
  let x73 := B fun u => h.t 60 13 rfl x60 u x86
  let x78 := B fun u => h.t 78 8 rfl u x86 x94
  let x83 := B fun u => h.t 83 3 rfl u x86 x89
  let x123 := B fun u => h.t 89 17 rfl x89 h.x106 u
  let x88 := R fun u => h.l 63 5 rfl x63 x68 x73 x78 x83 u h.x93 h.x98 h.x103 h.x108 h.x113 h.x118 x123 h.x128 x133
  let x162 := B fun u => h.t 88 37 rfl x88 x125 u
  let x149 := B fun u => h.t 89 30 rfl x89 h.x119 u
  let x99 := B fun u => h.t 89 5 rfl x89 x94 u
  let x145 := B fun u => s165 h u x135 x125 x141 x123 x99
  let x147 := B fun u => h.t 125 11 rfl x125 h.x136 u
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x143 := R fun u => s123 h u x151 x149 x145 x147 x155 x144 x133 x135
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x158 := R fun u => s42 h x149 x133 x155 x135 x147 x151 x159 x145 u
  let x173 := B fun u => h.t 143 15 rfl x143 x158 u
  let x95 := B fun u => h.t 95 24 rfl u h.x119 x143
  let x167 := B fun u => h.t 119 24 rfl h.x119 x143 u
  let x69 := B fun u => h.t 69 25 rfl u x94 h.x119
  let x184 := B fun u => s56 h u x155 x147 x151 x159 x84 x158 x149 x173 x95 x167 x69
  let x195 := B fun u => h.t 89 53 rfl x89 h.x142 u
  let x180 := B fun u => h.t 60 60 rfl x60 h.x120 u
  let x172 := R fun u => h.l 68 8 rfl x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 u x180
  let x206 := B fun u => h.t 138 34 rfl h.x138 x172 u
  h.e 63 11 rfl x63 h.x74 x85 h.x96 x107 h.x118 h.x129 h.x140 x151 x162 x173 x184 x195 x206

theorem s172 (h : Fixed r) : r 141=false → r 133=false → r 155=false → r 135=false → r 67=false → False :=
  fun x141 x133 x155 x135 x67 =>
  let x89 := B fun u => s171 h u x133 x155 x135 x67 x141
  let x101 := R fun u => s170 h x89 x133 x155 x135 x67 x141 u
  let x123 := R fun u => s166 h x67 x89 x133 x155 x135 x141 u
  let x145 := R fun u => s169 h u x133 x155 x135 x67 x141 x89 x123
  h.t 101 22 rfl x101 x123 x145

set_option maxHeartbeats 800000 in
theorem s173 (h : Fixed r) : r 145=false → r 133=false → r 155=false → r 135=false → r 125=true → r 143=false → r 163=false → r 188=false → r 196=false → r 175=false → r 158=true → False :=
  fun x145 x133 x155 x135 x125 x143 x163 x188 x196 x175 x158 =>
  let x147 := B fun u => h.t 136 11 rfl h.x136 u x158
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x149 := R fun u => h.l 143 1 rfl x143 x144 x145 h.x146 x147 h.x148 u x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x127 := B fun u => h.t 127 11 rfl u h.x138 x149
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x179 := B fun u => h.t 119 30 rfl h.x119 x149 u
  let x123 := B fun u => h.t 123 13 rfl u h.x136 x149
  let x167 := B fun u => h.t 149 9 rfl x149 x158 u
  let x184 := B fun u => s46 h u x155 x135 x147 x127 x151 x159 x143 x175 x179 x123 x158 x167
  let x94 := R fun u => s145 h u x135 x133 x155
  let x190 := B fun u => h.t 94 48 rfl x94 h.x142 u
  let x192 := B fun u => h.t 106 43 rfl h.x106 x149 u
  let x171 := R fun u => h.l 123 4 rfl x123 x127 h.x131 x135 h.x139 x143 x147 x151 x155 x159 x163 x167 u x175 x179
  let x200 := B fun u => h.t 142 29 rfl h.x142 x171 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x204 := B fun u => h.t 94 55 rfl x94 x149 u
  let x172 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 u x180 x188 x196 x204
  let x202 := B fun u => h.t 142 30 rfl h.x142 x172 u
  let x206 := B fun u => h.t 136 35 rfl h.x136 x171 u
  let x208 := B fun u => h.t 136 36 rfl h.x136 x172 u
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x86 := R fun u => s147 h u x68
  let x212 := B fun u => h.t 86 63 rfl x86 x149 u
  let x194 := R fun u => h.l 184 2 rfl x184 h.x186 x188 x190 x192 u x196 h.x198 x200 x202 x204 x206 x208 h.x210 x212
  let x32 := R fun u => s20 h x194 x125 u x188 x200 x68 x158
  let x41 := B fun u => h.t 41 65 rfl u h.x106 x171
  let x63 := B fun u => h.t 63 31 rfl u x94 x125
  let x107 := B fun u => h.t 94 13 rfl x94 u h.x120
  let x162 := B fun u => h.t 136 13 rfl h.x136 x149 u
  let x173 := B fun u => h.t 125 24 rfl x125 x149 u
  let x195 := B fun u => h.t 149 23 rfl x149 x172 u
  let x85 := R fun u => h.l 41 11 rfl x41 h.x52 x63 h.x74 u h.x96 x107 h.x118 h.x129 h.x140 x151 x162 x173 x184 x195
  h.t 32 53 rfl x32 x85 h.x138

set_option maxHeartbeats 800000 in
theorem s174 (h : Fixed r) : r 67=false → r 133=false → r 155=false → r 135=false → False :=
  fun x67 x133 x155 x135 =>
  let x94 := R fun u => s145 h u x135 x133 x155
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x125 := R fun u => s155 h u x133 x155 x135 x67
  let x86 := R fun u => s147 h u x68
  let x141 := R fun u => s172 h u x133 x155 x135 x67
  let x176 := B fun u => h.t 106 35 rfl h.x106 x141 u
  let x182 := B fun u => h.t 94 44 rfl x94 h.x138 u
  let x188 := B fun u => h.t 94 47 rfl x94 x141 u
  let x158 := R fun u => h.l 104 6 rfl h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176 x182 x188
  let x14 := B fun u => h.t 14 72 rfl u x86 x158
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x143 := B fun u => h.t 141 1 rfl x141 h.x142 u
  let x163 := B fun u => h.t 119 22 rfl h.x119 x141 u
  let x175 := B fun u => s0 h u x141
  let x145 := R fun u => s173 h u x133 x155 x135 x125 x143 x163 x188 x196 x175 x158
  let x204 := B fun u => h.t 86 59 rfl x86 x145 u
  let x172 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 u x180 x188 x196 x204
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x40 := B fun u => h.t 40 66 rfl u h.x106 x172
  let x149 := B fun u => h.t 141 4 rfl x141 x145 u
  let x161 := B fun u => s164 h u x155 x94 x125 x14 x172 x150 x40 x196 x149
  let x147 := B fun u => h.t 125 11 rfl x125 h.x136 u
  let x84 := B fun u => s32 h x161 x155 x135 x147 x125 u x204
  let x60 := R fun u => h.l 52 8 rfl h.x52 u x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x77 := B fun u => h.t 60 17 rfl x60 u x94
  let x82 := B fun u => h.t 82 12 rfl u x94 h.x106
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x97 := B fun u => h.t 97 22 rfl u h.x119 x141
  let x107 := B fun u => h.t 94 13 rfl x94 u h.x120
  let x127 := B fun u => h.t 127 9 rfl u h.x136 x145
  let x72 := R fun u => h.l 67 5 rfl x67 u x77 x82 x87 h.x92 x97 h.x102 x107 h.x112 h.x117 h.x122 x127 h.x132 h.x137
  let x38 := B fun u => h.t 38 34 rfl u x72 h.x106
  let x43 := B fun u => h.t 43 51 rfl u x94 x145
  let x48 := B fun u => h.t 48 12 rfl u x60 x72
  let x53 := B fun u => h.t 53 33 rfl u x86 h.x119
  let x58 := B fun u => h.t 58 14 rfl u x72 x86
  let x63 := B fun u => h.t 63 31 rfl u x94 x125
  let x73 := B fun u => h.t 60 13 rfl x60 u x86
  let x78 := B fun u => h.t 78 8 rfl u x86 x94
  let x83 := B fun u => h.t 60 23 rfl x60 u h.x106
  let x88 := R fun u => h.l 38 5 rfl x38 x43 x48 x53 x58 x63 x68 x73 x78 x83 u h.x93 h.x98 h.x103 h.x108
  let x3 := B fun u => h.t 3 69 rfl u x72 x141
  let x25 := B fun u => h.t 25 47 rfl u x72 h.x119
  let x47 := B fun u => h.t 47 47 rfl u x94 x141
  let x69 := B fun u => h.t 69 25 rfl u x94 h.x119
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x91 := R fun u => h.l 3 11 rfl x3 x14 x25 h.x36 x47 x58 x69 x80 u h.x102 h.x113 h.x124 x135 h.x146 h.x157
  h.t 88 3 rfl x88 x91 x94

theorem s175 (h : Fixed r) : r 123=false → r 133=false → r 135=false → r 68=false → r 78=false → r 67=true → r 147=false → r 159=false → r 87=false → r 63=false → r 141=false → False :=
  fun x123 x133 x135 x68 x78 x67 x147 x159 x87 x63 x141 =>
  let x86 := R fun u => s147 h u x68
  let x105 := B fun u => h.t 67 19 rfl x67 x86 u
  let x171 := B fun u => h.t 67 52 rfl x67 h.x119 u
  let x99 := R fun u => h.l 87 6 rfl x87 h.x93 u x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 x171
  let x60 := B fun u => h.t 60 39 rfl u x99 h.x138
  let x84 := R fun u => h.l 52 8 rfl h.x52 x60 x68 h.x76 u h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x73 := B fun u => h.t 73 13 rfl u x86 x99
  let x83 := B fun u => h.t 67 16 rfl x67 u x99
  let x88 := R fun u => h.l 63 5 rfl x63 x68 x73 x78 x83 u h.x93 h.x98 h.x103 h.x108 h.x113 h.x118 x123 h.x128 x133
  h.t 84 2 rfl x84 x86 x88

theorem s176 (h : Fixed r) : r 84=true → r 155=false → r 135=false → r 82=false → r 69=false → r 86=true → r 67=true → r 125=true → r 158=true → r 161=false → r 97=false → r 89=false → r 65=false → r 77=false → r 81=false → r 71=false → False :=
  fun x84 x155 x135 x82 x69 x86 x67 x125 x158 x161 x97 x89 x65 x77 x81 x71 =>
  let x49 := B fun u => h.t 49 35 rfl u x84 h.x119
  let x85 := B fun u => h.t 84 1 rfl x84 u x86
  let x101 := B fun u => h.t 67 17 rfl x67 x84 u
  let x105 := B fun u => h.t 67 19 rfl x67 x86 u
  let x73 := R fun u => h.l 65 4 rfl x65 x69 u x77 x81 x85 x89 h.x93 x97 x101 x105 h.x109 h.x113 h.x117 h.x121
  let x60 := B fun u => h.t 60 13 rfl u x73 x86
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x147 := B fun u => h.t 136 11 rfl h.x136 u x158
  let x204 := R fun u => s32 h x161 x155 x135 x147 x125 x84 u
  let x181 := B fun u => h.t 158 23 rfl x158 u x204
  let x192 := B fun u => h.t 84 54 rfl x84 h.x138 u
  let x203 := B fun u => h.t 73 65 rfl x73 h.x138 u
  h.l 49 11 rfl x49 x60 x71 x82 h.x93 h.x104 h.x115 h.x126 h.x137 h.x148 x159 h.x170 x181 x192 x203

set_option maxHeartbeats 800000 in
theorem s177 (h : Fixed r) : r 149=false → r 133=false → r 155=false → r 135=false → r 125=true → False :=
  fun x149 x133 x155 x135 x125 =>
  let x94 := R fun u => s145 h u x135 x133 x155
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x86 := R fun u => s147 h u x68
  let x78 := B fun u => h.t 78 8 rfl u x86 x94
  let x67 := R fun u => s174 h u x133 x155 x135
  let x147 := B fun u => h.t 125 11 rfl x125 h.x136 u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x63 := B fun u => h.t 63 31 rfl u x94 x125
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x145 := B fun u => h.t 67 39 rfl x67 h.x106 u
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x143 := R fun u => s123 h u x151 x149 x145 x147 x155 x144 x133 x135
  let x141 := B fun u => h.t 141 1 rfl u h.x142 x143
  let x123 := R fun u => s175 h u x133 x135 x68 x78 x67 x147 x159 x87 x63 x141
  let x89 := B fun u => h.t 89 17 rfl u h.x106 x123
  let x95 := B fun u => h.t 95 24 rfl u h.x119 x143
  let x97 := B fun u => h.t 97 23 rfl u h.x120 x143
  let x82 := B fun u => h.t 82 12 rfl u x94 h.x106
  let x69 := B fun u => h.t 69 25 rfl u x94 h.x119
  let x158 := R fun u => s42 h x149 x133 x155 x135 x147 x151 x159 x145 u
  let x161 := B fun u => h.t 125 18 rfl x125 x143 u
  let x65 := B fun u => h.t 65 29 rfl u x94 x123
  let x173 := B fun u => h.t 67 53 rfl x67 h.x120 u
  let x167 := B fun u => h.t 119 24 rfl h.x119 x143 u
  let x77 := B fun u => s168 h u x155 x94 x125 x123 x145 x173 x167
  let x163 := B fun u => h.t 123 20 rfl x123 x143 u
  let x171 := B fun u => h.t 67 52 rfl x67 h.x119 u
  let x169 := R fun u => h.l 145 2 rfl x145 x147 x149 x151 h.x153 x155 h.x157 x159 x161 x163 h.x165 x167 u x171 x173
  let x81 := B fun u => h.t 81 44 rfl u x125 x169
  let x71 := B fun u => h.t 71 49 rfl u h.x120 x169
  let x84 := B fun u => s176 h u x155 x135 x82 x69 x86 x67 x125 x158 x161 x97 x89 x65 x77 x81 x71
  let x60 := R fun u => h.l 52 8 rfl h.x52 u x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x99 := B fun u => h.t 60 39 rfl x60 u h.x138
  let x101 := B fun u => h.t 60 41 rfl x60 u h.x142
  let x105 := B fun u => h.t 67 38 rfl x67 u x143
  let x107 := B fun u => h.t 94 13 rfl x94 u h.x120
  let x91 := R fun u => h.l 89 2 rfl x89 u h.x93 x95 x97 x99 x101 h.x103 x105 x107 h.x109 h.x111 h.x113 h.x115 h.x117
  let x150 := B fun u => h.t 136 7 rfl h.x136 x143 u
  let x160 := B fun u => h.t 86 37 rfl x86 x123 u
  let x180 := B fun u => h.t 106 37 rfl h.x106 x143 u
  let x172 := R fun u => h.l 68 8 rfl x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 u x180
  let x175 := B fun u => h.t 169 3 rfl x169 x172 u
  let x190 := B fun u => h.t 94 48 rfl x94 h.x142 u
  let x195 := B fun u => h.t 143 26 rfl x143 x169 u
  let x200 := B fun u => h.t 86 57 rfl x86 x143 u
  let x205 := B fun u => h.t 67 69 rfl x67 h.x136 u
  let x215 := B fun u => h.t 123 46 rfl x123 x169 u
  let x185 := R fun u => h.l 145 5 rfl x145 x150 x155 x160 h.x165 h.x170 x175 x180 u x190 x195 x200 x205 h.x210 x215
  h.t 91 47 rfl x91 h.x138 x185

theorem s178 (h : Fixed r) : r 125=true → r 133=false → r 155=false → r 135=false → False :=
  fun x125 x133 x155 x135 =>
  let x67 := R fun u => s174 h u x133 x155 x135
  let x145 := B fun u => h.t 67 39 rfl x67 h.x106 u
  let x149 := R fun u => s177 h u x133 x155 x135 x125
  let x123 := B fun u => h.t 123 13 rfl u h.x136 x149
  let x94 := R fun u => s145 h u x135 x133 x155
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x86 := R fun u => s147 h u x68
  let x78 := B fun u => h.t 78 8 rfl u x86 x94
  let x147 := B fun u => h.t 125 11 rfl x125 h.x136 u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x63 := B fun u => h.t 63 43 rfl u h.x106 x149
  let x141 := R fun u => s175 h x123 x133 x135 x68 x78 x67 x147 x159 x87 x63 u
  let x143 := B fun u => h.t 141 1 rfl x141 h.x142 u
  let x163 := B fun u => h.t 119 22 rfl h.x119 x141 u
  let x188 := B fun u => h.t 94 47 rfl x94 x141 u
  let x196 := B fun u => h.t 86 55 rfl x86 x141 u
  let x175 := B fun u => s0 h u x141
  let x158 := B fun u => s173 h x145 x133 x155 x135 x125 x143 x163 x188 x196 x175 u
  let x176 := B fun u => h.t 106 35 rfl h.x106 x141 u
  let x182 := B fun u => h.t 94 44 rfl x94 h.x138 u
  h.l 104 6 rfl h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 x176 x182 x188

theorem s179 (h : Fixed r) : r 176=true → r 133=false → r 69=false → r 90=false → r 105=false → r 145=false → r 125=false → r 149=false → r 97=false → r 160=false → False :=
  fun x176 x133 x69 x90 x105 x145 x125 x149 x97 x160 =>
  let x62 := B fun u => h.t 62 57 rfl u h.x119 x176
  let x83 := R fun u => h.l 62 7 rfl x62 x69 h.x76 u x90 x97 h.x104 h.x111 h.x118 x125 h.x132 h.x139 h.x146 h.x153 x160
  let x141 := B fun u => h.t 106 35 rfl h.x106 u x176
  let x101 := R fun u => h.l 101 4 rfl u x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157
  h.t 83 18 rfl x83 x101 h.x119

theorem s180 (h : Fixed r) : r 141=false → r 133=false → r 94=true → r 105=false → r 40=false → r 145=false → r 14=false → r 125=false → r 149=false → r 196=false → False :=
  fun x141 x133 x94 x105 x40 x145 x14 x125 x149 x196 =>
  let x161 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157 u h.x165
  let x27 := B fun u => h.t 27 67 rfl u x94 x161
  let x101 := R fun u => h.l 101 4 rfl u x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157
  let x66 := B fun u => h.t 66 35 rfl u x101 h.x136
  let x79 := B fun u => h.t 79 41 rfl u h.x120 x161
  let x144 := B fun u => h.t 94 25 rfl x94 h.x119 u
  let x183 := B fun u => h.t 101 41 rfl x101 h.x142 u
  let x53 := R fun u => h.l 14 13 rfl x14 x27 x40 u x66 x79 h.x92 x105 h.x118 h.x131 x144 h.x157 h.x170 x183 x196
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x86 := R fun u => s147 h u x68
  h.t 53 33 rfl x53 x86 h.x119

set_option maxHeartbeats 800000 in
theorem s181 (h : Fixed r) : r 135=false → r 155=false → r 133=false → False :=
  fun x135 x155 x133 =>
  let x94 := R fun u => s145 h u x135 x133 x155
  let x67 := R fun u => s174 h u x133 x155 x135
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x86 := R fun u => s147 h u x68
  let x105 := B fun u => h.t 67 19 rfl x67 x86 u
  let x40 := B fun u => h.t 40 27 rfl u x67 x94
  let x145 := B fun u => h.t 67 39 rfl x67 h.x106 u
  let x14 := B fun u => h.t 14 53 rfl u x67 h.x120
  let x125 := B fun u => s178 h u x133 x155 x135
  let x149 := B fun u => s141 h x125 x133 x135 u
  let x69 := B fun u => h.t 69 25 rfl u x94 h.x119
  let x90 := B fun u => h.t 86 4 rfl x86 u x94
  let x123 := B fun u => s151 h x145 x133 x155 x94 x125 x149 u
  let x127 := R fun u => h.l 121 1 rfl h.x121 h.x122 x123 h.x124 x125 h.x126 u h.x128 h.x129 h.x130 h.x131 h.x132 x133 h.x134 x135
  let x97 := B fun u => h.t 67 30 rfl x67 u x127
  let x160 := B fun u => h.t 94 33 rfl x94 x127 u
  let x176 := B fun u => s179 h u x133 x69 x90 x105 x145 x125 x149 x97 x160
  let x182 := B fun u => h.t 94 44 rfl x94 h.x138 u
  let x158 := R fun u => h.l 98 6 rfl h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176 x182
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x141 := R fun u => s180 h u x133 x94 x105 x40 x145 x14 x125 x149 x196
  let x143 := B fun u => h.t 141 1 rfl x141 h.x142 u
  let x147 := B fun u => h.t 136 11 rfl h.x136 u x158
  let x144 := B fun u => h.t 94 25 rfl x94 h.x119 u
  let x151 := R fun u => s123 h x143 u x149 x145 x147 x155 x144 x133 x135
  let x71 := B fun u => h.t 71 35 rfl u h.x106 x141
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x89 := B fun u => h.t 89 31 rfl u h.x120 x151
  let x107 := B fun u => h.t 94 13 rfl x94 u h.x120
  let x161 := B fun u => h.t 141 10 rfl x141 x151 u
  let x188 := B fun u => h.t 94 47 rfl x94 x141 u
  let x197 := B fun u => h.t 119 39 rfl h.x119 x158 u
  let x179 := R fun u => h.l 71 9 rfl x71 x80 x89 h.x98 x107 h.x116 x125 h.x134 x143 h.x152 x161 h.x170 u x188 x197
  let x99 := B fun u => h.t 99 21 rfl u h.x120 x141
  let x162 := B fun u => h.t 120 21 rfl h.x120 x141 u
  let x171 := B fun u => h.t 67 52 rfl x67 h.x119 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x189 := B fun u => h.t 127 31 rfl x127 x158 u
  let x216 := B fun u => h.t 86 65 rfl x86 x151 u
  let x207 := R fun u => h.l 90 9 rfl x90 x99 h.x108 h.x117 h.x126 x135 x144 h.x153 x162 x171 x180 x189 h.x198 u x216
  h.t 151 28 rfl x151 x179 x207

theorem s182 (h : Fixed r) : r 94=true → r 135=true → r 101=true → r 123=false → r 97=false → False :=
  fun x94 x135 x101 x123 x97 =>
  let x53 := B fun u => h.t 53 41 rfl u x94 x135
  let x60 := B fun u => h.t 60 41 rfl u x101 h.x142
  let x67 := B fun u => h.t 67 34 rfl u x101 x135
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x84 := R fun u => h.l 52 8 rfl h.x52 x60 x68 h.x76 u h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x86 := R fun u => s147 h u x68
  let x88 := B fun u => h.t 84 2 rfl x84 x86 u
  let x95 := B fun u => h.t 84 11 rfl x84 u h.x106
  let x144 := B fun u => h.t 94 25 rfl x94 h.x119 u
  let x151 := B fun u => h.t 119 16 rfl h.x119 x135 u
  let x81 := R fun u => h.l 53 7 rfl x53 x60 x67 h.x74 u x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151
  let x77 := B fun u => h.t 77 29 rfl u h.x106 x135
  let x82 := B fun u => h.t 82 12 rfl u x94 h.x106
  let x87 := B fun u => h.t 87 7 rfl u x94 x101
  let x107 := B fun u => h.t 94 13 rfl x94 u h.x120
  let x127 := B fun u => h.t 119 8 rfl h.x119 u x135
  let x72 := R fun u => h.l 67 5 rfl x67 u x77 x82 x87 h.x92 x97 h.x102 x107 h.x112 h.x117 h.x122 x127 h.x132 h.x137
  let x38 := B fun u => h.t 38 34 rfl u x72 h.x106
  let x49 := B fun u => h.t 49 35 rfl u x84 h.x119
  let x71 := B fun u => h.t 71 15 rfl u x86 x101
  let x176 := B fun u => h.t 94 41 rfl x94 x135 u
  let x182 := B fun u => h.t 94 44 rfl x94 h.x138 u
  let x158 := R fun u => h.l 98 6 rfl h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176 x182
  let x181 := B fun u => h.t 135 23 rfl x135 x158 u
  let x192 := B fun u => h.t 84 54 rfl x84 h.x138 u
  let x159 := R fun u => h.l 38 11 rfl x38 x49 x60 x71 x82 h.x93 h.x104 h.x115 h.x126 h.x137 h.x148 u h.x170 x181 x192
  h.t 81 39 rfl x81 h.x120 x159

set_option maxHeartbeats 800000 in
theorem s183 (h : Fixed r) : r 84=true → r 133=false → r 155=false → r 145=false → r 161=true → r 101=true → r 97=false → r 86=true → False :=
  fun x84 x133 x155 x145 x161 x101 x97 x86 =>
  let x53 := B fun u => h.t 53 33 rfl u x86 h.x119
  let x60 := B fun u => h.t 60 41 rfl u x101 h.x142
  let x67 := B fun u => h.t 67 17 rfl u x84 x101
  let x88 := B fun u => h.t 84 2 rfl x84 x86 u
  let x95 := B fun u => h.t 84 11 rfl x84 u h.x106
  let x123 := B fun u => h.t 123 19 rfl u h.x142 x161
  let x49 := B fun u => h.t 49 35 rfl u x84 h.x119
  let x85 := B fun u => h.t 84 1 rfl x84 u x86
  let x135 := R fun u => s181 h u x155 x133
  let x94 := B fun u => s182 h u x135 x101 x123 x97
  let x175 := B fun u => h.t 101 37 rfl x101 h.x138 u
  let x58 := R fun u => h.l 49 9 rfl x49 u x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175
  let x144 := B fun u => h.t 58 43 rfl x58 x101 u
  let x151 := B fun u => h.t 119 16 rfl h.x119 x135 u
  let x81 := R fun u => h.l 53 7 rfl x53 x60 x67 h.x74 u x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151
  let x1 := B fun u => h.t 1 80 rfl u x81 x161
  let x184 := B fun u => h.t 138 23 rfl h.x138 x161 u
  let x202 := B fun u => h.t 120 41 rfl h.x120 x161 u
  let x193 := R fun u => h.l 76 9 rfl h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184 u x202
  let x147 := B fun u => h.t 101 46 rfl x101 u x193
  let x149 := B fun u => h.t 135 7 rfl x135 h.x142 u
  let x150 := B fun u => h.t 120 15 rfl h.x120 x135 u
  let x158 := R fun u => h.l 144 1 rfl x144 x145 h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 u
  let x14 := B fun u => h.t 14 72 rfl u x86 x158
  let x27 := B fun u => h.t 27 54 rfl u x81 x135
  let x79 := B fun u => h.t 79 41 rfl u h.x120 x161
  let x91 := B fun u => h.t 91 51 rfl u h.x142 x193
  let x127 := B fun u => h.t 119 8 rfl h.x119 u x135
  let x73 := R fun u => h.l 73 6 rfl u x79 x85 x91 x97 h.x103 h.x109 h.x115 h.x121 x127 x133 h.x139 x145 x151 h.x157
  let x40 := B fun u => h.t 40 33 rfl u x73 h.x106
  let x66 := B fun u => h.t 66 20 rfl u x86 h.x106
  let x105 := B fun u => h.t 105 15 rfl u h.x120 x135
  let x183 := B fun u => h.t 101 41 rfl x101 h.x142 u
  h.l 1 13 rfl x1 x14 x27 x40 x53 x66 x79 h.x92 x105 h.x118 h.x131 x144 h.x157 h.x170 x183

theorem s184 (h : Fixed r) : r 84=false → r 133=false → r 155=false → r 145=false → r 180=false → r 187=false → r 169=false → r 175=false → r 60=false → False :=
  fun x84 x133 x155 x145 x180 x187 x169 x175 x60 =>
  let x135 := R fun u => s181 h u x155 x133
  let x68 := R fun u => h.l 52 8 rfl h.x52 x60 u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x144 := B fun u => h.t 68 38 rfl x68 h.x106 u
  let x172 := B fun u => h.t 68 52 rfl x68 h.x120 u
  let x188 := R fun u => h.l 76 8 rfl h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u
  let x147 := B fun u => h.t 106 41 rfl h.x106 u x188
  let x149 := B fun u => h.t 135 7 rfl x135 h.x142 u
  let x150 := B fun u => h.t 120 15 rfl h.x120 x135 u
  let x151 := B fun u => h.t 119 16 rfl h.x119 x135 u
  let x158 := R fun u => h.l 144 1 rfl x144 x145 h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 u
  let x127 := B fun u => h.t 119 8 rfl h.x119 u x135
  let x163 := B fun u => h.t 138 25 rfl h.x138 u x188
  let x181 := R fun u => h.l 103 6 rfl h.x103 h.x109 h.x115 h.x121 x127 x133 h.x139 x145 x151 h.x157 x163 x169 x175 u x187
  h.t 135 23 rfl x135 x158 x181

theorem s185 (h : Fixed r) : r 158=true → r 133=false → r 135=true → r 145=false → r 161=true → r 101=true → r 49=false → r 188=false → r 192=false → False :=
  fun x158 x133 x135 x145 x161 x101 x49 x188 x192 =>
  let x60 := B fun u => h.t 60 41 rfl u x101 h.x142
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x127 := B fun u => h.t 119 8 rfl h.x119 u x135
  let x151 := B fun u => h.t 119 16 rfl h.x119 x135 u
  let x169 := B fun u => h.t 101 34 rfl x101 x135 u
  let x175 := B fun u => h.t 101 37 rfl x101 h.x138 u
  let x181 := B fun u => h.t 135 23 rfl x135 x158 u
  let x187 := B fun u => h.t 135 26 rfl x135 x161 u
  let x163 := R fun u => h.l 103 6 rfl h.x103 h.x109 h.x115 h.x121 x127 x133 h.x139 x145 x151 h.x157 u x169 x175 x181 x187
  let x159 := B fun u => h.t 159 2 rfl u x161 x163
  let x203 := B fun u => h.t 119 42 rfl h.x119 x161 u
  let x71 := R fun u => h.l 49 11 rfl x49 x60 u x82 h.x93 h.x104 h.x115 h.x126 h.x137 h.x148 x159 h.x170 x181 x192 x203
  let x86 := B fun u => h.t 71 15 rfl x71 u x101
  let x68 := R fun u => s147 h x86 u
  let x172 := B fun u => h.t 68 52 rfl x68 h.x120 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x204 := B fun u => h.t 68 68 rfl x68 h.x136 u
  h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 x188 x196 x204

theorem s186 (h : Fixed r) : r 145=false → r 133=false → r 155=false → r 125=false → False :=
  fun x145 x133 x155 x125 =>
  let x135 := R fun u => s181 h u x155 x133
  let x105 := B fun u => h.t 105 15 rfl u h.x120 x135
  let x141 := B fun u => h.t 135 3 rfl x135 h.x138 u
  let x149 := B fun u => h.t 135 7 rfl x135 h.x142 u
  let x101 := R fun u => h.l 101 4 rfl u x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157
  let x67 := B fun u => h.t 67 34 rfl u x101 x135
  let x161 := R fun u => h.l 105 4 rfl x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157 u
  let x180 := B fun u => h.t 142 19 rfl h.x142 x161 u
  let x187 := B fun u => h.t 135 26 rfl x135 x161 u
  let x169 := B fun u => h.t 101 34 rfl x101 x135 u
  let x175 := B fun u => h.t 101 37 rfl x101 h.x138 u
  let x60 := B fun u => h.t 60 41 rfl u x101 h.x142
  let x84 := R fun u => s184 h u x133 x155 x145 x180 x187 x169 x175 x60
  let x49 := B fun u => h.t 49 35 rfl u x84 h.x119
  let x188 := B fun u => h.t 84 52 rfl x84 h.x136 u
  let x192 := B fun u => h.t 84 54 rfl x84 h.x138 u
  let x158 := B fun u => s185 h u x133 x135 x145 x161 x101 x49 x188 x192
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x85 := B fun u => h.t 84 1 rfl x84 u x86
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x94 := B fun u => h.t 94 41 rfl u x135 x176
  let x184 := B fun u => h.t 138 23 rfl h.x138 x161 u
  let x58 := R fun u => h.l 58 9 rfl u x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184
  let x97 := R fun u => s183 h x84 x133 x155 x145 x161 x101 u x86
  h.t 58 39 rfl x58 x97 h.x136

theorem s187 (h : Fixed r) : r 84=true → r 151=false → r 77=false → r 145=true → r 158=false → r 37=false → r 94=false → r 101=true → False :=
  fun x84 x151 x77 x145 x158 x37 x94 x101 =>
  let x32 := B fun u => h.t 32 52 rfl u x84 h.x136
  let x67 := B fun u => h.t 67 39 rfl u h.x106 x145
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x88 := B fun u => h.t 84 2 rfl x84 x86 u
  let x95 := B fun u => h.t 84 11 rfl x84 u h.x106
  let x123 := B fun u => h.t 101 22 rfl x101 u x145
  let x85 := B fun u => h.t 84 1 rfl x84 u x86
  let x175 := B fun u => h.t 101 37 rfl x101 h.x138 u
  let x184 := B fun u => h.t 106 39 rfl h.x106 x145 u
  let x58 := R fun u => h.l 58 9 rfl u x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184
  let x144 := B fun u => h.t 58 43 rfl x58 x101 u
  let x81 := R fun u => h.l 67 7 rfl x67 h.x74 u x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151 x158 h.x165
  let x42 := B fun u => h.t 42 39 rfl u x81 h.x120
  let x193 := R fun u => h.l 67 9 rfl x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184 u
  let x47 := B fun u => h.t 47 73 rfl u h.x120 x193
  let x57 := B fun u => h.t 57 44 rfl u x101 x145
  let x62 := B fun u => h.t 62 22 rfl u x84 h.x106
  let x72 := B fun u => h.t 58 14 rfl x58 u x86
  let x82 := B fun u => h.t 82 19 rfl u x101 h.x120
  let x87 := B fun u => h.t 81 3 rfl x81 x84 u
  let x97 := B fun u => h.t 97 48 rfl u x145 x193
  h.l 32 5 rfl x32 x37 x42 x47 h.x52 x57 x62 x67 x72 x77 x82 x87 h.x92 x97 h.x102

theorem s188 (h : Fixed r) : r 168=true → r 149=false → r 150=false → r 151=false → r 184=false → r 158=false → r 204=false → r 94=false → r 84=false → False :=
  fun x168 x149 x150 x151 x184 x158 x204 x94 x84 =>
  let x155 := B fun u => h.t 142 13 rfl h.x142 u x168
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x159 := B fun u => h.t 142 17 rfl h.x142 u x176
  let x160 := B fun u => h.t 160 8 rfl u x168 x176
  let x147 := R fun u => h.l 146 1 rfl h.x146 u h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159 x160
  let x64 := B fun u => h.t 64 56 rfl u h.x120 x176
  let x144 := B fun u => h.t 120 24 rfl h.x120 u x168
  let x194 := B fun u => h.t 142 26 rfl h.x142 x168 u
  let x174 := R fun u => h.l 64 10 rfl x64 h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 u x184 x194 x204
  h.t 120 27 rfl h.x120 x147 x174

theorem s189 (h : Fixed r) : r 147=true → r 155=false → r 149=false → r 145=true → r 84=false → r 172=false → False :=
  fun x147 x155 x149 x145 x84 x172 =>
  let x125 := B fun u => h.t 125 11 rfl u h.x136 x147
  let x143 := B fun u => h.t 143 2 rfl u x145 x147
  let x158 := B fun u => h.t 136 11 rfl h.x136 x147 u
  let x161 := R fun u => h.l 122 3 rfl h.x122 x125 h.x128 h.x131 h.x134 h.x137 h.x140 x143 h.x146 x149 h.x152 x155 x158 u h.x164
  let x188 := B fun u => h.t 106 41 rfl h.x106 x147 u
  let x180 := R fun u => h.l 76 8 rfl h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 u x188
  h.t 142 19 rfl h.x142 x161 x180

theorem s190 (h : Fixed r) : r 161=true → r 141=false → r 105=false → r 150=false → r 145=true → r 204=false → r 159=false → r 214=false → r 60=false → r 71=false → r 82=false → r 84=false → r 168=false → r 192=false → r 78=false → False :=
  fun x161 x141 x105 x150 x145 x204 x159 x214 x60 x71 x82 x84 x168 x192 x78 =>
  let x203 := B fun u => h.t 119 42 rfl h.x119 x161 u
  let x181 := R fun u => h.l 60 11 rfl x60 x71 x82 h.x93 h.x104 h.x115 h.x126 h.x137 h.x148 x159 h.x170 u x192 x203 x214
  let x68 := R fun u => h.l 52 8 rfl h.x52 x60 u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x172 := B fun u => h.t 68 52 rfl x68 h.x120 u
  let x180 := B fun u => h.t 142 19 rfl h.x142 x161 u
  let x188 := R fun u => h.l 76 8 rfl h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u
  let x87 := B fun u => h.t 68 19 rfl x68 u h.x106
  let x123 := B fun u => h.t 123 19 rfl u h.x142 x161
  let x177 := B fun u => h.t 145 16 rfl x145 x161 u
  let x195 := R fun u => h.l 78 9 rfl x78 x87 h.x96 x105 h.x114 x123 h.x132 x141 x150 x159 x168 x177 h.x186 u x204
  h.t 181 7 rfl x181 x188 x195

theorem s191 (h : Fixed r) : r 101=true → r 155=false → r 141=false → r 149=false → r 105=false → r 150=false → r 151=false → r 77=false → r 125=false → r 145=true → r 158=false → r 37=false → r 94=false → False :=
  fun x101 x155 x141 x149 x105 x150 x151 x77 x125 x145 x158 x37 x94 =>
  let x60 := B fun u => h.t 60 41 rfl u x101 h.x142
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x204 := B fun u => h.t 86 59 rfl x86 x145 u
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x159 := B fun u => h.t 142 17 rfl h.x142 u x176
  let x214 := B fun u => h.t 138 38 rfl h.x138 x176 u
  let x71 := B fun u => h.t 71 15 rfl u x86 x101
  let x82 := B fun u => h.t 82 19 rfl u x101 h.x120
  let x84 := B fun u => s187 h u x151 x77 x145 x158 x37 x94 x101
  let x184 := B fun u => h.t 106 39 rfl h.x106 x145 u
  let x168 := B fun u => s188 h u x149 x150 x151 x184 x158 x204 x94 x84
  let x68 := R fun u => h.l 52 8 rfl h.x52 x60 u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x172 := B fun u => h.t 68 52 rfl x68 h.x120 u
  let x147 := B fun u => s189 h u x155 x149 x145 x84 x172
  let x160 := R fun u => h.l 146 1 rfl h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159 u
  let x192 := B fun u => h.t 160 16 rfl x160 x176 u
  let x78 := B fun u => h.t 78 41 rfl u h.x119 x160
  let x161 := B fun u => s190 h u x141 x105 x150 x145 x204 x159 x214 x60 x71 x82 x84 x168 x192 x78
  let x143 := R fun u => h.l 122 3 rfl h.x122 x125 h.x128 h.x131 h.x134 h.x137 h.x140 u h.x146 x149 h.x152 x155 x158 x161 h.x164
  let x69 := B fun u => h.t 69 37 rfl u h.x106 x143
  let x87 := B fun u => h.t 68 19 rfl x68 u h.x106
  let x123 := B fun u => h.t 101 22 rfl x101 u x145
  let x177 := B fun u => h.t 143 17 rfl x143 x160 u
  h.l 60 9 rfl x60 x69 x78 x87 h.x96 x105 h.x114 x123 h.x132 x141 x150 x159 x168 x177 h.x186

theorem s192 (h : Fixed r) : r 60=false → r 141=false → r 105=false → r 150=false → r 159=false → r 84=false → r 168=false → r 69=false → r 123=false → r 177=false → r 78=false → False :=
  fun x60 x141 x105 x150 x159 x84 x168 x69 x123 x177 x78 =>
  let x68 := R fun u => h.l 52 8 rfl h.x52 x60 u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x87 := R fun u => h.l 60 9 rfl x60 x69 x78 u h.x96 x105 h.x114 x123 h.x132 x141 x150 x159 x168 x177 h.x186
  h.t 68 19 rfl x68 x87 h.x106

theorem s193 (h : Fixed r) : r 143=true → r 155=false → r 149=false → r 105=false → r 151=false → r 125=false → r 145=true → r 158=false → r 94=false → r 101=false → r 84=false → False :=
  fun x143 x155 x149 x105 x151 x125 x145 x158 x94 x101 x84 =>
  let x147 := B fun u => h.t 143 2 rfl x143 x145 u
  let x150 := B fun u => h.t 136 7 rfl h.x136 x143 u
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x159 := B fun u => h.t 142 17 rfl h.x142 u x176
  let x160 := R fun u => h.l 146 1 rfl h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159 u
  let x78 := B fun u => h.t 78 41 rfl u h.x119 x160
  let x62 := B fun u => h.t 62 57 rfl u h.x119 x176
  let x69 := B fun u => h.t 69 37 rfl u h.x106 x143
  let x141 := B fun u => h.t 141 1 rfl u h.x142 x143
  let x184 := B fun u => h.t 106 39 rfl h.x106 x145 u
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x204 := B fun u => h.t 86 59 rfl x86 x145 u
  let x168 := B fun u => s188 h u x149 x150 x151 x184 x158 x204 x94 x84
  let x167 := B fun u => h.t 119 24 rfl h.x119 x143 u
  let x123 := B fun u => s71 h x158 x155 x147 x151 u x167
  let x177 := B fun u => h.t 143 17 rfl x143 x160 u
  let x60 := R fun u => s192 h u x141 x105 x150 x159 x84 x168 x69 x123 x177 x78
  let x83 := B fun u => h.t 60 23 rfl x60 u h.x106
  let x90 := B fun u => h.t 60 30 rfl x60 u h.x120
  let x97 := B fun u => h.t 97 23 rfl u h.x120 x143
  let x55 := R fun u => h.l 55 7 rfl u x62 x69 h.x76 x83 x90 x97 h.x104 h.x111 h.x118 x125 h.x132 h.x139 h.x146 h.x153
  let x87 := B fun u => h.t 55 32 rfl x55 u h.x119
  let x95 := B fun u => h.t 95 24 rfl u h.x119 x143
  let x99 := B fun u => h.t 60 39 rfl x60 u h.x138
  let x91 := R fun u => s1 h u x95 x94 x97 x99 x101
  let x195 := B fun u => h.t 91 52 rfl x91 x143 u
  h.l 78 9 rfl x78 x87 h.x96 x105 h.x114 x123 h.x132 x141 x150 x159 x168 x177 h.x186 x195 x204

theorem s194 (h : Fixed r) : r 78=false → r 135=true → r 204=false → r 159=false → r 84=false → r 168=false → r 177=false → r 123=false → r 90=false → r 99=false → r 87=false → False :=
  fun x78 x135 x204 x159 x84 x168 x177 x123 x90 x99 x87 =>
  let x105 := B fun u => h.t 105 15 rfl u h.x120 x135
  let x141 := B fun u => h.t 135 3 rfl x135 h.x138 u
  let x150 := B fun u => h.t 120 15 rfl h.x120 x135 u
  let x195 := R fun u => h.l 78 9 rfl x78 x87 h.x96 x105 h.x114 x123 h.x132 x141 x150 x159 x168 x177 h.x186 u x204
  let x75 := B fun u => h.t 75 60 rfl u x135 x195
  let x81 := R fun u => h.l 75 3 rfl x75 x78 u x84 x87 x90 h.x93 h.x96 x99 h.x102 x105 h.x108 h.x111 h.x114 h.x117
  h.t 81 57 rfl x81 h.x138 x195

theorem s195 (h : Fixed r) : r 78=true → r 155=false → r 135=true → r 125=false → r 145=true → r 158=false → r 60=true → False :=
  fun x78 x155 x135 x125 x145 x158 x60 =>
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x62 := B fun u => h.t 62 57 rfl u h.x119 x176
  let x69 := B fun u => h.t 60 9 rfl x60 u x78
  let x83 := B fun u => h.t 60 23 rfl x60 u h.x106
  let x90 := B fun u => h.t 60 30 rfl x60 u h.x120
  let x160 := B fun u => h.t 78 41 rfl x78 h.x119 u
  let x97 := R fun u => h.l 62 7 rfl x62 x69 h.x76 x83 x90 u h.x104 h.x111 h.x118 x125 h.x132 h.x139 h.x146 h.x153 x160
  let x23 := B fun u => h.t 23 37 rfl u x60 x97
  let x49 := B fun u => h.t 49 48 rfl u x97 x145
  let x75 := B fun u => h.t 75 22 rfl u x97 h.x119
  let x88 := B fun u => h.t 88 9 rfl u x97 h.x106
  let x101 := B fun u => h.t 60 41 rfl x60 u h.x142
  let x127 := B fun u => h.t 119 8 rfl h.x119 u x135
  let x179 := B fun u => h.t 97 41 rfl x97 h.x138 u
  let x192 := B fun u => h.t 78 57 rfl x78 x135 u
  let x149 := B fun u => h.t 135 7 rfl x135 h.x142 u
  let x150 := B fun u => h.t 120 15 rfl h.x120 x135 u
  let x151 := B fun u => h.t 119 16 rfl h.x119 x135 u
  let x159 := B fun u => h.t 142 17 rfl h.x142 u x176
  let x147 := R fun u => h.l 146 1 rfl h.x146 u h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159 x160
  let x205 := B fun u => h.t 147 29 rfl x147 x176 u
  h.l 23 13 rfl x23 h.x36 x49 x62 x75 x88 x101 h.x114 x127 h.x140 h.x153 h.x166 x179 x192 x205

set_option maxHeartbeats 800000 in
theorem s196 (h : Fixed r) : r 60=true → r 133=false → r 155=false → r 125=false → r 158=false → r 84=false → False :=
  fun x60 x133 x155 x125 x158 x84 =>
  let x135 := R fun u => s181 h u x155 x133
  let x145 := R fun u => s186 h u x133 x155 x125
  let x78 := B fun u => s195 h u x155 x135 x125 x145 x158 x60
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x204 := B fun u => h.t 86 59 rfl x86 x145 u
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x159 := B fun u => h.t 142 17 rfl h.x142 u x176
  let x149 := B fun u => h.t 135 7 rfl x135 h.x142 u
  let x150 := B fun u => h.t 120 15 rfl h.x120 x135 u
  let x151 := B fun u => h.t 119 16 rfl h.x119 x135 u
  let x184 := B fun u => h.t 86 49 rfl x86 x135 u
  let x94 := B fun u => h.t 94 41 rfl u x135 x176
  let x168 := B fun u => s188 h u x149 x150 x151 x184 x158 x204 x94 x84
  let x105 := B fun u => h.t 105 15 rfl u h.x120 x135
  let x101 := B fun u => h.t 60 41 rfl x60 u h.x142
  let x143 := B fun u => s193 h u x155 x149 x105 x151 x125 x145 x158 x94 x101 x84
  let x161 := R fun u => h.l 122 3 rfl h.x122 x125 h.x128 h.x131 h.x134 h.x137 h.x140 x143 h.x146 x149 h.x152 x155 x158 u h.x164
  let x177 := B fun u => h.t 145 16 rfl x145 x161 u
  let x123 := B fun u => h.t 123 19 rfl u h.x142 x161
  let x90 := B fun u => h.t 60 30 rfl x60 u h.x120
  let x99 := B fun u => h.t 60 39 rfl x60 u h.x138
  let x87 := R fun u => s194 h x78 x135 x204 x159 x84 x168 x177 x123 x90 x99 u
  let x68 := B fun u => h.t 68 19 rfl u x87 h.x106
  let x73 := B fun u => h.t 60 13 rfl x60 u x86
  let x83 := B fun u => h.t 60 23 rfl x60 u h.x106
  let x88 := B fun u => h.t 86 1 rfl x86 x87 u
  let x63 := R fun u => h.l 63 5 rfl u x68 x73 x78 x83 x88 h.x93 h.x98 h.x103 h.x108 h.x113 h.x118 x123 h.x128 x133
  let x91 := B fun u => h.t 63 28 rfl x63 u h.x119
  let x95 := B fun u => h.t 95 25 rfl u h.x120 x145
  let x97 := R fun u => s1 h x91 x95 x94 u x99 x101
  let x85 := B fun u => h.t 85 1 rfl u x86 x87
  let x175 := B fun u => h.t 63 56 rfl x63 h.x119 u
  let x202 := B fun u => h.t 120 41 rfl h.x120 x161 u
  let x193 := R fun u => h.l 76 9 rfl h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184 u x202
  h.t 97 48 rfl x97 x145 x193

set_option maxHeartbeats 800000 in
theorem s197 (h : Fixed r) : r 84=false → r 133=false → r 155=false → r 125=false → r 158=false → False :=
  fun x84 x133 x155 x125 x158 =>
  let x135 := R fun u => s181 h u x155 x133
  let x149 := B fun u => h.t 135 7 rfl x135 h.x142 u
  let x145 := R fun u => s186 h u x133 x155 x125
  let x60 := B fun u => s196 h u x133 x155 x125 x158 x84
  let x68 := R fun u => h.l 52 8 rfl h.x52 x60 u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x172 := B fun u => h.t 68 52 rfl x68 h.x120 u
  let x147 := B fun u => s189 h u x155 x149 x145 x84 x172
  let x150 := B fun u => h.t 120 15 rfl h.x120 x135 u
  let x151 := B fun u => h.t 119 16 rfl h.x119 x135 u
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x159 := B fun u => h.t 142 17 rfl h.x142 u x176
  let x160 := R fun u => h.l 146 1 rfl h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159 u
  let x78 := B fun u => h.t 78 41 rfl u h.x119 x160
  let x87 := B fun u => h.t 68 19 rfl x68 u h.x106
  let x105 := B fun u => h.t 68 37 rfl x68 u h.x142
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x123 := B fun u => h.t 86 37 rfl x86 u x160
  let x141 := B fun u => h.t 106 35 rfl h.x106 u x176
  let x184 := B fun u => h.t 86 49 rfl x86 x135 u
  let x204 := B fun u => h.t 86 59 rfl x86 x145 u
  let x94 := B fun u => h.t 94 41 rfl u x135 x176
  let x168 := B fun u => s188 h u x149 x150 x151 x184 x158 x204 x94 x84
  let x77 := B fun u => h.t 68 9 rfl x68 u x86
  let x37 := B fun u => h.t 37 49 rfl u x86 x135
  let x101 := B fun u => s191 h u x155 x141 x149 x105 x150 x151 x77 x125 x145 x158 x37 x94
  let x143 := B fun u => s193 h u x155 x149 x105 x151 x125 x145 x158 x94 x101 x84
  let x161 := R fun u => h.l 122 3 rfl h.x122 x125 h.x128 h.x131 h.x134 h.x137 h.x140 x143 h.x146 x149 h.x152 x155 x158 u h.x164
  let x177 := B fun u => h.t 145 16 rfl x145 x161 u
  let x195 := R fun u => h.l 78 9 rfl x78 x87 h.x96 x105 h.x114 x123 h.x132 x141 x150 x159 x168 x177 h.x186 u x204
  let x81 := B fun u => h.t 81 57 rfl u h.x138 x195
  let x180 := B fun u => h.t 142 19 rfl h.x142 x161 u
  let x188 := R fun u => h.l 76 8 rfl h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u
  let x88 := B fun u => h.t 88 50 rfl u h.x138 x188
  let x95 := B fun u => h.t 95 25 rfl u h.x120 x145
  let x144 := B fun u => h.t 68 38 rfl x68 h.x106 u
  h.l 74 7 rfl h.x74 x81 x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151 x158 h.x165 x172

theorem s198 (h : Fixed r) : r 97=true → r 67=false → r 184=false → r 94=false → r 85=false → False :=
  fun x97 x67 x184 x94 x85 =>
  let x58 := B fun u => h.t 58 39 rfl u x97 h.x136
  let x175 := B fun u => h.t 97 39 rfl x97 h.x136 u
  h.l 58 9 rfl x58 x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184

theorem s199 (h : Fixed r) : r 158=false → r 133=false → r 155=false → r 125=false → False :=
  fun x158 x133 x155 x125 =>
  let x84 := R fun u => s197 h u x133 x155 x125 x158
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x85 := B fun u => h.t 84 1 rfl x84 u x86
  let x145 := R fun u => s186 h u x133 x155 x125
  let x67 := B fun u => h.t 67 39 rfl u h.x106 x145
  let x135 := R fun u => s181 h u x155 x133
  let x184 := B fun u => h.t 86 49 rfl x86 x135 u
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x94 := B fun u => h.t 94 41 rfl u x135 x176
  let x97 := B fun u => s198 h u x67 x184 x94 x85
  let x141 := B fun u => h.t 106 35 rfl h.x106 u x176
  let x149 := B fun u => h.t 135 7 rfl x135 h.x142 u
  let x105 := B fun u => h.t 105 15 rfl u h.x120 x135
  let x150 := B fun u => h.t 120 15 rfl h.x120 x135 u
  let x151 := B fun u => h.t 119 16 rfl h.x119 x135 u
  let x77 := B fun u => h.t 77 29 rfl u h.x106 x135
  let x37 := B fun u => h.t 37 49 rfl u x86 x135
  let x101 := B fun u => s191 h u x155 x141 x149 x105 x150 x151 x77 x125 x145 x158 x37 x94
  let x89 := R fun u => h.l 85 4 rfl x85 u h.x93 x97 x101 x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141
  let x40 := B fun u => h.t 40 49 rfl u x89 h.x138
  let x49 := B fun u => h.t 49 35 rfl u x84 h.x119
  let x58 := B fun u => h.t 58 31 rfl u x89 h.x120
  h.l 40 9 rfl x40 x49 x58 x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166

theorem s200 (h : Fixed r) : r 58=false → r 49=false → r 94=false → r 67=false → r 97=false → r 101=false → r 141=false → r 125=false → r 105=false → r 133=false → r 85=false → False :=
  fun x58 x49 x94 x67 x97 x101 x141 x125 x105 x133 x85 =>
  let x40 := R fun u => h.l 40 9 rfl u x49 x58 x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166
  let x89 := R fun u => h.l 85 4 rfl x85 u h.x93 x97 x101 x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141
  h.t 40 49 rfl x40 x89 h.x138

theorem s201 (h : Fixed r) : r 68=true → r 180=false → r 196=false → r 188=false → False :=
  fun x68 x180 x196 x188 =>
  let x172 := B fun u => h.t 68 52 rfl x68 h.x120 u
  let x204 := B fun u => h.t 68 68 rfl x68 h.x136 u
  h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 x188 x196 x204

set_option maxHeartbeats 800000 in
theorem s202 (h : Fixed r) : r 84=true → r 133=false → r 141=false → r 105=false → r 125=false → r 145=true → r 158=true → r 94=false → False :=
  fun x84 x133 x141 x105 x125 x145 x158 x94 =>
  let x188 := B fun u => h.t 84 52 rfl x84 h.x136 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x68 := B fun u => s201 h u x180 x196 x188
  let x86 := R fun u => s147 h u x68
  let x190 := B fun u => h.t 86 52 rfl x86 h.x138 u
  let x192 := B fun u => h.t 84 54 rfl x84 h.x138 u
  let x200 := B fun u => h.t 84 58 rfl x84 h.x142 u
  let x204 := B fun u => h.t 86 59 rfl x86 x145 u
  let x172 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 u x180 x188 x196 x204
  let x202 := B fun u => h.t 142 30 rfl h.x142 x172 u
  let x206 := B fun u => h.t 84 61 rfl x84 x145 u
  let x208 := B fun u => h.t 136 36 rfl h.x136 x172 u
  let x40 := B fun u => h.t 40 66 rfl u h.x106 x172
  let x49 := B fun u => h.t 49 35 rfl u x84 h.x119
  let x67 := B fun u => h.t 67 39 rfl u h.x106 x145
  let x85 := B fun u => h.t 84 1 rfl x84 u x86
  let x58 := R fun u => h.l 40 9 rfl x40 x49 u x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166
  let x155 := B fun u => h.t 138 17 rfl h.x138 u x172
  let x135 := R fun u => s181 h u x155 x133
  let x212 := B fun u => h.t 58 77 rfl x58 x135 u
  let x184 := B fun u => h.t 106 39 rfl h.x106 x145 u
  let x214 := B fun u => s106 h x184 x85 x67 x94 u
  let x194 := R fun u => h.l 186 2 rfl h.x186 x188 x190 x192 u x196 h.x198 x200 x202 x204 x206 x208 h.x210 x212 x214
  let x44 := B fun u => h.t 44 75 rfl u h.x119 x194
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x176 := B fun u => h.t 158 18 rfl x158 u x194
  let x56 := R fun u => h.l 44 12 rfl x44 u x68 x80 h.x92 h.x104 h.x116 h.x128 h.x140 h.x152 h.x164 x176 x188 x200 x212
  let x46 := B fun u => h.t 46 74 rfl u h.x120 x194
  let x53 := B fun u => h.t 53 33 rfl u x86 h.x119
  let x89 := B fun u => h.t 58 31 rfl x58 u h.x120
  let x97 := B fun u => s198 h u x67 x184 x94 x85
  let x101 := R fun u => h.l 85 4 rfl x85 x89 h.x93 x97 u x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141
  let x60 := B fun u => h.t 60 41 rfl u x101 h.x142
  let x88 := B fun u => h.t 84 2 rfl x84 x86 u
  let x95 := B fun u => h.t 84 11 rfl x84 u h.x106
  let x123 := B fun u => h.t 101 22 rfl x101 u x145
  let x144 := B fun u => h.t 144 14 rfl u x158 x172
  let x81 := R fun u => h.l 46 7 rfl x46 x53 x60 x67 h.x74 u x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144
  h.t 56 25 rfl x56 x81 h.x106

theorem s203 (h : Fixed r) : r 101=true → r 184=false → r 174=false → r 54=false → r 94=false → r 84=false → False :=
  fun x101 x184 x174 x54 x94 x84 =>
  let x60 := B fun u => h.t 60 41 rfl u x101 h.x142
  let x68 := R fun u => h.l 52 8 rfl h.x52 x60 u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x64 := B fun u => h.t 64 37 rfl u x101 h.x138
  let x144 := R fun u => s51 h x64 x184 x174 x54 x84 u x94
  h.t 68 38 rfl x68 h.x106 x144

theorem s204 (h : Fixed r) : r 68=true → r 133=false → r 141=false → r 149=false → r 127=false → r 77=false → r 125=false → r 145=true → r 158=true → r 181=false → r 84=false → False :=
  fun x68 x133 x141 x149 x127 x77 x125 x145 x158 x181 x84 =>
  let x184 := B fun u => h.t 106 39 rfl h.x106 x145 u
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x144 := B fun u => h.t 68 38 rfl x68 h.x106 u
  let x94 := B fun u => h.t 68 26 rfl x68 u h.x120
  let x64 := R fun u => s51 h u x184 x174 x54 x84 x144 x94
  let x85 := B fun u => h.t 64 21 rfl x64 u h.x106
  let x101 := B fun u => s203 h u x184 x174 x54 x94 x84
  let x172 := B fun u => h.t 68 52 rfl x68 h.x120 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x204 := B fun u => h.t 68 68 rfl x68 h.x136 u
  let x188 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196 x204
  let x173 := B fun u => h.t 158 15 rfl x158 u x188
  let x69 := R fun u => h.l 69 8 rfl u x77 x85 h.x93 x101 h.x109 h.x117 x125 x133 x141 x149 h.x157 h.x165 x173 x181
  let x67 := B fun u => h.t 67 39 rfl u h.x106 x145
  let x72 := B fun u => h.t 64 4 rfl x64 x68 u
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x87 := B fun u => h.t 68 19 rfl x68 u h.x106
  let x97 := B fun u => s198 h u x67 x184 x94 x85
  let x107 := R fun u => h.l 67 5 rfl x67 x72 x77 x82 x87 h.x92 x97 h.x102 u h.x112 h.x117 h.x122 x127 h.x132 h.x137
  h.t 69 38 rfl x69 x107 x145

theorem s205 (h : Fixed r) : r 94=false → r 133=false → r 141=false → r 149=false → r 127=false → r 105=false → r 77=false → r 125=false → r 145=true → r 158=true → r 181=false → False :=
  fun x94 x133 x141 x149 x127 x105 x77 x125 x145 x158 x181 =>
  let x184 := B fun u => h.t 106 39 rfl h.x106 x145 u
  let x84 := B fun u => s202 h u x133 x141 x105 x125 x145 x158 x94
  let x68 := B fun u => s204 h u x133 x141 x149 x127 x77 x125 x145 x158 x181 x84
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x172 := R fun u => h.l 68 8 rfl x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 u x180
  let x144 := B fun u => h.t 144 14 rfl u x158 x172
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x86 := R fun u => h.l 68 6 rfl x68 h.x74 x80 u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152
  let x204 := B fun u => h.t 86 59 rfl x86 x145 u
  let x64 := R fun u => s16 h u x94 x184 x144 x84 x174 x54 x204
  let x85 := B fun u => h.t 64 21 rfl x64 u h.x106
  let x67 := B fun u => h.t 67 39 rfl u h.x106 x145
  let x97 := B fun u => s198 h u x67 x184 x94 x85
  let x101 := B fun u => s203 h u x184 x174 x54 x94 x84
  let x89 := R fun u => h.l 85 4 rfl x85 u h.x93 x97 x101 x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141
  let x72 := B fun u => h.t 72 17 rfl u x89 h.x106
  let x75 := B fun u => h.t 64 11 rfl x64 u x86
  let x214 := B fun u => s106 h x184 x85 x67 x94 u
  let x194 := R fun u => h.l 74 10 rfl h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 x184 u x204 x214
  let x78 := B fun u => h.t 78 58 rfl u h.x136 x194
  let x95 := B fun u => h.t 95 25 rfl u h.x120 x145
  let x60 := R fun u => h.l 52 8 rfl h.x52 u x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x99 := B fun u => h.t 60 39 rfl x60 u h.x138
  let x91 := R fun u => s1 h u x95 x94 x97 x99 x101
  let x81 := B fun u => h.t 81 5 rfl u x86 x91
  let x87 := B fun u => h.t 87 2 rfl u x89 x91
  let x90 := B fun u => h.t 60 30 rfl x60 u h.x120
  h.l 72 3 rfl x72 x75 x78 x81 x84 x87 x90 h.x93 h.x96 x99 h.x102 x105 h.x108 h.x111 h.x114

theorem s206 (h : Fixed r) : r 85=false → r 133=false → r 141=false → r 149=false → r 127=false → r 105=false → r 77=false → r 125=false → r 67=false → r 82=false → r 107=false → r 69=false → r 53=false → r 90=false → r 101=false → r 60=true → r 97=false → False :=
  fun x85 x133 x141 x149 x127 x105 x77 x125 x67 x82 x107 x69 x53 x90 x101 x60 x97 =>
  let x61 := R fun u => h.l 53 8 rfl x53 u x69 x77 x85 h.x93 x101 h.x109 h.x117 x125 x133 x141 x149 h.x157 h.x165
  let x62 := B fun u => h.t 60 1 rfl x60 x61 u
  let x83 := B fun u => h.t 60 23 rfl x60 u h.x106
  let x55 := R fun u => h.l 55 7 rfl u x62 x69 h.x76 x83 x90 x97 h.x104 h.x111 h.x118 x125 h.x132 h.x139 h.x146 h.x153
  let x89 := R fun u => h.l 85 4 rfl x85 u h.x93 x97 x101 x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141
  let x72 := B fun u => h.t 72 17 rfl u x89 h.x106
  let x87 := R fun u => h.l 62 5 rfl x62 x67 x72 x77 x82 u h.x92 x97 h.x102 x107 h.x112 h.x117 h.x122 x127 h.x132
  h.t 55 32 rfl x55 x87 h.x119

theorem s207 (h : Fixed r) : r 97=false → r 133=false → r 141=false → r 149=false → r 127=false → r 105=false → r 77=false → r 125=false → r 67=false → r 82=false → r 107=false → r 69=false → r 144=false → r 53=false → r 86=true → r 90=false → r 101=false → r 60=true → False :=
  fun x97 x133 x141 x149 x127 x105 x77 x125 x67 x82 x107 x69 x144 x53 x86 x90 x101 x60 =>
  let x85 := R fun u => s206 h u x133 x141 x149 x127 x105 x77 x125 x67 x82 x107 x69 x53 x90 x101 x60 x97
  let x87 := B fun u => h.t 85 1 rfl x85 x86 u
  let x72 := R fun u => h.l 67 5 rfl x67 u x77 x82 x87 h.x92 x97 h.x102 x107 h.x112 h.x117 h.x122 x127 h.x132 h.x137
  let x48 := B fun u => h.t 48 12 rfl u x60 x72
  let x58 := B fun u => h.t 58 14 rfl u x72 x86
  let x89 := B fun u => h.t 72 17 rfl x72 u h.x106
  let x145 := R fun u => h.l 101 4 rfl x101 x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 u x149 h.x153 h.x157
  let x95 := B fun u => h.t 95 25 rfl u h.x120 x145
  let x99 := B fun u => h.t 60 39 rfl x60 u h.x138
  let x91 := R fun u => h.l 89 2 rfl x89 u h.x93 x95 x97 x99 x101 h.x103 x105 x107 h.x109 h.x111 h.x113 h.x115 h.x117
  let x63 := B fun u => h.t 63 28 rfl u x91 h.x119
  let x84 := B fun u => h.t 84 1 rfl u x85 x86
  let x155 := B fun u => h.t 85 35 rfl x85 h.x120 u
  let x158 := R fun u => s197 h x84 x133 x155 x125 u
  let x135 := R fun u => s181 h u x155 x133
  let x181 := B fun u => h.t 135 23 rfl x135 x158 u
  let x68 := B fun u => s204 h u x133 x141 x149 x127 x77 x125 x145 x158 x181 x84
  let x73 := B fun u => h.t 60 13 rfl x60 u x86
  let x64 := B fun u => h.t 64 21 rfl u x85 h.x106
  let x184 := B fun u => h.t 106 39 rfl h.x106 x145 u
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x94 := R fun u => s51 h x64 x184 x174 x54 x84 x144 u
  let x78 := B fun u => h.t 78 8 rfl u x86 x94
  let x83 := B fun u => h.t 60 23 rfl x60 u h.x106
  let x88 := B fun u => h.t 88 3 rfl u x91 x94
  h.l 48 5 rfl x48 x53 x58 x63 x68 x73 x78 x83 x88 h.x93 h.x98 h.x103 h.x108 h.x113 h.x118

set_option maxHeartbeats 800000 in
theorem s208 (h : Fixed r) : r 84=false → r 133=false → r 135=true → r 125=false → r 145=true → r 147=false → r 180=false → r 181=false → r 82=false → r 94=true → r 101=false → False :=
  fun x84 x133 x135 x125 x145 x147 x180 x181 x82 x94 x101 =>
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x172 := R fun u => h.l 68 8 rfl x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 u x180
  let x66 := B fun u => h.t 66 53 rfl u h.x119 x172
  let x77 := B fun u => h.t 77 29 rfl u h.x106 x135
  let x141 := B fun u => h.t 135 3 rfl x135 h.x138 u
  let x149 := B fun u => h.t 135 7 rfl x135 h.x142 u
  let x127 := B fun u => h.t 119 8 rfl h.x119 u x135
  let x105 := B fun u => h.t 105 15 rfl u h.x120 x135
  let x67 := B fun u => h.t 67 39 rfl u h.x106 x145
  let x107 := B fun u => h.t 94 13 rfl x94 u h.x120
  let x69 := B fun u => h.t 69 25 rfl u x94 h.x119
  let x144 := B fun u => h.t 94 25 rfl x94 h.x119 u
  let x53 := B fun u => h.t 53 41 rfl u x94 x135
  let x86 := R fun u => s147 h u x68
  let x60 := R fun u => h.l 52 8 rfl h.x52 u x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x90 := B fun u => h.t 60 30 rfl x60 u h.x120
  let x97 := R fun u => s207 h u x133 x141 x149 x127 x105 x77 x125 x67 x82 x107 x69 x144 x53 x86 x90 x101 x60
  let x88 := B fun u => h.t 88 9 rfl u x97 h.x106
  let x99 := B fun u => h.t 60 39 rfl x60 u h.x138
  let x143 := B fun u => h.t 97 23 rfl x97 h.x120 u
  let x176 := B fun u => h.t 94 41 rfl x94 x135 u
  let x187 := B fun u => h.t 97 45 rfl x97 h.x142 u
  let x209 := B fun u => h.t 135 37 rfl x135 x172 u
  let x55 := R fun u => h.l 55 11 rfl u x66 x77 x88 x99 h.x110 h.x121 h.x132 x143 h.x154 h.x165 x176 x187 h.x198 x209
  let x4 := B fun u => h.t 4 51 rfl u x55 h.x106
  let x173 := B fun u => h.t 97 38 rfl x97 x135 u
  let x85 := R fun u => h.l 69 8 rfl x69 x77 u h.x93 x101 h.x109 h.x117 x125 x133 x141 x149 h.x157 h.x165 x173 x181
  let x43 := B fun u => h.t 43 51 rfl u x94 x145
  let x56 := B fun u => h.t 56 41 rfl u x97 h.x138
  let x95 := B fun u => h.t 95 25 rfl u h.x120 x145
  let x199 := B fun u => h.t 145 27 rfl x145 x172 u
  let x212 := B fun u => h.t 60 76 rfl x60 h.x136 u
  let x160 := R fun u => h.l 30 13 rfl h.x30 x43 x56 x69 x82 x95 h.x108 h.x121 h.x134 x147 u x173 h.x186 x199 x212
  let x10 := B fun u => h.t 10 75 rfl u x85 x160
  let x16 := B fun u => h.t 16 78 rfl u x94 x172
  let x22 := B fun u => h.t 22 75 rfl u x97 x172
  let x28 := B fun u => h.t 28 66 rfl u x94 x160
  let x34 := B fun u => h.t 34 26 rfl u x60 x86
  let x40 := B fun u => h.t 40 66 rfl u h.x106 x172
  let x46 := B fun u => h.t 46 48 rfl u x94 h.x142
  let x58 := B fun u => h.t 58 39 rfl u x97 h.x136
  let x64 := B fun u => h.t 64 21 rfl u x85 h.x106
  h.l 4 6 rfl x4 x10 x16 x22 x28 x34 x40 x46 h.x52 x58 x64 h.x70 h.x76 x82 x88

theorem s209 (h : Fixed r) : r 101=false → r 133=false → r 135=true → r 125=false → r 145=true → r 147=false → r 180=false → r 181=false → r 82=false → r 94=true → False :=
  fun x101 x133 x135 x125 x145 x147 x180 x181 x82 x94 =>
  let x53 := B fun u => h.t 53 41 rfl u x94 x135
  let x69 := B fun u => h.t 69 25 rfl u x94 h.x119
  let x77 := B fun u => h.t 77 29 rfl u h.x106 x135
  let x84 := R fun u => s208 h u x133 x135 x125 x145 x147 x180 x181 x82 x94 x101
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x86 := R fun u => s147 h u x68
  let x85 := B fun u => h.t 84 1 rfl x84 u x86
  let x141 := B fun u => h.t 135 3 rfl x135 h.x138 u
  let x149 := B fun u => h.t 135 7 rfl x135 h.x142 u
  let x61 := R fun u => h.l 53 8 rfl x53 u x69 x77 x85 h.x93 x101 h.x109 h.x117 x125 x133 x141 x149 h.x157 h.x165
  let x155 := B fun u => h.t 135 10 rfl x135 x145 u
  let x158 := R fun u => s199 h u x133 x155 x125
  let x10 := B fun u => h.t 10 74 rfl u x84 x158
  let x23 := B fun u => h.t 23 61 rfl u x84 x145
  let x49 := B fun u => h.t 49 35 rfl u x84 h.x119
  let x62 := B fun u => h.t 62 22 rfl u x84 h.x106
  let x89 := B fun u => h.t 84 5 rfl x84 u x94
  let x105 := B fun u => h.t 105 15 rfl u h.x120 x135
  let x97 := R fun u => h.l 85 4 rfl x85 x89 h.x93 u x101 x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141
  let x75 := B fun u => h.t 75 11 rfl u x86 x97
  let x88 := B fun u => h.t 84 2 rfl x84 x86 u
  let x127 := B fun u => h.t 119 8 rfl h.x119 u x135
  let x192 := B fun u => h.t 84 54 rfl x84 h.x138 u
  let x179 := R fun u => h.l 10 13 rfl x10 x23 h.x36 x49 x62 x75 x88 x101 h.x114 x127 h.x140 h.x153 h.x166 u x192
  h.t 61 59 rfl x61 h.x120 x179

theorem s210 (h : Fixed r) : r 125=false → r 133=false → r 155=false → False :=
  fun x125 x133 x155 =>
  let x135 := R fun u => s181 h u x155 x133
  let x145 := R fun u => s186 h u x133 x155 x125
  let x158 := R fun u => s199 h u x133 x155 x125
  let x147 := B fun u => h.t 136 11 rfl h.x136 u x158
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x181 := B fun u => h.t 135 23 rfl x135 x158 u
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x141 := B fun u => h.t 135 3 rfl x135 h.x138 u
  let x149 := B fun u => h.t 135 7 rfl x135 h.x142 u
  let x127 := B fun u => h.t 127 9 rfl u h.x136 x145
  let x105 := B fun u => h.t 105 15 rfl u h.x120 x135
  let x77 := B fun u => h.t 77 29 rfl u h.x106 x135
  let x94 := R fun u => s205 h u x133 x141 x149 x127 x105 x77 x125 x145 x158 x181
  let x101 := R fun u => s209 h u x133 x135 x125 x145 x147 x180 x181 x82 x94
  let x60 := B fun u => h.t 60 41 rfl u x101 h.x142
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x84 := R fun u => h.l 52 8 rfl h.x52 x60 x68 h.x76 u h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x32 := B fun u => h.t 32 52 rfl u x84 h.x136
  let x44 := B fun u => h.t 44 57 rfl u x101 x158
  let x123 := B fun u => h.t 101 22 rfl x101 u x145
  let x97 := R fun u => s182 h x94 x135 x101 x123 u
  let x56 := B fun u => h.t 56 41 rfl u x97 h.x138
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x176 := B fun u => h.t 94 41 rfl x94 x135 u
  let x188 := B fun u => h.t 84 52 rfl x84 h.x136 u
  let x200 := B fun u => h.t 84 58 rfl x84 h.x142 u
  h.l 32 12 rfl x32 x44 x56 x68 x80 h.x92 h.x104 h.x116 h.x128 h.x140 h.x152 h.x164 x176 x188 x200

set_option maxHeartbeats 800000 in
theorem s211 (h : Fixed r) : r 101=true → r 133=false → r 155=false → False :=
  fun x101 x133 x155 =>
  let x135 := R fun u => s181 h u x155 x133
  let x141 := B fun u => h.t 135 3 rfl x135 h.x138 u
  let x125 := R fun u => s210 h u x133 x155
  let x145 := B fun u => h.t 125 10 rfl x125 x135 u
  let x149 := B fun u => h.t 101 24 rfl x101 x125 u
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x147 := B fun u => h.t 125 11 rfl x125 h.x136 u
  let x150 := B fun u => h.t 120 15 rfl h.x120 x135 u
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x143 := R fun u => h.l 143 1 rfl u x144 x145 h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x161 := B fun u => h.t 125 18 rfl x125 x143 u
  let x169 := B fun u => h.t 101 34 rfl x101 x135 u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x158 := R fun u => h.l 145 1 rfl x145 h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 u x159
  let x173 := B fun u => h.t 143 15 rfl x143 x158 u
  let x181 := B fun u => h.t 135 23 rfl x135 x158 u
  let x185 := B fun u => h.t 101 42 rfl x101 x143 u
  let x177 := R fun u => h.l 129 4 rfl h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157 x161 h.x165 x169 x173 u x181 x185
  let x35 := B fun u => h.t 35 71 rfl u h.x106 x177
  let x61 := B fun u => h.t 61 58 rfl u h.x119 x177
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x191 := B fun u => h.t 125 33 rfl x125 x158 u
  let x67 := B fun u => h.t 67 34 rfl u x101 x135
  let x77 := B fun u => h.t 77 24 rfl u x101 x125
  let x82 := B fun u => h.t 82 19 rfl u x101 h.x120
  let x97 := B fun u => h.t 97 23 rfl u h.x120 x143
  let x107 := B fun u => h.t 107 18 rfl u x125 x143
  let x127 := B fun u => h.t 119 8 rfl h.x119 u x135
  let x72 := R fun u => h.l 67 5 rfl x67 u x77 x82 x87 h.x92 x97 h.x102 x107 h.x112 h.x117 h.x122 x127 h.x132 h.x137
  let x204 := B fun u => h.t 72 66 rfl x72 h.x138 u
  let x48 := R fun u => h.e 35 13 rfl x35 u x61 h.x74 x87 h.x100 h.x113 h.x126 h.x139 h.x152 h.x165 h.x178 x191 x204
  let x64 := B fun u => h.t 64 37 rfl u x101 h.x138
  let x175 := B fun u => h.t 101 37 rfl x101 h.x138 u
  let x163 := R fun u => h.l 97 6 rfl x97 h.x103 h.x109 h.x115 h.x121 x127 x133 h.x139 x145 x151 h.x157 u x169 x175 x181
  let x123 := B fun u => h.t 123 20 rfl u x143 x163
  let x94 := B fun u => s182 h u x135 x101 x123 x97
  let x184 := B fun u => h.t 142 21 rfl h.x142 x163 u
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x84 := R fun u => s16 h x64 x94 x184 x144 u x174 x54 x204
  h.t 48 36 rfl x48 x84 h.x120

theorem s212 (h : Fixed r) : r 63=true → r 135=true → r 97=false → r 95=false → r 101=false → r 94=false → False :=
  fun x63 x135 x97 x95 x101 x94 =>
  let x91 := B fun u => h.t 63 28 rfl x63 u h.x119
  let x105 := B fun u => h.t 105 15 rfl u h.x120 x135
  let x99 := R fun u => h.l 91 1 rfl x91 h.x92 h.x93 x94 x95 h.x96 x97 h.x98 u h.x100 x101 h.x102 h.x103 h.x104 x105
  h.t 63 36 rfl x63 x99 x135

set_option maxHeartbeats 800000 in
theorem s213 (h : Fixed r) : r 84=false → r 133=false → r 155=false → r 94=false → False :=
  fun x84 x133 x155 x94 =>
  let x125 := R fun u => s210 h u x133 x155
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x135 := R fun u => s181 h u x155 x133
  let x145 := B fun u => h.t 125 10 rfl x125 x135 u
  let x147 := B fun u => h.t 125 11 rfl x125 h.x136 u
  let x149 := B fun u => h.t 135 7 rfl x135 h.x142 u
  let x150 := B fun u => h.t 120 15 rfl h.x120 x135 u
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x143 := R fun u => h.l 143 1 rfl u x144 x145 h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x161 := B fun u => h.t 125 18 rfl x125 x143 u
  let x127 := B fun u => h.t 119 8 rfl h.x119 u x135
  let x97 := B fun u => h.t 97 23 rfl u h.x120 x143
  let x158 := R fun u => h.l 144 1 rfl x144 x145 h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x95 := B fun u => h.t 95 24 rfl u h.x119 x143
  let x173 := B fun u => h.t 143 15 rfl x143 x158 u
  let x167 := B fun u => h.t 119 24 rfl h.x119 x143 u
  let x69 := B fun u => h.t 69 37 rfl u h.x106 x143
  let x184 := B fun u => s56 h u x155 x147 x151 x159 x84 x158 x149 x173 x95 x167 x69
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x64 := R fun u => s51 h u x184 x174 x54 x84 x144 x94
  let x68 := R fun u => s57 h u x133 x94 x127 x125 x84 x145 x97 x180 x80 x95 x64
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x188 := R fun u => s201 h x68 x180 x196 u
  let x163 := B fun u => h.t 138 25 rfl h.x138 u x188
  let x72 := B fun u => h.t 64 4 rfl x64 x68 u
  let x77 := B fun u => h.t 77 29 rfl u h.x106 x135
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x107 := B fun u => h.t 107 18 rfl u x125 x143
  let x67 := R fun u => h.l 67 5 rfl u x72 x77 x82 x87 h.x92 x97 h.x102 x107 h.x112 h.x117 h.x122 x127 h.x132 h.x137
  let x171 := B fun u => h.t 67 52 rfl x67 h.x119 u
  let x169 := R fun u => h.l 145 2 rfl x145 x147 x149 x151 h.x153 x155 h.x157 x159 x161 x163 h.x165 x167 u x171 x173
  let x101 := B fun u => s211 h u x133 x155
  let x63 := B fun u => s212 h u x135 x97 x95 x101 x94
  let x85 := B fun u => h.t 64 21 rfl x64 u h.x106
  let x162 := B fun u => h.t 136 26 rfl h.x136 u x188
  let x206 := B fun u => h.t 64 71 rfl x64 x135 u
  let x195 := R fun u => h.e 63 11 rfl x63 h.x74 x85 h.x96 x107 h.x118 h.x129 h.x140 x151 x162 x173 x184 u x206
  h.t 143 26 rfl x143 x169 x195

set_option maxHeartbeats 800000 in
theorem s214 (h : Fixed r) : r 94=false → r 133=false → r 155=false → False :=
  fun x94 x133 x155 =>
  let x84 := R fun u => s213 h u x133 x155 x94
  let x125 := R fun u => s210 h u x133 x155
  let x135 := R fun u => s145 h x94 u x133 x155
  let x145 := B fun u => h.t 125 10 rfl x125 x135 u
  let x147 := B fun u => h.t 125 11 rfl x125 h.x136 u
  let x149 := B fun u => h.t 135 7 rfl x135 h.x142 u
  let x150 := B fun u => h.t 120 15 rfl h.x120 x135 u
  let x151 := B fun u => h.t 119 16 rfl h.x119 x135 u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x158 := R fun u => h.l 145 1 rfl x145 h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 u x159
  let x10 := B fun u => h.t 10 74 rfl u x84 x158
  let x49 := B fun u => h.t 49 35 rfl u x84 h.x119
  let x62 := B fun u => h.t 62 22 rfl u x84 h.x106
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x188 := B fun u => h.t 84 52 rfl x84 h.x136 u
  let x68 := B fun u => s201 h u x180 x196 x188
  let x86 := R fun u => s147 h u x68
  let x85 := B fun u => h.t 84 1 rfl x84 u x86
  let x184 := B fun u => h.t 86 49 rfl x86 x135 u
  let x127 := B fun u => h.t 119 8 rfl h.x119 u x135
  let x95 := B fun u => h.t 84 11 rfl x84 u h.x106
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x143 := R fun u => h.l 143 1 rfl u x144 x145 h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x97 := B fun u => h.t 97 23 rfl u h.x120 x143
  let x101 := B fun u => s211 h u x133 x155
  let x91 := R fun u => s38 h u x133 x94 x127 x151 x95 x86 x85 x145 x97 x101
  let x193 := B fun u => h.t 91 51 rfl x91 h.x142 u
  let x202 := B fun u => h.t 84 59 rfl x84 x143 u
  let x175 := R fun u => h.l 76 9 rfl h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 u x184 x193 x202
  let x75 := B fun u => h.t 75 50 rfl u x125 x175
  let x88 := B fun u => h.t 84 2 rfl x84 x86 u
  let x179 := B fun u => h.t 91 44 rfl x91 x135 u
  let x192 := B fun u => h.t 84 54 rfl x84 h.x138 u
  let x23 := R fun u => h.l 10 13 rfl x10 u h.x36 x49 x62 x75 x88 x101 h.x114 x127 h.x140 h.x153 h.x166 x179 x192
  let x71 := B fun u => h.t 23 48 rfl x23 u h.x119
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x181 := B fun u => h.t 135 23 rfl x135 x158 u
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x189 := B fun u => h.t 23 83 rfl x23 h.x106 u
  let x32 := B fun u => h.t 32 52 rfl u x84 h.x136
  let x200 := B fun u => h.t 84 58 rfl x84 h.x142 u
  let x194 := B fun u => s20 h u x125 x32 x188 x200 x68 x158
  let x169 := R fun u => h.l 124 5 rfl h.x124 h.x129 h.x134 h.x139 x144 x149 h.x154 x159 h.x164 u x174 x179 x184 x189 x194
  let x203 := B fun u => h.t 135 34 rfl x135 x169 u
  let x214 := B fun u => h.t 136 39 rfl h.x136 x175 u
  let x60 := R fun u => h.l 60 11 rfl u x71 x82 h.x93 h.x104 h.x115 h.x126 h.x137 h.x148 x159 h.x170 x181 x192 x203 x214
  let x57 := B fun u => h.t 57 34 rfl u x91 x125
  let x65 := B fun u => h.t 65 55 rfl u h.x120 x175
  let x81 := B fun u => h.t 81 5 rfl u x86 x91
  let x185 := B fun u => h.t 91 47 rfl x91 h.x138 u
  let x190 := B fun u => h.t 86 52 rfl x86 h.x138 u
  let x191 := B fun u => h.t 125 33 rfl x125 x158 u
  let x195 := B fun u => h.t 91 52 rfl x91 x143 u
  let x197 := B fun u => h.t 119 39 rfl h.x119 x158 u
  let x187 := R fun u => h.l 184 1 rfl x184 x185 h.x186 u x188 x189 x190 x191 x192 x193 x194 x195 x196 x197 h.x198
  let x89 := B fun u => h.t 89 49 rfl u h.x138 x187
  let x105 := B fun u => h.t 105 15 rfl u h.x120 x135
  let x161 := B fun u => h.t 125 18 rfl x125 x143 u
  let x73 := R fun u => h.l 49 8 rfl x49 x57 x65 u x81 x89 x97 x105 h.x113 h.x121 h.x129 h.x137 x145 h.x153 x161
  h.t 60 13 rfl x60 x73 x86

theorem s215 (h : Fixed r) : r 84=true → r 125=true → r 143=true → r 158=true → r 68=false → r 176=false → r 182=false → r 184=false → False :=
  fun x84 x125 x143 x158 x68 x176 x182 x184 =>
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x86 := R fun u => h.l 68 6 rfl x68 h.x74 x80 u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x180 := B fun u => h.t 106 37 rfl h.x106 x143 u
  let x188 := B fun u => h.t 84 52 rfl x84 h.x136 u
  let x192 := B fun u => h.t 84 54 rfl x84 h.x138 u
  let x32 := B fun u => h.t 32 52 rfl u x84 h.x136
  let x200 := B fun u => h.t 84 58 rfl x84 h.x142 u
  let x194 := B fun u => s20 h u x125 x32 x188 x200 x68 x158
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x202 := B fun u => h.t 84 59 rfl x84 x143 u
  let x190 := R fun u => h.l 174 2 rfl x174 x176 h.x178 x180 x182 x184 h.x186 x188 u x192 x194 x196 h.x198 x200 x202
  h.t 86 52 rfl x86 h.x138 x190

theorem s216 (h : Fixed r) : r 188=false → r 125=true → r 180=false → r 174=false → r 196=false → r 80=false → r 68=false → r 176=false → r 182=false → r 190=false → r 192=false → r 184=false → r 200=false → r 212=false → r 202=false → False :=
  fun x188 x125 x180 x174 x196 x80 x68 x176 x182 x190 x192 x184 x200 x212 x202 =>
  let x194 := R fun u => h.l 174 2 rfl x174 x176 h.x178 x180 x182 x184 h.x186 x188 x190 x192 u x196 h.x198 x200 x202
  let x56 := B fun u => h.t 56 69 rfl u x125 x194
  let x44 := R fun u => h.l 44 12 rfl u x56 x68 x80 h.x92 h.x104 h.x116 h.x128 h.x140 h.x152 h.x164 x176 x188 x200 x212
  h.t 44 75 rfl x44 h.x119 x194

set_option maxHeartbeats 800000 in
theorem s217 (h : Fixed r) : r 155=false → r 133=false → False :=
  fun x155 x133 =>
  let x125 := R fun u => s210 h u x133 x155
  let x94 := R fun u => s214 h u x133 x155
  let x135 := R fun u => s181 h u x155 x133
  let x176 := B fun u => h.t 94 41 rfl x94 x135 u
  let x182 := B fun u => h.t 94 44 rfl x94 h.x138 u
  let x158 := R fun u => h.l 98 6 rfl h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176 x182
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x190 := B fun u => h.t 94 48 rfl x94 h.x142 u
  let x144 := B fun u => h.t 94 25 rfl x94 h.x119 u
  let x145 := B fun u => h.t 125 10 rfl x125 x135 u
  let x147 := B fun u => h.t 125 11 rfl x125 h.x136 u
  let x149 := B fun u => h.t 135 7 rfl x135 h.x142 u
  let x150 := B fun u => h.t 120 15 rfl h.x120 x135 u
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x143 := R fun u => h.l 143 1 rfl u x144 x145 h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x192 := B fun u => h.t 94 49 rfl x94 x143 u
  let x86 := R fun u => s147 h u x68
  let x184 := B fun u => h.t 86 49 rfl x86 x135 u
  let x200 := B fun u => h.t 86 57 rfl x86 x143 u
  let x84 := B fun u => s215 h u x125 x143 x158 x68 x176 x182 x184
  let x60 := R fun u => h.l 52 8 rfl h.x52 u x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x212 := B fun u => h.t 60 76 rfl x60 h.x136 u
  let x172 := R fun u => h.l 68 8 rfl x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 u x180
  let x202 := B fun u => h.t 142 30 rfl h.x142 x172 u
  let x188 := R fun u => s216 h u x125 x180 x174 x196 x80 x68 x176 x182 x190 x192 x184 x200 x212 x202
  let x24 := B fun u => h.t 24 82 rfl u h.x106 x188
  let x37 := B fun u => h.t 37 49 rfl u x86 x135
  let x50 := B fun u => h.t 50 44 rfl u x94 h.x138
  let x63 := B fun u => h.t 63 31 rfl u x94 x125
  let x73 := B fun u => h.t 60 13 rfl x60 u x86
  let x78 := B fun u => h.t 78 8 rfl u x86 x94
  let x83 := B fun u => h.t 60 23 rfl x60 u h.x106
  let x88 := B fun u => h.t 88 50 rfl u h.x138 x188
  let x123 := R fun u => h.l 63 5 rfl x63 x68 x73 x78 x83 x88 h.x93 h.x98 h.x103 h.x108 h.x113 h.x118 u h.x128 x133
  let x89 := B fun u => h.t 89 17 rfl u h.x106 x123
  let x141 := B fun u => h.t 135 3 rfl x135 h.x138 u
  let x167 := B fun u => h.t 119 24 rfl h.x119 x143 u
  let x193 := B fun u => h.t 123 35 rfl x123 x158 u
  let x206 := B fun u => h.t 138 34 rfl h.x138 x172 u
  h.l 24 13 rfl x24 x37 x50 x63 h.x76 x89 h.x102 h.x115 h.x128 x141 h.x154 x167 x180 x193 x206

theorem s218 (h : Fixed r) : r 158=true → r 168=false → r 204=false → r 144=false → r 88=false → r 84=false → r 68=true → r 182=false → r 184=false → r 90=false → r 78=false → r 56=false → False :=
  fun x158 x168 x204 x144 x88 x84 x68 x182 x184 x90 x78 x56 =>
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x94 := B fun u => h.t 68 26 rfl x68 u h.x120
  let x86 := R fun u => h.l 74 2 rfl h.x74 h.x76 x78 x80 x82 x84 u x88 x90 h.x92 x94 h.x96 h.x98 h.x100 h.x102
  let x14 := B fun u => h.t 14 72 rfl u x86 x158
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x64 := R fun u => s16 h u x94 x184 x144 x84 x174 x54 x204
  let x42 := B fun u => h.t 42 22 rfl u x64 x86
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x28 := R fun u => h.l 14 14 rfl x14 u x42 x56 h.x70 x84 h.x98 h.x112 h.x126 h.x140 h.x154 x168 x182 x196 h.x210
  let x60 := B fun u => h.t 60 4 rfl u x64 x68
  let x66 := B fun u => h.t 64 2 rfl x64 u x68
  let x72 := B fun u => h.t 64 4 rfl x64 x68 u
  let x48 := R fun u => h.l 30 6 rfl h.x30 h.x36 x42 u x54 x60 x66 x72 x78 x84 x90 h.x96 h.x102 h.x108 h.x114
  h.t 28 20 rfl x28 x48 x68

theorem s219 (h : Fixed r) : r 88=false → r 162=false → r 84=false → r 68=true → r 184=false → r 125=true → r 194=true → False :=
  fun x88 x162 x84 x68 x184 x125 x194 =>
  let x78 := B fun u => h.t 78 58 rfl u h.x136 x194
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x105 := B fun u => h.t 68 37 rfl x68 u h.x142
  let x168 := B fun u => h.t 142 26 rfl h.x142 u x194
  let x204 := B fun u => h.t 68 68 rfl x68 h.x136 u
  let x144 := B fun u => h.t 68 38 rfl x68 h.x106 u
  let x182 := B fun u => h.t 68 57 rfl x68 x125 u
  let x90 := B fun u => h.t 90 52 rfl u h.x142 x194
  let x56 := B fun u => h.t 56 69 rfl u x125 x194
  let x158 := B fun u => s218 h u x168 x204 x144 x88 x84 x68 x182 x184 x90 x78 x56
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x150 := B fun u => h.t 106 44 rfl h.x106 u x194
  let x172 := B fun u => h.t 68 52 rfl x68 h.x120 u
  let x160 := R fun u => h.l 144 2 rfl x144 h.x146 h.x148 x150 h.x152 h.x154 h.x156 x158 u x162 h.x164 h.x166 x168 h.x170 x172
  let x123 := B fun u => h.t 86 37 rfl x86 u x160
  let x176 := R fun u => h.l 98 6 rfl h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u x182
  let x141 := B fun u => h.t 106 35 rfl h.x106 u x176
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x177 := B fun u => h.t 160 17 rfl x160 u x194
  let x195 := B fun u => h.t 125 35 rfl x125 x160 u
  h.l 78 9 rfl x78 x87 h.x96 x105 h.x114 x123 h.x132 x141 x150 x159 x168 x177 h.x186 x195 x204

theorem s220 (h : Fixed r) : r 194=true → r 125=true → r 162=false → r 88=false → r 84=false → r 68=true → r 184=false → False :=
  fun x194 x125 x162 x88 x84 x68 x184 =>
  s219 h x88 x162 x84 x68 x184 x125 x194

set_option maxHeartbeats 800000 in
theorem s221 (h : Fixed r) : r 184=false → r 168=false → r 172=false → r 174=false → r 85=false → r 191=false → r 204=false → r 125=true → r 180=false → r 188=true → False :=
  fun x184 x168 x172 x174 x85 x191 x204 x125 x180 x188 =>
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x68 := R fun u => h.l 68 8 rfl u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  let x94 := B fun u => h.t 68 26 rfl x68 u h.x120
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x162 := B fun u => h.t 136 26 rfl h.x136 u x188
  let x88 := B fun u => h.t 88 50 rfl u h.x138 x188
  let x194 := B fun u => s220 h u x125 x162 x88 x84 x68 x184
  let x64 := R fun u => h.l 64 10 rfl u h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 x184 x194 x204
  let x214 := R fun u => h.l 74 10 rfl h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 x184 x194 x204 u
  let x67 := R fun u => s106 h x184 x85 u x94 x214
  let x61 := B fun u => h.t 61 3 rfl u x64 x67
  let x163 := B fun u => h.t 138 25 rfl h.x138 u x188
  let x167 := B fun u => h.t 120 47 rfl h.x120 u x214
  let x171 := B fun u => h.t 67 52 rfl x67 h.x119 u
  let x173 := B fun u => h.t 67 53 rfl x67 h.x120 u
  let x175 := B fun u => h.t 136 39 rfl h.x136 u x214
  let x176 := B fun u => h.t 138 38 rfl h.x138 u x214
  let x169 := R fun u => h.l 162 1 rfl x162 x163 h.x164 h.x165 h.x166 x167 x168 u h.x170 x171 x172 x173 x174 x175 x176
  let x71 := B fun u => h.t 71 49 rfl u h.x120 x169
  let x81 := B fun u => h.t 81 44 rfl u x125 x169
  let x202 := B fun u => h.t 136 33 rfl h.x136 x169 u
  let x193 := R fun u => h.l 76 9 rfl h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184 u x202
  let x91 := B fun u => h.t 91 51 rfl u h.x142 x193
  let x101 := B fun u => h.t 64 37 rfl x64 u h.x138
  let x141 := B fun u => h.t 68 73 rfl x68 u x214
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x147 := B fun u => h.t 106 41 rfl h.x106 u x188
  let x160 := B fun u => h.t 106 54 rfl h.x106 u x214
  let x182 := B fun u => h.t 68 57 rfl x68 x125 u
  let x158 := R fun u => h.l 158 2 rfl u x160 x162 h.x164 h.x166 x168 h.x170 x172 x174 x176 h.x178 x180 x182 x184 h.x186
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x183 := B fun u => h.t 67 58 rfl x67 x125 u
  let x177 := R fun u => h.l 144 3 rfl x144 x147 x150 h.x153 h.x156 x159 x162 h.x165 x168 x171 x174 u x180 x183 h.x186
  let x161 := B fun u => s128 h x175 x184 x85 x94 x177 u
  let x181 := B fun u => h.t 169 12 rfl x169 u x193
  let x201 := B fun u => h.t 188 13 rfl x188 u x214
  h.l 61 10 rfl x61 x71 x81 x91 x101 h.x111 h.x121 h.x131 x141 x151 x161 x171 x181 x191 x201

theorem s222 (h : Fixed r) : r 169=true → r 147=false → r 95=false → r 17=false → r 160=false → r 56=false → r 173=false → r 82=false → r 199=false → False :=
  fun x169 x147 x95 x17 x160 x56 x173 x82 x199 =>
  let x43 := B fun u => h.t 43 63 rfl u h.x106 x169
  let x69 := B fun u => h.t 69 50 rfl u h.x119 x169
  h.l 17 13 rfl x17 h.x30 x43 x56 x69 x82 x95 h.x108 h.x121 h.x134 x147 x160 x173 h.x186 x199

set_option maxHeartbeats 800000 in
theorem s223 (h : Fixed r) : r 177=true → r 155=true → r 147=false → r 151=false → r 87=false → r 196=false → r 188=true → r 68=true → r 182=false → r 161=false → r 160=false → r 66=false → r 56=false → r 28=false → r 158=true → r 171=false → r 97=false → False :=
  fun x177 x155 x147 x151 x87 x196 x188 x68 x182 x161 x160 x66 x56 x28 x158 x171 x97 =>
  let x35 := B fun u => h.t 35 71 rfl u h.x106 x177
  let x61 := B fun u => h.t 61 58 rfl u h.x119 x177
  let x191 := B fun u => h.t 119 36 rfl h.x119 x155 u
  let x204 := B fun u => h.t 106 49 rfl h.x106 x155 u
  let x48 := R fun u => h.e 35 13 rfl x35 u x61 h.x74 x87 h.x100 h.x113 h.x126 h.x139 h.x152 h.x165 h.x178 x191 x204
  let x77 := B fun u => h.t 48 29 rfl x48 u h.x106
  let x88 := B fun u => h.t 88 50 rfl u h.x138 x188
  let x99 := B fun u => h.t 99 39 rfl u h.x138 x177
  let x162 := B fun u => h.t 136 26 rfl h.x136 u x188
  let x163 := B fun u => h.t 138 25 rfl h.x138 u x188
  let x168 := B fun u => h.t 142 13 rfl h.x142 x155 u
  let x95 := B fun u => h.t 95 41 rfl u h.x136 x177
  let x17 := B fun u => h.t 17 51 rfl u x68 h.x119
  let x173 := B fun u => h.t 158 15 rfl x158 u x188
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x199 := B fun u => h.t 155 22 rfl x155 x177 u
  let x169 := B fun u => s222 h u x147 x95 x17 x160 x56 x173 x82 x199
  let x172 := B fun u => h.t 68 52 rfl x68 h.x120 u
  let x174 := B fun u => h.t 136 19 rfl h.x136 x155 u
  let x167 := R fun u => h.l 160 1 rfl x160 x161 x162 x163 h.x164 h.x165 h.x166 u x168 x169 h.x170 x171 x172 x173 x174
  let x143 := B fun u => h.t 119 24 rfl h.x119 u x167
  let x176 := B fun u => h.t 158 9 rfl x158 x167 u
  let x187 := B fun u => h.t 167 10 rfl x167 x177 u
  let x209 := B fun u => h.t 167 21 rfl x167 x188 u
  let x55 := R fun u => h.l 55 11 rfl u x66 x77 x88 x99 h.x110 h.x121 h.x132 x143 h.x154 h.x165 x176 x187 h.x198 x209
  let x41 := B fun u => h.t 41 7 rfl u x48 x55
  let x63 := B fun u => h.t 63 57 rfl u h.x120 x177
  let x85 := B fun u => h.t 85 35 rfl u h.x120 x155
  let x107 := B fun u => h.t 107 35 rfl u h.x142 x177
  let x19 := R fun u => h.l 19 11 rfl u h.x30 x41 h.x52 x63 h.x74 x85 h.x96 x107 h.x118 h.x129 h.x140 x151 x162 x173
  let x91 := B fun u => h.t 19 36 rfl x19 x55 u
  let x94 := B fun u => h.t 68 26 rfl x68 u h.x120
  let x42 := B fun u => h.t 42 13 rfl u x55 x68
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x14 := R fun u => h.l 14 14 rfl u x28 x42 x56 h.x70 x84 h.x98 h.x112 h.x126 h.x140 h.x154 x168 x182 x196 h.x210
  let x101 := B fun u => h.t 14 87 rfl x14 u x188
  s1 h x91 x95 x94 x97 x99 x101

theorem s224 (h : Fixed r) : r 97=false → r 155=true → r 147=false → r 151=false → r 159=false → r 87=false → r 144=false → r 185=false → r 196=false → r 180=false → r 182=false → r 184=true → r 66=false → r 158=true → False :=
  fun x97 x155 x147 x151 x159 x87 x144 x185 x196 x180 x182 x184 x66 x158 =>
  let x160 := B fun u => h.t 136 24 rfl h.x136 u x184
  let x161 := B fun u => h.t 138 23 rfl h.x138 u x184
  let x172 := B fun u => h.t 138 17 rfl h.x138 x155 u
  let x204 := B fun u => h.t 106 49 rfl h.x106 x155 u
  let x188 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196 x204
  let x162 := B fun u => h.t 136 26 rfl h.x136 u x188
  let x163 := B fun u => h.t 142 21 rfl h.x142 u x184
  let x168 := B fun u => h.t 142 13 rfl h.x142 x155 u
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x171 := B fun u => h.t 158 13 rfl x158 u x184
  let x174 := B fun u => h.t 136 19 rfl h.x136 x155 u
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x68 := R fun u => h.l 68 8 rfl u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  let x56 := B fun u => h.t 56 64 rfl u h.x120 x184
  let x28 := B fun u => h.t 28 78 rfl u h.x106 x184
  let x177 := B fun u => s223 h u x155 x147 x151 x87 x196 x188 x68 x182 x161 x160 x66 x56 x28 x158 x171 x97
  let x183 := R fun u => h.l 144 3 rfl x144 x147 x150 h.x153 h.x156 x159 x162 h.x165 x168 x171 x174 x177 x180 u h.x186
  let x169 := B fun u => h.t 155 14 rfl x155 u x183
  let x173 := B fun u => h.t 158 15 rfl x158 u x188
  let x167 := R fun u => h.l 160 1 rfl x160 x161 x162 x163 h.x164 h.x165 h.x166 u x168 x169 h.x170 x171 x172 x173 x174
  let x89 := B fun u => h.t 89 47 rfl u h.x136 x183
  let x105 := B fun u => h.t 68 37 rfl x68 u h.x142
  let x145 := B fun u => h.t 106 39 rfl h.x106 u x184
  let x193 := B fun u => h.t 183 5 rfl x183 x188 u
  let x201 := R fun u => h.l 89 8 rfl x89 x97 x105 h.x113 h.x121 h.x129 h.x137 x145 h.x153 x161 x169 x177 x185 x193 u
  h.t 167 17 rfl x167 x184 x201

theorem s225 (h : Fixed r) : r 177=false → r 168=false → r 174=false → r 147=false → r 159=false → r 144=false → r 185=false → r 180=false → r 188=true → r 105=false → r 161=false → r 145=false → r 150=false → r 171=false → r 169=false → r 201=false → r 209=false → False :=
  fun x177 x168 x174 x147 x159 x144 x185 x180 x188 x105 x161 x145 x150 x171 x169 x201 x209 =>
  let x162 := B fun u => h.t 136 26 rfl h.x136 u x188
  let x183 := R fun u => h.l 144 3 rfl x144 x147 x150 h.x153 h.x156 x159 x162 h.x165 x168 x171 x174 x177 x180 u h.x186
  let x193 := R fun u => h.e 105 8 rfl x105 h.x113 h.x121 h.x129 h.x137 x145 h.x153 x161 x169 x177 x185 u x201 x209
  h.t 183 5 rfl x183 x188 x193

theorem s226 (h : Fixed r) : r 169=false → r 168=false → r 172=false → r 174=false → r 85=false → r 191=false → r 204=false → r 147=false → r 159=false → r 87=false → r 144=false → r 95=false → r 185=false → r 180=false → r 188=true → r 184=true → r 66=false → r 158=true → r 143=false → r 69=false → r 58=false → r 175=false → r 187=false → False :=
  fun x169 x168 x172 x174 x85 x191 x204 x147 x159 x87 x144 x95 x185 x180 x188 x184 x66 x158 x143 x69 x58 x175 x187 =>
  let x56 := B fun u => h.t 56 64 rfl u h.x120 x184
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x160 := B fun u => h.t 136 24 rfl h.x136 u x184
  let x173 := B fun u => h.t 158 15 rfl x158 u x188
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x68 := R fun u => h.l 68 8 rfl u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  let x105 := B fun u => h.t 68 37 rfl x68 u h.x142
  let x161 := B fun u => h.t 138 23 rfl h.x138 u x184
  let x145 := B fun u => h.t 106 39 rfl h.x106 u x184
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x171 := B fun u => h.t 158 13 rfl x158 u x184
  let x162 := B fun u => h.t 136 26 rfl h.x136 u x188
  let x163 := B fun u => h.t 138 25 rfl h.x138 u x188
  let x167 := R fun u => h.l 161 1 rfl x161 x162 x163 h.x164 h.x165 h.x166 u x168 x169 h.x170 x171 x172 x173 x174 x175
  let x201 := B fun u => h.t 167 17 rfl x167 x184 u
  let x209 := B fun u => h.t 167 21 rfl x167 x188 u
  let x177 := R fun u => s225 h u x168 x174 x147 x159 x144 x185 x180 x188 x105 x161 x145 x150 x171 x169 x201 x209
  let x199 := B fun u => h.t 177 11 rfl x177 x188 u
  let x212 := B fun u => h.t 142 35 rfl h.x142 x177 u
  let x43 := R fun u => h.l 30 13 rfl h.x30 u x56 x69 x82 x95 h.x108 h.x121 h.x134 x147 x160 x173 h.x186 x199 x212
  let x35 := B fun u => h.t 35 71 rfl u h.x106 x177
  let x61 := B fun u => h.t 61 58 rfl u h.x119 x177
  let x48 := R fun u => h.e 35 13 rfl x35 u x61 h.x74 x87 h.x100 h.x113 h.x126 h.x139 h.x152 h.x165 h.x178 x191 x204
  let x77 := B fun u => h.t 48 29 rfl x48 u h.x106
  let x88 := B fun u => h.t 88 48 rfl u h.x136 x184
  let x99 := B fun u => h.t 99 39 rfl u h.x138 x177
  let x176 := B fun u => h.t 158 9 rfl x158 x167 u
  let x55 := R fun u => h.l 55 11 rfl u x66 x77 x88 x99 h.x110 h.x121 h.x132 x143 h.x154 h.x165 x176 x187 h.x198 x209
  let x49 := B fun u => h.t 43 6 rfl x43 u x55
  let x67 := B fun u => h.t 43 12 rfl x43 x55 u
  let x94 := B fun u => h.t 68 26 rfl x68 u h.x120
  h.l 49 9 rfl x49 x58 x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175

set_option maxHeartbeats 800000 in
theorem s227 (h : Fixed r) : r 158=true → r 155=true → r 125=true → False :=
  fun x158 x155 x125 =>
  let x168 := B fun u => h.t 142 13 rfl h.x142 x155 u
  let x172 := B fun u => h.t 138 17 rfl h.x138 x155 u
  let x174 := B fun u => h.t 136 19 rfl h.x136 x155 u
  let x85 := B fun u => h.t 85 35 rfl u h.x120 x155
  let x191 := B fun u => h.t 119 36 rfl h.x119 x155 u
  let x204 := B fun u => h.t 106 49 rfl h.x106 x155 u
  let x147 := B fun u => h.t 136 11 rfl h.x136 u x158
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x95 := B fun u => h.t 95 30 rfl u x125 x155
  let x185 := B fun u => h.t 125 30 rfl x125 x155 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x188 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196 x204
  let x184 := R fun u => s221 h u x168 x172 x174 x85 x191 x204 x125 x180 x188
  let x66 := B fun u => h.t 66 59 rfl u x125 x184
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x68 := R fun u => h.l 68 8 rfl u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  let x182 := B fun u => h.t 68 57 rfl x68 x125 u
  let x97 := R fun u => s224 h u x155 x147 x151 x159 x87 x144 x185 x196 x180 x182 x184 x66 x158
  let x143 := B fun u => h.t 97 23 rfl x97 h.x120 u
  let x69 := B fun u => h.t 69 28 rfl u x97 x125
  let x58 := B fun u => h.t 58 39 rfl u x97 h.x136
  let x175 := B fun u => h.t 97 39 rfl x97 h.x136 u
  let x187 := B fun u => h.t 97 45 rfl x97 h.x142 u
  let x169 := R fun u => s226 h u x168 x172 x174 x85 x191 x204 x147 x159 x87 x144 x95 x185 x180 x188 x184 x66 x158 x143 x69 x58 x175 x187
  let x17 := B fun u => h.t 17 51 rfl u x68 h.x119
  let x160 := B fun u => h.t 136 24 rfl h.x136 u x184
  let x56 := B fun u => h.t 56 64 rfl u h.x120 x184
  let x173 := B fun u => h.t 158 15 rfl x158 u x188
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x199 := R fun u => s222 h x169 x147 x95 x17 x160 x56 x173 x82 u
  h.t 169 15 rfl x169 x184 x199

theorem s228 (h : Fixed r) : r 188=true → r 168=false → r 172=false → r 151=false → r 144=false → r 95=false → r 158=false → r 169=true → r 81=false → False :=
  fun x188 x168 x172 x151 x144 x95 x158 x169 x81 =>
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x88 := B fun u => h.t 88 50 rfl u h.x138 x188
  let x123 := R fun u => h.l 74 7 rfl h.x74 x81 x88 x95 h.x102 h.x109 h.x116 u h.x130 h.x137 x144 x151 x158 h.x165 x172
  let x150 := B fun u => h.t 150 19 rfl u x169 x188
  let x162 := B fun u => h.t 136 26 rfl h.x136 u x188
  let x160 := R fun u => h.l 144 2 rfl x144 h.x146 h.x148 x150 h.x152 h.x154 h.x156 x158 u x162 h.x164 h.x166 x168 h.x170 x172
  h.t 86 37 rfl x86 x123 x160

set_option maxHeartbeats 800000 in
theorem s229 (h : Fixed r) : r 169=true → r 155=true → r 125=true → False :=
  fun x169 x155 x125 =>
  let x172 := B fun u => h.t 138 17 rfl h.x138 x155 u
  let x168 := B fun u => h.t 142 13 rfl h.x142 x155 u
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x95 := B fun u => h.t 95 30 rfl u x125 x155
  let x158 := B fun u => s227 h u x155 x125
  let x81 := B fun u => h.t 81 44 rfl u x125 x169
  let x188 := B fun u => s228 h u x168 x172 x151 x144 x95 x158 x169 x81
  let x196 := B fun u => h.t 142 27 rfl h.x142 x169 u
  let x204 := B fun u => h.t 106 49 rfl h.x106 x155 u
  let x180 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 u x188 x196 x204
  let x60 := B fun u => h.t 60 60 rfl u h.x120 x180
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x150 := B fun u => h.t 120 30 rfl h.x120 u x180
  let x162 := B fun u => h.t 155 7 rfl x155 u x169
  let x174 := B fun u => h.t 136 19 rfl h.x136 x155 u
  let x160 := R fun u => h.l 146 2 rfl h.x146 h.x148 x150 h.x152 h.x154 h.x156 x158 u x162 h.x164 h.x166 x168 h.x170 x172 x174
  let x123 := B fun u => h.t 86 37 rfl x86 u x160
  let x88 := R fun u => h.l 74 7 rfl h.x74 x81 u x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151 x158 h.x165 x172
  let x84 := B fun u => h.t 84 2 rfl u x86 x88
  let x68 := R fun u => h.l 60 8 rfl x60 u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172
  let x51 := B fun u => h.t 51 37 rfl u x88 x125
  let x69 := B fun u => h.t 69 50 rfl u h.x119 x169
  let x78 := B fun u => h.t 78 41 rfl u h.x119 x160
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x141 := B fun u => h.t 141 14 rfl u x155 x169
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x182 := B fun u => h.t 138 22 rfl h.x138 x160 u
  let x190 := B fun u => h.t 120 35 rfl h.x120 x155 u
  let x202 := B fun u => h.t 136 33 rfl h.x136 x169 u
  let x194 := R fun u => h.l 146 4 rfl h.x146 x150 h.x154 x158 x162 h.x166 h.x170 x174 h.x178 x182 h.x186 x190 u h.x198 x202
  let x177 := B fun u => h.t 160 17 rfl x160 u x194
  let x105 := R fun u => h.l 51 9 rfl x51 x60 x69 x78 x87 h.x96 u h.x114 x123 h.x132 x141 x150 x159 x168 x177
  h.t 68 37 rfl x68 x105 h.x142

theorem s230 (h : Fixed r) : r 84=false → r 168=false → r 174=false → r 204=false → r 159=false → r 87=false → r 144=false → r 141=false → r 160=true → r 150=false → r 195=false → r 123=false → r 60=false → False :=
  fun x84 x168 x174 x204 x159 x87 x144 x141 x160 x150 x195 x123 x60 =>
  let x78 := B fun u => h.t 78 41 rfl u h.x119 x160
  let x68 := R fun u => h.l 52 8 rfl h.x52 x60 u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x105 := B fun u => h.t 68 37 rfl x68 u h.x142
  let x177 := R fun u => h.l 78 9 rfl x78 x87 h.x96 x105 h.x114 x123 h.x132 x141 x150 x159 x168 u h.x186 x195 x204
  let x94 := B fun u => h.t 68 26 rfl x68 u h.x120
  let x184 := B fun u => h.t 136 24 rfl h.x136 x160 u
  let x214 := B fun u => h.t 106 54 rfl h.x106 x160 u
  let x194 := R fun u => h.l 74 10 rfl h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 x184 u x204 x214
  h.t 160 17 rfl x160 x177 x194

theorem s231 (h : Fixed r) : r 180=true → r 168=false → r 174=false → r 204=false → r 125=true → r 95=false → r 160=true → False :=
  fun x180 x168 x174 x204 x125 x95 x160 =>
  let x60 := B fun u => h.t 60 60 rfl u h.x120 x180
  let x159 := B fun u => h.t 138 21 rfl h.x138 u x180
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x158 := B fun u => h.t 136 22 rfl h.x136 u x180
  let x182 := B fun u => h.t 138 22 rfl h.x138 x160 u
  let x176 := R fun u => h.l 98 6 rfl h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u x182
  let x141 := B fun u => h.t 106 35 rfl h.x106 u x176
  let x150 := B fun u => h.t 120 30 rfl h.x120 u x180
  let x195 := B fun u => h.t 125 35 rfl x125 x160 u
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x123 := B fun u => h.t 86 37 rfl x86 u x160
  let x84 := R fun u => s230 h u x168 x174 x204 x159 x87 x144 x141 x160 x150 x195 x123 x60
  let x88 := B fun u => h.t 84 2 rfl x84 x86 u
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x172 := B fun u => h.t 172 4 rfl u x176 x180
  let x179 := R fun u => h.l 88 7 rfl x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151 x158 h.x165 x172 u h.x186
  let x71 := B fun u => h.t 71 54 rfl u x125 x179
  let x82 := B fun u => h.t 82 2 rfl u x84 x86
  let x181 := B fun u => h.t 179 1 rfl x179 x180 u
  let x192 := B fun u => h.t 160 16 rfl x160 x176 u
  let x133 := B fun u => h.t 106 27 rfl h.x106 u x160
  let x155 := R fun u => s217 h u x133
  let x203 := B fun u => h.t 155 24 rfl x155 x179 u
  let x214 := B fun u => h.t 106 54 rfl h.x106 x160 u
  h.l 60 11 rfl x60 x71 x82 h.x93 h.x104 h.x115 h.x126 h.x137 h.x148 x159 h.x170 x181 x192 x203 x214

theorem s232 (h : Fixed r) : r 160=true → r 125=true → r 188=false → False :=
  fun x160 x125 x188 =>
  let x133 := B fun u => h.t 106 27 rfl h.x106 u x160
  let x155 := R fun u => s217 h u x133
  let x172 := B fun u => h.t 138 17 rfl h.x138 x155 u
  let x168 := B fun u => h.t 142 13 rfl h.x142 x155 u
  let x174 := B fun u => h.t 136 19 rfl h.x136 x155 u
  let x204 := B fun u => h.t 106 49 rfl h.x106 x155 u
  let x95 := B fun u => h.t 95 30 rfl u x125 x155
  let x180 := B fun u => s231 h u x168 x174 x204 x125 x95 x160
  let x84 := R fun u => h.l 76 8 rfl h.x76 u h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 x188
  let x48 := B fun u => h.t 48 36 rfl u x84 h.x120
  let x158 := B fun u => s227 h u x155 x125
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x88 := B fun u => h.t 84 2 rfl x84 x86 u
  let x123 := B fun u => h.t 86 37 rfl x86 u x160
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x179 := R fun u => h.l 88 7 rfl x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151 x158 h.x165 x172 u h.x186
  let x61 := B fun u => h.t 61 59 rfl u h.x120 x179
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x191 := B fun u => h.t 119 36 rfl h.x119 x155 u
  let x35 := R fun u => h.e 35 13 rfl u x48 x61 h.x74 x87 h.x100 h.x113 h.x126 h.x139 h.x152 h.x165 h.x178 x191 x204
  let x105 := B fun u => h.t 105 37 rfl u h.x142 x179
  let x182 := B fun u => h.t 138 22 rfl h.x138 x160 u
  let x176 := R fun u => h.l 104 6 rfl h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u x182 x188
  let x141 := B fun u => h.t 106 35 rfl h.x106 u x176
  let x150 := B fun u => h.t 150 5 rfl u x155 x160
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x195 := B fun u => h.t 125 35 rfl x125 x160 u
  let x196 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 x188 u x204
  let x213 := B fun u => h.t 179 17 rfl x179 x196 u
  let x177 := R fun u => h.l 87 9 rfl x87 h.x96 x105 h.x114 x123 h.x132 x141 x150 x159 x168 u h.x186 x195 x204 x213
  h.t 35 71 rfl x35 h.x106 x177

set_option maxHeartbeats 800000 in
theorem s233 (h : Fixed r) : r 123=false → r 133=false → r 125=true → r 188=false → r 150=false → r 162=true → False :=
  fun x123 x133 x125 x188 x150 x162 =>
  let x155 := R fun u => s217 h u x133
  let x158 := B fun u => s227 h u x155 x125
  let x182 := B fun u => h.t 142 20 rfl h.x142 x162 u
  let x176 := R fun u => h.l 104 6 rfl h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u x182 x188
  let x64 := B fun u => h.t 64 56 rfl u h.x120 x176
  let x172 := B fun u => h.t 138 17 rfl h.x138 x155 u
  let x88 := B fun u => h.t 88 37 rfl u x125 x162
  let x95 := B fun u => h.t 95 30 rfl u x125 x155
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  let x179 := R fun u => h.l 88 7 rfl x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151 x158 h.x165 x172 u h.x186
  let x196 := B fun u => h.t 162 17 rfl x162 x179 u
  let x204 := B fun u => h.t 120 42 rfl h.x120 x162 u
  let x180 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 u x188 x196 x204
  let x184 := B fun u => h.t 176 4 rfl x176 x180 u
  let x174 := B fun u => h.t 136 19 rfl h.x136 x155 u
  let x78 := B fun u => h.t 78 42 rfl u h.x120 x162
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x105 := B fun u => h.t 105 37 rfl u h.x142 x179
  let x141 := B fun u => h.t 120 21 rfl h.x120 u x162
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x168 := B fun u => h.t 142 13 rfl h.x142 x155 u
  let x81 := R fun u => h.l 74 7 rfl h.x74 u x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151 x158 h.x165 x172
  let x195 := B fun u => h.t 81 57 rfl x81 h.x138 u
  let x177 := R fun u => h.l 78 9 rfl x78 x87 h.x96 x105 h.x114 x123 h.x132 x141 x150 x159 x168 u h.x186 x195 x204
  let x63 := B fun u => h.t 63 57 rfl u h.x120 x177
  let x73 := B fun u => h.t 73 52 rfl u x125 x177
  let x83 := B fun u => h.t 83 36 rfl u h.x119 x155
  let x68 := R fun u => h.l 63 5 rfl x63 u x73 x78 x83 x88 h.x93 h.x98 h.x103 h.x108 h.x113 h.x118 x123 h.x128 x133
  let x60 := B fun u => h.t 60 60 rfl u h.x120 x180
  let x71 := B fun u => h.t 71 54 rfl u x125 x179
  let x181 := B fun u => h.t 177 2 rfl x177 x179 u
  let x192 := B fun u => h.t 162 15 rfl x162 x177 u
  let x203 := B fun u => h.t 155 24 rfl x155 x179 u
  let x214 := B fun u => h.t 138 38 rfl h.x138 x176 u
  let x82 := R fun u => h.l 60 11 rfl x60 x71 u h.x93 h.x104 h.x115 h.x126 h.x137 h.x148 x159 h.x170 x181 x192 x203 x214
  let x54 := B fun u => h.t 54 14 rfl u x68 x82
  let x35 := B fun u => h.t 35 71 rfl u h.x106 x177
  let x61 := B fun u => h.t 61 59 rfl u h.x120 x179
  let x191 := B fun u => h.t 119 36 rfl h.x119 x155 u
  let x48 := R fun u => h.e 35 13 rfl x35 u x61 h.x74 x87 h.x100 h.x113 h.x126 h.x139 h.x152 h.x165 h.x178 x191 x204
  let x84 := B fun u => h.t 48 36 rfl x48 u h.x120
  let x94 := B fun u => h.t 68 26 rfl x68 u h.x120
  s51 h x64 x184 x174 x54 x84 x144 x94

set_option maxHeartbeats 800000 in
theorem s234 (h : Fixed r) : r 150=false → r 133=false → r 125=true → r 188=false → False :=
  fun x150 x133 x125 x188 =>
  let x155 := R fun u => s217 h u x133
  let x158 := B fun u => s227 h u x155 x125
  let x160 := B fun u => s232 h u x125 x188
  let x168 := B fun u => h.t 142 13 rfl h.x142 x155 u
  let x172 := B fun u => h.t 138 17 rfl h.x138 x155 u
  let x174 := B fun u => h.t 136 19 rfl h.x136 x155 u
  let x162 := R fun u => h.l 146 2 rfl h.x146 h.x148 x150 h.x152 h.x154 h.x156 x158 x160 u h.x164 h.x166 x168 h.x170 x172 x174
  let x123 := R fun u => s233 h u x133 x125 x188 x150 x162
  let x84 := B fun u => h.t 84 39 rfl u x123 x162
  let x180 := R fun u => h.l 76 8 rfl h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 u x188
  let x60 := B fun u => h.t 60 60 rfl u h.x120 x180
  let x68 := R fun u => h.l 60 8 rfl x60 u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172
  let x16 := B fun u => h.t 16 52 rfl u x68 h.x120
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x64 := B fun u => h.t 64 56 rfl u h.x120 x176
  let x184 := B fun u => h.t 176 4 rfl x176 x180 u
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x94 := B fun u => h.t 68 26 rfl x68 u h.x120
  let x54 := R fun u => s51 h x64 x184 x174 u x84 x144 x94
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x22 := B fun u => h.t 22 32 rfl u x54 x86
  let x34 := B fun u => h.t 34 52 rfl u x86 h.x138
  let x40 := B fun u => h.t 40 14 rfl u x54 x68
  let x204 := B fun u => h.t 106 49 rfl h.x106 x155 u
  let x214 := B fun u => h.t 138 38 rfl h.x138 x176 u
  let x194 := R fun u => h.l 74 10 rfl h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 x184 u x204 x214
  let x46 := B fun u => h.t 46 74 rfl u h.x120 x194
  let x58 := B fun u => h.t 58 61 rfl u h.x119 x180
  let x82 := B fun u => h.t 54 14 rfl x54 x68 u
  let x88 := B fun u => h.t 88 37 rfl u x125 x162
  let x28 := R fun u => h.l 16 6 rfl x16 x22 u x34 x40 x46 h.x52 x58 x64 h.x70 h.x76 x82 x88 x94 h.x100
  let x49 := B fun u => h.t 49 37 rfl u x86 x123
  let x85 := B fun u => h.t 85 35 rfl u h.x120 x155
  let x67 := R fun u => h.l 40 9 rfl x40 x49 x58 u h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166
  h.t 28 39 rfl x28 x67 h.x106

set_option maxHeartbeats 800000 in
theorem s235 (h : Fixed r) : r 188=false → r 133=false → r 125=true → False :=
  fun x188 x133 x125 =>
  let x155 := R fun u => s217 h u x133
  let x158 := B fun u => s227 h u x155 x125
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x34 := B fun u => h.t 34 52 rfl u x86 h.x138
  let x172 := B fun u => h.t 138 17 rfl h.x138 x155 u
  let x150 := R fun u => s234 h u x133 x125 x188
  let x180 := B fun u => h.t 120 30 rfl h.x120 x150 u
  let x84 := R fun u => h.l 76 8 rfl h.x76 u h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 x188
  let x48 := B fun u => h.t 48 36 rfl u x84 h.x120
  let x62 := B fun u => h.t 62 44 rfl u h.x106 x150
  let x90 := B fun u => h.t 90 30 rfl u h.x120 x150
  let x160 := B fun u => s232 h u x125 x188
  let x174 := B fun u => h.t 136 19 rfl h.x136 x155 u
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x202 := B fun u => h.t 150 26 rfl x150 x176 u
  let x216 := B fun u => h.t 136 40 rfl h.x136 x176 u
  let x20 := R fun u => h.l 20 14 rfl u x34 x48 x62 h.x76 x90 h.x104 h.x118 h.x132 h.x146 x160 x174 x188 x202 x216
  let x81 := B fun u => h.t 20 61 rfl x20 u h.x142
  let x88 := B fun u => h.t 88 31 rfl u h.x119 x150
  let x95 := B fun u => h.t 95 30 rfl u x125 x155
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x162 := B fun u => h.t 138 12 rfl h.x138 x150 u
  let x163 := B fun u => h.t 150 13 rfl x150 u x176
  let x204 := B fun u => h.t 106 49 rfl h.x106 x155 u
  let x196 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 x188 u x204
  let x167 := B fun u => h.t 138 29 rfl h.x138 u x196
  let x168 := B fun u => h.t 142 13 rfl h.x142 x155 u
  let x169 := B fun u => s229 h u x155 x125
  let x161 := R fun u => h.l 156 1 rfl h.x156 h.x157 x158 x159 x160 u x162 x163 h.x164 h.x165 h.x166 x167 x168 x169 h.x170
  let x123 := B fun u => h.t 123 19 rfl u h.x142 x161
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  let x151 := B fun u => h.t 125 13 rfl x125 h.x138 u
  h.l 74 7 rfl h.x74 x81 x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151 x158 h.x165 x172

theorem s236 (h : Fixed r) : r 150=true → r 155=true → r 125=true → r 188=true → False :=
  fun x150 x155 x125 x188 =>
  let x158 := B fun u => h.t 142 8 rfl h.x142 x150 u
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x34 := B fun u => h.t 34 52 rfl u x86 h.x138
  let x162 := B fun u => h.t 136 26 rfl h.x136 u x188
  let x174 := B fun u => h.t 136 19 rfl h.x136 x155 u
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x172 := B fun u => h.t 138 17 rfl h.x138 x155 u
  let x180 := B fun u => h.t 120 30 rfl h.x120 x150 u
  let x68 := R fun u => h.l 68 8 rfl u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  let x182 := B fun u => h.t 68 57 rfl x68 x125 u
  let x190 := B fun u => h.t 120 35 rfl h.x120 x155 u
  let x194 := B fun u => h.t 106 44 rfl h.x106 x150 u
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x202 := B fun u => h.t 150 26 rfl x150 x176 u
  let x214 := B fun u => h.t 86 64 rfl x86 x150 u
  let x206 := R fun u => h.l 158 4 rfl x158 x162 h.x166 h.x170 x174 h.x178 x182 h.x186 x190 x194 h.x198 x202 u h.x210 x214
  let x44 := B fun u => h.t 44 81 rfl u x125 x206
  let x168 := B fun u => h.t 142 13 rfl h.x142 x155 u
  let x85 := B fun u => h.t 85 35 rfl u h.x120 x155
  let x191 := B fun u => h.t 119 36 rfl h.x119 x155 u
  let x204 := B fun u => h.t 106 49 rfl h.x106 x155 u
  let x184 := R fun u => s221 h u x168 x172 x174 x85 x191 x204 x125 x180 x188
  let x54 := B fun u => h.t 54 65 rfl u h.x119 x184
  let x64 := B fun u => h.t 64 56 rfl u h.x120 x176
  let x94 := B fun u => h.t 68 26 rfl x68 u h.x120
  let x144 := B fun u => h.t 106 19 rfl h.x106 x125 u
  h.l 34 10 rfl x34 x44 x54 x64 h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174

theorem s237 (h : Fixed r) : r 125=true → r 133=false → False :=
  fun x125 x133 =>
  let x155 := R fun u => s217 h u x133
  let x188 := R fun u => s235 h u x133 x125
  let x150 := B fun u => s236 h u x155 x125 x188
  let x158 := B fun u => s227 h u x155 x125
  let x162 := B fun u => h.t 136 26 rfl h.x136 u x188
  let x168 := B fun u => h.t 142 13 rfl h.x142 x155 u
  let x172 := B fun u => h.t 138 17 rfl h.x138 x155 u
  let x174 := B fun u => h.t 136 19 rfl h.x136 x155 u
  let x160 := R fun u => h.l 146 2 rfl h.x146 h.x148 x150 h.x152 h.x154 h.x156 x158 u x162 h.x164 h.x166 x168 h.x170 x172 x174
  let x85 := B fun u => h.t 85 35 rfl u h.x120 x155
  let x191 := B fun u => h.t 119 36 rfl h.x119 x155 u
  let x204 := B fun u => h.t 106 49 rfl h.x106 x155 u
  let x95 := B fun u => h.t 95 30 rfl u x125 x155
  let x180 := B fun u => s231 h u x168 x174 x204 x125 x95 x160
  let x184 := R fun u => s221 h u x168 x172 x174 x85 x191 x204 x125 x180 x188
  h.t 136 24 rfl h.x136 x160 x184

theorem s238 (h : Fixed r) : r 188=true → r 168=false → r 172=false → r 174=false → r 204=false → r 150=false → r 158=false → r 180=false → r 160=true → False :=
  fun x188 x168 x172 x174 x204 x150 x158 x180 x160 =>
  let x88 := B fun u => h.t 88 50 rfl u h.x138 x188
  let x182 := B fun u => h.t 138 22 rfl h.x138 x160 u
  let x176 := R fun u => h.l 98 6 rfl h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u x182
  let x64 := B fun u => h.t 64 56 rfl u h.x120 x176
  let x184 := B fun u => h.t 136 24 rfl h.x136 x160 u
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x144 := B fun u => h.t 144 16 rfl u x160 x176
  let x68 := R fun u => h.l 68 8 rfl u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  let x94 := B fun u => h.t 68 26 rfl x68 u h.x120
  let x54 := R fun u => s51 h x64 x184 x174 u x84 x144 x94
  let x95 := B fun u => h.t 54 41 rfl x54 u h.x136
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x123 := B fun u => h.t 86 37 rfl x86 u x160
  let x151 := B fun u => h.t 142 9 rfl h.x142 u x160
  let x81 := R fun u => h.l 74 7 rfl h.x74 u x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151 x158 h.x165 x172
  let x78 := B fun u => h.t 78 41 rfl u h.x119 x160
  let x87 := B fun u => h.t 68 19 rfl x68 u h.x106
  let x105 := B fun u => h.t 68 37 rfl x68 u h.x142
  let x141 := B fun u => h.t 106 35 rfl h.x106 u x176
  let x159 := B fun u => h.t 142 17 rfl h.x142 u x176
  let x214 := B fun u => h.t 106 54 rfl h.x106 x160 u
  let x194 := R fun u => h.l 74 10 rfl h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 x184 u x204 x214
  let x177 := B fun u => h.t 160 17 rfl x160 u x194
  let x195 := R fun u => h.l 78 9 rfl x78 x87 h.x96 x105 h.x114 x123 h.x132 x141 x150 x159 x168 x177 h.x186 u x204
  h.t 81 57 rfl x81 h.x138 x195

theorem s239 (h : Fixed r) : r 160=true → r 158=false → r 180=false → False :=
  fun x160 x158 x180 =>
  let x133 := B fun u => h.t 106 27 rfl h.x106 u x160
  let x155 := R fun u => s217 h u x133
  let x172 := B fun u => h.t 138 17 rfl h.x138 x155 u
  let x182 := B fun u => h.t 138 22 rfl h.x138 x160 u
  let x176 := R fun u => h.l 98 6 rfl h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u x182
  let x168 := B fun u => h.t 160 8 rfl x160 u x176
  let x174 := B fun u => h.t 136 19 rfl h.x136 x155 u
  let x204 := B fun u => h.t 106 49 rfl h.x106 x155 u
  let x150 := B fun u => h.t 150 5 rfl u x155 x160
  let x188 := B fun u => s238 h u x168 x172 x174 x204 x150 x158 x180 x160
  let x84 := R fun u => h.l 76 8 rfl h.x76 u h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 x188
  let x48 := B fun u => h.t 48 36 rfl u x84 h.x120
  let x196 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 x188 u x204
  let x88 := B fun u => h.t 88 54 rfl u h.x142 x196
  let x95 := B fun u => h.t 84 11 rfl x84 u h.x106
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x123 := B fun u => h.t 86 37 rfl x86 u x160
  let x144 := B fun u => h.t 144 16 rfl u x160 x176
  let x151 := B fun u => h.t 142 9 rfl h.x142 u x160
  let x179 := R fun u => h.l 88 7 rfl x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151 x158 h.x165 x172 u h.x186
  let x61 := B fun u => h.t 61 59 rfl u h.x120 x179
  let x81 := R fun u => h.l 74 7 rfl h.x74 u x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151 x158 h.x165 x172
  let x87 := B fun u => h.t 81 3 rfl x81 x84 u
  let x191 := B fun u => h.t 119 36 rfl h.x119 x155 u
  let x35 := R fun u => h.e 35 13 rfl u x48 x61 h.x74 x87 h.x100 h.x113 h.x126 h.x139 h.x152 h.x165 h.x178 x191 x204
  let x105 := B fun u => h.t 105 37 rfl u h.x142 x179
  let x141 := B fun u => h.t 106 35 rfl h.x106 u x176
  let x159 := B fun u => h.t 142 17 rfl h.x142 u x176
  let x195 := B fun u => h.t 81 57 rfl x81 h.x138 u
  let x213 := B fun u => h.t 179 17 rfl x179 x196 u
  let x177 := R fun u => h.l 87 9 rfl x87 h.x96 x105 h.x114 x123 h.x132 x141 x150 x159 x168 u h.x186 x195 x204 x213
  h.t 35 71 rfl x35 h.x106 x177

theorem s240 (h : Fixed r) : r 177=true → r 191=false → r 204=false → r 48=false → r 87=false → False :=
  fun x177 x191 x204 x48 x87 =>
  let x35 := B fun u => h.t 35 71 rfl u h.x106 x177
  let x61 := B fun u => h.t 61 58 rfl u h.x119 x177
  h.e 35 13 rfl x35 x48 x61 h.x74 x87 h.x100 h.x113 h.x126 h.x139 h.x152 h.x165 h.x178 x191 x204

theorem s241 (h : Fixed r) : r 67=true → r 133=false → r 141=false → r 149=false → r 84=true → r 105=false → False :=
  fun x67 x133 x141 x149 x84 x105 =>
  let x101 := B fun u => h.t 67 17 rfl x67 x84 u
  let x125 := B fun u => s237 h u x133
  let x145 := B fun u => h.t 67 39 rfl x67 h.x106 u
  h.l 101 4 rfl x101 x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157

theorem s242 (h : Fixed r) : r 105=false → r 133=false → r 150=false → r 159=false → r 141=false → r 149=false → r 78=false → r 84=true → r 123=false → r 144=true → r 87=false → False :=
  fun x105 x133 x150 x159 x141 x149 x78 x84 x123 x144 x87 =>
  let x155 := R fun u => s217 h u x133
  let x85 := B fun u => h.t 85 35 rfl u h.x120 x155
  let x168 := B fun u => h.t 120 24 rfl h.x120 x144 u
  let x191 := B fun u => h.t 119 36 rfl h.x119 x155 u
  let x204 := B fun u => h.t 84 60 rfl x84 x144 u
  let x48 := B fun u => h.t 48 36 rfl u x84 h.x120
  let x177 := B fun u => s240 h u x191 x204 x48 x87
  let x195 := R fun u => h.l 78 9 rfl x78 x87 h.x96 x105 h.x114 x123 h.x132 x141 x150 x159 x168 x177 h.x186 u x204
  let x89 := B fun u => h.t 89 53 rfl u h.x142 x195
  let x49 := B fun u => h.t 49 35 rfl u x84 h.x119
  let x67 := B fun u => s241 h u x133 x141 x149 x84 x105
  let x94 := B fun u => h.t 94 25 rfl u h.x119 x144
  let x175 := B fun u => h.t 155 20 rfl x155 u x195
  let x58 := R fun u => h.l 49 9 rfl x49 u x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175
  let x97 := B fun u => h.t 58 39 rfl x58 u h.x136
  let x101 := B fun u => h.t 58 43 rfl x58 u x144
  let x125 := B fun u => h.t 106 19 rfl h.x106 u x144
  h.l 85 4 rfl x85 x89 h.x93 x97 x101 x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141

theorem s243 (h : Fixed r) : r 87=false → r 133=false → r 150=false → r 86=true → r 159=false → r 141=false → r 160=false → r 149=false → r 78=false → r 84=true → r 123=false → r 167=false → r 144=true → False :=
  fun x87 x133 x150 x86 x159 x141 x160 x149 x78 x84 x123 x167 x144 =>
  let x49 := B fun u => h.t 49 35 rfl u x84 h.x119
  let x105 := R fun u => s242 h u x133 x150 x159 x141 x149 x78 x84 x123 x144 x87
  let x63 := B fun u => h.t 63 21 rfl u x84 x105
  let x68 := B fun u => h.t 68 38 rfl u h.x106 x144
  let x155 := R fun u => s217 h u x133
  let x83 := B fun u => h.t 83 36 rfl u h.x119 x155
  let x88 := B fun u => h.t 84 2 rfl x84 x86 u
  let x73 := R fun u => h.l 63 5 rfl x63 x68 u x78 x83 x88 h.x93 h.x98 h.x103 h.x108 h.x113 h.x118 x123 h.x128 x133
  let x60 := B fun u => h.t 60 13 rfl u x73 x86
  let x90 := B fun u => h.t 90 15 rfl u x105 h.x120
  let x125 := B fun u => h.t 106 19 rfl h.x106 u x144
  let x174 := B fun u => h.t 136 19 rfl h.x136 x155 u
  let x97 := R fun u => h.l 76 7 rfl h.x76 x83 x90 u h.x104 h.x111 h.x118 x125 h.x132 h.x139 h.x146 h.x153 x160 x167 x174
  let x71 := B fun u => h.t 71 13 rfl u x84 x97
  let x82 := B fun u => h.t 82 2 rfl u x84 x86
  let x135 := B fun u => h.t 105 15 rfl x105 h.x120 u
  let x127 := R fun u => h.l 121 1 rfl h.x121 h.x122 x123 h.x124 x125 h.x126 u h.x128 h.x129 h.x130 h.x131 h.x132 x133 h.x134 x135
  let x181 := B fun u => h.t 73 54 rfl x73 x127 u
  let x192 := B fun u => h.t 84 54 rfl x84 h.x138 u
  let x203 := B fun u => h.t 73 65 rfl x73 h.x138 u
  h.l 49 11 rfl x49 x60 x71 x82 h.x93 h.x104 h.x115 h.x126 h.x137 h.x148 x159 h.x170 x181 x192 x203

set_option maxHeartbeats 800000 in
theorem s244 (h : Fixed r) : r 180=false → r 133=false → r 150=false → r 158=false → False :=
  fun x180 x133 x150 x158 =>
  let x155 := R fun u => s217 h u x133
  let x172 := B fun u => h.t 138 17 rfl h.x138 x155 u
  let x160 := B fun u => s239 h u x158 x180
  let x168 := B fun u => h.t 142 13 rfl h.x142 x155 u
  let x174 := B fun u => h.t 136 19 rfl h.x136 x155 u
  let x162 := R fun u => h.l 146 2 rfl h.x146 h.x148 x150 h.x152 h.x154 h.x156 x158 x160 u h.x164 h.x166 x168 h.x170 x172 x174
  let x188 := B fun u => h.t 136 26 rfl h.x136 x162 u
  let x84 := R fun u => h.l 76 8 rfl h.x76 u h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 x188
  let x49 := B fun u => h.t 49 35 rfl u x84 h.x119
  let x83 := B fun u => h.t 83 36 rfl u h.x119 x155
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x159 := B fun u => h.t 142 17 rfl h.x142 u x176
  let x141 := B fun u => h.t 106 35 rfl h.x106 u x176
  let x149 := B fun u => h.t 136 13 rfl h.x136 u x162
  let x78 := B fun u => h.t 78 42 rfl u h.x120 x162
  let x123 := B fun u => h.t 84 39 rfl x84 u x162
  let x204 := B fun u => h.t 106 49 rfl h.x106 x155 u
  let x196 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 x188 u x204
  let x167 := B fun u => h.t 138 29 rfl h.x138 u x196
  let x88 := B fun u => h.t 88 54 rfl u h.x142 x196
  let x95 := B fun u => h.t 84 11 rfl x84 u h.x106
  let x151 := B fun u => h.t 106 45 rfl h.x106 u x196
  let x179 := B fun u => h.t 162 17 rfl x162 u x196
  let x144 := R fun u => h.l 88 7 rfl x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 u x151 x158 h.x165 x172 x179 h.x186
  let x87 := R fun u => s243 h u x133 x150 x86 x159 x141 x160 x149 x78 x84 x123 x167 x144
  let x90 := B fun u => h.t 84 3 rfl x84 x87 u
  let x125 := B fun u => s237 h u x133
  let x97 := R fun u => h.l 76 7 rfl h.x76 x83 x90 u h.x104 h.x111 h.x118 x125 h.x132 h.x139 h.x146 h.x153 x160 x167 x174
  let x58 := B fun u => h.t 58 39 rfl u x97 h.x136
  let x85 := B fun u => h.t 85 35 rfl u h.x120 x155
  let x94 := B fun u => h.t 94 25 rfl u h.x119 x144
  let x175 := B fun u => h.t 97 39 rfl x97 h.x136 u
  let x67 := R fun u => h.l 49 9 rfl x49 x58 u h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175
  let x105 := R fun u => s241 h x67 x133 x141 x149 x84 u
  h.t 67 19 rfl x67 x86 x105

theorem s245 (h : Fixed r) : r 162=true → r 133=false → r 86=true → r 184=false → r 161=false → r 60=false → r 58=false → False :=
  fun x162 x133 x86 x184 x161 x60 x58 =>
  let x125 := B fun u => s237 h u x133
  let x141 := B fun u => h.t 120 21 rfl h.x120 u x162
  let x149 := B fun u => h.t 136 13 rfl h.x136 u x162
  let x145 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 u x149 h.x153 h.x157 x161 h.x165
  let x127 := B fun u => h.t 127 9 rfl u h.x136 x145
  let x155 := R fun u => s217 h u x133
  let x135 := B fun u => h.t 135 10 rfl u x145 x155
  let x123 := R fun u => h.l 121 1 rfl h.x121 h.x122 u h.x124 x125 h.x126 x127 h.x128 h.x129 h.x130 h.x131 h.x132 x133 h.x134 x135
  let x49 := B fun u => h.t 49 37 rfl u x86 x123
  let x84 := B fun u => h.t 84 39 rfl u x123 x162
  let x172 := B fun u => h.t 138 17 rfl h.x138 x155 u
  let x68 := R fun u => h.l 60 8 rfl x60 u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172
  let x94 := B fun u => h.t 68 26 rfl x68 u h.x120
  let x67 := B fun u => h.t 67 39 rfl u h.x106 x145
  let x101 := B fun u => h.t 101 22 rfl u x123 x145
  let x105 := B fun u => h.t 68 37 rfl x68 u h.x142
  let x85 := B fun u => h.t 85 35 rfl u h.x120 x155
  let x97 := R fun u => s200 h x58 x49 x94 x67 u x101 x141 x125 x105 x133 x85
  s198 h x97 x67 x184 x94 x85

theorem s246 (h : Fixed r) : r 158=false → r 133=false → r 150=false → False :=
  fun x158 x133 x150 =>
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x180 := R fun u => s244 h u x133 x150 x158
  let x184 := B fun u => h.t 176 4 rfl x176 x180 u
  let x161 := B fun u => h.t 142 19 rfl h.x142 u x180
  let x60 := B fun u => h.t 60 60 rfl u h.x120 x180
  let x58 := B fun u => h.t 58 61 rfl u h.x119 x180
  let x162 := B fun u => s245 h u x133 x86 x184 x161 x60 x58
  let x155 := R fun u => s217 h u x133
  let x168 := B fun u => h.t 142 13 rfl h.x142 x155 u
  let x172 := B fun u => h.t 172 4 rfl u x176 x180
  let x174 := B fun u => h.t 136 19 rfl h.x136 x155 u
  let x160 := R fun u => h.l 146 2 rfl h.x146 h.x148 x150 h.x152 h.x154 h.x156 x158 u x162 h.x164 h.x166 x168 h.x170 x172 x174
  let x123 := B fun u => h.t 86 37 rfl x86 u x160
  let x125 := B fun u => s237 h u x133
  let x141 := B fun u => h.t 106 35 rfl h.x106 u x176
  let x149 := B fun u => h.t 138 11 rfl h.x138 u x160
  let x145 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 u x149 h.x153 h.x157 x161 h.x165
  let x127 := B fun u => h.t 127 9 rfl u h.x136 x145
  let x135 := B fun u => h.t 135 10 rfl u x145 x155
  h.l 121 1 rfl h.x121 h.x122 x123 h.x124 x125 h.x126 x127 h.x128 h.x129 h.x130 h.x131 h.x132 x133 h.x134 x135

theorem s247 (h : Fixed r) : r 145=true → r 133=false → r 123=false → False :=
  fun x145 x133 x123 =>
  let x125 := B fun u => s237 h u x133
  let x127 := B fun u => h.t 127 9 rfl u h.x136 x145
  let x135 := R fun u => h.l 121 1 rfl h.x121 h.x122 x123 h.x124 x125 h.x126 x127 h.x128 h.x129 h.x130 h.x131 h.x132 x133 h.x134 u
  let x155 := R fun u => s217 h u x133
  h.t 135 10 rfl x135 x145 x155

theorem s248 (h : Fixed r) : r 149=true → r 125=false → r 133=false → False :=
  fun x149 x125 x133 =>
  let x123 := B fun u => h.t 123 13 rfl u h.x136 x149
  let x127 := B fun u => h.t 127 11 rfl u h.x138 x149
  let x135 := B fun u => h.t 135 7 rfl u h.x142 x149
  h.l 121 1 rfl h.x121 h.x122 x123 h.x124 x125 h.x126 x127 h.x128 h.x129 h.x130 h.x131 h.x132 x133 h.x134 x135

set_option maxHeartbeats 800000 in
theorem s249 (h : Fixed r) : r 161=true → r 133=false → False :=
  fun x161 x133 =>
  let x155 := R fun u => s217 h u x133
  let x158 := B fun u => h.t 155 3 rfl x155 u x161
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x83 := B fun u => h.t 83 36 rfl u h.x119 x155
  let x150 := R fun u => s246 h x158 x133 u
  let x90 := B fun u => h.t 90 30 rfl u h.x120 x150
  let x125 := B fun u => s237 h u x133
  let x180 := B fun u => h.t 142 19 rfl h.x142 x161 u
  let x160 := B fun u => s239 h u x158 x180
  let x167 := B fun u => h.t 155 6 rfl x155 x161 u
  let x174 := B fun u => h.t 136 19 rfl h.x136 x155 u
  let x181 := B fun u => h.t 119 31 rfl h.x119 x150 u
  let x97 := R fun u => h.l 83 7 rfl x83 x90 u h.x104 h.x111 h.x118 x125 h.x132 h.x139 h.x146 h.x153 x160 x167 x174 x181
  let x58 := B fun u => h.t 58 39 rfl u x97 h.x136
  let x123 := B fun u => h.t 123 19 rfl u h.x142 x161
  let x135 := B fun u => h.t 120 15 rfl h.x120 u x150
  let x127 := R fun u => h.l 121 1 rfl h.x121 h.x122 x123 h.x124 x125 h.x126 u h.x128 h.x129 h.x130 h.x131 h.x132 x133 h.x134 x135
  let x67 := B fun u => h.t 67 30 rfl u x97 x127
  let x85 := B fun u => h.t 85 35 rfl u h.x120 x155
  let x175 := B fun u => h.t 97 39 rfl x97 h.x136 u
  let x184 := B fun u => h.t 138 23 rfl h.x138 x161 u
  let x94 := R fun u => h.l 58 9 rfl x58 x67 h.x76 x85 u h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184
  let x202 := B fun u => h.t 120 41 rfl h.x120 x161 u
  let x216 := B fun u => h.t 106 55 rfl h.x106 x161 u
  let x60 := R fun u => s146 h x86 x94 x67 x123 x160 x202 x216 u x174
  let x101 := B fun u => h.t 60 41 rfl x60 u h.x142
  let x11 := B fun u => h.t 11 75 rfl u x86 x161
  let x22 := B fun u => h.t 22 64 rfl u x86 x150
  let x33 := B fun u => h.t 33 64 rfl u x97 x161
  let x44 := B fun u => h.t 44 53 rfl u x97 x150
  let x66 := B fun u => h.t 66 20 rfl u x86 h.x106
  let x77 := B fun u => h.t 77 42 rfl u h.x119 x161
  let x88 := B fun u => h.t 88 31 rfl u h.x119 x150
  let x99 := B fun u => h.t 99 28 rfl u x127 x155
  let x143 := B fun u => h.t 136 7 rfl h.x136 u x150
  let x55 := R fun u => h.l 11 11 rfl x11 x22 x33 x44 u x66 x77 x88 x99 h.x110 h.x121 h.x132 x143 h.x154 h.x165
  let x105 := B fun u => h.t 55 50 rfl x55 u x155
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x141 := B fun u => h.t 106 35 rfl h.x106 u x176
  let x145 := B fun u => s247 h u x133 x123
  let x149 := B fun u => s248 h u x125 x133
  h.l 101 4 rfl x101 x105 h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 x145 x149 h.x153 h.x157

theorem s250 (h : Fixed r) : r 123=false → r 133=false → False :=
  fun x123 x133 =>
  let x125 := B fun u => s237 h u x133
  let x145 := B fun u => s247 h u x133 x123
  let x149 := B fun u => s248 h u x125 x133
  let x161 := B fun u => s249 h u x133
  let x141 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 u x145 x149 h.x153 h.x157 x161 h.x165
  let x155 := R fun u => s217 h u x133
  let x127 := B fun u => h.t 127 14 rfl u x141 x155
  let x135 := B fun u => h.t 135 3 rfl u h.x138 x141
  h.l 121 1 rfl h.x121 h.x122 x123 h.x124 x125 h.x126 x127 h.x128 h.x129 h.x130 h.x131 h.x132 x133 h.x134 x135

theorem s251 (h : Fixed r) : r 151=true → r 141=true → r 94=false → r 84=false → False :=
  fun x151 x141 x94 x84 =>
  let x176 := B fun u => h.t 106 35 rfl h.x106 x141 u
  let x182 := B fun u => h.t 120 31 rfl h.x120 x151 u
  let x158 := R fun u => h.l 98 6 rfl h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176 x182
  let x147 := B fun u => h.t 136 11 rfl h.x136 u x158
  let x133 := B fun u => h.t 133 9 rfl u h.x142 x151
  let x155 := R fun u => s214 h x94 x133 u
  let x159 := B fun u => h.t 151 4 rfl x151 x155 u
  let x123 := R fun u => s250 h u x133
  let x91 := B fun u => h.t 91 32 rfl u x123 x155
  let x95 := B fun u => h.t 95 28 rfl u x123 x151
  let x97 := B fun u => h.t 97 22 rfl u h.x119 x141
  let x99 := B fun u => h.t 99 21 rfl u h.x120 x141
  let x101 := R fun u => s1 h x91 x95 x94 x97 x99 u
  let x44 := R fun u => s7 h x84 x94 x147 x141 x159 x101 u x151
  h.t 44 57 rfl x44 x101 x158

theorem s252 (h : Fixed r) : r 141=true → r 133=false → False :=
  fun x141 x133 =>
  let x123 := R fun u => s250 h u x133
  let x155 := R fun u => s217 h u x133
  let x91 := B fun u => h.t 91 32 rfl u x123 x155
  let x97 := B fun u => h.t 97 22 rfl u h.x119 x141
  let x127 := B fun u => h.t 119 4 rfl h.x119 x123 u
  let x172 := B fun u => h.t 138 17 rfl h.x138 x155 u
  let x176 := B fun u => h.t 106 35 rfl h.x106 x141 u
  let x158 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x204 := B fun u => h.t 106 49 rfl h.x106 x155 u
  let x188 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196 x204
  let x94 := B fun u => h.t 94 47 rfl u x141 x188
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x151 := B fun u => s251 h u x141 x94 x84
  let x163 := B fun u => h.t 119 22 rfl h.x119 x141 u
  let x169 := B fun u => h.t 141 14 rfl x141 x155 u
  let x175 := B fun u => s0 h u x141
  let x145 := R fun u => h.l 91 6 rfl x91 x97 h.x103 h.x109 h.x115 h.x121 x127 x133 h.x139 u x151 h.x157 x163 x169 x175
  let x67 := B fun u => h.t 67 39 rfl u h.x106 x145
  let x85 := B fun u => h.t 85 35 rfl u h.x120 x155
  let x184 := B fun u => h.t 106 39 rfl h.x106 x145 u
  let x193 := B fun u => h.t 123 35 rfl x123 x158 u
  h.l 67 9 rfl x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184 x193

theorem s253 (h : Fixed r) : r 133=false → False :=
  fun x133 =>
  let x125 := B fun u => s237 h u x133
  let x123 := R fun u => s250 h u x133
  let x89 := B fun u => h.t 89 17 rfl u h.x106 x123
  let x141 := B fun u => s252 h u x133
  let x149 := B fun u => h.t 123 13 rfl x123 h.x136 u
  let x161 := B fun u => s249 h u x133
  let x145 := R fun u => h.l 109 4 rfl h.x109 h.x113 h.x117 h.x121 x125 h.x129 x133 h.x137 x141 u x149 h.x153 h.x157 x161 h.x165
  let x101 := B fun u => h.t 101 22 rfl u x123 x145
  let x67 := B fun u => h.t 67 39 rfl u h.x106 x145
  let x184 := B fun u => h.t 106 39 rfl h.x106 x145 u
  let x155 := R fun u => s217 h u x133
  let x172 := B fun u => h.t 138 17 rfl h.x138 x155 u
  let x150 := B fun u => h.t 145 5 rfl x145 u x155
  let x158 := R fun u => s246 h u x133 x150
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x204 := B fun u => h.t 106 49 rfl h.x106 x155 u
  let x188 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196 x204
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x174 := B fun u => h.t 136 19 rfl h.x136 x155 u
  let x193 := B fun u => h.t 123 35 rfl x123 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x68 := B fun u => s17 h u x133 x125 x89 x141 x101 x67 x184 x84 x174 x193 x54
  h.l 68 8 rfl x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180

theorem s254 (h : Fixed r) : r 143=true → False :=
  fun x143 =>
  let x133 := R fun u => s253 h u
  h.t 133 5 rfl x133 h.x138 x143

theorem s255 (h : Fixed r) : r 151=true → False :=
  fun x151 =>
  let x133 := R fun u => s253 h u
  h.t 133 9 rfl x133 h.x142 x151

theorem s256 (h : Fixed r) : r 107=true → False :=
  fun x107 =>
  let x133 := R fun u => s253 h u
  h.t 107 13 rfl x107 h.x120 x133

theorem s257 (h : Fixed r) : r 105=true → False :=
  fun x105 =>
  let x133 := R fun u => s253 h u
  h.t 105 14 rfl x105 h.x119 x133

theorem s258 (h : Fixed r) : r 147=true → False :=
  fun x147 =>
  let x133 := R fun u => s253 h u
  h.t 119 14 rfl h.x119 x133 x147

theorem s259 (h : Fixed r) : r 79=true → False :=
  fun x79 =>
  let x133 := R fun u => s253 h u
  h.t 79 27 rfl x79 h.x106 x133

theorem s260 (h : Fixed r) : r 160=true → False :=
  fun x160 =>
  let x133 := R fun u => s253 h u
  h.t 106 27 rfl h.x106 x133 x160

set_option maxHeartbeats 800000 in
theorem s261 (h : Fixed r) : r 145=true → r 123=true → r 168=false → r 172=false → r 174=false → r 85=false → r 158=true → r 188=true → r 94=false → False :=
  fun x145 x123 x168 x172 x174 x85 x158 x188 x94 =>
  let x89 := B fun u => h.t 89 17 rfl u h.x106 x123
  let x133 := R fun u => s253 h u
  let x67 := B fun u => h.t 67 39 rfl u h.x106 x145
  let x184 := B fun u => h.t 106 39 rfl h.x106 x145 u
  let x193 := B fun u => h.t 123 35 rfl x123 x158 u
  let x175 := R fun u => h.l 67 9 rfl x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 u x184 x193
  let x91 := B fun u => h.t 91 42 rfl u x133 x175
  let x95 := B fun u => h.t 95 25 rfl u h.x120 x145
  let x97 := B fun u => s198 h u x67 x184 x94 x85
  let x101 := B fun u => h.t 101 22 rfl u x123 x145
  let x105 := B fun u => s257 h u
  let x107 := B fun u => s256 h u
  let x99 := R fun u => h.l 89 2 rfl x89 x91 h.x93 x95 x97 u x101 h.x103 x105 x107 h.x109 h.x111 h.x113 h.x115 h.x117
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x68 := R fun u => h.l 68 8 rfl u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  let x144 := B fun u => h.t 68 38 rfl x68 h.x106 u
  let x204 := B fun u => h.t 68 68 rfl x68 h.x136 u
  let x214 := B fun u => s106 h x184 x85 x67 x94 u
  let x194 := R fun u => h.l 74 10 rfl h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 x184 u x204 x214
  let x4 := B fun u => h.t 4 95 rfl u x99 x194
  let x17 := B fun u => h.t 17 51 rfl u x68 h.x119
  let x160 := B fun u => s260 h u
  let x161 := B fun u => h.t 123 19 rfl x123 h.x142 u
  let x162 := B fun u => h.t 136 26 rfl h.x136 u x188
  let x163 := B fun u => h.t 138 25 rfl h.x138 u x188
  let x167 := B fun u => h.t 123 22 rfl x123 x145 u
  let x171 := B fun u => h.t 119 26 rfl h.x119 x145 u
  let x173 := B fun u => h.t 158 15 rfl x158 u x188
  let x169 := R fun u => h.l 160 1 rfl x160 x161 x162 x163 h.x164 h.x165 h.x166 x167 x168 u h.x170 x171 x172 x173 x174
  let x43 := B fun u => h.t 43 63 rfl u h.x106 x169
  let x56 := B fun u => h.t 56 43 rfl u x99 h.x142
  let x69 := B fun u => h.t 69 50 rfl u h.x119 x169
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x147 := B fun u => s258 h u
  h.l 4 13 rfl x4 x17 h.x30 x43 x56 x69 x82 x95 h.x108 h.x121 h.x134 x147 x160 x173 h.x186

set_option maxHeartbeats 800000 in
theorem s262 (h : Fixed r) : r 184=false → r 123=true → r 155=true → r 84=false → r 82=false → r 54=false → r 188=true → r 68=true → r 97=false → r 67=false → False :=
  fun x184 x123 x155 x84 x82 x54 x188 x68 x97 x67 =>
  let x174 := B fun u => h.t 136 19 rfl h.x136 x155 u
  let x144 := B fun u => h.t 68 38 rfl x68 h.x106 u
  let x94 := B fun u => h.t 68 26 rfl x68 u h.x120
  let x64 := R fun u => s51 h u x184 x174 x54 x84 x144 x94
  let x72 := B fun u => h.t 64 4 rfl x64 x68 u
  let x87 := B fun u => h.t 68 19 rfl x68 u h.x106
  let x107 := B fun u => s256 h u
  let x127 := B fun u => h.t 119 4 rfl h.x119 x123 u
  let x77 := R fun u => h.l 67 5 rfl x67 x72 u x82 x87 h.x92 x97 h.x102 x107 h.x112 h.x117 h.x122 x127 h.x132 h.x137
  let x135 := B fun u => h.t 77 29 rfl x77 h.x106 u
  let x58 := B fun u => h.t 58 65 rfl u x123 x188
  let x85 := B fun u => h.t 85 35 rfl u h.x120 x155
  let x175 := R fun u => h.l 58 9 rfl x58 x67 h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 u x184
  let x141 := B fun u => s0 h x175 u
  let x147 := B fun u => s258 h u
  let x83 := B fun u => h.t 83 36 rfl u h.x119 x155
  let x90 := B fun u => h.t 64 13 rfl x64 x77 u
  let x204 := B fun u => h.t 106 49 rfl h.x106 x155 u
  let x214 := B fun u => s106 h x184 x85 x67 x94 u
  let x194 := R fun u => h.l 74 10 rfl h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 x184 u x204 x214
  let x162 := B fun u => h.t 136 26 rfl h.x136 u x188
  let x88 := B fun u => h.t 88 50 rfl u h.x138 x188
  let x125 := B fun u => s220 h x194 u x162 x88 x84 x68 x184
  let x160 := B fun u => s260 h u
  let x167 := R fun u => h.l 76 7 rfl h.x76 x83 x90 x97 h.x104 h.x111 h.x118 x125 h.x132 h.x139 h.x146 h.x153 x160 u x174
  let x159 := B fun u => h.t 159 8 rfl u x167 x175
  let x171 := B fun u => h.t 167 4 rfl x167 u x175
  let x133 := R fun u => s253 h u
  let x177 := B fun u => h.t 133 22 rfl x133 x155 u
  let x183 := B fun u => h.t 167 8 rfl x167 x175 u
  let x189 := B fun u => h.t 77 56 rfl x77 x133 u
  let x195 := B fun u => h.t 77 59 rfl x77 h.x136 u
  let x201 := B fun u => h.t 175 13 rfl x175 x188 u
  let x207 := B fun u => h.t 77 65 rfl x77 h.x142 u
  let x213 := B fun u => h.t 175 19 rfl x175 x194 u
  h.l 129 6 rfl h.x129 x135 x141 x147 h.x153 x159 h.x165 x171 x177 x183 x189 x195 x201 x207 x213

theorem s263 (h : Fixed r) : r 184=true → r 123=true → r 144=false → r 168=false → r 174=false → r 177=false → r 158=true → r 125=false → r 162=false → r 97=false → False :=
  fun x184 x123 x144 x168 x174 x177 x158 x125 x162 x97 =>
  let x147 := B fun u => s258 h u
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x171 := B fun u => h.t 158 13 rfl x158 u x184
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x133 := R fun u => s253 h u
  let x183 := B fun u => h.t 133 25 rfl x133 x158 u
  let x159 := R fun u => h.l 144 3 rfl x144 x147 x150 h.x153 h.x156 u x162 h.x165 x168 x171 x174 x177 x180 x183 h.x186
  let x53 := B fun u => h.t 53 53 rfl u h.x106 x159
  let x62 := B fun u => h.t 62 61 rfl u x123 x184
  let x81 := B fun u => h.t 81 39 rfl u h.x120 x159
  let x89 := B fun u => h.t 89 17 rfl u h.x106 x123
  let x105 := B fun u => s257 h u
  let x145 := B fun u => h.t 106 39 rfl h.x106 u x184
  let x161 := B fun u => h.t 138 23 rfl h.x138 u x184
  let x185 := B fun u => h.t 133 26 rfl x133 x159 u
  let x193 := B fun u => h.t 123 35 rfl x123 x158 u
  let x169 := R fun u => h.l 81 8 rfl x81 x89 x97 x105 h.x113 h.x121 h.x129 h.x137 x145 h.x153 x161 u x177 x185 x193
  let x71 := B fun u => h.t 71 49 rfl u h.x120 x169
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x107 := B fun u => s256 h u
  let x143 := B fun u => s254 h u
  let x179 := B fun u => h.t 159 10 rfl x159 x169 u
  h.l 53 9 rfl x53 x62 x71 x80 x89 h.x98 x107 h.x116 x125 h.x134 x143 h.x152 x161 h.x170 x179

set_option maxHeartbeats 800000 in
theorem s264 (h : Fixed r) : r 97=false → r 123=true → r 141=false → r 155=true → r 84=false → r 158=true → False :=
  fun x97 x123 x141 x155 x84 x158 =>
  let x133 := R fun u => s253 h u
  let x144 := B fun u => h.t 133 11 rfl x133 u x155
  let x168 := B fun u => h.t 142 13 rfl h.x142 x155 u
  let x174 := B fun u => h.t 136 19 rfl h.x136 x155 u
  let x177 := B fun u => h.t 133 22 rfl x133 x155 u
  let x125 := B fun u => s227 h x158 x155 u
  let x172 := B fun u => h.t 138 17 rfl h.x138 x155 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x204 := B fun u => h.t 106 49 rfl h.x106 x155 u
  let x188 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196 x204
  let x162 := B fun u => h.t 136 26 rfl h.x136 u x188
  let x184 := B fun u => s263 h u x123 x144 x168 x174 x177 x158 x125 x162 x97
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x68 := R fun u => h.l 68 8 rfl u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  let x67 := R fun u => s262 h x184 x123 x155 x84 x82 x54 x188 x68 x97 u
  let x11 := B fun u => h.t 11 56 rfl u x67 x123
  let x24 := B fun u => h.t 24 82 rfl u h.x106 x188
  let x85 := B fun u => h.t 85 35 rfl u h.x120 x155
  let x94 := B fun u => h.t 68 26 rfl x68 u h.x120
  let x193 := B fun u => h.t 123 35 rfl x123 x158 u
  let x64 := R fun u => s51 h u x184 x174 x54 x84 x144 x94
  let x202 := B fun u => h.t 64 69 rfl x64 x133 u
  let x175 := R fun u => h.l 76 9 rfl h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 u x184 x193 x202
  let x37 := B fun u => h.t 37 69 rfl u h.x106 x175
  let x50 := B fun u => h.t 50 69 rfl u h.x119 x188
  let x63 := B fun u => h.t 63 56 rfl u h.x119 x175
  let x89 := B fun u => h.t 89 17 rfl u h.x106 x123
  let x147 := B fun u => s258 h u
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x171 := B fun u => h.t 67 52 rfl x67 h.x119 u
  let x183 := B fun u => h.t 133 25 rfl x133 x158 u
  let x159 := R fun u => h.l 144 3 rfl x144 x147 x150 h.x153 h.x156 u x162 h.x165 x168 x171 x174 x177 x180 x183 h.x186
  let x167 := B fun u => h.t 159 8 rfl x159 u x175
  h.l 11 13 rfl x11 x24 x37 x50 x63 h.x76 x89 h.x102 h.x115 h.x128 x141 h.x154 x167 x180 x193

theorem s265 (h : Fixed r) : r 184=false → r 144=false → r 174=false → r 85=false → r 84=false → r 193=false → r 54=false → r 94=false → r 175=false → False :=
  fun x184 x144 x174 x85 x84 x193 x54 x94 x175 =>
  let x64 := R fun u => s51 h u x184 x174 x54 x84 x144 x94
  let x133 := R fun u => s253 h u
  let x202 := R fun u => h.l 76 9 rfl h.x76 x85 x94 h.x103 h.x112 h.x121 h.x130 h.x139 h.x148 h.x157 h.x166 x175 x184 x193 u
  h.t 64 69 rfl x64 x133 x202

set_option maxHeartbeats 800000 in
theorem s266 (h : Fixed r) : r 158=true → r 123=true → r 141=false → r 155=true → r 84=false → False :=
  fun x158 x123 x141 x155 x84 =>
  let x133 := R fun u => s253 h u
  let x144 := B fun u => h.t 133 11 rfl x133 u x155
  let x174 := B fun u => h.t 136 19 rfl h.x136 x155 u
  let x85 := B fun u => h.t 85 35 rfl u h.x120 x155
  let x193 := B fun u => h.t 123 35 rfl x123 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x172 := B fun u => h.t 138 17 rfl h.x138 x155 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x68 := R fun u => h.l 68 8 rfl u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  let x94 := B fun u => h.t 68 26 rfl x68 u h.x120
  let x97 := R fun u => s264 h u x123 x141 x155 x84 x158
  let x175 := B fun u => h.t 97 39 rfl x97 h.x136 u
  let x184 := R fun u => s265 h u x144 x174 x85 x84 x193 x54 x94 x175
  let x62 := B fun u => h.t 62 61 rfl u x123 x184
  let x71 := B fun u => h.t 71 26 rfl u x97 x123
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x89 := B fun u => h.t 89 17 rfl u h.x106 x123
  let x107 := B fun u => s256 h u
  let x125 := B fun u => s227 h x158 x155 u
  let x143 := B fun u => s254 h u
  let x161 := B fun u => h.t 123 19 rfl x123 h.x142 u
  let x179 := B fun u => h.t 97 41 rfl x97 h.x138 u
  let x53 := R fun u => h.l 53 9 rfl u x62 x71 x80 x89 h.x98 x107 h.x116 x125 h.x134 x143 h.x152 x161 h.x170 x179
  let x147 := B fun u => s258 h u
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x204 := B fun u => h.t 106 49 rfl h.x106 x155 u
  let x188 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196 x204
  let x162 := B fun u => h.t 136 26 rfl h.x136 u x188
  let x168 := B fun u => h.t 142 13 rfl h.x142 x155 u
  let x171 := B fun u => h.t 158 13 rfl x158 u x184
  let x177 := B fun u => h.t 133 22 rfl x133 x155 u
  let x183 := B fun u => h.t 133 25 rfl x133 x158 u
  let x159 := R fun u => h.l 144 3 rfl x144 x147 x150 h.x153 h.x156 u x162 h.x165 x168 x171 x174 x177 x180 x183 h.x186
  h.t 53 53 rfl x53 h.x106 x159

theorem s267 (h : Fixed r) : r 84=false → r 123=true → r 141=false → r 155=true → False :=
  fun x84 x123 x141 x155 =>
  let x158 := B fun u => s266 h u x123 x141 x155 x84
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x159 := B fun u => h.t 142 17 rfl h.x142 u x176
  let x160 := B fun u => s260 h u
  let x161 := B fun u => h.t 123 19 rfl x123 h.x142 u
  let x172 := B fun u => h.t 138 17 rfl h.x138 x155 u
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x133 := R fun u => s253 h u
  let x180 := B fun u => h.t 86 47 rfl x86 x133 u
  let x188 := R fun u => h.l 76 8 rfl h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u
  let x162 := B fun u => h.t 136 26 rfl h.x136 u x188
  let x163 := B fun u => h.t 138 25 rfl h.x138 u x188
  let x168 := B fun u => h.t 142 13 rfl h.x142 x155 u
  let x174 := B fun u => h.t 136 19 rfl h.x136 x155 u
  let x150 := R fun u => h.l 146 2 rfl h.x146 h.x148 u h.x152 h.x154 h.x156 x158 x160 x162 h.x164 h.x166 x168 h.x170 x172 x174
  let x167 := B fun u => h.t 133 17 rfl x133 x150 u
  let x169 := B fun u => h.t 150 19 rfl x150 u x188
  h.l 156 1 rfl h.x156 h.x157 x158 x159 x160 x161 x162 x163 h.x164 h.x165 h.x166 x167 x168 x169 h.x170

theorem s268 (h : Fixed r) : r 158=false → r 161=false → r 144=false → r 168=false → r 172=false → r 204=false → r 162=false → r 188=false → False :=
  fun x158 x161 x144 x168 x172 x204 x162 x188 =>
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  let x159 := B fun u => h.t 142 17 rfl h.x142 u x176
  let x160 := B fun u => s260 h u
  let x150 := R fun u => h.l 144 2 rfl x144 h.x146 h.x148 u h.x152 h.x154 h.x156 x158 x160 x162 h.x164 h.x166 x168 h.x170 x172
  let x163 := B fun u => h.t 150 13 rfl x150 u x176
  let x133 := R fun u => s253 h u
  let x167 := B fun u => h.t 133 17 rfl x133 x150 u
  let x169 := R fun u => h.l 156 1 rfl h.x156 h.x157 x158 x159 x160 x161 x162 x163 h.x164 h.x165 h.x166 x167 x168 u h.x170
  let x86 := R fun u => h.l 86 6 rfl u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170
  let x180 := B fun u => h.t 86 47 rfl x86 x133 u
  let x196 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 x188 u x204
  h.t 142 27 rfl h.x142 x169 x196

theorem s269 (h : Fixed r) : r 144=false → r 168=false → r 161=false → r 172=false → r 204=false → r 162=false → r 188=false → False :=
  fun x144 x168 x161 x172 x204 x162 x188 =>
  let x158 := R fun u => s268 h u x161 x144 x168 x172 x204 x162 x188
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 x188 x196 x204

theorem s270 (h : Fixed r) : r 155=true → r 123=true → r 141=false → False :=
  fun x155 x123 x141 =>
  let x84 := R fun u => s267 h u x123 x141 x155
  let x133 := R fun u => s253 h u
  let x144 := B fun u => h.t 133 11 rfl x133 u x155
  let x168 := B fun u => h.t 142 13 rfl h.x142 x155 u
  let x161 := B fun u => h.t 123 19 rfl x123 h.x142 u
  let x172 := B fun u => h.t 138 17 rfl h.x138 x155 u
  let x204 := B fun u => h.t 106 49 rfl h.x106 x155 u
  let x162 := B fun u => h.t 84 39 rfl x84 x123 u
  let x188 := R fun u => s269 h x144 x168 x161 x172 x204 x162 u
  h.t 84 52 rfl x84 h.x136 x188

theorem s271 (h : Fixed r) : r 158=true → r 149=false → r 155=false → r 144=false → r 66=false → r 40=false → r 86=true → False :=
  fun x158 x149 x155 x144 x66 x40 x86 =>
  let x14 := B fun u => h.t 14 72 rfl u x86 x158
  let x53 := B fun u => h.t 53 33 rfl u x86 h.x119
  let x79 := B fun u => s259 h u
  let x105 := B fun u => s257 h u
  let x133 := R fun u => s253 h u
  let x183 := B fun u => h.t 133 25 rfl x133 x158 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x27 := R fun u => h.l 14 13 rfl x14 u x40 x53 x66 x79 h.x92 x105 h.x118 h.x131 x144 h.x157 h.x170 x183 x196
  let x143 := B fun u => s254 h u
  let x147 := B fun u => s258 h u
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x151 := B fun u => s255 h u
  let x145 := R fun u => h.l 143 1 rfl x143 x144 u h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157
  h.t 27 59 rfl x27 x86 x145

theorem s272 (h : Fixed r) : r 158=false → r 123=true → r 155=false → False :=
  fun x158 x123 x155 =>
  let x147 := B fun u => s258 h u
  let x149 := B fun u => h.t 123 13 rfl x123 h.x136 u
  let x133 := R fun u => s253 h u
  let x143 := B fun u => s254 h u
  let x161 := B fun u => h.t 123 19 rfl x123 h.x142 u
  let x167 := R fun u => h.l 128 3 rfl h.x128 h.x131 h.x134 h.x137 h.x140 x143 h.x146 x149 h.x152 x155 x158 x161 h.x164 u h.x170
  let x150 := B fun u => h.t 133 17 rfl x133 u x167
  let x151 := B fun u => s255 h u
  let x160 := B fun u => s260 h u
  let x159 := R fun u => h.l 147 1 rfl x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 u x160 x161
  let x176 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 u
  h.t 142 17 rfl h.x142 x159 x176

theorem s273 (h : Fixed r) : r 188=false → r 149=false → r 155=false → r 158=true → r 144=false → False :=
  fun x188 x149 x155 x158 x144 =>
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x68 := B fun u => s201 h u x180 x196 x188
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x86 := R fun u => h.l 68 6 rfl x68 h.x74 x80 u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152
  let x14 := B fun u => h.t 14 72 rfl u x86 x158
  let x143 := B fun u => s254 h u
  let x147 := B fun u => s258 h u
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x151 := B fun u => s255 h u
  let x145 := R fun u => h.l 143 1 rfl x143 x144 u h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x27 := B fun u => h.t 27 59 rfl u x86 x145
  let x53 := B fun u => h.t 53 33 rfl u x86 h.x119
  let x66 := B fun u => h.t 66 20 rfl u x86 h.x106
  let x79 := B fun u => s259 h u
  let x105 := B fun u => s257 h u
  let x133 := R fun u => s253 h u
  let x183 := B fun u => h.t 133 25 rfl x133 x158 u
  let x40 := R fun u => h.l 14 13 rfl x14 x27 u x53 x66 x79 h.x92 x105 h.x118 h.x131 x144 h.x157 h.x170 x183 x196
  let x204 := B fun u => h.t 86 59 rfl x86 x145 u
  let x172 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 u x180 x188 x196 x204
  h.t 40 66 rfl x40 h.x106 x172

theorem s274 (h : Fixed r) : r 172=true → r 149=false → r 158=true → r 144=false → False :=
  fun x172 x149 x158 x144 =>
  let x155 := B fun u => h.t 138 17 rfl h.x138 u x172
  let x66 := B fun u => h.t 66 53 rfl u h.x119 x172
  let x40 := B fun u => h.t 40 66 rfl u h.x106 x172
  let x68 := B fun u => h.t 68 52 rfl u h.x120 x172
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x86 := R fun u => h.l 68 6 rfl x68 h.x74 x80 u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152
  s271 h x158 x149 x155 x144 x66 x40 x86

theorem s275 (h : Fixed r) : r 144=false → r 123=true → r 155=false → False :=
  fun x144 x123 x155 =>
  let x149 := B fun u => h.t 123 13 rfl x123 h.x136 u
  let x158 := R fun u => s272 h u x123 x155
  let x188 := R fun u => s273 h u x149 x155 x158 x144
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x172 := B fun u => s274 h u x149 x158 x144
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x68 := R fun u => h.l 68 8 rfl u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  let x94 := B fun u => h.t 68 26 rfl x68 u h.x120
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x143 := B fun u => s254 h u
  let x147 := B fun u => s258 h u
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x151 := B fun u => s255 h u
  let x145 := R fun u => h.l 143 1 rfl x143 x144 u h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x184 := B fun u => h.t 106 39 rfl h.x106 x145 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x204 := B fun u => h.t 68 68 rfl x68 h.x136 u
  let x64 := R fun u => s16 h u x94 x184 x144 x84 x174 x54 x204
  let x85 := B fun u => h.t 64 21 rfl x64 u h.x106
  let x168 := R fun u => s261 h x145 x123 u x172 x174 x85 x158 x188 x94
  let x194 := B fun u => h.t 142 26 rfl h.x142 x168 u
  let x67 := B fun u => h.t 67 39 rfl u h.x106 x145
  let x214 := B fun u => s106 h x184 x85 x67 x94 u
  h.l 74 10 rfl h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 x184 x194 x204 x214

theorem s276 (h : Fixed r) : r 155=false → r 123=true → False :=
  fun x155 x123 =>
  let x144 := R fun u => s275 h u x123 x155
  let x158 := R fun u => s272 h u x123 x155
  let x172 := B fun u => h.t 144 14 rfl x144 x158 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x68 := B fun u => h.t 68 38 rfl u h.x106 x144
  let x84 := R fun u => h.l 68 8 rfl x68 h.x76 u h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  let x188 := B fun u => h.t 84 52 rfl x84 h.x136 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x204 := B fun u => h.t 84 60 rfl x84 x144 u
  h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 x188 x196 x204

theorem s277 (h : Fixed r) : r 123=true → False :=
  fun x123 =>
  let x133 := R fun u => s253 h u
  let x155 := R fun u => s276 h u x123
  let x144 := B fun u => h.t 133 11 rfl x133 u x155
  let x168 := B fun u => h.t 142 13 rfl h.x142 x155 u
  let x174 := B fun u => h.t 136 19 rfl h.x136 x155 u
  let x177 := B fun u => h.t 133 22 rfl x133 x155 u
  let x141 := R fun u => s270 h x155 x123 u
  let x176 := B fun u => h.t 106 35 rfl h.x106 x141 u
  let x158 := R fun u => h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176
  let x125 := B fun u => h.t 125 8 rfl u x133 x141
  let x162 := B fun u => h.t 120 21 rfl h.x120 x141 u
  let x97 := B fun u => h.t 97 22 rfl u h.x119 x141
  let x184 := B fun u => s263 h u x123 x144 x168 x174 x177 x158 x125 x162 x97
  let x85 := B fun u => h.t 85 35 rfl u h.x120 x155
  let x161 := B fun u => h.t 123 19 rfl x123 h.x142 u
  let x172 := B fun u => h.t 138 17 rfl h.x138 x155 u
  let x204 := B fun u => h.t 106 49 rfl h.x106 x155 u
  let x188 := R fun u => s269 h x144 x168 x161 x172 x204 x162 u
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x193 := B fun u => h.t 123 35 rfl x123 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x94 := B fun u => h.t 94 47 rfl u x141 x188
  let x175 := B fun u => s0 h u x141
  s265 h x184 x144 x174 x85 x84 x193 x54 x94 x175

theorem s278 (h : Fixed r) : r 95=true → r 155=true → r 87=false → r 61=false → False :=
  fun x95 x155 x87 x61 =>
  let x48 := B fun u => h.t 48 47 rfl u x95 h.x142
  let x191 := B fun u => h.t 119 36 rfl h.x119 x155 u
  let x204 := B fun u => h.t 106 49 rfl h.x106 x155 u
  let x35 := R fun u => h.e 35 13 rfl u x48 x61 h.x74 x87 h.x100 h.x113 h.x126 h.x139 h.x152 h.x165 h.x178 x191 x204
  h.t 35 60 rfl x35 x95 x155

theorem s279 (h : Fixed r) : r 194=true → r 158=true → r 144=false → r 204=false → r 188=true → r 68=true → r 184=false → False :=
  fun x194 x158 x144 x204 x188 x68 x184 =>
  let x44 := B fun u => h.t 44 75 rfl u h.x119 x194
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x94 := B fun u => h.t 68 26 rfl x68 u h.x120
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x64 := R fun u => h.l 44 10 rfl x44 x54 u h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 x184
  let x78 := B fun u => h.t 78 58 rfl u h.x136 x194
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x88 := B fun u => h.t 88 50 rfl u h.x138 x188
  let x90 := B fun u => h.t 90 52 rfl u h.x142 x194
  let x86 := R fun u => h.l 74 2 rfl h.x74 h.x76 x78 x80 x82 x84 u x88 x90 h.x92 x94 h.x96 h.x98 h.x100 h.x102
  let x42 := B fun u => h.t 42 22 rfl u x64 x86
  let x168 := B fun u => h.t 142 26 rfl h.x142 u x194
  let x182 := B fun u => h.t 182 6 rfl u x188 x194
  let x56 := R fun u => s218 h x158 x168 x204 x144 x88 x84 x68 x182 x184 x90 x78 u
  let x48 := B fun u => h.t 48 8 rfl u x56 x64
  let x60 := B fun u => h.t 60 4 rfl u x64 x68
  let x66 := B fun u => h.t 64 2 rfl x64 u x68
  let x133 := R fun u => s253 h u
  let x72 := B fun u => h.t 72 61 rfl u x133 x194
  h.l 30 6 rfl h.x30 h.x36 x42 x48 x54 x60 x66 x72 x78 x84 x90 h.x96 h.x102 h.x108 h.x114

set_option maxHeartbeats 800000 in
theorem s280 (h : Fixed r) : r 184=false → r 158=true → r 144=false → r 168=false → r 172=false → r 177=false → r 85=false → r 204=false → False :=
  fun x184 x158 x144 x168 x172 x177 x85 x204 =>
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x188 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196 x204
  let x173 := B fun u => h.t 158 15 rfl x158 u x188
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x68 := R fun u => h.l 68 8 rfl u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  let x94 := B fun u => h.t 68 26 rfl x68 u h.x120
  let x194 := B fun u => s279 h u x158 x144 x204 x188 x68 x184
  let x214 := R fun u => h.l 74 10 rfl h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 x184 x194 x204 u
  let x175 := B fun u => h.t 136 39 rfl h.x136 u x214
  let x176 := B fun u => h.t 138 38 rfl h.x138 u x214
  let x64 := R fun u => h.l 64 10 rfl u h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 x184 x194 x204
  let x60 := B fun u => h.t 60 4 rfl u x64 x68
  let x141 := B fun u => h.t 68 73 rfl x68 u x214
  let x105 := B fun u => s257 h u
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x67 := R fun u => s106 h x184 x85 u x94 x214
  let x69 := B fun u => h.t 67 1 rfl x67 x68 u
  let x123 := B fun u => s277 h u
  let x133 := R fun u => s253 h u
  let x78 := B fun u => h.t 78 55 rfl u x133 x188
  let x159 := R fun u => s192 h x60 x141 x105 x150 u x84 x168 x69 x123 x177 x78
  let x167 := B fun u => h.t 120 47 rfl h.x120 u x214
  let x171 := B fun u => h.t 67 52 rfl x67 h.x119 u
  let x169 := R fun u => h.l 164 1 rfl h.x164 h.x165 h.x166 x167 x168 u h.x170 x171 x172 x173 x174 x175 x176 x177 h.x178
  let x179 := B fun u => h.t 159 10 rfl x159 x169 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x193 := R fun u => s265 h x184 x144 x174 x85 x84 u x54 x94 x175
  let x181 := B fun u => h.t 169 12 rfl x169 u x193
  let x182 := B fun u => h.t 136 23 rfl h.x136 x159 u
  let x183 := B fun u => h.t 133 25 rfl x133 x158 u
  let x185 := B fun u => h.t 133 26 rfl x133 x159 u
  h.l 172 1 rfl x172 x173 x174 x175 x176 x177 h.x178 x179 x180 x181 x182 x183 x184 x185 h.x186

theorem s281 (h : Fixed r) : r 167=false → r 174=false → r 82=false → r 155=true → r 161=false → r 125=false → r 173=false → r 163=false → r 162=false → r 87=false → r 17=false → r 171=false → r 56=false → r 199=false → r 175=false → False :=
  fun x167 x174 x82 x155 x161 x125 x173 x163 x162 x87 x17 x171 x56 x199 x175 =>
  let x168 := B fun u => h.t 142 13 rfl h.x142 x155 u
  let x172 := B fun u => h.t 138 17 rfl h.x138 x155 u
  let x169 := R fun u => h.l 161 1 rfl x161 x162 x163 h.x164 h.x165 h.x166 x167 x168 u h.x170 x171 x172 x173 x174 x175
  let x147 := B fun u => s258 h u
  let x160 := B fun u => s260 h u
  let x95 := R fun u => s222 h x169 x147 u x17 x160 x56 x173 x82 x199
  let x61 := R fun u => s278 h x95 x155 x87 u
  let x83 := B fun u => h.t 83 36 rfl u h.x119 x155
  let x133 := R fun u => s253 h u
  let x97 := B fun u => h.t 97 36 rfl u x133 x169
  let x90 := R fun u => h.l 76 7 rfl h.x76 x83 u x97 h.x104 h.x111 h.x118 x125 h.x132 h.x139 h.x146 h.x153 x160 x167 x174
  h.t 61 29 rfl x61 x90 h.x119

theorem s282 (h : Fixed r) : r 169=true → r 82=false → r 155=true → r 173=false → r 17=false → r 213=false → r 56=false → r 81=false → r 199=false → r 201=false → r 45=false → False :=
  fun x169 x82 x155 x173 x17 x213 x56 x81 x199 x201 x45 =>
  let x43 := B fun u => h.t 43 63 rfl u h.x106 x169
  let x69 := B fun u => h.t 69 50 rfl u h.x119 x169
  let x147 := B fun u => s258 h u
  let x160 := B fun u => s260 h u
  let x95 := R fun u => h.l 17 13 rfl x17 h.x30 x43 x56 x69 x82 u h.x108 h.x121 h.x134 x147 x160 x173 h.x186 x199
  let x57 := B fun u => h.t 57 49 rfl u h.x106 x155
  let x105 := B fun u => s257 h u
  let x141 := B fun u => h.t 141 14 rfl u x155 x169
  let x133 := R fun u => s253 h u
  let x177 := B fun u => h.t 133 22 rfl x133 x155 u
  let x189 := R fun u => h.l 45 12 rfl x45 x57 x69 x81 h.x93 x105 h.x117 h.x129 x141 h.x153 h.x165 x177 u x201 x213
  h.t 95 47 rfl x95 h.x142 x189

set_option maxHeartbeats 800000 in
theorem s283 (h : Fixed r) : r 175=false → r 174=false → r 180=false → r 183=false → r 82=false → r 155=true → r 161=false → r 125=false → r 173=false → r 163=false → r 162=false → r 87=false → r 17=false → r 184=true → r 171=false → r 159=true → False :=
  fun x175 x174 x180 x183 x82 x155 x161 x125 x173 x163 x162 x87 x17 x184 x171 x159 =>
  let x213 := B fun u => h.t 155 29 rfl x155 x184 u
  let x56 := B fun u => h.t 56 64 rfl u h.x120 x184
  let x81 := B fun u => h.t 81 39 rfl u h.x120 x159
  let x199 := B fun u => h.t 119 40 rfl h.x119 x159 u
  let x167 := R fun u => s281 h u x174 x82 x155 x161 x125 x173 x163 x162 x87 x17 x171 x56 x199 x175
  let x201 := B fun u => h.t 167 17 rfl x167 x184 u
  let x45 := B fun u => h.t 45 61 rfl u h.x106 x167
  let x169 := B fun u => s282 h u x82 x155 x173 x17 x213 x56 x81 x199 x201 x45
  let x172 := B fun u => h.t 138 17 rfl h.x138 x155 u
  let x176 := B fun u => h.t 142 17 rfl h.x142 x159 u
  let x133 := R fun u => s253 h u
  let x177 := B fun u => h.t 133 22 rfl x133 x155 u
  let x179 := B fun u => h.t 155 12 rfl x155 x167 u
  let x182 := B fun u => h.t 136 23 rfl h.x136 x159 u
  let x181 := R fun u => h.l 169 1 rfl x169 h.x170 x171 x172 x173 x174 x175 x176 x177 h.x178 x179 x180 u x182 x183
  let x31 := B fun u => h.t 31 75 rfl u h.x106 x181
  let x59 := B fun u => h.t 59 61 rfl u h.x120 x181
  let x73 := B fun u => h.t 73 47 rfl u h.x120 x167
  let x143 := B fun u => s254 h u
  let x185 := B fun u => h.t 133 26 rfl x133 x159 u
  let x101 := R fun u => h.l 17 14 rfl x17 x31 x45 x59 x73 x87 u h.x115 h.x129 x143 h.x157 x171 x185 x199 x213
  let x21 := B fun u => h.t 21 80 rfl u x101 x181
  let x168 := B fun u => h.t 142 13 rfl h.x142 x155 u
  let x144 := B fun u => h.t 133 11 rfl x133 u x155
  let x204 := B fun u => h.t 106 49 rfl h.x106 x155 u
  let x188 := R fun u => s269 h x144 x168 x161 x172 x204 x162 u
  let x192 := B fun u => h.t 184 4 rfl x184 x188 u
  let x195 := B fun u => h.t 181 7 rfl x181 x188 u
  let x189 := R fun u => h.l 162 3 rfl x162 h.x165 x168 x171 x174 x177 x180 x183 h.x186 u x192 x195 h.x198 x201 x204
  let x51 := B fun u => h.t 51 69 rfl u h.x120 x189
  let x66 := B fun u => h.t 66 35 rfl u x101 h.x136
  let x105 := B fun u => s257 h u
  let x145 := B fun u => h.t 106 39 rfl h.x106 u x184
  let x209 := B fun u => h.t 159 25 rfl x159 x184 u
  let x193 := R fun u => h.e 105 8 rfl x105 h.x113 h.x121 h.x129 h.x137 x145 h.x153 x161 x169 x177 x185 u x201 x209
  let x141 := B fun u => h.t 141 26 rfl u x167 x193
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x68 := R fun u => h.l 68 8 rfl u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  let x216 := B fun u => h.t 68 74 rfl x68 h.x142 u
  let x6 := R fun u => h.l 6 15 rfl u x21 h.x36 x51 x66 x81 h.x96 h.x111 h.x126 x141 h.x156 x171 h.x186 x201 x216
  let x203 := B fun u => h.t 159 22 rfl x159 x181 u
  let x205 := B fun u => h.t 181 12 rfl x181 x193 u
  let x207 := B fun u => h.t 155 26 rfl x155 x181 u
  let x208 := B fun u => h.t 68 70 rfl x68 h.x138 u
  let x211 := B fun u => h.t 167 22 rfl x167 x189 u
  let x212 := B fun u => h.t 106 53 rfl h.x106 x159 u
  let x214 := B fun u => h.t 120 47 rfl h.x120 x167 u
  let x215 := B fun u => h.t 119 48 rfl h.x119 x167 u
  let x206 := R fun u => h.e 203 1 rfl x203 x204 x205 u x207 x208 x209 h.x210 x211 x212 x213 x214 x215 x216
  h.t 6 100 rfl x6 h.x106 x206

set_option maxHeartbeats 800000 in
theorem s284 (h : Fixed r) : r 155=true → r 158=true → False :=
  fun x155 x158 =>
  let x174 := B fun u => h.t 136 19 rfl h.x136 x155 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x133 := R fun u => s253 h u
  let x183 := B fun u => h.t 133 25 rfl x133 x158 u
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x161 := B fun u => h.t 155 3 rfl x155 x158 u
  let x125 := B fun u => s227 h x158 x155 u
  let x172 := B fun u => h.t 138 17 rfl h.x138 x155 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x204 := B fun u => h.t 106 49 rfl h.x106 x155 u
  let x188 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196 x204
  let x173 := B fun u => h.t 158 15 rfl x158 u x188
  let x163 := B fun u => h.t 138 25 rfl h.x138 u x188
  let x162 := B fun u => h.t 136 26 rfl h.x136 u x188
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x68 := R fun u => h.l 68 8 rfl u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  let x87 := B fun u => h.t 68 19 rfl x68 u h.x106
  let x17 := B fun u => h.t 17 51 rfl u x68 h.x119
  let x144 := B fun u => h.t 133 11 rfl x133 u x155
  let x168 := B fun u => h.t 142 13 rfl h.x142 x155 u
  let x177 := B fun u => h.t 133 22 rfl x133 x155 u
  let x85 := B fun u => h.t 85 35 rfl u h.x120 x155
  let x184 := R fun u => s280 h u x158 x144 x168 x172 x177 x85 x204
  let x171 := B fun u => h.t 158 13 rfl x158 u x184
  let x147 := B fun u => s258 h u
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x159 := R fun u => h.l 144 3 rfl x144 x147 x150 h.x153 h.x156 u x162 h.x165 x168 x171 x174 x177 x180 x183 h.x186
  let x175 := R fun u => s283 h u x174 x180 x183 x82 x155 x161 x125 x173 x163 x162 x87 x17 x184 x171 x159
  let x97 := B fun u => h.t 97 39 rfl u h.x136 x175
  let x105 := B fun u => s257 h u
  let x145 := B fun u => h.t 106 39 rfl h.x106 u x184
  let x185 := B fun u => h.t 133 26 rfl x133 x159 u
  let x193 := B fun u => h.t 175 9 rfl x175 x184 u
  let x201 := B fun u => h.t 175 13 rfl x175 x188 u
  let x209 := B fun u => h.t 159 25 rfl x159 x184 u
  let x169 := R fun u => h.l 97 8 rfl x97 x105 h.x113 h.x121 h.x129 h.x137 x145 h.x153 x161 u x177 x185 x193 x201 x209
  let x160 := B fun u => s260 h u
  let x56 := B fun u => h.t 56 64 rfl u h.x120 x184
  let x199 := B fun u => h.t 119 40 rfl h.x119 x159 u
  let x95 := R fun u => s222 h x169 x147 u x17 x160 x56 x173 x82 x199
  let x192 := B fun u => h.t 184 4 rfl x184 x188 u
  let x195 := B fun u => h.t 155 20 rfl x155 x175 u
  let x189 := R fun u => h.l 162 3 rfl x162 h.x165 x168 x171 x174 x177 x180 x183 h.x186 u x192 x195 h.x198 x201 x204
  h.t 95 47 rfl x95 h.x142 x189

theorem s285 (h : Fixed r) : r 95=true → r 150=false → r 183=false → r 155=false → r 169=true → r 175=true → False :=
  fun x95 x150 x183 x155 x169 x175 =>
  let x105 := B fun u => s257 h u
  let x123 := B fun u => s277 h u
  let x135 := B fun u => h.t 95 40 rfl x95 u x175
  let x141 := B fun u => s0 h x175 u
  let x147 := B fun u => s258 h u
  let x143 := B fun u => s254 h u
  let x144 := B fun u => h.t 119 25 rfl h.x119 u x169
  let x145 := B fun u => h.t 95 25 rfl x95 h.x120 u
  let x151 := B fun u => s255 h u
  let x149 := R fun u => h.l 143 1 rfl x143 x144 x145 h.x146 x147 h.x148 u x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x159 := B fun u => h.t 149 10 rfl x149 u x169
  let x133 := R fun u => s253 h u
  let x171 := B fun u => h.t 95 38 rfl x95 x133 u
  let x177 := B fun u => h.t 95 41 rfl x95 h.x136 u
  let x189 := B fun u => h.t 95 47 rfl x95 h.x142 u
  h.l 105 6 rfl x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 x171 x177 x183 x189

set_option maxHeartbeats 800000 in
theorem s286 (h : Fixed r) : r 159=true → r 169=true → r 175=true → r 177=false → False :=
  fun x159 x169 x175 x177 =>
  let x53 := B fun u => h.t 53 53 rfl u h.x106 x159
  let x143 := B fun u => s254 h u
  let x144 := B fun u => h.t 119 25 rfl h.x119 u x169
  let x147 := B fun u => s258 h u
  let x149 := B fun u => h.t 149 10 rfl u x159 x169
  let x176 := B fun u => h.t 142 17 rfl h.x142 x159 u
  let x182 := B fun u => h.t 136 23 rfl h.x136 x159 u
  let x158 := R fun u => h.l 98 6 rfl h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176 x182
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x151 := B fun u => s255 h u
  let x155 := B fun u => s284 h u x158
  let x145 := R fun u => h.l 143 1 rfl x143 x144 u h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x67 := B fun u => h.t 67 39 rfl u h.x106 x145
  let x81 := B fun u => h.t 81 39 rfl u h.x120 x159
  let x188 := R fun u => s273 h u x149 x155 x158 x144
  let x88 := B fun u => h.t 88 50 rfl u h.x138 x188
  let x133 := R fun u => s253 h u
  let x183 := B fun u => h.t 133 25 rfl x133 x158 u
  let x95 := B fun u => s285 h u x150 x183 x155 x169 x175
  let x123 := B fun u => s277 h u
  let x60 := R fun u => h.l 53 7 rfl x53 u x67 h.x74 x81 x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151
  let x24 := B fun u => h.t 24 82 rfl u h.x106 x188
  let x37 := B fun u => h.t 37 69 rfl u h.x106 x175
  let x50 := B fun u => h.t 50 69 rfl u h.x119 x188
  let x63 := B fun u => h.t 63 56 rfl u h.x119 x175
  let x162 := B fun u => h.t 136 26 rfl h.x136 u x188
  let x167 := B fun u => h.t 159 8 rfl x159 u x175
  let x172 := B fun u => h.t 169 3 rfl x169 u x175
  let x192 := B fun u => h.t 158 17 rfl x158 x175 u
  let x197 := B fun u => h.t 119 39 rfl h.x119 x158 u
  let x202 := B fun u => h.t 136 33 rfl h.x136 x169 u
  let x207 := B fun u => h.t 169 19 rfl x169 x188 u
  let x212 := B fun u => h.t 106 53 rfl h.x106 x159 u
  let x187 := R fun u => h.e 147 5 rfl x147 h.x152 h.x157 x162 x167 x172 x177 x182 u x192 x197 x202 x207 x212
  let x89 := B fun u => h.t 89 49 rfl u h.x138 x187
  let x141 := B fun u => s0 h x175 u
  let x180 := B fun u => h.t 138 21 rfl h.x138 x159 u
  let x193 := B fun u => h.t 145 24 rfl x145 x169 u
  let x206 := R fun u => h.l 24 13 rfl x24 x37 x50 x63 h.x76 x89 h.x102 h.x115 h.x128 x141 h.x154 x167 x180 x193 u
  h.t 60 73 rfl x60 x133 x206

theorem s287 (h : Fixed r) : r 99=false → r 180=false → r 97=false → r 172=false → r 101=false → r 91=false → r 95=false → False :=
  fun x99 x180 x97 x172 x101 x91 x95 =>
  let x105 := B fun u => s257 h u
  let x94 := R fun u => h.l 91 1 rfl x91 h.x92 h.x93 u x95 h.x96 x97 h.x98 x99 h.x100 x101 h.x102 h.x103 h.x104 x105
  let x68 := B fun u => h.t 68 26 rfl u x94 h.x120
  let x107 := B fun u => s256 h u
  let x89 := R fun u => h.l 89 2 rfl u x91 h.x93 x95 x97 x99 x101 h.x103 x105 x107 h.x109 h.x111 h.x113 h.x115 h.x117
  let x84 := B fun u => h.t 84 5 rfl u x89 x94
  h.l 68 8 rfl x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180

set_option maxHeartbeats 800000 in
theorem s288 (h : Fixed r) : r 175=true → r 158=true → r 173=false → r 169=true → False :=
  fun x175 x158 x173 x169 =>
  let x43 := B fun u => h.t 43 63 rfl u h.x106 x169
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x97 := B fun u => h.t 97 39 rfl u h.x136 x175
  let x172 := B fun u => h.t 169 3 rfl x169 u x175
  let x101 := B fun u => h.t 101 37 rfl u h.x138 x175
  let x133 := R fun u => s253 h u
  let x91 := B fun u => h.t 91 42 rfl u x133 x175
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x183 := B fun u => h.t 133 25 rfl x133 x158 u
  let x155 := B fun u => s284 h u x158
  let x95 := B fun u => s285 h u x150 x183 x155 x169 x175
  let x99 := R fun u => s287 h u x180 x97 x172 x101 x91 x95
  let x56 := B fun u => h.t 56 43 rfl u x99 h.x142
  let x69 := B fun u => h.t 69 50 rfl u h.x119 x169
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x147 := B fun u => s258 h u
  let x160 := B fun u => s260 h u
  let x212 := B fun u => h.t 138 37 rfl h.x138 x175 u
  let x199 := R fun u => h.l 30 13 rfl h.x30 x43 x56 x69 x82 x95 h.x108 h.x121 h.x134 x147 x160 x173 h.x186 u x212
  let x41 := B fun u => h.t 41 79 rfl u h.x120 x199
  let x63 := B fun u => h.t 63 56 rfl u h.x119 x175
  let x85 := B fun u => h.t 85 57 rfl u h.x142 x199
  let x107 := B fun u => s256 h u
  let x151 := B fun u => s255 h u
  let x184 := B fun u => h.t 169 15 rfl x169 u x199
  let x60 := B fun u => h.t 60 39 rfl u x99 h.x138
  let x71 := B fun u => h.t 71 49 rfl u h.x120 x169
  let x177 := B fun u => h.t 99 39 rfl x99 h.x138 u
  let x159 := B fun u => s286 h u x169 x175 x177
  let x181 := B fun u => h.t 169 6 rfl x169 x175 u
  let x192 := B fun u => h.t 158 17 rfl x158 x175 u
  let x214 := B fun u => h.t 136 39 rfl h.x136 x175 u
  let x203 := R fun u => h.l 60 11 rfl x60 x71 x82 h.x93 h.x104 h.x115 h.x126 h.x137 h.x148 x159 h.x170 x181 x192 u x214
  let x195 := B fun u => h.t 195 4 rfl u x199 x203
  let x162 := R fun u => h.l 41 11 rfl x41 h.x52 x63 h.x74 x85 h.x96 x107 h.x118 h.x129 h.x140 x151 u x173 x184 x195
  let x144 := B fun u => h.t 119 25 rfl h.x119 u x169
  let x168 := B fun u => h.t 133 35 rfl x133 u x203
  let x204 := R fun u => s280 h x184 x158 x144 x168 x172 x177 x85 u
  h.t 120 42 rfl h.x120 x162 x204

theorem s289 (h : Fixed r) : r 99=true → r 158=true → r 144=false → r 95=false → r 199=true → r 184=false → False :=
  fun x99 x158 x144 x95 x199 x184 =>
  let x41 := B fun u => h.t 41 79 rfl u h.x120 x199
  let x85 := B fun u => h.t 85 57 rfl u h.x142 x199
  let x107 := B fun u => s256 h u
  let x151 := B fun u => s255 h u
  let x149 := B fun u => h.t 99 50 rfl x99 u x199
  let x155 := B fun u => s284 h u x158
  let x188 := R fun u => s273 h u x149 x155 x158 x144
  let x162 := B fun u => h.t 136 26 rfl h.x136 u x188
  let x173 := B fun u => h.t 99 37 rfl x99 h.x136 u
  let x63 := R fun u => h.l 30 11 rfl h.x30 x41 h.x52 u h.x74 x85 h.x96 x107 h.x118 h.x129 h.x140 x151 x162 x173 x184
  let x143 := B fun u => s254 h u
  let x147 := B fun u => s258 h u
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x145 := R fun u => h.l 143 1 rfl x143 x144 u h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x53 := B fun u => h.t 53 46 rfl u x99 x145
  let x60 := B fun u => h.t 60 39 rfl u x99 h.x138
  let x133 := R fun u => s253 h u
  let x67 := B fun u => h.t 67 66 rfl u x133 x199
  let x88 := B fun u => h.t 88 50 rfl u h.x138 x188
  let x123 := B fun u => s277 h u
  let x81 := R fun u => h.l 53 7 rfl x53 x60 x67 h.x74 u x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151
  h.t 63 18 rfl x63 x81 x99

theorem s290 (h : Fixed r) : r 199=true → r 158=true → r 169=true → r 95=false → r 172=false → r 101=false → False :=
  fun x199 x158 x169 x95 x172 x101 =>
  let x143 := B fun u => s254 h u
  let x144 := B fun u => h.t 119 25 rfl h.x119 u x169
  let x184 := B fun u => h.t 169 15 rfl x169 u x199
  let x99 := B fun u => s289 h u x158 x144 x95 x199 x184
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x133 := R fun u => s253 h u
  let x97 := B fun u => h.t 97 36 rfl u x133 x169
  let x91 := R fun u => s287 h x99 x180 x97 x172 x101 u x95
  let x145 := B fun u => h.t 91 54 rfl x91 u x199
  let x147 := B fun u => s258 h u
  let x149 := B fun u => h.t 91 29 rfl x91 h.x120 u
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x151 := B fun u => s255 h u
  let x155 := B fun u => s284 h u x158
  h.l 143 1 rfl x143 x144 x145 h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157

theorem s291 (h : Fixed r) : r 199=false → r 158=true → r 173=false → r 144=false → r 69=false → r 43=false → r 95=false → r 56=false → False :=
  fun x199 x158 x173 x144 x69 x43 x95 x56 =>
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x147 := B fun u => s258 h u
  let x160 := B fun u => s260 h u
  let x212 := R fun u => h.l 30 13 rfl h.x30 x43 x56 x69 x82 x95 h.x108 h.x121 h.x134 x147 x160 x173 h.x186 x199 u
  let x60 := B fun u => h.t 60 76 rfl u h.x136 x212
  let x17 := R fun u => h.l 17 13 rfl u h.x30 x43 x56 x69 x82 x95 h.x108 h.x121 h.x134 x147 x160 x173 h.x186 x199
  let x68 := B fun u => h.t 17 51 rfl x17 u h.x119
  let x84 := R fun u => h.l 52 8 rfl h.x52 x60 x68 h.x76 u h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x188 := B fun u => h.t 84 52 rfl x84 h.x136 u
  let x86 := R fun u => s147 h u x68
  let x149 := B fun u => h.t 86 63 rfl x86 u x212
  let x155 := B fun u => s284 h u x158
  s273 h x188 x149 x155 x158 x144

theorem s292 (h : Fixed r) : r 199=true → r 158=true → r 169=true → r 95=false → r 172=false → r 177=false → False :=
  fun x199 x158 x169 x95 x172 x177 =>
  let x101 := R fun u => s290 h x199 x158 x169 x95 x172 u
  let x144 := B fun u => h.t 119 25 rfl h.x119 u x169
  let x147 := B fun u => s258 h u
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x159 := B fun u => h.t 119 40 rfl h.x119 u x199
  let x184 := B fun u => h.t 169 15 rfl x169 u x199
  let x99 := B fun u => s289 h u x158 x144 x95 x199 x184
  let x105 := B fun u => s257 h u
  let x123 := B fun u => s277 h u
  let x135 := B fun u => h.t 101 34 rfl x101 u x169
  let x171 := B fun u => h.t 101 35 rfl x101 h.x136 u
  let x133 := R fun u => s253 h u
  let x183 := B fun u => h.t 133 25 rfl x133 x158 u
  let x141 := R fun u => h.l 99 6 rfl x99 x105 h.x111 h.x117 x123 h.x129 x135 u x147 h.x153 x159 h.x165 x171 x177 x183
  let x162 := B fun u => h.t 120 21 rfl h.x120 x141 u
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x168 := R fun u => h.l 144 3 rfl x144 x147 x150 h.x153 h.x156 x159 x162 h.x165 u x171 x174 x177 x180 x183 h.x186
  let x34 := B fun u => h.t 34 67 rfl u x101 x168
  let x44 := B fun u => h.t 44 57 rfl u x101 x158
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x64 := B fun u => h.t 64 37 rfl u x101 h.x138
  let x149 := B fun u => h.t 133 8 rfl x133 x141 u
  let x155 := B fun u => s284 h u x158
  let x188 := R fun u => s273 h u x149 x155 x158 x144
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x94 := B fun u => h.t 94 47 rfl u x141 x188
  h.l 34 10 rfl x34 x44 x54 x64 h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174

theorem s293 (h : Fixed r) : r 149=false → r 158=true → r 169=true → r 175=false → r 172=false → r 184=false → False :=
  fun x149 x158 x169 x175 x172 x184 =>
  let x155 := B fun u => s284 h u x158
  let x144 := B fun u => h.t 119 25 rfl h.x119 u x169
  let x188 := R fun u => s273 h u x149 x155 x158 x144
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x68 := R fun u => h.l 68 8 rfl u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  let x94 := B fun u => h.t 68 26 rfl x68 u h.x120
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x204 := B fun u => h.t 68 68 rfl x68 h.x136 u
  let x64 := R fun u => s16 h u x94 x184 x144 x84 x174 x54 x204
  let x143 := B fun u => s254 h u
  let x147 := B fun u => s258 h u
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x151 := B fun u => s255 h u
  let x145 := R fun u => h.l 143 1 rfl x143 x144 u h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x193 := B fun u => h.t 145 24 rfl x145 x169 u
  let x85 := R fun u => s265 h x184 x144 x174 u x84 x193 x54 x94 x175
  h.t 64 21 rfl x64 x85 h.x106

theorem s294 (h : Fixed r) : r 177=false → r 158=true → r 173=false → r 169=true → r 95=false → r 172=false → False :=
  fun x177 x158 x173 x169 x95 x172 =>
  let x175 := B fun u => s288 h u x158 x173 x169
  let x199 := B fun u => s292 h u x158 x169 x95 x172 x177
  let x144 := B fun u => h.t 119 25 rfl h.x119 u x169
  let x69 := B fun u => h.t 69 50 rfl u h.x119 x169
  let x43 := B fun u => h.t 43 63 rfl u h.x106 x169
  let x56 := R fun u => s291 h x199 x158 x173 x144 x69 x43 x95 u
  let x184 := B fun u => h.t 56 64 rfl x56 h.x120 u
  let x149 := R fun u => s293 h u x158 x169 x175 x172 x184
  let x89 := B fun u => h.t 89 30 rfl u h.x119 x149
  let x91 := B fun u => h.t 91 29 rfl u h.x120 x149
  let x133 := R fun u => s253 h u
  let x97 := B fun u => h.t 97 36 rfl u x133 x169
  let x99 := B fun u => h.t 56 43 rfl x56 u h.x142
  let x105 := B fun u => s257 h u
  let x107 := B fun u => s256 h u
  let x101 := R fun u => h.l 89 2 rfl x89 x91 h.x93 x95 x97 x99 u h.x103 x105 x107 h.x109 h.x111 h.x113 h.x115 h.x117
  let x123 := B fun u => s277 h u
  let x135 := B fun u => h.t 135 7 rfl u h.x142 x149
  let x141 := B fun u => h.t 133 8 rfl x133 u x149
  let x147 := B fun u => s258 h u
  let x159 := B fun u => h.t 149 10 rfl x149 u x169
  let x183 := B fun u => h.t 133 25 rfl x133 x158 u
  let x189 := B fun u => h.t 149 20 rfl x149 x169 u
  let x171 := R fun u => h.l 105 6 rfl x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 u x177 x183 x189
  h.t 101 35 rfl x101 h.x136 x171

theorem s295 (h : Fixed r) : r 149=true → r 158=true → r 169=true → r 175=false → r 95=false → r 172=false → r 177=true → False :=
  fun x149 x158 x169 x175 x95 x172 x177 =>
  let x99 := B fun u => h.t 99 39 rfl u h.x138 x177
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x133 := R fun u => s253 h u
  let x97 := B fun u => h.t 97 36 rfl u x133 x169
  let x91 := B fun u => h.t 91 29 rfl u h.x120 x149
  let x101 := R fun u => s287 h x99 x180 x97 x172 u x91 x95
  let x127 := B fun u => h.t 127 11 rfl u h.x138 x149
  let x135 := B fun u => h.t 135 7 rfl u h.x142 x149
  let x143 := B fun u => s254 h u
  let x147 := B fun u => s258 h u
  let x151 := B fun u => s255 h u
  let x155 := B fun u => s284 h u x158
  let x159 := B fun u => h.t 149 10 rfl x149 u x169
  let x163 := B fun u => h.t 149 14 rfl x149 u x177
  let x167 := B fun u => h.t 149 9 rfl x149 x158 u
  let x179 := B fun u => h.t 119 30 rfl h.x119 x149 u
  let x183 := B fun u => h.t 133 25 rfl x133 x158 u
  let x171 := R fun u => h.l 127 4 rfl x127 h.x131 x135 h.x139 x143 x147 x151 x155 x159 x163 x167 u x175 x179 x183
  h.t 101 35 rfl x101 h.x136 x171

theorem s296 (h : Fixed r) : r 172=false → r 158=true → r 173=false → r 169=true → r 95=false → False :=
  fun x172 x158 x173 x169 x95 =>
  let x175 := B fun u => s288 h u x158 x173 x169
  let x177 := R fun u => s294 h u x158 x173 x169 x95 x172
  let x149 := B fun u => s295 h u x158 x169 x175 x95 x172 x177
  let x184 := R fun u => s293 h x149 x158 x169 x175 x172 u
  let x199 := B fun u => h.t 169 15 rfl x169 x184 u
  let x144 := B fun u => h.t 119 25 rfl h.x119 u x169
  let x69 := B fun u => h.t 69 50 rfl u h.x119 x169
  let x43 := B fun u => h.t 43 63 rfl u h.x106 x169
  let x56 := R fun u => s291 h x199 x158 x173 x144 x69 x43 x95 u
  h.t 56 64 rfl x56 h.x120 x184

theorem s297 (h : Fixed r) : r 172=true → r 158=true → r 169=true → False :=
  fun x172 x158 x169 =>
  let x68 := B fun u => h.t 68 52 rfl u h.x120 x172
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x86 := R fun u => h.l 68 6 rfl x68 h.x74 x80 u h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152
  let x14 := B fun u => h.t 14 72 rfl u x86 x158
  let x40 := B fun u => h.t 40 66 rfl u h.x106 x172
  let x53 := B fun u => h.t 53 33 rfl u x86 h.x119
  let x66 := B fun u => h.t 66 53 rfl u h.x119 x172
  let x79 := B fun u => s259 h u
  let x105 := B fun u => s257 h u
  let x144 := B fun u => h.t 119 25 rfl h.x119 u x169
  let x133 := R fun u => s253 h u
  let x183 := B fun u => h.t 133 25 rfl x133 x158 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x27 := R fun u => h.l 14 13 rfl x14 u x40 x53 x66 x79 h.x92 x105 h.x118 h.x131 x144 h.x157 h.x170 x183 x196
  let x145 := B fun u => h.t 27 59 rfl x27 x86 u
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x155 := B fun u => h.t 138 17 rfl h.x138 u x172
  let x160 := B fun u => s260 h u
  let x175 := B fun u => h.t 169 3 rfl x169 x172 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x185 := B fun u => h.t 27 79 rfl x27 h.x106 u
  let x190 := B fun u => h.t 86 52 rfl x86 h.x138 u
  let x149 := R fun u => s274 h x172 u x158 x144
  let x195 := B fun u => h.t 149 23 rfl x149 x172 u
  let x200 := B fun u => h.t 138 31 rfl h.x138 x169 u
  let x205 := B fun u => h.t 133 36 rfl x133 x169 u
  h.l 140 5 rfl h.x140 x145 x150 x155 x160 h.x165 h.x170 x175 x180 x185 x190 x195 x200 x205 h.x210

theorem s298 (h : Fixed r) : r 169=true → r 158=true → r 173=false → False :=
  fun x169 x158 x173 =>
  let x143 := B fun u => s254 h u
  let x144 := B fun u => h.t 119 25 rfl h.x119 u x169
  let x172 := B fun u => s297 h u x158 x169
  let x95 := R fun u => s296 h x172 x158 x173 x169 u
  let x145 := B fun u => h.t 95 25 rfl x95 h.x120 u
  let x147 := B fun u => s258 h u
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x151 := B fun u => s255 h u
  let x155 := B fun u => s284 h u x158
  let x149 := R fun u => h.l 143 1 rfl x143 x144 x145 h.x146 x147 h.x148 u x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x127 := B fun u => h.t 127 11 rfl u h.x138 x149
  let x135 := B fun u => h.t 135 7 rfl u h.x142 x149
  let x159 := B fun u => h.t 149 10 rfl x149 u x169
  let x84 := B fun u => h.t 84 11 rfl u x95 h.x106
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x188 := R fun u => h.l 84 8 rfl x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196
  let x163 := B fun u => h.t 138 25 rfl h.x138 u x188
  let x167 := B fun u => h.t 149 9 rfl x149 x158 u
  let x133 := R fun u => s253 h u
  let x171 := B fun u => h.t 95 38 rfl x95 x133 u
  let x175 := B fun u => s288 h u x158 x173 x169
  let x179 := B fun u => h.t 119 30 rfl h.x119 x149 u
  let x183 := B fun u => h.t 133 25 rfl x133 x158 u
  h.l 127 4 rfl x127 h.x131 x135 h.x139 x143 x147 x151 x155 x159 x163 x167 x171 x175 x179 x183

theorem s299 (h : Fixed r) : r 95=true → r 174=false → r 180=false → r 183=false → r 173=false → r 169=false → r 135=false → r 141=false → r 179=false → r 172=false → r 175=false → False :=
  fun x95 x174 x180 x183 x173 x169 x135 x141 x179 x172 x175 =>
  let x133 := R fun u => s253 h u
  let x171 := B fun u => h.t 95 38 rfl x95 x133 u
  let x105 := B fun u => s257 h u
  let x123 := B fun u => s277 h u
  let x147 := B fun u => s258 h u
  let x177 := B fun u => h.t 95 41 rfl x95 h.x136 u
  let x189 := B fun u => h.t 95 47 rfl x95 h.x142 u
  let x159 := R fun u => h.l 105 6 rfl x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 u h.x165 x171 x177 x183 x189
  let x176 := B fun u => h.t 142 17 rfl h.x142 x159 u
  let x181 := B fun u => h.t 95 43 rfl x95 h.x138 u
  let x182 := B fun u => h.t 136 23 rfl h.x136 x159 u
  h.l 169 1 rfl x169 h.x170 x171 x172 x173 x174 x175 x176 x177 h.x178 x179 x180 x181 x182 x183

set_option maxHeartbeats 800000 in
theorem s300 (h : Fixed r) : r 144=false → r 159=true → r 172=false → r 171=false → r 149=true → r 158=true → r 175=false → r 173=false → r 177=false → False :=
  fun x144 x159 x172 x171 x149 x158 x175 x173 x177 =>
  let x91 := B fun u => h.t 91 29 rfl u h.x120 x149
  let x107 := B fun u => s256 h u
  let x123 := B fun u => s277 h u
  let x147 := B fun u => s258 h u
  let x155 := B fun u => s284 h u x158
  let x167 := B fun u => h.t 149 9 rfl x149 x158 u
  let x169 := B fun u => h.t 149 10 rfl x149 x159 u
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x176 := B fun u => h.t 142 17 rfl h.x142 x159 u
  let x179 := B fun u => h.t 119 30 rfl h.x119 x149 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x168 := R fun u => h.l 166 1 rfl h.x166 x167 u x169 h.x170 x171 x172 x173 x174 x175 x176 x177 h.x178 x179 x180
  let x163 := B fun u => h.t 158 5 rfl x158 u x168
  let x187 := B fun u => h.t 149 19 rfl x149 x168 u
  let x182 := B fun u => h.t 136 23 rfl h.x136 x159 u
  let x133 := R fun u => s253 h u
  let x183 := B fun u => h.t 133 25 rfl x133 x158 u
  let x181 := R fun u => h.l 169 1 rfl x169 h.x170 x171 x172 x173 x174 x175 x176 x177 h.x178 x179 x180 u x182 x183
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x204 := B fun u => h.t 158 23 rfl x158 x181 u
  let x212 := B fun u => h.t 106 53 rfl h.x106 x159 u
  let x188 := R fun u => h.l 100 8 rfl h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196 x204 x212
  let x195 := B fun u => h.t 181 7 rfl x181 x188 u
  let x203 := B fun u => h.t 133 35 rfl x133 x168 u
  let x99 := R fun u => h.l 91 8 rfl x91 u x107 h.x115 x123 h.x131 h.x139 x147 x155 x163 x171 x179 x187 x195 x203
  let x39 := B fun u => h.t 39 60 rfl u x99 x159
  let x65 := B fun u => h.t 65 34 rfl u x99 x133
  let x78 := B fun u => h.t 78 55 rfl u x133 x188
  let x143 := B fun u => s254 h u
  let x208 := B fun u => h.t 168 20 rfl x168 x188 u
  let x26 := R fun u => h.l 26 13 rfl u x39 h.x52 x65 x78 x91 h.x104 h.x117 h.x130 x143 h.x156 x169 x182 x195 x208
  let x73 := B fun u => h.t 26 47 rfl x26 u h.x120
  let x81 := B fun u => h.t 81 39 rfl u h.x120 x159
  let x89 := B fun u => h.t 89 30 rfl u h.x119 x149
  let x97 := B fun u => h.t 26 71 rfl x26 u x168
  let x105 := B fun u => s257 h u
  let x53 := B fun u => h.t 53 53 rfl u h.x106 x159
  let x60 := B fun u => h.t 60 39 rfl u x99 h.x138
  let x88 := B fun u => h.t 88 50 rfl u h.x138 x188
  let x135 := B fun u => h.t 135 7 rfl u h.x142 x149
  let x141 := B fun u => h.t 133 8 rfl x133 u x149
  let x95 := B fun u => s299 h u x174 x180 x183 x173 x169 x135 x141 x179 x172 x175
  let x151 := B fun u => s255 h u
  let x67 := R fun u => h.l 53 7 rfl x53 x60 u h.x74 x81 x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151
  let x145 := B fun u => h.t 67 39 rfl x67 h.x106 u
  let x185 := B fun u => h.t 133 26 rfl x133 x159 u
  let x161 := R fun u => h.l 73 8 rfl x73 x81 x89 x97 x105 h.x113 h.x121 h.x129 h.x137 x145 h.x153 u x169 x177 x185
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x68 := R fun u => h.l 68 8 rfl u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  let x94 := B fun u => h.t 68 26 rfl x68 u h.x120
  let x194 := B fun u => h.t 168 13 rfl x168 x181 u
  let x214 := B fun u => h.t 26 94 rfl x26 h.x120 u
  let x184 := R fun u => h.l 74 10 rfl h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 u x194 x204 x214
  h.t 138 23 rfl h.x138 x161 x184

theorem s301 (h : Fixed r) : r 175=false → r 173=false → r 172=false → r 149=true → r 159=true → r 144=false → r 158=true → r 171=false → False :=
  fun x175 x173 x172 x149 x159 x144 x158 x171 =>
  let x162 := B fun u => h.t 136 13 rfl h.x136 x149 u
  let x177 := R fun u => s300 h x144 x159 x172 x171 x149 x158 x175 x173 u
  let x163 := B fun u => h.t 149 14 rfl x149 u x177
  let x167 := B fun u => h.t 149 9 rfl x149 x158 u
  let x168 := B fun u => h.t 159 9 rfl x159 u x177
  let x169 := B fun u => s298 h u x158 x173
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x176 := B fun u => h.t 142 17 rfl h.x142 x159 u
  h.l 162 1 rfl x162 x163 h.x164 h.x165 h.x166 x167 x168 x169 h.x170 x171 x172 x173 x174 x175 x176

theorem s302 (h : Fixed r) : r 171=true → r 158=true → r 173=false → r 149=true → r 172=false → False :=
  fun x171 x158 x173 x149 x172 =>
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x204 := B fun u => h.t 138 33 rfl h.x138 x171 u
  let x188 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196 x204
  let x24 := B fun u => h.t 24 82 rfl u h.x106 x188
  let x41 := B fun u => h.t 41 65 rfl u h.x106 x171
  let x63 := B fun u => h.t 63 43 rfl u h.x106 x149
  let x107 := B fun u => s256 h u
  let x151 := B fun u => s255 h u
  let x162 := B fun u => h.t 136 13 rfl h.x136 x149 u
  let x184 := B fun u => h.t 158 13 rfl x158 x171 u
  let x85 := R fun u => h.l 30 11 rfl h.x30 x41 h.x52 x63 h.x74 u h.x96 x107 h.x118 h.x129 h.x140 x151 x162 x173 x184
  let x133 := R fun u => s253 h u
  let x37 := B fun u => h.t 37 48 rfl u x85 x133
  let x50 := B fun u => h.t 50 69 rfl u h.x119 x188
  let x89 := B fun u => h.t 89 30 rfl u h.x119 x149
  let x141 := B fun u => h.t 133 8 rfl x133 u x149
  let x167 := B fun u => h.t 149 9 rfl x149 x158 u
  let x193 := B fun u => h.t 149 22 rfl x149 x171 u
  let x206 := B fun u => h.t 136 35 rfl h.x136 x171 u
  h.l 24 13 rfl x24 x37 x50 x63 h.x76 x89 h.x102 h.x115 h.x128 x141 h.x154 x167 x180 x193 x206

theorem s303 (h : Fixed r) : r 159=true → r 173=false → r 149=true → r 172=false → r 175=false → False :=
  fun x159 x173 x149 x172 x175 =>
  let x162 := B fun u => h.t 136 13 rfl h.x136 x149 u
  let x176 := B fun u => h.t 142 17 rfl h.x142 x159 u
  let x182 := B fun u => h.t 136 23 rfl h.x136 x159 u
  let x158 := R fun u => h.l 98 6 rfl h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 u h.x164 h.x170 x176 x182
  let x167 := B fun u => h.t 149 9 rfl x149 x158 u
  let x171 := B fun u => s302 h u x158 x173 x149 x172
  let x144 := R fun u => s301 h x175 x173 x172 x149 x159 u x158 x171
  let x168 := B fun u => h.t 120 24 rfl h.x120 x144 u
  let x169 := B fun u => h.t 149 10 rfl x149 x159 u
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x163 := R fun u => h.l 162 1 rfl x162 u h.x164 h.x165 h.x166 x167 x168 x169 h.x170 x171 x172 x173 x174 x175 x176
  let x179 := B fun u => h.t 119 30 rfl h.x119 x149 u
  let x180 := B fun u => h.t 138 21 rfl h.x138 x159 u
  let x177 := R fun u => h.l 166 1 rfl h.x166 x167 x168 x169 h.x170 x171 x172 x173 x174 x175 x176 u h.x178 x179 x180
  h.t 149 14 rfl x149 x163 x177

theorem s304 (h : Fixed r) : r 175=false → r 158=true → r 173=false → r 149=true → r 172=false → False :=
  fun x175 x158 x173 x149 x172 =>
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x127 := B fun u => h.t 127 11 rfl u h.x138 x149
  let x135 := B fun u => h.t 135 7 rfl u h.x142 x149
  let x143 := B fun u => s254 h u
  let x147 := B fun u => s258 h u
  let x151 := B fun u => s255 h u
  let x155 := B fun u => s284 h u x158
  let x159 := B fun u => s303 h u x173 x149 x172 x175
  let x167 := B fun u => h.t 149 9 rfl x149 x158 u
  let x171 := B fun u => s302 h u x158 x173 x149 x172
  let x179 := B fun u => h.t 119 30 rfl h.x119 x149 u
  let x133 := R fun u => s253 h u
  let x183 := B fun u => h.t 133 25 rfl x133 x158 u
  let x163 := R fun u => h.l 127 4 rfl x127 h.x131 x135 h.x139 x143 x147 x151 x155 x159 u x167 x171 x175 x179 x183
  let x188 := B fun u => h.t 138 25 rfl h.x138 x163 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x84 := R fun u => h.l 84 8 rfl u h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 x188 x196
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x162 := B fun u => h.t 136 13 rfl h.x136 x149 u
  let x168 := B fun u => h.t 158 5 rfl x158 x163 u
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x177 := B fun u => h.t 149 14 rfl x149 x163 u
  let x144 := R fun u => h.l 144 3 rfl u x147 x150 h.x153 h.x156 x159 x162 h.x165 x168 x171 x174 x177 x180 x183 h.x186
  let x204 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 x188 x196 u
  h.t 84 60 rfl x84 x144 x204

set_option maxHeartbeats 800000 in
theorem s305 (h : Fixed r) : r 177=false → r 158=true → r 149=true → r 171=false → r 175=true → r 159=false → False :=
  fun x177 x158 x149 x171 x175 x159 =>
  let x133 := R fun u => s253 h u
  let x105 := B fun u => s257 h u
  let x123 := B fun u => s277 h u
  let x135 := B fun u => h.t 135 7 rfl u h.x142 x149
  let x141 := B fun u => h.t 141 17 rfl u x158 x175
  let x147 := B fun u => s258 h u
  let x183 := B fun u => h.t 133 25 rfl x133 x158 u
  let x189 := R fun u => h.l 105 6 rfl x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 x171 x177 x183 u
  let x77 := B fun u => h.t 77 56 rfl u x133 x189
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x83 := B fun u => h.t 83 53 rfl u h.x136 x189
  let x89 := B fun u => h.t 89 30 rfl u h.x119 x149
  let x95 := B fun u => h.t 95 47 rfl u h.x142 x189
  let x101 := B fun u => h.t 101 37 rfl u h.x138 x175
  let x107 := B fun u => s256 h u
  let x86 := R fun u => h.l 74 3 rfl h.x74 x77 x80 x83 u x89 h.x92 x95 h.x98 x101 h.x104 x107 h.x110 h.x113 h.x116
  let x14 := B fun u => h.t 14 72 rfl u x86 x158
  let x99 := R fun u => h.l 99 6 rfl u x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 x171 x177 x183
  let x40 := B fun u => h.t 40 59 rfl u x99 x158
  let x53 := B fun u => h.t 53 33 rfl u x86 h.x119
  let x66 := B fun u => h.t 66 20 rfl u x86 h.x106
  let x79 := B fun u => s259 h u
  let x144 := B fun u => h.t 99 45 rfl x99 u x189
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x27 := R fun u => h.l 14 13 rfl x14 u x40 x53 x66 x79 h.x92 x105 h.x118 h.x131 x144 h.x157 h.x170 x183 x196
  let x87 := B fun u => h.t 87 51 rfl u h.x138 x189
  let x97 := B fun u => h.t 97 39 rfl u h.x136 x175
  let x127 := B fun u => h.t 127 11 rfl u h.x138 x149
  let x167 := B fun u => h.t 149 9 rfl x149 x158 u
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x162 := B fun u => h.t 136 13 rfl h.x136 x149 u
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x168 := R fun u => h.l 144 3 rfl x144 x147 x150 h.x153 h.x156 x159 x162 h.x165 u x171 x174 x177 x180 x183 h.x186
  let x187 := B fun u => h.t 149 19 rfl x149 x168 u
  let x197 := B fun u => h.t 119 39 rfl h.x119 x158 u
  let x207 := R fun u => h.e 77 10 rfl x77 x87 x97 x107 h.x117 x127 h.x137 x147 h.x157 x167 x177 x187 x197 u
  let x33 := B fun u => h.t 33 87 rfl u h.x120 x207
  let x51 := B fun u => h.t 51 69 rfl u h.x120 x189
  let x60 := B fun u => h.t 60 39 rfl u x99 h.x138
  let x69 := B fun u => h.t 69 69 rfl u h.x138 x207
  let x78 := B fun u => h.t 78 21 rfl u x99 h.x120
  let x42 := R fun u => h.l 33 9 rfl x33 u x51 x60 x69 x78 x87 h.x96 x105 h.x114 x123 h.x132 x141 x150 x159
  let x31 := B fun u => h.t 31 88 rfl u h.x119 x207
  let x44 := B fun u => h.t 44 62 rfl u h.x106 x168
  let x161 := B fun u => h.t 161 14 rfl u x175 x189
  let x200 := B fun u => h.t 136 32 rfl h.x136 x168 u
  let x213 := B fun u => h.t 27 93 rfl x27 h.x120 u
  let x57 := R fun u => h.l 31 13 rfl x31 x44 u h.x70 x83 h.x96 h.x109 h.x122 x135 h.x148 x161 x174 x187 x200 x213
  h.t 27 15 rfl x27 x42 x57

theorem s306 (h : Fixed r) : r 177=true → r 91=false → r 101=false → r 97=false → False :=
  fun x177 x91 x101 x97 =>
  let x95 := B fun u => h.t 95 41 rfl u h.x136 x177
  let x99 := B fun u => h.t 99 39 rfl u h.x138 x177
  let x105 := B fun u => s257 h u
  let x107 := B fun u => s256 h u
  let x89 := R fun u => h.l 89 2 rfl u x91 h.x93 x95 x97 x99 x101 h.x103 x105 x107 h.x109 h.x111 h.x113 h.x115 h.x117
  let x133 := R fun u => s253 h u
  h.t 89 44 rfl x89 x133 x177

theorem s307 (h : Fixed r) : r 168=true → r 82=false → r 80=false → r 197=false → r 173=false → r 167=false → r 89=false → r 179=false → r 175=true → r 191=false → r 125=false → r 176=false → r 182=false → r 185=false → r 81=false → r 199=false → r 53=false → r 95=false → r 99=true → False :=
  fun x168 x82 x80 x197 x173 x167 x89 x179 x175 x191 x125 x176 x182 x185 x81 x199 x53 x95 x99 =>
  let x60 := B fun u => h.t 60 39 rfl u x99 h.x138
  let x62 := B fun u => h.t 62 37 rfl u x99 h.x136
  let x107 := B fun u => s256 h u
  let x143 := B fun u => s254 h u
  let x161 := B fun u => h.t 161 7 rfl u x168 x175
  let x71 := R fun u => h.l 53 9 rfl x53 x62 u x80 x89 h.x98 x107 h.x116 x125 h.x134 x143 h.x152 x161 h.x170 x179
  let x43 := B fun u => h.t 43 28 rfl u x71 x99
  let x56 := B fun u => h.t 56 43 rfl u x99 h.x142
  let x147 := B fun u => s258 h u
  let x160 := B fun u => s260 h u
  let x212 := B fun u => h.t 138 37 rfl h.x138 x175 u
  let x69 := R fun u => h.l 30 13 rfl h.x30 x43 x56 u x82 x95 h.x108 h.x121 h.x134 x147 x160 x173 h.x186 x199 x212
  let x67 := B fun u => h.t 67 2 rfl u x69 x71
  let x194 := B fun u => h.t 142 26 rfl h.x142 x168 u
  let x200 := B fun u => h.t 136 32 rfl h.x136 x168 u
  let x133 := R fun u => s253 h u
  let x203 := B fun u => h.t 133 35 rfl x133 x168 u
  let x188 := R fun u => h.l 161 3 rfl x161 h.x164 x167 h.x170 x173 x176 x179 x182 x185 u x191 x194 x197 x200 x203
  let x88 := B fun u => h.t 88 50 rfl u h.x138 x188
  let x123 := B fun u => s277 h u
  let x144 := B fun u => h.t 120 24 rfl h.x120 u x168
  let x151 := B fun u => s255 h u
  h.l 53 7 rfl x53 x60 x67 h.x74 x81 x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151

theorem s308 (h : Fixed r) : r 161=false → r 174=false → r 80=false → r 173=false → r 169=false → r 167=false → r 162=false → r 89=false → r 179=false → r 63=false → r 172=false → r 171=false → r 125=false → r 53=false → r 99=true → r 168=false → False :=
  fun x161 x174 x80 x173 x169 x167 x162 x89 x179 x63 x172 x171 x125 x53 x99 x168 =>
  let x62 := B fun u => h.t 62 37 rfl u x99 h.x136
  let x107 := B fun u => s256 h u
  let x143 := B fun u => s254 h u
  let x71 := R fun u => h.l 53 9 rfl x53 x62 u x80 x89 h.x98 x107 h.x116 x125 h.x134 x143 h.x152 x161 h.x170 x179
  let x85 := B fun u => h.t 71 14 rfl x71 u x99
  let x151 := B fun u => s255 h u
  let x160 := B fun u => s260 h u
  let x163 := R fun u => h.l 160 1 rfl x160 x161 x162 u h.x164 h.x165 h.x166 x167 x168 x169 h.x170 x171 x172 x173 x174
  let x184 := B fun u => h.t 142 21 rfl h.x142 x163 u
  let x133 := R fun u => s253 h u
  let x195 := B fun u => h.t 71 62 rfl x71 x133 u
  let x206 := B fun u => h.t 120 43 rfl h.x120 x163 u
  h.e 63 11 rfl x63 h.x74 x85 h.x96 x107 h.x118 h.x129 h.x140 x151 x162 x173 x184 x195 x206

theorem s309 (h : Fixed r) : r 95=false → r 158=true → r 173=false → r 167=false → r 162=false → r 91=false → r 89=false → r 179=false → r 63=false → r 172=false → r 171=false → r 175=true → r 191=false → r 125=false → r 176=false → r 182=false → r 185=false → r 81=false → r 199=false → r 53=false → False :=
  fun x95 x158 x173 x167 x162 x91 x89 x179 x63 x172 x171 x175 x191 x125 x176 x182 x185 x81 x199 x53 =>
  let x160 := B fun u => s260 h u
  let x82 := B fun u => h.t 82 38 rfl u h.x120 x158
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x197 := B fun u => h.t 119 39 rfl h.x119 x158 u
  let x97 := B fun u => h.t 97 39 rfl u h.x136 x175
  let x101 := B fun u => h.t 101 37 rfl u h.x138 x175
  let x105 := B fun u => s257 h u
  let x107 := B fun u => s256 h u
  let x99 := R fun u => h.l 89 2 rfl x89 x91 h.x93 x95 x97 u x101 h.x103 x105 x107 h.x109 h.x111 h.x113 h.x115 h.x117
  let x168 := B fun u => s307 h u x82 x80 x197 x173 x167 x89 x179 x175 x191 x125 x176 x182 x185 x81 x199 x53 x95 x99
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x169 := B fun u => s296 h x172 x158 x173 u x95
  let x161 := R fun u => s308 h u x174 x80 x173 x169 x167 x162 x89 x179 x63 x172 x171 x125 x53 x99 x168
  let x184 := B fun u => h.t 138 23 rfl h.x138 x161 u
  let x188 := R fun u => h.l 160 2 rfl x160 x162 h.x164 h.x166 x168 h.x170 x172 x174 x176 h.x178 x180 x182 x184 h.x186 u
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x68 := R fun u => h.l 68 8 rfl u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  let x94 := B fun u => h.t 68 26 rfl x68 u h.x120
  let x144 := B fun u => h.t 68 38 rfl x68 h.x106 u
  let x204 := B fun u => h.t 68 68 rfl x68 h.x136 u
  let x194 := B fun u => s279 h u x158 x144 x204 x188 x68 x184
  let x214 := B fun u => h.t 136 39 rfl h.x136 x175 u
  h.l 74 10 rfl h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 x184 x194 x204 x214

theorem s310 (h : Fixed r) : r 184=false → r 158=true → r 214=false → r 84=false → r 68=true → r 188=true → False :=
  fun x184 x158 x214 x84 x68 x188 =>
  let x94 := B fun u => h.t 68 26 rfl x68 u h.x120
  let x144 := B fun u => h.t 68 38 rfl x68 h.x106 u
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x204 := B fun u => h.t 68 68 rfl x68 h.x136 u
  let x194 := R fun u => h.l 74 10 rfl h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 x184 u x204 x214
  s279 h x194 x158 x144 x204 x188 x68 x184

set_option maxHeartbeats 800000 in
theorem s311 (h : Fixed r) : r 172=false → r 158=true → r 173=false → r 149=true → False :=
  fun x172 x158 x173 x149 =>
  let x105 := B fun u => s257 h u
  let x167 := B fun u => h.t 149 9 rfl x149 x158 u
  let x162 := B fun u => h.t 136 13 rfl h.x136 x149 u
  let x91 := B fun u => h.t 91 29 rfl u h.x120 x149
  let x89 := B fun u => h.t 89 30 rfl u h.x119 x149
  let x179 := B fun u => h.t 119 30 rfl h.x119 x149 u
  let x63 := B fun u => h.t 63 43 rfl u h.x106 x149
  let x171 := B fun u => s302 h u x158 x173 x149 x172
  let x175 := R fun u => s304 h u x158 x173 x149 x172
  let x101 := B fun u => h.t 101 37 rfl u h.x138 x175
  let x97 := B fun u => h.t 97 39 rfl u h.x136 x175
  let x177 := B fun u => s306 h u x91 x101 x97
  let x159 := R fun u => s305 h x177 x158 x149 x171 x175 u
  let x191 := B fun u => h.t 159 16 rfl x159 x175 u
  let x125 := B fun u => h.t 125 17 rfl u h.x142 x159
  let x176 := B fun u => h.t 142 17 rfl h.x142 x159 u
  let x182 := B fun u => h.t 136 23 rfl h.x136 x159 u
  let x133 := R fun u => s253 h u
  let x185 := B fun u => h.t 133 26 rfl x133 x159 u
  let x81 := B fun u => h.t 81 39 rfl u h.x120 x159
  let x199 := B fun u => h.t 119 40 rfl h.x119 x159 u
  let x53 := B fun u => h.t 53 53 rfl u h.x106 x159
  let x95 := R fun u => s309 h u x158 x173 x167 x162 x91 x89 x179 x63 x172 x171 x175 x191 x125 x176 x182 x185 x81 x199 x53
  let x145 := B fun u => h.t 95 25 rfl x95 h.x120 u
  let x214 := B fun u => h.t 136 39 rfl h.x136 x175 u
  let x84 := B fun u => h.t 84 11 rfl u x95 h.x106
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x68 := R fun u => h.l 68 8 rfl u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x188 := R fun u => h.l 84 8 rfl x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196
  let x184 := R fun u => s310 h u x158 x214 x84 x68 x188
  let x161 := B fun u => h.t 138 23 rfl h.x138 u x184
  let x169 := B fun u => s298 h u x158 x173
  let x193 := B fun u => h.t 175 9 rfl x175 x184 u
  let x201 := B fun u => h.t 149 26 rfl x149 x175 u
  let x209 := B fun u => h.t 159 25 rfl x159 x184 u
  h.e 105 8 rfl x105 h.x113 h.x121 h.x129 h.x137 x145 h.x153 x161 x169 x177 x185 x193 x201 x209

theorem s312 (h : Fixed r) : r 188=true → r 180=false → r 196=false → r 54=false → r 155=false → r 149=true → r 144=false → r 195=false → r 68=false → r 14=false → r 73=false → r 171=false → r 56=false → r 28=false → False :=
  fun x188 x180 x196 x54 x155 x149 x144 x195 x68 x14 x73 x171 x56 x28 =>
  let x63 := B fun u => h.t 63 43 rfl u h.x106 x149
  let x133 := R fun u => s253 h u
  let x78 := B fun u => h.t 78 55 rfl u x133 x188
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x60 := R fun u => h.l 52 8 rfl h.x52 u x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x83 := B fun u => h.t 60 23 rfl x60 u h.x106
  let x88 := B fun u => h.t 88 50 rfl u h.x138 x188
  let x123 := B fun u => s277 h u
  let x58 := R fun u => h.l 58 5 rfl u x63 x68 x73 x78 x83 x88 h.x93 h.x98 h.x103 h.x108 h.x113 h.x118 x123 h.x128
  let x86 := R fun u => s147 h u x68
  let x72 := B fun u => h.t 58 14 rfl x58 u x86
  let x90 := B fun u => h.t 60 30 rfl x60 u h.x120
  let x99 := B fun u => h.t 60 39 rfl x60 u h.x138
  let x135 := B fun u => h.t 135 7 rfl u h.x142 x149
  let x162 := B fun u => h.t 136 26 rfl h.x136 u x188
  let x81 := R fun u => h.l 54 9 rfl x54 x63 x72 u x90 x99 h.x108 h.x117 h.x126 x135 x144 h.x153 x162 x171 x180
  let x42 := B fun u => h.t 42 39 rfl u x81 h.x120
  let x91 := B fun u => h.t 91 29 rfl u h.x120 x149
  let x107 := B fun u => s256 h u
  let x147 := B fun u => s258 h u
  let x163 := B fun u => h.t 138 25 rfl h.x138 u x188
  let x179 := B fun u => h.t 119 30 rfl h.x119 x149 u
  let x187 := R fun u => h.l 83 8 rfl x83 x91 x99 x107 h.x115 x123 h.x131 h.x139 x147 x155 x163 x171 x179 u x195
  let x168 := B fun u => h.t 149 19 rfl x149 u x187
  let x182 := B fun u => h.t 58 62 rfl x58 h.x120 u
  h.l 14 14 rfl x14 x28 x42 x56 h.x70 x84 h.x98 h.x112 h.x126 h.x140 h.x154 x168 x182 x196 h.x210

set_option maxHeartbeats 800000 in
theorem s313 (h : Fixed r) : r 184=true → r 158=true → r 173=false → r 149=true → False :=
  fun x184 x158 x173 x149 =>
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x89 := B fun u => h.t 89 30 rfl u h.x119 x149
  let x107 := B fun u => s256 h u
  let x143 := B fun u => s254 h u
  let x161 := B fun u => h.t 138 23 rfl h.x138 u x184
  let x179 := B fun u => h.t 119 30 rfl h.x119 x149 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x155 := B fun u => s284 h u x158
  let x172 := R fun u => s311 h u x158 x173 x149
  let x144 := B fun u => h.t 144 14 rfl u x158 x172
  let x195 := B fun u => h.t 149 23 rfl x149 x172 u
  let x68 := B fun u => h.t 68 52 rfl u h.x120 x172
  let x86 := R fun u => s147 h u x68
  let x14 := B fun u => h.t 14 72 rfl u x86 x158
  let x40 := B fun u => h.t 40 66 rfl u h.x106 x172
  let x53 := B fun u => h.t 53 33 rfl u x86 h.x119
  let x66 := B fun u => h.t 66 53 rfl u h.x119 x172
  let x79 := B fun u => s259 h u
  let x105 := B fun u => s257 h u
  let x133 := R fun u => s253 h u
  let x183 := B fun u => h.t 133 25 rfl x133 x158 u
  let x27 := R fun u => h.l 14 13 rfl x14 u x40 x53 x66 x79 h.x92 x105 h.x118 h.x131 x144 h.x157 h.x170 x183 x196
  let x73 := B fun u => h.t 27 46 rfl x27 u h.x119
  let x171 := B fun u => h.t 158 13 rfl x158 u x184
  let x56 := B fun u => h.t 56 64 rfl u h.x120 x184
  let x28 := B fun u => h.t 28 78 rfl u h.x106 x184
  let x188 := B fun u => s312 h u x180 x196 x54 x155 x149 x144 x195 x68 x14 x73 x171 x56 x28
  let x197 := B fun u => h.t 119 39 rfl h.x119 x158 u
  let x206 := B fun u => h.t 138 34 rfl h.x138 x172 u
  let x125 := R fun u => h.l 80 9 rfl x80 x89 h.x98 x107 h.x116 u h.x134 x143 h.x152 x161 h.x170 x179 x188 x197 x206
  let x87 := B fun u => h.t 87 19 rfl u h.x106 x125
  let x123 := B fun u => s277 h u
  let x135 := B fun u => h.t 135 7 rfl u h.x142 x149
  let x141 := B fun u => h.t 133 8 rfl x133 u x149
  let x147 := B fun u => s258 h u
  let x159 := B fun u => h.t 125 17 rfl x125 h.x142 u
  let x99 := R fun u => h.l 87 6 rfl x87 h.x93 u x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 x171
  let x177 := B fun u => h.t 99 39 rfl x99 h.x138 u
  let x127 := B fun u => h.t 127 11 rfl u h.x138 x149
  let x151 := B fun u => s255 h u
  let x167 := B fun u => h.t 149 9 rfl x149 x158 u
  let x175 := R fun u => s46 h x184 x155 x135 x147 x127 x151 x159 x143 u x179 x123 x158 x167
  s305 h x177 x158 x149 x171 x175 x159

theorem s314 (h : Fixed r) : r 149=true → r 158=true → r 173=false → False :=
  fun x149 x158 x173 =>
  let x63 := B fun u => h.t 63 43 rfl u h.x106 x149
  let x107 := B fun u => s256 h u
  let x151 := B fun u => s255 h u
  let x162 := B fun u => h.t 136 13 rfl h.x136 x149 u
  let x184 := B fun u => s313 h u x158 x173 x149
  let x172 := R fun u => s311 h u x158 x173 x149
  let x195 := B fun u => h.t 149 23 rfl x149 x172 u
  let x206 := B fun u => h.t 138 34 rfl h.x138 x172 u
  let x85 := R fun u => h.e 63 11 rfl x63 h.x74 u h.x96 x107 h.x118 h.x129 h.x140 x151 x162 x173 x184 x195 x206
  let x64 := B fun u => h.t 64 21 rfl u x85 h.x106
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x68 := B fun u => h.t 68 52 rfl u h.x120 x172
  let x86 := R fun u => s147 h u x68
  let x84 := B fun u => h.t 84 1 rfl u x85 x86
  let x144 := B fun u => h.t 144 14 rfl u x158 x172
  let x133 := R fun u => s253 h u
  let x94 := B fun u => h.t 94 39 rfl u x133 x172
  s51 h x64 x184 x174 x54 x84 x144 x94

theorem s315 (h : Fixed r) : r 144=false → r 158=true → r 149=false → r 68=false → False :=
  fun x144 x158 x149 x68 =>
  let x172 := B fun u => s274 h u x149 x158 x144
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x84 := R fun u => h.l 68 8 rfl x68 h.x76 u h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  let x155 := B fun u => s284 h u x158
  let x188 := R fun u => s273 h u x149 x155 x158 x144
  h.t 84 52 rfl x84 h.x136 x188

theorem s316 (h : Fixed r) : r 68=false → r 158=true → r 149=false → False :=
  fun x68 x158 x149 =>
  let x144 := R fun u => s315 h u x158 x149 x68
  let x172 := B fun u => h.t 144 14 rfl x144 x158 u
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x84 := R fun u => h.l 68 8 rfl x68 h.x76 u h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x204 := B fun u => h.t 84 60 rfl x84 x144 u
  let x188 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 u x196 x204
  h.t 84 52 rfl x84 h.x136 x188

theorem s317 (h : Fixed r) : r 149=false → r 158=true → False :=
  fun x149 x158 =>
  let x143 := B fun u => s254 h u
  let x68 := R fun u => s316 h u x158 x149
  let x144 := B fun u => h.t 68 38 rfl x68 h.x106 u
  let x147 := B fun u => s258 h u
  let x150 := B fun u => h.t 142 8 rfl h.x142 u x158
  let x151 := B fun u => s255 h u
  let x155 := B fun u => s284 h u x158
  let x145 := R fun u => h.l 143 1 rfl x143 x144 u h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157
  let x184 := B fun u => h.t 106 39 rfl h.x106 x145 u
  let x174 := B fun u => h.t 142 16 rfl h.x142 x158 u
  let x54 := B fun u => h.t 54 52 rfl u h.x106 x158
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x188 := R fun u => s201 h x68 x180 x196 u
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x94 := B fun u => h.t 68 26 rfl x68 u h.x120
  let x64 := R fun u => s51 h u x184 x174 x54 x84 x144 x94
  let x67 := B fun u => h.t 67 39 rfl u h.x106 x145
  let x214 := R fun u => s310 h x184 x158 u x84 x68 x188
  let x85 := R fun u => s106 h x184 u x67 x94 x214
  h.t 64 21 rfl x64 x85 h.x106

theorem s318 (h : Fixed r) : r 158=true → False :=
  fun x158 =>
  let x180 := B fun u => h.t 136 22 rfl h.x136 x158 u
  let x149 := R fun u => s317 h u x158
  let x173 := R fun u => s314 h x149 x158 u
  let x188 := B fun u => h.t 158 15 rfl x158 x173 u
  let x196 := B fun u => h.t 120 38 rfl h.x120 x158 u
  let x204 := B fun u => h.t 142 31 rfl h.x142 x173 u
  let x172 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 u x180 x188 x196 x204
  let x80 := B fun u => h.t 80 39 rfl u h.x119 x158
  let x89 := B fun u => h.t 89 30 rfl u h.x119 x149
  let x107 := B fun u => s256 h u
  let x125 := B fun u => h.t 125 24 rfl u x149 x173
  let x143 := B fun u => s254 h u
  let x161 := B fun u => h.t 149 12 rfl x149 u x173
  let x179 := B fun u => h.t 119 30 rfl h.x119 x149 u
  let x197 := B fun u => h.t 119 39 rfl h.x119 x158 u
  let x206 := R fun u => h.l 80 9 rfl x80 x89 h.x98 x107 h.x116 x125 h.x134 x143 h.x152 x161 h.x170 x179 x188 x197 u
  h.t 138 34 rfl h.x138 x172 x206

theorem s319 (h : Fixed r) : r 86=false → False :=
  fun x86 =>
  let x158 := B fun u => s318 h u
  h.l 86 6 rfl x86 h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170

theorem s320 (h : Fixed r) : r 176=false → False :=
  fun x176 =>
  let x158 := B fun u => s318 h u
  h.l 92 6 rfl h.x92 h.x98 h.x104 h.x110 h.x116 h.x122 h.x128 h.x134 h.x140 h.x146 h.x152 x158 h.x164 h.x170 x176

theorem s321 (h : Fixed r) : r 53=true → False :=
  fun x53 =>
  let x86 := R fun u => s319 h u
  h.t 53 33 rfl x53 x86 h.x119

theorem s322 (h : Fixed r) : r 39=true → False :=
  fun x39 =>
  let x86 := R fun u => s319 h u
  let x133 := R fun u => s253 h u
  h.t 39 47 rfl x39 x86 x133

theorem s323 (h : Fixed r) : r 180=true → False :=
  fun x180 =>
  let x86 := R fun u => s319 h u
  let x133 := R fun u => s253 h u
  h.t 86 47 rfl x86 x133 x180

theorem s324 (h : Fixed r) : r 34=true → False :=
  fun x34 =>
  let x86 := R fun u => s319 h u
  h.t 34 52 rfl x34 x86 h.x138

theorem s325 (h : Fixed r) : r 190=true → False :=
  fun x190 =>
  let x86 := R fun u => s319 h u
  h.t 86 52 rfl x86 h.x138 x190

theorem s326 (h : Fixed r) : r 159=true → False :=
  fun x159 =>
  let x176 := R fun u => s320 h u
  h.t 142 17 rfl h.x142 x159 x176

theorem s327 (h : Fixed r) : r 141=true → False :=
  fun x141 =>
  let x176 := R fun u => s320 h u
  h.t 106 35 rfl h.x106 x141 x176

theorem s328 (h : Fixed r) : r 214=true → False :=
  fun x214 =>
  let x176 := R fun u => s320 h u
  h.t 138 38 rfl h.x138 x176 x214

theorem s329 (h : Fixed r) : r 216=true → False :=
  fun x216 =>
  let x176 := R fun u => s320 h u
  h.t 136 40 rfl h.x136 x176 x216

theorem s330 (h : Fixed r) : r 90=true → False :=
  fun x90 =>
  let x133 := R fun u => s253 h u
  let x176 := R fun u => s320 h u
  h.t 90 43 rfl x90 x133 x176

theorem s331 (h : Fixed r) : r 64=true → False :=
  fun x64 =>
  let x176 := R fun u => s320 h u
  h.t 64 56 rfl x64 h.x120 x176

theorem s332 (h : Fixed r) : r 62=true → False :=
  fun x62 =>
  let x176 := R fun u => s320 h u
  h.t 62 57 rfl x62 h.x119 x176

theorem s333 (h : Fixed r) : r 84=false → r 135=false → r 188=false → r 68=false → r 144=false → r 174=false → r 202=false → r 94=false → r 184=false → False :=
  fun x84 x135 x188 x68 x144 x174 x202 x94 x184 =>
  let x34 := B fun u => s324 h u
  let x64 := B fun u => s331 h u
  let x54 := R fun u => s51 h x64 x184 x174 u x84 x144 x94
  let x60 := R fun u => h.l 52 8 rfl h.x52 u x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x48 := B fun u => h.t 48 6 rfl u x54 x60
  let x62 := B fun u => s332 h u
  let x90 := B fun u => s330 h u
  let x160 := B fun u => s260 h u
  let x216 := B fun u => s329 h u
  let x20 := R fun u => h.l 20 14 rfl u x34 x48 x62 h.x76 x90 h.x104 h.x118 h.x132 h.x146 x160 x174 x188 x202 x216
  let x87 := B fun u => h.t 54 33 rfl x54 u h.x120
  let x99 := B fun u => h.t 60 39 rfl x60 u h.x138
  let x105 := B fun u => s257 h u
  let x123 := B fun u => s277 h u
  let x141 := B fun u => s327 h u
  let x147 := B fun u => s258 h u
  let x159 := B fun u => s326 h u
  let x81 := R fun u => h.l 81 6 rfl u x87 h.x93 x99 x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165
  h.t 20 61 rfl x20 x81 h.x142

set_option maxHeartbeats 800000 in
theorem s334 (h : Fixed r) : r 172=true → r 149=true → r 188=false → r 144=false → False :=
  fun x172 x149 x188 x144 =>
  let x89 := B fun u => h.t 89 30 rfl u h.x119 x149
  let x107 := B fun u => s256 h u
  let x63 := B fun u => h.t 63 43 rfl u h.x106 x149
  let x135 := B fun u => h.t 135 7 rfl u h.x142 x149
  let x68 := B fun u => h.t 68 52 rfl u h.x120 x172
  let x176 := R fun u => s320 h u
  let x174 := B fun u => h.t 172 2 rfl x172 u x176
  let x202 := B fun u => h.t 142 30 rfl h.x142 x172 u
  let x133 := R fun u => s253 h u
  let x94 := B fun u => h.t 94 39 rfl u x133 x172
  let x155 := B fun u => h.t 138 17 rfl h.x138 u x172
  let x159 := B fun u => s326 h u
  let x158 := B fun u => s318 h u
  let x162 := B fun u => h.t 136 13 rfl h.x136 x149 u
  let x184 := B fun u => s63 h u x155 x159 x158 x162
  let x84 := R fun u => s333 h u x135 x188 x68 x144 x174 x202 x94 x184
  let x86 := R fun u => s319 h u
  let x85 := B fun u => h.t 84 1 rfl x84 u x86
  let x151 := B fun u => s255 h u
  let x195 := B fun u => h.t 149 23 rfl x149 x172 u
  let x206 := B fun u => h.t 138 34 rfl h.x138 x172 u
  let x173 := R fun u => h.e 63 11 rfl x63 h.x74 x85 h.x96 x107 h.x118 h.x129 h.x140 x151 x162 u x184 x195 x206
  let x125 := B fun u => h.t 125 24 rfl u x149 x173
  let x143 := B fun u => s254 h u
  let x161 := B fun u => h.t 149 12 rfl x149 u x173
  let x179 := B fun u => h.t 119 30 rfl h.x119 x149 u
  let x197 := B fun u => h.t 149 24 rfl x149 x173 u
  let x182 := B fun u => h.t 84 49 rfl x84 x133 u
  let x190 := B fun u => s325 h u
  let x214 := B fun u => s328 h u
  let x194 := R fun u => h.l 158 4 rfl x158 x162 h.x166 h.x170 x174 h.x178 x182 h.x186 x190 u h.x198 x202 x206 h.x210 x214
  let x215 := B fun u => h.t 173 21 rfl x173 x194 u
  h.l 89 9 rfl x89 h.x98 x107 h.x116 x125 h.x134 x143 h.x152 x161 h.x170 x179 x188 x197 x206 x215

theorem s335 (h : Fixed r) : r 144=false → r 149=true → r 188=false → False :=
  fun x144 x149 x188 =>
  let x172 := B fun u => s334 h u x149 x188 x144
  let x180 := B fun u => s323 h u
  let x84 := R fun u => h.l 76 8 rfl h.x76 u h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 x188
  let x86 := R fun u => s319 h u
  let x88 := B fun u => h.t 84 2 rfl x84 x86 u
  let x123 := B fun u => s277 h u
  let x151 := B fun u => s255 h u
  let x158 := B fun u => s318 h u
  let x179 := B fun u => h.t 119 30 rfl h.x119 x149 u
  let x95 := R fun u => h.l 88 7 rfl x88 u h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151 x158 h.x165 x172 x179 h.x186
  h.t 84 11 rfl x84 x95 h.x106

theorem s336 (h : Fixed r) : r 172=false → r 149=true → r 188=false → r 49=false → r 35=false → r 26=false → r 204=false → r 19=false → False :=
  fun x172 x149 x188 x49 x35 x26 x204 x19 =>
  let x180 := B fun u => s323 h u
  let x196 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 x188 u x204
  let x44 := B fun u => h.t 44 76 rfl u h.x120 x196
  let x53 := B fun u => s321 h u
  let x62 := B fun u => s332 h u
  let x80 := B fun u => h.t 80 58 rfl u h.x138 x196
  let x89 := B fun u => h.t 89 30 rfl u h.x119 x149
  let x107 := B fun u => s256 h u
  let x144 := R fun u => s335 h u x149 x188
  let x125 := B fun u => h.t 106 19 rfl h.x106 u x144
  let x143 := B fun u => s254 h u
  let x71 := R fun u => h.l 26 9 rfl x26 x35 x44 x53 x62 u x80 x89 h.x98 x107 h.x116 x125 h.x134 x143 h.x152
  let x4 := B fun u => h.t 4 67 rfl u x71 h.x138
  let x34 := B fun u => s324 h u
  let x64 := B fun u => s331 h u
  let x79 := B fun u => s259 h u
  let x94 := B fun u => h.t 94 25 rfl u h.x119 x144
  let x169 := B fun u => h.t 142 27 rfl h.x142 u x196
  let x133 := R fun u => s253 h u
  let x155 := B fun u => h.t 133 11 rfl x133 x144 u
  let x159 := B fun u => s326 h u
  let x158 := B fun u => s318 h u
  let x162 := B fun u => h.t 136 13 rfl h.x136 x149 u
  let x184 := B fun u => s63 h u x155 x159 x158 x162
  let x150 := B fun u => h.t 138 6 rfl h.x138 x144 u
  let x160 := B fun u => s260 h u
  let x168 := B fun u => h.t 120 24 rfl h.x120 x144 u
  let x174 := R fun u => h.l 146 2 rfl h.x146 h.x148 x150 h.x152 h.x154 h.x156 x158 x160 x162 h.x164 h.x166 x168 h.x170 x172 u
  let x199 := B fun u => h.t 149 25 rfl x149 x174 u
  let x214 := B fun u => s328 h u
  h.l 4 15 rfl x4 x19 x34 x49 x64 x79 x94 h.x109 h.x124 h.x139 h.x154 x169 x184 x199 x214

set_option maxHeartbeats 800000 in
theorem s337 (h : Fixed r) : r 84=true → r 149=true → False :=
  fun x84 x149 =>
  let x26 := B fun u => h.t 26 58 rfl u x84 h.x142
  let x39 := B fun u => s322 h u
  let x63 := B fun u => h.t 63 43 rfl u h.x106 x149
  let x86 := R fun u => s319 h u
  let x85 := B fun u => h.t 84 1 rfl x84 u x86
  let x107 := B fun u => s256 h u
  let x151 := B fun u => s255 h u
  let x162 := B fun u => h.t 136 13 rfl h.x136 x149 u
  let x133 := R fun u => s253 h u
  let x188 := B fun u => h.t 84 52 rfl x84 h.x136 u
  let x144 := R fun u => s335 h u x149 x188
  let x155 := B fun u => h.t 133 11 rfl x133 x144 u
  let x159 := B fun u => s326 h u
  let x158 := B fun u => s318 h u
  let x184 := B fun u => s63 h u x155 x159 x158 x162
  let x49 := B fun u => h.t 49 35 rfl u x84 h.x119
  let x35 := B fun u => h.t 35 49 rfl u x84 x133
  let x204 := B fun u => h.t 84 60 rfl x84 x144 u
  let x19 := B fun u => h.t 19 65 rfl u x84 x149
  let x172 := R fun u => s336 h u x149 x188 x49 x35 x26 x204 x19
  let x195 := B fun u => h.t 149 23 rfl x149 x172 u
  let x206 := B fun u => h.t 138 34 rfl h.x138 x172 u
  let x173 := R fun u => h.e 63 11 rfl x63 h.x74 x85 h.x96 x107 h.x118 h.x129 h.x140 x151 x162 u x184 x195 x206
  let x65 := B fun u => h.t 65 54 rfl u h.x119 x173
  let x176 := R fun u => s320 h u
  let x174 := B fun u => h.t 172 2 rfl x172 u x176
  let x182 := B fun u => h.t 84 49 rfl x84 x133 u
  let x190 := B fun u => s325 h u
  let x202 := B fun u => h.t 86 58 rfl x86 x144 u
  let x214 := B fun u => s328 h u
  let x194 := R fun u => h.l 158 4 rfl x158 x162 h.x166 h.x170 x174 h.x178 x182 h.x186 x190 u h.x198 x202 x206 h.x210 x214
  let x78 := B fun u => h.t 78 58 rfl u h.x136 x194
  let x91 := B fun u => h.t 91 29 rfl u h.x120 x149
  let x143 := B fun u => s254 h u
  let x169 := B fun u => h.t 119 25 rfl h.x119 x144 u
  let x208 := B fun u => h.t 144 32 rfl x144 x176 u
  h.l 26 13 rfl x26 x39 h.x52 x65 x78 x91 h.x104 h.x117 h.x130 x143 h.x156 x169 x182 x195 x208

theorem s338 (h : Fixed r) : r 173=true → r 149=true → r 188=false → False :=
  fun x173 x149 x188 =>
  let x123 := B fun u => s277 h u
  let x135 := B fun u => h.t 135 7 rfl u h.x142 x149
  let x141 := B fun u => s327 h u
  let x147 := B fun u => s258 h u
  let x159 := B fun u => s326 h u
  let x84 := B fun u => s337 h u x149
  let x180 := B fun u => s323 h u
  let x172 := R fun u => h.l 76 8 rfl h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 u x180 x188
  let x171 := B fun u => h.t 171 1 rfl u x172 x173
  let x151 := B fun u => s255 h u
  let x133 := R fun u => s253 h u
  let x144 := R fun u => s335 h u x149 x188
  let x155 := B fun u => h.t 133 11 rfl x133 x144 u
  let x158 := B fun u => s318 h u
  let x160 := B fun u => s260 h u
  let x161 := B fun u => h.t 149 12 rfl x149 u x173
  let x162 := B fun u => h.t 136 13 rfl h.x136 x149 u
  let x163 := R fun u => h.l 151 1 rfl x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159 x160 x161 x162 u h.x164 h.x165
  let x177 := B fun u => h.t 149 14 rfl x149 x163 u
  let x183 := B fun u => h.t 163 10 rfl x163 x173 u
  let x176 := R fun u => s320 h u
  let x189 := B fun u => h.t 163 13 rfl x163 x176 u
  let x195 := B fun u => h.t 149 23 rfl x149 x172 u
  h.l 111 6 rfl h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 x171 x177 x183 x189 x195

set_option maxHeartbeats 800000 in
theorem s339 (h : Fixed r) : r 188=false → r 149=true → False :=
  fun x188 x149 =>
  let x105 := B fun u => s257 h u
  let x144 := R fun u => s335 h u x149 x188
  let x125 := B fun u => h.t 106 19 rfl h.x106 u x144
  let x160 := B fun u => s260 h u
  let x84 := B fun u => s337 h u x149
  let x180 := B fun u => s323 h u
  let x172 := R fun u => h.l 76 8 rfl h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 u x180 x188
  let x176 := R fun u => s320 h u
  let x174 := B fun u => h.t 172 2 rfl x172 u x176
  let x63 := B fun u => h.t 63 43 rfl u h.x106 x149
  let x107 := B fun u => s256 h u
  let x151 := B fun u => s255 h u
  let x162 := B fun u => h.t 136 13 rfl h.x136 x149 u
  let x173 := B fun u => s338 h u x149 x188
  let x133 := R fun u => s253 h u
  let x155 := B fun u => h.t 133 11 rfl x133 x144 u
  let x159 := B fun u => s326 h u
  let x158 := B fun u => s318 h u
  let x184 := B fun u => s63 h u x155 x159 x158 x162
  let x195 := B fun u => h.t 149 23 rfl x149 x172 u
  let x206 := B fun u => h.t 138 34 rfl h.x138 x172 u
  let x85 := R fun u => h.e 63 11 rfl x63 h.x74 u h.x96 x107 h.x118 h.x129 h.x140 x151 x162 x173 x184 x195 x206
  let x181 := B fun u => h.t 85 48 rfl x85 x133 u
  let x86 := R fun u => s319 h u
  let x202 := B fun u => h.t 86 58 rfl x86 x144 u
  let x167 := R fun u => h.l 104 7 rfl h.x104 h.x111 h.x118 x125 h.x132 h.x139 h.x146 h.x153 x160 u x174 x181 x188 x195 x202
  let x179 := B fun u => h.t 119 30 rfl h.x119 x149 u
  let x182 := B fun u => h.t 106 38 rfl h.x106 x144 u
  let x190 := B fun u => s325 h u
  let x214 := B fun u => s328 h u
  let x194 := R fun u => h.l 158 4 rfl x158 x162 h.x166 h.x170 x174 h.x178 x182 h.x186 x190 u h.x198 x202 x206 h.x210 x214
  let x183 := B fun u => h.t 172 11 rfl x172 u x194
  let x185 := B fun u => h.t 176 9 rfl x176 u x194
  let x187 := B fun u => h.t 85 51 rfl x85 h.x136 u
  let x191 := B fun u => h.t 85 53 rfl x85 h.x138 u
  let x192 := B fun u => h.t 106 43 rfl h.x106 x149 u
  let x189 := R fun u => h.l 178 1 rfl h.x178 x179 x180 x181 x182 x183 x184 x185 h.x186 x187 x188 u x190 x191 x192
  let x145 := B fun u => h.t 145 22 rfl u x167 x189
  let x161 := B fun u => h.t 133 28 rfl x133 u x189
  let x169 := B fun u => h.t 119 25 rfl h.x119 x144 u
  let x177 := B fun u => h.t 167 5 rfl x167 x172 u
  let x87 := B fun u => h.t 85 1 rfl x85 x86 u
  let x68 := B fun u => h.t 68 38 rfl u h.x106 x144
  let x60 := R fun u => h.l 52 8 rfl h.x52 u x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x99 := B fun u => h.t 60 39 rfl x60 u h.x138
  let x123 := B fun u => s277 h u
  let x135 := B fun u => h.t 135 7 rfl u h.x142 x149
  let x141 := B fun u => s327 h u
  let x147 := B fun u => s258 h u
  let x171 := R fun u => h.l 87 6 rfl x87 h.x93 x99 x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 u
  let x193 := B fun u => h.t 149 22 rfl x149 x171 u
  let x26 := B fun u => h.t 26 59 rfl u x85 x144
  let x39 := B fun u => s322 h u
  let x78 := B fun u => h.t 78 58 rfl u h.x136 x194
  let x91 := B fun u => h.t 91 29 rfl u h.x120 x149
  let x143 := B fun u => s254 h u
  let x208 := B fun u => h.t 144 32 rfl x144 x176 u
  let x65 := R fun u => h.l 26 13 rfl x26 x39 h.x52 u x78 x91 h.x104 h.x117 h.x130 x143 h.x156 x169 x182 x195 x208
  let x201 := B fun u => h.t 65 68 rfl x65 x133 u
  let x209 := B fun u => h.t 133 38 rfl x133 x171 u
  h.e 105 8 rfl x105 h.x113 h.x121 h.x129 h.x137 x145 h.x153 x161 x169 x177 x185 x193 x201 x209

set_option maxHeartbeats 800000 in
theorem s340 (h : Fixed r) : r 172=true → r 149=true → False :=
  fun x172 x149 =>
  let x91 := B fun u => h.t 91 29 rfl u h.x120 x149
  let x133 := R fun u => s253 h u
  let x94 := B fun u => h.t 94 39 rfl u x133 x172
  let x63 := B fun u => h.t 63 43 rfl u h.x106 x149
  let x68 := B fun u => h.t 68 52 rfl u h.x120 x172
  let x84 := B fun u => s337 h u x149
  let x60 := R fun u => h.l 52 8 rfl h.x52 u x68 h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164
  let x86 := R fun u => s319 h u
  let x73 := B fun u => h.t 60 13 rfl x60 u x86
  let x188 := R fun u => s339 h u x149
  let x78 := B fun u => h.t 78 55 rfl u x133 x188
  let x83 := B fun u => h.t 60 23 rfl x60 u h.x106
  let x88 := B fun u => h.t 88 50 rfl u h.x138 x188
  let x123 := B fun u => s277 h u
  let x58 := R fun u => h.l 58 5 rfl u x63 x68 x73 x78 x83 x88 h.x93 h.x98 h.x103 h.x108 h.x113 h.x118 x123 h.x128
  let x97 := B fun u => h.t 58 39 rfl x58 u h.x136
  let x99 := B fun u => h.t 60 39 rfl x60 u h.x138
  let x101 := B fun u => h.t 60 41 rfl x60 u h.x142
  let x95 := R fun u => s1 h x91 u x94 x97 x99 x101
  let x135 := B fun u => h.t 135 7 rfl u h.x142 x149
  let x141 := B fun u => s327 h u
  let x147 := B fun u => s258 h u
  let x159 := B fun u => s326 h u
  let x177 := B fun u => s306 h u x91 x101 x97
  let x158 := B fun u => s318 h u
  let x162 := B fun u => h.t 136 13 rfl h.x136 x149 u
  let x176 := R fun u => s320 h u
  let x174 := B fun u => h.t 172 2 rfl x172 u x176
  let x182 := B fun u => h.t 176 6 rfl x176 u x188
  let x190 := B fun u => s325 h u
  let x202 := B fun u => h.t 142 30 rfl h.x142 x172 u
  let x206 := B fun u => h.t 138 34 rfl h.x138 x172 u
  let x214 := B fun u => s328 h u
  let x194 := R fun u => h.l 158 4 rfl x158 x162 h.x166 h.x170 x174 h.x178 x182 h.x186 x190 u h.x198 x202 x206 h.x210 x214
  let x183 := B fun u => h.t 172 11 rfl x172 u x194
  let x155 := B fun u => h.t 138 17 rfl h.x138 u x172
  let x160 := B fun u => s260 h u
  let x163 := B fun u => h.t 138 25 rfl h.x138 u x188
  let x161 := R fun u => h.l 152 1 rfl h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159 x160 u x162 x163 h.x164 h.x165 h.x166
  let x189 := B fun u => h.t 133 28 rfl x133 x161 u
  let x195 := B fun u => h.t 149 23 rfl x149 x172 u
  let x171 := R fun u => h.l 111 6 rfl h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 u x177 x183 x189 x195
  h.t 95 38 rfl x95 x133 x171

theorem s341 (h : Fixed r) : r 149=true → False :=
  fun x149 =>
  let x105 := B fun u => s257 h u
  let x123 := B fun u => s277 h u
  let x135 := B fun u => h.t 135 7 rfl u h.x142 x149
  let x141 := B fun u => s327 h u
  let x147 := B fun u => s258 h u
  let x159 := B fun u => s326 h u
  let x188 := R fun u => s339 h u x149
  let x88 := B fun u => h.t 88 50 rfl u h.x138 x188
  let x84 := B fun u => s337 h u x149
  let x172 := B fun u => s340 h u x149
  let x180 := B fun u => s323 h u
  let x68 := R fun u => h.l 68 8 rfl u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  let x144 := B fun u => h.t 68 38 rfl x68 h.x106 u
  let x151 := B fun u => s255 h u
  let x158 := B fun u => s318 h u
  let x179 := B fun u => h.t 119 30 rfl h.x119 x149 u
  let x95 := R fun u => h.l 88 7 rfl x88 u h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151 x158 h.x165 x172 x179 h.x186
  let x133 := R fun u => s253 h u
  let x171 := B fun u => h.t 95 38 rfl x95 x133 u
  let x177 := B fun u => h.t 95 41 rfl x95 h.x136 u
  let x176 := R fun u => s320 h u
  let x200 := B fun u => h.t 176 12 rfl x176 x188 u
  let x193 := R fun u => h.l 102 7 rfl h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151 x158 h.x165 x172 x179 h.x186 u x200
  let x183 := B fun u => h.t 183 5 rfl u x188 x193
  let x189 := B fun u => h.t 95 47 rfl x95 h.x142 u
  h.l 105 6 rfl x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 x171 x177 x183 x189

theorem s342 (h : Fixed r) : r 174=false → r 172=false → r 162=false → r 84=false → r 184=false → False :=
  fun x174 x172 x162 x84 x184 =>
  let x180 := B fun u => s323 h u
  let x68 := R fun u => h.l 68 8 rfl u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  let x94 := B fun u => h.t 68 26 rfl x68 u h.x120
  let x144 := B fun u => h.t 68 38 rfl x68 h.x106 u
  let x204 := B fun u => h.t 68 68 rfl x68 h.x136 u
  let x214 := B fun u => s328 h u
  let x194 := R fun u => h.l 74 10 rfl h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174 x184 u x204 x214
  let x150 := B fun u => h.t 106 44 rfl h.x106 u x194
  let x158 := B fun u => s318 h u
  let x160 := B fun u => s260 h u
  let x168 := B fun u => h.t 142 26 rfl h.x142 u x194
  h.l 146 2 rfl h.x146 h.x148 x150 h.x152 h.x154 h.x156 x158 x160 x162 h.x164 h.x166 x168 h.x170 x172 x174

theorem s343 (h : Fixed r) : r 184=false → r 172=false → r 188=true → False :=
  fun x184 x172 x188 =>
  let x147 := B fun u => s258 h u
  let x149 := B fun u => s341 h u
  let x151 := B fun u => s255 h u
  let x162 := B fun u => h.t 136 26 rfl h.x136 u x188
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x174 := R fun u => s342 h u x172 x162 x84 x184
  let x155 := B fun u => h.t 136 19 rfl h.x136 u x174
  let x158 := B fun u => s318 h u
  let x159 := B fun u => s326 h u
  let x160 := B fun u => s260 h u
  let x150 := R fun u => h.l 146 1 rfl h.x146 x147 h.x148 x149 u x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159 x160
  let x163 := B fun u => h.t 138 25 rfl h.x138 u x188
  let x176 := R fun u => s320 h u
  let x175 := B fun u => h.t 174 1 rfl x174 u x176
  let x181 := B fun u => h.t 174 7 rfl x174 u x188
  let x161 := R fun u => s14 h x174 u x163 x188
  let x187 := B fun u => h.t 161 13 rfl x161 x174 u
  let x190 := B fun u => s325 h u
  let x169 := R fun u => h.l 148 3 rfl h.x148 x151 h.x154 h.x157 x160 x163 h.x166 u x172 x175 h.x178 x181 x184 x187 x190
  h.t 150 19 rfl x150 x169 x188

theorem s344 (h : Fixed r) : r 172=false → r 188=true → False :=
  fun x172 x188 =>
  let x184 := R fun u => s343 h u x172 x188
  let x147 := B fun u => s258 h u
  let x151 := B fun u => s255 h u
  let x159 := B fun u => s326 h u
  let x158 := B fun u => s318 h u
  let x149 := B fun u => s341 h u
  let x155 := R fun u => s24 h x184 u x147 x151 x159 x158 x149
  let x83 := B fun u => h.t 83 36 rfl u h.x119 x155
  let x90 := B fun u => s330 h u
  let x34 := B fun u => s324 h u
  let x54 := B fun u => h.t 54 65 rfl u h.x119 x184
  let x64 := B fun u => s331 h u
  let x84 := B fun u => h.t 84 52 rfl u h.x136 x188
  let x180 := B fun u => s323 h u
  let x68 := R fun u => h.l 68 8 rfl u h.x76 x84 h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180
  let x94 := B fun u => h.t 68 26 rfl x68 u h.x120
  let x144 := B fun u => h.t 68 38 rfl x68 h.x106 u
  let x174 := B fun u => h.t 136 19 rfl h.x136 x155 u
  let x44 := R fun u => h.l 34 10 rfl x34 u x54 x64 h.x74 x84 x94 h.x104 h.x114 h.x124 h.x134 x144 h.x154 h.x164 x174
  let x160 := B fun u => s260 h u
  let x162 := B fun u => h.t 136 26 rfl h.x136 u x188
  let x176 := R fun u => s320 h u
  let x168 := B fun u => h.t 168 8 rfl u x176 x184
  let x150 := R fun u => h.l 146 2 rfl h.x146 h.x148 u h.x152 h.x154 h.x156 x158 x160 x162 h.x164 h.x166 x168 h.x170 x172 x174
  let x97 := B fun u => h.t 44 53 rfl x44 u x150
  let x125 := B fun u => s236 h x150 x155 u x188
  let x167 := B fun u => h.t 150 17 rfl x150 u x184
  let x181 := B fun u => h.t 119 31 rfl h.x119 x150 u
  h.l 83 7 rfl x83 x90 x97 h.x104 h.x111 h.x118 x125 h.x132 h.x139 h.x146 h.x153 x160 x167 x174 x181

theorem s345 (h : Fixed r) : r 162=true → False :=
  fun x162 =>
  let x147 := B fun u => s258 h u
  let x149 := B fun u => s341 h u
  let x150 := B fun u => h.t 138 12 rfl h.x138 u x162
  let x151 := B fun u => s255 h u
  let x158 := B fun u => s318 h u
  let x159 := B fun u => s326 h u
  let x160 := B fun u => s260 h u
  let x155 := R fun u => h.l 146 1 rfl h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 u h.x156 h.x157 x158 x159 x160
  let x172 := B fun u => h.t 138 17 rfl h.x138 x155 u
  let x180 := B fun u => s323 h u
  let x188 := B fun u => h.t 136 26 rfl h.x136 x162 u
  let x204 := B fun u => h.t 120 42 rfl h.x120 x162 u
  let x196 := R fun u => h.l 92 8 rfl h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 x188 u x204
  let x88 := B fun u => h.t 88 54 rfl u h.x142 x196
  let x84 := R fun u => h.l 76 8 rfl h.x76 u h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 x188
  let x95 := B fun u => h.t 84 11 rfl x84 u h.x106
  let x123 := B fun u => s277 h u
  let x133 := R fun u => s253 h u
  let x144 := B fun u => h.t 133 11 rfl x133 u x155
  let x179 := B fun u => h.t 162 17 rfl x162 u x196
  h.l 88 7 rfl x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151 x158 h.x165 x172 x179 h.x186

set_option maxHeartbeats 800000 in
theorem s346 (h : Fixed r) : r 144=false → r 172=false → False :=
  fun x144 x172 =>
  let x105 := B fun u => s257 h u
  let x123 := B fun u => s277 h u
  let x86 := R fun u => s319 h u
  let x180 := B fun u => s323 h u
  let x188 := B fun u => s344 h x172 u
  let x84 := R fun u => h.l 76 8 rfl h.x76 u h.x92 h.x100 h.x108 h.x116 h.x124 h.x132 h.x140 h.x148 h.x156 h.x164 x172 x180 x188
  let x133 := R fun u => s253 h u
  let x35 := B fun u => h.t 35 49 rfl u x84 x133
  let x48 := B fun u => h.t 48 36 rfl u x84 h.x120
  let x88 := B fun u => h.t 84 2 rfl x84 x86 u
  let x95 := B fun u => h.t 84 11 rfl x84 u h.x106
  let x151 := B fun u => s255 h u
  let x158 := B fun u => s318 h u
  let x179 := R fun u => h.l 88 7 rfl x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151 x158 h.x165 x172 u h.x186
  let x61 := B fun u => h.t 61 59 rfl u h.x120 x179
  let x87 := B fun u => h.t 87 46 rfl u x133 x179
  let x81 := R fun u => h.l 74 7 rfl h.x74 u x88 x95 h.x102 h.x109 h.x116 x123 h.x130 h.x137 x144 x151 x158 h.x165 x172
  let x191 := B fun u => h.t 81 55 rfl x81 h.x136 u
  let x204 := R fun u => h.e 35 13 rfl x35 x48 x61 h.x74 x87 h.x100 h.x113 h.x126 h.x139 h.x152 h.x165 h.x178 x191 u
  let x145 := B fun u => h.t 86 59 rfl x86 u x204
  let x147 := B fun u => s258 h u
  let x149 := B fun u => s341 h u
  let x155 := B fun u => h.t 106 49 rfl h.x106 u x204
  let x159 := B fun u => s326 h u
  let x150 := R fun u => h.l 145 1 rfl x145 h.x146 x147 h.x148 x149 u x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159
  let x135 := B fun u => h.t 120 15 rfl h.x120 u x150
  let x141 := B fun u => s327 h u
  let x171 := B fun u => h.t 138 33 rfl h.x138 u x204
  let x177 := B fun u => h.t 150 27 rfl x150 u x204
  let x99 := R fun u => h.l 93 6 rfl h.x93 u x105 h.x111 h.x117 x123 h.x129 x135 x141 x147 h.x153 x159 h.x165 x171 x177
  let x60 := B fun u => h.t 60 39 rfl u x99 h.x138
  let x22 := B fun u => h.t 22 64 rfl u x86 x150
  let x9 := R fun u => h.l 9 13 rfl u x22 x35 x48 x61 h.x74 x87 h.x100 h.x113 h.x126 h.x139 h.x152 h.x165 h.x178 x191
  let x71 := B fun u => h.t 9 62 rfl x9 u x133
  let x82 := B fun u => h.t 82 2 rfl u x84 x86
  let x181 := B fun u => h.t 119 31 rfl h.x119 x150 u
  let x192 := B fun u => h.t 84 54 rfl x84 h.x138 u
  let x203 := B fun u => h.t 81 61 rfl x81 h.x142 u
  let x214 := B fun u => s328 h u
  h.l 60 11 rfl x60 x71 x82 h.x93 h.x104 h.x115 h.x126 h.x137 h.x148 x159 h.x170 x181 x192 x203 x214

theorem s347 (h : Fixed r) : r 144=true → False :=
  fun x144 =>
  let x133 := R fun u => s253 h u
  let x147 := B fun u => s258 h u
  let x149 := B fun u => s341 h u
  let x150 := B fun u => h.t 138 6 rfl h.x138 x144 u
  let x151 := B fun u => s255 h u
  let x158 := B fun u => s318 h u
  let x159 := B fun u => s326 h u
  let x160 := B fun u => s260 h u
  let x155 := R fun u => h.l 146 1 rfl h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 u h.x156 h.x157 x158 x159 x160
  h.t 133 11 rfl x133 x144 x155

theorem s348 (h : Fixed r) : r 172=false → False :=
  fun x172 =>
  let x144 := B fun u => s347 h u
  s346 h x144 x172

theorem s349 (h : Fixed r) : r 155=true → False :=
  fun x155 =>
  let x172 := R fun u => s348 h u
  h.t 138 17 rfl h.x138 x155 x172

theorem s350 (h : Fixed r) : r 150=false → False :=
  fun x150 =>
  let x147 := B fun u => s258 h u
  let x149 := B fun u => s341 h u
  let x151 := B fun u => s255 h u
  let x155 := B fun u => s349 h u
  let x158 := B fun u => s318 h u
  let x159 := B fun u => s326 h u
  let x160 := B fun u => s260 h u
  h.l 146 1 rfl h.x146 x147 h.x148 x149 x150 x151 h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159 x160

theorem s351 (h : Fixed r) : r 161=true → False :=
  fun x161 =>
  let x150 := R fun u => s350 h u
  let x172 := R fun u => s348 h u
  h.t 150 11 rfl x150 x161 x172

theorem s352 (h : Fixed r) : r 163=true → False :=
  fun x163 =>
  let x150 := R fun u => s350 h u
  let x176 := R fun u => s320 h u
  h.t 150 13 rfl x150 x163 x176

theorem s353 (h : Fixed r) : False :=
  let x155 := B fun u => s349 h u
  let x158 := B fun u => s318 h u
  let x159 := B fun u => s326 h u
  let x160 := B fun u => s260 h u
  let x161 := B fun u => s351 h u
  let x162 := B fun u => s345 h u
  let x163 := B fun u => s352 h u
  h.l 152 1 rfl h.x152 h.x153 h.x154 x155 h.x156 h.x157 x158 x159 x160 x161 x162 x163 h.x164 h.x165 h.x166

end OMA.Endpoint119

open OMA.Endpoint119

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro f b108 r119 mid r106 r120 r136 r138 r142 extra no3 no15
  by_contra missing
  let g : ℕ → Bool := fun n => f (Fin.ofNat 217 n)
  apply s353 (r := g)
  apply propagate
  refine ⟨?_, ?_, ?_, r106, r119, r120, r136, r138, r142, b108,
    mid 109 (by decide) (by decide),
    mid 110 (by decide) (by decide),
    mid 111 (by decide) (by decide),
    mid 112 (by decide) (by decide),
    mid 113 (by decide) (by decide),
    mid 114 (by decide) (by decide),
    mid 115 (by decide) (by decide),
    mid 116 (by decide) (by decide),
    mid 117 (by decide) (by decide),
    mid 118 (by decide) (by decide),
    extra 30 (by decide),
    extra 36 (by decide),
    extra 52 (by decide),
    extra 103 (by decide),
    extra 126 (by decide),
    extra 154 (by decide),
    extra 186 (by decide),
    extra 198 (by decide),
    extra 210 (by decide)⟩
  · intro a d ok p0 p1 p2
    obtain ⟨hd, he⟩ := of_decide_eq_true ok
    apply no3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd he
    intro t
    change g (a + t.val * d) = true
    fin_cases t <;> assumption
  · intro a d ok p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14
    obtain ⟨hd, he⟩ := of_decide_eq_true ok
    apply no15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd he
    intro t
    change g (a + t.val * d) = false
    fin_cases t <;> assumption
  · intro a d ok p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
    obtain ⟨hd, he⟩ := of_decide_eq_true ok
    apply missing
    refine ⟨⟨d, by omega⟩, hd, ?_⟩
    intro t
    change g (217 - (14 - t.val) * d) = false
    have e : 217 - (14 - t.val) * d = a + t.val * d := by
      rw [Nat.sub_mul]
      have ht : t.val * d ≤ 14*d := Nat.mul_le_mul_right d (by omega)
      omega
    rw [e]
    fin_cases t <;> assumption
