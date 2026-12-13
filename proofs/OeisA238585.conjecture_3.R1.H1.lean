import OMAReductions.R_OeisA238585_conjecture_3_R1

-- Step OeisA238585.conjecture_3.R1.H1: hypothesis H1 of reduction OeisA238585.conjecture_3.R1
-- Credit: @dogaozden

namespace OMA.A238585c3

theorem sP (k k' v : ℕ) (e : k' = k + 1) (h : k'.Prime) (hv : Nat.primeCounting k = v) :
    Nat.primeCounting k' = v + 1 := by
  subst e
  rw [← hv, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_succ, if_pos h, Finset.card_insert_of_notMem (Nat.notMem_primesLE k)]

theorem sN (k k' v : ℕ) (e : k' = k + 1) (h : ¬ k'.Prime) (hv : Nat.primeCounting k = v) :
    Nat.primeCounting k' = v := by
  subst e
  rw [← hv, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_succ, if_neg h]

theorem pc0 : Nat.primeCounting 0 = 0 := Nat.primeCounting_zero
theorem pc1 : Nat.primeCounting 1 = 0 := sN 0 1 0 rfl (by norm_num) pc0
theorem pc2 : Nat.primeCounting 2 = 1 := sP 1 2 0 rfl (by norm_num) pc1
theorem pc3 : Nat.primeCounting 3 = 2 := sP 2 3 1 rfl (by norm_num) pc2
theorem pc4 : Nat.primeCounting 4 = 2 := sN 3 4 2 rfl (by norm_num) pc3
theorem pc5 : Nat.primeCounting 5 = 3 := sP 4 5 2 rfl (by norm_num) pc4
theorem pc6 : Nat.primeCounting 6 = 3 := sN 5 6 3 rfl (by norm_num) pc5
theorem pc7 : Nat.primeCounting 7 = 4 := sP 6 7 3 rfl (by norm_num) pc6
theorem pc8 : Nat.primeCounting 8 = 4 := sN 7 8 4 rfl (by norm_num) pc7
theorem pc9 : Nat.primeCounting 9 = 4 := sN 8 9 4 rfl (by norm_num) pc8
theorem pc10 : Nat.primeCounting 10 = 4 := sN 9 10 4 rfl (by norm_num) pc9
theorem pc11 : Nat.primeCounting 11 = 5 := sP 10 11 4 rfl (by norm_num) pc10
theorem pc12 : Nat.primeCounting 12 = 5 := sN 11 12 5 rfl (by norm_num) pc11
theorem pc13 : Nat.primeCounting 13 = 6 := sP 12 13 5 rfl (by norm_num) pc12
theorem pc14 : Nat.primeCounting 14 = 6 := sN 13 14 6 rfl (by norm_num) pc13
theorem pc15 : Nat.primeCounting 15 = 6 := sN 14 15 6 rfl (by norm_num) pc14
theorem pc16 : Nat.primeCounting 16 = 6 := sN 15 16 6 rfl (by norm_num) pc15
theorem pc17 : Nat.primeCounting 17 = 7 := sP 16 17 6 rfl (by norm_num) pc16
theorem pc18 : Nat.primeCounting 18 = 7 := sN 17 18 7 rfl (by norm_num) pc17
theorem pc19 : Nat.primeCounting 19 = 8 := sP 18 19 7 rfl (by norm_num) pc18
theorem pc20 : Nat.primeCounting 20 = 8 := sN 19 20 8 rfl (by norm_num) pc19
theorem pc21 : Nat.primeCounting 21 = 8 := sN 20 21 8 rfl (by norm_num) pc20
theorem pc22 : Nat.primeCounting 22 = 8 := sN 21 22 8 rfl (by norm_num) pc21
theorem pc23 : Nat.primeCounting 23 = 9 := sP 22 23 8 rfl (by norm_num) pc22
theorem pc24 : Nat.primeCounting 24 = 9 := sN 23 24 9 rfl (by norm_num) pc23
theorem pc25 : Nat.primeCounting 25 = 9 := sN 24 25 9 rfl (by norm_num) pc24
theorem pc26 : Nat.primeCounting 26 = 9 := sN 25 26 9 rfl (by norm_num) pc25
theorem pc27 : Nat.primeCounting 27 = 9 := sN 26 27 9 rfl (by norm_num) pc26
theorem pc28 : Nat.primeCounting 28 = 9 := sN 27 28 9 rfl (by norm_num) pc27
theorem pc29 : Nat.primeCounting 29 = 10 := sP 28 29 9 rfl (by norm_num) pc28
theorem pc30 : Nat.primeCounting 30 = 10 := sN 29 30 10 rfl (by norm_num) pc29
theorem pc31 : Nat.primeCounting 31 = 11 := sP 30 31 10 rfl (by norm_num) pc30
theorem pc32 : Nat.primeCounting 32 = 11 := sN 31 32 11 rfl (by norm_num) pc31
theorem pc33 : Nat.primeCounting 33 = 11 := sN 32 33 11 rfl (by norm_num) pc32
theorem pc34 : Nat.primeCounting 34 = 11 := sN 33 34 11 rfl (by norm_num) pc33
theorem pc35 : Nat.primeCounting 35 = 11 := sN 34 35 11 rfl (by norm_num) pc34
theorem pc36 : Nat.primeCounting 36 = 11 := sN 35 36 11 rfl (by norm_num) pc35
theorem pc37 : Nat.primeCounting 37 = 12 := sP 36 37 11 rfl (by norm_num) pc36
theorem pc38 : Nat.primeCounting 38 = 12 := sN 37 38 12 rfl (by norm_num) pc37
theorem pc39 : Nat.primeCounting 39 = 12 := sN 38 39 12 rfl (by norm_num) pc38
theorem pc40 : Nat.primeCounting 40 = 12 := sN 39 40 12 rfl (by norm_num) pc39
theorem pc41 : Nat.primeCounting 41 = 13 := sP 40 41 12 rfl (by norm_num) pc40
theorem pc42 : Nat.primeCounting 42 = 13 := sN 41 42 13 rfl (by norm_num) pc41
theorem pc43 : Nat.primeCounting 43 = 14 := sP 42 43 13 rfl (by norm_num) pc42
theorem pc44 : Nat.primeCounting 44 = 14 := sN 43 44 14 rfl (by norm_num) pc43
theorem pc45 : Nat.primeCounting 45 = 14 := sN 44 45 14 rfl (by norm_num) pc44
theorem pc46 : Nat.primeCounting 46 = 14 := sN 45 46 14 rfl (by norm_num) pc45
theorem pc47 : Nat.primeCounting 47 = 15 := sP 46 47 14 rfl (by norm_num) pc46
theorem pc48 : Nat.primeCounting 48 = 15 := sN 47 48 15 rfl (by norm_num) pc47
theorem pc49 : Nat.primeCounting 49 = 15 := sN 48 49 15 rfl (by norm_num) pc48
theorem pc50 : Nat.primeCounting 50 = 15 := sN 49 50 15 rfl (by norm_num) pc49
theorem pc51 : Nat.primeCounting 51 = 15 := sN 50 51 15 rfl (by norm_num) pc50
theorem pc52 : Nat.primeCounting 52 = 15 := sN 51 52 15 rfl (by norm_num) pc51
theorem pc53 : Nat.primeCounting 53 = 16 := sP 52 53 15 rfl (by norm_num) pc52
theorem pc54 : Nat.primeCounting 54 = 16 := sN 53 54 16 rfl (by norm_num) pc53
theorem pc55 : Nat.primeCounting 55 = 16 := sN 54 55 16 rfl (by norm_num) pc54
theorem pc56 : Nat.primeCounting 56 = 16 := sN 55 56 16 rfl (by norm_num) pc55
theorem pc57 : Nat.primeCounting 57 = 16 := sN 56 57 16 rfl (by norm_num) pc56
theorem pc58 : Nat.primeCounting 58 = 16 := sN 57 58 16 rfl (by norm_num) pc57
theorem pc59 : Nat.primeCounting 59 = 17 := sP 58 59 16 rfl (by norm_num) pc58
theorem pc60 : Nat.primeCounting 60 = 17 := sN 59 60 17 rfl (by norm_num) pc59
theorem pc61 : Nat.primeCounting 61 = 18 := sP 60 61 17 rfl (by norm_num) pc60
theorem pc62 : Nat.primeCounting 62 = 18 := sN 61 62 18 rfl (by norm_num) pc61
theorem pc63 : Nat.primeCounting 63 = 18 := sN 62 63 18 rfl (by norm_num) pc62
theorem pc64 : Nat.primeCounting 64 = 18 := sN 63 64 18 rfl (by norm_num) pc63
theorem pc65 : Nat.primeCounting 65 = 18 := sN 64 65 18 rfl (by norm_num) pc64
theorem pc66 : Nat.primeCounting 66 = 18 := sN 65 66 18 rfl (by norm_num) pc65
theorem pc67 : Nat.primeCounting 67 = 19 := sP 66 67 18 rfl (by norm_num) pc66
theorem pc68 : Nat.primeCounting 68 = 19 := sN 67 68 19 rfl (by norm_num) pc67
theorem pc69 : Nat.primeCounting 69 = 19 := sN 68 69 19 rfl (by norm_num) pc68
theorem pc70 : Nat.primeCounting 70 = 19 := sN 69 70 19 rfl (by norm_num) pc69
theorem pc71 : Nat.primeCounting 71 = 20 := sP 70 71 19 rfl (by norm_num) pc70
theorem pc72 : Nat.primeCounting 72 = 20 := sN 71 72 20 rfl (by norm_num) pc71
theorem pc73 : Nat.primeCounting 73 = 21 := sP 72 73 20 rfl (by norm_num) pc72
theorem pc74 : Nat.primeCounting 74 = 21 := sN 73 74 21 rfl (by norm_num) pc73
theorem pc75 : Nat.primeCounting 75 = 21 := sN 74 75 21 rfl (by norm_num) pc74
theorem pc76 : Nat.primeCounting 76 = 21 := sN 75 76 21 rfl (by norm_num) pc75
theorem pc77 : Nat.primeCounting 77 = 21 := sN 76 77 21 rfl (by norm_num) pc76
theorem pc78 : Nat.primeCounting 78 = 21 := sN 77 78 21 rfl (by norm_num) pc77
theorem pc79 : Nat.primeCounting 79 = 22 := sP 78 79 21 rfl (by norm_num) pc78
theorem pc80 : Nat.primeCounting 80 = 22 := sN 79 80 22 rfl (by norm_num) pc79
theorem pc81 : Nat.primeCounting 81 = 22 := sN 80 81 22 rfl (by norm_num) pc80
theorem pc82 : Nat.primeCounting 82 = 22 := sN 81 82 22 rfl (by norm_num) pc81
theorem pc83 : Nat.primeCounting 83 = 23 := sP 82 83 22 rfl (by norm_num) pc82
theorem pc84 : Nat.primeCounting 84 = 23 := sN 83 84 23 rfl (by norm_num) pc83
theorem pc85 : Nat.primeCounting 85 = 23 := sN 84 85 23 rfl (by norm_num) pc84
theorem pc86 : Nat.primeCounting 86 = 23 := sN 85 86 23 rfl (by norm_num) pc85
theorem pc87 : Nat.primeCounting 87 = 23 := sN 86 87 23 rfl (by norm_num) pc86
theorem pc88 : Nat.primeCounting 88 = 23 := sN 87 88 23 rfl (by norm_num) pc87
theorem pc89 : Nat.primeCounting 89 = 24 := sP 88 89 23 rfl (by norm_num) pc88
theorem pc90 : Nat.primeCounting 90 = 24 := sN 89 90 24 rfl (by norm_num) pc89
theorem pc91 : Nat.primeCounting 91 = 24 := sN 90 91 24 rfl (by norm_num) pc90
theorem pc92 : Nat.primeCounting 92 = 24 := sN 91 92 24 rfl (by norm_num) pc91
theorem pc93 : Nat.primeCounting 93 = 24 := sN 92 93 24 rfl (by norm_num) pc92
theorem pc94 : Nat.primeCounting 94 = 24 := sN 93 94 24 rfl (by norm_num) pc93
theorem pc95 : Nat.primeCounting 95 = 24 := sN 94 95 24 rfl (by norm_num) pc94
theorem pc96 : Nat.primeCounting 96 = 24 := sN 95 96 24 rfl (by norm_num) pc95
theorem pc97 : Nat.primeCounting 97 = 25 := sP 96 97 24 rfl (by norm_num) pc96
theorem pc98 : Nat.primeCounting 98 = 25 := sN 97 98 25 rfl (by norm_num) pc97
theorem pc99 : Nat.primeCounting 99 = 25 := sN 98 99 25 rfl (by norm_num) pc98
theorem pc100 : Nat.primeCounting 100 = 25 := sN 99 100 25 rfl (by norm_num) pc99
theorem pc101 : Nat.primeCounting 101 = 26 := sP 100 101 25 rfl (by norm_num) pc100
theorem pc102 : Nat.primeCounting 102 = 26 := sN 101 102 26 rfl (by norm_num) pc101
theorem pc103 : Nat.primeCounting 103 = 27 := sP 102 103 26 rfl (by norm_num) pc102
theorem pc104 : Nat.primeCounting 104 = 27 := sN 103 104 27 rfl (by norm_num) pc103
theorem pc105 : Nat.primeCounting 105 = 27 := sN 104 105 27 rfl (by norm_num) pc104
theorem pc106 : Nat.primeCounting 106 = 27 := sN 105 106 27 rfl (by norm_num) pc105
theorem pc107 : Nat.primeCounting 107 = 28 := sP 106 107 27 rfl (by norm_num) pc106
theorem pc108 : Nat.primeCounting 108 = 28 := sN 107 108 28 rfl (by norm_num) pc107
theorem pc109 : Nat.primeCounting 109 = 29 := sP 108 109 28 rfl (by norm_num) pc108
theorem pc110 : Nat.primeCounting 110 = 29 := sN 109 110 29 rfl (by norm_num) pc109
theorem pc111 : Nat.primeCounting 111 = 29 := sN 110 111 29 rfl (by norm_num) pc110
theorem pc112 : Nat.primeCounting 112 = 29 := sN 111 112 29 rfl (by norm_num) pc111
theorem pc113 : Nat.primeCounting 113 = 30 := sP 112 113 29 rfl (by norm_num) pc112
theorem pc114 : Nat.primeCounting 114 = 30 := sN 113 114 30 rfl (by norm_num) pc113
theorem pc115 : Nat.primeCounting 115 = 30 := sN 114 115 30 rfl (by norm_num) pc114
theorem pc116 : Nat.primeCounting 116 = 30 := sN 115 116 30 rfl (by norm_num) pc115
theorem pc117 : Nat.primeCounting 117 = 30 := sN 116 117 30 rfl (by norm_num) pc116
theorem pc118 : Nat.primeCounting 118 = 30 := sN 117 118 30 rfl (by norm_num) pc117
theorem pc119 : Nat.primeCounting 119 = 30 := sN 118 119 30 rfl (by norm_num) pc118
theorem pc120 : Nat.primeCounting 120 = 30 := sN 119 120 30 rfl (by norm_num) pc119
theorem pc121 : Nat.primeCounting 121 = 30 := sN 120 121 30 rfl (by norm_num) pc120
theorem pc122 : Nat.primeCounting 122 = 30 := sN 121 122 30 rfl (by norm_num) pc121
theorem pc123 : Nat.primeCounting 123 = 30 := sN 122 123 30 rfl (by norm_num) pc122
theorem pc124 : Nat.primeCounting 124 = 30 := sN 123 124 30 rfl (by norm_num) pc123
theorem pc125 : Nat.primeCounting 125 = 30 := sN 124 125 30 rfl (by norm_num) pc124
theorem pc126 : Nat.primeCounting 126 = 30 := sN 125 126 30 rfl (by norm_num) pc125
theorem pc127 : Nat.primeCounting 127 = 31 := sP 126 127 30 rfl (by norm_num) pc126
theorem pc128 : Nat.primeCounting 128 = 31 := sN 127 128 31 rfl (by norm_num) pc127
theorem pc129 : Nat.primeCounting 129 = 31 := sN 128 129 31 rfl (by norm_num) pc128
theorem pc130 : Nat.primeCounting 130 = 31 := sN 129 130 31 rfl (by norm_num) pc129
theorem pc131 : Nat.primeCounting 131 = 32 := sP 130 131 31 rfl (by norm_num) pc130
theorem pc132 : Nat.primeCounting 132 = 32 := sN 131 132 32 rfl (by norm_num) pc131
theorem pc133 : Nat.primeCounting 133 = 32 := sN 132 133 32 rfl (by norm_num) pc132
theorem pc134 : Nat.primeCounting 134 = 32 := sN 133 134 32 rfl (by norm_num) pc133
theorem pc135 : Nat.primeCounting 135 = 32 := sN 134 135 32 rfl (by norm_num) pc134
theorem pc136 : Nat.primeCounting 136 = 32 := sN 135 136 32 rfl (by norm_num) pc135
theorem pc137 : Nat.primeCounting 137 = 33 := sP 136 137 32 rfl (by norm_num) pc136
theorem pc138 : Nat.primeCounting 138 = 33 := sN 137 138 33 rfl (by norm_num) pc137
theorem pc139 : Nat.primeCounting 139 = 34 := sP 138 139 33 rfl (by norm_num) pc138
theorem pc140 : Nat.primeCounting 140 = 34 := sN 139 140 34 rfl (by norm_num) pc139
theorem pc141 : Nat.primeCounting 141 = 34 := sN 140 141 34 rfl (by norm_num) pc140
theorem pc142 : Nat.primeCounting 142 = 34 := sN 141 142 34 rfl (by norm_num) pc141
theorem pc143 : Nat.primeCounting 143 = 34 := sN 142 143 34 rfl (by norm_num) pc142
theorem pc144 : Nat.primeCounting 144 = 34 := sN 143 144 34 rfl (by norm_num) pc143
theorem pc145 : Nat.primeCounting 145 = 34 := sN 144 145 34 rfl (by norm_num) pc144
theorem pc146 : Nat.primeCounting 146 = 34 := sN 145 146 34 rfl (by norm_num) pc145
theorem pc147 : Nat.primeCounting 147 = 34 := sN 146 147 34 rfl (by norm_num) pc146
theorem pc148 : Nat.primeCounting 148 = 34 := sN 147 148 34 rfl (by norm_num) pc147
theorem pc149 : Nat.primeCounting 149 = 35 := sP 148 149 34 rfl (by norm_num) pc148
theorem pc150 : Nat.primeCounting 150 = 35 := sN 149 150 35 rfl (by norm_num) pc149
theorem pc151 : Nat.primeCounting 151 = 36 := sP 150 151 35 rfl (by norm_num) pc150
theorem pc152 : Nat.primeCounting 152 = 36 := sN 151 152 36 rfl (by norm_num) pc151
theorem pc153 : Nat.primeCounting 153 = 36 := sN 152 153 36 rfl (by norm_num) pc152
theorem pc154 : Nat.primeCounting 154 = 36 := sN 153 154 36 rfl (by norm_num) pc153
theorem pc155 : Nat.primeCounting 155 = 36 := sN 154 155 36 rfl (by norm_num) pc154
theorem pc156 : Nat.primeCounting 156 = 36 := sN 155 156 36 rfl (by norm_num) pc155
theorem pc157 : Nat.primeCounting 157 = 37 := sP 156 157 36 rfl (by norm_num) pc156
theorem pc158 : Nat.primeCounting 158 = 37 := sN 157 158 37 rfl (by norm_num) pc157
theorem pc159 : Nat.primeCounting 159 = 37 := sN 158 159 37 rfl (by norm_num) pc158
theorem pc160 : Nat.primeCounting 160 = 37 := sN 159 160 37 rfl (by norm_num) pc159
theorem pc161 : Nat.primeCounting 161 = 37 := sN 160 161 37 rfl (by norm_num) pc160
theorem pc162 : Nat.primeCounting 162 = 37 := sN 161 162 37 rfl (by norm_num) pc161
theorem pc163 : Nat.primeCounting 163 = 38 := sP 162 163 37 rfl (by norm_num) pc162
theorem pc164 : Nat.primeCounting 164 = 38 := sN 163 164 38 rfl (by norm_num) pc163
theorem pc165 : Nat.primeCounting 165 = 38 := sN 164 165 38 rfl (by norm_num) pc164
theorem pc166 : Nat.primeCounting 166 = 38 := sN 165 166 38 rfl (by norm_num) pc165
theorem pc167 : Nat.primeCounting 167 = 39 := sP 166 167 38 rfl (by norm_num) pc166
theorem pc168 : Nat.primeCounting 168 = 39 := sN 167 168 39 rfl (by norm_num) pc167
theorem pc169 : Nat.primeCounting 169 = 39 := sN 168 169 39 rfl (by norm_num) pc168
theorem pc170 : Nat.primeCounting 170 = 39 := sN 169 170 39 rfl (by norm_num) pc169
theorem pc171 : Nat.primeCounting 171 = 39 := sN 170 171 39 rfl (by norm_num) pc170
theorem pc172 : Nat.primeCounting 172 = 39 := sN 171 172 39 rfl (by norm_num) pc171
theorem pc173 : Nat.primeCounting 173 = 40 := sP 172 173 39 rfl (by norm_num) pc172
theorem pc174 : Nat.primeCounting 174 = 40 := sN 173 174 40 rfl (by norm_num) pc173
theorem pc175 : Nat.primeCounting 175 = 40 := sN 174 175 40 rfl (by norm_num) pc174
theorem pc176 : Nat.primeCounting 176 = 40 := sN 175 176 40 rfl (by norm_num) pc175
theorem pc177 : Nat.primeCounting 177 = 40 := sN 176 177 40 rfl (by norm_num) pc176
theorem pc178 : Nat.primeCounting 178 = 40 := sN 177 178 40 rfl (by norm_num) pc177
theorem pc179 : Nat.primeCounting 179 = 41 := sP 178 179 40 rfl (by norm_num) pc178
theorem pc180 : Nat.primeCounting 180 = 41 := sN 179 180 41 rfl (by norm_num) pc179
theorem pc181 : Nat.primeCounting 181 = 42 := sP 180 181 41 rfl (by norm_num) pc180
theorem pc182 : Nat.primeCounting 182 = 42 := sN 181 182 42 rfl (by norm_num) pc181
theorem pc183 : Nat.primeCounting 183 = 42 := sN 182 183 42 rfl (by norm_num) pc182
theorem pc184 : Nat.primeCounting 184 = 42 := sN 183 184 42 rfl (by norm_num) pc183
theorem pc185 : Nat.primeCounting 185 = 42 := sN 184 185 42 rfl (by norm_num) pc184
theorem pc186 : Nat.primeCounting 186 = 42 := sN 185 186 42 rfl (by norm_num) pc185
theorem pc187 : Nat.primeCounting 187 = 42 := sN 186 187 42 rfl (by norm_num) pc186
theorem pc188 : Nat.primeCounting 188 = 42 := sN 187 188 42 rfl (by norm_num) pc187
theorem pc189 : Nat.primeCounting 189 = 42 := sN 188 189 42 rfl (by norm_num) pc188
theorem pc190 : Nat.primeCounting 190 = 42 := sN 189 190 42 rfl (by norm_num) pc189
theorem pc191 : Nat.primeCounting 191 = 43 := sP 190 191 42 rfl (by norm_num) pc190
theorem pc192 : Nat.primeCounting 192 = 43 := sN 191 192 43 rfl (by norm_num) pc191
theorem pc193 : Nat.primeCounting 193 = 44 := sP 192 193 43 rfl (by norm_num) pc192
theorem pc194 : Nat.primeCounting 194 = 44 := sN 193 194 44 rfl (by norm_num) pc193
theorem pc195 : Nat.primeCounting 195 = 44 := sN 194 195 44 rfl (by norm_num) pc194
theorem pc196 : Nat.primeCounting 196 = 44 := sN 195 196 44 rfl (by norm_num) pc195
theorem pc197 : Nat.primeCounting 197 = 45 := sP 196 197 44 rfl (by norm_num) pc196
theorem pc198 : Nat.primeCounting 198 = 45 := sN 197 198 45 rfl (by norm_num) pc197
theorem pc199 : Nat.primeCounting 199 = 46 := sP 198 199 45 rfl (by norm_num) pc198
theorem pc200 : Nat.primeCounting 200 = 46 := sN 199 200 46 rfl (by norm_num) pc199
theorem pc201 : Nat.primeCounting 201 = 46 := sN 200 201 46 rfl (by norm_num) pc200
theorem pc202 : Nat.primeCounting 202 = 46 := sN 201 202 46 rfl (by norm_num) pc201
theorem pc203 : Nat.primeCounting 203 = 46 := sN 202 203 46 rfl (by norm_num) pc202
theorem pc204 : Nat.primeCounting 204 = 46 := sN 203 204 46 rfl (by norm_num) pc203
theorem pc205 : Nat.primeCounting 205 = 46 := sN 204 205 46 rfl (by norm_num) pc204
theorem pc206 : Nat.primeCounting 206 = 46 := sN 205 206 46 rfl (by norm_num) pc205
theorem pc207 : Nat.primeCounting 207 = 46 := sN 206 207 46 rfl (by norm_num) pc206
theorem pc208 : Nat.primeCounting 208 = 46 := sN 207 208 46 rfl (by norm_num) pc207
theorem pc209 : Nat.primeCounting 209 = 46 := sN 208 209 46 rfl (by norm_num) pc208
theorem pc210 : Nat.primeCounting 210 = 46 := sN 209 210 46 rfl (by norm_num) pc209
theorem pc211 : Nat.primeCounting 211 = 47 := sP 210 211 46 rfl (by norm_num) pc210
theorem pc212 : Nat.primeCounting 212 = 47 := sN 211 212 47 rfl (by norm_num) pc211
theorem pc213 : Nat.primeCounting 213 = 47 := sN 212 213 47 rfl (by norm_num) pc212
theorem pc214 : Nat.primeCounting 214 = 47 := sN 213 214 47 rfl (by norm_num) pc213
theorem pc215 : Nat.primeCounting 215 = 47 := sN 214 215 47 rfl (by norm_num) pc214
theorem pc216 : Nat.primeCounting 216 = 47 := sN 215 216 47 rfl (by norm_num) pc215
theorem pc217 : Nat.primeCounting 217 = 47 := sN 216 217 47 rfl (by norm_num) pc216
theorem pc218 : Nat.primeCounting 218 = 47 := sN 217 218 47 rfl (by norm_num) pc217
theorem pc219 : Nat.primeCounting 219 = 47 := sN 218 219 47 rfl (by norm_num) pc218
theorem pc220 : Nat.primeCounting 220 = 47 := sN 219 220 47 rfl (by norm_num) pc219
theorem pc221 : Nat.primeCounting 221 = 47 := sN 220 221 47 rfl (by norm_num) pc220
theorem pc222 : Nat.primeCounting 222 = 47 := sN 221 222 47 rfl (by norm_num) pc221
theorem pc223 : Nat.primeCounting 223 = 48 := sP 222 223 47 rfl (by norm_num) pc222
theorem pc224 : Nat.primeCounting 224 = 48 := sN 223 224 48 rfl (by norm_num) pc223
theorem pc225 : Nat.primeCounting 225 = 48 := sN 224 225 48 rfl (by norm_num) pc224
theorem pc226 : Nat.primeCounting 226 = 48 := sN 225 226 48 rfl (by norm_num) pc225
theorem pc227 : Nat.primeCounting 227 = 49 := sP 226 227 48 rfl (by norm_num) pc226
theorem pc228 : Nat.primeCounting 228 = 49 := sN 227 228 49 rfl (by norm_num) pc227
theorem pc229 : Nat.primeCounting 229 = 50 := sP 228 229 49 rfl (by norm_num) pc228
theorem pc230 : Nat.primeCounting 230 = 50 := sN 229 230 50 rfl (by norm_num) pc229
theorem pc231 : Nat.primeCounting 231 = 50 := sN 230 231 50 rfl (by norm_num) pc230
theorem pc232 : Nat.primeCounting 232 = 50 := sN 231 232 50 rfl (by norm_num) pc231
theorem pc233 : Nat.primeCounting 233 = 51 := sP 232 233 50 rfl (by norm_num) pc232
theorem pc234 : Nat.primeCounting 234 = 51 := sN 233 234 51 rfl (by norm_num) pc233
theorem pc235 : Nat.primeCounting 235 = 51 := sN 234 235 51 rfl (by norm_num) pc234
theorem pc236 : Nat.primeCounting 236 = 51 := sN 235 236 51 rfl (by norm_num) pc235
theorem pc237 : Nat.primeCounting 237 = 51 := sN 236 237 51 rfl (by norm_num) pc236
theorem pc238 : Nat.primeCounting 238 = 51 := sN 237 238 51 rfl (by norm_num) pc237
theorem pc239 : Nat.primeCounting 239 = 52 := sP 238 239 51 rfl (by norm_num) pc238
theorem pc240 : Nat.primeCounting 240 = 52 := sN 239 240 52 rfl (by norm_num) pc239
theorem pc241 : Nat.primeCounting 241 = 53 := sP 240 241 52 rfl (by norm_num) pc240
theorem pc242 : Nat.primeCounting 242 = 53 := sN 241 242 53 rfl (by norm_num) pc241
theorem pc243 : Nat.primeCounting 243 = 53 := sN 242 243 53 rfl (by norm_num) pc242
theorem pc244 : Nat.primeCounting 244 = 53 := sN 243 244 53 rfl (by norm_num) pc243
theorem pc245 : Nat.primeCounting 245 = 53 := sN 244 245 53 rfl (by norm_num) pc244
theorem pc246 : Nat.primeCounting 246 = 53 := sN 245 246 53 rfl (by norm_num) pc245
theorem pc247 : Nat.primeCounting 247 = 53 := sN 246 247 53 rfl (by norm_num) pc246
theorem pc248 : Nat.primeCounting 248 = 53 := sN 247 248 53 rfl (by norm_num) pc247
theorem pc249 : Nat.primeCounting 249 = 53 := sN 248 249 53 rfl (by norm_num) pc248
theorem pc250 : Nat.primeCounting 250 = 53 := sN 249 250 53 rfl (by norm_num) pc249
theorem pc251 : Nat.primeCounting 251 = 54 := sP 250 251 53 rfl (by norm_num) pc250
theorem pc252 : Nat.primeCounting 252 = 54 := sN 251 252 54 rfl (by norm_num) pc251
theorem pc253 : Nat.primeCounting 253 = 54 := sN 252 253 54 rfl (by norm_num) pc252
theorem pc254 : Nat.primeCounting 254 = 54 := sN 253 254 54 rfl (by norm_num) pc253
theorem pc255 : Nat.primeCounting 255 = 54 := sN 254 255 54 rfl (by norm_num) pc254
theorem pc256 : Nat.primeCounting 256 = 54 := sN 255 256 54 rfl (by norm_num) pc255
theorem pc257 : Nat.primeCounting 257 = 55 := sP 256 257 54 rfl (by norm_num) pc256
theorem pc258 : Nat.primeCounting 258 = 55 := sN 257 258 55 rfl (by norm_num) pc257
theorem pc259 : Nat.primeCounting 259 = 55 := sN 258 259 55 rfl (by norm_num) pc258
theorem pc260 : Nat.primeCounting 260 = 55 := sN 259 260 55 rfl (by norm_num) pc259
theorem pc261 : Nat.primeCounting 261 = 55 := sN 260 261 55 rfl (by norm_num) pc260
theorem pc262 : Nat.primeCounting 262 = 55 := sN 261 262 55 rfl (by norm_num) pc261
theorem pc263 : Nat.primeCounting 263 = 56 := sP 262 263 55 rfl (by norm_num) pc262
theorem pc264 : Nat.primeCounting 264 = 56 := sN 263 264 56 rfl (by norm_num) pc263
theorem pc265 : Nat.primeCounting 265 = 56 := sN 264 265 56 rfl (by norm_num) pc264
theorem pc266 : Nat.primeCounting 266 = 56 := sN 265 266 56 rfl (by norm_num) pc265
theorem pc267 : Nat.primeCounting 267 = 56 := sN 266 267 56 rfl (by norm_num) pc266
theorem pc268 : Nat.primeCounting 268 = 56 := sN 267 268 56 rfl (by norm_num) pc267
theorem pc269 : Nat.primeCounting 269 = 57 := sP 268 269 56 rfl (by norm_num) pc268
theorem pc270 : Nat.primeCounting 270 = 57 := sN 269 270 57 rfl (by norm_num) pc269
theorem pc271 : Nat.primeCounting 271 = 58 := sP 270 271 57 rfl (by norm_num) pc270
theorem pc272 : Nat.primeCounting 272 = 58 := sN 271 272 58 rfl (by norm_num) pc271
theorem pc273 : Nat.primeCounting 273 = 58 := sN 272 273 58 rfl (by norm_num) pc272
theorem pc274 : Nat.primeCounting 274 = 58 := sN 273 274 58 rfl (by norm_num) pc273
theorem pc275 : Nat.primeCounting 275 = 58 := sN 274 275 58 rfl (by norm_num) pc274
theorem pc276 : Nat.primeCounting 276 = 58 := sN 275 276 58 rfl (by norm_num) pc275
theorem pc277 : Nat.primeCounting 277 = 59 := sP 276 277 58 rfl (by norm_num) pc276
theorem pc278 : Nat.primeCounting 278 = 59 := sN 277 278 59 rfl (by norm_num) pc277
theorem pc279 : Nat.primeCounting 279 = 59 := sN 278 279 59 rfl (by norm_num) pc278
theorem pc280 : Nat.primeCounting 280 = 59 := sN 279 280 59 rfl (by norm_num) pc279
theorem pc281 : Nat.primeCounting 281 = 60 := sP 280 281 59 rfl (by norm_num) pc280
theorem pc282 : Nat.primeCounting 282 = 60 := sN 281 282 60 rfl (by norm_num) pc281
theorem pc283 : Nat.primeCounting 283 = 61 := sP 282 283 60 rfl (by norm_num) pc282
theorem pc284 : Nat.primeCounting 284 = 61 := sN 283 284 61 rfl (by norm_num) pc283
theorem pc285 : Nat.primeCounting 285 = 61 := sN 284 285 61 rfl (by norm_num) pc284
theorem pc286 : Nat.primeCounting 286 = 61 := sN 285 286 61 rfl (by norm_num) pc285
theorem pc287 : Nat.primeCounting 287 = 61 := sN 286 287 61 rfl (by norm_num) pc286
theorem pc288 : Nat.primeCounting 288 = 61 := sN 287 288 61 rfl (by norm_num) pc287
theorem pc289 : Nat.primeCounting 289 = 61 := sN 288 289 61 rfl (by norm_num) pc288
theorem pc290 : Nat.primeCounting 290 = 61 := sN 289 290 61 rfl (by norm_num) pc289
theorem pc291 : Nat.primeCounting 291 = 61 := sN 290 291 61 rfl (by norm_num) pc290
theorem pc292 : Nat.primeCounting 292 = 61 := sN 291 292 61 rfl (by norm_num) pc291
theorem pc293 : Nat.primeCounting 293 = 62 := sP 292 293 61 rfl (by norm_num) pc292
theorem pc294 : Nat.primeCounting 294 = 62 := sN 293 294 62 rfl (by norm_num) pc293
theorem pc295 : Nat.primeCounting 295 = 62 := sN 294 295 62 rfl (by norm_num) pc294
theorem pc296 : Nat.primeCounting 296 = 62 := sN 295 296 62 rfl (by norm_num) pc295
theorem pc297 : Nat.primeCounting 297 = 62 := sN 296 297 62 rfl (by norm_num) pc296
theorem pc298 : Nat.primeCounting 298 = 62 := sN 297 298 62 rfl (by norm_num) pc297
theorem pc299 : Nat.primeCounting 299 = 62 := sN 298 299 62 rfl (by norm_num) pc298
theorem pc300 : Nat.primeCounting 300 = 62 := sN 299 300 62 rfl (by norm_num) pc299
theorem pc301 : Nat.primeCounting 301 = 62 := sN 300 301 62 rfl (by norm_num) pc300
theorem pc302 : Nat.primeCounting 302 = 62 := sN 301 302 62 rfl (by norm_num) pc301
theorem pc303 : Nat.primeCounting 303 = 62 := sN 302 303 62 rfl (by norm_num) pc302
theorem pc304 : Nat.primeCounting 304 = 62 := sN 303 304 62 rfl (by norm_num) pc303
theorem pc305 : Nat.primeCounting 305 = 62 := sN 304 305 62 rfl (by norm_num) pc304
theorem pc306 : Nat.primeCounting 306 = 62 := sN 305 306 62 rfl (by norm_num) pc305
theorem pc307 : Nat.primeCounting 307 = 63 := sP 306 307 62 rfl (by norm_num) pc306
theorem pc308 : Nat.primeCounting 308 = 63 := sN 307 308 63 rfl (by norm_num) pc307
theorem pc309 : Nat.primeCounting 309 = 63 := sN 308 309 63 rfl (by norm_num) pc308
theorem pc310 : Nat.primeCounting 310 = 63 := sN 309 310 63 rfl (by norm_num) pc309
theorem pc311 : Nat.primeCounting 311 = 64 := sP 310 311 63 rfl (by norm_num) pc310
theorem pc312 : Nat.primeCounting 312 = 64 := sN 311 312 64 rfl (by norm_num) pc311
theorem pc313 : Nat.primeCounting 313 = 65 := sP 312 313 64 rfl (by norm_num) pc312
theorem pc314 : Nat.primeCounting 314 = 65 := sN 313 314 65 rfl (by norm_num) pc313
theorem pc315 : Nat.primeCounting 315 = 65 := sN 314 315 65 rfl (by norm_num) pc314
theorem pc316 : Nat.primeCounting 316 = 65 := sN 315 316 65 rfl (by norm_num) pc315
theorem pc317 : Nat.primeCounting 317 = 66 := sP 316 317 65 rfl (by norm_num) pc316
theorem pc318 : Nat.primeCounting 318 = 66 := sN 317 318 66 rfl (by norm_num) pc317
theorem pc319 : Nat.primeCounting 319 = 66 := sN 318 319 66 rfl (by norm_num) pc318
theorem pc320 : Nat.primeCounting 320 = 66 := sN 319 320 66 rfl (by norm_num) pc319
theorem pc321 : Nat.primeCounting 321 = 66 := sN 320 321 66 rfl (by norm_num) pc320
theorem pc322 : Nat.primeCounting 322 = 66 := sN 321 322 66 rfl (by norm_num) pc321
theorem pc323 : Nat.primeCounting 323 = 66 := sN 322 323 66 rfl (by norm_num) pc322
theorem pc324 : Nat.primeCounting 324 = 66 := sN 323 324 66 rfl (by norm_num) pc323
theorem pc325 : Nat.primeCounting 325 = 66 := sN 324 325 66 rfl (by norm_num) pc324
theorem pc326 : Nat.primeCounting 326 = 66 := sN 325 326 66 rfl (by norm_num) pc325
theorem pc327 : Nat.primeCounting 327 = 66 := sN 326 327 66 rfl (by norm_num) pc326
theorem pc328 : Nat.primeCounting 328 = 66 := sN 327 328 66 rfl (by norm_num) pc327
theorem pc329 : Nat.primeCounting 329 = 66 := sN 328 329 66 rfl (by norm_num) pc328
theorem pc330 : Nat.primeCounting 330 = 66 := sN 329 330 66 rfl (by norm_num) pc329
theorem pc331 : Nat.primeCounting 331 = 67 := sP 330 331 66 rfl (by norm_num) pc330
theorem pc332 : Nat.primeCounting 332 = 67 := sN 331 332 67 rfl (by norm_num) pc331
theorem pc333 : Nat.primeCounting 333 = 67 := sN 332 333 67 rfl (by norm_num) pc332
theorem pc334 : Nat.primeCounting 334 = 67 := sN 333 334 67 rfl (by norm_num) pc333
theorem pc335 : Nat.primeCounting 335 = 67 := sN 334 335 67 rfl (by norm_num) pc334
theorem pc336 : Nat.primeCounting 336 = 67 := sN 335 336 67 rfl (by norm_num) pc335
theorem pc337 : Nat.primeCounting 337 = 68 := sP 336 337 67 rfl (by norm_num) pc336
theorem pc338 : Nat.primeCounting 338 = 68 := sN 337 338 68 rfl (by norm_num) pc337
theorem pc339 : Nat.primeCounting 339 = 68 := sN 338 339 68 rfl (by norm_num) pc338
theorem pc340 : Nat.primeCounting 340 = 68 := sN 339 340 68 rfl (by norm_num) pc339
theorem pc341 : Nat.primeCounting 341 = 68 := sN 340 341 68 rfl (by norm_num) pc340
theorem pc342 : Nat.primeCounting 342 = 68 := sN 341 342 68 rfl (by norm_num) pc341
theorem pc343 : Nat.primeCounting 343 = 68 := sN 342 343 68 rfl (by norm_num) pc342
theorem pc344 : Nat.primeCounting 344 = 68 := sN 343 344 68 rfl (by norm_num) pc343
theorem pc345 : Nat.primeCounting 345 = 68 := sN 344 345 68 rfl (by norm_num) pc344
theorem pc346 : Nat.primeCounting 346 = 68 := sN 345 346 68 rfl (by norm_num) pc345
theorem pc347 : Nat.primeCounting 347 = 69 := sP 346 347 68 rfl (by norm_num) pc346
theorem pc348 : Nat.primeCounting 348 = 69 := sN 347 348 69 rfl (by norm_num) pc347
theorem pc349 : Nat.primeCounting 349 = 70 := sP 348 349 69 rfl (by norm_num) pc348
theorem pc350 : Nat.primeCounting 350 = 70 := sN 349 350 70 rfl (by norm_num) pc349
theorem pc351 : Nat.primeCounting 351 = 70 := sN 350 351 70 rfl (by norm_num) pc350
theorem pc352 : Nat.primeCounting 352 = 70 := sN 351 352 70 rfl (by norm_num) pc351
theorem pc353 : Nat.primeCounting 353 = 71 := sP 352 353 70 rfl (by norm_num) pc352
theorem pc354 : Nat.primeCounting 354 = 71 := sN 353 354 71 rfl (by norm_num) pc353
theorem pc355 : Nat.primeCounting 355 = 71 := sN 354 355 71 rfl (by norm_num) pc354
theorem pc356 : Nat.primeCounting 356 = 71 := sN 355 356 71 rfl (by norm_num) pc355
theorem pc357 : Nat.primeCounting 357 = 71 := sN 356 357 71 rfl (by norm_num) pc356
theorem pc358 : Nat.primeCounting 358 = 71 := sN 357 358 71 rfl (by norm_num) pc357
theorem pc359 : Nat.primeCounting 359 = 72 := sP 358 359 71 rfl (by norm_num) pc358
theorem pc360 : Nat.primeCounting 360 = 72 := sN 359 360 72 rfl (by norm_num) pc359
theorem pc361 : Nat.primeCounting 361 = 72 := sN 360 361 72 rfl (by norm_num) pc360
theorem pc362 : Nat.primeCounting 362 = 72 := sN 361 362 72 rfl (by norm_num) pc361
theorem pc363 : Nat.primeCounting 363 = 72 := sN 362 363 72 rfl (by norm_num) pc362
theorem pc364 : Nat.primeCounting 364 = 72 := sN 363 364 72 rfl (by norm_num) pc363
theorem pc365 : Nat.primeCounting 365 = 72 := sN 364 365 72 rfl (by norm_num) pc364
theorem pc366 : Nat.primeCounting 366 = 72 := sN 365 366 72 rfl (by norm_num) pc365
theorem pc367 : Nat.primeCounting 367 = 73 := sP 366 367 72 rfl (by norm_num) pc366
theorem pc368 : Nat.primeCounting 368 = 73 := sN 367 368 73 rfl (by norm_num) pc367
theorem pc369 : Nat.primeCounting 369 = 73 := sN 368 369 73 rfl (by norm_num) pc368
theorem pc370 : Nat.primeCounting 370 = 73 := sN 369 370 73 rfl (by norm_num) pc369
theorem pc371 : Nat.primeCounting 371 = 73 := sN 370 371 73 rfl (by norm_num) pc370
theorem pc372 : Nat.primeCounting 372 = 73 := sN 371 372 73 rfl (by norm_num) pc371
theorem pc373 : Nat.primeCounting 373 = 74 := sP 372 373 73 rfl (by norm_num) pc372
theorem pc374 : Nat.primeCounting 374 = 74 := sN 373 374 74 rfl (by norm_num) pc373
theorem pc375 : Nat.primeCounting 375 = 74 := sN 374 375 74 rfl (by norm_num) pc374
theorem pc376 : Nat.primeCounting 376 = 74 := sN 375 376 74 rfl (by norm_num) pc375
theorem pc377 : Nat.primeCounting 377 = 74 := sN 376 377 74 rfl (by norm_num) pc376
theorem pc378 : Nat.primeCounting 378 = 74 := sN 377 378 74 rfl (by norm_num) pc377
theorem pc379 : Nat.primeCounting 379 = 75 := sP 378 379 74 rfl (by norm_num) pc378
theorem pc380 : Nat.primeCounting 380 = 75 := sN 379 380 75 rfl (by norm_num) pc379
theorem pc381 : Nat.primeCounting 381 = 75 := sN 380 381 75 rfl (by norm_num) pc380
theorem pc382 : Nat.primeCounting 382 = 75 := sN 381 382 75 rfl (by norm_num) pc381
theorem pc383 : Nat.primeCounting 383 = 76 := sP 382 383 75 rfl (by norm_num) pc382
theorem pc384 : Nat.primeCounting 384 = 76 := sN 383 384 76 rfl (by norm_num) pc383
theorem pc385 : Nat.primeCounting 385 = 76 := sN 384 385 76 rfl (by norm_num) pc384
theorem pc386 : Nat.primeCounting 386 = 76 := sN 385 386 76 rfl (by norm_num) pc385
theorem pc387 : Nat.primeCounting 387 = 76 := sN 386 387 76 rfl (by norm_num) pc386
theorem pc388 : Nat.primeCounting 388 = 76 := sN 387 388 76 rfl (by norm_num) pc387
theorem pc389 : Nat.primeCounting 389 = 77 := sP 388 389 76 rfl (by norm_num) pc388
theorem pc390 : Nat.primeCounting 390 = 77 := sN 389 390 77 rfl (by norm_num) pc389
theorem pc391 : Nat.primeCounting 391 = 77 := sN 390 391 77 rfl (by norm_num) pc390
theorem pc392 : Nat.primeCounting 392 = 77 := sN 391 392 77 rfl (by norm_num) pc391
theorem pc393 : Nat.primeCounting 393 = 77 := sN 392 393 77 rfl (by norm_num) pc392
theorem pc394 : Nat.primeCounting 394 = 77 := sN 393 394 77 rfl (by norm_num) pc393
theorem pc395 : Nat.primeCounting 395 = 77 := sN 394 395 77 rfl (by norm_num) pc394
theorem pc396 : Nat.primeCounting 396 = 77 := sN 395 396 77 rfl (by norm_num) pc395
theorem pc397 : Nat.primeCounting 397 = 78 := sP 396 397 77 rfl (by norm_num) pc396
theorem pc398 : Nat.primeCounting 398 = 78 := sN 397 398 78 rfl (by norm_num) pc397
theorem pc399 : Nat.primeCounting 399 = 78 := sN 398 399 78 rfl (by norm_num) pc398
theorem pc400 : Nat.primeCounting 400 = 78 := sN 399 400 78 rfl (by norm_num) pc399
theorem pc401 : Nat.primeCounting 401 = 79 := sP 400 401 78 rfl (by norm_num) pc400
theorem pc402 : Nat.primeCounting 402 = 79 := sN 401 402 79 rfl (by norm_num) pc401
theorem pc403 : Nat.primeCounting 403 = 79 := sN 402 403 79 rfl (by norm_num) pc402
theorem pc404 : Nat.primeCounting 404 = 79 := sN 403 404 79 rfl (by norm_num) pc403
theorem pc405 : Nat.primeCounting 405 = 79 := sN 404 405 79 rfl (by norm_num) pc404
theorem pc406 : Nat.primeCounting 406 = 79 := sN 405 406 79 rfl (by norm_num) pc405
theorem pc407 : Nat.primeCounting 407 = 79 := sN 406 407 79 rfl (by norm_num) pc406
theorem pc408 : Nat.primeCounting 408 = 79 := sN 407 408 79 rfl (by norm_num) pc407
theorem pc409 : Nat.primeCounting 409 = 80 := sP 408 409 79 rfl (by norm_num) pc408
theorem pc410 : Nat.primeCounting 410 = 80 := sN 409 410 80 rfl (by norm_num) pc409
theorem pc411 : Nat.primeCounting 411 = 80 := sN 410 411 80 rfl (by norm_num) pc410
theorem pc412 : Nat.primeCounting 412 = 80 := sN 411 412 80 rfl (by norm_num) pc411
theorem pc413 : Nat.primeCounting 413 = 80 := sN 412 413 80 rfl (by norm_num) pc412
theorem pc414 : Nat.primeCounting 414 = 80 := sN 413 414 80 rfl (by norm_num) pc413
theorem pc415 : Nat.primeCounting 415 = 80 := sN 414 415 80 rfl (by norm_num) pc414
theorem pc416 : Nat.primeCounting 416 = 80 := sN 415 416 80 rfl (by norm_num) pc415
theorem pc417 : Nat.primeCounting 417 = 80 := sN 416 417 80 rfl (by norm_num) pc416
theorem pc418 : Nat.primeCounting 418 = 80 := sN 417 418 80 rfl (by norm_num) pc417
theorem pc419 : Nat.primeCounting 419 = 81 := sP 418 419 80 rfl (by norm_num) pc418
theorem pc420 : Nat.primeCounting 420 = 81 := sN 419 420 81 rfl (by norm_num) pc419
theorem pc421 : Nat.primeCounting 421 = 82 := sP 420 421 81 rfl (by norm_num) pc420
theorem pc422 : Nat.primeCounting 422 = 82 := sN 421 422 82 rfl (by norm_num) pc421
theorem pc423 : Nat.primeCounting 423 = 82 := sN 422 423 82 rfl (by norm_num) pc422
theorem pc424 : Nat.primeCounting 424 = 82 := sN 423 424 82 rfl (by norm_num) pc423
theorem pc425 : Nat.primeCounting 425 = 82 := sN 424 425 82 rfl (by norm_num) pc424
theorem pc426 : Nat.primeCounting 426 = 82 := sN 425 426 82 rfl (by norm_num) pc425
theorem pc427 : Nat.primeCounting 427 = 82 := sN 426 427 82 rfl (by norm_num) pc426
theorem pc428 : Nat.primeCounting 428 = 82 := sN 427 428 82 rfl (by norm_num) pc427
theorem pc429 : Nat.primeCounting 429 = 82 := sN 428 429 82 rfl (by norm_num) pc428
theorem pc430 : Nat.primeCounting 430 = 82 := sN 429 430 82 rfl (by norm_num) pc429
theorem pc431 : Nat.primeCounting 431 = 83 := sP 430 431 82 rfl (by norm_num) pc430
theorem pc432 : Nat.primeCounting 432 = 83 := sN 431 432 83 rfl (by norm_num) pc431
theorem pc433 : Nat.primeCounting 433 = 84 := sP 432 433 83 rfl (by norm_num) pc432
theorem pc434 : Nat.primeCounting 434 = 84 := sN 433 434 84 rfl (by norm_num) pc433
theorem pc435 : Nat.primeCounting 435 = 84 := sN 434 435 84 rfl (by norm_num) pc434
theorem pc436 : Nat.primeCounting 436 = 84 := sN 435 436 84 rfl (by norm_num) pc435
theorem pc437 : Nat.primeCounting 437 = 84 := sN 436 437 84 rfl (by norm_num) pc436
theorem pc438 : Nat.primeCounting 438 = 84 := sN 437 438 84 rfl (by norm_num) pc437
theorem pc439 : Nat.primeCounting 439 = 85 := sP 438 439 84 rfl (by norm_num) pc438
theorem pc440 : Nat.primeCounting 440 = 85 := sN 439 440 85 rfl (by norm_num) pc439
theorem pc441 : Nat.primeCounting 441 = 85 := sN 440 441 85 rfl (by norm_num) pc440
theorem pc442 : Nat.primeCounting 442 = 85 := sN 441 442 85 rfl (by norm_num) pc441
theorem pc443 : Nat.primeCounting 443 = 86 := sP 442 443 85 rfl (by norm_num) pc442
theorem pc444 : Nat.primeCounting 444 = 86 := sN 443 444 86 rfl (by norm_num) pc443
theorem pc445 : Nat.primeCounting 445 = 86 := sN 444 445 86 rfl (by norm_num) pc444
theorem pc446 : Nat.primeCounting 446 = 86 := sN 445 446 86 rfl (by norm_num) pc445
theorem pc447 : Nat.primeCounting 447 = 86 := sN 446 447 86 rfl (by norm_num) pc446
theorem pc448 : Nat.primeCounting 448 = 86 := sN 447 448 86 rfl (by norm_num) pc447
theorem pc449 : Nat.primeCounting 449 = 87 := sP 448 449 86 rfl (by norm_num) pc448
theorem pc450 : Nat.primeCounting 450 = 87 := sN 449 450 87 rfl (by norm_num) pc449
theorem pc451 : Nat.primeCounting 451 = 87 := sN 450 451 87 rfl (by norm_num) pc450
theorem pc452 : Nat.primeCounting 452 = 87 := sN 451 452 87 rfl (by norm_num) pc451
theorem pc453 : Nat.primeCounting 453 = 87 := sN 452 453 87 rfl (by norm_num) pc452
theorem pc454 : Nat.primeCounting 454 = 87 := sN 453 454 87 rfl (by norm_num) pc453
theorem pc455 : Nat.primeCounting 455 = 87 := sN 454 455 87 rfl (by norm_num) pc454
theorem pc456 : Nat.primeCounting 456 = 87 := sN 455 456 87 rfl (by norm_num) pc455
theorem pc457 : Nat.primeCounting 457 = 88 := sP 456 457 87 rfl (by norm_num) pc456
theorem pc458 : Nat.primeCounting 458 = 88 := sN 457 458 88 rfl (by norm_num) pc457
theorem pc459 : Nat.primeCounting 459 = 88 := sN 458 459 88 rfl (by norm_num) pc458
theorem pc460 : Nat.primeCounting 460 = 88 := sN 459 460 88 rfl (by norm_num) pc459
theorem pc461 : Nat.primeCounting 461 = 89 := sP 460 461 88 rfl (by norm_num) pc460
theorem pc462 : Nat.primeCounting 462 = 89 := sN 461 462 89 rfl (by norm_num) pc461
theorem pc463 : Nat.primeCounting 463 = 90 := sP 462 463 89 rfl (by norm_num) pc462
theorem pc464 : Nat.primeCounting 464 = 90 := sN 463 464 90 rfl (by norm_num) pc463
theorem pc465 : Nat.primeCounting 465 = 90 := sN 464 465 90 rfl (by norm_num) pc464
theorem pc466 : Nat.primeCounting 466 = 90 := sN 465 466 90 rfl (by norm_num) pc465
theorem pc467 : Nat.primeCounting 467 = 91 := sP 466 467 90 rfl (by norm_num) pc466
theorem pc468 : Nat.primeCounting 468 = 91 := sN 467 468 91 rfl (by norm_num) pc467
theorem pc469 : Nat.primeCounting 469 = 91 := sN 468 469 91 rfl (by norm_num) pc468
theorem pc470 : Nat.primeCounting 470 = 91 := sN 469 470 91 rfl (by norm_num) pc469
theorem pc471 : Nat.primeCounting 471 = 91 := sN 470 471 91 rfl (by norm_num) pc470
theorem pc472 : Nat.primeCounting 472 = 91 := sN 471 472 91 rfl (by norm_num) pc471
theorem pc473 : Nat.primeCounting 473 = 91 := sN 472 473 91 rfl (by norm_num) pc472
theorem pc474 : Nat.primeCounting 474 = 91 := sN 473 474 91 rfl (by norm_num) pc473
theorem pc475 : Nat.primeCounting 475 = 91 := sN 474 475 91 rfl (by norm_num) pc474
theorem pc476 : Nat.primeCounting 476 = 91 := sN 475 476 91 rfl (by norm_num) pc475
theorem pc477 : Nat.primeCounting 477 = 91 := sN 476 477 91 rfl (by norm_num) pc476
theorem pc478 : Nat.primeCounting 478 = 91 := sN 477 478 91 rfl (by norm_num) pc477
theorem pc479 : Nat.primeCounting 479 = 92 := sP 478 479 91 rfl (by norm_num) pc478
theorem pc480 : Nat.primeCounting 480 = 92 := sN 479 480 92 rfl (by norm_num) pc479
theorem pc481 : Nat.primeCounting 481 = 92 := sN 480 481 92 rfl (by norm_num) pc480
theorem pc482 : Nat.primeCounting 482 = 92 := sN 481 482 92 rfl (by norm_num) pc481
theorem pc483 : Nat.primeCounting 483 = 92 := sN 482 483 92 rfl (by norm_num) pc482
theorem pc484 : Nat.primeCounting 484 = 92 := sN 483 484 92 rfl (by norm_num) pc483
theorem pc485 : Nat.primeCounting 485 = 92 := sN 484 485 92 rfl (by norm_num) pc484
theorem pc486 : Nat.primeCounting 486 = 92 := sN 485 486 92 rfl (by norm_num) pc485
theorem pc487 : Nat.primeCounting 487 = 93 := sP 486 487 92 rfl (by norm_num) pc486
theorem pc488 : Nat.primeCounting 488 = 93 := sN 487 488 93 rfl (by norm_num) pc487
theorem pc489 : Nat.primeCounting 489 = 93 := sN 488 489 93 rfl (by norm_num) pc488
theorem pc490 : Nat.primeCounting 490 = 93 := sN 489 490 93 rfl (by norm_num) pc489
theorem pc491 : Nat.primeCounting 491 = 94 := sP 490 491 93 rfl (by norm_num) pc490
theorem pc492 : Nat.primeCounting 492 = 94 := sN 491 492 94 rfl (by norm_num) pc491
theorem pc493 : Nat.primeCounting 493 = 94 := sN 492 493 94 rfl (by norm_num) pc492
theorem pc494 : Nat.primeCounting 494 = 94 := sN 493 494 94 rfl (by norm_num) pc493
theorem pc495 : Nat.primeCounting 495 = 94 := sN 494 495 94 rfl (by norm_num) pc494
theorem pc496 : Nat.primeCounting 496 = 94 := sN 495 496 94 rfl (by norm_num) pc495
theorem pc497 : Nat.primeCounting 497 = 94 := sN 496 497 94 rfl (by norm_num) pc496
theorem pc498 : Nat.primeCounting 498 = 94 := sN 497 498 94 rfl (by norm_num) pc497
theorem pc499 : Nat.primeCounting 499 = 95 := sP 498 499 94 rfl (by norm_num) pc498
theorem pc500 : Nat.primeCounting 500 = 95 := sN 499 500 95 rfl (by norm_num) pc499
theorem pc501 : Nat.primeCounting 501 = 95 := sN 500 501 95 rfl (by norm_num) pc500
theorem pc502 : Nat.primeCounting 502 = 95 := sN 501 502 95 rfl (by norm_num) pc501
theorem pc503 : Nat.primeCounting 503 = 96 := sP 502 503 95 rfl (by norm_num) pc502
theorem pc504 : Nat.primeCounting 504 = 96 := sN 503 504 96 rfl (by norm_num) pc503
theorem pc505 : Nat.primeCounting 505 = 96 := sN 504 505 96 rfl (by norm_num) pc504
theorem pc506 : Nat.primeCounting 506 = 96 := sN 505 506 96 rfl (by norm_num) pc505
theorem pc507 : Nat.primeCounting 507 = 96 := sN 506 507 96 rfl (by norm_num) pc506
theorem pc508 : Nat.primeCounting 508 = 96 := sN 507 508 96 rfl (by norm_num) pc507
theorem pc509 : Nat.primeCounting 509 = 97 := sP 508 509 96 rfl (by norm_num) pc508
theorem pc510 : Nat.primeCounting 510 = 97 := sN 509 510 97 rfl (by norm_num) pc509
theorem pc511 : Nat.primeCounting 511 = 97 := sN 510 511 97 rfl (by norm_num) pc510
theorem pc512 : Nat.primeCounting 512 = 97 := sN 511 512 97 rfl (by norm_num) pc511
theorem pc513 : Nat.primeCounting 513 = 97 := sN 512 513 97 rfl (by norm_num) pc512
theorem pc514 : Nat.primeCounting 514 = 97 := sN 513 514 97 rfl (by norm_num) pc513
theorem pc515 : Nat.primeCounting 515 = 97 := sN 514 515 97 rfl (by norm_num) pc514
theorem pc516 : Nat.primeCounting 516 = 97 := sN 515 516 97 rfl (by norm_num) pc515
theorem pc517 : Nat.primeCounting 517 = 97 := sN 516 517 97 rfl (by norm_num) pc516
theorem pc518 : Nat.primeCounting 518 = 97 := sN 517 518 97 rfl (by norm_num) pc517
theorem pc519 : Nat.primeCounting 519 = 97 := sN 518 519 97 rfl (by norm_num) pc518
theorem pc520 : Nat.primeCounting 520 = 97 := sN 519 520 97 rfl (by norm_num) pc519
theorem pc521 : Nat.primeCounting 521 = 98 := sP 520 521 97 rfl (by norm_num) pc520
theorem pc522 : Nat.primeCounting 522 = 98 := sN 521 522 98 rfl (by norm_num) pc521
theorem pc523 : Nat.primeCounting 523 = 99 := sP 522 523 98 rfl (by norm_num) pc522
theorem pc524 : Nat.primeCounting 524 = 99 := sN 523 524 99 rfl (by norm_num) pc523
theorem pc525 : Nat.primeCounting 525 = 99 := sN 524 525 99 rfl (by norm_num) pc524
theorem pc526 : Nat.primeCounting 526 = 99 := sN 525 526 99 rfl (by norm_num) pc525
theorem pc527 : Nat.primeCounting 527 = 99 := sN 526 527 99 rfl (by norm_num) pc526
theorem pc528 : Nat.primeCounting 528 = 99 := sN 527 528 99 rfl (by norm_num) pc527
theorem pc529 : Nat.primeCounting 529 = 99 := sN 528 529 99 rfl (by norm_num) pc528
theorem pc530 : Nat.primeCounting 530 = 99 := sN 529 530 99 rfl (by norm_num) pc529
theorem pc531 : Nat.primeCounting 531 = 99 := sN 530 531 99 rfl (by norm_num) pc530
theorem pc532 : Nat.primeCounting 532 = 99 := sN 531 532 99 rfl (by norm_num) pc531
theorem pc533 : Nat.primeCounting 533 = 99 := sN 532 533 99 rfl (by norm_num) pc532
theorem pc534 : Nat.primeCounting 534 = 99 := sN 533 534 99 rfl (by norm_num) pc533
theorem pc535 : Nat.primeCounting 535 = 99 := sN 534 535 99 rfl (by norm_num) pc534
theorem pc536 : Nat.primeCounting 536 = 99 := sN 535 536 99 rfl (by norm_num) pc535
theorem pc537 : Nat.primeCounting 537 = 99 := sN 536 537 99 rfl (by norm_num) pc536
theorem pc538 : Nat.primeCounting 538 = 99 := sN 537 538 99 rfl (by norm_num) pc537
theorem pc539 : Nat.primeCounting 539 = 99 := sN 538 539 99 rfl (by norm_num) pc538
theorem pc540 : Nat.primeCounting 540 = 99 := sN 539 540 99 rfl (by norm_num) pc539

theorem nthP (q i : ℕ) (hq : q.Prime) (h : Nat.primeCounting (q - 1) = i) :
    Nat.nth Nat.Prime i = q := by
  rw [← h, Nat.primeCounting_sub_one]
  exact Nat.nth_count hq

end OMA.A238585c3

open OMA.A238585c3

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_OeisA238585_conjecture_3_R1.H1 := by
  intro n hy0 hy1 hN
  interval_cases n
  · have e0 := nthP 3 1 (by norm_num) pc2; have e1 := nthP 5 2 (by norm_num) pc4; exact ⟨2, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 3 1 (by norm_num) pc2; have e1 := nthP 7 3 (by norm_num) pc6; exact ⟨2, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 5 2 (by norm_num) pc4; have e1 := nthP 11 4 (by norm_num) pc10; exact ⟨3, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 3 1 (by norm_num) pc2; have e1 := nthP 13 5 (by norm_num) pc12; exact ⟨2, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 3 1 (by norm_num) pc2; have e1 := nthP 17 6 (by norm_num) pc16; exact ⟨2, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 11 4 (by norm_num) pc10; have e1 := nthP 19 7 (by norm_num) pc18; exact ⟨5, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · exact absurd rfl hy1
  · have e0 := nthP 5 2 (by norm_num) pc4; have e1 := nthP 29 9 (by norm_num) pc28; exact ⟨3, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 5 2 (by norm_num) pc4; have e1 := nthP 31 10 (by norm_num) pc30; exact ⟨3, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 3 1 (by norm_num) pc2; have e1 := nthP 37 11 (by norm_num) pc36; exact ⟨2, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 5 2 (by norm_num) pc4; have e1 := nthP 41 12 (by norm_num) pc40; exact ⟨3, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 11 4 (by norm_num) pc10; have e1 := nthP 43 13 (by norm_num) pc42; exact ⟨5, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 3 1 (by norm_num) pc2; have e1 := nthP 47 14 (by norm_num) pc46; exact ⟨2, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 11 4 (by norm_num) pc10; have e1 := nthP 53 15 (by norm_num) pc52; exact ⟨5, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 11 4 (by norm_num) pc10; have e1 := nthP 59 16 (by norm_num) pc58; exact ⟨5, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 11 4 (by norm_num) pc10; have e1 := nthP 61 17 (by norm_num) pc60; exact ⟨5, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 3 1 (by norm_num) pc2; have e1 := nthP 67 18 (by norm_num) pc66; exact ⟨2, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 17 6 (by norm_num) pc16; have e1 := nthP 71 19 (by norm_num) pc70; exact ⟨7, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 3 1 (by norm_num) pc2; have e1 := nthP 73 20 (by norm_num) pc72; exact ⟨2, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 5 2 (by norm_num) pc4; have e1 := nthP 79 21 (by norm_num) pc78; exact ⟨3, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 31 10 (by norm_num) pc30; have e1 := nthP 83 22 (by norm_num) pc82; exact ⟨11, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 5 2 (by norm_num) pc4; have e1 := nthP 89 23 (by norm_num) pc88; exact ⟨3, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 3 1 (by norm_num) pc2; have e1 := nthP 97 24 (by norm_num) pc96; exact ⟨2, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 11 4 (by norm_num) pc10; have e1 := nthP 101 25 (by norm_num) pc100; exact ⟨5, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 3 1 (by norm_num) pc2; have e1 := nthP 103 26 (by norm_num) pc102; exact ⟨2, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 11 4 (by norm_num) pc10; have e1 := nthP 107 27 (by norm_num) pc106; exact ⟨5, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 5 2 (by norm_num) pc4; have e1 := nthP 109 28 (by norm_num) pc108; exact ⟨3, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 31 10 (by norm_num) pc30; have e1 := nthP 113 29 (by norm_num) pc112; exact ⟨11, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 11 4 (by norm_num) pc10; have e1 := nthP 127 30 (by norm_num) pc126; exact ⟨5, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 17 6 (by norm_num) pc16; have e1 := nthP 131 31 (by norm_num) pc130; exact ⟨7, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 3 1 (by norm_num) pc2; have e1 := nthP 137 32 (by norm_num) pc136; exact ⟨2, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 11 4 (by norm_num) pc10; have e1 := nthP 139 33 (by norm_num) pc138; exact ⟨5, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 41 12 (by norm_num) pc40; have e1 := nthP 149 34 (by norm_num) pc148; exact ⟨13, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 5 2 (by norm_num) pc4; have e1 := nthP 151 35 (by norm_num) pc150; exact ⟨3, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 11 4 (by norm_num) pc10; have e1 := nthP 157 36 (by norm_num) pc156; exact ⟨5, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 3 1 (by norm_num) pc2; have e1 := nthP 163 37 (by norm_num) pc162; exact ⟨2, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 3 1 (by norm_num) pc2; have e1 := nthP 167 38 (by norm_num) pc166; exact ⟨2, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 11 4 (by norm_num) pc10; have e1 := nthP 173 39 (by norm_num) pc172; exact ⟨5, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 5 2 (by norm_num) pc4; have e1 := nthP 179 40 (by norm_num) pc178; exact ⟨3, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 41 12 (by norm_num) pc40; have e1 := nthP 181 41 (by norm_num) pc180; exact ⟨13, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 5 2 (by norm_num) pc4; have e1 := nthP 191 42 (by norm_num) pc190; exact ⟨3, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 3 1 (by norm_num) pc2; have e1 := nthP 193 43 (by norm_num) pc192; exact ⟨2, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 31 10 (by norm_num) pc30; have e1 := nthP 197 44 (by norm_num) pc196; exact ⟨11, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 17 6 (by norm_num) pc16; have e1 := nthP 199 45 (by norm_num) pc198; exact ⟨7, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 5 2 (by norm_num) pc4; have e1 := nthP 211 46 (by norm_num) pc210; exact ⟨3, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 41 12 (by norm_num) pc40; have e1 := nthP 223 47 (by norm_num) pc222; exact ⟨13, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 41 12 (by norm_num) pc40; have e1 := nthP 227 48 (by norm_num) pc226; exact ⟨13, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 5 2 (by norm_num) pc4; have e1 := nthP 229 49 (by norm_num) pc228; exact ⟨3, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 3 1 (by norm_num) pc2; have e1 := nthP 233 50 (by norm_num) pc232; exact ⟨2, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 11 4 (by norm_num) pc10; have e1 := nthP 239 51 (by norm_num) pc238; exact ⟨5, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 17 6 (by norm_num) pc16; have e1 := nthP 241 52 (by norm_num) pc240; exact ⟨7, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 31 10 (by norm_num) pc30; have e1 := nthP 251 53 (by norm_num) pc250; exact ⟨11, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 31 10 (by norm_num) pc30; have e1 := nthP 257 54 (by norm_num) pc256; exact ⟨11, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 41 12 (by norm_num) pc40; have e1 := nthP 263 55 (by norm_num) pc262; exact ⟨13, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 11 4 (by norm_num) pc10; have e1 := nthP 269 56 (by norm_num) pc268; exact ⟨5, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 41 12 (by norm_num) pc40; have e1 := nthP 271 57 (by norm_num) pc270; exact ⟨13, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 3 1 (by norm_num) pc2; have e1 := nthP 277 58 (by norm_num) pc276; exact ⟨2, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 5 2 (by norm_num) pc4; have e1 := nthP 281 59 (by norm_num) pc280; exact ⟨3, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 31 10 (by norm_num) pc30; have e1 := nthP 283 60 (by norm_num) pc282; exact ⟨11, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 3 1 (by norm_num) pc2; have e1 := nthP 293 61 (by norm_num) pc292; exact ⟨2, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 3 1 (by norm_num) pc2; have e1 := nthP 307 62 (by norm_num) pc306; exact ⟨2, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 5 2 (by norm_num) pc4; have e1 := nthP 311 63 (by norm_num) pc310; exact ⟨3, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 3 1 (by norm_num) pc2; have e1 := nthP 313 64 (by norm_num) pc312; exact ⟨2, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 3 1 (by norm_num) pc2; have e1 := nthP 317 65 (by norm_num) pc316; exact ⟨2, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 11 4 (by norm_num) pc10; have e1 := nthP 331 66 (by norm_num) pc330; exact ⟨5, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 59 16 (by norm_num) pc58; have e1 := nthP 337 67 (by norm_num) pc336; exact ⟨17, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 3 1 (by norm_num) pc2; have e1 := nthP 347 68 (by norm_num) pc346; exact ⟨2, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 31 10 (by norm_num) pc30; have e1 := nthP 349 69 (by norm_num) pc348; exact ⟨11, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 31 10 (by norm_num) pc30; have e1 := nthP 353 70 (by norm_num) pc352; exact ⟨11, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 11 4 (by norm_num) pc10; have e1 := nthP 359 71 (by norm_num) pc358; exact ⟨5, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 11 4 (by norm_num) pc10; have e1 := nthP 367 72 (by norm_num) pc366; exact ⟨5, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 3 1 (by norm_num) pc2; have e1 := nthP 373 73 (by norm_num) pc372; exact ⟨2, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 31 10 (by norm_num) pc30; have e1 := nthP 379 74 (by norm_num) pc378; exact ⟨11, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 59 16 (by norm_num) pc58; have e1 := nthP 383 75 (by norm_num) pc382; exact ⟨17, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 5 2 (by norm_num) pc4; have e1 := nthP 389 76 (by norm_num) pc388; exact ⟨3, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 41 12 (by norm_num) pc40; have e1 := nthP 397 77 (by norm_num) pc396; exact ⟨13, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 5 2 (by norm_num) pc4; have e1 := nthP 401 78 (by norm_num) pc400; exact ⟨3, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 11 4 (by norm_num) pc10; have e1 := nthP 409 79 (by norm_num) pc408; exact ⟨5, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 31 10 (by norm_num) pc30; have e1 := nthP 419 80 (by norm_num) pc418; exact ⟨11, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 5 2 (by norm_num) pc4; have e1 := nthP 421 81 (by norm_num) pc420; exact ⟨3, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 41 12 (by norm_num) pc40; have e1 := nthP 431 82 (by norm_num) pc430; exact ⟨13, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 31 10 (by norm_num) pc30; have e1 := nthP 433 83 (by norm_num) pc432; exact ⟨11, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 5 2 (by norm_num) pc4; have e1 := nthP 439 84 (by norm_num) pc438; exact ⟨3, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 83 22 (by norm_num) pc82; have e1 := nthP 443 85 (by norm_num) pc442; exact ⟨23, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 11 4 (by norm_num) pc10; have e1 := nthP 449 86 (by norm_num) pc448; exact ⟨5, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 83 22 (by norm_num) pc82; have e1 := nthP 457 87 (by norm_num) pc456; exact ⟨23, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 17 6 (by norm_num) pc16; have e1 := nthP 461 88 (by norm_num) pc460; exact ⟨7, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 3 1 (by norm_num) pc2; have e1 := nthP 463 89 (by norm_num) pc462; exact ⟨2, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 31 10 (by norm_num) pc30; have e1 := nthP 467 90 (by norm_num) pc466; exact ⟨11, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 31 10 (by norm_num) pc30; have e1 := nthP 479 91 (by norm_num) pc478; exact ⟨11, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 3 1 (by norm_num) pc2; have e1 := nthP 487 92 (by norm_num) pc486; exact ⟨2, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 17 6 (by norm_num) pc16; have e1 := nthP 491 93 (by norm_num) pc490; exact ⟨7, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 5 2 (by norm_num) pc4; have e1 := nthP 499 94 (by norm_num) pc498; exact ⟨3, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 3 1 (by norm_num) pc2; have e1 := nthP 503 95 (by norm_num) pc502; exact ⟨2, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 67 18 (by norm_num) pc66; have e1 := nthP 509 96 (by norm_num) pc508; exact ⟨19, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 31 10 (by norm_num) pc30; have e1 := nthP 521 97 (by norm_num) pc520; exact ⟨11, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 11 4 (by norm_num) pc10; have e1 := nthP 523 98 (by norm_num) pc522; exact ⟨5, by norm_num, by norm_num, by norm_num [e0,e1]⟩
  · have e0 := nthP 191 42 (by norm_num) pc190; have e1 := nthP 541 99 (by norm_num) pc540; exact ⟨43, by norm_num, by norm_num, by norm_num [e0,e1]⟩
