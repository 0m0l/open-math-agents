import OMAReductions.R_oeis_a234200_R1_H2_R1

-- Credit: @vavo

open ArithmeticFunction

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a234200_R1_H2_R1.H1 := by
  intro n hl hu h9 h29
  have s1 : sigma 1 1 = 1 := by decide +kernel
  have s2 : sigma 1 2 = 3 := by decide +kernel
  have s3 : sigma 1 3 = 4 := by decide +kernel
  have s4 : sigma 1 4 = 7 := by decide +kernel
  have s5 : sigma 1 5 = 6 := by decide +kernel
  have s6 : sigma 1 6 = 12 := by decide +kernel
  have s7 : sigma 1 7 = 8 := by decide +kernel
  have s8 : sigma 1 8 = 15 := by decide +kernel
  have s9 : sigma 1 9 = 13 := by decide +kernel
  have s10 : sigma 1 10 = 18 := by decide +kernel
  have s11 : sigma 1 11 = 12 := by decide +kernel
  have s12 : sigma 1 12 = 28 := by decide +kernel
  have s13 : sigma 1 13 = 14 := by decide +kernel
  have s14 : sigma 1 14 = 24 := by decide +kernel
  have s15 : sigma 1 15 = 24 := by decide +kernel
  have s17 : sigma 1 17 = 18 := by decide +kernel
  have s18 : sigma 1 18 = 39 := by decide +kernel
  have s19 : sigma 1 19 = 20 := by decide +kernel
  have s20 : sigma 1 20 = 42 := by decide +kernel
  have s21 : sigma 1 21 = 32 := by decide +kernel
  have s22 : sigma 1 22 = 36 := by decide +kernel
  have s23 : sigma 1 23 = 24 := by decide +kernel
  have s24 : sigma 1 24 = 60 := by decide +kernel
  have s25 : sigma 1 25 = 31 := by decide +kernel
  have s26 : sigma 1 26 = 42 := by decide +kernel
  have s29 : sigma 1 29 = 30 := by decide +kernel
  have s30 : sigma 1 30 = 72 := by decide +kernel
  have s33 : sigma 1 33 = 48 := by decide +kernel
  have s34 : sigma 1 34 = 54 := by decide +kernel
  have s35 : sigma 1 35 = 48 := by decide +kernel
  have s36 : sigma 1 36 = 91 := by decide +kernel
  have s38 : sigma 1 38 = 60 := by decide +kernel
  have s40 : sigma 1 40 = 90 := by decide +kernel
  have s41 : sigma 1 41 = 42 := by decide +kernel
  have s44 : sigma 1 44 = 84 := by decide +kernel
  have s46 : sigma 1 46 = 72 := by decide +kernel
  have s47 : sigma 1 47 = 48 := by decide +kernel
  have s49 : sigma 1 49 = 57 := by decide +kernel
  have s52 : sigma 1 52 = 98 := by decide +kernel
  have s56 : sigma 1 56 = 120 := by decide +kernel
  have s59 : sigma 1 59 = 60 := by decide +kernel
  have s74 : sigma 1 74 = 114 := by decide +kernel
  interval_cases n
  · exact ⟨2, by decide, by decide, by rw [show 4 - 2 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨4, by decide, by decide, by rw [show 5 - 4 = 1 by rfl, s1]; norm_num⟩
  · exact ⟨4, by decide, by decide, by rw [show 6 - 4 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨6, by decide, by decide, by rw [show 7 - 6 = 1 by rfl, s1]; norm_num⟩
  · exact ⟨6, by decide, by decide, by rw [show 8 - 6 = 2 by rfl, s2]; norm_num⟩
  · exact (h9 rfl).elim
  · exact ⟨6, by decide, by decide, by rw [show 10 - 6 = 4 by rfl, s4]; norm_num⟩
  · exact ⟨5, by decide, by decide, by rw [show 11 - 5 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨10, by decide, by decide, by rw [show 12 - 10 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨12, by decide, by decide, by rw [show 13 - 12 = 1 by rfl, s1]; norm_num⟩
  · exact ⟨4, by decide, by decide, by rw [show 14 - 4 = 10 by rfl, s10]; norm_num⟩
  · exact ⟨10, by decide, by decide, by rw [show 15 - 10 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨14, by decide, by decide, by rw [show 16 - 14 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨12, by decide, by decide, by rw [show 17 - 12 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨15, by decide, by decide, by rw [show 18 - 15 = 3 by rfl, s3]; norm_num⟩
  · exact ⟨18, by decide, by decide, by rw [show 19 - 18 = 1 by rfl, s1]; norm_num⟩
  · exact ⟨12, by decide, by decide, by rw [show 20 - 12 = 8 by rfl, s8]; norm_num⟩
  · exact ⟨18, by decide, by decide, by rw [show 21 - 18 = 3 by rfl, s3]; norm_num⟩
  · exact ⟨20, by decide, by decide, by rw [show 22 - 20 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨18, by decide, by decide, by rw [show 23 - 18 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨16, by decide, by decide, by rw [show 24 - 16 = 8 by rfl, s8]; norm_num⟩
  · exact ⟨19, by decide, by decide, by rw [show 25 - 19 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨24, by decide, by decide, by rw [show 26 - 24 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨16, by decide, by decide, by rw [show 27 - 16 = 11 by rfl, s11]; norm_num⟩
  · exact ⟨23, by decide, by decide, by rw [show 28 - 23 = 5 by rfl, s5]; norm_num⟩
  · exact (h29 rfl).elim
  · exact ⟨27, by decide, by decide, by rw [show 30 - 27 = 3 by rfl, s3]; norm_num⟩
  · exact ⟨30, by decide, by decide, by rw [show 31 - 30 = 1 by rfl, s1]; norm_num⟩
  · exact ⟨26, by decide, by decide, by rw [show 32 - 26 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨24, by decide, by decide, by rw [show 33 - 24 = 9 by rfl, s9]; norm_num⟩
  · exact ⟨24, by decide, by decide, by rw [show 34 - 24 = 10 by rfl, s10]; norm_num⟩
  · exact ⟨30, by decide, by decide, by rw [show 35 - 30 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨34, by decide, by decide, by rw [show 36 - 34 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨32, by decide, by decide, by rw [show 37 - 32 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨36, by decide, by decide, by rw [show 38 - 36 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨29, by decide, by decide, by rw [show 39 - 29 = 10 by rfl, s10]; norm_num⟩
  · exact ⟨29, by decide, by decide, by rw [show 40 - 29 = 11 by rfl, s11]; norm_num⟩
  · exact ⟨35, by decide, by decide, by rw [show 41 - 35 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨36, by decide, by decide, by rw [show 42 - 36 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨42, by decide, by decide, by rw [show 43 - 42 = 1 by rfl, s1]; norm_num⟩
  · exact ⟨9, by decide, by decide, by rw [show 44 - 9 = 35 by rfl, s35]; norm_num⟩
  · exact ⟨40, by decide, by decide, by rw [show 45 - 40 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨39, by decide, by decide, by rw [show 46 - 39 = 7 by rfl, s7]; norm_num⟩
  · exact ⟨36, by decide, by decide, by rw [show 47 - 36 = 11 by rfl, s11]; norm_num⟩
  · exact ⟨46, by decide, by decide, by rw [show 48 - 46 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨30, by decide, by decide, by rw [show 49 - 30 = 19 by rfl, s19]; norm_num⟩
  · exact ⟨45, by decide, by decide, by rw [show 50 - 45 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨48, by decide, by decide, by rw [show 51 - 48 = 3 by rfl, s3]; norm_num⟩
  · exact ⟨50, by decide, by decide, by rw [show 52 - 50 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨4, by decide, by decide, by rw [show 53 - 4 = 49 by rfl, s49]; norm_num⟩
  · exact ⟨34, by decide, by decide, by rw [show 54 - 34 = 20 by rfl, s20]; norm_num⟩
  · exact ⟨45, by decide, by decide, by rw [show 55 - 45 = 10 by rfl, s10]; norm_num⟩
  · exact ⟨50, by decide, by decide, by rw [show 56 - 50 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨52, by decide, by decide, by rw [show 57 - 52 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨43, by decide, by decide, by rw [show 58 - 43 = 15 by rfl, s15]; norm_num⟩
  · exact ⟨49, by decide, by decide, by rw [show 59 - 49 = 10 by rfl, s10]; norm_num⟩
  · exact ⟨57, by decide, by decide, by rw [show 60 - 57 = 3 by rfl, s3]; norm_num⟩
  · exact ⟨60, by decide, by decide, by rw [show 61 - 60 = 1 by rfl, s1]; norm_num⟩
  · exact ⟨60, by decide, by decide, by rw [show 62 - 60 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨60, by decide, by decide, by rw [show 63 - 60 = 3 by rfl, s3]; norm_num⟩
  · exact ⟨60, by decide, by decide, by rw [show 64 - 60 = 4 by rfl, s4]; norm_num⟩
  · exact ⟨27, by decide, by decide, by rw [show 65 - 27 = 38 by rfl, s38]; norm_num⟩
  · exact ⟨64, by decide, by decide, by rw [show 66 - 64 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨45, by decide, by decide, by rw [show 67 - 45 = 22 by rfl, s22]; norm_num⟩
  · exact ⟨66, by decide, by decide, by rw [show 68 - 66 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨59, by decide, by decide, by rw [show 69 - 59 = 10 by rfl, s10]; norm_num⟩
  · exact ⟨66, by decide, by decide, by rw [show 70 - 66 = 4 by rfl, s4]; norm_num⟩
  · exact ⟨51, by decide, by decide, by rw [show 71 - 51 = 20 by rfl, s20]; norm_num⟩
  · exact ⟨46, by decide, by decide, by rw [show 72 - 46 = 26 by rfl, s26]; norm_num⟩
  · exact ⟨72, by decide, by decide, by rw [show 73 - 72 = 1 by rfl, s1]; norm_num⟩
  · exact ⟨64, by decide, by decide, by rw [show 74 - 64 = 10 by rfl, s10]; norm_num⟩
  · exact ⟨70, by decide, by decide, by rw [show 75 - 70 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨68, by decide, by decide, by rw [show 76 - 68 = 8 by rfl, s8]; norm_num⟩
  · exact ⟨72, by decide, by decide, by rw [show 77 - 72 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨76, by decide, by decide, by rw [show 78 - 76 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨55, by decide, by decide, by rw [show 79 - 55 = 24 by rfl, s24]; norm_num⟩
  · exact ⟨69, by decide, by decide, by rw [show 80 - 69 = 11 by rfl, s11]; norm_num⟩
  · exact ⟨78, by decide, by decide, by rw [show 81 - 78 = 3 by rfl, s3]; norm_num⟩
  · exact ⟨80, by decide, by decide, by rw [show 82 - 80 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨59, by decide, by decide, by rw [show 83 - 59 = 24 by rfl, s24]; norm_num⟩
  · exact ⟨64, by decide, by decide, by rw [show 84 - 64 = 20 by rfl, s20]; norm_num⟩
  · exact ⟨66, by decide, by decide, by rw [show 85 - 66 = 19 by rfl, s19]; norm_num⟩
  · exact ⟨42, by decide, by decide, by rw [show 86 - 42 = 44 by rfl, s44]; norm_num⟩
  · exact ⟨66, by decide, by decide, by rw [show 87 - 66 = 21 by rfl, s21]; norm_num⟩
  · exact ⟨75, by decide, by decide, by rw [show 88 - 75 = 13 by rfl, s13]; norm_num⟩
  · exact ⟨56, by decide, by decide, by rw [show 89 - 56 = 33 by rfl, s33]; norm_num⟩
  · exact ⟨87, by decide, by decide, by rw [show 90 - 87 = 3 by rfl, s3]; norm_num⟩
  · exact ⟨85, by decide, by decide, by rw [show 91 - 85 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨90, by decide, by decide, by rw [show 92 - 90 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨84, by decide, by decide, by rw [show 93 - 84 = 9 by rfl, s9]; norm_num⟩
  · exact ⟨86, by decide, by decide, by rw [show 94 - 86 = 8 by rfl, s8]; norm_num⟩
  · exact ⟨71, by decide, by decide, by rw [show 95 - 71 = 24 by rfl, s24]; norm_num⟩
  · exact ⟨94, by decide, by decide, by rw [show 96 - 94 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨91, by decide, by decide, by rw [show 97 - 91 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨80, by decide, by decide, by rw [show 98 - 80 = 18 by rfl, s18]; norm_num⟩
  · exact ⟨69, by decide, by decide, by rw [show 99 - 69 = 30 by rfl, s30]; norm_num⟩
  · exact ⟨95, by decide, by decide, by rw [show 100 - 95 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨87, by decide, by decide, by rw [show 101 - 87 = 14 by rfl, s14]; norm_num⟩
  · exact ⟨96, by decide, by decide, by rw [show 102 - 96 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨102, by decide, by decide, by rw [show 103 - 102 = 1 by rfl, s1]; norm_num⟩
  · exact ⟨84, by decide, by decide, by rw [show 104 - 84 = 20 by rfl, s20]; norm_num⟩
  · exact ⟨100, by decide, by decide, by rw [show 105 - 100 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨104, by decide, by decide, by rw [show 106 - 104 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨96, by decide, by decide, by rw [show 107 - 96 = 11 by rfl, s11]; norm_num⟩
  · exact ⟨105, by decide, by decide, by rw [show 108 - 105 = 3 by rfl, s3]; norm_num⟩
  · exact ⟨108, by decide, by decide, by rw [show 109 - 108 = 1 by rfl, s1]; norm_num⟩
  · exact ⟨88, by decide, by decide, by rw [show 110 - 88 = 22 by rfl, s22]; norm_num⟩
  · exact ⟨108, by decide, by decide, by rw [show 111 - 108 = 3 by rfl, s3]; norm_num⟩
  · exact ⟨107, by decide, by decide, by rw [show 112 - 107 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨73, by decide, by decide, by rw [show 113 - 73 = 40 by rfl, s40]; norm_num⟩
  · exact ⟨104, by decide, by decide, by rw [show 114 - 104 = 10 by rfl, s10]; norm_num⟩
  · exact ⟨110, by decide, by decide, by rw [show 115 - 110 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨110, by decide, by decide, by rw [show 116 - 110 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨91, by decide, by decide, by rw [show 117 - 91 = 26 by rfl, s26]; norm_num⟩
  · exact ⟨116, by decide, by decide, by rw [show 118 - 116 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨99, by decide, by decide, by rw [show 119 - 99 = 20 by rfl, s20]; norm_num⟩
  · exact ⟨99, by decide, by decide, by rw [show 120 - 99 = 21 by rfl, s21]; norm_num⟩
  · exact ⟨111, by decide, by decide, by rw [show 121 - 111 = 10 by rfl, s10]; norm_num⟩
  · exact ⟨108, by decide, by decide, by rw [show 122 - 108 = 14 by rfl, s14]; norm_num⟩
  · exact ⟨114, by decide, by decide, by rw [show 123 - 114 = 9 by rfl, s9]; norm_num⟩
  · exact ⟨102, by decide, by decide, by rw [show 124 - 102 = 22 by rfl, s22]; norm_num⟩
  · exact ⟨119, by decide, by decide, by rw [show 125 - 119 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨116, by decide, by decide, by rw [show 126 - 116 = 10 by rfl, s10]; norm_num⟩
  · exact ⟨121, by decide, by decide, by rw [show 127 - 121 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨113, by decide, by decide, by rw [show 128 - 113 = 15 by rfl, s15]; norm_num⟩
  · exact ⟨119, by decide, by decide, by rw [show 129 - 119 = 10 by rfl, s10]; norm_num⟩
  · exact ⟨126, by decide, by decide, by rw [show 130 - 126 = 4 by rfl, s4]; norm_num⟩
  · exact ⟨108, by decide, by decide, by rw [show 131 - 108 = 23 by rfl, s23]; norm_num⟩
  · exact ⟨121, by decide, by decide, by rw [show 132 - 121 = 11 by rfl, s11]; norm_num⟩
  · exact ⟨116, by decide, by decide, by rw [show 133 - 116 = 17 by rfl, s17]; norm_num⟩
  · exact ⟨114, by decide, by decide, by rw [show 134 - 114 = 20 by rfl, s20]; norm_num⟩
  · exact ⟨124, by decide, by decide, by rw [show 135 - 124 = 11 by rfl, s11]; norm_num⟩
  · exact ⟨129, by decide, by decide, by rw [show 136 - 129 = 7 by rfl, s7]; norm_num⟩
  · exact ⟨113, by decide, by decide, by rw [show 137 - 113 = 24 by rfl, s24]; norm_num⟩
  · exact ⟨130, by decide, by decide, by rw [show 138 - 130 = 8 by rfl, s8]; norm_num⟩
  · exact ⟨138, by decide, by decide, by rw [show 139 - 138 = 1 by rfl, s1]; norm_num⟩
  · exact ⟨135, by decide, by decide, by rw [show 140 - 135 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨135, by decide, by decide, by rw [show 141 - 135 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨140, by decide, by decide, by rw [show 142 - 140 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨138, by decide, by decide, by rw [show 143 - 138 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨130, by decide, by decide, by rw [show 144 - 130 = 14 by rfl, s14]; norm_num⟩
  · exact ⟨139, by decide, by decide, by rw [show 145 - 139 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨144, by decide, by decide, by rw [show 146 - 144 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨132, by decide, by decide, by rw [show 147 - 132 = 15 by rfl, s15]; norm_num⟩
  · exact ⟨143, by decide, by decide, by rw [show 148 - 143 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨129, by decide, by decide, by rw [show 149 - 129 = 20 by rfl, s20]; norm_num⟩
  · exact ⟨142, by decide, by decide, by rw [show 150 - 142 = 8 by rfl, s8]; norm_num⟩
  · exact ⟨150, by decide, by decide, by rw [show 151 - 150 = 1 by rfl, s1]; norm_num⟩
  · exact ⟨147, by decide, by decide, by rw [show 152 - 147 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨150, by decide, by decide, by rw [show 153 - 150 = 3 by rfl, s3]; norm_num⟩
  · exact ⟨150, by decide, by decide, by rw [show 154 - 150 = 4 by rfl, s4]; norm_num⟩
  · exact ⟨149, by decide, by decide, by rw [show 155 - 149 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨154, by decide, by decide, by rw [show 156 - 154 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨132, by decide, by decide, by rw [show 157 - 132 = 25 by rfl, s25]; norm_num⟩
  · exact ⟨102, by decide, by decide, by rw [show 158 - 102 = 56 by rfl, s56]; norm_num⟩
  · exact ⟨150, by decide, by decide, by rw [show 159 - 150 = 9 by rfl, s9]; norm_num⟩
  · exact ⟨156, by decide, by decide, by rw [show 160 - 156 = 4 by rfl, s4]; norm_num⟩
  · exact ⟨147, by decide, by decide, by rw [show 161 - 147 = 14 by rfl, s14]; norm_num⟩
  · exact ⟨156, by decide, by decide, by rw [show 162 - 156 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨140, by decide, by decide, by rw [show 163 - 140 = 23 by rfl, s23]; norm_num⟩
  · exact ⟨156, by decide, by decide, by rw [show 164 - 156 = 8 by rfl, s8]; norm_num⟩
  · exact ⟨156, by decide, by decide, by rw [show 165 - 156 = 9 by rfl, s9]; norm_num⟩
  · exact ⟨153, by decide, by decide, by rw [show 166 - 153 = 13 by rfl, s13]; norm_num⟩
  · exact ⟨161, by decide, by decide, by rw [show 167 - 161 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨165, by decide, by decide, by rw [show 168 - 165 = 3 by rfl, s3]; norm_num⟩
  · exact ⟨150, by decide, by decide, by rw [show 169 - 150 = 19 by rfl, s19]; norm_num⟩
  · exact ⟨150, by decide, by decide, by rw [show 170 - 150 = 20 by rfl, s20]; norm_num⟩
  · exact ⟨157, by decide, by decide, by rw [show 171 - 157 = 14 by rfl, s14]; norm_num⟩
  · exact ⟨165, by decide, by decide, by rw [show 172 - 165 = 7 by rfl, s7]; norm_num⟩
  · exact ⟨133, by decide, by decide, by rw [show 173 - 133 = 40 by rfl, s40]; norm_num⟩
  · exact ⟨150, by decide, by decide, by rw [show 174 - 150 = 24 by rfl, s24]; norm_num⟩
  · exact ⟨170, by decide, by decide, by rw [show 175 - 170 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨174, by decide, by decide, by rw [show 176 - 174 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨172, by decide, by decide, by rw [show 177 - 172 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨170, by decide, by decide, by rw [show 178 - 170 = 8 by rfl, s8]; norm_num⟩
  · exact ⟨157, by decide, by decide, by rw [show 179 - 157 = 22 by rfl, s22]; norm_num⟩
  · exact ⟨175, by decide, by decide, by rw [show 180 - 175 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨180, by decide, by decide, by rw [show 181 - 180 = 1 by rfl, s1]; norm_num⟩
  · exact ⟨177, by decide, by decide, by rw [show 182 - 177 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨171, by decide, by decide, by rw [show 183 - 171 = 12 by rfl, s12]; norm_num⟩
  · exact ⟨165, by decide, by decide, by rw [show 184 - 165 = 19 by rfl, s19]; norm_num⟩
  · exact ⟨174, by decide, by decide, by rw [show 185 - 174 = 11 by rfl, s11]; norm_num⟩
  · exact ⟨176, by decide, by decide, by rw [show 186 - 176 = 10 by rfl, s10]; norm_num⟩
  · exact ⟨182, by decide, by decide, by rw [show 187 - 182 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨150, by decide, by decide, by rw [show 188 - 150 = 38 by rfl, s38]; norm_num⟩
  · exact ⟨180, by decide, by decide, by rw [show 189 - 180 = 9 by rfl, s9]; norm_num⟩
  · exact ⟨186, by decide, by decide, by rw [show 190 - 186 = 4 by rfl, s4]; norm_num⟩
  · exact ⟨181, by decide, by decide, by rw [show 191 - 181 = 10 by rfl, s10]; norm_num⟩
  · exact ⟨190, by decide, by decide, by rw [show 192 - 190 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨192, by decide, by decide, by rw [show 193 - 192 = 1 by rfl, s1]; norm_num⟩
  · exact ⟨186, by decide, by decide, by rw [show 194 - 186 = 8 by rfl, s8]; norm_num⟩
  · exact ⟨189, by decide, by decide, by rw [show 195 - 189 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨177, by decide, by decide, by rw [show 196 - 177 = 19 by rfl, s19]; norm_num⟩
  · exact ⟨192, by decide, by decide, by rw [show 197 - 192 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨181, by decide, by decide, by rw [show 198 - 181 = 17 by rfl, s17]; norm_num⟩
  · exact ⟨198, by decide, by decide, by rw [show 199 - 198 = 1 by rfl, s1]; norm_num⟩
  · exact ⟨189, by decide, by decide, by rw [show 200 - 189 = 11 by rfl, s11]; norm_num⟩
  · exact ⟨195, by decide, by decide, by rw [show 201 - 195 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨200, by decide, by decide, by rw [show 202 - 200 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨156, by decide, by decide, by rw [show 203 - 156 = 47 by rfl, s47]; norm_num⟩
  · exact ⟨182, by decide, by decide, by rw [show 204 - 182 = 22 by rfl, s22]; norm_num⟩
  · exact ⟨192, by decide, by decide, by rw [show 205 - 192 = 13 by rfl, s13]; norm_num⟩
  · exact ⟨198, by decide, by decide, by rw [show 206 - 198 = 8 by rfl, s8]; norm_num⟩
  · exact ⟨185, by decide, by decide, by rw [show 207 - 185 = 22 by rfl, s22]; norm_num⟩
  · exact ⟨206, by decide, by decide, by rw [show 208 - 206 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨199, by decide, by decide, by rw [show 209 - 199 = 10 by rfl, s10]; norm_num⟩
  · exact ⟨207, by decide, by decide, by rw [show 210 - 207 = 3 by rfl, s3]; norm_num⟩
  · exact ⟨159, by decide, by decide, by rw [show 211 - 159 = 52 by rfl, s52]; norm_num⟩
  · exact ⟨138, by decide, by decide, by rw [show 212 - 138 = 74 by rfl, s74]; norm_num⟩
  · exact ⟨196, by decide, by decide, by rw [show 213 - 196 = 17 by rfl, s17]; norm_num⟩
  · exact ⟨204, by decide, by decide, by rw [show 214 - 204 = 10 by rfl, s10]; norm_num⟩
  · exact ⟨200, by decide, by decide, by rw [show 215 - 200 = 15 by rfl, s15]; norm_num⟩
  · exact ⟨214, by decide, by decide, by rw [show 216 - 214 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨188, by decide, by decide, by rw [show 217 - 188 = 29 by rfl, s29]; norm_num⟩
  · exact ⟨213, by decide, by decide, by rw [show 218 - 213 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨210, by decide, by decide, by rw [show 219 - 210 = 9 by rfl, s9]; norm_num⟩
  · exact ⟨215, by decide, by decide, by rw [show 220 - 215 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨207, by decide, by decide, by rw [show 221 - 207 = 14 by rfl, s14]; norm_num⟩
  · exact ⟨220, by decide, by decide, by rw [show 222 - 220 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨200, by decide, by decide, by rw [show 223 - 200 = 23 by rfl, s23]; norm_num⟩
  · exact ⟨214, by decide, by decide, by rw [show 224 - 214 = 10 by rfl, s10]; norm_num⟩
  · exact ⟨220, by decide, by decide, by rw [show 225 - 220 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨182, by decide, by decide, by rw [show 226 - 182 = 44 by rfl, s44]; norm_num⟩
  · exact ⟨216, by decide, by decide, by rw [show 227 - 216 = 11 by rfl, s11]; norm_num⟩
  · exact ⟨220, by decide, by decide, by rw [show 228 - 220 = 8 by rfl, s8]; norm_num⟩
  · exact ⟨228, by decide, by decide, by rw [show 229 - 228 = 1 by rfl, s1]; norm_num⟩
  · exact ⟨224, by decide, by decide, by rw [show 230 - 224 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨219, by decide, by decide, by rw [show 231 - 219 = 12 by rfl, s12]; norm_num⟩
  · exact ⟨226, by decide, by decide, by rw [show 232 - 226 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨218, by decide, by decide, by rw [show 233 - 218 = 15 by rfl, s15]; norm_num⟩
  · exact ⟨226, by decide, by decide, by rw [show 234 - 226 = 8 by rfl, s8]; norm_num⟩
  · exact ⟨225, by decide, by decide, by rw [show 235 - 225 = 10 by rfl, s10]; norm_num⟩
  · exact ⟨210, by decide, by decide, by rw [show 236 - 210 = 26 by rfl, s26]; norm_num⟩
  · exact ⟨226, by decide, by decide, by rw [show 237 - 226 = 11 by rfl, s11]; norm_num⟩
  · exact ⟨209, by decide, by decide, by rw [show 238 - 209 = 29 by rfl, s29]; norm_num⟩
  · exact ⟨210, by decide, by decide, by rw [show 239 - 210 = 29 by rfl, s29]; norm_num⟩
  · exact ⟨220, by decide, by decide, by rw [show 240 - 220 = 20 by rfl, s20]; norm_num⟩
  · exact ⟨240, by decide, by decide, by rw [show 241 - 240 = 1 by rfl, s1]; norm_num⟩
  · exact ⟨225, by decide, by decide, by rw [show 242 - 225 = 17 by rfl, s17]; norm_num⟩
  · exact ⟨238, by decide, by decide, by rw [show 243 - 238 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨236, by decide, by decide, by rw [show 244 - 236 = 8 by rfl, s8]; norm_num⟩
  · exact ⟨235, by decide, by decide, by rw [show 245 - 235 = 10 by rfl, s10]; norm_num⟩
  · exact ⟨234, by decide, by decide, by rw [show 246 - 234 = 12 by rfl, s12]; norm_num⟩
  · exact ⟨242, by decide, by decide, by rw [show 247 - 242 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨231, by decide, by decide, by rw [show 248 - 231 = 17 by rfl, s17]; norm_num⟩
  · exact ⟨240, by decide, by decide, by rw [show 249 - 240 = 9 by rfl, s9]; norm_num⟩
  · exact ⟨246, by decide, by decide, by rw [show 250 - 246 = 4 by rfl, s4]; norm_num⟩
  · exact ⟨241, by decide, by decide, by rw [show 251 - 241 = 10 by rfl, s10]; norm_num⟩
  · exact ⟨247, by decide, by decide, by rw [show 252 - 247 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨248, by decide, by decide, by rw [show 253 - 248 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨195, by decide, by decide, by rw [show 254 - 195 = 59 by rfl, s59]; norm_num⟩
  · exact ⟨234, by decide, by decide, by rw [show 255 - 234 = 21 by rfl, s21]; norm_num⟩
  · exact ⟨250, by decide, by decide, by rw [show 256 - 250 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨223, by decide, by decide, by rw [show 257 - 223 = 34 by rfl, s34]; norm_num⟩
  · exact ⟨255, by decide, by decide, by rw [show 258 - 255 = 3 by rfl, s3]; norm_num⟩
  · exact ⟨249, by decide, by decide, by rw [show 259 - 249 = 10 by rfl, s10]; norm_num⟩
  · exact ⟨245, by decide, by decide, by rw [show 260 - 245 = 15 by rfl, s15]; norm_num⟩
  · exact ⟨258, by decide, by decide, by rw [show 261 - 258 = 3 by rfl, s3]; norm_num⟩
  · exact ⟨221, by decide, by decide, by rw [show 262 - 221 = 41 by rfl, s41]; norm_num⟩
  · exact ⟨204, by decide, by decide, by rw [show 263 - 204 = 59 by rfl, s59]; norm_num⟩
  · exact ⟨228, by decide, by decide, by rw [show 264 - 228 = 36 by rfl, s36]; norm_num⟩
  · exact ⟨252, by decide, by decide, by rw [show 265 - 252 = 13 by rfl, s13]; norm_num⟩
  · exact ⟨260, by decide, by decide, by rw [show 266 - 260 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨245, by decide, by decide, by rw [show 267 - 245 = 22 by rfl, s22]; norm_num⟩
  · exact ⟨261, by decide, by decide, by rw [show 268 - 261 = 7 by rfl, s7]; norm_num⟩
  · exact ⟨249, by decide, by decide, by rw [show 269 - 249 = 20 by rfl, s20]; norm_num⟩
  · exact ⟨264, by decide, by decide, by rw [show 270 - 264 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨270, by decide, by decide, by rw [show 271 - 270 = 1 by rfl, s1]; norm_num⟩
  · exact ⟨270, by decide, by decide, by rw [show 272 - 270 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨268, by decide, by decide, by rw [show 273 - 268 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨255, by decide, by decide, by rw [show 274 - 255 = 19 by rfl, s19]; norm_num⟩
  · exact ⟨270, by decide, by decide, by rw [show 275 - 270 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨274, by decide, by decide, by rw [show 276 - 274 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨271, by decide, by decide, by rw [show 277 - 271 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨276, by decide, by decide, by rw [show 278 - 276 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨265, by decide, by decide, by rw [show 279 - 265 = 14 by rfl, s14]; norm_num⟩
  · exact ⟨276, by decide, by decide, by rw [show 280 - 276 = 4 by rfl, s4]; norm_num⟩
  · exact ⟨275, by decide, by decide, by rw [show 281 - 275 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨271, by decide, by decide, by rw [show 282 - 271 = 11 by rfl, s11]; norm_num⟩
  · exact ⟨282, by decide, by decide, by rw [show 283 - 282 = 1 by rfl, s1]; norm_num⟩
  · exact ⟨274, by decide, by decide, by rw [show 284 - 274 = 10 by rfl, s10]; norm_num⟩
  · exact ⟨239, by decide, by decide, by rw [show 285 - 239 = 46 by rfl, s46]; norm_num⟩
  · exact ⟨280, by decide, by decide, by rw [show 286 - 280 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨281, by decide, by decide, by rw [show 287 - 281 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨286, by decide, by decide, by rw [show 288 - 286 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨279, by decide, by decide, by rw [show 289 - 279 = 10 by rfl, s10]; norm_num⟩
  · exact ⟨282, by decide, by decide, by rw [show 290 - 282 = 8 by rfl, s8]; norm_num⟩
  · exact ⟨288, by decide, by decide, by rw [show 291 - 288 = 3 by rfl, s3]; norm_num⟩
  · exact ⟨287, by decide, by decide, by rw [show 292 - 287 = 5 by rfl, s5]; norm_num⟩
  · exact ⟨276, by decide, by decide, by rw [show 293 - 276 = 17 by rfl, s17]; norm_num⟩
  · exact ⟨265, by decide, by decide, by rw [show 294 - 265 = 29 by rfl, s29]; norm_num⟩
  · exact ⟨289, by decide, by decide, by rw [show 295 - 289 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨294, by decide, by decide, by rw [show 296 - 294 = 2 by rfl, s2]; norm_num⟩
  · exact ⟨283, by decide, by decide, by rw [show 297 - 283 = 14 by rfl, s14]; norm_num⟩
  · exact ⟨283, by decide, by decide, by rw [show 298 - 283 = 15 by rfl, s15]; norm_num⟩
  · exact ⟨279, by decide, by decide, by rw [show 299 - 279 = 20 by rfl, s20]; norm_num⟩
  · exact ⟨294, by decide, by decide, by rw [show 300 - 294 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨295, by decide, by decide, by rw [show 301 - 295 = 6 by rfl, s6]; norm_num⟩
  · exact ⟨255, by decide, by decide, by rw [show 302 - 255 = 47 by rfl, s47]; norm_num⟩
  · exact ⟨298, by decide, by decide, by rw [show 303 - 298 = 5 by rfl, s5]; norm_num⟩
