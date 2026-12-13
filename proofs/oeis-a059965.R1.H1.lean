import OMAReductions.R_oeis_a059965_R1

theorem OMA.solution : OMA.R_oeis_a059965_R1.H1 := by
  intro n hhi hlo
  by_cases _hm_6_250 : n ≤ 128
  ·
    by_cases _hm_6_128 : n ≤ 67
    ·
      by_cases _hm_6_67 : n ≤ 36
      ·
        by_cases _hm_6_36 : n ≤ 21
        ·
          have _hlo : 6 ≤ n := by omega
          have _hhi : n ≤ 21 := by omega
          interval_cases n
          · exact ⟨2, 2, 2, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 3, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 3, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 5, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 5, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 7, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 7, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 7, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 7, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 11, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 11, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 13, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 13, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 13, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 13, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 17, by norm_num, by norm_num, by norm_num, by decide⟩
        ·
          have _hlo : 22 ≤ n := by omega
          have _hhi : n ≤ 36 := by omega
          interval_cases n
          · exact ⟨2, 3, 17, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 19, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 19, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 19, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 19, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 23, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 23, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 23, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 23, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 5, 23, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 7, 23, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 29, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 29, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 31, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 31, by norm_num, by norm_num, by norm_num, by decide⟩
      ·
        by_cases _hm_37_67 : n ≤ 52
        ·
          have _hlo : 37 ≤ n := by omega
          have _hhi : n ≤ 52 := by omega
          interval_cases n
          · exact ⟨3, 3, 31, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 31, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 5, 31, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 7, 31, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 37, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 37, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 37, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 37, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 41, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 41, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 43, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 43, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 43, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 43, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 47, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 47, by norm_num, by norm_num, by norm_num, by decide⟩
        ·
          have _hlo : 53 ≤ n := by omega
          have _hhi : n ≤ 67 := by omega
          interval_cases n
          · exact ⟨3, 3, 47, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 47, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 5, 47, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 7, 47, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 53, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 53, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 53, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 53, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 5, 53, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 7, 53, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 59, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 59, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 61, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 61, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 61, by norm_num, by norm_num, by norm_num, by decide⟩
    ·
      by_cases _hm_68_128 : n ≤ 98
      ·
        by_cases _hm_68_98 : n ≤ 83
        ·
          have _hlo : 68 ≤ n := by omega
          have _hhi : n ≤ 83 := by omega
          interval_cases n
          · exact ⟨2, 5, 61, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 5, 61, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 7, 61, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 67, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 67, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 67, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 67, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 71, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 71, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 73, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 73, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 73, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 73, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 5, 73, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 7, 73, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 79, by norm_num, by norm_num, by norm_num, by decide⟩
        ·
          have _hlo : 84 ≤ n := by omega
          have _hhi : n ≤ 98 := by omega
          interval_cases n
          · exact ⟨2, 3, 79, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 79, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 79, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 83, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 83, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 83, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 83, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 5, 83, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 7, 83, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 89, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 89, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 89, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 89, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 5, 89, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 7, 89, by norm_num, by norm_num, by norm_num, by decide⟩
      ·
        by_cases _hm_99_128 : n ≤ 113
        ·
          have _hlo : 99 ≤ n := by omega
          have _hhi : n ≤ 113 := by omega
          interval_cases n
          · exact ⟨3, 7, 89, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 19, 79, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 97, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 97, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 97, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 97, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 101, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 101, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 103, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 103, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 103, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 103, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 107, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 107, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 109, by norm_num, by norm_num, by norm_num, by decide⟩
        ·
          have _hlo : 114 ≤ n := by omega
          have _hhi : n ≤ 128 := by omega
          interval_cases n
          · exact ⟨2, 3, 109, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 109, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 109, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 113, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 113, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 113, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 113, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 5, 113, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 7, 113, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 7, 113, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 13, 109, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 13, 109, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 11, 113, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 11, 113, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 13, 113, by norm_num, by norm_num, by norm_num, by decide⟩
  ·
    by_cases _hm_129_250 : n ≤ 189
    ·
      by_cases _hm_129_189 : n ≤ 159
      ·
        by_cases _hm_129_159 : n ≤ 144
        ·
          have _hlo : 129 ≤ n := by omega
          have _hhi : n ≤ 144 := by omega
          interval_cases n
          · exact ⟨3, 13, 113, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 19, 109, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 127, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 127, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 127, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 127, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 131, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 131, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 131, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 131, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 5, 131, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 7, 131, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 137, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 137, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 139, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 139, by norm_num, by norm_num, by norm_num, by decide⟩
        ·
          have _hlo : 145 ≤ n := by omega
          have _hhi : n ≤ 159 := by omega
          interval_cases n
          · exact ⟨3, 3, 139, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 139, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 5, 139, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 7, 139, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 7, 139, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 11, 137, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 11, 137, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 11, 139, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 149, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 149, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 151, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 151, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 151, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 151, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 5, 151, by norm_num, by norm_num, by norm_num, by decide⟩
      ·
        by_cases _hm_160_189 : n ≤ 174
        ·
          have _hlo : 160 ≤ n := by omega
          have _hhi : n ≤ 174 := by omega
          interval_cases n
          · exact ⟨2, 7, 151, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 157, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 157, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 157, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 157, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 5, 157, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 7, 157, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 163, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 163, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 163, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 163, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 167, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 167, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 167, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 167, by norm_num, by norm_num, by norm_num, by decide⟩
        ·
          have _hlo : 175 ≤ n := by omega
          have _hhi : n ≤ 189 := by omega
          interval_cases n
          · exact ⟨3, 5, 167, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 7, 167, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 173, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 173, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 173, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 173, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 5, 173, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 7, 173, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 179, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 179, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 181, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 181, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 181, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 181, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 5, 181, by norm_num, by norm_num, by norm_num, by decide⟩
    ·
      by_cases _hm_190_250 : n ≤ 220
      ·
        by_cases _hm_190_220 : n ≤ 205
        ·
          have _hlo : 190 ≤ n := by omega
          have _hhi : n ≤ 205 := by omega
          interval_cases n
          · exact ⟨2, 7, 181, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 7, 181, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 11, 179, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 11, 179, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 11, 181, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 191, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 191, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 193, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 193, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 193, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 193, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 197, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 197, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 199, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 199, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 199, by norm_num, by norm_num, by norm_num, by decide⟩
        ·
          have _hlo : 206 ≤ n := by omega
          have _hhi : n ≤ 220 := by omega
          interval_cases n
          · exact ⟨2, 5, 199, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 5, 199, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 7, 199, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 7, 199, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 11, 197, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 11, 197, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 11, 199, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 11, 199, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 13, 199, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 211, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 211, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 211, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 211, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 5, 211, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 7, 211, by norm_num, by norm_num, by norm_num, by decide⟩
      ·
        by_cases _hm_221_250 : n ≤ 235
        ·
          have _hlo : 221 ≤ n := by omega
          have _hhi : n ≤ 235 := by omega
          interval_cases n
          · exact ⟨3, 7, 211, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 23, 197, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 23, 197, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 11, 211, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 11, 211, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 13, 211, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 223, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 223, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 223, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 223, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 227, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 227, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 229, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 229, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 229, by norm_num, by norm_num, by norm_num, by decide⟩
        ·
          have _hlo : 236 ≤ n := by omega
          have _hhi : n ≤ 250 := by omega
          interval_cases n
          · exact ⟨2, 5, 229, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 233, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 233, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 233, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 233, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 5, 233, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 7, 233, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 239, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 239, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 2, 241, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 3, 241, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 3, 241, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 5, 241, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨3, 5, 241, by norm_num, by norm_num, by norm_num, by decide⟩
          · exact ⟨2, 7, 241, by norm_num, by norm_num, by norm_num, by decide⟩
