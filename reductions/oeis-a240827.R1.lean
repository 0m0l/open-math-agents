import OMAStatements.S_oeis_a240827

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

open OMA.S_oeis_a240827

private def cand (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n ≤ 6 then n
  else
    let u := cand (n - 3)
    let v := cand (n - 6)
    if _h : (0 < u ∧ u < n) ∧ (0 < v ∧ v < n) then
      cand (n - u) + cand (n - v)
    else 0
termination_by n
decreasing_by all_goals omega

private lemma cand_base {n : ℕ} (hn1 : 1 ≤ n) (hn6 : n ≤ 6) : cand n = n := by
  rw [cand]
  simp [show n ≠ 0 by omega, hn6]

private lemma cand_step_of_bounds {n : ℕ} (hn7 : 7 ≤ n)
    (hu : 0 < cand (n - 3) ∧ cand (n - 3) < n)
    (hv : 0 < cand (n - 6) ∧ cand (n - 6) < n) :
    cand n = cand (n - cand (n - 3)) + cand (n - cand (n - 6)) := by
  conv_lhs => rw [cand]
  simp only [show n ≠ 0 by omega, show ¬(n ≤ 6) by omega, ite_false]
  exact dif_pos ⟨hu, hv⟩

private def candTable (n : ℕ) : ℕ :=
  if n < 150 then
    if n < 75 then
      if n < 37 then
        if n < 18 then
          if n < 9 then
            if n < 4 then
              if n < 2 then
                if n < 1 then
                  0
                else
                  1
              else
                if n < 3 then
                  2
                else
                  3
            else
              if n < 6 then
                if n < 5 then
                  4
                else
                  5
              else
                if n < 7 then
                  6
                else
                  if n < 8 then
                    9
                  else
                    9
          else
            if n < 13 then
              if n < 11 then
                if n < 10 then
                  9
                else
                  7
              else
                if n < 12 then
                  8
                else
                  9
            else
              if n < 15 then
                if n < 14 then
                  10
                else
                  11
              else
                if n < 16 then
                  12
                else
                  if n < 17 then
                    15
                  else
                    15
        else
          if n < 27 then
            if n < 22 then
              if n < 20 then
                if n < 19 then
                  15
                else
                  13
              else
                if n < 21 then
                  14
                else
                  15
            else
              if n < 24 then
                if n < 23 then
                  18
                else
                  18
              else
                if n < 25 then
                  18
                else
                  if n < 26 then
                    18
                  else
                    18
          else
            if n < 32 then
              if n < 29 then
                if n < 28 then
                  18
                else
                  14
              else
                if n < 30 then
                  16
                else
                  if n < 31 then
                    18
                  else
                    25
            else
              if n < 34 then
                if n < 33 then
                  26
                else
                  24
              else
                if n < 35 then
                  23
                else
                  if n < 36 then
                    22
                  else
                    24
      else
        if n < 56 then
          if n < 46 then
            if n < 41 then
              if n < 39 then
                if n < 38 then
                  20
                else
                  24
              else
                if n < 40 then
                  24
                else
                  29
            else
              if n < 43 then
                if n < 42 then
                  28
                else
                  30
              else
                if n < 44 then
                  29
                else
                  if n < 45 then
                    29
                  else
                    27
          else
            if n < 51 then
              if n < 48 then
                if n < 47 then
                  30
                else
                  28
              else
                if n < 49 then
                  30
                else
                  if n < 50 then
                    27
                  else
                    33
            else
              if n < 53 then
                if n < 52 then
                  33
                else
                  36
              else
                if n < 54 then
                  32
                else
                  if n < 55 then
                    33
                  else
                    27
        else
          if n < 65 then
            if n < 60 then
              if n < 58 then
                if n < 57 then
                  36
                else
                  36
              else
                if n < 59 then
                  43
                else
                  36
            else
              if n < 62 then
                if n < 61 then
                  36
                else
                  38
              else
                if n < 63 then
                  36
                else
                  if n < 64 then
                    36
                  else
                    33
          else
            if n < 70 then
              if n < 67 then
                if n < 66 then
                  32
                else
                  36
              else
                if n < 68 then
                  39
                else
                  if n < 69 then
                    50
                  else
                    48
            else
              if n < 72 then
                if n < 71 then
                  45
                else
                  39
              else
                if n < 73 then
                  42
                else
                  if n < 74 then
                    37
                  else
                    40
    else
      if n < 112 then
        if n < 93 then
          if n < 84 then
            if n < 79 then
              if n < 77 then
                if n < 76 then
                  42
                else
                  49
              else
                if n < 78 then
                  44
                else
                  48
            else
              if n < 81 then
                if n < 80 then
                  48
                else
                  53
              else
                if n < 82 then
                  48
                else
                  if n < 83 then
                    47
                  else
                    42
          else
            if n < 88 then
              if n < 86 then
                if n < 85 then
                  48
                else
                  44
              else
                if n < 87 then
                  53
                else
                  48
            else
              if n < 90 then
                if n < 89 then
                  57
                else
                  52
              else
                if n < 91 then
                  60
                else
                  if n < 92 then
                    51
                  else
                    53
        else
          if n < 102 then
            if n < 97 then
              if n < 95 then
                if n < 94 then
                  51
                else
                  49
              else
                if n < 96 then
                  59
                else
                  51
            else
              if n < 99 then
                if n < 98 then
                  60
                else
                  51
              else
                if n < 100 then
                  60
                else
                  if n < 101 then
                    62
                  else
                    63
          else
            if n < 107 then
              if n < 104 then
                if n < 103 then
                  63
                else
                  57
              else
                if n < 105 then
                  60
                else
                  if n < 106 then
                    57
                  else
                    56
            else
              if n < 109 then
                if n < 108 then
                  57
                else
                  60
              else
                if n < 110 then
                  68
                else
                  if n < 111 then
                    65
                  else
                    66
      else
        if n < 131 then
          if n < 121 then
            if n < 116 then
              if n < 114 then
                if n < 113 then
                  65
                else
                  66
              else
                if n < 115 then
                  63
                else
                  61
            else
              if n < 118 then
                if n < 117 then
                  66
                else
                  66
              else
                if n < 119 then
                  68
                else
                  if n < 120 then
                    64
                  else
                    69
          else
            if n < 126 then
              if n < 123 then
                if n < 122 then
                  68
                else
                  79
              else
                if n < 124 then
                  69
                else
                  if n < 125 then
                    72
                  else
                    68
            else
              if n < 128 then
                if n < 127 then
                  72
                else
                  63
              else
                if n < 129 then
                  63
                else
                  if n < 130 then
                    72
                  else
                    82
        else
          if n < 140 then
            if n < 135 then
              if n < 133 then
                if n < 132 then
                  86
                else
                  72
              else
                if n < 134 then
                  78
                else
                  69
            else
              if n < 137 then
                if n < 136 then
                  72
                else
                  76
              else
                if n < 138 then
                  83
                else
                  if n < 139 then
                    72
                  else
                    74
          else
            if n < 145 then
              if n < 142 then
                if n < 141 then
                  75
                else
                  96
              else
                if n < 143 then
                  86
                else
                  if n < 144 then
                    86
                  else
                    72
            else
              if n < 147 then
                if n < 146 then
                  75
                else
                  75
              else
                if n < 148 then
                  75
                else
                  if n < 149 then
                    73
                  else
                    76
  else
    if n < 225 then
      if n < 187 then
        if n < 168 then
          if n < 159 then
            if n < 154 then
              if n < 152 then
                if n < 151 then
                  90
                else
                  97
              else
                if n < 153 then
                  93
                else
                  84
            else
              if n < 156 then
                if n < 155 then
                  84
                else
                  84
              else
                if n < 157 then
                  78
                else
                  if n < 158 then
                    73
                  else
                    72
          else
            if n < 163 then
              if n < 161 then
                if n < 160 then
                  90
                else
                  97
              else
                if n < 162 then
                  96
                else
                  90
            else
              if n < 165 then
                if n < 164 then
                  96
                else
                  103
              else
                if n < 166 then
                  84
                else
                  if n < 167 then
                    93
                  else
                    72
        else
          if n < 177 then
            if n < 172 then
              if n < 170 then
                if n < 169 then
                  96
                else
                  86
              else
                if n < 171 then
                  90
                else
                  90
            else
              if n < 174 then
                if n < 173 then
                  101
                else
                  105
              else
                if n < 175 then
                  96
                else
                  if n < 176 then
                    92
                  else
                    92
          else
            if n < 182 then
              if n < 179 then
                if n < 178 then
                  96
                else
                  97
              else
                if n < 180 then
                  88
                else
                  if n < 181 then
                    96
                  else
                    100
            else
              if n < 184 then
                if n < 183 then
                  109
                else
                  96
              else
                if n < 185 then
                  96
                else
                  if n < 186 then
                    109
                  else
                    120
      else
        if n < 206 then
          if n < 196 then
            if n < 191 then
              if n < 189 then
                if n < 188 then
                  99
                else
                  96
              else
                if n < 190 then
                  99
                else
                  100
            else
              if n < 193 then
                if n < 192 then
                  106
                else
                  93
              else
                if n < 194 then
                  100
                else
                  if n < 195 then
                    108
                  else
                    114
          else
            if n < 201 then
              if n < 198 then
                if n < 197 then
                  102
                else
                  103
              else
                if n < 199 then
                  105
                else
                  if n < 200 then
                    120
                  else
                    113
            else
              if n < 203 then
                if n < 202 then
                  99
                else
                  109
              else
                if n < 204 then
                  122
                else
                  if n < 205 then
                    117
                  else
                    95
        else
          if n < 215 then
            if n < 210 then
              if n < 208 then
                if n < 207 then
                  99
                else
                  120
              else
                if n < 209 then
                  126
                else
                  113
            else
              if n < 212 then
                if n < 211 then
                  111
                else
                  110
              else
                if n < 213 then
                  126
                else
                  if n < 214 then
                    114
                  else
                    117
          else
            if n < 220 then
              if n < 217 then
                if n < 216 then
                  115
                else
                  120
              else
                if n < 218 then
                  119
                else
                  if n < 219 then
                    110
                  else
                    117
            else
              if n < 222 then
                if n < 221 then
                  120
                else
                  122
              else
                if n < 223 then
                  120
                else
                  if n < 224 then
                    117
                  else
                    126
    else
      if n < 263 then
        if n < 244 then
          if n < 234 then
            if n < 229 then
              if n < 227 then
                if n < 226 then
                  117
                else
                  124
              else
                if n < 228 then
                  120
                else
                  126
            else
              if n < 231 then
                if n < 230 then
                  122
                else
                  125
              else
                if n < 232 then
                  120
                else
                  if n < 233 then
                    125
                  else
                    126
          else
            if n < 239 then
              if n < 236 then
                if n < 235 then
                  123
                else
                  131
              else
                if n < 237 then
                  131
                else
                  if n < 238 then
                    129
                  else
                    123
            else
              if n < 241 then
                if n < 240 then
                  126
                else
                  132
              else
                if n < 242 then
                  133
                else
                  if n < 243 then
                    132
                  else
                    129
        else
          if n < 253 then
            if n < 248 then
              if n < 246 then
                if n < 245 then
                  134
                else
                  130
              else
                if n < 247 then
                  129
                else
                  129
            else
              if n < 250 then
                if n < 249 then
                  134
                else
                  138
              else
                if n < 251 then
                  134
                else
                  if n < 252 then
                    134
                  else
                    132
          else
            if n < 258 then
              if n < 255 then
                if n < 254 then
                  136
                else
                  138
              else
                if n < 256 then
                  135
                else
                  if n < 257 then
                    148
                  else
                    133
            else
              if n < 260 then
                if n < 259 then
                  141
                else
                  135
              else
                if n < 261 then
                  142
                else
                  if n < 262 then
                    141
                  else
                    126
      else
        if n < 282 then
          if n < 272 then
            if n < 267 then
              if n < 265 then
                if n < 264 then
                  150
                else
                  138
              else
                if n < 266 then
                  156
                else
                  138
            else
              if n < 269 then
                if n < 268 then
                  144
                else
                  151
              else
                if n < 270 then
                  150
                else
                  if n < 271 then
                    144
                  else
                    130
          else
            if n < 277 then
              if n < 274 then
                if n < 273 then
                  148
                else
                  144
              else
                if n < 275 then
                  141
                else
                  if n < 276 then
                    131
                  else
                    144
            else
              if n < 279 then
                if n < 278 then
                  151
                else
                  157
              else
                if n < 280 then
                  144
                else
                  if n < 281 then
                    146
                  else
                    162
        else
          if n < 291 then
            if n < 286 then
              if n < 284 then
                if n < 283 then
                  144
                else
                  155
              else
                if n < 285 then
                  142
                else
                  192
            else
              if n < 288 then
                if n < 287 then
                  161
                else
                  143
              else
                if n < 289 then
                  123
                else
                  if n < 290 then
                    132
                  else
                    148
          else
            if n < 296 then
              if n < 293 then
                if n < 292 then
                  156
                else
                  183
              else
                if n < 294 then
                  165
                else
                  if n < 295 then
                    162
                  else
                    161
            else
              if n < 298 then
                if n < 297 then
                  159
                else
                  168
              else
                if n < 299 then
                  144
                else
                  if n < 300 then
                    144
                  else
                    144

private lemma candTable_check :
    (candTable 0 = 0 ∧ candTable 1 = 1 ∧ candTable 2 = 2 ∧ candTable 3 = 3 ∧
      candTable 4 = 4 ∧ candTable 5 = 5 ∧ candTable 6 = 6) ∧
    ∀ q : Fin 16, ∀ r : Fin 20,
      let m := 20 * q.1 + r.1
      7 ≤ m → m ≤ 300 →
        0 < candTable (m - 3) ∧ candTable (m - 3) < m ∧
        0 < candTable (m - 6) ∧ candTable (m - 6) < m ∧
        0 < candTable m ∧
        candTable m =
          candTable (m - candTable (m - 3)) + candTable (m - candTable (m - 6)) := by
  decide

private lemma candTable_step {n : ℕ} (hn7 : 7 ≤ n) (hn300 : n ≤ 300) :
    0 < candTable (n - 3) ∧ candTable (n - 3) < n ∧
    0 < candTable (n - 6) ∧ candTable (n - 6) < n ∧
    0 < candTable n ∧
    candTable n =
      candTable (n - candTable (n - 3)) + candTable (n - candTable (n - 6)) := by
  have h := candTable_check.2 ⟨n / 20, by omega⟩ ⟨n % 20, by omega⟩
  dsimp only at h
  rw [show 20 * (n / 20) + n % 20 = n by omega] at h
  exact h hn7 hn300

private lemma cand_eq_table (n : ℕ) (hn : n ≤ 300) : cand n = candTable n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst hn0; rw [cand]; decide
    · by_cases hn6 : n ≤ 6
      · interval_cases n <;> (rw [cand]; decide)
      · have hchk := candTable_step (by omega) hn
        have ih3 : cand (n - 3) = candTable (n - 3) := ih (n - 3) (by omega) (by omega)
        have ih6 : cand (n - 6) = candTable (n - 6) := ih (n - 6) (by omega) (by omega)
        have hu : 0 < cand (n - 3) ∧ cand (n - 3) < n := by rw [ih3]; exact ⟨hchk.1, hchk.2.1⟩
        have hv : 0 < cand (n - 6) ∧ cand (n - 6) < n := by rw [ih6]; exact ⟨hchk.2.2.1, hchk.2.2.2.1⟩
        rw [cand_step_of_bounds (by omega) hu hv, ih3, ih6,
            ih (n - candTable (n - 3)) (by omega) (by omega),
            ih (n - candTable (n - 6)) (by omega) (by omega),
            ← hchk.2.2.2.2.2]

private lemma q_pos_of_hofstadter {q : ℕ → ℕ}
    (hq1 : q 1 = 1) (hq2 : q 2 = 2)
    (hq : ∀ k : ℕ, 3 ≤ k →
      q (k - 1) < k ∧ q (k - 2) < k ∧
      q k = q (k - q (k - 1)) + q (k - q (k - 2))) :
    ∀ k : ℕ, 1 ≤ k → 1 ≤ q k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk1
    by_cases hk2 : k ≤ 2
    · interval_cases k <;> omega
    · obtain ⟨hlt1, _, hrec⟩ := hq k (by omega)
      have hp1 : 1 ≤ q (k - 1) := ih (k - 1) (by omega) (by omega)
      have hp_arg : 1 ≤ q (k - q (k - 1)) := ih (k - q (k - 1)) (by omega) (by omega)
      omega

private lemma main_from_hyps
    (h₁ : ∃ q : ℕ → ℕ, q 1 = 1 ∧ q 2 = 2 ∧
      ∀ k : ℕ, 3 ≤ k →
        q (k - 1) < k ∧ q (k - 2) < k ∧
        q k = q (k - q (k - 1)) + q (k - q (k - 2)))
    (h₂ : ∀ (k : ℕ) (f : ℕ → ℕ), 100 ≤ k →
      (∀ m, 1 ≤ m → m ≤ 6 → f m = m) →
      (∀ m, 7 ≤ m → m ≤ 3 * k →
        f (m - 3) < m ∧ f (m - 6) < m ∧
        f m = f (m - f (m - 3)) + f (m - f (m - 6))) →
      f (3 * k - 2) < 3 * k + 1 ∧ f (3 * k - 5) < 3 * k + 1)
    (h₃ : ∀ (k : ℕ) (f : ℕ → ℕ), 100 ≤ k →
      (∀ m, 1 ≤ m → m ≤ 6 → f m = m) →
      (∀ m, 7 ≤ m → m ≤ 3 * k + 1 →
        f (m - 3) < m ∧ f (m - 6) < m ∧
        f m = f (m - f (m - 3)) + f (m - f (m - 6))) →
      f (3 * k - 1) < 3 * k + 2 ∧ f (3 * k - 4) < 3 * k + 2) :
    type_of% @OMA.S_oeis_a240827.main := by
  obtain ⟨q, hq1, hq2, hq_rec⟩ := h₁
  have hq_pos : ∀ k : ℕ, 1 ≤ k → 1 ≤ q k := q_pos_of_hofstadter hq1 hq2 hq_rec
  have hgood : ∀ n : ℕ, 1 ≤ n →
      1 ≤ cand n ∧
      (∀ k : ℕ, n = 3 * k → cand n = 3 * q k) ∧
      (7 ≤ n → cand (n - 3) < n ∧ cand (n - 6) < n ∧
        cand n = cand (n - cand (n - 3)) + cand (n - cand (n - 6))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn1
      by_cases hn6 : n ≤ 6
      · refine ⟨?_, ?_, fun hn7 => absurd hn7 (by omega)⟩
        · rw [cand_base hn1 hn6]; exact hn1
        · intro k hnk
          rw [cand_base hn1 hn6]
          have hk12 : k = 1 ∨ k = 2 := by omega
          rcases hk12 with rfl | rfl <;> omega
      · have hmod3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases hmod3 with hm0 | hm1 | hm2
        · obtain ⟨k, hnk⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
          have hk3 : 3 ≤ k := by omega
          have he1 : cand (n - 3) = 3 * q (k - 1) :=
            (ih (n - 3) (by omega) (by omega)).2.1 (k - 1) (by omega)
          have he2 : cand (n - 6) = 3 * q (k - 2) :=
            (ih (n - 6) (by omega) (by omega)).2.1 (k - 2) (by omega)
          obtain ⟨hq_lt1, hq_lt2, hq_step⟩ := hq_rec k hk3
          have hqp1 : 1 ≤ q (k - 1) := hq_pos (k - 1) (by omega)
          have hqp2 : 1 ≤ q (k - 2) := hq_pos (k - 2) (by omega)
          have hu : 0 < cand (n - 3) ∧ cand (n - 3) < n := by omega
          have hv : 0 < cand (n - 6) ∧ cand (n - 6) < n := by omega
          have hc_step := cand_step_of_bounds (by omega) hu hv
          have ha1 : cand (n - cand (n - 3)) = 3 * q (k - q (k - 1)) :=
            (ih (n - cand (n - 3)) (by omega) (by omega)).2.1 (k - q (k - 1)) (by omega)
          have ha2 : cand (n - cand (n - 6)) = 3 * q (k - q (k - 2)) :=
            (ih (n - cand (n - 6)) (by omega) (by omega)).2.1 (k - q (k - 2)) (by omega)
          have hcand_3q : cand n = 3 * q k := by omega
          have hqk_pos : 1 ≤ q k := hq_pos k (by omega)
          refine ⟨by omega, ?_, fun _ => ⟨hu.2, hv.2, hc_step⟩⟩
          intro j hnj
          have hjk : j = k := by omega
          subst hjk
          exact hcand_3q
        · by_cases hn300 : n ≤ 300
          · have hchk := candTable_step (by omega) hn300
            have ht0 := cand_eq_table n hn300
            have ht3 := cand_eq_table (n - 3) (by omega)
            have ht6 := cand_eq_table (n - 6) (by omega)
            have hu : 0 < cand (n - 3) ∧ cand (n - 3) < n := by
              rw [ht3]; exact ⟨hchk.1, hchk.2.1⟩
            have hv : 0 < cand (n - 6) ∧ cand (n - 6) < n := by
              rw [ht6]; exact ⟨hchk.2.2.1, hchk.2.2.2.1⟩
            have hpos_t : 0 < candTable n := hchk.2.2.2.2.1
            refine ⟨by rw [ht0]; omega, fun j hnj => absurd hnj (by omega),
              fun _ => ⟨hu.2, hv.2, cand_step_of_bounds (by omega) hu hv⟩⟩
          · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
            have hk100 : 100 ≤ k := by omega
            have hlt_step := h₂ k cand hk100
              (fun m hm1 hm6 => cand_base hm1 hm6)
              (fun m hm7 hm3k => (ih m (by omega) (by omega)).2.2 hm7)
            have hp1 : 1 ≤ cand (3 * k + 1 - 3) := (ih (3 * k + 1 - 3) (by omega) (by omega)).1
            have hp2 : 1 ≤ cand (3 * k + 1 - 6) := (ih (3 * k + 1 - 6) (by omega) (by omega)).1
            have hu : 0 < cand (3 * k + 1 - 3) ∧ cand (3 * k + 1 - 3) < 3 * k + 1 := by
              rw [show 3 * k + 1 - 3 = 3 * k - 2 by omega] at hp1 ⊢
              omega
            have hv : 0 < cand (3 * k + 1 - 6) ∧ cand (3 * k + 1 - 6) < 3 * k + 1 := by
              rw [show 3 * k + 1 - 6 = 3 * k - 5 by omega] at hp2 ⊢
              omega
            have hc_step := cand_step_of_bounds (by omega) hu hv
            have hs1 : 1 ≤ cand (3 * k + 1 - cand (3 * k + 1 - 3)) :=
              (ih _ (by omega) (by omega)).1
            have hs2 : 1 ≤ cand (3 * k + 1 - cand (3 * k + 1 - 6)) :=
              (ih _ (by omega) (by omega)).1
            exact ⟨by omega, fun j hnj => absurd hnj (by omega),
              fun _ => ⟨hu.2, hv.2, hc_step⟩⟩
        · by_cases hn300 : n ≤ 300
          · have hchk := candTable_step (by omega) hn300
            have ht0 := cand_eq_table n hn300
            have ht3 := cand_eq_table (n - 3) (by omega)
            have ht6 := cand_eq_table (n - 6) (by omega)
            have hu : 0 < cand (n - 3) ∧ cand (n - 3) < n := by
              rw [ht3]; exact ⟨hchk.1, hchk.2.1⟩
            have hv : 0 < cand (n - 6) ∧ cand (n - 6) < n := by
              rw [ht6]; exact ⟨hchk.2.2.1, hchk.2.2.2.1⟩
            have hpos_t : 0 < candTable n := hchk.2.2.2.2.1
            refine ⟨by rw [ht0]; omega, fun j hnj => absurd hnj (by omega),
              fun _ => ⟨hu.2, hv.2, cand_step_of_bounds (by omega) hu hv⟩⟩
          · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
            have hk100 : 100 ≤ k := by omega
            have hlt_step := h₃ k cand hk100
              (fun m hm1 hm6 => cand_base hm1 hm6)
              (fun m hm7 hm3k1 => (ih m (by omega) (by omega)).2.2 hm7)
            have hp1 : 1 ≤ cand (3 * k + 2 - 3) := (ih (3 * k + 2 - 3) (by omega) (by omega)).1
            have hp2 : 1 ≤ cand (3 * k + 2 - 6) := (ih (3 * k + 2 - 6) (by omega) (by omega)).1
            have hu : 0 < cand (3 * k + 2 - 3) ∧ cand (3 * k + 2 - 3) < 3 * k + 2 := by
              rw [show 3 * k + 2 - 3 = 3 * k - 1 by omega] at hp1 ⊢
              omega
            have hv : 0 < cand (3 * k + 2 - 6) ∧ cand (3 * k + 2 - 6) < 3 * k + 2 := by
              rw [show 3 * k + 2 - 6 = 3 * k - 4 by omega] at hp2 ⊢
              omega
            have hc_step := cand_step_of_bounds (by omega) hu hv
            have hs1 : 1 ≤ cand (3 * k + 2 - cand (3 * k + 2 - 3)) :=
              (ih _ (by omega) (by omega)).1
            have hs2 : 1 ≤ cand (3 * k + 2 - cand (3 * k + 2 - 6)) :=
              (ih _ (by omega) (by omega)).1
            exact ⟨by omega, fun j hnj => absurd hnj (by omega),
              fun _ => ⟨hu.2, hv.2, hc_step⟩⟩
  refine ⟨cand, ?_, ?_⟩
  · intro n hn1 hn6
    exact cand_base hn1 hn6
  · intro n hn7
    exact (hgood n (by omega)).2.2 hn7

namespace OMA.R_oeis_a240827_R1

/-- Hofstadter's Q-sequence (shifted by 1: q(1)=1, q(2)=2) never dies; its tripled terms give all 0-mod-3 terms a(3k) = 3*q(k) of A240827. -/
def H1 : Prop :=
  ∃ q : ℕ → ℕ, q 1 = 1 ∧ q 2 = 2 ∧
    ∀ k : ℕ, 3 ≤ k →
      q (k - 1) < k ∧ q (k - 2) < k ∧
      q k = q (k - q (k - 1)) + q (k - q (k - 2))

/-- Every valid finite prefix up to 3k (for k ≥ 100) stays below 3k + 1 at the 1-mod-3 lookback positions 3k - 2 and 3k - 5. -/
def H2 : Prop :=
  ∀ (k : ℕ) (f : ℕ → ℕ), 100 ≤ k →
    (∀ m, 1 ≤ m → m ≤ 6 → f m = m) →
    (∀ m, 7 ≤ m → m ≤ 3 * k →
      f (m - 3) < m ∧ f (m - 6) < m ∧
      f m = f (m - f (m - 3)) + f (m - f (m - 6))) →
    f (3 * k - 2) < 3 * k + 1 ∧ f (3 * k - 5) < 3 * k + 1

/-- Every valid finite prefix up to 3k + 1 (for k ≥ 100) stays below 3k + 2 at the 2-mod-3 lookback positions 3k - 1 and 3k - 4. -/
def H3 : Prop :=
  ∀ (k : ℕ) (f : ℕ → ℕ), 100 ≤ k →
    (∀ m, 1 ≤ m → m ≤ 6 → f m = m) →
    (∀ m, 7 ≤ m → m ≤ 3 * k + 1 →
      f (m - 3) < m ∧ f (m - 6) < m ∧
      f m = f (m - f (m - 3)) + f (m - f (m - 6))) →
    f (3 * k - 1) < 3 * k + 2 ∧ f (3 * k - 4) < 3 * k + 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a240827.main :=
  main_from_hyps

private lemma necessity_of_hyps (hsol : ∃ a : ℕ → ℕ, IsInfiniteSolution a) : H1 ∧ H2 ∧ H3 := by
  obtain ⟨a, ha_init, ha_rec⟩ := hsol
  have ha_pos : ∀ n : ℕ, 1 ≤ n → 1 ≤ a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn1
      by_cases hn6 : n ≤ 6
      · rw [ha_init n hn1 hn6]; exact hn1
      · obtain ⟨hlt3, _, hstep⟩ := ha_rec n (by omega)
        have hp3 : 1 ≤ a (n - 3) := ih (n - 3) (by omega) (by omega)
        have hp_arg : 1 ≤ a (n - a (n - 3)) := ih (n - a (n - 3)) (by omega) (by omega)
        omega
  have ha_div3 : ∀ k : ℕ, 1 ≤ k → 3 ∣ a (3 * k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk1
      by_cases hk2 : k ≤ 2
      · interval_cases k
        · rw [ha_init 3 (by omega) (by omega)]
        · rw [ha_init 6 (by omega) (by omega)]; decide
      · obtain ⟨hlt3, hlt6, hstep⟩ := ha_rec (3 * k) (by omega)
        obtain ⟨u, hu⟩ := ih (k - 1) (by omega) (by omega)
        obtain ⟨v, hv⟩ := ih (k - 2) (by omega) (by omega)
        rw [show 3 * (k - 1) = 3 * k - 3 by omega] at hu
        rw [show 3 * (k - 2) = 3 * k - 6 by omega] at hv
        have hp3 := ha_pos (3 * k - 3) (by omega)
        have hp6 := ha_pos (3 * k - 6) (by omega)
        have hd1 : 3 ∣ a (3 * k - a (3 * k - 3)) := by
          rw [show 3 * k - a (3 * k - 3) = 3 * (k - u) by omega]
          exact ih (k - u) (by omega) (by omega)
        have hd2 : 3 ∣ a (3 * k - a (3 * k - 6)) := by
          rw [show 3 * k - a (3 * k - 6) = 3 * (k - v) by omega]
          exact ih (k - v) (by omega) (by omega)
        rw [hstep]
        exact Nat.dvd_add hd1 hd2
  have prefix_unique : ∀ (N : ℕ) (f : ℕ → ℕ),
      (∀ m, 1 ≤ m → m ≤ 6 → f m = m) →
      (∀ m, 7 ≤ m → m ≤ N →
        f (m - 3) < m ∧ f (m - 6) < m ∧
        f m = f (m - f (m - 3)) + f (m - f (m - 6))) →
      ∀ m, 1 ≤ m → m ≤ N → f m = a m := by
    intro N f hf_init hf_rec m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm1 hmN
      by_cases hm6 : m ≤ 6
      · rw [hf_init m hm1 hm6, ha_init m hm1 hm6]
      · obtain ⟨_, _, fstep⟩ := hf_rec m (by omega) hmN
        obtain ⟨alt3, alt6, astep⟩ := ha_rec m (by omega)
        have he3 : f (m - 3) = a (m - 3) := ih (m - 3) (by omega) (by omega) (by omega)
        have he6 : f (m - 6) = a (m - 6) := ih (m - 6) (by omega) (by omega) (by omega)
        have hp3 := ha_pos (m - 3) (by omega)
        have hp6 := ha_pos (m - 6) (by omega)
        rw [fstep, astep, he3, he6,
            ih (m - a (m - 3)) (by omega) (by omega) (by omega),
            ih (m - a (m - 6)) (by omega) (by omega) (by omega)]
  refine ⟨⟨fun k => a (3 * k) / 3, ?_, ?_, ?_⟩, ?_, ?_⟩
  · dsimp only
    rw [show 3 * 1 = 3 from rfl, ha_init 3 (by omega) (by omega)]
  · dsimp only
    rw [show 3 * 2 = 6 from rfl, ha_init 6 (by omega) (by omega)]
  · intro k hk3
    dsimp only
    obtain ⟨hlt3, hlt6, hstep⟩ := ha_rec (3 * k) (by omega)
    obtain ⟨u0, hu0⟩ := ha_div3 k (by omega)
    obtain ⟨u1, hu1⟩ := ha_div3 (k - 1) (by omega)
    obtain ⟨u2, hu2⟩ := ha_div3 (k - 2) (by omega)
    rw [show 3 * (k - 1) = 3 * k - 3 by omega] at hu1 ⊢
    rw [show 3 * (k - 2) = 3 * k - 6 by omega] at hu2 ⊢
    have hp1 := ha_pos (3 * k - 3) (by omega)
    have hp2 := ha_pos (3 * k - 6) (by omega)
    obtain ⟨w1, hw1⟩ := ha_div3 (k - u1) (by omega)
    obtain ⟨w2, hw2⟩ := ha_div3 (k - u2) (by omega)
    rw [show 3 * (k - u1) = 3 * k - a (3 * k - 3) by omega] at hw1
    rw [show 3 * (k - u2) = 3 * k - a (3 * k - 6) by omega] at hw2
    refine ⟨by omega, by omega, ?_⟩
    rw [show k - a (3 * k - 3) / 3 = k - u1 by omega,
        show k - a (3 * k - 6) / 3 = k - u2 by omega,
        show 3 * (k - u1) = 3 * k - a (3 * k - 3) by omega,
        show 3 * (k - u2) = 3 * k - a (3 * k - 6) by omega]
    omega
  · intro k f hk100 hf_init hf_rec
    have hf_eq := prefix_unique (3 * k) f hf_init hf_rec
    obtain ⟨hlt3, hlt6, _⟩ := ha_rec (3 * k + 1) (by omega)
    rw [show 3 * k + 1 - 3 = 3 * k - 2 by omega] at hlt3
    rw [show 3 * k + 1 - 6 = 3 * k - 5 by omega] at hlt6
    rw [hf_eq (3 * k - 2) (by omega) (by omega),
        hf_eq (3 * k - 5) (by omega) (by omega)]
    exact ⟨hlt3, hlt6⟩
  · intro k f hk100 hf_init hf_rec
    have hf_eq := prefix_unique (3 * k + 1) f hf_init hf_rec
    obtain ⟨hlt3, hlt6, _⟩ := ha_rec (3 * k + 2) (by omega)
    rw [show 3 * k + 2 - 3 = 3 * k - 1 by omega] at hlt3
    rw [show 3 * k + 2 - 6 = 3 * k - 4 by omega] at hlt6
    rw [hf_eq (3 * k - 1) (by omega) (by omega),
        hf_eq (3 * k - 4) (by omega) (by omega)]
    exact ⟨hlt3, hlt6⟩

end OMA.R_oeis_a240827_R1
