import OMAStatements.S_oeis_a240809

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

open OMA.S_oeis_a240809

private def cand (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n ≤ 4 then n
  else
    let u := cand (n - 2)
    let v := cand (n - 4)
    if _h : (0 < u ∧ u < n) ∧ (0 < v ∧ v < n) then
      cand (n - u) + cand (n - v)
    else 0
termination_by n
decreasing_by all_goals omega

private lemma cand_base {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) : cand n = n := by
  rw [cand]
  simp [show n ≠ 0 by omega, hn4]

private lemma cand_step_of_bounds {n : ℕ} (hn5 : 5 ≤ n)
    (hu : 0 < cand (n - 2) ∧ cand (n - 2) < n)
    (hv : 0 < cand (n - 4) ∧ cand (n - 4) < n) :
    cand n = cand (n - cand (n - 2)) + cand (n - cand (n - 4)) := by
  conv_lhs => rw [cand]
  simp only [show n ≠ 0 by omega, show ¬(n ≤ 4) by omega, ite_false]
  exact dif_pos ⟨hu, hv⟩

private def candTable (n : ℕ) : ℕ :=
  if n < 100 then
    if n < 50 then
      if n < 25 then
        if n < 12 then
          if n < 6 then
            if n < 3 then
              if n < 1 then
                0
              else
                if n < 2 then
                  1
                else
                  2
            else
              if n < 4 then
                3
              else
                if n < 5 then
                  4
                else
                  6
          else
            if n < 9 then
              if n < 7 then
                6
              else
                if n < 8 then
                  5
                else
                  6
            else
              if n < 10 then
                7
              else
                if n < 11 then
                  8
                else
                  10
        else
          if n < 18 then
            if n < 15 then
              if n < 13 then
                10
              else
                if n < 14 then
                  9
                else
                  10
            else
              if n < 16 then
                12
              else
                if n < 17 then
                  12
                else
                  12
          else
            if n < 21 then
              if n < 19 then
                12
              else
                if n < 20 then
                  10
                else
                  12
            else
              if n < 23 then
                if n < 22 then
                  17
                else
                  16
              else
                if n < 24 then
                  15
                else
                  16
      else
        if n < 37 then
          if n < 31 then
            if n < 28 then
              if n < 26 then
                14
              else
                if n < 27 then
                  16
                else
                  19
            else
              if n < 29 then
                20
              else
                if n < 30 then
                  20
                else
                  18
          else
            if n < 34 then
              if n < 32 then
                20
              else
                if n < 33 then
                  20
                else
                  18
            else
              if n < 35 then
                22
              else
                if n < 36 then
                  24
                else
                  22
        else
          if n < 43 then
            if n < 40 then
              if n < 38 then
                19
              else
                if n < 39 then
                  24
                else
                  24
            else
              if n < 41 then
                24
              else
                if n < 42 then
                  28
                else
                  24
          else
            if n < 46 then
              if n < 44 then
                22
              else
                if n < 45 then
                  24
                else
                  27
            else
              if n < 48 then
                if n < 47 then
                  32
                else
                  26
              else
                if n < 49 then
                  28
                else
                  31
    else
      if n < 75 then
        if n < 62 then
          if n < 56 then
            if n < 53 then
              if n < 51 then
                28
              else
                if n < 52 then
                  26
                else
                  32
            else
              if n < 54 then
                35
              else
                if n < 55 then
                  32
                else
                  32
          else
            if n < 59 then
              if n < 57 then
                32
              else
                if n < 58 then
                  30
                else
                  32
            else
              if n < 60 then
                39
              else
                if n < 61 then
                  40
                else
                  36
        else
          if n < 68 then
            if n < 65 then
              if n < 63 then
                34
              else
                if n < 64 then
                  35
                else
                  34
            else
              if n < 66 then
                38
              else
                if n < 67 then
                  40
                else
                  40
          else
            if n < 71 then
              if n < 69 then
                42
              else
                if n < 70 then
                  40
                else
                  38
            else
              if n < 73 then
                if n < 72 then
                  40
                else
                  40
              else
                if n < 74 then
                  36
                else
                  44
      else
        if n < 87 then
          if n < 81 then
            if n < 78 then
              if n < 76 then
                48
              else
                if n < 77 then
                  42
                else
                  48
            else
              if n < 79 then
                44
              else
                if n < 80 then
                  40
                else
                  46
          else
            if n < 84 then
              if n < 82 then
                46
              else
                if n < 83 then
                  46
                else
                  41
            else
              if n < 85 then
                48
              else
                if n < 86 then
                  48
                else
                  48
        else
          if n < 93 then
            if n < 90 then
              if n < 88 then
                56
              else
                if n < 89 then
                  48
                else
                  46
            else
              if n < 91 then
                48
              else
                if n < 92 then
                  51
                else
                  48
          else
            if n < 96 then
              if n < 94 then
                50
              else
                if n < 95 then
                  64
                else
                  51
            else
              if n < 98 then
                if n < 97 then
                  48
                else
                  58
              else
                if n < 99 then
                  50
                else
                  56
  else
    if n < 150 then
      if n < 125 then
        if n < 112 then
          if n < 106 then
            if n < 103 then
              if n < 101 then
                60
              else
                if n < 102 then
                  49
                else
                  56
            else
              if n < 104 then
                58
              else
                if n < 105 then
                  52
                else
                  58
          else
            if n < 109 then
              if n < 107 then
                60
              else
                if n < 108 then
                  62
                else
                  60
            else
              if n < 110 then
                52
              else
                if n < 111 then
                  56
                else
                  70
        else
          if n < 118 then
            if n < 115 then
              if n < 113 then
                64
              else
                if n < 114 then
                  58
                else
                  60
            else
              if n < 116 then
                57
              else
                if n < 117 then
                  64
                else
                  79
          else
            if n < 121 then
              if n < 119 then
                64
              else
                if n < 120 then
                  58
                else
                  64
            else
              if n < 123 then
                if n < 122 then
                  59
                else
                  64
              else
                if n < 124 then
                  72
                else
                  80
      else
        if n < 137 then
          if n < 131 then
            if n < 128 then
              if n < 126 then
                75
              else
                if n < 127 then
                  66
                else
                  64
            else
              if n < 129 then
                62
              else
                if n < 130 then
                  70
                else
                  76
          else
            if n < 134 then
              if n < 132 then
                76
              else
                if n < 133 then
                  70
                else
                  65
            else
              if n < 135 then
                66
              else
                if n < 136 then
                  77
                else
                  78
        else
          if n < 143 then
            if n < 140 then
              if n < 138 then
                80
              else
                if n < 139 then
                  80
                else
                  73
            else
              if n < 141 then
                74
              else
                if n < 142 then
                  78
                else
                  76
          else
            if n < 146 then
              if n < 144 then
                76
              else
                if n < 145 then
                  80
                else
                  80
            else
              if n < 148 then
                if n < 147 then
                  78
                else
                  80
              else
                if n < 149 then
                  80
                else
                  80
    else
      if n < 175 then
        if n < 162 then
          if n < 156 then
            if n < 153 then
              if n < 151 then
                78
              else
                if n < 152 then
                  80
                else
                  84
            else
              if n < 154 then
                72
              else
                if n < 155 then
                  80
                else
                  89
          else
            if n < 159 then
              if n < 157 then
                82
              else
                if n < 158 then
                  90
                else
                  86
            else
              if n < 160 then
                78
              else
                if n < 161 then
                  88
                else
                  81
        else
          if n < 168 then
            if n < 165 then
              if n < 163 then
                86
              else
                if n < 164 then
                  94
                else
                  86
            else
              if n < 166 then
                88
              else
                if n < 167 then
                  92
                else
                  76
          else
            if n < 171 then
              if n < 169 then
                88
              else
                if n < 170 then
                  96
                else
                  90
            else
              if n < 173 then
                if n < 172 then
                  99
                else
                  94
              else
                if n < 174 then
                  92
                else
                  94
      else
        if n < 188 then
          if n < 181 then
            if n < 178 then
              if n < 176 then
                83
              else
                if n < 177 then
                  92
                else
                  112
            else
              if n < 179 then
                96
              else
                if n < 180 then
                  88
                else
                  96
          else
            if n < 184 then
              if n < 182 then
                90
              else
                if n < 183 then
                  96
                else
                  101
            else
              if n < 186 then
                if n < 185 then
                  96
                else
                  99
              else
                if n < 187 then
                  96
                else
                  96
        else
          if n < 194 then
            if n < 191 then
              if n < 189 then
                96
              else
                if n < 190 then
                  98
                else
                  128
            else
              if n < 192 then
                101
              else
                if n < 193 then
                  82
                else
                  99
          else
            if n < 197 then
              if n < 195 then
                104
              else
                if n < 196 then
                  112
                else
                  108
            else
              if n < 199 then
                if n < 198 then
                  98
                else
                  112
              else
                if n < 200 then
                  105
                else
                  96

private lemma candTable_check :
    (candTable 0 = 0 ∧ candTable 1 = 1 ∧ candTable 2 = 2 ∧ candTable 3 = 3 ∧ candTable 4 = 4) ∧
    ∀ q : Fin 14, ∀ r : Fin 15,
      let m := 15 * q.1 + r.1
      5 ≤ m → m ≤ 200 →
        0 < candTable (m - 2) ∧ candTable (m - 2) < m ∧
        0 < candTable (m - 4) ∧ candTable (m - 4) < m ∧
        0 < candTable m ∧
        candTable m =
          candTable (m - candTable (m - 2)) + candTable (m - candTable (m - 4)) := by
  decide

private lemma candTable_step {n : ℕ} (hn5 : 5 ≤ n) (hn200 : n ≤ 200) :
    0 < candTable (n - 2) ∧ candTable (n - 2) < n ∧
    0 < candTable (n - 4) ∧ candTable (n - 4) < n ∧
    0 < candTable n ∧
    candTable n =
      candTable (n - candTable (n - 2)) + candTable (n - candTable (n - 4)) := by
  have h := candTable_check.2 ⟨n / 15, by omega⟩ ⟨n % 15, by omega⟩
  dsimp only at h
  rw [show 15 * (n / 15) + n % 15 = n by omega] at h
  exact h hn5 hn200

private lemma cand_eq_table (n : ℕ) (hn : n ≤ 200) : cand n = candTable n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst hn0; rw [cand]; decide
    · by_cases hn4 : n ≤ 4
      · interval_cases n <;> (rw [cand]; decide)
      · have hchk := candTable_step (by omega) hn
        have ih2 : cand (n - 2) = candTable (n - 2) := ih (n - 2) (by omega) (by omega)
        have ih4 : cand (n - 4) = candTable (n - 4) := ih (n - 4) (by omega) (by omega)
        have hu : 0 < cand (n - 2) ∧ cand (n - 2) < n := by rw [ih2]; exact ⟨hchk.1, hchk.2.1⟩
        have hv : 0 < cand (n - 4) ∧ cand (n - 4) < n := by rw [ih4]; exact ⟨hchk.2.2.1, hchk.2.2.2.1⟩
        rw [cand_step_of_bounds (by omega) hu hv, ih2, ih4,
            ih (n - candTable (n - 2)) (by omega) (by omega),
            ih (n - candTable (n - 4)) (by omega) (by omega),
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
    · obtain ⟨hlt1, hlt2, hrec⟩ := hq k (by omega)
      have hp1 : 1 ≤ q (k - 1) := ih (k - 1) (by omega) (by omega)
      have hp_arg : 1 ≤ q (k - q (k - 1)) := ih (k - q (k - 1)) (by omega) (by omega)
      omega

private lemma main_from_hyps
    (h₁ : ∃ q : ℕ → ℕ, q 1 = 1 ∧ q 2 = 2 ∧
      ∀ k : ℕ, 3 ≤ k →
        q (k - 1) < k ∧ q (k - 2) < k ∧
        q k = q (k - q (k - 1)) + q (k - q (k - 2)))
    (h₂ : ∀ (k : ℕ) (f : ℕ → ℕ), 100 ≤ k →
      (∀ m, 1 ≤ m → m ≤ 4 → f m = m) →
      (∀ m, 5 ≤ m → m ≤ 2 * k →
        f (m - 2) < m ∧ f (m - 4) < m ∧
        f m = f (m - f (m - 2)) + f (m - f (m - 4))) →
      f (2 * k - 1) < 2 * k + 1 ∧ f (2 * k - 3) < 2 * k + 1) :
    type_of% @OMA.S_oeis_a240809.main := by
  obtain ⟨q, hq1, hq2, hq_rec⟩ := h₁
  have hq_pos : ∀ k : ℕ, 1 ≤ k → 1 ≤ q k := q_pos_of_hofstadter hq1 hq2 hq_rec
  have hgood : ∀ n : ℕ, 1 ≤ n →
      1 ≤ cand n ∧
      (∀ k : ℕ, n = 2 * k → cand n = 2 * q k) ∧
      (5 ≤ n → cand (n - 2) < n ∧ cand (n - 4) < n ∧
        cand n = cand (n - cand (n - 2)) + cand (n - cand (n - 4))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn1
      by_cases hn4 : n ≤ 4
      · refine ⟨?_, ?_, fun hn5 => absurd hn5 (by omega)⟩
        · rw [cand_base hn1 hn4]; exact hn1
        · intro k hnk
          rw [cand_base hn1 hn4]
          have hk12 : k = 1 ∨ k = 2 := by omega
          rcases hk12 with rfl | rfl <;> omega
      · rcases Nat.even_or_odd n with ⟨k, hnk⟩ | ⟨k, hnk⟩
        · have hk3 : 3 ≤ k := by omega
          have hn_eq : n = 2 * k := by omega
          have he1 : cand (n - 2) = 2 * q (k - 1) :=
            (ih (n - 2) (by omega) (by omega)).2.1 (k - 1) (by omega)
          have he2 : cand (n - 4) = 2 * q (k - 2) :=
            (ih (n - 4) (by omega) (by omega)).2.1 (k - 2) (by omega)
          obtain ⟨hq_lt1, hq_lt2, hq_step⟩ := hq_rec k hk3
          have hqp1 : 1 ≤ q (k - 1) := hq_pos (k - 1) (by omega)
          have hqp2 : 1 ≤ q (k - 2) := hq_pos (k - 2) (by omega)
          have hu : 0 < cand (n - 2) ∧ cand (n - 2) < n := by omega
          have hv : 0 < cand (n - 4) ∧ cand (n - 4) < n := by omega
          have hc_step := cand_step_of_bounds (by omega) hu hv
          have ha1 : cand (n - cand (n - 2)) = 2 * q (k - q (k - 1)) :=
            (ih (n - cand (n - 2)) (by omega) (by omega)).2.1 (k - q (k - 1)) (by omega)
          have ha2 : cand (n - cand (n - 4)) = 2 * q (k - q (k - 2)) :=
            (ih (n - cand (n - 4)) (by omega) (by omega)).2.1 (k - q (k - 2)) (by omega)
          have hcand_2q : cand n = 2 * q k := by omega
          have hqk_pos : 1 ≤ q k := hq_pos k (by omega)
          refine ⟨by omega, ?_, fun _ => ⟨hu.2, hv.2, hc_step⟩⟩
          intro j hnj
          have hjk : j = k := by omega
          subst hjk
          exact hcand_2q
        · by_cases hn200 : n ≤ 200
          · have hchk := candTable_step (by omega) hn200
            have ht0 := cand_eq_table n hn200
            have ht2 := cand_eq_table (n - 2) (by omega)
            have ht4 := cand_eq_table (n - 4) (by omega)
            have hu : 0 < cand (n - 2) ∧ cand (n - 2) < n := by
              rw [ht2]; exact ⟨hchk.1, hchk.2.1⟩
            have hv : 0 < cand (n - 4) ∧ cand (n - 4) < n := by
              rw [ht4]; exact ⟨hchk.2.2.1, hchk.2.2.2.1⟩
            have hpos_t : 0 < candTable n := hchk.2.2.2.2.1
            refine ⟨by rw [ht0]; omega, fun j hnj => absurd hnj (by omega),
              fun _ => ⟨hu.2, hv.2, cand_step_of_bounds (by omega) hu hv⟩⟩
          · have hk100 : 100 ≤ k := by omega
            have hodd_lt := h₂ k cand hk100
              (fun m hm1 hm4 => cand_base hm1 hm4)
              (fun m hm5 hm2k => (ih m (by omega) (by omega)).2.2 hm5)
            have hp1 : 1 ≤ cand (n - 2) := (ih (n - 2) (by omega) (by omega)).1
            have hp2 : 1 ≤ cand (n - 4) := (ih (n - 4) (by omega) (by omega)).1
            have hu : 0 < cand (n - 2) ∧ cand (n - 2) < n := by
              rw [show n - 2 = 2 * k - 1 by omega] at hp1 ⊢
              omega
            have hv : 0 < cand (n - 4) ∧ cand (n - 4) < n := by
              rw [show n - 4 = 2 * k - 3 by omega] at hp2 ⊢
              omega
            have hc_step := cand_step_of_bounds (by omega) hu hv
            have hs1 : 1 ≤ cand (n - cand (n - 2)) :=
              (ih (n - cand (n - 2)) (by omega) (by omega)).1
            have hs2 : 1 ≤ cand (n - cand (n - 4)) :=
              (ih (n - cand (n - 4)) (by omega) (by omega)).1
            exact ⟨by omega, fun j hnj => absurd hnj (by omega),
              fun _ => ⟨hu.2, hv.2, hc_step⟩⟩
  refine ⟨cand, ?_, ?_⟩
  · intro n hn1 hn4
    exact cand_base hn1 hn4
  · intro n hn5
    exact (hgood n (by omega)).2.2 hn5

namespace OMA.R_oeis_a240809_R1

/-- Hofstadter's Q-sequence (shifted by 1: q(1)=1, q(2)=2) never dies; its doubled terms give all even-indexed terms a(2k) = 2*q(k) of A240809. -/
def H1 : Prop :=
  ∃ q : ℕ → ℕ, q 1 = 1 ∧ q 2 = 2 ∧
    ∀ k : ℕ, 3 ≤ k →
      q (k - 1) < k ∧ q (k - 2) < k ∧
      q k = q (k - q (k - 1)) + q (k - q (k - 2))

/-- Every valid finite prefix up to 2k (for k ≥ 100) stays below 2k + 1 at the two odd lookback positions 2k - 1 and 2k - 3. -/
def H2 : Prop :=
  ∀ (k : ℕ) (f : ℕ → ℕ), 100 ≤ k →
    (∀ m, 1 ≤ m → m ≤ 4 → f m = m) →
    (∀ m, 5 ≤ m → m ≤ 2 * k →
      f (m - 2) < m ∧ f (m - 4) < m ∧
      f m = f (m - f (m - 2)) + f (m - f (m - 4))) →
    f (2 * k - 1) < 2 * k + 1 ∧ f (2 * k - 3) < 2 * k + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240809.main :=
  main_from_hyps

private lemma necessity_of_hyps (hsol : ∃ a : ℕ → ℕ, IsInfiniteSolution a) : H1 ∧ H2 := by
  obtain ⟨a, ha_init, ha_rec⟩ := hsol
  have ha_pos : ∀ n : ℕ, 1 ≤ n → 1 ≤ a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn1
      by_cases hn4 : n ≤ 4
      · rw [ha_init n hn1 hn4]; exact hn1
      · obtain ⟨hlt2, _, hstep⟩ := ha_rec n (by omega)
        have hp2 : 1 ≤ a (n - 2) := ih (n - 2) (by omega) (by omega)
        have hp_arg : 1 ≤ a (n - a (n - 2)) := ih (n - a (n - 2)) (by omega) (by omega)
        omega
  have ha_even : ∀ k : ℕ, 1 ≤ k → 2 ∣ a (2 * k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk1
      by_cases hk2 : k ≤ 2
      · interval_cases k
        · rw [ha_init 2 (by omega) (by omega)]
        · rw [ha_init 4 (by omega) (by omega)]; decide
      · obtain ⟨hlt2, hlt4, hstep⟩ := ha_rec (2 * k) (by omega)
        obtain ⟨u, hu⟩ := ih (k - 1) (by omega) (by omega)
        obtain ⟨v, hv⟩ := ih (k - 2) (by omega) (by omega)
        rw [show 2 * (k - 1) = 2 * k - 2 by omega] at hu
        rw [show 2 * (k - 2) = 2 * k - 4 by omega] at hv
        have hp2 := ha_pos (2 * k - 2) (by omega)
        have hp4 := ha_pos (2 * k - 4) (by omega)
        have hd1 : 2 ∣ a (2 * k - a (2 * k - 2)) := by
          rw [show 2 * k - a (2 * k - 2) = 2 * (k - u) by omega]
          exact ih (k - u) (by omega) (by omega)
        have hd2 : 2 ∣ a (2 * k - a (2 * k - 4)) := by
          rw [show 2 * k - a (2 * k - 4) = 2 * (k - v) by omega]
          exact ih (k - v) (by omega) (by omega)
        rw [hstep]
        exact Nat.dvd_add hd1 hd2
  refine ⟨⟨fun k => a (2 * k) / 2, ?_, ?_, ?_⟩, ?_⟩
  · dsimp only
    rw [show 2 * 1 = 2 from rfl, ha_init 2 (by omega) (by omega)]
  · dsimp only
    rw [show 2 * 2 = 4 from rfl, ha_init 4 (by omega) (by omega)]
  · intro k hk3
    dsimp only
    obtain ⟨hlt2, hlt4, hstep⟩ := ha_rec (2 * k) (by omega)
    obtain ⟨u0, hu0⟩ := ha_even k (by omega)
    obtain ⟨u1, hu1⟩ := ha_even (k - 1) (by omega)
    obtain ⟨u2, hu2⟩ := ha_even (k - 2) (by omega)
    rw [show 2 * (k - 1) = 2 * k - 2 by omega] at hu1 ⊢
    rw [show 2 * (k - 2) = 2 * k - 4 by omega] at hu2 ⊢
    have hp1 := ha_pos (2 * k - 2) (by omega)
    have hp2 := ha_pos (2 * k - 4) (by omega)
    obtain ⟨w1, hw1⟩ := ha_even (k - u1) (by omega)
    obtain ⟨w2, hw2⟩ := ha_even (k - u2) (by omega)
    rw [show 2 * (k - u1) = 2 * k - a (2 * k - 2) by omega] at hw1
    rw [show 2 * (k - u2) = 2 * k - a (2 * k - 4) by omega] at hw2
    refine ⟨by omega, by omega, ?_⟩
    rw [show k - a (2 * k - 2) / 2 = k - u1 by omega,
        show k - a (2 * k - 4) / 2 = k - u2 by omega,
        show 2 * (k - u1) = 2 * k - a (2 * k - 2) by omega,
        show 2 * (k - u2) = 2 * k - a (2 * k - 4) by omega]
    omega
  · intro k f hk100 hf_init hf_rec
    have hf_eq : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * k → f m = a m := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro hm1 hm2k
        by_cases hm4 : m ≤ 4
        · rw [hf_init m hm1 hm4, ha_init m hm1 hm4]
        · obtain ⟨flt2, flt4, fstep⟩ := hf_rec m (by omega) hm2k
          obtain ⟨alt2, alt4, astep⟩ := ha_rec m (by omega)
          have he2 : f (m - 2) = a (m - 2) := ih (m - 2) (by omega) (by omega) (by omega)
          have he4 : f (m - 4) = a (m - 4) := ih (m - 4) (by omega) (by omega) (by omega)
          have hp2 := ha_pos (m - 2) (by omega)
          have hp4 := ha_pos (m - 4) (by omega)
          rw [fstep, astep, he2, he4,
              ih (m - a (m - 2)) (by omega) (by omega) (by omega),
              ih (m - a (m - 4)) (by omega) (by omega) (by omega)]
    obtain ⟨hlt2, hlt4, _⟩ := ha_rec (2 * k + 1) (by omega)
    rw [show 2 * k + 1 - 2 = 2 * k - 1 by omega] at hlt2
    rw [show 2 * k + 1 - 4 = 2 * k - 3 by omega] at hlt4
    rw [hf_eq (2 * k - 1) (by omega) (by omega),
        hf_eq (2 * k - 3) (by omega) (by omega)]
    exact ⟨hlt2, hlt4⟩

end OMA.R_oeis_a240809_R1
