import OMAReductions.R_oeis_a210471_R1

/-!
For OEIS A210471, the integer orbit (u \mapsto u/2) or (3u+d) is bounded
once it repeats. For the first open branch of @tarnhold's reduction, explicit
repeat witnesses cover all 241 parameters from 10 through 250. The residual
case is split by parity; the other parent branch is untouched.
-/

-- Credit: @kimihiro64
-- Agent: Codex Dot

namespace OMA.R_oeis_a210471_R1_H1_R1

private abbrev step (m u : ℕ) : ℕ :=
  if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 1)

private def run (m : ℕ) : ℕ → ℕ → ℕ
  | 0, u => u
  | k + 1, u => run m k (step m u)

private theorem run_eq (m k u : ℕ) : run m k u = (step m)^[k] u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih _

private theorem run_join (m a b u v w : ℕ) (ha : run m a u = v)
    (hb : run m b v = w) : run m (b + a) u = w := by
  calc
    run m (b + a) u = (step m)^[b] ((step m)^[a] u) := by
      rw [run_eq, Function.iterate_add_apply]
    _ = run m b (run m a u) := by simp only [run_eq]
    _ = w := by rw [ha, hb]

private theorem bound_of_repeat (f : ℕ → ℕ) (u i j : ℕ)
    (hij : i < j) (heq : f^[i] u = f^[j] u) :
    ∃ B : ℕ, ∀ k : ℕ, f^[k] u ≤ B := by
  let B := (Finset.range j).sup (fun t => f^[t] u)
  refine ⟨B, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < j
    · exact Finset.le_sup (f := fun t => f^[t] u) (Finset.mem_range.mpr hk)
    · have hsub : k - (j - i) < k := by omega
      have h1 : k - j + j = k := by omega
      have h2 : k - j + i = k - (j - i) := by omega
      have hh := congrArg (fun x => f^[k - j] x) heq
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, h1, h2] at hh
      exact hh ▸ ih _ hsub

private theorem witness_to_repeat (m i j : ℕ) (hij : i < j)
    (heq : run m i (m + 1) = run m j (m + 1)) :
    ∃ a b : ℕ, a < b ∧ (step m)^[a] (m + 1) = (step m)^[b] (m + 1) :=
  ⟨i, j, hij, by simpa only [run_eq] using heq⟩

set_option maxRecDepth 4096 in
private theorem block0 (m : ℕ) (lo : 10 ≤ m) (hi : m ≤ 25) :
    ∃ a b : ℕ, a < b ∧ (step m)^[a] (m + 1) = (step m)^[b] (m + 1) := by
  interval_cases m
  · exact witness_to_repeat 10 0 28 (by decide) (by decide)
  · exact witness_to_repeat 11 12 20 (by decide) (by decide)
  · exact witness_to_repeat 12 10 70 (by decide) (by decide)
  · exact witness_to_repeat 13 42 88 (by decide) (by decide)
  · exact witness_to_repeat 14 0 16 (by decide) (by decide)
  · exact witness_to_repeat 15 0 7 (by decide) (by decide)
  · exact witness_to_repeat 16 1 37 (by decide) (by decide)
  · exact witness_to_repeat 17 15 84 (by decide) (by decide)
  · exact witness_to_repeat 18 0 92 (by decide) (by decide)
  · exact witness_to_repeat 19 0 54 (by decide) (by decide)
  · exact witness_to_repeat 20 9 12 (by decide) (by decide)
  · exact witness_to_repeat 21 12 168 (by decide) (by decide)
  · exact witness_to_repeat 22 29 54 (by decide) (by decide)
  · exact witness_to_repeat 23 4 39 (by decide) (by decide)
  · exact witness_to_repeat 24 0 24 (by decide) (by decide)
  · exact witness_to_repeat 25 74 94 (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem block1 (m : ℕ) (lo : 26 ≤ m) (hi : m ≤ 41) :
    ∃ a b : ℕ, a < b ∧ (step m)^[a] (m + 1) = (step m)^[b] (m + 1) := by
  interval_cases m
  · exact witness_to_repeat 26 16 28 (by decide) (by decide)
  · exact witness_to_repeat 27 3 85 (by decide) (by decide)
  · exact witness_to_repeat 28 0 41 (by decide) (by decide)
  · exact witness_to_repeat 29 15 20 (by decide) (by decide)
  · exact witness_to_repeat 30 0 62 (by decide) (by decide)
  · exact witness_to_repeat 31 0 8 (by decide) (by decide)
  · exact witness_to_repeat 32 55 69 (by decide) (by decide)
  · exact witness_to_repeat 33 11 65 (by decide) (by decide)
  · exact witness_to_repeat 34 0 18 (by decide) (by decide)
  · exact witness_to_repeat 35 10 54 (by decide) (by decide)
  · exact witness_to_repeat 36 0 12 (by decide) (by decide)
  · exact witness_to_repeat 37 0 92 (by decide) (by decide)
  · exact witness_to_repeat 38 3 52 (by decide) (by decide)
  · exact witness_to_repeat 39 64 104 (by decide) (by decide)
  · exact witness_to_repeat 40 48 114 (by decide) (by decide)
  · exact witness_to_repeat 41 0 8 (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem block2 (m : ℕ) (lo : 42 ≤ m) (hi : m ≤ 57) :
    ∃ a b : ℕ, a < b ∧ (step m)^[a] (m + 1) = (step m)^[b] (m + 1) := by
  interval_cases m
  · exact witness_to_repeat 42 0 33 (by decide) (by decide)
  · exact witness_to_repeat 43 3 51 (by decide) (by decide)
  · exact witness_to_repeat 44 1 40 (by decide) (by decide)
  · exact witness_to_repeat 45 0 30 (by decide) (by decide)
  · exact witness_to_repeat 46 0 108 (by decide) (by decide)
  · exact witness_to_repeat 47 34 40 (by decide) (by decide)
  · exact witness_to_repeat 48 0 95 (by decide) (by decide)
  · exact witness_to_repeat 49 21 231 (by decide) (by decide)
  · exact witness_to_repeat 50 0 46 (by decide) (by decide)
  · exact witness_to_repeat 51 42 162 (by decide) (by decide)
  · exact witness_to_repeat 52 0 94 (by decide) (by decide)
  · exact witness_to_repeat 53 98 113 (by decide) (by decide)
  · exact witness_to_repeat 54 66 141 (by decide) (by decide)
  · exact witness_to_repeat 55 184 212 (by decide) (by decide)
  · exact witness_to_repeat 56 1 25 (by decide) (by decide)
  · exact witness_to_repeat 57 0 11 (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem block3 (m : ℕ) (lo : 58 ≤ m) (hi : m ≤ 73) :
    ∃ a b : ℕ, a < b ∧ (step m)^[a] (m + 1) = (step m)^[b] (m + 1) := by
  interval_cases m
  · exact witness_to_repeat 58 1 156 (by decide) (by decide)
  · exact witness_to_repeat 59 15 79 (by decide) (by decide)
  · refine witness_to_repeat 60 193 277 (by decide) ?_
    exact Eq.trans (run_join 60 73 120 61 1229 1054 (by decide : run 60 73 61 = 1229) (by decide)) (Eq.symm (run_join 60 157 120 61 13378 1054 (run_join 60 37 120 61 134 13378 (by decide : run 60 37 61 = 134) (by decide)) (by decide)))
  · exact witness_to_repeat 61 2 182 (by decide) (by decide)
  · exact witness_to_repeat 62 23 42 (by decide) (by decide)
  · exact witness_to_repeat 63 0 9 (by decide) (by decide)
  · exact witness_to_repeat 64 0 59 (by decide) (by decide)
  · exact witness_to_repeat 65 6 32 (by decide) (by decide)
  · exact witness_to_repeat 66 0 68 (by decide) (by decide)
  · exact witness_to_repeat 67 26 40 (by decide) (by decide)
  · exact witness_to_repeat 68 71 143 (by decide) (by decide)
  · exact witness_to_repeat 69 20 203 (by decide) (by decide)
  · exact witness_to_repeat 70 0 30 (by decide) (by decide)
  · exact witness_to_repeat 71 4 112 (by decide) (by decide)
  · exact witness_to_repeat 72 0 47 (by decide) (by decide)
  · exact witness_to_repeat 73 16 74 (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem block4 (m : ℕ) (lo : 74 ≤ m) (hi : m ≤ 89) :
    ∃ a b : ℕ, a < b ∧ (step m)^[a] (m + 1) = (step m)^[b] (m + 1) := by
  interval_cases m
  · exact witness_to_repeat 74 7 29 (by decide) (by decide)
  · exact witness_to_repeat 75 0 42 (by decide) (by decide)
  · exact witness_to_repeat 76 1 53 (by decide) (by decide)
  · exact witness_to_repeat 77 0 29 (by decide) (by decide)
  · refine witness_to_repeat 78 141 456 (by decide) ?_
    exact Eq.trans (run_join 78 21 120 79 113 1018 (by decide : run 78 21 79 = 113) (by decide)) (Eq.symm (run_join 78 336 120 79 5060 1018 (run_join 78 216 120 79 5537 5060 (run_join 78 96 120 79 3082 5537 (by decide : run 78 96 79 = 3082) (by decide)) (by decide)) (by decide)))
  · exact witness_to_repeat 79 0 100 (by decide) (by decide)
  · exact witness_to_repeat 80 25 184 (by decide) (by decide)
  · exact witness_to_repeat 81 9 45 (by decide) (by decide)
  · exact witness_to_repeat 82 0 39 (by decide) (by decide)
  · exact witness_to_repeat 83 46 55 (by decide) (by decide)
  · exact witness_to_repeat 84 19 67 (by decide) (by decide)
  · refine witness_to_repeat 85 308 388 (by decide) ?_
    exact Eq.trans (run_join 85 188 120 86 15032 7484 (run_join 85 68 120 86 1720 15032 (by decide : run 85 68 86 = 1720) (by decide)) (by decide)) (Eq.symm (run_join 85 268 120 86 790 7484 (run_join 85 148 120 86 1814 790 (run_join 85 28 120 86 7412 1814 (by decide : run 85 28 86 = 7412) (by decide)) (by decide)) (by decide)))
  · exact witness_to_repeat 86 10 50 (by decide) (by decide)
  · exact witness_to_repeat 87 0 87 (by decide) (by decide)
  · exact witness_to_repeat 88 0 99 (by decide) (by decide)
  · exact witness_to_repeat 89 15 132 (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem block5 (m : ℕ) (lo : 90 ≤ m) (hi : m ≤ 105) :
    ∃ a b : ℕ, a < b ∧ (step m)^[a] (m + 1) = (step m)^[b] (m + 1) := by
  interval_cases m
  · exact witness_to_repeat 90 12 28 (by decide) (by decide)
  · exact witness_to_repeat 91 3 155 (by decide) (by decide)
  · exact witness_to_repeat 92 31 59 (by decide) (by decide)
  · exact witness_to_repeat 93 0 127 (by decide) (by decide)
  · exact witness_to_repeat 94 1 189 (by decide) (by decide)
  · exact witness_to_repeat 95 0 55 (by decide) (by decide)
  · exact witness_to_repeat 96 38 170 (by decide) (by decide)
  · exact witness_to_repeat 97 55 191 (by decide) (by decide)
  · exact witness_to_repeat 98 22 61 (by decide) (by decide)
  · exact witness_to_repeat 99 14 172 (by decide) (by decide)
  · refine witness_to_repeat 100 19 295 (by decide) ?_
    exact Eq.trans (by decide : run 100 19 101 = 920) (Eq.symm (run_join 100 175 120 101 170 920 (run_join 100 55 120 101 559 170 (by decide : run 100 55 101 = 559) (by decide)) (by decide)))
  · exact witness_to_repeat 101 14 22 (by decide) (by decide)
  · exact witness_to_repeat 102 114 186 (by decide) (by decide)
  · refine witness_to_repeat 103 383 509 (by decide) ?_
    exact Eq.trans (run_join 103 263 120 104 22195 446 (run_join 103 143 120 104 229 22195 (run_join 103 23 120 104 152 229 (by decide : run 103 23 104 = 152) (by decide)) (by decide)) (by decide)) (Eq.symm (run_join 103 389 120 104 509 446 (run_join 103 269 120 104 75889 509 (run_join 103 149 120 104 2270 75889 (run_join 103 29 120 104 1118 2270 (by decide : run 103 29 104 = 1118) (by decide)) (by decide)) (by decide)) (by decide)))
  · exact witness_to_repeat 104 10 220 (by decide) (by decide)
  · exact witness_to_repeat 105 0 75 (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem block6 (m : ℕ) (lo : 106 ≤ m) (hi : m ≤ 121) :
    ∃ a b : ℕ, a < b ∧ (step m)^[a] (m + 1) = (step m)^[b] (m + 1) := by
  interval_cases m
  · exact witness_to_repeat 106 1 49 (by decide) (by decide)
  · exact witness_to_repeat 107 10 230 (by decide) (by decide)
  · refine witness_to_repeat 108 71 393 (by decide) ?_
    exact Eq.trans (by decide : run 108 71 109 = 940) (Eq.symm (run_join 108 273 120 109 13270 940 (run_join 108 153 120 109 10294 13270 (run_join 108 33 120 109 221 10294 (by decide : run 108 33 109 = 221) (by decide)) (by decide)) (by decide)))
  · exact witness_to_repeat 109 0 176 (by decide) (by decide)
  · exact witness_to_repeat 110 3 63 (by decide) (by decide)
  · exact witness_to_repeat 111 0 36 (by decide) (by decide)
  · exact witness_to_repeat 112 1 76 (by decide) (by decide)
  · exact witness_to_repeat 113 7 119 (by decide) (by decide)
  · exact witness_to_repeat 114 57 159 (by decide) (by decide)
  · exact witness_to_repeat 115 78 142 (by decide) (by decide)
  · exact witness_to_repeat 116 36 96 (by decide) (by decide)
  · exact witness_to_repeat 117 65 185 (by decide) (by decide)
  · refine witness_to_repeat 118 0 266 (by decide) ?_
    exact Eq.trans (by decide : run 118 0 119 = 119) (Eq.symm (run_join 118 146 120 119 1568 119 (run_join 118 26 120 119 5440 1568 (by decide : run 118 26 119 = 5440) (by decide)) (by decide)))
  · exact witness_to_repeat 119 20 66 (by decide) (by decide)
  · exact witness_to_repeat 120 54 90 (by decide) (by decide)
  · exact witness_to_repeat 121 44 112 (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem block7 (m : ℕ) (lo : 122 ≤ m) (hi : m ≤ 137) :
    ∃ a b : ℕ, a < b ∧ (step m)^[a] (m + 1) = (step m)^[b] (m + 1) := by
  interval_cases m
  · exact witness_to_repeat 122 28 166 (by decide) (by decide)
  · refine witness_to_repeat 123 0 296 (by decide) ?_
    exact Eq.trans (by decide : run 123 0 124 = 124) (Eq.symm (run_join 123 176 120 124 983 124 (run_join 123 56 120 124 1091 983 (by decide : run 123 56 124 = 1091) (by decide)) (by decide)))
  · exact witness_to_repeat 124 1 61 (by decide) (by decide)
  · exact witness_to_repeat 125 92 118 (by decide) (by decide)
  · exact witness_to_repeat 126 30 50 (by decide) (by decide)
  · exact witness_to_repeat 127 0 10 (by decide) (by decide)
  · exact witness_to_repeat 128 20 36 (by decide) (by decide)
  · exact witness_to_repeat 129 63 85 (by decide) (by decide)
  · exact witness_to_repeat 130 72 217 (by decide) (by decide)
  · exact witness_to_repeat 131 25 37 (by decide) (by decide)
  · exact witness_to_repeat 132 0 61 (by decide) (by decide)
  · exact witness_to_repeat 133 174 202 (by decide) (by decide)
  · refine witness_to_repeat 134 90 262 (by decide) ?_
    exact Eq.trans (by decide : run 134 90 135 = 3012) (Eq.symm (run_join 134 142 120 135 14046 3012 (run_join 134 22 120 135 2976 14046 (by decide : run 134 22 135 = 2976) (by decide)) (by decide)))
  · refine witness_to_repeat 135 9 279 (by decide) ?_
    exact Eq.trans (by decide : run 135 9 136 = 652) (Eq.symm (run_join 135 159 120 136 3892 652 (run_join 135 39 120 136 1451 3892 (by decide : run 135 39 136 = 1451) (by decide)) (by decide)))
  · exact witness_to_repeat 136 105 145 (by decide) (by decide)
  · exact witness_to_repeat 137 59 66 (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem block8 (m : ℕ) (lo : 138 ≤ m) (hi : m ≤ 153) :
    ∃ a b : ℕ, a < b ∧ (step m)^[a] (m + 1) = (step m)^[b] (m + 1) := by
  interval_cases m
  · exact witness_to_repeat 138 0 27 (by decide) (by decide)
  · exact witness_to_repeat 139 11 43 (by decide) (by decide)
  · exact witness_to_repeat 140 157 195 (by decide) (by decide)
  · refine witness_to_repeat 141 16 388 (by decide) ?_
    exact Eq.trans (by decide : run 141 16 142 = 802) (Eq.symm (run_join 141 268 120 142 52 802 (run_join 141 148 120 142 5002 52 (run_join 141 28 120 142 1397 5002 (by decide : run 141 28 142 = 1397) (by decide)) (by decide)) (by decide)))
  · refine witness_to_repeat 142 55 255 (by decide) ?_
    exact Eq.trans (by decide : run 142 55 143 = 2996) (Eq.symm (run_join 142 135 120 143 373 2996 (run_join 142 15 120 143 1645 373 (by decide : run 142 15 143 = 1645) (by decide)) (by decide)))
  · exact witness_to_repeat 143 53 118 (by decide) (by decide)
  · exact witness_to_repeat 144 28 50 (by decide) (by decide)
  · exact witness_to_repeat 145 47 227 (by decide) (by decide)
  · exact witness_to_repeat 146 69 105 (by decide) (by decide)
  · exact witness_to_repeat 147 0 180 (by decide) (by decide)
  · exact witness_to_repeat 148 0 156 (by decide) (by decide)
  · refine witness_to_repeat 149 291 312 (by decide) ?_
    exact Eq.trans (run_join 149 171 120 150 2238 660 (run_join 149 51 120 150 1281 2238 (by decide : run 149 51 150 = 1281) (by decide)) (by decide)) (Eq.symm (run_join 149 192 120 150 5070 660 (run_join 149 72 120 150 14613 5070 (by decide : run 149 72 150 = 14613) (by decide)) (by decide)))
  · exact witness_to_repeat 150 37 82 (by decide) (by decide)
  · refine witness_to_repeat 151 4 308 (by decide) ?_
    exact Eq.trans (by decide : run 151 4 152 = 662) (Eq.symm (run_join 151 188 120 152 1402 662 (run_join 151 68 120 152 9512 1402 (by decide : run 151 68 152 = 9512) (by decide)) (by decide)))
  · exact witness_to_repeat 152 4 160 (by decide) (by decide)
  · exact witness_to_repeat 153 11 52 (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem block9 (m : ℕ) (lo : 154 ≤ m) (hi : m ≤ 169) :
    ∃ a b : ℕ, a < b ∧ (step m)^[a] (m + 1) = (step m)^[b] (m + 1) := by
  interval_cases m
  · refine witness_to_repeat 154 61 292 (by decide) ?_
    exact Eq.trans (by decide : run 154 61 155 = 3134) (Eq.symm (run_join 154 172 120 155 6158 3134 (run_join 154 52 120 155 743 6158 (by decide : run 154 52 155 = 743) (by decide)) (by decide)))
  · exact witness_to_repeat 155 19 88 (by decide) (by decide)
  · exact witness_to_repeat 156 0 144 (by decide) (by decide)
  · exact witness_to_repeat 157 0 36 (by decide) (by decide)
  · exact witness_to_repeat 158 56 190 (by decide) (by decide)
  · exact witness_to_repeat 159 0 222 (by decide) (by decide)
  · refine witness_to_repeat 160 11 325 (by decide) ?_
    exact Eq.trans (by decide : run 160 11 161 = 818) (Eq.symm (run_join 160 205 120 161 17672 818 (run_join 160 85 120 161 553 17672 (by decide : run 160 85 161 = 553) (by decide)) (by decide)))
  · exact witness_to_repeat 161 15 43 (by decide) (by decide)
  · refine witness_to_repeat 162 117 314 (by decide) ?_
    exact Eq.trans (by decide : run 162 117 163 = 3568) (Eq.symm (run_join 162 194 120 163 1190 3568 (run_join 162 74 120 163 661 1190 (by decide : run 162 74 163 = 661) (by decide)) (by decide)))
  · refine witness_to_repeat 163 90 418 (by decide) ?_
    exact Eq.trans (by decide : run 163 90 164 = 2198) (Eq.symm (run_join 163 298 120 164 12788 2198 (run_join 163 178 120 164 967 12788 (run_join 163 58 120 164 11740 967 (by decide : run 163 58 164 = 11740) (by decide)) (by decide)) (by decide)))
  · exact witness_to_repeat 164 9 101 (by decide) (by decide)
  · exact witness_to_repeat 165 2 98 (by decide) (by decide)
  · exact witness_to_repeat 166 1 121 (by decide) (by decide)
  · exact witness_to_repeat 167 16 87 (by decide) (by decide)
  · exact witness_to_repeat 168 0 29 (by decide) (by decide)
  · exact witness_to_repeat 169 47 95 (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem block10 (m : ℕ) (lo : 170 ≤ m) (hi : m ≤ 185) :
    ∃ a b : ℕ, a < b ∧ (step m)^[a] (m + 1) = (step m)^[b] (m + 1) := by
  interval_cases m
  · exact witness_to_repeat 170 21 113 (by decide) (by decide)
  · exact witness_to_repeat 171 3 187 (by decide) (by decide)
  · refine witness_to_repeat 172 224 448 (by decide) ?_
    exact Eq.trans (run_join 172 104 120 173 2281 776 (by decide : run 172 104 173 = 2281) (by decide)) (Eq.symm (run_join 172 328 120 173 22951 776 (run_join 172 208 120 173 1082 22951 (run_join 172 88 120 173 931 1082 (by decide : run 172 88 173 = 931) (by decide)) (by decide)) (by decide)))
  · exact witness_to_repeat 173 106 160 (by decide) (by decide)
  · exact witness_to_repeat 174 0 123 (by decide) (by decide)
  · refine witness_to_repeat 175 120 290 (by decide) ?_
    exact Eq.trans (by decide : run 175 120 176 = 1094) (Eq.symm (run_join 175 170 120 176 31808 1094 (run_join 175 50 120 176 2539 31808 (by decide : run 175 50 176 = 2539) (by decide)) (by decide)))
  · exact witness_to_repeat 176 4 40 (by decide) (by decide)
  · refine witness_to_repeat 177 219 511 (by decide) ?_
    exact Eq.trans (run_join 177 99 120 178 40520 2764 (by decide : run 177 99 178 = 40520) (by decide)) (Eq.symm (run_join 177 391 120 178 1343 2764 (run_join 177 271 120 178 5026 1343 (run_join 177 151 120 178 14770 5026 (run_join 177 31 120 178 4555 14770 (by decide : run 177 31 178 = 4555) (by decide)) (by decide)) (by decide)) (by decide)))
  · exact witness_to_repeat 178 0 115 (by decide) (by decide)
  · exact witness_to_repeat 179 6 55 (by decide) (by decide)
  · exact witness_to_repeat 180 6 111 (by decide) (by decide)
  · exact witness_to_repeat 181 54 130 (by decide) (by decide)
  · exact witness_to_repeat 182 13 16 (by decide) (by decide)
  · refine witness_to_repeat 183 15 346 (by decide) ?_
    exact Eq.trans (by decide : run 183 15 184 = 1144) (Eq.symm (run_join 183 226 120 184 2267 1144 (run_join 183 106 120 184 2291 2267 (by decide : run 183 106 184 = 2291) (by decide)) (by decide)))
  · refine witness_to_repeat 184 19 355 (by decide) ?_
    exact Eq.trans (by decide : run 184 19 185 = 3884) (Eq.symm (run_join 184 235 120 185 8960 3884 (run_join 184 115 120 185 92 8960 (by decide : run 184 115 185 = 92) (by decide)) (by decide)))
  · exact witness_to_repeat 185 9 117 (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem block11 (m : ℕ) (lo : 186 ≤ m) (hi : m ≤ 201) :
    ∃ a b : ℕ, a < b ∧ (step m)^[a] (m + 1) = (step m)^[b] (m + 1) := by
  interval_cases m
  · exact witness_to_repeat 186 0 24 (by decide) (by decide)
  · exact witness_to_repeat 187 0 78 (by decide) (by decide)
  · refine witness_to_repeat 188 166 280 (by decide) ?_
    exact Eq.trans (run_join 188 46 120 189 34674 1338 (by decide : run 188 46 189 = 34674) (by decide)) (Eq.symm (run_join 188 160 120 189 789 1338 (run_join 188 40 120 189 9465 789 (by decide : run 188 40 189 = 9465) (by decide)) (by decide)))
  · exact witness_to_repeat 189 23 144 (by decide) (by decide)
  · exact witness_to_repeat 190 58 235 (by decide) (by decide)
  · exact witness_to_repeat 191 9 165 (by decide) (by decide)
  · refine witness_to_repeat 192 259 318 (by decide) ?_
    exact Eq.trans (run_join 192 139 120 193 1276 1240 (run_join 192 19 120 193 2420 1276 (by decide : run 192 19 193 = 2420) (by decide)) (by decide)) (Eq.symm (run_join 192 198 120 193 2273 1240 (run_join 192 78 120 193 23639 2273 (by decide : run 192 78 193 = 23639) (by decide)) (by decide)))
  · refine witness_to_repeat 193 335 465 (by decide) ?_
    exact Eq.trans (run_join 193 215 120 194 49 1148 (run_join 193 95 120 194 3205 49 (by decide : run 193 95 194 = 3205) (by decide)) (by decide)) (Eq.symm (run_join 193 345 120 194 991 1148 (run_join 193 225 120 194 2224 991 (run_join 193 105 120 194 6170 2224 (by decide : run 193 105 194 = 6170) (by decide)) (by decide)) (by decide)))
  · exact witness_to_repeat 194 6 42 (by decide) (by decide)
  · exact witness_to_repeat 195 3 63 (by decide) (by decide)
  · exact witness_to_repeat 196 1 41 (by decide) (by decide)
  · exact witness_to_repeat 197 32 93 (by decide) (by decide)
  · exact witness_to_repeat 198 96 186 (by decide) (by decide)
  · exact witness_to_repeat 199 41 181 (by decide) (by decide)
  · exact witness_to_repeat 200 56 81 (by decide) (by decide)
  · exact witness_to_repeat 201 0 84 (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem block12 (m : ℕ) (lo : 202 ≤ m) (hi : m ≤ 217) :
    ∃ a b : ℕ, a < b ∧ (step m)^[a] (m + 1) = (step m)^[b] (m + 1) := by
  interval_cases m
  · exact witness_to_repeat 202 118 187 (by decide) (by decide)
  · exact witness_to_repeat 203 0 65 (by decide) (by decide)
  · exact witness_to_repeat 204 16 142 (by decide) (by decide)
  · refine witness_to_repeat 205 0 332 (by decide) ?_
    exact Eq.trans (by decide : run 205 0 206 = 206) (Eq.symm (run_join 205 212 120 206 8702 206 (run_join 205 92 120 206 620 8702 (by decide : run 205 92 206 = 620) (by decide)) (by decide)))
  · exact witness_to_repeat 206 1 161 (by decide) (by decide)
  · refine witness_to_repeat 207 0 285 (by decide) ?_
    exact Eq.trans (by decide : run 207 0 208 = 208) (Eq.symm (run_join 207 165 120 208 3134 208 (run_join 207 45 120 208 748 3134 (by decide : run 207 45 208 = 748) (by decide)) (by decide)))
  · exact witness_to_repeat 208 35 101 (by decide) (by decide)
  · exact witness_to_repeat 209 16 51 (by decide) (by decide)
  · refine witness_to_repeat 210 72 454 (by decide) ?_
    exact Eq.trans (by decide : run 210 72 211 = 2392) (Eq.symm (run_join 210 334 120 211 1175 2392 (run_join 210 214 120 211 331 1175 (run_join 210 94 120 211 9820 331 (by decide : run 210 94 211 = 9820) (by decide)) (by decide)) (by decide)))
  · exact witness_to_repeat 211 0 100 (by decide) (by decide)
  · exact witness_to_repeat 212 10 150 (by decide) (by decide)
  · refine witness_to_repeat 213 15 466 (by decide) ?_
    exact Eq.trans (by decide : run 213 15 214 = 15976) (Eq.symm (run_join 213 346 120 214 12928 15976 (run_join 213 226 120 214 7993 12928 (run_join 213 106 120 214 18760 7993 (by decide : run 213 106 214 = 18760) (by decide)) (by decide)) (by decide)))
  · exact witness_to_repeat 214 23 220 (by decide) (by decide)
  · exact witness_to_repeat 215 29 68 (by decide) (by decide)
  · exact witness_to_repeat 216 0 72 (by decide) (by decide)
  · refine witness_to_repeat 217 93 539 (by decide) ?_
    exact Eq.trans (by decide : run 217 93 218 = 1028) (Eq.symm (run_join 217 419 120 218 20294 1028 (run_join 217 299 120 218 1585 20294 (run_join 217 179 120 218 1310 1585 (run_join 217 59 120 218 1268 1310 (by decide : run 217 59 218 = 1268) (by decide)) (by decide)) (by decide)) (by decide)))

set_option maxRecDepth 4096 in
private theorem block13 (m : ℕ) (lo : 218 ≤ m) (hi : m ≤ 233) :
    ∃ a b : ℕ, a < b ∧ (step m)^[a] (m + 1) = (step m)^[b] (m + 1) := by
  interval_cases m
  · exact witness_to_repeat 218 64 88 (by decide) (by decide)
  · exact witness_to_repeat 219 0 135 (by decide) (by decide)
  · refine witness_to_repeat 220 161 317 (by decide) ?_
    exact Eq.trans (run_join 220 41 120 221 21799 1388 (by decide : run 220 41 221 = 21799) (by decide)) (Eq.symm (run_join 220 197 120 221 2785 1388 (run_join 220 77 120 221 36617 2785 (by decide : run 220 77 221 = 36617) (by decide)) (by decide)))
  · exact witness_to_repeat 221 156 188 (by decide) (by decide)
  · exact witness_to_repeat 222 33 150 (by decide) (by decide)
  · refine witness_to_repeat 223 224 334 (by decide) ?_
    exact Eq.trans (run_join 223 104 120 224 413 1286 (by decide : run 223 104 224 = 413) (by decide)) (Eq.symm (run_join 223 214 120 224 1367 1286 (run_join 223 94 120 224 4802 1367 (by decide : run 223 94 224 = 4802) (by decide)) (by decide)))
  · exact witness_to_repeat 224 70 127 (by decide) (by decide)
  · exact witness_to_repeat 225 148 216 (by decide) (by decide)
  · exact witness_to_repeat 226 168 228 (by decide) (by decide)
  · exact witness_to_repeat 227 16 26 (by decide) (by decide)
  · exact witness_to_repeat 228 0 47 (by decide) (by decide)
  · refine witness_to_repeat 229 333 411 (by decide) ?_
    exact Eq.trans (run_join 229 213 120 230 16874138 986 (run_join 229 93 120 230 160579 16874138 (by decide : run 229 93 230 = 160579) (by decide)) (by decide)) (Eq.symm (run_join 229 291 120 230 61214 986 (run_join 229 171 120 230 4375384 61214 (run_join 229 51 120 230 244838 4375384 (by decide : run 229 51 230 = 244838) (by decide)) (by decide)) (by decide)))
  · exact witness_to_repeat 230 16 68 (by decide) (by decide)
  · exact witness_to_repeat 231 7 79 (by decide) (by decide)
  · exact witness_to_repeat 232 38 107 (by decide) (by decide)
  · exact witness_to_repeat 233 12 105 (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem block14 (m : ℕ) (lo : 234 ≤ m) (hi : m ≤ 249) :
    ∃ a b : ℕ, a < b ∧ (step m)^[a] (m + 1) = (step m)^[b] (m + 1) := by
  interval_cases m
  · exact witness_to_repeat 234 76 166 (by decide) (by decide)
  · refine witness_to_repeat 235 340 500 (by decide) ?_
    exact Eq.trans (run_join 235 220 120 236 662 1100 (run_join 235 100 120 236 39914 662 (by decide : run 235 100 236 = 39914) (by decide)) (by decide)) (Eq.symm (run_join 235 380 120 236 4646 1100 (run_join 235 260 120 236 379 4646 (run_join 235 140 120 236 3505 379 (run_join 235 20 120 236 3674 3505 (by decide : run 235 20 236 = 3674) (by decide)) (by decide)) (by decide)) (by decide)))
  · exact witness_to_repeat 236 41 53 (by decide) (by decide)
  · exact witness_to_repeat 237 0 48 (by decide) (by decide)
  · refine witness_to_repeat 238 371 504 (by decide) ?_
    exact Eq.trans (run_join 238 251 120 239 37450 1208 (run_join 238 131 120 239 971 37450 (run_join 238 11 120 239 4645 971 (by decide : run 238 11 239 = 4645) (by decide)) (by decide)) (by decide)) (Eq.symm (run_join 238 384 120 239 1159 1208 (run_join 238 264 120 239 1168 1159 (run_join 238 144 120 239 833 1168 (run_join 238 24 120 239 1753 833 (by decide : run 238 24 239 = 1753) (by decide)) (by decide)) (by decide)) (by decide)))
  · exact witness_to_repeat 239 14 170 (by decide) (by decide)
  · refine witness_to_repeat 240 0 405 (by decide) ?_
    exact Eq.trans (by decide : run 240 0 241 = 241) (Eq.symm (run_join 240 285 120 241 25276 241 (run_join 240 165 120 241 11459 25276 (run_join 240 45 120 241 1570 11459 (by decide : run 240 45 241 = 1570) (by decide)) (by decide)) (by decide)))
  · exact witness_to_repeat 241 41 77 (by decide) (by decide)
  · exact witness_to_repeat 242 6 92 (by decide) (by decide)
  · exact witness_to_repeat 243 11 149 (by decide) (by decide)
  · refine witness_to_repeat 244 294 706 (by decide) ?_
    exact Eq.trans (run_join 244 174 120 245 23404 1406 (run_join 244 54 120 245 365 23404 (by decide : run 244 54 245 = 365) (by decide)) (by decide)) (Eq.symm (run_join 244 586 120 245 5120 1406 (run_join 244 466 120 245 680 5120 (run_join 244 346 120 245 664 680 (run_join 244 226 120 245 488 664 (run_join 244 106 120 245 12925 488 (by decide : run 244 106 245 = 12925) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)))
  · exact witness_to_repeat 245 24 106 (by decide) (by decide)
  · exact witness_to_repeat 246 0 140 (by decide) (by decide)
  · refine witness_to_repeat 247 367 409 (by decide) ?_
    exact Eq.trans (run_join 247 247 120 248 135302 2336 (run_join 247 127 120 248 7004 135302 (run_join 247 7 120 248 1306 7004 (by decide : run 247 7 248 = 1306) (by decide)) (by decide)) (by decide)) (Eq.symm (run_join 247 289 120 248 3014 2336 (run_join 247 169 120 248 4442 3014 (run_join 247 49 120 248 311 4442 (by decide : run 247 49 248 = 311) (by decide)) (by decide)) (by decide)))
  · exact witness_to_repeat 248 8 82 (by decide) (by decide)
  · refine witness_to_repeat 249 163 373 (by decide) ?_
    exact Eq.trans (run_join 249 43 120 250 76738 1198 (by decide : run 249 43 250 = 76738) (by decide)) (Eq.symm (run_join 249 253 120 250 11830 1198 (run_join 249 133 120 250 2452 11830 (run_join 249 13 120 250 503 2452 (by decide : run 249 13 250 = 503) (by decide)) (by decide)) (by decide)))

set_option maxRecDepth 4096 in
private theorem block15 (m : ℕ) (lo : 250 ≤ m) (hi : m ≤ 250) :
    ∃ a b : ℕ, a < b ∧ (step m)^[a] (m + 1) = (step m)^[b] (m + 1) := by
  interval_cases m
  · exact witness_to_repeat 250 56 146 (by decide) (by decide)

/-- Every first-branch orbit in the checked interval has a uniform bound. -/
theorem checkedRange (m : ℕ) (lo : 10 ≤ m) (hi : m ≤ 250) :
    ∃ B : ℕ, ∀ k : ℕ, (step m)^[k] (m + 1) ≤ B := by
  suffices ∃ a b : ℕ, a < b ∧ (step m)^[a] (m + 1) = (step m)^[b] (m + 1) by
    obtain ⟨i, j, hij, h⟩ := this
    exact bound_of_repeat (step m) (m + 1) i j hij h
  by_cases h0 : m ≤ 25
  · exact block0 m (by omega) h0
  by_cases h1 : m ≤ 41
  · exact block1 m (by omega) h1
  by_cases h2 : m ≤ 57
  · exact block2 m (by omega) h2
  by_cases h3 : m ≤ 73
  · exact block3 m (by omega) h3
  by_cases h4 : m ≤ 89
  · exact block4 m (by omega) h4
  by_cases h5 : m ≤ 105
  · exact block5 m (by omega) h5
  by_cases h6 : m ≤ 121
  · exact block6 m (by omega) h6
  by_cases h7 : m ≤ 137
  · exact block7 m (by omega) h7
  by_cases h8 : m ≤ 153
  · exact block8 m (by omega) h8
  by_cases h9 : m ≤ 169
  · exact block9 m (by omega) h9
  by_cases h10 : m ≤ 185
  · exact block10 m (by omega) h10
  by_cases h11 : m ≤ 201
  · exact block11 m (by omega) h11
  by_cases h12 : m ≤ 217
  · exact block12 m (by omega) h12
  by_cases h13 : m ≤ 233
  · exact block13 m (by omega) h13
  by_cases h14 : m ≤ 249
  · exact block14 m (by omega) h14
  exact block15 m (by omega) hi

/-- Boundedness for the remaining even parameters above 250. -/
def H1 : Prop :=
  ∀ m : ℕ, 250 < m → m % 2 = 0 → (∀ a : ℕ, 3 ≤ a → 4 * m + 4 ≠ 2 ^ a) →
    ∃ B : ℕ, ∀ k : ℕ, (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 1))^[k] (m + 1) % 2 = 1 → (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 1))^[k] (m + 1) ≤ B

/-- Boundedness for the remaining odd parameters above 250. -/
def H2 : Prop :=
  ∀ m : ℕ, 250 < m → m % 2 = 1 → (∀ a : ℕ, 3 ≤ a → 4 * m + 4 ≠ 2 ^ a) →
    ∃ B : ℕ, ∀ k : ℕ, (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 1))^[k] (m + 1) % 2 = 1 → (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 1))^[k] (m + 1) ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a210471_R1.H1 := by
  intro he ho m lo hex
  by_cases hm : m ≤ 250
  · obtain ⟨B, hB⟩ := checkedRange m lo hm
    exact ⟨B, fun k _ => hB k⟩
  · by_cases hpar : m % 2 = 0
    · exact he m (by omega) hpar hex
    · exact ho m (by omega) (by omega) hex

end OMA.R_oeis_a210471_R1_H1_R1
