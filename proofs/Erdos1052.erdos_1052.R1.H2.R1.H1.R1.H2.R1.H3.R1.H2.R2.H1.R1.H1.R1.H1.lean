import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R2.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R2.H1.R1.H1.R1
-- Credit: @RiederIU

namespace LeafA

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen B_anti one_add_le_B tail_bound zleaf_bound B_nonneg two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def tbl : List (ℕ × ℕ × ℕ × List ℕ) := [
  (3, 1, 1, []),
  (7, 35840, 32919, []),
  (13, 33280, 32919, []),
  (19, 77520, 74383, []),
  (31, 4960, 4869, []),
  (37, 75480, 74383, []),
  (79, 316, 313, []),
  (157, 314, 313, []),
  (313, 1, 1, []),
  (499, 51397, 51396, []),
  (9739, 9739, 9738, []),
  (15583, 155830, 155829, [5, 7]),
  (38959, 1558360, 1558359, [7, 227, 733, 13, 193]),
  (487, 4870, 4869, [7, 5]),
  (15607, 249712, 249711, [7, 5, 31]),
  (39019, 390190, 390189, [73, 7]),
  (97549, 975490, 975489, [7, 167]),
  (1951, 249728, 249711, [47]),
  (24391, 24391, 24390, []),
  (3049, 12196, 12195, [7]),
  (61, 4880, 4869, [11]),
  (2917, 148767, 148766, [19, 5, 227, 269, 11, 7]),
  (29179, 1488129, 1488128, [13, 11, 23, 61, 353]),
  (46687, 466870, 466869, [7, 5]),
  (72949, 72949, 72948, []),
  (116719, 116719, 116718, []),
  (1459, 74409, 74383, []),
  (11677, 467080, 467079, [11, 5, 409, 37, 7]),
  (467119, 1868476, 1868475, [23]),
  (5839, 467120, 467079, []),
  (73, 74460, 74383, [5, 11]),
  (41149, 164596, 164595, [17]),
  (65839, 658390, 658389, [7, 17]),
  (823, 32920, 32919, [5, 29, 109]),
  (103, 32960, 32919, [5]),
  (5077, 258927, 258926, [11, 5, 59, 7, 97, 13]),
  (126949, 6474399, 6474398, [7, 31, 29, 967, 743, 17]),
  (2539, 129489, 129463, []),
  (10159, 518109, 518108, [11, 67, 199, 7, 13, 17]),
  (127, 129540, 129463, [11, 5]),
  (12703, 317575, 317574, [5, 151, 13]),
  (397, 158800, 158787, [13, 5, 17, 23]),
  (318349, 318349, 318348, []),
  (509359, 2037436, 2037435, [7]),
  (6367, 159175, 159174, [7, 5, 29, 73]),
  (497449, 4974490, 4974489, [19, 7]),
  (9949, 4974500, 4974489, [101, 19, 11, 7, 73]),
  (15919, 811869, 811868, [13, 7, 181, 659]),
  (199, 159200, 158787, []),
  (49957, 1248925, 1248924, [11, 5, 277, 13]),
  (199831, 10191381, 10191380, [79, 617, 11, 7, 19, 37]),
  (1998319, 101914269, 101914268, [1433, 7, 29, 13, 11]),
  (24979, 624475, 624462, []),
  (1249, 312250, 312231, [11, 97]),
  (5113, 20452, 20451, [5]),
  (127849, 6520299, 6520298, [13, 7, 23, 673]),
  (2557, 20456, 20451, []),
  (51157, 2046280, 2046279, [101, 5, 13, 557, 7]),
  (511579, 8185264, 8185263, [67, 17, 709]),
  (25579, 2046320, 2046279, []),
  (81853, 3274120, 3274119, [5, 13, 19, 11]),
  (2046349, 8185396, 8185395, [7]),
  (40927, 3274160, 3274119, []),
  (511591, 2046364, 2046363, [71]),
  (3197449, 12789796, 12789795, [23]),
  (63949, 2046368, 2046363, [7]),
  (1279, 20464, 20451, []),
  (31981, 127924, 127923, [167]),
  (319819, 319819, 319818, []),
  (511711, 20468440, 20468439, [7, 13, 239, 19, 11]),
  (15991, 127928, 127923, []),
  (319831, 3198310, 3198309, [11, 7]),
  (1998949, 1998949, 1998948, []),
  (3198319, 51173104, 51173103, [13, 109, 79]),
  (39979, 3198320, 3198309, [37]),
  (1999, 127936, 127923, [7]),
  (4999, 254949, 254948, [13, 7, 11, 347]),
  (5119, 261069, 261068, [29, 31, 37, 7, 19, 11]),
  (327619, 1310476, 1310475, [11]),
  (16381, 262096, 262095, [181, 7]),
  (163819, 8354769, 8354768, [47, 11, 19, 787, 13, 7]),
  (524221, 26735271, 26735270, [17, 41, 11, 1447, 97, 7]),
  (13105549, 524221960, 524221959, [11, 499, 13, 7, 787]),
  (20968879, 838755160, 838755159, [1483, 7, 31, 17]),
  (262111, 13367661, 13367635, []),
  (8191, 262112, 262095, []),
  (12798979, 319974475, 319974474, [7, 107, 37, 13]),
  (51195919, 204783676, 204783675, [23]),
  (639949, 159987250, 159987237, [19, 757, 7]),
  (12799, 159987500, 159987237, [11, 17, 43, 29, 13]),
  (819157, 8191570, 8191569, [19, 5]),
  (20478949, 20478949, 20478948, []),
  (409579, 8191580, 8191569, []),
  (32766367, 1310654680, 1310654679, [7, 5, 17, 163, 31]),
  (51197449, 204789796, 204789795, [11]),
  (1023949, 1310654720, 1310654679, [23, 883, 19]),
  (20479, 8191600, 8191569, [7, 173]),
  (1249939, 4999756, 4999755, [83]),
  (4999759, 19999036, 19999035, [11]),
  (62497, 999952, 999951, [11, 5]),
  (2499919, 127495869, 127495868, [59, 23, 43, 7, 13, 11]),
  (31249, 999968, 999951, []),
  (1999957, 101997807, 101997806, [17, 5, 23, 13, 7, 53]),
  (999979, 50998929, 50998903, []),
  (2499949, 127497399, 127497398, [7, 73, 367, 307, 131, 19]),
  (49999, 50998980, 50998903, [19, 53]),
  (204793, 8191720, 8191719, [5, 7, 41]),
  (102397, 8191760, 8191719, []),
  (51199, 8191840, 8191719, []),
  (3999949, 203997399, 203997398, [439, 13, 6779, 7, 4079, 31]),
  (79999, 101998725, 101998699, [193, 11, 919, 631, 31]),
  (5242807, 5242807, 5242806, []),
  (13107019, 524280760, 524280759, [107, 89, 151, 7, 11]),
  (32767549, 1671144999, 1671144998, [41, 17, 199, 18371, 1103, 139]),
  (655351, 2621404, 2621403, [7]),
  (81919, 2621408, 2621403, [19]),
  (131071, 131071, 131070, []),
  (199999, 199999, 199998, []),
  (524287, 524287, 524286, []),
  (799999, 799999, 799998, []),
  (1249999, 1249999, 1249998, []),
  (1310719, 1310719, 1310718, []),
  (3124999, 3124999, 3124998, []),
  (3276799, 3276799, 3276798, []),
  (4999999, 4999999, 4999998, []),
  (7812499, 7812499, 7812498, [])
]

def leafList : List ℕ := [3, 7, 19, 31, 79, 127, 199, 499, 1249, 1279, 1999, 4999, 5119, 8191, 12799, 20479, 31249, 49999, 51199, 79999, 81919, 131071, 199999, 524287, 799999, 1249999, 1310719, 3124999, 3276799, 4999999, 7812499]

def leafWit : List ℕ := [2, 3, 7, 29, 11, 17, 31, 19, 23, 79, 719, 839, 191, 1471, 47]

def look (c : ℕ) : List (ℕ × ℕ × ℕ × List ℕ) → Option (ℕ × ℕ)
  | [] => none
  | r :: t => if r.1 = c then some (r.2.1, r.2.2.1) else look c t

def numB (q : ℕ) : ℕ :=
  match look q tbl with
  | some x => (q + 1) * x.1
  | none => q + 1

def denB (q : ℕ) : ℕ :=
  match look q tbl with
  | some x => q * x.2
  | none => q - 1

def wt (q : ℕ) : ℚ := (numB q : ℚ) / (denB q : ℚ)

def S5 : List ℕ := [1, 2, 4, 5, 8, 10, 16, 20, 25, 32, 40, 50]

def special : List ℕ := [3, 7, 13, 19, 31, 37, 79, 157, 313, 499]

def links : List (ℕ × ℕ) := [(7, 13), (13, 103), (19, 37), (31, 61), (37, 73), (79, 157), (157, 313)]

def smallOdd : List ℕ := [3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

def nodeLe (p n d : ℕ) : Bool :=
  match look p tbl with
  | some x => decide ((p + 1) * x.1 * d ≤ p * x.2 * n)
  | none => false

def okCand (c n d : ℕ) (ws : List ℕ) (k : ℕ) : Bool :=
  decide ((2 * k * c - 1) % 3 ≠ 1) ||
  (ws.any (fun w => decide (1 < w) && (decide (w < 2 * k * c - 1) && decide ((2 * k * c - 1) % w = 0))) ||
  (decide (2 * k * c * d + 2 * n ≤ 2 * k * c * n) || nodeLe (2 * k * c - 1) n d))

def okBasic (c n d : ℕ) : Bool :=
  decide (0 < d) && (decide (d ≤ n) && decide (n * c ≤ c * d + n))

def okWin (c n d : ℕ) (ws : List ℕ) : Bool :=
  decide (53 ≤ c) && (decide (51 * c * d + n ≤ 51 * c * n) && S5.all (fun k => okCand c n d ws k))

def okSpec (c n d : ℕ) : Bool :=
  links.all (fun l => decide (c ≠ l.1) || nodeLe l.2 n d) &&
  (decide (c ≠ 499) || decide (102794 * d + 2 * n ≤ 102794 * n))

def okRow (r : ℕ × ℕ × ℕ × List ℕ) : Bool :=
  okBasic r.1 r.2.1 r.2.2.1 &&
  ((decide (r.1 ∈ special) || okWin r.1 r.2.1 r.2.2.1 r.2.2.2) && okSpec r.1 r.2.1 r.2.2.1)

set_option maxRecDepth 100000 in
theorem tbl_ok : tbl.all okRow = true := by decide +kernel

theorem look_mem : ∀ (t : List (ℕ × ℕ × ℕ × List ℕ)) (c n d : ℕ),
    look c t = some (n, d) → ∃ ws, (c, n, d, ws) ∈ t := by
  intro t
  induction t with
  | nil =>
    intro c n d h
    simp [look] at h
  | cons r t ih =>
    intro c n d h
    obtain ⟨c', n', d', ws⟩ := r
    by_cases hc : c' = c
    · have h' : some (n', d') = some (n, d) := by simpa [look, hc] using h
      simp only [Option.some.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨ws, by rw [hc]; exact List.mem_cons_self⟩
    · have h' : look c t = some (n, d) := by simpa [look, hc] using h
      obtain ⟨ws', hws'⟩ := ih c n d h'
      exact ⟨ws', List.mem_cons_of_mem _ hws'⟩

theorem row_facts {c n d : ℕ} {ws : List ℕ} (h : (c, n, d, ws) ∈ tbl) :
    (0 < d ∧ d ≤ n ∧ n * c ≤ c * d + n) ∧
    (c ∈ special ∨ (53 ≤ c ∧ 51 * c * d + n ≤ 51 * c * n ∧ ∀ k ∈ S5, okCand c n d ws k = true)) ∧
    (∀ l ∈ links, c ≠ l.1 ∨ nodeLe l.2 n d = true) ∧
    (c ≠ 499 ∨ 102794 * d + 2 * n ≤ 102794 * n) := by
  have h0 := List.all_eq_true.mp tbl_ok _ h
  simp only [okRow, okBasic, okWin, okSpec, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h0
  exact h0

theorem wt_none {q : ℕ} (h : look q tbl = none) (hq : 1 ≤ q) :
    wt q = ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
  have e : wt q = ((q + 1 : ℕ) : ℚ) / ((q - 1 : ℕ) : ℚ) := by
    simp only [wt, numB, denB, h]
  rw [e, Nat.cast_add, Nat.cast_one, Nat.cast_sub hq, Nat.cast_one]

theorem wt_some {q n d : ℕ} (h : look q tbl = some (n, d)) :
    wt q = (((q : ℚ) + 1) * (n : ℚ)) / ((q : ℚ) * (d : ℚ)) := by
  have e : wt q = (((q + 1) * n : ℕ) : ℚ) / ((q * d : ℕ) : ℚ) := by
    simp only [wt, numB, denB, h]
  rw [e, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

theorem wt_bounds {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ wt p ∧ wt p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℚ) < p := by linarith
  cases hl : look p tbl with
  | none =>
    rw [wt_none hl (by omega)]
    exact ⟨one_add_le_B hp, le_rfl⟩
  | some x =>
    obtain ⟨n, d⟩ := x
    obtain ⟨ws, hmem⟩ := look_mem tbl p n d hl
    obtain ⟨⟨hd0, hdn, hup⟩, -, -, -⟩ := row_facts hmem
    have hd0' : (0 : ℚ) < d := by exact_mod_cast hd0
    have hdn' : (d : ℚ) ≤ n := by exact_mod_cast hdn
    have hup' : (n : ℚ) * p ≤ p * d + n := by exact_mod_cast hup
    rw [wt_some hl]
    constructor
    · rw [show (1 : ℚ) + 1 / (p : ℚ) = ((p : ℚ) + 1) / p by field_simp]
      rw [div_le_div_iff₀ hp0 (mul_pos hp0 hd0')]
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1) hp0.le) (sub_nonneg.mpr hdn')]
    · rw [div_le_div_iff₀ (mul_pos hp0 hd0') (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hup' (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1)]

theorem B_le_frac {m n d : ℕ} (hm : 2 ≤ m) (hd : 0 < d) (h : (m + 1) * d + 2 * n ≤ (m + 1) * n) :
    ((m : ℚ) + 1) / ((m : ℚ) - 1) ≤ (n : ℚ) / (d : ℚ) := by
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have h' : ((m : ℚ) + 1) * d + 2 * n ≤ ((m : ℚ) + 1) * n := by exact_mod_cast h
  rw [div_le_div_iff₀ (by linarith) hd']
  linarith

theorem nodeLe_sound {p n d : ℕ} (hp : 2 ≤ p) (hd : 0 < d) (h : nodeLe p n d = true) :
    wt p ≤ (n : ℚ) / (d : ℚ) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  cases hl : look p tbl with
  | none => simp [nodeLe, hl] at h
  | some x =>
    obtain ⟨n', d'⟩ := x
    obtain ⟨ws, hmem⟩ := look_mem tbl p n' d' hl
    obtain ⟨⟨hd0, -, -⟩, -, -, -⟩ := row_facts hmem
    have hd0' : (0 : ℚ) < d' := by exact_mod_cast hd0
    have h1 : (p + 1) * n' * d ≤ p * d' * n := by simpa [nodeLe, hl] using h
    have h1' : ((p : ℚ) + 1) * n' * d ≤ p * d' * n := by exact_mod_cast h1
    rw [wt_some hl, div_le_div_iff₀ (mul_pos (by linarith) hd0') hd']
    linarith

theorem window_k : ∀ k ∈ List.range 51, k = 0 ∨ k ∈ S5 ∨ ∃ g ∈ smallOdd, g ∣ k := by
  decide +kernel

theorem smallOdd_ok : ∀ g ∈ smallOdd, g.Prime ∧ g ≠ 2 ∧ g ≠ 5 ∧ g < 53 := by
  decide +kernel

theorem links_ok : ∀ l ∈ links, l.1.Prime ∧ l.1 ≠ 2 ∧ l.1 ≠ 5 ∧
    l.2 ∈ ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ∧ l.1 ∣ l.2 + 1 := by
  decide +kernel

theorem special_cases : ∀ c ∈ special, c = 3 ∨ c = 313 ∨ c = 499 ∨ ∃ l ∈ links, l.1 = c := by
  decide +kernel

theorem step_ok {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ a + 1) * (1 + 5 ^ e) * (∏ p ∈ P, (p + 1)) = 2 ^ (a + 1) * 5 ^ e * (∏ p ∈ P, p))
    (no2mod3 : ∀ p ∈ P, p % 3 ≠ 2)
    (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ⊆ P)
    (no313 : ∀ p ∈ P, ¬ 313 ∣ p + 1)
    {p0 : ℕ} (hp0 : p0 ∈ P) (hd0 : 499 ∣ p0 + 1) (hs0 : 102793 ≤ p0) :
    ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      wt c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * wt p ≤ wt c := by
  obtain ⟨-, -, unique, -, -, -, -, -⟩ := facts prime (hK5 e) balance
  intro p hp c hc hdiv hmin hne
  have pp := prime p hp
  have cp := prime c hc
  have hp2 : 2 ≤ p := pp.1.two_le
  have hc2 : 2 ≤ c := cp.1.two_le
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc2
  cases hl : look c tbl with
  | none => exact absurd (wt_none hl (by omega)) hne
  | some x =>
    obtain ⟨n, d⟩ := x
    obtain ⟨ws, hmem⟩ := look_mem tbl c n d hl
    obtain ⟨⟨hdpos, hdn, -⟩, hkind, hlinks, h499⟩ := row_facts hmem
    have hdq : (0 : ℚ) < d := by exact_mod_cast hdpos
    have key : wt p ≤ (n : ℚ) / (d : ℚ) := by
      rcases hkind with hsp | ⟨hc53, hedge, hcand⟩
      · rcases special_cases c hsp with h3 | h313 | h499c | ⟨l, hl1, hl2⟩
        · rw [h3] at hdiv
          exact absurd (by omega) (no2mod3 p hp)
        · rw [h313] at hdiv
          exact absurd hdiv (no313 p hp)
        · rw [h499c] at hdiv
          have e1 := unique 499 (by norm_num) (by decide) (by decide) p hp p0 hp0 hdiv hd0
          have hs : 102793 ≤ p := by rw [e1]; exact hs0
          refine (wt_bounds hp2).2.trans ((B_anti (a := 102793) (by norm_num) hs).trans ?_)
          exact B_le_frac (m := 102793) (by norm_num) hdpos (h499.resolve_left (fun h => h h499c))
        · obtain ⟨lp, l2, l5, lD, ldvd⟩ := links_ok l hl1
          rw [← hl2] at hdiv
          have e1 := unique l.1 lp l2 (fun h => l5 (Finset.mem_singleton.mp h)) p hp l.2 (core lD) hdiv ldvd
          have hn := (hlinks l hl1).resolve_left (fun h => h hl2.symm)
          rw [e1]
          exact nodeLe_sound (by rw [← e1]; exact hp2) hdpos hn
      · have h2 : 2 ∣ p + 1 := by
          rcases pp.1.eq_two_or_odd with h | h
          · exact absurd h pp.2
          · omega
        have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two cp.1).mpr (Ne.symm cp.2)
        obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hdiv
        have hk1 : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with h | h
          · rw [h] at hk
            simp at hk
          · exact h
        have hdnq : (d : ℚ) ≤ n := by exact_mod_cast hdn
        by_cases hbig : 51 ≤ k
        · have hkq : (51 : ℚ) ≤ k := by exact_mod_cast hbig
          have hpq : (p : ℚ) + 1 = 2 * c * k := by exact_mod_cast hk
          have hedgeq : (51 : ℚ) * c * d + n ≤ 51 * c * n := by exact_mod_cast hedge
          have hpq2 : (2 : ℚ) ≤ p := by exact_mod_cast hp2
          refine (wt_bounds hp2).2.trans ?_
          rw [div_le_div_iff₀ (by linarith) hdq]
          have hp' : (p : ℚ) = 2 * c * k - 1 := by linarith
          rw [hp']
          nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℚ) ≤ c) (sub_nonneg.mpr hdnq))
            (sub_nonneg.mpr hkq)]
        · rcases window_k k (List.mem_range.mpr (by omega)) with h0 | hS | ⟨g, hg, hgk⟩
          · omega
          · have hcd := hcand k hS
            have e : 2 * k * c = p + 1 := by rw [hk]; ring
            simp only [okCand, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              List.any_eq_true, e, Nat.add_sub_cancel] at hcd
            rcases hcd with h3 | ⟨w, -, hw1, hw2, hw3⟩ | hB | hN
            · have h32 := no2mod3 p hp
              have h30 : p % 3 = 0 := by omega
              have e3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp.1).mp
                (Nat.dvd_of_mod_eq_zero h30)
              have hmul := Nat.mul_le_mul_left (2 * c) hk1
              omega
            · have hw := (Nat.dvd_prime pp.1).mp (Nat.dvd_of_mod_eq_zero hw3)
              omega
            · exact (wt_bounds hp2).2.trans (B_le_frac hp2 hdpos hB)
            · exact nodeLe_sound hp2 hdpos hN
          · obtain ⟨gp, g2, g5, glt⟩ := smallOdd_ok g hg
            have hgd : g ∣ p + 1 := by rw [hk]; exact Dvd.dvd.mul_left hgk (2 * c)
            have hle := hmin g gp g2 (fun h => g5 (Finset.mem_singleton.mp h)) hgd
            omega
    rw [wt_some hl]
    have e2 : ((c : ℚ) + 1) * (n : ℚ) / ((c : ℚ) * (d : ℚ)) = (1 + 1 / (c : ℚ)) * ((n : ℚ) / (d : ℚ)) := by
      field_simp
    rw [e2]
    exact mul_le_mul_of_nonneg_left key (by positivity)

def leafChk (s t : ℕ) : Bool :=
  decide (10000000 < 2 ^ s * 5 ^ t - 1) || (decide (2 ^ s * 5 ^ t - 1 ∈ leafList) ||
  (decide ((2 ^ s * 5 ^ t - 1) % 3 = 2) || (decide (2 ^ s * 5 ^ t - 1 ≤ 1) ||
  leafWit.any (fun w => decide (1 < w) && (decide (w < 2 ^ s * 5 ^ t - 1) &&
    decide ((2 ^ s * 5 ^ t - 1) % w = 0))))))

set_option maxRecDepth 100000 in
theorem leaf_table :
    (List.range 24).all (fun s => (List.range 11).all (fun t => leafChk s t)) = true := by
  decide +kernel

theorem leafList_two_le : ∀ q ∈ leafList, 2 ≤ q := by decide +kernel

theorem leafList_nodup : leafList.Nodup := by decide +kernel

theorem small_leaf {q s t : ℕ} (hq : q.Prime) (h3 : q % 3 ≠ 2) (hform : q + 1 = 2 ^ s * 5 ^ t)
    (hX : q ≤ 10000000) : q ∈ leafList := by
  have hs : s < 24 := by
    by_contra hcon
    have h1 : 2 ^ 24 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 1 ≤ 5 ^ t := Nat.one_le_pow _ _ (by norm_num)
    have h4 := Nat.mul_le_mul h1 h2
    norm_num at h4
    omega
  have ht : t < 11 := by
    by_contra hcon
    have h1 : 5 ^ 11 ≤ 5 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
    have h4 := Nat.mul_le_mul h2 h1
    norm_num at h4
    omega
  have hc := List.all_eq_true.mp (List.all_eq_true.mp leaf_table s (List.mem_range.mpr hs)) t
    (List.mem_range.mpr ht)
  simp only [leafChk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    ← hform, Nat.add_sub_cancel] at hc
  rcases hc with h | h | h | h | ⟨w, -, hw1, hw2, hw3⟩
  · omega
  · exact h
  · exact absurd h h3
  · have := hq.two_le
    omega
  · have hw := (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hw3)
    omega

theorem tail_lemma (T : Finset ℕ)
    (hT : ∀ q ∈ T, ∃ s t, 10000000 < q ∧ 1 ≤ s ∧ q + 1 = 2 ^ s * 5 ^ t) :
    ∏ q ∈ T, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((10000001 : ℚ) / 9999997) ^ 12 := by
  choose! Sf Tf hST using hT
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => min (Tf q) 11) (t := Finset.range 12)
    (fun q _ => Finset.mem_range.mpr (by omega))]
  have hfib : ∀ j ∈ Finset.range 12,
      ∏ q ∈ T.filter (fun q => min (Tf q) 11 = j), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (10000001 : ℚ) / 9999997 := by
    intro j hj
    by_cases hj11 : j < 11
    · have h := tail_bound _ (T.filter (fun q => min (Tf q) 11 = j)) 10000000 rfl (by norm_num)
        (fun q hq => (hST q (Finset.mem_filter.mp hq).1).1.le)
        (fun q hq q' hq' hlt => by
          obtain ⟨hqT, hqj⟩ := Finset.mem_filter.mp hq
          obtain ⟨hqT', hqj'⟩ := Finset.mem_filter.mp hq'
          have e1 : Tf q = j := by omega
          have e2 : Tf q' = j := by omega
          have f1 := (hST q hqT).2.2
          have f2 := (hST q' hqT').2.2
          rw [e1] at f1
          rw [e2] at f2
          have hss : Sf q < Sf q' := by
            by_contra hcon
            have h1 : 2 ^ (Sf q') ≤ 2 ^ (Sf q) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h2 := Nat.mul_le_mul_right (5 ^ j) h1
            omega
          have h1 : 2 ^ (Sf q + 1) ≤ 2 ^ (Sf q') := Nat.pow_le_pow_right (by norm_num) hss
          have h2 := Nat.mul_le_mul_right (5 ^ j) h1
          have h3 : 2 ^ (Sf q + 1) * 5 ^ j = 2 * (2 ^ (Sf q) * 5 ^ j) := by ring
          omega)
      refine h.trans ?_
      norm_num
    · have hj' : j = 11 := by
        have := Finset.mem_range.mp hj
        omega
      subst hj'
      have h := zleaf_bound (z := 5) (by norm_num) 11 (by norm_num)
        (T.filter (fun q => min (Tf q) 11 = 11))
        (fun q hq => by
          obtain ⟨hqT, hqj⟩ := Finset.mem_filter.mp hq
          exact ⟨Sf q, Tf q, (hST q hqT).2.1, by omega, (hST q hqT).2.2⟩)
      refine h.trans ?_
      norm_num
  calc ∏ j ∈ Finset.range 12, ∏ q ∈ T.filter (fun q => min (Tf q) 11 = j),
        (((q : ℚ) + 1) / ((q : ℚ) - 1))
      ≤ ∏ _j ∈ Finset.range 12, ((10000001 : ℚ) / 9999997) :=
        Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun q hq =>
          B_nonneg (by have := (hST q (Finset.mem_filter.mp hq).1).1; omega)) hfib
    _ = ((10000001 : ℚ) / 9999997) ^ 12 := by rw [Finset.prod_const, Finset.card_range]

def NL : ℕ := (leafList.map numB).prod

def DL : ℕ := (leafList.map denB).prod

def a2 : ℕ := 2 ^ 21

def a5 : ℕ := 5 ^ 284

set_option maxRecDepth 100000 in
theorem final_key :
    (a2 + 1) * (a5 + 1) * NL * 10000001 ^ 12 < 2 * a2 * a5 * DL * 9999997 ^ 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem DL_pos : 0 < DL := by decide +kernel

theorem prod_map_div (f g : ℕ → ℕ) (l : List ℕ) :
    (l.map (fun q => (f q : ℚ) / (g q : ℚ))).prod =
      ((l.map f).prod : ℚ) / ((l.map g).prod : ℚ) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, ih, Nat.cast_mul, div_mul_div_comm]

theorem leaf_bound (L : Finset ℕ) (hprime : ∀ q ∈ L, q.Prime ∧ q ≠ 2) (h3 : ∀ q ∈ L, q % 3 ≠ 2)
    (hleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({5} : Finset ℕ)) :
    ∏ q ∈ L, wt q ≤ (NL : ℚ) / (DL : ℚ) * ((10000001 : ℚ) / 9999997) ^ 12 := by
  have hform : ∀ q ∈ L, ∃ s t, 1 ≤ s ∧ q + 1 = 2 ^ s * 5 ^ t := by
    intro q hq
    obtain ⟨s, t, hst⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := 5) (by omega)
      (fun c hc hc2 hcd => Finset.mem_singleton.mp (hleaf q hq c hc hc2 hcd))
    refine ⟨s, t, ?_, hst⟩
    by_contra hs
    have hs0 : s = 0 := by omega
    rw [hs0, pow_zero, one_mul] at hst
    have hodd : (5 ^ t) % 2 = 1 := by simp [Nat.pow_mod]
    rcases (hprime q hq).1.eq_two_or_odd with h | h
    · exact (hprime q hq).2 h
    · omega
  have hwt0 : ∀ q ∈ L, 0 ≤ wt q := fun q hq => by
    have h := (wt_bounds (hprime q hq).1.two_le).1
    have h' : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => q ≤ 10000000) wt]
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun q hq => hwt0 q (Finset.mem_filter.mp hq).1) ?_
  · have hsub : L.filter (fun q => q ≤ 10000000) ⊆ leafList.toFinset := by
      intro q hq
      obtain ⟨hqL, hqX⟩ := Finset.mem_filter.mp hq
      obtain ⟨s, t, -, hst⟩ := hform q hqL
      exact List.mem_toFinset.mpr (small_leaf (hprime q hqL).1 (h3 q hqL) hst hqX)
    have h1 := Finset.prod_le_prod_of_subset_of_one_le (f := wt) hsub
      (fun q hq => hwt0 q (Finset.mem_filter.mp hq).1)
      (fun q hq _ => by
        have h2 := leafList_two_le q (List.mem_toFinset.mp hq)
        have h := (wt_bounds h2).1
        have h' : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
        linarith)
    refine h1.trans (le_of_eq ?_)
    rw [List.prod_toFinset wt leafList_nodup]
    exact prod_map_div numB denB leafList
  · refine (Finset.prod_le_prod (fun q hq => hwt0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => (wt_bounds (hprime q (Finset.mem_filter.mp hq).1).1.two_le).2)).trans ?_
    exact tail_lemma _ (fun q hq => by
      obtain ⟨hqL, hqX⟩ := Finset.mem_filter.mp hq
      obtain ⟨s, t, hs1, hst⟩ := hform q hqL
      exact ⟨s, t, by omega, hs1, hst⟩)
  · positivity

theorem arith_gen (A2 A5 N Dn X Y : ℚ) (h2 : 0 < A2) (h5 : 0 < A5) (hD : 0 < Dn) (hY : 0 < Y)
    (hk : (A2 + 1) * (A5 + 1) * N * X ^ 12 < 2 * A2 * A5 * Dn * Y ^ 12) :
    (1 + 1 / A2) * (1 + 1 / A5) * (N / Dn * (X / Y) ^ 12) < 2 := by
  have hpos : 0 < A2 * A5 * Dn * Y ^ 12 := mul_pos (mul_pos (mul_pos h2 h5) hD) (pow_pos hY 12)
  have e : (1 + 1 / A2) * (1 + 1 / A5) * (N / Dn * (X / Y) ^ 12) =
      ((A2 + 1) * (A5 + 1) * N * X ^ 12) / (A2 * A5 * Dn * Y ^ 12) := by
    field_simp
  rw [e, div_lt_iff₀ hpos]
  linarith

theorem contra {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ a + 1) * (1 + 5 ^ e) * (∏ p ∈ P, (p + 1)) = 2 ^ (a + 1) * 5 ^ e * (∏ p ∈ P, p))
    (no2mod3 : ∀ p ∈ P, p % 3 ≠ 2)
    (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ⊆ P)
    (no313 : ∀ p ∈ P, ¬ 313 ∣ p + 1)
    (h499 : ∃ p ∈ P, ∃ k : ℕ, p + 1 = 499 * k ∧ k % 6 = 2 ∧ 102793 ≤ p)
    (ha : 21 ≤ a) (he : 284 ≤ e) : False := by
  obtain ⟨p0, hp0, k0, hk0, -, hs0⟩ := h499
  have hd0 : 499 ∣ p0 + 1 := ⟨k0, hk0⟩
  obtain ⟨L, hsub, hleaf, hprod⟩ := master_gen prime (hK5 e) (by positivity) balance wt
    (fun p hp => wt_bounds (prime p hp).1.two_le)
    (step_ok prime balance no2mod3 core no313 hp0 hd0 hs0)
  have hL := leaf_bound L (fun q hq => prime q (hsub hq)) (fun q hq => no2mod3 q (hsub hq)) hleaf
  have hL0 : 0 ≤ ∏ q ∈ L, wt q := Finset.prod_nonneg fun q hq => by
    have h := (wt_bounds (prime q (hsub hq)).1.two_le).1
    have h' : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith
  have h2 : a2 ≤ 2 ^ a := by
    show 2 ^ 21 ≤ 2 ^ a
    exact Nat.pow_le_pow_right (by norm_num) ha
  have h5 : a5 ≤ 5 ^ e := by
    show 5 ^ 284 ≤ 5 ^ e
    exact Nat.pow_le_pow_right (by norm_num) he
  generalize (5 ^ e : ℕ) = K at hprod h5
  have a2pos : (0 : ℚ) < (a2 : ℚ) := by
    have h : 0 < a2 := by
      show 0 < 2 ^ 21
      positivity
    exact_mod_cast h
  have a5pos : (0 : ℚ) < (a5 : ℚ) := by
    have h : 0 < a5 := by
      show 0 < 5 ^ 284
      positivity
    exact_mod_cast h
  have a2q : (a2 : ℚ) ≤ (2 : ℚ) ^ a := by exact_mod_cast h2
  have Kq : (a5 : ℚ) ≤ (K : ℚ) := by exact_mod_cast h5
  have Kpos : (0 : ℚ) < (K : ℚ) := lt_of_lt_of_le a5pos Kq
  have x := one_div_le_one_div_of_le a2pos a2q
  have y := one_div_le_one_div_of_le a5pos Kq
  have eK : ((1 + K : ℕ) : ℚ) / (K : ℚ) = 1 + 1 / (K : ℚ) := by
    rw [Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  rw [eK] at hprod
  have b : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (K : ℚ)) ≤ (1 + 1 / (a2 : ℚ)) * (1 + 1 / (a5 : ℚ)) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have c := mul_le_mul b hL hL0 (by positivity)
  have hk : ((a2 : ℚ) + 1) * ((a5 : ℚ) + 1) * (NL : ℚ) * (10000001 : ℚ) ^ 12 <
      2 * (a2 : ℚ) * (a5 : ℚ) * (DL : ℚ) * (9999997 : ℚ) ^ 12 := by exact_mod_cast final_key
  have fin := arith_gen (a2 : ℚ) (a5 : ℚ) (NL : ℚ) (DL : ℚ) 10000001 9999997 a2pos a5pos
    (by exact_mod_cast DL_pos) (by norm_num) hk
  exact absurd (hprod.trans c) (not_le.mpr fin)

end LeafA

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1_H1_R1.H1 := by
  refine ⟨20, ?_⟩
  intro n
  dsimp only
  intro hn repeated _ _ _ emin _ no2mod3 core _ no313 _ _ h499
  by_contra hbig
  obtain ⟨prime, -, balance⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup hn repeated
  exact LeafA.contra prime balance no2mod3 core no313 h499 (by omega) (by omega)
