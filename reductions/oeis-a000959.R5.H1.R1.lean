import OMAReductions.R_oeis_a000959_R5
import Mathlib.Tactic

-- Reduction oeis-a000959.R5.H1.R1 of step oeis-a000959.R5.H1
-- Credit: @kumoricc1222
-- Filtered DiagonalBands reduction of `R5.H1` (`∀ t ≥ 200, gilbreath (b 2) t 1 ≤ 2`).
-- Under strong induction on depth, `R2.H1` cells `< 6` (0, 2, 4) and any cell whose
-- constant row-run left boundary jump absorbs its value are discharged automatically.
-- Thus `R5.H1` reduces to: (H1) the filtered `≥ 6` non-run-absorbed interior R2.H1
-- inequality, and (H2) the tail right-edge input budget for `i ≥ 199`.

namespace OMA.R_oeis_a000959_R5_H1_R1

open OMA.S_oeis_a000959

/-- Filtered interior diagonal inequality: only cells `≥ 6` not already absorbed
by a constant-run left boundary jump need checking. -/
def H1 : Prop :=
  ∀ t i : ℕ, 1 ≤ t → 1 ≤ i →
    6 ≤ gilbreath (b 2) t (i + 1) →
    (∀ l : ℕ, 1 ≤ l → l ≤ i →
      (∀ j : ℕ, l < j → j ≤ i + 1 → gilbreath (b 2) t j = gilbreath (b 2) t (i + 1)) →
      2 + |gilbreath (b 2) t (i + 1) - gilbreath (b 2) t l| < gilbreath (b 2) t (i + 1)) →
    gilbreath (b 2) t (i + 1) ≤
      2 + ∑ j ∈ Finset.range i, gilbreath (b 2) (t + 1 + j) (i - j)

/-- Tail right-edge input budget from `i ≥ 199` onward. -/
def H2 : Prop :=
  ∀ i : ℕ, 199 ≤ i →
    gilbreath (b 2) 1 (i + 1) ≤
      2 + ∑ j ∈ Finset.range i, gilbreath (b 2) (1 + j) (i - j)

lemma sieve_odd (k i : ℕ) : s k i % 2 = 1 := by
  induction k generalizing i with
  | zero => simp [s]
  | succ k ih => exact ih _

lemma s_strictMono (k : ℕ) : StrictMono (s k) := by
  induction k with
  | zero =>
    intro i j hij
    simp only [s]
    omega
  | succ k ih =>
    intro i j hij
    simp only [s]
    apply ih
    have hdiv : i / (s k (k + 1) - 1) ≤ j / (s k (k + 1) - 1) :=
      Nat.div_le_div_right (Nat.le_of_lt hij)
    omega

lemma s_ge_two_mul (k i : ℕ) : 2 * i + 1 ≤ s k i := by
  induction k generalizing i with
  | zero => simp [s]
  | succ k ih =>
    simp only [s]
    have h := ih (i + i / (s k (k + 1) - 1))
    calc
      2 * i + 1 ≤ 2 * (i + i / (s k (k + 1) - 1)) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)) 1
      _ ≤ s k (i + i / (s k (k + 1) - 1)) := h

lemma s_le_succ_stage (k i : ℕ) : s k i ≤ s (k + 1) i := by
  simp only [s]
  exact (s_strictMono k).monotone (Nat.le_add_right _ _)

lemma s_le_stage_of_le {k m : ℕ} (hkm : k ≤ m) (i : ℕ) : s k i ≤ s m i := by
  induction hkm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (s_le_succ_stage _ i)

lemma s_step_eq (k i : ℕ) (hi : i < s k (k + 1) - 1) : s (k + 1) i = s k i := by
  simp only [s, Nat.div_eq_of_lt hi, Nat.add_zero]

lemma s_eq_of_le_of_lt {k m i : ℕ} (hkm : k ≤ m) (hi : i < s k (k + 1) - 1) :
    s m i = s k i := by
  induction hkm with
  | refl => rfl
  | @step m hkm' ih =>
    have h1 : s k (k + 1) ≤ s m (k + 1) := s_le_stage_of_le hkm' (k + 1)
    have h2 : s m (k + 1) ≤ s m (m + 1) := (s_strictMono m).monotone (Nat.succ_le_succ hkm')
    rw [s_step_eq m i (by omega), ih]

lemma lucky_eq_s_of_lt (k i : ℕ) (hi : i < s k (k + 1) - 1) : lucky i = s k i := by
  unfold lucky
  by_cases hik : i ≤ k
  · have hbound : i < s i (i + 1) - 1 := by
      have := s_ge_two_mul i (i + 1)
      omega
    exact (s_eq_of_le_of_lt hik hbound).symm
  · exact s_eq_of_le_of_lt (by omega) hi

lemma tail_parity (t i : ℕ) (hi : 0 < i) :
    gilbreath (b 2) t i % 2 = if t = 0 then 1 else 0 := by
  induction t generalizing i with
  | zero =>
    simp only [gilbreath, b, if_neg (Nat.ne_of_gt hi), if_true]
    split
    · decide
    · have ho := sieve_odd i i
      unfold lucky
      omega
  | succ t ih =>
    simp only [gilbreath, Nat.succ_ne_zero, if_false]
    have hl := ih i hi
    have hr := ih (i + 1) (by omega)
    rcases le_total 0 (gilbreath (b 2) t (i + 1) - gilbreath (b 2) t i) with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega

lemma row_nonneg (t i : ℕ) (ht : 1 ≤ t) : 0 ≤ gilbreath (b 2) t i := by
  cases t with
  | zero => omega
  | succ t => exact abs_nonneg _

lemma gilbreath_add (x : ℕ → ℤ) (t d i : ℕ) :
    gilbreath x (t + d) i = gilbreath (fun j => gilbreath x t j) d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc]
    change |gilbreath x (t + d) (i + 1) - gilbreath x (t + d) i| =
      |gilbreath (fun j => gilbreath x t j) d (i + 1) - gilbreath (fun j => gilbreath x t j) d i|
    rw [ih (i + 1), ih i]

lemma edge_zero_tail_eq_col1 (t i : ℕ)
    (hz : ∀ j ∈ Finset.range i, gilbreath (b 2) (t + 1 + j) (i - j) = 0) :
    gilbreath (b 2) t (i + 1) = gilbreath (b 2) t 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h0 := hz 0 (Finset.mem_range.mpr (by omega))
    simp only [Nat.add_zero, Nat.sub_zero] at h0
    change |gilbreath (b 2) t (i + 1 + 1) - gilbreath (b 2) t (i + 1)| = 0 at h0
    have heq : gilbreath (b 2) t (i + 1 + 1) = gilbreath (b 2) t (i + 1) :=
      sub_eq_zero.mp (abs_eq_zero.mp h0)
    rw [heq]
    apply ih
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hcur := hz j (Finset.mem_range.mpr (by omega))
    have hnext := hz (j + 1) (Finset.mem_range.mpr (by omega))
    have h1 : t + 1 + (j + 1) = (t + 1 + j) + 1 := by omega
    have h2 : i + 1 - (j + 1) = i - j := by omega
    have h3 : i + 1 - j = (i - j) + 1 := by omega
    rw [h1, h2] at hnext
    rw [h3] at hcur
    change |gilbreath (b 2) (t + 1 + j) ((i - j) + 1) - gilbreath (b 2) (t + 1 + j) (i - j)| = 0 at hnext
    have hstep := sub_eq_zero.mp (abs_eq_zero.mp hnext)
    omega

lemma small_cell_interior (t i : ℕ) (ht : 1 ≤ t) (hi : 1 ≤ i)
    (hcol1 : gilbreath (b 2) t 1 ≤ 2) (hsmall : gilbreath (b 2) t (i + 1) < 6) :
    gilbreath (b 2) t (i + 1) ≤
      2 + ∑ j ∈ Finset.range i, gilbreath (b 2) (t + 1 + j) (i - j) := by
  have hnn_sum : 0 ≤ ∑ j ∈ Finset.range i, gilbreath (b 2) (t + 1 + j) (i - j) :=
    Finset.sum_nonneg (fun j _ => row_nonneg _ _ (by omega))
  by_cases h2 : gilbreath (b 2) t (i + 1) ≤ 2
  · omega
  · have hpar := tail_parity t (i + 1) (by omega)
    have htnz : t ≠ 0 := by omega
    simp only [if_neg htnz] at hpar
    have hnn_cell := row_nonneg t (i + 1) ht
    have h4 : gilbreath (b 2) t (i + 1) = 4 := by omega
    by_contra hbad
    push Not at hbad
    have hsum_lt2 : ∑ j ∈ Finset.range i, gilbreath (b 2) (t + 1 + j) (i - j) < 2 := by omega
    have hz : ∀ j ∈ Finset.range i, gilbreath (b 2) (t + 1 + j) (i - j) = 0 := by
      intro j hj
      have hterm_nn : 0 ≤ gilbreath (b 2) (t + 1 + j) (i - j) := row_nonneg _ _ (by omega)
      have hterm_le : gilbreath (b 2) (t + 1 + j) (i - j) ≤
          ∑ k ∈ Finset.range i, gilbreath (b 2) (t + 1 + k) (i - k) :=
        Finset.single_le_sum (fun k _ => row_nonneg _ _ (by omega)) hj
      have hj' := Finset.mem_range.mp hj
      have hp := tail_parity (t + 1 + j) (i - j) (by omega)
      simp only [show t + 1 + j ≠ 0 by omega, if_false] at hp
      omega
    have heq := edge_zero_tail_eq_col1 t i hz
    omega

lemma constant_cone_zero (x : ℕ → ℤ) (i n : ℕ) (v : ℤ)
    (h : ∀ j, i ≤ j → j ≤ i + (n + 1) → x j = v) :
    gilbreath x (n + 1) i = 0 := by
  induction n generalizing i with
  | zero =>
    change |x (i + 1) - x i| = 0
    rw [h (i + 1) (by omega) (by omega), h i (by omega) (by omega)]
    simp
  | succ n ih =>
    change |gilbreath x (n + 1) (i + 1) - gilbreath x (n + 1) i| = 0
    rw [ih (i + 1) (fun j hj1 hj2 => h j (by omega) (by omega)),
        ih i (fun j hj1 hj2 => h j (by omega) (by omega))]
    simp

lemma row_left_pulse (x : ℕ → ℤ) (i n : ℕ) (v : ℤ)
    (h : ∀ j, i < j → j ≤ i + (n + 1) → x j = v) :
    gilbreath x (n + 1) i = |v - x i| := by
  induction n with
  | zero =>
    change |x (i + 1) - x i| = |v - x i|
    rw [h (i + 1) (by omega) (by omega)]
  | succ n ih =>
    change |gilbreath x (n + 1) (i + 1) - gilbreath x (n + 1) i| = |v - x i|
    rw [constant_cone_zero x (i + 1) n v (fun j hj1 hj2 => h j (by omega) (by omega)),
        ih (fun j hj1 hj2 => h j (by omega) (by omega)), zero_sub, abs_neg, abs_abs]

lemma run_jump_interior (t i l : ℕ) (hl1 : 1 ≤ l) (hli : l ≤ i)
    (hrun : ∀ j, l < j → j ≤ i + 1 → gilbreath (b 2) t j = gilbreath (b 2) t (i + 1))
    (hjump : gilbreath (b 2) t (i + 1) ≤ 2 + |gilbreath (b 2) t (i + 1) - gilbreath (b 2) t l|) :
    gilbreath (b 2) t (i + 1) ≤
      2 + ∑ j ∈ Finset.range i, gilbreath (b 2) (t + 1 + j) (i - j) := by
  have hj_mem : i - l ∈ Finset.range i := Finset.mem_range.mpr (by omega)
  have hle_sum : gilbreath (b 2) (t + 1 + (i - l)) (i - (i - l)) ≤
      ∑ j ∈ Finset.range i, gilbreath (b 2) (t + 1 + j) (i - j) :=
    Finset.single_le_sum (fun j _ => row_nonneg _ _ (by omega)) hj_mem
  have hcol : i - (i - l) = l := by omega
  have hdepth : t + 1 + (i - l) = t + (i - l + 1) := by omega
  rw [hcol, hdepth, gilbreath_add] at hle_sum
  have hp := row_left_pulse (fun j => gilbreath (b 2) t j) l (i - l) (gilbreath (b 2) t (i + 1))
    (fun j hj1 hj2 => hrun j hj1 (by omega))
  rw [hp] at hle_sum
  omega

lemma interior_of_filtered (hfilt : H1) (t i : ℕ) (ht : 1 ≤ t) (hi : 1 ≤ i)
    (hcol1 : gilbreath (b 2) t 1 ≤ 2) :
    gilbreath (b 2) t (i + 1) ≤
      2 + ∑ j ∈ Finset.range i, gilbreath (b 2) (t + 1 + j) (i - j) := by
  by_cases hsmall : gilbreath (b 2) t (i + 1) < 6
  · exact small_cell_interior t i ht hi hcol1 hsmall
  · by_cases hjump : ∃ l, 1 ≤ l ∧ l ≤ i ∧
        (∀ j, l < j → j ≤ i + 1 → gilbreath (b 2) t j = gilbreath (b 2) t (i + 1)) ∧
        gilbreath (b 2) t (i + 1) ≤ 2 + |gilbreath (b 2) t (i + 1) - gilbreath (b 2) t l|
    · obtain ⟨l, hl1, hli, hrun, hle⟩ := hjump
      exact run_jump_interior t i l hl1 hli hrun hle
    · push Not at hjump
      exact hfilt t i ht hi (by omega) (fun l hl1 hli hrun => hjump l hl1 hli hrun)

lemma split_sum (t i : ℕ) :
    (∑ j ∈ Finset.range (i + 1), gilbreath (b 2) (t + j) (i + 1 - j)) =
    gilbreath (b 2) t (i + 1) +
      ∑ j ∈ Finset.range i, gilbreath (b 2) (t + 1 + j) (i - j) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.add_zero, Nat.sub_zero]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show t + (j + 1) = t + 1 + j by omega, show i + 1 - (j + 1) = i - j by omega]

lemma descend_edge (hfilt : H1) (t i : ℕ) (ht : 1 ≤ t)
    (previous : ∀ s : ℕ, 1 ≤ s → s < t + i → gilbreath (b 2) s 1 ≤ 2)
    (budget : gilbreath (b 2) t (i + 1) ≤
      2 + ∑ j ∈ Finset.range i, gilbreath (b 2) (t + j) (i - j)) :
    gilbreath (b 2) (t + i) 1 ≤ 2 := by
  induction i generalizing t with
  | zero => simpa using budget
  | succ i ih =>
    rw [split_sum] at budget
    let rest : ℤ := ∑ j ∈ Finset.range i, gilbreath (b 2) (t + 1 + j) (i - j)
    have available : gilbreath (b 2) t (i + 1) ≤ 2 + rest := by
      cases i with
      | zero =>
        have prior := previous t ht (by omega)
        simpa [rest] using prior
      | succ i =>
        exact interior_of_filtered hfilt t (i + 1) ht (by omega) (previous t ht (by omega))
    have positive := row_nonneg t (i + 1 + 1) ht
    change gilbreath (b 2) t (i + 1 + 1) ≤ 2 + (gilbreath (b 2) t (i + 1) + rest) at budget
    have next : gilbreath (b 2) (t + 1) (i + 1) ≤ 2 + rest := by
      change |gilbreath (b 2) t (i + 1 + 1) - gilbreath (b 2) t (i + 1)| ≤ 2 + rest
      exact abs_le.mpr ⟨by omega, by omega⟩
    rw [show t + (i + 1) = t + 1 + i by omega]
    exact ih (t + 1) (by omega) (fun s hs hy => previous s hs (by omega)) next

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 200000 in
lemma col1_lt_200 (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t < 200) :
    gilbreath (b 2) t 1 ≤ 2 := by
  let dropLoop : ℕ → List ℕ → ℕ → List ℕ := fun d =>
    List.rec (fun _ => []) (fun x _ rec c =>
      match c with
      | 0 => rec d
      | c' + 1 => x :: rec c')
  have hdrop : ∀ (d : ℕ), 0 < d → ∀ (xs : List ℕ) (c : ℕ), c ≤ d → ∀ (idx : ℕ),
      (dropLoop d xs c)[idx]? = xs[idx + (idx + (d - c)) / d]? := by
    intro d hd xs
    induction xs with
    | nil =>
      intro c _ idx
      simp [dropLoop]
    | cons x xs ih =>
      intro c hc idx
      cases c with
      | zero =>
        change (dropLoop d xs d)[idx]? = (x :: xs)[idx + (idx + (d - 0)) / d]?
        rw [ih d le_rfl idx, Nat.sub_self, Nat.add_zero, Nat.sub_zero]
        have heq : idx + (idx + d) / d = (idx + idx / d) + 1 := by
          rw [Nat.add_div_right _ hd]
          omega
        rw [heq]
        rfl
      | succ c =>
        change (x :: dropLoop d xs c)[idx]? = (x :: xs)[idx + (idx + (d - (c + 1))) / d]?
        cases idx with
        | zero =>
          have hdiv : (d - (c + 1)) / d = 0 := Nat.div_eq_of_lt (by omega)
          simp only [Nat.zero_add, hdiv, List.getElem?_cons_zero]
        | succ j =>
          simp only [List.getElem?_cons_succ]
          rw [ih c (by omega) j]
          have heq : j + 1 + (j + 1 + (d - (c + 1))) / d = (j + (j + (d - c)) / d) + 1 := by
            have h1 : j + 1 + (d - (c + 1)) = j + (d - c) := by omega
            rw [h1]
            omega
          rw [heq]
          rfl
  let stepSieve : ℕ → List ℕ → List ℕ := fun k xs =>
    match xs[k + 1]? with
    | some p => dropLoop (p - 1) xs (p - 1)
    | none => []
  let runSieve : List ℕ → ℕ → List ℕ := fun xs =>
    Nat.rec xs (fun k prev => stepSieve k prev)
  let initList : List ℕ := (List.range 700).map (fun n => 2 * n + 1)
  have hsieve_ok : ∀ k (idx v : ℕ), (runSieve initList k)[idx]? = some v → s k idx = v := by
    intro k
    induction k with
    | zero =>
      intro idx v hv
      change ((List.range 700).map (fun n => 2 * n + 1))[idx]? = some v at hv
      by_cases hlt : idx < 700
      · rw [List.getElem?_map, List.getElem?_range hlt] at hv
        simp only [Option.map_some, Option.some.injEq] at hv
        simp [s, hv]
      · rw [List.getElem?_eq_none (by simp; omega)] at hv
        simp at hv
    | succ k ih =>
      intro idx v hv
      change (stepSieve k (runSieve initList k))[idx]? = some v at hv
      dsimp only [stepSieve] at hv
      cases hp : (runSieve initList k)[k + 1]? with
      | none =>
        rw [hp] at hv
        simp at hv
      | some p =>
        rw [hp] at hv
        have hsk : s k (k + 1) = p := ih (k + 1) p hp
        have hpos : 0 < p - 1 := by
          have := s_ge_two_mul k (k + 1)
          omega
        rw [hdrop (p - 1) hpos (runSieve initList k) (p - 1) le_rfl idx,
          Nat.sub_self, Nat.add_zero] at hv
        have hprev := ih (idx + idx / (p - 1)) v hv
        simp only [s, hsk]
        exact hprev
  let L202 : List ℕ := [
    1, 3, 7, 9, 13, 15, 21, 25, 31, 33, 37, 43, 49, 51, 63, 67,
    69, 73, 75, 79, 87, 93, 99, 105, 111, 115, 127, 129, 133, 135, 141, 151,
    159, 163, 169, 171, 189, 193, 195, 201, 205, 211, 219, 223, 231, 235, 237, 241,
    259, 261, 267, 273, 283, 285, 289, 297, 303, 307, 319, 321, 327, 331, 339, 349,
    357, 361, 367, 385, 391, 393, 399, 409, 415, 421, 427, 429, 433, 451, 463, 475,
    477, 483, 487, 489, 495, 511, 517, 519, 529, 535, 537, 541, 553, 559, 577, 579,
    583, 591, 601, 613, 615, 619, 621, 631, 639, 643, 645, 651, 655, 673, 679, 685,
    693, 699, 717, 723, 727, 729, 735, 739, 741, 745, 769, 777, 781, 787, 801, 805,
    819, 823, 831, 841, 855, 867, 873, 883, 885, 895, 897, 903, 925, 927, 931, 933,
    937, 957, 961, 975, 979, 981, 991, 993, 997, 1009, 1011, 1021, 1023, 1029, 1039, 1041,
    1053, 1057, 1087, 1093, 1095, 1101, 1105, 1107, 1117, 1123, 1147, 1155, 1167, 1179, 1183, 1189,
    1197, 1201, 1203, 1209, 1219, 1231, 1233, 1245, 1249, 1251, 1261, 1263, 1275, 1281, 1285, 1291,
    1303, 1309, 1323, 1329, 1339, 1357, 1365, 1369, 1387, 1389
  ]
  have htake : (runSieve initList 39).take 202 = L202 := by
    dsimp only [runSieve, stepSieve, dropLoop, initList, L202]
    decide
  have hL202_40 : L202[40]? = some 205 := by dsimp only [L202]; decide
  have h40_eq : (runSieve initList 39)[40]? = some 205 := by
    have h1 : ((runSieve initList 39).take 202)[40]? = (runSieve initList 39)[40]? :=
      List.getElem?_take_of_lt (by decide)
    rw [← h1, htake, hL202_40]
  have hs39_40 : s 39 (39 + 1) = 205 := hsieve_ok 39 40 205 h40_eq
  have hlucky_eq : ∀ (n v : ℕ), L202[n]? = some v → lucky n = v := by
    intro n v hv
    have hn : n < 202 := by
      have : n < L202.length := by
        by_contra! hge
        rw [List.getElem?_eq_none hge] at hv
        simp at hv
      omega
    have hget : (runSieve initList 39)[n]? = some v := by
      have h1 : ((runSieve initList 39).take 202)[n]? = (runSieve initList 39)[n]? :=
        List.getElem?_take_of_lt hn
      rw [← h1, htake, hv]
    have hs := hsieve_ok 39 n v hget
    rw [lucky_eq_s_of_lt 39 n (by omega), hs]
  let bList : List ℤ := (2 : ℤ) :: (3 : ℤ) :: (5 : ℤ) :: (L202.drop 3).map Int.ofNat
  have hbList_len : bList.length = 202 := by dsimp only [bList, L202]; decide
  have hbList_ok : ∀ (n : ℕ) (v : ℤ), bList[n]? = some v → b 2 n = v := by
    intro n v hv
    cases n with
    | zero =>
      simp only [bList, List.getElem?_cons_zero, Option.some.injEq] at hv
      subst hv; simp [b]
    | succ n =>
      cases n with
      | zero =>
        simp only [bList, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv
        subst hv
        have h1 : lucky 1 = 3 := hlucky_eq 1 3 (by dsimp only [L202]; decide)
        simp [b, h1]
      | succ n =>
        cases n with
        | zero =>
          simp only [bList, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv
          subst hv; simp [b]
        | succ n =>
          simp only [bList, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_drop,
            Option.map_eq_some_iff] at hv
          obtain ⟨u, hu, rfl⟩ := hv
          have hl := hlucky_eq (3 + n) u hu
          have hne1 : 3 + n ≠ 0 := by omega
          have hne2 : 3 + n ≠ 2 := by omega
          have hidx : n + 1 + 1 + 1 = 3 + n := by omega
          simp only [b, hidx, if_neg hne1, if_neg hne2, hl]
          rfl
  let drow : List ℤ → List ℤ := fun l => l.zipWith (fun x y => |y - x|) l.tail
  let rowIt : ℕ → List ℤ := Nat.rec bList (fun _ prev => drow prev)
  have hdrow_len : ∀ l : List ℤ, (drow l).length = l.length - 1 := by
    intro l; simp [drow]
  have hrowIt_len : ∀ r, (rowIt r).length = 202 - r := by
    intro r
    induction r with
    | zero => exact hbList_len
    | succ r ih => change (drow (rowIt r)).length = _; rw [hdrow_len, ih]; omega
  have hrowIt_ok : ∀ r i, r + i ≤ 201 → (rowIt r)[i]? = some (gilbreath (b 2) r i) := by
    intro r
    induction r with
    | zero =>
      intro i hi
      have hlen : i < bList.length := by rw [hbList_len]; omega
      change bList[i]? = some (b 2 i)
      rw [List.getElem?_eq_getElem hlen]
      exact congrArg some (hbList_ok i _ (List.getElem?_eq_getElem hlen)).symm
    | succ r ih =>
      intro i hi
      change (drow (rowIt r))[i]? = some |gilbreath (b 2) r (i + 1) - gilbreath (b 2) r i|
      have hl := ih i (by omega)
      have hr := ih (i + 1) (by omega)
      simp only [drow, List.getElem?_zipWith, List.getElem?_tail, hl, hr]
  have hdecide : ∀ k ∈ List.range 200, k = 0 ∨ (rowIt k).getD 1 0 ≤ 2 := by
    dsimp only [rowIt, drow, bList, L202]
    decide
  have hmem := hdecide t (List.mem_range.mpr ht2)
  rcases hmem with rfl | hle
  · omega
  · have hget := hrowIt_ok t 1 (by omega)
    rw [List.getD_eq_getElem?_getD, hget] at hle
    exact hle

theorem main : H1 → H2 → OMA.R_oeis_a000959_R5.H1 := by
  intro hfilt htail t ht
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hlt : t < 200
    · exact col1_lt_200 t (by omega) hlt
    · obtain ⟨i, rfl⟩ : ∃ i, t = i + 1 := ⟨t - 1, by omega⟩
      have hi : 199 ≤ i := by omega
      rw [show i + 1 = 1 + i by omega]
      exact descend_edge hfilt 1 i (by decide)
        (fun s hs1 hs2 => by
          by_cases h200 : s < 200
          · exact col1_lt_200 s hs1 h200
          · exact ih s (by omega) (by omega))
        (htail i hi)

end OMA.R_oeis_a000959_R5_H1_R1
