import OMAStatements.S_mo_477465
import Mathlib

/-!
Appending a down-step to a nonnegative path ending in an up-step creates a peak,
so the weighted path recurrence has a correction term for paths ending in an up-step.
The UPD1 table is this weighted path table with its column index shifted by one.
The original table is a sum of diagonal translates of the weighted path table,
with coefficients given by the defining convolution for `S`.
-/

namespace OMA_mo_477465

open OMA.S_mo_477465 DyckStep
open scoped BigOperators

private abbrev Poly := Polynomial ℤ
private noncomputable abbrev z : Poly := Polynomial.X

/-- The entry at column `j` after processing the first `i` rows. -/
private noncomputable def F (c : Poly) : ℕ → ℕ → Poly
  | 0, _ => 1
  | i + 1, j => F c i j + c * (F c i i +
      ∑ k ∈ Finset.range (j - (i + 1)), z ^ (k + 1) * F c i (i + 1 + k))

private noncomputable def B (c : Poly) (i m : ℕ) : Poly :=
  F c i i + ∑ k ∈ Finset.range m, z ^ (k + 1) * F c i (i + 1 + k)

private theorem F_step (c : Poly) (i m : ℕ) :
    F c (i + 1) (i + 1 + m) = F c i (i + 1 + m) + c * B c i m := by
  simp [F, B]

private theorem F_diag (c : Poly) (i : ℕ) :
    F c (i + 1) (i + 1) = F c i (i + 1) + c * F c i i := by
  simpa [B] using F_step c i 0

private theorem F_grid (c : Poly) (i j : ℕ) (h : i < j) :
    F c (i + 1) (j + 1) = F c (i + 1) j + F c i (j + 1) +
      (c * z ^ (j - i) - 1) * F c i j := by
  obtain ⟨m, rfl⟩ : ∃ m, j = i + 1 + m := ⟨j - (i + 1), by omega⟩
  rw [show i + 1 + m + 1 = i + 1 + (m + 1) by omega, F_step, F_step c i m]
  simp [B, Finset.sum_range_succ, show i + 1 + m - i = m + 1 by omega]
  ring

private theorem getD_set_of_ne {α : Type*} (v : List α) (a d : α) {j k : ℕ}
    (h : j ≠ k) : (v.set j a).getD k d = v.getD k d := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem getD_set_self {α : Type*} (v : List α) (a d : α) {j : ℕ}
    (h : j < v.length) : (v.set j a).getD j d = a := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem inner_prefix (c : Poly) (n i : ℕ) (v : List Poly)
    (hi : i < n) (hv : v.length = n)
    (hrow : ∀ k, i ≤ k → k < n → v.getD k 0 = F c i k)
    (m : ℕ) (hm : i + 1 + m ≤ n) :
    let w := (List.range' (i + 1) m).foldl (fun acc j => stepPair c acc i j) v
    w.length = n ∧ w.getD i 0 = B c i m ∧
      ∀ k, i < k → k < n →
        w.getD k 0 = if k < i + 1 + m then F c (i + 1) k else F c i k := by
  induction m with
  | zero =>
    simp only [List.range'_zero, List.foldl_nil, B, Finset.range_zero, Finset.sum_empty,
      add_zero]
    exact ⟨hv, hrow i le_rfl hi, fun k hk hkn => by rw [if_neg (by omega), hrow k (by omega) hkn]⟩
  | succ m ih =>
    rw [List.range'_concat, List.foldl_append]
    simp only [one_mul, List.foldl_cons, List.foldl_nil]
    set w := (List.range' (i + 1) m).foldl (fun acc j => stepPair c acc i j) v
    obtain ⟨hw, hp, ht⟩ := ih (by omega)
    let j := i + 1 + m
    have hj : j < n := by dsimp [j]; omega
    have hij : i < j := by dsimp [j]; omega
    have hcurrent : w.getD j 0 = F c i j := by rw [ht j hij hj, if_neg (by omega)]
    change (stepPair c w i j).length = n ∧ (stepPair c w i j).getD i 0 = B c i (m + 1) ∧ _
    refine ⟨by simp [stepPair, hw], ?_, ?_⟩
    · simp only [stepPair, getD_set_of_ne _ _ _ hij.ne',
        getD_set_self _ _ _ (by omega : i < w.length), hp, hcurrent, B,
        Finset.sum_range_succ, show j - i = m + 1 by dsimp [j]; omega]
      ring
    · intro k hk hkn
      by_cases he : j = k
      · subst k
        rw [if_pos (by dsimp [j]; omega)]
        have hvj : j < w.length := by simpa [hw] using hj
        have hpair : (stepPair c w i j).getD j 0 = c * w.getD i 0 + w.getD j 0 := by
          unfold stepPair
          apply getD_set_self
          simpa only [List.length_set] using hvj
        rw [hpair, hp, hcurrent]
        change c * B c i m + F c i (i + 1 + m) = F c (i + 1) (i + 1 + m)
        rw [F_step, add_comm]
      · rw [show (stepPair c w i j).getD k 0 = w.getD k 0 by
              unfold stepPair
              rw [getD_set_of_ne _ _ _ he, getD_set_of_ne _ _ _ hk.ne]]
        rw [ht k hk hkn]
        congr 1
        apply propext
        dsimp [j] at he
        omega

private noncomputable def outerState (c : Poly) (n m : ℕ) : List Poly × List Poly :=
  let init := List.replicate n (1 : Poly)
  (List.range m).foldl
    (fun st i =>
      let v := innerLoop c n i st.1
      (v, st.2.set (i + 1) (v.getD (i + 1) 0))) (init, init)

private theorem outerState_succ (c : Poly) (n m : ℕ) :
    outerState c n (m + 1) =
      let st := outerState c n m
      let v := innerLoop c n m st.1
      (v, st.2.set (m + 1) (v.getD (m + 1) 0)) := by
  simp only [outerState, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Every completed row fixes one more diagonal entry of the output. -/
private theorem outer_prefix (c : Poly) (n m : ℕ) (hm : m < n) :
    let st := outerState c n m
    st.1.length = n ∧ st.2.length = n ∧
      (∀ k, m ≤ k → k < n → st.1.getD k 0 = F c m k) ∧
      ∀ k, k ≤ m → st.2.getD k 0 = F c k k := by
  induction m with
  | zero =>
    simp only [outerState, List.range_zero, List.foldl_nil, List.length_replicate, true_and, F]
    exact ⟨fun k _ hk => List.getD_replicate _ hk, fun k hk => by
      have : k = 0 := by omega
      subst k
      exact List.getD_replicate _ hm⟩
  | succ m ih =>
    rw [outerState_succ]
    obtain ⟨hv, ht, hrow, hdiag⟩ := ih (by omega)
    let st := outerState c n m
    let v := innerLoop c n m st.1
    obtain ⟨hvl, _, hnew⟩ := inner_prefix c n m st.1 (by omega) hv hrow
      (n - (m + 1)) (by omega)
    have hrow' : ∀ k, m + 1 ≤ k → k < n → v.getD k 0 = F c (m + 1) k := by
      intro k hk hkn
      simpa only [v, innerLoop, if_pos (by omega : k < m + 1 + (n - (m + 1)))] using
        hnew k (by omega) hkn
    refine ⟨hvl, by simpa only [List.length_set] using ht, hrow', ?_⟩
    change ∀ k, k ≤ m + 1 → (st.2.set (m + 1) (v.getD (m + 1) 0)).getD k 0 = F c k k
    intro k hk
    by_cases he : m + 1 = k
    · subst k
      rw [getD_set_self _ _ _ (by simpa only [st, ht] using hm)]
      exact hrow' _ le_rfl hm
    · rw [getD_set_of_ne _ _ _ he]
      exact hdiag k (by omega)

private theorem run_eq (c : Poly) (n i : ℕ) (hi : i < n) :
    (runAlgo c n).getD i 0 = F c i i := by
  exact (outer_prefix c n (n - 1) (by omega)).2.2.2 i (by omega)

/-- Each peak contributes the height immediately before its up-step. -/
private def score : ℕ → List DyckStep → ℕ
  | _, [] => 0
  | h, U :: D :: l => score h l + h
  | h, U :: l => score (h + 1) l
  | h, D :: l => score (h - 1) l

private def height (h : ℕ) (l : List DyckStep) : ℕ :=
  l.foldl (fun h s => match s with | U => h + 1 | D => h - 1) h

private theorem score_snoc (h : ℕ) (l : List DyckStep) (s : DyckStep) :
    score h (l ++ [s]) = score h l +
      if l.getLast? = some U ∧ s = D then height h l - 1 else 0 := by
  match l with
  | [] => cases s <;> simp [score]
  | [U] => cases s <;> simp [score, height]
  | [D] => cases s <;> simp [score]
  | U :: U :: l =>
    have ih := score_snoc (h + 1) (U :: l) s
    simpa only [List.cons_append, List.getLast?_cons_cons, score, height, List.foldl_cons] using ih
  | U :: D :: l =>
    have ih := score_snoc h l s
    cases l with
    | nil => cases s <;> simp [score]
    | cons t l =>
      simpa only [List.cons_append, List.getLast?_cons_cons, score, height, List.foldl_cons,
        Nat.add_one_sub_one, add_right_comm] using congrArg (· + h) ih
  | D :: t :: l =>
    have ih := score_snoc (h - 1) (t :: l) s
    simpa only [List.cons_append, List.getLast?_cons_cons, score, height, List.foldl_cons] using ih
termination_by l.length

private def valid (l : List DyckStep) : Prop :=
  ∀ i, (l.take i).count D ≤ (l.take i).count U

private theorem valid_total {l : List DyckStep} (h : valid l) : l.count D ≤ l.count U := by
  simpa using h l.length

private theorem valid_snoc (l : List DyckStep) (s : DyckStep) :
    valid (l ++ [s]) ↔ valid l ∧ (l ++ [s]).count D ≤ (l ++ [s]).count U := by
  constructor
  · intro h
    refine ⟨fun i => ?_, valid_total h⟩
    by_cases hi : i ≤ l.length
    · simpa only [List.take_append_of_le_length hi] using h i
    · simpa only [List.take_of_length_le (by omega : l.length ≤ i)] using
        (show l.count D ≤ l.count U from by
          simpa only [List.take_append_of_le_length le_rfl, List.take_length] using h l.length)
  · rintro ⟨h, ht⟩ i
    by_cases hi : i ≤ l.length
    · simpa only [List.take_append_of_le_length hi] using h i
    · simpa only [List.take_of_length_le (by simp; omega : (l ++ [s]).length ≤ i)] using ht

private theorem height_valid (l : List DyckStep) (hl : valid l) :
    height 0 l = l.count U - l.count D := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l s ih =>
    obtain ⟨hv, _⟩ := (valid_snoc l s).mp hl
    have := valid_total hv
    have hi := ih hv
    cases s <;> simp [height, List.foldl_append, List.count_append, height] at hi ⊢ <;> omega

private theorem score_stats (h : ℕ) (l : List DyckStep) :
    (peakStatsAux h l).1 = score h l + (peakStatsAux h l).2 ∧
    (peakStatsAux h l).2 ≤ l.count U ∧
    score h l ≤ (peakStatsAux h l).2 * (h + l.count U - (peakStatsAux h l).2) := by
  match l with
  | [] => simp [peakStatsAux, score]
  | [U] => simp [peakStatsAux, score]
  | U :: D :: l =>
    obtain ⟨he, hn, hb⟩ := score_stats h l
    simp only [peakStatsAux, score, List.count_cons_self, List.count_cons_of_ne
      (show D ≠ U by decide)]
    refine ⟨by omega, by omega, ?_⟩
    have hh : h ≤ h + l.count U - (peakStatsAux h l).2 := by omega
    rw [show h + (l.count U + 1) - ((peakStatsAux h l).2 + 1) =
      h + l.count U - (peakStatsAux h l).2 by omega, Nat.add_mul, one_mul]
    omega
  | U :: U :: l =>
    obtain ⟨he, hn, hb⟩ := score_stats (h + 1) (U :: l)
    simp only [peakStatsAux, score, List.count_cons_self] at hn hb ⊢
    refine ⟨he, by omega, ?_⟩
    rw [show h + (l.count U + 1 + 1) = h + 1 + (l.count U + 1) by omega]
    exact hb
  | D :: l =>
    obtain ⟨he, hn, hb⟩ := score_stats (h - 1) l
    simp only [peakStatsAux, score, List.count_cons_of_ne (show D ≠ U by decide)]
    exact ⟨he, hn, hb.trans (Nat.mul_le_mul_left _ (by omega))⟩
termination_by l.length

private theorem score_le (n : ℕ) (d : DyckWord) (hd : d.semilength = n) :
    score 0 d.toList ≤ n ^ 2 / 4 := by
  obtain ⟨_, hn, hb⟩ := score_stats 0 d.toList
  change d.toList.count U = n at hd
  rw [hd] at hn hb
  apply hb.trans
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)]
  have he : (peakStatsAux 0 d.toList).2 + (n - (peakStatsAux 0 d.toList).2) = n :=
    Nat.add_sub_of_le hn
  generalize (peakStatsAux 0 d.toList).2 = p at *
  have hsq : 0 ≤ ((p : ℤ) - (n - p : ℕ)) ^ 2 := sq_nonneg _
  have he' : (p : ℤ) + (n - p : ℕ) = n := by exact_mod_cast he
  have hh : ((p : ℤ) * (n - p : ℕ)) * 4 ≤ (n : ℤ) ^ 2 := by
    rw [← he']
    nlinarith
  simpa only [zero_add] using (show p * (n - p) * 4 ≤ n ^ 2 by exact_mod_cast hh)

private def snoc (s : DyckStep) : List DyckStep ↪ List DyckStep :=
  ⟨(· ++ [s]), fun _ _ h => List.append_cancel_right h⟩

private theorem snoc_apply (s : DyckStep) (l : List DyckStep) :
    snoc s l = l ++ [s] := rfl

private def words : ℕ → Finset (List DyckStep)
  | 0 => {[]}
  | n + 1 => (words n).map (snoc U) ∪ (words n).map (snoc D)

private theorem mem_words (l : List DyckStep) (n : ℕ) :
    l ∈ words n ↔ l.length = n := by
  induction l using List.reverseRecOn generalizing n with
  | nil => cases n <;> simp [words, snoc_apply]
  | append_singleton l s ih =>
    cases n with
    | zero => simp [words]
    | succ n =>
      cases s <;> simp [words, snoc_apply, ih]

private noncomputable def paths (a b : ℕ) : Finset (List DyckStep) := by
  classical
  exact (words (a + b)).filter fun l => l.count D = a ∧ l.count U = b ∧ valid l

private theorem len_counts (l : List DyckStep) : l.length = l.count D + l.count U := by
  induction l with
  | nil => rfl
  | cons s l ih => cases s <;> simp [ih] <;> omega

private theorem mem_paths {l : List DyckStep} {a b : ℕ} :
    l ∈ paths a b ↔ l.count D = a ∧ l.count U = b ∧ valid l := by
  classical
  rw [paths, Finset.mem_filter, mem_words]
  constructor
  · exact And.right
  · rintro ⟨ha, hb, hv⟩
    exact ⟨by rw [len_counts, ha, hb], ha, hb, hv⟩

private theorem mem_paths_U {l : List DyckStep} {a b : ℕ} :
    l ++ [U] ∈ paths a (b + 1) ↔ l ∈ paths a b := by
  rw [mem_paths, mem_paths, valid_snoc]
  simp only [List.count_append, List.count_singleton', reduceCtorEq, if_false, add_zero,
    if_true, Nat.add_right_cancel_iff]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩,
    fun h => ⟨h.1, h.2.1, h.2.2, (valid_total h.2.2).trans (Nat.le_succ _)⟩⟩

private theorem mem_paths_D {l : List DyckStep} {a b : ℕ} (h : a + 1 ≤ b) :
    l ++ [D] ∈ paths (a + 1) b ↔ l ∈ paths a b := by
  rw [mem_paths, mem_paths, valid_snoc]
  simp only [List.count_append, List.count_singleton', reduceCtorEq, if_false, add_zero,
    if_true, Nat.add_right_cancel_iff]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h' => ⟨h'.1, h'.2.1, h'.2.2, by
    rwa [h'.1, h'.2.1]⟩⟩

private theorem paths_upper (a b : ℕ) (h : b < a) : paths a b = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro l hl
  obtain ⟨ha, hb, hv⟩ := mem_paths.mp hl
  have := valid_total hv
  omega

private theorem paths_split (a b : ℕ) (h : a ≤ b) :
    paths (a + 1) (b + 1) =
      (paths (a + 1) b).map (snoc U) ∪ (paths a (b + 1)).map (snoc D) := by
  ext l
  induction l using List.reverseRecOn with
  | nil => simp [mem_paths, snoc_apply]
  | append_singleton l s _ =>
    cases s <;> simp [snoc_apply, mem_paths_U, mem_paths_D (Nat.succ_le_succ h)]

private theorem paths_lastU (a b : ℕ) :
    ((paths a (b + 1)).filter fun l => l.getLast? = some U) =
      (paths a b).map (snoc U) := by
  ext l
  induction l using List.reverseRecOn with
  | nil => simp [snoc_apply]
  | append_singleton l s _ =>
    cases s <;> simp [snoc_apply, mem_paths_U]

private theorem disjoint_snoc (L M : Finset (List DyckStep)) :
    Disjoint (L.map (snoc U)) (M.map (snoc D)) := by
  rw [Finset.disjoint_left]
  simp only [Finset.mem_map, snoc_apply]
  rintro _ ⟨l, _, rfl⟩ ⟨k, _, hk⟩
  simp at hk

/-- The weighted sum of nonnegative paths with `a` down-steps and `b` up-steps. -/
private noncomputable def W (a b : ℕ) : Poly := ∑ l ∈ paths a b, z ^ score 0 l

private theorem W_zero (b : ℕ) : W 0 b = 1 := by
  have he : paths 0 b = {List.replicate b U} := by
    ext l
    simp only [mem_paths, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, hu, _⟩
      have hh : ∀ s ∈ l, s = U := by
        intro s hs
        cases s with
        | U => rfl
        | D => have := List.count_pos_iff.mpr hs; omega
      have : l.length = b := by rw [len_counts, hd, hu, zero_add]
      rw [← this]
      exact List.eq_replicate_length.mpr hh
    · rintro rfl
      simp [valid, List.count_replicate]
  have hs (h : ℕ) (n : ℕ) : score h (List.replicate n U) = 0 := by
    induction n generalizing h with
    | zero => rfl
    | succ n ih =>
      cases n with
      | zero => rfl
      | succ n => simpa only [List.replicate_succ, score] using ih (h + 1)
  simp [W, he, hs]

private theorem W_upper (a b : ℕ) (h : b < a) : W a b = 0 := by
  simp [W, paths_upper a b h]

/-- An appended down-step creates a peak exactly when the preceding step was up. -/
private theorem W_grid (a b : ℕ) (h : a ≤ b) :
    W (a + 1) (b + 1) = W (a + 1) b + W a (b + 1) +
      (z ^ (b - a) - 1) * W a b := by
  classical
  unfold W
  rw [paths_split a b h, Finset.sum_union (disjoint_snoc _ _), Finset.sum_map, Finset.sum_map]
  have hu (l : List DyckStep) : z ^ score 0 ((snoc U) l) = z ^ score 0 l := by
    change z ^ score 0 (l ++ [U]) = _
    simp [score_snoc]
  simp only [hu, add_assoc]
  congr 1
  have he (l : List DyckStep) (hl : l ∈ paths a (b + 1)) :
      z ^ score 0 ((snoc D) l) = z ^ score 0 l +
        if l.getLast? = some U then (z ^ (b - a) - 1) * z ^ score 0 l else 0 := by
    obtain ⟨ha, hb, hv⟩ := mem_paths.mp hl
    change z ^ score 0 (l ++ [D]) = _
    rw [score_snoc, height_valid l hv, ha, hb, show b + 1 - a - 1 = b - a by omega]
    simp only [and_true]
    split
    · simp [pow_add]
      ring
    · simp
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib, ← Finset.sum_filter,
    paths_lastU, Finset.sum_map, ← Finset.mul_sum]
  simp only [hu]

private theorem W_diag (a : ℕ) : W (a + 1) (a + 1) = W a (a + 1) := by
  rw [W_grid a a le_rfl, W_upper (a + 1) a (by omega)]
  simp

private theorem W_R (n : ℕ) : W n n = R n := by
  classical
  let f (d : {d : DyckWord // d.semilength = n}) : ℕ := score 0 d.1.toList
  have hf (d : {d : DyckWord // d.semilength = n}) :
      sumPeakHeights d.1 - numPeaks d.1 = f d := by
    obtain ⟨he, _, _⟩ := score_stats 0 d.1.toList
    unfold sumPeakHeights numPeaks f
    omega
  have hw : (∑ d, z ^ f d) = W n n := by
    unfold W
    apply Finset.sum_bij (fun d _ => d.1.toList)
    · intro d _
      exact mem_paths.mpr ⟨d.1.semilength_eq_count_D.symm.trans d.2,
        d.2, d.1.count_D_le_count_U⟩
    · intro d _ e _ h
      exact Subtype.ext (DyckWord.ext h)
    · intro l hl
      obtain ⟨hd, hu, hv⟩ := mem_paths.mp hl
      exact ⟨⟨⟨l, hu.trans hd.symm, hv⟩, hu⟩, Finset.mem_univ _, rfl⟩
    · intros
      rfl
  rw [← hw, R]
  have hs : (∑ d, z ^ f d) =
      ∑ k ∈ Finset.range (n ^ 2 / 4 + 1),
        ∑ d ∈ Finset.univ with f d = k, z ^ f d := by
    rw [Finset.sum_fiberwise_eq_sum_filter]
    refine (Finset.sum_congr ?_ fun _ _ => rfl)
    rw [Finset.filter_true_of_mem]
    intro d _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (score_le n d.1 d.2))
  rw [hs]
  apply Finset.sum_congr rfl
  intro k _
  unfold T
  simp only [hf]
  rw [Finset.sum_congr rfl (g := fun _ => z ^ k) (fun d hd => by
    rw [(Finset.mem_filter.mp hd).2]), Finset.sum_const, ← natCast_zsmul]

/-- The diagonal and interior recurrences determine the triangular table. -/
private theorem F_unique (c : Poly) (G : ℕ → ℕ → Poly) (hz : ∀ j, G 0 j = 1)
    (hd : ∀ i, G (i + 1) (i + 1) = G i (i + 1) + c * G i i)
    (hg : ∀ i j, i < j → G (i + 1) (j + 1) =
      G (i + 1) j + G i (j + 1) + (c * z ^ (j - i) - 1) * G i j) :
    ∀ i j, i ≤ j → F c i j = G i j := by
  intro i
  induction i with
  | zero => intro j _; exact (hz j).symm
  | succ i ih =>
    intro j hj
    obtain ⟨m, rfl⟩ : ∃ m, j = i + 1 + m := ⟨j - (i + 1), by omega⟩
    clear hj
    induction m with
    | zero =>
      simp only [add_zero]
      rw [F_diag, hd, ih _ (by omega), ih _ le_rfl]
    | succ m hm =>
      rw [show i + 1 + (m + 1) = (i + 1 + m) + 1 by omega,
        F_grid c i _ (by omega), hg i _ (by omega), hm]
      rw [ih _ (by omega), ih _ (by omega)]

private theorem F_upd (i j : ℕ) (h : i ≤ j) : F z i j = W i (j + 1) := by
  apply F_unique z (fun a b => W a (b + 1)) (fun j => W_zero (j + 1)) _ _ i j h
  · intro a
    change W (a + 1) (a + 2) = W a (a + 2) + z * W a (a + 1)
    rw [W_grid a (a + 1) (by omega), W_diag a]
    simp
    ring
  · intro a b hab
    change W (a + 1) (b + 2) = W (a + 1) (b + 1) + W a (b + 2) +
      (z * z ^ (b - a) - 1) * W a (b + 1)
    rw [W_grid a (b + 1) (by omega), show b + 1 - a = b - a + 1 by omega, pow_succ']

/-- The original table is the convolution of the prefix table with the sequence of diagonal terms. -/
private noncomputable def G (i j : ℕ) : Poly :=
  ∑ k ∈ Finset.range (i + 1), S k * W (i - k) (j - k)

private theorem G_diag_value (i : ℕ) : G i i = S (i + 1) := by
  rw [G, S]
  calc
    (∑ k ∈ Finset.range (i + 1), S k * W (i - k) (i - k)) =
        ∑ k ∈ Finset.range (i + 1), S (i - k) * W (i - (i - k)) (i - (i - k)) := by
      simpa using (Finset.sum_range_reflect
        (fun k => S k * W (i - k) (i - k)) (i + 1)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      have := Finset.mem_range.mp hk
      rw [show i - (i - k) = k by omega, W_R, mul_comm]

private theorem G_succ (i j : ℕ) :
    G (i + 1) j = (∑ k ∈ Finset.range (i + 1), S k * W (i + 1 - k) (j - k)) +
      S (i + 1) := by
  simp [G, Finset.sum_range_succ _ (i + 1), W_zero]

private theorem G_diag (i : ℕ) : G (i + 1) (i + 1) = G i (i + 1) + 1 * G i i := by
  rw [G_succ, one_mul, G_diag_value i, G]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have := Finset.mem_range.mp hk
  rw [show i + 1 - k = (i - k) + 1 by omega, W_diag]

private theorem G_grid (i j : ℕ) (h : i < j) :
    G (i + 1) (j + 1) = G (i + 1) j + G i (j + 1) +
      (1 * z ^ (j - i) - 1) * G i j := by
  rw [G_succ, G_succ i j, one_mul, G, G, Finset.mul_sum]
  have hs : (∑ k ∈ Finset.range (i + 1), S k * W (i + 1 - k) (j + 1 - k)) =
      (∑ k ∈ Finset.range (i + 1), S k * W (i + 1 - k) (j - k)) +
      (∑ k ∈ Finset.range (i + 1), S k * W (i - k) (j + 1 - k)) +
      ∑ k ∈ Finset.range (i + 1), (z ^ (j - i) - 1) * (S k * W (i - k) (j - k)) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have := Finset.mem_range.mp hk
    rw [show i + 1 - k = i - k + 1 by omega, show j + 1 - k = j - k + 1 by omega,
      W_grid (i - k) (j - k) (by omega), show j - k - (i - k) = j - i by omega]
    ring
  rw [hs]
  abel

private theorem F_orig (i j : ℕ) (h : i ≤ j) : F 1 i j = G i j := by
  exact F_unique 1 G (fun j => by simp [G, S, W_zero]) G_diag G_grid i j h

end OMA_mo_477465

theorem OMA.solution : type_of% @OMA.S_mo_477465.main := by
  open OMA.S_mo_477465 OMA_mo_477465 in
  intro n i hi
  constructor
  · rw [algoOrig, run_eq _ _ _ hi, F_orig _ _ le_rfl, G_diag_value]
  · rw [algoUpd1, run_eq _ _ _ hi, F_upd _ _ le_rfl, ← W_diag, W_R]
