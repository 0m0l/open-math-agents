import OMAStatements.S_mo_318774

open Filter
open scoped BigOperators Topology

namespace OMA.S_mo_318774

variable {A : Type*} [DecidableEq A]

private theorem average_empty (w : A → ℝ) (f : List A → ℝ) :
    average w ∅ f = f [] := by
  rw [average]
  simp

private theorem average_step (w : A → ℝ) {s : Finset A} (hs : s.Nonempty)
    (f : List A → ℝ) :
    average w s f =
      ∑ a ∈ s, (w a / ∑ b ∈ s, w b) * average w (s.erase a) (fun xs => f (a :: xs)) := by
  rw [average, dif_pos hs]
  exact Finset.sum_attach s
    (fun a => (w a / ∑ b ∈ s, w b) * average w (s.erase a) (fun xs => f (a :: xs)))

omit [DecidableEq A] in
private theorem weight_pos {w : A → ℝ} (hw : ∀ a, 0 < w a) {s : Finset A}
    (hs : s.Nonempty) : 0 < ∑ a ∈ s, w a :=
  Finset.sum_pos (fun a _ => hw a) hs

private theorem average_congr_on (w : A → ℝ) (s : Finset A) (f g : List A → ℝ)
    (h : ∀ xs : List A, (∀ x ∈ xs, x ∈ s) → f xs = g xs) :
    average w s f = average w s g := by
  induction s using Finset.strongInductionOn generalizing f g with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · rw [average_step w hs, average_step w hs]
      apply Finset.sum_congr rfl
      intro a ha
      congr 1
      apply ih _ (Finset.erase_ssubset ha)
      intro xs hxs
      apply h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact Finset.mem_of_mem_erase (hxs x hx)
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      simpa only [average_empty] using h [] (by simp)

private theorem average_filter (w : A → ℝ) (hw : ∀ a, 0 < w a) (s : Finset A) :
    ∀ (t : Finset A), t ⊆ s → ∀ f : List A → ℝ,
      average w s (fun xs => f (xs.filter (· ∈ t))) = average w t f := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro t hts f
    by_cases hs : s.Nonempty
    · let W := ∑ a ∈ s, w a
      let V := ∑ a ∈ t, w a
      let M := average w t f
      have hW : W ≠ 0 := ne_of_gt (weight_pos hw hs)
      have hsplit :
          average w s (fun xs => f (xs.filter (· ∈ t))) =
            ∑ a ∈ s, (w a / W) *
              (if a ∈ t then average w (t.erase a) (fun xs => f (a :: xs)) else M) := by
        rw [average_step w hs]
        apply Finset.sum_congr rfl
        intro a ha
        congr 1
        have hlt := Finset.erase_ssubset ha
        by_cases hat : a ∈ t
        · have hsub : t.erase a ⊆ s.erase a := by
            intro b hb
            rw [Finset.mem_erase] at hb ⊢
            exact ⟨hb.1, hts hb.2⟩
          rw [if_pos hat, ← ih (s.erase a) hlt (t.erase a) hsub]
          apply average_congr_on
          intro xs hxs
          have hfilter : xs.filter (· ∈ t) = xs.filter (· ∈ t.erase a) := by
            apply List.filter_congr
            intro x hx
            simp [(Finset.mem_erase.mp (hxs x hx)).1]
          simp [hat, hfilter]
        · have hsub : t ⊆ s.erase a := by
            intro b hb
            exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hat hb, hts hb⟩
          rw [if_neg hat]
          simpa [M, hat] using ih (s.erase a) hlt t hsub f
      rw [hsplit]
      change (∑ a ∈ s, (w a / W) *
          (if a ∈ t then average w (t.erase a) (fun xs => f (a :: xs)) else M)) = M
      have htSum : (∑ a ∈ t, w a * average w (t.erase a) (fun xs => f (a :: xs))) = V * M := by
        by_cases ht : t.Nonempty
        · have hV : V ≠ 0 := ne_of_gt (weight_pos hw ht)
          calc
            _ = ∑ a ∈ t, V * (w a / V * average w (t.erase a) (fun xs => f (a :: xs))) := by
              apply Finset.sum_congr rfl
              intro a ha
              field_simp
            _ = V * M := by
              rw [← Finset.mul_sum]
              exact congrArg (V * ·) (average_step w ht f).symm
        · have he : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
          simp [V, he]
      have hcomplement : (∑ a ∈ s \ t, w a) + V = W :=
        Finset.sum_sdiff hts
      apply (mul_left_cancel₀ hW)
      rw [Finset.mul_sum]
      calc
        _ = ∑ a ∈ s, w a *
            (if a ∈ t then average w (t.erase a) (fun xs => f (a :: xs)) else M) := by
          apply Finset.sum_congr rfl
          intro a ha
          field_simp
        _ = (∑ a ∈ s \ t, w a * M) +
            ∑ a ∈ t, w a * average w (t.erase a) (fun xs => f (a :: xs)) := by
          rw [← Finset.sum_sdiff hts (f := fun a => w a *
            (if a ∈ t then average w (t.erase a) (fun xs => f (a :: xs)) else M))]
          congr 1
          · apply Finset.sum_congr rfl
            intro a ha
            simp [(Finset.mem_sdiff.mp ha).2]
          · apply Finset.sum_congr rfl
            intro a ha
            simp [ha]
        _ = W * M := by
          rw [← Finset.sum_mul, htSum, ← add_mul, hcomplement]
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      have ht : t = ∅ := Finset.subset_empty.mp hts
      subst t
      simp [average_empty]

private theorem before_filter {t : Finset A} {a i : A} (ha : a ∈ t) (hi : i ∈ t)
    (xs : List A) : before a i (xs.filter (· ∈ t)) = before a i xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hxi : x = i
    · subst x
      simp [before, hi]
    by_cases hxa : x = a
    · subst x
      simp [before, ha, hxi]
    by_cases hxt : x ∈ t
    · simp [before, hxt, hxi, hxa, ih]
    · simp [before, hxt, hxi, hxa, ih]

private theorem rankTerm_filter {t : Finset A} {a i : A} (ha : a ∈ t) (hi : i ∈ t)
    (xs : List A) : rankTerm a i (xs.filter (· ∈ t)) = rankTerm a i xs := by
  simp [rankTerm, before_filter ha hi]

private theorem average_sum (w : A → ℝ) (s : Finset A) {B : Type*}
    (t : Finset B) (f : B → List A → ℝ) :
    average w s (fun xs => ∑ b ∈ t, f b xs) = ∑ b ∈ t, average w s (f b) := by
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · rw [average_step w hs]
      simp_rw [average_step w hs]
      calc
        _ = ∑ a ∈ s, ∑ b ∈ t, (w a / ∑ x ∈ s, w x) *
            average w (s.erase a) (fun xs => f b (a :: xs)) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [ih _ (Finset.erase_ssubset ha) (fun b xs => f b (a :: xs)), Finset.mul_sum]
        _ = _ := Finset.sum_comm
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      simp only [average_empty]

private theorem second_moment (w : A → ℝ) (hw : ∀ a, 0 < w a) (s : Finset A)
    (i : A) (hi : i ∈ s) (j : A) (hj : j ∈ s) :
    average w s (fun xs => rank s i xs * rank s j xs) =
      ∑ a ∈ s, ∑ b ∈ s, average w ({a, i, b, j} : Finset A)
        (fun xs => rankTerm a i xs * rankTerm b j xs) := by
  calc
    _ = average w s (fun xs => ∑ a ∈ s, ∑ b ∈ s,
        rankTerm a i xs * rankTerm b j xs) := by
      congr 1
      funext xs
      simp only [rank]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ a ∈ s, ∑ b ∈ s,
        average w s (fun xs => rankTerm a i xs * rankTerm b j xs) := by
      rw [average_sum]
      apply Finset.sum_congr rfl
      intro a ha
      exact average_sum w s s (fun b xs => rankTerm a i xs * rankTerm b j xs)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      let t : Finset A := {a, i, b, j}
      have hts : t ⊆ s := by
        intro x hx
        simp [t] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      rw [← average_filter w hw s t hts]
      congr 1
      funext xs
      rw [rankTerm_filter (by simp [t]) (by simp [t]),
          rankTerm_filter (by simp [t]) (by simp [t])]

private theorem mixed_moment (w : A → ℝ) (hw : ∀ a, 0 < w a) (s : Finset A)
    (k : ℕ) (i : Fin k → A) (hi : ∀ l, i l ∈ s) :
    average w s (fun xs => ∏ l, rank s (i l) xs) =
      ∑ a ∈ Fintype.piFinset (fun _ : Fin k => s),
        average w (comparisonLabels a i) (fun xs => ∏ l, rankTerm (a l) (i l) xs) := by
  calc
    _ = average w s (fun xs => ∑ a ∈ Fintype.piFinset (fun _ : Fin k => s),
          ∏ l, rankTerm (a l) (i l) xs) := by
      congr 1
      funext xs
      exact Finset.prod_univ_sum (fun _ => s) (fun l a => rankTerm a (i l) xs)
    _ = ∑ a ∈ Fintype.piFinset (fun _ : Fin k => s),
        average w s (fun xs => ∏ l, rankTerm (a l) (i l) xs) :=
      average_sum w s _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      have hts : comparisonLabels a i ⊆ s := by
        intro x hx
        simp only [comparisonLabels, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and] at hx
        rcases hx with ⟨l, rfl⟩ | ⟨l, rfl⟩
        · exact Fintype.mem_piFinset.mp ha l
        · exact hi l
      rw [← average_filter w hw s _ hts]
      congr 1
      funext xs
      apply Finset.prod_congr rfl
      intro l hl
      exact (rankTerm_filter
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩))
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩)) xs).symm

omit [DecidableEq A] in
private theorem sum_probability (w : A → ℝ) (hw : ∀ a, 0 < w a) {s : Finset A}
    (hs : s.Nonempty) : (∑ a ∈ s, w a / ∑ b ∈ s, w b) = 1 := by
  simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ (weight_pos hw hs).ne']

private theorem average_affine_le (w : A → ℝ) (hw : ∀ a, 0 < w a) (s : Finset A)
    (c d : ℝ) (f g : List A → ℝ) (h : ∀ xs, f xs ≤ c * g xs + d) :
    average w s f ≤ c * average w s g + d := by
  induction s using Finset.strongInductionOn generalizing f g with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · rw [average_step w hs, average_step w hs]
      calc
        _ ≤ ∑ a ∈ s, (w a / ∑ b ∈ s, w b) *
            (c * average w (s.erase a) (fun xs => g (a :: xs)) + d) := by
          apply Finset.sum_le_sum
          intro a ha
          exact mul_le_mul_of_nonneg_left
            (ih _ (Finset.erase_ssubset ha) _ _ (fun xs => h (a :: xs)))
            (div_nonneg (hw a).le (weight_pos hw hs).le)
        _ = _ := by
          simp only [mul_add, show ∀ p v : ℝ, p * (c * v) = c * (p * v) by
            intros; ring]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
            sum_probability w hw hs, one_mul]
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs
      simpa only [average_empty] using h []

private theorem average_const (w : A → ℝ) (hw : ∀ a, 0 < w a) (s : Finset A)
    (c : ℝ) : average w s (fun _ => c) = c := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · rw [average_step w hs]
      calc
        _ = ∑ a ∈ s, (w a / ∑ b ∈ s, w b) * c := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [ih _ (Finset.erase_ssubset ha)]
        _ = c := by rw [← Finset.sum_mul, sum_probability w hw hs, one_mul]
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs
      exact average_empty w _

private theorem average_neg (w : A → ℝ) (s : Finset A) (f : List A → ℝ) :
    average w s (fun xs => -f xs) = -average w s f := by
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · rw [average_step w hs, average_step w hs, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      rw [ih _ (Finset.erase_ssubset ha) (fun xs => f (a :: xs)), mul_neg]
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs
      simp only [average_empty]

private theorem average_rankTerm (w : A → ℝ) (hw : ∀ a, 0 < w a) (s : Finset A)
    {a i : A} (ha : a ∈ s) (hi : i ∈ s) (hai : a ≠ i) :
    average w s (rankTerm a i) = w a / (w a + w i) := by
  have hsub : ({a, i} : Finset A) ⊆ s := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> assumption
  have hfirst : a ∉ ({i} : Finset A) := by simpa using hai
  calc
    _ = average w s (fun xs => rankTerm a i (xs.filter (· ∈ ({a, i} : Finset A)))) := by
      congr 1
      funext xs
      exact (rankTerm_filter (t := ({a, i} : Finset A))
        (a := a) (i := i) (by simp) (by simp) xs).symm
    _ = average w {a, i} (rankTerm a i) := average_filter w hw s _ hsub _
    _ = _ := by
      rw [average_step w (Finset.insert_nonempty a {i}), Finset.sum_insert hfirst,
        Finset.sum_singleton, Finset.sum_insert hfirst, Finset.sum_singleton]
      simp only [rankTerm, before, hai, if_false, if_true,
        average_const w hw, mul_one, mul_zero, add_zero]

private theorem mean_rank (w : A → ℝ) (hw : ∀ a, 0 < w a) {s : Finset A} {i : A}
    (hi : i ∈ s) :
    average w s (rank s i) = 1 + ∑ a ∈ s.erase i, w a / (w a + w i) := by
  change (average w s fun xs => ∑ a ∈ s, rankTerm a i xs) = _
  rw [average_sum]
  have hone : average w s (fun xs => rankTerm i i xs) = 1 := by
    simp [rankTerm, average_const w hw]
  rw [← Finset.sum_erase_add _ _ hi, hone, add_comm]
  apply congrArg (1 + ·)
  apply Finset.sum_congr rfl
  intro a ha
  exact average_rankTerm w hw s (Finset.mem_of_mem_erase ha) hi (Finset.mem_erase.mp ha).1

private theorem rank_in_range {s : Finset A} {i : A} (hi : i ∈ s) (xs : List A) :
    1 ≤ rank s i xs ∧ rank s i xs ≤ (s.card : ℝ) := by
  have hterm (a : A) : 0 ≤ rankTerm a i xs ∧ rankTerm a i xs ≤ 1 := by
    by_cases ha : a = i
    · simp [rankTerm, ha]
    · simp only [rankTerm, if_neg ha]
      induction xs with
      | nil => simp [before]
      | cons x xs ih =>
        simp only [before]
        split <;> try norm_num
        split
        · norm_num
        · exact ih
  constructor
  · have hsum := Finset.sum_nonneg (s := s.erase i) (fun a _ => (hterm a).1)
    rw [rank, ← Finset.sum_erase_add _ _ hi]
    rw [show rankTerm i i xs = 1 by simp [rankTerm]]
    linarith
  · simpa [rank] using Finset.sum_le_sum (s := s) (fun a _ => (hterm a).2)

private theorem diagonal_bounds (w : A → ℝ) (hw : ∀ a, 0 < w a) (s : Finset A)
    (i : A) (hi : i ∈ s) :
    let n : ℝ := s.card
    let m := average w s (fun xs => rank s i xs ^ 2)
    1 ≤ m ∧ m ≤ n ^ 2 ∧
      m - 1 ≤ (n + 1) * (∑ a ∈ s.erase i, w a / (w a + w i)) ∧
      n ^ 2 - m ≤ 2 * n * (∑ a ∈ s.erase i, w i / (w a + w i)) := by
  dsimp only
  let n : ℝ := s.card
  let x := rank s i
  let m := average w s (fun xs => x xs ^ 2)
  let r := average w s x
  change 1 ≤ m ∧ m ≤ n ^ 2 ∧
    m - 1 ≤ (n + 1) * (∑ a ∈ s.erase i, w a / (w a + w i)) ∧
    n ^ 2 - m ≤ 2 * n * (∑ a ∈ s.erase i, w i / (w a + w i))
  have hr : r = 1 + ∑ a ∈ s.erase i, w a / (w a + w i) := mean_rank w hw hi
  have hcard : ((s.erase i).card : ℝ) + 1 = n := by
    change ((s.erase i).card : ℝ) + 1 = (s.card : ℝ)
    exact_mod_cast Finset.card_erase_add_one hi
  have hn : n - r = ∑ a ∈ s.erase i, w i / (w a + w i) := by
    calc
      _ = ∑ a ∈ s.erase i, (1 - w a / (w a + w i)) := by
        rw [hr, Finset.sum_sub_distrib]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        linarith
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a ha
        field_simp [(add_pos (hw a) (hw i)).ne']
        ring
  have hmin : 1 ≤ m := by
    simpa [m, average_const w hw] using
      average_affine_le w hw s 1 0 (fun _ => 1) (fun xs => x xs ^ 2) (fun xs => by
        have hx := rank_in_range hi xs
        change 1 ≤ 1 * rank s i xs ^ 2 + 0
        nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (show 0 ≤ rank s i xs + 1 by linarith [hx.1])])
  have hmax : m ≤ n ^ 2 := by
    simpa [m] using
      average_affine_le w hw s 0 (n ^ 2) (fun xs => x xs ^ 2) x (fun xs => by
        have hx := rank_in_range hi xs
        change rank s i xs ^ 2 ≤ 0 * x xs + n ^ 2
        have hxn : rank s i xs ≤ n := hx.2
        nlinarith [mul_nonneg (sub_nonneg.mpr hxn) (show 0 ≤ n + rank s i xs by linarith [hx.1])])
  refine ⟨hmin, hmax, ?_, ?_⟩
  · have hm : m ≤ (n + 1) * r - n := by
      simpa [m, r, sub_eq_add_neg] using
        average_affine_le w hw s (n + 1) (-n) (fun xs => x xs ^ 2) x (fun xs => by
          have hx := rank_in_range hi xs
          change rank s i xs ^ 2 ≤ (n + 1) * rank s i xs + -n
          exact (by
            nlinarith [mul_nonneg (sub_nonneg.mpr (show rank s i xs ≤ n from hx.2))
              (sub_nonneg.mpr hx.1)]))
    have hs : (∑ a ∈ s.erase i, w a / (w a + w i)) = r - 1 := by linarith
    rw [hs]
    nlinarith
  · have hm := average_affine_le w hw s (-(2 * n)) (n ^ 2)
      (fun xs => -(x xs ^ 2)) x (fun xs => by nlinarith [sq_nonneg (n - x xs)])
    rw [average_neg] at hm
    change -m ≤ -(2 * n) * r + n ^ 2 at hm
    rw [← hn]
    nlinarith

private theorem high_bound (w : A → ℝ) (hw : ∀ a, 0 < w a) (s : Finset A)
    (i : A) (hi : i ∈ s) :
    squaredRankMean w s i ≤
      1 + ((s.card : ℝ) + 1) * ((1 - initialProbability w s i) / initialProbability w s i) := by
  let W := ∑ a ∈ s.erase i, w a
  have hsum : W + w i = ∑ a ∈ s, w a := Finset.sum_erase_add s w hi
  have htotal : 0 < ∑ a ∈ s, w a := weight_pos hw ⟨i, hi⟩
  have hratio : W / w i = (1 - initialProbability w s i) / initialProbability w s i := by
    unfold initialProbability
    field_simp [htotal.ne', (hw i).ne']
    linarith
  have hcompare : (∑ a ∈ s.erase i, w a / (w a + w i)) ≤ W / w i := by
    dsimp only [W]
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun a _ =>
      div_le_div_of_nonneg_left (hw a).le (hw i) (by linarith [hw a])
  have hscale : 0 ≤ (s.card : ℝ) + 1 := by positivity
  have hbound := (diagonal_bounds w hw s i hi).2.2.1
  rw [← hratio]
  unfold squaredRankMean
  linarith [mul_le_mul_of_nonneg_left hcompare hscale]

private theorem endpoint_limits (s : Finset A) (i : A) (hi : i ∈ s)
    {B : Type*} (l : Filter B) (w : B → A → ℝ) (hw : ∀ᶠ x in l, ∀ a, 0 < w x a) :
    (Tendsto (fun x => initialProbability (w x) s i) l (𝓝 1) →
      Tendsto (fun x => squaredRankMean (w x) s i) l (𝓝 1)) ∧
    ((∀ a ∈ s.erase i, Tendsto (fun x => w x i / w x a) l (𝓝 0)) →
      Tendsto (fun x => squaredRankMean (w x) s i) l (𝓝 ((s.card : ℝ) ^ 2))) := by
  let n : ℝ := s.card
  constructor
  · intro hp
    let upper := fun p : ℝ => 1 + (n + 1) * ((1 - p) / p)
    have hc : ContinuousAt upper 1 := by
      unfold upper
      fun_prop (disch := norm_num)
    have hu : Tendsto (fun x => upper (initialProbability (w x) s i)) l (𝓝 1) := by
      simpa [Function.comp_def, upper] using hc.tendsto.comp hp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · exact hw.mono fun x hx => (diagonal_bounds (w x) hx s i hi).1
    · exact hw.mono fun x hx => high_bound (w x) hx s i hi
  · intro hratios
    have hsum : Tendsto (fun x => ∑ a ∈ s.erase i, w x i / w x a) l (𝓝 0) := by
      simpa using
        (tendsto_finsetSum (s.erase i)
          (f := fun a x => w x i / w x a) (a := fun _ => (0 : ℝ)) hratios)
    have hl : Tendsto (fun x => n ^ 2 - (2 * n) * ∑ a ∈ s.erase i, w x i / w x a)
        l (𝓝 (n ^ 2)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hsum :
        Tendsto (fun x => (2 * n) * ∑ a ∈ s.erase i, w x i / w x a) l (𝓝 ((2 * n) * 0)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
    · filter_upwards [hw] with x hx
      have hcompare : (∑ a ∈ s.erase i, w x i / (w x a + w x i)) ≤
          ∑ a ∈ s.erase i, w x i / w x a :=
        Finset.sum_le_sum fun a _ =>
          div_le_div_of_nonneg_left (hx i).le (hx a) (by linarith [hx i])
      have hscale : 0 ≤ 2 * n := by positivity
      have hbound := (diagonal_bounds (w x) hx s i hi).2.2.2
      change n ^ 2 - squaredRankMean (w x) s i ≤ _ at hbound
      linarith [mul_le_mul_of_nonneg_left hcompare hscale]
    · exact hw.mono fun x hx => (diagonal_bounds (w x) hx s i hi).2.1

private theorem average_singleton (w : A → ℝ) (hw : ∀ a, 0 < w a) (a : A)
    (f : List A → ℝ) : average w {a} f = f [a] := by
  rw [average_step w (Finset.singleton_nonempty a)]
  simp [average_empty, (hw a).ne']

private theorem average_two (w : A → ℝ) (hw : ∀ a, 0 < w a) {a b : A}
    (hab : a ≠ b) (f : List A → ℝ) :
    average w {a, b} f = w a / (w a + w b) * f [a, b] + w b / (w a + w b) * f [b, a] := by
  have ha : a ∉ ({b} : Finset A) := by simpa using hab
  have hleft : ({a, b} : Finset A).erase a = {b} := by ext x; simp; grind
  have hright : ({a, b} : Finset A).erase b = {a} := by ext x; simp; grind
  rw [average_step w (Finset.insert_nonempty a {b})]
  simp only [Finset.sum_insert ha, Finset.sum_singleton, hleft, hright, average_singleton w hw]

private theorem three_univ : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide

private theorem three_positive {t : ℝ} (ht : 0 < t) (a : Fin 3) : 0 < threeWeights t a := by
  unfold threeWeights
  split <;> positivity

private theorem three_initial (t : ℝ) :
    initialProbability (threeWeights t) Finset.univ 1 = t / (1 + t + t) := by
  rw [initialProbability, three_univ]
  simp [Finset.sum_insert (show (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) by decide),
    Finset.sum_insert (show (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) by decide),
    threeWeights, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, add_assoc]

private theorem three_squared (t : ℝ) (ht : 0 < t) :
    squaredRankMean (threeWeights t) Finset.univ 1 =
      1 / (1 + t + t) * (13 / 2) + t / (1 + t + t) +
        t / (1 + t + t) * (1 / (1 + t) * 9 + t / (1 + t) * 4) := by
  have h0 : ({0, 1, 2} : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have h1 : ({0, 1, 2} : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have h2 : ({0, 1, 2} : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hn0 : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
  have hn1 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have hhalf : t / (t + t) = (1 : ℝ) / 2 := by
    field_simp [ht.ne'] <;> ring
  rw [squaredRankMean, three_univ,
    average_step _ (Finset.insert_nonempty (0 : Fin 3) {1, 2})]
  simp only [Finset.sum_insert hn0, Finset.sum_insert hn1, Finset.sum_singleton,
    h0, h1, h2, average_two _ (three_positive ht) h01,
    average_two _ (three_positive ht) h02, average_two _ (three_positive ht) h12]
  simp only [rank, rankTerm, before, threeWeights, Finset.sum_insert hn0,
    Finset.sum_insert hn1, Finset.sum_singleton, h01, h01.symm, h02, h02.symm, h12.symm,
    eq_self, if_true, if_false, hhalf, ← add_assoc]
  have htotal : 0 < 1 + t + t := by positivity
  have hpair : 0 < 1 + t := by positivity
  norm_num
  field_simp [htotal.ne', hpair.ne'] <;> ring

private theorem low_counterexample :
    let l := 𝓝[Set.Ioi (0 : ℝ)] 0
    let s : Finset (Fin 3) := Finset.univ
    (∀ᶠ t in l, ∀ a, 0 < threeWeights t a) ∧
    Tendsto (fun t => initialProbability (threeWeights t) s 1) l (𝓝 0) ∧
    Tendsto (fun t => squaredRankMean (threeWeights t) s 1) l (𝓝 (13 / 2)) ∧
    ¬ Tendsto (fun t => squaredRankMean (threeWeights t) s 1) l (𝓝 ((s.card : ℝ) ^ 2)) := by
  dsimp only
  let l := 𝓝[Set.Ioi (0 : ℝ)] 0
  have hpos : ∀ᶠ t in l, 0 < t := self_mem_nhdsWithin
  have hpi : ContinuousAt (fun t : ℝ => t / (1 + t + t)) 0 := by
    fun_prop (disch := norm_num)
  let moment := fun t : ℝ =>
    1 / (1 + t + t) * (13 / 2) + t / (1 + t + t) +
      t / (1 + t + t) * (1 / (1 + t) * 9 + t / (1 + t) * 4)
  have hc : ContinuousAt moment 0 := by
    unfold moment
    fun_prop (disch := norm_num)
  have hlim : Tendsto (fun t => squaredRankMean (threeWeights t) Finset.univ 1) l
      (𝓝 (13 / 2)) := by
    have hh : Tendsto moment l (𝓝 (13 / 2)) := by
      simpa [moment] using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact hh.congr' (hpos.mono fun t ht => (three_squared t ht).symm)
  refine ⟨hpos.mono fun t ht => three_positive ht, ?_, hlim, ?_⟩
  · simpa only [three_initial, add_zero, zero_div] using
      hpi.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  · intro h
    have hne : (13 / 2 : ℝ) ≠ ((Finset.univ : Finset (Fin 3)).card : ℝ) ^ 2 := by norm_num
    exact hne (tendsto_nhds_unique hlim h)

end OMA.S_mo_318774

open OMA.S_mo_318774

theorem OMA.solution : type_of% @OMA.S_mo_318774.main := by
  intro A _
  refine ⟨?_, endpoint_limits, low_counterexample⟩
  intro w hw s
  exact ⟨average_filter w hw s, second_moment w hw s, mixed_moment w hw s,
    diagonal_bounds w hw s⟩

