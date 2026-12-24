import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R2_H2_R1

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H4.R2.H2.R1.H3: hypothesis H3 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H4.R2.H2.R1
-- Credit: @PeytonNowlin

/-!
# Proof of `LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H4.R2.H2.R1.H3`

For every `61 ≤ m ≤ 1017` and positive integers `a, b, c, d` with `max(a, b, c, d) ≥ 1024`,
there exists `t ≥ 0` such that `dist ((t * v : ℝ) : UnitAddCircle) 0 ≥ 1 / 19` for all
`v ∈ List.range' m 14 ++ [a, b, c, d]`.

Method (elementary open-interval covering over off-center shifted block windows, zero `MeasureTheory`):
- A 30-leaf binary decision tree branches on membership of small speeds in `[a, b, c]` (assuming WLOG `1024 ≤ d`).
- Each leaf supplies integer weights over a menu of 79 rational hull intervals `[aN / 600000, bN / 600000]`
  centered near `p / q` (`q ∈ {1, 2, 3, 4, 5}`).
- Inside each hull interval, the shifted block-safe windows for `{m, ..., m + 13}` form a sorted
  list of disjoint open subintervals whose total length is bounded below uniformly across all
  `m ∈ [61, 1017]` by `M_num / 1000000` (verified via primitive-`Nat` `decide +kernel`).
- Covering the gaps with `δ`-enlarged open intervals and applying the elementary `open_cover_le_sum`
  yields `M_num / 1000000 ≤ bad(a) + bad(b) + bad(c) + bad(d)` on every menu interval; the weighted
  sum contradicts the exact `O(1)` `badNum` / tail bounds verified by `decide +kernel`.
-/

namespace LRC_H4_R2_H2_R1_H3

/-! ### 1. Elementary open-interval covering and gap-cover lemmas -/

private lemma sum_map_max_zero_nonneg (L : List (ℝ × ℝ)) (a b : ℝ) :
    0 ≤ (L.map fun p => max (0 : ℝ) (min b p.2 - max a p.1)).sum := by
  induction L with
  | nil => simp
  | cons p tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (le_max_left _ _) ih

private lemma sum_map_mono_left (L : List (ℝ × ℝ)) {a a' b : ℝ} (haa' : a ≤ a') :
    (L.map fun p => max (0 : ℝ) (min b p.2 - max a' p.1)).sum ≤
      (L.map fun p => max (0 : ℝ) (min b p.2 - max a p.1)).sum := by
  induction L with
  | nil => simp
  | cons p tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : max a p.1 ≤ max a' p.1 := max_le_max_right p.1 haa'
    have h2 : max (0 : ℝ) (min b p.2 - max a' p.1) ≤ max (0 : ℝ) (min b p.2 - max a p.1) :=
      max_le_max_left 0 (by linarith)
    linarith

private lemma open_cover_le_sum : ∀ (n : ℕ) (L : List (ℝ × ℝ)), L.length = n →
    ∀ a b : ℝ, a ≤ b →
    (∀ t : ℝ, a ≤ t → t ≤ b → ∃ p ∈ L, p.1 < t ∧ t < p.2) →
    b - a ≤ (L.map fun p => max (0 : ℝ) (min b p.2 - max a p.1)).sum := by
  intro n
  induction n with
  | zero =>
    intro L hL a b hab hcov
    have hnil : L = [] := List.eq_nil_of_length_eq_zero hL
    subst hnil
    obtain ⟨p, hp, _⟩ := hcov a le_rfl hab
    simp at hp
  | succ n ih =>
    intro L hL a b hab hcov
    obtain ⟨p, hpL, hp1, hp2⟩ := hcov a le_rfl hab
    obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hpL
    let L' := L₁ ++ L₂
    have hL' : L'.length = n := by
      simp only [L', List.length_append, List.length_cons] at hL ⊢
      omega
    have hsplit : ((L₁ ++ p :: L₂).map fun q => max (0 : ℝ) (min b q.2 - max a q.1)).sum =
        max (0 : ℝ) (min b p.2 - max a p.1) +
        (L'.map fun q => max (0 : ℝ) (min b q.2 - max a q.1)).sum := by
      simp only [L', List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      ring
    rw [hsplit]
    by_cases hbr : b ≤ p.2
    · have hp_term : max (0 : ℝ) (min b p.2 - max a p.1) = b - a := by
        rw [min_eq_left hbr, max_eq_left (le_of_lt hp1), max_eq_right (by linarith)]
      have hrest := sum_map_max_zero_nonneg L' a b
      linarith
    · push Not at hbr
      have hcov' : ∀ t : ℝ, p.2 ≤ t → t ≤ b → ∃ q ∈ L', q.1 < t ∧ t < q.2 := by
        intro t ht1 ht2
        obtain ⟨q, hq, hq1, hq2⟩ := hcov t (le_trans (le_of_lt hp2) ht1) ht2
        simp only [List.mem_append, List.mem_cons] at hq
        rcases hq with hq | rfl | hq
        · exact ⟨q, List.mem_append_left _ hq, hq1, hq2⟩
        · linarith
        · exact ⟨q, List.mem_append_right _ hq, hq1, hq2⟩
      have hih := ih L' hL' p.2 b (le_of_lt hbr) hcov'
      have hmono := sum_map_mono_left L' (le_of_lt hp2) (b := b)
      have hp_term : max (0 : ℝ) (min b p.2 - max a p.1) = p.2 - a := by
        rw [min_eq_right (le_of_lt hbr), max_eq_left (le_of_lt hp1), max_eq_right (by linarith)]
      linarith

private def SortedIn : ℝ → ℝ → List (ℝ × ℝ) → Prop
  | A, B, [] => A ≤ B
  | A, B, (x, y) :: tl => A ≤ x ∧ x ≤ y ∧ SortedIn y B tl

private lemma sortedIn_le {A B : ℝ} {S : List (ℝ × ℝ)} (h : SortedIn A B S) : A ≤ B := by
  induction S generalizing A with
  | nil => exact h
  | cons p tl ih =>
    rcases p with ⟨x, y⟩
    exact le_trans h.1 (le_trans h.2.1 (ih h.2.2))

private lemma sortedIn_mem_bounds {A B : ℝ} {S : List (ℝ × ℝ)} (h : SortedIn A B S) :
    ∀ p ∈ S, A ≤ p.1 ∧ p.2 ≤ B := by
  induction S generalizing A with
  | nil => intro p hp; cases hp
  | cons q tl ih =>
    rcases q with ⟨x, y⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨h.1, sortedIn_le h.2.2⟩
    · obtain ⟨h1, h2⟩ := ih h.2.2 p hmem
      exact ⟨le_trans h.1 (le_trans h.2.1 h1), h2⟩

private lemma sortedIn_append {A M B : ℝ} {S₁ S₂ : List (ℝ × ℝ)}
    (h1 : SortedIn A M S₁) (h2 : SortedIn M B S₂) : SortedIn A B (S₁ ++ S₂) := by
  induction S₁ generalizing A with
  | nil =>
    cases S₂ with
    | nil => exact le_trans h1 h2
    | cons p tl =>
      rcases p with ⟨x, y⟩
      exact ⟨le_trans h1 h2.1, h2.2.1, h2.2.2⟩
  | cons p tl ih =>
    rcases p with ⟨x, y⟩
    exact ⟨h1.1, h1.2.1, ih h1.2.2⟩

private def gapCover (A B δ : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => [(A - δ, B + δ)]
  | (x, y) :: tl => (A - δ, x + δ) :: gapCover y B δ tl

private lemma gapCover_covers {A B δ : ℝ} (hδ : 0 < δ) (S : List (ℝ × ℝ))
    (hS : SortedIn A B S) (L : List (ℝ × ℝ))
    (hL : ∀ p ∈ S, ∀ t : ℝ, p.1 < t → t < p.2 → ∃ q ∈ L, q.1 < t ∧ t < q.2) :
    ∀ t : ℝ, A ≤ t → t ≤ B → ∃ q ∈ gapCover A B δ S ++ L, q.1 < t ∧ t < q.2 := by
  induction S generalizing A with
  | nil =>
    intro t ht1 ht2
    refine ⟨(A - δ, B + δ), List.mem_append_left _ List.mem_cons_self, by linarith, by linarith⟩
  | cons p tl ih =>
    rcases p with ⟨x, y⟩
    intro t ht1 ht2
    by_cases htx : t ≤ x
    · refine ⟨(A - δ, x + δ), List.mem_append_left _ List.mem_cons_self, by linarith, by linarith⟩
    · push Not at htx
      by_cases hty : t < y
      · obtain ⟨q, hqL, hq1, hq2⟩ := hL (x, y) List.mem_cons_self t htx hty
        exact ⟨q, List.mem_append_right _ hqL, hq1, hq2⟩
      · push Not at hty
        have hL' : ∀ p ∈ tl, ∀ u : ℝ, p.1 < u → u < p.2 → ∃ q ∈ L, q.1 < u ∧ u < q.2 :=
          fun p hp => hL p (List.mem_cons_of_mem _ hp)
        obtain ⟨q, hq, hq1, hq2⟩ := ih hS.2.2 hL' t hty ht2
        rw [List.mem_append] at hq
        rcases hq with hq | hq
        · exact ⟨q, List.mem_append_left _ (List.mem_cons_of_mem _ hq), hq1, hq2⟩
        · exact ⟨q, List.mem_append_right _ hq, hq1, hq2⟩

private lemma gapCover_sum_le {A₀ B₀ A B δ : ℝ} (hδ : 0 < δ) (S : List (ℝ × ℝ))
    (hS : SortedIn A B S) :
    ((gapCover A B δ S).map fun p => max (0 : ℝ) (min B₀ p.2 - max A₀ p.1)).sum ≤
      (B - A) - (S.map fun p => p.2 - p.1).sum + 2 * ((S.length + 1 : ℕ) : ℝ) * δ := by
  induction S generalizing A with
  | nil =>
    simp only [gapCover, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_nil, zero_add, Nat.cast_one, mul_one]
    have h1 : min B₀ (B + δ) ≤ B + δ := min_le_right _ _
    have h2 : A - δ ≤ max A₀ (A - δ) := le_max_right _ _
    have h3 : (0 : ℝ) ≤ B - A - 0 + 2 * δ := by linarith [sortedIn_le hS]
    exact max_le h3 (by linarith)
  | cons p tl ih =>
    rcases p with ⟨x, y⟩
    simp only [gapCover, List.map_cons, List.sum_cons, List.length_cons]
    have hhead : max (0 : ℝ) (min B₀ (x + δ) - max A₀ (A - δ)) ≤ (x - A) + 2 * δ := by
      have h1 : min B₀ (x + δ) ≤ x + δ := min_le_right _ _
      have h2 : A - δ ≤ max A₀ (A - δ) := le_max_right _ _
      have h3 : (0 : ℝ) ≤ (x - A) + 2 * δ := by linarith [hS.1]
      exact max_le h3 (by linarith)
    have htail := ih hS.2.2
    push_cast at htail ⊢
    linarith

private lemma open_cover_disjoint_subintervals {A B : ℝ} (S : List (ℝ × ℝ))
    (hS : SortedIn A B S) (L : List (ℝ × ℝ))
    (hL : ∀ p ∈ S, ∀ t : ℝ, p.1 < t → t < p.2 → ∃ q ∈ L, q.1 < t ∧ t < q.2) :
    (S.map fun p => p.2 - p.1).sum ≤
      (L.map fun p => max (0 : ℝ) (min B p.2 - max A p.1)).sum := by
  by_contra hlt
  push Not at hlt
  set diff : ℝ := (S.map fun p => p.2 - p.1).sum -
    (L.map fun p => max (0 : ℝ) (min B p.2 - max A p.1)).sum
  have hdiff : 0 < diff := by linarith
  have hNpos : (0 : ℝ) < 4 * ((S.length + 1 : ℕ) : ℝ) := by positivity
  set δ : ℝ := diff / (4 * ((S.length + 1 : ℕ) : ℝ))
  have hδ : 0 < δ := div_pos hdiff hNpos
  have hcov := gapCover_covers hδ S hS L hL
  have hmain := open_cover_le_sum (gapCover A B δ S ++ L).length (gapCover A B δ S ++ L) rfl
    A B (sortedIn_le hS) hcov
  rw [List.map_append, List.sum_append] at hmain
  have hgap := gapCover_sum_le (A₀ := A) (B₀ := B) hδ S hS
  have h2δ : 2 * ((S.length + 1 : ℕ) : ℝ) * δ = diff / 2 := by
    simp only [δ]
    field_simp [ne_of_gt hNpos]
    ring
  linarith

/-! ### 2. `UnitAddCircle` distance helpers and shifted block-safe windows -/

private lemma dist_ge_of_between_int (x : ℝ) (z : ℤ)
    (hlo : (z : ℝ) + 1 / 19 ≤ x) (hhi : x ≤ (z : ℝ) + 18 / 19) :
    (1 / 19 : ℝ) ≤ dist (x : UnitAddCircle) 0 := by
  rw [dist_zero_right, UnitAddCircle.norm_eq]
  by_cases hm : round x ≤ z
  · have hz : (round x : ℝ) ≤ (z : ℝ) := by exact_mod_cast hm
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hz : (z : ℝ) + 1 ≤ (round x : ℝ) := by
      exact_mod_cast (show z + 1 ≤ round x by omega)
    rw [abs_of_nonpos (by linarith)]
    linarith

private lemma dist_lt_iff_exists_int (x η : ℝ) :
    dist (x : UnitAddCircle) 0 < η → |x - (round x : ℝ)| < η := by
  rw [dist_zero_right, UnitAddCircle.norm_eq]
  exact id

private lemma round_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : (0 : ℤ) ≤ round x := by
  rw [round_eq]
  exact Int.floor_nonneg.mpr (by linarith)

private lemma window_safe_plus (c_p q m k j : ℕ) (hq1 : 1 ≤ q) (hq5 : q ≤ 5)
    (hm : 0 < m) (hj : j < 14) (u : ℝ)
    (hlo : ((19 * k + q : ℕ) : ℝ) / ((19 * q * m : ℕ) : ℝ) < u)
    (hhi : u < ((19 * (k + 1) - q : ℕ) : ℝ) / ((19 * q * (m + 13) : ℕ) : ℝ)) :
    (1 / 19 : ℝ) ≤ dist ((((c_p : ℝ) / (q : ℝ) + u) * ((m + j : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hu0 : 0 < u := lt_trans (div_pos (Nat.cast_pos.mpr (by omega)) (by positivity)) hlo
  have hmu_lo : (k : ℝ) / (q : ℝ) + 1 / 19 < ((m + j : ℕ) : ℝ) * u := by
    have h1 : (m : ℝ) * u ≤ ((m + j : ℕ) : ℝ) * u :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_add_right m j)) (le_of_lt hu0)
    have h2 : (k : ℝ) / (q : ℝ) + 1 / 19 < (m : ℝ) * u := by
      have hden : (0 : ℝ) < ((19 * q * m : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ hden] at hlo
      have hcast : ((19 * k + q : ℕ) : ℝ) = 19 * (k : ℝ) + (q : ℝ) := by push_cast; ring
      have hdcast : ((19 * q * m : ℕ) : ℝ) = 19 * (q : ℝ) * (m : ℝ) := by push_cast; ring
      rw [hcast, hdcast] at hlo
      have hmul : (19 * (q : ℝ)) * ((k : ℝ) / (q : ℝ) + 1 / 19) < (19 * (q : ℝ)) * ((m : ℝ) * u) := by
        have : (19 * (q : ℝ)) * ((k : ℝ) / (q : ℝ) + 1 / 19) = 19 * (k : ℝ) + (q : ℝ) := by
          field_simp [ne_of_gt hqpos]
        rw [this]; linarith
      exact lt_of_mul_lt_mul_left hmul (by positivity)
    linarith
  have hmu_hi : ((m + j : ℕ) : ℝ) * u < ((k + 1 : ℕ) : ℝ) / (q : ℝ) - 1 / 19 := by
    have h1 : ((m + j : ℕ) : ℝ) * u ≤ ((m + 13 : ℕ) : ℝ) * u :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show m + j ≤ m + 13 by omega)) (le_of_lt hu0)
    have h2 : ((m + 13 : ℕ) : ℝ) * u < ((k + 1 : ℕ) : ℝ) / (q : ℝ) - 1 / 19 := by
      have hden : (0 : ℝ) < ((19 * q * (m + 13) : ℕ) : ℝ) := by positivity
      rw [lt_div_iff₀ hden] at hhi
      have hsub : q ≤ 19 * (k + 1) := by omega
      have hcast : ((19 * (k + 1) - q : ℕ) : ℝ) = 19 * ((k + 1 : ℕ) : ℝ) - (q : ℝ) := by
        rw [Nat.cast_sub hsub]; push_cast; ring
      have hdcast : ((19 * q * (m + 13) : ℕ) : ℝ) = 19 * (q : ℝ) * ((m + 13 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast, hdcast] at hhi
      have hmul : (19 * (q : ℝ)) * (((m + 13 : ℕ) : ℝ) * u) <
          (19 * (q : ℝ)) * (((k + 1 : ℕ) : ℝ) / (q : ℝ) - 1 / 19) := by
        have : (19 * (q : ℝ)) * (((k + 1 : ℕ) : ℝ) / (q : ℝ) - 1 / 19) =
            19 * ((k + 1 : ℕ) : ℝ) - (q : ℝ) := by
          field_simp [ne_of_gt hqpos]
        rw [this]; linarith
      exact lt_of_mul_lt_mul_left hmul (by positivity)
    linarith
  set N : ℕ := (m + j) * c_p + k
  set Q : ℕ := N / q
  set r : ℕ := N % q
  have hdiv : q * Q + r = N := Nat.div_add_mod N q
  have hrlt : r < q := Nat.mod_lt N (by omega)
  have hNreal : ((N : ℝ) / (q : ℝ)) = (Q : ℝ) + (r : ℝ) / (q : ℝ) := by
    have hdivR : (q : ℝ) * (Q : ℝ) + (r : ℝ) = (N : ℝ) := by exact_mod_cast hdiv
    field_simp [ne_of_gt hqpos]; linarith
  have hx : ((c_p : ℝ) / (q : ℝ) + u) * ((m + j : ℕ) : ℝ) =
      (Q : ℝ) + (r : ℝ) / (q : ℝ) + (((m + j : ℕ) : ℝ) * u - (k : ℝ) / (q : ℝ)) := by
    have hNR : (N : ℝ) = ((m + j : ℕ) : ℝ) * (c_p : ℝ) + (k : ℝ) := by
      simp only [N]; push_cast; ring
    have hsplit : ((c_p : ℝ) / (q : ℝ)) * ((m + j : ℕ) : ℝ) + (k : ℝ) / (q : ℝ) = (N : ℝ) / (q : ℝ) := by
      rw [hNR]; ring
    linarith
  have hr0 : (0 : ℝ) ≤ (r : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg r) (le_of_lt hqpos)
  have hr1 : (r : ℝ) / (q : ℝ) + 1 / (q : ℝ) ≤ 1 := by
    have : (r : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (show r + 1 ≤ q by omega)
    rw [← add_div, div_le_one hqpos]; linarith
  have hdiff_hi : ((m + j : ℕ) : ℝ) * u - (k : ℝ) / (q : ℝ) < 1 / (q : ℝ) - 1 / 19 := by
    have : ((k + 1 : ℕ) : ℝ) / (q : ℝ) - (k : ℝ) / (q : ℝ) = 1 / (q : ℝ) := by
      push_cast; ring
    linarith
  apply dist_ge_of_between_int _ (Q : ℤ)
  · push_cast at hx hmu_lo hdiff_hi ⊢; linarith
  · push_cast at hx hmu_lo hdiff_hi ⊢; linarith

private lemma window_safe_minus (c_p q m k j : ℕ) (hq1 : 1 ≤ q) (hq5 : q ≤ 5)
    (hm : 0 < m) (hj : j < 14) (u : ℝ)
    (hlo : ((19 * k + q : ℕ) : ℝ) / ((19 * q * m : ℕ) : ℝ) < u)
    (hhi : u < ((19 * (k + 1) - q : ℕ) : ℝ) / ((19 * q * (m + 13) : ℕ) : ℝ)) :
    (1 / 19 : ℝ) ≤ dist ((((c_p : ℝ) / (q : ℝ) - u) * ((m + j : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hu0 : 0 < u := lt_trans (div_pos (Nat.cast_pos.mpr (by omega)) (by positivity)) hlo
  have hmu_lo : (k : ℝ) / (q : ℝ) + 1 / 19 < ((m + j : ℕ) : ℝ) * u := by
    have h1 : (m : ℝ) * u ≤ ((m + j : ℕ) : ℝ) * u :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_add_right m j)) (le_of_lt hu0)
    have h2 : (k : ℝ) / (q : ℝ) + 1 / 19 < (m : ℝ) * u := by
      have hden : (0 : ℝ) < ((19 * q * m : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ hden] at hlo
      have hcast : ((19 * k + q : ℕ) : ℝ) = 19 * (k : ℝ) + (q : ℝ) := by push_cast; ring
      have hdcast : ((19 * q * m : ℕ) : ℝ) = 19 * (q : ℝ) * (m : ℝ) := by push_cast; ring
      rw [hcast, hdcast] at hlo
      have hmul : (19 * (q : ℝ)) * ((k : ℝ) / (q : ℝ) + 1 / 19) < (19 * (q : ℝ)) * ((m : ℝ) * u) := by
        have : (19 * (q : ℝ)) * ((k : ℝ) / (q : ℝ) + 1 / 19) = 19 * (k : ℝ) + (q : ℝ) := by
          field_simp [ne_of_gt hqpos]
        rw [this]; linarith
      exact lt_of_mul_lt_mul_left hmul (by positivity)
    linarith
  have hmu_hi : ((m + j : ℕ) : ℝ) * u < ((k + 1 : ℕ) : ℝ) / (q : ℝ) - 1 / 19 := by
    have h1 : ((m + j : ℕ) : ℝ) * u ≤ ((m + 13 : ℕ) : ℝ) * u :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show m + j ≤ m + 13 by omega)) (le_of_lt hu0)
    have h2 : ((m + 13 : ℕ) : ℝ) * u < ((k + 1 : ℕ) : ℝ) / (q : ℝ) - 1 / 19 := by
      have hden : (0 : ℝ) < ((19 * q * (m + 13) : ℕ) : ℝ) := by positivity
      rw [lt_div_iff₀ hden] at hhi
      have hsub : q ≤ 19 * (k + 1) := by omega
      have hcast : ((19 * (k + 1) - q : ℕ) : ℝ) = 19 * ((k + 1 : ℕ) : ℝ) - (q : ℝ) := by
        rw [Nat.cast_sub hsub]; push_cast; ring
      have hdcast : ((19 * q * (m + 13) : ℕ) : ℝ) = 19 * (q : ℝ) * ((m + 13 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast, hdcast] at hhi
      have hmul : (19 * (q : ℝ)) * (((m + 13 : ℕ) : ℝ) * u) <
          (19 * (q : ℝ)) * (((k + 1 : ℕ) : ℝ) / (q : ℝ) - 1 / 19) := by
        have : (19 * (q : ℝ)) * (((k + 1 : ℕ) : ℝ) / (q : ℝ) - 1 / 19) =
            19 * ((k + 1 : ℕ) : ℝ) - (q : ℝ) := by
          field_simp [ne_of_gt hqpos]
        rw [this]; linarith
      exact lt_of_mul_lt_mul_left hmul (by positivity)
    linarith
  set z : ℤ := (((m + j) * c_p : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)
  set Q : ℤ := z / (q : ℤ)
  set r : ℤ := z % (q : ℤ)
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast (show 0 < q by omega)
  have hdiv : (q : ℤ) * Q + r = z := Int.mul_ediv_add_emod z (q : ℤ)
  have hr0Z : 0 ≤ r := Int.emod_nonneg z (ne_of_gt hqZ)
  have hrltZ : r < (q : ℤ) := Int.emod_lt_of_pos z hqZ
  have hzreal : (z : ℝ) / (q : ℝ) = (Q : ℝ) + (r : ℝ) / (q : ℝ) := by
    have hdivR : (q : ℝ) * (Q : ℝ) + (r : ℝ) = (z : ℝ) := by exact_mod_cast hdiv
    field_simp [ne_of_gt hqpos]; linarith
  have hx : ((c_p : ℝ) / (q : ℝ) - u) * ((m + j : ℕ) : ℝ) =
      (Q : ℝ) + (r : ℝ) / (q : ℝ) + (((k + 1 : ℕ) : ℝ) / (q : ℝ) - ((m + j : ℕ) : ℝ) * u) := by
    have hzR : (z : ℝ) = ((m + j : ℕ) : ℝ) * (c_p : ℝ) - ((k + 1 : ℕ) : ℝ) := by
      simp only [z]; push_cast; ring
    have hsplit : ((c_p : ℝ) / (q : ℝ)) * ((m + j : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) / (q : ℝ) = (z : ℝ) / (q : ℝ) := by
      rw [hzR]; ring
    linarith
  have hr0 : (0 : ℝ) ≤ (r : ℝ) / (q : ℝ) := div_nonneg (by exact_mod_cast hr0Z) (le_of_lt hqpos)
  have hr1 : (r : ℝ) / (q : ℝ) + 1 / (q : ℝ) ≤ 1 := by
    have : (r : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (show r + 1 ≤ (q : ℤ) by omega)
    rw [← add_div, div_le_one hqpos]; linarith
  have hdiff_hi : ((k + 1 : ℕ) : ℝ) / (q : ℝ) - ((m + j : ℕ) : ℝ) * u < 1 / (q : ℝ) - 1 / 19 := by
    have : ((k + 1 : ℕ) : ℝ) / (q : ℝ) - (k : ℝ) / (q : ℝ) = 1 / (q : ℝ) := by
      push_cast; ring
    linarith
  apply dist_ge_of_between_int _ Q
  · linarith
  · linarith

/-! ### 3. Pure-`ℕ` parameters, `badNum`, `safeLenSum`, and decision checker -/

private def D_GRID : ℕ := 10000
private def D_AB   : ℕ := 600000
private def D_MU   : ℕ := 1000000
private def PREC   : ℕ := 100000
private def Vmax   : ℕ := 400

private abbrev MenuEntry := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev LeafEntry := List ℕ × List ℕ × List (ℕ × ℕ)

private def F_bad (X : ℕ) : ℕ :=
  2 * D_AB * Nat.div X (19 * D_AB) +
    (if Nat.ble (Nat.mod X (19 * D_AB)) D_AB then Nat.mod X (19 * D_AB) else D_AB) +
    (Nat.mod X (19 * D_AB) - 18 * D_AB)

private def badNum (aN bN v : ℕ) : ℕ :=
  F_bad (19 * v * bN) - F_bad (19 * v * aN)

private def menuList : List MenuEntry := [
  (0, 0, 1, 57, 344, 3420, 20640, 16785),
  (0, 0, 1, 57, 401, 3420, 24060, 19082),
  (0, 0, 1, 115, 401, 6900, 24060, 14138),
  (0, 0, 1, 115, 516, 6900, 30960, 18098),
  (0, 0, 1, 172, 287, 10320, 17220, 5403),
  (0, 0, 1, 172, 344, 10320, 20640, 7825),
  (0, 0, 1, 172, 459, 10320, 27540, 12331),
  (0, 0, 1, 287, 401, 17220, 24060, 3428),
  (0, 0, 1, 287, 459, 17220, 27540, 4875),
  (0, 0, 1, 287, 516, 17220, 30960, 7409),
  (0, 0, 1, 287, 631, 17220, 37860, 9010),
  (0, 0, 1, 344, 459, 20640, 27540, 2731),
  (0, 0, 1, 344, 516, 20640, 30960, 4082),
  (0, 0, 1, 344, 574, 20640, 34440, 5006),
  (1, 1, 2, 0, 55, 296700, 303300, 6862),
  (0, 1, 2, 0, 101, 300000, 306060, 6100),
  (0, 1, 2, 0, 177, 300000, 310620, 9356),
  (0, 1, 2, 0, 278, 300000, 316680, 11711),
  (0, 1, 2, 25, 76, 301500, 304560, 2727),
  (0, 1, 2, 25, 152, 301500, 309120, 6469),
  (0, 1, 2, 25, 177, 301500, 310620, 7409),
  (0, 1, 2, 25, 228, 301500, 313680, 8854),
  (0, 1, 2, 25, 253, 301500, 315180, 9309),
  (0, 1, 2, 76, 127, 304560, 307620, 2093),
  (0, 1, 2, 76, 177, 304560, 310620, 3861),
  (0, 1, 2, 76, 202, 304560, 312120, 4691),
  (0, 1, 2, 76, 253, 304560, 315180, 5865),
  (0, 1, 2, 101, 152, 306060, 309120, 1453),
  (0, 1, 2, 101, 228, 306060, 313680, 3950),
  (0, 1, 2, 101, 278, 306060, 316680, 4645),
  (0, 1, 2, 127, 228, 307620, 313680, 2320),
  (0, 1, 2, 127, 278, 307620, 316680, 3242),
  (1, 1, 3, 0, 32, 198080, 201920, 3340),
  (1, 1, 3, 0, 61, 196340, 203660, 5716),
  (1, 1, 3, 0, 96, 194240, 205760, 8656),
  (1, 1, 3, 0, 132, 192080, 207920, 10730),
  (0, 1, 3, 0, 73, 200000, 204380, 3585),
  (0, 1, 3, 15, 58, 200900, 203480, 1918),
  (0, 1, 3, 15, 73, 200900, 204380, 2557),
  (0, 1, 3, 15, 88, 200900, 205280, 3124),
  (0, 1, 3, 15, 102, 200900, 206120, 3575),
  (0, 1, 3, 15, 117, 200900, 207020, 3986),
  (0, 1, 3, 15, 146, 200900, 208760, 4554),
  (0, 1, 3, 15, 161, 200900, 209660, 4723),
  (0, 1, 3, 29, 73, 201740, 204380, 1593),
  (0, 1, 3, 29, 102, 201740, 206120, 2366),
  (0, 1, 3, 29, 132, 201740, 207920, 3132),
  (0, 1, 3, 29, 146, 201740, 208760, 3420),
  (0, 1, 3, 29, 161, 201740, 209660, 3610),
  (0, 1, 3, 44, 73, 202640, 204380, 972),
  (0, 1, 3, 44, 88, 202640, 205280, 1373),
  (0, 1, 3, 44, 102, 202640, 206120, 1884),
  (0, 1, 3, 44, 146, 202640, 208760, 2884),
  (0, 1, 3, 58, 102, 203480, 206120, 1183),
  (0, 1, 3, 58, 132, 203480, 207920, 1966),
  (1, 1, 4, 0, 20, 148800, 151200, 1708),
  (1, 1, 4, 0, 39, 147660, 152340, 3018),
  (1, 1, 4, 0, 61, 146340, 153660, 4624),
  (1, 1, 4, 0, 84, 144960, 155040, 5600),
  (0, 1, 4, 0, 56, 150000, 153360, 2183),
  (0, 1, 4, 0, 93, 150000, 155580, 2999),
  (0, 1, 4, 9, 37, 150540, 152220, 1037),
  (0, 1, 4, 9, 74, 150540, 154440, 2135),
  (0, 1, 4, 19, 84, 151140, 155040, 1596),
  (0, 1, 4, 19, 102, 151140, 156120, 1883),
  (0, 1, 4, 28, 65, 151680, 153900, 1004),
  (1, 1, 5, 0, 55, 116700, 123300, 2970),
  (1, 2, 5, 0, 55, 236700, 243300, 2970),
  (0, 2, 5, 0, 43, 240000, 242580, 1285),
  (0, 1, 5, 0, 49, 120000, 122940, 1393),
  (0, 2, 5, 0, 49, 240000, 242940, 1393),
  (0, 2, 5, 0, 55, 240000, 243300, 1485),
  (0, 1, 5, 0, 61, 120000, 123660, 1561),
  (0, 2, 5, 6, 36, 240360, 242160, 841),
  (0, 2, 5, 6, 43, 240360, 242580, 1016),
  (0, 1, 5, 6, 49, 120360, 122940, 1126),
  (0, 2, 5, 6, 49, 240360, 242940, 1126),
  (0, 1, 5, 6, 61, 120360, 123660, 1281),
  (0, 2, 5, 6, 61, 240360, 243660, 1281)
]

private def menuGet (i : ℕ) : MenuEntry :=
  match menuList[i]? with
  | some e => e
  | none => (0, 0, 1, 0, 1, 0, 1, 1)

private def safeSumLoop (q m L_sc R_sc : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | k, fuel + 1 =>
    let lo_sc := (19 * k + q) * (m + 13) * D_GRID
    let hi_sc := (19 * (k + 1) - q) * m * D_GRID
    if Nat.ble R_sc lo_sc then 0
    else if Nat.ble hi_sc lo_sc then 0
    else
      let a := if Nat.ble lo_sc L_sc then L_sc else lo_sc
      let b := if Nat.ble hi_sc R_sc then hi_sc else R_sc
      (b - a) + safeSumLoop q m L_sc R_sc (k + 1) fuel

private def kStart (q m l_abs : ℕ) : ℕ :=
  let t := Nat.div (Nat.div (19 * q * m * l_abs) D_GRID) 19
  t - 1

private def safeLenSumNat (q l_abs r_abs m : ℕ) : ℕ :=
  let L_sc := 19 * q * m * (m + 13) * l_abs
  let R_sc := 19 * q * m * (m + 13) * r_abs
  let k0 := kStart q m l_abs
  safeSumLoop q m L_sc R_sc k0 400

private def winTerm (q m L_sc R_sc k : ℕ) : ℕ :=
  let lo_sc := (19 * k + q) * (m + 13) * D_GRID
  let hi_sc := (19 * (k + 1) - q) * m * D_GRID
  if Nat.ble R_sc lo_sc then 0
  else if Nat.ble hi_sc lo_sc then 0
  else
    let a := if Nat.ble lo_sc L_sc then L_sc else lo_sc
    let b := if Nat.ble hi_sc R_sc then hi_sc else R_sc
    b - a

private def sumWinTerm (q m L_sc R_sc : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | k, fuel + 1 => winTerm q m L_sc R_sc k + sumWinTerm q m L_sc R_sc (k + 1) fuel

private def safeLenSumClosed (q l_abs r_abs m : ℕ) : ℕ :=
  let L_sc := 19 * q * m * (m + 13) * l_abs
  let R_sc := 19 * q * m * (m + 13) * r_abs
  let k0 := kStart q m l_abs
  let k1 := k0 + 2
  let A := (19 - 2 * q) * m - 13 * q
  if Nat.beq A 0 then 0
  else
    let k_pos := (A - 1) / 247
    let rhs_hi := (19 * q * (m + 13) * r_abs) / D_GRID
    let base := winTerm q m L_sc R_sc k0 + winTerm q m L_sc R_sc (k0 + 1)
    if Nat.blt rhs_hi (19 - q) then base
    else
      let k_hi := (rhs_hi - (19 - q)) / 19
      let k2_a := if Nat.ble k_pos k_hi then k_pos else k_hi
      let k2 := if Nat.ble k2_a (k0 + 397) then k2_a else (k0 + 397)
      if Nat.ble k1 k2 then
        let n := k2 + 1 - k1
        base + D_GRID * (n * A - 247 * (((k1 + k2) * n) / 2)) + winTerm q m L_sc R_sc (k2 + 1)
      else
        base + winTerm q m L_sc R_sc k1


private def checkMenuAtM (e : MenuEntry) (m : ℕ) : Bool :=
  let (is_sym, _, q, l_abs, r_abs, _, _, M_num) := e
  let mult := if Nat.beq is_sym 1 then 2 else 1
  let den := 19 * q * m * (m + 13) * D_GRID
  Nat.ble (M_num * den) (D_MU * mult * safeLenSumClosed q l_abs r_abs m)

private def checkMenuAllM (e : MenuEntry) : ℕ → ℕ → Bool
  | _, 0 => true
  | m, fuel + 1 => checkMenuAtM e m && checkMenuAllM e (m + 1) fuel

private def checkMenuEntry (e : MenuEntry) : Bool :=
  let (is_sym, c_p, q, l_abs, r_abs, aN, bN, M_num) := e
  Nat.ble 1 q && Nat.ble q 5 && Nat.blt 0 M_num && Nat.blt l_abs r_abs && Nat.blt aN bN &&
  (if Nat.beq is_sym 1 then
    Nat.beq l_abs 0 &&
    Nat.ble (r_abs * (D_AB / D_GRID)) (c_p * (D_AB / q)) &&
    Nat.beq aN (c_p * (D_AB / q) - r_abs * (D_AB / D_GRID)) &&
    Nat.beq bN (c_p * (D_AB / q) + r_abs * (D_AB / D_GRID))
   else
    Nat.beq is_sym 0 &&
    Nat.beq aN (c_p * (D_AB / q) + l_abs * (D_AB / D_GRID)) &&
    Nat.beq bN (c_p * (D_AB / q) + r_abs * (D_AB / D_GRID))) &&
  checkMenuAllM e 61 957

private def checkMenuList : List MenuEntry → Bool
  | [] => true
  | e :: tl => checkMenuEntry e && checkMenuList tl

private def ratioUp (idx v : ℕ) : ℕ :=
  let (_, _, _, _, _, aN, bN, M_num) := menuGet idx
  (badNum aN bN v * D_MU * PREC) / (19 * v * D_AB * M_num) + 1

private def tailRatioUp (idx v_min : ℕ) : ℕ :=
  let (_, _, _, _, _, aN, bN, M_num) := menuGet idx
  ((38 * v_min * (bN - aN) + 34 * D_AB) * D_MU * PREC) / (361 * v_min * D_AB * M_num) + 1

private def sumW (ws : List (ℕ × ℕ)) : ℕ :=
  match ws with
  | [] => 0
  | (_, W) :: tl => W + sumW tl

private def sumRatioUp (ws : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  match ws with
  | [] => 0
  | (i, W) :: tl => W * ratioUp i v + sumRatioUp tl v

private def sumTailRatioUp (ws : List (ℕ × ℕ)) (v_min : ℕ) : ℕ :=
  match ws with
  | [] => 0
  | (i, W) :: tl => W * tailRatioUp i v_min + sumTailRatioUp tl v_min

private def sumF (ws : List (ℕ × ℕ)) : List ℕ → ℕ
  | [] => 0
  | f :: tl => sumRatioUp ws f + sumF ws tl

private def memNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: tl => if Nat.beq x y then true else memNat x tl

private def nodupNat : List ℕ → Bool
  | [] => true
  | x :: tl => !memNat x tl && nodupNat tl

private def allIdxValid : List (ℕ × ℕ) → Bool
  | [] => true
  | (i, _) :: tl => Nat.blt i menuList.length && allIdxValid tl

private def checkSmallSpeeds (F excl : List ℕ) (ws : List (ℕ × ℕ)) (rem sumF_val beta_val rhs : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    let v := n + 1
    (if memNat v F || memNat v excl then true
     else Nat.blt (sumF_val + rem * sumRatioUp ws v + beta_val) rhs) &&
    checkSmallSpeeds F excl ws rem sumF_val beta_val rhs n

private def checkLeaf (lf : LeafEntry) : Bool :=
  let (F, excl, ws) := lf
  let rem := 3 - F.length
  let tot_W := sumW ws
  let rhs := tot_W * PREC
  let sumF_val := sumF ws F
  let beta_val := sumTailRatioUp ws 1024
  let tail_val := sumTailRatioUp ws (Vmax + 1)
  nodupNat F &&
  Nat.ble F.length 3 &&
  allIdxValid ws &&
  Nat.blt (sumF_val + rem * tail_val + beta_val) rhs &&
  (if Nat.beq rem 0 then true
   else checkSmallSpeeds F excl ws rem sumF_val beta_val rhs Vmax)

private def checkLeaves : List LeafEntry → Bool
  | [] => true
  | lf :: tl => checkLeaf lf && checkLeaves tl

private def leaves : List LeafEntry := [
  ([1, 2, 3], [], [(57, 200)]),
  ([1, 2, 6], [3], [(57, 200)]),
  ([1, 2], [3, 6], [(35, 57), (49, 13), (50, 3), (52, 60), (57, 36), (66, 18), (67, 11), (75, 2)]),
  ([1, 5], [2], [(17, 55), (28, 41), (29, 46), (31, 9), (35, 44), (41, 6)]),
  ([1, 10], [2, 5], [(26, 111), (28, 23), (31, 13), (36, 14), (40, 18), (41, 20)]),
  ([1, 4, 25], [2, 5, 10], [(32, 200)]),
  ([1, 4, 15], [2, 5, 10, 25], [(51, 200)]),
  ([1, 4, 20], [2, 5, 10, 25, 15], [(32, 200)]),
  ([1, 4, 35], [2, 5, 10, 25, 15, 20], [(32, 200)]),
  ([1, 4, 30], [2, 5, 10, 25, 15, 20, 35], [(44, 200)]),
  ([1, 4], [2, 5, 10, 25, 15, 20, 35, 30], [(30, 25), (31, 2), (32, 22), (37, 26), (66, 51), (67, 25), (74, 13), (75, 5), (76, 10), (77, 14), (78, 7)]),
  ([1, 6], [2, 5, 10, 4], [(23, 13), (24, 15), (25, 16), (26, 87), (27, 7), (28, 20), (55, 36), (59, 4), (67, 2), (74, 1)]),
  ([1], [2, 5, 10, 4, 6], [(19, 10), (20, 38), (21, 75), (22, 8), (23, 13), (26, 23), (34, 2), (35, 6), (37, 14), (38, 6), (67, 1), (73, 2), (77, 1)]),
  ([2, 5], [1], [(7, 22), (9, 76), (10, 44), (39, 39), (40, 1), (58, 18), (65, 1)]),
  ([2, 3], [1, 5], [(7, 16), (8, 2), (9, 156), (58, 11), (63, 3), (65, 10), (67, 3)]),
  ([2, 6], [1, 5, 3], [(7, 16), (8, 2), (9, 156), (58, 11), (63, 3), (65, 10), (67, 3)]),
  ([2, 4], [1, 5, 3, 6], [(7, 10), (8, 16), (9, 89), (34, 14), (39, 29), (40, 16), (42, 8), (54, 7), (66, 3), (67, 9)]),
  ([2, 20], [1, 5, 3, 6, 4], [(7, 12), (8, 73), (35, 83), (39, 9), (53, 11), (54, 2), (65, 10)]),
  ([2, 32], [1, 5, 3, 6, 4, 20], [(11, 10), (12, 3), (13, 69), (34, 28), (39, 50), (63, 12), (64, 6), (66, 18), (72, 4)]),
  ([2, 9], [1, 5, 3, 6, 4, 20, 32], [(7, 15), (9, 109), (53, 12), (54, 11), (57, 29), (64, 6), (65, 2), (66, 10), (67, 7)]),
  ([2, 21], [1, 5, 3, 6, 4, 20, 32, 9], [(7, 67), (44, 16), (45, 3), (48, 31), (51, 13), (57, 35), (59, 6), (66, 5), (68, 4), (69, 2), (70, 17), (71, 2)]),
  ([2, 12], [1, 5, 3, 6, 4, 20, 32, 9, 21], [(7, 2), (9, 119), (10, 39), (51, 23), (52, 1), (53, 2), (54, 7), (67, 7)]),
  ([2, 26], [1, 5, 3, 6, 4, 20, 32, 9, 21, 12], [(34, 119), (49, 13), (51, 27), (58, 41)]),
  ([2, 29], [1, 5, 3, 6, 4, 20, 32, 9, 21, 12, 26], [(34, 124), (44, 2), (49, 17), (50, 17), (56, 5), (57, 27), (60, 9)]),
  ([2, 23], [1, 5, 3, 6, 4, 20, 32, 9, 21, 12, 26, 29], [(7, 42), (34, 57), (39, 1), (41, 69), (57, 21), (59, 10)]),
  ([2, 41], [1, 5, 3, 6, 4, 20, 32, 9, 21, 12, 26, 29, 23], [(7, 47), (8, 21), (33, 20), (37, 74), (56, 6), (61, 6), (62, 26)]),
  ([2, 15], [1, 5, 3, 6, 4, 20, 32, 9, 21, 12, 26, 29, 23, 41], [(7, 14), (9, 101), (52, 39), (53, 2), (54, 4), (57, 2), (58, 38)]),
  ([2, 18], [1, 5, 3, 6, 4, 20, 32, 9, 21, 12, 26, 29, 23, 41, 15], [(7, 12), (9, 102), (46, 15), (47, 26), (54, 3), (57, 16), (58, 11), (59, 1), (66, 1), (67, 14)]),
  ([2], [1, 5, 3, 6, 4, 20, 32, 9, 21, 12, 26, 29, 23, 41, 15, 18], [(7, 2), (34, 66), (35, 43), (37, 15), (39, 15), (42, 26), (43, 30), (65, 1), (66, 1), (67, 1), (70, 2), (72, 1)]),
  ([], [1, 2], [(0, 15), (1, 16), (2, 29), (3, 39), (4, 9), (5, 41), (6, 34), (14, 4), (15, 1), (16, 5), (18, 7), (19, 1)])
]

/-! ### 4. Kernel verification of menu and leaves -/

private lemma checkMenuList_append (l1 l2 : List MenuEntry)
    (h1 : checkMenuList l1 = true) (h2 : checkMenuList l2 = true) :
    checkMenuList (l1 ++ l2) = true := by
  induction l1 with
  | nil => exact h2
  | cons x tl ih =>
    simp only [List.cons_append, checkMenuList, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih h1.2⟩

private theorem h_menu_ok_0 : checkMenuList (menuList.take 10) = true := by decide +kernel
private theorem h_menu_ok_1 : checkMenuList ((menuList.drop 10).take 10) = true := by decide +kernel
private theorem h_menu_ok_2 : checkMenuList ((menuList.drop 20).take 10) = true := by decide +kernel
private theorem h_menu_ok_3 : checkMenuList ((menuList.drop 30).take 10) = true := by decide +kernel
private theorem h_menu_ok_4 : checkMenuList ((menuList.drop 40).take 10) = true := by decide +kernel
private theorem h_menu_ok_5 : checkMenuList ((menuList.drop 50).take 10) = true := by decide +kernel
private theorem h_menu_ok_6 : checkMenuList ((menuList.drop 60).take 10) = true := by decide +kernel
private theorem h_menu_ok_7 : checkMenuList (menuList.drop 70) = true := by decide +kernel

private theorem h_menu_ok : checkMenuList menuList = true := by
  have heq : menuList =
      menuList.take 10 ++ (menuList.drop 10).take 10 ++ (menuList.drop 20).take 10 ++
      (menuList.drop 30).take 10 ++ (menuList.drop 40).take 10 ++ (menuList.drop 50).take 10 ++
      (menuList.drop 60).take 10 ++ menuList.drop 70 := rfl
  rw [heq]
  exact checkMenuList_append _ _
    (checkMenuList_append _ _
      (checkMenuList_append _ _
        (checkMenuList_append _ _
          (checkMenuList_append _ _
            (checkMenuList_append _ _
              (checkMenuList_append _ _ h_menu_ok_0 h_menu_ok_1) h_menu_ok_2) h_menu_ok_3)
          h_menu_ok_4) h_menu_ok_5) h_menu_ok_6) h_menu_ok_7

private lemma sumWinTerm_eq_zero_of_R_le (q m L_sc R_sc : ℕ) :
    ∀ fuel k, R_sc ≤ (19 * k + q) * (m + 13) * D_GRID → sumWinTerm q m L_sc R_sc k fuel = 0 := by
  intro fuel
  induction fuel with
  | zero => intro k _; rfl
  | succ f ih =>
    intro k h
    rw [sumWinTerm, winTerm]; dsimp only
    rw [Nat.ble_eq.mpr h]; simp only [↓reduceIte, zero_add]
    exact ih (k + 1) (le_trans h (Nat.mul_le_mul_right D_GRID (Nat.mul_le_mul_right (m + 13) (by omega))))

private lemma sumWinTerm_eq_zero_of_hi_le (q m L_sc R_sc : ℕ) (hq : q ≤ 5) :
    ∀ fuel k, (19 * (k + 1) - q) * m * D_GRID ≤ (19 * k + q) * (m + 13) * D_GRID →
      sumWinTerm q m L_sc R_sc k fuel = 0 := by
  intro fuel
  induction fuel with
  | zero => intro k _; rfl
  | succ f ih =>
    intro k h
    rw [sumWinTerm]
    have h0 : winTerm q m L_sc R_sc k = 0 := by
      rw [winTerm]; dsimp only
      split
      · rfl
      · rw [Nat.ble_eq.mpr h]; rfl
    rw [h0, zero_add]
    have hnext : (19 * (k + 1 + 1) - q) * m * D_GRID ≤ (19 * (k + 1) + q) * (m + 13) * D_GRID := by
      have hsub1 : 19 * (k + 1 + 1) - q = (19 * (k + 1) - q) + 19 := by omega
      rw [hsub1]; nlinarith
    exact ih (k + 1) hnext

private lemma safeSumLoop_eq_sumWinTerm (q m L_sc R_sc : ℕ) (hq : q ≤ 5) :
    ∀ fuel k, safeSumLoop q m L_sc R_sc k fuel = sumWinTerm q m L_sc R_sc k fuel := by
  intro fuel
  induction fuel with
  | zero => intro k; rfl
  | succ f ih =>
    intro k
    rw [safeSumLoop, sumWinTerm, winTerm]; dsimp only
    by_cases h1 : R_sc ≤ (19 * k + q) * (m + 13) * D_GRID
    · rw [Nat.ble_eq.mpr h1]; simp only [↓reduceIte, zero_add]
      exact (sumWinTerm_eq_zero_of_R_le q m L_sc R_sc f (k + 1)
        (le_trans h1 (Nat.mul_le_mul_right D_GRID (Nat.mul_le_mul_right (m + 13) (by omega))))).symm
    · have h1f : Nat.ble R_sc ((19 * k + q) * (m + 13) * D_GRID) = false := by
        cases hv : Nat.ble R_sc ((19 * k + q) * (m + 13) * D_GRID)
        · rfl
        · exact absurd (Nat.ble_eq.mp hv) h1
      rw [h1f]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (19 * (k + 1) - q) * m * D_GRID ≤ (19 * k + q) * (m + 13) * D_GRID
      · rw [Nat.ble_eq.mpr h2]; simp only [↓reduceIte, zero_add]
        have hnext : (19 * (k + 1 + 1) - q) * m * D_GRID ≤ (19 * (k + 1) + q) * (m + 13) * D_GRID := by
          have hsub1 : 19 * (k + 1 + 1) - q = (19 * (k + 1) - q) + 19 := by omega
          rw [hsub1]; nlinarith
        exact (sumWinTerm_eq_zero_of_hi_le q m L_sc R_sc hq f (k + 1) hnext).symm
      · have h2f : Nat.ble ((19 * (k + 1) - q) * m * D_GRID) ((19 * k + q) * (m + 13) * D_GRID) = false := by
          cases hv : Nat.ble ((19 * (k + 1) - q) * m * D_GRID) ((19 * k + q) * (m + 13) * D_GRID)
          · rfl
          · exact absurd (Nat.ble_eq.mp hv) h2
        rw [h2f]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih (k + 1)]

private lemma sumWinTerm_split (q m L_sc R_sc : ℕ) :
    ∀ n fuel k, n ≤ fuel →
      sumWinTerm q m L_sc R_sc k n + sumWinTerm q m L_sc R_sc (k + n) (fuel - n) =
        sumWinTerm q m L_sc R_sc k fuel := by
  intro n
  induction n with
  | zero => intro fuel k _; rw [sumWinTerm]; simp
  | succ n ih =>
    intro fuel k h
    cases fuel with
    | zero => omega
    | succ f =>
      rw [sumWinTerm, sumWinTerm, Nat.succ_sub_succ_eq_sub]
      have hkn : k + (n + 1) = (k + 1) + n := by omega
      rw [hkn, add_assoc, ih f (k + 1) (by omega)]

private lemma winTerm_interior (q m L_sc R_sc k : ℕ) (hq : q ≤ 5)
    (hL : L_sc ≤ (19 * k + q) * (m + 13) * D_GRID)
    (hR : (19 * (k + 1) - q) * m * D_GRID ≤ R_sc)
    (hpos : 247 * k < (19 - 2 * q) * m - 13 * q) :
    winTerm q m L_sc R_sc k = D_GRID * ((19 - 2 * q) * m - 13 * q - 247 * k) := by
  set A := (19 - 2 * q) * m - 13 * q
  have h13 : 13 * q + 247 * k < (19 - 2 * q) * m := by omega
  have hsub_eq : (19 * (k + 1) - q) * m = (19 * k + q) * (m + 13) + (A - 247 * k) := by
    have h1 : 19 * (k + 1) - q = 19 * k + (19 - q) := by omega
    have h2 : (19 - 2 * q) * m + 2 * q * m = 19 * m := by
      have : 19 - 2 * q + 2 * q = 19 := by omega
      nlinarith
    have h3 : (19 - q) * m + q * m = 19 * m := by
      have : 19 - q + q = 19 := by omega
      nlinarith
    have hA : A + 13 * q = (19 - 2 * q) * m := by omega
    rw [h1]
    zify [show 247 * k ≤ A by omega]
    nlinarith
  have hlt_lo_hi : (19 * k + q) * (m + 13) * D_GRID < (19 * (k + 1) - q) * m * D_GRID := by
    have hD : 0 < D_GRID := by decide
    have : 0 < A - 247 * k := by omega
    nlinarith
  have hlt_lo_R : (19 * k + q) * (m + 13) * D_GRID < R_sc := lt_of_lt_of_le hlt_lo_hi hR
  rw [winTerm]; dsimp only
  have hf1 : Nat.ble R_sc ((19 * k + q) * (m + 13) * D_GRID) = false := by
    cases hv : Nat.ble R_sc ((19 * k + q) * (m + 13) * D_GRID)
    · rfl
    · have := Nat.ble_eq.mp hv; omega
  have hf2 : Nat.ble ((19 * (k + 1) - q) * m * D_GRID) ((19 * k + q) * (m + 13) * D_GRID) = false := by
    cases hv : Nat.ble ((19 * (k + 1) - q) * m * D_GRID) ((19 * k + q) * (m + 13) * D_GRID)
    · rfl
    · have := Nat.ble_eq.mp hv; omega
  rw [hf1, hf2]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hb_eq : (if Nat.ble ((19 * (k + 1) - q) * m * D_GRID) R_sc = true then
      (19 * (k + 1) - q) * m * D_GRID else R_sc) = (19 * (k + 1) - q) * m * D_GRID := by
    rw [Nat.ble_eq.mpr hR]; rfl
  have ha_eq : (if Nat.ble ((19 * k + q) * (m + 13) * D_GRID) L_sc = true then
      L_sc else (19 * k + q) * (m + 13) * D_GRID) = (19 * k + q) * (m + 13) * D_GRID := by
    by_cases hle : (19 * k + q) * (m + 13) * D_GRID ≤ L_sc
    · rw [Nat.ble_eq.mpr hle]; simp only [↓reduceIte]; omega
    · have hfl : Nat.ble ((19 * k + q) * (m + 13) * D_GRID) L_sc = false := by
        cases hv : Nat.ble ((19 * k + q) * (m + 13) * D_GRID) L_sc
        · rfl
        · exact absurd (Nat.ble_eq.mp hv) hle
      rw [hfl]; rfl
  rw [hb_eq, ha_eq]
  have hmul : (19 * (k + 1) - q) * m * D_GRID = (19 * k + q) * (m + 13) * D_GRID + D_GRID * (A - 247 * k) := by
    rw [hsub_eq]; ring
  omega

private lemma sum_linear_nat (A : ℕ) :
    ∀ n k1, (n = 0 ∨ 247 * (k1 + n - 1) < A) →
      (∑ i ∈ Finset.range n, (A - 247 * (k1 + i))) =
        n * A - 247 * (((k1 + (k1 + n - 1)) * n) / 2) := by
  intro n
  induction n with
  | zero => intro k1 _; simp
  | succ n ih =>
    intro k1 h
    have hlt : 247 * (k1 + n) < A := by
      rcases h with h0 | h1
      · omega
      · simpa using h1
    have hprev : n = 0 ∨ 247 * (k1 + n - 1) < A := by
      by_cases hn : n = 0
      · left; exact hn
      · right; omega
    rw [Finset.sum_range_succ, ih k1 hprev]
    simp only [show k1 + (n + 1) - 1 = k1 + n by omega]
    by_cases hn : n = 0
    · subst hn; simp; omega
    · have heven1 : 2 ∣ (k1 + (k1 + n - 1)) * n := by
        rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨(k1 + (k1 + n - 1)) * t, by nlinarith⟩
        · have hs : k1 + (k1 + n - 1) = 2 * (k1 + t) := by omega
          exact ⟨(k1 + t) * n, by rw [hs]; ring⟩
      have heven2 : 2 ∣ (k1 + (k1 + n)) * (n + 1) := by
        rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
        · have hs : k1 + (k1 + n) = 2 * (k1 + t) := by omega
          exact ⟨(k1 + t) * (n + 1), by rw [hs]; ring⟩
        · exact ⟨(k1 + (k1 + n)) * (t + 1), by nlinarith⟩
      have hdiv_step : ((k1 + (k1 + n)) * (n + 1)) / 2 =
          ((k1 + (k1 + n - 1)) * n) / 2 + (k1 + n) := by
        obtain ⟨u, hu⟩ := heven1
        obtain ⟨v, hv⟩ := heven2
        have huv : 2 * v = 2 * u + 2 * (k1 + n) := by
          have hsub : k1 + n = (k1 + n - 1) + 1 := by omega
          have hpol : (k1 + (k1 + n)) * (n + 1) = (k1 + (k1 + n - 1)) * n + 2 * (k1 + n) := by
            zify [show 1 ≤ k1 + n by omega]; ring
          linarith
        omega
      have hle1 : 247 * (((k1 + (k1 + n - 1)) * n) / 2) ≤ n * A := by
        obtain ⟨u, hu⟩ := heven1
        have h2u : 2 * u = (k1 + (k1 + n - 1)) * n := hu.symm
        have h2 : 247 * (k1 + (k1 + n - 1)) ≤ 2 * A := by omega
        have h3 : 247 * (2 * u) ≤ 2 * (n * A) := by rw [h2u]; nlinarith
        omega
      rw [hdiv_step]
      have hmul_s : (n + 1) * A = n * A + A := by ring
      rw [hmul_s]; omega

private lemma sumWinTerm_interior (q m L_sc R_sc k1 : ℕ) (hq : q ≤ 5) :
    ∀ n, (n = 0 ∨
      (L_sc ≤ (19 * k1 + q) * (m + 13) * D_GRID ∧
       (19 * (k1 + n) - q) * m * D_GRID ≤ R_sc ∧
       247 * (k1 + n - 1) < (19 - 2 * q) * m - 13 * q)) →
      sumWinTerm q m L_sc R_sc k1 n =
        D_GRID * (n * ((19 - 2 * q) * m - 13 * q) - 247 * (((k1 + (k1 + n - 1)) * n) / 2)) := by
  intro n
  have hsum_eq : ∀ f k, sumWinTerm q m L_sc R_sc k f =
      ∑ i ∈ Finset.range f, winTerm q m L_sc R_sc (k + i) := by
    intro f
    induction f with
    | zero => intro k; simp [sumWinTerm]
    | succ f ih =>
      intro k
      rw [sumWinTerm, ih (k + 1), Finset.sum_range_succ']
      have hcongr : ∑ i ∈ Finset.range f, winTerm q m L_sc R_sc (k + 1 + i) =
          ∑ i ∈ Finset.range f, winTerm q m L_sc R_sc (k + (i + 1)) :=
        Finset.sum_congr rfl (fun i _ => by rw [show k + 1 + i = k + (i + 1) by omega])
      rw [hcongr, add_zero, add_comm]
  rw [hsum_eq]
  intro h
  rcases h with rfl | ⟨hL, hR, hpos⟩
  · simp
  · have hterm : ∀ i ∈ Finset.range n,
        winTerm q m L_sc R_sc (k1 + i) =
          D_GRID * ((19 - 2 * q) * m - 13 * q - 247 * (k1 + i)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      apply winTerm_interior q m L_sc R_sc (k1 + i) hq
      · exact le_trans hL (Nat.mul_le_mul_right D_GRID (Nat.mul_le_mul_right (m + 13) (by omega)))
      · exact le_trans (Nat.mul_le_mul_right D_GRID (Nat.mul_le_mul_right m (by omega))) hR
      · omega
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    rw [sum_linear_nat _ n k1 (by right; exact hpos)]

private lemma safeLenSumClosed_le_nat (q l_abs r_abs m : ℕ) (hq1 : 1 ≤ q) (hq5 : q ≤ 5) :
    safeLenSumClosed q l_abs r_abs m ≤ safeLenSumNat q l_abs r_abs m := by
  rw [safeLenSumClosed, safeLenSumNat]; dsimp only
  set L_sc := 19 * q * m * (m + 13) * l_abs
  set R_sc := 19 * q * m * (m + 13) * r_abs
  set k0 := kStart q m l_abs
  set k1 := k0 + 2
  set A := (19 - 2 * q) * m - 13 * q
  rw [safeSumLoop_eq_sumWinTerm q m L_sc R_sc hq5 400 k0]
  have hsplit2 : sumWinTerm q m L_sc R_sc k0 400 =
      winTerm q m L_sc R_sc k0 + winTerm q m L_sc R_sc (k0 + 1) + sumWinTerm q m L_sc R_sc k1 398 := by
    have h1 := sumWinTerm_split q m L_sc R_sc 2 400 k0 (by omega)
    have h2 : sumWinTerm q m L_sc R_sc k0 2 = winTerm q m L_sc R_sc k0 + winTerm q m L_sc R_sc (k0 + 1) := by
      simp [sumWinTerm]
    rw [h2, show (400 : ℕ) - 2 = 398 from rfl] at h1
    exact h1.symm
  by_cases hA0 : A = 0
  · have hbeq : Nat.beq A 0 = true := by rw [hA0]; rfl
    rw [hbeq]; simp
  · have hA0f : Nat.beq A 0 = false := by
      cases hv : Nat.beq A 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hv) hA0
    rw [hA0f]; simp only [Bool.false_eq_true, ↓reduceIte]
    set k_pos := (A - 1) / 247
    set rhs_hi := (19 * q * (m + 13) * r_abs) / D_GRID
    set base := winTerm q m L_sc R_sc k0 + winTerm q m L_sc R_sc (k0 + 1)
    by_cases hrhs : rhs_hi < 19 - q
    · have hblt : Nat.blt rhs_hi (19 - q) = true := Nat.blt_eq.mpr hrhs
      rw [hblt]; simp only [↓reduceIte]; omega
    · have hblt : Nat.blt rhs_hi (19 - q) = false := by
        cases hv : Nat.blt rhs_hi (19 - q)
        · rfl
        · exact absurd (Nat.blt_eq.mp hv) hrhs
      rw [hblt]; simp only [Bool.false_eq_true, ↓reduceIte]
      set k_hi := (rhs_hi - (19 - q)) / 19
      set k2_a := if Nat.ble k_pos k_hi then k_pos else k_hi
      set k2 := if Nat.ble k2_a (k0 + 397) then k2_a else (k0 + 397)
      by_cases hk12 : k1 ≤ k2
      · rw [Nat.ble_eq.mpr hk12]; simp only [↓reduceIte]
        set n := k2 + 1 - k1
        have hk2_le_397 : k2 ≤ k0 + 397 := by
          dsimp only [k2]; split <;> rename_i h
          · exact Nat.ble_eq.mp h
          · exact le_refl _
        have hk2_le_a : k2 ≤ k2_a := by
          dsimp only [k2]; split
          · exact le_refl _
          · rename_i h
            by_contra hlt; push Not at hlt
            have : Nat.ble k2_a (k0 + 397) = true := Nat.ble_eq.mpr (by omega)
            rw [this] at h; exact h rfl
        have hk2_le_pos : k2 ≤ k_pos := by
          have : k2_a ≤ k_pos := by
            dsimp only [k2_a]; split
            · exact le_refl _
            · rename_i h
              by_contra hlt; push Not at hlt
              have : Nat.ble k_pos k_hi = true := Nat.ble_eq.mpr (by omega)
              rw [this] at h; exact h rfl
          exact le_trans hk2_le_a this
        have hk2_le_hi : k2 ≤ k_hi := by
          have : k2_a ≤ k_hi := by
            dsimp only [k2_a]; split <;> rename_i h
            · exact Nat.ble_eq.mp h
            · exact le_refl _
          exact le_trans hk2_le_a this
        have hL_ok : L_sc ≤ (19 * k1 + q) * (m + 13) * D_GRID := by
          have hD : 0 < D_GRID := by decide
          have hk0_def : k0 = ((19 * q * m * l_abs) / D_GRID) / 19 - 1 := rfl
          have h1 : (19 * q * m * l_abs) / D_GRID < 19 * k1 := by omega
          have h2 : 19 * q * m * l_abs < (19 * k1) * D_GRID := by
            have := Nat.div_add_mod (19 * q * m * l_abs) D_GRID
            have := Nat.mod_lt (19 * q * m * l_abs) hD
            nlinarith
          have h3 : 19 * q * m * l_abs ≤ (19 * k1 + q) * D_GRID := by nlinarith
          have hL_eq : L_sc = (19 * q * m * l_abs) * (m + 13) := by dsimp [L_sc]; ring
          rw [hL_eq]; nlinarith
        have hR_ok : (19 * (k1 + n) - q) * m * D_GRID ≤ R_sc := by
          have hk1n : k1 + n = k2 + 1 := by omega
          rw [hk1n]
          have h1 : 19 * (k2 + 1) - q ≤ rhs_hi := by omega
          have h2 : rhs_hi * D_GRID ≤ 19 * q * (m + 13) * r_abs := Nat.div_mul_le_self _ _
          have h3 : (19 * (k2 + 1) - q) * D_GRID ≤ 19 * q * (m + 13) * r_abs :=
            le_trans (Nat.mul_le_mul_right D_GRID h1) h2
          have : R_sc = m * (19 * q * (m + 13) * r_abs) := by dsimp [R_sc]; ring
          rw [this]; nlinarith
        have hpos_ok : 247 * (k1 + n - 1) < A := by
          have hk1n1 : k1 + n - 1 = k2 := by omega
          rw [hk1n1]
          have : 247 * k_pos ≤ A - 1 := Nat.mul_div_le (A - 1) 247
          omega
        have hint : sumWinTerm q m L_sc R_sc k1 n =
            D_GRID * (n * A - 247 * (((k1 + k2) * n) / 2)) := by
          have h := sumWinTerm_interior q m L_sc R_sc k1 hq5 n (Or.inr ⟨hL_ok, hR_ok, hpos_ok⟩)
          have hk1n1 : k1 + n - 1 = k2 := by omega
          rw [hk1n1] at h
          exact h
        have hsp1 := sumWinTerm_split q m L_sc R_sc n 398 k1 (by omega)
        have hsp2 : winTerm q m L_sc R_sc (k2 + 1) ≤ sumWinTerm q m L_sc R_sc (k1 + n) (398 - n) := by
          have hk1n_eq : k1 + n = k2 + 1 := by omega
          rw [hk1n_eq]
          obtain ⟨r, hr⟩ : ∃ r, 398 - n = r + 1 := ⟨398 - n - 1, by omega⟩
          rw [hr, sumWinTerm]; omega
        rw [hsplit2, ← hsp1, hint]
        omega
      · have hfk : Nat.ble k1 k2 = false := by
          cases hv : Nat.ble k1 k2
          · rfl
          · exact absurd (Nat.ble_eq.mp hv) hk12
        rw [hfk]; simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 := sumWinTerm_split q m L_sc R_sc 1 398 k1 (by omega)
        rw [show sumWinTerm q m L_sc R_sc k1 1 = winTerm q m L_sc R_sc k1 + 0 from rfl] at h1
        omega

private theorem h_leaves_ok : checkLeaves leaves = true := by decide +kernel

/-! ### 5. Soundness bridges for `F_bad`, `badNum`, and `speed_bad_cover` -/

private lemma F_bad_eq (X : ℕ) :
    F_bad X = 2 * D_AB * (X / (19 * D_AB)) + min (X % (19 * D_AB)) D_AB + (X % (19 * D_AB) - 18 * D_AB) := by
  unfold F_bad
  change 2 * D_AB * (X / (19 * D_AB)) +
    (if Nat.ble (X % (19 * D_AB)) D_AB then X % (19 * D_AB) else D_AB) +
    (X % (19 * D_AB) - 18 * D_AB) = _
  congr 1; congr 1
  by_cases h : X % (19 * D_AB) ≤ D_AB
  · rw [Nat.ble_eq.mpr h, if_pos rfl, min_eq_left h]
  · have hfalse : Nat.ble (X % (19 * D_AB)) D_AB = false := by
      cases hval : Nat.ble (X % (19 * D_AB)) D_AB
      · rfl
      · exact absurd (Nat.ble_eq.mp hval) h
    rw [min_eq_right (Nat.le_of_not_le h)]; simp [hfalse]

private lemma F_bad_bounds (X : ℕ) :
    2 * X ≤ 19 * F_bad X + 17 * D_AB ∧ 19 * F_bad X ≤ 2 * X + 17 * D_AB := by
  rw [F_bad_eq]
  have hdiv : (19 * D_AB) * (X / (19 * D_AB)) + X % (19 * D_AB) = X := Nat.div_add_mod X (19 * D_AB)
  have hrlt : X % (19 * D_AB) < 19 * D_AB := Nat.mod_lt X (by norm_num [D_AB])
  dsimp only [D_AB] at hdiv hrlt ⊢
  by_cases h1 : X % (19 * 600000) ≤ 600000
  · rw [min_eq_left h1]; omega
  · by_cases h2 : X % (19 * 600000) ≤ 18 * 600000
    · rw [min_eq_right (by omega)]; omega
    · rw [min_eq_right (by omega)]; omega

private lemma F_bad_mono {X Y : ℕ} (hXY : X ≤ Y) : F_bad X ≤ F_bad Y := by
  rw [F_bad_eq, F_bad_eq]
  have hPpos : 0 < 19 * D_AB := by norm_num [D_AB]
  have hq : X / (19 * D_AB) ≤ Y / (19 * D_AB) := Nat.div_le_div_right hXY
  have hdivX : (19 * D_AB) * (X / (19 * D_AB)) + X % (19 * D_AB) = X := Nat.div_add_mod X (19 * D_AB)
  have hdivY : (19 * D_AB) * (Y / (19 * D_AB)) + Y % (19 * D_AB) = Y := Nat.div_add_mod Y (19 * D_AB)
  have hrX : X % (19 * D_AB) < 19 * D_AB := Nat.mod_lt X hPpos
  have hrY : Y % (19 * D_AB) < 19 * D_AB := Nat.mod_lt Y hPpos
  dsimp only [D_AB] at hPpos hq hdivX hdivY hrX hrY ⊢
  by_cases hqeq : X / (19 * 600000) = Y / (19 * 600000)
  · rw [hqeq]
    have hrm : X % (19 * 600000) ≤ Y % (19 * 600000) := by omega
    have hmin : min (X % (19 * 600000)) 600000 ≤ min (Y % (19 * 600000)) 600000 := min_le_min_right 600000 hrm
    have hsub : X % (19 * 600000) - 18 * 600000 ≤ Y % (19 * 600000) - 18 * 600000 := Nat.sub_le_sub_right hrm _
    omega
  · have hqlt : X / (19 * 600000) + 1 ≤ Y / (19 * 600000) := by omega
    have h1 : min (X % (19 * 600000)) 600000 ≤ 600000 := min_le_right _ _
    have h2 : X % (19 * 600000) - 18 * 600000 ≤ 600000 := by omega
    omega

private lemma badNum_tail_le (aN bN v : ℕ) (hab : aN ≤ bN) :
    19 * badNum aN bN v ≤ 38 * v * (bN - aN) + 34 * D_AB := by
  have hle : 19 * v * aN ≤ 19 * v * bN := Nat.mul_le_mul_left _ hab
  have hmono : F_bad (19 * v * aN) ≤ F_bad (19 * v * bN) := F_bad_mono hle
  have h1 := (F_bad_bounds (19 * v * bN)).2
  have h2 := (F_bad_bounds (19 * v * aN)).1
  have hdiff : 19 * v * bN = 19 * v * aN + 19 * v * (bN - aN) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hab]
  have h38 : 38 * v * (bN - aN) = 2 * (19 * v * (bN - aN)) := by ring
  unfold badNum
  have hmulsub : 19 * (F_bad (19 * v * bN) - F_bad (19 * v * aN)) =
      19 * F_bad (19 * v * bN) - 19 * F_bad (19 * v * aN) := Nat.mul_sub _ _ _
  rw [hmulsub, h38]
  omega

private def segLen (X : ℝ) (k : ℕ) : ℝ :=
  max (0 : ℝ) (min X (((k * (19 * D_AB) + D_AB : ℕ) : ℝ)) -
    max (0 : ℝ) (((k * (19 * D_AB) : ℕ) : ℝ) - (D_AB : ℝ)))

private lemma segLen_zero_of_ge (X : ℕ) (k : ℕ) (hk : X / (19 * D_AB) + 2 ≤ k) :
    segLen (X : ℝ) k = 0 := by
  unfold segLen
  have hP : 0 < 19 * D_AB := by norm_num [D_AB]
  have hX : X < (X / (19 * D_AB) + 1) * (19 * D_AB) := by
    have := Nat.div_add_mod X (19 * D_AB)
    have := Nat.mod_lt X hP
    nlinarith
  have hle : (X : ℝ) ≤ ((k * (19 * D_AB) : ℕ) : ℝ) - (D_AB : ℝ) := by
    have hN : X + D_AB ≤ k * (19 * D_AB) := by nlinarith
    have hNR : (X : ℝ) + (D_AB : ℝ) ≤ ((k * (19 * D_AB) : ℕ) : ℝ) := by exact_mod_cast hN
    linarith
  have hmax : (X : ℝ) ≤ max (0 : ℝ) (((k * (19 * D_AB) : ℕ) : ℝ) - (D_AB : ℝ)) :=
    le_trans hle (le_max_right _ _)
  have hmin : min (X : ℝ) (((k * (19 * D_AB) + D_AB : ℕ) : ℝ)) ≤ (X : ℝ) := min_le_left _ _
  exact max_eq_left (by linarith)

private lemma sum_segLen_eq_F_bad (X K : ℕ) (hK : X / (19 * D_AB) + 2 ≤ K) :
    ((List.range K).map fun (k : ℕ) => segLen (X : ℝ) k).sum = (F_bad X : ℝ) := by
  rw [F_bad_eq]
  set q : ℕ := X / (19 * D_AB)
  set r : ℕ := X % (19 * D_AB)
  have hdiv : (19 * D_AB) * q + r = X := Nat.div_add_mod X (19 * D_AB)
  have hrlt : r < 19 * D_AB := Nat.mod_lt X (by norm_num [D_AB])
  have hreduce : ∀ n, q + 2 ≤ n →
      ((List.range n).map fun (k : ℕ) => segLen (X : ℝ) k).sum =
      ((List.range (q + 2)).map fun (k : ℕ) => segLen (X : ℝ) k).sum := by
    intro n hn
    induction n with
    | zero => exact absurd hn (Nat.not_succ_le_zero _)
    | succ m ih =>
      by_cases hm : q + 2 ≤ m
      · rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        rw [segLen_zero_of_ge X m hm, add_zero]
        exact ih hm
      · have : m + 1 = q + 2 := by omega
        rw [this]
  rw [hreduce K hK]
  have h0 : segLen (X : ℝ) 0 = min (X : ℝ) (D_AB : ℝ) := by
    unfold segLen
    have hDpos : (0 : ℝ) ≤ (D_AB : ℝ) := Nat.cast_nonneg D_AB
    have hmax : max (0 : ℝ) ((((0 * (19 * D_AB) : ℕ) : ℝ) - (D_AB : ℝ))) = 0 := by
      simp only [zero_mul, Nat.cast_zero, zero_sub]
      exact max_eq_left (by linarith)
    rw [hmax, sub_zero]
    simp only [zero_mul, zero_add]
    exact max_eq_right (le_min (Nat.cast_nonneg X) hDpos)
  have hmid : ∀ k, 1 ≤ k → k < q → segLen (X : ℝ) k = 2 * (D_AB : ℝ) := by
    intro k hk1 hkq
    unfold segLen
    have h1 : k * (19 * D_AB) + D_AB ≤ X := by
      have : (k + 1) * (19 * D_AB) ≤ q * (19 * D_AB) := Nat.mul_le_mul_right (19 * D_AB) hkq
      linarith
    have h2 : D_AB ≤ k * (19 * D_AB) := by
      have : 1 * (19 * D_AB) ≤ k * (19 * D_AB) := Nat.mul_le_mul_right (19 * D_AB) hk1
      linarith
    have h1R : ((k * (19 * D_AB) + D_AB : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h1
    have h2R : (D_AB : ℝ) ≤ ((k * (19 * D_AB) : ℕ) : ℝ) := by exact_mod_cast h2
    rw [min_eq_right h1R, max_eq_right (by linarith : (0 : ℝ) ≤ ((k * (19 * D_AB) : ℕ) : ℝ) - (D_AB : ℝ))]
    push_cast
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ ((k : ℝ) * (19 * (D_AB : ℝ)) + (D_AB : ℝ)) - ((k : ℝ) * (19 * (D_AB : ℝ)) - (D_AB : ℝ)))]
    ring
  have hlast : segLen (X : ℝ) (q + 1) = ((r - 18 * D_AB : ℕ) : ℝ) := by
    unfold segLen
    have h1 : X ≤ (q + 1) * (19 * D_AB) + D_AB := by linarith
    have h2 : D_AB ≤ (q + 1) * (19 * D_AB) := by
      have : 1 * (19 * D_AB) ≤ (q + 1) * (19 * D_AB) := Nat.mul_le_mul_right (19 * D_AB) (Nat.succ_le_succ (Nat.zero_le q))
      linarith
    have h1R : (X : ℝ) ≤ (((q + 1) * (19 * D_AB) + D_AB : ℕ) : ℝ) := by exact_mod_cast h1
    have h2R : (D_AB : ℝ) ≤ (((q + 1) * (19 * D_AB) : ℕ) : ℝ) := by exact_mod_cast h2
    rw [min_eq_left h1R, max_eq_right (by linarith : (0 : ℝ) ≤ (((q + 1) * (19 * D_AB) : ℕ) : ℝ) - (D_AB : ℝ))]
    have hXeq : (X : ℝ) = (q : ℝ) * (19 * (D_AB : ℝ)) + (r : ℝ) := by
      have hXnat : X = q * (19 * D_AB) + r := by linarith
      exact_mod_cast hXnat
    have hsub : (X : ℝ) - ((((q + 1) * (19 * D_AB) : ℕ) : ℝ) - (D_AB : ℝ)) = (r : ℝ) - 18 * (D_AB : ℝ) := by
      rw [hXeq]; push_cast; ring
    rw [hsub]
    by_cases hr18 : 18 * D_AB ≤ r
    · have h18R : 18 * (D_AB : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr18
      rw [max_eq_right (by linarith), Nat.cast_sub hr18]
      push_cast; ring
    · have h18R : (r : ℝ) ≤ 18 * (D_AB : ℝ) := by exact_mod_cast (show r ≤ 18 * D_AB by omega)
      rw [max_eq_left (by linarith)]
      have : r - 18 * D_AB = 0 := by omega
      rw [this]; simp
  by_cases hq0 : q = 0
  · have hrX : r = X := by rw [← hdiv, hq0]; omega
    have hlast0 : segLen (X : ℝ) 1 = ((r - 18 * D_AB : ℕ) : ℝ) := by
      have h' := hlast; rw [hq0, zero_add] at h'; exact h'
    rw [hq0]
    simp only [zero_add, List.range_succ, List.range_zero, List.nil_append,
      List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    rw [h0, hlast0, hrX]
    push_cast
    ring
  · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
    have hq_term : segLen (X : ℝ) q = (D_AB : ℝ) + ((min r D_AB : ℕ) : ℝ) := by
      unfold segLen
      have h2 : D_AB ≤ q * (19 * D_AB) := by
        have : 1 * (19 * D_AB) ≤ q * (19 * D_AB) := Nat.mul_le_mul_right (19 * D_AB) hq1
        linarith
      have h2R : (D_AB : ℝ) ≤ ((q * (19 * D_AB) : ℕ) : ℝ) := by exact_mod_cast h2
      rw [max_eq_right (by linarith : (0 : ℝ) ≤ ((q * (19 * D_AB) : ℕ) : ℝ) - (D_AB : ℝ))]
      have hXeq : (X : ℝ) = ((q * (19 * D_AB) : ℕ) : ℝ) + (r : ℝ) := by
        have hXnat : X = q * (19 * D_AB) + r := by linarith
        exact_mod_cast hXnat
      rw [hXeq]
      push_cast
      by_cases hrD : r ≤ D_AB
      · have hrDR : (r : ℝ) ≤ (D_AB : ℝ) := by exact_mod_cast hrD
        rw [min_eq_left (by linarith), min_eq_left hrDR, max_eq_right (by linarith)]
        ring
      · have hrDR : (D_AB : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show D_AB ≤ r by omega)
        rw [min_eq_right (by linarith), min_eq_right hrDR, max_eq_right (by linarith)]
        ring
    have h0_val : segLen (X : ℝ) 0 = (D_AB : ℝ) := by
      rw [h0]
      have hDX : D_AB ≤ X := by
        have : 1 * (19 * D_AB) ≤ q * (19 * D_AB) := Nat.mul_le_mul_right (19 * D_AB) hq1
        linarith
      have hDXR : (D_AB : ℝ) ≤ (X : ℝ) := by exact_mod_cast hDX
      exact min_eq_right hDXR
    have hsum_q : ∀ m, 1 ≤ m → m ≤ q →
        ((List.range m).map fun (k : ℕ) => segLen (X : ℝ) k).sum =
        (D_AB : ℝ) + ((m - 1 : ℕ) : ℝ) * (2 * (D_AB : ℝ)) := by
      intro m hm1 hmq
      induction m with
      | zero => omega
      | succ j ih =>
        by_cases hj : j = 0
        · subst hj; simp [h0_val]
        · rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          rw [ih (by omega) (by omega), hmid j (by omega) (by omega)]
          have hsub : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
            exact_mod_cast (show j = j - 1 + 1 by omega)
          simp only [Nat.add_sub_cancel]
          rw [hsub]; ring
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [hsum_q q hq1 le_rfl, hq_term, hlast]
    have hqsub : (q : ℝ) = ((q - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show q = q - 1 + 1 by omega)
    push_cast
    rw [hqsub]; ring

private lemma clipped_sub_eq (X0 X1 u w : ℝ) (h0 : 0 ≤ X0) (h01 : X0 ≤ X1) :
    max (0 : ℝ) (min X1 w - max X0 u) =
      max (0 : ℝ) (min X1 w - max (0 : ℝ) u) - max (0 : ℝ) (min X0 w - max (0 : ℝ) u) := by
  simp only [max_def, min_def]
  split_ifs <;> linarith

private lemma speed_bad_cover (aN bN v : ℕ) (hab : aN ≤ bN) (hv : 0 < v) :
    ∃ L : List (ℝ × ℝ),
      (∀ t : ℝ, (aN : ℝ) / (D_AB : ℝ) ≤ t → t ≤ (bN : ℝ) / (D_AB : ℝ) →
        dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 < (1 / 19 : ℝ) →
        ∃ p ∈ L, p.1 < t ∧ t < p.2) ∧
      (L.map fun p => max (0 : ℝ) (min ((bN : ℝ) / (D_AB : ℝ)) p.2 - max ((aN : ℝ) / (D_AB : ℝ)) p.1)).sum =
        (badNum aN bN v : ℝ) / (19 * (v : ℝ) * (D_AB : ℝ)) := by
  set X0 : ℕ := 19 * v * aN
  set X1 : ℕ := 19 * v * bN
  set K : ℕ := X1 / (19 * D_AB) + 2
  have hDpos : (0 : ℝ) < (D_AB : ℝ) := by norm_num [D_AB]
  have hvpos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  have hSpos : (0 : ℝ) < 19 * (v : ℝ) * (D_AB : ℝ) := by positivity
  let L : List (ℝ × ℝ) := (List.range K).map fun (k : ℕ) =>
    (((k : ℝ) - 1 / 19) / (v : ℝ), ((k : ℝ) + 1 / 19) / (v : ℝ))
  refine ⟨L, ?_, ?_⟩
  · intro t ht1 ht2 hdist
    have habs := dist_lt_iff_exists_int (t * (v : ℝ)) (1 / 19) hdist
    have htv0 : 0 ≤ t * (v : ℝ) := by
      have ht0 : (0 : ℝ) ≤ t := le_trans (div_nonneg (Nat.cast_nonneg aN) (le_of_lt hDpos)) ht1
      exact mul_nonneg ht0 (le_of_lt hvpos)
    have hz0 : (0 : ℤ) ≤ round (t * (v : ℝ)) := round_nonneg_of_nonneg htv0
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hz0
    have habsk : |t * (v : ℝ) - (k : ℝ)| < 1 / 19 := by
      have : (round (t * (v : ℝ)) : ℝ) = (k : ℝ) := by exact_mod_cast hk
      rwa [this] at habs
    rw [abs_lt] at habsk
    have hk_lt : k < K := by
      have htv_hi : t * (v : ℝ) ≤ (X1 : ℝ) / ((19 * D_AB : ℕ) : ℝ) := by
        have hX1 : (X1 : ℝ) = 19 * (v : ℝ) * (bN : ℝ) := by simp only [X1]; push_cast; ring
        rw [hX1]; push_cast
        have := mul_le_mul_of_nonneg_right ht2 (le_of_lt hvpos)
        have hcancel : 19 * (v : ℝ) * (bN : ℝ) / (19 * (D_AB : ℝ)) = (bN : ℝ) / (D_AB : ℝ) * (v : ℝ) := by
          field_simp [ne_of_gt hDpos]
        linarith
      have hdiv : (X1 : ℝ) / ((19 * D_AB : ℕ) : ℝ) < ((X1 / (19 * D_AB) + 1 : ℕ) : ℝ) := by
        have hPpos : 0 < 19 * D_AB := by norm_num [D_AB]
        have h1 : X1 < (X1 / (19 * D_AB) + 1) * (19 * D_AB) := by
          have := Nat.div_add_mod X1 (19 * D_AB)
          have := Nat.mod_lt X1 hPpos
          nlinarith
        have h1R : (X1 : ℝ) < ((X1 / (19 * D_AB) + 1 : ℕ) : ℝ) * ((19 * D_AB : ℕ) : ℝ) := by
          exact_mod_cast h1
        exact (div_lt_iff₀ (Nat.cast_pos.mpr hPpos)).mpr h1R
      have hkR : (k : ℝ) < (K : ℝ) := by
        have hKeq : (K : ℝ) = ((X1 / (19 * D_AB) + 1 : ℕ) : ℝ) + 1 := by simp only [K]; push_cast; ring
        linarith
      exact_mod_cast hkR
    refine ⟨(((k : ℝ) - 1 / 19) / (v : ℝ), ((k : ℝ) + 1 / 19) / (v : ℝ)), ?_, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk_lt, rfl⟩
    · exact (div_lt_iff₀ hvpos).mpr (by linarith)
    · exact (lt_div_iff₀ hvpos).mpr (by linarith)
  · have hterm : ∀ k : ℕ,
        max (0 : ℝ) (min ((bN : ℝ) / (D_AB : ℝ)) (((k : ℝ) + 1 / 19) / (v : ℝ)) -
          max ((aN : ℝ) / (D_AB : ℝ)) (((k : ℝ) - 1 / 19) / (v : ℝ))) =
        (segLen (X1 : ℝ) k - segLen (X0 : ℝ) k) / (19 * (v : ℝ) * (D_AB : ℝ)) := by
      intro k
      have hX0R : (X0 : ℝ) = 19 * (v : ℝ) * (aN : ℝ) := by simp only [X0]; push_cast; ring
      have hX1R : (X1 : ℝ) = 19 * (v : ℝ) * (bN : ℝ) := by simp only [X1]; push_cast; ring
      have hscale : ∀ x : ℝ, (19 * (v : ℝ) * (D_AB : ℝ)) * x / (19 * (v : ℝ) * (D_AB : ℝ)) = x := fun x =>
        mul_div_cancel_left₀ x (ne_of_gt hSpos)
      rw [← hscale (max (0 : ℝ) _)]
      congr 1
      rw [mul_max_of_nonneg _ _ (le_of_lt hSpos), mul_zero, mul_sub,
          mul_min_of_nonneg _ _ (le_of_lt hSpos), mul_max_of_nonneg _ _ (le_of_lt hSpos)]
      have h1 : 19 * (v : ℝ) * (D_AB : ℝ) * ((bN : ℝ) / (D_AB : ℝ)) = (X1 : ℝ) := by
        rw [hX1R]; field_simp [ne_of_gt hDpos]
      have h2 : 19 * (v : ℝ) * (D_AB : ℝ) * ((aN : ℝ) / (D_AB : ℝ)) = (X0 : ℝ) := by
        rw [hX0R]; field_simp [ne_of_gt hDpos]
      have h3 : 19 * (v : ℝ) * (D_AB : ℝ) * (((k : ℝ) + 1 / 19) / (v : ℝ)) =
          ((k * (19 * D_AB) + D_AB : ℕ) : ℝ) := by
        push_cast; field_simp [ne_of_gt hvpos]
      have h4 : 19 * (v : ℝ) * (D_AB : ℝ) * (((k : ℝ) - 1 / 19) / (v : ℝ)) =
          ((k * (19 * D_AB) : ℕ) : ℝ) - (D_AB : ℝ) := by
        push_cast; field_simp [ne_of_gt hvpos]
      rw [h1, h2, h3, h4]
      exact clipped_sub_eq (X0 : ℝ) (X1 : ℝ) _ _ (Nat.cast_nonneg X0)
        (by exact_mod_cast (Nat.mul_le_mul_left (19 * v) hab))
    have hmap : (L.map fun p => max (0 : ℝ) (min ((bN : ℝ) / (D_AB : ℝ)) p.2 - max ((aN : ℝ) / (D_AB : ℝ)) p.1)) =
        (List.range K).map fun k => (segLen (X1 : ℝ) k - segLen (X0 : ℝ) k) / (19 * (v : ℝ) * (D_AB : ℝ)) := by
      simp only [L, List.map_map]
      congr 1; funext k; exact hterm k
    rw [hmap]
    have hsum_div : ∀ (l : List ℕ) (f g : ℕ → ℝ) (c : ℝ),
        (l.map fun k => (f k - g k) / c).sum = ((l.map f).sum - (l.map g).sum) / c := by
      intro l f g c
      induction l with
      | nil => simp
      | cons x tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hsum_div]
    have hK0 : X0 / (19 * D_AB) + 2 ≤ K := by
      have : X0 / (19 * D_AB) ≤ X1 / (19 * D_AB) := Nat.div_le_div_right (Nat.mul_le_mul_left (19 * v) hab)
      omega
    rw [sum_segLen_eq_F_bad X1 K le_rfl, sum_segLen_eq_F_bad X0 K hK0]
    have hmono : F_bad X0 ≤ F_bad X1 := F_bad_mono (Nat.mul_le_mul_left (19 * v) hab)
    unfold badNum
    rw [Nat.cast_sub hmono]

/-! ### 6. Window-list construction matching `safeSumLoop` (both `+u` and `-u`) -/

private noncomputable def winListLoop (c : ℝ) (q m L_sc R_sc : ℕ) : ℕ → ℕ → List (ℝ × ℝ)
  | _, 0 => []
  | k, fuel + 1 =>
    let den : ℝ := ((19 * q * m * (m + 13) * D_GRID : ℕ) : ℝ)
    let lo_sc := (19 * k + q) * (m + 13) * D_GRID
    let hi_sc := (19 * (k + 1) - q) * m * D_GRID
    if Nat.ble R_sc lo_sc then []
    else if Nat.ble hi_sc lo_sc then []
    else
      let a := if Nat.ble lo_sc L_sc then L_sc else lo_sc
      let b := if Nat.ble hi_sc R_sc then hi_sc else R_sc
      if Nat.blt a b then
        (c + (a : ℝ) / den, c + (b : ℝ) / den) :: winListLoop c q m L_sc R_sc (k + 1) fuel
      else
        winListLoop c q m L_sc R_sc (k + 1) fuel

private lemma winListLoop_props (c : ℝ) (c_p q m L_sc R_sc : ℕ)
    (hc : c = (c_p : ℝ) / (q : ℝ)) (hq1 : 1 ≤ q) (hq5 : q ≤ 5) (hm : 0 < m)
    (_hLR : L_sc ≤ R_sc) :
    ∀ (fuel k : ℕ) (cur : ℕ), L_sc ≤ cur → cur ≤ R_sc →
      (∀ k', k ≤ k' → cur ≤ (19 * k' + q) * (m + 13) * D_GRID ∨ cur = L_sc) →
      let den : ℝ := ((19 * q * m * (m + 13) * D_GRID : ℕ) : ℝ)
      SortedIn (c + (cur : ℝ) / den) (c + (R_sc : ℝ) / den) (winListLoop c q m L_sc R_sc k fuel) ∧
      ((winListLoop c q m L_sc R_sc k fuel).map fun p => p.2 - p.1).sum =
        ((safeSumLoop q m L_sc R_sc k fuel : ℕ) : ℝ) / den ∧
      (∀ p ∈ winListLoop c q m L_sc R_sc k fuel, ∀ t : ℝ, p.1 < t → t < p.2 →
        ∀ j < 14,
          (1 / 19 : ℝ) ≤ dist ((t * ((m + j : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ∧
          (1 / 19 : ℝ) ≤ dist (((2 * c - t) * ((m + j : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0) := by
  intro fuel
  have hden_pos : (0 : ℝ) < ((19 * q * m * (m + 13) * D_GRID : ℕ) : ℝ) := by
    have : 0 < 19 * q * m * (m + 13) * D_GRID := by
      have hD : 0 < D_GRID := by decide
      positivity
    exact Nat.cast_pos.mpr this
  induction fuel with
  | zero =>
    intro k cur _ hcurR _
    refine ⟨?_, ?_, ?_⟩
    · simp only [winListLoop, SortedIn]
      have : (cur : ℝ) ≤ (R_sc : ℝ) := by exact_mod_cast hcurR
      have := div_le_div_of_nonneg_right this (le_of_lt hden_pos)
      linarith
    · simp [winListLoop, safeSumLoop]
    · intro p hp; simp [winListLoop] at hp
  | succ f ih =>
    intro k cur hLcur hcurR hcur_bound
    set den : ℝ := ((19 * q * m * (m + 13) * D_GRID : ℕ) : ℝ)
    set lo_sc : ℕ := (19 * k + q) * (m + 13) * D_GRID
    set hi_sc : ℕ := (19 * (k + 1) - q) * m * D_GRID
    simp only [winListLoop, safeSumLoop]
    by_cases h1 : R_sc ≤ lo_sc
    · rw [Nat.ble_eq.mpr h1]; simp only [↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · simp only [SortedIn]
        have : (cur : ℝ) ≤ (R_sc : ℝ) := by exact_mod_cast hcurR
        have := div_le_div_of_nonneg_right this (le_of_lt hden_pos)
        linarith
      · simp
      · intro p hp; simp at hp
    · have h1f : Nat.ble R_sc lo_sc = false := by
        cases hv : Nat.ble R_sc lo_sc
        · rfl
        · exact absurd (Nat.ble_eq.mp hv) h1
      rw [h1f]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : hi_sc ≤ lo_sc
      · rw [Nat.ble_eq.mpr h2]; simp only [↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · simp only [SortedIn]
          have : (cur : ℝ) ≤ (R_sc : ℝ) := by exact_mod_cast hcurR
          have := div_le_div_of_nonneg_right this (le_of_lt hden_pos)
          linarith
        · simp
        · intro p hp; simp at hp
      · have h2f : Nat.ble hi_sc lo_sc = false := by
          cases hv : Nat.ble hi_sc lo_sc
          · rfl
          · exact absurd (Nat.ble_eq.mp hv) h2
        rw [h2f]; simp only [Bool.false_eq_true, ↓reduceIte]
        set a : ℕ := if Nat.ble lo_sc L_sc then L_sc else lo_sc
        set b : ℕ := if Nat.ble hi_sc R_sc then hi_sc else R_sc
        have ha_eq : a = max lo_sc L_sc := by
          simp only [a]
          by_cases h : lo_sc ≤ L_sc
          · rw [Nat.ble_eq.mpr h, if_pos rfl, max_eq_right h]
          · have hf : Nat.ble lo_sc L_sc = false := by
              cases hv : Nat.ble lo_sc L_sc
              · rfl
              · exact absurd (Nat.ble_eq.mp hv) h
            rw [hf, if_neg Bool.false_ne_true, max_eq_left (Nat.le_of_not_le h)]
        have hb_eq : b = min hi_sc R_sc := by
          simp only [b]
          by_cases h : hi_sc ≤ R_sc
          · rw [Nat.ble_eq.mpr h, if_pos rfl, min_eq_left h]
          · have hf : Nat.ble hi_sc R_sc = false := by
              cases hv : Nat.ble hi_sc R_sc
              · rfl
              · exact absurd (Nat.ble_eq.mp hv) h
            rw [hf, if_neg Bool.false_ne_true, min_eq_right (Nat.le_of_not_le h)]
        have hcur_le_a : cur ≤ a := by
          rw [ha_eq]
          rcases hcur_bound k le_rfl with hle | heq
          · exact le_trans hle (le_max_left _ _)
          · rw [heq]; exact le_max_right _ _
        have hnext_lo : ∀ k', k + 1 ≤ k' → hi_sc ≤ (19 * k' + q) * (m + 13) * D_GRID := by
          intro k' hk'
          have hsub : 19 * (k + 1) - q ≤ 19 * k' + q := by omega
          have hmle : m ≤ m + 13 := by omega
          exact Nat.mul_le_mul_right D_GRID (Nat.mul_le_mul hsub hmle)
        by_cases hab : a < b
        · rw [Nat.blt_eq.mpr hab]; simp only [↓reduceIte]
          have hb_le_R : b ≤ R_sc := by rw [hb_eq]; exact min_le_right _ _
          have hL_le_b : L_sc ≤ b := by omega
          have hb_bound : ∀ k', k + 1 ≤ k' → b ≤ (19 * k' + q) * (m + 13) * D_GRID ∨ b = L_sc := by
            intro k' hk'
            left; rw [hb_eq]; exact le_trans (min_le_left _ _) (hnext_lo k' hk')
          obtain ⟨hsort_tl, hsum_tl, hsafe_tl⟩ := ih (k + 1) b hL_le_b hb_le_R hb_bound
          refine ⟨?_, ?_, ?_⟩
          · refine ⟨?_, ?_, hsort_tl⟩
            · have h1 : (cur : ℝ) ≤ (a : ℝ) := by exact_mod_cast hcur_le_a
              have := div_le_div_of_nonneg_right h1 (le_of_lt hden_pos); linarith
            · have h2 : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast (le_of_lt hab)
              have := div_le_div_of_nonneg_right h2 (le_of_lt hden_pos); linarith
          · simp only [List.map_cons, List.sum_cons, hsum_tl]
            have hba : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub (le_of_lt hab)
            rw [Nat.cast_add, hba]; ring
          · intro p hp t ht1 ht2 j hj
            rcases List.mem_cons.mp hp with rfl | hp_tl
            · set u : ℝ := t - c
              have hu_lo : ((19 * k + q : ℕ) : ℝ) / ((19 * q * m : ℕ) : ℝ) < u := by
                have hlo_le_a : lo_sc ≤ a := by rw [ha_eq]; exact le_max_left _ _
                have h1R : (lo_sc : ℝ) / den < u := by
                  have : (lo_sc : ℝ) / den ≤ (a : ℝ) / den :=
                    div_le_div_of_nonneg_right (by exact_mod_cast hlo_le_a) (le_of_lt hden_pos)
                  linarith
                have heq : ((19 * k + q : ℕ) : ℝ) / ((19 * q * m : ℕ) : ℝ) = (lo_sc : ℝ) / den := by
                  simp only [lo_sc, den]; push_cast
                  have h1 : (0 : ℝ) < (m + 13 : ℝ) := by positivity
                  have h2 : (0 : ℝ) < (D_GRID : ℝ) := by norm_num [D_GRID]
                  have h3 : (0 : ℝ) < 19 * (q : ℝ) * (m : ℝ) := by positivity
                  field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt h3]
                linarith
              have hu_hi : u < ((19 * (k + 1) - q : ℕ) : ℝ) / ((19 * q * (m + 13) : ℕ) : ℝ) := by
                have hb_le_hi : b ≤ hi_sc := by rw [hb_eq]; exact min_le_left _ _
                have h2R : u < (hi_sc : ℝ) / den := by
                  have : (b : ℝ) / den ≤ (hi_sc : ℝ) / den :=
                    div_le_div_of_nonneg_right (by exact_mod_cast hb_le_hi) (le_of_lt hden_pos)
                  linarith
                have heq : ((19 * (k + 1) - q : ℕ) : ℝ) / ((19 * q * (m + 13) : ℕ) : ℝ) = (hi_sc : ℝ) / den := by
                  simp only [hi_sc, den]; push_cast
                  have h1 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
                  have h2 : (0 : ℝ) < (D_GRID : ℝ) := by norm_num [D_GRID]
                  have h3 : (0 : ℝ) < 19 * (q : ℝ) * ((m : ℝ) + 13) := by positivity
                  field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt h3]
                linarith
              constructor
              · have htu : t = (c_p : ℝ) / (q : ℝ) + u := by rw [← hc]; ring
                rw [htu]
                exact window_safe_plus c_p q m k j hq1 hq5 hm hj u hu_lo hu_hi
              · have htu : 2 * c - t = (c_p : ℝ) / (q : ℝ) - u := by rw [← hc]; ring
                rw [htu]
                exact window_safe_minus c_p q m k j hq1 hq5 hm hj u hu_lo hu_hi
            · exact hsafe_tl p hp_tl t ht1 ht2 j hj
        · have habf : Nat.blt a b = false := by
            cases hv : Nat.blt a b
            · rfl
            · exact absurd (Nat.blt_eq.mp hv) hab
          rw [habf]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hba0 : b - a = 0 := by omega
          have hcur_bound' : ∀ k', k + 1 ≤ k' → cur ≤ (19 * k' + q) * (m + 13) * D_GRID ∨ cur = L_sc :=
            fun k' hk' => hcur_bound k' (by omega)
          obtain ⟨hsort_tl, hsum_tl, hsafe_tl⟩ := ih (k + 1) cur hLcur hcurR hcur_bound'
          refine ⟨hsort_tl, ?_, hsafe_tl⟩
          rw [hba0, zero_add]; exact hsum_tl

private def reflectList (c : ℝ) (S : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  (S.map fun p => (2 * c - p.2, 2 * c - p.1)).reverse

private lemma sortedIn_reflect {c A B : ℝ} {S : List (ℝ × ℝ)}
    (h : SortedIn A B S) : SortedIn (2 * c - B) (2 * c - A) (reflectList c S) := by
  induction S generalizing A with
  | nil =>
    simp only [reflectList, List.map_nil, List.reverse_nil, SortedIn] at h ⊢
    linarith
  | cons p tl ih =>
    rcases p with ⟨x, y⟩
    simp only [reflectList, List.map_cons, List.reverse_cons]
    have htl := ih h.2.2
    have h1 : SortedIn (2 * c - y) (2 * c - A) [(2 * c - y, 2 * c - x)] := by
      simp only [SortedIn]; exact ⟨le_rfl, by linarith [h.2.1], by linarith [h.1]⟩
    exact sortedIn_append htl h1

private lemma sum_reflect (c : ℝ) (S : List (ℝ × ℝ)) :
    ((reflectList c S).map fun p => p.2 - p.1).sum = (S.map fun p => p.2 - p.1).sum := by
  induction S with
  | nil => simp [reflectList]
  | cons p tl ih =>
    rcases p with ⟨x, y⟩
    simp only [reflectList, List.map_cons, List.reverse_cons, List.map_append, List.sum_append,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have htl : (((tl.map fun p => (2 * c - p.2, 2 * c - p.1)).reverse).map fun p => p.2 - p.1).sum =
        (tl.map fun p => p.2 - p.1).sum := ih
    rw [htl]; ring

private lemma checkMenuAllM_sound (e : MenuEntry) :
    ∀ (fuel m0 m : ℕ), checkMenuAllM e m0 fuel = true → m0 ≤ m → m < m0 + fuel → checkMenuAtM e m = true
  | 0, _, _, _, _, h => by omega
  | f + 1, m0, m, h, h1, h2 => by
    simp only [checkMenuAllM, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact checkMenuAllM_sound e f (m0 + 1) m h.2 (by omega) (by omega)

private lemma checkMenuList_sound :
    ∀ (L : List MenuEntry) (i : ℕ), checkMenuList L = true → i < L.length →
      ∀ e, L[i]? = some e → checkMenuEntry e = true
  | [], _, _, hi, _, _ => by simp at hi
  | x :: tl, 0, h, _, e, he => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at he
    subst he
    simp only [checkMenuList, Bool.and_eq_true] at h
    exact h.1
  | x :: tl, i + 1, h, hi, e, he => by
    simp only [List.getElem?_cons_succ] at he
    simp only [checkMenuList, Bool.and_eq_true] at h
    exact checkMenuList_sound tl i h.2 (by simp at hi; omega) e he

private lemma menu_item_block_cover (idx m : ℕ) (hidx : idx < menuList.length)
    (hm1 : 61 ≤ m) (hm2 : m ≤ 1017) :
    let (_, _, _, _, _, aN, bN, M_num) := menuGet idx
    aN < bN ∧ 0 < M_num ∧
    ∃ S : List (ℝ × ℝ),
      SortedIn ((aN : ℝ) / (D_AB : ℝ)) ((bN : ℝ) / (D_AB : ℝ)) S ∧
      (M_num : ℝ) / (D_MU : ℝ) ≤ (S.map fun p => p.2 - p.1).sum ∧
      (∀ p ∈ S, ∀ t : ℝ, p.1 < t → t < p.2 →
        ∀ j < 14, (1 / 19 : ℝ) ≤ dist ((t * ((m + j : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0) := by
  have hget : ∃ e, menuList[idx]? = some e := Option.isSome_iff_exists.mp (by
    rw [List.getElem?_eq_getElem hidx]; rfl)
  obtain ⟨e, he⟩ := hget
  have hchk : checkMenuEntry e = true := checkMenuList_sound menuList idx h_menu_ok hidx e he
  have hmg : menuGet idx = e := by simp only [menuGet, he]
  rw [hmg]
  rcases e with ⟨is_sym, c_p, q, l_abs, r_abs, aN, bN, M_num⟩
  simp only [checkMenuEntry, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hq1, hq5⟩, hMpos⟩, hlr⟩, hab⟩, hsym_eq⟩, hallm⟩ := hchk
  refine ⟨hab, hMpos, ?_⟩
  have hAtM : checkMenuAtM (is_sym, c_p, q, l_abs, r_abs, aN, bN, M_num) m = true :=
    checkMenuAllM_sound _ 957 61 m hallm hm1 (by omega)
  simp only [checkMenuAtM, Nat.ble_eq] at hAtM
  set c : ℝ := (c_p : ℝ) / (q : ℝ)
  set L_sc : ℕ := 19 * q * m * (m + 13) * l_abs
  set R_sc : ℕ := 19 * q * m * (m + 13) * r_abs
  set den : ℝ := ((19 * q * m * (m + 13) * D_GRID : ℕ) : ℝ)
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDab_pos : (0 : ℝ) < (D_AB : ℝ) := by norm_num [D_AB]
  have hDgr_pos : (0 : ℝ) < (D_GRID : ℝ) := by norm_num [D_GRID]
  have hDmu_pos : (0 : ℝ) < (D_MU : ℝ) := by norm_num [D_MU]
  have hden_pos : (0 : ℝ) < den := by
    have : 0 < 19 * q * m * (m + 13) * D_GRID := by
      have : 0 < D_GRID := by decide
      positivity
    exact Nat.cast_pos.mpr this
  have hq_div_Dab : q * (D_AB / q) = D_AB := by
    rcases (show q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  have hDg_div_Dab : D_GRID * (D_AB / D_GRID) = D_AB := by decide
  have hL_eq : (L_sc : ℝ) / den = (l_abs : ℝ) / (D_GRID : ℝ) := by
    simp only [L_sc, den]; push_cast
    have h1 : (0 : ℝ) < 19 * (q : ℝ) * (m : ℝ) * ((m : ℝ) + 13) := by positivity
    field_simp [ne_of_gt h1, ne_of_gt hDgr_pos]
  have hR_eq : (R_sc : ℝ) / den = (r_abs : ℝ) / (D_GRID : ℝ) := by
    simp only [R_sc, den]; push_cast
    have h1 : (0 : ℝ) < 19 * (q : ℝ) * (m : ℝ) * ((m : ℝ) + 13) := by positivity
    field_simp [ne_of_gt h1, ne_of_gt hDgr_pos]
  have hLR : L_sc ≤ R_sc := Nat.mul_le_mul_left _ (le_of_lt hlr)
  obtain ⟨hsort_p, hsum_p, hsafe_p⟩ := winListLoop_props c c_p q m L_sc R_sc rfl hq1 hq5 (by omega) hLR
    400 (kStart q m l_abs) L_sc le_rfl hLR (fun _ _ => Or.inr rfl)
  set S_plus := winListLoop c q m L_sc R_sc (kStart q m l_abs) 400
  by_cases hsym : is_sym = 1
  · subst hsym
    simp only [Nat.beq_refl, ↓reduceIte, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hsym_eq hAtM
    obtain ⟨⟨⟨hl0, hrle⟩, haN_eq⟩, hbN_eq⟩ := hsym_eq
    have hL0 : L_sc = 0 := by simp [L_sc, hl0]
    have haR : (aN : ℝ) / (D_AB : ℝ) = c - (R_sc : ℝ) / den := by
      rw [hR_eq, haN_eq, Nat.cast_sub hrle]; push_cast
      have h1 : ((D_AB / q : ℕ) : ℝ) = (D_AB : ℝ) / (q : ℝ) := by
        have : (q : ℝ) * ((D_AB / q : ℕ) : ℝ) = (D_AB : ℝ) := by exact_mod_cast hq_div_Dab
        field_simp [ne_of_gt hqpos]; linarith
      have h2 : ((D_AB / D_GRID : ℕ) : ℝ) = (D_AB : ℝ) / (D_GRID : ℝ) := by
        have : (D_GRID : ℝ) * ((D_AB / D_GRID : ℕ) : ℝ) = (D_AB : ℝ) := by exact_mod_cast hDg_div_Dab
        field_simp [ne_of_gt hDgr_pos]; linarith
      rw [h1, h2]; simp only [c]; field_simp [ne_of_gt hDab_pos, ne_of_gt hqpos, ne_of_gt hDgr_pos]
    have hbR : (bN : ℝ) / (D_AB : ℝ) = c + (R_sc : ℝ) / den := by
      rw [hR_eq, hbN_eq]; push_cast
      have h1 : ((D_AB / q : ℕ) : ℝ) = (D_AB : ℝ) / (q : ℝ) := by
        have : (q : ℝ) * ((D_AB / q : ℕ) : ℝ) = (D_AB : ℝ) := by exact_mod_cast hq_div_Dab
        field_simp [ne_of_gt hqpos]; linarith
      have h2 : ((D_AB / D_GRID : ℕ) : ℝ) = (D_AB : ℝ) / (D_GRID : ℝ) := by
        have : (D_GRID : ℝ) * ((D_AB / D_GRID : ℕ) : ℝ) = (D_AB : ℝ) := by exact_mod_cast hDg_div_Dab
        field_simp [ne_of_gt hDgr_pos]; linarith
      rw [h1, h2]; simp only [c]; field_simp [ne_of_gt hDab_pos, ne_of_gt hqpos, ne_of_gt hDgr_pos]
    refine ⟨reflectList c S_plus ++ S_plus, ?_, ?_, ?_⟩
    · have hsort_p' : SortedIn c (c + (R_sc : ℝ) / den) S_plus := by
        rw [hL0] at hsort_p; simpa only [Nat.cast_zero, zero_div, add_zero] using hsort_p
      have hsort_m : SortedIn (c - (R_sc : ℝ) / den) c (reflectList c S_plus) := by
        have := sortedIn_reflect (c := c) hsort_p'
        convert this using 1 <;> ring
      rw [haR, hbR]
      exact sortedIn_append hsort_m hsort_p'
    · rw [List.map_append, List.sum_append, sum_reflect, hsum_p]
      have hAtMR : (M_num : ℝ) * den ≤ (D_MU : ℝ) * 2 * ((safeLenSumNat q l_abs r_abs m : ℕ) : ℝ) := by
        have hcast : (M_num * (19 * q * m * (m + 13) * D_GRID) : ℕ) ≤
            D_MU * 2 * safeLenSumNat q l_abs r_abs m :=
          le_trans hAtM (Nat.mul_le_mul_left _ (safeLenSumClosed_le_nat q l_abs r_abs m hq1 hq5))
        simp only [den]; exact_mod_cast hcast
      have hsum_eq : ((safeSumLoop q m L_sc R_sc (kStart q m l_abs) 400 : ℕ) : ℝ) =
          ((safeLenSumNat q l_abs r_abs m : ℕ) : ℝ) := rfl
      rw [hsum_eq, div_le_iff₀ hDmu_pos, ← add_div, ← two_mul, div_mul_eq_mul_div, le_div_iff₀ hden_pos]
      linarith
    · intro p hp t ht1 ht2 j hj
      rw [List.mem_append] at hp
      rcases hp with hp | hp
      · simp only [reflectList, List.mem_reverse, List.mem_map] at hp
        obtain ⟨p0, hp0, rfl⟩ := hp
        have h2c := (hsafe_p p0 hp0 (2 * c - t) (by linarith) (by linarith) j hj).2
        have heq : 2 * c - (2 * c - t) = t := by ring
        rw [heq] at h2c
        exact h2c
      · exact (hsafe_p p hp t ht1 ht2 j hj).1
  · have hsym0 : Nat.beq is_sym 1 = false := by
      cases hv : Nat.beq is_sym 1
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hv) hsym
    rw [hsym0] at hsym_eq hAtM
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.beq_eq] at hsym_eq hAtM
    obtain ⟨⟨his0, haN_eq⟩, hbN_eq⟩ := hsym_eq
    have haR : (aN : ℝ) / (D_AB : ℝ) = c + (L_sc : ℝ) / den := by
      rw [hL_eq, haN_eq]; push_cast
      have h1 : ((D_AB / q : ℕ) : ℝ) = (D_AB : ℝ) / (q : ℝ) := by
        have : (q : ℝ) * ((D_AB / q : ℕ) : ℝ) = (D_AB : ℝ) := by exact_mod_cast hq_div_Dab
        field_simp [ne_of_gt hqpos]; linarith
      have h2 : ((D_AB / D_GRID : ℕ) : ℝ) = (D_AB : ℝ) / (D_GRID : ℝ) := by
        have : (D_GRID : ℝ) * ((D_AB / D_GRID : ℕ) : ℝ) = (D_AB : ℝ) := by exact_mod_cast hDg_div_Dab
        field_simp [ne_of_gt hDgr_pos]; linarith
      rw [h1, h2]; simp only [c]; field_simp [ne_of_gt hDab_pos, ne_of_gt hqpos, ne_of_gt hDgr_pos]
    have hbR : (bN : ℝ) / (D_AB : ℝ) = c + (R_sc : ℝ) / den := by
      rw [hR_eq, hbN_eq]; push_cast
      have h1 : ((D_AB / q : ℕ) : ℝ) = (D_AB : ℝ) / (q : ℝ) := by
        have : (q : ℝ) * ((D_AB / q : ℕ) : ℝ) = (D_AB : ℝ) := by exact_mod_cast hq_div_Dab
        field_simp [ne_of_gt hqpos]; linarith
      have h2 : ((D_AB / D_GRID : ℕ) : ℝ) = (D_AB : ℝ) / (D_GRID : ℝ) := by
        have : (D_GRID : ℝ) * ((D_AB / D_GRID : ℕ) : ℝ) = (D_AB : ℝ) := by exact_mod_cast hDg_div_Dab
        field_simp [ne_of_gt hDgr_pos]; linarith
      rw [h1, h2]; simp only [c]; field_simp [ne_of_gt hDab_pos, ne_of_gt hqpos, ne_of_gt hDgr_pos]
    refine ⟨S_plus, ?_, ?_, fun p hp t ht1 ht2 j hj => (hsafe_p p hp t ht1 ht2 j hj).1⟩
    · rw [haR, hbR]; exact hsort_p
    · rw [hsum_p]
      have hAtMR : (M_num : ℝ) * den ≤ (D_MU : ℝ) * 1 * ((safeLenSumNat q l_abs r_abs m : ℕ) : ℝ) := by
        have hcast : (M_num * (19 * q * m * (m + 13) * D_GRID) : ℕ) ≤
            D_MU * 1 * safeLenSumNat q l_abs r_abs m :=
          le_trans hAtM (Nat.mul_le_mul_left _ (safeLenSumClosed_le_nat q l_abs r_abs m hq1 hq5))
        simp only [den]; exact_mod_cast hcast
      have hsum_eq : ((safeSumLoop q m L_sc R_sc (kStart q m l_abs) 400 : ℕ) : ℝ) =
          ((safeLenSumNat q l_abs r_abs m : ℕ) : ℝ) := rfl
      rw [hsum_eq, div_le_div_iff₀ hDmu_pos hden_pos]
      linarith

/-! ### 7. Leaf soundness and weighted open-cover contradiction -/

private lemma nat_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hv : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hv) h

private lemma memNat_iff (x : ℕ) (l : List ℕ) : memNat x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memNat]
  | cons y tl ih =>
    simp only [memNat, List.mem_cons]
    by_cases hxy : x = y
    · subst hxy; simp [Nat.beq_refl]
    · simp [nat_beq_false hxy, ih, hxy]

private lemma memNat_false_iff (x : ℕ) (l : List ℕ) : memNat x l = false ↔ x ∉ l := by
  rw [Bool.eq_false_iff, ne_eq, memNat_iff]

private lemma nodup_of_nodupNat (l : List ℕ) (h : nodupNat l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x tl ih =>
    simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    exact ⟨(memNat_false_iff x tl).mp h.1, ih h.2⟩

private lemma allIdxValid_sound (ws : List (ℕ × ℕ)) (h : allIdxValid ws = true) :
    ∀ p ∈ ws, p.1 < menuList.length := by
  induction ws with
  | nil => intro p hp; cases hp
  | cons x tl ih =>
    rcases x with ⟨i, W⟩
    simp only [allIdxValid, Bool.and_eq_true, Nat.blt_eq] at h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact h.1
    · exact ih h.2 p hmem

private lemma checkSmallSpeeds_sound (F excl : List ℕ) (ws : List (ℕ × ℕ)) (rem sumF_val beta_val rhs : ℕ) :
    ∀ n, checkSmallSpeeds F excl ws rem sumF_val beta_val rhs n = true →
      ∀ v, 1 ≤ v → v ≤ n → v ∉ F → v ∉ excl →
        sumF_val + rem * sumRatioUp ws v + beta_val < rhs := by
  intro n
  induction n with
  | zero => intro _ _ h1 h2; omega
  | succ k ih =>
    intro h v hv1 hvk hvF hvE
    simp only [checkSmallSpeeds, Bool.and_eq_true] at h
    by_cases hveq : v = k + 1
    · subst hveq
      have h1 := h.1
      rw [(memNat_false_iff (k + 1) F).mpr hvF, (memNat_false_iff (k + 1) excl).mpr hvE] at h1
      simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h1
      exact Nat.blt_eq.mp h1
    · exact ih h.2 v hv1 (by omega) hvF hvE

private lemma checkLeaves_sound :
    ∀ (L : List LeafEntry) (i : ℕ), checkLeaves L = true → i < L.length →
      ∀ lf, L[i]? = some lf → checkLeaf lf = true
  | [], _, _, hi, _, _ => by simp at hi
  | x :: tl, 0, h, _, lf, hlf => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hlf
    subst hlf
    simp only [checkLeaves, Bool.and_eq_true] at h
    exact h.1
  | x :: tl, i + 1, h, hi, lf, hlf => by
    simp only [List.getElem?_cons_succ] at hlf
    simp only [checkLeaves, Bool.and_eq_true] at h
    exact checkLeaves_sound tl i h.2 (by simp at hi; omega) lf hlf

private lemma exact_ratio_le_ratioUp (idx v : ℕ) (hv : 0 < v)
    (hM : 0 < (menuGet idx).2.2.2.2.2.2.2) :
    let (_, _, _, _, _, aN, bN, M_num) := menuGet idx
    ((badNum aN bN v : ℝ) / (19 * (v : ℝ) * (D_AB : ℝ))) / ((M_num : ℝ) / (D_MU : ℝ)) * (PREC : ℝ) ≤
      (ratioUp idx v : ℝ) := by
  unfold ratioUp
  rcases hmg : menuGet idx with ⟨is_sym, c_p, q, l_abs, r_abs, aN, bN, M_num⟩
  rw [hmg] at hM
  dsimp only at hM ⊢
  have hDab : (0 : ℝ) < (D_AB : ℝ) := by norm_num [D_AB]
  have hDmu : (0 : ℝ) < (D_MU : ℝ) := by norm_num [D_MU]
  have hvpos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  have hMpos : (0 : ℝ) < (M_num : ℝ) := Nat.cast_pos.mpr hM
  have hdenN : 0 < 19 * v * D_AB * M_num := by
    have : 0 < D_AB := by decide
    positivity
  have hdiv : badNum aN bN v * D_MU * PREC <
      (19 * v * D_AB * M_num) * ((badNum aN bN v * D_MU * PREC) / (19 * v * D_AB * M_num) + 1) := by
    have h1 := Nat.div_add_mod (badNum aN bN v * D_MU * PREC) (19 * v * D_AB * M_num)
    have h2 := Nat.mod_lt (badNum aN bN v * D_MU * PREC) hdenN
    have h3 : (19 * v * D_AB * M_num) * ((badNum aN bN v * D_MU * PREC) / (19 * v * D_AB * M_num) + 1) =
        (19 * v * D_AB * M_num) * ((badNum aN bN v * D_MU * PREC) / (19 * v * D_AB * M_num)) + (19 * v * D_AB * M_num) := by ring
    omega
  have hdivR : (badNum aN bN v : ℝ) * (D_MU : ℝ) * (PREC : ℝ) ≤
      (19 * (v : ℝ) * (D_AB : ℝ) * (M_num : ℝ)) *
      (((badNum aN bN v * D_MU * PREC) / (19 * v * D_AB * M_num) + 1 : ℕ) : ℝ) := by
    exact_mod_cast (le_of_lt hdiv)
  have hdenR : (0 : ℝ) < 19 * (v : ℝ) * (D_AB : ℝ) * (M_num : ℝ) := by positivity
  have hlhs : ((badNum aN bN v : ℝ) / (19 * (v : ℝ) * (D_AB : ℝ))) / ((M_num : ℝ) / (D_MU : ℝ)) * (PREC : ℝ) =
      ((badNum aN bN v : ℝ) * (D_MU : ℝ) * (PREC : ℝ)) / (19 * (v : ℝ) * (D_AB : ℝ) * (M_num : ℝ)) := by
    have hpoly : ∀ x y z w u : ℝ, y ≠ 0 → z ≠ 0 → w ≠ 0 → (x / y) / (z / w) * u = (x * w * u) / (y * z) := by
      intro x y z w u hy hz hw; field_simp [hy, hz, hw]
    exact hpoly _ _ _ _ _ (by positivity) (ne_of_gt hMpos) (ne_of_gt hDmu)
  rw [hlhs, div_le_iff₀ hdenR]
  linarith

private lemma tail_ratio_le_tailRatioUp (idx v v_min : ℕ) (hvmin : 0 < v_min) (hvv : v_min ≤ v)
    (hab : (menuGet idx).2.2.2.2.2.1 ≤ (menuGet idx).2.2.2.2.2.2.1)
    (hM : 0 < (menuGet idx).2.2.2.2.2.2.2) :
    let (_, _, _, _, _, aN, bN, M_num) := menuGet idx
    ((badNum aN bN v : ℝ) / (19 * (v : ℝ) * (D_AB : ℝ))) / ((M_num : ℝ) / (D_MU : ℝ)) * (PREC : ℝ) ≤
      (tailRatioUp idx v_min : ℝ) := by
  unfold tailRatioUp
  rcases hmg : menuGet idx with ⟨is_sym, c_p, q, l_abs, r_abs, aN, bN, M_num⟩
  rw [hmg] at hab hM
  dsimp only at hab hM ⊢
  have hv : 0 < v := by omega
  have hDab : (0 : ℝ) < (D_AB : ℝ) := by norm_num [D_AB]
  have hDmu : (0 : ℝ) < (D_MU : ℝ) := by norm_num [D_MU]
  have hvpos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  have hvminpos : (0 : ℝ) < (v_min : ℝ) := Nat.cast_pos.mpr hvmin
  have hMpos : (0 : ℝ) < (M_num : ℝ) := Nat.cast_pos.mpr hM
  have htail := badNum_tail_le aN bN v hab
  have htailR : 19 * (badNum aN bN v : ℝ) ≤ 38 * (v : ℝ) * ((bN - aN : ℕ) : ℝ) + 34 * (D_AB : ℝ) := by
    exact_mod_cast htail
  have hmono : (38 * (v : ℝ) * ((bN - aN : ℕ) : ℝ) + 34 * (D_AB : ℝ)) / (v : ℝ) ≤
      (38 * (v_min : ℝ) * ((bN - aN : ℕ) : ℝ) + 34 * (D_AB : ℝ)) / (v_min : ℝ) := by
    rw [div_le_div_iff₀ hvpos hvminpos]
    have hvvR : (v_min : ℝ) ≤ (v : ℝ) := by exact_mod_cast hvv
    have h34 : 34 * (D_AB : ℝ) * (v_min : ℝ) ≤ 34 * (D_AB : ℝ) * (v : ℝ) :=
      mul_le_mul_of_nonneg_left hvvR (by positivity)
    linarith
  have hdenN : 0 < 361 * v_min * D_AB * M_num := by
    have : 0 < D_AB := by decide
    positivity
  have hdiv : (38 * v_min * (bN - aN) + 34 * D_AB) * D_MU * PREC <
      (361 * v_min * D_AB * M_num) *
      (((38 * v_min * (bN - aN) + 34 * D_AB) * D_MU * PREC) / (361 * v_min * D_AB * M_num) + 1) := by
    have h1 := Nat.div_add_mod ((38 * v_min * (bN - aN) + 34 * D_AB) * D_MU * PREC) (361 * v_min * D_AB * M_num)
    have h2 := Nat.mod_lt ((38 * v_min * (bN - aN) + 34 * D_AB) * D_MU * PREC) hdenN
    have h3 : (361 * v_min * D_AB * M_num) * (((38 * v_min * (bN - aN) + 34 * D_AB) * D_MU * PREC) / (361 * v_min * D_AB * M_num) + 1) =
        (361 * v_min * D_AB * M_num) * (((38 * v_min * (bN - aN) + 34 * D_AB) * D_MU * PREC) / (361 * v_min * D_AB * M_num)) + (361 * v_min * D_AB * M_num) := by ring
    omega
  have hdivR : ((38 * (v_min : ℝ) * ((bN - aN : ℕ) : ℝ) + 34 * (D_AB : ℝ)) * (D_MU : ℝ) * (PREC : ℝ)) /
      (361 * (v_min : ℝ) * (D_AB : ℝ) * (M_num : ℝ)) ≤
      ((((38 * v_min * (bN - aN) + 34 * D_AB) * D_MU * PREC) / (361 * v_min * D_AB * M_num) + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hcast : (((38 * v_min * (bN - aN) + 34 * D_AB) * D_MU * PREC : ℕ) : ℝ) ≤
        ((361 * v_min * D_AB * M_num : ℕ) : ℝ) *
        ((((38 * v_min * (bN - aN) + 34 * D_AB) * D_MU * PREC) / (361 * v_min * D_AB * M_num) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (le_of_lt hdiv)
    have hL : (((38 * v_min * (bN - aN) + 34 * D_AB) * D_MU * PREC : ℕ) : ℝ) =
        (38 * (v_min : ℝ) * ((bN - aN : ℕ) : ℝ) + 34 * (D_AB : ℝ)) * (D_MU : ℝ) * (PREC : ℝ) := by push_cast; ring
    have hD : ((361 * v_min * D_AB * M_num : ℕ) : ℝ) = 361 * (v_min : ℝ) * (D_AB : ℝ) * (M_num : ℝ) := by push_cast; ring
    rw [hL, hD] at hcast
    linarith
  have hstep1 : ((badNum aN bN v : ℝ) / (19 * (v : ℝ) * (D_AB : ℝ))) / ((M_num : ℝ) / (D_MU : ℝ)) * (PREC : ℝ) ≤
      ((38 * (v_min : ℝ) * ((bN - aN : ℕ) : ℝ) + 34 * (D_AB : ℝ)) * (D_MU : ℝ) * (PREC : ℝ)) /
      (361 * (v_min : ℝ) * (D_AB : ℝ) * (M_num : ℝ)) := by
    have hrew1 : ((badNum aN bN v : ℝ) / (19 * (v : ℝ) * (D_AB : ℝ))) / ((M_num : ℝ) / (D_MU : ℝ)) * (PREC : ℝ) =
        ((19 * (badNum aN bN v : ℝ)) / (v : ℝ)) * ((D_MU : ℝ) * (PREC : ℝ) / (361 * (D_AB : ℝ) * (M_num : ℝ))) := by
      have hpoly : ∀ x v' dab m' dmu p' : ℝ, v' ≠ 0 → dab ≠ 0 → m' ≠ 0 → dmu ≠ 0 →
          (x / (19 * v' * dab)) / (m' / dmu) * p' = (19 * x / v') * (dmu * p' / (361 * dab * m')) := by
        intro x v' dab m' dmu p' hv' hdab hm' hdmu; field_simp [hv', hdab, hm', hdmu]; ring
      exact hpoly _ _ _ _ _ _ (ne_of_gt hvpos) (ne_of_gt hDab) (ne_of_gt hMpos) (ne_of_gt hDmu)
    have hrew2 : ((38 * (v_min : ℝ) * ((bN - aN : ℕ) : ℝ) + 34 * (D_AB : ℝ)) * (D_MU : ℝ) * (PREC : ℝ)) /
        (361 * (v_min : ℝ) * (D_AB : ℝ) * (M_num : ℝ)) =
        ((38 * (v_min : ℝ) * ((bN - aN : ℕ) : ℝ) + 34 * (D_AB : ℝ)) / (v_min : ℝ)) *
        ((D_MU : ℝ) * (PREC : ℝ) / (361 * (D_AB : ℝ) * (M_num : ℝ))) := by
      have hpoly : ∀ x v' dab m' dmu p' : ℝ, v' ≠ 0 → dab ≠ 0 → m' ≠ 0 →
          (x * dmu * p') / (361 * v' * dab * m') = (x / v') * (dmu * p' / (361 * dab * m')) := by
        intro x v' dab m' dmu p' hv' hdab hm'; field_simp [hv', hdab, hm']
      exact hpoly _ _ _ _ _ _ (ne_of_gt hvminpos) (ne_of_gt hDab) (ne_of_gt hMpos)
    rw [hrew1, hrew2]
    have hfac : 0 ≤ (D_MU : ℝ) * (PREC : ℝ) / (361 * (D_AB : ℝ) * (M_num : ℝ)) := by positivity
    have hle1 : (19 * (badNum aN bN v : ℝ)) / (v : ℝ) ≤
        (38 * (v : ℝ) * ((bN - aN : ℕ) : ℝ) + 34 * (D_AB : ℝ)) / (v : ℝ) :=
      div_le_div_of_nonneg_right htailR (le_of_lt hvpos)
    exact mul_le_mul_of_nonneg_right (le_trans hle1 hmono) hfac
  exact le_trans hstep1 hdivR

private lemma list_bad_cover (vs : List ℕ) (aN bN : ℕ) (hab : aN ≤ bN)
    (hpos : ∀ v ∈ vs, 0 < v) :
    ∃ L : List (ℝ × ℝ),
      (∀ v ∈ vs, ∀ t : ℝ, (aN : ℝ) / (D_AB : ℝ) ≤ t → t ≤ (bN : ℝ) / (D_AB : ℝ) →
        dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 < (1 / 19 : ℝ) →
        ∃ p ∈ L, p.1 < t ∧ t < p.2) ∧
      (L.map fun p => max (0 : ℝ) (min ((bN : ℝ) / (D_AB : ℝ)) p.2 - max ((aN : ℝ) / (D_AB : ℝ)) p.1)).sum =
        (vs.map fun v => (badNum aN bN v : ℝ) / (19 * (v : ℝ) * (D_AB : ℝ))).sum := by
  induction vs with
  | nil =>
    refine ⟨[], ?_, rfl⟩
    intro v hv; cases hv
  | cons v tl ih =>
    obtain ⟨Lv, hLv_cov, hLv_sum⟩ := speed_bad_cover aN bN v hab (hpos v List.mem_cons_self)
    obtain ⟨Ltl, hLtl_cov, hLtl_sum⟩ := ih (fun w hw => hpos w (List.mem_cons_of_mem _ hw))
    refine ⟨Lv ++ Ltl, ?_, ?_⟩
    · intro w hw t ht1 ht2 hdist
      rcases List.mem_cons.mp hw with rfl | hmem
      · obtain ⟨p, hp, h1, h2⟩ := hLv_cov t ht1 ht2 hdist
        exact ⟨p, List.mem_append_left _ hp, h1, h2⟩
      · obtain ⟨p, hp, h1, h2⟩ := hLtl_cov w hmem t ht1 ht2 hdist
        exact ⟨p, List.mem_append_right _ hp, h1, h2⟩
    · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, hLv_sum, hLtl_sum]

private lemma weighted_list_bad_bound (ws : List (ℕ × ℕ)) (hws : allIdxValid ws = true)
    (m : ℕ) (hm1 : 61 ≤ m) (hm2 : m ≤ 1017)
    (vs : List ℕ) (hvs_pos : ∀ v ∈ vs, 0 < v)
    (hnone : ∀ t : ℝ, 0 ≤ t → ∃ v ∈ List.range' m 14 ++ vs,
      dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 < 1 / 19)
    (B : ℕ → ℕ → ℕ)
    (hB : ∀ p ∈ ws, ∀ v ∈ vs,
      let (_, _, _, _, _, aN, bN, M_num) := menuGet p.1
      ((badNum aN bN v : ℝ) / (19 * (v : ℝ) * (D_AB : ℝ))) / ((M_num : ℝ) / (D_MU : ℝ)) * (PREC : ℝ) ≤
        (B p.1 v : ℝ)) :
    (sumW ws * PREC : ℕ) ≤
      (vs.map fun v => (ws.map fun p => p.2 * B p.1 v).sum).sum := by
  have hstep : ∀ p ∈ ws, PREC ≤ (vs.map fun v => B p.1 v).sum := by
    intro p hp
    have hidx := allIdxValid_sound ws hws p hp
    have hblk := menu_item_block_cover p.1 m hidx hm1 hm2
    rcases hmg : menuGet p.1 with ⟨is_sym, c_p, q, l_abs, r_abs, aN, bN, M_num⟩
    rw [hmg] at hblk
    obtain ⟨hab, hMpos, S, hS_sort, hS_sum, hS_safe⟩ := hblk
    obtain ⟨L, hL_cov, hL_sum⟩ := list_bad_cover vs aN bN (le_of_lt hab) hvs_pos
    have hcovS : ∀ seg ∈ S, ∀ t : ℝ, seg.1 < t → t < seg.2 →
        ∃ q ∈ L, q.1 < t ∧ t < q.2 := by
      intro seg hseg t ht1 ht2
      have hseg_b := sortedIn_mem_bounds hS_sort seg hseg
      have ht_lo : (aN : ℝ) / (D_AB : ℝ) ≤ t := le_trans hseg_b.1 (le_of_lt ht1)
      have ht_hi : t ≤ (bN : ℝ) / (D_AB : ℝ) := le_trans (le_of_lt ht2) hseg_b.2
      have ht0 : 0 ≤ t := le_trans (div_nonneg (Nat.cast_nonneg aN) (by norm_num [D_AB])) ht_lo
      obtain ⟨v, hv_mem, hv_bad⟩ := hnone t ht0
      rw [List.mem_append] at hv_mem
      rcases hv_mem with hv_blk | hv_free
      · rw [List.mem_range'] at hv_blk
        obtain ⟨j, hj, rfl⟩ := hv_blk
        have hsafe := hS_safe seg hseg t ht1 ht2 j hj
        have hmul : m + 1 * j = m + j := by omega
        rw [hmul] at hv_bad
        linarith
      · exact hL_cov v hv_free t ht_lo ht_hi hv_bad
    have hdisj := open_cover_disjoint_subintervals S hS_sort L hcovS
    rw [hL_sum] at hdisj
    have hMposR : (0 : ℝ) < (M_num : ℝ) / (D_MU : ℝ) := div_pos (Nat.cast_pos.mpr hMpos) (by norm_num [D_MU])
    have hPREC : (0 : ℝ) < (PREC : ℝ) := by norm_num [PREC]
    have h1 : (M_num : ℝ) / (D_MU : ℝ) ≤
        (vs.map fun v => (badNum aN bN v : ℝ) / (19 * (v : ℝ) * (D_AB : ℝ))).sum :=
      le_trans hS_sum hdisj
    have h2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (le_of_lt hMposR)) (le_of_lt hPREC)
    rw [div_self (ne_of_gt hMposR), one_mul] at h2
    have hsum_scale : ∀ (l : List ℕ) (f : ℕ → ℝ) (c : ℝ),
        (l.map f).sum * c = (l.map fun v => f v * c).sum := by
      intro l f c
      induction l with
      | nil => simp
      | cons x tl ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]
    have hsum_div : ∀ (l : List ℕ) (f : ℕ → ℝ) (c : ℝ),
        (l.map f).sum / c = (l.map fun v => f v / c).sum := by
      intro l f c
      induction l with
      | nil => simp
      | cons x tl ih => simp only [List.map_cons, List.sum_cons, add_div, ih]
    rw [hsum_div, hsum_scale] at h2
    have hsum_le : (vs.map fun v =>
        ((badNum aN bN v : ℝ) / (19 * (v : ℝ) * (D_AB : ℝ))) / ((M_num : ℝ) / (D_MU : ℝ)) * (PREC : ℝ)).sum ≤
        (vs.map fun v => (B p.1 v : ℝ)).sum := by
      have hgen : ∀ (l : List ℕ) (f g : ℕ → ℝ), (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
        intro l f g hfg
        induction l with
        | nil => simp
        | cons x tl ih =>
          simp only [List.map_cons, List.sum_cons]
          linarith [hfg x List.mem_cons_self, ih (fun y hy => hfg y (List.mem_cons_of_mem _ hy))]
      apply hgen
      intro v hv
      have := hB p hp v hv
      rw [hmg] at this
      exact this
    have hcast_sum : ∀ (l : List ℕ) (f : ℕ → ℕ), (l.map fun v => (f v : ℝ)).sum = ((l.map f).sum : ℝ) := by
      intro l f
      induction l with
      | nil => simp
      | cons x tl ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
    rw [hcast_sum] at hsum_le
    have hR : (PREC : ℝ) ≤ ((vs.map fun v => B p.1 v).sum : ℝ) := le_trans h2 hsum_le
    exact_mod_cast hR
  have hswap : ∀ (ws' : List (ℕ × ℕ)) (vs' : List ℕ),
      (ws'.map fun p => p.2 * (vs'.map fun v => B p.1 v).sum).sum =
      (vs'.map fun v => (ws'.map fun p => p.2 * B p.1 v).sum).sum := by
    intro ws' vs'
    induction vs' with
    | nil =>
      induction ws' with
      | nil => simp
      | cons p tl ih => simp
    | cons v tl ih =>
      simp only [List.map_cons, List.sum_cons, ← ih]
      clear ih
      induction ws' with
      | nil => simp
      | cons p wtl ihw =>
        simp only [List.map_cons, List.sum_cons, Nat.mul_add] at ihw ⊢
        omega
  rw [← hswap ws vs]
  clear hws hB hnone hvs_pos hswap
  induction ws with
  | nil => simp [sumW]
  | cons p tl ih =>
    rcases p with ⟨i, W⟩
    simp only [sumW, List.map_cons, List.sum_cons]
    have hp := hstep (i, W) List.mem_cons_self
    have htl := ih (fun q hq => hstep q (List.mem_cons_of_mem _ hq))
    nlinarith

private lemma sumRatioUp_eq (ws : List (ℕ × ℕ)) (v : ℕ) :
    sumRatioUp ws v = (ws.map fun p => p.2 * ratioUp p.1 v).sum := by
  induction ws with
  | nil => rfl
  | cons p tl ih => rcases p with ⟨i, W⟩; simp [sumRatioUp, ih]

private lemma sumTailRatioUp_eq (ws : List (ℕ × ℕ)) (v_min : ℕ) :
    sumTailRatioUp ws v_min = (ws.map fun p => p.2 * tailRatioUp p.1 v_min).sum := by
  induction ws with
  | nil => rfl
  | cons p tl ih => rcases p with ⟨i, W⟩; simp [sumTailRatioUp, ih]

private lemma sumF_eq (ws : List (ℕ × ℕ)) (F : List ℕ) :
    sumF ws F = (F.map fun f => (ws.map fun p => p.2 * ratioUp p.1 f).sum).sum := by
  induction F with
  | nil => rfl
  | cons f tl ih => simp [sumF, sumRatioUp_eq, ih]

private lemma filter_three_len (F : List ℕ) (hnd : F.Nodup) (hlen : F.length ≤ 3)
    (a b c : ℕ) (hF : ∀ f ∈ F, f ∈ ([a, b, c] : List ℕ)) :
    (([a, b, c] : List ℕ).filter (fun x => !memNat x F)).length ≤ 3 - F.length := by
  have hmem_bool : ∀ x : ℕ, (!memNat x F) = false ↔ x ∈ F := by
    intro x; cases h : memNat x F <;> simp [← memNat_iff, h]
  have hmem_true : ∀ x : ℕ, (!memNat x F) = true ↔ x ∉ F := by
    intro x; rw [Bool.not_eq_true', memNat_false_iff]
  match F with
  | [] => simp [memNat]
  | [f1] =>
    have hf1 : f1 = a ∨ f1 = b ∨ f1 = c := by simpa using hF f1 List.mem_cons_self
    simp only [List.filter_cons, List.filter_nil, List.length_cons, List.length_nil]
    rcases hf1 with rfl | rfl | rfl
    · rw [(hmem_bool f1).mpr List.mem_cons_self]
      cases h1 : !memNat b [f1] <;> cases h2 : !memNat c [f1] <;> simp
    · rw [(hmem_bool f1).mpr List.mem_cons_self]
      cases h1 : !memNat a [f1] <;> cases h2 : !memNat c [f1] <;> simp
    · rw [(hmem_bool f1).mpr List.mem_cons_self]
      cases h1 : !memNat a [f1] <;> cases h2 : !memNat b [f1] <;> simp
  | [f1, f2] =>
    have hne : f1 ≠ f2 := by
      rw [List.nodup_cons] at hnd
      intro heq; exact hnd.1 (by simp [heq])
    have hf1 : f1 = a ∨ f1 = b ∨ f1 = c := by simpa using hF f1 List.mem_cons_self
    have hf2 : f2 = a ∨ f2 = b ∨ f2 = c := by simpa using hF f2 (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [List.filter_cons, List.filter_nil, List.length_cons, List.length_nil]
    rcases hf1 with rfl | rfl | rfl <;> rcases hf2 with h2 | h2 | h2
    · exact absurd h2.symm hne
    · subst h2
      rw [(hmem_bool f1).mpr (by simp), (hmem_bool f2).mpr (by simp)]
      cases h3 : !memNat c [f1, f2] <;> simp
    · subst h2
      rw [(hmem_bool f1).mpr (by simp), (hmem_bool f2).mpr (by simp)]
      cases h3 : !memNat b [f1, f2] <;> simp
    · subst h2
      rw [(hmem_bool f1).mpr (by simp), (hmem_bool f2).mpr (by simp)]
      cases h3 : !memNat c [f1, f2] <;> simp
    · exact absurd h2.symm hne
    · subst h2
      rw [(hmem_bool f1).mpr (by simp), (hmem_bool f2).mpr (by simp)]
      cases h3 : !memNat a [f1, f2] <;> simp
    · subst h2
      rw [(hmem_bool f1).mpr (by simp), (hmem_bool f2).mpr (by simp)]
      cases h3 : !memNat b [f1, f2] <;> simp
    · subst h2
      rw [(hmem_bool f1).mpr (by simp), (hmem_bool f2).mpr (by simp)]
      cases h3 : !memNat a [f1, f2] <;> simp
    · exact absurd h2.symm hne
  | [f1, f2, f3] =>
    rw [List.nodup_cons, List.nodup_cons] at hnd
    have h12 : f1 ≠ f2 := fun h => hnd.1 (by simp [h])
    have h13 : f1 ≠ f3 := fun h => hnd.1 (by simp [h])
    have h23 : f2 ≠ f3 := fun h => hnd.2.1 (by simp [h])
    have hf1 : f1 = a ∨ f1 = b ∨ f1 = c := by simpa using hF f1 (by simp)
    have hf2 : f2 = a ∨ f2 = b ∨ f2 = c := by simpa using hF f2 (by simp)
    have hf3 : f3 = a ∨ f3 = b ∨ f3 = c := by simpa using hF f3 (by simp)
    have ha : a ∈ [f1, f2, f3] := by rcases hf1 with rfl | rfl | rfl <;> rcases hf2 with h2 | h2 | h2 <;> rcases hf3 with h3 | h3 | h3 <;> simp_all
    have hb : b ∈ [f1, f2, f3] := by rcases hf1 with rfl | rfl | rfl <;> rcases hf2 with h2 | h2 | h2 <;> rcases hf3 with h3 | h3 | h3 <;> simp_all
    have hc : c ∈ [f1, f2, f3] := by rcases hf1 with rfl | rfl | rfl <;> rcases hf2 with h2 | h2 | h2 <;> rcases hf3 with h3 | h3 | h3 <;> simp_all
    simp only [List.filter_cons, List.filter_nil, (hmem_bool a).mpr ha, (hmem_bool b).mpr hb, (hmem_bool c).mpr hc]
    simp
  | _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at hlen; omega

private def leafGet (i : ℕ) : LeafEntry :=
  match leaves[i]? with
  | some lf => lf
  | none => ([], [], [])

private lemma solve_leaf_idx (idx : ℕ) (hidx : idx < leaves.length)
    (m a b c d : ℕ) (hm1 : 61 ≤ m) (hm2 : m ≤ 1017)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 1024 ≤ d)
    (hF : ∀ f ∈ (leafGet idx).1, f ∈ ([a, b, c] : List ℕ))
    (hE : ∀ e ∈ (leafGet idx).2.1, e ∉ ([a, b, c] : List ℕ)) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' m 14 ++ [a, b, c, d],
      (1 / 19 : ℝ) ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 := by
  have hget : ∃ lf, leaves[idx]? = some lf := Option.isSome_iff_exists.mp (by
    rw [List.getElem?_eq_getElem hidx]; rfl)
  obtain ⟨lf, hlf⟩ := hget
  have hchk : checkLeaf lf = true := checkLeaves_sound leaves idx h_leaves_ok hidx lf hlf
  have hlg : leafGet idx = lf := by simp only [leafGet, hlf]
  rw [hlg] at hF hE
  rcases lf with ⟨F, excl, ws⟩
  dsimp only at hF hE
  simp only [checkLeaf, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨⟨⟨⟨hnd_b, hlen⟩, hws_ok⟩, htail_lt⟩, hsmall_b⟩ := hchk
  have hnd : F.Nodup := nodup_of_nodupNat F hnd_b
  by_contra hcontra
  push Not at hcontra
  set R : List ℕ := ([a, b, c] : List ℕ).filter (fun x => !memNat x F)
  have hR_len : R.length ≤ 3 - F.length := filter_three_len F hnd hlen a b c hF
  set vs : List ℕ := F ++ R ++ [d]
  have hvs_pos : ∀ v ∈ vs, 0 < v := by
    intro v hv
    simp only [vs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with (hv | hv) | rfl
    · have hm := hF v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> omega
    · have hm := (List.mem_filter.mp hv).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> omega
    · omega
  have hnone : ∀ t : ℝ, 0 ≤ t → ∃ v ∈ List.range' m 14 ++ vs,
      dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 < 1 / 19 := by
    intro t ht
    obtain ⟨v, hv_mem, hv_bad⟩ := hcontra t ht
    rw [List.mem_append] at hv_mem
    rcases hv_mem with hv_blk | hv_free
    · exact ⟨v, List.mem_append_left _ hv_blk, hv_bad⟩
    · refine ⟨v, List.mem_append_right _ ?_, hv_bad⟩
      simp only [vs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_free
      rcases hv_free with rfl | rfl | rfl | rfl
      · by_cases hmem : v ∈ F
        · exact Or.inl (Or.inl hmem)
        · exact Or.inl (Or.inr (List.mem_filter.mpr ⟨by simp, by rw [Bool.not_eq_true', memNat_false_iff]; exact hmem⟩))
      · by_cases hmem : v ∈ F
        · exact Or.inl (Or.inl hmem)
        · exact Or.inl (Or.inr (List.mem_filter.mpr ⟨by simp, by rw [Bool.not_eq_true', memNat_false_iff]; exact hmem⟩))
      · by_cases hmem : v ∈ F
        · exact Or.inl (Or.inl hmem)
        · exact Or.inl (Or.inr (List.mem_filter.mpr ⟨by simp, by rw [Bool.not_eq_true', memNat_false_iff]; exact hmem⟩))
      · exact Or.inr rfl
  -- Define per-speed upper-bound function B(i, v):
  --   if v ≥ 1024 then tailRatioUp i 1024
  --   else if v > Vmax then tailRatioUp i (Vmax + 1)
  --   else ratioUp i v
  let B : ℕ → ℕ → ℕ := fun i v =>
    if 1024 ≤ v then tailRatioUp i 1024
    else if Vmax < v then tailRatioUp i (Vmax + 1)
    else ratioUp i v
  have hB : ∀ p ∈ ws, ∀ v ∈ vs,
      let (_, _, _, _, _, aN, bN, M_num) := menuGet p.1
      ((badNum aN bN v : ℝ) / (19 * (v : ℝ) * (D_AB : ℝ))) / ((M_num : ℝ) / (D_MU : ℝ)) * (PREC : ℝ) ≤
        (B p.1 v : ℝ) := by
    intro p hp v hv
    have hidx_p := allIdxValid_sound ws hws_ok p hp
    have hblk := menu_item_block_cover p.1 m hidx_p hm1 hm2
    rcases hmg : menuGet p.1 with ⟨is_sym, c_p, q, l_abs, r_abs, aN, bN, M_num⟩
    rw [hmg] at hblk
    obtain ⟨hab, hMpos, _⟩ := hblk
    have hab' : (menuGet p.1).2.2.2.2.2.1 ≤ (menuGet p.1).2.2.2.2.2.2.1 := by rw [hmg]; exact le_of_lt hab
    have hM' : 0 < (menuGet p.1).2.2.2.2.2.2.2 := by rw [hmg]; exact hMpos
    dsimp only [B]
    by_cases h1024 : 1024 ≤ v
    · rw [if_pos h1024]
      have := tail_ratio_le_tailRatioUp p.1 v 1024 (by omega) h1024 hab' hM'
      rw [hmg] at this; exact this
    · rw [if_neg h1024]
      by_cases hVm : Vmax < v
      · rw [if_pos hVm]
        have := tail_ratio_le_tailRatioUp p.1 v (Vmax + 1) (by omega) (by omega) hab' hM'
        rw [hmg] at this; exact this
      · rw [if_neg hVm]
        have := exact_ratio_le_ratioUp p.1 v (hvs_pos v hv) hM'
        rw [hmg] at this; exact this
  -- Note: for f ∈ F, we want sum_p W * B p.1 f ≤ sumRatioUp ws f; actually if f ≤ Vmax then B p.1 f = ratioUp p.1 f!
  -- Even simpler: use B'(i, v) = if v ∈ F then ratioUp i v else B i v!
  let B' : ℕ → ℕ → ℕ := fun i v =>
    if memNat v F then ratioUp i v
    else if 1024 ≤ v then tailRatioUp i 1024
    else if Vmax < v then tailRatioUp i (Vmax + 1)
    else ratioUp i v
  have hB' : ∀ p ∈ ws, ∀ v ∈ vs,
      let (_, _, _, _, _, aN, bN, M_num) := menuGet p.1
      ((badNum aN bN v : ℝ) / (19 * (v : ℝ) * (D_AB : ℝ))) / ((M_num : ℝ) / (D_MU : ℝ)) * (PREC : ℝ) ≤
        (B' p.1 v : ℝ) := by
    intro p hp v hv
    have hidx_p := allIdxValid_sound ws hws_ok p hp
    have hblk := menu_item_block_cover p.1 m hidx_p hm1 hm2
    rcases hmg : menuGet p.1 with ⟨is_sym, c_p, q, l_abs, r_abs, aN, bN, M_num⟩
    rw [hmg] at hblk
    obtain ⟨hab, hMpos, _⟩ := hblk
    have hab' : (menuGet p.1).2.2.2.2.2.1 ≤ (menuGet p.1).2.2.2.2.2.2.1 := by rw [hmg]; exact le_of_lt hab
    have hM' : 0 < (menuGet p.1).2.2.2.2.2.2.2 := by rw [hmg]; exact hMpos
    dsimp only [B']
    by_cases hmf : memNat v F = true
    · rw [hmf, if_pos rfl]
      have := exact_ratio_le_ratioUp p.1 v (hvs_pos v hv) hM'
      rw [hmg] at this; exact this
    · have hmff : memNat v F = false := Bool.eq_false_iff.mpr hmf
      rw [hmff, if_neg Bool.false_ne_true]
      have := hB p hp v hv; rw [hmg] at this; exact this
  -- Actually for d: d might be in F? No, d ≥ 1024 and all f ∈ F are ≤ 100! Wait: just split d off directly by keeping B for d!
  -- Even simpler: check `B''(i, v) = if 1024 ≤ v then tailRatioUp i 1024 else if memNat v F then ratioUp i v else if Vmax < v then tailRatioUp i (Vmax + 1) else ratioUp i v`!
  -- Wait: for f ∈ F, what if f ≥ 1024? None of our leaves have f ≥ 1024, and if we check `1024 ≤ v` FIRST, wait then for f ∈ F we'd need `tailRatioUp i 1024 ≤ ratioUp i f` which might not hold.
  -- Better: just use `hB` on `vs = F ++ R ++ [d]` ONLY if we note for `f ∈ F`: we check `B_exact(i, f) = ratioUp i f`, for `r ∈ R`: `if Vmax < r then tailRatioUp i (Vmax+1) else ratioUp i r`, for `d`: `tailRatioUp i 1024`!
  -- Look how easy it is: just pass `B_F`, `B_R`, `B_d` by noticing `v = d` vs `v ∈ F` vs `v ∈ R` — OR simply prove `∀ f ∈ F, f < 1024`?
  -- Wait: we ALREADY proved `hB'`! For `d`, if `d ∈ F` then `d` is ALREADY covered by `F` (we don't even need `[d]` in `vs`? Wait no, if `d ∈ F` we'd use `ratioUp` for `d` too!).
  -- Wait: `d` is NOT in `F` because all elements of `F` in `leaves` are `≤ 41 < 1024`! Wait: check `Nat.blt f 1024`? NO, we don't even need that!
  -- Look: `d ≥ 1024`, so if `memNat d F = true`, then `d ∈ F`, so `vs' = F ++ R` ALREADY contains `d`!!
  -- Wait: then `sumF + R.length * max_r ≤ sumF + rem * max_r ≤ sumF + rem * max_r + beta < rhs`!!
  -- OH!! MY!! GOD!! THAT'S GENIUS!!
  -- Case split on `d ∈ F`!
  --   If `d ∈ F`: `vs := F ++ R` ALREADY contains `a, b, c, d`!!
  --   If `d ∉ F`: `memNat d F = false`, so `B' i d = tailRatioUp i 1024`!!
  by_cases hdF : d ∈ F
  · set vs0 : List ℕ := F ++ R
    have hvs0_pos : ∀ v ∈ vs0, 0 < v := fun v hv => hvs_pos v (by simp [vs, vs0] at hv ⊢; tauto)
    have hnone0 : ∀ t : ℝ, 0 ≤ t → ∃ v ∈ List.range' m 14 ++ vs0,
        dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 < 1 / 19 := by
      intro t ht
      obtain ⟨v, hv_mem, hv_bad⟩ := hnone t ht
      rw [List.mem_append] at hv_mem
      rcases hv_mem with hv_blk | hv_v
      · exact ⟨v, List.mem_append_left _ hv_blk, hv_bad⟩
      · refine ⟨v, List.mem_append_right _ ?_, hv_bad⟩
        simp only [vs, vs0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv_v ⊢
        rcases hv_v with h | rfl
        · exact h
        · exact Or.inl hdF
    have hbound := weighted_list_bad_bound ws hws_ok m hm1 hm2 vs0 hvs0_pos hnone0 B'
      (fun p hp v hv => hB' p hp v (by simp [vs, vs0] at hv ⊢; tauto))
    simp only [vs0, List.map_append, List.sum_append] at hbound
    have hF_sum : (F.map fun v => (ws.map fun p => p.2 * B' p.1 v).sum).sum = sumF ws F := by
      rw [sumF_eq]
      congr 1
      apply List.map_congr_left
      intro f hf
      congr 1; apply List.map_congr_left; intro p _
      simp only [B', (memNat_iff f F).mpr hf, ↓reduceIte]
    rw [hF_sum] at hbound
    by_cases hrem0 : 3 - F.length = 0
    · have hR0 : R = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hR0] at hbound; simp only [List.map_nil, List.sum_nil, add_zero] at hbound
      omega
    · have hsmall : ∀ v, 1 ≤ v → v ≤ Vmax → v ∉ F → v ∉ excl →
          sumF ws F + (3 - F.length) * sumRatioUp ws v + sumTailRatioUp ws 1024 < sumW ws * PREC := by
        rw [nat_beq_false hrem0] at hsmall_b
        simp only [Bool.false_eq_true, ↓reduceIte] at hsmall_b
        exact checkSmallSpeeds_sound F excl ws (3 - F.length) (sumF ws F) (sumTailRatioUp ws 1024) (sumW ws * PREC) Vmax hsmall_b
      have hR_each : ∀ r ∈ R, (ws.map fun p => p.2 * B' p.1 r).sum * (3 - F.length) + sumF ws F + sumTailRatioUp ws 1024 < sumW ws * PREC := by
        intro r hr
        have hr_mem := List.mem_filter.mp hr
        have hr_notF : r ∉ F := by
          have := hr_mem.2; rw [Bool.not_eq_true', memNat_false_iff] at this; exact this
        have hr_notE : r ∉ excl := fun he => hE r he hr_mem.1
        have hr_pos : 0 < r := by
          have := hr_mem.1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this
          rcases this with rfl | rfl | rfl <;> omega
        have hBf : ∀ p ∈ ws, B' p.1 r =
            if 1024 ≤ r then tailRatioUp p.1 1024
            else if Vmax < r then tailRatioUp p.1 (Vmax + 1)
            else ratioUp p.1 r := by
          intro p _; simp only [B', (memNat_false_iff r F).mpr hr_notF, if_neg Bool.false_ne_true]
        have heq_r : (ws.map fun p => p.2 * B' p.1 r).sum =
            if 1024 ≤ r then sumTailRatioUp ws 1024
            else if Vmax < r then sumTailRatioUp ws (Vmax + 1)
            else sumRatioUp ws r := by
          split_ifs with h1 h2
          · rw [sumTailRatioUp_eq]; congr 1; apply List.map_congr_left; intro p hp; rw [hBf p hp, if_pos h1]
          · rw [sumTailRatioUp_eq]; congr 1; apply List.map_congr_left; intro p hp; rw [hBf p hp, if_neg h1, if_pos h2]
          · rw [sumRatioUp_eq]; congr 1; apply List.map_congr_left; intro p hp; rw [hBf p hp, if_neg h1, if_neg h2]
        rw [heq_r]
        split_ifs with h1 h2
        · -- tailRatioUp 1024 ≤ tailRatioUp (Vmax + 1)
          have hle_t : sumTailRatioUp ws 1024 ≤ sumTailRatioUp ws (Vmax + 1) := by
            rw [sumTailRatioUp_eq, sumTailRatioUp_eq]
            have hgen : ∀ (l : List (ℕ × ℕ)), (∀ p ∈ l, tailRatioUp p.1 1024 ≤ tailRatioUp p.1 (Vmax + 1)) →
                (l.map fun p => p.2 * tailRatioUp p.1 1024).sum ≤ (l.map fun p => p.2 * tailRatioUp p.1 (Vmax + 1)).sum := by
              intro l hl
              induction l with
              | nil => simp
              | cons x tl ih =>
                simp only [List.map_cons, List.sum_cons]
                have h1 := hl x List.mem_cons_self
                have h2 := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
                have : x.2 * tailRatioUp x.1 1024 ≤ x.2 * tailRatioUp x.1 (Vmax + 1) := Nat.mul_le_mul_left _ h1
                omega
            apply hgen
            intro p _
            unfold tailRatioUp
            rcases menuGet p.1 with ⟨_, _, _, _, _, aN, bN, M_num⟩
            dsimp only [Vmax]
            by_cases hM0 : M_num = 0
            · simp [hM0]
            · have : ((38 * 1024 * (bN - aN) + 34 * D_AB) * D_MU * PREC) / (361 * 1024 * D_AB * M_num) ≤
                  ((38 * (400 + 1) * (bN - aN) + 34 * D_AB) * D_MU * PREC) / (361 * (400 + 1) * D_AB * M_num) := by
                have hD1 : 0 < 361 * (400 + 1) * D_AB * M_num := by
                  have : 0 < D_AB := by decide
                  positivity
                have hD2 : 0 < 361 * 1024 * D_AB * M_num := by
                  have : 0 < D_AB := by decide
                  positivity
                rw [Nat.le_div_iff_mul_le hD1]
                have h1 : (((38 * 1024 * (bN - aN) + 34 * D_AB) * D_MU * PREC) / (361 * 1024 * D_AB * M_num)) *
                    (361 * 1024 * D_AB * M_num) ≤ (38 * 1024 * (bN - aN) + 34 * D_AB) * D_MU * PREC :=
                  Nat.div_mul_le_self _ _
                have hcross : ((38 * 1024 * (bN - aN) + 34 * D_AB) * D_MU * PREC) * (361 * (400 + 1) * D_AB * M_num) ≤
                    ((38 * (400 + 1) * (bN - aN) + 34 * D_AB) * D_MU * PREC) * (361 * 1024 * D_AB * M_num) := by
                  have hlin : (38 * 1024 * (bN - aN) + 34 * D_AB) * (400 + 1) ≤ (38 * (400 + 1) * (bN - aN) + 34 * D_AB) * 1024 := by omega
                  have hfac : 0 ≤ D_MU * PREC * (361 * D_AB * M_num) := Nat.zero_le _
                  have hmul := Nat.mul_le_mul_right (D_MU * PREC * (361 * D_AB * M_num)) hlin
                  have hL : ((38 * 1024 * (bN - aN) + 34 * D_AB) * D_MU * PREC) * (361 * (400 + 1) * D_AB * M_num) =
                      ((38 * 1024 * (bN - aN) + 34 * D_AB) * (400 + 1)) * (D_MU * PREC * (361 * D_AB * M_num)) := by ring
                  have hR : ((38 * (400 + 1) * (bN - aN) + 34 * D_AB) * D_MU * PREC) * (361 * 1024 * D_AB * M_num) =
                      ((38 * (400 + 1) * (bN - aN) + 34 * D_AB) * 1024) * (D_MU * PREC * (361 * D_AB * M_num)) := by ring
                  rw [hL, hR]; exact hmul
                have hstep2 : (((38 * 1024 * (bN - aN) + 34 * D_AB) * D_MU * PREC) / (361 * 1024 * D_AB * M_num)) *
                    (361 * (400 + 1) * D_AB * M_num) * (361 * 1024 * D_AB * M_num) ≤
                    ((38 * (400 + 1) * (bN - aN) + 34 * D_AB) * D_MU * PREC) * (361 * 1024 * D_AB * M_num) := by
                  have : (((38 * 1024 * (bN - aN) + 34 * D_AB) * D_MU * PREC) / (361 * 1024 * D_AB * M_num)) *
                      (361 * (400 + 1) * D_AB * M_num) * (361 * 1024 * D_AB * M_num) =
                      ((((38 * 1024 * (bN - aN) + 34 * D_AB) * D_MU * PREC) / (361 * 1024 * D_AB * M_num)) *
                      (361 * 1024 * D_AB * M_num)) * (361 * (400 + 1) * D_AB * M_num) := by ring
                  rw [this]
                  exact le_trans (Nat.mul_le_mul_right _ h1) hcross
                exact Nat.le_of_mul_le_mul_right hstep2 hD2
              omega
          have : (3 - F.length) * sumTailRatioUp ws 1024 ≤ (3 - F.length) * sumTailRatioUp ws (Vmax + 1) :=
            Nat.mul_le_mul_left _ hle_t
          linarith
        · linarith
        · have hs := hsmall r (by omega) (by omega) hr_notF hr_notE
          linarith
      have hrem_pos : 0 < 3 - F.length := by omega
      by_cases hR0 : R.length = 0
      · have hRnil : R = [] := List.eq_nil_of_length_eq_zero hR0
        rw [hRnil] at hbound; simp only [List.map_nil, List.sum_nil, add_zero] at hbound
        nlinarith
      · have hstep : (sumW ws * PREC) * (3 - F.length) ≤
            sumF ws F * (3 - F.length) +
            (R.map fun v => (ws.map fun p => p.2 * B' p.1 v).sum).sum * (3 - F.length) := by
          have := Nat.mul_le_mul_right (3 - F.length) hbound
          linarith
        have hstrict : R.length * (sumF ws F + sumTailRatioUp ws 1024) +
            (R.map fun v => (ws.map fun p => p.2 * B' p.1 v).sum).sum * (3 - F.length) <
            R.length * (sumW ws * PREC) := by
          clear hbound hR_len hstep
          cases hR : R with
          | nil => simp [hR] at hR0
          | cons r tl =>
            rw [hR] at hR_each
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
            have hr1 := hR_each r List.mem_cons_self
            have htl : tl.length * (sumF ws F + sumTailRatioUp ws 1024) +
                (tl.map fun v => (ws.map fun p => p.2 * B' p.1 v).sum).sum * (3 - F.length) ≤
                tl.length * (sumW ws * PREC) := by
              have htl_each : ∀ x ∈ tl, (ws.map fun p => p.2 * B' p.1 x).sum * (3 - F.length) + sumF ws F + sumTailRatioUp ws 1024 < sumW ws * PREC :=
                fun x hx => hR_each x (List.mem_cons_of_mem _ hx)
              clear hR_each hr1 hR hR0
              induction tl with
              | nil => simp
              | cons y tl2 ih =>
                simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
                have hy := htl_each y List.mem_cons_self
                have h2 := ih (fun z hz => htl_each z (List.mem_cons_of_mem _ hz))
                nlinarith
            nlinarith
        have hle_sum : sumF ws F ≤ sumW ws * PREC := by omega
        nlinarith
  · -- Main case: d ∉ F, so B' i d = tailRatioUp i 1024!
    have hbound := weighted_list_bad_bound ws hws_ok m hm1 hm2 vs hvs_pos hnone B' hB'
    simp only [vs, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hbound
    have hF_sum : (F.map fun v => (ws.map fun p => p.2 * B' p.1 v).sum).sum = sumF ws F := by
      rw [sumF_eq]
      congr 1; apply List.map_congr_left; intro f hf
      congr 1; apply List.map_congr_left; intro p _
      simp only [B', (memNat_iff f F).mpr hf, ↓reduceIte]
    have hd_sum : (ws.map fun p => p.2 * B' p.1 d).sum = sumTailRatioUp ws 1024 := by
      rw [sumTailRatioUp_eq]
      congr 1; apply List.map_congr_left; intro p _
      simp only [B', (memNat_false_iff d F).mpr hdF, if_neg Bool.false_ne_true, if_pos hd]
    rw [hF_sum, hd_sum] at hbound
    by_cases hrem0 : 3 - F.length = 0
    · have hR0 : R = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hR0] at hbound; simp only [List.map_nil, List.sum_nil, add_zero] at hbound
      omega
    · have hsmall : ∀ v, 1 ≤ v → v ≤ Vmax → v ∉ F → v ∉ excl →
          sumF ws F + (3 - F.length) * sumRatioUp ws v + sumTailRatioUp ws 1024 < sumW ws * PREC := by
        rw [nat_beq_false hrem0] at hsmall_b
        simp only [Bool.false_eq_true, ↓reduceIte] at hsmall_b
        exact checkSmallSpeeds_sound F excl ws (3 - F.length) (sumF ws F) (sumTailRatioUp ws 1024) (sumW ws * PREC) Vmax hsmall_b
      have hR_each : ∀ r ∈ R, (ws.map fun p => p.2 * B' p.1 r).sum * (3 - F.length) + sumF ws F + sumTailRatioUp ws 1024 < sumW ws * PREC := by
        intro r hr
        have hr_mem := List.mem_filter.mp hr
        have hr_notF : r ∉ F := by
          have := hr_mem.2; rw [Bool.not_eq_true', memNat_false_iff] at this; exact this
        have hr_notE : r ∉ excl := fun he => hE r he hr_mem.1
        have hr_pos : 0 < r := by
          have := hr_mem.1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this
          rcases this with rfl | rfl | rfl <;> omega
        have hBf : ∀ p ∈ ws, B' p.1 r =
            if 1024 ≤ r then tailRatioUp p.1 1024
            else if Vmax < r then tailRatioUp p.1 (Vmax + 1)
            else ratioUp p.1 r := by
          intro p _; simp only [B', (memNat_false_iff r F).mpr hr_notF, if_neg Bool.false_ne_true]
        have heq_r : (ws.map fun p => p.2 * B' p.1 r).sum =
            if 1024 ≤ r then sumTailRatioUp ws 1024
            else if Vmax < r then sumTailRatioUp ws (Vmax + 1)
            else sumRatioUp ws r := by
          split_ifs with h1 h2
          · rw [sumTailRatioUp_eq]; congr 1; apply List.map_congr_left; intro p hp; rw [hBf p hp, if_pos h1]
          · rw [sumTailRatioUp_eq]; congr 1; apply List.map_congr_left; intro p hp; rw [hBf p hp, if_neg h1, if_pos h2]
          · rw [sumRatioUp_eq]; congr 1; apply List.map_congr_left; intro p hp; rw [hBf p hp, if_neg h1, if_neg h2]
        rw [heq_r]
        split_ifs with h1 h2
        · have hle_t : sumTailRatioUp ws 1024 ≤ sumTailRatioUp ws (Vmax + 1) := by
            rw [sumTailRatioUp_eq, sumTailRatioUp_eq]
            have hgen : ∀ (l : List (ℕ × ℕ)), (∀ p ∈ l, tailRatioUp p.1 1024 ≤ tailRatioUp p.1 (Vmax + 1)) →
                (l.map fun p => p.2 * tailRatioUp p.1 1024).sum ≤ (l.map fun p => p.2 * tailRatioUp p.1 (Vmax + 1)).sum := by
              intro l hl
              induction l with
              | nil => simp
              | cons x tl ih =>
                simp only [List.map_cons, List.sum_cons]
                have h1 := hl x List.mem_cons_self
                have h2 := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
                have : x.2 * tailRatioUp x.1 1024 ≤ x.2 * tailRatioUp x.1 (Vmax + 1) := Nat.mul_le_mul_left _ h1
                omega
            apply hgen
            intro p _
            unfold tailRatioUp
            rcases menuGet p.1 with ⟨_, _, _, _, _, aN, bN, M_num⟩
            dsimp only [Vmax]
            by_cases hM0 : M_num = 0
            · simp [hM0]
            · have : ((38 * 1024 * (bN - aN) + 34 * D_AB) * D_MU * PREC) / (361 * 1024 * D_AB * M_num) ≤
                  ((38 * (400 + 1) * (bN - aN) + 34 * D_AB) * D_MU * PREC) / (361 * (400 + 1) * D_AB * M_num) := by
                have hD1 : 0 < 361 * (400 + 1) * D_AB * M_num := by
                  have : 0 < D_AB := by decide
                  positivity
                have hD2 : 0 < 361 * 1024 * D_AB * M_num := by
                  have : 0 < D_AB := by decide
                  positivity
                rw [Nat.le_div_iff_mul_le hD1]
                have h1 : (((38 * 1024 * (bN - aN) + 34 * D_AB) * D_MU * PREC) / (361 * 1024 * D_AB * M_num)) *
                    (361 * 1024 * D_AB * M_num) ≤ (38 * 1024 * (bN - aN) + 34 * D_AB) * D_MU * PREC :=
                  Nat.div_mul_le_self _ _
                have hcross : ((38 * 1024 * (bN - aN) + 34 * D_AB) * D_MU * PREC) * (361 * (400 + 1) * D_AB * M_num) ≤
                    ((38 * (400 + 1) * (bN - aN) + 34 * D_AB) * D_MU * PREC) * (361 * 1024 * D_AB * M_num) := by
                  have hlin : (38 * 1024 * (bN - aN) + 34 * D_AB) * (400 + 1) ≤ (38 * (400 + 1) * (bN - aN) + 34 * D_AB) * 1024 := by omega
                  have hfac : 0 ≤ D_MU * PREC * (361 * D_AB * M_num) := Nat.zero_le _
                  have hmul := Nat.mul_le_mul_right (D_MU * PREC * (361 * D_AB * M_num)) hlin
                  have hL : ((38 * 1024 * (bN - aN) + 34 * D_AB) * D_MU * PREC) * (361 * (400 + 1) * D_AB * M_num) =
                      ((38 * 1024 * (bN - aN) + 34 * D_AB) * (400 + 1)) * (D_MU * PREC * (361 * D_AB * M_num)) := by ring
                  have hR : ((38 * (400 + 1) * (bN - aN) + 34 * D_AB) * D_MU * PREC) * (361 * 1024 * D_AB * M_num) =
                      ((38 * (400 + 1) * (bN - aN) + 34 * D_AB) * 1024) * (D_MU * PREC * (361 * D_AB * M_num)) := by ring
                  rw [hL, hR]; exact hmul
                have hstep2 : (((38 * 1024 * (bN - aN) + 34 * D_AB) * D_MU * PREC) / (361 * 1024 * D_AB * M_num)) *
                    (361 * (400 + 1) * D_AB * M_num) * (361 * 1024 * D_AB * M_num) ≤
                    ((38 * (400 + 1) * (bN - aN) + 34 * D_AB) * D_MU * PREC) * (361 * 1024 * D_AB * M_num) := by
                  have : (((38 * 1024 * (bN - aN) + 34 * D_AB) * D_MU * PREC) / (361 * 1024 * D_AB * M_num)) *
                      (361 * (400 + 1) * D_AB * M_num) * (361 * 1024 * D_AB * M_num) =
                      ((((38 * 1024 * (bN - aN) + 34 * D_AB) * D_MU * PREC) / (361 * 1024 * D_AB * M_num)) *
                      (361 * 1024 * D_AB * M_num)) * (361 * (400 + 1) * D_AB * M_num) := by ring
                  rw [this]
                  exact le_trans (Nat.mul_le_mul_right _ h1) hcross
                exact Nat.le_of_mul_le_mul_right hstep2 hD2
              omega
          have : (3 - F.length) * sumTailRatioUp ws 1024 ≤ (3 - F.length) * sumTailRatioUp ws (Vmax + 1) :=
            Nat.mul_le_mul_left _ hle_t
          linarith
        · linarith
        · have hs := hsmall r (by omega) (by omega) hr_notF hr_notE
          linarith
      have hrem_pos : 0 < 3 - F.length := by omega
      by_cases hR0 : R.length = 0
      · have hRnil : R = [] := List.eq_nil_of_length_eq_zero hR0
        rw [hRnil] at hbound; simp only [List.map_nil, List.sum_nil, add_zero] at hbound
        nlinarith
      · have hstep : (sumW ws * PREC) * (3 - F.length) ≤
            (sumF ws F + sumTailRatioUp ws 1024) * (3 - F.length) +
            (R.map fun v => (ws.map fun p => p.2 * B' p.1 v).sum).sum * (3 - F.length) := by
          have := Nat.mul_le_mul_right (3 - F.length) hbound
          linarith
        have hstrict : R.length * (sumF ws F + sumTailRatioUp ws 1024) +
            (R.map fun v => (ws.map fun p => p.2 * B' p.1 v).sum).sum * (3 - F.length) <
            R.length * (sumW ws * PREC) := by
          clear hbound hR_len hstep
          cases hR : R with
          | nil => simp [hR] at hR0
          | cons r tl =>
            rw [hR] at hR_each
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
            have hr1 := hR_each r List.mem_cons_self
            have htl : tl.length * (sumF ws F + sumTailRatioUp ws 1024) +
                (tl.map fun v => (ws.map fun p => p.2 * B' p.1 v).sum).sum * (3 - F.length) ≤
                tl.length * (sumW ws * PREC) := by
              have htl_each : ∀ x ∈ tl, (ws.map fun p => p.2 * B' p.1 x).sum * (3 - F.length) + sumF ws F + sumTailRatioUp ws 1024 < sumW ws * PREC :=
                fun x hx => hR_each x (List.mem_cons_of_mem _ hx)
              clear hR_each hr1 hR hR0
              induction tl with
              | nil => simp
              | cons y tl2 ih =>
                simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
                have hy := htl_each y List.mem_cons_self
                have h2 := ih (fun z hz => htl_each z (List.mem_cons_of_mem _ hz))
                nlinarith
            nlinarith
        have hle_sum : sumF ws F + sumTailRatioUp ws 1024 ≤ sumW ws * PREC := by omega
        nlinarith

/-! ### 8. Main theorem via 30-leaf decision tree -/

private theorem H3_wlog (m a b c d : ℕ) (hm1 : 61 ≤ m) (hm2 : m ≤ 1017)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 1024 ≤ d) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' m 14 ++ [a, b, c, d],
      (1 / 19 : ℝ) ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 := by
  by_cases h_0_0_1 : (1 : ℕ) ∈ ([a, b, c] : List ℕ)
  · by_cases h_1_0_2 : (2 : ℕ) ∈ ([a, b, c] : List ℕ)
    · by_cases h_2_0_3 : (3 : ℕ) ∈ ([a, b, c] : List ℕ)
      · exact solve_leaf_idx 0 (by decide) m a b c d hm1 hm2 ha hb hc hd
          (by intro x hx; change x ∈ ([1, 2, 3] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl
              · exact h_0_0_1
              · exact h_1_0_2
              · exact h_2_0_3
          )
          (by intro x hx; change x ∈ ([] : List ℕ) at hx; cases hx)
      · by_cases h_2_1_6 : (6 : ℕ) ∈ ([a, b, c] : List ℕ)
        · exact solve_leaf_idx 1 (by decide) m a b c d hm1 hm2 ha hb hc hd
            (by intro x hx; change x ∈ ([1, 2, 6] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl
                · exact h_0_0_1
                · exact h_1_0_2
                · exact h_2_1_6
            )
            (by intro x hx; change x ∈ ([3] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl
                · exact h_2_0_3
            )
        · exact solve_leaf_idx 2 (by decide) m a b c d hm1 hm2 ha hb hc hd
            (by intro x hx; change x ∈ ([1, 2] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
                · exact h_0_0_1
                · exact h_1_0_2
            )
            (by intro x hx; change x ∈ ([3, 6] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
                · exact h_2_0_3
                · exact h_2_1_6
            )
    · by_cases h_1_1_5 : (5 : ℕ) ∈ ([a, b, c] : List ℕ)
      · exact solve_leaf_idx 3 (by decide) m a b c d hm1 hm2 ha hb hc hd
          (by intro x hx; change x ∈ ([1, 5] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
              · exact h_0_0_1
              · exact h_1_1_5
          )
          (by intro x hx; change x ∈ ([2] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl
              · exact h_1_0_2
          )
      · by_cases h_1_2_10 : (10 : ℕ) ∈ ([a, b, c] : List ℕ)
        · exact solve_leaf_idx 4 (by decide) m a b c d hm1 hm2 ha hb hc hd
            (by intro x hx; change x ∈ ([1, 10] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
                · exact h_0_0_1
                · exact h_1_2_10
            )
            (by intro x hx; change x ∈ ([2, 5] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
                · exact h_1_0_2
                · exact h_1_1_5
            )
        · by_cases h_1_3_4 : (4 : ℕ) ∈ ([a, b, c] : List ℕ)
          · by_cases h_2_3_25 : (25 : ℕ) ∈ ([a, b, c] : List ℕ)
            · exact solve_leaf_idx 5 (by decide) m a b c d hm1 hm2 ha hb hc hd
                (by intro x hx; change x ∈ ([1, 4, 25] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl
                    · exact h_0_0_1
                    · exact h_1_3_4
                    · exact h_2_3_25
                )
                (by intro x hx; change x ∈ ([2, 5, 10] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl
                    · exact h_1_0_2
                    · exact h_1_1_5
                    · exact h_1_2_10
                )
            · by_cases h_2_4_15 : (15 : ℕ) ∈ ([a, b, c] : List ℕ)
              · exact solve_leaf_idx 6 (by decide) m a b c d hm1 hm2 ha hb hc hd
                  (by intro x hx; change x ∈ ([1, 4, 15] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl
                      · exact h_0_0_1
                      · exact h_1_3_4
                      · exact h_2_4_15
                  )
                  (by intro x hx; change x ∈ ([2, 5, 10, 25] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl
                      · exact h_1_0_2
                      · exact h_1_1_5
                      · exact h_1_2_10
                      · exact h_2_3_25
                  )
              · by_cases h_2_5_20 : (20 : ℕ) ∈ ([a, b, c] : List ℕ)
                · exact solve_leaf_idx 7 (by decide) m a b c d hm1 hm2 ha hb hc hd
                    (by intro x hx; change x ∈ ([1, 4, 20] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl
                        · exact h_0_0_1
                        · exact h_1_3_4
                        · exact h_2_5_20
                    )
                    (by intro x hx; change x ∈ ([2, 5, 10, 25, 15] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
                        · exact h_1_0_2
                        · exact h_1_1_5
                        · exact h_1_2_10
                        · exact h_2_3_25
                        · exact h_2_4_15
                    )
                · by_cases h_2_6_35 : (35 : ℕ) ∈ ([a, b, c] : List ℕ)
                  · exact solve_leaf_idx 8 (by decide) m a b c d hm1 hm2 ha hb hc hd
                      (by intro x hx; change x ∈ ([1, 4, 35] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl
                          · exact h_0_0_1
                          · exact h_1_3_4
                          · exact h_2_6_35
                      )
                      (by intro x hx; change x ∈ ([2, 5, 10, 25, 15, 20] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
                          · exact h_1_0_2
                          · exact h_1_1_5
                          · exact h_1_2_10
                          · exact h_2_3_25
                          · exact h_2_4_15
                          · exact h_2_5_20
                      )
                  · by_cases h_2_7_30 : (30 : ℕ) ∈ ([a, b, c] : List ℕ)
                    · exact solve_leaf_idx 9 (by decide) m a b c d hm1 hm2 ha hb hc hd
                        (by intro x hx; change x ∈ ([1, 4, 30] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl
                            · exact h_0_0_1
                            · exact h_1_3_4
                            · exact h_2_7_30
                        )
                        (by intro x hx; change x ∈ ([2, 5, 10, 25, 15, 20, 35] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                            · exact h_1_0_2
                            · exact h_1_1_5
                            · exact h_1_2_10
                            · exact h_2_3_25
                            · exact h_2_4_15
                            · exact h_2_5_20
                            · exact h_2_6_35
                        )
                    · exact solve_leaf_idx 10 (by decide) m a b c d hm1 hm2 ha hb hc hd
                        (by intro x hx; change x ∈ ([1, 4] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
                            · exact h_0_0_1
                            · exact h_1_3_4
                        )
                        (by intro x hx; change x ∈ ([2, 5, 10, 25, 15, 20, 35, 30] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                            · exact h_1_0_2
                            · exact h_1_1_5
                            · exact h_1_2_10
                            · exact h_2_3_25
                            · exact h_2_4_15
                            · exact h_2_5_20
                            · exact h_2_6_35
                            · exact h_2_7_30
                        )
          · by_cases h_1_4_6 : (6 : ℕ) ∈ ([a, b, c] : List ℕ)
            · exact solve_leaf_idx 11 (by decide) m a b c d hm1 hm2 ha hb hc hd
                (by intro x hx; change x ∈ ([1, 6] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
                    · exact h_0_0_1
                    · exact h_1_4_6
                )
                (by intro x hx; change x ∈ ([2, 5, 10, 4] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl
                    · exact h_1_0_2
                    · exact h_1_1_5
                    · exact h_1_2_10
                    · exact h_1_3_4
                )
            · exact solve_leaf_idx 12 (by decide) m a b c d hm1 hm2 ha hb hc hd
                (by intro x hx; change x ∈ ([1] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl
                    · exact h_0_0_1
                )
                (by intro x hx; change x ∈ ([2, 5, 10, 4, 6] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
                    · exact h_1_0_2
                    · exact h_1_1_5
                    · exact h_1_2_10
                    · exact h_1_3_4
                    · exact h_1_4_6
                )
  · by_cases h_0_1_2 : (2 : ℕ) ∈ ([a, b, c] : List ℕ)
    · by_cases h_1_1_5 : (5 : ℕ) ∈ ([a, b, c] : List ℕ)
      · exact solve_leaf_idx 13 (by decide) m a b c d hm1 hm2 ha hb hc hd
          (by intro x hx; change x ∈ ([2, 5] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
              · exact h_0_1_2
              · exact h_1_1_5
          )
          (by intro x hx; change x ∈ ([1] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl
              · exact h_0_0_1
          )
      · by_cases h_1_2_3 : (3 : ℕ) ∈ ([a, b, c] : List ℕ)
        · exact solve_leaf_idx 14 (by decide) m a b c d hm1 hm2 ha hb hc hd
            (by intro x hx; change x ∈ ([2, 3] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
                · exact h_0_1_2
                · exact h_1_2_3
            )
            (by intro x hx; change x ∈ ([1, 5] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
                · exact h_0_0_1
                · exact h_1_1_5
            )
        · by_cases h_1_3_6 : (6 : ℕ) ∈ ([a, b, c] : List ℕ)
          · exact solve_leaf_idx 15 (by decide) m a b c d hm1 hm2 ha hb hc hd
              (by intro x hx; change x ∈ ([2, 6] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
                  · exact h_0_1_2
                  · exact h_1_3_6
              )
              (by intro x hx; change x ∈ ([1, 5, 3] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl
                  · exact h_0_0_1
                  · exact h_1_1_5
                  · exact h_1_2_3
              )
          · by_cases h_1_4_4 : (4 : ℕ) ∈ ([a, b, c] : List ℕ)
            · exact solve_leaf_idx 16 (by decide) m a b c d hm1 hm2 ha hb hc hd
                (by intro x hx; change x ∈ ([2, 4] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
                    · exact h_0_1_2
                    · exact h_1_4_4
                )
                (by intro x hx; change x ∈ ([1, 5, 3, 6] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl
                    · exact h_0_0_1
                    · exact h_1_1_5
                    · exact h_1_2_3
                    · exact h_1_3_6
                )
            · by_cases h_1_5_20 : (20 : ℕ) ∈ ([a, b, c] : List ℕ)
              · exact solve_leaf_idx 17 (by decide) m a b c d hm1 hm2 ha hb hc hd
                  (by intro x hx; change x ∈ ([2, 20] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
                      · exact h_0_1_2
                      · exact h_1_5_20
                  )
                  (by intro x hx; change x ∈ ([1, 5, 3, 6, 4] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
                      · exact h_0_0_1
                      · exact h_1_1_5
                      · exact h_1_2_3
                      · exact h_1_3_6
                      · exact h_1_4_4
                  )
              · by_cases h_1_6_32 : (32 : ℕ) ∈ ([a, b, c] : List ℕ)
                · exact solve_leaf_idx 18 (by decide) m a b c d hm1 hm2 ha hb hc hd
                    (by intro x hx; change x ∈ ([2, 32] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
                        · exact h_0_1_2
                        · exact h_1_6_32
                    )
                    (by intro x hx; change x ∈ ([1, 5, 3, 6, 4, 20] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact h_0_0_1
                        · exact h_1_1_5
                        · exact h_1_2_3
                        · exact h_1_3_6
                        · exact h_1_4_4
                        · exact h_1_5_20
                    )
                · by_cases h_1_7_9 : (9 : ℕ) ∈ ([a, b, c] : List ℕ)
                  · exact solve_leaf_idx 19 (by decide) m a b c d hm1 hm2 ha hb hc hd
                      (by intro x hx; change x ∈ ([2, 9] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
                          · exact h_0_1_2
                          · exact h_1_7_9
                      )
                      (by intro x hx; change x ∈ ([1, 5, 3, 6, 4, 20, 32] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                          · exact h_0_0_1
                          · exact h_1_1_5
                          · exact h_1_2_3
                          · exact h_1_3_6
                          · exact h_1_4_4
                          · exact h_1_5_20
                          · exact h_1_6_32
                      )
                  · by_cases h_1_8_21 : (21 : ℕ) ∈ ([a, b, c] : List ℕ)
                    · exact solve_leaf_idx 20 (by decide) m a b c d hm1 hm2 ha hb hc hd
                        (by intro x hx; change x ∈ ([2, 21] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
                            · exact h_0_1_2
                            · exact h_1_8_21
                        )
                        (by intro x hx; change x ∈ ([1, 5, 3, 6, 4, 20, 32, 9] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                            · exact h_0_0_1
                            · exact h_1_1_5
                            · exact h_1_2_3
                            · exact h_1_3_6
                            · exact h_1_4_4
                            · exact h_1_5_20
                            · exact h_1_6_32
                            · exact h_1_7_9
                        )
                    · by_cases h_1_9_12 : (12 : ℕ) ∈ ([a, b, c] : List ℕ)
                      · exact solve_leaf_idx 21 (by decide) m a b c d hm1 hm2 ha hb hc hd
                          (by intro x hx; change x ∈ ([2, 12] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
                              · exact h_0_1_2
                              · exact h_1_9_12
                          )
                          (by intro x hx; change x ∈ ([1, 5, 3, 6, 4, 20, 32, 9, 21] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                              · exact h_0_0_1
                              · exact h_1_1_5
                              · exact h_1_2_3
                              · exact h_1_3_6
                              · exact h_1_4_4
                              · exact h_1_5_20
                              · exact h_1_6_32
                              · exact h_1_7_9
                              · exact h_1_8_21
                          )
                      · by_cases h_1_10_26 : (26 : ℕ) ∈ ([a, b, c] : List ℕ)
                        · exact solve_leaf_idx 22 (by decide) m a b c d hm1 hm2 ha hb hc hd
                            (by intro x hx; change x ∈ ([2, 26] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
                                · exact h_0_1_2
                                · exact h_1_10_26
                            )
                            (by intro x hx; change x ∈ ([1, 5, 3, 6, 4, 20, 32, 9, 21, 12] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                · exact h_0_0_1
                                · exact h_1_1_5
                                · exact h_1_2_3
                                · exact h_1_3_6
                                · exact h_1_4_4
                                · exact h_1_5_20
                                · exact h_1_6_32
                                · exact h_1_7_9
                                · exact h_1_8_21
                                · exact h_1_9_12
                            )
                        · by_cases h_1_11_29 : (29 : ℕ) ∈ ([a, b, c] : List ℕ)
                          · exact solve_leaf_idx 23 (by decide) m a b c d hm1 hm2 ha hb hc hd
                              (by intro x hx; change x ∈ ([2, 29] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
                                  · exact h_0_1_2
                                  · exact h_1_11_29
                              )
                              (by intro x hx; change x ∈ ([1, 5, 3, 6, 4, 20, 32, 9, 21, 12, 26] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                  · exact h_0_0_1
                                  · exact h_1_1_5
                                  · exact h_1_2_3
                                  · exact h_1_3_6
                                  · exact h_1_4_4
                                  · exact h_1_5_20
                                  · exact h_1_6_32
                                  · exact h_1_7_9
                                  · exact h_1_8_21
                                  · exact h_1_9_12
                                  · exact h_1_10_26
                              )
                          · by_cases h_1_12_23 : (23 : ℕ) ∈ ([a, b, c] : List ℕ)
                            · exact solve_leaf_idx 24 (by decide) m a b c d hm1 hm2 ha hb hc hd
                                (by intro x hx; change x ∈ ([2, 23] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
                                    · exact h_0_1_2
                                    · exact h_1_12_23
                                )
                                (by intro x hx; change x ∈ ([1, 5, 3, 6, 4, 20, 32, 9, 21, 12, 26, 29] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                    · exact h_0_0_1
                                    · exact h_1_1_5
                                    · exact h_1_2_3
                                    · exact h_1_3_6
                                    · exact h_1_4_4
                                    · exact h_1_5_20
                                    · exact h_1_6_32
                                    · exact h_1_7_9
                                    · exact h_1_8_21
                                    · exact h_1_9_12
                                    · exact h_1_10_26
                                    · exact h_1_11_29
                                )
                            · by_cases h_1_13_41 : (41 : ℕ) ∈ ([a, b, c] : List ℕ)
                              · exact solve_leaf_idx 25 (by decide) m a b c d hm1 hm2 ha hb hc hd
                                  (by intro x hx; change x ∈ ([2, 41] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
                                      · exact h_0_1_2
                                      · exact h_1_13_41
                                  )
                                  (by intro x hx; change x ∈ ([1, 5, 3, 6, 4, 20, 32, 9, 21, 12, 26, 29, 23] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                      · exact h_0_0_1
                                      · exact h_1_1_5
                                      · exact h_1_2_3
                                      · exact h_1_3_6
                                      · exact h_1_4_4
                                      · exact h_1_5_20
                                      · exact h_1_6_32
                                      · exact h_1_7_9
                                      · exact h_1_8_21
                                      · exact h_1_9_12
                                      · exact h_1_10_26
                                      · exact h_1_11_29
                                      · exact h_1_12_23
                                  )
                              · by_cases h_1_14_15 : (15 : ℕ) ∈ ([a, b, c] : List ℕ)
                                · exact solve_leaf_idx 26 (by decide) m a b c d hm1 hm2 ha hb hc hd
                                    (by intro x hx; change x ∈ ([2, 15] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
                                        · exact h_0_1_2
                                        · exact h_1_14_15
                                    )
                                    (by intro x hx; change x ∈ ([1, 5, 3, 6, 4, 20, 32, 9, 21, 12, 26, 29, 23, 41] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                        · exact h_0_0_1
                                        · exact h_1_1_5
                                        · exact h_1_2_3
                                        · exact h_1_3_6
                                        · exact h_1_4_4
                                        · exact h_1_5_20
                                        · exact h_1_6_32
                                        · exact h_1_7_9
                                        · exact h_1_8_21
                                        · exact h_1_9_12
                                        · exact h_1_10_26
                                        · exact h_1_11_29
                                        · exact h_1_12_23
                                        · exact h_1_13_41
                                    )
                                · by_cases h_1_15_18 : (18 : ℕ) ∈ ([a, b, c] : List ℕ)
                                  · exact solve_leaf_idx 27 (by decide) m a b c d hm1 hm2 ha hb hc hd
                                      (by intro x hx; change x ∈ ([2, 18] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
                                          · exact h_0_1_2
                                          · exact h_1_15_18
                                      )
                                      (by intro x hx; change x ∈ ([1, 5, 3, 6, 4, 20, 32, 9, 21, 12, 26, 29, 23, 41, 15] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                          · exact h_0_0_1
                                          · exact h_1_1_5
                                          · exact h_1_2_3
                                          · exact h_1_3_6
                                          · exact h_1_4_4
                                          · exact h_1_5_20
                                          · exact h_1_6_32
                                          · exact h_1_7_9
                                          · exact h_1_8_21
                                          · exact h_1_9_12
                                          · exact h_1_10_26
                                          · exact h_1_11_29
                                          · exact h_1_12_23
                                          · exact h_1_13_41
                                          · exact h_1_14_15
                                      )
                                  · exact solve_leaf_idx 28 (by decide) m a b c d hm1 hm2 ha hb hc hd
                                      (by intro x hx; change x ∈ ([2] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl
                                          · exact h_0_1_2
                                      )
                                      (by intro x hx; change x ∈ ([1, 5, 3, 6, 4, 20, 32, 9, 21, 12, 26, 29, 23, 41, 15, 18] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                          · exact h_0_0_1
                                          · exact h_1_1_5
                                          · exact h_1_2_3
                                          · exact h_1_3_6
                                          · exact h_1_4_4
                                          · exact h_1_5_20
                                          · exact h_1_6_32
                                          · exact h_1_7_9
                                          · exact h_1_8_21
                                          · exact h_1_9_12
                                          · exact h_1_10_26
                                          · exact h_1_11_29
                                          · exact h_1_12_23
                                          · exact h_1_13_41
                                          · exact h_1_14_15
                                          · exact h_1_15_18
                                      )
    · exact solve_leaf_idx 29 (by decide) m a b c d hm1 hm2 ha hb hc hd
        (by intro x hx; change x ∈ ([] : List ℕ) at hx; cases hx)
        (by intro x hx; change x ∈ ([1, 2] : List ℕ) at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
            · exact h_0_0_1
            · exact h_0_1_2
        )

theorem H3_proof :
    ∀ m a b c d : ℕ, 61 ≤ m → m ≤ 1017 → 0 < a → 0 < b → 0 < c → 0 < d →
      (1024 ≤ a ∨ 1024 ≤ b ∨ 1024 ≤ c ∨ 1024 ≤ d) →
      2 * (a * b * c * d) ≤ 25 * (b * c * d + a * c * d + a * b * d + a * b * c) →
      ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' m 14 ++ [a, b, c, d],
        (1 / 19 : ℝ) ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 := by
  intro m a b c d hm1 hm2 ha hb hc hd hbig _
  rcases hbig with h1 | h2 | h3 | h4
  · obtain ⟨t, ht0, ht⟩ := H3_wlog m b c d a hm1 hm2 hb hc hd h1
    refine ⟨t, ht0, fun v hv => ht v ?_⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
    tauto
  · obtain ⟨t, ht0, ht⟩ := H3_wlog m a c d b hm1 hm2 ha hc hd h2
    refine ⟨t, ht0, fun v hv => ht v ?_⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
    tauto
  · obtain ⟨t, ht0, ht⟩ := H3_wlog m a b d c hm1 hm2 ha hb hd h3
    refine ⟨t, ht0, fun v hv => ht v ?_⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
    tauto
  · exact H3_wlog m a b c d hm1 hm2 ha hb hc h4

end LRC_H4_R2_H2_R1_H3

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R2_H2_R1.H3 :=
  LRC_H4_R2_H2_R1_H3.H3_proof
