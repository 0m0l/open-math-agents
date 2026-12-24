import OMAStatements.S_oeis_a048211

/-!
OEIS A048211. Count by minimum cost and track the multiplicity across three
consecutive exact costs. Replacing a leaf by (1 + 1) in parallel with (1 + 1)
adds three resistors. This makes the three-size union exactly the cumulative
spectrum. The last part proves that taking a moving sum loses no ratio limit
for this sequence.

Credit: @HesselTjeerdsma
-/

namespace OMA.R_oeis_a048211_R2
open OMA.S_oeis_a048211 Filter Finset

/-- Ratio growth of the number of values available with a budget of at most n. -/
def H1 : Prop :=
  let R := fun n => (resSets n).getLastD ∅
  let B := fun n : ℕ => (((range (n+1)).biUnion R).card : ℝ)
  ∃ K : ℝ, 0 < K ∧ Tendsto (fun n => B (n+1) / B n) atTop (nhds K)

/-- The mean number of sizes realizing a value in a three-size window
changes by a factor tending to one. The mean itself need not converge. -/
def H2 : Prop :=
  let R := fun n => (resSets n).getLastD ∅
  let M := fun n : ℕ =>
    ((R (n+1)).card + ((R (n+2)).card : ℝ) + (R (n+3)).card) /
      ((R (n+1) ∪ R (n+2) ∪ R (n+3)).card : ℝ)
  Tendsto (fun n => M (n+1) / M n) atTop (nhds 1)

theorem len (n : ℕ) : (resSets n).length = n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n _ ih => simp [resSets, ih]

theorem entry (k n : ℕ) (h : k < n) :
    (resSets n).getD k ∅ = (resSets (k+1)).getLastD ∅ := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => obtain rfl : k = 0 := by omega
              rfl
    | succ n =>
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with hk | rfl
      · rw [resSets, List.getD_append _ _ _ _ (by rw [len]; omega)]
        exact ih hk
      · rw [resSets, List.getD_append_right _ _ _ _ (by rw [len])]
        simp [len]

theorem split_mem (n : ℕ) (x : ℚ) :
    x ∈ (resSets (n+2)).getLastD ∅ ↔
      ∃ i j : ℕ, i + j = n ∧ x ∈ combineRes ((resSets (i+1)).getLastD ∅)
        ((resSets (j+1)).getLastD ∅) := by
  rw [resSets]
  simp only [List.getLastD_concat, mem_biUnion, mem_range]
  constructor
  · rintro ⟨i, hi, hx⟩
    rw [entry i _ hi, entry (n-i) _ (by omega)] at hx
    exact ⟨i, n-i, by omega, hx⟩
  · rintro ⟨i,j,rfl,hx⟩
    refine ⟨i, by omega, ?_⟩
    rw [entry i _ (by omega), entry (i+j-i) _ (by omega), Nat.add_sub_cancel_left]
    exact hx

theorem pad_three (n : ℕ) :
    (resSets n).getLastD ∅ ⊆ (resSets (n+3)).getLastD ∅ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [resSets]
    | 1 => decide +kernel
    | n+2 =>
      intro x hx
      obtain ⟨i,j,hij,hm⟩ := (split_mem n x).mp hx
      apply (split_mem (n+3) x).mpr
      refine ⟨i+3, j, by omega, ?_⟩
      have sub := ih (i+1) (by omega)
      rw [show i+1+3 = i+3+1 by omega] at sub
      exact union_subset_union (biUnion_subset_biUnion_of_subset_left _ sub)
        (biUnion_subset_biUnion_of_subset_left _ sub) hm

theorem window (n : ℕ) :
    (range (n+3)).biUnion (fun i => (resSets i).getLastD ∅) =
      (resSets n).getLastD ∅ ∪ (resSets (n+1)).getLastD ∅ ∪
        (resSets (n+2)).getLastD ∅ := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [show n+1+3 = n+3+1 by omega, Finset.range_add_one, biUnion_insert, ih]
    have h := pad_three n
    ext x
    simp only [mem_union]
    have h' := @h x
    tauto

theorem positive (n : ℕ) (x : ℚ) (hx : x ∈ (resSets n).getLastD ∅) : 0 < x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    match n with
    | 0 => simp [resSets] at hx
    | 1 => simp [resSets] at hx
           rw [hx]; norm_num
    | n+2 =>
      obtain ⟨i,j,hij,hm⟩ := (split_mem n x).mp hx
      simp only [combineRes, mem_union, mem_biUnion, mem_image] at hm
      rcases hm with ⟨a,ha,b,hb,rfl⟩ | ⟨a,ha,b,hb,rfl⟩ <;>
        have ha' := ih (i+1) (by omega) a ha <;>
        have hb' := ih (j+1) (by omega) b hb <;> positivity

theorem doubling (n : ℕ) : 2 * resCount (n+1) ≤ resCount (n+2) := by
  let S := (resSets (n+1)).getLastD ∅
  let f := fun x : ℚ => 1+x
  let g := fun x : ℚ => ((1:ℚ)⁻¹ + x⁻¹)⁻¹
  have hf : Function.Injective f := fun _ _ h => add_left_cancel h
  have hg : Function.Injective g := fun _ _ h => inv_injective (add_left_cancel (inv_injective h))
  have hd : Disjoint (S.image f) (S.image g) := by
    rw [disjoint_left]
    intro y hy hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨b,hb,he⟩ := mem_image.mp hz
    have ha' := positive _ _ ha
    have hb' := positive _ _ hb
    have h1 : g b < 1 := by
      unfold g
      rw [inv_one]
      exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ (inv_pos.mpr hb'))
    rw [he] at h1
    exact (lt_add_of_pos_right (1:ℚ) ha').not_ge h1.le
  have sub : S.image f ∪ S.image g ⊆ (resSets (n+2)).getLastD ∅ := by
    intro x hx
    apply (split_mem n x).mpr
    refine ⟨0,n,zero_add _,?_⟩
    simpa only [combineRes, show (resSets (0+1)).getLastD ∅ = {1} by rfl,
      singleton_biUnion, S, f, g] using hx
  have h := card_le_card sub
  rw [card_union_of_disjoint hd, card_image_of_injective _ hf, card_image_of_injective _ hg] at h
  rw [two_mul]
  exact h

theorem shrink (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (h : ∀ δ : ℝ, 0 < δ → ∃ N, ∀ n ≥ N, e (n+3) ≤ δ + e n / 2) :
    Tendsto e atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := h (ε/8) (by positivity)
  let C := e N + e (N+1) + e (N+2) + ε
  have hc : ε ≤ C := by dsimp [C]; linarith [he N, he (N+1), he (N+2)]
  have base : ∀ n ≥ N, e n ≤ C := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hl : N+3 ≤ n
      · have step := hN (n-3) (by omega)
        rw [Nat.sub_add_cancel (by omega : 3 ≤ n)] at step
        linarith [ih (n-3) (by omega) (by omega)]
      · have : n = N ∨ n = N+1 ∨ n = N+2 := by omega
        dsimp [C]
        rcases this with hn | hn | hn <;> rw [hn] <;> linarith [he N, he (N+1), he (N+2)]
  have bound : ∀ k : ℕ, ∀ n ≥ N+3*k, e n ≤ ε/4 + (1/2:ℝ)^k * C := by
    intro k
    induction k with
    | zero =>
      intro n hn
      rw [pow_zero, one_mul]
      linarith [base n (by omega)]
    | succ k ih =>
      intro n hn
      have step := hN (n-3) (by omega)
      rw [Nat.sub_add_cancel (by omega : 3 ≤ n)] at step
      rw [pow_succ]
      linarith [ih (n-3) (by omega)]
  have hC : 0 < C := hε.trans_le hc
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε/2/C by positivity)
    (show (1/2:ℝ) < 1 by norm_num)
  refine ⟨N+3*k, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (he n)]
  linarith [bound k n hn, (lt_div_iff₀ hC).mp hk]

theorem unsmooth (a : ℕ → ℝ) (K : ℝ)
    (ha : ∀ n, 0 < a n) (hd : ∀ n, 2 * a n ≤ a (n+1))
    (hs : Tendsto (fun n => (a (n+1) + a (n+2) + a (n+3)) /
      (a n + a (n+1) + a (n+2))) atTop (nhds K)) :
    Tendsto (fun n => a (n+1) / a n) atTop (nhds K) := by
  let S := fun n => a n + a (n+1) + a (n+2)
  let E := fun n => a (n+1) - K * a n
  let D := fun n => S (n+1) - K * S n
  have sp (n : ℕ) : 0 < S n := by exact add_pos (add_pos (ha n) (ha _)) (ha _)
  have sb (n : ℕ) : S n ≤ 2 * a (n+2) := by
    dsimp [S]; linarith [hd n, hd (n+1), ha n]
  have err : Tendsto (fun n => |a (n+1) / a n - K|) atTop (nhds 0) := by
    apply shrink _ (fun n => abs_nonneg _)
    intro δ hδ
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hs (δ/4) (by positivity)
    have small (n : ℕ) (hn : N ≤ n) : |D n| ≤ δ/4 * S n := by
      have h := hN n hn
      rw [Real.dist_eq] at h
      change |S (n+1) / S n - K| < δ/4 at h
      rw [div_sub' (sp n).ne', mul_comm (S n) K, abs_div, abs_of_pos (sp n)] at h
      exact (div_lt_iff₀ (sp n)).mp h |>.le
    refine ⟨N, fun n hn => ?_⟩
    have iden : E (n+3) = D (n+1) - D n + E n := by dsimp [D,E,S]; ring
    have tri : |E (n+3)| ≤ |D (n+1)| + |D n| + |E n| := by
      rw [iden]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    have lim1 : |D (n+1)| ≤ δ/4 * (2*a (n+3)) :=
      (small _ (by omega : N ≤ n+1)).trans (mul_le_mul_of_nonneg_left (sb (n+1)) (by positivity))
    have lim2 : |D n| ≤ δ/4 * (2*a (n+3)) :=
      (small n hn).trans (mul_le_mul_of_nonneg_left
        (by linarith [sb n, hd (n+2), ha (n+2)]) (by positivity))
    have rat (i : ℕ) : |a (i+1) / a i - K| = |E i| / a i := by
      rw [div_sub' (ha i).ne', mul_comm (a i) K, abs_div, abs_of_pos (ha i)]
    rw [rat,rat,div_le_iff₀ (ha (n+3)), add_mul]
    have last : |E n| ≤ |E n| / a n / 2 * a (n+3) := by
      calc
        _ = |E n| / a n / 2 * (2 * a n) := by have := ha n; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hd n,hd (n+1),hd (n+2),ha n])
          (by have := ha n; positivity)
    linarith
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using err)

theorem count_pos (n : ℕ) : 0 < resCount (n+1) := by
  induction n with
  | zero => decide +kernel
  | succ n ih => exact lt_of_lt_of_le (by omega : 0 < 2 * resCount (n+1)) (doubling n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a048211.main := by
  let R := fun n => (resSets n).getLastD ∅
  let B := fun n : ℕ => (((range (n+1)).biUnion R).card : ℝ)
  let a := fun n : ℕ => (resCount (n+1) : ℝ)
  let S := fun n : ℕ => a n + a (n+1) + a (n+2)
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; exact_mod_cast count_pos n
  have hd (n : ℕ) : 2 * a n ≤ a (n+1) := by dsimp [a]; exact_mod_cast doubling n
  have hb (n : ℕ) : 0 < B (n+3) := by
    have le : R (n+3) ⊆ (range (n+3+1)).biUnion R :=
      fun x hx => mem_biUnion.mpr ⟨n+3, mem_range.mpr (by omega),hx⟩
    dsimp [B]
    exact_mod_cast (count_pos (n+2)).trans_le (card_le_card le)
  have hs (n : ℕ) : 0 < S n := add_pos (add_pos (ha _) (ha _)) (ha _)
  rintro ⟨K,hK,hl⟩ hm
  change Tendsto (fun n => B (n+1) / B n) atTop (nhds K) at hl
  have ht : Tendsto (fun n => S (n+1) / S n) atTop (nhds K) := by
    have h := ((tendsto_add_atTop_iff_nat 3).mpr hl).mul hm
    rw [mul_one] at h
    apply h.congr'
    filter_upwards with n
    change B (n+1+3) / B (n+3) * ((S (n+1) /
      ((R (n+1+1) ∪ R (n+1+2) ∪ R (n+1+3)).card : ℝ)) /
      (S n / ((R (n+1) ∪ R (n+2) ∪ R (n+3)).card : ℝ))) = _
    have hw (i : ℕ) : ((R (i+1) ∪ R (i+2) ∪ R (i+3)).card : ℝ) = B (i+3) :=
      congrArg (fun s : Finset ℚ => (s.card : ℝ)) (window (i+1)).symm
    rw [hw,hw]
    have b₀ := hb n
    have b₁ := hb (n+1)
    have s₀ := hs n
    field_simp
  refine ⟨K,hK, (tendsto_add_atTop_iff_nat 2).mp ?_⟩
  simp only [show ∀ n : ℕ, n+2-1 = n+1 from fun n => by omega]
  exact unsmooth a K ha hd ht

end OMA.R_oeis_a048211_R2
