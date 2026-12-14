import OMAStatements.S_oeis_a024812
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
Michal Buran recorded the counterexample to Colin Barker's recurrence in OEIS A024812.
The original Lean disproof is PR #24156, with earlier proof revisions #37278, #54396
and #124097. We keep the finite preimage count and certify its floor table by rational
interval arithmetic applied directly to Mathlib's sine and cosine error bounds.
-/

open OMA.S_oeis_a024812

private noncomputable def cotVal (m : ℕ) : ℝ :=
  Real.cos (Real.pi / (2 * (m : ℝ))) / Real.sin (Real.pi / (2 * (m : ℝ)))

private lemma cot_anti {x y : ℝ} (hx0 : 0 < x) (hxy : x < y) (hy : y ≤ Real.pi / 2) :
    Real.cos y / Real.sin y < Real.cos x / Real.sin x := by
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  have hsy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  rw [div_lt_div_iff₀ hsy hsx]
  have hpos : 0 < Real.sin (y - x) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  linarith [Real.sin_sub y x]

private def tab : List ℕ :=
  [0, 0, 1, 1, 2, 3, 3, 4, 5, 5, 6, 6, 7, 8, 8, 9, 10, 10, 11, 12, 12, 13, 13, 14, 15, 15,
   16, 17, 17, 18, 19, 19, 20, 20, 21, 22, 22, 23, 24, 24, 25, 26, 26, 27, 27, 28, 29, 29,
   30, 31, 31, 32, 33, 33, 34, 35]


private def lo (m : ℕ) : ℚ := 3.14159 / (2 * m)
private def hi (m : ℕ) : ℚ := 3.14160 / (2 * m)

set_option maxRecDepth 8192 in
private lemma rows : ∀ m ∈ Finset.Icc 3 55,
    let n : ℚ := tab.getD m 0
    let l := lo m
    let u := hi m
    n * (u - l^3/6 + u^5/100) ≤ 1 - u^2/2 ∧
      1 - l^2/2 + u^4*(5/96) < (n+1)*(l-u^3/6) := by decide +kernel

private lemma floor_cotVal_eq {m : ℕ} (hm1 : 1 ≤ m) (hm55 : m ≤ 55) :
    ⌊cotVal m⌋ = (tab.getD m 0 : ℤ) := by
  by_cases h1 : m = 1
  · subst m; simp [cotVal, tab]
  by_cases h2 : m = 2
  · subst m
    norm_num [cotVal, tab, Real.cos_pi_div_four, Real.sin_pi_div_four,
      div_self (by positivity : Real.sqrt 2 / 2 ≠ 0)]
  have hm3 : 3 ≤ m := by omega
  have hm : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  let x := Real.pi / (2 * m)
  let l : ℝ := lo m
  let u : ℝ := hi m
  let n : ℕ := tab.getD m 0
  have hl : 0 ≤ l := by dsimp [l, lo]; positivity
  have hden : (0 : ℝ) < 2*m := by linarith
  have hlx : l ≤ x := by
    dsimp [l, lo, x]
    push_cast
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_gt_d6]) hden.le
  have hxu : x ≤ u := by
    dsimp [u, hi, x]
    push_cast
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_lt_d4]) hden.le
  have hx : 0 < x := div_pos Real.pi_pos hden
  have hx1 : |x| ≤ 1 := by
    rw [abs_of_pos hx, div_le_one hden]
    linarith [Real.pi_lt_d4]
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (by
    rw [abs_of_pos hx] at hx1; linarith [Real.pi_gt_three])
  have sb := (abs_le.mp (Real.sin_bound hx1)).2
  have cb := (abs_le.mp (Real.cos_bound hx1)).2
  rw [abs_of_pos hx] at sb cb
  have lowSin : l-u^3/6 ≤ Real.sin x := calc
    _ ≤ x-x^3/6 := by gcongr
    _ ≤ _ := Real.sin_ge_sub_cube hx.le
  have highSin : Real.sin x ≤ u-l^3/6+u^5/100 := calc
    _ ≤ x-x^3/6+x^5/100 := by linarith
    _ ≤ _ := by gcongr
  have lowCos : 1-u^2/2 ≤ Real.cos x := calc
    _ ≤ 1-x^2/2 := by gcongr
    _ ≤ _ := Real.one_sub_sq_div_two_le_cos
  have highCos : Real.cos x ≤ 1-l^2/2+u^4*(5/96) := calc
    _ ≤ 1-x^2/2+x^4*(5/96) := by linarith
    _ ≤ _ := by gcongr
  obtain ⟨r₁,r₂⟩ := rows m (Finset.mem_Icc.mpr ⟨hm3, hm55⟩)
  have lower : (n : ℝ)*(u-l^3/6+u^5/100) ≤ 1-u^2/2 := by
    dsimp [n,u,l]; exact_mod_cast r₁
  have upper : 1-l^2/2+u^4*(5/96) < ((n : ℝ)+1)*(l-u^3/6) := by
    have h := (Rat.cast_lt (K := ℝ)).2 r₂
    push_cast at h
    exact h
  apply Int.floor_eq_iff.mpr
  change ((n : ℤ) : ℝ) ≤ Real.cos x / Real.sin x ∧ Real.cos x / Real.sin x < ((n : ℤ) : ℝ)+1
  push_cast
  exact ⟨(le_div_iff₀ hs).mpr ((mul_le_mul_of_nonneg_left highSin (Nat.cast_nonneg n)).trans
    (lower.trans lowCos)), (div_lt_iff₀ hs).mpr (highCos.trans_lt (upper.trans_le
    (mul_le_mul_of_nonneg_left lowSin (by positivity))))⟩

private lemma floor_cotVal_ge_35 {m : ℕ} (hm : 55 ≤ m) : 35 ≤ ⌊cotVal m⌋ := by
  have h55 : ⌊cotVal 55⌋ = 35 := by simpa [tab] using floor_cotVal_eq (by decide) (by decide : 55 ≤ 55)
  rcases eq_or_lt_of_le hm with rfl | hlt
  · omega
  · have hmR : (55 : ℝ) < m := by exact_mod_cast hlt
    have hmono : cotVal 55 < cotVal m := cot_anti (by positivity)
      (div_lt_div_of_pos_left Real.pi_pos (by positivity) (by push_cast; linarith))
      (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by norm_num))
    have := Int.floor_mono hmono.le; omega

private def preim (n : ℕ) : Finset ℕ := (Finset.Icc 1 54).filter (fun m => tab.getD m 0 = n)

private lemma hasUnique_iff {n : ℕ} (hn : n ≤ 34) :
    HasUniqueCotPreimage n ↔ 1 ≤ n ∧ (preim n).card = 1 := by
  have hmem : ∀ m, m ∈ preim n ↔ 1 ≤ m ∧ ⌊cotVal m⌋ = (n : ℤ) := fun m => by
    simp only [preim, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h54⟩, htab⟩; exact ⟨h1, by rw [floor_cotVal_eq h1 (by omega), htab]⟩
    · rintro ⟨h1, hfl⟩
      have hm54 : m ≤ 54 := by by_contra h; linarith [floor_cotVal_ge_35 (show 55 ≤ m by omega)]
      have := floor_cotVal_eq h1 (by omega); exact ⟨⟨h1, hm54⟩, by omega⟩
  simp only [HasUniqueCotPreimage, Finset.card_eq_one, Finset.ext_iff, Finset.mem_singleton, hmem]
  exact and_congr_right fun _ => exists_congr fun m =>
    ⟨fun ⟨hm, hu⟩ k => ⟨fun hk => hu k hk, fun hk => hk ▸ hm⟩,
     fun h => ⟨(h m).mpr rfl, fun k hk => (h k).mp hk⟩⟩

private lemma a024812_eq {k val : ℕ} (hv : val ≤ 34)
    (hu : 1 ≤ val ∧ (preim val).card = 1)
    (hc : ((Finset.range val).filter fun j => 1 ≤ j ∧ (preim j).card = 1).card = k - 1) :
    a024812 k = val := by
  classical
  have hcnt : Nat.count HasUniqueCotPreimage val = k - 1 := by
    rw [Nat.count_eq_card_filter_range, ← hc]
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]
    exact and_congr_right fun hj => hasUnique_iff (by omega)
  rw [a024812, ← hcnt]
  exact Nat.nth_count ((hasUnique_iff hv).mpr hu)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a024812.main) := by
  intro h
  have h15 := h 15 (by decide)
  norm_num at h15
  rw [a024812_eq (val := 34) (by decide) (by decide) (by decide),
      a024812_eq (val := 25) (by decide) (by decide) (by decide),
      a024812_eq (val := 32) (by decide) (by decide) (by decide),
      a024812_eq (val := 28) (by decide) (by decide) (by decide)] at h15
  omega
