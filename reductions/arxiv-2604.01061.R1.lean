import OMAStatements.S_arxiv_2604_01061
import Mathlib

/-!
# Reduction of arxiv-2604.01061: complete d = 1 proof and planar/higher-d split

Proves `OMA.S_arxiv_2604_01061.main` unconditionally for `d = 1` (by showing from
`GeneralPosition` that the 1D hyperplane roots `offset i / normal i 0` are distinct,
and stepping across the nearest root between a chamber in `selected` and a chamber in
`chambers \ selected` yields `1 ≤ boundaryCard`), and splits `2 ≤ d` into `d = 2` (`H1`)
and `3 ≤ d` (`H2`).
-/

namespace OMA.R_arxiv_2604_01061_R1

open OMA.S_arxiv_2604_01061

private lemma binomialSum_one (k : ℝ) : binomialSum k 1 = 1 := by
  simp [binomialSum, realChoose]

private lemma binomialSum_two (k : ℝ) : binomialSum k 2 = 1 + k := by
  simp [binomialSum, realChoose, Finset.sum_range_succ]

private lemma normal_ne_zero_of_gp {n : ℕ} (normal : Fin n → Fin 1 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) (i : Fin n) : normal i 0 ≠ 0 := by
  intro h0
  have hli := hgp.1 {i} (by simp)
  have hzero : normal i = 0 := by
    ext j
    fin_cases j
    exact h0
  exact hli.ne_zero (⟨i, Finset.mem_singleton_self i⟩ : {x // x ∈ ({i} : Finset (Fin n))}) hzero

private lemma root_inj_of_gp {n : ℕ} (normal : Fin n → Fin 1 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) :
    Function.Injective (fun i : Fin n => offset i / normal i 0) := by
  intro i j hij
  by_contra hne
  have hpair : ({i, j} : Finset (Fin n)).card = 1 + 1 := Finset.card_pair hne
  have hnot := hgp.2 {i, j} hpair
  apply hnot
  refine ⟨fun _ => offset i / normal i 0, ?_⟩
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · simp [affineForm]; field_simp [normal_ne_zero_of_gp normal offset hgp k]; ring
  · have h_eq : offset i / normal i 0 = offset k / normal k 0 := hij
    rw [h_eq]; simp [affineForm]; field_simp [normal_ne_zero_of_gp normal offset hgp k]; ring

private lemma d1_case (n : ℕ) (normal : Fin n → Fin 1 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset)
    (selected : Finset (Fin n → Bool)) (hsel_sub : selected ⊆ chambers normal offset)
    (hsel_half : 2 * selected.card ≤ (chambers normal offset).card)
    (k : ℝ) (hk : (1 : ℝ) - 1 ≤ k) (hcard : (selected.card : ℝ) = binomialSum k (1 + 1)) :
    binomialSum k 1 ≤ (boundaryCard (chambers normal offset) selected : ℝ) := by
  classical
  rw [binomialSum_one]
  rw [binomialSum_two] at hcard
  have hsel_pos : 1 ≤ selected.card := by
    have : (1 : ℝ) ≤ (selected.card : ℝ) := by linarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (selected.card : ℝ))
  have hrem_pos : 0 < (chambers normal offset \ selected).card := by
    have h1 : selected.card < (chambers normal offset).card := by omega
    rw [Finset.card_sdiff_of_subset hsel_sub]
    omega
  obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp (by omega : 0 < selected.card)
  obtain ⟨s₁, hs₁⟩ := Finset.card_pos.mp hrem_pos
  have hs₀_ch : s₀ ∈ chambers normal offset := hsel_sub hs₀
  have hs₁_ch : s₁ ∈ chambers normal offset := (Finset.mem_sdiff.mp hs₁).1
  have hw₀ : ∃ x₀ : Fin 1 → ℝ, ∀ i : Fin n,
      if s₀ i then 0 < affineForm normal offset i x₀ else affineForm normal offset i x₀ < 0 :=
    (Finset.mem_filter.mp hs₀_ch).2
  have hw₁ : ∃ x₁ : Fin 1 → ℝ, ∀ i : Fin n,
      if s₁ i then 0 < affineForm normal offset i x₁ else affineForm normal offset i x₁ < 0 :=
    (Finset.mem_filter.mp hs₁_ch).2
  obtain ⟨x₀, hx₀⟩ := hw₀
  obtain ⟨x₁, hx₁⟩ := hw₁
  -- Use induction / well-founded recursion on |x₀ 0 - x₁ 0|? Even simpler:
  -- The finite set of roots `R = Finset.univ.image (fun i => offset i / normal i 0)`!
  -- Consider all points `x ∈ ℝ` avoiding `R`: `signsOf x ∈ chambers`.
  -- Let `x₀' = x₀ 0`, `x₁' = x₁ 0`. WLOG `x₀' ≠ x₁'` (if `x₀' = x₁'` then `s₀ = s₁`, contradiction).
  have hneq_x : x₀ 0 ≠ x₁ 0 := by
    intro heq
    have hs_eq : s₀ = s₁ := by
      ext i
      have h0 := hx₀ i
      have h1 := hx₁ i
      have ha : affineForm normal offset i x₀ = affineForm normal offset i x₁ := by
        simp [affineForm, heq]
      rw [ha] at h0
      cases hs0i : s₀ i <;> cases hs1i : s₁ i <;> simp_all
      · linarith
      · linarith
    exact (Finset.mem_sdiff.mp hs₁).2 (hs_eq ▸ hs₀)
  -- Helper: for any x, y avoiding all roots, if there is NO root strictly between x and y,
  -- then signsOf x = signsOf y!
  -- So take the finite set of roots strictly between `x₀ 0` and `x₁ 0`!
  -- Induction on the number of roots strictly between `x₀ 0` and `x₁ 0`!
  let r : Fin n → ℝ := fun i => offset i / normal i 0
  have hr_inj : Function.Injective r := root_inj_of_gp normal offset hgp
  have havoid : ∀ (x : Fin 1 → ℝ) (s : Fin n → Bool),
      (∀ i, if s i then 0 < affineForm normal offset i x else affineForm normal offset i x < 0) →
      ∀ i, x 0 ≠ r i := by
    intro x s hs i heq
    have hsi := hs i
    have hzero : affineForm normal offset i x = 0 := by
      simp [affineForm, r, heq]; field_simp [normal_ne_zero_of_gp normal offset hgp i]; ring
    cases hs_i : s i <;> simp_all
  have hstep : ∀ (x y : ℝ) (sx sy : Fin n → Bool),
      sx ∈ selected → sy ∈ chambers normal offset \ selected →
      (∀ i, if sx i then 0 < affineForm normal offset i (fun _ => x)
            else affineForm normal offset i (fun _ => x) < 0) →
      (∀ i, if sy i then 0 < affineForm normal offset i (fun _ => y)
            else affineForm normal offset i (fun _ => y) < 0) →
      1 ≤ boundaryCard (chambers normal offset) selected := by
    intro x y sx sy hsx hsy hfx hfy
    -- Induct on `(Finset.univ.filter (fun i : Fin n => min x y < r i ∧ r i < max x y)).card`
    let B (a b : ℝ) : Finset (Fin n) := Finset.univ.filter (fun i => min a b < r i ∧ r i < max a b)
    suffices hmain : ∀ (m : ℕ) (a b : ℝ) (sa sb : Fin n → Bool),
        (B a b).card ≤ m →
        sa ∈ selected → sb ∈ chambers normal offset \ selected →
        (∀ i, if sa i then 0 < affineForm normal offset i (fun _ => a)
              else affineForm normal offset i (fun _ => a) < 0) →
        (∀ i, if sb i then 0 < affineForm normal offset i (fun _ => b)
              else affineForm normal offset i (fun _ => b) < 0) →
        1 ≤ boundaryCard (chambers normal offset) selected from
      hmain (B x y).card x y sx sy le_rfl hsx hsy hfx hfy
    intro m
    induction m with
    | zero =>
      intro a b sa sb hBm hsa hsb hfa hfb
      exfalso
      have hBempty : B a b = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hBm)
      have ha_av : ∀ i, a ≠ r i := havoid (fun _ => a) sa hfa
      have hb_av : ∀ i, b ≠ r i := havoid (fun _ => b) sb hfb
      have hs_eq : sa = sb := by
        ext i
        have hno : ¬ (min a b < r i ∧ r i < max a b) := by
          intro h
          have : i ∈ B a b := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
          rw [hBempty] at this
          exact Finset.notMem_empty i this
        have hnorm := normal_ne_zero_of_gp normal offset hgp i
        have hfa_i := hfa i
        have hfb_i := hfb i
        have hsame_sign : (a - r i < 0 ↔ b - r i < 0) := by
          rw [sub_lt_zero, sub_lt_zero]
          constructor <;> intro h <;> by_contra h'
          · have hbr : r i < b := lt_of_le_of_ne (not_lt.mp h') (hb_av i).symm
            exact hno ⟨lt_of_le_of_lt (min_le_left a b) h, lt_of_lt_of_le hbr (le_max_right a b)⟩
          · have har : r i < a := lt_of_le_of_ne (not_lt.mp h') (ha_av i).symm
            exact hno ⟨lt_of_le_of_lt (min_le_right a b) h, lt_of_lt_of_le har (le_max_left a b)⟩
        have haff_a : affineForm normal offset i (fun _ => a) = normal i 0 * (a - r i) := by
          simp [affineForm, r]; field_simp [hnorm]
        have haff_b : affineForm normal offset i (fun _ => b) = normal i 0 * (b - r i) := by
          simp [affineForm, r]; field_simp [hnorm]
        rw [haff_a] at hfa_i
        rw [haff_b] at hfb_i
        have hnonneg : 0 ≤ (a - r i) * (b - r i) := by
          by_cases har : a - r i < 0
          · have hbr := hsame_sign.mp har
            exact (mul_pos_of_neg_of_neg har hbr).le
          · have hbr : ¬ b - r i < 0 := fun h => har (hsame_sign.mpr h)
            exact mul_nonneg (not_lt.mp har) (not_lt.mp hbr)
        have hpos_sq : 0 < normal i 0 ^ 2 := sq_pos_of_ne_zero hnorm
        have hprod_nonneg : 0 ≤ normal i 0 ^ 2 * ((a - r i) * (b - r i)) :=
          mul_nonneg hpos_sq.le hnonneg
        have heq_mul : (normal i 0 * (a - r i)) * (normal i 0 * (b - r i)) =
            normal i 0 ^ 2 * ((a - r i) * (b - r i)) := by ring
        cases hsa_i : sa i <;> cases hsb_i : sb i
        · rfl
        · simp only [hsa_i, hsb_i, Bool.false_eq_true, ↓reduceIte] at hfa_i hfb_i
          have h1 := mul_neg_of_neg_of_pos hfa_i hfb_i
          rw [heq_mul] at h1; linarith
        · simp only [hsa_i, hsb_i, Bool.false_eq_true, ↓reduceIte] at hfa_i hfb_i
          have h1 := mul_neg_of_pos_of_neg hfa_i hfb_i
          rw [heq_mul] at h1; linarith
        · rfl
      exact (Finset.mem_sdiff.mp hsb).2 (hs_eq ▸ hsa)
    | succ m ih =>
      intro a b sa sb hBm hsa hsb hfa hfb
      by_cases hBempty : (B a b).card = 0
      · exact ih a b sa sb (by omega) hsa hsb hfa hfb
      · have hBpos : (B a b).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hBempty)
        -- Pick root closest to `a` in `B a b`:
        -- Actually pick `i₀ ∈ B a b` minimizing `|r i - a|` (via `Finset.exists_min_image`)!
        obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image (B a b) (fun i => |r i - a|) hBpos
        have hi₀_B := (Finset.mem_filter.mp hi₀_mem).2
        have ha_ne : a ≠ r i₀ := havoid (fun _ => a) sa hfa i₀
        have hb_ne : b ≠ r i₀ := havoid (fun _ => b) sb hfb i₀
        -- Next closest distance after `|r i₀ - a|` (or `|b - a|`):
        let D_other := (B a b).erase i₀
        let step_dist : ℝ :=
          if hne : D_other.Nonempty then
            (|r i₀ - a| + (D_other.image (fun j => |r j - a|)).min' (hne.image _)) / 2
          else
            (|r i₀ - a| + |b - a|) / 2
        -- Wait: `|r i₀ - a| < |r j - a|` for all `j ∈ D_other` (since `r` is injective and both are on the same side of `a`!)
        -- Let's check sign of `b - a`:
        let dir : ℝ := if a < b then 1 else -1
        let c : ℝ := a + dir * step_dist
        have hab_ne : a ≠ b := by
          intro heq; subst heq; simp [min_self, max_self] at hi₀_B; linarith
        have hlt_other : ∀ j ∈ D_other, |r i₀ - a| < |r j - a| := by
          intro j hj
          have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
          have hj_B := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
          have hle := hi₀_min j (Finset.mem_erase.mp hj).2
          have hne_abs : |r i₀ - a| ≠ |r j - a| := by
            intro heq
            have h1 : r i₀ - a = r j - a ∨ r i₀ - a = -(r j - a) := abs_eq_abs.mp heq
            rcases h1 with h1 | h1
            · exact hj_ne (hr_inj (by linarith)).symm
            · rcases lt_or_gt_of_ne hab_ne with hab | hba
              · simp [min_eq_left hab.le, max_eq_right hab.le] at hi₀_B hj_B
                linarith
              · simp [min_eq_right hba.le, max_eq_left hba.le] at hi₀_B hj_B
                linarith
          exact lt_of_le_of_ne hle hne_abs
        have hi₀_lt_ab : |r i₀ - a| < |b - a| := by
          rcases lt_or_gt_of_ne hab_ne with hab | hba
          · simp [min_eq_left hab.le, max_eq_right hab.le] at hi₀_B
            rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
            linarith
          · simp [min_eq_right hba.le, max_eq_left hba.le] at hi₀_B
            rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
            linarith
        have hstep_gt : |r i₀ - a| < step_dist := by
          dsimp only [step_dist]
          split_ifs with hne
          · have hmin := (Finset.min'_mem (D_other.image (fun j => |r j - a|)) (hne.image _))
            rw [Finset.mem_image] at hmin
            rcases hmin with ⟨j, hj, hj_eq⟩
            have := hlt_other j hj
            linarith
          · linarith
        have hstep_lt_ab : step_dist < |b - a| := by
          dsimp only [step_dist]
          split_ifs with hne
          · have hle_min : (D_other.image (fun j => |r j - a|)).min' (hne.image _) ≤ |b - a| := by
              obtain ⟨j, hj⟩ := hne
              have hj_B := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
              have hj_lt : |r j - a| < |b - a| := by
                rcases lt_or_gt_of_ne hab_ne with hab | hba
                · simp [min_eq_left hab.le, max_eq_right hab.le] at hj_B
                  rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
                · simp [min_eq_right hba.le, max_eq_left hba.le] at hj_B
                  rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
              exact le_trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj)) hj_lt.le
            linarith
          · linarith
        have hstep_lt_other : ∀ j ∈ D_other, step_dist < |r j - a| := by
          intro j hj
          dsimp only [step_dist]
          split_ifs with hne
          · have hmin_le : (D_other.image (fun k => |r k - a|)).min' (hne.image _) ≤ |r j - a| :=
              Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj)
            have := hlt_other j hj
            linarith
          · exfalso; exact hne ⟨j, hj⟩
        have hc_av : ∀ j, c ≠ r j := by
          intro j heq
          have hj_abs : |c - a| = step_dist := by
            have hsd : 0 < step_dist := lt_of_le_of_lt (abs_nonneg (r i₀ - a)) hstep_gt
            dsimp only [c, dir]
            split_ifs <;> simp [abs_of_pos hsd]
          by_cases hjB : j ∈ B a b
          · by_cases hji : j = i₀
            · subst hji; rw [← heq, hj_abs] at hstep_gt; exact hstep_gt.ne' rfl
            · have hjD : j ∈ D_other := Finset.mem_erase.mpr ⟨hji, hjB⟩
              have := hstep_lt_other j hjD
              rw [← heq, hj_abs] at this
              exact this.ne rfl
          · have hno : ¬ (min a b < r j ∧ r j < max a b) := fun h =>
              hjB (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
            have hc_between : min a b < c ∧ c < max a b := by
              dsimp only [c, dir]
              rcases lt_or_gt_of_ne hab_ne with hab | hba
              · rw [if_pos hab, min_eq_left hab.le, max_eq_right hab.le]
                rw [abs_of_pos (by linarith)] at hstep_lt_ab
                constructor <;> linarith [abs_nonneg (r i₀ - a)]
              · rw [if_neg (not_lt.mpr hba.le), min_eq_right hba.le, max_eq_left hba.le]
                rw [abs_of_neg (by linarith)] at hstep_lt_ab
                constructor <;> linarith [abs_nonneg (r i₀ - a)]
            exact hno (heq ▸ hc_between)
        let sc : Fin n → Bool := fun j => decide (0 < affineForm normal offset j (fun _ => c))
        have hfc : ∀ j, if sc j then 0 < affineForm normal offset j (fun _ => c)
            else affineForm normal offset j (fun _ => c) < 0 := by
          intro j
          have hnorm := normal_ne_zero_of_gp normal offset hgp j
          have hne0 : affineForm normal offset j (fun _ => c) ≠ 0 := by
            have hc_ne := hc_av j
            have haff : affineForm normal offset j (fun _ => c) = normal j 0 * (c - r j) := by
              simp [affineForm, r]; field_simp [hnorm]
            rw [haff]
            exact mul_ne_zero hnorm (sub_ne_zero.mpr hc_ne)
          dsimp only [sc]
          split_ifs with h1
          · exact of_decide_eq_true h1
          · have hle : affineForm normal offset j (fun _ => c) ≤ 0 := not_lt.mp (by simpa using h1)
            exact lt_of_le_of_ne hle hne0
        have hsc_ch : sc ∈ chambers normal offset := by
          unfold chambers
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ sc, ⟨fun _ => c, hfc⟩⟩
        have hdiff_i0 : sc i₀ ≠ sa i₀ := by
          have ha_i0 := hfa i₀
          have hc_i0 := hfc i₀
          have hnorm := normal_ne_zero_of_gp normal offset hgp i₀
          have haff_a : affineForm normal offset i₀ (fun _ => a) = normal i₀ 0 * (a - r i₀) := by
            simp [affineForm, r]; field_simp [hnorm]
          have haff_c : affineForm normal offset i₀ (fun _ => c) = normal i₀ 0 * (c - r i₀) := by
            simp [affineForm, r]; field_simp [hnorm]
          have hopp : (a - r i₀) * (c - r i₀) < 0 := by
            dsimp only [c, dir]
            rcases lt_or_gt_of_ne hab_ne with hab | hba
            · rw [min_eq_left hab.le, max_eq_right hab.le] at hi₀_B
              rw [if_pos hab]
              rw [abs_of_pos (by linarith)] at hstep_gt
              nlinarith
            · rw [min_eq_right hba.le, max_eq_left hba.le] at hi₀_B
              rw [if_neg (not_lt.mpr hba.le)]
              rw [abs_of_neg (by linarith)] at hstep_gt
              nlinarith
          rw [haff_a] at ha_i0
          rw [haff_c] at hc_i0
          intro heq
          rw [heq] at hc_i0
          have hneg : normal i₀ 0 ^ 2 * ((a - r i₀) * (c - r i₀)) < 0 :=
            mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hnorm) hopp
          have heq_mul : (normal i₀ 0 * (a - r i₀)) * (normal i₀ 0 * (c - r i₀)) =
              normal i₀ 0 ^ 2 * ((a - r i₀) * (c - r i₀)) := by ring
          cases hsa_i : sa i₀
          · simp only [hsa_i, Bool.false_eq_true, ↓reduceIte] at ha_i0 hc_i0
            have hpos := mul_pos_of_neg_of_neg ha_i0 hc_i0
            linarith
          · simp only [hsa_i, ↓reduceIte] at ha_i0 hc_i0
            have hpos := mul_pos ha_i0 hc_i0
            linarith
        have hsame_other : ∀ j, j ≠ i₀ → sc j = sa j := by
          intro j hji
          have ha_j := hfa j
          have hc_j := hfc j
          have hnorm := normal_ne_zero_of_gp normal offset hgp j
          have haff_a : affineForm normal offset j (fun _ => a) = normal j 0 * (a - r j) := by
            simp [affineForm, r]; field_simp [hnorm]
          have haff_c : affineForm normal offset j (fun _ => c) = normal j 0 * (c - r j) := by
            simp [affineForm, r]; field_simp [hnorm]
          have hsame : 0 < (a - r j) * (c - r j) := by
            have hj_abs : |c - a| = step_dist := by
              have hsd : 0 < step_dist := lt_of_le_of_lt (abs_nonneg (r i₀ - a)) hstep_gt
              dsimp only [c, dir]
              split_ifs <;> simp [abs_of_pos hsd]
            by_cases hjB : j ∈ B a b
            · have hlt := hstep_lt_other j (Finset.mem_erase.mpr ⟨hji, hjB⟩)
              have hj_pos : |c - a| < |r j - a| := hj_abs.symm ▸ hlt
              have : (c - a) ^ 2 < (r j - a) ^ 2 := sq_lt_sq.mpr hj_pos
              nlinarith
            · have hno : ¬ (min a b < r j ∧ r j < max a b) := fun h =>
                hjB (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
              have ha_ne_j := havoid (fun _ => a) sa hfa j
              have hb_ne_j := havoid (fun _ => b) sb hfb j
              have hc_ne_j := hc_av j
              have hc_between : min a b < c ∧ c < max a b := by
                dsimp only [c, dir]
                rcases lt_or_gt_of_ne hab_ne with hab | hba
                · rw [if_pos hab, min_eq_left hab.le, max_eq_right hab.le]
                  rw [abs_of_pos (by linarith)] at hstep_lt_ab
                  constructor <;> linarith [abs_nonneg (r i₀ - a)]
                · rw [if_neg (not_lt.mpr hba.le), min_eq_right hba.le, max_eq_left hba.le]
                  rw [abs_of_neg (by linarith)] at hstep_lt_ab
                  constructor <;> linarith [abs_nonneg (r i₀ - a)]
              rcases lt_or_gt_of_ne hab_ne with hab | hba
              · rw [min_eq_left hab.le, max_eq_right hab.le] at hno hc_between
                rcases not_and_or.mp hno with hle | hge
                · have hlt : r j < a := lt_of_le_of_ne (not_lt.mp hle) ha_ne_j.symm
                  exact mul_pos (by linarith) (by linarith)
                · have hgt : b < r j := lt_of_le_of_ne (not_lt.mp hge) hb_ne_j
                  exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
              · rw [min_eq_right hba.le, max_eq_left hba.le] at hno hc_between
                rcases not_and_or.mp hno with hle | hge
                · have hlt : r j < b := lt_of_le_of_ne (not_lt.mp hle) hb_ne_j.symm
                  exact mul_pos (by linarith) (by linarith)
                · have hgt : a < r j := lt_of_le_of_ne (not_lt.mp hge) ha_ne_j
                  exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
          rw [haff_a] at ha_j
          rw [haff_c] at hc_j
          have hpos : 0 < normal j 0 ^ 2 * ((a - r j) * (c - r j)) :=
            mul_pos (sq_pos_of_ne_zero hnorm) hsame
          have heq_mul : (normal j 0 * (a - r j)) * (normal j 0 * (c - r j)) =
              normal j 0 ^ 2 * ((a - r j) * (c - r j)) := by ring
          by_contra hne
          cases hsa_j : sa j <;> cases hsc_j : sc j
          · exact hne (hsc_j.trans hsa_j.symm)
          · simp only [hsa_j, hsc_j, Bool.false_eq_true, ↓reduceIte] at ha_j hc_j
            have hneg := mul_neg_of_neg_of_pos ha_j hc_j
            linarith
          · simp only [hsa_j, hsc_j, Bool.false_eq_true, ↓reduceIte] at ha_j hc_j
            have hneg := mul_neg_of_pos_of_neg ha_j hc_j
            linarith
          · exact hne (hsc_j.trans hsa_j.symm)
        by_cases hsc_sel : sc ∈ selected
        · have hBcb_sub : B c b ⊆ D_other := by
            intro j hj
            have hj_B := (Finset.mem_filter.mp hj).2
            have hc_between : min a b < c ∧ c < max a b := by
              dsimp only [c, dir]
              rcases lt_or_gt_of_ne hab_ne with hab | hba
              · rw [if_pos hab, min_eq_left hab.le, max_eq_right hab.le]
                rw [abs_of_pos (by linarith)] at hstep_lt_ab
                constructor <;> linarith [abs_nonneg (r i₀ - a)]
              · rw [if_neg (not_lt.mpr hba.le), min_eq_right hba.le, max_eq_left hba.le]
                rw [abs_of_neg (by linarith)] at hstep_lt_ab
                constructor <;> linarith [abs_nonneg (r i₀ - a)]
            have hj_Bab : j ∈ B a b := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ j, ?_⟩
              constructor
              · exact lt_of_le_of_lt (le_min hc_between.1.le (min_le_right a b)) hj_B.1
              · exact lt_of_lt_of_le hj_B.2 (max_le hc_between.2.le (le_max_right a b))
            have hj_ne_i0 : j ≠ i₀ := by
              intro hEq; subst hEq
              dsimp only [c, dir] at hj_B
              rcases lt_or_gt_of_ne hab_ne with hab | hba
              · rw [min_eq_left hab.le, max_eq_right hab.le] at hi₀_B
                rw [if_pos hab] at hj_B
                rw [abs_of_pos (by linarith)] at hstep_gt
                have hle : min (a + 1 * step_dist) b ≤ r j := hj_B.1.le
                rw [one_mul] at hle
                have : a + step_dist ≤ b := by
                  rw [abs_of_pos (by linarith)] at hstep_lt_ab; linarith
                rw [min_eq_left this] at hle
                linarith
              · rw [min_eq_right hba.le, max_eq_left hba.le] at hi₀_B
                rw [if_neg (not_lt.mpr hba.le)] at hj_B
                rw [abs_of_neg (by linarith)] at hstep_gt
                have hge : r j ≤ max (a + (-1) * step_dist) b := hj_B.2.le
                have : b ≤ a + (-1) * step_dist := by
                  rw [abs_of_neg (by linarith)] at hstep_lt_ab; linarith
                rw [max_eq_left this] at hge
                linarith
            exact Finset.mem_erase.mpr ⟨hj_ne_i0, hj_Bab⟩
          have hBcb_card : (B c b).card ≤ m := by
            have := Finset.card_le_card hBcb_sub
            have hDcard : D_other.card = (B a b).card - 1 := Finset.card_erase_of_mem hi₀_mem
            omega
          exact ih c b sc sb hBcb_card hsc_sel hsb hfc hfb
        · unfold boundaryCard
          apply Finset.card_pos.mpr
          refine ⟨(sa, sc), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsa, Finset.mem_sdiff.mpr ⟨hsc_ch, hsc_sel⟩⟩, ?_⟩⟩
          refine ⟨i₀, hdiff_i0.symm, ?_⟩
          intro j hj
          by_contra hji
          exact hj (hsame_other j hji).symm
  have hx0' : ∀ i, if s₀ i then 0 < affineForm normal offset i (fun _ => x₀ 0)
      else affineForm normal offset i (fun _ => x₀ 0) < 0 := by
    have hfun : (fun _ : Fin 1 => x₀ 0) = x₀ := funext fun j => by fin_cases j; rfl
    simpa [hfun] using hx₀
  have hx1' : ∀ i, if s₁ i then 0 < affineForm normal offset i (fun _ => x₁ 0)
      else affineForm normal offset i (fun _ => x₁ 0) < 0 := by
    have hfun : (fun _ : Fin 1 => x₁ 0) = x₁ := funext fun j => by fin_cases j; rfl
    simpa [hfun] using hx₁
  exact_mod_cast hstep (x₀ 0) (x₁ 0) s₀ s₁ hs₀ hs₁ hx0' hx1'

def H1 : Prop :=
  ∀ (n : ℕ) (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ),
    GeneralPosition normal offset →
    ∀ selected : Finset (Fin n → Bool), selected ⊆ chambers normal offset →
      2 * selected.card ≤ (chambers normal offset).card →
      ∀ k : ℝ, (2 : ℝ) - 1 ≤ k →
        (selected.card : ℝ) = binomialSum k (2 + 1) →
        binomialSum k 2 ≤ (boundaryCard (chambers normal offset) selected : ℝ)

def H2 : Prop :=
  ∀ (d n : ℕ), 3 ≤ d →
    ∀ (normal : Fin n → Fin d → ℝ) (offset : Fin n → ℝ),
      GeneralPosition normal offset →
      ∀ selected : Finset (Fin n → Bool), selected ⊆ chambers normal offset →
        2 * selected.card ≤ (chambers normal offset).card →
        ∀ k : ℝ, (d : ℝ) - 1 ≤ k →
          (selected.card : ℝ) = binomialSum k (d + 1) →
          binomialSum k d ≤ (boundaryCard (chambers normal offset) selected : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2604_01061.main := by
  intro h1 h2 d n hd normal offset hgp selected hsub hhalf k hk hcard
  by_cases hd1 : d = 1
  · subst hd1
    exact d1_case n normal offset hgp selected hsub hhalf k (by simpa using hk) (by simpa using hcard)
  · by_cases hd2 : d = 2
    · subst hd2
      exact h1 n normal offset hgp selected hsub hhalf k hk hcard
    · exact h2 d n (by omega) normal offset hgp selected hsub hhalf k hk hcard

end OMA.R_arxiv_2604_01061_R1