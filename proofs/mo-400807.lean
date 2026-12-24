import OMAStatements.S_mo_400807
import Mathlib

open OMA.S_mo_400807
open scoped Classical

namespace OMA_mo_400807_proof

section NormProps

variable {k : Type*} [Field k]

private lemma valNorm_nonneg {r : ℝ} (hr : 0 < r) (f : LaurentSeries k) :
    0 ≤ valNorm r f := by
  unfold valNorm
  split_ifs
  · exact le_rfl
  · exact le_of_lt (zpow_pos hr _)

private lemma valNorm_eq_zero_iff {r : ℝ} (hr : 0 < r) (f : LaurentSeries k) :
    valNorm r f = 0 ↔ f = 0 := by
  unfold valNorm
  split_ifs with hf
  · simp [hf]
  · simp [hf, ne_of_gt (zpow_pos hr _)]

private lemma valNorm_mul {r : ℝ} (hr : 0 < r) (f g : LaurentSeries k) :
    valNorm r (f * g) = valNorm r f * valNorm r g := by
  unfold valNorm
  by_cases hf : f = 0
  · simp [hf]
  · by_cases hg : g = 0
    · simp [hg]
    · have hfg : f * g ≠ 0 := mul_ne_zero hf hg
      simp only [hf, hg, hfg, ↓reduceIte]
      rw [HahnSeries.order_mul hf hg, zpow_add₀ (ne_of_gt hr)]

private lemma valNorm_add_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (f g : LaurentSeries k) :
    valNorm r (f + g) ≤ max (valNorm r f) (valNorm r g) := by
  by_cases hf : f = 0
  · subst hf; simp
  by_cases hg : g = 0
  · subst hg; simp
  by_cases hfg : f + g = 0
  · simp only [valNorm, hfg, ↓reduceIte]; exact le_max_of_le_left (by simp only [hf, ↓reduceIte]; exact le_of_lt (zpow_pos hr0 _))
  simp only [valNorm, hf, hg, hfg, ↓reduceIte]
  have hord : min f.order g.order ≤ (f + g).order := HahnSeries.min_order_le_order_add hfg
  rcases le_total f.order g.order with hle | hle
  · rw [min_eq_left hle] at hord
    exact le_trans (zpow_le_zpow_right_of_le_one₀ hr0 (le_of_lt hr1) hord) (le_max_left _ _)
  · rw [min_eq_right hle] at hord
    exact le_trans (zpow_le_zpow_right_of_le_one₀ hr0 (le_of_lt hr1) hord) (le_max_right _ _)

private lemma valNorm_C {r : ℝ} (c : k) :
    valNorm r (HahnSeries.C c) = if c = 0 then 0 else 1 := by
  unfold valNorm
  by_cases hc : c = 0
  · simp [hc]
  · have hne : (HahnSeries.C c : LaurentSeries k) ≠ 0 := by
      intro h
      have := congrArg (fun f : LaurentSeries k => f.coeff 0) h
      simp [HahnSeries.C_apply] at this
      exact hc this
    have hord : (HahnSeries.C c : LaurentSeries k).order = 0 := by
      rw [HahnSeries.C_apply, HahnSeries.order_single hc]
    simp [hc]

private lemma valNorm_T {r : ℝ} :
    valNorm r (HahnSeries.single (1 : ℤ) (1 : k)) = r := by
  unfold valNorm
  have hne : (HahnSeries.single (1 : ℤ) (1 : k) : LaurentSeries k) ≠ 0 := by
    intro h
    have := congrArg (fun f : LaurentSeries k => f.coeff 1) h
    simp at this
  simp [hne, HahnSeries.order_single (one_ne_zero : (1 : k) ≠ 0)]

private lemma coeff_eq_of_valNorm_lt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f g : LaurentSeries k} {j : ℤ} (h : valNorm r (f - g) < r ^ j) :
    f.coeff j = g.coeff j := by
  by_contra hne
  have hsub : f - g ≠ 0 := by
    intro h0; apply hne
    have := congrArg (fun p : LaurentSeries k => p.coeff j) h0
    simpa [sub_eq_zero] using this
  have hord : (f - g).order ≤ j := HahnSeries.order_le_of_coeff_ne_zero (sub_ne_zero.mpr hne)
  have hle : r ^ j ≤ valNorm r (f - g) := by
    simp only [valNorm, hsub, ↓reduceIte]
    exact zpow_le_zpow_right_of_le_one₀ hr0 (le_of_lt hr1) hord
  exact not_lt_of_ge hle h

private lemma valNorm_complete {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (u : ℕ → LaurentSeries k) (hu : IsValCauchy r u) :
    ∃ L : LaurentSeries k, ValTendsto r u L := by
  have hM : ∀ j : ℤ, ∃ K : ℕ, ∀ m n : ℕ, K ≤ m → K ≤ n → ∀ i : ℤ, i ≤ j → (u m).coeff i = (u n).coeff i := by
    intro j
    obtain ⟨K, hK⟩ := hu (r ^ j) (zpow_pos hr0 j)
    refine ⟨K, fun m n hm hn i hi => ?_⟩
    have hlt := hK m n hm hn
    have hle : r ^ j ≤ r ^ i := zpow_le_zpow_right_of_le_one₀ hr0 (le_of_lt hr1) hi
    exact coeff_eq_of_valNorm_lt hr0 hr1 (lt_of_lt_of_le hlt hle)
  let K : ℤ → ℕ := fun j => (hM j).choose
  have hK_spec : ∀ j m n, K j ≤ m → K j ≤ n → ∀ i ≤ j, (u m).coeff i = (u n).coeff i :=
    fun j => (hM j).choose_spec
  let b : ℤ → k := fun j => (u (K j)).coeff j
  have hb_eq : ∀ (j : ℤ) (n : ℕ), K j ≤ n → (u n).coeff j = b j :=
    fun j n hn => hK_spec j n (K j) hn le_rfl j le_rfl
  have hbdd : ∃ B : ℤ, ∀ j : ℤ, j < B → b j = 0 := by
    obtain ⟨K0, hK0⟩ := hu 1 one_pos
    have hB0 : ∃ B0 : ℤ, ∀ j : ℤ, j < B0 → (u K0).coeff j = 0 := by
      by_cases h0 : u K0 = 0
      · exact ⟨0, fun j _ => by simp [h0]⟩
      · exact ⟨(u K0).order, fun j hj => by
          by_contra hne
          exact not_le_of_gt hj (HahnSeries.order_le_of_coeff_ne_zero hne)⟩
    obtain ⟨B0, hB0⟩ := hB0
    refine ⟨min B0 0, fun j hj => ?_⟩
    have hjB0 : j < B0 := lt_of_lt_of_le hj (min_le_left _ _)
    have hj0 : j < 0 := lt_of_lt_of_le hj (min_le_right _ _)
    let n := max K0 (K j)
    have h1 : b j = (u n).coeff j := (hb_eq j n (le_max_right _ _)).symm
    have h2 : (u n).coeff j = (u K0).coeff j := by
      have hlt : valNorm r (u n - u K0) < r ^ j :=
        lt_of_lt_of_le (hK0 n K0 (le_max_left _ _) le_rfl) (by
          rw [show (1 : ℝ) = r ^ (0 : ℤ) by simp]
          exact zpow_le_zpow_right_of_le_one₀ hr0 (le_of_lt hr1) (le_of_lt hj0))
      exact coeff_eq_of_valNorm_lt hr0 hr1 hlt
    rw [h1, h2, hB0 j hjB0]
  obtain ⟨B, hB⟩ := hbdd
  let L : LaurentSeries k :=
    { coeff := b
      isPWO_support' := ((bddBelow_Ici : BddBelow (Set.Ici B)).isWF).isPWO.mono (fun j hj => by
        by_contra hlt
        exact hj (hB j (lt_of_not_ge hlt))) }
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨m : ℕ, hm⟩ := exists_pow_lt_of_lt_one hε hr1
  refine ⟨K m, fun n hn => ?_⟩
  by_cases h0 : u n - L = 0
  · simpa [valNorm, h0] using hε
  · have hlt_m : (m : ℤ) < (u n - L).order := by
      by_contra hle
      push Not at hle
      have hne : (u n - L).coeff (u n - L).order ≠ 0 := (HahnSeries.coeff_order_eq_zero.not.mpr h0)
      apply hne
      change (u n).coeff (u n - L).order - b (u n - L).order = 0
      apply sub_eq_zero.mpr
      have h1 : (u n).coeff (u n - L).order = (u (max n (K (u n - L).order))).coeff (u n - L).order :=
        hK_spec m n (max n (K (u n - L).order)) hn (le_trans hn (le_max_left _ _)) _ hle
      have h2 : (u (max n (K (u n - L).order))).coeff (u n - L).order = b (u n - L).order :=
        hb_eq (u n - L).order _ (le_max_right _ _)
      exact h1.trans h2
    have hle_val : valNorm r (u n - L) ≤ r ^ (m : ℤ) := by
      simp only [valNorm, h0, ↓reduceIte]
      exact zpow_le_zpow_right_of_le_one₀ hr0 (le_of_lt hr1) (le_of_lt hlt_m)
    exact lt_of_le_of_lt hle_val (by simpa using hm)

private lemma isBerkovich_of_bounds {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IsBerkovichLaurentNorm (k := k) r :=
  ⟨valNorm_nonneg hr0, valNorm_eq_zero_iff hr0, valNorm_mul hr0,
   valNorm_add_le hr0 hr1, valNorm_C, valNorm_T, valNorm_complete hr0 hr1⟩

private def IsNonneg (f : LaurentSeries k) : Prop :=
  ∀ i : ℤ, i < 0 → f.coeff i = 0

private lemma isNonneg_iff_order (f : LaurentSeries k) :
    IsNonneg f ↔ f = 0 ∨ 0 ≤ f.order := by
  constructor
  · intro hf
    by_cases h0 : f = 0
    · exact Or.inl h0
    · right
      by_contra hlt
      exact (HahnSeries.coeff_order_eq_zero.not.mpr h0) (hf f.order (lt_of_not_ge hlt))
  · rintro (rfl | hord) i hi
    · simp
    · by_contra hne
      exact not_le_of_gt hi (le_trans hord (HahnSeries.order_le_of_coeff_ne_zero hne))

private lemma isNonneg_one : IsNonneg (1 : LaurentSeries k) := fun i hi =>
  by rw [HahnSeries.coeff_one, if_neg (ne_of_lt hi)]

private lemma isNonneg_add {p q : LaurentSeries k} (hp : IsNonneg p) (hq : IsNonneg q) :
    IsNonneg (p + q) := fun i hi => by
  rw [HahnSeries.coeff_add, hp i hi, hq i hi, add_zero]

private lemma isNonneg_mul {p q : LaurentSeries k} (hp : IsNonneg p) (hq : IsNonneg q) :
    IsNonneg (p * q) := fun i hi => by
  rw [HahnSeries.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨a, b⟩ hab
  rw [Finset.mem_antidiagonal] at hab
  by_cases ha : a < 0
  · simp [hp a ha]
  · have hb : b < 0 := by omega
    simp [hq b hb]

private lemma isNonneg_pow {p : LaurentSeries k} (hp : IsNonneg p) (t : ℕ) :
    IsNonneg (p ^ t) := by
  induction t with
  | zero => exact isNonneg_one
  | succ t ih => rw [pow_succ]; exact isNonneg_mul ih hp

private lemma coeff_mul_nonneg {p q : LaurentSeries k} (hp : IsNonneg p) (hq : IsNonneg q)
    {j : ℤ} (_hj : 0 ≤ j) :
    (p * q).coeff j = ∑ a ∈ (Finset.Icc (0 : ℤ) j).image (fun a => (a, j - a)),
      p.coeff a.1 * q.coeff a.2 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    by_contra hnot
    simp only [Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq] at hnot
    have : a < 0 ∨ b < 0 := by
      by_contra hnn; push Not at hnn
      exact hnot ⟨a, ⟨hnn.1, by omega⟩, rfl, by omega⟩
    rcases this with ha | hb
    · exact absurd (hp a ha) (Function.mem_support.mp hab.1)
    · exact absurd (hq b hb) (Function.mem_support.mp hab.2.1)
  · rintro ⟨a, b⟩ hmem
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq,
      Finset.mem_antidiagonal] at hmem
    obtain ⟨⟨a₀, ⟨_, _⟩, rfl, rfl⟩, hnot⟩ := hmem
    by_cases h1 : p.coeff a₀ = 0
    · simp [h1]
    · by_cases h2 : q.coeff (j - a₀) = 0
      · simp [h2]
      · exact (hnot ⟨Function.mem_support.mpr h1, Function.mem_support.mpr h2, by omega⟩).elim

private lemma coeff_pow_zero {p : LaurentSeries k} (hp : IsNonneg p) (t : ℕ) :
    (p ^ t).coeff 0 = (p.coeff 0) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, coeff_mul_nonneg (isNonneg_pow hp t) hp le_rfl]
    simp [ih, pow_succ]

private lemma coeff_pow_agree {p q : LaurentSeries k} (hp : IsNonneg p) (hq : IsNonneg q)
    {n : ℤ} (hagree : ∀ j : ℤ, j ≤ n → p.coeff j = q.coeff j) (t : ℕ) :
    ∀ j : ℤ, j ≤ n → (p ^ t).coeff j = (q ^ t).coeff j := by
  induction t with
  | zero => intro _ _; rfl
  | succ t ih =>
    intro j hj
    by_cases hneg : j < 0
    · rw [pow_succ, pow_succ, isNonneg_mul (isNonneg_pow hp t) hp j hneg,
        isNonneg_mul (isNonneg_pow hq t) hq j hneg]
    · rw [pow_succ, pow_succ, coeff_mul_nonneg (isNonneg_pow hp t) hp (le_of_not_gt hneg),
        coeff_mul_nonneg (isNonneg_pow hq t) hq (le_of_not_gt hneg)]
      apply Finset.sum_congr rfl
      rintro ⟨a, b⟩ hab
      simp only [Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq] at hab
      obtain ⟨a₀, ⟨ha0, haj⟩, rfl, rfl⟩ := hab
      rw [ih a₀ (by omega), hagree (j - a₀) (by omega)]

private lemma order_pow_nonneg {p : LaurentSeries k} (hp : IsNonneg p) (t : ℕ) :
    IsNonneg (p ^ t) := isNonneg_pow hp t

private lemma coeff_pow_lt_zero {p : LaurentSeries k} (hp : IsNonneg p) (t : ℕ)
    {i : ℤ} (hi : i < 0) : (p ^ t).coeff i = 0 := isNonneg_pow hp t i hi

private lemma exists_nth_root_one_add {k : Type*} [Field k] [CharZero k]
    {f : LaurentSeries k} (hf : ∀ i : ℤ, i ≤ 0 → f.coeff i = 0) (m : ℕ) (hm : 0 < m) :
    ∃ g : LaurentSeries k, g ^ m = 1 + f := by
  let step : (n : ℕ) → { g : LaurentSeries k // IsNonneg g ∧ g.coeff 0 = 1 ∧
      ∀ i : ℤ, i ≤ n → (g ^ m - (1 + f)).coeff i = 0 } →
      { g : LaurentSeries k // IsNonneg g ∧ g.coeff 0 = 1 ∧
        ∀ i : ℤ, i ≤ (n + 1 : ℕ) → (g ^ m - (1 + f)).coeff i = 0 } :=
    fun n x =>
      let g := x.1; let hgnn := x.2.1; let hg0 := x.2.2.1; let hg := x.2.2.2
      let err : k := (g ^ m - (1 + f)).coeff (n + 1 : ℤ)
      let δ : LaurentSeries k := HahnSeries.single (n + 1 : ℤ) (-err / (m : k))
      let g' : LaurentSeries k := g + δ
      have hδ_lt : ∀ i : ℤ, i < (n + 1 : ℤ) → δ.coeff i = 0 := fun i hi =>
        HahnSeries.coeff_single_of_ne (ne_of_lt hi)
      have hδnn : IsNonneg δ := fun i hi => hδ_lt i (by omega)
      have hg'nn : IsNonneg g' := isNonneg_add hgnn hδnn
      have hg'0 : g'.coeff 0 = 1 := by
        change g.coeff 0 + δ.coeff 0 = 1
        rw [hg0, hδ_lt 0 (by omega), add_zero]
      have hg'_pow : ∀ i : ℤ, i ≤ (n + 1 : ℕ) → (g' ^ m - (1 + f)).coeff i = 0 := by
        intro i hi
        have hexp : g' ^ m = g ^ m + HahnSeries.C (m : k) * (g ^ (m - 1) * δ) +
            ∑ j ∈ Finset.Icc 2 m, HahnSeries.C (Nat.choose m j : k) * (g ^ (m - j) * δ ^ j) := by
          rw [show g' = δ + g from add_comm g δ, add_pow]
          have hsplit : Finset.range (m + 1) = insert 0 (insert 1 (Finset.Icc 2 m)) := by
            ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          simp only [pow_zero, one_mul, tsub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
            pow_one, Nat.choose_one_right]
          rw [show HahnSeries.C (m : k) = (m : LaurentSeries k) from map_natCast HahnSeries.C m]
          have h2 : ∀ j ∈ Finset.Icc 2 m, δ ^ j * g ^ (m - j) * (m.choose j : LaurentSeries k) =
              HahnSeries.C (m.choose j : k) * (g ^ (m - j) * δ ^ j) := by
            intro j _
            rw [map_natCast]; ring
          rw [Finset.sum_congr rfl h2]
          ring
        have hδ_pow_lt : ∀ (t : ℕ) (x : ℤ), x < (t : ℤ) * (n + 1 : ℤ) → (δ ^ t).coeff x = 0 := by
          intro t
          induction t with
          | zero => intro x hx; rw [pow_zero, HahnSeries.coeff_one, if_neg (by omega)]
          | succ t iht =>
            intro x hx
            rw [pow_succ, HahnSeries.coeff_mul]
            apply Finset.sum_eq_zero
            rintro ⟨a, b⟩ hab
            rw [Finset.mem_antidiagonal] at hab
            by_cases ha : a < (t : ℤ) * (n + 1 : ℤ)
            · simp [iht a ha]
            · have hb : b < (n + 1 : ℤ) := by push_cast at hx; linarith
              simp [hδ_lt b hb]
        have hsum_zero : (∑ j ∈ Finset.Icc 2 m, HahnSeries.C (Nat.choose m j : k) * (g ^ (m - j) * δ ^ j)).coeff i = 0 := by
          rw [HahnSeries.coeff_sum]
          apply Finset.sum_eq_zero
          intro j hj
          have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
          rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
          have hc0 : (g ^ (m - j) * δ ^ j).coeff i = 0 := by
            rw [HahnSeries.coeff_mul]
            apply Finset.sum_eq_zero
            rintro ⟨a, b⟩ hab
            rw [Finset.mem_antidiagonal] at hab
            by_cases ha : a < 0
            · exact mul_eq_zero_of_left (isNonneg_pow hgnn (m - j) a ha) _
            · have : (0 : ℤ) ≤ a := le_of_not_gt ha
              have hsum : a + b = i := hab.2.2
              have hj2' : (2 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj2
              have hn0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
              have hb : b < (j : ℤ) * (n + 1 : ℤ) := by push_cast at hi; nlinarith
              simp [hδ_pow_lt j b hb]
          simp [hc0]
        have hlin : (HahnSeries.C (m : k) * (g ^ (m - 1) * δ)).coeff i =
            if i = (n + 1 : ℤ) then -err else 0 := by
          rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
          have hmul_c : (g ^ (m - 1) * δ).coeff i =
              (g ^ (m - 1)).coeff (i - (n + 1 : ℤ)) * (-err / (m : k)) := by
            simp [δ, HahnSeries.coeff_mul_single]
          rw [hmul_c]
          by_cases he : i = (n + 1 : ℤ)
          · subst he
            simp only [sub_self, ↓reduceIte]
            have hc1 : (g ^ (m - 1)).coeff 0 = 1 := by
              rw [coeff_pow_zero hgnn (m - 1), hg0, one_pow]
            rw [hc1, one_mul]
            have hm_ne : (m : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hm_ne]
          · simp only [he, ↓reduceIte]
            rw [isNonneg_pow hgnn (m - 1) _ (by omega)]
            simp
        have hrew : g' ^ m - (1 + f) = (g ^ m - (1 + f)) + HahnSeries.C (m : k) * (g ^ (m - 1) * δ) +
            ∑ j ∈ Finset.Icc 2 m, HahnSeries.C (Nat.choose m j : k) * (g ^ (m - j) * δ ^ j) := by
          rw [hexp]; abel
        rw [hrew, HahnSeries.coeff_add, HahnSeries.coeff_add, hsum_zero, add_zero, hlin]
        by_cases he : i = (n + 1 : ℤ)
        · subst he; simp [err]
        · simp only [he, ↓reduceIte, add_zero]
          exact hg i (by omega)
      ⟨g', hg'nn, hg'0, hg'_pow⟩
  let seq : (n : ℕ) → { g : LaurentSeries k // IsNonneg g ∧ g.coeff 0 = 1 ∧
      ∀ i : ℤ, i ≤ n → (g ^ m - (1 + f)).coeff i = 0 } :=
    Nat.rec
      ⟨1, isNonneg_one, by simp, fun i hi => by
        rw [show (1 : LaurentSeries k) ^ m - (1 + f) = -f by simp, HahnSeries.coeff_neg,
          hf i (by omega), neg_zero]⟩
      step
  let a : ℤ → k := fun i => if i < 0 then 0 else (seq i.toNat).1.coeff i
  let g : LaurentSeries k :=
    { coeff := a
      isPWO_support' := ((bddBelow_Ici : BddBelow (Set.Ici (0 : ℤ))).isWF).isPWO.mono (fun i hi => by
        by_contra hlt; rw [Set.mem_Ici] at hlt; exact hi (by simp [a, lt_of_not_ge hlt])) }
  have hgnn : IsNonneg g := fun i hi => by simp [g, a, hi]
  have hseq_agree : ∀ (n : ℕ) (i : ℤ), i ≤ n → (seq n).1.coeff i = g.coeff i := by
    intro n
    induction n with
    | zero =>
      intro i hi
      by_cases hneg : i < 0
      · simp [g, a, hneg, seq, HahnSeries.coeff_one, ne_of_lt hneg]
      · have hi0 : i = 0 := by omega
        subst hi0; simp [g, a]
    | succ n ih =>
      intro i hi
      by_cases he : i = (n + 1 : ℤ)
      · subst he; simp only [g, a, show ¬ ((n : ℤ) + 1 < 0) by omega, ↓reduceIte]; rfl
      · have hle : i ≤ (n : ℤ) := by omega
        have hdiff : (seq (n + 1)).1.coeff i = (seq n).1.coeff i := by
          rw [show seq (n + 1) = step n (seq n) from rfl]
          change ((seq n).1 + HahnSeries.single (n + 1 : ℤ) _).coeff i = (seq n).1.coeff i
          rw [HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne (by omega), add_zero]
        rw [hdiff, ih i hle]
  refine ⟨g, ?_⟩
  ext i
  by_cases hneg : i < 0
  · rw [isNonneg_pow hgnn m i hneg, HahnSeries.coeff_add,
      HahnSeries.coeff_one, if_neg (ne_of_lt hneg), hf i (by omega), add_zero]
  · let n := i.toNat
    have hi_eq : (n : ℤ) = i := Int.toNat_of_nonneg (le_of_not_gt hneg)
    have hpow := coeff_pow_agree hgnn (seq n).2.1
      (fun j hj => (hseq_agree n j hj).symm) m i (by omega)
    have hzero := (seq n).2.2.2 i (by omega)
    rw [HahnSeries.coeff_sub, sub_eq_zero] at hzero
    rw [hpow, hzero]

private lemma exists_nth_root_of_nonneg_nonzero_const {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {h : LaurentSeries k} (hh : IsNonneg h) (hc : h.coeff 0 ≠ 0) (m : ℕ) (hm : 0 < m) :
    ∃ g : LaurentSeries k, g ^ m = h := by
  have hpoly_nat : (Polynomial.X ^ m - Polynomial.C (h.coeff 0)).natDegree = m := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow m
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact hm
  have hpoly : (Polynomial.X ^ m - Polynomial.C (h.coeff 0)).degree ≠ 0 := by
    have hne0 : Polynomial.X ^ m - Polynomial.C (h.coeff 0) ≠ 0 := by
      intro he; rw [he, Polynomial.natDegree_zero] at hpoly_nat; omega
    rw [Polynomial.degree_eq_natDegree hne0, hpoly_nat]
    exact_mod_cast hm.ne'
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (Polynomial.X ^ m - Polynomial.C (h.coeff 0)) hpoly
  have hwm : w ^ m = h.coeff 0 := by
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hw
    exact hw
  have hw0 : w ≠ 0 := by intro he; subst he; simp [hm.ne'] at hwm; exact hc hwm.symm
  let f : LaurentSeries k := HahnSeries.C w⁻¹ ^ m * h - 1
  have hf_zero : ∀ i : ℤ, i ≤ 0 → f.coeff i = 0 := by
    intro i hi
    dsimp only [f]
    rw [← map_pow, HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
    by_cases hneg : i < 0
    · rw [hh i hneg, mul_zero, HahnSeries.coeff_one, if_neg (by omega), sub_zero]
    · have hi0 : i = 0 := by omega
      subst hi0
      rw [HahnSeries.coeff_one, if_pos rfl, ← hwm, inv_pow, inv_mul_cancel₀ (pow_ne_zero m hw0), sub_self]
  obtain ⟨u, hu⟩ := exists_nth_root_one_add hf_zero m hm
  refine ⟨HahnSeries.C w * u, ?_⟩
  rw [mul_pow, hu]
  have hmul : (HahnSeries.C w : LaurentSeries k) ^ m * (1 + f) = h := by
    change (HahnSeries.C w : LaurentSeries k) ^ m * (1 + ((HahnSeries.C w⁻¹ : LaurentSeries k) ^ m * h - 1)) = h
    rw [add_sub_cancel, ← mul_assoc, ← mul_pow, ← map_mul, mul_inv_cancel₀ hw0, map_one, one_pow, one_mul]
  exact hmul

private lemma isNonneg_iff_nth_roots {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (f : LaurentSeries k) :
    IsNonneg f ↔
      (∀ m : ℕ, 2 ≤ m → ∃ g : LaurentSeries k, g ^ m = 1 + f) ∨
      (∀ m : ℕ, 2 ≤ m → ∃ g : LaurentSeries k, g ^ m = 2 + f) := by
  constructor
  · intro hf
    by_cases h1 : (1 + f).coeff 0 ≠ 0
    · left; intro m hm
      exact exists_nth_root_of_nonneg_nonzero_const (isNonneg_add isNonneg_one hf) h1 m (by omega)
    · right; intro m hm
      push Not at h1
      have h2eq : (2 : LaurentSeries k) = 1 + 1 := by norm_num
      have h2 : (2 + f).coeff 0 ≠ 0 := by
        have hdiff : (2 + f).coeff 0 - (1 + f).coeff 0 = 1 := by
          rw [h2eq, add_assoc, HahnSeries.coeff_add, HahnSeries.coeff_add]
          simp [HahnSeries.coeff_one]
        rw [h1, sub_zero] at hdiff
        rw [hdiff]; exact one_ne_zero
      exact exists_nth_root_of_nonneg_nonzero_const
        (isNonneg_add (h2eq ▸ isNonneg_add isNonneg_one isNonneg_one) hf)
        h2 m (by omega)
  · intro hor
    by_contra hnot
    have hf0 : f ≠ 0 := fun he => hnot (by subst he; intro i _; simp)
    have hford : f.order < 0 := by
      by_contra hge
      exact hnot ((isNonneg_iff_order f).mpr (Or.inr (le_of_not_gt hge)))
    let m : ℕ := f.order.natAbs + 1
    have hm2 : 2 ≤ m := by omega
    have hno_root : ∀ (c : k), c ≠ 0 → ¬ ∃ g : LaurentSeries k, g ^ m = HahnSeries.C c + f := by
      intro c hc ⟨g, hg⟩
      have hcf_ord : (HahnSeries.C c : LaurentSeries k).coeff f.order = 0 := by
        rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (ne_of_lt hford)]
      have hc_add_ne : HahnSeries.C c + f ≠ 0 := by
        intro h0
        have := congrArg (fun p : LaurentSeries k => p.coeff f.order) h0
        rw [HahnSeries.coeff_add, hcf_ord, zero_add, HahnSeries.coeff_zero] at this
        exact (HahnSeries.coeff_order_eq_zero.not.mpr hf0) this
      have hord_c : (HahnSeries.C c + f).order = f.order := by
        apply le_antisymm
        · apply HahnSeries.order_le_of_coeff_ne_zero
          rw [HahnSeries.coeff_add, hcf_ord, zero_add]
          exact HahnSeries.coeff_order_eq_zero.not.mpr hf0
        · have hc_ord : (HahnSeries.C c : LaurentSeries k).order = 0 := by
            rw [HahnSeries.C_apply, HahnSeries.order_single hc]
          have hmin := HahnSeries.min_order_le_order_add (x := HahnSeries.C c) (y := f) hc_add_ne
          rw [hc_ord, min_eq_right (le_of_lt hford)] at hmin
          exact hmin
      have hg0 : g ≠ 0 := by
        intro he; subst he; simp [show m ≠ 0 by omega] at hg
        exact hc_add_ne hg.symm
      have hpow_ord : ∀ t : ℕ, (g ^ t).order = (t : ℤ) * g.order := by
        intro t; induction t with
        | zero => simp [HahnSeries.order_one]
        | succ t iht =>
          rw [pow_succ, HahnSeries.order_mul (pow_ne_zero t hg0) hg0, iht]
          push_cast; ring
      have heq_ord : (m : ℤ) * g.order = f.order := by
        rw [← hpow_ord m, hg, hord_c]
      have hg_neg : g.order < 0 := by
        by_contra hge
        have : 0 ≤ (m : ℤ) * g.order := mul_nonneg (Int.natCast_nonneg m) (le_of_not_gt hge)
        omega
      have hpos : 0 < (-g.order).toNat := by omega
      have hmul_abs : m * (-g.order).toNat = f.order.natAbs := by
        have h1 : ((m * (-g.order).toNat : ℕ) : ℤ) = (f.order.natAbs : ℤ) := by
          push_cast
          rw [Int.toNat_of_nonneg (by omega), abs_of_neg hford]
          linarith
        exact_mod_cast h1
      have hge_m : m ≤ f.order.natAbs := by
        calc m = m * 1 := by omega
          _ ≤ m * (-g.order).toNat := Nat.mul_le_mul_left m hpos
          _ = f.order.natAbs := hmul_abs
      omega
    rcases hor with h1 | h2
    · exact hno_root 1 one_ne_zero (by simpa using h1 m hm2)
    · exact hno_root 2 (by norm_num) (by
        obtain ⟨g, hg⟩ := h2 m hm2
        exact ⟨g, by rw [show HahnSeries.C (2 : k) = (2 : LaurentSeries k) from map_ofNat HahnSeries.C 2]; exact hg⟩)

private lemma algEquiv_preserves_isNonneg {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (φ : LaurentSeries k ≃ₐ[k] LaurentSeries k) (f : LaurentSeries k) :
    IsNonneg (φ f) ↔ IsNonneg f := by
  have hfwd : ∀ (ψ : LaurentSeries k ≃ₐ[k] LaurentSeries k) (p : LaurentSeries k),
      IsNonneg p → IsNonneg (ψ p) := by
    intro ψ p hp
    rw [isNonneg_iff_nth_roots] at hp ⊢
    rcases hp with h1 | h2
    · left; intro m hm; obtain ⟨g, hg⟩ := h1 m hm
      exact ⟨ψ g, by simpa [map_pow, map_add, map_one] using congrArg ψ hg⟩
    · right; intro m hm; obtain ⟨g, hg⟩ := h2 m hm
      exact ⟨ψ g, by simpa [map_pow, map_add, map_ofNat] using congrArg ψ hg⟩
  exact ⟨fun h => by simpa using hfwd φ.symm (φ f) h, hfwd φ f⟩

private lemma algEquiv_order_T {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (φ : LaurentSeries k ≃ₐ[k] LaurentSeries k) :
    (φ (HahnSeries.single (1 : ℤ) (1 : k))).order = 1 := by
  let T : LaurentSeries k := HahnSeries.single (1 : ℤ) (1 : k)
  have hT_ne : T ≠ 0 := by
    intro h; have := congrArg (fun p : LaurentSeries k => p.coeff 1) h; simp [T] at this
  have hφT_ne : φ T ≠ 0 := (map_ne_zero φ).mpr hT_ne
  have hT_ord : T.order = 1 := HahnSeries.order_single (one_ne_zero : (1 : k) ≠ 0)
  have hpos_iff : ∀ f : LaurentSeries k, (f = 0 ∨ 0 < f.order) ↔
      IsNonneg f ∧ ¬ (f ≠ 0 ∧ IsNonneg f⁻¹) := by
    intro f
    constructor
    · rintro (rfl | hpos)
      · exact ⟨fun _ _ => rfl, fun ⟨h, _⟩ => h rfl⟩
      · refine ⟨(isNonneg_iff_order f).mpr (Or.inr (le_of_lt hpos)), fun ⟨hne, hinv⟩ => ?_⟩
        have hinv_ord : 0 ≤ f⁻¹.order := (isNonneg_iff_order f⁻¹).mp hinv |>.resolve_left (inv_ne_zero hne)
        have hmul : f.order + f⁻¹.order = 0 := by
          rw [← HahnSeries.order_mul hne (inv_ne_zero hne), mul_inv_cancel₀ hne, HahnSeries.order_one]
        omega
    · rintro ⟨hnn, hnot⟩
      by_cases hf0 : f = 0
      · exact Or.inl hf0
      · right
        have hge : 0 ≤ f.order := (isNonneg_iff_order f).mp hnn |>.resolve_left hf0
        by_contra hle
        have hord0 : f.order = 0 := by omega
        apply hnot
        refine ⟨hf0, (isNonneg_iff_order f⁻¹).mpr (Or.inr ?_)⟩
        have hmul : f.order + f⁻¹.order = 0 := by
          rw [← HahnSeries.order_mul hf0 (inv_ne_zero hf0), mul_inv_cancel₀ hf0, HahnSeries.order_one]
        omega
  have hpos_pres : ∀ (ψ : LaurentSeries k ≃ₐ[k] LaurentSeries k) (f : LaurentSeries k),
      (f = 0 ∨ 0 < f.order) → (ψ f = 0 ∨ 0 < (ψ f).order) := by
    intro ψ f hf
    rw [hpos_iff] at hf ⊢
    refine ⟨(algEquiv_preserves_isNonneg ψ f).mpr hf.1, fun ⟨hne, hinv⟩ => hf.2 ?_⟩
    have hf0 : f ≠ 0 := fun h0 => hne (by simp [h0])
    refine ⟨hf0, (algEquiv_preserves_isNonneg ψ f⁻¹).mp ?_⟩
    simpa [map_inv₀] using hinv
  have hφT_pos : 0 < (φ T).order :=
    (hpos_pres φ T (Or.inr (by rw [hT_ord]; norm_num))).resolve_left hφT_ne
  by_contra hne1
  have hge2 : 2 ≤ (φ T).order := by change (φ T).order ≠ 1 at hne1; omega
  let a : LaurentSeries k := T
  let b : LaurentSeries k := φ T * T⁻¹
  have hb_ord : b.order = (φ T).order - 1 := by
    have hTinv_ne : T⁻¹ ≠ 0 := inv_ne_zero hT_ne
    have hTinv_ord : T⁻¹.order = -1 := by
      have := HahnSeries.order_mul hT_ne hTinv_ne
      rw [mul_inv_cancel₀ hT_ne, HahnSeries.order_one, hT_ord] at this; omega
    rw [HahnSeries.order_mul hφT_ne hTinv_ne, hTinv_ord]; omega
  have hb_pos : 0 < b.order := by omega
  have hfac : T = φ.symm a * φ.symm b := by
    rw [← map_mul, show a * b = φ T by
      dsimp only [a, b]; rw [mul_comm (φ T) T⁻¹, ← mul_assoc, mul_inv_cancel₀ hT_ne, one_mul]]
    simp
  have ha_pos : 0 < (φ.symm a).order :=
    (hpos_pres φ.symm a (Or.inr (by change 0 < T.order; rw [hT_ord]; norm_num))).resolve_left ((map_ne_zero φ.symm).mpr hT_ne)
  have hb_ne : b ≠ 0 := mul_ne_zero hφT_ne (inv_ne_zero hT_ne)
  have hb'_pos : 0 < (φ.symm b).order :=
    (hpos_pres φ.symm b (Or.inr hb_pos)).resolve_left ((map_ne_zero φ.symm).mpr hb_ne)
  have hmul_ord : T.order = (φ.symm a).order + (φ.symm b).order := by
    rw [hfac, HahnSeries.order_mul ((map_ne_zero φ.symm).mpr hT_ne) ((map_ne_zero φ.symm).mpr hb_ne)]
  omega

end NormProps

end OMA_mo_400807_proof

theorem OMA.solution : type_of% @OMA.S_mo_400807.main := by
  intro k _ _ _ r s hr hrs hs
  have hr1 : r < 1 := lt_trans hrs hs
  have hs0 : 0 < s := lt_trans hr hrs
  refine ⟨OMA_mo_400807_proof.isBerkovich_of_bounds hr hr1,
    OMA_mo_400807_proof.isBerkovich_of_bounds hs0 hs, ?_, ?_, ?_⟩
  · refine ⟨fun p q => ?_⟩
    apply PrimeSpectrum.ext
    have hp : p.asIdeal = ⊥ := (Ideal.eq_bot_or_top p.asIdeal).resolve_right p.isPrime.ne_top
    have hq : q.asIdeal = ⊥ := (Ideal.eq_bot_or_top q.asIdeal).resolve_right q.isPrime.ne_top
    rw [hp, hq]
  · exact ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
  · rintro φ ⟨C, hC⟩
    let T : LaurentSeries k := HahnSeries.single (1 : ℤ) (1 : k)
    have hT_ne : T ≠ 0 := by
      intro h; have := congrArg (fun p : LaurentSeries k => p.coeff 1) h; simp [T] at this
    have hφT_ord : (φ T).order = 1 := OMA_mo_400807_proof.algEquiv_order_T φ
    have hnorm_T : valNorm r T = r := OMA_mo_400807_proof.valNorm_T
    have hnorm_φT : valNorm s (φ T) = s := by
      have hne : φ T ≠ 0 := (map_ne_zero φ).mpr hT_ne
      simp [valNorm, hne, hφT_ord]
    have hpow : ∀ m : ℕ, s ^ m ≤ C * r ^ m := by
      intro m
      have h := hC (T ^ m)
      have hL : valNorm s (φ (T ^ m)) = s ^ m := by
        clear h; rw [map_pow]
        induction m with
        | zero => simp [valNorm, HahnSeries.order_one]
        | succ m ih =>
          rw [pow_succ, OMA_mo_400807_proof.valNorm_mul hs0, ih, hnorm_φT, pow_succ]
      have hR : valNorm r (T ^ m) = r ^ m := by
        clear h hL
        induction m with
        | zero => simp [valNorm, HahnSeries.order_one]
        | succ m ih =>
          rw [pow_succ, OMA_mo_400807_proof.valNorm_mul hr, ih, hnorm_T, pow_succ]
      rw [hL, hR] at h
      exact h
    have hCpos : 0 < C := by
      have h0 := hpow 0
      simp at h0
      linarith
    have hrs_lt : r / s < 1 := (div_lt_one hs0).mpr hrs
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hCpos) hrs_lt
    have hm' := hpow m
    have hdiv : (r / s) ^ m ≥ C⁻¹ := by
      rw [ge_iff_le, div_pow, inv_eq_one_div, div_le_div_iff₀ hCpos (pow_pos hs0 m)]
      linarith [hm']
    exact not_lt_of_ge hdiv hm
