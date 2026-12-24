import OMAStatements.S_mo_447880
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

-- Credit: @nithinlw

namespace OMA_mo_447880_proof

open OMA.S_mo_447880
open scoped BigOperators

/-! ### Part 1: `negativeMass A 1 ≤ positiveMass A 1` -/

open Classical in
private lemma mass_one_eq_card (A : Finset ℝ) (side : ℝ → Prop) :
    mass A 1 side =
      (((triples A).filter (fun t => side (signedValue t))).card : ℝ) := by
  unfold mass OMA.S_mo_447880.multiplicity
  have hrpow : ∀ n : ℕ, Real.rpow (n : ℝ) 1 = (n : ℝ) := fun n => Real.rpow_one (n : ℝ)
  simp only [hrpow]
  norm_cast
  have h1 : ((triples A).filter (fun t => side (signedValue t))).card =
      ∑ x ∈ ((triples A).image signedValue).filter side,
        (((triples A).filter (fun t => side (signedValue t))).filter (fun t => signedValue t = x)).card := by
    refine Finset.card_eq_sum_card_fiberwise ?_
    intro t ht
    rw [Finset.mem_coe, Finset.mem_filter] at ht ⊢
    exact ⟨Finset.mem_image_of_mem signedValue ht.1, ht.2⟩
  rw [h1]
  refine Finset.sum_congr rfl fun x hx => ?_
  congr 1
  ext t
  simp only [Finset.mem_filter]
  have hxside : side x := (Finset.mem_filter.mp hx).2
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨⟨h1, h2 ▸ hxside⟩, h2⟩
  · intro ⟨⟨h1, _⟩, h2⟩
    exact ⟨h1, h2⟩

private lemma part1 (A : Finset ℝ) (hpos : ∀ a ∈ A, 0 < a) :
    negativeMass A 1 ≤ positiveMass A 1 := by
  classical
  unfold negativeMass positiveMass
  rw [mass_one_eq_card, mass_one_eq_card]
  norm_cast
  refine Finset.card_le_card_of_injOn (fun t : Triple => (t.2.2, t.2.1, t.1)) ?_ ?_
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_filter] at ht ⊢
    rcases ht with ⟨ht1, hneg⟩
    rw [triples, Finset.mem_product, Finset.mem_product] at ht1 ⊢
    rcases ht1 with ⟨ha, hb, hc⟩
    have hbpos : 0 < t.2.1 := hpos t.2.1 hb
    unfold signedValue at hneg ⊢
    exact ⟨⟨hc, hb, ha⟩, by linarith⟩
  · intro t₁ _ t₂ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext heq.2.2 (Prod.ext heq.2.1 heq.1)

/-! ### Part 2: Elementary `rpow` inequalities and `gSeed p > 0` for `p < 1` -/

private lemma rpow_add_lt {p a b : ℝ} (hp : p < 1) (ha : 0 < a) (hb : 0 < b) :
    (a + b) ^ p < a ^ p + b ^ p := by
  have hab : 0 < a + b := by linarith
  have ha1 : a / (a + b) < 1 := (div_lt_one hab).mpr (by linarith)
  have hb1 : b / (a + b) < 1 := (div_lt_one hab).mpr (by linarith)
  have ha0 : 0 < a / (a + b) := div_pos ha hab
  have hb0 : 0 < b / (a + b) := div_pos hb hab
  have h1 : a / (a + b) < (a / (a + b)) ^ p := by
    have := Real.rpow_lt_rpow_of_exponent_gt ha0 ha1 hp
    simpa using this
  have h2 : b / (a + b) < (b / (a + b)) ^ p := by
    have := Real.rpow_lt_rpow_of_exponent_gt hb0 hb1 hp
    simpa using this
  have hsum : (1 : ℝ) < (a / (a + b)) ^ p + (b / (a + b)) ^ p := by
    have : a / (a + b) + b / (a + b) = 1 := by field_simp
    linarith
  rw [Real.div_rpow ha.le hab.le, Real.div_rpow hb.le hab.le, ← add_div] at hsum
  have hpow : 0 < (a + b) ^ p := Real.rpow_pos_of_pos hab p
  rwa [lt_div_iff₀ hpow, one_mul] at hsum

private lemma rpow_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) {p : ℝ} (hp : p < 1)
    (hs : s.Nonempty) (hf : ∀ i ∈ s, 0 < f i) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · rw [Finset.sum_insert hat, Finset.sum_insert hat]
      have ha : 0 < f a := hf a (Finset.mem_insert_self a t)
      have htsum : 0 < ∑ i ∈ t, f i :=
        Finset.sum_pos (fun i hi => hf i (Finset.mem_insert_of_mem hi)) ht
      have h1 := (rpow_add_lt hp ha htsum).le
      have h2 := ih ht (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      simp

private lemma rpow_sum_lt {ι : Type*} (s : Finset ι) (f : ι → ℝ) {p : ℝ} (hp : p < 1)
    (hcard : 2 ≤ s.card) (hf : ∀ i ∈ s, 0 < f i) :
    (∑ i ∈ s, f i) ^ p < ∑ i ∈ s, (f i) ^ p := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have ht : (s.erase a).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ha]; omega
  rw [← Finset.add_sum_erase s f ha, ← Finset.add_sum_erase s (fun i => (f i) ^ p) ha]
  have hfa : 0 < f a := hf a ha
  have htsum : 0 < ∑ i ∈ s.erase a, f i :=
    Finset.sum_pos (fun i hi => hf i (Finset.mem_of_mem_erase hi)) ht
  have h1 := rpow_add_lt hp hfa htsum
  have h2 := rpow_sum_le (s.erase a) f hp ht (fun i hi => hf i (Finset.mem_of_mem_erase hi))
  linarith

private lemma hasDerivAt_base_rpow {a : ℝ} (ha : 0 < a) (p : ℝ) :
    HasDerivAt (fun x : ℝ => a ^ x) (a ^ p * Real.log a) p := by
  have hfun : (fun x : ℝ => a ^ x) = (fun x : ℝ => Real.exp (Real.log a * x)) := by
    ext x; rw [Real.rpow_def_of_pos ha]
  rw [hfun, Real.rpow_def_of_pos ha]
  have h1 : HasDerivAt (fun x : ℝ => Real.log a * x) (Real.log a) p := by
    simpa using (hasDerivAt_id p).const_mul (Real.log a)
  exact (Real.hasDerivAt_exp (Real.log a * p)).comp p h1

private noncomputable def gSeed (p : ℝ) : ℝ :=
  3 + (2 : ℝ) ^ p - 8 * (3 : ℝ) ^ p + 5 * (4 : ℝ) ^ p + (7 : ℝ) ^ p - (8 : ℝ) ^ p

private lemma gSeed_hasDerivAt (p : ℝ) :
    HasDerivAt gSeed
      (0 + (2 : ℝ) ^ p * Real.log 2 - 8 * ((3 : ℝ) ^ p * Real.log 3) +
        5 * ((4 : ℝ) ^ p * Real.log 4) + (7 : ℝ) ^ p * Real.log 7 -
        (8 : ℝ) ^ p * Real.log 8) p := by
  unfold gSeed
  exact (((((hasDerivAt_const p (3 : ℝ)).add (hasDerivAt_base_rpow (by norm_num) p)).sub
    ((hasDerivAt_base_rpow (by norm_num) p).const_mul 8)).add
    ((hasDerivAt_base_rpow (by norm_num) p).const_mul 5)).add
    (hasDerivAt_base_rpow (by norm_num) p)).sub
    (hasDerivAt_base_rpow (by norm_num) p)

private lemma gSeed_continuous : Continuous gSeed :=
  continuous_iff_continuousAt.mpr fun p => (gSeed_hasDerivAt p).continuousAt

private lemma gSeed_zero : gSeed 0 = 1 := by unfold gSeed; norm_num
private lemma gSeed_one : gSeed 1 = 0 := by unfold gSeed; norm_num
private lemma gSeed_two : gSeed 2 = 0 := by unfold gSeed; norm_num

private lemma gSeed_three_halves_pos : 0 < gSeed (3 / 2 : ℝ) := by
  have hpow : ∀ x : ℝ, 0 ≤ x → x ^ (3 / 2 : ℝ) = x * Real.sqrt x := fun x hx => by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  unfold gSeed
  rw [hpow 2 (by norm_num), hpow 3 (by norm_num), hpow 4 (by norm_num),
    hpow 7 (by norm_num), hpow 8 (by norm_num)]
  have hs4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [hs4, hs8]
  have h2 : Real.sqrt 2 < 1415 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3 : Real.sqrt 3 < 1733 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h7 : (2645 / 1000 : ℝ) < Real.sqrt 7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

private lemma gSeed_deriv_one_neg :
    ∃ d : ℝ, HasDerivAt gSeed d 1 ∧ d < 0 := by
  refine ⟨_, gSeed_hasDerivAt 1, ?_⟩
  simp only [Real.rpow_one, zero_add]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  rw [hlog4, hlog8]
  have heq : 2 * Real.log 2 - 8 * (3 * Real.log 3) + 5 * (4 * (2 * Real.log 2)) +
      7 * Real.log 7 - 8 * (3 * Real.log 2) =
      Real.log ((2 : ℝ) ^ (18 : ℕ) * (7 : ℝ) ^ (7 : ℕ)) - Real.log ((3 : ℝ) ^ (24 : ℕ)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [heq, sub_neg]
  exact Real.log_lt_log (by positivity) (by norm_num)

private lemma gSeed_has_root_in_open_interval : ∃ r₂ : ℝ, 1 < r₂ ∧ r₂ < 3 / 2 ∧ gSeed r₂ = 0 := by
  obtain ⟨d, hd, hdneg⟩ := gSeed_deriv_one_neg
  have hlim : Filter.Tendsto (slope gSeed 1) (nhdsWithin 1 (Set.Ioi 1)) (nhds d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono 1 fun x hx => ne_of_gt hx)
  have hev : ∀ᶠ x in nhdsWithin (1 : ℝ) (Set.Ioi 1), slope gSeed 1 x < 0 :=
    hlim.eventually (gt_mem_nhds hdneg)
  have hev2 : ∀ᶠ x in nhdsWithin (1 : ℝ) (Set.Ioi 1), x < 3 / 2 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num))
  obtain ⟨p₁, ⟨hp₁_slope, hp₁_lt⟩, hp₁_gt⟩ :=
    ((hev.and hev2).and self_mem_nhdsWithin).exists
  have hp₁_neg : gSeed p₁ < 0 := by
    rw [slope_def_field, gSeed_one, sub_zero] at hp₁_slope
    have hpos : 0 < p₁ - 1 := by linarith
    exact (div_neg_iff.mp hp₁_slope).resolve_left (by intro h; linarith) |>.1
  have hmem : (0 : ℝ) ∈ Set.Icc (gSeed p₁) (gSeed (3 / 2)) :=
    ⟨hp₁_neg.le, gSeed_three_halves_pos.le⟩
  obtain ⟨r₂, hr₂_mem, hr₂_zero⟩ := intermediate_value_Icc hp₁_lt.le gSeed_continuous.continuousOn hmem
  have hr₂_gt : 1 < r₂ := lt_of_lt_of_le hp₁_gt hr₂_mem.1
  have hr₂_lt : r₂ < 3 / 2 := by
    refine lt_of_le_of_ne hr₂_mem.2 ?_
    intro heq; subst heq; linarith [gSeed_three_halves_pos]
  exact ⟨r₂, hr₂_gt, hr₂_lt, hr₂_zero⟩

private lemma gSeed_pos {p : ℝ} (hp : p < 1) : 0 < gSeed p := by
  have hno_root : ∀ r < 1, gSeed r ≠ 0 := by
    intro r₀ hr₀ hgr₀
    obtain ⟨r₂, hr₂_1, hr₂_lt, hgr₂⟩ := gSeed_has_root_in_open_interval
    have hr₂_2 : r₂ < 2 := by linarith
    let h₁ : ℝ → ℝ := fun x =>
      3 * (1 / 2 : ℝ) ^ x + 1 - 8 * (3 / 2 : ℝ) ^ x + 5 * (2 : ℝ) ^ x +
        (7 / 2 : ℝ) ^ x - (4 : ℝ) ^ x
    have hh₁_eq : ∀ x, h₁ x = gSeed x / (2 : ℝ) ^ x := fun x => by
      unfold h₁ gSeed
      have h2x : (2 : ℝ) ^ x ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) x).ne'
      rw [Real.div_rpow (by norm_num) (by norm_num),
        Real.div_rpow (by norm_num) (by norm_num),
        Real.div_rpow (by norm_num) (by norm_num),
        Real.one_rpow]
      have h4x : (4 : ℝ) ^ x = (2 : ℝ) ^ x * (2 : ℝ) ^ x := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      have h8x : (8 : ℝ) ^ x = (4 : ℝ) ^ x * (2 : ℝ) ^ x := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      field_simp [h2x]
      rw [h8x, h4x]; ring
    have hh₁_deriv : ∀ x, HasDerivAt h₁
        (3 * ((1 / 2 : ℝ) ^ x * Real.log (1 / 2)) + 0 -
          8 * ((3 / 2 : ℝ) ^ x * Real.log (3 / 2)) +
          5 * ((2 : ℝ) ^ x * Real.log 2) +
          (7 / 2 : ℝ) ^ x * Real.log (7 / 2) -
          (4 : ℝ) ^ x * Real.log 4) x := fun x =>
      ((((((hasDerivAt_base_rpow (by norm_num) x).const_mul 3).add
        (hasDerivAt_const x (1 : ℝ))).sub
        ((hasDerivAt_base_rpow (by norm_num) x).const_mul 8)).add
        ((hasDerivAt_base_rpow (by norm_num) x).const_mul 5)).add
        (hasDerivAt_base_rpow (by norm_num) x)).sub
        (hasDerivAt_base_rpow (by norm_num) x)
    have hh₁_root : ∀ x, gSeed x = 0 → h₁ x = 0 := fun x hx => by rw [hh₁_eq, hx, zero_div]
    obtain ⟨a₁, ha₁, hda₁⟩ := exists_hasDerivAt_eq_zero hr₀
      (fun x _ => (hh₁_deriv x).continuousAt.continuousWithinAt)
      ((hh₁_root r₀ hgr₀).trans (hh₁_root 1 gSeed_one).symm)
      (fun x _ => hh₁_deriv x)
    obtain ⟨a₂, ha₂, hda₂⟩ := exists_hasDerivAt_eq_zero hr₂_1
      (fun x _ => (hh₁_deriv x).continuousAt.continuousWithinAt)
      ((hh₁_root 1 gSeed_one).trans (hh₁_root r₂ hgr₂).symm)
      (fun x _ => hh₁_deriv x)
    obtain ⟨a₃, ha₃, hda₃⟩ := exists_hasDerivAt_eq_zero hr₂_2
      (fun x _ => (hh₁_deriv x).continuousAt.continuousWithinAt)
      ((hh₁_root r₂ hgr₂).trans (hh₁_root 2 gSeed_two).symm)
      (fun x _ => hh₁_deriv x)
    have ha₁₂ : a₁ < a₂ := lt_trans ha₁.2 ha₂.1
    have ha₂₃ : a₂ < a₃ := lt_trans ha₂.2 ha₃.1
    let c1 : ℝ := 3 * Real.log (1 / 2)
    let c2 : ℝ := 8 * Real.log (3 / 2)
    let c3 : ℝ := 5 * Real.log 2
    let c4 : ℝ := Real.log (7 / 2)
    let c5 : ℝ := Real.log 4
    let h₂ : ℝ → ℝ := fun x =>
      c1 * (1 / 3 : ℝ) ^ x - c2 + c3 * (4 / 3 : ℝ) ^ x + c4 * (7 / 3 : ℝ) ^ x - c5 * (8 / 3 : ℝ) ^ x
    have hh₂_root : ∀ x,
        3 * ((1 / 2 : ℝ) ^ x * Real.log (1 / 2)) + 0 -
          8 * ((3 / 2 : ℝ) ^ x * Real.log (3 / 2)) +
          5 * ((2 : ℝ) ^ x * Real.log 2) +
          (7 / 2 : ℝ) ^ x * Real.log (7 / 2) -
          (4 : ℝ) ^ x * Real.log 4 = 0 → h₂ x = 0 := by
      intro x hx
      have h32 : (3 / 2 : ℝ) ^ x ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) x).ne'
      have hmul : h₂ x * (3 / 2 : ℝ) ^ x =
          3 * ((1 / 2 : ℝ) ^ x * Real.log (1 / 2)) + 0 -
            8 * ((3 / 2 : ℝ) ^ x * Real.log (3 / 2)) +
            5 * ((2 : ℝ) ^ x * Real.log 2) +
            (7 / 2 : ℝ) ^ x * Real.log (7 / 2) -
            (4 : ℝ) ^ x * Real.log 4 := by
        unfold h₂ c1 c2 c3 c4 c5
        have e1 : (1 / 3 : ℝ) ^ x * (3 / 2 : ℝ) ^ x = (1 / 2 : ℝ) ^ x := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
        have e3 : (4 / 3 : ℝ) ^ x * (3 / 2 : ℝ) ^ x = (2 : ℝ) ^ x := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
        have e4 : (7 / 3 : ℝ) ^ x * (3 / 2 : ℝ) ^ x = (7 / 2 : ℝ) ^ x := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
        have e5 : (8 / 3 : ℝ) ^ x * (3 / 2 : ℝ) ^ x = (4 : ℝ) ^ x := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
        linear_combination 3 * Real.log (1 / 2) * e1 + 5 * Real.log 2 * e3 +
          Real.log (7 / 2) * e4 - Real.log 4 * e5
      exact (mul_eq_zero.mp (hmul.trans hx)).resolve_right h32
    have hh₂_deriv : ∀ x, HasDerivAt h₂
        (c1 * ((1 / 3 : ℝ) ^ x * Real.log (1 / 3)) - 0 +
          c3 * ((4 / 3 : ℝ) ^ x * Real.log (4 / 3)) +
          c4 * ((7 / 3 : ℝ) ^ x * Real.log (7 / 3)) -
          c5 * ((8 / 3 : ℝ) ^ x * Real.log (8 / 3))) x := fun x =>
      (((((hasDerivAt_base_rpow (by norm_num) x).const_mul c1).sub
        (hasDerivAt_const x c2)).add
        ((hasDerivAt_base_rpow (by norm_num) x).const_mul c3)).add
        ((hasDerivAt_base_rpow (by norm_num) x).const_mul c4)).sub
        ((hasDerivAt_base_rpow (by norm_num) x).const_mul c5)
    obtain ⟨b₁, hb₁, hdb₁⟩ := exists_hasDerivAt_eq_zero ha₁₂
      (fun x _ => (hh₂_deriv x).continuousAt.continuousWithinAt)
      ((hh₂_root a₁ hda₁).trans (hh₂_root a₂ hda₂).symm)
      (fun x _ => hh₂_deriv x)
    obtain ⟨b₂, hb₂, hdb₂⟩ := exists_hasDerivAt_eq_zero ha₂₃
      (fun x _ => (hh₂_deriv x).continuousAt.continuousWithinAt)
      ((hh₂_root a₂ hda₂).trans (hh₂_root a₃ hda₃).symm)
      (fun x _ => hh₂_deriv x)
    have hb₁₂ : b₁ < b₂ := lt_trans hb₁.2 hb₂.1
    let d1 : ℝ := c1 * Real.log (1 / 3)
    let d3 : ℝ := c3 * Real.log (4 / 3)
    let d4 : ℝ := c4 * Real.log (7 / 3)
    let d5 : ℝ := c5 * Real.log (8 / 3)
    let h₃ : ℝ → ℝ := fun x =>
      d1 * (1 / 7 : ℝ) ^ x + d3 * (4 / 7 : ℝ) ^ x + d4 - d5 * (8 / 7 : ℝ) ^ x
    have hh₃_root : ∀ x,
        c1 * ((1 / 3 : ℝ) ^ x * Real.log (1 / 3)) - 0 +
          c3 * ((4 / 3 : ℝ) ^ x * Real.log (4 / 3)) +
          c4 * ((7 / 3 : ℝ) ^ x * Real.log (7 / 3)) -
          c5 * ((8 / 3 : ℝ) ^ x * Real.log (8 / 3)) = 0 → h₃ x = 0 := by
      intro x hx
      have h73 : (7 / 3 : ℝ) ^ x ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) x).ne'
      have hmul : h₃ x * (7 / 3 : ℝ) ^ x =
          c1 * ((1 / 3 : ℝ) ^ x * Real.log (1 / 3)) - 0 +
            c3 * ((4 / 3 : ℝ) ^ x * Real.log (4 / 3)) +
            c4 * ((7 / 3 : ℝ) ^ x * Real.log (7 / 3)) -
            c5 * ((8 / 3 : ℝ) ^ x * Real.log (8 / 3)) := by
        unfold h₃ d1 d3 d4 d5
        have e1 : (1 / 7 : ℝ) ^ x * (7 / 3 : ℝ) ^ x = (1 / 3 : ℝ) ^ x := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
        have e3 : (4 / 7 : ℝ) ^ x * (7 / 3 : ℝ) ^ x = (4 / 3 : ℝ) ^ x := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
        have e5 : (8 / 7 : ℝ) ^ x * (7 / 3 : ℝ) ^ x = (8 / 3 : ℝ) ^ x := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
        linear_combination c1 * Real.log (1 / 3) * e1 + c3 * Real.log (4 / 3) * e3 -
          c5 * Real.log (8 / 3) * e5
      exact (mul_eq_zero.mp (hmul.trans hx)).resolve_right h73
    have hh₃_deriv : ∀ x, HasDerivAt h₃
        (d1 * ((1 / 7 : ℝ) ^ x * Real.log (1 / 7)) +
          d3 * ((4 / 7 : ℝ) ^ x * Real.log (4 / 7)) + 0 -
          d5 * ((8 / 7 : ℝ) ^ x * Real.log (8 / 7))) x := fun x =>
      ((((hasDerivAt_base_rpow (by norm_num) x).const_mul d1).add
        ((hasDerivAt_base_rpow (by norm_num) x).const_mul d3)).add
        (hasDerivAt_const x d4)).sub
        ((hasDerivAt_base_rpow (by norm_num) x).const_mul d5)
    obtain ⟨c, _, hdc⟩ := exists_hasDerivAt_eq_zero hb₁₂
      (fun x _ => (hh₃_deriv x).continuousAt.continuousWithinAt)
      ((hh₃_root b₁ hdb₁).trans (hh₃_root b₂ hdb₂).symm)
      (fun x _ => hh₃_deriv x)
    have hd1 : 0 < d1 := mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num)))
      (Real.log_neg (by norm_num) (by norm_num))
    have hd3 : 0 < d3 := mul_pos
      (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
      (Real.log_pos (by norm_num))
    have hd5 : 0 < d5 := mul_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
    have ht1 : d1 * ((1 / 7 : ℝ) ^ c * Real.log (1 / 7)) < 0 :=
      mul_neg_of_pos_of_neg hd1 (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (by norm_num) c)
        (Real.log_neg (by norm_num) (by norm_num)))
    have ht3 : d3 * ((4 / 7 : ℝ) ^ c * Real.log (4 / 7)) < 0 :=
      mul_neg_of_pos_of_neg hd3 (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (by norm_num) c)
        (Real.log_neg (by norm_num) (by norm_num)))
    have ht5 : 0 < d5 * ((8 / 7 : ℝ) ^ c * Real.log (8 / 7)) :=
      mul_pos hd5 (mul_pos (Real.rpow_pos_of_pos (by norm_num) c) (Real.log_pos (by norm_num)))
    linarith
  by_contra hle
  push Not at hle
  rcases le_or_gt p 0 with hp0 | hp0
  · obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc hp0 gSeed_continuous.continuousOn
      ⟨hle, by linarith [gSeed_zero]⟩
    exact hno_root r (lt_of_le_of_lt hr.2 (by norm_num)) hgr
  · obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc' hp0.le gSeed_continuous.continuousOn
      ⟨hle, by linarith [gSeed_zero]⟩
    exact hno_root r (lt_of_le_of_lt hr.2 hp) hgr

/-! ### Part 3: The 8-element MSTD seed `E = {0, 2, 3, 4, 7, 11, 12, 14}` -/

private def E : Finset ℤ := {0, 2, 3, 4, 7, 11, 12, 14}
private def EAdd : Finset ℤ := (E ×ˢ E).image fun ab => ab.1 + ab.2
private def ESub : Finset ℤ := (E ×ˢ E).image fun ab => ab.1 - ab.2
private def ETri : Finset ℤ := (E ×ˢ (E ×ˢ E)).image fun t => t.1 + t.2.1 - t.2.2

private def rAdd (u : ℤ) : ℕ := ((E ×ˢ E).filter fun ab => ab.1 + ab.2 = u).card
private def rSub (v : ℤ) : ℕ := ((E ×ˢ E).filter fun ab => ab.1 - ab.2 = v).card
private def rTri (w : ℤ) : ℕ := ((E ×ˢ (E ×ˢ E)).filter fun t => t.1 + t.2.1 - t.2.2 = w).card

private noncomputable def fp (p : ℝ) : ℝ := ∑ u ∈ EAdd, (rAdd u : ℝ) ^ p
private noncomputable def fm (p : ℝ) : ℝ := ∑ v ∈ ESub, (rSub v : ℝ) ^ p
private noncomputable def f3 (p : ℝ) : ℝ := ∑ w ∈ ETri, (rTri w : ℝ) ^ p

private lemma E_card : E.card = 8 := by decide

private lemma E_bounds {x : ℤ} (hx : x ∈ E) : 0 ≤ x ∧ x ≤ 14 := by
  revert x hx; decide

private lemma fp_formula (p : ℝ) :
    fp p = 5 * (1 : ℝ) ^ p + 13 * (2 : ℝ) ^ p + 2 * (3 : ℝ) ^ p + 5 * (4 : ℝ) ^ p + (7 : ℝ) ^ p := by
  unfold fp
  have hmaps : ∀ u ∈ EAdd, rAdd u ∈ ({1, 2, 3, 4, 7} : Finset ℕ) := by decide
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have h1 : (EAdd.filter fun u => rAdd u = 1).card = 5 := by decide
  have h2 : (EAdd.filter fun u => rAdd u = 2).card = 13 := by decide
  have h3 : (EAdd.filter fun u => rAdd u = 3).card = 2 := by decide
  have h4 : (EAdd.filter fun u => rAdd u = 4).card = 5 := by decide
  have h7 : (EAdd.filter fun u => rAdd u = 7).card = 1 := by decide
  have hcongr : ∀ k ∈ ({1, 2, 3, 4, 7} : Finset ℕ),
      ∑ u ∈ EAdd.filter (fun u => rAdd u = k), (rAdd u : ℝ) ^ p =
        ((EAdd.filter (fun u => rAdd u = k)).card : ℝ) * (k : ℝ) ^ p := fun k _ => by
    rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hcongr]
  simp [h1, h2, h3, h4, h7]
  ring

private lemma fm_formula (p : ℝ) :
    fm p = 2 * (1 : ℝ) ^ p + 12 * (2 : ℝ) ^ p + 10 * (3 : ℝ) ^ p + (8 : ℝ) ^ p := by
  unfold fm
  have hmaps : ∀ v ∈ ESub, rSub v ∈ ({1, 2, 3, 8} : Finset ℕ) := by decide
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have h1 : (ESub.filter fun v => rSub v = 1).card = 2 := by decide
  have h2 : (ESub.filter fun v => rSub v = 2).card = 12 := by decide
  have h3 : (ESub.filter fun v => rSub v = 3).card = 10 := by decide
  have h8 : (ESub.filter fun v => rSub v = 8).card = 1 := by decide
  have hcongr : ∀ k ∈ ({1, 2, 3, 8} : Finset ℕ),
      ∑ v ∈ ESub.filter (fun v => rSub v = k), (rSub v : ℝ) ^ p =
        ((ESub.filter (fun v => rSub v = k)).card : ℝ) * (k : ℝ) ^ p := fun k _ => by
    rw [Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hcongr]
  simp [h1, h2, h3, h8]
  ring

private lemma fp_pos (p : ℝ) : 0 < fp p := by
  rw [fp_formula]; positivity

private lemma fm_lt_fp {p : ℝ} (hp : p < 1) : fm p < fp p := by
  have hsub : fp p - fm p = gSeed p := by
    rw [fp_formula, fm_formula, gSeed]
    simp only [Real.one_rpow]
    ring
  linarith [gSeed_pos hp]

private lemma eight_rpow_lt_fp {p : ℝ} (hp : p < 1) : (8 : ℝ) ^ (1 + p) < fp p := by
  rw [fp_formula]
  have hlt : ∀ m : ℝ, 0 < m → m < 8 → (8 : ℝ) ^ (p - 1) * m < m ^ p := fun m hm hm8 => by
    have h1 : (1 : ℝ) < (m / 8) ^ (p - 1) := by
      have hlt1 : m / 8 < 1 := (div_lt_one (by norm_num)).mpr hm8
      have hpos : 0 < m / 8 := div_pos hm (by norm_num)
      have := Real.rpow_lt_rpow_of_exponent_gt hpos hlt1 (by linarith : p - 1 < 0)
      simpa using this
    rw [Real.div_rpow hm.le (by norm_num),
      one_lt_div (Real.rpow_pos_of_pos (by norm_num) _)] at h1
    have hm1 : m ^ (p - 1) * m = m ^ p := by
      rw [← Real.rpow_add_one hm.ne', sub_add_cancel]
    nlinarith
  have h1 := hlt 1 (by norm_num) (by norm_num)
  have h2 := hlt 2 (by norm_num) (by norm_num)
  have h3 := hlt 3 (by norm_num) (by norm_num)
  have h4 := hlt 4 (by norm_num) (by norm_num)
  have h7 := hlt 7 (by norm_num) (by norm_num)
  have heq : (8 : ℝ) ^ (1 + p) = (8 : ℝ) ^ (p - 1) * 64 := by
    rw [show (64 : ℝ) = (8 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
    ring_nf
  linarith

private lemma forty_le_eight_fp (p : ℝ) : (40 : ℝ) ≤ 8 * fp p := by
  rw [fp_formula]
  simp only [Real.one_rpow]
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ p := by positivity
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ p := by positivity
  have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ p := by positivity
  have h7 : (0 : ℝ) ≤ (7 : ℝ) ^ p := by positivity
  linarith

private lemma sixtyfour_lt_eight_fp {p : ℝ} (hp : -1 ≤ p) : (64 : ℝ) < 8 * fp p := by
  rw [fp_formula]
  have hmono : ∀ m : ℝ, 1 ≤ m → m ^ (-1 : ℝ) ≤ m ^ p := fun m hm =>
    Real.rpow_le_rpow_of_exponent_le hm hp
  have h1 : (1 : ℝ) ^ p = 1 := Real.one_rpow p
  have h2 : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ p := hmono 2 (by norm_num)
  have h3 : (3 : ℝ) ^ (-1 : ℝ) ≤ (3 : ℝ) ^ p := hmono 3 (by norm_num)
  have h4 : (4 : ℝ) ^ (-1 : ℝ) ≤ (4 : ℝ) ^ p := hmono 4 (by norm_num)
  have h7 : (7 : ℝ) ^ (-1 : ℝ) ≤ (7 : ℝ) ^ p := hmono 7 (by norm_num)
  norm_num at h2 h3 h4 h7
  linarith

private lemma rTri_eq_sum_rAdd (w : ℤ) :
    rTri w = ∑ c ∈ E.filter (fun c => w + c ∈ EAdd), rAdd (w + c) := by
  unfold rTri rAdd
  have hfib : ((E ×ˢ (E ×ˢ E)).filter fun t => t.1 + t.2.1 - t.2.2 = w).card =
      ∑ c ∈ E.filter (fun c => w + c ∈ EAdd),
        (((E ×ˢ (E ×ˢ E)).filter fun t => t.1 + t.2.1 - t.2.2 = w).filter fun t => t.2.2 = c).card := by
    refine Finset.card_eq_sum_card_fiberwise ?_
    intro t ht
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨ht.1.2.2, ?_⟩
    rw [EAdd, Finset.mem_image]
    exact ⟨(t.1, t.2.1), Finset.mem_product.mpr ⟨ht.1.1, ht.1.2.1⟩, by linarith⟩
  rw [hfib]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hcE : c ∈ E := (Finset.mem_filter.mp hc).1
  refine Finset.card_bij (fun t _ => (t.1, t.2.1)) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ht.1.1.1, ht.1.1.2.1⟩, by linarith⟩
  · intro t₁ h₁ t₂ h₂ heq
    rw [Finset.mem_filter] at h₁ h₂
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext heq.1 (Prod.ext heq.2 (h₁.2.trans h₂.2.symm))
  · intro ab hab
    rw [Finset.mem_filter, Finset.mem_product] at hab
    refine ⟨(ab.1, ab.2, c), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
    exact ⟨⟨⟨hab.1.1, hab.1.2, hcE⟩, by linarith⟩, rfl⟩

private lemma rAdd_pos_of_mem {u : ℤ} (hu : u ∈ EAdd) : 0 < rAdd u := by
  rcases Finset.mem_image.mp hu with ⟨ab, hab, rfl⟩
  exact Finset.card_pos.mpr ⟨ab, Finset.mem_filter.mpr ⟨hab, rfl⟩⟩

private lemma f3_lt_eight_fp {p : ℝ} (hp : p < 1) : f3 p < 8 * fp p := by
  have hle : ∀ w ∈ ETri,
      (rTri w : ℝ) ^ p ≤ ∑ c ∈ E.filter (fun c => w + c ∈ EAdd), (rAdd (w + c) : ℝ) ^ p := by
    intro w hw
    rw [rTri_eq_sum_rAdd w, Nat.cast_sum]
    have hne : (E.filter (fun c => w + c ∈ EAdd)).Nonempty := by
      rcases Finset.mem_image.mp hw with ⟨t, ht, rfl⟩
      simp only [Finset.mem_product] at ht
      refine ⟨t.2.2, Finset.mem_filter.mpr ⟨ht.2.2, Finset.mem_image.mpr
        ⟨(t.1, t.2.1), Finset.mem_product.mpr ⟨ht.1, ht.2.1⟩, by ring⟩⟩⟩
    exact rpow_sum_le _ _ hp hne fun c hc =>
      Nat.cast_pos.mpr (rAdd_pos_of_mem (Finset.mem_filter.mp hc).2)
  have h0_mem : (0 : ℤ) ∈ ETri := by
    rw [ETri, Finset.mem_image]
    exact ⟨(0, 0, 0), by decide, by norm_num⟩
  have h0_lt : (rTri 0 : ℝ) ^ p < ∑ c ∈ E.filter (fun c => 0 + c ∈ EAdd), (rAdd (0 + c) : ℝ) ^ p := by
    rw [rTri_eq_sum_rAdd 0, Nat.cast_sum]
    have hcard : 2 ≤ (E.filter (fun c => 0 + c ∈ EAdd)).card := by
      have hsub : ({0, 2} : Finset ℤ) ⊆ E.filter (fun c => 0 + c ∈ EAdd) := by decide
      exact le_trans (by decide : 2 ≤ ({0, 2} : Finset ℤ).card) (Finset.card_le_card hsub)
    exact rpow_sum_lt _ _ hp hcard fun c hc =>
      Nat.cast_pos.mpr (rAdd_pos_of_mem (Finset.mem_filter.mp hc).2)
  have hstrict : f3 p < ∑ w ∈ ETri, ∑ c ∈ E.filter (fun c => w + c ∈ EAdd), (rAdd (w + c) : ℝ) ^ p :=
    Finset.sum_lt_sum hle ⟨0, h0_mem, h0_lt⟩
  have hswap : ∑ w ∈ ETri, ∑ c ∈ E.filter (fun c => w + c ∈ EAdd), (rAdd (w + c) : ℝ) ^ p ≤
      8 * fp p := by
    calc ∑ w ∈ ETri, ∑ c ∈ E.filter (fun c => w + c ∈ EAdd), (rAdd (w + c) : ℝ) ^ p
        = ∑ w ∈ ETri, ∑ c ∈ E, if w + c ∈ EAdd then (rAdd (w + c) : ℝ) ^ p else 0 := by
          refine Finset.sum_congr rfl fun w _ => Finset.sum_filter _ _
      _ = ∑ c ∈ E, ∑ w ∈ ETri, if w + c ∈ EAdd then (rAdd (w + c) : ℝ) ^ p else 0 :=
          Finset.sum_comm
      _ ≤ ∑ c ∈ E, fp p := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [← Finset.sum_filter]
          unfold fp
          have hinj : ∀ w₁ ∈ ETri.filter (fun w => w + c ∈ EAdd),
              ∀ w₂ ∈ ETri.filter (fun w => w + c ∈ EAdd), w₁ + c = w₂ + c → w₁ = w₂ :=
            fun _ _ _ _ h => add_right_cancel h
          rw [← Finset.sum_image (f := fun u => (rAdd u : ℝ) ^ p) (g := fun w => w + c) hinj]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
          exact (Finset.mem_filter.mp hw).2
      _ = 8 * fp p := by rw [Finset.sum_const, E_card, nsmul_eq_mul]; norm_num
  linarith

/-! ### Part 4: Base-50 product `S_d` and arithmetic progression `T_d` -/

private lemma base50_unique (d : ℕ) (a : Fin d → ℤ)
    (hbd : ∀ i, -49 ≤ a i ∧ a i ≤ 49)
    (hsum : (∑ i : Fin d, a i * (50 : ℤ) ^ i.val) = 0) :
    ∀ i, a i = 0 := by
  induction d with
  | zero => intro i; exact Fin.elim0 i
  | succ d ih =>
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hsum
    have hfactor : ∑ i : Fin d, a i.succ * (50 * (50 : ℤ) ^ i.val) =
        50 * ∑ i : Fin d, a i.succ * (50 : ℤ) ^ i.val := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have hdvd : (50 : ℤ) ∣ a 0 := ⟨-(∑ i : Fin d, a i.succ * (50 : ℤ) ^ i.val), by linarith⟩
    rcases hdvd with ⟨q, hq⟩
    have h0 : a 0 = 0 := by
      have := hbd 0
      have : q = 0 := by omega
      omega
    have hrest : ∑ i : Fin d, a i.succ * (50 : ℤ) ^ i.val = 0 := by linarith
    exact Fin.cases h0 (ih (fun i => a i.succ) (fun i => hbd i.succ) hrest)

private lemma sum_geom50_lt (d : ℕ) : (∑ i : Fin d, (14 : ℤ) * (50 : ℤ) ^ i.val) < (50 : ℤ) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    linarith [pow_pos (by norm_num : (0 : ℤ) < 50) d]

private def encode (d : ℕ) (f : Fin d → ℤ) : ℤ :=
  (50 : ℤ) ^ d + ∑ i : Fin d, f i * (50 : ℤ) ^ i.val

private lemma encode_bounds {d : ℕ} {f : Fin d → ℤ} (hf : ∀ i, f i ∈ E) :
    (50 : ℤ) ^ d ≤ encode d f ∧ encode d f < 2 * (50 : ℤ) ^ d := by
  unfold encode
  have hlow : 0 ≤ ∑ i : Fin d, f i * (50 : ℤ) ^ i.val :=
    Finset.sum_nonneg fun i _ => mul_nonneg (E_bounds (hf i)).1 (by positivity)
  have hhi : ∑ i : Fin d, f i * (50 : ℤ) ^ i.val ≤ ∑ i : Fin d, (14 : ℤ) * (50 : ℤ) ^ i.val :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (E_bounds (hf i)).2 (by positivity)
  have hlt := sum_geom50_lt d
  omega

private def piE (d : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => E
private def piEAdd (d : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => EAdd
private def piESub (d : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => ESub
private def piETri (d : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => ETri

private lemma encode_injOn (d : ℕ) : Set.InjOn (encode d) (piE d : Set (Fin d → ℤ)) := by
  intro f hf g hg heq
  simp only [Finset.mem_coe, piE, Fintype.mem_piFinset] at hf hg
  have hdiff : ∑ i : Fin d, (f i - g i) * (50 : ℤ) ^ i.val = 0 := by
    unfold encode at heq
    have : ∑ i : Fin d, (f i - g i) * (50 : ℤ) ^ i.val =
        (∑ i : Fin d, f i * (50 : ℤ) ^ i.val) - ∑ i : Fin d, g i * (50 : ℤ) ^ i.val := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hzero := base50_unique d (fun i => f i - g i) (fun i => by
    have h1 := E_bounds (hf i); have h2 := E_bounds (hg i); omega) hdiff
  ext i; linarith [hzero i]

private def Sd (d : ℕ) : Finset ℕ := (piE d).image fun f => (encode d f).toNat
private def Dd (d : ℕ) : ℕ := 10 * 50 ^ d
private def kd (d : ℕ) : ℕ := 8 ^ d
private def Td (d : ℕ) : Finset ℕ := (Finset.range (kd d)).image fun r => (r + 1) * Dd d
private def Bd (d : ℕ) : Finset ℕ := Sd d ∪ Td d
private noncomputable def Ad (d : ℕ) : Finset ℝ := (Bd d).image (Nat.cast : ℕ → ℝ)
private noncomputable def SdR (d : ℕ) : Finset ℝ := (Sd d).image (Nat.cast : ℕ → ℝ)
private noncomputable def TdR (d : ℕ) : Finset ℝ := (Td d).image (Nat.cast : ℕ → ℝ)

private lemma Sd_bounds {d s : ℕ} (hs : s ∈ Sd d) :
    50 ^ d ≤ s ∧ s < 2 * 50 ^ d := by
  rcases Finset.mem_image.mp hs with ⟨f, hf, rfl⟩
  have hbd := encode_bounds (Fintype.mem_piFinset.mp hf)
  have h50 : ((50 ^ d : ℕ) : ℤ) = (50 : ℤ) ^ d := by norm_cast
  omega

private lemma Sd_pos {d s : ℕ} (hs : s ∈ Sd d) : 0 < s := by
  have := (Sd_bounds hs).1
  have : 0 < 50 ^ d := by positivity
  omega

private lemma Td_pos {d t : ℕ} (ht : t ∈ Td d) : 0 < t := by
  rcases Finset.mem_image.mp ht with ⟨r, _, rfl⟩
  unfold Dd; positivity

private lemma Bd_pos {d b : ℕ} (hb : b ∈ Bd d) : 0 < b := by
  rcases Finset.mem_union.mp hb with hs | ht
  · exact Sd_pos hs
  · exact Td_pos ht

private lemma Sd_card (d : ℕ) : (Sd d).card = 8 ^ d := by
  rw [Sd, Finset.card_image_of_injOn]
  · rw [piE, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, E_card]
  · intro f hf g hg heq
    dsimp only at heq
    have h1 := encode_bounds (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hf))
    have h2 := encode_bounds (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hg))
    have h50 : (0 : ℤ) ≤ (50 : ℤ) ^ d := by positivity
    have heq' : encode d f = encode d g := by omega
    exact encode_injOn d hf hg heq'

private lemma Sd_disjoint_Td (d : ℕ) : Disjoint (Sd d) (Td d) := by
  rw [Finset.disjoint_left]
  intro s hs ht
  have h1 := (Sd_bounds hs).2
  rcases Finset.mem_image.mp ht with ⟨r, _, rfl⟩
  unfold Dd at h1
  have : 0 < 50 ^ d := by positivity
  nlinarith

private lemma SdR_disjoint_TdR (d : ℕ) : Disjoint (SdR d) (TdR d) := by
  rw [Finset.disjoint_left]
  intro x hxS hxT
  rcases Finset.mem_image.mp hxS with ⟨s, hs, rfl⟩
  rcases Finset.mem_image.mp hxT with ⟨t, ht, hst⟩
  have heq : t = s := Nat.cast_injective hst
  subst heq
  exact Finset.disjoint_left.mp (Sd_disjoint_Td d) hs ht

private lemma Ad_eq_union (d : ℕ) : Ad d = SdR d ∪ TdR d := by
  unfold Ad Bd SdR TdR
  exact Finset.image_union (f := (Nat.cast : ℕ → ℝ)) (Sd d) (Td d)

private lemma sum_piFinset_prod (S : Finset ℤ) (f : ℤ → ℝ) (d : ℕ) :
    (∑ x ∈ Fintype.piFinset (fun _ : Fin d => S), ∏ i : Fin d, f (x i)) =
      (∑ u ∈ S, f u) ^ d := by
  have h := (Finset.prod_univ_sum (t := fun _ : Fin d => S) (f := fun _ u => f u)).symm
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h

private noncomputable def classMass (U : Finset Triple) (p : ℝ) : ℝ := by
  classical
  exact ∑ x ∈ U.image signedValue, (((U.filter fun t => signedValue t = x).card : ℕ) : ℝ) ^ p

private lemma positiveMass_le_sum_five {A : Finset ℝ} {p : ℝ} (hp : p < 1)
    (U : Fin 5 → Finset Triple)
    (hdisj : Pairwise fun i j => Disjoint (U i) (U j))
    (hcover : (triples A).filter (fun t => 0 < signedValue t) = Finset.univ.biUnion U) :
    positiveMass A p ≤ ∑ i : Fin 5, classMass (U i) p := by
  classical
  unfold positiveMass mass OMA.S_mo_447880.multiplicity classMass
  have hterm : ∀ x ∈ ((triples A).image signedValue).filter (0 < ·),
      (((triples A).filter fun t => signedValue t = x).card : ℝ) ^ p ≤
        ∑ i : Fin 5, if x ∈ (U i).image signedValue then
          (((U i).filter fun t => signedValue t = x).card : ℝ) ^ p else 0 := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hfib : (triples A).filter (fun t => signedValue t = x) =
        Finset.univ.biUnion (fun i : Fin 5 => (U i).filter (fun t => signedValue t = x)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro ⟨ht, heq⟩
        have hmem : t ∈ (triples A).filter (fun t => 0 < signedValue t) :=
          Finset.mem_filter.mpr ⟨ht, heq ▸ hx.2⟩
        rw [hcover, Finset.mem_biUnion] at hmem
        rcases hmem with ⟨i, _, hi⟩
        exact ⟨i, hi, heq⟩
      · rintro ⟨i, hi, heq⟩
        have hmem : t ∈ Finset.univ.biUnion U := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
        rw [← hcover, Finset.mem_filter] at hmem
        exact ⟨hmem.1, heq⟩
    have hcard : ((triples A).filter (fun t => signedValue t = x)).card =
        ∑ i : Fin 5, ((U i).filter (fun t => signedValue t = x)).card := by
      rw [hfib, Finset.card_biUnion]
      intro i _ j _ hij
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hdisj hij)
    let active : Finset (Fin 5) := Finset.univ.filter fun i => x ∈ (U i).image signedValue
    have hcard_act : ((triples A).filter (fun t => signedValue t = x)).card =
        ∑ i ∈ active, ((U i).filter (fun t => signedValue t = x)).card := by
      rw [hcard, ← Finset.sum_subset (Finset.subset_univ active)]
      intro i _ hi
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t ht heq
      apply hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨t, ht, heq⟩⟩
    have hne : active.Nonempty := by
      rcases Finset.mem_image.mp hx.1 with ⟨t, ht, rfl⟩
      have hmem : t ∈ (triples A).filter (fun t => 0 < signedValue t) :=
        Finset.mem_filter.mpr ⟨ht, hx.2⟩
      rw [hcover, Finset.mem_biUnion] at hmem
      rcases hmem with ⟨i, _, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hi⟩⟩
    rw [hcard_act, Nat.cast_sum, ← Finset.sum_filter]
    exact rpow_sum_le active _ hp hne fun i hi => by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hi).2 with ⟨t, ht, rfl⟩
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩)
  calc ∑ x ∈ ((triples A).image signedValue).filter (0 < ·),
        (((triples A).filter fun t => signedValue t = x).card : ℝ) ^ p
      ≤ ∑ x ∈ ((triples A).image signedValue).filter (0 < ·),
          ∑ i : Fin 5, if x ∈ (U i).image signedValue then
            (((U i).filter fun t => signedValue t = x).card : ℝ) ^ p else 0 :=
        Finset.sum_le_sum hterm
    _ = ∑ i : Fin 5, ∑ x ∈ ((triples A).image signedValue).filter (0 < ·),
          if x ∈ (U i).image signedValue then
            (((U i).filter fun t => signedValue t = x).card : ℝ) ^ p else 0 :=
        Finset.sum_comm
    _ ≤ ∑ i : Fin 5, ∑ x ∈ (U i).image signedValue,
          (((U i).filter fun t => signedValue t = x).card : ℝ) ^ p := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro x hx
        exact (Finset.mem_filter.mp hx).2

private lemma encode_toNat_cast {d : ℕ} {f : Fin d → ℤ} (hf : ∀ i, f i ∈ E) :
    (((encode d f).toNat : ℕ) : ℝ) = (encode d f : ℝ) := by
  have h1 : (0 : ℤ) ≤ encode d f := le_trans (by positivity) (encode_bounds hf).1
  exact_mod_cast Int.toNat_of_nonneg h1

/-- Lower bound on `negativeMass (Ad d) p`: `≥ (8 * fp p) ^ d`. -/
private lemma negativeMass_Ad_ge (d : ℕ) (p : ℝ) :
    (8 * fp p) ^ d ≤ negativeMass (Ad d) p := by
  classical
  unfold negativeMass mass OMA.S_mo_447880.multiplicity
  let φ : (Fin d → ℤ) × ℕ → ℝ := fun ur =>
    ((2 * (50 : ℤ) ^ d + ∑ i : Fin d, ur.1 i * (50 : ℤ) ^ i.val : ℤ) -
      (((ur.2 + 1) * Dd d : ℕ) : ℤ) : ℝ)
  let dom : Finset ((Fin d → ℤ) × ℕ) := piEAdd d ×ˢ Finset.range (kd d)
  have hmem : ∀ ur ∈ dom, φ ur ∈ ((triples (Ad d)).image signedValue).filter (· < 0) := by
    intro ⟨u, r⟩ hur
    simp only [dom, Finset.mem_product, piEAdd, Fintype.mem_piFinset, Finset.mem_range] at hur
    have hfg : ∀ i : Fin d, ∃ ab ∈ E ×ˢ E, ab.1 + ab.2 = u i :=
      fun i => Finset.mem_image.mp (hur.1 i)
    choose ab habE habEq using hfg
    let f : Fin d → ℤ := fun i => (ab i).1
    let g : Fin d → ℤ := fun i => (ab i).2
    have hfE : ∀ i, f i ∈ E := fun i => (Finset.mem_product.mp (habE i)).1
    have hgE : ∀ i, g i ∈ E := fun i => (Finset.mem_product.mp (habE i)).2
    have hsf : (encode d f).toNat ∈ Sd d :=
      Finset.mem_image.mpr ⟨f, Fintype.mem_piFinset.mpr hfE, rfl⟩
    have hsg : (encode d g).toNat ∈ Sd d :=
      Finset.mem_image.mpr ⟨g, Fintype.mem_piFinset.mpr hgE, rfl⟩
    have htr : (r + 1) * Dd d ∈ Td d :=
      Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hur.2, rfl⟩
    have hval : signedValue (((encode d f).toNat : ℝ), ((encode d g).toNat : ℝ), (((r + 1) * Dd d : ℕ) : ℝ)) =
        φ (u, r) := by
      unfold signedValue φ
      rw [encode_toNat_cast hfE, encode_toNat_cast hgE]
      unfold encode
      push_cast
      have hsum : (∑ i : Fin d, (f i : ℝ) * 50 ^ i.val) + ∑ i : Fin d, (g i : ℝ) * 50 ^ i.val =
          ∑ i : Fin d, (u i : ℝ) * 50 ^ i.val := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : (f i : ℝ) + (g i : ℝ) = (u i : ℝ) := by exact_mod_cast habEq i
        linear_combination (50 : ℝ) ^ i.val * this
      linarith
    have hneg : φ (u, r) < 0 := by
      rw [← hval]
      unfold signedValue
      have hsf_bd := (Sd_bounds hsf).2
      have hsg_bd := (Sd_bounds hsg).2
      have h50 : (0 : ℝ) < (50 : ℝ) ^ d := by positivity
      have hD : (10 : ℝ) * (50 : ℝ) ^ d ≤ (((r + 1) * Dd d : ℕ) : ℝ) := by
        unfold Dd; push_cast
        have : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith
        nlinarith
      have hsfR : ((encode d f).toNat : ℝ) < 2 * (50 : ℝ) ^ d := by exact_mod_cast hsf_bd
      have hsgR : ((encode d g).toNat : ℝ) < 2 * (50 : ℝ) ^ d := by exact_mod_cast hsg_bd
      linarith
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, ?_, hval⟩, hneg⟩
    rw [triples, Finset.mem_product, Finset.mem_product]
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_union_left _ hsf),
      Finset.mem_image_of_mem _ (Finset.mem_union_left _ hsg),
      Finset.mem_image_of_mem _ (Finset.mem_union_right _ htr)⟩
  have hu_bd : ∀ (u : Fin d → ℤ), (∀ i, u i ∈ EAdd) →
      0 ≤ ∑ i : Fin d, u i * (50 : ℤ) ^ i.val ∧
      ∑ i : Fin d, u i * (50 : ℤ) ^ i.val < 2 * (50 : ℤ) ^ d := fun u hu => by
    have h1 : ∀ i, 0 ≤ u i ∧ u i ≤ 28 := fun i => by
      rcases Finset.mem_image.mp (hu i) with ⟨ab, hab, habEq⟩
      have ha := E_bounds (Finset.mem_product.mp hab).1
      have hb := E_bounds (Finset.mem_product.mp hab).2
      omega
    refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (h1 i).1 (by positivity), ?_⟩
    have hle : ∑ i : Fin d, u i * (50 : ℤ) ^ i.val ≤
        2 * ∑ i : Fin d, (14 : ℤ) * (50 : ℤ) ^ i.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => by
        have := (h1 i).2; nlinarith [pow_nonneg (by norm_num : (0 : ℤ) ≤ 50) i.val]
    linarith [sum_geom50_lt d]
  have hinj : Set.InjOn φ (dom : Set ((Fin d → ℤ) × ℕ)) := by
    intro ⟨u₁, r₁⟩ h₁ ⟨u₂, r₂⟩ h₂ heq
    simp only [Finset.mem_coe, dom, Finset.mem_product, piEAdd, Fintype.mem_piFinset, Finset.mem_range] at h₁ h₂
    have heqZ : (2 * (50 : ℤ) ^ d + ∑ i : Fin d, u₁ i * (50 : ℤ) ^ i.val) -
        ((r₁ + 1) * Dd d : ℕ) =
        (2 * (50 : ℤ) ^ d + ∑ i : Fin d, u₂ i * (50 : ℤ) ^ i.val) -
        ((r₂ + 1) * Dd d : ℕ) := by
      have : (((2 * (50 : ℤ) ^ d + ∑ i : Fin d, u₁ i * (50 : ℤ) ^ i.val) -
          ((r₁ + 1) * Dd d : ℕ) : ℤ) : ℝ) =
          (((2 * (50 : ℤ) ^ d + ∑ i : Fin d, u₂ i * (50 : ℤ) ^ i.val) -
          ((r₂ + 1) * Dd d : ℕ) : ℤ) : ℝ) := by
        simpa [φ] using heq
      exact Int.cast_injective this
    have hbd1 := hu_bd u₁ h₁.1
    have hbd2 := hu_bd u₂ h₂.1
    have hr : r₁ = r₂ := by
      unfold Dd at heqZ
      push_cast at heqZ
      have h50 : (0 : ℤ) < (50 : ℤ) ^ d := by positivity
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (1 : ℤ) ≤ (r₂ : ℤ) - (r₁ : ℤ) := by omega
        nlinarith
      · have : (1 : ℤ) ≤ (r₁ : ℤ) - (r₂ : ℤ) := by omega
        nlinarith
    subst hr
    have hsum_eq : ∑ i : Fin d, (u₁ i - u₂ i) * (50 : ℤ) ^ i.val = 0 := by
      have : ∑ i : Fin d, (u₁ i - u₂ i) * (50 : ℤ) ^ i.val =
          (∑ i : Fin d, u₁ i * (50 : ℤ) ^ i.val) - ∑ i : Fin d, u₂ i * (50 : ℤ) ^ i.val := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hzero := base50_unique d (fun i => u₁ i - u₂ i) (fun i => by
      rcases Finset.mem_image.mp (h₁.1 i) with ⟨ab1, hab1, hu1⟩
      rcases Finset.mem_image.mp (h₂.1 i) with ⟨ab2, hab2, hu2⟩
      have := E_bounds (Finset.mem_product.mp hab1).1
      have := E_bounds (Finset.mem_product.mp hab1).2
      have := E_bounds (Finset.mem_product.mp hab2).1
      have := E_bounds (Finset.mem_product.mp hab2).2
      omega) hsum_eq
    exact Prod.ext (funext fun i => by linarith [hzero i]) rfl
  have hmult : ∀ ur ∈ dom,
      ((triples (Ad d)).filter fun t => signedValue t = φ ur).card = ∏ i : Fin d, rAdd (ur.1 i) := by
    intro ⟨u, r⟩ hur
    simp only [dom, Finset.mem_product, piEAdd, Fintype.mem_piFinset, Finset.mem_range] at hur
    have hprod : (∏ i : Fin d, rAdd (u i)) =
        (Fintype.piFinset fun i : Fin d => (E ×ˢ E).filter fun ab => ab.1 + ab.2 = u i).card := by
      rw [Fintype.card_piFinset]; rfl
    rw [hprod]
    symm
    refine Finset.card_bij
      (fun fg _ => (((encode d (fun i => (fg i).1)).toNat : ℝ),
                    ((encode d (fun i => (fg i).2)).toNat : ℝ),
                    (((r + 1) * Dd d : ℕ) : ℝ))) ?_ ?_ ?_
    · intro fg hfg
      rw [Fintype.mem_piFinset] at hfg
      have hfE : ∀ i, (fg i).1 ∈ E := fun i => (Finset.mem_product.mp (Finset.mem_filter.mp (hfg i)).1).1
      have hgE : ∀ i, (fg i).2 ∈ E := fun i => (Finset.mem_product.mp (Finset.mem_filter.mp (hfg i)).1).2
      have hsf : (encode d (fun i => (fg i).1)).toNat ∈ Sd d :=
        Finset.mem_image.mpr ⟨_, Fintype.mem_piFinset.mpr hfE, rfl⟩
      have hsg : (encode d (fun i => (fg i).2)).toNat ∈ Sd d :=
        Finset.mem_image.mpr ⟨_, Fintype.mem_piFinset.mpr hgE, rfl⟩
      have htr : (r + 1) * Dd d ∈ Td d :=
        Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hur.2, rfl⟩
      rw [Finset.mem_filter, triples, Finset.mem_product, Finset.mem_product]
      refine ⟨⟨Finset.mem_image_of_mem _ (Finset.mem_union_left _ hsf),
               Finset.mem_image_of_mem _ (Finset.mem_union_left _ hsg),
               Finset.mem_image_of_mem _ (Finset.mem_union_right _ htr)⟩, ?_⟩
      unfold signedValue φ
      rw [encode_toNat_cast hfE, encode_toNat_cast hgE]
      unfold encode; push_cast
      have hsum : (∑ i : Fin d, ((fg i).1 : ℝ) * 50 ^ i.val) +
          ∑ i : Fin d, ((fg i).2 : ℝ) * 50 ^ i.val = ∑ i : Fin d, (u i : ℝ) * 50 ^ i.val := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : ((fg i).1 : ℝ) + ((fg i).2 : ℝ) = (u i : ℝ) := by
          exact_mod_cast (Finset.mem_filter.mp (hfg i)).2
        linear_combination (50 : ℝ) ^ i.val * this
      linarith
    · intro fg₁ h₁ fg₂ h₂ heq
      rw [Fintype.mem_piFinset] at h₁ h₂
      simp only [Prod.mk.injEq] at heq
      have hf1 : ∀ i, (fg₁ i).1 ∈ E := fun i => (Finset.mem_product.mp (Finset.mem_filter.mp (h₁ i)).1).1
      have hg1 : ∀ i, (fg₁ i).2 ∈ E := fun i => (Finset.mem_product.mp (Finset.mem_filter.mp (h₁ i)).1).2
      have hf2 : ∀ i, (fg₂ i).1 ∈ E := fun i => (Finset.mem_product.mp (Finset.mem_filter.mp (h₂ i)).1).1
      have hg2 : ∀ i, (fg₂ i).2 ∈ E := fun i => (Finset.mem_product.mp (Finset.mem_filter.mp (h₂ i)).1).2
      have h50 : (0 : ℤ) ≤ (50 : ℤ) ^ d := by positivity
      have heqf : encode d (fun i => (fg₁ i).1) = encode d (fun i => (fg₂ i).1) := by
        have hcast : (encode d (fun i => (fg₁ i).1)).toNat = (encode d (fun i => (fg₂ i).1)).toNat :=
          Nat.cast_injective heq.1
        have := encode_bounds hf1; have := encode_bounds hf2; omega
      have heqg : encode d (fun i => (fg₁ i).2) = encode d (fun i => (fg₂ i).2) := by
        have hcast : (encode d (fun i => (fg₁ i).2)).toNat = (encode d (fun i => (fg₂ i).2)).toNat :=
          Nat.cast_injective heq.2.1
        have := encode_bounds hg1; have := encode_bounds hg2; omega
      have hf_eq := encode_injOn d (Fintype.mem_piFinset.mpr hf1) (Fintype.mem_piFinset.mpr hf2) heqf
      have hg_eq := encode_injOn d (Fintype.mem_piFinset.mpr hg1) (Fintype.mem_piFinset.mpr hg2) heqg
      ext i
      · exact congrFun hf_eq i
      · exact congrFun hg_eq i
    · rintro ⟨ta, tb, tc⟩ ht
      rw [Finset.mem_filter, triples, Finset.mem_product, Finset.mem_product] at ht
      rcases ht with ⟨⟨ha, hb, hc⟩, hval⟩
      rcases Finset.mem_image.mp ha with ⟨a, haB, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b, hbB, rfl⟩
      rcases Finset.mem_image.mp hc with ⟨c, hcB, rfl⟩
      have hvalZ : (a : ℤ) + (b : ℤ) - (c : ℤ) =
          (2 * (50 : ℤ) ^ d + ∑ i : Fin d, u i * (50 : ℤ) ^ i.val) - ((r + 1) * Dd d : ℕ) := by
        have : (((a : ℤ) + (b : ℤ) - (c : ℤ) : ℤ) : ℝ) =
            (((2 * (50 : ℤ) ^ d + ∑ i : Fin d, u i * (50 : ℤ) ^ i.val) -
              ((r + 1) * Dd d : ℕ) : ℤ) : ℝ) := by
          simpa [signedValue, φ] using hval
        exact Int.cast_injective this
      have hbd := hu_bd u hur.1
      have h50 : (0 : ℤ) < (50 : ℤ) ^ d := by positivity
      have hmod : ∀ (q : ℤ) (rem : ℤ),
          q * (10 * (50 : ℤ) ^ d) + rem =
            -((r + 1 : ℤ)) * (10 * (50 : ℤ) ^ d) + (2 * (50 : ℤ) ^ d + ∑ i : Fin d, u i * (50 : ℤ) ^ i.val) →
          -(2 * (50 : ℤ) ^ d) < rem → rem < 2 * (50 : ℤ) ^ d → False := by
        intro q rem heq hlo hhi
        have hdiff : (q + (r + 1 : ℤ)) * (10 * (50 : ℤ) ^ d) =
            (2 * (50 : ℤ) ^ d + ∑ i : Fin d, u i * (50 : ℤ) ^ i.val) - rem := by linarith
        have hpos : 0 < (q + (r + 1 : ℤ)) * (10 * (50 : ℤ) ^ d) := by linarith
        have hlt : (q + (r + 1 : ℤ)) * (10 * (50 : ℤ) ^ d) < 6 * (50 : ℤ) ^ d := by linarith
        have hq1 : 1 ≤ q + (r + 1 : ℤ) := by nlinarith
        nlinarith
      have h50N : ((50 ^ d : ℕ) : ℤ) = (50 : ℤ) ^ d := by norm_cast
      have haS : a ∈ Sd d := by
        rcases Finset.mem_union.mp haB with hs | ht
        · exact hs
        · exfalso
          rcases Finset.mem_image.mp ht with ⟨ra, _, rfl⟩
          rcases Finset.mem_union.mp hbB with hbs | hbt <;>
          rcases Finset.mem_union.mp hcB with hcs | hct
          · have hb0 := Sd_bounds hbs; have hc0 := Sd_bounds hcs
            exact hmod (ra + 1) ((b : ℤ) - c) (by unfold Dd at hvalZ; push_cast at hvalZ ⊢; linarith)
              (by omega) (by omega)
          · rcases Finset.mem_image.mp hct with ⟨rc, _, rfl⟩
            have hb0 := Sd_bounds hbs
            exact hmod ((ra + 1 : ℤ) - (rc + 1)) (b : ℤ)
              (by unfold Dd at hvalZ; push_cast at hvalZ ⊢; linarith) (by omega) (by omega)
          · rcases Finset.mem_image.mp hbt with ⟨rb, _, rfl⟩
            have hc0 := Sd_bounds hcs
            exact hmod ((ra + 1 : ℤ) + (rb + 1)) (-(c : ℤ))
              (by unfold Dd at hvalZ; push_cast at hvalZ ⊢; linarith) (by omega) (by omega)
          · rcases Finset.mem_image.mp hbt with ⟨rb, _, rfl⟩
            rcases Finset.mem_image.mp hct with ⟨rc, _, rfl⟩
            exact hmod ((ra + 1 : ℤ) + (rb + 1) - (rc + 1)) 0
              (by unfold Dd at hvalZ; push_cast at hvalZ ⊢; linarith) (by omega) (by omega)
      have hbS : b ∈ Sd d := by
        rcases Finset.mem_union.mp hbB with hs | ht
        · exact hs
        · exfalso
          rcases Finset.mem_image.mp ht with ⟨rb, _, rfl⟩
          have ha0 := Sd_bounds haS
          rcases Finset.mem_union.mp hcB with hcs | hct
          · have hc0 := Sd_bounds hcs
            exact hmod (rb + 1) ((a : ℤ) - c) (by unfold Dd at hvalZ; push_cast at hvalZ ⊢; linarith)
              (by omega) (by omega)
          · rcases Finset.mem_image.mp hct with ⟨rc, _, rfl⟩
            exact hmod ((rb + 1 : ℤ) - (rc + 1)) (a : ℤ)
              (by unfold Dd at hvalZ; push_cast at hvalZ ⊢; linarith) (by omega) (by omega)
      have hcT : c ∈ Td d := by
        rcases Finset.mem_union.mp hcB with hcs | hct
        · exfalso
          have ha0 := Sd_bounds haS; have hb0 := Sd_bounds hbS; have hc0 := Sd_bounds hcs
          unfold Dd at hvalZ; push_cast at hvalZ
          nlinarith
        · exact hct
      rcases Finset.mem_image.mp haS with ⟨f, hf, rfl⟩
      rcases Finset.mem_image.mp hbS with ⟨g, hg, rfl⟩
      rcases Finset.mem_image.mp hcT with ⟨rc, _, rfl⟩
      have hfE := Fintype.mem_piFinset.mp hf
      have hgE := Fintype.mem_piFinset.mp hg
      have hf0 := encode_bounds hfE
      have hg0 := encode_bounds hgE
      have hfa : ((encode d f).toNat : ℤ) = encode d f := Int.toNat_of_nonneg (by omega)
      have hgb : ((encode d g).toNat : ℤ) = encode d g := Int.toNat_of_nonneg (by omega)
      rw [hfa, hgb] at hvalZ
      have hrc : rc = r := by
        unfold Dd at hvalZ; push_cast at hvalZ
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (1 : ℤ) ≤ (r : ℤ) - (rc : ℤ) := by omega
          nlinarith
        · have : (1 : ℤ) ≤ (rc : ℤ) - (r : ℤ) := by omega
          nlinarith
      subst hrc
      have hsum_eq : ∑ i : Fin d, (f i + g i - u i) * (50 : ℤ) ^ i.val = 0 := by
        unfold encode at hvalZ
        have : ∑ i : Fin d, (f i + g i - u i) * (50 : ℤ) ^ i.val =
            (∑ i : Fin d, f i * (50 : ℤ) ^ i.val) + (∑ i : Fin d, g i * (50 : ℤ) ^ i.val) -
            ∑ i : Fin d, u i * (50 : ℤ) ^ i.val := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        linarith
      have hzero := base50_unique d (fun j => f j + g j - u j) (fun j => by
        rcases Finset.mem_image.mp (hur.1 j) with ⟨ab, hab, huj⟩
        have := E_bounds (hfE j); have := E_bounds (hgE j)
        have := E_bounds (Finset.mem_product.mp hab).1
        have := E_bounds (Finset.mem_product.mp hab).2
        omega) hsum_eq
      refine ⟨fun i => (f i, g i), ?_, rfl⟩
      rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hfE i, hgE i⟩, by linarith [hzero i]⟩
  calc (8 * fp p) ^ d
      = (kd d : ℝ) * (fp p) ^ d := by unfold kd; rw [mul_pow]; norm_cast
    _ = ∑ ur ∈ dom, (∏ i : Fin d, (rAdd (ur.1 i) : ℝ) ^ p) := by
        unfold dom
        rw [Finset.sum_product_right]
        dsimp only
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        congr 1
        unfold fp piEAdd
        exact (sum_piFinset_prod EAdd (fun u => (rAdd u : ℝ) ^ p) d).symm
    _ = ∑ ur ∈ dom, (((triples (Ad d)).filter fun t => signedValue t = φ ur).card : ℝ) ^ p := by
        refine Finset.sum_congr rfl fun ur hur => ?_
        rw [hmult ur hur, Nat.cast_prod, Real.finsetProd_rpow _ _ (fun i _ => Nat.cast_nonneg _)]
    _ = ∑ x ∈ dom.image φ, (((triples (Ad d)).filter fun t => signedValue t = x).card : ℝ) ^ p := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ x ∈ ((triples (Ad d)).image signedValue).filter (· < 0),
          (((triples (Ad d)).filter fun t => signedValue t = x).card : ℝ) ^ p := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨ur, hur, rfl⟩
        exact hmem ur hur

/-! ### Part 5: Upper bounds on the 5 positive classes and asymptotic victory -/

private noncomputable def sumPow (k : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) ^ p

private lemma sumPow_le_nonneg {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) :
    sumPow k p ≤ (k : ℝ) * (k : ℝ) ^ p := by
  unfold sumPow
  calc ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) ^ p
      ≤ ∑ _j ∈ Finset.range k, (k : ℝ) ^ p := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hle : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
        exact Real.rpow_le_rpow (by positivity) hle hp0
    _ = (k : ℝ) * (k : ℝ) ^ p := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma sumPow_le_neg_ge_neg_one {k : ℕ} {p : ℝ} (hp0 : p ≤ 0) :
    sumPow k p ≤ (k : ℝ) := by
  unfold sumPow
  calc ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) ^ p
      ≤ ∑ _j ∈ Finset.range k, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hge : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
        exact Real.rpow_le_one_of_one_le_of_nonpos hge hp0
    _ = (k : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma sumPow_le_lt_neg_one {k : ℕ} (hk : 0 < k) {p : ℝ} (hp : p ≤ -1) :
    sumPow k p ≤ 2 * Real.sqrt k := by
  classical
  unfold sumPow
  have h1 : ∀ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) ^ p ≤ ((j + 1 : ℕ) : ℝ)⁻¹ := fun j _ => by
    have hge : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    calc ((j + 1 : ℕ) : ℝ) ^ p ≤ ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hge hp
      _ = ((j + 1 : ℕ) : ℝ)⁻¹ := Real.rpow_neg_one _
  let m : ℕ := Nat.floor (Real.sqrt k)
  have hm_le : (m : ℝ) ≤ Real.sqrt k := Nat.floor_le (Real.sqrt_nonneg _)
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  calc ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) ^ p
      ≤ ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ)⁻¹ := Finset.sum_le_sum h1
    _ = (∑ j ∈ (Finset.range k).filter (fun j => j < m), ((j + 1 : ℕ) : ℝ)⁻¹) +
        (∑ j ∈ (Finset.range k).filter (fun j => ¬ j < m), ((j + 1 : ℕ) : ℝ)⁻¹) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ (m : ℝ) + (k : ℝ) / Real.sqrt k := by
        apply add_le_add
        · calc ∑ j ∈ (Finset.range k).filter (fun j => j < m), ((j + 1 : ℕ) : ℝ)⁻¹
              ≤ ∑ _j ∈ (Finset.range k).filter (fun j => j < m), (1 : ℝ) :=
                Finset.sum_le_sum fun j _ => inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos j)
            _ = (((Finset.range k).filter (fun j => j < m)).card : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ (m : ℝ) := by
                have hsub : (Finset.range k).filter (fun j => j < m) ⊆ Finset.range m :=
                  fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
                have := Finset.card_le_card hsub
                rw [Finset.card_range] at this
                exact_mod_cast this
        · calc ∑ j ∈ (Finset.range k).filter (fun j => ¬ j < m), ((j + 1 : ℕ) : ℝ)⁻¹
              ≤ ∑ _j ∈ (Finset.range k).filter (fun j => ¬ j < m), (Real.sqrt k)⁻¹ := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hge : m ≤ j := Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
                have hlt : Real.sqrt k < ((j + 1 : ℕ) : ℝ) := by
                  have hfl := Nat.lt_floor_add_one (Real.sqrt k)
                  have : (m : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hge
                  linarith
                exact inv_anti₀ hsqrt_pos hlt.le
            _ = (((Finset.range k).filter (fun j => ¬ j < m)).card : ℝ) * (Real.sqrt k)⁻¹ := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (k : ℝ) * (Real.sqrt k)⁻¹ := by
                have hle : ((Finset.range k).filter (fun j => ¬ j < m)).card ≤ k := by
                  calc ((Finset.range k).filter (fun j => ¬ j < m)).card ≤ (Finset.range k).card :=
                        Finset.card_filter_le _ _
                    _ = k := Finset.card_range k
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)
            _ = (k : ℝ) / Real.sqrt k := by rw [div_eq_mul_inv]
    _ ≤ 2 * Real.sqrt k := by
        have hdiv : (k : ℝ) / Real.sqrt k = Real.sqrt k := by
          rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt (Nat.cast_nonneg k)]
        linarith

private lemma classMass_U0 (d : ℕ) (p : ℝ) :
    classMass (SdR d ×ˢ (SdR d ×ˢ SdR d)) p = (f3 p) ^ d := by
  classical
  unfold classMass
  let φ : (Fin d → ℤ) → ℝ := fun w => ((50 : ℤ) ^ d + ∑ i : Fin d, w i * (50 : ℤ) ^ i.val : ℝ)
  have himg : (SdR d ×ˢ (SdR d ×ˢ SdR d)).image signedValue = (piETri d).image φ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_product, SdR, Sd]
    constructor
    · rintro ⟨⟨ta, tb, tc⟩, ⟨⟨a, ⟨fa, hfa, rfl⟩, rfl⟩, ⟨b, ⟨fb, hfb, rfl⟩, rfl⟩, ⟨c, ⟨fc, hfc, rfl⟩, rfl⟩⟩, rfl⟩
      have hfaE := Fintype.mem_piFinset.mp hfa
      have hfbE := Fintype.mem_piFinset.mp hfb
      have hfcE := Fintype.mem_piFinset.mp hfc
      refine ⟨fun i => fa i + fb i - fc i, Fintype.mem_piFinset.mpr fun i =>
        Finset.mem_image.mpr ⟨(fa i, fb i, fc i),
          Finset.mem_product.mpr ⟨hfaE i, Finset.mem_product.mpr ⟨hfbE i, hfcE i⟩⟩, rfl⟩, ?_⟩
      unfold signedValue φ
      rw [encode_toNat_cast hfaE, encode_toNat_cast hfbE, encode_toNat_cast hfcE]
      unfold encode; push_cast
      have hsum : (∑ i : Fin d, (fa i : ℝ) * 50 ^ i.val) + (∑ i : Fin d, (fb i : ℝ) * 50 ^ i.val) -
          ∑ i : Fin d, (fc i : ℝ) * 50 ^ i.val =
          ∑ i : Fin d, ((fa i : ℝ) + (fb i : ℝ) - (fc i : ℝ)) * 50 ^ i.val := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    · rintro ⟨w, hw, rfl⟩
      have hw' := Fintype.mem_piFinset.mp hw
      have hpick : ∀ i : Fin d, ∃ t ∈ E ×ˢ (E ×ˢ E), t.1 + t.2.1 - t.2.2 = w i :=
        fun i => Finset.mem_image.mp (hw' i)
      choose t htE htEq using hpick
      have hf1 : ∀ i, (t i).1 ∈ E := fun i => (Finset.mem_product.mp (htE i)).1
      have hf2 : ∀ i, (t i).2.1 ∈ E := fun i => (Finset.mem_product.mp (Finset.mem_product.mp (htE i)).2).1
      have hf3 : ∀ i, (t i).2.2 ∈ E := fun i => (Finset.mem_product.mp (Finset.mem_product.mp (htE i)).2).2
      refine ⟨(((encode d (fun i => (t i).1)).toNat : ℝ),
               ((encode d (fun i => (t i).2.1)).toNat : ℝ),
               ((encode d (fun i => (t i).2.2)).toNat : ℝ)), ?_, ?_⟩
      · exact ⟨⟨_, ⟨_, Fintype.mem_piFinset.mpr hf1, rfl⟩, rfl⟩,
               ⟨_, ⟨_, Fintype.mem_piFinset.mpr hf2, rfl⟩, rfl⟩,
               ⟨_, ⟨_, Fintype.mem_piFinset.mpr hf3, rfl⟩, rfl⟩⟩
      · unfold signedValue φ
        rw [encode_toNat_cast hf1, encode_toNat_cast hf2, encode_toNat_cast hf3]
        unfold encode; push_cast
        have hsum : (∑ i : Fin d, ((t i).1 : ℝ) * 50 ^ i.val) + (∑ i : Fin d, ((t i).2.1 : ℝ) * 50 ^ i.val) -
            ∑ i : Fin d, ((t i).2.2 : ℝ) * 50 ^ i.val = ∑ i : Fin d, (w i : ℝ) * 50 ^ i.val := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have : ((t i).1 : ℝ) + ((t i).2.1 : ℝ) - ((t i).2.2 : ℝ) = (w i : ℝ) := by exact_mod_cast htEq i
          linear_combination (50 : ℝ) ^ i.val * this
        linarith
  have hinj : Set.InjOn φ (piETri d : Set (Fin d → ℤ)) := by
    intro w₁ h₁ w₂ h₂ heq
    have h1 := Fintype.mem_piFinset.mp (Finset.mem_coe.mp h₁)
    have h2 := Fintype.mem_piFinset.mp (Finset.mem_coe.mp h₂)
    have heqZ : (50 : ℤ) ^ d + ∑ i : Fin d, w₁ i * (50 : ℤ) ^ i.val =
        (50 : ℤ) ^ d + ∑ i : Fin d, w₂ i * (50 : ℤ) ^ i.val := by
      have : (((50 : ℤ) ^ d + ∑ i : Fin d, w₁ i * (50 : ℤ) ^ i.val : ℤ) : ℝ) =
          (((50 : ℤ) ^ d + ∑ i : Fin d, w₂ i * (50 : ℤ) ^ i.val : ℤ) : ℝ) := by
        simpa [φ] using heq
      exact Int.cast_injective this
    have hsum_eq : ∑ i : Fin d, (w₁ i - w₂ i) * (50 : ℤ) ^ i.val = 0 := by
      have : ∑ i : Fin d, (w₁ i - w₂ i) * (50 : ℤ) ^ i.val =
          (∑ i : Fin d, w₁ i * (50 : ℤ) ^ i.val) - ∑ i : Fin d, w₂ i * (50 : ℤ) ^ i.val := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hzero := base50_unique d (fun i => w₁ i - w₂ i) (fun i => by
      rcases Finset.mem_image.mp (h1 i) with ⟨t1, ht1, hw1⟩
      rcases Finset.mem_image.mp (h2 i) with ⟨t2, ht2, hw2⟩
      have := E_bounds (Finset.mem_product.mp ht1).1
      have := E_bounds (Finset.mem_product.mp (Finset.mem_product.mp ht1).2).1
      have := E_bounds (Finset.mem_product.mp (Finset.mem_product.mp ht1).2).2
      have := E_bounds (Finset.mem_product.mp ht2).1
      have := E_bounds (Finset.mem_product.mp (Finset.mem_product.mp ht2).2).1
      have := E_bounds (Finset.mem_product.mp (Finset.mem_product.mp ht2).2).2
      omega) hsum_eq
    exact funext fun i => by linarith [hzero i]
  have hcard : ∀ w ∈ piETri d,
      ((SdR d ×ˢ (SdR d ×ˢ SdR d)).filter fun t => signedValue t = φ w).card =
        ∏ i : Fin d, rTri (w i) := by
    intro w hw
    have hw' := Fintype.mem_piFinset.mp hw
    have hprod : (∏ i : Fin d, rTri (w i)) =
        (Fintype.piFinset fun i : Fin d => (E ×ˢ (E ×ˢ E)).filter fun t => t.1 + t.2.1 - t.2.2 = w i).card := by
      rw [Fintype.card_piFinset]; rfl
    rw [hprod]
    symm
    refine Finset.card_bij
      (fun t _ => (((encode d (fun i => (t i).1)).toNat : ℝ),
                   ((encode d (fun i => (t i).2.1)).toNat : ℝ),
                   ((encode d (fun i => (t i).2.2)).toNat : ℝ))) ?_ ?_ ?_
    · intro t ht
      rw [Fintype.mem_piFinset] at ht
      have hf1 : ∀ i, (t i).1 ∈ E := fun i => (Finset.mem_product.mp (Finset.mem_filter.mp (ht i)).1).1
      have hf2 : ∀ i, (t i).2.1 ∈ E := fun i => (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp (ht i)).1).2).1
      have hf3 : ∀ i, (t i).2.2 ∈ E := fun i => (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp (ht i)).1).2).2
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
      refine ⟨⟨Finset.mem_image_of_mem _ (Finset.mem_image.mpr ⟨_, Fintype.mem_piFinset.mpr hf1, rfl⟩),
               Finset.mem_image_of_mem _ (Finset.mem_image.mpr ⟨_, Fintype.mem_piFinset.mpr hf2, rfl⟩),
               Finset.mem_image_of_mem _ (Finset.mem_image.mpr ⟨_, Fintype.mem_piFinset.mpr hf3, rfl⟩)⟩, ?_⟩
      unfold signedValue φ
      rw [encode_toNat_cast hf1, encode_toNat_cast hf2, encode_toNat_cast hf3]
      unfold encode; push_cast
      have hsum : (∑ i : Fin d, ((t i).1 : ℝ) * 50 ^ i.val) + (∑ i : Fin d, ((t i).2.1 : ℝ) * 50 ^ i.val) -
          ∑ i : Fin d, ((t i).2.2 : ℝ) * 50 ^ i.val = ∑ i : Fin d, (w i : ℝ) * 50 ^ i.val := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : ((t i).1 : ℝ) + ((t i).2.1 : ℝ) - ((t i).2.2 : ℝ) = (w i : ℝ) := by
          exact_mod_cast (Finset.mem_filter.mp (ht i)).2
        linear_combination (50 : ℝ) ^ i.val * this
      linarith
    · intro t₁ h₁ t₂ h₂ heq
      rw [Fintype.mem_piFinset] at h₁ h₂
      simp only [Prod.mk.injEq] at heq
      have hf1 : ∀ i, (t₁ i).1 ∈ E := fun i => (Finset.mem_product.mp (Finset.mem_filter.mp (h₁ i)).1).1
      have hg1 : ∀ i, (t₁ i).2.1 ∈ E := fun i => (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp (h₁ i)).1).2).1
      have hh1 : ∀ i, (t₁ i).2.2 ∈ E := fun i => (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp (h₁ i)).1).2).2
      have hf2 : ∀ i, (t₂ i).1 ∈ E := fun i => (Finset.mem_product.mp (Finset.mem_filter.mp (h₂ i)).1).1
      have hg2 : ∀ i, (t₂ i).2.1 ∈ E := fun i => (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp (h₂ i)).1).2).1
      have hh2 : ∀ i, (t₂ i).2.2 ∈ E := fun i => (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp (h₂ i)).1).2).2
      have h50 : (0 : ℤ) ≤ (50 : ℤ) ^ d := by positivity
      have e1 : encode d (fun i => (t₁ i).1) = encode d (fun i => (t₂ i).1) := by
        have := Nat.cast_injective heq.1; have := encode_bounds hf1; have := encode_bounds hf2; omega
      have e2 : encode d (fun i => (t₁ i).2.1) = encode d (fun i => (t₂ i).2.1) := by
        have := Nat.cast_injective heq.2.1; have := encode_bounds hg1; have := encode_bounds hg2; omega
      have e3 : encode d (fun i => (t₁ i).2.2) = encode d (fun i => (t₂ i).2.2) := by
        have := Nat.cast_injective heq.2.2; have := encode_bounds hh1; have := encode_bounds hh2; omega
      have q1 := encode_injOn d (Fintype.mem_piFinset.mpr hf1) (Fintype.mem_piFinset.mpr hf2) e1
      have q2 := encode_injOn d (Fintype.mem_piFinset.mpr hg1) (Fintype.mem_piFinset.mpr hg2) e2
      have q3 := encode_injOn d (Fintype.mem_piFinset.mpr hh1) (Fintype.mem_piFinset.mpr hh2) e3
      ext i
      · exact congrFun q1 i
      · exact congrFun q2 i
      · exact congrFun q3 i
    · rintro ⟨ta, tb, tc⟩ ht
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht
      rcases ht with ⟨⟨ha, hb, hc⟩, hval⟩
      rcases Finset.mem_image.mp ha with ⟨a, haS, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b, hbS, rfl⟩
      rcases Finset.mem_image.mp hc with ⟨c, hcS, rfl⟩
      rcases Finset.mem_image.mp haS with ⟨fa, hfa, rfl⟩
      rcases Finset.mem_image.mp hbS with ⟨fb, hfb, rfl⟩
      rcases Finset.mem_image.mp hcS with ⟨fc, hfc, rfl⟩
      have hfaE := Fintype.mem_piFinset.mp hfa
      have hfbE := Fintype.mem_piFinset.mp hfb
      have hfcE := Fintype.mem_piFinset.mp hfc
      have hvalZ : encode d fa + encode d fb - encode d fc =
          (50 : ℤ) ^ d + ∑ i : Fin d, w i * (50 : ℤ) ^ i.val := by
        have : ((encode d fa + encode d fb - encode d fc : ℤ) : ℝ) =
            (((50 : ℤ) ^ d + ∑ i : Fin d, w i * (50 : ℤ) ^ i.val : ℤ) : ℝ) := by
          unfold signedValue φ at hval
          rw [encode_toNat_cast hfaE, encode_toNat_cast hfbE, encode_toNat_cast hfcE] at hval
          simpa using hval
        exact Int.cast_injective this
      have hsum_eq : ∑ i : Fin d, (fa i + fb i - fc i - w i) * (50 : ℤ) ^ i.val = 0 := by
        unfold encode at hvalZ
        have : ∑ i : Fin d, (fa i + fb i - fc i - w i) * (50 : ℤ) ^ i.val =
            (∑ i : Fin d, fa i * (50 : ℤ) ^ i.val) + (∑ i : Fin d, fb i * (50 : ℤ) ^ i.val) -
            (∑ i : Fin d, fc i * (50 : ℤ) ^ i.val) - ∑ i : Fin d, w i * (50 : ℤ) ^ i.val := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        linarith
      have hzero := base50_unique d (fun j => fa j + fb j - fc j - w j) (fun j => by
        rcases Finset.mem_image.mp (hw' j) with ⟨t, ht, hwj⟩
        have := E_bounds (hfaE j); have := E_bounds (hfbE j); have := E_bounds (hfcE j)
        have := E_bounds (Finset.mem_product.mp ht).1
        have := E_bounds (Finset.mem_product.mp (Finset.mem_product.mp ht).2).1
        have := E_bounds (Finset.mem_product.mp (Finset.mem_product.mp ht).2).2
        omega) hsum_eq
      refine ⟨fun i => (fa i, fb i, fc i), Fintype.mem_piFinset.mpr fun i =>
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hfaE i, Finset.mem_product.mpr ⟨hfbE i, hfcE i⟩⟩,
          by linarith [hzero i]⟩, rfl⟩
  rw [himg, Finset.sum_image hinj]
  calc ∑ w ∈ piETri d, (((SdR d ×ˢ (SdR d ×ˢ SdR d)).filter fun t => signedValue t = φ w).card : ℝ) ^ p
      = ∑ w ∈ piETri d, ∏ i : Fin d, (rTri (w i) : ℝ) ^ p := by
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [hcard w hw, Nat.cast_prod, Real.finsetProd_rpow _ _ (fun i _ => Nat.cast_nonneg _)]
    _ = (f3 p) ^ d := by
        unfold f3 piETri
        exact sum_piFinset_prod ETri (fun w => (rTri w : ℝ) ^ p) d

private lemma classMass_U1 (d : ℕ) (p : ℝ) :
    classMass ((TdR d ×ˢ (SdR d ×ˢ SdR d)) ∪ (SdR d ×ˢ (TdR d ×ˢ SdR d))) p =
      (2 : ℝ) ^ p * (8 * fm p) ^ d := by
  classical
  unfold classMass
  let U1 := (TdR d ×ˢ (SdR d ×ˢ SdR d)) ∪ (SdR d ×ˢ (TdR d ×ˢ SdR d))
  let φ : (Fin d → ℤ) × ℕ → ℝ := fun vr =>
    ((((vr.2 + 1) * Dd d : ℕ) : ℤ) + ∑ i : Fin d, vr.1 i * (50 : ℤ) ^ i.val : ℝ)
  let dom : Finset ((Fin d → ℤ) × ℕ) := piESub d ×ˢ Finset.range (kd d)
  have hv_bd : ∀ (v : Fin d → ℤ), (∀ i, v i ∈ ESub) →
      -((50 : ℤ) ^ d) < ∑ i : Fin d, v i * (50 : ℤ) ^ i.val ∧
      ∑ i : Fin d, v i * (50 : ℤ) ^ i.val < (50 : ℤ) ^ d := fun v hv => by
    have h1 : ∀ i, -14 ≤ v i ∧ v i ≤ 14 := fun i => by
      rcases Finset.mem_image.mp (hv i) with ⟨ab, hab, habEq⟩
      have := E_bounds (Finset.mem_product.mp hab).1
      have := E_bounds (Finset.mem_product.mp hab).2
      omega
    have hlo : -(∑ i : Fin d, (14 : ℤ) * (50 : ℤ) ^ i.val) ≤ ∑ i : Fin d, v i * (50 : ℤ) ^ i.val := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => by
        have := (h1 i).1; nlinarith [pow_nonneg (by norm_num : (0 : ℤ) ≤ 50) i.val]
    have hhi : ∑ i : Fin d, v i * (50 : ℤ) ^ i.val ≤ ∑ i : Fin d, (14 : ℤ) * (50 : ℤ) ^ i.val :=
      Finset.sum_le_sum fun i _ => by
        have := (h1 i).2; nlinarith [pow_nonneg (by norm_num : (0 : ℤ) ≤ 50) i.val]
    have hlt := sum_geom50_lt d
    exact ⟨by linarith, by linarith⟩
  have himg : U1.image signedValue = dom.image φ := by
    ext x
    simp only [Finset.mem_image, U1, Finset.mem_union, Finset.mem_product, dom, piESub,
      Fintype.mem_piFinset, Finset.mem_range, SdR, Sd, TdR, Td]
    constructor
    · rintro ⟨⟨ta, tb, tc⟩, (⟨⟨_, ⟨r, hr, rfl⟩, rfl⟩, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, ⟨_, ⟨g, hg, rfl⟩, rfl⟩⟩ |
                           ⟨⟨_, ⟨f, hf, rfl⟩, rfl⟩, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, ⟨_, ⟨g, hg, rfl⟩, rfl⟩⟩), rfl⟩
      · have hfE := Fintype.mem_piFinset.mp hf; have hgE := Fintype.mem_piFinset.mp hg
        refine ⟨(fun i => f i - g i, r), ⟨fun i => Finset.mem_image.mpr
          ⟨(f i, g i), Finset.mem_product.mpr ⟨hfE i, hgE i⟩, rfl⟩, hr⟩, ?_⟩
        unfold signedValue φ
        rw [encode_toNat_cast hfE, encode_toNat_cast hgE]; unfold encode; push_cast
        have : (∑ i : Fin d, (f i : ℝ) * 50 ^ i.val) - ∑ i : Fin d, (g i : ℝ) * 50 ^ i.val =
            ∑ i : Fin d, ((f i : ℝ) - (g i : ℝ)) * 50 ^ i.val := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
        linarith
      · have hfE := Fintype.mem_piFinset.mp hf; have hgE := Fintype.mem_piFinset.mp hg
        refine ⟨(fun i => f i - g i, r), ⟨fun i => Finset.mem_image.mpr
          ⟨(f i, g i), Finset.mem_product.mpr ⟨hfE i, hgE i⟩, rfl⟩, hr⟩, ?_⟩
        unfold signedValue φ
        rw [encode_toNat_cast hfE, encode_toNat_cast hgE]; unfold encode; push_cast
        have : (∑ i : Fin d, (f i : ℝ) * 50 ^ i.val) - ∑ i : Fin d, (g i : ℝ) * 50 ^ i.val =
            ∑ i : Fin d, ((f i : ℝ) - (g i : ℝ)) * 50 ^ i.val := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
        linarith
    · rintro ⟨⟨v, r⟩, ⟨hv, hr⟩, rfl⟩
      have hfg : ∀ i : Fin d, ∃ ab ∈ E ×ˢ E, ab.1 - ab.2 = v i := fun i => Finset.mem_image.mp (hv i)
      choose ab habE habEq using hfg
      have hfE : ∀ i, (ab i).1 ∈ E := fun i => (Finset.mem_product.mp (habE i)).1
      have hgE : ∀ i, (ab i).2 ∈ E := fun i => (Finset.mem_product.mp (habE i)).2
      refine ⟨((((r + 1) * Dd d : ℕ) : ℝ), ((encode d (fun i => (ab i).1)).toNat : ℝ),
               ((encode d (fun i => (ab i).2)).toNat : ℝ)), Or.inl
        ⟨⟨_, ⟨r, hr, rfl⟩, rfl⟩, ⟨_, ⟨_, Fintype.mem_piFinset.mpr hfE, rfl⟩, rfl⟩,
         ⟨_, ⟨_, Fintype.mem_piFinset.mpr hgE, rfl⟩, rfl⟩⟩, ?_⟩
      unfold signedValue φ
      rw [encode_toNat_cast hfE, encode_toNat_cast hgE]; unfold encode; push_cast
      have : (∑ i : Fin d, ((ab i).1 : ℝ) * 50 ^ i.val) - ∑ i : Fin d, ((ab i).2 : ℝ) * 50 ^ i.val =
          ∑ i : Fin d, (v i : ℝ) * 50 ^ i.val := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : ((ab i).1 : ℝ) - ((ab i).2 : ℝ) = (v i : ℝ) := by exact_mod_cast habEq i
        linear_combination (50 : ℝ) ^ i.val * this
      linarith
  have hinj : Set.InjOn φ (dom : Set ((Fin d → ℤ) × ℕ)) := by
    intro ⟨v₁, r₁⟩ h₁ ⟨v₂, r₂⟩ h₂ heq
    simp only [Finset.mem_coe, dom, Finset.mem_product, piESub, Fintype.mem_piFinset, Finset.mem_range] at h₁ h₂
    have heqZ : (((r₁ + 1) * Dd d : ℕ) : ℤ) + ∑ i : Fin d, v₁ i * (50 : ℤ) ^ i.val =
        (((r₂ + 1) * Dd d : ℕ) : ℤ) + ∑ i : Fin d, v₂ i * (50 : ℤ) ^ i.val := by
      have : (((((r₁ + 1) * Dd d : ℕ) : ℤ) + ∑ i : Fin d, v₁ i * (50 : ℤ) ^ i.val : ℤ) : ℝ) =
          (((((r₂ + 1) * Dd d : ℕ) : ℤ) + ∑ i : Fin d, v₂ i * (50 : ℤ) ^ i.val : ℤ) : ℝ) := by
        simpa [φ] using heq
      exact Int.cast_injective this
    have hbd1 := hv_bd v₁ h₁.1; have hbd2 := hv_bd v₂ h₂.1
    have hr : r₁ = r₂ := by
      unfold Dd at heqZ; push_cast at heqZ
      have h50 : (0 : ℤ) < (50 : ℤ) ^ d := by positivity
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (1 : ℤ) ≤ (r₂ : ℤ) - (r₁ : ℤ) := by omega
        nlinarith
      · have : (1 : ℤ) ≤ (r₁ : ℤ) - (r₂ : ℤ) := by omega
        nlinarith
    subst hr
    have hsum_eq : ∑ i : Fin d, (v₁ i - v₂ i) * (50 : ℤ) ^ i.val = 0 := by
      have : ∑ i : Fin d, (v₁ i - v₂ i) * (50 : ℤ) ^ i.val =
          (∑ i : Fin d, v₁ i * (50 : ℤ) ^ i.val) - ∑ i : Fin d, v₂ i * (50 : ℤ) ^ i.val := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hzero := base50_unique d (fun i => v₁ i - v₂ i) (fun i => by
      rcases Finset.mem_image.mp (h₁.1 i) with ⟨ab1, hab1, hv1⟩
      rcases Finset.mem_image.mp (h₂.1 i) with ⟨ab2, hab2, hv2⟩
      have := E_bounds (Finset.mem_product.mp hab1).1
      have := E_bounds (Finset.mem_product.mp hab1).2
      have := E_bounds (Finset.mem_product.mp hab2).1
      have := E_bounds (Finset.mem_product.mp hab2).2
      omega) hsum_eq
    exact Prod.ext (funext fun i => by linarith [hzero i]) rfl
  have hcard : ∀ vr ∈ dom,
      (U1.filter fun t => signedValue t = φ vr).card = 2 * ∏ i : Fin d, rSub (vr.1 i) := by
    intro ⟨v, r⟩ hvr
    simp only [dom, Finset.mem_product, piESub, Fintype.mem_piFinset, Finset.mem_range] at hvr
    have hdisj : Disjoint ((TdR d ×ˢ (SdR d ×ˢ SdR d)).filter fun t => signedValue t = φ (v, r))
        ((SdR d ×ˢ (TdR d ×ˢ SdR d)).filter fun t => signedValue t = φ (v, r)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp ht1).1).1
      have h2 := (Finset.mem_product.mp (Finset.mem_filter.mp ht2).1).1
      exact Finset.disjoint_left.mp (SdR_disjoint_TdR d) h2 h1
    have hsplit : (U1.filter fun t => signedValue t = φ (v, r)).card =
        ((TdR d ×ˢ (SdR d ×ˢ SdR d)).filter fun t => signedValue t = φ (v, r)).card +
        ((SdR d ×ˢ (TdR d ×ˢ SdR d)).filter fun t => signedValue t = φ (v, r)).card := by
      unfold U1
      rw [Finset.filter_union, Finset.card_union_of_disjoint hdisj]
    have hswap : ((SdR d ×ˢ (TdR d ×ˢ SdR d)).filter fun t => signedValue t = φ (v, r)).card =
        ((TdR d ×ˢ (SdR d ×ˢ SdR d)).filter fun t => signedValue t = φ (v, r)).card := by
      refine Finset.card_bij (fun t _ => (t.2.1, t.1, t.2.2)) ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht ⊢
        unfold signedValue at ht ⊢
        exact ⟨⟨ht.1.2.1, ht.1.1, ht.1.2.2⟩, by linarith⟩
      · intro t₁ _ t₂ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext heq.2.1 (Prod.ext heq.1 heq.2.2)
      · intro t ht
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht
        refine ⟨(t.2.1, t.1, t.2.2), ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
        unfold signedValue at ht ⊢
        exact ⟨⟨ht.1.2.1, ht.1.1, ht.1.2.2⟩, by linarith⟩
    have hhalf : ((TdR d ×ˢ (SdR d ×ˢ SdR d)).filter fun t => signedValue t = φ (v, r)).card =
        ∏ i : Fin d, rSub (v i) := by
      have hprod : (∏ i : Fin d, rSub (v i)) =
          (Fintype.piFinset fun i : Fin d => (E ×ˢ E).filter fun ab => ab.1 - ab.2 = v i).card := by
        rw [Fintype.card_piFinset]; rfl
      rw [hprod]; symm
      refine Finset.card_bij
        (fun fg _ => ((((r + 1) * Dd d : ℕ) : ℝ),
                      ((encode d (fun i => (fg i).1)).toNat : ℝ),
                      ((encode d (fun i => (fg i).2)).toNat : ℝ))) ?_ ?_ ?_
      · intro fg hfg
        rw [Fintype.mem_piFinset] at hfg
        have hfE : ∀ i, (fg i).1 ∈ E := fun i => (Finset.mem_product.mp (Finset.mem_filter.mp (hfg i)).1).1
        have hgE : ∀ i, (fg i).2 ∈ E := fun i => (Finset.mem_product.mp (Finset.mem_filter.mp (hfg i)).1).2
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
        refine ⟨⟨Finset.mem_image_of_mem _ (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hvr.2, rfl⟩),
                 Finset.mem_image_of_mem _ (Finset.mem_image.mpr ⟨_, Fintype.mem_piFinset.mpr hfE, rfl⟩),
                 Finset.mem_image_of_mem _ (Finset.mem_image.mpr ⟨_, Fintype.mem_piFinset.mpr hgE, rfl⟩)⟩, ?_⟩
        unfold signedValue φ
        rw [encode_toNat_cast hfE, encode_toNat_cast hgE]; unfold encode; push_cast
        have : (∑ i : Fin d, ((fg i).1 : ℝ) * 50 ^ i.val) - ∑ i : Fin d, ((fg i).2 : ℝ) * 50 ^ i.val =
            ∑ i : Fin d, (v i : ℝ) * 50 ^ i.val := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have : ((fg i).1 : ℝ) - ((fg i).2 : ℝ) = (v i : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp (hfg i)).2
          linear_combination (50 : ℝ) ^ i.val * this
        linarith
      · intro fg₁ h₁ fg₂ h₂ heq
        rw [Fintype.mem_piFinset] at h₁ h₂
        simp only [Prod.mk.injEq] at heq
        have hf1 : ∀ i, (fg₁ i).1 ∈ E := fun i => (Finset.mem_product.mp (Finset.mem_filter.mp (h₁ i)).1).1
        have hg1 : ∀ i, (fg₁ i).2 ∈ E := fun i => (Finset.mem_product.mp (Finset.mem_filter.mp (h₁ i)).1).2
        have hf2 : ∀ i, (fg₂ i).1 ∈ E := fun i => (Finset.mem_product.mp (Finset.mem_filter.mp (h₂ i)).1).1
        have hg2 : ∀ i, (fg₂ i).2 ∈ E := fun i => (Finset.mem_product.mp (Finset.mem_filter.mp (h₂ i)).1).2
        have h50 : (0 : ℤ) ≤ (50 : ℤ) ^ d := by positivity
        have e1 : encode d (fun i => (fg₁ i).1) = encode d (fun i => (fg₂ i).1) := by
          have := Nat.cast_injective heq.2.1; have := encode_bounds hf1; have := encode_bounds hf2; omega
        have e2 : encode d (fun i => (fg₁ i).2) = encode d (fun i => (fg₂ i).2) := by
          have := Nat.cast_injective heq.2.2; have := encode_bounds hg1; have := encode_bounds hg2; omega
        have q1 := encode_injOn d (Fintype.mem_piFinset.mpr hf1) (Fintype.mem_piFinset.mpr hf2) e1
        have q2 := encode_injOn d (Fintype.mem_piFinset.mpr hg1) (Fintype.mem_piFinset.mpr hg2) e2
        ext i
        · exact congrFun q1 i
        · exact congrFun q2 i
      · rintro ⟨ta, tb, tc⟩ ht
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht
        rcases ht with ⟨⟨ha, hb, hc⟩, hval⟩
        rcases Finset.mem_image.mp ha with ⟨a, haT, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨b, hbS, rfl⟩
        rcases Finset.mem_image.mp hc with ⟨c, hcS, rfl⟩
        rcases Finset.mem_image.mp haT with ⟨ra, _, rfl⟩
        rcases Finset.mem_image.mp hbS with ⟨fb, hfb, rfl⟩
        rcases Finset.mem_image.mp hcS with ⟨fc, hfc, rfl⟩
        have hfbE := Fintype.mem_piFinset.mp hfb; have hfcE := Fintype.mem_piFinset.mp hfc
        have hvalZ : (((ra + 1) * Dd d : ℕ) : ℤ) + encode d fb - encode d fc =
            (((r + 1) * Dd d : ℕ) : ℤ) + ∑ i : Fin d, v i * (50 : ℤ) ^ i.val := by
          have : (((((ra + 1) * Dd d : ℕ) : ℤ) + encode d fb - encode d fc : ℤ) : ℝ) =
              (((((r + 1) * Dd d : ℕ) : ℤ) + ∑ i : Fin d, v i * (50 : ℤ) ^ i.val : ℤ) : ℝ) := by
            unfold signedValue φ at hval
            rw [encode_toNat_cast hfbE, encode_toNat_cast hfcE] at hval
            simpa using hval
          exact Int.cast_injective this
        have hfb0 := encode_bounds hfbE; have hfc0 := encode_bounds hfcE
        have hbd := hv_bd v hvr.1
        have hra : ra = r := by
          unfold Dd at hvalZ; push_cast at hvalZ
          have h50 : (0 : ℤ) < (50 : ℤ) ^ d := by positivity
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (1 : ℤ) ≤ (r : ℤ) - (ra : ℤ) := by omega
            nlinarith
          · have : (1 : ℤ) ≤ (ra : ℤ) - (r : ℤ) := by omega
            nlinarith
        subst hra
        have hsum_eq : ∑ i : Fin d, (fb i - fc i - v i) * (50 : ℤ) ^ i.val = 0 := by
          unfold encode at hvalZ
          have : ∑ i : Fin d, (fb i - fc i - v i) * (50 : ℤ) ^ i.val =
              (∑ i : Fin d, fb i * (50 : ℤ) ^ i.val) - (∑ i : Fin d, fc i * (50 : ℤ) ^ i.val) -
              ∑ i : Fin d, v i * (50 : ℤ) ^ i.val := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          linarith
        have hzero := base50_unique d (fun j => fb j - fc j - v j) (fun j => by
          rcases Finset.mem_image.mp (hvr.1 j) with ⟨ab, hab, hvj⟩
          have := E_bounds (hfbE j); have := E_bounds (hfcE j)
          have := E_bounds (Finset.mem_product.mp hab).1
          have := E_bounds (Finset.mem_product.mp hab).2
          omega) hsum_eq
        refine ⟨fun i => (fb i, fc i), Fintype.mem_piFinset.mpr fun i =>
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hfbE i, hfcE i⟩, by linarith [hzero i]⟩, rfl⟩
    dsimp only; omega
  rw [himg, Finset.sum_image hinj]
  calc ∑ vr ∈ dom, ((U1.filter fun t => signedValue t = φ vr).card : ℝ) ^ p
      = ∑ vr ∈ dom, (2 : ℝ) ^ p * ∏ i : Fin d, (rSub (vr.1 i) : ℝ) ^ p := by
        refine Finset.sum_congr rfl fun vr hvr => ?_
        rw [hcard vr hvr, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_prod,
          Real.mul_rpow (by norm_num) (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _),
          Real.finsetProd_rpow _ _ (fun i _ => Nat.cast_nonneg _)]
    _ = (2 : ℝ) ^ p * (8 * fm p) ^ d := by
        rw [← Finset.mul_sum]
        congr 1
        unfold dom
        rw [Finset.sum_product_right]
        dsimp only
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [show (kd d : ℝ) * (∑ x ∈ piESub d, ∏ i : Fin d, (rSub (x i) : ℝ) ^ p) =
            (8 : ℝ) ^ d * (fm p) ^ d by
          congr 1
          · unfold kd; norm_cast
          · unfold fm piESub
            exact sum_piFinset_prod ESub (fun v => (rSub v : ℝ) ^ p) d]
        rw [← mul_pow]

private lemma classMass_U2_le (d : ℕ) (p : ℝ) :
    classMass (TdR d ×ˢ (TdR d ×ˢ SdR d)) p ≤ 2 * (8 : ℝ) ^ d * sumPow (kd d) p := by
  classical
  unfold classMass
  let U2 := TdR d ×ˢ (TdR d ×ˢ SdR d)
  let φ : ℕ × ℕ → ℝ := fun ms => (((ms.1 + 2) * Dd d : ℕ) : ℝ) - (ms.2 : ℝ)
  let dom : Finset (ℕ × ℕ) := Finset.range (2 * kd d - 1) ×ˢ Sd d
  have himg : U2.image signedValue ⊆ dom.image φ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨ta, tb, tc⟩, ht, rfl⟩
    rw [Finset.mem_product, Finset.mem_product] at ht
    rcases Finset.mem_image.mp ht.1 with ⟨a, haT, rfl⟩
    rcases Finset.mem_image.mp ht.2.1 with ⟨b, hbT, rfl⟩
    rcases Finset.mem_image.mp ht.2.2 with ⟨s, hsS, rfl⟩
    rcases Finset.mem_image.mp haT with ⟨ra, hra, rfl⟩
    rcases Finset.mem_image.mp hbT with ⟨rb, hrb, rfl⟩
    rw [Finset.mem_range] at hra hrb
    refine Finset.mem_image.mpr ⟨(ra + rb, s), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hsS⟩, ?_⟩
    unfold signedValue φ; push_cast; ring
  have hcard : ∀ ms ∈ dom,
      (U2.filter fun t => signedValue t = φ ms).card = min (ms.1 + 1) (2 * kd d - 1 - ms.1) := by
    intro ⟨m, s⟩ hms
    rw [Finset.mem_product, Finset.mem_range] at hms
    let pairs : Finset ℕ := (Finset.range (kd d)).filter fun ra => ra ≤ m ∧ m - ra < kd d
    have hbij : (U2.filter fun t => signedValue t = φ (m, s)).card = pairs.card := by
      symm
      refine Finset.card_bij
        (fun ra _ => ((((ra + 1) * Dd d : ℕ) : ℝ), (((m - ra + 1) * Dd d : ℕ) : ℝ), (s : ℝ))) ?_ ?_ ?_
      · intro ra hra
        rw [Finset.mem_filter, Finset.mem_range] at hra
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
        refine ⟨⟨Finset.mem_image_of_mem _ (Finset.mem_image.mpr ⟨ra, Finset.mem_range.mpr hra.1, rfl⟩),
                 Finset.mem_image_of_mem _ (Finset.mem_image.mpr ⟨m - ra, Finset.mem_range.mpr hra.2.2, rfl⟩),
                 Finset.mem_image_of_mem _ hms.2⟩, ?_⟩
        unfold signedValue φ
        have : ra + (m - ra) = m := Nat.add_sub_of_le hra.2.1
        have hcast : (((ra + 1) * Dd d : ℕ) : ℝ) + (((m - ra + 1) * Dd d : ℕ) : ℝ) =
            (((m + 2) * Dd d : ℕ) : ℝ) := by
          exact_mod_cast (show (ra + 1) * Dd d + (m - ra + 1) * Dd d = (m + 2) * Dd d by
            rw [← add_mul]; congr 1; omega)
        linarith
      · intro r₁ _ r₂ _ heq
        simp only [Prod.mk.injEq] at heq
        have h1 : (r₁ + 1) * Dd d = (r₂ + 1) * Dd d := Nat.cast_injective heq.1
        have hDpos : 0 < Dd d := by unfold Dd; positivity
        have := Nat.eq_of_mul_eq_mul_right hDpos h1
        omega
      · rintro ⟨ta, tb, tc⟩ ht
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht
        rcases ht with ⟨⟨ha, hb, hc⟩, hval⟩
        rcases Finset.mem_image.mp ha with ⟨a, haT, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨b, hbT, rfl⟩
        rcases Finset.mem_image.mp hc with ⟨s', hs'S, rfl⟩
        rcases Finset.mem_image.mp haT with ⟨ra, hra, rfl⟩
        rcases Finset.mem_image.mp hbT with ⟨rb, hrb, rfl⟩
        rw [Finset.mem_range] at hra hrb
        have hvalZ : (((ra + rb + 2) * Dd d : ℕ) : ℤ) - (s' : ℤ) =
            (((m + 2) * Dd d : ℕ) : ℤ) - (s : ℤ) := by
          have : (((((ra + rb + 2) * Dd d : ℕ) : ℤ) - (s' : ℤ) : ℤ) : ℝ) =
              (((((m + 2) * Dd d : ℕ) : ℤ) - (s : ℤ) : ℤ) : ℝ) := by
            unfold signedValue φ at hval; push_cast at hval ⊢; linarith
          exact Int.cast_injective this
        have hs1 := Sd_bounds hms.2; have hs2 := Sd_bounds hs'S
        have h50 : (0 : ℤ) < (50 : ℤ) ^ d := by positivity
        have h50N : ((50 ^ d : ℕ) : ℤ) = (50 : ℤ) ^ d := by norm_cast
        have hsum : ra + rb = m := by
          unfold Dd at hvalZ; push_cast at hvalZ
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (1 : ℤ) ≤ (m : ℤ) - ((ra : ℤ) + (rb : ℤ)) := by omega
            nlinarith
          · have : (1 : ℤ) ≤ ((ra : ℤ) + (rb : ℤ)) - (m : ℤ) := by omega
            nlinarith
        have hss : s' = s := by rw [hsum] at hvalZ; omega
        subst hss
        refine ⟨ra, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hra, by omega, by omega⟩, ?_⟩
        have hrb_eq : m - ra = rb := by omega
        rw [hrb_eq]
    rw [hbij]
    have hcard_pairs : pairs.card = min (m + 1) (2 * kd d - 1 - m) := by
      have hkd : 0 < kd d := by unfold kd; positivity
      by_cases hm : m < kd d
      · have heq : pairs = Finset.range (m + 1) := by
          ext r; simp only [pairs, Finset.mem_filter, Finset.mem_range]; omega
        rw [heq, Finset.card_range]; omega
      · have heq : pairs = Finset.Ico (m + 1 - kd d) (kd d) := by
          ext r; simp only [pairs, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [heq, Nat.card_Ico]; omega
    exact hcard_pairs
  have hle1 : ∑ x ∈ U2.image signedValue, ((U2.filter fun t => signedValue t = x).card : ℝ) ^ p ≤
      ∑ ms ∈ dom, (((min (ms.1 + 1) (2 * kd d - 1 - ms.1)) : ℕ) : ℝ) ^ p := by
    calc ∑ x ∈ U2.image signedValue, ((U2.filter fun t => signedValue t = x).card : ℝ) ^ p
        ≤ ∑ x ∈ dom.image φ, ((U2.filter fun t => signedValue t = x).card : ℝ) ^ p :=
          Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
      _ ≤ ∑ ms ∈ dom, ((U2.filter fun t => signedValue t = φ ms).card : ℝ) ^ p :=
          Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ = ∑ ms ∈ dom, (((min (ms.1 + 1) (2 * kd d - 1 - ms.1)) : ℕ) : ℝ) ^ p :=
          Finset.sum_congr rfl fun ms hms => by rw [hcard ms hms]
  calc ∑ x ∈ U2.image signedValue, ((U2.filter fun t => signedValue t = x).card : ℝ) ^ p
      ≤ ∑ ms ∈ dom, (((min (ms.1 + 1) (2 * kd d - 1 - ms.1)) : ℕ) : ℝ) ^ p := hle1
    _ = (Sd d).card * ∑ m ∈ Finset.range (2 * kd d - 1),
          (((min (m + 1) (2 * kd d - 1 - m)) : ℕ) : ℝ) ^ p := by
        unfold dom
        rw [Finset.sum_product_right]
        dsimp only
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (8 : ℝ) ^ d * (2 * sumPow (kd d) p) := by
        rw [Sd_card d, Nat.cast_pow, Nat.cast_ofNat]
        gcongr
        have hkd : 0 < kd d := by unfold kd; positivity
        have hsplit : ∑ m ∈ Finset.range (2 * kd d - 1),
            (((min (m + 1) (2 * kd d - 1 - m)) : ℕ) : ℝ) ^ p =
            (∑ m ∈ (Finset.range (2 * kd d - 1)).filter (· < kd d),
              (((min (m + 1) (2 * kd d - 1 - m)) : ℕ) : ℝ) ^ p) +
            (∑ m ∈ (Finset.range (2 * kd d - 1)).filter (fun m => ¬ m < kd d),
              (((min (m + 1) (2 * kd d - 1 - m)) : ℕ) : ℝ) ^ p) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        rw [hsplit]
        conv_rhs => rw [two_mul]
        apply add_le_add
        · have h1 : (Finset.range (2 * kd d - 1)).filter (· < kd d) = Finset.range (kd d) := by
            ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [h1]
          unfold sumPow
          refine le_of_eq (Finset.sum_congr rfl fun m hm => ?_)
          rw [Finset.mem_range] at hm
          congr 2; omega
        · unfold sumPow
          have hle2 : ∑ m ∈ (Finset.range (2 * kd d - 1)).filter (fun m => ¬ m < kd d),
              (((min (m + 1) (2 * kd d - 1 - m)) : ℕ) : ℝ) ^ p =
              ∑ j ∈ Finset.range (kd d - 1), ((j + 1 : ℕ) : ℝ) ^ p := by
            refine Finset.sum_bij (fun m _ => 2 * kd d - 2 - m) ?_ ?_ ?_ ?_
            · intro m hm; rw [Finset.mem_filter, Finset.mem_range] at hm; rw [Finset.mem_range]; omega
            · intro m₁ h₁ m₂ h₂ heq; rw [Finset.mem_filter, Finset.mem_range] at h₁ h₂; omega
            · intro j hj; rw [Finset.mem_range] at hj
              refine ⟨2 * kd d - 2 - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
            · intro m hm; rw [Finset.mem_filter, Finset.mem_range] at hm
              congr 2; omega
          rw [hle2]
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
            (fun _ _ _ => by positivity)
    _ = 2 * (8 : ℝ) ^ d * sumPow (kd d) p := by ring

private lemma classMass_U3_le (d : ℕ) (p : ℝ) :
    classMass (((TdR d ×ˢ (SdR d ×ˢ TdR d)) ∪ (SdR d ×ˢ (TdR d ×ˢ TdR d))).filter (fun t => 0 < signedValue t)) p ≤
      (2 : ℝ) ^ p * (8 : ℝ) ^ d * sumPow (kd d) p := by
  classical
  unfold classMass
  let U3 := ((TdR d ×ˢ (SdR d ×ˢ TdR d)) ∪ (SdR d ×ˢ (TdR d ×ˢ TdR d))).filter (fun t => 0 < signedValue t)
  let φ : ℕ × ℕ → ℝ := fun δs => ((δs.1 * Dd d : ℕ) : ℝ) + (δs.2 : ℝ)
  let dom : Finset (ℕ × ℕ) := Finset.range (kd d) ×ˢ Sd d
  have himg : U3.image signedValue ⊆ dom.image φ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨ta, tb, tc⟩, ht, rfl⟩
    rw [Finset.mem_filter, Finset.mem_union] at ht
    rcases ht with ⟨(h1 | h1), hpos⟩
    · rw [Finset.mem_product, Finset.mem_product] at h1
      rcases Finset.mem_image.mp h1.1 with ⟨a, haT, rfl⟩
      rcases Finset.mem_image.mp h1.2.1 with ⟨s, hsS, rfl⟩
      rcases Finset.mem_image.mp h1.2.2 with ⟨c, hcT, rfl⟩
      rcases Finset.mem_image.mp haT with ⟨ra, hra, rfl⟩
      rcases Finset.mem_image.mp hcT with ⟨rc, hrc, rfl⟩
      rw [Finset.mem_range] at hra hrc
      have hge : rc ≤ ra := by
        unfold signedValue at hpos
        have hs := (Sd_bounds hsS).2
        have h50 : (0 : ℝ) < (50 : ℝ) ^ d := by positivity
        unfold Dd at hpos; push_cast at hpos
        have hsR : (s : ℝ) < 2 * (50 : ℝ) ^ d := by exact_mod_cast hs
        by_contra hlt; push Not at hlt
        have hle1 : (ra : ℝ) + 1 ≤ (rc : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        nlinarith
      refine Finset.mem_image.mpr ⟨(ra - rc, s), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hsS⟩, ?_⟩
      unfold signedValue φ
      have hsub : (((ra + 1) * Dd d : ℕ) : ℝ) - (((rc + 1) * Dd d : ℕ) : ℝ) = (((ra - rc) * Dd d : ℕ) : ℝ) := by
        have : (ra - rc) * Dd d + (rc + 1) * Dd d = (ra + 1) * Dd d := by rw [← add_mul]; congr 1; omega
        have hcast : (((ra - rc) * Dd d : ℕ) : ℝ) + (((rc + 1) * Dd d : ℕ) : ℝ) = (((ra + 1) * Dd d : ℕ) : ℝ) := by
          exact_mod_cast this
        linarith
      linarith
    · rw [Finset.mem_product, Finset.mem_product] at h1
      rcases Finset.mem_image.mp h1.1 with ⟨s, hsS, rfl⟩
      rcases Finset.mem_image.mp h1.2.1 with ⟨b, hbT, rfl⟩
      rcases Finset.mem_image.mp h1.2.2 with ⟨c, hcT, rfl⟩
      rcases Finset.mem_image.mp hbT with ⟨rb, hrb, rfl⟩
      rcases Finset.mem_image.mp hcT with ⟨rc, hrc, rfl⟩
      rw [Finset.mem_range] at hrb hrc
      have hge : rc ≤ rb := by
        unfold signedValue at hpos
        have hs := (Sd_bounds hsS).2
        have h50 : (0 : ℝ) < (50 : ℝ) ^ d := by positivity
        unfold Dd at hpos; push_cast at hpos
        have hsR : (s : ℝ) < 2 * (50 : ℝ) ^ d := by exact_mod_cast hs
        by_contra hlt; push Not at hlt
        have hle1 : (rb : ℝ) + 1 ≤ (rc : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        nlinarith
      refine Finset.mem_image.mpr ⟨(rb - rc, s), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hsS⟩, ?_⟩
      unfold signedValue φ
      have hsub : (((rb + 1) * Dd d : ℕ) : ℝ) - (((rc + 1) * Dd d : ℕ) : ℝ) = (((rb - rc) * Dd d : ℕ) : ℝ) := by
        have : (rb - rc) * Dd d + (rc + 1) * Dd d = (rb + 1) * Dd d := by rw [← add_mul]; congr 1; omega
        have hcast : (((rb - rc) * Dd d : ℕ) : ℝ) + (((rc + 1) * Dd d : ℕ) : ℝ) = (((rb + 1) * Dd d : ℕ) : ℝ) := by
          exact_mod_cast this
        linarith
      linarith
  have hcard : ∀ δs ∈ dom,
      (U3.filter fun t => signedValue t = φ δs).card = 2 * (kd d - δs.1) := by
    intro ⟨δ, s⟩ hδs
    rw [Finset.mem_product, Finset.mem_range] at hδs
    have hdisj : Disjoint (((TdR d ×ˢ (SdR d ×ˢ TdR d)).filter (fun t => 0 < signedValue t)).filter fun t => signedValue t = φ (δ, s))
        (((SdR d ×ˢ (TdR d ×ˢ TdR d)).filter (fun t => 0 < signedValue t)).filter fun t => signedValue t = φ (δ, s)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht1).1).1).1
      have h2 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht2).1).1).1
      exact Finset.disjoint_left.mp (SdR_disjoint_TdR d) h2 h1
    have hsplit : (U3.filter fun t => signedValue t = φ (δ, s)).card =
        (((TdR d ×ˢ (SdR d ×ˢ TdR d)).filter (fun t => 0 < signedValue t)).filter fun t => signedValue t = φ (δ, s)).card +
        (((SdR d ×ˢ (TdR d ×ˢ TdR d)).filter (fun t => 0 < signedValue t)).filter fun t => signedValue t = φ (δ, s)).card := by
      unfold U3
      rw [Finset.filter_union, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
    have hswap : (((SdR d ×ˢ (TdR d ×ˢ TdR d)).filter (fun t => 0 < signedValue t)).filter fun t => signedValue t = φ (δ, s)).card =
        (((TdR d ×ˢ (SdR d ×ˢ TdR d)).filter (fun t => 0 < signedValue t)).filter fun t => signedValue t = φ (δ, s)).card := by
      refine Finset.card_bij (fun t _ => (t.2.1, t.1, t.2.2)) ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht ⊢
        unfold signedValue at ht ⊢
        exact ⟨⟨⟨ht.1.1.2.1, ht.1.1.1, ht.1.1.2.2⟩, by linarith⟩, by linarith⟩
      · intro t₁ _ t₂ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext heq.2.1 (Prod.ext heq.1 heq.2.2)
      · intro t ht
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht
        refine ⟨(t.2.1, t.1, t.2.2), ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
        unfold signedValue at ht ⊢
        exact ⟨⟨⟨ht.1.1.2.1, ht.1.1.1, ht.1.1.2.2⟩, by linarith⟩, by linarith⟩
    have hhalf : (((TdR d ×ˢ (SdR d ×ˢ TdR d)).filter (fun t => 0 < signedValue t)).filter fun t => signedValue t = φ (δ, s)).card =
        kd d - δ := by
      rw [← Finset.card_range (kd d - δ)]
      symm
      refine Finset.card_bij
        (fun rc _ => ((((rc + δ + 1) * Dd d : ℕ) : ℝ), (s : ℝ), (((rc + 1) * Dd d : ℕ) : ℝ))) ?_ ?_ ?_
      · intro rc hrc
        rw [Finset.mem_range] at hrc
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
        have hval : signedValue ((((rc + δ + 1) * Dd d : ℕ) : ℝ), (s : ℝ), (((rc + 1) * Dd d : ℕ) : ℝ)) = φ (δ, s) := by
          unfold signedValue φ; push_cast; ring
        have hpos : 0 < φ (δ, s) := by
          unfold φ
          have : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Sd_pos hδs.2)
          positivity
        exact ⟨⟨⟨Finset.mem_image_of_mem _ (Finset.mem_image.mpr ⟨rc + δ, Finset.mem_range.mpr (by omega), rfl⟩),
                 Finset.mem_image_of_mem _ hδs.2,
                 Finset.mem_image_of_mem _ (Finset.mem_image.mpr ⟨rc, Finset.mem_range.mpr (by omega), rfl⟩)⟩,
                hval ▸ hpos⟩, hval⟩
      · intro r₁ _ r₂ _ heq
        simp only [Prod.mk.injEq] at heq
        have h1 : (r₁ + 1) * Dd d = (r₂ + 1) * Dd d := Nat.cast_injective heq.2.2
        have hDpos : 0 < Dd d := by unfold Dd; positivity
        have := Nat.eq_of_mul_eq_mul_right hDpos h1
        omega
      · rintro ⟨ta, tb, tc⟩ ht
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht
        rcases ht with ⟨⟨⟨ha, hb, hc⟩, _⟩, hval⟩
        rcases Finset.mem_image.mp ha with ⟨a, haT, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨s', hs'S, rfl⟩
        rcases Finset.mem_image.mp hc with ⟨c, hcT, rfl⟩
        rcases Finset.mem_image.mp haT with ⟨ra, hra, rfl⟩
        rcases Finset.mem_image.mp hcT with ⟨rc, hrc, rfl⟩
        rw [Finset.mem_range] at hra hrc
        have hvalZ : (((ra + 1) * Dd d : ℕ) : ℤ) + (s' : ℤ) - (((rc + 1) * Dd d : ℕ) : ℤ) =
            ((δ * Dd d : ℕ) : ℤ) + (s : ℤ) := by
          have : (((((ra + 1) * Dd d : ℕ) : ℤ) + (s' : ℤ) - (((rc + 1) * Dd d : ℕ) : ℤ) : ℤ) : ℝ) =
              ((((δ * Dd d : ℕ) : ℤ) + (s : ℤ) : ℤ) : ℝ) := by
            unfold signedValue φ at hval; push_cast at hval ⊢; linarith
          exact Int.cast_injective this
        have hs1 := Sd_bounds hδs.2; have hs2 := Sd_bounds hs'S
        have h50 : (0 : ℤ) < (50 : ℤ) ^ d := by positivity
        have h50N : ((50 ^ d : ℕ) : ℤ) = (50 : ℤ) ^ d := by norm_cast
        have hdiff : (ra : ℤ) - (rc : ℤ) = (δ : ℤ) := by
          unfold Dd at hvalZ; push_cast at hvalZ
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (1 : ℤ) ≤ (δ : ℤ) - ((ra : ℤ) - (rc : ℤ)) := by omega
            nlinarith
          · have : (1 : ℤ) ≤ ((ra : ℤ) - (rc : ℤ)) - (δ : ℤ) := by omega
            nlinarith
        have hss : s' = s := by unfold Dd at hvalZ; push_cast at hvalZ; nlinarith
        subst hss
        refine ⟨rc, Finset.mem_range.mpr (by omega), ?_⟩
        have hra_eq : rc + δ = ra := by omega
        rw [hra_eq]
    omega
  calc ∑ x ∈ U3.image signedValue, ((U3.filter fun t => signedValue t = x).card : ℝ) ^ p
      ≤ ∑ x ∈ dom.image φ, ((U3.filter fun t => signedValue t = x).card : ℝ) ^ p :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
    _ ≤ ∑ δs ∈ dom, ((U3.filter fun t => signedValue t = φ δs).card : ℝ) ^ p :=
        Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = ∑ δs ∈ dom, ((2 * (kd d - δs.1) : ℕ) : ℝ) ^ p :=
        Finset.sum_congr rfl fun δs hδs => by rw [hcard δs hδs]
    _ = (2 : ℝ) ^ p * (8 : ℝ) ^ d * sumPow (kd d) p := by
        unfold dom
        rw [Finset.sum_product_right]
        dsimp only
        rw [Finset.sum_const, Sd_card d, nsmul_eq_mul]
        have hrev : ∑ δ ∈ Finset.range (kd d), ((2 * (kd d - δ) : ℕ) : ℝ) ^ p =
            (2 : ℝ) ^ p * sumPow (kd d) p := by
          unfold sumPow
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun δ _ => kd d - 1 - δ) ?_ ?_ ?_ ?_
          · intro δ hδ; rw [Finset.mem_range] at hδ ⊢; omega
          · intro δ₁ h₁ δ₂ h₂ heq; rw [Finset.mem_range] at h₁ h₂; omega
          · intro j hj; rw [Finset.mem_range] at hj
            exact ⟨kd d - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
          · intro δ hδ; rw [Finset.mem_range] at hδ
            rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
            congr 2; exact_mod_cast (show kd d - δ = kd d - 1 - δ + 1 by omega)
        rw [hrev]; push_cast; ring

private lemma classMass_U4_le (d : ℕ) (p : ℝ) :
    classMass ((TdR d ×ˢ (TdR d ×ˢ TdR d)).filter (fun t => 0 < signedValue t)) p ≤
      2 * (if 0 ≤ p then ((8 : ℝ) ^ (1 + 2 * p)) ^ d else (8 : ℝ) ^ d) := by
  classical
  unfold classMass
  let U4 := (TdR d ×ˢ (TdR d ×ˢ TdR d)).filter (fun t => 0 < signedValue t)
  have himg : U4.image signedValue ⊆ (Finset.range (2 * kd d)).image (fun m => ((m * Dd d : ℕ) : ℝ)) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨ta, tb, tc⟩, ht, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht
    rcases ht with ⟨⟨ha, hb, hc⟩, hpos⟩
    rcases Finset.mem_image.mp ha with ⟨a, haT, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b, hbT, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨c, hcT, rfl⟩
    rcases Finset.mem_image.mp haT with ⟨ra, hra, rfl⟩
    rcases Finset.mem_image.mp hbT with ⟨rb, hrb, rfl⟩
    rcases Finset.mem_image.mp hcT with ⟨rc, hrc, rfl⟩
    rw [Finset.mem_range] at hra hrb hrc
    have hgt : rc + 1 < ra + rb + 2 := by
      unfold signedValue at hpos
      have hDpos : (0 : ℝ) < (Dd d : ℝ) := by unfold Dd; positivity
      push_cast at hpos
      by_contra hle; push Not at hle
      have hleR : ((ra + rb + 2 : ℕ) : ℝ) ≤ ((rc + 1 : ℕ) : ℝ) := by exact_mod_cast hle
      push_cast at hleR
      nlinarith
    refine Finset.mem_image.mpr ⟨ra + rb + 2 - (rc + 1), Finset.mem_range.mpr (by omega), ?_⟩
    unfold signedValue
    have : (ra + rb + 2 - (rc + 1)) * Dd d + (rc + 1) * Dd d = (ra + 1) * Dd d + (rb + 1) * Dd d := by
      rw [← add_mul, ← add_mul]; congr 1; omega
    have hcast : (((ra + rb + 2 - (rc + 1)) * Dd d : ℕ) : ℝ) + (((rc + 1) * Dd d : ℕ) : ℝ) =
        (((ra + 1) * Dd d : ℕ) : ℝ) + (((rb + 1) * Dd d : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have himg_card : (U4.image signedValue).card ≤ 2 * kd d := by
    calc (U4.image signedValue).card ≤ ((Finset.range (2 * kd d)).image (fun m => ((m * Dd d : ℕ) : ℝ))).card :=
          Finset.card_le_card himg
      _ ≤ (Finset.range (2 * kd d)).card := Finset.card_image_le
      _ = 2 * kd d := Finset.card_range _
  split_ifs with hp0
  · have hfib_le : ∀ x ∈ U4.image signedValue,
        ((U4.filter fun t => signedValue t = x).card : ℝ) ^ p ≤ ((kd d : ℝ) ^ 2) ^ p := by
      intro x _
      have hle : (U4.filter fun t => signedValue t = x).card ≤ kd d * kd d := by
        -- For fixed (ta, tb), tc is uniquely determined by signedValue = x
        have hsub : (U4.filter fun t => signedValue t = x).card ≤ (TdR d ×ˢ TdR d).card := by
          refine Finset.card_le_card_of_injOn (fun t => (t.1, t.2.1)) ?_ ?_
          · intro t ht
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht
            exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨ht.1.1.1, ht.1.1.2.1⟩)
          · intro t₁ h₁ t₂ h₂ heq
            rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
            simp only [Prod.mk.injEq] at heq
            unfold signedValue at h₁ h₂
            exact Prod.ext heq.1 (Prod.ext heq.2 (by linarith))
        have hTd_le : (TdR d).card ≤ kd d := by
          unfold TdR Td
          calc ((Finset.range (kd d)).image (fun r => (r + 1) * Dd d) |>.image (Nat.cast : ℕ → ℝ)).card
              ≤ ((Finset.range (kd d)).image (fun r => (r + 1) * Dd d)).card := Finset.card_image_le
            _ ≤ (Finset.range (kd d)).card := Finset.card_image_le
            _ = kd d := Finset.card_range _
        calc (U4.filter fun t => signedValue t = x).card ≤ (TdR d ×ˢ TdR d).card := hsub
          _ = (TdR d).card * (TdR d).card := Finset.card_product _ _
          _ ≤ kd d * kd d := Nat.mul_le_mul hTd_le hTd_le
      refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hp0
      rw [sq]; exact_mod_cast hle
    calc ∑ x ∈ U4.image signedValue, ((U4.filter fun t => signedValue t = x).card : ℝ) ^ p
        ≤ ∑ _x ∈ U4.image signedValue, ((kd d : ℝ) ^ 2) ^ p := Finset.sum_le_sum hfib_le
      _ = ((U4.image signedValue).card : ℝ) * ((kd d : ℝ) ^ 2) ^ p := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * kd d : ℝ) * ((kd d : ℝ) ^ 2) ^ p := by
          have : ((U4.image signedValue).card : ℝ) ≤ (2 * kd d : ℝ) := by exact_mod_cast himg_card
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = 2 * ((8 : ℝ) ^ (1 + 2 * p)) ^ d := by
          unfold kd; push_cast
          have h1 : (((8 : ℝ) ^ d) ^ 2) ^ p = ((8 : ℝ) ^ (2 * p)) ^ d := by
            rw [← Real.rpow_natCast ((8 : ℝ) ^ d) 2, ← Real.rpow_natCast (8 : ℝ) d,
              ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast ((8 : ℝ) ^ (2 * p)) d, ← Real.rpow_mul (by norm_num)]
            congr 1; ring
          rw [h1, mul_assoc, ← mul_pow, ← Real.rpow_one_add' (by norm_num) (by linarith)]
  · push Not at hp0
    have hfib_le : ∀ x ∈ U4.image signedValue,
        ((U4.filter fun t => signedValue t = x).card : ℝ) ^ p ≤ 1 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      have hpos : 1 ≤ (U4.filter fun t' => signedValue t' = signedValue t).card :=
        Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpos) hp0.le
    calc ∑ x ∈ U4.image signedValue, ((U4.filter fun t => signedValue t = x).card : ℝ) ^ p
        ≤ ∑ _x ∈ U4.image signedValue, (1 : ℝ) := Finset.sum_le_sum hfib_le
      _ = ((U4.image signedValue).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 2 * (8 : ℝ) ^ d := by unfold kd at himg_card; exact_mod_cast himg_card

private lemma part2 (p C : ℝ) (hp : p < 1) (hC : 0 < C) :
    ∃ B : Finset ℕ, (∀ b ∈ B, 0 < b) ∧
      (let A := B.image (fun b : ℕ => (b : ℝ))
       C * positiveMass A p < negativeMass A p) := by
  classical
  set base : ℝ := 8 * fp p
  have hbase_pos : 0 < base := by unfold base; linarith [fp_pos p]
  -- Define upper bound constant and base for `sumPow (kd d) p`
  have hsumPow_bound : ∃ (K : ℝ) (r : ℝ), 0 < K ∧ 0 ≤ r ∧ r < base ∧
      ∀ d : ℕ, (8 : ℝ) ^ d * sumPow (kd d) p ≤ K * r ^ d := by
    by_cases hp0 : 0 ≤ p
    · refine ⟨1, (8 : ℝ) ^ (2 + p), by norm_num, by positivity, ?_, fun d => ?_⟩
      · have h1 := eight_rpow_lt_fp hp
        have h2 : (8 : ℝ) ^ (2 + p) = 8 * (8 : ℝ) ^ (1 + p) := by
          rw [show (2 + p : ℝ) = 1 + (1 + p) by ring, Real.rpow_add (by norm_num), Real.rpow_one]
        unfold base; linarith
      · have hsp := sumPow_le_nonneg (k := kd d) hp0
        rw [one_mul]
        calc (8 : ℝ) ^ d * sumPow (kd d) p
            ≤ (8 : ℝ) ^ d * ((kd d : ℝ) * (kd d : ℝ) ^ p) :=
              mul_le_mul_of_nonneg_left hsp (by positivity)
          _ = ((8 : ℝ) ^ (2 + p)) ^ d := by
              unfold kd; push_cast
              rw [← Real.rpow_natCast (8 : ℝ) d, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast ((8 : ℝ) ^ (2 + p)) d, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1; ring
    · push Not at hp0
      by_cases hpm1 : -1 ≤ p
      · refine ⟨1, 64, by norm_num, by norm_num, sixtyfour_lt_eight_fp hpm1, fun d => ?_⟩
        have hsp := sumPow_le_neg_ge_neg_one (k := kd d) hp0.le
        rw [one_mul]
        calc (8 : ℝ) ^ d * sumPow (kd d) p
            ≤ (8 : ℝ) ^ d * (kd d : ℝ) := mul_le_mul_of_nonneg_left hsp (by positivity)
          _ = (64 : ℝ) ^ d := by unfold kd; push_cast; rw [← mul_pow]; norm_num
      · push Not at hpm1
        refine ⟨2, 8 * Real.sqrt 8, by norm_num, by positivity, ?_, fun d => ?_⟩
        · have hlt : 8 * Real.sqrt 8 < 40 := by
            have : Real.sqrt 8 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
            linarith
          exact lt_of_lt_of_le hlt (forty_le_eight_fp p)
        · have hsp := sumPow_le_lt_neg_one (k := kd d) (by unfold kd; positivity) hpm1.le
          calc (8 : ℝ) ^ d * sumPow (kd d) p
              ≤ (8 : ℝ) ^ d * (2 * Real.sqrt (kd d)) :=
                mul_le_mul_of_nonneg_left hsp (by positivity)
            _ = 2 * (8 * Real.sqrt 8) ^ d := by
                unfold kd; push_cast
                have hsq : Real.sqrt ((8 : ℝ) ^ d) = (Real.sqrt 8) ^ d := by
                  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (8 : ℝ) d,
                    ← Real.rpow_natCast ((8 : ℝ) ^ (1 / 2 : ℝ)) d,
                    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
                  congr 1; ring
                rw [hsq, mul_pow]; ring
  rcases hsumPow_bound with ⟨Ksp, rsp, hKsp, hrsp0, hrsp_lt, hsp_bd⟩
  let r4 : ℝ := if 0 ≤ p then (8 : ℝ) ^ (1 + 2 * p) else 8
  have hr4_nonneg : 0 ≤ r4 := by unfold r4; split_ifs <;> positivity
  have hr4_lt : r4 < base := by
    unfold r4 base
    split_ifs with hp0
    · have h1 := eight_rpow_lt_fp hp
      have h2 : (8 : ℝ) ^ (1 + 2 * p) < 8 * (8 : ℝ) ^ (1 + p) := by
        rw [show (8 : ℝ) * (8 : ℝ) ^ (1 + p) = (8 : ℝ) ^ (2 + p) by
          rw [show (2 + p : ℝ) = 1 + (1 + p) by ring, Real.rpow_add (by norm_num) 1 (1 + p), Real.rpow_one]]
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      linarith
    · linarith [forty_le_eight_fp p]
  let r0 : ℝ := f3 p
  let r1 : ℝ := 8 * fm p
  have hr0_lt : r0 < base := f3_lt_eight_fp hp
  have hr1_lt : r1 < base := by unfold r1 base; linarith [fm_lt_fp hp]
  have hr0_nonneg : 0 ≤ r0 := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hr1_nonneg : 0 ≤ r1 := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let rmax : ℝ := max (max r0 r1) (max rsp r4)
  have hrmax_nonneg : 0 ≤ rmax := le_trans hr0_nonneg (le_trans (le_max_left _ _) (le_max_left _ _))
  have hrmax_lt : rmax < base := max_lt (max_lt hr0_lt hr1_lt) (max_lt hrsp_lt hr4_lt)
  let Ktot : ℝ := 1 + (2 : ℝ) ^ p + (2 + (2 : ℝ) ^ p) * Ksp + 2
  have hKtot_pos : 0 < Ktot := by unfold Ktot; positivity
  have hpos_bd : ∀ d : ℕ, positiveMass (Ad d) p ≤ Ktot * rmax ^ d := by
    intro d
    let U : Fin 5 → Finset Triple
      | 0 => SdR d ×ˢ (SdR d ×ˢ SdR d)
      | 1 => (TdR d ×ˢ (SdR d ×ˢ SdR d)) ∪ (SdR d ×ˢ (TdR d ×ˢ SdR d))
      | 2 => TdR d ×ˢ (TdR d ×ˢ SdR d)
      | 3 => ((TdR d ×ˢ (SdR d ×ˢ TdR d)) ∪ (SdR d ×ˢ (TdR d ×ˢ TdR d))).filter (fun t => 0 < signedValue t)
      | 4 => (TdR d ×ˢ (TdR d ×ˢ TdR d)).filter (fun t => 0 < signedValue t)
    let tag : Triple → Fin 5 := fun t =>
      if t.2.2 ∈ SdR d then
        if t.1 ∈ SdR d then (if t.2.1 ∈ SdR d then 0 else 1)
        else (if t.2.1 ∈ SdR d then 1 else 2)
      else
        if t.1 ∈ SdR d ∨ t.2.1 ∈ SdR d then 3 else 4
    have htag : ∀ (i : Fin 5) (t : Triple), t ∈ U i → tag t = i := by
      have hST := SdR_disjoint_TdR d
      have hnotS : ∀ x ∈ TdR d, x ∉ SdR d := fun x hx hS => Finset.disjoint_left.mp hST hS hx
      intro i t ht
      fin_cases i
      · simp only [U, Finset.mem_product] at ht
        simp [tag, ht.1, ht.2.1, ht.2.2]
      · simp only [U, Finset.mem_union, Finset.mem_product] at ht
        rcases ht with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · simp [tag, hnotS _ h1, h2, h3]
        · simp [tag, h1, hnotS _ h2, h3]
      · simp only [U, Finset.mem_product] at ht
        simp [tag, hnotS _ ht.1, hnotS _ ht.2.1, ht.2.2]
      · simp only [U, Finset.mem_filter, Finset.mem_union, Finset.mem_product] at ht
        rcases ht.1 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · simp [tag, hnotS _ h3, h2]
        · simp [tag, hnotS _ h3, h1]
      · simp only [U, Finset.mem_filter, Finset.mem_product] at ht
        simp [tag, hnotS _ ht.1.1, hnotS _ ht.1.2.1, hnotS _ ht.1.2.2]
    have hdisj : Pairwise fun i j : Fin 5 => Disjoint (U i) (U j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro t h1 h2
      exact hij ((htag i t h1).symm.trans (htag j t h2))
    have hcover : (triples (Ad d)).filter (fun t => 0 < signedValue t) = Finset.univ.biUnion U := by
      ext ⟨ta, tb, tc⟩
      have hbi : (ta, tb, tc) ∈ Finset.univ.biUnion U ↔
          (ta, tb, tc) ∈ U 0 ∨ (ta, tb, tc) ∈ U 1 ∨ (ta, tb, tc) ∈ U 2 ∨
          (ta, tb, tc) ∈ U 3 ∨ (ta, tb, tc) ∈ U 4 := by
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi⟩; fin_cases i
          · exact Or.inl hi
          · exact Or.inr (Or.inl hi)
          · exact Or.inr (Or.inr (Or.inl hi))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr hi)))
        · rintro (h | h | h | h | h)
          · exact ⟨0, h⟩
          · exact ⟨1, h⟩
          · exact ⟨2, h⟩
          · exact ⟨3, h⟩
          · exact ⟨4, h⟩
      rw [hbi]
      simp only [U, Finset.mem_filter, triples, Ad_eq_union, Finset.mem_product, Finset.mem_union]
      have h50 : (0 : ℝ) < (50 : ℝ) ^ d := by positivity
      have hS_bd : ∀ x ∈ SdR d, (50 : ℝ) ^ d ≤ x ∧ x < 2 * (50 : ℝ) ^ d := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
        have := Sd_bounds hs; exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      have hT_bd : ∀ x ∈ TdR d, 10 * (50 : ℝ) ^ d ≤ x := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
        rcases Finset.mem_image.mp ht with ⟨r, _, rfl⟩
        unfold Dd; push_cast
        have : (0 : ℝ) < (50 : ℝ) ^ d := by positivity
        nlinarith
      constructor
      · rintro ⟨⟨ha | ha, hb | hb, hc | hc⟩, hpos⟩
        · exact Or.inl ⟨ha, hb, hc⟩
        · exfalso
          have h1 := (hS_bd ta ha).2; have h2 := (hS_bd tb hb).2; have h3 := hT_bd tc hc
          dsimp only [signedValue] at hpos; linarith
        · exact Or.inr (Or.inl (Or.inr ⟨ha, hb, hc⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨ha, hb, hc⟩, hpos⟩)))
        · exact Or.inr (Or.inl (Or.inl ⟨ha, hb, hc⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨ha, hb, hc⟩, hpos⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, hc⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨ha, hb, hc⟩, hpos⟩)))
      · rintro (⟨ha, hb, hc⟩ | (⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩) | ⟨ha, hb, hc⟩ |
          ⟨(⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩), hpos⟩ | ⟨⟨ha, hb, hc⟩, hpos⟩)
        · refine ⟨⟨Or.inl ha, Or.inl hb, Or.inl hc⟩, ?_⟩
          have h1 := (hS_bd ta ha).1; have h2 := (hS_bd tb hb).1; have h3 := (hS_bd tc hc).2
          dsimp only [signedValue]; linarith
        · refine ⟨⟨Or.inr ha, Or.inl hb, Or.inl hc⟩, ?_⟩
          have h1 := hT_bd ta ha; have h2 := (hS_bd tb hb).1; have h3 := (hS_bd tc hc).2
          dsimp only [signedValue]; linarith
        · refine ⟨⟨Or.inl ha, Or.inr hb, Or.inl hc⟩, ?_⟩
          have h1 := (hS_bd ta ha).1; have h2 := hT_bd tb hb; have h3 := (hS_bd tc hc).2
          dsimp only [signedValue]; linarith
        · refine ⟨⟨Or.inr ha, Or.inr hb, Or.inl hc⟩, ?_⟩
          have h1 := hT_bd ta ha; have h2 := hT_bd tb hb; have h3 := (hS_bd tc hc).2
          dsimp only [signedValue]; linarith
        · exact ⟨⟨Or.inr ha, Or.inl hb, Or.inr hc⟩, hpos⟩
        · exact ⟨⟨Or.inl ha, Or.inr hb, Or.inr hc⟩, hpos⟩
        · exact ⟨⟨Or.inr ha, Or.inr hb, Or.inr hc⟩, hpos⟩
    have hsum5 := positiveMass_le_sum_five hp U hdisj hcover
    rw [Fin.sum_univ_five] at hsum5
    have hb0 : classMass (U 0) p ≤ rmax ^ d := by
      dsimp only [U]; rw [classMass_U0]
      exact pow_le_pow_left₀ hr0_nonneg (le_trans (le_max_left _ _) (le_max_left _ _)) d
    have hb1 : classMass (U 1) p ≤ (2 : ℝ) ^ p * rmax ^ d := by
      dsimp only [U]; rw [classMass_U1]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr1_nonneg (le_trans (le_max_right _ _) (le_max_left _ _)) d) (by positivity)
    have hb2 : classMass (U 2) p ≤ 2 * Ksp * rmax ^ d := by
      dsimp only [U]
      calc classMass (TdR d ×ˢ (TdR d ×ˢ SdR d)) p
          ≤ 2 * ((8 : ℝ) ^ d * sumPow (kd d) p) := by linarith [classMass_U2_le d p]
        _ ≤ 2 * (Ksp * rsp ^ d) := mul_le_mul_of_nonneg_left (hsp_bd d) (by norm_num)
        _ ≤ 2 * (Ksp * rmax ^ d) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrsp0 (le_trans (le_max_left _ _) (le_max_right _ _)) d) hKsp.le)
            (by norm_num)
        _ = 2 * Ksp * rmax ^ d := by ring
    have hb3 : classMass (U 3) p ≤ (2 : ℝ) ^ p * Ksp * rmax ^ d := by
      dsimp only [U]
      calc classMass (((TdR d ×ˢ (SdR d ×ˢ TdR d)) ∪ (SdR d ×ˢ (TdR d ×ˢ TdR d))).filter (fun t => 0 < signedValue t)) p
          ≤ (2 : ℝ) ^ p * ((8 : ℝ) ^ d * sumPow (kd d) p) := by
            have := classMass_U3_le d p; linarith
        _ ≤ (2 : ℝ) ^ p * (Ksp * rsp ^ d) := mul_le_mul_of_nonneg_left (hsp_bd d) (by positivity)
        _ ≤ (2 : ℝ) ^ p * (Ksp * rmax ^ d) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrsp0 (le_trans (le_max_left _ _) (le_max_right _ _)) d) hKsp.le)
            (by positivity)
        _ = (2 : ℝ) ^ p * Ksp * rmax ^ d := by ring
    have hb4 : classMass (U 4) p ≤ 2 * rmax ^ d := by
      dsimp only [U]
      calc classMass ((TdR d ×ˢ (TdR d ×ˢ TdR d)).filter (fun t => 0 < signedValue t)) p
          ≤ 2 * r4 ^ d := by
            have := classMass_U4_le d p
            unfold r4
            split_ifs at this ⊢ <;> exact this
        _ ≤ 2 * rmax ^ d := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hr4_nonneg (le_trans (le_max_right _ _) (le_max_right _ _)) d) (by norm_num)
    unfold Ktot
    linarith
  -- Choose `d` large enough so `C * Ktot * (rmax / base) ^ d < 1`
  have hratio_lt : rmax / base < 1 := (div_lt_one hbase_pos).mpr hrmax_lt
  have hratio_nonneg : 0 ≤ rmax / base := div_nonneg hrmax_nonneg hbase_pos.le
  have htend : Filter.Tendsto (fun d : ℕ => (rmax / base) ^ d) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt
  have hε : 0 < 1 / (C * Ktot) := by positivity
  obtain ⟨d, hd⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  refine ⟨Bd d, fun b hb => Bd_pos hb, ?_⟩
  change C * positiveMass (Ad d) p < negativeMass (Ad d) p
  have hbase_d : 0 < base ^ d := pow_pos hbase_pos d
  have h1 : C * Ktot * (rmax / base) ^ d < 1 := by
    rw [lt_div_iff₀ (mul_pos hC hKtot_pos)] at hd
    linarith
  rw [div_pow] at h1
  have h2 : C * (Ktot * rmax ^ d) < base ^ d := by
    have hmul := mul_lt_mul_of_pos_right h1 hbase_d
    field_simp [hbase_d.ne'] at hmul
    linarith
  have hpos := hpos_bd d
  have hneg := negativeMass_Ad_ge d p
  nlinarith

private lemma main_proof : proposedStatement :=
  ⟨part1, part2⟩

end OMA_mo_447880_proof

theorem OMA.solution : type_of% @OMA.S_mo_447880.main :=
  OMA_mo_447880_proof.main_proof
