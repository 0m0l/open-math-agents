import OMAStatements.S_arxiv_2109_03767
import Mathlib

/-!
# Odd modified singular-series moments and finite coprimality averages

For a fixed order, truncate at primes up to a polynomial in the interval length.
The Euler-product tail gives an inverse-square error after summing over tuples.
The Chinese remainder theorem then expresses the truncated moment through the
distribution of the count of shifts coprime to one modulus.

The cubic coefficient is from Theorem 1.1 of de la Bretèche's revised preprint,
https://arxiv.org/abs/2410.02480v2. The hypotheses for higher odd orders ask for
both bounds at the conjectured scale in this finite model.
-/

namespace OMA.R_arxiv_2109_03767_R1

open OMA.S_arxiv_2109_03767 Finset Filter Asymptotics
open scoped Classical Topology

noncomputable section

private def primesThrough (y : ℕ) : Finset Nat.Primes :=
  (range (y + 1)).subtype Nat.Prime

@[simp] theorem mem_primesThrough {p : Nat.Primes} {y : ℕ} :
    p ∈ primesThrough y ↔ p.val ≤ y := by
  change (⟨p.val, p.prop⟩ : {n : ℕ // n.Prime}) ∈ (range (y + 1)).subtype Nat.Prime ↔ _
  rw [Finset.mem_subtype, mem_range, Nat.lt_succ_iff]

private def partialSeries (y : ℕ) (D : Finset ℤ) : ℝ :=
  ∏ p ∈ primesThrough y, localFactor D p

theorem nu_le_prime (D : Finset ℤ) (p : Nat.Primes) : nu p D ≤ p.val := by
  have : NeZero p.val := ⟨p.prop.ne_zero⟩
  simpa only [nu, ZMod.card] using
    (Finset.card_le_univ (D.image (fun d : ℤ ↦ (d : ZMod p.val))))

theorem local_nonneg (D : Finset ℤ) (p : Nat.Primes) : 0 ≤ localFactor D p := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.prop.one_lt
  have hν : (nu p D : ℝ) ≤ p.val := by exact_mod_cast nu_le_prime D p
  unfold localFactor
  have hpos : (0 : ℝ) < p.val := zero_lt_one.trans hp
  have hone : 1 / (p.val : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hpos).mpr
    simpa using hp.le
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (sub_nonneg.mpr hone) _))
    (sub_nonneg.mpr ((div_le_iff₀ hpos).mpr (by simpa using hν)))

theorem nu_eq_card_of_le {D : Finset ℤ} {h : ℕ} (hD : D ⊆ Icc (1 : ℤ) h)
    {p : Nat.Primes} (hp : h < p.val) :
    nu p D = D.card := by
  apply card_image_of_injOn
  intro x hx y hy he
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p.val).mp he
  have hx' := mem_Icc.mp (hD hx)
  have hy' := mem_Icc.mp (hD hy)
  have hhp : (h : ℤ) < p.val := by exact_mod_cast hp
  have habs : |y - x| < (p.val : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
  have hb : (y - x).natAbs < (p.val : ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    exact_mod_cast (Int.natCast_natAbs (y - x) ▸ habs)
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hb)).symm

end

end OMA.R_arxiv_2109_03767_R1

namespace OMA.R_arxiv_2109_03767_R1

open OMA.S_arxiv_2109_03767 Finset Filter Asymptotics
open scoped Classical Topology

noncomputable section

private theorem bernoulli_error (j : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    0 ≤ (1 - u) ^ j - (1 - (j : ℝ) * u) ∧
      (1 - u) ^ j - (1 - (j : ℝ) * u) ≤ (j : ℝ)^2 * u^2 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ]
    have he : (1 - u) ^ j * (1 - u) - (1 - ((j : ℝ) + 1) * u) =
      ((1 - u) ^ j - (1 - (j : ℝ) * u)) * (1 - u) + (j : ℝ) * u^2 := by ring
    rw [he]
    constructor
    · exact add_nonneg (mul_nonneg ih.1 (sub_nonneg.mpr hu')) (by positivity)
    · calc
        _ ≤ ((j : ℝ)^2 * u^2) * (1 - u) + (j : ℝ) * u^2 :=
          add_le_add_left (mul_le_mul_of_nonneg_right ih.2 (sub_nonneg.mpr hu')) _
        _ ≤ (j : ℝ)^2 * u^2 + (j : ℝ) * u^2 := by
          have hm := mul_le_mul_of_nonneg_left (show 1 - u ≤ 1 by linarith)
            (show 0 ≤ (j : ℝ)^2 * u^2 by positivity)
          exact add_le_add_left (by simpa only [mul_one] using hm) _
        _ ≤ _ := by
          have h := mul_nonneg (show 0 ≤ (j : ℝ)+1 by positivity) (sq_nonneg u)
          nlinarith only [h]

private def tailConstant (j : ℕ) : ℝ := (2 : ℝ)^j * (j : ℝ)^2

theorem far_factor {D : Finset ℤ} {h : ℕ} (hD : D ⊆ Icc (1 : ℤ) h)
    {p : Nat.Primes} (hp : h < p.val) :
    localFactor D p ≤ 1 ∧ 1 - localFactor D p ≤ tailConstant D.card / (p.val : ℝ)^2 := by
  let j := D.card
  let u := 1 / (p.val : ℝ)
  have hp2 : (2 : ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
  have hu : 0 ≤ u := by positivity
  have hhalf : u ≤ (1 : ℝ)/2 := by
    dsimp [u]
    exact one_div_le_one_div_of_le (by norm_num) hp2
  have hn : 0 < (1 - u)^j := pow_pos (by linarith) _
  have hden : ((1 : ℝ) / 2)^j ≤ (1 - u)^j :=
    pow_le_pow_left₀ (by norm_num) (by linarith) _
  obtain ⟨hlo, hhi⟩ := bernoulli_error j hu (by linarith)
  have hfactor : localFactor D p = (1 - (j : ℝ) * u) / (1 - u)^j := by
    unfold localFactor
    rw [nu_eq_card_of_le hD hp]
    simp [u, j, div_eq_mul_inv, mul_comm]
  rw [hfactor]
  constructor
  · exact (div_le_one₀ hn).mpr (by linarith)
  · calc
      _ = ((1 - u)^j - (1 - (j : ℝ) * u)) / (1 - u)^j := by
        field_simp
      _ ≤ ((j : ℝ)^2 * u^2) / ((1 - u)^j) := div_le_div_of_nonneg_right hhi hn.le
      _ ≤ ((j : ℝ)^2 * u^2) / (((1 : ℝ) / 2)^j) :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos (by norm_num) _) hden
      _ = _ := by
        simp [j, u, tailConstant, div_eq_mul_inv]
        ring

private theorem tailConstant_nonneg (j : ℕ) : 0 ≤ tailConstant j := by
  unfold tailConstant
  positivity

private theorem far_tail_multipliable {D : Finset ℤ} {h y : ℕ} (hD : D ⊆ Icc (1 : ℤ) h)
    (hy : h ≤ y) : Multipliable (fun p : {p : Nat.Primes // p ∉ primesThrough y} ↦ localFactor D p.val) := by
  let s := primesThrough y
  let F (p : {p : Nat.Primes // p ∉ s}) := localFactor D p.val
  have hinj : Function.Injective (fun p : {p : Nat.Primes // p ∉ s} ↦ p.val.val) :=
    fun _ _ he ↦ Subtype.ext (Subtype.ext he)
  have hcap : Summable (fun n : ℕ ↦ tailConstant D.card / (n : ℝ)^2) := by
    simpa only [div_eq_mul_inv] using
      ((Real.summable_nat_pow_inv (p := 2)).mpr (by decide)).mul_left (tailConstant D.card)
  have hs : Summable (fun p ↦ F p - 1) := by
    apply (hcap.comp_injective hinj).of_norm_bounded
    intro p
    have hp : h < p.val.val := hy.trans_lt (lt_of_not_ge (fun hp ↦ p.prop (mem_primesThrough.mpr hp)))
    obtain ⟨hl, hu⟩ := far_factor hD hp
    change ‖localFactor D p.val - 1‖ ≤ _
    rw [Real.norm_of_nonpos (sub_nonpos.mpr hl), neg_sub]
    exact hu
  apply (Real.multipliable_one_add_of_summable hs).congr
  intro p
  ring

private theorem product_sub_one_le_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) :
    1 - (∏ i ∈ s, f i) ≤ ∑ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have hprod : 0 ≤ ∏ j ∈ s, f j := prod_nonneg fun j _ ↦ hf0 j
    have hm : f i * (1 - ∏ j ∈ s, f j) ≤ (1 - ∏ j ∈ s, f j) := by
      exact mul_le_of_le_one_left (sub_nonneg.mpr (prod_le_one (fun j _ ↦ hf0 j)
        (fun j _ ↦ hf1 j))) (hf1 i)
    linarith

private theorem finite_inverse_square_tail {ι : Type*} (s : Finset ι) (val : ι → ℕ)
    (hinj : Set.InjOn val s) (y : ℕ) (hy : ∀ i ∈ s, y < val i) :
    (∑ i ∈ s, 1 / ((val i : ℕ) : ℝ)^2) ≤ 2 / ((y + 1 : ℕ) : ℝ) := by
  classical
  let g (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹
  let b := s.sup val
  have hg (n : ℕ) : 0 ≤ g n := by
    unfold g
    apply sub_nonneg.mpr
    exact inv_anti₀ (by positivity) (by linarith)
  have hpoint (i : ι) (hi : i ∈ s) :
      1 / (val i : ℝ)^2 ≤ 2 * g (val i - 1) := by
    have hi0 : 1 ≤ val i := by have := hy i hi; omega
    have hv : (1 : ℝ) ≤ val i := by exact_mod_cast hi0
    simp only [g, Nat.cast_sub hi0, Nat.cast_one, sub_add_cancel]
    have he : (val i : ℝ) - 1 + 2 = (val i : ℝ) + 1 := by ring
    rw [he]
    have hp : 0 < (val i : ℝ) := by linarith
    have hq : 0 < (val i : ℝ) + 1 := by linarith
    field_simp
    nlinarith
  have hi : Set.InjOn (fun i ↦ val i - 1) s := by
    intro i hi j hj he
    apply hinj hi hj
    have h1 := hy i hi
    have h2 := hy j hj
    dsimp at he
    omega
  have hsub : s.image (fun i ↦ val i - 1) ⊆ Ico y b := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    have hb : val j ≤ b := Finset.le_sup hj
    have hy' := hy j hj
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have hsum : (∑ n ∈ Ico y b, g n) ≤ ((y : ℝ) + 1)⁻¹ := by
    by_cases h : y ≤ b
    · have hstep (n : ℕ) : g n = ((n : ℝ)+1)⁻¹ - (((n+1 : ℕ) : ℝ)+1)⁻¹ := by
        simp [g, Nat.cast_add, add_assoc, one_add_one_eq_two]
      calc
        _ = ∑ n ∈ Ico y b, (((n : ℝ)+1)⁻¹ - (((n+1 : ℕ) : ℝ)+1)⁻¹) :=
          sum_congr rfl fun n _ ↦ hstep n
        _ = ((y : ℝ)+1)⁻¹ - ((b : ℝ)+1)⁻¹ := by
          have ht := congrArg Neg.neg (Finset.sum_Ico_sub (fun n : ℕ ↦ ((n : ℝ)+1)⁻¹) h)
          simpa only [← sum_neg_distrib, neg_sub] using ht
        _ ≤ _ := sub_le_self _ (by positivity)
    · rw [Ico_eq_empty_of_le (le_of_not_ge h), sum_empty]
      positivity
  calc
    _ ≤ ∑ i ∈ s, 2 * g (val i - 1) := sum_le_sum hpoint
    _ = 2 * ∑ n ∈ s.image (fun i ↦ val i - 1), g n := by rw [sum_image hi, mul_sum]
    _ ≤ 2 * ∑ n ∈ Ico y b, g n :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ ↦ hg n)) (by norm_num)
    _ ≤ _ := by
      rw [Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hsum (by norm_num)

private theorem telescope_factor (h : ℕ) (hh : 1 ≤ h) :
    (∏ n ∈ Icc 2 h, (n : ℝ) / ((n : ℝ) - 1)) = (h : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, h = m + 1 := ⟨h - 1, by omega⟩
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [prod_Icc_succ_top (show 2 ≤ m + 1 + 1 by omega), ih (by omega)]
    push_cast
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

private theorem partialSeries_nonneg (D : Finset ℤ) (y : ℕ) : 0 ≤ partialSeries y D :=
  prod_nonneg (fun p _ ↦ local_nonneg D p)

private theorem partialSeries_le_power {D : Finset ℤ} {h y : ℕ} (hD : D ⊆ Icc (1 : ℤ) h)
    (hh : 1 ≤ h) (hy : h ≤ y) : partialSeries y D ≤ (h : ℝ)^D.card := by
  have hsub : primesThrough h ⊆ primesThrough y := fun p hp ↦
    mem_primesThrough.mpr ((mem_primesThrough.mp hp).trans hy)
  calc
    _ ≤ partialSeries h D := by
      exact prod_le_prod_of_subset_of_le_one hsub (fun p _ ↦ local_nonneg D p)
        (fun p _ hp ↦ (far_factor hD (lt_of_not_ge (fun hn ↦ hp (mem_primesThrough.mpr hn)))).1)
    _ ≤ ∏ p ∈ primesThrough h, ((p.val : ℝ) / ((p.val : ℝ) - 1)) ^ D.card := by
      apply prod_le_prod (fun p _ ↦ local_nonneg D p)
      intro p _
      have hp : (1 : ℝ) < p.val := by exact_mod_cast p.prop.one_lt
      have hp0 : (0 : ℝ) < p.val := zero_lt_one.trans hp
      have hm : 0 < (p.val : ℝ) - 1 := sub_pos.mpr hp
      have he : (((1 : ℝ) - 1 / p.val) ^ D.card)⁻¹ =
          ((p.val : ℝ) / ((p.val : ℝ) - 1)) ^ D.card := by
        rw [← inv_pow]
        have h : ((1 : ℝ) - 1 / p.val)⁻¹ = (p.val : ℝ) / ((p.val : ℝ) - 1) := by
          field_simp
        rw [h]
      rw [localFactor, he]
      exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
    _ ≤ ∏ n ∈ Icc 2 h, ((n : ℝ) / ((n : ℝ) - 1)) ^ D.card := by
      let S := (primesThrough h).map (show Nat.Primes ↪ ℕ from
        ⟨fun p ↦ p.val, fun _ _ h ↦ Subtype.ext h⟩)
      change (∏ p ∈ primesThrough h, ((p.val : ℝ) / ((p.val : ℝ) - 1)) ^ D.card) ≤ _
      have hmap : (∏ n ∈ S, ((n : ℝ) / ((n : ℝ) - 1)) ^ D.card) =
          ∏ p ∈ primesThrough h, ((p.val : ℝ) / ((p.val : ℝ) - 1)) ^ D.card := by
        unfold S
        rw [prod_map]
        rfl
      rw [← hmap]
      have hS : S ⊆ Icc 2 h := by
        intro n hn
        obtain ⟨p, hp, rfl⟩ := mem_map.mp hn
        exact mem_Icc.mpr ⟨p.prop.two_le, mem_primesThrough.mp hp⟩
      have hn (n : ℕ) (hn : n ∈ Icc 2 h) : 1 ≤ ((n : ℝ) / ((n : ℝ) - 1)) ^ D.card := by
        have h2 : (2 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
        apply one_le_pow₀
        exact (le_div_iff₀ (by linarith : 0 < (n : ℝ) - 1)).mpr (by linarith)
      exact prod_le_prod_of_subset_of_one_le hS
        (fun n hn' ↦ zero_le_one.trans (hn n (hS hn'))) (fun n hn' _ ↦ hn n hn')
    _ = _ := by rw [prod_pow, telescope_factor h hh]


private theorem tail_product_bounds {ι : Type*} (v : ι → ℕ) (hv : Function.Injective v)
    (y : ℕ) (hy : ∀ i, y < v i) (f : ι → ℝ) (hf : Multipliable f)
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) (C : ℝ) (hC : 0 ≤ C)
    (hpoint : ∀ i, 1 - f i ≤ C / (v i : ℝ)^2) :
    (∏' i, f i) ≤ 1 ∧ 1 - 2 * C / ((y + 1 : ℕ) : ℝ) ≤ ∏' i, f i := by
  refine ⟨hasProd_le_of_prod_le hf.hasProd
    (fun E ↦ Finset.prod_le_one (fun i _ ↦ hf0 i) (fun i _ ↦ hf1 i)),
    le_hasProd_of_le_prod hf.hasProd fun E ↦ ?_⟩
  have ha := product_sub_one_le_sum E f hf0 hf1
  have hsum : (∑ i ∈ E, (1 - f i)) ≤ 2 * C / ((y + 1 : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ i ∈ E, C * (1 / (v i : ℝ)^2) := by
        apply sum_le_sum
        intro i _
        simpa only [mul_one_div] using hpoint i
      _ = C * (∑ i ∈ E, 1 / (v i : ℝ)^2) := by rw [mul_sum]
      _ ≤ _ := by
        rw [mul_comm 2, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (finite_inverse_square_tail E v hv.injOn y (fun i _ ↦ hy i)) hC
  linarith

theorem series_truncation_error {D : Finset ℤ} {h y : ℕ} (hD : D ⊆ Icc (1 : ℤ) h)
    (hh : 1 ≤ h) (hy : h ≤ y) :
    |singularSeries D - partialSeries y D| ≤
      (h : ℝ)^D.card * (2 * tailConstant D.card / ((y + 1 : ℕ) : ℝ)) := by
  let s := primesThrough y
  let F (p : Nat.Primes) : ℝ := localFactor D p
  let f (p : {p : Nat.Primes // p ∉ s}) : ℝ := F p.val
  let v (p : {p : Nat.Primes // p ∉ s}) : ℕ := p.val.val
  have hm' : Multipliable f := far_tail_multipliable hD hy
  have hv : Function.Injective v := fun _ _ he ↦ Subtype.ext (Subtype.ext he)
  have hlarge (p : {p : Nat.Primes // p ∉ s}) : y < v p :=
    lt_of_not_ge (fun hp ↦ p.prop (mem_primesThrough.mpr hp))
  have hfar (p : {p : Nat.Primes // p ∉ s}) :
      f p ≤ 1 ∧ 1 - f p ≤ tailConstant D.card / (v p : ℝ)^2 :=
    far_factor hD (hy.trans_lt (hlarge p))
  obtain ⟨hu, hl⟩ := tail_product_bounds v hv y hlarge f hm'
    (fun p ↦ local_nonneg D p.val) (fun p ↦ (hfar p).1)
    (tailConstant D.card) (tailConstant_nonneg _) (fun p ↦ (hfar p).2)
  have hfinite : HasProd (fun p : (s : Set Nat.Primes) ↦ F p.val) (partialSeries y D) :=
    s.hasProd F
  have hcomplement : HasProd (fun p : ((s : Set Nat.Primes)ᶜ : Set Nat.Primes) ↦ F p.val)
      (∏' p, f p) := hm'.hasProd
  have hprod : HasProd F (partialSeries y D * (∏' p, f p)) := hfinite.mul_compl hcomplement
  have he : partialSeries y D * (∏' p, f p) = singularSeries D := hprod.tprod_eq.symm
  rw [← he, ← mul_sub_one, abs_mul, abs_of_nonneg (partialSeries_nonneg D y),
    abs_of_nonpos (sub_nonpos.mpr hu), neg_sub]
  exact mul_le_mul (partialSeries_le_power hD hh hy) (by linarith)
    (sub_nonneg.mpr hu) (by positivity)

end

end OMA.R_arxiv_2109_03767_R1

namespace OMA.R_arxiv_2109_03767_R1

open OMA.S_arxiv_2109_03767 Finset Filter Asymptotics
open scoped Classical Topology Function

noncomputable section

private abbrev PrimeIndex (y : ℕ) := {p : Nat.Primes // p ∈ primesThrough y}

private def sieveModulus (y : ℕ) : ℕ := ∏ p : PrimeIndex y, p.val.val

private instance sieveModulus_neZero (y : ℕ) : NeZero (sieveModulus y) :=
  ⟨prod_ne_zero_iff.mpr (fun p _ ↦ p.val.prop.ne_zero)⟩

private instance primeIndex_neZero {y : ℕ} (p : PrimeIndex y) : NeZero p.val.val :=
  ⟨p.val.prop.ne_zero⟩

private def inverseSieveDensity (y : ℕ) : ℝ :=
  ∏ p : PrimeIndex y, (1 - 1 / (p.val.val : ℝ))⁻¹

private def sieveCRT (y : ℕ) :
    ZMod (sieveModulus y) ≃+* ((p : PrimeIndex y) → ZMod p.val.val) := by
  apply ZMod.prodEquivPi
  intro p q hpq
  exact (Nat.coprime_primes p.val.prop q.val.prop).mpr fun h ↦
    hpq (Subtype.ext (Subtype.ext h))

private def excluded {y : ℕ} (p : PrimeIndex y) (D : Finset ℤ) :
    Finset (ZMod p.val.val) := D.image (fun d : ℤ ↦ -(d : ZMod p.val.val))

private theorem excluded_card {y : ℕ} (p : PrimeIndex y) (D : Finset ℤ) :
    (excluded p D).card = nu p.val D := by
  let r := p.val.val
  let c (d : ℤ) := (d : ZMod r)
  calc
    _ = ((D.image c).image (fun z : ZMod r ↦ -z)).card := by
      exact congrArg Finset.card (Finset.image_image (s := D) (f := c) (g := fun z : ZMod r ↦ -z)).symm
    _ = _ := card_image_of_injective _ neg_injective

private theorem unit_iff_sieve {y : ℕ} (x : ZMod (sieveModulus y)) (d : ℤ) :
    IsUnit (x + (d : ZMod (sieveModulus y))) ↔
      ∀ p : PrimeIndex y, sieveCRT y x p ≠ -(d : ZMod p.val.val) := by
  rw [← MulEquiv.isUnit_map (sieveCRT y), map_add, map_intCast, Pi.isUnit_iff]
  apply forall_congr'
  intro p
  let : Fact p.val.val.Prime := ⟨p.val.prop⟩
  change IsUnit (sieveCRT y x p + (d : ZMod p.val.val)) ↔ _
  rw [isUnit_iff_ne_zero]
  let r := p.val.val
  let a : ZMod r := sieveCRT y x p
  let b : ZMod r := (d : ZMod r)
  change a + b ≠ 0 ↔ a ≠ -b
  exact not_congr add_eq_zero_iff_eq_neg

private theorem card_sieve_residues (y : ℕ) (D : Finset ℤ) :
    ((univ : Finset (ZMod (sieveModulus y))).filter
      (fun x ↦ ∀ d ∈ D, IsUnit (x + (d : ZMod (sieveModulus y))))).card =
      ∏ p : PrimeIndex y, (p.val.val - nu p.val D) := by
  let A := (univ : Finset (ZMod (sieveModulus y))).filter
    (fun x ↦ ∀ d ∈ D, IsUnit (x + (d : ZMod (sieveModulus y))))
  let B := Fintype.piFinset (fun p : PrimeIndex y ↦ (excluded p D)ᶜ)
  have he (x : ZMod (sieveModulus y)) : x ∈ A ↔ sieveCRT y x ∈ B := by
    simp only [A, B, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_compl,
      unit_iff_sieve, excluded, mem_image, not_exists, not_and]
    constructor
    · intro h p d hd he
      exact h d hd p he.symm
    · intro h d hd p he
      exact h p d hd he.symm
  have hc : A.card = B.card := Finset.card_bij (fun x _ ↦ sieveCRT y x)
    (fun x hx ↦ (he x).mp hx) (fun x _ z _ hxz ↦ (sieveCRT y).injective hxz)
    (fun z hz ↦ ⟨(sieveCRT y).symm z,
      (he _).mpr (by simpa only [RingEquiv.apply_symm_apply] using hz), (sieveCRT y).apply_symm_apply z⟩)
  rw [hc]
  simp only [B, Fintype.card_piFinset, card_compl, ZMod.card, excluded_card]

private def normalizedUnit (y : ℕ) (x : ZMod (sieveModulus y)) (d : ℤ) : ℝ :=
  if IsUnit (x + (d : ZMod (sieveModulus y))) then inverseSieveDensity y else 0

private def residueAverage (y : ℕ) (f : ZMod (sieveModulus y) → ℝ) : ℝ :=
  (∑ x, f x) / (sieveModulus y : ℝ)

private theorem partialSeries_eq_average (y : ℕ) (D : Finset ℤ) :
    partialSeries y D = residueAverage y (fun x ↦ ∏ d ∈ D, normalizedUnit y x d) := by
  have hpoint (x : ZMod (sieveModulus y)) :
      (∏ d ∈ D, normalizedUnit y x d) =
        if ∀ d ∈ D, IsUnit (x + (d : ZMod (sieveModulus y))) then
          inverseSieveDensity y ^ D.card else 0 := by
    by_cases h : ∀ d ∈ D, IsUnit (x + (d : ZMod (sieveModulus y)))
    · rw [if_pos h]
      calc
        _ = ∏ _d ∈ D, inverseSieveDensity y :=
          prod_congr rfl fun d hd ↦ if_pos (h d hd)
        _ = _ := prod_const _
    · rw [if_neg h]
      push Not at h
      obtain ⟨d, hd, hx⟩ := h
      exact prod_eq_zero hd (if_neg hx)
  unfold residueAverage
  simp_rw [hpoint]
  rw [← sum_filter, sum_const, nsmul_eq_mul, card_sieve_residues]
  unfold partialSeries inverseSieveDensity sieveModulus
  rw [← prod_attach, ← prod_pow, Nat.cast_prod, Nat.cast_prod, ← prod_mul_distrib, ← prod_div_distrib]
  apply prod_congr rfl
  intro p _
  let r := p.val.val
  let n := nu r D
  have hn : n ≤ r := nu_le_prime D p.val
  have hp : (0 : ℝ) < r := by exact_mod_cast p.val.prop.pos
  change (((1 : ℝ) - 1 / (r : ℝ)) ^ D.card)⁻¹ * (1 - (n : ℝ) / r) =
    (((r - n : ℕ) : ℝ) * ((1 - 1 / (r : ℝ))⁻¹)^D.card) / (r : ℝ)
  rw [Nat.cast_sub hn, inv_pow]
  field_simp

private def partialSeriesZero (y : ℕ) (D : Finset ℤ) : ℝ :=
  ∑ T ∈ D.powerset, (-1 : ℝ) ^ (D \ T).card * partialSeries y T

theorem partialSeriesZero_eq_average (y : ℕ) (D : Finset ℤ) :
    partialSeriesZero y D =
      residueAverage y (fun x ↦ ∏ d ∈ D, (normalizedUnit y x d - 1)) := by
  unfold partialSeriesZero
  simp_rw [partialSeries_eq_average, residueAverage, ← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro x _
  simp_rw [sub_eq_add_neg]
  rw [prod_add]
  apply sum_congr rfl
  intro T _
  rw [prod_const, mul_comm]

private def tuples (k h : ℕ) : Finset (Fin k → ℤ) :=
  (Fintype.piFinset (fun _ : Fin k ↦ Icc (1 : ℤ) h)).filter Function.Injective

private def finiteMoment (y k h : ℕ) : ℝ :=
  residueAverage y (fun x ↦ ∑ d ∈ tuples k h, ∏ i : Fin k, (normalizedUnit y x (d i) - 1))

theorem finiteMoment_eq_partial (y k h : ℕ) :
    finiteMoment y k h = ∑ d ∈ tuples k h, partialSeriesZero y (univ.image d) := by
  unfold finiteMoment residueAverage
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro d hd
  rw [partialSeriesZero_eq_average, residueAverage]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [prod_image (mem_filter.mp hd).2.injOn]

end

end OMA.R_arxiv_2109_03767_R1

namespace OMA.R_arxiv_2109_03767_R1

open OMA.S_arxiv_2109_03767 Finset Polynomial
open scoped Classical

noncomputable section

/-- Number of shifts in the interval that are coprime to the sieve modulus. -/
private def coprimeCount (y h : ℕ) (x : ZMod (sieveModulus y)) : ℕ :=
  ((Icc (1 : ℤ) h).filter
    (fun d : ℤ ↦ IsUnit (x + (d : ZMod (sieveModulus y))))).card

/-- The coefficient of the two-factor polynomial determined by the coprime count. -/
private def countCoefficient (y k h : ℕ) (x : ZMod (sieveModulus y)) : ℝ :=
  (((1 + C (inverseSieveDensity y - 1) * X) ^ coprimeCount y h x) *
    ((1 - X) ^ (h - coprimeCount y h x))).coeff k

private def sieveMoment (y k h : ℕ) : ℝ :=
  (k.factorial : ℝ) * residueAverage y (countCoefficient y k h)

private theorem interval_card (h : ℕ) : (Icc (1 : ℤ) h).card = h := by
  rw [Int.card_Icc]
  omega

private theorem tuple_fiber_card {k h : ℕ} {D : Finset ℤ}
    (hD : D ⊆ Icc (1 : ℤ) h) (hc : D.card = k) :
    ((tuples k h).filter (fun d ↦ univ.image d = D)).card = k.factorial := by
  let S := (tuples k h).filter (fun d ↦ univ.image d = D)
  let e : S ≃ (Fin k ≃ D) :=
    { toFun := fun d ↦ by
        have hd := (mem_filter.mp d.prop).1
        have himg := (mem_filter.mp d.prop).2
        let f (i : Fin k) : D := ⟨d.val i, himg ▸ mem_image_of_mem d.val (mem_univ i)⟩
        refine Equiv.ofBijective f ⟨?_, ?_⟩
        · intro i j he
          exact (mem_filter.mp hd).2 (congrArg Subtype.val he)
        · intro z
          have hz : z.val ∈ univ.image d.val := himg.symm ▸ z.prop
          obtain ⟨i, _, he⟩ := mem_image.mp hz
          exact ⟨i, Subtype.ext he⟩
      invFun := fun e ↦ by
        let d (i : Fin k) := (e i).val
        have hd : Function.Injective d := fun _ _ he ↦ e.injective (Subtype.ext he)
        have hI : univ.image d = D := by
          ext x
          constructor
          · intro hx
            obtain ⟨i, _, rfl⟩ := mem_image.mp hx
            exact (e i).prop
          · intro hx
            obtain ⟨i, he⟩ := e.surjective ⟨x, hx⟩
            exact mem_image.mpr ⟨i, mem_univ _, congrArg Subtype.val he⟩
        exact ⟨d, mem_filter.mpr ⟨mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun i ↦ hD (e i).prop, hd⟩, hI⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by ext i; rfl }
  let e' := e.trans (Equiv.equivCongr (Equiv.refl (Fin k)) (D.equivFinOfCardEq hc))
  have H := Fintype.card_congr e'
  simpa only [Fintype.card_coe, Fintype.card_perm, Fintype.card_fin] using H

private theorem sum_tuples_eq_subsets (k h : ℕ) (w : ℤ → ℝ) :
    (∑ d ∈ tuples k h, ∏ i : Fin k, w (d i)) =
      (k.factorial : ℝ) * (∑ D ∈ (Icc (1 : ℤ) h).powersetCard k, ∏ x ∈ D, w x) := by
  have hmap (d : Fin k → ℤ) (hd : d ∈ tuples k h) :
      univ.image d ∈ (Icc (1 : ℤ) h).powersetCard k := by
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro t ht
      obtain ⟨i, _, rfl⟩ := mem_image.mp ht
      exact Fintype.mem_piFinset.mp (mem_filter.mp hd).1 i
    · rw [card_image_of_injective _ (mem_filter.mp hd).2, card_univ, Fintype.card_fin]
  calc
    _ = ∑ d ∈ tuples k h, ∏ x ∈ univ.image d, w x := by
      apply sum_congr rfl
      intro d hd
      rw [prod_image (mem_filter.mp hd).2.injOn]
    _ = ∑ D ∈ (Icc (1 : ℤ) h).powersetCard k,
        ∑ d ∈ (tuples k h).filter (fun d ↦ univ.image d = D), ∏ x ∈ univ.image d, w x := by
      symm
      exact sum_fiberwise_of_maps_to hmap _
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro D hD
      have hset := mem_powersetCard.mp hD
      calc
        _ = ∑ d ∈ (tuples k h).filter (fun d ↦ univ.image d = D), ∏ x ∈ D, w x := by
          apply sum_congr rfl
          intro d hd
          rw [(mem_filter.mp hd).2]
        _ = _ := by
          rw [sum_const, nsmul_eq_mul, tuple_fiber_card hset.1 hset.2]

private theorem weighted_subsets_eq_coefficient (S : Finset ℤ) (w : ℤ → ℝ) (k : ℕ) :
    (∑ T ∈ S.powersetCard k, ∏ d ∈ T, w d) =
      (∏ d ∈ S, (1 + C (w d) * X)).coeff k := by
  simp_rw [add_comm (1 : ℝ[X])]
  rw [prod_add, finsetSum_coeff]
  simp only [prod_const_one, mul_one]
  conv_rhs =>
    enter [2, T]
    rw [prod_mul_distrib, ← map_prod, prod_const, coeff_C_mul, coeff_X_pow]
  rw [powersetCard_eq_filter, sum_filter]
  apply sum_congr rfl
  intro T _
  by_cases h : T.card = k
  · simp [h]
  · simp [h, Ne.symm h]

private theorem countCoefficient_eq_subsets (y k h : ℕ) (x : ZMod (sieveModulus y)) :
    countCoefficient y k h x =
      ∑ D ∈ (Icc (1 : ℤ) h).powersetCard k, ∏ d ∈ D, (normalizedUnit y x d - 1) := by
  rw [weighted_subsets_eq_coefficient]
  unfold countCoefficient
  congr 1
  let S := Icc (1 : ℤ) h
  let p (d : ℤ) := IsUnit (x + (d : ZMod (sieveModulus y)))
  let P (d : ℤ) : ℝ[X] := 1 + C (normalizedUnit y x d - 1) * X
  have hcount : coprimeCount y h x = (S.filter p).card := by
    unfold coprimeCount
    apply congrArg (@Finset.card ℤ)
    ext d
    simp [S, p]
  have hsize : (S.filter (fun d ↦ ¬ p d)).card = h - coprimeCount y h x := by
    have hc := card_filter_add_card_filter_not (s := S) p
    change (S.filter p).card + (S.filter (fun d ↦ ¬p d)).card = S.card at hc
    rw [show S.card = h from interval_card h] at hc
    rw [hcount]
    omega
  change _ = ∏ d ∈ S, P d
  rw [← prod_filter_mul_prod_filter_not S p P]
  congr 1
  · rw [hcount, ← prod_const]
    apply prod_congr rfl
    intro d hd
    simp [P, normalizedUnit, show IsUnit (x + (d : ZMod (sieveModulus y))) from (mem_filter.mp hd).2]
  · rw [← hsize, ← prod_const]
    apply prod_congr rfl
    intro d hd
    simp [P, normalizedUnit,
      show ¬IsUnit (x + (d : ZMod (sieveModulus y))) from (mem_filter.mp hd).2, sub_eq_add_neg]

theorem sieveMoment_eq_finiteMoment (y k h : ℕ) : sieveMoment y k h = finiteMoment y k h := by
  unfold sieveMoment finiteMoment residueAverage
  have hpoint (x : ZMod (sieveModulus y)) : (∑ d ∈ tuples k h, ∏ i : Fin k,
      (normalizedUnit y x (d i) - 1)) = k.factorial * countCoefficient y k h x :=
    (sum_tuples_eq_subsets k h (fun d ↦ normalizedUnit y x d - 1)).trans
      (congrArg (fun r : ℝ ↦ (k.factorial : ℝ) * r) (countCoefficient_eq_subsets y k h x).symm)
  simp_rw [hpoint]
  rw [← mul_sum, mul_div_assoc]

end

end OMA.R_arxiv_2109_03767_R1

namespace OMA.R_arxiv_2109_03767_R1

open OMA.S_arxiv_2109_03767 Finset Filter Asymptotics
open scoped Classical Topology

noncomputable section

private def cutoff (k h : ℕ) : ℕ := h ^ (2 * k + 2)

private def scale (k h : ℕ) : ℝ :=
  (h : ℝ) ^ ((k - 1) / 2) * Real.log (h : ℝ) ^ ((k + 1) / 2)

private theorem image_tuple_bound {k h : ℕ} {d : Fin k → ℤ} (hd : d ∈ tuples k h) :
    univ.image d ⊆ Icc (1 : ℤ) h := by
  intro t ht
  obtain ⟨i, _, rfl⟩ := mem_image.mp ht
  exact Fintype.mem_piFinset.mp (mem_filter.mp hd).1 i

private theorem image_tuple_card {k h : ℕ} {d : Fin k → ℤ} (hd : d ∈ tuples k h) :
    (univ.image d).card = k := by
  rw [card_image_of_injective _ (mem_filter.mp hd).2, card_univ, Fintype.card_fin]

private theorem tuple_card_bound (k h : ℕ) : (tuples k h).card ≤ h ^ k := by
  unfold tuples
  refine (card_filter_le _ _).trans_eq ?_
  rw [Fintype.card_piFinset_const]
  congr 1
  rw [Int.card_Icc]
  omega

private theorem tailConstant_mono {j k : ℕ} (h : j ≤ k) :
    tailConstant j ≤ tailConstant k := by
  unfold tailConstant
  gcongr
  norm_num

private theorem seriesZero_truncation_error {D : Finset ℤ} {k h y : ℕ}
    (hD : D ⊆ Icc (1 : ℤ) h) (hk : D.card ≤ k) (hh : 1 ≤ h) (hy : h ≤ y) :
    |singularSeriesZero D - partialSeriesZero y D| ≤
      (2 : ℝ)^k * ((h : ℝ)^k * (2 * tailConstant k / ((y + 1 : ℕ) : ℝ))) := by
  unfold singularSeriesZero partialSeriesZero
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ T ∈ D.powerset, |(-1 : ℝ)^(D \ T).card * singularSeries T -
          (-1 : ℝ)^(D \ T).card * partialSeries y T| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _T ∈ D.powerset, (h : ℝ)^k *
        (2 * tailConstant k / ((y + 1 : ℕ) : ℝ)) := by
      apply sum_le_sum
      intro T hT
      have hT' := mem_powerset.mp hT
      have hTk := (card_le_card hT').trans hk
      rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      refine (series_truncation_error (hT'.trans hD) hh hy).trans ?_
      have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
      have htail := tailConstant_mono hTk
      have hnonneg : 0 ≤ tailConstant T.card := by unfold tailConstant; positivity
      gcongr
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      apply mul_le_mul_of_nonneg_right _ (by unfold tailConstant; positivity)
      exact pow_le_pow_right₀ (by norm_num) hk

theorem finiteMoment_error (k h : ℕ) (hh : 1 ≤ h) :
    |R k h - sieveMoment (cutoff k h) k h| ≤ (2 : ℝ)^k * (2 * tailConstant k) / (h : ℝ)^2 := by
  let y := cutoff k h
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hy : h ≤ y := by
    change h ≤ h ^ (2 * k + 2)
    simpa using Nat.pow_le_pow_right hh (show 1 ≤ 2 * k + 2 by omega)
  rw [sieveMoment_eq_finiteMoment, finiteMoment_eq_partial]
  change |(∑ d ∈ tuples k h, singularSeriesZero (univ.image d)) -
    (∑ d ∈ tuples k h, partialSeriesZero y (univ.image d))| ≤ _
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ tuples k h, |singularSeriesZero (univ.image d) -
          partialSeriesZero y (univ.image d)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ tuples k h, (2 : ℝ)^k * ((h : ℝ)^k *
        (2 * tailConstant k / ((y + 1 : ℕ) : ℝ))) := by
      apply sum_le_sum
      intro d hd
      exact seriesZero_truncation_error (image_tuple_bound hd) (image_tuple_card hd).le hh hy
    _ ≤ (h : ℝ)^k * ((2 : ℝ)^k * ((h : ℝ)^k *
        (2 * tailConstant k / ((y + 1 : ℕ) : ℝ)))) := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by unfold tailConstant; positivity)
      exact_mod_cast tuple_card_bound k h
    _ = (2 : ℝ)^k * (2 * tailConstant k) *
        ((h : ℝ) ^ (2 * k) / ((y + 1 : ℕ) : ℝ)) := by
      rw [show 2 * k = k + k by omega, pow_add]
      ring
    _ ≤ _ := by
      have hh0 : 0 < (h : ℝ) := zero_lt_one.trans_le hh'
      have hd : (h : ℝ) ^ (2 * k) / ((y + 1 : ℕ) : ℝ) ≤ 1 / (h : ℝ)^2 := by
        apply (div_le_div_iff₀ (by positivity) (pow_pos hh0 2)).mpr
        rw [← pow_add, one_mul]
        exact_mod_cast (show y ≤ y + 1 by omega)
      have hk0 : 0 ≤ (2 : ℝ)^k * (2 * tailConstant k) := by
        unfold tailConstant
        positivity
      exact (mul_le_mul_of_nonneg_left hd hk0).trans_eq (mul_one_div _ _)

private theorem scale_tendsto {k : ℕ} (hk : 3 ≤ k) : Tendsto (scale k) atTop atTop := by
  have hN := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop)
  unfold scale
  exact ((tendsto_pow_atTop (show (k - 1) / 2 ≠ 0 by omega)).comp hN).atTop_mul_atTop₀
    ((tendsto_pow_atTop (show (k + 1) / 2 ≠ 0 by omega)).comp (Real.tendsto_log_atTop.comp hN))

theorem finiteMoment_same_scale (k : ℕ) (hk : 3 ≤ k)
    (H : (fun h ↦ sieveMoment (cutoff k h) k h) =Θ[atTop] scale k) :
    (fun h ↦ R k h) =Θ[atTop] scale k := by
  let K := (2 : ℝ)^k * (2 * tailConstant k)
  have hK : 0 ≤ K := by unfold K tailConstant; positivity
  have hErr : (fun h ↦ R k h - sieveMoment (cutoff k h) k h) =o[atTop] scale k := by
    have hc : (fun _ : ℕ ↦ K) =o[atTop] scale k := by
      rw [isLittleO_const_left]
      exact Or.inr (tendsto_norm_atTop_atTop.comp (scale_tendsto hk))
    refine (IsBigO.of_bound' ?_).trans_isLittleO hc
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with h hh
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hK]
    refine (finiteMoment_error k h hh).trans ?_
    have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
    exact div_le_self hK (one_le_pow₀ hh')
  have h := (hErr.trans_isBigO H.symm.isBigO).isEquivalent
  exact h.isTheta.trans H

/-- De la Bretèche's cubic asymptotic in the finite residue model. -/
def H1 : Prop :=
  (fun h : ℕ ↦ sieveMoment (cutoff 3 h) 3 h) ~[atTop]
    (fun h : ℕ ↦ (9 / 4 : ℝ) * scale 3 h)

/-- The upper estimate for each higher odd finite residue moment. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 5 ≤ k →
    (fun h : ℕ ↦ sieveMoment (cutoff k h) k h) =O[atTop] scale k

/-- The matching lower estimate for each higher odd finite residue moment. -/
def H3 : Prop :=
  ∀ k : ℕ, Odd k → 5 ≤ k →
    scale k =O[atTop] (fun h : ℕ ↦ sieveMoment (cutoff k h) k h)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2109_03767.main := by
  intro h1 h2 h3 k hodd hk
  by_cases hk3 : k = 3
  · subst k
    have hconst : (fun h : ℕ ↦ (9 / 4 : ℝ) * scale 3 h) =Θ[atTop] scale 3 :=
      (isTheta_refl _ _).const_mul_left (by norm_num)
    exact finiteMoment_same_scale 3 (by decide) (h1.isTheta.trans hconst)
  · have hk5 : 5 ≤ k := by obtain ⟨m, hm⟩ := hodd; omega
    exact finiteMoment_same_scale k hk ⟨h2 k hodd hk5, h3 k hodd hk5⟩

end

end OMA.R_arxiv_2109_03767_R1
