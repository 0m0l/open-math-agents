import OMAStatements.S_arxiv_2602_07563
import Mathlib

/-!
# Reduction of arXiv:2602.07563 (Conjecture 11, Wästlund 2026)

This reduction proves inside `R1`:
1. The base case `k = 1` directly from the `m * n`-dimensional integral `momentGF 1 m n z`,
   yielding `momentGF 1 m n z = (m * n : ℂ) / ((m * n : ℂ) - z) ≠ 0` for `‖z‖ < m * n`.
2. Nonvanishing of every denominator factor `(m - j)(n - k + i) - (i - j) z` in Wästlund's
   recursion `(41)` throughout the open disk `‖z‖ < m * n / k` (for `1 ≤ i ≤ k`, `j < i`),
   guaranteeing that the recursion uniquely determines the table `L i j` (`0 ≤ j ≤ i ≤ k`).
3. The cases `k = 2` and `k = 3` (Wästlund's Proposition 15) from the recursion (`H1`), with
   `k = 3` proved without Rouché's theorem via the pointwise reverse-triangle inequality
   `‖P_{J,3}(z)‖ > 3 (m n / 3)^2 > ‖z‖^2` on `‖z‖ < m * n / 3`.

This reduces Conjecture 11 to three hypotheses:
* `H1`: Wästlund's Theorem 8 (the division-free rational recursion `(41)` computes
  `momentGF k m n z` for `2 ≤ k ≤ m, n` and `‖z‖ < m * n / k`).
* `H2`: Purely algebraic zero-freeness of recursion `(41)` at `k = 4` (`4 ≤ m, n`, `‖z‖ < m n / 4`).
* `H3`: Purely algebraic zero-freeness of recursion `(41)` for `k ≥ 5` (`5 ≤ k ≤ m, n`, `‖z‖ < m n / k`).
-/

namespace OMA.R_arxiv_2602_07563_R1

open MeasureTheory Complex Set OMA.S_arxiv_2602_07563
open scoped BigOperators

/-- Wästlund's Theorem 8: for `2 ≤ k ≤ m, n` and `‖z‖ < m * n / k`, `momentGF k m n z` is
computed by a table `L : ℕ → ℕ → ℂ` satisfying the division-free recursion `(41)`. -/
def H1 : Prop :=
  ∀ k m n : ℕ, 2 ≤ k → k ≤ m → k ≤ n →
    ∀ z : ℂ, ‖z‖ < ((m : ℝ) * n) / k →
      ∃ L : ℕ → ℕ → ℂ,
        L 0 0 = 1 ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
          (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * L i j =
            ((n - k + i : ℕ) : ℂ) * L (i - 1) j +
              if j = 0 then 0
              else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * L i (j - 1) +
                ((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) * L (i - 1) (j - 1)) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ k →
          ((n - k + i : ℕ) : ℂ) * L i i =
            z * L i (i - 1) + ((n - k + i : ℕ) : ℂ) * L (i - 1) (i - 1)) ∧
        L k k = momentGF k m n z

/-- Algebraic zero-freeness of Wästlund's recursion `(41)` at `k = 4` (`4 ≤ m, n`,
`‖z‖ < m * n / 4`). -/
def H2 : Prop :=
  ∀ m n : ℕ, 4 ≤ m → 4 ≤ n →
    ∀ z : ℂ, ‖z‖ < ((m : ℝ) * n) / 4 →
      ∀ L : ℕ → ℕ → ℂ,
        L 0 0 = 1 →
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ j : ℕ, j < i →
          (((m - j : ℕ) : ℂ) * ((n - 4 + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * L i j =
            ((n - 4 + i : ℕ) : ℂ) * L (i - 1) j +
              if j = 0 then 0
              else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * L i (j - 1) +
                ((m - j : ℕ) : ℂ) * ((n - 4 + i : ℕ) : ℂ) * L (i - 1) (j - 1)) →
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          ((n - 4 + i : ℕ) : ℂ) * L i i =
            z * L i (i - 1) + ((n - 4 + i : ℕ) : ℂ) * L (i - 1) (i - 1)) →
        L 4 4 ≠ 0

/-- Algebraic zero-freeness of Wästlund's recursion `(41)` for `k ≥ 5` (`5 ≤ k ≤ m, n`,
`‖z‖ < m * n / k`). -/
def H3 : Prop :=
  ∀ k m n : ℕ, 5 ≤ k → k ≤ m → k ≤ n →
    ∀ z : ℂ, ‖z‖ < ((m : ℝ) * n) / k →
      ∀ L : ℕ → ℕ → ℂ,
        L 0 0 = 1 →
        (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
          (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * L i j =
            ((n - k + i : ℕ) : ℂ) * L (i - 1) j +
              if j = 0 then 0
              else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * L i (j - 1) +
                ((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) * L (i - 1) (j - 1)) →
        (∀ i : ℕ, 1 ≤ i → i ≤ k →
          ((n - k + i : ℕ) : ℂ) * L i i =
            z * L i (i - 1) + ((n - k + i : ℕ) : ℂ) * L (i - 1) (i - 1)) →
        L k k ≠ 0

lemma rec_denom_ne_zero {k m n i j : ℕ} {z : ℂ}
    (hk : 0 < k) (hkm : k ≤ m) (hkn : k ≤ n) (hi : i ≤ k) (hji : j < i)
    (hz : ‖z‖ < ((m : ℝ) * n) / k) :
    (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) ≠ 0 := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hij_pos : (0 : ℝ) < ((i - j : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hji)
  have h1 : ((i - j : ℕ) : ℝ) * ‖z‖ < ((i - j : ℕ) : ℝ) * (((m : ℝ) * n) / k) :=
    mul_lt_mul_of_pos_left hz hij_pos
  have h2 : ((i - j : ℕ) : ℝ) * (((m : ℝ) * n) / k) ≤ ((m - j : ℕ) : ℝ) * ((n - k + i : ℕ) : ℝ) := by
    rw [mul_div_assoc', div_le_iff₀ hkR]
    have hjm : j ≤ m := le_trans hji.le (le_trans hi hkm)
    have hcast_ij : ((i - j : ℕ) : ℝ) = (i : ℝ) - j := Nat.cast_sub hji.le
    have hcast_mj : ((m - j : ℕ) : ℝ) = (m : ℝ) - j := Nat.cast_sub hjm
    have hcast_nki : ((n - k + i : ℕ) : ℝ) = (n : ℝ) - k + i := by
      rw [Nat.cast_add, Nat.cast_sub hkn]
    rw [hcast_ij, hcast_mj, hcast_nki]
    have hkmR : (0 : ℝ) ≤ (m : ℝ) - k := sub_nonneg.mpr (Nat.cast_le.mpr hkm)
    have hknR : (0 : ℝ) ≤ (n : ℝ) - k := sub_nonneg.mpr (Nat.cast_le.mpr hkn)
    have hiR : (0 : ℝ) ≤ (k : ℝ) - i := sub_nonneg.mpr (Nat.cast_le.mpr hi)
    have hjR : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hdiff : ((m : ℝ) - j) * ((n : ℝ) - k + i) * k - ((i : ℝ) - j) * ((m : ℝ) * n) =
        (j : ℝ) * n * (m - k) + ((k : ℝ) - i) * m * (n - k) + k * j * (k - i) := by ring
    have hnn : 0 ≤ (j : ℝ) * n * (m - k) + ((k : ℝ) - i) * m * (n - k) + k * j * (k - i) := by
      positivity
    linarith
  intro hzero
  have heq : (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ)) = ((i - j : ℕ) : ℂ) * z :=
    sub_eq_zero.mp hzero
  have hnorm := congrArg norm heq
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast] at hnorm
  linarith

lemma measurePreserving_uncurry (m n : ℕ) :
    MeasurePreserving (Function.uncurry : Costs m n → (Fin m × Fin n → ℝ)) volume volume := by
  have hm : Measurable (Function.uncurry : Costs m n → (Fin m × Fin n → ℝ)) := by
    rw [measurable_pi_iff]
    intro p
    exact (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre :
      (Function.uncurry : Costs m n → (Fin m × Fin n → ℝ)) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i : Fin m => Set.univ.pi (fun j : Fin n => s (i, j))) := by
    ext a
    simp [Set.mem_pi, Prod.forall]
  rw [hpre]
  change Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin n => (volume : Measure ℝ)))
      (Set.univ.pi (fun i : Fin m => Set.univ.pi (fun j : Fin n => s (i, j)))) = _
  rw [Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun p : Fin m × Fin n => volume (s p))).symm

lemma measurePreserving_piSplit {ι : Type*} [Fintype ι] [DecidableEq ι] (p₀ : ι) :
    MeasurePreserving
      (fun f : ι → ℝ => (f p₀, fun q : {q : ι // q ≠ p₀} => f q.1))
      volume (volume.prod volume) := by
  let e : (ι → ℝ) ≃ᵐ ℝ × ({q : ι // q ≠ p₀} → ℝ) :=
    { toFun := fun f => (f p₀, fun q => f q.1)
      invFun := fun tu q => if h : q = p₀ then tu.1 else tu.2 ⟨q, h⟩
      left_inv := fun f => by
        ext q
        by_cases hq : q = p₀
        · subst hq; simp
        · simp [hq]
      right_inv := fun ⟨t, u⟩ => by
        ext
        · simp
        · rename_i q; simp [q.2]
      measurable_toFun := Measurable.prodMk (measurable_pi_apply p₀)
        (measurable_pi_lambda _ (fun q => measurable_pi_apply q.1))
      measurable_invFun := by
        rw [measurable_pi_iff]
        intro q
        by_cases hq : q = p₀
        · subst hq; simpa using measurable_fst
        · convert (measurable_pi_apply (⟨q, hq⟩ : {r : ι // r ≠ p₀})).comp measurable_snd using 1
          ext tu
          simp [hq] }
  have hsymm : MeasurePreserving e.symm (volume.prod volume) volume := by
    refine ⟨e.symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq (fun s hs => ?_)
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre :
        e.symm ⁻¹' Set.univ.pi s =
          s p₀ ×ˢ Set.univ.pi (fun q : {q : ι // q ≠ p₀} => s q.1) := by
      ext ⟨t, u⟩
      simp only [e, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
      constructor
      · intro h
        refine ⟨by simpa using h p₀, fun q => by simpa [q.2] using h q.1⟩
      · rintro ⟨ht, hu⟩ q
        by_cases hq : q = p₀
        · subst hq; simpa using ht
        · simpa [hq] using hu ⟨q, hq⟩
    rw [hpre, Measure.prod_prod]
    change volume (s p₀) * Measure.pi (fun _ : {q : ι // q ≠ p₀} => (volume : Measure ℝ))
        (Set.univ.pi (fun q : {q : ι // q ≠ p₀} => s q.1)) = _
    rw [Measure.pi_pi]
    exact (Fintype.prod_eq_mul_prod_subtype_ne (fun q : ι => volume (s q)) p₀).symm
  exact hsymm.symm e.symm

lemma measurableEmbedding_piSplit {ι : Type*} [Fintype ι] [DecidableEq ι] (p₀ : ι) :
    MeasurableEmbedding (fun f : ι → ℝ => (f p₀, fun q : {q : ι // q ≠ p₀} => f q.1)) := by
  let e : (ι → ℝ) ≃ᵐ ℝ × ({q : ι // q ≠ p₀} → ℝ) :=
    { toFun := fun f => (f p₀, fun q => f q.1)
      invFun := fun tu q => if h : q = p₀ then tu.1 else tu.2 ⟨q, h⟩
      left_inv := fun f => by
        ext q
        by_cases hq : q = p₀
        · subst hq; simp
        · simp [hq]
      right_inv := fun ⟨t, u⟩ => by
        ext
        · simp
        · rename_i q; simp [q.2]
      measurable_toFun := Measurable.prodMk (measurable_pi_apply p₀)
        (measurable_pi_lambda _ (fun q => measurable_pi_apply q.1))
      measurable_invFun := by
        rw [measurable_pi_iff]
        intro q
        by_cases hq : q = p₀
        · subst hq; simpa using measurable_fst
        · convert (measurable_pi_apply (⟨q, hq⟩ : {r : ι // r ≠ p₀})).comp measurable_snd using 1
          ext tu
          simp [hq] }
  exact e.measurableEmbedding

lemma volume_pi_eq_zero_of_coord_eq_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι) (c : ℝ) :
    volume ({f : ι → ℝ | f p = c}) = 0 := by
  have hmp := measurePreserving_piSplit (ι := ι) p
  have hemb := measurableEmbedding_piSplit (ι := ι) p
  have hpre :
      {f : ι → ℝ | f p = c} =
        (fun f : ι → ℝ => (f p, fun q : {q : ι // q ≠ p} => f q.1)) ⁻¹'
          (({c} : Set ℝ) ×ˢ Set.univ) := by
    ext f
    simp
  rw [hpre, ← Measure.map_apply hmp.measurable ((measurableSet_singleton c).prod MeasurableSet.univ),
    hmp.map_eq, Measure.prod_prod, Real.volume_singleton, zero_mul]

lemma volume_pi_eq_zero_of_two_coords_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q : ι} (hpq : p ≠ q) :
    volume ({f : ι → ℝ | f p = f q}) = 0 := by
  have hmp := measurePreserving_piSplit (ι := ι) p
  have hmeas :
      MeasurableSet {tu : ℝ × ({r : ι // r ≠ p} → ℝ) | tu.1 = tu.2 ⟨q, hpq.symm⟩} :=
    measurableSet_eq_fun measurable_fst
      ((measurable_pi_apply (⟨q, hpq.symm⟩ : {r : ι // r ≠ p})).comp measurable_snd)
  have hpre :
      {f : ι → ℝ | f p = f q} =
        (fun f : ι → ℝ => (f p, fun r : {r : ι // r ≠ p} => f r.1)) ⁻¹'
          {tu : ℝ × ({r : ι // r ≠ p} → ℝ) | tu.1 = tu.2 ⟨q, hpq.symm⟩} := by
    ext f
    simp
  rw [hpre, ← Measure.map_apply hmp.measurable hmeas, hmp.map_eq, Measure.prod_apply_symm hmeas]
  have hinner : ∀ u : {r : ι // r ≠ p} → ℝ,
      volume ((fun t : ℝ => (t, u)) ⁻¹'
        {tu : ℝ × ({r : ι // r ≠ p} → ℝ) | tu.1 = tu.2 ⟨q, hpq.symm⟩}) = 0 := by
    intro u
    have hset :
        ((fun t : ℝ => (t, u)) ⁻¹' {tu : ℝ × ({r : ι // r ≠ p} → ℝ) | tu.1 = tu.2 ⟨q, hpq.symm⟩}) =
          {u ⟨q, hpq.symm⟩} := by
      ext t; simp
    rw [hset, Real.volume_singleton]
  simp only [hinner, lintegral_zero]

lemma minCost_one_eq_inf' {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (a : Costs m n) :
    minCost 1 a =
      Finset.inf' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨⟨0, hm⟩, ⟨0, hn⟩⟩⟩)
        (fun p : Fin m × Fin n => a p.1 p.2) := by
  have hne : (Finset.univ : Finset (Fin m × Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨⟨0, hm⟩, ⟨0, hn⟩⟩⟩
  let M : ℝ := Finset.inf' Finset.univ hne (fun p : Fin m × Fin n => a p.1 p.2)
  have hset :
      {v | ∃ (row : Fin 1 ↪ Fin m) (col : Fin 1 ↪ Fin n), v = ∑ i, a (row i) (col i)} =
        Set.range (fun p : Fin m × Fin n => a p.1 p.2) := by
    ext v
    constructor
    · rintro ⟨row, col, rfl⟩
      exact ⟨(row 0, col 0), by simp⟩
    · rintro ⟨⟨i, j⟩, rfl⟩
      refine ⟨⟨fun _ => i, fun x y _ => Subsingleton.elim x y⟩,
        ⟨fun _ => j, fun x y _ => Subsingleton.elim x y⟩, ?_⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rfl
  rw [minCost, hset]
  apply le_antisymm
  · obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf' hne (fun p : Fin m × Fin n => a p.1 p.2)
    refine csInf_le ?_ ⟨p, hp.symm⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact Finset.inf'_le _ (Finset.mem_univ q)
  · refine le_csInf ⟨a ⟨0, hm⟩ ⟨0, hn⟩, ⟨(⟨0, hm⟩, ⟨0, hn⟩), rfl⟩⟩ ?_
    rintro _ ⟨q, rfl⟩
    exact Finset.inf'_le _ (Finset.mem_univ q)

lemma integral_cone_k1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p₀ : ι) {z : ℂ} (hz : z.re < (Fintype.card ι : ℝ)) :
    (∫ f : ι → ℝ in {f | 0 < f p₀ ∧ ∀ q : ι, q ≠ p₀ → f p₀ < f q},
      Complex.exp (z * (f p₀ : ℂ) - ((∑ p : ι, f p : ℝ) : ℂ))) =
      1 / ((Fintype.card ι : ℂ) - z) := by
  let split : (ι → ℝ) → ℝ × ({q : ι // q ≠ p₀} → ℝ) :=
    fun f => (f p₀, fun q => f q.1)
  have hmp : MeasurePreserving split volume (volume.prod volume) :=
    measurePreserving_piSplit (ι := ι) p₀
  have hemb : MeasurableEmbedding split :=
    measurableEmbedding_piSplit (ι := ι) p₀
  have hset :
      {f : ι → ℝ | 0 < f p₀ ∧ ∀ q : ι, q ≠ p₀ → f p₀ < f q} =
        split ⁻¹' {tu : ℝ × ({q : ι // q ≠ p₀} → ℝ) | 0 < tu.1 ∧ ∀ q, tu.1 < tu.2 q} := by
    ext f
    simp only [split, Set.mem_preimage, Set.mem_ofPred_eq, Subtype.forall]
  have hmeas_img :
      MeasurableSet {tu : ℝ × ({q : ι // q ≠ p₀} → ℝ) | 0 < tu.1 ∧ ∀ q, tu.1 < tu.2 q} := by
    refine MeasurableSet.inter (measurableSet_lt measurable_const measurable_fst) ?_
    have hInter : ({tu : ℝ × ({q : ι // q ≠ p₀} → ℝ) | ∀ q, tu.1 < tu.2 q} :
        Set (ℝ × ({q : ι // q ≠ p₀} → ℝ))) =
        ⋂ q : {q : ι // q ≠ p₀}, {tu | tu.1 < tu.2 q} := by
      ext tu; simp
    change MeasurableSet {tu : ℝ × ({q : ι // q ≠ p₀} → ℝ) | ∀ q, tu.1 < tu.2 q}
    rw [hInter]
    exact MeasurableSet.iInter (fun q =>
      measurableSet_lt measurable_fst ((measurable_pi_apply q).comp measurable_snd))
  have hfun : ∀ f : ι → ℝ,
      Complex.exp (z * (f p₀ : ℂ) - ((∑ p : ι, f p : ℝ) : ℂ)) =
        Complex.exp ((z - 1) * ((split f).1 : ℂ)) *
          ∏ q : {q : ι // q ≠ p₀}, Complex.exp (-(((split f).2 q : ℝ) : ℂ)) := by
    intro f
    have hsum : (∑ p : ι, f p) = f p₀ + ∑ q : {q : ι // q ≠ p₀}, f q.1 :=
      Fintype.sum_eq_add_sum_subtype_ne f p₀
    simp only [split]
    rw [← Complex.exp_sum, ← Complex.exp_add, hsum]
    congr 1
    push_cast
    simp only [Finset.sum_neg_distrib]
    ring
  simp_rw [hfun]
  rw [hset]
  have htr := hmp.setIntegral_preimage_emb hemb
    (fun tu : ℝ × ({q : ι // q ≠ p₀} → ℝ) =>
      Complex.exp ((z - 1) * (tu.1 : ℂ)) * ∏ q : {q : ι // q ≠ p₀}, Complex.exp (-(tu.2 q : ℂ)))
    {tu : ℝ × ({q : ι // q ≠ p₀} → ℝ) | 0 < tu.1 ∧ ∀ q, tu.1 < tu.2 q}
  rw [htr]
  have hrew :
      (∫ tu : ℝ × ({q : ι // q ≠ p₀} → ℝ) in
          {tu : ℝ × ({q : ι // q ≠ p₀} → ℝ) | 0 < tu.1 ∧ ∀ q, tu.1 < tu.2 q},
        Complex.exp ((z - 1) * (tu.1 : ℂ)) * ∏ q, Complex.exp (-(tu.2 q : ℂ))
        ∂(volume.prod volume)) =
      ∫ tu : ℝ × ({q : ι // q ≠ p₀} → ℝ),
        (Set.Ioi (0 : ℝ)).indicator (fun t => Complex.exp ((z - 1) * (t : ℂ))) tu.1 *
          (Set.univ.pi (fun _ : {q : ι // q ≠ p₀} => Set.Ioi tu.1)).indicator
            (fun u => ∏ q, Complex.exp (-(u q : ℂ))) tu.2
        ∂(volume.prod volume) := by
    rw [← integral_indicator hmeas_img]
    congr 1 with ⟨t, u⟩
    dsimp only
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · by_cases hu : u ∈ Set.univ.pi (fun _ : {q : ι // q ≠ p₀} => Set.Ioi t)
      · have htu : (t, u) ∈ {tu : ℝ × ({q : ι // q ≠ p₀} → ℝ) | 0 < tu.1 ∧ ∀ q, tu.1 < tu.2 q} :=
          ⟨ht, fun q => hu q (Set.mem_univ q)⟩
        rw [Set.indicator_of_mem htu, Set.indicator_of_mem ht, Set.indicator_of_mem hu]
      · have htu : (t, u) ∉ {tu : ℝ × ({q : ι // q ≠ p₀} → ℝ) | 0 < tu.1 ∧ ∀ q, tu.1 < tu.2 q} := by
          intro h; exact hu (fun q _ => h.2 q)
        rw [Set.indicator_of_notMem htu, Set.indicator_of_notMem hu, mul_zero]
    · have htu : (t, u) ∉ {tu : ℝ × ({q : ι // q ≠ p₀} → ℝ) | 0 < tu.1 ∧ ∀ q, tu.1 < tu.2 q} := by
        intro h; exact ht h.1
      rw [Set.indicator_of_notMem htu, Set.indicator_of_notMem ht, zero_mul]
  rw [hrew]
  have hint_all :
      Integrable (fun tu : ℝ × ({q : ι // q ≠ p₀} → ℝ) =>
        (Set.Ioi (0 : ℝ)).indicator (fun t => Complex.exp ((z - 1) * (t : ℂ))) tu.1 *
          (Set.univ.pi (fun _ : {q : ι // q ≠ p₀} => Set.Ioi tu.1)).indicator
            (fun u => ∏ q, Complex.exp (-(u q : ℂ))) tu.2) (volume.prod volume) := by
    rw [integrable_prod_iff]
    · constructor
      · refine ae_of_all _ (fun t => ?_)
        by_cases ht : t ∈ Set.Ioi (0 : ℝ)
        · simp only [Set.indicator_of_mem ht]
          refine Integrable.const_mul ?_ _
          rw [integrable_indicator_iff (MeasurableSet.univ_pi (fun _ => measurableSet_Ioi))]
          have hpi :
              IntegrableOn (fun u : {q : ι // q ≠ p₀} → ℝ => ∏ q, Complex.exp (-(u q : ℂ)))
                (Set.univ.pi (fun _ => Set.Ioi t)) volume := by
            rw [IntegrableOn]
            change Integrable (fun u : {q : ι // q ≠ p₀} → ℝ => ∏ q, Complex.exp (-(u q : ℂ)))
              ((Measure.pi (fun _ : {q : ι // q ≠ p₀} => (volume : Measure ℝ))).restrict
                (Set.univ.pi (fun _ => Set.Ioi t)))
            rw [Measure.restrict_pi_pi]
            have h1 : ∀ q : {q : ι // q ≠ p₀},
                Integrable (fun x : ℝ => Complex.exp (-(x : ℂ))) (volume.restrict (Set.Ioi t)) := by
              intro _
              have h := integrableOn_exp_mul_complex_Ioi (a := (-1 : ℂ)) (by simp) t
              rw [IntegrableOn] at h
              simpa [neg_one_mul] using h
            exact Integrable.fintype_prod h1
          exact hpi
        · simp only [Set.indicator_of_notMem ht, zero_mul]
          exact integrable_zero _ _ _
      · have hnorm_inner : ∀ t : ℝ,
            (∫ u : {q : ι // q ≠ p₀} → ℝ,
              ‖(Set.Ioi (0 : ℝ)).indicator (fun t => Complex.exp ((z - 1) * (t : ℂ))) t *
                (Set.univ.pi (fun _ : {q : ι // q ≠ p₀} => Set.Ioi t)).indicator
                  (fun u => ∏ q, Complex.exp (-(u q : ℂ))) u‖) =
            (Set.Ioi (0 : ℝ)).indicator
              (fun t => Real.exp ((z.re - (Fintype.card ι : ℝ)) * t)) t := by
          intro t
          by_cases ht : t ∈ Set.Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
            simp_rw [norm_mul, integral_const_mul, norm_indicator_eq_indicator_norm,
              integral_indicator (MeasurableSet.univ_pi (fun _ => measurableSet_Ioi))]
            have hprod_norm : ∀ u : {q : ι // q ≠ p₀} → ℝ,
                ‖∏ q, Complex.exp (-(u q : ℂ))‖ = ∏ q, Real.exp (-u q) := by
              intro u
              rw [norm_prod]
              congr 1 with q
              rw [Complex.norm_exp]
              simp
            simp_rw [hprod_norm]
            have hpi_int :
                (∫ u : {q : ι // q ≠ p₀} → ℝ in Set.univ.pi (fun _ => Set.Ioi t),
                  ∏ q, Real.exp (-u q)) =
                ∏ q : {q : ι // q ≠ p₀}, ∫ x in Set.Ioi t, Real.exp (-x) := by
              change ∫ u : {q : ι // q ≠ p₀} → ℝ, ∏ q, Real.exp (-u q)
                ∂((Measure.pi (fun _ : {q : ι // q ≠ p₀} => (volume : Measure ℝ))).restrict
                  (Set.univ.pi (fun _ => Set.Ioi t))) = _
              rw [Measure.restrict_pi_pi]
              exact integral_fintype_prod_eq_prod (fun (_ : {q : ι // q ≠ p₀}) (x : ℝ) => Real.exp (-x))
            rw [hpi_int]
            have heach : (∫ x in Set.Ioi t, Real.exp (-x)) = Real.exp (-t) := by
              have h := integral_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) t
              have hfun : (fun x : ℝ => Real.exp (-x)) = (fun x : ℝ => Real.exp ((-1 : ℝ) * x)) := by
                ext x; ring_nf
              rw [hfun, h]
              ring_nf
            have hcard : Fintype.card {q : ι // q ≠ p₀} = Fintype.card ι - 1 := by
              rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun q =>
                    show q ≠ p₀ ↔ ¬ q = p₀ from Iff.rfl)),
                Fintype.card_subtype_compl, Fintype.card_subtype_eq]
            rw [Finset.prod_const, Finset.card_univ, hcard, heach]
            rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
            congr 1
            have hcard_ge : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨p₀⟩
            have hsub : ((Fintype.card ι - 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 1 := by
              simpa using Nat.cast_sub (R := ℝ) hcard_ge
            simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
              Complex.sub_im, Complex.one_im, Complex.ofReal_im, mul_zero, sub_zero]
            rw [hsub]
            ring
          · simp [Set.indicator_of_notMem ht]
        simp_rw [hnorm_inner]
        rw [integrable_indicator_iff measurableSet_Ioi]
        have hre : z.re - (Fintype.card ι : ℝ) < 0 := sub_neg.mpr hz
        have hc := integrableOn_exp_mul_complex_Ioi (a := ((z.re - (Fintype.card ι : ℝ) : ℝ) : ℂ))
          (by simpa using hre) 0
        have hc' := hc.norm
        refine hc'.congr ?_
        filter_upwards with t
        rw [Complex.norm_exp]
        simp
    · refine AEMeasurable.aestronglyMeasurable ?_
      have h1 : Measurable (fun tu : ℝ × ({q : ι // q ≠ p₀} → ℝ) =>
          (Set.Ioi (0 : ℝ)).indicator (fun t => Complex.exp ((z - 1) * (t : ℂ))) tu.1) :=
        (Measurable.indicator (by fun_prop) measurableSet_Ioi).comp measurable_fst
      have h2 : Measurable (fun tu : ℝ × ({q : ι // q ≠ p₀} → ℝ) =>
          (Set.univ.pi (fun _ : {q : ι // q ≠ p₀} => Set.Ioi tu.1)).indicator
            (fun u => ∏ q, Complex.exp (-(u q : ℂ))) tu.2) := by
        have heq : (fun tu : ℝ × ({q : ι // q ≠ p₀} → ℝ) =>
            (Set.univ.pi (fun _ : {q : ι // q ≠ p₀} => Set.Ioi tu.1)).indicator
              (fun u => ∏ q, Complex.exp (-(u q : ℂ))) tu.2) =
          {tu : ℝ × ({q : ι // q ≠ p₀} → ℝ) | ∀ q, tu.1 < tu.2 q}.indicator
            (fun tu => ∏ q, Complex.exp (-(tu.2 q : ℂ))) := by
          ext ⟨t, u⟩
          by_cases hu : u ∈ Set.univ.pi (fun _ : {q : ι // q ≠ p₀} => Set.Ioi t)
          · have htu : (t, u) ∈ {tu : ℝ × ({q : ι // q ≠ p₀} → ℝ) | ∀ q, tu.1 < tu.2 q} :=
              fun q => hu q (Set.mem_univ q)
            rw [Set.indicator_of_mem hu, Set.indicator_of_mem htu]
          · have htu : (t, u) ∉ {tu : ℝ × ({q : ι // q ≠ p₀} → ℝ) | ∀ q, tu.1 < tu.2 q} := by
              intro h; exact hu (fun q _ => h q)
            rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem htu]
        rw [heq]
        refine Measurable.indicator ?_ ?_
        · exact Finset.measurable_prod _ (fun q _ =>
            Complex.measurable_exp.comp (measurable_neg.comp
              (Complex.measurable_ofReal.comp ((measurable_pi_apply q).comp measurable_snd))))
        · have hInter : ({tu : ℝ × ({q : ι // q ≠ p₀} → ℝ) | ∀ q, tu.1 < tu.2 q} :
              Set (ℝ × ({q : ι // q ≠ p₀} → ℝ))) =
              ⋂ q : {q : ι // q ≠ p₀}, {tu | tu.1 < tu.2 q} := by
            ext tu; simp
          change MeasurableSet {tu : ℝ × ({q : ι // q ≠ p₀} → ℝ) | ∀ q, tu.1 < tu.2 q}
          rw [hInter]
          exact MeasurableSet.iInter (fun q =>
            measurableSet_lt measurable_fst ((measurable_pi_apply q).comp measurable_snd))
      exact (h1.mul h2).aemeasurable
  rw [integral_prod _ hint_all]
  have houter : ∀ t : ℝ,
      (∫ u : {q : ι // q ≠ p₀} → ℝ,
        (Set.Ioi (0 : ℝ)).indicator (fun t => Complex.exp ((z - 1) * (t : ℂ))) t *
          (Set.univ.pi (fun _ : {q : ι // q ≠ p₀} => Set.Ioi t)).indicator
            (fun u => ∏ q, Complex.exp (-(u q : ℂ))) u) =
      (Set.Ioi (0 : ℝ)).indicator (fun t => Complex.exp ((z - (Fintype.card ι : ℂ)) * (t : ℂ))) t := by
    intro t
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, integral_const_mul,
        integral_indicator (MeasurableSet.univ_pi (fun _ => measurableSet_Ioi))]
      have hpi_int :
          (∫ u : {q : ι // q ≠ p₀} → ℝ in Set.univ.pi (fun _ => Set.Ioi t),
            ∏ q, Complex.exp (-(u q : ℂ))) =
          ∏ q : {q : ι // q ≠ p₀}, ∫ x in Set.Ioi t, Complex.exp (-(x : ℂ)) := by
        change ∫ u : {q : ι // q ≠ p₀} → ℝ, ∏ q, Complex.exp (-(u q : ℂ))
          ∂((Measure.pi (fun _ : {q : ι // q ≠ p₀} => (volume : Measure ℝ))).restrict
            (Set.univ.pi (fun _ => Set.Ioi t))) = _
        rw [Measure.restrict_pi_pi]
        exact integral_fintype_prod_eq_prod
          (fun (_ : {q : ι // q ≠ p₀}) (x : ℝ) => Complex.exp (-(x : ℂ)))
      rw [hpi_int]
      have heach : (∫ x in Set.Ioi t, Complex.exp (-(x : ℂ))) = Complex.exp (-(t : ℂ)) := by
        have h := integral_exp_mul_complex_Ioi (a := (-1 : ℂ)) (by simp) t
        have hfun : (fun x : ℝ => Complex.exp (-(x : ℂ))) =
            (fun x : ℝ => Complex.exp ((-1 : ℂ) * (x : ℂ))) := by
          ext x; ring_nf
        rw [hfun, h]
        ring_nf
      have hcard : Fintype.card {q : ι // q ≠ p₀} = Fintype.card ι - 1 := by
        rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun q =>
              show q ≠ p₀ ↔ ¬ q = p₀ from Iff.rfl)),
          Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      rw [Finset.prod_const, Finset.card_univ, hcard, heach]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      have hcard_ge : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨p₀⟩
      have hsub : ((Fintype.card ι - 1 : ℕ) : ℂ) = (Fintype.card ι : ℂ) - 1 := by
        simpa using Nat.cast_sub (R := ℂ) hcard_ge
      rw [hsub]
      ring
    · simp [Set.indicator_of_notMem ht]
  simp_rw [houter]
  rw [integral_indicator measurableSet_Ioi]
  have hre : (z - (Fintype.card ι : ℂ)).re < 0 := by
    simpa [Complex.sub_re, Complex.natCast_re] using sub_neg.mpr hz
  rw [integral_exp_mul_complex_Ioi hre 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hne : (Fintype.card ι : ℂ) - z ≠ 0 := by
    intro h0
    have hre0 := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.natCast_re, Complex.zero_re] at hre0
    linarith
  have hne' : z - (Fintype.card ι : ℂ) ≠ 0 := by
    intro h0; apply hne; linear_combination -h0
  field_simp [hne, hne']
  ring

lemma momentGF_one_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {z : ℂ}
    (hz : z.re < (m : ℝ) * n) :
    momentGF 1 m n z = ((m : ℂ) * n) / (((m : ℂ) * n) - z) := by
  let ι := Fin m × Fin n
  have hne : (Finset.univ : Finset ι).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨⟨0, hm⟩, ⟨0, hn⟩⟩⟩
  have hcard : (Fintype.card ι : ℝ) = (m : ℝ) * n := by
    simp [ι, Fintype.card_prod]
  have hcardC : (Fintype.card ι : ℂ) = (m : ℂ) * n := by
    simp [ι, Fintype.card_prod]
  have hmp := measurePreserving_uncurry m n
  have hemb : MeasurableEmbedding (Function.uncurry : Costs m n → (ι → ℝ)) :=
    (MeasurableEquiv.curry (Fin m) (Fin n) ℝ).symm.measurableEmbedding
  have hset_eq :
      {a : Costs m n | ∀ i j, 0 ≤ a i j} =
        (Function.uncurry : Costs m n → (ι → ℝ)) ⁻¹' {f : ι → ℝ | ∀ p : ι, 0 ≤ f p} := by
    ext a
    exact ⟨fun h p => h p.1 p.2, fun h i j => h (i, j)⟩
  have hfun_eq : ∀ a : Costs m n,
      Complex.exp (z * (minCost 1 a : ℂ) - ((∑ i, ∑ j, a i j : ℝ) : ℂ)) =
        Complex.exp (z * (((Finset.inf' Finset.univ hne (Function.uncurry a) : ℝ)) : ℂ) -
          ((∑ p : ι, Function.uncurry a p : ℝ) : ℂ)) := by
    intro a
    rw [minCost_one_eq_inf' hm hn a, Fintype.sum_prod_type]
    rfl
  rw [momentGF]
  simp_rw [hfun_eq]
  rw [hset_eq]
  have htr := hmp.setIntegral_preimage_emb hemb
    (fun f : ι → ℝ => Complex.exp (z * (((Finset.inf' Finset.univ hne f : ℝ)) : ℂ) -
      ((∑ p : ι, f p : ℝ) : ℂ)))
    {f : ι → ℝ | ∀ p : ι, 0 ≤ f p}
  rw [htr]
  let S : ι → Set (ι → ℝ) := fun p₀ => {f : ι → ℝ | 0 < f p₀ ∧ ∀ q : ι, q ≠ p₀ → f p₀ < f q}
  have hS_meas : ∀ p₀ : ι, MeasurableSet (S p₀) := by
    intro p₀
    refine MeasurableSet.inter (measurableSet_lt measurable_const (measurable_pi_apply p₀)) ?_
    have hInter : ({f : ι → ℝ | ∀ q : ι, q ≠ p₀ → f p₀ < f q} : Set (ι → ℝ)) =
        ⋂ q : {q : ι // q ≠ p₀}, {f : ι → ℝ | f p₀ < f q.1} := by
      ext f; simp [Subtype.forall]
    change MeasurableSet {f : ι → ℝ | ∀ q : ι, q ≠ p₀ → f p₀ < f q}
    rw [hInter]
    exact MeasurableSet.iInter (fun q =>
      measurableSet_lt (measurable_pi_apply p₀) (measurable_pi_apply q.1))
  have hS_disj : Pairwise (fun p₁ p₂ => Disjoint (S p₁) (S p₂)) := by
    intro p₁ p₂ hne12
    rw [Set.disjoint_left]
    intro f hf₁ hf₂
    have h1 := hf₁.2 p₂ hne12.symm
    have h2 := hf₂.2 p₁ hne12
    linarith
  have hS_sub : (⋃ p₀ ∈ (Finset.univ : Finset ι), S p₀) ⊆ {f : ι → ℝ | ∀ p : ι, 0 ≤ f p} := by
    rintro f hf p
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hf
    rcases hf with ⟨p₀, hp₀_pos, hp₀_min⟩
    by_cases hp : p = p₀
    · subst hp; exact hp₀_pos.le
    · exact (hp₀_pos.trans (hp₀_min p hp)).le
  have hae : ({f : ι → ℝ | ∀ p : ι, 0 ≤ f p} : Set (ι → ℝ)) =ᵐ[volume]
      ⋃ p₀ ∈ (Finset.univ : Finset ι), S p₀ := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨?_, by rw [Set.sdiff_eq_empty.mpr hS_sub, measure_empty]⟩
    have hnull_sub :
        ({f : ι → ℝ | ∀ p : ι, 0 ≤ f p} \ ⋃ p₀ ∈ (Finset.univ : Finset ι), S p₀) ⊆
          (⋃ p : ι, {f : ι → ℝ | f p = 0}) ∪
            ⋃ p : ι, ⋃ q : {q : ι // p ≠ q}, {f : ι → ℝ | f p = f q.1} := by
      rintro f ⟨hf_nonneg, hf_notU⟩
      obtain ⟨p₀, _, hp₀_eq⟩ := Finset.exists_mem_eq_inf' hne f
      by_cases hp₀0 : f p₀ = 0
      · left; exact Set.mem_iUnion.mpr ⟨p₀, hp₀0⟩
      · right
        have hp₀_pos : 0 < f p₀ := lt_of_le_of_ne (hf_nonneg p₀) (Ne.symm hp₀0)
        have hnotS : f ∉ S p₀ := fun h => hf_notU (Set.mem_biUnion (Finset.mem_univ p₀) h)
        simp only [S, Set.mem_ofPred_eq, not_and, not_forall, not_lt] at hnotS
        rcases hnotS hp₀_pos with ⟨q, hqp, hle⟩
        have hge : f p₀ ≤ f q := by
          rw [← hp₀_eq]
          exact Finset.inf'_le f (Finset.mem_univ q)
        exact Set.mem_iUnion.mpr ⟨p₀, Set.mem_iUnion.mpr ⟨⟨q, hqp.symm⟩, le_antisymm hge hle⟩⟩
    refine measure_mono_null hnull_sub ?_
    refine measure_union_null ?_ ?_
    · exact measure_iUnion_null (fun p => volume_pi_eq_zero_of_coord_eq_const p 0)
    · exact measure_iUnion_null (fun p => measure_iUnion_null (fun q =>
        volume_pi_eq_zero_of_two_coords_eq q.2))
  rw [setIntegral_congr_set hae]
  have hS_int : ∀ p₀ : ι,
      IntegrableOn
        (fun f : ι → ℝ => Complex.exp (z * (((Finset.inf' Finset.univ hne f : ℝ)) : ℂ) - ((∑ p : ι, f p : ℝ) : ℂ)))
        (S p₀) volume := by
    intro p₀
    have hcongr : Set.EqOn
        (fun f : ι → ℝ => Complex.exp (z * (((Finset.inf' Finset.univ hne f : ℝ)) : ℂ) - ((∑ p : ι, f p : ℝ) : ℂ)))
        (fun f : ι → ℝ => Complex.exp (z * (f p₀ : ℂ) - ((∑ p : ι, f p : ℝ) : ℂ)))
        (S p₀) := by
      intro f hf
      have hinf : Finset.inf' Finset.univ hne f = f p₀ := by
        apply le_antisymm
        · exact Finset.inf'_le f (Finset.mem_univ p₀)
        · rw [Finset.le_inf'_iff]
          intro q _
          by_cases hq : q = p₀
          · subst hq; exact le_rfl
          · exact (hf.2 q hq).le
      dsimp only
      rw [hinf]
    rw [integrableOn_congr_fun hcongr (hS_meas p₀)]
    have hcone_ne : (∫ f : ι → ℝ in S p₀,
        Complex.exp (z * (f p₀ : ℂ) - ((∑ p : ι, f p : ℝ) : ℂ))) ≠ 0 := by
      rw [integral_cone_k1 p₀ (by rwa [hcard])]
      exact one_div_ne_zero (by
        rw [hcardC]
        intro h0
        have hre0 := congrArg Complex.re h0
        simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
          mul_zero, sub_zero, Complex.zero_re] at hre0
        linarith)
    by_contra hnot
    exact hcone_ne (integral_undef hnot)
  rw [integral_biUnion_finset Finset.univ (fun p₀ _ => hS_meas p₀)
    (fun p₁ _ p₂ _ h => hS_disj h) (fun p₀ _ => hS_int p₀)]
  have heach : ∀ p₀ : ι,
      (∫ f : ι → ℝ in S p₀,
        Complex.exp (z * (((Finset.inf' Finset.univ hne f : ℝ)) : ℂ) - ((∑ p : ι, f p : ℝ) : ℂ))) =
        1 / (((m : ℂ) * n) - z) := by
    intro p₀
    have hcongr : Set.EqOn
        (fun f : ι → ℝ => Complex.exp (z * (((Finset.inf' Finset.univ hne f : ℝ)) : ℂ) - ((∑ p : ι, f p : ℝ) : ℂ)))
        (fun f : ι → ℝ => Complex.exp (z * (f p₀ : ℂ) - ((∑ p : ι, f p : ℝ) : ℂ)))
        (S p₀) := by
      intro f hf
      have hinf : Finset.inf' Finset.univ hne f = f p₀ := by
        apply le_antisymm
        · exact Finset.inf'_le f (Finset.mem_univ p₀)
        · rw [Finset.le_inf'_iff]
          intro q _
          by_cases hq : q = p₀
          · subst hq; exact le_rfl
          · exact (hf.2 q hq).le
      dsimp only
      rw [hinf]
    rw [setIntegral_congr_fun (hS_meas p₀) hcongr, integral_cone_k1 p₀ (by rwa [hcard]), hcardC]
  simp_rw [heach]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardC]
  ring

lemma momentGF_one_ne_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {z : ℂ}
    (hz : ‖z‖ < ((m : ℝ) * n) / 1) : momentGF 1 m n z ≠ 0 := by
  have hz' : ‖z‖ < (m : ℝ) * n := by simpa using hz
  have hre : z.re < (m : ℝ) * n := lt_of_le_of_lt (Complex.re_le_norm z) hz'
  rw [momentGF_one_eq (by omega) (by omega) hre]
  have hmn : ((m : ℂ) * n) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  have hden : ((m : ℂ) * n) - z ≠ 0 := by
    intro h0
    have hre0 := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      mul_zero, sub_zero, Complex.zero_re] at hre0
    linarith
  exact div_ne_zero hmn hden

lemma case_k2 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {z : ℂ}
    (hz : ‖z‖ < ((m : ℝ) * n) / 2) (h1 : H1) :
    momentGF 2 m n z ≠ 0 := by
  rcases h1 2 m n (by norm_num) hm hn z hz with ⟨L, h00, hoff, hdiag, hval⟩
  rw [← hval]
  have hn1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
  have hm1 : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
  have hn21 : n - 2 + 1 = n - 1 := by omega
  have hn22 : n - 2 + 2 = n := by omega
  have e10 : ((m : ℂ) * ((n : ℂ) - 1) - z) * L 1 0 = (n : ℂ) - 1 := by
    have h := hoff 1 (by norm_num) (by norm_num) 0 (by norm_num)
    simpa [h00, hn21, hn1] using h
  have e11 : ((n : ℂ) - 1) * L 1 1 = z * L 1 0 + ((n : ℂ) - 1) := by
    have h := hdiag 1 (by norm_num) (by norm_num)
    simpa [h00, hn21, hn1] using h
  have e20 : ((m : ℂ) * (n : ℂ) - 2 * z) * L 2 0 = (n : ℂ) * L 1 0 := by
    have h := hoff 2 (by norm_num) (by norm_num) 0 (by norm_num)
    simpa [hn22] using h
  have e21 : (((m : ℂ) - 1) * (n : ℂ) - z) * L 2 1 =
      (n : ℂ) * L 1 1 + (2 * ((m : ℂ) - 1) * z * L 2 0 + ((m : ℂ) - 1) * (n : ℂ) * L 1 0) := by
    have h := hoff 2 (by norm_num) (by norm_num) 1 (by norm_num)
    simpa [hn22, hm1] using h
  have e22 : (n : ℂ) * L 2 2 = z * L 2 1 + (n : ℂ) * L 1 1 := by
    have h := hdiag 2 (by norm_num) (by norm_num)
    simpa [hn22] using h
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_ne : (m : ℂ) - 1 ≠ 0 := by rw [← hm1]; exact Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℂ) - 1 ≠ 0 := by rw [← hn1]; exact Nat.cast_ne_zero.mpr (by omega)
  let d10 : ℂ := (m : ℂ) * ((n : ℂ) - 1) - z
  let d20 : ℂ := (m : ℂ) * (n : ℂ) - 2 * z
  let d21 : ℂ := ((m : ℂ) - 1) * (n : ℂ) - z
  have h11 : d10 * L 1 1 = (m : ℂ) * ((n : ℂ) - 1) := by
    apply mul_left_cancel₀ hn1_ne
    linear_combination d10 * e11 + z * e10
  have h20 : d10 * d20 * L 2 0 = (n : ℂ) * ((n : ℂ) - 1) := by
    linear_combination d10 * e20 + (n : ℂ) * e10
  have h21 : d10 * d20 * d21 * L 2 1 =
      (n : ℂ) * d20 * ((m : ℂ) * ((n : ℂ) - 1)) +
        2 * ((m : ℂ) - 1) * z * ((n : ℂ) * ((n : ℂ) - 1)) +
        ((m : ℂ) - 1) * (n : ℂ) * d20 * ((n : ℂ) - 1) := by
    linear_combination d10 * d20 * e21 + (n : ℂ) * d20 * h11 +
      2 * ((m : ℂ) - 1) * z * h20 + ((m : ℂ) - 1) * (n : ℂ) * d20 * e10
  have h22_id : d10 * d20 * d21 * L 2 2 =
      (m : ℂ) * ((m : ℂ) - 1) * (n : ℂ) * ((n : ℂ) - 1) * ((m : ℂ) * (n : ℂ) - z) := by
    apply mul_left_cancel₀ hn_ne
    have hstep : (n : ℂ) * (d10 * d20 * d21 * L 2 2) =
        z * (d10 * d20 * d21 * L 2 1) + (n : ℂ) * d20 * d21 * (d10 * L 1 1) := by
      linear_combination d10 * d20 * d21 * e22
    rw [hstep, h21, h11]
    simp only [d20, d21]
    ring
  have hmnz_ne : (m : ℂ) * (n : ℂ) - z ≠ 0 := by
    intro h0
    have heq : ((m : ℂ) * (n : ℂ)) = z := sub_eq_zero.mp h0
    have hnorm := congrArg norm heq
    rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast] at hnorm
    have hmn_pos : (0 : ℝ) < (m : ℝ) * n := by positivity
    linarith
  intro hL0
  rw [hL0, mul_zero] at h22_id
  have hrhs_ne : (m : ℂ) * ((m : ℂ) - 1) * (n : ℂ) * ((n : ℂ) - 1) * ((m : ℂ) * (n : ℂ) - z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hm_ne hm1_ne) hn_ne) hn1_ne) hmnz_ne
  exact hrhs_ne h22_id.symm

lemma case_k3 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) {z : ℂ}
    (hz : ‖z‖ < ((m : ℝ) * n) / 3) (h1 : H1) :
    momentGF 3 m n z ≠ 0 := by
  rcases h1 3 m n (by norm_num) hm hn z hz with ⟨L, h00, hoff, hdiag, hval⟩
  rw [← hval]
  have hm1 : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
  have hm2 : ((m - 2 : ℕ) : ℂ) = (m : ℂ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ m)]; simp
  have hn1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
  have hn2 : ((n - 2 : ℕ) : ℂ) = (n : ℂ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]; simp
  have hn31 : n - 3 + 1 = n - 2 := by omega
  have hn32 : n - 3 + 2 = n - 1 := by omega
  have hn33 : n - 3 + 3 = n := by omega
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_ne : (m : ℂ) - 1 ≠ 0 := by rw [← hm1]; exact Nat.cast_ne_zero.mpr (by omega)
  have hm2_ne : (m : ℂ) - 2 ≠ 0 := by rw [← hm2]; exact Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℂ) - 1 ≠ 0 := by rw [← hn1]; exact Nat.cast_ne_zero.mpr (by omega)
  have hn2_ne : (n : ℂ) - 2 ≠ 0 := by rw [← hn2]; exact Nat.cast_ne_zero.mpr (by omega)
  let d10 : ℂ := (m : ℂ) * ((n : ℂ) - 2) - z
  let d20 : ℂ := (m : ℂ) * ((n : ℂ) - 1) - 2 * z
  let d21 : ℂ := ((m : ℂ) - 1) * ((n : ℂ) - 1) - z
  let d30 : ℂ := (m : ℂ) * (n : ℂ) - 3 * z
  let d31 : ℂ := ((m : ℂ) - 1) * (n : ℂ) - 2 * z
  let d32 : ℂ := ((m : ℂ) - 2) * (n : ℂ) - z
  have e10 : d10 * L 1 0 = (n : ℂ) - 2 := by
    have h := hoff 1 (by norm_num) (by norm_num) 0 (by norm_num)
    simpa [d10, h00, hn31, hn2] using h
  have e11 : ((n : ℂ) - 2) * L 1 1 = z * L 1 0 + ((n : ℂ) - 2) := by
    have h := hdiag 1 (by norm_num) (by norm_num)
    simpa [h00, hn31, hn2] using h
  have e20 : d20 * L 2 0 = ((n : ℂ) - 1) * L 1 0 := by
    have h := hoff 2 (by norm_num) (by norm_num) 0 (by norm_num)
    simpa [d20, hn32, hn1] using h
  have e21 : d21 * L 2 1 =
      ((n : ℂ) - 1) * L 1 1 + (2 * ((m : ℂ) - 1) * z * L 2 0 + ((m : ℂ) - 1) * ((n : ℂ) - 1) * L 1 0) := by
    have h := hoff 2 (by norm_num) (by norm_num) 1 (by norm_num)
    simpa [d21, hn32, hn1, hm1] using h
  have e22 : ((n : ℂ) - 1) * L 2 2 = z * L 2 1 + ((n : ℂ) - 1) * L 1 1 := by
    have h := hdiag 2 (by norm_num) (by norm_num)
    simpa [hn32, hn1] using h
  have e30 : d30 * L 3 0 = (n : ℂ) * L 2 0 := by
    have h := hoff 3 (by norm_num) (by norm_num) 0 (by norm_num)
    simpa [d30, hn33] using h
  have e31 : d31 * L 3 1 =
      (n : ℂ) * L 2 1 + (3 * ((m : ℂ) - 1) * z * L 3 0 + ((m : ℂ) - 1) * (n : ℂ) * L 2 0) := by
    have h := hoff 3 (by norm_num) (by norm_num) 1 (by norm_num)
    simpa [d31, hn33, hm1] using h
  have e32 : d32 * L 3 2 =
      (n : ℂ) * L 2 2 + (2 * ((m : ℂ) - 2) * z * L 3 1 + ((m : ℂ) - 2) * (n : ℂ) * L 2 1) := by
    have h := hoff 3 (by norm_num) (by norm_num) 2 (by norm_num)
    simpa [d32, hn33, hm2] using h
  have e33 : (n : ℂ) * L 3 3 = z * L 3 2 + (n : ℂ) * L 2 2 := by
    have h := hdiag 3 (by norm_num) (by norm_num)
    simpa [hn33] using h
  -- Step-by-step division-free elimination:
  have h11 : d10 * L 1 1 = (m : ℂ) * ((n : ℂ) - 2) := by
    apply mul_left_cancel₀ hn2_ne
    linear_combination d10 * e11 + z * e10
  have h20 : d10 * d20 * L 2 0 = ((n : ℂ) - 1) * ((n : ℂ) - 2) := by
    linear_combination d10 * e20 + ((n : ℂ) - 1) * e10
  have h21 : d10 * d20 * d21 * L 2 1 =
      ((n : ℂ) - 1) * ((n : ℂ) - 2) *
        ((m : ℂ) * d20 + 2 * ((m : ℂ) - 1) * z + ((m : ℂ) - 1) * d20) := by
    have hs : d10 * d20 * d21 * L 2 1 =
        ((n : ℂ) - 1) * d20 * (d10 * L 1 1) +
          2 * ((m : ℂ) - 1) * z * (d10 * d20 * L 2 0) +
          ((m : ℂ) - 1) * ((n : ℂ) - 1) * d20 * (d10 * L 1 0) := by
      linear_combination d10 * d20 * e21
    rw [hs, h11, h20, e10]
    ring
  have h22 : d10 * d20 * d21 * L 2 2 =
      (m : ℂ) * ((m : ℂ) - 1) * ((n : ℂ) - 1) * ((n : ℂ) - 2) *
        ((m : ℂ) * ((n : ℂ) - 1) - z) := by
    apply mul_left_cancel₀ hn1_ne
    have hs : ((n : ℂ) - 1) * (d10 * d20 * d21 * L 2 2) =
        z * (d10 * d20 * d21 * L 2 1) + ((n : ℂ) - 1) * d20 * d21 * (d10 * L 1 1) := by
      linear_combination d10 * d20 * d21 * e22
    rw [hs, h21, h11]
    simp only [d20, d21]
    ring
  have h30 : d10 * d20 * d30 * L 3 0 = (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) := by
    have hs : d10 * d20 * d30 * L 3 0 = (n : ℂ) * (d10 * d20 * L 2 0) := by
      linear_combination d10 * d20 * e30
    rw [hs, h20]
    ring
  have h31 : d10 * d20 * d21 * d30 * d31 * L 3 1 =
      (n : ℂ) * d30 * (d10 * d20 * d21 * L 2 1) +
        3 * ((m : ℂ) - 1) * z * d21 * (d10 * d20 * d30 * L 3 0) +
        ((m : ℂ) - 1) * (n : ℂ) * d21 * d30 * (d10 * d20 * L 2 0) := by
    linear_combination d10 * d20 * d21 * d30 * e31
  have h32 : d10 * d20 * d21 * d30 * d31 * d32 * L 3 2 =
      (n : ℂ) * d30 * d31 * (d10 * d20 * d21 * L 2 2) +
        2 * ((m : ℂ) - 2) * z * (d10 * d20 * d21 * d30 * d31 * L 3 1) +
        ((m : ℂ) - 2) * (n : ℂ) * d30 * d31 * (d10 * d20 * d21 * L 2 1) := by
    linear_combination d10 * d20 * d21 * d30 * d31 * e32
  have hpoly : d10 * d20 * d21 * d30 * d31 * d32 * L 3 3 =
      (m : ℂ) * ((m : ℂ) - 1) * ((m : ℂ) - 2) * (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) *
        (((m : ℂ) * (n : ℂ) - 2 * z) * (((m : ℂ) - 1) * (n : ℂ) - z) *
          ((m : ℂ) * ((n : ℂ) - 1) - z) - z ^ 2) := by
    apply mul_left_cancel₀ hn_ne
    have hs : (n : ℂ) * (d10 * d20 * d21 * d30 * d31 * d32 * L 3 3) =
        z * (d10 * d20 * d21 * d30 * d31 * d32 * L 3 2) +
          (n : ℂ) * d30 * d31 * d32 * (d10 * d20 * d21 * L 2 2) := by
      linear_combination d10 * d20 * d21 * d30 * d31 * d32 * e33
    rw [hs, h32, h31, h30, h22, h21, h20]
    simp only [d20, d21, d30, d31, d32]
    ring
  have hmR : (3 : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hnR : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hfac1 : ((m : ℝ) * n) / 3 < ‖(m : ℂ) * (n : ℂ) - 2 * z‖ := by
    have htri := norm_sub_norm_le ((m : ℂ) * (n : ℂ)) (2 * z)
    rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast, norm_mul,
      show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num] at htri
    linarith
  have hfac2 : (n : ℝ) < ‖((m : ℂ) - 1) * (n : ℂ) - z‖ := by
    have htri := norm_sub_norm_le (((m : ℂ) - 1) * (n : ℂ)) z
    have hnorm : ‖((m : ℂ) - 1) * (n : ℂ)‖ = ((m : ℝ) - 1) * n := by
      rw [norm_mul, Complex.norm_natCast, ← hm1, Complex.norm_natCast, Nat.cast_sub (by omega : 1 ≤ m)]
      simp
    rw [hnorm] at htri
    nlinarith
  have hfac3 : (m : ℝ) < ‖(m : ℂ) * ((n : ℂ) - 1) - z‖ := by
    have htri := norm_sub_norm_le ((m : ℂ) * ((n : ℂ) - 1)) z
    have hnorm : ‖(m : ℂ) * ((n : ℂ) - 1)‖ = (m : ℝ) * ((n : ℝ) - 1) := by
      rw [norm_mul, Complex.norm_natCast, ← hn1, Complex.norm_natCast, Nat.cast_sub (by omega : 1 ≤ n)]
      simp
    rw [hnorm] at htri
    nlinarith
  have hPJ_gt : ‖z ^ 2‖ <
      ‖((m : ℂ) * (n : ℂ) - 2 * z) * (((m : ℂ) - 1) * (n : ℂ) - z) *
        ((m : ℂ) * ((n : ℂ) - 1) - z)‖ := by
    rw [norm_mul, norm_mul, norm_pow]
    have hpos1 : (0 : ℝ) < ((m : ℝ) * n) / 3 := by positivity
    have hpos2 : (0 : ℝ) < (n : ℝ) := by positivity
    have hpos3 : (0 : ℝ) < (m : ℝ) := by positivity
    have h12 : (((m : ℝ) * n) / 3) * n <
        ‖(m : ℂ) * (n : ℂ) - 2 * z‖ * ‖((m : ℂ) - 1) * (n : ℂ) - z‖ :=
      mul_lt_mul'' hfac1 hfac2 hpos1.le hpos2.le
    have h123 : ((((m : ℝ) * n) / 3) * n) * m <
        (‖(m : ℂ) * (n : ℂ) - 2 * z‖ * ‖((m : ℂ) - 1) * (n : ℂ) - z‖) *
          ‖(m : ℂ) * ((n : ℂ) - 1) - z‖ :=
      mul_lt_mul'' h12 hfac3 (by positivity) hpos3.le
    have hzsq : ‖z‖ ^ 2 < (((m : ℝ) * n) / 3) ^ 2 :=
      pow_lt_pow_left₀ hz (norm_nonneg z) (by norm_num)
    nlinarith
  have hP3_ne :
      ((m : ℂ) * (n : ℂ) - 2 * z) * (((m : ℂ) - 1) * (n : ℂ) - z) *
        ((m : ℂ) * ((n : ℂ) - 1) - z) - z ^ 2 ≠ 0 := by
    intro h0
    have heq := sub_eq_zero.mp h0
    have hnorm := congrArg norm heq
    linarith
  intro hL0
  rw [hL0, mul_zero] at hpoly
  have hrhs_ne :
      (m : ℂ) * ((m : ℂ) - 1) * ((m : ℂ) - 2) * (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) *
        (((m : ℂ) * (n : ℂ) - 2 * z) * (((m : ℂ) - 1) * (n : ℂ) - z) *
          ((m : ℂ) * ((n : ℂ) - 1) - z) - z ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hm_ne hm1_ne) hm2_ne) hn_ne) hn1_ne) hn2_ne) hP3_ne
  exact hrhs_ne hpoly.symm

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2602_07563.main := by
  intro h1 h2 h3 k m n hk hkm hkn z hz
  by_cases hk1 : k = 1
  · subst hk1
    exact momentGF_one_ne_zero hkm hkn (by simpa using hz)
  · by_cases hk2 : k = 2
    · subst hk2
      exact case_k2 hkm hkn hz h1
    · by_cases hk3 : k = 3
      · subst hk3
        exact case_k3 hkm hkn hz h1
      · by_cases hk4 : k = 4
        · subst hk4
          rcases h1 4 m n (by norm_num) hkm hkn z hz with ⟨L, h00, hoff, hdiag, hval⟩
          rw [← hval]
          exact h2 m n hkm hkn z hz L h00 hoff hdiag
        · have hk5 : 5 ≤ k := by omega
          rcases h1 k m n (by omega) hkm hkn z hz with ⟨L, h00, hoff, hdiag, hval⟩
          rw [← hval]
          exact h3 k m n hk5 hkm hkn z hz L h00 hoff hdiag

end OMA.R_arxiv_2602_07563_R1
