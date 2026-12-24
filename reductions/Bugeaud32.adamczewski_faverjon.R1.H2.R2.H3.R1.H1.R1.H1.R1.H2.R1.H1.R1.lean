import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Reduction Bugeaud32.adamczewski_faverjon.R1.H2.R2.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1 of step Bugeaud32.adamczewski_faverjon.R1.H2.R2.H3.R1.H1.R1.H1.R1.H2.R1.H1
-- Credit: @meishijin10086

/-
# Linearized cross-block Mahler disjointness and simultaneous Kronecker-power linearization (AF Theorem 2.1)

Splits `Bugeaud32.adamczewski_faverjon.R1.H2.R2.H3.R1.H1.R1.H1.R1.H2.R1.H1` (cross-block `ℚ`-linear
disjointness of finite families of integer multivariate polynomials in regular `q`-Mahler systems at
multiplicatively independent rational points `β_i ∈ (0, 1)`, Adamczewski–Faverjon 2017, Theorem 2.1
and Section 5) into:
1. `H1` (linearized cross-block disjointness for polynomial-growth regular `q`-Mahler systems):
   for regular polynomial `q`-Mahler systems `(D_i, M_i)` with natural coefficients of polynomial
   growth at multiplicatively independent points `β_i ∈ (0, 1)` satisfying the asymptotic orbit
   non-vanishing condition, integer linear forms whose block series are `ℚ[X]`-linearly independent
   on `(-1, 1)` and whose block values at `β_i` are `ℚ`-linearly independent have `ℚ`-linearly
   independent cross-block value products.
2. `H2` (simultaneous Kronecker-power Mahler linearization of integral polynomial families):
   for a single regular bounded-coefficient polynomial `q`-Mahler system `(Q, A)` at `β ∈ (0, 1)`,
   any finite family `P : Fin m → MvPolynomial (Fin n) ℤ` can be represented simultaneously on
   `(-1, 1)` as integer linear combinations of a single regular polynomial-growth `q`-Mahler system
   `(D, M)` with natural coefficients.

`main` linearizes each block `i : ι` via `H2`, establishes uniform continuity on compact subintervals
of `(-1, 1)` to prove `(X - C (β i))`-cancellation for linear combinations of polynomial-growth
series, deduces `ℚ[X]`-linear independence of each block's linearized series from `ℚ`-linear
independence of their values at `β i` by strong induction on total polynomial degree, and invokes
`H1`.
-/

namespace OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

open Polynomial Filter
open scoped BigOperators Topology

private lemma aeval_rat_eq_cast_eval (β : ℚ) (P : Polynomial ℚ) :
    Polynomial.aeval (β : ℝ) P = ((Polynomial.eval β P : ℚ) : ℝ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]

private lemma continuous_aeval_rat (P : Polynomial ℚ) :
    Continuous (fun z : ℝ => Polynomial.aeval z P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : (fun z : ℝ => Polynomial.aeval z (p + q)) =
        fun z : ℝ => Polynomial.aeval z p + Polynomial.aeval z q := by
      ext z; simp
    rw [hadd]
    exact Continuous.add hp hq
  | monomial n c =>
    have h1 : (fun z : ℝ => Polynomial.aeval z (Polynomial.monomial n c)) =
        fun z : ℝ => (c : ℝ) * z ^ n := by
      ext z; simp [Polynomial.aeval_monomial]
    rw [h1]
    exact continuous_const.mul (continuous_pow n)

private lemma summable_poly_pow_bound {B d : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Summable (fun l : ℕ => (B : ℝ) * ((l + 1 : ℕ) : ℝ) ^ d * ρ ^ l) := by
  have hbase : Summable (fun m : ℕ => (m : ℝ) ^ d * ρ ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one d (by rw [Real.norm_of_nonneg hρ0.le]; exact hρ1)
  have hshift : Summable (fun l : ℕ => ((l + 1 : ℕ) : ℝ) ^ d * ρ ^ (l + 1)) :=
    (summable_nat_add_iff 1).mpr hbase
  have heq : (fun l : ℕ => (B : ℝ) * ((l + 1 : ℕ) : ℝ) ^ d * ρ ^ l) =
      fun l : ℕ => ((B : ℝ) * ρ⁻¹) * (((l + 1 : ℕ) : ℝ) ^ d * ρ ^ (l + 1)) := by
    ext l; rw [pow_succ]; field_simp [hρ0.ne']
  rw [heq]
  exact hshift.mul_left ((B : ℝ) * ρ⁻¹)

private lemma continuousAt_linearized_series {N B d : ℕ} {a : Fin N → ℕ → ℕ}
    (hbd : ∀ j l, a j l ≤ B * (l + 1) ^ d) {β : ℚ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (lam : Fin N → ℤ) :
    ContinuousAt
      (fun z : ℝ => ∑ j : Fin N, (lam j : ℝ) * (∑' l : ℕ, (a j l : ℝ) * z ^ l)) (β : ℝ) := by
  have hβR0 : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ0
  have hβR1 : (β : ℝ) < 1 := by exact_mod_cast hβ1
  let ρ : ℝ := (1 + (β : ℝ)) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hβ_lt_ρ : (β : ℝ) < ρ := by dsimp [ρ]; linarith
  have hneg_ρ_lt_β : -ρ < (β : ℝ) := by dsimp [ρ]; linarith
  refine tendsto_finsetSum _ fun j _ => continuous_const.continuousAt.mul ?_
  have hcontOn : ContinuousOn (fun z : ℝ => ∑' l : ℕ, (a j l : ℝ) * z ^ l)
      (Set.Icc (-ρ) ρ) := by
    refine continuousOn_tsum (fun l => (continuous_const.mul (continuous_pow l)).continuousOn)
      (summable_poly_pow_bound (B := B) (d := d) hρ0 hρ1) fun l z hz => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
    have hz_abs : |z| ≤ ρ := abs_le.mpr hz
    have h1 : (a j l : ℝ) ≤ (B : ℝ) * ((l + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hbd j l
    have h2 : |z| ^ l ≤ ρ ^ l := pow_le_pow_left₀ (abs_nonneg z) hz_abs l
    calc (a j l : ℝ) * |z| ^ l
        ≤ ((B : ℝ) * ((l + 1 : ℕ) : ℝ) ^ d) * ρ ^ l :=
          mul_le_mul h1 h2 (pow_nonneg (abs_nonneg z) l) (by positivity)
      _ = (B : ℝ) * ((l + 1 : ℕ) : ℝ) ^ d * ρ ^ l := by ring
  exact hcontOn.continuousAt (Icc_mem_nhds hneg_ρ_lt_β hβ_lt_ρ)

private lemma poly_independent_of_val_independent {m N B d : ℕ} {β : ℚ}
    (hβ0 : 0 < β) (hβ1 : β < 1) {a : Fin N → ℕ → ℕ}
    (hbd : ∀ j l, a j l ≤ B * (l + 1) ^ d)
    (lam : Fin m → Fin N → ℤ)
    (hval_li : LinearIndependent ℚ (fun k : Fin m =>
      ∑ j : Fin N, (lam k j : ℝ) * (∑' l : ℕ, (a j l : ℝ) * (β : ℝ) ^ l))) :
    ∀ L : Fin m → Polynomial ℚ,
      (∀ z : ℝ, |z| < 1 →
        ∑ k : Fin m, (Polynomial.aeval z (L k)) *
          (∑ j : Fin N, (lam k j : ℝ) * (∑' l : ℕ, (a j l : ℝ) * z ^ l)) = 0) →
      ∀ k : Fin m, L k = 0 := by
  have hβR0 : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ0
  have hβR1 : (β : ℝ) < 1 := by exact_mod_cast hβ1
  have hβ_abs : |(β : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, hβR1⟩
  let g : Fin m → ℝ → ℝ := fun k z =>
    ∑ j : Fin N, (lam k j : ℝ) * (∑' l : ℕ, (a j l : ℝ) * z ^ l)
  suffices hno : ∀ (μ : ℕ) (L : Fin m → Polynomial ℚ),
      (∑ k : Fin m, (L k).natDegree) = μ →
      (∀ z : ℝ, |z| < 1 → ∑ k : Fin m, (Polynomial.aeval z (L k)) * g k z = 0) →
      ∀ k : Fin m, L k = 0 by
    intro L hL k
    exact hno (∑ i : Fin m, (L i).natDegree) L rfl hL k
  intro μ
  induction' μ using Nat.strong_induction_on with μ ih
  intro L hμ hL
  by_contra hnot
  have hex : ∃ k₀ : Fin m, L k₀ ≠ 0 := by
    by_contra hall
    exact hnot fun k => Classical.not_not.mp fun hk => hall ⟨k, hk⟩
  obtain ⟨k₀, hk₀⟩ := hex
  have hev_all : ∀ k : Fin m, Polynomial.eval β (L k) = 0 := by
    have hsp := hL (β : ℝ) hβ_abs
    have hrat : ∑ k : Fin m, (Polynomial.eval β (L k)) • g k (β : ℝ) = 0 := by
      rw [← hsp]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Rat.smul_def, aeval_rat_eq_cast_eval]
    exact Fintype.linearIndependent_iff.mp hval_li (fun k => Polynomial.eval β (L k)) hrat
  have hdvd : ∀ k : Fin m, (Polynomial.X - Polynomial.C β) ∣ L k :=
    fun k => Polynomial.dvd_iff_isRoot.mpr (hev_all k)
  choose Q hQ using hdvd
  have hQk0 : Q k₀ ≠ 0 := by
    intro h0
    apply hk₀
    rw [hQ k₀, h0, mul_zero]
  have hdeg_le : ∀ k : Fin m, (Q k).natDegree ≤ (L k).natDegree := by
    intro k
    by_cases hQk : Q k = 0
    · simp [hQk]
    · rw [hQ k, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero β) hQk,
        Polynomial.natDegree_X_sub_C]
      omega
  have hdeg_lt0 : (Q k₀).natDegree < (L k₀).natDegree := by
    rw [hQ k₀, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero β) hQk0,
      Polynomial.natDegree_X_sub_C]
    omega
  have hsum_lt : (∑ k : Fin m, (Q k).natDegree) < μ := by
    rw [← hμ]
    exact Finset.sum_lt_sum (fun k _ => hdeg_le k) ⟨k₀, Finset.mem_univ k₀, hdeg_lt0⟩
  have hQ_rel : ∀ z : ℝ, |z| < 1 → ∑ k : Fin m, (Polynomial.aeval z (Q k)) * g k z = 0 := by
    let F : ℝ → ℝ := fun z => ∑ k : Fin m, (Polynomial.aeval z (Q k)) * g k z
    have hF_fac : ∀ z : ℝ, |z| < 1 → (z - (β : ℝ)) * F z = 0 := by
      intro z hz
      rw [← hL z hz]
      dsimp [F]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hQ k, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, mul_assoc]
    have hF_ne : ∀ z : ℝ, |z| < 1 → z ≠ (β : ℝ) → F z = 0 := fun z hz hne =>
      (mul_eq_zero.mp (hF_fac z hz)).resolve_left (sub_ne_zero.mpr hne)
    have hF_cont : ContinuousAt F (β : ℝ) :=
      tendsto_finsetSum _ fun k _ =>
        ((continuous_aeval_rat (Q k)).continuousAt).mul
          (continuousAt_linearized_series hbd hβ0 hβ1 (lam k))
    let zseq : ℕ → ℝ := fun s => (β : ℝ) * (1 - 1 / ((s : ℝ) + 2))
    have hz_prop : ∀ s : ℕ, |zseq s| < 1 ∧ zseq s ≠ (β : ℝ) := by
      intro s
      have hs2 : (0 : ℝ) < (s : ℝ) + 2 := by positivity
      have hdiv_pos : 0 < 1 / ((s : ℝ) + 2) := one_div_pos.mpr hs2
      have hdiv_lt1 : 1 / ((s : ℝ) + 2) < 1 := by rw [div_lt_one hs2]; linarith
      have hzk_pos : 0 < zseq s := mul_pos hβR0 (by linarith)
      have hzk_lt_β : zseq s < (β : ℝ) := by dsimp [zseq]; nlinarith
      exact ⟨by rw [abs_of_pos hzk_pos]; linarith, hzk_lt_β.ne⟩
    have hinv0 : Tendsto (fun s : ℕ => 1 / ((s : ℝ) + 2)) atTop (𝓝 0) :=
      squeeze_zero (fun _ => by positivity)
        (fun s => one_div_le_one_div_of_le (by positivity) (by linarith))
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hz_tend : Tendsto zseq atTop (𝓝 (β : ℝ)) := by
      simpa [zseq] using
        (tendsto_const_nhds (x := (β : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv0)
    have hF_lim1 : Tendsto (F ∘ zseq) atTop (𝓝 (F (β : ℝ))) := hF_cont.tendsto.comp hz_tend
    have hF_lim0 : Tendsto (F ∘ zseq) atTop (𝓝 0) := by
      have hz0 : F ∘ zseq = fun _ => (0 : ℝ) :=
        funext fun s => hF_ne (zseq s) (hz_prop s).1 (hz_prop s).2
      rw [hz0]; exact tendsto_const_nhds
    have hFβ : F (β : ℝ) = 0 := tendsto_nhds_unique hF_lim1 hF_lim0
    intro z hz
    by_cases hzβ : z = (β : ℝ)
    · subst hzβ; exact hFβ
    · exact hF_ne z hz hzβ
  exact hQk0 (ih (∑ k : Fin m, (Q k).natDegree) hsum_lt Q rfl hQ_rel k₀)

/-- Linearized cross-block `ℚ`-linear disjointness for regular polynomial-growth `q`-Mahler systems
at multiplicatively independent rational points `β_i ∈ (0, 1)` (Adamczewski–Faverjon 2017,
Section 5). -/
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι] (q : ℕ), 2 ≤ q →
    ∀ (N B d : ι → ℕ) (β : ι → ℚ)
      (a : ∀ i : ι, Fin (N i) → ℕ → ℕ)
      (D : ι → Polynomial ℚ)
      (M : ∀ i : ι, Matrix (Fin (N i)) (Fin (N i)) (Polynomial ℚ)),
      (∀ i, 0 < β i ∧ β i < 1) →
      LinearIndependent ℚ (fun i => Real.log (β i : ℝ)) →
      (∀ (coeff : (ι → ℕ) → ℂ), (∃ e, coeff e ≠ 0) → ∀ L : ℕ,
        Summable (fun e : ι → ℕ => ‖coeff e‖ * (∏ i : ι, (β i : ℝ) ^ e i) ^ L) →
        ∀ᶠ l : ℕ in Filter.atTop,
          (∑' e : ι → ℕ, (∏ i : ι, (β i : ℝ) ^ e i) ^ (q ^ l) • coeff e) ≠ 0) →
      (∀ i j l, a i j l ≤ B i * (l + 1) ^ (d i)) →
      (∀ i (j : Fin (N i)) (z : ℝ), |z| < 1 →
        (Polynomial.aeval z (D i)) * (∑' l : ℕ, (a i j l : ℝ) * z ^ l) =
          ∑ k : Fin (N i), (Polynomial.aeval z (M i j k)) *
            (∑' l : ℕ, (a i k l : ℝ) * (z ^ q) ^ l)) →
      (∀ i (l : ℕ),
        Polynomial.eval ((β i) ^ (q ^ l)) (D i) ≠ 0 ∧
        Polynomial.eval ((β i) ^ (q ^ l)) (M i).det ≠ 0) →
      ∀ (m : ι → ℕ) (lam : ∀ i : ι, Fin (m i) → Fin (N i) → ℤ),
        (∀ i (L : Fin (m i) → Polynomial ℚ),
          (∀ z : ℝ, |z| < 1 →
            ∑ k : Fin (m i), (Polynomial.aeval z (L k)) *
              (∑ j : Fin (N i), (lam i k j : ℝ) * (∑' l : ℕ, (a i j l : ℝ) * z ^ l)) = 0) →
          ∀ k : Fin (m i), L k = 0) →
        (∀ i : ι, LinearIndependent ℚ (fun k : Fin (m i) =>
          ∑ j : Fin (N i), (lam i k j : ℝ) * (∑' l : ℕ, (a i j l : ℝ) * (β i : ℝ) ^ l))) →
        LinearIndependent ℚ (fun idx : (∀ i : ι, Fin (m i)) =>
          ∏ i : ι, ∑ j : Fin (N i),
            (lam i (idx i) j : ℝ) * (∑' l : ℕ, (a i j l : ℝ) * (β i : ℝ) ^ l))

/-- Simultaneous Kronecker-power Mahler linearization of finite families of integer multivariate
polynomials in a regular bounded-coefficient polynomial `q`-Mahler system. -/
def H2 : Prop :=
  ∀ (q : ℕ), 2 ≤ q →
    ∀ (n B' : ℕ) (β : ℚ) (c : Fin n → ℕ → ℕ) (Q : Polynomial ℚ)
      (A : Matrix (Fin n) (Fin n) (Polynomial ℚ)),
      0 < β → β < 1 →
      (∀ t l, c t l ≤ B') →
      (∀ (t : Fin n) (z : ℝ), |z| < 1 →
        (Polynomial.aeval z Q) * (∑' l : ℕ, (c t l : ℝ) * z ^ l) =
          ∑ u : Fin n, (Polynomial.aeval z (A t u)) * (∑' l : ℕ, (c u l : ℝ) * (z ^ q) ^ l)) →
      (∀ l : ℕ,
        Polynomial.eval (β ^ (q ^ l)) Q ≠ 0 ∧
        Polynomial.eval (β ^ (q ^ l)) A.det ≠ 0) →
      ∀ (m : ℕ) (P : Fin m → MvPolynomial (Fin n) ℤ),
        ∃ (N B d : ℕ) (a : Fin N → ℕ → ℕ) (D : Polynomial ℚ)
          (M : Matrix (Fin N) (Fin N) (Polynomial ℚ))
          (lam : Fin m → Fin N → ℤ),
          (∀ j l, a j l ≤ B * (l + 1) ^ d) ∧
          (∀ (j : Fin N) (z : ℝ), |z| < 1 →
            (Polynomial.aeval z D) * (∑' l : ℕ, (a j l : ℝ) * z ^ l) =
              ∑ k : Fin N, (Polynomial.aeval z (M j k)) *
                (∑' l : ℕ, (a k l : ℝ) * (z ^ q) ^ l)) ∧
          (∀ l : ℕ,
            Polynomial.eval (β ^ (q ^ l)) D ≠ 0 ∧
            Polynomial.eval (β ^ (q ^ l)) M.det ≠ 0) ∧
          (∀ (k : Fin m) (z : ℝ), |z| < 1 →
            MvPolynomial.aeval (fun t : Fin n => ∑' l : ℕ, (c t l : ℝ) * z ^ l) (P k) =
              ∑ j : Fin N, (lam k j : ℝ) * (∑' l : ℕ, (a j l : ℝ) * z ^ l))

theorem main : H1 → H2 →
    OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  intro h1 h2 ι _ q hq n B' β c Q A hβ hlog horbit hbd _hind hmah hreg m P hPli
  have hlin := fun i : ι =>
    h2 q hq (n i) (B' i) (β i) (c i) (Q i) (A i) (hβ i).1 (hβ i).2
      (hbd i) (hmah i) (hreg i) (m i) (P i)
  choose N B d a D M lam ha_bd ha_mah ha_reg ha_eval using hlin
  have hβ_abs : ∀ i : ι, |(β i : ℝ)| < 1 := by
    intro i
    have h0 : (0 : ℝ) < (β i : ℝ) := by exact_mod_cast (hβ i).1
    have h1' : (β i : ℝ) < 1 := by exact_mod_cast (hβ i).2
    exact abs_lt.mpr ⟨by linarith, h1'⟩
  have hval_eq : ∀ (i : ι) (k : Fin (m i)),
      MvPolynomial.aeval (fun t : Fin (n i) => ∑' l : ℕ, (c i t l : ℝ) * (β i : ℝ) ^ l) (P i k) =
        ∑ j : Fin (N i), (lam i k j : ℝ) * (∑' l : ℕ, (a i j l : ℝ) * (β i : ℝ) ^ l) :=
    fun i k => ha_eval i k (β i : ℝ) (hβ_abs i)
  have hval_li : ∀ i : ι, LinearIndependent ℚ (fun k : Fin (m i) =>
      ∑ j : Fin (N i), (lam i k j : ℝ) * (∑' l : ℕ, (a i j l : ℝ) * (β i : ℝ) ^ l)) := by
    intro i
    simpa only [← hval_eq i] using hPli i
  have hpoly_li : ∀ i (L : Fin (m i) → Polynomial ℚ),
      (∀ z : ℝ, |z| < 1 →
        ∑ k : Fin (m i), (Polynomial.aeval z (L k)) *
          (∑ j : Fin (N i), (lam i k j : ℝ) * (∑' l : ℕ, (a i j l : ℝ) * z ^ l)) = 0) →
      ∀ k : Fin (m i), L k = 0 :=
    fun i => poly_independent_of_val_independent (hβ i).1 (hβ i).2 (ha_bd i) (lam i) (hval_li i)
  have hprod := h1 ι q hq N B d β a D M hβ hlog horbit ha_bd ha_mah ha_reg m lam hpoly_li hval_li
  simpa only [hval_eq] using hprod

end OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
