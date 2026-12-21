import OMAReductions.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Reduction of `Erdos67.erdos_67.variants.complex.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2` (MRT Proposition A.3)

Following Appendix A of Matomäki–Radziwiłł–Tao (arXiv:1503.05121) and Sections 3–8 of
Matomäki–Radziwiłł (arXiv:1501.04585), we:
1. Prove the Montgomery–Vaughan Mean Value Theorem directly (via the exponential kernel
   `e^{-|t|/A}` and its Cauchy Fourier transform `2A / (1 + A² ξ²)`), completely discharging
   the regime `T ≥ X` inside `main`.
2. For `1 ≤ T ≤ X`, partition `[-T, T]` into three measurable frequency regions using the
   dyadic prime blocks `Q_{j,v}(t) = ∑_{p ∈ [P_j, Q_j] ∩ [e^v, e^{v+1}]} f(p) p^{-(1+it)}`:
   - (`H1`) **Scale-1 small region `T₁`**: all fine prime blocks at scale `1` satisfy
     `‖Q_{1,v}(t)‖ ≤ e^{-v/(8 H_1)}` where `H_j = max 1 ⌈j² P₁^{1/12} / (log Q₁)^{1/3}⌉₊`
     (handled by Ramaré factorization + MVT).
   - (`H2`) **Intermediate small region `T₂`**: scale `1` has a large block, while some
     higher active scale `j ≥ 2` has all blocks satisfying `‖Q_{j,v}(t)‖ ≤ e^{-α_j v/H_j}`
     with `α_j = 1/6 - 1/(24 j)` (handled by Ramaré at scale `j` + large-values moment bound
     at scale `j - 1`).
   - (`H3`) **Residual large region `T₃`**: every active scale `j` has a large prime block
     (handled by Halász's theorem + Halász–Montgomery large-values estimate).
-/

open Finset MeasureTheory Set Complex

namespace OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-- Lower endpoint `P_j` of the `j`-th prime scale. -/
private noncomputable def Pscale (P₁ Q₁ : ℝ) (j : ℕ) : ℝ :=
  if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)

/-- Upper endpoint `Q_j` of the `j`-th prime scale. -/
private noncomputable def Qscale (Q₁ : ℝ) (j : ℕ) : ℝ :=
  if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)

/-- Active scale predicate: `j ≥ 1` and `Q_j ≤ exp(√(log X))`. -/
private def activeScale (X Q₁ : ℝ) (j : ℕ) : Prop :=
  1 ≤ j ∧ Qscale Q₁ j ≤ Real.exp (Real.sqrt (Real.log X))

/-- The set `S` of numbers in `[X, 2X]` with a prime factor in every active scale `[P_j, Q_j]`. -/
private def typicalSet (X P₁ Q₁ : ℝ) : Set ℕ :=
  {n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, activeScale X Q₁ j →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ Pscale P₁ Q₁ j ≤ p ∧ (p : ℝ) ≤ Qscale Q₁ j}

/-- Subdivision parameter `H_j = max 1 ⌈j² P₁^{1/12} / (log Q₁)^{1/3}⌉₊` for fine prime blocks at scale `j`. -/
private noncomputable def Hscale (P₁ Q₁ : ℝ) (j : ℕ) : ℕ :=
  max 1 ⌈(j : ℝ) ^ 2 * (P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ))⌉₊

/-- Fine prime-scale Dirichlet polynomial `Q_{j,v}(t)` on `[P_j, Q_j] ∩ [e^{v/H_j}, e^{(v+1)/H_j})`. -/
private noncomputable def primeBlock (P₁ Q₁ : ℝ) (f : ℕ → ℂ) (j v : ℕ) (t : ℝ) : ℂ :=
  let H : ℝ := (Hscale P₁ Q₁ j : ℝ)
  ∑ p ∈ (Finset.Icc ⌈Pscale P₁ Q₁ j⌉₊ ⌊Qscale Q₁ j⌋₊).filter
      (fun p : ℕ => p.Prime ∧ Real.exp ((v : ℝ) / H) ≤ (p : ℝ) ∧
        (p : ℝ) < Real.exp (((v + 1 : ℕ) : ℝ) / H)),
    f p * (p : ℂ) ^ (-(1 + Complex.I * t))

/-- Scale `j` is small at frequency `t` if every fine prime block satisfies
`‖Q_{j,v}(t)‖ ≤ e^{-α_j v / H_j}` with `α_j = 1/6 - 1/(24 j)`. -/
private def smallScale (P₁ Q₁ : ℝ) (f : ℕ → ℂ) (j : ℕ) (t : ℝ) : Prop :=
  let H : ℝ := (Hscale P₁ Q₁ j : ℝ)
  ∀ v : ℕ, ‖primeBlock P₁ Q₁ f j v t‖ ≤
    Real.exp (-((1 / 6 : ℝ) - 1 / (24 * (j : ℝ))) * (v : ℝ) / H)

/-- Region `T₁`: scale `1` is small. -/
private def T1 (P₁ Q₁ : ℝ) (f : ℕ → ℂ) : Set ℝ :=
  {t | smallScale P₁ Q₁ f 1 t}

/-- Region `T₂`: scale `1` is not small, but some active scale `j` is small. -/
private def T2 (X P₁ Q₁ : ℝ) (f : ℕ → ℂ) : Set ℝ :=
  {t | ¬ smallScale P₁ Q₁ f 1 t ∧ ∃ j : ℕ, activeScale X Q₁ j ∧ smallScale P₁ Q₁ f j t}

/-- Region `T₃`: no active scale `j` is small. -/
private def T3 (X P₁ Q₁ : ℝ) (f : ℕ → ℂ) : Set ℝ :=
  {t | ∀ j : ℕ, activeScale X Q₁ j → ¬ smallScale P₁ Q₁ f j t}

/-- `H1`: Mean-square bound on the scale-1 small region `T₁` for `1 ≤ T ≤ X`. -/
def H1 : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X P₁ Q₁ T : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) → 1 ≤ T → T ≤ X →
    let P : ℕ → ℝ := fun j => if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)
    let Q : ℕ → ℝ := fun j => if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)
    let S : Set ℕ := {n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, 1 ≤ j → Q j ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P j ≤ p ∧ (p : ℝ) ≤ Q j}
    let H : ℝ := (max 1 ⌈P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)⌉₊ : ℕ)
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
    ∫ t in Set.Ioc (-T) T ∩ {t | ∀ v : ℕ,
        ‖∑ p ∈ (Finset.Icc ⌈P₁⌉₊ ⌊Q₁⌋₊).filter (fun p : ℕ => p.Prime ∧
            Real.exp ((v : ℝ) / H) ≤ (p : ℝ) ∧ (p : ℝ) < Real.exp (((v + 1 : ℕ) : ℝ) / H)),
          f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤ Real.exp (-(v : ℝ) / (8 * H))},
        ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      C * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
        1 / Real.log X ^ (1 / 50 : ℝ))

/-- `H2`: Mean-square bound on the intermediate region `T₂` for `1 ≤ T ≤ X`. -/
def H2 : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X P₁ Q₁ T : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) → 1 ≤ T → T ≤ X →
    let P : ℕ → ℝ := fun j => if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)
    let Q : ℕ → ℝ := fun j => if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)
    let S : Set ℕ := {n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, 1 ≤ j → Q j ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P j ≤ p ∧ (p : ℝ) ≤ Q j}
    let sm : (ℕ → ℂ) → ℕ → ℝ → Prop := fun f j t =>
      let H : ℝ := (max 1 ⌈(j : ℝ) ^ 2 * (P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ))⌉₊ : ℕ)
      ∀ v : ℕ, ‖∑ p ∈ (Finset.Icc ⌈P j⌉₊ ⌊Q j⌋₊).filter (fun p : ℕ => p.Prime ∧
          Real.exp ((v : ℝ) / H) ≤ (p : ℝ) ∧ (p : ℝ) < Real.exp (((v + 1 : ℕ) : ℝ) / H)),
        f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤ Real.exp (-((1 / 6 : ℝ) - 1 / (24 * (j : ℝ))) * (v : ℝ) / H)
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
    ∫ t in Set.Ioc (-T) T ∩ {t | ¬ sm f 1 t ∧ ∃ j : ℕ, 1 ≤ j ∧ Q j ≤ Real.exp (Real.sqrt (Real.log X)) ∧ sm f j t},
        ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      C * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
        1 / Real.log X ^ (1 / 50 : ℝ))

/-- `H3`: Mean-square bound on the residual large region `T₃` for `1 ≤ T ≤ X` using
the non-pretentiousness hypothesis `M`. -/
def H3 : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X P₁ Q₁ T : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) → 1 ≤ T → T ≤ X →
    let P : ℕ → ℝ := fun j => if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)
    let Q : ℕ → ℝ := fun j => if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)
    let S : Set ℕ := {n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, 1 ≤ j → Q j ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P j ≤ p ∧ (p : ℝ) ≤ Q j}
    let sm : (ℕ → ℂ) → ℕ → ℝ → Prop := fun f j t =>
      let H : ℝ := (max 1 ⌈(j : ℝ) ^ 2 * (P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ))⌉₊ : ℕ)
      ∀ v : ℕ, ‖∑ p ∈ (Finset.Icc ⌈P j⌉₊ ⌊Q j⌋₊).filter (fun p : ℕ => p.Prime ∧
          Real.exp ((v : ℝ) / H) ≤ (p : ℝ) ∧ (p : ℝ) < Real.exp (((v + 1 : ℕ) : ℝ) / H)),
        f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤ Real.exp (-((1 / 6 : ℝ) - 1 / (24 * (j : ℝ))) * (v : ℝ) / H)
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
    ∀ M : ℝ, 1 ≤ M →
    (∀ t : ℝ, |t| ≤ X → M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
    ∫ t in Set.Ioc (-T) T ∩ {t | ∀ j : ℕ, 1 ≤ j → Q j ≤ Real.exp (Real.sqrt (Real.log X)) → ¬ sm f j t},
        ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      C * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
        Real.exp (-M) * M + 1 / Real.log X ^ (1 / 50 : ℝ))

/- ## Measurability and Continuity Helpers -/

lemma dirpoly_cont (I : Finset ℕ) (c : ℕ → ℂ) (hI : ∀ m ∈ I, 0 < m) :
    Continuous (fun t : ℝ => ∑ m ∈ I, c m * (m : ℂ) ^ (-(1 + Complex.I * t))) := by
  apply continuous_finsetSum
  intro m hm
  apply Continuous.mul continuous_const
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (hI m hm).ne'
  have : (fun t : ℝ => (m : ℂ) ^ (-(1 + Complex.I * t))) =
      fun t : ℝ => Complex.exp (Complex.log m * (-(1 + Complex.I * t))) := by
    funext t; rw [Complex.cpow_def_of_ne_zero hm0]
  rw [this]
  fun_prop

private lemma primeBlock_cont (P₁ Q₁ : ℝ) (f : ℕ → ℂ) (j v : ℕ) :
    Continuous (primeBlock P₁ Q₁ f j v) := by
  apply dirpoly_cont
  intro p hp
  exact (Finset.mem_filter.mp hp).2.1.pos

private lemma measurableSet_smallScale (P₁ Q₁ : ℝ) (f : ℕ → ℂ) (j : ℕ) :
    MeasurableSet {t : ℝ | smallScale P₁ Q₁ f j t} := by
  have heq : {t : ℝ | smallScale P₁ Q₁ f j t} =
      ⋂ v : ℕ, {t : ℝ | ‖primeBlock P₁ Q₁ f j v t‖ ≤
        Real.exp (-((1 / 6 : ℝ) - 1 / (24 * (j : ℝ))) * (v : ℝ) / (Hscale P₁ Q₁ j : ℝ))} := by
    ext t; simp [smallScale]
  rw [heq]
  exact MeasurableSet.iInter fun v =>
    (isClosed_le (primeBlock_cont P₁ Q₁ f j v).norm continuous_const).measurableSet

private lemma measurableSet_T1 (P₁ Q₁ : ℝ) (f : ℕ → ℂ) : MeasurableSet (T1 P₁ Q₁ f) :=
  measurableSet_smallScale P₁ Q₁ f 1

private lemma measurableSet_T2 (X P₁ Q₁ : ℝ) (f : ℕ → ℂ) : MeasurableSet (T2 X P₁ Q₁ f) := by
  have heq : T2 X P₁ Q₁ f =
      {t | smallScale P₁ Q₁ f 1 t}ᶜ ∩
        ⋃ j : ℕ, ⋃ (_ : activeScale X Q₁ j), {t | smallScale P₁ Q₁ f j t} := by
    ext t; simp [T2]
  rw [heq]
  exact (measurableSet_smallScale P₁ Q₁ f 1).compl.inter
    (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => measurableSet_smallScale P₁ Q₁ f j)

private lemma measurableSet_T3 (X P₁ Q₁ : ℝ) (f : ℕ → ℂ) : MeasurableSet (T3 X P₁ Q₁ f) := by
  have heq : T3 X P₁ Q₁ f =
      ⋂ j : ℕ, ⋂ (_ : activeScale X Q₁ j), {t | smallScale P₁ Q₁ f j t}ᶜ := by
    ext t; simp [T3]
  rw [heq]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (measurableSet_smallScale P₁ Q₁ f j).compl

/- ## Self-Contained Mean Value Theorem (Exponential Kernel) for `T ≥ X` -/

lemma exp_abs_div_integrable (A : ℝ) (hA : 0 < A) :
    Integrable (fun t : ℝ => Real.exp (-|t| / A)) := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-(1 / A) * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)) 0
  have h2 : IntegrableOn (fun t : ℝ => Real.exp ((1 / A) * t)) (Iic 0) :=
    integrableOn_exp_mul_Iic (by positivity : (0 : ℝ) < 1 / A) 0
  have h1' : IntegrableOn (fun t : ℝ => Real.exp (-|t| / A)) (Ioi 0) :=
    h1.congr_fun (fun t ht => by simp [abs_of_pos (Set.mem_Ioi.mp ht)]; ring_nf) measurableSet_Ioi
  have h2' : IntegrableOn (fun t : ℝ => Real.exp (-|t| / A)) (Iic 0) :=
    h2.congr_fun (fun t ht => by simp [abs_of_nonpos (Set.mem_Iic.mp ht)]; ring_nf) measurableSet_Iic
  have := h2'.union h1'
  rwa [Iic_union_Ioi, integrableOn_univ] at this

lemma exp_kernel_integral (A ξ : ℝ) (hA : 0 < A) :
    ∫ t : ℝ, ((Real.exp (-|t| / A) : ℝ) : ℂ) * Complex.exp (Complex.I * (t * ξ : ℝ)) =
      ((2 * A / (1 + (A * ξ) ^ 2) : ℝ) : ℂ) := by
  set g : ℝ → ℂ := fun t => ((Real.exp (-|t| / A) : ℝ) : ℂ) * Complex.exp (Complex.I * (t * ξ : ℝ))
  have hg_int : Integrable g := by
    refine (exp_abs_div_integrable A hA).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact (Continuous.mul (by fun_prop) (by fun_prop)).aestronglyMeasurable
    · simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have : ‖Complex.exp (Complex.I * ↑(t * ξ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (t * ξ)
      rw [this, mul_one]
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hg_int, compl_Ioi]
  have h1 : ∫ t in Ioi (0 : ℝ), g t =
      ∫ t in Ioi (0 : ℝ), Complex.exp (((-(1 / A) : ℝ) + Complex.I * ξ) * (t : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [g, abs_of_pos (Set.mem_Ioi.mp ht), Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h2 : ∫ t in Iic (0 : ℝ), g t =
      ∫ t in Iic (0 : ℝ), Complex.exp ((((1 / A) : ℝ) + Complex.I * ξ) * (t : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Iic fun t ht => ?_
    simp only [g, abs_of_nonpos (Set.mem_Iic.mp ht), Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hre1 : ((-(1 / A) : ℝ) + Complex.I * (ξ : ℂ)).re < 0 := by
    simp [hA]
  have hre2 : (0 : ℝ) < (((1 / A) : ℝ) + Complex.I * (ξ : ℂ)).re := by
    simp [hA]
  rw [h1, h2, integral_exp_mul_complex_Ioi hre1 0, integral_exp_mul_complex_Iic hre2 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hA0 : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hm1 : (-1 : ℂ) + (A : ℂ) * Complex.I * (ξ : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hp1 : (1 : ℂ) + (A : ℂ) * Complex.I * (ξ : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hden : (1 : ℂ) + ((A : ℂ) * (ξ : ℂ)) ^ 2 ≠ 0 := by
    have : (0 : ℝ) < 1 + (A * ξ) ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hden2 : (1 : ℂ) + (A : ℂ) ^ 2 * (ξ : ℂ) ^ 2 ≠ 0 := by
    rwa [← mul_pow]
  push_cast
  rw [show -((1 : ℂ) / (A : ℂ)) + Complex.I * (ξ : ℂ) = ((-1 : ℂ) + (A : ℂ) * Complex.I * (ξ : ℂ)) / (A : ℂ) by field_simp,
      show (1 : ℂ) / (A : ℂ) + Complex.I * (ξ : ℂ) = ((1 : ℂ) + (A : ℂ) * Complex.I * (ξ : ℂ)) / (A : ℂ) by field_simp]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  field_simp
  ring

lemma log_dist_lower (X : ℝ) (hX : 1 ≤ X) (m n : ℕ)
    (hm1 : X ≤ m) (hm2 : (m : ℝ) ≤ 2 * X) (hn1 : X ≤ n) (hn2 : (n : ℝ) ≤ 2 * X) :
    |(m : ℝ) - n| / (2 * X) ≤ |Real.log ((m : ℝ) / n)| := by
  have hX0 : 0 < X := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  rw [Real.log_div hm0.ne' hn0.ne']
  rcases le_total (n : ℝ) m with hnm | hmn
  · rw [abs_of_nonneg (sub_nonneg.mpr hnm),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hn0 hnm))]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn0 hm0)
    rw [Real.log_div hn0.ne' hm0.ne'] at hlog
    have hstep : 1 - (n : ℝ) / m ≤ Real.log m - Real.log n := by linarith
    have hstep2 : ((m : ℝ) - n) / (2 * X) ≤ 1 - (n : ℝ) / m := by
      rw [one_sub_div hm0.ne']
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hnm) hm0 hm2
    exact hstep2.trans hstep
  · rw [abs_of_nonpos (sub_nonpos.mpr hmn),
      abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hm0 hmn))]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm0 hn0)
    rw [Real.log_div hm0.ne' hn0.ne'] at hlog
    have hstep : 1 - (m : ℝ) / n ≤ Real.log n - Real.log m := by linarith
    have hstep2 : -((m : ℝ) - n) / (2 * X) ≤ 1 - (m : ℝ) / n := by
      rw [one_sub_div hn0.ne', neg_sub]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hmn) hn0 hn2
    simpa [neg_div] using hstep2.trans hstep

lemma sum_inv_one_add_sq_le (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (c * k) ^ 2) ≤ 1 + Real.pi / (2 * c) := by
  have hstep : ∀ k ∈ Finset.Icc 1 N,
      (1 : ℝ) / (1 + (c * k) ^ 2) ≤
        if k = 1 then 1 else ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), 1 / (1 + (c * x) ^ 2) := by
    intro k hk
    split_ifs with h1
    · rw [div_le_one (by positivity)]; linarith [sq_nonneg (c * k)]
    · have hk2 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      have hlen : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub hk2]; simp
      calc (1 : ℝ) / (1 + (c * k) ^ 2)
          = ∫ _ in ((k - 1 : ℕ) : ℝ)..(k : ℝ), (1 : ℝ) / (1 + (c * k) ^ 2) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
        _ ≤ ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), 1 / (1 + (c * x) ^ 2) := by
            refine intervalIntegral.integral_mono_on hle intervalIntegrable_const ?_ ?_
            · exact (Continuous.div continuous_const
                (continuous_const.add ((continuous_const.mul continuous_id).pow 2))
                (fun x => ne_of_gt (by dsimp; linarith [sq_nonneg (c * x)]))).intervalIntegrable _ _
            · intro x hx
              have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg _) hx.1
              have hcx : c * x ≤ c * k := mul_le_mul_of_nonneg_left hx.2 hc.le
              exact one_div_le_one_div_of_le (by positivity)
                (by nlinarith [mul_nonneg hc.le hx0])
  calc ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (c * k) ^ 2)
      ≤ ∑ k ∈ Finset.Icc 1 N,
          (if k = 1 then (1 : ℝ) else ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), 1 / (1 + (c * x) ^ 2)) :=
        Finset.sum_le_sum hstep
    _ ≤ 1 + ∫ x in (0 : ℝ)..(N : ℝ), 1 / (1 + (c * x) ^ 2) := by
        rcases eq_or_ne N 0 with rfl | hN0
        · simp
        · have h1mem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hN0⟩
          rw [← Finset.add_sum_erase _ _ h1mem]
          simp only [ite_true]
          have hrest : ∑ k ∈ (Finset.Icc 1 N).erase 1,
              (if k = 1 then (1 : ℝ) else ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), 1 / (1 + (c * x) ^ 2)) =
              ∫ x in (1 : ℝ)..(N : ℝ), 1 / (1 + (c * x) ^ 2) := by
            have hcont : Continuous (fun x : ℝ => 1 / (1 + (c * x) ^ 2)) :=
              Continuous.div continuous_const
                (continuous_const.add ((continuous_const.mul continuous_id).pow 2))
                (fun x => by positivity)
            have herase : (Finset.Icc 1 N).erase 1 = Finset.Icc 2 N := by
              ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
            rw [herase]
            have hsum_eq : ∀ m : ℕ, 1 ≤ m →
                ∑ k ∈ Finset.Icc 2 m,
                  (if k = 1 then (1 : ℝ) else ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), 1 / (1 + (c * x) ^ 2)) =
                ∫ x in (1 : ℝ)..(m : ℝ), 1 / (1 + (c * x) ^ 2) := by
              intro m hm
              induction m, hm using Nat.le_induction with
              | base => simp
              | succ m hm ih =>
                have hsplit : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
                  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
                have hne : m + 1 ≠ 1 := by omega
                simp only [hne, ite_false, Nat.add_sub_cancel]
                rw [add_comm, intervalIntegral.integral_add_adjacent_intervals
                  (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
            exact hsum_eq N (Nat.pos_of_ne_zero hN0)
          rw [hrest]
          have hcont : Continuous (fun x : ℝ => 1 / (1 + (c * x) ^ 2)) :=
            Continuous.div continuous_const
              (continuous_const.add ((continuous_const.mul continuous_id).pow 2))
              (fun x => by positivity)
          have h01 : 0 ≤ ∫ x in (0 : ℝ)..(1 : ℝ), 1 / (1 + (c * x) ^ 2) :=
            intervalIntegral.integral_nonneg (by norm_num) (fun x _ => by positivity)
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable (μ := volume) (0 : ℝ) 1)
            (hcont.intervalIntegrable (μ := volume) (1 : ℝ) (N : ℝ))
          linarith
    _ ≤ 1 + Real.pi / (2 * c) := by
        have hsub : ∫ x in (0 : ℝ)..(N : ℝ), 1 / (1 + (c * x) ^ 2) =
            (1 / c) * ∫ u in (0 : ℝ)..(c * N), 1 / (1 + u ^ 2) := by
          have h := intervalIntegral.integral_comp_mul_left (fun u : ℝ => 1 / (1 + u ^ 2))
            (a := (0 : ℝ)) (b := (N : ℝ)) hc.ne'
          simp only [mul_zero, smul_eq_mul, one_div] at h ⊢
          linarith
        rw [hsub]
        have harc : ∫ u in (0 : ℝ)..(c * N), 1 / (1 + u ^ 2) = Real.arctan (c * N) := by
          rw [show (fun u : ℝ => 1 / (1 + u ^ 2)) = (fun u : ℝ => (1 + u ^ 2)⁻¹) by ext; simp]
          rw [integral_inv_one_add_sq, Real.arctan_zero, sub_zero]
        rw [harc]
        have hlt : Real.arctan (c * N) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
        have hmul : (1 / c) * Real.arctan (c * N) ≤ (1 / c) * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left hlt (by positivity)
        linarith [show (1 / c) * (Real.pi / 2) = Real.pi / (2 * c) by ring]

lemma mvt_dirpoly (X A : ℝ) (hX : 1 ≤ X) (hA : 0 < A) (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) :
    ∫ t in (-A)..A, ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, a n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      80 * (A / X + 1) := by
  have hX0 : 0 < X := by linarith
  set I := Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊ with hI
  have hmem_bounds : ∀ n ∈ I, X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ 0 < n := by
    intro n hn
    have h1 : X ≤ n := le_trans (Nat.le_ceil X) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
    have h2 : (n : ℝ) ≤ 2 * X := le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2)
      (Nat.floor_le (by linarith))
    have h3 : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
    exact ⟨h1, h2, h3⟩
  set F : ℝ → ℂ := fun t => ∑ n ∈ I, a n * (n : ℂ) ^ (-(1 + Complex.I * t)) with hF
  have hF_cont : Continuous F := dirpoly_cont I a (fun n hn => (hmem_bounds n hn).2.2)
  have hwt_int : Integrable (fun t : ℝ => Real.exp (-|t| / A) * ‖F t‖ ^ 2) := by
    have hF_bd : ∀ t : ℝ, ‖F t‖ ^ 2 ≤ (I.card : ℝ) ^ 2 := by
      intro t
      have h1 : ‖F t‖ ≤ I.card := by
        calc ‖F t‖ ≤ ∑ n ∈ I, ‖a n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ I, (1 : ℝ) := Finset.sum_le_sum fun n hn => by
              have ⟨hn1, _, hn0⟩ := hmem_bounds n hn
              rw [norm_mul, show (n : ℂ) = ((n : ℝ) : ℂ) from rfl,
                Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn0)]
              simp only [neg_add_rev, Complex.add_re, Complex.neg_re, Complex.one_re,
                Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, one_mul, sub_zero, neg_zero, zero_add]
              rw [Real.rpow_neg_one]
              have hinv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
              calc ‖a n‖ * (n : ℝ)⁻¹ ≤ 1 * 1 := mul_le_mul (ha n) hinv (by positivity) zero_le_one
                _ = 1 := one_mul 1
          _ = I.card := by simp
      nlinarith [norm_nonneg (F t)]
    have hexp_int : Integrable (fun t : ℝ => Real.exp (-|t| / A)) :=
      exp_abs_div_integrable A hA
    refine (hexp_int.mul_const ((I.card : ℝ) ^ 2)).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact (Continuous.mul (by fun_prop) (hF_cont.norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hF_bd t) (Real.exp_pos _).le
  have hstep1 : ∫ t in (-A)..A, ‖F t‖ ^ 2 ≤
      Real.exp 1 * ∫ t : ℝ, Real.exp (-|t| / A) * ‖F t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    calc ∫ t in Set.Ioc (-A) A, ‖F t‖ ^ 2
        ≤ ∫ t in Set.Ioc (-A) A, Real.exp 1 * (Real.exp (-|t| / A) * ‖F t‖ ^ 2) := by
          refine setIntegral_mono_on (hF_cont.norm.pow 2).integrableOn_Ioc
            ((hwt_int.const_mul (Real.exp 1)).integrableOn) measurableSet_Ioc fun t ht => ?_
          have habs : |t| ≤ A := abs_le.mpr ⟨ht.1.le, ht.2⟩
          have hdiv : -1 ≤ -|t| / A := by
            rw [le_div_iff₀ hA]; linarith
          have he : 1 ≤ Real.exp 1 * Real.exp (-|t| / A) := by
            rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
          nlinarith [sq_nonneg ‖F t‖]
      _ = Real.exp 1 * ∫ t in Set.Ioc (-A) A, Real.exp (-|t| / A) * ‖F t‖ ^ 2 :=
          integral_const_mul _ _
      _ ≤ Real.exp 1 * ∫ t : ℝ, Real.exp (-|t| / A) * ‖F t‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
          exact setIntegral_le_integral hwt_int (Filter.Eventually.of_forall fun _ => by positivity)
  -- Expand ‖F t‖² as a double sum and integrate term by term
  have hexpand : ∫ t : ℝ, Real.exp (-|t| / A) * ‖F t‖ ^ 2 =
      ∑ m ∈ I, ∑ n ∈ I,
        ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))).re *
          (2 * A / (1 + (A * Real.log ((n : ℝ) / m)) ^ 2)) := by
    have hpt : ∀ t : ℝ, ((Real.exp (-|t| / A) * ‖F t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ I, ∑ n ∈ I,
          ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))) *
            (((Real.exp (-|t| / A) : ℝ) : ℂ) * Complex.exp (Complex.I * (t * Real.log ((n : ℝ) / m) : ℝ))) := by
      intro t
      have hsq : ((‖F t‖ ^ 2 : ℝ) : ℂ) = F t * starRingEnd ℂ (F t) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_mul, hsq, hF, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
      have ⟨_, _, hm0⟩ := hmem_bounds m hm
      have ⟨_, _, hn0⟩ := hmem_bounds n hn
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm0
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn0
      have hcm : (m : ℂ) ^ (-(1 + Complex.I * t)) =
          (m : ℂ)⁻¹ * Complex.exp (-(Complex.I * (t * Real.log m : ℝ))) := by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hm_pos.ne')]
        rw [show (m : ℂ) = ((m : ℝ) : ℂ) from rfl, ← Complex.ofReal_log hm_pos.le]
        have : (Real.log m : ℂ) * -(1 + Complex.I * t) =
            -(Real.log m : ℂ) + -(Complex.I * ↑(t * Real.log m)) := by push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hm_pos]
      have hcn : starRingEnd ℂ ((n : ℂ) ^ (-(1 + Complex.I * t))) =
          (n : ℂ)⁻¹ * Complex.exp (Complex.I * (t * Real.log n : ℝ)) := by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne')]
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) from rfl, ← Complex.ofReal_log hn_pos.le, ← Complex.exp_conj]
        have : starRingEnd ℂ ((Real.log n : ℂ) * -(1 + Complex.I * t)) =
            -(Real.log n : ℂ) + Complex.I * ↑(t * Real.log n) := by
          simp only [map_mul, map_neg, map_add, map_one, Complex.conj_ofReal, Complex.conj_I]
          push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hn_pos]
      rw [map_mul, hcm, hcn, Real.log_div hn_pos.ne' hm_pos.ne']
      have hexp_comb : Complex.exp (-(Complex.I * ↑(t * Real.log m))) *
          Complex.exp (Complex.I * ↑(t * Real.log n)) =
          Complex.exp (Complex.I * ↑(t * (Real.log n - Real.log m))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc ((Real.exp (-|t| / A) : ℝ) : ℂ) *
            (a m * ((m : ℂ)⁻¹ * Complex.exp (-(Complex.I * ↑(t * Real.log m)))) *
              (starRingEnd ℂ (a n) * ((n : ℂ)⁻¹ * Complex.exp (Complex.I * ↑(t * Real.log n)))))
          = (a m * starRingEnd ℂ (a n) / ((m : ℂ) * (n : ℂ))) *
              (((Real.exp (-|t| / A) : ℝ) : ℂ) *
                (Complex.exp (-(Complex.I * ↑(t * Real.log m))) *
                  Complex.exp (Complex.I * ↑(t * Real.log n)))) := by
            rw [show a m * starRingEnd ℂ (a n) / ((m : ℂ) * (n : ℂ)) =
              a m * starRingEnd ℂ (a n) * ((m : ℂ)⁻¹ * (n : ℂ)⁻¹) by rw [div_eq_mul_inv, mul_inv]]
            ring
        _ = (a m * starRingEnd ℂ (a n) / ((m : ℂ) * (n : ℂ))) *
              (((Real.exp (-|t| / A) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ↑(t * (Real.log n - Real.log m)))) := by
            rw [hexp_comb]
    have hker_int : ∀ ξ : ℝ, Integrable (fun t : ℝ =>
        ((Real.exp (-|t| / A) : ℝ) : ℂ) * Complex.exp (Complex.I * (t * ξ : ℝ))) := by
      intro ξ
      refine (exp_abs_div_integrable A hA).mono' (Continuous.mul (by fun_prop) (by fun_prop)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hC : ((∫ t : ℝ, Real.exp (-|t| / A) * ‖F t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ I, ∑ n ∈ I,
          ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))) *
            ((2 * A / (1 + (A * Real.log ((n : ℝ) / m)) ^ 2) : ℝ) : ℂ) := by
      change Complex.ofRealCLM (∫ t : ℝ, Real.exp (-|t| / A) * ‖F t‖ ^ 2) = _
      rw [← Complex.ofRealCLM.integral_comp_comm hwt_int]
      change ∫ t : ℝ, ((Real.exp (-|t| / A) * ‖F t‖ ^ 2 : ℝ) : ℂ) = _
      simp_rw [hpt]
      rw [integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun n _ =>
        (hker_int _).const_mul _))]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [integral_finsetSum _ (fun n _ => (hker_int _).const_mul _)]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_const_mul, exp_kernel_integral A _ hA]
    have := congrArg Complex.re hC
    simpa only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_im,
      mul_zero, sub_zero] using this
  -- Bound the double sum
  have hsum_bd : ∫ t : ℝ, Real.exp (-|t| / A) * ‖F t‖ ^ 2 ≤
      (2 * A / X ^ 2) * (I.card : ℝ) * (3 + 2 * Real.pi * X / A) := by
    rw [hexpand]
    have hterm : ∀ m ∈ I, ∀ n ∈ I,
        ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))).re *
          (2 * A / (1 + (A * Real.log ((n : ℝ) / m)) ^ 2)) ≤
        (2 * A / X ^ 2) * (1 / (1 + (A / (2 * X) * |(n : ℝ) - m|) ^ 2)) := by
      intro m hm n hn
      have ⟨hm1, hm2, _⟩ := hmem_bounds m hm
      have ⟨hn1, hn2, _⟩ := hmem_bounds n hn
      have hre : ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))).re ≤ 1 / X ^ 2 := by
        calc ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))).re
            ≤ ‖(a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))‖ := Complex.re_le_norm _
          _ = ‖a m‖ * ‖a n‖ / ((m : ℝ) * n) := by
              rw [norm_div, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast,
                Complex.norm_natCast]
          _ ≤ 1 / (X * X) := by
              have hnum : ‖a m‖ * ‖a n‖ ≤ 1 := by
                nlinarith [ha m, ha n, norm_nonneg (a m), norm_nonneg (a n)]
              exact div_le_div₀ zero_le_one hnum (by positivity)
                (mul_le_mul hm1 hn1 hX0.le (by linarith))
          _ = 1 / X ^ 2 := by ring
      have hlog : |(n : ℝ) - m| / (2 * X) ≤ |Real.log ((n : ℝ) / m)| :=
        log_dist_lower X hX n m hn1 hn2 hm1 hm2
      have hden : (A / (2 * X) * |(n : ℝ) - m|) ^ 2 ≤ (A * Real.log ((n : ℝ) / m)) ^ 2 := by
        have h1 : A / (2 * X) * |(n : ℝ) - m| ≤ A * |Real.log ((n : ℝ) / m)| := by
          have := mul_le_mul_of_nonneg_left hlog hA.le
          linarith [show A / (2 * X) * |(n : ℝ) - m| = A * (|(n : ℝ) - m| / (2 * X)) by ring]
        have h2 : 0 ≤ A / (2 * X) * |(n : ℝ) - m| := by positivity
        rw [show (A * Real.log ((n : ℝ) / m)) ^ 2 = (A * |Real.log ((n : ℝ) / m)|) ^ 2 by
          rw [mul_pow, mul_pow, sq_abs]]
        nlinarith
      have hfrac : 2 * A / (1 + (A * Real.log ((n : ℝ) / m)) ^ 2) ≤
          2 * A / (1 + (A / (2 * X) * |(n : ℝ) - m|) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      calc ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))).re *
            (2 * A / (1 + (A * Real.log ((n : ℝ) / m)) ^ 2))
          ≤ (1 / X ^ 2) * (2 * A / (1 + (A * Real.log ((n : ℝ) / m)) ^ 2)) :=
            mul_le_mul_of_nonneg_right hre (by positivity)
        _ ≤ (1 / X ^ 2) * (2 * A / (1 + (A / (2 * X) * |(n : ℝ) - m|) ^ 2)) :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = (2 * A / X ^ 2) * (1 / (1 + (A / (2 * X) * |(n : ℝ) - m|) ^ 2)) := by ring
    have hinner : ∀ m ∈ I,
        ∑ n ∈ I, (1 : ℝ) / (1 + (A / (2 * X) * |(n : ℝ) - m|) ^ 2) ≤
          3 + 2 * Real.pi * X / A := by
      intro m hm
      set c := A / (2 * X) with hc
      have hc0 : 0 < c := by positivity
      set N := ⌊2 * X⌋₊ with hN
      have hsplit : ∑ n ∈ I, (1 : ℝ) / (1 + (c * |(n : ℝ) - m|) ^ 2) ≤
          1 + 2 * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (c * k) ^ 2) := by
        have hsub : I ⊆ {m} ∪ (Finset.Icc 1 N).image (fun k => m + k) ∪
            (Finset.Icc 1 (min N m)).image (fun k => m - k) := by
          intro n hn
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc]
          rcases lt_trichotomy n m with hlt | rfl | hgt
          · right; refine ⟨m - n, ⟨by omega, le_min ?_ (by omega)⟩, by omega⟩
            have := (Finset.mem_Icc.mp hm).2; omega
          · left; left; rfl
          · left; right; refine ⟨n - m, ⟨by omega, ?_⟩, by omega⟩
            have := (Finset.mem_Icc.mp hn).2; omega
        calc ∑ n ∈ I, (1 : ℝ) / (1 + (c * |(n : ℝ) - m|) ^ 2)
            ≤ ∑ n ∈ ({m} ∪ (Finset.Icc 1 N).image (fun k => m + k) ∪
                (Finset.Icc 1 (min N m)).image (fun k => m - k)),
                (1 : ℝ) / (1 + (c * |(n : ℝ) - m|) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ ≤ (1 : ℝ) / (1 + (c * |(m : ℝ) - m|) ^ 2) +
              ∑ n ∈ (Finset.Icc 1 N).image (fun k => m + k),
                (1 : ℝ) / (1 + (c * |(n : ℝ) - m|) ^ 2) +
              ∑ n ∈ (Finset.Icc 1 (min N m)).image (fun k => m - k),
                (1 : ℝ) / (1 + (c * |(n : ℝ) - m|) ^ 2) := by
              have hu : ∀ s₁ s₂ : Finset ℕ,
                  ∑ n ∈ s₁ ∪ s₂, (1 : ℝ) / (1 + (c * |(n : ℝ) - m|) ^ 2) ≤
                  ∑ n ∈ s₁, (1 : ℝ) / (1 + (c * |(n : ℝ) - m|) ^ 2) +
                  ∑ n ∈ s₂, (1 : ℝ) / (1 + (c * |(n : ℝ) - m|) ^ 2) := by
                intro s₁ s₂
                have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂)
                  (f := fun n => (1 : ℝ) / (1 + (c * |(n : ℝ) - m|) ^ 2))
                have hnn : 0 ≤ ∑ n ∈ s₁ ∩ s₂, (1 : ℝ) / (1 + (c * |(n : ℝ) - m|) ^ 2) :=
                  Finset.sum_nonneg (fun _ _ => by positivity)
                linarith
              have h1 := hu ({m} ∪ (Finset.Icc 1 N).image (fun k => m + k))
                ((Finset.Icc 1 (min N m)).image (fun k => m - k))
              have h2 := hu {m} ((Finset.Icc 1 N).image (fun k => m + k))
              simp only [Finset.sum_singleton] at h2
              linarith
          _ ≤ 1 + ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (c * k) ^ 2) +
              ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (c * k) ^ 2) := by
              have h0 : (1 : ℝ) / (1 + (c * |(m : ℝ) - m|) ^ 2) = 1 := by simp
              have hplus : ∑ n ∈ (Finset.Icc 1 N).image (fun k => m + k),
                  (1 : ℝ) / (1 + (c * |(n : ℝ) - m|) ^ 2) ≤
                  ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (c * k) ^ 2) := by
                refine (Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)).trans (le_of_eq ?_)
                refine Finset.sum_congr rfl fun k _ => ?_
                simp only [Nat.cast_add, add_sub_cancel_left,
                  abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
              have hminus : ∑ n ∈ (Finset.Icc 1 (min N m)).image (fun k => m - k),
                  (1 : ℝ) / (1 + (c * |(n : ℝ) - m|) ^ 2) ≤
                  ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (c * k) ^ 2) := by
                refine (Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)).trans ?_
                have hmin_eq : ∑ k ∈ Finset.Icc 1 (min N m),
                    (1 : ℝ) / (1 + (c * |((m - k : ℕ) : ℝ) - m|) ^ 2) =
                    ∑ k ∈ Finset.Icc 1 (min N m), (1 : ℝ) / (1 + (c * k) ^ 2) := by
                  refine Finset.sum_congr rfl fun k hk => ?_
                  have hkm : k ≤ m := le_trans (Finset.mem_Icc.mp hk).2 (min_le_right _ _)
                  rw [Nat.cast_sub hkm, show (m : ℝ) - k - m = -(k : ℝ) by ring, abs_neg,
                    abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
                rw [hmin_eq]
                exact Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.Icc_subset_Icc_right (min_le_left _ _)) (fun _ _ _ => by positivity)
              linarith
          _ = 1 + 2 * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (c * k) ^ 2) := by ring
      have htail := sum_inv_one_add_sq_le c hc0 N
      have hc_eq : Real.pi / (2 * c) = Real.pi * X / A := by
        rw [hc]; field_simp
      have hc_eq2 : 2 * (Real.pi * X / A) = 2 * Real.pi * X / A := by ring
      linarith
    calc ∑ m ∈ I, ∑ n ∈ I,
            ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))).re *
              (2 * A / (1 + (A * Real.log ((n : ℝ) / m)) ^ 2))
        ≤ ∑ m ∈ I, ∑ n ∈ I,
            (2 * A / X ^ 2) * (1 / (1 + (A / (2 * X) * |(n : ℝ) - m|) ^ 2)) :=
          Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hterm m hm n hn
      _ = (2 * A / X ^ 2) * ∑ m ∈ I, ∑ n ∈ I,
            (1 / (1 + (A / (2 * X) * |(n : ℝ) - m|) ^ 2)) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ (2 * A / X ^ 2) * ∑ _m ∈ I, (3 + 2 * Real.pi * X / A) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm => hinner m hm) (by positivity)
      _ = (2 * A / X ^ 2) * (I.card : ℝ) * (3 + 2 * Real.pi * X / A) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hcard : (I.card : ℝ) ≤ 2 * X := by
    have h1 : I.card ≤ ⌊2 * X⌋₊ := by
      rw [hI, Nat.card_Icc]
      have hceil : 1 ≤ ⌈X⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hX0).ne'
      omega
    exact le_trans (Nat.cast_le.mpr h1) (Nat.floor_le (by linarith))
  have hfinal : Real.exp 1 * ((2 * A / X ^ 2) * (I.card : ℝ) * (3 + 2 * Real.pi * X / A)) ≤
      80 * (A / X + 1) := by
    have h1 : (2 * A / X ^ 2) * (I.card : ℝ) * (3 + 2 * Real.pi * X / A) ≤
        (2 * A / X ^ 2) * (2 * X) * (3 + 2 * Real.pi * X / A) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by positivity))
        (by positivity)
    have h2 : (2 * A / X ^ 2) * (2 * X) * (3 + 2 * Real.pi * X / A) =
        12 * (A / X) + 8 * Real.pi := by field_simp; ring
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hpi : Real.pi ≤ 3.15 := by linarith [Real.pi_lt_d2]
    have hle1 : (2 * A / X ^ 2) * (I.card : ℝ) * (3 + 2 * Real.pi * X / A) ≤ 12 * (A / X) + 8 * Real.pi := by
      linarith
    have hpos : 0 ≤ (2 * A / X ^ 2) * (I.card : ℝ) * (3 + 2 * Real.pi * X / A) := by positivity
    have hpos2 : 0 ≤ 12 * (A / X) + 8 * Real.pi := by positivity
    nlinarith [Real.exp_pos 1, div_pos hA hX0]
  exact hstep1.trans ((mul_le_mul_of_nonneg_left hsum_bd (Real.exp_pos 1).le).trans hfinal)

/- ## Main Reduction Theorem -/

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 →
    OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨C₁, P₀₁, X₁₁, hC₁, hH1⟩ ⟨C₂, P₀₂, X₁₂, hC₂, hH2⟩ ⟨C₃, P₀₃, X₁₃, hC₃, hH3⟩
  refine ⟨max (C₁ + C₂ + C₃) 160, max (max P₀₁ (max P₀₂ P₀₃)) 3,
    max (max X₁₁ (max X₁₂ X₁₃)) (Real.exp 1), by positivity,
    fun X P₁ Q₁ T hX hP₀ hlogQ hPQ hQX hT1 => ?_⟩
  intro S f hf1 hfm hfb M hM1 hMhyp
  have hX11 : X₁₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX12 : X₁₂ ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hX
  have hX13 : X₁₃ ≤ X :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hX
  have hXe : Real.exp 1 ≤ X := le_trans (le_max_right _ _) hX
  have hX1 : 1 ≤ X := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hXe
  have hX0 : 0 < X := by linarith
  have hP01 : P₀₁ ≤ P₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hP₀
  have hP02 : P₀₂ ≤ P₁ :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hP₀
  have hP03 : P₀₃ ≤ P₁ :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hP₀
  have hP3 : 3 ≤ P₁ := le_trans (le_max_right _ _) hP₀
  have hQ3 : 3 ≤ Q₁ := le_trans hP3 hPQ
  have hS_eq : S = typicalSet X P₁ Q₁ := by
    ext n
    simp only [S, typicalSet, activeScale, Pscale, Qscale, Set.mem_ofPred_eq, and_imp]
  rw [hS_eq]
  set C := max (C₁ + C₂ + C₃) 160
  set G : ℝ → ℝ := fun t =>
    ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊,
      (typicalSet X P₁ Q₁).indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2
  by_cases hTX : T ≤ X
  · -- Case `1 ≤ T ≤ X`: split `Ioc (-T) T` into `T1 ⊔ T2 ⊔ T3`
    have hI_pos : ∀ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, 0 < n := by
      intro n hn
      have : X ≤ n := le_trans (Nat.le_ceil X) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
      exact_mod_cast (show (0 : ℝ) < n by linarith)
    have hG_cont : Continuous G := (dirpoly_cont _ _ hI_pos).norm.pow 2
    have hG_int : IntegrableOn G (Set.Ioc (-T) T) := hG_cont.integrableOn_Ioc
    have hact1 : activeScale X Q₁ 1 := ⟨le_rfl, by simpa [Qscale] using hQX⟩
    have hunion : Set.Ioc (-T) T =
        (Set.Ioc (-T) T ∩ T1 P₁ Q₁ f) ∪
        ((Set.Ioc (-T) T ∩ T2 X P₁ Q₁ f) ∪ (Set.Ioc (-T) T ∩ T3 X P₁ Q₁ f)) := by
      ext t; simp only [Set.mem_union, Set.mem_inter_iff, T1, T2, T3, Set.mem_ofPred_eq]
      constructor
      · intro ht
        by_cases h1 : smallScale P₁ Q₁ f 1 t
        · exact Or.inl ⟨ht, h1⟩
        · by_cases h2 : ∃ j, activeScale X Q₁ j ∧ smallScale P₁ Q₁ f j t
          · exact Or.inr (Or.inl ⟨ht, h1, h2⟩)
          · push Not at h2
            exact Or.inr (Or.inr ⟨ht, h2⟩)
      · rintro (⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
    have hdisj12 : Disjoint (Set.Ioc (-T) T ∩ T1 P₁ Q₁ f)
        ((Set.Ioc (-T) T ∩ T2 X P₁ Q₁ f) ∪ (Set.Ioc (-T) T ∩ T3 X P₁ Q₁ f)) := by
      rw [Set.disjoint_left]
      rintro t ⟨_, h1⟩ (⟨_, hnot1, _⟩ | ⟨_, hall⟩)
      · exact hnot1 h1
      · exact hall 1 hact1 h1
    have hdisj23 : Disjoint (Set.Ioc (-T) T ∩ T2 X P₁ Q₁ f) (Set.Ioc (-T) T ∩ T3 X P₁ Q₁ f) := by
      rw [Set.disjoint_left]
      rintro t ⟨_, _, j, hj, hsj⟩ ⟨_, hall⟩
      exact hall j hj hsj
    have hm1 : MeasurableSet (Set.Ioc (-T) T ∩ T1 P₁ Q₁ f) :=
      measurableSet_Ioc.inter (measurableSet_T1 P₁ Q₁ f)
    have hm2 : MeasurableSet (Set.Ioc (-T) T ∩ T2 X P₁ Q₁ f) :=
      measurableSet_Ioc.inter (measurableSet_T2 X P₁ Q₁ f)
    have hm3 : MeasurableSet (Set.Ioc (-T) T ∩ T3 X P₁ Q₁ f) :=
      measurableSet_Ioc.inter (measurableSet_T3 X P₁ Q₁ f)
    have hsplit : ∫ t in (-T)..T, G t =
        (∫ t in Set.Ioc (-T) T ∩ T1 P₁ Q₁ f, G t) +
        (∫ t in Set.Ioc (-T) T ∩ T2 X P₁ Q₁ f, G t) +
        (∫ t in Set.Ioc (-T) T ∩ T3 X P₁ Q₁ f, G t) := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      conv_lhs => rw [hunion]
      rw [setIntegral_union hdisj12 (hm2.union hm3)
          (hG_int.mono_set Set.inter_subset_left)
          ((hG_int.mono_set Set.inter_subset_left).union (hG_int.mono_set Set.inter_subset_left)),
        setIntegral_union hdisj23 hm3
          (hG_int.mono_set Set.inter_subset_left) (hG_int.mono_set Set.inter_subset_left)]
      ring
    have hb1 := hH1 X P₁ Q₁ T hX11 hP01 hlogQ hPQ hQX hT1 hTX f hf1 hfm hfb
    have hb2 := hH2 X P₁ Q₁ T hX12 hP02 hlogQ hPQ hQX hT1 hTX f hf1 hfm hfb
    have hb3 := hH3 X P₁ Q₁ T hX13 hP03 hlogQ hPQ hQX hT1 hTX f hf1 hfm hfb M hM1 hMhyp
    have hEqS : ∀ (n : ℕ), (X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, 1 ≤ j →
        (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤ Real.exp (Real.sqrt (Real.log X)) →
        ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
          (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ p ∧
          (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j))) ↔
        n ∈ typicalSet X P₁ Q₁ := fun n => by
      simp only [typicalSet, activeScale, Pscale, Qscale, Set.mem_ofPred_eq, and_imp]
    have hS' : {n : ℕ | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, 1 ≤ j →
        (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤ Real.exp (Real.sqrt (Real.log X)) →
        ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
          (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ p ∧
          (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j))} =
        typicalSet X P₁ Q₁ := Set.ext hEqS
    dsimp only at hb1 hb2 hb3
    rw [hS'] at hb1 hb2 hb3
    have hb1' : ∫ t in Set.Ioc (-T) T ∩ T1 P₁ Q₁ f, G t ≤
        C₁ * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
          1 / Real.log X ^ (1 / 50 : ℝ)) := by
      refine (le_of_eq ?_).trans hb1
      exact setIntegral_congr_set (Filter.Eventually.of_forall fun t => by
        simp only [T1, smallScale, primeBlock, Hscale, Pscale, Qscale, ↓reduceIte,
          Nat.cast_one, one_pow, one_mul, Set.mem_inter_iff, Set.mem_setOf_eq, eq_iff_iff]
        refine and_congr_right fun _ => forall_congr' fun v => ?_
        have hcoef : -((1 / 6 : ℝ) - 1 / (24 * 1)) * (v : ℝ) /
            ((max 1 ⌈P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)⌉₊ : ℕ) : ℝ) =
            -(v : ℝ) / (8 * ((max 1 ⌈P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)⌉₊ : ℕ) : ℝ)) := by
          ring
        rw [hcoef])
    have hb2' : ∫ t in Set.Ioc (-T) T ∩ T2 X P₁ Q₁ f, G t ≤
        C₂ * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
          1 / Real.log X ^ (1 / 50 : ℝ)) := by
      refine (le_of_eq ?_).trans hb2
      exact setIntegral_congr_set (Filter.Eventually.of_forall fun t => by
        simp only [T2, activeScale, smallScale, primeBlock, Hscale, Pscale, Qscale, and_assoc, eq_iff_iff]
        rfl)
    have hb3' : ∫ t in Set.Ioc (-T) T ∩ T3 X P₁ Q₁ f, G t ≤
        C₃ * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
          Real.exp (-M) * M + 1 / Real.log X ^ (1 / 50 : ℝ)) := by
      refine (le_of_eq ?_).trans hb3
      exact setIntegral_congr_set (Filter.Eventually.of_forall fun t => by
        simp only [T3, activeScale, smallScale, primeBlock, Hscale, Pscale, Qscale, and_imp, eq_iff_iff]
        rfl)
    clear hb1 hb2 hb3
    have hb1 := hb1'
    have hb2 := hb2'
    have hb3 := hb3'
    have hfac0 : 0 ≤ T / (X / Q₁) + 1 := by positivity
    have hlogX_pos : 0 < Real.log X := by
      have : 1 ≤ Real.log X := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hXe
      linarith
    have hlogQ_pos : 0 < Real.log Q₁ := Real.log_pos (by linarith)
    have hterm_pos : 0 ≤ Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
        Real.exp (-M) * M + 1 / Real.log X ^ (1 / 50 : ℝ) := by positivity
    have heM0 : 0 ≤ Real.exp (-M) * M := by positivity
    have hC_ge : C₁ + C₂ + C₃ ≤ C := le_max_left _ _
    rw [hsplit]
    have hsum_le :
        (∫ t in Set.Ioc (-T) T ∩ T1 P₁ Q₁ f, G t) +
        (∫ t in Set.Ioc (-T) T ∩ T2 X P₁ Q₁ f, G t) +
        (∫ t in Set.Ioc (-T) T ∩ T3 X P₁ Q₁ f, G t) ≤
        (C₁ + C₂ + C₃) * (T / (X / Q₁) + 1) *
          (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + Real.exp (-M) * M +
            1 / Real.log X ^ (1 / 50 : ℝ)) := by
      have h1' : ∫ t in Set.Ioc (-T) T ∩ T1 P₁ Q₁ f, G t ≤
          C₁ * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
            Real.exp (-M) * M + 1 / Real.log X ^ (1 / 50 : ℝ)) := by
        refine hb1.trans ?_
        have := mul_le_mul_of_nonneg_left (show Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
            1 / Real.log X ^ (1 / 50 : ℝ) ≤
            Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + Real.exp (-M) * M +
              1 / Real.log X ^ (1 / 50 : ℝ) by linarith) (mul_nonneg hC₁.le hfac0)
        linarith
      have h2' : ∫ t in Set.Ioc (-T) T ∩ T2 X P₁ Q₁ f, G t ≤
          C₂ * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
            Real.exp (-M) * M + 1 / Real.log X ^ (1 / 50 : ℝ)) := by
        refine hb2.trans ?_
        have := mul_le_mul_of_nonneg_left (show Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
            1 / Real.log X ^ (1 / 50 : ℝ) ≤
            Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + Real.exp (-M) * M +
              1 / Real.log X ^ (1 / 50 : ℝ) by linarith) (mul_nonneg hC₂.le hfac0)
        linarith
      linarith
    exact hsum_le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC_ge hfac0) hterm_pos)
  · -- Case `T > X`: completely discharged by the Mean Value Theorem
    have hXT : X < T := lt_of_not_ge hTX
    have ha_bd : ∀ n, ‖(typicalSet X P₁ Q₁).indicator f n‖ ≤ 1 := fun n => by
      by_cases hn : n ∈ typicalSet X P₁ Q₁ <;> simp [Set.indicator, hn, hfb n]
    have hmvt := mvt_dirpoly X T hX1 (by linarith) ((typicalSet X P₁ Q₁).indicator f) ha_bd
    have hlogQ1 : 1 ≤ Real.log Q₁ := by
      have : Real.exp 1 ≤ Q₁ := by linarith [Real.exp_one_lt_d9]
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
    have hlogQ_rpow : 1 ≤ Real.log Q₁ ^ (1 / 3 : ℝ) := Real.one_le_rpow hlogQ1 (by norm_num)
    have hQ_dom : 1 ≤ Q₁ * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
      have hP_le_Q : P₁ ^ (1 / 12 : ℝ) ≤ Q₁ := by
        calc P₁ ^ (1 / 12 : ℝ) ≤ P₁ ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = P₁ := Real.rpow_one P₁
          _ ≤ Q₁ := hPQ
      have h1 : 1 ≤ Q₁ / P₁ ^ (1 / 12 : ℝ) := (one_le_div (by positivity)).mpr hP_le_Q
      calc (1 : ℝ) ≤ Q₁ / P₁ ^ (1 / 12 : ℝ) := h1
        _ ≤ (Q₁ / P₁ ^ (1 / 12 : ℝ)) * Real.log Q₁ ^ (1 / 3 : ℝ) :=
            le_mul_of_one_le_right (by positivity) hlogQ_rpow
        _ = Q₁ * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by ring
    have hTX1 : T / X + 1 ≤ 2 * (T / X) := by
      have : 1 ≤ T / X := (one_le_div hX0).mpr hXT.le
      linarith
    have hlogX_pos : 0 < Real.log X := by
      have : 1 ≤ Real.log X := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hXe
      linarith
    have hC160 : (160 : ℝ) ≤ C := le_max_right _ _
    have h1 : 80 * (T / X + 1) ≤ 160 * (T / X) := by linarith
    have h2 : 160 * (T / X) ≤
        160 * (T / (X / Q₁)) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hQ_dom (show (0 : ℝ) ≤ 160 * (T / X) by positivity)
      have heq : 160 * (T / X) * (Q₁ * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ))) =
          160 * (T / (X / Q₁)) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
        field_simp
      linarith
    have h3 : 160 * (T / (X / Q₁)) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) ≤
        C * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
          Real.exp (-M) * M + 1 / Real.log X ^ (1 / 50 : ℝ)) := by
      have hfa : 160 * (T / (X / Q₁)) ≤ C * (T / (X / Q₁) + 1) := by
        have hpos : 0 ≤ T / (X / Q₁) := by positivity
        nlinarith
      have hfb' : Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) ≤
          Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + Real.exp (-M) * M +
            1 / Real.log X ^ (1 / 50 : ℝ) := by
        have : 0 ≤ Real.exp (-M) * M := by positivity
        have : 0 ≤ 1 / Real.log X ^ (1 / 50 : ℝ) := by positivity
        linarith
      exact mul_le_mul hfa hfb' (by positivity) (by positivity)
    exact hmvt.trans (h1.trans (h2.trans h3))

end OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
