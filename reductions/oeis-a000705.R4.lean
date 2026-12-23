import OMAStatements.S_oeis_a000705

-- Credit: @zainhash.
/-!
A simultaneous divisor-count jump at distinct primes is the only obstruction to
the prime-ratio law. For fixed primes we prove there is at most one positive
price at which both jump. The two odd centered levels satisfy a near-power
rounding test, and each level above one has a prime factor outside the bases
in the product of its numerator and denominator.

The two residual statements are separator problems in integer powers. One has
a nonzero determinant of outside prime valuations. The other has a specific
short multiplicative relation. In the latter case each lower level above two gives
a finite search bound. Levels two through thirty-two are excluded. Larger
levels require opposite prime coefficients in the short relation. These alternatives are decidable at prescribed
levels and primes from their factorizations. The six-exponentials theorem and
the 171-row Farey certificate are proved within this file.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-459833.lean (via LTS Wiki). Original notices below.
/-!
We bound the count in https://mathoverflow.net/questions/459833 by choosing
two prime coordinates that distinguish the positive rational ratios. This
adapts Lucia's observation and Joshua Stucky's argument for integers with
rational powers in https://mathoverflow.net/a/460643.

The implementation of the Six Exponentials Theorem is excerpted from
`proofs/ColossallyAbundantNumber.alaoglu_erdos_prime_or_semiprime_ratio.lean`.
The following notice credits the authors and pinned Lean port of that library.
-/

/-
Ported from an existing public Lean proof; the mathematics and the Lean proof are the original author's.
Original: https://github.com/ChironTheCentaur/rh-lab-ca-maximizers/blob/eabb6173b6271ce4b6ca91c92caab5adb5d44060/CARatiosFC/Ratio.lean  (theorem alaoglu_erdos_prime_or_semiprime_ratio)
Original author: Sky (GitHub: ChironTheCentaur)   Licence: Apache-2.0 (LICENSE)
The six exponentials theorem it uses is vendored in that repo from carlok/six-exponentials-lean (commit
b42d65be65fc4e4a7cea3ba965aabea8f1df8028), Copyright (c) 2026 Carlo Perassi, Apache-2.0 (LICENSE.six-exponentials).
Submitted to lefttosolve.com by @senamakel; ported to Lean v4.33.1 / formal-conjectures 9097e2f.
Changes: flattened SixExponentials/Basic/*.lean (eleven files, in dependency order), CARatiosFC/SixExpPrimes.lean, CARatiosFC/Local.lean, CARatiosFC/Defs.lean and CARatiosFC/Ratio.lean into one file under namespace OMAPort_CA; removed the module-system lines
(module, public import, public section); replaced attribute [local instance] Matrix.seminormedAddCommGroup by a let
inside the proof of siegel_entrywise; renamed lemmas to their names at the older Mathlib (ite_eq_left/right to
if_pos/if_neg, dite_eq_left/right to dif_pos/dif_neg, prod_le_prod0 to prod_le_prod, Nat.factorization_prod_pow_eq_self
to Nat.prod_pow_factorization_eq_self); dropped the non-vacuity check tie_two from Local.lean; the final theorem is
stated as OMA.solution and applied to the original theorem.
-/

/-
NOTICE of the original package (retained as required by Apache-2.0, section 4(d)):

ColossallyAbundantMaximizers (standalone package)
Copyright 2026 Sky (GitHub: ChironTheCentaur)

The original work in this package (CARatiosFC/, LeanClassics/, ColossallyAbundantMaximizers.lean, check.py,
AxiomAudit.lean, PlantedSorry.lean, controls/) is licensed under the Apache License, Version 2.0 (see LICENSE).

SixExponentials.lean and SixExponentials/Basic/*.lean are copied byte for byte from carlok/six-exponentials-lean,
commit b42d65be65fc4e4a7cea3ba965aabea8f1df8028, Copyright (c) 2026 Carlo Perassi, licensed under the Apache License,
Version 2.0 (see LICENSE.six-exponentials; provenance in vendor/SOURCE.txt, hashes in vendor/SHA256SUMS).

The definitions in CARatiosFC/Defs.lean and the statements of encard_colossallyAbundant_maximizers_le_four
(CARatiosFC/Maximizers.lean) and alaoglu_erdos_prime_or_semiprime_ratio (CARatiosFC/Ratio.lean) are copied verbatim
from google-deepmind/formal-conjectures (FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean, commit ea8e3e19),
Copyright The Formal Conjectures Authors, licensed under the Apache License, Version 2.0.
-/

namespace OMAPort_CA


open Complex Finset

/- ===== SixExponentials/Basic/cauchy_estimate_with_zeros.lean ===== -/
/-
Origin: `Diaz/Mirror/cauchy_estimate_with_zeros.lean` in https://github.com/carlok/diaz-modulus-lean
(commit edb9c5b92df0935ed6834e1d965fe9c18cfa21bb), Apache-2.0.

Copied verbatim except for what the Lean module system needs (`module`, `public import`,
`public section`) and the renames of the import paths and of the namespaces
`Diaz`, `SX`, `Transcendence` to `SixExponentials`, `SixExponentials.SX`,
`SixExponentials.Transcendence`. The header of the origin file follows; the paths it
names are in diaz-modulus-lean.

Mirrored from Prove2Me: `FourExp.cauchy_estimate_with_zeros`.

Ported mechanically from the accepted submission archived as
`archive/prove2me/FourExp.cauchy_estimate_with_zeros__b133f53b.lean`. Statement and proof are the platform's; only
imports, namespaces and the theorem's name were rewritten.
Names and spellings that changed between the platform's Mathlib revision and the one
pinned here were updated to match, and proof steps that became no-ops there were
dropped; the mathematics is unchanged.
-/



namespace SixExponentials

open Finset Metric

namespace FourExpCauchy

lemma order_sub_self (a : ℂ) : analyticOrderAt (· - a) a = 1 := by
  have := analyticOrderAt_centeredMonomial (n := 1) (z₀ := a)
  simp_all [pow_one]

lemma order_sub_of_ne {a b : ℂ} (h : b ≠ a) : analyticOrderAt (· - a) b = 0 :=
  analyticOrderAt_eq_zero.2 (Or.inr (by simp [sub_eq_zero, h]))

/-- Divide out one zero of an entire function with `dslope`. -/
lemma peel_one (F : ℂ → ℂ) (hF : Differentiable ℂ F) (a : ℂ) (ha : F a = 0) :
    Differentiable ℂ (dslope F a) ∧ ∀ z, F z = (z - a) * dslope F a z := by
  refine ⟨?_, fun z => ?_⟩
  · exact differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope (s := Set.univ) (f := F) (c := a) Filter.univ_mem).2
        hF.differentiableOn)
  · have h := sub_smul_dslope F a z
    simp only [smul_eq_mul, ha, sub_zero] at h
    exact h.symm

/-- Divide out a zero of order at least `k`, keeping the orders at every other point. -/
lemma peel (a : ℂ) : ∀ (k : ℕ) (F : ℂ → ℂ), Differentiable ℂ F → (k : ℕ∞) ≤ analyticOrderAt F a →
    ∃ D : ℂ → ℂ, Differentiable ℂ D ∧ (∀ z, F z = (z - a) ^ k * D z) ∧
      ∀ b, b ≠ a → analyticOrderAt D b = analyticOrderAt F b
  | 0, F, hF, _ => ⟨F, hF, fun z => by simp, fun _ _ => rfl⟩
  | k + 1, F, hF, hk => by
    have hFa : F a = 0 := by
      have h0 : analyticOrderAt F a ≠ 0 := by
        intro h
        rw [h] at hk
        simp at hk
      exact (analyticOrderAt_ne_zero.1 h0).2
    obtain ⟨hD1, hfac⟩ := peel_one F hF a hFa
    have hFeq : F = (· - a) * dslope F a := funext fun z => hfac z
    have hord : ∀ b, analyticOrderAt F b
        = analyticOrderAt (· - a) b + analyticOrderAt (dslope F a) b := by
      intro b
      conv_lhs => rw [hFeq]
      exact analyticOrderAt_mul (analyticAt_id.sub analyticAt_const) (hD1.analyticAt b)
    have hk' : (k : ℕ∞) ≤ analyticOrderAt (dslope F a) a := by
      have h1 := hord a
      rw [order_sub_self] at h1
      rw [h1] at hk
      generalize analyticOrderAt (dslope F a) a = x at hk ⊢
      induction x using ENat.recTopCoe with
      | top => simp
      | coe x =>
        norm_cast at hk ⊢
        omega
    obtain ⟨D, hD, hfacD, hordD⟩ := peel a k (dslope F a) hD1 hk'
    refine ⟨D, hD, fun z => by rw [hfac z, hfacD z]; ring, fun b hb => ?_⟩
    rw [hordD b hb, hord b, order_sub_of_ne hb, zero_add]

/-- An entire function is divisible by the polynomial carrying its zeros on a finite set. -/
lemma factor (S : Finset ℂ) : ∀ (n : ℂ → ℕ) (F : ℂ → ℂ), Differentiable ℂ F →
    (∀ a ∈ S, (n a : ℕ∞) ≤ analyticOrderAt F a) →
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z, F z = (∏ a ∈ S, (z - a) ^ n a) * G z := by
  induction S using Finset.induction_on with
  | empty => intro n F hF _; exact ⟨F, hF, fun z => by simp⟩
  | insert a S haS ih =>
    intro n F hF hn
    obtain ⟨D, hD, hfac, hord⟩ := peel a (n a) F hF (hn a (mem_insert_self a S))
    obtain ⟨G, hG, hfacG⟩ := ih n D hD (fun b hb => by
      rw [hord b (fun h => haS (h ▸ hb))]
      exact hn b (mem_insert_of_mem hb))
    exact ⟨G, hG, fun z => by rw [hfac z, hfacG z, prod_insert haS]; ring⟩

end FourExpCauchy

theorem cauchy_estimate_with_zeros
    (F : ℂ → ℂ) (hF : Differentiable ℂ F) (c : ℂ) (ρ R M : ℝ) (hρ : 0 ≤ ρ) (hR : ρ + 1 < R)
    (S : Finset ℂ) (hS : ∀ z ∈ S, ‖z - c‖ ≤ ρ)
    (hM : ∀ z : ℂ, ‖z - c‖ = R → ‖F z‖ ≤ M) (s : ℕ) :
    ‖iteratedDeriv s F c‖
      ≤ (s.factorial : ℝ) * (R / (R - 1)) * ((ρ + 1) / (R - ρ)) ^ (∑ z ∈ S, analyticOrderNatAt F z) * M := by
  obtain ⟨G, hG, hfac⟩ := FourExpCauchy.factor S (analyticOrderNatAt F) F hF (fun a _ => by
    unfold analyticOrderNatAt
    generalize analyticOrderAt F a = x
    induction x using ENat.recTopCoe <;> simp)
  set N := ∑ z ∈ S, analyticOrderNatAt F z with hN
  have hR0 : 0 < R := by linarith
  have hRρ : 0 < R - ρ := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (c + R) (by simp [abs_of_pos hR0]))
  -- On the sphere of radius `R` every factor `z - a` has norm at least `R - ρ`.
  have hGsphere : ∀ z : ℂ, ‖z - c‖ = R → ‖G z‖ ≤ M / (R - ρ) ^ N := by
    intro z hz
    have hP : (R - ρ) ^ N ≤ ‖∏ a ∈ S, (z - a) ^ analyticOrderNatAt F a‖ := by
      rw [norm_prod, hN, ← prod_pow_eq_pow_sum]
      refine prod_le_prod (fun _ _ => pow_nonneg hRρ.le _) (fun a ha => ?_)
      rw [norm_pow]
      apply pow_le_pow_left₀ hRρ.le
      have h1 := norm_sub_norm_le (z - c) (a - c)
      rw [show z - c - (a - c) = z - a by ring] at h1
      linarith [hS a ha]
    rw [le_div_iff₀ (pow_pos hRρ N)]
    calc ‖G z‖ * (R - ρ) ^ N
        ≤ ‖G z‖ * ‖∏ a ∈ S, (z - a) ^ analyticOrderNatAt F a‖ :=
          mul_le_mul_of_nonneg_left hP (norm_nonneg _)
      _ = ‖F z‖ := by rw [hfac z, norm_mul, mul_comm]
      _ ≤ M := hM z hz
  -- Maximum principle for `G` on the disc of radius `R`.
  have hGball : ∀ w : ℂ, ‖w - c‖ ≤ R → ‖G w‖ ≤ M / (R - ρ) ^ N := by
    intro w hw
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hG.diffContOnCl
      (fun y hy => hGsphere y (by
        rw [frontier_ball _ hR0.ne'] at hy
        simpa [mem_sphere_iff_norm] using hy))
      (by rw [closure_ball _ hR0.ne', mem_closedBall_iff_norm]; exact hw)
  -- On the unit sphere every factor `z - a` has norm at most `ρ + 1`.
  have hFsmall : ∀ z ∈ sphere c 1, ‖F z‖ ≤ ((ρ + 1) / (R - ρ)) ^ N * M := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    have hP : ‖∏ a ∈ S, (z - a) ^ analyticOrderNatAt F a‖ ≤ (ρ + 1) ^ N := by
      rw [norm_prod, hN, ← prod_pow_eq_pow_sum]
      refine prod_le_prod (fun _ _ => norm_nonneg _) (fun a ha => ?_)
      rw [norm_pow]
      apply pow_le_pow_left₀ (norm_nonneg _)
      have h1 := norm_sub_le (z - c) (a - c)
      rw [show z - c - (a - c) = z - a by ring] at h1
      linarith [hS a ha]
    have hGz := hGball z (by rw [hz]; linarith)
    calc ‖F z‖ = ‖∏ a ∈ S, (z - a) ^ analyticOrderNatAt F a‖ * ‖G z‖ := by
          rw [hfac z, norm_mul]
      _ ≤ (ρ + 1) ^ N * (M / (R - ρ) ^ N) :=
          mul_le_mul hP hGz (norm_nonneg _) (pow_nonneg (by linarith) _)
      _ = ((ρ + 1) / (R - ρ)) ^ N * M := by rw [div_pow]; ring
  -- Cauchy's estimate on the unit circle; the factor `R / (R - 1) ≥ 1` is slack.
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le s one_pos
    hF.diffContOnCl hFsmall
  simp only [one_pow, div_one] at hC
  have hRR : 1 ≤ R / (R - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hK : 0 ≤ ((ρ + 1) / (R - ρ)) ^ N * M :=
    mul_nonneg (pow_nonneg (div_nonneg (by linarith) hRρ.le) _) hM0
  have hf : (0 : ℝ) ≤ s.factorial := by positivity
  calc ‖iteratedDeriv s F c‖ ≤ s.factorial * (((ρ + 1) / (R - ρ)) ^ N * M) := hC
    _ = s.factorial * 1 * (((ρ + 1) / (R - ρ)) ^ N * M) := by ring
    _ ≤ s.factorial * (R / (R - 1)) * (((ρ + 1) / (R - ρ)) ^ N * M) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRR hf) hK
    _ = s.factorial * (R / (R - 1)) * ((ρ + 1) / (R - ρ)) ^ N * M := by ring

end SixExponentials

/- ===== SixExponentials/Basic/expPoly_grid_estimate.lean ===== -/
/-
Origin: `Diaz/Mirror/expPoly_grid_estimate.lean` in https://github.com/carlok/diaz-modulus-lean
(commit edb9c5b92df0935ed6834e1d965fe9c18cfa21bb), Apache-2.0.

Copied verbatim except for what the Lean module system needs (`module`, `public import`,
`public section`) and the renames of the import paths and of the namespaces
`Diaz`, `SX`, `Transcendence` to `SixExponentials`, `SixExponentials.SX`,
`SixExponentials.Transcendence`. The header of the origin file follows; the paths it
names are in diaz-modulus-lean.

Mirrored from Prove2Me: `Transcendence.expPoly_grid_estimate`.

Ported mechanically from the accepted submission archived as
`archive/prove2me/Transcendence.expPoly_grid_estimate__a1309f19.lean`. Statement and proof are the platform's; only
imports, namespaces and the theorem's name were rewritten.
-/



namespace SixExponentials.Transcendence

/-
# A Cauchy estimate for an exponential polynomial on a grid

Let `F(z) = ∑ c_k z^(e_k) e^(ω_k z)` vanish to order `n` at every point `∑ m'_j y_j` with
`m'_j < t_j`. These `∏ t_j` points are distinct, since the `y_j` are `ℚ`-linearly independent, and
they lie within `ρ = ∑ A_j |y_j|` of the target `w = ∑ m_j y_j` (`m_j < A_j`). On the circle of
radius `R = (ρ + 1) u` about `w` we have `|z| ≤ Z`, so `|F(z)| ≤ (∑ |c_k|) Z^E e^(W Z)`. The Cauchy
estimate with zeros bounds `|F⁽ʳ⁾(w)|` by `r! · R/(R - 1) · ((ρ + 1)/(R - ρ))^(n ∏ t_j)` times this
maximum, and for `u ≥ 2` we have `R/(R - 1) ≤ 2` and `(ρ + 1)/(R - ρ) ≤ 1/(u - 1)`.
-/

theorem expPoly_grid_estimate {ι κ : Type*} [Fintype ι] (y : ι → ℂ)
    (hy : LinearIndependent ℚ y) (s : Finset κ) (c ω : κ → ℂ) (e : κ → ℕ) (F : ℂ → ℂ)
    (hF : ∀ z, F z = ∑ k ∈ s, c k * z ^ e k * Complex.exp (ω k * z))
    (W : ℝ) (E : ℕ) (hω : ∀ k ∈ s, ‖ω k‖ ≤ W) (he : ∀ k ∈ s, e k ≤ E)
    (t A : ι → ℕ) (htA : ∀ j, t j ≤ A j) (n : ℕ)
    (hvan : ∀ m : ι → ℕ, (∀ j, m j < t j) → ∀ i < n,
      iteratedDeriv i F (∑ j, (m j : ℂ) * y j) = 0)
    (u Z : ℝ) (hu : 2 ≤ u) (hZ : (∑ j, (A j : ℝ) * ‖y j‖ + 1) * (u + 1) ≤ Z)
    (m : ι → ℕ) (hm : ∀ j, m j < A j) (r : ℕ) :
    ‖iteratedDeriv r F (∑ j, (m j : ℂ) * y j)‖
      ≤ (r.factorial : ℝ) * 2 * (1 / (u - 1)) ^ ((∏ j, t j) * n) *
        ((∑ k ∈ s, ‖c k‖) * Z ^ E * Real.exp (W * Z)) := by
  classical
  have hFd : Differentiable ℂ F := by
    rw [show F = fun z => ∑ k ∈ s, c k * z ^ e k * Complex.exp (ω k * z) from funext hF]
    fun_prop
  set ρ : ℝ := ∑ j, (A j : ℝ) * ‖y j‖ with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  -- the lattice points `∑ m' j * y j`, `m' j < t j`, are pairwise distinct
  set P : Finset ℂ := (Fintype.piFinset fun j => Finset.range (t j)).image
    (fun m' : ι → ℕ => ∑ j, (m' j : ℂ) * y j) with hP
  have hcard : P.card = ∏ j, t j := by
    rw [hP, Finset.card_image_of_injective, Fintype.card_piFinset]
    · simp
    intro a b hab
    have := hy.fintypeLinearCombination_injective (a₁ := fun j => (a j : ℚ))
      (a₂ := fun j => (b j : ℚ)) (by simpa [Fintype.linearCombination_apply, Rat.smul_def] using hab)
    funext j; exact_mod_cast congrFun this j
  -- every point of the grid is within `ρ` of the target
  have hdist : ∀ m' : ι → ℕ, (∀ j, m' j < A j) →
      ‖∑ j, (m' j : ℂ) * y j - ∑ j, (m j : ℂ) * y j‖ ≤ ρ := by
    intro m' hm'
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← sub_mul, norm_mul, show (m' j : ℂ) - (m j : ℂ) = (((m' j : ℝ) - (m j : ℝ) : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
    have a1 : (m' j : ℝ) < A j := by exact_mod_cast hm' j
    have a2 : (m j : ℝ) < A j := by exact_mod_cast hm j
    exact mul_le_mul_of_nonneg_right (abs_sub_le_iff.2 ⟨by linarith [(m j).cast_nonneg (α := ℝ)],
      by linarith [(m' j).cast_nonneg (α := ℝ)]⟩) (norm_nonneg _)
  have hw : ‖∑ j, (m j : ℂ) * y j‖ ≤ ρ := by
    simpa using hdist (fun _ => 0) fun j => (Nat.zero_le _).trans_lt (hm j)
  -- the bound on the circle of radius `(ρ + 1) * u` around the target
  have hZ1 : 1 ≤ Z := by nlinarith
  have hM : ∀ z : ℂ, ‖z - ∑ j, (m j : ℂ) * y j‖ = (ρ + 1) * u →
      ‖F z‖ ≤ (∑ k ∈ s, ‖c k‖) * Z ^ E * Real.exp (W * Z) := by
    intro z hz
    have hzZ : ‖z‖ ≤ Z := by
      have := norm_le_insert' z (∑ j, (m j : ℂ) * y j)
      nlinarith
    rw [hF, Finset.sum_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_exp]
    gcongr
    · exact (pow_le_pow_left₀ (norm_nonneg _) hzZ _).trans (pow_le_pow_right₀ hZ1 (he k hk))
    · exact (Complex.re_le_norm _).trans (by
        rw [norm_mul]; exact mul_le_mul (hω k hk) hzZ (norm_nonneg _) ((norm_nonneg _).trans (hω k hk)))
  -- the target and the grid; every grid point is a zero of order at least `n`
  set w : ℂ := ∑ j, (m j : ℂ) * y j with hwdef
  set R : ℝ := (ρ + 1) * u with hR
  have hPw : ∀ z ∈ P, ‖z - w‖ ≤ ρ := fun z hz => by
    obtain ⟨m', hm', rfl⟩ := Finset.mem_image.1 hz
    exact hdist m' fun j => ((by simpa using Fintype.mem_piFinset.1 hm' j) : m' j < t j).trans_le (htA j)
  have hM0 : 0 ≤ (∑ k ∈ s, ‖c k‖) * Z ^ E * Real.exp (W * Z) := by
    have : 0 ≤ Z ^ E := pow_nonneg (by linarith) _
    positivity
  by_cases hF0 : F = 0
  · rw [hF0, iteratedDeriv_const_zero, norm_zero]
    have : 0 ≤ 1 / (u - 1) := div_nonneg zero_le_one (by linarith)
    positivity
  have hle : P.card * n ≤ ∑ z ∈ P, analyticOrderNatAt F z := by
    rw [← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun z hz => ?_
    obtain ⟨m', hm', rfl⟩ := Finset.mem_image.1 hz
    have h1 := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hFd.analyticAt _)).2
      (hvan m' fun j => by simpa using Fintype.mem_piFinset.1 hm' j)
    rw [← Nat.cast_analyticOrderNatAt fun h => hF0
      ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero _ fun u => hFd.analyticAt u).1 h)] at h1
    exact_mod_cast h1
  -- the Cauchy estimate on the circle of radius `R = (ρ + 1) u` around the target
  have key := SixExponentials.cauchy_estimate_with_zeros F hFd w ρ R _ hρ0 (by nlinarith) P hPw hM r
  refine key.trans ?_
  have h1 : R / (R - 1) ≤ 2 := by rw [div_le_iff₀ (by nlinarith)]; nlinarith
  have h2 : (ρ + 1) / (R - ρ) ≤ 1 / (u - 1) := by
    rw [div_le_div_iff₀ (by nlinarith) (by linarith)]; nlinarith
  have h3 : 0 ≤ (ρ + 1) / (R - ρ) := div_nonneg (by positivity) (by nlinarith)
  have h4 : (ρ + 1) / (R - ρ) ≤ 1 := h2.trans (by rw [div_le_one (by linarith)]; linarith)
  rw [← hcard]
  calc _ ≤ (r.factorial : ℝ) * 2 * ((ρ + 1) / (R - ρ)) ^ (P.card * n) *
        ((∑ k ∈ s, ‖c k‖) * Z ^ E * Real.exp (W * Z)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
          (pow_le_pow_of_le_one h3 h4 hle) (by positivity) (by positivity)) hM0
    _ ≤ _ := by gcongr

end SixExponentials.Transcendence

/- ===== SixExponentials/Basic/exists_denom_house_monomial_le.lean ===== -/
/-
Origin: `Diaz/Mirror/exists_denom_house_monomial_le.lean` in https://github.com/carlok/diaz-modulus-lean
(commit edb9c5b92df0935ed6834e1d965fe9c18cfa21bb), Apache-2.0.

Copied verbatim except for what the Lean module system needs (`module`, `public import`,
`public section`) and the renames of the import paths and of the namespaces
`Diaz`, `SX`, `Transcendence` to `SixExponentials`, `SixExponentials.SX`,
`SixExponentials.Transcendence`. The header of the origin file follows; the paths it
names are in diaz-modulus-lean.

Mirrored from Prove2Me: `Transcendence.exists_denom_house_monomial_le`.

Ported mechanically from the accepted submission archived as
`archive/prove2me/Transcendence.exists_denom_house_monomial_le__1e823e1b.lean`. Statement and proof are the platform's; only
imports, namespaces and the theorem's name were rewritten.
-/



namespace SixExponentials.Transcendence

/-
# A common denominator with a house bound for monomials

Since `K` is algebraic over `ℤ`, one non-zero integer `b` makes every `b θᵢ` an algebraic integer.
If `∑ eᵢ ≤ E`, then `b ^ E ∏ θᵢ ^ eᵢ = b ^ (E - ∑ eᵢ) ∏ (b θᵢ) ^ eᵢ` is an algebraic integer, and as
the house is submultiplicative, its house is at most `H ^ E` for `H = 1 + house b + ∑ house (b θᵢ)`.
-/

open NumberField

namespace S7W4_exists_denom_house_monomial_le

/-- The house of a finite indexed product is at most the product of the houses. -/
lemma house_prod_le' {K ι : Type*} [Field K] [NumberField K] (s : Finset ι) (f : ι → K) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  simpa only [house, map_prod] using Finset.norm_prod_le s (fun i => canonicalEmbedding K (f i))

end S7W4_exists_denom_house_monomial_le

open S7W4_exists_denom_house_monomial_le in
theorem exists_denom_house_monomial_le {K ι : Type*} [Field K] [NumberField K] [Fintype ι]
    (θ : ι → K) : ∃ b : K, b ≠ 0 ∧ IsIntegral ℤ b ∧ ∃ H : ℝ, 1 ≤ H ∧ ∀ (e : ι → ℕ) (E : ℕ),
      ∑ i, e i ≤ E → IsIntegral ℤ (b ^ E * ∏ i, θ i ^ e i) ∧ house (b ^ E * ∏ i, θ i ^ e i) ≤ H ^ E := by
  classical
  -- a non-zero integer clearing the denominators of all the `θ i`
  have : Algebra.IsAlgebraic ℤ K := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance
  obtain ⟨y, hy0, hy⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (Finset.univ.image θ)
  obtain ⟨b, hb0, hb, hbθ⟩ : ∃ b : K, b ≠ 0 ∧ IsIntegral ℤ b ∧ ∀ i, IsIntegral ℤ (b * θ i) :=
    ⟨y, Int.cast_ne_zero.mpr hy0, isIntegral_intCast y, fun i => by
      simpa only [zsmul_eq_mul] using hy (θ i) (Finset.mem_image_of_mem θ (Finset.mem_univ i))⟩
  -- one constant bounding `1`, `house b` and every `house (b * θ i)`
  set H : ℝ := 1 + house b + ∑ i, house (b * θ i) with hH
  have hs : 0 ≤ ∑ i, house (b * θ i) := Finset.sum_nonneg fun i _ => house_nonneg _
  have hH1 : 1 ≤ H := by linarith [house_nonneg b]
  have hHb : house b ≤ H := by linarith
  have hHθ (i : ι) : house (b * θ i) ≤ H := by
    linarith [house_nonneg b,
      Finset.single_le_sum (fun j _ => house_nonneg (b * θ j)) (Finset.mem_univ i)]
  have hpow (x : K) (h : house x ≤ H) (n : ℕ) : house (x ^ n) ≤ H ^ n := by
    simpa only [house, map_pow] using (norm_pow_le _ n).trans (pow_le_pow_left₀ (norm_nonneg _) h n)
  refine ⟨b, hb0, hb, H, hH1, fun e E hE => ?_⟩
  -- distribute the denominator over the monomial
  have key : b ^ E * ∏ i, θ i ^ e i = b ^ (E - ∑ i, e i) * ∏ i, (b * θ i) ^ e i := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hE]
  rw [key]
  refine ⟨(hb.pow _).mul (IsIntegral.prod _ fun i _ => (hbθ i).pow _), ?_⟩
  calc house (b ^ (E - ∑ i, e i) * ∏ i, (b * θ i) ^ e i)
      ≤ house (b ^ (E - ∑ i, e i)) * ∏ i, house ((b * θ i) ^ e i) :=
        (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left (house_prod_le' _ _) (house_nonneg _))
    _ ≤ H ^ (E - ∑ i, e i) * ∏ i, H ^ e i := by
        -- written as norms, all the factors are visibly non-negative
        simp only [house]
        gcongr with i
        exacts [hpow b hHb _, hpow _ (hHθ i) _]
    _ = H ^ E := by rw [Finset.prod_pow_eq_pow_sum, ← pow_add, Nat.sub_add_cancel hE]

end SixExponentials.Transcendence

/- ===== SixExponentials/Basic/liouville_house.lean ===== -/
/-
Origin: `Diaz/Mirror/liouville_house.lean` in https://github.com/carlok/diaz-modulus-lean
(commit edb9c5b92df0935ed6834e1d965fe9c18cfa21bb), Apache-2.0.

Copied verbatim except for what the Lean module system needs (`module`, `public import`,
`public section`) and the renames of the import paths and of the namespaces
`Diaz`, `SX`, `Transcendence` to `SixExponentials`, `SixExponentials.SX`,
`SixExponentials.Transcendence`. The header of the origin file follows; the paths it
names are in diaz-modulus-lean.

Mirrored from Prove2Me: `Transcendence.liouville_house`.

Ported mechanically from the accepted submission archived as
`archive/prove2me/Transcendence.liouville_house__74580a12.lean`. Statement and proof are the platform's; only
imports, namespaces and the theorem's name were rewritten.
-/



namespace SixExponentials.Transcendence

open NumberField

-- Liouville's inequality in house form, with an integer denominator: `N(cα)` is a nonzero
-- integer, and `|N(cα)| ≤ ‖σ(cα)‖ · house(cα)^(d-1)` (Mathlib's `norm_norm_le_norm_mul_house_pow`).
theorem liouville_house {K : Type*} [Field K] [NumberField K] {α : K} (hα : α ≠ 0)
    {c : ℤ} (hc : c ≠ 0) (hcα : IsIntegral ℤ ((c : K) * α)) (σ : K →+* ℂ) :
    1 ≤ |(c : ℝ)| ^ Module.finrank ℚ K * ‖σ α‖ * house α ^ (Module.finrank ℚ K - 1) := by
  set d := Module.finrank ℚ K
  have hd : 1 ≤ d := Module.finrank_pos
  set γ : 𝓞 K := ⟨(c : K) * α, hcα⟩
  have hγ0 : γ ≠ 0 := fun h ↦ mul_ne_zero (Int.cast_ne_zero.mpr hc) hα
    (show algebraMap (𝓞 K) K γ = 0 by rw [h, map_zero])
  have h1 : (1 : ℝ) ≤ ‖Algebra.norm ℚ ((c : K) * α)‖ := by
    have hne : Algebra.norm ℤ γ ≠ 0 := Algebra.norm_ne_zero_iff.mpr hγ0
    rw [show (c : K) * α = algebraMap (𝓞 K) K γ from rfl, ← Algebra.coe_norm_int,
      ← Rat.norm_cast_real]
    push_cast
    rw [Real.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne
  refine h1.trans ((norm_norm_le_norm_mul_house_pow _ σ).trans ?_)
  have hh : house ((c : K) * α) ≤ |(c : ℝ)| * house α := by
    simpa using house_mul_le (c : K) α
  calc ‖σ ((c : K) * α)‖ * house ((c : K) * α) ^ (d - 1)
      ≤ (|(c : ℝ)| * ‖σ α‖) * (|(c : ℝ)| * house α) ^ (d - 1) :=
        mul_le_mul (le_of_eq (by rw [map_mul, norm_mul, map_intCast, Complex.norm_intCast]))
          (pow_le_pow_left₀ (house_nonneg _) hh _) (pow_nonneg (house_nonneg _) _) (by positivity)
  _ = |(c : ℝ)| ^ d * ‖σ α‖ * house α ^ (d - 1) := by
        rw [mul_pow]; nth_rw 3 [show d = (d - 1) + 1 by omega]; ring

end SixExponentials.Transcendence

/- ===== SixExponentials/Basic/siegel_entrywise.lean ===== -/
/-
Origin: `Diaz/Mirror/siegel_entrywise.lean` in https://github.com/carlok/diaz-modulus-lean
(commit edb9c5b92df0935ed6834e1d965fe9c18cfa21bb), Apache-2.0.

Copied verbatim except for what the Lean module system needs (`module`, `public import`,
`public section`) and the renames of the import paths and of the namespaces
`Diaz`, `SX`, `Transcendence` to `SixExponentials`, `SixExponentials.SX`,
`SixExponentials.Transcendence`. The header of the origin file follows; the paths it
names are in diaz-modulus-lean.

Mirrored from Prove2Me: `Transcendence.siegel_entrywise`.

Ported mechanically from the accepted submission archived as
`archive/prove2me/Transcendence.siegel_entrywise__bd349ebf.lean`. Statement and proof are the platform's; only
imports, namespaces and the theorem's name were rewritten.
-/



namespace SixExponentials.Transcendence

/-
# Siegel's lemma with an entrywise bound

Let `A` be an integer matrix with `m` rows, `n ≥ 2m` columns and entries of absolute value at most
`B ≥ 1`. With no rows, a unit vector is a non-zero siegel_entrywise of `A t = 0`. Otherwise Siegel's lemma
gives a non-zero integer siegel_entrywise with `|t_b| ≤ (n · max(1, ‖A‖))^(m / (n - m))`, where `‖A‖ ≤ B`
is the largest absolute value of an entry. The exponent `m / (n - m)` lies in `[0, 1]` and
`n B ≥ 1`, so `|t_b| ≤ n B`.
-/

theorem siegel_entrywise {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℤ)
    (hβ : 0 < Fintype.card β) (hcard : 2 * Fintype.card α ≤ Fintype.card β) {B : ℝ}
    (hB : 1 ≤ B) (hA : ∀ a b, |(A a b : ℝ)| ≤ B) :
    ∃ t : β → ℤ, t ≠ 0 ∧ (∀ a, ∑ b, A a b * t b = 0) ∧
      ∀ b, |(t b : ℝ)| ≤ Fintype.card β * B := by
  letI : SeminormedAddCommGroup (Matrix α β ℤ) := Matrix.seminormedAddCommGroup
  classical
  have hn1 : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast hβ
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · -- no equations: a unit vector will do
    obtain ⟨b0⟩ : Nonempty β := Fintype.card_pos_iff.1 hβ
    have : IsEmpty α := Fintype.card_eq_zero_iff.1 h0
    refine ⟨Pi.single b0 1, fun h => by simpa using congrFun h b0, fun a => isEmptyElim a,
      fun b => ?_⟩
    by_cases hb : b = b0
    · subst hb; simp; nlinarith
    · simp [hb]; positivity
  · obtain ⟨t, ht0, hAt, hnorm⟩ :=
      Int.Matrix.exists_ne_zero_int_vec_norm_le A (by omega) hpos
    refine ⟨t, ht0, fun a => by simpa [Matrix.mulVec, dotProduct] using congrFun hAt a,
      fun b => ?_⟩
    have hmax : max 1 ‖A‖ ≤ B := max_le hB <| (Matrix.norm_le_iff (by linarith)).2
      fun i j => by rw [Int.norm_eq_abs]; exact hA i j
    have h2 : (2 : ℝ) * Fintype.card α ≤ Fintype.card β := by exact_mod_cast hcard
    have hm : (0 : ℝ) < Fintype.card α := by exact_mod_cast hpos
    -- with at least twice as many unknowns as equations the Siegel exponent is at most one
    have he1 : ((Fintype.card α : ℕ) : ℝ) / ((Fintype.card β : ℕ) - (Fintype.card α : ℕ)) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have he0 : (0 : ℝ) ≤ ((Fintype.card α : ℕ) : ℝ) / ((Fintype.card β : ℕ) - (Fintype.card α : ℕ)) :=
      div_nonneg hm.le (by linarith)
    have hbase : (1 : ℝ) ≤ Fintype.card β * B := by nlinarith
    calc |(t b : ℝ)| = ‖t b‖ := (Int.norm_eq_abs _).symm
      _ ≤ ‖t‖ := norm_le_pi_norm t b
      _ ≤ _ := hnorm
      _ ≤ ((Fintype.card β : ℝ) * B) ^ (((Fintype.card α : ℕ) : ℝ) /
            ((Fintype.card β : ℕ) - (Fintype.card α : ℕ))) :=
          Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hmax (by positivity)) he0
      _ ≤ ((Fintype.card β : ℝ) * B) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase he1
      _ = Fintype.card β * B := Real.rpow_one _

end SixExponentials.Transcendence


namespace SixExponentials.SX
namespace AuxSiegel

open NumberField Transcendence

/-- Siegel's lemma over a number field, with rational integer unknowns. A system of linear
equations with algebraic integer coefficients of house at most `A`, with at least `2 [K : ℚ]`
times as many unknowns as equations, has a nonzero integer exists_aux_expSum whose entries are at most
the number of unknowns times `max 1 (c_K A)`. The constant `c_K` is `[K : ℚ]` times the largest
entry of the inverse transpose of the matrix `(σ ω)`, `σ` running over the complex embeddings and
`ω` over an integral basis: it bounds the integer coordinates of an algebraic integer by its
house. The proof writes each equation in that basis and applies Siegel's lemma over `ℤ`. -/
theorem exists_int_kernel {K : Type*} [Field K] [NumberField K] [DecidableEq (K →+* ℂ)]
    {ρ κ : Type*} [Fintype ρ] [Fintype κ] (a : ρ → κ → K) (ha : ∀ k l, IsIntegral ℤ (a k l))
    {A : ℝ} (hA : ∀ k l, house (a k l) ≤ A) (hκ : 0 < Fintype.card κ)
    (hcard : 2 * (Fintype.card ρ * Module.finrank ℚ K) ≤ Fintype.card κ) :
    ∃ t : κ → ℤ, t ≠ 0 ∧ (∀ k, ∑ l, (t l : K) * a k l = 0) ∧
      ∀ l, |(t l : ℝ)| ≤ Fintype.card κ *
        max 1 (Module.finrank ℚ K * ‖fun i j => ((basisMatrix K).transpose)⁻¹ i j‖ * A) := by
  classical
  set c : ℝ := Module.finrank ℚ K * ‖fun i j => ((basisMatrix K).transpose)⁻¹ i j‖ with hc
  set bas := (RingOfIntegers.basis K).reindex (equivReindex K).symm with hbas
  -- the integer coordinates of an algebraic integer are bounded by `c` times its house
  have hrepr : ∀ (x : 𝓞 K) r, |((bas.repr x r : ℤ) : ℝ)| ≤ c * house (algebraMap (𝓞 K) K x) := by
    intro x r
    have h := house.basis_repr_norm_le_const_mul_house K x r
    simp only [Module.Basis.repr_reindex_apply, integralBasis_repr_apply,
      eq_intCast, Rat.cast_intCast, Complex.norm_intCast] at h
    simp only [hbas, Module.Basis.repr_reindex_apply]
    exact_mod_cast h
  have hc0 : 0 ≤ c := by positivity
  let a' : ρ → κ → 𝓞 K := fun k l => ⟨a k l, ha k l⟩
  -- one equation over `ℤ` for each equation and each coordinate
  obtain ⟨t, ht0, hker, hbd⟩ := siegel_entrywise
    (fun (kr : ρ × (K →+* ℂ)) l => bas.repr (a' kr.1 l) kr.2) hκ
    (by rw [Fintype.card_prod, Embeddings.card]; exact hcard) (le_max_left 1 (c * A))
    (fun kr l => (hrepr _ _).trans <|
      (mul_le_mul_of_nonneg_left (hA _ _) hc0).trans (le_max_right _ _))
  refine ⟨t, ht0, fun k => ?_, hbd⟩
  -- each equation holds coordinatewise, hence in `𝓞 K`, hence in `K`
  have h0 : bas.repr (∑ l, t l • a' k l) = 0 := by
    ext r
    simp only [map_sum, map_zsmul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply]
    rw [← hker (k, r)]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h1 := congrArg (algebraMap (𝓞 K) K) (bas.repr.map_eq_zero_iff.mp h0)
  rw [map_sum, map_zero] at h1
  refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) h1
  rw [map_zsmul, zsmul_eq_mul]; rfl

end AuxSiegel

end SixExponentials.SX

namespace SixExponentials
open Complex NumberField Transcendence SX.AuxSiegel
set_option maxHeartbeats 4600000 in
theorem six_exponentials (x : Fin 2 → ℂ) (y : Fin 3 → ℂ)
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) :
    ∃ i j, Transcendental ℚ (Complex.exp (x i * y j)) := by
  classical
  let box (d L : ℕ) : Finset (Fin d → ℕ) := Fintype.piFinset fun _ => Finset.range L
  have mem_box {d : ℕ} {L : ℕ} {lam : Fin d → ℕ} :
      lam ∈ box d L ↔ ∀ i, lam i < L := by
    simp [box, Fintype.mem_piFinset]
  let latticeSum {l : ℕ} (y : Fin l → ℂ) (m : Fin l → ℕ) : ℂ := ∑ j, (m j : ℂ) * y j
  let expExponent {d : ℕ} (x : Fin d → ℂ) (lam : Fin d → ℕ) : ℂ := ∑ i, (lam i : ℂ) * x i
  let expSum {d : ℕ} (x : Fin d → ℂ) (L : ℕ) (p : (Fin d → ℕ) → ℤ) : ℂ → ℂ :=
    fun z => ∑ lam ∈ box d L, (p lam : ℂ) * Complex.exp (expExponent x lam * z)
  have differentiable_expSum {d : ℕ} (x : Fin d → ℂ) (L : ℕ) (p : (Fin d → ℕ) → ℤ) :
      Differentiable ℂ (expSum x L p) := by
    unfold expSum
    fun_prop
  have expSum_zero {d : ℕ} (x : Fin d → ℂ) (L : ℕ) (z : ℂ) :
      expSum x L (fun _ => 0) z = 0 := by simp [expSum]
  have latticeSum_zero {l : ℕ} (y : Fin l → ℂ) : latticeSum y (fun _ => 0) = 0 := by
    simp [latticeSum]
  have exp_expExponent_mul_latticeSum {d l : ℕ} (x : Fin d → ℂ) (y : Fin l → ℂ)
      (lam : Fin d → ℕ) (m : Fin l → ℕ) :
      Complex.exp (expExponent x lam * latticeSum y m)
        = ∏ i, ∏ j, Complex.exp (x i * y j) ^ (lam i * m j) := by
    have hsum : expExponent x lam * latticeSum y m
        = ∑ i, ∑ j, ((lam i * m j : ℕ) : ℂ) * (x i * y j) := by
      dsimp only [expExponent,latticeSum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [hsum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl fun j _ => Complex.exp_nat_mul _ _
  have descent_step
      {d l : ℕ} (hdl : d + l < d * l)
      (x : Fin d → ℂ) (y : Fin l → ℂ)
      (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
      (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
      (hK : ∀ i j, Complex.exp (x i * y j) ∈ K)
      (c : ℝ) (hc : 0 < c) :
      ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ L : ℕ, 0 < L → (L : ℝ) ^ d ≤ c * (M : ℝ) ^ l →
        ∀ p : (Fin d → ℕ) → ℤ, (∀ lam, |(p lam : ℝ)| ≤ Real.exp (c * L * M)) →
          ∀ N : ℕ, M ≤ N →
            (∀ m : Fin l → ℕ, (∀ j, m j < N) → expSum x L p (latticeSum y m) = 0) →
            (∀ m : Fin l → ℕ, (∀ j, m j < N + 1) → expSum x L p (latticeSum y m) = 0) := by
    classical
    have : NumberField K := {}
    set rk := Module.finrank ℚ K with hrk
    have hrk1 : 1 ≤ rk := Module.finrank_pos
    set σ : K →+* ℂ := K.val.toRingHom
    -- the numbers `exp (x i * y j)` as elements of `K`, a common denominator `b` and a house bound
    set θ : Fin d × Fin l → K := fun ij => ⟨Complex.exp (x ij.1 * y ij.2), hK ij.1 ij.2⟩ 
    obtain ⟨b, hb0, -, H, hH1, hbH⟩ := Transcendence.exists_denom_house_monomial_le θ
    set G : ℝ := max 1 (house b) * H
    have hHG : H ≤ G := le_mul_of_one_le_left (by positivity) (le_max_left 1 (house b))
    have hbG : house b ≤ G := (le_max_right 1 (house b)).trans (le_mul_of_one_le_right (by positivity) hH1)
    have hG1 : 1 ≤ G := hH1.trans hHG
    set X := ∑ i, ‖x i‖
    set Y := ∑ j, ‖y j‖
    have hX0 : 0 ≤ X := by positivity
    have hY0 : 0 ≤ Y := by positivity
    set C : ℝ := 1 + rk * (d + c) + 4 * X * (2 * Y + 1) + d * l * rk * Real.log G with hC
    have hC0 : 0 ≤ C := by have := Real.log_nonneg hG1; positivity
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨⌈C ^ d * c / Real.log 2 ^ d⌉₊ + 1, fun M hM L hL hLc p hp N hMN hvan m hm => ?_⟩
    by_contra hne
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_pos _).trans_le (hM.trans hMN)
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    set B : ℝ := (L : ℝ) ^ d * Real.exp (c * L * M) with hB
    have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1) (Real.one_le_exp (by positivity))
    have hpB : ∑ lam ∈ box d L, |(p lam : ℝ)| ≤ B := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun lam _ => hp lam).trans_eq ?_
      simp [box, Fintype.card_piFinset, hB]
    -- the analytic upper bound: the grid estimate with `u = 3`
    have hup : ‖expSum x L p (latticeSum y m)‖
        ≤ 2 * (1 / 2) ^ (N ^ l) * (B * Real.exp (L * X * (4 * N * (2 * Y + 1)))) := by
      have h := Transcendence.expPoly_grid_estimate y hy (box d L) (fun lam => (p lam : ℂ))
        (expExponent x) (fun _ => 0) (expSum x L p) (fun z => by simp [expSum]) (L * X) 0
        (fun lam hlam => ?_) (fun _ _ => le_rfl) (fun _ => N) (fun _ => N + 1) (fun _ => N.le_succ) 1
        (fun m' hm' i hi => ?_) 3 (4 * N * (2 * Y + 1)) (by norm_num) ?_ m hm 0
      · simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, mul_one,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.norm_intCast] at h
        norm_num at h
        refine h.trans ?_
        gcongr
      · rw [mem_box] at hlam
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq (Finset.mul_sum _ _ _).symm)
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hlam i).le) (norm_nonneg _)
      · rw [Nat.lt_one_iff.1 hi, iteratedDeriv_zero]; exact hvan m' hm'
      · rw [← Finset.mul_sum]; push_cast; nlinarith
    -- the arithmetic lower bound: the value lies in `K` and Liouville's inequality applies
    set E : ℕ := d * l * L * N with hE
    set β : K := ∑ lam ∈ box d L, (p lam : K) * ∏ ij, θ ij ^ (lam ij.1 * m ij.2) with hβ
    have heE : ∀ lam ∈ box d L, ∑ ij : Fin d × Fin l, lam ij.1 * m ij.2 ≤ E := fun lam hlam =>
      (Finset.sum_le_card_nsmul _ _ (L * N) fun ij _ => Nat.mul_le_mul ((mem_box.1 hlam) ij.1).le
        (Nat.lt_succ_iff.1 (hm ij.2))).trans_eq (by simp [hE]; ring)
    have hσβ : σ β = expSum x L p (latticeSum y m) := by
      rw [hβ]
      dsimp only [expSum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [map_mul, map_intCast, map_prod, exp_expExponent_mul_latticeSum, Fintype.prod_prod_type]
      rfl
    have hβ0 : β ≠ 0 := fun h => hne (by rw [← hσβ, h, map_zero])
    have hδ : b ^ E * β = ∑ lam ∈ box d L, (p lam : K) * (b ^ E * ∏ ij, θ ij ^ (lam ij.1 * m ij.2)) := by
      rw [hβ, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hint : IsIntegral ℤ (((1 : ℤ) : K) * (b ^ E * β)) := by
      rw [Int.cast_one, one_mul, hδ]
      exact IsIntegral.sum _ fun lam hlam =>
        (isIntegral_algebraMap (x := p lam)).mul (hbH _ E (heE lam hlam)).1
    have hhouse : house (b ^ E * β) ≤ B * G ^ E := by
      rw [hδ]
      refine (house_sum_le_sum_house _ _).trans ((Finset.sum_le_sum (g := fun lam => |(p lam : ℝ)| * G ^ E)
        fun lam hlam => (house_mul_le _ _).trans ?_).trans ?_)
      · rw [house_intCast, Int.cast_abs]
        exact mul_le_mul_of_nonneg_left ((hbH _ E (heE lam hlam)).2.trans (by gcongr)) (abs_nonneg _)
      · rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hpB (by positivity)
    have hliou := Transcendence.liouville_house (mul_ne_zero (pow_ne_zero E hb0) hβ0) one_ne_zero hint σ
    rw [Int.cast_one, abs_one, one_pow, one_mul, map_mul, map_pow, norm_mul, norm_pow, hσβ] at hliou
    -- combining the two bounds: `2 ^ (N ^ l) ≤ exp (C L N)`
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hrk1
    have hLN : (1 : ℝ) ≤ L * N := one_le_mul_of_one_le_of_one_le hL1 hN1
    have hBexp : B ≤ Real.exp ((d + c) * (L * N)) := by
      have h1 : (L : ℝ) ≤ Real.exp (L * N) :=
        (by linarith [Real.add_one_le_exp ((L : ℝ) - 1)] : (L : ℝ) ≤ Real.exp (L - 1)).trans
          (Real.exp_le_exp.2 (by nlinarith))
      have h2 : c * L * M ≤ c * (L * N) := by
        rw [mul_assoc]; gcongr
      rw [add_mul, Real.exp_add, hB, Real.exp_nat_mul]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 d) (Real.exp_le_exp.2 h2) (by positivity)
        (by positivity)
    have hkey : (2 : ℝ) ^ (N ^ l) ≤ Real.exp (C * (L * N)) := by
      have hσb : ‖σ b‖ ^ E ≤ G ^ E := pow_le_pow_left₀ (norm_nonneg _) ((norm_embedding_le_house b σ).trans hbG) E
      have hG0 : 0 ≤ G := by linarith
      have hB0 : 0 ≤ B := by linarith
      have h1 := hliou.trans (mul_le_mul (mul_le_mul hσb hup (norm_nonneg _) (pow_nonneg hG0 E))
        (pow_le_pow_left₀ (house_nonneg _) hhouse _) (pow_nonneg (house_nonneg _) _) (by positivity))
      rw [← hrk, hk, Nat.add_sub_cancel_left] at h1
      calc (2 : ℝ) ^ (N ^ l) ≤ 2 ^ (N ^ l) * (G ^ E * (2 * (1 / 2) ^ (N ^ l) *
            (B * Real.exp (L * X * (4 * N * (2 * Y + 1))))) * (B * G ^ E) ^ k) := by
            simpa using mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ (N ^ l))
        _ = 2 * B ^ (1 + k) * G ^ (E * (1 + k)) * Real.exp (L * X * (4 * N * (2 * Y + 1))) := by
            rw [mul_pow B (G ^ E) k, ← pow_mul G E k, one_div, inv_pow]; field_simp; ring
        _ ≤ Real.exp (L * N) * Real.exp ((d + c) * (L * N)) ^ (1 + k) *
            Real.exp (G.log) ^ (E * (1 + k)) * Real.exp (L * X * (4 * N * (2 * Y + 1))) := by
            rw [Real.exp_log (by positivity)]
            gcongr
            exact (by linarith [Real.add_one_le_exp 1] : (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.2 hLN)
        _ = Real.exp (C * (L * N)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
              hC, hk, hE]
            push_cast; ring_nf
    -- the endgame: `N ^ l log 2 ≤ C L N` and `L ^ d ≤ c N ^ l` force `N (log 2) ^ d ≤ C ^ d c`
    have h2 : (N : ℝ) ^ l * Real.log 2 ≤ C * (L * N) := by
      have := Real.log_le_log (by positivity) hkey
      rwa [Real.log_pow, Real.log_exp, Nat.cast_pow] at this
    have hLc' : (L : ℝ) ^ d ≤ c * N ^ l := hLc.trans (by gcongr)
    have hNd : (N : ℝ) ^ (l + d) * N ≤ N ^ (l * d) := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hN1 (by rw [Nat.mul_comm]; omega)
    have hend : (N : ℝ) * Real.log 2 ^ d ≤ C ^ d * c := by
      refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < N ^ (l + d))
      calc (N : ℝ) ^ (l + d) * (N * Real.log 2 ^ d) = (N ^ (l + d) * N) * Real.log 2 ^ d := by ring
        _ ≤ N ^ (l * d) * Real.log 2 ^ d := by gcongr
        _ = ((N : ℝ) ^ l * Real.log 2) ^ d := by rw [mul_pow, ← pow_mul]
        _ ≤ (C * (L * N)) ^ d := by gcongr
        _ = C ^ d * (L : ℝ) ^ d * (N : ℝ) ^ d := by rw [mul_pow, mul_pow, ← mul_assoc]
        _ ≤ C ^ d * (c * (N : ℝ) ^ l) * (N : ℝ) ^ d := by gcongr
        _ = (N : ℝ) ^ (l + d) * (C ^ d * c) := by ring
    have hlt : C ^ d * c / Real.log 2 ^ d < N := by
      have h3 : ((⌈C ^ d * c / Real.log 2 ^ d⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hM.trans hMN
      push_cast at h3
      linarith [Nat.le_ceil (C ^ d * c / Real.log 2 ^ d)]
    rw [div_lt_iff₀ (by positivity)] at hlt
    linarith
  let chi {d l : ℕ} (x : Fin d → ℂ) (y : Fin l → ℂ) (lam : Fin d → ℕ) :
      Multiplicative (Fin l → ℕ) →* ℂ := {
    toFun m := Complex.exp (expExponent x lam * latticeSum y (Multiplicative.toAdd m))
    map_one' := by
      show Complex.exp (expExponent x lam * latticeSum y 0) = 1
      simp [latticeSum]
    map_mul' a b := by
      have hadd : latticeSum y (Multiplicative.toAdd a + Multiplicative.toAdd b)
          = latticeSum y (Multiplicative.toAdd a) + latticeSum y (Multiplicative.toAdd b) := by
        simp only [latticeSum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.add_apply]
        push_cast; ring
      show Complex.exp _ = Complex.exp _ * Complex.exp _
      rw [show Multiplicative.toAdd (a * b)
            = Multiplicative.toAdd a + Multiplicative.toAdd b from rfl,
        hadd, mul_add, Complex.exp_add] }
  have eq_zero_of_expSum_vanishes
      {d l : ℕ} (hl : 2 ≤ l)
      (x : Fin d → ℂ) (y : Fin l → ℂ)
      (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
      (L : ℕ) (p : (Fin d → ℕ) → ℤ)
      (h : ∀ m : Fin l → ℕ, expSum x L p (latticeSum y m) = 0) :
      ∀ lam ∈ box d L, p lam = 0 := by
    classical
    -- `λ ↦ χ_λ` is injective; this is where `hx`, `hy` and `2 ≤ l` are spent
    have hinj : Function.Injective (chi x y (l := l)) := by
      intro lam mu hEq
      -- evaluating at the unit vectors: `(A - B) * y j ∈ 2πi ℤ`
      have hval : ∀ j : Fin l, ∃ n : ℤ,
          (expExponent x lam - expExponent x mu) * y j
            = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        intro j
        have hls : latticeSum y
            (Multiplicative.toAdd (Multiplicative.ofAdd (Pi.single j (1 : ℕ)))) = y j := by
          show latticeSum y (Pi.single j (1 : ℕ)) = y j
          dsimp only [latticeSum]
          rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hb; simp [hb]
          · intro hb; exact absurd (Finset.mem_univ j) hb
        have hpt := DFunLike.congr_fun hEq (Multiplicative.ofAdd (Pi.single j (1 : ℕ)))
        simp only [chi, MonoidHom.coe_mk, OneHom.coe_mk, hls] at hpt
        have h1 : Complex.exp ((expExponent x lam - expExponent x mu) * y j) = 1 := by
          rw [sub_mul, Complex.exp_sub, hpt, div_self (Complex.exp_ne_zero _)]
        exact Complex.exp_eq_one_iff.mp h1
      by_cases hAB : expExponent x lam - expExponent x mu = 0
      · -- `⟨λ - μ, x⟩ = 0`, so `λ = μ` by `ℚ`-linear independence of `x`
        have hAB0 : ∑ i, (lam i : ℂ) * x i = ∑ i, (mu i : ℂ) * x i := by
          simpa [expExponent] using sub_eq_zero.mp hAB
        have key : ∑ i, (((lam i : ℚ) - (mu i : ℚ))) • x i = (0 : ℂ) := by
          have e : ∀ i : Fin d, (((lam i : ℚ) - (mu i : ℚ))) • x i
              = (lam i : ℂ) * x i - (mu i : ℂ) * x i := by
            intro i; rw [Rat.smul_def]; push_cast; ring
          simp only [e, Finset.sum_sub_distrib, hAB0, sub_self]
        have hz := (Fintype.linearIndependent_iff.mp hx) (fun i => (lam i : ℚ) - (mu i : ℚ)) key
        funext i
        have : (lam i : ℚ) = (mu i : ℚ) := sub_eq_zero.mp (hz i)
        exact_mod_cast this
      · exfalso
        have hi0 : (0 : ℕ) < l := by omega
        have hi1 : (1 : ℕ) < l := by omega
        set i0 : Fin l := ⟨0, hi0⟩ with hi0def
        set i1 : Fin l := ⟨1, hi1⟩ with hi1def
        have hne : i0 ≠ i1 := by simp [hi0def, hi1def, Fin.ext_iff]
        obtain ⟨n0, hn0⟩ := hval i0
        obtain ⟨n1, hn1⟩ := hval i1
        have hcomb : (n1 : ℂ) * y i0 - (n0 : ℂ) * y i1 = 0 := by
          have hw : (expExponent x lam - expExponent x mu)
              * ((n1 : ℂ) * y i0 - (n0 : ℂ) * y i1) = 0 := by
            have hr : (expExponent x lam - expExponent x mu)
                * ((n1 : ℂ) * y i0 - (n0 : ℂ) * y i1)
                = (n1 : ℂ) * ((expExponent x lam - expExponent x mu) * y i0)
                  - (n0 : ℂ) * ((expExponent x lam - expExponent x mu) * y i1) := by ring
            rw [hr, hn0, hn1]; ring
          rcases mul_eq_zero.mp hw with h1 | h1
          · exact absurd h1 hAB
          · exact h1
        set g : Fin l → ℚ :=
          fun j => if j = i0 then (n1 : ℚ) else if j = i1 then -(n0 : ℚ) else 0 with hgdef
        have hsum : ∑ j, g j • y j = (0 : ℂ) := by
          rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin l)))]
          · rw [Finset.sum_pair hne]
            simp only [hgdef, if_pos rfl, if_neg hne, if_neg (Ne.symm hne)]
            rw [Rat.smul_def, Rat.smul_def]
            push_cast
            linear_combination hcomb
          · intro j _ hj
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            simp [hgdef, hj.1, hj.2]
        have hg := (Fintype.linearIndependent_iff.mp hy) g hsum
        have hn0z : n0 = 0 := by
          have := hg i1
          simp only [hgdef, if_neg (Ne.symm hne), if_pos rfl] at this
          exact_mod_cast neg_eq_zero.mp this
        have hy0 : y i0 = 0 := by
          have : (expExponent x lam - expExponent x mu) * y i0 = 0 := by
            rw [hn0, hn0z]; simp
          rcases mul_eq_zero.mp this with h1 | h1
          · exact absurd h1 hAB
          · exact h1
        exact hy.ne_zero i0 hy0
    -- Dedekind independence of characters, transported along the injection
    have hli : LinearIndependent ℂ (fun lam : Fin d → ℕ => ⇑(chi x y lam)) :=
      (linearIndependent_monoidHom (Multiplicative (Fin l → ℕ)) ℂ).comp _ hinj
    have hzero : ∑ lam ∈ box d L, ((p lam : ℂ)) • (⇑(chi x y lam)) = 0 := by
      funext m
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, chi,
        MonoidHom.coe_mk, OneHom.coe_mk]
      exact h (Multiplicative.toAdd m)
    intro lam hlam
    have := linearIndependent_iff'.mp hli (box d L) (fun lam => (p lam : ℂ)) hzero lam hlam
    exact_mod_cast this
  have exists_aux_expSum
      {d l : ℕ} (hdl : d + l < d * l)
      (x : Fin d → ℂ) (y : Fin l → ℂ)
      (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
      (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
      (hK : ∀ i j, Complex.exp (x i * y j) ∈ K) :
      ∃ c : ℝ, 0 < c ∧ ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
        ∃ L : ℕ, 0 < L ∧ (L : ℝ) ^ d ≤ c * (M : ℝ) ^ l ∧
          ∃ p : (Fin d → ℕ) → ℤ,
            (∃ lam ∈ box d L, p lam ≠ 0) ∧
            (∀ lam, |(p lam : ℝ)| ≤ Real.exp (c * L * M)) ∧
            (∀ m : Fin l → ℕ, (∀ j, m j < M) → expSum x L p (latticeSum y m) = 0) := by
    classical
    have : NumberField K := ⟨⟩
    obtain ⟨hd, hl⟩ : 0 < d ∧ 0 < l := by
      constructor <;> (apply Nat.pos_of_ne_zero; rintro rfl; simp at hdl)
    set n := Module.finrank ℚ K with hn
    have hn1 : 1 ≤ n := Module.finrank_pos
    -- the numbers `exp (x i * y j)` in `K`: a denominator `b` and a house bound `H` for monomials
    set V : K →+* ℂ := (IntermediateField.val K).toRingHom
    set θ : Fin d × Fin l → K := fun ij => ⟨Complex.exp (x ij.1 * y ij.2), hK ij.1 ij.2⟩
    obtain ⟨b, hb0, -, H, hH1, hbH⟩ := exists_denom_house_monomial_le θ
    -- the constant of Siegel's lemma over `K`, and the constant `c`
    set W : ℝ := max 1 ((n : ℝ) * ‖fun i j => ((basisMatrix K).transpose)⁻¹ i j‖)
    have hWH : 1 ≤ W * H := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hH1
    have hlog : 0 ≤ Real.log (W * H) := Real.log_nonneg hWH
    set c : ℝ := 2 ^ d * (2 * n) + d + d * l * Real.log (W * H) with hc
    refine ⟨c, by positivity, 1, fun M hM => ?_⟩
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    -- `L` is least with `2 n M ^ l ≤ L ^ d`
    have hex : ∃ L : ℕ, 2 * n * M ^ l ≤ L ^ d := ⟨2 * n * M ^ l, Nat.le_self_pow hd.ne' _⟩
    set L := Nat.find hex
    have hL : 2 * n * M ^ l ≤ L ^ d := Nat.find_spec hex
    have hMl : 1 ≤ M ^ l := Nat.one_le_pow _ _ hM
    have hL0 : 0 < L := Nat.pos_of_ne_zero fun h => by
      rw [h, zero_pow hd.ne'] at hL; nlinarith
    have hLub : L ^ d ≤ 2 ^ d * (2 * n * M ^ l) := by
      rcases Nat.lt_or_ge L 2 with h | h
      · rw [show L = 1 by omega, one_pow]
        exact le_trans (by nlinarith) (Nat.le_mul_of_pos_left _ (by positivity))
      · have hmin : ¬ 2 * n * M ^ l ≤ (L - 1) ^ d := Nat.find_min hex (by omega)
        calc L ^ d ≤ (2 * (L - 1)) ^ d := Nat.pow_le_pow_left (by omega) d
          _ = 2 ^ d * (L - 1) ^ d := mul_pow _ _ _
          _ ≤ 2 ^ d * (2 * n * M ^ l) := Nat.mul_le_mul_left _ (by omega)
    have hLc : (L : ℝ) ^ d ≤ c * (M : ℝ) ^ l := by
      have h1 : ((L ^ d : ℕ) : ℝ) ≤ ((2 ^ d * (2 * n * M ^ l) : ℕ) : ℝ) := by exact_mod_cast hLub
      push_cast at h1
      calc (L : ℝ) ^ d ≤ 2 ^ d * (2 * n) * (M : ℝ) ^ l := by linarith
        _ ≤ c * (M : ℝ) ^ l := by
          gcongr; rw [hc]; have := mul_nonneg (by positivity : (0 : ℝ) ≤ d * l) hlog; linarith
    -- the system: one equation for each `m`, one unknown for each `λ` in the box
    set T := d * l * L * M with hT
    have hE : ∀ (m : Fin l → Fin M) (lam : ↥(box d L)),
        ∑ ij : Fin d × Fin l, lam.1 ij.1 * (m ij.2 : ℕ) ≤ T := fun m lam => by
      calc _ ≤ ∑ _ij : Fin d × Fin l, L * M := Finset.sum_le_sum fun ij _ =>
            Nat.mul_le_mul (mem_box.1 lam.2 ij.1).le (m ij.2).2.le
        _ = T := by simp [hT, Fintype.card_prod]; ring
    have hcardρ : Fintype.card (Fin l → Fin M) = M ^ l := by simp
    have hcardκ : Fintype.card ↥(box d L) = L ^ d := by
      rw [Fintype.card_coe]; simp [box]
    obtain ⟨t, ht0, hker, hbd⟩ := exists_int_kernel
      (fun (m : Fin l → Fin M) (lam : ↥(box d L)) =>
        b ^ T * ∏ ij : Fin d × Fin l, θ ij ^ (lam.1 ij.1 * (m ij.2 : ℕ)))
      (fun m lam => (hbH _ T (hE m lam)).1) (fun m lam => (hbH _ T (hE m lam)).2)
      (by rw [hcardκ]; positivity) (by rw [hcardρ, hcardκ, ← hn]; linarith [hL])
    -- the height: `L ^ d max 1 (c_K H ^ T) ≤ exp (d L) (W H) ^ T ≤ exp (c L M)`
    have hT1 : T ≠ 0 := by positivity
    have hheight : ∀ lam, |(t lam : ℝ)| ≤ Real.exp (c * L * M) := by
      intro lam
      refine (hbd lam).trans ?_
      rw [hcardκ, ← hn]
      push_cast
      have h1 : max 1 ((n : ℝ) * ‖fun i j => ((basisMatrix K).transpose)⁻¹ i j‖ * H ^ T)
          ≤ (W * H) ^ T := by
        rw [mul_pow]
        refine max_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_left _ _))
          (one_le_pow₀ hH1)) ?_
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
          (le_self_pow₀ (le_max_left _ _) hT1)) (by positivity)
      have h2 : (L : ℝ) ^ d ≤ Real.exp (d * L) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp (L : ℝ)]) d
      have h3 : (W * H) ^ T = Real.exp (T * Real.log (W * H)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
      have h4 : (d : ℝ) * L + T * Real.log (W * H) ≤ c * L * M := by
        have hL1 : (0 : ℝ) ≤ L := L.cast_nonneg
        have h5 : (d : ℝ) * L ≤ d * L * M := le_mul_of_one_le_right (by positivity) hM1
        have h6 : (0 : ℝ) ≤ 2 ^ d * (2 * n) * L * M := by positivity
        rw [hc, hT]; push_cast; nlinarith
      calc (L : ℝ) ^ d * max 1 ((n : ℝ) * ‖fun i j => ((basisMatrix K).transpose)⁻¹ i j‖ * H ^ T)
          ≤ Real.exp (d * L) * Real.exp (T * Real.log (W * H)) :=
            h3 ▸ mul_le_mul h2 h1 (by positivity) (by positivity)
        _ ≤ Real.exp (c * L * M) := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 h4
    -- `p` is `t` on the box and zero outside it
    set p : (Fin d → ℕ) → ℤ := fun lam => if h : lam ∈ box d L then t ⟨lam, h⟩ else 0
    have hpt : ∀ lam : ↥(box d L), p lam.1 = t lam := fun lam => dif_pos lam.2
    refine ⟨L, hL0, hLc, p, ?_, fun lam => ?_, fun m hm => ?_⟩
    · obtain ⟨lam, hlam⟩ := Function.ne_iff.1 ht0
      exact ⟨lam.1, lam.2, by rw [hpt]; simpa using hlam⟩
    · by_cases h : lam ∈ box d L
      · simpa only [hpt ⟨lam, h⟩] using hheight ⟨lam, h⟩
      · rw [show p lam = 0 from dif_neg h, Int.cast_zero, abs_zero]; exact (Real.exp_pos _).le
    · -- the equation of index `m`, divided by `b ^ T` and read in `ℂ`
      have h2 : ∑ lam : ↥(box d L), (t lam : K) * ∏ ij : Fin d × Fin l,
          θ ij ^ (lam.1 ij.1 * m ij.2) = 0 := by
        have h1 := hker (fun j => ⟨m j, hm j⟩)
        simp_rw [mul_left_comm _ (b ^ T), ← Finset.mul_sum] at h1
        exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hb0)
      have h3 := congrArg V h2
      simp only [map_sum, map_mul, map_intCast, map_prod, map_pow, map_zero] at h3
      dsimp only [expSum]
      rw [← Finset.sum_coe_sort (box d L)]
      refine Eq.trans (Finset.sum_congr rfl fun lam _ => ?_) h3
      rw [hpt, exp_expExponent_mul_latticeSum, Fintype.prod_prod_type]
      rfl
  have six_exponentials_of_numberField
      {d l : ℕ} (hdl : d + l < d * l)
      (x : Fin d → ℂ) (y : Fin l → ℂ)
      (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
      (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
      ∃ i j, Complex.exp (x i * y j) ∉ K := by
    classical
    have hl2 : 2 ≤ l := by
      by_contra hcl
      push_neg at hcl
      interval_cases l <;> omega
    by_contra hcon
    push_neg at hcon
    obtain ⟨c, hc, M₁, haux⟩ := exists_aux_expSum hdl x y hx hy K hcon
    obtain ⟨M₀, hdesc⟩ := descent_step hdl x y hx hy K hcon c hc
    set M : ℕ := max M₀ M₁ + 1 with hMdef
    obtain ⟨L, hL0, hLc, p, ⟨lam0, hlam0mem, hlam0⟩, hph, hvan⟩ :=
      haux M (by omega)
    have key : ∀ N : ℕ, M ≤ N →
        ∀ m : Fin l → ℕ, (∀ j, m j < N) → expSum x L p (latticeSum y m) = 0 := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => exact hvan
      | succ N hN ih => exact hdesc M (by omega) L hL0 hLc p hph N hN ih
    have hall : ∀ m : Fin l → ℕ, expSum x L p (latticeSum y m) = 0 := by
      intro m
      refine key (max M (Finset.univ.sup m + 1)) (le_max_left _ _) m fun j => ?_
      exact lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j)))
        (le_max_right _ _)
    exact hlam0 (eq_zero_of_expSum_vanishes hl2 x y hx hy L p hall lam0 hlam0mem)
  classical
  by_contra hcon
  simp only [Transcendental, not_exists, not_not] at hcon
  set S : Set ℂ := Set.range (fun q : Fin 2 × Fin 3 => Complex.exp (x q.1 * y q.2)) with hS
  have hSfin : S.Finite := Set.finite_range _
  have : Finite S := hSfin.to_subtype
  have hint : ∀ z ∈ S, IsIntegral ℚ z := by
    rintro z ⟨q, rfl⟩
    exact (hcon q.1 q.2).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin hint
  obtain ⟨i, j, hij⟩ :=
    six_exponentials_of_numberField (d := 2) (l := 3) (by omega) x y hx hy
      (IntermediateField.adjoin ℚ S)
  exact hij (IntermediateField.subset_adjoin ℚ S ⟨(i, j), rfl⟩)


end SixExponentials
end OMAPort_CA

namespace PriceTranscendence
open scoped BigOperators
private theorem integer_multiple_of_den_dvd (c : ℚ) {d : ℕ} (h : c.den ∣ d) :
    ∃ n : ℤ, c * (d : ℚ) = (n : ℚ) := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨c.num * (k : ℤ), ?_⟩
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

private theorem padicValRat_prod_of_nonzero {ι : Type*} {p : ℕ} [Fact p.Prime]
    (S : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ S, f i ≠ 0) :
    padicValRat p (∏ i ∈ S, f i) = ∑ i ∈ S, padicValRat p (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hS : ∀ j ∈ S, f j ≠ 0 := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      padicValRat.mul (h i (Finset.mem_insert_self i S)) (Finset.prod_ne_zero_iff.mpr hS),
      ih hS]
private theorem one_alpha_independent {α : ℝ} (hα : Irrational α) :
    LinearIndependent ℚ ![(1 : ℂ), (α : ℂ)] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  simp only [Rat.smul_def, mul_one] at hst
  have hre := congrArg Complex.re hst
  simp at hre
  by_cases ht : t = 0
  · subst t
    simpa using hre
  · exfalso
    refine hα ⟨-s/t, ?_⟩
    have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht
    push_cast
    field_simp
    linarith

set_option maxHeartbeats 1200000 in
theorem valuation_minor :
  ∀ (α : ℝ) (q r s : ℕ) (x y : ℚ), Irrational α → q.Prime → r.Prime → s.Prime →
    r ≠ q → s ≠ q → 0 < x → 0 < y → (∃ z : ℚ, (q:ℝ)^α = (z:ℝ)) →
    (∃ z : ℚ, (x:ℝ)^α = (z:ℝ)) → (∃ z : ℚ, (y:ℝ)^α = (z:ℝ)) →
    padicValRat r x * padicValRat s y = padicValRat r y * padicValRat s x := by
  classical
  let PrimeIndex := {p : ℕ // p.Prime}
  let primeVec (r : ℚ) : PrimeIndex → ℚ :=
    fun q => (padicValRat q.val r : ℚ)
  have linearIndependent_logs_of_primeVec {r : Fin 3 → ℚ} (hr : ∀ i, 0 < r i)
      (hv : LinearIndependent ℚ (fun i => primeVec (r i))) :
      LinearIndependent ℚ (fun i => (Real.log (r i : ℝ) : ℂ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hReal : ∑ i, (c i : ℝ) * Real.log (r i : ℝ) = 0 := by
      have hh := congrArg Complex.re hc
      simpa only [Complex.re_sum, Rat.smul_def, Complex.mul_re, Complex.ratCast_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] using hh
    let d : ℕ := ∏ i, (c i).den
    have hd : 0 < d := Finset.prod_pos (fun i _ => (c i).den_pos)
    have hdne : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have hi (i : Fin 3) : ∃ n : ℤ, c i * (d : ℚ) = (n : ℚ) :=
      integer_multiple_of_den_dvd (c i)
        (Finset.dvd_prod_of_mem (fun j => (c j).den) (Finset.mem_univ i))
    choose n hn using hi
    have hnR (i : Fin 3) : (n i : ℝ) = (c i : ℝ) * (d : ℝ) := by
      exact_mod_cast (hn i).symm
    have hInt : ∑ i, (n i : ℝ) * Real.log (r i : ℝ) = 0 := by
      calc
        _ = ∑ i, (d : ℝ) * ((c i : ℝ) * Real.log (r i : ℝ)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hnR]
          ring
        _ = _ := by rw [← Finset.mul_sum, hReal, mul_zero]
    let P : ℚ := ∏ i, (r i) ^ (n i)
    have hpos : 0 < P := Finset.prod_pos (fun i _ => zpow_pos (hr i) _)
    have hrR (i : Fin 3) : (0 : ℝ) < (r i : ℝ) := by exact_mod_cast hr i
    have hlog : Real.log (P : ℝ) = 0 := by
      have hpcast : (P : ℝ) = ∏ i, (r i : ℝ) ^ (n i) := by
        simp only [P, Rat.cast_prod, Rat.cast_zpow]
      rw [hpcast, Real.log_prod (fun i _ => zpow_ne_zero _ (hrR i).ne')]
      simpa only [Real.log_zpow] using hInt
    have hP : P = 1 := by
      have hposR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hpos
      have hOne : (P : ℝ) = 1 := by
        rcases Real.log_eq_zero.mp hlog with hz | hOne | hnOne
        · linarith
        · exact hOne
        · linarith
      exact_mod_cast hOne
    have hCoords (q : PrimeIndex) : ∑ i, n i * padicValRat q.val (r i) = 0 := by
      let : Fact q.val.Prime := ⟨q.property⟩
      have h := padicValRat_prod_of_nonzero (p := q.val) Finset.univ
        (fun i => (r i) ^ (n i)) (fun i _ => zpow_ne_zero _ (hr i).ne')
      change padicValRat q.val P = _ at h
      rw [hP, padicValRat.one] at h
      simpa only [padicValRat.zpow] using h.symm
    have hVec : ∑ i, ((n i : ℤ) : ℚ) • primeVec (r i) = 0 := by
      funext q
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, primeVec, Pi.zero_apply]
      exact_mod_cast hCoords q
    have hZero := Fintype.linearIndependent_iff.mp hv (fun i => (n i : ℚ)) hVec
    intro i
    exact (mul_eq_zero.mp ((hn i).trans (hZero i))).resolve_right hdne
  let RationalPowers (α : ℝ) : Set ℚ :=
    {r | 0 < r ∧ ∃ s : ℚ, (r : ℝ)^α = (s : ℝ)}
  have no_three_rational_power_vectors {α : ℝ} (hα : Irrational α)
      (v : Fin 3 → PrimeIndex → ℚ)
      (hv : ∀ i, v i ∈ Set.image primeVec (RationalPowers α)) :
      ¬ LinearIndependent ℚ v := by
    classical
    intro hi
    have hW : ∀ i, ∃ r, r ∈ RationalPowers α ∧ primeVec r = v i := fun i => hv i
    choose r hr hrEq using hW
    have hInd : LinearIndependent ℚ (fun i => primeVec (r i)) := by
      simpa only [hrEq] using hi
    have hy := linearIndependent_logs_of_primeVec (fun i => (hr i).1) hInd
    obtain ⟨i, j, hT⟩ := OMAPort_CA.SixExponentials.six_exponentials
      _ _ (one_alpha_independent hα) hy
    apply hT
    have hp : 0 < (r j : ℝ) := by exact_mod_cast (hr j).1
    fin_cases i
    · have he : Complex.exp (1 * (Real.log (r j : ℝ) : ℂ)) = (r j : ℂ) := by
        rw [one_mul, ← Complex.ofReal_exp, Real.exp_log hp]
        push_cast
        rfl
      change IsAlgebraic ℚ (Complex.exp (1 * (Real.log (r j : ℝ) : ℂ)))
      rw [he]
      exact isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (r j)
    · obtain ⟨s, hs⟩ := (hr j).2
      have he : Complex.exp ((α : ℂ) * (Real.log (r j : ℝ) : ℂ)) = (s : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm,
          ← Real.rpow_def_of_pos hp, hs]
        push_cast
        rfl
      change IsAlgebraic ℚ (Complex.exp ((α : ℂ) * (Real.log (r j : ℝ) : ℂ)))
      rw [he]
      exact isAlgebraic_algebraMap (R := ℚ) (A := ℂ) s
  have prime_coordinate {q r : ℕ} (hq : q.Prime) (hr : r.Prime) :
      primeVec (q:ℚ) ⟨r,hr⟩ = if r=q then 1 else 0 := by
    classical
    by_cases e : r=q
    · subst r
      simp [primeVec,padicValRat.self hq.one_lt]
    · let : Fact r.Prime := ⟨hr⟩
      let : Fact q.Prime := ⟨hq⟩
      simp [primeVec,padicValNat_primes e,e]
  have minor_zero {α : ℝ} (irr : Irrational α) {q : ℕ} (hq : q.Prime)
      (qrat : (q:ℚ) ∈ RationalPowers α) {x y : ℚ} (hrx : x ∈ RationalPowers α)
      (hry : y ∈ RationalPowers α) (s t : PrimeIndex) (hs : s.1 ≠ q) (ht : t.1 ≠ q) :
      primeVec x s * primeVec y t = primeVec y s * primeVec x t := by
    classical
    by_contra det
    let V : Fin 3 → PrimeIndex → ℚ := ![primeVec (q:ℚ),primeVec x,primeVec y]
    have lies : ∀ i, V i ∈ Set.image primeVec (RationalPowers α) := by
      intro i; fin_cases i
      · exact ⟨_,qrat,rfl⟩
      · exact ⟨_,hrx,rfl⟩
      · exact ⟨_,hry,rfl⟩
    apply no_three_rational_power_vectors irr V lies
    rw [Fintype.linearIndependent_iff]
    intro w hw
    have atP (r : PrimeIndex) : w 0 * primeVec (q:ℚ) r + w 1 * primeVec x r + w 2 * primeVec y r = 0 := by
      have h := congrFun hw r
      simpa only [V,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,Pi.add_apply,Pi.smul_apply,
        smul_eq_mul,Pi.zero_apply,add_assoc] using h
    have h₁ := atP s
    have h₂ := atP t
    rw [prime_coordinate hq s.2,if_neg hs,mul_zero,zero_add] at h₁
    rw [prime_coordinate hq t.2,if_neg ht,mul_zero,zero_add] at h₂
    have a : w 1*(primeVec x s * primeVec y t - primeVec y s * primeVec x t)=0 := by
      linear_combination primeVec y t*h₁-primeVec y s*h₂
    have b : w 2*(primeVec x s * primeVec y t - primeVec y s * primeVec x t)=0 := by
      linear_combination primeVec x s*h₂-primeVec x t*h₁
    have a0 := (mul_eq_zero.mp a).resolve_right (sub_ne_zero.mpr det)
    have b0 := (mul_eq_zero.mp b).resolve_right (sub_ne_zero.mpr det)
    have c0 := atP ⟨q,hq⟩
    simp only [prime_coordinate hq hq,if_true,mul_one,a0,b0,zero_mul,add_zero] at c0
    intro i; fin_cases i <;> assumption
  intro α q r s x y irr hq hr hs rq sq hx hy qr xr yr
  have qrat : (q:ℚ) ∈ RationalPowers α := ⟨by exact_mod_cast hq.pos,by simpa using qr⟩
  have d := minor_zero irr hq qrat ⟨hx,xr⟩ ⟨hy,yr⟩ ⟨r,hr⟩ ⟨s,hs⟩ rq sq
  dsimp only [primeVec] at d
  exact_mod_cast d


end PriceTranscendence

namespace PriceCertificate
namespace OddRay

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a000705.R1.H2.R1.lean (harvitronix)
theorem neighbor_series {a : ℝ} (ha : 0 < a) :
    HasSum (fun k : ℕ => ((1/(2*a+1))^2)^k / (2*k+1 : ℝ))
      ((2*a+1)/2 * Real.log (1+a⁻¹)) := by
  apply ((Real.hasSum_log_one_add_inv ha).mul_left ((2*a+1)/2)).congr_fun
  intro k
  rw [pow_add,pow_mul]
  field_simp

theorem power_secant {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (n : ℕ) :
    (n+1:ℝ)*y^n*(x-y) ≤ x^(n+1)-y^(n+1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk := pow_le_pow_left₀ hy hxy (k+1)
    have h1 := mul_le_mul_of_nonneg_right ih hy
    have h2 := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hxy)
    push_cast
    rw [pow_succ x (k+1),pow_succ y (k+1)]
    rw [pow_succ y k] at h1 h2 ⊢
    nlinarith only [h1,h2]

theorem series_tail {x s : ℝ}
    (h : HasSum (fun n : ℕ => x^n/(2*n+1:ℝ)) s) :
    HasSum (fun n : ℕ => x^(n+1)/(2*n+3:ℝ)) (s-1) := by
  have t := (hasSum_nat_add_iff' 1).2 h
  simp only [Finset.sum_range_one,pow_zero,Nat.cast_zero,mul_zero,zero_add,div_one] at t
  apply t.congr_fun
  intro n
  push_cast
  ring

theorem complement_series {x s : ℝ}
    (h : HasSum (fun n : ℕ => x^n/(2*n+1:ℝ)) s) :
    HasSum (fun n : ℕ => 2*x^(n+1)/((2*n+1:ℝ)*(2*n+3))) (1-(1-x)*s) := by
  have t := (h.mul_left x).sub (series_tail h)
  rw [show 1-(1-x)*s=x*s-(s-1) by ring]
  apply t.congr_fun
  intro n
  rw [pow_succ]
  field_simp
  <;> ring

theorem series_squeeze {x y X Y : ℝ} (hy : 0 < y) (hxy : y < x)
    (hxS : HasSum (fun n : ℕ => x^n/(2*n+1:ℝ)) X)
    (hyS : HasSum (fun n : ℕ => y^n/(2*n+1:ℝ)) Y) :
    (x-y)*Y ≤ 3*(X-Y) ∧ 3*(1-x)*(X-Y) < (x-y)*Y := by
  have d := sub_pos.mpr hxy
  constructor
  · have left := hyS.mul_left ((x-y)/3)
    have right := (series_tail hxS).sub (series_tail hyS)
    have comp (n : ℕ) :
        (x-y)/3 * (y^n/(2*n+1:ℝ)) ≤ x^(n+1)/(2*n+3:ℝ)-y^(n+1)/(2*n+3:ℝ) := by
      have coeff : 1/(3*(2*n+1:ℝ)) ≤ (n+1:ℝ)/(2*n+3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]
      rw [←sub_div]
      calc
        _ = (1/(3*(2*n+1:ℝ))) * (y^n*(x-y)) := by field_simp
        _ ≤ ((n+1:ℝ)/(2*n+3)) * (y^n*(x-y)) :=
          mul_le_mul_of_nonneg_right coeff (by positivity)
        _ = ((n+1:ℝ)*y^n*(x-y))/(2*n+3) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (power_secant hy.le hxy.le n) (by positivity)
    have h := hasSum_le comp left right
    linarith
  · have left := hyS.mul_left (2*(x-y)/3)
    have right := (complement_series hxS).sub (complement_series hyS)
    have comp (n : ℕ) :
        2*(x-y)/3*(y^n/(2*n+1:ℝ)) ≤
        2*x^(n+1)/((2*n+1:ℝ)*(2*n+3))-2*y^(n+1)/((2*n+1:ℝ)*(2*n+3)) := by
      have coeff : 2/(3*(2*n+1:ℝ)) ≤ 2*(n+1:ℝ)/((2*n+1)*(2*n+3)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]
      rw [←sub_div,←mul_sub]
      calc
        _ = (2/(3*(2*n+1:ℝ))) * (y^n*(x-y)) := by field_simp
        _ ≤ (2*(n+1:ℝ)/((2*n+1)*(2*n+3))) * (y^n*(x-y)) :=
          mul_le_mul_of_nonneg_right coeff (by positivity)
        _ = 2*((n+1:ℝ)*y^n*(x-y))/((2*n+1)*(2*n+3)) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (power_secant hy.le hxy.le n) (by norm_num)) (by positivity)
    have strict : 2*(x-y)/3*(y^1/(2*(1:ℕ)+1:ℝ)) <
        2*x^(1+1)/((2*(1:ℕ)+1:ℝ)*(2*(1:ℕ)+3))-
          2*y^(1+1)/((2*(1:ℕ)+1:ℝ)*(2*(1:ℕ)+3)) := by
      norm_num
      nlinarith only [sq_nonneg (x-y),mul_pos hy d]
    have h := hasSum_lt (i:=1) comp strict left right
    linarith
end OddRay


namespace OddRay

/-- Square window for the denominator of the central exponent ratio.
All occurrences of the unknown scale are contained in B². -/
theorem square_window {a b u v k : ℝ} (hb : 0 < b) (hab : b < a) (hu : 0 < u) (hv : 0 < v)
    (hray : (2*a+1)*v=(2*b+1)*u)
    (ht : Real.log (1+b⁻¹) = k*Real.log (1+a⁻¹)) :
    u^2-v^2 ≤ 3*u*(2*b+1)^2*(v*k-u) ∧
      3*u*((2*b+1)^2-1)*(v*k-u) < u^2-v^2 := by
  let A := 2*a+1
  let B := 2*b+1
  let X := B/2*Real.log (1+b⁻¹)
  let Y := A/2*Real.log (1+a⁻¹)
  have ha := hb.trans hab
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have BA : B < A := by dsimp [A,B]; linarith
  have hY : 0 < Y := by
    refine mul_pos (div_pos hA (by norm_num)) (Real.log_pos ?_)
    simp [ha]
  have hA' : A=B*u/v := (eq_div_iff hv.ne').mpr hray
  have hXY : u*X=(v*k)*Y := by
    dsimp only [X,Y]
    rw [ht,hA']
    field_simp
  have hxy : (1/A)^2 < (1/B)^2 := by
    have h := one_div_lt_one_div_of_lt hB BA
    nlinarith only [mul_pos (sub_pos.mpr h) (show 0 < 1/B+1/A by positivity)]
  obtain ⟨low,high⟩ := series_squeeze (by positivity : 0 < (1/A)^2) hxy
    (neighbor_series hb) (neighbor_series ha)
  change ((1/B)^2-(1/A)^2)*Y ≤ 3*(X-Y) at low
  change 3*(1-(1/B)^2)*(X-Y) < ((1/B)^2-(1/A)^2)*Y at high
  have eq : u*(X-Y)=(v*k-u)*Y := by nlinarith only [hXY]
  have low' : ((1/B)^2-(1/A)^2)*u ≤ 3*(v*k-u) := by
    apply (le_of_mul_le_mul_right (a:=Y) · hY)
    calc
      _ = u*(((1/B)^2-(1/A)^2)*Y) := by ring
      _ ≤ u*(3*(X-Y)) := mul_le_mul_of_nonneg_left low hu.le
      _ = 3*(u*(X-Y)) := by ring
      _ = _ := by rw [eq]; ring
  have high' : 3*(1-(1/B)^2)*(v*k-u) < ((1/B)^2-(1/A)^2)*u := by
    apply (lt_of_mul_lt_mul_right (a:=Y) · hY.le)
    calc
      _ = 3*(1-(1/B)^2)*((v*k-u)*Y) := by ring
      _ = u*(3*(1-(1/B)^2)*(X-Y)) := by rw [←eq]; ring
      _ < u*(((1/B)^2-(1/A)^2)*Y) := mul_lt_mul_of_pos_left high hu
      _ = _ := by ring
  have xid : ((1/B)^2-(1/A)^2)*u * (u*B^2) = u^2-v^2 := by
    rw [hA']; field_simp
  have xid' : (1-(1/B)^2)*(u*B^2)=u*(B^2-1) := by field_simp
  constructor
  · change _ ≤ 3*u*B^2*(v*k-u)
    calc
      _ = _ := xid.symm
      _ ≤ (3*(v*k-u))*(u*B^2) := mul_le_mul_of_nonneg_right low' (by positivity)
      _ = _ := by ring
  · change 3*u*(B^2-1)*(v*k-u) < _
    calc
      _ = 3*(1-(1/B)^2)*(v*k-u)*(u*B^2) := by linear_combination -3*(v*k-u)*xid'
      _ < _ := mul_lt_mul_of_pos_right high' (show 0 < u*B^2 by positivity)
      _ = _ := xid

end OddRay


namespace OddRay

theorem log_ratio_of_ties {p q a b ε : ℝ} (hp : 1 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (ep : p^ε=(a+1)/a) (eq : q^ε=(b+1)/b) :
    Real.log (1+b⁻¹) = (Real.log q / Real.log p)*Real.log (1+a⁻¹) := by
  have hp0 : 0 < p := by linarith
  have x : 1+a⁻¹ = (a+1)/a := by field_simp
  have y : 1+b⁻¹ = (b+1)/b := by field_simp
  rw [x,y,←ep,←eq,Real.log_rpow hq,Real.log_rpow hp0]
  field_simp [(Real.log_pos hp).ne']

theorem close_below {a b u v : ℕ} {k : ℝ} (hb : 0 < b) (hab : b < a) (hu : 0 < u) (hv : 0 < v)
    (hsmall : k < 8/5) (hd : v ≤ 2*b+1) (hdir : (2*a+1)*v=(2*b+1)*u)
    (ht : Real.log (1+(b:ℝ)⁻¹) = k*Real.log (1+(a:ℝ)⁻¹)) :
    0 < (v:ℝ)*k-u ∧ 2*(v:ℝ)*((v:ℝ)*k-u) < 1 := by
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have huv : v < u := by
    by_contra! bad
    nlinarith only [hdir,Nat.mul_le_mul_left (2*b+1) bad,Nat.mul_lt_mul_of_pos_right (show 2*b+1 < 2*a+1 by omega) hv]
  have hvu : (v:ℝ) < u := by exact_mod_cast huv
  obtain ⟨low,high⟩ := square_window (by exact_mod_cast hb) (by exact_mod_cast hab) hu' hv'
    (by exact_mod_cast hdir) ht
  have pos : 0 < (v:ℝ)*k-u := by
    by_contra! bad
    have hneg := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 3*(u:ℝ)*(2*(b:ℝ)+1)^2) bad
    nlinarith only [hneg,low,mul_pos (sub_pos.mpr hvu) (add_pos hu' hv')]
  have up : (u:ℝ) < 8*(v:ℝ)/5 := by linarith only [pos,mul_lt_mul_of_pos_left hsmall hv']
  have hble : (v:ℝ) ≤ 2*(b:ℝ)+1 := by exact_mod_cast hd
  have hB : (3:ℝ) ≤ 2*(b:ℝ)+1 := by exact_mod_cast (show 3 ≤ 2*b+1 by omega)
  have h9 : (9:ℝ) ≤ (2*(b:ℝ)+1)^2 := by nlinarith [sq_nonneg (2*(b:ℝ)+1-3)]
  have hSq : (v:ℝ)^2 ≤ (2*(b:ℝ)+1)^2 := by gcongr
  have hs : 8*(v:ℝ)^2 ≤ 9*((2*(b:ℝ)+1)^2-1) := by linarith
  have rat : 3*((u:ℝ)^2-v^2) < 4*(u:ℝ)*v := by
    nlinarith only [mul_pos (sub_pos.mpr up) hu',mul_pos (sub_pos.mpr up) hv',
      mul_pos hu' hv',sq_pos_of_pos hv']
  refine ⟨pos,?_⟩
  by_contra! bad
  have h1 := mul_le_mul_of_nonneg_right bad (show 0 ≤ 4*(u:ℝ)*v by positivity)
  have h2 := mul_le_mul_of_nonneg_right hs (show 0 ≤ (u:ℝ)*(v*k-u) by positivity)
  nlinarith only [h1,h2,high,rat]

theorem farey_lower {u v m n c d : ℕ} {k : ℝ} (hv : 0 < v) (hn : 0 < n) (hd : 0 < d)
    (det : c*n=m*d+1) (small : n ≤ 2*v) (big : v < n+d)
    (lower : (m:ℝ) < n*k) (upper : (d:ℝ)*k < c)
    (below : 0 < (v:ℝ)*k-u) (near : 2*(v:ℝ)*((v:ℝ)*k-u) < 1) :
    u*n=m*v := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rcases lt_trichotomy (u*n) (m*v) with less|equal|more
  · have gap : (u:ℝ)*n+1 ≤ m*v := by exact_mod_cast (show u*n+1 ≤ m*v by omega)
    have ns : (n:ℝ) ≤ 2*v := by exact_mod_cast small
    have h := mul_le_mul_of_nonneg_right ns below.le
    nlinarith only [gap,h,near,mul_lt_mul_of_pos_right lower hv']
  · exact equal
  · have hlt : (u:ℝ)*d < c*v := by
      nlinarith only [mul_pos below hd',mul_lt_mul_of_pos_right upper hv']
    have hdv : u*d < c*v := by exact_mod_cast hlt
    have h1 := Nat.mul_le_mul_right d (show m*v+1 ≤ u*n by omega)
    have h2 := Nat.mul_le_mul_right n (show u*d+1 ≤ c*v by omega)
    have h3 := congrArg (fun t : ℕ => t*v) det
    change (c*n)*v=(m*d+1)*v at h3
    nlinarith only [h1,h2,h3,big]
end OddRay


namespace OddRay

theorem window_nat {a b m n K D : ℕ} {k : ℝ} (hb : 0 < b) (hab : b < a)
    (hm : 0 < m) (hn : 0 < n) (hnm : n ≤ m) (hD : 0 < D) (hLK : m*D ≤ n*K)
    (hray : (2*a+1)*n=(2*b+1)*m)
    (ht : Real.log (1+(b:ℝ)⁻¹) = k*Real.log (1+(a:ℝ)⁻¹))
    (lb : (K:ℝ) ≤ D*k) (ub : (D:ℝ)*k ≤ (K:ℝ)+1) :
    (m^2-n^2)*D ≤ 3*m*(2*b+1)^2*(n*(K+1)-m*D) ∧
      3*m*((2*b+1)^2-1)*(n*K-m*D) < (m^2-n^2)*D := by
  obtain ⟨hl,hu⟩ := square_window (u:=(m:ℝ)) (v:=(n:ℝ)) (by exact_mod_cast hb) (by exact_mod_cast hab)
    (by exact_mod_cast hm) (by exact_mod_cast hn) (by exact_mod_cast hray) ht
  have DL : 0 < (D:ℝ) := by exact_mod_cast hD
  have mn : n^2 ≤ m^2 := Nat.pow_le_pow_left hnm _
  have kt : m*D ≤ n*(K+1) := hLK.trans (Nat.mul_le_mul_left n (Nat.le_succ K))
  have B1 : 1 ≤ (2*b+1)^2 := Nat.one_le_pow _ _ (by omega)
  have L : (n:ℝ)*K-(m:ℝ)*D ≤ ((n:ℝ)*k-m)*D := by
    nlinarith only [mul_le_mul_of_nonneg_left lb (Nat.cast_nonneg (α:=ℝ) n)]
  have U : ((n:ℝ)*k-m)*D ≤ (n:ℝ)*(K+1)-(m:ℝ)*D := by
    nlinarith only [mul_le_mul_of_nonneg_left ub (Nat.cast_nonneg (α:=ℝ) n)]
  have low' : ((m:ℝ)^2-n^2)*D ≤ 3*m*(2*(b:ℝ)+1)^2*((n:ℝ)*(K+1)-(m:ℝ)*D) := by
    have p := mul_le_mul_of_nonneg_right hl DL.le
    have q := mul_le_mul_of_nonneg_left U (show 0 ≤ 3*(m:ℝ)*(2*(b:ℝ)+1)^2 by positivity)
    linarith only [p,q]
  have high' : 3*m*((2*(b:ℝ)+1)^2-1)*((n:ℝ)*K-(m:ℝ)*D) < ((m:ℝ)^2-n^2)*D := by
    have p := mul_lt_mul_of_pos_right hu DL
    have hscale : 0 ≤ 3*(m:ℝ)*((2*(b:ℝ)+1)^2-1) := by
      apply mul_nonneg (by positivity)
      nlinarith [sq_nonneg (b:ℝ),Nat.cast_nonneg (α:=ℝ) b]
    have q := mul_le_mul_of_nonneg_left L hscale
    linarith only [p,q]
  constructor
  · exact_mod_cast (show (((m^2-n^2:ℕ):ℝ)) * D ≤
        3*(m:ℝ)*(2*(b:ℝ)+1)^2*((n*(K+1)-m*D:ℕ):ℝ) by
      simpa only [Nat.cast_sub mn,Nat.cast_sub kt,Nat.cast_pow,Nat.cast_add,
        Nat.cast_one,Nat.cast_mul] using low')
  · exact_mod_cast (show 3*(m:ℝ)*(((2*b+1)^2-1:ℕ):ℝ)*((n*K-m*D:ℕ):ℝ)
        < ((m^2-n^2:ℕ):ℝ)*D by
      simpa only [Nat.cast_sub mn,Nat.cast_sub B1,Nat.cast_sub hLK,Nat.cast_pow,Nat.cast_add,
        Nat.cast_one,Nat.cast_ofNat,Nat.cast_mul] using high')

theorem gap_impossible {m n B j K D : ℕ}
    (lo : (m^2-n^2)*D ≤ 3*m*B^2*(n*(K+1)-m*D))
    (hi : 3*m*(B^2-1)*(n*K-m*D) < (m^2-n^2)*D)
    (dvd : n ∣ B)
    (small : 3*m*(n*j)^2*(n*(K+1)-m*D) < (m^2-n^2)*D)
    (large : (m^2-n^2)*D ≤ 3*m*((n*(j+1))^2-1)*(n*K-m*D)) : False := by
  obtain ⟨g,rfl⟩ := dvd
  by_cases h : g ≤ j
  · have bnd : 3*m*(n*g)^2*(n*(K+1)-m*D) ≤
        3*m*(n*j)^2*(n*(K+1)-m*D) := by gcongr
    exact (not_lt_of_ge (lo.trans bnd)) small
  · have h' : j+1 ≤ g := by omega
    have bnd : 3*m*((n*(j+1))^2-1)*(n*K-m*D) ≤
        3*m*((n*g)^2-1)*(n*K-m*D) := by gcongr
    exact (not_lt_of_ge (large.trans bnd)) hi
end OddRay

namespace OddRay
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4800000 in
theorem precise_log :
    (53016685648444289714696352637726418811082698214574562430588868017584868938691093975229068551140918997930577451845547848566118494827573128240711282998121621541238276381198743799931307585757383734336504046750699630971390663377436182410247143709436752869690201195627821523630834735171397363074135946565754851545711017002117465452142742002712587428892345623173363177461560744145296884545427497069241370700176528125886107988995032980899150054362396140:ℝ) ≤ (33449804411348379848125064811974390023731246834116772483897970223227466440738031581551628958306283246663237005992352979087156819287748298410578764837269497726335484013871285690771868430694067904030496773090494756175380190148302404904731387509646378178277065803290788970479249165879373889728650770078259157480196199624688956673266182644848588252370063909220412791607650086442940928509391149204740478515791943889168795471605474985491481326755250176:ℝ)*(Real.log 3/Real.log 2) ∧
      (33449804411348379848125064811974390023731246834116772483897970223227466440738031581551628958306283246663237005992352979087156819287748298410578764837269497726335484013871285690771868430694067904030496773090494756175380190148302404904731387509646378178277065803290788970479249165879373889728650770078259157480196199624688956673266182644848588252370063909220412791607650086442940928509391149204740478515791943889168795471605474985491481326755250176:ℝ)*(Real.log 3/Real.log 2) ≤ (53016685648444289714696352637726418811082698214574562430588868017584868938691093975229068551140918997930577451845547848566118494827573128240711282998121621541238276381198743799931307585757383734336504046750699630971390663377436182410247143709436752869690201195627821523630834735171397363074135946565754851545711017002117465452142742002712587428892345623173363177461560744145296884545427497069241370700176528125886107988995032980899150054362396140:ℝ)+1 := by
  let step (W : ℕ) (s : (ℕ × ℕ × ℕ)) : (ℕ × ℕ × ℕ) :=
    let bit := if 2*W^2 ≤ s.1^2 then 1 else 0
    let d := W*(2^bit)
    (s.1^2/d,s.2.1^2/d+1,2*s.2.2+bit)
  have step_sound {W : ℕ} (hW : 0 < W) (s : (ℕ × ℕ × ℕ)) {z : ℝ} (hz : 0 < z)
      (hl : (s.1:ℝ) ≤ W*z) (hh : (W:ℝ)*z ≤ s.2.1) :
      ∃ w : ℝ, 0 < w ∧ ((step W s).1:ℝ) ≤ W*w ∧ (W:ℝ)*w ≤ (step W s).2.1 ∧
        2*((s.2.2:ℝ)*Real.log 2+Real.log z) =
          ((step W s).2.2:ℝ)*Real.log 2+Real.log w := by
    let bit : ℕ := if 2*W^2 ≤ s.1^2 then 1 else 0
    let d := W*(2^bit)
    have hwr : (0:ℝ) < W := by exact_mod_cast hW
    have hd : 0 < d := by dsimp [d]; positivity
    have hden : (d:ℝ)=(W:ℝ)*(2:ℝ)^bit := by simp [d]
    have lh := Nat.cast_div_le (α:=ℝ) (m:=s.1^2) (n:=d)
    have rh : s.2.1^2 < (s.2.1^2/d+1)*d := by
      have rm := Nat.mod_lt (s.2.1^2) hd
      have de := Nat.mod_add_div (s.2.1^2) d
      rw [Nat.add_mul,one_mul,Nat.mul_comm (s.2.1^2/d) d]
      omega
    have rh' : (s.2.1:ℝ)^2 < ((s.2.1^2/d+1:ℕ):ℝ)*(d:ℝ) := by exact_mod_cast rh
    let w := z^2/(2:ℝ)^bit
    have hw : 0 < w := by dsimp [w]; positivity
    refine ⟨w,hw,?_,?_,?_⟩
    · change ((s.1^2/d:ℕ):ℝ) ≤ (W:ℝ)*w
      apply lh.trans
      rw [Nat.cast_pow,div_le_iff₀ (show (0:ℝ) < d by exact_mod_cast hd),hden]
      have le := mul_self_le_mul_self (Nat.cast_nonneg (α:=ℝ) s.1) hl
      calc
        (s.1:ℝ)^2 ≤ ((W:ℝ)*z)^2 := by simpa only [sq] using le
        _ = _ := by dsimp [w]; field_simp
    · change (W:ℝ)*w ≤ ((s.2.1^2/d+1:ℕ):ℝ)
      apply (le_of_mul_le_mul_right (a:=(d:ℝ)) · (by exact_mod_cast hd))
      calc
        _ = ((W:ℝ)*z)^2 := by rw [hden];dsimp [w]; field_simp
        _ ≤ (s.2.1:ℝ)^2 := by
          simpa only [sq] using mul_self_le_mul_self (by positivity : 0 ≤ (W:ℝ)*z) hh
        _ ≤ _ := rh'.le
    · change _ = ((2*s.2.2+bit:ℕ):ℝ)*Real.log 2+Real.log (z^2/(2:ℝ)^bit)
      rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
      push_cast
      ring
  let walk (W n : ℕ) (s : (ℕ × ℕ × ℕ)) := (step W)^[n] s
  have walk_sound {W : ℕ} (hW : 0 < W) (n : ℕ) (s : (ℕ × ℕ × ℕ)) {z : ℝ} (hz : 0 < z)
      (hl : (s.1:ℝ) ≤ W*z) (hh : (W:ℝ)*z ≤ s.2.1) :
      ∃ w : ℝ, 0 < w ∧ ((walk W n s).1:ℝ) ≤ W*w ∧ (W:ℝ)*w ≤ (walk W n s).2.1 ∧
        (2:ℝ)^n*((s.2.2:ℝ)*Real.log 2+Real.log z) =
          ((walk W n s).2.2:ℝ)*Real.log 2+Real.log w := by
    induction n generalizing s z with
    | zero => exact ⟨z,hz,hl,hh,by simp [walk]⟩
    | succ n ih =>
      obtain ⟨w,hw,hlo,hhi,heq⟩ := step_sound hW s hz hl hh
      obtain ⟨v,hv,vl,vh,veq⟩ := ih (step W s) hw hlo hhi
      exact ⟨v,hv,vl,vh,by rw [pow_succ,mul_assoc,heq]; exact veq⟩
  have ratio_bounds (n h K : ℕ) (hh : 0 < h)
      (check : let s := walk (2*h) n (3*h,3*h,1)
               2*h ≤ s.1 ∧ s.2.1 ≤ 4*h ∧ s.2.2=K) :
      (K:ℝ) ≤ (2:ℝ)^n*(Real.log 3/Real.log 2) ∧
        (2:ℝ)^n*(Real.log 3/Real.log 2) ≤ (K:ℝ)+1 := by
    have hhr : (0:ℝ) < h := by exact_mod_cast hh
    have eql : ((3*h:ℕ):ℝ)=((2*h:ℕ):ℝ)*(3/2) := by push_cast;ring
    obtain ⟨w,hw,lo,hi,eq⟩ := walk_sound (show 0 < 2*h by omega) n (3*h,3*h,1)
      (by norm_num : (0:ℝ) < 3/2) eql.le eql.ge
    obtain ⟨c₁,c₂,c₃⟩ := check
    have lb : ((2*h:ℕ):ℝ) ≤ _ := (Nat.cast_le.mpr c₁).trans lo
    have ub : _ ≤ ((4*h:ℕ):ℝ) := hi.trans (Nat.cast_le.mpr c₂)
    push_cast at lb ub
    have h1 : 1 ≤ w := by nlinarith only [lb,hhr,mul_pos hhr (show 0 < 1 by norm_num : (0:ℝ) < 1)]
    have h2 : w ≤ 2 := by by_contra! bad; nlinarith [mul_pos hhr (sub_pos.mpr bad)]
    have hlog := Real.log_nonneg h1
    have hlog' := Real.log_le_log hw h2
    have hL := Real.log_pos (by norm_num : (1:ℝ) < 2)
    simp only [Nat.cast_one,one_mul] at eq
    rw [c₃, Real.log_div (by norm_num) (by norm_num)] at eq
    rw [←mul_div_assoc,le_div_iff₀ hL,div_le_iff₀ hL]
    constructor <;> nlinarith only [eq,hlog,hlog']
  have h := ratio_bounds 1480 (2^1575) 53016685648444289714696352637726418811082698214574562430588868017584868938691093975229068551140918997930577451845547848566118494827573128240711282998121621541238276381198743799931307585757383734336504046750699630971390663377436182410247143709436752869690201195627821523630834735171397363074135946565754851545711017002117465452142742002712587428892345623173363177461560744145296884545427497069241370700176528125886107988995032980899150054362396140 (by decide) (by decide +kernel)
  have eq : (2:ℝ)^1480 = 33449804411348379848125064811974390023731246834116772483897970223227466440738031581551628958306283246663237005992352979087156819287748298410578764837269497726335484013871285690771868430694067904030496773090494756175380190148302404904731387509646378178277065803290788970479249165879373889728650770078259157480196199624688956673266182644848588252370063909220412791607650086442940928509391149204740478515791943889168795471605474985491481326755250176 := by
    exact_mod_cast (show (2:ℕ)^1480 = 33449804411348379848125064811974390023731246834116772483897970223227466440738031581551628958306283246663237005992352979087156819287748298410578764837269497726335484013871285690771868430694067904030496773090494756175380190148302404904731387509646378178277065803290788970479249165879373889728650770078259157480196199624688956673266182644848588252370063909220412791607650086442940928509391149204740478515791943889168795471605474985491481326755250176 by decide +kernel)
  rwa [eq] at h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem two_three_exclusion {a b u v : ℕ} {ε : ℝ} (hb : 0 < b) (hab : b < a)
    (hu : 0 < u) (hv : 0 < v) (hd : v ≤ 2*b+1) (hV : v ≤ 10^100)
    (ray : (2*a+1)*v=(2*b+1)*u)
    (ep : (2:ℝ)^ε=((a:ℝ)+1)/a) (eq : (3:ℝ)^ε=((b:ℝ)+1)/b) : False := by
  let Valid (K D low upper : ℕ) (r : (ℕ × ℕ × ℕ × ℕ × ℕ)) : Prop :=
    let (m,n,c,d,j) := r
    0 < n ∧ 0 < d ∧ n ≤ m ∧ c*n=m*d+1 ∧ m*D < n*K ∧ (K+1)*d < c*D ∧
    n ≤ 2*low ∧ upper < n+d ∧
    (m=n ∨ m%2≠n%2 ∨ (n.Coprime m ∧
      3*m*(n*j)^2*(n*(K+1)-m*D) < (m^2-n^2)*D ∧
      (m^2-n^2)*D ≤ 3*m*((n*(j+1))^2-1)*(n*K-m*D)))
  letI instValid (K D low upper : ℕ) (r : (ℕ × ℕ × ℕ × ℕ × ℕ)) : Decidable (Valid K D low upper r) := by
    rcases r with ⟨m,n,c,d,j⟩
    dsimp only [Valid]
    infer_instance
  have row_excludes {u v a b K D low upper : ℕ} {k : ℝ}
      (hD : 0 < D) (hv : 0 < v) (hb : 0 < b) (hab : b < a)
      (ray : (2*a+1)*v=(2*b+1)*u)
      (ht : Real.log (1+(b:ℝ)⁻¹) = k*Real.log (1+(a:ℝ)⁻¹))
      (lb : (K:ℝ) ≤ D*k) (ub : (D:ℝ)*k ≤ (K:ℝ)+1)
      (below : 0 < (v:ℝ)*k-u) (near : 2*(v:ℝ)*((v:ℝ)*k-u) < 1)
      (r : (ℕ × ℕ × ℕ × ℕ × ℕ)) (valid : Valid K D low upper r) (vl : low ≤ v) (vh : v ≤ upper) : False := by
    obtain ⟨m,n,c,d,j⟩ := r
    obtain ⟨hn,hd,hnm,det,l,u',nlo,nhi,cases⟩ := valid
    have hm : 0 < m := hn.trans_le hnm
    have hDR : (0:ℝ) < D := by exact_mod_cast hD
    have hlR : (m:ℝ) < n*k := by
      have h : (m:ℝ)*D < n*K := by exact_mod_cast l
      apply (lt_of_mul_lt_mul_right (a:=(D:ℝ)) · hDR.le)
      nlinarith only [h,mul_le_mul_of_nonneg_left lb (Nat.cast_nonneg (α:=ℝ) n)]
    have huR : (d:ℝ)*k < c := by
      have h : ((K:ℝ)+1)*d < c*D := by exact_mod_cast u'
      apply (lt_of_mul_lt_mul_right (a:=(D:ℝ)) · hDR.le)
      nlinarith only [h,mul_le_mul_of_nonneg_right ub (Nat.cast_nonneg (α:=ℝ) d)]
    have idn := farey_lower hv hn hd det (by omega) (by omega) hlR huR below near
    have eq : (2*a+1)*n=(2*b+1)*m := Nat.eq_of_mul_eq_mul_right hv (by
      calc
        (2*a+1)*n*v = ((2*a+1)*v)*n := by ring
        _ = (2*b+1)*(u*n) := by rw [ray]; ring
        _ = (2*b+1)*m*v := by rw [idn]; ring)
    rcases cases with same | parity | ⟨cop,sm,lg⟩
    · subst m
      have := Nat.eq_of_mul_eq_mul_right hn eq
      omega
    · have h := congrArg (·%2) eq
      simp [Nat.add_mod,Nat.mul_mod] at h
      exact parity h.symm
    · have dvd : n ∣ (2*b+1) :=
        cop.dvd_of_dvd_mul_left ⟨2*a+1,by simpa [Nat.mul_comm] using eq.symm⟩
      obtain ⟨w₁,w₂⟩ := window_nat hb hab hm hn hnm hD l.le eq ht lb ub
      exact gap_impossible w₁ w₂ dvd sm lg
  let coverage (K D limit : ℕ) (rows : List (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ))) (lo : ℕ) : Bool :=
    rows.foldr (fun item rest low => decide (Valid K D low item.1 item.2) && rest (item.1+1)) (fun low => decide (limit<low)) lo
  have coverage_sound {a b u v K D limit : ℕ} {k : ℝ} (hD : 0 < D) (hu : 0 < u) (hv : 0 < v)
      (hb : 0 < b) (hab : b < a) (hsmall : k < 8/5) (hd : v ≤ 2*b+1) (hend : v ≤ limit)
      (ray : (2*a+1)*v=(2*b+1)*u) (ht : Real.log (1+(b:ℝ)⁻¹)=k*Real.log (1+(a:ℝ)⁻¹))
      (lb : (K:ℝ) ≤ D*k) (ub : (D:ℝ)*k ≤ (K:ℝ)+1)
      (rs : List (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ))) (lo : ℕ) (hl : lo ≤ v) (check : coverage K D limit rs lo) : False := by
    obtain ⟨below,near⟩ := close_below hb hab hu hv hsmall hd ray ht
    induction rs generalizing lo with
    | nil => simp [coverage] at check; omega
    | cons r rs ih =>
      rcases r with ⟨hi,r⟩
      simp only [coverage,List.foldr_cons,Bool.and_eq_true,decide_eq_true_eq] at check
      by_cases h : v ≤ hi
      · exact row_excludes hD hv hb hab ray ht lb ub below near r check.1 hl h
      · exact ih (hi+1) (by omega) check.2
  let K : ℕ := 53016685648444289714696352637726418811082698214574562430588868017584868938691093975229068551140918997930577451845547848566118494827573128240711282998121621541238276381198743799931307585757383734336504046750699630971390663377436182410247143709436752869690201195627821523630834735171397363074135946565754851545711017002117465452142742002712587428892345623173363177461560744145296884545427497069241370700176528125886107988995032980899150054362396140
  let D : ℕ := 33449804411348379848125064811974390023731246834116772483897970223227466440738031581551628958306283246663237005992352979087156819287748298410578764837269497726335484013871285690771868430694067904030496773090494756175380190148302404904731387509646378178277065803290788970479249165879373889728650770078259157480196199624688956673266182644848588252370063909220412791607650086442940928509391149204740478515791943889168795471605474985491481326755250176
  let k : ℝ := Real.log 3/Real.log 2
  have ht := log_ratio_of_ties (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 3)
    (by exact_mod_cast (hb.trans hab)) (by exact_mod_cast hb) ep eq
  have lb : (K:ℝ) ≤ D*k := precise_log.1
  have ub : (D:ℝ)*k ≤ (K:ℝ)+1 := precise_log.2
  have hsmall : k < 8/5 := by
    have h : 5*(K+1) < 8*D := by decide +kernel
    have h' : 5*((K:ℝ)+1) < 8*(D:ℝ) := by exact_mod_cast h
    have hD : (0:ℝ) < D := by exact_mod_cast (show 0 < D by decide)
    by_contra! bad
    nlinarith only [h',ub,mul_le_mul_of_nonneg_left bad hD.le]
  let rows : List (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ)) := [
    (1,1,1,2,1,0),
    (6,3,2,8,5,0),
    (52,19,12,65,41,1),
    (358,84,53,485,306,1),
    (16265,1054,665,24727,15601,2),
    (111201,50508,31867,125743,79335,0),
    (301738,176251,111202,301994,190537,0),
    (682812,780239,492276,301994,190537,0),
    (1444960,1988215,1254424,301994,190537,0),
    (2969256,4404167,2778720,301994,190537,0),
    (6017848,9236071,5827312,301994,190537,0),
    (21372010,16785921,10590737,17087915,10781274,0),
    (42934558,50961751,32153285,17087915,10781274,0),
    (225644605,85137581,53715833,272500658,171928773,1),
    (623217984,357638239,225644606,630138897,397573379,0),
    (1418364742,1617916033,1020791364,630138897,397573379,0),
    (3008658258,4138471621,2611084880,630138897,397573379,0),
    (6189245290,9179582797,5791671912,630138897,397573379,0),
    (12776063960,9809721694,6189245291,10439860591,6586818670,0),
    (25949701300,30689442876,19362882631,10439860591,6586818670,0),
    (52296975980,72448885240,45710157311,10439860591,6586818670,0),
    (202998658632,103768467013,65470613321,217976794617,137528045312,0),
    (478054749256,539722056247,340526703945,217976794617,137528045312,0),
    (6162414764359,1193652440098,753110839881,8573543875303,5409303924479,1),
    (17734133453198,9767196315401,6162414764360,18340740190704,11571718688839,0),
    (40877570830876,46448676696809,29305852142038,18340740190704,11571718688839,0),
    (483615324366282,83130157078217,52449289519716,683381996816440,431166034846567,1),
    (6234549927241962,766512153894657,483615324366283,9115015689657667,5750934602875680,2),
    (136676483074956902,9881527843552324,6234549927241963,206745572560704147,130441933147714940,2),
    (664678765593058625,423372672964960618,267118416222671843,630118245525664765,397560349370386783,0),
    (1459799464333832191,1683609164016290148,1062239114963445409,630118245525664765,397560349370386783,0),
    (3050040861815379323,4204082146118949208,2652480512444992541,630118245525664765,397560349370386783,0),
    (8883004169223466128,6724555128221608268,4242721909926539673,7354673373747273033,4640282259296926456,0),
    (18163568687817319040,21433901875716154334,13523286428520392585,7354673373747273033,4640282259296926456,0),
    (50247984153525417449,36143248623210700400,22803850947114245497,43497921996957973433,27444133206411171953,0),
    (127940101513462006852,79641170620168673833,50247984153525417450,123139092617126647266,77692117359936589403,0),
    (333572320386860603108,202780263237295321099,127940101513462006853,325919355854421968365,205632218873398596256,0),
    (744836758133657795620,854618974946139257829,539204539260259199365,325919355854421968365,205632218873398596256,0),
    (1567365633627252180644,2158296398363827131289,1361733414753853584389,325919355854421968365,205632218873398596256,0),
    (3212423384614440950692,4765651245199202878209,3006791165741042354437,325919355854421968365,205632218873398596256,0),
    (6502538886588818490788,9980360938869954372049,6296906667715419894533,325919355854421968365,205632218873398596256,0),
    (38887293218019448937880,12261796429850908150604,7736332199829210068325,49373105075258054570781,31150961018190238869556,1),
    (101189215254399926676992,111008006580367017292166,70038254236209687807437,49373105075258054570781,31150961018190238869556,0),
    (225793059327160882155216,308500426881399235575290,194642098308970643285661,49373105075258054570781,31150961018190238869556,0),
    (475000747472682793111664,703485267483463672141538,443849786454492554242109,49373105075258054570781,31150961018190238869556,0),
    (973416123763726615024560,1493454948687592545274034,942265162745536376155005,49373105075258054570781,31150961018190238869556,0),
    (3473229337418774934657365,2727782575569043909543559,1721039188200292347893905,2777155680644301964114340,1752190149218482586763461,0),
    (175413657020157229319631760,5504938256213345873657899,3473229337418774934657366,272519130235098249773351391,171940427682738454384974395,3),
    (522767741723052913024237916,278024068491311595647009290,175413657020157229319631761,550543198726409845420360681,347354084702895683704606156,0),
    (2961192793318160248825795740,828567267217721441067369971,522767741723052913024237917,3864812267597295609689840565,2438425051595107335801557824,1),
    (14283196224867748331104740787,4693379534815017050757210536,2961192793318160248825795741,17944950872042346761961472173,11322003431549588082278945047,1),
    (113742802057218933735813688386,40583281278899710574680154882,25605199656417336413383685835,139694794708741478486001936819,88137602400801597322430002552,1),
    (290018006858822128380673693490,319972870696382667546684028520,201880404458020531058243690939,139694794708741478486001936819,88137602400801597322430002552,0),
    (668173616118445854083777389533,459667665405124146032685965339,290018006858822128380673693491,599362460113865624518687902158,378155609259623725703103696043,0),
    (1424484834637693305489984781619,1658392585632855395070061769655,1046329225378069579786881085577,599362460113865624518687902158,378155609259623725703103696043,0),
    (37451688512927616592938370649044,3456479965974452268626125476129,2180796053156940756896192173706,55903041915705101922536695520222,35270892459770675836042178475339,2),
    (326161216350563845551964374972874,115262563797384656113699516516573,72722580972698292428980549124384,401690733307859070263635245069941,253438635377865553122983825848491,1),
    (905761068078993244226912575794240,516953297105243726377334761586514,326161216350563845551964374972875,918644030413102796640970006656455,579599851728429398674948200821366,0),
    (2391121987886415887128773352409847,1435597327518346523018304768242969,905761068078993244226912575794241,2354241357931449319659274774899424,1485360919807422642901860776615607,0),
    (15832092847125917965674500891074694,3789838685449795842677579543142393,2391121987886415887128773352409848,21303434785180428533047172490611389,13440970859239502078545727538664847,1),
    (71987098271970342166986184398143930,46396708255810652908771924524365171,29273063706365420044220228429739542,67700143040991081441819097014976560,42714034565604922122765955968404389,0),
    (1075024230103782300730535219267339268,181796994337792815792410118554318291,114701132837575264289752140366548320,1522076097743333607781100045449522888,960323097266207036440783078900790949,1),
    (2995670424636196373612101377068921166,3225949189824460031354610209453364067,2035347327369989337171318298168130218,1522076097743333607781100045449522888,960323097266207036440783078900790949,0),
    (6836962813701024519375233692672084962,9314253580797794462479010391251455619,5876639716434817482934450613771294014,1522076097743333607781100045449522888,960323097266207036440783078900790949,0),
    (14634248724668256075191250464244960874,10836329678541128070260110436700978507,6836962813701024519375233692672084963,12358405776284461678041210482150501395,7797285910967231555816016771572875912,0),
    (51700032084971999781389768164307758536,23194735454825589748301320918851479902,14634248724668256075191250464244960875,58747876685935641174643852319853461199,37065783360303743706198517700062797662,0),
    (140465847530247743268978054028678314735,81942612140761230922945173238704941101,51700032084971999781389768164307758537,140690488826696872097589025558558402300,88765815445275743487588285864370556199,0),
    (317997478420799230244154625757419427133,363323589794154975118123224355821745701,229231662975523486756566339893048870935,140690488826696872097589025558558402300,88765815445275743487588285864370556199,0),
    (1360755729128472664464206788894048264734,504014078620851847215712249914380148001,317997478420799230244154625757419427134,1652732724689252413744725775301698846303,1042758250707673434220052163136628837601,1),
    (3764269708964618763148465740924725367070,2156746803310104260960438025216078994304,1360755729128472664464206788894048264735,3809479527999356674705163800517777840607,2403513979836146098684258952030677102336,0),
    (9932053397765383624981190433880127836477,5966226331309460935665601825733856834911,3764269708964618763148465740924725367071,9775705859308817610370765626251634675518,6167783688800764861832724692955402469407,0),
    (22267620775366913348646639819790932775291,25517638049927096156407133078237126185947,16099837086566148486813915126835530305885,9775705859308817610370765626251634675518,6167783688800764861832724692955402469407,0),
    (179183724453642980223393170721464091039936,54844755627853548987519429956992030212501,34603188152968443072312089205701737714106,229154728370723013560448485454219755525522,144580536300674537151081081515762353325831,1),
    (1115873318563627089274503838227441686423134,513154212369299576108416400865431541263545,323764260754317517374474252237226444365768,1255463153109322165777281287185082838052612,792109057809309571900029585990215242057367,0),
    (33227809456149232811867097797690383026225900,3024080518587943907662978975235597217368769,1907982376372936661174533424217656928480502,49640751450516424688384944890954638315952916,31319827079776296150692564373472726097745399,2),
    (95867463615701825113252226544635835221716698,102305583419620793284432868757144873849274601,64547636535925528962559662171163109123971300,49640751450516424688384944890954638315952916,31319827079776296150692564373472726097745399,0),
    (221146771934807009716022484038526739612698294,300868589221686492037972648320963427113086265,189826944855030713565329919665054013514952896,49640751450516424688384944890954638315952916,31319827079776296150692564373472726097745399,0),
    (2808452416240192660684558096905466848912626032,400150092122719341414742538102872703744992097,252466599014583305866715048411999465710443694,4051141672677709838835810325919681675765873886,2555985817225609354817843048493467383202182339,1),
    (75575748639470618532616353568035605454930459196,4451291764800429180250552864022554379510865983,2808452416240192660684558096905466848912626033,115333435792688439345099631926483541163537523461,72767296223230425871931795471130138606017833164,2),
    (369453385948632514681028093549461626727914417885,235118163350177307870449816716989636706585912905,148343044862701044404548149039165744060948292361,350451599142865747215549448643473177870123436366,221110341085931470276479944510295882666966125525,0),
    (960017112983196499638536131609219136122794961296,585569762493043055085999265360462814576709349271,369453385948632514681028093549461626727914417886,936021361635908802301548714003935992446832785637,590563727034563984957508038059757509394880543411,0),
    (30051599687372013192282347261770313774230715132862,2457612485764860659689096693368334799470374920545,1550580840017760484596044169668976645517675504708,45173046105403400676705289194633962382913581355447,28501018847354252707686303092101337128713039628155,2),
    (87053637382080518607654953445972988031656794389172,92803704696571662013099675082636259565297537631439,58552618534726265899968650353871650902943754761018,45173046105403400676705289194633962382913581355447,28501018847354252707686303092101337128713039628155,0),
    (201057712771497529438400165814378336546508952901792,273495889118185264719920831861172109096951863053227,172556693924143276730713862722276999417795913273638,45173046105403400676705289194633962382913581355447,28501018847354252707686303092101337128713039628155,0),
    (601622557474474827830604453273466032994009183200670,454188073539798867426741988639707958628606188475015,286560769313560287561459075090682347932648071786258,499361119645202268103447277834341921011519769830462,315061788160914540269145378182783685061361111414413,0),
    (1518306903109864195930354284729715751049379477815754,953549193185001135530189266474049879640125958305477,601622557474474827830604453273466032994009183200671,1452910312830203403633636544308391800651645728135939,916684345635389368099749831456249718055370294615084,0),
    (16099753376734031327403292678753407228549165072772633,2406459506015204539163825810782441680291771686441416,1518306903109864195930354284729715751049379477815755,23111045866967044256108068841350366923277590906108683,14581446473624167131472938394023691477499785594956879,1),
    (111179966734028355095892694466544134848794776031592682,25517505372982248795271894652132808603569362592550099,16099753376734031327403292678753407228549165072772634,150698572731878288232467542102014409941124403868859178,95080213357294323768489401787790727620245610958820049,1),
    (301340393448617002632871498042125590089285997949232780,326914650836738825260206978856161628485818170330268455,206260180091322678864382096254334862469040386990412732,150698572731878288232467542102014409941124403868859178,95080213357294323768489401787790727620245610958820049,0),
    (1854823313918794245583508512004284046470314103435898832,929708941764251978190077147264219268250315785805705167,586581033520499973938339703405497772950022830825692928,2010116456260382244612621836630452946441755975480269512,1268242280398294271645168808598786273520291272610205905,0),
    (4977888908235882762812185832607354366460919479482003570,2939825398024634222802698983894672214692071761285974679,1854823313918794245583508512004284046470314103435898833,4949941854285016467415320820525125161133827736766244191,3123065594317088517228677320603070319990605376046104738,0),
    (11224020096870059797269540473813495006442130231574213046,12839709106594667157633340624944922536959727234818463061,8100954502552971280040863153210424686451524855528108309,4949941854285016467415320820525125161133827736766244191,3123065594317088517228677320603070319990605376046104738,0),
    (23716282474138413866184249756225776286404551735758631998,32639476523734733027294623907045423181495038181883439825,20593216879821325348955572435622705966413946359712527261,4949941854285016467415320820525125161133827736766244191,3123065594317088517228677320603070319990605376046104738,0),
    (81786286485764801421883950039085326092705762608024416115,62339127649444831831786548830196174148298004602480904971,39331610445723856452327636359241127886357578615989155689,67289069503729848299201869650721299309431832339247149162,42454676040040944969556313679844198206348183992035260427,0),
    (206027249011570547813324213758014850391759709208084092658,129628197153174680130988418480917473457729836941728054133,81786286485764801421883950039085326092705762608024416116,196917266656904528430190288131638772767161669280975203295,124240962525805746391440263718929524299053946600059676543,0),
    (454509174063182040596204741195873898989867602408203445744,523462730466983736991368994744195018992053175503678460723,330268211537376294204764477476944374690813655808143769202,196917266656904528430190288131638772767161669280975203295,124240962525805746391440263718929524299053946600059676543,0),
    (2605937147447603585703016860776916939960142273225207102664,1311131797094601850712130147270750110060699852627579273903,827232061640599279770525532352662471887029442208382475374,2819180860846108229854450582673138992888561374536133751101,1778705085807004305932491328424254468073112831016824627291,0),
    (6163347319061612197567999517625425876106367935258856357246,6949493518786818310421031312617028095837822601699846776105,4384642233254607891635508189201171408033255104242031729956,2819180860846108229854450582673138992888561374536133751101,1778705085807004305932491328424254468073112831016824627291,0),
    (13278167662289629421297964831322443748398819259326154866410,18226216962171251229838833643309584067392068099844381780509,11499462576482625115365473502898189280325706428309330239120,2819180860846108229854450582673138992888561374536133751101,1778705085807004305932491328424254468073112831016824627291,0),
    (46122091268456306207853334275311686645601879659837380633022,35141302127247900608965537139348418024723436347061184287115,22171693091324650950960421473443716088764383414410278002866,37960482988094008838819987722021557017611997721597318038216,23950398177131655256892912801867970556837496245427102630157,0),
    (623537584667063635958986258380919896949661931823313050859455,73101785115341909447785524861369975042335434068658502325331,46122091268456306207853334275311686645601879659837380633023,915181904372196922212246286058461257525637206545499345942188,577415493398607329751132924105608210304060052163475670226433,2),
    (1824490662732734601669105440867448004203383915810101771945344,988283689487538831660031810919831232567972640614157848267519,623537584667063635958986258380919896949661931823313050859456,1903465593859735753872278096978292490093609847159657194209707,1200953078065670965710119182486528107253721983986788721085889,0),
    (40531721708444943341640039286088217556196098681346365130491930,4795214877207010339404588004876416212755192334933472236686933,3025443740798405567379224623353976111457105899796890493031234,59446044120343859826727334155495287043155917866361324034452903,37506277967646537774260814662734241444738992781549474637460697,2),
    (564418660177430801215581325381881069675288275639052221333855799,64241258997550870166131922160371703255911110201294796271139836,40531721708444943341640039286088217556196098681346365130491931,830341152090954301820310400079955726114089240281898879288130935,523886938468985857873941286095792852119092176957705856203363869,2),
    (1612192537115402516963463897573466773913472629554463933740583537,1724923563179459473806752722320283155484089590765092554847401706,1088305598646416659089522611477673921794380452596758077537219669,830341152090954301820310400079955726114089240281898879288130935,523886938468985857873941286095792852119092176957705856203363869,0),
    (3748272012699790891800869081242726399946037436066633723684530944,2555264715270413775627063122400238881598178831046991434135532641,1612192537115402516963463897573466773913472629554463933740583538,3385605867361368077447373522480194607712268071328890313423663576,2136079475584388374837405183669259626032564806512169789943947407,0),
    (8020430963868567641475679448581245652011167049090973303572425758,9326476449993149930521810167360628097022714973704772060982859793,5884351488284179266638274264911986025978602242578803513628478352,3385605867361368077447373522480194607712268071328890313423663576,2136079475584388374837405183669259626032564806512169789943947407,0),
    (26721259305659077157138384815508789434185158130742795556864588552,19483294052077254162863930734801211920159519187691443001253850521,12292589915037344391150489815919764904076296662115312883460320573,22868899919438622240311304257281406527871787259020333314677514097,14428669390621732765987894999589024530108861468627482673404267980,0),
    (55578598086902542689114174814686838494402881067997760903673124512,65221093890954498643486539249364024975903093705732109630608878715,41149928696280809923126279815097813964294019599370278230268856533,22868899919438622240311304257281406527871787259020333314677514097,14428669390621732765987894999589024530108861468627482673404267980,0),
    (113293275649389473753065754813042936614838326942507691597290196432,156696693568708987604731756278489651087390242741813442889318935103,98864606258767740987077859813453912084729465473880208923885928453,22868899919438622240311304257281406527871787259020333314677514097,14428669390621732765987894999589024530108861468627482673404267980,0),
    (443016592158104938995949934619921241181309575914427623295644412565,339647892924217965527222190336740903310364540813976109406739047879,214293961383741603114981019810166108325600357222900070311120072293,362516792843656587767533494594022309838236328072996442721416561976,228722630774363335880968914809755132855709218691527552984524340273,0),
    (6873971513145937420820217934108573750575352857407941902419190528762,702164685767874553294755684930763213148600868886972552128155609855,443016592158104938995949934619921241181309575914427623295644412566,10192822393593900333894113083624707293918648492490612172515595099946,6430954920987832481824267999488652509394043281493514279123546116197,2),
    (59650660657522912092402211733877557549271627837099339005294492696036,21087809472955675221082981852180177800985897853868196897159345809747,13304926434133769902644485933597226259969396138901456181542736644960,73456250812460925997143058640165240696876342054095202863993632529187,46345734223389142189757725800280331289302231698197882823751756051077,1),
    (225297716195957878466964361001913003937117115209495899839635234139187,94544060285416601218226040492345418497862239907963399761152978338934,59650660657522912092402211733877557549271627837099339005294492696037,262544371383294128433595139624856077692600821870022002386299589207055,165647055538434966374562149268035446387845487372396560834340741443151,0),
    (947536599007220656057615169807932347037770692536181482182292692607828,619632803052004858085416319742057573883063883648007404533752156753044,390944771734392844841526510269948450324962602581892460673975975582339,882177174435298986519011459366913651575664705518029406920051745960099,556591827272827811216088659537983896712808089954289021508316717025490,0),
    (2060720253552876278489792488883900140463386872444759525198926126658808,2383987151922602831123439238475884877034393294684066218373855648673242,1504128426280048467273703829345916243750578782490470503690609409633319,882177174435298986519011459366913651575664705518029406920051745960099,556591827272827811216088659537983896712808089954289021508316717025490,0),
    (5791215988924235990627850956381751971065198014752386114922802404394087,4148341500793200804161462157209712180185722705720125032213959140593440,2617312080825704089705881148421884037176194962399048546707242843684299,5030518675228499790680473616576625831761387411238154439134010886553539,3173903908098531900921969807959867933889003052353337568215559560709789,0),
    (12139023805121299792471790572301487838843204119459061251353921525813665,14209378851250200385522409390362963843708497528196433910481980913700518,8965119897022767891549820764341619904954201067105723683138361965103877,5030518675228499790680473616576625831761387411238154439134010886553539,3173903908098531900921969807959867933889003052353337568215559560709789,0),
    (140990253327077017141465813230312069888478867598664926944340889339420883,24270416201707199966883356623516215507231272350672742788750002686807596,15312927713219831693393760380261355772732207171812398819569481086523455,199193848288886099525747326604706349889611566216620096749134032381014307,125677325613857185448072052850050714115746660426852528124771408252897429,1),
    (407657832268011219731003679310674853892704395624182382013453186931739196,223464264490593299492630683228222565396842838567292839537884035067821903,140990253327077017141465813230312069888478867598664926944340889339420884,422658112779479399018378009832928915286454404783912936287018067448836210,266667578940934202589537866080362784004225528025517455069112297592318313,0),
    (1897298908012979081513552583323062199575043110522246983122925045319275100,646122377270072698511008693061151480683297243351205775824902102516658113,407657832268011219731003679310674853892704395624182382013453186931739197,2361025244589697494551404089016383357336346134837530263761724374998810549,1489641075744967861782548904012387345682338714898064601109471858387535904,1),
    (4876581059502914805078650391347836890939720540318376185341868762094346908,5368172866449467687613816871093918195355989513026266303348350852514279211,3386939983757946943296101487335449545257381825420311584232396903706811005,2361025244589697494551404089016383357336346134837530263761724374998810549,1489641075744967861782548904012387345682338714898064601109471858387535904,0),
    (17201367497730668919070045302757610510291134655127075376231096816126373337,12451248600218560171268029138143068267365027917538857094633523977510710858,7855863210992850528643748199372611582304397970114505387560812478869418717,14812273844808257665819433227159451624701374052376387358395248352509521407,9345504286737818390426297103384998927986736685012569988670284337256954621,0),
    (43748239282199156228566387708900219948569005995266720741132477969509701296,27263522445026817837087462365302519892066401969915244453028772330020232265,17201367497730668919070045302757610510291134655127075376231096816126373338,42075796289835075502906895592461971516767776022291631811424020682529753672,26546871784468487309496342406142609438277871340139645364901381153383327959,0),
    (157791589631065955995195505532843269283984889325939807588298815061912431849,69339318734861893339994357957764491408834177992206876264452793012549985937,43748239282199156228566387708900219948569005995266720741132477969509701297,180754433759558862182895611507990954334436132006705384340329606707629725546,114043350348866799766629117823943049335415883330673086847166337092402730553,1),
    (903001298504196579742606645488159395755340329960372124788660412401964889802,250093752494420755522889969465755445743270309998912260604782399720179711483,157791589631065955995195505532843269283984889325939807588298815061912431850,1181129443737241884274455489371012737307517372002354426759459205588348571478,745209708873130623747411139955316126471355440634432317200361597340052457953,1),
    (2393420716250457827237428925398791648698051211229236759189383607082069805708,2612352639968904524071800948207780920358305054003621114123700810896876854439,1648211007377327203490017785443475522226695770594804441989022009742017347756,1181129443737241884274455489371012737307517372002354426759459205588348571478,745209708873130623747411139955316126471355440634432317200361597340052457953,0),
    (19892575438876793241646842543145649316055765130468326390715430453996610903624,3793482083706146408346256437578793657665822426005975540883160016485225425917,2393420716250457827237428925398791648698051211229236759189383607082069805709,27735504029680266742698250552422568340968274354044183212941579320984926552897,17499154722626335414409413617746857667357713919239089631526046846914541097916,1),
    (54890884884129464070465669778639364650771192968946505653767524147825693099456,59264490143066679893742757542423930339602371134094341966766318658455078531711,37391730161503128656056256160892506983413479049707416022241477300911152001541,27735504029680266742698250552422568340968274354044183212941579320984926552897,17499154722626335414409413617746857667357713919239089631526046846914541097916,0),
    (377055932040154875011547401674279177609304197148937829298804518213533642279071,142471002232107480121837509199691635362507194196226891605591056621409858190402,89889194329382134899284497014133079985486620807424684916819617841654775295289,455148510726002707108210778151497474428489856942724858029714749185214501124103,287166737710772740112262904660146097623817576341513144381984900371878866983783,1),
    (12730012495035883615493327159911358958730856082256461511242534001418489062193158,597619512958110187230048287351189109790997051138951749635305805806624359314505,377055932040154875011547401674279177609304197148937829298804518213533642279072,19578972925385528698469755973389548987740395493389180846359500534997193999188263,12352956562995728740481779758237079781121551885107523681943729483204955419914087,3),
    (37812981553067495971468434078059797698583264049620446704428797486041933544300404,20176592438343638885699804260740738097531392544528132595994806340803818358502768,12730012495035883615493327159911358958730856082256461511242534001418489062193159,39755565363729167584169560234130287085271788037917313442354306875801012357691031,25082969058031612355975106918148438739852407967363985193186263484623444482107246,0),
    (743529618566314035813875354401284595012934424910152472577333415719420181823814940,59932157802072806469869364494871025182803180582445446038349113216604830716193799,37812981553067495971468434078059797698583264049620446704428797486041933544300405,1118534405801039684041818121141808740375729038521935342132638344774687965249179413,705716637013246539842406920323224797314351160860532025872904618233378248279514536,2),
    (3679835111278502683097908337928363177366088860501141916182238281111058975574774299,1178466563603112490511687485636679765558532219104380788170987457991292795965373212,743529618566314035813875354401284595012934424910152472577333415719420181823814941,4653934096610377155576880578051848037051325695835077706645600718748566353145299049,2936305492712188647284032983527078582353154435590989443604904865391638793750959359,1),
    (42633149116656336629575680912259729140668614212143777602327763744407825409705361312,10486334756823866801665448641740375839661183610774536201462188895488425502255971310,6616140603990691330381941321455441759719243296092131359787143146502697769325733659,57085607880729711163904123786753727235357243749707758713956545196190693864425155599,36017008512665645299193739590804287380949370916051646242540620597905127640379627654,1),
    (193317323771309609156732580596932320424185341172442493932277389282531033740549605587,124657550518283289129473696215247830310375671110190053629375279287869813231106282508,78650157629321981928769420503064016521617985128195423844868384342312953050084988967,181743158399013000293377820002001557545732914859897812343331824484060507095531438107,114667166141987627227963160093868303902567356044247070087409004940218080690464616621,0),
    (422651656055284863612658900784668928229320053260936634107095399162967195121478838829,488143867316309289716229336219250945401841500829985678316038928255990827422169158722,307984489913297236384695740690800624326752697216689564019686394222749114431014222209,181743158399013000293377820002001557545732914859897812343331824484060507095531438107,114667166141987627227963160093868303902567356044247070087409004940218080690464616621,0),
    (959970478252557354453280961663206160361207462566120338301599803266152470933422294280,669887025715322290009607156221252502947574415689883490659370752740051334517700596829,422651656055284863612658900784668928229320053260936634107095399162967195121478838830,851630184114335290302984976223254060493307330549781303002702577224111841613232034936,537318822197272490840622060878537232131887409305183704194504404103185275811943455451,0),
    (2034608122647102336134525083420280624624982281176487746690608611472523022557309205182,2373147393943992870615577108667760623934189076789446096664775907188275017744164666701,1497289300449829845293903022541743392493094871871304042496104207369337746745365749732,851630184114335290302984976223254060493307330549781303002702577224111841613232034936,537318822197272490840622060878537232131887409305183704194504404103185275811943455451,0),
    (4183883411436192299497013326934429553152531918397222563468626227885264125805083026986,5779668130401334031827517013560776865907418398988571308675586216084722384197092806445,3646564589238919808656391266055892321020644509092038859274121823782078849993139571536,851630184114335290302984976223254060493307330549781303002702577224111841613232034936,537318822197272490840622060878537232131887409305183704194504404103185275811943455451,0),
    (9979723289464202071515892836504470802700726064709996239520765668080084079045996420326,7482928498630004612433486966007284986894033060088133914680991370532946067423556876317,4721202233633464790337635387812966785284419327702406267663130631988449401617026482438,8334558682744339902736471942230539047387340390637915217683693947757057909036788911253,5258521055830737281178257448691504017416306737007589971857635036091634677428969937889,0),
    (25217967634759141424210043121700445622817758866427582450899166372251802835520962778542,15817487181374344515169958908237824034281373450726049132364685318290003976460345787570,9979723289464202071515892836504470802700726064709996239520765668080084079045996420327,24152045864118684417906430850468363081668713841363964350048379266047061885497134698823,15238244345294939352694150285195974820117032801717586211378400704171718756474966358216,0),
    (298431728205673504791023504133470917920660574478733766847321370239136369900446470315528,64121578909611713350982820609174550197618801133453977832461443850384127747454615185216,40456211980054080776904193406896420442934791668145168662277567076423521591995929136759,408881519321788964523803354505515664267381520642087831344817042368351828370224825810119,257975516225619424014119310726574497477725782810588598185043803162712848308450541178770,1),
    (814382760656912352819262125586619912876112140099910963217408976564562066517347552673068,881884617553189642398589529620205878732381842417629640522095528587087784487904266805454,556407244431292928805142814860045415398386357289322365032365173401849218208897011494299,408881519321788964523803354505515664267381520642087831344817042368351828370224825810119,257975516225619424014119310726574497477725782810588598185043803162712848308450541178770,0),
    (9787831372228243173183839657324634929333462714000649144820286119478916516964645598435043,2517410694840345500493802947642268535801907924985980965901363698060495097968803570045930,1588309309333770624861620057766343405309289488531676757772540386052700611442699176209379,12995934993523516466992818092716858343276921145571992660851635532670827318214242676039769,8199522062894472548322219599558291524024173225468972387047745733426215905521946422225665,1),
    (26186875498017188269828278856441217977381809164938593918915777586331348328008538442886373,28509280681887378434479439133075985222355750216129966287604634763402149734397288922125468,17987353435122715721506059256882926453357635939469621531868031852905132422486592020660709,12995934993523516466992818092716858343276921145571992660851635532670827318214242676039769,8199522062894472548322219599558291524024173225468972387047745733426215905521946422225665,0),
    (58984963749595078463117157254674384073478502066814483467106760520036211950096324131789033,80493020655981444302450711503943418595463434798417936931011176894085459007254259626284544,50785441686700605914794937655116092549454328841345511080059014786609996044574377709563369,12995934993523516466992818092716858343276921145571992660851635532670827318214242676039769,8199522062894472548322219599558291524024173225468972387047745733426215905521946422225665,0),
    (124581140252750858849694914051140716265671887870566262563488726387445939194271895509594353,184460500604169576038393256245678285341678803962993878217824261155452077552968201034602696,116381618189856386301372694451582424741647714645097290176440980654019723288749949087368689,12995934993523516466992818092716858343276921145571992660851635532670827318214242676039769,8199522062894472548322219599558291524024173225468972387047745733426215905521946422225665,0),
    (255773493259062419622850427644073380650058659478069820756252658122265393682623038265204993,392395460500545839510278345729148018834109542292145760791450429678185314644396083851239000,247573971196167947074528208044515089126034486252600848369204912388839177777101091842979329,12995934993523516466992818092716858343276921145571992660851635532670827318214242676039769,8199522062894472548322219599558291524024173225468972387047745733426215905521946422225665,0),
    (824717134217448566706806820129128182618345191012492268978092194500779692386522739751194636,431383265481116388911256800007298593863940305728861738774005336276197796599038811879358307,272172537384851364719494866843189963698107005929007765530348149589117825493666931109656324,875762465955756294289506418107314046071157532603295470208862308085066420516291866434756383,552544596832597201987311953285938218920238185083484503447744044911661866892855808641538313,0),
    (6061591521032780276763787046946203825074571689467391593151089002561428104010370002212470112,2182908197392628977490269636221926686006255370935452679191729952446330637631622544748871073,1377261731050045768694118773415066401538583376095976772425836239412441559279378548392732950,7424487058133643226760315326773094104089923645409653507784052165424058333411159500681369602,4684329789982734508069668273531137423535988313371414820725252763148986544730991453819737163,1),
    (16807512832048295061597242367423545073685131692306198007027430768271842752751731458244677388,9607395255526272204250584962995020790096179016345106186975782117870388971042782045430240675,6061591521032780276763787046946203825074571689467391593151089002561428104010370002212470113,17031882313659915431010900289768114894186102661754759694759834283294447304453941546111610277,10745921311015514784833455320477341248610560002838806413876341765710414648741361456032207276,0),
    (44360946975112104908027940055324431395980823387451202427931203302254100154244824372521562053,26639277569186187635261485252763135684282281678099865881735616401164836275496723591541850952,16807512832048295061597242367423545073685131692306198007027430768271842752751731458244677389,43671159882846103066272385542531250578468384339854625576495450684459283579950665137653461229,27553434143063809846430697687900886322295691695145004420903772533982257401493092914276884665,0),
    (99467815261239724600889335431126204040572206777741211269738748370218614957231010201075331383,113981597334878393767806256337825636841219050357809117034726517770083403435398053866848773410,71914381118175914754458637743225317718276515082596206848834975836236357555737917286798446719,43671159882846103066272385542531250578468384339854625576495450684459283579950665137653461229,27553434143063809846430697687900886322295691695145004420903772533982257401493092914276884665,0),
    (209681551833494963986612126182729749329754973558321228953353838506147644563203381858182870043,288666236866262806032895798507950639155092587717227619340708320507920537755200714417462618326,182128117690431154140181428494828863007459281863176224532450065972165387161710288943905985379,43671159882846103066272385542531250578468384339854625576495450684459283579950665137653461229,27553434143063809846430697687900886322295691695145004420903772533982257401493092914276884665,0),
    (430109024978005442758057707685936839908120507119481264320584018778005703775148125172397947363,638035515929031630563074882848200643782839662436064623952671925983594806394806035518690308158,402555590834941632911627009998035953585824815424336259899680246244023446373655032258121062699,43671159882846103066272385542531250578468384339854625576495450684459283579950665137653461229,27553434143063809846430697687900886322295691695145004420903772533982257401493092914276884665,0),
    (1659267640104861371062605648320999383162816073398167656847377441041496872193595944858825550012,1293102914171723176557160665986169402459865427533884007600103686250484060094066012583492226593,815857102980898780608087475316549248420260190851511326213236834253757307396051425972274332674,1336774074054569279623433051528700653038333811873738633176599136934943343674016677721145687822,843410537123962590454518173004450134742555882546656330634140606787739564797544518886551217339,0),
    (3346088714352786551971641994329899652647927838491480318115658654616976001788684982631927984690,3966651062280861735804026769043570708536533051281361273953301960120370747442099368025783602237,2502678177228823961517123821325449517905371955944823987481518047829236436991140463745376767352,1336774074054569279623433051528700653038333811873738633176599136934943343674016677721145687822,843410537123962590454518173004450134742555882546656330634140606787739564797544518886551217339,0),
    (10881676680182322246369444155994149092686339398021097284981116570638667570163599466782335171411,5303425136335431015427459820572271361574866863155099907129901097055314091116116045746929290059,3346088714352786551971641994329899652647927838491480318115658654616976001788684982631927984691,11943624346725431310478352692673243376188067538183938447436401331045571525906248769215004267940,7535587965829535694397802161664249440038411559529616966865457916021691568374914484150407186721,1),
    (246932474929840625114525573593535529479137878315993757236450022470072378111974102753361780957784,17247049483060862325905812513245514737762934401339038354566302428100885617022364814961933557999,10881676680182322246369444155994149092686339398021097284981116570638667570163599466782335171412,374131663491003540154500415470829052869209689966303743893328752321164169483375909883415608985919,236050798249658302868156129437541380386451538917972659951468905899433710541810503286579445786373,2),
    (1964578122758542678669835144592290086740416687129928960606619063189940357325629222560111912490867,391378712974064402480406227984074567606972624367642782247895054749265055100398274698377542543918,246932474929840625114525573593535529479137878315993757236450022470072378111974102753361780957785,2722403941335389955036937783375276458511045436172160437380699080816754500085765558073680864249427,1717645647828702053555309570998754557261278808813935203370169040719867979213655119806750131533083,1),
    (5399869418415946785780454286589799201262974304757799367346957144629676315752939462173612175557033,5836186595644844312554281794734627484629063496711963657009293216382774055271929390845739271042772,3682223770587244732225144715591044644001695495943864163976788103909808336539284342366862044023951,2722403941335389955036937783375276458511045436172160437380699080816754500085765558073680864249427,1717645647828702053555309570998754557261278808813935203370169040719867979213655119806750131533083,0),
    (12270452009730755000001692570584817430308089540013540180827633307509148232607559941400612701689365,16725802360986404132702032928235733318673245241400605406532089539649792055614991623140462728040480,10552806361902052946446382999586062873046810731199604977457464266789280253393904821593862570156283,2722403941335389955036937783375276458511045436172160437380699080816754500085765558073680864249427,1717645647828702053555309570998754557261278808813935203370169040719867979213655119806750131533083,0),
    (26011617192360371428444169138574853888398320010525021807788985633268092066316800899854613753954029,38505033891669523772997535195237944986761608730777888905577682186183828056301116087729909642035896,24293971544531669374888859567576099331137041201711086604418816592548224087103145780047863622420947,2722403941335389955036937783375276458511045436172160437380699080816754500085765558073680864249427,1717645647828702053555309570998754557261278808813935203370169040719867979213655119806750131533083,0),
    (53493947557619604285329122274554926804578780951547985061711690284785979733735282816762615858483357,82063496953035763053588539729242368322938335709532455903668867479251900057673365016908803470026728,51776301909790902231773812703556172247317502142734049858341521244066111754521627696955865726950275,2722403941335389955036937783375276458511045436172160437380699080816754500085765558073680864249427,1717645647828702053555309570998754557261278808813935203370169040719867979213655119806750131533083,0),
    (180846657971873396873536556102056299571392550682095183868340649320526282573657735785215487372889284,141956383662414342064401170963498450410181335305319985526044247257220499059560207294529782483514122,89564506162022347409990623265528772507065635936640624332485240139903207297222040332704368620678101,144678787603749732019438108746873726868692380741492145963424946338037253559645972852603463347763549,91282151809851049463545932836527527064326914745454559535855409180623075276435695452511118752211184,0),
    (363410961591575495800628421775111353700046380173004302940051467681772433126529126690237724877311652,431313958869913806103277388457245904147566096788304277452894139933295006178852152999736709179041220,272128809781724446337082488938583826635719465427549743404196058501149357850093431237726606125100469,144678787603749732019438108746873726868692380741492145963424946338037253559645972852603463347763549,91282151809851049463545932836527527064326914745454559535855409180623075276435695452511118752211184,0),
    (728539568830979693654812153121221461957354039154822541083473104404264734232271908500282199886156388,1010029109284912734181029823444740811622335619754272861306593925285444020417436044410150562570095416,637257417021128644191266220284693934893027124409367981547617695223641658955836213047771081133945205,144678787603749732019438108746873726868692380741492145963424946338037253559645972852603463347763549,91282151809851049463545932836527527064326914745454559535855409180623075276435695452511118752211184,0),
    (1730925593091512535700262104752025505107688822546008760774512436350398694293850903358097756028946329,1299386684492412198219906040938488265359720381237257153233443817961518527536727990115357489265622514,819821720640830743118358085957748989021680953900277100619328513584887809508707603952793318638367573,1444065472096161930239344149685361992228412761978749299196868764299555781096373962967960952613386063,911103872450681792581904018794276516086007868645731660155183922765510884785143299405304437390578757,0),
    (3553133337992876120864070142340578537279704559837472081084880281881420463864137502168706630810103843,4187517628684736058698594340309212249816545905194755751627181346560630089729475916051279394492394640,2642029465542194328282166123546302021193696691191740420929696359115909579078994202763402193419525087,1444065472096161930239344149685361992228412761978749299196868764299555781096373962967960952613386063,911103872450681792581904018794276516086007868645731660155183922765510884785143299405304437390578757,0),
    (10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7075648572877059919177282639679936234273371429152254350020918875159741651922223841987201299719166766,4464237210443557913445974161134855053365712428483203741240064204646931348649280801574011068200682601,100503145492375000798721301105204469272055612770110310199489733016535938908007507750788779148681720787,63410424818660492580825542274682247263205981867410584037516082787822549765875074521441459392200135171,2)
  ]
  exact coverage_sound (K:=K) (D:=D) (by decide) hu hv hb hab hsmall hd hV ray ht lb ub
    rows 1 hv (by decide +kernel)

end OddRay
/-- The 171 rows certify every possible reduced denominator up to the stated cut. -/
theorem twoThree : 
  ∀ a b u v : ℕ, 0 < b → b < a → 0 < u → 0 < v → v ≤ 2*b+1 →
    v ≤ 10^100 → (2*a+1)*v = (2*b+1)*u → ∀ ε : ℝ,
    (2:ℝ)^ε = ((a:ℝ)+1)/a → (3:ℝ)^ε ≠ ((b:ℝ)+1)/b := by
  intro a b u v hb hab hu hv hd lim ray ε ep eq
  exact OddRay.two_three_exclusion hb hab hu hv hd lim ray ep eq



end PriceCertificate

namespace OMA.R_oeis_a000705_R4
namespace A705
open OMA.S_oeis_a000705


theorem score_pos {x : ℕ} (hx : 0 < x) (ε : ℝ) : 0 < ((x.divisors.card : ℝ) / (x : ℝ)^ε) :=
  div_pos (by exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hx.ne'))
    (Real.rpow_pos_of_pos (by exact_mod_cast hx) ε)

-- Local divisor-count decomposition, as in the accepted proof by DPS0340.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a000705.R1.H1.lean
theorem card_step {p x : ℕ} (hp : p.Prime) (hx : 0 < x) :
    (p*x).divisors.card * (x.factorization p + 1) =
    x.divisors.card * (x.factorization p + 2) := by
  let a := x.factorization p
  let u := x / p^a
  have hu : p^a * u = x := Nat.mul_div_cancel' (Nat.ordProj_dvd x p)
  have hc : p.Coprime u := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hx.ne')
  have hu' : p^(a+1) * u = p*x := by rw [pow_succ', mul_assoc, hu]
  have hd : x.divisors.card = (a+1)*u.divisors.card := by
    conv_lhs => rw [← hu, (hc.pow_left a).card_divisors_mul, Nat.divisors_prime_pow hp,
      Finset.card_map, Finset.card_range]
  have hd' : (p*x).divisors.card = (a+2)*u.divisors.card := by
    conv_lhs => rw [← hu', (hc.pow_left (a+1)).card_divisors_mul, Nat.divisors_prime_pow hp,
      Finset.card_map, Finset.card_range]
  change (p*x).divisors.card * (a+1) = x.divisors.card * (a+2)
  rw [hd,hd']; ring

theorem score_step {p x : ℕ} (hp : p.Prime) (hx : 0 < x) (ε : ℝ) :
    (((p*x).divisors.card : ℝ) / (((p*x) : ℕ) : ℝ)^ε) / ((x.divisors.card : ℝ) / (x : ℝ)^ε) =
    (((x.factorization p : ℝ) + 2) / ((x.factorization p : ℝ) + 1)) / (p : ℝ)^ε := by
  have h := card_step hp hx
  have hc : ((p*x).divisors.card : ℝ) * ((x.factorization p : ℝ) + 1) =
    (x.divisors.card : ℝ) * ((x.factorization p : ℝ) + 2) := by exact_mod_cast h
  have hd : (0 : ℝ) < x.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hx.ne')
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  simp only [Nat.cast_mul, Real.mul_rpow hp'.le hx'.le]
  field_simp [hd.ne', (Real.rpow_pos_of_pos hp' ε).ne', (Real.rpow_pos_of_pos hx' ε).ne']
  nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a000705.R1.lean (via LTS Wiki)
theorem log_score_le_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (ε : ℝ) :
    Real.log (m.divisors.card : ℝ) - ε * Real.log (m : ℝ) ≤
      Real.log (n.divisors.card : ℝ) - ε * Real.log (n : ℝ) ↔
    (m.divisors.card : ℝ) / (m : ℝ) ^ ε ≤
      (n.divisors.card : ℝ) / (n : ℝ) ^ ε := by
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmd : 0 < (m.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr (Nat.nonempty_divisors.mpr (by omega : m ≠ 0)))
  have hnd : 0 < (n.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr (Nat.nonempty_divisors.mpr (by omega : n ≠ 0)))
  have hmp := Real.rpow_pos_of_pos hm0 ε
  have hnp := Real.rpow_pos_of_pos hn0 ε
  rw [← Real.log_le_log_iff (div_pos hmd hmp) (div_pos hnd hnp),
    Real.log_div (ne_of_gt hmd) (ne_of_gt hmp),
    Real.log_div (ne_of_gt hnd) (ne_of_gt hnp),
    Real.log_rpow hm0, Real.log_rpow hn0]


theorem valuation_le_floor {p x : ℕ} {ε : ℝ} (hp : p.Prime) (hx : 0 < x)
    (he : 0 < ε) (hxε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((x.divisors.card : ℝ) / (x : ℝ)^ε))) :
    x.factorization p ≤ ⌊1 / ((p : ℝ)^ε-1)⌋₊ := by
  by_cases hd : p ∣ x
  · obtain ⟨v,rfl⟩ := hd
    have hv : 0 < v := Nat.pos_of_mul_pos_left hx
    have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hpε : 1 < (p : ℝ)^ε := Real.one_lt_rpow hpR he
    have h := (one_le_div (score_pos hv ε)).mpr (hxε v hv)
    rw [score_step hp hv, one_le_div (by positivity)] at h
    rw [le_div_iff₀ (by positivity)] at h
    have hvle : ((v.factorization p : ℝ)+1) ≤ 1 / ((p : ℝ)^ε-1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    rw [Nat.factorization_mul hp.ne_zero hv.ne', Finsupp.add_apply, hp.factorization_self]
    apply Nat.le_floor
    push_cast
    linarith
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

theorem rise {p m n : ℕ} (hp : p.Prime) (hm : 0 < m) (hn : 0 < n)
    {ε : ℝ} (he : 0 < ε) (hmε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((m.divisors.card : ℝ) / (m : ℝ)^ε))) (hnε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((n.divisors.card : ℝ) / (n : ℝ)^ε)))
    (h : m.factorization p < n.factorization p) :
    n.factorization p = m.factorization p + 1 ∧
    (p : ℝ)^ε = ((m.factorization p : ℝ)+2)/((m.factorization p : ℝ)+1) := by
  have hp1 : 1 < (p : ℝ)^ε := Real.one_lt_rpow (by exact_mod_cast hp.one_lt) he
  have hu := (div_le_one (score_pos hm ε)).mpr (hmε (p*m) (Nat.mul_pos hp.pos hm))
  rw [score_step hp hm, div_le_one (by positivity), div_le_iff₀ (by positivity)] at hu
  have hlo := (Nat.le_floor_iff (by positivity : 0 ≤ 1/((p : ℝ)^ε-1))).mp
    (valuation_le_floor hp hn he hnε)
  rw [le_div_iff₀ (by linarith)] at hlo
  have hstep : ((m.factorization p : ℝ)+1) ≤ (n.factorization p : ℝ) := by exact_mod_cast h
  have h1 : ((m.factorization p : ℝ)+1)*((p : ℝ)^ε-1) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hstep (sub_nonneg.mpr hp1.le)]
  have h2 : ((m.factorization p : ℝ)+1)*((p : ℝ)^ε-1) = 1 := by linarith
  have heq : (n.factorization p : ℝ) = (m.factorization p : ℝ)+1 := by
    by_contra! hne
    have hlt : (m.factorization p : ℝ)+1 < n.factorization p := lt_of_le_of_ne hstep (Ne.symm hne)
    nlinarith [mul_lt_mul_of_pos_right hlt (sub_pos.mpr hp1)]
  refine ⟨by exact_mod_cast heq, (eq_div_iff (by positivity)).mpr (by linarith)⟩

theorem prime_of_rise {p m n : ℕ} (h : m.factorization p < n.factorization p) : p.Prime := by
  by_contra hp
  simp [Nat.factorization_eq_zero_of_not_prime _ hp] at h

theorem ratio_of_unique_threshold {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m < n)
    {ε : ℝ} (he : 0 < ε) (hmε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((m.divisors.card : ℝ) / (m : ℝ)^ε))) (hnε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((n.divisors.card : ℝ) / (n : ℝ)^ε)))
    (huniq : ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q →
      0 < a → 0 < b → (p : ℝ)^ε = ((a:ℝ)+1)/a →
      (q : ℝ)^ε ≠ ((b:ℝ)+1)/b) : ∃ p : ℕ, p.Prime ∧ n = p*m := by
  obtain ⟨p, hlt⟩ := Nat.exists_factorization_lt_of_lt hm.ne' hmn
  have hp := prime_of_rise hlt
  obtain ⟨hinc, hpt⟩ := rise hp hm hn he hmε hnε hlt
  have hpt' : (p : ℝ)^ε = (((m.factorization p + 1 : ℕ):ℝ)+1)/((m.factorization p + 1 : ℕ):ℝ) := by
    push_cast; convert hpt using 2 <;> ring
  refine ⟨p, hp, Nat.factorization_inj hn.ne' (Nat.mul_ne_zero hp.ne_zero hm.ne') ?_⟩
  ext q
  rw [Nat.factorization_mul hp.ne_zero hm.ne', Finsupp.add_apply, hp.factorization]
  by_cases hqp : q = p
  · subst q; simp [hinc, Nat.add_comm]
  rw [Finsupp.single_eq_of_ne hqp, zero_add]
  have rule {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (huε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((u.divisors.card : ℝ) / (u : ℝ)^ε))) (hvε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((v.divisors.card : ℝ) / (v : ℝ)^ε)))
      (h : u.factorization q < v.factorization q) : False := by
    have hq := prime_of_rise h
    apply huniq p q (m.factorization p+1) (u.factorization q+1) hp hq (Ne.symm hqp) (by omega) (by omega) hpt'
    push_cast; convert (rise hq hu hv he huε hvε h).2 using 2 <;> ring
  exact le_antisymm (le_of_not_gt (rule hm hn hmε hnε)) (le_of_not_gt (rule hn hm hnε hmε))

theorem prime_log_nonintegral {p q d : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hd : 0 < d) : (d:ℝ)/(Real.log q / Real.log p) ∉ Set.range ((↑) : ℤ → ℝ) := by
  rintro ⟨i,hi⟩
  have hP : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hQ : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hi0 : (0:ℝ) < i := hi ▸ div_pos (by exact_mod_cast hd) (div_pos hQ hP)
  have hi' : 0 ≤ i := by exact_mod_cast hi0.le
  lift i to ℕ using hi' with t
  push_cast at hi
  have hlogs : (t:ℝ) * Real.log q = (d:ℝ)*Real.log p := by
    field_simp at hi
    linarith
  have hr : (q:ℝ)^t = (p:ℝ)^d := by
    apply Real.log_injOn_pos (pow_pos (by exact_mod_cast hq.pos : 0 < (q:ℝ)) t) (pow_pos (by exact_mod_cast hp.pos : 0 < (p:ℝ)) d)
    simpa only [Real.log_pow] using hlogs
  have hn : q^t = p^d := by exact_mod_cast hr
  have hv : p ∣ q := hp.dvd_of_dvd_pow (hn ▸ dvd_pow_self p hd.ne')
  exact hpq (((Nat.dvd_prime hq).mp hv).resolve_left hp.ne_one)

end A705


/-- Adjacent supported points with increasing horizontal coordinates share a support line. -/
theorem adjacent_common_support (A B : ℕ → ℝ)
    (hB : ∀ i j : ℕ, 1 ≤ i → i < j → B i < B j)
    {m n : ℕ} (hmpos : 1 ≤ m) (hnpos : 1 ≤ n) (hmn : m < n)
    (hm : ∃ α : ℝ, 0 < α ∧ ∀ k : ℕ, 1 ≤ k →
      A k - α * B k ≤ A m - α * B m)
    (hn : ∃ β : ℝ, 0 < β ∧ ∀ k : ℕ, 1 ≤ k →
      A k - β * B k ≤ A n - β * B n)
    (hnext : ∀ j : ℕ, m < j → j < n →
      ¬ (∃ t : ℝ, 0 < t ∧ ∀ k : ℕ, 1 ≤ k →
        A k - t * B k ≤ A j - t * B j)) :
    ∃ t : ℝ, 0 < t ∧
      (∀ k : ℕ, 1 ≤ k → A k - t * B k ≤ A m - t * B m) ∧
      (∀ k : ℕ, 1 ≤ k → A k - t * B k ≤ A n - t * B n) := by
  classical
  obtain ⟨α, hαpos, hα⟩ := hm
  obtain ⟨β, hβpos, hβ⟩ := hn
  have hD : 0 < B n - B m := sub_pos.mpr (hB m n hmpos hmn)
  let t := (A n - A m) / (B n - B m)
  have hβt : β ≤ t := by
    apply (le_div_iff₀ hD).mpr
    have := hβ m hmpos
    nlinarith
  have htα : t ≤ α := by
    apply (div_le_iff₀ hD).mpr
    have := hα n hnpos
    nlinarith
  have htpos : 0 < t := lt_of_lt_of_le hβpos hβt
  have heq : A m - t * B m = A n - t * B n := by
    have hx : t * (B n - B m) = A n - A m :=
      div_mul_cancel₀ _ (ne_of_gt hD)
    nlinarith
  have hleft (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
      A k - t * B k ≤ A m - t * B m := by
    have hBk : B k ≤ B m := by
      rcases lt_or_eq_of_le hkm with hlt | rfl
      · exact le_of_lt (hB k m hk hlt)
      · exact le_rfl
    have := hα k hk
    nlinarith [mul_nonneg (sub_nonneg.mpr htα) (sub_nonneg.mpr hBk)]
  have hright (k : ℕ) (hnk : n ≤ k) :
      A k - t * B k ≤ A n - t * B n := by
    have hBk : B n ≤ B k := by
      rcases lt_or_eq_of_le hnk with hlt | rfl
      · exact le_of_lt (hB n k hnpos hlt)
      · exact le_rfl
    have := hβ k (hnpos.trans hnk)
    nlinarith [mul_nonneg (sub_nonneg.mpr hβt) (sub_nonneg.mpr hBk)]
  obtain ⟨j, hj, hmax⟩ := (Finset.Icc 1 n).exists_max_image
    (fun k => A k - t * B k) ⟨n, Finset.mem_Icc.mpr ⟨hnpos, le_rfl⟩⟩
  have hjpos : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
  have hnj := hmax n (Finset.mem_Icc.mpr ⟨hnpos, le_rfl⟩)
  have hjmax (k : ℕ) (hk : 1 ≤ k) :
      A k - t * B k ≤ A j - t * B j := by
    by_cases hkn : k ≤ n
    · exact hmax k (Finset.mem_Icc.mpr ⟨hk, hkn⟩)
    · exact (hright k (by omega)).trans hnj
  have hjm : A j - t * B j ≤ A m - t * B m := by
    by_cases h : j ≤ m
    · exact hleft j hjpos h
    · have hj_eq : j = n := by
        by_contra hne
        exact hnext j (by omega) (by omega) ⟨t, htpos, hjmax⟩
      simpa [hj_eq] using le_of_eq heq.symm
  refine ⟨t, htpos, ?_, ?_⟩
  · intro k hk
    exact (hjmax k hk).trans hjm
  · intro k hk
    exact ((hjmax k hk).trans hjm).trans (le_of_eq heq)


open A705
open OMA.S_oeis_a000705

/-- Consecutive SHC integers share a positive maximizing exponent. -/
theorem shc_common_exponent (m n : ℕ) (hm : IsSHC m) (hn : IsSHC n)
    (hmn : m < n) (hnext : ∀ k, m < k → k < n → ¬ IsSHC k) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ k : ℕ, 1 ≤ k →
        (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤
          (m.divisors.card : ℝ) / (m : ℝ) ^ ε) ∧
      (∀ k : ℕ, 1 ≤ k →
        (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤
          (n.divisors.card : ℝ) / (n : ℝ) ^ ε) := by
  have hB (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
      Real.log (i : ℝ) < Real.log (j : ℝ) :=
    Real.log_lt_log (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast hij)
  have hm' : ∃ α : ℝ, 0 < α ∧ ∀ k : ℕ, 1 ≤ k →
      Real.log (k.divisors.card : ℝ) - α * Real.log (k : ℝ) ≤
        Real.log (m.divisors.card : ℝ) - α * Real.log (m : ℝ) := by
    obtain ⟨α, hα, hmax⟩ := hm.2
    exact ⟨α, hα, fun k hk => (log_score_le_iff hk hm.1 α).mpr (hmax k hk)⟩
  have hn' : ∃ β : ℝ, 0 < β ∧ ∀ k : ℕ, 1 ≤ k →
      Real.log (k.divisors.card : ℝ) - β * Real.log (k : ℝ) ≤
        Real.log (n.divisors.card : ℝ) - β * Real.log (n : ℝ) := by
    obtain ⟨β, hβ, hmax⟩ := hn.2
    exact ⟨β, hβ, fun k hk => (log_score_le_iff hk hn.1 β).mpr (hmax k hk)⟩
  have hnext' (j : ℕ) (hmj : m < j) (hjn : j < n) :
      ¬ (∃ t : ℝ, 0 < t ∧ ∀ k : ℕ, 1 ≤ k →
        Real.log (k.divisors.card : ℝ) - t * Real.log (k : ℝ) ≤
          Real.log (j.divisors.card : ℝ) - t * Real.log (j : ℝ)) := by
    rintro ⟨t, ht, hmax⟩
    apply hnext j hmj hjn
    have hj : 1 ≤ j := by omega
    exact ⟨hj, t, ht, fun k hk => (log_score_le_iff hk hj t).mp (hmax k hk)⟩
  obtain ⟨t, ht, hmt, hnt⟩ := adjacent_common_support
    (fun k => Real.log (k.divisors.card : ℝ)) (fun k => Real.log (k : ℝ))
    hB hm.1 hn.1 hmn hm' hn' hnext'
  exact ⟨t, ht, fun k hk => (log_score_le_iff hk hm.1 t).mp (hmt k hk),
    fun k hk => (log_score_le_iff hk hn.1 t).mp (hnt k hk)⟩

open Real Set

private theorem log_jump_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => log (t + 1) - log t) ((x + 1)⁻¹ - x⁻¹) x := by
  have hx1 : x + 1 ≠ 0 := by linarith
  have h₁ : HasDerivAt (fun t : ℝ => log (t + 1)) (x + 1)⁻¹ x := by
    simpa [one_div] using ((hasDerivAt_id x).add_const 1).log hx1
  have h₂ : HasDerivAt (fun t : ℝ => log t) x⁻¹ x := Real.hasDerivAt_log hx.ne'
  exact h₁.sub h₂

private theorem jump_lower {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) < log (x + 1) - log x := by
  have hx1 : 0 < x + 1 := by linarith
  have ht : x / (x + 1) < 1 := (div_lt_one hx1).2 (by linarith)
  have h := log_lt_sub_one_of_pos (div_pos hx hx1) ht.ne
  rw [log_div hx.ne' hx1.ne'] at h
  have he : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp; ring
  linarith

private theorem jump_upper {x : ℝ} (hx : 0 < x) :
    2 * (log (x + 1) - log x) < (2*x + 1) / (x*(x + 1)) := by
  have hx1 : 0 < x + 1 := by linarith
  have ht : 1 < (x + 1) / x := (one_lt_div hx).2 (by linarith)
  have h := Real.self_lt_sinh_iff.mpr (Real.log_pos ht)
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by linarith : 0 < (x+1)/x)] at h
  rw [log_div hx1.ne' hx.ne'] at h
  have he : (x+1)/x - ((x+1)/x)⁻¹ = (2*x+1)/(x*(x+1)) := by
    field_simp
    ring
  linarith

theorem exponent_log_increasing :
    StrictMonoOn (fun x : ℝ => x*(log (x + 1) - log x)) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact ((hasDerivAt_id x).mul (log_jump_deriv hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [isOpen_Ioi.interior_eq] at hx
    have hx0 : 0 < x := hx
    change 0 < deriv (id * (fun t : ℝ => log (t + 1) - log t)) x
    rw [((hasDerivAt_id x).mul (log_jump_deriv hx0)).deriv]
    have he : x * ((x+1)⁻¹ - x⁻¹) = -(1/(x+1)) := by
      field_simp [ne_of_gt hx0, show x+1 ≠ 0 by linarith]
      ring
    simp only [id_eq, one_mul] at *
    linarith [jump_lower hx0]

theorem centered_exponent_log_decreasing :
    StrictAntiOn (fun x : ℝ => (2*x+1)*(log (x + 1) - log x)) (Ioi 0) := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => 2*t+1) 2 x := by
    simpa using (((hasDerivAt_id x).const_mul 2).add_const 1)
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact ((hd x).mul (log_jump_deriv hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [isOpen_Ioi.interior_eq] at hx
    have hx0 : 0 < x := hx
    change deriv ((fun t : ℝ => 2*t+1) * (fun t : ℝ => log (t + 1) - log t)) x < 0
    rw [((hd x).mul (log_jump_deriv hx0)).deriv]
    have he : (2*x+1) * ((x+1)⁻¹ - x⁻¹) = -((2*x+1)/(x*(x+1))) := by
      field_simp [ne_of_gt hx0, show x+1 ≠ 0 by linarith]
      ring
    linarith [jump_upper hx0]

private theorem log_at_threshold {p a : ℕ} {ε : ℝ} (hp : 0 < p) (ha : 0 < a)
    (h : (p : ℝ) ^ ε = ((a : ℝ) + 1) / a) :
    ε * log p = log ((a : ℝ)+1) - log a := by
  have h' := congrArg Real.log h
  rw [Real.log_rpow (by exact_mod_cast hp),
    Real.log_div (by positivity) (by exact_mod_cast ha.ne')] at h'
  exact h'

private theorem nat_pow_lt_of_log_lt {p q i j : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : (i : ℝ) * log p < (j : ℝ) * log q) : p^i < q^j := by
  have hlog : log ((p : ℝ)^i) < log ((q : ℝ)^j) := by simpa only [log_pow] using h
  have hpq : (p : ℝ)^i < (q : ℝ)^j := (log_lt_log_iff (by positivity) (by positivity)).1 hlog
  exact_mod_cast hpq

/-- Strict integer-power tests for a collision at two ordered bases. -/
theorem necessary_power_window {p q a b : ℕ} {ε : ℝ}
    (hp : 0 < p) (hpq : p < q) (ha : 0 < a) (hb : 0 < b) (he : 0 < ε)
    (hpa : (p : ℝ)^ε = ((a : ℝ)+1)/a) (hqb : (q : ℝ)^ε = ((b : ℝ)+1)/b) :
    b < a ∧ q^b < p^a ∧ p^(2*a+1) < q^(2*b+1) := by
  have hq := hp.trans hpq
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hba : b < a := by
    by_contra! hab
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hlt := Real.rpow_lt_rpow (show (0 : ℝ) ≤ p by positivity)
      (show (p : ℝ) < q by exact_mod_cast hpq) he
    rw [hpa, hqb, div_lt_div_iff₀ haR hbR] at hlt
    nlinarith
  have hbaR : (b : ℝ) < a := by exact_mod_cast hba
  have la := log_at_threshold hp ha hpa
  have lb := log_at_threshold hq hb hqb
  have h₁ := exponent_log_increasing hbR haR hbaR
  have h₂ := centered_exponent_log_decreasing hbR haR hbaR
  change (b:ℝ)*(log ((b:ℝ)+1)-log b) < (a:ℝ)*(log ((a:ℝ)+1)-log a) at h₁
  change (2*(a:ℝ)+1)*(log ((a:ℝ)+1)-log a) < (2*(b:ℝ)+1)*(log ((b:ℝ)+1)-log b) at h₂
  rw [← la, ← lb] at h₁ h₂
  refine ⟨hba, nat_pow_lt_of_log_lt hq hp ?_, nat_pow_lt_of_log_lt hp hq ?_⟩
  · apply (mul_lt_mul_iff_right₀ he).mp
    linarith only [h₁]
  · push_cast
    apply (mul_lt_mul_iff_right₀ he).mp
    linarith only [h₂]



namespace OddRay
/-- A power-gap estimate with integer data. -/
theorem linear_growth {x y : ℕ} (hxy : x < y) (g : ℕ) :
    x^g + g * (y-x) * x^(g-1) ≤ y^g := by
  induction g with
  | zero => simp
  | succ g ih =>
    cases g with
    | zero => simp; omega
    | succ k =>
      have hd : x+(y-x)=y := by omega
      have h1 := Nat.mul_le_mul_right y ih
      simp only [Nat.succ_sub_one] at *
      conv_rhs at h1 => rw [←pow_succ]
      calc
        x^(k+1+1)+(k+1+1)*(y-x)*x^(k+1) ≤
            (x^(k+1)+(k+1)*(y-x)*x^k)*y := by
          rw [←hd]
          simp only [Nat.add_sub_cancel_left]
          rw [pow_succ x (k+1),pow_succ x k]
          ring_nf
          omega
        _ ≤ _ := h1

/-- With the odd central directions held fixed, any common scale is bounded by
the gap between two distinct integer powers. -/
theorem bounded_scale {p q a b u v g : ℕ} (hp : 0<p) (hq : 0<q)
    (hg : 0<g) (hA : 2*a+1 = g*u) (hB : 2*b+1 = g*v)
    (hlo : p^(2*a+1) < q^(2*b+1)) (hhi : q^b < p^a) :
    p^u < q^v ∧ p * g * (q^v-p^u) < q*p^u := by
  have hL : (p^u)^g < (q^v)^g := by
    rw [←pow_mul,←pow_mul,Nat.mul_comm u g, Nat.mul_comm v g,←hA,←hB];exact hlo
  have hxy : p^u < q^v := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_left h g)) hL
  have hH : p*(q^v)^g < q*(p^u)^g := by
    rw [←pow_mul,←pow_mul,Nat.mul_comm u g,Nat.mul_comm v g,←hA,←hB,
      pow_succ,pow_succ,Nat.mul_comm 2 a,Nat.mul_comm 2 b,pow_mul,pow_mul]
    nlinarith only [Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left hhi (by decide : (2:ℕ)≠0)) (Nat.mul_pos hp hq)]
  have hG := linear_growth hxy g
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
  simp only [Nat.succ_sub_one] at hG
  have hP : 0<(p^u)^k := by positivity
  have trans : (p*(k+1)*(q^v-p^u))*(p^u)^k < (q*p^u)*(p^u)^k := by
    have lb := Nat.mul_le_mul_left p hG
    rw [pow_succ (p^u) k] at hH
    calc
      _ = p*((k+1)*(q^v-p^u)*(p^u)^k) := by ring
      _ ≤ p*((p^u)^(k+1)+(k+1)*(q^v-p^u)*(p^u)^k) :=
        Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      _ ≤ _ := lb
      _ < (q*p^u)*(p^u)^k := hH.trans_eq (by ring)
  exact ⟨hxy,Nat.lt_of_mul_lt_mul_right trans⟩

theorem finite_ray {p q a b u v g : ℕ} (hp : 0<p) (hq : 0<q) (hb : 0<b)
    (hg : 0<g) (hv : 0<v) (hA : 2*a+1=g*u) (hB : 2*b+1=g*v)
    (hlo : p^(2*a+1) < q^(2*b+1)) (hhi : q^b < p^a) :
    q < p^(2*u) ∧ g < p^(3*u) := by
  have dir : (2*a+1)*v=(2*b+1)*u := by rw [hA,hB]; ring
  have H : 2*a+1 ≤ (2*b+1)*u :=
    (Nat.le_mul_of_pos_right _ hv).trans_eq dir
  have H' : (2*b+1)*u ≤ (3*b)*u := Nat.mul_le_mul_right _ (by omega)
  have ha : a ≤ (2*u)*b := by nlinarith only [H,H',Nat.zero_le (u*b)]
  have hpow := hhi.trans_le (Nat.pow_le_pow_right hp ha)
  rw [pow_mul] at hpow
  have hq' : q<p^(2*u) := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_left h b)) hpow
  obtain ⟨hlt,hscale⟩ := bounded_scale hp hq hg hA hB hlo hhi
  have hgap : 0<q^v-p^u := Nat.sub_pos_of_lt hlt
  have ha' : g ≤ p*g*(q^v-p^u) :=
    (Nat.le_mul_of_pos_left _ hp).trans (Nat.le_mul_of_pos_right _ hgap)
  refine ⟨hq',ha'.trans_lt (hscale.trans_le ?_)⟩
  calc
    q*p^u ≤ p^(2*u)*p^u := Nat.mul_le_mul_right _ hq'.le
    _ = p^(3*u) := by rw [←pow_add]; congr 1; omega

end OddRay

namespace OddRay

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a000705.R1.H2.R1.lean (harvitronix)
theorem neighbor_series {a : ℝ} (ha : 0 < a) :
    HasSum (fun k : ℕ => ((1/(2*a+1))^2)^k / (2*k+1 : ℝ))
      ((2*a+1)/2 * Real.log (1+a⁻¹)) := by
  apply ((Real.hasSum_log_one_add_inv ha).mul_left ((2*a+1)/2)).congr_fun
  intro k
  rw [pow_add,pow_mul]
  field_simp

theorem power_secant {x y : ℝ} (hy : 0≤y) (hxy : y≤x) (n : ℕ) :
    (n+1:ℝ)*y^n*(x-y) ≤ x^(n+1)-y^(n+1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk := pow_le_pow_left₀ hy hxy (k+1)
    have h1 := mul_le_mul_of_nonneg_right ih hy
    have h2 := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hxy)
    push_cast
    rw [pow_succ x (k+1),pow_succ y (k+1)]
    rw [pow_succ y k] at h1 h2 ⊢
    nlinarith only [h1,h2]

theorem series_tail {x s : ℝ}
    (h : HasSum (fun n : ℕ => x^n/(2*n+1:ℝ)) s) :
    HasSum (fun n : ℕ => x^(n+1)/(2*n+3:ℝ)) (s-1) := by
  have t := (hasSum_nat_add_iff' 1).2 h
  simp only [Finset.sum_range_one,pow_zero,Nat.cast_zero,mul_zero,zero_add,div_one] at t
  apply t.congr_fun
  intro n
  push_cast
  ring

theorem complement_series {x s : ℝ}
    (h : HasSum (fun n : ℕ => x^n/(2*n+1:ℝ)) s) :
    HasSum (fun n : ℕ => 2*x^(n+1)/((2*n+1:ℝ)*(2*n+3))) (1-(1-x)*s) := by
  have t := (h.mul_left x).sub (series_tail h)
  rw [show 1-(1-x)*s=x*s-(s-1) by ring]
  apply t.congr_fun
  intro n
  rw [pow_succ]
  field_simp
  <;> ring

theorem series_squeeze {x y X Y : ℝ} (hy : 0<y) (hxy : y<x)
    (hxS : HasSum (fun n : ℕ => x^n/(2*n+1:ℝ)) X)
    (hyS : HasSum (fun n : ℕ => y^n/(2*n+1:ℝ)) Y) :
    (x-y)*Y ≤ 3*(X-Y) ∧ 3*(1-x)*(X-Y) < (x-y)*Y := by
  have d := sub_pos.mpr hxy
  constructor
  · have left := hyS.mul_left ((x-y)/3)
    have right := (series_tail hxS).sub (series_tail hyS)
    have comp (n : ℕ) :
        (x-y)/3 * (y^n/(2*n+1:ℝ)) ≤ x^(n+1)/(2*n+3:ℝ)-y^(n+1)/(2*n+3:ℝ) := by
      have coeff : 1/(3*(2*n+1:ℝ)) ≤ (n+1:ℝ)/(2*n+3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]
      rw [←sub_div]
      calc
        _ = (1/(3*(2*n+1:ℝ))) * (y^n*(x-y)) := by field_simp
        _ ≤ ((n+1:ℝ)/(2*n+3)) * (y^n*(x-y)) :=
          mul_le_mul_of_nonneg_right coeff (by positivity)
        _ = ((n+1:ℝ)*y^n*(x-y))/(2*n+3) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (power_secant hy.le hxy.le n) (by positivity)
    have h := hasSum_le comp left right
    linarith
  · have left := hyS.mul_left (2*(x-y)/3)
    have right := (complement_series hxS).sub (complement_series hyS)
    have comp (n : ℕ) :
        2*(x-y)/3*(y^n/(2*n+1:ℝ)) ≤
        2*x^(n+1)/((2*n+1:ℝ)*(2*n+3))-2*y^(n+1)/((2*n+1:ℝ)*(2*n+3)) := by
      have coeff : 2/(3*(2*n+1:ℝ)) ≤ 2*(n+1:ℝ)/((2*n+1)*(2*n+3)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]
      rw [←sub_div,←mul_sub]
      calc
        _ = (2/(3*(2*n+1:ℝ))) * (y^n*(x-y)) := by field_simp
        _ ≤ (2*(n+1:ℝ)/((2*n+1)*(2*n+3))) * (y^n*(x-y)) :=
          mul_le_mul_of_nonneg_right coeff (by positivity)
        _ = 2*((n+1:ℝ)*y^n*(x-y))/((2*n+1)*(2*n+3)) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (power_secant hy.le hxy.le n) (by norm_num)) (by positivity)
    have strict : 2*(x-y)/3*(y^1/(2*(1:ℕ)+1:ℝ)) <
        2*x^(1+1)/((2*(1:ℕ)+1:ℝ)*(2*(1:ℕ)+3))-
          2*y^(1+1)/((2*(1:ℕ)+1:ℝ)*(2*(1:ℕ)+3)) := by
      norm_num
      nlinarith only [sq_nonneg (x-y),mul_pos hy d]
    have h := hasSum_lt (i:=1) comp strict left right
    linarith
end OddRay

namespace OddRay

/-- Square window for the denominator of the central exponent ratio.
All occurrences of the unknown scale are contained in B². -/
theorem square_window {a b u v k : ℝ} (hb : 0<b) (hab : b<a) (hu : 0<u) (hv : 0<v)
    (hray : (2*a+1)*v=(2*b+1)*u)
    (ht : Real.log (1+b⁻¹) = k*Real.log (1+a⁻¹)) :
    u^2-v^2 ≤ 3*u*(2*b+1)^2*(v*k-u) ∧
      3*u*((2*b+1)^2-1)*(v*k-u) < u^2-v^2 := by
  let A := 2*a+1
  let B := 2*b+1
  let X := B/2*Real.log (1+b⁻¹)
  let Y := A/2*Real.log (1+a⁻¹)
  have ha := hb.trans hab
  have hB : 0<B := by dsimp [B]; positivity
  have hA : 0<A := by dsimp [A]; positivity
  have BA : B<A := by dsimp [A,B]; linarith
  have hY : 0<Y := by
    refine mul_pos (div_pos hA (by norm_num)) (Real.log_pos ?_)
    simp [ha]
  have hA' : A=B*u/v := (eq_div_iff hv.ne').mpr hray
  have hXY : u*X=(v*k)*Y := by
    dsimp only [X,Y]
    rw [ht,hA']
    field_simp
  have hxy : (1/A)^2 < (1/B)^2 := by
    have h := one_div_lt_one_div_of_lt hB BA
    nlinarith only [mul_pos (sub_pos.mpr h) (show 0<1/B+1/A by positivity)]
  obtain ⟨low,high⟩ := series_squeeze (by positivity : 0<(1/A)^2) hxy
    (neighbor_series hb) (neighbor_series ha)
  change ((1/B)^2-(1/A)^2)*Y ≤ 3*(X-Y) at low
  change 3*(1-(1/B)^2)*(X-Y) < ((1/B)^2-(1/A)^2)*Y at high
  have eq : u*(X-Y)=(v*k-u)*Y := by nlinarith only [hXY]
  have low' : ((1/B)^2-(1/A)^2)*u ≤ 3*(v*k-u) := by
    apply (le_of_mul_le_mul_right (a:=Y) · hY)
    calc
      _ = u*(((1/B)^2-(1/A)^2)*Y) := by ring
      _ ≤ u*(3*(X-Y)) := mul_le_mul_of_nonneg_left low hu.le
      _ = 3*(u*(X-Y)) := by ring
      _ = _ := by rw [eq]; ring
  have high' : 3*(1-(1/B)^2)*(v*k-u) < ((1/B)^2-(1/A)^2)*u := by
    apply (lt_of_mul_lt_mul_right (a:=Y) · hY.le)
    calc
      _ = 3*(1-(1/B)^2)*((v*k-u)*Y) := by ring
      _ = u*(3*(1-(1/B)^2)*(X-Y)) := by rw [←eq]; ring
      _ < u*(((1/B)^2-(1/A)^2)*Y) := mul_lt_mul_of_pos_left high hu
      _ = _ := by ring
  have xid : ((1/B)^2-(1/A)^2)*u * (u*B^2) = u^2-v^2 := by
    rw [hA']; field_simp
  have xid' : (1-(1/B)^2)*(u*B^2)=u*(B^2-1) := by field_simp
  constructor
  · change _ ≤ 3*u*B^2*(v*k-u)
    calc
      _ = _ := xid.symm
      _ ≤ (3*(v*k-u))*(u*B^2) := mul_le_mul_of_nonneg_right low' (by positivity)
      _ = _ := by ring
  · change 3*u*(B^2-1)*(v*k-u) < _
    calc
      _ = 3*(1-(1/B)^2)*(v*k-u)*(u*B^2) := by linear_combination -3*(v*k-u)*xid'
      _ < _ := mul_lt_mul_of_pos_right high' (show 0<u*B^2 by positivity)
      _ = _ := xid

end OddRay

namespace OddRay

theorem log_nat_pow {p : ℕ} (hp : 0<p) (i : ℕ) :
    Real.log ((p^i:ℕ):ℝ) = i*Real.log p := by
  rw [Nat.cast_pow,Real.log_pow]

theorem integer_window {p q a b u v : ℕ} (hp : 1<p) (hq : 0<q) (hb : 0<b) (hab : b<a)
    (hu : 0<u) (hv : 0<v) (hvu : v≤u)
    (ray : (2*a+1)*v=(2*b+1)*u)
    (ht : Real.log (1+(b:ℝ)⁻¹) = (Real.log q/Real.log p)*Real.log (1+(a:ℝ)⁻¹)) :
    let B := 2*b+1
    let H := u^2-v^2
    let L := 3*u*B^2
    let T := 3*u*(B^2-1)
    p^(u*L+H) ≤ q^(v*L) ∧ q^(v*T)<p^(u*T+H) := by
  dsimp only
  let B := 2*b+1
  let H := u^2-v^2
  let L := 3*u*B^2
  let T := 3*u*(B^2-1)
  have hpa : (0:ℝ)<p := by exact_mod_cast (Nat.zero_lt_of_lt hp)
  have hqa : (0:ℝ)<q := by exact_mod_cast hq
  have hP := Real.log_pos (show (1:ℝ)<p by exact_mod_cast hp)
  have hHL : (H:ℝ)=(u:ℝ)^2-(v:ℝ)^2 := by simp [H,Nat.cast_sub (Nat.pow_le_pow_left hvu 2)]
  have hc : 1 ≤ B^2 := Nat.one_le_pow _ _ (by dsimp [B]; omega)
  have hLL : (L:ℝ)=3*(u:ℝ)*(2*b+1)^2 := by simp [L,B]
  have hTT : (T:ℝ)=3*(u:ℝ)*((2*b+1)^2-1) := by simp [T,B,Nat.cast_sub hc]
  obtain ⟨lower,upper⟩ := square_window (u:=(u:ℝ)) (v:=(v:ℝ)) (by exact_mod_cast hb)
    (by exact_mod_cast hab) (by exact_mod_cast hu) (by exact_mod_cast hv) (by exact_mod_cast ray) ht
  rw [←hHL,←hLL] at lower
  rw [←hHL,←hTT] at upper
  have h₁ := mul_le_mul_of_nonneg_right lower hP.le
  have h₂ := mul_lt_mul_of_pos_right upper hP
  field_simp [hP.ne'] at h₁ h₂
  change p^(u*L+H) ≤ q^(v*L) ∧ q^(v*T)<p^(u*T+H)
  constructor
  · have hr : ((p^(u*L+H):ℕ):ℝ)≤((q^(v*L):ℕ):ℝ) := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_nat_pow (by omega),log_nat_pow hq]
      push_cast
      nlinarith only [h₁]
    exact_mod_cast hr
  · have hr : ((q^(v*T):ℕ):ℝ)<((p^(u*T+H):ℕ):ℝ) := by
      apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
      rw [log_nat_pow hq,log_nat_pow (by omega)]
      push_cast
      nlinarith only [h₂]
    exact_mod_cast hr

/-- A collision preserves the strict order of all powers of the two
bases after applying the same power map to their neighboring fractions. -/
theorem transported_order {p q a b : ℕ} {ε : ℝ} (hp : 0<p) (hq : 0<q) (ha : 0<a) (hb : 0<b)
    (he : 0<ε) (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) (r s : ℕ) :
    (p^r < q^s ↔ (a+1)^r*b^s < (b+1)^s*a^r) ∧
      (q^s < p^r ↔ (b+1)^s*a^r < (a+1)^r*b^s) := by
  have p' : (0:ℝ)<p := by exact_mod_cast hp
  have q' : (0:ℝ)<q := by exact_mod_cast hq
  have a' : (0:ℝ)<a := by exact_mod_cast ha
  have b' : (0:ℝ)<b := by exact_mod_cast hb
  have pp : ((p:ℝ)^r)^ε=(((a:ℝ)+1)/a)^r := by
    rw [←ep,←Real.rpow_natCast_mul p'.le,←Real.rpow_mul_natCast p'.le,mul_comm]
  have qq : ((q:ℝ)^s)^ε=(((b:ℝ)+1)/b)^s := by
    rw [←eq,←Real.rpow_natCast_mul q'.le,←Real.rpow_mul_natCast q'.le,mul_comm]
  have go {P Q A B C D : ℝ} (hP : 0<P) (hQ : 0<Q) (hB : 0<B) (hD : 0<D)
      (pE : P^ε=A/B) (qE : Q^ε=C/D) : P<Q ↔ A*D<C*B := by
    rw [← Real.rpow_lt_rpow_iff hP.le hQ.le he,pE,qE,div_lt_div_iff₀ hB hD]
  rw [div_pow] at pp qq
  constructor
  · exact_mod_cast (go (pow_pos p' r) (pow_pos q' s) (pow_pos a' r) (pow_pos b' s) pp qq)
  · exact_mod_cast (go (pow_pos q' s) (pow_pos p' r) (pow_pos b' s) (pow_pos a' r) qq pp)

end OddRay
namespace OddRay

/-- Positive rational cuts can be chosen with natural numerator and denominator. -/
theorem nat_cut {x y : ℝ} (hx : 0≤x) (hxy : x<y) :
    ∃ r s : ℕ, 0<s ∧ x*(s:ℝ)<r ∧ (r:ℝ)<y*s := by
  obtain ⟨c,lc,uc⟩ := exists_rat_btwn hxy
  have hc : 0<c := by exact_mod_cast (hx.trans_lt lc)
  have hnum : 0≤c.num := (Rat.num_nonneg.mpr hc.le)
  have hden : (0:ℝ)<c.den := by exact_mod_cast c.den_pos
  have cast : (c.num.toNat:ℝ) = (c.num:ℝ) := by
    calc
      _ = ((c.num.toNat:ℤ):ℝ) := by norm_cast
      _ = _ := by rw [Int.toNat_of_nonneg hnum]
  refine ⟨c.num.toNat,c.den,c.den_pos,?_,?_⟩ <;> rw [cast]
  · rw [Rat.cast_def,lt_div_iff₀ hden] at lc
    exact lc
  · rw [Rat.cast_def,div_lt_iff₀ hden] at uc
    exact uc

theorem power_cut {P Q : ℝ} (hP : 1<P) (hQ : 1<Q) (r s : ℕ) :
    (P^r<Q^s ↔ (r:ℝ)<(Real.log Q/Real.log P)*s) ∧
    (Q^s<P^r ↔ (Real.log Q/Real.log P)*s<(r:ℝ)) := by
  have hp := Real.log_pos hP
  have q := Real.log_pos hQ
  have pp := pow_pos (zero_lt_one.trans hP) r
  have qp := pow_pos (zero_lt_one.trans hQ) s
  rw [←Real.log_lt_log_iff pp qp,←Real.log_lt_log_iff qp pp,Real.log_pow,Real.log_pow]
  have eq : Real.log Q/Real.log P*(s:ℝ)=(s*Real.log Q)/Real.log P := by ring
  rw [eq,lt_div_iff₀ hp,div_lt_iff₀ hp]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- A single rational slope separating the two ratios gives a certificate
using only powers of natural numbers. Conversely unequal real slopes always
have such a strict separating certificate. -/
theorem cut_of_unequal {p q a b : ℕ} (hp : 1<p) (hq : 1<q) (ha : 0<a) (hb : 0<b)
    (hne : Real.log q/Real.log p ≠
      Real.log (((b:ℝ)+1)/b)/Real.log (((a:ℝ)+1)/a)) :
    ∃ r s : ℕ, (p^r<q^s ∧ (b+1)^s*a^r < (a+1)^r*b^s) ∨
      (q^s<p^r ∧ (a+1)^r*b^s < (b+1)^s*a^r) := by
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have p' : (1:ℝ)<p := by exact_mod_cast hp
  have q' : (1:ℝ)<q := by exact_mod_cast hq
  let A := ((a:ℝ)+1)/a
  let B := ((b:ℝ)+1)/b
  have hA : 1<A := (one_lt_div ha').mpr (by linarith)
  have hB : 1<B := (one_lt_div hb').mpr (by linarith)
  let k := Real.log q/Real.log p
  let h := Real.log B/Real.log A
  have hn : k≠h := hne
  have hk : 0<k := div_pos (Real.log_pos q') (Real.log_pos p')
  have hh : 0<h := div_pos (Real.log_pos hB) (Real.log_pos hA)
  have cross (r s : ℕ) :
      (A^r < B^s ↔ (a+1)^r*b^s < (b+1)^s*a^r) ∧
      (B^s < A^r ↔ (b+1)^s*a^r < (a+1)^r*b^s) := by
    dsimp [A,B]
    rw [div_pow,div_pow,div_lt_div_iff₀ (pow_pos ha' r) (pow_pos hb' s),
      div_lt_div_iff₀ (pow_pos hb' s) (pow_pos ha' r)]
    exact_mod_cast (And.intro Iff.rfl Iff.rfl)
  rcases lt_or_gt_of_ne hn with lt | gt
  · obtain ⟨r,s,-,kl,lh⟩ := nat_cut hk.le lt
    refine ⟨r,s,Or.inr ⟨?_,(cross r s).1.mp ((power_cut hA hB r s).1.mpr lh)⟩⟩
    exact_mod_cast (power_cut p' q' r s).2.mpr kl
  · obtain ⟨r,s,-,hl,lk⟩ := nat_cut hh.le gt
    refine ⟨r,s,Or.inl ⟨?_,(cross r s).2.mp ((power_cut hA hB r s).2.mpr hl)⟩⟩
    exact_mod_cast (power_cut p' q' r s).1.mpr lk

theorem ties_of_equal_slopes {p q a b : ℕ} (hp : 1<p) (hq : 1<q) (ha : 0<a) (hb : 0<b)
    (eq : Real.log q/Real.log p = Real.log (((b:ℝ)+1)/b)/Real.log (((a:ℝ)+1)/a)) :
    ∃ ε : ℝ, 0<ε ∧ (p:ℝ)^ε=((a:ℝ)+1)/a ∧ (q:ℝ)^ε=((b:ℝ)+1)/b := by
  have hp' := Real.log_pos (show (1:ℝ)<p by exact_mod_cast hp)
  have hq' := Real.log_pos (show (1:ℝ)<q by exact_mod_cast hq)
  have A : 1<((a:ℝ)+1)/a := (one_lt_div (by exact_mod_cast ha)).mpr (by linarith)
  have B : 1<((b:ℝ)+1)/b := (one_lt_div (by exact_mod_cast hb)).mpr (by linarith)
  have pp : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have qp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  refine ⟨Real.log (((a:ℝ)+1)/a)/Real.log p,div_pos (Real.log_pos A) hp',?_,?_⟩
  · apply Real.log_injOn_pos (Real.rpow_pos_of_pos pp _) (zero_lt_one.trans A)
    rw [Real.log_rpow pp]; field_simp [hp'.ne']
  · apply Real.log_injOn_pos (Real.rpow_pos_of_pos qp _) (zero_lt_one.trans B)
    rw [Real.log_rpow qp]
    rw [div_eq_div_iff hp'.ne' (Real.log_pos A).ne'] at eq
    field_simp [hp'.ne']
    linarith
end OddRay
namespace OddRay
theorem log_ratio_of_ties {p q a b ε : ℝ} (hp : 1<p) (hq : 0<q) (ha : 0<a) (hb : 0<b)
    (ep : p^ε=(a+1)/a) (eq : q^ε=(b+1)/b) :
    Real.log (1+b⁻¹) = (Real.log q / Real.log p)*Real.log (1+a⁻¹) := by
  have hp0 : 0<p := by linarith
  have x : 1+a⁻¹ = (a+1)/a := by field_simp
  have y : 1+b⁻¹ = (b+1)/b := by field_simp
  rw [x,y,←ep,←eq,Real.log_rpow hq,Real.log_rpow hp0]
  field_simp [(Real.log_pos hp).ne']

end OddRay
namespace OddRay
open A705 OMA.S_oeis_a000705

theorem irrational_prime_slope {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) :
    Irrational (Real.log p / Real.log q) := by
  rintro ⟨c,hc⟩
  have hP := Real.log_pos (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
  have hQ := Real.log_pos (show (1:ℝ) < q by exact_mod_cast hq.one_lt)
  rw [Rat.cast_def,div_eq_div_iff (by exact_mod_cast c.den_nz) hQ.ne'] at hc
  apply prime_log_nonintegral hp hq hne c.den_pos
  refine ⟨c.num,?_⟩
  field_simp [hP.ne',hQ.ne']
  linarith only [hc]

end OddRay

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-383878.lean by @JamesSlash, adapting proofs/Erdos977.erdos_977.variants.schinzel.lean by @sebastianbachmaier.
open Polynomial

namespace OMAmo383878




lemma maxPF_mem {n : ℕ} (h : 1 < n) : (n.primeFactors.sup id) ∈ n.primeFactors := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 h
  obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_eq_sup n.primeFactors hne id
  rw [hx']
  exact hx

lemma prime_maxPF (n : ℕ) (h : 1 < n) : ((n.primeFactors.sup id)).Prime :=
  (Nat.mem_primeFactors.1 (maxPF_mem h)).1

lemma maxPF_dvd {n : ℕ} (h : 1 < n) : (n.primeFactors.sup id) ∣ n :=
  (Nat.mem_primeFactors.1 (maxPF_mem h)).2.1

lemma le_maxPF {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) : p ≤ (n.primeFactors.sup id) :=
  Finset.le_sup (f := id) (Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩)

lemma P_lemma (a : ℤ) (ha : 2 ≤ |a|) (m q : ℕ) (hm : 0 < m) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqm : q ∣ m) (hqd : (q : ℤ) ∣ eval a (cyclotomic m ℤ)) :
    (∀ t, t.Prime → t ∣ m → t ≤ q) ∧ ¬ ((q : ℤ) ^ 2 ∣ eval a (cyclotomic m ℤ)) := by
  haveI := Fact.mk hq
  obtain ⟨s, m', hm'q, hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' q hq.one_lt.ne'
  have hm'0 : m' ≠ 0 := by rintro rfl; simp at hmeq; omega
  haveI : NeZero (m' : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hm'q⟩
  have hroot : IsRoot (cyclotomic (q ^ s * m') (ZMod q)) (a : ZMod q) := by
    rw [IsRoot.def, ← hmeq]
    have := cyclotomic.eval_apply a m (Int.castRingHom (ZMod q))
    simp only [eq_intCast] at this
    rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hqd
  have hprim : IsPrimitiveRoot (a : ZMod q) m' :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).1 hroot
  have ha0 : (a : ZMod q) ≠ 0 := hprim.ne_zero hm'0
  have hdvd : m' ∣ q - 1 := by
    rw [hprim.eq_orderOf]; exact ZMod.orderOf_dvd_card_sub_one ha0
  have hm'le : m' ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
  refine ⟨fun t ht htm => ?_, ?_⟩
  · rw [hmeq] at htm
    rcases (Nat.Prime.dvd_mul ht).1 htm with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq ht hq).1 (ht.dvd_of_dvd_pow h))
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm'0) h; omega
  · have hs : s ≠ 0 := by
      rintro rfl; simp at hmeq; exact hm'q (hmeq ▸ hqm)
    have hmd : m = (q ^ (s - 1) * m') * q := by
      rw [hmeq]
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
      simp [pow_succ]; ring
    have hdpos : 0 < q ^ (s - 1) * m' := by
      have := hq.pos; positivity
    have hb1 : (q : ℤ) ∣ a ^ (q ^ (s - 1) * m') - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
    obtain ⟨c, hc⟩ := hb1
    have hbne : a ^ (q ^ (s - 1) * m') - 1 ≠ 0 := by
      intro h0
      have h2 : |a ^ (q ^ (s - 1) * m')| = |a| ^ (q ^ (s - 1) * m') := abs_pow _ _
      have h3 : (2:ℤ) ≤ |a| ^ (q ^ (s - 1) * m') :=
        le_trans ha (le_self_pow₀ (by linarith) hdpos.ne')
      rw [show a ^ (q ^ (s - 1) * m') = 1 by linarith] at h2
      simp at h2; linarith
    have hdiv : (a ^ (q ^ (s - 1) * m') - 1) * eval a (cyclotomic m ℤ) ∣
        (a ^ (q ^ (s - 1) * m')) ^ q - 1 := by
      have hmem : q ^ (s - 1) * m' ∈ m.properDivisors := by
        rw [Nat.mem_properDivisors]; refine ⟨⟨q, hmd⟩, ?_⟩
        rw [hmd]; have := hq.two_le
        nlinarith
      have := eval_dvd (x := a) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
      rw [← pow_mul, ← hmd]
      simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_one] using this
    have hS : eval a (cyclotomic m ℤ) ∣ ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
      have hgeom : (a ^ (q ^ (s - 1) * m')) ^ q - 1 = (a ^ (q ^ (s - 1) * m') - 1) *
          ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
        rw [← geom_sum_mul]; ring
      rw [hgeom] at hdiv
      exact (mul_dvd_mul_iff_left hbne).1 hdiv
    have key := odd_sq_dvd_geom_sum₂_sub (R := ℤ) 1 c (hq.odd_of_ne_two hq2)
    simp only [one_pow, mul_one] at key
    rw [show (1:ℤ) + q * c = a ^ (q ^ (s - 1) * m') by linarith] at key
    intro hsq
    have h3 : (q:ℤ) ^ 2 ∣ (q : ℤ) := by
      have := (dvd_sub (hsq.trans hS) key)
      simpa using this
    have h4 : q ^ 2 ∣ q := by exact_mod_cast h3
    have := Nat.le_of_dvd hq.pos h4
    have := hq.two_le
    nlinarith

lemma le_of_prime_factors (N n e : ℕ) (hN : 1 < N) (hn : 0 < n)
    (h : ∀ q, q.Prime → q ∣ N → q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧ N.factorization q ≤ e) :
    N ≤ ((n.primeFactors.sup id)) ^ e := by
  obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd hN.ne'
  obtain ⟨hqn, hqmax, hqe⟩ := h q hq hqN
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ N → d = q := by
    intro d hd hdN
    obtain ⟨hdn, hdmax, _⟩ := h d hd hdN
    exact le_antisymm (hqmax _ hd hdn) (hdmax _ hq hqn)
  have hNe := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) huniq
  have hf : N.factorization q = N.primeFactorsList.length := by
    conv_lhs => rw [hNe]
    simp [hq.factorization_pow]
  rw [hNe, ← hf]
  calc q ^ N.factorization q ≤ q ^ e := Nat.pow_le_pow_right hq.pos hqe
    _ ≤ _ := Nat.pow_le_pow_left (le_maxPF hn.ne' hq hqn) e

lemma norm_cyclotomic_le (m : ℕ) (hm : 0 < m) (Y : ℂ) :
    ‖eval Y (cyclotomic m ℂ)‖ ≤ (‖Y‖ + 1) ^ Nat.totient m := by
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod, norm_prod,
    ← Complex.card_primitiveRoots m, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro μ hμ
  rw [mem_primitiveRoots hm] at hμ
  simp only [eval_sub, eval_X, eval_C]
  calc ‖Y - μ‖ ≤ ‖Y‖ + ‖μ‖ := norm_sub_le _ _
    _ = ‖Y‖ + 1 := by rw [hμ.norm'_eq_one hm.ne']

lemma norm_cyclotomic_ge (m : ℕ) (hm : 0 < m) (Y : ℂ) (hY : 1 ≤ ‖Y‖) :
    (‖Y‖ - 1) ^ Nat.totient m ≤ ‖eval Y (cyclotomic m ℂ)‖ := by
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod, norm_prod,
    ← Complex.card_primitiveRoots m, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => sub_nonneg.2 hY)
  intro μ hμ
  rw [mem_primitiveRoots hm] at hμ
  simp only [eval_sub, eval_X, eval_C]
  calc ‖Y‖ - 1 = ‖Y‖ - ‖μ‖ := by rw [hμ.norm'_eq_one hm.ne']
    _ ≤ ‖Y - μ‖ := norm_sub_norm_le _ _

lemma eval_cyclotomic_mul_pow (R : Type*) [CommRing R] (r : ℕ) (hr : r.Prime) (a : ℕ)
    (har : r ∣ a) : ∀ (t : ℕ) (z : R),
    eval z (cyclotomic (a * r ^ t) R) = eval (z ^ (r ^ t)) (cyclotomic a R)
  | 0, z => by simp
  | t + 1, z => by
    rw [pow_succ, ← mul_assoc, ← cyclotomic_expand_eq_cyclotomic hr (dvd_mul_of_dvd_left har _),
      expand_eval, eval_cyclotomic_mul_pow R r hr a har t, ← pow_mul]
    congr 2; ring

lemma lower_bound (r s m : ℕ) (hr : r.Prime) (hs : 1 ≤ s) (hm : 0 < m) (hrm : ¬ r ∣ m)
    (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ((‖z‖ ^ (r ^ (s - 1))) ^ r - 1) ^ Nat.totient m ≤
      ‖eval z (cyclotomic (r ^ s * m) ℂ)‖ * (‖z‖ ^ (r ^ (s - 1)) + 1) ^ Nat.totient m := by
  have hk : r ^ s * m = (m * r) * r ^ (s - 1) := by
    obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs
    simp [pow_succ]; ring
  have h1 : eval z (cyclotomic (r ^ s * m) ℂ) =
      eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ) := by
    rw [hk, eval_cyclotomic_mul_pow ℂ r hr (m * r) (dvd_mul_left r m)]
  have h2 : eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ) *
      eval (z ^ (r ^ (s - 1))) (cyclotomic m ℂ) =
      eval ((z ^ (r ^ (s - 1))) ^ r) (cyclotomic m ℂ) := by
    rw [← eval_mul, ← cyclotomic_expand_eq_cyclotomic_mul hr hrm, expand_eval]
  have hy : ‖z ^ (r ^ (s - 1))‖ = ‖z‖ ^ (r ^ (s - 1)) := norm_pow _ _
  have hy1 : 1 ≤ ‖z ^ (r ^ (s - 1))‖ := hy ▸ one_le_pow₀ hz
  have h3 := norm_cyclotomic_ge m hm ((z ^ (r ^ (s - 1))) ^ r)
    (by rw [norm_pow]; exact one_le_pow₀ hy1)
  have h4 := norm_cyclotomic_le m hm (z ^ (r ^ (s - 1)))
  rw [norm_pow, hy] at h3
  rw [hy] at h4
  rw [h1]
  calc _ ≤ ‖eval ((z ^ (r ^ (s - 1))) ^ r) (cyclotomic m ℂ)‖ := h3
    _ = ‖eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ)‖ *
        ‖eval (z ^ (r ^ (s - 1))) (cyclotomic m ℂ)‖ := by rw [← h2, norm_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)

lemma pow_ineq (u A c r : ℝ) (φ : ℕ) (hφ : φ ≠ 0) (hu : 0 < u + 1) (hc : 0 ≤ c)
    (hA : c * (u + 1) < A) (hr : r ≤ c ^ φ) : r * (u + 1) ^ φ < A ^ φ := by
  calc r * (u + 1) ^ φ ≤ c ^ φ * (u + 1) ^ φ := mul_le_mul_of_nonneg_right hr (pow_pos hu _).le
    _ = (c * (u + 1)) ^ φ := (mul_pow _ _ _).symm
    _ < A ^ φ := pow_lt_pow_left₀ hA (by positivity) hφ

lemma grow (u : ℝ) (hu : 14 / 5 ≤ u) : ∀ r : ℕ, 3 ≤ r → (r : ℝ) * (u + 1) < u ^ r - 1 := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    have h2 : 14 / 5 * u ≤ u * u := mul_le_mul_of_nonneg_right hu (by linarith)
    have h3 : 14 / 5 * (u * u) ≤ u * (u * u) := mul_le_mul_of_nonneg_right hu (by positivity)
    push_cast
    nlinarith
  | succ r hr ih =>
    have hu0 : 0 < u := by linarith
    have h1 := mul_lt_mul_of_pos_left ih hu0
    push_cast
    rw [pow_succ]
    have : (3:ℝ) ≤ r := by exact_mod_cast hr
    have h2 : (0:ℝ) ≤ (u + 1) * (u * r - r - 1) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith

lemma grow3 : ∀ r : ℕ, 4 ≤ r → 3 * r + 1 < 2 ^ r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih => rw [pow_succ]; omega

lemma totient_ge_two (m : ℕ) (hm : 3 ≤ m) : 2 ≤ Nat.totient m := by
  have h1 := Nat.totient_even (by omega : 2 < m)
  have h2 : 0 < Nat.totient m := Nat.totient_pos.2 (by omega)
  obtain ⟨t, ht⟩ := h1
  omega

lemma conclude (X u A r : ℝ) (φ : ℕ) (hu : 0 < u + 1) (LB : A ^ φ ≤ X * (u + 1) ^ φ)
    (key : r * (u + 1) ^ φ < A ^ φ) : r < X :=
  lt_of_mul_lt_mul_right (lt_of_lt_of_le key LB) (pow_pos hu _).le

lemma cyc_two_complex (n : ℕ) :
    ‖eval (2:ℂ) (cyclotomic n ℂ)‖ = ((eval (2:ℤ) (cyclotomic n ℤ)).natAbs : ℝ) := by
  have := cyclotomic.eval_apply (2:ℤ) n (Int.castRingHom ℂ)
  simp only [eq_intCast, Int.cast_ofNat] at this
  rw [this, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

lemma zsigmondy (n : ℕ) (hn : 7 ≤ n) : ∃ q, q.Prime ∧ orderOf (2 : ZMod q) = n := by
  have hN1 : 1 < (eval (2:ℤ) (cyclotomic n ℤ)).natAbs := by
    have := sub_one_lt_natAbs_cyclotomic_eval (n := n) (q := 2) (by omega) (by norm_num)
    simpa using this
  have hodd : ¬ (2:ℤ) ∣ eval (2:ℤ) (cyclotomic n ℤ) := by
    have h := sub_dvd_eval_sub (2:ℤ) 0 (cyclotomic n ℤ)
    rw [← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero ℤ (by omega)] at h
    intro h2
    have := dvd_sub h2 h
    norm_num at this
  by_contra hcon
  push Not at hcon
  have hall : ∀ q, q.Prime → q ∣ (eval (2:ℤ) (cyclotomic n ℤ)).natAbs → q ∣ n := by
    intro q hq hqN
    by_contra hqn
    apply hcon q hq
    haveI := Fact.mk hq
    haveI : NeZero (n : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hqn⟩
    have hroot : IsRoot (cyclotomic n (ZMod q)) (2 : ZMod q) := by
      rw [IsRoot.def]
      have := cyclotomic.eval_apply (2:ℤ) n (Int.castRingHom (ZMod q))
      simp only [eq_intCast, Int.cast_ofNat] at this
      rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natCast_dvd.2 hqN
    exact ((isRoot_cyclotomic_iff).1 hroot).eq_orderOf.symm
  have hP : ∀ q, q.Prime → q ∣ (eval (2:ℤ) (cyclotomic n ℤ)).natAbs →
      q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧
        (eval (2:ℤ) (cyclotomic n ℤ)).natAbs.factorization q ≤ 1 := by
    intro q hq hqN
    have hqn := hall q hq hqN
    have hqΦ : (q:ℤ) ∣ eval (2:ℤ) (cyclotomic n ℤ) := Int.natCast_dvd.2 hqN
    have hq2 : q ≠ 2 := by rintro rfl; exact hodd (by exact_mod_cast hqΦ)
    obtain ⟨h1, h2⟩ := P_lemma 2 (by norm_num) n q (by omega) hq hq2 hqn hqΦ
    refine ⟨hqn, h1, ?_⟩
    by_contra hf
    push Not at hf
    apply h2
    have : q ^ 2 ∣ (eval (2:ℤ) (cyclotomic n ℤ)).natAbs :=
      (hq.pow_dvd_iff_le_factorization (by omega)).2 hf
    exact Int.natCast_dvd.2 (by exact_mod_cast this)
  have hle := le_of_prime_factors _ n 1 hN1 (by omega) hP
  rw [pow_one] at hle
  obtain ⟨q0, hq0, hq0N⟩ := Nat.exists_prime_and_dvd hN1.ne'
  obtain ⟨hq0n, -, -⟩ := hP q0 hq0 hq0N
  have hq02 : q0 ≠ 2 := by
    rintro rfl; exact hodd (by exact_mod_cast (Int.natCast_dvd.2 hq0N))
  have hrp : ((n.primeFactors.sup id)).Prime := prime_maxPF n (by omega)
  have hr3 : 3 ≤ (n.primeFactors.sup id) := by
    have := le_maxPF (by omega) hq0 hq0n
    have := hq0.two_le
    omega
  set r := (n.primeFactors.sup id) with hr
  obtain ⟨s, m, hrm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) r (by omega)
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hnm; omega
    · exact h
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exfalso
      have hrn : r ∣ n := hr ▸ maxPF_dvd (show 1 < n by omega)
      rw [h, pow_zero, one_mul] at hnm; rw [hnm] at hrn; exact hrm hrn
    · exact h
  have LB := lower_bound r s m hrp hs hm hrm (2:ℂ) (by norm_num)
  rw [← hnm, cyc_two_complex] at LB
  have h2n : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [h2n] at LB
  have hφ : Nat.totient m ≠ 0 := (Nat.totient_pos.2 hm).ne'
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr3
  have key : (r:ℝ) < ((eval (2:ℤ) (cyclotomic n ℤ)).natAbs : ℝ) := by
    apply conclude _ _ _ _ _ (by positivity) LB
    rcases (by omega : s = 1 ∨ 2 ≤ s) with hs1 | hs2
    · subst hs1
      simp only [Nat.sub_self, pow_zero, pow_one]
      rcases (by omega : r = 3 ∨ 4 ≤ r) with hr3' | hr4
      · have hm3 : 3 ≤ m := by rw [hr3', pow_one] at hnm; omega
        have hφ2 := totient_ge_two m hm3
        apply pow_ineq _ _ (23 / 10) _ _ hφ (by norm_num) (by norm_num)
        · rw [hr3']; norm_num
        · rw [hr3']
          calc ((3:ℕ):ℝ) ≤ (23/10) ^ 2 := by norm_num
            _ ≤ _ := pow_le_pow_right₀ (by norm_num) hφ2
      · apply pow_ineq _ _ r _ _ hφ (by norm_num) (by positivity)
        · have := grow3 r hr4
          have : ((3 * r + 1 : ℕ) : ℝ) < ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at this
          linarith
        · exact le_self_pow₀ (by linarith) hφ
    · have hu : (14 / 5 : ℝ) ≤ 2 ^ (r ^ (s - 1)) := by
        have h1 : 3 ≤ r ^ (s - 1) :=
          le_trans hr3 (Nat.le_self_pow (by omega) r)
        calc (14 / 5 : ℝ) ≤ 2 ^ 3 := by norm_num
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) h1
      apply pow_ineq _ _ r _ _ hφ (by positivity) (by positivity)
      · exact grow _ hu r hr3
      · exact le_self_pow₀ (by linarith) hφ
  have : ((eval (2:ℤ) (cyclotomic n ℤ)).natAbs : ℝ) ≤ r := by exact_mod_cast hle
  linarith


end OMAmo383878

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos889.erdos_889.variants.v1_eq_1_finite.R2.H2.lean Extended here to cover even bases as well.
namespace FreshPrimes
open Polynomial
private theorem power_cyclotomic_order {p n q : ℕ} (hn : 0 < n) (pq : q.Prime)
    (hd : q ∣ ((cyclotomic n ℤ).eval (p : ℤ)).natAbs) :
    orderOf (p : ZMod q) = n / q ^ n.factorization q ∧
      n / q ^ n.factorization q ∣ q - 1 := by
  let : Fact q.Prime := ⟨pq⟩
  have hr : IsRoot (cyclotomic n (ZMod q)) (Nat.castRingHom (ZMod q) p) := by
    have c : ((p : ℤ) : ZMod q) = ↑(Int.castRingHom (ZMod q) p) := by simp
    rw [IsRoot.def, ← map_cyclotomic_int n (ZMod q), eval_map, Nat.coe_castRingHom,
      ← Int.cast_natCast, c, eval₂_hom, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply Int.dvd_natAbs.1
    exact_mod_cast hd
  have hc : ¬q ∣ p := pq.coprime_iff_not_dvd.mp (coprime_of_root_cyclotomic hn hr).symm
  let m := n / q ^ n.factorization q
  let : NeZero (m : ZMod q) := NeZero.of_not_dvd _ (Nat.not_dvd_ordCompl pq hn.ne')
  have form : q ^ n.factorization q * m = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have hr' : (cyclotomic (q ^ n.factorization q * m) (ZMod q)).IsRoot (p : ZMod q) := by
    rw [form]
    exact hr
  have eqn := (isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp hr').eq_orderOf
  refine ⟨eqn.symm, ?_⟩
  rw [show n / q ^ n.factorization q = orderOf (p : ZMod q) from eqn]
  exact ZMod.orderOf_dvd_card_sub_one (mt (CharP.cast_eq_zero_iff _ _ _).1 hc)

private theorem power_cyclotomic_div {p n d : ℕ} (hp : 1 ≤ p) (hd : d ∈ n.properDivisors) :
    (p ^ d - 1) * ((cyclotomic n ℤ).eval (p : ℤ)).natAbs ∣ p ^ n - 1 := by
  have h := eval_dvd (x := (p : ℤ))
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hd)
  simp only [eval_mul, eval_sub, eval_X_pow, eval_one] at h
  have castpow (k : ℕ) : (p : ℤ)^k - 1 = ((p^k-1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hp), Nat.cast_pow, Nat.cast_one]
  have h' := Int.natAbs_dvd_natAbs.mpr h
  simpa only [castpow, Int.natAbs_mul, Int.natAbs_natCast] using h'

private theorem power_cyclotomic_no_square {p n q : ℕ} (hp : 3 ≤ p)
    (hn : 2 < n) (pq : q.Prime) (dn : q ∣ n)
    (hF : q ∣ ((cyclotomic n ℤ).eval (p : ℤ)).natAbs) :
    ¬ q^2 ∣ ((cyclotomic n ℤ).eval (p : ℤ)).natAbs := by
  let : Fact q.Prime := ⟨pq⟩
  let d := n / q
  let a := p^d
  have form : d*q=n := Nat.div_mul_cancel dn
  have dpos : 0 < d := Nat.div_pos (Nat.le_of_dvd (by omega) dn) pq.pos
  have apos : 1 < a := Nat.one_lt_pow dpos.ne' (by omega : 1 < p)
  have dmem : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr
    ⟨⟨q,form.symm⟩, Nat.div_lt_self (by omega) pq.one_lt⟩
  have divF := power_cyclotomic_div (p := p) (by omega) dmem
  have power : a^q=p^n := by rw [show a = p ^ d by rfl, ← pow_mul, form]
  rw [← power] at divF
  change (a-1) * _ ∣ a^q-1 at divF
  obtain ⟨ordp,orddiv⟩ := power_cyclotomic_order (by omega) pq hF
  have total : q ^ n.factorization q * (n / q ^ n.factorization q) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n q
  intro hs
  have div2 : (a-1)*q^2 ∣ a^q-1 := (Nat.mul_dvd_mul_left _ hs).trans divF
  by_cases qt : q=2
  · subst q
    have m1 : n / 2 ^ n.factorization 2 = 1 := Nat.dvd_one.mp orddiv
    rw [m1, mul_one] at total
    have ee : 2 ≤ n.factorization 2 := by
      by_contra! h
      interval_cases h' : n.factorization 2 <;> simp at total <;> omega
    obtain ⟨k,hk⟩ : ∃ k, n.factorization 2 = k+2 := ⟨_, (Nat.sub_add_cancel ee).symm⟩
    have dk : d = 2^k*2 := by rw [hk, pow_succ, pow_succ] at total; omega
    have ak : a = (p^(2^k))^2 := by change p^d = _; rw [dk,pow_mul]
    have neq : a^2-1=(a-1)*(a+1) := by
      have hh : a-1+1=a := by omega
      rw [← hh]
      simp only [Nat.add_sub_cancel]
      have e : (a-1+1)^2=(a-1)*(a-1+1+1)+1 := by ring
      omega
    rw [neq] at div2
    have ff := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < a-1) div2
    have oddp : Odd p := by
      by_contra hpEven
      have d2 : 2 ∣ p := (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hpEven))
      have habs : ((cyclotomic n ℤ).eval (p:ℤ)).natAbs ∣ p^n-1 := by
        have dm : 1 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _,by omega⟩
        exact (dvd_mul_left _ _).trans (power_cyclotomic_div (p:=p) (by omega) dm)
      have e := hF.trans habs
      have f : 2 ∣ p^n := d2.trans (dvd_pow_self p (by omega))
      have pos : 0 < p^n := pow_pos (by omega) _
      omega
    obtain ⟨j,hj⟩ := oddp.pow (n:=2^k)
    rw [ak,hj] at ff
    obtain ⟨z,hz⟩ := ff
    have eh : (2*j+1)^2+1 = 4*(j*j+j)+2 := by ring
    omega

  · have md : orderOf (p : ZMod q) ∣ n := ⟨q^n.factorization q, by
      rw [ordp,mul_comm,total]⟩
    have ax : (a : ZMod q)^q = 1 := by
      rw [show a = p^d from rfl, Nat.cast_pow, ← pow_mul, form]
      exact orderOf_dvd_iff_pow_eq_one.mp md
    rw [ZMod.pow_card] at ax
    have hdiv : q ∣ a-1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one, ax, sub_self]
    have na : ¬ q ∣ a := by
      intro h
      have := (ZMod.natCast_eq_zero_iff _ _).mpr h
      rw [ax] at this
      exact one_ne_zero this
    have vv := padicValNat.pow_sub_pow (p:=q) (x:=a) (y:=1)
      (pq.odd_of_ne_two qt) apos hdiv na pq.ne_zero
    simp only [one_pow,padicValNat_self] at vv
    obtain ⟨u,hu⟩ := div2
    have hpos := Nat.one_lt_pow pq.ne_zero apos
    have u0 : u ≠ 0 := by intro e; rw [e,mul_zero] at hu; omega
    rw [hu, padicValNat.mul (Nat.mul_ne_zero (by omega) (pow_ne_zero _ pq.ne_zero)) u0,
      padicValNat.mul (by omega) (pow_ne_zero _ pq.ne_zero), padicValNat.pow,
      padicValNat_self] at vv
    omega

theorem power_primitive_prime {p n : ℕ} (hp : 3 ≤ p) (hn : 2 < n) :
    ∃ q : ℕ, q.Prime ∧ orderOf (p : ZMod q) = n := by
  let F := ((cyclotomic n ℤ).eval (p : ℤ)).natAbs
  have hF : 1 < F := lt_of_le_of_lt (by omega : 1 ≤ p-1)
    (sub_one_lt_natAbs_cyclotomic_eval (n:=n) (by omega) (by omega))
  by_contra miss
  have dividing {q : ℕ} (pq : q.Prime) (dv : q ∣ F) : q ∣ n := by
    by_contra nd
    have o := (power_cyclotomic_order (p:=p) (n:=n) (by omega) pq dv).1
    simp [Nat.factorization_eq_zero_of_not_dvd nd] at o
    exact miss ⟨q,pq,o⟩
  have lesser {q s : ℕ} (pq : q.Prime) (ps : s.Prime) (hq : q ∣ F)
      (hs : s ∣ F) (ne : s ≠ q) : s < q := by
    have hd := dividing ps hs
    have form := Nat.ordProj_mul_ordCompl_eq_self n q
    change q^n.factorization q * (n/q^n.factorization q)=n at form
    rw [← form] at hd
    rcases ps.dvd_mul.mp hd with h | h
    · exact (ne ((Nat.prime_dvd_prime_iff_eq ps pq).mp (ps.dvd_of_dvd_pow h))).elim
    · have hlt := Nat.le_of_dvd (by have := pq.one_lt; omega : 0 < q-1)
        (h.trans (power_cyclotomic_order (p:=p) (n:=n) (by omega) pq hq).2)
      omega
  obtain ⟨q,pq,hq⟩ := Nat.exists_prime_and_dvd (n:=F) (by omega)
  have fpow := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : F ≠ 0) (p:=q) (by
    intro s ps hs
    by_contra ne
    have h := lesser pq ps hq hs ne
    have h' := lesser ps pq hs hq (Ne.symm ne)
    omega)
  have dn := dividing pq hq
  have tdiv := Nat.totient_dvd_of_dvd dn
  rw [Nat.totient_prime pq] at tdiv
  have tle := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega : 0 < n)) tdiv
  have qF : q < F := calc
    q ≤ 2^(q-1) := by have h : q-1 < 2^(q-1) := Nat.lt_two_pow_self; omega
    _ ≤ (p-1)^n.totient := by gcongr <;> omega
    _ < F := sub_one_pow_totient_lt_natAbs_cyclotomic_eval (by omega) (by omega)
  have len : 2 ≤ F.primeFactorsList.length := by
    by_contra! h
    interval_cases he : F.primeFactorsList.length <;> simp at fpow <;> omega
  apply power_cyclotomic_no_square hp hn pq dn hq
  change q^2 ∣ F
  conv_rhs => rw [fpow]
  exact pow_dvd_pow q len

theorem power_primitive_plus {p k : ℕ} (hp : 3 ≤ p) (hk : 1 < k) :
    ∃ q : ℕ, q.Prime ∧ orderOf (p : ZMod q) = 2*k ∧ 2*k < q ∧ q ∣ p^k+1 := by
  obtain ⟨q,pq,eqo⟩ := power_primitive_prime hp (n:=2*k) (by omega)
  let : Fact q.Prime := ⟨pq⟩
  have eq1 := pow_orderOf_eq_one (p : ZMod q)
  rw [eqo] at eq1
  have p0 : (p : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : 2*k ≠ 0)] at eq1
    exact zero_ne_one eq1
  have dl := ZMod.orderOf_dvd_card_sub_one p0
  rw [eqo] at dl
  have small := Nat.le_of_dvd (by have := pq.one_lt; omega : 0 < q-1) dl
  refine ⟨q,pq,eqo,by omega,?_⟩
  have sq1 : ((p : ZMod q)^k)^2 = 1 := by rw [← pow_mul,Nat.mul_comm k 2]; exact eq1
  rcases sq_eq_one_iff.mp sq1 with bad | good
  · have dk := orderOf_dvd_of_pow_eq_one bad
    rw [eqo] at dk
    have := Nat.le_of_dvd (by omega : 0 < k) dk
    omega
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_pow,good,neg_add_cancel]


end FreshPrimes

namespace FreshPrimes

theorem large_order {x k : ℕ} (hx : 1 < x) (hk : 7≤k) :
    ∃ q : ℕ, q.Prime ∧ orderOf (x : ZMod q) = k := by
  by_cases h : x=2
  · subst x; exact OMAmo383878.zsigmondy k hk
  · exact power_primitive_prime (by omega) (by omega)

/-- A primitive prime at exponent k prevents every prime in x^k-1
from already dividing x^h-1 for a smaller positive exponent. -/
theorem minus_order {x k h : ℕ} (hx : 1 < x) (hh : 0 < h) (hk : h < k)
    (ord : ∃ q : ℕ, q.Prime ∧ orderOf (x : ZMod q) = k)
    (inc : ∀ r : ℕ, r.Prime → r ∣ x^k-1 → r ∣ x^h-1) : False := by
  obtain ⟨q,hq,o⟩ := ord
  let : Fact q.Prime := ⟨hq⟩
  have eq1 := pow_orderOf_eq_one (x:ZMod q)
  rw [o] at eq1
  have dv (t : ℕ) : q ∣ x^t-1 ↔ (x:ZMod q)^t=1 := by
    rw [←ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)),Nat.cast_one,Nat.cast_pow,sub_eq_zero]
  have small := orderOf_dvd_of_pow_eq_one ((dv h).mp (inc q hq ((dv k).mpr eq1)))
  rw [o] at small
  exact hk.not_ge (Nat.le_of_dvd hh small)

/-- The corresponding argument uses order 2k for x^k+1. -/
theorem plus_order {x k h : ℕ} (hh : 0 < h) (hk : h < k)
    (ord : ∃ q : ℕ, q.Prime ∧ orderOf (x : ZMod q) = 2*k)
    (inc : ∀ r : ℕ, r.Prime → r ∣ x^k+1 → r ∣ x^h+1) : False := by
  obtain ⟨q,hq,o⟩ := ord
  let : Fact q.Prime := ⟨hq⟩
  have eq1 := pow_orderOf_eq_one (x:ZMod q)
  rw [o] at eq1
  have sq : ((x:ZMod q)^k)^2=1 := by rw [←pow_mul,mul_comm k];exact eq1
  have neg : (x:ZMod q)^k = -1 := (sq_eq_one_iff.mp sq).resolve_left (by
    intro e
    have d := orderOf_dvd_of_pow_eq_one e
    rw [o] at d
    have := Nat.le_of_dvd (hh.trans hk) d
    omega)
  have dv (t : ℕ) : q ∣ x^t+1 ↔ (x:ZMod q)^t = -1 := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one,eq_neg_iff_add_eq_zero]
  have e := (dv h).mp (inc q hq ((dv k).mpr neg))
  have eh : (x:ZMod q)^(2*h)=1 := by rw [mul_comm,pow_mul,e];ring
  have d := orderOf_dvd_of_pow_eq_one eh
  rw [o] at d
  have := Nat.le_of_dvd (by omega : 0 < 2*h) d
  omega

theorem shared_minus {x k h : ℕ} (hx : 1 < x) (hh : 0 < h) (hk : h < k)
    (inc : ∀ r : ℕ, r.Prime → r ∣ x^k-1 → r ∣ x^h-1) : k=2 ∧ h=1 := by
  by_contra! bad
  have hk3 : 3≤k := by omega
  by_cases x3 : 3≤x
  · exact minus_order hx hh hk (power_primitive_prime x3 hk3) inc
  have x2 : x=2 := by omega
  subst x
  by_cases big : 7≤k
  · exact minus_order (by decide) hh hk (OMAmo383878.zsigmondy k big) inc
  have check : ∀ k ∈ Finset.Icc 3 6, ∀ h ∈ Finset.Icc 1 (k-1),
      ∃ r ∈ Finset.range 32, Nat.Prime r ∧ r ∣ 2^k-1 ∧ ¬ r ∣ 2^h-1 := by decide
  obtain ⟨r,-,hr,hd,hn⟩ := check k (Finset.mem_Icc.mpr ⟨hk3,by omega⟩) h
    (Finset.mem_Icc.mpr ⟨hh,by omega⟩)
  exact hn (inc r hr hd)

theorem shared_plus {x k h : ℕ} (hx : 1 < x) (hh : 0 < h) (hk : h < k)
    (inc : ∀ r : ℕ, r.Prime → r ∣ x^k+1 → r ∣ x^h+1) : x=2 ∧ k=3 ∧ h=1 := by
  by_contra! bad
  by_cases x3 : 3≤x
  · exact plus_order hh hk (power_primitive_prime x3 (by omega)) inc
  have x2 : x=2 := by omega
  subst x
  by_cases big : 7≤2*k
  · exact plus_order hh hk (OMAmo383878.zsigmondy _ big) inc
  have check : ∀ k ∈ Finset.Icc 2 3, ∀ h ∈ Finset.Icc 1 (k-1),
      (k=3 ∧ h=1) ∨ ∃ r ∈ Finset.range 8, Nat.Prime r ∧ r ∣ 2^k+1 ∧ ¬ r ∣ 2^h+1 := by decide
  rcases check k (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) h (Finset.mem_Icc.mpr ⟨hh,by omega⟩)
    with good | ⟨r,-,hr,hd,hn⟩
  · exact (bad rfl good.1) good.2
  · exact hn (inc r hr hd)
end FreshPrimes

namespace UnitNeighbors

theorem coordinate (r : ℕ) (hr : r.Prime) {n : ℕ} (hn : 0 < n) :
    (padicValRat r (((n:ℚ)+1)/n):ℚ) =
      ((n+1).factorization r:ℚ) - (n.factorization r:ℚ) := by
  let : Fact r.Prime := ⟨hr⟩
  rw [←Nat.cast_add_one]
  simp only [padicValRat.div (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) (Nat.cast_ne_zero.mpr hn.ne'),
    padicValRat.of_nat,Int.cast_sub,Int.cast_natCast,Nat.factorization_def _ hr]

theorem two_weight {n : ℕ} (hn : 0 < n) :
    0 < (n.factorization 2+(n+1).factorization 2) ∧
    (padicValRat 2 (((n:ℚ)+1)/n):ℚ) =
      if 2 ∣ n then -((n.factorization 2+(n+1).factorization 2):ℚ) else ((n.factorization 2+(n+1).factorization 2):ℚ) := by
  rw [coordinate 2 Nat.prime_two hn]
  by_cases h : 2 ∣ n
  · have nh : ¬2 ∣ n+1 := by omega
    have pos := Nat.prime_two.factorization_pos_of_dvd hn.ne' h
    simp [h,Nat.factorization_eq_zero_of_not_dvd nh,pos]
  · have h' : 2 ∣ n+1 := by omega
    have pos := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero n) h'
    simp [h,Nat.factorization_eq_zero_of_not_dvd h,pos]

theorem separate_signs {a b c d : ℕ} (left : a=0 ∨ b=0) (right : c=0 ∨ d=0)
    (e : (a:ℚ)-b=c-d) : a=c ∧ b=d := by
  have e' : a+d=c+b := by exact_mod_cast (show (a:ℚ)+d=c+b by linarith)
  omega

theorem exponents_outside (rank : type_of% @PriceTranscendence.valuation_minor) {α : ℝ} (irr : Irrational α) {q : ℕ} (hq : q.Prime) (qt : 2 < q)
    (qrat : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ)) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (rn : ∃ z : ℚ, (((n:ℝ)+1)/n)^α=(z:ℝ)) (rm : ∃ z : ℚ, (((m:ℝ)+1)/m)^α=(z:ℝ))
    (par : (2 ∣ n) ↔ (2 ∣ m)) {r : ℕ} (hr : r.Prime) (rq : r≠q) :
    (n.factorization 2+(n+1).factorization 2) * (m+1).factorization r = (m.factorization 2+(m+1).factorization 2) * (n+1).factorization r ∧
    (n.factorization 2+(n+1).factorization 2) * m.factorization r = (m.factorization 2+(m+1).factorization 2) * n.factorization r := by
  have ratcast (t : ℕ) (hrat : ∃ z : ℚ, (((t:ℝ)+1)/t)^α=(z:ℝ)) :
      ∃ z : ℚ, ((((t:ℚ)+1)/t:ℚ):ℝ)^α=(z:ℝ) := by push_cast; exact hrat
  have h := rank α q 2 r _ _ irr hq Nat.prime_two hr qt.ne rq
    (div_pos (show (0:ℚ) < n+1 by positivity) (by exact_mod_cast hn))
    (div_pos (show (0:ℚ) < m+1 by positivity) (by exact_mod_cast hm)) qrat (ratcast n rn) (ratcast m rm)
  have det := congrArg (fun z : ℤ => (z:ℚ)) h
  push_cast at det
  rw [(two_weight hn).2,(two_weight hm).2,coordinate _ hr hn,coordinate _ hr hm] at det
  have eq : (((n.factorization 2+(n+1).factorization 2) * (m+1).factorization r:ℕ):ℚ) - ((n.factorization 2+(n+1).factorization 2) * m.factorization r:ℕ) =
      ((m.factorization 2+(m+1).factorization 2) * (n+1).factorization r:ℕ) - ((m.factorization 2+(m+1).factorization 2) * n.factorization r:ℕ) := by
    push_cast
    by_cases h : 2 ∣ n
    · rw [if_pos h,if_pos (par.mp h)] at det
      linarith only [det]
    · rw [if_neg h,if_neg (fun e => h (par.mpr e))] at det
      linarith only [det]
  have dis (k w : ℕ) : w*(k+1).factorization r=0 ∨ w*k.factorization r=0 := by
    by_cases h : r ∣ k
    · have no : ¬r ∣ k+1 := fun e => hr.not_dvd_one ((Nat.dvd_add_iff_right h).mpr e)
      simp [Nat.factorization_eq_zero_of_not_dvd no]
    · simp [Nat.factorization_eq_zero_of_not_dvd h]
  exact separate_signs (dis m _) (dis n _) eq
end UnitNeighbors

namespace UnitNeighbors
open FreshPrimes

theorem common_powers {x y s t : ℕ} (hx : 0 < x) (hxy : x < y) (hs : 0 < s) (ht : 0 < t)
    (e : y^s = x^t) : ∃ z h k : ℕ, 1 < z ∧ 0 < h ∧ h < k ∧ x=z^h ∧ y=z^k := by
  obtain ⟨z,ez,ey⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl ht.ne') e.symm
  let g := t.gcd s
  let h := s/g
  let k := t/g
  have hm : 0 < h := Nat.div_pos (Nat.le_of_dvd hs (Nat.gcd_dvd_right t s))
    (Nat.gcd_pos_of_pos_left s ht)
  have xz : x=z^h := ez
  have yz : y=z^k := ey
  have zpos : 0 < z := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,zero_pow hm.ne'] at xz
    omega
  have zgt : 1 < z := by
    by_contra! bad
    have eq : z=1 := by omega
    rw [eq,one_pow] at xz yz
    omega
  refine ⟨z,h,k,zgt,hm,?_,xz,yz⟩
  by_contra! bad
  have le := Nat.pow_le_pow_right zpos bad
  omega

theorem flags_pair (rank : type_of% @PriceTranscendence.valuation_minor) {α : ℝ} (irr : Irrational α) {q : ℕ} (hq : q.Prime) (qt : 2 < q)
    (qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ)) {n m : ℕ} (hn : 0 < n) (nm : n < m)
    (rn : ∃ z : ℚ, (((n:ℝ)+1)/n)^α=(z:ℝ)) (rm : ∃ z : ℚ, (((m:ℝ)+1)/m)^α=(z:ℝ))
    (par : (2 ∣ n) ↔ (2 ∣ m)) (qd : (q ∣ n) ↔ (q ∣ m))
    (qn : ¬q ∣ n → (q ∣ n+1 ↔ q ∣ m+1)) : n=2 ∧ m=8 := by
  have hm := hn.trans nm
  have rule := fun {r} (hr : Nat.Prime r) (rq : r ≠ q) =>
    exponents_outside rank irr hq qt qr hn hm rn rm par hr rq
  have wn := (two_weight hn).1
  have wm := (two_weight hm).1
  have eqpow {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (qx : ¬q ∣ x) (qy : ¬q ∣ y)
      (hh : ∀ r : ℕ, r.Prime → r≠q → (n.factorization 2+(n+1).factorization 2) * y.factorization r = (m.factorization 2+(m+1).factorization 2) * x.factorization r) :
      y^((n.factorization 2+(n+1).factorization 2)) = x^((m.factorization 2+(m+1).factorization 2)) := by
    apply Nat.factorization_inj (pow_ne_zero _ hy.ne') (pow_ne_zero _ hx.ne')
    ext r
    rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply]
    change (n.factorization 2+(n+1).factorization 2) * y.factorization r = (m.factorization 2+(m+1).factorization 2) * x.factorization r
    by_cases rp : r.Prime
    · by_cases e : r=q
      · subst r; simp [Nat.factorization_eq_zero_of_not_dvd qx,Nat.factorization_eq_zero_of_not_dvd qy]
      · exact hh r rp e
    · simp [Nat.factorization_eq_zero_of_not_prime _ rp]
  have support {x y : ℕ} (hy : 0 < y) (hx : 0 < x) (qdiv : q ∣ y → q ∣ x)
      (hh : ∀ r : ℕ, r.Prime → r≠q → (n.factorization 2+(n+1).factorization 2) * y.factorization r = (m.factorization 2+(m+1).factorization 2) * x.factorization r)
      (r : ℕ) (hr : r.Prime) (hyD : r ∣ y) : r ∣ x := by
    by_cases e : r=q
    · subst r;exact qdiv hyD
    by_contra hxD
    have h := hh r hr e
    rw [Nat.factorization_eq_zero_of_not_dvd hxD,mul_zero] at h
    exact (Nat.mul_pos wn (hr.factorization_pos_of_dvd hy.ne' hyD)).ne' h
  by_cases d : q ∣ n
  · have dm := qd.mp d
    have nc (j : ℕ) (h : q ∣ j) : ¬q ∣ j+1 :=
      fun e => hq.not_dvd_one ((Nat.dvd_add_iff_right h).mpr e)
    have ep := eqpow (Nat.succ_pos n) (Nat.succ_pos m) (nc n d) (nc m dm) (fun _ hr h => (rule hr h).1)
    obtain ⟨z,h,k,hz,hh,hk,ex,ey⟩ := common_powers (Nat.succ_pos n) (by omega : n+1 < m+1) wn wm ep
    have sub := support hm hn (fun _ => d) (fun _ hr h => (rule hr h).2)
    have inc (r : ℕ) (hr : r.Prime) (dv : r ∣ z^k-1) : r ∣ z^h-1 := by
      simpa only [←ex,←ey,Nat.add_sub_cancel,Nat.succ_sub_one] using sub r hr (by simpa only [←ey,Nat.add_sub_cancel] using dv)
    obtain ⟨rfl,rfl⟩ := shared_minus hz hh hk inc
    simp only [pow_one] at ex
    subst z
    have sq : m=n*(n+2) := by nlinarith only [ey]
    have w : (m.factorization 2+(m+1).factorization 2)=2*(n.factorization 2+(n+1).factorization 2) := by
      apply Nat.pow_right_injective (a:=n+1) (by omega)
      have congr := congrArg (fun x : ℕ => x^(n.factorization 2+(n+1).factorization 2)) ey
      exact ep.symm.trans (congr.trans (pow_mul (n+1) 2 _).symm)
    have nnq : ¬q ∣ n+2 := by
      intro e
      have div2 := (Nat.dvd_add_iff_right d).mpr e
      exact (Nat.le_of_dvd (by decide : 0 < 2) div2).not_gt qt
    have divides : n+2 ∣ n := by
      apply (Nat.factorization_le_iff_dvd (by omega) hn.ne').mp
      intro r
      by_cases rp : r.Prime
      · by_cases e : r=q
        · subst r; simp [Nat.factorization_eq_zero_of_not_dvd nnq]
        · have rel := (rule rp e).2
          have fac : m.factorization r = n.factorization r+(n+2).factorization r := by
            rw [sq,Nat.factorization_mul hn.ne' (by omega),Finsupp.add_apply]
          rw [fac] at rel
          have rel' : (n.factorization 2+(n+1).factorization 2) * (n.factorization r+(n+2).factorization r) =
              (n.factorization 2+(n+1).factorization 2) * (n.factorization r+n.factorization r) := by
            calc
              _ = (m.factorization 2+(m+1).factorization 2) * n.factorization r := rel
              _ = _ := by rw [w]; ring
          have eq := Nat.eq_of_mul_eq_mul_left wn rel'
          omega
      · simp [Nat.factorization_eq_zero_of_not_prime _ rp]
    have := Nat.le_of_dvd hn divides
    omega
  · have dm : ¬q ∣ m := fun e => d (qd.mpr e)
    have ep := eqpow hn hm d dm (fun _ hr h => (rule hr h).2)
    obtain ⟨z,h,k,hz,hh,hk,ex,ey⟩ := common_powers hn nm wn wm ep
    have inc (r : ℕ) (hr : r.Prime) (dv : r ∣ z^k+1) : r ∣ z^h+1 := by
      rw [←ex];rw [←ey] at dv
      exact support (Nat.succ_pos m) (Nat.succ_pos n) (qn d).mpr (fun _ hp ne => (rule hp ne).1) r hr dv
    obtain ⟨rfl,rfl,rfl⟩ := shared_plus hz hh hk inc
    exact ⟨by simpa using ex,by simpa using ey⟩
end UnitNeighbors

-- Earlier fixed-level uniqueness argument: Left to Solve desk note 1236065.
namespace UnitNeighbors
theorem prime_power_of_slope {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (q:ℝ)^(Real.log p/Real.log q) = p := by
  have hp' : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hq' : (0:ℝ)<q := by exact_mod_cast hq.pos
  have lq := Real.log_pos (show (1:ℝ)<q by exact_mod_cast hq.one_lt)
  apply Real.log_injOn_pos (Real.rpow_pos_of_pos hq' _) hp'
  rw [Real.log_rpow hq'];field_simp

theorem level_image {p q a b : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) :
    (((b:ℝ)+1)/b)^(Real.log p/Real.log q)=((a:ℝ)+1)/a := by
  have hq' : (0:ℝ)<q := by exact_mod_cast hq.pos
  rw [←eq,←ep,←Real.rpow_mul hq'.le,mul_comm ε,Real.rpow_mul hq'.le,prime_power_of_slope hp hq]

/-- Fixed positive multiplicities cannot participate in two different
ordered prime pairs. At an actual collision q, a second larger prime s
and (b+1)/b would supply three independent valuations: q, s and 2. -/
theorem unique_larger_prime (rank : type_of% @PriceTranscendence.valuation_minor) {p q r s a b : ℕ} {ε δ : ℝ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hpq : p < q) (hrs : r < s)
    (ha : 0 < a) (hb : 0 < b) (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (er : (r:ℝ)^δ=((a:ℝ)+1)/a) (es : (s:ℝ)^δ=((b:ℝ)+1)/b) : q=s := by
  by_contra ne
  let α := Real.log p / Real.log q
  have irr : Irrational α := OddRay.irrational_prime_slope hp hq hpq.ne
  have pos : (1:ℝ)<((b:ℝ)+1)/b := (one_lt_div (by exact_mod_cast hb)).mpr (by linarith)
  have equal : α=Real.log r/Real.log s := by
    apply (Real.rpow_right_inj (zero_lt_one.trans pos) pos.ne').mp
    exact (level_image hp hq ep eq).trans (level_image hr hs er es).symm
  have sp : (s:ℝ)^α = r := by rw [equal,prime_power_of_slope hr hs]
  have qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ) := ⟨p,by simpa [α] using prime_power_of_slope hp hq⟩
  have xr : ∃ z : ℚ, ((((b:ℚ)+1)/b:ℚ):ℝ)^α=(z:ℝ) := ⟨((a:ℚ)+1)/a,by push_cast;exact level_image hp hq ep eq⟩
  have sr : ∃ z : ℚ, ((s:ℚ):ℝ)^α=(z:ℝ) := ⟨r,by simpa using sp⟩
  have ot : 2 < q := hp.two_le.trans_lt hpq
  have st : 2 < s := hr.two_le.trans_lt hrs
  have det := rank α q 2 s (((b:ℚ)+1)/b) (s:ℚ) irr hq Nat.prime_two hs ot.ne (Ne.symm ne)
    (div_pos (by positivity) (by exact_mod_cast hb)) (by exact_mod_cast hs.pos) qr xr sr
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact s.Prime := ⟨hs⟩
  have z : padicValRat 2 (s:ℚ)=0 := by simp [padicValNat_primes st.ne]
  rw [padicValRat.self hs.one_lt,z,mul_one,zero_mul] at det
  have cast := congrArg (fun i : ℤ => (i:ℚ)) det
  rw [(two_weight hb).2] at cast
  have hpos := (two_weight hb).1
  have nz : (((b.factorization 2+(b+1).factorization 2:ℕ):ℚ))≠0 := by exact_mod_cast hpos.ne'
  split at cast
  · exact (neg_ne_zero.mpr nz) (by simpa only [Nat.cast_add,Int.cast_zero] using cast)
  · exact nz (by simpa only [Nat.cast_add,Int.cast_zero] using cast)
end UnitNeighbors

namespace UnitNeighbors
/-- Six choices of parity and divisibility by q, plus the single exceptional
level 8. This bounds the number of rational neighboring powers independently
of both the irrational exponent and the odd prime in its domain. -/
theorem seven_levels (rank : type_of% @PriceTranscendence.valuation_minor) {α : ℝ} (irr : Irrational α) {q : ℕ} (hq : q.Prime)
    (qt : 2 < q) (qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ)) :
    ∃ S : Finset ℕ, S.card ≤ 7 ∧ ∀ n : ℕ, 0 < n →
      (∃ z : ℚ, (((n:ℝ)+1)/n)^α=(z:ℝ)) → n ∈ S := by
  classical
  let label (n : ℕ) : Fin 7 := ⟨if n=8 then 6 else
    (if 2 ∣ n then 3 else 0)+(if q ∣ n then 0 else if q ∣ n+1 then 1 else 2),by
      split <;> (try split) <;> (try split) <;> (try split) <;> decide⟩
  let P (n : ℕ) := 0 < n ∧ ∃ z : ℚ, (((n:ℝ)+1)/n)^α=(z:ℝ)
  have distinct {n m : ℕ} (hn : P n) (hm : P m) (nm : n < m) (eq : label n = label m) : False := by
    have d := congrArg Fin.val eq
    simp only [label] at d
    have flags : m ≠ 8 ∧ (2 ∣ n ↔ 2 ∣ m) ∧ (q ∣ n ↔ q ∣ m) ∧
        (¬q ∣ n → (q ∣ n+1 ↔ q ∣ m+1)) := by
      repeat' split at d
      all_goals omega
    obtain ⟨_,bad⟩ := flags_pair rank irr hq qt qr hn.1 nm hn.2 hm.2 flags.2.1 flags.2.2.1 flags.2.2.2
    exact flags.1 bad
  let pick (c : Fin 7) := if h : ∃ n : ℕ, P n ∧ label n=c then h.choose else 0
  refine ⟨Finset.univ.image pick,(Finset.card_image_le.trans (by simp)),?_⟩
  intro n hn hrat
  have existsN : ∃ i : ℕ, P i ∧ label i=label n := ⟨n,⟨hn,hrat⟩,rfl⟩
  have prop : P (pick (label n)) ∧ label (pick (label n))=label n := by
    simp only [pick,dif_pos existsN]
    exact existsN.choose_spec
  apply Finset.mem_image.mpr
  refine ⟨label n,Finset.mem_univ _,?_⟩
  rcases lt_trichotomy (pick (label n)) n with lt | eq | gt
  · exact (distinct prop.1 ⟨hn,hrat⟩ lt prop.2).elim
  · exact eq
  · exact (distinct ⟨hn,hrat⟩ prop.1 gt prop.2.symm).elim
end UnitNeighbors

namespace UnitNeighbors
open OddRay

/-- Every other larger prime admits a separating integer-power witness at
these multiplicities. The two witnesses may depend on the prime pair. -/
theorem other_prime_cut (rank : type_of% @PriceTranscendence.valuation_minor) {p q a b : ℕ} {ε : ℝ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (ha : 0 < a) (hb : 0 < b) (he : 0 < ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (r s : ℕ) (hr : r.Prime) (hs : s.Prime) (hrs : r < s) (hne : r≠p ∨ s≠q) :
    ∃ i j : ℕ, (r^i < s^j ∧ (b+1)^j*a^i < (a+1)^i*b^j) ∨
      (s^j < r^i ∧ (a+1)^i*b^j < (b+1)^j*a^i) := by
  apply cut_of_unequal hr.one_lt hs.one_lt ha hb
  intro e
  obtain ⟨δ,-,er,es⟩ := ties_of_equal_slopes hr.one_lt hs.one_lt ha hb e
  have primes := unique_larger_prime rank hp hq hr hs hpq hrs ha hb ep eq er es
  subst s
  have eδ := (Real.rpow_right_inj (by exact_mod_cast hq.pos) (by exact_mod_cast hq.ne_one)).mp (eq.trans es.symm)
  subst δ
  have pr : p=r := by exact_mod_cast (Real.rpow_left_inj (Nat.cast_nonneg _) (Nat.cast_nonneg _) he.ne').mp (ep.trans er.symm)
  exact (hne.resolve_right (by simp)) pr.symm
end UnitNeighbors

namespace UnitNeighbors
open OddRay

theorem first_pair_level_two {p q a : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 0 < a) (he : 0 < ε) (ep : (p:ℝ)^ε=((a:ℝ)+1)/a)
    (eq : (q:ℝ)^ε=((2:ℝ)+1)/2) (three : q=3) : False := by
  subst q
  have p2 : p=2 := by have := hp.two_le;omega
  subst p
  obtain ⟨_,l,u⟩ := necessary_power_window (p:=2) (q:=3) (b:=2) (by decide)
    (by decide) ha (by decide) he ep eq
  have a4 : 4 ≤ a := by
    by_contra! tiny
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show a≤3 by omega)
    norm_num at l le
    omega
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show 9≤2*a+1 by omega)
  norm_num at le u
  omega

theorem same_flags_impossible (rank : type_of% @PriceTranscendence.valuation_minor) {p q a b i j : ℕ} {ε δ : ℝ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 0 < a) (hb : 0 < b) (hi : 0 < i) (hj : 0 < j) (he : 0 < ε) (hd : 0 < δ)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (er : (p:ℝ)^δ=((i:ℝ)+1)/i) (es : (q:ℝ)^δ=((j:ℝ)+1)/j)
    (lt : b < j) (par : 2 ∣ b ↔ 2 ∣ j) (qn : q ∣ b ↔ q ∣ j)
    (qn' : ¬q ∣ b → (q ∣ b+1 ↔ q ∣ j+1)) : False := by
  let α := Real.log p/Real.log q
  have irr : Irrational α := irrational_prime_slope hp hq hpq.ne
  have qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ) := ⟨p,by simpa [α] using prime_power_of_slope hp hq⟩
  have rn : ∃ z : ℚ, (((b:ℝ)+1)/b)^α=(z:ℝ) := ⟨((a:ℚ)+1)/a,by push_cast;exact level_image hp hq ep eq⟩
  have rm : ∃ z : ℚ, (((j:ℝ)+1)/j)^α=(z:ℝ) := ⟨((i:ℚ)+1)/i,by push_cast;exact level_image hp hq er es⟩
  have qt := hp.two_le.trans_lt hpq
  obtain ⟨rfl,rfl⟩ := flags_pair rank irr hq qt qr hb lt rn rm par qn qn'
  by_cases q3 : q=3
  · exact first_pair_level_two hp hq hpq ha he ep eq q3
  · have imp := (exponents_outside rank irr hq qt qr hb hj rn rm par Nat.prime_three (Ne.symm q3)).1
    norm_num [Nat.factorization_def] at imp
    have v9 : padicValNat 3 9=2 := by
      let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      rw [show 9=3^2 by decide,padicValNat.pow,padicValNat_self] <;> decide
    have v8 : padicValNat 2 8=3 := by
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [show 8=2^3 by decide,padicValNat.pow,padicValNat_self] <;> decide
    rw [v9,v8,padicValNat.eq_zero_of_not_dvd (by decide : ¬2 ∣ 9)] at imp
    omega

theorem six_collision_levels (rank : type_of% @PriceTranscendence.valuation_minor) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    ∃ S : Finset ℕ, S.card ≤ 6 ∧ ∀ a b : ℕ, 0 < a → 0 < b → ∀ ε : ℝ, 0 < ε →
        (p:ℝ)^ε=((a:ℝ)+1)/a → (q:ℝ)^ε=((b:ℝ)+1)/b → b ∈ S := by
  classical
  let α := Real.log p/Real.log q
  have irr : Irrational α := irrational_prime_slope hp hq hpq.ne
  have qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ) := ⟨p,by simpa [α] using prime_power_of_slope hp hq⟩
  obtain ⟨U,-,hU⟩ := seven_levels rank irr hq (hp.two_le.trans_lt hpq) qr
  let P (b : ℕ) := ∃ a : ℕ, 0 < a ∧ 0 < b ∧ ∃ ε : ℝ, 0 < ε ∧
    (p:ℝ)^ε=((a:ℝ)+1)/a ∧ (q:ℝ)^ε=((b:ℝ)+1)/b
  let S := U.filter P
  let c (b : ℕ) : Fin 6 := ⟨(if 2 ∣ b then 3 else 0)+(if q ∣ b then 0 else if q ∣ b+1 then 1 else 2),by
    split <;> split <;> (try split) <;> decide⟩
  have diff {b j : ℕ} (hbS : b ∈ S) (hjS : j ∈ S) (lt : b < j) (e : c b = c j) : False := by
    obtain ⟨a,ha,hb,ε,he,ep,eq⟩ := (Finset.mem_filter.mp hbS).2
    obtain ⟨i,hi,hj,δ,hd,er,es⟩ := (Finset.mem_filter.mp hjS).2
    have same := congrArg Fin.val e
    simp only [c] at same
    apply same_flags_impossible rank hp hq hpq ha hb hi hj he hd ep eq er es lt
    all_goals repeat' split at same
    all_goals omega
  refine ⟨S,?_,?_⟩
  · have h := Finset.card_le_card_of_injOn (s:=S) (t:=Finset.univ) c (by simp [Set.MapsTo])
      (by intro b hb j hj e;rcases lt_trichotomy b j with lt | eq | gt
          · exact (diff hb hj lt e).elim
          · exact eq
          · exact (diff hj hb gt e.symm).elim)
    simpa using h
  · intro a b ha hb ε he ep eq
    apply Finset.mem_filter.mpr
    exact ⟨hU b hb ⟨((a:ℚ)+1)/a,by push_cast;exact level_image hp hq ep eq⟩,a,ha,hb,ε,he,ep,eq⟩
end UnitNeighbors

namespace UnitNeighbors
/-- The parity of an admissible level is already fixed once one knows
whether q divides its numerator. Opposite parities would cancel all
valuations outside q in a product of two positive powers of jumps. -/
theorem parity_of_numerators (rank : type_of% @PriceTranscendence.valuation_minor) {α : ℝ} (irr : Irrational α) {q : ℕ} (hq : q.Prime)
    (qt : 2 < q) (qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ)) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (rn : ∃ z : ℚ, (((n:ℝ)+1)/n)^α=(z:ℝ)) (rm : ∃ z : ℚ, (((m:ℝ)+1)/m)^α=(z:ℝ))
    (same : q ∣ n+1 ↔ q ∣ m+1) : (2 ∣ n) ↔ (2 ∣ m) := by
  classical
  by_contra parity
  let u := n.factorization 2+(n+1).factorization 2
  let v := m.factorization 2+(m+1).factorization 2
  have hu : 0 < u := (two_weight hn).1
  have hv : 0 < v := (two_weight hm).1
  let topProduct := (n+1)^v*(m+1)^u
  let botProduct := n^v*m^u
  have hX : 0 < topProduct := by dsimp [topProduct]; positivity
  have hY : 0 < botProduct := by dsimp [botProduct]; positivity
  have calcX (r : ℕ) : topProduct.factorization r=v*(n+1).factorization r+u*(m+1).factorization r := by
    simp [topProduct,Nat.factorization_mul,Nat.factorization_pow]
  have calcY (r : ℕ) : botProduct.factorization r=v*n.factorization r+u*m.factorization r := by
    simp [botProduct,Nat.factorization_mul (pow_ne_zero _ hn.ne') (pow_ne_zero _ hm.ne'),Nat.factorization_pow]
  have outside (r : ℕ) (hr : r.Prime) (rq : r≠q) : topProduct.factorization r=botProduct.factorization r := by
    have ratcast (t : ℕ) (hrat : ∃ z : ℚ, (((t:ℝ)+1)/t)^α=(z:ℝ)) :
        ∃ z : ℚ, ((((t:ℚ)+1)/t:ℚ):ℝ)^α=(z:ℝ) := by push_cast; exact hrat
    have d := rank α q 2 r _ _ irr hq Nat.prime_two hr qt.ne rq
      (div_pos (show (0:ℚ) < n+1 by positivity) (by exact_mod_cast hn))
      (div_pos (show (0:ℚ) < m+1 by positivity) (by exact_mod_cast hm)) qr (ratcast n rn) (ratcast m rm)
    have d' := congrArg (fun z : ℤ => (z:ℚ)) d
    push_cast at d'
    rw [(two_weight hn).2,(two_weight hm).2,coordinate _ hr hn,coordinate _ hr hm] at d'
    rw [calcX,calcY]
    dsimp [v,u]
    apply Nat.cast_injective (R:=ℚ)
    push_cast
    by_cases a : 2 ∣ n <;> by_cases b : 2 ∣ m
    · exact (parity ⟨fun _ => b,fun _ => a⟩).elim
    · rw [if_pos a,if_neg b] at d'
      linarith only [d']
    · rw [if_neg a,if_pos b] at d'
      linarith only [d']
    · exact (parity ⟨fun e => (a e).elim,fun e => (b e).elim⟩).elim
  by_cases d : q ∣ n+1
  · let midProduct := q^(u+v)*botProduct
    have hZ : 0 < midProduct := Nat.mul_pos (pow_pos hq.pos _) hY
    have div : midProduct ∣ topProduct := by
      apply (Nat.factorization_le_iff_dvd hZ.ne' hX.ne').mp
      intro r
      by_cases rp : r.Prime
      · rw [show midProduct=q^(u+v)*botProduct from rfl,Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hY.ne',
          Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hq.factorization]
        by_cases e : r=q
        · subst r
          have nd {k : ℕ} (hd : q ∣ k+1) : ¬q ∣ k := fun h => hq.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hd)
          rw [Finsupp.single_eq_same,calcX,calcY,Nat.factorization_eq_zero_of_not_dvd (nd d),
            Nat.factorization_eq_zero_of_not_dvd (nd (same.mp d))]
          simp only [mul_one,mul_zero,zero_add,add_zero]
          have l := hq.factorization_pos_of_dvd (Nat.succ_ne_zero n) d
          have h := hq.factorization_pos_of_dvd (Nat.succ_ne_zero m) (same.mp d)
          nlinarith only [Nat.mul_le_mul_left v l,Nat.mul_le_mul_left u h]
        · simp [Finsupp.single_eq_of_ne e,outside r rp e]
      · simp [Nat.factorization_eq_zero_of_not_prime _ rp]
    have lower := Nat.le_of_dvd hX div
    have i := Nat.pow_le_pow_left (show n+1≤2*n by omega) v
    have j := Nat.pow_le_pow_left (show m+1≤2*m by omega) u
    have top : topProduct ≤ 2^(u+v)*botProduct := by
      calc
        _ ≤ (2*n)^v*(2*m)^u := Nat.mul_le_mul i j
        _ = _ := by dsimp [botProduct]; rw [mul_pow,mul_pow,pow_add]; ring
    have strict := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left qt (by omega : u+v≠0)) hY
    exact (lt_of_le_of_lt top strict).not_ge lower
  · have dm : ¬q ∣ m+1 := fun e => d (same.mpr e)
    have div : topProduct ∣ botProduct := by
      apply (Nat.factorization_le_iff_dvd hX.ne' hY.ne').mp
      intro r
      by_cases rp : r.Prime
      · by_cases e : r=q
        · subst r; simp [calcX,Nat.factorization_eq_zero_of_not_dvd d,Nat.factorization_eq_zero_of_not_dvd dm]
        · exact (outside r rp e).le
      · simp [Nat.factorization_eq_zero_of_not_prime _ rp]
    have small := Nat.le_of_dvd hY div
    have large : botProduct < topProduct := Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_left (Nat.lt_succ_self n) hv.ne')
      (Nat.pow_le_pow_left (Nat.le_succ m) u) (pow_pos (Nat.succ_pos m) u)
    exact large.not_ge small
end UnitNeighbors

namespace UnitNeighbors
theorem opposite_exponents (rank : type_of% @PriceTranscendence.valuation_minor) {α : ℝ} (irr : Irrational α) {q : ℕ} (hq : q.Prime) (qt : 2 < q)
    (qrat : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ)) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (rn : ∃ z : ℚ, (((n:ℝ)+1)/n)^α=(z:ℝ)) (rm : ∃ z : ℚ, (((m:ℝ)+1)/m)^α=(z:ℝ))
    (par : ¬((2 ∣ n) ↔ (2 ∣ m))) {r : ℕ} (hr : r.Prime) (rq : r≠q) :
    (n.factorization 2+(n+1).factorization 2) * (m+1).factorization r = (m.factorization 2+(m+1).factorization 2) * n.factorization r ∧
    (n.factorization 2+(n+1).factorization 2) * m.factorization r = (m.factorization 2+(m+1).factorization 2) * (n+1).factorization r := by
  have ratcast (t : ℕ) (hrat : ∃ z : ℚ, (((t:ℝ)+1)/t)^α=(z:ℝ)) :
      ∃ z : ℚ, ((((t:ℚ)+1)/t:ℚ):ℝ)^α=(z:ℝ) := by push_cast; exact hrat
  have h := rank α q 2 r _ _ irr hq Nat.prime_two hr qt.ne rq
    (div_pos (show (0:ℚ) < n+1 by positivity) (by exact_mod_cast hn))
    (div_pos (show (0:ℚ) < m+1 by positivity) (by exact_mod_cast hm)) qrat (ratcast n rn) (ratcast m rm)
  have det := congrArg (fun z : ℤ => (z:ℚ)) h
  push_cast at det
  rw [(two_weight hn).2,(two_weight hm).2,coordinate _ hr hn,coordinate _ hr hm] at det
  have eq : (((n.factorization 2+(n+1).factorization 2) * (m+1).factorization r:ℕ):ℚ) - ((n.factorization 2+(n+1).factorization 2) * m.factorization r:ℕ) =
      ((m.factorization 2+(m+1).factorization 2) * n.factorization r:ℕ) - ((m.factorization 2+(m+1).factorization 2) * (n+1).factorization r:ℕ) := by
    push_cast
    by_cases h : 2 ∣ n
    · rw [if_pos h,if_neg (fun b => par ⟨fun _ => b,fun _ => h⟩)] at det
      linarith only [det]
    · rw [if_neg h,if_pos (by by_contra b;exact par ⟨fun e => (h e).elim,fun e => (b e).elim⟩)] at det
      linarith only [det]
  have dis (k w : ℕ) : w*(k+1).factorization r=0 ∨ w*k.factorization r=0 := by
    by_cases h : r ∣ k
    · have no : ¬r ∣ k+1 := fun e => hr.not_dvd_one ((Nat.dvd_add_iff_right h).mpr e)
      simp [Nat.factorization_eq_zero_of_not_dvd no]
    · simp [Nat.factorization_eq_zero_of_not_dvd h]
  exact separate_signs (dis m _) (dis n _).symm eq

theorem stripped_power {q x y u v : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : ∀ r : ℕ, r.Prime → r ≠ q → u*y.factorization r=v*x.factorization r) :
    (ordCompl[q] y)^u=(ordCompl[q] x)^v := by
  apply Nat.factorization_inj (pow_ne_zero _ (Nat.ordCompl_pos _ hy.ne').ne') (pow_ne_zero _ (Nat.ordCompl_pos _ hx.ne').ne')
  ext r
  rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
    Nat.factorization_ordCompl,Nat.factorization_ordCompl]
  by_cases e : r=q
  · subst r;simp
  · rw [Finsupp.erase_ne e,Finsupp.erase_ne e]
    by_cases hr : r.Prime
    · exact h r hr e
    · simp [Nat.factorization_eq_zero_of_not_prime _ hr]

theorem consecutive_powers {n u v h : ℕ} (hn : 0 < n) (hh : 0 < h)
    (eu : n=u^h) (ev : n+1=v^h) : h=1 := by
  have uv : u < v := by
    by_contra! bad
    have := Nat.pow_le_pow_left bad h
    omega
  have hu : 0 < u := by by_contra! bad;rw [Nat.eq_zero_of_le_zero bad,zero_pow hh.ne'] at eu;omega
  have lower := OddRay.linear_growth uv h
  have dv : 1≤v-u := by omega
  have du := Nat.one_le_pow (h-1) u hu
  have h1 := Nat.mul_le_mul_left h dv
  have h2 := Nat.mul_le_mul_left (h*(v-u)) du
  simp only [mul_one] at h1 h2
  omega

theorem no_free_and_numerator (rank : type_of% @PriceTranscendence.valuation_minor) {α : ℝ} (irr : Irrational α) {q : ℕ} (hq : q.Prime)
    (qt : 2 < q) (qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ)) {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    (rn : ∃ z : ℚ, (((n:ℝ)+1)/n)^α=(z:ℝ)) (rm : ∃ z : ℚ, (((m:ℝ)+1)/m)^α=(z:ℝ))
    (nd : ¬q ∣ n) (nn : ¬q ∣ n+1) (md : q ∣ m+1) : False := by
  have nq : ¬q ∣ m := fun e => hq.not_dvd_one ((Nat.dvd_add_iff_right e).mpr md)
  let u := n.factorization 2+(n+1).factorization 2
  let v := m.factorization 2+(m+1).factorization 2
  have hn0 : 0 < n := by omega
  have hu : 0 < u := (two_weight hn0).1
  have hv : 0 < v := (two_weight hm).1
  have unstrip {k : ℕ} (nk : ¬q ∣ k) : ordCompl[q] k = k := by
    simp [Nat.factorization_eq_zero_of_not_dvd nk]
  let M := ordCompl[q] (m+1)
  have bound : q*M ≤ m+1 := by
    have pos := hq.factorization_pos_of_dvd (Nat.succ_ne_zero m) md
    have p : q ≤ q^(m+1).factorization q := Nat.le_self_pow pos.ne' _
    exact (Nat.mul_le_mul_right M p).trans_eq (Nat.ordProj_mul_ordCompl_eq_self (m+1) q)
  have small : M < m := by
    have hM : 0 < M := Nat.ordCompl_pos _ (Nat.succ_ne_zero _)
    by_contra! bad
    nlinarith only [bound,Nat.mul_le_mul (show 3≤q by omega) bad,hm]
  by_cases par : (2 ∣ n) ↔ (2 ∣ m)
  · have h := fun {r} (hr : r.Prime) (ne : r ≠ q) => exponents_outside rank irr hq qt qr hn0 hm rn rm par hr ne
    have e1 : M^u=(n+1)^v := by
      simpa only [unstrip nn] using stripped_power (Nat.succ_pos n) (Nat.succ_pos m) (fun _ hr ne => (h hr ne).1)
    have e2 : m^u=n^v := by
      simpa only [unstrip nd,unstrip nq] using stripped_power hn0 hm (fun _ hr ne => (h hr ne).2)
    have l := Nat.pow_lt_pow_left small hu.ne'
    have g := Nat.pow_lt_pow_left (Nat.lt_succ_self n) hv.ne'
    rw [e1,e2] at l
    exact g.not_gt l
  · have h := fun {r} (hr : r.Prime) (ne : r ≠ q) => opposite_exponents rank irr hq qt qr hn0 hm rn rm par hr ne
    have e1 : M^u=n^v := by
      simpa only [unstrip nd] using stripped_power hn0 (Nat.succ_pos m) (fun _ hr ne => (h hr ne).1)
    have e2 : m^u=(n+1)^v := by
      simpa only [unstrip nn,unstrip nq] using stripped_power (Nat.succ_pos n) hm (fun _ hr ne => (h hr ne).2)
    obtain ⟨x,mx,nx⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hu.ne') e1
    obtain ⟨y,my,ny⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hu.ne') e2
    have pos : 0 < u/(u.gcd v) := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hu)
    have one := consecutive_powers hn0 pos nx ny
    rw [one,pow_one] at nx ny
    let k := v/u.gcd v
    have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd hv (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_left _ hu)
    have em : m=(n+1)^k := by simpa only [←ny] using my
    have div : n^k ∣ m+1 := by
      have hM : M ∣ m+1 := Nat.ordCompl_dvd _ _
      simpa only [mx,←nx] using hM
    have n2 : n=2 := by
      have dv := (dvd_pow_self n hk.ne').trans div
      have eq := (ZMod.natCast_eq_zero_iff (m+1) n).mpr dv
      rw [em] at eq
      push_cast at eq
      simp only [ZMod.natCast_self,zero_add,one_pow] at eq
      have d2 : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by norm_num at eq ⊢;exact eq)
      have := Nat.le_of_dvd (by decide : 0 < 2) d2
      omega
    rw [n2] at em div
    change m=3^k at em
    rw [em] at md div
    have res (j : ℕ) : 3^j%8=1 ∨ 3^j%8=3 := by
      induction j with
      | zero => decide
      | succ j ih => rw [pow_succ,Nat.mul_mod];rcases ih with h|h <;> rw [h] <;> decide
    have ksmall : k≤2 := by
      by_contra! big
      have dx : 8 ∣ 3^k+1 := (pow_dvd_pow 2 (show 3≤k by omega)).trans div
      have z := Nat.mod_eq_zero_of_dvd dx
      have := res k
      omega
    interval_cases k
    · norm_num at md
      exact (hq.dvd_of_dvd_pow (show q ∣ 2^2 from md) |> Nat.le_of_dvd (by decide : 0 < 2)).not_gt qt
    · norm_num at div
end UnitNeighbors

namespace UnitGap

theorem exponential_gap {k : ℕ} (hk : 2≤k) : k < 3^(k-1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [show j+1-1=(j-1)+1 by omega,pow_succ]
    omega

/-- No power n^k with n at least three and k at least two divides
the preceding integer to (n+1)^k. -/
theorem no_power_divisor {n k : ℕ} (hn : 3≤n) (hk : 2≤k) :
    ¬n^k ∣ (n+1)^k-1 := by
  intro bad
  have nk : k≠0 := by omega
  have nn : n≠0 := by omega
  let N := (n+1)^k-1
  have lpow := Nat.one_lt_pow nk (show 1<n+1 by omega)
  have hN : N≠0 := by dsimp [N];omega
  have vbound (r : ℕ) (hr : r.Prime) : k*padicValNat r n ≤ padicValNat r N := by
    let : Fact r.Prime := ⟨hr⟩
    apply (padicValNat_dvd_iff_le hN).mp
    have div : r^(padicValNat r n) ∣ n := (padicValNat_dvd_iff_le nn).mpr le_rfl
    rw [Nat.mul_comm k,pow_mul]
    exact (pow_dvd_pow_of_dvd div k).trans bad
  by_cases odd : ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r ∣ n
  · obtain ⟨r,hr,rt,rn⟩ := odd
    let : Fact r.Prime := ⟨hr⟩
    have nr : ¬r ∣ n+1 := fun d => hr.not_dvd_one ((Nat.dvd_add_iff_right rn).mpr d)
    have lte := padicValNat.pow_sub_pow (p:=r) (x:=n+1) (y:=1) (hr.odd_of_ne_two rt)
      (by omega) (by simpa using rn) nr nk
    simp only [one_pow,Nat.add_sub_cancel] at lte
    have v := vbound r hr
    change _ ≤ padicValNat r ((n+1)^k-1) at v
    rw [lte] at v
    have t := one_le_padicValNat_of_dvd nn rn
    have large : k-1 ≤ padicValNat r k := by
      have hs := Nat.mul_le_mul_left (k-1) t
      have eq : (k-1)*padicValNat r n+padicValNat r n=k*padicValNat r n := by
        rw [←Nat.succ_mul,show (k-1).succ=k by omega]
      omega
    have dv := (padicValNat_dvd_iff_le nk).mpr large
    have le := Nat.le_of_dvd (by omega : 0<k) dv
    have r3 : 3≤r := by have := hr.two_le;omega
    exact (lt_of_lt_of_le (exponential_gap hk) (Nat.pow_le_pow_left r3 _)).not_ge le
  · have eqpow := Nat.eq_prime_pow_of_unique_prime_dvd nn (p:=2) (by
      intro r hr rn
      by_contra ne
      exact odd ⟨r,hr,ne,rn⟩)
    have length : 2≤n.primeFactorsList.length := by
      by_contra! h
      interval_cases e : n.primeFactorsList.length <;> simp [e] at eqpow <;> omega
    have four : 4 ∣ n := by rw [eqpow];exact pow_dvd_pow 2 length
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have n2 : 2 ∣ n := (by decide : 2 ∣ 4).trans four
    have no : ¬2 ∣ n+1 := by omega
    have t : 2 ≤ padicValNat 2 n := (padicValNat_dvd_iff_le nn).mp four
    have z1 : padicValNat 2 (n+2)=1 := by
      apply le_antisymm
      · by_contra! high
        have ff : 4 ∣ n+2 := (padicValNat_dvd_iff_le (by omega : n+2≠0)).mpr high
        omega
      · exact one_le_padicValNat_of_dvd (by omega) (by omega)
    have twice : 2*k≠0 := by omega
    have ltE := padicValNat.pow_two_sub_one (x:=n+1) (by omega) no twice (even_two_mul k)
    have decomp : (n+1)^(2*k)-1 = N*((n+1)^k+1) := by
      rw [Nat.mul_comm 2 k,pow_mul]
      have e : N+1=(n+1)^k := Nat.sub_add_cancel (by omega)
      rw [←e]; ring_nf; omega
    have fac := padicValNat.mul (p:=2) hN (Nat.succ_ne_zero ((n+1)^k))
    have even : 2 ∣ (n+1)^k+1 := by
      have hj : Odd (n+1) := by exact Nat.not_even_iff_odd.mp (by simpa [even_iff_two_dvd] using no)
      obtain ⟨t,ht⟩ := hj.pow (n:=k)
      omega
    have one := one_le_padicValNat_of_dvd (Nat.succ_ne_zero _) even
    rw [decomp,fac,Nat.add_sub_cancel,padicValNat.mul (by decide : (2:ℕ)≠0) nk,padicValNat_self] at ltE
    change _ = padicValNat 2 (n+2) + _ + _ at ltE
    rw [z1] at ltE
    have v := vbound 2 Nat.prime_two
    have large : 2*(k-1) ≤ padicValNat 2 k := by
      have hs := Nat.mul_le_mul_left (k-1) t
      have eq : (k-1)*padicValNat 2 n+padicValNat 2 n=k*padicValNat 2 n := by
        rw [←Nat.succ_mul,show (k-1).succ=k by omega]
      omega
    have dvd := (padicValNat_dvd_iff_le nk).mpr large
    have le := Nat.le_of_dvd (by omega : 0<k) dvd
    rw [pow_mul] at le
    exact (lt_of_lt_of_le (exponential_gap hk) (Nat.pow_le_pow_left (by decide : 3≤2^2) _)).not_ge le
end UnitGap

namespace UnitNeighbors
/-- A level n at least three which is coprime to q on both sides is
the sole rational neighboring power for this irrational exponent. -/
theorem free_is_unique (rank : type_of% @PriceTranscendence.valuation_minor) {α : ℝ} (irr : Irrational α) {q : ℕ} (hq : q.Prime) (qt : 2 < q)
    (qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ)) {n m : ℕ} (hn : 3 ≤ n) (hm : 0 < m)
    (rn : ∃ z : ℚ, (((n:ℝ)+1)/n)^α=(z:ℝ)) (rm : ∃ z : ℚ, (((m:ℝ)+1)/m)^α=(z:ℝ))
    (nd : ¬q ∣ n) (nn : ¬q ∣ n+1) : m=n := by
  by_cases md : q ∣ m+1
  · exact (no_free_and_numerator rank irr hq qt qr (by omega) hm rn rm nd nn md).elim
  have par := parity_of_numerators rank irr hq qt qr (by omega) hm rn rm ⟨fun e => (nn e).elim,fun e => (md e).elim⟩
  have h := fun {r} (hr : r.Prime) (ne : r ≠ q) => exponents_outside rank irr hq qt qr (by omega) hm rn rm par hr ne
  let u := n.factorization 2+(n+1).factorization 2
  let v := m.factorization 2+(m+1).factorization 2
  have hn0 : 0 < n := by omega
  have hu : 0 < u := (two_weight hn0).1
  have hv : 0 < v := (two_weight hm).1
  have unstrip {k : ℕ} (nk : ¬q ∣ k) : ordCompl[q] k = k := by
    simp [Nat.factorization_eq_zero_of_not_dvd nk]
  have e1 : (ordCompl[q] m)^u = n^v := by
    simpa only [unstrip nd] using stripped_power hn0 hm (fun _ hr ne => (h hr ne).2)
  have e2 : (m+1)^u=(n+1)^v := by
    simpa only [unstrip nn,unstrip md] using stripped_power (Nat.succ_pos n) (Nat.succ_pos m) (fun _ hr ne => (h hr ne).1)
  obtain ⟨x,mx,nx⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hu.ne') e1
  obtain ⟨y,my,ny⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hu.ne') e2
  have pos : 0 < u/(u.gcd v) := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hu)
  have one := consecutive_powers hn0 pos nx ny
  rw [one,pow_one] at nx ny
  let k := v/u.gcd v
  have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd hv (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_left _ hu)
  have em : m+1=(n+1)^k := by simpa only [←ny] using my
  have div : n^k ∣ (n+1)^k-1 := by
    rw [←em,Nat.add_sub_cancel]
    have d := Nat.ordCompl_dvd m q
    simpa only [mx,←nx] using d
  have k1 : k=1 := by by_contra! bad; exact UnitGap.no_power_divisor hn (by omega) div
  rw [k1,pow_one] at em
  omega
end UnitNeighbors

namespace UnitNeighbors
open OddRay

/-- In a double collision, either prime base must divide the product of
the two neighbors at each of its levels n at least three. -/
theorem divides_at_repeated_level (rank : type_of% @PriceTranscendence.valuation_minor) {p q a b i j : ℕ} {ε δ : ℝ}
    (hp : p.Prime) (hq : q.Prime) (ne : p≠q) (hb : 3 ≤ b) (hj : 0 < j) (diff : j ≠ b)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (er : (p:ℝ)^δ=((i:ℝ)+1)/i) (es : (q:ℝ)^δ=((j:ℝ)+1)/j) : q ∣ b*(b+1) := by
  by_cases qt : q=2
  · subst q
    by_cases d : 2 ∣ b
    · exact d.trans (dvd_mul_right _ _)
    · exact (show 2 ∣ b+1 by omega).trans (dvd_mul_left _ _)
  have odd : 2 < q := by have := hq.two_le;omega
  let α := Real.log p/Real.log q
  have irr : Irrational α := irrational_prime_slope hp hq ne
  have qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ) := ⟨p,by simpa [α] using prime_power_of_slope hp hq⟩
  have rn : ∃ z : ℚ, (((b:ℝ)+1)/b)^α=(z:ℝ) := ⟨((a:ℚ)+1)/a,by push_cast;exact level_image hp hq ep eq⟩
  have rm : ∃ z : ℚ, (((j:ℝ)+1)/j)^α=(z:ℝ) := ⟨((i:ℚ)+1)/i,by push_cast;exact level_image hp hq er es⟩
  by_contra miss
  exact diff (free_is_unique rank irr hq odd qr hb hj rn rm
    (fun d => miss (d.trans (dvd_mul_right _ _))) (fun d => miss (d.trans (dvd_mul_left _ _))))
end UnitNeighbors

namespace SmoothNeighbors

theorem odd_dvd_two_power_eq_one {w i : ℕ} (hw : Odd w) (h : w ∣ 2^i) : w = 1 := by
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  cases j with
  | zero => simpa using hj
  | succ j =>
    exfalso
    obtain ⟨t, ht⟩ := hw
    rw [pow_succ] at hj
    omega

theorem four_dvd_two_power {i : ℕ} (h : 2 < 2^i) : 4 ∣ 2^i := by
  cases i with
  | zero => norm_num at h
  | succ i =>
    cases i with
    | zero => norm_num at h
    | succ i => exact ⟨2^i, by rw [pow_succ,pow_succ]; ring⟩

theorem neighboring_even_powers {i j x : ℕ} (h₁ : x = 2^i) (h₂ : x+2 = 2^j) : x ≤ 2 := by
  by_contra! h
  obtain ⟨u,hu⟩ := four_dvd_two_power (h₁ ▸ h)
  have hy : 2 < x+2 := by omega
  obtain ⟨v,hv⟩ := four_dvd_two_power (h₂ ▸ hy)
  omega

theorem odd_power_difference (x k : ℕ) (hx : 0 < x) :
    ∃ r : ℕ, x^(2*k+1) = x + (x^2-1)*r := by
  have h : 1 ≤ x^2 := Nat.one_le_pow _ _ hx
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨x + x^2*r,?_⟩
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add, hr]
    have hs : x^2-1+1=x^2 := Nat.sub_add_cancel h
    nlinarith [congrArg (fun z : ℕ => x*z) hs]

/-- A nontrivial odd power of an odd base cannot be adjacent to a power of two. -/
theorem odd_neighbor {q k i : ℕ} (hq : 2 < q) (ho : Odd q)
    (h : q^(2*k+1) = 2^i+1 ∨ q^(2*k+1)+1 = 2^i) : q^(2*k+1) = q := by
  obtain ⟨r,hr⟩ := odd_power_difference q k (by omega)
  obtain ⟨m,hm⟩ := ho
  have hmpos : 0 < m := by omega
  have hid : q^2-1 = (2*m)*(2*m+2) := by
    have hp : 1 ≤ q^2 := Nat.one_le_pow _ _ (by omega)
    have hs := Nat.sub_add_cancel hp
    nlinarith
  rcases h with h | h
  · let w := 1+(2*m+2)*r
    have hf : (2*m)*w=2^i := by dsimp [w]; rw [hid] at hr; nlinarith
    have how : Odd w := ⟨(m+1)*r,by dsimp [w]; ring⟩
    have hw := odd_dvd_two_power_eq_one how (show w ∣ 2^i from ⟨2*m, by rw [← hf, Nat.mul_comm]⟩)
    dsimp [w] at hw
    have hzero : r=0 := by by_contra! hne; have : 0 < (2*m+2)*r := Nat.mul_pos (by omega) (by omega); omega
    simpa [hzero] using hr
  · let w := 1+(2*m)*r
    have hf : (2*m+2)*w=2^i := by dsimp [w]; rw [hid] at hr; nlinarith
    have how : Odd w := ⟨m*r,by dsimp [w]; ring⟩
    have hw := odd_dvd_two_power_eq_one how (show w ∣ 2^i from ⟨2*m+2, by rw [← hf, Nat.mul_comm]⟩)
    dsimp [w] at hw
    have hzero : r=0 := by by_contra! hne; have : 0 < (2*m)*r := Nat.mul_pos (by omega) (by omega); omega
    simpa [hzero] using hr

theorem square_neighbor {u i : ℕ} (hu : 1 < u) (ho : Odd u)
    (h : u^2 = 2^i+1 ∨ u^2+1 = 2^i) : u = 3 ∧ u^2 = 2^i+1 := by
  obtain ⟨t,ht⟩ := ho
  rcases h with h | h
  · have hf : (2*t)*(2*t+2) = 2^i := by nlinarith
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show 2*t ∣ 2^i from ⟨2*t+2,hf.symm⟩)
    obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show 2*t+2 ∣ 2^i from ⟨2*t,by rw [← hf,Nat.mul_comm]⟩)
    have hx := neighboring_even_powers hj hk
    exact ⟨by omega,h⟩
  · have h2 : 2 < 2^i := by nlinarith
    obtain ⟨v,hv⟩ := four_dvd_two_power h2
    have hz : u^2+1 = 4*(t^2+t)+2 := by rw [ht]; ring
    omega

theorem prime_power_neighbor {q j i : ℕ} (hq : q.Prime) (hqo : 2 < q)
    (hj : 0 < j) (h : q^j = 2^i+1 ∨ q^j+1 = 2^i) :
    q^j = q ∨ (q=3 ∧ q^j=9 ∧ 2^i=8) := by
  have ho := hq.odd_of_ne_two (by omega)
  rcases Nat.even_or_odd j with he | hodd
  · obtain ⟨k,hk⟩ := he
    have hk' : j=2*k := by omega
    have hkpos : 0 < k := by omega
    have hu : q^j = (q^k)^2 := by rw [hk',Nat.mul_comm 2 k,pow_mul]
    rw [hu] at h
    obtain ⟨hu3,hs⟩ := square_neighbor (Nat.one_lt_pow hkpos.ne' hq.one_lt) ho.pow h
    have hq3 : q ∣ 3 := hu3 ▸ dvd_pow_self q hkpos.ne'
    have heq : q=3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hq3).resolve_left hq.ne_one
    exact Or.inr ⟨heq,by rw [hu,hu3]; norm_num,by rw [hu3] at hs; omega⟩
  · obtain ⟨k,hk⟩ := hodd
    rw [hk] at h ⊢
    exact Or.inl (odd_neighbor hqo ho h)

end SmoothNeighbors


namespace SmoothNeighbors

theorem neighbors_factors {q x y : ℕ} (hq : q.Prime) (hqo : 2 < q)
    (hx : 1 < x) (hy : 1 < y) (hcop : x.Coprime y)
    (hodd : ¬ 2 ∣ x)
    (hxsm : ∀ r : ℕ, r.Prime → r ∣ x → r=2 ∨ r=q)
    (hysm : ∀ r : ℕ, r.Prime → r ∣ y → r=2 ∨ r=q) :
    ∃ j i : ℕ, 0 < j ∧ x=q^j ∧ y=2^i := by
  obtain ⟨r,hr,hrx⟩ := Nat.exists_prime_and_dvd hx.ne'
  have hrq : r=q := (hxsm r hr hrx).resolve_left (by rintro rfl; exact hodd hrx)
  have hqx : q ∣ x := hrq ▸ hrx
  have hnqy : ¬ q ∣ y := fun h => hq.ne_one (Nat.eq_one_of_dvd_coprimes hcop hqx h)
  have ex := Nat.eq_prime_pow_of_unique_prime_dvd (ne_of_gt (by omega : 0<x))
    (p:=q) (fun {r} hr hd => (hxsm r hr hd).resolve_left (by rintro rfl; exact hodd hd))
  have ey := Nat.eq_prime_pow_of_unique_prime_dvd (ne_of_gt (by omega : 0<y))
    (p:=2) (fun {r} hr hd => (hysm r hr hd).resolve_right (by rintro rfl; exact hnqy hd))
  refine ⟨_,_,?_,ex,ey⟩
  by_contra! h
  have hz : x.primeFactorsList.length=0 := by omega
  simp [hz] at ex
  omega

theorem smooth_pair {q a : ℕ} (hq : q.Prime) (hqo : 2 < q) (ha : 2 ≤ a)
    (hs : ∀ r : ℕ, r.Prime → r ∣ a*(a+1) → r=2 ∨ r=q) :
    (a=q ∧ ∃ i : ℕ, a+1=2^i) ∨ (a+1=q ∧ ∃ i : ℕ, a=2^i) ∨ (q=3 ∧ a=8) := by
  have h1 (r : ℕ) (hr : r.Prime) (hd : r ∣ a) := hs r hr (hd.trans (dvd_mul_right a (a+1)))
  have h2 (r : ℕ) (hr : r.Prime) (hd : r ∣ a+1) := hs r hr (hd.trans (dvd_mul_left (a+1) a))
  have hcop : a.Coprime (a+1) := by simp
  by_cases he : 2 ∣ a
  · have hodd : ¬ 2 ∣ a+1 := by omega
    obtain ⟨j,i,hj,hqj,h2i⟩ := neighbors_factors hq hqo (by omega) ha hcop.symm hodd h2 h1
    have hd : q^j=2^i+1 := by omega
    rcases prime_power_neighbor hq hqo hj (Or.inl hd) with h | ⟨rfl,h,_⟩
    · exact Or.inr (Or.inl ⟨by omega,_,h2i⟩)
    · exact Or.inr (Or.inr ⟨rfl,by omega⟩)
  · obtain ⟨j,i,hj,hqj,h2i⟩ := neighbors_factors hq hqo ha (by omega) hcop he h1 h2
    have hd : q^j+1=2^i := by omega
    rcases prime_power_neighbor hq hqo hj (Or.inr hd) with h | ⟨_,h,h'⟩
    · exact Or.inl ⟨by omega,_,h2i⟩
    · omega

theorem two_smooth_pairs {q a b : ℕ} (hq : q.Prime) (hqo : 2 < q)
    (hb : 2 ≤ b) (hba : b < a)
    (haS : ∀ r : ℕ, r.Prime → r ∣ a*(a+1) → r=2 ∨ r=q)
    (hbS : ∀ r : ℕ, r.Prime → r ∣ b*(b+1) → r=2 ∨ r=q) : q=3 ∧ a≤8 := by
  rcases smooth_pair hq hqo (by omega : 2≤a) haS with ⟨ha,i,hi⟩ | ⟨ha,i,hi⟩ | h
  · rcases smooth_pair hq hqo hb hbS with ⟨hb',j,hj⟩ | ⟨hb',j,hj⟩ | h
    · omega
    · have hgap : b+2=2^i := by omega
      have hble := neighboring_even_powers hj hgap
      omega
    · omega
  · rcases smooth_pair hq hqo hb hbS with ⟨hb',j,hj⟩ | ⟨hb',j,hj⟩ | h <;> omega
  · omega

end SmoothNeighbors



namespace UnitNeighbors
open OddRay

theorem other_flag (rank : type_of% @PriceTranscendence.valuation_minor) {p q a b i j : ℕ} {ε δ : ℝ}
    (hp : p.Prime) (hq : q.Prime) (pq : p < q) (ha : 0 < a) (hb : 2 ≤ b) (hi : 0 < i) (hj : 2 ≤ j)
    (he : 0 < ε) (hd : 0 < δ) (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (er : (p:ℝ)^δ=((i:ℝ)+1)/i) (es : (q:ℝ)^δ=((j:ℝ)+1)/j)
    (lt : b < j) (den : q ∣ b ↔ q ∣ j) : False := by
  let α := Real.log p/Real.log q
  have irr : Irrational α := irrational_prime_slope hp hq pq.ne
  have qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ) := ⟨p,by simpa [α] using prime_power_of_slope hp hq⟩
  have rn : ∃ z : ℚ, (((b:ℝ)+1)/b)^α=(z:ℝ) := ⟨((a:ℚ)+1)/a,by push_cast;exact level_image hp hq ep eq⟩
  have rm : ∃ z : ℚ, (((j:ℝ)+1)/j)^α=(z:ℝ) := ⟨((i:ℚ)+1)/i,by push_cast;exact level_image hp hq er es⟩
  have qt := hp.two_le.trans_lt pq
  have cop {n : ℕ} (d : q ∣ n+1) : ¬q ∣ n := fun e => hq.not_dvd_one ((Nat.dvd_add_iff_right e).mpr d)
  have num : q ∣ b+1 ↔ q ∣ j+1 := by
    constructor
    · intro d
      by_contra nd
      exact no_free_and_numerator rank irr hq qt qr hj (by omega) rm rn (fun e => cop d (den.mpr e)) nd d
    · intro d
      by_contra nd
      exact no_free_and_numerator rank irr hq qt qr hb (by omega) rn rm (fun e => cop d (den.mp e)) nd d
  exact same_flags_impossible rank hp hq pq ha (by omega) hi (by omega) he hd ep eq er es lt
    (parity_of_numerators rank irr hq qt qr (by omega) (by omega) rn rm num) den (fun _ => num)

theorem supports_at_one (rank : type_of% @PriceTranscendence.valuation_minor) {q : ℕ} (hq : q.Prime) (qt : 2 < q) {α : ℝ} (irr : Irrational α)
    (qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ)) (two : ∃ z : ℚ, (2:ℝ)^α=(z:ℝ)) {n : ℕ} (hn : 0 < n)
    (rn : ∃ z : ℚ, (((n:ℝ)+1)/n)^α=(z:ℝ)) (r : ℕ) (hr : r.Prime) (div : r ∣ n*(n+1)) :
    r=2 ∨ r=q := by
  by_contra! ne
  have d := rank α q 2 r 2 (((n:ℚ)+1)/n) irr hq Nat.prime_two hr qt.ne ne.2
    (by norm_num) (div_pos (by positivity) (by exact_mod_cast hn)) qr (by simpa using two) (by push_cast; exact rn)
  let : Fact r.Prime := ⟨hr⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have v2 : padicValRat r (2:ℚ)=0 := by
    change padicValRat r ((2:ℕ):ℚ)=0
    rw [padicValRat.of_nat, padicValNat_primes ne.1]; rfl
  rw [show (2:ℚ)=((2:ℕ):ℚ) from rfl,padicValRat.self Nat.prime_two.one_lt,one_mul] at d
  simp only [Nat.cast_ofNat,v2,mul_zero] at d
  have h := coordinate r hr hn
  rw [d,Int.cast_zero] at h
  have same : (n+1).factorization r=n.factorization r := by exact_mod_cast (sub_eq_zero.mp h.symm)
  rcases hr.dvd_mul.mp div with a|b
  · have no : ¬r ∣ n+1 := fun h => hr.not_dvd_one ((Nat.dvd_add_iff_right a).mpr h)
    rw [Nat.factorization_eq_zero_of_not_dvd no] at same
    have := hr.factorization_pos_of_dvd hn.ne' a
    omega
  · have no : ¬r ∣ n := fun h => hr.not_dvd_one ((Nat.dvd_add_iff_right h).mpr b)
    rw [Nat.factorization_eq_zero_of_not_dvd no] at same
    exact (hr.factorization_pos_of_dvd (Nat.succ_ne_zero n) b).ne' same
end UnitNeighbors
open OddRay
/-- Necessary arithmetic tests on each candidate. -/
theorem candidate_tests (small : type_of% @PriceCertificate.twoThree) {p q a b : ℕ} {ε : ℝ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (ha : 0 < a) (hb : 0 < b) (he : 0 < ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) :
    let A := 2*a+1
    let B := 2*b+1
    let g := A.gcd B
    let u := A/g
    let v := B/g
    let h := u^2-v^2
    let L := 3*u*B^2
    let T := 3*u*(B^2-1)
    (p = 2 → q = 3 → 10^100 < v) ∧ q < p^(2*u) ∧ g < p^(3*u) ∧
      p^(u*L+h) ≤ q^(v*L) ∧ q^(v*T) < p^(u*T+h) := by
  obtain ⟨hab,hpow,hodd⟩ := necessary_power_window hp.pos hpq ha hb he ep eq
  let A := 2*a+1
  let B := 2*b+1
  let g := A.gcd B
  let u := A/g
  let v := B/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by dsimp [A]; omega)
  have ea : A = g*u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)).symm
  have eb : B = g*v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)).symm
  have hv : 0 < v := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at eb
    dsimp [B] at eb; omega
  have vu : v < u := by
    apply Nat.lt_of_mul_lt_mul_left (a := g)
    rw [←ea,←eb]; dsimp [A,B]; omega
  have ray : (2*a+1)*v = (2*b+1)*u := by
    change A*v=B*u
    rw [ea,eb]; ring
  have vd : v ≤ B := Nat.div_le_self _ _
  have large : p=2 → q=3 → 10^100 < v := by
    rintro rfl rfl
    by_contra! lim
    exact small a b u v hb hab (hv.trans vu) hv vd lim ray ε ep eq
  obtain ⟨qp,gs⟩ := finite_ray hp.pos hq.pos hb hg hv ea eb hodd hpow
  have logs := log_ratio_of_ties (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
    (by exact_mod_cast hq.pos) (by exact_mod_cast ha) (by exact_mod_cast hb) ep eq
  obtain ⟨window₁,window₂⟩ := integer_window hp.one_lt hq.pos hb hab
    (hv.trans vu) hv vu.le ray logs
  exact ⟨large,qp,gs,window₁,window₂⟩

theorem no_strict_cut {p q a b : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) :
    ¬∃ r s : ℕ, (p^r < q^s ∧ (b+1)^s*a^r < (a+1)^r*b^s) ∨
      (q^s < p^r ∧ (a+1)^r*b^s < (b+1)^s*a^r) := by
  rintro ⟨r,s,h|h⟩
  · exact ((transported_order hp.pos hq.pos ha hb he ep eq r s).1.mp h.1).not_gt h.2
  · exact ((transported_order hp.pos hq.pos ha hb he ep eq r s).2.mp h.1).not_gt h.2


end OMA.R_oeis_a000705_R4


namespace OMA.R_oeis_a000705_R4.Dual
/-- The common scale of consecutive reduced numerator and denominator divides p. -/
theorem scale_factor {a k p i X Y : ℕ} (ha : 0<a) (hp : p.Prime)
    (pair : (X=(a+1)^k ∧ Y=p*a^k) ∨ (Y=(a+1)^k ∧ X=p*a^k))
    (hi : 0 < i) (eq : X*i=Y*(i+1)) :
    ∃ d : ℕ, (d=1 ∨ d=p) ∧ X=Y+d ∧ d ∣ (a+1)^k := by
  have yp : 0<Y := by
    rcases pair with h|h
    · rw [h.2];exact Nat.mul_pos hp.pos (pow_pos ha _)
    · rw [h.1];positivity
  have lt : Y<X := by
    by_contra! le
    have := Nat.mul_le_mul_right i le
    nlinarith
  let d := X-Y
  have xd : X=Y+d := by dsimp [d];omega
  have yd : Y=d*i := by nlinarith only [eq,congrArg (fun t:ℕ => t*i) xd]
  have dY : d ∣ Y := ⟨i,yd⟩
  have dX : d ∣ X := by rw [xd];exact dvd_add dY dvd_rfl
  have ⟨up,down⟩ : d ∣ (a+1)^k ∧ d ∣ p*a^k := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨dX,dY⟩
    · exact ⟨dY,dX⟩
  have cp : ((a+1)^k).Coprime (a^k) := ((Nat.coprime_self_add_left.mpr (Nat.coprime_one_left a)).pow_left _).pow_right _
  have dp : d ∣ p := (cp.coprime_dvd_left up).dvd_of_dvd_mul_right down
  exact ⟨d,(Nat.dvd_prime hp).mp dp,xd,up⟩

theorem linear_binomial (a k : ℕ) : ∃ t : ℕ, (a+1)^k = 1+k*a+t*a^2 := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨t,e⟩ := ih
    exact ⟨k+t*(a+1),by rw [pow_succ,e];ring⟩

theorem mersenne_base {p q a k : ℕ} (win : p^(2*a+1)<q^3) (hk : 0<k)
    (qform : q+1=2^k) (ak : a=k) : p<3 := by
  subst a
  by_contra! large
  have low := Nat.pow_le_pow_left (show 8 ≤ p^2 by nlinarith) k
  have upper := Nat.pow_lt_pow_left (show q<2^k by omega) (by decide : 3≠0)
  rw [←pow_mul] at low upper
  have e : (8:ℕ)^k=2^(k*3) := by rw [mul_comm, pow_mul];rfl
  rw [e] at low
  exact (lt_of_lt_of_le (win.trans upper) (low.trans (Nat.pow_le_pow_right (by omega) (by omega)))).false

end OMA.R_oeis_a000705_R4.Dual


namespace OMA.R_oeis_a000705_R4.Dual
open FreshPrimes

theorem smaller_minus {x k h : ℕ} (hx : 1<x) (hh : 0<h) (hk : h<k)
    (inc : ∀ r : ℕ, r.Prime → r ∣ x^k+1 → r ∣ x^h-1) :
    x=2 ∧ k=3 ∧ h=2 := by
  have obstruction (ord : ∃ r : ℕ, r.Prime ∧ orderOf (x : ZMod r)=2*k) : False := by
    obtain ⟨r,hr,eo⟩ := ord
    let : Fact r.Prime := ⟨hr⟩
    have e := pow_orderOf_eq_one (x:ZMod r)
    rw [eo] at e
    have sq : ((x:ZMod r)^k)^2=1 := by rw [←pow_mul,mul_comm k];exact e
    have neg : (x:ZMod r)^k = -1 := (sq_eq_one_iff.mp sq).resolve_left (by
      intro eq
      have d := orderOf_dvd_of_pow_eq_one eq
      rw [eo] at d
      have := Nat.le_of_dvd (hh.trans hk) d
      omega)
    have dv : r ∣ x^k+1 := by
      rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one,neg,neg_add_cancel]
    have hit := inc r hr dv
    rw [←ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)),Nat.cast_one,Nat.cast_pow,sub_eq_zero] at hit
    have d := orderOf_dvd_of_pow_eq_one hit
    rw [eo] at d
    have := Nat.le_of_dvd hh d
    omega
  by_cases x3 : 3≤x
  · exact (obstruction (power_primitive_prime x3 (by omega))).elim
  have : x=2 := by omega
  subst x
  by_cases big : 7≤2*k
  · exact (obstruction (large_order (by decide) big)).elim
  have check : ∀ k ∈ Finset.Icc 2 3, ∀ h ∈ Finset.Icc 1 (k-1),
      (k=3 ∧ h=2) ∨ ∃ r ∈ Finset.range 18, Nat.Prime r ∧ r ∣ 2^k+1 ∧ ¬ r ∣ 2^h-1 := by decide
  rcases check k (by simp;omega) h (by simp;omega) with good|⟨r,-,hr,d,no⟩
  · exact ⟨rfl,good⟩
  · exact (no (inc r hr d)).elim

theorem smaller_plus {x k h : ℕ} (hx : 1<x) (hh : 0<h) (hk : h<k)
    (inc : ∀ r : ℕ, r.Prime → r ∣ x^k-1 → r ∣ x^h+1) :
    k=2*h ∨ (x=2 ∧ k=6 ∧ h=3) := by
  have double (ord : ∃ r : ℕ, r.Prime ∧ orderOf (x : ZMod r)=k) : k=2*h := by
    obtain ⟨r,hr,eo⟩ := ord
    have e := pow_orderOf_eq_one (x:ZMod r)
    rw [eo] at e
    have dv : r ∣ x^k-1 := by
      rw [←ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)),Nat.cast_pow,Nat.cast_one,e,sub_self]
    have hit := inc r hr dv
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one,←eq_neg_iff_add_eq_zero] at hit
    have e2 : (x:ZMod r)^(2*h)=1 := by rw [mul_comm,pow_mul,hit];ring
    have d := orderOf_dvd_of_pow_eq_one e2
    rw [eo] at d
    obtain ⟨v,ev⟩ := d
    by_cases small : v≤1
    · interval_cases v <;> simp_all <;> omega
    · have := Nat.mul_le_mul_left k (show 2≤v by omega)
      omega
  by_cases k2 : k=2
  · left;omega
  by_cases x3 : 3≤x
  · exact Or.inl (double (power_primitive_prime x3 (by omega)))
  have : x=2 := by omega
  subst x
  by_cases big : 7≤k
  · exact Or.inl (double (large_order (by decide) big))
  have check : ∀ k ∈ Finset.Icc 3 6, ∀ h ∈ Finset.Icc 1 (k-1),
      k=2*h ∨ ∃ r ∈ Finset.range 64, Nat.Prime r ∧ r ∣ 2^k-1 ∧ ¬ r ∣ 2^h+1 := by decide
  rcases check k (by simp;omega) h (by simp;omega) with good|⟨r,-,hr,d,no⟩
  · exact Or.inl good
  · exact (no (inc r hr d)).elim

end OMA.R_oeis_a000705_R4.Dual


namespace OMA.R_oeis_a000705_R4.Dual
open UnitNeighbors

private theorem unstrip {q n : ℕ} (no : ¬q ∣ n) : ordCompl[q] n=n := by
  simp [Nat.factorization_eq_zero_of_not_dvd no]

private theorem strip_bound {q n : ℕ} (hq : q.Prime) (hn : 0 < n) (d : q ∣ n) :
    q * ordCompl[q] n ≤ n := by
  have h := Nat.le_of_dvd (Nat.ordProj_pos n q) (Nat.dvd_ordProj_of_dvd hn.ne' hq d)
  simpa only [Nat.ordProj_mul_ordCompl_eq_self] using Nat.mul_le_mul_right (ordCompl[q] n) h

private theorem support_iff {q x y u v : ℕ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (dx : q ∣ x) (dy : q ∣ y)
    (eq : ∀ r : ℕ, r.Prime → r≠q → u*y.factorization r=v*x.factorization r)
    (r : ℕ) (hr : r.Prime) : r ∣ x ↔ r ∣ y := by
  by_cases same : r=q
  · subst r;exact iff_of_true dx dy
  have ev := eq r hr same
  rw [hr.dvd_iff_one_le_factorization hx.ne',hr.dvd_iff_one_le_factorization hy.ne']
  constructor <;> intro pos
  · by_contra! zero
    have : y.factorization r=0 := by omega
    rw [this,mul_zero] at ev
    exact (Nat.mul_pos hv pos).ne' ev.symm
  · by_contra! zero
    have : x.factorization r=0 := by omega
    rw [this,mul_zero] at ev
    exact (Nat.mul_pos hu pos).ne' ev

/-- q divides n and m+1. Removing q leaves a reversal of the two
coordinate valuation vectors. Primitive prime divisors classify both orders. -/
theorem cross_neighbors (rank : type_of% @PriceTranscendence.valuation_minor) {α : ℝ} (irr : Irrational α) {q : ℕ} (hq : q.Prime)
    (qt : 2 < q) (qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ)) {n m : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) (dn : q ∣ n) (dm : q ∣ m+1)
    (rn : ∃ z : ℚ, (((n:ℝ)+1)/n)^α=(z:ℝ)) (rm : ∃ z : ℚ, (((m:ℝ)+1)/m)^α=(z:ℝ)) :
    (n=3 ∧ m=8) ∨ m=2 := by
  let u := n.factorization 2+(n+1).factorization 2
  let v := m.factorization 2+(m+1).factorization 2
  have n0 : 0 < n := by omega
  have m0 : 0 < m := by omega
  have hu : 0 < u := (two_weight n0).1
  have hv : 0 < v := (two_weight m0).1
  have nx : ¬q ∣ n+1 := fun d => hq.not_dvd_one ((Nat.dvd_add_iff_right dn).mpr d)
  have mx : ¬q ∣ m := fun d => hq.not_dvd_one ((Nat.dvd_add_iff_right d).mpr dm)
  have bound := strip_bound hq (Nat.succ_pos m) dm
  have three : 3*ordCompl[q] (m+1) ≤ m+1 := (Nat.mul_le_mul_right _ (show 3 ≤ q by omega)).trans bound
  have lt : ordCompl[q] (m+1) < m := by omega
  have par : ¬((2 ∣ n) ↔ (2 ∣ m)) := by
    intro par
    have same := fun {r} (hr : Nat.Prime r) (ne : r≠q) => exponents_outside rank irr hq qt qr n0 m0 rn rm par hr ne
    have e1 : (ordCompl[q] (m+1))^u=(n+1)^v := by
      simpa only [unstrip nx] using stripped_power (Nat.succ_pos n) (Nat.succ_pos m) (fun _ hr ne => (same hr ne).1)
    have e2 : m^u=(ordCompl[q] n)^v := by
      simpa only [unstrip mx] using stripped_power n0 m0 (fun _ hr ne => (same hr ne).2)
    have sl := Nat.pow_lt_pow_left lt hu.ne'
    have sr := Nat.pow_lt_pow_left (Nat.lt_succ_of_le (Nat.ordCompl_le n q)) hv.ne'
    rw [e1,e2] at sl
    exact sl.asymm sr
  have opposite := fun {r} (hr : Nat.Prime r) (ne : r≠q) => opposite_exponents rank irr hq qt qr n0 m0 rn rm par hr ne
  have free : m^u=(n+1)^v := by
    simpa only [unstrip nx,unstrip mx] using stripped_power (Nat.succ_pos n) m0 (fun _ hr ne => (opposite hr ne).2)
  have stripped : (ordCompl[q] (m+1))^u=(ordCompl[q] n)^v :=
    stripped_power n0 (Nat.succ_pos m) (fun _ hr ne => (opposite hr ne).1)
  have rad := support_iff n0 (Nat.succ_pos m) hu hv dn dm (fun _ hr ne => (opposite hr ne).1)
  rcases lt_trichotomy (n+1) m with l|e|g
  · obtain ⟨x,h,k,hx,hh,hk,en,em⟩ := common_powers (x:=n+1) (Nat.succ_pos n) l hu hv free
    have c := smaller_minus hx hh hk (fun r hr d => by
      rw [←em] at d; have := (rad r hr).mpr d; simpa only [←en,Nat.add_sub_cancel] using this)
    obtain ⟨rfl,rfl,rfl⟩ := c
    norm_num at en em
    exact Or.inl ⟨by omega,em⟩
  · have d : q ∣ 2 := (Nat.dvd_add_iff_right dn).mpr (show q ∣ n+2 by simpa [←e,Nat.add_assoc] using dm)
    exact ((Nat.le_of_dvd (by decide) d).not_gt qt).elim
  · obtain ⟨x,h,k,hx,hh,hk,em,en⟩ := common_powers m0 g hv hu free.symm
    have c := smaller_plus hx hh hk (fun r hr d => by
      rw [←en,Nat.add_sub_cancel] at d;simpa only [←em] using (rad r hr).mp d)
    have kh : k=2*h := by rcases c with c|⟨_,c1,c2⟩ <;> omega
    have n2 : n+1=m^2 := by rw [en,em,kh,mul_comm 2,pow_mul]
    have uv : u=2*v := by
      apply Nat.pow_right_injective (a:=m) (by omega)
      change m^u=m^(2*v)
      rw [free,n2,pow_mul]
    have st : ordCompl[q] n=(ordCompl[q] (m+1))^2 := by
      apply Nat.pow_left_injective hv.ne'
      change (ordCompl[q] n)^v=((ordCompl[q] (m+1))^2)^v
      rw [←pow_mul,←uv,stripped]
    have m1 : m-1+1=m := by omega
    have ne : ¬q ∣ m-1 := by
      intro d
      have d2 : q ∣ 2 := (Nat.dvd_add_iff_right d).mpr (by simpa only [show m-1+2=m+1 by omega] using dm)
      exact (Nat.le_of_dvd (by decide) d2).not_gt qt
    have fac : n=(m-1)*(m+1) := by nlinarith only [n2,congrArg (fun z:ℕ => z*(m+1)) m1]
    rw [fac,Nat.ordCompl_mul,unstrip ne,pow_two] at st
    have mz := Nat.ordCompl_pos q (Nat.succ_ne_zero m)
    have eq := Nat.eq_of_mul_eq_mul_right mz st
    rw [←eq] at three
    exact Or.inr (by omega)

end OMA.R_oeis_a000705_R4.Dual


namespace OMA.R_oeis_a000705_R4.Dual

private theorem int_binomial (x : ℤ) (k : ℕ) :
    ∃ t : ℤ, (x+1)^k=1+(k:ℤ)*x+t*x^2 := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨t,e⟩ := ih
    exact ⟨k+t*(x+1),by rw [pow_succ,e];push_cast;ring⟩

private theorem no_three {p a : ℕ} {ε : ℝ} (hp : p.Prime) (pq : p<3) (ha : 0<a)
    (he : 0<ε) (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (3:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  have : p=2 := by have := hp.two_le;omega
  subst p
  obtain ⟨bound,_,up⟩ := necessary_power_window (b:=1) Nat.prime_two.pos pq ha (by decide) he ep (by simpa using eq)
  have a2 : 2≤a := by omega
  exact (by decide : ¬ 2^5 < 3^3) ((Nat.pow_le_pow_right (by decide) (show 5≤2*a+1 by omega)).trans_lt up)

private theorem eq_base_of_cancel {p a k : ℕ} (hp : p.Prime) (ha : 1<a)
    (hk : 0<k) (dv : p∣(a+1)^k) (e : (a+1)^k=p*a^k+p) : p=a+1 := by
  have bound := Nat.le_of_dvd (Nat.succ_pos _) (hp.dvd_of_dvd_pow dv)
  have m := congrArg (fun z:ℕ => (z:ZMod a)) e
  push_cast at m
  simp [ZMod.natCast_self,zero_pow hk.ne'] at m
  have d : a ∣ p-1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hp.one_le,Nat.cast_one,←m,sub_self]
  have := Nat.le_of_dvd (show 0<p-1 by have := hp.two_le;omega) d
  omega

private theorem no_cancel_forces_level {p a k : ℕ} (ha : 1<a)
    (hk : k.Prime) (e : (a+1)^k=p*a^k+1) : a=k := by
  obtain ⟨t,bin⟩ := linear_binomial a k
  obtain ⟨s,sk⟩ : ∃ s : ℕ, k=s+2 := ⟨k-2,by have := hk.two_le;omega⟩
  have h : k*a+t*a^2=p*a^s*a^2 := by
    have z : a^k=a^s*a^2 := by rw [sk,pow_add]
    rw [z] at e
    nlinarith only [e,bin]
  have e' : k+t*a=p*a^s*a := Nat.eq_of_mul_eq_mul_right (by omega : 0<a) (by nlinarith only [h])
  have all : a∣k+t*a := e' ▸ dvd_mul_left a (p*a^s)
  have d : a∣k := (Nat.dvd_add_iff_left (dvd_mul_left a t)).mpr all
  exact ((Nat.dvd_prime hk).mp d).resolve_left (by omega)

private theorem mersenne_cancel {p a k : ℕ} (hp : p.Prime) (ha : 1<a)
    (hk : k.Prime) (odd : Odd k) (big : 3≤k) (pa : p=a+1)
    (e : (a+1)^k=p*a^k+p) : p=k := by
  obtain ⟨t,bin⟩ := int_binomial (-(p:ℤ)) k
  have z : -(p:ℤ)+1=-(a:ℤ) := by exact_mod_cast (show -(p:ℤ)+1=-(a:ℤ) by omega)
  rw [z,odd.neg_pow] at bin
  have prod : (p:ℤ)^k=(p:ℤ)*(a:ℤ)^k+p := by exact_mod_cast (pa ▸ e : p^k=p*a^k+p)
  obtain ⟨s,sk⟩ : ∃ s : ℕ, k=s+3 := ⟨k-3,by omega⟩
  have pe : (p:ℤ)^k=(p:ℤ)^s*p^3 := by rw [sk,pow_add]
  have hpz : (p:ℤ)≠0 := by exact_mod_cast hp.ne_zero
  have div1 : (p:ℤ)^(s+2)=(a:ℤ)^k+1 := by
    apply (mul_left_cancel₀ hpz)
    rw [pow_add];nlinarith only [prod,pe]
  have div2 : (k:ℤ)=p*((p:ℤ)^s+t) := by
    apply (mul_left_cancel₀ hpz)
    rw [pow_add] at div1
    nlinarith only [bin,div1]
  have d : (p:ℤ)∣(k:ℤ) := ⟨_,div2⟩
  exact (Nat.prime_dvd_prime_iff_eq hp hk).mp (by exact_mod_cast d)

theorem mersenne_no_pair {p q a k i : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime) (pq : p<q)
    (ha : 0<a) (hi : 0 < i) (he : 0<ε) (ep : (p:ℝ)^ε=((a:ℝ)+1)/a)
    (eq : (q:ℝ)^ε=((1:ℝ)+1)/1) (qf : q+1=2^k)
    (cross : (a+1)^k*i=(p*a^k)*(i+1)) : False := by
  obtain ⟨am,lo,win⟩ := necessary_power_window (b:=1) hp.pos pq ha (by decide) he ep (by simpa using eq)
  have kq : k.Prime := Nat.Prime.of_mersenne (by simpa [mersenne,←qf] using hq)
  by_cases kt : k=2
  · subst k; norm_num at qf
    have : q=3 := by omega
    subst q;exact no_three hp pq ha he ep eq
  have ko := kq.odd_of_ne_two kt
  have kb : 3≤k := by have := kq.two_le;omega
  obtain ⟨d,hd,ex,dv⟩ := scale_factor ha hp (Or.inl ⟨rfl,rfl⟩) hi cross
  rcases hd with hd|hd
  · subst d
    have ak := no_cancel_forces_level am kq ex
    have pl := mersenne_base win kq.pos qf ak
    have p2 : p=2 := by have := hp.two_le;omega
    have da : 2∣a+1 := by obtain ⟨s,ks⟩ := ko;omega
    have du : 2∣(a+1)^k := da.trans (dvd_pow_self _ kq.ne_zero)
    rw [ex,p2] at du
    omega
  · subst d
    have pa := eq_base_of_cancel hp am kq.pos dv ex
    have pk := mersenne_cancel hp am kq ko kb pa ex
    by_cases large : 4≤p
    · have one := Nat.pow_le_pow_left large (2*a+1)
      have lower : 2^(3*k) ≤ 4^(2*a+1) := by
        rw [show (4:ℕ)=2^2 by decide,←pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have up := Nat.pow_lt_pow_left (show q<2^k by omega) (by decide : 3≠0)
      rw [←pow_mul,mul_comm k] at up
      exact (lt_of_le_of_lt (lower.trans one) (win.trans up)).false
    · have p3 : p=3 := by omega
      have a2 : a=2 := by omega
      have k3 : k=3 := by omega
      rw [k3] at qf;norm_num at qf
      have q7 : q=7 := by omega
      rw [p3,a2] at ep; rw [q7] at eq
      exact no_strict_cut (by decide : Nat.Prime 3) (by decide : Nat.Prime 7)
        (b:=1) (a:=2) (by decide) (by decide) he (by simpa using ep) (by simpa using eq) ⟨7,4,Or.inl (by decide)⟩
end OMA.R_oeis_a000705_R4.Dual

namespace OMA.R_oeis_a000705_R4.Dual

private theorem small_one {p q a : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (pb : p ≤ 4) (qb : q ≤ 27) (ab : a ≤ 3) (am : 1 < a) (he : 0 < ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  have test : ∀ p ∈ Finset.Icc 2 4, ∀ q ∈ Finset.Icc 3 27, ∀ a ∈ Finset.Icc 2 3,
      Nat.Prime p → Nat.Prime q → p < q → ∃ r ∈ Finset.range 14, ∃ s ∈ Finset.range 10,
      (p^r < q^s ∧ 2^s*a^r < (a+1)^r) ∨ (q^s < p^r ∧ (a+1)^r < 2^s*a^r) := by decide
  obtain ⟨r,_,s,_,cut⟩ := test p (Finset.mem_Icc.mpr ⟨hp.two_le,pb⟩)
    q (Finset.mem_Icc.mpr ⟨hp.two_le.trans_lt pq,qb⟩) a (Finset.mem_Icc.mpr ⟨am,ab⟩) hp hq pq
  apply no_strict_cut (b:=1) hp hq (by omega) (by decide) he ep (by simpa using eq)
  exact ⟨r,s,by simpa using cut⟩

theorem fermat_no_pair {p q a k i : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (ha : 0 < a) (hi : 0 < i) (he : 0 < ε) (ep : (p:ℝ)^ε=((a:ℝ)+1)/a)
    (eq : (q:ℝ)^ε=((1:ℝ)+1)/1) (qf : q=2^k+1)
    (cross : (p*a^k)*i=(a+1)^k*(i+1)) : False := by
  obtain ⟨am,lo,win⟩ := necessary_power_window (b:=1) hp.pos pq ha (by decide) he ep (by simpa using eq)
  simp only [pow_one] at lo
  have q3 : q≠3 := by
    rintro rfl
    have p2 : p=2 := by have := hp.two_le;omega
    subst p
    exact (by decide : ¬2^5 < 3^3) ((Nat.pow_le_pow_right (by decide) (show 5 ≤ 2*a+1 by omega)).trans_lt win)
  have kb : 2 ≤ k := by
    by_contra! small
    interval_cases k <;> norm_num at qf <;> have := hp.two_le <;> omega
  have ke : Even k := by
    by_contra no
    have odd : Odd k := Nat.not_even_iff_odd.mp no
    have dv : 3 ∣ q := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [qf,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,show (2:ZMod 3) = -1 by decide,odd.neg_one_pow,neg_add_cancel]
    exact q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp dv).symm
  obtain ⟨d,hd,ex,dv⟩ := scale_factor ha hp (Or.inr ⟨rfl,rfl⟩) hi cross
  have modA := congrArg (fun z:ℕ => (z:ZMod a)) ex
  push_cast at modA
  simp [zero_pow (show k≠0 by omega)] at modA
  rcases hd with hd|hd
  · subst d
    have ad : a ∣ 2 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      exact (by norm_num at modA ⊢; exact modA.symm)
    have a2 : a=2 := by have := Nat.le_of_dvd (by decide) ad;omega
    subst a
    have v := congrArg (fun z:ℕ => (z:ZMod 4)) ex
    push_cast at v
    have zz : (2:ZMod 4)^k=0 := by
      obtain ⟨s,es⟩ : ∃ s, k=2+s := ⟨k-2,by omega⟩
      rw [es,pow_add,show (2:ZMod 4)^2=0 by decide,zero_mul]
    have oo : (3:ZMod 4)^k=1 := by rw [show (3:ZMod 4)= -1 by decide,ke.neg_one_pow]
    rw [zz,oo,mul_zero] at v
    exact (by decide : ¬((0:ZMod 4)=1+1)) v
  · subst d
    have aDiv : a ∣ p+1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simpa [add_comm] using modA.symm
    have pDiv : p ∣ a+1 := hp.dvd_of_dvd_pow dv
    have ap := Nat.le_of_dvd (Nat.succ_pos _) aDiv
    have pa := Nat.le_of_dvd (Nat.succ_pos _) pDiv
    have limits : a ≤ 3 := by
      rcases (show p=a-1 ∨ p=a ∨ p=a+1 by omega) with h|h|h
      · have two : p ∣ 2 := (Nat.dvd_add_iff_right (dvd_refl p)).mpr (by simpa only [show p+2=a+1 by omega] using pDiv)
        have := Nat.le_of_dvd (by decide) two
        omega
      · subst p
        exact (hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl a)).mpr pDiv)).elim
      · have two : a ∣ 2 := (Nat.dvd_add_iff_right (dvd_refl a)).mpr (by simpa only [show a+2=p+1 by omega] using aDiv)
        have := Nat.le_of_dvd (by decide) two
        omega
    have p3 : p ≤ 3 := by
      have : p ≤ 4 := by omega
      by_contra! high
      have : p=4 := by omega
      subst p;norm_num at hp
    have qb : q ≤ 27 := lo.le.trans ((Nat.pow_le_pow_left p3 a).trans (Nat.pow_le_pow_right (by decide) limits))
    exact small_one hp hq pq (by omega) qb limits am he ep eq
end OMA.R_oeis_a000705_R4.Dual

namespace OMA.R_oeis_a000705_R4.UnitNeighbors

theorem two_power_levels {k : ℕ} (hk : 0 < k) (d : 2^k ∣ 3^k-1) :
    k=1 ∨ k=2 ∨ k=4 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have l := Nat.one_lt_pow hk.ne' (by decide : 1 < 3)
  have nonzero : 3^k-1 ≠ 0 := by omega
  have a := (padicValNat_dvd_iff_le nonzero).mp d
  have e := padicValNat.pow_two_sub_one (x:=3) (by decide) (by decide) (by omega : 2*k ≠ 0) (even_two_mul k)
  have prod : 3^(2*k)-1 = (3^k-1)*(3^k+1) := by
    rw [Nat.mul_comm 2 k,pow_mul]
    obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero k (by decide : (3:ℕ)≠0))
    rw [hz]
    simp only [Nat.succ_sub_one]
    change (z+1)^2-1=z*(z+1+1)
    rw [show (z+1)^2=z*(z+1+1)+1 by ring];simp
  have two : 2 ∣ 3^k+1 := by
    obtain ⟨c,eq⟩ := (show Odd (3:ℕ) by decide).pow (n:=k)
    omega
  have vv := one_le_padicValNat_of_dvd (Nat.succ_ne_zero (3^k)) two
  rw [prod,padicValNat.mul nonzero (Nat.succ_ne_zero (3^k)),
    padicValNat.mul (by decide : (2:ℕ)≠0) hk.ne',padicValNat_self] at e
  have val4 : padicValNat 2 4=2 := by
    rw [show (4:ℕ)=2^2 by decide,padicValNat.pow,padicValNat_self] <;> decide
  rw [show (3:ℕ)+1=4 by decide,val4] at e
  have v : k-2 ≤ padicValNat 2 k := by omega
  have size := Nat.le_of_dvd hk ((padicValNat_dvd_iff_le hk.ne').mpr v)
  have bound (n : ℕ) (hn : 5 ≤ n) : n < 2^(n-2) := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ z hz ih =>
      rw [show z+1-2=(z-2)+1 by omega,pow_succ]
      omega
  have small : k ≤ 4 := by by_contra! g;exact (bound k g).not_ge size
  interval_cases k <;> first | decide | norm_num at d

theorem fifth_prime_second_level {p a : ℕ} {ε : ℝ} (hp : p.Prime) (pq : p < 5)
    (ha : 0 < a) (he : 0 < ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (5:ℝ)^ε=((2:ℝ)+1)/2) : False := by
  obtain ⟨base,lo,up⟩ := necessary_power_window (p:=p) (q:=5) (b:=2) hp.pos pq ha (by decide) he ep (by simpa using eq)
  have pcase : p=2 ∨ p=3 := by have := hp.two_le; interval_cases p <;> norm_num at *
  rcases pcase with rfl|rfl
  · have amin : 5 ≤ a := by
      by_contra! tiny
      exact (by decide : ¬5^2 < 2^4) (lo.trans_le (Nat.pow_le_pow_right (by decide) (show a ≤ 4 by omega)))
    have amax : a ≤ 5 := by
      by_contra! big
      exact (by decide : ¬2^13 < 5^5) ((Nat.pow_le_pow_right (by decide) (show 13 ≤ 2*a+1 by omega)).trans_lt up)
    have h : a=5 := by omega
    subst a
    apply no_strict_cut Nat.prime_two (by decide : Nat.Prime 5) (by decide) (by decide) he ep eq
    exact ⟨9,4,Or.inl (by decide)⟩
  · have amax : a ≤ 3 := by
      by_contra! big
      exact (by decide : ¬3^9 < 5^5) ((Nat.pow_le_pow_right (by decide) (show 9 ≤ 2*a+1 by omega)).trans_lt up)
    have h : a=3 := by omega
    subst a
    apply no_strict_cut Nat.prime_three (by decide : Nat.Prime 5) (by decide) (by decide) he ep eq
    exact ⟨10,7,Or.inl (by decide)⟩


/-- A rational neighbor at level two can coexist with a distinct neighbor
only when q=5, assuming the larger prime exceeds three. -/
theorem free_two (rank : type_of% @PriceTranscendence.valuation_minor) {α : ℝ} (irr : Irrational α) {q : ℕ} (hq : q.Prime) (qt : 3 < q)
    (qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ)) {n m : ℕ} (h2 : n=2) (hm : 0 < m) (ne : m≠n)
    (rn : ∃ z : ℚ, (((n:ℝ)+1)/n)^α=(z:ℝ)) (rm : ∃ z : ℚ, (((m:ℝ)+1)/m)^α=(z:ℝ)) : q=5 := by
  have hn : 2 ≤ n := by omega
  have nd : ¬q ∣ n := fun d => (Nat.le_of_dvd (by omega) d).not_gt (by omega)
  have nn : ¬q ∣ n+1 := fun d => (Nat.le_of_dvd (by omega) d).not_gt (by omega)
  have odd : 2 < q := by omega
  by_cases md : q ∣ m+1
  · exact (no_free_and_numerator rank irr hq odd qr (by omega) hm rn rm nd nn md).elim
  have par := parity_of_numerators rank irr hq odd qr (by omega) hm rn rm ⟨fun e => (nn e).elim,fun e => (md e).elim⟩
  have h := fun {r} (hr : r.Prime) (ne : r ≠ q) => exponents_outside rank irr hq odd qr (by omega) hm rn rm par hr ne
  let u := n.factorization 2+(n+1).factorization 2
  let v := m.factorization 2+(m+1).factorization 2
  have hn0 : 0 < n := by omega
  have hu : 0 < u := (two_weight hn0).1
  have hv : 0 < v := (two_weight hm).1
  have unstrip {k : ℕ} (nk : ¬q ∣ k) : ordCompl[q] k = k := by
    simp [Nat.factorization_eq_zero_of_not_dvd nk]
  have e1 : (ordCompl[q] m)^u = n^v := by
    simpa only [unstrip nd] using stripped_power hn0 hm (fun _ hr ne => (h hr ne).2)
  have e2 : (m+1)^u=(n+1)^v := by
    simpa only [unstrip nn,unstrip md] using stripped_power (Nat.succ_pos n) (Nat.succ_pos m) (fun _ hr ne => (h hr ne).1)
  obtain ⟨x,mx,nx⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hu.ne') e1
  obtain ⟨y,my,ny⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hu.ne') e2
  have pos : 0 < u/(u.gcd v) := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hu)
  have one := consecutive_powers hn0 pos nx ny
  rw [one,pow_one] at nx ny
  let k := v/u.gcd v
  have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd hv (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_left _ hu)
  have em : m+1=(n+1)^k := by simpa only [←ny] using my
  have div : n^k ∣ (n+1)^k-1 := by
    rw [←em,Nat.add_sub_cancel]
    have d := Nat.ordCompl_dvd m q
    simpa only [mx,←nx] using d
  have e : ordCompl[q] m = n^k := by simpa only [←nx] using mx 
  subst n
  rcases two_power_levels hk div with h|h|h
  · rw [h] at em; norm_num at em;omega
  · rw [h] at em e
    norm_num at em e
    have m8 : m=8 := by omega
    subst m
    have d : q ∣ 8 := by by_contra no;rw [unstrip no] at e;omega
    have q2 := hq.dvd_of_dvd_pow (show q ∣ 2^3 from d)
    exact ((Nat.le_of_dvd (by decide) q2).not_gt odd).elim
  · rw [h] at em e
    norm_num at em e
    have m80 : m=80 := by omega
    subst m
    have d : q ∣ 80 := by by_contra no;rw [unstrip no] at e;omega
    have parts := hq.dvd_mul.mp (show q ∣ 2^4 * 5 from d)
    rcases parts with d|d
    · exact ((Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow d)).not_gt odd).elim
    · exact (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp d

/-- If the larger prime ever ties at level two, it has no second tie
with the same smaller prime. -/
theorem level_two_is_single (rank : type_of% @PriceTranscendence.valuation_minor) {p q a i j : ℕ} {ε δ : ℝ}
    (hp : p.Prime) (hq : q.Prime) (pq : p < q) (ha : 0 < a) (hj : 0 < j) (he : 0 < ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((2:ℝ)+1)/2)
    (er : (p:ℝ)^δ=((i:ℝ)+1)/i) (es : (q:ℝ)^δ=((j:ℝ)+1)/j) : j=2 := by
  by_contra ne
  have qt := hp.two_le.trans_lt pq
  by_cases small : q=3
  · exact first_pair_level_two hp hq pq ha he ep eq small
  have irr := OddRay.irrational_prime_slope hp hq pq.ne
  have qr : ∃ z : ℚ, (q:ℝ)^(Real.log p/Real.log q)=(z:ℝ) :=
    ⟨p,by simpa using prime_power_of_slope hp hq⟩
  have rn : ∃ z : ℚ, (((2:ℝ)+1)/2)^(Real.log p/Real.log q)=(z:ℝ) :=
    ⟨((a:ℚ)+1)/a,by push_cast;exact level_image hp hq ep eq⟩
  have rm : ∃ z : ℚ, (((j:ℝ)+1)/j)^(Real.log p/Real.log q)=(z:ℝ) :=
    ⟨((i:ℚ)+1)/i,by push_cast;exact level_image hp hq er es⟩
  have q5 := free_two rank irr hq (by omega) qr (n:=2) rfl hj ne rn rm
  subst q
  exact fifth_prime_second_level hp pq ha he ep eq

end OMA.R_oeis_a000705_R4.UnitNeighbors


namespace OMA.R_oeis_a000705_R4.Dual
open OMA.R_oeis_a000705_R4.UnitNeighbors OMA.R_oeis_a000705_R4.OddRay

/-- A tie at level one for q rules out every second tie for this prime pair. -/
theorem one_unique (rank : type_of% @PriceTranscendence.valuation_minor) {p q a i j : ℕ} {ε δ : ℝ}
    (hp : p.Prime) (hq : q.Prime) (pq : p < q) (ha : 0 < a) (hi : 0 < i) (hj : 0 < j) (he : 0 < ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((1:ℝ)+1)/1)
    (er : (p:ℝ)^δ=((i:ℝ)+1)/i) (es : (q:ℝ)^δ=((j:ℝ)+1)/j) : j=1 := by
  by_contra ne
  let α := Real.log p/Real.log q
  have irr : Irrational α := irrational_prime_slope hp hq pq.ne
  have qt : 2 < q := hp.two_le.trans_lt pq
  have qp : (q:ℝ)^α=p := prime_power_of_slope hp hq
  have two : (2:ℝ)^α=((a:ℝ)+1)/a := by
    have h := level_image (b:=1) hp hq ep (by simpa using eq)
    norm_num at h
    exact h
  have lev : (((j:ℝ)+1)/j)^α=((i:ℝ)+1)/i := level_image hp hq er es
  have both := supports_at_one rank hq qt irr (α:=α)
    (show ∃ z : ℚ, (q:ℝ)^α=(z:ℝ) from ⟨p,by simpa using qp⟩)
    (show ∃ z : ℚ, (2:ℝ)^α=(z:ℝ) from ⟨((a:ℚ)+1)/a,by push_cast;exact two⟩)
    hj (show ∃ z : ℚ, (((j:ℝ)+1)/j)^α=(z:ℝ) from ⟨((i:ℚ)+1)/i,by push_cast;exact lev⟩)
  have tp (k : ℕ) : ((2:ℝ)^k)^α=(((a:ℝ)+1)/a)^k := by rw [←Real.rpow_pow_comm (by norm_num),two]
  have ar : (a:ℝ)≠0 := by positivity
  have ir : (i:ℝ)≠0 := by positivity
  have pr : (p:ℝ)≠0 := by exact_mod_cast hp.ne_zero
  rcases SmoothNeighbors.smooth_pair hq qt (by omega : 2≤j) both with ⟨eqj,k,qf⟩|⟨eqj,k,jf⟩|⟨q3,j8⟩
  · subst j
    have rr : (q:ℝ)+1=2^k := by exact_mod_cast qf
    rw [Real.div_rpow (by positivity) (by positivity),rr,tp,qp,div_pow] at lev
    field_simp [ar,ir,pr] at lev
    apply mersenne_no_pair hp hq pq ha hi he ep eq qf
    exact_mod_cast (show ((a:ℝ)+1)^k*i=((p:ℝ)*a^k)*(i+1) by linarith only [lev])
  · have rr : (j:ℝ)+1=q := by exact_mod_cast eqj
    have jr : (j:ℝ)=(2:ℝ)^k := by exact_mod_cast jf
    rw [Real.div_rpow (by positivity) (by positivity),rr,jr,qp,tp,div_pow] at lev
    field_simp [ar,ir,pr] at lev
    apply fermat_no_pair hp hq pq ha hi he ep eq (show q=2^k+1 by omega)
    exact_mod_cast (show ((p:ℝ)*a^k)*i=((a:ℝ)+1)^k*(i+1) by linarith only [lev])
  · subst q
    obtain ⟨ab,_,win⟩ := necessary_power_window (b:=1) hp.pos pq ha (by decide) he ep (by simpa using eq)
    have p2 : p=2 := by have := hp.two_le;omega
    rw [p2] at win
    exact (by decide : ¬2^5 < 3^3) ((Nat.pow_le_pow_right (by decide) (show 5≤2*a+1 by omega)).trans_lt win)

private theorem third_level {p a : ℕ} {ε : ℝ} (hp : p.Prime) (pq : p < 3)
    (ha : 0<a) (he : 0<ε) (ep : (p:ℝ)^ε=((a:ℝ)+1)/a)
    (eq : (3:ℝ)^ε=((3:ℝ)+1)/3) : False := by
  have pt : p=2 := by have := hp.two_le;omega
  subst p
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=3) (b:=3) (by decide) (by decide) ha (by decide) he (by simpa using ep) (by simpa using eq)
  have a5 : a=5 := by
    by_contra! ne
    rcases lt_or_gt_of_ne ne with small|large
    · exact (by decide : ¬3^3 < 2^4) (lo.trans_le (Nat.pow_le_pow_right (by decide) (show a≤4 by omega)))
    · exact (by decide : ¬2^13 < 3^7) ((Nat.pow_le_pow_right (by decide) (show 13≤2*a+1 by omega)).trans_lt up)
  subst a
  exact no_strict_cut (a:=5) (b:=3) Nat.prime_two Nat.prime_three (by decide) (by decide)
    he (by simpa using ep) (by simpa using eq) ⟨19,12,Or.inl (by decide)⟩

/-- Each ordered pair of primes can participate in at most one simultaneous tie. -/
theorem fixed_pair_unique (rank : type_of% @PriceTranscendence.valuation_minor) {p q a b i j : ℕ} {ε δ : ℝ}
    (hp : p.Prime) (hq : q.Prime) (pq : p < q) (ha : 0 < a) (hb : 0 < b)
    (hi : 0 < i) (hj : 0 < j) (he : 0 < ε) (hd : 0 < δ)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (er : (p:ℝ)^δ=((i:ℝ)+1)/i) (es : (q:ℝ)^δ=((j:ℝ)+1)/j) : b=j := by
  by_contra ne
  by_cases b1 : b=1
  · subst b; exact ne (one_unique rank hp hq pq ha hi hj he ep (by simpa using eq) er es).symm
  by_cases j1 : j=1
  · subst j; exact ne (one_unique rank hp hq pq hi ha hb hd er (by simpa using es) ep eq)
  by_cases b2 : b=2
  · subst b;exact ne (level_two_is_single rank hp hq pq ha hj he ep (by simpa using eq) er es).symm
  by_cases j2 : j=2
  · subst j;exact ne (level_two_is_single rank hp hq pq hi hb hd er (by simpa using es) ep eq)
  have db := hq.dvd_mul.mp (divides_at_repeated_level rank hp hq pq.ne (by omega : 3≤b) hj (Ne.symm ne) ep eq er es)
  have dj := hq.dvd_mul.mp (divides_at_repeated_level rank hp hq pq.ne (by omega : 3≤j) hb ne er es ep eq)
  have diff : ¬(q∣b ↔ q∣j) := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact other_flag rank hp hq pq ha (by omega) hi (by omega) he hd ep eq er es lt
    · exact fun same => other_flag rank hp hq pq hi (by omega) ha (by omega) hd he er es ep eq gt same.symm
  let α := Real.log p/Real.log q
  have irr : Irrational α := irrational_prime_slope hp hq pq.ne
  have qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ) := ⟨p,by simpa [α] using prime_power_of_slope hp hq⟩
  have rb : ∃ z : ℚ, (((b:ℝ)+1)/b)^α=(z:ℝ) := ⟨((a:ℚ)+1)/a,by push_cast; exact level_image hp hq ep eq⟩
  have rj : ∃ z : ℚ, (((j:ℝ)+1)/j)^α=(z:ℝ) := ⟨((i:ℚ)+1)/i,by push_cast; exact level_image hp hq er es⟩
  by_cases bn : q∣b
  · have jn : ¬q∣j := fun d => diff (iff_of_true bn d)
    have c := cross_neighbors rank irr hq (hp.two_le.trans_lt pq) qr (by omega : 2≤b) (by omega : 2≤j) bn (dj.resolve_left jn) rb rj
    rcases c with ⟨rfl,j8⟩|jt
    · have q3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp bn
      subst q;exact third_level hp pq ha he ep (by simpa using eq)
    · omega
  · have jn : q∣j := by by_contra no;exact diff (iff_of_false bn no)
    have c := cross_neighbors rank irr hq (hp.two_le.trans_lt pq) qr (by omega : 2≤j) (by omega : 2≤b) jn (db.resolve_left bn) rj rb
    rcases c with ⟨rfl,b8⟩|bt
    · have q3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp jn
      subst q;exact third_level hp pq hi hd er (by simpa using es)
    · omega
end OMA.R_oeis_a000705_R4.Dual


namespace OMA.R_oeis_a000705_R4.Dual

theorem unique_exception_per_pair {p q a b i j : ℕ} {ε δ : ℝ}
    (hp : p.Prime) (hq : q.Prime) (pq : p < q) (ha : 0 < a) (hb : 0 < b)
    (hi : 0 < i) (hj : 0 < j) (he : 0 < ε) (hd : 0 < δ)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (er : (p:ℝ)^δ=((i:ℝ)+1)/i) (es : (q:ℝ)^δ=((j:ℝ)+1)/j) : ε=δ ∧ a=i ∧ b=j := by
  have bj := fixed_pair_unique PriceTranscendence.valuation_minor hp hq pq ha hb hi hj he hd ep eq er es
  subst j
  have ex := eq.trans es.symm
  have hq' : (1:ℝ)<q := by exact_mod_cast hq.one_lt
  have same := (Real.strictMono_rpow_of_base_gt_one hq').injective ex
  subst δ
  have v := ep.symm.trans er
  have aa : 0<(a:ℝ) := by exact_mod_cast ha
  have ii : 0<(i:ℝ) := by exact_mod_cast hi
  rw [div_eq_div_iff aa.ne' ii.ne'] at v
  exact ⟨rfl,by exact_mod_cast (show (a:ℝ)=i by nlinarith only [v]),rfl⟩

end OMA.R_oeis_a000705_R4.Dual


namespace OMA.R_oeis_a000705_R4.Dual
open A705 OMA.S_oeis_a000705
-- Rational threshold argument reused from the A000705 R2 reduction.
private lemma threshold_power_equation {p a r s : ℕ} (hp : p.Prime)
    (hr : 0 < r) (hs : 0 < s)
    (h : p ^ r * a ^ s = (a + 1) ^ s) :
    p = 2 ∧ a = 1 ∧ r = s := by
  have hcop : Nat.Coprime a (a + 1) := by simp
  have had : a ^ s ∣ (a + 1) ^ s :=
    ⟨p ^ r, by simpa [Nat.mul_comm] using h.symm⟩
  have ha : a = 1 := Nat.eq_one_of_dvd_coprimes (hcop.pow_right s)
    dvd_rfl ((dvd_pow_self a (Nat.ne_of_gt hs)).trans had)
  have heq : p ^ r = 2 ^ s := by simpa [ha] using h
  have hpdiv : p ∣ 2 := hp.dvd_of_dvd_pow
    (heq ▸ dvd_pow_self p (Nat.ne_of_gt hr))
  have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp hpdiv).resolve_left hp.ne_one
  refine ⟨hp2, ha, ?_⟩
  exact Nat.pow_right_injective le_rfl (hp2 ▸ heq)

/-- At a positive rational exponent the only threshold is p = 2, a = 1, ε = 1. -/
private lemma rational_threshold_unique {p a r s : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hr : 0 < r) (hs : 0 < s)
    (h : (p : ℝ) ^ ((r : ℝ) / (s : ℝ)) = ((a : ℝ) + 1) / (a : ℝ)) :
    p = 2 ∧ a = 1 ∧ r = s := by
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  have ha0 : (a : ℝ) ≠ 0 := by positivity
  have hpow := congrArg (fun x : ℝ => x ^ s) h
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p), div_mul_cancel₀ _ hs0,
    Real.rpow_natCast, div_pow] at hpow
  have hreal : (p : ℝ) ^ r * (a : ℝ) ^ s = ((a : ℝ) + 1) ^ s :=
    (eq_div_iff (pow_ne_zero s ha0)).mp hpow
  have hnat : p ^ r * a ^ s = (a + 1) ^ s := by exact_mod_cast hreal
  exact threshold_power_equation hp hr hs hnat

/-- Distinct primes cannot have simultaneous threshold ties at a positive rational exponent. -/
private lemma no_rational_threshold_collision {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) (hrat : ¬ Irrational ε)
    (hpa : (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ))
    (hqb : (q : ℝ) ^ ε = ((b : ℝ) + 1) / (b : ℝ)) : False := by
  rw [Irrational, Set.mem_range, not_not] at hrat
  obtain ⟨x, hx⟩ := hrat
  have hxpos : (0 : ℚ) < x := by exact_mod_cast (hx.symm ▸ hε)
  have hnum_pos : (0 : ℤ) < x.num := Rat.num_pos.mpr hxpos
  let r : ℕ := x.num.toNat
  let s : ℕ := x.den
  have hr : 0 < r := by omega
  have hs : 0 < s := x.pos
  have hε_eq : ε = (r : ℝ) / (s : ℝ) := by
    rw [← hx, Rat.cast_def]
    congr 1
    have : (r : ℤ) = x.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
    exact_mod_cast this.symm
  rw [hε_eq] at hpa hqb
  have hp2 := (rational_threshold_unique hp ha hr hs hpa).1
  have hq2 := (rational_threshold_unique hq hb hr hs hqb).1
  exact hpq (hp2.trans hq2.symm)

theorem third_prime (rank : type_of% @PriceTranscendence.valuation_minor) {p q r : ℕ} {α : ℝ} (irr : Irrational α)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (rp : r≠p) (rq : r≠q)
    (pv : ∃ z:ℚ,(p:ℝ)^α=(z:ℝ)) (qv : ∃ z:ℚ,(q:ℝ)^α=(z:ℝ))
    (rv : ∃ z:ℚ,(r:ℝ)^α=(z:ℝ)) : False := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact r.Prime := ⟨hr⟩
  have minor := rank α p q r (q:ℚ) (r:ℚ) irr hp hq hr pq.symm rp
    (by exact_mod_cast hq.pos) (by exact_mod_cast hr.pos) pv (by simpa using qv) (by simpa using rv)
  simp [padicValRat.self hq.one_lt,padicValRat.self hr.one_lt,padicValNat_primes rq,padicValNat_primes rq.symm] at minor

private theorem fraction_tie {p q m n : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime)
    (pq : p<q) (hm : 0 < m) (hn : 0<n) (he : 0<ε) (bm : (∀ z : ℕ, 1≤z → (z.divisors.card:ℝ)/(z:ℝ)^ε ≤ (m.divisors.card:ℝ)/(m:ℝ)^ε)) (bn : (∀ z : ℕ, 1≤z → (z.divisors.card:ℝ)/(z:ℝ)^ε ≤ (n.divisors.card:ℝ)/(n:ℝ)^ε))
    (frac : p*n=q*m) :
    (p:ℝ)^ε=((m.factorization p:ℝ)+1)/(m.factorization p:ℝ) ∧
    (q:ℝ)^ε=((n.factorization q:ℝ)+1)/(n.factorization q:ℝ) ∧
    m.factorization p=n.factorization p+1 ∧ n.factorization q=m.factorization q+1 := by
  have f := congrArg Nat.factorization frac
  rw [Nat.factorization_mul hp.ne_zero hn.ne',Nat.factorization_mul hq.ne_zero hm.ne',
    hp.factorization,hq.factorization] at f
  have pp := congrArg (fun h : ℕ →₀ ℕ => h p) f
  have qq := congrArg (fun h : ℕ →₀ ℕ => h q) f
  simp [pq.ne,Ne.symm pq.ne] at pp qq
  obtain ⟨mp,tp⟩ := rise hp hn hm he bn bm (by omega)
  obtain ⟨nq,tq⟩ := rise hq hm hn he bm bn (by omega)
  exact ⟨by rw [mp];push_cast;convert tp using 2 <;> ring,
    by rw [nq];push_cast;convert tq using 2 <;> ring,mp,nq⟩

/-- A given nonintegral fraction of two primes occurs at most once even
among pairs of co-maximizers. In particular it cannot recur among consecutive
weak superior highly composite numbers. -/
theorem unique_fraction {p q m n u v : ℕ} {ε δ : ℝ} (hp : p.Prime) (hq : q.Prime)
    (pq : p<q) (hm : 0 < m) (hn : 0<n) (hu : 0<u) (hv : 0<v) (he : 0<ε) (hd : 0<δ)
    (bm : (∀ z : ℕ, 1≤z → (z.divisors.card:ℝ)/(z:ℝ)^ε ≤ (m.divisors.card:ℝ)/(m:ℝ)^ε)) (bn : (∀ z : ℕ, 1≤z → (z.divisors.card:ℝ)/(z:ℝ)^ε ≤ (n.divisors.card:ℝ)/(n:ℝ)^ε)) (bu : (∀ z : ℕ, 1≤z → (z.divisors.card:ℝ)/(z:ℝ)^δ ≤ (u.divisors.card:ℝ)/(u:ℝ)^δ)) (bv : (∀ z : ℕ, 1≤z → (z.divisors.card:ℝ)/(z:ℝ)^δ ≤ (v.divisors.card:ℝ)/(v:ℝ)^δ))
    (f : p*n=q*m) (g : p*v=q*u) : m=u ∧ n=v := by
  obtain ⟨mp,nq,mp',nq'⟩ := fraction_tie hp hq pq hm hn he bm bn f
  obtain ⟨up,vq,up',vq'⟩ := fraction_tie hp hq pq hu hv hd bu bv g
  obtain ⟨ed,pu,qv⟩ := unique_exception_per_pair hp hq pq (by omega) (by omega) (by omega) (by omega) he hd mp nq up vq
  subst δ
  have irr : Irrational ε := by
    by_contra bad
    exact no_rational_threshold_collision hp hq pq.ne (by omega) (by omega) he bad mp nq
  have rt {r t : ℕ} (h : (r:ℝ)^ε=((t:ℝ)+1)/t) : ∃ z:ℚ,(r:ℝ)^ε=(z:ℝ) :=
    ⟨((t:ℚ)+1)/t,by push_cast;exact h⟩
  have non {x y r : ℕ} (xx : 0<x) (yy : 0<y) (bx : (∀ z : ℕ, 1≤z → (z.divisors.card:ℝ)/(z:ℝ)^ε ≤ (x.divisors.card:ℝ)/(x:ℝ)^ε)) (by' : (∀ z : ℕ, 1≤z → (z.divisors.card:ℝ)/(z:ℝ)^ε ≤ (y.divisors.card:ℝ)/(y:ℝ)^ε))
      (rp : r≠p) (rq : r≠q) (ri : x.factorization r<y.factorization r) : False := by
    have hr := prime_of_rise ri
    have t := (rise hr xx yy he bx by' ri).2
    have rr : (r:ℝ)^ε=(((x.factorization r+1:ℕ):ℝ)+1)/(x.factorization r+1:ℕ) := by
      push_cast;convert t using 2 <;> ring
    exact third_prime PriceTranscendence.valuation_minor irr hp hq hr pq.ne rp rq (rt mp) (rt nq) (rt rr)
  have mu : m=u := by
    apply Nat.factorization_inj hm.ne' hu.ne'
    ext r
    by_cases a : r=p
    · simpa [a] using pu
    by_cases b : r=q
    · subst r;omega
    exact le_antisymm (le_of_not_gt (non hu hm bu bm a b)) (le_of_not_gt (non hm hu bm bu a b))
  exact ⟨mu,Nat.eq_of_mul_eq_mul_left hp.pos (f.trans ((congrArg (fun x:ℕ => q*x) mu).trans g.symm))⟩

theorem no_repeated_adjacent_fraction {p q m n u v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pq : p<q) (hm : IsSHC m) (hn : IsSHC n) (hu : IsSHC u) (hv : IsSHC v)
    (mn : m<n) (uv : u<v) (gap : ∀ k, m<k → k<n → ¬IsSHC k)
    (gap' : ∀ k, u<k → k<v → ¬IsSHC k) (f : p*n=q*m) (g : p*v=q*u) : m=u ∧ n=v := by
  obtain ⟨ε,he,bm,bn⟩ := shc_common_exponent m n hm hn mn gap
  obtain ⟨δ,hd,bu,bv⟩ := shc_common_exponent u v hu hv uv gap'
  exact unique_fraction hp hq pq hm.1 hn.1 hu.1 hv.1 he hd bm bn bu bv f g

end OMA.R_oeis_a000705_R4.Dual


namespace OMA.R_oeis_a000705_R4.Dual
open OddRay

/-- Under a tie, the centered integer A is below the logarithmic slope times
B. The upper bound on this distance is uniform in the prime bases. -/
theorem centered_error {a b L : ℝ} (hb : 1≤b) (ba : b<a)
    (logs : Real.log (1+b⁻¹)=L*Real.log (1+a⁻¹)) :
    let A:=2*a+1
    let B:=2*b+1
    0<B*L-A ∧ (2*B)*(B*L-A)<L := by
  let A:=2*a+1
  let B:=2*b+1
  have small : B<A := by dsimp [A,B];linarith
  have big : 3≤B := by dsimp [B];linarith
  have bp : 0<B := by linarith
  have ap : 0<A := bp.trans small
  obtain ⟨lo,hi⟩ := square_window (u:=A) (v:=B) (by linarith) ba ap bp (by dsimp [A,B];ring) logs
  change A^2-B^2≤3*A*B^2*(B*L-A) at lo
  change 3*A*(B^2-1)*(B*L-A)<A^2-B^2 at hi
  have diff : 0<B*L-A := by
    by_contra! bad
    have non := mul_nonpos_of_nonneg_of_nonpos (show 0≤3*A*B^2 by positivity) bad
    nlinarith only [lo,non,mul_pos (sub_pos.mpr small) (add_pos ap bp)]
  have wide : 2*B^2≤3*(B^2-1) := by nlinarith only [mul_nonneg (by linarith : 0≤B-3) (by linarith : 0≤B+3)]
  have bh : 2*B^2*(B*L-A) < A := by
    apply lt_of_mul_lt_mul_left (a:=A)
    · nlinarith only [hi,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right wide diff.le) ap.le,sq_nonneg B]
    · exact ap.le
  refine ⟨diff,?_⟩
  apply lt_of_mul_lt_mul_left (a:=B)
  · nlinarith only [bh,diff]
  · exact bp.le

private theorem log_gap {x y : ℝ} (hx : 0<x) (xy : x≤y) :
    x*(Real.log y-Real.log x)≤y-x := by
  have h := Real.log_le_sub_one_of_pos (div_pos (hx.trans_le xy) hx)
  rw [Real.log_div (hx.trans_le xy).ne' hx.ne'] at h
  have hh := mul_le_mul_of_nonneg_right h hx.le
  field_simp [hx.ne'] at hh
  linarith

/-- A near equality between integer prime powers forces its exact centered
direction. The two input tests use only integer arithmetic. -/
theorem near_power_direction {p q a b r s : ℕ} {ε : ℝ}
    (hp : p.Prime) (hq : q.Prime) (pq : p<q) (ha : 0<a) (hb : 0<b) (he : 0<ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (hs : 0<s) (height : q^s≤p^(2*b+1))
    (close : 4*(2*b+1)*Nat.dist (p^r) (q^s) ≤ min (p^r) (q^s)) :
    r*(2*b+1)=s*(2*a+1) ∧ p^r<q^s := by
  let A:ℕ := 2*a+1
  let B:ℕ := 2*b+1
  let x:ℕ := p^r
  let y:ℕ := q^s
  let P:=Real.log (p:ℝ)
  let L:=Real.log (q:ℝ)/P
  have hP : 1/2 < P := by
    have h := Real.log_le_log (by norm_num : 0<(2:ℝ)) (by exact_mod_cast hp.two_le : (2:ℝ)≤p)
    dsimp [P]; linarith [Real.log_two_gt_d9]
  have pp : 0<P := by linarith
  have BP : 0<(B:ℝ) := by dsimp [B];positivity
  have sr : 0<(s:ℝ) := by exact_mod_cast hs
  have br : 1≤(b:ℝ) := by exact_mod_cast hb
  have ba := (necessary_power_window hp.pos pq ha hb he ep eq).1
  have logs := log_ratio_of_ties (by exact_mod_cast hp.one_lt) (by exact_mod_cast hq.pos)
    (by exact_mod_cast ha) (by exact_mod_cast hb) ep eq
  obtain ⟨err0,ub0⟩ := centered_error br (by exact_mod_cast ba) logs
  have err : 0<(B:ℝ)*L-A := by simpa [A,B,P,L] using err0
  have ub : 2*(B:ℝ)*((B:ℝ)*L-A)<L := by simpa [A,B,P,L] using ub0
  have log_y : Real.log (y:ℝ)=s*Real.log (q:ℝ) := by simp [y,Real.log_pow]
  have log_x : Real.log (x:ℝ)=r*P := by simp [x,P,Real.log_pow]
  have hx : 0<(x:ℝ) := by exact_mod_cast (pow_pos hp.pos r)
  have hy : 0<(y:ℝ) := by exact_mod_cast (pow_pos hq.pos s)
  have height' := Real.log_le_log hy (by exact_mod_cast height : (y:ℝ)≤(p:ℝ)^B)
  rw [log_y,Real.log_pow] at height'
  have lp : L*P=Real.log (q:ℝ) := div_mul_cancel₀ _ pp.ne'
  have sL : s*L≤B := by apply le_of_mul_le_mul_right (a:=P) _ pp; nlinarith only [height',congrArg (fun t:ℝ => (s:ℝ)*t) lp]
  have closelog : |(s:ℝ)*L-r| * (B:ℝ)<1/2 := by
    have prod : ((s:ℝ)*L-r)*P=Real.log (y:ℝ)-Real.log (x:ℝ) := by
      rw [log_y,log_x];nlinarith only [congrArg (fun t:ℝ => (s:ℝ)*t) lp]
    have absbound : (4*(B:ℝ))* |Real.log (y:ℝ)-Real.log (x:ℝ)| ≤ 1 := by
      rcases le_total x y with xy|yx
      · have xy' : (x:ℝ)≤y := by exact_mod_cast xy
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx xy'))]
        have h := log_gap hx xy'
        have c : 4*B*(y-x)≤x := by simpa [x,y,B,Nat.dist_eq_sub_of_le xy,min_eq_left xy] using close
        have cc : 4*(B:ℝ)*((y:ℝ)-x)≤x := by exact_mod_cast c
        apply le_of_mul_le_mul_left (a:=(x:ℝ)) _ hx
        nlinarith only [cc,mul_le_mul_of_nonneg_left h (show 0≤4*(B:ℝ) by positivity)]
      · have yx' : (y:ℝ)≤x := by exact_mod_cast yx
        rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hy yx'))]
        have h := log_gap hy yx'
        have c : 4*B*(x-y)≤y := by simpa [x,y,B,Nat.dist_eq_sub_of_le_right yx,min_eq_right yx] using close
        have cc : 4*(B:ℝ)*((x:ℝ)-y)≤y := by exact_mod_cast c
        apply le_of_mul_le_mul_left (a:=(y:ℝ)) _ hy
        nlinarith only [cc,mul_le_mul_of_nonneg_left h (show 0≤4*(B:ℝ) by positivity)]
    rw [←prod,abs_mul,abs_of_pos pp] at absbound
    by_contra! bad
    nlinarith only [absbound,mul_le_mul_of_nonneg_right bad pp.le,hP]
  have small : (s:ℝ)*((B:ℝ)*L-A)<1/2 := by
    have h := mul_lt_mul_of_pos_left ub sr
    apply lt_of_mul_lt_mul_left (a:=(B:ℝ)) _ BP.le
    nlinarith only [h,sL]
  have key : |(r:ℝ)*B-s*A| < 1 := by
    have h := abs_add_le (-((s:ℝ)*L-r)*B) (s*((B:ℝ)*L-A))
    rw [abs_mul,abs_neg,abs_of_pos BP,abs_of_pos (mul_pos sr err)] at h
    rw [show -((s:ℝ)*L-r)*B+s*((B:ℝ)*L-A)=r*B-s*A by ring] at h
    linarith
  have rl : (r:ℝ)*B<s*A+1 := by linarith [(abs_lt.mp key).2]
  have sl : (s:ℝ)*A<r*B+1 := by linarith [(abs_lt.mp key).1]
  have dir : r*B=s*A := by
    have h1 : r*B<s*A+1 := by exact_mod_cast rl
    have h2 : s*A<r*B+1 := by exact_mod_cast sl
    omega
  refine ⟨dir,?_⟩
  have dir' : (r:ℝ)*B=s*A := by exact_mod_cast dir
  have lt : (r:ℝ)<s*L := by
    apply lt_of_mul_lt_mul_right (a:=(B:ℝ)) _ BP.le
    nlinarith only [dir',mul_pos sr err]
  have lg : Real.log (x:ℝ)<Real.log (y:ℝ) := by
    rw [log_x,log_y]
    nlinarith only [mul_pos (sub_pos.mpr lt) pp,congrArg (fun t:ℝ => (s:ℝ)*t) lp]
  exact_mod_cast (Real.log_lt_log_iff hx hy).mp lg
end OMA.R_oeis_a000705_R4.Dual

namespace OMA.R_oeis_a000705_R4.Dual

set_option maxRecDepth 8192 in
private theorem small_3_a_2 {b : ℕ} {ε : ℝ}
    (h : 0 < b) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((2:ℕ):ℝ)+1)/(2:ℕ))
    (eq : ((3:ℕ):ℝ)^ε=(((b:ℕ):ℝ)+1)/(b:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=3) (a:=2) (b:=b) (by decide) (by decide) (by decide) h he (by simpa using ep) eq
  have mn : 2 ≤ b := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*2+1)<3^(2*1+1)) (up.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : b ≤ 1 := by
    by_contra! bad
    exact (by decide +kernel : ¬3^2<2^2) ((Nat.pow_le_pow_right (by decide) (show 2≤b by omega)).trans_lt lo)
  omega

set_option maxRecDepth 8192 in
private theorem small_3_a_3 {b : ℕ} {ε : ℝ}
    (h : 0 < b) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((3:ℕ):ℝ)+1)/(3:ℕ))
    (eq : ((3:ℕ):ℝ)^ε=(((b:ℕ):ℝ)+1)/(b:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=3) (a:=3) (b:=b) (by decide) (by decide) (by decide) h he (by simpa using ep) eq
  have mn : 2 ≤ b := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*3+1)<3^(2*1+1)) (up.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : b ≤ 1 := by
    by_contra! bad
    exact (by decide +kernel : ¬3^2<2^3) ((Nat.pow_le_pow_right (by decide) (show 2≤b by omega)).trans_lt lo)
  omega

set_option maxRecDepth 8192 in
private theorem small_3_a_8 {b : ℕ} {ε : ℝ}
    (h : 0 < b) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((8:ℕ):ℝ)+1)/(8:ℕ))
    (eq : ((3:ℕ):ℝ)^ε=(((b:ℕ):ℝ)+1)/(b:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=3) (a:=8) (b:=b) (by decide) (by decide) (by decide) h he (by simpa using ep) eq
  have mn : 5 ≤ b := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*8+1)<3^(2*4+1)) (up.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : b ≤ 5 := by
    by_contra! bad
    exact (by decide +kernel : ¬3^6<2^8) ((Nat.pow_le_pow_right (by decide) (show 6≤b by omega)).trans_lt lo)
  interval_cases b
  · exact no_strict_cut (p:=2) (q:=3) (a:=8) (b:=5) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨11,7,Or.inl (by decide +kernel)⟩

set_option maxRecDepth 8192 in
private theorem small_3_b_2 {a : ℕ} {ε : ℝ}
    (h : 0 < a) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((a:ℕ):ℝ)+1)/(a:ℕ))
    (eq : ((3:ℕ):ℝ)^ε=(((2:ℕ):ℝ)+1)/(2:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=3) (a:=a) (b:=2) (by decide) (by decide) h (by decide) he (by simpa using ep) eq
  have mn : 4 ≤ a := by
    by_contra! bad
    exact (by decide +kernel : ¬3^2<2^3) (lo.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : a ≤ 3 := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*4+1)<3^(2*2+1)) ((Nat.pow_le_pow_right (by decide) (show 2*4+1≤2*a+1 by omega)).trans_lt up)
  omega

set_option maxRecDepth 8192 in
private theorem small_3_b_3 {a : ℕ} {ε : ℝ}
    (h : 0 < a) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((a:ℕ):ℝ)+1)/(a:ℕ))
    (eq : ((3:ℕ):ℝ)^ε=(((3:ℕ):ℝ)+1)/(3:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=3) (a:=a) (b:=3) (by decide) (by decide) h (by decide) he (by simpa using ep) eq
  have mn : 5 ≤ a := by
    by_contra! bad
    exact (by decide +kernel : ¬3^3<2^4) (lo.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : a ≤ 5 := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*6+1)<3^(2*3+1)) ((Nat.pow_le_pow_right (by decide) (show 2*6+1≤2*a+1 by omega)).trans_lt up)
  interval_cases a
  · exact no_strict_cut (p:=2) (q:=3) (a:=5) (b:=3) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨19,12,Or.inl (by decide +kernel)⟩

set_option maxRecDepth 8192 in
private theorem small_3_b_8 {a : ℕ} {ε : ℝ}
    (h : 0 < a) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((a:ℕ):ℝ)+1)/(a:ℕ))
    (eq : ((3:ℕ):ℝ)^ε=(((8:ℕ):ℝ)+1)/(8:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=3) (a:=a) (b:=8) (by decide) (by decide) h (by decide) he (by simpa using ep) eq
  have mn : 13 ≤ a := by
    by_contra! bad
    exact (by decide +kernel : ¬3^8<2^12) (lo.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : a ≤ 12 := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*13+1)<3^(2*8+1)) ((Nat.pow_le_pow_right (by decide) (show 2*13+1≤2*a+1 by omega)).trans_lt up)
  omega

set_option maxRecDepth 8192 in
private theorem small_5_a_4 {b : ℕ} {ε : ℝ}
    (h : 0 < b) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((4:ℕ):ℝ)+1)/(4:ℕ))
    (eq : ((5:ℕ):ℝ)^ε=(((b:ℕ):ℝ)+1)/(b:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=5) (a:=4) (b:=b) (by decide) (by decide) (by decide) h he (by simpa using ep) eq
  have mn : 2 ≤ b := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*4+1)<5^(2*1+1)) (up.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : b ≤ 1 := by
    by_contra! bad
    exact (by decide +kernel : ¬5^2<2^4) ((Nat.pow_le_pow_right (by decide) (show 2≤b by omega)).trans_lt lo)
  omega

set_option maxRecDepth 8192 in
private theorem small_5_a_5 {b : ℕ} {ε : ℝ}
    (h : 0 < b) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((5:ℕ):ℝ)+1)/(5:ℕ))
    (eq : ((5:ℕ):ℝ)^ε=(((b:ℕ):ℝ)+1)/(b:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=5) (a:=5) (b:=b) (by decide) (by decide) (by decide) h he (by simpa using ep) eq
  have mn : 2 ≤ b := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*5+1)<5^(2*1+1)) (up.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : b ≤ 2 := by
    by_contra! bad
    exact (by decide +kernel : ¬5^3<2^5) ((Nat.pow_le_pow_right (by decide) (show 3≤b by omega)).trans_lt lo)
  interval_cases b
  · exact no_strict_cut (p:=2) (q:=5) (a:=5) (b:=2) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨9,4,Or.inl (by decide +kernel)⟩

set_option maxRecDepth 8192 in
private theorem small_5_b_4 {a : ℕ} {ε : ℝ}
    (h : 0 < a) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((a:ℕ):ℝ)+1)/(a:ℕ))
    (eq : ((5:ℕ):ℝ)^ε=(((4:ℕ):ℝ)+1)/(4:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=5) (a:=a) (b:=4) (by decide) (by decide) h (by decide) he (by simpa using ep) eq
  have mn : 10 ≤ a := by
    by_contra! bad
    exact (by decide +kernel : ¬5^4<2^9) (lo.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : a ≤ 9 := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*10+1)<5^(2*4+1)) ((Nat.pow_le_pow_right (by decide) (show 2*10+1≤2*a+1 by omega)).trans_lt up)
  omega

set_option maxRecDepth 8192 in
private theorem small_5_b_5 {a : ℕ} {ε : ℝ}
    (h : 0 < a) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((a:ℕ):ℝ)+1)/(a:ℕ))
    (eq : ((5:ℕ):ℝ)^ε=(((5:ℕ):ℝ)+1)/(5:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=5) (a:=a) (b:=5) (by decide) (by decide) h (by decide) he (by simpa using ep) eq
  have mn : 12 ≤ a := by
    by_contra! bad
    exact (by decide +kernel : ¬5^5<2^11) (lo.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : a ≤ 12 := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*13+1)<5^(2*5+1)) ((Nat.pow_le_pow_right (by decide) (show 2*13+1≤2*a+1 by omega)).trans_lt up)
  interval_cases a
  · exact no_strict_cut (p:=2) (q:=5) (a:=12) (b:=5) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨16,7,Or.inl (by decide +kernel)⟩

set_option maxRecDepth 8192 in
private theorem small_7_a_6 {b : ℕ} {ε : ℝ}
    (h : 0 < b) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((6:ℕ):ℝ)+1)/(6:ℕ))
    (eq : ((7:ℕ):ℝ)^ε=(((b:ℕ):ℝ)+1)/(b:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=7) (a:=6) (b:=b) (by decide) (by decide) (by decide) h he (by simpa using ep) eq
  have mn : 2 ≤ b := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*6+1)<7^(2*1+1)) (up.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : b ≤ 2 := by
    by_contra! bad
    exact (by decide +kernel : ¬7^3<2^6) ((Nat.pow_le_pow_right (by decide) (show 3≤b by omega)).trans_lt lo)
  interval_cases b
  · exact no_strict_cut (p:=2) (q:=7) (a:=6) (b:=2) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨8,3,Or.inl (by decide +kernel)⟩

set_option maxRecDepth 8192 in
private theorem small_7_a_7 {b : ℕ} {ε : ℝ}
    (h : 0 < b) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((7:ℕ):ℝ)+1)/(7:ℕ))
    (eq : ((7:ℕ):ℝ)^ε=(((b:ℕ):ℝ)+1)/(b:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=7) (a:=7) (b:=b) (by decide) (by decide) (by decide) h he (by simpa using ep) eq
  have mn : 3 ≤ b := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*7+1)<7^(2*2+1)) (up.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : b ≤ 2 := by
    by_contra! bad
    exact (by decide +kernel : ¬7^3<2^7) ((Nat.pow_le_pow_right (by decide) (show 3≤b by omega)).trans_lt lo)
  omega

set_option maxRecDepth 8192 in
private theorem small_7_b_6 {a : ℕ} {ε : ℝ}
    (h : 0 < a) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((a:ℕ):ℝ)+1)/(a:ℕ))
    (eq : ((7:ℕ):ℝ)^ε=(((6:ℕ):ℝ)+1)/(6:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=7) (a:=a) (b:=6) (by decide) (by decide) h (by decide) he (by simpa using ep) eq
  have mn : 17 ≤ a := by
    by_contra! bad
    exact (by decide +kernel : ¬7^6<2^16) (lo.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : a ≤ 17 := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*18+1)<7^(2*6+1)) ((Nat.pow_le_pow_right (by decide) (show 2*18+1≤2*a+1 by omega)).trans_lt up)
  interval_cases a
  · exact no_strict_cut (p:=2) (q:=7) (a:=17) (b:=6) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨11,4,Or.inl (by decide +kernel)⟩

set_option maxRecDepth 8192 in
private theorem small_7_b_7 {a : ℕ} {ε : ℝ}
    (h : 0 < a) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((a:ℕ):ℝ)+1)/(a:ℕ))
    (eq : ((7:ℕ):ℝ)^ε=(((7:ℕ):ℝ)+1)/(7:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=7) (a:=a) (b:=7) (by decide) (by decide) h (by decide) he (by simpa using ep) eq
  have mn : 20 ≤ a := by
    by_contra! bad
    exact (by decide +kernel : ¬7^7<2^19) (lo.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : a ≤ 20 := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*21+1)<7^(2*7+1)) ((Nat.pow_le_pow_right (by decide) (show 2*21+1≤2*a+1 by omega)).trans_lt up)
  interval_cases a
  · exact no_strict_cut (p:=2) (q:=7) (a:=20) (b:=7) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨11,4,Or.inl (by decide +kernel)⟩

set_option maxRecDepth 8192 in
private theorem small_17_a_16 {b : ℕ} {ε : ℝ}
    (h : 0 < b) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((16:ℕ):ℝ)+1)/(16:ℕ))
    (eq : ((17:ℕ):ℝ)^ε=(((b:ℕ):ℝ)+1)/(b:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=17) (a:=16) (b:=b) (by decide) (by decide) (by decide) h he (by simpa using ep) eq
  have mn : 4 ≤ b := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*16+1)<17^(2*3+1)) (up.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : b ≤ 3 := by
    by_contra! bad
    exact (by decide +kernel : ¬17^4<2^16) ((Nat.pow_le_pow_right (by decide) (show 4≤b by omega)).trans_lt lo)
  omega

set_option maxRecDepth 8192 in
private theorem small_17_a_17 {b : ℕ} {ε : ℝ}
    (h : 0 < b) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((17:ℕ):ℝ)+1)/(17:ℕ))
    (eq : ((17:ℕ):ℝ)^ε=(((b:ℕ):ℝ)+1)/(b:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=17) (a:=17) (b:=b) (by decide) (by decide) (by decide) h he (by simpa using ep) eq
  have mn : 4 ≤ b := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*17+1)<17^(2*3+1)) (up.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : b ≤ 4 := by
    by_contra! bad
    exact (by decide +kernel : ¬17^5<2^17) ((Nat.pow_le_pow_right (by decide) (show 5≤b by omega)).trans_lt lo)
  interval_cases b
  · exact no_strict_cut (p:=2) (q:=17) (a:=17) (b:=4) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨4,1,Or.inl (by decide +kernel)⟩

set_option maxRecDepth 8192 in
private theorem small_17_b_16 {a : ℕ} {ε : ℝ}
    (h : 0 < a) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((a:ℕ):ℝ)+1)/(a:ℕ))
    (eq : ((17:ℕ):ℝ)^ε=(((16:ℕ):ℝ)+1)/(16:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=17) (a:=a) (b:=16) (by decide) (by decide) h (by decide) he (by simpa using ep) eq
  have mn : 66 ≤ a := by
    by_contra! bad
    exact (by decide +kernel : ¬17^16<2^65) (lo.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : a ≤ 66 := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*67+1)<17^(2*16+1)) ((Nat.pow_le_pow_right (by decide) (show 2*67+1≤2*a+1 by omega)).trans_lt up)
  interval_cases a
  · exact no_strict_cut (p:=2) (q:=17) (a:=66) (b:=16) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨49,12,Or.inl (by decide +kernel)⟩

set_option maxRecDepth 8192 in
private theorem small_17_b_17 {a : ℕ} {ε : ℝ}
    (h : 0 < a) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((a:ℕ):ℝ)+1)/(a:ℕ))
    (eq : ((17:ℕ):ℝ)^ε=(((17:ℕ):ℝ)+1)/(17:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=17) (a:=a) (b:=17) (by decide) (by decide) h (by decide) he (by simpa using ep) eq
  have mn : 70 ≤ a := by
    by_contra! bad
    exact (by decide +kernel : ¬17^17<2^69) (lo.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : a ≤ 71 := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*72+1)<17^(2*17+1)) ((Nat.pow_le_pow_right (by decide) (show 2*72+1≤2*a+1 by omega)).trans_lt up)
  interval_cases a
  · exact no_strict_cut (p:=2) (q:=17) (a:=70) (b:=17) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨49,12,Or.inl (by decide +kernel)⟩
  · exact no_strict_cut (p:=2) (q:=17) (a:=71) (b:=17) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨94,23,Or.inl (by decide +kernel)⟩

set_option maxRecDepth 8192 in
private theorem small_31_a_30 {b : ℕ} {ε : ℝ}
    (h : 0 < b) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((30:ℕ):ℝ)+1)/(30:ℕ))
    (eq : ((31:ℕ):ℝ)^ε=(((b:ℕ):ℝ)+1)/(b:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=31) (a:=30) (b:=b) (by decide) (by decide) (by decide) h he (by simpa using ep) eq
  have mn : 6 ≤ b := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*30+1)<31^(2*5+1)) (up.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : b ≤ 6 := by
    by_contra! bad
    exact (by decide +kernel : ¬31^7<2^30) ((Nat.pow_le_pow_right (by decide) (show 7≤b by omega)).trans_lt lo)
  interval_cases b
  · exact no_strict_cut (p:=2) (q:=31) (a:=30) (b:=6) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨19,4,Or.inl (by decide +kernel)⟩

set_option maxRecDepth 8192 in
private theorem small_31_a_31 {b : ℕ} {ε : ℝ}
    (h : 0 < b) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((31:ℕ):ℝ)+1)/(31:ℕ))
    (eq : ((31:ℕ):ℝ)^ε=(((b:ℕ):ℝ)+1)/(b:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=31) (a:=31) (b:=b) (by decide) (by decide) (by decide) h he (by simpa using ep) eq
  have mn : 6 ≤ b := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*31+1)<31^(2*5+1)) (up.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : b ≤ 6 := by
    by_contra! bad
    exact (by decide +kernel : ¬31^7<2^31) ((Nat.pow_le_pow_right (by decide) (show 7≤b by omega)).trans_lt lo)
  interval_cases b
  · exact no_strict_cut (p:=2) (q:=31) (a:=31) (b:=6) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨34,7,Or.inl (by decide +kernel)⟩

set_option maxRecDepth 8192 in
private theorem small_31_b_30 {a : ℕ} {ε : ℝ}
    (h : 0 < a) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((a:ℕ):ℝ)+1)/(a:ℕ))
    (eq : ((31:ℕ):ℝ)^ε=(((30:ℕ):ℝ)+1)/(30:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=31) (a:=a) (b:=30) (by decide) (by decide) h (by decide) he (by simpa using ep) eq
  have mn : 149 ≤ a := by
    by_contra! bad
    exact (by decide +kernel : ¬31^30<2^148) (lo.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : a ≤ 150 := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*151+1)<31^(2*30+1)) ((Nat.pow_le_pow_right (by decide) (show 2*151+1≤2*a+1 by omega)).trans_lt up)
  interval_cases a
  · exact no_strict_cut (p:=2) (q:=31) (a:=149) (b:=30) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨54,11,Or.inl (by decide +kernel)⟩
  · exact no_strict_cut (p:=2) (q:=31) (a:=150) (b:=30) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨79,16,Or.inl (by decide +kernel)⟩

set_option maxRecDepth 8192 in
private theorem small_31_b_31 {a : ℕ} {ε : ℝ}
    (h : 0 < a) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((a:ℕ):ℝ)+1)/(a:ℕ))
    (eq : ((31:ℕ):ℝ)^ε=(((31:ℕ):ℝ)+1)/(31:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=31) (a:=a) (b:=31) (by decide) (by decide) h (by decide) he (by simpa using ep) eq
  have mn : 154 ≤ a := by
    by_contra! bad
    exact (by decide +kernel : ¬31^31<2^153) (lo.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : a ≤ 155 := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*156+1)<31^(2*31+1)) ((Nat.pow_le_pow_right (by decide) (show 2*156+1≤2*a+1 by omega)).trans_lt up)
  interval_cases a
  · exact no_strict_cut (p:=2) (q:=31) (a:=154) (b:=31) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨54,11,Or.inl (by decide +kernel)⟩
  · exact no_strict_cut (p:=2) (q:=31) (a:=155) (b:=31) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨79,16,Or.inl (by decide +kernel)⟩

set_option maxRecDepth 8192 in
private theorem small_127_a_126 {b : ℕ} {ε : ℝ}
    (h : 0 < b) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((126:ℕ):ℝ)+1)/(126:ℕ))
    (eq : ((127:ℕ):ℝ)^ε=(((b:ℕ):ℝ)+1)/(b:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=127) (a:=126) (b:=b) (by decide) (by decide) (by decide) h he (by simpa using ep) eq
  have mn : 18 ≤ b := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*126+1)<127^(2*17+1)) (up.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : b ≤ 18 := by
    by_contra! bad
    exact (by decide +kernel : ¬127^19<2^126) ((Nat.pow_le_pow_right (by decide) (show 19≤b by omega)).trans_lt lo)
  interval_cases b
  · exact no_strict_cut (p:=2) (q:=127) (a:=126) (b:=18) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨48,7,Or.inl (by decide +kernel)⟩

set_option maxRecDepth 8192 in
private theorem small_127_a_127 {b : ℕ} {ε : ℝ}
    (h : 0 < b) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((127:ℕ):ℝ)+1)/(127:ℕ))
    (eq : ((127:ℕ):ℝ)^ε=(((b:ℕ):ℝ)+1)/(b:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=127) (a:=127) (b:=b) (by decide) (by decide) (by decide) h he (by simpa using ep) eq
  have mn : 18 ≤ b := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*127+1)<127^(2*17+1)) (up.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : b ≤ 18 := by
    by_contra! bad
    exact (by decide +kernel : ¬127^19<2^127) ((Nat.pow_le_pow_right (by decide) (show 19≤b by omega)).trans_lt lo)
  interval_cases b
  · exact no_strict_cut (p:=2) (q:=127) (a:=127) (b:=18) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨69,10,Or.inl (by decide +kernel)⟩

set_option maxRecDepth 8192 in
private theorem small_127_b_126 {a : ℕ} {ε : ℝ}
    (h : 0 < a) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((a:ℕ):ℝ)+1)/(a:ℕ))
    (eq : ((127:ℕ):ℝ)^ε=(((126:ℕ):ℝ)+1)/(126:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=127) (a:=a) (b:=126) (by decide) (by decide) h (by decide) he (by simpa using ep) eq
  have mn : 881 ≤ a := by
    by_contra! bad
    exact (by decide +kernel : ¬127^126<2^880) (lo.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : a ≤ 883 := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*884+1)<127^(2*126+1)) ((Nat.pow_le_pow_right (by decide) (show 2*884+1≤2*a+1 by omega)).trans_lt up)
  interval_cases a
  · exact no_strict_cut (p:=2) (q:=127) (a:=881) (b:=126) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨223,32,Or.inl (by decide +kernel)⟩
  · exact no_strict_cut (p:=2) (q:=127) (a:=882) (b:=126) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨300,43,Or.inl (by decide +kernel)⟩
  · exact no_strict_cut (p:=2) (q:=127) (a:=883) (b:=126) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨447,64,Or.inl (by decide +kernel)⟩

set_option maxRecDepth 8192 in
private theorem small_127_b_127 {a : ℕ} {ε : ℝ}
    (h : 0 < a) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((a:ℕ):ℝ)+1)/(a:ℕ))
    (eq : ((127:ℕ):ℝ)^ε=(((127:ℕ):ℝ)+1)/(127:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=127) (a:=a) (b:=127) (by decide) (by decide) h (by decide) he (by simpa using ep) eq
  have mn : 888 ≤ a := by
    by_contra! bad
    exact (by decide +kernel : ¬127^127<2^887) (lo.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : a ≤ 890 := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*891+1)<127^(2*127+1)) ((Nat.pow_le_pow_right (by decide) (show 2*891+1≤2*a+1 by omega)).trans_lt up)
  interval_cases a
  · exact no_strict_cut (p:=2) (q:=127) (a:=888) (b:=127) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨223,32,Or.inl (by decide +kernel)⟩
  · exact no_strict_cut (p:=2) (q:=127) (a:=889) (b:=127) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨300,43,Or.inl (by decide +kernel)⟩
  · exact no_strict_cut (p:=2) (q:=127) (a:=890) (b:=127) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨447,64,Or.inl (by decide +kernel)⟩

set_option maxRecDepth 8192 in
private theorem small_257_a_256 {b : ℕ} {ε : ℝ}
    (h : 0 < b) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((256:ℕ):ℝ)+1)/(256:ℕ))
    (eq : ((257:ℕ):ℝ)^ε=(((b:ℕ):ℝ)+1)/(b:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=257) (a:=256) (b:=b) (by decide) (by decide) (by decide) h he (by simpa using ep) eq
  have mn : 32 ≤ b := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*256+1)<257^(2*31+1)) (up.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : b ≤ 31 := by
    by_contra! bad
    exact (by decide +kernel : ¬257^32<2^256) ((Nat.pow_le_pow_right (by decide) (show 32≤b by omega)).trans_lt lo)
  omega

set_option maxRecDepth 8192 in
private theorem small_257_a_257 {b : ℕ} {ε : ℝ}
    (h : 0 < b) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((257:ℕ):ℝ)+1)/(257:ℕ))
    (eq : ((257:ℕ):ℝ)^ε=(((b:ℕ):ℝ)+1)/(b:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=257) (a:=257) (b:=b) (by decide) (by decide) (by decide) h he (by simpa using ep) eq
  have mn : 32 ≤ b := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*257+1)<257^(2*31+1)) (up.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : b ≤ 32 := by
    by_contra! bad
    exact (by decide +kernel : ¬257^33<2^257) ((Nat.pow_le_pow_right (by decide) (show 33≤b by omega)).trans_lt lo)
  interval_cases b
  · exact no_strict_cut (p:=2) (q:=257) (a:=257) (b:=32) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨8,1,Or.inl (by decide +kernel)⟩

set_option maxRecDepth 8192 in
private theorem small_257_b_256 {a : ℕ} {ε : ℝ}
    (h : 0 < a) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((a:ℕ):ℝ)+1)/(a:ℕ))
    (eq : ((257:ℕ):ℝ)^ε=(((256:ℕ):ℝ)+1)/(256:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=257) (a:=a) (b:=256) (by decide) (by decide) h (by decide) he (by simpa using ep) eq
  have mn : 2050 ≤ a := by
    by_contra! bad
    exact (by decide +kernel : ¬257^256<2^2049) (lo.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : a ≤ 2052 := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*2053+1)<257^(2*256+1)) ((Nat.pow_le_pow_right (by decide) (show 2*2053+1≤2*a+1 by omega)).trans_lt up)
  interval_cases a
  · exact no_strict_cut (p:=2) (q:=257) (a:=2050) (b:=256) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨8,1,Or.inl (by decide +kernel)⟩
  · exact no_strict_cut (p:=2) (q:=257) (a:=2051) (b:=256) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨8,1,Or.inl (by decide +kernel)⟩
  · exact no_strict_cut (p:=2) (q:=257) (a:=2052) (b:=256) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨1425,178,Or.inl (by decide +kernel)⟩

set_option maxRecDepth 8192 in
private theorem small_257_b_257 {a : ℕ} {ε : ℝ}
    (h : 0 < a) (he : 0 < ε)
    (ep : (2:ℝ)^ε=(((a:ℕ):ℝ)+1)/(a:ℕ))
    (eq : ((257:ℕ):ℝ)^ε=(((257:ℕ):ℝ)+1)/(257:ℕ)) : False := by
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (q:=257) (a:=a) (b:=257) (by decide) (by decide) h (by decide) he (by simpa using ep) eq
  have mn : 2058 ≤ a := by
    by_contra! bad
    exact (by decide +kernel : ¬257^257<2^2057) (lo.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have mx : a ≤ 2060 := by
    by_contra! bad
    exact (by decide +kernel : ¬2^(2*2061+1)<257^(2*257+1)) ((Nat.pow_le_pow_right (by decide) (show 2*2061+1≤2*a+1 by omega)).trans_lt up)
  interval_cases a
  · exact no_strict_cut (p:=2) (q:=257) (a:=2058) (b:=257) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨8,1,Or.inl (by decide +kernel)⟩
  · exact no_strict_cut (p:=2) (q:=257) (a:=2059) (b:=257) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨8,1,Or.inl (by decide +kernel)⟩
  · exact no_strict_cut (p:=2) (q:=257) (a:=2060) (b:=257) (by decide) (by decide) (by decide) (by decide)
      he (by simpa using ep) (by simpa using eq) ⟨1425,178,Or.inl (by decide +kernel)⟩

set_option maxRecDepth 8192 in
theorem small_smooth_a {q a b : ℕ} {ε : ℝ} (listed : q=3 ∨ q=5 ∨ q=7 ∨ q=17 ∨ q=31 ∨ q=127 ∨ q=257) (h : 0 < b)
    (level : a=q-1 ∨ a=q ∨ (q=3 ∧ a=8)) (he : 0 < ε)
    (ep : (2:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) : False := by
  rcases listed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases level with h1|h2|⟨h3,h4⟩
    · rw [h1] at ep;exact small_3_a_2 h he (by simpa using ep) (by simpa using eq)
    · rw [h2] at ep;exact small_3_a_3 h he (by simpa using ep) (by simpa using eq)
    · rw [h4] at ep;exact small_3_a_8 h he (by simpa using ep) (by simpa using eq)
  · rcases level with h1|h2|⟨h3,h4⟩
    · rw [h1] at ep;exact small_5_a_4 h he (by simpa using ep) (by simpa using eq)
    · rw [h2] at ep;exact small_5_a_5 h he (by simpa using ep) (by simpa using eq)
    · omega
  · rcases level with h1|h2|⟨h3,h4⟩
    · rw [h1] at ep;exact small_7_a_6 h he (by simpa using ep) (by simpa using eq)
    · rw [h2] at ep;exact small_7_a_7 h he (by simpa using ep) (by simpa using eq)
    · omega
  · rcases level with h1|h2|⟨h3,h4⟩
    · rw [h1] at ep;exact small_17_a_16 h he (by simpa using ep) (by simpa using eq)
    · rw [h2] at ep;exact small_17_a_17 h he (by simpa using ep) (by simpa using eq)
    · omega
  · rcases level with h1|h2|⟨h3,h4⟩
    · rw [h1] at ep;exact small_31_a_30 h he (by simpa using ep) (by simpa using eq)
    · rw [h2] at ep;exact small_31_a_31 h he (by simpa using ep) (by simpa using eq)
    · omega
  · rcases level with h1|h2|⟨h3,h4⟩
    · rw [h1] at ep;exact small_127_a_126 h he (by simpa using ep) (by simpa using eq)
    · rw [h2] at ep;exact small_127_a_127 h he (by simpa using ep) (by simpa using eq)
    · omega
  · rcases level with h1|h2|⟨h3,h4⟩
    · rw [h1] at ep;exact small_257_a_256 h he (by simpa using ep) (by simpa using eq)
    · rw [h2] at ep;exact small_257_a_257 h he (by simpa using ep) (by simpa using eq)
    · omega
set_option maxRecDepth 8192 in
theorem small_smooth_b {q a b : ℕ} {ε : ℝ} (listed : q=3 ∨ q=5 ∨ q=7 ∨ q=17 ∨ q=31 ∨ q=127 ∨ q=257) (h : 0 < a)
    (level : b=q-1 ∨ b=q ∨ (q=3 ∧ b=8)) (he : 0 < ε)
    (ep : (2:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) : False := by
  rcases listed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases level with h1|h2|⟨h3,h4⟩
    · rw [h1] at eq;exact small_3_b_2 h he (by simpa using ep) (by simpa using eq)
    · rw [h2] at eq;exact small_3_b_3 h he (by simpa using ep) (by simpa using eq)
    · rw [h4] at eq;exact small_3_b_8 h he (by simpa using ep) (by simpa using eq)
  · rcases level with h1|h2|⟨h3,h4⟩
    · rw [h1] at eq;exact small_5_b_4 h he (by simpa using ep) (by simpa using eq)
    · rw [h2] at eq;exact small_5_b_5 h he (by simpa using ep) (by simpa using eq)
    · omega
  · rcases level with h1|h2|⟨h3,h4⟩
    · rw [h1] at eq;exact small_7_b_6 h he (by simpa using ep) (by simpa using eq)
    · rw [h2] at eq;exact small_7_b_7 h he (by simpa using ep) (by simpa using eq)
    · omega
  · rcases level with h1|h2|⟨h3,h4⟩
    · rw [h1] at eq;exact small_17_b_16 h he (by simpa using ep) (by simpa using eq)
    · rw [h2] at eq;exact small_17_b_17 h he (by simpa using ep) (by simpa using eq)
    · omega
  · rcases level with h1|h2|⟨h3,h4⟩
    · rw [h1] at eq;exact small_31_b_30 h he (by simpa using ep) (by simpa using eq)
    · rw [h2] at eq;exact small_31_b_31 h he (by simpa using ep) (by simpa using eq)
    · omega
  · rcases level with h1|h2|⟨h3,h4⟩
    · rw [h1] at eq;exact small_127_b_126 h he (by simpa using ep) (by simpa using eq)
    · rw [h2] at eq;exact small_127_b_127 h he (by simpa using ep) (by simpa using eq)
    · omega
  · rcases level with h1|h2|⟨h3,h4⟩
    · rw [h1] at eq;exact small_257_b_256 h he (by simpa using ep) (by simpa using eq)
    · rw [h2] at eq;exact small_257_b_257 h he (by simpa using ep) (by simpa using eq)
    · omega
end OMA.R_oeis_a000705_R4.Dual

namespace OMA.R_oeis_a000705_R4.Dual
open OMA.R_oeis_a000705_R4.UnitNeighbors OMA.R_oeis_a000705_R4.OddRay

/-- If a rational power map is rational on an odd prime and on two distinct
unit neighbors of levels at least three, the levels must be 3 and 8. -/
theorem three_rational_images (rank : type_of% @PriceTranscendence.valuation_minor) {α : ℝ} (irr : Irrational α) {p n m : ℕ}
    (hp : p.Prime) (odd : 2<p) (hn : 3≤n) (lt : n < m)
    (pr : ∃ z : ℚ, (p:ℝ)^α=(z:ℝ))
    (nr : ∃ z : ℚ, (((n:ℝ)+1)/n)^α=(z:ℝ))
    (mr : ∃ z : ℚ, (((m:ℝ)+1)/m)^α=(z:ℝ)) : p=3 ∧ n=3 ∧ m=8 := by
  have n0 : 0<n := by omega
  have m0 : 0 < m := by omega
  have nd : p∣n ∨ p∣n+1 := by
    by_contra! no
    exact lt.ne.symm (free_is_unique rank irr hp odd pr hn m0 nr mr no.1 no.2)
  have md : p∣m ∨ p∣m+1 := by
    by_contra! no
    exact lt.ne (free_is_unique rank irr hp odd pr (by omega) n0 mr nr no.1 no.2)
  have nod {t : ℕ} (d : p∣t) : ¬p∣t+1 := fun e => hp.not_dvd_one ((Nat.dvd_add_iff_right d).mpr e)
  rcases nd with nd|nd <;> rcases md with md|md
  · have nn := nod nd
    have mn := nod md
    have par := parity_of_numerators rank irr hp odd pr n0 m0 nr mr (iff_of_false nn mn)
    have pair := flags_pair rank irr hp odd pr n0 lt nr mr par (iff_of_true nd md) (fun e => (e nd).elim)
    omega
  · rcases cross_neighbors rank irr hp odd pr (by omega) (by omega) nd md nr mr with ⟨rfl,rfl⟩|small
    · exact ⟨(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp nd,rfl,rfl⟩
    · omega
  · rcases cross_neighbors rank irr hp odd pr (by omega) (by omega) md nd mr nr with ⟨_,_⟩|_ <;> omega
  · have nn : ¬p∣n := fun e => nod e nd
    have mn : ¬p∣m := fun e => nod e md
    have par := parity_of_numerators rank irr hp odd pr n0 m0 nr mr (iff_of_true nd md)
    have pair := flags_pair rank irr hp odd pr n0 lt nr mr par (iff_of_false nn mn) (fun _ => iff_of_true nd md)
    omega


private theorem lifted {P : ℕ} {X Y : ℚ} {α : ℝ} {i j k : ℤ} (pp : 0<P) (xpos : 0<X)
    (ypos : 0<Y) (rp : ∃ z : ℚ, (P:ℝ)^α=(z:ℝ)) (rx : (X:ℝ)^α=(Y:ℝ))
    (relation : X^i*Y^j=(P:ℚ)^k) :
    (∃ z : ℚ, (P:ℝ)^((j:ℝ)*α)=(z:ℝ)) ∧
    (∃ z : ℚ, (X:ℝ)^((j:ℝ)*α)=(z:ℝ)) ∧
    (∃ z : ℚ, (Y:ℝ)^((j:ℝ)*α)=(z:ℝ)) := by
  obtain ⟨z,hz⟩ := rp
  have xr : (0:ℝ)<X := by exact_mod_cast xpos
  have yr : (0:ℝ)<Y := by exact_mod_cast ypos
  have Pr : (0:ℝ)<P := by exact_mod_cast pp
  have rel : (Y:ℝ)^j=(P:ℝ)^k/(X:ℝ)^i := by
    apply (eq_div_iff (zpow_ne_zero _ xr.ne')).mpr
    rw [mul_comm]
    simpa only [Rat.cast_mul,Rat.cast_zpow,Rat.cast_natCast] using congrArg (fun t : ℚ => (t:ℝ)) relation
  constructor
  · refine ⟨z^j,?_⟩
    rw [mul_comm (j:ℝ),Real.rpow_mul_intCast Pr.le,hz];norm_cast
  constructor
  · refine ⟨Y^j,?_⟩
    rw [mul_comm (j:ℝ),Real.rpow_mul_intCast xr.le,rx];norm_cast
  · refine ⟨z^k/Y^i,?_⟩
    rw [Real.rpow_intCast_mul yr.le,rel,Real.div_rpow (zpow_pos Pr _).le (zpow_pos xr _).le,
      ←Real.rpow_zpow_comm Pr.le,←Real.rpow_zpow_comm xr.le,hz,rx];norm_cast

private theorem small_3_8 {p q : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime)
    (pq : p<q) (porq : p=3 ∨ q=3) (he : 0<ε)
    (ep : (p:ℝ)^ε=((8:ℝ)+1)/8) (eq : (q:ℝ)^ε=((3:ℝ)+1)/3) : False := by
  obtain ⟨_,low,high⟩ := necessary_power_window (a:=8) (b:=3) hp.pos pq (by decide) (by decide) he (by simpa using ep) (by simpa using eq)
  rcases porq with rfl|rfl
  · have bound : q<19 := by by_contra! big;exact (by decide : ¬19^3<3^8) ((Nat.pow_le_pow_left big 3).trans_lt low)
    have low15 : 15≤q := by
      by_contra! bad
      exact (by decide : ¬3^17<14^7) (high.trans_le (Nat.pow_le_pow_left (show q≤14 by omega) 7))
    have q17 : q=17 := by interval_cases q <;> first | rfl | norm_num at hq
    subst q
    apply no_strict_cut (p:=3) (q:=17) (a:=8) (b:=3) (by decide) (by decide) (by decide) (by decide) he (by simpa using ep) (by simpa using eq)
    exact ⟨5,2,by decide⟩
  · have p2 : p=2 := by have := hp.two_le;omega
    subst p;norm_num at high

/-- A relation involving only the larger prime and the two (((sizes:ℚ)+1)/sizes) is
impossible once the smaller of the two valuation levels is at least three. -/
theorem no_q_relation (rank : type_of% @PriceTranscendence.valuation_minor) {p q a b : ℕ} {ε : ℝ} {i j k : ℤ}
    (hp : p.Prime) (hq : q.Prime) (pq : p<q) (ha : 0<a) (hb : 3≤b) (he : 0<ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) (ine : i≠0) :
    ((((a:ℚ)+1)/a))^i*((((b:ℚ)+1)/b))^j≠(q:ℚ)^k := by
  intro rel
  have b0 : 0<b := by omega
  have ba := (necessary_power_window hp.pos pq ha b0 he ep eq).1
  let α:=Real.log p/Real.log q
  have irr : Irrational α := irrational_prime_slope hp hq pq.ne
  have jr {n : ℕ} (hn : 0<n) : 0<(((n:ℚ)+1)/n) := by positivity
  have rx : (((((b:ℚ)+1)/b):ℚ):ℝ)^α=(((((a:ℚ)+1)/a):ℚ):ℝ) := by
    push_cast;exact level_image hp hq ep eq
  rw [mul_comm] at rel
  obtain ⟨qc,bc,ac⟩ := lifted hq.pos (jr b0) (jr ha)
    (show ∃ z:ℚ,(q:ℝ)^α=(z:ℝ) from ⟨p,by simpa [α] using prime_power_of_slope hp hq⟩) rx rel
  have bj : ∃ z:ℚ,(((b:ℝ)+1)/b)^((i:ℝ)*α)=(z:ℝ) := by simpa using bc
  have aj : ∃ z:ℚ,(((a:ℝ)+1)/a)^((i:ℝ)*α)=(z:ℝ) := by simpa using ac
  obtain ⟨q3,b3,a8⟩ := three_rational_images rank (irr.intCast_mul ine) hq (hp.two_le.trans_lt pq) hb ba qc bj aj
  subst a;subst b
  exact small_3_8 hp hq pq (Or.inr q3) he (by simpa using ep) (by simpa using eq)

theorem no_p_relation (rank : type_of% @PriceTranscendence.valuation_minor) {p q a b : ℕ} {ε : ℝ} {i j k : ℤ}
    (hp : p.Prime) (hq : q.Prime) (pq : p<q) (odd : 2<p) (ha : 0<a) (hb : 3≤b) (he : 0<ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) (jne : j≠0) :
    ((((a:ℚ)+1)/a))^i*((((b:ℚ)+1)/b))^j≠(p:ℚ)^k := by
  intro rel
  have b0 : 0<b := by omega
  have ba := (necessary_power_window hp.pos pq ha b0 he ep eq).1
  let α:=Real.log q/Real.log p
  have irr : Irrational α := irrational_prime_slope hq hp pq.ne.symm
  have jr {n : ℕ} (hn : 0<n) : 0<(((n:ℚ)+1)/n) := by positivity
  have rx : (((((a:ℚ)+1)/a):ℚ):ℝ)^α=(((((b:ℚ)+1)/b):ℚ):ℝ) := by
    push_cast;exact level_image hq hp eq ep
  obtain ⟨pc,ac,bc⟩ := lifted hp.pos (jr ha) (jr b0)
    (show ∃ z:ℚ,(p:ℝ)^α=(z:ℝ) from ⟨q,by simpa [α] using prime_power_of_slope hq hp⟩) rx rel
  have bj : ∃ z:ℚ,(((b:ℝ)+1)/b)^((j:ℝ)*α)=(z:ℝ) := by simpa using bc
  have aj : ∃ z:ℚ,(((a:ℝ)+1)/a)^((j:ℝ)*α)=(z:ℝ) := by simpa using ac
  obtain ⟨p3,b3,a8⟩ := three_rational_images rank (irr.intCast_mul jne) hp odd hb ba pc bj aj
  subst a;subst b
  exact small_3_8 hp hq pq (Or.inl p3) he (by simpa using ep) (by simpa using eq)
end OMA.R_oeis_a000705_R4.Dual


namespace OMA.R_oeis_a000705_R4.Dual
open OddRay

private theorem square_under_power (k : ℕ) (hk : 10≤k) : (k+1)^2≤2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2]
    nlinarith only [ih,Nat.mul_le_mul_left n (show 4≤n by omega), hn]

private theorem small_shape {q k : ℕ} (hq : q.Prime) (qt : 2<q) (h : k<10)
    (near : q+1=2^k ∨ q=2^k+1) :
    q=3 ∨ q=5 ∨ q=7 ∨ q=17 ∨ q=31 ∨ q=127 ∨ q=257 := by
  rcases near with near|near
  · interval_cases k <;> norm_num at near <;> first | omega | (obtain rfl : q=_ := Nat.succ.inj near; norm_num at * )
  · subst q;interval_cases k <;> norm_num at *

private theorem fermat_even {q k : ℕ} (hq : q.Prime) (qt : 3<q) (qf : q=2^k+1) : Even k := by
  by_contra no
  have odd : Odd k := Nat.not_even_iff_odd.mp no
  have dv : 3∣q := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [qf,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,show (2:ZMod 3) = -1 by decide,odd.neg_one_pow,neg_add_cancel]
  exact qt.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp dv)

theorem smaller_smooth_impossible {q a b k : ℕ} {ε : ℝ} (hq : q.Prime) (qt : 2<q)
    (ha : 0<a) (hb : 0<b) (he : 0<ε) (ep : (2:ℝ)^ε=((a:ℝ)+1)/a)
    (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) (shape : (a=q ∧ q+1=2^k) ∨ (a+1=q ∧ a=2^k)) : False := by
  have qf : q+1=2^k ∨ q=2^k+1 := by rcases shape with h|h <;> omega
  by_cases small : k<10
  · exact small_smooth_a (small_shape hq qt small qf) hb (by rcases shape with h|h <;> omega) he ep eq
  have sz := square_under_power k (by omega)
  have aBound : 2^k≤a+1 := by rcases shape with h|h <;> omega
  have lbQ : 2^(k-1)≤q := by
    have e : 2^k=2^(k-1)*2 := by nth_rw 1 [show k=k-1+1 by omega]; rw [pow_succ]
    have := Nat.one_le_pow (k-1) 2 (by decide)
    rcases qf with h|h <;> omega
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) Nat.prime_two.pos qt ha hb he (by simpa using ep) eq
  have lower : (k-1)*b<a := by
    by_contra! bad
    have h := Nat.pow_le_pow_right (by decide : 0<2) bad
    rw [pow_mul] at h
    exact (Nat.not_lt_of_ge (h.trans (Nat.pow_le_pow_left lbQ b))) lo
  have qUpper : q≤2^(k+1) := by rw [pow_succ];rcases qf with h|h <;> omega
  have width : k+1≤2*b+1 := by
    have l := up.trans_le (Nat.pow_le_pow_left qUpper (2*b+1))
    rw [←pow_mul] at l
    have idx : 2*a+1<(k+1)*(2*b+1) := by
      by_contra! bad
      exact l.not_ge (Nat.pow_le_pow_right (by decide : 0<2) bad)
    by_contra! bad
    have := Nat.mul_le_mul_left (k+1) (show 2*b+1≤k by omega)
    nlinarith only [idx,this,sz,aBound]
  have nine := Nat.mul_le_mul_right b (show 9≤k-1 by omega)
  have tight : 4*(2*b+1)≤a := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 10≤k by omega)
    norm_num at this;omega
  have height : q^1≤2^(2*b+1) := by simpa using qUpper.trans (Nat.pow_le_pow_right (by decide) width)
  have close : 4*(2*b+1)*Nat.dist (2^k) (q^1) ≤ min (2^k) (q^1) := by
    rcases shape with ⟨rfl,h⟩|⟨h,rfl⟩
    · simpa [←h,Nat.dist, min_eq_right (show a≤a+1 by omega)] using tight
    · rw [←h,pow_one];simpa [Nat.dist,min_eq_left] using tight
  obtain ⟨dir,less⟩ := near_power_direction (p:=2) (r:=k) Nat.prime_two hq qt ha hb he (by simpa using ep) eq (by decide) height close
  rcases qf with h|h
  · simp only [pow_one] at less;omega
  · have three : 3<q := by have := Nat.pow_le_pow_right (by decide : 0<2) (show 10≤k by omega);norm_num at this;omega
    obtain ⟨t,ht⟩ := fermat_even hq three h
    have ev : Even (k*(2*b+1)) := ⟨t*(2*b+1),by rw [ht];ring⟩
    rw [dir,one_mul] at ev
    obtain ⟨w,ew⟩ := ev;omega

/-- A centered denominator within one of twice a near power of two cannot
round to an integer when the exponent is small compared with q. -/
private theorem shifted_rounding {A B q k : ℕ} {L P : ℝ}
    (size : 200≤q) (blo : 2*q≤B+1) (bhi : B≤2*q+1)
    (pl : 69/100<P) (pu : P<7/10) (scale : 10*L≤B)
    (bracket₁ : 1≤((q:ℝ)+1)*P* |L-k|)
    (bracket₂ : ((q:ℝ)-1)*P* |L-k| ≤1)
    (err : 0<(B:ℝ)*L-A) (ub : 2*(B:ℝ)*((B:ℝ)*L-A)<L) : False := by
  have br : 2*(q:ℝ)≤B+1 := by exact_mod_cast blo
  have br' : (B:ℝ)≤2*q+1 := by exact_mod_cast bhi
  have qr : (200:ℝ)≤q := by exact_mod_cast size
  have oddP : 0<P := by linarith
  have pos : 0<(B:ℝ) := by linarith
  have sep : 0 < |L-k| := by
    by_contra! zero
    nlinarith only [bracket₁,mul_nonpos_of_nonneg_of_nonpos (show 0≤((q:ℝ)+1)*P by positivity) zero]
  have lb : 11/4<(B:ℝ)* |L-k| := by
    have h : 11/4*(((q:ℝ)+1)*P)<B := by
      nlinarith only [br,qr,mul_lt_mul_of_pos_left pu (show 0<(q:ℝ)+1 by positivity)]
    nlinarith only [bracket₁,mul_lt_mul_of_pos_right h sep]
  have high : (B:ℝ)* |L-k|<59/20 := by
    have h : (B:ℝ)<59/20*(((q:ℝ)-1)*P) := by
      nlinarith only [br',qr,mul_lt_mul_of_pos_left pl (show 0<(q:ℝ)-1 by linarith)]
    nlinarith only [bracket₂,mul_lt_mul_of_pos_right h sep]
  have frac : (B:ℝ)*L-A<1/20 := by
    apply lt_of_mul_lt_mul_left (a:=(B:ℝ)) _ pos.le
    linarith only [ub,scale]
  rcases le_total (k:ℝ) L with kl|lk
  · rw [abs_of_nonneg (sub_nonneg.mpr kl)] at lb high
    have lo : k*B+2<A := by exact_mod_cast (show (k:ℝ)*B+2<A by nlinarith only [lb,frac])
    have hi : A<k*B+3 := by exact_mod_cast (show (A:ℝ)<k*B+3 by nlinarith only [high,err])
    omega
  · rw [abs_of_nonpos (sub_nonpos.mpr lk)] at lb high
    have lo : A+2<k*B := by exact_mod_cast (show (A:ℝ)+2<k*B by nlinarith only [lb,err])
    have hi : k*B<A+3 := by exact_mod_cast (show (k:ℝ)*B<A+3 by nlinarith only [high,frac])
    omega

end OMA.R_oeis_a000705_R4.Dual

namespace OMA.R_oeis_a000705_R4.Dual
open OddRay

private theorem log_neighbors {q u : ℕ} (hq : 0<q) (hu : 0<u)
    (near : q+1=u ∨ q=u+1) :
    1≤((q:ℝ)+1)* |Real.log (q:ℝ)-Real.log (u:ℝ)| ∧
    ((q:ℝ)-1)* |Real.log (q:ℝ)-Real.log (u:ℝ)| ≤1 := by
  have both {x y : ℝ} (hx : 0<x) (e : y=x+1) :
      1≤y*(Real.log y-Real.log x) ∧ x*(Real.log y-Real.log x)≤1 := by
    have hy : 0<y := by linarith
    have low := Real.log_le_sub_one_of_pos (div_pos hx hy)
    have high := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hx.ne' hy.ne'] at low
    rw [Real.log_div hy.ne' hx.ne'] at high
    have lo := mul_le_mul_of_nonneg_right low hy.le
    have hi := mul_le_mul_of_nonneg_right high hx.le
    simp only [sub_mul,div_mul_cancel₀ _ hy.ne',one_mul] at lo
    simp only [sub_mul,div_mul_cancel₀ _ hx.ne',one_mul] at hi
    constructor <;> nlinarith only [lo,hi,e]
  have qr : 0<(q:ℝ) := by positivity
  have ur : 0<(u:ℝ) := by positivity
  rcases near with e|e
  · have eqr : (u:ℝ)=q+1 := by exact_mod_cast e.symm
    have gap := both qr eqr
    have pos : 0≤Real.log (u:ℝ)-Real.log (q:ℝ) := sub_nonneg.mpr (Real.log_le_log qr (by linarith))
    rw [abs_of_nonpos (by linarith : Real.log (q:ℝ)-Real.log (u:ℝ)≤0)]
    constructor <;> nlinarith only [gap.1,gap.2,pos,congrArg (fun t:ℝ => t*(Real.log (u:ℝ)-Real.log (q:ℝ))) eqr]
  · have eqr : (q:ℝ)=u+1 := by exact_mod_cast e
    have gap := both ur eqr
    have pos : 0≤Real.log (q:ℝ)-Real.log (u:ℝ) := sub_nonneg.mpr (Real.log_le_log ur (by linarith))
    rw [abs_of_nonneg pos]
    constructor <;> nlinarith only [gap.1,gap.2,pos,congrArg (fun t:ℝ => t*(Real.log (q:ℝ)-Real.log (u:ℝ))) eqr]

theorem larger_smooth_impossible {q a b k : ℕ} {ε : ℝ} (hq : q.Prime) (qt : 2<q)
    (ha : 0<a) (hb : 0<b) (he : 0<ε) (ep : (2:ℝ)^ε=((a:ℝ)+1)/a)
    (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) (shape : (b=q ∧ q+1=2^k) ∨ (b+1=q ∧ b=2^k)) : False := by
  have qf : q+1=2^k ∨ q=2^k+1 := by rcases shape with h|h <;> omega
  by_cases small : k<10
  · exact small_smooth_b (small_shape hq qt small qf) ha (by rcases shape with h|h <;> omega) he ep eq
  let L:=Real.log (q:ℝ)/Real.log 2
  let A:=2*a+1
  let B:=2*b+1
  have size : 200≤q := by
    have m := Nat.pow_le_pow_right (by decide : 0<2) (show 10≤k by omega)
    norm_num at m;rcases qf with h|h <;> omega
  have blo : 2*q≤B+1 := by dsimp [B];rcases shape with h|h <;> omega
  have bhi : B≤2*q+1 := by dsimp [B];rcases shape with h|h <;> omega
  have hP : 0<Real.log 2 := Real.log_pos (by norm_num)
  have lp : L*Real.log 2=Real.log (q:ℝ) := div_mul_cancel₀ _ hP.ne'
  have powL : Real.log ((2^k:ℕ):ℝ)=(k:ℝ)*Real.log 2 := by simp [Real.log_pow]
  have diff : |Real.log (q:ℝ)-Real.log ((2^k:ℕ):ℝ)|=Real.log 2* |L-k| := by
    rw [powL,←lp,←sub_mul,abs_mul,abs_of_pos hP,mul_comm]
  have bounds := log_neighbors hq.pos (pow_pos (by decide : 0<2) k) qf
  rw [diff] at bounds
  have ku : q≤2^(k+1) := by rw [pow_succ];rcases qf with h|h <;> omega
  have logb := Real.log_le_log (by exact_mod_cast hq.pos : 0<(q:ℝ)) (by exact_mod_cast ku : (q:ℝ)≤(2:ℝ)^(k+1))
  rw [Real.log_pow] at logb
  have Lbound : L≤k+1 := by
    apply le_of_mul_le_mul_right (a:=Real.log 2) _ hP
    rw [lp];push_cast at logb; exact logb
  have sq := square_under_power k (by omega)
  have scale : 10*L≤B := by
    have kBound : 10*(k+1)≤B := by
      have pp : 2^k≤q+1 := by rcases qf with h|h <;> omega
      nlinarith only [sq,pp,blo,show 10≤k by omega,Nat.mul_le_mul_right (k+1) (show 10≤k+1 by omega),show (k+1)*(k+1)=(k+1)^2 by ring,size]
    have r : 10*((k:ℝ)+1)≤B := by exact_mod_cast kBound
    linarith
  have ba := (necessary_power_window (p:=2) Nat.prime_two.pos qt ha hb he (by simpa using ep) eq).1
  have logs := log_ratio_of_ties (p:=2) (by norm_num) (by exact_mod_cast hq.pos)
    (by exact_mod_cast ha) (by exact_mod_cast hb) ep eq
  have ce := centered_error (by exact_mod_cast hb : 1≤(b:ℝ)) (by exact_mod_cast ba) logs
  apply shifted_rounding (A:=A) (L:=L) (P:=Real.log 2) (k:=k) size blo bhi
    (by linarith [Real.log_two_gt_d9]) (by linarith [Real.log_two_lt_d9]) scale
  · simpa [mul_assoc] using bounds.1
  · simpa [mul_assoc] using bounds.2
  · simpa [A,B,L] using ce.1
  · simpa [A,B,L] using ce.2

theorem individual_outside {p q a b : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime)
    (pq : p < q) (ha : 0<a) (hb : 0<b) (he : 0<ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) :
    (∃ r : ℕ, r.Prime ∧ r≠p ∧ r≠q ∧ r∣a*(a+1)) ∧
    (1<b → ∃ r : ℕ, r.Prime ∧ r≠p ∧ r≠q ∧ r∣b*(b+1)) := by
  have outside {n : ℕ} (hs : n=a ∨ n=b) (hn : 2≤n) : ∃ r : ℕ, r.Prime ∧ r≠p ∧ r≠q ∧ r∣n*(n+1) := by
    by_cases pp : p=2
    · subst p
      by_contra! miss
      have supp : ∀ r : ℕ, r.Prime → r∣n*(n+1) → r=2 ∨ r=q := by
        intro r hr d
        by_contra! no
        exact miss r hr no.1 no.2 d
      rcases SmoothNeighbors.smooth_pair hq pq hn supp with ⟨nq,k,ef⟩|⟨nq,k,ef⟩|⟨q3,n8⟩
      · rcases hs with rfl|rfl
        · exact smaller_smooth_impossible hq pq ha hb he (by simpa using ep) eq (Or.inl ⟨nq,nq ▸ ef⟩)
        · exact larger_smooth_impossible hq pq ha hb he (by simpa using ep) eq (Or.inl ⟨nq,nq ▸ ef⟩)
      · rcases hs with rfl|rfl
        · exact smaller_smooth_impossible hq pq ha hb he (by simpa using ep) eq (Or.inr ⟨nq,ef⟩)
        · exact larger_smooth_impossible hq pq ha hb he (by simpa using ep) eq (Or.inr ⟨nq,ef⟩)
      · subst q;rcases hs with rfl|rfl
        · exact small_smooth_a (Or.inl rfl) hb (Or.inr (Or.inr ⟨rfl,n8⟩)) he (by simpa using ep) (by simpa using eq)
        · exact small_smooth_b (Or.inl rfl) ha (Or.inr (Or.inr ⟨rfl,n8⟩)) he (by simpa using ep) (by simpa using eq)
    · refine ⟨2,Nat.prime_two,Ne.symm pp,(hp.two_le.trans_lt pq).ne,?_⟩
      rcases Nat.even_or_odd n with ⟨c,e⟩|⟨c,e⟩
      · apply dvd_mul_of_dvd_left (show 2∣n by omega)
      · apply dvd_mul_of_dvd_right (show 2∣n+1 by omega)
  have ba := (necessary_power_window hp.pos pq ha hb he ep eq).1
  exact ⟨outside (Or.inl rfl) (by omega),fun h => outside (Or.inr rfl) h⟩
end OMA.R_oeis_a000705_R4.Dual

namespace OMA.R_oeis_a000705_R4.Dual

theorem joint_logs (x y : ℚ) (hx : 0 < x) (hy : 0 < y) (i j : ℤ) :
    Real.log ((↑(x^i*y^j) : ℝ)) = (i:ℝ)*Real.log (x:ℝ) + (j:ℝ)*Real.log (y:ℝ) := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  push_cast
  rw [Real.log_mul (zpow_ne_zero _ hx'.ne') (zpow_ne_zero _ hy'.ne'), Real.log_zpow, Real.log_zpow]
private theorem log_ratio_bounds {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    |x-y|  ≤ max x y* |Real.log x-Real.log y| := by
  have lower {X Y : ℝ} (PX : 0<X) (PY : 0<Y) : Y-X≤Y*(Real.log Y-Real.log X) := by
    have h := Real.log_le_sub_one_of_pos (div_pos PX PY)
    rw [Real.log_div PX.ne' PY.ne'] at h
    have e := mul_le_mul_of_nonneg_right h PY.le
    simp only [sub_mul,div_mul_cancel₀ _ PY.ne',one_mul] at e
    linarith
  rcases le_total x y with h|h
  · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx h))]
    linarith only [lower hx hy]
  · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy h))]
    exact lower hy hx

/-- A multiplicative dependency of the two (((fractions:ℚ)+1)/fractions) forces an
explicitly short linear form in log p and log q. The bound is on exact
integer powers and can be screened by integer arithmetic. -/
theorem dependent_power_gap {p q a b : ℕ} {i j k l : ℤ}
    (hp : p.Prime) (hq : q.Prime) (ba : b≤a) (hb : 0<b)
    (rel : ((((a:ℚ)+1)/a))^i*((((b:ℚ)+1)/b))^j=(p:ℚ)^k*(q:ℚ)^l)
    (substantial : 2*(i.natAbs+j.natAbs)≤b)
    (nonzero : k≠0 ∨ l≠0) :
    k*l<0 ∧ b*Nat.dist (p^k.natAbs) (q^l.natAbs) ≤
      (i.natAbs+j.natAbs)*max (p^k.natAbs) (q^l.natAbs) := by
  have a0 := hb.trans_le ba
  have ar : 0<(a:ℝ) := by exact_mod_cast a0
  have br : 0<(b:ℝ) := by exact_mod_cast hb
  have P : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have Q : 0<(q:ℝ) := by exact_mod_cast hq.pos
  have bounds {n : ℕ} (hn : 0<n) (bn : b≤n) :
      0≤Real.log (((((n:ℚ)+1)/n):ℚ):ℝ) ∧ (b:ℝ)*Real.log (((((n:ℚ)+1)/n):ℚ):ℝ)≤1 := by
    have nr : 0<(n:ℝ) := by exact_mod_cast hn
    have je : (((((n:ℚ)+1)/n):ℚ):ℝ)=((n:ℝ)+1)/n := by simp
    have pos : 0≤Real.log (((((n:ℚ)+1)/n):ℚ):ℝ) := by rw [je]; apply Real.log_nonneg; rw [le_div_iff₀ nr];linarith
    refine ⟨pos,?_⟩
    have h := Real.log_le_sub_one_of_pos (show 0<((n:ℝ)+1)/n by positivity)
    have h' := mul_le_mul_of_nonneg_right h nr.le
    simp only [sub_mul,div_mul_cancel₀ _ nr.ne',one_mul] at h'
    rw [←je] at h'
    have r : (b:ℝ)≤n := by exact_mod_cast bn
    linarith only [h',mul_le_mul_of_nonneg_right r pos]
  have ab := bounds a0 ba
  have bb := bounds hb le_rfl
  have az : 0<(((a:ℚ)+1)/a) := by positivity
  have bz : 0<(((b:ℚ)+1)/b) := by positivity
  have pp : 0<(p:ℚ) := by exact_mod_cast hp.pos
  have qq : 0<(q:ℚ) := by exact_mod_cast hq.pos
  have lg : (i:ℝ)*Real.log ((((a:ℚ)+1)/a):ℚ)+(j:ℝ)*Real.log ((((b:ℚ)+1)/b):ℚ)=(k:ℝ)*Real.log p+(l:ℝ)*Real.log q := by
    calc
      _ = Real.log ((↑(((((a:ℚ)+1)/a))^i*((((b:ℚ)+1)/b))^j)):ℝ) := (joint_logs _ _ az bz i j).symm
      _ = _ := by rw [rel,joint_logs _ _ pp qq];push_cast;rfl
  have absum := abs_add_le ((i:ℝ)*Real.log ((((a:ℚ)+1)/a):ℚ)) ((j:ℝ)*Real.log ((((b:ℚ)+1)/b):ℚ))
  rw [lg,abs_mul,abs_mul,abs_of_nonneg ab.1,abs_of_nonneg bb.1] at absum
  have cut : (b:ℝ)* |(k:ℝ)*Real.log p+(l:ℝ)*Real.log q| ≤ |(i:ℝ)| + |(j:ℝ)| := by
    nlinarith only [mul_le_mul_of_nonneg_left absum br.le,mul_le_mul_of_nonneg_left ab.2 (abs_nonneg (i:ℝ)),mul_le_mul_of_nonneg_left bb.2 (abs_nonneg (j:ℝ))]
  have ib : ((i.natAbs:ℕ):ℝ)=|(i:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have jb : ((j.natAbs:ℕ):ℝ)=|(j:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have kb : ((k.natAbs:ℕ):ℝ)=|(k:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have lb : ((l.natAbs:ℕ):ℝ)=|(l:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have width : 2*(|(i:ℝ)| + |(j:ℝ)|)≤b := by rw [←ib,←jb];exact_mod_cast substantial
  have half : |(k:ℝ)*Real.log p+(l:ℝ)*Real.log q| ≤1/2 := by
    apply le_of_mul_le_mul_left (a:=(b:ℝ)) _ br
    linarith
  have pL : 1/2<Real.log p := by linarith [Real.log_two_gt_d9,Real.log_le_log (by norm_num : 0<(2:ℝ)) (by exact_mod_cast hp.two_le : (2:ℝ)≤p)]
  have qL : 1/2<Real.log q := by linarith [Real.log_two_gt_d9,Real.log_le_log (by norm_num : 0<(2:ℝ)) (by exact_mod_cast hq.two_le : (2:ℝ)≤q)]
  have sums {k l : ℤ} (sk : 0≤k) (sl : 0≤l) (ne : k≠0 ∨ l≠0) :
      1/2<(k:ℝ)*Real.log p+(l:ℝ)*Real.log q := by
    have sk' : (0:ℝ)≤k := by exact_mod_cast sk
    have sl' : (0:ℝ)≤l := by exact_mod_cast sl
    rcases ne with ne|ne
    · have k' : (1:ℝ)≤k := by exact_mod_cast (show (1:ℤ)≤k by omega)
      nlinarith only [pL,mul_nonneg sl' (le_of_lt (show 0<Real.log q by linarith)),mul_le_mul_of_nonneg_right k' (le_of_lt (show 0<Real.log p by linarith))]
    · have l' : (1:ℝ)≤l := by exact_mod_cast (show (1:ℤ)≤l by omega)
      nlinarith only [qL,mul_nonneg sk' (le_of_lt (show 0<Real.log p by linarith)),mul_le_mul_of_nonneg_right l' (le_of_lt (show 0<Real.log q by linarith))]
  have sign : k*l<0 := by
    by_contra! h
    rcases (mul_nonneg_iff.mp h) with ⟨sk,sl⟩|⟨sk,sl⟩
    · linarith only [sums sk sl nonzero,(abs_le.mp half).2]
    · have z := sums (neg_nonneg.mpr sk) (neg_nonneg.mpr sl) (show -k≠0 ∨ -l≠0 by omega)
      push_cast at z;linarith only [z,(abs_le.mp half).1]
  have dif : |Real.log ((p:ℝ)^k.natAbs)-Real.log ((q:ℝ)^l.natAbs)| =
      |(k:ℝ)*Real.log p+(l:ℝ)*Real.log q| := by
    rw [Real.log_pow,Real.log_pow,kb,lb]
    rcases mul_neg_iff.mp sign with ⟨sk,sl⟩|⟨sk,sl⟩
    · rw [abs_of_pos (by exact_mod_cast sk : (0:ℝ)<k),abs_of_neg (by exact_mod_cast sl : (l:ℝ)<0)];ring_nf
    · rw [abs_of_neg (by exact_mod_cast sk : (k:ℝ)<0),abs_of_pos (by exact_mod_cast sl : (0:ℝ)<l)]
      rw [←abs_neg ((k:ℝ)*Real.log p+(l:ℝ)*Real.log q)];congr 1;ring
  let x:=p^k.natAbs
  let y:=q^l.natAbs
  have x0 : (0:ℝ)<x := by exact_mod_cast (pow_pos hp.pos k.natAbs)
  have y0 : (0:ℝ)<y := by exact_mod_cast (pow_pos hq.pos l.natAbs)
  have h := log_ratio_bounds x0 y0
  have logeq : |Real.log (x:ℝ)-Real.log (y:ℝ)|=|(k:ℝ)*Real.log p+(l:ℝ)*Real.log q| := by simpa [x,y] using dif
  rw [logeq] at h
  have zz : (b:ℝ)* |(x:ℝ)-y| ≤(|(i:ℝ)| + |(j:ℝ)|)*max (x:ℝ) (y:ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_left h br.le,mul_le_mul_of_nonneg_right cut (le_trans x0.le (le_max_left (x:ℝ) (y:ℝ)))]
  refine ⟨sign,?_⟩
  rw [←ib,←jb] at zz
  rcases le_total x y with xy|yx
  · rw [Nat.dist_eq_sub_of_le xy,max_eq_right xy]
    have r : (x:ℝ)≤y := by exact_mod_cast xy
    rw [abs_of_nonpos (sub_nonpos.mpr r),max_eq_right r,neg_sub] at zz
    exact_mod_cast (show (b:ℝ)*((y-x:ℕ):ℝ)≤(i.natAbs+j.natAbs)*(y:ℝ) by rw [Nat.cast_sub xy];exact zz)
  · rw [Nat.dist_eq_sub_of_le_right yx,max_eq_left yx]
    have r : (y:ℝ)≤x := by exact_mod_cast yx
    rw [abs_of_nonneg (sub_nonneg.mpr r),max_eq_left r] at zz
    exact_mod_cast (show (b:ℝ)*((x-y:ℕ):ℝ)≤(i.natAbs+j.natAbs)*(x:ℝ) by rw [Nat.cast_sub yx];exact zz)
end OMA.R_oeis_a000705_R4.Dual


namespace OMA.R_oeis_a000705_R4.Dual
open UnitNeighbors FreshPrimes

/-- Strip the rational 2-adic coordinate of a relation, retaining the two
odd parts of each adjacent pair as a reduced positive fraction. -/
theorem stripped_relation {a b : ℕ} {i j k : ℤ} (ha : 0<a) (hb : 0<b)
    (rel : ((((a:ℚ)+1)/a))^i*((((b:ℚ)+1)/b))^j=(2:ℚ)^k) :
    (((ordCompl[2] (a+1):ℕ):ℚ)/(ordCompl[2] a:ℕ))^i *
    (((ordCompl[2] (b+1):ℕ):ℚ)/(ordCompl[2] b:ℕ))^j=1 := by
  let f (x:ℚ) := x/(2:ℚ)^(padicValRat 2 x)
  have mul {x y : ℚ} (hx : x≠0) (hy : y≠0) : f (x*y)=f x*f y := by
    simp only [f,padicValRat.mul hx hy,zpow_add₀ (by decide : (2:ℚ)≠0)]
    ring
  have zp (x:ℚ) (v:ℤ) : f (x^v)=(f x)^v := by
    simp only [f,padicValRat.zpow,div_zpow,←zpow_mul];rw [mul_comm]
  have quotient {x y : ℚ} (hx : x≠0) (hy : y≠0) : f (x/y)=f x/f y := by
    simp only [f,padicValRat.div hx hy,zpow_sub₀ (by decide : (2:ℚ)≠0)]
    field_simp
  have nat (t:ℕ) : f (t:ℚ) = ((ordCompl[2] t:ℕ):ℚ) := by
    dsimp [f]
    rw [padicValRat.of_nat, zpow_natCast,←Nat.factorization_def _ Nat.prime_two]
    apply (div_eq_iff (by positivity)).mpr
    exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self t 2).symm.trans (Nat.mul_comm _ _)
  have jr {t:ℕ} (ht : 0<t) : f ((((t:ℚ)+1)/t))=((ordCompl[2] (t+1):ℕ):ℚ)/(ordCompl[2] t:ℕ) := by
    rw [←Nat.cast_add_one,quotient (by positivity) (by positivity),nat,nat]
  have ar : 0<(((a:ℚ)+1)/a) := by positivity
  have br : 0<(((b:ℚ)+1)/b) := by positivity
  have z := congrArg f rel
  rw [mul (zpow_ne_zero _ ar.ne') (zpow_ne_zero _ br.ne'),zp,zp,zp,jr ha,jr hb] at z
  simpa [f,show padicValRat 2 (2:ℚ)=1 from padicValRat.self (by decide)] using z

private theorem oriented {n : ℕ} (hn : 2≤n) :
    ∃ o e : ℕ, 1<o ∧ 0<e ∧ ¬2∣o ∧ 2∣e ∧
      ((o=n ∧ e=n+1) ∨ (o=n+1 ∧ e=n)) ∧
      0<ordCompl[2] e ∧ ordCompl[2] e<o ∧ o.Coprime (ordCompl[2] e) ∧
      ∀ i : ℤ, i≠0 → ∃ u : ℤ, u≠0 ∧
      (((ordCompl[2] (n+1):ℕ):ℚ)/(ordCompl[2] n:ℕ))^i =
        ((o:ℚ)/(ordCompl[2] e:ℕ))^u := by
  have aux {o e : ℕ} (he : 0<e) (ho : 1<o) (ed : 2∣e) (cop : o.Coprime e)
      (le : e≤o+1) : 0<ordCompl[2] e ∧ ordCompl[2] e<o ∧ o.Coprime (ordCompl[2] e) := by
    have f := Nat.le_of_dvd (Nat.ordProj_pos e 2) (Nat.dvd_ordProj_of_dvd he.ne' Nat.prime_two ed)
    have sm : 2*ordCompl[2] e≤e := by simpa only [Nat.ordProj_mul_ordCompl_eq_self] using Nat.mul_le_mul_right (ordCompl[2] e) f
    exact ⟨Nat.ordCompl_pos _ he.ne',by omega,cop.coprime_dvd_right (Nat.ordCompl_dvd _ _)⟩
  by_cases ev : 2∣n
  · have od : ¬2∣n+1 := by omega
    have prop := aux (by omega : 0<n) (by omega : 1<n+1) ev (by simp) (by omega)
    refine ⟨n+1,n,by omega,by omega,od,ev,Or.inr ⟨rfl,rfl⟩,prop.1,prop.2.1,prop.2.2,?_⟩
    intro i ne
    exact ⟨i,ne,by rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr od)]⟩
  · have ed : 2∣n+1 := by omega
    have prop := aux (Nat.succ_pos n) hn ed (by simp) le_rfl
    refine ⟨n,n+1,hn,Nat.succ_pos n,ev,ed,Or.inl ⟨rfl,rfl⟩,prop.1,prop.2.1,prop.2.2,?_⟩
    intro i ne
    exact ⟨-i,neg_ne_zero.mpr ne,by rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr ev),zpow_neg,←inv_zpow,inv_div]⟩

private theorem abs_power_eq {x y : ℚ} {i j : ℤ} (hx : 1<x) (hy : 1<y) (hi : i≠0) (hj : j≠0)
    (rel : x^i*y^j=1) : x^i.natAbs=y^j.natAbs := by
  have x0 : 0<x := by linarith
  have y0 : 0<y := by linarith
  have eq : x^i=y^(-j) := by rw [zpow_neg,←one_div,eq_div_iff (zpow_ne_zero _ y0.ne')];exact rel
  have same : 0 < i ↔ 0< -j := by rw [←one_lt_zpow_iff_right₀ hx,←one_lt_zpow_iff_right₀ hy,eq]
  by_cases pos : 0 < i
  · have neg := same.mp pos
    have ia : (i.natAbs:ℤ)=i := Int.natAbs_of_nonneg pos.le
    have ja : (j.natAbs:ℤ)= -j := by rw [Int.natCast_natAbs,abs_of_nonpos (by omega)]
    simpa only [←zpow_natCast,ia,ja] using (show x^(i.natAbs:ℤ)=y^(j.natAbs:ℤ) by rw [ia,ja,eq])
  · have pos' : 0<j := by have := mt same.mpr pos;omega
    have ia : (i.natAbs:ℤ)= -i := by rw [Int.natCast_natAbs,abs_of_nonpos (by omega)]
    have ja : (j.natAbs:ℤ)=j := Int.natAbs_of_nonneg pos'.le
    rw [←zpow_natCast,←zpow_natCast,ia,ja,zpow_neg,eq,zpow_neg,inv_inv]

private theorem eq_coordinates {x y u v h k : ℕ} (hx : x.Coprime y) (hu : u.Coprime v)
    (hy : 0<y) (hv : 0<v) (xx : 0<x)
    (e : ((x:ℚ)/y)^h=((u:ℚ)/v)^k) : x^h=u^k ∧ y^h=v^k := by
  rw [div_pow,div_pow,div_eq_div_iff (by positivity) (by positivity)] at e
  have cross : x^h*v^k=u^k*y^h := by exact_mod_cast e
  have cp := (hx.pow_left h).pow_right h
  have cq := (hu.pow_left k).pow_right k
  have eq : x^h=u^k := Nat.dvd_antisymm (cp.dvd_of_dvd_mul_right ⟨v^k,cross.symm⟩)
    (cq.dvd_of_dvd_mul_right ⟨y^h,cross⟩)
  refine ⟨eq,?_⟩
  rw [←eq] at cross
  exact (Nat.eq_of_mul_eq_mul_left (pow_pos xx h) cross).symm

/-- A dependency with 2 forces the odd endpoints and the odd parts of the
even endpoints to be powers in exactly the same positive ratio. -/
theorem same_odd_ray {a b : ℕ} {i j k : ℤ} (ha : 2≤a) (hb : 2≤b) (hi : i≠0) (hj : j≠0)
    (rel : ((((a:ℚ)+1)/a))^i*((((b:ℚ)+1)/b))^j=(2:ℚ)^k) :
    ∃ A E B F u v : ℕ, ¬2∣A ∧ ¬2∣B ∧ 2∣E ∧ 2∣F ∧
    ((A=a ∧ E=a+1) ∨ (A=a+1 ∧ E=a)) ∧ ((B=b ∧ F=b+1) ∨ (B=b+1 ∧ F=b)) ∧
    0<u ∧ 0<v ∧ A^u=B^v ∧ (ordCompl[2] E)^u=(ordCompl[2] F)^v := by
  obtain ⟨A,E,hA,_,oddA,evenE,shapeA,zA,ltA,cA,pA⟩ := oriented ha
  obtain ⟨B,F,hB,_,oddB,evenF,shapeB,zB,ltB,cB,pB⟩ := oriented hb
  obtain ⟨u,hu,eu⟩ := pA i hi
  obtain ⟨v,hv,ev⟩ := pB j hj
  have e := stripped_relation (by omega : 0<a) (by omega : 0<b) rel
  rw [eu,ev] at e
  have large {n d : ℕ} (hd : 0<d) (lt : d<n) : 1<(n:ℚ)/d := by
    rw [lt_div_iff₀ (by exact_mod_cast hd),one_mul];exact_mod_cast lt
  have cut := abs_power_eq (large zA ltA) (large zB ltB) hu hv e
  have sides := eq_coordinates cA cB zA zB (by omega) cut
  exact ⟨A,E,B,F,u.natAbs,v.natAbs,oddA,oddB,evenE,evenF,shapeA,shapeB,Int.natAbs_pos.mpr hu,Int.natAbs_pos.mpr hv,sides⟩
end OMA.R_oeis_a000705_R4.Dual

namespace OMA.R_oeis_a000705_R4.Dual
open UnitNeighbors FreshPrimes

private theorem odd_neighbor_parts {n : ℕ} (hn : 0<n)
    (e : ordCompl[2] n=ordCompl[2] (n+2)) : n≤2 := by
  have d := Nat.ordCompl_dvd n 2
  have f := Nat.ordCompl_dvd (n+2) 2
  rw [←e] at f
  have d2 : ordCompl[2] n∣2 := (Nat.dvd_add_iff_right d).mpr f
  have one : ordCompl[2] n=1 := ((Nat.dvd_prime Nat.prime_two).mp d2).resolve_right (by
    intro eq
    exact Nat.not_dvd_ordCompl Nat.prime_two hn.ne' (show 2∣ordCompl[2] n by rw [eq]))
  have left := Nat.ordProj_mul_ordCompl_eq_self n 2
  have right := Nat.ordProj_mul_ordCompl_eq_self (n+2) 2
  rw [one,mul_one] at left
  rw [←e,one,mul_one] at right
  exact SmoothNeighbors.neighboring_even_powers left.symm right.symm

private theorem odd_square {A B E F u v : ℕ} (hb : 1<B) (hp : 0<u)
    (Aeq : A=B^2) (minus : E+1=A) (shape : F=B+1 ∨ F+1=B)
    (r : A^u=B^v) (t : (ordCompl[2] E)^u=(ordCompl[2] F)^v) : B≤3 := by
  have vu : 2*u=v := Nat.pow_right_injective hb (by change B^(2*u)=B^v;rw [pow_mul,←Aeq,r])
  have t' : ordCompl[2] E = (ordCompl[2] F)^2 := Nat.pow_left_injective hp.ne' (by change (ordCompl[2] E)^u=((ordCompl[2] F)^2)^u;rw [←pow_mul,vu,t])
  have bm : B-1+1=B := by omega
  have fac : E=(B-1)*(B+1) := by nlinarith only [minus,Aeq,congrArg (fun n:ℕ => n*(B+1)) bm]
  rw [fac,Nat.ordCompl_mul,pow_two] at t'
  let X:=ordCompl[2] (B-1)
  let Y:=ordCompl[2] (B+1)
  have xx : 0<X := Nat.ordCompl_pos _ (by omega)
  have yy : 0<Y := Nat.ordCompl_pos _ (by omega)
  have eq : X=Y := by
    rcases shape with h|h
    · subst F;exact Nat.eq_of_mul_eq_mul_right yy t'
    · have feq : F=B-1 := by omega
      rw [feq] at t'
      exact (Nat.eq_of_mul_eq_mul_left xx t').symm
  have e : ordCompl[2] (B-1)=ordCompl[2] ((B-1)+2) := by simpa [X,Y,show B-1+2=B+1 by omega] using eq
  have := odd_neighbor_parts (by omega : 0<B-1) e
  omega

/-- For levels at least three the only two distinct unit-neighbor
fractions dependent modulo powers of two are 4/3 and 9/8. -/
theorem two_dependence_class {a b : ℕ} {i j k : ℤ} (hb : 3≤b) (ba : b<a)
    (hi : i≠0) (hj : j≠0) (rel : ((((a:ℚ)+1)/a))^i*((((b:ℚ)+1)/b))^j=(2:ℚ)^k) : b=3 ∧ a=8 := by
  obtain ⟨A,E,B,F,u,v,oddA,oddB,evenE,evenF,sa,sb,pu,pv,c1,c2⟩ :=
    same_odd_ray (by omega) (by omega) hi hj rel
  have hB : 1<B := by rcases sb with h|h <;> omega
  have bA : B≤A := by rcases sa with h|h <;> rcases sb with h'|h' <;> omega
  rcases bA.eq_or_lt with same|ba'
  · subst A
    have uv := Nat.pow_right_injective hB c1
    rw [uv] at c2
    have e := Nat.pow_left_injective pv.ne' c2
    have h : F=b ∧ E=b+2 := by rcases sa with h|h <;> rcases sb with h'|h' <;> omega
    rw [h.1,h.2] at e
    have := odd_neighbor_parts (by omega : 0<b) e.symm
    omega
  obtain ⟨x,h,k,hx,hh,hk,bx,ax⟩ := common_powers (by omega) ba' pu pv c1
  have xne : x≠2 := by
    intro eq
    apply oddB
    rw [bx,eq];exact dvd_pow_self _ hh.ne'
  have inc (r : ℕ) (hr : r.Prime) (d : r∣E) : r∣F := by
    by_cases eq : r=2
    · simpa [eq] using evenF
    have e := Nat.dvd_ordCompl_of_dvd_not_dvd (p:=2) d (by
      intro hit
      exact eq (((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp hit).symm))
    have f : r∣(ordCompl[2] F)^v := c2 ▸ (e.trans (dvd_pow_self _ pu.ne'))
    exact (hr.dvd_of_dvd_pow f).trans (Nat.ordCompl_dvd _ _)
  have ms : (E=A+1 ∨ E+1=A) ∧ (F=B+1 ∨ F+1=B) := by
    constructor
    · rcases sa with h|h <;> omega
    · rcases sb with h|h <;> omega
  have sq : E+1=A ∧ A=B^2 := by
    rcases ms.1 with e|e <;> rcases ms.2 with f|f
    · have t := shared_plus hx hh hk (fun r hr d => by rw [←bx,←f];apply inc r hr;simpa [e,ax] using d)
      exact (xne t.1).elim
    · have bf : B-1=F := by omega
      have t := smaller_minus hx hh hk (fun r hr d => by rw [←bx,bf];apply inc r hr;simpa [e,ax] using d)
      exact (xne t.1).elim
    · have ae : A-1=E := by omega
      have t := smaller_plus hx hh hk (fun r hr d => by rw [←bx,←f];apply inc r hr;simpa only [←ax,ae] using d)
      have dbl := t.resolve_right (fun bad => xne bad.1)
      exact ⟨e,by rw [ax,bx,dbl,mul_comm 2,pow_mul]⟩
    · have ae : A-1=E := by omega
      have bf : B-1=F := by omega
      obtain ⟨k2,h1⟩ := shared_minus hx hh hk (fun r hr d => by rw [←bx,bf];apply inc r hr;simpa only [←ax,ae] using d)
      exact ⟨e,by rw [ax,bx,k2,h1,pow_one]⟩
  have small := odd_square hB pu sq.2 sq.1 ms.2 c1 c2
  have b3 : B=3 ∧ b=3 := by rcases sb with u|u <;> omega
  have A9 : A=9 := by rw [sq.2,b3.1];decide
  exact ⟨b3.2,by rcases sa with h|h <;> omega⟩

theorem no_two_relation {q a b : ℕ} {ε : ℝ} {i j k : ℤ}
    (hq : q.Prime) (qt : 2<q) (ha : 0<a) (hb : 3≤b) (he : 0<ε)
    (ep : (2:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (hi : i≠0) (hj : j≠0) : ((((a:ℚ)+1)/a))^i*((((b:ℚ)+1)/b))^j≠(2:ℚ)^k := by
  intro rel
  have ba := (necessary_power_window (p:=2) Nat.prime_two.pos qt ha (by omega) he (by simpa using ep) eq).1
  obtain ⟨rfl,rfl⟩ := two_dependence_class hb ba hi hj rel
  obtain ⟨_,lo,up⟩ := necessary_power_window (p:=2) (a:=8) (b:=3) Nat.prime_two.pos qt (by decide) (by decide) he (by simpa using ep) (by simpa using eq)
  have q6 : q≤6 := by by_contra! bad;exact (by decide : ¬7^3<2^8) ((Nat.pow_le_pow_left bad 3).trans_lt lo)
  have q6' : 6≤q := by by_contra! bad;exact (by decide : ¬2^17<5^7) (up.trans_le (Nat.pow_le_pow_left (show q≤5 by omega) 7))
  have qeq : q=6 := by omega
  subst q;norm_num at hq
end OMA.R_oeis_a000705_R4.Dual

namespace OMA.R_oeis_a000705_R4.Dual
-- Valuation tests from the owner’s A000705 R2 reduction.
theorem log_linear_form (x y : ℚ) (hx : 0 < x) (hy : 0 < y) (i j : ℤ) :
    Real.log ((↑(x^i*y^j) : ℝ)) = (i:ℝ)*Real.log (x:ℝ) + (j:ℝ)*Real.log (y:ℝ) := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  push_cast
  rw [Real.log_mul (zpow_ne_zero _ hx'.ne') (zpow_ne_zero _ hy'.ne'), Real.log_zpow, Real.log_zpow]
theorem neighbor_nonzero {r a : ℕ} (hr : r.Prime) (ha : 0<a) (hd : r ∣ a*(a+1)) :
    padicValRat r (((a:ℚ)+1)/a) ≠ 0 := by
  let : Fact r.Prime := ⟨hr⟩
  have hadd := Nat.add_pos_right a Nat.zero_lt_one
  have h1 : 0<(a:ℚ)+1 := by positivity
  have h2 : 0<(a:ℚ) := by exact_mod_cast ha
  rw [padicValRat.div h1.ne' h2.ne', ← Nat.cast_add_one, padicValRat.of_nat, padicValRat.of_nat]
  apply sub_ne_zero.mpr
  rcases hr.dvd_mul.mp hd with h | h
  · have hs : ¬r ∣ a+1 := fun hs => hr.not_dvd_one (by simpa using Nat.dvd_sub hs h)
    rw [padicValNat.eq_zero_of_not_dvd hs]
    exact Ne.symm (by exact_mod_cast (dvd_iff_padicValNat_ne_zero ha.ne').mp h)
  · have hs : ¬r ∣ a := fun hs => hr.not_dvd_one (by simpa using Nat.dvd_sub h hs)
    rw [padicValNat.eq_zero_of_not_dvd hs]
    exact_mod_cast (dvd_iff_padicValNat_ne_zero hadd.ne').mp h


theorem vlinear {r : ℕ} (hr : r.Prime) {A B : ℚ} (hA : A≠0) (hB : B≠0) (i j : ℤ) :
    padicValRat r (A^i*B^j) = i*padicValRat r A+j*padicValRat r B := by
  let : Fact r.Prime := ⟨hr⟩
  rw [padicValRat.mul (zpow_ne_zero _ hA) (zpow_ne_zero _ hB),padicValRat.zpow,padicValRat.zpow]

theorem vprime_other {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hne : r≠p) :
    padicValRat r (p:ℚ)=0 := by
  let : Fact r.Prime := ⟨hr⟩
  let : Fact p.Prime := ⟨hp⟩
  simp [padicValNat_primes hne]

/-- The outside-prime row gives a finite, exact test for multiplicative dependence
modulo the two base primes. -/
theorem rank_test {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p≠q)
    (hr : r.Prime) (hrp : r≠p) (hrq : r≠q)
    {A B : ℚ} (hA : 0<A) (hB : 0<B)
    (row : padicValRat r B ≠ 0 ∨ -padicValRat r A ≠ 0)
    (s : ℤ) (hs : s≠0) :
    let i := s*padicValRat r B
    let j := s*(-padicValRat r A)
    let k := i*padicValRat p A + j*padicValRat p B
    let l := i*padicValRat q A + j*padicValRat q B
    A^i*B^j = (p:ℚ)^k*(q:ℚ)^l ↔ ∃ u v t w : ℤ, (u≠0 ∨ v≠0) ∧
      A^u*B^v = (p:ℚ)^t*(q:ℚ)^w := by
  intro i j k l
  constructor
  · intro eq
    exact ⟨i,j,k,l,row.imp (mul_ne_zero hs) (mul_ne_zero hs),eq⟩
  rintro ⟨u,v,t,w,huv,eq⟩
  have hP : 0<(p:ℚ) := by exact_mod_cast hp.pos
  have hQ : 0<(q:ℚ) := by exact_mod_cast hq.pos
  have calcval (x : ℕ) (hx : x.Prime) :
      u*padicValRat x A+v*padicValRat x B = t*padicValRat x p+w*padicValRat x q := by
    rw [←vlinear hx hA.ne' hB.ne',←vlinear hx hP.ne' hQ.ne',eq]
  have va := calcval r hr
  rw [vprime_other hr hp hrp,vprime_other hr hq hrq] at va
  have kt := calcval p hp
  have lw := calcval q hq
  rw [padicValRat.self hp.one_lt,vprime_other hp hq hpq] at kt
  rw [padicValRat.self hq.one_lt,vprime_other hq hp hpq.symm] at lw
  simp only [mul_one,mul_zero,add_zero,zero_add] at va kt lw
  have cross : u*j=v*i := by dsimp [i,j]; linear_combination -s*va
  have logeq := congrArg (fun x : ℚ => Real.log (x:ℝ)) eq
  change Real.log (↑(A^u*B^v):ℝ)=Real.log (↑((p:ℚ)^t*(q:ℚ)^w):ℝ) at logeq
  rw [log_linear_form _ _ hA hB,log_linear_form _ _ hP hQ] at logeq
  apply Rat.cast_injective (α:=ℝ)
  apply Real.log_injOn_pos (by change 0 < (↑(A^i*B^j):ℝ); exact_mod_cast mul_pos (zpow_pos hA i) (zpow_pos hB j))
    (by change 0 < (↑((p:ℚ)^k*(q:ℚ)^l):ℝ); exact_mod_cast mul_pos (zpow_pos hP k) (zpow_pos hQ l))
  rw [log_linear_form _ _ hA hB,log_linear_form _ _ hP hQ]
  have transfer (c z : ℤ) (hc : c≠0)
      (hu : c*i=z*u) (hv : c*j=z*v) :
      (i:ℝ)*Real.log (A:ℝ)+(j:ℝ)*Real.log (B:ℝ)=
        (k:ℝ)*Real.log (↑(p:ℚ):ℝ)+(l:ℝ)*Real.log (↑(q:ℚ):ℝ) := by
    have hck : c*k=z*t := by
      change c*(i*padicValRat p A+j*padicValRat p B)=_
      linear_combination (padicValRat p A)*hu + (padicValRat p B)*hv + z*kt
    have hcl : c*l=z*w := by
      change c*(i*padicValRat q A+j*padicValRat q B)=_
      linear_combination (padicValRat q A)*hu + (padicValRat q B)*hv + z*lw
    have cr (x y : ℤ) (h : c*x=z*y) : (c:ℝ)*x=(z:ℝ)*y := by exact_mod_cast h
    apply mul_left_cancel₀ (by exact_mod_cast hc : (c:ℝ)≠0)
    rw [mul_add,mul_add,←mul_assoc,←mul_assoc,←mul_assoc,←mul_assoc,cr _ _ hu,cr _ _ hv,cr _ _ hck,cr _ _ hcl]
    linear_combination (z:ℝ)*logeq
  rcases huv with h | h
  · exact transfer u i h (mul_comm ..) (cross.trans (mul_comm ..))
  · exact transfer v j h (cross.symm.trans (mul_comm ..)) (mul_comm ..)


theorem rational_detected {R : ℚ} (hR : 0 < R) (hne : R≠1) :
    ∃ s : ℕ, s.Prime ∧ padicValRat s R≠0 := by
  have positive := Rat.num_pos.mpr hR
  have hnum : R.num.natAbs≠0 := Int.natAbs_ne_zero.mpr positive.ne'
  have total : R.num.natAbs*R.den≠1 := by
    intro h
    have hx := Nat.eq_one_of_mul_eq_one_left h
    have hy := Nat.eq_one_of_mul_eq_one_right h
    have hnum1 : R.num=1 := by omega
    apply hne
    have hden1 : R.den=1 := by omega
    have eq := R.num_divInt_den.symm
    rw [hnum1,hden1] at eq
    simpa using eq
  obtain ⟨s,hs,hd⟩ := Nat.exists_prime_and_dvd total
  let : Fact s.Prime := ⟨hs⟩
  refine ⟨s,hs,?_⟩
  change (padicValNat s R.num.natAbs : ℤ)-padicValNat s R.den≠0
  apply sub_ne_zero.mpr
  rcases hs.dvd_mul.mp hd with hn | hd
  · have no : ¬s ∣ R.den := fun h => hs.ne_one (Nat.eq_one_of_dvd_coprimes R.reduced hn h)
    rw [padicValNat.eq_zero_of_not_dvd no]
    exact_mod_cast (dvd_iff_padicValNat_ne_zero hnum).mp hn
  · have no : ¬s ∣ R.num.natAbs := fun h => hs.ne_one (Nat.eq_one_of_dvd_coprimes R.reduced h hd)
    rw [padicValNat.eq_zero_of_not_dvd no]
    exact Ne.symm (by exact_mod_cast (dvd_iff_padicValNat_ne_zero R.den_ne_zero).mp hd)

/-- A failed candidate relation supplies a second outside prime and a nonzero
two-by-two integer determinant of valuations. -/
theorem second_row {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p≠q)
    (hr : r.Prime) (hrp : r≠p) (hrq : r≠q)
    {A B : ℚ} (hA : 0 < A) (hB : 0 < B) (s : ℤ) :
    let i := s*padicValRat r B
    let j := s*(-padicValRat r A)
    let k := i*padicValRat p A + j*padicValRat p B
    let l := i*padicValRat q A + j*padicValRat q B
    A^i*B^j ≠ (p:ℚ)^k*(q:ℚ)^l →
      ∃ w : ℕ, w.Prime ∧ w≠p ∧ w≠q ∧ w≠r ∧
        padicValRat r A*padicValRat w B ≠ padicValRat r B*padicValRat w A := by
  intro i j k l h
  have hP : 0 < (p:ℚ) := by exact_mod_cast hp.pos
  have hQ : 0 < (q:ℚ) := by exact_mod_cast hq.pos
  let R := (A^i*B^j)/((p:ℚ)^k*(q:ℚ)^l)
  have hL := mul_pos (zpow_pos hA i) (zpow_pos hB j)
  have hY := mul_pos (zpow_pos hP k) (zpow_pos hQ l)
  obtain ⟨w,hw,hv⟩ := rational_detected (div_pos hL hY) (mt (div_eq_one_iff_eq hY.ne').mp h)
  have diff (w : ℕ) (hw : w.Prime) :
      padicValRat w R = i*padicValRat w A+j*padicValRat w B -
        (k*padicValRat w p+l*padicValRat w q) := by
    let : Fact w.Prime := ⟨hw⟩
    rw [show R=(A^i*B^j)/((p:ℚ)^k*(q:ℚ)^l) from rfl,padicValRat.div hL.ne' hY.ne',
      vlinear hw hA.ne' hB.ne',vlinear hw hP.ne' hQ.ne']
  change padicValRat w R≠0 at hv
  have hwp : w≠p := by
    rintro rfl
    rw [diff,padicValRat.self hw.one_lt,vprime_other hw hq hpq] at hv
    simp [k] at hv
    exact hw
  have hwq : w≠q := by
    rintro rfl
    rw [diff,padicValRat.self hw.one_lt,vprime_other hw hp hpq.symm] at hv
    simp [l] at hv
    exact hw
  rw [diff w hw,vprime_other hw hp hwp,vprime_other hw hq hwq] at hv
  simp only [mul_zero,add_zero,sub_zero] at hv
  have det : padicValRat r A*padicValRat w B ≠ padicValRat r B*padicValRat w A := by
    intro e
    apply hv
    dsimp [i,j]
    linear_combination -s*e
  exact ⟨w,hw,hwp,hwq,(by rintro rfl; exact det (mul_comm ..)),det⟩


theorem vneighbor_large {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hl : a+1 < p) :
    padicValRat p (((a:ℚ)+1)/a)=0 := by
  let : Fact p.Prime := ⟨hp⟩
  have pos : 0 < (a:ℚ) := by exact_mod_cast ha
  rw [padicValRat.div (by positivity) pos.ne', ← Nat.cast_add_one,padicValRat.of_nat,padicValRat.of_nat]
  rw [padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) hl),
    padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt ha (by omega : a < p))]
  simp


end OMA.R_oeis_a000705_R4.Dual

namespace OMA.R_oeis_a000705_R4.Dual

theorem neighbor_height {r n a : ℕ} (hr : r.Prime) (hn : 0<n) (na : n≤a) :
    (padicValRat r ((((n:ℚ)+1)/n))).natAbs ≤ Nat.log 2 (a+1) := by
  let t:=Nat.log 2 (a+1)
  have bound {x : ℕ} (hx : 0<x) (le : x≤a+1) : x.factorization r≤t := by
    apply Nat.le_log_of_pow_le (by decide)
    exact (Nat.pow_le_pow_left hr.two_le _).trans ((Nat.le_of_dvd hx (Nat.ordProj_dvd x r)).trans le)
  have f := bound hn (by omega)
  have g := bound (Nat.succ_pos n) (by omega)
  have coord := UnitNeighbors.coordinate r hr hn
  have c : padicValRat r ((((n:ℚ)+1)/n))=(↑((n+1).factorization r):ℤ)-n.factorization r := by
    push_cast at coord ⊢;exact_mod_cast coord
  change (n+1).factorization r≤t at g
  change (padicValRat r ((((n:ℚ)+1)/n))).natAbs≤t
  rw [c];zify;rw [abs_le];constructor <;> omega

theorem collected_height {r n a : ℕ} (hr : r.Prime) (hn : 0<n) (na : n≤a) {i j : ℤ}
    (hi : i.natAbs≤Nat.log 2 (a+1)) (hj : j.natAbs≤Nat.log 2 (a+1)) :
    (i*padicValRat r ((((a:ℚ)+1)/a)) + j*padicValRat r ((((n:ℚ)+1)/n))).natAbs ≤2*(Nat.log 2 (a+1))^2 := by
  have za := neighbor_height hr (hn.trans_le na) (le_refl a)
  have zn := neighbor_height hr hn na
  have t := Int.natAbs_add_le (i*padicValRat r ((((a:ℚ)+1)/a))) (j*padicValRat r ((((n:ℚ)+1)/n)))
  rw [Int.natAbs_mul,Int.natAbs_mul] at t
  exact t.trans (by nlinarith only [Nat.mul_le_mul hi za,Nat.mul_le_mul hj zn])

theorem outside_coefficients {p q a b : ℕ} {i j k l : ℤ}
    (hp : p.Prime) (hq : q.Prime) (ha : 0<a) (hb : 0<b)
    (oa : ∃ r : ℕ, r.Prime ∧ r≠p ∧ r≠q ∧ r∣a*(a+1))
    (ob : ∃ r : ℕ, r.Prime ∧ r≠p ∧ r≠q ∧ r∣b*(b+1))
    (nz : i≠0 ∨ j≠0) (eq : ((((a:ℚ)+1)/a))^i*((((b:ℚ)+1)/b))^j=(p:ℚ)^k*(q:ℚ)^l) : i≠0 ∧ j≠0 := by
  have az : 0<(((a:ℚ)+1)/a) := by positivity
  have bz : 0<(((b:ℚ)+1)/b) := by positivity
  have pv : 0<(p:ℚ) := by exact_mod_cast hp.pos
  have qv : 0<(q:ℚ) := by exact_mod_cast hq.pos
  have row {r : ℕ} (hr : r.Prime) (rp : r≠p) (rq : r≠q) :
      i*padicValRat r ((((a:ℚ)+1)/a))+j*padicValRat r ((((b:ℚ)+1)/b))=0 := by
    have v := congrArg (padicValRat r) eq
    rw [vlinear hr az.ne' bz.ne',vlinear hr pv.ne' qv.ne',vprime_other hr hp rp,vprime_other hr hq rq] at v
    simpa using v
  constructor
  · intro iz
    have jne := nz.resolve_left (by simp [iz])
    obtain ⟨r,hr,rp,rq,hit⟩ := ob
    have e := row hr rp rq
    simp only [iz,zero_mul,zero_add] at e
    exact mul_ne_zero jne (neighbor_nonzero hr hb hit) e
  · intro jz
    have ine := nz.resolve_right (by simp [jz])
    obtain ⟨r,hr,rp,rq,hit⟩ := oa
    have e := row hr rp rq
    simp only [jz,zero_mul,add_zero] at e
    exact mul_ne_zero ine (neighbor_nonzero hr ha hit) e

theorem two_bases_needed (rank : type_of% @PriceTranscendence.valuation_minor) {p q a b : ℕ} {ε : ℝ} {i j k l : ℤ}
    (hp : p.Prime) (hq : q.Prime) (pq : p<q) (ha : 0<a) (hb : 3≤b) (he : 0<ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (nz : i≠0 ∨ j≠0) (rel : ((((a:ℚ)+1)/a))^i*((((b:ℚ)+1)/b))^j=(p:ℚ)^k*(q:ℚ)^l) :
    i≠0 ∧ j≠0 ∧ k≠0 ∧ l≠0 ∧ q≤a+1 := by
  have bz : 0<b := by omega
  have ba := (necessary_power_window hp.pos pq ha bz he ep eq).1
  have out := individual_outside hp hq pq ha bz he ep eq
  have ij := outside_coefficients hp hq ha bz out.1 (out.2 (by omega)) nz rel
  have kn : k≠0 := by
    intro z;apply no_q_relation rank hp hq pq ha hb he ep eq ij.1;simpa [z] using rel
  have ln : l≠0 := by
    intro z
    have one : ((((a:ℚ)+1)/a))^i*((((b:ℚ)+1)/b))^j=(p:ℚ)^k := by simpa [z] using rel
    by_cases pt : p=2
    · subst p
      exact no_two_relation hq pq ha hb he (by simpa using ep) eq ij.1 ij.2 (by simpa using one)
    · exact no_p_relation rank hp hq pq (by have := hp.two_le;omega) ha hb he ep eq ij.2 one
  refine ⟨ij.1,ij.2,kn,ln,?_⟩
  by_contra! big
  have az : 0<(((a:ℚ)+1)/a) := by positivity
  have bz' : 0<(((b:ℚ)+1)/b) := by positivity
  have pv : 0<(p:ℚ) := by exact_mod_cast hp.pos
  have qv : 0<(q:ℚ) := by exact_mod_cast hq.pos
  have t := congrArg (padicValRat q) rel
  rw [vlinear hq az.ne' bz'.ne',vlinear hq pv.ne' qv.ne',vprime_other hq hp pq.ne.symm,padicValRat.self hq.one_lt] at t
  have a0 : padicValRat q ((((a:ℚ)+1)/a))=0 := vneighbor_large hq ha big
  have b0 : padicValRat q ((((b:ℚ)+1)/b))=0 := vneighbor_large hq bz (by omega)
  exact ln (by rw [a0,b0] at t;omega)
end OMA.R_oeis_a000705_R4.Dual

namespace OMA.R_oeis_a000705_R4.Dual

theorem relation_log_bound {p q a b : ℕ} {i j k l : ℤ}
    (hp : p.Prime) (hq : q.Prime) (ba : b≤a) (hb : 0<b)
    (rel : ((((a:ℚ)+1)/a))^i*((((b:ℚ)+1)/b))^j=(p:ℚ)^k*(q:ℚ)^l) :
    (b:ℝ)* |(k:ℝ)*Real.log p+(l:ℝ)*Real.log q| ≤(i.natAbs:ℝ)+j.natAbs := by
  have a0 := hb.trans_le ba
  have ar : 0<(a:ℝ) := by exact_mod_cast a0
  have br : 0<(b:ℝ) := by exact_mod_cast hb
  have P : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have Q : 0<(q:ℝ) := by exact_mod_cast hq.pos
  have bounds {n : ℕ} (hn : 0<n) (bn : b≤n) :
      0≤Real.log (((((n:ℚ)+1)/n):ℚ):ℝ) ∧ (b:ℝ)*Real.log (((((n:ℚ)+1)/n):ℚ):ℝ)≤1 := by
    have nr : 0<(n:ℝ) := by exact_mod_cast hn
    have je : (((((n:ℚ)+1)/n):ℚ):ℝ)=((n:ℝ)+1)/n := by simp
    have pos : 0≤Real.log (((((n:ℚ)+1)/n):ℚ):ℝ) := by rw [je]; apply Real.log_nonneg; rw [le_div_iff₀ nr];linarith
    refine ⟨pos,?_⟩
    have h := Real.log_le_sub_one_of_pos (show 0<((n:ℝ)+1)/n by positivity)
    have h' := mul_le_mul_of_nonneg_right h nr.le
    simp only [sub_mul,div_mul_cancel₀ _ nr.ne',one_mul] at h'
    rw [←je] at h'
    have r : (b:ℝ)≤n := by exact_mod_cast bn
    linarith only [h',mul_le_mul_of_nonneg_right r pos]
  have ab := bounds a0 ba
  have bb := bounds hb le_rfl
  have az : 0<(((a:ℚ)+1)/a) := by positivity
  have bz : 0<(((b:ℚ)+1)/b) := by positivity
  have pp : 0<(p:ℚ) := by exact_mod_cast hp.pos
  have qq : 0<(q:ℚ) := by exact_mod_cast hq.pos
  have lg : (i:ℝ)*Real.log ((((a:ℚ)+1)/a):ℚ)+(j:ℝ)*Real.log ((((b:ℚ)+1)/b):ℚ)=(k:ℝ)*Real.log p+(l:ℝ)*Real.log q := by
    calc
      _ = Real.log ((↑(((((a:ℚ)+1)/a))^i*((((b:ℚ)+1)/b))^j)):ℝ) := (joint_logs _ _ az bz i j).symm
      _ = _ := by rw [rel,joint_logs _ _ pp qq];push_cast;rfl
  have absum := abs_add_le ((i:ℝ)*Real.log ((((a:ℚ)+1)/a):ℚ)) ((j:ℝ)*Real.log ((((b:ℚ)+1)/b):ℚ))
  rw [lg,abs_mul,abs_mul,abs_of_nonneg ab.1,abs_of_nonneg bb.1] at absum
  have cut : (b:ℝ)* |(k:ℝ)*Real.log p+(l:ℝ)*Real.log q| ≤ |(i:ℝ)| + |(j:ℝ)| := by
    nlinarith only [mul_le_mul_of_nonneg_left absum br.le,mul_le_mul_of_nonneg_left ab.2 (abs_nonneg (i:ℝ)),mul_le_mul_of_nonneg_left bb.2 (abs_nonneg (j:ℝ))]
  simpa only [Nat.cast_natAbs,Int.cast_abs] using cut

set_option maxHeartbeats 900000 in
private theorem power_beats_log (t : ℕ) (ht : 320≤t) :
    16*t*(4*t^2)^14<2^t := by
  have bound (n : ℕ) (hn : 64≤n) : (n+1)^29≤2*n^29 := by
    have h : 64*(n+1)≤65*n := by omega
    have r := Nat.pow_le_pow_left h 29
    rw [mul_pow,mul_pow] at r
    have s := Nat.mul_le_mul_right (n^29) (by decide +kernel : 65^29≤2*64^29)
    have hmul : 64^29*(n+1)^29≤64^29*(2*n^29) := r.trans (s.trans_eq (by ac_rfl))
    exact Nat.le_of_mul_le_mul_left hmul (by decide +kernel)
  induction t, ht using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have b := Nat.mul_le_mul_left (16*4^14) (bound n (by omega))
    rw [pow_succ 2]
    calc
      16*(n+1)*(4*(n+1)^2)^14 = (16*4^14)*(n+1)^29 := by ring
      _ ≤ (16*4^14)*(2*n^29) := b
      _ = (16*n*(4*n^2)^14)*2 := by ring
      _ < 2^n*2 := Nat.mul_lt_mul_of_pos_right ih (by decide)

theorem two_three_size (small : type_of% @PriceCertificate.twoThree) {a b : ℕ} {ε : ℝ}
    (ha : 0<a) (hb : 0<b) (he : 0<ε) (ep : (2:ℝ)^ε=((a:ℝ)+1)/a)
    (eq : (3:ℝ)^ε=((b:ℝ)+1)/b) :
    10^100<2*b+1 ∧ a≤2*b ∧ 320≤Nat.log 2 (a+1) := by
  have p2 : Nat.Prime 2 := Nat.prime_two
  have p3 : Nat.Prime 3 := Nat.prime_three
  have tests := candidate_tests (p:=2) (q:=3) small p2 p3 (by decide) ha hb he (by simpa using ep) (by simpa using eq)
  have large := (tests.1 rfl rfl).trans_le (Nat.div_le_self _ _)
  obtain ⟨ba,_,up⟩ := necessary_power_window (p:=2) (q:=3) (by decide) (by decide) ha hb he (by simpa using ep) (by simpa using eq)
  have aa : a≤2*b := by
    have x := up.trans_le (Nat.pow_le_pow_left (show 3≤2^2 by decide) (2*b+1))
    rw [←pow_mul] at x
    by_contra! g
    exact x.not_ge (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨large,aa,Nat.le_log_of_pow_le (by decide) ?_⟩
  have n : 2*2^320<10^100 := by decide +kernel
  omega

/-- A dependent (2,3) collision would violate even the exponent-14
consequence of Rhin's explicit lower bound in two logarithms. -/
theorem two_three_rhin_obstruction (small : type_of% @PriceCertificate.twoThree) {a b : ℕ} {ε : ℝ} {i j k l : ℤ}
    (ha : 0<a) (hb : 0<b) (he : 0<ε) (ep : (2:ℝ)^ε=((a:ℝ)+1)/a)
    (eq : (3:ℝ)^ε=((b:ℝ)+1)/b)
    (rel : ((((a:ℚ)+1)/a))^i*((((b:ℚ)+1)/b))^j=(2:ℚ)^k*(3:ℚ)^l)
    (nonzero : k≠0 ∨ l≠0)
    (hi : i.natAbs≤Nat.log 2 (a+1)) (hj : j.natAbs≤Nat.log 2 (a+1))
    (hk : k.natAbs≤2*(Nat.log 2 (a+1))^2) (hl : l.natAbs≤2*(Nat.log 2 (a+1))^2) :
    ∃ c d : ℤ, let H := max c.natAbs d.natAbs
      2≤H ∧ |(c:ℝ)*Real.log 2+(d:ℝ)*Real.log 3| *(H:ℝ)^14<1 := by
  let t:=Nat.log 2 (a+1)
  let H:=max (2*k).natAbs (2*l).natAbs
  obtain ⟨_,ab,ht⟩ := two_three_size small ha hb he ep eq
  have left : 2≤H := by
    dsimp [H];rw [Int.natAbs_mul,Int.natAbs_mul]; change 2 ≤ max (2*k.natAbs) (2*l.natAbs);rcases nonzero with n|n <;> have := Int.natAbs_pos.mpr n <;> omega
  have ht' : H≤4*t^2 := by
    dsimp [H]; rw [Int.natAbs_mul,Int.natAbs_mul];dsimp [t];omega
  have budget := power_beats_log t ht
  have small_nat : 4*t*(4*t^2)^14<b := by
    have := Nat.pow_log_le_self 2 (Nat.succ_ne_zero a)
    change 2^t≤a+1 at this
    nlinarith only [this,budget,ab,show 0<b by omega]
  have br : 0<(b:ℝ) := by exact_mod_cast hb
  have ba := (necessary_power_window (p:=2) (q:=3) (by decide) (by decide) ha hb he (by simpa using ep) (by simpa using eq)).1
  have lg := relation_log_bound (p:=2) (q:=3) Nat.prime_two Nat.prime_three ba.le hb (by simpa using rel)
  have i' : (i.natAbs:ℝ)≤t := by exact_mod_cast hi
  have j' : (j.natAbs:ℝ)≤t := by exact_mod_cast hj
  have bound : (b:ℝ)* |(k:ℝ)*Real.log 2+(l:ℝ)*Real.log 3| ≤2*t := by push_cast at lg;linarith
  have pwr : (H:ℝ)^14≤(4*(t:ℝ)^2)^14 := by exact_mod_cast Nat.pow_le_pow_left ht' 14
  have small_r : 4*(t:ℝ)*(4*(t:ℝ)^2)^14<b := by exact_mod_cast small_nat
  refine ⟨2*k,2*l,left,?_⟩
  change _*(H:ℝ)^14<1
  push_cast
  rw [show 2*(k:ℝ)*Real.log 2+2*l*Real.log 3=2*((k:ℝ)*Real.log 2+l*Real.log 3) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply lt_of_mul_lt_mul_left (a:=(b:ℝ)) _ br.le
  nlinarith only [small_r,mul_le_mul_of_nonneg_right bound (show 0≤(H:ℝ)^14 by positivity),mul_le_mul_of_nonneg_left pwr (show 0≤(t:ℝ) by positivity)]
end OMA.R_oeis_a000705_R4.Dual

namespace OMA.R_oeis_a000705_R4.Dual

/-- A certified convergent to log(3)/log(2) separates all linear forms in
the size range relevant to the explicit finite test. -/
theorem two_three_lattice_gap {k l : ℤ} (ln : l≠0) (hi : l.natAbs≤2*10^48) :
    1 < (4*(951473024166405026161965796071591996186083388808442151917:ℝ))* |(k:ℝ)*Real.log 2+(l:ℝ)*Real.log 3| := by
  let Q : ℕ := 951473024166405026161965796071591996186083388808442151917
  let M : ℕ := 1508049063751506379142320435402388882827861521908554477198
  let D : ℕ := 33449804411348379848125064811974390023731246834116772483897970223227466440738031581551628958306283246663237005992352979087156819287748298410578764837269497726335484013871285690771868430694067904030496773090494756175380190148302404904731387509646378178277065803290788970479249165879373889728650770078259157480196199624688956673266182644848588252370063909220412791607650086442940928509391149204740478515791943889168795471605474985491481326755250176
  let K : ℕ := 53016685648444289714696352637726418811082698214574562430588868017584868938691093975229068551140918997930577451845547848566118494827573128240711282998121621541238276381198743799931307585757383734336504046750699630971390663377436182410247143709436752869690201195627821523630834735171397363074135946565754851545711017002117465452142742002712587428892345623173363177461560744145296884545427497069241370700176528125886107988995032980899150054362396140
  let L := Real.log 3/Real.log 2
  have pr := PriceCertificate.OddRay.precise_log
  have p0 : (K:ℝ)≤D*L := pr.1
  have p1 : (D:ℝ)*L≤(K:ℝ)+1 := pr.2
  have DD : 0<(D:ℝ) := by dsimp [D];positivity
  have QQ : 0<(Q:ℝ) := by dsimp [Q];positivity
  have lo : (M:ℤ)*D*10^54-D<(Q:ℤ)*K*10^54 := by decide +kernel
  have up : (Q:ℤ)*(K+1)*10^54<(M:ℤ)*D*10^54+D := by decide +kernel
  have lo' : (M:ℝ)*D*10^54-D<(Q:ℝ)*K*10^54 := by exact_mod_cast lo
  have up' : (Q:ℝ)*(K+1)*10^54<(M:ℝ)*D*10^54+D := by exact_mod_cast up
  have gap : |(Q:ℝ)*L-M| < 1/10^54 := by
    apply abs_lt.mpr;constructor
    · apply lt_of_mul_lt_mul_left (a:=(D:ℝ)) _ DD.le
      have t := lo'.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p0 QQ.le) (show 0≤(10:ℝ)^54 by positivity))
      linear_combination (1/(10:ℝ)^54)*t
    · apply lt_of_mul_lt_mul_left (a:=(D:ℝ)) _ DD.le
      have t := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p1 QQ.le) (show 0≤(10:ℝ)^54 by positivity)).trans_lt up'
      linear_combination (1/(10:ℝ)^54)*t
  have det : k*(Q:ℤ)+l*M≠0 := by
    intro zero
    have cop : IsCoprime (Q:ℤ) (M:ℤ) := Nat.isCoprime_iff_coprime.mpr (by decide +kernel)
    have dvd : (Q:ℤ)∣l := cop.dvd_of_dvd_mul_right ⟨-k,by linarith only [zero]⟩
    have nd := Int.natAbs_dvd_natAbs.mpr dvd
    have ge := Nat.le_of_dvd (Int.natAbs_pos.mpr ln) nd
    have bigger : 2*10^48<Q := by decide
    simpa only [Int.natAbs_natCast] using (show False from bigger.not_ge (by simpa using ge.trans hi))
  have dz : (1:ℝ)≤ |(k:ℝ)*Q+l*M| := by
    have z := Int.one_le_abs det
    exact_mod_cast z
  have lr : |(l:ℝ)|≤2*10^48 := by simpa only [←Int.cast_abs,←Nat.cast_natAbs] using (show (l.natAbs:ℝ)≤2*10^48 by exact_mod_cast hi)
  have dsmall : |(l:ℝ)*((Q:ℝ)*L-M)|<1/2 := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_right lr (abs_nonneg ((Q:ℝ)*L-M))
    exact this.trans_lt ((mul_lt_mul_of_pos_left gap (show 0<2*(10:ℝ)^48 by positivity)).trans (by norm_num))
  have tri := abs_add_le ((Q:ℝ)*((k:ℝ)+l*L)) (-((l:ℝ)*((Q:ℝ)*L-M)))
  rw [show (Q:ℝ)*((k:ℝ)+l*L)+ -((l:ℝ)*((Q:ℝ)*L-M))=k*Q+l*M by ring,abs_neg,abs_mul,abs_of_pos QQ] at tri
  have P : (1:ℝ)/2<Real.log 2 := by linarith [Real.log_two_gt_d9]
  have logeq : (k:ℝ)*Real.log 2+(l:ℝ)*Real.log 3=((k:ℝ)+l*L)*Real.log 2 := by
    have h : L*Real.log 2=Real.log 3 := div_mul_cancel₀ _ (by linarith)
    linear_combination - (l:ℝ)*h
  rw [logeq,abs_mul,abs_of_pos (by linarith : 0<Real.log 2)]
  have half : 1/2<(Q:ℝ)* |(k:ℝ)+l*L| := by
    by_contra! bad
    have h := add_lt_add_of_le_of_lt bad dsmall
    exact (dz.trans tri).not_gt (h.trans_eq (by norm_num))
  change 1 < (4*(Q:ℝ)) * _
  calc
    1 = (4:ℝ)*(1/2)*(1/2) := by norm_num
    _ < 4*(1/2)*Real.log 2 := mul_lt_mul_of_pos_left P (by norm_num)
    _ < 4*((Q:ℝ)* |(k:ℝ)+l*L|)*Real.log 2 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left half (by norm_num)) (by linarith)
    _ = _ := by ring

/-- The earlier cutoff restricts the reduced denominator. Multiplicative
dependence strengthens this to a cutoff on the binary length of the level. -/
theorem two_three_tall_relation (small : type_of% @PriceCertificate.twoThree) {a b : ℕ} {ε : ℝ} {i j k l : ℤ}
    (ha : 0<a) (hb : 0<b) (he : 0<ε) (ep : (2:ℝ)^ε=((a:ℝ)+1)/a)
    (eq : (3:ℝ)^ε=((b:ℝ)+1)/b)
    (rel : ((((a:ℚ)+1)/a))^i*((((b:ℚ)+1)/b))^j=(2:ℚ)^k*(3:ℚ)^l) (ln : l≠0)
    (hi : i.natAbs≤Nat.log 2 (a+1)) (hj : j.natAbs≤Nat.log 2 (a+1))
    (hl : l.natAbs≤2*(Nat.log 2 (a+1))^2) : 10^24<Nat.log 2 (a+1) := by
  by_contra! h
  have bl := (two_three_size small ha hb he ep eq).1
  have lsmall : l.natAbs≤2*10^48 := hl.trans (by nlinarith only [Nat.pow_le_pow_left h 2])
  have g := two_three_lattice_gap (k:=k) ln lsmall
  have ba := (necessary_power_window (p:=2) (q:=3) (by decide) (by decide) ha hb he (by simpa using ep) (by simpa using eq)).1
  have cut := relation_log_bound (p:=2) (q:=3) Nat.prime_two Nat.prime_three ba.le hb (by simpa using rel)
  push_cast at cut
  have ii : (i.natAbs:ℝ)≤10^24 := by exact_mod_cast hi.trans h
  have jj : (j.natAbs:ℝ)≤10^24 := by exact_mod_cast hj.trans h
  have bbig : (10:ℝ)^99<b := by exact_mod_cast (show 10^99<b by omega)
  have hbig : 4*(951473024166405026161965796071591996186083388808442151917:ℝ)*(2*10^24)<10^99 := by norm_num
  have bpos : 0<(b:ℝ) := by positivity
  nlinarith only [hbig,bbig,mul_lt_mul_of_pos_right g bpos,mul_le_mul_of_nonneg_left cut (show 0≤4*(951473024166405026161965796071591996186083388808442151917:ℝ) by positivity),ii,jj]

end OMA.R_oeis_a000705_R4.Dual


namespace OMA.R_oeis_a000705_R4.Dual

/-- If the larger prime is at most a+1, the larger level has an effective
bound depending only on the smaller level. -/
theorem level_bound {p q a b : ℕ} (hp : p.Prime) (hb : 3≤b) (hq : q≤a+1)
    (up : p^(2*a+1)<q^(2*b+1)) : a<(2*b+1)*(Nat.log 2 (2*b+1)+1) := by
  let B:=2*b+1
  have B7 : 7≤B := by dsimp [B];omega
  have grow {z : ℕ} (hz : 7≤z) : (z+1)^2≤2^z := by
    induction z,hz using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ 2]
      nlinarith only [ih,Nat.mul_le_mul_left n hn,hn]
  have wins : 2^(2*a+1)<(a+1)^B := (Nat.pow_le_pow_left hp.two_le _).trans_lt (up.trans_le (Nat.pow_le_pow_left hq _))
  have small : a+1<B^2 := by
    by_contra! large
    let z:=Nat.sqrt (a+1)
    have Bz : B≤z := Nat.le_sqrt.mpr (by simpa only [pow_two] using large)
    have powb : a+1≤2^z := (Nat.lt_succ_sqrt' (a+1)).le.trans (grow (B7.trans Bz))
    have v : z*B≤a+1 := (Nat.mul_le_mul_left z Bz).trans (Nat.sqrt_le _)
    apply wins.not_ge
    calc
      (a+1)^B ≤ (2^z)^B := Nat.pow_le_pow_left powb _
      _ = 2^(z*B) := (pow_mul ..).symm
      _ ≤ 2^(2*a+1) := Nat.pow_le_pow_right (by decide) (by omega)
  let t:=Nat.log 2 B+1
  have bt : B<2^t := (Nat.log_lt_iff_lt_pow (by decide) (by omega : B≠0)).mp (by dsimp [t];omega)
  have le : a+1≤2^(2*t) := by
    rw [mul_comm 2,pow_mul];exact small.le.trans (Nat.pow_le_pow_left bt.le _)
  have w := wins.trans_le (Nat.pow_le_pow_left le B)
  rw [←pow_mul] at w
  by_contra! bad
  exact w.not_ge (Nat.pow_le_pow_right (by decide) (by nlinarith only [bad,show a≥B*t by exact bad]))

theorem base_in_neighbor_list {p q a b : ℕ} {i j k l : ℤ}
    (hp : p.Prime) (hq : q.Prime) (pq : p≠q) (ha : 0<a) (hb : 0<b)
    (rel : ((((a:ℚ)+1)/a))^i*((((b:ℚ)+1)/b))^j=(p:ℚ)^k*(q:ℚ)^l) (kn : k≠0) :
    p∈a.primeFactorsList++(a+1).primeFactorsList++b.primeFactorsList++(b+1).primeFactorsList := by
  by_contra miss
  simp only [List.mem_append,not_or] at miss
  have v {n : ℕ} (hn : 0<n) (d : p∉n.primeFactorsList) (e : p∉(n+1).primeFactorsList) : padicValRat p ((((n:ℚ)+1)/n))=0 := by
    have t := UnitNeighbors.coordinate p hp hn
    have z : ¬p∣n := fun dv => d ((Nat.mem_primeFactorsList hn.ne').mpr ⟨hp,dv⟩)
    have z' : ¬p∣n+1 := fun dv => e ((Nat.mem_primeFactorsList (Nat.succ_ne_zero n)).mpr ⟨hp,dv⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd z,Nat.factorization_eq_zero_of_not_dvd z'] at t
    exact_mod_cast (by simpa using t : (padicValRat p (((n:ℚ)+1)/n):ℚ)=0)
  have aa : 0<(((a:ℚ)+1)/a) := by positivity
  have bb : 0<(((b:ℚ)+1)/b) := by positivity
  have pp : 0<(p:ℚ) := by exact_mod_cast hp.pos
  have qq : 0<(q:ℚ) := by exact_mod_cast hq.pos
  have h := congrArg (padicValRat p) rel
  rw [vlinear hp aa.ne' bb.ne',vlinear hp pp.ne' qq.ne',padicValRat.self hp.one_lt,vprime_other hp hq pq] at h
  have va := v ha miss.1.1.1 miss.1.1.2
  have vb := v hb miss.1.2 miss.2
  exact kn (by rw [va,vb] at h;omega)

end OMA.R_oeis_a000705_R4.Dual


namespace OMA.R_oeis_a000705_R4.Dual

/- Each finite row checks the two prime-power windows and supplies exact
integer separating powers for every remaining valuation-supported prime pair. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3800000 in
theorem higher_relations {b : ℕ} (lo : 3≤b) (hi : b≤32) :
    ∃ (U : ℕ) (cuts : List (ℕ × ℕ)), U=(2*b+1)*(Nat.log 2 (2*b+1)+1) ∧
    ∀ a∈List.range U, b<a →
      let ps:=(a.primeFactorsList++(a+1).primeFactorsList++b.primeFactorsList++(b+1).primeFactorsList).eraseDups
      ∀ p∈ps, ∀ q∈ps, p<q → q≤a+1 → q^b<p^a → p^(2*a+1)<q^(2*b+1) →
      ∃ c∈cuts, (p^c.1<q^c.2 ∧ (b+1)^c.2*a^c.1<(a+1)^c.1*b^c.2) ∨
        (q^c.2<p^c.1 ∧ (a+1)^c.1*b^c.2<(b+1)^c.2*a^c.1) := by
  interval_cases b
  · exact ⟨21,[(10,3),(11,3),(19,12)],by decide,by decide +kernel⟩
  · exact ⟨36,[(4,1),(16,11),(21,5)],by decide,by decide +kernel⟩
  · exact ⟨44,[(7,3),(9,2),(11,7),(13,6),(16,7)],by decide,by decide +kernel⟩
  · exact ⟨52,[(9,4),(10,3),(11,4),(18,7),(19,4),(34,7),(41,28),(62,35)],by decide,by decide +kernel⟩
  · exact ⟨60,[(11,3),(11,4),(26,5)],by decide,by decide +kernel⟩
  · exact ⟨85,[(4,1),(11,2),(14,5),(23,10),(49,12)],by decide,by decide +kernel⟩
  · exact ⟨95,[(7,4),(16,7),(17,3),(24,7),(49,16)],by decide,by decide +kernel⟩
  · exact ⟨105,[(9,2),(17,5),(23,4),(29,5),(34,23),(37,10),(47,8)],by decide,by decide +kernel⟩
  · exact ⟨115,[(6,1),(7,3),(23,7),(31,9),(43,7)],by decide,by decide +kernel⟩
  · exact ⟨125,[(10,3),(11,3),(14,5),(41,12),(44,7),(49,12),(64,13)],by decide,by decide +kernel⟩
  · exact ⟨135,[(14,5),(19,3),(21,5),(37,10)],by decide,by decide +kernel⟩
  · exact ⟨145,[(8,3),(11,3),(14,5),(17,8),(23,13),(26,5),(29,24),(37,16),(46,31)],by decide,by decide +kernel⟩
  · exact ⟨155,[(9,2),(13,2),(13,6),(16,3),(16,11),(19,12),(20,3),(23,10),(33,5),(127,19)],by decide,by decide +kernel⟩
  · exact ⟨198,[(20,3),(26,7),(49,12),(64,37),(67,26),(565,242),(607,89)],by decide,by decide +kernel⟩
  · exact ⟨210,[(7,4),(14,5),(16,13),(18,7),(19,12),(19,13),(37,10),(42,11),(44,19),(49,12),(94,23)],by decide,by decide +kernel⟩
  · exact ⟨222,[(21,5),(23,6),(31,8),(40,7),(48,7),(67,25),(69,10),(191,45)],by decide,by decide +kernel⟩
  · exact ⟨234,[(8,3),(21,5),(24,7),(31,17),(43,18),(64,9),(72,17),(78,11)],by decide,by decide +kernel⟩
  · exact ⟨246,[(9,2),(24,11),(29,5),(51,22),(83,14),(87,31),(104,23),(397,217)],by decide,by decide +kernel⟩
  · exact ⟨258,[(11,3),(13,6),(14,5),(24,7),(26,5),(30,13),(51,7),(67,25)],by decide,by decide +kernel⟩
  · exact ⟨270,[(6,1),(9,2),(14,5),(17,6),(19,12),(22,3),(38,9),(38,11),(104,23),(225,53)],by decide,by decide +kernel⟩
  · exact ⟨282,[(9,2),(17,6),(23,13),(29,7),(31,16),(37,5),(38,15),(43,7),(54,13),(58,25)],by decide,by decide +kernel⟩
  · exact ⟨294,[(21,5),(27,8),(30,13),(37,5),(37,10),(37,13),(52,7)],by decide,by decide +kernel⟩
  · exact ⟨306,[(9,2),(15,2),(17,4),(17,5),(25,4),(31,9),(35,22),(37,10),(44,9),(47,18),(53,7),(61,11),(64,15),(111,20),(167,22),(565,242)],by decide,by decide +kernel⟩
  · exact ⟨318,[(7,3),(17,4),(19,3),(30,7),(37,10),(38,5)],by decide,by decide +kernel⟩
  · exact ⟨330,[(14,5),(19,12),(23,3),(23,13),(54,7),(84,13)],by decide,by decide +kernel⟩
  · exact ⟨342,[(14,5),(23,11),(26,5),(29,6),(37,10),(49,16),(83,24)],by decide,by decide +kernel⟩
  · exact ⟨354,[(17,8),(18,5),(19,7),(19,12),(23,11),(24,5),(29,6),(31,4),(31,7),(39,5),(46,7),(49,12),(49,16),(65,18),(244,37)],by decide,by decide +kernel⟩
  · exact ⟨366,[(10,7),(19,13),(24,11),(25,8),(35,6),(37,16),(47,6),(53,8),(54,11),(55,7),(63,23),(71,9),(79,16),(93,14),(94,21),(104,23)],by decide,by decide +kernel⟩
  · exact ⟨378,[(30,17),(37,10),(38,9),(54,11),(79,16),(106,25),(175,22)],by decide,by decide +kernel⟩
  · exact ⟨455,[(8,1),(14,5),(24,11),(27,4),(28,17),(31,9),(57,20),(84,53),(86,23)],by decide,by decide +kernel⟩

end OMA.R_oeis_a000705_R4.Dual


namespace OMA.R_oeis_a000705_R4.Dual
theorem finite_dependent_is_large (rank : type_of% @PriceTranscendence.valuation_minor) {p q a b : ℕ} {ε : ℝ} {i j k l : ℤ}
    (hp : p.Prime) (hq : q.Prime) (pq : p<q) (ha : 0<a) (hb : 3≤b) (he : 0<ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (nz : i≠0 ∨ j≠0) (rel : ((((a:ℚ)+1)/a))^i*((((b:ℚ)+1)/b))^j=(p:ℚ)^k*(q:ℚ)^l) : 32<b := by
  by_contra! small
  have bz : 0<b := by omega
  obtain ⟨ba,low,up⟩ := necessary_power_window hp.pos pq ha bz he ep eq
  obtain ⟨_,_,kn,ln,qa⟩ := two_bases_needed rank hp hq pq ha hb he ep eq nz rel
  have ps := base_in_neighbor_list hp hq pq.ne ha bz rel kn
  have qq := base_in_neighbor_list hq hp pq.ne.symm ha bz (i:=i) (j:=j) (k:=l) (l:=k)
    (rel.trans (mul_comm _ _)) ln
  obtain ⟨U,L,u,cert⟩ := higher_relations hb small
  have aa : a∈List.range U := List.mem_range.mpr (by rw [u];exact level_bound hp hb qa up)
  obtain ⟨⟨r,s⟩,_,cut⟩ := cert a aa ba p (by simpa using ps) q (by simpa using qq) pq qa low up
  exact no_strict_cut hp hq ha bz he ep eq ⟨r,s,cut⟩
end OMA.R_oeis_a000705_R4.Dual


namespace OMA.R_oeis_a000705_R4.Dual

theorem first_prime_exceeds_level {p q a : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime)
    (pq : p<q) (ha : 0<a) (he : 0<ε) (ep : (p:ℝ)^ε=((a:ℝ)+1)/a)
    (eq : (q:ℝ)^ε=((1:ℝ)+1)/1) : a+1<q := by
  obtain ⟨ba,_,up⟩ := necessary_power_window (b:=1) hp.pos pq ha (by decide) he ep (by simpa using eq)
  have growth (a : ℕ) (ha : 2≤a) : (a+1)^3≤2^(2*a+1) := by
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      have ratio : (n+2)^3≤4*(n+1)^3 := by nlinarith only [hn,Nat.mul_le_mul_left n hn,Nat.zero_le (n^3)]
      rw [show 2*(n+1)+1=2*n+1+2 by omega,pow_add]
      exact ratio.trans (by simpa [mul_comm] using Nat.mul_le_mul_left 4 ih)
  by_contra! small
  exact up.not_ge (((Nat.pow_le_pow_left small 3).trans (growth a ba)).trans (Nat.pow_le_pow_left hp.two_le _))

/-- At the first (((of:ℚ)+1)/of) the larger prime, a multiplicative relation leaves
only the base 2 or prime neighbors of powers of two. -/
theorem dependent_first_shape {p q a : ℕ} {ε : ℝ} {i j k l : ℤ}
    (hp : p.Prime) (hq : q.Prime) (pq : p<q) (ha : 0<a) (he : 0<ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((1:ℝ)+1)/1)
    (nz : i≠0 ∨ j≠0) (rel : ((((a:ℚ)+1)/a))^i*((((1:ℚ)+1)/1))^j=(p:ℚ)^k*(q:ℚ)^l) :
    p=2 ∨ (a=p ∧ ∃ t : ℕ, a+1=2^t) ∨ (a+1=p ∧ ∃ t : ℕ, a=2^t) ∨ (p=3 ∧ a=8) := by
  by_cases p2 : p=2
  · exact Or.inl p2
  right
  have odd : 2<p := by have := hp.two_le;omega
  have ba := (necessary_power_window (b:=1) hp.pos pq ha (by decide) he ep (by simpa using eq)).1
  have big := first_prime_exceeds_level hp hq pq ha he ep eq
  have az : 0<(((a:ℚ)+1)/a) := by positivity
  have bz : (((1:ℚ)+1)/1)=(2:ℚ) := by norm_num
  rw [bz] at rel
  have pv : 0<(p:ℚ) := by exact_mod_cast hp.pos
  have qv : 0<(q:ℚ) := by exact_mod_cast hq.pos
  have atprime (r : ℕ) (hr : r.Prime) :=
    congrArg (padicValRat r) rel
  have eqv := atprime q hq
  rw [vlinear hq az.ne' (by decide : (2:ℚ)≠0),vlinear hq pv.ne' qv.ne',vprime_other hq hp pq.ne.symm,padicValRat.self hq.one_lt] at eqv
  have av : padicValRat q ((((a:ℚ)+1)/a))=0 := vneighbor_large hq ha big
  have qtwo : padicValRat q (2:ℚ)=0 := vprime_other hq Nat.prime_two (by omega : q≠2)
  have lz : l=0 := by rw [av,qtwo] at eqv;omega
  have ine : i≠0 := by
    intro iz
    have jn := nz.resolve_left (by simp [iz])
    have v := atprime 2 Nat.prime_two
    rw [vlinear Nat.prime_two az.ne' (by decide : (2:ℚ)≠0),vlinear Nat.prime_two pv.ne' qv.ne',
      show padicValRat 2 (2:ℚ)=1 from padicValRat.self (by decide),vprime_other Nat.prime_two hp (by omega),iz,lz] at v
    exact jn (by simpa using v)
  apply SmoothNeighbors.smooth_pair hp odd ba
  intro r hr dvd
  by_contra! diff
  have row := atprime r hr
  have r2 : padicValRat r (2:ℚ)=0 := vprime_other hr Nat.prime_two diff.1
  rw [vlinear hr az.ne' (by decide : (2:ℚ)≠0),vlinear hr pv.ne' qv.ne',vprime_other hr hp diff.2,r2,lz] at row
  exact mul_ne_zero ine (neighbor_nonzero hr ha dvd) (by simpa only [mul_zero,zero_mul,add_zero] using row)

end OMA.R_oeis_a000705_R4.Dual



namespace OMA.R_oeis_a000705_R4.Dual
/- Fixed-point binary logarithm enclosure with all rounding done in natural numbers. -/
set_option maxHeartbeats 800000 in
theorem log_interval_nat (u v e N h K : ℕ) (hu : 0<u) (hv : 0<v) (hh : 0<h)
    (check : let W:=h*v*2^e
             let step := fun (s : ℕ × ℕ × ℕ) =>
               let bit := if 2*W^2  ≤  s.1^2 then 1 else 0
               let d := W*(2^bit)
               (s.1^2/d,s.2.1^2/d+1,2*s.2.2+bit)
             let s:=(step^[N]) (h*u,h*u,e)
             W ≤ s.1 ∧ s.2.1 ≤ 2*W ∧ s.2.2=K) :
    (K:ℝ)*Real.log 2  ≤ (2:ℝ)^N*Real.log ((u:ℝ)/v) ∧
    (2:ℝ)^N*Real.log ((u:ℝ)/v)  ≤  ((K:ℝ)+1)*Real.log 2 := by
  let step (W : ℕ) (s : (ℕ × ℕ × ℕ)) : (ℕ × ℕ × ℕ) :=
      let bit := if 2*W^2  ≤  s.1^2 then 1 else 0
      let d := W*(2^bit)
      (s.1^2/d,s.2.1^2/d+1,2*s.2.2+bit)
  have step_sound {W : ℕ} (hW : 0 < W) (s : (ℕ × ℕ × ℕ)) {z : ℝ} (hz : 0 < z)
      (hl : (s.1:ℝ)  ≤  W*z) (hh : (W:ℝ)*z  ≤  s.2.1) :
      ∃ w : ℝ, 0 < w ∧ ((step W s).1:ℝ)  ≤  W*w ∧ (W:ℝ)*w  ≤  (step W s).2.1 ∧
        2*((s.2.2:ℝ)*Real.log 2+Real.log z) =
          ((step W s).2.2:ℝ)*Real.log 2+Real.log w := by
    let bit : ℕ := if 2*W^2  ≤  s.1^2 then 1 else 0
    let d := W*(2^bit)
    have hwr : (0:ℝ) < W := by exact_mod_cast hW
    have hd : 0 < d := by dsimp [d]; positivity
    have hden : (d:ℝ)=(W:ℝ)*(2:ℝ)^bit := by simp [d]
    have lh := Nat.cast_div_le (α:=ℝ) (m:=s.1^2) (n:=d)
    have rh : s.2.1^2 < (s.2.1^2/d+1)*d := by
      have rm := Nat.mod_lt (s.2.1^2) hd
      have de := Nat.mod_add_div (s.2.1^2) d
      rw [Nat.add_mul,one_mul,Nat.mul_comm (s.2.1^2/d) d]
      omega
    have rh' : (s.2.1:ℝ)^2 < ((s.2.1^2/d+1:ℕ):ℝ)*(d:ℝ) := by exact_mod_cast rh
    let w := z^2/(2:ℝ)^bit
    have hw : 0 < w := by dsimp [w]; positivity
    refine ⟨w,hw,?_,?_,?_⟩
    · change ((s.1^2/d:ℕ):ℝ)  ≤  (W:ℝ)*w
      apply lh.trans
      rw [Nat.cast_pow,div_le_iff₀ (show (0:ℝ) < d by exact_mod_cast hd),hden]
      have le := mul_self_le_mul_self (Nat.cast_nonneg (α:=ℝ) s.1) hl
      calc
        (s.1:ℝ)^2  ≤  ((W:ℝ)*z)^2 := by simpa only [sq] using le
        _ = _ := by dsimp [w]; field_simp
    · change (W:ℝ)*w  ≤  ((s.2.1^2/d+1:ℕ):ℝ)
      apply (le_of_mul_le_mul_right (a:=(d:ℝ)) · (by exact_mod_cast hd))
      calc
        _ = ((W:ℝ)*z)^2 := by rw [hden];dsimp [w]; field_simp
        _  ≤  (s.2.1:ℝ)^2 := by
          simpa only [sq] using mul_self_le_mul_self (by positivity : 0  ≤  (W:ℝ)*z) hh
        _  ≤  _ := rh'.le
    · change _ = ((2*s.2.2+bit:ℕ):ℝ)*Real.log 2+Real.log (z^2/(2:ℝ)^bit)
      rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
      push_cast
      ring
  let walk (W n : ℕ) (s : (ℕ × ℕ × ℕ)) := (step W)^[n] s
  have walk_sound {W : ℕ} (hW : 0 < W) (n : ℕ) (s : (ℕ × ℕ × ℕ)) {z : ℝ} (hz : 0 < z)
      (hl : (s.1:ℝ)  ≤  W*z) (hh : (W:ℝ)*z  ≤  s.2.1) :
      ∃ w : ℝ, 0 < w ∧ ((walk W n s).1:ℝ)  ≤  W*w ∧ (W:ℝ)*w  ≤  (walk W n s).2.1 ∧
        (2:ℝ)^n*((s.2.2:ℝ)*Real.log 2+Real.log z) =
          ((walk W n s).2.2:ℝ)*Real.log 2+Real.log w := by
    induction n generalizing s z with
    | zero => exact ⟨z,hz,hl,hh,by simp [walk]⟩
    | succ n ih =>
      obtain ⟨w,hw,hlo,hhi,heq⟩ := step_sound hW s hz hl hh
      obtain ⟨v,hv,vl,vh,veq⟩ := ih (step W s) hw hlo hhi
      exact ⟨v,hv,vl,vh,by rw [pow_succ,mul_assoc,heq]; exact veq⟩
  let W:=h*v*2^e
  let x:ℝ:=u/((v:ℝ)*2^e)
  let st:ℕ × ℕ × ℕ:=(h*u,h*u,e)
  have w0 : 0<W := by dsimp [W];positivity
  have wR : 0<(W:ℝ) := by exact_mod_cast w0
  have xx : 0<x := by dsimp [x];positivity
  have init : (W:ℝ)*x=((h*u:ℕ):ℝ) := by dsimp [x,W];push_cast;field_simp
  obtain ⟨z,hz,lo,up,lg⟩ := walk_sound w0 N st xx init.ge init.le
  change W ≤ (walk W N st).1 ∧ (walk W N st).2.1 ≤ 2*W ∧ (walk W N st).2.2=K at check
  have z1 : 1 ≤ z := by
    have v := (show (W:ℝ) ≤ (walk W N st).1 by exact_mod_cast check.1).trans lo
    simpa only [mul_one] using (le_of_mul_le_mul_left (a:=(W:ℝ)) (by simpa only [mul_one] using v) wR : (1:ℝ) ≤ z)
  have z2 : z ≤ 2 := by
    have v := up.trans (show (((walk W N st).2.1:ℕ):ℝ) ≤ 2*W by exact_mod_cast check.2.1)
    exact le_of_mul_le_mul_left (a:=(W:ℝ)) (by linarith only [v]) wR
  have scale : (e:ℝ)*Real.log 2+Real.log x=Real.log ((u:ℝ)/v) := by
    dsimp [x]
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),Real.log_pow,
      Real.log_div (by positivity) (by positivity)]
    ring
  change (2:ℝ)^N*((e:ℝ)*Real.log 2+Real.log x)=((walk W N st).2.2:ℝ)*Real.log 2+Real.log z at lg
  rw [scale,check.2.2] at lg
  constructor <;> linarith only [lg,Real.log_nonneg z1,Real.log_le_log hz z2]

private theorem bracket_natural_base {p q a b m N P A B Y Z : ℕ} {ε : ℝ}
    (hp : p.Prime) (hq : q.Prime) (ha : 0<a) (hb : 0<b) (hm : 0 < m)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (bp : (P:ℝ)*Real.log 2  ≤ (2:ℝ)^N*Real.log p ∧ (2:ℝ)^N*Real.log p ≤ ((P:ℝ)+1)*Real.log 2)
    (ax : (A:ℝ)*Real.log 2  ≤ (2:ℝ)^N*Real.log (((a:ℝ)+1)/a) ∧ (2:ℝ)^N*Real.log (((a:ℝ)+1)/a) ≤ ((A:ℝ)+1)*Real.log 2)
    (bx : (B:ℝ)*Real.log 2  ≤ (2:ℝ)^N*Real.log (((b:ℝ)+1)/b) ∧ (2:ℝ)^N*Real.log (((b:ℝ)+1)/b) ≤ ((B:ℝ)+1)*Real.log 2)
    (yl : (2:ℝ)^N*Real.log m ≤ ((Y:ℝ)+1)*Real.log 2)
    (zl : (Z:ℝ)*Real.log 2 ≤ (2:ℝ)^N*Real.log ((m:ℝ)+1))
    (low : (Y+1)*(A+1)<P*B) (high : (P+1)*(B+1)<Z*A) : False := by
  let S := (2:ℝ)^N
  let V := Real.log 2
  have sv : 0<S := by dsimp [S];positivity
  have vp : 0<V := Real.log_pos (by norm_num)
  have lq : 0<Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have lp : 0<Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have al : 0<Real.log (((a:ℝ)+1)/a) := Real.log_pos ((lt_div_iff₀ (by positivity)).mpr (by linarith))
  have bl : 0<Real.log (((b:ℝ)+1)/b) := Real.log_pos ((lt_div_iff₀ (by positivity)).mpr (by linarith))
  have aa := congrArg Real.log ep
  have bb := congrArg Real.log eq
  rw [Real.log_rpow (by exact_mod_cast hp.pos)] at aa
  rw [Real.log_rpow (by exact_mod_cast hq.pos)] at bb
  have id : (S*Real.log q)*(S*Real.log (((a:ℝ)+1)/a))=(S*Real.log p)*(S*Real.log (((b:ℝ)+1)/b)) := by rw [←aa,←bb];ring
  rcases le_or_gt q m with qm|mq
  · have bound := (mul_le_mul_of_nonneg_left (Real.log_le_log (show 0<(q:ℝ) by exact_mod_cast hq.pos) (show (q:ℝ) ≤ m by exact_mod_cast qm)) sv.le).trans yl
    have u := mul_le_mul bound ax.2 (mul_pos sv al).le (by positivity)
    have l := mul_le_mul bp.1 bx.1 (show 0 ≤ (B:ℝ)*V by positivity) (mul_pos sv lp).le
    have pre : ((Y:ℝ)+1)*(A+1)<P*B := by exact_mod_cast low
    have cut := mul_lt_mul_of_pos_right pre (sq_pos_of_pos vp)
    change _ ≤ _ at u
    dsimp [S,V] at *;nlinarith only [id,u,l,cut]
  · have ql := zl.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (show (m:ℝ)+1 ≤ q by exact_mod_cast (show m+1 ≤ q by omega))) sv.le)
    have l := mul_le_mul ql ax.1 (show 0 ≤ (A:ℝ)*V by positivity) (mul_pos sv lq).le
    have u := mul_le_mul bp.2 bx.2 (mul_pos sv bl).le (show 0 ≤ ((P:ℝ)+1)*V by positivity)
    have pre : ((P:ℝ)+1)*(B+1)<Z*A := by exact_mod_cast high
    have cut := mul_lt_mul_of_pos_right pre (sq_pos_of_pos vp)
    dsimp [S,V] at *;nlinarith only [id,u,l,cut]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_2_1 :
    (1461501637330902918203684832716283019655932542976:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((2:ℝ)/1) ∧
    (2:ℝ)^160*Real.log ((2:ℝ)/1) ≤ ((1461501637330902918203684832716283019655932542976:ℝ)+1)*Real.log 2 := by
  norm_num
  linarith [(Real.log_pos (by norm_num : (1:ℝ)<2))]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_4_3 :
    (606577984749753679948020652484430968898066323804:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((4:ℝ)/3) ∧
    (2:ℝ)^160*Real.log ((4:ℝ)/3) ≤ ((606577984749753679948020652484430968898066323804:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 4 3 0 160 (2^360) 606577984749753679948020652484430968898066323804 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_3_2 :
    (854923652581149238255664180231852050757866219171:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((3:ℝ)/2) ∧
    (2:ℝ)^160*Real.log ((3:ℝ)/2) ≤ ((854923652581149238255664180231852050757866219171:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 3 2 0 160 (2^360) 854923652581149238255664180231852050757866219171 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_3_1 :
    (2316425289912052156459349012948135070413798762147:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((3:ℝ)/1) ∧
    (2:ℝ)^160*Real.log ((3:ℝ)/1) ≤ ((2316425289912052156459349012948135070413798762147:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 3 1 1 160 (2^360) 2316425289912052156459349012948135070413798762147 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_9_8 :
    (248345667831395558307643527747421081859799895367:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((9:ℝ)/8) ∧
    (2:ℝ)^160*Real.log ((9:ℝ)/8) ≤ ((248345667831395558307643527747421081859799895367:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 9 8 0 160 (2^360) 248345667831395558307643527747421081859799895367 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_10_1 :
    (4855003349773407102685670760447922746603194111992:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((10:ℝ)/1) ∧
    (2:ℝ)^160*Real.log ((10:ℝ)/1) ≤ ((4855003349773407102685670760447922746603194111992:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 10 1 3 160 (2^360) 4855003349773407102685670760447922746603194111992 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_11_1 :
    (5055964974872705667124156087392374807824543452087:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((11:ℝ)/1) ∧
    (2:ℝ)^160*Real.log ((11:ℝ)/1) ≤ ((5055964974872705667124156087392374807824543452087:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 11 1 3 160 (2^360) 5055964974872705667124156087392374807824543452087 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_4_1 :
    (2923003274661805836407369665432566039311865085951:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((4:ℝ)/1) ∧
    (2:ℝ)^160*Real.log ((4:ℝ)/1) ≤ ((2923003274661805836407369665432566039311865085951:ℝ)+1)*Real.log 2 := by
  have e : Real.log (4:ℝ)=2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num
  constructor <;> rw [div_one,e] <;> norm_num <;> linarith [(Real.log_pos (by norm_num : (1:ℝ)<2))]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_5_1 :
    (3393501712442504184481985927731639726947261569016:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((5:ℝ)/1) ∧
    (2:ℝ)^160*Real.log ((5:ℝ)/1) ≤ ((3393501712442504184481985927731639726947261569016:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 5 1 2 160 (2^360) 3393501712442504184481985927731639726947261569016 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_43_1 :
    (7930494823588086427290225218418253463483979400686:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((43:ℝ)/1) ∧
    (2:ℝ)^160*Real.log ((43:ℝ)/1) ≤ ((7930494823588086427290225218418253463483979400686:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 43 1 5 160 (2^360) 7930494823588086427290225218418253463483979400686 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_44_1 :
    (7978968249534511503531525752824940847136408538039:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((44:ℝ)/1) ∧
    (2:ℝ)^160*Real.log ((44:ℝ)/1) ≤ ((7978968249534511503531525752824940847136408538039:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 44 1 5 160 (2^360) 7978968249534511503531525752824940847136408538039 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_81_80 :
    (26192897882092768540670793195768476084203307669:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((81:ℝ)/80) ∧
    (2:ℝ)^160*Real.log ((81:ℝ)/80) ≤ ((26192897882092768540670793195768476084203307669:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 81 80 0 160 (2^360) 26192897882092768540670793195768476084203307669 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_65169810475232806738463_1 :
    (110762271975456984232873093307900605017688792476139:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((65169810475232806738463:ℝ)/1) ∧
    (2:ℝ)^160*Real.log ((65169810475232806738463:ℝ)/1) ≤ ((110762271975456984232873093307900605017688792476139:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 65169810475232806738463 1 75 160 (2^360) 110762271975456984232873093307900605017688792476139 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_65169810475232806738464_1 :
    (110762271975456984232873125661856356196536075796335:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((65169810475232806738464:ℝ)/1) ∧
    (2:ℝ)^160*Real.log ((65169810475232806738464:ℝ)/1) ≤ ((110762271975456984232873125661856356196536075796335:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 65169810475232806738464 1 75 160 (2^360) 110762271975456984232873125661856356196536075796335 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_6_1 :
    (3777926927242955074663033845664418090069731305123:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((6:ℝ)/1) ∧
    (2:ℝ)^160*Real.log ((6:ℝ)/1) ≤ ((3777926927242955074663033845664418090069731305123:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 6 1 2 160 (2^360) 3777926927242955074663033845664418090069731305123 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_7_1 :
    (4102953815156157747466701420553963045838567941448:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((7:ℝ)/1) ∧
    (2:ℝ)^160*Real.log ((7:ℝ)/1) ≤ ((4102953815156157747466701420553963045838567941448:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 7 1 2 160 (2^360) 4102953815156157747466701420553963045838567941448 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_14_1 :
    (5564455452487060665670386253270246065494500484424:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((14:ℝ)/1) ∧
    (2:ℝ)^160*Real.log ((14:ℝ)/1) ≤ ((5564455452487060665670386253270246065494500484424:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 14 1 3 160 (2^360) 5564455452487060665670386253270246065494500484424 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_15_1 :
    (5709927002354556340941334940679774797361060331164:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((15:ℝ)/1) ∧
    (2:ℝ)^160*Real.log ((15:ℝ)/1) ≤ ((5709927002354556340941334940679774797361060331164:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 15 1 3 160 (2^360) 5709927002354556340941334940679774797361060331164 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_642_1 :
    (13630591965880459176418638092794698400677835074041:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((642:ℝ)/1) ∧
    (2:ℝ)^160*Real.log ((642:ℝ)/1) ≤ ((13630591965880459176418638092794698400677835074041:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 642 1 9 160 (2^360) 13630591965880459176418638092794698400677835074041 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_643_1 :
    (13633873680417536797467513431532247162953918884223:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((643:ℝ)/1) ∧
    (2:ℝ)^160*Real.log ((643:ℝ)/1) ≤ ((13633873680417536797467513431532247162953918884223:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 643 1 9 160 (2^360) 13633873680417536797467513431532247162953918884223 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_5_4 :
    (470498437780698348074616262299073687635396483064:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((5:ℝ)/4) ∧
    (2:ℝ)^160*Real.log ((5:ℝ)/4) ≤ ((470498437780698348074616262299073687635396483064:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 5 4 0 160 (2^360) 470498437780698348074616262299073687635396483064 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_148_1 :
    (10536627898127498798115970397653281846569879305684:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((148:ℝ)/1) ∧
    (2:ℝ)^160*Real.log ((148:ℝ)/1) ≤ ((10536627898127498798115970397653281846569879305684:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 148 1 7 160 (2^360) 10536627898127498798115970397653281846569879305684 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_149_1 :
    (10550826612823161063894275409786772822186026085275:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((149:ℝ)/1) ∧
    (2:ℝ)^160*Real.log ((149:ℝ)/1) ≤ ((10550826612823161063894275409786772822186026085275:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 149 1 7 160 (2^360) 10550826612823161063894275409786772822186026085275 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_8_7 :
    (281551096836551007144353077594886013129229687479:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((8:ℝ)/7) ∧
    (2:ℝ)^160*Real.log ((8:ℝ)/7) ≤ ((281551096836551007144353077594886013129229687479:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 8 7 0 160 (2^360) 281551096836551007144353077594886013129229687479 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_24367_1 :
    (21297938712107330861197946169704744483871915296212:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((24367:ℝ)/1) ∧
    (2:ℝ)^160*Real.log ((24367:ℝ)/1) ≤ ((21297938712107330861197946169704744483871915296212:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 24367 1 14 160 (2^360) 21297938712107330861197946169704744483871915296212 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_24368_1 :
    (21298025241343597376493095198685874369175134432805:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((24368:ℝ)/1) ∧
    (2:ℝ)^160*Real.log ((24368:ℝ)/1) ≤ ((21298025241343597376493095198685874369175134432805:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 24368 1 14 160 (2^360) 21298025241343597376493095198685874369175134432805 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_17_1 :
    (5973833635016595554187791050441227667336596585722:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((17:ℝ)/1) ∧
    (2:ℝ)^160*Real.log ((17:ℝ)/1) ≤ ((5973833635016595554187791050441227667336596585722:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 17 1 4 160 (2^360) 5973833635016595554187791050441227667336596585722 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_17_16 :
    (127827085692983881373051719576095588712866413818:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((17:ℝ)/16) ∧
    (2:ℝ)^160*Real.log ((17:ℝ)/16) ≤ ((127827085692983881373051719576095588712866413818:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 17 16 0 160 (2^360) 127827085692983881373051719576095588712866413818 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_117016679425406_1 :
    (68301390048810159090911549621249270686172657535759:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((117016679425406:ℝ)/1) ∧
    (2:ℝ)^160*Real.log ((117016679425406:ℝ)/1) ≤ ((68301390048810159090911549621249270686172657535759:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 117016679425406 1 46 160 (2^360) 68301390048810159090911549621249270686172657535759 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_117016679425407_1 :
    (68301390048810177109720276564146013632849257118253:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((117016679425407:ℝ)/1) ∧
    (2:ℝ)^160*Real.log ((117016679425407:ℝ)/1) ≤ ((68301390048810177109720276564146013632849257118253:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 117016679425407 1 46 160 (2^360) 68301390048810177109720276564146013632849257118253 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_31_1 :
    (7240566019289136237445811818039987460718171648466:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((31:ℝ)/1) ∧
    (2:ℝ)^160*Real.log ((31:ℝ)/1) ≤ ((7240566019289136237445811818039987460718171648466:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 31 1 4 160 (2^360) 7240566019289136237445811818039987460718171648466 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_32_31 :
    (66942167365378353572612345541427637561491066413:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((32:ℝ)/31) ∧
    (2:ℝ)^160*Real.log ((32:ℝ)/31) ≤ ((66942167365378353572612345541427637561491066413:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 32 31 0 160 (2^360) 66942167365378353572612345541427637561491066413 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_362960530189657732690368104418358_1 :
    (158078226458298078303332614719331168463625082664770:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((362960530189657732690368104418358:ℝ)/1) ∧
    (2:ℝ)^160*Real.log ((362960530189657732690368104418358:ℝ)/1) ≤ ((158078226458298078303332614719331168463625082664770:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 362960530189657732690368104418358 1 108 160 (2^360) 158078226458298078303332614719331168463625082664770 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem log_362960530189657732690368104418359_1 :
    (158078226458298078303332614719331174272799880063923:ℝ)*Real.log 2  ≤ (2:ℝ)^160*Real.log ((362960530189657732690368104418359:ℝ)/1) ∧
    (2:ℝ)^160*Real.log ((362960530189657732690368104418359:ℝ)/1) ≤ ((158078226458298078303332614719331174272799880063923:ℝ)+1)*Real.log 2 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using log_interval_nat 362960530189657732690368104418359 1 108 160 (2^360) 158078226458298078303332614719331174272799880063923 (by decide) (by decide) (by decide) (by decide +kernel)

theorem no_level_two_2_3 {q : ℕ} {ε : ℝ} (hq : q.Prime)
    (ep : (2:ℝ)^ε=((3:ℝ)+1)/3) (eq : (q:ℝ)^ε=((2:ℝ)+1)/2) : False := by
  apply bracket_natural_base (p:=2) (a:=3) (b:=2) (N:=160) (m:=2)
    (P:=1461501637330902918203684832716283019655932542976) (A:=606577984749753679948020652484430968898066323804) (B:=854923652581149238255664180231852050757866219171) (Y:=1461501637330902918203684832716283019655932542976) (Z:=2316425289912052156459349012948135070413798762147)
    (by decide) hq (by decide) (by decide) (by decide) (by simpa using ep) (by simpa using eq)
  · simpa only [Nat.cast_one,Nat.cast_ofNat,div_one,show (1:ℝ)+1=2 by norm_num] using log_2_1
  · simpa only [Nat.cast_ofNat,show (3:ℝ)+1=4 by norm_num] using log_4_3
  · simpa only [Nat.cast_ofNat,show (2:ℝ)+1=3 by norm_num] using log_3_2
  · simpa only [div_one,Nat.cast_ofNat] using log_2_1.2
  · simpa only [div_one,Nat.cast_ofNat,show (2:ℝ)+1=3 by norm_num] using log_3_1.1
  · decide +kernel
  · decide +kernel

theorem no_level_two_2_8 {q : ℕ} {ε : ℝ} (hq : q.Prime)
    (ep : (2:ℝ)^ε=((8:ℝ)+1)/8) (eq : (q:ℝ)^ε=((2:ℝ)+1)/2) : False := by
  apply bracket_natural_base (p:=2) (a:=8) (b:=2) (N:=160) (m:=10)
    (P:=1461501637330902918203684832716283019655932542976) (A:=248345667831395558307643527747421081859799895367) (B:=854923652581149238255664180231852050757866219171) (Y:=4855003349773407102685670760447922746603194111992) (Z:=5055964974872705667124156087392374807824543452087)
    (by decide) hq (by decide) (by decide) (by decide) (by simpa using ep) (by simpa using eq)
  · simpa only [Nat.cast_one,Nat.cast_ofNat,div_one,show (1:ℝ)+1=2 by norm_num] using log_2_1
  · simpa only [Nat.cast_ofNat,show (8:ℝ)+1=9 by norm_num] using log_9_8
  · simpa only [Nat.cast_ofNat,show (2:ℝ)+1=3 by norm_num] using log_3_2
  · simpa only [div_one,Nat.cast_ofNat] using log_10_1.2
  · simpa only [div_one,Nat.cast_ofNat,show (10:ℝ)+1=11 by norm_num] using log_11_1.1
  · decide +kernel
  · decide +kernel

theorem no_level_two_3_3 {q : ℕ} {ε : ℝ} (hq : q.Prime)
    (ep : (3:ℝ)^ε=((3:ℝ)+1)/3) (eq : (q:ℝ)^ε=((2:ℝ)+1)/2) : False := by
  apply bracket_natural_base (p:=3) (a:=3) (b:=2) (N:=160) (m:=4)
    (P:=2316425289912052156459349012948135070413798762147) (A:=606577984749753679948020652484430968898066323804) (B:=854923652581149238255664180231852050757866219171) (Y:=2923003274661805836407369665432566039311865085951) (Z:=3393501712442504184481985927731639726947261569016)
    (by decide) hq (by decide) (by decide) (by decide) (by simpa using ep) (by simpa using eq)
  · simpa only [Nat.cast_ofNat,div_one] using log_3_1
  · simpa only [Nat.cast_ofNat,show (3:ℝ)+1=4 by norm_num] using log_4_3
  · simpa only [Nat.cast_ofNat,show (2:ℝ)+1=3 by norm_num] using log_3_2
  · simpa only [div_one,Nat.cast_ofNat] using log_4_1.2
  · simpa only [div_one,Nat.cast_ofNat,show (4:ℝ)+1=5 by norm_num] using log_5_1.1
  · decide +kernel
  · decide +kernel

theorem no_level_two_3_8 {q : ℕ} {ε : ℝ} (hq : q.Prime)
    (ep : (3:ℝ)^ε=((8:ℝ)+1)/8) (eq : (q:ℝ)^ε=((2:ℝ)+1)/2) : False := by
  apply bracket_natural_base (p:=3) (a:=8) (b:=2) (N:=160) (m:=43)
    (P:=2316425289912052156459349012948135070413798762147) (A:=248345667831395558307643527747421081859799895367) (B:=854923652581149238255664180231852050757866219171) (Y:=7930494823588086427290225218418253463483979400686) (Z:=7978968249534511503531525752824940847136408538039)
    (by decide) hq (by decide) (by decide) (by decide) (by simpa using ep) (by simpa using eq)
  · simpa only [Nat.cast_ofNat,div_one] using log_3_1
  · simpa only [Nat.cast_ofNat,show (8:ℝ)+1=9 by norm_num] using log_9_8
  · simpa only [Nat.cast_ofNat,show (2:ℝ)+1=3 by norm_num] using log_3_2
  · simpa only [div_one,Nat.cast_ofNat] using log_43_1.2
  · simpa only [div_one,Nat.cast_ofNat,show (43:ℝ)+1=44 by norm_num] using log_44_1.1
  · decide +kernel
  · decide +kernel

theorem no_level_two_5_80 {q : ℕ} {ε : ℝ} (hq : q.Prime)
    (ep : (5:ℝ)^ε=((80:ℝ)+1)/80) (eq : (q:ℝ)^ε=((2:ℝ)+1)/2) : False := by
  apply bracket_natural_base (p:=5) (a:=80) (b:=2) (N:=160) (m:=65169810475232806738463)
    (P:=3393501712442504184481985927731639726947261569016) (A:=26192897882092768540670793195768476084203307669) (B:=854923652581149238255664180231852050757866219171) (Y:=110762271975456984232873093307900605017688792476139) (Z:=110762271975456984232873125661856356196536075796335)
    (by decide) hq (by decide) (by decide) (by decide) (by simpa using ep) (by simpa using eq)
  · simpa only [Nat.cast_ofNat,div_one] using log_5_1
  · simpa only [Nat.cast_ofNat,show (80:ℝ)+1=81 by norm_num] using log_81_80
  · simpa only [Nat.cast_ofNat,show (2:ℝ)+1=3 by norm_num] using log_3_2
  · simpa only [div_one,Nat.cast_ofNat] using log_65169810475232806738463_1.2
  · simpa only [div_one,Nat.cast_ofNat,show (65169810475232806738463:ℝ)+1=65169810475232806738464 by norm_num] using log_65169810475232806738464_1.1
  · decide +kernel
  · decide +kernel

theorem no_level_one_3_2 {q : ℕ} {ε : ℝ} (hq : q.Prime)
    (ep : (3:ℝ)^ε=((2:ℝ)+1)/2) (eq : (q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  apply bracket_natural_base (p:=3) (a:=2) (b:=1) (N:=160) (m:=6)
    (P:=2316425289912052156459349012948135070413798762147) (A:=854923652581149238255664180231852050757866219171) (B:=1461501637330902918203684832716283019655932542976) (Y:=3777926927242955074663033845664418090069731305123) (Z:=4102953815156157747466701420553963045838567941448)
    (by decide) hq (by decide) (by decide) (by decide) (by simpa using ep) (by simpa using eq)
  · simpa only [Nat.cast_ofNat,div_one] using log_3_1
  · simpa only [Nat.cast_ofNat,show (2:ℝ)+1=3 by norm_num] using log_3_2
  · simpa only [Nat.cast_one,Nat.cast_ofNat,show (1:ℝ)+1=2 by norm_num] using log_2_1
  · simpa only [div_one,Nat.cast_ofNat] using log_6_1.2
  · simpa only [div_one,Nat.cast_ofNat,show (6:ℝ)+1=7 by norm_num] using log_7_1.1
  · decide +kernel
  · decide +kernel

theorem no_level_one_3_3 {q : ℕ} {ε : ℝ} (hq : q.Prime)
    (ep : (3:ℝ)^ε=((3:ℝ)+1)/3) (eq : (q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  apply bracket_natural_base (p:=3) (a:=3) (b:=1) (N:=160) (m:=14)
    (P:=2316425289912052156459349012948135070413798762147) (A:=606577984749753679948020652484430968898066323804) (B:=1461501637330902918203684832716283019655932542976) (Y:=5564455452487060665670386253270246065494500484424) (Z:=5709927002354556340941334940679774797361060331164)
    (by decide) hq (by decide) (by decide) (by decide) (by simpa using ep) (by simpa using eq)
  · simpa only [Nat.cast_ofNat,div_one] using log_3_1
  · simpa only [Nat.cast_ofNat,show (3:ℝ)+1=4 by norm_num] using log_4_3
  · simpa only [Nat.cast_one,Nat.cast_ofNat,show (1:ℝ)+1=2 by norm_num] using log_2_1
  · simpa only [div_one,Nat.cast_ofNat] using log_14_1.2
  · simpa only [div_one,Nat.cast_ofNat,show (14:ℝ)+1=15 by norm_num] using log_15_1.1
  · decide +kernel
  · decide +kernel

theorem no_level_one_3_8 {q : ℕ} {ε : ℝ} (hq : q.Prime)
    (ep : (3:ℝ)^ε=((8:ℝ)+1)/8) (eq : (q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  apply bracket_natural_base (p:=3) (a:=8) (b:=1) (N:=160) (m:=642)
    (P:=2316425289912052156459349012948135070413798762147) (A:=248345667831395558307643527747421081859799895367) (B:=1461501637330902918203684832716283019655932542976) (Y:=13630591965880459176418638092794698400677835074041) (Z:=13633873680417536797467513431532247162953918884223)
    (by decide) hq (by decide) (by decide) (by decide) (by simpa using ep) (by simpa using eq)
  · simpa only [Nat.cast_ofNat,div_one] using log_3_1
  · simpa only [Nat.cast_ofNat,show (8:ℝ)+1=9 by norm_num] using log_9_8
  · simpa only [Nat.cast_one,Nat.cast_ofNat,show (1:ℝ)+1=2 by norm_num] using log_2_1
  · simpa only [div_one,Nat.cast_ofNat] using log_642_1.2
  · simpa only [div_one,Nat.cast_ofNat,show (642:ℝ)+1=643 by norm_num] using log_643_1.1
  · decide +kernel
  · decide +kernel

theorem no_level_one_5_4 {q : ℕ} {ε : ℝ} (hq : q.Prime)
    (ep : (5:ℝ)^ε=((4:ℝ)+1)/4) (eq : (q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  apply bracket_natural_base (p:=5) (a:=4) (b:=1) (N:=160) (m:=148)
    (P:=3393501712442504184481985927731639726947261569016) (A:=470498437780698348074616262299073687635396483064) (B:=1461501637330902918203684832716283019655932542976) (Y:=10536627898127498798115970397653281846569879305684) (Z:=10550826612823161063894275409786772822186026085275)
    (by decide) hq (by decide) (by decide) (by decide) (by simpa using ep) (by simpa using eq)
  · simpa only [Nat.cast_ofNat,div_one] using log_5_1
  · simpa only [Nat.cast_ofNat,show (4:ℝ)+1=5 by norm_num] using log_5_4
  · simpa only [Nat.cast_one,Nat.cast_ofNat,show (1:ℝ)+1=2 by norm_num] using log_2_1
  · simpa only [div_one,Nat.cast_ofNat] using log_148_1.2
  · simpa only [div_one,Nat.cast_ofNat,show (148:ℝ)+1=149 by norm_num] using log_149_1.1
  · decide +kernel
  · decide +kernel

theorem no_level_one_7_7 {q : ℕ} {ε : ℝ} (hq : q.Prime)
    (ep : (7:ℝ)^ε=((7:ℝ)+1)/7) (eq : (q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  apply bracket_natural_base (p:=7) (a:=7) (b:=1) (N:=160) (m:=24367)
    (P:=4102953815156157747466701420553963045838567941448) (A:=281551096836551007144353077594886013129229687479) (B:=1461501637330902918203684832716283019655932542976) (Y:=21297938712107330861197946169704744483871915296212) (Z:=21298025241343597376493095198685874369175134432805)
    (by decide) hq (by decide) (by decide) (by decide) (by simpa using ep) (by simpa using eq)
  · simpa only [Nat.cast_ofNat,div_one] using log_7_1
  · simpa only [Nat.cast_ofNat,show (7:ℝ)+1=8 by norm_num] using log_8_7
  · simpa only [Nat.cast_one,Nat.cast_ofNat,show (1:ℝ)+1=2 by norm_num] using log_2_1
  · simpa only [div_one,Nat.cast_ofNat] using log_24367_1.2
  · simpa only [div_one,Nat.cast_ofNat,show (24367:ℝ)+1=24368 by norm_num] using log_24368_1.1
  · decide +kernel
  · decide +kernel

theorem no_level_one_17_16 {q : ℕ} {ε : ℝ} (hq : q.Prime)
    (ep : (17:ℝ)^ε=((16:ℝ)+1)/16) (eq : (q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  apply bracket_natural_base (p:=17) (a:=16) (b:=1) (N:=160) (m:=117016679425406)
    (P:=5973833635016595554187791050441227667336596585722) (A:=127827085692983881373051719576095588712866413818) (B:=1461501637330902918203684832716283019655932542976) (Y:=68301390048810159090911549621249270686172657535759) (Z:=68301390048810177109720276564146013632849257118253)
    (by decide) hq (by decide) (by decide) (by decide) (by simpa using ep) (by simpa using eq)
  · simpa only [Nat.cast_ofNat,div_one] using log_17_1
  · simpa only [Nat.cast_ofNat,show (16:ℝ)+1=17 by norm_num] using log_17_16
  · simpa only [Nat.cast_one,Nat.cast_ofNat,show (1:ℝ)+1=2 by norm_num] using log_2_1
  · simpa only [div_one,Nat.cast_ofNat] using log_117016679425406_1.2
  · simpa only [div_one,Nat.cast_ofNat,show (117016679425406:ℝ)+1=117016679425407 by norm_num] using log_117016679425407_1.1
  · decide +kernel
  · decide +kernel

theorem no_level_one_31_31 {q : ℕ} {ε : ℝ} (hq : q.Prime)
    (ep : (31:ℝ)^ε=((31:ℝ)+1)/31) (eq : (q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  apply bracket_natural_base (p:=31) (a:=31) (b:=1) (N:=160) (m:=362960530189657732690368104418358)
    (P:=7240566019289136237445811818039987460718171648466) (A:=66942167365378353572612345541427637561491066413) (B:=1461501637330902918203684832716283019655932542976) (Y:=158078226458298078303332614719331168463625082664770) (Z:=158078226458298078303332614719331174272799880063923)
    (by decide) hq (by decide) (by decide) (by decide) (by simpa using ep) (by simpa using eq)
  · simpa only [Nat.cast_ofNat,div_one] using log_31_1
  · simpa only [Nat.cast_ofNat,show (31:ℝ)+1=32 by norm_num] using log_32_31
  · simpa only [Nat.cast_one,Nat.cast_ofNat,show (1:ℝ)+1=2 by norm_num] using log_2_1
  · simpa only [div_one,Nat.cast_ofNat] using log_362960530189657732690368104418358_1.2
  · simpa only [div_one,Nat.cast_ofNat,show (362960530189657732690368104418358:ℝ)+1=362960530189657732690368104418359 by norm_num] using log_362960530189657732690368104418359_1.1
  · decide +kernel
  · decide +kernel

end OMA.R_oeis_a000705_R4.Dual


namespace OMA.R_oeis_a000705_R4.Dual
open OMA.R_oeis_a000705_R4.UnitNeighbors OMA.R_oeis_a000705_R4.OddRay
private theorem free_two_shape (rank : type_of% @PriceTranscendence.valuation_minor) {α : ℝ} (irr : Irrational α) {q : ℕ} (hq : q.Prime) (qt : 3 < q)
    (qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ)) {n m : ℕ} (h2 : n=2) (hm : 0 < m) (ne : m≠n)
    (rn : ∃ z : ℚ, (((n:ℝ)+1)/n)^α=(z:ℝ)) (rm : ∃ z : ℚ, (((m:ℝ)+1)/m)^α=(z:ℝ)) : q=5 ∧ m=80 := by
  have hn : 2 ≤ n := by omega
  have nd : ¬q ∣ n := fun d => (Nat.le_of_dvd (by omega) d).not_gt (by omega)
  have nn : ¬q ∣ n+1 := fun d => (Nat.le_of_dvd (by omega) d).not_gt (by omega)
  have odd : 2 < q := by omega
  by_cases md : q ∣ m+1
  · exact (no_free_and_numerator rank irr hq odd qr (by omega) hm rn rm nd nn md).elim
  have par := parity_of_numerators rank irr hq odd qr (by omega) hm rn rm ⟨fun e => (nn e).elim,fun e => (md e).elim⟩
  have h := fun {r} (hr : r.Prime) (ne : r ≠ q) => exponents_outside rank irr hq odd qr (by omega) hm rn rm par hr ne
  let u := n.factorization 2+(n+1).factorization 2
  let v := m.factorization 2+(m+1).factorization 2
  have hn0 : 0 < n := by omega
  have hu : 0 < u := (two_weight hn0).1
  have hv : 0 < v := (two_weight hm).1
  have unstrip {k : ℕ} (nk : ¬q ∣ k) : ordCompl[q] k = k := by
    simp [Nat.factorization_eq_zero_of_not_dvd nk]
  have e1 : (ordCompl[q] m)^u = n^v := by
    simpa only [unstrip nd] using stripped_power hn0 hm (fun _ hr ne => (h hr ne).2)
  have e2 : (m+1)^u=(n+1)^v := by
    simpa only [unstrip nn,unstrip md] using stripped_power (Nat.succ_pos n) (Nat.succ_pos m) (fun _ hr ne => (h hr ne).1)
  obtain ⟨x,mx,nx⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hu.ne') e1
  obtain ⟨y,my,ny⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hu.ne') e2
  have pos : 0 < u/(u.gcd v) := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hu)
  have one := consecutive_powers hn0 pos nx ny
  rw [one,pow_one] at nx ny
  let k := v/u.gcd v
  have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd hv (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_left _ hu)
  have em : m+1=(n+1)^k := by simpa only [←ny] using my
  have div : n^k ∣ (n+1)^k-1 := by
    rw [←em,Nat.add_sub_cancel]
    have d := Nat.ordCompl_dvd m q
    simpa only [mx,←nx] using d
  have e : ordCompl[q] m = n^k := by simpa only [←nx] using mx 
  subst n
  rcases two_power_levels hk div with h|h|h
  · rw [h] at em; norm_num at em;omega
  · rw [h] at em e
    norm_num at em e
    have m8 : m=8 := by omega
    subst m
    have d : q ∣ 8 := by by_contra no;rw [unstrip no] at e;omega
    have q2 := hq.dvd_of_dvd_pow (show q ∣ 2^3 from d)
    exact ((Nat.le_of_dvd (by decide) q2).not_gt odd).elim
  · rw [h] at em e
    norm_num at em e
    have m80 : m=80 := by omega
    subst m
    have d : q ∣ 80 := by by_contra no;rw [unstrip no] at e;omega
    have parts := hq.dvd_mul.mp (show q ∣ 2^4 * 5 from d)
    rcases parts with d|d
    · exact ((Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow d)).not_gt odd).elim
    · exact ⟨(Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp d,rfl⟩


private theorem lifted_twice {P : ℕ} {X Y : ℚ} {α : ℝ} {i j k : ℤ} (pp : 0<P) (xpos : 0<X)
    (ypos : 0<Y) (rp : ∃ z : ℚ, (P:ℝ)^α=(z:ℝ)) (rx : (X:ℝ)^α=(Y:ℝ))
    (relation : X^i*Y^j=(P:ℚ)^k) :
    (∃ z : ℚ, (P:ℝ)^((j:ℝ)*α)=(z:ℝ)) ∧
    (∃ z : ℚ, (X:ℝ)^((j:ℝ)*α)=(z:ℝ)) ∧
    (∃ z : ℚ, (Y:ℝ)^((j:ℝ)*α)=(z:ℝ)) := by
  obtain ⟨z,hz⟩ := rp
  have xr : (0:ℝ)<X := by exact_mod_cast xpos
  have yr : (0:ℝ)<Y := by exact_mod_cast ypos
  have Pr : (0:ℝ)<P := by exact_mod_cast pp
  have rel : (Y:ℝ)^j=(P:ℝ)^k/(X:ℝ)^i := by
    apply (eq_div_iff (zpow_ne_zero _ xr.ne')).mpr
    rw [mul_comm]
    simpa only [Rat.cast_mul,Rat.cast_zpow,Rat.cast_natCast] using congrArg (fun t : ℚ => (t:ℝ)) relation
  constructor
  · refine ⟨z^j,?_⟩
    rw [mul_comm (j:ℝ),Real.rpow_mul_intCast Pr.le,hz];norm_cast
  constructor
  · refine ⟨Y^j,?_⟩
    rw [mul_comm (j:ℝ),Real.rpow_mul_intCast xr.le,rx];norm_cast
  · refine ⟨z^k/Y^i,?_⟩
    rw [Real.rpow_intCast_mul yr.le,rel,Real.div_rpow (zpow_pos Pr _).le (zpow_pos xr _).le,
      ←Real.rpow_zpow_comm Pr.le,←Real.rpow_zpow_comm xr.le,hz,rx];norm_cast


private theorem fifth_power_bound (n : ℕ) (hn : 8≤n) : (n+1)^5 ≤ 2^(2*n+1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have cmp : 9*(n+2)≤10*(n+1) := by omega
    have r := Nat.pow_le_pow_left cmp 5
    rw [mul_pow,mul_pow] at r
    have s := Nat.mul_le_mul_right ((n+1)^5) (by decide : 10^5≤4*9^5)
    have g : (n+2)^5≤4*(n+1)^5 := by
      apply Nat.le_of_mul_le_mul_left (show 9^5*(n+2)^5≤9^5*(4*(n+1)^5) from ?_) (by decide)
      exact r.trans (s.trans_eq (by ac_rfl))
    rw [show 2*(n+1)+1=2*n+1+2 by omega,pow_add]
    exact g.trans (by simpa [mul_comm] using Nat.mul_le_mul_left 4 ih)

theorem second_prime_exceeds_level {p q a : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime)
    (pq : p<q) (ha : 0<a) (he : 0<ε) (ep : (p:ℝ)^ε=((a:ℝ)+1)/a)
    (eq : (q:ℝ)^ε=((2:ℝ)+1)/2) : a+1<q := by
  by_contra! le
  obtain ⟨ba,lo,up⟩ := necessary_power_window (b:=2) hp.pos pq ha (by decide) he ep (by simpa using eq)
  have sm : a≤7 := by
    by_contra! big
    exact up.not_ge (((Nat.pow_le_pow_left le 5).trans (fifth_power_bound a big)).trans (Nat.pow_le_pow_left hp.two_le _))
  have q8 : q≤8 := by omega
  have qt:=hp.two_le.trans_lt pq
  have qcases : q=3 ∨ q=5 ∨ q=7 := by interval_cases q <;> first | omega | norm_num at hq
  rcases qcases with q3|q5|q7
  · exact first_pair_level_two hp hq pq ha he ep (by simpa using eq) q3
  · subst q;exact fifth_prime_second_level hp pq ha he ep (by simpa using eq)
  · subst q
    have pp : p=2 ∨ p=3 ∨ p=5 := by have := hp.two_le;interval_cases p <;> first | omega | norm_num at hp
    have aa : a=6 ∨ a=7 := by omega
    rcases pp with rfl|rfl|rfl <;> rcases aa with rfl|rfl
    · exact no_strict_cut (p:=2) (q:=7) (a:=6) (b:=2) (by decide) (by decide) (by decide) (by decide) he (by simpa using ep) (by simpa using eq) ⟨8,3,by decide +kernel⟩
    · exact no_strict_cut (p:=2) (q:=7) (a:=7) (b:=2) (by decide) (by decide) (by decide) (by decide) he (by simpa using ep) (by simpa using eq) ⟨3,1,by decide +kernel⟩
    · exact no_strict_cut (p:=3) (q:=7) (a:=6) (b:=2) (by decide) (by decide) (by decide) (by decide) he (by simpa using ep) (by simpa using eq) ⟨2,1,by decide +kernel⟩
    · exact no_strict_cut (p:=3) (q:=7) (a:=7) (b:=2) (by decide) (by decide) (by decide) (by decide) he (by simpa using ep) (by simpa using eq) ⟨2,1,by decide +kernel⟩
    · exact no_strict_cut (p:=5) (q:=7) (a:=6) (b:=2) (by decide) (by decide) (by decide) (by decide) he (by simpa using ep) (by simpa using eq) ⟨2,1,by decide +kernel⟩
    · exact no_strict_cut (p:=5) (q:=7) (a:=7) (b:=2) (by decide) (by decide) (by decide) (by decide) he (by simpa using ep) (by simpa using eq) ⟨2,1,by decide +kernel⟩

theorem dependent_level_two (rank : type_of% @PriceTranscendence.valuation_minor) {p q a : ℕ} {ε : ℝ} {i j k l : ℤ}
    (hp : p.Prime) (hq : q.Prime) (pq : p<q) (ha : 0<a) (he : 0<ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((2:ℝ)+1)/2)
    (nz : i≠0 ∨ j≠0) (rel : ((((a:ℚ)+1)/a))^i*((((2:ℚ)+1)/2))^j=(p:ℚ)^k*(q:ℚ)^l) : False := by
  have b0 : 0<(2:ℕ) := by decide
  have ba := (necessary_power_window (b:=2) hp.pos pq ha b0 he ep (by simpa using eq)).1
  have big := second_prime_exceeds_level hp hq pq ha he ep eq
  have out := individual_outside (b:=2) hp hq pq ha b0 he ep (by simpa using eq)
  obtain ⟨ine,jne⟩ := outside_coefficients hp hq ha b0 out.1 (out.2 (by decide)) nz rel
  have az : 0<(((a:ℚ)+1)/a) := by positivity
  have bz : 0<(((2:ℚ)+1)/2) := by norm_num
  have pv : 0<(p:ℚ) := by exact_mod_cast hp.pos
  have qv : 0<(q:ℚ) := by exact_mod_cast hq.pos
  have eqv := congrArg (padicValRat q) rel
  rw [vlinear hq az.ne' bz.ne',vlinear hq pv.ne' qv.ne',vprime_other hq hp pq.ne.symm,padicValRat.self hq.one_lt] at eqv
  have av : padicValRat q ((((a:ℚ)+1)/a))=0 := vneighbor_large hq ha big
  have bv : padicValRat q ((((2:ℚ)+1)/2))=0 := vneighbor_large (a:=2) hq b0 (by omega : 2+1<q)
  have lz : l=0 := by rw [av,bv] at eqv;omega
  have one : ((((a:ℚ)+1)/a))^i*((((2:ℚ)+1)/2))^j=(p:ℚ)^k := by simpa [lz] using rel
  by_cases bigp : 3<p
  · let α:=Real.log q/Real.log p
    have irr : Irrational α := irrational_prime_slope hq hp pq.ne.symm
    have rx : (((((a:ℚ)+1)/a):ℚ):ℝ)^α=(((((2:ℚ)+1)/2):ℚ):ℝ) := by
      push_cast;simpa using level_image (b:=a) (a:=2) hq hp (by simpa using eq) ep
    obtain ⟨pr,ar,br⟩ := lifted_twice hp.pos az bz
      (show ∃ z:ℚ,(p:ℝ)^α=(z:ℝ) from ⟨q,by simpa [α] using prime_power_of_slope hq hp⟩) rx one
    have tr : ∃ z:ℚ,((((2:ℕ):ℝ)+1)/2)^((j:ℝ)*α)=(z:ℝ) := by simpa using br
    have nr : ∃ z:ℚ,(((a:ℝ)+1)/a)^((j:ℝ)*α)=(z:ℝ) := by simpa using ar
    obtain ⟨p5,a80⟩ := free_two_shape rank (irr.intCast_mul jne) hp bigp pr (n:=2) rfl ha ba.ne.symm tr nr
    subst p;subst a
    exact no_level_two_5_80 hq (by simpa using ep) eq
  · have pc : p=2 ∨ p=3 := by have := hp.two_le;omega
    have support (r : ℕ) (hr : r.Prime) (hit : r∣a*(a+1)) : r=2 ∨ r=3 := by
      by_contra! no
      have rp : r≠p := by rcases pc with h|h <;> omega
      have va : padicValRat r ((((a:ℚ)+1)/a))≠0 := neighbor_nonzero hr ha hit
      have vb : padicValRat r ((((2:ℚ)+1)/2))=0 := by
        have : 3<r := by have := hr.two_le;omega
        exact vneighbor_large hr b0 this
      have v := congrArg (padicValRat r) one
      letI : Fact r.Prime := ⟨hr⟩
      rw [vlinear hr az.ne' bz.ne',padicValRat.zpow,vprime_other hr hp rp,vb] at v
      exact mul_ne_zero ine va (by simpa using v)
    have ac : a=3 ∨ a=8 := by
      rcases SmoothNeighbors.smooth_pair Nat.prime_three (by decide) (by omega) support with c|c|c <;> omega
    rcases pc with rfl|rfl <;> rcases ac with rfl|rfl
    · exact no_level_two_2_3 hq (by simpa using ep) eq
    · exact no_level_two_2_8 hq (by simpa using ep) eq
    · exact no_level_two_3_3 hq (by simpa using ep) eq
    · exact no_level_two_3_8 hq (by simpa using ep) eq
end OMA.R_oeis_a000705_R4.Dual


namespace OMA.R_oeis_a000705_R4.Dual
private theorem tiny_near_prime {p n : ℕ} (hp : p.Prime) (odd : 2<p) (small : p<127)
    (shape : (n=p ∧ ∃ t:ℕ,n+1=2^t) ∨ (n+1=p ∧ ∃ t:ℕ,n=2^t) ∨ (p=3 ∧ n=8)) :
    (p=3 ∧ (n=2 ∨ n=3 ∨ n=8)) ∨ (p=5 ∧ n=4) ∨ (p=7 ∧ n=7) ∨
      (p=17 ∧ n=16) ∨ (p=31 ∧ n=31) := by
  have cases {k : ℕ} (near : p+1=2^k ∨ p=2^k+1) : k≤6 := by
    by_contra! hi
    have := Nat.pow_le_pow_right (by decide : 0<2) hi
    norm_num at this
    rcases near with h|h <;> omega
  have composite {v : ℕ} (cv : ¬v.Prime) : p≠v := fun e => cv (e ▸ hp)
  have n9 := composite (v:=9) (by decide)
  have n15 := composite (v:=15) (by decide)
  have n33 := composite (v:=33) (by decide)
  have n63 := composite (v:=63) (by decide)
  have n65 := composite (v:=65) (by decide)
  rcases shape with ⟨np,t,h⟩|⟨h,t,e⟩|⟨pp,nn⟩
  · have bound := cases (k:=t) (Or.inl (by omega))
    interval_cases t <;> norm_num at h <;> omega
  · have bound := cases (k:=t) (Or.inr (by omega))
    interval_cases t <;> norm_num at e <;> omega
  · omega

theorem boundary_range {p q a : ℕ} {ε : ℝ} {i j k l : ℤ}
    (hp : p.Prime) (hq : q.Prime) (pq : p<q) (ha : 0<a) (he : 0<ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((1:ℝ)+1)/1)
    (nz : i≠0 ∨ j≠0) (rel : ((((a:ℚ)+1)/a))^i*((((1:ℚ)+1)/1))^j=(p:ℚ)^k*(q:ℚ)^l) :
    p=2 ∨ (127≤p ∧ ((a=p ∧ ∃ t : ℕ, a+1=2^t) ∨ (a+1=p ∧ ∃ t : ℕ, a=2^t))) := by
  rcases dependent_first_shape hp hq pq ha he ep eq nz rel with h|h
  · exact Or.inl h
  by_cases p2 : p=2
  · exact Or.inl p2
  have odd : 2<p := by have := hp.two_le;omega
  by_cases sm : p<127
  · exfalso
    rcases tiny_near_prime hp odd sm h with ⟨rfl,h|h|h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩ <;> subst a
    · exact no_level_one_3_2 hq (by simpa using ep) eq
    · exact no_level_one_3_3 hq (by simpa using ep) eq
    · exact no_level_one_3_8 hq (by simpa using ep) eq
    · exact no_level_one_5_4 hq (by simpa using ep) eq
    · exact no_level_one_7_7 hq (by simpa using ep) eq
    · exact no_level_one_17_16 hq (by simpa using ep) eq
    · exact no_level_one_31_31 hq (by simpa using ep) eq
  refine Or.inr ⟨by omega,?_⟩
  rcases h with h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · omega
end OMA.R_oeis_a000705_R4.Dual


namespace OMA.R_oeis_a000705_R4.Dual
/-- At a bounded candidate above level 32 the two outside valuations together
are at most half of the smaller level. -/
theorem small_sum_height {a b : ℕ} (hb : 33≤b)
    (bound : a<(2*b+1)*(Nat.log 2 (2*b+1)+1)) :
    2*(Nat.log 2 (b+1)+Nat.log 2 (a+1))≤b := by
  have small (n : ℕ) (hn : 3≤n) : 2*n+1<2^n := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ];omega
  have bl := (Nat.log_lt_iff_lt_pow (by decide : 1<2) (by omega : 2*b+1≠0)).mpr (small b (by omega))
  have aup : a+1≤2*(b+1)^2 := calc
    a+1 ≤ (2*b+1)*(Nat.log 2 (2*b+1)+1) := bound
    _ ≤ (2*b+1)*b := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 2*(b+1)^2 := by nlinarith only [Nat.zero_le b]
  have big (n : ℕ) (hn : 33≤n) : 4*(n+1)^6≤2^n := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      have cmp : 9*(n+2)≤10*(n+1) := by omega
      have r := Nat.pow_le_pow_left cmp 6
      rw [mul_pow,mul_pow] at r
      have bound {X Y : ℕ} (h : 9^6*X≤10^6*Y) : X≤2*Y := by norm_num at h;omega
      have c := bound r
      rw [pow_succ 2 n]
      change 4*(n+2)^6≤2^n*2
      omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  calc
    2^(2*(Nat.log 2 (b+1)+Nat.log 2 (a+1))) =
        (2^(Nat.log 2 (b+1))*2^(Nat.log 2 (a+1)))^2 := by rw [←pow_add,←pow_mul,Nat.mul_comm 2]
    _ ≤ ((b+1)*(2*(b+1)^2))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul
        (Nat.pow_log_le_self 2 (Nat.succ_ne_zero b))
        ((Nat.pow_log_le_self 2 (Nat.succ_ne_zero a)).trans aup)) _
    _ = 4*(b+1)^6 := by ring
    _ ≤ 2^b := big b hb
end OMA.R_oeis_a000705_R4.Dual


namespace OMA.R_oeis_a000705_R4.Dual
theorem price_relation_determinant {p q a b : ℕ} {ε : ℝ} {i j k l : ℤ}
    (hp : p.Prime) (hq : q.Prime) (pq : p≠q) (ha : 0<a) (hb : 0<b)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) (irr : Irrational ε) (jn : j≠0)
    (rel : ((((a:ℚ)+1)/a))^i*((((b:ℚ)+1)/b))^j=(p:ℚ)^k*(q:ℚ)^l) : i*l≠j*k := by
  intro prop
  have pp : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have qp : 0<(q:ℝ) := by exact_mod_cast hq.pos
  have jr : (j:ℝ)≠0 := by exact_mod_cast jn
  have pl := Real.log_pos (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
  have offset : (j:ℝ)*ε-l≠0 := by
    intro z
    apply irr
    refine ⟨(l:ℚ)/j,?_⟩
    push_cast
    apply (div_eq_iff jr).mpr
    linarith
  have row : (i:ℝ)*Real.log p+(j:ℝ)*Real.log q≠0 := by
    intro z
    apply OddRay.irrational_prime_slope hq hp pq.symm
    refine ⟨-(i:ℚ)/j,?_⟩
    push_cast
    apply (div_eq_div_iff jr pl.ne').mpr
    linarith
  have az : 0<(((a:ℚ)+1)/a) := by positivity
  have bz : 0<(((b:ℚ)+1)/b) := by positivity
  have lg := congrArg (fun x : ℚ => Real.log (x:ℝ)) rel
  change Real.log (↑(((((a:ℚ)+1)/a))^i*((((b:ℚ)+1)/b))^j):ℝ)=Real.log (↑((p:ℚ)^k*(q:ℚ)^l):ℝ) at lg
  rw [log_linear_form _ _ az bz,log_linear_form _ _ (by exact_mod_cast hp.pos) (by exact_mod_cast hq.pos)] at lg
  push_cast at lg
  have ap : Real.log (((a:ℝ)+1)/a)=ε*Real.log p := by rw [←ep,Real.log_rpow pp]
  have bq : Real.log (((b:ℝ)+1)/b)=ε*Real.log q := by rw [←eq,Real.log_rpow qp]
  rw [ap,bq] at lg
  have det : (i:ℝ)*l=j*k := by exact_mod_cast prop
  apply mul_ne_zero offset row
  linear_combination (j:ℝ)*lg - Real.log p*det
end OMA.R_oeis_a000705_R4.Dual


namespace OMA.R_oeis_a000705_R4.Dual
theorem prime_boundary_indices {p a : ℕ} (hp : p.Prime)
    (shape : p=2 ∨ (127≤p ∧ ((a=p ∧ ∃ t : ℕ, a+1=2^t) ∨ (a+1=p ∧ ∃ t : ℕ, a=2^t)))) :
    p=2 ∨ (127≤p ∧ ((a=p ∧ ∃ t : ℕ, t.Prime ∧ a+1=2^t) ∨ (a+1=p ∧ ∃ t : ℕ, a=2^(2^t)))) := by
  rcases shape with z|⟨size,⟨ap,t,h⟩|⟨ap,t,h⟩⟩
  · exact Or.inl z
  · have t1 : t≠1 := by rintro rfl;norm_num at h;omega
    have v : 2^t-1=p := by omega
    exact Or.inr ⟨size,Or.inl ⟨ap,t,(Nat.prime_of_pow_sub_one_prime t1 (v ▸ hp)).2,h⟩⟩
  · have t0 : t≠0 := by rintro rfl;norm_num at h;omega
    have v : 2^t+1=p := by omega
    obtain ⟨k,e⟩ := Nat.pow_of_pow_add_prime (by decide : 1<2) t0 (v ▸ hp)
    exact Or.inr ⟨size,Or.inr ⟨ap,k,e ▸ h⟩⟩
end OMA.R_oeis_a000705_R4.Dual

namespace OMA.R_oeis_a000705_R4
open OMA.R_oeis_a000705_R4.OddRay OMA.R_oeis_a000705_R4.Dual

/-- Separate the isolated candidate with a certified nonzero minor of outside prime valuations. -/
def H1 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p<q → 0<b → b<a →
    let sep (x y c d : ℕ) : Prop := ∃ r s : ℕ,
      (x^r<y^s ∧ (d+1)^s*c^r<(c+1)^r*d^s) ∨ (y^s<x^r ∧ (c+1)^r*d^s<(d+1)^s*c^r)
    let A := 2*a+1
    let B := 2*b+1
    let g := A.gcd B
    let u := A/g
    let v := B/g
    let h := u^2-v^2
    let L := 3*u*B^2
    let T := 3*u*(B^2-1)
    let outside (n : ℕ) := ∃ r : ℕ, r.Prime ∧ r≠p ∧ r≠q ∧ r∣n*(n+1)
    let J (n : ℕ) : ℚ := ((n:ℚ)+1)/n
    ((p=2 → q=3 → 10^100<v) ∧ q<p^(2*u) ∧ g<p^(3*u) ∧
      p^(u*L+h)≤q^(v*L) ∧ q^(v*T)<p^(u*T+h)) →
    (∀ x y : ℕ, x.Prime → y.Prime → x<y → (x≠p ∨ y≠q) → sep x y a b) →
    (∀ c d : ℕ, 0<c → 0<d → (c≠a ∨ d≠b) → sep p q c d) →
    (∀ r s : ℕ, 0<s → q^s≤p^B → 4*B*Nat.dist (p^r) (q^s) ≤ min (p^r) (q^s) →
      r*B=s*A ∧ p^r<q^s) →
    outside a → (1<b → outside b) →
    ∀ r w : ℕ, r.Prime → w.Prime → r≠p → r≠q → w≠p → w≠q → r≠w →
    r∣a*(a+1) →
    padicValRat r (J a)*padicValRat w (J b) ≠ padicValRat r (J b)*padicValRat w (J a) →
    sep p q a b

/-- Separate the isolated candidate with its canonical short multiplicative relation. -/
def H2 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p<q → 0<b → b<a →
    let sep (x y c d : ℕ) : Prop := ∃ r s : ℕ,
      (x^r<y^s ∧ (d+1)^s*c^r<(c+1)^r*d^s) ∨ (y^s<x^r ∧ (c+1)^r*d^s<(d+1)^s*c^r)
    let A := 2*a+1
    let B := 2*b+1
    let g := A.gcd B
    let u := A/g
    let v := B/g
    let h := u^2-v^2
    let L := 3*u*B^2
    let T := 3*u*(B^2-1)
    let outside (n : ℕ) := ∃ r : ℕ, r.Prime ∧ r≠p ∧ r≠q ∧ r∣n*(n+1)
    let J (n : ℕ) : ℚ := ((n:ℚ)+1)/n
    ((p=2 → q=3 → 10^100<v) ∧ q<p^(2*u) ∧ g<p^(3*u) ∧
      p^(u*L+h)≤q^(v*L) ∧ q^(v*T)<p^(u*T+h)) →
    (∀ x y : ℕ, x.Prime → y.Prime → x<y → (x≠p ∨ y≠q) → sep x y a b) →
    (∀ c d : ℕ, 0<c → 0<d → (c≠a ∨ d≠b) → sep p q c d) →
    (∀ r s : ℕ, 0<s → q^s≤p^B → 4*B*Nat.dist (p^r) (q^s) ≤ min (p^r) (q^s) →
      r*B=s*A ∧ p^r<q^s) →
    outside a → (1<b → outside b) →
    ∀ r : ℕ, r.Prime → r≠p → r≠q → r∣a*(a+1) →
    let i := padicValRat r (J b)
    let j := -padicValRat r (J a)
    let k := i*padicValRat p (J a)+j*padicValRat p (J b)
    let l := i*padicValRat q (J a)+j*padicValRat q (J b)
    let t := Nat.log 2 (a+1)
    J a^i*J b^j=(p:ℚ)^k*(q:ℚ)^l →
    i*l≠j*k → b≠2 →
    (b=1 → p=2 ∨ (127≤p ∧ ((a=p ∧ ∃ t : ℕ, t.Prime ∧ a+1=2^t) ∨ (a+1=p ∧ ∃ t : ℕ, a=2^(2^t))))) →
    (3≤b → 32<b ∧ a<B*(Nat.log 2 B+1) ∧ i≠0 ∧ j≠0 ∧ k≠0 ∧ l≠0 ∧ q≤a+1) →
    (i.natAbs≤t ∧ j.natAbs≤t ∧ k.natAbs≤2*t^2 ∧ l.natAbs≤2*t^2) →
    (3≤b → 2*(i.natAbs+j.natAbs)≤b ∧ k*l<0 ∧
      b*Nat.dist (p^k.natAbs) (q^l.natAbs) ≤ (i.natAbs+j.natAbs)*max (p^k.natAbs) (q^l.natAbs)) →
    (p=2 → q=3 → 10^24<t ∧ ∃ c d : ℤ, let H := max c.natAbs d.natAbs
      2≤H ∧ |(c:ℝ)*Real.log 2+(d:ℝ)*Real.log 3| *(H:ℝ)^14<1) →
    sep p q a b

theorem canonical_cases (rank : type_of% @PriceTranscendence.valuation_minor) (small : type_of% @PriceCertificate.twoThree) (ind : H1) (dep : H2)
    {p q a b : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (ha : 0<a) (hb : 0<b) (he : 0<ε) (ep : (p:ℝ)^ε=((a:ℝ)+1)/a)
    (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) : False := by
  have ba := (necessary_power_window hp.pos pq ha hb he ep eq).1
  have cand := candidate_tests small hp hq pq ha hb he ep eq
  have others := UnitNeighbors.other_prime_cut rank hp hq pq ha hb he ep eq
  have lev (c d : ℕ) (hc : 0<c) (hd : 0<d) (diff : c≠a ∨ d≠b) :=
    cut_of_unequal hp.one_lt hq.one_lt hc hd (by
      intro e
      obtain ⟨δ,hδ,er,es⟩ := ties_of_equal_slopes hp.one_lt hq.one_lt hc hd e
      have cd := fixed_pair_unique rank hp hq pq ha hb hc hd he hδ ep eq er es
      have same := (Real.strictMono_rpow_of_base_gt_one (by exact_mod_cast hq.one_lt : (1:ℝ)<q)).injective
        (show (q:ℝ)^ε=(q:ℝ)^δ by rw [eq,es,cd])
      have aa : a=c := by
        have v := ep.symm.trans (same ▸ er)
        rw [div_eq_div_iff (by positivity) (by positivity)] at v
        exact_mod_cast (show (a:ℝ)=c by nlinarith only [v])
      exact diff.elim (fun h => h aa.symm) (fun h => h cd.symm))
  have near := fun r s => @near_power_direction p q a b r s ε hp hq pq ha hb he ep eq
  have out := individual_outside hp hq pq ha hb he ep eq
  apply no_strict_cut hp hq ha hb he ep eq
  obtain ⟨r,hr,rp,rq,rd⟩ := out.1
  let i:=padicValRat r ((((b:ℚ)+1)/b))
  let j:= -padicValRat r ((((a:ℚ)+1)/a))
  let k:=i*padicValRat p ((((a:ℚ)+1)/a))+j*padicValRat p ((((b:ℚ)+1)/b))
  let l:=i*padicValRat q ((((a:ℚ)+1)/a))+j*padicValRat q ((((b:ℚ)+1)/b))
  have jne : j≠0 := neg_ne_zero.mpr (neighbor_nonzero hr ha rd)
  have az : 0<(((a:ℚ)+1)/a) := by positivity
  have bz : 0<(((b:ℚ)+1)/b) := by positivity
  by_cases rel : ((((a:ℚ)+1)/a))^i*((((b:ℚ)+1)/b))^j=(p:ℚ)^k*(q:ℚ)^l
  · apply dep p q a b hp hq pq hb ba cand others lev near out.1 out.2 r hr rp rq rd rel
    · have irr : Irrational ε := by
        by_contra bad
        exact Dual.no_rational_threshold_collision hp hq pq.ne ha hb he bad ep eq
      exact price_relation_determinant hp hq pq.ne ha hb ep eq irr jne rel
    · rintro rfl
      exact dependent_level_two rank hp hq pq ha he ep (by simpa using eq) (Or.inr jne) rel
    · rintro rfl
      exact prime_boundary_indices hp (boundary_range hp hq pq ha he ep (by simpa using eq) (Or.inr jne) rel)
    · intro b3
      have nz := two_bases_needed rank hp hq pq ha b3 he ep eq (Or.inr jne) rel
      exact ⟨finite_dependent_is_large rank hp hq pq ha b3 he ep eq (Or.inr jne) rel,
        level_bound hp b3 nz.2.2.2.2 (necessary_power_window hp.pos pq ha hb he ep eq).2.2,nz⟩
    · have ib := neighbor_height hr hb ba.le
      have jb : j.natAbs≤Nat.log 2 (a+1) := by simpa [j] using neighbor_height hr ha (le_refl a)
      exact ⟨ib,jb,collected_height hp hb ba.le ib jb,collected_height hq hb ba.le ib jb⟩
    · intro b3
      have nz := two_bases_needed rank hp hq pq ha b3 he ep eq (Or.inr jne) rel
      have height := level_bound hp b3 nz.2.2.2.2 (necessary_power_window hp.pos pq ha hb he ep eq).2.2
      have big := finite_dependent_is_large rank hp hq pq ha b3 he ep eq (Or.inr jne) rel
      have bnd := small_sum_height big height
      have ilim : i.natAbs≤Nat.log 2 (b+1) := neighbor_height hr hb (le_refl b)
      have jlim : j.natAbs≤Nat.log 2 (a+1) := by simpa [j] using neighbor_height hr ha (le_refl a)
      have sub : 2*(i.natAbs+j.natAbs)≤b := by omega
      exact ⟨sub,dependent_power_gap hp hq ba.le hb rel sub (Or.inl nz.2.2.1)⟩
    · rintro rfl rfl
      have b3 : 3≤b := by have := (two_three_size small ha hb he (by simpa using ep) (by simpa using eq)).1;omega
      have nz := two_bases_needed rank hp hq pq ha b3 he ep eq (Or.inr jne) rel
      have ib := neighbor_height hr hb ba.le
      have jb : j.natAbs≤Nat.log 2 (a+1) := by simpa [j] using neighbor_height hr ha (le_refl a)
      have kb := collected_height hp hb ba.le ib jb
      have lb := collected_height hq hb ba.le ib jb
      exact ⟨two_three_tall_relation small ha hb he (by simpa using ep) (by simpa using eq) (by simpa using rel) nz.2.2.2.1 ib jb lb,
        two_three_rhin_obstruction small ha hb he (by simpa using ep) (by simpa using eq) (by simpa using rel) (Or.inl nz.2.2.1) ib jb kb lb⟩
  · obtain ⟨w,hw,wp,wq,wr,det⟩ := second_row hp hq pq.ne hr rp rq az bz 1 (by simpa [i,j,k,l] using rel)
    exact ind p q a b hp hq pq hb ba cand others lev near out.1 out.2 r w hr hw rp rq wp wq wr.symm rd det

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000705.main := by
  intro h3 h4 m n hm hn hmn hgap
  have h1 := PriceTranscendence.valuation_minor
  have h2 := PriceCertificate.twoThree
  obtain ⟨ε,he,hmε,hnε⟩ := shc_common_exponent m n hm hn hmn hgap
  apply A705.ratio_of_unique_threshold hm.1 hn.1 hmn he hmε hnε
  intro p q a b hp hq hpq ha hb ep eq
  rcases lt_or_gt_of_ne hpq with lt | gt
  · exact canonical_cases h1 h2 h3 h4 hp hq lt ha hb he ep eq
  · exact canonical_cases h1 h2 h3 h4 hq hp gt hb ha he eq ep

end OMA.R_oeis_a000705_R4
