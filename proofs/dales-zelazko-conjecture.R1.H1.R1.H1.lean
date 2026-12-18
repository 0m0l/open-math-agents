import OMAReductions.R_dales_zelazko_conjecture_R1_H1_R1
import Mathlib

/-!
# Proof of Commutative Semisimple Dales–Żelazko Theorem (`dales-zelazko-conjecture.R1.H1.R1.H1`)

Credit: @faddat

Proves that every commutative semisimple unital complex Banach algebra `A` in which every maximal
ideal is algebraically finitely generated is finite-dimensional over `ℂ`
(Ferreira–Tomassini 1978; Dales–Żelazko 2012, Theorem 3.2).

Proof architecture (elementary, zero several-complex-variables / Gleason machinery):
1. **Sinclair–Tullo Lemma 1 (`isClosed_of_closure_fg`)**: For any unital complex Banach algebra `A`
   and left ideal `I : Ideal A` whose topological closure `I.closure` is finitely generated,
   `I` is already closed (`IsClosed (I : Set A)`). Proved via Banach Open Mapping Theorem and
   invertibility of `1 - X` in `Matrix (Fin n) (Fin n) A` under `Matrix.linftyOpNormedRing`.
2. **Banach Integral Domain Lemma (`isField_of_noetherian_domain`)**: Every nontrivial commutative
   Noetherian complex Banach integral domain `B` has `∀ x : B, ∃ λ : ℂ, x = algebraMap ℂ B λ`
   (hence is isomorphic to `ℂ`). Proved via `spectrum.nonempty`, `spectrum.isCompact`,
   `Units.ofNearby` (yielding approximate zero divisors `u_t * (x - λ • 1) → 0`), and the Open
   Mapping Theorem applied to the closed principal ideal `B * (x - λ • 1)`.
3. **Dales–Żelazko Theorem 2.3 (`isPrime_of_maximal_not_fg`)**: In any commutative ring `A`, a
   maximal element `I` of `{J : Ideal A | ¬ J.FG}` is a prime ideal.
4. **Noetherianity of `A`**: If `A` has a non-finitely-generated ideal, Zorn's Lemma yields a
   maximal one `I`, which is prime (Step 3) and closed (Step 1). Then `A ⧸ I` is a commutative
   Noetherian complex Banach integral domain, hence isomorphic to `ℂ` (Step 2), so `I` is maximal,
   contradicting that every maximal ideal is finitely generated!
5. **Finite-dimensionality of `A`**: Since `A` is Noetherian, every prime ideal `P` is closed,
   hence `A ⧸ P ≅ ℂ` (Step 2), so every prime ideal is maximal (`Ring.KrullDimLE 0 A`). By
   `minimalPrimes.finite_of_isNoetherianRing` and `Ideal.quotientInfRingEquivPiQuotient` (using
   `Ring.jacobson A = ⊥`), `A` embeds as a `ℂ`-algebra into a finite product of copies of `ℂ`,
   hence `Module.Finite ℂ A`.
-/

namespace OMA.P_dales_zelazko_commutative

open Topology Metric

/-- **Sinclair–Tullo Lemma 1**: If the topological closure of a left ideal `I` in a unital complex
Banach algebra `A` is finitely generated as a left ideal, then `I` is closed. -/
private lemma isClosed_of_closure_fg {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (I : Ideal A) (hfg : (Submodule.topologicalClosure I).FG) :
    IsClosed (I : Set A) := by
  classical
  let K : Ideal A := Submodule.topologicalClosure I
  have hK_closed : IsClosed (K : Set A) := isClosed_closure
  let Ksub : Submodule ℂ A := K.restrictScalars ℂ
  haveI : CompleteSpace Ksub := hK_closed.completeSpace_coe
  obtain ⟨S, hS⟩ := hfg
  have hS' : Ideal.span (S : Set A) = K := hS
  by_cases hSne : S.Nonempty
  swap
  · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    have hKbot : K = ⊥ := by rw [← hS', hSempty, Finset.coe_empty, Ideal.span_empty]
    have hIbot : I = ⊥ := le_bot_iff.mp ((Submodule.le_topologicalClosure I).trans hKbot.le)
    rw [hIbot]
    exact isClosed_singleton
  -- Index S by Fin n
  let n : ℕ := S.card
  have hn : 0 < n := hSne.card_pos
  let a : Fin n → A := fun i => (S.equivFin.symm i : A)
  have haK : ∀ i : Fin n, a i ∈ K := fun i => by
    rw [← hS']; exact Ideal.subset_span (S.equivFin.symm i).2
  -- Surjective bounded ℂ-linear map Φ : (Fin n → A) →L[ℂ] Ksub, x ↦ ∑ i, x i * a i
  let Φlin : (Fin n → A) →ₗ[ℂ] Ksub :=
    { toFun := fun x => ⟨∑ i : Fin n, x i * a i, Submodule.sum_mem K fun i _ => K.mul_mem_left _ (haK i)⟩
      map_add' := fun x y => by ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by ext; simp [Finset.smul_sum] }
  have hΦ_cont : Continuous Φlin := by
    apply Continuous.subtype_mk
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact (continuous_apply i).mul continuous_const
  let Φ : (Fin n → A) →L[ℂ] Ksub := ⟨Φlin, hΦ_cont⟩
  have hΦ_surj : Function.Surjective Φ := by
    intro y
    have hy : (y : A) ∈ Ideal.span (S : Set A) := by
      rw [hS']; exact y.2
    rw [Submodule.mem_span_finset] at hy
    obtain ⟨f, _, hfy⟩ := hy
    refine ⟨fun i => f (a i), ?_⟩
    ext
    change ∑ i : Fin n, f (a i) * a i = (y : A)
    rw [← hfy]
    simp only [smul_eq_mul]
    rw [← Finset.sum_coe_sort S (fun s => f s * s)]
    exact (Equiv.sum_comp S.equivFin.symm (fun s : S => f (s : A) * (s : A)))
  obtain ⟨C, hCpos, hC⟩ := ContinuousLinearMap.exists_preimage_norm_le Φ hΦ_surj
  -- For each i, approximate a i ∈ closure I by b i ∈ I within (2 * n * C)⁻¹
  let δ : ℝ := (2 * (n : ℝ) * C)⁻¹
  have hδpos : 0 < δ := inv_pos.mpr (by positivity)
  have happrox : ∀ i : Fin n, ∃ b : A, b ∈ I ∧ ‖a i - b‖ < δ := by
    intro i
    have hi : a i ∈ closure (I : Set A) := haK i
    obtain ⟨b, hbI, hdist⟩ := Metric.mem_closure_iff.mp hi δ hδpos
    exact ⟨b, hbI, by simpa [dist_eq_norm] using hdist⟩
  choose b hbI hbnorm using happrox
  -- Write each a i - b i = ∑ j, X i j * a j with ‖X i j‖ ≤ C * ‖a i - b i‖ < (2 * n)⁻¹
  have hrow : ∀ i : Fin n, ∃ r : Fin n → A,
      a i - b i = ∑ j : Fin n, r j * a j ∧ ∀ j : Fin n, ‖r j‖ < (2 * (n : ℝ))⁻¹ := by
    intro i
    have hmem : a i - b i ∈ K := K.sub_mem (haK i) (Submodule.le_topologicalClosure I (hbI i))
    obtain ⟨r, hr, hrnorm⟩ := hC ⟨a i - b i, hmem⟩
    refine ⟨r, (congrArg Subtype.val hr).symm, fun j => ?_⟩
    calc
      ‖r j‖ ≤ ‖r‖ := norm_le_pi_norm r j
      _ ≤ C * ‖a i - b i‖ := hrnorm
      _ < C * δ := mul_lt_mul_of_pos_left (hbnorm i) hCpos
      _ = (2 * (n : ℝ))⁻¹ := by
        dsimp only [δ]
        field_simp [hCpos.ne', (Nat.cast_pos.mpr hn).ne']
  choose X hXeq hXnorm using hrow
  let Xm : Matrix (Fin n) (Fin n) A := Matrix.of X
  -- Construct the Neumann series Y = ∑' k, Xm ^ k entrywise in the complete Banach algebra A!
  have hX_pow_entry : ∀ (k : ℕ) (i j : Fin n),
      ‖(Xm ^ (k + 1)) i j‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    letI : NormedRing (Matrix (Fin n) (Fin n) A) := Matrix.linftyOpNormedRing
    have hX_norm_le : ‖Xm‖ ≤ (1 / 2 : ℝ) := by
      rw [Matrix.linfty_opNorm_def]
      rw [show (1 / 2 : ℝ) = ((1 / 2 : NNReal) : ℝ) by norm_num, NNReal.coe_le_coe, Finset.sup_le_iff]
      intro i _
      have hsum : ∑ j : Fin n, ‖X i j‖ ≤ (1 / 2 : ℝ) := by
        calc
          ∑ j : Fin n, ‖X i j‖ ≤ ∑ _j : Fin n, (2 * (n : ℝ))⁻¹ :=
            Finset.sum_le_sum fun j _ => (hXnorm i j).le
          _ = (n : ℝ) * (2 * (n : ℝ))⁻¹ := by simp [n]
          _ = 1 / 2 := by field_simp [(Nat.cast_pos.mpr hn).ne']
      rw [← NNReal.coe_le_coe]
      simpa [Xm, NNReal.coe_sum] using hsum
    intro k i j
    have hrow_sum : ∀ m : ℕ, ‖Xm ^ (m + 1)‖ ≤ (1 / 2 : ℝ) ^ (m + 1) := by
      intro m
      induction m with
      | zero => simpa using hX_norm_le
      | succ m ih =>
        calc
          ‖Xm ^ (m + 2)‖ = ‖Xm ^ (m + 1) * Xm‖ := by rw [pow_succ]
          _ ≤ ‖Xm ^ (m + 1)‖ * ‖Xm‖ := norm_mul_le _ _
          _ ≤ (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) :=
            mul_le_mul ih hX_norm_le (norm_nonneg _) (by positivity)
          _ = (1 / 2 : ℝ) ^ (m + 2) := by ring
    have hentry : ‖(Xm ^ (k + 1)) i j‖ ≤ ‖Xm ^ (k + 1)‖ := by
      refine (Finset.single_le_sum (f := fun c => ‖(Xm ^ (k + 1)) i c‖)
        (fun c _ => norm_nonneg _) (Finset.mem_univ j)).trans ?_
      rw [Matrix.linfty_opNorm_def]
      have hsup : ((∑ c, ‖(Xm ^ (k + 1)) i c‖₊ : NNReal) : ℝ) ≤
          ((Finset.univ.sup fun r => ∑ c, ‖(Xm ^ (k + 1)) r c‖₊ : NNReal) : ℝ) := by
        exact_mod_cast Finset.le_sup
          (f := fun r => ∑ c, ‖(Xm ^ (k + 1)) r c‖₊) (Finset.mem_univ i)
      simpa [NNReal.coe_sum] using hsup
    exact hentry.trans (hrow_sum k)
  have hsumm : ∀ i j : Fin n, Summable (fun k : ℕ => (Xm ^ k) i j) := by
    intro i j
    rw [← summable_nat_add_iff 1]
    exact Summable.of_norm_bounded (summable_geometric_two.comp_injective (add_left_injective 1))
      fun k => hX_pow_entry k i j
  let Y : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => ∑' k : ℕ, (Xm ^ k) i j
  -- Prove Y * (1 - Xm) = 1 entrywise via telescoping HasSum!
  have hY_inv : Y * (1 - Xm) = 1 := by
    rw [mul_sub, mul_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    have hhas : ∀ r c : Fin n, HasSum (fun k : ℕ => (Xm ^ k) r c) (Y r c) :=
      fun r c => (hsumm r c).hasSum
    have hsum1 : HasSum (fun k : ℕ => (Xm ^ (k + 1)) i j)
        (∑ l : Fin n, Y i l * Xm l j) := by
      have hterm := hasSum_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin n))) =>
        (hhas i l).mul_right (Xm l j)
      refine hterm.congr_fun fun k => ?_
      rw [pow_succ, Matrix.mul_apply]
    have hsum2 : HasSum (fun k : ℕ => (Xm ^ (k + 1)) i j)
        (Y i j - (1 : Matrix (Fin n) (Fin n) A) i j) := by
      have hshift := (hasSum_nat_add_iff' 1).mpr (hhas i j)
      simpa [Finset.sum_range_one, pow_zero] using hshift
    have heq : ∑ l : Fin n, Y i l * Xm l j = Y i j - (1 : Matrix (Fin n) (Fin n) A) i j :=
      hsum1.unique hsum2
    rw [heq]
    abel
  -- (1 - Xm) *ᵥ a = b, hence a = Y *ᵥ b, so every a i ∈ I!
  have hab : Matrix.mulVec (1 - Xm) a = b := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    have hi : a i - b i = ∑ j : Fin n, Xm i j * a j := hXeq i
    rw [← hi]; abel
  have haI : ∀ i : Fin n, a i ∈ I := by
    intro i
    have hmul : Matrix.mulVec Y b = a := by
      rw [← hab, Matrix.mulVec_mulVec, hY_inv, Matrix.one_mulVec]
    rw [← congrFun hmul i]
    change ∑ j : Fin n, Y i j * b j ∈ I
    exact Submodule.sum_mem I fun j _ => I.mul_mem_left _ (hbI j)
  -- Therefore K = Ideal.span S ≤ I, so I = K is closed!
  have hKI : K ≤ I := by
    change Submodule.topologicalClosure I ≤ I
    rw [← hS, Ideal.span_le]
    intro s hs
    have : s = a (S.equivFin ⟨s, hs⟩) := by simp [a]
    rw [this]
    exact haI _
  have hIK : I = K := le_antisymm (Submodule.le_topologicalClosure I) hKI
  rw [hIK]
  exact hK_closed

/-- Every nontrivial commutative Noetherian complex Banach integral domain consists solely of
scalar multiples of `1` (hence is isomorphic to `ℂ`). -/
private lemma exists_algebraMap_eq_of_noetherian_domain {B : Type}
    [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [IsDomain B] [IsNoetherianRing B] (x : B) :
    ∃ z : ℂ, x = algebraMap ℂ B z := by
  -- Pick z₀ ∈ spectrum ℂ x maximizing ‖z‖ on the compact nonempty set spectrum ℂ x
  have hne : (spectrum ℂ x).Nonempty := spectrum.nonempty x
  have hcomp : IsCompact (spectrum ℂ x) := spectrum.isCompact x
  obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := hcomp.exists_isMaxOn hne continuous_norm.continuousOn
  refine ⟨z₀, ?_⟩
  by_contra hne_x
  have hsub_ne : x - algebraMap ℂ B z₀ ≠ 0 := sub_ne_zero.mpr hne_x
  -- The principal ideal J = B * (x - z₀) is closed (by Sinclair–Tullo Lemma 1 since B is Noetherian)
  let y : B := x - algebraMap ℂ B z₀
  let J : Ideal B := Ideal.span {y}
  have hJ_closed : IsClosed (J : Set B) :=
    isClosed_of_closure_fg J (IsNoetherian.noetherian _)
  let Jsub : Submodule ℂ B := J.restrictScalars ℂ
  haveI : CompleteSpace Jsub := hJ_closed.completeSpace_coe
  -- Multiplication by y is a bounded surjective ℂ-linear map B →L[ℂ] Jsub
  let Mlin : B →ₗ[ℂ] Jsub :=
    { toFun := fun a => ⟨a * y, Ideal.mul_mem_left J a (Ideal.subset_span (Set.mem_singleton y))⟩
      map_add' := fun a b => by ext; simp [add_mul]
      map_smul' := fun c a => by ext; simp [smul_mul_assoc] }
  have hM_cont : Continuous Mlin := (continuous_id.mul continuous_const).subtype_mk _
  let M : B →L[ℂ] Jsub := ⟨Mlin, hM_cont⟩
  have hM_surj : Function.Surjective M := by
    rintro ⟨w, hw⟩
    change w ∈ Ideal.span {y} at hw
    rw [Ideal.mem_span_singleton] at hw
    obtain ⟨a, rfl⟩ := hw
    exact ⟨a, by ext; exact mul_comm _ _⟩
  obtain ⟨C, hCpos, hC⟩ := ContinuousLinearMap.exists_preimage_norm_le M hM_surj
  -- Since B is a domain and y ≠ 0, M is injective, so ‖a‖ ≤ C * ‖a * y‖ for all a : B!
  have hbound : ∀ a : B, ‖a‖ ≤ C * ‖a * y‖ := by
    intro a
    obtain ⟨a', ha', ha'norm⟩ := hC (M a)
    have heq : a' * y = a * y := congrArg Subtype.val ha'
    have hsame : a' = a := mul_right_cancel₀ hsub_ne heq
    rw [hsame] at ha'norm
    exact ha'norm
  -- Construct an approximate zero divisor u * y with ‖u‖ = 1 and ‖u * y‖ < C⁻¹!
  let d : ℂ := if z₀ = 0 then 1 else z₀ / (‖z₀‖ : ℂ)
  have hd_norm : ‖d‖ = 1 := by
    by_cases hz0 : z₀ = 0
    · simp [d, hz0]
    · simp [d, hz0, Complex.norm_real]
  have hnorm_add : ∀ t : ℝ, 0 < t → ‖z₀ + (t : ℂ) * d‖ = ‖z₀‖ + t := by
    intro t ht
    by_cases hz0 : z₀ = 0
    · simp [d, hz0, ht.le]
    · have hpos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz0
      have heq : z₀ + (t : ℂ) * d = (((‖z₀‖ + t : ℝ) : ℂ)) * d := by
        dsimp only [d]
        rw [if_neg hz0]
        have hnz : (‖z₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        field_simp [hnz]
        push_cast
        ring
      rw [heq, norm_mul, hd_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h1pos : 0 < ‖(1 : B)‖ := norm_pos_iff.mpr one_ne_zero
  -- Choose t > 0 small enough that t * (‖(1 : B)‖ ^ 2 + ‖(1 : B)‖) < C⁻¹
  let t : ℝ := (2 * C * (‖(1 : B)‖ ^ 2 + ‖(1 : B)‖))⁻¹
  have htpos : 0 < t := inv_pos.mpr (by positivity)
  let z₁ : ℂ := z₀ + (t : ℂ) * d
  have hz₁_not_mem : z₁ ∉ spectrum ℂ x := by
    intro hmem
    have hle : ‖z₁‖ ≤ ‖z₀‖ := hz₀_max hmem
    rw [hnorm_add t htpos] at hle
    linarith
  have hunit : IsUnit (algebraMap ℂ B z₁ - x) := by
    rwa [spectrum.mem_iff, not_not] at hz₁_not_mem
  obtain ⟨v, hv⟩ := hunit
  -- Distance from v to (-y) = algebraMap ℂ B z₀ - x is ‖(t * d) • 1‖ = t * ‖1‖
  have hdiff : (v : B) - (algebraMap ℂ B z₀ - x) = (t : ℂ) • (d • (1 : B)) := by
    rw [hv, sub_sub_sub_cancel_right, ← map_sub]
    have : z₁ - z₀ = (t : ℂ) * d := by dsimp only [z₁]; ring
    rw [this, Algebra.algebraMap_eq_smul_one, mul_smul]
  -- Since algebraMap ℂ B z₀ - x is NOT a unit, ‖v⁻¹‖⁻¹ ≤ ‖(algebraMap ℂ B z₀ - x) - v‖ = t * ‖1‖
  have hnotunit : ¬ IsUnit (algebraMap ℂ B z₀ - x) := spectrum.mem_iff.mp hz₀_mem
  have hv_inv_lb : ‖(↑v⁻¹ : B)‖⁻¹ ≤ t * ‖(1 : B)‖ := by
    by_contra hlt
    push_neg at hlt
    have hdist : ‖(algebraMap ℂ B z₀ - x) - (v : B)‖ < ‖(↑v⁻¹ : B)‖⁻¹ := by
      rw [norm_sub_rev, hdiff, norm_smul, norm_smul, hd_norm, one_mul,
        Complex.norm_real, Real.norm_of_nonneg htpos.le]
      exact hlt
    exact hnotunit (v.ofNearby (algebraMap ℂ B z₀ - x) hdist).isUnit
  have hvinv_pos : 0 < ‖(↑v⁻¹ : B)‖ := Units.norm_pos v⁻¹
  -- Apply hbound to a = v⁻¹!
  have hvy : (↑v⁻¹ : B) * y = -(1 : B) + ((t : ℂ) * d) • (↑v⁻¹ : B) := by
    have hy_eq : y = -(v : B) + ((t : ℂ) * d) • (1 : B) := by
      have h1 : (v : B) - (algebraMap ℂ B z₀ - x) = ((t : ℂ) * d) • (1 : B) := by
        simpa [mul_smul] using hdiff
      dsimp only [y]
      rw [← h1]
      abel
    rw [hy_eq, mul_add, mul_neg, Units.inv_mul, mul_smul_comm, mul_one]
  have hvy_norm : ‖(↑v⁻¹ : B) * y‖ ≤ ‖(1 : B)‖ + t * ‖(↑v⁻¹ : B)‖ := by
    rw [hvy]
    calc
      ‖-(1 : B) + ((t : ℂ) * d) • (↑v⁻¹ : B)‖
          ≤ ‖-(1 : B)‖ + ‖((t : ℂ) * d) • (↑v⁻¹ : B)‖ := norm_add_le _ _
      _ = ‖(1 : B)‖ + t * ‖(↑v⁻¹ : B)‖ := by
        rw [norm_neg, norm_smul, norm_mul, hd_norm, mul_one,
          Complex.norm_real, Real.norm_of_nonneg htpos.le]
  have hmain := hbound (↑v⁻¹ : B)
  -- Divide by ‖v⁻¹‖: 1 ≤ C * (‖1‖ * ‖v⁻¹‖⁻¹ + t) ≤ C * (‖1‖ * (t * ‖1‖) + t) = C * t * (‖1‖^2 + 1)
  have h1le : 1 ≤ C * (t * ‖(1 : B)‖ ^ 2 + t) := by
    have hmul : ‖(↑v⁻¹ : B)‖ ≤ C * (‖(1 : B)‖ + t * ‖(↑v⁻¹ : B)‖) :=
      hmain.trans (mul_le_mul_of_nonneg_left hvy_norm hCpos.le)
    have hdiv : ‖(↑v⁻¹ : B)‖ / ‖(↑v⁻¹ : B)‖ ≤ C * (‖(1 : B)‖ + t * ‖(↑v⁻¹ : B)‖) / ‖(↑v⁻¹ : B)‖ :=
      div_le_div_of_nonneg_right hmul hvinv_pos.le
    have hrewrite : C * (‖(1 : B)‖ + t * ‖(↑v⁻¹ : B)‖) / ‖(↑v⁻¹ : B)‖ =
        C * (‖(1 : B)‖ * ‖(↑v⁻¹ : B)‖⁻¹ + t) := by
      field_simp [hvinv_pos.ne']
    rw [div_self hvinv_pos.ne', hrewrite] at hdiv
    calc
      (1 : ℝ) ≤ C * (‖(1 : B)‖ * ‖(↑v⁻¹ : B)‖⁻¹ + t) := hdiv
      _ ≤ C * (‖(1 : B)‖ * (t * ‖(1 : B)‖) + t) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hv_inv_lb h1pos.le) le_rfl) hCpos.le
      _ = C * (t * ‖(1 : B)‖ ^ 2 + t) := by ring
  -- Also note ‖1‖ ≥ 1 since ‖1‖ = ‖1 * 1‖ ≤ ‖1‖^2 and ‖1‖ > 0!
  have h1ge : 1 ≤ ‖(1 : B)‖ := by
    have hsq : ‖(1 : B)‖ ≤ ‖(1 : B)‖ * ‖(1 : B)‖ := by simpa using norm_mul_le (1 : B) (1 : B)
    nlinarith
  have hcontra : C * (t * ‖(1 : B)‖ ^ 2 + t) ≤ 1 / 2 := by
    have hle1 : t * ‖(1 : B)‖ ^ 2 + t ≤ t * (‖(1 : B)‖ ^ 2 + ‖(1 : B)‖) := by nlinarith
    calc
      C * (t * ‖(1 : B)‖ ^ 2 + t) ≤ C * (t * (‖(1 : B)‖ ^ 2 + ‖(1 : B)‖)) :=
        mul_le_mul_of_nonneg_left hle1 hCpos.le
      _ = 1 / 2 := by
        dsimp only [t]
        have hden : (‖(1 : B)‖ ^ 2 + ‖(1 : B)‖) ≠ 0 := by positivity
        field_simp [hCpos.ne', hden]
  linarith

/-- **Dales–Żelazko Theorem 2.3 (Commutative case)**: A maximal element of `{I : Ideal A | ¬ I.FG}`
is a prime ideal. -/
private lemma isPrime_of_maximal_not_fg {A : Type} [CommRing A] {I : Ideal A}
    (hI : ¬ I.FG) (hmax : ∀ J : Ideal A, I < J → J.FG) : I.IsPrime := by
  classical
  refine ⟨fun htop => hI (htop ▸ ⟨{1}, by simp⟩), ?_⟩
  intro a b hab
  by_contra hneither
  push_neg at hneither
  rcases hneither with ⟨ha, hb⟩
  -- I ⊔ span {a} strictly contains I, hence is FG
  have hIa_gt : I < I ⊔ Ideal.span {a} := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro heq
    exact ha (heq.symm ▸ Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton a)))
  obtain ⟨T, hT⟩ := hmax _ hIa_gt
  have hdecomp : ∀ t : T, ∃ r : A, ∃ u ∈ I, (t : A) = u + r * a := by
    intro t
    have ht : (t : A) ∈ I ⊔ Ideal.span {a} := hT ▸ Ideal.subset_span t.2
    rw [Submodule.mem_sup] at ht
    obtain ⟨u, hu, v, hv, hvu⟩ := ht
    rw [Ideal.mem_span_singleton] at hv
    obtain ⟨r, rfl⟩ := hv
    exact ⟨r, u, hu, by rw [← hvu, mul_comm]⟩
  choose r u huI htu using hdecomp
  let U : Finset A := T.attach.image u
  let J : Ideal A := Ideal.span (U : Set A)
  have hJI : J ≤ I := by
    rw [Ideal.span_le]
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨t, _, rfl⟩ := hx
    exact huI t
  have hIa_eq : I ⊔ Ideal.span {a} = J ⊔ Ideal.span {a} := by
    apply le_antisymm
    · rw [← hT, Ideal.span_le]
      intro t ht
      have h1 : u ⟨t, ht⟩ ∈ J :=
        Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩))
      have h2 : r ⟨t, ht⟩ * a ∈ Ideal.span {a} :=
        Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton a))
      change t ∈ J ⊔ Ideal.span {a}
      have ht_eq : t = u ⟨t, ht⟩ + r ⟨t, ht⟩ * a := htu ⟨t, ht⟩
      rw [ht_eq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)
    · exact sup_le_sup_right hJI _
  -- K = {c | c * a ∈ I} strictly contains I (since b ∈ K \ I), hence is FG
  let K : Ideal A :=
    { carrier := {c : A | c * a ∈ I}
      add_mem' := fun ha' hb' => by simpa [add_mul] using I.add_mem ha' hb'
      zero_mem' := by simpa [zero_mul] using I.zero_mem
      smul_mem' := fun s y hy => by simpa [smul_eq_mul, mul_assoc] using I.mul_mem_left s hy }
  have hIK : I ≤ K := fun x hx => by
    change x * a ∈ I
    exact I.mul_mem_right a hx
  have hbK : b ∈ K := by
    change b * a ∈ I
    rwa [mul_comm]
  have hK_gt : I < K := lt_of_le_of_ne hIK (fun heq => hb (heq ▸ hbK))
  obtain ⟨W, hW⟩ := hmax K hK_gt
  -- Show I = Ideal.span (U ∪ W.image (· * a)), contradicting ¬ I.FG!
  apply hI
  refine ⟨U ∪ W.image (· * a), ?_⟩
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    rw [Finset.mem_coe, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hJI (Ideal.subset_span hx)
    · rw [Finset.mem_image] at hx
      obtain ⟨w, hwW, rfl⟩ := hx
      have hwK : w ∈ K := hW ▸ Ideal.subset_span hwW
      exact hwK
  · intro x hxI
    have hxsup : x ∈ J ⊔ Ideal.span {a} := hIa_eq ▸ Submodule.mem_sup_left hxI
    rw [Submodule.mem_sup] at hxsup
    obtain ⟨j, hjJ, v, hv, rfl⟩ := hxsup
    rw [Ideal.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    have hcaI : a * c ∈ I := by
      have : j + a * c - j ∈ I := I.sub_mem hxI (hJI hjJ)
      simpa using this
    have hcK : c ∈ K := by
      change c * a ∈ I
      rwa [mul_comm]
    have hcW : c ∈ Ideal.span (W : Set A) := hW.symm ▸ hcK
    have hj_in : j ∈ Ideal.span ((U ∪ W.image (· * a) : Finset A) : Set A) :=
      Ideal.span_mono (by intro y hy; exact Finset.mem_coe.mpr (Finset.mem_union_left _ hy)) hjJ
    have hac_in : a * c ∈ Ideal.span ((U ∪ W.image (· * a) : Finset A) : Set A) := by
      rw [mul_comm]
      rw [Ideal.mem_span] at hcW
      let Q : Ideal A :=
        { carrier := {y : A | y * a ∈ Ideal.span ((U ∪ W.image (· * a) : Finset A) : Set A)}
          add_mem' := fun ha' hb' => by
            simpa [add_mul] using Submodule.add_mem (Ideal.span ((U ∪ W.image (· * a) : Finset A) : Set A)) ha' hb'
          zero_mem' := by
            simpa [zero_mul] using (Ideal.span ((U ∪ W.image (· * a) : Finset A) : Set A)).zero_mem
          smul_mem' := fun s y hy => by
            simpa [smul_eq_mul, mul_assoc] using
              Ideal.mul_mem_left (Ideal.span ((U ∪ W.image (· * a) : Finset A) : Set A)) s hy }
      exact hcW Q fun w hwW =>
        Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hwW)))
    exact Submodule.add_mem _ hj_in hac_in

end OMA.P_dales_zelazko_commutative

theorem OMA.solution : OMA.R_dales_zelazko_conjecture_R1_H1_R1.H1 := by
  classical
  intro A _ _ _ hss hDZ
  -- Step 1: Prove A is Noetherian (every ideal of A is FG)
  have hNoeth : IsNoetherianRing A := by
    rw [isNoetherianRing_iff_ideal_fg]
    by_contra hnot
    push_neg at hnot
    obtain ⟨I₀, hI₀⟩ := hnot
    -- Apply Zorn's Lemma to S := {I : Ideal A | ¬ I.FG}
    let S : Set (Ideal A) := {I : Ideal A | ¬ I.FG}
    have hzorn : ∃ I, I₀ ≤ I ∧ Maximal (· ∈ S) I := by
      apply zorn_le_nonempty₀ S _ I₀ hI₀
      intro c hcS hchain y hyc
      have hcne : c.Nonempty := ⟨y, hyc⟩
      refine ⟨sSup c, ?_, fun J hJc => le_sSup hJc⟩
      intro hfg
      obtain ⟨F, hF⟩ := hfg
      -- Since c is a nonempty chain and F is finite, some J ∈ c contains F
      have hFin : ∀ T : Finset A, (T : Set A) ⊆ ((sSup c : Ideal A) : Set A) → ∃ J ∈ c, (T : Set A) ⊆ (J : Set A) := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          intro _
          obtain ⟨J, hJc⟩ := hcne
          exact ⟨J, hJc, by simp⟩
        | @insert x T hxT ih =>
          intro hsub
          have hx : x ∈ sSup c := hsub (Finset.mem_coe.mpr (Finset.mem_insert_self x T))
          have hTsub : (T : Set A) ⊆ ((sSup c : Ideal A) : Set A) :=
            Set.Subset.trans (by simp) hsub
          obtain ⟨J₁, hJ₁c, hTJ₁⟩ := ih hTsub
          rw [Submodule.mem_sSup_of_directed hcne hchain.directedOn] at hx
          obtain ⟨J₂, hJ₂c, hxJ₂⟩ := hx
          rcases hchain.total hJ₁c hJ₂c with hle | hle
          · refine ⟨J₂, hJ₂c, ?_⟩
            rw [Finset.coe_insert, Set.insert_subset_iff]
            exact ⟨hxJ₂, hTJ₁.trans hle⟩
          · refine ⟨J₁, hJ₁c, ?_⟩
            rw [Finset.coe_insert, Set.insert_subset_iff]
            exact ⟨hle hxJ₂, hTJ₁⟩
      obtain ⟨J, hJc, hFJ⟩ := hFin F (hF ▸ Ideal.subset_span)
      have hJeq : Ideal.span (F : Set A) = J :=
        le_antisymm (Ideal.span_le.mpr hFJ) (hF.symm ▸ le_sSup hJc)
      exact hcS hJc ⟨F, hJeq⟩
    obtain ⟨I, _, hI_max⟩ := hzorn
    have hI_notfg : ¬ I.FG := hI_max.prop
    have hgt_fg : ∀ J : Ideal A, I < J → J.FG := by
      intro J hIJ
      by_contra hJnot
      exact hIJ.not_ge (hI_max.le_of_ge hJnot hIJ.le)
    -- I is prime (Dales–Żelazko Theorem 2.3)
    haveI hI_prime : I.IsPrime :=
      OMA.P_dales_zelazko_commutative.isPrime_of_maximal_not_fg hI_notfg hgt_fg
    -- I is closed (Sinclair–Tullo Lemma 1)
    haveI hI_closed : IsClosed (I : Set A) := by
      by_cases heq : I = Submodule.topologicalClosure I
      · rw [heq]; exact isClosed_closure
      · have hlt : I < Submodule.topologicalClosure I :=
          lt_of_le_of_ne (Submodule.le_topologicalClosure I) heq
        exact OMA.P_dales_zelazko_commutative.isClosed_of_closure_fg I (hgt_fg _ hlt)
    -- A ⧸ I is a commutative Noetherian complex Banach integral domain!
    have hNoethQ : IsNoetherianRing (A ⧸ I) := by
      rw [isNoetherianRing_iff_ideal_fg]
      intro K
      by_cases hKbot : K = ⊥
      · rw [hKbot]; exact ⟨∅, by simp⟩
      · let K' : Ideal A := K.comap (Ideal.Quotient.mk I)
        have hIK' : I < K' := by
          refine lt_of_le_of_ne (fun x hx => by
            change Ideal.Quotient.mk I x ∈ K
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact K.zero_mem) ?_
          intro heq
          apply hKbot
          rw [eq_bot_iff]
          intro y hy
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
          have hxI : x ∈ I := heq ▸ hy
          exact (Ideal.Quotient.eq_zero_iff_mem.mpr hxI) ▸ Submodule.zero_mem ⊥
        have hK'fg : K'.FG := hgt_fg K' hIK'
        have hmap : K'.map (Ideal.Quotient.mk I) = K :=
          Ideal.map_comap_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective K
        rw [← hmap]
        exact hK'fg.map (Ideal.Quotient.mk I)
    -- By Banach Integral Domain Lemma, every element of A ⧸ I is a scalar multiple of 1, hence I is maximal!
    have hI_max_ideal : I.IsMaximal := by
      rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
      refine { exists_pair_ne := exists_pair_ne (A ⧸ I), mul_comm := mul_comm, mul_inv_cancel := ?_ }
      intro x hx
      obtain ⟨z, rfl⟩ := OMA.P_dales_zelazko_commutative.exists_algebraMap_eq_of_noetherian_domain x
      have hz : z ≠ 0 := fun h0 => hx (by simp [h0])
      refine ⟨algebraMap ℂ (A ⧸ I) z⁻¹, ?_⟩
      rw [← map_mul, mul_inv_cancel₀ hz, map_one]
    exact hI_notfg (hDZ I hI_max_ideal)
  -- Step 2: Every prime ideal P of A is closed, so A ⧸ P ≅ ℂ, hence every prime ideal is maximal!
  have hPrime_scalar : ∀ (P : Ideal A), P.IsPrime → ∀ x : A ⧸ P, ∃ z : ℂ, x = algebraMap ℂ (A ⧸ P) z := by
    intro P hP
    haveI : IsClosed (P : Set A) :=
      OMA.P_dales_zelazko_commutative.isClosed_of_closure_fg P (IsNoetherian.noetherian _)
    haveI : IsNoetherianRing (A ⧸ P) := Ideal.Quotient.isNoetherianRing P
    exact OMA.P_dales_zelazko_commutative.exists_algebraMap_eq_of_noetherian_domain
  have hPrime_max : ∀ (P : Ideal A), P.IsPrime → P.IsMaximal := by
    intro P hP
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    refine { exists_pair_ne := exists_pair_ne (A ⧸ P), mul_comm := mul_comm, mul_inv_cancel := ?_ }
    intro x hx
    obtain ⟨z, rfl⟩ := hPrime_scalar P hP x
    have hz : z ≠ 0 := fun h0 => hx (by simp [h0])
    refine ⟨algebraMap ℂ (A ⧸ P) z⁻¹, ?_⟩
    rw [← map_mul, mul_inv_cancel₀ hz, map_one]
  -- Step 3: Ring.KrullDimLE 0 A, so Spec = {P | P.IsPrime} is finite!
  haveI : Ring.KrullDimLE 0 A := Ring.krullDimLE_zero_iff.mpr hPrime_max
  let Spec := {P : Ideal A // P.IsPrime}
  haveI : Finite Spec :=
    (minimalPrimes.finite_of_isNoetherianRing A).subset Ideal.mem_minimalPrimes_of_krullDimLE_zero
  -- Step 4: Since Ring.jacobson A = ⊥ and every prime is maximal, sInf Spec = ⊥,
  -- so A embeds ℂ-linearly into Π P : Spec, A ⧸ P.1, which is finite-dimensional over ℂ!
  have h_inf_bot : (⨅ P : Spec, P.1) = ⊥ := by
    rw [← hss]
    apply le_antisymm
    · refine le_sInf fun M hM => ?_
      have hMmax : M.IsMaximal := ⟨hM⟩
      exact iInf_le (fun P : Spec => P.1) ⟨M, hMmax.isPrime⟩
    · refine le_iInf fun P => ?_
      exact sInf_le (hPrime_max P.1 P.2).out
  haveI : ∀ P : Spec, Module.Finite ℂ (A ⧸ P.1) := by
    intro P
    refine Module.Finite.of_surjective (Algebra.linearMap ℂ (A ⧸ P.1)) fun x => ?_
    obtain ⟨z, rfl⟩ := hPrime_scalar P.1 P.2 x
    exact ⟨z, rfl⟩
  let Φ : A →ₗ[ℂ] Π P : Spec, A ⧸ P.1 :=
    LinearMap.pi fun P => (Ideal.Quotient.mkₐ ℂ P.1).toLinearMap
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have hxP : ∀ P : Spec, x ∈ P.1 := by
      intro P
      have h0 : Φ x P = 0 := congrFun (LinearMap.mem_ker.mp hx) P
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hxinf : x ∈ ⨅ P : Spec, P.1 := (Submodule.mem_iInf _).mpr hxP
    rwa [h_inf_bot] at hxinf
  exact Module.Finite.of_injective Φ hΦ_inj
