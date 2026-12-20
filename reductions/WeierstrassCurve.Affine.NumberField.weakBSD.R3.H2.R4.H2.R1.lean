import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R4
import Mathlib

/-!
# A packing test for the central order

At scale n take points incongruent modulo 2^n. The free quotient supplies a
box of side 2^n in each independent direction. A deficit of even one in the
central order would make the product of the box size and the absolute value
of the L-function grow at least as fast as 2^n. Consequently a bound with
base 3/2 on an unbounded set of scales suffices, even in the presence of a
possible pole. The packing estimate is the remaining arithmetic
input. Finite generation is derived here by descent.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R4_H2_R1

open Filter
open scoped Topology

private lemma descend (A : Type) [AddCommGroup A] (S : Finset A)
    (rep : ∀ P, ∃ R ∈ S, ∃ Q : A, P = R + (2 : ℕ) • Q)
    (h : A → ℝ) (pos : ∀ P, 0 ≤ h P) (proper : ∀ b, {P | h P ≤ b}.Finite)
    (dbl : ∀ P, h ((2 : ℕ) • P) = 4 * h P)
    (sub : ∀ P R, h (P - R) ≤ 2 * h P + 2 * h R) : Module.Finite ℤ A := by
  classical
  obtain ⟨B, hB⟩ := (S.finite_toSet.image h).bddAbove
  let F := (proper (B + 2)).toFinset
  let M := Submodule.span ℤ (F : Set A)
  have small (P : A) (hp : h P ≤ B + 2) : P ∈ M :=
    Submodule.subset_span (by simpa [F] using hp)
  have cover (n : ℕ) (P : A) (hp : h P ≤ n) : P ∈ M := by
    induction n generalizing P with
    | zero =>
      obtain ⟨R, hR, _⟩ := rep P
      have hr : h R ≤ B := hB (Set.mem_image_of_mem h hR)
      apply small
      norm_num at hp
      linarith [pos R]
    | succ n ih =>
      by_cases hs : h P ≤ B + 2
      · exact small P hs
      obtain ⟨R, hR, Q, he⟩ := rep P
      have hr : h R ≤ B := hB (Set.mem_image_of_mem h hR)
      have hq := sub P R
      rw [show P - R = (2 : ℕ) • Q by rw [he, add_sub_cancel_left], dbl] at hq
      push_cast at hp
      rw [he]
      exact M.add_mem (small R (by linarith)) (M.nsmul_mem (ih Q (by linarith)) 2)
  apply Module.Finite.of_fg_top
  exact ⟨F, top_unique fun P _ => cover ⌈h P⌉₊ P (Nat.le_ceil _)⟩

private lemma box (A : Type) [AddCommGroup A] [Module.Finite ℤ A] (m : ℕ) :
    ∃ P : Fin (m ^ Module.finrank ℤ A) → A,
      ∀ i j, ∀ Q : A, P i - P j = m • Q → i = j := by
  let T := Submodule.torsion ℤ A
  let r := Module.finrank ℤ (A ⧸ T)
  have hr : r = Module.finrank ℤ A := by
    have htors : Module.IsTorsion ℤ T := Submodule.torsion_isTorsion
    have ht : Module.finrank ℤ T = 0 := htors.finrank_eq_zero
    simpa only [ht, add_zero] using T.finrank_quotient_add_finrank
  rw [← hr]
  let f : A →ₗ[ℤ] (Fin r → ℤ) :=
    (Module.finBasis ℤ (A ⧸ T)).equivFun.toLinearMap.comp T.mkQ
  have hf : Function.Surjective f :=
    (Module.finBasis ℤ (A ⧸ T)).equivFun.surjective.comp T.mkQ_surjective
  let e : Fin (m ^ r) ≃ (Fin r → Fin m) := Fintype.equivOfCardEq (by simp)
  choose P hP using fun i => hf (fun a => ((e i a).val : ℤ))
  refine ⟨P, fun i j Q he => e.injective ?_⟩
  funext a
  have hdiff := congrArg (fun x => f x a) he
  simp only [map_sub, map_nsmul, Pi.sub_apply, Pi.smul_apply, hP, nsmul_eq_mul] at hdiff
  have hd : (m : ℤ) ∣ ((e i a).val : ℤ) - (e j a).val := ⟨_, hdiff⟩
  have heq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hd
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero] at heq
  exact Fin.ext (((ZMod.natCast_eq_natCast_iff _ _ m).mp heq).eq_of_lt_of_lt
    (e i a).isLt (e j a).isLt)

private lemma order_test (L : ℂ → ℂ) (hL : MeromorphicAt L 1) (r : ℕ)
    (hs : ∃ᶠ n : ℕ in atTop,
      ((2 : ℝ) ^ n) ^ r * ‖L (1 + (2 : ℂ)⁻¹ ^ n)‖ ≤ (3 / 2 : ℝ) ^ n) :
    (r : WithTop ℤ) ≤ meromorphicOrderAt L 1 := by
  cases ho : meromorphicOrderAt L 1 with
  | top => exact le_top
  | coe a =>
    change ((r : ℤ) : WithTop ℤ) ≤ ↑a
    rw [WithTop.coe_le_coe]
    by_contra! ha
    obtain ⟨g, hg, hg1, hfac⟩ := (meromorphicOrderAt_eq_int_iff hL).mp ho
    let z (n : ℕ) := 1 + (2 : ℂ)⁻¹ ^ n
    have hz : Tendsto z atTop (𝓝[≠] 1) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hl : Tendsto (fun n : ℕ => (2 : ℂ)⁻¹ ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
        simpa [z] using (tendsto_const_nhds (x := (1 : ℂ))).add hl
      · exact Eventually.of_forall fun n => by
          change 1 + (2 : ℂ)⁻¹ ^ n ≠ 1
          simp
    have hval : Tendsto (fun n => ‖g (z n)‖) atTop (𝓝 ‖g 1‖) :=
      (hg.continuousAt.tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin hz)).norm
    have hdec : Tendsto (fun n : ℕ => (3 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlarge := hdec.eventually_lt hval (norm_pos_iff.mpr hg1)
    obtain ⟨n, hn, he, hl⟩ := (hs.and_eventually ((hz.eventually hfac).and hlarge)).exists
    have hnrm : ‖L (z n)‖ = ((2 : ℝ) ^ n) ^ (-a) * ‖g (z n)‖ := by
      rw [he, smul_eq_mul, norm_mul, norm_zpow]
      simp [z, norm_pow, inv_pow, zpow_neg]
    change ((2 : ℝ) ^ n) ^ r * ‖L (z n)‖ ≤ _ at hn
    rw [hnrm, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ (by positivity)] at hn
    have hb : (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ n) ^ ((r : ℤ) + -a) := by
      simpa only [zpow_one] using zpow_le_zpow_right₀
        (one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := n))
        (show (1 : ℤ) ≤ (r : ℤ) + -a by omega)
    have hlt : (3 / 2 : ℝ) ^ n < 2 ^ n * ‖g (z n)‖ := by
      calc
        _ = (2 : ℝ) ^ n * (3 / 4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
        _ < _ := mul_lt_mul_of_pos_left hl (by positivity)
    exact (not_lt_of_ge hn) (hlt.trans_le (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))

/-- A finite set of representatives modulo doubling. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ S : Finset E.Point, ∀ P, ∃ R ∈ S, ∃ Q : E.Point, P = R + (2 : ℕ) • Q

/-- A proper nonnegative height with quadratic doubling and a translation bound. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ h : E.Point → ℝ, (∀ P, 0 ≤ h P) ∧ (∀ b, {P | h P ≤ b}.Finite) ∧
      (∀ P, h ((2 : ℕ) • P) = 4 * h P) ∧
      ∀ P R, h (P - R) ≤ 2 * h P + 2 * h R

/-- On arbitrarily late scales the same estimate works for every finite
family of pairwise distinct classes. No rank or order enters the test. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ᶠ n : ℕ in atTop, ∀ (k : ℕ) (P : Fin k → E.Point),
      (∀ i j, ∀ Q : E.Point, P i - P j = (2 ^ n : ℕ) • Q → i = j) →
      (k : ℝ) * ‖L (1 + (2 : ℂ)⁻¹ ^ n)‖ ≤ (3 / 2 : ℝ) ^ n

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R4.H2 := by
  intro reps height packing K _ _ _ E _ L _ hL
  obtain ⟨S, hS⟩ := reps K E
  obtain ⟨h, hp, hf, hd, hs⟩ := height K E
  let _ : Module.Finite ℤ E.Point := descend E.Point S hS h hp hf hd hs
  apply (OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R4.rankBound_iff_limit
    L (hL.1 1) (Module.finrank ℤ E.Point)).mp
  apply order_test L (hL.1 1)
  apply (packing K E L hL).mono
  intro n hn
  obtain ⟨P, hP⟩ := box E.Point (2 ^ n)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hn _ P hP

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R4_H2_R1
