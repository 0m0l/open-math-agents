import OMAReductions.R_mo_433746_R1

/-!
# The weak spectrum, interval estimates, and regular representatives

Credit: @lastguru-net
Sources: https://arxiv.org/abs/0906.3113, especially Theorem 6 and Corollary 3.

The weak spectral decomposition can be built from the compact resolvent of
the closed form without any simplicity or asymptotic result. The ordered
spectrum estimates are stated independently of the choice of real normalized
eigenvectors, and regularity is a separate assertion about weak solutions.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace OMA.R_mo_433746_R1_H2_R1

open OMA.S_mo_433746

private theorem pair_congr {f f' g g' : ℝ → ℝ}
    (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') :
    (∫ x in interval, f x * g x) = ∫ x in interval, f' x * g' x := by
  apply integral_congr_ae
  exact ae_restrict_of_ae (hf.mul hg)

private theorem form_const_mul (c : ℝ) {f : ℝ → ℝ} (hf : IsFormDomain f) :
    IsFormDomain (fun x => c * f x) := by
  refine ⟨hf.1.const_mul c, ?_, ?_⟩
  · filter_upwards [hf.2.1] with x hx hxi
    simp [hx hxi]
  · convert hf.2.2.const_mul (c ^ 2) using 1
    funext z
    rw [← mul_sub, mul_pow, mul_div_assoc]

private theorem distinct_pair_zero {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IsWeakEigenfunction f a) (hg : IsWeakEigenfunction g b) (hab : a ≠ b) :
    (∫ x in interval, f x * g x) = 0 := by
  have hs : energy f g = energy g f := by simp only [energy, mul_comm (f _ - f _) (g _ - g _)]
  have hip : (∫ x in interval, g x * f x) = ∫ x in interval, f x * g x := by
    simp only [mul_comm (g _) (f _)]
  rw [hf.2 g hg.1, hg.2 f hf.1, hip] at hs
  exact (mul_eq_zero.mp (show (a - b) * (∫ x in interval, f x * g x) = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr hab)

/-- The compact-resolvent part: an ordered real weak eigenbasis.
Two form-domain elements with the same coefficients agree almost everywhere. -/
def H1 : Prop :=
  ∃ (e : ℕ → ℝ) (u : ℕ → ℝ → ℝ),
    Monotone e ∧ (∀ j, 0 < e j) ∧ (∀ j, IsWeakEigenfunction (u j) (e j)) ∧
    (∀ j k, (∫ x in interval, u j x * u k x) = if j = k then 1 else 0) ∧
    (∀ f g : ℝ → ℝ, IsFormDomain f → IsFormDomain g →
      (∀ j, (∫ x in interval, f x * u j x) = ∫ x in interval, g x * u j x) →
      f =ᵐ[volume] g)

/-- The interval-specific spectrum: simplicity, the two-term eigenvalue
estimate, and the alternating parity of continuous representatives. -/
def H2 : Prop :=
  ∀ (e : ℕ → ℝ) (u : ℕ → ℝ → ℝ),
    Monotone e → (∀ j, 0 < e j) → (∀ j, IsWeakEigenfunction (u j) (e j)) →
    (∀ j, Continuous (u j)) →
    (∀ j k, (∫ x in interval, u j x * u k x) = if j = k then 1 else 0) →
    (∀ f g : ℝ → ℝ, IsFormDomain f → IsFormDomain g →
      (∀ j, (∫ x in interval, f x * u j x) = ∫ x in interval, g x * u j x) →
      f =ᵐ[volume] g) →
    StrictMono e ∧
    (∃ C : ℝ, 0 < C ∧ ∀ j, |e j - (((j : ℝ) + 1) * Real.pi / 2 - Real.pi / 8)| ≤
      C / ((j : ℝ) + 1)) ∧
    (∀ j x, u j (-x) = if j % 2 = 0 then u j x else -u j x)

/-- Regularity for each nonzero weak mode, with a principal-value equation on
its continuous zero extension. -/
def H3 : Prop :=
  ∀ (h : ℝ → ℝ) (l : ℝ), IsWeakEigenfunction h l → ¬ (h =ᵐ[volume] 0) →
    ∃ g : ℝ → ℝ, g =ᵐ[volume] h ∧ Continuous g ∧ ContDiffOn ℝ 2 g interval ∧
      (∀ x ∉ interval, g x = 0) ∧ IsWeakEigenfunction g l ∧
      ∀ x ∈ interval, Tendsto (truncatedOperator g x)
        (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (𝓝 (l * g x))

theorem main : H1 → H2 → H3 → OMA.R_mo_433746_R1.H2 := by
  classical
  intro hbase hinterval hsmooth
  obtain ⟨e, u, hmon, hpos, hu, horth, hsep⟩ := hbase
  have hunz (j : ℕ) : ¬ (u j =ᵐ[volume] 0) := by
    intro h
    have hz := pair_congr h h
    have hh := horth j j
    simp at hz hh
    linarith
  choose v hv huv hC hvzero hvweak hvpv using fun j => hsmooth (u j) (e j) (hu j) (hunz j)
  have ho (j k : ℕ) : (∫ x in interval, v j x * v k x) = if j = k then 1 else 0 :=
    (pair_congr (hv j) (hv k)).trans (horth j k)
  have hdist (f g : ℝ → ℝ) (hf : IsFormDomain f) (hg : IsFormDomain g)
      (h : ∀ j, (∫ x in interval, f x * v j x) = ∫ x in interval, g x * v j x) :
      f =ᵐ[volume] g := by
    apply hsep f g hf hg
    intro j
    exact (pair_congr Filter.EventuallyEq.rfl (hv j)).symm.trans
      ((h j).trans (pair_congr Filter.EventuallyEq.rfl (hv j)))
  obtain ⟨hstrict, ⟨C, hCpos, hrate⟩, hpar⟩ := hinterval e v hmon hpos hvweak huv ho hdist
  refine ⟨e, v, C, hCpos, hstrict, hpos, hrate, ?_, ho, ?_⟩
  · exact fun j => ⟨huv j, hC j, hvzero j, hpar j, hvweak j, hvpv j⟩
  · intro f a hf hfe hfnz hw
    have hcoeff : ∃ j, (∫ x in interval, f x * v j x) ≠ 0 := by
      by_contra! hnone
      have heq : f =ᵐ[(volume : Measure ℝ)] (fun _ => 0) := by
        have hz : IsFormDomain (fun _ : ℝ => (0 : ℝ)) := by
          refine ⟨MemLp.zero, ?_, ?_⟩ <;> simp
        exact hdist f (fun _ => 0) hw.1 hz (by simpa using hnone)
      exact hfnz (Measure.eq_of_ae_eq heq hf continuous_zero)
    obtain ⟨j, hj⟩ := hcoeff
    have hea : a = e j := by
      by_contra hn
      exact hj (distinct_pair_zero hw (hvweak j) hn)
    let c := ∫ x in interval, f x * v j x
    have hrep : f = fun x => c * v j x := by
      apply Measure.eq_of_ae_eq (μ := (volume : Measure ℝ)) _ hf (continuous_const.mul (huv j))
      apply hdist f (fun x => c * v j x) hw.1 (form_const_mul c (hvweak j).1)
      intro k
      have hr : (∫ x in interval, (c * v j x) * v k x) = c * (if j = k then 1 else 0) := by
        simp only [mul_assoc, integral_const_mul, ho]
      rw [hr]
      by_cases h : j = k
      · subst k
        simp [c]
      · rw [if_neg h, mul_zero]
        exact distinct_pair_zero hw (hvweak k) (fun he => h (hstrict.injective (hea.symm.trans he)))
    have heven : j % 2 = 0 := by
      by_contra hn
      have hzero (x : ℝ) : f x = 0 := by
        have he := hfe x
        rw [congrFun hrep (-x), congrFun hrep x, hpar, if_neg hn, mul_neg] at he
        rw [congrFun hrep x]
        linarith
      exact hfnz (funext hzero)
    exact ⟨j, c, heven, hea, hj, congrFun hrep⟩

end OMA.R_mo_433746_R1_H2_R1
