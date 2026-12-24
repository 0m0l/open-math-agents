import OMAStatements.S_mo_181269
import Mathlib

namespace OMA.W256

open Filter Topology
open OMA.S_mo_181269

theorem bnd181 (s w l K : ℝ) (hs : 0 ≤ s) (hw : 0 < w) (hw1 : w ≤ 1) (hsw : s*w ≤ 1)
    (hl : 0 < l) (hl1 : l ≤ 1) (hK : 0 ≤ K) :
    |4*s*w^2*(2*l^2+l) - 2*K*l*w| ≤ 12 + 2*K ∧
    s*|4*s*w^2*(2*l^2+l) - 2*K*l*w| ≤ (12+2*K)*l := by
  have hsw0 : 0 ≤ s*w := mul_nonneg hs hw.le
  have hl2 : 2*l^2 + l ≤ 3*l := by nlinarith
  have hl20 : 0 ≤ 2*l^2 + l := by positivity
  have hKl0 : 0 ≤ K*l := mul_nonneg hK hl.le
  have hA0 : 0 ≤ 4*s*w^2*(2*l^2+l) := by positivity
  have hB0 : 0 ≤ 2*K*l*w := by positivity
  have hA : 4*s*w^2*(2*l^2+l) ≤ 12*l := by
    have e : 4*s*w^2*(2*l^2+l) = 4*(s*w)*w*(2*l^2+l) := by ring
    rw [e]
    have h1 : 4*(s*w)*w ≤ 4 := by nlinarith
    have h2 : 4*(s*w)*w*(2*l^2+l) ≤ 4*(3*l) := mul_le_mul h1 hl2 hl20 (by norm_num)
    linarith
  have hB : 2*K*l*w ≤ 2*K*l := by nlinarith
  have habs : |4*s*w^2*(2*l^2+l) - 2*K*l*w| ≤ 4*s*w^2*(2*l^2+l) + 2*K*l*w := by
    rw [abs_le]; constructor <;> linarith
  have hsA : s*(4*s*w^2*(2*l^2+l)) ≤ 12*l := by
    have e : s*(4*s*w^2*(2*l^2+l)) = 4*((s*w)*(s*w))*(2*l^2+l) := by ring
    rw [e]
    have h1 : 4*((s*w)*(s*w)) ≤ 4 := by nlinarith
    have h2 : 4*((s*w)*(s*w))*(2*l^2+l) ≤ 4*(3*l) := mul_le_mul h1 hl2 hl20 (by norm_num)
    linarith
  have hsB : s*(2*K*l*w) ≤ 2*K*l := by
    have e : s*(2*K*l*w) = (2*(K*l))*(s*w) := by ring
    rw [e]; nlinarith
  have hKl : K*l ≤ K := by nlinarith
  constructor
  · linarith
  · calc s*|4*s*w^2*(2*l^2+l) - 2*K*l*w|
        ≤ s*(4*s*w^2*(2*l^2+l) + 2*K*l*w) := mul_le_mul_of_nonneg_left habs hs
      _ ≤ (12+2*K)*l := by nlinarith

theorem d2_181 (a s c : ℝ) (hpos : ∀ r : ℝ, 1 < a + (s + 2*c*r + r^2)) :
    iteratedDeriv 2 (fun r : ℝ => (Real.log (a + (s + 2*c*r + r^2)))⁻¹) 0 =
      -2*(a+s)⁻¹*((Real.log (a+s))⁻¹)^2 +
        (4*((a+s)⁻¹)^2*((Real.log (a+s))⁻¹)^2 + 8*((a+s)⁻¹)^2*((Real.log (a+s))⁻¹)^3)*c^2 := by
  have hQne : ∀ r : ℝ, a + (s + 2*c*r + r^2) ≠ 0 := fun r => by linarith [hpos r]
  have hLne : ∀ r : ℝ, Real.log (a + (s + 2*c*r + r^2)) ≠ 0 := fun r =>
    (Real.log_pos (hpos r)).ne'
  have hQ : ∀ r : ℝ, HasDerivAt (fun r : ℝ => a + (s + 2*c*r + r^2)) (2*c + 2*r) r := by
    intro r
    have h := ((((hasDerivAt_id' r).const_mul (2*c)).const_add s).add
      ((hasDerivAt_id' r).pow 2)).const_add a
    exact h.congr_deriv (by norm_num)
  have hD : ∀ r : ℝ, HasDerivAt (fun r : ℝ => (Real.log (a + (s + 2*c*r + r^2)))⁻¹)
      (-((2*c + 2*r) / (a + (s + 2*c*r + r^2))) / (Real.log (a + (s + 2*c*r + r^2)))^2) r :=
    fun r => ((hQ r).log (hQne r)).inv (hLne r)
  have hderiv : deriv (fun r : ℝ => (Real.log (a + (s + 2*c*r + r^2)))⁻¹) =
      fun r => -((2*c + 2*r) / (a + (s + 2*c*r + r^2))) / (Real.log (a + (s + 2*c*r + r^2)))^2 :=
    funext fun r => (hD r).deriv
  have hnum : HasDerivAt (fun r : ℝ => 2*c + 2*r) 2 0 := by
    have h := ((hasDerivAt_id' (0:ℝ)).const_mul 2).const_add (2*c)
    exact h.congr_deriv (by norm_num)
  have hdiv := (hnum.div (hQ 0) (hQne 0)).neg
  have hlog2 := ((hQ 0).log (hQne 0)).pow 2
  have hfin := hdiv.div hlog2 (pow_ne_zero 2 (hLne 0))
  have e0 : a + (s + 2*c*0 + 0^2) = a + s := by ring
  have hQ0 : a + s ≠ 0 := e0 ▸ hQne 0
  have hL0 : Real.log (a + s) ≠ 0 := e0 ▸ hLne 0
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv]
  have hfin' : HasDerivAt (fun r : ℝ => -((2*c + 2*r) / (a + (s + 2*c*r + r^2))) /
      (Real.log (a + (s + 2*c*r + r^2)))^2) _ 0 := hfin
  rw [hfin'.deriv]
  have e1 : a + (s + (0:ℝ)^2) = a + s := by ring
  simp only [Pi.pow_apply, Pi.neg_apply, Pi.div_apply, mul_zero, add_zero, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one, e1]
  field_simp
  ring

theorem aux181 : type_of% @OMA.S_mo_181269.main := by
  intro N _
  have hQ1 : ∀ x : EuclideanSpace ℝ (Fin N), Real.exp 1 ≤ Real.exp 1 + ‖x‖^2 := fun x => by
    have := sq_nonneg ‖x‖; linarith
  have he1 : (1:ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1:ℝ) ≠ 0); linarith
  have hQpos : ∀ x : EuclideanSpace ℝ (Fin N), 0 < Real.exp 1 + ‖x‖^2 := fun x => by
    linarith [hQ1 x]
  have hL1 : ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ Real.log (Real.exp 1 + ‖x‖^2) := fun x =>
    (Real.le_log_iff_exp_le (hQpos x)).2 (hQ1 x)
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin N) => ‖x‖^2) := contDiff_norm_sq ℝ
  have hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin N) => Real.exp 1 + ‖x‖^2) := contDiff_const.add hs
  have hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin N) => (Real.exp 1 + ‖x‖^2)⁻¹) :=
    hq.inv fun x => (hQpos x).ne'
  have hl : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin N) => (Real.log (Real.exp 1 + ‖x‖^2))⁻¹) :=
    (hq.log fun x => (hQpos x).ne').inv fun x => by linarith [hL1 x]
  refine ⟨fun x => 4*‖x‖^2*((Real.exp 1 + ‖x‖^2)⁻¹)^2*
      (2*((Real.log (Real.exp 1 + ‖x‖^2))⁻¹)^2 + (Real.log (Real.exp 1 + ‖x‖^2))⁻¹)
      - 2*(N:ℝ)*(Real.log (Real.exp 1 + ‖x‖^2))⁻¹*(Real.exp 1 + ‖x‖^2)⁻¹,
    fun x => (Real.log (Real.exp 1 + ‖x‖^2))⁻¹, ?_, ?_, ?_, hl, ?_, ?_, ?_⟩
  · exact (((contDiff_const.mul hs).mul (hw.pow 2)).mul
      ((contDiff_const.mul (hl.pow 2)).add hl)).sub ((contDiff_const.mul hl).mul hw)
  · refine ⟨12 + 2*(N:ℝ), fun x => ?_⟩
    refine (bnd181 (‖x‖^2) _ _ (N:ℝ) (sq_nonneg _) (inv_pos.2 (hQpos x)) ?_ ?_
      (inv_pos.2 (by linarith [hL1 x])) ?_ (Nat.cast_nonneg N)).1
    · exact inv_le_one_of_one_le₀ (by linarith [hQ1 x])
    · rw [← div_eq_mul_inv, div_le_one (hQpos x)]; linarith [Real.exp_pos 1]
    · exact inv_le_one_of_one_le₀ (hL1 x)
  · intro ε hε
    have hK : (0:ℝ) < 12 + 2*(N:ℝ) := by positivity
    refine ⟨Real.exp ((12 + 2*(N:ℝ))/ε), fun x hx => ?_⟩
    have hb := (bnd181 (‖x‖^2) (Real.exp 1 + ‖x‖^2)⁻¹ (Real.log (Real.exp 1 + ‖x‖^2))⁻¹ (N:ℝ)
      (sq_nonneg _) (inv_pos.2 (hQpos x))
      (inv_le_one_of_one_le₀ (by linarith [hQ1 x]))
      (by rw [← div_eq_mul_inv, div_le_one (hQpos x)]; linarith [Real.exp_pos 1])
      (inv_pos.2 (by linarith [hL1 x])) (inv_le_one_of_one_le₀ (hL1 x)) (Nat.cast_nonneg N)).2
    refine hb.trans ?_
    have hR1 : (1:ℝ) ≤ Real.exp ((12 + 2*(N:ℝ))/ε) := Real.one_le_exp (by positivity)
    have hx1 : (1:ℝ) ≤ ‖x‖ := hR1.trans hx
    have hxx : ‖x‖ ≤ ‖x‖^2 := by nlinarith
    have hlog : (12 + 2*(N:ℝ))/ε ≤ Real.log (Real.exp 1 + ‖x‖^2) := by
      rw [Real.le_log_iff_exp_le (hQpos x)]
      linarith [Real.exp_pos 1]
    have hLpos : 0 < Real.log (Real.exp 1 + ‖x‖^2) := by linarith [hL1 x]
    rw [← div_eq_mul_inv, div_le_iff₀ hLpos]
    rw [div_le_iff₀ hε] at hlog
    linarith [mul_comm ε (Real.log (Real.exp 1 + ‖x‖^2))]
  · exact ⟨0, by simp⟩
  · intro x
    have key : ∀ i : Fin N, iteratedDeriv 2
        (fun r : ℝ => (Real.log (Real.exp 1 + ‖x + r • EuclideanSpace.single i (1 : ℝ)‖^2))⁻¹) 0 =
        -2*(Real.exp 1+‖x‖^2)⁻¹*((Real.log (Real.exp 1+‖x‖^2))⁻¹)^2 +
        (4*((Real.exp 1+‖x‖^2)⁻¹)^2*((Real.log (Real.exp 1+‖x‖^2))⁻¹)^2 +
          8*((Real.exp 1+‖x‖^2)⁻¹)^2*((Real.log (Real.exp 1+‖x‖^2))⁻¹)^3)*(x i)^2 := by
      intro i
      have hn : ∀ r : ℝ, ‖x + r • EuclideanSpace.single i (1 : ℝ)‖^2 =
          ‖x‖^2 + 2*(x i)*r + r^2 := by
        intro r
        rw [norm_add_sq_real, norm_smul, real_inner_smul_right]
        simp [EuclideanSpace.inner_single_right]
        ring
      simp only [hn]
      refine d2_181 (Real.exp 1) (‖x‖^2) (x i) fun r => ?_
      rw [← hn r]
      have := sq_nonneg ‖x + r • EuclideanSpace.single i (1 : ℝ)‖
      linarith
    have hsum : ∑ i : Fin N, (x i)^2 = ‖x‖^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp
    unfold laplacian
    simp only [key]
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, hsum, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  · have h1 : Tendsto (fun x : EuclideanSpace ℝ (Fin N) => ‖x‖) (cocompact _) atTop :=
      tendsto_norm_cocompact_atTop
    have h2 : Tendsto (fun x : EuclideanSpace ℝ (Fin N) => Real.exp 1 + ‖x‖^2)
        (cocompact _) atTop :=
      tendsto_atTop_add_const_left _ _ ((tendsto_pow_atTop (by norm_num)).comp h1)
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp h2)

end OMA.W256

theorem OMA.solution : type_of% @OMA.S_mo_181269.main := OMA.W256.aux181
