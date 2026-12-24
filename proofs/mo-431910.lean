import OMAStatements.S_mo_431910
import Mathlib

namespace OMA_H_S
open OMA.S_mo_431910 Matrix

lemma d1 (t c x : ℝ) (ht : 0 < t) :
    deriv (fun s : ℝ => deriv (fun u : ℝ => Real.log (4 * t ^ 2 / (1 + t ^ 2 * (u ^ 2 + c ^ 2)) ^ 2)) s) x
      = -4 * t^2 * (1 + t^2 * c^2 - t^2 * x^2) / (1 + t ^ 2 * (x ^ 2 + c ^ 2)) ^ 2 := by
  have hD : ∀ u : ℝ, 0 < 1 + t ^ 2 * (u ^ 2 + c ^ 2) := fun u => by positivity
  have hD' : ∀ u : ℝ, HasDerivAt (fun u : ℝ => 1 + t ^ 2 * (u ^ 2 + c ^ 2)) (t^2 * (2*u)) u := by
    intro u
    have := (((hasDerivAt_pow 2 u).add_const (c^2)).const_mul (t^2)).const_add 1
    simpa using this
  have h1 : (fun s : ℝ => deriv (fun u : ℝ => Real.log (4 * t ^ 2 / (1 + t ^ 2 * (u ^ 2 + c ^ 2)) ^ 2)) s)
      = fun s => -4 * t^2 * s / (1 + t ^ 2 * (s ^ 2 + c ^ 2)) := by
    funext s
    have e : (fun u : ℝ => Real.log (4 * t ^ 2 / (1 + t ^ 2 * (u ^ 2 + c ^ 2)) ^ 2))
        = fun u => Real.log (4*t^2) - 2 * Real.log (1 + t ^ 2 * (u ^ 2 + c ^ 2)) := by
      funext u
      rw [Real.log_div (by positivity) (pow_ne_zero _ (hD u).ne'), Real.log_pow]
      norm_num
    rw [e]
    have := (((hD' s).log (hD s).ne').const_mul 2).const_sub (Real.log (4*t^2))
    rw [this.deriv]
    ring
  rw [h1]
  have h2 := ((hasDerivAt_id x).const_mul (-4 * t^2)).div (hD' x) (hD x).ne'
  simp only [id_eq] at h2
  erw [h2.deriv]
  congr 1
  ring

lemma herm (n : ℕ) (H : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    hermQ n H v = star v ⬝ᵥ (H *ᵥ v) := by
  simp only [hermQ, dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, mul_assoc]

end OMA_H_S

open OMA.S_mo_431910 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_431910.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V _ _ c w1 w2 l1 l2 h1 e1 e2
    have key : w1 = (l2 / l1) • w2 := by
      rw [div_eq_inv_mul, mul_smul, e2, ← e1, inv_smul_smul₀ h1]
    refine ⟨key, fun a b => ?_⟩
    rw [key, a, b]; simp
  · intro t x y ht
    have hD : 0 < 1 + t ^ 2 * (x ^ 2 + y ^ 2) := by positivity
    refine ⟨by unfold fsMetric; positivity, ?_⟩
    have a := OMA_H_S.d1 t y x ht
    have b := OMA_H_S.d1 t x y ht
    have e : (fun u : ℝ => Real.log (fsMetric t x u)) = fun u => Real.log (4 * t ^ 2 / (1 + t ^ 2 * (u ^ 2 + x ^ 2)) ^ 2) := by
      funext u; unfold fsMetric; rw [add_comm (x^2)]
    rw [e]
    unfold fsMetric
    rw [a, b, add_comm (y^2) (x^2)]
    field_simp
    ring
  · intro t s ht hs hne h
    apply hne
    unfold fsMetric at h
    norm_num at h
    exact (pow_left_inj₀ ht.le hs.le two_ne_zero).mp h
  · intro n H hH hneg hpos hdet
    have hev : ∀ i, hH.eigenvalues i ≤ 0 ∧ 0 < 1 + hH.eigenvalues i := by
      intro i
      set v : Fin n → ℂ := ⇑(hH.eigenvectorBasis i) with hv
      have hv0 : v ≠ 0 := by
        intro h0
        apply hH.eigenvectorBasis.orthonormal.ne_zero i
        ext j
        exact congrFun h0 j
      have hm : H *ᵥ v = hH.eigenvalues i • v := hH.mulVec_eigenvectorBasis i
      have hp : 0 < (star v ⬝ᵥ v).re := by
        open scoped ComplexOrder in
        have := (RCLike.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv0)).1
        simpa using this
      have a := hneg v
      have b := hpos v hv0
      rw [OMA_H_S.herm, hm, dotProduct_smul, Complex.smul_re, smul_eq_mul] at a
      rw [OMA_H_S.herm, add_mulVec, one_mulVec, hm, dotProduct_add, dotProduct_smul, Complex.add_re, Complex.smul_re, smul_eq_mul] at b
      constructor
      · exact nonpos_of_mul_nonpos_left a hp
      · have : 0 < (1 + hH.eigenvalues i) * (star v ⬝ᵥ v).re := by linarith
        exact pos_of_mul_pos_left this hp.le
    have hprod : ∏ i, (1 + hH.eigenvalues i) = 1 := by
      have hs := hH.spectral_theorem
      have : (1 + H).det = ∏ i, (1 + (hH.eigenvalues i : ℂ)) := by
        conv_lhs => rw [hs, ← map_one (Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary), ← map_add]
        rw [Unitary.conjStarAlgAut_apply, det_mul_right_comm]
        rw [Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2, one_mul, ← diagonal_one, diagonal_add, det_diagonal]
        rfl
      rw [this] at hdet
      exact_mod_cast hdet
    have hz : hH.eigenvalues = 0 := by
      funext i
      by_contra hi
      have : ∏ i, (1 + hH.eigenvalues i) < ∏ i : Fin n, (1:ℝ) :=
        Finset.prod_lt_prod (fun j _ => (hev j).2) (fun j _ => by linarith [(hev j).1])
          ⟨i, Finset.mem_univ _, by
            have := lt_of_le_of_ne (hev i).1 hi
            linarith⟩
      rw [hprod, Finset.prod_const_one] at this
      exact lt_irrefl _ this
    exact hH.eigenvalues_eq_zero_iff.mp hz
  · intro m g h u v
    constructor
    · have e1 : ∀ s : ℝ, deriv (fun τ : ℝ => dingEnergy m (g + τ • h) (u + τ • v)) s
          = (∑ i, (g i + s * h i) * h i) + ∑ i, Real.exp (u i + s * v i) * v i := by
        intro s
        have l : ∀ a b : ℝ, HasDerivAt (fun τ : ℝ => a + τ * b) b s := fun a b => by
          simpa using ((hasDerivAt_id s).mul_const b).const_add a
        have A := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (l (g i) (h i)).pow 2)).const_mul (1/2 : ℝ)
        have B := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (l (u i) (v i)).exp)
        have C := A.add B
        unfold dingEnergy
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        erw [C.deriv]
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast; ring
      simp only [e1]
      have l : ∀ a b : ℝ, HasDerivAt (fun τ : ℝ => a + τ * b) b 0 := fun a b => by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const b).const_add a
      have A := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (l (g i) (h i)).mul_const (h i))
      have B := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => ((l (u i) (v i)).exp).mul_const (v i))
      refine (A.add B).congr_deriv ?_
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
      · ring
      · simp; ring
    · intro hv
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      have : 0 < ∑ i, Real.exp (u i) * v i ^ 2 :=
        Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by
          have : v i ≠ 0 := hi
          positivity⟩
      have : 0 ≤ ∑ i, h i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
