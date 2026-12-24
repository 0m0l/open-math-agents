import OMAStatements.S_mo_496060
import Mathlib

namespace OMA_H_S

open OMA.S_mo_496060

lemma indep (n : ℕ) (e : Fin n → ℕ) (z : Fin n → ℂ) (he : ∀ j, 1 ≤ e j) (hz : z ∈ brieskornSet n e)
    (c : ℂ) (γ : ℝ) (h : ∀ j, c * grad1 n e z j + (γ:ℂ) * star (z j) = 0) : c = 0 ∧ γ = 0 := by
  obtain ⟨hF, hS⟩ := hz
  unfold brieskornPoly at hF
  unfold unitSphereEq at hS
  have hex : ∃ j, z j ≠ 0 := by
    by_contra hc
    push Not at hc
    simp [hc] at hS
  obtain ⟨j0, hj0⟩ := hex
  have he0 : ∀ j, (e j : ℂ) ≠ 0 := fun j => by
    have := he j
    exact Nat.cast_ne_zero.2 (by omega)
  have h2 : ∀ j, c * z j ^ e j + (γ:ℂ) * ((Complex.normSq (z j) / e j : ℝ) : ℂ) = 0 := by
    intro j
    have hp : z j ^ e j = z j ^ (e j - 1) * z j := by
      rw [← pow_succ, Nat.sub_add_cancel (he j)]
    have hn : (Complex.normSq (z j) : ℂ) = star (z j) * z j := Complex.normSq_eq_conj_mul_self
    have := h j
    unfold grad1 at this
    push_cast
    rw [hp, hn]
    have h3 := he0 j
    field_simp
    linear_combination (z j) * this
  have h4 := Finset.sum_eq_zero (s := Finset.univ) (fun j _ => h2 j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hF, mul_zero, zero_add,
    ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_eq_zero] at h4
  have hpos : 0 < ∑ j, Complex.normSq (z j) / (e j : ℝ) := by
    apply Finset.sum_pos'
    · intro j _
      exact div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _)
    · refine ⟨j0, Finset.mem_univ _, div_pos (Complex.normSq_pos.2 hj0) ?_⟩
      have := he j0
      exact_mod_cast (by omega : 0 < e j0)
  have hγ : γ = 0 := (mul_eq_zero.1 h4).resolve_right hpos.ne'
  refine ⟨?_, hγ⟩
  have := h j0
  rw [hγ] at this
  simp only [Complex.ofReal_zero, zero_mul, add_zero, grad1] at this
  exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero (he0 j0) (pow_ne_zero _ hj0))

lemma nondeg (n : ℕ) (u : Fin n → ℂ) (h : ∀ v : Fin n → ℂ, (∑ j, u j * v j).re = 0) : ∀ j, u j = 0 := by
  have := h (fun j => star (u j))
  rw [Complex.re_sum] at this
  have h2 : ∑ j, Complex.normSq (u j) = 0 := by
    rw [← this]
    apply Finset.sum_congr rfl
    intro j _
    simp [Complex.normSq_apply]
  intro j
  exact Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _)).1 h2 j (Finset.mem_univ _))

lemma key (n : ℕ) (e : Fin n → ℕ) (z v : Fin n → ℂ) (a b c : ℝ) :
    (∑ j, (((a:ℂ) - b * Complex.I) * grad1 n e z j + ((2*c : ℝ):ℂ) * star (z j)) * v j).re
      = a * dReF n e z v + b * dImF n e z v + c * dSphere n z v := by
  change _ = a * (∑ j, grad1 n e z j * v j).re + b * (∑ j, grad1 n e z j * v j).im + c * (2 * realInnerC n z v)
  unfold realInnerC
  simp only [Complex.re_sum, Complex.im_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma rank (n : ℕ) (e : Fin n → ℕ) (z : Fin n → ℂ) (he : ∀ j, 1 ≤ e j) (hz : z ∈ brieskornSet n e) :
    Module.finrank ℝ (brieskornTangent n e z) + 3 = 2 * n := by
  let L : (Fin n → ℂ) →ₗ[ℝ] ℝ × ℝ × ℝ := (dReF n e z).toLinearMap.prod ((dImF n e z).toLinearMap.prod (dSphere n z).toLinearMap)
  have hker : brieskornTangent n e z = LinearMap.ker L := by
    unfold brieskornTangent
    simp only [L, LinearMap.ker_prod, inf_assoc]
  have hsur : LinearMap.range L = ⊤ := by
    by_contra hc
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hc)
    have hdec : ∀ p : ℝ × ℝ × ℝ, φ p = φ (1,0,0) * p.1 + φ (0,1,0) * p.2.1 + φ (0,0,1) * p.2.2 := by
      intro p
      have : p = p.1 • ((1,0,0) : ℝ × ℝ × ℝ) + p.2.1 • (0,1,0) + p.2.2 • (0,0,1) := by
        ext <;> simp
      conv_lhs => rw [this]
      simp only [map_add, map_smul, smul_eq_mul]
      ring
    have h0 := nondeg n _ (fun v => by
      rw [key n e z v (φ (1,0,0)) (φ (0,1,0)) (φ (0,0,1))]
      have : φ (L v) = 0 := hle (LinearMap.mem_range_self L v)
      rw [hdec] at this
      exact this)
    obtain ⟨h1, h2⟩ := indep n e z he hz _ _ h0
    have ha : φ (1,0,0) = 0 := by simpa using congrArg Complex.re h1
    have hb : φ (0,1,0) = 0 := by simpa using congrArg Complex.im h1
    have hc' : φ (0,0,1) = 0 := by linarith
    apply hφ
    apply LinearMap.ext
    intro p
    rw [hdec, ha, hb, hc']
    simp
  have := LinearMap.finrank_range_add_finrank_ker L
  rw [hsur, finrank_top, ← hker] at this
  have h1 : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp
  have h2 : Module.finrank ℝ (Fin n → ℂ) = 2 * n := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex, mul_comm]
  omega

lemma crit (n : ℕ) (e : Fin n → ℕ) (z w : Fin n → ℂ) :
    (∀ v ∈ brieskornTangent n e z, dHeight n w v = 0) ↔ ∃ α β γ : ℝ, w = α • grad1 n e z + β • grad2 n e z + γ • grad3 n z := by
  have hw : ∀ v, dHeight n w v = (∑ j, v j * w j).re := fun v => rfl
  constructor
  · intro h
    let L : Fin 3 → (Fin n → ℂ) →ₗ[ℝ] ℝ := ![(dReF n e z).toLinearMap, (dImF n e z).toLinearMap, (dSphere n z).toLinearMap]
    have hm : (dHeight n w).toLinearMap ∈ Submodule.span ℝ (Set.range L) := by
      apply mem_span_of_iInf_ker_le_ker
      intro v hv
      rw [Submodule.mem_iInf] at hv
      exact h v ⟨⟨hv 0, hv 1⟩, hv 2⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hm
    refine ⟨c 0, -c 1, 2 * c 2, ?_⟩
    have h0 := nondeg n (fun j => w j - (((c 0:ℂ) - c 1 * Complex.I) * grad1 n e z j + ((2*c 2 : ℝ):ℂ) * star (z j))) (fun v => by
      rw [Finset.sum_congr rfl (fun j _ => sub_mul (w j) _ (v j)), Finset.sum_sub_distrib, Complex.sub_re]
      rw [key n e z v]
      have := LinearMap.congr_fun hc v
      simp only [Fin.sum_univ_three, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this
      change c 0 * dReF n e z v + c 1 * dImF n e z v + c 2 * dSphere n z v = dHeight n w v at this
      rw [this, hw]
      simp only [mul_comm, sub_self])
    funext j
    rw [sub_eq_zero.1 (h0 j)]
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, grad1, grad2, grad3]
    push_cast
    ring
  · rintro ⟨α, β, γ, rfl⟩ v hv
    obtain ⟨⟨h1, h2⟩, h3⟩ := hv
    have h1' : dReF n e z v = 0 := h1
    have h2' : dImF n e z v = 0 := h2
    have h3' : dSphere n z v = 0 := h3
    have := key n e z v α (-β) (γ/2)
    rw [h1', h2', h3'] at this
    simp only [mul_zero, add_zero] at this
    rw [hw, ← this]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, grad1, grad2, grad3]
    push_cast
    ring

lemma deriv_part (n : ℕ) (e : Fin n → ℕ) (z w : Fin n → ℂ) : HasFDerivAt (fun x => (brieskornPoly n e x).re) (dReF n e z) z ∧ HasFDerivAt (fun x => (brieskornPoly n e x).im) (dImF n e z) z ∧ HasFDerivAt (unitSphereEq n) (dSphere n z) z ∧ HasFDerivAt (heightFn n w) (dHeight n w) z := by
  have hF : HasFDerivAt (𝕜 := ℝ) (brieskornPoly n e) (∑ j, ((e j) • z j ^ (e j - 1)) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j)) z := by
    unfold brieskornPoly
    apply HasFDerivAt.fun_sum
    intro j _
    exact (hasFDerivAt_apply j z).pow (e j)
  refine ⟨?_, ?_, ?_, (dHeight n w).hasFDerivAt⟩
  · refine (Complex.reCLM.hasFDerivAt.comp z hF).congr_fderiv ?_
    ext v : 1
    change _ = (∑ j, grad1 n e z j * v j).re
    simp [grad1, nsmul_eq_mul]
  · refine (Complex.imCLM.hasFDerivAt.comp z hF).congr_fderiv ?_
    ext v : 1
    change _ = (∑ j, grad1 n e z j * v j).im
    simp [grad1, nsmul_eq_mul]
  · have h : ∀ j : Fin n, HasFDerivAt (𝕜 := ℝ) (fun x : Fin n → ℂ => (x j).re * (x j).re + (x j).im * (x j).im)
        (((z j).re • (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j)) + (z j).re • (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j))) +
         ((z j).im • (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j)) + (z j).im • (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j)))) z := by
      intro j
      have hr := Complex.reCLM.hasFDerivAt.comp z (hasFDerivAt_apply (𝕜 := ℝ) j z)
      have hi := Complex.imCLM.hasFDerivAt.comp z (hasFDerivAt_apply (𝕜 := ℝ) j z)
      exact (hr.mul hr).add (hi.mul hi)
    have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => h j)
    have e1 : unitSphereEq n = fun x => ∑ j, ((x j).re * (x j).re + (x j).im * (x j).im) := by
      funext x
      simp [unitSphereEq, Complex.normSq_apply]
    rw [e1]
    refine hs.congr_fderiv ?_
    ext v : 1
    change _ = 2 * realInnerC n z v
    simp only [realInnerC, ContinuousLinearMap.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp
    ring

lemma cpt (n : ℕ) (e : Fin n → ℕ) : IsCompact (brieskornSet n e) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · apply IsClosed.inter (s₁ := {z | brieskornPoly n e z = 0}) (s₂ := {z | unitSphereEq n z = 1})
    · apply isClosed_eq _ continuous_const
      unfold brieskornPoly
      fun_prop
    · apply isClosed_eq _ continuous_const
      unfold unitSphereEq
      exact continuous_finsetSum _ (fun j _ => Complex.continuous_normSq.comp (continuous_apply j))
  · apply (Metric.isBounded_closedBall (x := (0 : Fin n → ℂ)) (r := 1)).subset
    intro z hz
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have h1 : Complex.normSq (z j) ≤ 1 := by
      rw [← hz.2]
      exact Finset.single_le_sum (f := fun i => Complex.normSq (z i)) (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
    rw [Complex.normSq_eq_norm_sq] at h1
    nlinarith [norm_nonneg (z j)]

end OMA_H_S

open OMA.S_mo_496060 in
theorem OMA.solution : type_of% @OMA.S_mo_496060.main := by
  refine ⟨fun n e z w _ => OMA_H_S.deriv_part n e z w, ?_, fun n e z w _ _ => OMA_H_S.crit n e z w, ?_, ?_⟩
  · intro n e z he hz
    refine ⟨?_, OMA_H_S.rank n e z he hz⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hg
    have := OMA_H_S.indep n e z he hz ((g 0 : ℂ) + g 1 * Complex.I) (g 2) (fun j => by
      have := congrFun hg j
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Pi.zero_apply, grad2, grad3] at this
      unfold grad1 at this ⊢
      linear_combination this)
    obtain ⟨h1, h2⟩ := this
    have ha : g 0 = 0 := by simpa using congrArg Complex.re h1
    have hb : g 1 = 0 := by simpa using congrArg Complex.im h1
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact h2
  · intro n e w
    refine ⟨OMA_H_S.cpt n e, fun hne => ?_⟩
    have hc : Continuous (heightFn n w) := (dHeight n w).continuous
    exact ⟨(OMA_H_S.cpt n e).exists_isMaxOn hne hc.continuousOn, (OMA_H_S.cpt n e).exists_isMinOn hne hc.continuousOn⟩
  · intro e0
    set a : ℂ := Complex.ofReal (Real.sqrt 2)⁻¹ with ha
    let z0 : Fin 5 → ℂ := ![a, Complex.I * a, 0, 0, 0]
    have hn : Complex.normSq a = 1/2 := by
      rw [ha, Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hz : z0 ∈ brieskornSet 5 e0 := by
      constructor
      · simp [brieskornPoly, Fin.sum_univ_five, z0, e0, mul_pow]
      · simp [unitSphereEq, Fin.sum_univ_five, z0, hn]
        norm_num
    have he : ∀ j, 1 ≤ e0 j := by
      intro j
      fin_cases j <;> simp [e0]
    refine ⟨z0, hz, ?_, ?_, ?_⟩
    · have := OMA_H_S.rank 5 e0 z0 he hz
      omega
    · refine ⟨Pi.single 2 1, fun h => ?_⟩
      obtain ⟨α, β, γ, h'⟩ := (OMA_H_S.crit 5 e0 z0 _).1 h
      have := congrFun h' 2
      simp [grad1, grad2, grad3, z0, e0] at this
    · refine ⟨grad3 5 z0, ?_, (OMA_H_S.crit 5 e0 z0 _).2 ⟨0, 0, 1, by simp⟩⟩
      intro h
      have := congrFun h 0
      simp [grad3, z0, ha] at this
