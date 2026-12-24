import OMAStatements.S_mo_496060
import Mathlib

namespace OMA.P_mo_496060

open OMA.S_mo_496060

private lemma star_realInnerC (n : ℕ) (u v : Fin n → ℂ) :
    (∑ j : Fin n, u j * v j).re = realInnerC n (fun j => star (u j)) v := by
  simp only [realInnerC, Complex.re_sum, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add, sub_eq_add_neg]

private lemma star_im_realInnerC (n : ℕ) (u v : Fin n → ℂ) :
    (∑ j : Fin n, u j * v j).im = -realInnerC n (fun j => star (Complex.I * u j)) v := by
  simp only [realInnerC, Complex.im_sum, Complex.mul_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, zero_add, neg_neg, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro j _; ring

private lemma realInnerC_symm (n : ℕ) (u v : Fin n → ℂ) :
    realInnerC n u v = realInnerC n v u := by
  simp only [realInnerC, mul_comm]

private lemma realInnerC_add_left (n : ℕ) (u1 u2 v : Fin n → ℂ) :
    realInnerC n (u1 + u2) v = realInnerC n u1 v + realInnerC n u2 v := by
  simp only [realInnerC, Pi.add_apply, Complex.add_re, Complex.add_im]
  simp_rw [add_mul, ← add_add_add_comm, Finset.sum_add_distrib]

private lemma realInnerC_smul_left (n : ℕ) (r : ℝ) (u v : Fin n → ℂ) :
    realInnerC n (r • u) v = r * realInnerC n u v := by
  simp only [realInnerC, Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; ring

private lemma realInnerC_nonneg (n : ℕ) (u : Fin n → ℂ) : 0 ≤ realInnerC n u u :=
  Finset.sum_nonneg fun j _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private lemma realInnerC_eq_zero_iff (n : ℕ) (u : Fin n → ℂ) :
    realInnerC n u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      add_nonneg (mul_self_nonneg (u j).re) (mul_self_nonneg (u j).im))).mp h
    funext j
    have hj := hall j (Finset.mem_univ j)
    apply Complex.ext
    · change (u j).re = 0; nlinarith [hj, mul_self_nonneg (u j).re, mul_self_nonneg (u j).im]
    · change (u j).im = 0; nlinarith [hj, mul_self_nonneg (u j).re, mul_self_nonneg (u j).im]
  · intro h; subst h; simp [realInnerC]

private lemma hasFDerivAt_all (n : ℕ) (e : Fin n → ℕ) (z w : Fin n → ℂ)
    (_he : ∀ j, 1 ≤ e j) :
    HasFDerivAt (fun x => (brieskornPoly n e x).re) (dReF n e z) z ∧
    HasFDerivAt (fun x => (brieskornPoly n e x).im) (dImF n e z) z ∧
    HasFDerivAt (unitSphereEq n) (dSphere n z) z ∧
    HasFDerivAt (heightFn n w) (dHeight n w) z := by
  have hpoly : HasFDerivAt (brieskornPoly n e)
      (∑ j : Fin n, (grad1 n e z j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j)) z := by
    unfold brieskornPoly
    have hterm : ∀ j : Fin n, HasFDerivAt (fun x : Fin n → ℂ => x j ^ e j)
        ((grad1 n e z j) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j)) z := by
      intro j
      have hpow : HasDerivAt (fun t : ℂ => t ^ e j) ((e j : ℂ) * z j ^ (e j - 1)) (z j) :=
        hasDerivAt_pow (e j) (z j)
      have hf : HasFDerivAt (fun t : ℂ => t ^ e j)
          (ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) ((e j : ℂ) * z j ^ (e j - 1))) (z j) := by
        refine (hpow.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro v
        simp [mul_comm]
      have hcomp := hf.comp z (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).hasFDerivAt
      refine hcomp.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v
      simp [grad1, mul_comm]
    exact HasFDerivAt.fun_sum fun j _ => hterm j
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcomp := Complex.reCLM.hasFDerivAt.comp z hpoly
    refine hcomp.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp [dReF, Complex.reCLM_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
  · have hcomp := Complex.imCLM.hasFDerivAt.comp z hpoly
    refine hcomp.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp [dImF, Complex.imCLM_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Complex.im_sum]
  · unfold unitSphereEq
    have hterm : ∀ j : Fin n, HasFDerivAt (fun x : Fin n → ℂ => Complex.normSq (x j))
        ((2 : ℝ) • ((z j).re • (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j)) +
          (z j).im • (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j)))) z := by
      intro j
      have hre : HasFDerivAt (fun x : Fin n → ℂ => (x j).re)
          (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j)) z :=
        Complex.reCLM.hasFDerivAt.comp z (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).hasFDerivAt
      have him : HasFDerivAt (fun x : Fin n → ℂ => (x j).im)
          (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j)) z :=
        Complex.imCLM.hasFDerivAt.comp z (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).hasFDerivAt
      have heq : (fun x : Fin n → ℂ => Complex.normSq (x j)) =
          (fun x : Fin n → ℂ => (x j).re * (x j).re + (x j).im * (x j).im) := by
        funext x; simp [Complex.normSq_apply]
      rw [heq]
      refine ((hre.mul hre).add (him.mul him)).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v
      simp [Complex.reCLM_apply, Complex.imCLM_apply]; ring
    refine (HasFDerivAt.fun_sum (fun j _ => hterm j)).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp [dSphere, realInnerC, Complex.reCLM_apply, Complex.imCLM_apply,
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  · exact (dHeight n w).hasFDerivAt

private lemma grad_lin_indep (n : ℕ) (e : Fin n → ℕ) (z : Fin n → ℂ)
    (he : ∀ j, 1 ≤ e j) (hz : z ∈ brieskornSet n e) :
    LinearIndependent ℝ ![grad1 n e z, grad2 n e z, grad3 n z] := by
  rw [Fintype.linearIndependent_iff]
  intro f hf
  have hcoord : ∀ j : Fin n,
      ((f 0 : ℂ) + (f 1 : ℂ) * Complex.I) * ((e j : ℂ) * z j ^ (e j - 1)) +
        (f 2 : ℂ) * star (z j) = 0 := by
    intro j
    have hj := congrFun hf j
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Complex.real_smul, grad1, grad2, grad3] at hj
    linear_combination hj
  set c : ℂ := (f 0 : ℂ) + (f 1 : ℂ) * Complex.I
  have hsum : c * brieskornPoly n e z +
      (f 2 : ℂ) * ((∑ j : Fin n, Complex.normSq (z j) / (e j : ℝ) : ℝ) : ℂ) = 0 := by
    have hterm : ∀ j : Fin n,
        c * z j ^ e j + (f 2 : ℂ) * ((Complex.normSq (z j) / (e j : ℝ) : ℝ) : ℂ) = 0 := by
      intro j
      have hene : (e j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := he j; omega)
      have hmul := congrArg (fun x : ℂ => x * (z j / (e j : ℂ))) (hcoord j)
      simp only [zero_mul, add_mul] at hmul
      have h1 : c * ((e j : ℂ) * z j ^ (e j - 1)) * (z j / (e j : ℂ)) = c * z j ^ e j := by
        have hpow : z j ^ (e j - 1) * z j = z j ^ e j := by
          rw [← pow_succ, Nat.sub_add_cancel (he j)]
        field_simp [hene]; rw [mul_assoc, hpow]
      have h2 : (f 2 : ℂ) * star (z j) * (z j / (e j : ℂ)) =
          (f 2 : ℂ) * ((Complex.normSq (z j) / (e j : ℝ) : ℝ) : ℂ) := by
        have hns : star (z j) * z j = (Complex.normSq (z j) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj]
        push_cast; rw [mul_assoc, ← mul_div_assoc, hns]
      rw [h1, h2] at hmul
      exact hmul
    have hs := Finset.sum_eq_zero (fun j (_ : j ∈ Finset.univ) => hterm j)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
    push_cast at hs ⊢
    exact hs
  rw [hz.1, mul_zero, zero_add] at hsum
  have hpos_wt : 0 < ∑ j : Fin n, Complex.normSq (z j) / (e j : ℝ) := by
    have hex : ∃ k : Fin n, z k ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : unitSphereEq n z = 0 := by simp [unitSphereEq, hall]
      have := hz.2; linarith
    obtain ⟨k, hk⟩ := hex
    have hterm_pos : 0 < Complex.normSq (z k) / (e k : ℝ) :=
      div_pos (Complex.normSq_pos.mpr hk) (Nat.cast_pos.mpr (he k))
    have hle := Finset.single_le_sum
      (f := fun j : Fin n => Complex.normSq (z j) / (e j : ℝ))
      (fun j _ => div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _))
      (Finset.mem_univ k)
    linarith
  have hf2 : f 2 = 0 := by
    have h0 := (mul_eq_zero.mp hsum).resolve_right (by exact_mod_cast ne_of_gt hpos_wt)
    exact_mod_cast h0
  have hex : ∃ k : Fin n, z k ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : unitSphereEq n z = 0 := by simp [unitSphereEq, hall]
    have := hz.2; linarith
  obtain ⟨k, hk⟩ := hex
  have hck := hcoord k
  rw [hf2, Complex.ofReal_zero, zero_mul, add_zero] at hck
  have hgk_ne : (e k : ℂ) * z k ^ (e k - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by have := he k; omega)) (pow_ne_zero _ hk)
  have hc0 : c = 0 := (mul_eq_zero.mp hck).resolve_right hgk_ne
  have hf0 : f 0 = 0 := by have := congrArg Complex.re hc0; simpa [c] using this
  have hf1 : f 1 = 0 := by have := congrArg Complex.im hc0; simpa [c] using this
  intro t; fin_cases t <;> assumption

private lemma star_lin_indep (n : ℕ) (e : Fin n → ℕ) (z : Fin n → ℂ)
    (he : ∀ j, 1 ≤ e j) (hz : z ∈ brieskornSet n e) :
    LinearIndependent ℝ
      ![fun j => star (grad1 n e z j), fun j => star (grad2 n e z j), fun j => star (grad3 n z j)] := by
  have hli := grad_lin_indep n e z he hz
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro f hf
  apply hli f
  funext j
  have hj := congrArg star (congrFun hf j)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Complex.real_smul,
    star_add, star_mul', star_star, star_zero, Complex.star_def,
    Complex.conj_ofReal] at hj ⊢
  simpa [mul_comm] using hj

private lemma finrank_tangent_and_crit (n : ℕ) (e : Fin n → ℕ) (z : Fin n → ℂ)
    (he : ∀ j, 1 ≤ e j) (hz : z ∈ brieskornSet n e) :
    Module.finrank ℝ (brieskornTangent n e z) + 3 = 2 * n ∧
    ∀ w : Fin n → ℂ, (∀ v ∈ brieskornTangent n e z, dHeight n w v = 0) ↔
      ∃ α β γ : ℝ, w = α • grad1 n e z + β • grad2 n e z + γ • grad3 n z := by
  let s1 : Fin n → ℂ := fun j => star (grad1 n e z j)
  let s2 : Fin n → ℂ := fun j => star (grad2 n e z j)
  let s3 : Fin n → ℂ := fun j => star (grad3 n z j)
  let B : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => realInnerC n u v
          map_add' := fun v1 v2 => by
            rw [realInnerC_symm n u (v1 + v2), realInnerC_add_left,
                realInnerC_symm n v1 u, realInnerC_symm n v2 u]
          map_smul' := fun r v => by
            simp only [RingHom.id_apply, smul_eq_mul]
            rw [realInnerC_symm n u (r • v), realInnerC_smul_left, realInnerC_symm n v u] }
      map_add' := fun u1 u2 => by apply LinearMap.ext; intro v; exact realInnerC_add_left n u1 u2 v
      map_smul' := fun r u => by apply LinearMap.ext; intro v; exact realInnerC_smul_left n r u v }
  have hB_inj : Function.Injective B := by
    intro u1 u2 h
    have h0 : B (u1 - u2) (u1 - u2) = 0 := by
      have hv : B u1 (u1 - u2) = B u2 (u1 - u2) := congrArg (fun l => l (u1 - u2)) h
      calc B (u1 - u2) (u1 - u2)
          = (B u1 - B u2) (u1 - u2) := congrArg (fun l => l (u1 - u2)) (map_sub B u1 u2)
        _ = B u1 (u1 - u2) - B u2 (u1 - u2) := rfl
        _ = 0 := by rw [hv, sub_self]
    exact sub_eq_zero.mp ((realInnerC_eq_zero_iff n (u1 - u2)).mp h0)
  have hfin_dom : Module.finrank ℝ (Fin n → ℂ) = 2 * n := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Complex.finrank_real_complex, smul_eq_mul, mul_comm]
  let φ : (Fin n → ℂ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v => ![B s1 v, B s2 v, B s3 v]
      map_add' := fun u v => by funext i; fin_cases i <;> simp [map_add]
      map_smul' := fun r u => by funext i; fin_cases i <;> simp [map_smul] }
  have hker_eq : LinearMap.ker φ = brieskornTangent n e z := by
    ext v
    simp only [LinearMap.mem_ker, brieskornTangent, Submodule.mem_inf,
      ContinuousLinearMap.coe_coe, dReF, dImF, dSphere, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.coe_mk', φ, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
      Pi.zero_apply, and_true]
    have h1 : (∑ j, grad1 n e z j * v j).re = realInnerC n s1 v := star_realInnerC n _ v
    have h2 : (∑ j, grad1 n e z j * v j).im = -realInnerC n s2 v := star_im_realInnerC n _ v
    have h3 : s3 = z := by funext j; simp [s3, grad3]
    change (realInnerC n s1 v = 0 ∧ realInnerC n s2 v = 0 ∧ realInnerC n s3 v = 0) ↔
      (((∑ j, grad1 n e z j * v j).re = 0 ∧ (∑ j, grad1 n e z j * v j).im = 0) ∧
       2 * realInnerC n z v = 0)
    rw [h1, h2, h3]
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, by linarith⟩, by linarith⟩,
           fun ⟨⟨a, b⟩, c⟩ => ⟨a, by linarith, by linarith⟩⟩
  have hli_s : LinearIndependent ℝ ![s1, s2, s3] := star_lin_indep n e z he hz
  have hsurj : Function.Surjective φ := by
    intro y
    let dual : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun t => ∑ i : Fin 3, y i * t i
        map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r a => by simp [Finset.mul_sum, mul_left_comm] }
    have hφ_surj_span : LinearMap.range φ = ⊤ := by
      by_contra hne
      have hne_top : LinearMap.range φ < ⊤ := lt_top_iff_ne_top.mpr hne
      have hfin_lt : Module.finrank ℝ (LinearMap.range φ) < 3 := by
        have := Submodule.finrank_lt_finrank_of_lt hne_top
        rwa [finrank_top, Module.finrank_fin_fun] at this
      have hker_gt : 0 < Module.finrank ℝ (LinearMap.ker (LinearMap.dualMap φ)) := by
        have := LinearMap.finrank_range_add_finrank_ker φ.dualMap
        have hdual_dim : Module.finrank ℝ (Module.Dual ℝ (Fin 3 → ℝ)) = 3 := by
          rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun]
        have hr : Module.finrank ℝ (LinearMap.range φ.dualMap) ≤ Module.finrank ℝ (LinearMap.range φ) := by
          have hfac : φ.dualMap = φ.rangeRestrict.dualMap.comp (Submodule.subtype (LinearMap.range φ)).dualMap := rfl
          rw [hfac]
          exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
            ((LinearMap.finrank_range_le φ.rangeRestrict.dualMap).trans_eq Subspace.dual_finrank_eq)
        omega
      have hex_ne : ∃ α : Module.Dual ℝ (Fin 3 → ℝ), α ≠ 0 ∧ α ∈ LinearMap.ker φ.dualMap := by
        by_contra hnone; push Not at hnone
        have : LinearMap.ker φ.dualMap = ⊥ :=
          eq_bot_iff.mpr fun α hα => by_contra fun hne => hnone α hne hα
        rw [this, finrank_bot] at hker_gt; omega
      obtain ⟨α, hα_ne, hα_ker⟩ := hex_ne
      let c : Fin 3 → ℝ := fun i => α (Pi.single i 1)
      have hc_ne : c ≠ 0 := by
        intro hc0; apply hα_ne; apply LinearMap.ext; intro t
        have ht : t = ∑ i : Fin 3, t i • Pi.single i (1 : ℝ) := by
          funext j; simp [Pi.single_apply]
        rw [ht, map_sum]; apply Finset.sum_eq_zero; intro i _
        rw [map_smul, show α (Pi.single i 1) = c i from rfl, hc0, Pi.zero_apply, smul_zero]
      have hcomb : B (c 0 • s1 + c 1 • s2 + c 2 • s3) = 0 := by
        apply LinearMap.ext; intro v
        have hv : α (φ v) = 0 := by
          have := congrArg (fun l => l v) hα_ker
          simpa [LinearMap.dualMap_apply] using this
        have hfv : φ v = ∑ i : Fin 3, φ v i • Pi.single i (1 : ℝ) := by
          funext j; simp [Pi.single_apply]
        rw [hfv, map_sum, Fin.sum_univ_three] at hv
        simp only [map_smul, smul_eq_mul, φ, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons] at hv
        change B (c 0 • s1 + c 1 • s2 + c 2 • s3) v = 0
        rw [map_add, map_add, map_smul, map_smul, map_smul]
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        have hαc : ∀ i : Fin 3, α (Pi.single i 1) = c i := fun _ => rfl
        simp only [hαc] at hv
        linarith
      have hs0 : ∑ i : Fin 3, c i • ![s1, s2, s3] i = 0 := by
        rw [Fin.sum_univ_three]
        exact hB_inj (hcomb.trans (map_zero B).symm)
      have hall0 := Fintype.linearIndependent_iff.mp hli_s c hs0
      exact hc_ne (funext hall0)
    exact (LinearMap.range_eq_top.mp hφ_surj_span) y
  have hdim : Module.finrank ℝ (brieskornTangent n e z) + 3 = 2 * n := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, hker_eq, hfin_dom] at h
    linarith
  refine ⟨hdim, fun w => ?_⟩
  let W : Submodule ℝ (Fin n → ℂ) := Submodule.span ℝ (Set.range ![s1, s2, s3])
  have hW_dim : Module.finrank ℝ W = 3 := by
    rw [finrank_span_eq_card hli_s, Fintype.card_fin]
  constructor
  · intro hw
    let ann : Submodule ℝ (Fin n → ℂ) :=
      { carrier := {u | ∀ v ∈ brieskornTangent n e z, B u v = 0}
        add_mem' := fun {a b} ha hb v hv => by rw [map_add, LinearMap.add_apply, ha v hv, hb v hv, add_zero]
        zero_mem' := fun v _ => by simp
        smul_mem' := fun r {a} ha v hv => by rw [map_smul, LinearMap.smul_apply, ha v hv, smul_zero] }
    have hW_le_ann : W ≤ ann := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩ v hv
      rw [← hker_eq] at hv
      have := congrFun hv i
      fin_cases i <;> simpa [φ] using this
    let res : ann →ₗ[ℝ] Module.Dual ℝ (Fin n → ℂ) := B.comp ann.subtype
    have hann_dim : Module.finrank ℝ ann ≤ 3 := by
      let evT : (Fin n → ℂ) →ₗ[ℝ] Module.Dual ℝ (brieskornTangent n e z) :=
        (Submodule.subtype (brieskornTangent n e z)).dualMap.comp B
      have hev_ker : LinearMap.ker evT = ann := by
        ext u
        simp only [LinearMap.mem_ker, evT, LinearMap.comp_apply, LinearMap.dualMap_apply,
          Submodule.subtype_apply, LinearMap.ext_iff, LinearMap.zero_apply, Subtype.forall, ann]
        rfl
      have h1 := LinearMap.finrank_range_add_finrank_ker evT
      rw [hev_ker, hfin_dom] at h1
      have hsurj_ev : Function.Surjective evT := by
        intro ψ
        have hcomp : B.comp (LinearMap.id) = B := rfl
        have hB_surj : Function.Surjective B :=
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
            Subspace.dual_finrank_eq.symm).mp hB_inj
        obtain ⟨ψ_ext, hψ_ext⟩ := (Submodule.subtype (brieskornTangent n e z)).exists_leftInverse_of_injective
          (by simp [LinearMap.ker_eq_bot])
        -- extend ψ to all of Fin n → ℂ using linear map extension
        obtain ⟨u, hu⟩ := hB_surj (ψ.comp ψ_ext)
        refine ⟨u, ?_⟩
        ext ⟨v, hv⟩
        change B u v = ψ ⟨v, hv⟩
        rw [hu]
        have := congrArg (fun l => l ⟨v, hv⟩) hψ_ext
        exact congrArg ψ this
      rw [LinearMap.range_eq_top.mpr hsurj_ev, finrank_top, Subspace.dual_finrank_eq] at h1
      omega
    have hW_eq_ann : W = ann :=
      Submodule.eq_of_le_of_finrank_le hW_le_ann (by omega)
    have hstar_w_mem : (fun j => star (w j)) ∈ ann := by
      intro v hv
      change realInnerC n (fun j => star (w j)) v = 0
      rw [← star_realInnerC n w v]
      have h0 := hw v hv
      simpa [dHeight, heightFn, mul_comm] using h0
    rw [← hW_eq_ann] at hstar_w_mem
    have hrange : Set.range ![s1, s2, s3] = {s1, s2, s3} := by
      ext x
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    rw [show W = Submodule.span ℝ {s1, s2, s3} by dsimp [W]; rw [hrange]] at hstar_w_mem
    rw [Submodule.mem_span_insert] at hstar_w_mem
    obtain ⟨α, u1, hu1, heq1⟩ := hstar_w_mem
    rw [Submodule.mem_span_pair] at hu1
    obtain ⟨β, γ, heq2⟩ := hu1
    refine ⟨α, β, γ, ?_⟩
    funext j
    have hj := congrArg star (congrFun (heq1.trans (by rw [← heq2])) j)
    simp only [s1, s2, s3, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
      star_add, star_mul', star_star, Complex.star_def, Complex.conj_ofReal] at hj ⊢
    simp only [Complex.conj_conj] at hj
    exact hj.trans (by ring)
  · rintro ⟨α, β, γ, rfl⟩ v hv
    simp only [brieskornTangent, Submodule.mem_inf, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, dReF, dImF, dSphere, dHeight, heightFn,
      LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_mk'] at hv ⊢
    rw [show (∑ j : Fin n, v j * (α • grad1 n e z + β • grad2 n e z + γ • grad3 n z) j).re =
          (∑ j : Fin n, (α • grad1 n e z + β • grad2 n e z + γ • grad3 n z) j * v j).re by
        congr 1; apply Finset.sum_congr rfl; intro j _; ring]
    rw [star_realInnerC]
    have hstar : (fun j => star ((α • grad1 n e z + β • grad2 n e z + γ • grad3 n z) j)) =
        α • s1 + β • s2 + γ • s3 := by
      funext j
      simp [s1, s2, s3, Complex.real_smul, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [hstar, realInnerC_add_left, realInnerC_add_left,
        realInnerC_smul_left, realInnerC_smul_left, realInnerC_smul_left]
    have h1 : realInnerC n s1 v = 0 := by rw [← star_realInnerC]; exact hv.1.1
    have h2 : realInnerC n s2 v = 0 := by
      have hi := star_im_realInnerC n (grad1 n e z) v
      have hs2 : s2 = fun j => star (Complex.I * grad1 n e z j) := rfl
      rw [hs2]; linarith [hv.1.2]
    have h3 : realInnerC n s3 v = 0 := by
      have hs3 : s3 = z := by funext j; simp [s3, grad3]
      rw [hs3]; linarith [hv.2]
    rw [h1, h2, h3]; ring

end OMA.P_mo_496060

open OMA.P_mo_496060 OMA.S_mo_496060 in
theorem OMA.solution : type_of% @OMA.S_mo_496060.main := by
  refine ⟨hasFDerivAt_all, ?_, ?_, ?_, ?_⟩
  · intro n e z he hz
    exact ⟨grad_lin_indep n e z he hz, (finrank_tangent_and_crit n e z he hz).1⟩
  · intro n e z w he hz
    exact (finrank_tangent_and_crit n e z he hz).2 w
  · intro n e w
    have hcontF : Continuous (brieskornPoly n e) :=
      continuous_finsetSum Finset.univ fun j _ => (continuous_apply j).pow (e j)
    have hcontS : Continuous (unitSphereEq n) :=
      continuous_finsetSum Finset.univ fun j _ => Complex.continuous_normSq.comp (continuous_apply j)
    have hclosed : IsClosed (brieskornSet n e) :=
      (isClosed_eq hcontF continuous_const).inter (isClosed_eq hcontS continuous_const)
    have hbdd : Bornology.IsBounded (brieskornSet n e) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨1, fun z hz => ?_⟩
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro j
      have hle : Complex.normSq (z j) ≤ 1 := by
        have hsum := Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (z k)) (Finset.mem_univ j)
        have hz2 : ∑ k : Fin n, Complex.normSq (z k) = 1 := hz.2
        linarith
      have hsq : Complex.normSq (z j) = ‖z j‖ ^ 2 := (Complex.sq_norm (z j)).symm
      nlinarith [hle, hsq, norm_nonneg (z j)]
    have hcomp : IsCompact (brieskornSet n e) :=
      Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbdd⟩
    have hcontH : Continuous (heightFn n w) := (dHeight n w).continuous
    refine ⟨hcomp, fun hne => ⟨hcomp.exists_isMaxOn hne hcontH.continuousOn,
      hcomp.exists_isMinOn hne hcontH.continuousOn⟩⟩
  · let e0 : Fin 5 → ℕ := ![2, 2, 2, 3, 5]
    have he0 : ∀ j : Fin 5, 1 ≤ e0 j := by intro j; fin_cases j <;> decide
    let z0 : Fin 5 → ℂ := ![((Real.sqrt 2)⁻¹ : ℝ), Complex.I * ((Real.sqrt 2)⁻¹ : ℝ), 0, 0, 0]
    have hsq2 : (Real.sqrt 2)⁻¹ ^ 2 = (1 : ℝ) / 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hz0 : z0 ∈ brieskornSet 5 e0 := by
      constructor
      · simp [brieskornPoly, Fin.sum_univ_five, e0, z0, mul_pow, Complex.I_sq]
      · simp only [unitSphereEq, Fin.sum_univ_five, z0, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Complex.normSq_ofReal,
          Complex.normSq_mul, Complex.normSq_I, Complex.normSq_zero, one_mul, add_zero]
        nlinarith [hsq2]
    have hres := finrank_tangent_and_crit 5 e0 z0 he0 hz0
    refine ⟨z0, hz0, by change Module.finrank ℝ (brieskornTangent 5 e0 z0) = 7; have h := hres.1; omega, ?_, ?_⟩
    · refine ⟨![1, 0, 1, 0, 0], ?_⟩
      rw [hres.2]
      rintro ⟨α, β, γ, h⟩
      have h2 := congrFun h 2
      simp [grad1, grad2, grad3, e0, z0] at h2
    · refine ⟨grad3 5 z0, ?_, ?_⟩
      · intro h0
        have := congrFun h0 0
        have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
        simp [grad3, z0] at this
      · rw [hres.2]
        exact ⟨0, 0, 1, by simp⟩
