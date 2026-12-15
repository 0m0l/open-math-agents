import OMAStatements.S_mo_420634
import Mathlib

theorem hom420634 {d : ℕ} {f : MvPolynomial (Fin 4) ℂ} (hf : f.IsHomogeneous d)
    (c : ℂ) (v : Fin 4 → ℂ) :
    MvPolynomial.eval (c • v) f = c ^ d * MvPolynomial.eval v f := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hdeg : m.degree = d := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp hm) (hf.coeff_eq_zero h)
  have hs : ∑ i ∈ m.support, m i = d := hdeg
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hs]
  ring

theorem lin420634 {f : MvPolynomial (Fin 4) ℂ} (hf : f.IsHomogeneous 1) :
    ∃ c : Fin 4 → ℂ, ∀ v : Fin 4 → ℂ, MvPolynomial.eval v f = ∑ i, c i * v i := by
  have hmem : f ∈ MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 f).mpr hf
  rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c, fun v => ?_⟩
  rw [← hc]
  simp [MvPolynomial.eval_X]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420634.main) := by
  rintro ⟨d, f, hd, hf, h1, h2, h3, hsm⟩
  simp only [OMA.S_mo_420634.value] at h1 h2 h3
  set a := MvPolynomial.eval ![1, 0, 0, 0] f with ha
  have ha0 : a ≠ 0 := by
    have := h2 1 0 0 one_ne_zero
    simpa using this
  -- step R: r(u) = f(1,0,uz,ut) is constant
  have hR : ∀ z t u : ℂ, MvPolynomial.eval ![1, 0, u * z, u * t] f = a := by
    intro z t
    let g : Fin 4 → Polynomial ℂ := ![1, 0, Polynomial.C z * Polynomial.X, Polynomial.C t * Polynomial.X]
    let rp : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C g f
    have hev : ∀ u : ℂ, rp.eval u = MvPolynomial.eval ![1, 0, u * z, u * t] f := by
      intro u
      simp only [rp, MvPolynomial.polynomial_eval_eval₂]
      have e1 : (Polynomial.evalRingHom u).comp Polynomial.C = RingHom.id ℂ := by
        ext; simp
      rw [e1]
      congr 1
      funext i
      fin_cases i <;> simp [g] <;> ring
    have hnr : ∀ u : ℂ, rp.eval u ≠ 0 := by
      intro u
      rw [hev]
      by_cases hu : u = 0
      · subst hu; simpa [ha] using ha0
      · have e : (![1, 0, u * z, u * t] : Fin 4 → ℂ) = u • ![u⁻¹, 0, z, t] := by
          funext i
          fin_cases i <;> simp [hu]
        rw [e, hom420634 hf]
        exact mul_ne_zero (pow_ne_zero _ hu) (h2 u⁻¹ z t (inv_ne_zero hu))
    have hdeg : rp.degree ≤ 0 := by
      by_contra hlt
      push Not at hlt
      obtain ⟨u, hu⟩ := Complex.exists_root hlt
      exact hnr u hu
    intro u
    have h0 := hev 0
    have hu := hev u
    rw [Polynomial.eq_C_of_degree_le_zero hdeg, Polynomial.eval_C] at h0 hu
    rw [← hu, h0, ha]
    simp
  -- step G: f(x,0,z,t) = a x^d for x ≠ 0
  have hG : ∀ x z t : ℂ, x ≠ 0 → MvPolynomial.eval ![x, 0, z, t] f = a * x ^ d := by
    intro x z t hx
    have e : (![x, 0, z, t] : Fin 4 → ℂ) = x • ![1, 0, x⁻¹ * z, x⁻¹ * t] := by
      funext i
      fin_cases i <;> simp [hx]
    rw [e, hom420634 hf, hR]
    ring
  -- step Z: also at x = 0
  have hZ : ∀ x z t : ℂ, MvPolynomial.eval ![x, 0, z, t] f = a * x ^ d := by
    intro x z t
    have hc1 : Continuous (fun x : ℂ => MvPolynomial.eval ![x, 0, z, t] f) := by
      apply (MvPolynomial.continuous_eval f).comp
      refine continuous_pi fun i => ?_
      fin_cases i <;> simp <;> fun_prop
    have hc2 : Continuous (fun x : ℂ => a * x ^ d) := by fun_prop
    have := hc1.ext_on (dense_compl_singleton (0 : ℂ)) hc2 (fun x hx => hG x z t hx)
    exact congrFun this x
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  · -- d = 1: f is linear
    have hd1' : d = 1 := by omega
    subst hd1'
    obtain ⟨c, hc⟩ := lin420634 hf
    obtain ⟨y, z, t, hne⟩ := h3
    have c1 : c 1 = 0 := by
      have := h1 1 0
      rw [hc] at this
      simpa [Fin.sum_univ_four] using this
    have c2 : c 2 = 0 := by
      have := hZ 0 1 0
      rw [hc] at this
      simpa [Fin.sum_univ_four] using this
    have c3 : c 3 = 0 := by
      have := h1 0 1
      rw [hc] at this
      simpa [Fin.sum_univ_four] using this
    apply hne
    rw [hc]
    simp [Fin.sum_univ_four, c1, c2, c3]
  · -- d ≥ 2: singular at (0,0,0,1)
    have hp0 : (![0, 0, 0, 1] : Fin 4 → ℂ) ≠ 0 := by
      intro h
      have := congrFun h 3
      simp at this
    have hpz : MvPolynomial.eval ![0, 0, 0, 1] f = 0 := h1 0 1
    obtain ⟨i, hi⟩ := hsm ![0, 0, 0, 1] hp0 hpz
    apply hi
    fin_cases i
    · have e : (fun s : ℂ => MvPolynomial.eval (![0, 0, 0, 1] + s • Pi.single 0 1) f) =
          fun s => a * s ^ d := by
        funext s
        have : (![0, 0, 0, 1] + s • Pi.single 0 1 : Fin 4 → ℂ) = ![s, 0, 0, 1] := by
          funext j
          fin_cases j <;> simp
        rw [this, hZ]
      simp only [Fin.zero_eta] at e ⊢
      rw [e]
      simp
      right
      omega
    · have e : (fun s : ℂ => MvPolynomial.eval (![0, 0, 0, 1] + s • Pi.single 1 1) f) =
          fun _ => 0 := by
        funext s
        have : (![0, 0, 0, 1] + s • Pi.single 1 1 : Fin 4 → ℂ) = ![0, s, 0, 1] := by
          funext j
          fin_cases j <;> simp
        rw [this, h1]
      simp only [Fin.mk_one] at e ⊢
      rw [e]
      simp
    · have e : (fun s : ℂ => MvPolynomial.eval (![0, 0, 0, 1] + s • Pi.single 2 1) f) =
          fun _ => 0 := by
        funext s
        have : (![0, 0, 0, 1] + s • Pi.single 2 1 : Fin 4 → ℂ) = ![0, 0, s, 1] := by
          funext j
          fin_cases j <;> simp
        rw [this, hZ]
        simp
        omega
      simp only [Fin.reduceFinMk] at e ⊢
      rw [e]
      simp
    · have e : (fun s : ℂ => MvPolynomial.eval (![0, 0, 0, 1] + s • Pi.single 3 1) f) =
          fun _ => 0 := by
        funext s
        have : (![0, 0, 0, 1] + s • Pi.single 3 1 : Fin 4 → ℂ) = ![0, 0, 0, 1 + s] := by
          funext j
          fin_cases j <;> simp [add_comm]
        rw [this, h1]
      simp only [Fin.reduceFinMk] at e ⊢
      rw [e]
      simp
