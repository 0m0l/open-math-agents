import OMAStatements.S_mo_437385
import Mathlib

open OMA.S_mo_437385

theorem OMA.solution : type_of% @OMA.S_mo_437385.main := by
  have hhartogs : ∀ (R : Type) [CommRing R] [IsDomain R] (p q : R) (a b : R) (m n : ℕ),
      Prime p → Prime q → ¬ Associated p q → a * q ^ n = b * p ^ m →
        ∃ r : R, a = p ^ m * r ∧ b = q ^ n * r := by
    intro R _ _ p q a b m n hp hq hna
    induction m generalizing a with
    | zero =>
      intro heq
      rw [pow_zero, mul_one] at heq
      exact ⟨a, by rw [pow_zero, one_mul], by rw [← heq, mul_comm]⟩
    | succ m ih =>
      intro heq
      have hdiv : p ∣ a * q ^ n := by
        refine ⟨b * p ^ m, ?_⟩
        rw [heq, pow_succ]; ring
      have hpa : p ∣ a := by
        rcases hp.dvd_or_dvd hdiv with h1 | h2
        · exact h1
        · have hpq : p ∣ q := hp.dvd_of_dvd_pow h2
          obtain ⟨c, hc⟩ := hpq
          rcases hq.irreducible.isUnit_or_isUnit hc with hu | hu
          · exact absurd hu hp.not_isUnit
          · exact absurd ⟨hu.unit, hc.symm⟩ hna
      obtain ⟨a', rfl⟩ := hpa
      have heq' : a' * q ^ n = b * p ^ m := by
        apply mul_left_cancel₀ hp.ne_zero
        calc p * (a' * q ^ n) = p * a' * q ^ n := by ring
          _ = b * p ^ (m + 1) := heq
          _ = p * (b * p ^ m) := by rw [pow_succ]; ring
      obtain ⟨r, ha', hb'⟩ := ih a' heq'
      exact ⟨r, by rw [ha', pow_succ]; ring, hb'⟩
  refine ⟨?_, fun R _ _ _ p q a b m n hp hq hna h => hhartogs R p q a b m n hp hq hna h, ?_⟩
  · intro K V _ _ _ _ ω L hωinj hlag
    dsimp only
    let ψ : V →ₗ[K] Module.Dual K L := L.subtype.dualMap.comp ω
    have hker : LinearMap.ker ψ = L := by
      ext v
      simp only [LinearMap.mem_ker]
      rw [← hlag v]
      constructor
      · intro h w
        exact congrArg (fun f : Module.Dual K L => f w) h
      · intro h
        apply LinearMap.ext; intro w
        exact h w
    have hωsurj : Function.Surjective ω :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp hωinj
    have hres_surj : Function.Surjective (L.subtype.dualMap : Module.Dual K V →ₗ[K] Module.Dual K L) := by
      intro f
      obtain ⟨W, hcomp⟩ := Submodule.exists_isCompl L
      let p : V →ₗ[K] L := L.projectionOnto W hcomp
      refine ⟨f.comp p, ?_⟩
      apply LinearMap.ext; intro w
      change f ((L.projectionOnto W hcomp) w.1) = f w
      rw [Submodule.projectionOnto_apply_left hcomp w]
    have hsurj : Function.Surjective ψ := hres_surj.comp hωsurj
    have hdim : Module.finrank K V = 2 * Module.finrank K L := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ψ
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker] at hrn
      omega
    exact ⟨hker, hsurj, hdim⟩
  · intro K _ a b m n heq
    have hX_prime : ∀ i : Fin 2, Prime (MvPolynomial.X i : MvPolynomial (Fin 2) K) := fun i => by
      have hne0 : (MvPolynomial.X i : MvPolynomial (Fin 2) K) ≠ 0 := MvPolynomial.X_ne_zero i
      have hnotu : ¬ IsUnit (MvPolynomial.X i : MvPolynomial (Fin 2) K) := by
        intro hu
        obtain ⟨u, hu'⟩ := hu
        have h1 : (MvPolynomial.eval (0 : Fin 2 → K) (MvPolynomial.X i)) *
            (MvPolynomial.eval (0 : Fin 2 → K) (u⁻¹ : (MvPolynomial (Fin 2) K)ˣ).1) = 1 := by
          rw [← map_mul, ← hu', Units.mul_inv, map_one]
        simp at h1
      refine ⟨hne0, hnotu, fun f g hfg => ?_⟩
      let evi : MvPolynomial (Fin 2) K →+* Polynomial K :=
        MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = i then 0 else Polynomial.X)
      have hzero_iff : ∀ h : MvPolynomial (Fin 2) K,
          (MvPolynomial.X i : MvPolynomial (Fin 2) K) ∣ h ↔ evi h = 0 := fun h => by
        constructor
        · rintro ⟨q, rfl⟩
          rw [map_mul]
          have : evi (MvPolynomial.X i) = 0 := by simp [evi]
          rw [this, zero_mul]
        · intro hev0
          have hdi_pos : ∀ d ∈ h.support, 1 ≤ d i := by
            intro d hd
            by_contra hlt
            have hdi0 : d i = 0 := by omega
            have hcoeff : (evi h).coeff (d (1 - i)) = h.coeff d := by
              conv_lhs => rw [MvPolynomial.as_sum h]
              rw [map_sum, Polynomial.finsetSum_coeff]
              have hterm : ∀ e : Fin 2 →₀ ℕ,
                  (evi (MvPolynomial.monomial e (MvPolynomial.coeff e h))).coeff (d (1 - i)) =
                  if e = d then MvPolynomial.coeff d h else 0 := by
                intro e
                have hevm : evi (MvPolynomial.monomial e (MvPolynomial.coeff e h)) =
                    if e i = 0 then Polynomial.C (MvPolynomial.coeff e h) * Polynomial.X ^ (e (1 - i))
                    else 0 := by
                  simp only [evi, MvPolynomial.eval₂Hom_monomial,
                    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
                  fin_cases i <;> by_cases h0 : e 0 = 0 <;> by_cases h1 : e 1 = 0 <;> simp [h0, h1]
                rw [hevm]
                by_cases h0 : e i = 0
                · rw [if_pos h0, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
                  by_cases he : e = d
                  · subst he; simp
                  · have hne : d (1 - i) ≠ e (1 - i) := by
                      intro heq
                      apply he; ext j
                      fin_cases i <;> fin_cases j <;> simp_all
                    rw [if_neg hne, if_neg he, mul_zero]
                · rw [if_neg h0, Polynomial.coeff_zero, if_neg (fun he => h0 (by rw [he]; exact hdi0))]
              simp_rw [hterm]
              rw [Finset.sum_ite_eq' h.support d, if_pos hd]
            rw [hev0, Polynomial.coeff_zero] at hcoeff
            exact MvPolynomial.mem_support_iff.mp hd hcoeff.symm
          refine ⟨∑ d ∈ h.support, MvPolynomial.monomial (d - Finsupp.single i 1) (MvPolynomial.coeff d h), ?_⟩
          conv_lhs => rw [MvPolynomial.as_sum h]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hge : Finsupp.single i 1 ≤ d := by
            intro j
            by_cases hji : j = i
            · subst hji; simpa using hdi_pos d hd
            · simp [hji]
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_tsub_cancel_of_le hge]
      have hfg' : evi f * evi g = 0 := by
        rw [← map_mul]; exact (hzero_iff (f * g)).mp hfg
      rcases mul_eq_zero.mp hfg' with hf | hg
      · exact Or.inl ((hzero_iff f).mpr hf)
      · exact Or.inr ((hzero_iff g).mpr hg)
    have hna : ¬ Associated (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) (MvPolynomial.X 1) := by
      rintro ⟨u, hu⟩
      have hev := congrArg (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then (0 : K) else 1)) hu
      simp at hev
    exact hhartogs (MvPolynomial (Fin 2) K) (MvPolynomial.X 0) (MvPolynomial.X 1) a b m n
      (hX_prime 0) (hX_prime 1) hna heq
