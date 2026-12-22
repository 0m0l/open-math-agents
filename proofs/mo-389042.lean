import OMAStatements.S_mo_389042
import Mathlib

namespace OMA.P389042

open Polynomial

theorem hom_aeval {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S) (x : R) (h : ℤ[X]) :
    ψ (aeval x h) = aeval (ψ x) h :=
  (Polynomial.aeval_algHom_apply ψ.toIntAlgHom x h).symm

theorem conj_root {p : ℕ} (hp : 0 < p) {w : ℂ} (hw : w ^ p = 1) :
    starRingEnd ℂ w = w ^ (p - 1) := by
  have hn : ‖w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hw hp.ne'
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hn
  have h1 : w * starRingEnd ℂ w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    simp
  have h2 : w * w ^ (p - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hp]
    exact hw
  exact mul_left_cancel₀ hw0 (h1.trans h2.symm)

theorem conj_aeval {p : ℕ} (hp : 0 < p) {w : ℂ} (hw : w ^ p = 1) (h : ℤ[X]) :
    starRingEnd ℂ (aeval w h) = aeval w (h.comp (X ^ (p - 1))) := by
  rw [hom_aeval, conj_root hp hw, aeval_comp]
  simp

theorem dvd_eval {p : ℕ} (hp : p.Prime) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (h : ℤ[X])
    (hh : aeval ζ h = 0) : (p : ℤ) ∣ h.eval 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hint : IsIntegral ℤ ζ := hζ.isIntegral hp.pos
  have h1 : minpoly ℤ ζ ∣ h := minpoly.isIntegrallyClosed_dvd hint hh
  rw [← Polynomial.cyclotomic_eq_minpoly hζ hp.pos] at h1
  have := Polynomial.eval_dvd (x := (1 : ℤ)) h1
  rwa [eval_one_cyclotomic_prime] at this

open IntermediateField in
theorem root_of_unity {p : ℕ} (hp : p.Prime) (hodd : Odd p) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (f g : ℤ[X]) (hfg : aeval ζ f * aeval ζ g = 1) :
    ∃ r : ℕ, aeval ζ (f * g.comp (X ^ (p - 1))) = ζ ^ r ∨
      aeval ζ (f * g.comp (X ^ (p - 1))) = -ζ ^ r := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set K : IntermediateField ℚ ℂ := ℚ⟮ζ⟯ with hK
  have hζint : IsIntegral ℚ ζ := (hζ.isIntegral hp.pos).tower_top
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hζint
  have : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := this }
  have : IsCyclotomicExtension {p} ℚ K := by
    change IsCyclotomicExtension {p} ℚ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζint.isAlgebraic]
    exact hζ.adjoin_isCyclotomicExtension ℚ
  let ζK : K := AdjoinSimple.gen ℚ ζ
  have hζKc : (ζK : ℂ) = ζ := rfl
  have hζK : IsPrimitiveRoot ζK p := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
  have hcoe : ∀ h : ℤ[X], ((aeval ζK h : K) : ℂ) = aeval ζ h := by
    intro h
    have := hom_aeval (algebraMap K ℂ) ζK h
    exact this
  set H := f * g.comp (X ^ (p - 1)) with hH
  let x : K := aeval ζK H
  have hxi : IsIntegral ℤ x := by
    have hmem : x ∈ Algebra.adjoin ℤ ({ζK} : Set K) := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨H, rfl⟩
    exact adjoin_le_integralClosure (hζK.isIntegral hp.pos) hmem
  have hfgK : aeval ζK f * aeval ζK g = 1 := by
    apply Subtype.val_injective
    have h1 := hcoe f
    have h2 := hcoe g
    simp only [IntermediateField.coe_mul, IntermediateField.coe_one]
    change ((aeval ζK f : K) : ℂ) * ((aeval ζK g : K) : ℂ) = 1
    rw [h1, h2, hfg]
  have hnorm : ∀ φ : K →+* ℂ, ‖φ x‖ = 1 := by
    intro φ
    have hw : (φ ζK) ^ p = 1 := by rw [← map_pow, hζK.pow_eq_one, map_one]
    have e1 : φ x = aeval (φ ζK) f * starRingEnd ℂ (aeval (φ ζK) g) := by
      rw [conj_aeval hp.pos hw]
      change φ (aeval ζK H) = _
      rw [hom_aeval, hH, map_mul]
    have e2 : aeval (φ ζK) f * aeval (φ ζK) g = 1 := by
      rw [← hom_aeval, ← hom_aeval, ← map_mul, hfgK, map_one]
    rw [e1, norm_mul, Complex.norm_conj, ← norm_mul, e2, norm_one]
  obtain ⟨n, hn, hxn⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one K ℂ hxi hnorm
  obtain ⟨r, -, hr⟩ := hζK.exists_pow_or_neg_mul_pow_of_isOfFinOrder hodd
    (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hxn⟩)
  refine ⟨r, ?_⟩
  rcases hr with hr | hr
  · left
    rw [← hcoe H]
    change ((x : K) : ℂ) = ζ ^ r
    rw [hr]
    rfl
  · right
    rw [← hcoe H]
    change ((x : K) : ℂ) = -ζ ^ r
    rw [hr]
    rfl

end OMA.P389042

open Polynomial OMA.P389042 in
theorem OMA.solution : type_of% @OMA.S_mo_389042.main := by
  intro p hp ζ hζ ε
  have hp0 := hp.pos
  have hζp : ζ ^ p = 1 := hζ.pow_eq_one
  have memf : ((ε : Algebra.adjoin ℤ ({ζ} : Set ℂ)) : ℂ) ∈ (aeval ζ : ℤ[X] →ₐ[ℤ] ℂ).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact (ε : Algebra.adjoin ℤ ({ζ} : Set ℂ)).2
  have memg : (((ε⁻¹ : (Algebra.adjoin ℤ ({ζ} : Set ℂ))ˣ) : Algebra.adjoin ℤ ({ζ} : Set ℂ)) : ℂ)
      ∈ (aeval ζ : ℤ[X] →ₐ[ℤ] ℂ).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact (((ε⁻¹ : (Algebra.adjoin ℤ ({ζ} : Set ℂ))ˣ) : Algebra.adjoin ℤ ({ζ} : Set ℂ))).2
  obtain ⟨f, hf0⟩ := memf
  obtain ⟨g, hg0⟩ := memg
  have hf : aeval ζ f = ((ε : Algebra.adjoin ℤ ({ζ} : Set ℂ)) : ℂ) := hf0
  have hg : aeval ζ g =
      (((ε⁻¹ : (Algebra.adjoin ℤ ({ζ} : Set ℂ))ˣ) : Algebra.adjoin ℤ ({ζ} : Set ℂ)) : ℂ) := hg0
  have hfg : aeval ζ f * aeval ζ g = 1 := by
    have := congrArg (fun z : Algebra.adjoin ℤ ({ζ} : Set ℂ) => (z : ℂ)) ε.mul_inv
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one] at this
    change aeval ζ f * aeval ζ g = 1
    rw [hf, hg]
    exact this
  set e : ℂ := ((ε : Algebra.adjoin ℤ ({ζ} : Set ℂ)) : ℂ) with he
  have hfe : aeval ζ f = e := hf
  have hce : starRingEnd ℂ e * starRingEnd ℂ (aeval ζ g) = 1 := by
    rw [← map_mul, ← hfe, hfg, map_one]
  rcases hp.eq_two_or_odd' with h2 | hodd
  · subst h2
    refine ⟨0, ?_⟩
    rw [← hfe, conj_aeval hp0 hζp]
    simp
  · obtain ⟨r, hr | hr⟩ := root_of_unity hp hodd hζ f g hfg
    · refine ⟨r, ?_⟩
      rw [zpow_natCast]
      rw [map_mul, ← conj_aeval hp0 hζp, hfe] at hr
      linear_combination (starRingEnd ℂ e) * hr - e * hce
    · exfalso
      have d1 : (p : ℤ) ∣ (f * g - 1).eval 1 := by
        apply dvd_eval hp hζ
        rw [map_sub, map_mul, hfg, map_one, sub_self]
      have d2 : (p : ℤ) ∣ (f * g.comp (X ^ (p - 1)) + X ^ r).eval 1 := by
        apply dvd_eval hp hζ
        rw [map_add, hr]
        simp
      simp only [eval_sub, eval_mul, eval_one, eval_add, eval_comp, eval_pow, eval_X,
        one_pow] at d1 d2
      have d3 : (p : ℤ) ∣ 2 := by
        have := dvd_sub d2 d1
        ring_nf at this
        exact this
      have := Int.le_of_dvd (by norm_num) d3
      have h3 : 3 ≤ p := by
        rcases hodd with ⟨k, hk⟩
        have := hp.two_le
        omega
      omega
