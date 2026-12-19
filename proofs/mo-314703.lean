import OMAStatements.S_mo_314703

-- Crux. For every prime p > 5 there are a number field K, a maximal abelian
-- intermediate field F of K over ℚ, and a nonzero primitive generator α of K
-- over ℚ, such that [K:F] = p and the primitive discriminant norm of the
-- minimal polynomial of α over F is p^[F:ℚ].

open NumberField Polynomial IntermediateField
open scoped nonZeroDivisors
open OMA.S_mo_314703

private theorem integral_quadratic {L : Type*} [Field L] [CharZero L] {x : L}
    (hx : x ^ 2 = x + 1) : IsIntegral ℤ x := by
  refine ⟨X ^ 2 - X - 1, ?_, ?_⟩
  · monicity <;> norm_num
  · simp [hx]

private theorem real_radical_not_abelian (L : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ L] (hL : IsAbelian L) {p : ℕ} (hp : Odd p) (hp1 : 1 < p)
    {r : ℝ} (hr : 1 < r) (he : (r ^ p) ^ 2 = r ^ p + 1) (hm : (r : ℂ) ∈ L) :
    False := by
  letI : IsGalois ℚ L := hL.1
  let x : L := ⟨r, hm⟩
  have hxq : (x ^ p) ^ 2 = x ^ p + 1 := by
    apply Subtype.ext
    change (((r : ℂ) ^ p) ^ 2 = (r : ℂ) ^ p + 1)
    exact_mod_cast he
  have hx0 : x ≠ 0 := by
    intro hh
    have hhh := congrArg (fun a : L => (a : ℂ)) hh
    simp [x, show r ≠ 0 by linarith] at hhh
  have hxp0 : x ^ p ≠ 0 := pow_ne_zero _ hx0
  have hxi : IsIntegral ℤ x := .of_pow (by omega) (integral_quadratic hxq)
  have hxinv : (x ^ p)⁻¹ = x ^ p - 1 := by
    apply mul_right_cancel₀ hxp0
    rw [inv_mul_cancel₀ hxp0]
    linear_combination -hxq
  have hxii : IsIntegral ℤ x⁻¹ := by
    apply IsIntegral.of_pow (n := p) (by omega)
    rw [inv_pow, hxinv]
    exact (hxi.pow p).sub isIntegral_one
  let c : L ≃ₐ[ℚ] L := (Complex.conjAe.restrictScalars ℚ).restrictNormal L
  have hc (a : L) : ((c a : L) : ℂ) = star (a : ℂ) := by
    exact AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) L a
  have hcx : c x = x := by
    apply Subtype.ext
    rw [hc]
    exact Complex.conj_ofReal _
  have hfix : x - x⁻¹ ∈ (⊥ : IntermediateField ℚ L) := by
    apply (IsGalois.mem_bot_iff_fixed _).2
    intro σ
    have hcs : c (σ x) = σ x := by
      have hh := congrArg (fun f : L ≃ₐ[ℚ] L => f x) (hL.2 c σ)
      simpa [hcx] using hh
    have him : ((σ x : L) : ℂ).im = 0 := by
      apply Complex.conj_eq_iff_im.mp
      change star ((σ x : L) : ℂ) = (σ x : L)
      rw [← hc, hcs]
    have hreal : (((σ x : L) : ℂ).re : ℂ) = (σ x : L) := by
      apply Complex.ext <;> simp [him]
    have hqσ : ((σ x) ^ p) ^ 2 = (σ x) ^ p + 1 := by
      simpa only [map_pow, map_add, map_one] using congrArg σ hxq
    have hmul : ((σ x) ^ p - x ^ p) * ((σ x) ^ p + (x ^ p)⁻¹) = 0 := by
      rw [hxinv]
      linear_combination hqσ - hxq
    have hsame : σ x = x ∨ σ x = -x⁻¹ := by
      rcases mul_eq_zero.mp hmul with h₁ | h₂
      · left
        apply Subtype.ext
        apply Complex.ext
        · apply hp.pow_injective
          have hh : ((σ x : L) : ℂ) ^ p = (r : ℂ) ^ p := by
            exact congrArg (fun a : L => (a : ℂ)) (sub_eq_zero.mp h₁)
          rw [← hreal] at hh
          exact_mod_cast hh
        · simpa [x] using him
      · right
        have h₂' : (σ x) ^ p = (-x⁻¹) ^ p := by
          rw [hp.neg_pow, inv_pow]
          exact eq_neg_of_add_eq_zero_left h₂
        apply Subtype.ext
        apply Complex.ext
        · apply hp.pow_injective
          have hh : ((σ x : L) : ℂ) ^ p = ((-r⁻¹ : ℝ) : ℂ) ^ p := by
            simpa [x] using congrArg (fun a : L => (a : ℂ)) h₂'
          rw [← hreal] at hh
          have hcast : ((-x⁻¹ : L) : ℂ) = ((-r⁻¹ : ℝ) : ℂ) := by simp [x]
          rw [hcast, Complex.ofReal_re]
          exact_mod_cast hh
        · simpa [x] using him
    rw [map_sub, map_inv₀]
    rcases hsame with hsame | hsame
    · rw [hsame]
    · rw [hsame, inv_neg, inv_inv]
      ring
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hfix
  have hqi : IsIntegral ℤ q := by
    apply (isIntegral_algebraMap_iff (algebraMap ℚ L).injective).mp
    rw [hq]
    exact hxi.sub hxii
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hqi
  have hz' : (z : ℝ) = r - r⁻¹ := by
    have hh := congrArg (fun a : L => (a : ℂ)) hq
    rw [← hz] at hh
    change (z : ℂ) = (r : ℂ) - (r : ℂ)⁻¹ at hh
    exact_mod_cast hh
  have hr0 : 0 < r := by linarith
  have hrp : r < r ^ p := by
    simpa using pow_lt_pow_right₀ hr hp1
  have hi : (r ^ p)⁻¹ = r ^ p - 1 := by
    have hn := pow_ne_zero p hr0.ne'
    apply mul_right_cancel₀ hn
    rw [inv_mul_cancel₀ hn]
    linear_combination -he
  have hl : (0 : ℝ) < z := by
    rw [hz']
    have := inv_lt_one_of_one_lt₀ hr
    linarith
  have hu : (z : ℝ) < 1 := by
    rw [hz']
    have := inv_anti₀ hr0 hrp.le
    linarith
  exact (by omega : ¬ (0 < z ∧ z < 1)) ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

private theorem scale_of_root {R : Type*} [CommRing R] [IsDomain R]
    (p : ℕ) (hp : p.Prime) {z : R} (hz : IsPrimitiveRoot z (p ^ 2)) :
    Associated (((1 - z) ^ (p - 1)) ^ p) (p : R) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hprod : (∏ w ∈ primitiveRoots (p ^ 2) R, (1 - w)) = (p : R) := by
    have h := congrArg (eval (1 : R)) (cyclotomic_eq_prod_X_sub_primitiveRoots hz)
    rw [show (2 : ℕ) = 1 + 1 by decide, eval_one_cyclotomic_prime_pow] at h
    simpa [eval_prod] using h.symm
  have hab (w : R) (hw : w ∈ primitiveRoots (p ^ 2) R) :
      Associated (1 - z) (1 - w) := by
    have hwp : IsPrimitiveRoot w (p ^ 2) := (mem_primitiveRoots (pow_pos hp.pos _)).mp hw
    obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one hwp.pow_eq_one
    obtain ⟨j, -, hj⟩ := hwp.eq_pow_of_pow_eq_one hz.pow_eq_one
    apply associated_of_dvd_dvd
    · rw [← hi]
      simpa using sub_dvd_pow_sub_pow 1 z i
    · rw [← hj]
      simpa using sub_dvd_pow_sub_pow 1 w j
  rw [← hprod, ← pow_mul]
  have hcard : (primitiveRoots (p ^ 2) R).card = (p - 1) * p := by
    rw [hz.card_primitiveRoots, Nat.totient_prime_pow hp (by decide)]
    simp [Nat.mul_comm]
  rw [← hcard, ← Finset.prod_const]
  exact Associated.prod _ _ _ hab

private theorem unit_mod_prime {R : Type*} [CommRing R] (p : ℕ)
    (hp : p.Prime) (hp5 : 5 < p) (w e : R) (hw : w ^ 5 = 1)
    (he : e ^ 2 = e + 1)
    (hform : e = 1 + w + w ^ 4 ∨ e = 1 - (1 + w + w ^ 4)) :
    (p : R) ∣ e ^ (p ^ 4 - 1) - 1 := by
  let I : Ideal R := Ideal.span {(p : R)}
  let q := Ideal.Quotient.mk I
  have hpq : (p : R ⧸ I) = 0 := by
    rw [← map_natCast q, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  rcases subsingleton_or_nontrivial (R ⧸ I) with hsub | hnon
  · exact Subsingleton.elim _ _
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Fact p.Prime := ⟨hp⟩
  letI : CharP (R ⧸ I) p := by
    rw [← CharP.ringChar_of_prime_eq_zero hp hpq]
    exact ringChar.charP _
  let f := iterateFrobenius (R ⧸ I) p 4
  have hpmod0 : p % 5 ≠ 0 := by
    intro hz
    have h := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz : 5 ∣ p)
    omega
  have hpmod : p ^ 4 % 5 = 1 := by
    rw [Nat.pow_mod]
    have hh := Nat.mod_lt p (by decide : 0 < 5)
    interval_cases (p % 5) <;> norm_num at *
  have hh : f (q w) = q w := by
    change (q w) ^ (p ^ 4) = q w
    have hqw : (q w) ^ 5 = 1 := by simpa using congrArg q hw
    conv_lhs => rw [← Nat.mod_add_div (p ^ 4) 5, hpmod]
    rw [pow_add, pow_mul, hqw, one_pow, pow_one, mul_one]
  have hfe : f (q e) = q e := by
    rcases hform with h | h <;> simp [h, hh, map_add, map_sub, map_pow]
  have hqe : (q e) ^ 2 = q e + 1 := by simpa using congrArg q he
  have hunit : IsUnit (q e) := by
    apply IsUnit.of_mul_eq_one (q e - 1)
    linear_combination hqe
  change q (e ^ (p ^ 4 - 1) - 1) = 0
  rw [map_sub, map_pow, map_one, sub_eq_zero]
  apply hunit.mul_right_inj.mp
  rw [mul_comm (q e), ← pow_succ, show p ^ 4 - 1 + 1 = p ^ 4 by have := pow_pos hp.pos 4; omega,
    mul_one]
  exact hfe

private theorem shift_binomial_data {F : Type*} [Field F] (p : ℕ) (hp : 0 < p) (a b : F) :
    ((X + C b) ^ p - C a).Monic ∧ ((X + C b) ^ p - C a).natDegree = p := by
  have hg : (X + C b).Monic := monic_X_add_C b
  have hd : ((X + C b) ^ p).natDegree = p := by simp
  have hlt : (C a).degree < ((X + C b) ^ p).degree := by
    apply lt_of_le_of_lt degree_C_le
    rw [← Nat.cast_zero, degree_eq_natDegree (hg.pow p).ne_zero, hd]
    exact_mod_cast hp
  exact ⟨(hg.pow p).sub_of_left hlt, by rw [natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hlt), hd]⟩

private theorem shift_binomial_discr_formula {F : Type*} [Field F] [CharZero F]
    (p : ℕ) (hp : 0 < p) (a b : F) :
    ((X + C b) ^ p - C a).discr =
      (-1) ^ (p * (p - 1) / 2) * (p : F) ^ p *
        ((-1) ^ p * (-a)) ^ (p - 1) := by
  let f : F[X] := (X + C b) ^ p - C a
  obtain ⟨hm, hd⟩ := shift_binomial_data p hp a b
  change f.Monic at hm
  change f.natDegree = p at hd
  let L := AlgebraicClosure F
  let φ : F →+* L := algebraMap F L
  let g := f.map φ
  have hgm : g.Monic := hm.map φ
  have hgd : g.natDegree = p := by simp [g, hd]
  have hgs : g.Splits := IsAlgClosed.splits g
  have hc : g.roots.card = p := hgs.natDegree_eq_card_roots.symm.trans hgd
  have hderiv (y : L) : eval y g.derivative = (p : L) * (y + φ b) ^ (p - 1) := by
    simp only [g, f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, map_X, map_C,
      derivative_sub, derivative_C, sub_zero]
    rw [derivative_pow]
    simp [nsmul_eq_mul, mul_comm]
  have hprod : (g.roots.map (fun y => y + φ b)).prod = (-1 : L) ^ p * (-φ a) := by
    have hev := hgs.eval_eq_prod_roots (-φ b)
    rw [hgm, one_mul] at hev
    have heval : eval (-φ b) g = -φ a := by simp [g, f, zero_pow hp.ne']
    rw [heval] at hev
    have hrew (y : L) : y + φ b = (-1) * (-φ b - y) := by ring
    simp_rw [hrew]
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hc, ← hev]
  have hresult := resultant_eq_prod_eval g g.derivative (p - 1)
    (by simpa [hgd] using natDegree_derivative_le g) hgs
  rw [hgd, hgm, one_pow, one_mul] at hresult
  simp_rw [hderiv] at hresult
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hc,
    Multiset.prod_map_pow, hprod] at hresult
  have hpos : 0 < f.degree := by
    rw [degree_eq_natDegree hm.ne_zero, hd]
    exact_mod_cast hp
  have hres := resultant_deriv hpos
  rw [hd, hm, mul_one] at hres
  have hmap := resultant_map_map f f.derivative p (p - 1) φ
  rw [← derivative_map, hres, map_mul, map_pow, map_neg, map_one] at hmap
  change g.resultant g.derivative p (p - 1) = _ at hmap
  apply φ.injective
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_neg, map_one, map_natCast,
    map_mul, map_pow, map_neg, map_one, map_neg]
  change φ f.discr = _
  calc
    φ f.discr = (-1 : L) ^ (p * (p - 1) / 2) *
        ((-1 : L) ^ (p * (p - 1) / 2) * φ f.discr) := by
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    _ = _ := by rw [← hmap, hresult, mul_assoc]

private theorem abelian_of_equiv {L M : Type*} [Field L] [Field M] [CharZero L] [CharZero M]
    (e : L ≃ₐ[ℚ] M) (h : IsAbelian L) : IsAbelian M := by
  letI := h.1
  refine ⟨IsGalois.of_algEquiv e, ?_⟩
  intro σ τ
  let f := e.autCongr
  obtain ⟨s, rfl⟩ := f.surjective σ
  obtain ⟨t, rfl⟩ := f.surjective τ
  rw [← map_mul, ← map_mul, h.2 s t]

private theorem maximal_of_prime {K : Type*} [Field K] [NumberField K]
    (F : IntermediateField ℚ K) (hF : IsAbelian F)
    (hp : (Module.finrank F K).Prime) (hn : ¬ IsAbelian K) :
    ∀ E : IntermediateField ℚ K, IsAbelian E → E ≤ F := by
  intro E hE
  letI := hF.1
  letI := hE.1
  letI := IntermediateField.isSimpleOrder_of_finrank_prime F K hp
  let T := IntermediateField.extendScalars (F := F) (E := F ⊔ E) le_sup_left
  have hrest : T.restrictScalars ℚ = F ⊔ E := by ext x; rfl
  rcases IsSimpleOrder.eq_bot_or_eq_top T with ht | ht
  · have hh := congrArg (IntermediateField.restrictScalars ℚ) ht
    rw [hrest] at hh
    have hb : (⊥ : IntermediateField F K).restrictScalars ℚ = F := restrictScalars_bot_eq_self F
    rw [hb] at hh
    exact le_sup_right.trans hh.le
  · have hh := congrArg (IntermediateField.restrictScalars ℚ) ht
    rw [hrest, restrictScalars_top] at hh
    apply False.elim
    apply hn
    letI : Normal ℚ ↥(F ⊔ E) := by
      exact @IntermediateField.normal_sup ℚ K _ _ _ F E hF.1.to_normal hE.1.to_normal
    letI : IsGalois ℚ ↥(F ⊔ E) := IsGalois.mk
    have he : ↥(F ⊔ E) ≃ₐ[ℚ] K := (equivOfEq hh).trans topEquiv
    refine ⟨IsGalois.of_algEquiv he, ?_⟩
    intro σ τ
    let S : IntermediateField ℚ K :=
      { (σ * τ).toAlgHom.equalizer (τ * σ).toAlgHom with
        inv_mem' := by
          intro x hx
          change (σ * τ) x⁻¹ = (τ * σ) x⁻¹
          rw [map_inv₀, map_inv₀]
          exact congrArg Inv.inv hx }
    have hle (G : IntermediateField ℚ K) (hG : IsAbelian G) : G ≤ S := by
      letI := hG.1
      intro x hx
      let y : G := ⟨x, hx⟩
      change (σ * τ) x = (τ * σ) x
      have he := hG.2 (σ.restrictNormal G) (τ.restrictNormal G)
      have hye := congrArg (fun e : G ≃ₐ[ℚ] G => (e y : K)) he
      change algebraMap G K ((σ.restrictNormal G) ((τ.restrictNormal G) y)) =
        algebraMap G K ((τ.restrictNormal G) ((σ.restrictNormal G) y)) at hye
      simp only [AlgEquiv.restrictNormal_commutes] at hye
      exact hye
    apply AlgEquiv.ext
    intro x
    have hx : x ∈ F ⊔ E := hh.symm ▸ mem_top
    exact (show x ∈ S from (sup_le (hle F hF) (hle E hE)) hx)

private theorem generator_in_adjoin {F K : Type*} [Field F] [Field K] [Algebra F K]
    (z : K) : F⟮(⟨z, mem_adjoin_simple_self F z⟩ : F⟮z⟯)⟯ =
      (⊤ : IntermediateField F F⟮z⟯) := by
  apply IntermediateField.map_injective (F⟮z⟯).val
  rw [IntermediateField.adjoin_map, Set.image_singleton]
  ext x
  constructor
  · intro hx
    exact ⟨⟨x, hx⟩, mem_top, rfl⟩
  · rintro ⟨y, -, rfl⟩
    exact y.property

private theorem shift_primitive {K : Type*} [Field K] [NumberField K] (x z : K)
    (hgen : ℚ⟮x, z⟯ = ⊤) :
    ∃ t : ℤ, ℚ⟮x + t * z⟯ = (⊤ : IntermediateField ℚ K) := by
  let A := K →ₐ[ℚ] ℂ
  let bad : A × A → ℝ := fun st => ((st.2 x - st.1 x) / (st.1 z - st.2 z)).re
  have hfinite : (Set.range bad).Finite := Set.finite_range _
  obtain ⟨t, ht⟩ := (hfinite.preimage (Int.cast_injective (α := ℝ)).injOn).exists_notMem
  use t
  apply (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ
    (fun a => IsAlgClosed.splits _) _).2
  intro σ τ he
  simp only [map_add, map_mul, map_intCast] at he
  have hz : σ z = τ z := by
    by_contra hne
    have hh : (τ x - σ x) / (σ z - τ z) = (t : ℂ) := by
      apply (div_eq_iff (sub_ne_zero.mpr hne)).2
      linear_combination -he
    apply ht
    refine ⟨(σ, τ), ?_⟩
    simp [bad, hh]
  have hx : σ x = τ x := by
    rwa [hz, add_left_inj] at he
  let f := (⊤ : IntermediateField ℚ K).val
  have hq : σ.comp f = τ.comp f := by
    apply IntermediateField.algHom_ext_of_eq_adjoin ℚ hgen.symm
    intro a ha
    rcases ha with rfl | ha
    · exact hx
    · have hh : a = z := ha
      subst a
      exact hz
  ext a
  exact congrArg (fun e : ↥(⊤ : IntermediateField ℚ K) →ₐ[ℚ] ℂ => e ⟨a, mem_top⟩) hq

private theorem golden_mem {L : IntermediateField ℚ ℂ} {w : ℂ}
    (hw : IsPrimitiveRoot w 5) (hm : w ∈ L) {e : ℂ} (he : e ^ 2 = e + 1) :
    e ∈ L ∧ (e = 1 + w + w ^ 4 ∨ e = 1 - (1 + w + w ^ 4)) := by
  have hw₁ := hw.pow_eq_one
  have hh : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hw.ne_one (by decide : 1 < 5)))
    linear_combination hw₁
  have hq : (1 + w + w ^ 4) ^ 2 = (1 + w + w ^ 4) + 1 := by
    linear_combination (w ^ 3 + 2) * hw₁ + hh
  have hmul : (e - (1 + w + w ^ 4)) * (e - (1 - (1 + w + w ^ 4))) = 0 := by
    linear_combination he - hq
  have hem := (mul_eq_zero.mp hmul).imp sub_eq_zero.mp sub_eq_zero.mp
  refine ⟨?_, hem⟩
  rcases hem with h | h
  · rw [h]
    exact add_mem (add_mem (one_mem _) hm) (pow_mem hm _)
  · rw [h]
    exact sub_mem (one_mem _) (add_mem (add_mem (one_mem _) hm) (pow_mem hm _))

private theorem pair_base {L K : IntermediateField ℚ ℂ} (h : L ≤ K) (x z : K)
    (hz : L = ℚ⟮(z : ℂ)⟯) (hk : K = L ⊔ ℚ⟮(x : ℂ)⟯) :
    ℚ⟮x, z⟯ = ⊤ ∧ ℚ⟮z⟯ = L.restrict h := by
  constructor
  · apply IntermediateField.map_injective K.val
    erw [IntermediateField.adjoin_map ℚ ({x, z} : Set K) K.val]
    rw [Set.image_insert_eq, Set.image_singleton]
    change ℚ⟮(x : ℂ), (z : ℂ)⟯ = _
    erw [show ({(x : ℂ), (z : ℂ)} : Set ℂ) = {(z : ℂ)} ∪ {(x : ℂ)} by
      ext a
      simp [or_comm], IntermediateField.adjoin_union, ← hz, ← hk]
    ext a
    constructor
    · intro ha
      exact ⟨⟨a, ha⟩, mem_top, rfl⟩
    · rintro ⟨b, -, rfl⟩
      exact b.property
  · apply IntermediateField.map_injective K.val
    erw [IntermediateField.adjoin_map ℚ ({z} : Set K) K.val]
    rw [Set.image_singleton]
    change ℚ⟮(z : ℂ)⟯ = _
    erw [← hz]
    ext a
    constructor
    · intro ha
      exact ⟨⟨a, h ha⟩, (mem_restrict h _).2 ha, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact (mem_restrict h _).1 hb

private theorem relative_generator {K : Type*} [Field K] [CharZero K]
    (F : IntermediateField ℚ K) (x z : K)
    (hpair : ℚ⟮x, z⟯ = ⊤) (hbase : ℚ⟮z⟯ = F) :
    F⟮x⟯ = ⊤ := by
  apply top_unique
  intro y _
  have hh : ℚ⟮x, z⟯ ≤ (F⟮x⟯).restrictScalars ℚ := by
    apply adjoin_le_iff.mpr
    intro v hv
    have hv' : v = x ∨ v = z := hv
    rcases hv' with hv' | hv'
    · subst v
      exact mem_adjoin_simple_self F x
    · subst v
      have hz : z ∈ F := hbase ▸ mem_adjoin_simple_self ℚ z
      exact (F⟮x⟯).algebraMap_mem ⟨z, hz⟩
  exact hh (hpair.symm ▸ mem_top)


private theorem primitive_norm_of_integral {F K : Type*} [Field F] [NumberField F]
    [Field K] [Algebra F K] [Algebra ℚ K] [IsScalarTower ℚ F K]
    (a : K) (ha : IsIntegral ℤ a) :
    OMA.S_mo_314703.content (minpoly F a) = 1 := by
  have ham : IsIntegral (𝓞 F) a := ha.tower_top
  have hmap := minpoly.isIntegrallyClosed_eq_field_fractions F K ham
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hmap
  have hm : (minpoly F a).Monic := minpoly.monic (ha.tower_top)
  unfold OMA.S_mo_314703.content
  apply le_antisymm
  · have hterm (i : ℕ) : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((minpoly F a).coeff i) ≤ 1 := by
      rw [FractionalIdeal.spanSingleton_le_iff_mem, FractionalIdeal.mem_one_iff, hmap,
        coeff_map]
      exact ⟨_, rfl⟩
    let f := minpoly F a
    have hs (S : Finset ℕ) : (∑ i ∈ S, FractionalIdeal.spanSingleton (𝓞 F)⁰ (f.coeff i)) ≤ 1 := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S hi ih =>
        rw [Finset.sum_insert hi, ← FractionalIdeal.sup_eq_add, sup_le_iff]
        exact ⟨hterm i, ih⟩
    exact hs _
  · have hj : (minpoly F a).natDegree ∈ (minpoly F a).support :=
      mem_support_iff.mpr (by rw [coeff_natDegree, hm]; exact one_ne_zero)
    have hb := Finset.single_le_sum (f := fun i =>
      FractionalIdeal.spanSingleton (𝓞 F)⁰ ((minpoly F a).coeff i))
      (fun i _ => bot_le) hj
    simpa [coeff_natDegree, hm, FractionalIdeal.spanSingleton_one] using hb

private theorem scaled_discriminant {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] [IsScalarTower ℚ F K] [FiniteDimensional F K]
    (p : ℕ) (hp : p.Prime) (s : 𝓞 F) (u β : (𝓞 F)ˣ) (v : 𝓞 F)
    (hsu : s ^ p * (u : 𝓞 F) = (p : 𝓞 F))
    (hβ : (β : 𝓞 F) = 1 + (p : 𝓞 F) * v)
    (a : K) (t : 𝓞 F)
    (ha : (algebraMap (𝓞 F) K s * a + 1) ^ p = algebraMap (𝓞 F) K (β : 𝓞 F))
    (hfin : Module.finrank F K = p)
    (hgen : F⟮a + algebraMap (𝓞 F) K t⟯ = ⊤) :
    primitiveDiscrNorm (minpoly F (a + algebraMap (𝓞 F) K t)) =
      (p : ℚ) ^ Module.finrank ℚ F := by
  let ι := algebraMap (𝓞 F) F
  let j := algebraMap F K
  let S := ι s
  let U := ι (u : 𝓞 F)
  let βF := ι (β : 𝓞 F)
  let q := βF / S ^ p
  have hsuF : S ^ p * U = (p : F) := by
    simpa [S, U, ι] using congrArg ι hsu
  have hs : S ≠ 0 := by
    intro hz
    have : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    apply this
    calc
      (p : F) = S ^ p * U := hsuF.symm
      _ = 0 := by rw [hz, zero_pow hp.ne_zero, zero_mul]
  have hβF : βF = 1 + (p : F) * ι v := by
    simpa [βF, ι] using congrArg ι hβ
  have hmap (x : 𝓞 F) : algebraMap (𝓞 F) K x = j (ι x) :=
    (IsScalarTower.algebraMap_apply (𝓞 F) F K x).symm
  have haz : (a + (j S)⁻¹) ^ p = j q := by
    have hlin : a + (j S)⁻¹ = (j S * a + 1) / j S := by
      field_simp [(_root_.map_ne_zero j).2 hs] <;> ring
    rw [hlin, div_pow, show (j S * a + 1) ^ p = j βF by simpa only [hmap] using ha]
    simp [q, map_div₀, map_pow]
  let g := (X + C S⁻¹) ^ p - C q
  obtain ⟨hgm, hgd⟩ := shift_binomial_data p hp.pos q S⁻¹
  change g.Monic at hgm
  change g.natDegree = p at hgd
  have hgcoeff (i : ℕ) : IsIntegral ℤ (g.coeff i) := by
    rcases lt_trichotomy i p with hi | hi | hi
    · rcases eq_or_ne i 0 with rfl | hi0
      · have heq : g.coeff 0 = -(U * ι v) := by
          simp [g, coeff_X_add_C_pow, q, inv_pow, hβF, ← hsuF]
          field_simp [hs]
          ring
        rw [heq]
        exact ((RingOfIntegers.isIntegral_coe (u : 𝓞 F)).mul
          (RingOfIntegers.isIntegral_coe v)).neg
      · obtain ⟨k, hk⟩ := hp.dvd_choose_self hi0 hi
        have hpow : S⁻¹ ^ (p - i) * S ^ p = S ^ i := by
          have hrew : S ^ p = S ^ (p - i) * S ^ i := by rw [← pow_add, Nat.sub_add_cancel hi.le]
          rw [hrew, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs, one_pow, one_mul]
        have heq : g.coeff i = S ^ i * U * (k : F) := by
          simp only [g, coeff_sub, coeff_X_add_C_pow, coeff_C, hi0, if_false, sub_zero,
            hk, Nat.cast_mul, ← hsuF]
          rw [← hpow]
          ring
        rw [heq]
        exact (((RingOfIntegers.isIntegral_coe s).pow i).mul
          (RingOfIntegers.isIntegral_coe (u : 𝓞 F))).mul (isIntegral_natCast k)
    · subst i
      rw [← hgd, coeff_natDegree, hgm]
      exact isIntegral_one
    · rw [coeff_eq_zero_of_natDegree_lt (hgd ▸ hi)]
      exact isIntegral_zero
  have hai : IsIntegral ℤ a := by
    apply IsIntegral.of_aeval_monic_of_isIntegral_coeff (p := g.map j)
      (hgm.map j) (by simpa [hgd] using hp.ne_zero)
    · have hz : eval a (g.map j) = 0 := by simp [g, haz, map_inv₀, S]
      rw [hz]
      exact isIntegral_zero
    · intro i
      rw [coeff_map]
      exact (hgcoeff i).map (IsScalarTower.toAlgHom ℤ F K)
  let x := a + algebraMap (𝓞 F) K t
  have hxi : IsIntegral ℤ x := by
    exact hai.add ((RingOfIntegers.isIntegral_coe t).map (IsScalarTower.toAlgHom ℤ F K))
  let f := (X + C (S⁻¹ - ι t)) ^ p - C q
  obtain ⟨hfm, hfd⟩ := shift_binomial_data p hp.pos q (S⁻¹ - ι t)
  change f.Monic at hfm
  change f.natDegree = p at hfd
  have haf : aeval x f = 0 := by
    simp only [f, map_sub, map_pow, map_add, aeval_X, aeval_C, x, hmap, map_inv₀]
    rw [show a + j (ι t) + ((j S)⁻¹ - j (ι t)) = a + (j S)⁻¹ by ring, haz, sub_self]
  have hmin : minpoly F x = f := by
    symm
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hxi.tower_top) hfm (minpoly.dvd _ _ haf)
    rw [hfd, (Field.primitive_element_iff_minpoly_natDegree_eq F x).mp hgen, hfin]
  have hD := shift_binomial_discr_formula p hp.pos q (S⁻¹ - ι t)
  change f.discr = _ at hD
  let e := p * (p - 1) / 2
  let W : 𝓞 F := (-1) ^ e * ((u : 𝓞 F) * ((-1) ^ p * -(β : 𝓞 F))) ^ (p - 1)
  have hW : IsUnit W := by
    exact (isUnit_one.neg.pow _).mul (u.isUnit.mul
      ((isUnit_one.neg.pow _).mul β.isUnit.neg) |>.pow _)
  have hpq : (p : F) * ((-1) ^ p * -q) = U * ((-1) ^ p * -βF) := by
    rw [← hsuF]
    dsimp [q]
    field_simp [hs] <;> ring
  have hD' : f.discr = (p : F) * ι W := by
    have hpw : (p : F) ^ p = (p : F) ^ (p - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
    rw [hD, hpw]
    simp only [W, map_mul, map_pow, map_neg, map_one, e]
    rw [← hpq, mul_pow]
    ring
  have hspan : FractionalIdeal.spanSingleton (𝓞 F)⁰ (ι W) = 1 := by
    rw [← FractionalIdeal.spanSingleton_one, FractionalIdeal.spanSingleton_eq_spanSingleton]
    obtain ⟨w, hw⟩ := hW
    refine ⟨↑w⁻¹, ?_⟩
    rw [← hw]
    change ι (↑w⁻¹ : 𝓞 F) * ι (↑w : 𝓞 F) = 1
    rw [← map_mul]
    simp
  change primitiveDiscrNorm (minpoly F x) = _
  unfold primitiveDiscrNorm
  rw [primitive_norm_of_integral x hxi, one_pow, div_one, hmin, hD',
    ← FractionalIdeal.spanSingleton_mul_spanSingleton, hspan, mul_one,
    FractionalIdeal.absNorm_span_singleton, ← map_natCast (algebraMap ℚ F),
    Algebra.norm_algebraMap, abs_of_nonneg (by positivity)]

private theorem finish_witness {K : Type} [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) (F : IntermediateField ℚ K)
    (rK : K) (hr0 : rK ≠ 0) (zF : F) {n : ℕ} [NeZero n] (hzF : IsPrimitiveRoot zF n)
    (eI s : 𝓞 F) {eF : F} (heIF : algebraMap (𝓞 F) F eI = eF)
    (herK : rK ^ p = F.val eF)
    (hpair : ℚ⟮rK, F.val zF⟯ = ⊤) (hbase : ℚ⟮F.val zF⟯ = F)
    (hdeg : Module.finrank F K = p)
    (u : (𝓞 F)ˣ) (v : 𝓞 F) (hu : s ^ p * (u : 𝓞 F) = (p : 𝓞 F))
    (hβ : eI ^ (p ^ 4 - 1) = 1 + (p : 𝓞 F) * v) (heU : IsUnit eI) :
    ∃ α : K, α ≠ 0 ∧ ℚ⟮α⟯ = ⊤ ∧
      primitiveDiscrNorm (minpoly F α) = (p : ℚ) ^ Module.finrank ℚ F := by
  let m := p ^ 4 - 1
  let sF : F := algebraMap (𝓞 F) F s
  let eKF : K := F.val eF
  let zK : K := F.val zF
  let a : K := (rK ^ m - 1) / F.val sF
  have huF : sF ^ p * algebraMap (𝓞 F) F (u : 𝓞 F) = (p : F) := by
    have hh := congrArg (algebraMap (𝓞 F) F) hu
    simpa only [map_mul, map_pow, map_natCast] using hh
  have hsF : sF ≠ 0 := by
    intro hs
    have hc : (p : F) = 0 := huF.symm.trans (by rw [hs, zero_pow hp.ne_zero, zero_mul])
    exact hp.ne_zero (Nat.cast_eq_zero.mp hc)
  have haeq : F.val sF * a + 1 = rK ^ m := by
    change F.val sF * ((rK ^ m - 1) / F.val sF) + 1 = rK ^ m
    rw [mul_comm, div_mul_cancel₀ _ (F.val.injective.ne (by simpa using hsF))]
    ring
  have hpairA : ℚ⟮a, zK⟯ = ⊤ := by
    let H := ℚ⟮a, zK⟯
    have hzH : zK ∈ H := subset_adjoin _ _ (by simp)
    have haH : a ∈ H := subset_adjoin _ _ (by simp)
    have hFH : F ≤ H := by
      rw [← hbase]
      exact adjoin_simple_le_iff.mpr hzH
    have hbH : rK ^ m ∈ H := by
      rw [← haeq]
      exact add_mem (mul_mem (hFH sF.property) haH) (one_mem _)
    have hb0 : rK ^ m ≠ 0 := pow_ne_zero _ hr0
    have hrH : rK ∈ H := by
      have hmp : m + 1 = p * p ^ 3 := by
        dsimp [m]
        rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hp.ne_zero)), ← pow_succ']
      have hh : rK = eKF ^ (p ^ 3) / rK ^ m := by
        apply (eq_div_iff hb0).2
        rw [mul_comm, ← pow_succ, hmp, pow_mul, herK]
      rw [hh]
      exact div_mem (pow_mem (hFH eF.property) _) hbH
    exact top_unique (hpair ▸ adjoin_le_iff.mpr (by
      intro x hx
      rcases hx with rfl | hx
      · exact hrH
      · have hh : x = zK := hx
        simpa [hh] using hzH))
  obtain ⟨t, ht⟩ := shift_primitive a zK hpairA
  have htF : F⟮a + t * zK⟯ = ⊤ := IntermediateField.adjoin_eq_top_of_adjoin_eq_top ℚ ht
  have ha0 : a + t * zK ≠ 0 := by
    intro hzero
    have hh := (Field.primitive_element_iff_minpoly_natDegree_eq F _).mp htF
    rw [hzero, minpoly.zero, natDegree_X, hdeg] at hh
    exact hp.ne_one hh.symm
  refine ⟨a + t * zK, ha0, ht, ?_⟩
  obtain ⟨eu, heu⟩ := heU
  let β : (𝓞 F)ˣ := eu ^ m
  have hβe : (β : 𝓞 F) = eI ^ m := by simp [β, heu]
  let T : 𝓞 F := (t : 𝓞 F) * hzF.toInteger
  have hT : algebraMap (𝓞 F) K T = (t : K) * zK := by
    dsimp only [T]
    rw [map_mul, map_intCast, IsScalarTower.algebraMap_apply (𝓞 F) F K]
    rfl
  have hroot : (algebraMap (𝓞 F) K s * a + 1) ^ p = algebraMap (𝓞 F) K (β : 𝓞 F) := by
    rw [IsScalarTower.algebraMap_apply (𝓞 F) F K, show
      (algebraMap F K) ((algebraMap (𝓞 F) F) s) = F.val sF from rfl, haeq]
    rw [← pow_mul, Nat.mul_comm m p, pow_mul, herK, hβe, map_pow]
    rw [IsScalarTower.algebraMap_apply (𝓞 F) F K, heIF]
    rfl
  rw [← hT] at htF ⊢
  exact scaled_discriminant p hp s u β v hu (hβe.trans hβ) a T hroot hdeg htF

set_option maxHeartbeats 420000 in
private theorem prime_witness (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K)
      (F : IntermediateField ℚ K) (α : K),
      α ≠ 0 ∧ ℚ⟮α⟯ = ⊤ ∧ IsAbelian F ∧
      (∀ E : IntermediateField ℚ K, IsAbelian E → E ≤ F) ∧
      Module.finrank F K = p ∧
      primitiveDiscrNorm (minpoly F α) = (p : ℚ) ^ Module.finrank ℚ F := by
  let n := 5 * p ^ 2
  have hn : 0 < n := Nat.mul_pos (by decide) (pow_pos hp.pos _)
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let z : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑n)
  have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp _ hn.ne'
  let L := ℚ⟮z⟯
  let zL : L := ⟨z, mem_adjoin_simple_self ℚ z⟩
  have hzL : IsPrimitiveRoot zL n :=
    hz.of_map_of_injective (f := L.val) L.val.injective
  letI : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional (hz.isIntegral hn).tower_top
  have hgenL : ℚ⟮zL⟯ = ⊤ := generator_in_adjoin z
  letI : IsCyclotomicExtension {n} ℚ L := by
    apply (IsCyclotomicExtension.iff_adjoin_eq_top _ _ _).2
    refine ⟨?_, ?_⟩
    · intro i hi _
      have hi' : i = n := hi
      exact ⟨zL, hi' ▸ hzL⟩
    · rw [← top_le_iff]
      rw [← (IntermediateField.adjoin_eq_top_iff (F := ℚ)).mp hgenL]
      apply Algebra.adjoin_mono
      intro x hx
      have heq : x = zL := hx
      subst x
      exact ⟨n, rfl, hn.ne', hzL.pow_eq_one⟩
  have hLab : IsAbelian L := by
    refine ⟨IsCyclotomicExtension.isGalois {n} ℚ L, ?_⟩
    let e := IsCyclotomicExtension.autEquivPow L (cyclotomic.irreducible_rat hn)
    intro σ τ
    apply e.injective
    simp only [map_mul, mul_comm]
  let w : ℂ := z ^ (p ^ 2)
  have hw : IsPrimitiveRoot w 5 := hz.pow hn (mul_comm _ _)
  let e : ℝ := (1 + Real.sqrt 5) / 2
  have he : e ^ 2 = e + 1 := by
    dsimp [e]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  have he1 : 1 < e := by
    dsimp [e]
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    nlinarith [Real.sqrt_nonneg 5]
  have heC : ((e : ℂ) ^ 2) = (e : ℂ) + 1 := by exact_mod_cast he
  obtain ⟨heL, heform⟩ := golden_mem (L := L) hw (pow_mem zL.property _) heC
  let r : ℝ := e ^ ((p : ℝ)⁻¹)
  have her : r ^ p = e := by
    rw [show r = e ^ ((p : ℝ)⁻¹) from rfl, ← Real.rpow_natCast,
      ← Real.rpow_mul (by linarith : 0 ≤ e), inv_mul_cancel₀, Real.rpow_one]
    exact_mod_cast hp.ne_zero
  have hr : 1 < r := by
    apply Real.one_lt_rpow he1
    positivity
  have hre : (r ^ p) ^ 2 = r ^ p + 1 := by rwa [her]
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  let eL : L := ⟨e, heL⟩
  have hi : IsIntegral ℤ (r : ℂ) := by
    apply IsIntegral.of_pow (n := p) hp.pos
    apply integral_quadratic
    exact_mod_cast hre
  have hrpow : (r : ℂ) ^ p = L.val eL := by
    change (r : ℂ) ^ p = (e : ℂ)
    exact_mod_cast her
  have hnpow (a : L) : a ^ p ≠ eL := by
    intro ha
    have hac := congrArg L.val ha
    change (a : ℂ) ^ p = (e : ℂ) at hac
    have ha0 : (a : ℂ) ≠ 0 := by
      intro hzero
      rw [hzero, zero_pow hp.ne_zero] at hac
      have he0 : (e : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (by linarith : 0 < e))
      exact he0 hac.symm
    let v : ℂ := z ^ (5 * p)
    have hv : IsPrimitiveRoot v p := hz.pow hn (by dsimp [n]; ring)
    have hd : ((r : ℂ) / (a : ℂ)) ^ p = 1 := by
      have hrr : (r : ℂ) ^ p = (e : ℂ) := by exact_mod_cast her
      rw [div_pow, hrr, ← hac, div_self (pow_ne_zero _ ha0)]
    obtain ⟨i, -, hvi⟩ := hv.eq_pow_of_pow_eq_one hd
    have hvr : (r : ℂ) = v ^ i * a := by
      apply (div_eq_iff ha0).mp hvi.symm
    exact real_radical_not_abelian L hLab hodd hp.one_lt hr hre
      (hvr ▸ mul_mem (pow_mem (pow_mem zL.property _) _) a.property)
  let J := L⟮(r : ℂ)⟯
  let K := J.restrictScalars ℚ
  have hk : K = L ⊔ ℚ⟮(r : ℂ)⟯ := restrictScalars_adjoin_eq_sup ℚ L _
  letI : FiniteDimensional L J := IntermediateField.adjoin.finiteDimensional (hi.tower_top)
  letI : FiniteDimensional ℚ K := by
    change FiniteDimensional ℚ J
    exact FiniteDimensional.trans ℚ L J
  letI : NumberField K := NumberField.mk
  have hLK : L ≤ K := hk ▸ le_sup_left
  let F := L.restrict hLK
  let E := restrict_algEquiv hLK
  have hFab : IsAbelian F := abelian_of_equiv E hLab
  let rK : K := ⟨r, mem_adjoin_simple_self L _⟩
  let zF : F := E zL
  let eF : F := E eL
  let zK : K := F.val zF
  have hnK : ¬ IsAbelian K := fun ha =>
    real_radical_not_abelian K ha hodd hp.one_lt hr hre rK.property
  have hzF : IsPrimitiveRoot zF n := hzL.map_of_injective E.injective
  have hzK : (zK : ℂ) = z := rfl
  have herK : rK ^ p = F.val eF := Subtype.ext hrpow
  have hfpoly : Irreducible (X ^ p - C eF) := by
    apply X_pow_sub_C_irreducible_of_prime hp
    intro a ha
    apply hnpow (E.symm a)
    simpa [eF] using congrArg E.symm ha
  have hminr : minpoly F rK = X ^ p - C eF :=
    (minpoly.eq_of_irreducible_of_monic hfpoly (by simpa using sub_eq_zero.mpr herK)
      (monic_X_pow_sub_C _ hp.ne_zero)).symm
  obtain ⟨hpair, hbase⟩ := pair_base hLK rK zK (show L = ℚ⟮(zK : ℂ)⟯ from rfl) hk
  have hgenr : F⟮rK⟯ = ⊤ := relative_generator F rK zK hpair hbase
  have hdeg : Module.finrank F K = p := by
    rw [← (Field.primitive_element_iff_minpoly_natDegree_eq F rK).mp hgenr,
      hminr, natDegree_X_pow_sub_C]
  have hmax := maximal_of_prime F hFab (hdeg.symm ▸ hp) hnK
  let wF := zF ^ (p ^ 2)
  have hwF : IsPrimitiveRoot wF 5 := hzF.pow hn (mul_comm _ _)
  have heF : eF ^ 2 = eF + 1 := by
    apply E.symm.injective
    simp only [map_pow, map_add, map_one, eF, AlgEquiv.symm_apply_apply]
    exact Subtype.ext heC
  let eI : 𝓞 F := ⟨eF, integral_quadratic heF⟩
  let wI := hwF.toInteger
  let zP := zF ^ 5
  have hzP : IsPrimitiveRoot zP (p ^ 2) := hzF.pow hn rfl
  let s : 𝓞 F := (1 - hzP.toInteger) ^ (p - 1)
  obtain ⟨u, hu⟩ := scale_of_root p hp hzP.toInteger_isPrimitiveRoot
  change s ^ p * (u : 𝓞 F) = (p : 𝓞 F) at hu
  have heI : eI ^ 2 = eI + 1 := Subtype.ext heF
  have hform : eI = 1 + wI + wI ^ 4 ∨ eI = 1 - (1 + wI + wI ^ 4) := by
    rcases heform with h | h
    · exact Or.inl (Subtype.ext (Subtype.ext (Subtype.ext h)))
    · exact Or.inr (Subtype.ext (Subtype.ext (Subtype.ext h)))
  let m := p ^ 4 - 1
  obtain ⟨v, hv⟩ := unit_mod_prime p hp hp5 wI eI hwF.toInteger_isPrimitiveRoot.pow_eq_one
    heI hform
  have hβ : eI ^ m = 1 + (p : 𝓞 F) * v := by
    change eI ^ m - 1 = _ at hv
    linear_combination hv
  have heU : IsUnit eI := by
    apply IsUnit.of_mul_eq_one (eI - 1)
    linear_combination heI
  have hr0 : rK ≠ 0 := by
    intro hzero
    have hh := congrArg K.val hzero
    change (r : ℂ) = 0 at hh
    have hreal : r = 0 := Complex.ofReal_eq_zero.mp hh
    linarith
  obtain ⟨α, hα, hgen, hdisc⟩ :=
    finish_witness p hp F rK hr0 zF hzF eI s rfl herK hpair hbase hdeg u v hu hβ heU
  exact ⟨K, inferInstance, inferInstance, F, α, hα, hgen, hFab, hmax, hdeg, hdisc⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314703.main) := by
  rintro ⟨B, hB, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (B ^ 2)
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (max (n + 1) 6)
  have hnp : n < p := by omega
  have hp5 : 5 < p := by omega
  obtain ⟨K, hK, hN, F, α, hα, hgen, hab, hmax, hdeg, hdisc⟩ :=
    prime_witness p hp hp5
  have hBd := h K α hα hgen F hab hmax
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hF : 0 < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hmul : Module.finrank ℚ F * Module.finrank F K = Module.finrank ℚ K :=
    Module.finrank_mul_finrank ℚ F K
  rw [hdeg] at hmul
  have he : (Module.finrank ℚ F : ℝ) * ((Module.finrank ℚ K : ℝ)⁻¹) =
      (p : ℝ)⁻¹ := by
    rw [← hmul, Nat.cast_mul]
    field_simp
  unfold relativeDefect at hBd
  dsimp at hBd
  rw [hdeg, hdisc, Rat.cast_pow, Rat.cast_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul hpR.le, he] at hBd
  have hrew : (p : ℝ) / (p : ℝ) ^ (p : ℝ)⁻¹ = (p : ℝ) ^ (1 - (p : ℝ)⁻¹) := by
    rw [Real.rpow_sub hpR, Real.rpow_one]
  rw [hrew] at hBd
  have hhalf : (1 / 2 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
    have hh : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
    linarith
  have hsq : Real.sqrt (p : ℝ) ≤ B := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hhalf).trans hBd
  have hps := Real.sq_sqrt hpR.le
  have h₂ : (p : ℝ) ≤ B ^ 2 := by nlinarith [Real.sqrt_nonneg (p : ℝ)]
  exact (not_lt_of_ge h₂) (hn.trans (by exact_mod_cast hnp))
