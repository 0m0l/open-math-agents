import OMAStatements.S_mo_223769

open OMA.S_mo_223769 Polynomial CommRing

namespace OMA.P_mo_223769

noncomputable def F : B →+* Polynomial ℚ :=
  eval₂RingHom (expand ℚ 2).toRingHom (X ^ 3)

@[simp] theorem F_C (p : Polynomial ℚ) : F (C p) = expand ℚ 2 p := by
  simp [F]

@[simp] theorem F_X : F (X : B) = (X : Polynomial ℚ) ^ 3 := by
  simp [F]

@[simp] theorem F_tt : F tt = 0 := by
  simp [tt, F_C, F_X, map_pow]
  ring

theorem F_vanish (p : B) (h : p ∈ Ideal.span {tt}) : F p = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp h
  simp

noncomputable def f : Fib →+* Polynomial ℚ :=
  Ideal.Quotient.lift _ F F_vanish

@[simp] theorem f_mk (p : B) : f (Ideal.Quotient.mk _ p) = F p := rfl

theorem F_remainder (p : B) (hp : p.natDegree ≤ 1) (hz : F p = 0) : p = 0 := by
  obtain ⟨a,b,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hp
  simp only [map_add, map_mul, F_C, F_X] at hz
  have ha : a = 0 := by
    ext n
    have h := congrArg (fun q : Polynomial ℚ => q.coeff (n * 2 + 3)) hz
    simp only [coeff_add, coeff_mul_X_pow, coeff_expand_mul (by decide : 0 < 2), coeff_zero] at h
    rw [coeff_expand (by decide : 0 < 2), if_neg (by omega)] at h
    simpa using h
  subst a
  simp at hz
  have hb := (expand_eq_zero (by decide : 0 < 2)).mp hz
  simp [hb]

theorem f_inj : Function.Injective f := by
  apply (injective_iff_map_eq_zero f).2
  intro z hz
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  have hmonic : Monic tt := monic_X_pow_sub_C _ (by decide)
  have hdeg : natDegree tt = 2 := natDegree_X_pow_sub_C
  have hne : tt ≠ 1 := by
    intro he; rw [he, natDegree_one] at hdeg; omega
  have h := natDegree_modByMonic_lt p hmonic hne
  rw [hdeg] at h
  have hF : F (p %ₘ tt) = 0 := by
    rw [modByMonic_eq_sub_mul_div, map_sub, map_mul, F_tt, zero_mul, sub_zero]
    exact hz
  have hzero := F_remainder _ (by omega) hF
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_span_singleton.mpr
  exact ⟨p /ₘ tt, by simpa [hzero] using (modByMonic_add_div p tt).symm⟩

theorem F_coeff (p : B) : (F p).coeff 1 = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, F_C, map_pow, F_X, ← pow_mul,
      coeff_mul_X_pow']
    by_cases hn : n = 0
    · simp [hn, coeff_expand (by decide : 0 < 2)]
    · rw [if_neg (by omega)]

theorem f_coeff (r : Fib) : (f r).coeff 1 = 0 := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective r
  exact F_coeff p

section

variable {R : Type} [CommRing R] [Algebra R (Polynomial ℚ)]

noncomputable def U (s : ℚ) : Submodule R (Polynomial ℚ) :=
  Submodule.span R {1 + C s * X, X ^ 2}

theorem mem_U (hcoeff : ∀ r : R, (algebraMap R (Polynomial ℚ) r).coeff 1 = 0)
    (p : Polynomial ℚ) (hp : p ∈ U (R := R) 1) : p.coeff 1 = p.coeff 0 := by
  apply Submodule.span_induction (R := R) (p := fun p _ => p.coeff 1 = p.coeff 0) _ _ _ _ hp
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num [coeff_add, coeff_C_mul, coeff_X_pow, coeff_one]
  · simp
  · intro x y hx hy h₁ h₂
    simp [h₁,h₂]
  · intro r x hx h
    simp [Algebra.smul_def, mul_coeff_one, hcoeff, h, mul_coeff_zero]

theorem prod_U (x y c : R)
    (hx : algebraMap R (Polynomial ℚ) x = X ^ 2)
    (hy : algebraMap R (Polynomial ℚ) y = X ^ 3)
    (hc : algebraMap R (Polynomial ℚ) c = C (1/2 : ℚ)) :
    U (R := R) 1 * U (-1) = 1 := by
  classical
  have h1 : (1 + C (1 : ℚ) * X) ∈ U (R := R) 1 := Submodule.subset_span (by simp)
  have h2 : (1 + C (-1 : ℚ) * X) ∈ U (R := R) (-1) := Submodule.subset_span (by simp)
  have h3 : (X : Polynomial ℚ)^2 ∈ U (R := R) 1 := Submodule.subset_span (by simp)
  have h4 : (X : Polynomial ℚ)^2 ∈ U (R := R) (-1) := Submodule.subset_span (by simp)
  apply le_antisymm
  · rw [U, U, Submodule.span_mul_span, Submodule.span_le]
    rintro z ⟨a,ha,b,hb,rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Submodule.mem_one.mpr ⟨1-x, by simp [map_sub,hx]; ring⟩
    · exact Submodule.mem_one.mpr ⟨x+y, by simp [map_add,hx,hy]; ring⟩
    · exact Submodule.mem_one.mpr ⟨x-y, by simp [map_sub,hx,hy]; ring⟩
    · exact Submodule.mem_one.mpr ⟨x*x, by simp [map_mul,hx] <;> ring⟩
  · apply Submodule.one_le.mpr
    have a := Submodule.mul_mem_mul h1 h2
    have b := Submodule.mul_mem_mul h1 h4
    have d := Submodule.mul_mem_mul h3 h2
    have e := (U (R := R) 1 * U (-1)).smul_mem c ((U 1 * U (-1)).add_mem b d)
    have ee := (U (R := R) 1 * U (-1)).add_mem a e
    convert ee using 1
    simp [Algebra.smul_def,hc]
    have hhalf : C (1/2 : ℚ) * (2 : Polynomial ℚ) = 1 := by
      change C (1/2 : ℚ) * C 2 = 1
      rw [← map_mul]
      norm_num
    simp only [one_div] at hhalf ⊢
    linear_combination -(X : Polynomial ℚ)^2 * hhalf

theorem pic_nontrivial_aux [FaithfulSMul R (Polynomial ℚ)]
    (hcoeff : ∀ r : R, (algebraMap R (Polynomial ℚ) r).coeff 1 = 0)
    (x y c : R)
    (hx : algebraMap R (Polynomial ℚ) x = X ^ 2)
    (hy : algebraMap R (Polynomial ℚ) y = X ^ 3)
    (hc : algebraMap R (Polynomial ℚ) c = C (1/2 : ℚ)) :
    ∃ m : Pic R, m ≠ 1 := by
  let u : (Submodule R (Polynomial ℚ))ˣ := Units.mkOfMulEqOne _ _ (prod_U x y c hx hy hc)
  refine ⟨Submodule.unitsToPic R (Polynomial ℚ) u, ?_⟩
  intro he
  have hk : u ∈ (Submodule.unitsToPic R (Polynomial ℚ)).ker := he
  rw [Submodule.ker_unitsToPic] at hk
  obtain ⟨v,hv⟩ := hk
  have hv' : Submodule.span R {(v : Polynomial ℚ)} = U (R := R) 1 := congrArg Units.val hv
  have hm : (v : Polynomial ℚ) ∈ U (R := R) 1 := hv' ▸ Submodule.subset_span (by simp)
  have hc' := mem_U hcoeff _ hm
  obtain ⟨r,hr,heq⟩ := Polynomial.isUnit_iff.mp v.isUnit
  rw [← heq] at hc'
  simp at hc'
  exact hr.ne_zero hc'.symm

end

theorem pic_nontrivial_gen {R : Type} [CommRing R] (ff : R →+* Polynomial ℚ)
    (hi : Function.Injective ff) (hcoeff : ∀ r, (ff r).coeff 1 = 0)
    (x y c : R) (hx : ff x = X ^ 2) (hy : ff y = X ^ 3) (hc : ff c = C (1/2 : ℚ)) :
    ∃ m : Pic R, m ≠ 1 := by
  letI : Algebra R (Polynomial ℚ) := ff.toAlgebra
  letI : FaithfulSMul R (Polynomial ℚ) :=
    (faithfulSMul_iff_algebraMap_injective R (Polynomial ℚ)).mpr hi
  exact pic_nontrivial_aux hcoeff x y c hx hy hc

theorem pic_nontrivial : ∃ m : Pic Fib, m ≠ 1 := by
  refine pic_nontrivial_gen f f_inj f_coeff
    (Ideal.Quotient.mk (Ideal.span {tt}) (C (X : Polynomial ℚ))) (Ideal.Quotient.mk (Ideal.span {tt}) (X : B))
    (Ideal.Quotient.mk _ (C (C (1/2 : ℚ)))) ?_ ?_ ?_ <;> simp

end OMA.P_mo_223769

open OMA.P_mo_223769

theorem OMA.solution : type_of% @OMA.S_mo_223769.main := by
  obtain ⟨m,hm⟩ := pic_nontrivial
  refine ⟨m, ?_⟩
  intro g hg Bg _ _ _ φ hφ N
  have hne : aeval tt g ≠ 0 := by
    intro hz
    have H := IsLocalization.Away.algebraMap_isUnit (S := Bg) (aeval tt g)
    rw [hz, map_zero] at H
    have hz' : (0 : Bg) = 1 := by simpa using H
    have := congrArg (fun b => f (φ b)) hz'
    simpa using this
  letI : IsDomain Bg := IsLocalization.Away.isDomain Bg hne
  letI : UniqueFactorizationMonoid Bg := UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (aeval tt g)) Bg
  have he : N = 1 := Subsingleton.elim .. 
  rw [he, map_one]
  exact Ne.symm hm
