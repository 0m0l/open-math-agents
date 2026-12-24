import OMAStatements.S_mo_272925
import Mathlib

namespace OMA_H_S
open OMA.S_mo_272925

abbrev T := AddSubgroup.zmultiples (1 : ℚ)

instance : Countable QmodZ := Quotient.countable

lemma mem_T (q : ℚ) : q ∈ T ↔ ∃ k : ℤ, (k:ℚ) = q := by
  simp [T, AddSubgroup.mem_zmultiples_iff]

noncomputable def phi (m : ℕ) (hm : 0 < m) : ZMod m →+ QmodZ :=
  ZMod.lift m ⟨(QuotientAddGroup.mk' T).comp ((AddMonoidHom.mulRight ((m:ℚ)⁻¹)).comp (Int.castAddHom ℚ)), by
    have : (m:ℚ) ≠ 0 := by positivity
    simp only [AddMonoidHom.comp_apply, Int.coe_castAddHom, AddMonoidHom.coe_mulRight, Int.cast_natCast]
    rw [mul_inv_cancel₀ this]
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples 1)⟩

lemma phi_int (m : ℕ) (hm : 0 < m) (k : ℤ) : phi m hm (k : ZMod m) = ((k * (m:ℚ)⁻¹ : ℚ) : QmodZ) := by
  unfold phi
  rw [ZMod.lift_coe]
  rfl

lemma phi_inj (m : ℕ) (hm : 0 < m) : Function.Injective (phi m hm) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  rw [phi_int] at ha
  obtain ⟨j, hj⟩ := (mem_T _).1 ((QuotientAddGroup.eq_zero_iff _).1 ha)
  have h0 : (m:ℚ) ≠ 0 := by positivity
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨j, ?_⟩
  have : (k:ℚ) = (m:ℚ) * j := by rw [hj]; field_simp
  exact_mod_cast this

lemma phi_tor (m : ℕ) (hm : 0 < m) (a : ZMod m) : m • phi m hm a = 0 := by
  rw [← map_nsmul]; simp

lemma phi_surj (m : ℕ) (hm : 0 < m) (x : QmodZ) (hx : m • x = 0) : ∃ a, phi m hm a = x := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  have : ((m • q : ℚ) : QmodZ) = 0 := hx
  obtain ⟨j, hj⟩ := (mem_T _).1 ((QuotientAddGroup.eq_zero_iff _).1 this)
  refine ⟨(j : ZMod m), ?_⟩
  have h0 : (m:ℚ) ≠ 0 := by positivity
  rw [phi_int]
  congr 1
  rw [hj, nsmul_eq_mul]; field_simp

noncomputable def eqv (n m : ℕ) (hm : 0 < m) : (Fin n → ZMod m) ≃+ ↥(torsionSub (Fin n → QmodZ) m) := by
  let f : (Fin n → ZMod m) →+ ↥(torsionSub (Fin n → QmodZ) m) :=
    { toFun := fun a => ⟨fun i => phi m hm (a i), by
        change m • (fun i => phi m hm (a i)) = 0
        funext i; exact phi_tor m hm _⟩
      map_zero' := by ext i; simp
      map_add' := fun a b => by ext i; simp }
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    funext i
    exact phi_inj m hm (congrFun (congrArg Subtype.val h) i)
  · rintro ⟨x, hx⟩
    have : ∀ i, ∃ a, phi m hm a = x i := fun i => phi_surj m hm _ (congrFun hx i)
    choose a ha using this
    exact ⟨a, Subtype.ext (funext ha)⟩

lemma inf (n : ℕ) (hn : 1 ≤ n) : Infinite (Fin n → QmodZ) := by
  have : Infinite QmodZ := by
    refine Infinite.of_injective (fun k : ℕ => ((((k:ℚ)+2)⁻¹ : ℚ) : QmodZ)) ?_
    intro a b h
    have h' := QuotientAddGroup.eq.1 h
    obtain ⟨j, hj⟩ := (mem_T _).1 h'
    have key : ∀ c : ℕ, 0 < ((c:ℚ)+2)⁻¹ ∧ ((c:ℚ)+2)⁻¹ < 1 := fun c => by
      have : (0:ℚ) ≤ c := Nat.cast_nonneg c
      exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩
    have h1 : (-1:ℚ) < j := by rw [hj]; linarith [(key a).2, (key b).1]
    have h2 : (j:ℚ) < 1 := by rw [hj]; linarith [(key b).2, (key a).1]
    have h3 : (-1:ℤ) < j := by exact_mod_cast h1
    have h4 : j < 1 := by exact_mod_cast h2
    have : j = 0 := by omega
    subst this
    have : ((a:ℚ)+2)⁻¹ = ((b:ℚ)+2)⁻¹ := by push_cast at hj; linarith
    have := inv_injective this
    exact_mod_cast (add_right_cancel this)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  infer_instance

lemma alg (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] :
    Finite (A →ₐ[ℂ] ℂ) ∨ ¬ Countable (A →ₐ[ℂ] ℂ) := by
  by_cases hfin : Finite (A →ₐ[ℂ] ℂ)
  · exact Or.inl hfin
  right
  intro hc
  have hinf : Infinite (A →ₐ[ℂ] ℂ) := not_finite_iff_infinite.1 hfin
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℂ A).FG)
  -- some generator takes infinitely many values
  have : ∃ a ∈ s, (Set.range (fun p : A →ₐ[ℂ] ℂ => p a)).Infinite := by
    by_contra h
    push Not at h
    apply hfin
    have : ∀ a : s, Finite (Set.range (fun p : A →ₐ[ℂ] ℂ => p a)) := fun a => (h a a.2).to_subtype
    refine Finite.of_injective (fun p : A →ₐ[ℂ] ℂ => fun a : s =>
      (⟨p a, p, rfl⟩ : Set.range (fun p : A →ₐ[ℂ] ℂ => p a))) ?_
    intro p q hpq
    apply AlgHom.ext_of_adjoin_eq_top hs
    intro x hx
    exact congrArg Subtype.val (congrFun hpq ⟨x, hx⟩)
  obtain ⟨a, -, ha⟩ := this
  -- a is transcendental
  have htr : Function.Injective (Polynomial.aeval (R := ℂ) a) := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    by_contra h0
    apply ha
    refine (P.roots.toFinset.finite_toSet).subset ?_
    rintro _ ⟨p, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots h0, Polynomial.IsRoot.def]
    have := congrArg p hP
    rw [← Polynomial.aeval_algHom_apply, map_zero] at this
    simpa using this
  -- every t outside a countable set is a value
  have hU : {t : ℂ | IsUnit (a - algebraMap ℂ A t)}.Countable := by
    let S := {t : ℂ | IsUnit (a - algebraMap ℂ A t)}
    let u : S → A := fun t => ↑(t.2.unit⁻¹)
    have hu : ∀ t : S, (a - algebraMap ℂ A t.1) * u t = 1 := fun t => t.2.mul_val_inv
    have li : LinearIndependent ℂ u := by
      classical
      rw [linearIndependent_iff']
      intro F c hsum i hi
      let P : Polynomial ℂ := ∑ j ∈ F, Polynomial.C (c j) * ∏ k ∈ F.erase j, (Polynomial.X - Polynomial.C k.1)
      have hP : Polynomial.aeval a P = 0 := by
        have : Polynomial.aeval a P = (∏ k ∈ F, (a - algebraMap ℂ A k.1)) * ∑ j ∈ F, c j • u j := by
          simp only [P, map_sum, map_mul, map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [← Finset.mul_prod_erase F _ hj, Algebra.smul_def]
          linear_combination (-(algebraMap ℂ A (c j) * ∏ k ∈ F.erase j, (a - algebraMap ℂ A k.1))) * hu j
        rw [this, hsum, mul_zero]
      have P0 : P = 0 := htr (by rw [hP, map_zero])
      have := congrArg (Polynomial.eval i.1) P0
      simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_zero] at this
      rw [Finset.sum_eq_single i] at this
      · refine (mul_eq_zero.1 this).resolve_right (Finset.prod_ne_zero_iff.2 (fun k hk => sub_ne_zero.2 ?_))
        exact fun h => (Finset.mem_erase.1 hk).1 (Subtype.ext h.symm)
      · intro j _ hji
        rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hji.symm, hi⟩) (sub_self _), mul_zero]
      · exact fun h => absurd hi h
    have hr : Module.rank ℂ A ≤ Cardinal.aleph0 := by
      obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (inferInstance : Algebra.FiniteType ℂ A)
      have h2 := LinearMap.lift_rank_le_of_surjective f.toLinearMap hf
      have h3 : Module.rank ℂ (MvPolynomial (Fin n) ℂ) ≤ Cardinal.aleph0 := by
        rw [← (MvPolynomial.basisMonomials (Fin n) ℂ).mk_eq_rank'']
        exact Cardinal.mk_le_aleph0
      have h4 := h2.trans (Cardinal.lift_le.2 h3)
      simpa using h4
    have := li.cardinal_lift_le_rank
    have h5 := this.trans (Cardinal.lift_le.2 hr)
    rw [Cardinal.lift_aleph0, Cardinal.lift_le_aleph0, Cardinal.le_aleph0_iff_set_countable] at h5
    exact h5
  have key : ∀ t : ℂ, ¬ IsUnit (a - algebraMap ℂ A t) → ∃ p : A →ₐ[ℂ] ℂ, p a = t := by
    intro t ht
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {a - algebraMap ℂ A t})
      (fun h => ht (Ideal.span_singleton_eq_top.1 h))
    letI := Ideal.Quotient.field M
    have : Module.Finite ℂ (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ M)
    let e : ℂ ≃ₐ[ℂ] (A ⧸ M) := AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ M))
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ M), ?_⟩
    change e.symm (Ideal.Quotient.mk M a) = t
    rw [AlgEquiv.symm_apply_eq]
    change Ideal.Quotient.mk M a = Ideal.Quotient.mk M (algebraMap ℂ A t)
    exact Ideal.Quotient.eq.2 (hle (Ideal.mem_span_singleton_self _))
  have hbad : (Set.univ : Set ℂ).Countable := by
    have : (Set.univ : Set ℂ) ⊆ Set.range (fun p : A →ₐ[ℂ] ℂ => p a) ∪ {t : ℂ | IsUnit (a - algebraMap ℂ A t)} := by
      intro t _
      by_cases h : IsUnit (a - algebraMap ℂ A t)
      · right; exact h
      · left; exact key t h
    exact ((Set.countable_range _).union hU).mono this
  exact Cardinal.not_countable_real ((hbad.preimage Complex.ofReal_injective).mono (fun x _ => Set.mem_univ _))

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_272925.main := by
  refine ⟨fun n hn => ?_, fun A _ _ _ => OMA_H_S.alg A, ?_⟩
  · have hinf := OMA_H_S.inf n hn
    have hdiv : ∀ m : ℕ, 0 < m → ∀ x : Fin n → OMA.S_mo_272925.QmodZ, ∃ y : Fin n → OMA.S_mo_272925.QmodZ, m • y = x := by
      intro m hm x
      have : ∀ i, ∃ y : OMA.S_mo_272925.QmodZ, m • y = x i := fun i => by
        obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (x i)
        refine ⟨((q / m : ℚ) : OMA.S_mo_272925.QmodZ), ?_⟩
        rw [← hq, ← QuotientAddGroup.mk_nsmul]
        congr 1
        have : (m:ℚ) ≠ 0 := by positivity
        rw [nsmul_eq_mul]; field_simp
      choose y hy using this
      exact ⟨y, funext hy⟩
    refine ⟨hinf, inferInstance, hdiv, fun m hm => ?_, ?_⟩
    · refine ⟨⟨(OMA_H_S.eqv n m hm).symm⟩, ?_⟩
      have : NeZero m := ⟨hm.ne'⟩
      change Nat.card ↥(OMA.S_mo_272925.torsionSub (Fin n → OMA.S_mo_272925.QmodZ) m) = m ^ n
      rw [← Nat.card_congr (OMA_H_S.eqv n m hm).toEquiv]
      simp [Nat.card_eq_fintype_card]
    · intro hfg
      have htor : Module.IsTorsion ℤ (Fin n → OMA.S_mo_272925.QmodZ) := by
        intro x
        have : ∀ q : OMA.S_mo_272925.QmodZ, ∃ d : ℕ, 0 < d ∧ d • q = 0 := fun q => by
          obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective q
          refine ⟨r.den, r.den_pos, ?_⟩
          rw [← QuotientAddGroup.mk_nsmul]
          refine (QuotientAddGroup.eq_zero_iff _).2 ((OMA_H_S.mem_T _).2 ⟨r.num, ?_⟩)
          rw [nsmul_eq_mul, mul_comm, Rat.mul_den_eq_num]
        choose d hd h0 using this
        have hD : (∏ i, d (x i)) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => (hd _).ne')
        refine ⟨⟨((∏ i, d (x i) : ℕ) : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hD)⟩, ?_⟩
        change ((∏ i, d (x i) : ℕ) : ℤ) • x = 0
        rw [natCast_zsmul]
        funext i
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => d (x i)) (Finset.mem_univ i)
        rw [Pi.smul_apply, hc, mul_comm, mul_smul, h0, smul_zero]
        rfl
      have : Finite (Fin n → OMA.S_mo_272925.QmodZ) := Module.finite_of_fg_torsion _ htor
      exact not_finite (Fin n → OMA.S_mo_272925.QmodZ)
  · intro n k hn A _ _ _ S f hsurj hinj
    refine ⟨fun e => ?_⟩
    have := OMA_H_S.inf n hn
    have : Infinite S := e.symm.infinite_iff.1 inferInstance
    have : Countable S := e.countable_iff.2 inferInstance
    have : ∀ i, Finite (A i →ₐ[ℂ] ℂ) := fun i =>
      (OMA_H_S.alg (A i)).resolve_right (not_not_intro (hinj i).countable)
    have : Finite S := Finite.of_surjective (fun x : Σ i, (A i →ₐ[ℂ] ℂ) => f x.1 x.2) (fun s => by
      obtain ⟨i, p, h⟩ := hsurj s
      exact ⟨⟨i, p⟩, h⟩)
    exact not_finite S
