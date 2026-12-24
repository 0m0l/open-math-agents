import OMAStatements.S_mo_48509
import Mathlib
-- Credit: @pankajarm

namespace T5

theorem trace_eq_of_comm {F M N : Type*} [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] (e : M ≃ₗ[F] N) (f : M →ₗ[F] M) (g : N →ₗ[F] N)
    (h : ∀ a, e (f a) = g (e a)) : LinearMap.trace F M f = LinearMap.trace F N g := by
  rw [← LinearMap.trace_conj' f e]
  congr 1
  ext b
  simp [LinearEquiv.conj_apply, h]

open Ideal

open Module.Basis in
theorem trace_add_quot {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [Module.Finite R V] [Module.Free R V]
    (W : Submodule R V) [Module.Free R W] [Module.Finite R W] [Module.Free R (V ⧸ W)]
    [Module.Finite R (V ⧸ W)]
    (e : V →ₗ[R] V) (he : W ≤ W.comap e) :
    LinearMap.trace R V e = LinearMap.trace R W (e.restrict he) + LinearMap.trace R (V ⧸ W) (W.mapQ W e he) := by
  classical
  let m := Module.Free.ChooseBasisIndex R W
  let bW : Module.Basis m R W := Module.Free.chooseBasis R W
  let n := Module.Free.ChooseBasisIndex R (V ⧸ W)
  let bQ : Module.Basis n R (V ⧸ W) := Module.Free.chooseBasis R (V ⧸ W)
  let b := sumQuot bW bQ
  let A : Matrix m m R := LinearMap.toMatrix bW bW (e.restrict he)
  let B : Matrix m n R := Matrix.of fun i l ↦
    ((sumQuot bW bQ).repr (e ((sumQuot bW bQ) (Sum.inr l)))) (Sum.inl i)
  let D : Matrix n n R := LinearMap.toMatrix bQ bQ (W.mapQ W e he)
  suffices LinearMap.toMatrix b b e = Matrix.fromBlocks A B 0 D by
    rw [LinearMap.trace_eq_matrix_trace R b, this, LinearMap.trace_eq_matrix_trace R bW,
      LinearMap.trace_eq_matrix_trace R bQ]
    simp only [Matrix.trace, Fintype.sum_sum_type, Matrix.diag_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂, A, D]
  ext u v
  cases u with
  | inl i =>
    cases v with
    | inl k =>
      simp only [b, sumQuot_inl, Matrix.fromBlocks_apply₁₁, A, LinearMap.toMatrix_apply]
      apply sumQuot_repr_inl_of_mem
    | inr l => simp [b, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, B]
  | inr j =>
    cases v with
    | inl k =>
      suffices W.mkQ (e (bW k)) = 0 by simp [LinearMap.toMatrix_apply, b, this]
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact he (Submodule.coe_mem (bW k))
    | inr l =>
      simp only [LinearMap.toMatrix_apply, sumQuot_repr_inr,
        Matrix.fromBlocks_apply₂₂, b, D]
      rw [← sumQuot_inr bW bQ l, W.mapQ_apply]
      simp


variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S]
  (p : Ideal R) (P : Ideal S)

noncomputable def gV [NeZero (p.ramificationIdx' P)] (i : ℕ) (x : S) :
    (P ^ i).map (Ideal.Quotient.mk (P ^ p.ramificationIdx' P)) →ₗ[R ⧸ p]
      (P ^ i).map (Ideal.Quotient.mk (P ^ p.ramificationIdx' P)) :=
  (LinearMap.lsmul (S ⧸ P ^ p.ramificationIdx' P) _ (Ideal.Quotient.mk _ x)).restrictScalars (R ⧸ p)

theorem gV_apply [NeZero (p.ramificationIdx' P)] (i : ℕ) (x : S)
    (v : (P ^ i).map (Ideal.Quotient.mk (P ^ p.ramificationIdx' P))) :
    ((gV p P i x v : _) : S ⧸ P ^ p.ramificationIdx' P) = Ideal.Quotient.mk (P ^ p.ramificationIdx' P) x * v := rfl

theorem step [IsDedekindDomain S] [p.IsMaximal] [P.IsPrime] [P.LiesOver p] (hP0 : P ≠ ⊥)
    [NeZero (p.ramificationIdx' P)] [Module.Finite R S] (x : S) {i : ℕ}
    (hi : i < p.ramificationIdx' P) :
    LinearMap.trace (R ⧸ p) _ (gV p P i x) = LinearMap.trace (R ⧸ p) _ (gV p P (i+1) x) +
      Algebra.trace (R ⧸ p) (S ⧸ P) (Ideal.Quotient.mk P x) := by
  letI := Ideal.Quotient.field p
  have : IsScalarTower R (R ⧸ p) (S ⧸ P ^ p.ramificationIdx' P) := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite (R ⧸ p) (S ⧸ P ^ p.ramificationIdx' P) :=
    Module.Finite.of_restrictScalars_finite R _ _
  have : IsNoetherian (R ⧸ p) (S ⧸ P ^ p.ramificationIdx' P) := inferInstance
  have hfin : ∀ j : ℕ, Module.Finite (R ⧸ p) ((P ^ j).map (Ideal.Quotient.mk (P ^ p.ramificationIdx' P))) :=
    fun j => Module.Finite.of_injective
      ((Submodule.subtype _).restrictScalars (R ⧸ p)) Subtype.val_injective
  have := hfin i
  let W : Submodule (R ⧸ p) _ := LinearMap.range (Ideal.powQuotSuccInclusion p P i)
  have he : W ≤ W.comap (gV p P i x) := by
    rintro _ ⟨w, rfl⟩
    exact ⟨gV p P (i+1) x w, rfl⟩
  rw [trace_add_quot W (gV p P i x) he]
  congr 1
  · symm
    refine trace_eq_of_comm (LinearEquiv.ofInjective _ (Ideal.powQuotSuccInclusion_injective p P i)) _ _ ?_
    intro a
    rfl
  · obtain ⟨a, a_mem, a_notMem⟩ := SetLike.exists_of_lt
      (Ideal.pow_right_strictAnti P hP0 (Ideal.IsPrime.ne_top inferInstance) (le_refl i.succ))
    symm
    refine trace_eq_of_comm (LinearEquiv.ofBijective
      (Ideal.quotientToQuotientRangePowQuotSucc p P a_mem)
      ⟨Ideal.quotientToQuotientRangePowQuotSucc_injective p P hi a_mem a_notMem,
       Ideal.quotientToQuotientRangePowQuotSucc_surjective p P hP0 hi a_mem a_notMem⟩) _ _ ?_
    intro y
    induction y using Submodule.Quotient.induction_on with
    | H y =>
    change Ideal.quotientToQuotientRangePowQuotSucc p P a_mem (Submodule.Quotient.mk (x * y)) =
      W.mapQ W (gV p P i x) he
        (Ideal.quotientToQuotientRangePowQuotSucc p P a_mem (Submodule.Quotient.mk y))
    rw [Ideal.quotientToQuotientRangePowQuotSucc_mk, Ideal.quotientToQuotientRangePowQuotSucc_mk,
      Submodule.mapQ_apply]
    congr 1
    apply Subtype.ext
    rw [gV_apply]
    simp only [map_mul]
    ring

theorem traceC [IsDedekindDomain S] [p.IsMaximal] [P.IsPrime] [P.LiesOver p] (hP0 : P ≠ ⊥)
    [NeZero (p.ramificationIdx' P)] [Module.Finite R S] (x : S) :
    Algebra.trace (R ⧸ p) (S ⧸ P ^ p.ramificationIdx' P) (Ideal.Quotient.mk _ x) =
      p.ramificationIdx' P • Algebra.trace (R ⧸ p) (S ⧸ P) (Ideal.Quotient.mk P x) := by
  letI := Ideal.Quotient.field p
  have aux : ∀ j, j ≤ p.ramificationIdx' P → LinearMap.trace (R ⧸ p) _ (gV p P (p.ramificationIdx' P - j) x) =
      j • Algebra.trace (R ⧸ p) (S ⧸ P) (Ideal.Quotient.mk P x) := by
    intro j
    induction j with
    | zero =>
      intro _
      have : Subsingleton ((P ^ (p.ramificationIdx' P - 0)).map (Ideal.Quotient.mk (P ^ p.ramificationIdx' P))) := by
        rw [Nat.sub_zero, Ideal.map_quotient_self]
        infer_instance
      have h0 : gV p P (p.ramificationIdx' P - 0) x = 0 := by
        ext v
        exact congrArg Subtype.val (Subsingleton.elim _ _)
      rw [h0, map_zero, zero_smul]
    | succ j ih =>
      intro hj
      have hi : p.ramificationIdx' P - (j + 1) < p.ramificationIdx' P := by omega
      have h1 : p.ramificationIdx' P - (j + 1) + 1 = p.ramificationIdx' P - j := by omega
      rw [step p P hP0 x hi, h1, ih (by omega), succ_nsmul]
  have h := aux _ le_rfl
  rw [Nat.sub_self] at h
  rw [← h, Algebra.trace_apply]
  have : IsScalarTower R (R ⧸ p) (S ⧸ P ^ p.ramificationIdx' P) := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite (R ⧸ p) (S ⧸ P ^ p.ramificationIdx' P) :=
    Module.Finite.of_restrictScalars_finite R _ _
  symm
  refine trace_eq_of_comm (LinearEquiv.ofBijective
    ((Submodule.subtype _).restrictScalars (R ⧸ p)) ⟨Subtype.val_injective, ?_⟩) _ _ ?_
  · intro z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨⟨_, Ideal.mem_map_of_mem _ (by simp)⟩, rfl⟩
  · intro v
    rfl

theorem trace_pi' {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)] [∀ i, FiniteDimensional F (M i)]
    (f : ∀ i, M i →ₗ[F] M i) :
    LinearMap.trace F (∀ i, M i) (LinearMap.pi (fun i => (f i).comp (LinearMap.proj i))) =
      ∑ i, LinearMap.trace F (M i) (f i) := by
  let b := fun i => Module.finBasis F (M i)
  rw [LinearMap.trace_eq_matrix_trace F (Pi.basis b)]
  simp_rw [LinearMap.trace_eq_matrix_trace F (b _)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp [Pi.basis_apply, Pi.basis_repr]

open UniqueFactorizationMonoid in
theorem traceSum [IsDedekindDomain S] [p.IsMaximal] [Module.Finite R S]
    (hp : Ideal.map (algebraMap R S) p ≠ ⊥) (x : S) :
    Algebra.trace (R ⧸ p) (S ⧸ p.map (algebraMap R S)) (Ideal.Quotient.mk _ x) =
      ∑ Q : (factors (p.map (algebraMap R S))).toFinset,
        Algebra.trace (R ⧸ p) (S ⧸ (Q : Ideal S) ^ p.ramificationIdx' Q.1) (Ideal.Quotient.mk _ x) := by
  classical
  letI := Ideal.Quotient.field p
  rw [Algebra.trace_apply]
  rw [trace_eq_of_comm (Ideal.Factors.piQuotientLinearEquiv S p hp) _
    (LinearMap.pi (fun Q => (Algebra.lmul (R ⧸ p) (S ⧸ (Q : Ideal S) ^ p.ramificationIdx' Q.1)
      (Ideal.Quotient.mk _ x)).comp (LinearMap.proj Q))) ?_]
  · rw [trace_pi']
    rfl
  · intro a
    change Ideal.Factors.piQuotientEquiv p hp (Ideal.Quotient.mk _ x * a) = _
    rw [map_mul, Ideal.Factors.piQuotientEquiv_mk]
    rfl

theorem reduceA (R : Type*) (S : Type*) [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S] [Algebra R S] [Module.IsTorsionFree R S]
    [Module.Finite R S] :
    Function.Surjective (Algebra.intTrace R S) ↔
      ∀ p : Ideal R, ∀ _ : p.IsMaximal, ∃ x : S,
        Algebra.trace (R ⧸ p) (S ⧸ p.map (algebraMap R S))
          (Ideal.Quotient.mk (p.map (algebraMap R S)) x) ≠ 0 := by
  constructor
  · intro hs p hp
    obtain ⟨x, hx⟩ := hs 1
    refine ⟨x, ?_⟩
    rw [Algebra.trace_quotient_eq_of_isDedekindDomain, hx, map_one]
    exact one_ne_zero
  · intro H
    have htop : LinearMap.range (Algebra.intTrace R S) = ⊤ := by
      by_contra hne
      obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal (LinearMap.range (Algebra.intTrace R S)) hne
      obtain ⟨x, hx⟩ := H p hp
      apply hx
      rw [Algebra.trace_quotient_eq_of_isDedekindDomain, Ideal.Quotient.eq_zero_iff_mem]
      exact hle ⟨x, rfl⟩
    intro y
    have : y ∈ LinearMap.range (Algebra.intTrace R S) := htop ▸ Submodule.mem_top
    exact this



open UniqueFactorizationMonoid in
theorem perP (R : Type*) (S : Type*) [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S] [Algebra R S] [Module.IsTorsionFree R S]
    [Module.Finite R S] (p : Ideal R) [p.IsMaximal] (hp0 : p ≠ ⊥) :
    (∃ x : S, Algebra.trace (R ⧸ p) (S ⧸ p.map (algebraMap R S))
          (Ideal.Quotient.mk (p.map (algebraMap R S)) x) ≠ 0) ↔
      ∃ P : Ideal S, ∃ (_ : P.IsPrime) (_ : P.LiesOver p),
          ¬ ringChar (R ⧸ p) ∣ P.ramificationIdx R ∧ Algebra.IsSeparable (R ⧸ p) (S ⧸ P) := by
  classical
  letI := Ideal.Quotient.field p
  have hp : Ideal.map (algebraMap R S) p ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hp0
  constructor
  · rintro ⟨x, hx⟩
    rw [traceSum p hp x] at hx
    obtain ⟨Q, -, hQ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    have hQ0 := Ideal.Factors.ne_bot p Q
    haveI := Ideal.Factors.isPrime p Q
    haveI := Ideal.Factors.liesOver p Q
    haveI := Ideal.Factors.fact_ramificationIdx_neZero p Q
    rw [traceC p Q.1 hQ0 x, nsmul_eq_mul] at hQ
    refine ⟨Q.1, inferInstance, inferInstance, ?_, ?_⟩
    · rw [← Ideal.ramificationIdx'_eq_ramificationIdx p Q.1 hp0, ← ringChar.spec]
      exact left_ne_zero_of_mul hQ
    · by_contra H
      haveI : (Q.1 : Ideal S).IsMaximal := Ideal.IsPrime.isMaximal inferInstance hQ0
      letI := Ideal.Quotient.field (Q.1 : Ideal S)
      apply right_ne_zero_of_mul hQ
      rw [Algebra.trace_eq_zero_of_not_isSeparable H]
      rfl
  · rintro ⟨P, hPp, hPl, hchar, hsep⟩
    have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P
    have hdvd : P ∣ p.map (algebraMap R S) :=
      Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mpr (Ideal.over_def P p).le)
    obtain ⟨P', hP'mem, hassoc⟩ := exists_mem_factors_of_dvd hp
      (Ideal.prime_of_isPrime hP0 hPp).irreducible hdvd
    rw [associated_iff_eq] at hassoc
    subst hassoc
    let Q : (factors (p.map (algebraMap R S))).toFinset := ⟨P, Multiset.mem_toFinset.mpr hP'mem⟩
    haveI := Ideal.Factors.fact_ramificationIdx_neZero p Q
    haveI : P.IsMaximal := Ideal.IsPrime.isMaximal hPp hP0
    letI := Ideal.Quotient.field P
    have : Module.Finite (R ⧸ p) (S ⧸ P) := Module.Finite.of_restrictScalars_finite R _ _
    obtain ⟨y, hy⟩ : ∃ y, Algebra.trace (R ⧸ p) (S ⧸ P) y ≠ 0 := by
      simpa [LinearMap.ext_iff] using Algebra.trace_ne_zero (R ⧸ p) (S ⧸ P)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective ((Ideal.Factors.piQuotientEquiv p hp).symm
      (Pi.single (M := fun Q' : (factors (p.map (algebraMap R S))).toFinset =>
        S ⧸ (Q' : Ideal S) ^ p.ramificationIdx' Q'.1) Q (Ideal.Quotient.mk _ y)))
    have hx' : ∀ Q' : (factors (p.map (algebraMap R S))).toFinset, Ideal.Quotient.mk ((Q' : Ideal S) ^ p.ramificationIdx' Q'.1) x =
        Pi.single (M := fun Q' : (factors (p.map (algebraMap R S))).toFinset =>
          S ⧸ (Q' : Ideal S) ^ p.ramificationIdx' Q'.1) Q (Ideal.Quotient.mk _ y) Q' := by
      intro Q'
      have := congrFun (congrArg (Ideal.Factors.piQuotientEquiv p hp) hx) Q'
      rw [RingEquiv.apply_symm_apply, Ideal.Factors.piQuotientEquiv_mk] at this
      exact this
    refine ⟨x, ?_⟩
    rw [traceSum p hp x, Finset.sum_eq_single Q]
    · rw [hx' Q, Pi.single_eq_same]
      have := traceC p P hP0 y
      rw [this, nsmul_eq_mul]
      refine mul_ne_zero ?_ hy
      rw [Ne, ringChar.spec, Ideal.ramificationIdx'_eq_ramificationIdx p P hp0]
      exact hchar
    · intro Q' _ hne
      rw [hx' Q', Pi.single_eq_of_ne hne, map_zero]
    · intro h
      exact absurd (Finset.mem_univ Q) h

end T5

theorem OMA.solution : type_of% @OMA.S_mo_48509.main := by
  intro R S K L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hR
  rw [T5.reduceA R S]
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  have hp0 : p ≠ ⊥ := by
    rintro rfl
    exact hR ((Ring.isField_iff_maximal_bot).mpr hp)
  exact T5.perP R S p hp0
