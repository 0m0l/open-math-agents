import OMAStatements.S_mo_308935

open OMA.S_mo_308935 MvPolynomial

private theorem independent_generators {K R : Type} [Field K] [CommRing R]
    (e : R →+* TrivSqZeroExt K (K × K)) (a b f : R)
    (ha : e a = TrivSqZeroExt.inr (1, 0)) (hb : e b = TrivSqZeroExt.inr (0, 1)) :
    Ideal.span {a, b} ≠ Ideal.span {f} := by
  intro h
  let p := (TrivSqZeroExt.fstHom K K (K × K)).toRingHom.comp e
  have hp : Ideal.span {a, b} ≤ RingHom.ker p := by
    apply Ideal.span_le.2
    intro x hx
    rcases Set.mem_insert_iff.mp hx with hx | hx
    · change (e x).fst = 0
      simp [hx, ha]
    · rw [Set.mem_singleton_iff] at hx
      subst x
      change (e b).fst = 0
      simp [hb]
  have hf : (e f).fst = 0 := hp (h.symm ▸ Ideal.subset_span (Set.mem_singleton f))
  have ham : a ∈ Ideal.span {f} :=
    h ▸ Ideal.subset_span (Set.mem_insert a _)
  have hbm : b ∈ Ideal.span {f} :=
    h ▸ Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton b))
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp ham
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hbm
  have hr' := congrArg (fun x => (e x).snd) hr
  have hs' := congrArg (fun x => (e x).snd) hs
  simp only [map_mul, TrivSqZeroExt.snd_mul, hf, MulOpposite.op_zero, zero_smul, add_zero, ha, hb, TrivSqZeroExt.snd_inr] at hr' hs'
  have hr1 := congrArg Prod.fst hr'
  have hr2 := congrArg Prod.snd hr'
  have hs2 := congrArg Prod.snd hs'
  simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hr1 hr2 hs2
  rcases hr2 with hz | hz
  · simp [hz] at hr1
  · simp [hz] at hs2

private noncomputable def tangentEval (K : Type) [Field K] :
    MvPolynomial (Fin 4) K →+* TrivSqZeroExt K (K × K) :=
  eval₂Hom (algebraMap K _) (fun i =>
    if i.val = 0 then TrivSqZeroExt.inr (1, 0) else if i.val = 1 then TrivSqZeroExt.inr (0, 1) else 0)

private theorem tangent_diag (K : Type) [Field K] (F : MvPolynomial (Fin 4) K)
    (hF : tangentEval K F = 0) (f : MvPolynomial (Fin 4) K ⧸ Ideal.span {F}) :
    diagIdeal K F ≠ Ideal.span {f} := by
  let e := Ideal.Quotient.lift (Ideal.span {F}) (tangentEval K)
    (fun p hp => (Ideal.span_le.2 (Set.singleton_subset_iff.2 hF) hp :
      p ∈ RingHom.ker (tangentEval K)))
  apply independent_generators e
  · change tangentEval K (X 0) = _
    norm_num [tangentEval] <;> rfl
  · change tangentEval K (X 1) = _
    norm_num [tangentEval] <;> rfl


theorem OMA.solution : type_of% @OMA.S_mo_308935.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _
    refine ⟨by intros; ring, tangent_diag K _ ?_⟩
    norm_num [conifoldPoly, tangentEval, TrivSqZeroExt.inr_mul_inr, show (2 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 0 by decide]
  · intro K _
    refine ⟨by intros; ring, tangent_diag K _ ?_⟩
    norm_num [cuspProdPoly, tangentEval, pow_succ, mul_assoc, TrivSqZeroExt.inr_mul_inr, show (2 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 0 by decide]
  · intro K _ a b ha
    simp [mul_eq_zero, ha]
  · intro x b d hx hd
    simpa [hx] using hd
  · intro D c
    constructor <;> intro h <;> linarith
  · intro g
    constructor <;> rintro rfl <;> norm_num
