import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! The block quotient is a finite tensor product. Nullstellensatz gives enough
scalar evaluations to detect a nonzero pair in every factor and in their tensor product. -/

namespace OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2

open OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
open scoped TensorProduct

private noncomputable abbrev K := algebraicClosure ℚ ℂ

private noncomputable def relations {ι : Type} {m : ι → ℕ} (v : ∀ i, Fin (m i) → ℂ) :
    Ideal (MvPolynomial (Σ i, Fin (m i)) K) :=
  Ideal.span {P | ∃ (i : ι) (U : MvPolynomial (Fin (m i)) K),
    P = MvPolynomial.rename (Sigma.mk i) U ∧ MvPolynomial.aeval (v i) U = 0}


private def SeparatesPairs (K A : Type) [Field K] [CommRing A] [Algebra K A] : Prop :=
  ∀ x y : A, x ≠ 0 → y ≠ 0 → ∃ f : A →ₐ[K] K, f x ≠ 0 ∧ f y ≠ 0

private theorem separates_quotient {K σ : Type} [Field K] [IsAlgClosed K] [Finite σ]
    (I : Ideal (MvPolynomial σ K)) [I.IsPrime] :
    SeparatesPairs K (MvPolynomial σ K ⧸ I) := by
  intro x y hx hy
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hpq : P * Q ∉ I := by
    intro h
    exact (‹I.IsPrime›.mem_or_mem h).elim
      (fun h => hx (Ideal.Quotient.eq_zero_iff_mem.2 h))
      (fun h => hy (Ideal.Quotient.eq_zero_iff_mem.2 h))
  have hvan : P * Q ∉ MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K I) := by
    rwa [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hvan
  push Not at hvan
  obtain ⟨v, hv, hne⟩ := hvan
  let ev := MvPolynomial.aeval (R := K) v
  have he (R : MvPolynomial σ K) (hR : R ∈ I) : ev R = 0 :=
    (MvPolynomial.mem_zeroLocus_iff.1 hv) R hR
  let f := Ideal.Quotient.liftₐ I ev he
  have hprod : f (Ideal.Quotient.mk I P) * f (Ideal.Quotient.mk I Q) ≠ 0 := by
    change ev P * ev Q ≠ 0
    rw [← map_mul]
    exact hne
  exact ⟨f, left_ne_zero_of_mul hprod, right_ne_zero_of_mul hprod⟩

private theorem nonzero_coord {K A B : Type} [Field K]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {κ : Type} [DecidableEq κ] (b : Module.Basis κ K B) {t : A ⊗[K] B} (ht : t ≠ 0) :
    ∃ i, TensorProduct.equivFinsuppOfBasisRight b t i ≠ 0 := by
  by_contra h
  push Not at h
  apply ht
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  ext i
  simpa using h i

private theorem separates_tensor {K A B : Type} [Field K]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (ha : SeparatesPairs K A) (hb : SeparatesPairs K B) :
    SeparatesPairs K (A ⊗[K] B) := by
  classical
  intro x y hx hy
  let b := Module.Free.chooseBasis K B
  obtain ⟨i, hi⟩ := nonzero_coord b hx
  obtain ⟨j, hj⟩ := nonzero_coord b hy
  obtain ⟨f, hfx, hfy⟩ := ha _ _ hi hj
  let F : A ⊗[K] B →ₐ[K] B := Algebra.TensorProduct.lift
    ((Algebra.ofId K B).comp f) (AlgHom.id K B) (fun a b => Commute.all _ _)
  have hF (t : A ⊗[K] B) (i : Module.Free.ChooseBasisIndex K B) :
      b.repr (F t) i = f (TensorProduct.equivFinsuppOfBasisRight b t i) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
        rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
        simp [F, Algebra.smul_def, mul_comm]
        rw [mul_comm c, ← Algebra.smul_def]
        simp
    | add u v hu hv =>
        simp [hu, hv]
  have hnz (t : A ⊗[K] B) (i : Module.Free.ChooseBasisIndex K B)
      (h : f (TensorProduct.equivFinsuppOfBasisRight b t i) ≠ 0) : F t ≠ 0 := by
    intro hz
    exact h (by rw [← hF, hz]; simp)
  obtain ⟨g, hgx, hgy⟩ := hb (F x) (F y) (hnz x i hfx) (hnz y j hfy)
  exact ⟨g.comp F, hgx, hgy⟩

private noncomputable def familyHom {K ι B : Type} [Field K] [Fintype ι]
    {A : ι → Type} [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)]
    [CommRing B] [Algebra K B] (f : ∀ i, A i →ₐ[K] B) :
    (⨂[K] i, A i) →ₐ[K] B := by
  let l := (MultilinearMap.mkPiAlgebra K ι B).compLinearMap (fun i => (f i).toLinearMap)
  have hl (a : ∀ i, A i) : l a = ∏ i, f i (a i) := by
    simp [l, MultilinearMap.compLinearMap_apply]
  exact PiTensorProduct.liftAlgHom l (by simp [hl])
    (fun x y => by simp only [hl, Pi.mul_apply, map_mul, Finset.prod_mul_distrib])

private theorem familyHom_single {K ι B : Type} [Field K] [Fintype ι] [DecidableEq ι]
    {A : ι → Type} [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)]
    [CommRing B] [Algebra K B] (f : ∀ i, A i →ₐ[K] B) (i : ι) :
    (familyHom f).comp (PiTensorProduct.singleAlgHom i) = f i := by
  ext a
  change familyHom f (PiTensorProduct.tprod K (MonoidHom.mulSingle _ i a)) = f i a
  simp only [familyHom, PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, AlgHom.toLinearMap_apply]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

private noncomputable def optionEquiv {K ι : Type} [Field K] [Fintype ι]
    (A : Option ι → Type) [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)] :
    (A none ⊗[K] (⨂[K] i : ι, A (some i))) ≃ₐ[K] (⨂[K] i, A i) := by
  classical
  let T := ⨂[K] i : ι, A (some i)
  let U := ⨂[K] i, A i
  let l : A none →ₐ[K] A none ⊗[K] T := Algebra.TensorProduct.includeLeft
  let r : T →ₐ[K] A none ⊗[K] T := Algebra.TensorProduct.includeRight
  let s (i : ι) : A (some i) →ₐ[K] T :=
    PiTensorProduct.singleAlgHom (R := K) (A := fun i : ι => A (some i)) i
  let t (i : Option ι) : A i →ₐ[K] U := PiTensorProduct.singleAlgHom i
  let L := t none
  let R := familyHom (fun i : ι => t (some i))
  let F : A none ⊗[K] T →ₐ[K] U := Algebra.TensorProduct.lift L R (fun _ _ => Commute.all _ _)
  let gs : ∀ i : Option ι, A i →ₐ[K] A none ⊗[K] T
    | none => l
    | some i => r.comp (s i)
  let G := familyHom gs
  have hFₗ : F.comp l = L := by ext a; simp [F, l]
  have hFᵣ : F.comp r = R := by ext a; simp [F, r]
  have hG (i : Option ι) : G.comp (t i) = gs i := familyHom_single gs i
  have hRs (i : ι) : R.comp (s i) = t (some i) := familyHom_single _ _
  refine AlgEquiv.ofAlgHom F G ?_ ?_
  · apply PiTensorProduct.algHom_ext
    intro i
    change (F.comp G).comp (t i) = (AlgHom.id K U).comp (t i)
    rw [AlgHom.comp_assoc, hG, AlgHom.id_comp]
    cases i with
    | none => exact hFₗ
    | some i =>
      change F.comp (r.comp (s i)) = t (some i)
      rw [← AlgHom.comp_assoc, hFᵣ, hRs]
  · apply Algebra.TensorProduct.ext
    · change (G.comp F).comp l = (AlgHom.id K _).comp l
      rw [AlgHom.comp_assoc, hFₗ, AlgHom.id_comp]
      exact hG none
    · change (G.comp F).comp r = (AlgHom.id K _).comp r
      rw [AlgHom.comp_assoc, hFᵣ, AlgHom.id_comp]
      apply PiTensorProduct.algHom_ext
      intro i
      change (G.comp R).comp (s i) = r.comp (s i)
      rw [AlgHom.comp_assoc, hRs]
      exact hG (some i)

private noncomputable def reindexEquiv {K ι κ : Type} [Field K] (A : ι → Type)
    [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)] (e : ι ≃ κ) :
    (⨂[K] i, A i) ≃ₐ[K] (⨂[K] j, A (e.symm j)) := by
  let E := PiTensorProduct.reindex K A e
  refine AlgEquiv.ofLinearEquiv E ?_ ?_
  · simp [E, PiTensorProduct.one_def]
    rfl
  · apply (LinearMap.map_mul_iff E.toLinearMap).2
    ext x y
    simp [E, PiTensorProduct.tprod_mul_tprod]
    rfl

private theorem SeparatesPairs.of_equiv {K A B : Type} [Field K]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (h : SeparatesPairs K B) (e : A ≃ₐ[K] B) : SeparatesPairs K A := by
  intro x y hx hy
  obtain ⟨f, hfx, hfy⟩ := h (e x) (e y)
    (fun h => hx (e.injective (h.trans (map_zero e).symm)))
    (fun h => hy (e.injective (h.trans (map_zero e).symm)))
  exact ⟨f.comp e.toAlgHom, hfx, hfy⟩

private theorem separates_pi {K ι : Type} [Field K] [Finite ι] (A : ι → Type)
    [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)]
    (h : ∀ i, SeparatesPairs K (A i)) : SeparatesPairs K (⨂[K] i, A i) := by
  let P (ι : Type) := ∀ (A : ι → Type) [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)],
    (∀ i, SeparatesPairs K (A i)) → SeparatesPairs K (⨂[K] i, A i)
  refine (Finite.induction_empty_option (P := P) ?_ ?_ ?_ ι) A h
  · intro ι κ e ih B _ _ hB
    exact (ih (fun i => B (e i)) (fun i => hB (e i))).of_equiv (reindexEquiv B e.symm)
  · intro B _ _ _
    let f : (⨂[K] i : PEmpty, B i) →ₐ[K] K := familyHom (fun i => i.elim)
    let g := Algebra.ofId K (⨂[K] i : PEmpty, B i)
    have hgf : g.comp f = AlgHom.id K _ :=
      PiTensorProduct.algHom_ext fun i => i.elim
    have hi : Function.Injective f := fun x y hxy => by
      have he := congrArg g hxy
      change (g.comp f) x = (g.comp f) y at he
      rwa [hgf] at he
    intro x y hx hy
    exact ⟨f, fun h => hx (hi (h.trans (map_zero f).symm)),
      fun h => hy (hi (h.trans (map_zero f).symm))⟩
  · intro ι _ ih B _ _ hB
    exact (separates_tensor (hB none) (ih (fun i => B (some i)) (fun i => hB (some i)))).of_equiv
      (optionEquiv B).symm


private noncomputable def adjoinBlockIdeals {K ι : Type} [Field K] {σ : ι → Type}
    (I : ∀ i, Ideal (MvPolynomial (σ i) K)) : Ideal (MvPolynomial (Σ i, σ i) K) :=
  Ideal.span {P | ∃ (i : ι) (U : MvPolynomial (σ i) K),
    P = MvPolynomial.rename (Sigma.mk i) U ∧ U ∈ I i}

set_option maxHeartbeats 1000000 in
private noncomputable def quotientEquiv {K ι : Type} [Field K] [Fintype ι] {σ : ι → Type}
    (I : ∀ i, Ideal (MvPolynomial (σ i) K)) :
    (MvPolynomial (Σ i, σ i) K ⧸ adjoinBlockIdeals I) ≃ₐ[K]
      (⨂[K] i, (MvPolynomial (σ i) K ⧸ I i)) := by
  classical
  let A (i : ι) := MvPolynomial (σ i) K ⧸ I i
  let T := ⨂[K] i, A i
  let J := adjoinBlockIdeals I
  let Q := MvPolynomial (Σ i, σ i) K ⧸ J
  let mk := Ideal.Quotient.mkₐ K J
  let b (i : ι) := Ideal.Quotient.mkₐ K (I i)
  let incl (i : ι) : A i →ₐ[K] T := PiTensorProduct.singleAlgHom i
  let f := MvPolynomial.aeval (R := K) (fun p : Σ i, σ i => incl p.1 (b p.1 (MvPolynomial.X p.2)))
  have hf (i : ι) : f.comp (MvPolynomial.rename (Sigma.mk i)) = (incl i).comp (b i) := by
    ext j
    simp [f]
  have hJ : ∀ P ∈ J, f P = 0 := by
    have hle : J ≤ RingHom.ker f.toRingHom := by
      refine Ideal.span_le.2 ?_
      rintro P ⟨i, U, rfl, hU⟩
      change f (MvPolynomial.rename (Sigma.mk i) U) = 0
      rw [← AlgHom.comp_apply, hf, AlgHom.comp_apply]
      have hz : b i U = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hU
      rw [hz, map_zero]
    exact fun P hP => hle hP
  let F := Ideal.Quotient.liftₐ J f hJ
  have hF : F.comp mk = f := Ideal.Quotient.liftₐ_comp J f hJ
  let g (i : ι) : A i →ₐ[K] Q :=
    Ideal.Quotient.liftₐ (I i) (mk.comp (MvPolynomial.rename (Sigma.mk i))) fun U hU =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, U, rfl, hU⟩)
  have hg (i : ι) : (g i).comp (b i) = mk.comp (MvPolynomial.rename (Sigma.mk i)) :=
    Ideal.Quotient.liftₐ_comp _ _ _
  let G : T →ₐ[K] Q := familyHom g
  have hG (i : ι) : G.comp (incl i) = g i := familyHom_single g i
  refine AlgEquiv.ofAlgHom F G ?_ ?_
  · apply PiTensorProduct.algHom_ext
    intro i
    have hb := Ideal.Quotient.mk_surjective (I := I i)
    apply AlgHom.ext
    intro a
    obtain ⟨U, rfl⟩ := hb a
    change ((F.comp G).comp (incl i)) (b i U) = incl i (b i U)
    have hgF : F.comp (g i) = incl i := by
      apply Ideal.Quotient.algHom_ext
      change (F.comp (g i)).comp (b i) = (incl i).comp (b i)
      rw [AlgHom.comp_assoc, hg, ← AlgHom.comp_assoc, hF, hf]
    rw [AlgHom.comp_assoc, hG, ← AlgHom.comp_apply, hgF]
    rfl
  · apply Ideal.Quotient.algHom_ext
    change (G.comp F).comp mk = (AlgHom.id K Q).comp mk
    rw [AlgHom.comp_assoc, hF, AlgHom.id_comp]
    ext j
    rcases j with ⟨i, j⟩
    have ha : G (incl i (b i (MvPolynomial.X j))) = g i (b i (MvPolynomial.X j)) :=
      DFunLike.congr_fun (hG i) _
    have hb : g i (b i (MvPolynomial.X j)) = mk (MvPolynomial.X ⟨i, j⟩) := by
      rw [← AlgHom.comp_apply, hg, AlgHom.comp_apply, MvPolynomial.rename_X]
    simp [f, ha, hb]

private theorem block_prime_aux {F L ι : Type} [Field F] [IsAlgClosed F]
    [Field L] [Algebra F L] [Fintype ι] (m : ι → ℕ) (v : ∀ i, Fin (m i) → L) :
    (adjoinBlockIdeals (fun i => RingHom.ker (MvPolynomial.aeval (R := F) (v i)).toRingHom)).IsPrime := by
  let J := adjoinBlockIdeals (fun i => RingHom.ker (MvPolynomial.aeval (R := F) (v i)).toRingHom)
  change J.IsPrime
  let ev := MvPolynomial.aeval (R := F) (fun p : Σ i, Fin (m i) => v p.1 p.2)
  let I (i : ι) := RingHom.ker (MvPolynomial.aeval (R := F) (v i)).toRingHom
  let _ (i : ι) : (I i).IsPrime := RingHom.ker_isPrime _
  have hJ : J ≤ RingHom.ker ev.toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro P ⟨i, U, rfl, hU⟩
    change ev (MvPolynomial.rename (Sigma.mk i) U) = 0
    dsimp only [ev]
    rw [MvPolynomial.aeval_rename]
    exact hU
  have hproper : J ≠ ⊤ := by
    intro h
    have h1 : (1 : MvPolynomial (Σ i, Fin (m i)) F) ∈ J := by rw [h]; exact Submodule.mem_top
    have he : ev 1 = 0 := hJ h1
    exact one_ne_zero (by simpa only [map_one] using he)
  let e : (MvPolynomial (Σ i, Fin (m i)) F ⧸ J) ≃ₐ[F]
      (⨂[F] i, (MvPolynomial (Fin (m i)) F ⧸ I i)) := quotientEquiv I
  have h_sep : SeparatesPairs F (MvPolynomial (Σ i, Fin (m i)) F ⧸ J) :=
    (separates_pi (fun i => MvPolynomial (Fin (m i)) F ⧸ I i)
      (fun i => separates_quotient (I i))).of_equiv e
  refine ⟨hproper, ?_⟩
  intro P Q hPQ
  by_contra! h
  let mk := Ideal.Quotient.mk J
  have hnP : mk P ≠ 0 := fun hp => h.1 (Ideal.Quotient.eq_zero_iff_mem.1 hp)
  have hnQ : mk Q ≠ 0 := fun hq => h.2 (Ideal.Quotient.eq_zero_iff_mem.1 hq)
  obtain ⟨f, hfP, hfQ⟩ := h_sep _ _ hnP hnQ
  have hz : mk (P * Q) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hPQ
  exact (mul_ne_zero hfP hfQ) (by rw [← map_mul, ← map_mul, hz, map_zero])


theorem block_prime : H2 := by
  intro ι _ m v
  let _ : IsAlgClosure ℚ K := algebraicClosure.isAlgClosure ℚ ℂ
  let _ : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  exact block_prime_aux m v

end OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 :=
  OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2.block_prime
