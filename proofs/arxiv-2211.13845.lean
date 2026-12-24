import OMAStatements.S_arxiv_2211_13845
import Mathlib

namespace OMA_Helpers
open OMA.S_arxiv_2211_13845

theorem exists_hom {k : Type} [Field k] {m n : ℕ} (X : Fin m → Matrix (Fin n) (Fin n) k)
    (h : ∀ i j, X i * X j = X j * X i) :
    ∃ ψ : MvPolynomial (Fin m) k →ₐ[k] Matrix (Fin n) (Fin n) k,
      ∀ i, ψ (MvPolynomial.X i) = X i := by
  have hc : ∀ a ∈ Set.range X, ∀ b ∈ Set.range X, a * b = b * a := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact h i j
  letI : CommRing (Algebra.adjoin k (Set.range X)) := Algebra.adjoinCommRingOfComm k hc
  refine ⟨(Algebra.adjoin k (Set.range X)).val.comp
    (MvPolynomial.aeval fun i => ⟨X i, Algebra.subset_adjoin ⟨i, rfl⟩⟩), fun i => ?_⟩
  simp

variable {k R : Type} [Field k] [CommRing R] [Algebra k R] {n : ℕ}

theorem g_eval (g : Matrix.GeneralLinearGroup (Fin n) k)
    (p : (R →ₐ[k] Matrix (Fin n) (Fin n) k) × (Fin n → k)) (a : R) :
    evalLin (act g p).1 (act g p).2 a =
      (g : Matrix (Fin n) (Fin n) k).mulVec (evalLin p.1 p.2 a) := by
  change ((g : Matrix (Fin n) (Fin n) k) * p.1 a *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k)).mulVec
      ((g : Matrix (Fin n) (Fin n) k).mulVec p.2) =
      (g : Matrix (Fin n) (Fin n) k).mulVec ((p.1 a).mulVec p.2)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    show ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k) *
        (g : Matrix (Fin n) (Fin n) k) = 1 from g.inv_mul, Matrix.mul_one]

theorem act_inj (g h : Matrix.GeneralLinearGroup (Fin n) k)
    (p : (R →ₐ[k] Matrix (Fin n) (Fin n) k) × (Fin n → k)) (hp : IsStable p)
    (e : act g p = act h p) : g = h := by
  apply Units.ext
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨a, rfl⟩ := hp x
  rw [← g_eval, ← g_eval, e]

theorem act_one (p : (R →ₐ[k] Matrix (Fin n) (Fin n) k) × (Fin n → k)) : act 1 p = p := by
  refine Prod.ext (AlgHom.ext fun a => ?_) ?_
  · simp [act, conjAlgHom]
  · simp [act]

theorem act_mul (g h : Matrix.GeneralLinearGroup (Fin n) k)
    (p : (R →ₐ[k] Matrix (Fin n) (Fin n) k) × (Fin n → k)) :
    act (g * h) p = act g (act h p) := by
  refine Prod.ext (AlgHom.ext fun a => ?_) ?_
  · change ((g * h : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k) * p.1 a *
      (((g * h)⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k) =
      (g : Matrix (Fin n) (Fin n) k) * ((h : Matrix (Fin n) (Fin n) k) * p.1 a *
      ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k)) *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k)
    rw [mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [Matrix.mul_assoc]
  · simp [act, Matrix.mulVec_mulVec]

theorem act_stable (g : Matrix.GeneralLinearGroup (Fin n) k)
    (p : (R →ₐ[k] Matrix (Fin n) (Fin n) k) × (Fin n → k)) (hp : IsStable p) :
    IsStable (act g p) := by
  intro x
  obtain ⟨a, ha⟩ := hp (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) :
    Matrix (Fin n) (Fin n) k).mulVec x)
  refine ⟨a, ?_⟩
  rw [g_eval, ha, Matrix.mulVec_mulVec,
    show (g : Matrix (Fin n) (Fin n) k) *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k) = 1 from g.mul_inv,
    Matrix.one_mulVec]

theorem quot_equiv (p : (R →ₐ[k] Matrix (Fin n) (Fin n) k) × (Fin n → k)) (hp : IsStable p) :
    ∃ e : (R ⧸ stabIdeal p) ≃ₗ[k] (Fin n → k),
      ∀ a, e (Ideal.Quotient.mk _ a) = evalLin p.1 p.2 a := by
  have h : (stabIdeal p).restrictScalars k = LinearMap.ker (evalLin p.1 p.2) := by
    ext a; rfl
  exact ⟨(Submodule.Quotient.restrictScalarsEquiv k (stabIdeal p)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ h ≪≫ₗ
    (evalLin p.1 p.2).quotKerEquivOfSurjective hp, fun a => rfl⟩

theorem exists_g (p q : (R →ₐ[k] Matrix (Fin n) (Fin n) k) × (Fin n → k))
    (hp : IsStable p) (hq : IsStable q) (h : stabIdeal p = stabIdeal q) :
    ∃ g : Matrix.GeneralLinearGroup (Fin n) k, act g p = q := by
  obtain ⟨e, he⟩ := quot_equiv p hp
  have hq' : ∃ e : (R ⧸ stabIdeal p) ≃ₗ[k] (Fin n → k),
      ∀ a, e (Ideal.Quotient.mk _ a) = evalLin q.1 q.2 a := by
    rw [h]
    exact quot_equiv q hq
  obtain ⟨e', he'⟩ := hq'
  let L := e.symm ≪≫ₗ e'
  have hL : ∀ a, L (evalLin p.1 p.2 a) = evalLin q.1 q.2 a := by
    intro a
    rw [← he, ← he']
    simp [L]
  let g : Matrix.GeneralLinearGroup (Fin n) k :=
    ⟨LinearMap.toMatrix' L.toLinearMap, LinearMap.toMatrix' L.symm.toLinearMap,
      by rw [← LinearMap.toMatrix'_comp]; simp, by rw [← LinearMap.toMatrix'_comp]; simp⟩
  have hg : ∀ a, (g : Matrix (Fin n) (Fin n) k).mulVec (evalLin p.1 p.2 a) =
      evalLin q.1 q.2 a := by
    intro a
    rw [← hL]
    exact LinearMap.toMatrix'_mulVec _ _
  refine ⟨g, Prod.ext (AlgHom.ext fun a => ?_) ?_⟩
  · have key : (g : Matrix (Fin n) (Fin n) k) * p.1 a = q.1 a * g := by
      apply Matrix.mulVec_injective
      funext x
      obtain ⟨b, rfl⟩ := hp x
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg]
      have := hg (a * b)
      simpa [evalLin, Matrix.mulVec_mulVec] using this
    change (g : Matrix (Fin n) (Fin n) k) * p.1 a *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k) = q.1 a
    rw [key, Matrix.mul_assoc, show (g : Matrix (Fin n) (Fin n) k) *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k) = 1 from g.mul_inv,
      Matrix.mul_one]
  · have h1 : (g : Matrix (Fin n) (Fin n) k).mulVec p.2 = q.2 := by
      simpa [evalLin] using hg 1
    exact h1

theorem stab_act (g : Matrix.GeneralLinearGroup (Fin n) k)
    (p : (R →ₐ[k] Matrix (Fin n) (Fin n) k) × (Fin n → k)) :
    stabIdeal p = stabIdeal (act g p) := by
  ext a
  change evalLin p.1 p.2 a = 0 ↔ evalLin (act g p).1 (act g p).2 a = 0
  rw [g_eval]
  refine ⟨fun h => by rw [h, Matrix.mulVec_zero], fun h => ?_⟩
  have := congrArg (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) :
    Matrix (Fin n) (Fin n) k).mulVec) h
  rwa [Matrix.mulVec_mulVec, show ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) :
    Matrix (Fin n) (Fin n) k) * (g : Matrix (Fin n) (Fin n) k) = 1 from g.inv_mul,
    Matrix.one_mulVec, Matrix.mulVec_zero] at this

theorem exists_p (J : Ideal R) (h1 : Module.Finite k (R ⧸ J))
    (h2 : Module.finrank k (R ⧸ J) = n) :
    ∃ p : (R →ₐ[k] Matrix (Fin n) (Fin n) k) × (Fin n → k), IsStable p ∧ stabIdeal p = J := by
  let b := Module.finBasisOfFinrankEq k (R ⧸ J) h2
  let p : (R →ₐ[k] Matrix (Fin n) (Fin n) k) × (Fin n → k) :=
    ((Algebra.leftMulMatrix b).comp (Ideal.Quotient.mkₐ k J), b.repr 1)
  have h : ∀ a, evalLin p.1 p.2 a = b.equivFun (Ideal.Quotient.mk J a) := by
    intro a
    have := Algebra.leftMulMatrix_mulVec_repr b (Ideal.Quotient.mk J a) 1
    rw [mul_one] at this
    exact this
  refine ⟨p, fun x => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (b.equivFun.symm x)
    exact ⟨a, by rw [h, ha, LinearEquiv.apply_symm_apply]⟩
  · ext a
    change evalLin p.1 p.2 a = 0 ↔ _
    rw [h, LinearEquiv.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

end OMA_Helpers

open OMA.S_arxiv_2211_13845 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_2211_13845.main := by
  intro k _ m r n f
  refine ⟨fun X hX => ?_, fun p => ⟨act_one p, fun g h => act_mul g h p⟩, act_stable,
    fun g p hp h => act_inj g 1 p hp (h.trans (act_one p).symm), fun p hp => ?_,
    fun p q hp hq => ⟨fun h => ?_, ?_⟩, exists_p⟩
  · obtain ⟨ψ, hψ⟩ := exists_hom X hX
    refine ⟨ψ, ⟨hψ, fun h => ?_, ?_⟩, fun ψ' h' =>
      MvPolynomial.algHom_ext fun i => (h'.1 i).trans (hψ i).symm⟩
    · have hI : Ideal.span (Set.range f) ≤ RingHom.ker ψ := by
        rw [Ideal.span_le]
        rintro _ ⟨s, rfl⟩
        exact h s
      refine ⟨Ideal.Quotient.liftₐ _ ψ fun a ha => hI ha, fun i => hψ i, fun φ hφ => ?_⟩
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro i
      exact (hφ i).trans (hψ i).symm
    · rintro ⟨φ, hφ, -⟩ s
      have e : ψ = φ.comp (Ideal.Quotient.mkₐ k _) :=
        MvPolynomial.algHom_ext fun i => (hψ i).trans (hφ i).symm
      have hs : f s ∈ Ideal.span (Set.range f) := Ideal.subset_span (Set.mem_range_self s)
      rw [e]
      change φ (Ideal.Quotient.mk _ (f s)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hs, map_zero]
  · obtain ⟨e, -⟩ := quot_equiv p hp
    exact ⟨Module.Finite.equiv e.symm, by rw [e.finrank_eq]; simp⟩
  · obtain ⟨g, hg⟩ := exists_g p q hp hq h
    exact ⟨g, hg, fun g' hg' => act_inj g' g p hp (hg'.trans hg.symm)⟩
  · rintro ⟨g, rfl, -⟩
    exact stab_act g p
