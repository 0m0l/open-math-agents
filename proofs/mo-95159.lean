import OMAStatements.S_mo_95159

open OMA.S_mo_95159
open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_95159

private noncomputable def diag : ℕ ⥤ CommAlgCat.{0} ℝ where
  obj i := CommAlgCat.of ℝ (MvPolynomial (Fin i) ℝ)
  map {i j} f := CommAlgCat.ofHom (MvPolynomial.rename (Fin.castLE (leOfHom f)))
  map_id i := by
    ext x
    simp
  map_comp {i j k} f g := by
    ext x
    simp

private noncomputable def colimCocone : Cocone diag where
  pt := CommAlgCat.of ℝ (MvPolynomial ℕ ℝ)
  ι :=
    { app := fun i => CommAlgCat.ofHom (MvPolynomial.rename (Fin.val : Fin i → ℕ))
      naturality := fun {i j} f => by
        apply CommAlgCat.hom_ext
        apply MvPolynomial.algHom_ext
        intro k
        simp [diag] }

private noncomputable def colimIsColimit : IsColimit colimCocone where
  desc s :=
    CommAlgCat.ofHom
      (MvPolynomial.aeval fun n : ℕ =>
        (s.ι.app (n + 1)).hom (MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩))
  fac s i := by
    apply CommAlgCat.hom_ext
    apply MvPolynomial.algHom_ext
    intro k
    have hw := congrArg (fun g => g.hom (MvPolynomial.X ⟨k.val, Nat.lt_succ_self k.val⟩))
      (s.w (homOfLE (Nat.succ_le_of_lt k.isLt)))
    change (s.ι.app i).hom (MvPolynomial.rename (Fin.castLE (Nat.succ_le_of_lt k.isLt))
      (MvPolynomial.X ⟨k.val, Nat.lt_succ_self k.val⟩)) =
      (s.ι.app (k.val + 1)).hom (MvPolynomial.X ⟨k.val, Nat.lt_succ_self k.val⟩) at hw
    rw [MvPolynomial.rename_X] at hw
    change MvPolynomial.aeval (fun n : ℕ =>
      (s.ι.app (n + 1)).hom (MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩))
      (MvPolynomial.rename Fin.val (MvPolynomial.X k)) = (s.ι.app i).hom (MvPolynomial.X k)
    rw [MvPolynomial.rename_X, MvPolynomial.aeval_X, ← hw]
    rfl
  uniq s m hm := by
    apply CommAlgCat.hom_ext
    apply MvPolynomial.algHom_ext
    intro n
    have hmn := congrArg (fun g => g.hom (MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩)) (hm (n + 1))
    change m.hom (MvPolynomial.rename Fin.val (MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩)) =
      (s.ι.app (n + 1)).hom (MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩) at hmn
    rw [MvPolynomial.rename_X] at hmn
    change m.hom (MvPolynomial.X n) = MvPolynomial.aeval (fun n : ℕ =>
      (s.ι.app (n + 1)).hom (MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩)) (MvPolynomial.X n)
    rw [MvPolynomial.aeval_X]
    exact hmn

private lemma not_discrete_real : ¬ DiscreteTopology ℝ := by
  intro h
  have hopen : IsOpen ({(0 : ℝ)} : Set ℝ) := isOpen_discrete _
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 rfl
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  have hzero : ε / 2 = 0 := hball hmem
  linarith

private lemma not_isRegularRing_mvPolynomial_nat : ¬ IsRegularRing (MvPolynomial ℕ ℝ) := by
  intro hreg
  have : IsNoetherianRing (MvPolynomial ℕ ℝ) := hreg.toIsNoetherian
  let f : ℕ →o Ideal (MvPolynomial ℕ ℝ) :=
    ⟨fun n => Ideal.span {p | ∃ k < n, p = MvPolynomial.X k}, fun m n hmn =>
      Ideal.span_mono fun p ⟨k, hk, hp⟩ => ⟨k, lt_of_lt_of_le hk hmn, hp⟩⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr this f
  have hmem : MvPolynomial.X n ∈ f n := by
    rw [hn (n + 1) (Nat.le_succ n)]
    exact Ideal.subset_span ⟨n, Nat.lt_succ_self n, rfl⟩
  let ev : MvPolynomial ℕ ℝ →+* ℝ := MvPolynomial.eval (fun k => if k = n then (1 : ℝ) else 0)
  have hle : f n ≤ RingHom.ker ev := by
    show Ideal.span {p | ∃ k < n, p = MvPolynomial.X k} ≤ RingHom.ker ev
    rw [Ideal.span_le]
    rintro p ⟨k, hk, rfl⟩
    change ev (MvPolynomial.X k) = 0
    simp [ev, Nat.ne_of_lt hk]
  have hzero : ev (MvPolynomial.X n) = 0 := hle hmem
  simp [ev] at hzero

end OMA.P_mo_95159

theorem OMA.solution : type_of% @OMA.S_mo_95159.main := by
  intro h
  have hiff := h ℝ OMA.P_mo_95159.not_discrete_real OMA.P_mo_95159.diag OMA.P_mo_95159.colimCocone
    (fun i => (inferInstance : Algebra.FiniteType ℝ (MvPolynomial (Fin i) ℝ)))
    OMA.P_mo_95159.colimIsColimit
  have hall : ∀ i : ℕ, IsRegularRing (OMA.P_mo_95159.diag.obj i) :=
    fun i => (inferInstance : IsRegularRing (MvPolynomial (Fin i) ℝ))
  exact OMA.P_mo_95159.not_isRegularRing_mvPolynomial_nat (hiff.mpr hall)
