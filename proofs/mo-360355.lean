import OMAStatements.S_mo_360355

open OMA.S_mo_360355
open Set

namespace OMA.P_mo_360355

theorem sq_nonzero (v : Coordinates 1) (hv : v ≠ 0) :
    (fun i => v i ^ 2) ≠ (0 : Coordinates 1) := by
  intro h
  apply hv
  funext i
  have hi : v i ^ 2 = 0 := congrFun h i
  simpa using hi

noncomputable def f : ProjectiveSpace 1 → ProjectiveSpace 1 :=
  Projectivization.lift
    (fun v => Projectivization.mk ℂ (fun i => v.val i ^ 2) (sq_nonzero v.val v.property))
    (by
      intro a b t h
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
      refine ⟨t ^ 2, ?_⟩
      funext i
      have hi : a.val i = t * b.val i := congrFun h i
      change t ^ 2 * b.val i ^ 2 = a.val i ^ 2
      rw [hi, mul_pow])

theorem hf : IsEndomorphismOfDegree f 2 := by
  refine ⟨fun i => MvPolynomial.X i ^ 2, fun i => MvPolynomial.isHomogeneous_X_pow i 2, ?_⟩
  intro v hv
  have h : (fun i => MvPolynomial.eval v ((MvPolynomial.X i) ^ 2)) =
      (fun i => v i ^ 2) := by simp
  refine ⟨h.symm ▸ sq_nonzero v hv, ?_⟩
  unfold f
  rw [Projectivization.lift_mk]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
  exact ⟨1, by rw [one_smul, h]⟩

noncomputable def w : Coordinates 1 := fun i => if i = 0 then 1 else 0

theorem hw : w ≠ 0 := by
  intro h
  have hh : w 0 = 0 := congrFun h 0
  simp [w] at hh

noncomputable def p : ProjectiveSpace 1 := Projectivization.mk ℂ w hw

theorem fp : f p = p := by
  unfold p f
  rw [Projectivization.lift_mk]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
  refine ⟨1, ?_⟩
  rw [one_smul]
  funext i
  fin_cases i <;> simp [w]

theorem alg_p : IsProjectiveAlgebraic ({p} : Set (ProjectiveSpace 1)) := by
  refine ⟨{MvPolynomial.X 1}, ?_, ?_⟩
  · intro q hq
    rw [Set.mem_singleton_iff] at hq
    subst q
    exact ⟨1, MvPolynomial.isHomogeneous_X ℂ 1⟩
  · intro v hv
    simp only [Set.mem_singleton_iff, forall_eq, MvPolynomial.eval_X]
    unfold p
    rw [Projectivization.mk_eq_mk_iff']
    constructor
    · rintro ⟨t, ht⟩
      have h : t * w 1 = v 1 := congrFun ht 1
      simpa [w] using h.symm
    · intro h
      refine ⟨v 0, ?_⟩
      funext i
      fin_cases i <;> simp [w, Pi.smul_apply, smul_eq_mul, h]

theorem alg_empty : IsProjectiveAlgebraic (∅ : Set (ProjectiveSpace 1)) := by
  refine ⟨{1}, ?_, ?_⟩
  · intro q hq
    rw [Set.mem_singleton_iff] at hq
    subst q
    exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
  · intro v hv
    simp

theorem irr_p : IsIrreducibleAlgebraic ({p} : Set (ProjectiveSpace 1)) := by
  refine ⟨alg_p, Set.singleton_nonempty _, ?_⟩
  intro A B _ _ h
  simpa only [Set.singleton_subset_iff, Set.mem_union] using h

end OMA.P_mo_360355

open OMA.P_mo_360355

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360355.main) := by
  intro h
  let X : Set (ProjectiveSpace 1) := {p}
  have hX : IsIrreducibleAlgebraic X := irr_p
  have hi : f '' X = X := by simp [X, fp]
  let g : X → X := fun x => ⟨f x, by simpa only [hi] using mem_image_of_mem f x.property⟩
  haveI : Subsingleton X := ⟨fun x y => Subtype.ext
    ((Set.mem_singleton_iff.mp x.property).trans (Set.mem_singleton_iff.mp y.property).symm)⟩
  have hl : IsLeast (CoveringDeletions g) ∅ := by
    refine ⟨?_, ?_⟩
    · exact ⟨Set.empty_subset _, alg_empty, IsCoveringMap.of_discreteTopology _⟩
    · intro a _
      exact Set.empty_subset a
  have hd := h (n := 1) (d := 2) (by decide) (by decide) f hf X hX hi ∅ hl
  haveI : IsEmpty {Y : Set (ProjectiveSpace 1) // Y ⊆ ∅ ∧ IsIrreducibleAlgebraic Y} :=
    ⟨fun Y => by
      obtain ⟨y, hy⟩ := Y.property.2.2.1
      exact Y.property.1 hy⟩
  have he : algebraicDimension (∅ : Set (ProjectiveSpace 1)) = ⊥ :=
    Order.krullDim_eq_bot
  rw [he, WithBot.bot_add] at hd
  have hn : algebraicDimension X ≠ ⊥ :=
    Order.krullDim_ne_bot_iff.mpr ⟨⟨X, Set.Subset.rfl, hX⟩⟩
  exact hn hd.symm
