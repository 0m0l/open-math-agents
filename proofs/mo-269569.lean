import OMAStatements.S_mo_269569
import Mathlib

open OMA.S_mo_269569

namespace OMA.P_mo_269569

open CategoryTheory Topology

noncomputable def homeoMulEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : FundamentalGroup X x ≃* FundamentalGroup Y (e x) :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv).fullyFaithfulFunctor.mulEquivEnd _

lemma countable_pi1 (n : ℕ) (U : Set (Fin n → ℝ)) (hU : IsOpen U) (x : U) :
    Countable (FundamentalGroup U x) := by
  have : SecondCountableTopology (Path x x) :=
    TopologicalSpace.secondCountableTopology_induced (Path x x) C(unitInterval, U) _
  refine Set.countable_univ_iff.1 (Set.PairwiseDisjoint.countable_of_isOpen
    (s := fun q : Path.Homotopic.Quotient x x => Path.Homotopic.Quotient.mk ⁻¹' {q})
    (Set.pairwiseDisjoint_fiber _ _) (fun q _ => ?_)
    fun q _ => Path.Homotopic.Quotient.mk_surjective q)
  refine isOpen_iff_forall_mem_open.2 fun γ (hγ : _ = q) => ?_
  obtain ⟨ε, hε, hεU⟩ := (isCompact_range (continuous_subtype_val.comp γ.continuous)
    ).exists_thickening_subset_open hU (Set.range_subset_iff.2 fun t => (γ t).2)
  refine ⟨{δ | dist (δ : C(unitInterval, U)) γ < ε},
    fun δ hδ => ?_, Metric.isOpen_ball.preimage continuous_induced_dom, by simpa⟩
  refine hγ ▸ Path.Homotopic.Quotient.eq.mpr ?_
  have hmem : ∀ p : unitInterval × unitInterval,
      (1 - (p.1 : ℝ)) • (δ p.2 : Fin n → ℝ) + (p.1 : ℝ) • (γ p.2 : Fin n → ℝ) ∈ U := fun p =>
    (Metric.ball_subset_thickening (Set.mem_range_self p.2) ε).trans hεU
      (convex_ball _ _ ((ContinuousMap.dist_apply_le_dist
          (f := (δ : C(unitInterval, U))) (g := γ) p.2).trans_lt hδ) (Metric.mem_ball_self hε)
        (sub_nonneg.mpr p.1.2.2) p.1.2.1 (sub_add_cancel _ _))
  refine ⟨⟨⟨⟨fun p => ⟨_, hmem p⟩, by fun_prop⟩, by simp, by simp⟩, ?_⟩⟩
  rintro t y (rfl | rfl : y = 0 ∨ y = 1) <;> ext1 <;> simp [← add_smul]

lemma prod_real (m k : ℕ) (U₁ : Set (Fin m → ℝ)) (U₂ : Set (Fin k → ℝ))
    (h1 : IsOpen U₁) (h2 : IsOpen U₂) (x₁ : U₁) (x₂ : U₂) :
    ∃ (W : Set (Fin (m + k) → ℝ)), IsOpen W ∧ ∃ w : W,
      Nonempty (FundamentalGroup W w ≃* FundamentalGroup U₁ x₁ × FundamentalGroup U₂ x₂) := by
  let A := Fin.appendHomeomorph (X := ℝ) m k
  let Ψ := (Homeomorph.Set.prod U₁ U₂).symm.trans (A.image (U₁ ×ˢ U₂))
  let φ := (FundamentalGroup.map (ContinuousMap.fst : C(U₁ × U₂, U₁)) (x₁, x₂)).prod
    (FundamentalGroup.map ContinuousMap.snd (x₁, x₂))
  let E : FundamentalGroup (U₁ × U₂) (x₁, x₂) ≃* FundamentalGroup U₁ x₁ × FundamentalGroup U₂ x₂ :=
    { φ with
      invFun := fun q => Path.Homotopic.prod q.1.toPath q.2.toPath
      left_inv := Path.Homotopic.prod_projLeft_projRight
      right_inv := fun _ => Prod.ext (Path.Homotopic.projLeft_prod _ _)
        (Path.Homotopic.projRight_prod _ _) }
  exact ⟨_, A.isOpenMap _ (h1.prod h2), Ψ (x₁, x₂), ⟨(homeoMulEquiv Ψ (x₁, x₂)).symm.trans E⟩⟩

lemma mono (n : ℕ) (U : Set (Fin n → ℝ)) (hU : IsOpen U) (x : U) :
    ∃ (U' : Set (Fin (n + 1) → ℝ)), IsOpen U' ∧ ∃ x' : U',
      Nonempty (FundamentalGroup U x ≃* FundamentalGroup U' x') := by
  obtain ⟨W, hW, w, ⟨φ⟩⟩ := prod_real n 1 U Set.univ hU isOpen_univ x ⟨0, trivial⟩
  have := (Homeomorph.Set.univ (Fin 1 → ℝ)).contractibleSpace
  have : Unique (FundamentalGroup (Set.univ : Set (Fin 1 → ℝ)) ⟨0, trivial⟩) :=
    uniqueOfSubsingleton 1
  exact ⟨W, hW, w, ⟨(φ.trans MulEquiv.prodUnique).symm⟩⟩

lemma pi1_P2 : ∃ P : Set (Fin 2 → ℝ), IsOpen P ∧ ∃ x : P,
    Nonempty (FundamentalGroup P x ≃* Multiplicative ℤ) := by
  let G := Homeomorph.finTwoArrow.trans Complex.equivRealProdCLM.toHomeomorph.symm
  let H := G.sets (s := G ⁻¹' {0}ᶜ) (t := {0}ᶜ) rfl
  let x : G ⁻¹' {0}ᶜ := ⟨G.symm 1, by simp⟩
  have hp := Complex.isAddQuotientCoveringMap_exp
  obtain ⟨e, he⟩ := hp.surjective (H x)
  exact ⟨_, isOpen_compl_singleton.preimage G.continuous, x,
    ⟨(homeoMulEquiv H x).trans ((hp.fundamentalGroupEquiv ⟨e, he⟩).trans
      (MulOpposite.opMulEquiv.symm.trans (AddEquiv.toMultiplicative
        ((AddMonoidHom.ofInjective (f := zmultiplesHom ℂ _)
          (smul_left_injective ℤ Complex.two_pi_I_ne_zero)).trans
          (AddEquiv.addSubgroupCongr (AddSubgroup.range_zmultiplesHom _)))).symm))⟩⟩

end OMA.P_mo_269569

theorem OMA.solution : type_of% @OMA.S_mo_269569.main := by
  open OMA.P_mo_269569 in
  refine ⟨countable_pi1, fun U hU x => ⟨fun e => ?_⟩, mono, prod_real,
    ⟨Set.univ, isOpen_univ, ⟨0, trivial⟩, ?_⟩, ?_, ?_⟩
  · have := countable_pi1 4 U hU x
    have : Countable ℝ := e.symm.injective.countable
    exact not_countable (α := ℝ) this
  · have := (Homeomorph.Set.univ (Fin 3 → ℝ)).contractibleSpace
    infer_instance
  all_goals obtain ⟨P, hP, x, ⟨ψ⟩⟩ := pi1_P2
  · obtain ⟨W, hW, w, ⟨φ⟩⟩ := mono 2 P hP x
    exact ⟨W, hW, w, ⟨φ.symm.trans ψ⟩⟩
  · obtain ⟨W, hW, w, ⟨φ⟩⟩ := prod_real 2 2 P P hP hP x x
    exact ⟨W, hW, w, ⟨φ.trans (MulEquiv.prodCongr ψ ψ)⟩⟩
