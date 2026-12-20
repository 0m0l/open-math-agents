import OMAStatements.S_mo_269569
import Mathlib

open OMA.S_mo_269569

namespace OMA.P_mo_269569

open CategoryTheory Topology

noncomputable def homeoMulEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : FundamentalGroup X x ≃* FundamentalGroup Y (e x) :=
  MulEquiv.ofBijective (FundamentalGroup.map (e : C(X, Y)) x)
    ⟨fun a b h => (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv).functor.map_injective h,
     fun b => (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv).functor.map_surjective b⟩

noncomputable def prodMulEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x, y) ≃* FundamentalGroup X x × FundamentalGroup Y y :=
  let φ : FundamentalGroup (X × Y) (x, y) →* FundamentalGroup X x × FundamentalGroup Y y :=
    (FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ (x, y)).prod
      (FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ (x, y))
  { toFun := φ
    invFun := fun q => Path.Homotopic.prod (FundamentalGroup.toPath q.1)
      (FundamentalGroup.toPath q.2)
    left_inv := fun p => Path.Homotopic.prod_projLeft_projRight p
    right_inv := fun q => Prod.ext (Path.Homotopic.projLeft_prod _ _)
      (Path.Homotopic.projRight_prod _ _)
    map_mul' := φ.map_mul }

noncomputable def zmulEquiv (a : ℂ) (ha : a ≠ 0) : ℤ ≃+ AddSubgroup.zmultiples a :=
  AddEquiv.ofBijective (zmultiplesHom _ ⟨a, AddSubgroup.mem_zmultiples a⟩)
    ⟨fun m k h => by
      have h' := congrArg Subtype.val h
      simp only [zmultiplesHom_apply, AddSubgroup.coe_zsmul] at h'
      exact smul_left_injective ℤ ha h',
     fun y => by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp y.2
      exact ⟨k, Subtype.ext (by simp [hk])⟩⟩

noncomputable def G2 : (Fin 2 → ℝ) ≃ₜ ℂ :=
  (Homeomorph.finTwoArrow).trans Complex.equivRealProdCLM.toHomeomorph.symm

def P2 : Set (Fin 2 → ℝ) := {v | G2 v ≠ 0}

lemma isOpen_P2 : IsOpen P2 := isOpen_ne.preimage G2.continuous

lemma pi1_P2 (x : P2) : Nonempty (FundamentalGroup P2 x ≃* Multiplicative ℤ) := by
  let H : P2 ≃ₜ {z : ℂ // z ≠ 0} :=
    G2.subtype (p := fun v => v ∈ P2) (q := fun z : ℂ => z ≠ 0) (fun v => Iff.rfl)
  have hp := Complex.isAddQuotientCoveringMap_exp
  let e0 : (fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ⁻¹' {H x} :=
    ⟨(hp.surjective (H x)).choose, (hp.surjective (H x)).choose_spec⟩
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact ⟨(homeoMulEquiv H x).trans ((hp.fundamentalGroupEquiv e0).trans
    (MulOpposite.opMulEquiv.symm.trans (AddEquiv.toMultiplicative (zmulEquiv _ h2)).symm))⟩

instance univ_sc (n : ℕ) : SimplyConnectedSpace (Set.univ : Set (Fin n → ℝ)) := by
  have := (convex_univ : Convex ℝ (Set.univ : Set (Fin n → ℝ))).contractibleSpace
    Set.univ_nonempty
  infer_instance

lemma prod_real (m k : ℕ) (U₁ : Set (Fin m → ℝ)) (U₂ : Set (Fin k → ℝ))
    (h1 : IsOpen U₁) (h2 : IsOpen U₂) (x₁ : U₁) (x₂ : U₂) :
    ∃ (W : Set (Fin (m + k) → ℝ)), IsOpen W ∧ ∃ w : W,
      Nonempty (FundamentalGroup W w ≃* FundamentalGroup U₁ x₁ × FundamentalGroup U₂ x₂) := by
  let A := Fin.appendHomeomorph (X := ℝ) m k
  let W : Set (Fin (m + k) → ℝ) := {v | A.symm v ∈ U₁ ×ˢ U₂}
  have hW : IsOpen W := (h1.prod h2).preimage A.symm.continuous
  let Φ : (U₁ ×ˢ U₂ : Set _) ≃ₜ W :=
    A.subtype (p := fun z => z ∈ U₁ ×ˢ U₂) (q := fun v => v ∈ W) (fun z => by simp [W])
  let Ψ : U₁ × U₂ ≃ₜ W := (Homeomorph.Set.prod U₁ U₂).symm.trans Φ
  exact ⟨W, hW, Ψ (x₁, x₂), ⟨(homeoMulEquiv Ψ (x₁, x₂)).symm.trans (prodMulEquiv x₁ x₂)⟩⟩

lemma countable_pi1 (n : ℕ) (U : Set (Fin n → ℝ)) (hU : IsOpen U) (x : U) :
    Countable (FundamentalGroup U x) := by
  have : SecondCountableTopology (Path x x) :=
    TopologicalSpace.secondCountableTopology_induced (Path x x) C(unitInterval, U) _
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense (Path x x)
  have := hsc.to_subtype
  have key : ∀ γ : Path x x, ∃ O : Set (Path x x), IsOpen O ∧ γ ∈ O ∧
      ∀ δ ∈ O, δ.Homotopic γ := by
    intro γ
    let K : Set (Fin n → ℝ) := Set.range (fun t => ((γ t : U) : Fin n → ℝ))
    have hK : IsCompact K := isCompact_range (continuous_subtype_val.comp γ.continuous)
    have hKU : K ⊆ U := by rintro _ ⟨t, rfl⟩; exact (γ t).2
    obtain ⟨ε, hε, hεU⟩ := hK.exists_thickening_subset_open hU hKU
    refine ⟨{δ | dist (δ : C(unitInterval, U)) (γ : C(unitInterval, U)) < ε}, ?_, ?_, ?_⟩
    · exact Metric.isOpen_ball.preimage continuous_induced_dom
    · simp [hε]
    · intro δ hδ
      have hpt : ∀ t, dist ((δ t : U) : Fin n → ℝ) (γ t) < ε := fun t =>
        lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist
          (f := (δ : C(unitInterval, U))) (g := (γ : C(unitInterval, U))) t) hδ
      have hball : ∀ t, Metric.ball ((γ t : U) : Fin n → ℝ) ε ⊆ U := fun t =>
        (Metric.ball_subset_thickening (Set.mem_range_self (f := fun t => ((γ t : U) : Fin n → ℝ)) t) ε).trans hεU
      have hmem : ∀ p : unitInterval × unitInterval,
          (1 - (p.1 : ℝ)) • ((δ p.2 : U) : Fin n → ℝ) + (p.1 : ℝ) • ((γ p.2 : U) : Fin n → ℝ)
            ∈ U := fun p =>
        hball p.2 ((convex_ball _ _) (Metric.mem_ball.mpr (hpt p.2)) (Metric.mem_ball_self hε)
          (sub_nonneg.mpr p.1.2.2) p.1.2.1 (sub_add_cancel _ _))
      refine ⟨{ toFun := fun p => ⟨_, hmem p⟩
                continuous_toFun := ?_
                map_zero_left := ?_
                map_one_left := ?_
                prop' := ?_ }⟩
      · refine Continuous.subtype_mk ?_ _
        have h1 : Continuous fun p : unitInterval × unitInterval => ((δ p.2 : U) : Fin n → ℝ) :=
          continuous_subtype_val.comp (δ.continuous.comp continuous_snd)
        have h2 : Continuous fun p : unitInterval × unitInterval => ((γ p.2 : U) : Fin n → ℝ) :=
          continuous_subtype_val.comp (γ.continuous.comp continuous_snd)
        have h3 : Continuous fun p : unitInterval × unitInterval => ((p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        exact ((continuous_const.sub h3).smul h1).add (h3.smul h2)
      · intro t; apply Subtype.ext; simp
      · intro t; apply Subtype.ext; simp
      · intro t y hy
        apply Subtype.ext
        rcases hy with rfl | hy
        · simp [← add_smul]
        · rw [Set.mem_singleton_iff] at hy
          subst hy
          simp [← add_smul]
  have hsurj : Function.Surjective
      (fun d : s => Path.Homotopic.Quotient.mk (d : Path x x)) := by
    intro q
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    obtain ⟨O, hO, hγ, hO'⟩ := key γ
    obtain ⟨d, hds, hdO⟩ := hsd.exists_mem_open hO ⟨γ, hγ⟩
    exact ⟨⟨d, hds⟩, Path.Homotopic.Quotient.eq.mpr (hO' d hdO)⟩
  exact hsurj.countable

end OMA.P_mo_269569

theorem OMA.solution : type_of% @OMA.S_mo_269569.main := by
  open OMA.P_mo_269569 in
  refine ⟨countable_pi1, ?_, ?_, prod_real, ?_, ?_, ?_⟩
  · intro U hU x
    refine ⟨fun e => ?_⟩
    have := countable_pi1 4 U hU x
    have : Countable ℝ := e.symm.injective.countable
    exact Cardinal.not_countable_real (Set.countable_univ)
  · intro n U hU x
    obtain ⟨W, hW, w, ⟨φ⟩⟩ := prod_real n 1 U Set.univ hU isOpen_univ x ⟨0, trivial⟩
    have : Unique (FundamentalGroup (Set.univ : Set (Fin 1 → ℝ)) ⟨0, trivial⟩) :=
      uniqueOfSubsingleton 1
    exact ⟨W, hW, w, ⟨(φ.trans MulEquiv.prodUnique).symm⟩⟩
  · exact ⟨Set.univ, isOpen_univ, ⟨0, trivial⟩, inferInstance⟩
  · have hx : (G2.symm 1 : Fin 2 → ℝ) ∈ P2 := by simp [P2]
    obtain ⟨ψ⟩ := pi1_P2 ⟨_, hx⟩
    obtain ⟨W, hW, w, ⟨φ⟩⟩ := prod_real 2 1 P2 Set.univ isOpen_P2 isOpen_univ ⟨_, hx⟩
      ⟨0, trivial⟩
    have : Unique (FundamentalGroup (Set.univ : Set (Fin 1 → ℝ)) ⟨0, trivial⟩) :=
      uniqueOfSubsingleton 1
    exact ⟨W, hW, w, ⟨(φ.trans MulEquiv.prodUnique).trans ψ⟩⟩
  · have hx : (G2.symm 1 : Fin 2 → ℝ) ∈ P2 := by simp [P2]
    obtain ⟨ψ⟩ := pi1_P2 ⟨_, hx⟩
    obtain ⟨W, hW, w, ⟨φ⟩⟩ := prod_real 2 2 P2 P2 isOpen_P2 isOpen_P2 ⟨_, hx⟩ ⟨_, hx⟩
    exact ⟨W, hW, w, ⟨φ.trans (MulEquiv.prodCongr ψ ψ)⟩⟩
