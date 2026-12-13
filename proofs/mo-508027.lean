import OMAStatements.S_mo_508027
import Mathlib

open Set
open scoped Topology
open OMA.S_mo_508027

theorem OMA.solution : type_of% @OMA.S_mo_508027.main := by
  intro X hX
  classical
  obtain ⟨x0⟩ := hX

  have pointPlot_U_nonempty (x : X) : (pointPlot x).U.Nonempty := by
    change (Set.univ : Set (EuclideanSpace ℝ (Fin 0))).Nonempty
    exact Set.univ_nonempty

  have pointPlot_mem {D : Set (Plot X)} (hD : IsDiffeology D) (x : X) :
      pointPlot x ∈ D := by
    simpa [pointPlot] using hD.1 0 Set.univ isOpen_univ x

  have plotDim_point (x : X) : plotDim (pointPlot x) = 0 := by
    rw [plotDim, if_pos (pointPlot_U_nonempty x)]
    rfl

  have generated_subset {F D : Set (Plot X)} (hD : IsDiffeology D)
      (hFD : F ⊆ D) : generated F ⊆ D := by
    intro p hp
    exact Set.mem_sInter.mp hp D ⟨hD, hFD⟩

  have mem_generated {F : Set (Plot X)} {p : Plot X}
      (hp : ∀ D : Set (Plot X), IsDiffeology D → F ⊆ D → p ∈ D) :
      p ∈ generated F := by
    apply Set.mem_sInter.mpr
    intro D hD
    exact hp D hD.1 hD.2

  have generated_self {D : Set (Plot X)} (hD : IsDiffeology D) :
      generated D = D := by
    apply Subset.antisymm
    · exact generated_subset hD Subset.rfl
    · intro p hp
      apply mem_generated
      intro E hE hDE
      exact hDE hp

  have mem_of_locallyConstant {D : Set (Plot X)} (hD : IsDiffeology D)
      {p : Plot X} (hp : OMA.S_mo_508027.IsLocallyConstant p.f) : p ∈ D := by
    apply hD.2.2 p
    intro x
    rcases hp x with ⟨W, hW, hxW, hWconst⟩
    rcases (isOpen_induced_iff
      (f := ((↑) : p.U → EuclideanSpace ℝ (Fin p.n)))).mp hW with ⟨T, hT, hTW⟩
    have hxT : x.1 ∈ T := by
      have hx := hxW
      rw [← hTW] at hx
      exact hx
    refine ⟨T ∩ p.U, hT.inter p.isOpen_U, inter_subset_right, ⟨hxT, x.2⟩, ?_⟩
    have hfun :
        (fun v : ↥(T ∩ p.U) => p.f ⟨v.1, inter_subset_right v.2⟩) =
          (fun _ : ↥(T ∩ p.U) => p.f x) := by
      funext v
      apply hWconst
      rw [← hTW]
      exact v.2.1
    rw [hfun]
    exact hD.1 p.n (T ∩ p.U) (hT.inter p.isOpen_U) (p.f x)

  have discrete_le {D : Set (Plot X)} (hD : IsDiffeology D) :
      discreteDiffeology X ⊆ D := by
    intro p hp
    exact mem_of_locallyConstant hD hp

  have smooth_continuous {m n : ℕ}
      {V : Set (EuclideanSpace ℝ (Fin m))}
      {U : Set (EuclideanSpace ℝ (Fin n))}
      (g : V → U) (hg : SmoothOnOpen g) : Continuous g := by
    unfold SmoothOnOpen at hg
    have hcon : ContinuousOn
        (fun x : EuclideanSpace ℝ (Fin m) =>
          if h : x ∈ V then (g ⟨x, h⟩ : EuclideanSpace ℝ (Fin n)) else 0) V :=
      hg.continuousOn
    have hc : Continuous (V.restrict
        (fun x : EuclideanSpace ℝ (Fin m) =>
          if h : x ∈ V then (g ⟨x, h⟩ : EuclideanSpace ℝ (Fin n)) else 0)) :=
      continuousOn_iff_continuous_restrict.mp hcon
    have hc' : Continuous (fun v : V => (g v : EuclideanSpace ℝ (Fin n))) := by
      simpa [Set.restrict] using hc
    have hcg : Continuous (fun v : V =>
        (⟨(g v : EuclideanSpace ℝ (Fin n)), (g v).2⟩ : U)) :=
      Continuous.subtype_mk hc' (fun v => (g v).2)
    exact hcg

  have hdiscrete : IsDiffeology (discreteDiffeology X) := by
    refine ⟨?_, ?_, ?_⟩
    · intro n U hU x
      change OMA.S_mo_508027.IsLocallyConstant (fun _ : U => x)
      intro y
      exact ⟨Set.univ, isOpen_univ, Set.mem_univ y, fun _ _ => rfl⟩
    · intro p hp m V hV g hg
      change OMA.S_mo_508027.IsLocallyConstant p.f at hp
      change OMA.S_mo_508027.IsLocallyConstant (fun v : V => p.f (g v))
      have hgcont : Continuous g := smooth_continuous g hg
      intro v
      rcases hp (g v) with ⟨W, hW, hxW, hWconst⟩
      refine ⟨g ⁻¹' W, hW.preimage hgcont, hxW, ?_⟩
      intro y hy
      exact hWconst (g y) hy
    · intro p hp
      change OMA.S_mo_508027.IsLocallyConstant p.f
      intro x
      rcases hp x with ⟨V, hV, hVU, hxV, hVplot⟩
      change OMA.S_mo_508027.IsLocallyConstant
        (fun v : V => p.f ⟨v.1, hVU v.2⟩) at hVplot
      rcases hVplot ⟨x.1, hxV⟩ with ⟨W, hW, hxW, hWconst⟩
      rcases (isOpen_induced_iff
        (f := ((↑) : V → EuclideanSpace ℝ (Fin p.n)))).mp hW with ⟨T, hT, hTW⟩
      have hxT : x.1 ∈ T := by
        have hx := hxW
        rw [← hTW] at hx
        exact hx
      refine ⟨((↑) : p.U → EuclideanSpace ℝ (Fin p.n)) ⁻¹' (T ∩ V),
        (hT.inter hV).preimage continuous_subtype_val, ⟨hxT, hxV⟩, ?_⟩
      intro y hy
      have hyW : (⟨y.1, hy.2⟩ : V) ∈ W := by
        rw [← hTW]
        exact hy.1
      have heq := hWconst ⟨y.1, hy.2⟩ hyW
      simpa using heq

  have discrete_subset_generated (F : Set (Plot X)) :
      discreteDiffeology X ⊆ generated F := by
    intro p hp
    apply mem_generated
    intro D hD hFD
    exact mem_of_locallyConstant hD hp

  have generated_empty :
      generated (∅ : Set (Plot X)) = discreteDiffeology X := by
    apply Subset.antisymm
    · exact generated_subset hdiscrete (empty_subset _)
    · exact discrete_subset_generated _

  have hpoints_sub : pointPlots X ⊆ discreteDiffeology X := by
    rintro p ⟨x, rfl⟩
    exact pointPlot_mem hdiscrete x

  have generated_points : generated (pointPlots X) = discreteDiffeology X := by
    apply Subset.antisymm
    · exact generated_subset hdiscrete hpoints_sub
    · exact discrete_subset_generated _

  have plotDim_neg_one_le (p : Plot X) :
      ((-1 : ℤ) : WithTop ℤ) ≤ (plotDim p : WithTop ℤ) := by
    by_cases hp : p.U.Nonempty
    · rw [plotDim, if_pos hp]
      exact_mod_cast (show (-1 : ℤ) ≤ (p.n : ℤ) by omega)
    · simp [plotDim, hp]

  have plotDim_le_familyDim {F : Set (Plot X)} {p : Plot X} (hp : p ∈ F) :
      (plotDim p : WithTop ℤ) ≤ familyDim F := by
    have hF : F.Nonempty := ⟨p, hp⟩
    rw [familyDim, dif_pos hF]
    exact le_csSup ⟨⊤, by intro _ _; exact le_top⟩ ⟨p, hp, rfl⟩

  have familyDim_neg_one_le (F : Set (Plot X)) :
      ((-1 : ℤ) : WithTop ℤ) ≤ familyDim F := by
    by_cases hF : F.Nonempty
    · rcases hF with ⟨p, hp⟩
      exact (plotDim_neg_one_le p).trans (plotDim_le_familyDim hp)
    · simp [familyDim, hF]

  have familyDim_nonneg {F : Set (Plot X)}
      (h : ∃ p ∈ F, p.U.Nonempty) : ((0 : ℤ) : WithTop ℤ) ≤ familyDim F := by
    rcases h with ⟨p, hp, hpU⟩
    have hp0 : ((0 : ℤ) : WithTop ℤ) ≤ (plotDim p : WithTop ℤ) := by
      rw [plotDim, if_pos hpU]
      exact_mod_cast (show (0 : ℤ) ≤ (p.n : ℤ) by omega)
    exact hp0.trans (plotDim_le_familyDim hp)

  have pointPlots_familyDim :
      familyDim (pointPlots X) = ((0 : ℤ) : WithTop ℤ) := by
    have hne : (pointPlots X).Nonempty :=
      ⟨pointPlot x0, ⟨x0, rfl⟩⟩
    have himage :
        (fun p : Plot X => (plotDim p : WithTop ℤ)) '' pointPlots X =
          {((0 : ℤ) : WithTop ℤ)} := by
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        rcases hp with ⟨x, rfl⟩
        simp [plotDim_point]
      · intro hz
        have hz0 : z = ((0 : ℤ) : WithTop ℤ) := by simpa using hz
        subst z
        exact ⟨pointPlot x0, ⟨x0, rfl⟩, by simp [plotDim_point]⟩
    rw [familyDim, dif_pos hne, himage]
    simp

  have corrected_nonempty (D : Set (Plot X)) (hD : IsDiffeology D) :
      (familyDim '' {F : Set (Plot X) |
        Gen D F ∧ ∃ p ∈ F, p.U.Nonempty}).Nonempty := by
    refine ⟨familyDim D, ?_⟩
    refine ⟨D, ?_, rfl⟩
    refine ⟨⟨hD, generated_self hD⟩, ?_⟩
    exact ⟨pointPlot x0, pointPlot_mem hD x0, pointPlot_U_nonempty x0⟩

  have corrected_bdd (D : Set (Plot X)) :
      BddBelow (familyDim '' {F : Set (Plot X) |
        Gen D F ∧ ∃ p ∈ F, p.U.Nonempty}) := by
    refine ⟨((0 : ℤ) : WithTop ℤ), ?_⟩
    rintro z ⟨F, hF, rfl⟩
    exact familyDim_nonneg hF.2

  have corrected_nonneg (D : Set (Plot X)) (hD : IsDiffeology D) :
      ((0 : ℤ) : WithTop ℤ) ≤ correctedDim D := by
    unfold correctedDim
    apply le_csInf (corrected_nonempty D hD)
    intro z hz
    rcases hz with ⟨F, hF, rfl⟩
    exact familyDim_nonneg hF.2

  have hliteral :
      literalDim (discreteDiffeology X) = ((-1 : ℤ) : WithTop ℤ) := by
    have hGenEmpty : Gen (discreteDiffeology X) (∅ : Set (Plot X)) :=
      ⟨hdiscrete, generated_empty⟩
    have hne :
        (familyDim '' {F : Set (Plot X) |
          Gen (discreteDiffeology X) F}).Nonempty := by
      refine ⟨familyDim (∅ : Set (Plot X)), ?_⟩
      exact ⟨∅, hGenEmpty, rfl⟩
    have hb :
        BddBelow (familyDim '' {F : Set (Plot X) |
          Gen (discreteDiffeology X) F}) := by
      refine ⟨((-1 : ℤ) : WithTop ℤ), ?_⟩
      rintro z ⟨F, hF, rfl⟩
      exact familyDim_neg_one_le F
    unfold literalDim
    apply le_antisymm
    · calc
        sInf (familyDim '' {F : Set (Plot X) |
            Gen (discreteDiffeology X) F}) ≤
            familyDim (∅ : Set (Plot X)) :=
          csInf_le hb ⟨∅, hGenEmpty, rfl⟩
        _ = ((-1 : ℤ) : WithTop ℤ) := by simp [familyDim]
    · apply le_csInf hne
      intro z hz
      rcases hz with ⟨F, hF, rfl⟩
      exact familyDim_neg_one_le F

  have hcorrectedDiscrete :
      correctedDim (discreteDiffeology X) = ((0 : ℤ) : WithTop ℤ) := by
    have hGenPoints : Gen (discreteDiffeology X) (pointPlots X) :=
      ⟨hdiscrete, generated_points⟩
    have hmemPoint :
        familyDim (pointPlots X) ∈
          familyDim '' {F : Set (Plot X) |
            Gen (discreteDiffeology X) F ∧ ∃ p ∈ F, p.U.Nonempty} := by
      refine ⟨pointPlots X, ⟨hGenPoints, ?_⟩, rfl⟩
      exact ⟨pointPlot x0, ⟨x0, rfl⟩, pointPlot_U_nonempty x0⟩
    apply le_antisymm
    · calc
        correctedDim (discreteDiffeology X) ≤ familyDim (pointPlots X) := by
          unfold correctedDim
          exact csInf_le (corrected_bdd _) hmemPoint
        _ = ((0 : ℤ) : WithTop ℤ) := pointPlots_familyDim
    · exact corrected_nonneg _ hdiscrete

  have one_le_of_pos : ∀ z : WithTop ℤ, 0 < z → 1 ≤ z := by
    intro z hz
    induction z using WithTop.recTopCoe with
    | top => exact le_top
    | coe z =>
      have hz' : (0 : ℤ) < z := by exact_mod_cast hz
      have hz1 : (1 : ℤ) ≤ z := by omega
      exact_mod_cast hz1

  refine ⟨hdiscrete, hliteral, hcorrectedDiscrete, ?_⟩
  intro D hD
  constructor
  · intro hzero
    have hex : ∃ F : Set (Plot X),
        Gen D F ∧ (∃ p ∈ F, p.U.Nonempty) ∧
          familyDim F ≤ ((0 : ℤ) : WithTop ℤ) := by
      by_contra hn
      have hpos (F : Set (Plot X)) (hG : Gen D F)
          (hN : ∃ p ∈ F, p.U.Nonempty) : 0 < familyDim F := by
        apply not_le.mp
        intro hle
        exact hn ⟨F, hG, hN, hle⟩
      have hOne : (1 : WithTop ℤ) ≤ correctedDim D := by
        unfold correctedDim
        apply le_csInf (corrected_nonempty D hD)
        intro z hz
        rcases hz with ⟨F, hF, rfl⟩
        exact one_le_of_pos (familyDim F) (hpos F hF.1 hF.2)
      rw [hzero] at hOne
      have hbad : (1 : ℤ) ≤ (0 : ℤ) := by exact_mod_cast hOne
      omega
    rcases hex with ⟨F, hGen, _hFnonempty, hFle⟩
    have hFsub : F ⊆ discreteDiffeology X := by
      intro p hp
      by_cases hpU : p.U.Nonempty
      · have hp_le : (plotDim p : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) :=
          (plotDim_le_familyDim hp).trans hFle
        rw [plotDim, if_pos hpU] at hp_le
        have hnle : (p.n : ℤ) ≤ 0 := by exact_mod_cast hp_le
        have hn : p.n = 0 := by omega
        change OMA.S_mo_508027.IsLocallyConstant p.f
        intro x
        refine ⟨Set.univ, isOpen_univ, Set.mem_univ x, ?_⟩
        intro y _
        have hsub : Subsingleton (EuclideanSpace ℝ (Fin p.n)) := by
          rw [hn]
          infer_instance
        have hxy : y.1 = x.1 := @Subsingleton.elim _ hsub y.1 x.1
        have hyx : y = x := Subtype.ext hxy
        rw [hyx]
      · change OMA.S_mo_508027.IsLocallyConstant p.f
        intro x
        exact (hpU ⟨x.1, x.2⟩).elim
    have hDsub : D ⊆ discreteDiffeology X := by
      rw [← hGen.2]
      exact generated_subset hdiscrete hFsub
    exact Subset.antisymm hDsub (discrete_le hD)
  · intro hEq
    rw [hEq]
    exact hcorrectedDiscrete
