import OMAStatements.S_mo_445269

open OMA.S_mo_445269
open BoxIntegral BoxIntegral.IntegrationParams MeasureTheory Set Filter

theorem OMA.solution : type_of% @OMA.S_mo_445269.main := by
  classical
  intro n E _ _ _ f Df S C Δ hconv hclosed hne hS hcont hderiv hdiv hjump
  let I : Box (Fin (n + 1)) := ⟨fun _ => 0, fun _ => 1, fun _ => zero_lt_one⟩
  have hI : Box.Icc I = Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) :=
    Box.Icc_eq_pi
  rw [← hI] at hcont hderiv hdiv hjump
  have hface (i : Fin (n + 1)) :
      integral (I.face i) GP (fun x => f (i.insertNth (I.upper i) x) i) BoxAdditiveMap.volume -
      integral (I.face i) GP (fun x => f (i.insertNth (I.lower i) x) i) BoxAdditiveMap.volume =
      Δ i := by
    have hc : ContinuousOn (fun x => f x i) I.Icc :=
      (continuous_apply i).comp_continuousOn hcont
    have hl := I.lower_le_upper i
    have htop := Box.continuousOn_face_Icc hc (right_mem_Icc.mpr hl)
    have hbot := Box.continuousOn_face_Icc hc (left_mem_Icc.mpr hl)
    have ht := integrable_of_continuousOn (l := GP) htop volume
    have hb := integrable_of_continuousOn (l := GP) hbot volume
    change Integrable (I.face i) GP (fun x => f (i.insertNth (I.upper i) x) i)
      BoxAdditiveMap.volume at ht
    change Integrable (I.face i) GP (fun x => f (i.insertNth (I.lower i) x) i)
      BoxAdditiveMap.volume at hb
    have heq : EqOn
        ((fun x => f (i.insertNth (I.upper i) x) i) -
         (fun x => f (i.insertNth (I.lower i) x) i))
        (fun _ => Δ i) (I.face i).Icc := by
      intro x hx
      have hm := I.mapsTo_insertNth_face_Icc (left_mem_Icc.mpr hl) hx
      simpa [I] using hjump i (i.insertNth (I.lower i) x) hm
    have hh : HasIntegral (I.face i) GP
        (fun _ => Δ i) BoxAdditiveMap.volume _ :=
      (hasIntegral_congr (I.face i) GP heq (fun _ _ => rfl) _).mp
        (ht.hasIntegral.sub hb.hasIntegral)
    simpa [BoxAdditiveMap.volume_apply, I] using hh.integral_eq.symm
  let g : (Fin (n + 1) → ℝ) → E := fun x => ∑ i, Df x (Pi.single i 1) i
  have hg : HasIntegral I GP g BoxAdditiveMap.volume (∑ i, Δ i) := by
    have hd := hasIntegral_GP_divergence_of_forall_hasDerivWithinAt I f Df (S ∩ I.Icc)
      (hS.mono inter_subset_left) (fun x hx => hcont x hx.2)
      (fun x hx => hderiv x ⟨hx.1, fun hs => hx.2 ⟨hs, hx.1⟩⟩)
    simpa only [hface] using hd
  obtain ⟨c, hc⟩ := hne
  let g' : (Fin (n + 1) → ℝ) → E := S.piecewise (fun _ => c) g
  let μ : Measure (Fin (n + 1) → ℝ) := volume
  have hAE : g =ᵐ[μ.restrict I] g' := by
    filter_upwards [(hS.ae_notMem μ).filter_mono (ae_mono Measure.restrict_le_self)] with x hx
    exact (piecewise_eq_of_notMem S _ _ hx).symm
  have hg' := hg.congr_ae hAE (show GP.bRiemann = false from rfl)
  refine hclosed.mem_of_tendsto hg'.tendsto ?_
  filter_upwards [GP.eventually_isPartition I] with π hπ
  change (∑ J ∈ π.boxes, μ.real J • g' (π.tag J)) ∈ C
  apply hconv.sum_mem (fun J _ => measureReal_nonneg)
  · rw [← π.toPrepartition.measure_iUnion_toReal μ,
      show π.toPrepartition.iUnion = (I : Set _) from π.isPartition_iff_iUnion_eq.mp hπ]
    change (volume : Measure (Fin (n + 1) → ℝ)).toBoxAdditive I = 1
    rw [Box.volume_apply]
    simp [I]
  · intro J _
    by_cases hx : π.tag J ∈ S
    · simpa only [g', piecewise_eq_of_mem S _ _ hx] using hc
    · change S.piecewise (fun _ => c) g (π.tag J) ∈ C
      rw [piecewise_eq_of_notMem S _ _ hx]
      simpa only [g, Pi.basisFun_apply] using hdiv _ ⟨π.tag_mem_Icc J, hx⟩
