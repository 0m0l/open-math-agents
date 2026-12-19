import OMAStatements.S_mo_203055

open OMA.S_mo_203055
open Filter Topology

lemma mo203055_sc_iff {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X : Type} [TopologicalSpace X] (f : X → unitary (H →L[ℂ] H)) :
    @Continuous X _ _ (strongTop H) f ↔ ∀ v : H, Continuous fun x => (f x : H →L[ℂ] H) v := by
  unfold strongTop
  rw [continuous_induced_rng, continuous_pi_iff]
  rfl

lemma mo203055_act_cont {X : Type} [TopologicalSpace X] {H : Type} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (A : X → H →L[ℂ] H) (hA : ∀ w, Continuous fun x => A x w)
    (hn : ∀ x w, ‖A x w‖ = ‖w‖) (W : X → H) (hW : Continuous W) :
    Continuous fun x => A x (W x) := by
  rw [continuous_iff_continuousAt]
  intro x0
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun x => ‖W x - W x0‖) (𝓝 x0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (hW.tendsto x0)
  have h2 : Tendsto (fun x => ‖A x (W x0) - A x0 (W x0)‖) (𝓝 x0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 ((hA (W x0)).tendsto x0)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) (by simpa using h1.add h2)
  calc ‖A x (W x) - A x0 (W x0)‖
      = ‖A x (W x - W x0) + (A x (W x0) - A x0 (W x0))‖ := by
        rw [map_sub]; congr 1; abel
    _ ≤ ‖A x (W x - W x0)‖ + ‖A x (W x0) - A x0 (W x0)‖ := norm_add_le _ _
    _ = ‖W x - W x0‖ + ‖A x (W x0) - A x0 (W x0)‖ := by rw [hn]

theorem OMA.solution : type_of% @OMA.S_mo_203055.main := by
  intro H _ _ _ G _ _ ρ hρ
  let _ : TopologicalSpace (unitary (H →L[ℂ] H)) := strongTop H
  have hid : ∀ w : H, Continuous fun u : unitary (H →L[ℂ] H) => (u : H →L[ℂ] H) w :=
    (mo203055_sc_iff (H := H) (X := unitary (H →L[ℂ] H)) id).1 continuous_id
  refine ⟨?_, ?_, ?_⟩
  · refine (mo203055_sc_iff _).2 fun v => ?_
    exact mo203055_act_cont (fun q : G × unitary (H →L[ℂ] H) => (ρ q.1 : H →L[ℂ] H))
      (fun w => (hρ w).comp continuous_fst) (fun q w => Unitary.norm_map _ w)
      (fun q => (q.2 : H →L[ℂ] H) v) ((hid v).comp continuous_snd)
  · refine (mo203055_sc_iff _).2 fun v => ?_
    exact mo203055_act_cont
      (fun q : unitary (H →L[ℂ] H) × unitary (H →L[ℂ] H) => (q.1 : H →L[ℂ] H))
      (fun w => (hid w).comp continuous_fst) (fun q w => Unitary.norm_map _ w)
      (fun q => (q.2 : H →L[ℂ] H) v) ((hid v).comp continuous_snd)
  · refine (mo203055_sc_iff _).2 fun v => ?_
    rw [continuous_iff_continuousAt]
    intro u0
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have e : ∀ (u : unitary (H →L[ℂ] H)) (x : H),
        (u : H →L[ℂ] H) (((star u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) x) = x := by
      intro u x
      calc (u : H →L[ℂ] H) (((star u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) x)
          = ((u * star u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) x := rfl
        _ = x := by rw [Unitary.mul_star_self]; rfl
    set w0 : H := ((star u0 : unitary (H →L[ℂ] H)) : H →L[ℂ] H) v with hw0
    have h2 : Tendsto (fun u : unitary (H →L[ℂ] H) => ‖(u : H →L[ℂ] H) w0 - (u0 : H →L[ℂ] H) w0‖)
        (𝓝 u0) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 ((hid w0).tendsto u0)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun u => ?_) h2
    have hv : (u0 : H →L[ℂ] H) w0 = v := e u0 v
    refine le_of_eq ?_
    calc ‖((star u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) v - ((star u0 : unitary (H →L[ℂ] H)) :
            H →L[ℂ] H) v‖
        = ‖(u : H →L[ℂ] H) (((star u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) v -
            ((star u0 : unitary (H →L[ℂ] H)) : H →L[ℂ] H) v)‖ := (Unitary.norm_map u _).symm
      _ = ‖v - (u : H →L[ℂ] H) w0‖ := by rw [map_sub, e u v]
      _ = ‖(u : H →L[ℂ] H) w0 - (u0 : H →L[ℂ] H) w0‖ := by rw [hv, norm_sub_rev]
