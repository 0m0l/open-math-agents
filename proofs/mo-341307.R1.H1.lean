import OMAReductions.R_mo_341307_R1

-- Credit: @bigdegenenergy

open Set Filter OMA.S_mo_341307
open scoped Topology BigOperators

namespace Mo341307One

private theorem generated {n c : ℕ} {Y V : Set (Fin n → ℂ)} {g : (Fin n → ℂ) → ℂ}
    (hg : IsSymbolicPowerSection Y c V g)
    (fac : ∀ (x : Fin n → ℂ) (m : ℕ) (W : Set (Fin n → ℂ)),
      IsOpen W → x ∈ W → W ⊆ V → ∀ f, IsSymbolicPowerSection Y (c * m) W f →
      ∃ h, AnalyticAt ℂ h x ∧ f =ᶠ[𝓝 x] (fun z => h z * g z ^ m)) :
    ReesAlgebraFGOn Y c V := by
  classical
  refine ⟨1, fun _ => 1, fun _ => g, ?_, ?_⟩
  · intro i
    simpa using hg
  · intro x _ m W hW hx hWV f hf
    obtain ⟨h, ha, he⟩ := fac x m W hW hx hWV f hf
    obtain ⟨A, hEq, hAx, hA⟩ := eventually_nhds_iff.mp he
    obtain ⟨r, hr, hB⟩ := ha.exists_ball_analyticOnNhd
    refine ⟨W ∩ A ∩ Metric.ball x r, (hW.inter hAx).inter Metric.isOpen_ball,
      ⟨⟨hx, hA⟩, Metric.mem_ball_self hr⟩, fun z hz => hz.1.1,
      {fun _ => m}, fun _ => h, ?_, ?_⟩
    · intro a ha'
      rw [Finset.mem_singleton] at ha'
      subst a
      exact ⟨by simp, hB.mono fun z hz => hz.2⟩
    · intro z hz
      simpa using hEq z hz.1.2

private theorem free {n c : ℕ} {Y V : Set (Fin n → ℂ)}
    (h : ∀ y ∈ Y ∩ V, c = 0) : ReesAlgebraFGOn Y c V := by
  apply generated (g := fun _ => 1)
  · refine ⟨fun _ _ => analyticAt_const, ?_⟩
    intro y hy k hk
    have := h y hy
    omega
  · intro x m W hW hx hWV f hf
    exact ⟨f, hf.1 x hx, Eventually.of_forall (fun z => by simp)⟩

private theorem full {n c : ℕ} {Y V : Set (Fin n → ℂ)}
    (h : V ⊆ Y) : ReesAlgebraFGOn Y c V := by
  by_cases hc : c = 0
  · exact free fun _ _ => hc
  apply generated (g := fun _ => 0)
  · refine ⟨fun _ _ => analyticAt_const, ?_⟩
    intro y hy k hk
    cases k with
    | zero => ext v; simp
    | succ k => simp
  · intro x m W hW hx hWV f hf
    refine ⟨f, hf.1 x hx, ?_⟩
    filter_upwards [hW.mem_nhds hx] with z hz
    by_cases hm : m = 0
    · simp [hm]
    have hz0 := hf.2 z ⟨h (hWV hz), hz⟩ 0 (Nat.mul_pos (Nat.pos_of_ne_zero hc) (Nat.pos_of_ne_zero hm))
    have := congrArg (fun D : ContinuousMultilinearMap ℂ (fun _ : Fin 0 => Fin n → ℂ) ℂ =>
      D (fun _ => 0)) hz0
    have hfz : f z = 0 := by simpa [iteratedFDeriv_zero_apply] using this
    simp [hfz]

private noncomputable def coord : (Fin 1 → ℂ) ≃L[ℂ] ℂ :=
  ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ)

private theorem coord_tendsto_zero : Tendsto coord (𝓝 0) (𝓝 0) := by
  simpa only [map_zero] using (coord.continuous.continuousAt (x := 0)).tendsto

private theorem changeCoord (f : (Fin 1 → ℂ) → ℂ) (k : ℕ) :
    iteratedFDeriv ℂ k f 0 = 0 ↔ iteratedDeriv k (f ∘ coord.symm) 0 = 0 := by
  have he := coord.symm.iteratedFDerivWithin_comp_right f (s := Set.univ)
    uniqueDiffOn_univ (x := (0 : ℂ)) (Set.mem_univ _) k
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ, map_zero] at he
  constructor
  · intro h
    rw [h] at he
    rw [iteratedDeriv_eq_iteratedFDeriv, he]
    simp
  · intro h
    ext v
    have h' := congrArg (fun D : ContinuousMultilinearMap ℂ (fun _ : Fin k => ℂ) ℂ =>
      D (fun i => coord (v i))) he
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, h, smul_zero] at h'
    simpa using h'.symm

private theorem isolated {c : ℕ} {Y V : Set (Fin 1 → ℂ)}
    (hY : Y ∩ V ⊆ {0}) (h0 : (0 : Fin 1 → ℂ) ∈ Y) : ReesAlgebraFGOn Y c V := by
  let g : (Fin 1 → ℂ) → ℂ := fun z => coord z ^ c
  apply generated (g := g)
  · refine ⟨fun z _ => (coord.analyticAt z).pow c, ?_⟩
    intro y hy k hk
    have hy0 : y = 0 := hY hy
    subst y
    apply (changeCoord g k).mpr
    have he : g ∘ coord.symm = (fun z : ℂ => z ^ c) := by
      funext z
      simp [g, Function.comp_def]
    rw [he]
    have ha : AnalyticAt ℂ (fun z : ℂ => z ^ c) 0 := by fun_prop
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mp _ k hk
    exact (natCast_le_analyticOrderAt ha).2 ⟨fun _ => 1, analyticAt_const, by simp⟩
  · intro x m W hW hx hWV f hf
    by_cases hx0 : x = 0
    · subst x
      have ha : AnalyticAt ℂ (f ∘ coord.symm) 0 := by
        have hf' : AnalyticAt ℂ f (coord.symm 0) := by simpa using hf.1 0 hx
        exact hf'.comp (coord.symm.analyticAt 0)
      have ho : (↑(c * m) : ℕ∞) ≤ analyticOrderAt (f ∘ coord.symm) 0 :=
        (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).2
          fun k hk => (changeCoord f k).mp (hf.2 0 ⟨h0, hx⟩ k hk)
      obtain ⟨b, hb, he⟩ := (natCast_le_analyticOrderAt ha).mp ho
      refine ⟨b ∘ coord, ?_, ?_⟩
      · exact (show AnalyticAt ℂ b (coord 0) by simpa using hb).comp (coord.analyticAt 0)
      · filter_upwards [coord_tendsto_zero.eventually he] with z hz
        simpa [g, Function.comp_def, smul_eq_mul, pow_mul, mul_comm] using hz
    · have he : coord x ≠ 0 := fun hz => hx0 (coord.injective (hz.trans coord.map_zero.symm))
      have hg : AnalyticAt ℂ g x := (coord.analyticAt x).pow c
      have hne : g x ^ m ≠ 0 := pow_ne_zero _ (pow_ne_zero _ he)
      refine ⟨fun z => f z / g z ^ m, (hf.1 x hx).div (hg.pow m) hne, ?_⟩
      have hn : ∀ᶠ z in 𝓝 x, g z ^ m ≠ 0 := ((hg.pow m).continuousAt).eventually_ne hne
      filter_upwards [hn] with z hz
      exact (div_mul_cancel₀ (f z) hz).symm

private theorem localShape {U Y : Set (Fin 1 → ℂ)} (hU : (0 : Fin 1 → ℂ) ∈ U)
    (hY : IsAnalyticSubset U Y) : ∃ T : Set (Fin 1 → ℂ),
      IsOpen T ∧ 0 ∈ T ∧ T ⊆ U ∧ (T ⊆ Y ∨ Y ∩ T ⊆ {0}) := by
  obtain ⟨W, hW, hW0, hWU, k, f, hf, hEq⟩ := hY.2 0 hU
  have ha (j : Fin k) : AnalyticAt ℂ (f j ∘ coord.symm) 0 := by
    have hf' : AnalyticAt ℂ (f j) (coord.symm 0) := by simpa using hf j 0 hW0
    exact hf'.comp (coord.symm.analyticAt 0)
  have ht := coord_tendsto_zero
  have finish (P : (Fin 1 → ℂ) → Prop) (hp : ∀ᶠ z in 𝓝 (0 : Fin 1 → ℂ), P z) :
      ∃ T : Set (Fin 1 → ℂ), IsOpen T ∧ 0 ∈ T ∧ T ⊆ W ∧ ∀ z ∈ T, P z := by
    obtain ⟨A, hA, hAo, hA0⟩ := eventually_nhds_iff.mp hp
    exact ⟨W ∩ A, hW.inter hAo, ⟨hW0, hA0⟩, fun _ hz => hz.1, fun z hz => hA z hz.2⟩
  by_cases hall : ∀ j, ∀ᶠ z in 𝓝 (0 : ℂ), (f j ∘ coord.symm) z = 0
  · have he : ∀ᶠ z in 𝓝 (0 : Fin 1 → ℂ), ∀ j, f j z = 0 := by
      apply Filter.eventually_all.mpr
      intro j
      simpa [Function.comp_def] using ht.eventually (hall j)
    obtain ⟨T, hT, hT0, hTW, hfT⟩ := finish _ he
    refine ⟨T, hT, hT0, hTW.trans hWU, Or.inl ?_⟩
    intro z hz
    have hz' : z ∈ Y ∩ W := hEq.symm ▸ (show z ∈ {z ∈ W | ∀ j, f j z = 0} from ⟨hTW hz, hfT z hz⟩)
    exact hz'.1
  · obtain ⟨j, hj⟩ := Classical.not_forall.mp hall
    have he := (ha j).eventually_eq_zero_or_eventually_ne_zero.resolve_left hj
    have he' : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → (f j ∘ coord.symm) z ≠ 0 := by
      simpa using (eventually_nhdsWithin_iff.mp he)
    have he'' : ∀ᶠ z in 𝓝 (0 : Fin 1 → ℂ), z ≠ 0 → f j z ≠ 0 := by
      filter_upwards [ht.eventually he'] with z hz hn
      simpa [Function.comp_def] using hz (fun h => hn (coord.injective (h.trans coord.map_zero.symm)))
    obtain ⟨T, hT, hT0, hTW, hfT⟩ := finish _ he''
    refine ⟨T, hT, hT0, hTW.trans hWU, Or.inr ?_⟩
    intro z hz
    have hz' : z ∈ {z ∈ W | ∀ j, f j z = 0} := hEq ▸ (show z ∈ Y ∩ W from ⟨hz.1, hTW hz.2⟩)
    exact by_contra fun hn => hfT z hz.2 hn (hz'.2 j)

private theorem shrink {n : ℕ} {T : Set (Fin n → ℂ)} (hT : IsOpen T) (h0 : 0 ∈ T) :
    ∃ V, IsOpen V ∧ 0 ∈ V ∧ IsCompact (closure V) ∧ closure V ⊆ T := by
  obtain ⟨V, hV, h0V, hVT, hC⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := (0 : Fin n → ℂ))) hT (Set.singleton_subset_iff.mpr h0)
  exact ⟨V, hV, Set.singleton_subset_iff.mp h0V, hC, hVT⟩

end Mo341307One

open Mo341307One in
theorem OMA.solution : OMA.R_mo_341307_R1.H1 := by
  intro n c U Y hn hU hU0 hY
  have hc : n = 0 ∨ n = 1 := by omega
  rcases hc with rfl | rfl
  · obtain ⟨V, hV, hV0, hC, hVU⟩ := shrink hU hU0
    refine ⟨V, hV, hV0, hC, hVU, ?_⟩
    by_cases hy : (0 : Fin 0 → ℂ) ∈ Y
    · exact full (fun z hz => (Subsingleton.elim z 0).symm ▸ hy)
    · exact free (fun z hz => False.elim (hy ((Subsingleton.elim z 0) ▸ hz.1)))
  · obtain ⟨T, hT, hT0, hTU, hs⟩ := localShape hU0 hY
    obtain ⟨V, hV, hV0, hC, hVT⟩ := shrink hT hT0
    have hVsub : V ⊆ T := subset_closure.trans hVT
    refine ⟨V, hV, hV0, hC, hVT.trans hTU, ?_⟩
    rcases hs with hs | hs
    · exact full (hVsub.trans hs)
    · have hIso : Y ∩ V ⊆ {0} := fun z hz => hs ⟨hz.1, hVsub hz.2⟩
      by_cases hy : (0 : Fin 1 → ℂ) ∈ Y
      · exact isolated hIso hy
      · exact free fun z hz => False.elim (hy ((show z = 0 from hIso hz) ▸ hz.1))
