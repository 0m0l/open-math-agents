import OMAStatements.S_mo_90405
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_90405.main := by
  intro G Q _ _ q hq H _ p hev hinj M F S hS ε hε h
  classical
  choose φ hSch hbd hF hsupp using h
  let f : ℕ → G → ℂ := fun k g => φ k (p k g)
  have hmem : ∀ k, f k ∈ Set.pi Set.univ (fun _ : G => Metric.closedBall (0:ℂ) M) := by
    intro k g _
    simpa [f] using hbd k (p k g)
  have hcpt : IsCompact (Set.pi Set.univ (fun _ : G => Metric.closedBall (0:ℂ) M)) :=
    isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨g, _, hg⟩ := hcpt.ultrafilter_le_nhds (U.map f) (by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    exact univ_mem' hmem)
  have hlim : ∀ a, Tendsto (fun k => f k a) U (𝓝 (g a)) := by
    intro a
    have : Tendsto f U (𝓝 g) := hg
    exact (tendsto_pi_nhds.1 this) a
  have hwd : ∀ a b, q a = q b → g a = g b := by
    intro a b hab
    refine tendsto_nhds_unique (hlim a) ((hlim b).congr' ?_)
    filter_upwards [hU (hev a b hab)] with k hk
    simp [f, hk]
  let s := Function.surjInv hq
  have hs : ∀ y, q (s y) = y := Function.surjInv_eq hq
  refine ⟨fun y => g (s y), ?_, ?_, ?_⟩
  · intro n x A hA u
    let x' : Fin n → G := fun i => s (x i)
    have e : ∀ i j, g (s ((x i)⁻¹ * x j)) = g ((x' i)⁻¹ * x' j) := by
      intro i j
      apply hwd
      simp [x', hs]
    have T : Tendsto (fun k => ∑ i, ‖∑ j, (f k ((x' i)⁻¹ * x' j) * A i j) * u j‖ ^ 2) U
        (𝓝 (∑ i, ‖∑ j, (g ((x' i)⁻¹ * x' j) * A i j) * u j‖ ^ 2)) := by
      apply tendsto_finset_sum
      intro i _
      refine (Tendsto.norm ?_).pow 2
      apply tendsto_finset_sum
      intro j _
      exact ((hlim _).mul_const _).mul_const _
    simp only [e]
    refine le_of_tendsto T (Eventually.of_forall fun k => ?_)
    have := hSch k n (fun i => p k (x' i)) A hA u
    simpa [f, map_mul, map_inv] using this
  · refine (hS.image q).subset ?_
    intro y hy
    by_contra hc
    apply hy
    show g (s y) = 0
    refine tendsto_nhds_unique (hlim (s y)) (tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_))
    show (0:ℂ) = φ k (p k (s y))
    by_contra hne
    obtain ⟨t, ht, hpt⟩ := hsupp k (Ne.symm hne)
    exact hc ⟨t, ht, by rw [hinj k _ _ hpt, hs]⟩
  · intro a ha
    have : g (s (q a)) = g a := hwd _ _ (hs _)
    show ‖g (s (q a)) - 1‖ ≤ ε
    rw [this]
    exact le_of_tendsto ((hlim a).sub_const 1).norm (Eventually.of_forall fun k => hF k a ha)
