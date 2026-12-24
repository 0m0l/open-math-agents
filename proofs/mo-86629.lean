import OMAStatements.S_mo_86629
import Mathlib.Tactic.Ring

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_86629.main := by
  intro α X I J _ l _ u size C M obs target pair lap curv compact bounds cont sep
    start regular deriv terminal
  have conserve (a : α) (i : I) : obs i (u a) = pair a i 1 := by
    have zero (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt (pair a i) 0 t := by
      convert deriv a i t ht using 1
      ring
    obtain ⟨t, _, he⟩ := exists_hasDerivAt_eq_slope (pair a i) (fun _ => 0)
      zero_lt_one (regular a i) zero
    rw [← start a i]
    exact (sub_eq_zero.mp (by simpa using he.symm : pair a i 1 - pair a i 0 = 0)).symm
  let f (x : X) (i : I) := obs i x
  have hf : Continuous f := continuous_pi cont
  have limit : Tendsto (f ∘ u) l (𝓝 target) := by
    rw [tendsto_pi_nhds]
    intro i
    simp only [Function.comp_apply, f, conserve]
    exact terminal i
  let K := {x : X | ∀ j, size j x ≤ C j * M}
  have hK : IsCompact K := compact _
  have mem : ∀ᶠ a in l, u a ∈ K := bounds
  have hit : target ∈ f '' K :=
    (hK.image hf).isClosed.mem_of_tendsto limit (mem.mono fun a ha => ⟨u a, ha, rfl⟩)
  obtain ⟨k, _, hk⟩ := hit
  have identify (x : X) (h : f x = target) : x = k :=
    sep x k (fun i => congrFun (h.trans hk.symm) i)
  refine ⟨k, ⟨fun i => congrFun hk i, ?_⟩, fun x hx => identify x (funext hx.1)⟩
  rw [tendsto_def]
  intro s hs
  obtain ⟨o, sub, op, ko⟩ := mem_nhds_iff.mp hs
  have outside : target ∈ (f '' (K \ o))ᶜ := by
    rintro ⟨x, ⟨_, hx⟩, h⟩
    exact hx ((identify x h).symm ▸ ko)
  have avoid := limit.eventually
    (((hK.diff op).image hf).isClosed.isOpen_compl.mem_nhds outside)
  filter_upwards [mem, avoid] with a ha hb
  apply sub
  by_contra hn
  exact hb ⟨u a, ⟨ha, hn⟩, rfl⟩
