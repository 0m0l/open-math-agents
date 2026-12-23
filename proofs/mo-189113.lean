import OMAStatements.S_mo_189113

open Set Filter
open scoped Topology

namespace OMA.Mo189113

private theorem secondDeriv_eq_zero {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hf : ∀ y ∈ s, f y = 0) {x : ℝ} (hx : x ∈ s) :
    deriv (deriv f) x = 0 := by
  have hd : ∀ y ∈ s, deriv f y = 0 := by
    intro y hy
    have he : f =ᶠ[𝓝 y] (fun _ : ℝ => (0 : ℝ)) :=
      by
        filter_upwards [hs.mem_nhds hy] with z hz
        exact hf z hz
    simpa using he.deriv_eq
  have he : deriv f =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) :=
    by
      filter_upwards [hs.mem_nhds hx] with y hy
      exact hd y hy
  simpa using he.deriv_eq

end OMA.Mo189113

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_189113.main) := by
  classical
  rintro ⟨F, hpos, hbound⟩
  let Ω : Set (EuclideanSpace ℝ (Fin 3)) := {0}ᶜ
  let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => if x = 0 then 1 else 0
  have hopen : IsOpen Ω := isClosed_singleton.isOpen_compl
  have hfront : frontier Ω = {0} := by
    change frontier ({0} : Set (EuclideanSpace ℝ (Fin 3)))ᶜ = {0}
    rw [frontier_compl, frontier, closure_singleton, interior_singleton, sdiff_empty]
  have hzero : ∀ x ∈ Ω, u x = 0 := by
    intro x hx
    have hx' : x ≠ 0 := hx
    simp [u, hx']
  have hb : ∀ x ∈ frontier Ω, u x = 1 := by
    rw [hfront]
    intro x hx
    have hx' : x = 0 := hx
    simp [u, hx']
  have hr : ∀ x ∈ Ω, 0 ≤ u x ∧ u x ≤ 1 := by
    intro x hx
    simp [hzero x hx]
  have hl : ∀ x ∈ Ω, ∑ i : Fin 3,
      deriv (fun s => deriv (fun r => u (WithLp.toLp 2 (Function.update x.ofLp i r))) s)
        (x.ofLp i) = 0 := by
    intro x hx
    apply Finset.sum_eq_zero
    intro i _
    let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun r =>
      WithLp.toLp 2 (Function.update x.ofLp i r)
    have hg : Continuous g :=
      (PiLp.continuous_toLp 2 _).comp (continuous_const.update i continuous_id)
    apply OMA.Mo189113.secondDeriv_eq_zero (s := g ⁻¹' Ω) (hopen.preimage hg)
    · exact fun y hy => hzero (g y) hy
    · change g (x.ofLp i) ∈ Ω
      simpa [g] using hx
  let x : EuclideanSpace ℝ (Fin 3) := PiLp.single 2 0 1
  have hnorm : ‖x‖ = 1 := by simp [x, PiLp.norm_single]
  have hx : x ∈ Ω := by
    change x ≠ 0
    intro he
    simp [he] at hnorm
  have hd : Metric.infDist x (frontier Ω) = 1 := by
    rw [hfront, Metric.infDist_singleton, dist_zero_right, hnorm]
  have h := hbound Ω u hopen hb hr hl 1 zero_lt_one x hx
  rw [hd, hzero x hx] at h
  exact (not_le_of_gt (hpos 1 1 zero_lt_one zero_lt_one)) h
