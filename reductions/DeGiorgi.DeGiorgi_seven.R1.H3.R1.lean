import OMAReductions.R_DeGiorgi_DeGiorgi_seven_R1

/-!
Slide a coordinate direction until its derivative first becomes nonnegative
relative to the vertical derivative. Exterior estimates rule out loss of
contact at infinity. The interior contact principle then gives equality.
-/

namespace OMA.R_DeGiorgi_DeGiorgi_seven_R1_H3_R1

open Filter Topology Metric

/-- For each coordinate a one-sided comparison suffices outside a ball. -/
def H1 : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 7) → ℝ, DeGiorgi.IsBoundedSolution u → DeGiorgi.HasPositiveDeriv u →
    (∀ x : EuclideanSpace ℝ (Fin 7),
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 7) (1 : ℝ))) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 7) (1 : ℝ))) atBot (𝓝 (-1))) →
    ∀ i : Fin 7, ∃ b R : ℝ, ∀ x, R ≤ ‖x‖ →
      b * fderiv ℝ u x (EuclideanSpace.single 0 (1 : ℝ)) ≤
        fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ))

/-- A strictly increasing direction has a positive relative gap at infinity. -/
def H2 : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 7) → ℝ, DeGiorgi.IsBoundedSolution u → DeGiorgi.HasPositiveDeriv u →
    (∀ x : EuclideanSpace ℝ (Fin 7),
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 7) (1 : ℝ))) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 7) (1 : ℝ))) atBot (𝓝 (-1))) →
    ∀ v : EuclideanSpace ℝ (Fin 7), (∀ x, 0 < fderiv ℝ u x v) →
      ∃ ε R : ℝ, 0 < ε ∧ ∀ x, R ≤ ‖x‖ →
        ε * fderiv ℝ u x (EuclideanSpace.single 0 (1 : ℝ)) ≤ fderiv ℝ u x v

/-- Interior strong minimum principle for a nonnegative directional derivative. -/
def H3 : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 7) → ℝ, DeGiorgi.IsBoundedSolution u →
    ∀ v : EuclideanSpace ℝ (Fin 7), (∀ x, 0 ≤ fderiv ℝ u x v) →
      (∃ x, fderiv ℝ u x v = 0) → ∀ x, fderiv ℝ u x v = 0

private lemma global_bound {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    {q : E → ℝ} (hq : Continuous q) {b R : ℝ} (hout : ∀ x, R ≤ ‖x‖ → b ≤ q x) :
    ∃ m : ℝ, b ≤ m ∧ (∀ x, m ≤ q x) ∨ (m < b ∧ IsLeast (Set.range q) m) := by
  obtain ⟨y, _, hy⟩ := (isCompact_closedBall (0 : E) (max R 0)).exists_isMinOn
    (nonempty_closedBall.mpr (le_max_right _ _)) hq.continuousOn
  have cover (x : E) : b ≤ q x ∨ q y ≤ q x := by
    by_cases h : R ≤ ‖x‖
    · exact .inl (hout x h)
    · exact .inr (hy (show x ∈ closedBall (0 : E) (max R 0) by
        rw [mem_closedBall, dist_zero_right]
        exact (le_of_not_ge h).trans (le_max_left _ _)))
  rcases le_or_gt b (q y) with h | h
  · exact ⟨b, .inl ⟨le_rfl, fun x => (cover x).elim id (h.trans ·)⟩⟩
  · refine ⟨q y, .inr ⟨h, ⟨y, rfl⟩, ?_⟩⟩
    rintro _ ⟨x, rfl⟩
    exact (cover x).elim (h.le.trans ·) id

theorem main : H1 → H2 → H3 → OMA.R_DeGiorgi_DeGiorgi_seven_R1.H3 := by
  intro outer gap contact u hu hp limits
  let e := fun i : Fin 7 => EuclideanSpace.single i (1 : ℝ)
  let D := fderiv ℝ u
  have pos (x) : 0 < D x (e 0) := by
    have h := hp x
    rw [(hu.regular.differentiable (by norm_num) x).lineDeriv_eq_fderiv] at h
    exact h
  have dc : Continuous D := hu.regular.continuous_fderiv (by norm_num)
  suffices ∀ i : Fin 7, ∃ c : ℝ, ∀ x, D x (e i) = c * D x (e 0) by
    choose c hc using this
    exact ⟨c, fun x i => hc i x⟩
  intro i
  let q := fun x => D x (e i) / D x (e 0)
  have qc : Continuous q :=
    (dc.clm_apply continuous_const).div (dc.clm_apply continuous_const) (fun x => (pos x).ne')
  obtain ⟨b, R, hb⟩ := outer u hu hp limits i
  obtain ⟨m, hm⟩ := global_bound qc (b := b) (R := R)
    (fun x hx => (le_div_iff₀ (pos x)).mpr (hb x hx))
  have lb : BddBelow (Set.range q) := by
    rcases hm with ⟨_, h⟩ | ⟨_, h⟩
    · exact ⟨m, Set.forall_mem_range.mpr h⟩
    · exact ⟨m, h.2⟩
  let c := sInf (Set.range q)
  let v := e i - c • e 0
  have val (x) : D x v = D x (e i) - c * D x (e 0) := by
    simp [v]
  have nn (x) : 0 ≤ D x v := by
    rw [val, sub_nonneg, ← le_div_iff₀ (pos x)]
    exact csInf_le lb (Set.mem_range_self x)
  have touch : ∃ x, D x v = 0 := by
    by_contra! miss
    obtain ⟨ε, S, hε, he⟩ := gap u hu hp limits v (fun x => lt_of_le_of_ne (nn x) (miss x).symm)
    have raised (x) (hx : S ≤ ‖x‖) : c + ε ≤ q x := by
      have h : ε * D x (e 0) ≤ D x v := he x hx
      rw [val] at h
      exact (le_div_iff₀ (pos x)).mpr (by rw [add_mul]; linarith)
    obtain ⟨a, ⟨ha, h⟩ | ⟨_, h⟩⟩ := global_bound qc raised
    · have ac : a ≤ c := le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr h)
      linarith
    · have ac : a = c := h.csInf_eq.symm
      obtain ⟨x, hx⟩ := h.1
      have eq : D x (e i) = c * D x (e 0) := (div_eq_iff (pos x).ne').mp (hx.trans ac)
      exact miss x (by rw [val, eq, sub_self])
  exact ⟨c, fun x => sub_eq_zero.mp ((val x).symm.trans (contact u hu v nn touch x))⟩

end OMA.R_DeGiorgi_DeGiorgi_seven_R1_H3_R1
