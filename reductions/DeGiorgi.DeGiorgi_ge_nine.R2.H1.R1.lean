import OMAReductions.R_DeGiorgi_DeGiorgi_ge_nine_R2

-- Reduction DeGiorgi.DeGiorgi_ge_nine.R2.H1.R1 of step DeGiorgi.DeGiorgi_ge_nine.R2.H1
-- Credit: @chenran818

namespace OMA.R_DeGiorgi_DeGiorgi_ge_nine_R2_H1_R1

open EuclideanGeometry InnerProductSpace Set Filter Metric
open scoped Laplacian Gradient

private theorem far_from_scaled_graph (F : (EuclideanSpace ℝ (Fin 8)) → ℝ) (hF : Continuous F)
    (hFne : ∃ x, F x ≠ 0) {A R : ℝ} (hA : 0 < A) (hR : 0 < R) :
    ∃ α : ℝ, 0 < α ∧ α < A ∧ ∃ p : (EuclideanSpace ℝ (Fin 9)), p 0 = 0 ∧
      ∀ z : (EuclideanSpace ℝ (Fin 9)), α * z 0 = F (WithLp.toLp 2 (fun j : Fin 8 => α * z j.succ)) →
        R ≤ dist p z := by
  let proj (z : (EuclideanSpace ℝ (Fin 9))) : (EuclideanSpace ℝ (Fin 8)) := WithLp.toLp 2 (fun j : Fin 8 => z j.succ)
  let G : Set ((EuclideanSpace ℝ (Fin 9))) := {z | z 0 = F (proj z)}
  have hproj : Continuous proj := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro j
    exact PiLp.continuous_apply 2 (fun _ : Fin 9 => ℝ) j.succ
  have hG : IsClosed G :=
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 9 => ℝ) 0) (hF.comp hproj)
  obtain ⟨x,hx⟩ := hFne
  let q : (EuclideanSpace ℝ (Fin 9)) := WithLp.toLp 2 (Fin.cases (0 : ℝ) (fun j : Fin 8 => x j))
  have hq0 : q 0 = 0 := rfl
  have hqx : proj q = x := by
    ext j
    rfl
  have hq : q ∈ Gᶜ := by
    change ¬ q 0 = F (proj q)
    rw [hq0,hqx]
    exact hx.symm
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hG.isOpen_compl q hq
  let α := min (A/2) (ε/(2*(R+1)))
  have ha : 0 < α := lt_min (by positivity) (by positivity)
  have haA : α < A := (min_le_left _ _).trans_lt (by linarith)
  have haR : α*R < ε := by
    have h := min_le_right (A/2) (ε/(2*(R+1)))
    have h' := (le_div_iff₀ (by positivity : 0 < 2*(R+1))).mp h
    dsimp [α]
    nlinarith
  let p := α⁻¹ • q
  have hp0 : p 0 = 0 := by
    change α⁻¹ * q 0 = 0
    rw [hq0,mul_zero]
  refine ⟨α,ha,haA,p,hp0,?_⟩
  intro z hz
  have hzG : α • z ∈ G := by
    change α * z 0 = F (WithLp.toLp 2 (fun j : Fin 8 => α*z j.succ))
    exact hz
  have hd : ε ≤ dist (α • z) q := by
    by_contra! h
    exact (hball (Metric.mem_ball.mpr h)) hzG
  have hq' : α • p = q := by
    dsimp [p]
    rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  rw [← hq', dist_smul₀, Real.norm_eq_abs, abs_of_pos ha, dist_comm z p] at hd
  by_contra! h
  exact (not_lt_of_ge hd) ((mul_lt_mul_of_pos_left h ha).trans haR)


/-- Geometric input: the normalized angular ODE (Lemma 2.1) and the smooth
Bombieri–De Giorgi–Giusti graph with its precise asymptotics (Theorem 2,
del Pino–Kowalczyk–Wei, Annals 174 (2011)). Coordinates are split into 4+4. -/
def H1 : Prop :=
  ∃ (F : EuclideanSpace ℝ (Fin 8) → ℝ) (g : ℝ → ℝ) (σ C R₀ : ℝ),
    let u : EuclideanSpace ℝ (Fin 8) → ℝ := fun x =>
      Real.sqrt (∑ i : Fin 4, (x (i.castAdd 4))^2)
    let v : EuclideanSpace ℝ (Fin 8) → ℝ := fun x =>
      Real.sqrt (∑ i : Fin 4, (x (Fin.natAdd 4 i))^2)
    let F0 : EuclideanSpace ℝ (Fin 8) → ℝ := fun x =>
      ‖x‖^3 * g (Real.arctan (v x / u x))
    ContDiff ℝ ⊤ F ∧ (∃ x, F x ≠ 0) ∧
    (∀ x y, u x = u y → v x = v y → F x = F y) ∧
    (∀ x y, u x = v y → v x = u y → F x = -F y) ∧
    (∀ x, 0 < u x → u x < v x → 0 < F x) ∧
    (∀ x, (∑ i : Fin 8, fderiv ℝ
      (fun y => (Real.sqrt (1 + ‖gradient F y‖^2))⁻¹ • gradient F y) x
        (EuclideanSpace.single i 1) i) = 0) ∧
    ContDiffOn ℝ 2 g (Set.Icc (Real.pi/4) (Real.pi/2)) ∧
    g (Real.pi/4) = 0 ∧ deriv g (Real.pi/2) = 0 ∧ deriv g (Real.pi/4) = 1 ∧
    (∀ θ ∈ Set.Ioo (Real.pi/4) (Real.pi/2), 0 < g θ ∧ 0 < deriv g θ) ∧
    (∀ θ ∈ Set.Ioo (Real.pi/4) (Real.pi/2),
      21*g θ*(Real.sin (2*θ))^3 / Real.sqrt (9*(g θ)^2 + (deriv g θ)^2) +
        deriv (fun t => deriv g t*(Real.sin (2*t))^3 /
          Real.sqrt (9*(g t)^2 + (deriv g t)^2)) θ = 0) ∧
    0 < σ ∧ σ < 1 ∧ 1 ≤ C ∧ 0 < R₀ ∧
    (∀ x, 0 < u x → u x < v x → R₀ < ‖x‖ →
      F0 x ≤ F x ∧ F x ≤ F0 x + C / ‖x‖^σ * min (F0 x) 1)

/-- Analytic input of Sections 3–8 of the same paper: conditional on this
particular radial minimal graph/asymptotic data, the gluing builds curved,
symmetric layers. Only the core derivative estimate of §4.4 is needed;
the maximum principle on the exterior is not an input. The tail condition
is (1.8), expressed without a choice of signed distance. -/
def H2 : Prop :=
  ∀ (F : EuclideanSpace ℝ (Fin 8) → ℝ) (g : ℝ → ℝ) (σ C R₀ : ℝ),
    (let u : EuclideanSpace ℝ (Fin 8) → ℝ := fun x =>
      Real.sqrt (∑ i : Fin 4, (x (i.castAdd 4))^2)
    let v : EuclideanSpace ℝ (Fin 8) → ℝ := fun x =>
      Real.sqrt (∑ i : Fin 4, (x (Fin.natAdd 4 i))^2)
    let F0 : EuclideanSpace ℝ (Fin 8) → ℝ := fun x =>
      ‖x‖^3 * g (Real.arctan (v x / u x))
    ContDiff ℝ ⊤ F ∧ (∃ x, F x ≠ 0) ∧
    (∀ x y, u x = u y → v x = v y → F x = F y) ∧
    (∀ x y, u x = v y → v x = u y → F x = -F y) ∧
    (∀ x, 0 < u x → u x < v x → 0 < F x) ∧
    (∀ x, (∑ i : Fin 8, fderiv ℝ
      (fun y => (Real.sqrt (1 + ‖gradient F y‖^2))⁻¹ • gradient F y) x
        (EuclideanSpace.single i 1) i) = 0) ∧
    ContDiffOn ℝ 2 g (Set.Icc (Real.pi/4) (Real.pi/2)) ∧
    g (Real.pi/4) = 0 ∧ deriv g (Real.pi/2) = 0 ∧ deriv g (Real.pi/4) = 1 ∧
    (∀ θ ∈ Set.Ioo (Real.pi/4) (Real.pi/2), 0 < g θ ∧ 0 < deriv g θ) ∧
    (∀ θ ∈ Set.Ioo (Real.pi/4) (Real.pi/2),
      21*g θ*(Real.sin (2*θ))^3 / Real.sqrt (9*(g θ)^2 + (deriv g θ)^2) +
        deriv (fun t => deriv g t*(Real.sin (2*t))^3 /
          Real.sqrt (9*(g t)^2 + (deriv g t)^2)) θ = 0) ∧
    0 < σ ∧ σ < 1 ∧ 1 ≤ C ∧ 0 < R₀ ∧
    (∀ x, 0 < u x → u x < v x → R₀ < ‖x‖ →
      F0 x ≤ F x ∧ F x ≤ F0 x + C / ‖x‖^σ * min (F0 x) 1)) →
    ∃ A R : ℝ, 0 < A ∧ 0 < R ∧ ∀ α : ℝ, 0 < α → α < A →
      ∃ (U : EuclideanSpace ℝ (Fin 9) → ℝ) (B : ℝ),
        ContDiff ℝ 2 U ∧ (∀ x, |U x| ≤ B) ∧
        (∀ x, (Δ U) x + U x - (U x)^3 = 0) ∧ U 0 = 0 ∧
        (∀ x, x 0 = 0 → U (-x) = U x) ∧
        (∀ x, (∀ z : EuclideanSpace ℝ (Fin 9),
          α * z 0 = F (WithLp.toLp 2 (fun j : Fin 8 => α * z j.succ)) →
            R ≤ dist x z) → 1/2 ≤ |U x|) ∧
        0 < fderiv ℝ U 0 (EuclideanSpace.single 0 1) ∧
        (∀ x, |U x| < 4/5 → 0 ≤ fderiv ℝ U x (EuclideanSpace.single 0 1))

theorem main : H1 → H2 → OMA.R_DeGiorgi_DeGiorgi_ge_nine_R2.H1 := by
  intro h1 h2
  obtain ⟨F,g,σ,C,R₀,hdata⟩ := h1
  obtain ⟨A,R,hA,hR,hglue⟩ := h2 F g σ C R₀ hdata
  obtain ⟨α,ha,haA,p,hp,hfar⟩ :=
    far_from_scaled_graph F hdata.1.continuous hdata.2.1 hA hR
  obtain ⟨U,B,hreg,hbound,hsol,h0,hsym,htail,hder,hcore⟩ := hglue α ha haA
  let δ : ℝ := min (1/2) (fderiv ℝ U 0 (EuclideanSpace.single 0 1))
  have hδ : 0 < δ := lt_min (by norm_num) hder
  refine ⟨B,δ,p,hδ,?_⟩
  intro k
  refine ⟨U,hreg.contDiffOn,?_,?_,?_,min_le_right _ _,?_⟩
  · intro x _
    refine ⟨hbound x,?_⟩
    rw [hsol x,abs_zero]
    positivity
  · rw [hsym p hp,sub_self,abs_zero]
    positivity
  · rw [h0,sub_zero]
    exact (min_le_left _ _).trans (htail p hfar)
  · intro x _ hx
    exact hcore x hx

end OMA.R_DeGiorgi_DeGiorgi_ge_nine_R2_H1_R1
