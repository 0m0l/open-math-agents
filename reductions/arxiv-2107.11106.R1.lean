import OMAStatements.S_arxiv_2107_11106

/-!
Colson, Sánchez-Garduño, Byrne, Maini and Lorenzi, arXiv:2107.11106,
system (2.11). Integrating the log odds removes the third unknown profile
from the admissibility problem. The first equation also eliminates the slope.
The remaining comparison is between scalar profiles, with an arbitrary
admissible speed on the harder side. The zero-density case uses the zero
profile and has the same speed set at every degradation rate.
-/

namespace OMA.R_arxiv_2107_11106_R1

open Filter Topology Set OMA.S_arxiv_2107_11106

private lemma invertOdds {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    Real.sigmoid (Real.log x - Real.log (1-x)) = x := by
  rw [Real.sigmoid_def, neg_sub, Real.exp_sub, Real.exp_log hx, Real.exp_log (by linarith)]
  field_simp
  ring

private lemma integratedProfile {a : ℝ} {n m : ℝ → ℝ} (hn : Continuous n)
    (h : ∀ y, 0 < m y ∧ m y < 1)
    (hm : ∀ y, HasDerivAt m (a * m y * (1-m y) * n y) y) :
    ∃ b : ℝ, ∀ y, m y = Real.sigmoid (b + a * ∫ z in (0:ℝ)..y, n z) := by
  let odds := fun y => Real.log (m y) - Real.log (1-m y)
  have der (y) : HasDerivAt odds (a * n y) y := by
    have h1 := (hm y).log (h y).1.ne'
    have h2 := ((hm y).const_sub 1).log (show 1-m y ≠ 0 by linarith [(h y).2])
    apply (h1.sub h2).congr_deriv
    field_simp [(h y).1.ne', show 1 - m y ≠ 0 by linarith [(h y).2]]
    ring
  refine ⟨odds 0, fun y => ?_⟩
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := y) (fun x _ => der x) ((continuous_const.mul hn).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at eqn
  rw [show odds 0 + a * (∫ z in (0:ℝ)..y, n z) = odds y by linarith]
  exact (invertOdds (h y).1 (h y).2).symm

private lemma matrix_deriv (a d b : ℝ) {n : ℝ → ℝ} (hn : Continuous n) (y : ℝ) :
    let matrixProfile (a d b : ℝ) (n : ℝ → ℝ) (y : ℝ) :=
      if d = 0 then 0 else Real.sigmoid (b + a * ∫ z in (0:ℝ)..y, n z)
    let m := matrixProfile a d b n
    HasDerivAt m (a * m y * (1-m y) * n y) y := by
  dsimp only
  by_cases hd : d = 0
  · simpa [hd] using (hasDerivAt_const y (0:ℝ))
  · have hint := intervalIntegral.integral_hasDerivAt_right (hn.intervalIntegrable (0:ℝ) y)
        hn.aestronglyMeasurable.stronglyMeasurableAtFilter hn.continuousAt
    have hh := (Real.hasDerivAt_sigmoid _).comp y ((hint.const_mul a).const_add b)
    simp only [hd, if_false]
    apply hh.congr_deriv
    ring

theorem scalarSpeeds_eq (κ d : ℝ) (hd : d ∈ Ico (0:ℝ) 1) :
  let matrixProfile (a d b : ℝ) (n : ℝ → ℝ) (y : ℝ) :=
    if d = 0 then 0 else Real.sigmoid (b + a * ∫ z in (0:ℝ)..y, n z)
  let scalarSpeeds (κ d : ℝ) : Set ℝ :=
    {c | 0 < c ∧ ∃ (n : ℝ → ℝ) (b : ℝ),
      let m := matrixProfile (κ/c) d b n
      (∀ y, DifferentiableAt ℝ n y ∧
        HasDerivAt (deriv n) (-c * deriv n y - (1-n y) * n y * (1-m y)) y) ∧
      (∀ y, 0 < n y ∧ n y < 1 ∧ deriv n y < 0 ∧ (d = 0 ∨ m y < d)) ∧
      Tendsto (fun y => (n y, deriv n y, m y)) atBot (𝓝 (1,0,0)) ∧
      Tendsto (fun y => (n y, deriv n y, m y)) atTop (𝓝 (0,0,d))}
  scalarSpeeds κ d = waveSpeeds κ d := by
  intro matrixProfile scalarSpeeds
  ext c
  constructor
  · rintro ⟨hc,n,b,hder,hpos,hleft,hright⟩
    let m := matrixProfile (κ/c) d b n
    have hn : Continuous n := continuous_iff_continuousAt.mpr fun y => (hder y).1.continuousAt
    refine ⟨hc,n,deriv n,m,fun y => ⟨(hder y).1.hasDerivAt, (hder y).2, matrix_deriv _ _ _ hn y⟩,
      fun y => ?_,hleft,hright⟩
    obtain ⟨h1,h2,h3,h4⟩ := hpos y
    refine ⟨h1,h2,h3,?_⟩
    by_cases hz : d = 0
    · exact Or.inl ⟨hz,by simp [m,matrixProfile,hz]⟩
    · exact Or.inr ⟨by simpa [m,matrixProfile,hz] using
                        Real.sigmoid_pos (b + κ/c * ∫ z in (0:ℝ)..y, n z), h4.resolve_left hz⟩
  · rintro ⟨hc,n,p,m,hder,hpos,hleft,hright⟩
    have ep : deriv n = p := funext fun y => (hder y).1.deriv
    have hn : Continuous n := continuous_iff_continuousAt.mpr fun y => (hder y).1.continuousAt
    have repr : ∃ b, m = matrixProfile (κ/c) d b n := by
      by_cases hz : d = 0
      · refine ⟨0, funext fun y => ?_⟩
        simp only [matrixProfile,hz,if_true]
        rcases (hpos y).2.2.2 with hm | hm
        · exact hm.2
        · linarith [hm.1,hm.2]
      · have hm (y) : 0 < m y ∧ m y < d :=
          ((hpos y).2.2.2).resolve_left (fun hh => hz hh.1)
        obtain ⟨b,hb⟩ := integratedProfile hn (fun y => ⟨(hm y).1, (hm y).2.trans hd.2⟩)
          (fun y => (hder y).2.2)
        exact ⟨b, funext fun y => by simpa [matrixProfile,hz] using hb y⟩
    obtain ⟨b,hb⟩ := repr
    refine ⟨hc,n,b,?_,?_,?_,?_⟩
    · intro y; rw [ep, ← hb]; exact ⟨(hder y).1.differentiableAt,(hder y).2.1⟩
    · intro y; rw [ep, ← hb]
      obtain ⟨h1,h2,h3,hh⟩ := hpos y
      exact ⟨h1,h2,h3,hh.imp And.left And.right⟩
    · simpa only [ep, ← hb] using hleft
    · simpa only [ep, ← hb] using hright

theorem zeroDensity (κ κ' : ℝ) : waveSpeeds κ 0 = waveSpeeds κ' 0 := by
  let matrixProfile (a d b : ℝ) (n : ℝ → ℝ) (y : ℝ) :=
    if d = 0 then 0 else Real.sigmoid (b + a * ∫ z in (0:ℝ)..y, n z)
  let scalarSpeeds (κ d : ℝ) : Set ℝ :=
    {c | 0 < c ∧ ∃ (n : ℝ → ℝ) (b : ℝ),
      let m := matrixProfile (κ/c) d b n
      (∀ y, DifferentiableAt ℝ n y ∧
        HasDerivAt (deriv n) (-c * deriv n y - (1-n y) * n y * (1-m y)) y) ∧
      (∀ y, 0 < n y ∧ n y < 1 ∧ deriv n y < 0 ∧ (d = 0 ∨ m y < d)) ∧
      Tendsto (fun y => (n y, deriv n y, m y)) atBot (𝓝 (1,0,0)) ∧
      Tendsto (fun y => (n y, deriv n y, m y)) atTop (𝓝 (0,0,d))}
  rw [← scalarSpeeds_eq κ 0 (by constructor <;> norm_num),
    ← scalarSpeeds_eq κ' 0 (by constructor <;> norm_num)]
  change scalarSpeeds κ 0 = scalarSpeeds κ' 0
  simp [scalarSpeeds,matrixProfile]

/-- Scalar front existence in the subunit far-field regime. -/
def H1 : Prop :=
  let matrixProfile (a d b : ℝ) (n : ℝ → ℝ) (y : ℝ) :=
    if d = 0 then 0 else Real.sigmoid (b + a * ∫ z in (0:ℝ)..y, n z)
  let scalarSpeeds (κ d : ℝ) : Set ℝ :=
    {c | 0 < c ∧ ∃ (n : ℝ → ℝ) (b : ℝ),
      let m := matrixProfile (κ/c) d b n
      (∀ y, DifferentiableAt ℝ n y ∧
        HasDerivAt (deriv n) (-c * deriv n y - (1-n y) * n y * (1-m y)) y) ∧
      (∀ y, 0 < n y ∧ n y < 1 ∧ deriv n y < 0 ∧ (d = 0 ∨ m y < d)) ∧
      Tendsto (fun y => (n y, deriv n y, m y)) atBot (𝓝 (1,0,0)) ∧
      Tendsto (fun y => (n y, deriv n y, m y)) atTop (𝓝 (0,0,d))}
  ∀ κ > 0, ∀ d ∈ Ico (0:ℝ) 1, (scalarSpeeds κ d).Nonempty

/-- Transport a scalar front toward a smaller rate and a larger far-field
density, with no increase in its speed. Equal zero densities are discharged separately. -/
def H2 : Prop :=
  let matrixProfile (a d b : ℝ) (n : ℝ → ℝ) (y : ℝ) :=
    if d = 0 then 0 else Real.sigmoid (b + a * ∫ z in (0:ℝ)..y, n z)
  let scalarSpeeds (κ d : ℝ) : Set ℝ :=
    {c | 0 < c ∧ ∃ (n : ℝ → ℝ) (b : ℝ),
      let m := matrixProfile (κ/c) d b n
      (∀ y, DifferentiableAt ℝ n y ∧
        HasDerivAt (deriv n) (-c * deriv n y - (1-n y) * n y * (1-m y)) y) ∧
      (∀ y, 0 < n y ∧ n y < 1 ∧ deriv n y < 0 ∧ (d = 0 ∨ m y < d)) ∧
      Tendsto (fun y => (n y, deriv n y, m y)) atBot (𝓝 (1,0,0)) ∧
      Tendsto (fun y => (n y, deriv n y, m y)) atTop (𝓝 (0,0,d))}
  ∀ κ κ' d d' : ℝ, 0 < κ → κ ≤ κ' → 0 ≤ d' → d' ≤ d → 0 < d → d < 1 →
  ∀ c ∈ scalarSpeeds κ' d', ∃ v ∈ scalarSpeeds κ d, v ≤ c

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2107_11106.main := by
  intro existsFront transport
  let matrixProfile (a d b : ℝ) (n : ℝ → ℝ) (y : ℝ) :=
    if d = 0 then 0 else Real.sigmoid (b + a * ∫ z in (0:ℝ)..y, n z)
  let scalarSpeeds (κ d : ℝ) : Set ℝ :=
    {c | 0 < c ∧ ∃ (n : ℝ → ℝ) (b : ℝ),
      let m := matrixProfile (κ/c) d b n
      (∀ y, DifferentiableAt ℝ n y ∧
        HasDerivAt (deriv n) (-c * deriv n y - (1-n y) * n y * (1-m y)) y) ∧
      (∀ y, 0 < n y ∧ n y < 1 ∧ deriv n y < 0 ∧ (d = 0 ∨ m y < d)) ∧
      Tendsto (fun y => (n y, deriv n y, m y)) atBot (𝓝 (1,0,0)) ∧
      Tendsto (fun y => (n y, deriv n y, m y)) atTop (𝓝 (0,0,d))}
  have cmp (κ κ' d d' : ℝ) (hκ : 0 < κ) (hr : κ ≤ κ')
      (hd' : 0 ≤ d') (hle : d' ≤ d) (hd : d < 1) :
      minimalSpeed κ d ≤ minimalSpeed κ' d' := by
    by_cases hz : d = 0
    · have hz' : d' = 0 := by linarith
      simp only [hz,hz',minimalSpeed,zeroDensity κ κ',le_refl]
    have hv : d ∈ Ico (0:ℝ) 1 := ⟨hd'.trans hle, hd⟩
    have hu : d' ∈ Ico (0:ℝ) 1 := ⟨hd', hle.trans_lt hd⟩
    rw [minimalSpeed, minimalSpeed, ← scalarSpeeds_eq κ d hv, ← scalarSpeeds_eq κ' d' hu]
    change sInf (scalarSpeeds κ d) ≤ sInf (scalarSpeeds κ' d')
    apply le_csInf (existsFront _ (hκ.trans_le hr) _ hu)
    intro c hc
    obtain ⟨v,hv',hvc⟩ := transport κ κ' d d' hκ hr hd' hle (lt_of_le_of_ne hv.1 (Ne.symm hz)) hd c hc
    exact (csInf_le (show BddBelow (scalarSpeeds κ d) from ⟨0,fun x hx => hx.1.le⟩) hv').trans hvc
  exact ⟨fun d hd κ hκ κ' _ hr => cmp κ κ' d d hκ hr hd.1 le_rfl hd.2,
    fun κ hκ d hd d' hd' hle => cmp κ κ d' d hκ le_rfl hd.1 hle hd'.2⟩

end OMA.R_arxiv_2107_11106_R1
