import OMAStatements.S_mo_450249

-- Problem: More on shadows of 3D convex bodies
-- Upstream: formal-conjectures statements/mo-450249.lean:0 (declaration OMA.S_mo_450249.main)
-- Credit: @CoyStan (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Measure Set

namespace OMA.P450249

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Unit vector at angle `θ` in the plane spanned by `e1, e2`. -/
def dir (e1 e2 : E) (θ : ℝ) : E := Real.cos θ • e1 + Real.sin θ • e2

/-- A planar set `S` of constant width `w` with support-point curve `x`. -/
structure CW (e1 e2 : E) (w : ℝ) (P : Submodule ℝ E) (S : Set E) (x : ℝ → E) : Prop where
  e1n : inner ℝ e1 e1 = (1:ℝ)
  e2n : inner ℝ e2 e2 = (1:ℝ)
  e12 : inner ℝ e1 e2 = (0:ℝ)
  wpos : 0 < w
  cont : Continuous x
  mem : ∀ θ, x θ ∈ S
  supp : ∀ y ∈ S, ∀ θ, inner ℝ y (dir e1 e2 θ) ≤ inner ℝ (x θ) (dir e1 e2 θ)
  diam : ∀ y ∈ S, ∀ z ∈ S, ‖y - z‖ ≤ w
  sub : S ⊆ P
  dec : ∀ v ∈ P, v = inner ℝ v e1 • e1 + inner ℝ v e2 • e2
  anti : ∀ θ, x (θ + Real.pi) = x θ - w • dir e1 e2 θ

variable {e1 e2 : E} {w : ℝ} {P : Submodule ℝ E} {S : Set E} {x : ℝ → E}

theorem inner_dir (e1 e2 v : E) (θ : ℝ) :
    inner ℝ v (dir e1 e2 θ) = Real.cos θ * inner ℝ v e1 + Real.sin θ * inner ℝ v e2 := by
  simp [dir, inner_add_right, real_inner_smul_right]

theorem CW.dir_dir (h : CW e1 e2 w P S x) (a b : ℝ) :
    inner ℝ (dir e1 e2 a) (dir e1 e2 b) = Real.cos (a - b) := by
  rw [inner_dir, Real.cos_sub]
  simp only [dir, inner_add_left, real_inner_smul_left, h.e1n, h.e2n, h.e12, real_inner_comm e1 e2]
  ring

theorem CW.dir_norm (h : CW e1 e2 w P S x) (θ : ℝ) : ‖dir e1 e2 θ‖ = 1 := by
  have := h.dir_dir θ θ
  rw [sub_self, Real.cos_zero, real_inner_self_eq_norm_sq] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this

theorem CW.norm_sq (h : CW e1 e2 w P S x) {v : E} (hv : v ∈ P) :
    ‖v‖ ^ 2 = inner ℝ v e1 ^ 2 + inner ℝ v e2 ^ 2 := by
  have h1 := congrArg (inner ℝ v) (h.dec v hv)
  rw [real_inner_self_eq_norm_sq, inner_add_right, real_inner_smul_right, real_inner_smul_right] at h1
  rw [h1]; ring

theorem arc_real {A B α β φ ψ : ℝ} (hαφ : α ≤ φ) (hφψ : φ < ψ) (hψβ : ψ ≤ β)
    (hlt : β - α < Real.pi)
    (H1 : 0 ≤ Real.cos ψ * A + Real.sin ψ * B) (H2 : Real.cos φ * A + Real.sin φ * B ≤ 0) :
    0 ≤ Real.cos ((α+β)/2 + Real.pi/2) * A + Real.sin ((α+β)/2 + Real.pi/2) * B ∧
    (A^2 + B^2) * Real.cos ((β-α)/2)^2 ≤
      (Real.cos ((α+β)/2 + Real.pi/2) * A + Real.sin ((α+β)/2 + Real.pi/2) * B)^2 := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (α+β)/2 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = (β-α)/2 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = ψ - μ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = φ - μ := ⟨_, rfl⟩
  rw [← hμ, ← hη, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have hψ : ψ = μ + p := by rw [hp]; ring
  have hφ : φ = μ + q := by rw [hq]; ring
  rw [hψ, Real.cos_add, Real.sin_add] at H1
  rw [hφ, Real.cos_add, Real.sin_add] at H2
  have hpi := Real.pi_pos
  have hcp : 0 < Real.cos p := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcq : 0 < Real.cos q := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcη : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hspq : 0 < Real.sin (p - q) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsηp : 0 ≤ Real.sin (η - p) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsηq : 0 ≤ Real.sin (η + q) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [Real.sin_sub] at hspq hsηp
  rw [Real.sin_add] at hsηq
  have hμ1 := Real.sin_sq_add_cos_sq μ
  have hη1 := Real.sin_sq_add_cos_sq η
  generalize Real.cos μ = cμ at *
  generalize Real.sin μ = sμ at *
  generalize Real.cos p = cp at *
  generalize Real.sin p = sp at *
  generalize Real.cos q = cq at *
  generalize Real.sin q = sq' at *
  generalize Real.cos η = cη at *
  generalize Real.sin η = sη at *
  obtain ⟨a, ha⟩ : ∃ a, a = -sμ * A + cμ * B := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = cμ * A + sμ * B := ⟨_, rfl⟩
  have H1' : 0 ≤ b * cp + a * sp := by rw [ha, hb]; linarith
  have H2' : b * cq + a * sq' ≤ 0 := by rw [ha, hb]; linarith
  have ha0 : 0 ≤ a := by
    have : 0 ≤ a * (sp * cq - cp * sq') := by nlinarith
    exact (mul_nonneg_iff_of_pos_right hspq).mp this
  have hu1 : 0 ≤ b * cη + a * sη := by
    have : 0 ≤ (b * cη + a * sη) * cp := by nlinarith [mul_nonneg hcη.le H1', mul_nonneg ha0 hsηp]
    exact (mul_nonneg_iff_of_pos_right hcp).mp this
  have hu2 : 0 ≤ a * sη - b * cη := by
    have : 0 ≤ (a * sη - b * cη) * cq := by
      nlinarith [mul_nonneg hcη.le (neg_nonneg.mpr H2'), mul_nonneg ha0 hsηq]
    exact (mul_nonneg_iff_of_pos_right hcq).mp this
  have hab : A ^ 2 + B ^ 2 = a ^ 2 + b ^ 2 := by
    rw [ha, hb]; linear_combination (-(A ^ 2 + B ^ 2)) * hμ1
  rw [← ha, hab]
  refine ⟨ha0, ?_⟩
  nlinarith [mul_nonneg hu1 hu2]

theorem CW.arc (h : CW e1 e2 w P S x) {α β φ ψ : ℝ} (hαφ : α ≤ φ) (hφψ : φ ≤ ψ) (hψβ : ψ ≤ β)
    (hlt : β - α < Real.pi) :
    ‖x ψ - x φ‖ * Real.cos ((β-α)/2) ≤
      inner ℝ (x ψ - x φ) (dir e1 e2 ((α+β)/2 + Real.pi/2)) := by
  rcases eq_or_lt_of_le hφψ with rfl | hlt'
  · simp
  have hvP : x ψ - x φ ∈ P := P.sub_mem (h.sub (h.mem ψ)) (h.sub (h.mem φ))
  have H1 : 0 ≤ Real.cos ψ * inner ℝ (x ψ - x φ) e1 + Real.sin ψ * inner ℝ (x ψ - x φ) e2 := by
    rw [← inner_dir, inner_sub_left]; linarith [h.supp (x φ) (h.mem φ) ψ]
  have H2 : Real.cos φ * inner ℝ (x ψ - x φ) e1 + Real.sin φ * inner ℝ (x ψ - x φ) e2 ≤ 0 := by
    rw [← inner_dir, inner_sub_left]; linarith [h.supp (x ψ) (h.mem ψ) φ]
  obtain ⟨h0, hsq⟩ := arc_real hαφ hlt' hψβ hlt H1 H2
  rw [inner_dir]
  have hcos : 0 < Real.cos ((β-α)/2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [← h.norm_sq hvP, ← mul_pow] at hsq
  exact (pow_le_pow_iff_left₀ (by positivity) h0 two_ne_zero).mp hsq

theorem CW.lip (h : CW e1 e2 w P S x) (θ : ℝ) :
    LipschitzWith 1 (fun y : E => inner ℝ y (dir e1 e2 θ)) := by
  refine LipschitzWith.of_dist_le_mul fun y z => ?_
  rw [Real.dist_eq, ← inner_sub_left, NNReal.coe_one, one_mul, dist_eq_norm]
  calc |inner ℝ (y - z) (dir e1 e2 θ)| ≤ ‖y - z‖ * ‖dir e1 e2 θ‖ := abs_real_inner_le_norm _ _
    _ = ‖y - z‖ := by rw [h.dir_norm, mul_one]

theorem CW.arc_lower (h : CW e1 e2 w P S x) {α β : ℝ} (hαβ : α ≤ β) :
    ENNReal.ofReal (inner ℝ (x β - x α) (dir e1 e2 ((α+β)/2 + Real.pi/2)))
      ≤ μH[1] (x '' Icc α β) := by
  obtain ⟨t, ht⟩ : ∃ t, t = dir e1 e2 ((α+β)/2 + Real.pi/2) := ⟨_, rfl⟩
  have h1 := (h.lip ((α+β)/2 + Real.pi/2)).hausdorffMeasure_image_le (zero_le_one' ℝ)
    (x '' Icc α β)
  rw [← ht] at h1 ⊢
  have hcont : ContinuousOn (fun θ => inner ℝ (x θ) t) (Icc α β) :=
    (h.cont.inner continuous_const).continuousOn
  have h2 := intermediate_value_Icc hαβ hcont
  calc ENNReal.ofReal (inner ℝ (x β - x α) t)
      = μH[1] (Icc (inner ℝ (x α) t) (inner ℝ (x β) t)) := by
        rw [hausdorffMeasure_real, Real.volume_Icc, inner_sub_left]
    _ ≤ μH[1] ((fun y : E => inner ℝ y t) '' (x '' Icc α β)) := by
        apply measure_mono; rw [image_image]; exact h2
    _ ≤ μH[1] (x '' Icc α β) := by simpa using h1

theorem CW.arc_upper (h : CW e1 e2 w P S x) {α β : ℝ} (hαβ : α ≤ β) (hlt : β - α < Real.pi) :
    μH[1] (x '' Icc α β) ≤
      ENNReal.ofReal (inner ℝ (x β - x α) (dir e1 e2 ((α+β)/2 + Real.pi/2))
        / Real.cos ((β-α)/2)) := by
  have harc := fun φ ψ (h1 : α ≤ φ) (h2 : φ ≤ ψ) (h3 : ψ ≤ β) => h.arc h1 h2 h3 hlt
  obtain ⟨t, ht⟩ : ∃ t, t = dir e1 e2 ((α+β)/2 + Real.pi/2) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Real.cos ((β-α)/2) := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [← ht, ← hc] at harc ⊢
  have key : ∀ φ ψ, α ≤ φ → φ ≤ ψ → ψ ≤ β →
      ‖x ψ - x φ‖ ≤ 1 / c * (inner ℝ (x ψ) t - inner ℝ (x φ) t) := by
    intro φ ψ h1 h2 h3
    have := harc φ ψ h1 h2 h3
    rw [inner_sub_left] at this
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hcpos]
    exact this
  have hmono : ∀ φ ψ, α ≤ φ → φ ≤ ψ → ψ ≤ β → inner ℝ (x φ) t ≤ inner ℝ (x ψ) t := by
    intro φ ψ h1 h2 h3
    have := harc φ ψ h1 h2 h3
    rw [inner_sub_left] at this
    nlinarith [norm_nonneg (x ψ - x φ)]
  let g : (x '' Icc α β) → ℝ := fun y => inner ℝ (y : E) t
  have hanti : AntilipschitzWith (Real.toNNReal (1 / c)) g := by
    refine AntilipschitzWith.of_le_mul_dist ?_
    rintro ⟨_, φ, hφ, rfl⟩ ⟨_, ψ, hψ, rfl⟩
    rw [Subtype.dist_eq, Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
    show ‖x φ - x ψ‖ ≤ 1 / c * |inner ℝ (x φ) t - inner ℝ (x ψ) t|
    rcases le_total φ ψ with hle | hle
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (by linarith [hmono φ ψ hφ.1 hle hψ.2])]
      exact key φ ψ hφ.1 hle hψ.2
    · rw [abs_of_nonneg (by linarith [hmono ψ φ hψ.1 hle hφ.2])]
      exact key ψ φ hψ.1 hle hφ.2
  have himg : g '' univ ⊆ Icc (inner ℝ (x α) t) (inner ℝ (x β) t) := by
    rintro _ ⟨⟨_, φ, hφ, rfl⟩, -, rfl⟩
    exact ⟨hmono α φ le_rfl hφ.1 hφ.2, hmono φ β hφ.1 hφ.2 le_rfl⟩
  calc μH[1] (x '' Icc α β) = μH[1] (Subtype.val '' (univ : Set (x '' Icc α β))) := by
        rw [Subtype.coe_image_univ]
    _ = μH[1] (univ : Set (x '' Icc α β)) :=
        isometry_subtype_coe.hausdorffMeasure_image (Or.inl zero_le_one) _
    _ ≤ (Real.toNNReal (1 / c) : ENNReal) ^ (1:ℝ) * μH[1] (g '' univ) :=
        hanti.le_hausdorffMeasure_image zero_le_one _
    _ ≤ (Real.toNNReal (1 / c) : ENNReal) ^ (1:ℝ) *
          μH[1] (Icc (inner ℝ (x α) t) (inner ℝ (x β) t)) := by
        gcongr
    _ = ENNReal.ofReal (inner ℝ (x β - x α) t / c) := by
        rw [hausdorffMeasure_real, Real.volume_Icc, ENNReal.rpow_one, inner_sub_left,
          ← ENNReal.ofReal, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp


theorem dir_add_pi (e1 e2 : E) (θ : ℝ) : dir e1 e2 (θ + Real.pi) = - dir e1 e2 θ := by
  simp only [dir, Real.cos_add_pi, Real.sin_add_pi, neg_smul, neg_add]

theorem CW.periodic (h : CW e1 e2 w P S x) (θ : ℝ) : x (θ + 2 * Real.pi) = x θ := by
  have h1 := h.anti (θ + Real.pi)
  rw [h.anti θ, dir_add_pi, show θ + Real.pi + Real.pi = θ + 2 * Real.pi by ring] at h1
  rw [h1]; module

theorem CW.uniq (h : CW e1 e2 w P S x) {y : E} (hy : y ∈ S) {γ : ℝ}
    (heq : inner ℝ y (dir e1 e2 γ) = inner ℝ (x γ) (dir e1 e2 γ)) : y = x γ := by
  have hz := h.diam y hy (x (γ + Real.pi)) (h.mem _)
  rw [h.anti] at hz
  have hd := h.dir_norm γ
  have e : y - (x γ - w • dir e1 e2 γ) = (y - x γ) + w • dir e1 e2 γ := by abel
  have h2 : ‖y - x γ + w • dir e1 e2 γ‖ ^ 2 = ‖y - x γ‖ ^ 2
      + 2 * inner ℝ (y - x γ) (w • dir e1 e2 γ) + ‖w • dir e1 e2 γ‖ ^ 2 := norm_add_sq_real _ _
  have hw : ‖w‖ = w := by rw [Real.norm_eq_abs, abs_of_pos h.wpos]
  rw [real_inner_smul_right, inner_sub_left, heq, sub_self, norm_smul, hd, hw] at h2
  rw [e] at hz
  have h3 := pow_le_pow_left₀ (norm_nonneg _) hz 2
  have h4 : ‖y - x γ‖ ^ 2 ≤ 0 := by nlinarith
  have h5 : ‖y - x γ‖ = 0 := by nlinarith [norm_nonneg (y - x γ)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h5)

theorem CW.flat (h : CW e1 e2 w P S x) {φ γ ψ : ℝ} (h1 : φ ≤ γ) (h2 : γ ≤ ψ)
    (hlt : ψ - φ < Real.pi) (heq : x φ = x ψ) : x γ = x φ := by
  rcases eq_or_lt_of_le (h1.trans h2) with he | hlt'
  · have : γ = φ := le_antisymm (he ▸ h2) h1
    rw [this]
  symm
  apply h.uniq (h.mem φ)
  apply le_antisymm (h.supp _ (h.mem φ) γ)
  have hs : 0 < Real.sin (ψ - φ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt
  have hs1 : 0 ≤ Real.sin (ψ - γ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs2 : 0 ≤ Real.sin (γ - φ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have a1 := h.supp _ (h.mem γ) φ
  have a2 := h.supp _ (h.mem γ) ψ
  rw [← heq] at a2
  rw [inner_dir, inner_dir] at a1 a2 ⊢
  rw [Real.sin_sub] at hs hs1 hs2
  generalize inner ℝ (x γ) e1 = A at *
  generalize inner ℝ (x γ) e2 = B at *
  generalize inner ℝ (x φ) e1 = A' at *
  generalize inner ℝ (x φ) e2 = B' at *
  generalize Real.cos φ = cφ at *
  generalize Real.sin φ = sφ at *
  generalize Real.cos ψ = cψ at *
  generalize Real.sin ψ = sψ at *
  generalize Real.cos γ = cγ at *
  generalize Real.sin γ = sγ at *
  have key : (sψ * cφ - cψ * sφ) * ((cγ * A + sγ * B) - (cγ * A' + sγ * B')) =
      (sψ * cγ - cψ * sγ) * ((cφ * A + sφ * B) - (cφ * A' + sφ * B')) +
      (sγ * cφ - cγ * sφ) * ((cψ * A + sψ * B) - (cψ * A' + sψ * B')) := by ring
  by_contra hneg
  replace hneg := not_le.mp hneg
  nlinarith [mul_pos hs (sub_pos.mpr hneg), mul_nonneg hs1 (sub_nonneg.mpr a1),
    mul_nonneg hs2 (sub_nonneg.mpr a2)]

theorem CW.inter (h : CW e1 e2 w P S x) {a m b : ℝ}
    (hb : b ≤ a + 2 * Real.pi) : x '' Icc a m ∩ x '' Icc m b ⊆ {x m, x b} := by
  rintro y ⟨⟨φ, hφ, rfl⟩, ⟨ψ, hψ, hψφ⟩⟩
  rcases lt_trichotomy (ψ - φ) Real.pi with hlt | heq | hgt
  · exact Or.inl (h.flat hφ.2 hψ.1 hlt hψφ.symm).symm
  · exfalso
    have e : ψ = φ + Real.pi := by linarith
    rw [e, h.anti] at hψφ
    have h0 : w • dir e1 e2 φ = 0 := by simpa [sub_eq_self] using hψφ
    have h1 := congrArg norm h0
    rw [norm_smul, h.dir_norm, norm_zero, mul_one, Real.norm_eq_abs] at h1
    exact absurd (abs_eq_zero.mp h1) h.wpos.ne'
  · refine Or.inr ?_
    have hper := h.periodic φ
    have := h.flat (φ := ψ) (γ := b) (ψ := φ + 2 * Real.pi) hψ.2 (by linarith [hφ.1])
      (by linarith) (by rw [hper, hψφ])
    rw [mem_singleton_iff, this, hψφ]

/-- Signed chord length along the mid-tangent direction. -/
def chord (e1 e2 : E) (x : ℝ → E) (α β : ℝ) : ℝ :=
  inner ℝ (x β - x α) (dir e1 e2 ((α+β)/2 + Real.pi/2))

theorem CW.chord_nonneg (h : CW e1 e2 w P S x) {α β : ℝ} (hαβ : α ≤ β) (hlt : β - α < Real.pi) :
    0 ≤ chord e1 e2 x α β := by
  have := h.arc le_rfl hαβ le_rfl hlt
  have hcos : 0 < Real.cos ((β-α)/2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  exact le_trans (by positivity) this

theorem CW.pair (h : CW e1 e2 w P S x) (α β : ℝ) :
    chord e1 e2 x α β + chord e1 e2 x (α + Real.pi) (β + Real.pi)
      = 2 * w * Real.sin ((β - α)/2) := by
  unfold chord
  have e : (α + Real.pi + (β + Real.pi))/2 + Real.pi/2 = ((α+β)/2 + Real.pi/2) + Real.pi := by
    ring
  rw [e, dir_add_pi, h.anti, h.anti]
  have e2 : x β - w • dir e1 e2 β - (x α - w • dir e1 e2 α)
      = (x β - x α) - w • (dir e1 e2 β - dir e1 e2 α) := by module
  rw [e2]
  simp only [inner_neg_right, inner_sub_left, real_inner_smul_left, h.dir_dir]
  have c1 : Real.cos (β - ((α+β)/2 + Real.pi/2)) = Real.sin ((β-α)/2) := by
    rw [show β - ((α+β)/2 + Real.pi/2) = (β-α)/2 - Real.pi/2 by ring, Real.cos_sub_pi_div_two]
  have c2 : Real.cos (α - ((α+β)/2 + Real.pi/2)) = - Real.sin ((β-α)/2) := by
    rw [show α - ((α+β)/2 + Real.pi/2) = -((β-α)/2) - Real.pi/2 by ring,
      Real.cos_sub_pi_div_two, Real.sin_neg]
  rw [c1, c2]; ring

theorem chain_upper [NullSingletonClass (μH[1] : Measure E)] (x : ℝ → E) (a δ : ℝ)
    (hδ : 0 ≤ δ) (k : ℕ) :
    μH[1] (x '' Icc a (a + k * δ)) ≤
      ∑ i ∈ Finset.range k, μH[1] (x '' Icc (a + i * δ) (a + (i + 1 : ℕ) * δ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← Icc_union_Icc_eq_Icc (b := a + k * δ)
      (le_add_of_nonneg_right (by positivity)) (by push_cast; nlinarith), image_union]
    exact (measure_union_le _ _).trans (add_le_add ih le_rfl)

theorem CW.chain_lower (h : CW e1 e2 w P S x) [NullSingletonClass (μH[1] : Measure E)]
    (a δ : ℝ) (hδ : 0 ≤ δ) (k : ℕ) (hk : k * δ ≤ 2 * Real.pi) :
    ∑ i ∈ Finset.range k, μH[1] (x '' Icc (a + i * δ) (a + (i + 1 : ℕ) * δ))
      ≤ μH[1] (x '' Icc a (a + k * δ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : (k:ℝ) * δ ≤ 2 * Real.pi := by push_cast at hk; nlinarith
    have hmeas : MeasurableSet (x '' Icc (a + k * δ) (a + (k + 1 : ℕ) * δ)) :=
      (isCompact_Icc.image h.cont).measurableSet
    have hnull : μH[1] (x '' Icc a (a + k * δ) ∩ x '' Icc (a + k * δ) (a + (k + 1 : ℕ) * δ))
        = 0 :=
      measure_mono_null (h.inter (by push_cast at hk ⊢; linarith))
        ((toFinite {_, _}).measure_zero _)
    have hun := measure_union_add_inter (μ := μH[1]) (x '' Icc a (a + k * δ)) hmeas
    rw [hnull, add_zero, ← image_union, Icc_union_Icc_eq_Icc
      (le_add_of_nonneg_right (by positivity)) (by push_cast; nlinarith)] at hun
    rw [Finset.sum_range_succ, hun]
    gcongr
    exact ih hk'


theorem dir_continuous (e1 e2 : E) : Continuous (dir e1 e2) := by
  unfold dir; fun_prop

theorem CW.perimeter_bounds (h : CW e1 e2 w P S x) [NullSingletonClass (μH[1] : Measure E)]
    (a : ℝ) (N : ℕ) (hN : 2 ≤ N) :
    ENNReal.ofReal (Real.pi * w * Real.cos (Real.pi / 2 / N))
        ≤ μH[1] (x '' Icc a (a + 2 * Real.pi)) ∧
      μH[1] (x '' Icc a (a + 2 * Real.pi))
        ≤ ENNReal.ofReal (Real.pi * w / Real.cos (Real.pi / 2 / N)) := by
  obtain ⟨s, hs⟩ : ∃ s, s = Real.pi / 2 / N := ⟨_, rfl⟩
  rw [← hs]
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0:ℝ) < N := by linarith
  have hpi := Real.pi_pos
  have hw := h.wpos
  have hs0 : 0 < s := by rw [hs]; positivity
  have hsN : N * (2 * s) = Real.pi := by rw [hs]; field_simp
  have hs4 : s ≤ Real.pi / 4 := by nlinarith
  have hcs : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hstep : ∀ i : ℕ, (a + (i + 1 : ℕ) * (2*s)) - (a + i * (2*s)) = 2 * s := by
    intro i; push_cast; ring
  have hend : a + ((N + N : ℕ) : ℝ) * (2*s) = a + 2 * Real.pi := by
    push_cast; rw [add_mul, hsN]; ring
  have hsum : ∑ i ∈ Finset.range (N + N),
      chord e1 e2 x (a + i * (2*s)) (a + (i + 1 : ℕ) * (2*s)) = N * (2 * w * Real.sin s) := by
    rw [Finset.sum_range_add, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (g := fun _ => 2 * w * Real.sin s)]
    · simp
    intro i _
    have e1' : a + ((N + i : ℕ) : ℝ) * (2*s) = a + i * (2*s) + Real.pi := by
      push_cast; linarith
    have e2' : a + ((N + i + 1 : ℕ) : ℝ) * (2*s) = a + (i + 1 : ℕ) * (2*s) + Real.pi := by
      push_cast; linarith
    rw [e1', e2', h.pair, hstep, show 2 * s / 2 = s by ring]
  have hle : ∀ i : ℕ, a + i * (2*s) ≤ a + (i + 1 : ℕ) * (2*s) := fun i => by
    linarith [hstep i]
  have hnn : ∀ i ∈ Finset.range (N + N),
      0 ≤ chord e1 e2 x (a + i * (2*s)) (a + (i + 1 : ℕ) * (2*s)) :=
    fun i _ => h.chord_nonneg (hle i) (by rw [hstep]; linarith)
  have htan : s * Real.cos s ≤ Real.sin s := by
    have := Real.lt_tan hs0 (by linarith)
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcs] at this
    exact this.le
  have hsin : Real.sin s ≤ s := Real.sin_le hs0.le
  constructor
  · calc ENNReal.ofReal (Real.pi * w * Real.cos s)
        ≤ ENNReal.ofReal (N * (2 * w * Real.sin s)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← hsN]
          nlinarith [mul_le_mul_of_nonneg_left htan (by positivity : 0 ≤ (N:ℝ) * (2 * w))]
      _ = ∑ i ∈ Finset.range (N + N),
            ENNReal.ofReal (chord e1 e2 x (a + i * (2*s)) (a + (i + 1 : ℕ) * (2*s))) := by
          rw [← hsum, ENNReal.ofReal_sum_of_nonneg hnn]
      _ ≤ ∑ i ∈ Finset.range (N + N),
            μH[1] (x '' Icc (a + i * (2*s)) (a + (i + 1 : ℕ) * (2*s))) :=
          Finset.sum_le_sum fun i _ => h.arc_lower (hle i)
      _ ≤ μH[1] (x '' Icc a (a + ((N + N : ℕ) : ℝ) * (2*s))) :=
          h.chain_lower a (2*s) (by positivity) (N + N) (by push_cast; linarith)
      _ = _ := by rw [hend]
  · calc μH[1] (x '' Icc a (a + 2 * Real.pi))
        = μH[1] (x '' Icc a (a + ((N + N : ℕ) : ℝ) * (2*s))) := by rw [hend]
      _ ≤ ∑ i ∈ Finset.range (N + N),
            μH[1] (x '' Icc (a + i * (2*s)) (a + (i + 1 : ℕ) * (2*s))) :=
          chain_upper x a (2*s) (by positivity) (N + N)
      _ ≤ ∑ i ∈ Finset.range (N + N), ENNReal.ofReal
            (chord e1 e2 x (a + i * (2*s)) (a + (i + 1 : ℕ) * (2*s)) / Real.cos s) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := h.arc_upper (hle i) (by rw [hstep]; linarith)
          rw [hstep, show 2 * s / 2 = s by ring] at this
          exact this
      _ = ENNReal.ofReal (N * (2 * w * Real.sin s) / Real.cos s) := by
          rw [← hsum, Finset.sum_div, ENNReal.ofReal_sum_of_nonneg]
          exact fun i hi => div_nonneg (hnn i hi) hcs.le
      _ ≤ ENNReal.ofReal (Real.pi * w / Real.cos s) := by
          apply ENNReal.ofReal_le_ofReal
          apply div_le_div_of_nonneg_right _ hcs.le
          rw [← hsN]
          nlinarith [mul_le_mul_of_nonneg_left hsin (by positivity : 0 ≤ (N:ℝ) * (2 * w))]

/-- Barbier's theorem for the support curve. -/
theorem CW.perimeter (h : CW e1 e2 w P S x) [NullSingletonClass (μH[1] : Measure E)] (a : ℝ) :
    μH[1] (x '' Icc a (a + 2 * Real.pi)) = ENNReal.ofReal (Real.pi * w) := by
  have hs : Filter.Tendsto (fun N : ℕ => Real.pi / 2 / (N:ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hc : Filter.Tendsto (fun N : ℕ => Real.cos (Real.pi / 2 / (N:ℝ))) Filter.atTop
      (nhds 1) := by
    have := (Real.continuous_cos.tendsto 0).comp hs
    rwa [Real.cos_zero] at this
  have hev : ∀ᶠ N : ℕ in Filter.atTop, 2 ≤ N := Filter.eventually_ge_atTop 2
  apply le_antisymm
  · have hlim : Filter.Tendsto
        (fun N : ℕ => ENNReal.ofReal (Real.pi * w / Real.cos (Real.pi / 2 / (N:ℝ))))
        Filter.atTop (nhds (ENNReal.ofReal (Real.pi * w))) := by
      have := (tendsto_const_nhds (x := Real.pi * w)).div hc one_ne_zero
      rw [div_one] at this
      exact (ENNReal.continuous_ofReal.tendsto _).comp this
    exact ge_of_tendsto hlim (hev.mono fun N hN => (h.perimeter_bounds a N hN).2)
  · have hlim : Filter.Tendsto
        (fun N : ℕ => ENNReal.ofReal (Real.pi * w * Real.cos (Real.pi / 2 / (N:ℝ))))
        Filter.atTop (nhds (ENNReal.ofReal (Real.pi * w))) := by
      have := (tendsto_const_nhds (x := Real.pi * w)).mul hc
      rw [mul_one] at this
      exact (ENNReal.continuous_ofReal.tendsto _).comp this
    exact le_of_tendsto hlim (hev.mono fun N hN => (h.perimeter_bounds a N hN).1)

theorem CW.frontier_eq (h : CW e1 e2 w P S x) (hcl : IsClosed S) (hcv : Convex ℝ S) :
    intrinsicFrontier ℝ S = x '' Icc (-Real.pi) Real.pi := by
  rw [← intrinsicClosure_sdiff_intrinsicInterior,
    IsClosed.intrinsicClosure (hcl.preimage continuous_subtype_val)]
  ext y
  constructor
  · rintro ⟨hyS, hyI⟩
    by_contra hne
    have hpos : ∀ θ ∈ Icc (-Real.pi) Real.pi, 0 < inner ℝ (x θ - y) (dir e1 e2 θ) := by
      intro θ hθ
      rw [inner_sub_left, sub_pos]
      exact lt_of_le_of_ne (h.supp y hyS θ) fun heq => hne ⟨θ, hθ, (h.uniq hyS heq).symm⟩
    have hcont : ContinuousOn (fun θ => inner ℝ (x θ - y) (dir e1 e2 θ))
        (Icc (-Real.pi) Real.pi) :=
      ((h.cont.sub continuous_const).inner (dir_continuous e1 e2)).continuousOn
    obtain ⟨θ0, hθ0, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (by linarith [Real.pi_pos])) hcont
    obtain ⟨r, hr⟩ : ∃ r, r = inner ℝ (x θ0 - y) (dir e1 e2 θ0) := ⟨_, rfl⟩
    have hrpos : 0 < r := hr ▸ hpos θ0 hθ0
    have hge : ∀ θ ∈ Icc (-Real.pi) Real.pi, r ≤ inner ℝ (x θ - y) (dir e1 e2 θ) :=
      fun θ hθ => hr ▸ hmin hθ
    apply hyI
    rw [mem_intrinsicInterior]
    have hyA : y ∈ affineSpan ℝ S := subset_affineSpan ℝ S hyS
    refine ⟨⟨y, hyA⟩, ?_, rfl⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨r, hrpos, ?_⟩
    rintro ⟨p, hpA⟩ hp
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hp
    show p ∈ S
    have hpP : p ∈ P := by
      have hle : affineSpan ℝ S ≤ P.toAffineSubspace := affineSpan_le.mpr h.sub
      exact hle hpA
    refine (iInter_halfSpaces_eq hcv hcl).subset (mem_iInter.mpr fun l => ?_)
    show ∃ z ∈ S, l p ≤ l z
    by_cases hl : l e1 = 0 ∧ l e2 = 0
    · refine ⟨y, hyS, le_of_eq ?_⟩
      have hd := h.dec (p - y) (P.sub_mem hpP (h.sub hyS))
      have h0 : l (p - y) = 0 := by rw [hd]; simp [hl.1, hl.2]
      rw [map_sub] at h0; linarith
    · obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ⟨l e1, l e2⟩ := ⟨_, rfl⟩
      have hre : z.re = l e1 := by rw [hz]
      have him : z.im = l e2 := by rw [hz]
      have hz0 : z ≠ 0 := by
        intro h0; apply hl
        rw [← hre, ← him, h0]; simp
      have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hcos := Complex.cos_arg hz0
      have hsin := Complex.sin_arg z
      have hτ : Complex.arg z ∈ Icc (-Real.pi) Real.pi :=
        ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
      generalize Complex.arg z = τ at hcos hsin hτ
      refine ⟨x τ, h.mem τ, ?_⟩
      have hd := h.dec (p - x τ) (P.sub_mem hpP (h.sub (h.mem τ)))
      have hl' : l (p - x τ) = ‖z‖ * inner ℝ (p - x τ) (dir e1 e2 τ) := by
        conv_lhs => rw [hd]
        rw [inner_dir, hcos, hsin, hre, him]
        simp only [map_add, map_smul, smul_eq_mul]
        field_simp
      have hin : inner ℝ (p - x τ) (dir e1 e2 τ) ≤ 0 := by
        have h1 := hge τ hτ
        have h2 : inner ℝ (p - y) (dir e1 e2 τ) ≤ ‖p - y‖ := by
          calc inner ℝ (p - y) (dir e1 e2 τ) ≤ ‖p - y‖ * ‖dir e1 e2 τ‖ := real_inner_le_norm _ _
            _ = ‖p - y‖ := by rw [h.dir_norm, mul_one]
        have e : p - x τ = (p - y) - (x τ - y) := by abel
        rw [e, inner_sub_left]; linarith
      have hfin : l (p - x τ) ≤ 0 := by
        rw [hl']; exact mul_nonpos_of_nonneg_of_nonpos hnorm.le hin
      rw [map_sub] at hfin; linarith
  · rintro ⟨θ, -, rfl⟩
    refine ⟨h.mem θ, fun hI => ?_⟩
    rw [mem_intrinsicInterior] at hI
    obtain ⟨⟨y, hyA⟩, hy, hyx⟩ := hI
    replace hyx : y = x θ := hyx
    subst hyx
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
    obtain ⟨ε, hε, hball⟩ := hy
    have hw := h.wpos
    have hdir : dir e1 e2 θ = (1/w) • (x θ - x (θ + Real.pi)) := by
      rw [h.anti, sub_sub_cancel, smul_smul, one_div, inv_mul_cancel₀ hw.ne', one_smul]
    obtain ⟨p, hp⟩ : ∃ p, p = x θ + (ε/2) • dir e1 e2 θ := ⟨_, rfl⟩
    have hpA : p ∈ affineSpan ℝ S := by
      have h1 : x θ ∈ affineSpan ℝ S := subset_affineSpan ℝ S (h.mem θ)
      have h2 : x (θ + Real.pi) ∈ affineSpan ℝ S := subset_affineSpan ℝ S (h.mem _)
      have := AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ S) (ε/2 * (1/w)) h1 h2 h1
      convert this using 1
      rw [hp, hdir, vsub_eq_sub, vadd_eq_add, smul_smul, add_comm]
    have hpS : p ∈ S := by
      have hmem : (⟨p, hpA⟩ : affineSpan ℝ S) ∈ Metric.ball (⟨x θ, hyA⟩ : affineSpan ℝ S) ε := by
        rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
        show ‖p - x θ‖ < ε
        rw [hp, add_sub_cancel_left, norm_smul,
          h.dir_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
        linarith
      exact hball hmem
    have hfin := h.supp p hpS θ
    rw [hp, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h.dir_norm] at hfin
    linarith

end

end OMA.P450249


open MeasureTheory Measure Set
namespace OMA.P450249
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def height (e n : E) : ℝ := 10 + (inner ℝ e n)^3

def point (e n : E) : E :=
  (10 - 2 * (inner ℝ e n)^3) • n + (3 * (inner ℝ e n)^2) • e

def body (e : E) : Set E := {y | ∀ n : E, ‖n‖ = 1 → inner ℝ y n ≤ height e n}

theorem point_val {e n : E} (hn : ‖n‖ = 1) : inner ℝ (point e n) n = height e n := by
  simp only [point, height, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
  ring

theorem unit_bounds {e n : E} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) :
    -1 ≤ inner ℝ e n ∧ inner ℝ e n ≤ 1 := by
  apply abs_le.mp
  simpa [he, hn] using abs_real_inner_le_norm e n

theorem cube_bounds {a : ℝ} (ha : -1 ≤ a ∧ a ≤ 1) : -1 ≤ a^3 ∧ a^3 ≤ 1 := by
  constructor
  · nlinarith [mul_nonneg (by linarith [ha.1] : 0 ≤ a+1) (by nlinarith [sq_nonneg (a-1/2)] : 0 ≤ a^2-a+1)]
  · nlinarith [mul_nonneg (by linarith [ha.2] : 0 ≤ 1-a) (by nlinarith [sq_nonneg (a+1/2)] : 0 ≤ a^2+a+1)]

theorem point_mem {e n : E} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) : point e n ∈ body e := by
  intro m hm
  let a := inner ℝ e n
  let b := inner ℝ e m
  let d := inner ℝ n m
  have ha := unit_bounds he hn
  have hb := unit_bounds he hm
  have hd := (unit_bounds hn hm).2
  change -1 ≤ a ∧ a ≤ 1 at ha
  change -1 ≤ b ∧ b ≤ 1 at hb
  change d ≤ 1 at hd
  have hab : (b-a)^2 ≤ 2*(1-d) := by
    have H := abs_real_inner_le_norm e (m-n)
    rw [inner_sub_right, he, one_mul] at H
    have H' := pow_le_pow_left₀ (abs_nonneg _) H 2
    rw [sq_abs, norm_sub_sq_real, hn, hm, real_inner_comm n m] at H'
    dsimp [a,b,d]; linarith
  have ht : 0 ≤ (b-a)^2 * (b+2*a+3) :=
    mul_nonneg (sq_nonneg _) (by linarith [ha.1,hb.1])
  have hs : 0 ≤ (1-d)*(4-2*a^3) :=
    mul_nonneg (by linarith) (by linarith [(cube_bounds ha).2])
  simp only [point, inner_add_left, real_inner_smul_left, height]
  change (10-2*a^3)*d + 3*a^2*b ≤ 10+b^3
  nlinarith only [ht,hs,hab]

theorem point_neg (e n : E) : point e (-n) = point e n - (20:ℝ) • n := by
  simp only [point, inner_neg_right, smul_neg]
  module

theorem body_closed (e : E) : IsClosed (body e) := by
  have h : body e = ⋂ (n : E) (_ : ‖n‖ = 1), {y : E | inner ℝ y n ≤ height e n} := by
    ext; simp [body]
  rw [h]; exact isClosed_iInter fun n => isClosed_iInter fun _ =>
    isClosed_le (continuous_id.inner continuous_const) continuous_const

theorem body_convex (e : E) : Convex ℝ (body e) := by
  intro x hx y hy a b ha hb hsum n hn
  simp only [inner_add_left, real_inner_smul_left]
  nlinarith [mul_le_mul_of_nonneg_left (hx n hn) ha, mul_le_mul_of_nonneg_left (hy n hn) hb,
    congrArg (fun t : ℝ => t * height e n) hsum]

theorem body_interior {e : E} (he : ‖e‖ = 1) : (interior (body e)).Nonempty := by
  refine ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨1, zero_lt_one, ?_⟩)⟩
  intro y hy n hn
  rw [Metric.mem_ball, dist_zero_right] at hy
  have H := real_inner_le_norm y n
  rw [hn,mul_one] at H
  unfold height
  linarith [(cube_bounds (unit_bounds he hn)).1]

theorem norm_le_of_unit_bound {y : E} {r : ℝ} (hr : 0 ≤ r)
    (hy : ∀ n : E, ‖n‖ = 1 → inner ℝ y n ≤ r) : ‖y‖ ≤ r := by
  by_cases h : y = 0
  · simpa [h] using hr
  have H := hy (‖y‖⁻¹ • y) (norm_smul_inv_norm h)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at H
  have hn := norm_ne_zero_iff.mpr h
  field_simp [hn] at H
  nlinarith [norm_pos_iff.mpr h]

theorem body_compact [ProperSpace E] {e : E} (he : ‖e‖ = 1) : IsCompact (body e) := by
  apply (isCompact_closedBall (0:E) 11).of_isClosed_subset (body_closed e)
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  apply norm_le_of_unit_bound (by norm_num)
  intro n hn
  have := hy n hn
  unfold height at this
  linarith [(cube_bounds (unit_bounds he hn)).2]

theorem body_diam {e y z : E} (hy : y ∈ body e) (hz : z ∈ body e) : ‖y-z‖ ≤ 20 := by
  apply norm_le_of_unit_bound (by norm_num)
  intro n hn
  have h1 := hy n hn
  have h2 := hz (-n) (by simpa using hn)
  simp only [height, inner_neg_right] at h1 h2
  rw [inner_sub_left]; nlinarith

theorem center_val {e c : E} (he : ‖e‖ = 1) {r : ℝ} (hb : body e = Metric.closedBall c r)
    {n : E} (hn : ‖n‖ = 1) : inner ℝ c n = (inner ℝ e n)^3 := by
  have suppBall : ∀ v : E, ‖v‖ = 1 → inner ℝ c v + r = height e v := by
    intro v hv
    have hp := point_mem he hv
    rw [hb, Metric.mem_closedBall, dist_eq_norm] at hp
    have hr := (norm_nonneg _).trans hp
    have hy : c + r • v ∈ body e := by
      rw [hb, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hv,
        mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
    have h1 := hy v hv
    have h2 := real_inner_le_norm (point e v - c) v
    rw [inner_sub_left, point_val hv, hv, mul_one] at h2
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv] at h1
    linarith
  have h1 := suppBall n hn
  have h2 := suppBall (-n) (by simpa using hn)
  simp only [height, inner_neg_right] at h1 h2
  linarith

open OMA.S_mo_450249
def axis : Space := !₂[1,0,0]
def tilted (a : ℝ) : Space := !₂[3/5,a,0]

theorem axis0 : axis 0 = 1 := rfl
theorem axis1 : axis 1 = 0 := rfl
theorem axis2 : axis 2 = 0 := rfl
theorem tilted0 (a : ℝ) : tilted a 0 = 3/5 := rfl
theorem tilted1 (a : ℝ) : tilted a 1 = a := rfl
theorem tilted2 (a : ℝ) : tilted a 2 = 0 := rfl

theorem coord_dot (a b : Space) : inner ℝ a b = a 0*b 0+a 1*b 1+a 2*b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem unit_of_self {a : Space} (ha : inner ℝ a a = 1) : ‖a‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at ha
  nlinarith [norm_nonneg a]

theorem axis_unit : ‖axis‖ = 1 := by
  apply unit_of_self
  rw [coord_dot, axis0, axis1, axis2]; norm_num

theorem tilted_unit {a : ℝ} (h : a^2 = (4/5:ℝ)^2) : ‖tilted a‖ = 1 := by
  apply unit_of_self
  rw [coord_dot, tilted0, tilted1, tilted2]
  nlinarith

theorem body_not_ball (c : Space) (r : ℝ) : body axis ≠ Metric.closedBall c r := by
  intro hb
  have h1 := center_val axis_unit hb axis_unit
  have h2 := center_val axis_unit hb (tilted_unit (a := 4/5) (by norm_num))
  have h3 := center_val axis_unit hb (tilted_unit (a := -(4/5)) (by norm_num))
  simp only [coord_dot, axis0, axis1, axis2, tilted0, tilted1, tilted2] at h1 h2 h3
  linarith

def projMap (u : Space) : Space →ₗ[ℝ] Space where
  toFun y := y - inner ℝ y u • u
  map_add' x y := by rw [inner_add_left, add_smul]; abel
  map_smul' t y := by simp only [real_inner_smul_left, smul_sub, smul_smul, RingHom.id_apply]

theorem proj_cont (u : Space) : Continuous (projMap u) := by
  change Continuous (fun y : Space => y - inner ℝ y u • u)
  fun_prop

theorem proj_orth {u : Space} (hu : ‖u‖ = 1) (v : Space) : inner ℝ u (projMap u v) = 0 := by
  change inner ℝ u (v - inner ℝ v u • u) = 0
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, real_inner_comm u v]
  ring

theorem proj_inner {u n : Space} (hn : inner ℝ u n = 0) (v : Space) :
    inner ℝ (projMap u v) n = inner ℝ v n := by
  change inner ℝ (v - inner ℝ v u • u) n = _
  rw [inner_sub_left, real_inner_smul_left, hn]; ring

theorem proj_norm {u : Space} (hu : ‖u‖ = 1) (v : Space) : ‖projMap u v‖ ≤ ‖v‖ := by
  have H := proj_inner (proj_orth hu v) v
  rw [real_inner_self_eq_norm_sq] at H
  have H' := real_inner_le_norm v (projMap u v)
  nlinarith [norm_nonneg v, norm_nonneg (projMap u v), sq_nonneg (‖projMap u v‖ - ‖v‖)]

theorem shadow_perim (u : Space) (hu : ‖u‖ = 1) :
    shadowPerimeter (body axis) u = ENNReal.ofReal (Real.pi * 20) := by
  classical
  let s : Set (Fin 3) := {2}
  have ort : Orthonormal ℝ (s.domRestrict fun _ => u) := by
    change Orthonormal ℝ (({2} : Set (Fin 3)).domRestrict fun _ => u)
    exact ⟨fun i => by simpa using hu, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp [Space] : Module.finrank ℝ Space = Fintype.card (Fin 3)) ort
  have hb2 : b 2 = u := hb 2 (by simp [s])
  let D := dir (b 0) (b 1)
  have dn (t : ℝ) : ‖D t‖ = 1 := by
    apply unit_of_self
    simp only [D, dir, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, b.inner_eq_ite]
    norm_num
    nlinarith [Real.sin_sq_add_cos_sq t]
  have dp (t : ℝ) : inner ℝ u (D t) = 0 := by
    rw [← hb2, inner_dir]
    simp [b.inner_eq_ite, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  let X := fun t => projMap u (point axis (D t))
  let P := (ℝ ∙ u)ᗮ
  have H : CW (b 0) (b 1) 20 P (shadow (body axis) u) X := by
    constructor
    · simp [b.inner_eq_ite]
    · simp [b.inner_eq_ite]
    · norm_num [b.inner_eq_ite]
    · norm_num
    · apply (proj_cont u).comp
      dsimp only [point]
      have hD : Continuous D := dir_continuous _ _
      fun_prop
    · intro t
      exact ⟨point axis (D t), point_mem axis_unit (dn t), rfl⟩
    · rintro _ ⟨v,hv,rfl⟩ t
      change inner ℝ (projMap u v) (D t) ≤ inner ℝ (projMap u (point axis (D t))) (D t)
      rw [proj_inner (dp t), proj_inner (dp t), point_val (dn t)]
      exact hv _ (dn t)
    · rintro _ ⟨v,hv,rfl⟩ _ ⟨z,hz,rfl⟩
      change ‖projMap u v - projMap u z‖ ≤ 20
      rw [← map_sub]; exact (proj_norm hu _).trans (body_diam hv hz)
    · rintro _ ⟨v,hv,rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (proj_orth hu v)
    · intro v hv
      have hv2 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv
      have h := b.sum_repr v
      rw [Fin.sum_univ_three] at h
      simp only [b.repr_apply_apply, hb2, hv2, zero_smul, add_zero] at h
      simpa only [real_inner_comm v (b 0), real_inner_comm v (b 1)] using h.symm
    · intro t
      change projMap u (point axis (dir (b 0) (b 1) (t + Real.pi))) = X t - (20:ℝ) • D t
      rw [dir_add_pi, point_neg, map_sub, map_smul]
      have fixD : projMap u (D t) = D t := by
        change D t - inner ℝ (D t) u • u = D t
        rw [← real_inner_comm (D t) u, dp, zero_smul, sub_zero]
      change X t - (20:ℝ) • projMap u (D t) = _
      rw [fixD]
  have hclosed : IsClosed (shadow (body axis) u) :=
    ((body_compact axis_unit).image (proj_cont u)).isClosed
  have hcv : Convex ℝ (shadow (body axis) u) := (body_convex axis).is_linear_image (projMap u).isLinear
  letI : NullSingletonClass (μH[1] : Measure Space) := Measure.nullSingletonClass_hausdorff Space zero_lt_one
  rw [shadowPerimeter, H.frontier_eq hclosed hcv]
  convert H.perimeter (-Real.pi) using 2 <;> ring_nf

end
end OMA.P450249

open OMA.P450249 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450249.main) := by
  intro h
  obtain ⟨c,r,hb⟩ := h (body axis) (body_compact axis_unit) (body_convex axis) (body_interior axis_unit)
    ⟨_, shadow_perim⟩
  exact body_not_ball c r hb
