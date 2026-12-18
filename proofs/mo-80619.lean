import OMAStatements.S_mo_80619
import Mathlib

open MeasureTheory ProbabilityTheory

namespace OMA.P_mo_80619

/-- standard Gaussian on `Fin n → ℝ`. -/
noncomputable abbrev g (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1

noncomputable def nrm {n : ℕ} (v : Fin n → ℝ) : ℝ := √(∑ i, v i ^ 2)

noncomputable def hat {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : ℝ := v i / nrm v

theorem mp_lin {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hL : ∀ v, ∑ i, L v i ^ 2 = ∑ i, v i ^ 2) : MeasurePreserving L (g n) (g n) := by
  let e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let L' : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    e.symm.toLinearMap ∘ₗ L ∘ₗ e.toLinearMap
  have hiso : ∀ x, ‖L' x‖ = ‖x‖ := by
    intro x
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    congr 1
    exact hL _
  let I : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearIsometry.mk L' hiso).toLinearIsometryEquiv rfl
  have h1 := stdGaussian_map I
  rw [← map_pi_eq_stdGaussian] at h1
  refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
  have hm : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (PiLp.continuous_toLp 2 _).measurable
  have hm' : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) :=
    (PiLp.continuous_ofLp 2 _).measurable
  have key : (g n).map L = ((((g n).map (WithLp.toLp 2)).map I).map WithLp.ofLp) := by
    rw [Measure.map_map I.continuous.measurable hm,
      Measure.map_map hm' (I.continuous.measurable.comp hm)]
    rfl
  rw [key, h1, Measure.map_map hm' hm]
  exact Measure.map_id


def rot2 (c s : ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ := ![c * v 0 - s * v 1, s * v 0 + c * v 1]
def rotA (c s : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![c * v 0 - s * v 1, s * v 0 + c * v 1, v 2]
def rotB (c s : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![v 0, c * v 1 - s * v 2, s * v 1 + c * v 2]

theorem mp_rot2 {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : MeasurePreserving (rot2 c s) (g 2) (g 2) :=
  mp_lin { toFun := rot2 c s
           map_add' := fun a b => by ext i; fin_cases i <;> simp [rot2] <;> ring
           map_smul' := fun r a => by ext i; fin_cases i <;> simp [rot2] <;> ring }
    fun v => by simp [Fin.sum_univ_two, rot2]; linear_combination (v 0 ^ 2 + v 1 ^ 2) * h

theorem mp_rotA {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : MeasurePreserving (rotA c s) (g 3) (g 3) :=
  mp_lin { toFun := rotA c s
           map_add' := fun a b => by ext i; fin_cases i <;> simp [rotA] <;> ring
           map_smul' := fun r a => by ext i; fin_cases i <;> simp [rotA] <;> ring }
    fun v => by simp [Fin.sum_univ_three, rotA]; linear_combination (v 0 ^ 2 + v 1 ^ 2) * h

theorem mp_rotB {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : MeasurePreserving (rotB c s) (g 3) (g 3) :=
  mp_lin { toFun := rotB c s
           map_add' := fun a b => by ext i; fin_cases i <;> simp [rotB] <;> ring
           map_smul' := fun r a => by ext i; fin_cases i <;> simp [rotB] <;> ring }
    fun v => by simp [Fin.sum_univ_three, rotB]; linear_combination (v 1 ^ 2 + v 2 ^ 2) * h

theorem nrm_rot2 (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (v : Fin 2 → ℝ) : nrm (rot2 c s v) = nrm v := by
  simp only [nrm, Fin.sum_univ_two, rot2]; congr 1; simp; linear_combination (v 0 ^ 2 + v 1 ^ 2) * h

noncomputable def cw (w : Fin 2 → ℝ) : ℝ := if w = 0 then 1 else hat w 0
noncomputable def sw (w : Fin 2 → ℝ) : ℝ := if w = 0 then 0 else hat w 1

theorem nrm_sq {n : ℕ} (v : Fin n → ℝ) : nrm v ^ 2 = ∑ i, v i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem nrm_pos {n : ℕ} {v : Fin n → ℝ} (h : v ≠ 0) : 0 < nrm v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact Real.sqrt_pos.2 (lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hi).symm)
    (Finset.single_le_sum (f := fun i => v i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)))

theorem cw_sw (w : Fin 2 → ℝ) : cw w ^ 2 + sw w ^ 2 = 1 := by
  unfold cw sw; split_ifs with h
  · simp
  · have := nrm_pos h; have h2 := nrm_sq w; simp only [Fin.sum_univ_two] at h2
    simp only [hat]; field_simp; linarith

theorem Lgen (w y : Fin 2 → ℝ) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (a b : ℝ)
    (hk : ∀ y0 y1 : ℝ, w 0 * (c * y0 - s * y1) + w 1 * (s * y0 + c * y1) = a * y0 + b * y1) :
    w 0 * hat (rot2 c s y) 0 + w 1 * hat (rot2 c s y) 1 = a * hat y 0 + b * hat y 1 := by
  simp only [hat, nrm_rot2 c s hcs]
  simp only [rot2, Matrix.cons_val_zero, Matrix.cons_val_one, div_eq_mul_inv]
  linear_combination (nrm y)⁻¹ * hk (y 0) (y 1)

theorem L1 (w y : Fin 2 → ℝ) :
    w 0 * hat (rot2 (cw w) (sw w) y) 0 + w 1 * hat (rot2 (cw w) (sw w) y) 1 = nrm w * hat y 0 := by
  have := Lgen w y (cw_sw w) (nrm w) 0 fun y0 y1 => by
    unfold cw sw; split_ifs with h
    · subst h; simp [nrm]
    · have := nrm_pos h; have h2 := nrm_sq w; simp only [Fin.sum_univ_two] at h2
      simp only [hat]; field_simp; linear_combination (-y0) * h2
  simpa using this

theorem L2 (w y : Fin 2 → ℝ) :
    w 0 * hat (rot2 (sw w) (-cw w) y) 0 + w 1 * hat (rot2 (sw w) (-cw w) y) 1 =
      nrm w * hat y 1 := by
  have := Lgen w y (c := sw w) (s := -cw w) (by rw [neg_sq]; linarith [cw_sw w]) 0 (nrm w)
    fun y0 y1 => by
    unfold cw sw; split_ifs with h
    · subst h; simp [nrm]
    · have := nrm_pos h; have h2 := nrm_sq w; simp only [Fin.sum_univ_two] at h2
      simp only [hat]; field_simp; linear_combination (-y1) * h2
  simpa using this

theorem mp_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ρ : Measure α}
    {ν : Measure β} [SFinite ρ] [SFinite ν] (T : β → α → α) (hT : Measurable (Function.uncurry T))
    (h : ∀ b, MeasurePreserving (T b) ρ ρ) :
    MeasurePreserving (fun p : α × β => (T p.2 p.1, p.2)) (ρ.prod ν) (ρ.prod ν) :=
  (Measure.measurePreserving_swap).comp
    (((MeasurePreserving.id ν).skew_product hT (ae_of_all _ fun b => (h b).map_eq)).comp
      Measure.measurePreserving_swap)

theorem mp_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ρ : Measure α}
    {ν : Measure β} [SFinite ρ] [SFinite ν] (T : α → β → β) (hT : Measurable (Function.uncurry T))
    (h : ∀ a, MeasurePreserving (T a) ν ν) :
    MeasurePreserving (fun p : α × β => (p.1, T p.1 p.2)) (ρ.prod ν) (ρ.prod ν) :=
  (MeasurePreserving.id ρ).skew_product hT (ae_of_all _ fun b => (h b).map_eq)


section meas
variable {α : Type*} [MeasurableSpace α]

theorem m_nrm {n : ℕ} {f : α → Fin n → ℝ} (hf : Measurable f) :
    Measurable fun a => nrm (f a) := by
  unfold nrm; have := fun i => (measurable_pi_apply i).comp hf; fun_prop

theorem m_hat {n : ℕ} {f : α → Fin n → ℝ} (hf : Measurable f) (i : Fin n) :
    Measurable fun a => hat (f a) i := by
  exact ((measurable_pi_apply i).comp hf).div (m_nrm hf)

theorem m_vec2 {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => ![a x, b x] := by
  rw [measurable_pi_iff]; intro i; fin_cases i <;> simpa

theorem m_vec3 {a b c : α → ℝ} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    Measurable fun x => ![a x, b x, c x] := by
  rw [measurable_pi_iff]; intro i; fin_cases i <;> simpa

theorem m_cw {f : α → Fin 2 → ℝ} (hf : Measurable f) : Measurable fun a => cw (f a) :=
  (Measurable.ite (p := fun x => x = 0) (measurableSet_singleton 0) measurable_const
    (m_hat measurable_id 0) : Measurable cw).comp hf

theorem m_sw {f : α → Fin 2 → ℝ} (hf : Measurable f) : Measurable fun a => sw (f a) :=
  (Measurable.ite (p := fun x => x = 0) (measurableSet_singleton 0) measurable_const
    (m_hat measurable_id 1) : Measurable sw).comp hf

theorem m_rot2 {c s : α → ℝ} {f : α → Fin 2 → ℝ} (hc : Measurable c) (hs : Measurable s)
    (hf : Measurable f) : Measurable fun a => rot2 (c a) (s a) (f a) := by
  have := fun i => (measurable_pi_apply i).comp hf
  exact m_vec2 (by fun_prop) (by fun_prop)

theorem m_rotA {c s : α → ℝ} {f : α → Fin 3 → ℝ} (hc : Measurable c) (hs : Measurable s)
    (hf : Measurable f) : Measurable fun a => rotA (c a) (s a) (f a) := by
  have := fun i => (measurable_pi_apply i).comp hf
  exact m_vec3 (by fun_prop) (by fun_prop) (by fun_prop)

theorem m_rotB {c s : α → ℝ} {f : α → Fin 3 → ℝ} (hc : Measurable c) (hs : Measurable s)
    (hf : Measurable f) : Measurable fun a => rotB (c a) (s a) (f a) := by
  have := fun i => (measurable_pi_apply i).comp hf
  exact m_vec3 (by fun_prop) (by fun_prop) (by fun_prop)

end meas

noncomputable def u (x : Fin 2 → ℝ) (z : Fin 3 → ℝ) : Fin 2 → ℝ := ![hat x 0, hat x 1 * hat z 0]
noncomputable def v (z : Fin 3 → ℝ) : Fin 2 → ℝ := ![hat z 0, -hat z 1]
noncomputable def w (z : Fin 3 → ℝ) : Fin 2 → ℝ := ![hat z 1, hat z 2]

theorem m_u {α : Type*} [MeasurableSpace α] {x : α → Fin 2 → ℝ} {z : α → Fin 3 → ℝ}
    (hx : Measurable x) (hz : Measurable z) : Measurable fun a => u (x a) (z a) :=
  m_vec2 (m_hat hx 0) ((m_hat hx 1).mul (m_hat hz 0))
theorem m_v {α : Type*} [MeasurableSpace α] {z : α → Fin 3 → ℝ}
    (hz : Measurable z) : Measurable fun a => v (z a) := m_vec2 (m_hat hz 0) (m_hat hz 1).neg
theorem m_w {α : Type*} [MeasurableSpace α] {z : α → Fin 3 → ℝ}
    (hz : Measurable z) : Measurable fun a => w (z a) := m_vec2 (m_hat hz 1) (m_hat hz 2)

theorem MA : (∀ i, Measurable fun v : Fin 2 → ℝ => hat v i) ∧
    (∀ i, Measurable fun v : Fin 3 → ℝ => hat v i) ∧ Measurable (nrm : (Fin 2 → ℝ) → ℝ) ∧
    Measurable cw ∧ Measurable sw ∧
    Measurable (fun p : ℝ × ℝ × (Fin 2 → ℝ) => rot2 p.1 p.2.1 p.2.2) ∧
    Measurable (fun p : ℝ × ℝ × (Fin 3 → ℝ) => rotA p.1 p.2.1 p.2.2) ∧
    Measurable (fun p : ℝ × ℝ × (Fin 3 → ℝ) => rotB p.1 p.2.1 p.2.2) ∧
    Measurable (fun p : (Fin 2 → ℝ) × (Fin 3 → ℝ) => u p.1 p.2) ∧ Measurable v ∧ Measurable w :=
  ⟨fun i => m_hat measurable_id i, fun i => m_hat measurable_id i, m_nrm measurable_id,
    m_cw measurable_id, m_sw measurable_id,
    m_rot2 measurable_fst (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd),
    m_rotA measurable_fst (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd),
    m_rotB measurable_fst (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd),
    m_u measurable_fst measurable_snd, m_v measurable_id, m_w measurable_id⟩

abbrev Ω' := (Fin 2 → ℝ) × ((Fin 2 → ℝ) × (Fin 3 → ℝ))
noncomputable abbrev μ : Measure Ω' := (g 2).prod ((g 2).prod (g 3))

theorem S1 : μ.map (fun q => hat q.1 0 * hat q.2.1 0 + hat q.1 1 * hat q.2.1 1 * hat q.2.2 0) =
    μ.map (fun q => nrm (u q.1 q.2.2) * hat q.2.1 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := MA
  have hΨ : MeasurePreserving
      (fun q : Ω' => (q.1, (rot2 (cw (u q.1 q.2.2)) (sw (u q.1 q.2.2)) q.2.1, q.2.2))) μ μ :=
    mp_snd (fun x p => (rot2 (cw (u x p.2)) (sw (u x p.2)) p.1, p.2))
      (by unfold Function.uncurry; fun_prop) fun x =>
      mp_fst (fun z y => rot2 (cw (u x z)) (sw (u x z)) y) (by unfold Function.uncurry; fun_prop)
        fun _ => mp_rot2 (cw_sw _)
  conv_lhs => rw [← hΨ.map_eq, Measure.map_map (by fun_prop) hΨ.measurable]
  congr 1; funext q
  have := L1 (u q.1 q.2.2) q.2.1
  rw [show u q.1 q.2.2 0 = hat q.1 0 from rfl,
    show u q.1 q.2.2 1 = hat q.1 1 * hat q.2.2 0 from rfl]
    at this
  simp only [Function.comp]
  linear_combination this


theorem nrm_rotA (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (z : Fin 3 → ℝ) : nrm (rotA c s z) = nrm z := by
  simp only [nrm, Fin.sum_univ_three, rotA]; congr 1; simp
  linear_combination (z 0 ^ 2 + z 1 ^ 2) * h

theorem nrm_rotB (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (z : Fin 3 → ℝ) : nrm (rotB c s z) = nrm z := by
  simp only [nrm, Fin.sum_univ_three, rotB]; congr 1; simp
  linear_combination (z 1 ^ 2 + z 2 ^ 2) * h

theorem ae_ne {n : ℕ} [NeZero n] : ∀ᵐ y ∂(g n), y ≠ 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  filter_upwards [Measure.ae_eval_ne (μ := fun _ : Fin n => gaussianReal 0 1) 0 0] with y hy h
  exact hy (by simp [h])

theorem hat_sq {n : ℕ} {v : Fin n → ℝ} (h : v ≠ 0) : ∑ i, hat v i ^ 2 = 1 := by
  have := nrm_pos h
  simp only [hat, div_pow, ← Finset.sum_div, ← nrm_sq]
  field_simp

theorem cw_eq {y : Fin 2 → ℝ} (h : y ≠ 0) : cw y = hat y 0 := if_neg h
theorem sw_eq {y : Fin 2 → ℝ} (h : y ≠ 0) : sw y = hat y 1 := if_neg h

theorem S23 : μ.map (fun q => hat q.2.2 0) = μ.map (fun q => nrm (v q.2.2) * hat q.2.1 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := MA
  have hΨ3 : MeasurePreserving
      (fun q : Ω' => (q.1, (rot2 (cw (v q.2.2)) (sw (v q.2.2)) q.2.1, q.2.2))) μ μ :=
    mp_snd (fun _ p => (rot2 (cw (v p.2)) (sw (v p.2)) p.1, p.2))
      (by unfold Function.uncurry; fun_prop) fun _ =>
      mp_fst (fun z y => rot2 (cw (v z)) (sw (v z)) y) (by unfold Function.uncurry; fun_prop)
        fun _ => mp_rot2 (cw_sw _)
  have ha : μ.map (fun q => nrm (v q.2.2) * hat q.2.1 0) =
      μ.map (fun q => v q.2.2 0 * hat q.2.1 0 + v q.2.2 1 * hat q.2.1 1) := by
    conv_rhs => rw [← hΨ3.map_eq, Measure.map_map (by fun_prop) hΨ3.measurable]
    congr 1; funext q; exact (L1 _ _).symm
  have hΨ2 : MeasurePreserving
      (fun q : Ω' => (q.1, (q.2.1, rotA (cw q.2.1) (sw q.2.1) q.2.2))) μ μ :=
    mp_snd (fun _ p => (p.1, rotA (cw p.1) (sw p.1) p.2))
      (by unfold Function.uncurry; fun_prop) fun _ =>
      mp_snd (fun y z => rotA (cw y) (sw y) z) (by unfold Function.uncurry; fun_prop)
        fun _ => mp_rotA (cw_sw _)
  rw [ha]
  conv_lhs => rw [← hΨ2.map_eq, Measure.map_map (by fun_prop) hΨ2.measurable]
  apply Measure.map_congr
  filter_upwards [(Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd :
    Measure.QuasiMeasurePreserving (fun q : Ω' => q.2.1) μ (g 2)).ae ae_ne] with q hq
  simp only [Function.comp] at hq ⊢
  unfold hat
  rw [nrm_rotA _ _ (cw_sw _), cw_eq hq, sw_eq hq]
  simp only [v, rotA, hat, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

noncomputable abbrev ν : Measure ((Fin 2 → ℝ) × (Fin 3 → ℝ)) := (g 2).prod (g 3)

theorem S45a : ν.map (fun p => hat p.2 2) = ν.map (fun p => hat p.1 1 * nrm (w p.2)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := MA
  have hΦ1 : MeasurePreserving (fun p : (Fin 2 → ℝ) × (Fin 3 → ℝ) =>
      (p.1, rotB (sw p.1) (cw p.1) p.2)) ν ν :=
    mp_snd (fun x z => rotB (sw x) (cw x) z) (by unfold Function.uncurry; fun_prop)
      fun _ => mp_rotB (by rw [add_comm]; exact cw_sw _)
  have hΦ2 : MeasurePreserving (fun p : (Fin 2 → ℝ) × (Fin 3 → ℝ) =>
      (rot2 (sw (w p.2)) (-cw (w p.2)) p.1, p.2)) ν ν :=
    mp_fst (fun z x => rot2 (sw (w z)) (-cw (w z)) x) (by unfold Function.uncurry; fun_prop)
      fun _ => mp_rot2 (by rw [neg_sq, add_comm]; exact cw_sw _)
  have e1 : ν.map (fun p => hat p.2 2) =
      ν.map (fun p => w p.2 0 * hat p.1 0 + w p.2 1 * hat p.1 1) := by
    conv_lhs => rw [← hΦ1.map_eq, Measure.map_map (by fun_prop) hΦ1.measurable]
    apply Measure.map_congr
    filter_upwards [(Measure.quasiMeasurePreserving_fst : Measure.QuasiMeasurePreserving
      (fun p : (Fin 2 → ℝ) × (Fin 3 → ℝ) => p.1) ν (g 2)).ae ae_ne] with p hp
    simp only [Function.comp]
    unfold hat
    rw [nrm_rotB _ _ (by rw [add_comm]; exact cw_sw _), cw_eq hp, sw_eq hp]
    simp only [w, rotB, hat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    ring
  rw [e1]
  conv_lhs => rw [← hΦ2.map_eq, Measure.map_map (by fun_prop) hΦ2.measurable]
  congr 1; funext p
  simp only [Function.comp]
  rw [L2, mul_comm]

theorem S45 : ν.map (fun p => nrm (u p.1 p.2)) = ν.map (fun p => nrm (v p.2)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := MA
  have hφ : Measurable fun t : ℝ => √(1 - t ^ 2) := by fun_prop
  have e1 : ν.map (fun p => nrm (u p.1 p.2)) =
      ν.map (fun p => √(1 - (hat p.1 1 * nrm (w p.2)) ^ 2)) := by
    apply Measure.map_congr
    filter_upwards [(Measure.quasiMeasurePreserving_fst : Measure.QuasiMeasurePreserving
      (fun p : (Fin 2 → ℝ) × (Fin 3 → ℝ) => p.1) ν (g 2)).ae ae_ne,
      (Measure.quasiMeasurePreserving_snd : Measure.QuasiMeasurePreserving
      (fun p : (Fin 2 → ℝ) × (Fin 3 → ℝ) => p.2) ν (g 3)).ae ae_ne]
      with p hx hz
    have h1 := hat_sq hx; have h2 := hat_sq hz
    simp only [Fin.sum_univ_two, Fin.sum_univ_three] at h1 h2
    simp only [nrm, u, w, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    simp only [mul_pow]
    rw [Real.sq_sqrt (by positivity)]
    linear_combination h1 + hat p.1 1 ^ 2 * h2
  have e2 : ν.map (fun p => nrm (v p.2)) = ν.map (fun p => √(1 - hat p.2 2 ^ 2)) := by
    apply Measure.map_congr
    filter_upwards [(Measure.quasiMeasurePreserving_snd : Measure.QuasiMeasurePreserving
      (fun p : (Fin 2 → ℝ) × (Fin 3 → ℝ) => p.2) ν (g 3)).ae ae_ne]
      with p hz
    have h2 := hat_sq hz
    simp only [Fin.sum_univ_three] at h2
    simp only [nrm, v, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    linear_combination h2
  have := congrArg (Measure.map fun t : ℝ => √(1 - t ^ 2)) S45a
  rw [Measure.map_map hφ (by fun_prop), Measure.map_map hφ (by fun_prop)] at this
  rw [e1, e2]; exact this.symm


theorem core : μ.map (fun q => hat q.1 0 * hat q.2.1 0 + hat q.1 1 * hat q.2.1 1 * hat q.2.2 0) =
    μ.map (fun q => hat q.2.2 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := MA
  rw [S1, S23]
  have h1 := measurePreserving_prodAssoc (g 2) (g 2) (g 3)
  have hr : MeasurePreserving (fun q : Ω' => (q.2.1, (q.1, q.2.2))) μ μ :=
    (h1.comp ((Measure.measurePreserving_swap (μ := g 2) (ν := g 2)).prod
      (MeasurePreserving.id (g 3)))).comp h1.symm
  have key : ∀ F : (Fin 2 → ℝ) × (Fin 3 → ℝ) → ℝ, Measurable F →
      μ.map (fun q => F (q.1, q.2.2) * hat q.2.1 0) =
        ((g 2).prod (ν.map F)).map (fun p => p.2 * hat p.1 0) := by
    intro F hF
    rw [← Measure.map_id (μ := g 2), Measure.map_prod_map _ _ measurable_id hF,
      Measure.map_map (by fun_prop) (measurable_id.prodMap hF)]
    conv_lhs => rw [← hr.map_eq, Measure.map_map (by fun_prop) hr.measurable]
    rfl
  rw [key (fun p => nrm (u p.1 p.2)) (by fun_prop), key (fun p => nrm (v p.2)) (by fun_prop), S45]

theorem e_mp : MeasurePreserving
    (fun a : Fin 7 → ℝ => (![a 0, a 1], (![a 2, a 3], ![a 4, a 5, a 6])))
    (g 7) μ := by
  let σ : Fin 2 ⊕ (Fin 2 ⊕ Fin 3) ≃ Fin 7 :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  have m1 := (measurePreserving_piCongrLeft (fun _ : Fin 7 => gaussianReal 0 1) σ).symm
  have m2 :=
    measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ (Fin 2 ⊕ Fin 3) => gaussianReal 0 1)
  have m3 := (MeasurePreserving.id (g 2)).prod
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 3 => gaussianReal 0 1))
  convert m3.comp (m2.comp m1) using 1
  funext a
  ext i <;> fin_cases i <;> rfl

end OMA.P_mo_80619

open OMA.P_mo_80619 in
theorem OMA.solution : type_of% @OMA.S_mo_80619.main := by
  intro Ω _ P _ X₁ X₂ Y₁ Y₂ Z₁ Z₂ Z₃ hind hlaw
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := MA
  have hae : ∀ i, AEMeasurable (![X₁, X₂, Y₁, Y₂, Z₁, Z₂, Z₃] i) P := fun i =>
    AEMeasurable.of_map_ne_zero (by rw [hlaw i]; exact IsProbabilityMeasure.ne_zero _)
  have hV : P.map (fun ω i => ![X₁, X₂, Y₁, Y₂, Z₁, Z₂, Z₃] i ω) = g 7 := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hae).1 hind]; simp only [hlaw]
  have hVm : AEMeasurable (fun ω i => ![X₁, X₂, Y₁, Y₂, Z₁, Z₂, Z₃] i ω) P :=
    aemeasurable_pi_lambda _ hae
  have step : ∀ F : Ω' → ℝ, Measurable F →
      P.map (fun ω => F (![X₁ ω, X₂ ω], (![Y₁ ω, Y₂ ω], ![Z₁ ω, Z₂ ω, Z₃ ω]))) = μ.map F := by
    intro F hF
    have : (fun ω => F (![X₁ ω, X₂ ω], (![Y₁ ω, Y₂ ω], ![Z₁ ω, Z₂ ω, Z₃ ω]))) =
        (F ∘ fun a : Fin 7 → ℝ => (![a 0, a 1], (![a 2, a 3], ![a 4, a 5, a 6]))) ∘
          (fun ω i => ![X₁, X₂, Y₁, Y₂, Z₁, Z₂, Z₃] i ω) := rfl
    rw [this, ← AEMeasurable.map_map_of_aemeasurable (hF.comp e_mp.measurable).aemeasurable hVm,
      hV, ← Measure.map_map hF e_mp.measurable, e_mp.map_eq]
  have hR := step (fun q => hat q.1 0 * hat q.2.1 0 + hat q.1 1 * hat q.2.1 1 * hat q.2.2 0)
    (by fun_prop)
  have hT := step (fun q => hat q.2.2 0) (by fun_prop)
  have hc := core
  rw [← hR, ← hT] at hc
  simp only [hat, nrm, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hc
  exact hc
