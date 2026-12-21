import OMAStatements.S_mo_374425

open OMA.S_mo_374425

namespace OMA.P_mo_374425

/-! ### Section 1: Basic operator algebra and l2norm bounds -/

noncomputable def B (u : ℤ × ℤ → ℂ) : ℤ × ℤ → ℂ := reg (lap u)

noncomputable def step (u : ℤ × ℤ → ℂ) : ℤ × ℤ → ℂ := reg (lapAdj (reg (lap u)))

noncomputable def M (u : ℤ × ℤ → ℂ) : ℤ × ℤ → ℂ := fun n => -(B^[4] u n)

noncomputable def wFun (n : ℤ × ℤ) : ℝ :=
  1 / (Real.sqrt ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) + 1)

lemma wFun_pos (n : ℤ × ℤ) : 0 < wFun n := by
  unfold wFun
  positivity

lemma wFun_le_one (n : ℤ × ℤ) : wFun n ≤ 1 := by
  unfold wFun
  have h1 : (1 : ℝ) ≤ Real.sqrt ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) + 1 := by
    have := Real.sqrt_nonneg ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)
    linarith
  exact div_le_one_of_le₀ h1 (by positivity)

lemma reg_eq_wFun_mul (u : ℤ × ℤ → ℂ) (n : ℤ × ℤ) :
    reg u n = (wFun n : ℂ) * u n := by
  unfold reg wFun
  simp [div_eq_mul_inv, mul_comm]

lemma lapAdj_eq_neg_lap (u : ℤ × ℤ → ℂ) (n : ℤ × ℤ) :
    lapAdj u n = -lap u n := by
  unfold lapAdj lap
  ring

lemma reg_add (u v : ℤ × ℤ → ℂ) (n : ℤ × ℤ) :
    reg (fun k => u k + v k) n = reg u n + reg v n := by
  simp only [reg_eq_wFun_mul]
  ring

lemma reg_smul (c : ℂ) (u : ℤ × ℤ → ℂ) (n : ℤ × ℤ) :
    reg (fun k => c * u k) n = c * reg u n := by
  simp only [reg_eq_wFun_mul]
  ring

lemma reg_neg (u : ℤ × ℤ → ℂ) (n : ℤ × ℤ) :
    reg (fun k => -u k) n = -reg u n := by
  simp only [reg_eq_wFun_mul]
  ring

lemma lap_add (u v : ℤ × ℤ → ℂ) (n : ℤ × ℤ) :
    lap (fun k => u k + v k) n = lap u n + lap v n := by
  unfold lap
  ring

lemma lap_smul (c : ℂ) (u : ℤ × ℤ → ℂ) (n : ℤ × ℤ) :
    lap (fun k => c * u k) n = c * lap u n := by
  unfold lap
  ring

lemma lap_neg (u : ℤ × ℤ → ℂ) (n : ℤ × ℤ) :
    lap (fun k => -u k) n = -lap u n := by
  unfold lap
  ring

lemma B_add (u v : ℤ × ℤ → ℂ) :
    B (fun k => u k + v k) = fun k => B u k + B v k := by
  funext n
  unfold B
  rw [show lap (fun k => u k + v k) = fun k => lap u k + lap v k from funext (lap_add u v)]
  exact reg_add _ _ n

lemma B_smul (c : ℂ) (u : ℤ × ℤ → ℂ) :
    B (fun k => c * u k) = fun k => c * B u k := by
  funext n
  unfold B
  rw [show lap (fun k => c * u k) = fun k => c * lap u k from funext (lap_smul c u)]
  exact reg_smul c _ n

lemma B_neg (u : ℤ × ℤ → ℂ) :
    B (fun k => -u k) = fun k => -B u k := by
  funext n
  unfold B
  rw [show lap (fun k => -u k) = fun k => -lap u k from funext (lap_neg u)]
  exact reg_neg _ n

lemma B_iter_add (k : ℕ) (u v : ℤ × ℤ → ℂ) :
    B^[k] (fun n => u n + v n) = fun n => B^[k] u n + B^[k] v n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, B_add]

lemma B_iter_smul (k : ℕ) (c : ℂ) (u : ℤ × ℤ → ℂ) :
    B^[k] (fun n => c * u n) = fun n => c * B^[k] u n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, B_smul]

lemma M_add (u v : ℤ × ℤ → ℂ) :
    M (fun n => u n + v n) = fun n => M u n + M v n := by
  funext n
  unfold M
  rw [B_iter_add]
  ring

lemma M_smul (c : ℂ) (u : ℤ × ℤ → ℂ) :
    M (fun n => c * u n) = fun n => c * M u n := by
  funext n
  unfold M
  rw [B_iter_smul]
  ring

lemma step_eq_neg_B2 (u : ℤ × ℤ → ℂ) :
    step u = fun n => -B (B u) n := by
  funext n
  unfold step B
  rw [show lapAdj (reg (lap u)) = fun k => -lap (reg (lap u)) k from funext (lapAdj_eq_neg_lap _)]
  exact reg_neg _ n

lemma step_step_eq_neg_M (u : ℤ × ℤ → ℂ) :
    step (step u) = fun n => -M u n := by
  funext n
  rw [step_eq_neg_B2, step_eq_neg_B2, B_neg, B_neg]
  unfold M
  simp [Function.iterate_succ_apply']

lemma step_smul (c : ℂ) (u : ℤ × ℤ → ℂ) :
    step (fun n => c * u n) = fun n => c * step u n := by
  funext n
  rw [step_eq_neg_B2, B_smul, B_smul, step_eq_neg_B2]
  ring

lemma step_iter_two_mul (m : ℕ) :
    step^[2 * m] delta0 = fun n => (-1 : ℂ) ^ m * M^[m] delta0 n := by
  induction m with
  | zero =>
    funext n
    simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 + 2 * m := by omega
    rw [h2, Function.iterate_add_apply, Function.iterate_succ_apply', Function.iterate_one]
    rw [ih, step_smul, step_smul, step_step_eq_neg_M]
    funext n
    rw [Function.iterate_succ_apply']
    ring

/-! ### Finite support and l2norm bounds -/

def HasFinSupp (u : ℤ × ℤ → ℂ) : Prop := (Function.support u).Finite

lemma delta0_finSupp : HasFinSupp delta0 := by
  unfold HasFinSupp
  refine Set.Finite.subset (Set.finite_singleton ((0 : ℤ), (0 : ℤ))) ?_
  intro n hn
  simp only [Function.mem_support, delta0, ne_eq] at hn
  by_contra h
  simp only [Set.mem_singleton_iff] at h
  exact hn (if_neg h)

lemma reg_finSupp {u : ℤ × ℤ → ℂ} (hu : HasFinSupp u) : HasFinSupp (reg u) := by
  refine hu.subset ?_
  intro n hn
  simp only [Function.mem_support, reg_eq_wFun_mul, ne_eq] at hn ⊢
  intro h0
  rw [h0, mul_zero] at hn
  exact hn rfl

lemma lap_finSupp {u : ℤ × ℤ → ℂ} (hu : HasFinSupp u) : HasFinSupp (lap u) := by
  have h1 : ((fun n : ℤ × ℤ => (n.1 - 1, n.2)) '' Function.support u).Finite := hu.image _
  have h2 : ((fun n : ℤ × ℤ => (n.1 + 1, n.2)) '' Function.support u).Finite := hu.image _
  have h3 : ((fun n : ℤ × ℤ => (n.1, n.2 - 1)) '' Function.support u).Finite := hu.image _
  have h4 : ((fun n : ℤ × ℤ => (n.1, n.2 + 1)) '' Function.support u).Finite := hu.image _
  refine ((h1.union h2).union (h3.union h4)).subset ?_
  intro n hn
  simp only [Function.mem_support, lap, ne_eq] at hn
  by_contra hmem
  simp only [Set.mem_union, Set.mem_image, Function.mem_support, not_or, not_exists, not_and] at hmem
  have c1 : u (n.1 + 1, n.2) = 0 := by
    by_contra hne
    exact hmem.1.1 (n.1 + 1, n.2) hne (by ext <;> simp)
  have c2 : u (n.1 - 1, n.2) = 0 := by
    by_contra hne
    exact hmem.1.2 (n.1 - 1, n.2) hne (by ext <;> simp)
  have c3 : u (n.1, n.2 + 1) = 0 := by
    by_contra hne
    exact hmem.2.1 (n.1, n.2 + 1) hne (by ext <;> simp)
  have c4 : u (n.1, n.2 - 1) = 0 := by
    by_contra hne
    exact hmem.2.2 (n.1, n.2 - 1) hne (by ext <;> simp)
  rw [c1, c2, c3, c4] at hn
  simp at hn

lemma lapAdj_finSupp {u : ℤ × ℤ → ℂ} (hu : HasFinSupp u) : HasFinSupp (lapAdj u) := by
  have h : Function.support (lapAdj u) = Function.support (lap u) := by
    ext n
    simp [Function.mem_support, lapAdj_eq_neg_lap]
  unfold HasFinSupp
  rw [h]
  exact lap_finSupp hu

lemma step_finSupp {u : ℤ × ℤ → ℂ} (hu : HasFinSupp u) : HasFinSupp (step u) :=
  reg_finSupp (lapAdj_finSupp (reg_finSupp (lap_finSupp hu)))

lemma step_iter_finSupp (k : ℕ) : HasFinSupp (step^[k] delta0) := by
  induction k with
  | zero => exact delta0_finSupp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step_finSupp ih

lemma summable_norm_sq {u : ℤ × ℤ → ℂ} (hu : HasFinSupp u) :
    Summable (fun n => ‖u n‖ ^ 2) := by
  refine summable_of_ne_finset_zero (s := hu.toFinset) ?_
  intro n hn
  have h0 : u n = 0 := by
    by_contra hne
    exact hn (hu.mem_toFinset.mpr hne)
  simp [h0]

lemma norm_zero_le_l2norm {u : ℤ × ℤ → ℂ} (hu : HasFinSupp u) :
    ‖u (0, 0)‖ ≤ l2norm u := by
  unfold l2norm
  have hle : ‖u (0, 0)‖ ^ 2 ≤ ∑' n, ‖u n‖ ^ 2 :=
    Summable.le_tsum (summable_norm_sq hu) (0, 0) (fun n _ => sq_nonneg _)
  calc ‖u (0, 0)‖ = Real.sqrt (‖u (0, 0)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (∑' n, ‖u n‖ ^ 2) := Real.sqrt_le_sqrt hle

lemma l2norm_reg_le {u : ℤ × ℤ → ℂ} (hu : HasFinSupp u) :
    l2norm (reg u) ≤ l2norm u := by
  unfold l2norm
  apply Real.sqrt_le_sqrt
  refine Summable.tsum_le_tsum ?_ (summable_norm_sq (reg_finSupp hu)) (summable_norm_sq hu)
  intro n
  have h1 : ‖reg u n‖ ≤ ‖u n‖ := by
    rw [reg_eq_wFun_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (wFun_pos n))]
    exact mul_le_of_le_one_left (norm_nonneg _) (wFun_le_one n)
  nlinarith [norm_nonneg (reg u n), norm_nonneg (u n)]

lemma l2norm_lap_le {u : ℤ × ℤ → ℂ} (hu : HasFinSupp u) :
    l2norm (lap u) ≤ 4 * l2norm u := by
  unfold l2norm
  have hS := summable_norm_sq hu
  let e1 : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun n => (n.1 + 1, n.2)
      invFun := fun n => (n.1 - 1, n.2)
      left_inv := fun ⟨a, b⟩ => by ext <;> simp
      right_inv := fun ⟨a, b⟩ => by ext <;> simp }
  let e2 : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun n => (n.1 - 1, n.2)
      invFun := fun n => (n.1 + 1, n.2)
      left_inv := fun ⟨a, b⟩ => by ext <;> simp
      right_inv := fun ⟨a, b⟩ => by ext <;> simp }
  let e3 : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun n => (n.1, n.2 + 1)
      invFun := fun n => (n.1, n.2 - 1)
      left_inv := fun ⟨a, b⟩ => by ext <;> simp
      right_inv := fun ⟨a, b⟩ => by ext <;> simp }
  let e4 : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun n => (n.1, n.2 - 1)
      invFun := fun n => (n.1, n.2 + 1)
      left_inv := fun ⟨a, b⟩ => by ext <;> simp
      right_inv := fun ⟨a, b⟩ => by ext <;> simp }
  have hS1 : Summable (fun n => ‖u (e1 n)‖ ^ 2) := hS.comp_injective e1.injective
  have hS2 : Summable (fun n => ‖u (e2 n)‖ ^ 2) := hS.comp_injective e2.injective
  have hS3 : Summable (fun n => ‖u (e3 n)‖ ^ 2) := hS.comp_injective e3.injective
  have hS4 : Summable (fun n => ‖u (e4 n)‖ ^ 2) := hS.comp_injective e4.injective
  have hsum : ∑' n, ‖lap u n‖ ^ 2 ≤ 16 * ∑' n, ‖u n‖ ^ 2 := by
    have hpt : ∀ n, ‖lap u n‖ ^ 2 ≤
        4 * (‖u (e1 n)‖ ^ 2 + ‖u (e2 n)‖ ^ 2 + ‖u (e3 n)‖ ^ 2 + ‖u (e4 n)‖ ^ 2) := by
      intro n
      have htri : ‖lap u n‖ ≤ ‖u (e1 n)‖ + ‖u (e2 n)‖ + ‖u (e3 n)‖ + ‖u (e4 n)‖ := by
        unfold lap
        calc ‖u (n.1 + 1, n.2) - u (n.1 - 1, n.2) +
              Complex.I * (u (n.1, n.2 + 1) - u (n.1, n.2 - 1))‖
            ≤ ‖u (n.1 + 1, n.2) - u (n.1 - 1, n.2)‖ +
              ‖Complex.I * (u (n.1, n.2 + 1) - u (n.1, n.2 - 1))‖ := norm_add_le _ _
          _ ≤ (‖u (n.1 + 1, n.2)‖ + ‖u (n.1 - 1, n.2)‖) +
              (‖u (n.1, n.2 + 1)‖ + ‖u (n.1, n.2 - 1)‖) := by
            rw [norm_mul, Complex.norm_I, one_mul]
            exact add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
          _ = ‖u (e1 n)‖ + ‖u (e2 n)‖ + ‖u (e3 n)‖ + ‖u (e4 n)‖ := by
            simp only [e1, e2, e3, e4, Equiv.coe_fn_mk]
            ring
      have hcs : (‖u (e1 n)‖ + ‖u (e2 n)‖ + ‖u (e3 n)‖ + ‖u (e4 n)‖) ^ 2 ≤
          4 * (‖u (e1 n)‖ ^ 2 + ‖u (e2 n)‖ ^ 2 + ‖u (e3 n)‖ ^ 2 + ‖u (e4 n)‖ ^ 2) := by
        nlinarith [sq_nonneg (‖u (e1 n)‖ - ‖u (e2 n)‖), sq_nonneg (‖u (e1 n)‖ - ‖u (e3 n)‖),
          sq_nonneg (‖u (e1 n)‖ - ‖u (e4 n)‖), sq_nonneg (‖u (e2 n)‖ - ‖u (e3 n)‖),
          sq_nonneg (‖u (e2 n)‖ - ‖u (e4 n)‖), sq_nonneg (‖u (e3 n)‖ - ‖u (e4 n)‖)]
      nlinarith [norm_nonneg (lap u n), norm_nonneg (u (e1 n)), norm_nonneg (u (e2 n)),
        norm_nonneg (u (e3 n)), norm_nonneg (u (e4 n))]
    calc ∑' n, ‖lap u n‖ ^ 2
        ≤ ∑' n, 4 * (‖u (e1 n)‖ ^ 2 + ‖u (e2 n)‖ ^ 2 + ‖u (e3 n)‖ ^ 2 + ‖u (e4 n)‖ ^ 2) :=
          Summable.tsum_le_tsum hpt (summable_norm_sq (lap_finSupp hu))
            (((hS1.add hS2).add hS3).add hS4 |>.mul_left 4)
      _ = 4 * ∑' n, (‖u (e1 n)‖ ^ 2 + ‖u (e2 n)‖ ^ 2 + ‖u (e3 n)‖ ^ 2 + ‖u (e4 n)‖ ^ 2) :=
          tsum_mul_left
      _ = 4 * ((∑' n, ‖u (e1 n)‖ ^ 2) + (∑' n, ‖u (e2 n)‖ ^ 2) +
            (∑' n, ‖u (e3 n)‖ ^ 2) + (∑' n, ‖u (e4 n)‖ ^ 2)) := by
          rw [Summable.tsum_add ((hS1.add hS2).add hS3) hS4,
              Summable.tsum_add (hS1.add hS2) hS3,
              Summable.tsum_add hS1 hS2]
      _ = 16 * ∑' n, ‖u n‖ ^ 2 := by
          rw [e1.tsum_eq (fun m => ‖u m‖ ^ 2), e2.tsum_eq (fun m => ‖u m‖ ^ 2),
              e3.tsum_eq (fun m => ‖u m‖ ^ 2), e4.tsum_eq (fun m => ‖u m‖ ^ 2)]
          ring
  calc Real.sqrt (∑' n, ‖lap u n‖ ^ 2)
      ≤ Real.sqrt (16 * ∑' n, ‖u n‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt 16 * Real.sqrt (∑' n, ‖u n‖ ^ 2) := Real.sqrt_mul (by norm_num) _
    _ = 4 * Real.sqrt (∑' n, ‖u n‖ ^ 2) := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma l2norm_step_le {u : ℤ × ℤ → ℂ} (hu : HasFinSupp u) :
    l2norm (step u) ≤ 16 * l2norm u := by
  unfold step
  have h1 : l2norm (reg (lapAdj (reg (lap u)))) ≤ l2norm (lapAdj (reg (lap u))) :=
    l2norm_reg_le (lapAdj_finSupp (reg_finSupp (lap_finSupp hu)))
  have h2 : l2norm (lapAdj (reg (lap u))) = l2norm (lap (reg (lap u))) := by
    unfold l2norm
    congr 1
    congr 1
    funext n
    rw [lapAdj_eq_neg_lap, norm_neg]
  have h3 : l2norm (lap (reg (lap u))) ≤ 4 * l2norm (reg (lap u)) :=
    l2norm_lap_le (reg_finSupp (lap_finSupp hu))
  have h4 : l2norm (reg (lap u)) ≤ l2norm (lap u) :=
    l2norm_reg_le (lap_finSupp hu)
  have h5 : l2norm (lap u) ≤ 4 * l2norm u := l2norm_lap_le hu
  linarith

/-! ### Section 2: Rotational symmetry and parity subspace V1 -/

def RotInv (u : ℤ × ℤ → ℂ) : Prop := ∀ x y : ℤ, u (-y, x) = u (x, y)

def EvenSupp (u : ℤ × ℤ → ℂ) : Prop := ∀ x y : ℤ, Odd (x + y) → u (x, y) = 0

def InV1 (u : ℤ × ℤ → ℂ) : Prop := RotInv u ∧ EvenSupp u

lemma delta0_inV1 : InV1 delta0 := by
  constructor
  · intro x y
    unfold delta0
    by_cases h : (x, y) = (0, 0)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      simp
    · have h2 : (-y, x) ≠ (0, 0) := by
        intro h2
        rcases Prod.mk.inj h2 with ⟨hy, hx⟩
        exact h (Prod.ext hx (by omega))
      simp [h, h2]
  · intro x y hodd
    unfold delta0
    have h : (x, y) ≠ (0, 0) := by
      intro h0
      rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
      simp at hodd
    simp [h]

lemma wFun_rot (x y : ℤ) : wFun (-y, x) = wFun (x, y) := by
  unfold wFun
  congr 2
  push_cast
  ring

lemma B_rot {u : ℤ × ℤ → ℂ} {α : ℂ} (h : ∀ x y, u (-y, x) = α * u (x, y)) :
    ∀ x y, B u (-y, x) = (Complex.I * α) * B u (x, y) := by
  intro x y
  unfold B
  rw [reg_eq_wFun_mul, reg_eq_wFun_mul, wFun_rot]
  unfold lap
  have h1 : u (-y + 1, x) = α * u (x, y - 1) := by
    have := h x (y - 1)
    convert this using 2
    ext <;> simp <;> ring
  have h2 : u (-y - 1, x) = α * u (x, y + 1) := by
    have := h x (y + 1)
    convert this using 2
    ext <;> simp <;> ring
  have h3 : u (-y, x + 1) = α * u (x + 1, y) := h (x + 1) y
  have h4 : u (-y, x - 1) = α * u (x - 1, y) := h (x - 1) y
  rw [h1, h2, h3, h4]
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma M_rotInv {u : ℤ × ℤ → ℂ} (hu : RotInv u) : RotInv (M u) := by
  have h0 : ∀ x y, u (-y, x) = (1 : ℂ) * u (x, y) := fun x y => by rw [one_mul]; exact hu x y
  have h1 := B_rot h0
  have h2 := B_rot h1
  have h3 := B_rot h2
  have h4 := B_rot h3
  intro x y
  unfold M
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [h4 x y]
  have hi4 : Complex.I * (Complex.I * (Complex.I * (Complex.I * 1))) = 1 := by
    ring_nf
    simp [Complex.I_sq]
  rw [hi4, one_mul]

lemma B_even_to_odd {u : ℤ × ℤ → ℂ} (hu : EvenSupp u) :
    ∀ x y, Even (x + y) → B u (x, y) = 0 := by
  intro x y hev
  unfold B
  rw [reg_eq_wFun_mul]
  unfold lap
  have o1 : Odd (x + 1 + y) := by rcases hev with ⟨k, hk⟩; exact ⟨k, by omega⟩
  have o2 : Odd (x - 1 + y) := by rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have o3 : Odd (x + (y + 1)) := by rcases hev with ⟨k, hk⟩; exact ⟨k, by omega⟩
  have o4 : Odd (x + (y - 1)) := by rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  rw [hu _ _ o1, hu _ _ o2, hu _ _ o3, hu _ _ o4]
  simp

lemma B_odd_to_even {u : ℤ × ℤ → ℂ} (hu : ∀ x y, Even (x + y) → u (x, y) = 0) :
    EvenSupp (B u) := by
  intro x y hodd
  unfold B
  rw [reg_eq_wFun_mul]
  unfold lap
  have e1 : Even (x + 1 + y) := by rcases hodd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  have e2 : Even (x - 1 + y) := by rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
  have e3 : Even (x + (y + 1)) := by rcases hodd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  have e4 : Even (x + (y - 1)) := by rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
  rw [hu _ _ e1, hu _ _ e2, hu _ _ e3, hu _ _ e4]
  simp

lemma M_evenSupp {u : ℤ × ℤ → ℂ} (hu : EvenSupp u) : EvenSupp (M u) := by
  have h1 := B_even_to_odd hu
  have h2 := B_odd_to_even h1
  have h3 := B_even_to_odd h2
  have h4 := B_odd_to_even h3
  intro x y hodd
  unfold M
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [h4 x y hodd, neg_zero]

lemma M_inV1 {u : ℤ × ℤ → ℂ} (hu : InV1 u) : InV1 (M u) :=
  ⟨M_rotInv hu.1, M_evenSupp hu.2⟩

def canon (p : ℤ × ℤ) : ℤ × ℤ :=
  if p.1 = 0 ∧ p.2 = 0 then (0, 0)
  else if 0 < p.1 ∧ 0 ≤ p.2 then (p.1, p.2)
  else if p.1 ≤ 0 ∧ 0 < p.2 then (p.2, -p.1)
  else if p.1 < 0 ∧ p.2 ≤ 0 then (-p.1, -p.2)
  else (-p.2, p.1)

lemma RotInv.apply_canon {u : ℤ × ℤ → ℂ} (hu : RotInv u) (p : ℤ × ℤ) :
    u p = u (canon p) := by
  rcases p with ⟨x, y⟩
  unfold canon
  dsimp only
  split_ifs with h1 h2 h3 h4
  · rcases h1 with ⟨rfl, rfl⟩; rfl
  · rfl
  · simpa using hu y (-x)
  · exact (hu x y).symm.trans (hu (-y) x).symm
  · exact (hu x y).symm

lemma canon_spec (p : ℤ × ℤ) (hp : p ≠ (0, 0)) :
    0 < (canon p).1 ∧ 0 ≤ (canon p).2 := by
  rcases p with ⟨x, y⟩
  unfold canon
  dsimp only
  split_ifs with h1 h2 h3 h4
  · exfalso; exact hp (Prod.ext h1.1 h1.2)
  · exact h2
  · omega
  · omega
  · omega

lemma canon_ne_zero (p : ℤ × ℤ) (hp : p ≠ (0, 0)) : canon p ≠ (0, 0) := by
  have h := canon_spec p hp
  intro h0
  rw [h0] at h
  omega

lemma canon_sq_sum (p : ℤ × ℤ) :
    (canon p).1 ^ 2 + (canon p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rcases p with ⟨x, y⟩
  unfold canon
  dsimp only
  split_ifs with h1 h2 h3 h4
  · rcases h1 with ⟨rfl, rfl⟩; rfl
  · rfl
  · ring
  · ring
  · ring

lemma canon_even_iff (p : ℤ × ℤ) :
    Odd ((canon p).1 + (canon p).2) ↔ Odd (p.1 + p.2) := by
  rcases p with ⟨x, y⟩
  unfold canon
  dsimp only
  split_ifs with h1 h2 h3 h4
  · rcases h1 with ⟨rfl, rfl⟩; rfl
  · rfl
  · constructor <;> rintro ⟨k, hk⟩
    · exact ⟨k + x, by omega⟩
    · exact ⟨k - x, by omega⟩
  · constructor <;> rintro ⟨k, hk⟩
    · exact ⟨-k - 1, by omega⟩
    · exact ⟨-k - 1, by omega⟩
  · constructor <;> rintro ⟨k, hk⟩
    · exact ⟨k + y, by omega⟩
    · exact ⟨k - y, by omega⟩

/-! ### Section 3: Fixed-point Interval Arithmetic (S = 10000) -/

def S : ℕ := 10000

lemma S_pos_real : (0 : ℝ) < (S : ℝ) := by unfold S; norm_num

structure Ival where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq

def Ival.mem (I : Ival) (x : ℝ) : Prop :=
  (I.lo : ℝ) / (S : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (S : ℝ)

def Ival.zero : Ival := ⟨0, 0⟩
def Ival.one : Ival := ⟨S, S⟩
def Ival.exact (n : ℤ) : Ival := ⟨n, n⟩

def Ival.add (a b : Ival) : Ival := ⟨a.lo + b.lo, a.hi + b.hi⟩
def Ival.sub (a b : Ival) : Ival := ⟨a.lo - b.hi, a.hi - b.lo⟩
def Ival.neg (a : Ival) : Ival := ⟨-a.hi, -a.lo⟩

def Ival.mul (a b : Ival) : Ival :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  let mn := min (min p1 p2) (min p3 p4)
  let mx := max (max p1 p2) (max p3 p4)
  ⟨mn / (S : ℤ), (mx + (S : ℤ) - 1) / (S : ℤ)⟩

def Ival.absUb (a : Ival) : ℕ := max a.lo.natAbs a.hi.natAbs

lemma Ival.zero_mem : Ival.zero.mem 0 := by
  unfold Ival.mem Ival.zero
  simp

lemma Ival.one_mem : Ival.one.mem 1 := by
  unfold Ival.mem Ival.one S
  norm_num

lemma Ival.exact_mem (n : ℤ) : (Ival.exact n).mem ((n : ℝ) / (S : ℝ)) := by
  unfold Ival.mem Ival.exact
  exact ⟨le_rfl, le_rfl⟩

lemma Ival.add_mem {a b : Ival} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.add b).mem (x + y) := by
  unfold Ival.mem Ival.add at *
  push_cast
  rw [add_div, add_div]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

lemma Ival.sub_mem {a b : Ival} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.sub b).mem (x - y) := by
  unfold Ival.mem Ival.sub at *
  push_cast
  rw [sub_div, sub_div]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

lemma Ival.neg_mem {a : Ival} {x : ℝ} (hx : a.mem x) :
    a.neg.mem (-x) := by
  unfold Ival.mem Ival.neg at *
  push_cast
  rw [neg_div, neg_div]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

lemma Ival.mul_mem {a b : Ival} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.mul b).mem (x * y) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have hS2 : (0 : ℝ) < (S : ℝ) * (S : ℝ) := by positivity
  have hx' : (a.lo : ℝ) ≤ x * S ∧ x * S ≤ (a.hi : ℝ) := by
    unfold Ival.mem at hx
    exact ⟨(div_le_iff₀ hS).mp hx.1, (le_div_iff₀ hS).mp hx.2⟩
  have hy' : (b.lo : ℝ) ≤ y * S ∧ y * S ≤ (b.hi : ℝ) := by
    unfold Ival.mem at hy
    exact ⟨(div_le_iff₀ hS).mp hy.1, (le_div_iff₀ hS).mp hy.2⟩
  set p1 := a.lo * b.lo
  set p2 := a.lo * b.hi
  set p3 := a.hi * b.lo
  set p4 := a.hi * b.hi
  set mn := min (min p1 p2) (min p3 p4)
  set mx := max (max p1 p2) (max p3 p4)
  have hmn : (mn : ℝ) ≤ (x * S) * (y * S) := by
    have h1 : (mn : ℝ) ≤ (a.lo : ℝ) * (b.lo : ℝ) := by exact_mod_cast le_trans (min_le_left _ _) (min_le_left _ _)
    have h2 : (mn : ℝ) ≤ (a.lo : ℝ) * (b.hi : ℝ) := by exact_mod_cast le_trans (min_le_left _ _) (min_le_right _ _)
    have h3 : (mn : ℝ) ≤ (a.hi : ℝ) * (b.lo : ℝ) := by exact_mod_cast le_trans (min_le_right _ _) (min_le_left _ _)
    have h4 : (mn : ℝ) ≤ (a.hi : ℝ) * (b.hi : ℝ) := by exact_mod_cast le_trans (min_le_right _ _) (min_le_right _ _)
    have ha_lo : (mn : ℝ) ≤ (a.lo : ℝ) * (y * S) := by
      rcases le_total 0 (a.lo : ℝ) with h | h <;> nlinarith
    have ha_hi : (mn : ℝ) ≤ (a.hi : ℝ) * (y * S) := by
      rcases le_total 0 (a.hi : ℝ) with h | h <;> nlinarith
    rcases le_total 0 (y * S) with hy0 | hy0 <;> nlinarith
  have hmx : (x * S) * (y * S) ≤ (mx : ℝ) := by
    have h1 : (a.lo : ℝ) * (b.lo : ℝ) ≤ (mx : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : (a.lo : ℝ) * (b.hi : ℝ) ≤ (mx : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
    have h3 : (a.hi : ℝ) * (b.lo : ℝ) ≤ (mx : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
    have h4 : (a.hi : ℝ) * (b.hi : ℝ) ≤ (mx : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
    have ha_lo : (a.lo : ℝ) * (y * S) ≤ (mx : ℝ) := by
      rcases le_total 0 (a.lo : ℝ) with h | h <;> nlinarith
    have ha_hi : (a.hi : ℝ) * (y * S) ≤ (mx : ℝ) := by
      rcases le_total 0 (a.hi : ℝ) with h | h <;> nlinarith
    rcases le_total 0 (y * S) with hy0 | hy0 <;> nlinarith
  have hdiv_lo : ((mn / (S : ℤ) : ℤ) : ℝ) * (S : ℝ) ≤ (mn : ℝ) := by
    have h : (mn / (S : ℤ)) * (S : ℤ) ≤ mn := by
      rw [show (S : ℤ) = 10000 from rfl]
      omega
    exact_mod_cast h
  have hdiv_hi : (mx : ℝ) ≤ (((mx + (S : ℤ) - 1) / (S : ℤ) : ℤ) : ℝ) * (S : ℝ) := by
    have h : mx ≤ ((mx + (S : ℤ) - 1) / (S : ℤ)) * (S : ℤ) := by
      rw [show (S : ℤ) = 10000 from rfl]
      omega
    exact_mod_cast h
  unfold Ival.mem Ival.mul
  dsimp only
  constructor
  · rw [div_le_iff₀ hS]
    nlinarith
  · rw [le_div_iff₀ hS]
    nlinarith

lemma Ival.abs_le_absUb {a : Ival} {x : ℝ} (hx : a.mem x) :
    |x| ≤ (a.absUb : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  rw [abs_le]
  have hlo : -(a.absUb : ℝ) ≤ (a.lo : ℝ) := by
    have h1 : (a.lo.natAbs : ℤ) ≤ (a.absUb : ℤ) := by
      unfold Ival.absUb
      exact_mod_cast le_max_left a.lo.natAbs a.hi.natAbs
    have h2 : -(a.lo.natAbs : ℤ) ≤ a.lo := by omega
    have h3 : -(a.absUb : ℤ) ≤ a.lo := by omega
    exact_mod_cast h3
  have hhi : (a.hi : ℝ) ≤ (a.absUb : ℝ) := by
    have h1 : (a.hi.natAbs : ℤ) ≤ (a.absUb : ℤ) := by
      unfold Ival.absUb
      exact_mod_cast le_max_right a.lo.natAbs a.hi.natAbs
    have h2 : a.hi ≤ (a.hi.natAbs : ℤ) := Int.le_natAbs
    have h3 : a.hi ≤ (a.absUb : ℤ) := by omega
    exact_mod_cast h3
  constructor
  · calc -((a.absUb : ℝ) / (S : ℝ)) = (-(a.absUb : ℝ)) / (S : ℝ) := by ring
      _ ≤ (a.lo : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hlo (le_of_lt hS)
      _ ≤ x := hx.1
  · calc x ≤ (a.hi : ℝ) / (S : ℝ) := hx.2
      _ ≤ (a.absUb : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hhi (le_of_lt hS)

def isqrtBounds (m : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, hi => (lo, hi)
  | fuel + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if mid * mid ≤ m then isqrtBounds m fuel mid hi
    else isqrtBounds m fuel lo mid

lemma isqrtBounds_spec (m fuel lo hi : ℕ) (hlo : lo * lo ≤ m) (hhi : m ≤ hi * hi) :
    (isqrtBounds m fuel lo hi).1 * (isqrtBounds m fuel lo hi).1 ≤ m ∧
    m ≤ (isqrtBounds m fuel lo hi).2 * (isqrtBounds m fuel lo hi).2 := by
  induction fuel generalizing lo hi with
  | zero => exact ⟨hlo, hhi⟩
  | succ fuel ih =>
    unfold isqrtBounds
    dsimp only
    split_ifs with h
    · exact ih ((lo + hi) / 2) hi h hhi
    · exact ih lo ((lo + hi) / 2) hlo (by omega)

def invSqrtPlusOne (k : ℕ) : Ival :=
  let m := k * S * S
  let b := isqrtBounds m 21 0 (k * S + S)
  ⟨((S * S) / (b.2 + S) : ℕ), ((S * S + b.1 + S - 1) / (b.1 + S) : ℕ)⟩

lemma invSqrtPlusOne_mem_aux (k b1 b2 : ℕ)
    (h1 : b1 * b1 ≤ k * S * S) (h2 : k * S * S ≤ b2 * b2) :
    (⟨((S * S) / (b2 + S) : ℕ), ((S * S + b1 + S - 1) / (b1 + S) : ℕ)⟩ : Ival).mem
      (1 / (Real.sqrt (k : ℝ) + 1)) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have hlo_r : (b1 : ℝ) ≤ Real.sqrt (k : ℝ) * (S : ℝ) := by
    have hsq : (b1 : ℝ) ^ 2 ≤ (Real.sqrt (k : ℝ) * (S : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      have : ((b1 * b1 : ℕ) : ℝ) ≤ ((k * S * S : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at this
      linarith
    nlinarith [mul_nonneg (Real.sqrt_nonneg (k : ℝ)) (le_of_lt hS), Nat.cast_nonneg (α := ℝ) b1]
  have hhi_r : Real.sqrt (k : ℝ) * (S : ℝ) ≤ (b2 : ℝ) := by
    have hsq : (Real.sqrt (k : ℝ) * (S : ℝ)) ^ 2 ≤ (b2 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      have : ((k * S * S : ℕ) : ℝ) ≤ ((b2 * b2 : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at this
      linarith
    nlinarith [mul_nonneg (Real.sqrt_nonneg (k : ℝ)) (le_of_lt hS), Nat.cast_nonneg (α := ℝ) b2]
  have hd_pos : (0 : ℝ) < Real.sqrt (k : ℝ) + 1 := by positivity
  have hb1S_pos : 0 < b1 + S := by unfold S; omega
  unfold Ival.mem
  simp only [Int.cast_natCast]
  constructor
  · rw [div_le_div_iff₀ hS hd_pos]
    have hdiv : ((S * S) / (b2 + S)) * (b2 + S) ≤ S * S := Nat.div_mul_le_self _ _
    have hdiv_r : (((S * S) / (b2 + S) : ℕ) : ℝ) * ((b2 : ℝ) + (S : ℝ)) ≤ (S : ℝ) * (S : ℝ) := by
      exact_mod_cast hdiv
    have hbound : (Real.sqrt (k : ℝ) + 1) * (S : ℝ) ≤ (b2 : ℝ) + (S : ℝ) := by linarith
    have hnn : (0 : ℝ) ≤ (((S * S) / (b2 + S) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  · rw [div_le_div_iff₀ hd_pos hS]
    have hdiv : S * S ≤ ((S * S + b1 + S - 1) / (b1 + S)) * (b1 + S) := by
      have hrem : (S * S + b1 + S - 1) % (b1 + S) < b1 + S := Nat.mod_lt _ hb1S_pos
      have hdm := Nat.div_add_mod (S * S + b1 + S - 1) (b1 + S)
      rw [mul_comm] at hdm
      omega
    have hdiv_r : (S : ℝ) * (S : ℝ) ≤ (((S * S + b1 + S - 1) / (b1 + S) : ℕ) : ℝ) * ((b1 : ℝ) + (S : ℝ)) := by
      exact_mod_cast hdiv
    have hbound : (b1 : ℝ) + (S : ℝ) ≤ (Real.sqrt (k : ℝ) + 1) * (S : ℝ) := by linarith
    have hnn : (0 : ℝ) ≤ (((S * S + b1 + S - 1) / (b1 + S) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith

lemma invSqrtPlusOne_mem (k : ℕ) :
    (invSqrtPlusOne k).mem (1 / (Real.sqrt (k : ℝ) + 1)) := by
  have hhi0 : k * S * S ≤ (k * S + S) * (k * S + S) := by
    have h1 : k * S ≤ (k * S + S) := by omega
    have h2 : S ≤ (k * S + S) := by omega
    calc k * S * S = (k * S) * S := rfl
      _ ≤ (k * S + S) * (k * S + S) := Nat.mul_le_mul h1 h2
  have hb := isqrtBounds_spec (k * S * S) 21 0 (k * S + S) (Nat.zero_le _) hhi0
  exact invSqrtPlusOne_mem_aux k _ _ hb.1 hb.2

def invSqrtPt (n : ℤ × ℤ) : Ival :=
  invSqrtPlusOne (n.1.natAbs ^ 2 + n.2.natAbs ^ 2)

lemma invSqrtPt_mem (n : ℤ × ℤ) : (invSqrtPt n).mem (wFun n) := by
  unfold invSqrtPt wFun
  have hsq : ∀ z : ℤ, ((z.natAbs ^ 2 : ℕ) : ℝ) = (z : ℝ) ^ 2 := by
    intro z
    have h : ((z.natAbs : ℤ) ^ 2) = z ^ 2 := by
      rcases Int.natAbs_eq z with hz | hz <;> nlinarith
    have hr : (((z.natAbs : ℤ) ^ 2 : ℤ) : ℝ) = ((z ^ 2 : ℤ) : ℝ) := by exact_mod_cast h
    rw [Int.cast_pow, Int.cast_natCast, Int.cast_pow] at hr
    rw [Nat.cast_pow]
    exact hr
  have hcast : ((n.1.natAbs ^ 2 + n.2.natAbs ^ 2 : ℕ) : ℝ) = (n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2 := by
    rw [Nat.cast_add, hsq, hsq]
  rw [← hcast]
  exact invSqrtPlusOne_mem _

structure CIval where
  re : Ival
  im : Ival
  deriving DecidableEq

def CIval.mem (I : CIval) (z : ℂ) : Prop :=
  I.re.mem z.re ∧ I.im.mem z.im

def CIval.zero : CIval := ⟨Ival.zero, Ival.zero⟩
def CIval.one : CIval := ⟨Ival.one, Ival.zero⟩
def CIval.add (a b : CIval) : CIval := ⟨a.re.add b.re, a.im.add b.im⟩
def CIval.sub (a b : CIval) : CIval := ⟨a.re.sub b.re, a.im.sub b.im⟩
def CIval.neg (a : CIval) : CIval := ⟨a.re.neg, a.im.neg⟩
def CIval.mulI (a : CIval) : CIval := ⟨a.im.neg, a.re⟩
def CIval.mulR (r : Ival) (a : CIval) : CIval := ⟨r.mul a.re, r.mul a.im⟩
def CIval.mul (a b : CIval) : CIval :=
  ⟨(a.re.mul b.re).sub (a.im.mul b.im), (a.re.mul b.im).add (a.im.mul b.re)⟩
def CIval.normUb (a : CIval) : ℕ := a.re.absUb + a.im.absUb

lemma CIval.zero_mem : CIval.zero.mem 0 := ⟨Ival.zero_mem, Ival.zero_mem⟩
lemma CIval.one_mem : CIval.one.mem 1 := ⟨Ival.one_mem, Ival.zero_mem⟩

lemma CIval.add_mem {a b : CIval} {z w : ℂ} (hz : a.mem z) (hw : b.mem w) :
    (a.add b).mem (z + w) :=
  ⟨Ival.add_mem hz.1 hw.1, Ival.add_mem hz.2 hw.2⟩

lemma CIval.sub_mem {a b : CIval} {z w : ℂ} (hz : a.mem z) (hw : b.mem w) :
    (a.sub b).mem (z - w) :=
  ⟨Ival.sub_mem hz.1 hw.1, Ival.sub_mem hz.2 hw.2⟩

lemma CIval.neg_mem {a : CIval} {z : ℂ} (hz : a.mem z) :
    a.neg.mem (-z) :=
  ⟨Ival.neg_mem hz.1, Ival.neg_mem hz.2⟩

lemma CIval.mulI_mem {a : CIval} {z : ℂ} (hz : a.mem z) :
    a.mulI.mem (Complex.I * z) := by
  unfold CIval.mem CIval.mulI
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    Complex.mul_im, add_zero, zero_add]
  exact ⟨Ival.neg_mem hz.2, hz.1⟩

lemma CIval.mulR_mem {r : Ival} {a : CIval} {t : ℝ} {z : ℂ} (hr : r.mem t) (hz : a.mem z) :
    (CIval.mulR r a).mem ((t : ℂ) * z) := by
  unfold CIval.mem CIval.mulR
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_im, add_zero]
  exact ⟨Ival.mul_mem hr hz.1, Ival.mul_mem hr hz.2⟩

lemma CIval.mul_mem {a b : CIval} {z w : ℂ} (hz : a.mem z) (hw : b.mem w) :
    (a.mul b).mem (z * w) := by
  unfold CIval.mem CIval.mul
  simp only [Complex.mul_re, Complex.mul_im]
  exact ⟨Ival.sub_mem (Ival.mul_mem hz.1 hw.1) (Ival.mul_mem hz.2 hw.2),
         Ival.add_mem (Ival.mul_mem hz.1 hw.2) (Ival.mul_mem hz.2 hw.1)⟩

lemma CIval.norm_le_normUb {a : CIval} {z : ℂ} (hz : a.mem z) :
    ‖z‖ ≤ (a.normUb : ℝ) / (S : ℝ) := by
  have h1 : ‖z‖ ≤ |z.re| + |z.im| := by
    have hdecomp : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [← hdecomp]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [Complex.norm_real]
  have h2 := Ival.abs_le_absUb hz.1
  have h3 := Ival.abs_le_absUb hz.2
  unfold CIval.normUb
  push_cast
  rw [add_div]
  linarith

/-! ### Section 4: Backward propagation on association lists -/

def evalExact (E : List ((ℤ × ℤ) × ℂ)) (u : ℤ × ℤ → ℂ) : ℂ :=
  (E.map (fun kv => kv.2 * u kv.1)).sum

def Matches (E : List ((ℤ × ℤ) × ℂ)) (L : List ((ℤ × ℤ) × CIval)) : Prop :=
  List.Forall₂ (fun kv1 kv2 => kv1.1 = kv2.1 ∧ kv2.2.mem kv1.2) E L

def Represents (L : List ((ℤ × ℤ) × CIval)) (φ : (ℤ × ℤ → ℂ) → ℂ) : Prop :=
  ∃ E : List ((ℤ × ℤ) × ℂ), Matches E L ∧ ∀ u : ℤ × ℤ → ℂ, φ u = evalExact E u

def RepresentsV1 (L : List ((ℤ × ℤ) × CIval)) (φ : (ℤ × ℤ → ℂ) → ℂ) : Prop :=
  ∃ E : List ((ℤ × ℤ) × ℂ), Matches E L ∧ ∀ u : ℤ × ℤ → ℂ, RotInv u → φ u = evalExact E u

def insertAddIval (k : ℤ × ℤ) (v : CIval) : List ((ℤ × ℤ) × CIval) → List ((ℤ × ℤ) × CIval)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k = k' then (k', v'.add v) :: rest
    else (k', v') :: insertAddIval k v rest

def insertAddExact (k : ℤ × ℤ) (v : ℂ) : List ((ℤ × ℤ) × ℂ) → List ((ℤ × ℤ) × ℂ)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k = k' then (k', v' + v) :: rest
    else (k', v') :: insertAddExact k v rest

lemma evalExact_insertAdd (k : ℤ × ℤ) (v : ℂ) (E : List ((ℤ × ℤ) × ℂ)) (u : ℤ × ℤ → ℂ) :
    evalExact (insertAddExact k v E) u = v * u k + evalExact E u := by
  induction E with
  | nil => simp [insertAddExact, evalExact]
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    unfold insertAddExact evalExact
    split_ifs with hk
    · subst hk
      simp only [List.map_cons, List.sum_cons]
      ring
    · simp only [List.map_cons, List.sum_cons]
      unfold evalExact at ih
      rw [ih]
      ring

lemma matches_insertAdd {k : ℤ × ℤ} {v : ℂ} {vi : CIval} (hv : vi.mem v)
    {E : List ((ℤ × ℤ) × ℂ)} {L : List ((ℤ × ℤ) × CIval)} (h : Matches E L) :
    Matches (insertAddExact k v E) (insertAddIval k vi L) := by
  induction h with
  | nil =>
    exact List.Forall₂.cons ⟨rfl, hv⟩ List.Forall₂.nil
  | @cons a b E' L' hab hrest ih =>
    rcases a with ⟨k1, v1⟩
    rcases b with ⟨k2, v2⟩
    rcases hab with ⟨hk, hv12⟩
    dsimp only at hk hv12
    subst hk
    unfold insertAddExact insertAddIval
    split_ifs with heq
    · exact List.Forall₂.cons ⟨rfl, CIval.add_mem hv12 hv⟩ hrest
    · exact List.Forall₂.cons ⟨rfl, hv12⟩ ih

def mergeListIval (L : List ((ℤ × ℤ) × CIval)) : List ((ℤ × ℤ) × CIval) :=
  L.foldl (fun acc kv => insertAddIval kv.1 kv.2 acc) []

def mergeListExact (E : List ((ℤ × ℤ) × ℂ)) : List ((ℤ × ℤ) × ℂ) :=
  E.foldl (fun acc kv => insertAddExact kv.1 kv.2 acc) []

lemma foldl_insertAdd_exact (E acc : List ((ℤ × ℤ) × ℂ)) (u : ℤ × ℤ → ℂ) :
    evalExact (E.foldl (fun a kv => insertAddExact kv.1 kv.2 a) acc) u =
    evalExact E u + evalExact acc u := by
  induction E generalizing acc with
  | nil => simp [evalExact]
  | cons kv rest ih =>
    simp only [List.foldl_cons]
    rw [ih, evalExact_insertAdd]
    unfold evalExact
    simp only [List.map_cons, List.sum_cons]
    ring

lemma foldl_matches_insertAdd {E L : List _} (h : Matches E L)
    {accE accL : List _} (hacc : Matches accE accL) :
    Matches (E.foldl (fun a kv => insertAddExact kv.1 kv.2 a) accE)
            (L.foldl (fun a kv => insertAddIval kv.1 kv.2 a) accL) := by
  induction h generalizing accE accL with
  | nil => exact hacc
  | @cons a b E' L' hab hrest ih =>
    simp only [List.foldl_cons]
    rcases hab with ⟨hk, hv⟩
    rw [← hk]
    exact ih (matches_insertAdd hv hacc)

def stepBTListIval (L : List ((ℤ × ℤ) × CIval)) : List ((ℤ × ℤ) × CIval) :=
  mergeListIval (L.flatMap (fun kv =>
    let p := kv.1
    let wv := CIval.mulR (invSqrtPt p) kv.2
    let iwv := CIval.mulI wv
    [((p.1 + 1, p.2), wv), ((p.1 - 1, p.2), wv.neg),
     ((p.1, p.2 + 1), iwv), ((p.1, p.2 - 1), iwv.neg)]))

noncomputable def stepBTListExact (E : List ((ℤ × ℤ) × ℂ)) : List ((ℤ × ℤ) × ℂ) :=
  mergeListExact (E.flatMap (fun kv =>
    let p := kv.1
    let wv := (wFun p : ℂ) * kv.2
    let iwv := Complex.I * wv
    [((p.1 + 1, p.2), wv), ((p.1 - 1, p.2), -wv),
     ((p.1, p.2 + 1), iwv), ((p.1, p.2 - 1), -iwv)]))

lemma evalExact_flatMap_BT (E : List ((ℤ × ℤ) × ℂ)) (u : ℤ × ℤ → ℂ) :
    evalExact (E.flatMap (fun kv =>
      let p := kv.1
      let wv := (wFun p : ℂ) * kv.2
      let iwv := Complex.I * wv
      [((p.1 + 1, p.2), wv), ((p.1 - 1, p.2), -wv),
       ((p.1, p.2 + 1), iwv), ((p.1, p.2 - 1), -iwv)])) u =
    evalExact E (B u) := by
  induction E with
  | nil => simp [evalExact]
  | cons kv rest ih =>
    rcases kv with ⟨p, c⟩
    simp only [List.flatMap_cons]
    unfold evalExact at ih ⊢
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rw [ih]
    unfold B
    rw [reg_eq_wFun_mul]
    unfold lap
    ring

lemma matches_append {E1 E2 : List ((ℤ × ℤ) × ℂ)} {L1 L2 : List ((ℤ × ℤ) × CIval)}
    (h1 : Matches E1 L1) (h2 : Matches E2 L2) : Matches (E1 ++ E2) (L1 ++ L2) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact List.Forall₂.cons hab ih

lemma matches_flatMap_BT {E : List ((ℤ × ℤ) × ℂ)} {L : List ((ℤ × ℤ) × CIval)}
    (h : Matches E L) :
    Matches
      (E.flatMap (fun kv =>
        let p := kv.1
        let wv := (wFun p : ℂ) * kv.2
        let iwv := Complex.I * wv
        [((p.1 + 1, p.2), wv), ((p.1 - 1, p.2), -wv),
         ((p.1, p.2 + 1), iwv), ((p.1, p.2 - 1), -iwv)]))
      (L.flatMap (fun kv =>
        let p := kv.1
        let wv := CIval.mulR (invSqrtPt p) kv.2
        let iwv := CIval.mulI wv
        [((p.1 + 1, p.2), wv), ((p.1 - 1, p.2), wv.neg),
         ((p.1, p.2 + 1), iwv), ((p.1, p.2 - 1), iwv.neg)])) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons a b E' L' hab hrest ih =>
    rcases a with ⟨p1, c1⟩
    rcases b with ⟨p2, c2⟩
    rcases hab with ⟨hp, hc⟩
    dsimp only at hp hc
    subst hp
    have hwv := CIval.mulR_mem (invSqrtPt_mem p1) hc
    have hiwv := CIval.mulI_mem hwv
    simp only [List.flatMap_cons]
    refine matches_append ?_ ih
    exact List.Forall₂.cons ⟨rfl, hwv⟩
      (List.Forall₂.cons ⟨rfl, CIval.neg_mem hwv⟩
        (List.Forall₂.cons ⟨rfl, hiwv⟩
          (List.Forall₂.cons ⟨rfl, CIval.neg_mem hiwv⟩ List.Forall₂.nil)))

lemma represents_point (p : ℤ × ℤ) :
    Represents [(p, CIval.one)] (fun u => u p) := by
  refine ⟨[(p, 1)], List.Forall₂.cons ⟨rfl, CIval.one_mem⟩ List.Forall₂.nil, ?_⟩
  intro u
  simp [evalExact]

lemma represents_stepBT {L : List ((ℤ × ℤ) × CIval)} {φ : (ℤ × ℤ → ℂ) → ℂ}
    (h : Represents L φ) :
    Represents (stepBTListIval L) (fun u => φ (B u)) := by
  rcases h with ⟨E, hM, hE⟩
  refine ⟨stepBTListExact E, ?_, ?_⟩
  · exact foldl_matches_insertAdd (matches_flatMap_BT hM) List.Forall₂.nil
  · intro u
    dsimp only
    rw [hE (B u)]
    unfold stepBTListExact mergeListExact
    rw [foldl_insertAdd_exact, evalExact_flatMap_BT]
    simp [evalExact]

def coeffsM (p : ℤ × ℤ) : List ((ℤ × ℤ) × CIval) :=
  let L4 := stepBTListIval (stepBTListIval (stepBTListIval (stepBTListIval [(p, CIval.one)])))
  mergeListIval (L4.map (fun kv => (canon kv.1, kv.2.neg)))

lemma representsV1_coeffsM (p : ℤ × ℤ) :
    RepresentsV1 (coeffsM p) (fun u => M u p) := by
  have h0 := represents_point p
  have h1 := represents_stepBT h0
  have h2 := represents_stepBT h1
  have h3 := represents_stepBT h2
  have h4 := represents_stepBT h3
  rcases h4 with ⟨E, hM, hE⟩
  let E' := E.map (fun kv => (canon kv.1, -kv.2))
  refine ⟨mergeListExact E', ?_, ?_⟩
  · refine foldl_matches_insertAdd ?_ List.Forall₂.nil
    generalize hL : stepBTListIval (stepBTListIval (stepBTListIval (stepBTListIval [(p, CIval.one)]))) = L at hM
    clear hE hL
    induction hM with
    | nil => exact List.Forall₂.nil
    | @cons a b E1 L1 hab hrest ih =>
      rcases hab with ⟨hk, hv⟩
      exact List.Forall₂.cons ⟨congrArg canon hk, CIval.neg_mem hv⟩ ih
  · intro u hu
    unfold M
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    have heq := hE u
    dsimp only at heq
    rw [heq]
    unfold mergeListExact
    rw [foldl_insertAdd_exact]
    simp only [evalExact, List.map_nil, List.sum_nil, add_zero]
    clear hM hE heq
    induction E with
    | nil => simp [E']
    | cons kv rest ih =>
      simp only [E', List.map_cons, List.sum_cons] at ih ⊢
      rw [← hu.apply_canon kv.1, ← ih]
      ring

def subScaledList (L1 : List ((ℤ × ℤ) × CIval)) (c : CIval) (L2 : List ((ℤ × ℤ) × CIval)) :
    List ((ℤ × ℤ) × CIval) :=
  mergeListIval (L1 ++ L2.map (fun kv => (kv.1, (CIval.mul c kv.2).neg)))

lemma representsV1_subScaled {L1 L2 : List ((ℤ × ℤ) × CIval)}
    {φ1 φ2 : (ℤ × ℤ → ℂ) → ℂ} {cI : CIval} {c : ℂ}
    (h1 : RepresentsV1 L1 φ1) (h2 : RepresentsV1 L2 φ2) (hc : cI.mem c) :
    RepresentsV1 (subScaledList L1 cI L2) (fun u => φ1 u - c * φ2 u) := by
  rcases h1 with ⟨E1, hM1, hE1⟩
  rcases h2 with ⟨E2, hM2, hE2⟩
  let E2' := E2.map (fun kv => (kv.1, -(c * kv.2)))
  refine ⟨mergeListExact (E1 ++ E2'), ?_, ?_⟩
  · refine foldl_matches_insertAdd (matches_append hM1 ?_) List.Forall₂.nil
    clear hE1 hE2 hM1
    induction hM2 with
    | nil => exact List.Forall₂.nil
    | @cons a b _ _ hab _ ih =>
      exact List.Forall₂.cons ⟨hab.1, CIval.neg_mem (CIval.mul_mem hc hab.2)⟩ ih
  · intro u hu
    dsimp only
    rw [hE1 u hu, hE2 u hu]
    unfold mergeListExact
    rw [foldl_insertAdd_exact]
    simp only [evalExact, List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero]
    have hE2' : (E2'.map (fun kv => kv.2 * u kv.1)).sum = -(c * (E2.map (fun kv => kv.2 * u kv.1)).sum) := by
      clear hE1 hE2 hM1 hM2
      induction E2 with
      | nil => simp [E2']
      | cons kv rest ih =>
        simp only [E2', List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]
        ring
    rw [hE2']
    ring

/-! ### Consequence 1 & 2 of RepresentsV1: operator norm bound and evaluation on e -/

def sumNormUbNonzero (L : List ((ℤ × ℤ) × CIval)) : ℕ :=
  (L.map (fun kv => if kv.1 = (0, 0) then 0 else kv.2.normUb)).sum

lemma representsV1_norm_le_nonzero {L : List ((ℤ × ℤ) × CIval)} {φ : (ℤ × ℤ → ℂ) → ℂ}
    (h : RepresentsV1 L φ) {w : ℤ × ℤ → ℂ} (hwV : RotInv w) (hw0 : w (0, 0) = 0)
    {M0 : ℝ} (hM0 : 0 ≤ M0) (hwB : ∀ q, ‖w q‖ ≤ M0) :
    ‖φ w‖ ≤ ((sumNormUbNonzero L : ℝ) / (S : ℝ)) * M0 := by
  rcases h with ⟨E, hM, hE⟩
  rw [hE w hwV]
  unfold evalExact sumNormUbNonzero
  clear hE
  induction hM with
  | nil => simp
  | @cons a b E' L' hab hrest ih =>
    rcases a with ⟨k1, v1⟩
    rcases b with ⟨k2, v2⟩
    rcases hab with ⟨hk, hv⟩
    dsimp only at hk hv
    subst hk
    simp only [List.map_cons, List.sum_cons]
    have htri := norm_add_le (v1 * w k1) ((E'.map (fun kv => kv.2 * w kv.1)).sum)
    have hterm : ‖v1 * w k1‖ ≤ ((if k1 = (0, 0) then 0 else v2.normUb : ℕ) : ℝ) / (S : ℝ) * M0 := by
      split_ifs with hk0
      · subst hk0
        simp [hw0]
      · rw [norm_mul]
        exact mul_le_mul (CIval.norm_le_normUb hv) (hwB k1) (norm_nonneg _) (by positivity)
    rw [Nat.cast_add, add_div, add_mul]
    linarith

def evalOnFunc (L : List ((ℤ × ℤ) × CIval)) (f : ℤ × ℤ → CIval) : CIval :=
  L.foldl (fun acc kv => acc.add (CIval.mul kv.2 (f kv.1))) CIval.zero

lemma foldl_evalOnFunc_mem {E : List ((ℤ × ℤ) × ℂ)} {L : List ((ℤ × ℤ) × CIval)}
    (hM : Matches E L) {u : ℤ × ℤ → ℂ} {f : ℤ × ℤ → CIval} (hf : ∀ q, (f q).mem (u q))
    {acc : ℂ} {accI : CIval} (hacc : accI.mem acc) :
    (L.foldl (fun a kv => a.add (CIval.mul kv.2 (f kv.1))) accI).mem (acc + evalExact E u) := by
  induction hM generalizing acc accI with
  | nil =>
    simp only [List.foldl_nil, evalExact, List.map_nil, List.sum_nil, add_zero]
    exact hacc
  | @cons a b E' L' hab hrest ih =>
    rcases a with ⟨k1, v1⟩
    rcases b with ⟨k2, v2⟩
    rcases hab with ⟨hk, hv⟩
    dsimp only at hk hv
    subst hk
    simp only [List.foldl_cons]
    have hnext := CIval.add_mem hacc (CIval.mul_mem hv (hf k1))
    have hstep := ih hnext
    convert hstep using 1
    unfold evalExact
    simp only [List.map_cons, List.sum_cons]
    ring

lemma representsV1_evalOnFunc_mem {L : List ((ℤ × ℤ) × CIval)} {φ : (ℤ × ℤ → ℂ) → ℂ}
    (h : RepresentsV1 L φ) {u : ℤ × ℤ → ℂ} (hu : RotInv u)
    {f : ℤ × ℤ → CIval} (hf : ∀ q, (f q).mem (u q)) :
    (evalOnFunc L f).mem (φ u) := by
  rcases h with ⟨E, hM, hE⟩
  rw [hE u hu]
  unfold evalOnFunc
  have hres := foldl_evalOnFunc_mem hM hf CIval.zero_mem
  simpa using hres

/-! ### Section 5: Explicit 5-orbit approximate eigenvector e -/

def eIval (p : ℤ × ℤ) : CIval :=
  let q := canon p
  if q = (0, 0) then ⟨Ival.exact 10000, Ival.zero⟩
  else if q = (2, 0) then ⟨Ival.exact (-1625), Ival.zero⟩
  else if q = (2, 2) then ⟨Ival.exact 700, Ival.zero⟩
  else if q = (1, 3) then ⟨Ival.zero, Ival.exact 350⟩
  else if q = (3, 1) then ⟨Ival.zero, Ival.exact (-350)⟩
  else CIval.zero

noncomputable def eFun (p : ℤ × ℤ) : ℂ :=
  let q := canon p
  if q = (0, 0) then 1
  else if q = (2, 0) then (-1625 / 10000 : ℝ)
  else if q = (2, 2) then (700 / 10000 : ℝ)
  else if q = (1, 3) then ((350 / 10000 : ℝ) : ℂ) * Complex.I
  else if q = (3, 1) then ((-350 / 10000 : ℝ) : ℂ) * Complex.I
  else 0

lemma eIval_mem (p : ℤ × ℤ) : (eIval p).mem (eFun p) := by
  unfold eIval eFun
  dsimp only
  split_ifs
  · exact CIval.one_mem
  · exact ⟨by simpa [S] using Ival.exact_mem (-1625), Ival.zero_mem⟩
  · exact ⟨by simpa [S] using Ival.exact_mem 700, Ival.zero_mem⟩
  · constructor
    · simp [Ival.mem, Ival.zero]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      simpa [S] using Ival.exact_mem 350
  · constructor
    · simp [Ival.mem, Ival.zero]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      simpa [S] using Ival.exact_mem (-350)
  · exact CIval.zero_mem

lemma eFun_zero : eFun (0, 0) = 1 := by
  simp [eFun, canon]

lemma eFun_rotInv : RotInv eFun := by
  intro x y
  unfold eFun
  have h : canon (-y, x) = canon (x, y) := by
    unfold canon
    dsimp only
    split_ifs <;> first | rfl | (ext <;> omega)
  rw [h]

lemma eFun_evenSupp : EvenSupp eFun := by
  intro x y hodd
  unfold eFun
  dsimp only
  have hodd' : Odd ((canon (x, y)).1 + (canon (x, y)).2) := (canon_even_iff (x, y)).mpr hodd
  split_ifs with h1 h2 h3 h4 h5
  · rw [h1] at hodd'; simp at hodd'
  · rw [h2] at hodd'; rcases hodd' with ⟨k, hk⟩; omega
  · rw [h3] at hodd'; rcases hodd' with ⟨k, hk⟩; omega
  · rw [h4] at hodd'; rcases hodd' with ⟨k, hk⟩; omega
  · rw [h5] at hodd'; rcases hodd' with ⟨k, hk⟩; omega
  · rfl

lemma eFun_inV1 : InV1 eFun := ⟨eFun_rotInv, eFun_evenSupp⟩

lemma eFun_norm_le_nonzero (p : ℤ × ℤ) (hp : p ≠ (0, 0)) :
    ‖eFun p‖ ≤ 13 / 80 := by
  unfold eFun
  dsimp only
  have hne : canon p ≠ (0, 0) := canon_ne_zero p hp
  split_ifs with h1 h2 h3 h4 h5
  · exfalso; exact hne h1
  · rw [Complex.norm_real]; norm_num
  · rw [Complex.norm_real]; norm_num
  · rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one]; norm_num
  · rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one]; norm_num
  · simp; norm_num

lemma eFun_eq_zero_of_large (p : ℤ × ℤ) (hp : 36 ≤ p.1 ^ 2 + p.2 ^ 2) :
    eFun p = 0 := by
  unfold eFun
  dsimp only
  have hsq : 36 ≤ (canon p).1 ^ 2 + (canon p).2 ^ 2 := by rw [canon_sq_sum]; exact hp
  split_ifs with h1 h2 h3 h4 h5
  · rw [h1] at hsq; norm_num at hsq
  · rw [h2] at hsq; norm_num at hsq
  · rw [h3] at hsq; norm_num at hsq
  · rw [h4] at hsq; norm_num at hsq
  · rw [h5] at hsq; norm_num at hsq
  · rfl

/-! ### Section 6: Verified finite bounds via kernel decide -/

def targets : List (ℤ × ℤ) :=
  [(1, 1), (2, 0), (2, 2), (1, 3), (3, 1), (4, 0), (3, 3),
   (2, 4), (4, 2), (1, 5), (5, 1), (4, 4), (3, 5), (5, 3)]

def checkOrigin : Bool :=
  let C0 := coeffsM (0, 0)
  let lam := evalOnFunc C0 eIval
  let G := sumNormUbNonzero C0
  decide (17500 ≤ lam.re.lo ∧ G ≤ 60000)

def checkTargetWith (C0 : List ((ℤ × ℤ) × CIval)) (p : ℤ × ℤ) : Bool :=
  let Cp := coeffsM p
  let Plist := subScaledList Cp (eIval p) C0
  let rI := evalOnFunc Plist eIval
  let Pub := sumNormUbNonzero Plist
  decide (rI.normUb ≤ 100 ∧ Pub ≤ 4000)

def checkAllTargets : Bool :=
  let C0 := coeffsM (0, 0)
  targets.all (checkTargetWith C0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma checkOrigin_ok : checkOrigin = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
lemma checkAllTargets_ok : checkAllTargets = true := by decide

lemma lam_lower_bound : (7 / 4 : ℝ) ≤ ‖M eFun (0, 0)‖ := by
  have hok := checkOrigin_ok
  unfold checkOrigin at hok
  simp only [decide_eq_true_eq] at hok
  have hmem := representsV1_evalOnFunc_mem (representsV1_coeffsM (0, 0)) eFun_rotInv eIval_mem
  have hre : (17500 : ℝ) / (S : ℝ) ≤ (M eFun (0, 0)).re := by
    calc (17500 : ℝ) / (S : ℝ)
        ≤ ((evalOnFunc (coeffsM (0, 0)) eIval).re.lo : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hok.1) (le_of_lt S_pos_real)
      _ ≤ (M eFun (0, 0)).re := hmem.1.1
  have hle : (M eFun (0, 0)).re ≤ ‖M eFun (0, 0)‖ := by
    calc (M eFun (0, 0)).re ≤ |(M eFun (0, 0)).re| := le_abs_self _
      _ ≤ ‖M eFun (0, 0)‖ := Complex.abs_re_le_norm _
  have h175 : (7 / 4 : ℝ) = (17500 : ℝ) / (S : ℝ) := by unfold S; norm_num
  linarith

lemma gamma_upper_bound {w : ℤ × ℤ → ℂ} (hwV : RotInv w) (hw0 : w (0, 0) = 0)
    {M0 : ℝ} (hM0 : 0 ≤ M0) (hwB : ∀ q, ‖w q‖ ≤ M0) :
    ‖M w (0, 0)‖ ≤ 6 * M0 := by
  have hok := checkOrigin_ok
  unfold checkOrigin at hok
  simp only [decide_eq_true_eq] at hok
  have h := representsV1_norm_le_nonzero (representsV1_coeffsM (0, 0)) hwV hw0 hM0 hwB
  have hG : ((sumNormUbNonzero (coeffsM (0, 0)) : ℝ) / (S : ℝ)) ≤ 6 := by
    have h6 : (sumNormUbNonzero (coeffsM (0, 0)) : ℝ) ≤ 60000 := by exact_mod_cast hok.2
    unfold S
    linarith
  calc ‖M w (0, 0)‖ ≤ ((sumNormUbNonzero (coeffsM (0, 0)) : ℝ) / (S : ℝ)) * M0 := h
    _ ≤ 6 * M0 := mul_le_mul_of_nonneg_right hG hM0

lemma target_bounds {p : ℤ × ℤ} (hp : p ∈ targets)
    {w : ℤ × ℤ → ℂ} (hwV : RotInv w) (hw0 : w (0, 0) = 0)
    {M0 : ℝ} (hM0 : 0 ≤ M0) (hwB : ∀ q, ‖w q‖ ≤ M0) :
    ‖M eFun p - eFun p * M eFun (0, 0)‖ ≤ 1 / 100 ∧
    ‖M w p - eFun p * M w (0, 0)‖ ≤ (2 / 5 : ℝ) * M0 := by
  have hok : checkTargetWith (coeffsM (0, 0)) p = true :=
    (List.all_eq_true.mp checkAllTargets_ok) p hp
  unfold checkTargetWith at hok
  simp only [decide_eq_true_eq] at hok
  have hrep := representsV1_subScaled (representsV1_coeffsM p) (representsV1_coeffsM (0, 0)) (eIval_mem p)
  constructor
  · have hmem := representsV1_evalOnFunc_mem hrep eFun_rotInv eIval_mem
    have hn := CIval.norm_le_normUb hmem
    have h100 : ((evalOnFunc (subScaledList (coeffsM p) (eIval p) (coeffsM (0, 0))) eIval).normUb : ℝ) / (S : ℝ) ≤ 1 / 100 := by
      have hle : ((evalOnFunc (subScaledList (coeffsM p) (eIval p) (coeffsM (0, 0))) eIval).normUb : ℝ) ≤ 100 := by
        exact_mod_cast hok.1
      unfold S
      linarith
    exact le_trans hn h100
  · have hn := representsV1_norm_le_nonzero hrep hwV hw0 hM0 hwB
    have hP : ((sumNormUbNonzero (subScaledList (coeffsM p) (eIval p) (coeffsM (0, 0))) : ℝ) / (S : ℝ)) ≤ 2 / 5 := by
      have hle : (sumNormUbNonzero (subScaledList (coeffsM p) (eIval p) (coeffsM (0, 0))) : ℝ) ≤ 4000 := by
        exact_mod_cast hok.2
      unfold S
      linarith
    exact le_trans hn (mul_le_mul_of_nonneg_right hP hM0)

/-! ### Section 7: Tail bound for x^2 + y^2 ≥ 36 -/

lemma norm_B_le_at {u : ℤ × ℤ → ℂ} {p : ℤ × ℤ} {C : ℝ} (hC : 0 ≤ C)
    (h1 : ‖u (p.1 + 1, p.2)‖ ≤ C) (h2 : ‖u (p.1 - 1, p.2)‖ ≤ C)
    (h3 : ‖u (p.1, p.2 + 1)‖ ≤ C) (h4 : ‖u (p.1, p.2 - 1)‖ ≤ C) :
    ‖B u p‖ ≤ 4 * wFun p * C := by
  unfold B
  rw [reg_eq_wFun_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (wFun_pos p))]
  have hlap : ‖lap u p‖ ≤ 4 * C := by
    unfold lap
    calc ‖u (p.1 + 1, p.2) - u (p.1 - 1, p.2) +
          Complex.I * (u (p.1, p.2 + 1) - u (p.1, p.2 - 1))‖
        ≤ ‖u (p.1 + 1, p.2) - u (p.1 - 1, p.2)‖ +
          ‖Complex.I * (u (p.1, p.2 + 1) - u (p.1, p.2 - 1))‖ := norm_add_le _ _
      _ ≤ (‖u (p.1 + 1, p.2)‖ + ‖u (p.1 - 1, p.2)‖) +
          (‖u (p.1, p.2 + 1)‖ + ‖u (p.1, p.2 - 1)‖) := by
        rw [norm_mul, Complex.norm_I, one_mul]
        exact add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _ ≤ 4 * C := by linarith
  have hw := le_of_lt (wFun_pos p)
  nlinarith

lemma wFun_le_of_sq_ge {p : ℤ × ℤ} {r : ℝ} (hr : 0 ≤ r)
    (hsq : r ^ 2 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) :
    wFun p ≤ 1 / (r + 1) := by
  unfold wFun
  have hsqrt : r ≤ Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
    rw [← Real.sqrt_sq hr]
    exact Real.sqrt_le_sqrt hsq
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

lemma sq_ge_step {p q : ℤ × ℤ} {r : ℝ} (hr : 1 ≤ r)
    (hsq : r ^ 2 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)
    (hdist : |q.1 - p.1| + |q.2 - p.2| = 1) :
    (r - 1) ^ 2 ≤ (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 := by
  have h1 : q = (p.1 + 1, p.2) ∨ q = (p.1 - 1, p.2) ∨ q = (p.1, p.2 + 1) ∨ q = (p.1, p.2 - 1) := by
    rcases p with ⟨px, py⟩
    rcases q with ⟨qx, qy⟩
    dsimp only at hdist
    rcases abs_cases (qx - px) with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
    rcases abs_cases (qy - py) with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
    · rw [hx1, hy1] at hdist
      have : (qx = px + 1 ∧ qy = py) ∨ (qx = px ∧ qy = py + 1) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; rfl
      · right; right; left; rfl
    · rw [hx1, hy1] at hdist
      have : (qx = px + 1 ∧ qy = py) ∨ (qx = px ∧ qy = py - 1) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; rfl
      · right; right; right; rfl
    · rw [hx1, hy1] at hdist
      have : (qx = px - 1 ∧ qy = py) ∨ (qx = px ∧ qy = py + 1) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · right; left; rfl
      · right; right; left; rfl
    · rw [hx1, hy1] at hdist
      have : (qx = px - 1 ∧ qy = py) ∨ (qx = px ∧ qy = py - 1) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · right; left; rfl
      · right; right; right; rfl
  have hpx : |(p.1 : ℝ)| ≤ Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hpy : |(p.2 : ℝ)| ≤ Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hrt : r ≤ Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
    calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
  have hsq_rt : (Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) ^ 2 = (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hstep : (r - 1) ^ 2 ≤ (Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) - 1) ^ 2 := by nlinarith
  rcases h1 with rfl | rfl | rfl | rfl <;> push_cast <;>
    nlinarith [abs_le.mp hpx, abs_le.mp hpy]

lemma abs_add_one_sub (a b : ℤ) : |a + 1 - b| ≤ |a - b| + 1 := by
  have h : a + 1 - b = (a - b) + 1 := by ring
  rw [h]
  simpa using abs_add_le (a - b) 1

lemma abs_sub_one_sub (a b : ℤ) : |a - 1 - b| ≤ |a - b| + 1 := by
  have h : a - 1 - b = (a - b) + (-1) := by ring
  rw [h]
  simpa using abs_add_le (a - b) (-1)

lemma norm_M_le_tail {u : ℤ × ℤ → ℂ} {p : ℤ × ℤ} {M0 : ℝ} (hM0 : 0 ≤ M0)
    (hp : 36 ≤ p.1 ^ 2 + p.2 ^ 2)
    (hu : ∀ q : ℤ × ℤ, |q.1 - p.1| + |q.2 - p.2| ≤ 4 → ‖u q‖ ≤ M0) :
    ‖M u p‖ ≤ (32 / 105 : ℝ) * M0 := by
  have hp_r : (6 : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
    have : (36 : ℝ) ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by exact_mod_cast hp
    linarith
  have hB1 : ∀ q, |q.1 - p.1| + |q.2 - p.2| ≤ 3 → (3 : ℝ) ^ 2 ≤ (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 →
      ‖B u q‖ ≤ M0 := by
    intro q hq hqsq
    have hw : wFun q ≤ 1 / (3 + 1) := wFun_le_of_sq_ge (by norm_num) hqsq
    have hb := norm_B_le_at (u := u) (p := q) hM0
      (hu (q.1 + 1, q.2) (by dsimp only; linarith [abs_add_one_sub q.1 p.1]))
      (hu (q.1 - 1, q.2) (by dsimp only; linarith [abs_sub_one_sub q.1 p.1]))
      (hu (q.1, q.2 + 1) (by dsimp only; linarith [abs_add_one_sub q.2 p.2]))
      (hu (q.1, q.2 - 1) (by dsimp only; linarith [abs_sub_one_sub q.2 p.2]))
    nlinarith
  have hB2 : ∀ q, |q.1 - p.1| + |q.2 - p.2| ≤ 2 → (4 : ℝ) ^ 2 ≤ (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 →
      ‖B (B u) q‖ ≤ (4 / 5 : ℝ) * M0 := by
    intro q hq hqsq
    have hw : wFun q ≤ 1 / (4 + 1) := wFun_le_of_sq_ge (by norm_num) hqsq
    have hb := norm_B_le_at (u := B u) (p := q) hM0
      (hB1 (q.1 + 1, q.2) (by dsimp only; linarith [abs_add_one_sub q.1 p.1])
        (by have := sq_ge_step (r := 4) (by norm_num) hqsq (q := (q.1 + 1, q.2)) (by simp); push_cast at this ⊢; linarith))
      (hB1 (q.1 - 1, q.2) (by dsimp only; linarith [abs_sub_one_sub q.1 p.1])
        (by have := sq_ge_step (r := 4) (by norm_num) hqsq (q := (q.1 - 1, q.2)) (by simp); push_cast at this ⊢; linarith))
      (hB1 (q.1, q.2 + 1) (by dsimp only; linarith [abs_add_one_sub q.2 p.2])
        (by have := sq_ge_step (r := 4) (by norm_num) hqsq (q := (q.1, q.2 + 1)) (by simp); push_cast at this ⊢; linarith))
      (hB1 (q.1, q.2 - 1) (by dsimp only; linarith [abs_sub_one_sub q.2 p.2])
        (by have := sq_ge_step (r := 4) (by norm_num) hqsq (q := (q.1, q.2 - 1)) (by simp); push_cast at this ⊢; linarith))
    nlinarith
  have hB3 : ∀ q, |q.1 - p.1| + |q.2 - p.2| ≤ 1 → (5 : ℝ) ^ 2 ≤ (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 →
      ‖B (B (B u)) q‖ ≤ (8 / 15 : ℝ) * M0 := by
    intro q hq hqsq
    have hw : wFun q ≤ 1 / (5 + 1) := wFun_le_of_sq_ge (by norm_num) hqsq
    have hb := norm_B_le_at (u := B (B u)) (p := q) (by positivity : 0 ≤ (4 / 5 : ℝ) * M0)
      (hB2 (q.1 + 1, q.2) (by dsimp only; linarith [abs_add_one_sub q.1 p.1])
        (by have := sq_ge_step (r := 5) (by norm_num) hqsq (q := (q.1 + 1, q.2)) (by simp); push_cast at this ⊢; linarith))
      (hB2 (q.1 - 1, q.2) (by dsimp only; linarith [abs_sub_one_sub q.1 p.1])
        (by have := sq_ge_step (r := 5) (by norm_num) hqsq (q := (q.1 - 1, q.2)) (by simp); push_cast at this ⊢; linarith))
      (hB2 (q.1, q.2 + 1) (by dsimp only; linarith [abs_add_one_sub q.2 p.2])
        (by have := sq_ge_step (r := 5) (by norm_num) hqsq (q := (q.1, q.2 + 1)) (by simp); push_cast at this ⊢; linarith))
      (hB2 (q.1, q.2 - 1) (by dsimp only; linarith [abs_sub_one_sub q.2 p.2])
        (by have := sq_ge_step (r := 5) (by norm_num) hqsq (q := (q.1, q.2 - 1)) (by simp); push_cast at this ⊢; linarith))
    nlinarith
  unfold M
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, norm_neg]
  have hw : wFun p ≤ 1 / (6 + 1) := wFun_le_of_sq_ge (by norm_num) hp_r
  have hb := norm_B_le_at (u := B (B (B u))) (p := p) (by positivity : 0 ≤ (8 / 15 : ℝ) * M0)
    (hB3 (p.1 + 1, p.2) (by simp)
      (by have := sq_ge_step (r := 6) (by norm_num) hp_r (q := (p.1 + 1, p.2)) (by simp); push_cast at this ⊢; linarith))
    (hB3 (p.1 - 1, p.2) (by simp)
      (by have := sq_ge_step (r := 6) (by norm_num) hp_r (q := (p.1 - 1, p.2)) (by simp); push_cast at this ⊢; linarith))
    (hB3 (p.1, p.2 + 1) (by simp)
      (by have := sq_ge_step (r := 6) (by norm_num) hp_r (q := (p.1, p.2 + 1)) (by simp); push_cast at this ⊢; linarith))
    (hB3 (p.1, p.2 - 1) (by simp)
      (by have := sq_ge_step (r := 6) (by norm_num) hp_r (q := (p.1, p.2 - 1)) (by simp); push_cast at this ⊢; linarith))
  nlinarith

lemma mem_targets_of_small {q : ℤ × ℤ} (hq1 : 0 < q.1) (hq2 : 0 ≤ q.2)
    (hsq : q.1 ^ 2 + q.2 ^ 2 < 36) (heven : ¬ Odd (q.1 + q.2)) :
    q ∈ targets := by
  rcases q with ⟨x, y⟩
  dsimp only at hq1 hq2 hsq heven
  have hx : x ≤ 5 := by nlinarith
  have hy : y ≤ 5 := by nlinarith
  interval_cases x <;> interval_cases y <;> simp_all [targets] <;>
    (rcases heven with ⟨k, hk⟩; omega)

/-! ### Section 8: Cone invariance and final theorem -/

def InCone (u : ℤ × ℤ → ℂ) : Prop :=
  InV1 u ∧ ∀ p : ℤ × ℤ, ‖u p - u (0, 0) * eFun p‖ ≤ (1 / 6 : ℝ) * ‖u (0, 0)‖

lemma delta0_inCone : InCone delta0 := by
  refine ⟨delta0_inV1, ?_⟩
  intro p
  by_cases hp : p = (0, 0)
  · subst hp
    simp [delta0, eFun_zero]
  · simp only [delta0, if_neg hp, if_true, one_mul, zero_sub, norm_neg, norm_one, mul_one]
    exact le_trans (eFun_norm_le_nonzero p hp) (by norm_num)

lemma cone_step {u : ℤ × ℤ → ℂ} (hu : InCone u) :
    InCone (M u) ∧ (3 / 4 : ℝ) * ‖u (0, 0)‖ ≤ ‖M u (0, 0)‖ := by
  rcases hu with ⟨huV, huC⟩
  set α := u (0, 0)
  let w : ℤ × ℤ → ℂ := fun q => u q - α * eFun q
  have hwV : RotInv w := by
    intro x y
    simp only [w, huV.1 x y, eFun_rotInv x y]
  have hw0 : w (0, 0) = 0 := by
    simp [w, α, eFun_zero]
  have hwB : ∀ q, ‖w q‖ ≤ (1 / 6 : ℝ) * ‖α‖ := huC
  have hu_decomp : u = fun q => α * eFun q + w q := by
    funext q; simp [w]
  have hMu : M u = fun q => α * M eFun q + M w q := by
    conv_lhs => rw [hu_decomp]
    rw [M_add, M_smul]
  have hM0_nn : 0 ≤ (1 / 6 : ℝ) * ‖α‖ := by positivity
  have hgamma : ‖M w (0, 0)‖ ≤ 6 * ((1 / 6 : ℝ) * ‖α‖) :=
    gamma_upper_bound hwV hw0 hM0_nn hwB
  have hlam : (7 / 4 : ℝ) ≤ ‖M eFun (0, 0)‖ := lam_lower_bound
  have hα' : (3 / 4 : ℝ) * ‖α‖ ≤ ‖M u (0, 0)‖ := by
    have hval : M u (0, 0) = α * M eFun (0, 0) + M w (0, 0) := congrFun hMu (0, 0)
    rw [hval]
    have htri : ‖α * M eFun (0, 0)‖ - ‖M w (0, 0)‖ ≤ ‖α * M eFun (0, 0) + M w (0, 0)‖ := by
      have := norm_sub_le (α * M eFun (0, 0) + M w (0, 0)) (M w (0, 0))
      simp only [add_sub_cancel_right] at this
      linarith
    rw [norm_mul] at htri
    nlinarith [norm_nonneg α]
  refine ⟨⟨M_inV1 huV, ?_⟩, hα'⟩
  intro p
  by_cases hp0 : p = (0, 0)
  · subst hp0
    simp [eFun_zero]
  · set q := canon p
    have hq_eq : M u p - M u (0, 0) * eFun p = M u q - M u (0, 0) * eFun q := by
      rw [(M_rotInv huV.1).apply_canon p, eFun_rotInv.apply_canon p]
    rw [hq_eq]
    by_cases hodd : Odd (q.1 + q.2)
    · rw [M_evenSupp huV.2 q.1 q.2 hodd, eFun_evenSupp q.1 q.2 hodd]
      simp
    · have hdecomp_q : M u q - M u (0, 0) * eFun q =
          α * (M eFun q - eFun q * M eFun (0, 0)) + (M w q - eFun q * M w (0, 0)) := by
        have h1 : M u q = α * M eFun q + M w q := congrFun hMu q
        have h2 : M u (0, 0) = α * M eFun (0, 0) + M w (0, 0) := congrFun hMu (0, 0)
        rw [h1, h2]
        ring
      rw [hdecomp_q]
      have htri : ‖α * (M eFun q - eFun q * M eFun (0, 0)) + (M w q - eFun q * M w (0, 0))‖ ≤
          ‖α‖ * ‖M eFun q - eFun q * M eFun (0, 0)‖ + ‖M w q - eFun q * M w (0, 0)‖ := by
        calc _ ≤ ‖α * (M eFun q - eFun q * M eFun (0, 0))‖ + ‖M w q - eFun q * M w (0, 0)‖ :=
              norm_add_le _ _
          _ = ‖α‖ * ‖M eFun q - eFun q * M eFun (0, 0)‖ + ‖M w q - eFun q * M w (0, 0)‖ := by
              rw [norm_mul]
      by_cases hlarge : 36 ≤ q.1 ^ 2 + q.2 ^ 2
      · have heq0 : eFun q = 0 := eFun_eq_zero_of_large q hlarge
        rw [heq0, zero_mul, sub_zero, zero_mul, sub_zero] at htri ⊢
        have hMe_tail : ‖M eFun q‖ ≤ (32 / 105 : ℝ) * (13 / 80 : ℝ) := by
          refine norm_M_le_tail (by norm_num) hlarge ?_
          intro z hz
          have hzne : z ≠ (0, 0) := by
            intro h0
            rw [h0] at hz
            simp only [zero_sub, abs_neg] at hz
            have hq1 : |q.1| ≤ 4 := by linarith [abs_nonneg q.2]
            have hq2 : |q.2| ≤ 4 := by linarith [abs_nonneg q.1]
            nlinarith [abs_nonneg q.1, abs_nonneg q.2, sq_abs q.1, sq_abs q.2]
          exact eFun_norm_le_nonzero z hzne
        have hMw_tail : ‖M w q‖ ≤ (32 / 105 : ℝ) * ((1 / 6 : ℝ) * ‖α‖) :=
          norm_M_le_tail hM0_nn hlarge (fun z _ => hwB z)
        nlinarith [norm_nonneg α]
      · push_neg at hlarge
        have hspec := canon_spec p hp0
        have hmem : q ∈ targets := mem_targets_of_small hspec.1 hspec.2 hlarge hodd
        have ⟨hrb, hPb⟩ := target_bounds hmem hwV hw0 hM0_nn hwB
        nlinarith [norm_nonneg α]

lemma iter_M_lower (m : ℕ) :
    InCone (M^[m] delta0) ∧ (3 / 4 : ℝ) ^ m ≤ ‖M^[m] delta0 (0, 0)‖ := by
  induction m with
  | zero =>
    refine ⟨delta0_inCone, ?_⟩
    simp [delta0]
  | succ m ih =>
    rcases ih with ⟨hC, hN⟩
    have ⟨hC', hN'⟩ := cone_step hC
    rw [Function.iterate_succ_apply']
    refine ⟨hC', ?_⟩
    rw [pow_succ]
    nlinarith

lemma beta_even_lower (m : ℕ) : (3 / 4 : ℝ) ^ m ≤ beta (2 * m) := by
  change (3 / 4 : ℝ) ^ m ≤ l2norm (step^[2 * m] delta0)
  have h1 : ‖(step^[2 * m] delta0) (0, 0)‖ ≤ l2norm (step^[2 * m] delta0) :=
    norm_zero_le_l2norm (step_iter_finSupp (2 * m))
  have h2 : ‖(step^[2 * m] delta0) (0, 0)‖ = ‖M^[m] delta0 (0, 0)‖ := by
    rw [step_iter_two_mul]
    simp [norm_mul]
  linarith [(iter_M_lower m).2]

lemma beta_odd_lower (m : ℕ) : (3 / 64 : ℝ) * (3 / 4 : ℝ) ^ m ≤ beta (2 * m + 1) := by
  have h1 : (3 / 4 : ℝ) ^ (m + 1) ≤ beta (2 * (m + 1)) := beta_even_lower (m + 1)
  have h2 : beta (2 * (m + 1)) ≤ 16 * beta (2 * m + 1) := by
    unfold beta
    have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [heq, Function.iterate_succ_apply']
    exact l2norm_step_le (step_iter_finSupp (2 * m + 1))
  rw [pow_succ] at h1
  linarith

end OMA.P_mo_374425

open OMA.P_mo_374425 in
theorem OMA.solution : type_of% @OMA.S_mo_374425.main := by
  refine ⟨3 / 64, by norm_num, ?_⟩
  intro k
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hpow : (3 / 64 : ℝ) ^ (2 * m) ≤ (3 / 4 : ℝ) ^ m := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
    exact le_trans hpow (beta_even_lower m)
  · have hpow : (3 / 64 : ℝ) ^ (2 * m + 1) ≤ (3 / 64 : ℝ) * (3 / 4 : ℝ) ^ m := by
      rw [pow_succ, pow_mul, mul_comm]
      have hle : ((3 / 64 : ℝ) ^ 2) ^ m ≤ (3 / 4 : ℝ) ^ m :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) m
      nlinarith
    exact le_trans hpow (beta_odd_lower m)
