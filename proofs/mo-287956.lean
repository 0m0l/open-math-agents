import OMAStatements.S_mo_287956

namespace OMA.P_mo_287956

open Matrix Filter Topology OMA.S_mo_287956

private lemma fixed_discriminant {q z : ℝ} (hz : z = q + z ^ 2) : 4 * q ≤ 1 := by
  nlinarith [sq_nonneg (2 * z - 1)]

private lemma root_facts {q : ℝ} (hq : 4 * q ≤ 1) :
    low q = q + (low q) ^ 2 ∧ high q = q + (high q) ^ 2 ∧
      low q ≤ high q ∧ 0 < high q := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 - 4 * q by linarith)
  have hn := Real.sqrt_nonneg (1 - 4 * q)
  unfold low high
  exact ⟨by nlinarith, by nlinarith, by linarith, by linarith⟩

private lemma root_factor {q : ℝ} (hq : 4 * q ≤ 1) (z : ℝ) :
    (z - low q) * (z - high q) = q + z ^ 2 - z := by
  have hl := (root_facts hq).1
  have hsum : low q + high q = 1 := by
    unfold low high
    ring
  have hprod : low q * high q = q := by nlinarith [congrArg (fun t => low q * t) hsum]
  calc
    _ = z ^ 2 - z * (low q + high q) + low q * high q := by ring
    _ = _ := by
      rw [hsum, hprod]
      ring

private lemma fixed_iff {q z : ℝ} (hq : 4 * q ≤ 1) :
    z = q + z ^ 2 ↔ z = low q ∨ z = high q := by
  rw [eq_comm (a := z), ← sub_eq_zero, ← root_factor hq, mul_eq_zero]
  simp only [sub_eq_zero]

private lemma advance_le {q u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    q + u ^ 2 ≤ q + v ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ v + u by linarith)]

private lemma advance_lt {q u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    q + u ^ 2 < q + v ^ 2 := by
  nlinarith [mul_pos (sub_pos.mpr huv) (show 0 < v + u by linarith)]

private lemma tail_trajectory (q x : ℝ) (k : ℕ) :
    trajectory q x (k + 1) = trajectory q (q + x ^ 2) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change q + trajectory q x (k + 1) ^ 2 = q + trajectory q (q + x ^ 2) k ^ 2
    rw [ih]

private lemma tail_tendsto {α : Type*} [TopologicalSpace α] {u : ℕ → α} {z : α} :
    Tendsto (fun k => u (k + 1)) atTop (𝓝 z) ↔ Tendsto u atTop (𝓝 z) :=
  tendsto_add_atTop_iff_nat 1

private lemma trajectory_fixed {q x z : ℝ} (hz : Tendsto (trajectory q x) atTop (𝓝 z)) :
    z = q + z ^ 2 :=
  tendsto_nhds_unique (tail_tendsto.mpr hz) ((hz.pow 2).const_add q)

private lemma trajectory_nonneg {q y : ℝ} (hq : 0 ≤ q) (hy : 0 ≤ y) (k : ℕ) :
    0 ≤ trajectory q y k := by
  cases k with
  | zero => exact hy
  | succ k => exact add_nonneg hq (sq_nonneg _)

private lemma trajectory_monotone {q y : ℝ} (hq : 0 ≤ q) (hy : 0 ≤ y)
    (h : y ≤ q + y ^ 2) : Monotone (trajectory q y) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero => exact h
  | succ k ih => exact advance_le (trajectory_nonneg hq hy k) ih

private lemma trajectory_antitone {q y : ℝ} (hq : 0 ≤ q) (hy : 0 ≤ y)
    (h : q + y ^ 2 ≤ y) : Antitone (trajectory q y) := by
  apply antitone_nat_of_succ_le
  intro k
  induction k with
  | zero => exact h
  | succ k ih => exact advance_le (trajectory_nonneg hq hy (k + 1)) ih

private lemma trajectory_abs_bound {q x r : ℝ} (hq : 0 ≤ q) (hx : |x| ≤ r)
    (hr : q + r ^ 2 ≤ r) (k : ℕ) : |trajectory q x k| ≤ r := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [trajectory, abs_of_nonneg (add_nonneg hq (sq_nonneg _)), ← sq_abs (trajectory q x k)]
    exact (advance_le (abs_nonneg _) ih).trans hr

private lemma bounded_trajectory_limit {q y r : ℝ} (hq : 0 ≤ q) (hy : 0 ≤ y)
    (hb : ∀ k, trajectory q y k ≤ r) :
    ∃ z, z ≤ r ∧ Tendsto (trajectory q y) atTop (𝓝 z) := by
  have h : ∃ z, Tendsto (trajectory q y) atTop (𝓝 z) := by
    rcases le_total y (q + y ^ 2) with hincr | hdecr
    · exact ⟨_, tendsto_atTop_ciSup (trajectory_monotone hq hy hincr)
          ⟨r, by rintro _ ⟨k, rfl⟩; exact hb k⟩⟩
    · exact ⟨_, tendsto_atTop_ciInf (trajectory_antitone hq hy hdecr)
          ⟨0, by rintro _ ⟨k, rfl⟩; exact trajectory_nonneg hq hy k⟩⟩
  obtain ⟨z, hz⟩ := h
  exact ⟨z, le_of_tendsto' hz hb, hz⟩

private lemma trajectory_inside {q x : ℝ} (hq : 0 ≤ q) (hd : 4 * q ≤ 1)
    (hx : |x| < high q) : Tendsto (trajectory q x) atTop (𝓝 (low q)) := by
  obtain ⟨_, hh, hlh, _⟩ := root_facts hd
  let y := q + x ^ 2
  have hy : 0 ≤ y := add_nonneg hq (sq_nonneg _)
  have hyh : y < high q := by
    rw [hh]
    simpa only [y, sq_abs] using advance_lt (q := q) (abs_nonneg x) hx
  let r := max y (low q)
  have hr : r ≤ high q := max_le hyh.le hlh
  have hrs : q + r ^ 2 ≤ r := by
    rw [← sub_nonpos, ← root_factor hd]
    exact mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (le_max_right y (low q))) (sub_nonpos.mpr hr)
  obtain ⟨z, hzr, hz⟩ := bounded_trajectory_limit hq hy (r := r)
    (fun k => (le_abs_self _).trans
      (trajectory_abs_bound hq (by rw [abs_of_nonneg hy]; exact le_max_left _ _) hrs k))
  have hz' : Tendsto (trajectory q x) atTop (𝓝 z) :=
    tail_tendsto.mp (by simpa only [tail_trajectory] using hz)
  rcases (fixed_iff hd).mp (trajectory_fixed hz') with he | he
  · simpa only [he] using hz'
  · have hle : high q ≤ low q := by
      rcases le_max_iff.mp (he ▸ hzr) with hy' | hl'
      · exact (hyh.not_ge hy').elim
      · exact hl'
    simpa only [he, le_antisymm hle hlh] using hz'

private lemma trajectory_boundary {q x : ℝ} (hd : 4 * q ≤ 1)
    (hx : |x| = high q) (k : ℕ) : trajectory q x (k + 1) = high q := by
  have hh := (root_facts hd).2.1
  induction k with
  | zero =>
    change q + x ^ 2 = high q
    rw [← sq_abs x, hx, ← hh]
  | succ k ih => rw [trajectory, ih, ← hh]

private lemma trajectory_basin {q x z : ℝ} (hq : 0 ≤ q) (hz : Tendsto (trajectory q x) atTop (𝓝 z)) :
    4 * q ≤ 1 ∧ |x| ≤ high q := by
  have hf := trajectory_fixed hz
  have hd := fixed_discriminant hf
  obtain ⟨_, hh, hlh, hp⟩ := root_facts hd
  refine ⟨hd, ?_⟩
  by_contra! hx
  let y := q + x ^ 2
  have hy : high q < y := by
    rw [hh]
    simpa only [y, sq_abs] using advance_lt (q := q) hp.le hx
  have hzle : z ≤ high q := ((fixed_iff hd).mp hf).elim
    (fun h => h ▸ hlh) (fun h => h.le)
  have hyy : y ≤ q + y ^ 2 := by
    rw [← sub_nonneg, ← root_factor hd]
    exact mul_nonneg (sub_nonneg.mpr (hlh.trans hy.le)) (sub_nonneg.mpr hy.le)
  have hm := trajectory_monotone hq (hp.le.trans hy.le) hyy
  have ht : Tendsto (trajectory q y) atTop (𝓝 z) := by
    simpa only [tail_trajectory] using tail_tendsto.mpr hz
  have hyz : y ≤ z := ge_of_tendsto' ht (fun k => hm (Nat.zero_le k))
  exact hy.not_ge (hyz.trans hzle)

private lemma trajectory_supercritical {q : ℝ} (hd : 1 < 4 * q) :
    Tendsto (trajectory q 0) atTop atTop := by
  have hq : 0 ≤ q := by linarith
  rcases tendsto_atTop_of_monotone (trajectory_monotone hq le_rfl (by simpa using hq)) with h | ⟨z, h⟩
  · exact h
  · exact (hd.not_ge (trajectory_basin hq h).1).elim

variable {n : ℕ}

private lemma outer_symm (v : Vec n) : (outer v).IsSymm := by
  unfold outer Matrix.IsSymm
  rw [transpose_vecMulVec]

private lemma outer_mul_vec (v s : Vec n) :
    outer v *ᵥ s = (v ⬝ᵥ s) • v := by
  rw [outer, vecMulVec_mulVec, op_smul_eq_smul]

private lemma outer_scale (c : ℝ) (v : Vec n) :
    outer (c • v) = c ^ 2 • outer v := by
  ext i j
  change (c * v i) * (c * v j) = c ^ 2 * (v i * v j)
  ring

private lemma step_outer (a s : Vec n) {C : Mat n} (hC : C.IsSymm) :
    step a s C = -outer a - outer (C *ᵥ s) := by
  unfold step outer
  have hv : s ᵥ* C = C *ᵥ s := by rw [← mulVec_transpose, hC.eq]
  rw [mul_vecMulVec, vecMulVec_mul, hv]

private lemma step_mul_vec (a s : Vec n) {C : Mat n} (hC : C.IsSymm) :
    step a s C *ᵥ s = (-(a ⬝ᵥ s)) • a + state s C • (C *ᵥ s) := by
  rw [step_outer a s hC, sub_mulVec, neg_mulVec, outer_mul_vec, outer_mul_vec, state,
    neg_smul, neg_smul, sub_eq_add_neg]

private lemma step_state (a s : Vec n) {C : Mat n} (hC : C.IsSymm) :
    state s (step a s C) = (a ⬝ᵥ s) ^ 2 + (state s C) ^ 2 := by
  rw [state, step_mul_vec a s hC, add_dotProduct, smul_dotProduct, smul_dotProduct, state]
  simp only [smul_eq_mul]
  ring

private lemma solvent_iff_fixed (a s : Vec n) (C : Mat n) :
    Solvent a s C ↔ C.IsSymm ∧ step a s C = C := by
  unfold Solvent step
  constructor
  · rintro ⟨hs, he⟩
    refine ⟨hs, ?_⟩
    calc
      _ = C - (C * outer s * C + C + outer a) := by abel
      _ = C := by rw [he, sub_zero]
  · rintro ⟨hs, he⟩
    refine ⟨hs, ?_⟩
    calc
      _ = C - (-outer a - C * outer s * C) := by abel
      _ = 0 := by rw [he, sub_self]

private lemma psd_solvent (a s : Vec n) (C : Mat n) :
    (Solvent a s C ∧ C.PosSemidef) ↔ a = 0 ∧ C = 0 := by
  constructor
  · rintro ⟨h, hp⟩
    obtain ⟨hs, he⟩ := (solvent_iff_fixed a s C).mp h
    rw [step_outer a s hs] at he
    have hz (i : Fin n) : a i = 0 ∧ (C *ᵥ s) i = 0 := by
      have hd := hp.diag_nonneg (i := i)
      have hi := congrArg (fun M : Mat n => M i i) he
      change -(a i * a i) - (C *ᵥ s) i * (C *ᵥ s) i = C i i at hi
      have hsum : (a i) ^ 2 + ((C *ᵥ s) i) ^ 2 ≤ 0 := by linarith
      exact ⟨by nlinarith [sq_nonneg ((C *ᵥ s) i)], by nlinarith [sq_nonneg (a i)]⟩
    have ha : a = 0 := funext fun i => (hz i).1
    have hv : C *ᵥ s = 0 := funext fun i => (hz i).2
    exact ⟨ha, by simpa [ha, hv, outer] using he.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by simp [Solvent, outer, Matrix.IsSymm], Matrix.PosSemidef.zero⟩

private lemma outer_ray_update (a : Vec n) {b : ℝ} (hb : b ≠ 0) (z : ℝ) :
    -outer a - outer ((-(z / b)) • a) = (-((b ^ 2 + z ^ 2) / b ^ 2)) • outer a := by
  rw [outer_scale]
  ext i j
  change -(a i * a j) - (-(z / b)) ^ 2 * (a i * a j) =
    -((b ^ 2 + z ^ 2) / b ^ 2) * (a i * a j)
  field_simp
  ring

private lemma step_ray (a s : Vec n) (b : ℝ) (hb : b = a ⬝ᵥ s) (h : b ≠ 0) (z : ℝ) :
    step a s ((-(z / b ^ 2)) • outer a) = (-((b ^ 2 + z ^ 2) / b ^ 2)) • outer a := by
  rw [step_outer a s ((outer_symm a).smul _), smul_mulVec, outer_mul_vec, ← hb, smul_smul]
  have hc : -(z / b ^ 2) * b = -(z / b) := by
    field_simp
  rw [hc, outer_ray_update a h]

private lemma nonorthogonal_solvent (a s : Vec n) (C : Mat n)
    (b : ℝ) (hb : b = a ⬝ᵥ s) (hn : b ≠ 0) :
    Solvent a s C ↔ 4 * b ^ 2 ≤ 1 ∧
      (C = (-(low (b ^ 2) / b ^ 2)) • outer a ∨ C = (-(high (b ^ 2) / b ^ 2)) • outer a) := by
  rw [solvent_iff_fixed]
  constructor
  · rintro ⟨hs, he⟩
    let x := state s C
    have hx : x = b ^ 2 + x ^ 2 := by
      simpa only [he, ← hb] using step_state a s hs
    have hd := fixed_discriminant hx
    have hmul := step_mul_vec a s hs
    rw [he, ← hb] at hmul
    have hden : 1 - x ≠ 0 := by
      intro h
      have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hn
      nlinarith
    have hv : C *ᵥ s = (-(x / b)) • a := by
      funext i
      have hi := congrFun hmul i
      change (C *ᵥ s) i = -b * a i + x * (C *ᵥ s) i at hi
      change (C *ᵥ s) i = -(x / b) * a i
      have hxb : x * (1 - x) = b ^ 2 := by linarith
      have hp : (b * (C *ᵥ s) i + x * a i) * (1 - x) = 0 := by
        linear_combination b * hi + a i * hxb
      have hz := (mul_eq_zero.mp hp).resolve_right hden
      field_simp
      linarith
    have hC : C = (-(x / b ^ 2)) • outer a := by
      rw [step_outer a s hs, hv, outer_ray_update a hn, ← hx] at he
      exact he.symm
    refine ⟨hd, ?_⟩
    rcases (fixed_iff hd).mp hx with h | h <;> rw [h] at hC
    · exact Or.inl hC
    · exact Or.inr hC
  · rintro ⟨hd, h⟩
    obtain ⟨z, hz, rfl⟩ : ∃ z, z = b ^ 2 + z ^ 2 ∧ C = (-(z / b ^ 2)) • outer a := by
      obtain ⟨hl, hh, _, _⟩ := root_facts hd
      exact h.elim (fun h => ⟨_, hl, h⟩) (fun h => ⟨_, hh, h⟩)
    exact ⟨(outer_symm a).smul _, by rw [step_ray a s b hb hn, ← hz]⟩

private lemma orthogonal_solvent (a s : Vec n) (C : Mat n) (hb : a ⬝ᵥ s = 0) :
    Solvent a s C ↔ C = -outer a ∨ ∃ v : Vec n, v ⬝ᵥ s = -1 ∧ C = -outer a - outer v := by
  rw [solvent_iff_fixed]
  constructor
  · rintro ⟨hs, he⟩
    have hc := (step_outer a s hs).symm.trans he
    by_cases hv : C *ᵥ s = 0
    · exact Or.inl (by simpa [hv, outer] using hc.symm)
    · have hmul := step_mul_vec a s hs
      rw [he, hb, neg_zero, zero_smul, zero_add] at hmul
      obtain ⟨i, hi⟩ : ∃ i, (C *ᵥ s) i ≠ 0 := by
        by_contra! h
        exact hv (funext h)
      have hi' := congrFun hmul i
      change (C *ᵥ s) i = state s C * (C *ᵥ s) i at hi'
      have hx : state s C = 1 := by
        have hprod : (state s C - 1) * (C *ᵥ s) i = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hi)
      exact Or.inr ⟨C *ᵥ s, by simpa only [state, neg_eq_iff_eq_neg] using hx, hc.symm⟩
  · rintro (rfl | ⟨v, hv, rfl⟩)
    · refine ⟨(outer_symm a).neg, ?_⟩
      rw [step_outer a s (outer_symm a).neg, neg_mulVec, outer_mul_vec, hb]
      simp [outer]
    · have hs := (outer_symm a).neg.sub (outer_symm v)
      refine ⟨hs, ?_⟩
      rw [step_outer a s hs]
      simp only [sub_mulVec, neg_mulVec, outer_mul_vec, hb, hv, zero_smul, neg_zero,
        neg_smul, one_smul, sub_neg_eq_add, zero_add]

private lemma orbit_symm (a s : Vec n) {C : Mat n} (hs : C.IsSymm) (k : ℕ) :
    (orbit a s C k).IsSymm := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [orbit, step_outer a s ih]
    exact (outer_symm a).neg.sub (outer_symm _)

private lemma orbit_state (a s : Vec n) {C : Mat n} (hs : C.IsSymm) (k : ℕ) :
    state s (orbit a s C k) = trajectory ((a ⬝ᵥ s) ^ 2) (state s C) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [orbit, step_state a s (orbit_symm a s hs k), trajectory, ih]

private lemma orbit_basin_necessary (a s : Vec n) {C B : Mat n} (hs : C.IsSymm)
    (h : Tendsto (orbit a s C) atTop (𝓝 B)) :
    4 * (a ⬝ᵥ s) ^ 2 ≤ 1 ∧ |state s C| ≤ high ((a ⬝ᵥ s) ^ 2) := by
  have hc : Continuous (state s : Mat n → ℝ) :=
    (continuous_id.matrix_mulVec (continuous_const (y := s))).dotProduct
      (continuous_const (y := s)) |>.neg
  apply trajectory_basin (sq_nonneg _) (z := state s B)
  have ht : Tendsto (fun k => state s (orbit a s C k)) atTop (𝓝 (state s B)) :=
    hc.continuousAt.tendsto.comp h
  simpa only [orbit_state a s hs] using ht

private lemma tendsto_zero_of_uniform_factor {x w : ℕ → ℝ} {r : ℝ} (hr : r < 1)
    (hx : ∀ k, |x k| ≤ r) (hw : ∀ k, w (k + 1) = x k * w k) :
    Tendsto w atTop (𝓝 0) := by
  have hr0 := (abs_nonneg _).trans (hx 0)
  have hbound (k : ℕ) : |w k| ≤ r ^ k * |w 0| := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hw, abs_mul, pow_succ']
      simpa only [mul_assoc] using mul_le_mul (hx k) ih (abs_nonneg _) hr0
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hlim : Tendsto (fun k => r ^ k * |w 0|) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).mul_const |w 0|
  exact tendsto_const_nhds.squeeze hlim (fun _ => abs_nonneg _) hbound

/-- Subtracting the component determined by the scalar state leaves a vector
that is multiplied by the current state at each step. -/
private lemma orbit_limit_of_contraction (a s : Vec n) {C : Mat n} (hC : C.IsSymm)
    (b : ℝ) (hb : b = a ⬝ᵥ s) {r z : ℝ} (hr : r < 1)
    (hx : ∀ k, |trajectory (b ^ 2) (state s C) k| ≤ r)
    (hz : Tendsto (trajectory (b ^ 2) (state s C)) atTop (𝓝 z)) :
    Tendsto (orbit a s C) atTop (𝓝 (-outer a - outer ((-(z / b)) • a))) := by
  let x := trajectory (b ^ 2) (state s C)
  let v (k : ℕ) := orbit a s C k *ᵥ s
  have hv (k : ℕ) : v (k + 1) = (-b) • a + x k • v k := by
    change step a s (orbit a s C k) *ᵥ s = _
    rw [step_mul_vec a s (orbit_symm a s hC k), orbit_state a s hC, ← hb]
  have hvec : Tendsto v atTop (𝓝 ((-(z / b)) • a)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    let w (k : ℕ) := v k i + (x k / b) * a i
    have hw (k : ℕ) : w (k + 1) = x k * w k := by
      have hh := congrFun (hv k) i
      change v (k + 1) i = -b * a i + x k * v k i at hh
      unfold w
      rw [hh]
      change -b * a i + x k * v k i + ((b ^ 2 + x k ^ 2) / b) * a i =
        x k * (v k i + (x k / b) * a i)
      by_cases h : b = 0
      · simp [h]
      · field_simp
        ring
    have hl := tendsto_zero_of_uniform_factor hr hx hw
    have hd : Tendsto (fun k => (x k / b) * a i) atTop (𝓝 ((z / b) * a i)) :=
      (hz.div_const b).mul_const (a i)
    have ht := hl.sub hd
    change Tendsto (fun k => v k i) atTop (𝓝 (-(z / b) * a i))
    simpa only [w, add_sub_cancel_right, zero_sub, neg_mul] using ht
  have hout : Continuous (outer : Vec n → Mat n) :=
    continuous_id.matrix_vecMulVec continuous_id
  apply tail_tendsto.mp
  have hl := (tendsto_const_nhds (x := -outer a)).sub (hout.continuousAt.tendsto.comp hvec)
  have he (k : ℕ) : orbit a s C (k + 1) = -outer a - outer (v k) :=
    step_outer a s (orbit_symm a s hC k)
  simpa only [Function.comp_apply, he] using hl

private lemma orthogonal_boundary (a s : Vec n) {C : Mat n} (hC : C.IsSymm)
    (hb : a ⬝ᵥ s = 0) (hx : |state s C| = 1) (k : ℕ) :
    orbit a s C (k + 1) = -outer a - outer (C *ᵥ s) := by
  have hv (j : ℕ) : orbit a s C (j + 1) *ᵥ s =
      state s (orbit a s C j) • (orbit a s C j *ᵥ s) := by
    rw [orbit, step_mul_vec a s (orbit_symm a s hC j), hb, neg_zero, zero_smul, zero_add]
  have hstate (j : ℕ) : state s (orbit a s C (j + 1)) = 1 := by
    rw [orbit_state a s hC, hb, zero_pow (by decide : 2 ≠ 0)]
    simpa only [high, mul_zero, sub_zero, Real.sqrt_one, show (1 + 1:ℝ) / 2 = 1 by norm_num] using
      trajectory_boundary (q := 0) (by norm_num) (by simpa [high] using hx) j
  have houter (j : ℕ) : outer (orbit a s C j *ᵥ s) = outer (C *ᵥ s) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [hv, outer_scale, ih]
      cases j with
      | zero =>
        change state s C ^ 2 • outer (C *ᵥ s) = _
        rw [← sq_abs, hx, one_pow, one_smul]
      | succ j => rw [hstate, one_pow, one_smul]
  rw [orbit, step_outer a s (orbit_symm a s hC k), houter]

private lemma nonorthogonal_limit (a s : Vec n) {C : Mat n} (hs : C.IsSymm)
    (b : ℝ) (hb : b = a ⬝ᵥ s) (hn : b ≠ 0) (hd : 4 * b ^ 2 ≤ 1)
    (hx : |state s C| ≤ high (b ^ 2)) :
    let z := if |state s C| = high (b ^ 2) then high (b ^ 2) else low (b ^ 2)
    Tendsto (orbit a s C) atTop (𝓝 ((-z / b ^ 2) • outer a)) := by
  let z := if |state s C| = high (b ^ 2) then high (b ^ 2) else low (b ^ 2)
  change Tendsto (orbit a s C) atTop (𝓝 ((-z / b ^ 2) • outer a))
  have hq : 0 < b ^ 2 := sq_pos_of_ne_zero hn
  have hr : high (b ^ 2) < 1 := by
    have hh : Real.sqrt (1 - 4 * b ^ 2) < 1 :=
      (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr (by nlinarith)
    unfold high
    linarith
  have hh := (root_facts hd).2.1
  have hbound := trajectory_abs_bound hq.le hx hh.ge
  have hz : Tendsto (trajectory (b ^ 2) (state s C)) atTop (𝓝 z) := by
    by_cases h : |state s C| = high (b ^ 2)
    · rw [show z = high (b ^ 2) by simp [z, h]]
      apply tail_tendsto.mp
      simpa only [trajectory_boundary hd h] using
        (tendsto_const_nhds (f := atTop) (x := high (b ^ 2)))
    · simpa only [z, if_neg h] using trajectory_inside hq.le hd (lt_of_le_of_ne hx h)
  have he : -outer a - outer ((-(z / b)) • a) = (-z / b ^ 2) • outer a := by
    rw [outer_ray_update a hn, ← trajectory_fixed hz, neg_div]
  rw [← he]
  exact orbit_limit_of_contraction a s hs b hb hr hbound hz

private lemma orthogonal_limit (a s : Vec n) {C : Mat n} (hs : C.IsSymm)
    (hb : a ⬝ᵥ s = 0) (hx : |state s C| < 1) :
    Tendsto (orbit a s C) atTop (𝓝 (-outer a)) := by
  have hd : 4 * (0:ℝ) ^ 2 ≤ 1 := by norm_num
  have hx' : |state s C| < high ((0:ℝ) ^ 2) := by
    simpa [high] using hx
  have hz := trajectory_inside (sq_nonneg (0:ℝ)) hd hx'
  have hbnd : (0:ℝ) ^ 2+ |state s C| ^ 2 ≤ |state s C| := by
    nlinarith [mul_nonneg (abs_nonneg (state s C)) (show 0 ≤ 1 - |state s C| by linarith)]
  have ht := orbit_limit_of_contraction a s hs 0 hb.symm hx
    (trajectory_abs_bound (sq_nonneg _) le_rfl hbnd) hz
  simpa [outer] using ht

private lemma zero_orbit_limit (a s : Vec n) (hd : 4 * (a ⬝ᵥ s) ^ 2 ≤ 1) :
    Tendsto (orbit a s 0) atTop (𝓝 ((-smallRoot ((a ⬝ᵥ s) ^ 2)) • outer a)) := by
  let b := a ⬝ᵥ s
  have hx : state s (0 : Mat n) = 0 := by simp [state]
  by_cases hb : b = 0
  · have ht := orthogonal_limit a s isSymm_zero hb (by rw [hx]; norm_num)
    have hroot : smallRoot (b ^ 2) = 1 := by norm_num [smallRoot, hb]
    change Tendsto (orbit a s 0) atTop (𝓝 ((-smallRoot (b ^ 2)) • outer a))
    simpa only [hroot, neg_smul, one_smul] using ht
  · have hp := (root_facts hd).2.2.2
    have hx' : |state s (0 : Mat n)| < high (b ^ 2) := by simpa only [hx, abs_zero] using hp
    have ht := nonorthogonal_limit a s isSymm_zero b rfl hb hd hx'.le
    have hroot : low (b ^ 2) / b ^ 2 = smallRoot (b ^ 2) := by
      unfold low smallRoot
      have hh := Real.sqrt_nonneg (1 - 4 * b ^ 2)
      have hs := Real.sq_sqrt (show 0 ≤ 1 - 4 * b ^ 2 by linarith)
      apply (div_eq_div_iff (pow_ne_zero _ hb) (by linarith)).2
      nlinarith
    simpa only [if_neg hx'.ne, neg_div, hroot] using ht

private lemma zero_orbit_ray (a s : Vec n) (b : ℝ) (hb : b = a ⬝ᵥ s) (hn : b ≠ 0)
    (k : ℕ) : orbit a s 0 k = (-(trajectory (b ^ 2) 0 k / b ^ 2)) • outer a := by
  induction k with
  | zero => simp [orbit, trajectory]
  | succ k ih => rw [orbit, ih, step_ray a s b hb hn, trajectory]

private lemma zero_orbit_diverges (a s : Vec n) (hd : 1 < 4 * (a ⬝ᵥ s) ^ 2) :
    ∃ i, Tendsto (fun k => orbit a s 0 k i i) atTop atBot := by
  let b := a ⬝ᵥ s
  have hn : b ≠ 0 := by
    intro h
    change 1 < 4 * b ^ 2 at hd
    norm_num [h] at hd
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    have hz : a = 0 := funext h
    exact hn (by simp [b, hz])
  refine ⟨i, ?_⟩
  have he (k : ℕ) : orbit a s 0 k i i =
      (-(a i * a i) / b ^ 2) * trajectory (b ^ 2) 0 k := by
    rw [zero_orbit_ray a s b rfl hn]
    change -(trajectory (b ^ 2) 0 k / b ^ 2) * (a i * a i) = _
    ring
  simpa only [he] using
    (trajectory_supercritical hd).const_mul_atTop_of_neg
      (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_self_pos.mpr hi)) (sq_pos_of_ne_zero hn))

end OMA.P_mo_287956

open Matrix Filter Topology OMA.S_mo_287956 OMA.P_mo_287956

theorem OMA.solution : type_of% @OMA.S_mo_287956.main := by
  intro n a s C
  dsimp only
  refine ⟨psd_solvent a s C, nonorthogonal_solvent a s C _ rfl, orthogonal_solvent a s C,
    ?_, fun hs hn hd hx => nonorthogonal_limit a s hs _ rfl hn hd hx,
    fun hs hb hx => orthogonal_limit a s hs hb hx,
    fun hs hb hx k => orthogonal_boundary a s hs hb hx k, zero_orbit_limit a s,
    zero_orbit_diverges a s⟩
  intro hs
  constructor
  · rintro ⟨B, hB⟩
    exact orbit_basin_necessary a s hs hB
  · rintro ⟨hd, hx⟩
    by_cases hb : a ⬝ᵥ s = 0
    · have h1 : |state s C| ≤ 1 := by simpa [hb, high] using hx
      rcases lt_or_eq_of_le h1 with hlt | he
      · exact ⟨_, orthogonal_limit a s hs hb hlt⟩
      · exact ⟨_, tail_tendsto.mp (by simpa only [orthogonal_boundary a s hs hb he] using
          (tendsto_const_nhds (f := atTop) (x := -outer a - outer (C *ᵥ s))))⟩
    · exact ⟨_, nonorthogonal_limit a s hs _ rfl hb hd hx⟩
