import OMAStatements.S_brand_mafia_one_mafioso_one_detective_asymptotics

open OMA.S_brand_mafia_one_mafioso_one_detective_asymptotics

namespace OMA.Aux

open Filter Topology

/-- `w v a = u P^0(v,u)` with `u = v+1-a`. -/
noncomputable def w : ℕ → ℕ → ℝ
  | 0, a => if a = 0 then 1 else 0
  | 1, a => if a = 0 then 2 else if a = 1 then 1 else 0
  | (v+2), a => (((v:ℝ) + 2 - a) * w v a + a * w v (a-1)) / ((v:ℝ) + 1)

/-- `z v b = u P^1(v,u)` with `u = v+1-b`. -/
noncomputable def z : ℕ → ℕ → ℝ
  | 0, b => if b = 0 then 1 else 0
  | 1, b => if b = 0 then 1 else 0
  | 2, b => if b = 0 then 2 else if b = 1 then 1 else 0
  | (v+3), b => (((v:ℝ) + 3 - b) * z (v+1) (b+1) + b * z (v+1) b + w (v+2) b) / ((v:ℝ) + 3)

lemma w_rec (v a : ℕ) :
    ((v:ℝ) + 1) * w (v+2) a = ((v:ℝ) + 2 - a) * w v a + a * w v (a-1) := by
  have : (v:ℝ) + 1 ≠ 0 := by positivity
  rw [w]; field_simp

lemma z_rec (v b : ℕ) :
    ((v:ℝ) + 3) * z (v+3) b =
      ((v:ℝ) + 3 - b) * z (v+1) (b+1) + b * z (v+1) b + w (v+2) b := by
  have : (v:ℝ) + 3 ≠ 0 := by positivity
  rw [z]; field_simp

lemma w_zero (v : ℕ) : ∀ a, v + 1 ≤ a → w v a = 0 := by
  induction v using Nat.twoStepInduction with
  | zero => intro a h; rw [w, if_neg (by omega)]
  | one => intro a h; rw [w, if_neg (by omega), if_neg (by omega)]
  | more v ih _ =>
    intro a h
    rw [w, ih a (by omega), ih (a-1) (by omega)]; simp

lemma w_zero' (v : ℕ) (a : ℕ) (h : v + 2 ≤ a) : w (v+2) a = 0 := by
  rcases Nat.eq_or_lt_of_le h with h | h
  · subst h
    rw [w, w_zero v (v+2-1) (by omega)]; push_cast; simp
  · exact w_zero _ _ (by omega)

lemma z_zero (v : ℕ) : ∀ b, v + 1 ≤ b → z (v+1) b = 0 := by
  induction v using Nat.twoStepInduction with
  | zero => intro b h; rw [z, if_neg (by omega)]
  | one => intro b h; rw [z, if_neg (by omega), if_neg (by omega)]
  | more v ih _ =>
    intro b h
    rw [show v + 2 + 1 = v + 3 by ring, z, ih (b+1) (by omega), ih b (by omega),
      w_zero' v b (by omega)]; simp

lemma w_nonneg (v : ℕ) : ∀ a, 0 ≤ w v a := by
  induction v using Nat.twoStepInduction with
  | zero => intro a; rw [w]; split_ifs <;> norm_num
  | one => intro a; rw [w]; split_ifs <;> norm_num
  | more v ih _ =>
    intro a
    by_cases h : v + 2 ≤ a
    · rw [w_zero' v a h]
    · have h' : (a:ℝ) ≤ v + 2 := by exact_mod_cast (by omega : a ≤ v + 2)
      rw [w]
      have h1 := ih a
      have h2 := ih (a-1)
      have : 0 ≤ (v:ℝ) + 2 - a := by linarith
      positivity

lemma w_anti (v : ℕ) : ∀ a, w v (a+1) ≤ w v a := by
  induction v using Nat.twoStepInduction with
  | zero => intro a; rcases a with _ | a <;> simp [w]
  | one => intro a; rcases a with _ | _ | a <;> simp [w]
  | more v ih _ =>
    intro a
    by_cases h : v + 1 ≤ a
    · rw [w_zero' v (a+1) (by omega)]; exact w_nonneg _ _
    · have h' : (a:ℝ) ≤ v := by exact_mod_cast (by omega : a ≤ v)
      have e1 := w_rec v a
      have e2 := w_rec v (a+1)
      simp only [Nat.add_sub_cancel] at e2
      push_cast at e2
      have p1 := mul_nonneg (by linarith : (0:ℝ) ≤ (v:ℝ) + 1 - a) (sub_nonneg.2 (ih a))
      have p2 : 0 ≤ (a:ℝ) * (w v (a-1) - w v a) := by
        rcases a with _ | a
        · simp
        · have := ih a
          simp only [Nat.add_sub_cancel]
          exact mul_nonneg (by positivity) (sub_nonneg.2 this)
      have hv : (0:ℝ) < (v:ℝ) + 1 := by positivity
      refine le_of_mul_le_mul_left ?_ hv
      rw [e1, e2]; nlinarith

/-- Tail sums of `w`. -/
noncomputable def S (v b : ℕ) : ℝ := ∑ k ∈ Finset.Ico b (v+2), w v k

lemma S_top (v b : ℕ) (h : v + 1 ≤ b) : S v b = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  exact w_zero v k (le_trans h (Finset.mem_Ico.1 hk).1)

lemma S_step (v b : ℕ) : S v b = w v b + S v (b+1) := by
  by_cases h : b < v + 2
  · exact Finset.sum_eq_sum_Ico_succ_bot h _
  · rw [S_top v b (by omega), S_top v (b+1) (by omega), w_zero v b (by omega)]; simp

lemma S_nonneg (v b : ℕ) : 0 ≤ S v b := Finset.sum_nonneg fun k _ => w_nonneg v k

lemma S_rec (v b : ℕ) :
    ((v:ℝ) + 1) * S (v+2) b = ((v:ℝ) + 3) * S v b + b * w v (b-1) := by
  have top : ∀ b, v + 3 ≤ b →
      ((v:ℝ) + 1) * S (v+2) b = ((v:ℝ) + 3) * S v b + b * w v (b-1) := by
    intro b h
    rw [S_top _ _ (by omega), S_top _ _ (by omega), w_zero v (b-1) (by omega)]; simp
  by_cases h : v + 3 ≤ b
  · exact top b h
  · have hb : b ≤ v + 3 := by omega
    clear h
    induction hb using Nat.decreasingInduction with
    | self => exact top _ le_rfl
    | of_succ b hb ih =>
      simp only [Nat.add_sub_cancel] at ih
      push_cast at ih
      have e := w_rec v b
      have s1 := S_step (v+2) b
      have s2 := S_step v b
      rw [s1, mul_add, ih, e, s2]; ring

lemma S_le (v b : ℕ) : S (v+2) b ≤ ((v:ℝ) + 2) * w (v+2) b := by
  by_cases h : v + 2 ≤ b
  · rw [S_step, S_top (v+2) (b+1) (by omega), w_zero' v b h]; simp
  · have hb : b ≤ v + 2 := by omega
    have key : S (v+2) b ≤ ((v:ℝ) + 2 - b) * w (v+2) b := by
      clear h
      induction hb using Nat.decreasingInduction with
      | self => rw [S_step, S_top (v+2) (v+2+1) (by omega), w_zero' v _ le_rfl]; simp
      | of_succ b hb ih =>
        have hb' : (b:ℝ) + 1 ≤ v + 2 := by exact_mod_cast hb
        push_cast at ih
        have := mul_le_mul_of_nonneg_left (w_anti (v+2) b)
          (by linarith : (0:ℝ) ≤ (v:ℝ) + 2 - (b+1))
        rw [S_step]; linarith
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (w_nonneg (v+2) b)
    linarith

/-- Fourth root. -/
noncomputable def q (x : ℝ) : ℝ := √(√x)

lemma q_pos {x : ℝ} (h : 0 < x) : 0 < q x := Real.sqrt_pos.2 (Real.sqrt_pos.2 h)

lemma q_mono {x y : ℝ} (h : x ≤ y) : q x ≤ q y := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)

lemma q_pow {x : ℝ} (h : 0 ≤ x) : q x ^ 4 = x := by
  have : q x ^ 4 = ((√(√x)) ^ 2) ^ 2 := by unfold q; ring
  rw [this, Real.sq_sqrt (Real.sqrt_nonneg x), Real.sq_sqrt h]

lemma q_ratio (m : ℝ) (hm : 0 < m) : q (m+2) ≤ q m * (1 + 1 / (2 * m)) := by
  have h1 := q_pos hm
  have ht : 0 < 1 / (2 * m) := by positivity
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  rw [mul_pow, q_pow (by linarith), q_pow hm.le]
  have h2 : 1 + 4 * (1 / (2 * m)) ≤ (1 + 1 / (2 * m)) ^ 4 := by
    nlinarith [pow_pos ht 3, pow_pos ht 4, pow_pos ht 2]
  calc m + 2 = m * (1 + 4 * (1 / (2 * m))) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hm.le

lemma q_le (m : ℝ) (hm : 1 ≤ m) : q (m+2) ≤ 2 * m := by
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  rw [q_pow (by linarith)]
  have : m ≤ m ^ 4 := le_self_pow₀ hm (by norm_num)
  nlinarith

/-- The tail sums satisfy the recursion of `z` up to one small term. -/
lemma S_transport (v b : ℕ) :
    ((v:ℝ) + 1) * S (v+2) b = ((v:ℝ) + 3 - b) * S v (b+1) + b * S v b
      + ((v:ℝ) + 1) * w (v+2) b + w v b := by
  rw [S_rec, w_rec, S_step v b]; ring

lemma w_mono_v (v b : ℕ) : w v b ≤ w (v+2) b := by
  have hv : (0:ℝ) < (v:ℝ) + 1 := by positivity
  refine le_of_mul_le_mul_left ?_ hv
  rw [w_rec]
  have : 0 ≤ (b:ℝ) * (w v (b-1) - w v b) := by
    rcases b with _ | b
    · simp
    · simp only [Nat.add_sub_cancel]
      exact mul_nonneg (by positivity) (sub_nonneg.2 (w_anti v b))
  nlinarith [w_nonneg v b]

/-- The elementary inequality behind the induction step. -/
lemma step_ineq {A B m s x y : ℝ} (hm : 1 ≤ m) (hB : 0 < B) (hBA : B ≤ A)
    (r1 : A ≤ B * (1 + 1 / (2 * m))) (r2 : A ≤ 2 * m)
    (hy : 0 ≤ y) (hyx : y ≤ x) (hs : s ≤ (m + 1) * x) :
    4 / B * (m * s - m * x - y) + y ≤ m * (4 / A * s) := by
  have hm0 : 0 < m := by linarith
  have hA : 0 < A := by linarith
  have hx : 0 ≤ x := by linarith
  have h1 : 2 * m * (A - B) ≤ B := by
    have e : B * (1 + 1 / (2*m)) = B + B / (2*m) := by ring
    rw [e] at r1
    have h5 : A - B ≤ B / (2*m) := by linarith
    rw [le_div_iff₀ (by positivity)] at h5; linarith
  have h2 : (A - B) * m * s ≤ A / 2 * ((m+1) * x) := by
    calc (A - B) * m * s ≤ (A - B) * m * ((m+1) * x) :=
          mul_le_mul_of_nonneg_left hs (mul_nonneg (by linarith) hm0.le)
      _ ≤ A / 2 * ((m+1) * x) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h3 : A * B * y ≤ A * (2 * m) * y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hA.le) hy
  have h4 : 0 ≤ A * ((m - 1) * (x - y)) :=
    mul_nonneg hA.le (mul_nonneg (by linarith) (by linarith))
  have h5 : 0 ≤ A * y := by positivity
  have h6 : A * (m * s - m * x - y) + A * B * y / 4 ≤ B * (m * s) := by nlinarith
  have hAB : 0 < A * B := by positivity
  have e1 : 4 / B * (m * s - m * x - y) + y =
      4 * (A * (m * s - m * x - y) + A * B * y / 4) / (A * B) := by
    field_simp
  have e2 : m * (4 / A * s) * (A * B) = 4 * (B * (m * s)) := by
    field_simp
  rw [e1, div_le_iff₀ hAB, e2]; linarith

lemma main_bound (v : ℕ) : ∀ b,
    |((v:ℝ) + 1) * z (v+1) b - S v b| ≤ 4 / q ((v:ℝ) + 1) * S v b := by
  induction v using Nat.twoStepInduction with
  | zero =>
    intro b
    rcases b with _ | b
    · have : S 0 0 = 1 := by
        rw [S_step, S_top 0 1 (by norm_num)]; simp [w]
      rw [this]; simp [z, q]
    · rw [S_top 0 (b+1) (by omega)]; simp [z]
  | one =>
    have hq : q (((1:ℕ):ℝ) + 1) ≤ 2 := by
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
      rw [q_pow (by norm_num)]; norm_num
    have hq0 : 0 < q (((1:ℕ):ℝ) + 1) := q_pos (by norm_num)
    have h2 : 2 ≤ 4 / q (((1:ℕ):ℝ) + 1) := by
      rw [le_div_iff₀ hq0]; linarith
    generalize 4 / q (((1:ℕ):ℝ) + 1) = c at h2 ⊢
    intro b
    have s2 : S 1 2 = 0 := S_top 1 2 (by norm_num)
    have s1 : S 1 1 = 1 := by rw [S_step, s2]; simp [w]
    have s0 : S 1 0 = 3 := by rw [S_step, s1]; simp [w]; norm_num
    rcases b with _ | _ | b
    · have : z (1+1) 0 = 2 := by simp [z]
      rw [s0, this, abs_le]; constructor <;> push_cast <;> linarith
    · have : z (1+1) (0+1) = 1 := by simp [z]
      rw [this, zero_add, s1, abs_le]; constructor <;> push_cast <;> linarith
    · rw [S_top 1 (b+1+1) (by omega), z_zero 1 _ (by omega)]; simp
  | more v ih _ =>
    intro b
    by_cases hb : v + 3 ≤ b
    · rw [S_top _ _ (by omega), z_zero _ _ (by omega)]; simp
    have hb' : (b:ℝ) ≤ (v:ℝ) + 3 := by exact_mod_cast (by omega : b ≤ v + 3)
    have hm : (0:ℝ) < (v:ℝ) + 1 := by positivity
    have hm1 : (1:ℝ) ≤ (v:ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) v]
    have i1 := ih (b+1)
    have i2 := ih b
    have r1 := q_ratio _ hm
    have r2 := q_le _ hm1
    have r3 : q ((v:ℝ) + 1) ≤ q ((v:ℝ) + 1 + 2) := q_mono (by linarith)
    have hB := q_pos hm
    have t := S_transport v b
    have zr := z_rec v b
    have sl := S_le v b
    have c1 : (0:ℝ) ≤ (v:ℝ) + 3 - b := by linarith
    have c2 : (0:ℝ) ≤ b := Nat.cast_nonneg b
    have e4 : (((v+2:ℕ):ℝ) + 1) = (v:ℝ) + 1 + 2 := by push_cast; ring
    have fin := step_ineq (s := S (v+2) b) hm1 hB r3 r1 r2 (w_nonneg v b) (w_mono_v v b)
      (by linarith)
    rw [e4, show v + 2 + 1 = v + 3 by ring]
    refine le_of_mul_le_mul_left (le_trans ?_ fin) hm
    have b2 : ((v:ℝ) + 1) * S (v+2) b - ((v:ℝ) + 1) * w (v+2) b - w v b =
        ((v:ℝ) + 3 - b) * S v (b+1) + b * S v b := by linarith
    have id1 : ((v:ℝ) + 1) * (((v:ℝ) + 1 + 2) * z (v+3) b - S (v+2) b) =
        ((v:ℝ) + 3 - b) * (((v:ℝ) + 1) * z (v+1) (b+1) - S v (b+1))
          + b * (((v:ℝ) + 1) * z (v+1) b - S v b) - w v b := by
      have : ((v:ℝ) + 1 + 2) * z (v+3) b = ((v:ℝ) + 3) * z (v+3) b := by ring
      rw [this, mul_sub, zr, t]; ring
    rw [b2]
    calc ((v:ℝ) + 1) * |((v:ℝ) + 1 + 2) * z (v+3) b - S (v+2) b|
        = |((v:ℝ) + 1) * (((v:ℝ) + 1 + 2) * z (v+3) b - S (v+2) b)| := by
          rw [abs_mul, abs_of_pos hm]
      _ ≤ ((v:ℝ) + 3 - b) * |((v:ℝ) + 1) * z (v+1) (b+1) - S v (b+1)|
          + b * |((v:ℝ) + 1) * z (v+1) b - S v b| + w v b := by
          rw [id1]
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (w_nonneg v b)]
          refine add_le_add_left ((abs_add_le _ _).trans ?_) _
          rw [abs_mul, abs_mul, abs_of_nonneg c1, abs_of_nonneg c2]
      _ ≤ _ := by
          have a1 := mul_le_mul_of_nonneg_left i1 c1
          have a2 := mul_le_mul_of_nonneg_left i2 c2
          linarith

lemma S_even (k : ℕ) : S (2*k) 0 = 2*k + 1 := by
  induction k with
  | zero => rw [S_step, S_top _ _ (by norm_num)]; simp [w]
  | succ k ih =>
    have h := S_rec (2*k) 0
    have hk : (0:ℝ) < 2 * k + 1 := by positivity
    rw [ih] at h
    push_cast at h ⊢
    have : 2 * (k+1) = 2*k + 2 := by ring
    rw [this]
    refine mul_left_cancel₀ hk.ne' ?_
    rw [h]; ring

lemma S_odd (k : ℕ) : S (2*k+1) 0 = 3 * (k + 1) := by
  induction k with
  | zero =>
    rw [S_step, S_step, S_top _ _ (by norm_num)]; simp [w]; norm_num
  | succ k ih =>
    have h := S_rec (2*k+1) 0
    have hk : (0:ℝ) < 2 * k + 1 + 1 := by positivity
    rw [ih] at h
    push_cast at h ⊢
    have : 2 * (k+1) + 1 = 2*k + 1 + 2 := by ring
    rw [this]
    refine mul_left_cancel₀ hk.ne' ?_
    rw [h]; ring

/-- Link between `P0` and `w`. -/
lemma P0_eq (v : ℕ) : ∀ a : ℕ, a ≤ v + 1 →
    ((v:ℝ) + 1 - a) * P0 v ((v:ℤ) + 1 - a) = w v a := by
  induction v using Nat.twoStepInduction with
  | zero =>
    intro a h
    rw [P0, if_pos (by norm_num)]
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl <;> simp [w]
  | one =>
    intro a h
    rw [P0, if_pos (by norm_num)]
    have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [w] <;> norm_num
  | more v ih _ =>
    intro a h
    by_cases h2 : v + 2 ≤ a
    · rw [w_zero' v a h2, P0, if_neg (by push_cast; omega), if_pos (by push_cast; omega), mul_zero]
    · have ha : (a:ℝ) ≤ v + 1 := by exact_mod_cast (by omega : a ≤ v + 1)
      rw [P0, if_neg (by push_cast; omega), if_neg (by push_cast; omega), w, ← ih a (by omega)]
      have e1 : ((v+2:ℕ):ℤ) - 2 = v := by push_cast; ring
      have e2 : ((v+2:ℕ):ℤ) + 1 - a - 2 = (v:ℤ) + 1 - a := by push_cast; ring
      rw [e1, e2]
      have hu : (v:ℝ) + 2 + 1 - a ≠ 0 := by linarith
      have hv : (v:ℝ) + 1 ≠ 0 := by positivity
      have hv' : (v:ℝ) + 2 - 1 ≠ 0 := by
        have : (v:ℝ) + 2 - 1 = v + 1 := by ring
        rwa [this]
      rcases a with _ | a
      · push_cast at hu ⊢
        field_simp
        ring
      · have i2 := ih a (by omega)
        have e3 : ((v+2:ℕ):ℤ) + 1 - (a+1:ℕ) - 1 = (v:ℤ) + 1 - a := by push_cast; ring
        rw [e3, Nat.add_sub_cancel, ← i2]
        generalize P0 v ((v:ℤ) + 1 - a) = X
        generalize P0 v ((v:ℤ) + 1 - (a+1:ℕ)) = Y
        push_cast at hu ⊢
        field_simp
        ring

/-- Link between `P1` and `z`. -/
lemma P1_eq (v : ℕ) : ∀ b : ℕ, b ≤ v + 2 →
    ((v:ℝ) + 2 - b) * P1 ((v:ℤ) + 1) ((v:ℤ) + 2 - b) = z (v+1) b := by
  induction v using Nat.twoStepInduction with
  | zero =>
    intro b h
    have : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rw [P1] <;> simp [z] <;> norm_num
  | one =>
    intro b h
    have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rw [P1] <;> simp [z] <;> norm_num
  | more v ih _ =>
    intro b h
    by_cases h2 : v + 3 ≤ b
    · rw [z_zero (v+2) b (by omega), P1, if_neg (by push_cast; omega),
        if_pos (by push_cast; omega), mul_zero]
    · have hb : (b:ℝ) ≤ v + 2 := by exact_mod_cast (by omega : b ≤ v + 2)
      rw [P1, if_neg (by push_cast; omega), if_neg (by push_cast; omega),
        if_neg (by push_cast; omega), show v + 2 + 1 = v + 3 by ring, z,
        ← ih b (by omega), ← P0_eq (v+2) b (by omega)]
      have e1 : ((v+2:ℕ):ℤ) + 1 - 2 = (v:ℤ) + 1 := by push_cast; ring
      have e2 : ((v+2:ℕ):ℤ) + 2 - b - 2 = (v:ℤ) + 2 - b := by push_cast; ring
      have e3 : ((v+2:ℕ):ℤ) + 1 - 1 = ((v+2:ℕ):ℤ) := by ring
      have e4 : ((v+2:ℕ):ℤ) + 2 - b - 1 = ((v+2:ℕ):ℤ) + 1 - b := by ring
      have e5 : ((v+2:ℕ):ℤ) + 2 - b - 3 = (v:ℤ) + 2 - (b+1:ℕ) := by push_cast; ring
      rw [e1, e2, e3, e4, e5]
      have key : max ((((v+2:ℕ):ℤ) + 2 - b : ℤ) - 3 : ℝ) 0 *
          P1 ((v:ℤ) + 1) ((v:ℤ) + 2 - (b+1:ℕ)) = z (v+1) (b+1) := by
        by_cases h3 : b = v + 2
        · subst h3
          rw [z_zero v _ (by omega), max_eq_right (by push_cast; linarith), zero_mul]
        · have h4 : (b:ℝ) ≤ v + 1 := by exact_mod_cast (by omega : b ≤ v + 1)
          rw [← ih (b+1) (by omega), max_eq_left (by push_cast; linarith)]
          push_cast; ring
      rw [← key]
      generalize P1 ((v:ℤ) + 1) ((v:ℤ) + 2 - (b+1:ℕ)) = X
      generalize P1 ((v:ℤ) + 1) ((v:ℤ) + 2 - b) = Y
      generalize P0 ((v+2:ℕ):ℤ) (((v+2:ℕ):ℤ) + 1 - b) = Z
      generalize max ((((v+2:ℕ):ℤ) + 2 - b : ℤ) - 3 : ℝ) 0 = M
      push_cast
      have hu : (v:ℝ) + 2 + 2 - b ≠ 0 := by linarith
      have hu' : (v:ℝ) + 2 + 2 - b - 1 ≠ 0 := by linarith
      have hv : (v:ℝ) + 2 + 1 ≠ 0 := by positivity
      have hv' : (v:ℝ) + 3 ≠ 0 := by positivity
      field_simp
      ring

/-- `P_n` through `z`. -/
lemma mafiaWin_eq (v : ℕ) : ((v:ℝ) + 2) * mafiaWin (v+3) = z (v+1) 0 := by
  have h := P1_eq v 0 (by omega)
  have e1 : ((v+3:ℕ):ℤ) - 2 = (v:ℤ) + 1 := by push_cast; ring
  have e2 : ((v+3:ℕ):ℤ) - 1 = (v:ℤ) + 2 - (0:ℕ) := by push_cast; ring
  rw [mafiaWin, e1, e2, ← h]; push_cast; ring

/-- Quantitative form of the result. -/
lemma quant (v : ℕ) (L : ℝ) (hL : S v 0 = L * ((v:ℝ) + 1)) :
    |((v:ℝ) + 2) * mafiaWin (v+3) - L| ≤ 4 / q ((v:ℝ) + 1) * L := by
  have hm : (0:ℝ) < (v:ℝ) + 1 := by positivity
  have h := main_bound v 0
  rw [← mafiaWin_eq, hL] at h
  refine le_of_mul_le_mul_left ?_ hm
  calc ((v:ℝ) + 1) * |((v:ℝ) + 2) * mafiaWin (v+3) - L|
      = |((v:ℝ) + 1) * (((v:ℝ) + 2) * mafiaWin (v+3)) - L * ((v:ℝ) + 1)| := by
        rw [← abs_of_pos hm, ← abs_mul, abs_of_pos hm]; congr 1; ring
    _ ≤ _ := h
    _ = _ := by ring

lemma q_tendsto : Tendsto (fun v : ℕ => 4 / q ((v:ℝ) + 1)) atTop (𝓝 0) := by
  refine Tendsto.div_atTop tendsto_const_nhds ?_
  refine Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp ?_)
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-- Passage to the limit along a set of `n`. -/
lemma limit_along (A : Set ℕ) (L : ℝ)
    (hA : ∀ v : ℕ, v + 3 ∈ A → S v 0 = L * ((v:ℝ) + 1)) :
    Tendsto (fun n : ℕ => (n:ℝ) * mafiaWin n) (atTop ⊓ 𝓟 A) (𝓝 L) := by
  have h1 : Tendsto (fun n : ℕ => ((n:ℝ) - 1) * mafiaWin n) (atTop ⊓ 𝓟 A) (𝓝 L) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have g : Tendsto (fun n : ℕ => 4 / q (((n-3:ℕ):ℝ) + 1) * L) (atTop ⊓ 𝓟 A) (𝓝 0) := by
      have := (q_tendsto.comp (tendsto_sub_atTop_nat 3)).mul_const L
      rw [zero_mul] at this
      exact this.mono_left inf_le_left
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ g
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop 3] with n hn hnA
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := quant v L (hA v hnA)
    rw [Real.norm_eq_abs, Nat.add_sub_cancel]
    have e : (((v+3:ℕ):ℝ) - 1) = (v:ℝ) + 2 := by push_cast; ring
    rw [e]; exact this
  have h2 : Tendsto (fun n : ℕ => 1 + 1 / ((n:ℝ) - 1)) (atTop ⊓ 𝓟 A) (𝓝 1) := by
    have : Tendsto (fun n : ℕ => 1 + 1 / ((n:ℝ) - 1)) atTop (𝓝 (1 + 0)) := by
      refine tendsto_const_nhds.add (Tendsto.div_atTop tendsto_const_nhds ?_)
      exact tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop
    rw [add_zero] at this
    exact this.mono_left inf_le_left
  have h3 := h2.mul h1
  rw [one_mul] at h3
  refine h3.congr' ?_
  refine Filter.Eventually.filter_mono inf_le_left ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have : (3:ℝ) ≤ n := by exact_mod_cast hn
  have : (n:ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_brand_mafia_one_mafioso_one_detective_asymptotics.main := by
  refine ⟨OMA.Aux.limit_along _ _ ?_, OMA.Aux.limit_along _ _ ?_⟩
  · intro v hv
    obtain ⟨k, hk⟩ := hv
    obtain ⟨j, rfl⟩ : ∃ j, v = 2 * j := ⟨k - 1, by omega⟩
    rw [OMA.Aux.S_even]; push_cast; ring
  · intro v hv
    obtain ⟨k, hk⟩ := hv
    obtain ⟨j, rfl⟩ : ∃ j, v = 2 * j + 1 := ⟨k - 2, by omega⟩
    rw [OMA.Aux.S_odd]; push_cast; ring
