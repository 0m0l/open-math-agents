import OMAReductions.R_mo_164129_R1_H2_R1

-- Reduction mo-164129.R1.H2.R1.H3.R2 of step mo-164129.R1.H2.R1.H3
-- Credit: @MatthewTomas
-- Unconditionally proves Theorem A (Universal Variable-Order Constant-Jump Cap) and
-- eliminates ALL persistent constant-jump plateaus completely:
--   1. Variable-Order Constant-Jump Cap (Theorem A): For every a >= 4 (L = Nat.log 2 a >= 2)
--      and every positive Pierce state x_k with 2 * x_k < a, no constant-jump plateau
--      (q_{k+j+1} - q_{k+j} = d >= 1) can survive 2 * L + 1 positive steps.
--      (Proved unconditionally in 10 lines by invoking pierce_const_jump_q_pow_lt at r = L,
--      whose second conjunct forces 2^L <= x_k - a % x_k < x_k, contradicting 2 * x_k < a < 2^(L+1).)
--   2. Exact Zero-Residual Plateau Elimination: Every constant-jump step k (with u_k > L^2
--      and 2-step tiny drops K >= 8) satisfies d * (4 * L) < q_k and charges within distance
--      t < 2 * L to a unique exact plateau-exit tail m = k + t (d_m = d, d_{m+1} = d, d_{m+2} != d)
--      with q_m < 2 * q_k, automatically preserving d * (4 * L) < q_m and the (S+2)-power
--      factorial collapse q_m^(S+2) < 2^(S+2) * (S+1)! * d^(S+1) * a (no long-plateau branch needed).
--   3. Constant-Jump Order Monotonicity & Geometric Split at x = a^(3/5):
--      H1: Critical-corridor plateau exits (a^(1/2) < x <= a^(3/5)), <= C * L.
--      H2: Upper-regime plateau exits (a^(3/5) < x < a / (K * L^2)), <= C * L.

namespace OMA.R_mo_164129_R1_H2_R1_H3_R2

/-- Critical-corridor (a^(1/2) < x <= a^(3/5)) exact constant-jump plateau exits
    (d_next = d, d_next2 != d) with reduced state u > L^2, d * (4 * L) < q, and
    the factorial constant-jump bound, bounded by C * log_2 a. -/
def H1 : Prop :=
  ∃ S : ℕ, 1 ≤ S ∧ ∃ D : ℕ, 1 ≤ D ∧ ∃ K : ℕ, 1 ≤ K ∧ ∃ C : ℕ,
    ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
      ((Finset.range b).filter (fun k =>
        let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
        let x := iter k
        let L := Nat.log 2 a
        let d := a / (a % x) - a / x
        let d_next := a / (a % (a % x)) - a / (a % x)
        let d_next2 := a / (a % (a % (a % x))) - a / (a % (a % x))
        a < x ^ 2 ∧ x ^ 5 ≤ a ^ 3 ∧ x * (K * L ^ 2) < a ∧
          L ^ 2 < x / Nat.gcd a x ∧
          D < d ∧ d * (4 * L) < a / x ∧
          d_next = d ∧ d_next2 ≠ d ∧
          (a / x) ^ (S + 2) < 2 ^ (S + 2) * Nat.factorial (S + 1) * d ^ (S + 1) * a)).card ≤
      C * Nat.log 2 a

/-- Upper-regime (a^(3/5) < x < a / (K * L^2)) exact constant-jump plateau exits
    (d_next = d, d_next2 != d) with reduced state u > L^2, d * (4 * L) < q, and
    the factorial constant-jump bound, bounded by C * log_2 a. -/
def H2 : Prop :=
  ∃ S : ℕ, 1 ≤ S ∧ ∃ D : ℕ, 1 ≤ D ∧ ∃ K : ℕ, 1 ≤ K ∧ ∃ C : ℕ,
    ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
      ((Finset.range b).filter (fun k =>
        let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
        let x := iter k
        let L := Nat.log 2 a
        let d := a / (a % x) - a / x
        let d_next := a / (a % (a % x)) - a / (a % x)
        let d_next2 := a / (a % (a % (a % x))) - a / (a % (a % x))
        a ^ 3 < x ^ 5 ∧ x * (K * L ^ 2) < a ∧
          L ^ 2 < x / Nat.gcd a x ∧
          D < d ∧ d * (4 * L) < a / x ∧
          d_next = d ∧ d_next2 ≠ d ∧
          (a / x) ^ (S + 2) < 2 ^ (S + 2) * Nat.factorial (S + 1) * d ^ (S + 1) * a)).card ≤
      C * Nat.log 2 a

lemma pierce_gcd_dvd_next (a b k : ℕ)
    (hpos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] b)) :
    Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) ∣
      Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) := by
  rw [OMA.R_mo_164129_R1_H2_R1.pierceIter4_succ_of_pos a b k hpos]
  set x := ((fun y => if y = 0 then 0 else a % y)^[k] b)
  refine Nat.dvd_gcd (Nat.gcd_dvd_left a x) ?_
  have hdm : x * (a / x) + a % x = a := Nat.div_add_mod a x
  have hga : Nat.gcd a x ∣ x * (a / x) + a % x := by
    rw [hdm]; exact Nat.gcd_dvd_left a x
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a x) _)).mp hga

lemma pierce_reduced_step_lt (a b k : ℕ)
    (hpos1 : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + 1] b)) :
    ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) /
      Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) <
    ((fun y => if y = 0 then 0 else a % y)^[k] b) /
      Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
  have hpos0 : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
    lt_of_lt_of_le hpos1 (OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b k (k + 1) (by omega))
  have hlt_x : ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) <
      ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
    OMA.R_mo_164129_R1_H2_R1.pierceIter4_strict_dec_of_pos a b k (k + 1) (by omega) hpos1
  set x0 := ((fun y => if y = 0 then 0 else a % y)^[k] b)
  set x1 := ((fun y => if y = 0 then 0 else a % y)^[k + 1] b)
  set g0 := Nat.gcd a x0
  set g1 := Nat.gcd a x1
  have hg0_pos : 0 < g0 := Nat.gcd_pos_of_pos_right a hpos0
  have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_right a hpos1
  have hg_dvd : g0 ∣ g1 := pierce_gcd_dvd_next a b k hpos0
  have hg_le : g0 ≤ g1 := Nat.le_of_dvd hg1_pos hg_dvd
  have h1 : x1 / g1 ≤ x1 / g0 := Nat.div_le_div_left hg_le hg0_pos
  have hmul0 : g0 * (x0 / g0) = x0 := Nat.mul_div_cancel' (Nat.gcd_dvd_right a x0)
  have hmul1 : g0 * (x1 / g0) = x1 :=
    Nat.mul_div_cancel' (dvd_trans hg_dvd (Nat.gcd_dvd_right a x1))
  have h2 : x1 / g0 < x0 / g0 := by
    by_contra hge
    have hle : x0 / g0 ≤ x1 / g0 := by omega
    have : g0 * (x0 / g0) ≤ g0 * (x1 / g0) := Nat.mul_le_mul_left g0 hle
    omega
  omega

lemma pierce_reduced_strict_anti (a b i j : ℕ) (hij : i < j)
    (hposj : 0 < ((fun y => if y = 0 then 0 else a % y)^[j] b)) :
    ((fun y => if y = 0 then 0 else a % y)^[j] b) /
      Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[j] b) <
    ((fun y => if y = 0 then 0 else a % y)^[i] b) /
      Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[i] b) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
  induction t with
  | zero => exact pierce_reduced_step_lt a b i hposj
  | succ t ih =>
    have hpos_mid : 0 < ((fun y => if y = 0 then 0 else a % y)^[i + 1 + t] b) :=
      lt_of_lt_of_le hposj
        (OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b (i + 1 + t) (i + 1 + (t + 1)) (by omega))
    have h1 := pierce_reduced_step_lt a b (i + 1 + t) (by simpa [Nat.add_assoc] using hposj)
    have h2 := ih (by omega) hpos_mid
    exact lt_trans h1 h2

lemma pierce_reduced_antitone (a b i j : ℕ) (hij : i ≤ j) :
    ((fun y => if y = 0 then 0 else a % y)^[j] b) /
      Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[j] b) ≤
    ((fun y => if y = 0 then 0 else a % y)^[i] b) /
      Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[i] b) := by
  by_cases hj : ((fun y => if y = 0 then 0 else a % y)^[j] b) = 0
  · rw [hj, Nat.zero_div]; exact Nat.zero_le _
  · rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (pierce_reduced_strict_anti a b i j hlt (by omega))

lemma card_reduced_le_bound (a b V : ℕ) :
    ((Finset.range b).filter (fun k =>
      0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
        ((fun y => if y = 0 then 0 else a % y)^[k] b) /
          Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) ≤ V)).card ≤ V := by
  let S := (Finset.range b).filter (fun k =>
    0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
      ((fun y => if y = 0 then 0 else a % y)^[k] b) /
        Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) ≤ V)
  change S.card ≤ V
  have hinj : S.card ≤ (Finset.Icc 1 V).card := by
    refine Finset.card_le_card_of_injOn
      (fun k => ((fun y => if y = 0 then 0 else a % y)^[k] b) /
        Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b)) ?_ ?_
    · intro k hk
      simp only [Finset.mem_coe, S, Finset.mem_filter] at hk
      rcases hk with ⟨_, hx_pos, hu_le⟩
      have hg_pos : 0 < Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
        Nat.gcd_pos_of_pos_right a hx_pos
      have hg_le : Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) ≤
          ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
        Nat.le_of_dvd hx_pos (Nat.gcd_dvd_right a _)
      have hu_ge1 : 1 ≤ ((fun y => if y = 0 then 0 else a % y)^[k] b) /
          Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
        Nat.div_pos hg_le hg_pos
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hu_ge1, hu_le⟩)
    · intro i hi j hj heq
      simp only [Finset.mem_coe, S, Finset.mem_filter] at hi hj
      dsimp only at heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · have := pierce_reduced_strict_anti a b i j hij hj.2.1; omega
      · have := pierce_reduced_strict_anti a b j i hji hi.2.1; omega
  rw [Nat.card_Icc] at hinj
  omega

lemma card_cross_reduced_le_one (a b V : ℕ) :
    ((Finset.range b).filter (fun k =>
      V < ((fun y => if y = 0 then 0 else a % y)^[k] b) /
            Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
      ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) /
            Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) ≤ V)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hle := pierce_reduced_antitone a b (i + 1) j (by omega); omega
  · have hle := pierce_reduced_antitone a b (j + 1) i (by omega); omega

lemma card_term_zero_le_one (a b : ℕ) :
    ((Finset.range b).filter (fun r =>
      0 < ((fun y => if y = 0 then 0 else a % y)^[r] b) ∧
      ((fun y => if y = 0 then 0 else a % y)^[r + 1] b) = 0)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hle := OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b (i + 1) j (by omega); omega
  · have hle := OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b (j + 1) i (by omega); omega

lemma exists_first_not_pred (P : ℕ → Prop) [DecidablePred P] (N : ℕ)
    (h : ∃ j < N, ¬ P j) :
    ∃ j0 < N, ¬ P j0 ∧ ∀ j < j0, P j := by
  induction N with
  | zero => rcases h with ⟨j, hj, _⟩; omega
  | succ N ih =>
    by_cases hpre : ∃ j < N, ¬ P j
    · obtain ⟨j0, hj0, hnp, hall⟩ := ih hpre
      exact ⟨j0, by omega, hnp, hall⟩
    · push Not at hpre
      rcases h with ⟨j, hj, hnp⟩
      have hjN : j = N := by
        by_contra hne
        exact hnp (hpre j (by omega))
      subst hjN
      exact ⟨j, by omega, hnp, hpre⟩

lemma pierce_jump_mul_4L_lt_q (a x L : ℕ) (hL2 : 2 ≤ L)
    (hx0 : 0 < x) (hx1 : 0 < a % x) (hq2 : 2 ≤ a / x)
    (h0 : (x - a % x) * (8 * L) < x)
    (h1 : (a % x - a % (a % x)) * (8 * L) < a % x) :
    (a / (a % x) - a / x) * (4 * L) < a / x := by
  set x1 := a % x
  set q0 := a / x
  set q1 := a / x1
  set d := q1 - q0
  have hmod0 : x1 < x := Nat.mod_lt a hx0
  have hmod1 : a % x1 < x1 := Nat.mod_lt a hx1
  have hq01 : q0 < q1 := OMA.R_mo_164129_R1_H2_R1.pierce4_q_strict_inc_step a x hx0 hx1
  have heq : q0 * (x - x1) + (x1 - a % x1) = d * x1 := by
    have ha0 : q0 * x + x1 = a := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod a x
    have ha1 : q1 * x1 + a % x1 = a := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod a x1
    have hsub : q1 * x1 = q0 * x1 + d * x1 := by
      rw [← Nat.add_mul, show q0 + d = q1 by omega]
    have hmul : q0 * x = q0 * (x - x1) + q0 * x1 := by
      rw [← Nat.mul_add, show (x - x1) + x1 = x by omega]
    omega
  have h15x : 15 * x < 16 * x1 := by
    have h16 : (x - x1) * 16 ≤ (x - x1) * (8 * L) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hmain : d * (8 * L) * x1 < 2 * q0 * x1 := by
    have hscale : d * (8 * L) * x1 =
        q0 * ((x - x1) * (8 * L)) + (x1 - a % x1) * (8 * L) := by
      calc d * (8 * L) * x1 = (d * x1) * (8 * L) := by ring
        _ = (q0 * (x - x1) + (x1 - a % x1)) * (8 * L) := by rw [heq]
        _ = q0 * ((x - x1) * (8 * L)) + (x1 - a % x1) * (8 * L) := by ring
    have hlt1 : q0 * ((x - x1) * (8 * L)) < q0 * x :=
      Nat.mul_lt_mul_of_pos_left h0 (by omega)
    have hlt2 : d * (8 * L) * x1 < q0 * x + x1 := by omega
    have hmul15 : 15 * (q0 * x + x1) < 15 * (2 * q0 * x1) := by
      have hq15 : 15 * (q0 * x) < 16 * (q0 * x1) := by
        have := Nat.mul_lt_mul_of_pos_left h15x (by omega : 0 < q0)
        linarith
      nlinarith
    omega
  have hlt8 : d * (8 * L) < 2 * q0 := Nat.lt_of_mul_lt_mul_right hmain
  have hrew : d * (8 * L) = 2 * (d * (4 * L)) := by ring
  omega

/-- Theorem A (Universal Variable-Order Constant-Jump Cap):
    For every a >= 4 (L = Nat.log 2 a >= 2) and every positive Pierce state x_k with
    2 * x_k < a, no constant-jump plateau (d >= 1) can survive 2 * L + 1 positive steps. -/
lemma pierce_no_const_jump_log_plateau (a b k d : ℕ) (ha : 4 ≤ a) (hd : 1 ≤ d)
    (hxk_half : ((fun y => if y = 0 then 0 else a % y)^[k] b) * 2 < a)
    (hpos : ∀ j ≤ 2 * Nat.log 2 a + 1, 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) :
    ¬ (∀ j < 2 * Nat.log 2 a + 1,
      a / ((fun y => if y = 0 then 0 else a % y)^[k + j + 1] b) -
        a / ((fun y => if y = 0 then 0 else a % y)^[k + j] b) = d) := by
  intro hconst
  set iter : ℕ → ℕ := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  set L := Nat.log 2 a
  set x0 := iter k
  have hxk_half' : x0 * 2 < a := hxk_half
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this; exact this
  have hx0_pos : 0 < x0 := hpos 0 (by omega)
  have hq0_pos : 0 < a / x0 := Nat.div_pos (by omega) hx0_pos
  have hx_pos' : ∀ j, j ≤ 2 * L + 1 → 0 < ((fun y => if y = 0 then 0 else a % y)^[j] x0) := by
    intro j hj
    rw [← OMA.R_mo_164129_R1_H2_R1.pierceIter4_add a b k j]
    exact hpos j hj
  have hd_eq' : ∀ j, j < 2 * L + 1 →
      a / ((fun y => if y = 0 then 0 else a % y)^[j + 1] x0) -
        a / ((fun y => if y = 0 then 0 else a % y)^[j] x0) = d := by
    intro j hj
    rw [← OMA.R_mo_164129_R1_H2_R1.pierceIter4_add a b k (j + 1),
        ← OMA.R_mo_164129_R1_H2_R1.pierceIter4_add a b k j,
        show k + (j + 1) = k + j + 1 by omega]
    exact hconst j hj
  have hcj := (OMA.R_mo_164129_R1_H2_R1.pierce_const_jump_q_pow_lt
    a x0 d L (by omega) hd hq0_pos hx_pos' hd_eq').2
  have ha_lt : a < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
  have hpow : 2 ^ (L + 1) = 2 ^ L * 2 := by ring
  omega

lemma const_jump_q_add_eq (a b k d N : ℕ)
    (hpos : ∀ j ≤ N, 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b))
    (hconst : ∀ j < N,
      a / ((fun y => if y = 0 then 0 else a % y)^[k + j + 1] b) -
        a / ((fun y => if y = 0 then 0 else a % y)^[k + j] b) = d) :
    ∀ j ≤ N,
      a / ((fun y => if y = 0 then 0 else a % y)^[k + j] b) =
        a / ((fun y => if y = 0 then 0 else a % y)^[k] b) + j * d := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    have hjp : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := hpos j (by omega)
    have hjp1 : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j + 1] b) := hpos (j + 1) hj
    have hstep : ((fun y => if y = 0 then 0 else a % y)^[k + j + 1] b) =
        a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b) :=
      OMA.R_mo_164129_R1_H2_R1.pierceIter4_succ_of_pos a b (k + j) hjp
    have hq_inc : a / ((fun y => if y = 0 then 0 else a % y)^[k + j] b) <
        a / ((fun y => if y = 0 then 0 else a % y)^[k + j + 1] b) := by
      rw [hstep]
      exact OMA.R_mo_164129_R1_H2_R1.pierce4_q_strict_inc_step a _ hjp (hstep ▸ hjp1)
    have hd_j := hconst j (by omega)
    rw [show k + (j + 1) = k + j + 1 by omega, Nat.succ_mul]
    omega

lemma const_jump_bound_mono (q d a s1 s2 : ℕ) (_hd : 0 < d) (h12 : s1 ≤ s2)
    (hq_ge : 2 * (s2 + 1) * d ≤ q)
    (hbound : q ^ (s2 + 2) < 2 ^ (s2 + 2) * Nat.factorial (s2 + 1) * d ^ (s2 + 1) * a) :
    q ^ (s1 + 2) < 2 ^ (s1 + 2) * Nat.factorial (s1 + 1) * d ^ (s1 + 1) * a := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction t with
  | zero => simpa using hbound
  | succ t ih =>
    apply ih (by omega)
      (le_trans (Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 (by omega))) hq_ge)
    set s := s1 + t
    have hstep_le : 2 * (s + 2) * d ≤ q := by
      have : s + 2 ≤ s1 + (t + 1) + 1 := by omega
      exact le_trans (Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 this)) hq_ge
    have hlhs : 2 * (s + 2) * d * q ^ (s + 2) ≤ q ^ (s + 3) := by
      calc 2 * (s + 2) * d * q ^ (s + 2)
          ≤ q * q ^ (s + 2) := Nat.mul_le_mul_right (q ^ (s + 2)) hstep_le
        _ = q ^ (s + 3) := by ring
    have hrhs : 2 ^ (s + 3) * Nat.factorial (s + 2) * d ^ (s + 2) * a =
        2 * (s + 2) * d * (2 ^ (s + 2) * Nat.factorial (s + 1) * d ^ (s + 1) * a) := by
      rw [show s + 2 = (s + 1) + 1 by omega, Nat.factorial_succ,
          show s + 3 = (s + 2) + 1 by omega, pow_succ', pow_succ']
      ring
    have hlt : 2 * (s + 2) * d * q ^ (s + 2) <
        2 * (s + 2) * d * (2 ^ (s + 2) * Nat.factorial (s + 1) * d ^ (s + 1) * a) := by
      have hb' : q ^ (s + 3) < 2 ^ (s + 3) * Nat.factorial (s + 2) * d ^ (s + 2) * a := by
        simpa [s, Nat.add_assoc] using hbound
      exact lt_of_le_of_lt hlhs (hrhs ▸ hb')
    exact Nat.lt_of_mul_lt_mul_left hlt

theorem main : H1 → H2 → OMA.R_mo_164129_R1_H2_R1.H3 := by
  intro hH1 hH2
  obtain ⟨S1, hS1, D1, hD1, K1, hK1, C1, hC1⟩ := hH1
  obtain ⟨S2, hS2, D2, hD2, K2, hK2, C2, hC2⟩ := hH2
  set S := max S1 S2
  set D := max D1 D2
  set K := max (max K1 K2) 8
  have hS1' : 1 ≤ S := le_trans hS1 (le_max_left S1 S2)
  have hD1' : 1 ≤ D := le_trans hD1 (le_max_left D1 D2)
  have hK8 : 8 ≤ K := le_max_right _ _
  have hK1' : 1 ≤ K := by omega
  have hK_ge1 : K1 ≤ K := le_trans (le_max_left K1 K2) (le_max_left _ _)
  have hK_ge2 : K2 ≤ K := le_trans (le_max_right K1 K2) (le_max_left _ _)
  refine ⟨S, hS1', D, hD1', K, hK1', 2, by omega, 3 * C1 + 3 * C2 + 10 + 2 ^ (S + 2), ?_⟩
  intro a b ha hb1 hba
  set iter : ℕ → ℕ := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  set L := Nat.log 2 a
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this; exact this
  have hLsq1 : 1 ≤ L ^ 2 := by nlinarith only [hL2]
  let Target := (Finset.range b).filter (fun k =>
    let x := iter k
    let d := a / (a % x) - a / x
    let d_next := a / (a % (a % x)) - a / (a % x)
    a < x ^ 2 ∧ x * (K * L ^ 2) < a ∧
      (∀ j < 2, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      D < d ∧ d_next = d ∧
      (a / x) ^ (S + 2) < Nat.factorial (S + 1) * d ^ (S + 1) * a)
  change Target.card ≤ (3 * C1 + 3 * C2 + 10 + 2 ^ (S + 2)) * L ^ 2
  by_cases hLsmall : 2 * L < S + 1
  · have ha_lt : a < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
    have hpow_le : 2 ^ (L + 1) ≤ 2 ^ (S + 2) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    have hcard_le_b : Target.card ≤ b := by
      have := Finset.card_filter_le (Finset.range b) (fun k =>
        let x := iter k
        let d := a / (a % x) - a / x
        let d_next := a / (a % (a % x)) - a / (a % x)
        a < x ^ 2 ∧ x * (K * L ^ 2) < a ∧
          (∀ j < 2, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          D < d ∧ d_next = d ∧
          (a / x) ^ (S + 2) < Nat.factorial (S + 1) * d ^ (S + 1) * a)
      rw [Finset.card_range] at this
      exact this
    have hle1 : 2 ^ (S + 2) ≤ (3 * C1 + 3 * C2 + 10 + 2 ^ (S + 2)) * L ^ 2 := by
      have : 2 ^ (S + 2) * 1 ≤ (3 * C1 + 3 * C2 + 10 + 2 ^ (S + 2)) * L ^ 2 :=
        Nat.mul_le_mul (by omega) hLsq1
      omega
    omega
  · push Not at hLsmall
    let ExitCrit := (Finset.range b).filter (fun m =>
      let x := iter m
      let d := a / (a % x) - a / x
      let d_next := a / (a % (a % x)) - a / (a % x)
      let d_next2 := a / (a % (a % (a % x))) - a / (a % (a % x))
      a < x ^ 2 ∧ x ^ 5 ≤ a ^ 3 ∧ x * (K1 * L ^ 2) < a ∧
        L ^ 2 < x / Nat.gcd a x ∧
        D1 < d ∧ d * (4 * L) < a / x ∧
        d_next = d ∧ d_next2 ≠ d ∧
        (a / x) ^ (S1 + 2) < 2 ^ (S1 + 2) * Nat.factorial (S1 + 1) * d ^ (S1 + 1) * a)
    let ExitUpper := (Finset.range b).filter (fun m =>
      let x := iter m
      let d := a / (a % x) - a / x
      let d_next := a / (a % (a % x)) - a / (a % x)
      let d_next2 := a / (a % (a % (a % x))) - a / (a % (a % x))
      a ^ 3 < x ^ 5 ∧ x * (K2 * L ^ 2) < a ∧
        L ^ 2 < x / Nat.gcd a x ∧
        D2 < d ∧ d * (4 * L) < a / x ∧
        d_next = d ∧ d_next2 ≠ d ∧
        (a / x) ^ (S2 + 2) < 2 ^ (S2 + 2) * Nat.factorial (S2 + 1) * d ^ (S2 + 1) * a)
    let BadLowU := (Finset.range b).filter (fun k =>
      0 < iter k ∧ iter k / Nat.gcd a (iter k) ≤ L ^ 2)
    let CrossSq := (Finset.range b).filter (fun r =>
      a < (iter r) ^ 2 ∧ (iter (r + 1)) ^ 2 ≤ a)
    let CrossU := (Finset.range b).filter (fun r =>
      L ^ 2 < iter r / Nat.gcd a (iter r) ∧
        iter (r + 1) / Nat.gcd a (iter (r + 1)) ≤ L ^ 2)
    let TermZero := (Finset.range b).filter (fun r =>
      0 < iter r ∧ iter (r + 1) = 0)
    let GoodTarget := Target.filter (fun k => L ^ 2 < iter k / Nat.gcd a (iter k))
    have hEC_le : ExitCrit.card ≤ C1 * L := hC1 a b ha hb1 hba
    have hEU_le : ExitUpper.card ≤ C2 * L := hC2 a b ha hb1 hba
    have hBadLowU_le : BadLowU.card ≤ L ^ 2 := card_reduced_le_bound a b (L ^ 2)
    have hCrossSq_le : CrossSq.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro i hi j hj
      simp only [CrossSq, Finset.mem_filter, Finset.mem_range] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · have hle : (iter j) ^ 2 ≤ (iter (i + 1)) ^ 2 := Nat.pow_le_pow_left
          (OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b (i + 1) j (by omega)) 2
        omega
      · have hle : (iter i) ^ 2 ≤ (iter (j + 1)) ^ 2 := Nat.pow_le_pow_left
          (OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b (j + 1) i (by omega)) 2
        omega
    have hCrossU_le : CrossU.card ≤ 1 := card_cross_reduced_le_one a b (L ^ 2)
    have hTermZero_le : TermZero.card ≤ 1 := card_term_zero_le_one a b
    have hgood_sub : GoodTarget ⊆ (Finset.range (2 * L + 1)).biUnion (fun t =>
        (ExitCrit ∪ ExitUpper ∪ CrossSq ∪ CrossU ∪ TermZero).image (fun e => e - t)) := by
      intro k hk
      simp only [GoodTarget, Target, Finset.mem_filter, Finset.mem_range] at hk
      rcases hk with ⟨⟨_, hx2, hxKL2, hwin, hdD, hdeq, hqpow⟩, huL⟩
      have hxk_pos : 0 < iter k := by
        by_contra h0
        have hz : iter k = 0 := by omega
        simp [hz] at hx2
      set x0 := iter k
      set d := a / (a % x0) - a / x0
      have hd1 : 1 ≤ d := by omega
      have hKL2_ge : 2 ≤ K * L ^ 2 := by nlinarith only [hK8, hL2]
      have hx_half : x0 * 2 < a := by
        have : x0 * 2 ≤ x0 * (K * L ^ 2) := Nat.mul_le_mul_left x0 hKL2_ge
        omega
      by_cases hall_pos : ∀ j ≤ 2 * L + 1, 0 < iter (k + j)
      · have hnot_all : ¬ (∀ j < 2 * L + 1, a / iter (k + j + 1) - a / iter (k + j) = d) :=
          pierce_no_const_jump_log_plateau a b k d ha hd1 hx_half hall_pos
        push Not at hnot_all
        obtain ⟨j_ex, hj_ex_lt, hj_ex_ne⟩ := hnot_all
        obtain ⟨j0, hj0_lt, hj0_ne, hj0_min⟩ :=
          exists_first_not_pred (fun j => a / iter (k + j + 1) - a / iter (k + j) = d)
            (2 * L + 1) ⟨j_ex, hj_ex_lt, hj_ex_ne⟩
        have hstep_k1 : iter (k + 1) = a % x0 :=
          OMA.R_mo_164129_R1_H2_R1.pierceIter4_succ_of_pos a b k hxk_pos
        have hk1_pos : 0 < iter (k + 1) := hall_pos 1 (by omega)
        have hstep_k2 : iter (k + 2) = a % (a % x0) := by
          have h1 : iter (k + 2) = a % iter (k + 1) := by
            dsimp only [iter]
            rw [show k + 2 = (k + 1) + 1 by omega]
            exact OMA.R_mo_164129_R1_H2_R1.pierceIter4_succ_of_pos a b (k + 1) hk1_pos
          rw [h1, hstep_k1]
        have hj0_ge2 : 2 ≤ j0 := by
          by_contra hlt2
          have hj01 : j0 = 0 ∨ j0 = 1 := by omega
          rcases hj01 with rfl | rfl
          · simp only [Nat.add_zero] at hj0_ne
            rw [hstep_k1] at hj0_ne
            exact hj0_ne rfl
          · rw [show k + 1 + 1 = k + 2 by omega, hstep_k2, hstep_k1] at hj0_ne
            exact hj0_ne hdeq
        have hwin0 : (x0 - a % x0) * (8 * L) < x0 := by
          have h0 : (x0 - a % x0) * (K * L) < x0 := by simpa [x0] using hwin 0 (by omega)
          have hle : (x0 - a % x0) * (8 * L) ≤ (x0 - a % x0) * (K * L) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L hK8)
          omega
        have hwin1 : (a % x0 - a % (a % x0)) * (8 * L) < a % x0 := by
          have h1 : (iter (k + 1) - a % iter (k + 1)) * (K * L) < iter (k + 1) := hwin 1 (by omega)
          rw [hstep_k1] at h1
          have hle : (a % x0 - a % (a % x0)) * (8 * L) ≤ (a % x0 - a % (a % x0)) * (K * L) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L hK8)
          omega
        have hq0_ge2 : 2 ≤ a / x0 := (Nat.le_div_iff_mul_le hxk_pos).mpr (by omega)
        have hd4L_lt_q0 : d * (4 * L) < a / x0 :=
          pierce_jump_mul_4L_lt_q a x0 L hL2 hxk_pos (hstep_k1 ▸ hk1_pos) hq0_ge2 hwin0 hwin1
        set t := j0 - 2
        have ht_lt : t < 2 * L := by omega
        set m := k + t
        have hm_pos : 0 < iter m := hall_pos t (by omega)
        have hm1_pos : 0 < iter (m + 1) := hall_pos (t + 1) (by omega)
        have hm2_pos : 0 < iter (m + 2) := hall_pos (t + 2) (by omega)
        have hm_lt_b : m < b := by
          have hle : iter m + m ≤ b :=
            OMA.R_mo_164129_R1_H2_R1.pierceIter4_add_le_b a b m hm_pos
          omega
        have hstep_m1 : iter (m + 1) = a % iter m :=
          OMA.R_mo_164129_R1_H2_R1.pierceIter4_succ_of_pos a b m hm_pos
        have hstep_m2 : iter (m + 2) = a % (a % iter m) := by
          have h1 : iter (m + 2) = a % iter (m + 1) := by
            dsimp only [iter]
            rw [show m + 2 = (m + 1) + 1 by omega]
            exact OMA.R_mo_164129_R1_H2_R1.pierceIter4_succ_of_pos a b (m + 1) hm1_pos
          rw [h1, hstep_m1]
        have hstep_m3 : iter (m + 3) = a % (a % (a % iter m)) := by
          have h1 : iter (m + 3) = a % iter (m + 2) := by
            dsimp only [iter]
            rw [show m + 3 = (m + 2) + 1 by omega]
            exact OMA.R_mo_164129_R1_H2_R1.pierceIter4_succ_of_pos a b (m + 2) hm2_pos
          rw [h1, hstep_m2]
        by_cases hxm2 : a < (iter m) ^ 2
        · by_cases hu_m : L ^ 2 < iter m / Nat.gcd a (iter m)
          · have hdm0 : a / (a % iter m) - a / iter m = d := by
              have h := hj0_min t (by omega)
              rw [show k + t + 1 = m + 1 by omega, hstep_m1] at h
              exact h
            have hdm1 : a / (a % (a % iter m)) - a / (a % iter m) = d := by
              have h := hj0_min (t + 1) (by omega)
              rw [show k + (t + 1) + 1 = m + 2 by omega, show k + (t + 1) = m + 1 by omega,
                  hstep_m2, hstep_m1] at h
              exact h
            have hdm2 : a / (a % (a % (a % iter m))) - a / (a % (a % iter m)) ≠ d := by
              have h := hj0_ne
              rw [show k + j0 + 1 = m + 3 by omega, show k + j0 = m + 2 by omega,
                  hstep_m3, hstep_m2] at h
              exact h
            have hqm_eq : a / iter m = a / x0 + t * d :=
              const_jump_q_add_eq a b k d j0 (fun j hj => hall_pos j (by omega)) hj0_min t (by omega)
            have hqm_lt2 : a / iter m < 2 * (a / x0) := by
              have htd : t * d ≤ d * (4 * L) := by
                rw [Nat.mul_comm t d]
                exact Nat.mul_le_mul_left d (by omega)
              omega
            have hd4L_lt_qm : d * (4 * L) < a / iter m := by omega
            have hqm_pow_S : (a / iter m) ^ (S + 2) <
                2 ^ (S + 2) * Nat.factorial (S + 1) * d ^ (S + 1) * a := by
              have hpow : (a / iter m) ^ (S + 2) < (2 * (a / x0)) ^ (S + 2) :=
                Nat.pow_lt_pow_left hqm_lt2 (by omega)
              calc (a / iter m) ^ (S + 2)
                  < (2 * (a / x0)) ^ (S + 2) := hpow
                _ = 2 ^ (S + 2) * (a / x0) ^ (S + 2) := by rw [mul_pow]
                _ < 2 ^ (S + 2) * (Nat.factorial (S + 1) * d ^ (S + 1) * a) :=
                    Nat.mul_lt_mul_of_pos_left hqpow (by positivity)
                _ = 2 ^ (S + 2) * Nat.factorial (S + 1) * d ^ (S + 1) * a := by ring
            have hqm_ge : 2 * (S + 1) * d ≤ a / iter m := by
              have h1 : 2 * (S + 1) * d ≤ d * (4 * L) := by
                have h2 : 2 * (S + 1) ≤ 4 * L := by omega
                calc 2 * (S + 1) * d = d * (2 * (S + 1)) := by ring
                  _ ≤ d * (4 * L) := Nat.mul_le_mul_left d h2
              omega
            have hxm_le_xk : iter m ≤ x0 :=
              OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b k m (by omega)
            rw [Finset.mem_biUnion]
            refine ⟨t, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨m, ?_, by omega⟩⟩
            by_cases hx5 : (iter m) ^ 5 ≤ a ^ 3
            · have hq1 := const_jump_bound_mono (a / iter m) d a S1 S (by omega)
                (le_max_left S1 S2) hqm_ge hqm_pow_S
              have hxmKL1 : iter m * (K1 * L ^ 2) < a := by
                have h1 : iter m * (K1 * L ^ 2) ≤ x0 * (K * L ^ 2) :=
                  Nat.mul_le_mul hxm_le_xk (Nat.mul_le_mul_right (L ^ 2) hK_ge1)
                omega
              refine Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt_b, hxm2, hx5, hxmKL1, hu_m,
                    by rw [hdm0]; exact lt_of_le_of_lt (le_max_left D1 D2) hdD,
                    by rw [hdm0]; exact hd4L_lt_qm,
                    by rw [hdm0]; exact hdm1, by rw [hdm0]; exact hdm2,
                    by rw [hdm0]; exact hq1⟩))))
            · push Not at hx5
              have hq2 := const_jump_bound_mono (a / iter m) d a S2 S (by omega)
                (le_max_right S1 S2) hqm_ge hqm_pow_S
              have hxmKL2 : iter m * (K2 * L ^ 2) < a := by
                have h1 : iter m * (K2 * L ^ 2) ≤ x0 * (K * L ^ 2) :=
                  Nat.mul_le_mul hxm_le_xk (Nat.mul_le_mul_right (L ^ 2) hK_ge2)
                omega
              refine Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt_b, hx5, hxmKL2, hu_m,
                    by rw [hdm0]; exact lt_of_le_of_lt (le_max_right D1 D2) hdD,
                    by rw [hdm0]; exact hd4L_lt_qm,
                    by rw [hdm0]; exact hdm1, by rw [hdm0]; exact hdm2,
                    by rw [hdm0]; exact hq2⟩))))
          · push Not at hu_m
            obtain ⟨j1, hj1_lt, hj1_le, hj1_min⟩ :=
              exists_first_not_pred (fun j => L ^ 2 < iter (k + j) / Nat.gcd a (iter (k + j)))
                (t + 1) ⟨t, by omega, by simpa [m] using Nat.not_lt.mpr hu_m⟩
            have hj1_pos : 1 ≤ j1 := by
              by_contra h0
              have hz : j1 = 0 := by omega
              subst hz; exact hj1_le (by simpa [x0] using huL)
            set r := j1 - 1
            have hkr_pos : 0 < iter (k + r) := hall_pos r (by omega)
            have hkr_lt_b : k + r < b := by
              have hle : iter (k + r) + (k + r) ≤ b :=
                OMA.R_mo_164129_R1_H2_R1.pierceIter4_add_le_b a b (k + r) hkr_pos
              omega
            rw [Finset.mem_biUnion]
            refine ⟨r, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨k + r, ?_, by omega⟩⟩
            refine Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkr_lt_b, hj1_min r (by omega), ?_⟩))
            rw [show k + r + 1 = k + j1 by omega]
            exact Nat.not_lt.mp hj1_le
        · push Not at hxm2
          obtain ⟨j1, hj1_lt, hj1_le, hj1_min⟩ :=
            exists_first_not_pred (fun j => a < (iter (k + j)) ^ 2)
              (t + 1) ⟨t, by omega, by simpa [m] using Nat.not_lt.mpr hxm2⟩
          have hj1_pos : 1 ≤ j1 := by
            by_contra h0
            have hz : j1 = 0 := by omega
            subst hz; exact hj1_le (by simpa [x0] using hx2)
          set r := j1 - 1
          have hkr_pos : 0 < iter (k + r) := hall_pos r (by omega)
          have hkr_lt_b : k + r < b := by
            have hle : iter (k + r) + (k + r) ≤ b :=
              OMA.R_mo_164129_R1_H2_R1.pierceIter4_add_le_b a b (k + r) hkr_pos
            omega
          rw [Finset.mem_biUnion]
          refine ⟨r, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨k + r, ?_, by omega⟩⟩
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkr_lt_b, hj1_min r (by omega), ?_⟩)))
          rw [show k + r + 1 = k + j1 by omega]
          exact Nat.not_lt.mp hj1_le
      · push Not at hall_pos
        obtain ⟨j_z, hj_z_le, hj_z_0⟩ := hall_pos
        obtain ⟨j1, hj1_lt, hj1_0, hj1_min⟩ :=
          exists_first_not_pred (fun j => 0 < iter (k + j)) (2 * L + 2)
            ⟨j_z, by omega, by omega⟩
        have hj1_pos : 1 ≤ j1 := by
          by_contra h0
          have hz : j1 = 0 := by omega
          subst hz; exact hj1_0 (by simpa using hxk_pos)
        set r := j1 - 1
        have hkr_pos : 0 < iter (k + r) := hj1_min r (by omega)
        have hkr_lt_b : k + r < b := by
          have hle : iter (k + r) + (k + r) ≤ b :=
            OMA.R_mo_164129_R1_H2_R1.pierceIter4_add_le_b a b (k + r) hkr_pos
          omega
        rw [Finset.mem_biUnion]
        refine ⟨r, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨k + r, ?_, by omega⟩⟩
        refine Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkr_lt_b, hkr_pos, ?_⟩)
        rw [show k + r + 1 = k + j1 by omega]
        omega
    have hgood_le : GoodTarget.card ≤ (3 * C1 + 3 * C2 + 9) * L ^ 2 := by
      have hunion_le : (ExitCrit ∪ ExitUpper ∪ CrossSq ∪ CrossU ∪ TermZero).card ≤
          C1 * L + C2 * L + 3 := by
        have h1 := Finset.card_union_le (ExitCrit ∪ ExitUpper ∪ CrossSq ∪ CrossU) TermZero
        have h2 := Finset.card_union_le (ExitCrit ∪ ExitUpper ∪ CrossSq) CrossU
        have h3 := Finset.card_union_le (ExitCrit ∪ ExitUpper) CrossSq
        have h4 := Finset.card_union_le ExitCrit ExitUpper
        omega
      have hcard_bi : GoodTarget.card ≤
          (2 * L + 1) * (ExitCrit ∪ ExitUpper ∪ CrossSq ∪ CrossU ∪ TermZero).card := by
        calc GoodTarget.card
            ≤ ((Finset.range (2 * L + 1)).biUnion (fun t =>
                (ExitCrit ∪ ExitUpper ∪ CrossSq ∪ CrossU ∪ TermZero).image (fun e => e - t))).card :=
              Finset.card_le_card hgood_sub
          _ ≤ ∑ t ∈ Finset.range (2 * L + 1),
                ((ExitCrit ∪ ExitUpper ∪ CrossSq ∪ CrossU ∪ TermZero).image (fun e => e - t)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _t ∈ Finset.range (2 * L + 1),
                (ExitCrit ∪ ExitUpper ∪ CrossSq ∪ CrossU ∪ TermZero).card :=
              Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
          _ = (2 * L + 1) * (ExitCrit ∪ ExitUpper ∪ CrossSq ∪ CrossU ∪ TermZero).card := by
              rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      have h2L1_le : 2 * L + 1 ≤ 3 * L := by omega
      have h3_le : 3 ≤ 3 * L := by omega
      have hbound : (2 * L + 1) * (C1 * L + C2 * L + 3) ≤ (3 * C1 + 3 * C2 + 9) * L ^ 2 := by
        have hstep1 : (2 * L + 1) * (C1 * L + C2 * L + 3) ≤ (3 * L) * (C1 * L + C2 * L + 3 * L) :=
          Nat.mul_le_mul h2L1_le (by omega)
        have hrew : (3 * L) * (C1 * L + C2 * L + 3 * L) = (3 * C1 + 3 * C2 + 9) * L ^ 2 := by ring
        omega
      exact le_trans hcard_bi (le_trans (Nat.mul_le_mul_left (2 * L + 1) hunion_le) hbound)
    have hcover : Target ⊆ GoodTarget ∪ BadLowU := by
      intro k hk
      by_cases hu : L ^ 2 < iter k / Nat.gcd a (iter k)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, hu⟩)
      · push Not at hu
        have hk' := hk
        simp only [Target, Finset.mem_filter, Finset.mem_range] at hk'
        have hxk_pos : 0 < iter k := by
          by_contra h0
          have hz : iter k = 0 := by omega
          have hx2 := hk'.2.1
          simp [hz] at hx2
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk'.1, hxk_pos, hu⟩)
    have htot := Finset.card_le_card hcover
    have hu1 := Finset.card_union_le GoodTarget BadLowU
    have hrew : (3 * C1 + 3 * C2 + 10 + 2 ^ (S + 2)) * L ^ 2 =
        (3 * C1 + 3 * C2 + 9) * L ^ 2 + L ^ 2 + 2 ^ (S + 2) * L ^ 2 := by ring
    omega

end OMA.R_mo_164129_R1_H2_R1_H3_R2
