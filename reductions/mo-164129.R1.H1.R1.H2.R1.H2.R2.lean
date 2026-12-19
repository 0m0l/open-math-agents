import OMAReductions.R_mo_164129_R1_H1_R1_H2_R1

-- Reduction mo-164129.R1.H1.R1.H2.R1.H2.R2 of step mo-164129.R1.H1.R1.H2.R1.H2
-- Credit: @MatthewTomas
-- Unconditionally proves Theorem B (Universal Variable-Order Constant-Drop Cap) and
-- eliminates ALL persistent constant-drop plateaus completely:
--   1. Variable-Order Constant-Drop Cap (Theorem B): For every a >= 4 (L = Nat.log 2 a >= 2)
--      and every positive Pierce state x_k < a with h_k * (8 * L) < x_k, no constant-drop
--      plateau can last L + 1 steps: ¬ (∀ j ≤ L, drop (k + j) = h_k).
--      (Proved unconditionally by invoking pierce_const_drop_x_pow_lt at variable order S = L.)
--   2. Exact Zero-Residual Plateau Elimination: Every constant-drop step k (with u_k > L^2)
--      charges within distance t < L to a unique exact plateau-exit tail m = k + t
--      (h_m = h, h_{m+1} = h, h_{m+2} != h), automatically preserving gcd(a, x_m) = gcd(a, x_k),
--      reduced coprimality, equal-drop product divisibility x_m*(x_m - h) | gcd(a,x_m)*(a+h),
--      two-step tiny drops, and the S-step factorial-GCD envelope (no long-plateau branch needed).
--   3. Factorial-GCD Order Monotonicity & Geometric Split at x = a^(1/4):
--      H1: Upper-band huge-GCD plateau exits (a^(1/4) < x <= a^(1/3), S >= 4 forcing large gcd), <= C * L.
--      H2: Lower-band plateau exits (x <= a^(1/4)), <= C * L.

namespace OMA.R_mo_164129_R1_H1_R1_H2_R1_H2_R2

/-- Upper-band (a^(1/4) < x <= a^(1/3)) exact constant-drop plateau exits (h_next = h, h_next2 != h)
    with S >= 4 factorial-GCD envelope (forcing large gcd(a, x)), reduced state u > L^2,
    coprime reduced state and drop, and equal-drop product divisibility, bounded by C * log_2 a. -/
def H1 : Prop :=
  ∃ S : ℕ, 4 ≤ S ∧ ∃ H : ℕ, 1 ≤ H ∧ ∃ K : ℕ, 1 ≤ K ∧ ∃ C : ℕ,
    ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
      ((Finset.range b).filter (fun k =>
        let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
        let x := iter k
        let L := Nat.log 2 a
        let h := x - a % x
        let h_next := a % x - a % (a % x)
        let h_next2 := a % (a % x) - a % (a % (a % x))
        L ^ 2 < x / Nat.gcd a x ∧ a < x ^ 4 ∧ x ^ 3 ≤ a ∧
          h * (K * L) < x ∧ h_next * (K * L) < a % x ∧
          H < h ∧ h_next = h ∧ h_next2 ≠ h ∧
          Nat.Coprime (x / Nat.gcd a x) (h / Nat.gcd a x) ∧
          x * (x - h) ∣ Nat.gcd a x * (a + h) ∧
          x ^ (S + 1) < 2 ^ (S + 1) * Nat.factorial S * (Nat.gcd a x) ^ S * (a + h))).card ≤
      C * Nat.log 2 a

/-- Lower-band (x <= a^(1/4)) exact constant-drop plateau exits (h_next = h, h_next2 != h)
    with S-step factorial-GCD envelope, reduced state u > L^2, coprime reduced state and drop,
    and equal-drop product divisibility, bounded by C * log_2 a. -/
def H2 : Prop :=
  ∃ S : ℕ, 1 ≤ S ∧ ∃ H : ℕ, 1 ≤ H ∧ ∃ K : ℕ, 1 ≤ K ∧ ∃ C : ℕ,
    ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
      ((Finset.range b).filter (fun k =>
        let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
        let x := iter k
        let L := Nat.log 2 a
        let h := x - a % x
        let h_next := a % x - a % (a % x)
        let h_next2 := a % (a % x) - a % (a % (a % x))
        L ^ 2 < x / Nat.gcd a x ∧ x ^ 4 ≤ a ∧
          h * (K * L) < x ∧ h_next * (K * L) < a % x ∧
          H < h ∧ h_next = h ∧ h_next2 ≠ h ∧
          Nat.Coprime (x / Nat.gcd a x) (h / Nat.gcd a x) ∧
          x * (x - h) ∣ Nat.gcd a x * (a + h) ∧
          x ^ (S + 1) < 2 ^ (S + 1) * Nat.factorial S * (Nat.gcd a x) ^ S * (a + h))).card ≤
      C * Nat.log 2 a

lemma pierce_dvd_add_drop (a x : ℕ) (hx : 0 < x) :
    x ∣ (a + (x - a % x)) := by
  have hmod : a % x < x := Nat.mod_lt a hx
  have hdm : x * (a / x) + a % x = a := Nat.div_add_mod a x
  refine ⟨a / x + 1, ?_⟩
  rw [Nat.mul_add, mul_one]
  omega

lemma pierce_gcd_eq_drop (a x : ℕ) (hx : 0 < x) :
    Nat.gcd a x = Nat.gcd x (x - a % x) := by
  have hmod : a % x < x := Nat.mod_lt a hx
  have hdm : x * (a / x) + a % x = a := Nat.div_add_mod a x
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_right a x) ?_
    have hga : Nat.gcd a x ∣ x * (a / x) + a % x := by
      rw [hdm]; exact Nat.gcd_dvd_left a x
    have hgx : Nat.gcd a x ∣ x := Nat.gcd_dvd_right a x
    have hgmod : Nat.gcd a x ∣ a % x := (Nat.dvd_add_right (dvd_mul_of_dvd_left hgx _)).mp hga
    exact Nat.dvd_sub hgx hgmod
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_left x (x - a % x))
    have hgx : Nat.gcd x (x - a % x) ∣ x := Nat.gcd_dvd_left x (x - a % x)
    have hgh : Nat.gcd x (x - a % x) ∣ (x - a % x) := Nat.gcd_dvd_right x (x - a % x)
    have hmod_eq : x = (x - a % x) + a % x := by omega
    have hgmod : Nat.gcd x (x - a % x) ∣ a % x := (Nat.dvd_add_right hgh).mp (hmod_eq ▸ hgx)
    have hd : Nat.gcd x (x - a % x) ∣ x * (a / x) + a % x :=
      dvd_add (dvd_mul_of_dvd_left hgx _) hgmod
    rwa [hdm] at hd

lemma pierce_coprime_reduced (a x : ℕ) (hx : 0 < x) :
    Nat.Coprime (x / Nat.gcd a x) ((x - a % x) / Nat.gcd a x) := by
  have hg_eq : Nat.gcd a x = Nat.gcd x (x - a % x) := pierce_gcd_eq_drop a x hx
  have hg_pos : 0 < Nat.gcd x (x - a % x) := hg_eq ▸ Nat.gcd_pos_of_pos_right a hx
  rw [hg_eq]
  exact Nat.coprime_div_gcd_div_gcd hg_pos

lemma pierce_equal_drop_prod_dvd (a x : ℕ) (hx : 0 < x) (hx1 : 0 < a % x)
    (heq : a % x - a % (a % x) = x - a % x) :
    x * (x - (x - a % x)) ∣ Nat.gcd a x * (a + (x - a % x)) := by
  set h := x - a % x
  have hmod : a % x < x := Nat.mod_lt a hx
  have hx1_eq : x - h = a % x := by omega
  have hd0 : x ∣ (a + h) := pierce_dvd_add_drop a x hx
  have hd1 : (x - h) ∣ (a + h) := by
    rw [hx1_eq, ← heq]
    exact pierce_dvd_add_drop a (a % x) hx1
  set g := Nat.gcd a x
  have hg_eq : g = Nat.gcd x h := pierce_gcd_eq_drop a x hx
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hx
  set u := x / g
  set v := h / g
  have hgu : g * u = x := Nat.mul_div_cancel' (Nat.gcd_dvd_right a x)
  have hgv : g * v = h := Nat.mul_div_cancel' (hg_eq ▸ Nat.gcd_dvd_right x h)
  have hcop : Nat.Coprime u v := pierce_coprime_reduced a x hx
  have hg_dvd_ah : g ∣ (a + h) := dvd_trans (Nat.gcd_dvd_right a x) hd0
  set M := (a + h) / g
  have hgM : g * M = a + h := Nat.mul_div_cancel' hg_dvd_ah
  have hvu_lt : v < u := by
    have : g * v < g * u := by rw [hgv, hgu]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hcop_sub : Nat.Coprime u (u - v) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.dvd_one.mp
    have hd_u : Nat.gcd u (u - v) ∣ u := Nat.gcd_dvd_left u (u - v)
    have hd_sub : Nat.gcd u (u - v) ∣ (u - v) := Nat.gcd_dvd_right u (u - v)
    have hsum : u = (u - v) + v := by omega
    have hd_v : Nat.gcd u (u - v) ∣ v := (Nat.dvd_add_right hd_sub).mp (hsum ▸ hd_u)
    have hd_uv : Nat.gcd u (u - v) ∣ Nat.gcd u v := Nat.dvd_gcd hd_u hd_v
    rwa [hcop.gcd_eq_one] at hd_uv
  have hu_dvd_M : u ∣ M := (Nat.mul_dvd_mul_iff_left hg_pos).mp (by rw [hgu, hgM]; exact hd0)
  have huv_dvd_M : (u - v) ∣ M := by
    have hfac : g * (u - v) = x - h := by rw [Nat.mul_sub_left_distrib, hgu, hgv]
    exact (Nat.mul_dvd_mul_iff_left hg_pos).mp (by rw [hfac, hgM]; exact hd1)
  have hprod_dvd : u * (u - v) ∣ M := hcop_sub.mul_dvd_of_dvd_of_dvd hu_dvd_M huv_dvd_M
  have hmul_dvd : g ^ 2 * (u * (u - v)) ∣ g ^ 2 * M := Nat.mul_dvd_mul_left (g ^ 2) hprod_dvd
  have hlhs : g ^ 2 * (u * (u - v)) = x * (x - h) := by
    have hfac : g * (u - v) = x - h := by rw [Nat.mul_sub_left_distrib, hgu, hgv]
    calc g ^ 2 * (u * (u - v)) = (g * u) * (g * (u - v)) := by ring
      _ = x * (x - h) := by rw [hgu, hfac]
  have hrhs : g ^ 2 * M = g * (a + h) := by
    calc g ^ 2 * M = g * (g * M) := by ring
      _ = g * (a + h) := by rw [hgM]
  rwa [hlhs, hrhs] at hmul_dvd

lemma gcd_sub_mul_eq (x h t : ℕ) (hle : t * h ≤ x) :
    Nat.gcd (x - t * h) h = Nat.gcd x h := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have h1 : Nat.gcd (x - t * h) h ∣ x - t * h := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (x - t * h) h ∣ t * h := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) t
    have hsum : (x - t * h) + t * h = x := by omega
    have h3 : Nat.gcd (x - t * h) h ∣ (x - t * h) + t * h := dvd_add h1 h2
    rwa [hsum] at h3
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have h1 : Nat.gcd x h ∣ x := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd x h ∣ t * h := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) t
    exact Nat.dvd_sub h1 h2

lemma pierce_gcd_dvd_next (a b k : ℕ)
    (hpos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] b)) :
    Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) ∣
      Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) := by
  rw [OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_succ_of_pos a b k hpos]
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
    lt_of_lt_of_le hpos1 (OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_antitone a b k (k + 1) (by omega))
  have hlt_x : ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) <
      ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
    OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_strict_dec_of_pos a b k (k + 1) (by omega) hpos1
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
        (OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_antitone a b (i + 1 + t) (i + 1 + (t + 1)) (by omega))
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

lemma pierce_const_drop_eq_sub (a b k M : ℕ)
    (hxk_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] b))
    (htiny : (((fun y => if y = 0 then 0 else a % y)^[k] b) -
      a % ((fun y => if y = 0 then 0 else a % y)^[k] b)) * (2 * M) <
      ((fun y => if y = 0 then 0 else a % y)^[k] b))
    (hconst : ∀ j < M,
      ((fun y => if y = 0 then 0 else a % y)^[k + j] b) -
        a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b) =
      ((fun y => if y = 0 then 0 else a % y)^[k] b) -
        a % ((fun y => if y = 0 then 0 else a % y)^[k] b)) :
    ∀ j ≤ M,
      ((fun y => if y = 0 then 0 else a % y)^[k + j] b) =
        ((fun y => if y = 0 then 0 else a % y)^[k] b) -
          j * (((fun y => if y = 0 then 0 else a % y)^[k] b) -
            a % ((fun y => if y = 0 then 0 else a % y)^[k] b)) ∧
      0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) ∧
      ((fun y => if y = 0 then 0 else a % y)^[k] b) <
        2 * ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := by
  set iter : ℕ → ℕ := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  set x0 := iter k
  set h := x0 - a % x0
  have htiny' : h * (2 * M) < x0 := htiny
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨by simp, by simpa using hxk_pos, by simp; omega⟩
  | succ j ih =>
    intro hj
    obtain ⟨heq_raw, hpos, _⟩ := ih (by omega)
    have heq : iter (k + j) = x0 - j * h := heq_raw
    have hsucc : iter (k + (j + 1)) = a % iter (k + j) := by
      dsimp only [iter]
      rw [show k + (j + 1) = (k + j) + 1 by omega]
      exact OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_succ_of_pos a b (k + j) hpos
    have hdrop : iter (k + j) - a % iter (k + j) = h := hconst j (by omega)
    have hmod_lt : a % iter (k + j) < iter (k + j) := Nat.mod_lt a hpos
    have hjh_le : 2 * ((j + 1) * h) < x0 := by
      have h1 : (j + 1) * h ≤ M * h := Nat.mul_le_mul_right h hj
      have h2 : 2 * (M * h) = h * (2 * M) := by ring
      omega
    have hstep_eq : iter (k + (j + 1)) = x0 - (j + 1) * h := by
      have hsub : a % iter (k + j) = iter (k + j) - h := by omega
      rw [hsucc, hsub, heq, Nat.succ_mul]
      omega
    refine ⟨hstep_eq,
      by change 0 < iter (k + (j + 1)); rw [hstep_eq]; omega,
      by change x0 < 2 * iter (k + (j + 1)); rw [hstep_eq]; omega⟩

/-- Theorem B (Universal Variable-Order Constant-Drop Cap):
    For every a >= 4 (L = Nat.log 2 a >= 2) and every positive Pierce state x_k < a
    satisfying h_k * (8 * L) < x_k, no constant-drop plateau can survive L + 1 steps. -/
lemma pierce_no_const_drop_log_plateau (a b k : ℕ) (ha : 4 ≤ a) (hba : b < a)
    (hxk_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] b))
    (htiny : (((fun y => if y = 0 then 0 else a % y)^[k] b) -
      a % ((fun y => if y = 0 then 0 else a % y)^[k] b)) * (8 * Nat.log 2 a) <
      ((fun y => if y = 0 then 0 else a % y)^[k] b)) :
    ¬ (∀ j ≤ Nat.log 2 a,
      ((fun y => if y = 0 then 0 else a % y)^[k + j] b) -
        a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b) =
      ((fun y => if y = 0 then 0 else a % y)^[k] b) -
        a % ((fun y => if y = 0 then 0 else a % y)^[k] b)) := by
  intro hconst
  set iter : ℕ → ℕ := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  set L := Nat.log 2 a
  set x0 := iter k
  set h := x0 - a % x0
  have htiny' : h * (8 * L) < x0 := htiny
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this; exact this
  have htiny2 : h * (2 * L) < x0 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left h (by omega)) htiny'
  have hsub := pierce_const_drop_eq_sub a b k L hxk_pos htiny2 (fun j hj => hconst j (by omega))
  have hh_pos : 1 ≤ h := by
    have hmod : a % x0 < x0 := Nat.mod_lt a hxk_pos
    omega
  have hx_pos : ∀ j ≤ L, 0 < ((fun y => if y = 0 then 0 else a % y)^[j] x0) := by
    intro j hj
    rw [← OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_add a b k j]
    exact (hsub j hj).2.1
  have hconst_x : ∀ j ≤ L,
      ((fun y => if y = 0 then 0 else a % y)^[j] x0) -
        a % ((fun y => if y = 0 then 0 else a % y)^[j] x0) = h := by
    intro j hj
    rw [← OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_add a b k j]
    exact hconst j hj
  have hcd := OMA.R_mo_164129_R1_H1_R1_H2_R1.pierce_const_drop_x_pow_lt
    a x0 h L (by omega) hh_pos hx_pos hconst_x
  rw [← OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_add a b k L] at hcd
  set g := Nat.gcd x0 h
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right x0 hh_pos
  have hg_le_h : g ≤ h := Nat.le_of_dvd hh_pos (Nat.gcd_dvd_right x0 h)
  have hx0_lt_a : x0 < a := by
    have h1 : x0 ≤ b := by
      simpa [x0, iter] using OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_antitone a b 0 k (by omega)
    omega
  have ha_lt : a < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
  have hah_lt : a + h < 2 ^ (L + 2) := by
    have hpow : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by ring
    omega
  have hfac_le : Nat.factorial L ≤ L ^ L := Nat.factorial_le_pow L
  have hx_lt2 : x0 < 2 * iter (k + L) := (hsub L le_rfl).2.2
  have hupper : x0 ^ (L + 1) < g ^ L * 8 * (4 * L) ^ L := by
    have h1 : x0 ^ (L + 1) < (2 * iter (k + L)) ^ (L + 1) :=
      Nat.pow_lt_pow_left hx_lt2 (by omega)
    have h2 : (iter (k + L)) ^ (L + 1) < g ^ L * L ^ L * 2 ^ (L + 2) := by
      have hle1 : g ^ L * Nat.factorial L ≤ g ^ L * L ^ L := Nat.mul_le_mul_left _ hfac_le
      have hlt2 : g ^ L * Nat.factorial L * (a + h) < g ^ L * L ^ L * 2 ^ (L + 2) :=
        lt_of_le_of_lt (Nat.mul_le_mul_right (a + h) hle1)
          (Nat.mul_lt_mul_of_pos_left hah_lt (by positivity))
      exact lt_trans hcd hlt2
    calc x0 ^ (L + 1)
        < (2 * iter (k + L)) ^ (L + 1) := h1
      _ = 2 ^ (L + 1) * (iter (k + L)) ^ (L + 1) := by rw [mul_pow]
      _ < 2 ^ (L + 1) * (g ^ L * L ^ L * 2 ^ (L + 2)) :=
          Nat.mul_lt_mul_of_pos_left h2 (by positivity)
      _ = g ^ L * 8 * (4 * L) ^ L := by
          rw [mul_pow, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
          ring
  have hlower : g ^ L * (8 * L * 2 ^ L) * (4 * L) ^ L < x0 ^ (L + 1) := by
    have hg8L : g * (8 * L) < x0 :=
      lt_of_le_of_lt (Nat.mul_le_mul_right (8 * L) hg_le_h) htiny'
    have hpow_lt : (g * (8 * L)) ^ (L + 1) < x0 ^ (L + 1) :=
      Nat.pow_lt_pow_left hg8L (by omega)
    have hge_eq : g ^ L * (8 * L * 2 ^ L) * (4 * L) ^ L ≤ (g * (8 * L)) ^ (L + 1) := by
      have h1 : (g * (8 * L)) ^ (L + 1) = g * (g ^ L * (8 * L * 2 ^ L) * (4 * L) ^ L) := by
        rw [mul_pow, pow_succ, pow_succ, show (8 : ℕ) * L = 2 * (4 * L) by ring, mul_pow]
        ring
      rw [h1]
      exact Nat.le_mul_of_pos_left _ hg_pos
    exact lt_of_le_of_lt hge_eq hpow_lt
  have hcontra : g ^ L * (8 * L * 2 ^ L) * (4 * L) ^ L < g ^ L * 8 * (4 * L) ^ L :=
    lt_trans hlower hupper
  have hge_factor : 8 ≤ 8 * L * 2 ^ L := by
    have h2L : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
    have h1 : 1 * 1 ≤ L * 2 ^ L := Nat.mul_le_mul (by omega) h2L
    calc 8 = 8 * (1 * 1) := by ring
      _ ≤ 8 * (L * 2 ^ L) := Nat.mul_le_mul_left 8 h1
      _ = 8 * L * 2 ^ L := by ring
  have hge_full : g ^ L * 8 * (4 * L) ^ L ≤ g ^ L * (8 * L * 2 ^ L) * (4 * L) ^ L :=
    Nat.mul_le_mul_right ((4 * L) ^ L) (Nat.mul_le_mul_left (g ^ L) hge_factor)
  omega

lemma factorial_gcd_bound_mono (x g a h s1 s2 : ℕ) (_hg : 0 < g) (h12 : s1 ≤ s2)
    (hx_ge : 2 * s2 * g ≤ x)
    (hbound : x ^ (s2 + 1) < 2 ^ (s2 + 1) * Nat.factorial s2 * g ^ s2 * (a + h)) :
    x ^ (s1 + 1) < 2 ^ (s1 + 1) * Nat.factorial s1 * g ^ s1 * (a + h) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction d with
  | zero => simpa using hbound
  | succ d ih =>
    apply ih (by omega)
      (le_trans (Nat.mul_le_mul_right g (Nat.mul_le_mul_left 2 (by omega))) hx_ge)
    set s := s1 + d
    have hstep_le : 2 * (s + 1) * g ≤ x := by
      have : s + 1 ≤ s1 + (d + 1) := by omega
      exact le_trans (Nat.mul_le_mul_right g (Nat.mul_le_mul_left 2 this)) hx_ge
    have hlhs : 2 * (s + 1) * g * x ^ (s + 1) ≤ x ^ (s + 2) := by
      calc 2 * (s + 1) * g * x ^ (s + 1)
          ≤ x * x ^ (s + 1) := Nat.mul_le_mul_right (x ^ (s + 1)) hstep_le
        _ = x ^ (s + 2) := by ring
    have hrhs : 2 ^ (s + 2) * Nat.factorial (s + 1) * g ^ (s + 1) * (a + h) =
        2 * (s + 1) * g * (2 ^ (s + 1) * Nat.factorial s * g ^ s * (a + h)) := by
      rw [Nat.factorial_succ, show s + 2 = (s + 1) + 1 by omega, pow_succ', pow_succ']
      ring
    have hlt : 2 * (s + 1) * g * x ^ (s + 1) <
        2 * (s + 1) * g * (2 ^ (s + 1) * Nat.factorial s * g ^ s * (a + h)) := by
      have hb' : x ^ (s + 2) < 2 ^ (s + 2) * Nat.factorial (s + 1) * g ^ (s + 1) * (a + h) := by
        simpa [s, Nat.add_assoc] using hbound
      exact lt_of_le_of_lt hlhs (hrhs ▸ hb')
    exact Nat.lt_of_mul_lt_mul_left hlt

theorem main : H1 → H2 → OMA.R_mo_164129_R1_H1_R1_H2_R1.H2 := by
  intro hH1 hH2
  obtain ⟨S1, hS1, H1, hH1_1, K1, hK1, C1, hC1⟩ := hH1
  obtain ⟨S2, hS2, H2, hH2_1, K2, hK2, C2, hC2⟩ := hH2
  set S := max S1 S2
  set H := max H1 H2
  set K := max (16 * max K1 K2) 8
  have hS1' : 1 ≤ S := le_trans (by omega : 1 ≤ S1) (le_max_left S1 S2)
  have hH1' : 1 ≤ H := le_trans hH1_1 (le_max_left H1 H2)
  have hK8 : 8 ≤ K := le_max_right _ _
  have hK1' : 1 ≤ K := by omega
  have hK_ge1 : 16 * K1 ≤ K :=
    le_trans (Nat.mul_le_mul_left 16 (le_max_left K1 K2)) (le_max_left _ _)
  have hK_ge2 : 16 * K2 ≤ K :=
    le_trans (Nat.mul_le_mul_left 16 (le_max_right K1 K2)) (le_max_left _ _)
  refine ⟨S, hS1', H, hH1', K, hK1', 2, by omega, C1 + C2 + 2 + 2 ^ (2 * S), ?_⟩
  intro a b ha hb1 hba
  set iter : ℕ → ℕ := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  set L := Nat.log 2 a
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this; exact this
  have hLsq1 : 1 ≤ L ^ 2 := by nlinarith only [hL2]
  have hL_le_Lsq : L ≤ L ^ 2 := by nlinarith only [hL2]
  let Target := (Finset.range b).filter (fun k =>
    let x := iter k
    let h := x - a % x
    let h_next := a % x - a % (a % x)
    L ^ 2 < x ∧ x ^ 3 ≤ a ∧
      (∀ j < 2, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      H < h ∧ h_next = h ∧
      x ^ (S + 1) < 2 ^ (S + 1) * Nat.factorial S * (Nat.gcd x h) ^ S * (a + h))
  change Target.card ≤ (C1 + C2 + 2 + 2 ^ (2 * S)) * L ^ 2
  by_cases hLsmall : L < 2 * S
  · have ha_lt : a < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
    have hpow_le : 2 ^ (L + 1) ≤ 2 ^ (2 * S) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    have hcard_le_b : Target.card ≤ b := by
      have := Finset.card_filter_le (Finset.range b) (fun k =>
        let x := iter k
        let h := x - a % x
        let h_next := a % x - a % (a % x)
        L ^ 2 < x ∧ x ^ 3 ≤ a ∧
          (∀ j < 2, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          H < h ∧ h_next = h ∧
          x ^ (S + 1) < 2 ^ (S + 1) * Nat.factorial S * (Nat.gcd x h) ^ S * (a + h))
      rw [Finset.card_range] at this
      exact this
    have hle1 : 2 ^ (2 * S) ≤ (C1 + C2 + 2 + 2 ^ (2 * S)) * L ^ 2 := by
      have : 2 ^ (2 * S) * 1 ≤ (C1 + C2 + 2 + 2 ^ (2 * S)) * L ^ 2 :=
        Nat.mul_le_mul (by omega) hLsq1
      omega
    omega
  · push Not at hLsmall
    let ExitUpper := (Finset.range b).filter (fun m =>
      let x := iter m
      let h := x - a % x
      let h_next := a % x - a % (a % x)
      let h_next2 := a % (a % x) - a % (a % (a % x))
      L ^ 2 < x / Nat.gcd a x ∧ a < x ^ 4 ∧ x ^ 3 ≤ a ∧
        h * (K1 * L) < x ∧ h_next * (K1 * L) < a % x ∧
        H1 < h ∧ h_next = h ∧ h_next2 ≠ h ∧
        Nat.Coprime (x / Nat.gcd a x) (h / Nat.gcd a x) ∧
        x * (x - h) ∣ Nat.gcd a x * (a + h) ∧
        x ^ (S1 + 1) < 2 ^ (S1 + 1) * Nat.factorial S1 * (Nat.gcd a x) ^ S1 * (a + h))
    let ExitLower := (Finset.range b).filter (fun m =>
      let x := iter m
      let h := x - a % x
      let h_next := a % x - a % (a % x)
      let h_next2 := a % (a % x) - a % (a % (a % x))
      L ^ 2 < x / Nat.gcd a x ∧ x ^ 4 ≤ a ∧
        h * (K2 * L) < x ∧ h_next * (K2 * L) < a % x ∧
        H2 < h ∧ h_next = h ∧ h_next2 ≠ h ∧
        Nat.Coprime (x / Nat.gcd a x) (h / Nat.gcd a x) ∧
        x * (x - h) ∣ Nat.gcd a x * (a + h) ∧
        x ^ (S2 + 1) < 2 ^ (S2 + 1) * Nat.factorial S2 * (Nat.gcd a x) ^ S2 * (a + h))
    let BadLowU := (Finset.range b).filter (fun k =>
      0 < iter k ∧ iter k / Nat.gcd a (iter k) ≤ L ^ 2)
    let CrossU := (Finset.range b).filter (fun r =>
      L ^ 2 < iter r / Nat.gcd a (iter r) ∧
        iter (r + 1) / Nat.gcd a (iter (r + 1)) ≤ L ^ 2)
    let GoodTarget := Target.filter (fun k => L ^ 2 < iter k / Nat.gcd a (iter k))
    have hEU_le : ExitUpper.card ≤ C1 * L := hC1 a b ha hb1 hba
    have hEL_le : ExitLower.card ≤ C2 * L := hC2 a b ha hb1 hba
    have hBadLowU_le : BadLowU.card ≤ L ^ 2 := card_reduced_le_bound a b (L ^ 2)
    have hCrossU_le : CrossU.card ≤ 1 := card_cross_reduced_le_one a b (L ^ 2)
    have hgood_sub : GoodTarget ⊆ (Finset.range L).biUnion (fun t =>
        (ExitUpper ∪ ExitLower ∪ CrossU).image (fun e => e - t)) := by
      intro k hk
      simp only [GoodTarget, Target, Finset.mem_filter, Finset.mem_range] at hk
      rcases hk with ⟨⟨_, hxL, hx3, hwin, hh, hheq, hfgcd⟩, huL⟩
      have hxk_pos : 0 < iter k := by omega
      set x0 := iter k
      set h := x0 - a % x0
      have hwin0 : h * (K * L) < x0 := by simpa [h, x0] using hwin 0 (by omega)
      have htiny8 : h * (8 * L) < x0 := by
        have : h * (8 * L) ≤ h * (K * L) := Nat.mul_le_mul_left h (Nat.mul_le_mul_right L hK8)
        omega
      have hnot_all : ¬ (∀ j ≤ L, iter (k + j) - a % iter (k + j) = h) :=
        pierce_no_const_drop_log_plateau a b k ha hba hxk_pos htiny8
      push Not at hnot_all
      obtain ⟨j_ex, hj_ex_le, hj_ex_ne⟩ := hnot_all
      obtain ⟨j0, hj0_lt, hj0_ne, hj0_min⟩ :=
        exists_first_not_pred (fun j => iter (k + j) - a % iter (k + j) = h) (L + 1)
          ⟨j_ex, by omega, hj_ex_ne⟩
      have hj0_ge2 : 2 ≤ j0 := by
        by_contra hlt2
        have hj01 : j0 = 0 ∨ j0 = 1 := by omega
        rcases hj01 with rfl | rfl
        · simp [h, x0] at hj0_ne
        · have hstep1 : iter (k + 1) = a % x0 :=
            OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_succ_of_pos a b k hxk_pos
          rw [hstep1] at hj0_ne
          exact hj0_ne hheq
      have htiny_j0 : h * (2 * j0) < x0 := by
        have : h * (2 * j0) ≤ h * (8 * L) := Nat.mul_le_mul_left h (by omega)
        omega
      have hsub_j0 := pierce_const_drop_eq_sub a b k j0 hxk_pos htiny_j0 hj0_min
      set t := j0 - 2
      have ht_lt : t < L := by omega
      set m := k + t
      obtain ⟨hm_eq_raw, hm_pos, hm_lt2_raw⟩ := hsub_j0 t (by omega)
      have hm_eq : iter m = x0 - t * h := hm_eq_raw
      have hm_lt2 : x0 < 2 * iter m := hm_lt2_raw
      obtain ⟨_, hm1_pos, hm1_lt2_raw⟩ := hsub_j0 (t + 1) (by omega)
      have hm1_lt2 : x0 < 2 * iter (m + 1) := by
        simpa [m, x0, Nat.add_assoc] using hm1_lt2_raw
      have hm_lt_b : m < b := by
        have hle : iter m + m ≤ b :=
          OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_pos_add_le_b a b m hm_pos
        omega
      have hstep_m1 : iter (m + 1) = a % iter m :=
        OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_succ_of_pos a b m hm_pos
      have hstep_m2 : iter (m + 2) = a % (a % iter m) := by
        have h1 : iter (m + 2) = a % iter (m + 1) := by
          dsimp only [iter]
          rw [show m + 2 = (m + 1) + 1 by omega]
          exact OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_succ_of_pos a b (m + 1) hm1_pos
        rw [h1, hstep_m1]
      by_cases hu_m : L ^ 2 < iter m / Nat.gcd a (iter m)
      · have hdrop_m : iter m - a % iter m = h := hj0_min t (by omega)
        have hdrop_m1 : a % iter m - a % (a % iter m) = h := by
          have h1 := hj0_min (t + 1) (by omega)
          rw [show k + (t + 1) = m + 1 by omega, hstep_m1] at h1
          exact h1
        have hdrop_m2 : a % (a % iter m) - a % (a % (a % iter m)) ≠ h := by
          have h2 := hj0_ne
          rw [show k + j0 = m + 2 by omega, hstep_m2] at h2
          exact h2
        have hth_le : t * h ≤ x0 := by
          have : t * h ≤ h * (2 * j0) := by
            rw [Nat.mul_comm t h]
            exact Nat.mul_le_mul_left h (by omega)
          omega
        have hgm_eq : Nat.gcd a (iter m) = Nat.gcd x0 h := by
          rw [pierce_gcd_eq_drop a (iter m) hm_pos, hdrop_m, hm_eq]
          exact gcd_sub_mul_eq x0 h t hth_le
        have hxm_le_xk : iter m ≤ x0 :=
          OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_antitone a b k m (by omega)
        have hxm3 : (iter m) ^ 3 ≤ a := le_trans (Nat.pow_le_pow_left hxm_le_xk 3) hx3
        have hxm_fgcd_S : (iter m) ^ (S + 1) <
            2 ^ (S + 1) * Nat.factorial S * (Nat.gcd a (iter m)) ^ S * (a + (iter m - a % iter m)) := by
          rw [hgm_eq, hdrop_m]
          exact lt_of_le_of_lt (Nat.pow_le_pow_left hxm_le_xk (S + 1)) hfgcd
        have hgm_pos : 0 < Nat.gcd a (iter m) := Nat.gcd_pos_of_pos_right a hm_pos
        have hxm_ge_2Sg : 2 * S * Nat.gcd a (iter m) ≤ iter m := by
          have h1 : 2 * S ≤ iter m / Nat.gcd a (iter m) := by omega
          have h2 : Nat.gcd a (iter m) * (2 * S) ≤ Nat.gcd a (iter m) * (iter m / Nat.gcd a (iter m)) :=
            Nat.mul_le_mul_left _ h1
          have h3 : Nat.gcd a (iter m) * (iter m / Nat.gcd a (iter m)) = iter m :=
            Nat.mul_div_cancel' (Nat.gcd_dvd_right a (iter m))
          linarith
        have hcop_m := pierce_coprime_reduced a (iter m) hm_pos
        have hprod_m := pierce_equal_drop_prod_dvd a (iter m) hm_pos
          (by rwa [← hstep_m1]) (by rw [hdrop_m, hdrop_m1])
        rw [Finset.mem_biUnion]
        refine ⟨t, Finset.mem_range.mpr ht_lt, Finset.mem_image.mpr ⟨m, ?_, by omega⟩⟩
        by_cases hx4 : a < (iter m) ^ 4
        · have hfgcd1 := factorial_gcd_bound_mono (iter m) (Nat.gcd a (iter m)) a
            (iter m - a % iter m) S1 S hgm_pos (le_max_left S1 S2) hxm_ge_2Sg hxm_fgcd_S
          have htm0 : (iter m - a % iter m) * (K1 * L) < iter m := by
            rw [hdrop_m]
            have h1 : 2 * (h * (K1 * L)) ≤ h * (K * L) := by
              have hle : 2 * (K1 * L) ≤ K * L := by
                have := Nat.mul_le_mul_right L hK_ge1; rw [Nat.mul_assoc] at this; omega
              calc 2 * (h * (K1 * L)) = h * (2 * (K1 * L)) := by ring
                _ ≤ h * (K * L) := Nat.mul_le_mul_left h hle
            have hlt : 2 * (h * (K1 * L)) < 2 * iter m := lt_trans (lt_of_le_of_lt h1 hwin0) hm_lt2
            omega
          have htm1 : (a % iter m - a % (a % iter m)) * (K1 * L) < a % iter m := by
            rw [hdrop_m1, ← hstep_m1]
            have h1 : 2 * (h * (K1 * L)) ≤ h * (K * L) := by
              have hle : 2 * (K1 * L) ≤ K * L := by
                have := Nat.mul_le_mul_right L hK_ge1; rw [Nat.mul_assoc] at this; omega
              calc 2 * (h * (K1 * L)) = h * (2 * (K1 * L)) := by ring
                _ ≤ h * (K * L) := Nat.mul_le_mul_left h hle
            have hlt : 2 * (h * (K1 * L)) < 2 * iter (m + 1) :=
              lt_trans (lt_of_le_of_lt h1 hwin0) hm1_lt2
            omega
          refine Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt_b, hu_m, hx4, hxm3,
              htm0, htm1, by rw [hdrop_m]; exact lt_of_le_of_lt (le_max_left H1 H2) hh,
              by rw [hdrop_m]; exact hdrop_m1, by rw [hdrop_m]; exact hdrop_m2,
              hcop_m, hprod_m, hfgcd1⟩))
        · push Not at hx4
          have hfgcd2 := factorial_gcd_bound_mono (iter m) (Nat.gcd a (iter m)) a
            (iter m - a % iter m) S2 S hgm_pos (le_max_right S1 S2) hxm_ge_2Sg hxm_fgcd_S
          have htm0 : (iter m - a % iter m) * (K2 * L) < iter m := by
            rw [hdrop_m]
            have h1 : 2 * (h * (K2 * L)) ≤ h * (K * L) := by
              have hle : 2 * (K2 * L) ≤ K * L := by
                have := Nat.mul_le_mul_right L hK_ge2; rw [Nat.mul_assoc] at this; omega
              calc 2 * (h * (K2 * L)) = h * (2 * (K2 * L)) := by ring
                _ ≤ h * (K * L) := Nat.mul_le_mul_left h hle
            have hlt : 2 * (h * (K2 * L)) < 2 * iter m := lt_trans (lt_of_le_of_lt h1 hwin0) hm_lt2
            omega
          have htm1 : (a % iter m - a % (a % iter m)) * (K2 * L) < a % iter m := by
            rw [hdrop_m1, ← hstep_m1]
            have h1 : 2 * (h * (K2 * L)) ≤ h * (K * L) := by
              have hle : 2 * (K2 * L) ≤ K * L := by
                have := Nat.mul_le_mul_right L hK_ge2; rw [Nat.mul_assoc] at this; omega
              calc 2 * (h * (K2 * L)) = h * (2 * (K2 * L)) := by ring
                _ ≤ h * (K * L) := Nat.mul_le_mul_left h hle
            have hlt : 2 * (h * (K2 * L)) < 2 * iter (m + 1) :=
              lt_trans (lt_of_le_of_lt h1 hwin0) hm1_lt2
            omega
          refine Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt_b, hu_m, hx4,
              htm0, htm1, by rw [hdrop_m]; exact lt_of_le_of_lt (le_max_right H1 H2) hh,
              by rw [hdrop_m]; exact hdrop_m1, by rw [hdrop_m]; exact hdrop_m2,
              hcop_m, hprod_m, hfgcd2⟩))
      · push Not at hu_m
        obtain ⟨j1, hj1_lt, hj1_le, hj1_min⟩ :=
          exists_first_not_pred (fun j => L ^ 2 < iter (k + j) / Nat.gcd a (iter (k + j)))
            (t + 1) ⟨t, by omega, by simpa [m] using Nat.not_lt.mpr hu_m⟩
        have hj1_pos : 1 ≤ j1 := by
          by_contra h0
          have hz : j1 = 0 := by omega
          subst hz; exact hj1_le (by simpa [x0] using huL)
        set r := j1 - 1
        have hkr_pos : 0 < iter (k + r) := (hsub_j0 r (by omega)).2.1
        have hkr_lt_b : k + r < b := by
          have hle : iter (k + r) + (k + r) ≤ b :=
            OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_pos_add_le_b a b (k + r) hkr_pos
          omega
        rw [Finset.mem_biUnion]
        refine ⟨r, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨k + r, ?_, by omega⟩⟩
        refine Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkr_lt_b, hj1_min r (by omega), ?_⟩)
        rw [show k + r + 1 = k + j1 by omega]
        exact Nat.not_lt.mp hj1_le
    have hgood_le : GoodTarget.card ≤ (C1 + C2 + 1) * L ^ 2 := by
      have hunion_le : (ExitUpper ∪ ExitLower ∪ CrossU).card ≤ C1 * L + C2 * L + 1 := by
        have h1 := Finset.card_union_le (ExitUpper ∪ ExitLower) CrossU
        have h2 := Finset.card_union_le ExitUpper ExitLower
        omega
      have hcard_bi : GoodTarget.card ≤ L * (ExitUpper ∪ ExitLower ∪ CrossU).card := by
        calc GoodTarget.card
            ≤ ((Finset.range L).biUnion (fun t =>
                (ExitUpper ∪ ExitLower ∪ CrossU).image (fun e => e - t))).card :=
              Finset.card_le_card hgood_sub
          _ ≤ ∑ t ∈ Finset.range L,
                ((ExitUpper ∪ ExitLower ∪ CrossU).image (fun e => e - t)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _t ∈ Finset.range L, (ExitUpper ∪ ExitLower ∪ CrossU).card :=
              Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
          _ = L * (ExitUpper ∪ ExitLower ∪ CrossU).card := by
              rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hbound : L * (C1 * L + C2 * L + 1) ≤ (C1 + C2 + 1) * L ^ 2 := by
        have hrew : L * (C1 * L + C2 * L + 1) = (C1 + C2) * L ^ 2 + L := by ring
        have hrew2 : (C1 + C2 + 1) * L ^ 2 = (C1 + C2) * L ^ 2 + L ^ 2 := by ring
        omega
      exact le_trans hcard_bi (le_trans (Nat.mul_le_mul_left L hunion_le) hbound)
    have hcover : Target ⊆ GoodTarget ∪ BadLowU := by
      intro k hk
      by_cases hu : L ^ 2 < iter k / Nat.gcd a (iter k)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, hu⟩)
      · push Not at hu
        have hk' := hk
        simp only [Target, Finset.mem_filter, Finset.mem_range] at hk'
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk'.1, by omega, hu⟩)
    have htot := Finset.card_le_card hcover
    have hu1 := Finset.card_union_le GoodTarget BadLowU
    have hrew : (C1 + C2 + 2 + 2 ^ (2 * S)) * L ^ 2 =
        (C1 + C2 + 1) * L ^ 2 + L ^ 2 + 2 ^ (2 * S) * L ^ 2 := by ring
    omega

end OMA.R_mo_164129_R1_H1_R1_H2_R1_H2_R2
