import OMAStatements.S_mo_315246

section M_PS
open PowerSeries

namespace OX

/-- value of a power series -/
noncomputable def ev (A : PowerSeries ℂ) (x : ℂ) : ℂ := ∑' n, coeff n A * x ^ n

def Good (A : PowerSeries ℂ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < 5 / 3 → Summable fun n => ‖coeff n A‖ * r ^ n

theorem Good.sm {A : PowerSeries ℂ} (h : Good A) {x : ℂ} (hx : ‖x‖ < 5 / 3) :
    Summable fun n => ‖coeff n A * x ^ n‖ := by
  simpa [norm_mul, norm_pow] using h ‖x‖ (norm_nonneg _) hx

theorem Good.s {A : PowerSeries ℂ} (h : Good A) {x : ℂ} (hx : ‖x‖ < 5 / 3) :
    Summable fun n => coeff n A * x ^ n := (h.sm hx).of_norm

theorem Good.add {A B : PowerSeries ℂ} (hA : Good A) (hB : Good B) : Good (A + B) := by
  intro r h0 h1
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((hA r h0 h1).add (hB r h0 h1))
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)

theorem Good.smul {A : PowerSeries ℂ} (hA : Good A) (c : ℂ) : Good (C c * A) := by
  intro r h0 h1
  have := (hA r h0 h1).mul_left ‖c‖
  refine this.congr (fun n => ?_)
  rw [coeff_C_mul, norm_mul]; ring

theorem Good.neg {A : PowerSeries ℂ} (hA : Good A) : Good (-A) := by
  intro r h0 h1
  simpa using hA r h0 h1

theorem Good.sub {A B : PowerSeries ℂ} (hA : Good A) (hB : Good B) : Good (A - B) := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

theorem Good.mul {A B : PowerSeries ℂ} (hA : Good A) (hB : Good B) : Good (A * B) := by
  intro r h0 h1
  have ha := hA r h0 h1
  have hb := hB r h0 h1
  have h := summable_norm_sum_mul_antidiagonal_of_summable_norm
    (f := fun n => ‖coeff n A‖ * r ^ n) (g := fun n => ‖coeff n B‖ * r ^ n)
    (by simpa [abs_of_nonneg h0] using ha) (by simpa [abs_of_nonneg h0] using hb)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h
  rw [coeff_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
  calc _ ≤ (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ‖coeff p.1 A‖ * ‖coeff p.2 B‖) * r ^ n := by
        refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
        exact Finset.sum_le_sum fun p _ => (norm_mul _ _).le
    _ = _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]; ring

theorem Good.X : Good (X : PowerSeries ℂ) := by
  intro r _ _
  refine summable_of_ne_finset_zero (s := {1}) (fun n hn => ?_)
  rw [coeff_X, if_neg (by simpa using hn)]; simp

theorem Good.C (c : ℂ) : Good (C c : PowerSeries ℂ) := by
  intro r _ _
  refine summable_of_ne_finset_zero (s := {0}) (fun n hn => ?_)
  rw [coeff_C, if_neg (by simpa using hn)]; simp

theorem Good.pow {A : PowerSeries ℂ} (hA : Good A) (n : ℕ) : Good (A ^ n) := by
  induction n with
  | zero => simpa using Good.C 1
  | succ n ih => rw [pow_succ]; exact ih.mul hA

theorem ev_add {A B : PowerSeries ℂ} (hA : Good A) (hB : Good B) {x : ℂ} (hx : ‖x‖ < 5 / 3) :
    ev (A + B) x = ev A x + ev B x := by
  unfold ev
  rw [← (hA.s hx).tsum_add (hB.s hx)]
  exact tsum_congr fun n => by rw [map_add, add_mul]

theorem ev_C_mul (A : PowerSeries ℂ) (c x : ℂ) : ev (PowerSeries.C c * A) x = c * ev A x := by
  unfold ev
  rw [← tsum_mul_left]
  exact tsum_congr fun n => by rw [coeff_C_mul, mul_assoc]

theorem ev_neg (A : PowerSeries ℂ) (x : ℂ) : ev (-A) x = - ev A x := by
  unfold ev
  rw [← tsum_neg]
  exact tsum_congr fun n => by rw [map_neg, neg_mul]

theorem ev_sub {A B : PowerSeries ℂ} (hA : Good A) (hB : Good B) {x : ℂ} (hx : ‖x‖ < 5 / 3) :
    ev (A - B) x = ev A x - ev B x := by
  rw [sub_eq_add_neg, ev_add hA hB.neg hx, ev_neg, sub_eq_add_neg]

theorem ev_mul {A B : PowerSeries ℂ} (hA : Good A) (hB : Good B) {x : ℂ} (hx : ‖x‖ < 5 / 3) :
    ev (A * B) x = ev A x * ev B x := by
  unfold ev
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hA.sm hx) (hB.sm hx)]
  refine tsum_congr fun n => ?_
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]; ring

theorem ev_X (x : ℂ) : ev PowerSeries.X x = x := by
  unfold ev
  rw [tsum_eq_single 1 (fun n hn => by rw [coeff_X, if_neg hn, zero_mul])]
  simp

theorem ev_C (c x : ℂ) : ev (PowerSeries.C c) x = c := by
  unfold ev
  rw [tsum_eq_single 0 (fun n hn => by rw [coeff_C, if_neg hn, zero_mul])]
  simp

theorem ev_X_pow (n : ℕ) (x : ℂ) : ev (PowerSeries.X ^ n) x = x ^ n := by
  unfold ev
  rw [tsum_eq_single n (fun m hn => by rw [coeff_X_pow, if_neg hn, zero_mul])]
  simp

theorem ev_zero (A : PowerSeries ℂ) : ev A 0 = coeff 0 A := by
  unfold ev
  rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
  simp

/-- the Euler operator -/
noncomputable def th (A : PowerSeries ℂ) : PowerSeries ℂ := mk fun n => (n : ℂ) * coeff n A

@[simp] theorem coeff_th (A : PowerSeries ℂ) (n : ℕ) : coeff n (th A) = n * coeff n A := by
  simp [th]

noncomputable def dd (A : PowerSeries ℂ) : PowerSeries ℂ :=
  mk fun n => ((n : ℂ) + 1) * coeff (n + 1) A

theorem th_mul (A B : PowerSeries ℂ) : th (A * B) = th A * B + A * th B := by
  ext n
  rw [coeff_th, map_add, coeff_mul, coeff_mul, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [coeff_th, coeff_th, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hp]; push_cast; ring

theorem X_dd (A : PowerSeries ℂ) : PowerSeries.X * dd A = th A := by
  ext n
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_th, dd, coeff_mk]; push_cast; ring

theorem aux_sum {A : PowerSeries ℂ} (hA : Good A) {r : ℝ} (h0 : 0 < r) (h1 : r < 5 / 3) :
    Summable fun n : ℕ => (n : ℝ) * ‖coeff n A‖ * r ^ (n - 1) := by
  obtain ⟨s, hs1, hs2⟩ := exists_between h1
  have hs0 : 0 < s := h0.trans hs1
  have hb : Filter.Tendsto (fun n : ℕ => (n : ℝ) * (r / s) ^ n) Filter.atTop (nhds 0) :=
    tendsto_self_mul_const_pow_of_lt_one (by positivity) ((div_lt_one hs0).2 hs1)
  obtain ⟨K, hK⟩ := hb.bddAbove_range
  have hK' : ∀ n : ℕ, (n : ℝ) * (r / s) ^ n ≤ K := fun n => hK ⟨n, rfl⟩
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((hA s hs0.le hs2).mul_left (K / r))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : 0 ≤ K := by simpa using hK' 0
    simp; positivity
  · have e : r ^ (n - 1) = r ^ n / r := by
      rw [eq_div_iff h0.ne', ← pow_succ, Nat.sub_add_cancel hn]
    have e2 : (n : ℝ) * r ^ n ≤ K * s ^ n := by
      have := hK' n
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at this
      exact this
    rw [e]
    calc (n : ℝ) * ‖coeff n A‖ * (r ^ n / r) = ‖coeff n A‖ / r * (n * r ^ n) := by ring
      _ ≤ ‖coeff n A‖ / r * (K * s ^ n) := by gcongr
      _ = _ := by ring

theorem Good.th {A : PowerSeries ℂ} (hA : Good A) : Good (th A) := by
  intro r h0 h1
  rcases h0.eq_or_lt with rfl | h0
  · refine summable_of_ne_finset_zero (s := {0}) (fun n hn => ?_)
    have : n ≠ 0 := by simpa using hn
    simp [this]
  refine ((aux_sum hA h0 h1).mul_left r).congr (fun n => ?_)
  rw [coeff_th, norm_mul, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    simp [pow_succ]; ring

theorem hasDerivAt_ev {A : PowerSeries ℂ} (hA : Good A) {x : ℂ} (hx : ‖x‖ < 5 / 3) :
    HasDerivAt (ev A) (ev (dd A) x) x := by
  obtain ⟨r, hr1, hr2⟩ := exists_between hx
  have hr0 : 0 < r := (norm_nonneg _).trans_lt hr1
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun n (z : ℂ) => coeff n A * z ^ n)
    (g' := fun n (z : ℂ) => coeff n A * (n * z ^ (n - 1)))
    (t := Metric.ball (0 : ℂ) r) (y₀ := 0) (y := x) (aux_sum hA hr0 hr2)
    Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun n z _ => (hasDerivAt_pow n z).const_mul _)
    (fun n z hz => by
      have hz' : ‖z‖ < r := by simpa using hz
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      have : ‖z‖ ^ (n - 1) ≤ r ^ (n - 1) := by gcongr
      calc _ = (n : ℝ) * ‖coeff n A‖ * ‖z‖ ^ (n - 1) := by ring
        _ ≤ _ := by gcongr)
    (by simpa using hr0) (hA.s (by simp)) (by simpa using hr1)
  have e : ∑' n, coeff n A * (n * x ^ (n - 1)) = ev (dd A) x := by
    have hs : Summable fun n => coeff n A * (n * x ^ (n - 1)) := by
      refine Summable.of_norm_bounded (aux_sum hA hr0 hr2) (fun n => ?_)
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      have : ‖x‖ ^ (n - 1) ≤ r ^ (n - 1) := by gcongr
      calc _ = (n : ℝ) * ‖coeff n A‖ * ‖x‖ ^ (n - 1) := by ring
        _ ≤ _ := by gcongr
    rw [hs.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, ev, dd, coeff_mk]
    refine tsum_congr fun n => ?_
    push_cast
    ring
  rw [← e]; exact key

theorem Good.dd {A : PowerSeries ℂ} (hA : Good A) : Good (dd A) := by
  intro r h0 h1
  rcases h0.eq_or_lt with rfl | h0
  · refine summable_of_ne_finset_zero (s := {0}) (fun n hn => ?_)
    have : n ≠ 0 := by simpa using hn
    simp [this]
  have := (aux_sum hA h0 h1).comp_injective (add_left_injective 1)
  refine this.congr (fun n => ?_)
  simp only [Function.comp, OX.dd, coeff_mk, norm_mul, Nat.add_sub_cancel]
  have : ‖(n : ℂ) + 1‖ = ((n + 1 : ℕ) : ℝ) := by
    rw [← Complex.norm_natCast]; push_cast; rfl
  rw [this]

theorem ev_th {A : PowerSeries ℂ} (hA : Good A) {x : ℂ} (hx : ‖x‖ < 5 / 3) :
    ev (OX.th A) x = x * ev (OX.dd A) x := by
  rw [← X_dd, ev_mul Good.X hA.dd hx, ev_X]

/-- substitution of a multiple of the variable -/
noncomputable def rs (c : ℂ) (A : PowerSeries ℂ) : PowerSeries ℂ := mk fun n => c ^ n * coeff n A

theorem ev_rs (c : ℂ) (A : PowerSeries ℂ) (x : ℂ) : ev (rs c A) x = ev A (c * x) := by
  unfold ev rs
  exact tsum_congr fun n => by rw [coeff_mk, mul_pow]; ring

theorem Good.of_le {A : PowerSeries ℂ} {K : ℝ} (h : ∀ n, ‖coeff n A‖ ≤ K * (3 / 5 : ℝ) ^ n) :
    Good A := by
  intro r h0 h1
  refine Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => mul_le_mul_of_nonneg_right (h n) (by positivity)) ?_
  have : Summable fun n : ℕ => K * (3 / 5 * r) ^ n :=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left K
  refine this.congr fun n => by rw [mul_pow]; ring

theorem ev_conj {A : PowerSeries ℂ} (h : ∀ n, (starRingEnd ℂ) (coeff n A) = coeff n A) (x : ℂ) :
    ev A ((starRingEnd ℂ) x) = (starRingEnd ℂ) (ev A x) := by
  unfold ev
  rw [Complex.conj_tsum]
  exact tsum_congr fun n => by rw [map_mul, map_pow, h]

end OX
end M_PS

section M_SER
open PowerSeries

namespace OX

/-- coefficients of the lattice function -/
noncomputable def ac (ga : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => ga
  | (n + 2) => 3 / ((4 * (n + 2) + 1) * (2 * (n + 2) - 3)) *
      ∑ i : Fin (n + 1), ac ga (i.1 + 1) * ac ga (n + 1 - i.1)
termination_by n => n
decreasing_by all_goals (have := i.2; omega)

noncomputable def Qc (ga : ℝ) (m : ℕ) : ℝ := if 4 ∣ m then ac ga (m / 4) else 0

noncomputable def psc (la ga : ℝ) (m : ℕ) : ℝ := 3 / 4 * Qc ga m - if m = 2 then la else 0

noncomputable def Bc (j : ℕ) (la mu ga : ℝ) : ℕ → ℝ
  | 0 => 1
  | (n + 1) => -(mu * (if _h : 2 ≤ n then Bc j la mu ga (n - 2) else 0) +
      ∑ i : Fin (n + 1), psc la ga (n + 1 - i.1) *
        ((j / 2 + (n + 1)) - 1 - ((n + 1 - i.1 : ℕ) : ℝ) / 2) * Bc j la mu ga i.1) /
      (((j / 2 + (n + 1)) - 1) * ((j / 2 + (n + 1)) - 1 / 2) * ((j / 2 + (n + 1)) - 3 / 2))
termination_by n => n
decreasing_by all_goals omega

noncomputable def QS (ga : ℝ) : PowerSeries ℂ := mk fun m => (Qc ga m : ℂ)
noncomputable def PsS (la ga : ℝ) : PowerSeries ℂ := mk fun m => (psc la ga m : ℂ)
noncomputable def Pp (j : ℕ) (la mu ga : ℝ) : PowerSeries ℂ := mk fun m => (Bc j la mu ga m : ℂ)
noncomputable def Qq (j : ℕ) (la mu ga : ℝ) : PowerSeries ℂ :=
  th (Pp j la mu ga) + C (j / 2 : ℂ) * Pp j la mu ga
noncomputable def Ss (j : ℕ) (la mu ga : ℝ) : PowerSeries ℂ :=
  th (Qq j la mu ga) + C (j / 2 - 1 : ℂ) * Qq j la mu ga
    + C (1 / 2 : ℂ) * (PsS la ga * Pp j la mu ga)

variable {la mu ga : ℝ}

theorem Qc_zero : Qc ga 0 = 1 := by simp [Qc, ac]
theorem Qc_one : Qc ga 1 = 0 := by simp [Qc]
theorem psc_zero : psc la ga 0 = 3 / 4 := by simp [psc, Qc_zero]
theorem psc_one : psc la ga 1 = 0 := by simp [psc, Qc_one]
theorem Bc_zero (j : ℕ) : Bc j la mu ga 0 = 1 := by simp [Bc]
theorem Bc_one (j : ℕ) : Bc j la mu ga 1 = 0 := by simp [Bc, psc_one]

theorem PsS_eq : PsS la ga = C (3 / 4 : ℂ) * QS ga - C (la : ℂ) * X ^ 2 := by
  ext m
  rw [map_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow, PsS, QS, coeff_mk, coeff_mk, psc]
  split_ifs <;> push_cast <;> ring

theorem sum_anti {R : Type} [AddCommMonoid R] (f : ℕ → ℕ → R) (n : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p.1 p.2 =
      ∑ k ∈ Finset.range (n + 1), f k (n - k) := by
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ f n

theorem Bc_rec (j : ℕ) (n : ℕ)
    (hD : (((j : ℝ) / 2 + (n + 1)) - 1) * ((j / 2 + (n + 1)) - 1 / 2) *
      ((j / 2 + (n + 1)) - 3 / 2) ≠ 0) :
    (((j : ℝ) / 2 + (n + 1)) - 1) * ((j / 2 + (n + 1)) - 1 / 2) * ((j / 2 + (n + 1)) - 3 / 2)
      * Bc j la mu ga (n + 1) = -(mu * (if 2 ≤ n then Bc j la mu ga (n - 2) else 0) +
      ∑ i ∈ Finset.range (n + 1), psc la ga (n + 1 - i) *
        ((j / 2 + (n + 1)) - 1 - ((n + 1 - i : ℕ) : ℝ) / 2) * Bc j la mu ga i) := by
  rw [Bc, mul_div_cancel₀ _ hD, Finset.sum_range]
  simp only [dite_eq_ite]

theorem Bc_rec' (j : ℕ) (hj : j = 1 ∨ j = 2 ∨ j = 3) (n : ℕ) :
    (((j : ℝ) / 2 + (n + 1)) - 1) * ((j / 2 + (n + 1)) - 1 / 2) * ((j / 2 + (n + 1)) - 3 / 2)
      * Bc j la mu ga (n + 1) = -(mu * (if 2 ≤ n then Bc j la mu ga (n - 2) else 0) +
      ∑ i ∈ Finset.range (n + 1), psc la ga (n + 1 - i) *
        ((j / 2 + (n + 1)) - 1 - ((n + 1 - i : ℕ) : ℝ) / 2) * Bc j la mu ga i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Bc_one, psc_one]
  · apply Bc_rec
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hj' : (1 : ℝ) / 2 ≤ (j : ℝ) / 2 := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
      linarith
    have h1 : 0 < (j : ℝ) / 2 + (n + 1) - 1 := by linarith
    have h2 : 0 < (j : ℝ) / 2 + (n + 1) - 1 / 2 := by linarith
    have h3 : 0 < (j : ℝ) / 2 + (n + 1) - 3 / 2 := by linarith
    positivity

theorem Ss_eq (j : ℕ) (hj : j = 1 ∨ j = 2 ∨ j = 3) :
    th (Ss j la mu ga) + C (j / 2 - 2 : ℂ) * Ss j la mu ga =
      -(C (mu : ℂ) * (X ^ 3 * Pp j la mu ga)) - C (1 / 2 : ℂ) * (PsS la ga * Qq j la mu ga) := by
  ext n
  have hc : ∀ n, coeff n (Pp j la mu ga) = (Bc j la mu ga n : ℂ) := fun n => by
    rw [Pp, coeff_mk]
  have hq : ∀ n, coeff n (Qq j la mu ga) = ((j / 2 + n) * Bc j la mu ga n : ℂ) := fun n => by
    rw [Qq, map_add, coeff_th, coeff_C_mul, hc]; ring
  have hp : ∀ n, coeff n (PsS la ga) = (psc la ga n : ℂ) := fun n => by rw [PsS, coeff_mk]
  have hs : coeff n (Ss j la mu ga) = (j / 2 + n - 1) * ((j / 2 + n) * Bc j la mu ga n) +
      1 / 2 * ∑ k ∈ Finset.range (n + 1), (Bc j la mu ga k : ℂ) * (psc la ga (n - k) : ℂ) := by
    rw [Ss, map_add, map_add, coeff_th, coeff_C_mul, coeff_C_mul, hq,
      mul_comm (PsS la ga) (Pp j la mu ga), coeff_mul]
    simp only [hc, hp]
    rw [sum_anti (fun a b => ((Bc j la mu ga a : ℂ) * (psc la ga b : ℂ))) n]
    ring
  have hr : coeff n (PsS la ga * Qq j la mu ga) = ∑ k ∈ Finset.range (n + 1),
      (j / 2 + k : ℂ) * (Bc j la mu ga k : ℂ) * (psc la ga (n - k) : ℂ) := by
    rw [mul_comm (PsS la ga) (Qq j la mu ga), coeff_mul]
    simp only [hq, hp]
    rw [sum_anti (fun a b => ((j / 2 + a : ℂ) * (Bc j la mu ga a : ℂ) * (psc la ga b : ℂ))) n]
  rw [map_add, coeff_th, coeff_C_mul, hs, map_sub, map_neg, coeff_C_mul, coeff_C_mul, hr]
  cases n with
  | zero =>
    simp [Bc_zero, psc_zero, coeff_X_pow_mul']
    rcases hj with rfl | rfl | rfl <;> norm_num
  | succ n =>
    have h := congrArg (fun t : ℝ => (t : ℂ)) (Bc_rec' (la := la) (mu := mu) (ga := ga) j hj n)
    rw [Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ (n + 1), coeff_X_pow_mul', Nat.sub_self, psc_zero, hc]
    have e : (if 3 ≤ n + 1 then ((Bc j la mu ga (n + 1 - 3) : ℝ) : ℂ) else 0) =
        ((if 2 ≤ n then Bc j la mu ga (n - 2) else 0 : ℝ) : ℂ) := by
      by_cases h2 : 2 ≤ n
      · rw [if_pos h2, if_pos (by omega)]; congr 2
      · rw [if_neg h2, if_neg (by omega)]; simp
    rw [e]
    push_cast at h ⊢
    have e2 : ∑ x ∈ Finset.range (n + 1), (psc la ga (n + 1 - x) : ℂ) *
        ((j / 2 + (n + 1) : ℂ) - 1 - ((n + 1 - x : ℕ) : ℂ) / 2) * (Bc j la mu ga x : ℂ) =
        (j / 2 + (n + 1) - 2 : ℂ) / 2 * (∑ x ∈ Finset.range (n + 1),
          (Bc j la mu ga x : ℂ) * (psc la ga (n + 1 - x) : ℂ)) + 1 / 2 *
        ∑ x ∈ Finset.range (n + 1), (j / 2 + x : ℂ) * (Bc j la mu ga x : ℂ) *
          (psc la ga (n + 1 - x) : ℂ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' : x ≤ n + 1 := by have := Finset.mem_range.1 hx; omega
      rw [Nat.cast_sub hx']; push_cast; ring
    rw [e2] at h
    linear_combination h

theorem Qc_conv (k : ℕ) : ∑ i ∈ Finset.range (4 * k + 1), Qc ga i * Qc ga (4 * k - i) =
    ∑ i ∈ Finset.range (k + 1), ac ga i * ac ga (k - i) := by
  symm
  refine Finset.sum_of_injOn (fun i => 4 * i) (fun a _ b _ h => by simpa using h) ?_ ?_ ?_
  · intro i hi; simp at hi ⊢; omega
  · intro i hi hn
    have : ¬ 4 ∣ i := by
      rintro ⟨m, rfl⟩
      exact hn ⟨m, by simp at hi ⊢; omega, rfl⟩
    simp [Qc, this]
  · intro i hi
    have hi' : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
    have h1 : 4 * k - 4 * i = 4 * (k - i) := by omega
    simp [Qc, h1]

theorem ac_rec (n : ℕ) : ((4 * (n + 2 : ℝ) - 2) * (4 * (n + 2) - 3)) * ac ga (n + 2) =
    6 * ∑ i ∈ Finset.range (n + 2 + 1), ac ga i * ac ga (n + 2 - i) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have h0 : ac ga 0 = 1 := by simp [ac]
  simp only [Nat.sub_zero, Nat.sub_self, h0, mul_one, one_mul]
  have h : ac ga (n + 2) = 3 / ((4 * (n + 2) + 1) * (2 * (n + 2) - 3)) *
      ∑ i ∈ Finset.range (n + 1), ac ga (i + 1) * ac ga (n + 1 - i) := by
    rw [ac, Finset.sum_range]
  have e : ∑ i ∈ Finset.range (n + 1), ac ga (i + 1) * ac ga (n + 2 - (i + 1)) =
      ∑ i ∈ Finset.range (n + 1), ac ga (i + 1) * ac ga (n + 1 - i) :=
    Finset.sum_congr rfl fun i _ => by rw [show n + 2 - (i + 1) = n + 1 - i by omega]
  rw [e]
  have hD : ((4 * (n + 2 : ℝ) + 1) * (2 * (n + 2) - 3)) ≠ 0 := by
    have : (0 : ℝ) ≤ n := by positivity
    have h1 : 0 < 4 * (n + 2 : ℝ) + 1 := by positivity
    have h2 : 0 < 2 * (n + 2 : ℝ) - 3 := by linarith
    positivity
  rw [div_mul_eq_mul_div, eq_div_iff hD] at h
  linear_combination 2 * h

/-- second order equation for the lattice function -/
theorem QS_eq : th (th (QS ga) - C 2 * QS ga) - C 3 * (th (QS ga) - C 2 * QS ga) =
    C 6 * (QS ga * QS ga) - C (10 * ga : ℂ) * X ^ 4 := by
  ext m
  have hq : ∀ n, coeff n (QS ga) = (Qc ga n : ℂ) := fun n => by rw [QS, coeff_mk]
  simp only [map_sub, coeff_th, coeff_C_mul, hq, coeff_X_pow]
  rw [coeff_mul]
  simp only [hq]
  rw [sum_anti (fun a b => ((Qc ga a : ℂ) * (Qc ga b : ℂ))) m]
  by_cases h4 : 4 ∣ m
  · obtain ⟨k, rfl⟩ := h4
    have h := congrArg (fun t : ℝ => (t : ℂ)) (Qc_conv (ga := ga) k)
    push_cast at h
    rw [h]
    have hk : Qc ga (4 * k) = ac ga k := by simp [Qc]
    rw [hk]
    rcases k with _ | _ | n
    · simp [ac]; norm_num
    · simp [ac, Finset.sum_range_succ]; ring
    · have h := congrArg (fun t : ℝ => (t : ℂ)) (ac_rec (ga := ga) n)
      push_cast at h ⊢
      rw [if_neg (by omega)]
      linear_combination h
  · rw [Finset.sum_eq_zero, if_neg (by rintro rfl; exact h4 (dvd_refl _))]
    · simp [Qc, h4]
    · intro i hi
      by_cases h1 : 4 ∣ i
      · have : ¬ 4 ∣ m - i := by
          intro h2
          have := Finset.mem_range.1 hi
          exact h4 ((Nat.dvd_sub_iff_left (by omega) h1).1 h2)
        simp [Qc, this]
      · simp [Qc, h1]

theorem th_rs (c : ℂ) (A : PowerSeries ℂ) : th (rs c A) = rs c (th A) := by
  ext n; simp [rs]; ring

theorem rs_mul (c : ℂ) (A B : PowerSeries ℂ) : rs c (A * B) = rs c A * rs c B := by
  ext n
  rw [rs, coeff_mk, coeff_mul, coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [rs, rs, coeff_mk, coeff_mk, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]; ring

theorem rs_add (c : ℂ) (A B : PowerSeries ℂ) : rs c (A + B) = rs c A + rs c B := by
  ext n; simp [rs]; ring
theorem rs_C (c d : ℂ) : rs c (C d) = C d := by
  ext n; simp only [rs, coeff_C, coeff_mk]; split_ifs with h <;> simp [h]
theorem rs_neg (c : ℂ) (A : PowerSeries ℂ) : rs c (-A) = -rs c A := by
  ext n; simp [rs]
theorem rs_sub (c : ℂ) (A B : PowerSeries ℂ) : rs c (A - B) = rs c A - rs c B := by
  rw [sub_eq_add_neg, rs_add, rs_neg, sub_eq_add_neg]
theorem rs_X_pow (c : ℂ) (n : ℕ) : rs c (X ^ n) = C (c ^ n) * X ^ n := by
  ext m; rw [rs, coeff_mk, coeff_C_mul, coeff_X_pow]; split_ifs with h <;> simp [h]

theorem psc_odd {m : ℕ} (hm : ¬ 2 ∣ m) : psc la ga m = 0 := by
  have h4 : ¬ 4 ∣ m := fun h => hm ((by norm_num : 2 ∣ 4).trans h)
  have h2 : m ≠ 2 := fun h => hm (h ▸ dvd_refl _)
  simp [psc, Qc, h4, h2]

theorem rs_PsS : rs (-1) (PsS la ga) = PsS la ga := by
  ext m
  rw [rs, coeff_mk, PsS, coeff_mk]
  by_cases h : 2 ∣ m
  · rw [Even.neg_one_pow (even_iff_two_dvd.2 h), one_mul]
  · rw [psc_odd h]; simp

/-- the duality pairing -/
noncomputable def Hs (i j : ℕ) (la mu ga : ℝ) : PowerSeries ℂ :=
  Ss i la mu ga * rs (-1) (Pp j la mu ga) - Qq i la mu ga * rs (-1) (Qq j la mu ga)
    + Pp i la mu ga * rs (-1) (Ss j la mu ga)

theorem th_add (A B : PowerSeries ℂ) : th (A + B) = th A + th B := by
  ext n; simp; ring
theorem th_sub (A B : PowerSeries ℂ) : th (A - B) = th A - th B := by
  ext n; simp; ring

theorem Hs_eq (i j : ℕ) (hi : i = 1 ∨ i = 2 ∨ i = 3) (hj : j = 1 ∨ j = 2 ∨ j = 3) :
    th (Hs i j la mu ga) = C (2 - i / 2 - j / 2 : ℂ) * Hs i j la mu ga := by
  have p1 : ∀ j, th (Pp j la mu ga) = Qq j la mu ga - C (j / 2 : ℂ) * Pp j la mu ga := fun j => by
    rw [Qq]; ring
  have q1 : ∀ j, th (Qq j la mu ga) = Ss j la mu ga - C (j / 2 - 1 : ℂ) * Qq j la mu ga
      - C (1 / 2 : ℂ) * (PsS la ga * Pp j la mu ga) := fun j => by
    rw [Ss]; ring
  have s1 := fun j hj => eq_sub_of_add_eq (Ss_eq (la := la) (mu := mu) (ga := ga) j hj)
  unfold Hs
  simp only [th_add, th_sub, th_mul, th_rs, p1, q1, s1 i hi, s1 j hj, rs_add, rs_sub, rs_mul, rs_C,
    rs_neg, rs_X_pow, rs_PsS, map_sub]
  have c2 : (C (2 : ℂ) : PowerSeries ℂ) = 2 := map_ofNat C 2
  have c3 : (C ((-1 : ℂ) ^ 3) : PowerSeries ℂ) = -1 := by
    rw [show (-1 : ℂ) ^ 3 = -1 by norm_num, map_neg, map_one]
  rw [c2, c3, map_one]
  ring

theorem Hs_zero (i j : ℕ) (hi : i = 1 ∨ i = 2 ∨ i = 3) (hj : j = 1 ∨ j = 2 ∨ j = 3)
    (hij : i + j ≠ 4) : Hs i j la mu ga = 0 := by
  ext n
  have h := congrArg (coeff n) (Hs_eq (la := la) (mu := mu) (ga := ga) i j hi hj)
  rw [coeff_th, coeff_C_mul] at h
  have h' : ((n : ℂ) - (2 - i / 2 - j / 2)) * coeff n (Hs i j la mu ga) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 h' with h1 | h1
  · have h2 : (2 * n + i + j : ℂ) = 4 := by linear_combination 2 * h1
    have h3 : 2 * n + i + j = 4 := by exact_mod_cast h2
    have hn : n = 1 ∧ i = 1 ∧ j = 1 := by omega
    obtain ⟨rfl, rfl, rfl⟩ := hn
    have b0 : coeff 1 (Pp 1 la mu ga) = 0 := by simp [Pp, Bc_one]
    have b1 : coeff 1 (Qq 1 la mu ga) = 0 := by simp [Qq, b0]
    have b2 : coeff 1 (Ss 1 la mu ga) = 0 := by
      simp only [Ss, map_add, coeff_th, coeff_C_mul, b1]
      rw [coeff_mul]
      rw [sum_anti (fun a b => coeff a (PsS la ga) * coeff b (Pp 1 la mu ga)) 1]
      simp [Finset.sum_range_succ, b0, PsS, psc_one]
    simp only [Hs, map_add, map_sub, coeff_mul]
    rw [sum_anti (fun a b => coeff a (Ss 1 la mu ga) * coeff b (rs (-1) (Pp 1 la mu ga))) 1,
      sum_anti (fun a b => coeff a (Qq 1 la mu ga) * coeff b (rs (-1) (Qq 1 la mu ga))) 1,
      sum_anti (fun a b => coeff a (Pp 1 la mu ga) * coeff b (rs (-1) (Ss 1 la mu ga))) 1]
    simp [Finset.sum_range_succ, b0, b1, b2, rs]
  · simpa using h1

theorem Hs_const (i j : ℕ) (hi : i = 1 ∨ i = 2 ∨ i = 3) (hj : j = 1 ∨ j = 2 ∨ j = 3)
    (hij : i + j = 4) : Hs i j la mu ga = C (if i = 2 then -1 / 4 else 1 / 2 : ℂ) := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have p0 : ∀ j, constantCoeff (Pp j la mu ga) = 1 := fun j => by
      rw [← coeff_zero_eq_constantCoeff_apply]; simp [Pp, Bc_zero]
    have z0 : constantCoeff (PsS la ga) = 3 / 4 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; simp [PsS, psc_zero]
    have t0 : ∀ A, constantCoeff (th A) = 0 := fun A => by
      rw [← coeff_zero_eq_constantCoeff_apply]; simp
    have r0 : ∀ A, constantCoeff (rs (-1) A) = constantCoeff A := fun A => by
      rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]; simp [rs]
    have h : (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 1) := by omega
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Hs, Ss, Qq, p0, z0, t0, r0] <;> norm_num
  · have h := congrArg (coeff n) (Hs_eq (la := la) (mu := mu) (ga := ga) i j hi hj)
    rw [coeff_th, coeff_C_mul] at h
    have e : (2 - i / 2 - j / 2 : ℂ) = 0 := by
      have : (i + j : ℂ) = 4 := by exact_mod_cast hij
      linear_combination -(1 / 2 : ℂ) * this
    rw [e, zero_mul] at h
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [(mul_eq_zero.1 h).resolve_left hn', coeff_C, if_neg hn.ne']

end OX
end M_SER

section M_NUM
namespace OX

/-- fixed point ball, scale 2^50 -/
structure Bl where
  c : Int
  r : Nat
deriving DecidableEq, Repr

namespace Bl
def zero : Bl := ⟨0, 0⟩
def one : Bl := ⟨1125899906842624, 0⟩
def add (a b : Bl) : Bl := ⟨a.c + b.c, a.r + b.r⟩
def sub (a b : Bl) : Bl := ⟨a.c - b.c, a.r + b.r⟩
def neg (a : Bl) : Bl := ⟨-a.c, a.r⟩
def mul (a b : Bl) : Bl :=
  ⟨(a.c * b.c) / 1125899906842624,
    (a.c.natAbs * b.r + b.c.natAbs * a.r + a.r * b.r) / 1125899906842624 + 2⟩
def zs (a : Bl) (k : Int) : Bl := ⟨a.c * k, a.r * k.natAbs⟩
def dv (a : Bl) (d : Nat) : Bl := ⟨a.c / (d : Int), a.r / d + 2⟩
/-- strict evaluation -/
def seqN {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)
def seqZ {α : Type} (n : Int) (f : Int → α) : α :=
  match n with
  | Int.ofNat m => seqN m fun k => f (Int.ofNat k)
  | Int.negSucc m => seqN m fun k => f (Int.negSucc k)
def seq {α : Type} (a : Bl) (f : Bl → α) : α :=
  seqZ a.c fun c => seqN a.r fun r => f ⟨c, r⟩
end Bl

open Bl

/-- next lattice coefficient; list is reversed `[a_{n-1},...,a_1]` -/
def cvA : List Bl → List Bl → Bl → Bl
  | a :: l, b :: l', s => seq (add s (mul a b)) fun s => cvA l l' s
  | _, _, s => s

def alst : Nat → Bl → List Bl
  | 0, _ => []
  | 1, g => [g]
  | n + 2, g =>
    let l := alst (n + 1) g
    seq (dv (zs (cvA l l.reverse zero) 3) ((4 * (n + 2) + 1) * (2 * (n + 2) - 3))) fun x => x :: l

/-- `sum_k a_k (t-4k) B` -/
def goB : List Bl → List Bl → Int → Bl → Bl
  | a :: as, b :: l, t, s => seq (add s (zs (mul a b) t)) fun s => goB as (l.drop 3) (t - 4) s
  | _, _, _, s => s

def bstep (j : Nat) (la mu : Bl) (as : List Bl) (m : Nat) (l : List Bl) : Bl :=
  let e2 : Int := j + 2 * m
  let x := zs (mul la (l.getD 1 zero)) (e2 - 4)
  let y := zs (mul mu (l.getD 2 zero)) 2
  let z := dv (zs (goB as (l.drop 3) (e2 - 6) zero) 3) 4
  dv (zs (sub (sub x y) z) 4) ((j + 2 * m - 2) * (j + 2 * m - 1) * (j + 2 * m - 3))

/-- reversed list `[B_n,...,B_0]` -/
def blst (j : Nat) (la mu : Bl) (as : List Bl) : Nat → List Bl
  | 0 => [one]
  | 1 => [zero, one]
  | n + 2 =>
    let l := blst j la mu as (n + 1)
    seq (bstep j la mu as (n + 2) l) fun x => x :: l

structure V9 where
  p : Bl
  q : Bl
  s : Bl
  pr : Bl
  pi : Bl
  qr : Bl
  qi : Bl
  sr : Bl
  si : Bl

/-- Horner sums at 1 and I; `n` = index of the head -/
def hsum (j : Nat) : List Bl → Nat → V9 → V9
  | [], _, v => v
  | b :: l, n, v =>
    let e2 : Int := j + 2 * n
    seq (zs b e2) fun b1 => seq (zs b (e2 * (e2 - 2))) fun b2 =>
    seq (add v.p b) fun p => seq (add v.q b1) fun q => seq (add v.s b2) fun s =>
    seq (sub b v.pi) fun pr => seq v.pr fun pi => seq (sub b1 v.qi) fun qr => seq v.qr fun qi =>
    seq (sub b2 v.si) fun sr => seq v.sr fun si =>
    hsum j l (n - 1) ⟨p, q, s, pr, pi, qr, qi, sr, si⟩

def z9 : V9 := ⟨zero, zero, zero, zero, zero, zero, zero, zero, zero⟩

def la0 : Int := 1328970108756534
def mu0 : Int := 588278506730463
def ga0 : Int := 665240493687456

structure J3 where
  p : Bl
  q : Bl
  s : Bl

structure Vals where
  g12 : Bl
  g23 : Bl
  den : Bl
  num : Bl
  e1 : Bl
  e2 : Bl

def tl : Bl := ⟨0, 33554432⟩
def s3 : Bl := ⟨1950115842888490, 2⟩

def gm (a b : J3) : Bl := add (add (mul a.p b.s) (mul a.q b.q)) (mul a.s b.p)

def seqJ {α : Type} (a : J3) (f : J3 → α) : α :=
  seq a.p fun p => seq a.q fun q => seq a.s fun s => f ⟨p, q, s⟩

def fin3 (p q s h : Bl) : J3 := ⟨add p tl, add (dv q 2) tl, add (add (dv s 4) tl) (mul h (add p tl))⟩

/-- final values; `f1` is Psi(1)/2, `fi` is Psi(I)/2 -/
def vals (v1 v2 v3 : V9) (f1 fi : Bl) : Vals :=
  seqJ (fin3 v1.p v1.q v1.s f1) fun a1 => seqJ (fin3 v2.p v2.q v2.s f1) fun a2 =>
  seqJ (fin3 v3.p v3.q v3.s f1) fun a3 =>
  seqJ (fin3 v1.pr v1.qr v1.sr fi) fun r1 => seqJ (fin3 v2.pr v2.qr v2.sr fi) fun r2 =>
  seqJ (fin3 v3.pr v3.qr v3.sr fi) fun r3 =>
  seqJ (fin3 v1.pi v1.qi v1.si fi) fun i1 => seqJ (fin3 v2.pi v2.qi v2.si fi) fun i2 =>
  seqJ (fin3 v3.pi v3.qi v3.si fi) fun i3 =>
  seq (gm a1 a1) fun g11 => seq (gm a1 a2) fun g12 => seq (gm a1 a3) fun g13 =>
  seq (gm a2 a3) fun g23 => seq (gm a3 a3) fun g33 =>
  seq (sub (gm r1 r2) (gm i1 i2)) fun R12 => seq (add (gm r1 i2) (gm i1 r2)) fun I12 =>
  seq (sub (gm r2 r3) (gm i2 i3)) fun R23 => seq (add (gm r2 i3) (gm i2 r3)) fun I23 =>
  seq (sub (mul g13 g23) (mul g12 g33)) fun den => seq (sub (mul g11 g23) (mul g12 g13)) fun num =>
  let cr := sub s3 one
  let ci := add s3 one
  seq (sub (mul cr R12) (mul ci I12)) fun x12 => seq (add (mul cr I12) (mul ci R12)) fun y12 =>
  seq (sub (mul cr R23) (mul ci I23)) fun x23 => seq (add (mul cr I23) (mul ci R23)) fun y23 =>
  ⟨g12, g23, den, num, sub (mul den y12) (mul num x23), add (mul g23 x12) (mul g12 y23)⟩

def sumL : List Bl → Bl
  | [] => zero
  | a :: l => add a (sumL l)

def allv (as : List Bl) (la mu : Bl) : Vals :=
  seq (dv (zs (add one (add (sumL as) ⟨0, 1000⟩)) 3) 8) fun h => 
  vals (hsum 1 (blst 1 la mu as 52) 52 z9) (hsum 2 (blst 2 la mu as 52) 52 z9)
    (hsum 3 (blst 3 la mu as 52) 52 z9) (sub h (dv la 2)) (add h (dv la 2))

def aL : List Bl := (alst 15 ⟨ga0, 1200000⟩).reverse

def pos (a : Bl) : Bool := decide ((a.r : Int) < a.c)
def E1 (v : Vals) : Bl := add (zs v.e1 (-34)) (zs v.e2 9)
def E2 (v : Vals) : Bl := sub v.e1 (zs v.e2 9)

def EP : Int := 8589934592
def sub1 (as : List Bl) (k : Nat) : Bool :=
  let t : Int := -EP + (2 * k + 1) * 536870912
  let r : Nat := 536870912
  pos (E1 (allv as ⟨la0 + EP, 0⟩ ⟨mu0 + t, r⟩)) &&
  pos (neg (E1 (allv as ⟨la0 - EP, 0⟩ ⟨mu0 + t, r⟩))) &&
  pos (E2 (allv as ⟨la0 + t, r⟩ ⟨mu0 + EP, 0⟩)) &&
  pos (neg (E2 (allv as ⟨la0 + t, r⟩ ⟨mu0 - EP, 0⟩)))

def chkdiv (num den : Bl) (q : Int) (R : Nat) : Bool :=
  let x := add num (mul ⟨q, 0⟩ den)
  decide ((den.r : Int) < den.c) &&
  decide ((x.c.natAbs + x.r : Int) * 1125899906842624 ≤ (R : Int) * (den.c - den.r))

/-- disc, scale 2^50 -/
structure Db where
  a : Int
  b : Int
  r : Nat

namespace Db
def nm (u : Db) : Nat := max u.a.natAbs u.b.natAbs + (27 * min u.a.natAbs u.b.natAbs) / 64 + 1
def add (u v : Db) : Db := ⟨u.a + v.a, u.b + v.b, u.r + v.r⟩
def sub (u v : Db) : Db := ⟨u.a - v.a, u.b - v.b, u.r + v.r⟩
def neg (u : Db) : Db := ⟨-u.a, -u.b, u.r⟩
def conj (u : Db) : Db := ⟨u.a, -u.b, u.r⟩
def mul (u v : Db) : Db :=
  ⟨(u.a * v.a - u.b * v.b) / 1125899906842624, (u.a * v.b + u.b * v.a) / 1125899906842624,
    (nm u * v.r + nm v * u.r + u.r * v.r) / 1125899906842624 + 3⟩
def wd (u : Db) (t : Nat) : Db := ⟨u.a, u.b, u.r + t⟩
def dbl (u : Db) : Db := ⟨u.a + u.a, u.b + u.b, u.r + u.r⟩
def seq {α : Type} (u : Db) (f : Db → α) : α :=
  seqZ u.a fun a => seqZ u.b fun b => seqN u.r fun r => f ⟨a, b, r⟩
end Db

/-- Horner with two derivatives (`w` is half of the second derivative) -/
def hor (X : Db) : List Bl → Db → Db → Db → (Db → Db → Db → Bool) → Bool
  | [], v, d, w, f => f v d w
  | c :: l, v, d, w, f =>
    Db.seq (Db.add (Db.mul w X) d) fun w' => Db.seq (Db.add (Db.mul d X) v) fun d' =>
    Db.seq (Db.add (Db.mul v X) ⟨c.c, 0, c.r⟩) fun v' => hor X l v' d' w' f

/-- the same for absolute values at 36/25 -/
def horA : List Bl → Nat → Nat → Nat → Nat × Nat × Nat
  | [], v, d, w => (v, d, w)
  | c :: l, v, d, w => horA l (c.c.natAbs + c.r + v * 36 / 25 + 1) (v + d * 36 / 25 + 1) (d + w * 36 / 25 + 1)

structure V3 where
  x : Db
  y : Db
  z : Db

def det3 (f g h : V3) : Db :=
  Db.add (Db.add (Db.mul (Db.sub (Db.mul f.y g.z) (Db.mul f.z g.y)) h.x)
    (Db.mul (Db.sub (Db.mul f.z g.x) (Db.mul f.x g.z)) h.y))
    (Db.mul (Db.sub (Db.mul f.x g.y) (Db.mul f.y g.x)) h.z)

def bar (f : V3) : V3 := ⟨Db.conj f.x, Db.conj f.y, Db.neg (Db.conj f.z)⟩

structure Pl where
  l : List Bl
  v : Nat
  d : Nat
  w : Nat

def jets (P1 P2 P3 : Pl) (y : Db) (k : V3 → V3 → V3 → Bool) : Bool :=
  Db.seq (Db.mul y y) fun X =>
  hor X P1.l ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ fun v1 d1 w1 =>
  Db.seq (Db.wd v1 P1.v) fun v1 => Db.seq (Db.wd d1 P1.d) fun d1 => Db.seq (Db.wd w1 P1.w) fun w1 =>
  hor X P2.l ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ fun v2 d2 w2 =>
  Db.seq (Db.wd v2 P2.v) fun v2 => Db.seq (Db.wd d2 P2.d) fun d2 => Db.seq (Db.wd w2 P2.w) fun w2 =>
  hor X P3.l ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ fun v3 d3 w3 =>
  Db.seq (Db.wd v3 P3.v) fun v3 => Db.seq (Db.wd d3 P3.d) fun d3 => Db.seq (Db.wd w3 P3.w) fun w3 =>
  let y2 := Db.dbl y
  let X2 := Db.dbl X
  Db.seq (Db.mul y2 d1) fun e1 => Db.seq (Db.mul y2 d3) fun e3 =>
  Db.seq (Db.mul y v2) fun o => Db.seq (Db.add v2 (Db.mul X2 d2)) fun o1 =>
  Db.seq (Db.dbl (Db.add d1 (Db.dbl (Db.mul X2 w1)))) fun g1 => Db.seq (Db.dbl (Db.add d3 (Db.dbl (Db.mul X2 w3)))) fun g3 =>
  Db.seq (Db.mul y2 (Db.add (Db.add (Db.dbl d2) d2) (Db.dbl (Db.mul X2 w2)))) fun o2 =>
  k ⟨v1, o, v3⟩ ⟨e1, o1, e3⟩ ⟨g1, o2, g3⟩

/-- nonvanishing on the box with centre (a,b), half side h -/
def box (P1 P2 P3 : Pl) (a b : Int) (h : Nat) : Bool :=
  let H := h * 3 / 2
  decide (H ≤ 1351079888211148 ∧ a * a + b * b ≤ (1351079888211148 - H) * (1351079888211148 - H)) &&
  jets P1 P2 P3 ⟨a, b, 0⟩ fun f f1 _ =>
  Db.seq (det3 f (bar f) f1) fun C0 =>
  jets P1 P2 P3 ⟨a, b, H⟩ fun g g1 g2 =>
  Db.seq (det3 g (bar g) g2) fun D1 => Db.seq (det3 g (bar g1) g1) fun D2 =>
  let R := C0.r + ((Db.nm D1 + D1.r + Db.nm D2 + D2.r) * H) / 1125899906842624 + 1
  decide ((R * R : Int) < C0.a * C0.a + C0.b * C0.b)

def out (a b : Int) (h : Nat) : Bool :=
  let S : Int := 1267650600228229401496703205376
  (decide (S < (a - h) * (a - h) - (b + h) * (b + h)) && decide (0 ≤ a - h)) ||
  (decide (S < (b - h) * (b - h) - (a + h) * (a + h)) && decide (0 ≤ b - h)) ||
  (decide (S < 2 * (a - h) * (b - h)) && decide (0 ≤ a - h) && decide (0 ≤ b - h))

def quad (P1 P2 P3 : Pl) : Nat → Int → Int → Nat → Bool
  | 0, a, b, h => out a b h || box P1 P2 P3 a b h
  | n + 1, a, b, h => out a b h || (decide (h < 200000000000000) && box P1 P2 P3 a b h) ||
    (let h2 := h / 2
     quad P1 P2 P3 n (a - h2) (b - h2) h2 && quad P1 P2 P3 n (a - h2) (b + h2) h2 &&
     quad P1 P2 P3 n (a + h2) (b - h2) h2 && quad P1 P2 P3 n (a + h2) (b + h2) h2)

def cnt (P1 P2 P3 : Pl) : Nat → Int → Int → Nat → Nat
  | 0, _, _, _ => 1000000
  | n + 1, a, b, h => if out a b h then 0 else if (decide (h < 200000000000000) && box P1 P2 P3 a b h) then 1 else
    (let h2 := h / 2
     1 + cnt P1 P2 P3 n (a - h2) (b - h2) h2 + cnt P1 P2 P3 n (a - h2) (b + h2) h2 +
     cnt P1 P2 P3 n (a + h2) (b - h2) h2 + cnt P1 P2 P3 n (a + h2) (b + h2) h2)

/-- reversed coefficients of `A + be X B` -/
def comb (be : Bl) : List Bl → List Bl → List Bl
  | a :: l, b :: l' => add a (mul be b) :: comb be l l'
  | l, _ => l

def mkPl (NC N : Nat) (l : List Bl) : Pl :=
  let t := horA (l.take (N - NC) ++ List.replicate (NC + 1) Bl.zero) 3 6 15
  ⟨l.drop (N - NC), t.1, t.2.1, t.2.2⟩

/-! ### soundness of ball operations -/

def Enc (x : ℝ) (b : Bl) : Prop := |x * 1125899906842624 - b.c| ≤ b.r

namespace Bl
@[simp] theorem seqN_eq {α : Type} (n : Nat) (f : Nat → α) : seqN n f = f n := by
  cases n <;> rfl
@[simp] theorem seqZ_eq {α : Type} (n : Int) (f : Int → α) : seqZ n f = f n := by
  cases n <;> simp [seqZ]
@[simp] theorem seq_eq {α : Type} (a : Bl) (f : Bl → α) : seq a f = f a := by
  simp [seq]
end Bl

theorem Enc.zero : Enc 0 Bl.zero := by simp [Enc, Bl.zero]
theorem Enc.one : Enc 1 Bl.one := by simp [Enc, Bl.one]

theorem Enc.add {x y : ℝ} {a b : Bl} (hx : Enc x a) (hy : Enc y b) : Enc (x + y) (Bl.add a b) := by
  unfold Enc Bl.add at *
  push_cast
  calc _ = |(x * 1125899906842624 - a.c) + (y * 1125899906842624 - b.c)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hx hy)

theorem Enc.neg {x : ℝ} {a : Bl} (hx : Enc x a) : Enc (-x) (Bl.neg a) := by
  unfold Enc Bl.neg at *
  push_cast
  rw [← abs_neg]
  calc _ = |x * 1125899906842624 - a.c| := by ring_nf
    _ ≤ _ := hx

theorem Enc.sub {x y : ℝ} {a b : Bl} (hx : Enc x a) (hy : Enc y b) : Enc (x - y) (Bl.sub a b) := by
  unfold Enc Bl.sub at *
  push_cast
  calc _ = |(x * 1125899906842624 - a.c) - (y * 1125899906842624 - b.c)| := by ring_nf
    _ ≤ _ := (abs_sub _ _).trans (add_le_add hx hy)

theorem Enc.zs {x : ℝ} {a : Bl} (hx : Enc x a) (k : Int) : Enc (x * k) (Bl.zs a k) := by
  unfold Enc Bl.zs at *
  push_cast
  calc _ = |(x * 1125899906842624 - a.c) * k| := by ring_nf
    _ ≤ _ := by
      rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

theorem idiv_err (n : ℤ) (d : ℕ) (hd : 0 < d) : |(n : ℝ) / d - ((n / (d : ℤ) : ℤ) : ℝ)| ≤ 1 := by
  have h1 := Int.emod_add_mul_ediv n d
  have h2 := Int.emod_nonneg n (by omega : (d : ℤ) ≠ 0)
  have h3 := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < d)
  have h1' : ((n % (d : ℤ) : ℤ) : ℝ) + d * ((n / (d : ℤ) : ℤ) : ℝ) = n := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ ((n % (d : ℤ) : ℤ) : ℝ) := by exact_mod_cast h2
  have h3' : ((n % (d : ℤ) : ℤ) : ℝ) < d := by exact_mod_cast h3
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have e : (n : ℝ) / d - ((n / (d : ℤ) : ℤ) : ℝ) = ((n % (d : ℤ) : ℤ) : ℝ) / d := by
    field_simp; linarith
  rw [e, abs_of_nonneg (by positivity), div_le_one hd']
  exact h3'.le

theorem ndiv_err (n : ℕ) (d : ℕ) (hd : 0 < d) : (n : ℝ) / d ≤ ((n / d : ℕ) : ℝ) + 1 := by
  have := idiv_err n d hd
  have h2 := (abs_le.1 this).2
  have e : (((n : ℤ) / (d : ℤ) : ℤ) : ℝ) = ((n / d : ℕ) : ℝ) := by norm_cast
  rw [e] at h2
  push_cast at h2 ⊢
  linarith

theorem Enc.dv {x : ℝ} {a : Bl} (hx : Enc x a) (d : Nat) (hd : 0 < d) : Enc (x / d) (Bl.dv a d) := by
  unfold Enc Bl.dv at *
  have h1 := idiv_err a.c d hd
  have h2 := ndiv_err a.r d hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h3 : |(x * 1125899906842624 - a.c) / d| ≤ a.r / d := by
    rw [abs_div, abs_of_pos hd']; gcongr
  push_cast at *
  calc _ = |(x * 1125899906842624 - a.c) / d + ((a.c : ℝ) / d - ((a.c / (d : ℤ) : ℤ) : ℝ))| := by
        ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

theorem Enc.mul {x y : ℝ} {a b : Bl} (hx : Enc x a) (hy : Enc y b) : Enc (x * y) (Bl.mul a b) := by
  unfold Enc Bl.mul at *
  have h1 := idiv_err (a.c * b.c) 1125899906842624 (by norm_num)
  have h2 := ndiv_err (a.c.natAbs * b.r + b.c.natAbs * a.r + a.r * b.r) 1125899906842624
    (by norm_num)
  have ea : ((a.c.natAbs : ℕ) : ℝ) = |(a.c : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have eb : ((b.c.natAbs : ℕ) : ℝ) = |(b.c : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  push_cast at h1 h2 ⊢
  rw [ea, eb] at h2
  set u := x * 1125899906842624 - a.c
  set v := y * 1125899906842624 - b.c
  have h3 : |((a.c : ℝ) * v + b.c * u + u * v) / 1125899906842624| ≤
      (|(a.c : ℝ)| * b.r + |(b.c : ℝ)| * a.r + a.r * b.r) / 1125899906842624 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1125899906842624)]
    gcongr
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]; gcongr
    · rw [abs_mul]; gcongr
    · rw [abs_mul]; gcongr
  have e : x * y * 1125899906842624 = ((a.c : ℝ) * b.c) / 1125899906842624 +
      ((a.c : ℝ) * v + b.c * u + u * v) / 1125899906842624 := by
    simp only [u, v]; ring
  rw [e]
  calc _ = |((a.c : ℝ) * v + b.c * u + u * v) / 1125899906842624 +
        ((a.c : ℝ) * b.c / 1125899906842624 -
          ((a.c * b.c / 1125899906842624 : ℤ) : ℝ))| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

theorem Enc.cast {x y : ℝ} {a : Bl} (hx : Enc x a) (h : x = y) : Enc y a := h ▸ hx

theorem Enc.pos {x : ℝ} {a : Bl} (hx : Enc x a) (h : OX.pos a = true) : 0 < x := by
  unfold OX.pos at h
  unfold Enc at hx
  have h' : ((a.r : ℤ) : ℝ) < a.c := by exact_mod_cast of_decide_eq_true h
  have := (abs_le.1 hx).1
  push_cast at h'
  by_contra hc
  push Not at hc
  nlinarith

end OX
end M_NUM

section M_NB1
open PowerSeries
namespace OX
open Bl

/-! ### lists -/

def EL (F : ℕ → ℝ) (l : List Bl) : Prop := ∀ i < l.length, Enc (F i) (l.getD i zero)

theorem EL.nil (F : ℕ → ℝ) : EL F [] := by intro i hi; simp at hi

theorem EL_cons {F : ℕ → ℝ} {b : Bl} {l : List Bl} :
    EL F (b :: l) ↔ Enc (F 0) b ∧ EL (fun i => F (i + 1)) l := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by simp), fun i hi => ?_⟩
    simpa using h (i + 1) (by simpa using hi)
  · rintro ⟨h0, h1⟩ i hi
    cases i with
    | zero => simpa using h0
    | succ i => simpa using h1 i (by simpa using hi)

theorem EL.drop {F : ℕ → ℝ} {l : List Bl} (h : EL F l) (k : ℕ) :
    EL (fun i => F (i + k)) (l.drop k) := by
  intro i hi
  have hi' : i + k < l.length := by simp at hi; omega
  have := h (i + k) hi'
  simpa [List.getD_eq_getElem?_getD, add_comm] using this

theorem EL.congr {F G : ℕ → ℝ} {l : List Bl} (h : EL F l) (e : ∀ i < l.length, F i = G i) :
    EL G l := fun i hi => (h i hi).cast (e i hi)

theorem EL.reverse {F : ℕ → ℝ} {l : List Bl} (h : EL F l) :
    EL (fun i => F (l.length - 1 - i)) l.reverse := by
  intro i hi
  have hi' : i < l.length := by simpa using hi
  have := h (l.length - 1 - i) (by omega)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_reverse hi'] using this

theorem cvA_enc (l : List Bl) : ∀ (l' : List Bl) (F G : ℕ → ℝ) (s0 : ℝ) (s : Bl),
    l'.length = l.length → EL F l → EL G l' → Enc s0 s →
      Enc (s0 + ∑ i ∈ Finset.range l.length, F i * G i) (cvA l l' s) := by
  induction l with
  | nil =>
    intro l' F G s0 s h1 _ _ hs
    simpa [cvA] using hs
  | cons a l ih =>
    intro l' F G s0 s h1 hF hG hs
    cases l' with
    | nil => simp at h1
    | cons b l' =>
      rw [EL_cons] at hF hG
      rw [cvA, seq_eq]
      refine (ih l' _ _ (s0 + F 0 * G 0) _ (by simpa using h1) hF.2 hG.2
        (hs.add (hF.1.mul hG.1))).cast ?_
      rw [List.length_cons, Finset.sum_range_succ']; ring

theorem alst_len (n : ℕ) (g : Bl) : (alst n g).length = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => rw [alst]; simp [ih (n + 1) (by omega)]

theorem alst_enc {ga : ℝ} {g : Bl} (hg : Enc ga g) (n : ℕ) :
    EL (fun i => ac ga (n - i)) (alst n g) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact EL.nil _
    | 1 =>
      intro i hi
      have : i = 0 := by simpa [alst] using hi
      subst this
      simpa [alst, ac] using hg
    | n + 2 =>
      rw [alst]
      simp only [seq_eq]
      have h := ih (n + 1) (by omega)
      rw [EL_cons]
      refine ⟨?_, h.congr fun i _ => by congr 1; omega⟩
      have hc := cvA_enc _ _ _ _ 0 zero (by simp) h h.reverse Enc.zero
      have hd := ((hc.zs 3).dv ((4 * (n + 2) + 1) * (2 * (n + 2) - 3))
        (Nat.mul_pos (by omega) (by omega)))
      refine hd.cast ?_
      rw [alst_len, Nat.sub_zero, ac, Finset.sum_range, zero_add]
      have e : ∑ i : Fin (n + 1), ac ga (n + 1 - i.1) * ac ga (n + 1 - (n + 1 - 1 - i.1)) =
          ∑ i : Fin (n + 1), ac ga (i.1 + 1) * ac ga (n + 1 - i.1) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show n + 1 - (n + 1 - 1 - i.1) = i.1 + 1 by have := i.2; omega, mul_comm]
      rw [e]
      have : ((((4 * (n + 2) + 1) * (2 * (n + 2) - 3) : ℕ)) : ℝ) =
          (4 * (n + 2) + 1) * (2 * (n + 2) - 3) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]; push_cast; ring

theorem goB_enc (as : List Bl) : ∀ (l : List Bl) (A G : ℕ → ℝ) (t : ℤ) (s0 : ℝ) (s : Bl),
    EL A as → EL G l → Enc s0 s →
      Enc (s0 + ∑ k ∈ Finset.range as.length, if 4 * k < l.length then
        A k * G (4 * k) * (t - 4 * k) else 0) (goB as l t s) := by
  induction as with
  | nil => intro l A G t s0 s _ _ hs; simpa [goB] using hs
  | cons a as ih =>
    intro l A G t s0 s hA hG hs
    cases l with
    | nil => simpa [goB] using hs
    | cons b l =>
      rw [EL_cons] at hA hG
      rw [goB, seq_eq]
      refine (ih (l.drop 3) _ _ (t - 4) (s0 + A 0 * G 0 * t) _ hA.2 (hG.2.drop 3)
        (hs.add ((hA.1.mul hG.1).zs t))).cast ?_
      rw [List.length_cons, Finset.sum_range_succ']
      have e : ∀ k, (4 * k < (l.drop 3).length) ↔ (4 * (k + 1) < (b :: l).length) := fun k => by
        simp; omega
      simp only [e]
      rw [if_pos (by simp), mul_zero, add_assoc]
      congr 1
      rw [add_comm (∑ k ∈ _, _)]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs
        · rw [show 4 * k + 3 + 1 = 4 * (k + 1) by ring]; push_cast; ring
        · rfl

theorem Qc_sum (ga : ℝ) (g : ℕ → ℝ) (m K : ℕ) (hK : m < 4 * (K + 1)) :
    ∑ d ∈ Finset.range m, Qc ga (d + 1) * g (d + 1) = ∑ k ∈ Finset.range K,
      if 4 * (k + 1) ≤ m then ac ga (k + 1) * g (4 * (k + 1)) else 0 := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_of_injOn (fun k => 4 * k + 3) (fun a _ b _ h => by simpa using h) ?_ ?_ ?_
  · intro i hi; simp at hi ⊢; omega
  · intro i hi hn
    have : ¬ 4 ∣ i + 1 := by
      rintro ⟨c, hc⟩
      exact hn ⟨c - 1, by simp at hi ⊢; omega, by simp; omega⟩
    simp [Qc, this]
  · intro k hk
    have : 4 * k + 3 + 1 = 4 * (k + 1) := by ring
    simp only [this]
    simp [Qc]

theorem Bc_rec2 {la mu ga : ℝ} (j : ℕ) (hj : j = 1 ∨ j = 2 ∨ j = 3) (m K : ℕ) (hm : 2 ≤ m)
    (hK : m < 4 * (K + 1)) :
    (((j : ℝ) / 2 + m) - 1) * ((j / 2 + m) - 1 / 2) * ((j / 2 + m) - 3 / 2)
      * Bc j la mu ga m = la * (j / 2 + m - 2) * Bc j la mu ga (m - 2)
      - mu * (if 3 ≤ m then Bc j la mu ga (m - 3) else 0)
      - 3 / 4 * ∑ k ∈ Finset.range K, if 4 * (k + 1) ≤ m then
        ac ga (k + 1) * ((j / 2 + m - 1 - 2 * (k + 1)) * Bc j la mu ga (m - 4 * (k + 1))) else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h := Bc_rec' (la := la) (mu := mu) (ga := ga) j hj n
  push_cast
  rw [h]
  set g : ℕ → ℝ := fun d => ((j / 2 + (n + 1)) - 1 - (d : ℝ) / 2) * Bc j la mu ga (n + 1 - d) with hg
  have e1 : ∑ i ∈ Finset.range (n + 1), psc la ga (n + 1 - i) *
        ((j / 2 + (n + 1)) - 1 - ((n + 1 - i : ℕ) : ℝ) / 2) * Bc j la mu ga i =
      ∑ d ∈ Finset.range (n + 1), psc la ga (d + 1) * g (d + 1) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd' : d < n + 1 := by simpa using hd
    rw [show n + 1 - (n + 1 - 1 - d) = d + 1 by omega, hg]
    simp only
    rw [show n + 1 - (d + 1) = n + 1 - 1 - d by omega]; push_cast; ring
  have e2 : ∑ d ∈ Finset.range (n + 1), psc la ga (d + 1) * g (d + 1) =
      3 / 4 * ∑ d ∈ Finset.range (n + 1), Qc ga (d + 1) * g (d + 1) - la * g 2 := by
    rw [Finset.mul_sum]
    have : la * g 2 = ∑ d ∈ Finset.range (n + 1), if d = 1 then la * g 2 else 0 := by
      rw [Finset.sum_ite_eq' (Finset.range (n + 1)) 1, if_pos (by simp; omega)]
    rw [this, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [psc]
    by_cases hd : d = 1
    · subst hd; simp; ring
    · rw [if_neg (by omega), if_neg hd]; ring
  rw [e1, e2, Qc_sum ga g (n + 1) K hK]
  have e3 : ∀ k, g (4 * (k + 1)) = (j / 2 + (n + 1) - 1 - 2 * (k + 1)) *
      Bc j la mu ga (n + 1 - 4 * (k + 1)) := fun k => by
    simp only [hg]; push_cast; ring
  simp only [e3]
  have e4 : g 2 = (j / 2 + (n + 1) - 2) * Bc j la mu ga (n - 1) := by
    simp only [hg]; push_cast; ring
  rw [e4]
  have e5 : (if 3 ≤ n + 1 then Bc j la mu ga (n - 2) else 0) =
      (if 2 ≤ n then Bc j la mu ga (n - 2) else 0) := by
    by_cases h2 : 2 ≤ n
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]
  try rw [e5]
  ring

theorem blst_len (j : ℕ) (la mu : Bl) (as : List Bl) (n : ℕ) : (blst j la mu as n).length = n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => rw [blst]; simp [ih (n + 1) (by omega)]

theorem getD_enc {F : ℕ → ℝ} {l : List Bl} (h : EL F l) (i : ℕ) :
    Enc (if i < l.length then F i else 0) (l.getD i zero) := by
  by_cases hi : i < l.length
  · rw [if_pos hi]; exact h i hi
  · rw [if_neg hi, List.getD_eq_default _ _ (by omega)]; exact Enc.zero

theorem blst_enc {la mu ga : ℝ} {l m : Bl} {as : List Bl} (hl : Enc la l) (hm : Enc mu m)
    (ha : EL (fun i => ac ga (i + 1)) as) (j : ℕ) (hj : j = 1 ∨ j = 2 ∨ j = 3) (n : ℕ)
    (hn : n < 4 * (as.length + 1)) :
    EL (fun i => Bc j la mu ga (n - i)) (blst j l m as n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      rw [blst, EL_cons]
      exact ⟨by simpa [Bc_zero] using Enc.one, EL.nil _⟩
    | 1 =>
      rw [blst, EL_cons, EL_cons]
      exact ⟨by simpa [Bc_one] using Enc.zero, by simpa [Bc_zero] using Enc.one, EL.nil _⟩
    | n + 2 =>
      rw [blst]
      simp only [seq_eq]
      have h := ih (n + 1) (by omega) (by omega)
      have hlen := blst_len j l m as (n + 1)
      rw [EL_cons]
      refine ⟨?_, h.congr fun i _ => by congr 1; omega⟩
      unfold bstep
      simp only
      have hx := (hl.mul (getD_enc h 1)).zs (((j + 2 * (n + 2 : ℕ) : ℕ) : ℤ) - 4)
      have hy := (hm.mul (getD_enc h 2)).zs 2
      have hz := ((goB_enc as _ _ _ (((j + 2 * (n + 2 : ℕ) : ℕ) : ℤ) - 6) 0 zero ha (h.drop 3)
        Enc.zero).zs 3).dv 4 (by norm_num)
      have hD : 0 < (j + 2 * (n + 2) - 2) * (j + 2 * (n + 2) - 1) * (j + 2 * (n + 2) - 3) :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      have hw := (((hx.sub hy).sub hz).zs 4).dv _ hD
      refine hw.cast ?_
      have hr := Bc_rec2 (la := la) (mu := mu) (ga := ga) j hj (n + 2) as.length (by omega) hn
      have hDr : (((j + 2 * (n + 2) - 2) * (j + 2 * (n + 2) - 1) * (j + 2 * (n + 2) - 3) : ℕ) : ℝ) =
          8 * ((((j : ℝ) / 2 + (n + 2 : ℕ)) - 1) * ((j / 2 + (n + 2 : ℕ)) - 1 / 2) *
            ((j / 2 + (n + 2 : ℕ)) - 3 / 2)) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
          Nat.cast_sub (by omega)]
        push_cast; ring
      rw [hDr, div_eq_iff (by rw [← hDr]; exact_mod_cast hD.ne')]
      simp only [Nat.sub_zero]
      have hS : ∑ k ∈ Finset.range as.length, (if 4 * k < ((blst j l m as (n + 1)).drop 3).length then
            ac ga (k + 1) * Bc j la mu ga (n + 1 - (4 * k + 3)) * ((j : ℝ) + 2 * (n + 2) - 6 - 4 * k)
            else 0) = 2 * ∑ k ∈ Finset.range as.length, (if 4 * (k + 1) ≤ n + 2 then
            ac ga (k + 1) * ((j / 2 + (n + 2 : ℕ) - 1 - 2 * (k + 1)) *
              Bc j la mu ga (n + 2 - 4 * (k + 1))) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have : (4 * k < ((blst j l m as (n + 1)).drop 3).length) ↔ (4 * (k + 1) ≤ n + 2) := by
          rw [List.length_drop, hlen]; omega
        simp only [this]
        split_ifs
        · rw [show n + 1 - (4 * k + 3) = n + 2 - 4 * (k + 1) by omega]; push_cast; ring
        · simp
      push_cast at hS hr ⊢
      rw [zero_add, hS]
      rw [hlen, if_pos (by omega : 1 < n + 1 + 1)]
      by_cases h2 : 2 < n + 1 + 1
      · rw [if_pos (by omega)] at hr
        rw [if_pos h2]
        linear_combination -8 * hr
      · rw [if_neg (by omega)] at hr
        rw [if_neg h2]
        linear_combination -8 * hr

end OX
end M_NB1

section M_NB2
open PowerSeries
namespace OX
open Bl

structure Par (la mu ga : ℝ) : Prop where
  hla : Enc la ⟨la0, 8589934592⟩
  hmu : Enc mu ⟨mu0, 8589934592⟩
  hga : Enc ga ⟨ga0, 1200000⟩

theorem Par.la_le {la mu ga : ℝ} (h : Par la mu ga) : 0 < la ∧ la ≤ 119 / 100 := by
  have := abs_le.1 h.hla
  simp only [la0] at this
  push_cast at this
  constructor <;> linarith [this.1, this.2]

theorem Par.mu_le {la mu ga : ℝ} (h : Par la mu ga) : 0 < mu ∧ mu ≤ 53 / 100 := by
  have := abs_le.1 h.hmu
  simp only [mu0] at this
  push_cast at this
  constructor <;> linarith [this.1, this.2]

theorem ga_le {ga : ℝ} (h : Enc ga ⟨ga0, 1200000⟩) : 59 / 100 < ga ∧ ga ≤ 60 / 100 := by
  have := abs_le.1 h
  simp only [ga0] at this
  push_cast at this
  constructor <;> linarith [this.1, this.2]

theorem ac_nonneg {ga : ℝ} (h : 0 ≤ ga) (n : ℕ) : 0 ≤ ac ga n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [ac]
    | 1 => simpa [ac] using h
    | n + 2 =>
      rw [ac]
      have h1 : (0 : ℝ) ≤ n := by positivity
      have h2 : 0 < 2 * (n + 2 : ℝ) - 3 := by linarith
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
      exact mul_nonneg (ih _ (by have := i.2; omega)) (ih _ (by omega))

def chkA : List Bl → Nat → Bool
  | [], _ => true
  | b :: l, n => decide ((b.c + b.r) * 10000 ^ n ≤ 30 * 756 ^ n * 1125899906842624) && chkA l (n - 1)

def chkB : List Bl → Nat → Bool
  | [], _ => true
  | b :: l, n => decide (((b.c.natAbs + b.r : Nat)) * 20 ^ n ≤ 11 ^ n * 1125899906842624) && chkB l (n - 1)

theorem chkA_ok (l : List Bl) : ∀ (n : ℕ) (F : ℕ → ℝ), chkA l n = true → EL F l →
    ∀ i < l.length, F i ≤ 30 * (756 / 10000 : ℝ) ^ (n - i) := by
  induction l with
  | nil => intro n F _ _ i hi; simp at hi
  | cons b l ih =>
    intro n F h hF i hi
    rw [chkA, Bool.and_eq_true] at h
    rw [EL_cons] at hF
    cases i with
    | zero =>
      have h1 : ((b.c + b.r) * 10000 ^ n : ℤ) ≤ 30 * 756 ^ n * 1125899906842624 :=
        of_decide_eq_true h.1
      have h1' : ((b.c : ℝ) + b.r) * 10000 ^ n ≤ 30 * 756 ^ n * 1125899906842624 := by
        exact_mod_cast h1
      have h2 := (abs_le.1 hF.1).2
      rw [Nat.sub_zero, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      have h3 : F 0 * 1125899906842624 ≤ b.c + b.r := by linarith
      have h4 := (mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 10000 ^ n)).trans h1'
      nlinarith
    | succ i =>
      have := ih (n - 1) _ h.2 hF.2 i (by simpa using hi)
      rwa [show n - 1 - i = n - (i + 1) by omega] at this

theorem chkB_ok (l : List Bl) : ∀ (n : ℕ) (F : ℕ → ℝ), chkB l n = true → EL F l →
    ∀ i < l.length, |F i| ≤ (11 / 20 : ℝ) ^ (n - i) := by
  induction l with
  | nil => intro n F _ _ i hi; simp at hi
  | cons b l ih =>
    intro n F h hF i hi
    rw [chkB, Bool.and_eq_true] at h
    rw [EL_cons] at hF
    cases i with
    | zero =>
      have h1 : (b.c.natAbs + b.r) * 20 ^ n ≤ 11 ^ n * 1125899906842624 :=
        of_decide_eq_true h.1
      have h1' : (((b.c.natAbs : ℕ) : ℝ) + b.r) * 20 ^ n ≤ 11 ^ n * 1125899906842624 := by
        exact_mod_cast h1
      rw [Nat.cast_natAbs, Int.cast_abs] at h1'
      have h2 : |F 0 * 1125899906842624| ≤ |(b.c : ℝ)| + b.r := by
        have := abs_add_le (F 0 * 1125899906842624 - b.c) b.c
        rw [sub_add_cancel] at this
        have h5 := hF.1
        unfold Enc at h5
        linarith
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1125899906842624)] at h2
      rw [Nat.sub_zero, div_pow, le_div_iff₀ (by positivity)]
      have h4 := (mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 20 ^ n)).trans h1'
      nlinarith
    | succ i =>
      have := ih (n - 1) _ h.2 hF.2 i (by simpa using hi)
      rwa [show n - 1 - i = n - (i + 1) by omega] at this

set_option maxRecDepth 100000 in
theorem baseA : chkA (alst 12 ⟨ga0, 1200000⟩) 12 = true := by decide +kernel

theorem ac_le {ga : ℝ} (h : Enc ga ⟨ga0, 1200000⟩) (n : ℕ) :
    ac ga n ≤ 30 * (756 / 10000 : ℝ) ^ n := by
  have h0 : 0 ≤ ga := by linarith [(ga_le h).1]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ac]
    rcases Nat.lt_or_ge 12 n with h12 | h12
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [ac]
      have h1 : (11 : ℝ) ≤ n := by exact_mod_cast (by omega : 11 ≤ n)
      have h2 : 0 < 2 * (n + 2 : ℝ) - 3 := by linarith
      have hs : ∑ i : Fin (n + 1), ac ga (i.1 + 1) * ac ga (n + 1 - i.1) ≤
          ∑ i : Fin (n + 1), 900 * (756 / 10000 : ℝ) ^ (n + 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have a1 := ih (i.1 + 1) (by have := i.2; omega)
        have a2 := ih (n + 1 - i.1) (by omega)
        calc _ ≤ (30 * (756 / 10000 : ℝ) ^ (i.1 + 1)) * (30 * (756 / 10000 : ℝ) ^ (n + 1 - i.1)) :=
              mul_le_mul a1 a2 (ac_nonneg h0 _) (by positivity)
          _ = 900 * ((756 / 10000 : ℝ) ^ (i.1 + 1) * (756 / 10000 : ℝ) ^ (n + 1 - i.1)) := by ring
          _ = _ := by rw [← pow_add]; congr 2; have := i.2; omega
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      set Q := (756 / 10000 : ℝ) ^ (n + 2)
      have hQ : 0 < Q := by positivity
      push_cast at hs
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : 90 * ((n : ℝ) + 1) ≤ (4 * (n + 2) + 1) * (2 * (n + 2) - 3) := by nlinarith
      nlinarith
    · have := chkA_ok _ 12 _ baseA (alst_enc h 12) (12 - n) (by rw [alst_len]; omega)
      simpa [show 12 - (12 - n) = n by omega] using this

set_option maxRecDepth 100000 in
theorem baseB1 : chkB (blst 1 ⟨la0, 8589934592⟩ ⟨mu0, 8589934592⟩ aL 12) 12 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem baseB2 : chkB (blst 2 ⟨la0, 8589934592⟩ ⟨mu0, 8589934592⟩ aL 12) 12 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem baseB3 : chkB (blst 3 ⟨la0, 8589934592⟩ ⟨mu0, 8589934592⟩ aL 12) 12 = true := by
  decide +kernel

theorem aL_len : aL.length = 15 := by rw [aL, List.length_reverse, alst_len]

theorem aL_enc {ga : ℝ} (h : Enc ga ⟨ga0, 1200000⟩) : EL (fun i => ac ga (i + 1)) aL := by
  have := (alst_enc h 15).reverse
  refine this.congr fun i hi => ?_
  rw [List.length_reverse, alst_len] at hi
  rw [alst_len]; congr 1; omega

theorem geom_le (K : ℕ) : ∑ k ∈ Finset.range K, (8262 / 10000 : ℝ) ^ (k + 1) ≤ 4754 / 1000 := by
  have h : ∀ K : ℕ, ∑ k ∈ Finset.range K, (8262 / 10000 : ℝ) ^ (k + 1) =
      (8262 / 1738) * (1 - (8262 / 10000 : ℝ) ^ K) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h]
  have : (0 : ℝ) ≤ (8262 / 10000 : ℝ) ^ K := by positivity
  nlinarith

theorem Bc_le {la mu ga : ℝ} (h : Par la mu ga) (j : ℕ) (hj : j = 1 ∨ j = 2 ∨ j = 3) (n : ℕ) :
    |Bc j la mu ga n| ≤ (11 / 20 : ℝ) ^ n := by
  have h0 : 0 ≤ ga := by linarith [(ga_le h.hga).1]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge 12 n with h12 | h12
    · have hr := Bc_rec2 (la := la) (mu := mu) (ga := ga) j hj n n (by omega) (by omega)
      rw [if_pos (by omega)] at hr
      have hn : (13 : ℝ) ≤ n := by exact_mod_cast (by omega : 13 ≤ n)
      have hj1 : (1 : ℝ) / 2 ≤ (j : ℝ) / 2 := by
        have : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
        linarith
      set e : ℝ := (j : ℝ) / 2 + n with he
      have he1 : 27 / 2 ≤ e := by linarith
      set kp : ℝ := (11 / 20 : ℝ) ^ n with hkp
      have hkp0 : 0 < kp := by positivity
      have p2 : (11 / 20 : ℝ) ^ (n - 2) = kp * (400 / 121) := by
        rw [hkp, ← pow_sub_mul_pow (11 / 20 : ℝ) (by omega : 2 ≤ n)]; norm_num [mul_assoc]
      have p3 : (11 / 20 : ℝ) ^ (n - 3) = kp * (8000 / 1331) := by
        rw [hkp, ← pow_sub_mul_pow (11 / 20 : ℝ) (by omega : 3 ≤ n)]; norm_num [mul_assoc]
      have b2 := ih (n - 2) (by omega)
      have b3 := ih (n - 3) (by omega)
      rw [p2] at b2
      rw [p3] at b3
      have hS : |∑ k ∈ Finset.range n, (if 4 * (k + 1) ≤ n then
          ac ga (k + 1) * ((e - 1 - 2 * (k + 1)) * Bc j la mu ga (n - 4 * (k + 1))) else 0)| ≤
          ∑ k ∈ Finset.range n, 30 * (e - 1) * kp * (8262 / 10000 : ℝ) ^ (k + 1) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        split_ifs with hk
        · have hk' : 4 * ((k : ℝ) + 1) ≤ n := by exact_mod_cast hk
          have hk0 : (0 : ℝ) ≤ k := by positivity
          have b := ih (n - 4 * (k + 1)) (by omega)
          have a1 := ac_le h.hga (k + 1)
          have a0 := ac_nonneg h0 (k + 1)
          have e1 : |e - 1 - 2 * ((k : ℝ) + 1)| ≤ e - 1 := by
            rw [abs_le]; constructor <;> linarith
          have e2 : (11 / 20 : ℝ) ^ (n - 4 * (k + 1)) * ((14641 / 160000 : ℝ)) ^ (k + 1) = kp := by
            rw [hkp, ← pow_sub_mul_pow (11 / 20 : ℝ) hk, pow_mul]; norm_num
          rw [abs_mul, abs_mul, abs_of_nonneg a0]
          calc _ ≤ (30 * (756 / 10000 : ℝ) ^ (k + 1)) *
                ((e - 1) * (11 / 20 : ℝ) ^ (n - 4 * (k + 1))) := by
                refine mul_le_mul a1 (mul_le_mul e1 b (abs_nonneg _) (by linarith))
                  (by positivity) (by positivity)
            _ ≤ (30 * ((8262 / 10000 : ℝ) ^ (k + 1) * (14641 / 160000 : ℝ) ^ (k + 1))) *
                ((e - 1) * (11 / 20 : ℝ) ^ (n - 4 * (k + 1))) := by
                rw [← mul_pow]
                have : 0 ≤ e - 1 := by linarith
                gcongr
                norm_num
            _ = 30 * (e - 1) * ((11 / 20 : ℝ) ^ (n - 4 * (k + 1)) * (14641 / 160000 : ℝ) ^ (k + 1))
                  * (8262 / 10000 : ℝ) ^ (k + 1) := by ring
            _ = _ := by rw [e2]
        · rw [abs_zero]
          have : 0 ≤ e - 1 := by linarith
          positivity
      rw [← Finset.mul_sum] at hS
      have hS2 := hS.trans (mul_le_mul_of_nonneg_left (geom_le n)
        (by have : 0 ≤ e - 1 := by linarith
            positivity : 0 ≤ 30 * (e - 1) * kp))
      set S := ∑ k ∈ Finset.range n, (if 4 * (k + 1) ≤ n then
          ac ga (k + 1) * ((e - 1 - 2 * (k + 1)) * Bc j la mu ga (n - 4 * (k + 1))) else 0) with hSd
      have hl := h.la_le
      have hm := h.mu_le
      have hD : 0 < (e - 1) * (e - 1 / 2) * (e - 3 / 2) := by
        have h1 : 0 < e - 1 := by linarith
        have h2 : 0 < e - 1 / 2 := by linarith
        have h3 : 0 < e - 3 / 2 := by linarith
        positivity
      have t1 : |la * (e - 2) * Bc j la mu ga (n - 2)| ≤ 119 / 100 * (e - 1) * (kp * (400 / 121)) := by
        rw [abs_mul, abs_mul, abs_of_pos hl.1, abs_of_pos (by linarith : 0 < e - 2)]
        refine mul_le_mul ?_ b2 (abs_nonneg _) (by have : 0 ≤ e - 1 := by linarith
                                                   positivity)
        exact mul_le_mul hl.2 (by linarith) (by linarith) (by norm_num)
      have t2 : |mu * Bc j la mu ga (n - 3)| ≤ 53 / 100 * (kp * (8000 / 1331)) := by
        rw [abs_mul, abs_of_pos hm.1]
        exact mul_le_mul hm.2 b3 (abs_nonneg _) (by norm_num)
      have hmain : |(e - 1) * (e - 1 / 2) * (e - 3 / 2) * Bc j la mu ga n| ≤
          (e - 1) * (e - 1 / 2) * (e - 3 / 2) * kp := by
        rw [hr]
        refine (abs_sub _ _).trans ?_
        have t3 := (abs_sub (la * (e - 2) * Bc j la mu ga (n - 2)) (mu * Bc j la mu ga (n - 3)))
        rw [abs_mul (3 / 4 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
        have t4 : 119 / 100 * (e - 1) * (kp * (400 / 121)) + 53 / 100 * (kp * (8000 / 1331)) +
            3 / 4 * (30 * (e - 1) * kp * (4754 / 1000)) ≤ (e - 1) * (e - 1 / 2) * (e - 3 / 2) * kp := by
          have : 119 / 100 * (e - 1) * (400 / 121) + 53 / 100 * (8000 / 1331) +
            3 / 4 * (30 * (e - 1) * (4754 / 1000)) ≤ (e - 1) * ((e - 1 / 2) * (e - 3 / 2)) := by
            have h5 : 132 ≤ (e - 1 / 2) * (e - 3 / 2) := by nlinarith
            nlinarith
          nlinarith
        linarith
      rw [abs_mul, abs_of_pos hD] at hmain
      exact le_of_mul_le_mul_left hmain hD
    · have key : ∀ l, chkB l 12 = true → l.length = 13 → EL (fun i => Bc j la mu ga (12 - i)) l →
          |Bc j la mu ga n| ≤ (11 / 20 : ℝ) ^ n := fun l h1 h2 h3 => by
        have := chkB_ok _ 12 _ h1 h3 (12 - n) (by omega)
        simpa [show 12 - (12 - n) = n by omega] using this
      have hb := blst_enc h.hla h.hmu (aL_enc h.hga) j hj 12 (by rw [aL_len]; norm_num)
      rcases hj with rfl | rfl | rfl
      · exact key _ baseB1 (blst_len _ _ _ _ _) hb
      · exact key _ baseB2 (blst_len _ _ _ _ _) hb
      · exact key _ baseB3 (blst_len _ _ _ _ _) hb

end OX
end M_NB2

section M_NB3
open PowerSeries
namespace OX
open Bl

def EC (z : ℂ) (a b : Bl) : Prop := Enc z.re a ∧ Enc z.im b

theorem EC.zero : EC 0 Bl.zero Bl.zero := ⟨by simpa using Enc.zero, by simpa using Enc.zero⟩

theorem EC.step {z : ℂ} {a b c : Bl} {t : ℝ} (hz : EC z a b) (ht : Enc t c) :
    EC (t + Complex.I * z) (sub c b) a := by
  constructor
  · exact (ht.sub hz.2).cast (by simp; ring)
  · exact hz.1.cast (by simp)

theorem hsum_enc (j : ℕ) (l : List Bl) : ∀ (F : ℕ → ℝ) (v : V9) (p q s : ℝ) (P Q S : ℂ),
    EL (fun i => F (l.length - 1 - i)) l → Enc p v.p → Enc q v.q → Enc s v.s →
    EC P v.pr v.pi → EC Q v.qr v.qi → EC S v.sr v.si →
    Enc (p + ∑ i ∈ Finset.range l.length, F i) (hsum j l (l.length - 1) v).p ∧
    Enc (q + ∑ i ∈ Finset.range l.length, F i * (j + 2 * i)) (hsum j l (l.length - 1) v).q ∧
    Enc (s + ∑ i ∈ Finset.range l.length, F i * ((j + 2 * i) * (j + 2 * i - 2)))
      (hsum j l (l.length - 1) v).s ∧
    EC (∑ i ∈ Finset.range l.length, (F i : ℂ) * Complex.I ^ i + Complex.I ^ l.length * P)
      (hsum j l (l.length - 1) v).pr (hsum j l (l.length - 1) v).pi ∧
    EC (∑ i ∈ Finset.range l.length, ((F i * (j + 2 * i) : ℝ) : ℂ) * Complex.I ^ i
      + Complex.I ^ l.length * Q)
      (hsum j l (l.length - 1) v).qr (hsum j l (l.length - 1) v).qi ∧
    EC (∑ i ∈ Finset.range l.length, ((F i * ((j + 2 * i) * (j + 2 * i - 2)) : ℝ) : ℂ)
      * Complex.I ^ i + Complex.I ^ l.length * S)
      (hsum j l (l.length - 1) v).sr (hsum j l (l.length - 1) v).si := by
  induction l with
  | nil =>
    intro F v p q s P Q S _ h1 h2 h3 h4 h5 h6
    simpa [hsum] using ⟨h1, h2, h3, h4, h5, h6⟩
  | cons b l ih =>
    intro F v p q s P Q S hF h1 h2 h3 h4 h5 h6
    rw [EL_cons] at hF
    simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero] at hF ⊢
    rw [hsum]
    simp only [seq_eq]
    have hb := hF.1
    have hb1 := hb.zs ((j : ℤ) + 2 * (l.length : ℕ))
    have hb2 := hb.zs (((j : ℤ) + 2 * (l.length : ℕ)) * ((j : ℤ) + 2 * (l.length : ℕ) - 2))
    have := ih F ⟨add v.p b, add v.q (zs b ((j : ℤ) + 2 * (l.length : ℕ))),
      add v.s (zs b (((j : ℤ) + 2 * (l.length : ℕ)) * ((j : ℤ) + 2 * (l.length : ℕ) - 2))),
      sub b v.pi, v.pr, sub (zs b ((j : ℤ) + 2 * (l.length : ℕ))) v.qi, v.qr,
      sub (zs b (((j : ℤ) + 2 * (l.length : ℕ)) * ((j : ℤ) + 2 * (l.length : ℕ) - 2))) v.si, v.sr⟩
      _ _ _ _ _ _ (hF.2.congr fun i _ => by congr 1; omega) (h1.add hb) (h2.add hb1)
      (h3.add hb2) (h4.step hb) (h5.step hb1) (h6.step hb2)
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := this
    simp only [Finset.sum_range_succ]
    refine ⟨r1.cast ?_, r2.cast ?_, r3.cast ?_, ?_, ?_, ?_⟩
    · ring
    · push_cast; ring
    · push_cast; ring
    · convert r4 using 1; push_cast; ring
    · convert r5 using 1; push_cast; ring
    · convert r6 using 1; push_cast; ring

theorem pw_le (n : ℕ) : ((53 + n : ℕ) + 2 : ℝ) ^ 2 * (11 / 20 : ℝ) ^ (53 + n) ≤
    3025 * (11 / 20 : ℝ) ^ 53 * (3 / 5 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h0 : (0 : ℝ) ≤ n := by positivity
    have h1 : ((53 + (n + 1) : ℕ) + 2 : ℝ) ^ 2 * (11 / 20) ≤ ((53 + n : ℕ) + 2 : ℝ) ^ 2 * (3 / 5) := by
      push_cast; nlinarith
    have h2 : (0 : ℝ) < (11 / 20 : ℝ) ^ (53 + n) := by positivity
    calc _ = (((53 + (n + 1) : ℕ) + 2 : ℝ) ^ 2 * (11 / 20)) * (11 / 20 : ℝ) ^ (53 + n) := by
          rw [← add_assoc, pow_succ]; ring
      _ ≤ (((53 + n : ℕ) + 2 : ℝ) ^ 2 * (3 / 5)) * (11 / 20 : ℝ) ^ (53 + n) := by gcongr
      _ = (((53 + n : ℕ) + 2 : ℝ) ^ 2 * (11 / 20 : ℝ) ^ (53 + n)) * (3 / 5) := by ring
      _ ≤ _ := by rw [pow_succ (3 / 5 : ℝ) n]; linarith

theorem tail_le (c : ℕ → ℂ) (h : ∀ n, ‖c n‖ ≤ ((n : ℝ) + 2) ^ 2 * (11 / 20 : ℝ) ^ n) :
    ‖∑' n, c n - ∑ n ∈ Finset.range 53, c n‖ ≤ 1 / 33554432 := by
  have hg : HasSum (fun n : ℕ => 3025 * (11 / 20 : ℝ) ^ 53 * (3 / 5 : ℝ) ^ n)
      (3025 * (11 / 20 : ℝ) ^ 53 * (1 - 3 / 5)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hb : ∀ n, ‖c (n + 53)‖ ≤ 3025 * (11 / 20 : ℝ) ^ 53 * (3 / 5 : ℝ) ^ n := fun n => by
    have := (h (53 + n)).trans (pw_le n)
    rwa [add_comm 53 n] at this
  have hs : Summable c := (summable_nat_add_iff 53).1 (Summable.of_norm_bounded hg.summable hb)
  rw [← hs.sum_add_tsum_nat_add 53, add_sub_cancel_left]
  refine (tsum_of_norm_bounded hg hb).trans ?_
  norm_num

theorem tl_enc {x : ℝ} (h : |x| ≤ 1 / 33554432) : Enc x tl := by
  unfold Enc tl
  push_cast
  rw [sub_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1125899906842624)]
  linarith

theorem tl_ec {z : ℂ} (h : ‖z‖ ≤ 1 / 33554432) : EC z tl tl :=
  ⟨tl_enc ((Complex.abs_re_le_norm z).trans h), tl_enc ((Complex.abs_im_le_norm z).trans h)⟩

theorem EC.add {z w : ℂ} {a b c d : Bl} (hz : EC z a b) (hw : EC w c d) :
    EC (z + w) (Bl.add a c) (Bl.add b d) :=
  ⟨(hz.1.add hw.1).cast (by simp), (hz.2.add hw.2).cast (by simp)⟩

theorem EC.rsmul {z : ℂ} {a b c : Bl} {t : ℝ} (ht : Enc t c) (hz : EC z a b) :
    EC (t * z) (Bl.mul c a) (Bl.mul c b) :=
  ⟨(ht.mul hz.1).cast (by simp), (ht.mul hz.2).cast (by simp)⟩

theorem EC.dv {z : ℂ} {a b : Bl} (hz : EC z a b) (d : ℕ) (hd : 0 < d) :
    EC (z / d) (Bl.dv a d) (Bl.dv b d) :=
  ⟨(hz.1.dv d hd).cast (by simp), (hz.2.dv d hd).cast (by simp)⟩

variable {la mu ga : ℝ}

theorem coeff_Pp (j n : ℕ) : coeff n (Pp j la mu ga) = (Bc j la mu ga n : ℂ) := by
  rw [Pp, coeff_mk]
theorem coeff_Qq (j n : ℕ) :
    coeff n (Qq j la mu ga) = ((j / 2 + n : ℝ) * Bc j la mu ga n : ℝ) := by
  rw [Qq, map_add, coeff_th, coeff_C_mul, coeff_Pp]; push_cast; ring

/-- `Ss` without the potential term -/
noncomputable def S0 (j : ℕ) (la mu ga : ℝ) : PowerSeries ℂ :=
  th (Qq j la mu ga) + C (j / 2 - 1 : ℂ) * Qq j la mu ga

theorem coeff_S0 (j n : ℕ) :
    coeff n (S0 j la mu ga) = ((j / 2 + n - 1 : ℝ) * ((j / 2 + n : ℝ) * Bc j la mu ga n) : ℝ) := by
  rw [S0, map_add, coeff_th, coeff_C_mul, coeff_Qq]; push_cast; ring

theorem j_bd {j : ℕ} (hj : j = 1 ∨ j = 2 ∨ j = 3) : (1 : ℝ) / 2 ≤ (j : ℝ) / 2 ∧ (j : ℝ) / 2 ≤ 3 / 2 := by
  rcases hj with rfl | rfl | rfl <;> constructor <;> norm_num

theorem bdP (h : Par la mu ga) {j : ℕ} (hj : j = 1 ∨ j = 2 ∨ j = 3) (n : ℕ) :
    ‖coeff n (Pp j la mu ga)‖ ≤ ((n : ℝ) + 2) ^ 2 * (11 / 20 : ℝ) ^ n := by
  rw [coeff_Pp, Complex.norm_real, Real.norm_eq_abs]
  refine (Bc_le h j hj n).trans ?_
  have h0 : (0 : ℝ) ≤ n := by positivity
  have : (0 : ℝ) < (11 / 20 : ℝ) ^ n := by positivity
  have h2 : 1 ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
  nlinarith

theorem bdQ (h : Par la mu ga) {j : ℕ} (hj : j = 1 ∨ j = 2 ∨ j = 3) (n : ℕ) :
    ‖coeff n (Qq j la mu ga)‖ ≤ ((n : ℝ) + 2) ^ 2 * (11 / 20 : ℝ) ^ n := by
  rw [coeff_Qq, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have h0 : (0 : ℝ) ≤ n := by positivity
  have hb := j_bd hj
  refine mul_le_mul ?_ (Bc_le h j hj n) (abs_nonneg _) (by positivity)
  rw [abs_of_nonneg (by linarith)]
  nlinarith

theorem bdS (h : Par la mu ga) {j : ℕ} (hj : j = 1 ∨ j = 2 ∨ j = 3) (n : ℕ) :
    ‖coeff n (S0 j la mu ga)‖ ≤ ((n : ℝ) + 2) ^ 2 * (11 / 20 : ℝ) ^ n := by
  rw [coeff_S0, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc, abs_mul]
  have h0 : (0 : ℝ) ≤ n := by positivity
  have hb := j_bd hj
  refine mul_le_mul ?_ (Bc_le h j hj n) (abs_nonneg _) (by positivity)
  rw [abs_le]
  constructor <;> nlinarith

theorem Good.of_bd {A : PowerSeries ℂ}
    (h : ∀ n, ‖coeff n A‖ ≤ ((n : ℝ) + 2) ^ 2 * (11 / 20 : ℝ) ^ n) : Good A := by
  intro r h0 h1
  have hr : (11 / 20 : ℝ) * r < 1 := by linarith
  have hr0 : 0 ≤ (11 / 20 : ℝ) * r := by positivity
  have hn : ‖(11 / 20 : ℝ) * r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have s2 := summable_pow_mul_geometric_of_norm_lt_one 2 hn
  have s1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have s0 := summable_pow_mul_geometric_of_norm_lt_one 0 hn
  refine Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => mul_le_mul_of_nonneg_right (h n) (by positivity)) ?_
  refine ((s2.add (s1.mul_left 4)).add (s0.mul_left 4)).congr fun n => ?_
  rw [mul_pow]; ring

theorem gP (h : Par la mu ga) {j : ℕ} (hj : j = 1 ∨ j = 2 ∨ j = 3) : Good (Pp j la mu ga) :=
  Good.of_bd (bdP h hj)
theorem gQ (h : Par la mu ga) {j : ℕ} (hj : j = 1 ∨ j = 2 ∨ j = 3) : Good (Qq j la mu ga) :=
  Good.of_bd (bdQ h hj)
theorem gS0 (h : Par la mu ga) {j : ℕ} (hj : j = 1 ∨ j = 2 ∨ j = 3) : Good (S0 j la mu ga) :=
  Good.of_bd (bdS h hj)

theorem gQS (h : Enc ga ⟨ga0, 1200000⟩) : Good (QS ga) := by
  refine Good.of_le (K := 30) fun n => ?_
  rw [QS, coeff_mk, Complex.norm_real, Real.norm_eq_abs, Qc]
  split_ifs with h4
  · obtain ⟨k, rfl⟩ := h4
    rw [Nat.mul_div_cancel_left _ (by norm_num), abs_of_nonneg
      (ac_nonneg (by linarith [(ga_le h).1]) _), pow_mul]
    refine (ac_le h k).trans ?_
    gcongr
    norm_num
  · rw [abs_zero]; positivity

theorem gPs (h : Enc ga ⟨ga0, 1200000⟩) : Good (PsS la ga) := by
  rw [PsS_eq]
  exact ((gQS h).smul _).sub ((Good.X.pow 2).smul _)

theorem Ss_split (j : ℕ) : Ss j la mu ga = S0 j la mu ga + C (1 / 2 : ℂ) * (PsS la ga * Pp j la mu ga) := rfl

theorem gS (h : Par la mu ga) {j : ℕ} (hj : j = 1 ∨ j = 2 ∨ j = 3) : Good (Ss j la mu ga) := by
  rw [Ss_split]
  exact (gS0 h hj).add (((gPs h.hga).mul (gP h hj)).smul _)

theorem ev_Ss (h : Par la mu ga) {j : ℕ} (hj : j = 1 ∨ j = 2 ∨ j = 3) {x : ℂ} (hx : ‖x‖ < 5 / 3) :
    ev (Ss j la mu ga) x = ev (S0 j la mu ga) x + ev (PsS la ga) x / 2 * ev (Pp j la mu ga) x := by
  rw [Ss_split, ev_add (gS0 h hj) (((gPs h.hga).mul (gP h hj)).smul _) hx, ev_C_mul,
    ev_mul (gPs h.hga) (gP h hj) hx]
  ring

theorem ev_QS (x : ℂ) : ev (QS ga) x = ∑' k, (ac ga k : ℂ) * (x ^ 4) ^ k := by
  unfold ev
  have hi : Function.Injective (fun k : ℕ => 4 * k) := fun a b h => by simpa using h
  rw [← hi.tsum_eq]
  · refine tsum_congr fun k => ?_
    rw [QS, coeff_mk, Qc, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by norm_num), pow_mul]
  · intro n hn
    by_contra hc
    apply hn
    have : ¬ 4 ∣ n := by rintro ⟨k, rfl⟩; exact hc ⟨k, rfl⟩
    simp [QS, Qc, this]

theorem ev_PsS (h : Enc ga ⟨ga0, 1200000⟩) {x : ℂ} (hx : ‖x‖ < 5 / 3) :
    ev (PsS la ga) x = 3 / 4 * ev (QS ga) x - la * x ^ 2 := by
  rw [PsS_eq, ev_sub ((gQS h).smul _) ((Good.X.pow 2).smul _) hx, ev_C_mul, ev_C_mul, ev_X_pow]

end OX
end M_NB3

section M_NB4
open PowerSeries
namespace OX
open Bl

variable {la mu ga : ℝ}

theorem ev_split {A : PowerSeries ℂ}
    (h : ∀ n, ‖coeff n A‖ ≤ ((n : ℝ) + 2) ^ 2 * (11 / 20 : ℝ) ^ n) {x : ℂ} (hx : ‖x‖ = 1) :
    ∃ t : ℂ, ‖t‖ ≤ 1 / 33554432 ∧ ev A x = ∑ n ∈ Finset.range 53, coeff n A * x ^ n + t := by
  refine ⟨_, tail_le (fun n => coeff n A * x ^ n) (fun n => ?_), ?_⟩
  · rw [norm_mul, norm_pow, hx, one_pow, mul_one]; exact h n
  · unfold ev; ring

theorem aL_h (h : Enc ga ⟨ga0, 1200000⟩) (j : ℕ) (hj : j = 1 ∨ j = 2 ∨ j = 3) {l m : Bl}
    (hl : Enc la l) (hm : Enc mu m) :
    EL (fun i => Bc j la mu ga ((blst j l m aL 52).length - 1 - i)) (blst j l m aL 52) := by
  have := blst_enc hl hm (aL_enc h) j hj 52 (by rw [aL_len]; norm_num)
  rwa [blst_len]

theorem val1 (h : Par la mu ga) (j : ℕ) (hj : j = 1 ∨ j = 2 ∨ j = 3) {l m : Bl}
    (hl : Enc la l) (hm : Enc mu m) (w : V9) (hw : w = hsum j (blst j l m aL 52) 52 z9) :
    (Enc (ev (Pp j la mu ga) 1).re (add w.p tl) ∧ Enc (ev (Qq j la mu ga) 1).re (add (dv w.q 2) tl) ∧
      Enc (ev (S0 j la mu ga) 1).re (add (dv w.s 4) tl)) ∧
    (EC (ev (Pp j la mu ga) Complex.I) (add w.pr tl) (add w.pi tl) ∧
      EC (ev (Qq j la mu ga) Complex.I) (add (dv w.qr 2) tl) (add (dv w.qi 2) tl) ∧
      EC (ev (S0 j la mu ga) Complex.I) (add (dv w.sr 4) tl) (add (dv w.si 4) tl)) := by
  have hs := hsum_enc j (blst j l m aL 52) (Bc j la mu ga) z9 0 0 0 0 0 0 (aL_h h.hga j hj hl hm)
    Enc.zero Enc.zero Enc.zero EC.zero EC.zero EC.zero
  rw [blst_len, show 52 + 1 - 1 = 52 by norm_num, ← hw] at hs
  norm_num only [zero_add, mul_zero, add_zero] at hs
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
  obtain ⟨t1, ht1, e1⟩ := ev_split (bdP h hj) (x := 1) (by simp)
  obtain ⟨t2, ht2, e2⟩ := ev_split (bdQ h hj) (x := 1) (by simp)
  obtain ⟨t3, ht3, e3⟩ := ev_split (bdS h hj) (x := 1) (by simp)
  obtain ⟨t4, ht4, e4⟩ := ev_split (bdP h hj) (x := Complex.I) (by simp)
  obtain ⟨t5, ht5, e5⟩ := ev_split (bdQ h hj) (x := Complex.I) (by simp)
  obtain ⟨t6, ht6, e6⟩ := ev_split (bdS h hj) (x := Complex.I) (by simp)
  simp only [coeff_Pp, coeff_Qq, coeff_S0] at e1 e2 e3 e4 e5 e6
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine (h1.add (tl_ec ht1).1).cast ?_
    rw [e1]; simp only [one_pow, mul_one, Complex.add_re, Complex.re_sum, Complex.ofReal_re]
  · refine ((h2.dv 2 (by norm_num)).add (tl_ec ht2).1).cast ?_
    rw [e2]; simp only [one_pow, mul_one, Complex.add_re, Complex.re_sum, Complex.ofReal_re]
    rw [Finset.sum_div]; congr 1; refine Finset.sum_congr rfl fun n _ => ?_; push_cast; ring
  · refine ((h3.dv 4 (by norm_num)).add (tl_ec ht3).1).cast ?_
    rw [e3]; simp only [one_pow, mul_one, Complex.add_re, Complex.re_sum, Complex.ofReal_re]
    rw [Finset.sum_div]; congr 1; refine Finset.sum_congr rfl fun n _ => ?_; push_cast; ring
  · rw [e4]; exact h4.add (tl_ec ht4)
  · have := (h5.dv 2 (by norm_num)).add (tl_ec ht5)
    convert this using 1
    rw [e5, Finset.sum_div]; congr 1; refine Finset.sum_congr rfl fun n _ => ?_; push_cast; ring
  · have := (h6.dv 4 (by norm_num)).add (tl_ec ht6)
    convert this using 1
    rw [e6, Finset.sum_div]; congr 1; refine Finset.sum_congr rfl fun n _ => ?_; push_cast; ring

noncomputable def gg (i j : ℕ) (la mu ga : ℝ) (x : ℂ) : ℂ :=
  ev (Pp i la mu ga) x * ev (Ss j la mu ga) x + ev (Qq i la mu ga) x * ev (Qq j la mu ga) x
    + ev (Ss i la mu ga) x * ev (Pp j la mu ga) x
noncomputable def gr (i j : ℕ) (la mu ga : ℝ) : ℝ := (gg i j la mu ga 1).re
noncomputable def dn (la mu ga : ℝ) : ℝ :=
  gr 1 3 la mu ga * gr 2 3 la mu ga - gr 1 2 la mu ga * gr 3 3 la mu ga
noncomputable def nu (la mu ga : ℝ) : ℝ :=
  gr 1 1 la mu ga * gr 2 3 la mu ga - gr 1 2 la mu ga * gr 1 3 la mu ga
noncomputable def chi : ℂ := ((√3 - 1 : ℝ) : ℂ) + ((√3 + 1 : ℝ) : ℂ) * Complex.I
noncomputable def e1 (la mu ga : ℝ) : ℝ := dn la mu ga * (chi * gg 1 2 la mu ga Complex.I).im
  - nu la mu ga * (chi * gg 2 3 la mu ga Complex.I).re
noncomputable def e2 (la mu ga : ℝ) : ℝ := gr 2 3 la mu ga * (chi * gg 1 2 la mu ga Complex.I).re
  + gr 1 2 la mu ga * (chi * gg 2 3 la mu ga Complex.I).im

theorem s3_enc : Enc √3 s3 := by
  unfold Enc s3
  push_cast
  have h1 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg _
  have h2 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [abs_le]
  constructor <;> by_contra hc <;> push Not at hc <;> nlinarith

theorem im_one {A : PowerSeries ℂ} (h : ∀ n, (starRingEnd ℂ) (coeff n A) = coeff n A) :
    (ev A 1).im = 0 := by
  have := ev_conj h 1
  rw [map_one] at this
  exact Complex.conj_eq_iff_im.1 this.symm

theorem cPp (j n : ℕ) : (starRingEnd ℂ) (coeff n (Pp j la mu ga)) = coeff n (Pp j la mu ga) := by
  rw [coeff_Pp, Complex.conj_ofReal]
theorem cQq (j n : ℕ) : (starRingEnd ℂ) (coeff n (Qq j la mu ga)) = coeff n (Qq j la mu ga) := by
  rw [coeff_Qq, Complex.conj_ofReal]
theorem cS0 (j n : ℕ) : (starRingEnd ℂ) (coeff n (S0 j la mu ga)) = coeff n (S0 j la mu ga) := by
  rw [coeff_S0, Complex.conj_ofReal]
theorem cPs (n : ℕ) : (starRingEnd ℂ) (coeff n (PsS la ga)) = coeff n (PsS la ga) := by
  rw [PsS, coeff_mk, Complex.conj_ofReal]
theorem cSs (j n : ℕ) : (starRingEnd ℂ) (coeff n (Ss j la mu ga)) = coeff n (Ss j la mu ga) := by
  rw [Ss_split, map_add, map_add, cS0, coeff_C_mul, map_mul, coeff_mul, map_sum]
  simp only [map_mul, cPp, cPs]
  simp only [Complex.conj_ofNat, map_div₀, map_one]

structure JE (P Q S : ℝ) (a : J3) : Prop where
  p : Enc P a.p
  q : Enc Q a.q
  s : Enc S a.s

structure VE (la mu ga : ℝ) (v : Vals) : Prop where
  g12 : Enc (gr 1 2 la mu ga) v.g12
  g23 : Enc (gr 2 3 la mu ga) v.g23
  den : Enc (dn la mu ga) v.den
  num : Enc (nu la mu ga) v.num
  e1 : Enc (e1 la mu ga) v.e1
  e2 : Enc (e2 la mu ga) v.e2

theorem gm_enc {P Q S P' Q' S' : ℝ} {a b : J3} (h : JE P Q S a) (h' : JE P' Q' S' b) :
    Enc (P * S' + Q * Q' + S * P') (gm a b) :=
  ((h.p.mul h'.s).add (h.q.mul h'.q)).add (h.s.mul h'.p)

theorem gr_eq (i j : ℕ) : gr i j la mu ga =
    (ev (Pp i la mu ga) 1).re * (ev (Ss j la mu ga) 1).re +
    (ev (Qq i la mu ga) 1).re * (ev (Qq j la mu ga) 1).re +
    (ev (Ss i la mu ga) 1).re * (ev (Pp j la mu ga) 1).re := by
  rw [gr, gg]
  simp only [Complex.add_re, Complex.mul_re, im_one (cPp _), im_one (cQq _), im_one (cSs _)]
  ring

@[simp] theorem seqJ_eq {α : Type} (a : J3) (f : J3 → α) : seqJ a f = f a := by simp [seqJ]

theorem fin1 (h : Par la mu ga) (j : ℕ) (hj : j = 1 ∨ j = 2 ∨ j = 3) {l m f1 fi : Bl}
    (hl : Enc la l) (hm : Enc mu m) (h1 : Enc ((ev (PsS la ga) 1).re / 2) f1)
    (hi : ∃ r : ℝ, ev (PsS la ga) Complex.I / 2 = r ∧ Enc r fi)
    (w : V9) (hw : w = hsum j (blst j l m aL 52) 52 z9) :
    JE (ev (Pp j la mu ga) 1).re (ev (Qq j la mu ga) 1).re (ev (Ss j la mu ga) 1).re
      (fin3 w.p w.q w.s f1) ∧
    JE (ev (Pp j la mu ga) Complex.I).re (ev (Qq j la mu ga) Complex.I).re
      (ev (Ss j la mu ga) Complex.I).re (fin3 w.pr w.qr w.sr fi) ∧
    JE (ev (Pp j la mu ga) Complex.I).im (ev (Qq j la mu ga) Complex.I).im
      (ev (Ss j la mu ga) Complex.I).im (fin3 w.pi w.qi w.si fi) := by
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := val1 h j hj hl hm w hw
  obtain ⟨r, hr, hr2⟩ := hi
  have c1 := ev_Ss h hj (x := 1) (by rw [norm_one]; norm_num)
  have ci := ev_Ss h hj (x := Complex.I) (by rw [Complex.norm_I]; norm_num)
  have k := b1.rsmul hr2
  have k2 := b3.add k
  rw [hr] at ci
  rw [← ci] at k2
  refine ⟨⟨a1, a2, (a3.add (h1.mul a1)).cast ?_⟩, ⟨b1.1, b2.1, k2.1⟩, ⟨b1.2, b2.2, k2.2⟩⟩
  rw [c1]
  simp [im_one (cPp _), im_one cPs]

theorem vals_enc (h : Par la mu ga) {l m f1 fi : Bl}
    (hl : Enc la l) (hm : Enc mu m) (h1 : Enc ((ev (PsS la ga) 1).re / 2) f1)
    (hi : ∃ r : ℝ, ev (PsS la ga) Complex.I / 2 = r ∧ Enc r fi) :
    VE la mu ga (vals (hsum 1 (blst 1 l m aL 52) 52 z9) (hsum 2 (blst 2 l m aL 52) 52 z9)
      (hsum 3 (blst 3 l m aL 52) 52 z9) f1 fi) := by
  obtain ⟨a1, r1, i1⟩ := fin1 h 1 (by simp) hl hm h1 hi _ rfl
  obtain ⟨a2, r2, i2⟩ := fin1 h 2 (by simp) hl hm h1 hi _ rfl
  obtain ⟨a3, r3, i3⟩ := fin1 h 3 (by simp) hl hm h1 hi _ rfl
  unfold vals
  simp only [seqJ_eq, seq_eq]
  have g11 := (gm_enc a1 a1).cast (gr_eq 1 1).symm
  have g12 := (gm_enc a1 a2).cast (gr_eq 1 2).symm
  have g13 := (gm_enc a1 a3).cast (gr_eq 1 3).symm
  have g23 := (gm_enc a2 a3).cast (gr_eq 2 3).symm
  have g33 := (gm_enc a3 a3).cast (gr_eq 3 3).symm
  have R12 : Enc (gg 1 2 la mu ga Complex.I).re _ := ((gm_enc r1 r2).sub (gm_enc i1 i2)).cast (by
    simp only [gg, Complex.add_re, Complex.mul_re]; ring)
  have I12 : Enc (gg 1 2 la mu ga Complex.I).im _ := ((gm_enc r1 i2).add (gm_enc i1 r2)).cast (by
    simp only [gg, Complex.add_im, Complex.mul_im]; ring)
  have R23 : Enc (gg 2 3 la mu ga Complex.I).re _ := ((gm_enc r2 r3).sub (gm_enc i2 i3)).cast (by
    simp only [gg, Complex.add_re, Complex.mul_re]; ring)
  have I23 : Enc (gg 2 3 la mu ga Complex.I).im _ := ((gm_enc r2 i3).add (gm_enc i2 r3)).cast (by
    simp only [gg, Complex.add_im, Complex.mul_im]; ring)
  have den : Enc (dn la mu ga) _ := (g13.mul g23).sub (g12.mul g33)
  have num : Enc (nu la mu ga) _ := (g11.mul g23).sub (g12.mul g13)
  have cr := s3_enc.sub Enc.one
  have ci := s3_enc.add Enc.one
  have cre : chi.re = √3 - 1 := by simp [chi]
  have cim : chi.im = √3 + 1 := by simp [chi]
  have x12 : Enc (chi * gg 1 2 la mu ga Complex.I).re _ := ((cr.mul R12).sub (ci.mul I12)).cast (by
    rw [Complex.mul_re, cre, cim])
  have y12 : Enc (chi * gg 1 2 la mu ga Complex.I).im _ := ((cr.mul I12).add (ci.mul R12)).cast (by
    rw [Complex.mul_im, cre, cim])
  have x23 : Enc (chi * gg 2 3 la mu ga Complex.I).re _ := ((cr.mul R23).sub (ci.mul I23)).cast (by
    rw [Complex.mul_re, cre, cim])
  have y23 : Enc (chi * gg 2 3 la mu ga Complex.I).im _ := ((cr.mul I23).add (ci.mul R23)).cast (by
    rw [Complex.mul_im, cre, cim])
  exact ⟨g12, g23, den, num, (den.mul y12).sub (num.mul x23), (g23.mul x12).add (g12.mul y23)⟩

end OX
end M_NB4

section M_NB5
open PowerSeries Set
namespace OX
open Bl

theorem clift (f : ℝ × ℝ → ℂ) (hf : ContinuousOn f (Icc (-1) 1 ×ˢ Icc (-1) 1))
    (h0 : ∀ p ∈ (Icc (-1) 1 ×ˢ Icc (-1) 1 : Set (ℝ × ℝ)), f p ≠ 0) :
    ∃ g : ℝ × ℝ → ℂ, ContinuousOn g (Icc (-1) 1 ×ˢ Icc (-1) 1) ∧
      ∀ p ∈ (Icc (-1) 1 ×ˢ Icc (-1) 1 : Set (ℝ × ℝ)), Complex.exp (g p) = f p := by
  set K : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1 with hK
  have hc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hne : K.Nonempty := ⟨(0, 0), by simp [hK]⟩
  obtain ⟨m, hm, hmin⟩ := hc.exists_isMinOn hne hf.norm
  have hd : 0 < ‖f m‖ := norm_pos_iff.2 (h0 m hm)
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1 (hc.uniformContinuousOn_of_continuous hf)
    _ hd
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
  have hs : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ p ∈ K, t • p ∈ K := by
    intro t h1 h2 p hp
    simp only [hK, mem_prod, mem_Icc, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp ⊢
    obtain ⟨⟨a, b⟩, c, d⟩ := hp
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hq : ∀ k : ℕ, k ≤ N + 1 → 0 ≤ (k : ℝ) / (N + 1) ∧ (k : ℝ) / (N + 1) ≤ 1 := fun k hk => by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hN0]; exact_mod_cast hk
  have hr : ∀ k < N + 1, ∀ p ∈ K,
      f (((k + 1 : ℕ) / (N + 1) : ℝ) • p) / f ((k / (N + 1) : ℝ) • p) ∈ Complex.slitPlane := by
    intro k hk p hp
    have m1 := hs _ (hq k (by omega)).1 (hq k (by omega)).2 p hp
    have m2 := hs _ (hq (k + 1) (by omega)).1 (hq (k + 1) (by omega)).2 p hp
    have hpn : ‖p‖ ≤ 1 := by
      simp only [hK, mem_prod, mem_Icc] at hp
      rw [Prod.norm_def]
      exact max_le (abs_le.2 hp.1) (abs_le.2 hp.2)
    have hdist : dist (((k + 1 : ℕ) / (N + 1) : ℝ) • p) ((k / (N + 1) : ℝ) • p) < η := by
      rw [dist_eq_norm, ← sub_smul, norm_smul]
      have : (((k + 1 : ℕ) : ℝ) / (N + 1) - k / (N + 1)) = 1 / (N + 1) := by push_cast; ring
      rw [this, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ 1 / ((N : ℝ) + 1) * 1 := by gcongr
        _ < η := by rw [mul_one]; exact hN
    have h1 := hu _ m2 _ m1 hdist
    have h2 : ‖f m‖ ≤ ‖f ((k / (N + 1) : ℝ) • p)‖ := hmin m1
    have h3 : 0 < ‖f ((k / (N + 1) : ℝ) • p)‖ := hd.trans_le h2
    have h4 : ‖f (((k + 1 : ℕ) / (N + 1) : ℝ) • p) / f ((k / (N + 1) : ℝ) • p) - 1‖ < 1 := by
      rw [div_sub_one (norm_pos_iff.1 h3), norm_div, div_lt_one h3, ← dist_eq_norm]
      exact h1.trans_le h2
    have := Complex.mem_slitPlane_of_norm_lt_one h4
    simpa using this
  refine ⟨fun p => Complex.log (f 0) + ∑ k ∈ Finset.range (N + 1),
    Complex.log (f (((k + 1 : ℕ) / (N + 1) : ℝ) • p) / f ((k / (N + 1) : ℝ) • p)), ?_, ?_⟩
  · refine continuousOn_const.add (continuousOn_finsetSum _ fun k hk => ?_)
    have hk' := Finset.mem_range.1 hk
    refine ContinuousOn.clog (ContinuousOn.div ?_ ?_ ?_) (fun p hp => hr k hk' p hp)
    · exact hf.comp (continuous_const_smul _).continuousOn
        fun p hp => hs _ (hq (k + 1) (by omega)).1 (hq (k + 1) (by omega)).2 p hp
    · exact hf.comp (continuous_const_smul _).continuousOn
        fun p hp => hs _ (hq k (by omega)).1 (hq k (by omega)).2 p hp
    · exact fun p hp => h0 _ (hs _ (hq k (by omega)).1 (hq k (by omega)).2 p hp)
  · intro p hp
    have key : ∀ n ≤ N + 1, Complex.exp (Complex.log (f 0) + ∑ k ∈ Finset.range n,
        Complex.log (f (((k + 1 : ℕ) / (N + 1) : ℝ) • p) / f ((k / (N + 1) : ℝ) • p))) =
        f ((n / (N + 1) : ℝ) • p) := by
      intro n hn
      induction n with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, add_zero, Nat.cast_zero, zero_div, zero_smul]
        exact Complex.exp_log (h0 0 (by rw [hK]; constructor <;> constructor <;> norm_num))
      | succ n ih =>
        have m1 := h0 _ (hs _ (hq n (by omega)).1 (hq n (by omega)).2 p hp)
        have m2 := h0 _ (hs _ (hq (n + 1) (by omega)).1 (hq (n + 1) (by omega)).2 p hp)
        rw [Finset.sum_range_succ, ← add_assoc, Complex.exp_add, ih (by omega),
          Complex.exp_log (div_ne_zero m2 m1), mul_div_cancel₀ _ m1]
    have := key (N + 1) le_rfl
    simp only at this ⊢
    rw [this]
    congr 1
    push_cast
    rw [div_self hN0.ne', one_smul]

theorem cosInt {S : Set (ℝ × ℝ)} (hS : IsPreconnected S) {x0 : ℝ × ℝ} (hx0 : x0 ∈ S)
    {φ : ℝ × ℝ → ℝ} (hφ : ContinuousOn φ S) (h : ∀ x ∈ S, 0 < Real.cos (φ x)) :
    ∃ k : ℤ, ∀ x ∈ S, |φ x - 2 * Real.pi * k| < Real.pi / 2 := by
  have hpi := Real.pi_pos
  refine ⟨round (φ x0 / (2 * Real.pi)), ?_⟩
  set k := round (φ x0 / (2 * Real.pi))
  have hcos : ∀ x, Real.cos |φ x - 2 * Real.pi * k| = Real.cos (φ x) := fun x => by
    rw [Real.cos_abs, show φ x - 2 * Real.pi * k = φ x - k * (2 * Real.pi) by ring,
      Real.cos_sub_int_mul_two_pi]
  have h1 : |φ x0 - 2 * Real.pi * k| < Real.pi / 2 := by
    have h2 := abs_sub_round (φ x0 / (2 * Real.pi))
    have h3 : |φ x0 - 2 * Real.pi * k| ≤ Real.pi := by
      have e : φ x0 - 2 * Real.pi * k = (2 * Real.pi) * (φ x0 / (2 * Real.pi) - k) := by
        field_simp
      rw [e, abs_mul, abs_of_pos (by positivity)]
      nlinarith
    by_contra hc
    push Not at hc
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hc (by linarith)
    rw [hcos] at this
    linarith [h x0 hx0]
  intro x hx
  by_contra hc
  push Not at hc
  have hcont : ContinuousOn (fun x => |φ x - 2 * Real.pi * k|) S := (hφ.sub continuousOn_const).abs
  obtain ⟨y, hy, hy2⟩ := hS.intermediate_value hx0 hx hcont ⟨h1.le, hc⟩
  have := h y hy
  simp only at hy2
  rw [← hcos, hy2, Real.cos_pi_div_two] at this
  exact lt_irrefl _ this

theorem miranda (f : ℝ × ℝ → ℂ) (hf : ContinuousOn f (Icc (-1) 1 ×ˢ Icc (-1) 1))
    (hR : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < (f (1, t)).re) (hL : ∀ t ∈ Icc (-1 : ℝ) 1, (f (-1, t)).re < 0)
    (hT : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < (f (t, 1)).im) (hB : ∀ t ∈ Icc (-1 : ℝ) 1, (f (t, -1)).im < 0) :
    ∃ p ∈ (Icc (-1) 1 ×ˢ Icc (-1) 1 : Set (ℝ × ℝ)), f p = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨g, hg, hgf⟩ := clift f hf hc
  have hpi := Real.pi_pos
  have hi : ContinuousOn (fun p => (g p).im) (Icc (-1) 1 ×ˢ Icc (-1) 1) :=
    Complex.continuous_im.comp_continuousOn hg
  have a1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have a2 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hre : ∀ p ∈ (Icc (-1) 1 ×ˢ Icc (-1) 1 : Set (ℝ × ℝ)),
      (f p).re = Real.exp (g p).re * Real.cos (g p).im := fun p hp => by
    rw [← hgf p hp, Complex.exp_re]
  have him : ∀ p ∈ (Icc (-1) 1 ×ˢ Icc (-1) 1 : Set (ℝ × ℝ)),
      (f p).im = Real.exp (g p).re * Real.sin (g p).im := fun p hp => by
    rw [← hgf p hp, Complex.exp_im]
  have cv : ∀ a : ℝ, IsPreconnected (({a} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) := fun a =>
    isPreconnected_singleton.prod isPreconnected_Icc
  have ch : ∀ a : ℝ, IsPreconnected (Icc (-1 : ℝ) 1 ×ˢ ({a} : Set ℝ)) := fun a =>
    isPreconnected_Icc.prod isPreconnected_singleton
  have sv : ∀ a ∈ Icc (-1 : ℝ) 1, (({a} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) ⊆ Icc (-1) 1 ×ˢ Icc (-1) 1 :=
    fun a ha => prod_mono (singleton_subset_iff.2 ha) le_rfl
  have sh : ∀ a ∈ Icc (-1 : ℝ) 1, (Icc (-1 : ℝ) 1 ×ˢ ({a} : Set ℝ)) ⊆ Icc (-1) 1 ×ˢ Icc (-1) 1 :=
    fun a ha => prod_mono le_rfl (singleton_subset_iff.2 ha)
  obtain ⟨kR, hkR⟩ := cosInt (cv 1) (x0 := (1, 1)) ⟨rfl, a1⟩ (hi.mono (sv 1 a1)) (by
    rintro ⟨x, t⟩ ⟨rfl, ht⟩
    have := hR t ht
    rw [hre _ ⟨a1, ht⟩] at this
    exact pos_of_mul_pos_right this (Real.exp_pos _).le)
  obtain ⟨kT, hkT⟩ := cosInt (ch 1) (x0 := (1, 1)) ⟨a1, rfl⟩
    (φ := fun p => (g p).im - Real.pi / 2) ((hi.mono (sh 1 a1)).sub continuousOn_const) (by
    rintro ⟨t, x⟩ ⟨ht, rfl⟩
    have := hT t ht
    rw [him _ ⟨ht, a1⟩] at this
    rw [Real.cos_sub_pi_div_two]
    exact pos_of_mul_pos_right this (Real.exp_pos _).le)
  obtain ⟨kL, hkL⟩ := cosInt (cv (-1)) (x0 := (-1, 1)) ⟨rfl, a1⟩
    (φ := fun p => (g p).im - Real.pi) ((hi.mono (sv (-1) a2)).sub continuousOn_const) (by
    rintro ⟨x, t⟩ ⟨rfl, ht⟩
    have := hL t ht
    rw [hre _ ⟨a2, ht⟩] at this
    rw [Real.cos_sub_pi]
    have h2 := Real.exp_pos (g (-1, t)).re
    by_contra h3
    push Not at h3
    nlinarith)
  obtain ⟨kB, hkB⟩ := cosInt (ch (-1)) (x0 := (1, -1)) ⟨a1, rfl⟩
    (φ := fun p => (g p).im - (Real.pi / 2 + Real.pi)) ((hi.mono (sh (-1) a2)).sub continuousOn_const) (by
    rintro ⟨t, x⟩ ⟨ht, rfl⟩
    have := hB t ht
    rw [him _ ⟨ht, a2⟩] at this
    rw [← sub_sub, Real.cos_sub_pi, Real.cos_sub_pi_div_two]
    have h2 := Real.exp_pos (g (t, -1)).re
    by_contra h3
    push Not at h3
    nlinarith)
  have r1 := abs_lt.1 (hkR (1, 1) ⟨rfl, a1⟩)
  have r2 := abs_lt.1 (hkR (1, -1) ⟨rfl, a2⟩)
  have t1 := abs_lt.1 (hkT (1, 1) ⟨a1, rfl⟩)
  have t2 := abs_lt.1 (hkT (-1, 1) ⟨a2, rfl⟩)
  have l1 := abs_lt.1 (hkL (-1, 1) ⟨rfl, a1⟩)
  have l2 := abs_lt.1 (hkL (-1, -1) ⟨rfl, a2⟩)
  have b1 := abs_lt.1 (hkB (1, -1) ⟨a1, rfl⟩)
  have b2 := abs_lt.1 (hkB (-1, -1) ⟨a2, rfl⟩)
  have cmp : ∀ a b : ℤ, Real.pi * (2 * (a : ℝ)) < Real.pi * (2 * b + 2) → a ≤ b := fun a b h => by
    have := lt_of_mul_lt_mul_left h hpi.le
    have : a < b + 1 := by exact_mod_cast (by linarith : (a : ℝ) < b + 1)
    omega
  have c1 : kT ≤ kR := cmp _ _ (by linarith [r1.1, r1.2, t1.1, t1.2])
  have c2 : kL ≤ kT := cmp _ _ (by linarith [l1.1, l1.2, t2.1, t2.2])
  have c3 : kB ≤ kL := cmp _ _ (by linarith [l2.1, l2.2, b2.1, b2.2])
  have c4 : kR ≤ kB + 1 := cmp _ _ (by push_cast; linarith [r2.1, r2.2, b1.1, b1.2])
  have c5 : kR ≤ kT := cmp _ _ (by linarith [r1.1, r1.2, t1.1, t1.2])
  have c6 : kT ≤ kL := cmp _ _ (by linarith [l1.1, l1.2, t2.1, t2.2])
  have c7 : kL ≤ kB := cmp _ _ (by linarith [l2.1, l2.2, b2.1, b2.2])
  have c8 : kB + 1 ≤ kR := cmp _ _ (by push_cast; linarith [r2.1, r2.2, b1.1, b1.2])
  omega

variable {ga : ℝ}

theorem Bc_cont (j n : ℕ) : Continuous fun p : ℝ × ℝ => Bc j p.1 p.2 ga n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp only [Bc_zero]; exact continuous_const
    | n + 1 =>
      simp only [Bc]
      refine Continuous.div_const (Continuous.neg (Continuous.add (continuous_snd.mul ?_)
        (continuous_finsetSum _ fun i _ => ?_))) _
      · split_ifs with h
        · exact ih _ (by omega)
        · exact continuous_const
      · refine Continuous.mul (Continuous.mul ?_ continuous_const) (ih _ i.2)
        unfold psc
        split_ifs
        · exact continuous_const.sub continuous_fst
        · exact continuous_const

theorem ev_cont {A : ℝ × ℝ → PowerSeries ℂ} {K : Set (ℝ × ℝ)}
    (hc : ∀ n, Continuous fun p => coeff n (A p))
    (hb : ∀ p ∈ K, ∀ n, ‖coeff n (A p)‖ ≤ ((n : ℝ) + 2) ^ 2 * (11 / 20 : ℝ) ^ n)
    {x : ℂ} (hx : ‖x‖ = 1) : ContinuousOn (fun p => ev (A p) x) K := by
  unfold ev
  refine continuousOn_tsum (u := fun n : ℕ => ((n : ℝ) + 2) ^ 2 * (11 / 20 : ℝ) ^ n)
    (fun n => ((hc n).mul continuous_const).continuousOn) ?_ (fun n p hp => ?_)
  · have hn : ‖(11 / 20 : ℝ)‖ < 1 := by norm_num
    have s2 := summable_pow_mul_geometric_of_norm_lt_one 2 hn
    have s1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
    have s0 := summable_pow_mul_geometric_of_norm_lt_one 0 hn
    refine ((s2.add (s1.mul_left 4)).add (s0.mul_left 4)).congr fun n => ?_
    ring
  · rw [norm_mul, norm_pow, hx, one_pow, mul_one]; exact hb p hp n

theorem gg_cont (hga : Enc ga ⟨ga0, 1200000⟩) (i j : ℕ) (hi : i = 1 ∨ i = 2 ∨ i = 3)
    (hj : j = 1 ∨ j = 2 ∨ j = 3) {x : ℂ} (hx : ‖x‖ = 1) :
    ContinuousOn (fun p : ℝ × ℝ => gg i j p.1 p.2 ga x) {p | Par p.1 p.2 ga} := by
  have hx' : ‖x‖ < 5 / 3 := by rw [hx]; norm_num
  have hP : ∀ j, (j = 1 ∨ j = 2 ∨ j = 3) →
      ContinuousOn (fun p : ℝ × ℝ => ev (Pp j p.1 p.2 ga) x) {p | Par p.1 p.2 ga} := fun j hj =>
    ev_cont (fun n => by simp only [coeff_Pp]; exact Complex.continuous_ofReal.comp (Bc_cont j n))
      (fun p hp => bdP hp hj) hx
  have hQ : ∀ j, (j = 1 ∨ j = 2 ∨ j = 3) →
      ContinuousOn (fun p : ℝ × ℝ => ev (Qq j p.1 p.2 ga) x) {p | Par p.1 p.2 ga} := fun j hj =>
    ev_cont (fun n => by
      simp only [coeff_Qq]
      exact Complex.continuous_ofReal.comp (continuous_const.mul (Bc_cont j n)))
      (fun p hp => bdQ hp hj) hx
  have hS0 : ∀ j, (j = 1 ∨ j = 2 ∨ j = 3) →
      ContinuousOn (fun p : ℝ × ℝ => ev (S0 j p.1 p.2 ga) x) {p | Par p.1 p.2 ga} := fun j hj =>
    ev_cont (fun n => by
      simp only [coeff_S0]
      exact Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.mul (Bc_cont j n))))
      (fun p hp => bdS hp hj) hx
  have hS : ∀ j, (j = 1 ∨ j = 2 ∨ j = 3) →
      ContinuousOn (fun p : ℝ × ℝ => ev (Ss j p.1 p.2 ga) x) {p | Par p.1 p.2 ga} := fun j hj => by
    have : ContinuousOn (fun p : ℝ × ℝ => ev (S0 j p.1 p.2 ga) x +
        (3 / 4 * ev (QS ga) x - p.1 * x ^ 2) / 2 * ev (Pp j p.1 p.2 ga) x) {p | Par p.1 p.2 ga} := by
      refine (hS0 j hj).add (ContinuousOn.mul ?_ (hP j hj))
      exact (((continuous_const.sub ((Complex.continuous_ofReal.comp continuous_fst).mul
        continuous_const))).div_const _).continuousOn
    refine this.congr fun p hp => ?_
    simp only
    rw [ev_Ss hp hj hx', ev_PsS hga hx']
  unfold gg
  exact (((hP i hi).mul (hS j hj)).add ((hQ i hi).mul (hQ j hj))).add ((hS i hi).mul (hP j hj))

theorem e12_cont (hga : Enc ga ⟨ga0, 1200000⟩) :
    ContinuousOn (fun p : ℝ × ℝ => e1 p.1 p.2 ga) {p | Par p.1 p.2 ga} ∧
    ContinuousOn (fun p : ℝ × ℝ => e2 p.1 p.2 ga) {p | Par p.1 p.2 ga} := by
  have hr : ∀ i j, (i = 1 ∨ i = 2 ∨ i = 3) → (j = 1 ∨ j = 2 ∨ j = 3) →
      ContinuousOn (fun p : ℝ × ℝ => gr i j p.1 p.2 ga) {p | Par p.1 p.2 ga} := fun i j hi hj =>
    Complex.continuous_re.comp_continuousOn (gg_cont hga i j hi hj (by simp))
  have g11 := hr 1 1 (by simp) (by simp)
  have g12 := hr 1 2 (by simp) (by simp)
  have g13 := hr 1 3 (by simp) (by simp)
  have g23 := hr 2 3 (by simp) (by simp)
  have g33 := hr 3 3 (by simp) (by simp)
  have G12 : ContinuousOn (fun p : ℝ × ℝ => chi * gg 1 2 p.1 p.2 ga Complex.I) {p | Par p.1 p.2 ga} :=
    continuousOn_const.mul (gg_cont hga 1 2 (by simp) (by simp) (by simp))
  have G23 : ContinuousOn (fun p : ℝ × ℝ => chi * gg 2 3 p.1 p.2 ga Complex.I) {p | Par p.1 p.2 ga} :=
    continuousOn_const.mul (gg_cont hga 2 3 (by simp) (by simp) (by simp))
  have d : ContinuousOn (fun p : ℝ × ℝ => dn p.1 p.2 ga) {p | Par p.1 p.2 ga} :=
    (g13.mul g23).sub (g12.mul g33)
  have n : ContinuousOn (fun p : ℝ × ℝ => nu p.1 p.2 ga) {p | Par p.1 p.2 ga} :=
    (g11.mul g23).sub (g12.mul g13)
  exact ⟨(d.mul (Complex.continuous_im.comp_continuousOn G12)).sub
      (n.mul (Complex.continuous_re.comp_continuousOn G23)),
    (g23.mul (Complex.continuous_re.comp_continuousOn G12)).add
      (g12.mul (Complex.continuous_im.comp_continuousOn G23))⟩

end OX
end M_NB5

section M_NK
namespace OX
open Bl

def gsum : List Bl → Nat → Bl
  | [], _ => zero
  | b :: l, n => add (zs b (4 * (n : Int) - 2)) (gsum l (n - 1))

def gaT (e : Int) : Bl := add (gsum (alst 15 ⟨ga0 + e, 0⟩) 15) ⟨-2251799813685248, 1000⟩

def lB : Bl := ⟨la0, 8589934592⟩
def mB : Bl := ⟨mu0, 8589934592⟩
def beB : Bl := ⟨700420293645593, 500000000000⟩
def deB : Bl := ⟨-434396604358584, 50000000000⟩
def BX (j n : Nat) : List Bl := blst j lB mB aL n
def PA (b : Bl) : Pl := mkPl 20 60 (comb b (BX 1 60) (BX 3 59))
def PB : Pl := mkPl 20 60 (BX 2 60)

set_option maxRecDepth 100000 in
theorem chk_ga : pos (gaT 1200000) = true ∧ pos (neg (gaT (-1200000))) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_mir : (List.range 16).all (sub1 aL) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_div : chkdiv (allv aL lB mB).num (allv aL lB mB).den 700420293645593 500000000000 = true ∧
    chkdiv (allv aL lB mB).g12 (allv aL lB mB).g23 (-434396604358584) 50000000000 = true ∧
    pos (allv aL lB mB).g23 = true := by decide +kernel
end OX
end M_NK

section M_NB6
open PowerSeries Set
namespace OX
open Bl

variable {la mu ga : ℝ}

theorem sumL_enc (l : List Bl) : ∀ F : ℕ → ℝ, EL F l →
    Enc (∑ i ∈ Finset.range l.length, F i) (sumL l) := by
  induction l with
  | nil => intro F _; simpa [sumL] using Enc.zero
  | cons b l ih =>
    intro F h
    rw [EL_cons] at h
    rw [sumL, List.length_cons, Finset.sum_range_succ', add_comm]
    exact h.1.add (ih _ h.2)

theorem gsum_enc (l : List Bl) : ∀ F : ℕ → ℝ, EL (fun i => F (l.length - i)) l →
    Enc (∑ i ∈ Finset.range l.length, (4 * ((i + 1 : ℕ) : ℝ) - 2) * F (i + 1)) (gsum l l.length) := by
  induction l with
  | nil => intro F _; simpa [gsum] using Enc.zero
  | cons b l ih =>
    intro F h
    rw [EL_cons] at h
    simp only [List.length_cons, Nat.sub_zero] at h ⊢
    rw [gsum, Finset.sum_range_succ, Nat.add_sub_cancel, add_comm]
    refine ((h.1.zs _).cast ?_).add (ih F (h.2.congr fun i _ => by congr 1; omega))
    push_cast; ring

theorem u_enc {x : ℝ} (h : |x| ≤ 1000 / 1125899906842624) : Enc x ⟨0, 1000⟩ := by
  unfold Enc
  push_cast
  rw [sub_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1125899906842624)]
  linarith

theorem w_bd (h : Enc ga ⟨ga0, 1200000⟩) (k : ℕ) :
    ‖(4 * (k : ℝ) - 2) * ac ga k‖ ≤ 360 * (1008 / 10000 : ℝ) ^ k := by
  have h0 := ac_nonneg (by linarith [(ga_le h).1] : 0 ≤ ga) k
  have h1 := ac_le h k
  have hk : (0 : ℝ) ≤ k := by positivity
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg h0]
  have h2 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 3) k
  have h3 : |4 * (k : ℝ) - 2| ≤ 12 * (1 + 1 / 3) ^ k := by rw [abs_le]; constructor <;> linarith
  calc _ ≤ (12 * (1 + 1 / 3) ^ k) * (30 * (756 / 10000 : ℝ) ^ k) :=
        mul_le_mul h3 h1 h0 (by positivity)
    _ = 360 * ((1 + 1 / 3) * (756 / 10000) : ℝ) ^ k := by rw [mul_pow]; ring
    _ = _ := by norm_num

theorem geo_s : Summable fun k : ℕ => 360 * (1008 / 10000 : ℝ) ^ k :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

theorem tail_g (c : ℕ → ℝ) (h : ∀ k, ‖c k‖ ≤ 360 * (1008 / 10000 : ℝ) ^ k) :
    |∑' k, c k - ∑ k ∈ Finset.range 16, c k| ≤ 1000 / 1125899906842624 := by
  have hs : Summable c := Summable.of_norm_bounded geo_s h
  have hg : HasSum (fun n : ℕ => 360 * (1008 / 10000 : ℝ) ^ 16 * (1008 / 10000 : ℝ) ^ n)
      (360 * (1008 / 10000 : ℝ) ^ 16 * (1 - 1008 / 10000)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hb : ∀ n, ‖c (n + 16)‖ ≤ 360 * (1008 / 10000 : ℝ) ^ 16 * (1008 / 10000 : ℝ) ^ n := fun n => by
    refine (h (n + 16)).trans (le_of_eq ?_)
    rw [pow_add]; ring
  rw [← hs.sum_add_tsum_nat_add 16, add_sub_cancel_left]
  refine (tsum_of_norm_bounded hg hb).trans ?_
  norm_num

theorem ac_bd (h : Enc ga ⟨ga0, 1200000⟩) (k : ℕ) : ‖ac ga k‖ ≤ 360 * (1008 / 10000 : ℝ) ^ k := by
  rw [Real.norm_of_nonneg (ac_nonneg (by linarith [(ga_le h).1] : 0 ≤ ga) k)]
  refine (ac_le h k).trans ?_
  have : (756 / 10000 : ℝ) ^ k ≤ (1008 / 10000 : ℝ) ^ k := by gcongr; norm_num
  have : (0 : ℝ) ≤ (756 / 10000 : ℝ) ^ k := by positivity
  linarith

/-- total of the lattice coefficients -/
noncomputable def sA (ga : ℝ) : ℝ := ∑' k, ac ga k

theorem sA_enc (h : Enc ga ⟨ga0, 1200000⟩) :
    Enc (sA ga) (add one (add (sumL aL) ⟨0, 1000⟩)) := by
  have h1 := sumL_enc aL _ (aL_enc h)
  have h2 := u_enc (tail_g _ (ac_bd h))
  refine (Enc.one.add (h1.add h2)).cast ?_
  rw [aL_len, Finset.sum_range_succ' _ 15, sA]
  have : ac ga 0 = 1 := by simp [ac]
  rw [this]; ring

theorem ev_QS1 {x : ℂ} (hx : x ^ 4 = 1) : ev (QS ga) x = (sA ga : ℂ) := by
  rw [ev_QS, sA, Complex.ofReal_tsum]
  exact tsum_congr fun k => by rw [hx, one_pow, mul_one]

noncomputable def wA (ga : ℝ) : ℝ := ∑' k : ℕ, (4 * (k : ℝ) - 2) * ac ga k

theorem ev_wA : ev (th (QS ga) - C 2 * QS ga) 1 = (wA ga : ℂ) := by
  unfold ev
  have hi : Function.Injective (fun k : ℕ => 4 * k) := fun a b h => by simpa using h
  rw [← hi.tsum_eq, wA, Complex.ofReal_tsum]
  · refine tsum_congr fun k => ?_
    rw [map_sub, coeff_th, coeff_C_mul, QS, coeff_mk, Qc, if_pos (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ (by norm_num)]
    push_cast; ring
  · intro n hn
    by_contra hc
    apply hn
    have : ¬ 4 ∣ n := by rintro ⟨k, rfl⟩; exact hc ⟨k, rfl⟩
    simp [QS, Qc, this]

theorem ac_cont (n : ℕ) : Continuous fun ga : ℝ => ac ga n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp only [ac]; exact continuous_const
    | 1 => simp only [ac]; exact continuous_id
    | n + 2 =>
      simp only [ac]
      exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (ih _ (by have := i.2; omega)).mul (ih _ (by omega)))

theorem gsum2 (n : ℕ) {g : ℝ} {G : Bl} (h : Enc g G) :
    Enc (∑ i ∈ Finset.range n, (4 * ((i + 1 : ℕ) : ℝ) - 2) * ac g (i + 1)) (gsum (alst n G) n) := by
  have h1 := alst_enc h n
  have hl := alst_len n G
  generalize alst n G = l at h1 hl
  subst hl
  exact gsum_enc _ (ac g) h1

theorem gaT_enc (e : ℤ) (h : Enc (((ga0 + e : ℤ) : ℝ) / 1125899906842624) ⟨ga0, 1200000⟩) :
    Enc (wA (((ga0 + e : ℤ) : ℝ) / 1125899906842624)) (gaT e) := by
  set g : ℝ := ((ga0 + e : ℤ) : ℝ) / 1125899906842624 with hg
  have hg' : Enc g ⟨ga0 + e, 0⟩ := by unfold Enc; rw [hg]; simp
  have h2 := gsum2 15 hg'
  have h3 := u_enc (tail_g _ (w_bd h))
  have h4 : Enc (-2 + (∑' k : ℕ, (4 * (k : ℝ) - 2) * ac g k -
      ∑ k ∈ Finset.range 16, (4 * (k : ℝ) - 2) * ac g k)) ⟨-2251799813685248, 1000⟩ := by
    unfold Enc at h3 ⊢
    push_cast at h3 ⊢
    rw [sub_zero] at h3
    refine le_trans (le_of_eq ?_) h3
    congr 1; ring
  refine (h2.add h4).cast ?_
  rw [Finset.sum_range_succ' _ 15, wA]
  have : ac g 0 = 1 := by simp [ac]
  rw [this]; push_cast; ring

theorem ga_ex : ∃ ga : ℝ, Enc ga ⟨ga0, 1200000⟩ ∧ wA ga = 0 := by
  set a : ℝ := ((ga0 + (-1200000) : ℤ) : ℝ) / 1125899906842624 with ha
  set b : ℝ := ((ga0 + 1200000 : ℤ) : ℝ) / 1125899906842624 with hb
  have hab : a ≤ b := by rw [ha, hb]; simp only [ga0]; norm_num
  have hI : ∀ x ∈ Icc a b, Enc x ⟨ga0, 1200000⟩ := fun x hx => by
    rw [ha, hb, mem_Icc, div_le_iff₀ (by norm_num), le_div_iff₀ (by norm_num)] at hx
    unfold Enc
    push_cast at hx ⊢
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hc : ContinuousOn wA (Icc a b) := by
    unfold wA
    exact continuousOn_tsum (u := fun k : ℕ => 360 * (1008 / 10000 : ℝ) ^ k)
      (fun k => (continuous_const.mul (ac_cont k)).continuousOn) geo_s
      (fun k x hx => w_bd (hI x hx) k)
  have h1 := (gaT_enc (-1200000) (hI _ ⟨le_rfl, hab⟩)).neg.pos chk_ga.2
  have h2 := (gaT_enc 1200000 (hI _ ⟨hab, le_rfl⟩)).pos chk_ga.1
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hab hc ⟨(neg_pos.1 h1).le, h2.le⟩
  exact ⟨x, hI x hx, hx0⟩

theorem allv_enc (h : Par la mu ga) {l m : Bl} (hl : Enc la l) (hm : Enc mu m) :
    VE la mu ga (allv aL l m) := by
  unfold allv
  rw [seq_eq]
  have hs := ((sA_enc h.hga).zs 3).dv 8 (by norm_num)
  have hl2 := hl.dv 2 (by norm_num)
  refine vals_enc h hl hm ((hs.sub hl2).cast ?_) ⟨_, ?_, hs.add hl2⟩
  · rw [ev_PsS h.hga (by rw [norm_one]; norm_num), ev_QS1 (by norm_num)]
    rw [show (3 / 4 * (sA ga : ℂ) - la * 1 ^ 2) = ((3 / 4 * sA ga - la : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
    push_cast; ring
  · rw [ev_PsS h.hga (by rw [Complex.norm_I]; norm_num), ev_QS1 Complex.I_pow_four, Complex.I_sq]
    push_cast; ring

theorem div_enc {x y : ℝ} {a b : Bl} {q : ℤ} {R : ℕ} (hx : Enc x a) (hy : Enc y b)
    (h : chkdiv a b q R = true) : 0 < y ∧ Enc (-x / y) ⟨q, R⟩ := by
  unfold chkdiv at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hp : 0 < y := hy.pos (by unfold pos; exact decide_eq_true h1)
  refine ⟨hp, ?_⟩
  set S : ℝ := 1125899906842624 with hS
  have hq : Enc ((q : ℝ) / S) ⟨q, 0⟩ := by unfold Enc; simp [hS]
  have hz := hx.add (hq.mul hy)
  set z := Bl.add a (Bl.mul ⟨q, 0⟩ b)
  have h2' : (|(z.c : ℝ)| + z.r) * S ≤ R * (b.c - b.r) := by
    have := (Int.cast_le (R := ℝ)).2 h2
    push_cast at this
    rw [hS]; exact this
  have hz2 : |(x + q / S * y) * S| ≤ |(z.c : ℝ)| + z.r := by
    have := abs_add_le ((x + q / S * y) * S - z.c) z.c
    rw [sub_add_cancel] at this
    unfold Enc at hz
    linarith
  have hy2 : (b.c : ℝ) - b.r ≤ y * S := by
    have := (abs_le.1 hy).1
    linarith
  have hS0 : (0 : ℝ) < S := by rw [hS]; norm_num
  have h3 : |(x + q / S * y) * S| * S ≤ R * (y * S) :=
    (mul_le_mul_of_nonneg_right hz2 hS0.le).trans (h2'.trans
      (mul_le_mul_of_nonneg_left hy2 (by positivity)))
  have h4 : |(x + q / S * y) * S| ≤ R * y := by
    have : |(x + q / S * y) * S| * S ≤ (R * y) * S := by linarith
    exact le_of_mul_le_mul_right this hS0
  unfold Enc
  simp only
  have e : -x / y * S - q = -((x + q / S * y) * S / y) := by field_simp; ring
  rw [e, abs_neg, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact h4

structure Prm (la mu ga be de : ℝ) : Prop where
  par : Par la mu ga
  w : wA ga = 0
  e1 : e1 la mu ga = 0
  e2 : e2 la mu ga = 0
  hdn : 0 < dn la mu ga
  hg23 : 0 < gr 2 3 la mu ga
  ebe : be = -nu la mu ga / dn la mu ga
  ede : de = -gr 1 2 la mu ga / gr 2 3 la mu ga
  hbe : Enc be beB
  hde : Enc de deB

theorem prm_ex : ∃ la mu ga be de, Prm la mu ga be de := by
  obtain ⟨ga, hga, hw⟩ := ga_ex
  set L : ℝ × ℝ → ℝ × ℝ := fun p =>
    ((la0 + 8589934592 * p.1) / 1125899906842624, (mu0 + 8589934592 * p.2) / 1125899906842624)
    with hL
  have hLc : Continuous L := by
    rw [hL]
    exact (((continuous_const.add (continuous_const.mul continuous_fst)).div_const _).prodMk
      ((continuous_const.add (continuous_const.mul continuous_snd)).div_const _))
  have hPar : ∀ p ∈ (Icc (-1) 1 ×ˢ Icc (-1) 1 : Set (ℝ × ℝ)), Par (L p).1 (L p).2 ga := by
    rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, hy1, hy2⟩
    simp only at hx1 hx2 hy1 hy2
    refine ⟨?_, ?_, hga⟩ <;>
    · unfold Enc
      simp only [hL]
      push_cast
      rw [div_mul_cancel₀ _ (by norm_num), add_sub_cancel_left, abs_le]
      constructor <;> linarith
  obtain ⟨c1, c2⟩ := e12_cont hga
  have c1' : ContinuousOn (fun p => e1 (L p).1 (L p).2 ga) (Icc (-1) 1 ×ˢ Icc (-1) 1) :=
    c1.comp hLc.continuousOn hPar
  have c2' : ContinuousOn (fun p => e2 (L p).1 (L p).2 ga) (Icc (-1) 1 ×ˢ Icc (-1) 1) :=
    c2.comp hLc.continuousOn hPar
  have hk : ∀ t ∈ Icc (-1 : ℝ) 1, ∃ k < 16, ∀ c : ℤ,
      Enc ((c + 8589934592 * t) / 1125899906842624)
        ⟨c + (-EP + (2 * (k : ℕ) + 1) * 536870912), 536870912⟩ := by
    intro t ⟨ht1, ht2⟩
    have hf0 : 0 ≤ (t + 1) * 8 := by linarith
    by_cases h1 : t = 1
    · refine ⟨15, by norm_num, fun c => ?_⟩
      unfold Enc EP
      push_cast
      rw [div_mul_cancel₀ _ (by norm_num), abs_le, h1]
      constructor <;> linarith
    · have h2 : t < 1 := lt_of_le_of_ne ht2 h1
      have hf1 := Nat.floor_le hf0
      have hf2 := Nat.lt_floor_add_one ((t + 1) * 8)
      refine ⟨⌊(t + 1) * 8⌋₊, (Nat.floor_lt hf0).2 (by push_cast; linarith), fun c => ?_⟩
      unfold Enc EP
      push_cast
      rw [div_mul_cancel₀ _ (by norm_num), abs_le]
      constructor <;> linarith
  have hx : ∀ (c s : ℤ), Enc (((c : ℝ) + 8589934592 * s) / 1125899906842624) ⟨c + EP * s, 0⟩ := by
    intro c s
    unfold Enc EP
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num), sub_self, abs_zero]
  have hall := List.all_eq_true.1 chk_mir
  have hsub : ∀ k < 16, sub1 aL k = true := fun k hk => hall k (List.mem_range.2 hk)
  have eE1 : ∀ {la mu ga : ℝ} {v : Vals}, VE la mu ga v →
      Enc (-34 * OX.e1 la mu ga + 9 * OX.e2 la mu ga) (E1 v) := fun h =>
    ((h.e1.zs (-34)).add (h.e2.zs 9)).cast (by push_cast; ring)
  have eE2 : ∀ {la mu ga : ℝ} {v : Vals}, VE la mu ga v →
      Enc (OX.e1 la mu ga - 9 * OX.e2 la mu ga) (E2 v) := fun h =>
    (h.e1.sub (h.e2.zs 9)).cast (by push_cast; ring)
  have one1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have one2 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨p, hp, hp0⟩ := miranda (fun p => ((-34 * OX.e1 (L p).1 (L p).2 ga + 9 * OX.e2 (L p).1 (L p).2 ga
      : ℝ) : ℂ) + ((OX.e1 (L p).1 (L p).2 ga - 9 * OX.e2 (L p).1 (L p).2 ga : ℝ) : ℂ) * Complex.I)
    (((Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.mul c1').add
      (continuousOn_const.mul c2'))).add ((Complex.continuous_ofReal.comp_continuousOn (c1'.sub
      (continuousOn_const.mul c2'))).mul continuousOn_const)))
    (fun t ht => by
      obtain ⟨k, hk1, hk2⟩ := hk t ht
      have hs := hsub k hk1
      simp only [sub1, Bool.and_eq_true] at hs
      have := (eE1 (allv_enc (hPar (1, t) ⟨one1, ht⟩) (l := ⟨la0 + EP, 0⟩)
        (by simpa [hL] using hx la0 1) (hk2 mu0))).pos hs.1.1.1
      simpa using this)
    (fun t ht => by
      obtain ⟨k, hk1, hk2⟩ := hk t ht
      have hs := hsub k hk1
      simp only [sub1, Bool.and_eq_true] at hs
      have := (eE1 (allv_enc (hPar (-1, t) ⟨one2, ht⟩) (l := ⟨la0 - EP, 0⟩)
        (by simpa [hL, sub_eq_add_neg] using hx la0 (-1)) (hk2 mu0))).neg.pos hs.1.1.2
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
      linarith)
    (fun t ht => by
      obtain ⟨k, hk1, hk2⟩ := hk t ht
      have hs := hsub k hk1
      simp only [sub1, Bool.and_eq_true] at hs
      have := (eE2 (allv_enc (hPar (t, 1) ⟨ht, one1⟩) (m := ⟨mu0 + EP, 0⟩)
        (hk2 la0) (by simpa [hL] using hx mu0 1))).pos hs.1.2
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_zero, zero_mul, mul_one, zero_add, add_zero]
      linarith)
    (fun t ht => by
      obtain ⟨k, hk1, hk2⟩ := hk t ht
      have hs := hsub k hk1
      simp only [sub1, Bool.and_eq_true] at hs
      have := (eE2 (allv_enc (hPar (t, -1) ⟨ht, one2⟩) (m := ⟨mu0 - EP, 0⟩)
        (hk2 la0) (by simpa [hL, sub_eq_add_neg] using hx mu0 (-1)))).neg.pos hs.2
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_zero, zero_mul, mul_one, zero_add, add_zero]
      linarith)
  have hP := hPar p hp
  set la := (L p).1
  set mu := (L p).2
  have q1 := congrArg Complex.re hp0
  have q2 := congrArg Complex.im hp0
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, mul_zero, zero_mul, mul_one, zero_add, add_zero, Complex.add_re,
    Complex.mul_re, sub_zero, Complex.zero_re, Complex.zero_im] at q1 q2
  have hv := allv_enc hP (l := lB) (m := mB) hP.hla hP.hmu
  obtain ⟨d1, d2⟩ := div_enc hv.num hv.den chk_div.1
  obtain ⟨d3, d4⟩ := div_enc hv.g12 hv.g23 chk_div.2.1
  exact ⟨la, mu, ga, _, _, hP, hw, by linarith, by linarith, d1, d3, rfl, rfl, d2, d4⟩

end OX
end M_NB6

section M_NB7
open PowerSeries Set
namespace OX
open Bl

/-! ### discs -/
noncomputable def cx (u : Db) : ℂ := ((u.a : ℝ) : ℂ) + ((u.b : ℝ) : ℂ) * Complex.I
def DE (z : ℂ) (u : Db) : Prop := ‖z * 1125899906842624 - cx u‖ ≤ u.r

namespace Db
@[simp] theorem seq_eq {α : Type} (u : Db) (f : Db → α) : Db.seq u f = f u := by simp [Db.seq]
end Db

theorem DE.add {z w : ℂ} {u v : Db} (hz : DE z u) (hw : DE w v) : DE (z + w) (Db.add u v) := by
  unfold DE cx Db.add at *
  push_cast at *
  refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans (add_le_add hz hw))
  congr 1; ring

theorem DE.neg {z : ℂ} {u : Db} (hz : DE z u) : DE (-z) (Db.neg u) := by
  unfold DE cx Db.neg at *
  push_cast at *
  rw [← norm_neg]
  refine le_trans (le_of_eq ?_) hz
  congr 1; ring

theorem DE.sub {z w : ℂ} {u v : Db} (hz : DE z u) (hw : DE w v) : DE (z - w) (Db.sub u v) := by
  have h := hz.add hw.neg
  unfold DE cx Db.add Db.neg Db.sub at *
  simp only [sub_eq_add_neg] at *
  exact h

theorem DE.dbl {z : ℂ} {u : Db} (hz : DE z u) : DE (2 * z) (Db.dbl u) := by
  have := hz.add hz
  rw [← two_mul] at this
  exact this

theorem DE.conj {z : ℂ} {u : Db} (hz : DE z u) : DE ((starRingEnd ℂ) z) (Db.conj u) := by
  unfold DE cx Db.conj at *
  rw [← Complex.norm_conj]
  refine le_trans (le_of_eq ?_) hz
  congr 1
  simp only [map_sub, map_mul, map_add, Complex.conj_conj, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_ofNat]
  push_cast; ring

theorem DE.wd {z t : ℂ} {u : Db} {T : ℕ} (hz : DE z u) (ht : ‖t‖ * 1125899906842624 ≤ T) :
    DE (z + t) (Db.wd u T) := by
  unfold DE cx Db.wd at *
  push_cast at *
  have h1 : ‖t * 1125899906842624‖ ≤ T := by rw [norm_mul]; simpa using ht
  refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans (add_le_add hz h1))
  congr 1; ring

theorem DE.cast {z w : ℂ} {u : Db} (hz : DE z u) (h : z = w) : DE w u := h ▸ hz

theorem DE.zero : DE 0 ⟨0, 0, 0⟩ := by simp [DE, cx]

theorem DE.ofEnc {x : ℝ} {b : Bl} (h : Enc x b) : DE (x : ℂ) ⟨b.c, 0, b.r⟩ := by
  unfold Enc at h
  unfold DE cx
  have : (x : ℂ) * 1125899906842624 - (((b.c : ℝ) : ℂ) + (((0 : ℤ) : ℝ) : ℂ) * Complex.I) =
      ((x * 1125899906842624 - b.c : ℝ) : ℂ) := by push_cast; ring
  simp only
  rw [this, Complex.norm_real]
  exact h

theorem nm_le (u : Db) : ‖cx u‖ ≤ Db.nm u := by
  unfold cx Db.nm
  rw [Complex.norm_add_mul_I]
  have h1 := ndiv_err (27 * min u.a.natAbs u.b.natAbs) 64 (by norm_num)
  push_cast at h1 ⊢
  rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at h1 ⊢
  rw [← sq_abs (u.a : ℝ), ← sq_abs (u.b : ℝ)]
  set p := |(u.a : ℝ)|
  set q := |(u.b : ℝ)|
  have hp : 0 ≤ p := abs_nonneg _
  have hq : 0 ≤ q := abs_nonneg _
  have key : √(p ^ 2 + q ^ 2) ≤ max p q + 27 * min p q / 64 := by
    apply Real.sqrt_le_iff.2
    rcases le_total p q with h | h
    · rw [max_eq_right h, min_eq_left h]
      exact ⟨by positivity, by nlinarith⟩
    · rw [max_eq_left h, min_eq_right h]
      exact ⟨by positivity, by nlinarith⟩
  linarith

theorem DE.norm_le {z : ℂ} {u : Db} (hz : DE z u) : ‖z‖ * 1125899906842624 ≤ Db.nm u + u.r := by
  have h1 : ‖z * 1125899906842624‖ = ‖z‖ * 1125899906842624 := by rw [norm_mul]; simp
  rw [← h1]
  have := norm_sub_norm_le (z * 1125899906842624) (cx u)
  have h2 := nm_le u
  unfold DE at hz
  linarith

theorem DE.mul {z w : ℂ} {u v : Db} (hz : DE z u) (hw : DE w v) : DE (z * w) (Db.mul u v) := by
  have hu := nm_le u
  have hv := nm_le v
  unfold DE at *
  set d := z * 1125899906842624 - cx u with hd
  set e := w * 1125899906842624 - cx v with he
  have e1 := idiv_err (u.a * v.a - u.b * v.b) 1125899906842624 (by norm_num)
  have e2 := idiv_err (u.a * v.b + u.b * v.a) 1125899906842624 (by norm_num)
  have e3 := ndiv_err (Db.nm u * v.r + Db.nm v * u.r + u.r * v.r) 1125899906842624 (by norm_num)
  push_cast at e1 e2 e3
  have key : z * w * 1125899906842624 - cx (Db.mul u v) =
      (cx u * e + cx v * d + d * e) / 1125899906842624 +
      (((((u.a : ℝ) * v.a - u.b * v.b) / 1125899906842624 -
        (((u.a * v.a - u.b * v.b) / 1125899906842624 : ℤ) : ℝ) : ℝ) : ℂ) +
      ((((u.a : ℝ) * v.b + u.b * v.a) / 1125899906842624 -
        (((u.a * v.b + u.b * v.a) / 1125899906842624 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
    have hz' : z = (cx u + d) / 1125899906842624 := by rw [hd]; ring
    have hw' : w = (cx v + e) / 1125899906842624 := by rw [he]; ring
    rw [hz', hw']
    unfold cx Db.mul
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [key]
  have h1 : ‖(cx u * e + cx v * d + d * e) / 1125899906842624‖ ≤
      (Db.nm u * v.r + Db.nm v * u.r + u.r * v.r) / 1125899906842624 := by
    rw [norm_div]
    have : ‖(1125899906842624 : ℂ)‖ = 1125899906842624 := by simp
    rw [this]
    gcongr
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
    · rw [norm_mul]; gcongr
  refine (norm_add_le _ _).trans ?_
  have h2 := norm_add_le (((((u.a : ℝ) * v.a - u.b * v.b) / 1125899906842624 -
        (((u.a * v.a - u.b * v.b) / 1125899906842624 : ℤ) : ℝ) : ℝ) : ℂ))
      ((((u.a : ℝ) * v.b + u.b * v.a) / 1125899906842624 -
        (((u.a * v.b + u.b * v.a) / 1125899906842624 : ℤ) : ℝ) : ℝ) * Complex.I)
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real] at h2
  simp only [Real.norm_eq_abs] at h2
  have h3 : (Db.mul u v).r = (Db.nm u * v.r + Db.nm v * u.r + u.r * v.r) / 1125899906842624 + 3 := rfl
  rw [h3, Nat.cast_add]
  have h4 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [h4]
  linarith

/-! ### Horner -/

structure Rec3 {𝕜 : Type} [RCLike 𝕜] (c : ℕ → 𝕜) (x : 𝕜) (V D W : ℕ → 𝕜) : Prop where
  v : ∀ k, V k = c k + x * V (k + 1)
  d : ∀ k, D k = V (k + 1) + x * D (k + 1)
  w : ∀ k, W k = D (k + 1) + x * W (k + 1)

theorem hor_sound (X : Db) (l : List Bl) : ∀ (v d w : Db) (f : Db → Db → Db → Bool),
    hor X l v d w f = true → ∃ v' d' w', f v' d' w' = true ∧
      ∀ (c : ℕ → ℝ) (x : ℂ) (V D W : ℕ → ℂ), DE x X → Rec3 (fun n => (c n : ℂ)) x V D W →
        EL (fun i => c (l.length - 1 - i)) l → DE (V l.length) v → DE (D l.length) d →
        DE (W l.length) w → DE (V 0) v' ∧ DE (D 0) d' ∧ DE (W 0) w' := by
  induction l with
  | nil =>
    intro v d w f h
    exact ⟨v, d, w, h, fun c x V D W _ _ _ h1 h2 h3 => ⟨h1, h2, h3⟩⟩
  | cons b l ih =>
    intro v d w f h
    rw [hor] at h
    simp only [Db.seq_eq] at h
    obtain ⟨v', d', w', h1, h2⟩ := ih _ _ _ _ h
    refine ⟨v', d', w', h1, fun c x V D W hx hr hl hv hd hw => ?_⟩
    rw [EL_cons] at hl
    simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero] at hl hv hd hw
    refine h2 c x V D W hx hr (hl.2.congr fun i _ => by congr 1; omega) ?_ ?_ ?_
    · refine ((hv.mul hx).add (DE.ofEnc hl.1)).cast ?_
      rw [hr.v l.length]; ring
    · refine ((hd.mul hx).add hv).cast ?_
      rw [hr.d l.length]; ring
    · refine ((hw.mul hx).add hd).cast ?_
      rw [hr.w l.length]; ring

theorem horA_sound (l : List Bl) : ∀ (v d w : ℕ) (c : ℕ → ℝ) (V D W : ℕ → ℝ),
    Rec3 (fun n => |c n|) (36 / 25) V D W → EL (fun i => c (l.length - 1 - i)) l →
    V l.length * 1125899906842624 ≤ v → D l.length * 1125899906842624 ≤ d →
    W l.length * 1125899906842624 ≤ w →
    V 0 * 1125899906842624 ≤ (horA l v d w).1 ∧ D 0 * 1125899906842624 ≤ (horA l v d w).2.1 ∧
    W 0 * 1125899906842624 ≤ (horA l v d w).2.2 := by
  induction l with
  | nil => intro v d w c V D W _ _ h1 h2 h3; exact ⟨h1, h2, h3⟩
  | cons b l ih =>
    intro v d w c V D W hr hl hv hd hw
    rw [EL_cons] at hl
    simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero] at hl hv hd hw
    rw [horA]
    have k1 := ndiv_err (v * 36) 25 (by norm_num)
    have k2 := ndiv_err (d * 36) 25 (by norm_num)
    have k3 := ndiv_err (w * 36) 25 (by norm_num)
    push_cast at k1 k2 k3
    have kb : |c l.length| * 1125899906842624 ≤ (b.c.natAbs : ℕ) + (b.r : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      have h1 := hl.1
      unfold Enc at h1
      have h2 := abs_add_le (c l.length * 1125899906842624 - b.c) b.c
      rw [sub_add_cancel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1125899906842624)] at h2
      linarith
    refine ih _ _ _ c V D W hr (hl.2.congr fun i _ => by congr 1; omega) ?_ ?_ ?_
    · rw [hr.v l.length]; push_cast; linarith
    · rw [hr.d l.length]; push_cast; linarith
    · rw [hr.w l.length]; push_cast; linarith

end OX
end M_NB7

section M_NB8
open PowerSeries Set
namespace OX
open Bl

section TT
variable {𝕜 : Type} [RCLike 𝕜]

/-- divided derivatives of shifted series -/
noncomputable def TT (j : ℕ) (c : ℕ → 𝕜) (x : 𝕜) (k : ℕ) : 𝕜 :=
  ∑' n : ℕ, (((n + j).choose j : ℕ) : 𝕜) * c (k + n + j) * x ^ n

theorem geoC (j : ℕ) : HasSum (fun n : ℕ => (((n + j).choose j : ℕ) : ℝ) * (99 / 125 : ℝ) ^ n)
    (1 / (1 - 99 / 125) ^ (j + 1)) :=
  hasSum_choose_mul_geometric_of_norm_lt_one j (by rw [Real.norm_eq_abs, abs_lt]; constructor <;> norm_num)

theorem TT_bd {c : ℕ → 𝕜} {K : ℝ} (hc : ∀ n, ‖c n‖ ≤ K * (11 / 20 : ℝ) ^ n) {x : 𝕜}
    (hx : ‖x‖ ≤ 36 / 25) (j k n : ℕ) : ‖(((n + j).choose j : ℕ) : 𝕜) * c (k + n + j) * x ^ n‖ ≤
      K * (11 / 20 : ℝ) ^ (k + j) * ((((n + j).choose j : ℕ) : ℝ) * (99 / 125 : ℝ) ^ n) := by
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (hc 0)
  rw [norm_mul, norm_mul, norm_pow, RCLike.norm_natCast]
  calc _ ≤ (((n + j).choose j : ℕ) : ℝ) * (K * (11 / 20 : ℝ) ^ (k + n + j)) * (36 / 25) ^ n := by
        gcongr; exact hc _
    _ = K * (11 / 20 : ℝ) ^ (k + j) * ((((n + j).choose j : ℕ) : ℝ) * ((11 / 20) * (36 / 25) : ℝ) ^ n) := by
        rw [mul_pow, show k + n + j = k + j + n by ring, pow_add _ (k + j)]; ring
    _ = _ := by norm_num

theorem TT_s {c : ℕ → 𝕜} {K : ℝ} (hc : ∀ n, ‖c n‖ ≤ K * (11 / 20 : ℝ) ^ n) {x : 𝕜}
    (hx : ‖x‖ ≤ 36 / 25) (j k : ℕ) :
    Summable fun n : ℕ => (((n + j).choose j : ℕ) : 𝕜) * c (k + n + j) * x ^ n :=
  Summable.of_norm_bounded ((geoC j).summable.mul_left _) (TT_bd hc hx j k)

theorem TT_le {c : ℕ → 𝕜} {K : ℝ} (hc : ∀ n, ‖c n‖ ≤ K * (11 / 20 : ℝ) ^ n) {x : 𝕜}
    (hx : ‖x‖ ≤ 36 / 25) (j k : ℕ) :
    ‖TT j c x k‖ ≤ K * (11 / 20 : ℝ) ^ (k + j) * (1 / (1 - 99 / 125) ^ (j + 1)) :=
  tsum_of_norm_bounded ((geoC j).mul_left _) (TT_bd hc hx j k)

theorem TT_zero_rec {c : ℕ → 𝕜} {K : ℝ} (hc : ∀ n, ‖c n‖ ≤ K * (11 / 20 : ℝ) ^ n) {x : 𝕜}
    (hx : ‖x‖ ≤ 36 / 25) (k : ℕ) : TT 0 c x k = c k + x * TT 0 c x (k + 1) := by
  rw [TT, (TT_s hc hx 0 k).tsum_eq_zero_add, TT, ← tsum_mul_left]
  congr 1
  · simp
  · refine tsum_congr fun n => ?_
    rw [show k + (n + 1) + 0 = k + 1 + n + 0 by ring, pow_succ]; simp; ring

theorem TT_succ_rec {c : ℕ → 𝕜} {K : ℝ} (hc : ∀ n, ‖c n‖ ≤ K * (11 / 20 : ℝ) ^ n) {x : 𝕜}
    (hx : ‖x‖ ≤ 36 / 25) (j k : ℕ) :
    TT (j + 1) c x k = TT j c x (k + 1) + x * TT (j + 1) c x (k + 1) := by
  have h1 := TT_s hc hx j (k + 1)
  have h2 := (TT_s hc hx (j + 1) (k + 1)).mul_left x
  have h3 : Summable fun n : ℕ => (((n + j).choose (j + 1) : ℕ) : 𝕜) * c (k + 1 + n + j) * x ^ n := by
    rw [← summable_nat_add_iff 1]
    refine h2.congr fun n => ?_
    rw [show n + 1 + j = n + (j + 1) by ring, show k + 1 + (n + 1) + j = k + 1 + n + (j + 1) by ring]
    ring
  have h4 : ∑' n : ℕ, (((n + j).choose (j + 1) : ℕ) : 𝕜) * c (k + 1 + n + j) * x ^ n =
      x * TT (j + 1) c x (k + 1) := by
    rw [h3.tsum_eq_zero_add, TT, ← tsum_mul_left]
    simp only [zero_add, Nat.choose_succ_self, Nat.cast_zero, zero_mul]
    refine tsum_congr fun n => ?_
    rw [show n + 1 + j = n + (j + 1) by ring, show k + 1 + (n + 1) + j = k + 1 + n + (j + 1) by ring]
    ring
  rw [← h4, TT, TT, ← h1.tsum_add h3]
  refine tsum_congr fun n => ?_
  rw [show n + (j + 1) = n + j + 1 by ring, Nat.choose_succ_succ,
    show k + n + (j + 1) = k + 1 + n + j by ring]
  push_cast; ring

theorem TT_rec3 {c : ℕ → 𝕜} {K : ℝ} (hc : ∀ n, ‖c n‖ ≤ K * (11 / 20 : ℝ) ^ n) {x : 𝕜}
    (hx : ‖x‖ ≤ 36 / 25) : Rec3 c x (TT 0 c x) (TT 1 c x) (TT 2 c x) :=
  ⟨TT_zero_rec hc hx, TT_succ_rec hc hx 0, TT_succ_rec hc hx 1⟩

theorem TT_add {c d : ℕ → 𝕜} {K : ℝ} (hc : ∀ n, ‖c n‖ ≤ K * (11 / 20 : ℝ) ^ n)
    (hd : ∀ n, ‖d n‖ ≤ K * (11 / 20 : ℝ) ^ n) {x : 𝕜} (hx : ‖x‖ ≤ 36 / 25) (j k : ℕ) :
    TT j (fun n => c n + d n) x k = TT j c x k + TT j d x k := by
  unfold TT
  rw [← (TT_s hc hx j k).tsum_add (TT_s hd hx j k)]
  exact tsum_congr fun n => by ring

end TT

theorem TT_ev0 (A : PowerSeries ℂ) (x : ℂ) : TT 0 (fun n => coeff n A) x 0 = ev A x := by
  unfold TT ev
  exact tsum_congr fun n => by simp

theorem TT_ev1 (A : PowerSeries ℂ) (x : ℂ) : TT 1 (fun n => coeff n A) x 0 = ev (dd A) x := by
  unfold TT ev
  exact tsum_congr fun n => by simp [dd]

theorem TT_ev2 (A : PowerSeries ℂ) (x : ℂ) :
    2 * TT 2 (fun n => coeff n A) x 0 = ev (dd (dd A)) x := by
  unfold TT ev
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have h : (((n + 2).choose 2 : ℕ) : ℂ) * 2 = (n + 2) * (n + 1) := by
    have h1 := Nat.triangle_succ (n + 1)
    have h2 : (n + 2).choose 2 * 2 = (n + 2) * (n + 1) := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel]
      · rfl
      · exact (Nat.even_mul_pred_self (n + 2)).two_dvd
    exact_mod_cast h2
  simp only [dd, coeff_mk, zero_add]
  rw [show n + 1 + 1 = n + 2 by ring]
  push_cast
  linear_combination (coeff (n + 2) A * x ^ n) * h

/-- enclosure of a plan -/
structure PlE (c : ℕ → ℝ) (P : Pl) : Prop where
  el : EL (fun i => c (P.l.length - 1 - i)) P.l
  len : P.l.length = 21
  bd : ∀ n, ‖(c n : ℂ)‖ ≤ (11 / 5) * (11 / 20 : ℝ) ^ n
  tv : ∀ x : ℂ, ‖x‖ ≤ 36 / 25 →
    ‖TT 0 (fun n => if n < 21 then (0 : ℂ) else c n) x 0‖ * 1125899906842624 ≤ P.v
  td : ∀ x : ℂ, ‖x‖ ≤ 36 / 25 →
    ‖TT 1 (fun n => if n < 21 then (0 : ℂ) else c n) x 0‖ * 1125899906842624 ≤ P.d
  tw : ∀ x : ℂ, ‖x‖ ≤ 36 / 25 →
    ‖TT 2 (fun n => if n < 21 then (0 : ℂ) else c n) x 0‖ * 1125899906842624 ≤ P.w

theorem mkPl_enc {c : ℕ → ℝ} {l : List Bl} (hl : EL (fun i => c (60 - i)) l) (hn : l.length = 61)
    (hb : ∀ n, |c n| ≤ (11 / 5) * (11 / 20 : ℝ) ^ n) : PlE c (mkPl 20 60 l) := by
  have hbC : ∀ n, ‖(c n : ℂ)‖ ≤ (11 / 5) * (11 / 20 : ℝ) ^ n := fun n => by
    rw [Complex.norm_real]; exact hb n
  set t : ℕ → ℝ := fun n => if n < 21 then 0 else c n with ht
  have htb : ∀ n, ‖|t n|‖ ≤ (11 / 5) * (11 / 20 : ℝ) ^ n := fun n => by
    rw [Real.norm_eq_abs, abs_abs, ht]
    simp only
    split_ifs
    · rw [abs_zero]; positivity
    · exact hb n
  have hρ : ‖(36 / 25 : ℝ)‖ ≤ 36 / 25 := by rw [Real.norm_of_nonneg (by norm_num)]
  have hR := TT_rec3 htb hρ
  set L := l.take 40 ++ List.replicate 21 Bl.zero with hL
  have hLl : L.length = 61 := by rw [hL]; simp [hn]
  have hLe : EL (fun i => t (L.length - 1 - i)) L := by
    intro i hi
    rw [hLl] at hi ⊢
    show Enc (t (61 - 1 - i)) _
    rw [show 61 - 1 - i = 60 - i by omega]
    by_cases h40 : i < 40
    · have h1 := hl i (by omega)
      have e1 : L.getD i zero = l.getD i zero := by
        rw [hL, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [hn]; omega), List.getElem?_take, if_pos h40]
      rw [e1, ht]
      simp only
      rw [if_neg (by omega)]
      exact h1
    · have e1 : L.getD i zero = zero := by
        rw [hL, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hn]; omega)]
        rw [List.getElem?_replicate]
        split_ifs <;> rfl
      rw [e1, ht]
      simp only
      rw [if_pos (by omega)]
      exact Enc.zero
  have b0 := (le_abs_self _).trans (TT_le htb hρ 0 61)
  have b1 := (le_abs_self _).trans (TT_le htb hρ 1 61)
  have b2 := (le_abs_self _).trans (TT_le htb hρ 2 61)
  obtain ⟨r0, r1, r2⟩ := horA_sound L 3 6 15 t _ _ _ hR hLe
    (by rw [hLl]; refine le_trans (mul_le_mul_of_nonneg_right b0 (by norm_num)) ?_; norm_num)
    (by rw [hLl]; refine le_trans (mul_le_mul_of_nonneg_right b1 (by norm_num)) ?_; norm_num)
    (by rw [hLl]; refine le_trans (mul_le_mul_of_nonneg_right b2 (by norm_num)) ?_; norm_num)
  have cmp : ∀ (j : ℕ) (x : ℂ), ‖x‖ ≤ 36 / 25 →
      ‖TT j (fun n => if n < 21 then (0 : ℂ) else c n) x 0‖ ≤ TT j (fun n => |t n|) (36 / 25 : ℝ) 0 := by
    intro j x hx
    unfold TT
    refine tsum_of_norm_bounded (TT_s htb hρ j 0).hasSum fun n => ?_
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    have e : ‖(if 0 + n + j < 21 then (0 : ℂ) else c (0 + n + j))‖ = |t (0 + n + j)| := by
      rw [ht]; simp only
      split_ifs
      · simp
      · rw [Complex.norm_real, Real.norm_eq_abs]
    rw [e]
    have : ‖x‖ ^ n ≤ (36 / 25 : ℝ) ^ n := by gcongr
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hdl : (mkPl 20 60 l).l = l.drop 40 := rfl
  have hdn : (l.drop 40).length = 21 := by rw [List.length_drop, hn]
  refine ⟨?_, by rw [hdl, hdn], hbC, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hdl, hdn]
    exact (hl.drop 40).congr fun i _ => by congr 1; omega
  · exact (mul_le_mul_of_nonneg_right (cmp 0 x hx) (by norm_num)).trans r0
  · exact (mul_le_mul_of_nonneg_right (cmp 1 x hx) (by norm_num)).trans r1
  · exact (mul_le_mul_of_nonneg_right (cmp 2 x hx) (by norm_num)).trans r2

/-- one plan inside `jets` -/
theorem plan_sound (X : Db) (P : Pl) (f : Db → Db → Db → Bool)
    (h : hor X P.l ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ (fun v d w => f (Db.wd v P.v) (Db.wd d P.d)
      (Db.wd w P.w)) = true) : ∃ v d w, f v d w = true ∧
      ∀ (c : ℕ → ℝ) (x : ℂ), PlE c P → DE x X → ‖x‖ ≤ 36 / 25 →
        DE (TT 0 (fun n => (c n : ℂ)) x 0) v ∧ DE (TT 1 (fun n => (c n : ℂ)) x 0) d ∧
        DE (TT 2 (fun n => (c n : ℂ)) x 0) w := by
  obtain ⟨v, d, w, h1, h2⟩ := hor_sound X P.l _ _ _ _ h
  refine ⟨_, _, _, h1, fun c x hP hX hx => ?_⟩
  set c1 : ℕ → ℝ := fun n => if n < 21 then c n else 0 with hc1
  set c2 : ℕ → ℂ := fun n => if n < 21 then (0 : ℂ) else c n with hc2
  have b1 : ∀ n, ‖(c1 n : ℂ)‖ ≤ (11 / 5) * (11 / 20 : ℝ) ^ n := fun n => by
    rw [hc1]; simp only
    split_ifs
    · exact hP.bd n
    · simp only [Complex.ofReal_zero, norm_zero]; positivity
  have b2 : ∀ n, ‖c2 n‖ ≤ (11 / 5) * (11 / 20 : ℝ) ^ n := fun n => by
    rw [hc2]; simp only
    split_ifs
    · simp only [norm_zero]; positivity
    · exact hP.bd n
  have hs : (fun n => (c n : ℂ)) = fun n => (c1 n : ℂ) + c2 n := by
    funext n
    rw [hc1, hc2]; simp only
    split_ifs <;> simp
  have hz : ∀ j, TT j (fun n => (c1 n : ℂ)) x 21 = 0 := fun j => by
    unfold TT
    rw [← tsum_zero]
    refine tsum_congr fun n => ?_
    have : c1 (21 + n + j) = 0 := by rw [hc1]; simp only; rw [if_neg (by omega)]
    simp only [this]; simp
  obtain ⟨r0, r1, r2⟩ := h2 c1 x _ _ _ hX (TT_rec3 b1 hx) (hP.el.congr fun i hi => by
      rw [hP.len] at hi ⊢
      rw [hc1]; simp only; rw [if_pos (by omega)])
    (by rw [hP.len, hz]; exact DE.zero) (by rw [hP.len, hz]; exact DE.zero)
    (by rw [hP.len, hz]; exact DE.zero)
  rw [hs, TT_add b1 b2 hx, TT_add b1 b2 hx, TT_add b1 b2 hx]
  exact ⟨r0.wd (hP.tv x hx), r1.wd (hP.td x hx), r2.wd (hP.tw x hx)⟩

end OX
end M_NB8

section M_NB9
open PowerSeries Set
namespace OX
open Bl

def K3 (k : V3 → V3 → V3 → Bool) (y X v1 d1 w1 v2 d2 w2 v3 d3 w3 : Db) : Bool :=
  k ⟨v1, Db.mul y v2, v3⟩
    ⟨Db.mul (Db.dbl y) d1, Db.add v2 (Db.mul (Db.dbl X) d2), Db.mul (Db.dbl y) d3⟩
    ⟨Db.dbl (Db.add d1 (Db.dbl (Db.mul (Db.dbl X) w1))),
      Db.mul (Db.dbl y) (Db.add (Db.add (Db.dbl d2) d2) (Db.dbl (Db.mul (Db.dbl X) w2))),
      Db.dbl (Db.add d3 (Db.dbl (Db.mul (Db.dbl X) w3)))⟩

/-- values of the series in the square of the variable -/
noncomputable def Sv (c : ℕ → ℝ) (j : ℕ) (y : ℂ) : ℂ := TT j (fun n => (c n : ℂ)) (y * y) 0

structure V3E (p q r : ℂ) (f : V3) : Prop where
  x : DE p f.x
  y : DE q f.y
  z : DE r f.z

theorem jets_sound (P1 P2 P3 : Pl) (Y : Db) (k : V3 → V3 → V3 → Bool)
    (h : jets P1 P2 P3 Y k = true) : ∃ f f1 f2, k f f1 f2 = true ∧
      ∀ (c1 c2 c3 : ℕ → ℝ) (y : ℂ), PlE c1 P1 → PlE c2 P2 → PlE c3 P3 → DE y Y →
        ‖y * y‖ ≤ 36 / 25 →
        V3E (Sv c1 0 y) (y * Sv c2 0 y) (Sv c3 0 y) f ∧
        V3E (2 * y * Sv c1 1 y) (Sv c2 0 y + 2 * (y * y) * Sv c2 1 y) (2 * y * Sv c3 1 y) f1 ∧
        V3E (2 * (Sv c1 1 y + 2 * (2 * (y * y) * Sv c1 2 y)))
          (2 * y * (2 * Sv c2 1 y + Sv c2 1 y + 2 * (2 * (y * y) * Sv c2 2 y)))
          (2 * (Sv c3 1 y + 2 * (2 * (y * y) * Sv c3 2 y))) f2 := by
  unfold jets at h
  simp only [Db.seq_eq] at h
  obtain ⟨v1, d1, w1, h1, a1⟩ := plan_sound (Db.mul Y Y) P1 (fun v1 d1 w1 =>
    hor (Db.mul Y Y) P2.l ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ fun v2 d2 w2 =>
    hor (Db.mul Y Y) P3.l ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ fun v3 d3 w3 =>
    K3 k Y (Db.mul Y Y) v1 d1 w1 (Db.wd v2 P2.v) (Db.wd d2 P2.d) (Db.wd w2 P2.w)
      (Db.wd v3 P3.v) (Db.wd d3 P3.d) (Db.wd w3 P3.w)) h
  obtain ⟨v2, d2, w2, h2, a2⟩ := plan_sound (Db.mul Y Y) P2 (fun v2 d2 w2 =>
    hor (Db.mul Y Y) P3.l ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ fun v3 d3 w3 =>
    K3 k Y (Db.mul Y Y) v1 d1 w1 v2 d2 w2
      (Db.wd v3 P3.v) (Db.wd d3 P3.d) (Db.wd w3 P3.w)) h1
  obtain ⟨v3, d3, w3, h3, a3⟩ := plan_sound (Db.mul Y Y) P3 (fun v3 d3 w3 =>
    K3 k Y (Db.mul Y Y) v1 d1 w1 v2 d2 w2 v3 d3 w3) h2
  refine ⟨_, _, _, h3, fun c1 c2 c3 y p1 p2 p3 hy hx => ?_⟩
  have hX := hy.mul hy
  obtain ⟨b1, b2, b3⟩ := a1 c1 _ p1 hX hx
  obtain ⟨b4, b5, b6⟩ := a2 c2 _ p2 hX hx
  obtain ⟨b7, b8, b9⟩ := a3 c3 _ p3 hX hx
  exact ⟨⟨b1, hy.mul b4, b7⟩, ⟨hy.dbl.mul b2, b4.add (hX.dbl.mul b5), hy.dbl.mul b8⟩,
    ⟨(b2.add (hX.dbl.mul b3).dbl).dbl, hy.dbl.mul ((b5.dbl.add b5).add (hX.dbl.mul b6).dbl),
      (b8.add (hX.dbl.mul b9).dbl).dbl⟩⟩

def D3 (a b c d e f g h i : ℂ) : ℂ := (b * f - c * e) * g + (c * d - a * f) * h + (a * e - b * d) * i

theorem det3_enc {a b c d e f g h i : ℂ} {u v w : V3} (h1 : V3E a b c u) (h2 : V3E d e f v)
    (h3 : V3E g h i w) : DE (D3 a b c d e f g h i) (det3 u v w) :=
  ((((h1.y.mul h2.z).sub (h1.z.mul h2.y)).mul h3.x).add
    (((h1.z.mul h2.x).sub (h1.x.mul h2.z)).mul h3.y)).add
    (((h1.x.mul h2.y).sub (h1.y.mul h2.x)).mul h3.z)

theorem bar_enc {a b c : ℂ} {u : V3} (h : V3E a b c u) :
    V3E ((starRingEnd ℂ) a) ((starRingEnd ℂ) b) (-(starRingEnd ℂ) c) (bar u) :=
  ⟨h.x.conj, h.y.conj, h.z.conj.neg⟩

noncomputable def fE (c : ℕ → ℝ) (y : ℂ) : ℂ := Sv c 0 y
noncomputable def fO (c : ℕ → ℝ) (y : ℂ) : ℂ := y * Sv c 0 y
noncomputable def fE1 (c : ℕ → ℝ) (y : ℂ) : ℂ := 2 * y * Sv c 1 y
noncomputable def fO1 (c : ℕ → ℝ) (y : ℂ) : ℂ := Sv c 0 y + 2 * (y * y) * Sv c 1 y
noncomputable def fE2 (c : ℕ → ℝ) (y : ℂ) : ℂ := 2 * (Sv c 1 y + 2 * (2 * (y * y) * Sv c 2 y))
noncomputable def fO2 (c : ℕ → ℝ) (y : ℂ) : ℂ :=
  2 * y * (2 * Sv c 1 y + Sv c 1 y + 2 * (2 * (y * y) * Sv c 2 y))

section box
variable (c1 c2 c3 : ℕ → ℝ)
/-- the determinant -/
noncomputable def Cf (y : ℂ) : ℂ :=
  D3 (fE c1 y) (fO c2 y) (fE c3 y)
    ((starRingEnd ℂ) (fE c1 y)) ((starRingEnd ℂ) (fO c2 y)) (-(starRingEnd ℂ) (fE c3 y))
    (fE1 c1 y) (fO1 c2 y) (fE1 c3 y)

noncomputable def Da (y : ℂ) : ℂ :=
  D3 (fE c1 y) (fO c2 y) (fE c3 y)
    ((starRingEnd ℂ) (fE c1 y)) ((starRingEnd ℂ) (fO c2 y)) (-(starRingEnd ℂ) (fE c3 y))
    (fE2 c1 y) (fO2 c2 y) (fE2 c3 y)
noncomputable def Dc (y : ℂ) : ℂ :=
  D3 (fE c1 y) (fO c2 y) (fE c3 y)
    ((starRingEnd ℂ) (fE1 c1 y)) ((starRingEnd ℂ) (fO1 c2 y)) (-(starRingEnd ℂ) (fE1 c3 y))
    (fE1 c1 y) (fO1 c2 y) (fE1 c3 y)
end box

theorem hasDerivAt_Sv0 {c : ℕ → ℝ} (hc : ∀ n, ‖(c n : ℂ)‖ ≤ (11 / 5) * (11 / 20 : ℝ) ^ n) {y : ℂ}
    (hy : ‖y * y‖ < 5 / 3) : HasDerivAt (Sv c 0) (2 * y * Sv c 1 y) y ∧
      HasDerivAt (Sv c 1) (2 * y * (2 * Sv c 2 y)) y := by
  set A : PowerSeries ℂ := PowerSeries.mk fun n => (c n : ℂ) with hA
  have hcoef : (fun n => (c n : ℂ)) = fun n => coeff n A := by funext n; rw [hA, coeff_mk]
  have hG : Good A := Good.of_le (K := 11 / 5) fun n => by
    rw [hA, coeff_mk]
    refine (hc n).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) n) (by norm_num)
  have e0 : Sv c 0 = fun y => ev A (y * y) := by
    funext z; unfold Sv; rw [hcoef, TT_ev0]
  have e1 : Sv c 1 = fun y => ev (dd A) (y * y) := by
    funext z; unfold Sv; rw [hcoef, TT_ev1]
  have e2 : 2 * Sv c 2 y = ev (dd (dd A)) (y * y) := by
    unfold Sv; rw [hcoef, TT_ev2]
  have hs : HasDerivAt (fun y : ℂ => y * y) (2 * y) y := by
    have := (hasDerivAt_id y).mul (hasDerivAt_id y)
    refine this.congr_deriv ?_
    simp; ring
  constructor
  · have := HasDerivAt.comp (h := fun y : ℂ => y * y) (h₂ := ev A) y (hasDerivAt_ev hG hy) hs
    rw [e0, e1]
    refine this.congr_deriv ?_
    ring
  · have := HasDerivAt.comp (h := fun y : ℂ => y * y) (h₂ := ev (dd A)) y (hasDerivAt_ev hG.dd hy) hs
    rw [e2, e1]
    refine this.congr_deriv ?_
    ring

theorem hasDerivAt_f {c : ℕ → ℝ} (hc : ∀ n, ‖(c n : ℂ)‖ ≤ (11 / 5) * (11 / 20 : ℝ) ^ n) {y : ℂ}
    (hy : ‖y * y‖ < 5 / 3) : HasDerivAt (fE c) (fE1 c y) y ∧ HasDerivAt (fE1 c) (fE2 c y) y ∧
      HasDerivAt (fO c) (fO1 c y) y ∧ HasDerivAt (fO1 c) (fO2 c y) y := by
  obtain ⟨h0, h1⟩ := hasDerivAt_Sv0 hc hy
  have hi := hasDerivAt_id y
  refine ⟨h0, ?_, ?_, ?_⟩
  · refine (((hi.const_mul 2).mul h1)).congr_deriv ?_
    simp only [fE2, id]; ring
  · refine (hi.mul h0).congr_deriv ?_
    simp only [fO1, id]; ring
  · refine (h0.add (((hi.mul hi).const_mul 2).mul h1)).congr_deriv ?_
    simp only [fO2, id, Pi.mul_apply]; ring

theorem box_sound (P1 P2 P3 : Pl) (c1 c2 c3 : ℕ → ℝ) (p1 : PlE c1 P1) (p2 : PlE c2 P2)
    (p3 : PlE c3 P3) (a b : ℤ) (h : ℕ) (hh : 100 ≤ h) (hb : box P1 P2 P3 a b h = true) (y : ℂ)
    (h1 : |y.re * 1125899906842624 - a| ≤ h) (h2 : |y.im * 1125899906842624 - b| ≤ h) :
    Cf c1 c2 c3 y ≠ 0 := by
  unfold box at hb
  simp only [Db.seq_eq, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨hH, hab⟩, hj⟩ := hb
  set H := h * 3 / 2 with hHd
  obtain ⟨f, f1, f2, hj1, hf⟩ := jets_sound _ _ _ _ _ hj
  obtain ⟨g, g1, g2, hj2, hg⟩ := jets_sound _ _ _ _ _ hj1
  have hfin := of_decide_eq_true hj2
  set S : ℝ := 1125899906842624 with hS
  have hS0 : (0 : ℝ) < S := by rw [hS]; norm_num
  have hSC : (S : ℂ) = 1125899906842624 := by rw [hS]; push_cast; rfl
  have hSC0 : (S : ℂ) ≠ 0 := by exact_mod_cast hS0.ne'
  set z : ℂ := ((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I with hz
  set y0 : ℂ := z / S with hy0
  have hy0S : y0 * S = z := by rw [hy0, div_mul_cancel₀ _ hSC0]
  set v := y - y0 with hv
  have hHr : (h : ℝ) * 3 / 2 - 1 ≤ H := by
    have := ndiv_err (h * 3) 2 (by norm_num)
    push_cast at this
    rw [hHd]; push_cast; linarith
  have hvS : ‖v‖ * S ≤ H := by
    have e : ‖v‖ * S = ‖v * S‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hS0.le]
    have e2 : v * S = ((y.re * S - a : ℝ) : ℂ) + ((y.im * S - b : ℝ) : ℂ) * Complex.I := by
      rw [hv, sub_mul, hy0S, hz]
      conv_lhs => rw [← Complex.re_add_im y]
      push_cast; ring
    rw [e, e2, Complex.norm_add_mul_I]
    have hh' : (100 : ℝ) ≤ h := by exact_mod_cast hh
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have q1 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    have q2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
    nlinarith
  have hzn : ‖z‖ ≤ 1351079888211148 - H := by
    rw [hz, Complex.norm_add_mul_I]
    have hH' : (H : ℝ) ≤ 1351079888211148 := by exact_mod_cast hH
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    have := (Int.cast_le (R := ℝ)).2 hab
    push_cast at this
    nlinarith
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, DE (y0 + t * v) ⟨a, b, H⟩ ∧ ‖(y0 + t * v) * (y0 + t * v)‖ ≤ 36 / 25 := by
    intro t ht
    have h3 : ‖(t : ℂ) * v‖ * S ≤ H := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have : 0 ≤ ‖v‖ := norm_nonneg v
      nlinarith [ht.2, mul_nonneg (mul_nonneg (sub_nonneg.2 ht.2) this) hS0.le]
    have h4 : ‖(t : ℂ) * v * S‖ ≤ H := by
      rw [norm_mul, Complex.norm_real S, Real.norm_of_nonneg hS0.le]; exact h3
    constructor
    · unfold DE cx
      rw [← hSC]
      simp only
      rw [← hz, add_mul, hy0S, add_sub_cancel_left]
      exact h4
    · have h5 : ‖(y0 + t * v) * S‖ ≤ 1351079888211148 := by
        rw [add_mul, hy0S]
        exact (norm_add_le _ _).trans (by linarith)
      rw [norm_mul, Complex.norm_real S, Real.norm_of_nonneg hS0.le] at h5
      have h6 : ‖y0 + t * v‖ ≤ 6 / 5 := by
        by_contra hc
        push Not at hc
        rw [hS] at h5
        nlinarith
      rw [norm_mul]
      nlinarith [norm_nonneg (y0 + t * v)]
  have hD : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => Cf c1 c2 c3 (y0 + t * v))
      (v * Da c1 c2 c3 (y0 + t * v) + (starRingEnd ℂ) v * Dc c1 c2 c3 (y0 + t * v)) (Icc 0 1) t := by
    intro t ht
    refine HasDerivAt.hasDerivWithinAt ?_
    have hx : ‖(y0 + t * v) * (y0 + t * v)‖ < 5 / 3 := (hγ t ht).2.trans_lt (by norm_num)
    have hg : HasDerivAt (fun t : ℝ => y0 + (t : ℂ) * v) v t := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add y0
      simpa using this
    have cmp : ∀ {F : ℂ → ℂ} {F' : ℂ}, HasDerivAt F F' (y0 + t * v) →
        HasDerivAt (fun t : ℝ => F (y0 + (t : ℂ) * v)) (F' * v) t := fun {F F'} hF =>
      HasDerivAt.comp (h := fun t : ℝ => y0 + (t : ℂ) * v) (h₂ := F) t hF hg
    have cj : ∀ {F : ℝ → ℂ} {F' : ℂ}, HasDerivAt F F' t →
        HasDerivAt (fun t : ℝ => (starRingEnd ℂ) (F t)) ((starRingEnd ℂ) F') t := fun hF => hF.star
    obtain ⟨a1, a2, -, -⟩ := hasDerivAt_f p1.bd hx
    obtain ⟨-, -, a3, a4⟩ := hasDerivAt_f p2.bd hx
    obtain ⟨a5, a6, -, -⟩ := hasDerivAt_f p3.bd hx
    have b1 := cmp a1
    have b2 := cmp a2
    have b3 := cmp a3
    have b4 := cmp a4
    have b5 := cmp a5
    have b6 := cmp a6
    have k1 := ((b3.mul (cj b5).neg).sub (b5.mul (cj b3))).mul b2
    have k2 := ((b5.mul (cj b1)).sub (b1.mul (cj b5).neg)).mul b4
    have k3 := ((b1.mul (cj b3)).sub (b3.mul (cj b1))).mul b6
    refine ((k1.add k2).add k3).congr_deriv ?_
    simp only [Da, Dc, D3, map_mul, Pi.mul_apply, Pi.sub_apply, Pi.neg_apply]
    ring
  set M : ℝ := (Db.nm (det3 g (bar g) g2) + (det3 g (bar g) g2).r + Db.nm (det3 g (bar g1) g1) +
    (det3 g (bar g1) g1).r) / S with hM
  have hB : ∀ t ∈ Ico (0 : ℝ) 1, ‖v * Da c1 c2 c3 (y0 + t * v) +
      (starRingEnd ℂ) v * Dc c1 c2 c3 (y0 + t * v)‖ ≤ ‖v‖ * M := by
    intro t ht
    obtain ⟨q1, q2⟩ := hγ t ⟨ht.1, ht.2.le⟩
    obtain ⟨r0, r1, r2⟩ := hg c1 c2 c3 _ p1 p2 p3 q1 q2
    have s1 := (det3_enc r0 (bar_enc r0) r2).norm_le
    have s2 := (det3_enc r0 (bar_enc r1) r1).norm_le
    have t1 : ‖Da c1 c2 c3 (y0 + t * v)‖ * S ≤ _ := s1
    have t2 : ‖Dc c1 c2 c3 (y0 + t * v)‖ * S ≤ _ := s2
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [hM, le_div_iff₀ hS0]
    linarith
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01' hD hB
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hmv
  rw [show y0 + v = y by rw [hv]; ring] at hmv
  intro h0
  rw [h0, zero_sub, norm_neg] at hmv
  have hy0D : DE y0 ⟨a, b, 0⟩ := by
    unfold DE cx
    rw [← hSC]
    simp only
    rw [← hz, hy0S, sub_self, norm_zero]; simp
  have hy0n : ‖y0 * y0‖ ≤ 36 / 25 := by
    have := (hγ 0 ⟨le_rfl, zero_le_one⟩).2
    simpa using this
  obtain ⟨r0, r1, -⟩ := hf c1 c2 c3 y0 p1 p2 p3 hy0D hy0n
  have s1 := det3_enc r0 (bar_enc r0) r1
  set C0 := det3 f (bar f) f1
  have s2 : ‖Cf c1 c2 c3 y0 * S - cx C0‖ ≤ C0.r := by rw [hSC]; exact s1
  have s3 : ‖cx C0‖ ≤ ‖Cf c1 c2 c3 y0‖ * S + C0.r := by
    have := norm_sub_norm_le (cx C0) (Cf c1 c2 c3 y0 * S)
    rw [norm_sub_rev, norm_mul, Complex.norm_real S, Real.norm_of_nonneg hS0.le] at this
    linarith
  set MN : ℕ := Db.nm (det3 g (bar g) g2) + (det3 g (bar g) g2).r + Db.nm (det3 g (bar g1) g1) +
    (det3 g (bar g1) g1).r with hMN
  have hMM : M = MN / S := by rw [hM, hMN]; push_cast; rfl
  have k1 := ndiv_err (MN * H) 1125899906842624 (by norm_num)
  set q : ℕ := MN * H / 1125899906842624 with hq
  have k2 : ‖Cf c1 c2 c3 y0‖ * S ≤ q + 1 := by
    have k3 : ((MN * H : ℕ) : ℝ) / S ≤ q + 1 := by
      rw [hS]; push_cast at k1 ⊢; exact k1
    refine le_trans ?_ k3
    calc _ ≤ (‖v‖ * (MN / S)) * S := by rw [← hMM]; gcongr
      _ = MN * (‖v‖ * S) / S := by ring
      _ ≤ MN * H / S := by gcongr
      _ = _ := by push_cast; ring
  have k4 : ‖cx C0‖ ≤ C0.r + q + 1 := by linarith
  have k5 : ‖cx C0‖ ^ 2 = (C0.a : ℝ) ^ 2 + (C0.b : ℝ) ^ 2 := by
    unfold cx
    rw [Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]
  have k6 := (Int.cast_lt (R := ℝ)).2 hfin
  have k8 : ((C0.r : ℝ) + q + 1) * (C0.r + q + 1) < C0.a * C0.a + C0.b * C0.b := by
    exact_mod_cast hfin
  nlinarith [norm_nonneg (cx C0)]

end OX
end M_NB9

section M_NKQ
namespace OX
deriving instance DecidableEq for Bl
deriving instance DecidableEq for Pl
def qA : Pl := ⟨[⟨-49781418, 6066⟩,
 ⟨-38474320, 55551⟩,
 ⟨-198195878, 9183⟩,
 ⟨-648162498, 504170⟩,
 ⟨-1104587652, 123169⟩,
 ⟨-846014260, 1191498⟩,
 ⟨-4392818232, 200372⟩,
 ⟨-14647262558, 11433913⟩,
 ⟨-26299056206, 2883739⟩,
 ⟨-23454590154, 31024270⟩,
 ⟨-123354606671, 3264314⟩,
 ⟨-417058497104, 312446005⟩,
 ⟨-792366660120, 36457509⟩,
 ⟨-484600922923, 514086632⟩,
 ⟨-2572798771253, 422595067⟩,
 ⟨-7912881664679, 3559723475⟩,
 ⟨-10970273255181, 6548725633⟩,
 ⟨43456422745130, 60125550607⟩,
 ⟨221495018126089, 1431655770⟩,
 ⟨700420293645593, 500000000002⟩,
 ⟨1125899906842624, 0⟩], 217039256544, 5236343498289, 76902049126808⟩
def qB : Pl := ⟨[⟨-54269717, 174⟩,
 ⟨20698078, 460⟩,
 ⟨-163641980, 1846⟩,
 ⟨27459257, 726⟩,
 ⟨-1181789423, 3156⟩,
 ⟨429870962, 8346⟩,
 ⟨-3573346932, 34362⟩,
 ⟨642289784, 14619⟩,
 ⟨-27449578570, 65483⟩,
 ⟨10329184049, 168067⟩,
 ⟨-95636598498, 724764⟩,
 ⟨9547974768, 225876⟩,
 ⟨-763869497206, 1150922⟩,
 ⟨121239318633, 3369547⟩,
 ⟨-1571463367732, 15650373⟩,
 ⟨-1603190604751, 33772034⟩,
 ⟨-5879271599632, 128781209⟩,
 ⟨-22410609780209, 327235605⟩,
 ⟨177196014500871, 1145324614⟩,
 ⟨0, 0⟩,
 ⟨1125899906842624, 0⟩], 102626073981, 2748843317406, 43930010354192⟩
def qD : Pl := ⟨[⟨-62517406, 951⟩,
 ⟨83831733, 6743⟩,
 ⟨-212838611, 3286⟩,
 ⟨490170191, 52336⟩,
 ⟨-1365486703, 18550⟩,
 ⟨1788868823, 140955⟩,
 ⟨-4730627671, 64622⟩,
 ⟨11181925957, 1182524⟩,
 ⟨-32461208445, 416926⟩,
 ⟨45527451068, 3550182⟩,
 ⟨-128352266193, 1255275⟩,
 ⟨290094485924, 31877311⟩,
 ⟨-867969208579, 6036821⟩,
 ⟨652779977888, 60672929⟩,
 ⟨-1694159844956, 69833600⟩,
 ⟨-92625911288, 440010840⟩,
 ⟨3147288682717, 902145718⟩,
 ⟨-90493116391848, 6805931620⟩,
 ⟨221495018126089, 1431655770⟩,
 ⟨-434396604358584, 50000000002⟩,
 ⟨1125899906842624, 0⟩], 207790285639, 4857178519896, 68985697527749⟩
set_option maxRecDepth 100000 in
theorem chk_lit : PA beB = qA ∧ PB = qB ∧ PA deB = qD := by decide +kernel
/-- the sixteen parts of the quarter of the cell -/
def qq (i j : Nat) : Bool := quad qA qB qD 7 ((2 * i + 1) * 158250000000000) ((2 * j + 1) * 158250000000000) 158250000000000
/-- the finer parts -/
def qr (i j : Nat) : Bool := quad qA qB qD 6 ((2 * i + 1) * 79125000000000) ((2 * j + 1) * 79125000000000) 79125000000000
set_option maxRecDepth 100000 in
theorem chk_q1 : (qq 0 0 && qq 0 1 && qq 0 2 && qq 1 0 && qq 1 1 && qq 2 0 && qq 3 2 && qq 2 3 && qq 3 3) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem chk_q2 : qq 0 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_q3 : qq 3 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_q4 : qq 1 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_q5 : qq 2 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_q6 : qq 2 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_q7 : (qr 2 6 && qr 3 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_q8 : (qr 2 7 && qr 3 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_q9 : (qr 6 2 && qr 6 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_q10 : (qr 7 2 && qr 7 3) = true := by decide +kernel

theorem quad_step (P1 P2 P3 : Pl) (n : Nat) (a b : Int) (h : Nat) (a1 a2 b1 b2 : Int) (h2 : Nat)
    (e : h / 2 = h2) (ea1 : a - h2 = a1) (ea2 : a + h2 = a2) (eb1 : b - h2 = b1) (eb2 : b + h2 = b2)
    (q1 : quad P1 P2 P3 n a1 b1 h2 = true) (q2 : quad P1 P2 P3 n a1 b2 h2 = true)
    (q3 : quad P1 P2 P3 n a2 b1 h2 = true) (q4 : quad P1 P2 P3 n a2 b2 h2 = true) :
    quad P1 P2 P3 (n + 1) a b h = true := by
  subst ea1 ea2 eb1 eb2
  rw [quad]
  simp only [e]
  rw [q1, q2, q3, q4]
  simp

theorem chk_quad : quad qA qB qD 9 633000000000000 633000000000000 633000000000000 = true := by
  have h1 := chk_q1
  have h7 := chk_q7
  have h8 := chk_q8
  have h9 := chk_q9
  have h10 := chk_q10
  simp only [Bool.and_eq_true] at h1 h7 h8 h9 h10
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a00, a01⟩, a02⟩, a10⟩, a11⟩, a20⟩, a32⟩, a23⟩, a33⟩ := h1
  have a13 : qq 1 3 = true := quad_step _ _ _ _ _ _ _ _ _ _ _ 79125000000000 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h7.1 h8.1 h7.2 h8.2
  have a31 : qq 3 1 = true := quad_step _ _ _ _ _ _ _ _ _ _ _ 79125000000000 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h9.1 h9.2 h10.1 h10.2
  have b00 : quad qA qB qD 8 316500000000000 316500000000000 316500000000000 = true :=
    quad_step _ _ _ _ _ _ _ _ _ _ _ 158250000000000 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) a00 a01 a10 a11
  have b01 : quad qA qB qD 8 316500000000000 949500000000000 316500000000000 = true :=
    quad_step _ _ _ _ _ _ _ _ _ _ _ 158250000000000 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) a02 chk_q2 chk_q4 a13
  have b10 : quad qA qB qD 8 949500000000000 316500000000000 316500000000000 = true :=
    quad_step _ _ _ _ _ _ _ _ _ _ _ 158250000000000 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) a20 chk_q5 chk_q3 a31
  have b11 : quad qA qB qD 8 949500000000000 949500000000000 316500000000000 = true :=
    quad_step _ _ _ _ _ _ _ _ _ _ _ 158250000000000 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) chk_q6 a23 a32 a33
  exact quad_step _ _ _ _ _ _ _ _ _ _ _ 316500000000000 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) b00 b01 b10 b11
end OX
end M_NKQ

section M_NB10
open PowerSeries Set
namespace OX
open Bl

theorem out_sound {a b : ℤ} {h : ℕ} (ho : out a b h = true) {y : ℂ} (hr : 0 ≤ y.re) (hi : 0 ≤ y.im)
    (c1 : |(y * y).re| ≤ 1) (c2 : |(y * y).im| ≤ 1)
    (h1 : |y.re * 1125899906842624 - a| ≤ h) (h2 : |y.im * 1125899906842624 - b| ≤ h) : False := by
  rw [abs_le] at c1 c2 h1 h2
  simp only [Complex.mul_re, Complex.mul_im] at c1 c2
  set u := y.re * 1125899906842624 with hu
  set v := y.im * 1125899906842624 with hv
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  have e1 : u * u - v * v = (y.re * y.re - y.im * y.im) * 1267650600228229401496703205376 := by
    rw [hu, hv]; ring
  have e2 : 2 * (u * v) = (y.re * y.im + y.im * y.re) * 1267650600228229401496703205376 := by
    rw [hu, hv]; ring
  unfold out at ho
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ho
  rcases ho with (⟨h3, h4⟩ | ⟨h3, h4⟩) | ⟨⟨h3, h4⟩, h5⟩
  · have h3' := (Int.cast_lt (R := ℝ)).2 h3
    have h4' := (Int.cast_le (R := ℝ)).2 h4
    push_cast at h3' h4'
    have q1 : ((a : ℝ) - h) * (a - h) ≤ u * u := mul_self_le_mul_self h4' (by linarith)
    have q2 : v * v ≤ ((b : ℝ) + h) * (b + h) := mul_self_le_mul_self hv0 (by linarith)
    nlinarith
  · have h3' := (Int.cast_lt (R := ℝ)).2 h3
    have h4' := (Int.cast_le (R := ℝ)).2 h4
    push_cast at h3' h4'
    have q1 : ((b : ℝ) - h) * (b - h) ≤ v * v := mul_self_le_mul_self h4' (by linarith)
    have q2 : u * u ≤ ((a : ℝ) + h) * (a + h) := mul_self_le_mul_self hu0 (by linarith)
    nlinarith
  · have h3' := (Int.cast_lt (R := ℝ)).2 h3
    have h4' := (Int.cast_le (R := ℝ)).2 h4
    have h5' := (Int.cast_le (R := ℝ)).2 h5
    push_cast at h3' h4' h5'
    have q1 : ((a : ℝ) - h) * (b - h) ≤ u * v := mul_le_mul (by linarith) (by linarith) h5' hu0
    nlinarith

theorem quad_sound (P1 P2 P3 : Pl) (c1 c2 c3 : ℕ → ℝ) (p1 : PlE c1 P1) (p2 : PlE c2 P2)
    (p3 : PlE c3 P3) (n : ℕ) : ∀ (a b : ℤ) (h : ℕ), 0 < h → 2 ^ n * 100 ∣ h →
    quad P1 P2 P3 n a b h = true → ∀ y : ℂ, 0 ≤ y.re → 0 ≤ y.im → |(y * y).re| ≤ 1 →
    |(y * y).im| ≤ 1 → |y.re * 1125899906842624 - a| ≤ h → |y.im * 1125899906842624 - b| ≤ h →
    Cf c1 c2 c3 y ≠ 0 := by
  induction n with
  | zero =>
    intro a b h h0 hd hq y hr hi hc1 hc2 h1 h2
    rw [quad, Bool.or_eq_true] at hq
    rcases hq with hq | hq
    · exact (out_sound hq hr hi hc1 hc2 h1 h2).elim
    · exact box_sound P1 P2 P3 c1 c2 c3 p1 p2 p3 a b h (by have := Nat.le_of_dvd h0 hd; omega) hq y h1 h2
  | succ n ih =>
    intro a b h h0 hd hq y hr hi hc1 hc2 h1 h2
    rw [quad, Bool.or_eq_true, Bool.or_eq_true] at hq
    rcases hq with (hq | hq) | hq
    · exact (out_sound hq hr hi hc1 hc2 h1 h2).elim
    · rw [Bool.and_eq_true] at hq
      refine box_sound P1 P2 P3 c1 c2 c3 p1 p2 p3 a b h ?_ hq.2 y h1 h2
      have := Nat.le_of_dvd h0 hd
      have h3 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
      omega
    · obtain ⟨t, rfl⟩ := hd
      have e : 2 ^ (n + 1) * 100 * t / 2 = 2 ^ n * 100 * t := by
        rw [show 2 ^ (n + 1) * 100 * t = 2 * (2 ^ n * 100 * t) by ring]
        exact Nat.mul_div_cancel_left _ (by norm_num)
      simp only [e, Bool.and_eq_true] at hq
      obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ := hq
      have hp : 0 < 2 ^ n * 100 * t := by
        rcases Nat.eq_zero_or_pos t with rfl | ht
        · simp at h0
        · positivity
      have hdv : 2 ^ n * 100 ∣ 2 ^ n * 100 * t := Dvd.intro _ rfl
      have e2 : ((2 ^ (n + 1) * 100 * t : ℕ) : ℝ) = 2 * ((2 ^ n * 100 * t : ℕ) : ℝ) := by
        push_cast; ring
      rw [e2] at h1 h2
      set k := 2 ^ n * 100 * t
      rw [abs_le] at h1 h2
      rcases le_total (y.re * 1125899906842624) a with g1 | g1 <;>
        rcases le_total (y.im * 1125899906842624) b with g2 | g2
      · refine ih _ _ _ hp hdv q1 y hr hi hc1 hc2 ?_ ?_ <;> rw [abs_le] <;> push_cast <;>
          constructor <;> linarith
      · refine ih _ _ _ hp hdv q2 y hr hi hc1 hc2 ?_ ?_ <;> rw [abs_le] <;> push_cast <;>
          constructor <;> linarith
      · refine ih _ _ _ hp hdv q3 y hr hi hc1 hc2 ?_ ?_ <;> rw [abs_le] <;> push_cast <;>
          constructor <;> linarith
      · refine ih _ _ _ hp hdv q4 y hr hi hc1 hc2 ?_ ?_ <;> rw [abs_le] <;> push_cast <;>
          constructor <;> linarith

/-- coefficients of `A + t X B` -/
noncomputable def ceE (la mu ga t : ℝ) (n : ℕ) : ℝ :=
  Bc 1 la mu ga n + t * (if n = 0 then 0 else Bc 3 la mu ga (n - 1))

theorem comb_enc {t : ℝ} {b : Bl} (ht : Enc t b) (l : List Bl) : ∀ (l' : List Bl) (F G : ℕ → ℝ),
    l.length = l'.length + 1 → EL F l → EL G l' →
    EL (fun i => F i + t * (if i < l'.length then G i else 0)) (comb b l l') := by
  induction l with
  | nil => intro l' F G h; simp at h
  | cons a l ih =>
    intro l' F G h hF hG
    cases l' with
    | nil =>
      simp only [List.length_nil, List.length_cons] at h
      have : l = [] := List.length_eq_zero_iff.1 (by omega)
      subst this
      rw [comb]
      · refine hF.congr fun i _ => ?_
        simp
      · intro _ _ _ _ _ h; cases h
    | cons b' l' =>
      rw [comb, EL_cons]
      rw [EL_cons] at hF hG
      constructor
      · simpa using hF.1.add (ht.mul hG.1)
      · have := ih l' _ _ (by simpa using h) hF.2 hG.2
        refine this.congr fun i _ => ?_
        simp

theorem comb_len (b : Bl) (l : List Bl) : ∀ l' : List Bl, (comb b l l').length = l.length := by
  induction l with
  | nil => intro l'; rw [comb]; intro _ _ _ _ h; cases h
  | cons a l ih =>
    intro l'
    cases l' with
    | nil => rw [comb]; intro _ _ _ _ _ h; cases h
    | cons b' l' => rw [comb, List.length_cons, ih, List.length_cons]

theorem ceE_bd {la mu ga t : ℝ} (h : Par la mu ga) (ht : |t| ≤ 6230 / 10000) (n : ℕ) :
    |ceE la mu ga t n| ≤ (11 / 5) * (11 / 20 : ℝ) ^ n := by
  unfold ceE
  have h1 := Bc_le h 1 (by norm_num) n
  have h0 : (0 : ℝ) ≤ (11 / 20 : ℝ) ^ n := by positivity
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  split_ifs with hn
  · rw [abs_zero]; linarith
  · have h3 := Bc_le h 3 (by norm_num) (n - 1)
    have e : (11 / 20 : ℝ) ^ (n - 1) = 20 / 11 * (11 / 20 : ℝ) ^ n := by
      rw [← pow_sub_mul_pow (11 / 20 : ℝ) (by omega : 1 ≤ n)]; ring
    rw [e] at h3
    have := mul_le_mul ht h3 (abs_nonneg _) (by norm_num)
    nlinarith

theorem PlE_comb {la mu ga t : ℝ} {b : Bl} (h : Par la mu ga) (hb : Enc t b)
    (ht : |t| ≤ 6230 / 10000) : PlE (ceE la mu ga t) (PA b) := by
  have h1 := blst_enc h.hla h.hmu (aL_enc h.hga) 1 (by norm_num) 60 (by rw [aL_len]; norm_num)
  have h3 := blst_enc h.hla h.hmu (aL_enc h.hga) 3 (by norm_num) 59 (by rw [aL_len]; norm_num)
  have l1 : (BX 1 60).length = 61 := blst_len _ _ _ _ _
  have l3 : (BX 3 59).length = 60 := blst_len _ _ _ _ _
  refine mkPl_enc ?_ (by rw [comb_len, l1]) (ceE_bd h ht)
  have := comb_enc hb (BX 1 60) (BX 3 59) _ _ (by rw [l1, l3]) h1 h3
  refine this.congr fun i hi => ?_
  rw [comb_len, l1] at hi
  rw [l3]
  unfold ceE
  by_cases h6 : i < 60
  · rw [if_pos h6, if_neg (by omega), show 60 - i - 1 = 59 - i by omega]
  · rw [if_neg h6, if_pos (by omega)]

theorem PlE_B {la mu ga : ℝ} (h : Par la mu ga) : PlE (Bc 2 la mu ga) PB := by
  have h1 := blst_enc h.hla h.hmu (aL_enc h.hga) 2 (by norm_num) 60 (by rw [aL_len]; norm_num)
  refine mkPl_enc h1 (blst_len _ _ _ _ _) fun n => ?_
  have := Bc_le h 2 (by norm_num) n
  have h0 : (0 : ℝ) ≤ (11 / 20 : ℝ) ^ n := by positivity
  linarith

theorem Sv_neg (c : ℕ → ℝ) (j : ℕ) (y : ℂ) : Sv c j (-y) = Sv c j y := by
  unfold Sv; rw [neg_mul_neg]

theorem Sv_conj (c : ℕ → ℝ) (j : ℕ) (y : ℂ) :
    Sv c j ((starRingEnd ℂ) y) = (starRingEnd ℂ) (Sv c j y) := by
  unfold Sv TT
  rw [Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  simp

theorem Cf_neg (c1 c2 c3 : ℕ → ℝ) (y : ℂ) : Cf c1 c2 c3 (-y) = Cf c1 c2 c3 y := by
  simp only [Cf, fE, fO, fE1, fO1, Sv_neg, D3, map_mul, map_neg]
  ring

theorem Cf_conj (c1 c2 c3 : ℕ → ℝ) (y : ℂ) :
    Cf c1 c2 c3 ((starRingEnd ℂ) y) = (starRingEnd ℂ) (Cf c1 c2 c3 y) := by
  simp only [Cf, fE, fO, fE1, fO1, Sv_conj, D3, map_mul, map_neg, map_add, map_sub, Complex.conj_conj,
    map_ofNat]

theorem cne {la mu ga be de : ℝ} (h : Prm la mu ga be de) {y : ℂ} (h1 : |(y * y).re| ≤ 1)
    (h2 : |(y * y).im| ≤ 1) : Cf (ceE la mu ga be) (Bc 2 la mu ga) (ceE la mu ga de) y ≠ 0 := by
  have hb : |be| ≤ 6230 / 10000 := by
    have := abs_le.1 h.hbe
    simp only [beB] at this
    push_cast at this
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hd : |de| ≤ 6230 / 10000 := by
    have := abs_le.1 h.hde
    simp only [deB] at this
    push_cast at this
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have p1 := PlE_comb h.par h.hbe hb
  have p2 := PlE_B h.par
  have p3 := PlE_comb h.par h.hde hd
  rw [chk_lit.1] at p1
  rw [chk_lit.2.1] at p2
  rw [chk_lit.2.2] at p3
  set c1 := ceE la mu ga be
  set c2 := Bc 2 la mu ga
  set c3 := ceE la mu ga de
  have key : ∀ y : ℂ, 0 ≤ y.re → 0 ≤ y.im → |(y * y).re| ≤ 1 → |(y * y).im| ≤ 1 →
      Cf c1 c2 c3 y ≠ 0 := by
    intro y hr hi h1 h2
    have k1 := abs_le.1 h1
    have k2 := abs_le.1 h2
    simp only [Complex.mul_re, Complex.mul_im] at k1 k2
    have b1 : y.re ≤ 11 / 10 := by
      by_contra hc
      push Not at hc
      have : y.im ≤ 5 / 11 := by by_contra h; push Not at h; nlinarith
      nlinarith
    have b2 : y.im ≤ 11 / 10 := by
      by_contra hc
      push Not at hc
      have : y.re ≤ 5 / 11 := by by_contra h; push Not at h; nlinarith
      nlinarith
    refine quad_sound _ _ _ _ _ _ p1 p2 p3 9 _ _ _ (by norm_num) (by norm_num) chk_quad y hr hi h1 h2 ?_ ?_ <;>
      rw [abs_le] <;> push_cast <;> constructor <;> linarith
  have key2 : ∀ y : ℂ, 0 ≤ y.re → |(y * y).re| ≤ 1 → |(y * y).im| ≤ 1 → Cf c1 c2 c3 y ≠ 0 := by
    intro y hr h1 h2
    rcases le_total 0 y.im with hi | hi
    · exact key y hr hi h1 h2
    · have := key ((starRingEnd ℂ) y) (by simpa using hr) (by simpa using hi)
        (by rw [← map_mul, Complex.conj_re]; exact h1)
        (by rw [← map_mul, Complex.conj_im, abs_neg]; exact h2)
      rw [Cf_conj] at this
      intro h0
      rw [h0, map_zero] at this
      exact this rfl
  rcases le_total 0 y.re with hr | hr
  · exact key2 y hr h1 h2
  · have := key2 (-y) (by simpa using hr) (by rw [neg_mul_neg]; exact h1) (by rw [neg_mul_neg]; exact h2)
    rwa [Cf_neg] at this

end OX
end M_NB10

section M_L1
open PowerSeries Set
namespace OX

theorem hasDerivAt_ev_div {A : PowerSeries ℂ} (hA : Good A) (n : ℕ) {x : ℂ} (hx : ‖x‖ < 5 / 3)
    (h0 : x ≠ 0) : HasDerivAt (fun x => ev A x / x ^ n)
      (ev (th A - C (n : ℂ) * A) x / x ^ (n + 1)) x := by
  have h := (hasDerivAt_ev hA hx).div (hasDerivAt_pow n x) (pow_ne_zero n h0)
  refine h.congr_deriv ?_
  rw [ev_sub hA.th (hA.smul _) hx, ev_C_mul, ev_th hA hx]
  cases n with
  | zero => simp; field_simp
  | succ n =>
    rw [Nat.add_sub_cancel]
    field_simp
    ring

noncomputable def Wp (ga : ℝ) (x : ℂ) : ℂ := ev (QS ga) x / x ^ 2
noncomputable def W1 (ga : ℝ) (x : ℂ) : ℂ := ev (th (QS ga) - C 2 * QS ga) x / x ^ 3

variable {la mu ga be de : ℝ}

theorem hasDerivAt_Wp (h : Enc ga ⟨ga0, 1200000⟩) {x : ℂ} (hx : ‖x‖ < 5 / 3) (h0 : x ≠ 0) :
    HasDerivAt (Wp ga) (W1 ga x) x := by
  have := hasDerivAt_ev_div (gQS h) 2 hx h0
  exact_mod_cast this

theorem hasDerivAt_W1 (h : Enc ga ⟨ga0, 1200000⟩) {x : ℂ} (hx : ‖x‖ < 5 / 3) (h0 : x ≠ 0) :
    HasDerivAt (W1 ga) (6 * Wp ga x ^ 2 - 10 * ga) x := by
  have g := gQS h
  have := hasDerivAt_ev_div (g.th.sub (g.smul 2)) 3 hx h0
  refine this.congr_deriv ?_
  have e : ((3 : ℕ) : ℂ) = 3 := by norm_num
  rw [e, QS_eq, ev_sub ((g.mul g).smul _) ((Good.X.pow 4).smul _) hx, ev_C_mul, ev_C_mul,
    ev_mul g g hx, ev_X_pow, Wp]
  field_simp
  ring

theorem Wp_neg (x : ℂ) : Wp ga (-x) = Wp ga x := by
  unfold Wp; rw [ev_QS, ev_QS, show (-x) ^ 4 = x ^ 4 by ring, show (-x) ^ 2 = x ^ 2 by ring]
theorem Wp_I (x : ℂ) : Wp ga (Complex.I * x) = -Wp ga x := by
  unfold Wp; rw [ev_QS, ev_QS, mul_pow, mul_pow, Complex.I_pow_four, one_mul, Complex.I_sq]
  rw [neg_one_mul, div_neg]

theorem nrm_lt {x : ℂ} (h1 : |x.re| < 9 / 8) (h2 : |x.im| < 9 / 8) : ‖x‖ < 5 / 3 := by
  have a := sq_lt_sq' (abs_lt.1 h1).1 (abs_lt.1 h1).2
  have b := sq_lt_sq' (abs_lt.1 h2).1 (abs_lt.1 h2).2
  have : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  nlinarith [norm_nonneg x]

/-- the strip near -1 -/
def ST (x : ℂ) : Prop := |x.re + 1| < 1 / 8 ∧ |x.im| < 9 / 8

theorem ST.l {x : ℂ} (h : ST x) : ‖x‖ < 5 / 3 ∧ x ≠ 0 := by
  obtain ⟨h1, h2⟩ := h
  rw [abs_lt] at h1
  constructor
  · exact nrm_lt (by rw [abs_lt]; constructor <;> linarith) h2
  · rintro rfl; norm_num at h1

theorem ST.r {x : ℂ} (h : ST x) : ‖x + 2‖ < 5 / 3 ∧ x + 2 ≠ 0 := by
  obtain ⟨h1, h2⟩ := h
  rw [abs_lt] at h1
  constructor
  · refine nrm_lt ?_ (by simpa using h2)
    rw [Complex.add_re, abs_lt]; norm_num; constructor <;> linarith
  · intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith

theorem W1_one (h : Enc ga ⟨ga0, 1200000⟩) (hw : wA ga = 0) : W1 ga 1 = 0 ∧ W1 ga (-1) = 0 := by
  have g := gQS h
  have h1 : W1 ga 1 = 0 := by unfold W1; rw [ev_wA, hw]; simp
  refine ⟨h1, ?_⟩
  have a1 := hasDerivAt_Wp h (x := -1) (by norm_num) (by norm_num)
  have a2 := hasDerivAt_Wp h (x := - -1) (by norm_num) (by norm_num)
  have a3 := HasDerivAt.comp (h := fun x : ℂ => -x) (h₂ := Wp ga) (-1 : ℂ) a2 (hasDerivAt_neg (-1 : ℂ))
  have e : (Wp ga ∘ fun x : ℂ => -x) = Wp ga := by funext x; exact Wp_neg x
  rw [e, neg_neg, h1] at a3
  have := a1.unique a3
  simpa using this

theorem Wp_T (h : Enc ga ⟨ga0, 1200000⟩) (hw : wA ga = 0) {x : ℂ} (hx : ST x) :
    Wp ga (x + 2) = Wp ga x := by
  set γ : ℝ → ℂ := fun t => -1 + t * (x + 1) with hγ
  have hS : ∀ t ∈ Icc (0 : ℝ) 1, ST (γ t) := by
    intro t ht
    obtain ⟨h1, h2⟩ := hx
    constructor
    · have : (γ t).re + 1 = t * (x.re + 1) := by simp [hγ]
      rw [this, abs_mul, abs_of_nonneg ht.1]
      nlinarith [ht.2, abs_nonneg (x.re + 1), mul_nonneg (sub_nonneg.2 ht.2) (abs_nonneg (x.re + 1))]
    · have : (γ t).im = t * x.im := by simp [hγ]
      rw [this, abs_mul, abs_of_nonneg ht.1]
      nlinarith [ht.2, abs_nonneg x.im, mul_nonneg (sub_nonneg.2 ht.2) (abs_nonneg x.im)]
  have hg : ∀ t : ℝ, HasDerivAt γ (x + 1) t := fun t => by
    have := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (x + 1)).const_add (-1)
    exact this.congr_deriv (by simp)
  have hg2 : ∀ t : ℝ, HasDerivAt (fun t => γ t + 2) (x + 1) t := fun t => (hg t).add_const 2
  set u : ℝ → ℂ := fun t => Wp ga (γ t + 2) - Wp ga (γ t) with hu
  set v : ℝ → ℂ := fun t => W1 ga (γ t + 2) - W1 ga (γ t) with hv
  set m : ℝ → ℂ := fun t => 6 * (Wp ga (γ t + 2) + Wp ga (γ t)) with hm
  have d1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => Wp ga (γ t)) (W1 ga (γ t) * (x + 1)) t :=
    fun t ht => HasDerivAt.comp (h₂ := Wp ga) (h := γ) t
      (hasDerivAt_Wp h (hS t ht).l.1 (hS t ht).l.2) (hg t)
  have d2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => Wp ga (γ t + 2)) (W1 ga (γ t + 2) * (x + 1)) t :=
    fun t ht => HasDerivAt.comp (h₂ := Wp ga) (h := fun t => γ t + 2) t
      (hasDerivAt_Wp h (hS t ht).r.1 (hS t ht).r.2) (hg2 t)
  have d3 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => W1 ga (γ t))
      ((6 * Wp ga (γ t) ^ 2 - 10 * ga) * (x + 1)) t :=
    fun t ht => HasDerivAt.comp (h₂ := W1 ga) (h := γ) t
      (hasDerivAt_W1 h (hS t ht).l.1 (hS t ht).l.2) (hg t)
  have d4 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => W1 ga (γ t + 2))
      ((6 * Wp ga (γ t + 2) ^ 2 - 10 * ga) * (x + 1)) t :=
    fun t ht => HasDerivAt.comp (h₂ := W1 ga) (h := fun t => γ t + 2) t
      (hasDerivAt_W1 h (hS t ht).r.1 (hS t ht).r.2) (hg2 t)
  have mc : ContinuousOn m (Icc 0 1) := fun t ht =>
    (continuousAt_const.mul ((d2 t ht).continuousAt.add (d1 t ht).continuousAt)).continuousWithinAt
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn mc
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, zero_le_one⟩)
  have hD : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => (u t, v t))
      (v t * (x + 1), m t * u t * (x + 1)) t := by
    intro t ht
    have h1 : HasDerivAt u (v t * (x + 1)) t :=
      ((d2 t ht).sub (d1 t ht)).congr_deriv (by simp only [hv]; ring)
    have h2 : HasDerivAt v (m t * u t * (x + 1)) t :=
      ((d4 t ht).sub (d3 t ht)).congr_deriv (by simp only [hm, hu]; ring)
    exact h1.prodMk h2
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := fun t => (u t, v t))
    (f' := fun t => (v t * (x + 1), m t * u t * (x + 1))) (K := (1 + K) * ‖x + 1‖) (a := 0) (b := 1)
    (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hD t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) ?_ ?_ 1 ⟨zero_le_one, le_rfl⟩
  · have := congrArg Prod.fst hz
    simp only [hu, hγ, Prod.fst_zero, Complex.ofReal_one, one_mul] at this
    rw [show -1 + (x + 1) = x by ring] at this
    exact sub_eq_zero.1 this
  · have e0 : γ 0 = -1 := by simp [hγ]
    obtain ⟨w1, w2⟩ := W1_one h hw
    simp only [hu, hv, e0]
    rw [show (-1 : ℂ) + 2 = 1 by norm_num, w1, w2, Wp_neg]
    simp
  · intro t ht
    have hm1 := hK t ⟨ht.1, ht.2.le⟩
    have n1 : ‖u t‖ ≤ ‖(u t, v t)‖ := norm_fst_le (u t, v t)
    have n2 : ‖v t‖ ≤ ‖(u t, v t)‖ := norm_snd_le (u t, v t)
    have n0 := norm_nonneg (x + 1)
    have n3 := norm_nonneg (u t, v t)
    refine max_le ?_ ?_
    · simp only [norm_mul]
      calc _ ≤ ‖(u t, v t)‖ * ‖x + 1‖ := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hK0 n0) n3]
    · simp only [norm_mul]
      calc _ ≤ K * ‖(u t, v t)‖ * ‖x + 1‖ := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg n0 n3]

/-- the strip near -i -/
def SU (x : ℂ) : Prop := |x.im + 1| < 1 / 8 ∧ |x.re| < 9 / 8

theorem SU.l {x : ℂ} (h : SU x) : ‖x‖ < 5 / 3 ∧ x ≠ 0 := by
  obtain ⟨h1, h2⟩ := h
  rw [abs_lt] at h1
  constructor
  · exact nrm_lt h2 (by rw [abs_lt]; constructor <;> linarith)
  · rintro rfl; norm_num at h1

theorem SU.r {x : ℂ} (h : SU x) : ‖x + 2 * Complex.I‖ < 5 / 3 ∧ x + 2 * Complex.I ≠ 0 := by
  obtain ⟨h1, h2⟩ := h
  rw [abs_lt] at h1
  constructor
  · refine nrm_lt (by simpa using h2) ?_
    simp only [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.I_im, Complex.im_ofNat,
      Complex.I_re]
    rw [abs_lt]; constructor <;> linarith
  · intro h0
    have := congrArg Complex.im h0
    simp at this
    linarith

theorem Wp_U (h : Enc ga ⟨ga0, 1200000⟩) (hw : wA ga = 0) {x : ℂ} (hx : SU x) :
    Wp ga (x + 2 * Complex.I) = Wp ga x := by
  have hS : ST (-Complex.I * x) := by
    obtain ⟨h1, h2⟩ := hx
    constructor
    · simpa using h1
    · simpa using h2
  have h1 := Wp_T h hw hS
  have h2 := Wp_I (ga := ga) (-Complex.I * x + 2)
  have h3 := Wp_I (ga := ga) (-Complex.I * x)
  have e1 : Complex.I * (-Complex.I * x) = x := by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I]; ring
  rw [mul_add, e1] at h2
  rw [e1] at h3
  rw [mul_comm 2, h2, h1, h3]

/-- the coefficient of the third order equation -/
noncomputable def Ph (la ga : ℝ) (x : ℂ) : ℂ := ev (PsS la ga) x / x ^ 2

theorem Ph_eq (h : Enc ga ⟨ga0, 1200000⟩) {x : ℂ} (hx : ‖x‖ < 5 / 3) (h0 : x ≠ 0) :
    Ph la ga x = 3 / 4 * Wp ga x - la := by
  unfold Ph Wp
  rw [ev_PsS h hx]
  field_simp

theorem Ph_neg (h : Enc ga ⟨ga0, 1200000⟩) {x : ℂ} (hx : ‖x‖ < 5 / 3) (h0 : x ≠ 0) :
    Ph la ga (-x) = Ph la ga x := by
  rw [Ph_eq h hx h0, Ph_eq h (by rwa [norm_neg]) (neg_ne_zero.2 h0), Wp_neg]
theorem Ph_T (h : Enc ga ⟨ga0, 1200000⟩) (hw : wA ga = 0) {x : ℂ} (hx : ST x) :
    Ph la ga (x + 2) = Ph la ga x := by
  rw [Ph_eq h hx.l.1 hx.l.2, Ph_eq h hx.r.1 hx.r.2, Wp_T h hw hx]
theorem Ph_U (h : Enc ga ⟨ga0, 1200000⟩) (hw : wA ga = 0) {x : ℂ} (hx : SU x) :
    Ph la ga (x + 2 * Complex.I) = Ph la ga x := by
  rw [Ph_eq h hx.l.1 hx.l.2, Ph_eq h hx.r.1 hx.r.2, Wp_U h hw hx]

end OX
end M_L1

section M_L2
open PowerSeries Set Matrix
namespace OX
variable {la mu ga be de : ℝ}

noncomputable def Js (la mu ga : ℝ) (i k : Fin 3) : PowerSeries ℂ :=
  ![Pp ((i : ℕ) + 1) la mu ga, Qq ((i : ℕ) + 1) la mu ga, Ss ((i : ℕ) + 1) la mu ga] k

/-- the matrix of normalised jets -/
noncomputable def Jm (la mu ga : ℝ) (y : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := fun i k =>
  y ^ ((i : ℕ) + 1) * ev (Js la mu ga i k) (y * y) / (y * y) ^ (k : ℕ)

theorem i_ok (i : Fin 3) : (i : ℕ) + 1 = 1 ∨ (i : ℕ) + 1 = 2 ∨ (i : ℕ) + 1 = 3 := by omega

theorem gJs (h : Par la mu ga) (i k : Fin 3) : Good (Js la mu ga i k) := by
  fin_cases k
  · exact gP h (i_ok i)
  · exact gQ h (i_ok i)
  · exact gS h (i_ok i)

theorem hasDerivAt_col {A : PowerSeries ℂ} (hA : Good A) (j k : ℕ) {y : ℂ} (hy : ‖y * y‖ < 5 / 3)
    (h0 : y ≠ 0) : HasDerivAt (fun y => y ^ (j + 1) * ev A (y * y) / (y * y) ^ k)
      (2 * y * (y ^ (j + 1) * ev (th A + C (((j + 1 : ℕ) : ℂ) / 2 - k) * A) (y * y) /
        (y * y) ^ (k + 1))) y := by
  have hs : HasDerivAt (fun y : ℂ => y * y) (2 * y) y := by
    refine ((hasDerivAt_id y).mul (hasDerivAt_id y)).congr_deriv ?_
    simp; ring
  have h1 := HasDerivAt.comp (h := fun y : ℂ => y * y) (h₂ := fun x => ev A x / x ^ k) y
    (hasDerivAt_ev_div hA k hy (mul_ne_zero h0 h0)) hs
  have h2 := (hasDerivAt_pow (j + 1) y).mul h1
  have e : (fun y => y ^ (j + 1) * ev A (y * y) / (y * y) ^ k) =
      (fun x => x ^ (j + 1)) * ((fun x => ev A x / x ^ k) ∘ fun y => y * y) := by
    funext z; simp only [Pi.mul_apply, Function.comp]; rw [mul_div_assoc]
  rw [e]
  refine h2.congr_deriv ?_
  rw [ev_sub hA.th (hA.smul _) hy, ev_add hA.th (hA.smul _) hy, ev_C_mul, ev_C_mul,
    Nat.add_sub_cancel]
  simp only [Function.comp]
  push_cast
  field_simp
  ring

theorem Jm_d0 (h : Par la mu ga) (i : Fin 3) {y : ℂ} (hy : ‖y * y‖ < 5 / 3) (h0 : y ≠ 0) :
    HasDerivAt (fun y => Jm la mu ga y i 0) (2 * y * Jm la mu ga y i 1) y := by
  refine (hasDerivAt_col (gJs h i 0) i 0 hy h0).congr_deriv ?_
  have e : th (Js la mu ga i 0) + C ((((i : ℕ) + 1 : ℕ) : ℂ) / 2 - (0 : ℕ)) * Js la mu ga i 0 =
      Js la mu ga i 1 := by
    simp only [Js, Matrix.cons_val_zero, Matrix.cons_val_one, Qq]
    rw [Nat.cast_zero, sub_zero]
  rw [e]; rfl

theorem Jm_d1 (h : Par la mu ga) (i : Fin 3) {y : ℂ} (hy : ‖y * y‖ < 5 / 3) (h0 : y ≠ 0) :
    HasDerivAt (fun y => Jm la mu ga y i 1)
      (2 * y * (Jm la mu ga y i 2 - Ph la ga (y * y) / 2 * Jm la mu ga y i 0)) y := by
  refine (hasDerivAt_col (gJs h i 1) i 1 hy h0).congr_deriv ?_
  have e : th (Js la mu ga i 1) + C ((((i : ℕ) + 1 : ℕ) : ℂ) / 2 - (1 : ℕ)) * Js la mu ga i 1 =
      Js la mu ga i 2 - C (1 / 2 : ℂ) * (PsS la ga * Js la mu ga i 0) := by
    simp only [Js, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Ss]
    rw [Nat.cast_one]
    ring
  rw [e, ev_sub (gJs h i 2) (((gPs h.hga).mul (gJs h i 0)).smul _) hy, ev_C_mul,
    ev_mul (gPs h.hga) (gJs h i 0) hy]
  simp only [Jm, Ph, Fin.val_zero, Fin.val_two, pow_zero, div_one]
  field_simp
  ring

theorem Jm_d2 (h : Par la mu ga) (i : Fin 3) {y : ℂ} (hy : ‖y * y‖ < 5 / 3) (h0 : y ≠ 0) :
    HasDerivAt (fun y => Jm la mu ga y i 2)
      (2 * y * (-mu * Jm la mu ga y i 0 - Ph la ga (y * y) / 2 * Jm la mu ga y i 1)) y := by
  refine (hasDerivAt_col (gJs h i 2) i 2 hy h0).congr_deriv ?_
  have e : th (Js la mu ga i 2) + C ((((i : ℕ) + 1 : ℕ) : ℂ) / 2 - (2 : ℕ)) * Js la mu ga i 2 =
      -(C (mu : ℂ) * (X ^ 3 * Js la mu ga i 0)) - C (1 / 2 : ℂ) * (PsS la ga * Js la mu ga i 1) := by
    simp only [Js, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [← Ss_eq _ (i_ok i)]
    norm_num
  rw [e, ev_sub (((Good.X.pow 3).mul (gJs h i 0)).smul _).neg
    (((gPs h.hga).mul (gJs h i 1)).smul _) hy, ev_neg, ev_C_mul, ev_C_mul,
    ev_mul (gPs h.hga) (gJs h i 1) hy, ev_mul (Good.X.pow 3) (gJs h i 0) hy, ev_X_pow]
  simp only [Jm, Ph, Fin.val_zero, Fin.val_one, pow_zero, div_one, pow_one]
  field_simp
  ring

/-- the pairing -/
def Pr (A B : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ := fun i j =>
  A i 0 * B j 2 + A i 1 * B j 1 + A i 2 * B j 0

theorem pair_deriv (h : Par la mu ga) {s1 s2 : ℂ → ℂ} {x c : ℂ} (hc : ‖x + c‖ < 5 / 3)
    (hc0 : x + c ≠ 0) (hx : ‖x‖ < 5 / 3) (hx0 : x ≠ 0)
    (e1 : s1 x * s1 x = x + c) (e2 : s2 x * s2 x = -x)
    (d1 : HasDerivAt s1 (1 / (2 * s1 x)) x) (d2 : HasDerivAt s2 (-1 / (2 * s2 x)) x)
    (hP : Ph la ga (x + c) = Ph la ga x) (i j : Fin 3) :
    HasDerivAt (fun x => Pr (Jm la mu ga (s1 x)) (Jm la mu ga (s2 x)) i j) 0 x := by
  have n1 : s1 x ≠ 0 := by intro h0; rw [h0, zero_mul] at e1; exact hc0 e1.symm
  have n2 : s2 x ≠ 0 := by
    intro h0; rw [h0, zero_mul] at e2; exact hx0 (neg_eq_zero.1 e2.symm)
  have l1 : ‖s1 x * s1 x‖ < 5 / 3 := by rw [e1]; exact hc
  have l2 : ‖s2 x * s2 x‖ < 5 / 3 := by rw [e2, norm_neg]; exact hx
  have a0 := (Jm_d0 h i l1 n1).comp x d1
  have a1 := (Jm_d1 h i l1 n1).comp x d1
  have a2 := (Jm_d2 h i l1 n1).comp x d1
  have b0 := (Jm_d0 h j l2 n2).comp x d2
  have b1 := (Jm_d1 h j l2 n2).comp x d2
  have b2 := (Jm_d2 h j l2 n2).comp x d2
  refine (((a0.mul b2).add (a1.mul b1)).add (a2.mul b0)).congr_deriv ?_
  rw [e1, e2, hP, Ph_neg h.hga hx hx0]
  simp only [Function.comp]
  field_simp
  ring

/-- the branch of the square root -/
noncomputable def sq (x : ℂ) : ℂ := Complex.exp (Complex.log x / 2)

theorem sq_mul {x : ℂ} (h : x ≠ 0) : sq x * sq x = x := by
  unfold sq; rw [← Complex.exp_add, add_halves, Complex.exp_log h]
theorem sq_ne (x : ℂ) : sq x ≠ 0 := Complex.exp_ne_zero _
theorem sq_re {x : ℂ} (h : x ∈ Complex.slitPlane) : 0 < (sq x).re := by
  unfold sq
  rw [Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have e : (Complex.log x / 2).im = Complex.arg x / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, Complex.log_im]
  rw [e]
  have h1 := Complex.neg_pi_lt_arg x
  have h2 := (Complex.mem_slitPlane_iff_arg.1 h).1
  have h3 := lt_of_le_of_ne (Complex.arg_le_pi x) h2
  constructor <;> linarith
theorem hasDerivAt_sq {x : ℂ} (h : x ∈ Complex.slitPlane) : HasDerivAt sq (1 / (2 * sq x)) x := by
  have h0 := Complex.slitPlane_ne_zero h
  have := ((Complex.hasDerivAt_log h).div_const 2).cexp
  refine this.congr_deriv ?_
  have e : Complex.exp (Complex.log x / 2) * Complex.exp (Complex.log x / 2) = x := sq_mul h0
  rw [sq]
  have := Complex.exp_ne_zero (Complex.log x / 2)
  field_simp
  linear_combination e
theorem sq_one : sq 1 = 1 := by simp [sq]
theorem sq_uniq {x y : ℂ} (h : x ∈ Complex.slitPlane) (hy : y * y = x) (hr : 0 < y.re) : sq x = y := by
  have h1 := sq_mul (Complex.slitPlane_ne_zero h)
  have h2 : (sq x - y) * (sq x + y) = 0 := by linear_combination h1 - hy
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact sub_eq_zero.1 h3
  · have := sq_re h
    have h4 := congrArg Complex.re h3
    simp at h4
    linarith

theorem pair_const (h : Par la mu ga) {S : Set ℂ} (hS : IsOpen S) (hS' : IsPreconnected S) {c : ℂ}
    (hl : ∀ x ∈ S, ‖x‖ < 5 / 3 ∧ x ≠ 0) (hr : ∀ x ∈ S, ‖x + c‖ < 5 / 3 ∧ x + c ≠ 0)
    (s1 : ∀ x ∈ S, x + c ∈ Complex.slitPlane) (s2 : ∀ x ∈ S, -x ∈ Complex.slitPlane)
    (hP : ∀ x ∈ S, Ph la ga (x + c) = Ph la ga x) {x x0 : ℂ} (hx : x ∈ S) (hx0 : x0 ∈ S) :
    Pr (Jm la mu ga (sq (x + c))) (Jm la mu ga (sq (-x))) =
      Pr (Jm la mu ga (sq (x0 + c))) (Jm la mu ga (sq (-x0))) := by
  funext i j
  have hD : ∀ x ∈ S, HasDerivAt (fun x => Pr (Jm la mu ga (sq (x + c))) (Jm la mu ga (sq (-x))) i j)
      0 x := by
    intro x hx
    refine pair_deriv h (s1 := fun x => sq (x + c)) (s2 := fun x => sq (-x)) (hr x hx).1 (hr x hx).2
      (hl x hx).1 (hl x hx).2 (sq_mul (hr x hx).2) (sq_mul (neg_ne_zero.2 (hl x hx).2)) ?_ ?_
      (hP x hx) i j
    · exact (hasDerivAt_sq (s1 x hx)).comp_add_const x c
    · have := HasDerivAt.comp (h := fun x : ℂ => -x) (h₂ := sq) x (hasDerivAt_sq (s2 x hx))
        (hasDerivAt_neg x)
      refine this.congr_deriv ?_
      ring
  exact hS.is_const_of_deriv_eq_zero hS' (fun x hx => (hD x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hD x hx).deriv) hx hx0

/-- matrices of the pairing with the rotated argument -/
noncomputable def Hm (e : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, -e / 2; 0, 1 / 4, 0; e / 2, 0, 0]
noncomputable def HI (e : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, -(2 * e); 0, 4, 0; 2 * e, 0, 0]

theorem HI_mul {e : ℂ} (he : e * e = -1) : Hm e * HI e = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Hm, HI, Matrix.mul_apply, Fin.sum_univ_three] <;>
    linear_combination (-1 : ℂ) * he

theorem pair_H (h : Par la mu ga) {e y : ℂ} (he : e * e = -1) (hy : ‖y * y‖ < 5 / 3) (h0 : y ≠ 0) :
    Pr (Jm la mu ga y) (Jm la mu ga (e * y)) = Hm e := by
  have key : ∀ i j : Fin 3, Pr (Jm la mu ga y) (Jm la mu ga (e * y)) i j =
      y ^ ((i : ℕ) + 1) * (e * y) ^ ((j : ℕ) + 1) / (y * y) ^ 2 *
        ev (Hs ((i : ℕ) + 1) ((j : ℕ) + 1) la mu ga) (y * y) := by
    intro i j
    have e2 : e * y * (e * y) = -1 * (y * y) := by linear_combination (y * y) * he
    have g0 := gJs h i 0
    have g1 := gJs h i 1
    have g2 := gJs h i 2
    have gr : ∀ {A : PowerSeries ℂ}, Good A → Good (rs (-1) A) := fun {A} hA r hr0 hr => by
      have := hA r hr0 hr
      refine this.congr fun n => ?_
      simp [rs]
    have f0 := gr (gJs h j 0)
    have f1 := gr (gJs h j 1)
    have f2 := gr (gJs h j 2)
    have eH : Hs ((i : ℕ) + 1) ((j : ℕ) + 1) la mu ga =
        Js la mu ga i 2 * rs (-1) (Js la mu ga j 0) - Js la mu ga i 1 * rs (-1) (Js la mu ga j 1) +
          Js la mu ga i 0 * rs (-1) (Js la mu ga j 2) := rfl
    rw [eH, ev_add ((g2.mul f0).sub (g1.mul f1)) (g0.mul f2) hy, ev_sub (g2.mul f0) (g1.mul f1) hy,
      ev_mul g2 f0 hy, ev_mul g1 f1 hy, ev_mul g0 f2 hy, ev_rs, ev_rs, ev_rs]
    simp only [Pr, Jm, e2, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, div_one, pow_one]
    field_simp
    ring
  have e4 : ∀ a b : Fin 3, (a : ℕ) + b = 2 → y ^ ((a : ℕ) + 1) * (e * y) ^ ((b : ℕ) + 1) / (y * y) ^ 2
      = e ^ ((b : ℕ) + 1) := by
    intro a b hab
    have : y ^ ((a : ℕ) + 1) * y ^ ((b : ℕ) + 1) = (y * y) ^ 2 := by
      rw [← pow_add, show (a : ℕ) + 1 + (b + 1) = 4 by omega]; ring
    rw [mul_pow, div_eq_iff (pow_ne_zero _ (mul_ne_zero h0 h0)), ← this]; ring
  have z : ∀ i j : Fin 3, (i : ℕ) + j ≠ 2 → Pr (Jm la mu ga y) (Jm la mu ga (e * y)) i j = 0 := by
    intro i j hij
    rw [key, Hs_zero _ _ (i_ok i) (i_ok j) (by omega)]
    simp [ev]
  have c : ∀ i j : Fin 3, (i : ℕ) + j = 2 → Pr (Jm la mu ga y) (Jm la mu ga (e * y)) i j =
      e ^ ((j : ℕ) + 1) * (if (i : ℕ) + 1 = 2 then -1 / 4 else 1 / 2 : ℂ) := by
    intro i j hij
    rw [key, Hs_const _ _ (i_ok i) (i_ok j) (by omega), ev_C, e4 i j hij]
  ext i j
  fin_cases i <;> fin_cases j
  · exact z 0 0 (by decide)
  · exact z 0 1 (by decide)
  · refine (c 0 2 (by decide)).trans ?_
    simp [Hm]; linear_combination (e / 2) * he
  · exact z 1 0 (by decide)
  · refine (c 1 1 (by decide)).trans ?_
    simp [Hm]; linear_combination (-1 / 4 : ℂ) * he
  · exact z 1 2 (by decide)
  · refine (c 2 0 (by decide)).trans ?_
    simp [Hm]; ring
  · exact z 2 1 (by decide)
  · exact z 2 2 (by decide)

theorem Pr_eq (A B : Matrix (Fin 3) (Fin 3) ℂ) : Pr A B = A * (!![0, 0, 1; 0, 1, 0; 1, 0, 0] * Bᵀ) := by
  ext i j
  simp [Pr, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul, dotProduct]

theorem trans_mat {A B D G : Matrix (Fin 3) (Fin 3) ℂ} {e : ℂ} (he : e * e = -1) (h1 : Pr A D = G)
    (h2 : Pr B D = Hm e) : A = G * HI e * B ∧ IsUnit B.det := by
  rw [Pr_eq] at h1 h2
  set E := !![0, 0, 1; 0, 1, 0; 1, 0, 0] * Dᵀ
  have h3 : B * (E * HI e) = 1 := by rw [← mul_assoc, h2, HI_mul he]
  have h4 : (E * HI e) * B = 1 := mul_eq_one_comm.1 h3
  constructor
  · calc A = A * ((E * HI e) * B) := by rw [h4, mul_one]
      _ = _ := by rw [← h1]; simp only [mul_assoc]
  · exact (Matrix.isUnit_iff_isUnit_det B).1 ⟨⟨B, E * HI e, h3, h4⟩, rfl⟩

end OX
end M_L2

section M_A1
open PowerSeries Set Matrix
namespace OX
variable {la mu ga be de : ℝ}

theorem row2 {t12 t13 t22 t23 t31 : ℝ} (h23 : t23 ≠ 0) (h31 : t31 ≠ 0)
    {q00 q01 q02 q10 q11 q12 q20 q21 q22 : ℝ} (h10 : q10 = 0) (h12 : q12 = 0)
    (c10 : q12 * t31 = t22 * q10 + t23 * q20) (c11 : q10 * t12 + q11 * t22 = t22 * q11 + t23 * q21)
    (c12 : q10 * t13 + q11 * t23 = t22 * q12 + t23 * q22) (c20 : q22 * t31 = t31 * q00)
    (c21 : q20 * t12 + q21 * t22 = t31 * q01) (c22 : q20 * t13 + q21 * t23 = t31 * q02) :
    q00 = q11 ∧ q01 = 0 ∧ q02 = 0 ∧ q20 = 0 ∧ q21 = 0 ∧ q22 = q11 := by
  subst h10 h12
  have a1 : q20 = 0 := by
    have : t23 * q20 = 0 := by linear_combination -c10
    exact (mul_eq_zero.1 this).resolve_left h23
  have a2 : q21 = 0 := by
    have : t23 * q21 = 0 := by linear_combination -c11
    exact (mul_eq_zero.1 this).resolve_left h23
  subst a1 a2
  have a3 : q22 = q11 := by
    have : t23 * (q22 - q11) = 0 := by linear_combination -c12
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h23)
  have a4 : q00 = q22 := by
    have : t31 * (q00 - q22) = 0 := by linear_combination -c20
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h31)
  have a5 : q01 = 0 := by
    have : t31 * q01 = 0 := by linear_combination -c21
    exact (mul_eq_zero.1 this).resolve_left h31
  have a6 : q02 = 0 := by
    have : t31 * q02 = 0 := by linear_combination -c22
    exact (mul_eq_zero.1 this).resolve_left h31
  exact ⟨a4.trans a3, a5, a6, rfl, rfl, a3⟩

theorem alg {t12 t13 t22 t23 t31 : ℝ} (h23 : t23 ≠ 0) (h31 : t31 ≠ 0)
    (V : Matrix (Fin 3) (Fin 3) ℂ)
    (hc : V * (!![0, t12, t13; 0, t22, t23; t31, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal =
      (!![0, t12, t13; 0, t22, t23; t31, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal * V)
    (h1 : V * V.map (starRingEnd ℂ) = 1) (hd : V.det = 1) (h5 : (V 1 0).im = 0)
    (h6 : (V 1 2).im = 0) : ∃ (k : ℂ) (Q : Matrix (Fin 3) (Fin 3) ℝ), V = k • Q.map Complex.ofReal := by
  have cc := fun i j => congrFun (congrFun hc i) j
  have c10 := cc 1 0
  have c11 := cc 1 1
  have c12 := cc 1 2
  have c20 := cc 2 0
  have c21 := cc 2 1
  have c22 := cc 2 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_fin_one,
    Matrix.empty_val', Matrix.head_fin_const, Matrix.cons_val,
    Complex.ofReal_zero, mul_zero, zero_mul, zero_add, add_zero] at c10 c11 c12 c20 c21 c22
  have im := fun {a b : ℂ} (h : a = b) => congrArg Complex.im h
  have re := fun {a b : ℂ} (h : a = b) => congrArg Complex.re h
  have i10 := im c10
  have i11 := im c11
  have i12 := im c12
  have i20 := im c20
  have i21 := im c21
  have i22 := im c22
  have r10 := re c10
  have r11 := re c11
  have r12 := re c12
  have r20 := re c20
  have r21 := re c21
  have r22 := re c22
  simp only [Complex.add_im, Complex.add_re, Complex.re_mul_ofReal, Complex.im_mul_ofReal, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul] at i10 i11 i12 i20 i21 i22 r10 r11 r12 r20 r21 r22
  obtain ⟨q00, q01, q02, q20, q21, q22⟩ := row2 h23 h31 h5 h6 i10 i11 i12 i20 i21 i22
  by_cases hs : (V 1 0).re = 0 ∧ (V 1 2).re = 0
  · obtain ⟨p00, p01, p02, p20, p21, p22⟩ := row2 h23 h31 hs.1 hs.2 r10 r11 r12 r20 r21 r22
    refine ⟨V 1 1, 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff, *]
  · have hh := fun i j => congrArg Complex.re (congrFun (congrFun h1 i) j)
    have e10 := hh 1 0
    have e11 := hh 1 1
    have e12 := hh 1 2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.map_apply, Complex.add_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, h5, h6, q01, q02, q00, q20, q21, q22] at e10 e11 e12
    simp only [ne_eq, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne, Matrix.one_apply_eq,
      Complex.zero_re, Complex.one_re, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide] at e10 e11 e12
    have hd' := congrArg Complex.im hd
    rw [Matrix.det_fin_three] at hd'
    simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.sub_im, Complex.sub_re,
      Complex.mul_im, Complex.one_im, h5, h6, q01, q02, q00, q20, q21, q22] at hd'
    set s00 := (V 0 0).re
    set s01 := (V 0 1).re
    set s02 := (V 0 2).re
    set s10 := (V 1 0).re
    set s11 := (V 1 1).re
    set s12 := (V 1 2).re
    set s20 := (V 2 0).re
    set s21 := (V 2 1).re
    set s22 := (V 2 2).re
    set q := (V 1 1).im
    set E := s00 * s11 - s01 * s10 + s00 * s22 - s02 * s20 + s11 * s22 - s12 * s21 with hE
    have k1 : (1 - q ^ 2 + E) * s10 = 0 := by
      rw [hE]
      linear_combination (s00 + s11 + s22) * e10 - s00 * e10 - s10 * e11 - s20 * e12
    have k2 : (1 - q ^ 2 + E) * s12 = 0 := by
      rw [hE]
      linear_combination (s00 + s11 + s22) * e12 - s02 * e10 - s12 * e11 - s22 * e12
    have k3 : 1 - q ^ 2 + E = 0 := by
      by_contra h0
      exact hs ⟨(mul_eq_zero.1 k1).resolve_left h0, (mul_eq_zero.1 k2).resolve_left h0⟩
    have k4 : q = 0 := by
      have : q * (E - q ^ 2) = 0 := by rw [hE]; linear_combination hd'
      have h2 : E - q ^ 2 = -1 := by linear_combination k3
      rw [h2] at this
      linarith
    refine ⟨1, V.map Complex.re, ?_⟩
    rw [k4] at q00 q22
    have k5 : (V 1 1).im = 0 := k4
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff, *]

end OX
end M_A1

section M_L3
open PowerSeries Set Matrix
namespace OX
variable {la mu ga be de : ℝ}

/-! determinant of the jets -/
theorem det_th (h : Par la mu ga) :
    let A := Matrix.of (Js la mu ga)
    A.det = C (1 / 4 : ℂ) := by
  intro A
  have p1 : ∀ i, th (Js la mu ga i 0) = Js la mu ga i 1 - C ((((i : ℕ) + 1 : ℕ) : ℂ) / 2) * Js la mu ga i 0 := by
    intro i; simp only [Js, Matrix.cons_val_zero, Matrix.cons_val_one, Qq]; ring
  have q1 : ∀ i, th (Js la mu ga i 1) = Js la mu ga i 2 - C ((((i : ℕ) + 1 : ℕ) : ℂ) / 2 - 1) * Js la mu ga i 1
      - C (1 / 2 : ℂ) * (PsS la ga * Js la mu ga i 0) := by
    intro i
    simp only [Js, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Ss]; ring
  have s1 : ∀ i, th (Js la mu ga i 2) = -(C (mu : ℂ) * (X ^ 3 * Js la mu ga i 0)) -
      C (1 / 2 : ℂ) * (PsS la ga * Js la mu ga i 1) - C ((((i : ℕ) + 1 : ℕ) : ℂ) / 2 - 2) * Js la mu ga i 2 := by
    intro i
    simp only [Js, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    exact eq_sub_of_add_eq (Ss_eq _ (i_ok i))
  have hD : th A.det = 0 := by
    rw [Matrix.det_fin_three]
    simp only [A, Matrix.of_apply, th_add, th_sub, th_mul, p1, q1, s1]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, map_sub, add_div, map_add,
      zero_add]
    have c1 : (C (1 : ℂ) : PowerSeries ℂ) = 1 := map_one _
    have c2 : (C (2 : ℂ) : PowerSeries ℂ) = 2 := map_ofNat C 2
    have c3 : (C (2 / 2 : ℂ) : PowerSeries ℂ) = 1 := by rw [div_self two_ne_zero, map_one]
    have c4 : (C (1 / 2 : ℂ) : PowerSeries ℂ) * 2 = 1 := by
      rw [← c2, ← map_mul]; norm_num
    rw [c1, c2, c3]
    set H := (C (1 / 2 : ℂ) : PowerSeries ℂ)
    linear_combination (-2 : PowerSeries ℂ) * (Js la mu ga 0 0 * Js la mu ga 1 1 * Js la mu ga 2 2 -
      Js la mu ga 0 0 * Js la mu ga 1 2 * Js la mu ga 2 1 - Js la mu ga 0 1 * Js la mu ga 1 0 * Js la mu ga 2 2
      + Js la mu ga 0 1 * Js la mu ga 1 2 * Js la mu ga 2 0 + Js la mu ga 0 2 * Js la mu ga 1 0 * Js la mu ga 2 1
      - Js la mu ga 0 2 * Js la mu ga 1 1 * Js la mu ga 2 0) * c4
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have p0 : ∀ j, constantCoeff (Pp j la mu ga) = 1 := fun j => by
      rw [← coeff_zero_eq_constantCoeff_apply]; simp [Pp, Bc_zero]
    have z0 : constantCoeff (PsS la ga) = 3 / 4 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; simp [PsS, psc_zero]
    have t0 : ∀ A, constantCoeff (th A) = 0 := fun A => by
      rw [← coeff_zero_eq_constantCoeff_apply]; simp
    rw [Matrix.det_fin_three]
    simp [A, Js, Ss, Qq, p0, z0, t0]
    norm_num
  · have h := congrArg (coeff n) hD
    rw [coeff_th, map_zero] at h
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [(mul_eq_zero.1 h).resolve_left hn', coeff_C, if_neg hn.ne']

theorem Jm_det (h : Par la mu ga) {y : ℂ} (hy : ‖y * y‖ < 5 / 3) (h0 : y ≠ 0) :
    (Jm la mu ga y).det = 1 / 4 := by
  have h1 := congrArg (fun A => ev A (y * y)) (det_th h)
  simp only [Matrix.det_fin_three, Matrix.of_apply] at h1
  have g := gJs h
  have m3 : ∀ a b c d e f, ev (Js la mu ga a b * Js la mu ga c d * Js la mu ga e f) (y * y) =
      ev (Js la mu ga a b) (y * y) * ev (Js la mu ga c d) (y * y) * ev (Js la mu ga e f) (y * y) := by
    intro a b c d e f
    rw [ev_mul ((g _ _).mul (g _ _)) (g _ _) hy, ev_mul (g _ _) (g _ _) hy]
  have gm : ∀ a b c d e f, Good (Js la mu ga a b * Js la mu ga c d * Js la mu ga e f) :=
    fun a b c d e f => ((g _ _).mul (g _ _)).mul (g _ _)
  rw [ev_sub ((((gm _ _ _ _ _ _).sub (gm _ _ _ _ _ _)).sub (gm _ _ _ _ _ _)).add (gm _ _ _ _ _ _) |>.add (gm _ _ _ _ _ _)) (gm _ _ _ _ _ _) hy,
    ev_add (((gm _ _ _ _ _ _).sub (gm _ _ _ _ _ _)).sub (gm _ _ _ _ _ _) |>.add (gm _ _ _ _ _ _)) (gm _ _ _ _ _ _) hy,
    ev_add (((gm _ _ _ _ _ _).sub (gm _ _ _ _ _ _)).sub (gm _ _ _ _ _ _)) (gm _ _ _ _ _ _) hy,
    ev_sub ((gm _ _ _ _ _ _).sub (gm _ _ _ _ _ _)) (gm _ _ _ _ _ _) hy,
    ev_sub (gm _ _ _ _ _ _) (gm _ _ _ _ _ _) hy, ev_C] at h1
  simp only [m3] at h1
  rw [Matrix.det_fin_three, ← h1]
  simp only [Jm, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, div_one, pow_one, zero_add]
  field_simp
  ring

/-! the frame -/
noncomputable def Km (be de : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, (be : ℂ); 0, 1, 0; Complex.I, 0, Complex.I * de]
noncomputable def JF (la mu ga be de : ℝ) (y : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := Km be de * Jm la mu ga y

theorem Km_det : (Km be de).det = Complex.I * (de - be) := by
  rw [Matrix.det_fin_three]; simp [Km]; ring

theorem JF_det (h : Par la mu ga) {y : ℂ} (hy : ‖y * y‖ < 5 / 3) (h0 : y ≠ 0) :
    (JF la mu ga be de y).det = Complex.I * (de - be) / 4 := by
  rw [JF, Matrix.det_mul, Km_det, Jm_det h hy h0]; ring

theorem cJs (i k : Fin 3) (n : ℕ) :
    (starRingEnd ℂ) (coeff n (Js la mu ga i k)) = coeff n (Js la mu ga i k) := by
  fin_cases k
  · exact cPp _ _
  · exact cQq _ _
  · exact cSs _ _

theorem Jm_conj (y : ℂ) : Jm la mu ga ((starRingEnd ℂ) y) = (Jm la mu ga y).map (starRingEnd ℂ) := by
  ext i k
  simp only [Jm, Matrix.map_apply, map_div₀, map_mul, map_pow]
  rw [← map_mul, ev_conj (cJs i k)]

theorem Jm_neg (y : ℂ) (i k : Fin 3) : Jm la mu ga (-y) i k = (-1) ^ ((i : ℕ) + 1) * Jm la mu ga y i k := by
  simp only [Jm, neg_mul_neg]
  rw [neg_pow]; ring

def R0 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, -1]
def N0 : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, 1, 0; 0, 0, -1]
noncomputable abbrev cM (Q : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℂ := Q.map Complex.ofReal

theorem cM_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) : cM (A * B) = cM A * cM B :=
  Matrix.map_mul (f := Complex.ofRealHom)
theorem cM_conj (A : Matrix (Fin 3) (Fin 3) ℝ) : (cM A).map (starRingEnd ℂ) = cM A := by
  ext i j; simp
theorem cM_det (A : Matrix (Fin 3) (Fin 3) ℝ) : (cM A).det = (A.det : ℂ) :=
  (RingHom.map_det Complex.ofRealHom A).symm

theorem Km_conj : (Km be de).map (starRingEnd ℂ) = cM R0 * Km be de := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Km, R0, Matrix.mul_apply, Fin.sum_univ_three]

theorem JF_conj (y : ℂ) : (JF la mu ga be de y).map (starRingEnd ℂ) =
    cM R0 * JF la mu ga be de ((starRingEnd ℂ) y) := by
  rw [JF, JF, Matrix.map_mul, Km_conj, Jm_conj, mul_assoc]

theorem JF_neg (y : ℂ) : JF la mu ga be de (-y) = cM N0 * JF la mu ga be de y := by
  ext i j
  fin_cases i <;> simp [JF, Km, N0, Matrix.mul_apply, Fin.sum_univ_three, Jm_neg, Matrix.vecMul, dotProduct] <;> ring

end OX
end M_L3

section M_L4
open PowerSeries Set Matrix
namespace OX
variable {la mu ga be de : ℝ}

theorem Prm.be_de (h : Prm la mu ga be de) : 0 < be - de := by
  have h1 := abs_le.1 h.hbe
  have h2 := abs_le.1 h.hde
  simp only [beB, deB] at h1 h2
  push_cast at h1 h2
  linarith [h1.1, h2.2]

theorem gg_symm (i j : ℕ) (x : ℂ) : gg i j la mu ga x = gg j i la mu ga x := by
  unfold gg; ring

theorem gr_gg (i j : ℕ) : gg i j la mu ga 1 = (gr i j la mu ga : ℂ) := by
  have e : (gg i j la mu ga 1).im = 0 := by
    unfold gg
    simp only [Complex.add_im, Complex.mul_im, im_one (cPp _), im_one (cQq _), im_one (cSs _)]
    ring
  apply Complex.ext
  · rfl
  · rw [e, Complex.ofReal_im]

theorem Prm.c1 (h : Prm la mu ga be de) : gr 1 2 la mu ga + de * gr 2 3 la mu ga = 0 := by
  have := h.hg23.ne'
  rw [h.ede]; field_simp; ring

theorem Prm.c2 (h : Prm la mu ga be de) :
    gr 1 1 la mu ga + (be + de) * gr 1 3 la mu ga + be * de * gr 3 3 la mu ga = 0 := by
  have h1 := h.c1
  have h2 := h.hdn.ne'
  have h3 : be * dn la mu ga = - nu la mu ga := by rw [h.ebe]; field_simp
  unfold dn nu at h3
  have h4 : gr 2 3 la mu ga * (gr 1 1 la mu ga + (be + de) * gr 1 3 la mu ga +
      be * de * gr 3 3 la mu ga) = 0 := by
    linear_combination h3 + (be * gr 3 3 la mu ga + gr 1 3 la mu ga) * h1
  exact (mul_eq_zero.1 h4).resolve_left h.hg23.ne'

theorem isOpen_ST : IsOpen {x | ST x} := by
  have h1 : Continuous fun x : ℂ => |x.re + 1| := (Complex.continuous_re.add continuous_const).abs
  have h2 : Continuous fun x : ℂ => |x.im| := Complex.continuous_im.abs
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)
theorem isOpen_SU : IsOpen {x | SU x} := by
  have h1 : Continuous fun x : ℂ => |x.im + 1| := (Complex.continuous_im.add continuous_const).abs
  have h2 : Continuous fun x : ℂ => |x.re| := Complex.continuous_re.abs
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)

theorem conv_abs {a b c x y : ℝ} (h1 : |x + c| < b) (h2 : |y + c| < b) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) (ha : a = s * x + t * y) : |a + c| < b := by
  subst ha
  rw [abs_lt] at *
  have hs' : s = 1 - t := by linarith
  subst hs'
  rcases hs.eq_or_lt with h0 | h0
  · have : t = 1 := by linarith
    subst this; constructor <;> linarith
  · constructor <;> nlinarith

theorem pre_ST : IsPreconnected {x | ST x} := by
  apply Convex.isPreconnected
  intro x hx y hy s t hs ht hst
  constructor
  · exact conv_abs hx.1 hy.1 hs ht hst (by simp)
  · have := conv_abs (c := 0) (by simpa using hx.2) (by simpa using hy.2) hs ht hst
      (a := (s • x + t • y).im) (by simp)
    simpa using this
theorem pre_SU : IsPreconnected {x | SU x} := by
  apply Convex.isPreconnected
  intro x hx y hy s t hs ht hst
  constructor
  · exact conv_abs hx.1 hy.1 hs ht hst (by simp)
  · have := conv_abs (c := 0) (by simpa using hx.2) (by simpa using hy.2) hs ht hst
      (a := (s • x + t • y).re) (by simp)
    simpa using this

theorem ST.sl {x : ℂ} (h : ST x) : x + 2 ∈ Complex.slitPlane ∧ -x ∈ Complex.slitPlane := by
  have := abs_lt.1 h.1
  constructor <;> refine Or.inl ?_
  · simp; linarith
  · simp; linarith
theorem SU.sl {x : ℂ} (h : SU x) : x + 2 * Complex.I ∈ Complex.slitPlane ∧ -x ∈ Complex.slitPlane ∧
    x ∈ Complex.slitPlane := by
  have := abs_lt.1 h.1
  refine ⟨Or.inr ?_, Or.inr ?_, Or.inr ?_⟩
  · simp; intro h; linarith
  · simp; intro h; linarith
  · intro h; linarith

noncomputable def TM (la mu ga be de : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 4 * (gr 1 2 la mu ga + be * gr 2 3 la mu ga), -2 * (gr 1 3 la mu ga + be * gr 3 3 la mu ga);
    0, 4 * gr 2 2 la mu ga, -2 * gr 2 3 la mu ga; 2 * (gr 1 3 la mu ga + de * gr 3 3 la mu ga), 0, 0]

theorem Pr_one (i j : Fin 3) : Pr (Jm la mu ga 1) (Jm la mu ga 1) i j =
    (gr ((i : ℕ) + 1) ((j : ℕ) + 1) la mu ga : ℂ) := by
  rw [← gr_gg]
  simp only [Pr, Jm, one_pow, mul_one, one_mul, div_one, gg]
  rfl

theorem T_alg (h : Prm la mu ga be de) : Km be de * (Pr (Jm la mu ga 1) (Jm la mu ga 1) * HI (-Complex.I)) =
    cM (TM la mu ga be de) * Km be de := by
  have h1 := congrArg (fun t : ℝ => (t : ℂ)) h.c1
  have h2 := congrArg (fun t : ℝ => (t : ℂ)) h.c2
  push_cast at h1 h2
  have s21 : gr 2 1 la mu ga = gr 1 2 la mu ga := by unfold gr; rw [gg_symm]
  have s31 : gr 3 1 la mu ga = gr 1 3 la mu ga := by unfold gr; rw [gg_symm]
  have s32 : gr 3 2 la mu ga = gr 2 3 la mu ga := by unfold gr; rw [gg_symm]
  have I2 := Complex.I_mul_I
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Km, HI, TM, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul, dotProduct, Pr_one, s21, s31, s32]
  · ring
  · ring
  · linear_combination (2 * Complex.I) * h2
  · ring
  · ring
  · linear_combination (2 * Complex.I) * h1
  · linear_combination (-2 * (gr 1 3 la mu ga : ℂ) - 2 * de * gr 3 3 la mu ga) * I2
  · linear_combination (4 * Complex.I) * h1
  · linear_combination (2 * (gr 1 1 la mu ga : ℂ) + 2 * de * gr 1 3 la mu ga) * I2 - 2 * h2

theorem ST.m1 : ST (-1) := by constructor <;> norm_num
theorem SU.mI : SU (-Complex.I) := by constructor <;> norm_num

theorem sq_neg_mul {x : ℂ} (h : x ≠ 0) : (Complex.I * sq (-x)) * (Complex.I * sq (-x)) = x := by
  have := sq_mul (neg_ne_zero.2 h)
  linear_combination (sq (-x) * sq (-x)) * Complex.I_mul_I - this

theorem glT0 (h : Prm la mu ga be de) {x : ℂ} (hx : ST x) :
    JF la mu ga be de (sq (x + 2)) = cM (TM la mu ga be de) * JF la mu ga be de (Complex.I * sq (-x)) := by
  have h1 := pair_const h.par isOpen_ST pre_ST (c := 2) (fun x hx => hx.l) (fun x hx => hx.r)
    (fun x hx => hx.sl.1) (fun x hx => hx.sl.2) (fun x hx => Ph_T h.par.hga h.w hx) hx ST.m1
  rw [show (-1 : ℂ) + 2 = 1 by norm_num, neg_neg, sq_one] at h1
  have e : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg, Complex.I_mul_I]
  have hq := sq_neg_mul hx.l.2
  have h2 := pair_H h.par (y := Complex.I * sq (-x)) e (by rw [hq]; exact hx.l.1)
    (mul_ne_zero Complex.I_ne_zero (sq_ne _))
  rw [show -Complex.I * (Complex.I * sq (-x)) = sq (-x) by
    linear_combination (-sq (-x)) * Complex.I_mul_I] at h2
  rw [JF, (trans_mat e h1 h2).1, ← mul_assoc, T_alg h, JF, mul_assoc]

theorem T_det (h : Prm la mu ga be de) : (TM la mu ga be de).det = 1 := by
  have h1 := congrArg Matrix.det (glT0 h ST.m1)
  have a := ST.m1.l
  have b := ST.m1.r
  rw [Matrix.det_mul, JF_det h.par (by rw [sq_mul b.2]; exact b.1) (sq_ne _),
    JF_det h.par (by rw [sq_neg_mul a.2]; exact a.1) (mul_ne_zero Complex.I_ne_zero (sq_ne _)), cM_det] at h1
  have h2 : (de : ℂ) - be ≠ 0 := by
    have := h.be_de
    exact_mod_cast (by linarith : de - be < 0).ne
  have h3 : Complex.I * ((de : ℂ) - be) / 4 ≠ 0 :=
    div_ne_zero (mul_ne_zero Complex.I_ne_zero h2) (by norm_num)
  have h4 := mul_right_cancel₀ h3 ((one_mul _).trans h1)
  exact_mod_cast h4.symm

/-! the second gluing matrix -/
noncomputable def om : ℂ := sq Complex.I
theorem I_sl : Complex.I ∈ Complex.slitPlane := Or.inr (by simp)
theorem om_mul : om * om = Complex.I := sq_mul Complex.I_ne_zero
theorem om_ne : om ≠ 0 := sq_ne _
theorem om3 : 2 * √2 * om ^ 3 = 2 * (-1 + Complex.I) := by
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h20 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have h : om = (1 + Complex.I) * (((√2 : ℝ) : ℂ) / 2) := by
    refine sq_uniq I_sl ?_ ?_
    · linear_combination (1 + Complex.I) ^ 2 / 4 * h2 + (1 / 2 : ℂ) * Complex.I_mul_I
    · have : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
      rw [show ((√2 : ℝ) : ℂ) / 2 = ((√2 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_mul_ofReal]
      simp
  rw [h]
  linear_combination ((1 + Complex.I) ^ 3 / 4 * (((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) + 2)) * h2 +
    (3 + Complex.I) * Complex.I_mul_I

/-- the unit factor -/
noncomputable def tta : ℂ := 1 / 2 + (√3 / 2 : ℝ) * Complex.I
theorem s33 : ((√3 : ℝ) : ℂ) * ((√3 : ℝ) : ℂ) = 3 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
theorem tta_chi : tta * chi = 2 * √2 * om ^ 3 := by
  rw [om3, tta, chi]
  push_cast
  linear_combination (-1 / 2 + Complex.I / 2 : ℂ) * s33 + ((((√3 : ℝ) : ℂ) * ((√3 : ℝ) : ℂ) + ((√3 : ℝ) : ℂ)) / 2) * Complex.I_mul_I
theorem tta_conj : tta * (starRingEnd ℂ) tta = 1 := by
  rw [tta]
  simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, map_div₀, map_one, Complex.conj_ofNat]
  push_cast
  linear_combination (1 / 4 : ℂ) * s33 - (((√3 : ℝ) : ℂ) * ((√3 : ℝ) : ℂ)) / 4 * Complex.I_mul_I
theorem tta_ne : tta ≠ 0 := left_ne_zero_of_mul (tta_conj.symm ▸ one_ne_zero)
theorem tta3 : tta ^ 3 = -1 := by
  rw [tta]
  push_cast
  linear_combination (-(((√3 : ℝ) : ℂ) * Complex.I) / 8 - 3 / 8) * s33 +
    (3 / 8 * ((√3 : ℝ) : ℂ) ^ 2 + ((√3 : ℝ) : ℂ) ^ 3 * Complex.I / 8) * Complex.I_mul_I

end OX
end M_L4

section M_L5
open PowerSeries Set Matrix
namespace OX
variable {la mu ga be de : ℝ}

noncomputable def GP (la mu ga : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := Pr (Jm la mu ga om) (Jm la mu ga om)
theorem GP_eq (i j : Fin 3) : GP la mu ga i j =
    -(om ^ ((i : ℕ) + j + 2) * gg ((i : ℕ) + 1) ((j : ℕ) + 1) la mu ga Complex.I) := by
  simp only [GP, Pr, Jm, om_mul, gg, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, div_one, pow_one]
  have I0 := Complex.I_ne_zero
  have I2 := Complex.I_mul_I
  have e1 : ∀ a b c d : ℂ, a * b / Complex.I * (c * d / Complex.I) = -(a * c * (b * d)) := by
    intro a b c d
    rw [div_mul_div_comm, I2]; ring
  have e2 : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [e1, e2]
  have p : om ^ ((i : ℕ) + j + 2) = om ^ ((i : ℕ) + 1) * om ^ ((j : ℕ) + 1) := by
    rw [← pow_add]; congr 1; ring
  rw [p]
  simp only [Js, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
  ring

noncomputable def UM (la mu ga be de : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Km be de * (GP la mu ga * HI Complex.I) * (Km be de)⁻¹
noncomputable def VM (la mu ga be de : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := UM la mu ga be de * cM R0

theorem Km_u (h : Prm la mu ga be de) : IsUnit (Km be de).det := by
  rw [Km_det]
  have h2 : (de : ℂ) - be ≠ 0 := by
    have := h.be_de
    exact_mod_cast (by linarith : de - be < 0).ne
  exact (mul_ne_zero Complex.I_ne_zero h2).isUnit

theorem sq_neg_I {x : ℂ} (hx : SU x) : -Complex.I * sq (-x) = sq x := by
  symm
  have h0 := hx.l.2
  have hs := hx.sl.2.1
  refine sq_uniq hx.sl.2.2 ?_ ?_
  · have := sq_mul (neg_ne_zero.2 h0)
    linear_combination (sq (-x) * sq (-x)) * Complex.I_mul_I - this
  · have h1 := sq_mul (neg_ne_zero.2 h0)
    have h2 := sq_re hs
    have h3 := congrArg Complex.im h1
    simp only [Complex.mul_im, Complex.neg_im] at h3
    have h4 := abs_lt.1 hx.1
    have h5 : 0 < (sq (-x)).im := by
      by_contra hc
      push Not at hc
      nlinarith
    simpa using h5

theorem glU0 (h : Prm la mu ga be de) {x : ℂ} (hx : SU x) :
    JF la mu ga be de (sq (x + 2 * Complex.I)) = UM la mu ga be de * JF la mu ga be de (sq x) := by
  have h1 := pair_const h.par isOpen_SU pre_SU (c := 2 * Complex.I) (fun x hx => hx.l) (fun x hx => hx.r)
    (fun x hx => hx.sl.1) (fun x hx => hx.sl.2.1) (fun x hx => Ph_U h.par.hga h.w hx) hx SU.mI
  rw [show -Complex.I + 2 * Complex.I = Complex.I by ring, neg_neg] at h1
  have hq := sq_mul hx.l.2
  have h2 := pair_H h.par (y := sq x) Complex.I_mul_I (by rw [hq]; exact hx.l.1) (sq_ne _)
  rw [← sq_neg_I hx, show Complex.I * (-Complex.I * sq (-x)) = sq (-x) by
    linear_combination (-sq (-x)) * Complex.I_mul_I, sq_neg_I hx] at h2
  rw [JF, (trans_mat Complex.I_mul_I h1 h2).1, JF, UM]
  change Km be de * (GP la mu ga * HI Complex.I * _) = _
  simp only [mul_assoc]
  rw [← mul_assoc (Km be de)⁻¹, Matrix.nonsing_inv_mul _ (Km_u h), one_mul]

theorem R0_mul : cM R0 * cM R0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R0, Matrix.mul_apply, Fin.sum_univ_three]

theorem conj_sl {x : ℂ} (h : x ∈ Complex.slitPlane) : (starRingEnd ℂ) x ∈ Complex.slitPlane := by
  rcases h with h | h
  · exact Or.inl (by simpa using h)
  · exact Or.inr (by simpa using h)

theorem sq_conj {x : ℂ} (h : x ∈ Complex.slitPlane) : sq ((starRingEnd ℂ) x) = (starRingEnd ℂ) (sq x) := by
  refine sq_uniq (conj_sl h) ?_ ?_
  · rw [← map_mul, sq_mul (Complex.slitPlane_ne_zero h)]
  · simpa using sq_re h

/-- the reflection -/
theorem glV0 (h : Prm la mu ga be de) {x : ℂ} (hx : SU x) (hf : (starRingEnd ℂ) (x + 2 * Complex.I) = x) :
    JF la mu ga be de (sq (x + 2 * Complex.I)) =
      VM la mu ga be de * (JF la mu ga be de (sq (x + 2 * Complex.I))).map (starRingEnd ℂ) := by
  rw [JF_conj, ← sq_conj hx.sl.1, hf, VM, mul_assoc, ← mul_assoc (cM R0), R0_mul, one_mul]
  exact glU0 h hx

theorem JF_u (h : Prm la mu ga be de) {x : ℂ} (hx : ‖x‖ < 5 / 3) (h0 : x ≠ 0) :
    IsUnit (JF la mu ga be de (sq x)).det := by
  rw [JF_det h.par (by rw [sq_mul h0]; exact hx) (sq_ne _)]
  have h2 : (de : ℂ) - be ≠ 0 := by
    have := h.be_de
    exact_mod_cast (by linarith : de - be < 0).ne
  exact (div_ne_zero (mul_ne_zero Complex.I_ne_zero h2) (by norm_num)).isUnit

theorem cancel_r {A B D : Matrix (Fin 3) (Fin 3) ℂ} (hD : IsUnit D.det) (h : A * D = B * D) : A = B := by
  have := congrArg (· * D⁻¹) h
  simpa only [mul_assoc, Matrix.mul_nonsing_inv _ hD, mul_one] using this

theorem conj_u {A : Matrix (Fin 3) (Fin 3) ℂ} (h : IsUnit A.det) : IsUnit (A.map (starRingEnd ℂ)).det := by
  have : (A.map (starRingEnd ℂ)).det = (starRingEnd ℂ) A.det := ((starRingEnd ℂ).map_det A).symm
  rw [this]; exact h.map _

theorem V_conj (h : Prm la mu ga be de) :
    VM la mu ga be de * (VM la mu ga be de).map (starRingEnd ℂ) = 1 := by
  have h1 := glV0 h SU.mI (by simp [map_ofNat]; ring)
  have hu := JF_u h SU.mI.r.1 SU.mI.r.2
  have h2 := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => A.map (starRingEnd ℂ)) h1
  simp only [Matrix.map_mul] at h2
  have h3 : ∀ A : Matrix (Fin 3) (Fin 3) ℂ, (A.map (starRingEnd ℂ)).map (starRingEnd ℂ) = A := by
    intro A; ext i j; simp
  rw [h3] at h2
  refine cancel_r hu ?_
  rw [mul_assoc, ← h2, ← h1, one_mul]

theorem V_det (h : Prm la mu ga be de) : (VM la mu ga be de).det = -1 := by
  have h1 := congrArg Matrix.det (glV0 h SU.mI (by simp [map_ofNat]; ring))
  have h5 : ((JF la mu ga be de (sq (-Complex.I + 2 * Complex.I))).map (starRingEnd ℂ)).det =
    (starRingEnd ℂ) (JF la mu ga be de (sq (-Complex.I + 2 * Complex.I))).det :=
      ((starRingEnd ℂ).map_det _).symm
  rw [Matrix.det_mul, h5, JF_det h.par (by rw [sq_mul SU.mI.r.2]; exact SU.mI.r.1) (sq_ne _)] at h1
  have h2 : (de : ℂ) - be ≠ 0 := by
    have := h.be_de
    exact_mod_cast (by linarith : de - be < 0).ne
  simp only [map_div₀, map_mul, Complex.conj_I, map_sub, Complex.conj_ofReal, Complex.conj_ofNat] at h1
  have h3 : Complex.I * ((de : ℂ) - be) / 4 ≠ 0 :=
    div_ne_zero (mul_ne_zero Complex.I_ne_zero h2) (by norm_num)
  refine mul_right_cancel₀ h3 ?_
  linear_combination h1

theorem sq_I_mul {x : ℂ} (hs : x ∈ Complex.slitPlane) (hi : 0 < x.im) :
    Complex.I * sq (-x) = sq x := by
  symm
  have h0 := Complex.slitPlane_ne_zero hs
  have hs' : -x ∈ Complex.slitPlane := Or.inr (by simpa using hi.ne')
  refine sq_uniq hs (sq_neg_mul h0) ?_
  have h1 := sq_mul (neg_ne_zero.2 h0)
  have h2 := sq_re hs'
  have h3 := congrArg Complex.im h1
  simp only [Complex.mul_im, Complex.neg_im] at h3
  have h5 : (sq (-x)).im < 0 := by
    by_contra hc
    push Not at hc
    nlinarith
  simpa using h5

theorem V_T (h : Prm la mu ga be de) :
    VM la mu ga be de * cM (TM la mu ga be de) = cM (TM la mu ga be de) * VM la mu ga be de := by
  set x : ℂ := -1 + Complex.I with hx
  have s1 : ST x := by constructor <;> simp [hx] <;> norm_num
  have s2 : SU (-1 - Complex.I) := by constructor <;> simp <;> norm_num
  have s3 : SU (1 - Complex.I) := by constructor <;> simp <;> norm_num
  have e1 : (-1 - Complex.I) + 2 * Complex.I = x := by rw [hx]; ring
  have e2 : (1 - Complex.I) + 2 * Complex.I = x + 2 := by rw [hx]; ring
  have a1 := glV0 h s2 (by simp [map_ofNat]; ring)
  have a2 := glV0 h s3 (by simp [map_ofNat]; ring)
  have a3 := glT0 h s1
  rw [sq_I_mul (Or.inr (by simp [hx])) (by simp [hx])] at a3
  rw [e1] at a1
  rw [e2] at a2
  have hu := conj_u (JF_u h s1.l.1 s1.l.2)
  refine cancel_r hu ?_
  rw [mul_assoc, mul_assoc, ← a1, ← a3, a2, a3, Matrix.map_mul, cM_conj]

theorem V_ent (h : Prm la mu ga be de) :
    ((be - de : ℝ) : ℂ) * VM la mu ga be de 1 0 =
      2 * Complex.I * om ^ 3 * (gg 1 2 la mu ga Complex.I + Complex.I * de * gg 2 3 la mu ga Complex.I) ∧
    ((be - de : ℝ) : ℂ) * VM la mu ga be de 1 2 =
      2 * om ^ 3 * (gg 1 2 la mu ga Complex.I + Complex.I * be * gg 2 3 la mu ga Complex.I) := by
  have hk : VM la mu ga be de * (Km be de).map (starRingEnd ℂ) = Km be de * (GP la mu ga * HI Complex.I) := by
    rw [Km_conj, VM, mul_assoc, ← mul_assoc (cM R0), R0_mul, one_mul, UM, mul_assoc,
      Matrix.nonsing_inv_mul _ (Km_u h), mul_one]
  have k0 := congrFun (congrFun hk 1) 0
  have k2 := congrFun (congrFun hk 1) 2
  simp [Km, HI, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul, dotProduct, GP_eq] at k0 k2
  rw [gg_symm 2 1] at k2
  have o5 : om ^ (1 + 2 + 2) = om ^ 3 * Complex.I := by rw [← om_mul]; ring
  rw [o5] at k0
  push_cast
  constructor
  · linear_combination (-(de : ℂ)) * k0 + k2 + 0 * Complex.I_mul_I
  · linear_combination (Complex.I * be : ℂ) * k0 - Complex.I * k2 + (((be : ℂ) - de) * VM la mu ga be de 1 2 - 2 * om ^ 3 * gg 1 2 la mu ga Complex.I - 2 * om ^ 3 * Complex.I * be * gg 2 3 la mu ga Complex.I) * Complex.I_mul_I

/-- the second gluing: real up to a factor -/
theorem glU1 (h : Prm la mu ga be de) : ∃ (k : ℂ) (Q : Matrix (Fin 3) (Fin 3) ℝ), k ≠ 0 ∧ Q.det ≠ 0 ∧
    UM la mu ga be de = k • cM Q := by
  have hchi : chi ≠ 0 := by
    intro h0
    have := tta_chi
    rw [h0, mul_zero, om3] at this
    have := congrArg Complex.im this
    simp at this
  have hs2 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have ht := tta_ne
  have hb : ((be - de : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h.be_de.ne'
  obtain ⟨v0, v2⟩ := V_ent h
  set G := gg 1 2 la mu ga Complex.I with hG
  set G' := gg 2 3 la mu ga Complex.I with hG'
  have r1 : (chi * (G + Complex.I * be * G')).im = 0 := by
    have h1 := h.e1
    unfold e1 at h1
    have h2 := h.hdn.ne'
    have h3 : be * dn la mu ga = - nu la mu ga := by rw [h.ebe]; field_simp
    have h4 : dn la mu ga * ((chi * G).im + be * (chi * G').re) = 0 := by
      linear_combination h1 + (chi * G').re * h3
    have h5 := (mul_eq_zero.1 h4).resolve_left h2
    rw [show chi * (G + Complex.I * be * G') = chi * G + (be : ℂ) * (Complex.I * (chi * G')) by ring,
      Complex.add_im, Complex.im_ofReal_mul, Complex.I_mul_im]
    exact h5
  have r2 : (chi * (G + Complex.I * de * G')).re = 0 := by
    have h1 := h.e2
    unfold e2 at h1
    have h2 := h.hg23.ne'
    have h3 := h.c1
    have h4 : gr 2 3 la mu ga * ((chi * G).re - de * (chi * G').im) = 0 := by
      linear_combination h1 - (chi * G').im * h3
    have h5 := (mul_eq_zero.1 h4).resolve_left h2
    rw [show chi * (G + Complex.I * de * G') = chi * G + (de : ℂ) * (Complex.I * (chi * G')) by ring,
      Complex.add_re, Complex.re_ofReal_mul, Complex.I_mul_re]
    linarith
  set W := (starRingEnd ℂ) tta • VM la mu ga be de with hW
  have tc := tta_conj
  have w0 : ((√2 * (be - de) : ℝ) : ℂ) * W 1 0 = Complex.I * (chi * (G + Complex.I * de * G')) := by
    rw [hW, Matrix.smul_apply, smul_eq_mul]
    have := tta_chi
    push_cast at v0 ⊢
    linear_combination (((√2 : ℝ) : ℂ) * (starRingEnd ℂ) tta) * v0 -
      (Complex.I * (G + Complex.I * de * G') * (starRingEnd ℂ) tta) * this +
      (Complex.I * chi * (G + Complex.I * de * G')) * tc
  have w2 : ((√2 * (be - de) : ℝ) : ℂ) * W 1 2 = chi * (G + Complex.I * be * G') := by
    rw [hW, Matrix.smul_apply, smul_eq_mul]
    have := tta_chi
    push_cast at v2 ⊢
    linear_combination (((√2 : ℝ) : ℂ) * (starRingEnd ℂ) tta) * v2 -
      ((G + Complex.I * be * G') * (starRingEnd ℂ) tta) * this +
      (chi * (G + Complex.I * be * G')) * tc
  have hsb : √2 * (be - de) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne' h.be_de.ne'
  have i0 : (W 1 0).im = 0 := by
    have := congrArg Complex.im w0
    rw [Complex.im_ofReal_mul, Complex.I_mul_im, r2] at this
    exact (mul_eq_zero.1 this).resolve_left hsb
  have i2 : (W 1 2).im = 0 := by
    have := congrArg Complex.im w2
    rw [Complex.im_ofReal_mul, r1] at this
    exact (mul_eq_zero.1 this).resolve_left hsb
  have t0 : TM la mu ga be de 2 0 ≠ 0 := by
    intro h0
    have h1 := T_det h
    rw [Matrix.det_fin_three] at h1
    simp only [TM, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_fin_one, Matrix.cons_val] at h0 h1
    rw [h0] at h1
    simp at h1
  have hWc : W * W.map (starRingEnd ℂ) = 1 := by
    have e : W.map (starRingEnd ℂ) = tta • (VM la mu ga be de).map (starRingEnd ℂ) := by
      ext i j; simp [hW]
    rw [e, hW, Matrix.smul_mul, Matrix.mul_smul, V_conj h, smul_smul, mul_comm, tc, one_smul]
  have hWd : W.det = 1 := by
    rw [hW, Matrix.det_smul, V_det h, Fintype.card_fin]
    have : (starRingEnd ℂ) tta ^ 3 = -1 := by rw [← map_pow, tta3]; simp
    rw [this]; norm_num
  have hWT : W * cM (TM la mu ga be de) = cM (TM la mu ga be de) * W := by
    rw [hW, Matrix.smul_mul, Matrix.mul_smul, V_T h]
  obtain ⟨k, Q, hQ⟩ := alg (t12 := TM la mu ga be de 0 1) (t13 := TM la mu ga be de 0 2)
    (t22 := TM la mu ga be de 1 1) (t23 := TM la mu ga be de 1 2) (t31 := TM la mu ga be de 2 0)
    (by simp [TM, h.hg23.ne']) t0 W hWT hWc hWd i0 i2
  have hdet : k ^ 3 * (Q.det : ℂ) = 1 := by
    rw [hQ, Matrix.det_smul, Fintype.card_fin] at hWd
    rw [← hWd]
    congr 1
    exact (cM_det Q).symm
  have hk : k ≠ 0 := by rintro rfl; simp at hdet
  have hQd : Q.det ≠ 0 := by intro h0; rw [h0] at hdet; simp at hdet
  refine ⟨tta * k, Q * R0, mul_ne_zero ht hk, ?_, ?_⟩
  · rw [Matrix.det_mul]
    refine mul_ne_zero hQd ?_
    simp [R0, Matrix.det_fin_three]
  · have e1 : VM la mu ga be de = tta • W := by rw [hW, smul_smul, tc, one_smul]
    have e2 : UM la mu ga be de = VM la mu ga be de * cM R0 := by
      rw [VM, mul_assoc, R0_mul, mul_one]
    rw [e2, e1, hQ, cM_mul, smul_smul, Matrix.smul_mul]

end OX
end M_L5

section M_L6
open PowerSeries Set Matrix Filter Topology
namespace OX
variable {la mu ga be de : ℝ}

/-- real up to a factor, determinant one -/
def RS (A : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (∃ (k : ℂ) (Q : Matrix (Fin 3) (Fin 3) ℝ), A = k • cM Q) ∧ A.det = 1

theorem RS.mul {A B : Matrix (Fin 3) (Fin 3) ℂ} (hA : RS A) (hB : RS B) : RS (A * B) := by
  obtain ⟨⟨k, Q, rfl⟩, h1⟩ := hA
  obtain ⟨⟨k', Q', rfl⟩, h2⟩ := hB
  refine ⟨⟨k * k', Q * Q', ?_⟩, by rw [Matrix.det_mul, h1, h2, one_mul]⟩
  rw [cM_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem cM_one : cM 1 = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem RS.one : RS 1 := ⟨⟨1, 1, by rw [cM_one, one_smul]⟩, Matrix.det_one⟩

theorem RS.det_eq {k : ℂ} {Q : Matrix (Fin 3) (Fin 3) ℝ} (h : (k • cM Q).det = 1) :
    k ^ 3 * (Q.det : ℂ) = 1 := by
  rw [Matrix.det_smul, Fintype.card_fin] at h
  rw [← h]; congr 1; exact (cM_det Q).symm

theorem RS.inv {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : RS A) : ∃ B, RS B ∧ B * A = 1 := by
  obtain ⟨⟨k, Q, rfl⟩, h1⟩ := hA
  have h2 := RS.det_eq h1
  have hk : k ≠ 0 := by rintro rfl; simp at h2
  have hQ : Q.det ≠ 0 := by intro h0; rw [h0] at h2; simp at h2
  have h3 : (k⁻¹ • cM Q⁻¹) * (k • cM Q) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hk, one_smul, ← cM_mul,
      Matrix.nonsing_inv_mul _ hQ.isUnit, cM_one]
  refine ⟨k⁻¹ • cM Q⁻¹, ⟨⟨_, _, rfl⟩, ?_⟩, h3⟩
  have h4 := congrArg Matrix.det h3
  rwa [Matrix.det_mul, h1, mul_one, Matrix.det_one] at h4

theorem RS_N0 : RS (cM N0) := by
  refine ⟨⟨1, N0, by rw [one_smul]⟩, ?_⟩
  rw [cM_det]; simp [N0, Matrix.det_fin_three]

theorem RS_T (h : Prm la mu ga be de) : RS (cM (TM la mu ga be de)) :=
  ⟨⟨1, _, by rw [one_smul]⟩, by rw [cM_det, T_det h]; norm_num⟩

theorem RS_U (h : Prm la mu ga be de) : RS (UM la mu ga be de) := by
  obtain ⟨k, Q, -, -, hQ⟩ := glU1 h
  refine ⟨⟨k, Q, hQ⟩, ?_⟩
  have h1 := V_det h
  rw [VM, Matrix.det_mul, cM_det] at h1
  have hR : R0.det = -1 := by simp [R0, Matrix.det_fin_three]
  rw [hR] at h1
  push_cast at h1
  linear_combination -h1

/-- germ relation of the frames -/
def Gl (la mu ga be de : ℝ) (l y1 y2 : ℂ) : Prop := ∃ A, RS A ∧ ∀ᶠ p : ℂ × ℂ in 𝓝 (y1, y2),
  p.2 * p.2 = p.1 * p.1 + l → JF la mu ga be de p.2 = A * JF la mu ga be de p.1

/-- box -/
def BX' (x : ℂ) : Prop := |x.re| < 9 / 8 ∧ |x.im| < 9 / 8

theorem sgn {g : ℂ → ℂ} {y0 : ℂ} (h0 : y0 ≠ 0) (hg : ContinuousAt g y0)
    (h : ∀ᶠ y in 𝓝 y0, g y * g y = y * y) :
    (∀ᶠ y in 𝓝 y0, g y = y) ∨ (∀ᶠ y in 𝓝 y0, g y = -y) := by
  have h1 := h.self_of_nhds
  have h2 : (g y0 - y0) * (g y0 + y0) = 0 := by linear_combination h1
  have hi : ContinuousAt (fun y : ℂ => y) y0 := continuousAt_id
  rcases mul_eq_zero.1 h2 with h3 | h3
  · left
    have h4 : g y0 + y0 ≠ 0 := by
      rw [sub_eq_zero.1 h3, ← two_mul]; exact mul_ne_zero two_ne_zero h0
    filter_upwards [h, (hg.add hi).eventually_ne h4] with y h5 h6
    have : (g y - y) * (g y + y) = 0 := by linear_combination h5
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h6)
  · right
    have h4 : g y0 - y0 ≠ 0 := by
      rw [eq_neg_of_add_eq_zero_left h3]
      intro h5
      apply h0
      linear_combination (-1 / 2 : ℂ) * h5
    filter_upwards [h, (hg.sub hi).eventually_ne h4] with y h5 h6
    have : (g y - y) * (g y + y) = 0 := by linear_combination h5
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left h6)

/-- the sign costs a matrix N0 -/
theorem sgn_JF {g : ℂ → ℂ} {y0 : ℂ} (h0 : y0 ≠ 0) (hg : ContinuousAt g y0)
    (h : ∀ᶠ y in 𝓝 y0, g y * g y = y * y) :
    ∃ A, RS A ∧ ∀ᶠ y in 𝓝 y0, JF la mu ga be de (g y) = A * JF la mu ga be de y := by
  rcases sgn h0 hg h with h1 | h1
  · exact ⟨1, RS.one, h1.mono fun y hy => by rw [hy, one_mul]⟩
  · exact ⟨cM N0, RS_N0, h1.mono fun y hy => by rw [hy, JF_neg]⟩

theorem cont_sq {x : ℂ} (h : x ∈ Complex.slitPlane) : ContinuousAt sq x := (hasDerivAt_sq h).continuousAt

theorem Gl.symm {l y1 y2 : ℂ} (h : Gl la mu ga be de l y1 y2) : Gl la mu ga be de (-l) y2 y1 := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨B, hB, hBA⟩ := hA.inv
  refine ⟨B, hB, ?_⟩
  have hs : Tendsto Prod.swap (𝓝 (y2, y1)) (𝓝 (y1, y2)) := continuous_swap.tendsto _
  filter_upwards [hs.eventually h] with p hp h1
  have := hp (by simp only [Prod.fst_swap, Prod.snd_swap]; linear_combination -h1)
  simp only [Prod.fst_swap, Prod.snd_swap] at this
  rw [this, ← mul_assoc, hBA, one_mul]

/-- local branch of the root -/
noncomputable def rt (y2 x : ℂ) : ℂ := y2 * sq (x / (y2 * y2))
theorem rt_self {y2 : ℂ} (h : y2 ≠ 0) : rt y2 (y2 * y2) = y2 := by
  rw [rt, div_self (mul_ne_zero h h), sq_one, mul_one]
theorem rt_mul {y2 x : ℂ} (h : y2 ≠ 0) (hx : x ≠ 0) : rt y2 x * rt y2 x = x := by
  have := sq_mul (div_ne_zero hx (mul_ne_zero h h))
  rw [rt]
  calc _ = y2 * y2 * (sq (x / (y2 * y2)) * sq (x / (y2 * y2))) := by ring
    _ = x := by rw [this]; field_simp
theorem rt_deriv {y2 x : ℂ} (h : y2 ≠ 0) (hx : x / (y2 * y2) ∈ Complex.slitPlane) :
    HasDerivAt (rt y2) (1 / (2 * rt y2 x)) x := by
  have h1 := HasDerivAt.comp (h := fun x => x / (y2 * y2)) (h₂ := sq) x (hasDerivAt_sq hx)
    ((hasDerivAt_id x).div_const (y2 * y2))
  refine (h1.const_mul y2).congr_deriv ?_
  have := sq_ne (x / (y2 * y2))
  simp only [rt]
  field_simp
theorem rt_cont {y2 : ℂ} (h : y2 ≠ 0) : ContinuousAt (rt y2) (y2 * y2) :=
  (rt_deriv h (by rw [div_self (mul_ne_zero h h)]; exact Complex.one_mem_slitPlane)).continuousAt

theorem Gl.trans {l m y1 y2 y3 : ℂ} (h1 : Gl la mu ga be de l y1 y2) (h2 : Gl la mu ga be de m y2 y3)
    (hy : y2 * y2 = y1 * y1 + l) (h0 : y2 ≠ 0) : Gl la mu ga be de (l + m) y1 y3 := by
  obtain ⟨A, hA, h1⟩ := h1
  obtain ⟨B, hB, h2⟩ := h2
  refine ⟨B * A, hB.mul hA, ?_⟩
  have hc : ContinuousAt (fun p : ℂ × ℂ => rt y2 (p.1 * p.1 + l)) (y1, y3) := by
    have h3 : ContinuousAt (fun p : ℂ × ℂ => p.1 * p.1 + l) (y1, y3) := by fun_prop
    exact ContinuousAt.comp_of_eq (g := rt y2) (f := fun p : ℂ × ℂ => p.1 * p.1 + l) (rt_cont h0) h3 hy.symm
  have hv : rt y2 (y1 * y1 + l) = y2 := by rw [← hy]; exact rt_self h0
  have t1 : Tendsto (fun p : ℂ × ℂ => (p.1, rt y2 (p.1 * p.1 + l))) (𝓝 (y1, y3)) (𝓝 (y1, y2)) := by
    have := continuousAt_fst.prodMk hc
    rw [ContinuousAt] at this
    simpa only [hv] using this
  have t2 : Tendsto (fun p : ℂ × ℂ => (rt y2 (p.1 * p.1 + l), p.2)) (𝓝 (y1, y3)) (𝓝 (y2, y3)) := by
    have := hc.prodMk continuousAt_snd
    rw [ContinuousAt] at this
    simpa only [hv] using this
  have hne : ∀ᶠ p : ℂ × ℂ in 𝓝 (y1, y3), p.1 * p.1 + l ≠ 0 := by
    have h3 : ContinuousAt (fun p : ℂ × ℂ => p.1 * p.1 + l) (y1, y3) := by fun_prop
    exact h3.eventually_ne (by simpa only [← hy] using mul_ne_zero h0 h0)
  filter_upwards [t1.eventually h1, t2.eventually h2, hne] with p q1 q2 q3 q4
  have e := rt_mul h0 q3
  rw [q2 (by rw [e, q4]; ring), q1 (by rw [e]), mul_assoc]

theorem Gl_zero {y1 y2 : ℂ} (h0 : y1 ≠ 0) (h : y2 * y2 = y1 * y1) : Gl la mu ga be de 0 y1 y2 := by
  have h2 : (y2 - y1) * (y2 + y1) = 0 := by linear_combination h
  have c1 : ContinuousAt (fun p : ℂ × ℂ => p.2 + p.1) (y1, y2) := by fun_prop
  have c2 : ContinuousAt (fun p : ℂ × ℂ => p.2 - p.1) (y1, y2) := by fun_prop
  rcases mul_eq_zero.1 h2 with h3 | h3
  · refine ⟨1, RS.one, ?_⟩
    have h4 : y2 + y1 ≠ 0 := by
      rw [sub_eq_zero.1 h3, ← two_mul]; exact mul_ne_zero two_ne_zero h0
    filter_upwards [c1.eventually_ne h4] with p h6 h5
    have : (p.2 - p.1) * (p.2 + p.1) = 0 := by linear_combination h5
    rw [sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h6), one_mul]
  · refine ⟨cM N0, RS_N0, ?_⟩
    have h4 : y2 - y1 ≠ 0 := by
      rw [eq_neg_of_add_eq_zero_left h3]
      intro h5
      apply h0
      linear_combination (-1 / 2 : ℂ) * h5
    filter_upwards [c2.eventually_ne h4] with p h6 h5
    have : (p.2 - p.1) * (p.2 + p.1) = 0 := by linear_combination h5
    rw [eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left h6), JF_neg]

/-- a gluing from a relation between chosen branches -/
theorem Gl_of {l y1 y2 : ℂ} {s1 s2 : ℂ → ℂ} {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : RS A)
    (h1 : y1 ≠ 0) (h2 : y2 ≠ 0) (hy : y2 * y2 = y1 * y1 + l)
    (c1 : ContinuousAt s1 (y1 * y1)) (c2 : ContinuousAt s2 (y2 * y2 - l))
    (e : ∀ᶠ x in 𝓝 (y1 * y1), s1 x * s1 x = x ∧ s2 x * s2 x = x + l ∧
      JF la mu ga be de (s2 x) = A * JF la mu ga be de (s1 x)) : Gl la mu ga be de l y1 y2 := by
  have t1 : ContinuousAt (fun y : ℂ => y * y) y1 := by fun_prop
  have t2 : ContinuousAt (fun y : ℂ => y * y - l) y2 := by fun_prop
  have hy' : y2 * y2 - l = y1 * y1 := by rw [hy]; ring
  have e2 : Tendsto (fun y : ℂ => y * y - l) (𝓝 y2) (𝓝 (y1 * y1)) := by
    have := t2.tendsto; rwa [hy'] at this
  obtain ⟨B1, hB1, f1⟩ := sgn_JF (la := la) (mu := mu) (ga := ga) (be := be) (de := de)
    (g := fun y => s1 (y * y)) h1 (ContinuousAt.comp_of_eq c1 t1 rfl)
    (by filter_upwards [t1.tendsto.eventually e] with y hy using hy.1)
  obtain ⟨B2, hB2, f2⟩ := sgn_JF (la := la) (mu := mu) (ga := ga) (be := be) (de := de)
    (g := fun y => s2 (y * y - l)) h2 (ContinuousAt.comp_of_eq c2 t2 rfl)
    (by filter_upwards [e2.eventually e] with y hy; rw [hy.2.1]; ring)
  obtain ⟨C, hC, hCB⟩ := hB2.inv
  refine ⟨C * (A * B1), hC.mul (hA.mul hB1), ?_⟩
  have p1 : Tendsto (fun p : ℂ × ℂ => p.1) (𝓝 (y1, y2)) (𝓝 y1) := continuousAt_fst
  have p2 : Tendsto (fun p : ℂ × ℂ => p.2) (𝓝 (y1, y2)) (𝓝 y2) := continuousAt_snd
  filter_upwards [p1.eventually f1, p2.eventually f2, p1.eventually (t1.tendsto.eventually e)]
    with p q1 q2 q3 q4
  rw [q4, add_sub_cancel_right] at q2
  calc JF la mu ga be de p.2 = C * (B2 * JF la mu ga be de p.2) := by rw [← mul_assoc, hCB, one_mul]
    _ = C * (A * (B1 * JF la mu ga be de p.1)) := by rw [← q2, q3.2.2, q1]
    _ = _ := by simp only [mul_assoc]

theorem Gl_T (h : Prm la mu ga be de) {y1 y2 : ℂ} (hx : ST (y1 * y1)) (hy : y2 * y2 = y1 * y1 + 2) :
    Gl la mu ga be de 2 y1 y2 := by
  have h1 : y1 ≠ 0 := left_ne_zero_of_mul hx.l.2
  have h2 : y2 ≠ 0 := by have := hx.r.2; rw [← hy] at this; exact left_ne_zero_of_mul this
  refine Gl_of (s1 := fun x => Complex.I * sq (-x)) (s2 := fun x => sq (x + 2)) (RS_T h) h1 h2 hy ?_ ?_ ?_
  · exact continuousAt_const.mul (ContinuousAt.comp_of_eq (g := sq) (f := fun x : ℂ => -x) (cont_sq hx.sl.2) continuousAt_neg rfl)
  · refine ContinuousAt.comp_of_eq (g := sq) (f := fun x : ℂ => x + 2) (cont_sq hx.sl.1) (by fun_prop) (by rw [hy]; ring)
  · filter_upwards [isOpen_ST.mem_nhds hx] with x hx
    exact ⟨sq_neg_mul hx.l.2, sq_mul hx.r.2, glT0 h hx⟩

theorem Gl_U (h : Prm la mu ga be de) {y1 y2 : ℂ} (hx : SU (y1 * y1))
    (hy : y2 * y2 = y1 * y1 + 2 * Complex.I) : Gl la mu ga be de (2 * Complex.I) y1 y2 := by
  have h1 : y1 ≠ 0 := left_ne_zero_of_mul hx.l.2
  have h2 : y2 ≠ 0 := by have := hx.r.2; rw [← hy] at this; exact left_ne_zero_of_mul this
  refine Gl_of (s1 := sq) (s2 := fun x => sq (x + 2 * Complex.I)) (RS_U h) h1 h2 hy ?_ ?_ ?_
  · exact cont_sq hx.sl.2.2
  · refine ContinuousAt.comp_of_eq (g := sq) (f := fun x : ℂ => x + 2 * Complex.I) (cont_sq hx.sl.1) (by fun_prop) (by rw [hy]; ring)
  · filter_upwards [isOpen_SU.mem_nhds hx] with x hx
    exact ⟨sq_mul hx.l.2, sq_mul hx.r.2, glU0 h hx⟩

theorem Gl_re (h : Prm la mu ga be de) {y1 y2 : ℂ} (h1 : y1 ≠ 0) (b1 : BX' (y1 * y1))
    (b2 : BX' (y2 * y2)) (m : ℤ) (hm : m = -1 ∨ m = 0 ∨ m = 1) (hy : y2 * y2 = y1 * y1 + 2 * m) :
    Gl la mu ga be de (2 * m) y1 y2 := by
  have hr := congrArg Complex.re hy
  have hi := congrArg Complex.im hy
  have a1 := abs_lt.1 b1.1
  have a2 := abs_lt.1 b2.1
  rcases hm with rfl | rfl | rfl
  · have e : y1 * y1 = y2 * y2 + 2 := by rw [hy]; push_cast; ring
    have := (Gl_T h (y1 := y2) (y2 := y1) ⟨?_, b2.2⟩ e).symm
    · push_cast; rwa [mul_neg_one]
    · rw [abs_lt]
      have := congrArg Complex.re e
      simp only [Complex.add_re, Complex.re_ofNat] at this
      constructor <;> linarith
  · simp only [Int.cast_zero, mul_zero, add_zero] at hy ⊢
    exact Gl_zero h1 hy
  · simp only [Int.cast_one, mul_one] at hy ⊢
    refine Gl_T h ⟨?_, b1.2⟩ hy
    rw [abs_lt]
    have := congrArg Complex.re hy
    simp only [Complex.add_re, Complex.re_ofNat] at this
    constructor <;> linarith

theorem Gl_im (h : Prm la mu ga be de) {y1 y2 : ℂ} (h1 : y1 ≠ 0) (b1 : BX' (y1 * y1))
    (b2 : BX' (y2 * y2)) (m : ℤ) (hm : m = -1 ∨ m = 0 ∨ m = 1)
    (hy : y2 * y2 = y1 * y1 + 2 * m * Complex.I) :
    Gl la mu ga be de (2 * m * Complex.I) y1 y2 := by
  have a1 := abs_lt.1 b1.2
  have a2 := abs_lt.1 b2.2
  rcases hm with rfl | rfl | rfl
  · have e : y1 * y1 = y2 * y2 + 2 * Complex.I := by rw [hy]; push_cast; ring
    have := (Gl_U h (y1 := y2) (y2 := y1) ⟨?_, b2.1⟩ e).symm
    · push_cast; rwa [mul_neg_one, neg_mul]
    · rw [abs_lt]
      have := congrArg Complex.im e
      simp at this
      simp only [Complex.mul_im] at *
      constructor <;> linarith
  · simp only [Int.cast_zero, mul_zero, zero_mul, add_zero] at hy ⊢
    exact Gl_zero h1 hy
  · simp only [Int.cast_one, mul_one] at hy ⊢
    refine Gl_U h ⟨?_, b1.1⟩ hy
    rw [abs_lt]
    have := congrArg Complex.im hy
    simp at this
    simp only [Complex.mul_im] at *
    constructor <;> linarith

theorem Gl_all (h : Prm la mu ga be de) {y1 y2 : ℂ} (h1 : y1 ≠ 0) (b1 : BX' (y1 * y1))
    (b2 : BX' (y2 * y2)) (m n : ℤ) (hm : m = -1 ∨ m = 0 ∨ m = 1) (hn : n = -1 ∨ n = 0 ∨ n = 1)
    (hy : y2 * y2 = y1 * y1 + (2 * m + 2 * n * Complex.I)) :
    Gl la mu ga be de (2 * m + 2 * n * Complex.I) y1 y2 := by
  set x := y1 * y1 + 2 * m with hx
  have hre : x.re = (y2 * y2).re := by rw [hy, hx]; simp
  have him : x.im = (y1 * y1).im := by rw [hx]; simp
  have bx : BX' x := ⟨by rw [hre]; exact b2.1, by rw [him]; exact b1.2⟩
  have hx0 : x ≠ 0 := by
    intro h0
    have h2 := congrArg Complex.re h0
    rcases hm with rfl | rfl | rfl
    · have := abs_lt.1 b1.1; simp [hx] at h2 this; linarith
    · simp [hx] at h0; exact h1 h0
    · have := abs_lt.1 b1.1; simp [hx] at h2 this; linarith
  have hs := sq_mul hx0
  have g1 := Gl_re h (y2 := sq x) h1 b1 (by rw [hs]; exact bx) m hm hs
  have g2 := Gl_im h (y1 := sq x) (y2 := y2) (sq_ne _) (by rw [hs]; exact bx) b2 n hn
    (by rw [hs, hy, hx]; ring)
  exact g1.trans g2 hs (sq_ne _)

end OX
end M_L6

section M_G1
namespace OX
open Complex


/-- real cross product of a vector and its conjugate -/
noncomputable def sv (g : Fin 3 → ℂ) : Fin 3 → ℝ :=
  ![(g 1 * (starRingEnd ℂ) (g 2)).im, (g 2 * (starRingEnd ℂ) (g 0)).im,
    (g 0 * (starRingEnd ℂ) (g 1)).im]
noncomputable def cc (g p : Fin 3 → ℂ) : ℂ := sv g 0 * p 0 + sv g 1 * p 1 + sv g 2 * p 2
def wz (g p : Fin 3 → ℂ) : ℂ := g 0 * p 1 - g 1 * p 0
def ii : Fin 2 → Fin 3 := ![0, 1]
noncomputable def zj (g p : Fin 3 → ℂ) (j : Fin 2) : ℂ := -(g (ii j)) * sv g 2 / cc g p
noncomputable def al (g p : Fin 3 → ℂ) (j : Fin 2) : ℝ :=
  -(wz g p * (starRingEnd ℂ) (g (ii j)) / cc g p).im
def cof (P : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![P 1 1 * P 2 2 - P 1 2 * P 2 1, P 1 2 * P 2 0 - P 1 0 * P 2 2, P 1 0 * P 2 1 - P 1 1 * P 2 0;
     P 2 1 * P 0 2 - P 2 2 * P 0 1, P 2 2 * P 0 0 - P 2 0 * P 0 2, P 2 0 * P 0 1 - P 2 1 * P 0 0;
     P 0 1 * P 1 2 - P 0 2 * P 1 1, P 0 2 * P 1 0 - P 0 0 * P 1 2, P 0 0 * P 1 1 - P 0 1 * P 1 0]
theorem ii0 : ii 0 = 0 := rfl
theorem ii1 : ii 1 = 1 := rfl
theorem cf00 (P : Matrix (Fin 3) (Fin 3) ℝ) : cof P 0 0 = P 1 1 * P 2 2 - P 1 2 * P 2 1 := rfl
theorem cf01 (P : Matrix (Fin 3) (Fin 3) ℝ) : cof P 0 1 = P 1 2 * P 2 0 - P 1 0 * P 2 2 := rfl
theorem cf02 (P : Matrix (Fin 3) (Fin 3) ℝ) : cof P 0 2 = P 1 0 * P 2 1 - P 1 1 * P 2 0 := rfl
theorem cf10 (P : Matrix (Fin 3) (Fin 3) ℝ) : cof P 1 0 = P 2 1 * P 0 2 - P 2 2 * P 0 1 := rfl
theorem cf11 (P : Matrix (Fin 3) (Fin 3) ℝ) : cof P 1 1 = P 2 2 * P 0 0 - P 2 0 * P 0 2 := rfl
theorem cf12 (P : Matrix (Fin 3) (Fin 3) ℝ) : cof P 1 2 = P 2 0 * P 0 1 - P 2 1 * P 0 0 := rfl
theorem cf20 (P : Matrix (Fin 3) (Fin 3) ℝ) : cof P 2 0 = P 0 1 * P 1 2 - P 0 2 * P 1 1 := rfl
theorem cf21 (P : Matrix (Fin 3) (Fin 3) ℝ) : cof P 2 1 = P 0 2 * P 1 0 - P 0 0 * P 1 2 := rfl
theorem cf22 (P : Matrix (Fin 3) (Fin 3) ℝ) : cof P 2 2 = P 0 0 * P 1 1 - P 0 1 * P 1 0 := rfl
/-- the action of a real matrix on a complex vector -/
noncomputable def ap (P : Matrix (Fin 3) (Fin 3) ℝ) (g : Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  P i 0 * g 0 + P i 1 * g 1 + P i 2 * g 2

theorem cof_det (P : Matrix (Fin 3) (Fin 3) ℝ) : (cof P).det = P.det ^ 2 := by
  simp only [Matrix.det_fin_three, cf00, cf01, cf02, cf10, cf11, cf12, cf20, cf21, cf22]
  ring

theorem ap_mul (P Q : Matrix (Fin 3) (Fin 3) ℝ) (g : Fin 3 → ℂ) : ap (P * Q) g = ap P (ap Q g) := by
  funext i
  simp only [ap, Matrix.mul_apply, Fin.sum_univ_three]
  push_cast; ring

theorem ap_one (g : Fin 3 → ℂ) : ap 1 g = g := by
  funext i
  fin_cases i <;> simp [ap, Matrix.one_apply]

theorem sv_ap (P : Matrix (Fin 3) (Fin 3) ℝ) (g : Fin 3 → ℂ) (i : Fin 3) :
    sv (ap P g) i = cof P i 0 * sv g 0 + cof P i 1 * sv g 1 + cof P i 2 * sv g 2 := by
  fin_cases i <;> simp [sv, ap, cf00, cf01, cf02, cf10, cf11, cf12, cf20, cf21, cf22] <;> ring

theorem sv_smul (h : ℂ) (g : Fin 3 → ℂ) (i : Fin 3) :
    sv (fun k => h * g k) i = normSq h * sv g i := by
  fin_cases i <;> simp [sv, normSq_apply] <;> ring

theorem cc_ap (P : Matrix (Fin 3) (Fin 3) ℝ) (g p : Fin 3 → ℂ) :
    cc (ap P g) (ap P p) = P.det * cc g p := by
  unfold cc
  rw [sv_ap, sv_ap, sv_ap]
  simp only [Matrix.det_fin_three, cf00, cf01, cf02, cf10, cf11, cf12, cf20, cf21, cf22, ap]
  push_cast; ring

theorem sv_orth (g : Fin 3 → ℂ) : (sv g 0 : ℂ) * g 0 + sv g 1 * g 1 + sv g 2 * g 2 = 0 := by
  apply Complex.ext <;> simp [sv] <;> ring

theorem cc_smul (h h' : ℂ) (g p : Fin 3 → ℂ) :
    cc (fun k => h * g k) (fun k => h' * g k + h * p k) = normSq h * h * cc g p := by
  unfold cc
  rw [sv_smul, sv_smul, sv_smul]
  have := sv_orth g
  push_cast
  linear_combination (normSq h : ℂ) * h' * this

theorem cc_smul2 (h : ℂ) (g p : Fin 3 → ℂ) : cc g (fun k => h * p k) = h * cc g p := by
  unfold cc; ring

/-- the transition data at a point -/
structure Tr (P : Matrix (Fin 3) (Fin 3) ℝ) (h h' φ : ℂ) (ga pa gb pb : Fin 3 → ℂ) : Prop where
  hh : h ≠ 0
  hφ : φ ≠ 0
  hP : P.det ≠ 0
  e0 : gb = fun k => h * ap P ga k
  e1 : (fun k => φ * pb k) = fun k => h' * ap P ga k + h * ap P pa k

variable {P : Matrix (Fin 3) (Fin 3) ℝ} {h h' φ : ℂ} {ga pa gb pb : Fin 3 → ℂ}

theorem Tr.cc (t : Tr P h h' φ ga pa gb pb) :
    φ * cc gb pb = normSq h * h * P.det * cc ga pa := by
  rw [← cc_smul2, t.e1, t.e0, cc_smul, cc_ap]; ring

theorem Tr.sv (t : Tr P h h' φ ga pa gb pb) (i : Fin 3) :
    sv gb i = normSq h * (cof P i 0 * sv ga 0 + cof P i 1 * sv ga 1 + cof P i 2 * sv ga 2) := by
  rw [t.e0, sv_smul, sv_ap]

/-- denominator of the projective map -/
def Dn (L : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 2 → ℝ) : ℝ := L 2 0 * u 0 + L 2 1 * u 1 + L 2 2
/-- projective map -/
noncomputable def Fm (L : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 2 → ℝ) (l : Fin 2) : ℝ :=
  (L (ii l) 0 * u 0 + L (ii l) 1 * u 1 + L (ii l) 2) / Dn L u
/-- its jacobian -/
noncomputable def Jc (L : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 2 → ℝ) (l i : Fin 2) : ℝ :=
  (L (ii l) (ii i) - Fm L u l * L 2 (ii i)) / Dn L u

/-- affine coordinates of a vector -/
def Cd (g : Fin 3 → ℂ) (u : Fin 2 → ℝ) : Prop := sv g 0 = u 0 * sv g 2 ∧ sv g 1 = u 1 * sv g 2

theorem Cd.orth {g : Fin 3 → ℂ} {u : Fin 2 → ℝ} (h : Cd g u) (h2 : sv g 2 ≠ 0) :
    g 2 = -(g 0 * u 0 + g 1 * u 1) := by
  have := sv_orth g
  rw [h.1, h.2] at this
  have h3 : (sv g 2 : ℂ) ≠ 0 := by exact_mod_cast h2
  apply mul_left_cancel₀ h3
  push_cast at this
  linear_combination this

theorem Tr.dn (t : Tr P h h' φ ga pa gb pb) {u : Fin 2 → ℝ} (hu : Cd ga u) :
    OX.sv gb 2 = normSq h * OX.sv ga 2 * Dn (cof P) u := by
  rw [t.sv, hu.1, hu.2, Dn]; ring

theorem Tr.cd (t : Tr P h h' φ ga pa gb pb) {u : Fin 2 → ℝ} (hu : Cd ga u)
    (hD : Dn (cof P) u ≠ 0) : Cd gb (Fm (cof P) u) := by
  constructor
  · rw [t.dn hu, t.sv, hu.1, hu.2, Fm]; simp only [ii, Matrix.cons_val_zero]; field_simp
  · rw [t.dn hu, t.sv, hu.1, hu.2, Fm]; simp only [ii, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp

theorem Tr.z (t : Tr P h h' φ ga pa gb pb) {u : Fin 2 → ℝ} (hu : Cd ga u) (h2 : OX.sv ga 2 ≠ 0)
    (hD : Dn (cof P) u ≠ 0) (hc : OX.cc ga pa ≠ 0) (i : Fin 2) :
    zj gb pb 0 * Jc (cof P) u 0 i + zj gb pb 1 * Jc (cof P) u 1 i = φ * zj ga pa i := by
  have hn : normSq h ≠ 0 := by simpa using t.hh
  have hcb : OX.cc gb pb = normSq h * h * P.det * OX.cc ga pa / φ := by
    rw [← t.cc]; field_simp [t.hφ]
  have hP : (P.det : ℂ) ≠ 0 := by exact_mod_cast t.hP
  have hnC : (normSq h : ℂ) ≠ 0 := by exact_mod_cast hn
  have hDC : (Dn (cof P) u : ℂ) ≠ 0 := by exact_mod_cast hD
  have hhh := t.hh
  have hφ := t.hφ
  unfold zj
  rw [hcb, t.dn hu]
  have g2 := hu.orth h2
  have e0 : gb 0 = h * ap P ga 0 := congrFun t.e0 0
  have e1 : gb 1 = h * ap P ga 1 := congrFun t.e0 1
  have key : (ap P ga 0 * Jc (cof P) u 0 i + ap P ga 1 * Jc (cof P) u 1 i) * Dn (cof P) u =
      P.det * ga (ii i) := by
    have k1 : ∀ l, ((Jc (cof P) u l i : ℝ) : ℂ) * (Dn (cof P) u : ℂ) =
        ((cof P (ii l) (ii i) - Fm (cof P) u l * cof P 2 (ii i) : ℝ) : ℂ) := by
      intro l; unfold Jc; push_cast; field_simp
    have k2 : ∀ l, (Fm (cof P) u l : ℂ) * (Dn (cof P) u : ℂ) =
        ((cof P (ii l) 0 * u 0 + cof P (ii l) 1 * u 1 + cof P (ii l) 2 : ℝ) : ℂ) := by
      intro l; unfold Fm; push_cast; field_simp
    have k3 : ap P ga 0 * (Fm (cof P) u 0) + ap P ga 1 * (Fm (cof P) u 1) + ap P ga 2 = 0 := by
      apply mul_right_cancel₀ hDC
      have a0 := k2 0
      have a1 := k2 1
      rw [zero_mul]
      have : (ap P ga 0 * (Fm (cof P) u 0) + ap P ga 1 * (Fm (cof P) u 1) + ap P ga 2) *
        (Dn (cof P) u : ℂ) = ap P ga 0 * ((Fm (cof P) u 0) * (Dn (cof P) u : ℂ)) +
          ap P ga 1 * ((Fm (cof P) u 1) * (Dn (cof P) u : ℂ)) + ap P ga 2 * (Dn (cof P) u : ℂ) := by ring
      rw [this, a0, a1]
      simp only [ap, g2, Dn, ii0, ii1, cf00, cf01, cf02, cf10, cf11, cf12, cf20, cf21, cf22]
      push_cast; ring
    have k4 : (ap P ga 0 * Jc (cof P) u 0 i + ap P ga 1 * Jc (cof P) u 1 i) * Dn (cof P) u =
        ap P ga 0 * cof P 0 (ii i) + ap P ga 1 * cof P 1 (ii i) + ap P ga 2 * cof P 2 (ii i) := by
      have a0 := k1 0
      have a1 := k1 1
      push_cast at a0 a1
      simp only [ii0, ii1] at a0 a1 ⊢
      linear_combination ap P ga 0 * a0 + ap P ga 1 * a1 - (cof P 2 (ii i) : ℂ) * k3
    rw [k4]
    fin_cases i <;>
    · simp only [ap, Fin.zero_eta, Fin.mk_one, ii0, ii1, Matrix.det_fin_three, cf00, cf01, cf02, cf10, cf11, cf12, cf20, cf21, cf22]
      push_cast; ring
  simp only [ii0, ii1]
  rw [e0, e1]
  push_cast
  field_simp
  linear_combination (-(OX.sv ga 2 : ℂ)) * key

theorem Jkey {u : Fin 2 → ℝ} {g : Fin 3 → ℂ} (g2 : g 2 = -(g 0 * u 0 + g 1 * u 1))
    (hD : Dn (cof P) u ≠ 0) (i : Fin 2) :
    (ap P g 0 * Jc (cof P) u 0 i + ap P g 1 * Jc (cof P) u 1 i) * Dn (cof P) u =
      P.det * g (ii i) := by
  have hDC : (Dn (cof P) u : ℂ) ≠ 0 := by exact_mod_cast hD
  have k1 : ∀ l, ((Jc (cof P) u l i : ℝ) : ℂ) * (Dn (cof P) u : ℂ) =
      ((cof P (ii l) (ii i) - Fm (cof P) u l * cof P 2 (ii i) : ℝ) : ℂ) := by
    intro l; unfold Jc; push_cast; field_simp
  have k2 : ∀ l, (Fm (cof P) u l : ℂ) * (Dn (cof P) u : ℂ) =
      ((cof P (ii l) 0 * u 0 + cof P (ii l) 1 * u 1 + cof P (ii l) 2 : ℝ) : ℂ) := by
    intro l; unfold Fm; push_cast; field_simp
  have k3 : ap P g 0 * (Fm (cof P) u 0) + ap P g 1 * (Fm (cof P) u 1) + ap P g 2 = 0 := by
    apply mul_right_cancel₀ hDC
    have a0 := k2 0
    have a1 := k2 1
    rw [zero_mul]
    have : (ap P g 0 * (Fm (cof P) u 0) + ap P g 1 * (Fm (cof P) u 1) + ap P g 2) *
      (Dn (cof P) u : ℂ) = ap P g 0 * ((Fm (cof P) u 0) * (Dn (cof P) u : ℂ)) +
        ap P g 1 * ((Fm (cof P) u 1) * (Dn (cof P) u : ℂ)) + ap P g 2 * (Dn (cof P) u : ℂ) := by ring
    rw [this, a0, a1]
    simp only [ap, g2, Dn, ii0, ii1, cf00, cf01, cf02, cf10, cf11, cf12, cf20, cf21, cf22]
    push_cast; ring
  have k4 : (ap P g 0 * Jc (cof P) u 0 i + ap P g 1 * Jc (cof P) u 1 i) * Dn (cof P) u =
      ap P g 0 * cof P 0 (ii i) + ap P g 1 * cof P 1 (ii i) + ap P g 2 * cof P 2 (ii i) := by
    have a0 := k1 0
    have a1 := k1 1
    push_cast at a0 a1
    simp only [ii0, ii1] at a0 a1 ⊢
    linear_combination ap P g 0 * a0 + ap P g 1 * a1 - (cof P 2 (ii i) : ℂ) * k3
  rw [k4]
  fin_cases i <;>
  · simp only [ap, Fin.zero_eta, Fin.mk_one, ii0, ii1, Matrix.det_fin_three, cf00, cf01, cf02, cf10, cf11, cf12, cf20, cf21, cf22]
    push_cast; ring

theorem conj_ap (P : Matrix (Fin 3) (Fin 3) ℝ) (g : Fin 3 → ℂ) (i : Fin 3) :
    (starRingEnd ℂ) (ap P g i) = ap P (fun k => (starRingEnd ℂ) (g k)) i := by
  simp [ap]

theorem cc_eq {g p : Fin 3 → ℂ} {u : Fin 2 → ℝ} (hu : Cd g u) :
    cc g p = sv g 2 * (p 0 * u 0 + p 1 * u 1 + p 2) := by
  unfold cc; rw [hu.1, hu.2]; push_cast; ring

theorem Tr.al (t : Tr P h h' φ ga pa gb pb) {u : Fin 2 → ℝ} (hu : Cd ga u) (h2 : OX.sv ga 2 ≠ 0)
    (hD : Dn (cof P) u ≠ 0) (hc : OX.cc ga pa ≠ 0) (j : Fin 2) :
    al gb pb 0 * Jc (cof P) u 0 j + al gb pb 1 * Jc (cof P) u 1 j =
      al ga pa j + cof P 2 (ii j) / Dn (cof P) u := by
  have hn : normSq h ≠ 0 := by simpa using t.hh
  have hP : (P.det : ℂ) ≠ 0 := by exact_mod_cast t.hP
  have hnC : (normSq h : ℂ) ≠ 0 := by exact_mod_cast hn
  have hDC : (Dn (cof P) u : ℂ) ≠ 0 := by exact_mod_cast hD
  have h2C : (OX.sv ga 2 : ℂ) ≠ 0 := by exact_mod_cast h2
  have hhh := t.hh
  have hφ := t.hφ
  have g2 := hu.orth h2
  have g2' : (starRingEnd ℂ) (ga 2) = -((starRingEnd ℂ) (ga 0) * u 0 + (starRingEnd ℂ) (ga 1) * u 1) := by
    rw [g2]; simp
  have key := Jkey (P := P) (g := fun k => (starRingEnd ℂ) (ga k)) g2' hD j
  set X : ℂ := cof P 2 0 * (ga 1 * pa 2 - ga 2 * pa 1) + cof P 2 1 * (ga 2 * pa 0 - ga 0 * pa 2) +
    cof P 2 2 * wz ga pa with hX
  have hw : φ * wz gb pb = h ^ 2 * X := by
    have : φ * wz gb pb = gb 0 * (φ * pb 1) - gb 1 * (φ * pb 0) := by unfold wz; ring
    have e0 := congrFun t.e1 0
    have e1 := congrFun t.e1 1
    rw [this, e0, e1, t.e0, hX]
    simp only [ap, wz, cf20, cf21, cf22]
    push_cast; ring
  have hcb := t.cc
  have hcb0 : OX.cc gb pb ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcb
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hnC hhh) hP) hc) hcb.symm
  have hnn : (normSq h : ℂ) = h * (starRingEnd ℂ) h := (mul_conj h).symm
  have hch : (starRingEnd ℂ) h ≠ 0 := by simpa using hhh
  have hr : wz gb pb / OX.cc gb pb = X / ((starRingEnd ℂ) h * P.det * OX.cc ga pa) := by
    rw [div_eq_div_iff hcb0 (mul_ne_zero (mul_ne_zero hch hP) hc)]
    apply mul_left_cancel₀ hφ
    apply mul_left_cancel₀ (pow_ne_zero 2 hhh)
    rw [hnn] at hcb
    linear_combination (h ^ 2 * (starRingEnd ℂ) h * P.det * OX.cc ga pa) * hw - (h ^ 2 * X) * hcb
  have hXX : X = wz ga pa * Dn (cof P) u +
      OX.cc ga pa / OX.sv ga 2 * (cof P 2 0 * ga 1 - cof P 2 1 * ga 0) := by
    rw [cc_eq hu, mul_div_right_comm, div_self h2C, one_mul]
    rw [hX]
    simp only [Dn, wz, g2]
    push_cast; ring
  have e0 : (starRingEnd ℂ) (gb 0) = (starRingEnd ℂ) h * ap P (fun k => (starRingEnd ℂ) (ga k)) 0 := by
    rw [t.e0]; simp only [map_mul, conj_ap]
  have e1 : (starRingEnd ℂ) (gb 1) = (starRingEnd ℂ) h * ap P (fun k => (starRingEnd ℂ) (ga k)) 1 := by
    rw [t.e0]; simp only [map_mul, conj_ap]
  have hal : ((OX.al gb pb 0 * Jc (cof P) u 0 j + OX.al gb pb 1 * Jc (cof P) u 1 j : ℝ)) =
      -((wz gb pb / OX.cc gb pb) * ((starRingEnd ℂ) (gb 0) * Jc (cof P) u 0 j +
        (starRingEnd ℂ) (gb 1) * Jc (cof P) u 1 j)).im := by
    unfold OX.al
    simp only [ii0, ii1]
    rw [show (wz gb pb / OX.cc gb pb) * ((starRingEnd ℂ) (gb 0) * Jc (cof P) u 0 j +
        (starRingEnd ℂ) (gb 1) * Jc (cof P) u 1 j) =
        wz gb pb * (starRingEnd ℂ) (gb 0) / OX.cc gb pb * Jc (cof P) u 0 j +
        wz gb pb * (starRingEnd ℂ) (gb 1) / OX.cc gb pb * Jc (cof P) u 1 j by ring]
    rw [add_im, im_mul_ofReal, im_mul_ofReal]; ring
  rw [hal, hr, e0, e1]
  have hfin : X / ((starRingEnd ℂ) h * P.det * OX.cc ga pa) *
      ((starRingEnd ℂ) h * ap P (fun k => (starRingEnd ℂ) (ga k)) 0 * Jc (cof P) u 0 j +
        (starRingEnd ℂ) h * ap P (fun k => (starRingEnd ℂ) (ga k)) 1 * Jc (cof P) u 1 j) =
      wz ga pa * (starRingEnd ℂ) (ga (ii j)) / OX.cc ga pa +
      ((cof P 2 0 * ga 1 - cof P 2 1 * ga 0) * (starRingEnd ℂ) (ga (ii j))) *
        (((OX.sv ga 2 * Dn (cof P) u)⁻¹ : ℝ) : ℂ) := by
    have k5 : (starRingEnd ℂ) h * ap P (fun k => (starRingEnd ℂ) (ga k)) 0 * Jc (cof P) u 0 j +
        (starRingEnd ℂ) h * ap P (fun k => (starRingEnd ℂ) (ga k)) 1 * Jc (cof P) u 1 j =
        (starRingEnd ℂ) h * (P.det * (starRingEnd ℂ) (ga (ii j))) / Dn (cof P) u := by
      rw [eq_div_iff hDC, ← key]; ring
    rw [k5, hXX]
    push_cast
    field_simp
  rw [hfin, add_im, im_mul_ofReal, OX.al]
  have hs : ((cof P 2 0 * ga 1 - cof P 2 1 * ga 0) * (starRingEnd ℂ) (ga (ii j)) : ℂ).im =
      - cof P 2 (ii j) * OX.sv ga 2 := by
    fin_cases j <;> simp [ii0, ii1, OX.sv] <;> ring
  rw [hs]
  field_simp
  ring

end OX
end M_G1

section M_G2
open Complex Filter Topology
open scoped ContDiff
namespace OX

structure LC (g p q : ℂ → Fin 3 → ℂ) (V : Set ℂ) (T : Set (Fin 2 → ℝ)) (Z : (Fin 2 → ℝ) → ℂ) :
    Prop where
  hV : IsOpen V
  hT : IsOpen T
  hZ : ContDiffOn ℝ ∞ Z T
  hm : ∀ u ∈ T, Z u ∈ V
  d1 : ∀ y ∈ V, ∀ k, HasDerivAt (fun y => g y k) (p y k) y
  d2 : ∀ y ∈ V, ∀ k, HasDerivAt (fun y => p y k) (q y k) y
  s2 : ∀ y ∈ V, sv (g y) 2 ≠ 0
  c : ∀ y ∈ V, cc (g y) (p y) ≠ 0
  cd : ∀ u ∈ T, Cd (g (Z u)) u

variable {g p q : ℂ → Fin 3 → ℂ} {V : Set ℂ} {T : Set (Fin 2 → ℝ)} {Z : (Fin 2 → ℝ) → ℂ}

/-- coordinate line -/
def ln (u : Fin 2 → ℝ) (i : Fin 2) (t : ℝ) : Fin 2 → ℝ := u + t • Pi.single i 1

theorem ln_zero (u : Fin 2 → ℝ) (i : Fin 2) : ln u i 0 = u := by simp [ln]
theorem ln_cont (u : Fin 2 → ℝ) (i : Fin 2) : Continuous (ln u i) := by unfold ln; fun_prop
theorem ln_apply (u : Fin 2 → ℝ) (i k : Fin 2) (t : ℝ) :
    ln u i t k = u k + t * (if k = i then 1 else 0) := by
  simp [ln, Pi.single_apply]

theorem ln_ev (h : IsOpen T) {u : Fin 2 → ℝ} (hu : u ∈ T) (i : Fin 2) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ln u i t ∈ T := by
  apply (ln_cont u i).continuousAt.preimage_mem_nhds
  rw [ln_zero]; exact h.mem_nhds hu

theorem ln_d (u : Fin 2 → ℝ) (i k : Fin 2) :
    HasDerivAt (fun t => ln u i t k) (if k = i then 1 else 0) 0 := by
  have : (fun t => ln u i t k) = fun t => u k + t * (if k = i then 1 else 0) := by
    funext t; rw [ln_apply]
  rw [this]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if k = i then (1 : ℝ) else 0)).const_add (u k)

namespace LC
variable (hL : LC g p q V T Z)
include hL

theorem Zdiff {u : Fin 2 → ℝ} (hu : u ∈ T) : DifferentiableAt ℝ Z u :=
  ((hL.hZ u hu).contDiffAt (hL.hT.mem_nhds hu)).differentiableAt (by simp)

theorem m_ne {u : Fin 2 → ℝ} (hu : u ∈ T) :
    p (Z u) 0 * u 0 + p (Z u) 1 * u 1 + p (Z u) 2 ≠ 0 := by
  have h1 := hL.c _ (hL.hm u hu)
  rw [cc_eq (hL.cd u hu)] at h1
  exact right_ne_zero_of_mul h1

theorem zj_eq {u : Fin 2 → ℝ} (hu : u ∈ T) (j : Fin 2) : zj (g (Z u)) (p (Z u)) j =
    -(g (Z u) (ii j)) / (p (Z u) 0 * u 0 + p (Z u) 1 * u 1 + p (Z u) 2) := by
  have h1 := hL.m_ne hu
  have h2 : (sv (g (Z u)) 2 : ℂ) ≠ 0 := by exact_mod_cast hL.s2 _ (hL.hm u hu)
  unfold zj
  rw [cc_eq (hL.cd u hu)]
  field_simp

theorem al_eq {u : Fin 2 → ℝ} (hu : u ∈ T) (j : Fin 2) : al (g (Z u)) (p (Z u)) j =
    -(wz (g (Z u)) (p (Z u)) * (starRingEnd ℂ) (g (Z u) (ii j)) /
      (sv (g (Z u)) 2 * (p (Z u) 0 * u 0 + p (Z u) 1 * u 1 + p (Z u) 2))).im := by
  unfold al
  rw [cc_eq (hL.cd u hu)]

theorem orth {u : Fin 2 → ℝ} (hu : u ∈ T) :
    g (Z u) 0 * u 0 + g (Z u) 1 * u 1 + g (Z u) 2 = 0 := by
  rw [(hL.cd u hu).orth (hL.s2 _ (hL.hm u hu))]; ring

/-- composition with a holomorphic function along a line -/
theorem cmp {F : ℂ → ℂ} {F' z : ℂ} {u : Fin 2 → ℝ} {i : Fin 2}
    (hF : HasDerivAt F F' (Z u)) (hz : HasDerivAt (fun t => Z (ln u i t)) z 0) :
    HasDerivAt (fun t => F (Z (ln u i t))) (F' * z) 0 := by
  have hF' : HasDerivAt F F' ((fun t => Z (ln u i t)) 0) := by simpa [ln_zero] using hF
  exact HasDerivAt.comp (h := fun t => Z (ln u i t)) (h₂ := F) 0 hF' hz

theorem Zd {u : Fin 2 → ℝ} (hu : u ∈ T) (i : Fin 2) :
    HasDerivAt (fun t => Z (ln u i t)) (zj (g (Z u)) (p (Z u)) i) 0 := by
  have h0 : HasDerivAt (fun t => Z (ln u i t)) (fderiv ℝ Z u (Pi.single i 1)) 0 :=
    (hL.Zdiff hu).hasFDerivAt.hasLineDerivAt (Pi.single i 1)
  set z := fderiv ℝ Z u (Pi.single i 1) with hz
  have hy := hL.hm u hu
  have a : ∀ k, HasDerivAt (fun t => g (Z (ln u i t)) k) (p (Z u) k * z) 0 := fun k =>
    hL.cmp (hL.d1 _ hy k) h0
  have b := fun k => (ln_d u i k).ofReal_comp
  have h1 := (((a 0).mul (b 0)).add ((a 1).mul (b 1))).add (a 2)
  have h2 : (fun t => g (Z (ln u i t)) 0 * (ln u i t 0 : ℂ) + g (Z (ln u i t)) 1 * (ln u i t 1 : ℂ) +
      g (Z (ln u i t)) 2) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ln_ev hL.hT hu i] with t ht
    exact hL.orth ht
  have h3 := h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq h2)
  simp only [ln_zero] at h3
  have hm := hL.m_ne hu
  have h4 : z = zj (g (Z u)) (p (Z u)) i := by
    rw [hL.zj_eq hu, eq_div_iff hm]
    fin_cases i <;> simp [ii0, ii1] at h3 ⊢ <;> linear_combination h3
  rw [← h4]; exact h0

/-- basic derivatives -/
theorem bas {u : Fin 2 → ℝ} (hu : u ∈ T) (i : Fin 2) :
    (∀ k, HasDerivAt (fun t => g (Z (ln u i t)) k) (p (Z u) k * zj (g (Z u)) (p (Z u)) i) 0) ∧
    (∀ k, HasDerivAt (fun t => p (Z (ln u i t)) k) (q (Z u) k * zj (g (Z u)) (p (Z u)) i) 0) ∧
    HasDerivAt (fun t => p (Z (ln u i t)) 0 * (ln u i t 0 : ℂ) + p (Z (ln u i t)) 1 *
      (ln u i t 1 : ℂ) + p (Z (ln u i t)) 2) (p (Z u) (ii i) +
        (q (Z u) 0 * u 0 + q (Z u) 1 * u 1 + q (Z u) 2) * zj (g (Z u)) (p (Z u)) i) 0 := by
  have hy := hL.hm u hu
  have h0 := hL.Zd hu i
  have a := fun k => hL.cmp (hL.d2 _ hy k) h0
  have b := fun k => (ln_d u i k).ofReal_comp
  refine ⟨fun k => hL.cmp (hL.d1 _ hy k) h0, a, ?_⟩
  refine ((((a 0).mul (b 0)).add ((a 1).mul (b 1))).add (a 2)).congr_deriv ?_
  simp only [ln_zero]
  fin_cases i <;> simp [ii0, ii1] <;> ring

theorem zjd {u : Fin 2 → ℝ} (hu : u ∈ T) : ∃ om : ℂ, ∀ i j,
    HasDerivAt (fun t => zj (g (Z (ln u i t))) (p (Z (ln u i t))) j)
      (al (g (Z u)) (p (Z u)) j * zj (g (Z u)) (p (Z u)) i +
       al (g (Z u)) (p (Z u)) i * zj (g (Z u)) (p (Z u)) j +
       om * zj (g (Z u)) (p (Z u)) i * zj (g (Z u)) (p (Z u)) j) 0 := by
  set y := Z u with hy
  set m := p y 0 * u 0 + p y 1 * u 1 + p y 2 with hm
  set n := q y 0 * u 0 + q y 1 * u 1 + q y 2 with hn
  have hm0 : m ≠ 0 := hL.m_ne hu
  have hs : sv (g y) 2 ≠ 0 := hL.s2 _ (hL.hm u hu)
  have hsC : (sv (g y) 2 : ℂ) ≠ 0 := by exact_mod_cast hs
  have hS : (2 * I * sv (g y) 2 : ℂ) = g y 0 * (starRingEnd ℂ) (g y 1) - g y 1 * (starRingEnd ℂ) (g y 0) := by
    apply Complex.ext <;> simp [sv] <;> ring
  have hI : (2 * I * sv (g y) 2 : ℂ) ≠ 0 := by simp [hs]
  set a : ℂ := (p y 0 * (starRingEnd ℂ) (g y 1) - p y 1 * (starRingEnd ℂ) (g y 0)) / (2 * I * sv (g y) 2) with ha
  set b : ℂ := wz (g y) (p y) / (2 * I * sv (g y) 2) with hb
  have hab : ∀ j : Fin 2, p y (ii j) = a * g y (ii j) + b * (starRingEnd ℂ) (g y (ii j)) := by
    intro j
    rw [ha, hb, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hI, hS]
    fin_cases j <;> simp [ii0, ii1, wz] <;> ring
  have hal : ∀ j : Fin 2, (al (g y) (p y) j : ℂ) =
      -(b / m) * (starRingEnd ℂ) (g y (ii j)) - (starRingEnd ℂ) (b / m) * g y (ii j) := by
    intro j
    rw [hL.al_eq hu]
    have : (b / m) * (starRingEnd ℂ) (g y (ii j)) =
        (wz (g y) (p y) * (starRingEnd ℂ) (g y (ii j)) / (sv (g y) 2 * m)) / (2 * I) := by
      rw [hb]; field_simp
    have h2 : (starRingEnd ℂ) (b / m) * g y (ii j) = (starRingEnd ℂ) ((b / m) * (starRingEnd ℂ) (g y (ii j))) := by
      simp
    rw [neg_mul, h2, this, ← hy, ← hm]
    generalize wz (g y) (p y) * (starRingEnd ℂ) (g y (ii j)) / (sv (g y) 2 * m) = X
    apply Complex.ext <;> simp [div_re, div_im, normSq_apply] <;> ring
  refine ⟨2 * a - n / m - 2 * (starRingEnd ℂ) (b / m) * m, fun i j => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hL.bas hu i
  have hm1 : p (Z (ln u i 0)) 0 * (ln u i 0 0 : ℂ) + p (Z (ln u i 0)) 1 *
      (ln u i 0 1 : ℂ) + p (Z (ln u i 0)) 2 ≠ 0 := by rw [ln_zero]; exact hm0
  have h4 := (h1 (ii j)).neg.div h3 hm1
  have h5 : (fun t => zj (g (Z (ln u i t))) (p (Z (ln u i t))) j) =ᶠ[𝓝 0] fun t =>
      -(g (Z (ln u i t)) (ii j)) / (p (Z (ln u i t)) 0 * (ln u i t 0 : ℂ) + p (Z (ln u i t)) 1 *
      (ln u i t 1 : ℂ) + p (Z (ln u i t)) 2) := by
    filter_upwards [ln_ev hL.hT hu i] with t ht
    exact hL.zj_eq ht j
  refine (h4.congr_of_eventuallyEq h5).congr_deriv ?_
  simp only [ln_zero, Pi.neg_apply]
  rw [← hy, ← hm, ← hn, hal, hal, hL.zj_eq hu, hL.zj_eq hu, ← hy, ← hm, hab i, hab j]
  field_simp
  ring

theorem weyl {ρ : ℂ → ℝ} (hρ : ∀ y ∈ V, DifferentiableAt ℝ ρ y ∧ 0 < ρ y) {u : Fin 2 → ℝ}
    (hu : u ∈ T) : ∃ b : Fin 2 → ℝ, ∀ i j k,
    HasDerivAt (fun t => ρ (Z (ln u i t)) * (zj (g (Z (ln u i t))) (p (Z (ln u i t))) j *
        (starRingEnd ℂ) (zj (g (Z (ln u i t))) (p (Z (ln u i t))) k)).re)
      (2 * (al (g (Z u)) (p (Z u)) i + b i) * (ρ (Z u) * (zj (g (Z u)) (p (Z u)) j *
        (starRingEnd ℂ) (zj (g (Z u)) (p (Z u)) k)).re) +
       al (g (Z u)) (p (Z u)) j * (ρ (Z u) * (zj (g (Z u)) (p (Z u)) i *
        (starRingEnd ℂ) (zj (g (Z u)) (p (Z u)) k)).re) +
       al (g (Z u)) (p (Z u)) k * (ρ (Z u) * (zj (g (Z u)) (p (Z u)) i *
        (starRingEnd ℂ) (zj (g (Z u)) (p (Z u)) j)).re)) 0 := by
  obtain ⟨om, ho⟩ := hL.zjd hu
  obtain ⟨r1, r2⟩ := hρ _ (hL.hm u hu)
  have hr : ∀ i, ∃ r, HasDerivAt (fun t => ρ (Z (ln u i t))) r 0 := by
    intro i
    have h1 : HasFDerivAt ρ (fderiv ℝ ρ (Z u)) ((fun t => Z (ln u i t)) 0) := by
      simpa [ln_zero] using r1.hasFDerivAt
    exact ⟨_, h1.comp_hasDerivAt (0 : ℝ) (hL.Zd hu i)⟩
  choose r hr using hr
  refine ⟨fun i => r i / (2 * ρ (Z u)) + (om * zj (g (Z u)) (p (Z u)) i).re, fun i j k => ?_⟩
  have h1 := (ho i j).mul (ho i k).star
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  refine ((hr i).mul h2).congr_deriv ?_
  simp only [ln_zero, Function.comp, Pi.mul_apply, Complex.reCLM_apply]
  generalize zj (g (Z u)) (p (Z u)) = z
  generalize al (g (Z u)) (p (Z u)) = A
  field_simp
  simp
  ring

/-- the determinant of the jets -/
def Wr (g p q : Fin 3 → ℂ) : ℂ :=
  g 0 * (p 1 * q 2 - p 2 * q 1) - g 1 * (p 0 * q 2 - p 2 * q 0) + g 2 * (p 0 * q 1 - p 1 * q 0)

theorem curl {u : Fin 2 → ℝ} (hu : u ∈ T) : ∃ A : Fin 2 → Fin 2 → ℝ,
    (∀ i j, HasDerivAt (fun t => al (g (Z (ln u i t))) (p (Z (ln u i t))) j) (A i j) 0) ∧
    A 0 1 - A 1 0 = -2 * (Wr (g (Z u)) (p (Z u)) (q (Z u)) * sv (g (Z u)) 2 ^ 3 /
      cc (g (Z u)) (p (Z u)) ^ 3).re := by
  set y := Z u with hy
  set m := p y 0 * u 0 + p y 1 * u 1 + p y 2 with hm
  set n := q y 0 * u 0 + q y 1 * u 1 + q y 2 with hn
  have hm0 : m ≠ 0 := hL.m_ne hu
  have hs : sv (g y) 2 ≠ 0 := hL.s2 _ (hL.hm u hu)
  have hsC : (sv (g y) 2 : ℂ) ≠ 0 := by exact_mod_cast hs
  have hS : ∀ g : Fin 3 → ℂ, (2 * I * sv g 2 : ℂ) = g 0 * (starRingEnd ℂ) (g 1) - g 1 * (starRingEnd ℂ) (g 0) := by
    intro g
    apply Complex.ext <;> simp [sv] <;> ring
  have hI : g y 0 * (starRingEnd ℂ) (g y 1) - g y 1 * (starRingEnd ℂ) (g y 0) ≠ 0 := by
    rw [← hS]; simp [hs]
  have hal : ∀ u ∈ T, ∀ j, al (g (Z u)) (p (Z u)) j = -2 * (wz (g (Z u)) (p (Z u)) * (starRingEnd ℂ) (g (Z u) (ii j)) /
      ((g (Z u) 0 * (starRingEnd ℂ) (g (Z u) 1) - g (Z u) 1 * (starRingEnd ℂ) (g (Z u) 0)) *
        (p (Z u) 0 * u 0 + p (Z u) 1 * u 1 + p (Z u) 2))).re := by
    intro u hu j
    have h1 := hL.m_ne hu
    have h2 : (sv (g (Z u)) 2 : ℂ) ≠ 0 := by exact_mod_cast hL.s2 _ (hL.hm u hu)
    rw [hL.al_eq hu, ← hS]
    have : wz (g (Z u)) (p (Z u)) * (starRingEnd ℂ) (g (Z u) (ii j)) /
      (2 * I * sv (g (Z u)) 2 * (p (Z u) 0 * u 0 + p (Z u) 1 * u 1 + p (Z u) 2)) =
      (wz (g (Z u)) (p (Z u)) * (starRingEnd ℂ) (g (Z u) (ii j)) /
      (sv (g (Z u)) 2 * (p (Z u) 0 * u 0 + p (Z u) 1 * u 1 + p (Z u) 2))) * (((1 / 2 : ℝ) : ℂ) * -I) := by
      push_cast
      field_simp
      rw [I_sq]; ring
    rw [this]
    generalize wz (g (Z u)) (p (Z u)) * (starRingEnd ℂ) (g (Z u) (ii j)) /
      (sv (g (Z u)) 2 * (p (Z u) 0 * u 0 + p (Z u) 1 * u 1 + p (Z u) 2)) = X
    simp
    ring
  -- the derivative of the complex function
  have key : ∀ i j, HasDerivAt (fun t => wz (g (Z (ln u i t))) (p (Z (ln u i t))) *
      (starRingEnd ℂ) (g (Z (ln u i t)) (ii j)) / ((g (Z (ln u i t)) 0 * (starRingEnd ℂ) (g (Z (ln u i t)) 1) -
        g (Z (ln u i t)) 1 * (starRingEnd ℂ) (g (Z (ln u i t)) 0)) *
        (p (Z (ln u i t)) 0 * (ln u i t 0 : ℂ) + p (Z (ln u i t)) 1 * (ln u i t 1 : ℂ) + p (Z (ln u i t)) 2)))
      ((((g y 0 * q y 1 - g y 1 * q y 0) * (-(g y (ii i)) / m) * (starRingEnd ℂ) (g y (ii j)) +
        wz (g y) (p y) * (starRingEnd ℂ) (p y (ii j) * (-(g y (ii i)) / m))) *
        ((g y 0 * (starRingEnd ℂ) (g y 1) - g y 1 * (starRingEnd ℂ) (g y 0)) * m) -
        wz (g y) (p y) * (starRingEnd ℂ) (g y (ii j)) *
        ((p y 0 * (-(g y (ii i)) / m) * (starRingEnd ℂ) (g y 1) + g y 0 * (starRingEnd ℂ) (p y 1 * (-(g y (ii i)) / m)) -
          p y 1 * (-(g y (ii i)) / m) * (starRingEnd ℂ) (g y 0) - g y 1 * (starRingEnd ℂ) (p y 0 * (-(g y (ii i)) / m))) * m +
          (g y 0 * (starRingEnd ℂ) (g y 1) - g y 1 * (starRingEnd ℂ) (g y 0)) * (p y (ii i) + n * (-(g y (ii i)) / m)))) /
        ((g y 0 * (starRingEnd ℂ) (g y 1) - g y 1 * (starRingEnd ℂ) (g y 0)) * m) ^ 2) 0 := by
    intro i j
    obtain ⟨h1, h2, h3⟩ := hL.bas hu i
    have a1 := (((h1 0).mul (h2 1)).sub ((h1 1).mul (h2 0))).mul (h1 (ii j)).star
    have a2 := (((h1 0).mul (h1 1).star).sub ((h1 1).mul (h1 0).star)).mul h3
    have h0 : (g (Z (ln u i 0)) 0 * (starRingEnd ℂ) (g (Z (ln u i 0)) 1) -
        g (Z (ln u i 0)) 1 * (starRingEnd ℂ) (g (Z (ln u i 0)) 0)) *
        (p (Z (ln u i 0)) 0 * (ln u i 0 0 : ℂ) + p (Z (ln u i 0)) 1 * (ln u i 0 1 : ℂ) + p (Z (ln u i 0)) 2) ≠ 0 := by
      rw [ln_zero]; exact mul_ne_zero hI hm0
    refine (a1.div a2 h0).congr_deriv ?_
    simp only [ln_zero, Pi.mul_apply, Pi.sub_apply, wz]
    rw [← hy, ← hn, ← hm, hL.zj_eq hu, ← hy, ← hm]
    congr 1
    simp only [← starRingEnd_apply]
    ring
  refine ⟨_, fun i j => (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (key i j)).const_mul (-2 : ℝ)).congr_of_eventuallyEq ?_), ?_⟩
  · filter_upwards [ln_ev hL.hT hu i] with t ht
    rw [hal _ ht]
    rfl
  · simp only [Complex.reCLM_apply]
    rw [← mul_sub, ← sub_re]
    congr 1
    have g2 := (hL.cd u hu).orth hs
    rw [← hy] at g2
    have hW : Wr (g y) (p y) (q y) = wz (g y) (p y) * n - (g y 0 * q y 1 - g y 1 * q y 0) * m := by
      rw [Wr, g2, hn, hm, wz]; ring
    have hcc : cc (g y) (p y) = sv (g y) 2 * m := cc_eq (hL.cd u hu)
    have hmb : (starRingEnd ℂ) m ≠ 0 := by simpa using hm0
    have e : (Wr (g y) (p y) (q y) * sv (g y) 2 ^ 3 / cc (g y) (p y) ^ 3).re =
        (Wr (g y) (p y) (q y) / m ^ 3 - wz (g y) (p y) * (starRingEnd ℂ) (wz (g y) (p y)) /
        ((g y 0 * (starRingEnd ℂ) (g y 1) - g y 1 * (starRingEnd ℂ) (g y 0)) * (m * (starRingEnd ℂ) m))).re := by
      rw [hcc, ← hS]
      have : wz (g y) (p y) * (starRingEnd ℂ) (wz (g y) (p y)) / (2 * I * sv (g y) 2 * (m * (starRingEnd ℂ) m)) =
          ((normSq (wz (g y) (p y)) / (2 * sv (g y) 2 * normSq m) : ℝ) : ℂ) * -I := by
        have hnm : (normSq m : ℂ) ≠ 0 := by simpa using hm0
        rw [mul_conj, mul_conj]
        push_cast
        field_simp
        rw [I_sq]; ring
      rw [this, sub_re]
      have h7 : Wr (g y) (p y) (q y) * sv (g y) 2 ^ 3 / (sv (g y) 2 * m) ^ 3 = Wr (g y) (p y) (q y) / m ^ 3 := by
        field_simp
      rw [h7, re_ofReal_mul, neg_re, I_re, neg_zero, mul_zero, sub_zero]
    rw [e]
    congr 1
    rw [hW]
    simp only [ii0, ii1, map_mul, map_neg, map_div₀, map_sub, wz]
    field_simp
    ring

end LC
end OX
end M_G2

section M_G3
open Complex Filter Topology
open scoped ContDiff
namespace OX
open OMA.S_mo_315246

theorem pa_of {f : Point 2 → ℝ} {u : Point 2} {i : Fin 2} {d : ℝ} (hf : DifferentiableAt ℝ f u)
    (h : HasDerivAt (fun t => f (ln u i t)) d 0) : partialAt f u i = d := by
  have h1 : HasDerivAt (fun t => f (ln u i t)) (fderiv ℝ f u (Pi.single i 1)) 0 :=
    hf.hasFDerivAt.hasLineDerivAt (Pi.single i 1)
  exact h1.unique h

theorem of_pa {f : Point 2 → ℝ} {u : Point 2} (i : Fin 2) (hf : DifferentiableAt ℝ f u) :
    HasDerivAt (fun t => f (ln u i t)) (partialAt f u i) 0 :=
  hf.hasFDerivAt.hasLineDerivAt (Pi.single i 1)

theorem pa_congr {f f' : Point 2 → ℝ} {u : Point 2} (h : f =ᶠ[𝓝 u] f') (i : Fin 2) :
    partialAt f u i = partialAt f' u i := by
  unfold partialAt; rw [h.fderiv_eq]

section proj
variable {L : Matrix (Fin 3) (Fin 3) ℝ} {u : Fin 2 → ℝ}

theorem Dn_d (i : Fin 2) : HasDerivAt (fun t => Dn L (ln u i t)) (L 2 (ii i)) 0 := by
  have h := (((ln_d u i 0).const_mul (L 2 0)).add ((ln_d u i 1).const_mul (L 2 1))).add_const (L 2 2)
  refine h.congr_deriv ?_
  fin_cases i <;> simp [ii0, ii1]

theorem Fm_d (hD : Dn L u ≠ 0) (l i : Fin 2) : HasDerivAt (fun t => Fm L (ln u i t) l) (Jc L u l i) 0 := by
  have h := (((ln_d u i 0).const_mul (L (ii l) 0)).add ((ln_d u i 1).const_mul (L (ii l) 1))).add_const
    (L (ii l) 2)
  have h2 := h.div (Dn_d (L := L) (u := u) i) (by rw [ln_zero]; exact hD)
  refine h2.congr_deriv ?_
  simp only [ln_zero, Jc, Fm]
  fin_cases i <;> simp [ii0, ii1, ln_apply] <;> field_simp

theorem Jc_d (hD : Dn L u ≠ 0) (l j i : Fin 2) : HasDerivAt (fun t => Jc L (ln u i t) l j)
    (-(L 2 (ii i) * Jc L u l j + L 2 (ii j) * Jc L u l i) / Dn L u) 0 := by
  have h2 := (((Fm_d hD l i).mul_const (L 2 (ii j))).const_sub (L (ii l) (ii j))).div
    (Dn_d (L := L) (u := u) i) (by rw [ln_zero]; exact hD)
  refine h2.congr_deriv ?_
  simp only [ln_zero, Jc]
  field_simp
  ring

theorem Dn_smooth : ContDiff ℝ ∞ (Dn L) := by unfold Dn; fun_prop

theorem Fm_smooth (hD : Dn L u ≠ 0) (l : Fin 2) : ContDiffAt ℝ ∞ (fun u => Fm L u l) u := by
  unfold Fm
  exact ContDiffAt.div (by fun_prop) Dn_smooth.contDiffAt hD

theorem Jc_smooth (hD : Dn L u ≠ 0) (l j : Fin 2) : ContDiffAt ℝ ∞ (fun u => Jc L u l j) u := by
  unfold Jc
  exact ContDiffAt.div (contDiffAt_const.sub ((Fm_smooth hD l).mul contDiffAt_const)) Dn_smooth.contDiffAt hD

theorem Dn_ev (hD : Dn L u ≠ 0) : ∀ᶠ v in 𝓝 u, Dn L v ≠ 0 :=
  Dn_smooth.continuous.continuousAt.eventually_ne hD

theorem pa_Fm (hD : Dn L u ≠ 0) (l i : Fin 2) : partialAt (fun u => Fm L u l) u i = Jc L u l i :=
  pa_of ((Fm_smooth hD l).differentiableAt (by simp)) (Fm_d hD l i)

theorem pa_Jc (hD : Dn L u ≠ 0) (l j i : Fin 2) : partialAt (fun u => Jc L u l j) u i =
    -(L 2 (ii i) * Jc L u l j + L 2 (ii j) * Jc L u l i) / Dn L u :=
  pa_of ((Jc_smooth hD l j).differentiableAt (by simp)) (Jc_d hD l j i)

theorem Jc_det (hD : Dn L u ≠ 0) :
    Jc L u 0 0 * Jc L u 1 1 - Jc L u 0 1 * Jc L u 1 0 = L.det / Dn L u ^ 3 := by
  obtain ⟨D, hDe⟩ : ∃ D, D = Dn L u := ⟨_, rfl⟩
  have h22 : L 2 2 = D - L 2 0 * u 0 - L 2 1 * u 1 := by rw [hDe, Dn]; ring
  simp only [Jc, Fm, ii0, ii1, Matrix.det_fin_three, ← hDe] at hD ⊢
  rw [h22]
  field_simp
  ring

theorem Fm_det (hD : Dn L u ≠ 0) :
    LinearMap.det (fderiv ℝ (Fm L) u).toLinearMap = L.det / Dn L u ^ 3 := by
  have hd : DifferentiableAt ℝ (Fm L) u :=
    differentiableAt_pi.2 fun l => (Fm_smooth hD l).differentiableAt (by simp)
  have e : ∀ l i, fderiv ℝ (Fm L) u (Pi.single i 1) l = Jc L u l i := by
    intro l i
    rw [← pa_Fm hD, partialAt, fderiv_apply hd l]; rfl
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_two, ← Jc_det hD]
  simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, e]
end proj

section smooth
variable {g p q : ℂ → Fin 3 → ℂ} {V : Set ℂ} {T : Set (Fin 2 → ℝ)} {Z : (Fin 2 → ℝ) → ℂ}

theorem LC.hol (hL : LC g p q V T Z) {F F' : ℂ → ℂ} (h : ∀ y ∈ V, HasDerivAt F (F' y) y) :
    ContDiffOn ℝ ∞ (fun u => F (Z u)) T := by
  have h1 : DifferentiableOn ℂ F V := fun y hy => (h y hy).differentiableAt.differentiableWithinAt
  have h2 : ContDiffOn ℂ ∞ F V := h1.contDiffOn hL.hV
  exact (h2.restrict_scalars ℝ).comp hL.hZ hL.hm

theorem cd_conj {T : Set (Fin 2 → ℝ)} {F : (Fin 2 → ℝ) → ℂ} (h : ContDiffOn ℝ ∞ F T) :
    ContDiffOn ℝ ∞ (fun u => (starRingEnd ℂ) (F u)) T := conjCLE.contDiff.comp_contDiffOn h
theorem cd_im {T : Set (Fin 2 → ℝ)} {F : (Fin 2 → ℝ) → ℂ} (h : ContDiffOn ℝ ∞ F T) :
    ContDiffOn ℝ ∞ (fun u => (F u).im) T := imCLM.contDiff.comp_contDiffOn h
theorem cd_re {T : Set (Fin 2 → ℝ)} {F : (Fin 2 → ℝ) → ℂ} (h : ContDiffOn ℝ ∞ F T) :
    ContDiffOn ℝ ∞ (fun u => (F u).re) T := reCLM.contDiff.comp_contDiffOn h
theorem cd_of {T : Set (Fin 2 → ℝ)} {F : (Fin 2 → ℝ) → ℝ} (h : ContDiffOn ℝ ∞ F T) :
    ContDiffOn ℝ ∞ (fun u => (F u : ℂ)) T := ofRealCLM.contDiff.comp_contDiffOn h

theorem cd_div {T : Set (Fin 2 → ℝ)} {F G : (Fin 2 → ℝ) → ℂ} (h : ContDiffOn ℝ ∞ F T)
    (h2 : ContDiffOn ℝ ∞ G T) (h0 : ∀ u ∈ T, G u ≠ 0) : ContDiffOn ℝ ∞ (fun u => F u / G u) T := by
  simp only [div_eq_mul_inv]
  exact h.mul (h2.inv h0)

theorem LC.sv_smooth (hL : LC g p q V T Z) (i : Fin 3) : ContDiffOn ℝ ∞ (fun u => sv (g (Z u)) i) T := by
  have h := fun k => hL.hol (fun y hy => hL.d1 y hy k)
  fin_cases i
  · exact cd_im ((h 1).mul (cd_conj (h 2)))
  · exact cd_im ((h 2).mul (cd_conj (h 0)))
  · exact cd_im ((h 0).mul (cd_conj (h 1)))

theorem LC.cc_smooth (hL : LC g p q V T Z) : ContDiffOn ℝ ∞ (fun u => cc (g (Z u)) (p (Z u))) T := by
  have h := fun k => hL.hol (fun y hy => hL.d2 y hy k)
  have s := fun i => cd_of (hL.sv_smooth i)
  exact (((s 0).mul (h 0)).add ((s 1).mul (h 1))).add ((s 2).mul (h 2))

theorem LC.zj_smooth (hL : LC g p q V T Z) (j : Fin 2) :
    ContDiffOn ℝ ∞ (fun u => zj (g (Z u)) (p (Z u)) j) T := by
  have h := fun k => hL.hol (fun y hy => hL.d1 y hy k)
  exact cd_div ((h (ii j)).neg.mul (cd_of (hL.sv_smooth 2))) hL.cc_smooth fun u hu => hL.c _ (hL.hm u hu)

theorem LC.al_smooth (hL : LC g p q V T Z) (j : Fin 2) :
    ContDiffOn ℝ ∞ (fun u => al (g (Z u)) (p (Z u)) j) T := by
  have h := fun k => hL.hol (fun y hy => hL.d1 y hy k)
  have h2 := fun k => hL.hol (fun y hy => hL.d2 y hy k)
  exact (cd_im (cd_div ((((h 0).mul (h2 1)).sub ((h 1).mul (h2 0))).mul (cd_conj (h (ii j)))) hL.cc_smooth
    fun u hu => hL.c _ (hL.hm u hu))).neg

end smooth

/-- pure trace symbols -/
def Gs (α : Fin 2 → ℝ) (l i j : Fin 2) : ℝ := (if l = i then α j else 0) + (if l = j then α i else 0)

/-- smoothness of partial derivatives -/
theorem pa_smooth {f : Point 2 → ℝ} {T : Set (Point 2)} (hT : IsOpen T) (h : ContDiffOn ℝ ∞ f T) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun u => partialAt f u i) T := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ f) T := h.fderiv_of_isOpen hT (by simp)
  exact h1.clm_apply contDiffOn_const

/-- the Weyl form is recovered from the determinant -/
theorem weyl_form {G : Point 2 → Matrix (Fin 2) (Fin 2) ℝ} {A : Point 2 → Fin 2 → ℝ} {T : Set (Point 2)}
    (hT : IsOpen T) (hG : ∀ j k, ContDiffOn ℝ ∞ (fun u => G u j k) T) (hpd : ∀ u ∈ T, (G u).PosDef)
    (hA : ∀ j, ContDiffOn ℝ ∞ (fun u => A u j) T)
    (hw : ∀ u ∈ T, ∃ b : Fin 2 → ℝ, ∀ i j k, HasDerivAt (fun t => G (ln u i t) j k)
      (2 * (A u i + b i) * G u j k + A u j * G u i k + A u k * G u i j) 0) :
    ∃ β : Point 2 → Point 2, ContDiffOn ℝ ∞ β T ∧ ∀ u ∈ T, ∀ i j k,
      partialAt (fun v => G v j k) u i - ∑ l, (Gs (A u) l i j * G u l k + Gs (A u) l i k * G u j l) =
        2 * β u i * G u j k := by
  have hda : ∀ j k, ∀ u ∈ T, DifferentiableAt ℝ (fun u => G u j k) u := fun j k u hu =>
    ((hG j k u hu).contDiffAt (hT.mem_nhds hu)).differentiableAt (by simp)
  have hsym : ∀ u ∈ T, G u 1 0 = G u 0 1 := fun u hu => by
    have := (hpd u hu).1.apply 0 1
    simpa using this
  have hdet : ∀ u ∈ T, 0 < G u 0 0 * G u 1 1 - G u 0 1 * G u 1 0 := fun u hu => by
    have := (hpd u hu).det_pos
    rwa [Matrix.det_fin_two] at this
  have hDs : ContDiffOn ℝ ∞ (fun u => G u 0 0 * G u 1 1 - G u 0 1 * G u 1 0) T :=
    ((hG 0 0).mul (hG 1 1)).sub ((hG 0 1).mul (hG 1 0))
  refine ⟨fun u i => (partialAt (fun u => G u 0 0 * G u 1 1 - G u 0 1 * G u 1 0) u i /
    (G u 0 0 * G u 1 1 - G u 0 1 * G u 1 0) - 6 * A u i) / 4, ?_, ?_⟩
  · refine contDiffOn_pi.2 fun i => ?_
    exact (((pa_smooth hT hDs i).div hDs fun u hu => (hdet u hu).ne').sub (contDiffOn_const.mul (hA i))).div_const 4
  · intro u hu i j k
    obtain ⟨b, hb⟩ := hw u hu
    have e := hsym u hu
    have h1 : partialAt (fun u => G u 0 0 * G u 1 1 - G u 0 1 * G u 1 0) u i =
        (6 * A u i + 4 * b i) * (G u 0 0 * G u 1 1 - G u 0 1 * G u 1 0) := by
      refine pa_of (((hda 0 0 u hu).mul (hda 1 1 u hu)).sub ((hda 0 1 u hu).mul (hda 1 0 u hu))) ?_
      refine (((hb i 0 0).mul (hb i 1 1)).sub ((hb i 0 1).mul (hb i 1 0))).congr_deriv ?_
      simp only [ln_zero]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, e] <;> ring
    have h2 := (hdet u hu).ne'
    simp only
    rw [h1, mul_div_assoc, div_self h2, pa_of (hda j k u hu) (hb i j k)]
    simp only [Gs, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [e] <;> ring

/-- a parallel metric forces symmetry of the derivatives -/
theorem nonriem {G : Point 2 → Matrix (Fin 2) (Fin 2) ℝ} {A : Point 2 → Fin 2 → ℝ} {T : Set (Point 2)}
    (hT : IsOpen T) (hG : ∀ j k, ContDiffOn ℝ ∞ (fun u => G u j k) T) (hpd : ∀ u ∈ T, (G u).PosDef)
    (hw : ∀ u ∈ T, ∀ i j k, partialAt (fun v => G v j k) u i -
      ∑ l, (Gs (A u) l i j * G u l k + Gs (A u) l i k * G u j l) = 0)
    {u : Point 2} (hu : u ∈ T) {A' : Fin 2 → Fin 2 → ℝ}
    (hA : ∀ i j, HasDerivAt (fun t => A (ln u i t) j) (A' i j) 0) : A' 0 1 = A' 1 0 := by
  have hda : ∀ j k, ∀ u ∈ T, DifferentiableAt ℝ (fun u => G u j k) u := fun j k u hu =>
    ((hG j k u hu).contDiffAt (hT.mem_nhds hu)).differentiableAt (by simp)
  have hsym : ∀ u ∈ T, G u 1 0 = G u 0 1 := fun u hu => by
    have := (hpd u hu).1.apply 0 1
    simpa using this
  have hdet : ∀ u ∈ T, 0 < G u 0 0 * G u 1 1 - G u 0 1 * G u 1 0 := fun u hu => by
    have := (hpd u hu).det_pos
    rwa [Matrix.det_fin_two] at this
  set Δ : Point 2 → ℝ := fun u => G u 0 0 * G u 1 1 - G u 0 1 * G u 1 0 with hΔ
  have hDs : ContDiffOn ℝ ∞ Δ T := ((hG 0 0).mul (hG 1 1)).sub ((hG 0 1).mul (hG 1 0))
  have hDd : ∀ u ∈ T, DifferentiableAt ℝ Δ u := fun u hu =>
    ((hDs u hu).contDiffAt (hT.mem_nhds hu)).differentiableAt (by simp)
  have h1 : ∀ u ∈ T, ∀ i, partialAt Δ u i = 6 * A u i * Δ u := by
    intro u hu i
    have hb := fun i j k => of_pa i (hda j k u hu)
    have e := hsym u hu
    refine pa_of (hDd u hu) ?_
    refine (((hb i 0 0).mul (hb i 1 1)).sub ((hb i 0 1).mul (hb i 1 0))).congr_deriv ?_
    have w := fun j k => hw u hu i j k
    simp only [Gs, Fin.sum_univ_two] at w
    have w00 := w 0 0
    have w01 := w 0 1
    have w10 := w 1 0
    have w11 := w 1 1
    simp only [ln_zero, hΔ]
    rw [sub_eq_zero] at w00 w01 w10 w11
    rw [w00, w01, w10, w11]
    fin_cases i <;> simp [e] <;> ring
  have hs : IsSymmSndFDerivAt ℝ Δ u := by
    refine ((hDs u hu).contDiffAt (hT.mem_nhds hu)).isSymmSndFDerivAt ?_
    rw [minSmoothness_of_isRCLikeNormedField]
    first | exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤) | simp | norm_num | exact ENat.LEInfty.out
  have hdd : DifferentiableAt ℝ (fderiv ℝ Δ) u := by
    have : ContDiffOn ℝ ∞ (fderiv ℝ Δ) T := hDs.fderiv_of_isOpen hT (by simp)
    exact ((this u hu).contDiffAt (hT.mem_nhds hu)).differentiableAt (by simp)
  have h2 : ∀ i j, fderiv ℝ (fderiv ℝ Δ) u (Pi.single i 1) (Pi.single j 1) =
      6 * A' i j * Δ u + 36 * A u i * A u j * Δ u := by
    intro i j
    have a1 : HasDerivAt (fun t => fderiv ℝ Δ (ln u i t)) (fderiv ℝ (fderiv ℝ Δ) u (Pi.single i 1)) 0 :=
      hdd.hasFDerivAt.hasLineDerivAt (Pi.single i 1)
    have a2 := a1.clm_apply (hasDerivAt_const (0 : ℝ) (Pi.single j (1 : ℝ) : Point 2))
    have a3 : (fun t => fderiv ℝ Δ (ln u i t) (Pi.single j 1)) =ᶠ[𝓝 0]
        fun t => 6 * A (ln u i t) j * Δ (ln u i t) := by
      filter_upwards [ln_ev hT hu i] with t ht using h1 _ ht j
    have a4 := ((hA i j).const_mul 6).mul (of_pa i (hDd u hu))
    have a5 := a2.unique (a4.congr_of_eventuallyEq a3)
    simp only [ln_zero, map_zero, add_zero] at a5
    rw [a5, h1 u hu]; ring
  have h3 := hs (Pi.single 0 1) (Pi.single 1 1)
  rw [h2, h2] at h3
  have h4 : 0 < Δ u := hdet u hu
  have : (A' 0 1 - A' 1 0) * Δ u = 0 := by linarith
  have := (mul_eq_zero.1 this).resolve_right h4.ne'
  linarith

end OX
end M_G3

section M_G4
open Complex Filter Topology
open scoped ContDiff
namespace OX
open OMA.S_mo_315246

/-- interface between the surface and the holomorphic data -/
structure Geo {M ι : Type} [TopologicalSpace M] (Ψ : ι → ℂ → M) (D : Set ℂ) (f f1 f2 : ℂ → Fin 3 → ℂ) :
    Prop where
  hD : IsOpen D
  d1 : ∀ y ∈ D, ∀ k, HasDerivAt (fun y => f y k) (f1 y k) y
  d2 : ∀ y ∈ D, ∀ k, HasDerivAt (fun y => f1 y k) (f2 y k) y
  loc : ∀ i, ∀ y ∈ D, ∃ e : OpenPartialHomeomorph ℂ M, y ∈ e.source ∧ e.source ⊆ D ∧
    ∀ z ∈ e.source, e z = Ψ i z
  tr : ∀ i j y1 y2, y1 ∈ D → y2 ∈ D → Ψ i y1 = Ψ j y2 →
    ∃ (φ φ1 h h1 : ℂ → ℂ) (Q : Matrix (Fin 3) (Fin 3) ℝ), Q.det ≠ 0 ∧ φ y1 = y2 ∧
      ∀ᶠ y in 𝓝 y1, Ψ j (φ y) = Ψ i y ∧ h y ≠ 0 ∧ φ1 y ≠ 0 ∧ HasDerivAt φ (φ1 y) y ∧
        HasDerivAt h (h1 y) y ∧ (∀ k, f (φ y) k = h y * ap Q (f y) k) ∧ h y ^ 3 * Q.det = φ1 y ^ 3

/-- the affine coordinate -/
noncomputable def Uc (g : Fin 3 → ℂ) : Fin 2 → ℝ := ![sv g 0 / sv g 2, sv g 1 / sv g 2]

theorem Uc_cd {g : Fin 3 → ℂ} (h : sv g 2 ≠ 0) : Cd g (Uc g) := by
  constructor <;> simp [Uc, h]

theorem cd_Uc {g : Fin 3 → ℂ} {u : Fin 2 → ℝ} (h : sv g 2 ≠ 0) (hu : Cd g u) : Uc g = u := by
  funext k
  fin_cases k
  · simp [Uc, hu.1, h]
  · simp [Uc, hu.2, h]

theorem exQ {g p : Fin 3 → ℂ} (h : cc g p ≠ 0) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.det ≠ 0 ∧ 0 < sv (ap Q g) 2 := by
  by_cases h2 : sv g 2 = 0
  · by_cases h1 : sv g 1 = 0
    · have h0 : sv g 0 ≠ 0 := by
        intro h0; apply h; unfold cc; rw [h0, h1, h2]; simp
      rcases lt_or_gt_of_ne h0 with hl | hl
      · refine ⟨!![0, 0, 1; 0, 1, 0; 1, 0, 0], by simp [Matrix.det_fin_three], ?_⟩
        rw [sv_ap]; simp [cf20, cf21, cf22]; exact hl
      · refine ⟨!![0, 1, 0; 0, 0, 1; 1, 0, 0], by simp [Matrix.det_fin_three], ?_⟩
        rw [sv_ap]; simp [cf20, cf21, cf22]; exact hl
    · rcases lt_or_gt_of_ne h1 with hl | hl
      · refine ⟨!![1, 0, 0; 0, 0, 1; 0, 1, 0], by simp [Matrix.det_fin_three], ?_⟩
        rw [sv_ap]; simp [cf20, cf21, cf22]; exact hl
      · refine ⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0], by simp [Matrix.det_fin_three], ?_⟩
        rw [sv_ap]; simp [cf20, cf21, cf22]; exact hl
  · rcases lt_or_gt_of_ne h2 with hl | hl
    · refine ⟨!![0, 1, 0; 1, 0, 0; 0, 0, 1], by simp [Matrix.det_fin_three], ?_⟩
      rw [sv_ap]; simp [cf20, cf21, cf22]; exact hl
    · exact ⟨1, by simp, by rw [ap_one]; exact hl⟩

section chart
variable {f f1 f2 : ℂ → Fin 3 → ℂ} {D : Set ℂ}

theorem ap_d {F : ℂ → Fin 3 → ℂ} {F' : Fin 3 → ℂ} {y : ℂ} (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (h : ∀ k, HasDerivAt (fun y => F y k) (F' k) y) (k : Fin 3) :
    HasDerivAt (fun y => ap Q (F y) k) (ap Q F' k) y :=
  (((h 0).const_mul _).add ((h 1).const_mul _)).add ((h 2).const_mul _)

/-- the good open set -/
def Vs (f f1 : ℂ → Fin 3 → ℂ) (D : Set ℂ) (Q : Matrix (Fin 3) (Fin 3) ℝ) : Set ℂ :=
  {y | y ∈ D ∧ 0 < sv (ap Q (f y)) 2 ∧ cc (ap Q (f y)) (ap Q (f1 y)) ≠ 0}

theorem smg {F F' : ℂ → ℂ} (hD : IsOpen D) (h : ∀ y ∈ D, HasDerivAt F (F' y) y) : ContDiffOn ℝ ∞ F D := by
  have h1 : DifferentiableOn ℂ F D := fun y hy => (h y hy).differentiableAt.differentiableWithinAt
  have h2 : ContDiffOn ℂ ∞ F D := h1.contDiffOn hD
  exact h2.restrict_scalars ℝ

theorem sv_sm (hD : IsOpen D) (d1 : ∀ y ∈ D, ∀ k, HasDerivAt (fun y => f y k) (f1 y k) y)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : ContDiffOn ℝ ∞ (fun y => sv (ap Q (f y)) i) D := by
  have h := fun k => smg hD (fun y hy => ap_d Q (d1 y hy) k)
  have c : ∀ {F : ℂ → ℂ}, ContDiffOn ℝ ∞ F D → ContDiffOn ℝ ∞ (fun u => (starRingEnd ℂ) (F u)) D :=
    fun h => conjCLE.contDiff.comp_contDiffOn h
  have m : ∀ {F : ℂ → ℂ}, ContDiffOn ℝ ∞ F D → ContDiffOn ℝ ∞ (fun u => (F u).im) D :=
    fun h => imCLM.contDiff.comp_contDiffOn h
  fin_cases i
  · exact m ((h 1).mul (c (h 2)))
  · exact m ((h 2).mul (c (h 0)))
  · exact m ((h 0).mul (c (h 1)))

theorem Vs_open (hD : IsOpen D) (d1 : ∀ y ∈ D, ∀ k, HasDerivAt (fun y => f y k) (f1 y k) y)
    (d2 : ∀ y ∈ D, ∀ k, HasDerivAt (fun y => f1 y k) (f2 y k) y) (Q : Matrix (Fin 3) (Fin 3) ℝ) :
    IsOpen (Vs f f1 D Q) := by
  have s := fun i => (sv_sm hD d1 Q i).continuousOn
  have h2 := fun k => (smg hD (fun y hy => ap_d Q (d2 y hy) k)).continuousOn
  have hc : ContinuousOn (fun y => cc (ap Q (f y)) (ap Q (f1 y))) D := by
    have s' := fun i => continuous_ofReal.comp_continuousOn (s i)
    exact (((s' 0).mul (h2 0)).add ((s' 1).mul (h2 1))).add ((s' 2).mul (h2 2))
  have a := (s 2).isOpen_inter_preimage hD (isOpen_Ioi (a := (0 : ℝ)))
  have b := hc.isOpen_inter_preimage hD (isOpen_compl_singleton (x := (0 : ℂ)))
  convert a.inter b using 1
  ext y
  simp only [Vs, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_compl_iff,
    Set.mem_singleton_iff]
  tauto

theorem Uc_sm (hD : IsOpen D) (d1 : ∀ y ∈ D, ∀ k, HasDerivAt (fun y => f y k) (f1 y k) y)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) {y : ℂ} (hy : y ∈ Vs f f1 D Q) :
    ContDiffAt ℝ ∞ (fun y => Uc (ap Q (f y))) y := by
  have s := fun i => (sv_sm hD d1 Q i y hy.1).contDiffAt (hD.mem_nhds hy.1)
  refine contDiffAt_pi.2 fun k => ?_
  fin_cases k
  · exact (s 0).div (s 2) hy.2.1.ne'
  · exact (s 1).div (s 2) hy.2.1.ne'

theorem Uc_eq (hD : IsOpen D) (d1 : ∀ y ∈ D, ∀ k, HasDerivAt (fun y => f y k) (f1 y k) y)
    (d2 : ∀ y ∈ D, ∀ k, HasDerivAt (fun y => f1 y k) (f2 y k) y)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) {y : ℂ} (hy : y ∈ Vs f f1 D Q) :
    ∃ E : ℂ ≃L[ℝ] (Fin 2 → ℝ), HasFDerivAt (fun y => Uc (ap Q (f y))) (E : ℂ →L[ℝ] (Fin 2 → ℝ)) y := by
  have hd := ((Uc_sm hD d1 Q hy).differentiableAt (by simp)).hasFDerivAt
  set A := fderiv ℝ (fun y => Uc (ap Q (f y))) y with hA
  have hinj : Function.Injective A.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv' : A v = 0 := hv
    have hg : HasDerivAt (fun t : ℝ => y + (t : ℂ) * v) v 0 := by
      have := ((ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const v).const_add y
      simpa using this
    have e0 : y + ((0 : ℝ) : ℂ) * v = y := by simp
    have a : ∀ k, HasDerivAt (fun t : ℝ => ap Q (f (y + (t : ℂ) * v)) k) (ap Q (f1 y) k * v) 0 := fun k => by
      have h1 := ap_d Q (d1 y hy.1) k
      rw [← e0] at h1
      have := HasDerivAt.comp (h := fun t : ℝ => y + (t : ℂ) * v) (h₂ := fun y => ap Q (f y) k) 0 h1 hg
      rw [e0] at this
      exact this
    have b : ∀ k, HasDerivAt (fun t : ℝ => ((Uc (ap Q (f (y + (t : ℂ) * v))) k : ℝ) : ℂ)) 0 0 := fun k => by
      have h1 : HasFDerivAt (fun y => Uc (ap Q (f y))) A (y + ((0 : ℝ) : ℂ) * v) := by rw [e0]; exact hd
      have h2 := h1.comp_hasDerivAt (0 : ℝ) hg
      have h3 := (hasDerivAt_pi.1 h2 k).ofReal_comp
      rw [hv'] at h3
      simpa using h3
    have h1 := (((a 0).mul (b 0)).add ((a 1).mul (b 1))).add (a 2)
    have hc : Continuous fun t : ℝ => y + (t : ℂ) * v := by fun_prop
    have hV := Vs_open hD d1 d2 Q
    have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), y + (t : ℂ) * v ∈ Vs f f1 D Q := by
      apply hc.continuousAt.preimage_mem_nhds
      rw [e0]; exact hV.mem_nhds hy
    have h2 : (fun t : ℝ => ap Q (f (y + (t : ℂ) * v)) 0 * ((Uc (ap Q (f (y + (t : ℂ) * v))) 0 : ℝ) : ℂ) +
        ap Q (f (y + (t : ℂ) * v)) 1 * ((Uc (ap Q (f (y + (t : ℂ) * v))) 1 : ℝ) : ℂ) +
        ap Q (f (y + (t : ℂ) * v)) 2) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hev] with t ht
      rw [(Uc_cd ht.2.1.ne').orth ht.2.1.ne']; ring
    have h3 := h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq h2)
    simp only [e0] at h3
    have h4 := hy.2.2
    rw [cc_eq (Uc_cd hy.2.1.ne')] at h4
    have h5 := right_ne_zero_of_mul h4
    have h6 : (ap Q (f1 y) 0 * ((Uc (ap Q (f y)) 0 : ℝ) : ℂ) + ap Q (f1 y) 1 * ((Uc (ap Q (f y)) 1 : ℝ) : ℂ) +
        ap Q (f1 y) 2) * v = 0 := by linear_combination h3
    exact (mul_eq_zero.1 h6).resolve_left h5
  have hdim : Module.finrank ℝ ℂ = Module.finrank ℝ (Fin 2 → ℝ) := by
    rw [Complex.finrank_real_complex, Module.finrank_fin_fun]
  refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq A.toLinearMap hinj hdim).toContinuousLinearEquiv, ?_⟩
  exact hd.congr_fderiv (ContinuousLinearMap.ext fun v => rfl)

/-- a chart around a point -/
structure Ch {M ι : Type} [TopologicalSpace M] (Ψ : ι → ℂ → M) (D : Set ℂ) (f f1 f2 : ℂ → Fin 3 → ℂ)
    (x : M) (i : ι) (y : ℂ) (c : OpenPartialHomeomorph M (Point 2)) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (Z : Point 2 → ℂ) : Prop where
  mem : x ∈ c.source
  dQ : Q.det ≠ 0
  lc : LC (fun y => ap Q (f y)) (fun y => ap Q (f1 y)) (fun y => ap Q (f2 y)) (Vs f f1 D Q) c.target Z
  e1 : ∀ u ∈ c.target, c.symm u = Ψ i (Z u)
  e2 : ∀ u ∈ c.target, ∀ᶠ y in 𝓝 (Z u), c (Ψ i y) = Uc (ap Q (f y))
  z0 : Z (c x) = y

theorem exCh {M ι : Type} [TopologicalSpace M] {Ψ : ι → ℂ → M} (H : Geo Ψ D f f1 f2) (i : ι) {y : ℂ}
    (hy : y ∈ D) (hc : cc (f y) (f1 y) ≠ 0) : ∃ c Q Z, Ch Ψ D f f1 f2 (Ψ i y) i y c Q Z := by
  obtain ⟨Q, hQ, hp⟩ := exQ hc
  have hyV : y ∈ Vs f f1 D Q := by
    refine ⟨hy, hp, ?_⟩
    rw [cc_ap]
    exact mul_ne_zero (by exact_mod_cast hQ) hc
  obtain ⟨e, he, heD, hee⟩ := H.loc i y hy
  obtain ⟨E, hE⟩ := Uc_eq H.hD H.d1 H.d2 Q hyV
  have hV := Vs_open H.hD H.d1 H.d2 Q
  set U0 := (Uc_sm H.hD H.d1 Q hyV).toOpenPartialHomeomorph (fun y => Uc (ap Q (f y))) hE (by simp) with hU0
  have hU0c : ∀ z, U0 z = Uc (ap Q (f z)) := fun z => rfl
  have hyU : y ∈ U0.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ hE (by simp)
  set U := U0.restrOpen (Vs f f1 D Q ∩ e.source) (hV.inter e.open_source) with hU
  have hUs : U.source = U0.source ∩ (Vs f f1 D Q ∩ e.source) := U0.restrOpen_source _ _
  have hUc : ∀ z, U z = Uc (ap Q (f z)) := fun z => rfl
  have hyUs : y ∈ U.source := by rw [hUs]; exact ⟨hyU, hyV, he⟩
  set c := e.symm.trans U with hcd
  have ht : c.target ⊆ U.target := by
    intro u hu
    rw [hcd, OpenPartialHomeomorph.trans_target] at hu
    exact hu.1
  have hs : ∀ u ∈ c.target, U.symm u ∈ U.source := fun u hu => U.map_target (ht hu)
  have hx : Ψ i y ∈ c.source := by
    rw [hcd, OpenPartialHomeomorph.trans_source, ← hee y he]
    refine ⟨e.map_source he, ?_⟩
    simp only [Set.mem_preimage]
    rw [e.left_inv he]; exact hyUs
  refine ⟨c, Q, U.symm, hx, hQ, ⟨hV, c.open_target, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro u hu
    have h1 := hs u hu
    have h2 : U.symm u ∈ Vs f f1 D Q := by rw [hUs] at h1; exact h1.2.1
    obtain ⟨E', hE'⟩ := Uc_eq H.hD H.d1 H.d2 Q h2
    exact (U.contDiffAt_symm (ht hu) hE' (Uc_sm H.hD H.d1 Q h2)).contDiffWithinAt
  · intro u hu
    have h1 := hs u hu
    rw [hUs] at h1; exact h1.2.1
  · exact fun y hy k => ap_d Q (H.d1 y hy.1) k
  · exact fun y hy k => ap_d Q (H.d2 y hy.1) k
  · exact fun y hy => hy.2.1.ne'
  · exact fun y hy => hy.2.2
  · intro u hu
    have h1 := hs u hu
    rw [hUs] at h1
    have h2 := U.right_inv (ht hu)
    rw [hUc] at h2
    have h3 := Uc_cd h1.2.1.2.1.ne'
    rw [h2] at h3; exact h3
  · intro u hu
    have h1 := hs u hu
    rw [hUs] at h1
    rw [← hee _ h1.2.2]; rfl
  · intro u hu
    filter_upwards [U.open_source.mem_nhds (hs u hu)] with z hz
    have hz' := hz
    rw [hUs] at hz'
    rw [← hee _ hz'.2.2]
    show U (e.symm (e z)) = _
    rw [e.left_inv hz'.2.2]; rfl
  · rw [← hee y he]
    show U.symm (U (e.symm (e y))) = y
    rw [e.left_inv he, U.left_inv hyUs]

end chart
end OX
end M_G4

section M_G5
open Complex Filter Topology
open scoped ContDiff
namespace OX
open OMA.S_mo_315246

theorem Wr_ap (P : Matrix (Fin 3) (Fin 3) ℝ) (g p q : Fin 3 → ℂ) :
    LC.Wr (ap P g) (ap P p) (ap P q) = P.det * LC.Wr g p q := by
  simp only [LC.Wr, ap, Matrix.det_fin_three]
  push_cast; ring

section trans
variable {M ι : Type} [TopologicalSpace M] {Ψ : ι → ℂ → M} {f f1 f2 : ℂ → Fin 3 → ℂ} {D : Set ℂ}

theorem trans_ch (H : Geo Ψ D f f1 f2) {xa xb : M} {ia ib : ι} {ya yb : ℂ}
    {a b : OpenPartialHomeomorph M (Point 2)} {Qa Qb : Matrix (Fin 3) (Fin 3) ℝ} {Za Zb : Point 2 → ℂ}
    (Ca : Ch Ψ D f f1 f2 xa ia ya a Qa Za) (Cb : Ch Ψ D f f1 f2 xb ib yb b Qb Zb) {x : M}
    (ha : x ∈ a.source) (hb : x ∈ b.source) :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (h h' φ : ℂ),
      Tr P h h' φ (ap Qa (f (Za (a x)))) (ap Qa (f1 (Za (a x)))) (ap Qb (f (Zb (b x)))) (ap Qb (f1 (Zb (b x)))) ∧
      0 < Dn (cof P) (a x) ∧ (fun v => b (a.symm v)) =ᶠ[𝓝 (a x)] Fm (cof P) ∧
      ‖cc (f (Zb (b x))) (f1 (Zb (b x)))‖ = ‖φ‖ ^ 2 * ‖cc (f (Za (a x))) (f1 (Za (a x)))‖ := by
  set u := a x with hu
  set w := b x with hw
  have hut : u ∈ a.target := a.map_source ha
  have hwt : w ∈ b.target := b.map_source hb
  set y1 := Za u with hy1
  set y2 := Zb w with hy2
  have hV1 : y1 ∈ Vs f f1 D Qa := Ca.lc.hm u hut
  have hV2 : y2 ∈ Vs f f1 D Qb := Cb.lc.hm w hwt
  have hx1 : Ψ ia y1 = x := by rw [hy1, ← Ca.e1 u hut, hu, a.left_inv ha]
  have hx2 : Ψ ib y2 = x := by rw [hy2, ← Cb.e1 w hwt, hw, b.left_inv hb]
  obtain ⟨φ, φ1, h, h1, Q, hQ, hφ, hev⟩ := H.tr ia ib y1 y2 hV1.1 hV2.1 (hx1.trans hx2.symm)
  have h0 := hev.self_of_nhds
  obtain ⟨-, q1, q2, q3, q4, q5, q6⟩ := h0
  set P := Qb * Q * Qa⁻¹ with hP
  have hdu : IsUnit Qa.det := isUnit_iff_ne_zero.2 Ca.dQ
  have hPa : P * Qa = Qb * Q := by rw [hP, mul_assoc, Matrix.nonsing_inv_mul _ hdu, mul_one]
  have hPd : P.det ≠ 0 := by
    have : P.det * Qa.det = Qb.det * Q.det := by rw [← Matrix.det_mul, hPa, Matrix.det_mul]
    intro h; rw [h, zero_mul] at this
    exact mul_ne_zero Cb.dQ hQ this.symm
  have hgb : ∀ᶠ y in 𝓝 y1, ∀ k, ap Qb (f (φ y)) k = h y * ap P (ap Qa (f y)) k := by
    filter_upwards [hev] with y hy k
    obtain ⟨-, -, -, -, -, hy5, -⟩ := hy
    rw [← ap_mul, hPa, ap_mul]
    simp only [ap, hy5]; ring
  have dgen : ∀ (R : Matrix (Fin 3) (Fin 3) ℝ) (F G F' G' : ℂ → Fin 3 → ℂ)
      (hF : ∀ k, HasDerivAt (fun y => F y k) (F' y1 k) y1) (hG : ∀ k, HasDerivAt (fun y => G y k) (G' y2 k) y2)
      (hh : ∀ᶠ y in 𝓝 y1, ∀ k, G (φ y) k = h y * ap R (F y) k),
      (fun k => φ1 y1 * G' y2 k) = fun k => h1 y1 * ap R (F y1) k + h y1 * ap R (F' y1) k := by
    intro R F G F' G' hF hG hh
    funext k
    have hG' : HasDerivAt (fun y => G y k) (G' y2 k) (φ y1) := by rw [hφ]; exact hG k
    have a1 := HasDerivAt.comp (h := φ) (h₂ := fun y => G y k) y1 hG' q3
    have a2 := q4.mul (ap_d R hF k)
    have a3 := a1.unique (a2.congr_of_eventuallyEq (hh.mono fun y hy => hy k))
    rw [mul_comm, a3]
  have T1 : Tr P (h y1) (h1 y1) (φ1 y1) (ap Qa (f y1)) (ap Qa (f1 y1)) (ap Qb (f y2)) (ap Qb (f1 y2)) := by
    refine ⟨q1, q2, hPd, ?_, ?_⟩
    · funext k; have := hgb.self_of_nhds k; rwa [hφ] at this
    · exact dgen P (fun y => ap Qa (f y)) (fun y => ap Qb (f y)) (fun y => ap Qa (f1 y)) (fun y => ap Qb (f1 y))
        (fun k => ap_d Qa (H.d1 y1 hV1.1) k) (fun k => ap_d Qb (H.d1 y2 hV2.1) k) hgb
  have T2 : Tr Q (h y1) (h1 y1) (φ1 y1) (f y1) (f1 y1) (f y2) (f1 y2) := by
    refine ⟨q1, q2, hQ, ?_, ?_⟩
    · funext k; have := q5 k; rwa [hφ] at this
    · exact dgen Q f f f1 f1 (H.d1 y1 hV1.1) (H.d1 y2 hV2.1) (hev.mono fun y hy => hy.2.2.2.2.2.1)
  have hcd := Ca.lc.cd u hut
  have hDpos : 0 < Dn (cof P) u := by
    have e := T1.dn hcd
    have p1 := hV1.2.1
    have p2 := hV2.2.1
    have p3 : 0 < normSq (h y1) := normSq_pos.2 q1
    rw [e] at p2
    exact pos_of_mul_pos_right p2 (mul_pos p3 p1).le
  refine ⟨P, h y1, h1 y1, φ1 y1, T1, hDpos, ?_, ?_⟩
  · have hZc : ContinuousAt Za u := (Ca.lc.Zdiff hut).continuousAt
    have hφc : ContinuousAt φ y1 := q3.continuousAt
    have t1 := hZc.eventually hev
    have t2 := hZc.eventually hgb
    have hcomp : ContinuousAt (fun v => φ (Za v)) u := ContinuousAt.comp (g := φ) hφc hZc
    have hv : φ (Za u) = y2 := hφ
    have t3 : ∀ᶠ v in 𝓝 u, b (Ψ ib (φ (Za v))) = Uc (ap Qb (f (φ (Za v)))) := by
      have := Cb.e2 w hwt
      rw [← hy2, ← hv] at this
      exact hcomp.eventually this
    filter_upwards [t1, t2, t3, a.open_target.mem_nhds hut, Dn_ev hDpos.ne'] with v v1 v2 v3 v4 v5
    rw [Ca.e1 v v4, ← v1.1, v3]
    have hc' := Ca.lc.cd v v4
    have hs := Ca.lc.s2 _ (Ca.lc.hm v v4)
    have hn : normSq (h (Za v)) ≠ 0 := by simpa using v1.2.1
    have e : ap Qb (f (φ (Za v))) = fun k => h (Za v) * ap P (ap Qa (f (Za v))) k := funext v2
    have s : ∀ i, sv (ap Qb (f (φ (Za v)))) i = normSq (h (Za v)) * ((cof P i 0 * v 0 + cof P i 1 * v 1 + cof P i 2) *
        sv (ap Qa (f (Za v))) 2) := by
      intro i
      rw [e, sv_smul, sv_ap, hc'.1, hc'.2]; ring
    have s2 : sv (ap Qb (f (φ (Za v)))) 2 ≠ 0 := by
      rw [s]; exact mul_ne_zero hn (mul_ne_zero v5 hs)
    refine cd_Uc s2 ⟨?_, ?_⟩
    · rw [s 0, s 2, Fm, ii0, div_mul_eq_mul_div, eq_div_iff v5, Dn]; ring
    · rw [s 1, s 2, Fm, ii1, div_mul_eq_mul_div, eq_div_iff v5, Dn]; ring
  · have e := congrArg norm T2.cc
    have e2 := congrArg norm q6
    simp only [norm_mul, norm_pow, norm_real, Complex.norm_real] at e e2
    have hns : ‖normSq (h y1)‖ = ‖h y1‖ ^ 2 := by
      rw [Real.norm_of_nonneg (normSq_nonneg _), normSq_eq_norm_sq]
    rw [hns] at e
    have hφn : ‖φ1 y1‖ ≠ 0 := by simpa using q2
    apply mul_left_cancel₀ hφn
    rw [e]
    linear_combination ‖cc (f y1) (f1 y1)‖ * e2

end trans

/-- the metric -/
noncomputable def Gm (ρ : ℝ) (g p : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun j k => ρ * (zj g p j * (starRingEnd ℂ) (zj g p k)).re

theorem Gm_pd {ρ : ℝ} (hρ : 0 < ρ) {g p : Fin 3 → ℂ} (h2 : sv g 2 ≠ 0) (hc : cc g p ≠ 0) :
    (Gm ρ g p).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    simp only [Gm, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    congr 1
    simp only [mul_re, conj_re, conj_im]; ring
  · intro x hx
    have e : star x ⬝ᵥ (Gm ρ g p).mulVec x = ρ * normSq (x 0 * zj g p 0 + x 1 * zj g p 1) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Gm, Matrix.of_apply, star_trivial, Pi.star_apply,
        normSq_apply, mul_re, mul_im, conj_re, conj_im, add_re, add_im, ofReal_re, ofReal_im]
      ring
    rw [e]
    refine mul_pos hρ (normSq_pos.2 fun h0 => hx ?_)
    have hs : (sv g 2 : ℂ) ≠ 0 := by exact_mod_cast h2
    have h1 : x 0 * g 0 + x 1 * g 1 = 0 := by
      unfold zj at h0
      rw [ii0, ii1] at h0
      field_simp at h0
      have : (x 0 * g 0 + x 1 * g 1) * -(sv g 2 : ℂ) = 0 := by linear_combination h0
      exact (mul_eq_zero.1 this).resolve_right (neg_ne_zero.2 hs)
    have r1 := congrArg re h1
    have r2 := congrArg im h1
    simp at r1 r2
    have hsv : sv g 2 = (g 0).im * (g 1).re - (g 0).re * (g 1).im := by simp [sv]; ring
    have x0 : x 0 * sv g 2 = 0 := by rw [hsv]; linear_combination (g 1).re * r2 - (g 1).im * r1
    have x1 : x 1 * sv g 2 = 0 := by rw [hsv]; linear_combination (g 0).im * r1 - (g 0).re * r2
    funext k
    fin_cases k
    · exact (mul_eq_zero.1 x0).resolve_right h2
    · exact (mul_eq_zero.1 x1).resolve_right h2

end OX
end M_G5

section M_G6
open Complex Filter Topology
open scoped ContDiff
namespace OX
open OMA.S_mo_315246

theorem geo {M ι : Type} [TopologicalSpace M] {Ψ : ι → ℂ → M} {f f1 f2 : ℂ → Fin 3 → ℂ} {D : Set ℂ}
    (H : Geo Ψ D f f1 f2) (sel : M → ι × ℂ)
    (hs : ∀ x, (sel x).2 ∈ D ∧ cc (f (sel x).2) (f1 (sel x).2) ≠ 0 ∧ Ψ (sel x).1 (sel x).2 = x) (x0 : M)
    (hx0 : (LC.Wr (f (sel x0).2) (f1 (sel x0).2) (f2 (sel x0).2) /
      cc (f (sel x0).2) (f1 (sel x0).2) ^ 3).re ≠ 0) :
    ∃ (A : Atlas 2 M) (Γ : Symbols M), Oriented A ∧ Straight A Γ ∧ Weyl A Γ ∧ ¬ Riemannian A Γ := by
  have hex : ∀ x, ∃ c Q Z, Ch Ψ D f f1 f2 x (sel x).1 (sel x).2 c Q Z := by
    intro x
    have := exCh H (sel x).1 (hs x).1 (hs x).2.1
    rwa [(hs x).2.2] at this
  choose A Q Z C using hex
  set ga : M → Point 2 → Fin 3 → ℂ := fun a u => ap (Q a) (f (Z a u)) with hga
  set pa : M → Point 2 → Fin 3 → ℂ := fun a u => ap (Q a) (f1 (Z a u)) with hpa
  set α : M → Point 2 → Fin 2 → ℝ := fun a u => al (ga a u) (pa a u) with hα
  set ρ : ℂ → ℝ := fun y => ‖cc (f y) (f1 y)‖⁻¹ with hρ
  set G : M → Coefficients 2 := fun a u => Gm (ρ (Z a u)) (ga a u) (pa a u) with hG
  have hV : ∀ a, ∀ u ∈ (A a).target, Z a u ∈ Vs f f1 D (Q a) := fun a u hu => (C a).lc.hm u hu
  have hcf : ∀ a, ∀ y ∈ Vs f f1 D (Q a), cc (f y) (f1 y) ≠ 0 := by
    intro a y hy
    have := hy.2.2
    rw [cc_ap] at this
    exact right_ne_zero_of_mul this
  have hρd : ∀ a, ∀ y ∈ Vs f f1 D (Q a), DifferentiableAt ℝ ρ y ∧ 0 < ρ y := by
    intro a y hy
    have h0 := hcf a y hy
    refine ⟨?_, inv_pos.2 (norm_pos_iff.2 h0)⟩
    have s1 := fun i => ((sv_sm H.hD H.d1 1 i y hy.1).contDiffAt (H.hD.mem_nhds hy.1)).differentiableAt (by simp)
    have s2 := fun k => ((smg H.hD (fun y hy => H.d2 y hy k) y hy.1).contDiffAt (H.hD.mem_nhds hy.1)).differentiableAt (by simp)
    simp only [ap_one] at s1
    have hc : DifferentiableAt ℝ (fun y => cc (f y) (f1 y)) y := by
      have s3 := fun i => ofRealCLM.differentiableAt.comp y (s1 i)
      exact (((s3 0).mul (s2 0)).add ((s3 1).mul (s2 1))).add ((s3 2).mul (s2 2))
    exact (hc.norm ℝ h0).inv (norm_ne_zero_iff.2 h0)
  have hρs : ∀ a, ContDiffOn ℝ ∞ (fun u => ρ (Z a u)) (A a).target := by
    intro a
    have h1 := (C a).lc.cc_smooth
    have hq : (Q a).det ≠ 0 := (C a).dQ
    have e : ∀ u ∈ (A a).target, ρ (Z a u) = |(Q a).det| * ‖cc (ga a u) (pa a u)‖⁻¹ := by
      intro u hu
      simp only [hρ, hga, hpa, cc_ap, norm_mul, norm_real, Complex.norm_real, Real.norm_eq_abs]
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.2 hq), one_mul]
    refine ContDiffOn.congr ?_ e
    refine contDiffOn_const.mul (ContDiffOn.inv ?_ fun u hu => norm_ne_zero_iff.2 ((C a).lc.c _ (hV a u hu)))
    exact h1.norm ℝ fun u hu => (C a).lc.c _ (hV a u hu)
  have hGs : ∀ a j k, ContDiffOn ℝ ∞ (fun u => G a u j k) (A a).target := by
    intro a j k
    exact (hρs a).mul (cd_re (((C a).lc.zj_smooth j).mul (cd_conj ((C a).lc.zj_smooth k))))
  have hGp : ∀ a, ∀ u ∈ (A a).target, (G a u).PosDef := fun a u hu =>
    Gm_pd (hρd a _ (hV a u hu)).2 ((C a).lc.s2 _ (hV a u hu)) ((C a).lc.c _ (hV a u hu))
  refine ⟨A, fun a u => Gs (α a u), ⟨⟨fun a => (C a).mem, ?_⟩, ?_⟩, ⟨?_, ?_⟩, ⟨G, ⟨hGs, hGp, ?_⟩, ?_⟩, ?_⟩
  · intro a b x ha hb
    obtain ⟨P, h, h', φ, T, hD, he, -⟩ := trans_ch H (C a) (C b) ha hb
    exact (contDiffAt_pi.2 fun l => Fm_smooth hD.ne' l : ContDiffAt ℝ ∞ (Fm (cof P)) (A a x)).congr_of_eventuallyEq he
  · intro a b x ha hb
    obtain ⟨P, h, h', φ, T, hD, he, -⟩ := trans_ch H (C a) (C b) ha hb
    rw [he.fderiv_eq, Fm_det hD.ne', cof_det]
    exact div_pos (by have := T.hP; positivity) (by positivity)
  · intro a
    exact ⟨α a, contDiffOn_pi.2 fun j => (C a).lc.al_smooth j, fun u hu l i j => rfl⟩
  · intro a b x ha hb
    obtain ⟨P, h, h', φ, T, hD, he, -⟩ := trans_ch H (C a) (C b) ha hb
    have hut : A a x ∈ (A a).target := (A a).map_source ha
    intro F J u l i j
    have hFk : ∀ k, (fun v => F v k) =ᶠ[𝓝 u] fun v => Fm (cof P) v k := fun k => he.mono fun v hv => congrFun hv k
    have hJ : ∀ k i, (fun v => J v k i) =ᶠ[𝓝 u] fun v => Jc (cof P) v k i := by
      intro k i
      filter_upwards [(hFk k).eventuallyEq_nhds, Dn_ev hD.ne'] with v hv hd
      exact (pa_congr hv i).trans (pa_Fm hd k i)
    have hJu : ∀ k i, J u k i = Jc (cof P) u k i := fun k i => (hJ k i).self_of_nhds
    have hFu : F u = A b x := by show A b ((A a).symm (A a x)) = _; rw [(A a).left_inv ha]
    rw [pa_congr (hJ l j) i, pa_Jc hD.ne', hFu]
    simp only [hJu]
    have a1 := fun j => T.al ((C a).lc.cd _ hut) ((C a).lc.s2 _ (hV a _ hut)) hD.ne' ((C a).lc.c _ (hV a _ hut)) j
    have a1i := a1 i
    have a1j := a1 j
    have hDu : Dn (cof P) u ≠ 0 := hD.ne'
    simp only [Gs, Fin.sum_univ_two, hα, hga, hpa]
    have e : ∀ X Y : Fin 2 → ℝ, ∀ x0 x1 : ℝ, True := fun _ _ _ _ => trivial
    have L1 : Jc (cof P) u l 0 * ((if (0 : Fin 2) = i then al (ap (Q a) (f (Z a u))) (ap (Q a) (f1 (Z a u))) j else 0) +
        (if (0 : Fin 2) = j then al (ap (Q a) (f (Z a u))) (ap (Q a) (f1 (Z a u))) i else 0)) +
        Jc (cof P) u l 1 * ((if (1 : Fin 2) = i then al (ap (Q a) (f (Z a u))) (ap (Q a) (f1 (Z a u))) j else 0) +
        (if (1 : Fin 2) = j then al (ap (Q a) (f (Z a u))) (ap (Q a) (f1 (Z a u))) i else 0)) =
        Jc (cof P) u l i * al (ap (Q a) (f (Z a u))) (ap (Q a) (f1 (Z a u))) j +
        Jc (cof P) u l j * al (ap (Q a) (f (Z a u))) (ap (Q a) (f1 (Z a u))) i := by
      fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [L1]
    have hj : al (ap (Q a) (f (Z a u))) (ap (Q a) (f1 (Z a u))) j =
        al (ap (Q b) (f (Z b (A b x)))) (ap (Q b) (f1 (Z b (A b x)))) 0 * Jc (cof P) u 0 j +
        al (ap (Q b) (f (Z b (A b x)))) (ap (Q b) (f1 (Z b (A b x)))) 1 * Jc (cof P) u 1 j -
        cof P 2 (ii j) / Dn (cof P) u := by rw [a1j]; ring
    have hi : al (ap (Q a) (f (Z a u))) (ap (Q a) (f1 (Z a u))) i =
        al (ap (Q b) (f (Z b (A b x)))) (ap (Q b) (f1 (Z b (A b x)))) 0 * Jc (cof P) u 0 i +
        al (ap (Q b) (f (Z b (A b x)))) (ap (Q b) (f1 (Z b (A b x)))) 1 * Jc (cof P) u 1 i -
        cof P 2 (ii i) / Dn (cof P) u := by rw [a1i]; ring
    rw [hj, hi]
    fin_cases l <;> simp <;> ring
  · intro a b x ha hb
    obtain ⟨P, h, h', φ, T, hD, he, hn⟩ := trans_ch H (C a) (C b) ha hb
    have hut : A a x ∈ (A a).target := (A a).map_source ha
    intro F i j
    have hFk : ∀ k i, partialAt (fun v => F v k) (A a x) i = Jc (cof P) (A a x) k i := fun k i =>
      (pa_congr (he.mono fun v hv => congrFun hv k) i).trans (pa_Fm hD.ne' k i)
    simp only [hFk, Fin.sum_univ_two]
    have a1 := fun i => T.z ((C a).lc.cd _ hut) ((C a).lc.s2 _ (hV a _ hut)) hD.ne' ((C a).lc.c _ (hV a _ hut)) i
    have a1i := a1 i
    have a1j := a1 j
    simp only [hG, Gm, Matrix.of_apply, hga, hpa]
    have h0 := hcf a _ (hV a _ hut)
    have hφ : ‖φ‖ ≠ 0 := norm_ne_zero_iff.2 T.hφ
    have hr : ρ (Z a (A a x)) = ρ (Z b (A b x)) * ‖φ‖ ^ 2 := by
      simp only [hρ]
      rw [hn, mul_inv]
      field_simp
    have hk : (φ * zj (ap (Q a) (f (Z a (A a x)))) (ap (Q a) (f1 (Z a (A a x)))) i *
        (starRingEnd ℂ) (φ * zj (ap (Q a) (f (Z a (A a x)))) (ap (Q a) (f1 (Z a (A a x)))) j)).re =
        ‖φ‖ ^ 2 * (zj (ap (Q a) (f (Z a (A a x)))) (ap (Q a) (f1 (Z a (A a x)))) i *
        (starRingEnd ℂ) (zj (ap (Q a) (f (Z a (A a x)))) (ap (Q a) (f1 (Z a (A a x)))) j)).re := by
      rw [← normSq_eq_norm_sq]
      simp only [normSq_apply, mul_re, mul_im, conj_re, conj_im]; ring
    rw [hr, mul_assoc, ← hk, ← a1i, ← a1j]
    simp only [mul_re, mul_im, conj_re, conj_im, add_re, add_im, ofReal_re, ofReal_im]
    ring
  · intro a
    refine weyl_form (A a).open_target (hGs a) (hGp a) (fun j => (C a).lc.al_smooth j) ?_
    intro u hu
    exact (C a).lc.weyl (hρd a) hu
  · rintro ⟨g, ⟨g1, g2, -⟩, g3⟩
    have hut : A x0 x0 ∈ (A x0).target := (A x0).map_source (C x0).mem
    obtain ⟨A', h1, h2⟩ := (C x0).lc.curl hut
    have h3 := nonriem (A := α x0) (A x0).open_target (g1 x0) (g2 x0) (g3 x0) hut h1
    rw [h3, sub_self] at h2
    rw [(C x0).z0, Wr_ap, cc_ap] at h2
    apply hx0
    have hq := (C x0).dQ
    have hs2 : sv (ap (Q x0) (f (sel x0).2)) 2 ≠ 0 := by
      have := (C x0).lc.s2 _ (hV x0 _ hut)
      rwa [(C x0).z0] at this
    set s := sv (ap (Q x0) (f (sel x0).2)) 2
    set W := LC.Wr (f (sel x0).2) (f1 (sel x0).2) (f2 (sel x0).2)
    set c := cc (f (sel x0).2) (f1 (sel x0).2)
    have e : ((Q x0).det : ℂ) * W * (s : ℂ) ^ 3 / (((Q x0).det : ℂ) * c) ^ 3 =
        (((s ^ 3 / (Q x0).det ^ 2 : ℝ)) : ℂ) * (W / c ^ 3) := by
      have hqC : ((Q x0).det : ℂ) ≠ 0 := by exact_mod_cast hq
      have hc0 : c ≠ 0 := (hs x0).2.1
      push_cast
      field_simp
    rw [e, re_ofReal_mul] at h2
    have h5 : s ^ 3 / (Q x0).det ^ 2 ≠ 0 := by positivity
    have h6 : s ^ 3 / (Q x0).det ^ 2 * (W / c ^ 3).re = 0 := by linarith
    exact (mul_eq_zero.1 h6).resolve_left h5

end OX
end M_G6

section M_B1
open Complex Filter Topology PowerSeries
namespace OX
variable {la mu ga be de : ℝ}

noncomputable def fv (la mu ga be de : ℝ) (y : ℂ) : Fin 3 → ℂ :=
  ![fE (ceE la mu ga be) y, fO (Bc 2 la mu ga) y, I * fE (ceE la mu ga de) y]
noncomputable def f1v (la mu ga be de : ℝ) (y : ℂ) : Fin 3 → ℂ :=
  ![fE1 (ceE la mu ga be) y, fO1 (Bc 2 la mu ga) y, I * fE1 (ceE la mu ga de) y]
noncomputable def f2v (la mu ga be de : ℝ) (y : ℂ) : Fin 3 → ℂ :=
  ![fE2 (ceE la mu ga be) y, fO2 (Bc 2 la mu ga) y, I * fE2 (ceE la mu ga de) y]

theorem Prm.be_bd (h : Prm la mu ga be de) : |be| ≤ 6230 / 10000 := by
  have := abs_le.1 h.hbe
  simp only [beB] at this
  push_cast at this
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

theorem Prm.de_bd (h : Prm la mu ga be de) : |de| ≤ 6230 / 10000 := by
  have := abs_le.1 h.hde
  simp only [deB] at this
  push_cast at this
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

theorem fv_d (h : Prm la mu ga be de) {y : ℂ} (hy : ‖y * y‖ < 5 / 3) :
    (∀ k, HasDerivAt (fun y => fv la mu ga be de y k) (f1v la mu ga be de y k) y) ∧
    (∀ k, HasDerivAt (fun y => f1v la mu ga be de y k) (f2v la mu ga be de y k) y) := by
  obtain ⟨a1, a2, -, -⟩ := hasDerivAt_f (PlE_comb h.par h.hbe h.be_bd).bd hy
  obtain ⟨-, -, b1, b2⟩ := hasDerivAt_f (PlE_B h.par).bd hy
  obtain ⟨c1, c2, -, -⟩ := hasDerivAt_f (PlE_comb h.par h.hde h.de_bd).bd hy
  constructor
  · intro k
    fin_cases k
    · exact a1
    · exact b1
    · exact c1.const_mul I
  · intro k
    fin_cases k
    · exact a2
    · exact b2
    · exact c2.const_mul I

theorem cc_D3 (a b c a1 b1 c1 : ℂ) : cc ![a, b, I * c] ![a1, b1, I * c1] =
    D3 a b c ((starRingEnd ℂ) a) ((starRingEnd ℂ) b) (-(starRingEnd ℂ) c) a1 b1 c1 / 2 := by
  have e : ∀ x : ℝ, (x : ℂ) = x := fun _ => rfl
  have h := Complex.re_add_im a
  have h' := Complex.re_add_im b
  have h'' := Complex.re_add_im c
  simp only [cc, sv, D3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  apply Complex.ext <;> simp <;> ring

theorem fv_cc (y : ℂ) : cc (fv la mu ga be de y) (f1v la mu ga be de y) =
    Cf (ceE la mu ga be) (Bc 2 la mu ga) (ceE la mu ga de) y / 2 := cc_D3 _ _ _ _ _ _
theorem Sv_ceE (h : Par la mu ga) (t : ℝ) {y : ℂ} (hy : ‖y * y‖ < 5 / 3) :
    Sv (ceE la mu ga t) 0 y = ev (Pp 1 la mu ga) (y * y) + t * ((y * y) * ev (Pp 3 la mu ga) (y * y)) := by
  have g1 : Good (Pp 1 la mu ga) := gP h (i_ok 0)
  have g3 : Good (Pp 3 la mu ga) := gP h (i_ok 2)
  have e : (fun n => ((ceE la mu ga t n : ℝ) : ℂ)) =
      fun n => coeff n (Pp 1 la mu ga + C (t : ℂ) * (X * Pp 3 la mu ga)) := by
    funext n
    rw [map_add, coeff_C_mul, coeff_Pp, ceE]
    cases n with
    | zero => simp
    | succ n => rw [coeff_succ_X_mul, coeff_Pp]; simp
  unfold Sv
  rw [e, TT_ev0, ev_add g1 ((Good.X.mul g3).smul _) hy, ev_C_mul, ev_mul Good.X g3 hy, ev_X]

theorem Sv_two (y : ℂ) : Sv (Bc 2 la mu ga) 0 y = ev (Pp 2 la mu ga) (y * y) := by
  have e : (fun n => ((Bc 2 la mu ga n : ℝ) : ℂ)) = fun n => coeff n (Pp 2 la mu ga) := by
    funext n; rw [coeff_Pp]
  unfold Sv
  rw [e, TT_ev0]

theorem JF_fv (h : Par la mu ga) {y : ℂ} (hy : ‖y * y‖ < 5 / 3) (i : Fin 3) :
    JF la mu ga be de y i 0 = y * fv la mu ga be de y i := by
  have a1 := Sv_ceE h be hy
  have a2 := Sv_ceE h de hy
  have a3 := Sv_two (la := la) (mu := mu) (ga := ga) y
  fin_cases i
  · simp [JF, Km, Matrix.mul_apply, Fin.sum_univ_three, Jm, Js, fv, fE, a1]; ring
  · simp [JF, Km, Matrix.mul_apply, Fin.sum_univ_three, Jm, Js, fv, fO, a3]; ring
  · simp [JF, Km, Matrix.mul_apply, Fin.sum_univ_three, Jm, Js, fv, fE, a2]; ring

theorem fv_Wr (h : Prm la mu ga be de) {y : ℂ} (hy : ‖y * y‖ < 5 / 3) (h0 : y ≠ 0) :
    LC.Wr (fv la mu ga be de y) (f1v la mu ga be de y) (f2v la mu ga be de y) = 2 * I * (de - be) := by
  set F := fv la mu ga be de y with hF
  set F1 := f1v la mu ga be de y with hF1
  set F2 := f2v la mu ga be de y with hF2
  set J := JF la mu ga be de y with hJ
  have hev : ∀ᶠ z in 𝓝 y, ‖z * z‖ < 5 / 3 ∧ z ≠ 0 := by
    have c1 : ContinuousAt (fun z : ℂ => ‖z * z‖) y := by fun_prop
    exact (c1.eventually_lt_const hy).and (continuousAt_id.eventually_ne h0)
  have d0 : ∀ z, ‖z * z‖ < 5 / 3 → z ≠ 0 → ∀ i, HasDerivAt (fun y => JF la mu ga be de y i 0)
      (2 * z * JF la mu ga be de z i 1) z := by
    intro z hz hz0 i
    have a := fun i => Jm_d0 h.par i hz hz0
    have b := (((a 0).const_mul (Km be de i 0)).add ((a 1).const_mul (Km be de i 1))).add
      ((a 2).const_mul (Km be de i 2))
    have e : (fun y => JF la mu ga be de y i 0) = fun y => Km be de i 0 * Jm la mu ga y 0 0 +
        Km be de i 1 * Jm la mu ga y 1 0 + Km be de i 2 * Jm la mu ga y 2 0 := by
      funext y; simp only [JF, Matrix.mul_apply, Fin.sum_univ_three]
    rw [e]
    refine b.congr_deriv ?_
    simp only [JF, Matrix.mul_apply, Fin.sum_univ_three]; ring
  have d1 : ∀ i, HasDerivAt (fun y => JF la mu ga be de y i 1)
      (2 * y * (J i 2 - Ph la ga (y * y) / 2 * J i 0)) y := by
    intro i
    have a := fun i => Jm_d1 h.par i hy h0
    have b := (((a 0).const_mul (Km be de i 0)).add ((a 1).const_mul (Km be de i 1))).add
      ((a 2).const_mul (Km be de i 2))
    have e : (fun y => JF la mu ga be de y i 1) = fun y => Km be de i 0 * Jm la mu ga y 0 1 +
        Km be de i 1 * Jm la mu ga y 1 1 + Km be de i 2 * Jm la mu ga y 2 1 := by
      funext y; simp only [JF, Matrix.mul_apply, Fin.sum_univ_three]
    rw [e]
    refine b.congr_deriv ?_
    simp only [hJ, JF, Matrix.mul_apply, Fin.sum_univ_three]; ring
  have q0 : ∀ i, J i 0 = y * F i := fun i => JF_fv h.par hy i
  have q1 : ∀ z, ‖z * z‖ < 5 / 3 → z ≠ 0 → ∀ i, 2 * z * JF la mu ga be de z i 1 =
      fv la mu ga be de z i + z * f1v la mu ga be de z i := by
    intro z hz hz0 i
    have a := (hasDerivAt_id z).mul ((fv_d h hz).1 i)
    have ev1 : ∀ᶠ w in 𝓝 z, ‖w * w‖ < 5 / 3 := by
      have c1 : ContinuousAt (fun z : ℂ => ‖z * z‖) z := by fun_prop
      exact c1.eventually_lt_const hz
    have b := (d0 z hz hz0 i).unique (a.congr_of_eventuallyEq (ev1.mono fun w hw => JF_fv h.par hw i))
    rw [b]; simp
  have q2 : ∀ i, 2 * J i 1 + 2 * y * (2 * y * (J i 2 - Ph la ga (y * y) / 2 * J i 0)) =
      2 * F1 i + y * F2 i := by
    intro i
    have a := ((hasDerivAt_id y).const_mul 2).mul (d1 i)
    have b := ((fv_d h hy).1 i).add ((hasDerivAt_id y).mul ((fv_d h hy).2 i))
    have c := a.unique (b.congr_of_eventuallyEq (hev.mono fun z hz => q1 z hz.1 hz.2 i))
    simp only [id, mul_one, one_mul] at c
    rw [c]; ring
  have q1' := q1 y hy h0
  have hdet := JF_det (be := be) (de := de) h.par hy h0
  rw [← hJ, Matrix.det_fin_three] at hdet
  have r1 : ∀ i, J i 1 = (F i + y * F1 i) / (2 * y) := fun i => by
    rw [eq_div_iff (by simpa using h0), ← q1' i]; ring
  have r2 : ∀ i, J i 2 = (2 * F1 i + y * F2 i - (F i + y * F1 i) / y) / (4 * y ^ 2) +
      Ph la ga (y * y) / 2 * (y * F i) := fun i => by
    have := q2 i
    rw [q0, r1] at this
    rw [← this]; field_simp; ring
  simp only [q0, r1, r2] at hdet
  have : LC.Wr F F1 F2 = 8 * (I * (de - be) / 4) := by
    rw [← hdet]
    simp only [LC.Wr]
    field_simp
    ring
  rw [this]; ring

end OX
end M_B1

section M_B2
open Complex Filter Topology PowerSeries
namespace OX
variable {la mu ga be de : ℝ}

def kIm (f f1 _f2 : V3) : Bool :=
  decide ((Db.mul (det3 f (bar f) f1) (Db.mul (det3 f (bar f) f1) (det3 f (bar f) f1))).r <
    (Db.mul (det3 f (bar f) f1) (Db.mul (det3 f (bar f) f1) (det3 f (bar f) f1))).b.natAbs)

set_option maxRecDepth 100000 in
theorem chk_im : jets qA qB qD ⟨562949953421312, 562949953421312, 0⟩ kIm = true := by decide +kernel

noncomputable def y00 : ℂ := (1 + I) / 2

theorem y00_sq : y00 * y00 = I / 2 := by
  unfold y00
  have := I_sq
  linear_combination (1 / 4 : ℂ) * this

theorem im_ne (h : Prm la mu ga be de) :
    ((Cf (ceE la mu ga be) (Bc 2 la mu ga) (ceE la mu ga de) y00) ^ 3).im ≠ 0 := by
  obtain ⟨l1, l2, l3⟩ := chk_lit
  obtain ⟨f, f1, f2, hk, H⟩ := jets_sound _ _ _ _ _ chk_im
  have hk := of_decide_eq_true hk
  have p1 := PlE_comb h.par h.hbe h.be_bd
  have p2 := PlE_B h.par
  have p3 := PlE_comb h.par h.hde h.de_bd
  rw [l1] at p1; rw [l2] at p2; rw [l3] at p3
  have hy : DE y00 ⟨562949953421312, 562949953421312, 0⟩ := by
    unfold DE cx y00
    simp only
    push_cast
    rw [show (1 + I) / 2 * 1125899906842624 - (562949953421312 + 562949953421312 * I) = 0 by ring]
    simp
  have hn : ‖y00 * y00‖ ≤ 36 / 25 := by rw [y00_sq]; simp; norm_num
  obtain ⟨r0, r1, -⟩ := H _ _ _ _ p1 p2 p3 hy hn
  have s1 := det3_enc r0 (bar_enc r0) r1
  have s2 := s1.mul (s1.mul s1)
  set C0 := Db.mul (det3 f (bar f) f1) (Db.mul (det3 f (bar f) f1) (det3 f (bar f) f1)) with hC0
  intro h0
  have s3 := (abs_im_le_norm _).trans s2
  have e : (Cf (ceE la mu ga be) (Bc 2 la mu ga) (ceE la mu ga de) y00) ^ 3 =
    D3 (Sv (ceE la mu ga be) 0 y00) (y00 * Sv (Bc 2 la mu ga) 0 y00) (Sv (ceE la mu ga de) 0 y00)
      ((starRingEnd ℂ) (Sv (ceE la mu ga be) 0 y00)) ((starRingEnd ℂ) (y00 * Sv (Bc 2 la mu ga) 0 y00))
      (-(starRingEnd ℂ) (Sv (ceE la mu ga de) 0 y00))
      (2 * y00 * Sv (ceE la mu ga be) 1 y00)
      (Sv (Bc 2 la mu ga) 0 y00 + 2 * (y00 * y00) * Sv (Bc 2 la mu ga) 1 y00)
      (2 * y00 * Sv (ceE la mu ga de) 1 y00) *
    (D3 (Sv (ceE la mu ga be) 0 y00) (y00 * Sv (Bc 2 la mu ga) 0 y00) (Sv (ceE la mu ga de) 0 y00)
      ((starRingEnd ℂ) (Sv (ceE la mu ga be) 0 y00)) ((starRingEnd ℂ) (y00 * Sv (Bc 2 la mu ga) 0 y00))
      (-(starRingEnd ℂ) (Sv (ceE la mu ga de) 0 y00))
      (2 * y00 * Sv (ceE la mu ga be) 1 y00)
      (Sv (Bc 2 la mu ga) 0 y00 + 2 * (y00 * y00) * Sv (Bc 2 la mu ga) 1 y00)
      (2 * y00 * Sv (ceE la mu ga de) 1 y00) *
    D3 (Sv (ceE la mu ga be) 0 y00) (y00 * Sv (Bc 2 la mu ga) 0 y00) (Sv (ceE la mu ga de) 0 y00)
      ((starRingEnd ℂ) (Sv (ceE la mu ga be) 0 y00)) ((starRingEnd ℂ) (y00 * Sv (Bc 2 la mu ga) 0 y00))
      (-(starRingEnd ℂ) (Sv (ceE la mu ga de) 0 y00))
      (2 * y00 * Sv (ceE la mu ga be) 1 y00)
      (Sv (Bc 2 la mu ga) 0 y00 + 2 * (y00 * y00) * Sv (Bc 2 la mu ga) 1 y00)
      (2 * y00 * Sv (ceE la mu ga de) 1 y00)) := by
    unfold Cf fE fO fE1 fO1; ring
  rw [← e] at s3
  have e2 : ((Cf (ceE la mu ga be) (Bc 2 la mu ga) (ceE la mu ga de) y00) ^ 3 * 1125899906842624 -
      cx C0).im = -(C0.b : ℝ) := by
    rw [sub_im, show (1125899906842624 : ℂ) = ((1125899906842624 : ℝ) : ℂ) by push_cast; rfl,
      im_mul_ofReal, h0]
    unfold cx; simp
  rw [e2, abs_neg] at s3
  have hk' := (Nat.cast_lt (α := ℝ)).2 hk
  rw [Nat.cast_natAbs, Int.cast_abs] at hk'
  linarith

theorem fv_x0 (h : Prm la mu ga be de) :
    (LC.Wr (fv la mu ga be de y00) (f1v la mu ga be de y00) (f2v la mu ga be de y00) /
      cc (fv la mu ga be de y00) (f1v la mu ga be de y00) ^ 3).re ≠ 0 := by
  have h0 : y00 ≠ 0 := by
    intro h0; have := y00_sq; rw [h0] at this; simp at this
    exact I_ne_zero (by linear_combination (-2 : ℂ) * this)
  have hn : ‖y00 * y00‖ < 5 / 3 := by rw [y00_sq]; simp; norm_num
  have hi := im_ne h
  rw [fv_Wr h hn h0, fv_cc]
  set Z := (Cf (ceE la mu ga be) (Bc 2 la mu ga) (ceE la mu ga de) y00) ^ 3 with hZ
  have hZ0 : Z ≠ 0 := by intro h; rw [h] at hi; simp at hi
  rw [div_pow, ← hZ]
  have e : 2 * I * ((de : ℂ) - be) / (Z / 2 ^ 3) = ((16 * (de - be) : ℝ) : ℂ) * (I * Z⁻¹) := by
    push_cast; field_simp; ring
  rw [e, re_ofReal_mul, I_mul_re, inv_im]
  have h1 := h.be_de
  have h2 : normSq Z ≠ 0 := by simpa using hZ0
  refine mul_ne_zero (by linarith) ?_
  rw [neg_ne_zero]
  exact div_ne_zero (by simpa using hi) h2

/-- the domain of the two parametrizations -/
def DD : Set ℂ := {y | BX' (y * y)}

theorem DD_open : IsOpen DD := by
  have h1 : IsOpen {y : ℂ | |(y * y).re| < 9 / 8} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {y : ℂ | |(y * y).im| < 9 / 8} := isOpen_lt (by fun_prop) continuous_const
  exact h1.inter h2

theorem DD_n {y : ℂ} (h : y ∈ DD) : ‖y * y‖ < 5 / 3 := nrm_lt h.1 h.2

theorem int_small {m : ℤ} {a b : ℝ} (ha : |a| < 9 / 8) (hb : |b| < 9 / 8) (h : b = a + 2 * m) :
    m = -1 ∨ m = 0 ∨ m = 1 := by
  rw [abs_lt] at ha hb
  have h1 : (m : ℝ) < 2 := by linarith [ha.1, hb.2]
  have h2 : (-2 : ℝ) < m := by linarith [ha.2, hb.1]
  have h1' : m < 2 := by exact_mod_cast h1
  have h2' : -2 < m := by exact_mod_cast h2
  omega

structure Cov {M : Type} [TopologicalSpace M] (Ψ : Bool → ℂ → M) : Prop where
  loc : ∀ i, ∀ y ∈ DD, ∃ e : OpenPartialHomeomorph ℂ M, y ∈ e.source ∧ e.source ⊆ DD ∧
    ∀ z ∈ e.source, e z = Ψ i z
  lat : ∀ i j y1 y2, y1 ∈ DD → y2 ∈ DD → Ψ i y1 = Ψ j y2 →
    ∃ m n : ℤ, y2 * y2 = y1 * y1 + (2 * m + 2 * n * I) ∧ (i ≠ j → n ≠ 0)
  cov : ∀ x, ∃ i y, |(y * y).re| ≤ 1 ∧ |(y * y).im| ≤ 1 ∧ Ψ i y = x

theorem lat_eq {m n : ℤ} {y1 y2 : ℂ} (h1 : y1 ∈ DD) (h2 : y2 ∈ DD)
    (h : y2 * y2 = y1 * y1 + (2 * m + 2 * n * I)) :
    (m = -1 ∨ m = 0 ∨ m = 1) ∧ (n = -1 ∨ n = 0 ∨ n = 1) := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [add_re, add_im, mul_re (2 * (n : ℂ)), mul_im (2 * (n : ℂ)), mul_re 2, mul_im 2, re_ofNat, im_ofNat,
    intCast_re, intCast_im, I_re, I_im] at hr hi
  exact ⟨int_small h1.1 h2.1 (by rw [hr]; ring), int_small h1.2 h2.2 (by rw [hi]; ring)⟩

theorem cov_geo {M : Type} [TopologicalSpace M] {Ψ : Bool → ℂ → M} (H : Cov Ψ)
    (h : Prm la mu ga be de) : Geo Ψ DD (fv la mu ga be de) (f1v la mu ga be de) (f2v la mu ga be de) where
  hD := DD_open
  d1 := fun y hy k => (fv_d h (DD_n hy)).1 k
  d2 := fun y hy k => (fv_d h (DD_n hy)).2 k
  loc := H.loc
  tr := by
    intro i j y1 y2 h1 h2 he
    obtain ⟨m, n, hl, hij⟩ := H.lat i j y1 y2 h1 h2 he
    obtain ⟨hm, hn⟩ := lat_eq h1 h2 hl
    by_cases hz : y1 = 0 ∨ y2 = 0
    · have hmn : m = 0 ∧ n = 0 := by
        have hb : BX' ((2 * m + 2 * n * I : ℂ)) := by
          rcases hz with hz | hz
          · rw [hz] at hl
            have : (2 * m + 2 * n * I : ℂ) = y2 * y2 := by rw [hl]; ring
            rw [this]; exact h2
          · rw [hz] at hl
            have : (2 * m + 2 * n * I : ℂ) = -(y1 * y1) := by linear_combination -hl
            rw [this]
            exact ⟨by rw [neg_re, abs_neg]; exact h1.1, by rw [neg_im, abs_neg]; exact h1.2⟩
        obtain ⟨b1, b2⟩ := hb
        simp at b1 b2
        constructor
        · rcases hm with rfl | rfl | rfl
          · norm_num at b1
          · rfl
          · norm_num at b1
        · rcases hn with rfl | rfl | rfl
          · norm_num at b2
          · rfl
          · norm_num at b2
      obtain ⟨rfl, rfl⟩ := hmn
      have hij' : i = j := by by_contra hc; exact hij hc rfl
      subst hij'
      have hy : y1 = 0 ∧ y2 = 0 := by
        simp only [Int.cast_zero, mul_zero, zero_mul, add_zero] at hl
        rcases hz with hz | hz
        · rw [hz] at hl; exact ⟨hz, by simpa using hl⟩
        · rw [hz] at hl; exact ⟨by simpa using hl.symm, hz⟩
      refine ⟨id, fun _ => 1, fun _ => 1, fun _ => 0, 1, by simp, by rw [hy.1, hy.2]; rfl,
        Eventually.of_forall fun y => ⟨rfl, one_ne_zero, one_ne_zero, hasDerivAt_id y, hasDerivAt_const y 1,
          fun k => ?_, by simp⟩⟩
      fin_cases k <;> simp [ap, Matrix.one_apply]
    · push Not at hz
      obtain ⟨hz1, hz2⟩ := hz
      set l : ℂ := 2 * m + 2 * n * I with hld
      obtain ⟨A, ⟨⟨k, Q, hA⟩, hA1⟩, hG⟩ := Gl_all h hz1 h1 h2 m n hm hn hl
      rw [hA] at hA1
      have hdet := RS.det_eq hA1
      have hk : k ≠ 0 := by rintro rfl; simp at hdet
      have hQ : Q.det ≠ 0 := by intro h0; rw [h0] at hdet; simp at hdet
      obtain ⟨e, he1, he2, he3⟩ := H.loc j y2 h2
      obtain ⟨e', he1', he2', he3'⟩ := H.loc i y1 h1
      -- the transition map
      set φ : ℂ → ℂ := fun y => rt y2 (y * y + l) with hφ
      have hφ1 : φ y1 = y2 := by rw [hφ]; simp only; rw [← hl, rt_self hz2]
      have hφc : ContinuousAt φ y1 :=
        ContinuousAt.comp_of_eq (g := rt y2) (f := fun y : ℂ => y * y + l) (rt_cont hz2) (by fun_prop) hl.symm
      have hφc' : Tendsto φ (𝓝 y1) (𝓝 y2) := by have := hφc.tendsto; rwa [hφ1] at this
      -- the topological transition
      have hΨc : ContinuousAt (Ψ i) y1 := by
        have := e'.continuousAt he1'
        exact this.congr (eventually_of_mem (e'.open_source.mem_nhds he1') he3')
      have hmem : Ψ i y1 ∈ e.target := by rw [he, ← he3 y2 he1]; exact e.map_source he1
      set τ : ℂ → ℂ := fun y => e.symm (Ψ i y) with hτ
      have hτ1 : τ y1 = y2 := by
        rw [hτ]; simp only; rw [he, ← he3 y2 he1, e.left_inv he1]
      have hτc : Tendsto τ (𝓝 y1) (𝓝 y2) := by
        have : ContinuousAt τ y1 := ContinuousAt.comp_of_eq (g := e.symm) (f := Ψ i)
          (e.continuousAt_symm hmem) hΨc rfl
        have := this.tendsto; rwa [hτ1] at this
      have ev1 : ∀ᶠ y in 𝓝 y1, Ψ i y ∈ e.target := hΨc.eventually (e.open_target.mem_nhds hmem)
      have ev2 : ∀ᶠ y in 𝓝 y1, y ∈ DD := DD_open.mem_nhds h1
      have ev3 : ∀ᶠ y in 𝓝 y1, ‖(τ y * τ y - y * y) - l‖ < 1 := by
        have t1 : Tendsto (fun y => (τ y * τ y - y * y) - l) (𝓝 y1) (𝓝 ((y2 * y2 - y1 * y1) - l)) :=
          ((hτc.mul hτc).sub (tendsto_id.mul tendsto_id)).sub_const l
        rw [hl, show y1 * y1 + l - y1 * y1 - l = 0 by ring] at t1
        have := t1.norm
        rw [norm_zero] at this
        exact this.eventually_lt_const one_pos
      have ev4 : ∀ᶠ y in 𝓝 y1, 0 < (τ y / y2).re := by
        have t1 : Tendsto (fun y => (τ y / y2).re) (𝓝 y1) (𝓝 (y2 / y2).re) :=
          (continuous_re.tendsto _).comp (hτc.div_const y2)
        rw [div_self hz2, one_re] at t1
        exact t1.eventually_const_lt one_pos
      have ev5 : ∀ᶠ y in 𝓝 y1, 0 < (φ y / y2).re := by
        have t1 : Tendsto (fun y => (φ y / y2).re) (𝓝 y1) (𝓝 (y2 / y2).re) :=
          (continuous_re.tendsto _).comp (hφc'.div_const y2)
        rw [div_self hz2, one_re] at t1
        exact t1.eventually_const_lt one_pos
      have ev6 : ∀ᶠ y in 𝓝 y1, y * y + l ≠ 0 ∧ (y * y + l) / (y2 * y2) ∈ slitPlane := by
        have t1 : ContinuousAt (fun y : ℂ => (y * y + l) / (y2 * y2)) y1 := by fun_prop
        have t2 : (y1 * y1 + l) / (y2 * y2) = 1 := by rw [← hl]; exact div_self (mul_ne_zero hz2 hz2)
        have t3 := t1.eventually (isOpen_slitPlane.mem_nhds (by show (y1 * y1 + l) / (y2 * y2) ∈ slitPlane; rw [t2]; exact one_mem_slitPlane))
        refine t3.mono fun y hy => ⟨?_, hy⟩
        intro h0
        rw [h0, zero_div] at hy
        exact slitPlane_ne_zero hy rfl
      have ev7 : ∀ᶠ y in 𝓝 y1, τ y = φ y := by
        filter_upwards [ev1, ev2, ev3, ev4, ev5, ev6] with y a1 a2 a3 a4 a5 a6
        have b1 : τ y ∈ e.source := e.map_target a1
        have b2 : Ψ i y = Ψ j (τ y) := by rw [← he3 _ b1, hτ]; exact (e.right_inv a1).symm
        obtain ⟨m', n', hl', -⟩ := H.lat i j y (τ y) a2 (he2 b1) b2
        have b3 : ‖((2 * ((m' - m : ℤ) : ℝ) : ℝ) : ℂ) + ((2 * ((n' - n : ℤ) : ℝ) : ℝ) : ℂ) * I‖ < 1 := by
          rw [hl'] at a3
          convert a3 using 2
          rw [hld]; push_cast; ring
        have b4 := (abs_re_le_norm _).trans_lt b3
        have b5 := (abs_im_le_norm _).trans_lt b3
        simp only [add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im, mul_zero,
          mul_one, add_zero, zero_add] at b4 b5
        have b6 : ∀ q : ℤ, |2 * (q : ℝ)| < 1 → q = 0 := by
          intro q hq
          rw [abs_lt] at hq
          have h1 : (q : ℝ) < 1 := by linarith [hq.2]
          have h2 : (-1 : ℝ) < q := by linarith [hq.1]
          have h1' : q < 1 := by exact_mod_cast h1
          have h2' : -1 < q := by exact_mod_cast h2
          omega
        have b7 := b6 _ b4
        have b8 := b6 _ b5
        have b9 : m' = m := by omega
        have b10 : n' = n := by omega
        rw [b9, b10, ← hld] at hl'
        have b11 : φ y * φ y = y * y + l := rt_mul hz2 a6.1
        have b12 : (τ y - φ y) * (τ y + φ y) = 0 := by linear_combination hl' - b11
        rcases mul_eq_zero.1 b12 with b13 | b13
        · exact sub_eq_zero.1 b13
        · exfalso
          have : (τ y + φ y) / y2 = 0 := by rw [b13, zero_div]
          rw [add_div] at this
          have := congrArg Complex.re this
          rw [add_re, zero_re] at this
          linarith
      have hφne : ∀ᶠ y in 𝓝 y1, φ y ≠ 0 := ev5.mono fun y hy h0 => by rw [h0, zero_div, zero_re] at hy; exact lt_irrefl _ hy
      have ev8 : ∀ᶠ y in 𝓝 y1, y ≠ 0 := continuousAt_id.eventually_ne hz1
      have ev9 : ∀ᶠ y in 𝓝 y1, φ y ∈ DD := hφc'.eventually (DD_open.mem_nhds h2)
      have ev10 : ∀ᶠ y in 𝓝 y1, JF la mu ga be de (φ y) = A * JF la mu ga be de y := by
        have t1 : Tendsto (fun y => (y, φ y)) (𝓝 y1) (𝓝 (y1, y2)) := tendsto_id.prodMk_nhds hφc'
        filter_upwards [t1.eventually hG, ev6] with y a1 a2
        exact a1 (rt_mul hz2 a2.1)
      refine ⟨φ, fun y => y / φ y, fun y => k * (y / φ y), fun y => k * ((φ y - y * (y / φ y)) / φ y ^ 2), Q, hQ,
        hφ1, ?_⟩
      filter_upwards [ev1, ev2, ev6, ev7, hφne, ev8, ev9, ev10] with y a1 a2 a6 a7 a3 a8 a9 a10
      have d : HasDerivAt φ (y / φ y) y := by
        have t1 : HasDerivAt (fun y : ℂ => y * y + l) (2 * y) y := by
          have := ((hasDerivAt_id y).mul (hasDerivAt_id y)).add_const l
          refine this.congr_deriv ?_
          simp; ring
        have t2 := (rt_deriv hz2 a6.2).comp y t1
        refine t2.congr_deriv ?_
        have : rt y2 (y * y + l) = φ y := rfl
        rw [this]; field_simp
      refine ⟨?_, mul_ne_zero hk (div_ne_zero a8 a3), div_ne_zero a8 a3, d, ?_, ?_, ?_⟩
      · rw [← a7]
        have b1 : τ y ∈ e.source := e.map_target a1
        rw [← he3 _ b1]; exact e.right_inv a1
      · refine (((hasDerivAt_id y).div d a3).const_mul k).congr_deriv ?_
        simp
      · intro i
        have b1 := congrFun (congrFun a10 i) 0
        rw [JF_fv h.par (DD_n a9), Matrix.mul_apply, Fin.sum_univ_three, JF_fv h.par (DD_n a2), JF_fv h.par (DD_n a2),
          JF_fv h.par (DD_n a2), hA] at b1
        simp only [Matrix.smul_apply, cM, Matrix.map_apply, smul_eq_mul] at b1
        have : fv la mu ga be de (φ y) i = (φ y * fv la mu ga be de (φ y) i) / φ y := by field_simp
        rw [this, b1]
        simp only [ap]
        field_simp
      · rw [mul_pow, mul_right_comm, hdet, one_mul]

theorem cov_main {M : Type} [TopologicalSpace M] {Ψ : Bool → ℂ → M} (H : Cov Ψ) :
    ∃ (A : OMA.S_mo_315246.Atlas 2 M) (Γ : OMA.S_mo_315246.Symbols M), OMA.S_mo_315246.Oriented A ∧
      OMA.S_mo_315246.Straight A Γ ∧ OMA.S_mo_315246.Weyl A Γ ∧ ¬ OMA.S_mo_315246.Riemannian A Γ := by
  classical
  obtain ⟨la, mu, ga, be, de, h⟩ := prm_ex
  choose s1 s2 h1 h2 h3 using H.cov
  have hx0 := fv_x0 h
  have y0n : |(y00 * y00).re| ≤ 1 ∧ |(y00 * y00).im| ≤ 1 := by
    rw [y00_sq]; constructor <;> simp <;> norm_num
  refine geo (cov_geo H h) (fun x => if x = Ψ false y00 then (false, y00) else (s1 x, s2 x)) ?_ (Ψ false y00) ?_
  · intro x
    have key : ∀ y : ℂ, |(y * y).re| ≤ 1 → |(y * y).im| ≤ 1 → y ∈ DD ∧
        cc (fv la mu ga be de y) (f1v la mu ga be de y) ≠ 0 := by
      intro y a1 a2
      refine ⟨⟨a1.trans_lt (by norm_num), a2.trans_lt (by norm_num)⟩, ?_⟩
      rw [fv_cc]
      exact div_ne_zero (cne h a1 a2) two_ne_zero
    by_cases hx : x = Ψ false y00
    · simp only [if_pos hx]
      exact ⟨(key _ y0n.1 y0n.2).1, (key _ y0n.1 y0n.2).2, hx.symm⟩
    · simp only [if_neg hx]
      exact ⟨(key _ (h1 x) (h2 x)).1, (key _ (h1 x) (h2 x)).2, h3 x⟩
  · simp only [if_true]
    exact hx0

end OX
end M_B2

section M_M1
open Complex Filter Topology
namespace OX

/-- the square of the second coordinate -/
noncomputable def Hh (X : ℂ) : ℂ :=
  (Real.sin (Real.pi * X.re) : ℂ) +
    ((1 - Real.cos (Real.pi * X.re) + Real.sin (Real.pi * X.im / 2) : ℝ) : ℂ) * I

theorem Hh_re (X : ℂ) : (Hh X).re = Real.sin (Real.pi * X.re) := by
  simp only [Hh, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
theorem Hh_im (X : ℂ) : (Hh X).im = 1 - Real.cos (Real.pi * X.re) + Real.sin (Real.pi * X.im / 2) := by
  simp only [Hh, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]

theorem Hh_zero : Hh 0 = 0 := by simp [Hh]

theorem Hh_cont : Continuous Hh := by unfold Hh; fun_prop

/-- the correcting factor -/
noncomputable def gX (X : ℂ) : ℂ := if Hh X = 0 then 0 else sq (Hh X / X)

theorem Hh_sl {X : ℂ} (hX : BX' X) (h0 : X ≠ 0) : Hh X / X ∈ slitPlane := by
  by_contra hc
  rw [mem_slitPlane_iff_not_le_zero, not_not] at hc
  set t : ℝ := -(Hh X / X).re with ht
  have h1 : Hh X / X = ((-t : ℝ) : ℂ) := by
    have := (Complex.le_def.1 hc).2
    apply Complex.ext
    · simp [ht]
    · simpa using this
  have ht0 : 0 ≤ t := by
    have := (Complex.le_def.1 hc).1
    simp only [zero_re] at this
    linarith
  rw [div_eq_iff h0] at h1
  have hr := congrArg Complex.re h1
  have hi := congrArg Complex.im h1
  rw [re_ofReal_mul] at hr
  rw [im_ofReal_mul] at hi
  simp only [Hh, add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im, mul_zero,
    mul_one, add_zero, zero_add] at hr hi
  obtain ⟨ha, hb⟩ := hX
  set a := X.re
  set b := X.im
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_d2
  rw [abs_lt] at ha hb
  by_cases ha1 : |a| < 1
  · rw [abs_lt] at ha1
    have a0 : a = 0 := by
      rcases lt_trichotomy a 0 with h | h | h
      · have := Real.sin_neg_of_neg_of_neg_pi_lt (x := Real.pi * a) (by nlinarith) (by nlinarith)
        nlinarith
      · exact h
      · have := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi * a) (by positivity) (by nlinarith)
        nlinarith
    rw [a0, mul_zero, Real.cos_zero, sub_self, zero_add] at hi
    have b0 : b = 0 := by
      rcases lt_trichotomy b 0 with h | h | h
      · have := Real.sin_neg_of_neg_of_neg_pi_lt (x := Real.pi * b / 2) (by nlinarith) (by nlinarith)
        nlinarith
      · exact h
      · have := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi * b / 2) (by positivity) (by nlinarith)
        nlinarith
    exact h0 (Complex.ext a0 b0)
  · push Not at ha1
    have hs := Real.neg_one_le_sin (Real.pi * b / 2)
    -- reduce to nonnegative real part
    have key : ∀ c : ℝ, 1 ≤ c → c < 9 / 8 → Real.sin (Real.pi * c) = -t * c →
        1 - Real.cos (Real.pi * c) + Real.sin (Real.pi * b / 2) = -t * b → False := by
      intro c c1 c2 e1 e2
      have k1 : Real.sin (Real.pi * c) = - Real.sin (Real.pi * (c - 1)) := by
        rw [show Real.pi * c = Real.pi * (c - 1) + Real.pi by ring, Real.sin_add_pi]
      have k2 : Real.cos (Real.pi * c) = - Real.cos (Real.pi * (c - 1)) := by
        rw [show Real.pi * c = Real.pi * (c - 1) + Real.pi by ring, Real.cos_add_pi]
      have k0 : 0 ≤ Real.pi * (c - 1) := by nlinarith
      have k00 : Real.pi * (c - 1) ≤ 2 / 5 := by nlinarith
      have k3 : Real.sin (Real.pi * (c - 1)) ≤ Real.pi * (c - 1) := Real.sin_le k0
      have k4 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * (c - 1))
      have k5 : t ≤ 2 / 5 := by nlinarith
      have k6 : -t * b ≤ 9 / 20 := by nlinarith [hb.1, hb.2]
      nlinarith
    rcases le_abs.1 ha1 with h | h
    · exact key a h ha.2 hr hi
    · refine key (-a) h (by linarith) ?_ ?_
      · rw [mul_neg, Real.sin_neg, hr]; ring
      · rw [mul_neg, Real.cos_neg]; exact hi

theorem Hh_ne {X : ℂ} (hX : BX' X) (h0 : X ≠ 0) : Hh X ≠ 0 := by
  intro h
  have := Hh_sl hX h0
  rw [h, zero_div] at this
  exact slitPlane_ne_zero this rfl

theorem gX_sq {X : ℂ} (h : Hh X = 0 → True) (h0 : X ≠ 0) : gX X * gX X = Hh X / X := by
  unfold gX
  split_ifs with h1
  · rw [h1]; simp
  · exact sq_mul (div_ne_zero h1 h0)

theorem gX_ne {X : ℂ} (hX : BX' X) (h0 : X ≠ 0) : gX X ≠ 0 := by
  unfold gX; rw [if_neg (Hh_ne hX h0)]; exact sq_ne _

theorem gX_cont {X : ℂ} (hX : BX' X) (h0 : X ≠ 0) : ContinuousAt gX X := by
  have h1 : ContinuousAt (fun X => sq (Hh X / X)) X :=
    ContinuousAt.comp_of_eq (g := sq) (f := fun X => Hh X / X) (cont_sq (Hh_sl hX h0))
      (Hh_cont.continuousAt.div continuousAt_id h0) rfl
  refine h1.congr ?_
  filter_upwards [Hh_cont.continuousAt.eventually_ne (Hh_ne hX h0)] with Y hY
  unfold gX; rw [if_neg hY]

/-- the second coordinate -/
noncomputable def w1 (y : ℂ) : ℂ := y * gX (y * y)

theorem w1_sq (y : ℂ) : w1 y * w1 y = Hh (y * y) := by
  unfold w1
  by_cases h : y = 0
  · simp [h, Hh_zero]
  · have := gX_sq (X := y * y) (fun _ => trivial) (mul_ne_zero h h)
    rw [mul_mul_mul_comm, this]
    field_simp

theorem w1_neg (y : ℂ) : w1 (-y) = - w1 y := by unfold w1; rw [neg_mul_neg]; ring

theorem w1_ne {y : ℂ} (hy : y ∈ DD) (h0 : y ≠ 0) : w1 y ≠ 0 :=
  mul_ne_zero h0 (gX_ne hy (mul_ne_zero h0 h0))

theorem w1_cont {y : ℂ} (hy : y ∈ DD) : ContinuousAt w1 y := by
  by_cases h : y = 0
  · subst h
    have h1 : Tendsto (fun y => ‖w1 y‖ ^ 2) (𝓝 0) (𝓝 0) := by
      have : (fun y => ‖w1 y‖ ^ 2) = fun y => ‖Hh (y * y)‖ := by
        funext y; rw [← w1_sq, norm_mul, _root_.sq]
      rw [this]
      have h2 : ContinuousAt (fun y : ℂ => ‖Hh (y * y)‖) 0 :=
        (Hh_cont.comp (continuous_id.mul continuous_id)).norm.continuousAt
      have h3 := h2.tendsto
      simpa [Hh_zero] using h3
    have h2 := h1.sqrt
    rw [Real.sqrt_zero] at h2
    have h3 : Tendsto (fun y => ‖w1 y‖) (𝓝 0) (𝓝 0) := by
      refine h2.congr fun y => ?_
      exact Real.sqrt_sq (norm_nonneg _)
    have h4 : w1 0 = 0 := by simp [w1]
    rw [ContinuousAt, h4]
    exact tendsto_zero_iff_norm_tendsto_zero.2 h3
  · exact continuousAt_id.mul (ContinuousAt.comp_of_eq (g := gX) (f := fun y : ℂ => y * y)
      (gX_cont hy (mul_ne_zero h h)) (by fun_prop) rfl)

/-- the surface -/
def MS : Set (ℂ × ℂ) := {p | ‖p.1‖ = 1 ∧ ‖1 + (p.1.im : ℂ) + I * (p.2 * p.2)‖ = 1}

/-- the first angle -/
noncomputable def uu (p : ℂ × ℂ) : ℂ := 1 + (p.1.im : ℂ) + I * (p.2 * p.2)

theorem uu_re (p : ℂ × ℂ) : (uu p).re = 1 + p.1.im - (p.2 * p.2).im := by
  unfold uu
  rw [add_re, add_re, one_re, ofReal_re, I_mul_re]; ring
theorem uu_im (p : ℂ × ℂ) : (uu p).im = (p.2 * p.2).re := by
  unfold uu
  rw [add_im, add_im, one_im, ofReal_im, I_mul_im]; ring

noncomputable def ex (t : ℝ) : ℂ := Complex.exp ((Real.pi * t : ℝ) * I)

theorem ex_norm (t : ℝ) : ‖ex t‖ = 1 := by unfold ex; exact norm_exp_ofReal_mul_I _
theorem ex_re (t : ℝ) : (ex t).re = Real.cos (Real.pi * t) := by unfold ex; exact exp_ofReal_mul_I_re _
theorem ex_im (t : ℝ) : (ex t).im = Real.sin (Real.pi * t) := by unfold ex; exact exp_ofReal_mul_I_im _
theorem ex_cont : Continuous ex := by unfold ex; fun_prop
theorem ex_add (a b : ℝ) : ex (a + b) = ex a * ex b := by
  unfold ex; rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem ex_ne (t : ℝ) : ex t ≠ 0 := Complex.exp_ne_zero _
theorem ex_sub (a b : ℝ) : ex (a - b) = ex a / ex b := by
  rw [eq_div_iff (ex_ne b), ← ex_add]; congr 1; ring
theorem ex_eq {a b : ℝ} (h : ex a = ex b) : ∃ m : ℤ, b = a + 2 * m := by
  unfold ex at h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h.symm
  refine ⟨m, ?_⟩
  have h1 := congrArg Complex.im hm
  simp at h1
  have hp := Real.pi_pos.ne'
  have h2 : Real.pi * b = Real.pi * (a + 2 * m) := by linarith
  exact mul_left_cancel₀ hp h2
theorem ex_one : ex 1 = -1 := by unfold ex; simp
theorem ex_arg (t : ℝ) (h1 : -1 < t) (h2 : t ≤ 1) : (ex t).arg = Real.pi * t := by
  unfold ex
  have := Real.pi_pos
  rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨by nlinarith, by nlinarith⟩]
theorem ex_of_arg {z : ℂ} (h : ‖z‖ = 1) : ex (z.arg / Real.pi) = z := by
  unfold ex
  rw [mul_div_cancel₀ _ Real.pi_pos.ne']
  have := Complex.norm_mul_exp_arg_mul_I z
  rwa [h, ofReal_one, one_mul] at this

theorem uu_param (b : ℝ) (y : ℂ) : uu (ex ((y * y).im / 2), w1 y) = ex (y * y).re := by
  apply Complex.ext
  · rw [uu_re, ex_re]
    simp only
    rw [w1_sq, Hh_im, ex_im, mul_div_assoc]; ring
  · rw [uu_im, ex_im]
    simp only
    rw [w1_sq, Hh_re]

theorem P1_mem (y : ℂ) : (ex ((y * y).im / 2), w1 y) ∈ MS := by
  refine ⟨ex_norm _, ?_⟩
  have := uu_param 0 y
  unfold uu at this
  rw [this]; exact ex_norm _

abbrev MM : Type := MS

/-- the first parametrization -/
noncomputable def P1 (y : ℂ) : MM := ⟨(ex ((y * y).im / 2), w1 y), P1_mem y⟩

/-- the symmetry -/
noncomputable def rh (p : MM) : MM := ⟨(-(starRingEnd ℂ) p.1.1, p.1.2), by
  obtain ⟨h1, h2⟩ := p.2
  refine ⟨by simpa using h1, ?_⟩
  simpa using h2⟩

theorem rh_rh (p : MM) : rh (rh p) = p := by
  apply Subtype.ext; apply Prod.ext <;> simp [rh]

theorem rh_cont : Continuous rh := by unfold rh; fun_prop

noncomputable def rhH : MM ≃ₜ MM where
  toFun := rh
  invFun := rh
  left_inv := rh_rh
  right_inv := rh_rh
  continuous_toFun := rh_cont
  continuous_invFun := rh_cont

/-- the sign symmetry -/
noncomputable def io (p : MM) : MM := ⟨(p.1.1, -p.1.2), by
  obtain ⟨h1, h2⟩ := p.2
  refine ⟨h1, ?_⟩
  simpa using h2⟩

theorem io_io (p : MM) : io (io p) = p := by apply Subtype.ext; apply Prod.ext <;> simp [io]
theorem io_cont : Continuous io := by unfold io; fun_prop

noncomputable def P2 (y : ℂ) : MM := rh (P1 ((starRingEnd ℂ) y))

noncomputable def PP (i : Bool) (y : ℂ) : MM := if i then P2 y else P1 y

theorem PP_neg (i : Bool) (y : ℂ) : PP i (-y) = io (PP i y) := by
  cases i
  · simp only [PP, Bool.false_eq_true, if_false]
    apply Subtype.ext
    simp only [P1, io, w1_neg, neg_mul_neg]
  · simp only [PP, if_true, P2]
    apply Subtype.ext
    simp only [P1, io, rh, map_neg, w1_neg, neg_mul_neg]

theorem DD_conj {y : ℂ} (h : y ∈ DD) : (starRingEnd ℂ) y ∈ DD := by
  have e : (starRingEnd ℂ) y * (starRingEnd ℂ) y = (starRingEnd ℂ) (y * y) := by simp
  show BX' _
  rw [e]
  refine ⟨by rw [conj_re]; exact h.1, by rw [conj_im, abs_neg]; exact h.2⟩

theorem P1_cont {y : ℂ} (hy : y ∈ DD) : ContinuousAt P1 y := by
  have h : ContinuousAt (fun y => (ex ((y * y).im / 2), w1 y)) y := by
    refine ContinuousAt.prodMk ?_ (w1_cont hy)
    exact (ex_cont.comp (by fun_prop : Continuous fun y : ℂ => (y * y).im / 2)).continuousAt
  exact (Topology.IsInducing.subtypeVal.continuousAt_iff).2 h

theorem PP_cont (i : Bool) {y : ℂ} (hy : y ∈ DD) : ContinuousAt (PP i) y := by
  cases i
  · have : PP false = P1 := by funext y; simp [PP]
    rw [this]; exact P1_cont hy
  · have : PP true = fun y => rh (P1 ((starRingEnd ℂ) y)) := by funext y; simp [PP, P2]
    rw [this]
    exact rh_cont.continuousAt.comp (ContinuousAt.comp_of_eq (P1_cont (DD_conj hy)) continuous_conj.continuousAt rfl)

theorem uu_rh (p : MM) : uu (rh p).1 = uu p.1 := by simp [uu, rh]

theorem uu_PP (i : Bool) (y : ℂ) : uu (PP i y).1 = ex (y * y).re := by
  cases i
  · exact uu_param 0 y
  · have : PP true y = rh (P1 ((starRingEnd ℂ) y)) := by simp [PP, P2]
    rw [this, uu_rh]
    have := uu_param 0 ((starRingEnd ℂ) y)
    rw [show (P1 ((starRingEnd ℂ) y)).1 = (ex (((starRingEnd ℂ) y * (starRingEnd ℂ) y).im / 2), w1 ((starRingEnd ℂ) y)) from rfl,
      this]
    congr 1; simp

theorem s_P1 (y : ℂ) : (PP false y).1.1 = ex ((y * y).im / 2) := by simp [PP, P1]

theorem s_P2 (y : ℂ) : (PP true y).1.1 = ex ((y * y).im / 2 + 1) := by
  have e1 : (PP true y).1.1 = -(starRingEnd ℂ) (ex (((starRingEnd ℂ) y * (starRingEnd ℂ) y).im / 2)) := by
    simp [PP, P2, rh, P1]
  rw [e1, ex_add, ex_one, mul_neg_one]
  congr 1
  apply Complex.ext
  · rw [conj_re, ex_re, ex_re, ← Real.cos_neg]; congr 1; simp; ring
  · rw [conj_im, ex_im, ex_im, ← Real.sin_neg]; congr 1; simp; ring

theorem PP_lat (i j : Bool) (y1 y2 : ℂ) (h : PP i y1 = PP j y2) :
    ∃ m n : ℤ, y2 * y2 = y1 * y1 + (2 * m + 2 * n * I) ∧ (i ≠ j → n ≠ 0) := by
  have h1 : ex (y1 * y1).re = ex (y2 * y2).re := by rw [← uu_PP i, ← uu_PP j, h]
  obtain ⟨m, hm⟩ := ex_eq h1
  have key : ∀ n : ℤ, (y2 * y2).im = (y1 * y1).im + 2 * n →
      y2 * y2 = y1 * y1 + (2 * m + 2 * n * I) := by
    intro n hn
    apply Complex.ext
    · rw [hm]; simp
    · rw [hn]; simp
  have hs : (PP i y1).1.1 = (PP j y2).1.1 := by rw [h]
  cases i <;> cases j
  · rw [s_P1, s_P1] at hs
    obtain ⟨n, hn⟩ := ex_eq hs
    exact ⟨m, 2 * n, key _ (by push_cast; linarith), fun h => absurd rfl h⟩
  · rw [s_P1, s_P2] at hs
    obtain ⟨n, hn⟩ := ex_eq hs
    exact ⟨m, 2 * n - 1, key _ (by push_cast; linarith), fun _ => by omega⟩
  · rw [s_P2, s_P1] at hs
    obtain ⟨n, hn⟩ := ex_eq hs
    exact ⟨m, 2 * n + 1, key _ (by push_cast; linarith), fun _ => by omega⟩
  · rw [s_P2, s_P2] at hs
    obtain ⟨n, hn⟩ := ex_eq hs
    exact ⟨m, 2 * n, key _ (by push_cast; linarith), fun h => absurd rfl h⟩

/-- the inverse construction -/
theorem P1_inv (p : MM) (X : ℂ) (hX : BX' X) (h1 : uu p.1 = ex X.re) (h2 : p.1.1 = ex (X.im / 2)) :
    (p.1.2 / gX X) * (p.1.2 / gX X) = X ∧ P1 (p.1.2 / gX X) = p := by
  have hw : p.1.2 * p.1.2 = Hh X := by
    have hr := congrArg Complex.re h1
    have hi := congrArg Complex.im h1
    rw [uu_re, ex_re, h2, ex_im, ← mul_div_assoc] at hr
    rw [uu_im, ex_im] at hi
    apply Complex.ext
    · rw [Hh_re]; exact hi
    · rw [Hh_im]; linarith
  have hsq : (p.1.2 / gX X) * (p.1.2 / gX X) = X := by
    by_cases h0 : X = 0
    · rw [h0] at hw ⊢
      rw [Hh_zero, mul_self_eq_zero] at hw
      rw [hw]; simp
    · rw [div_mul_div_comm, hw, gX_sq (fun _ => trivial) h0]
      have := Hh_ne hX h0
      field_simp
  refine ⟨hsq, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · show ex _ = _
    rw [hsq, h2]
  · show w1 _ = _
    unfold w1
    rw [hsq]
    by_cases h0 : X = 0
    · rw [h0] at hw ⊢
      rw [Hh_zero, mul_self_eq_zero] at hw
      rw [hw]; simp
    · exact div_mul_cancel₀ _ (gX_ne hX h0)

theorem P1_left {y : ℂ} (hy : y ∈ DD) : w1 y / gX (y * y) = y := by
  unfold w1
  by_cases h : y = 0
  · simp [h]
  · exact mul_div_cancel_right₀ _ (gX_ne hy (mul_ne_zero h h))

end OX
end M_M1

section M_M2
open Complex Filter Topology
namespace OX

theorem ex_sl {t : ℝ} (h1 : |t| < 1) : ex t ∈ slitPlane := by
  rw [abs_lt] at h1
  rw [mem_slitPlane_iff_arg]
  refine ⟨?_, ex_ne t⟩
  rw [ex_arg t h1.1 h1.2.le]
  have := Real.pi_pos
  nlinarith

theorem arg_lt {z : ℂ} (h : z ∈ slitPlane) : |z.arg / Real.pi| < 1 := by
  have h1 := (mem_slitPlane_iff_arg.1 h).1
  have hp := Real.pi_pos
  rw [abs_div, abs_of_pos hp, div_lt_one hp, abs_lt]
  exact ⟨neg_pi_lt_arg z, lt_of_le_of_ne (arg_le_pi z) h1⟩

theorem uu_cont : Continuous uu := by unfold uu; fun_prop

theorem uu_norm (p : MM) : ‖uu p.1‖ = 1 := p.2.2

section
variable (a0 b0 : ℝ)

noncomputable def Xf (p : ℂ × ℂ) : ℂ :=
  ((a0 + (uu p / ex a0).arg / Real.pi : ℝ) : ℂ) + ((b0 + 2 * ((p.1 / ex (b0 / 2)).arg / Real.pi) : ℝ) : ℂ) * I

theorem Xf_re (p) : (Xf a0 b0 p).re = a0 + (uu p / ex a0).arg / Real.pi := by
  simp only [Xf, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
theorem Xf_im (p) : (Xf a0 b0 p).im = b0 + 2 * ((p.1 / ex (b0 / 2)).arg / Real.pi) := by
  simp only [Xf, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]

theorem Xf_u (p : MM) : uu p.1 = ex (Xf a0 b0 p.1).re := by
  rw [Xf_re, ex_add, ex_of_arg, mul_div_cancel₀ _ (ex_ne a0)]
  rw [norm_div, uu_norm, ex_norm, div_one]

theorem Xf_s (p : MM) : p.1.1 = ex ((Xf a0 b0 p.1).im / 2) := by
  rw [Xf_im, show (b0 + 2 * ((p.1.1 / ex (b0 / 2)).arg / Real.pi)) / 2 =
    b0 / 2 + (p.1.1 / ex (b0 / 2)).arg / Real.pi by ring, ex_add, ex_of_arg, mul_div_cancel₀ _ (ex_ne _)]
  rw [norm_div, p.2.1, ex_norm, div_one]

theorem Xf_P1 (y : ℂ) (h1 : |(y * y).re - a0| < 1) (h2 : |(y * y).im - b0| < 2) :
    Xf a0 b0 (P1 y).1 = y * y := by
  have hp := Real.pi_pos.ne'
  have e1 : uu (P1 y).1 = ex (y * y).re := uu_param 0 y
  have e2 : (P1 y).1.1 = ex ((y * y).im / 2) := rfl
  rw [abs_lt] at h1 h2
  apply Complex.ext
  · rw [Xf_re, e1, ← ex_sub, ex_arg _ h1.1 h1.2.le]; field_simp; ring
  · rw [Xf_im, e2, ← ex_sub, ex_arg _ (by linarith) (by linarith)]; field_simp; ring

def Tg : Set MM := {p | uu p.1 / ex a0 ∈ slitPlane ∧ p.1.1 / ex (b0 / 2) ∈ slitPlane ∧ BX' (Xf a0 b0 p.1)}

theorem Xf_cont {p : MM} (h1 : uu p.1 / ex a0 ∈ slitPlane) (h2 : p.1.1 / ex (b0 / 2) ∈ slitPlane) :
    ContinuousAt (fun p : MM => Xf a0 b0 p.1) p := by
  have c1 : ContinuousAt (fun p : MM => (uu p.1 / ex a0).arg) p :=
    ContinuousAt.comp_of_eq (continuousAt_arg h1)
      ((uu_cont.comp continuous_subtype_val).div_const _).continuousAt rfl
  have c2 : ContinuousAt (fun p : MM => (p.1.1 / ex (b0 / 2)).arg) p :=
    ContinuousAt.comp_of_eq (continuousAt_arg h2)
      ((continuous_fst.comp continuous_subtype_val).div_const _).continuousAt rfl
  unfold Xf
  refine ContinuousAt.add ?_ (ContinuousAt.mul ?_ continuousAt_const)
  · exact continuous_ofReal.continuousAt.comp ((c1.div_const _).const_add _)
  · exact continuous_ofReal.continuousAt.comp (((c2.div_const _).const_mul _).const_add _)

theorem BX_open : IsOpen {x : ℂ | BX' x} := by
  have h1 : IsOpen {y : ℂ | |y.re| < 9 / 8} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {y : ℂ | |y.im| < 9 / 8} := isOpen_lt (by fun_prop) continuous_const
  exact h1.inter h2

theorem Tg_open : IsOpen (Tg a0 b0) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨h1, h2, h3⟩
  have c1 : ContinuousAt (fun p : MM => uu p.1 / ex a0) p :=
    ((uu_cont.comp continuous_subtype_val).div_const _).continuousAt
  have c2 : ContinuousAt (fun p : MM => p.1.1 / ex (b0 / 2)) p :=
    ((continuous_fst.comp continuous_subtype_val).div_const _).continuousAt
  filter_upwards [c1.eventually (isOpen_slitPlane.mem_nhds h1), c2.eventually (isOpen_slitPlane.mem_nhds h2),
    (Xf_cont a0 b0 h1 h2).eventually (BX_open.mem_nhds h3)] with q a1 a2 a3
  exact ⟨a1, a2, a3⟩

noncomputable def inv1 (p : MM) : ℂ := p.1.2 / gX (Xf a0 b0 p.1)

theorem inv1_sq {p : MM} (h : BX' (Xf a0 b0 p.1)) : inv1 a0 b0 p * inv1 a0 b0 p = Xf a0 b0 p.1 ∧
    P1 (inv1 a0 b0 p) = p := P1_inv p _ h (Xf_u a0 b0 p) (Xf_s a0 b0 p)

theorem inv1_cont {p : MM} (h : p ∈ Tg a0 b0) : ContinuousAt (inv1 a0 b0) p := by
  have hX := Xf_cont a0 b0 h.1 h.2.1
  by_cases h0 : Xf a0 b0 p.1 = 0
  · have e0 : inv1 a0 b0 p = 0 := by
      have := (inv1_sq a0 b0 h.2.2).1
      rw [h0, mul_self_eq_zero] at this; exact this
    rw [ContinuousAt, e0, tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun q : MM => ‖Xf a0 b0 q.1‖) (𝓝 p) (𝓝 0) := by
      have := hX.norm.tendsto; rwa [h0, norm_zero] at this
    have h2 := h1.sqrt
    rw [Real.sqrt_zero] at h2
    refine h2.congr' ?_
    filter_upwards [(Tg_open a0 b0).mem_nhds h] with q hq
    rw [← (inv1_sq a0 b0 hq.2.2).1, norm_mul, Real.sqrt_mul_self (norm_nonneg _)]
  · refine ContinuousAt.div (continuous_snd.comp continuous_subtype_val).continuousAt
      (ContinuousAt.comp_of_eq (gX_cont h.2.2 h0) hX rfl) (gX_ne h.2.2 h0)

/-- local inverse of the first parametrization -/
noncomputable def eP : OpenPartialHomeomorph ℂ MM where
  toFun := P1
  invFun := inv1 a0 b0
  source := {z | z ∈ DD ∧ |(z * z).re - a0| < 1 ∧ |(z * z).im - b0| < 2}
  target := Tg a0 b0
  map_source' := by
    rintro z ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · have e1 : uu (P1 z).1 = ex (z * z).re := uu_param 0 z
      rw [e1, ← ex_sub]; exact ex_sl h2
    · show ex ((z * z).im / 2) / _ ∈ _
      rw [← ex_sub]
      refine ex_sl ?_
      rw [show (z * z).im / 2 - b0 / 2 = ((z * z).im - b0) / 2 by ring, abs_div, abs_two]
      linarith
    · rw [Xf_P1 a0 b0 z h2 h3]; exact h1
  map_target' := by
    rintro p ⟨h1, h2, h3⟩
    have hs := (inv1_sq a0 b0 h3).1
    refine ⟨?_, ?_, ?_⟩
    · show BX' _; rw [hs]; exact h3
    · rw [hs, Xf_re, add_sub_cancel_left]; exact arg_lt h1
    · rw [hs, Xf_im, add_sub_cancel_left, abs_mul, abs_two]
      have := arg_lt h2
      linarith
  left_inv' := by
    rintro z ⟨h1, h2, h3⟩
    unfold inv1
    rw [Xf_P1 a0 b0 z h2 h3]
    exact P1_left h1
  right_inv' := by
    rintro p ⟨h1, h2, h3⟩
    exact (inv1_sq a0 b0 h3).2
  open_source := by
    have h1 : IsOpen {z : ℂ | |(z * z).re - a0| < 1} := isOpen_lt (by fun_prop) continuous_const
    have h2 : IsOpen {z : ℂ | |(z * z).im - b0| < 2} := isOpen_lt (by fun_prop) continuous_const
    exact DD_open.inter (h1.inter h2)
  open_target := Tg_open a0 b0
  continuousOn_toFun := fun z hz => (P1_cont hz.1).continuousWithinAt
  continuousOn_invFun := fun p hp => (inv1_cont a0 b0 hp).continuousWithinAt
end

theorem PP_loc (i : Bool) (y : ℂ) (hy : y ∈ DD) : ∃ e : OpenPartialHomeomorph ℂ MM, y ∈ e.source ∧
    e.source ⊆ DD ∧ ∀ z ∈ e.source, e z = PP i z := by
  cases i
  · refine ⟨eP (y * y).re (y * y).im, ⟨hy, by simp, by simp⟩, fun z hz => hz.1, fun z hz => ?_⟩
    simp only [PP, Bool.false_eq_true, if_false]; rfl
  · set y' := (starRingEnd ℂ) y with hy'
    have h' : y' ∈ DD := DD_conj hy
    refine ⟨(Complex.conjCLE.toHomeomorph.transOpenPartialHomeomorph
      (eP (y' * y').re (y' * y').im)).transHomeomorph rhH, ?_, ?_, ?_⟩
    · exact ⟨h', by simp [hy'], by simp [hy']⟩
    · intro z hz
      have := DD_conj hz.1
      simpa using this
    · intro z hz
      simp only [PP, if_true]; rfl

theorem P1_cov (p : MM) (h : 0 ≤ p.1.1.re) : ∃ y : ℂ, |(y * y).re| ≤ 1 ∧ |(y * y).im| ≤ 1 ∧ P1 y = p := by
  have hp := Real.pi_pos
  set X : ℂ := (((uu p.1).arg / Real.pi : ℝ) : ℂ) + ((2 * (p.1.1.arg / Real.pi) : ℝ) : ℂ) * I with hX
  have hr : X.re = (uu p.1).arg / Real.pi := by
    simp only [hX, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  have hi : X.im = 2 * (p.1.1.arg / Real.pi) := by
    simp only [hX, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
  have b1 : |X.re| ≤ 1 := by
    rw [hr, abs_div, abs_of_pos hp, div_le_one hp]; exact abs_arg_le_pi _
  have b2 : |X.im| ≤ 1 := by
    have := abs_arg_le_pi_div_two_iff.2 h
    rw [hi, abs_mul, abs_two, abs_div, abs_of_pos hp, ← mul_div_assoc, div_le_one hp]; linarith
  have hB : BX' X := ⟨b1.trans_lt (by norm_num), b2.trans_lt (by norm_num)⟩
  obtain ⟨h1, h2⟩ := P1_inv p X hB (by rw [hr, ex_of_arg (uu_norm p)])
    (by rw [hi, mul_div_cancel_left₀ _ two_ne_zero, ex_of_arg p.2.1])
  exact ⟨_, by rw [h1]; exact b1, by rw [h1]; exact b2, h2⟩

theorem PP_cov (p : MM) : ∃ (i : Bool) (y : ℂ), |(y * y).re| ≤ 1 ∧ |(y * y).im| ≤ 1 ∧ PP i y = p := by
  by_cases h : 0 ≤ p.1.1.re
  · obtain ⟨y, h1, h2, h3⟩ := P1_cov p h
    exact ⟨false, y, h1, h2, by simp only [PP, Bool.false_eq_true, if_false]; exact h3⟩
  · push Not at h
    obtain ⟨y, h1, h2, h3⟩ := P1_cov (rh p) (by simp [rh]; exact h.le)
    have e : (starRingEnd ℂ) y * (starRingEnd ℂ) y = (starRingEnd ℂ) (y * y) := by simp
    refine ⟨true, (starRingEnd ℂ) y, by rw [e, conj_re]; exact h1, by rw [e, conj_im, abs_neg]; exact h2, ?_⟩
    simp only [PP, if_true, P2, conj_conj]
    rw [h3, rh_rh]

theorem PP_Cov : Cov PP where
  loc := PP_loc
  lat := fun i j y1 y2 _ _ h => PP_lat i j y1 y2 h
  cov := PP_cov

theorem MS_closed : IsClosed MS := by
  refine (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)

instance MM_compact : CompactSpace MM := by
  rw [← isCompact_iff_compactSpace]
  refine Metric.isCompact_of_isClosed_isBounded MS_closed ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℂ × ℂ)) (r := 2)).subset ?_
  rintro p ⟨h1, h2⟩
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  refine ⟨by rw [h1]; norm_num, ?_⟩
  have h3 : ‖p.2‖ * ‖p.2‖ ≤ 3 := by
    have e : I * (p.2 * p.2) = (1 + (p.1.im : ℂ) + I * (p.2 * p.2)) - 1 - (p.1.im : ℂ) := by ring
    have : ‖I * (p.2 * p.2)‖ ≤ 1 + 1 + 1 := by
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
      · rw [h2, norm_one]
      · rw [norm_real]; exact (abs_im_le_norm _).trans h1.le
    rw [norm_mul, norm_I, one_mul, norm_mul] at this
    linarith
  nlinarith [norm_nonneg p.2]

/-- the segment from the centre -/
theorem DD_star {y : ℂ} (hy : y ∈ DD) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t : ℂ) * y ∈ DD := by
  have e : (t : ℂ) * y * (t * y) = ((t * t : ℝ) : ℂ) * (y * y) := by push_cast; ring
  have ht : |t * t| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; nlinarith
  show BX' _
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [re_ofReal_mul, abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ht) hy.1
  · rw [im_ofReal_mul, abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ht) hy.2

theorem DD_zero : (0 : ℂ) ∈ DD := by show BX' _; constructor <;> simp

theorem DD_of_le {y : ℂ} (h1 : |(y * y).re| ≤ 1) (h2 : |(y * y).im| ≤ 1) : y ∈ DD :=
  ⟨h1.trans_lt (by norm_num), h2.trans_lt (by norm_num)⟩

theorem PP_join (i : Bool) {y : ℂ} (hy : y ∈ DD) : Joined (PP i 0) (PP i y) := by
  refine ⟨⟨⟨fun t => PP i ((t : ℝ) * y), ?_⟩, by simp, by simp⟩⟩
  rw [continuous_iff_continuousAt]
  intro t
  exact ContinuousAt.comp_of_eq (PP_cont i (DD_star hy t.2.1 t.2.2)) (by fun_prop) rfl

theorem PP_cross : ∃ y y', y ∈ DD ∧ y' ∈ DD ∧ PP false y = PP true y' := by
  have hI : BX' I := by constructor <;> simp; norm_num
  have hy' : sq (-I) * sq (-I) = -I := sq_mul (neg_ne_zero.2 I_ne_zero)
  obtain ⟨h1, h2⟩ := P1_inv (PP true (sq (-I))) I hI (by rw [uu_PP, hy']; simp)
    (by rw [s_P2, hy']; congr 1; simp; norm_num)
  have a1 : (PP true (sq (-I))).1.2 / gX I ∈ DD := by show BX' _; rw [h1]; exact hI
  have a2 : sq (-I) ∈ DD := by show BX' _; rw [hy']; constructor <;> simp; norm_num
  refine ⟨_, sq (-I), a1, a2, ?_⟩
  simp only [PP, Bool.false_eq_true, if_false]; exact h2

instance MM_path : PathConnectedSpace MM := by
  rw [pathConnectedSpace_iff_univ]
  have key : ∀ p : MM, Joined (PP false 0) p := by
    intro p
    obtain ⟨i, y, h1, h2, rfl⟩ := PP_cov p
    have hy := DD_of_le h1 h2
    cases i
    · exact PP_join false hy
    · obtain ⟨z, z', hz, hz', h⟩ := PP_cross
      have := (PP_join false hz)
      rw [h] at this
      exact (this.trans (PP_join true hz').symm).trans (PP_join true hy)
  exact ⟨PP false 0, trivial, fun {p} _ => joinedIn_univ.2 (key p)⟩

theorem MM_geo : ∃ (A : OMA.S_mo_315246.Atlas 2 MM) (Γ : OMA.S_mo_315246.Symbols MM),
    OMA.S_mo_315246.Oriented A ∧ OMA.S_mo_315246.Straight A Γ ∧ OMA.S_mo_315246.Weyl A Γ ∧
      ¬ OMA.S_mo_315246.Riemannian A Γ := cov_main PP_Cov

end OX
end M_M2

section M_H1
open Filter Topology unitInterval
namespace OX

/-- additive homotopy invariant functions on paths -/
structure PF (M : Type) [TopologicalSpace M] (A : Type) [AddCommGroup A] where
  f : ∀ {a b : M}, Path a b → A
  trans : ∀ {a b c : M} (p : Path a b) (q : Path b c), f (p.trans q) = f p + f q
  hom : ∀ {a b : M} (p q : Path a b), p.Homotopic q → f p = f q

namespace PF
variable {M : Type} [TopologicalSpace M] {A B : Type} [AddCommGroup A] [AddCommGroup B]

theorem refl (Φ : PF M A) (a : M) : Φ.f (Path.refl a) = 0 := by
  have h := Φ.trans (Path.refl a) (Path.refl a)
  rw [Path.refl_trans_refl] at h
  simpa using h

theorem symm (Φ : PF M A) {a b : M} (p : Path a b) : Φ.f p.symm = - Φ.f p := by
  have h := Φ.trans p p.symm
  have h2 : (Path.refl a).Homotopic (p.trans p.symm) := ⟨Path.Homotopy.reflTransSymm p⟩
  rw [← Φ.hom _ _ h2, Φ.refl] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem congr (Φ : PF M A) {a b a' b' : M} (p : Path a b) (q : Path a' b') (h : ∀ t, p t = q t) :
    Φ.f p = Φ.f q := by
  have h0 : a = a' := by have := h 0; simpa using this
  have h1 : b = b' := by have := h 1; simpa using this
  subst h0; subst h1
  congr 1
  ext t; exact h t

def map (ψ : A →+ B) (Φ : PF M A) : PF M B where
  f := fun p => ψ (Φ.f p)
  trans := fun p q => by rw [Φ.trans, map_add]
  hom := fun p q h => by rw [Φ.hom p q h]

theorem sub (Φ : PF M A) {a b : M} (γ : Path a b) (t0 t1 t2 : I) :
    Φ.f (γ.subpath t0 t2) = Φ.f (γ.subpath t0 t1) + Φ.f (γ.subpath t1 t2) := by
  rw [← Φ.trans]
  exact (Φ.hom _ _ ⟨Path.Homotopy.subpathTransSubpath γ t0 t1 t2⟩).symm

/-- a local potential is a global one -/
theorem global (Φ : PF M A) (F : M → A)
    (hF : ∀ p : M, ∃ U ∈ 𝓝 p, ∀ q, ∀ δ : Path p q, (∀ t, δ t ∈ U) → Φ.f δ = F q - F p)
    {a b : M} (γ : Path a b) : Φ.f γ = F b - F a := by
  have key : IsLocallyConstant (fun t : I => Φ.f (γ.subpath 0 t) - F (γ t)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t0
    obtain ⟨U, hU, h⟩ := hF (γ t0)
    have h1 : γ ⁻¹' U ∈ 𝓝 t0 := γ.continuous.continuousAt hU
    obtain ⟨b1, c1, -, hV, hVU⟩ := exists_Icc_mem_subset_of_mem_nhds h1
    filter_upwards [hV] with t ht
    have h2 := h (γ t) (γ.subpath t0 t) (by
      intro s
      have : γ.subpath t0 t s ∈ Set.range (γ.subpath t0 t) := ⟨s, rfl⟩
      rw [Path.range_subpath] at this
      obtain ⟨r, hr, hr2⟩ := this
      rw [← hr2]
      exact hVU (Set.ordConnected_Icc.uIcc_subset (mem_of_mem_nhds hV) ht hr))
    rw [Φ.sub γ 0 t0 t, h2]; abel
  have h3 := key.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ 1)
  have h5 : F (γ 0) = F a := by rw [γ.source]
  have h6 : F (γ 1) = F b := by rw [γ.target]
  rw [Path.subpath_self, Φ.refl, h5, h6] at h3
  have h4 : Φ.f (γ.subpath 0 1) = Φ.f γ := Φ.congr _ _ (by intro t; simp)
  rw [h4] at h3
  rw [eq_sub_iff_add_eq]
  have : Φ.f γ = 0 - F a + F b := by rw [h3]; abel
  rw [this]; abel

end PF

section wind
variable {M : Type} [TopologicalSpace M]

noncomputable def lft (θ : C(M, Circle)) {a b : M} (γ : Path a b) (e : ℝ) (h : θ a = Circle.exp e) : C(I, ℝ) :=
  Circle.isCoveringMap_exp.liftPath ((γ.map θ.continuous : Path (θ a) (θ b)) : C(I, Circle)) e
    (by simpa using h)

theorem arg_ex (z : Circle) : z = Circle.exp (Complex.arg z) := (Circle.exp_arg z).symm

theorem lft_eq (θ : C(M, Circle)) {a b : M} (γ : Path a b) (e : ℝ) (h : θ a = Circle.exp e) (l : C(I, ℝ))
    (hl : ∀ t, Circle.exp (l t) = θ (γ t)) : l 1 - l 0 = lft θ γ e h 1 - lft θ γ e h 0 := by
  have h1 : (l + ContinuousMap.const I (e - l 0)) = lft θ γ e h := by
    refine (Circle.isCoveringMap_exp.eq_liftPath_iff' _).2 ⟨?_, by simp⟩
    funext t
    have h0 := hl 0
    rw [γ.source, h] at h0
    simp only [Function.comp_apply, ContinuousMap.add_apply, ContinuousMap.const_apply]
    rw [Circle.exp_add, Circle.exp_sub, h0, div_self', mul_one, hl]
    rfl
  rw [← h1]; simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]; ring

/-- the angle swept along a path -/
noncomputable def wind (θ : C(M, Circle)) : PF M ℝ where
  f := fun {a b} γ => lft θ γ (Complex.arg (θ a)) (arg_ex _) 1 - lft θ γ (Complex.arg (θ a)) (arg_ex _) 0
  trans := by
    intro a b c p q
    set P := lft θ p (Complex.arg (θ a)) (arg_ex _) with hP
    set Q := lft θ q (Complex.arg (θ b)) (arg_ex _) with hQ
    have hPl : ∀ t, Circle.exp (P t) = θ (p t) := fun t =>
      congrFun (Circle.isCoveringMap_exp.liftPath_lifts _ _ _) t
    have hQl : ∀ t, Circle.exp (Q t) = θ (q t) := fun t =>
      congrFun (Circle.isCoveringMap_exp.liftPath_lifts _ _ _) t
    let p' : Path (P 0) (P 1) := ⟨P, rfl, rfl⟩
    let q' : Path (P 1) (P 1 + (Q 1 - Q 0)) :=
      ⟨Q + ContinuousMap.const I (P 1 - Q 0), by simp, by simp; ring⟩
    have hq' : ∀ t, Circle.exp (q' t) = θ (q t) := by
      intro t
      show Circle.exp (Q t + (P 1 - Q 0)) = _
      rw [Circle.exp_add, Circle.exp_sub, hPl, hQl, hQl]; simp
    have := lft_eq θ (p.trans q) (Complex.arg (θ a)) (arg_ex _) (p'.trans q' : C(I, ℝ)) (by
      intro t
      show Circle.exp ((p'.trans q') t) = θ ((p.trans q) t)
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · exact hPl _
      · exact hq' _)
    rw [← this]
    simp only [ContinuousMap.coe_coe, Path.source, Path.target]; ring
  hom := by
    intro a b p q h
    have h1 := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel
      (γ₀ := ((p.map θ.continuous : Path (θ a) (θ b)) : C(I, Circle)))
      (γ₁ := ((q.map θ.continuous : Path (θ a) (θ b)) : C(I, Circle)))
      (h.map θ) (Complex.arg (θ a)) (by simpa using arg_ex _) (by simpa using arg_ex _)
    have h2 : lft θ p (Complex.arg (θ a)) (arg_ex _) 0 = Complex.arg (θ a) :=
      Circle.isCoveringMap_exp.liftPath_zero _ _ _
    have h3 : lft θ q (Complex.arg (θ a)) (arg_ex _) 0 = Complex.arg (θ a) :=
      Circle.isCoveringMap_exp.liftPath_zero _ _ _
    rw [h2, h3]
    exact congrArg (fun x => x - Complex.arg (θ a)) h1

theorem wind_eq (θ : C(M, Circle)) {a b : M} (γ : Path a b) (l : ℝ → ℝ) (hl : Continuous l)
    (h : ∀ t : I, Circle.exp (l t) = θ (γ t)) : (wind θ).f γ = l 1 - l 0 := by
  have := lft_eq θ γ (Complex.arg (θ a)) (arg_ex _) ⟨fun t : I => l t, by fun_prop⟩ h
  simp at this
  exact this.symm
end wind

section univ
variable {M : Type} [TopologicalSpace M] [PathConnectedSpace M] (x : M)

abbrev Ab : Type := Additive (Abelianization (FundamentalGroup M x))

noncomputable def cl (γ : Path x x) : Ab x :=
  Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))

theorem cl_trans (p q : Path x x) : cl x (p.trans q) = cl x p + cl x q := by
  have h : (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.trans q)) : FundamentalGroup M x) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) ∨
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.trans q)) : FundamentalGroup M x) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) := by
    first
    | exact Or.inl rfl
    | exact Or.inr rfl
  unfold cl
  rcases h with h | h
  · rw [h, map_mul, ofMul_mul]
  · rw [h, map_mul, ofMul_mul, add_comm]

theorem cl_hom {p q : Path x x} (h : p.Homotopic q) : cl x p = cl x q := by
  unfold cl; rw [Path.Homotopic.Quotient.eq.2 h]

noncomputable def cpath (a : M) : Path x a := PathConnectedSpace.somePath x a

theorem cl_mid {a b : M} (p : Path x a) (q : Path a b) (c : Path x b) : 
    ∀ (r : Path b x), cl x ((p.trans q).trans r) = cl x ((p.trans q).trans r) := fun _ => rfl

/-- the universal path function -/
noncomputable def univ : PF M (Ab x) where
  f := fun {a b} γ => cl x (((cpath x a).trans γ).trans (cpath x b).symm)
  trans := by
    intro a b c p q
    rw [← cl_trans]
    apply cl_hom
    rw [← Path.Homotopic.Quotient.eq]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (cpath x b)).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  hom := by
    intro a b p q h
    apply cl_hom
    exact ((Path.Homotopic.refl _).hcomp h).hcomp (Path.Homotopic.refl _)

theorem univ_loop (γ : Path x x) : (univ x).f γ = cl x γ := by
  show cl x _ = _
  have h2 := cl_trans x (cpath x x) (cpath x x).symm
  have h3 : cl x ((cpath x x).trans (cpath x x).symm) = cl x (Path.refl x) :=
    cl_hom x (Nonempty.intro (Path.Homotopy.reflTransSymm _).symm)
  have h4 : cl x (Path.refl x) = 0 := by
    have := cl_trans x (Path.refl x) (Path.refl x)
    rw [Path.refl_trans_refl] at this
    simpa using this
  rw [cl_trans, cl_trans]
  rw [h3, h4] at h2
  have : cl x (cpath x x) + cl x γ + cl x (cpath x x).symm =
    cl x γ + (cl x (cpath x x) + cl x (cpath x x).symm) := by abel
  rw [this, ← h2, add_zero]

theorem cl_surj (g : Ab x) : ∃ γ : Path x x, g = cl x γ := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (Additive.toMul g)
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath h)
  refine ⟨γ, ?_⟩
  have h1 : h = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
    have : FundamentalGroup.toPath h = Path.Homotopic.Quotient.mk γ := hγ.symm
    rw [← this]
  unfold cl
  rw [← h1]
  exact (congrArg Additive.ofMul hh).symm

/-- path functions give homomorphisms -/
theorem univ_hom {A : Type} [AddCommGroup A] (W : PF M A) :
    ∃ ω : Ab x →+ A, ∃ h : M → A, ∀ {a b : M} (γ : Path a b), ω ((univ x).f γ) = W.f γ + h a - h b := by
  let F : FundamentalGroup M x → A := fun g => 
    Quotient.lift (s := Path.Homotopic.setoid x x) (fun γ : Path x x => W.f γ) (fun p q h => W.hom p q h)
      (FundamentalGroup.toPath g)
  have hF : ∀ γ : Path x x, F (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = W.f γ := fun γ => rfl
  have hs : ∀ g : FundamentalGroup M x, ∃ γ : Path x x, g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
    intro h
    obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath h)
    refine ⟨γ, ?_⟩
    have : FundamentalGroup.toPath h = Path.Homotopic.Quotient.mk γ := hγ.symm
    rw [← this]
  have hm : ∀ g g', F (g * g') = F g + F g' := by
    intro g g'
    obtain ⟨p, rfl⟩ := hs g
    obtain ⟨q, rfl⟩ := hs g'
    first
    | (have e : (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) *
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) : FundamentalGroup M x) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.trans q)) := rfl
       rw [e, hF, hF, hF, W.trans])
    | (have e : (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) *
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) : FundamentalGroup M x) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.trans p)) := rfl
       rw [e, hF, hF, hF, W.trans, add_comm])
  let F' : FundamentalGroup M x →* Multiplicative A := MonoidHom.mk' (fun g => Multiplicative.ofAdd (F g))
    (fun g g' => by rw [hm]; rfl)
  let ω : Ab x →+ A := MonoidHom.toAdditiveLeft (Abelianization.lift F')
  have hω : ∀ γ : Path x x, ω (cl x γ) = W.f γ := by
    intro γ
    show Multiplicative.toAdd (Abelianization.lift F' (Abelianization.of _)) = _
    rw [Abelianization.lift_apply_of]
    exact hF γ
  refine ⟨ω, fun a => W.f (cpath x a), fun {a b} γ => ?_⟩
  show ω (cl x _) = _
  rw [hω, W.trans, W.trans, W.symm]; abel
end univ
end OX
end M_H1

section M_H2
open Complex Filter Topology
namespace OX

theorem PP_lat2 (i j : Bool) (y1 y2 : ℂ) (h : PP i y1 = PP j y2) :
    ∃ m n : ℤ, y2 * y2 = y1 * y1 + (2 * m + 2 * n * I) ∧ (i = j → Even n) ∧ (i ≠ j → n ≠ 0) := by
  have h1 : ex (y1 * y1).re = ex (y2 * y2).re := by rw [← uu_PP i, ← uu_PP j, h]
  obtain ⟨m, hm⟩ := ex_eq h1
  have key : ∀ n : ℤ, (y2 * y2).im = (y1 * y1).im + 2 * n →
      y2 * y2 = y1 * y1 + (2 * m + 2 * n * I) := by
    intro n hn
    apply Complex.ext
    · rw [hm]; simp
    · rw [hn]; simp
  have hs : (PP i y1).1.1 = (PP j y2).1.1 := by rw [h]
  cases i <;> cases j
  · rw [s_P1, s_P1] at hs
    obtain ⟨n, hn⟩ := ex_eq hs
    exact ⟨m, 2 * n, key _ (by push_cast; linarith), fun _ => even_two_mul n, fun h => absurd rfl h⟩
  · rw [s_P1, s_P2] at hs
    obtain ⟨n, hn⟩ := ex_eq hs
    exact ⟨m, 2 * n - 1, key _ (by push_cast; linarith), fun h => by simp at h, fun _ => by omega⟩
  · rw [s_P2, s_P1] at hs
    obtain ⟨n, hn⟩ := ex_eq hs
    exact ⟨m, 2 * n + 1, key _ (by push_cast; linarith), fun h => by simp at h, fun _ => by omega⟩
  · rw [s_P2, s_P2] at hs
    obtain ⟨n, hn⟩ := ex_eq hs
    exact ⟨m, 2 * n, key _ (by push_cast; linarith), fun _ => even_two_mul n, fun h => absurd rfl h⟩

/-! ### the two square root branches over the strips -/

theorem ST_DD {x : ℂ} (h : ST x) : BX' x ∧ BX' (x + 2) := by
  have h1 := abs_lt.1 h.1
  refine ⟨⟨abs_lt.2 ⟨by linarith, by linarith⟩, h.2⟩, ⟨?_, by simpa using h.2⟩⟩
  rw [add_re, re_ofNat]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem SU_DD {x : ℂ} (h : SU x) : BX' x ∧ BX' (x + 2 * I) := by
  have h1 := abs_lt.1 h.1
  refine ⟨⟨h.2, abs_lt.2 ⟨by linarith, by linarith⟩⟩, ⟨by simpa using h.2, ?_⟩⟩
  have : (x + 2 * I).im = x.im + 2 := by simp
  rw [this]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem ST_a {x : ℂ} (h : ST x) : I * sq (-x) ∈ DD := by
  show BX' _; rw [sq_neg_mul h.l.2]; exact (ST_DD h).1
theorem ST_b {x : ℂ} (h : ST x) : sq (x + 2) ∈ DD := by
  show BX' _; rw [sq_mul h.r.2]; exact (ST_DD h).2
theorem SU_a {x : ℂ} (h : SU x) : sq x ∈ DD := by
  show BX' _; rw [sq_mul h.l.2]; exact (SU_DD h).1
theorem SU_b {x : ℂ} (h : SU x) : sq (x + 2 * I) ∈ DD := by
  show BX' _; rw [sq_mul h.r.2]; exact (SU_DD h).2

theorem ST_ca {x : ℂ} (h : ST x) : ContinuousAt (fun x => I * sq (-x)) x :=
  continuousAt_const.mul (ContinuousAt.comp_of_eq (g := sq) (f := fun x : ℂ => -x) (cont_sq h.sl.2)
    continuousAt_neg rfl)
theorem ST_cb {x : ℂ} (h : ST x) : ContinuousAt (fun x => sq (x + 2)) x :=
  ContinuousAt.comp_of_eq (g := sq) (f := fun x : ℂ => x + 2) (cont_sq h.sl.1) (by fun_prop) rfl
theorem SU_ca {x : ℂ} (h : SU x) : ContinuousAt sq x := cont_sq h.sl.2.2
theorem SU_cb {x : ℂ} (h : SU x) : ContinuousAt (fun x => sq (x + 2 * I)) x :=
  ContinuousAt.comp_of_eq (g := sq) (f := fun x : ℂ => x + 2 * I) (cont_sq h.sl.1) (by fun_prop) rfl

theorem Hh_two (x : ℂ) : Hh (x + 2) = Hh x := by
  apply Complex.ext
  · rw [Hh_re, Hh_re, add_re, re_ofNat, mul_add, mul_comm Real.pi 2, Real.sin_add_two_pi]
  · rw [Hh_im, Hh_im, add_re, add_im, re_ofNat, im_ofNat, mul_add, mul_comm Real.pi 2, Real.cos_add_two_pi, add_zero]

theorem Hh_conj (x : ℂ) : Hh ((starRingEnd ℂ) (x + 2 * I)) = Hh x := by
  have e1 : ((starRingEnd ℂ) (x + 2 * I)).re = x.re := by simp
  have e2 : ((starRingEnd ℂ) (x + 2 * I)).im = -(x.im + 2) := by simp; ring
  apply Complex.ext
  · rw [Hh_re, Hh_re, e1]
  · rw [Hh_im, Hh_im, e1, e2, show Real.pi * -(x.im + 2) / 2 = -(Real.pi * x.im / 2 + Real.pi) by ring,
      Real.sin_neg, Real.sin_add_pi, neg_neg]

theorem Hh_conj2 (x : ℂ) : Hh ((starRingEnd ℂ) x) = Hh (x + 2 * I) := by
  have e1 : (x + 2 * I).re = x.re := by simp
  have e2 : (x + 2 * I).im = x.im + 2 := by simp
  apply Complex.ext
  · rw [Hh_re, Hh_re, e1, conj_re]
  · rw [Hh_im, Hh_im, e1, e2, conj_re, conj_im, show Real.pi * (x.im + 2) / 2 = Real.pi * x.im / 2 + Real.pi by ring,
      Real.sin_add_pi, show Real.pi * -x.im / 2 = -(Real.pi * x.im / 2) by ring, Real.sin_neg]

theorem Hh_m1 : Hh (-1) = 2 * I := by
  apply Complex.ext
  · rw [Hh_re]; simp
  · rw [Hh_im]; simp; norm_num
theorem Hh_1 : Hh 1 = 2 * I := by
  apply Complex.ext
  · rw [Hh_re]; simp
  · rw [Hh_im]; simp; norm_num
theorem Hh_I : Hh I = I := by
  apply Complex.ext
  · rw [Hh_re]; simp
  · rw [Hh_im]; simp
theorem Hh_mI : Hh (-I) = -I := by
  apply Complex.ext
  · rw [Hh_re]; simp
  · rw [Hh_im]; simp [neg_div]

theorem gX_I : gX I = 1 := by
  unfold gX; rw [Hh_I, if_neg I_ne_zero, div_self I_ne_zero, sq_one]
theorem gX_mI : gX (-I) = 1 := by
  have h := neg_ne_zero.2 I_ne_zero
  unfold gX; rw [Hh_mI, if_neg h, div_self h, sq_one]
theorem gX_1 : gX 1 = 1 + I := by
  have h : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  unfold gX; rw [Hh_1, if_neg h, div_one]
  refine sq_uniq (Or.inr (by simp)) ?_ (by simp)
  linear_combination I_mul_I
theorem gX_m1 : gX (-1) = 1 - I := by
  have h : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  unfold gX; rw [Hh_m1, if_neg h, div_neg, div_one]
  refine sq_uniq (Or.inr (by simp)) ?_ (by simp)
  linear_combination I_mul_I

/-- half unit points -/
noncomputable def e8 : ℂ := sq I
theorem e8_sq : e8 * e8 = I := sq_mul I_ne_zero
theorem e8_re : 0 < e8.re := sq_re (Or.inr (by simp))
theorem e8_conj : sq (-I) = (starRingEnd ℂ) e8 := by
  have := sq_conj (x := I) (Or.inr (by simp))
  rwa [conj_I] at this
theorem e8c_sq : (starRingEnd ℂ) e8 * (starRingEnd ℂ) e8 = -I := by rw [← map_mul, e8_sq, conj_I]
theorem e8_eq : e8.im = e8.re := by
  have h := congrArg Complex.re e8_sq
  rw [mul_re, I_re] at h
  have h2 := congrArg Complex.im e8_sq
  rw [mul_im, I_im] at h2
  have h3 := e8_re
  have h4 : (e8.re - e8.im) * (e8.re + e8.im) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h4 with h5 | h5
  · linarith
  · nlinarith

theorem w1_1 : w1 1 = 1 + I := by unfold w1; rw [mul_one, gX_1, one_mul]
theorem w1_I : w1 I = 1 + I := by
  unfold w1; rw [I_mul_I, gX_m1]; linear_combination -I_mul_I
theorem w1_e : w1 e8 = e8 := by unfold w1; rw [e8_sq, gX_I, mul_one]
theorem w1_ec : w1 ((starRingEnd ℂ) e8) = (starRingEnd ℂ) e8 := by
  unfold w1; rw [e8c_sq, gX_mI, mul_one]

theorem w1_comp {S : Set ℂ} {f : ℂ → ℂ} (hf : ∀ x ∈ S, ContinuousAt f x) (hD : ∀ x ∈ S, f x ∈ DD) :
    ContinuousOn (fun x => w1 (f x)) S := fun x hx =>
  (ContinuousAt.comp_of_eq (g := w1) (f := f) (w1_cont (hD x hx)) (hf x hx) rfl).continuousWithinAt

theorem conj_cont {f : ℂ → ℂ} {x : ℂ} (h : ContinuousAt f x) : ContinuousAt (fun x => (starRingEnd ℂ) (f x)) x :=
  ContinuousAt.comp_of_eq (g := fun x => (starRingEnd ℂ) x) (f := f) continuous_conj.continuousAt h rfl

theorem wwA {x : ℂ} (hx : ST x) : w1 (I * sq (-x)) = w1 (sq (x + 2)) := by
  refine pre_ST.eq_of_sq_eq (f := fun x => w1 (I * sq (-x))) (g := fun x => w1 (sq (x + 2)))
    (w1_comp (fun x hx => ST_ca hx) (fun x hx => ST_a hx)) (w1_comp (fun x hx => ST_cb hx) (fun x hx => ST_b hx))
    ?_ ?_ (y := -1) ST.m1 ?_ hx
  · intro x hx
    simp only [Pi.pow_apply]
    rw [pow_two, pow_two, w1_sq, w1_sq, sq_neg_mul hx.l.2, sq_mul hx.r.2, Hh_two]
  · intro x hx
    exact w1_ne (ST_b hx) (sq_ne _)
  · rw [neg_neg, sq_one, mul_one, w1_I, show (-1 : ℂ) + 2 = 1 by norm_num, sq_one, w1_1]

theorem wC {x : ℂ} (hx : SU x) : w1 (sq x) = w1 ((starRingEnd ℂ) (sq (x + 2 * I))) := by
  refine pre_SU.eq_of_sq_eq (f := fun x => w1 (sq x)) (g := fun x => w1 ((starRingEnd ℂ) (sq (x + 2 * I))))
    (w1_comp (fun x hx => SU_ca hx) (fun x hx => SU_a hx))
    (w1_comp (fun x hx => conj_cont (SU_cb hx)) (fun x hx => DD_conj (SU_b hx)))
    ?_ ?_ (y := -I) SU.mI ?_ hx
  · intro x hx
    simp only [Pi.pow_apply]
    rw [pow_two, pow_two, w1_sq, w1_sq, ← map_mul, sq_mul hx.l.2, sq_mul hx.r.2, Hh_conj]
  · intro x hx
    exact w1_ne (DD_conj (SU_b hx)) (by simpa using sq_ne _)
  · rw [show -I + 2 * I = I by ring, e8_conj]; rfl

theorem wD {x : ℂ} (hx : SU x) : w1 (sq (x + 2 * I)) = w1 ((starRingEnd ℂ) (sq x)) := by
  refine pre_SU.eq_of_sq_eq (f := fun x => w1 (sq (x + 2 * I))) (g := fun x => w1 ((starRingEnd ℂ) (sq x)))
    (w1_comp (fun x hx => SU_cb hx) (fun x hx => SU_b hx))
    (w1_comp (fun x hx => conj_cont (SU_ca hx)) (fun x hx => DD_conj (SU_a hx)))
    ?_ ?_ (y := -I) SU.mI ?_ hx
  · intro x hx
    simp only [Pi.pow_apply]
    rw [pow_two, pow_two, w1_sq, w1_sq, ← map_mul, sq_mul hx.l.2, sq_mul hx.r.2, Hh_conj2]
  · intro x hx
    exact w1_ne (DD_conj (SU_a hx)) (by simpa using sq_ne _)
  · rw [show -I + 2 * I = I by ring, e8_conj, conj_conj]; rfl

theorem ex_two (t : ℝ) : ex (t + 2) = ex t := by
  rw [show t + 2 = t + 1 + 1 by ring, ex_add, ex_add, ex_one]; ring

theorem PP_ext (i j : Bool) (y z : ℂ) (h1 : (PP i y).1.1 = (PP j z).1.1) (h2 : (PP i y).1.2 = (PP j z).1.2) :
    PP i y = PP j z := Subtype.ext (Prod.ext h1 h2)

theorem PPf_w (y : ℂ) : (PP false y).1.2 = w1 y := by simp [PP, P1]
theorem PPt_w (y : ℂ) : (PP true y).1.2 = w1 ((starRingEnd ℂ) y) := by simp [PP, P2, rh, P1]

theorem fA {x : ℂ} (hx : ST x) : PP false (I * sq (-x)) = PP false (sq (x + 2)) := by
  refine PP_ext _ _ _ _ ?_ ?_
  · rw [s_P1, s_P1, sq_neg_mul hx.l.2, sq_mul hx.r.2]; congr 1; simp
  · rw [PPf_w, PPf_w, wwA hx]

theorem ST_conj {x : ℂ} (hx : ST x) : ST ((starRingEnd ℂ) x) :=
  ⟨by rw [conj_re]; exact hx.1, by rw [conj_im, abs_neg]; exact hx.2⟩

theorem fB {x : ℂ} (hx : ST x) : PP true (I * sq (-x)) = PP true (-sq (x + 2)) := by
  refine PP_ext _ _ _ _ ?_ ?_
  · rw [s_P2, s_P2, sq_neg_mul hx.l.2, neg_mul_neg, sq_mul hx.r.2]; congr 1; simp
  · have h := wwA (ST_conj hx)
    have e1 : sq (-(starRingEnd ℂ) x) = (starRingEnd ℂ) (sq (-x)) := by
      rw [← map_neg, sq_conj hx.sl.2]
    have e2 : sq ((starRingEnd ℂ) x + 2) = (starRingEnd ℂ) (sq (x + 2)) := by
      rw [← sq_conj hx.sl.1]; congr 1; simp [map_ofNat]
    rw [e1, e2] at h
    rw [PPt_w, PPt_w, map_mul, conj_I, neg_mul, w1_neg, h, map_neg, w1_neg]

theorem fC {x : ℂ} (hx : SU x) : PP false (sq x) = PP true (sq (x + 2 * I)) := by
  refine PP_ext _ _ _ _ ?_ ?_
  · rw [s_P1, s_P2, sq_mul hx.l.2, sq_mul hx.r.2, ← ex_two]; congr 1; simp; ring
  · rw [PPf_w, PPt_w, wC hx]

theorem fD {x : ℂ} (hx : SU x) : PP false (sq (x + 2 * I)) = PP true (sq x) := by
  refine PP_ext _ _ _ _ ?_ ?_
  · rw [s_P1, s_P2, sq_mul hx.l.2, sq_mul hx.r.2]; congr 1; simp; ring
  · rw [PPf_w, PPt_w, wD hx]

end OX
end M_H2

section M_H3
open Complex Filter Topology
namespace OX
section pot
variable {A : Type} [AddCommGroup A] (Φ : PF MM A)

theorem DD_starConvex : StarConvex ℝ (0 : ℂ) DD := by
  intro y hy a b ha hb hab
  rw [smul_zero, zero_add, real_smul]
  exact DD_star hy hb (by linarith)

instance DD_contr : ContractibleSpace DD := DD_starConvex.contractibleSpace ⟨0, DD_zero⟩

noncomputable def PPd (i : Bool) : C(DD, MM) := ⟨fun y => PP i y, by
  rw [continuous_iff_continuousAt]
  intro y
  exact ContinuousAt.comp_of_eq (g := PP i) (f := fun y : DD => (y : ℂ)) (PP_cont i y.2)
    continuous_subtype_val.continuousAt rfl⟩

noncomputable def sg (y : DD) : Path (⟨0, DD_zero⟩ : DD) y where
  toFun := fun t => ⟨((t : ℝ) : ℂ) * y, DD_star y.2 t.2.1 t.2.2⟩
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

open Classical in
noncomputable def pt (i : Bool) (y : ℂ) : A :=
  if h : y ∈ DD then Φ.f ((sg ⟨y, h⟩).map (PPd i).continuous) else 0

theorem pt_path (i : Bool) (η : C(unitInterval, ℂ)) (hη : ∀ t, η t ∈ DD) {p q : MM} (δ : Path p q)
    (h : ∀ t, δ t = PP i (η t)) : Φ.f δ = pt Φ i (η 1) - pt Φ i (η 0) := by
  have h0 := hη 0
  have h1 := hη 1
  let η' : Path (⟨η 0, h0⟩ : DD) ⟨η 1, h1⟩ :=
    ⟨⟨fun t => ⟨η t, hη t⟩, by fun_prop⟩, rfl, rfl⟩
  have k1 := SimplyConnectedSpace.paths_homotopic ((sg ⟨η 0, h0⟩).trans η') (sg ⟨η 1, h1⟩)
  have k2 := Φ.hom _ _ (k1.map (PPd i))
  have k3 : Φ.f (((sg ⟨η 0, h0⟩).trans η').map (PPd i).continuous) =
      Φ.f ((sg ⟨η 0, h0⟩).map (PPd i).continuous) + Φ.f (η'.map (PPd i).continuous) := by
    rw [Path.map_trans, Φ.trans]
  have k4 : Φ.f δ = Φ.f (η'.map (PPd i).continuous) := Φ.congr _ _ (fun t => by rw [h]; rfl)
  have k5 : pt Φ i (η 0) = Φ.f ((sg ⟨η 0, h0⟩).map (PPd i).continuous) := by unfold pt; rw [dif_pos h0]
  have k6 : pt Φ i (η 1) = Φ.f ((sg ⟨η 1, h1⟩).map (PPd i).continuous) := by unfold pt; rw [dif_pos h1]
  have k7 : Φ.f (((sg ⟨η 0, h0⟩).trans η').map (PPd i).continuous) =
    Φ.f ((sg ⟨η 1, h1⟩).map (PPd i).continuous) := k2
  rw [k4, k5, k6, ← k7, k3]; abel

theorem fam {S : Set ℂ} (hS : Convex ℝ S) {a b : ℂ → ℂ} (i j : Bool) (ha : ∀ x ∈ S, ContinuousAt a x)
    (hb : ∀ x ∈ S, ContinuousAt b x) (hDa : ∀ x ∈ S, a x ∈ DD) (hDb : ∀ x ∈ S, b x ∈ DD)
    (he : ∀ x ∈ S, PP i (a x) = PP j (b x)) {x0 x1 : ℂ} (h0 : x0 ∈ S) (h1 : x1 ∈ S) :
    pt Φ i (a x1) - pt Φ j (b x1) = pt Φ i (a x0) - pt Φ j (b x0) := by
  let l : unitInterval → ℂ := fun t => x0 + (t : ℝ) • (x1 - x0)
  have hl : Continuous l := by fun_prop
  have hlS : ∀ t, l t ∈ S := fun t => hS.add_smul_sub_mem h0 h1 t.2
  have ca : Continuous fun t => a (l t) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact ContinuousAt.comp_of_eq (g := a) (f := l) (ha _ (hlS t)) hl.continuousAt rfl
  have cb : Continuous fun t => b (l t) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact ContinuousAt.comp_of_eq (g := b) (f := l) (hb _ (hlS t)) hl.continuousAt rfl
  have cp : Continuous fun t => PP i (a (l t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact ContinuousAt.comp_of_eq (g := PP i) (f := fun t => a (l t)) (PP_cont i (hDa _ (hlS t))) ca.continuousAt rfl
  let δ : Path (PP i (a (l 0))) (PP i (a (l 1))) := ⟨⟨fun t => PP i (a (l t)), cp⟩, rfl, rfl⟩
  have e1 := pt_path Φ i ⟨fun t => a (l t), ca⟩ (fun t => hDa _ (hlS t)) δ (fun t => rfl)
  have e2 := pt_path Φ j ⟨fun t => b (l t), cb⟩ (fun t => hDb _ (hlS t)) δ (fun t => he _ (hlS t))
  have l0 : l 0 = x0 := by simp [l]
  have l1 : l 1 = x1 := by simp [l]
  simp only [ContinuousMap.coe_mk, l0, l1] at e1 e2
  rw [e1] at e2
  rw [sub_eq_sub_iff_sub_eq_sub]; exact e2

def Es (ε : ℂ) : Prop := ε = 1 ∨ ε = -1
theorem Es.neg {ε : ℂ} (h : Es ε) : Es (-ε) := by
  rcases h with h | h
  · right; rw [h]
  · left; rw [h, neg_neg]
theorem Es.mul {ε : ℂ} (h : Es ε) (z : ℂ) : ε * z * (ε * z) = z * z := by
  rcases h with h | h <;> rw [h] <;> ring
theorem Es.dd {ε z : ℂ} (h : Es ε) (hz : z ∈ DD) : ε * z ∈ DD := by show BX' _; rw [h.mul]; exact hz
theorem Es.pp {ε : ℂ} (h : Es ε) {i j : Bool} {y z : ℂ} (hy : PP i y = PP j z) : PP i (ε * y) = PP j (ε * z) := by
  rcases h with h | h
  · rw [h, one_mul, one_mul, hy]
  · rw [h, neg_one_mul, neg_one_mul, PP_neg, PP_neg, hy]

theorem conv_ST : Convex ℝ {x | ST x} := by
  intro x hx y hy s t hs ht hst
  constructor
  · exact conv_abs hx.1 hy.1 hs ht hst (by simp)
  · have := conv_abs (c := 0) (by simpa using hx.2) (by simpa using hy.2) hs ht hst
      (a := (s • x + t • y).im) (by simp)
    simpa using this
theorem conv_SU : Convex ℝ {x | SU x} := by
  intro x hx y hy s t hs ht hst
  constructor
  · exact conv_abs hx.1 hy.1 hs ht hst (by simp)
  · have := conv_abs (c := 0) (by simpa using hx.2) (by simpa using hy.2) hs ht hst
      (a := (s • x + t • y).re) (by simp)
    simpa using this

noncomputable def KA (ε : ℂ) : A := pt Φ false (ε * I) - pt Φ false ε
noncomputable def KB (ε : ℂ) : A := pt Φ true (ε * I) - pt Φ true (-ε)
noncomputable def KC (ε : ℂ) : A := pt Φ false (ε * (starRingEnd ℂ) e8) - pt Φ true (ε * e8)
noncomputable def KD (ε : ℂ) : A := pt Φ false (ε * e8) - pt Φ true (ε * (starRingEnd ℂ) e8)

theorem kA {ε : ℂ} (h : Es ε) {x : ℂ} (hx : ST x) :
    pt Φ false (ε * (I * sq (-x))) - pt Φ false (ε * sq (x + 2)) = KA Φ ε := by
  have := fam Φ conv_ST (a := fun x => ε * (I * sq (-x))) (b := fun x => ε * sq (x + 2)) false false
    (fun x hx => continuousAt_const.mul (ST_ca hx)) (fun x hx => continuousAt_const.mul (ST_cb hx))
    (fun x hx => h.dd (ST_a hx)) (fun x hx => h.dd (ST_b hx)) (fun x hx => h.pp (fA hx)) ST.m1 hx
  rw [this, neg_neg, sq_one, show (-1 : ℂ) + 2 = 1 by norm_num, sq_one, mul_one, mul_one, KA]

theorem kB {ε : ℂ} (h : Es ε) {x : ℂ} (hx : ST x) :
    pt Φ true (ε * (I * sq (-x))) - pt Φ true (ε * -sq (x + 2)) = KB Φ ε := by
  have := fam Φ conv_ST (a := fun x => ε * (I * sq (-x))) (b := fun x => ε * -sq (x + 2)) true true
    (fun x hx => continuousAt_const.mul (ST_ca hx)) (fun x hx => continuousAt_const.mul (ST_cb hx).neg)
    (fun x hx => h.dd (ST_a hx)) (fun x hx => h.dd (by show BX' _; rw [neg_mul_neg]; exact ST_b hx))
    (fun x hx => h.pp (fB hx)) ST.m1 hx
  rw [this, neg_neg, sq_one, show (-1 : ℂ) + 2 = 1 by norm_num, sq_one, mul_one, mul_neg, mul_one, KB]

theorem kC {ε : ℂ} (h : Es ε) {x : ℂ} (hx : SU x) :
    pt Φ false (ε * sq x) - pt Φ true (ε * sq (x + 2 * I)) = KC Φ ε := by
  have := fam Φ conv_SU (a := fun x => ε * sq x) (b := fun x => ε * sq (x + 2 * I)) false true
    (fun x hx => continuousAt_const.mul (SU_ca hx)) (fun x hx => continuousAt_const.mul (SU_cb hx))
    (fun x hx => h.dd (SU_a hx)) (fun x hx => h.dd (SU_b hx)) (fun x hx => h.pp (fC hx)) SU.mI hx
  rw [this, show -I + 2 * I = I by ring, e8_conj, KC]; rfl

theorem kD {ε : ℂ} (h : Es ε) {x : ℂ} (hx : SU x) :
    pt Φ false (ε * sq (x + 2 * I)) - pt Φ true (ε * sq x) = KD Φ ε := by
  have := fam Φ conv_SU (a := fun x => ε * sq (x + 2 * I)) (b := fun x => ε * sq x) false true
    (fun x hx => continuousAt_const.mul (SU_cb hx)) (fun x hx => continuousAt_const.mul (SU_ca hx))
    (fun x hx => h.dd (SU_b hx)) (fun x hx => h.dd (SU_a hx)) (fun x hx => h.pp (fD hx)) SU.mI hx
  rw [this, show -I + 2 * I = I by ring, e8_conj, KD]; rfl

/-! ### corners -/
theorem cr1 : sq (-1 - I) = -(I * sq (1 + I)) := by
  have h1 : (1 + I) ∈ slitPlane := Or.inl (by simp)
  have h2 := sq_mul (slitPlane_ne_zero h1)
  have h3 := sq_re h1
  have h4 := congrArg Complex.im h2
  simp only [mul_im, add_im, one_im, I_im, zero_add] at h4
  refine sq_uniq (Or.inr (by simp)) ?_ ?_
  · linear_combination (I * I) * h2 + (1 + I) * I_mul_I
  · rw [neg_re, I_mul_re, neg_neg]
    by_contra hc
    push Not at hc
    nlinarith
theorem cr2 : sq (-1 + I) = I * sq (1 - I) := by
  have h1 : (1 - I) ∈ slitPlane := Or.inl (by simp)
  have h2 := sq_mul (slitPlane_ne_zero h1)
  have h3 := sq_re h1
  have h4 := congrArg Complex.im h2
  simp only [mul_im, sub_im, one_im, I_im, zero_sub] at h4
  refine sq_uniq (Or.inr (by simp)) ?_ ?_
  · linear_combination (I * I) * h2 + (1 - I) * I_mul_I
  · rw [I_mul_re]
    by_contra hc
    push Not at hc
    nlinarith

theorem S1 : ST (-1 - I) ∧ SU (-1 - I) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> norm_num
theorem S2 : ST (-1 + I) := by
  refine ⟨?_, ?_⟩ <;> simp <;> norm_num
theorem S3 : SU (1 - I) := by
  refine ⟨?_, ?_⟩ <;> simp <;> norm_num

theorem crn {ε : ℂ} (h : Es ε) : KA Φ ε = KB Φ (-ε) ∧ KC Φ ε = KC Φ (-ε) := by
  have key : ∀ ε, Es ε → KA Φ ε = KB Φ (-ε) := by
    intro ε h
    have d1 := kD Φ h S1.2
    have d2 := kD Φ h S3
    have a1 := kA Φ h S2
    have b1 := kB Φ h.neg S1.1
    rw [show (-1 - I + 2 * I : ℂ) = -1 + I by ring, cr1, cr2] at d1
    rw [show (1 - I + 2 * I : ℂ) = 1 + I by ring] at d2
    rw [show (-(-1 + I) : ℂ) = 1 - I by ring, show (-1 + I + 2 : ℂ) = 1 + I by ring] at a1
    rw [show (-(-1 - I) : ℂ) = 1 + I by ring, show (-1 - I + 2 : ℂ) = 1 - I by ring, neg_mul_neg, neg_mul,
      ← mul_neg] at b1
    rw [← a1, ← b1]
    have := d1.trans d2.symm
    rw [sub_eq_sub_iff_sub_eq_sub] at this
    exact this
  refine ⟨key ε h, ?_⟩
  have c1 := kC Φ h S1.2
  have c2 := kC Φ h.neg S3
  have a1 := kA Φ h.neg S1.1
  have b1 := kB Φ h S2
  have k1 := key _ h.neg
  rw [neg_neg] at k1
  rw [show (-1 - I + 2 * I : ℂ) = -1 + I by ring, cr1, cr2, mul_neg, ← neg_mul] at c1
  rw [show (1 - I + 2 * I : ℂ) = 1 + I by ring] at c2
  rw [show (-(-1 - I) : ℂ) = 1 + I by ring, show (-1 - I + 2 : ℂ) = 1 - I by ring] at a1
  rw [show (-(-1 + I) : ℂ) = 1 - I by ring, show (-1 + I + 2 : ℂ) = 1 + I by ring, mul_neg, ← neg_mul] at b1
  rw [← c1, ← c2]
  rw [← a1, ← b1] at k1
  rw [sub_eq_sub_iff_sub_eq_sub]; exact k1

/-! ### consistency -/
theorem same_y {i : Bool} {y z : ℂ} (hy : y ∈ DD) (h : PP i y = PP i z) (h2 : z * z = y * y) : z = y := by
  have h3 : (z - y) * (z + y) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact sub_eq_zero.1 h4
  · have h5 : z = -y := by linear_combination h4
    rw [h5, PP_neg] at h
    have h6 : (PP i y).1.2 = -(PP i y).1.2 := congrArg (fun p : MM => p.1.2) h
    have h7 : (PP i y).1.2 = 0 := by
      have : 2 * (PP i y).1.2 = 0 := by linear_combination h6
      simpa using this
    have h8 : y = 0 := by
      by_contra h0
      cases i
      · rw [PPf_w] at h7; exact w1_ne hy h0 h7
      · rw [PPt_w] at h7; exact w1_ne (DD_conj hy) (by simpa using h0) h7
    rw [h5, h8, neg_zero]

theorem two_roots {y z : ℂ} (h : y * y = z * z) : ∃ ε, Es ε ∧ y = ε * z := by
  have h3 : (y - z) * (y + z) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact ⟨1, Or.inl rfl, by linear_combination h4⟩
  · exact ⟨-1, Or.inr rfl, by linear_combination h4⟩

noncomputable def cc0 (i : Bool) : A := if i then KC Φ 1 else 0

structure Ok : Prop where
  a : ∀ ε, Es ε → KA Φ ε = 0
  d : ∀ ε, Es ε → KD Φ ε = KC Φ ε

variable {Φ}

theorem stepA (H : Ok Φ) (i : Bool) {y : ℂ} (hy : ST (y * y)) :
    ∃ z, z * z = y * y + 2 ∧ PP i z = PP i y ∧ pt Φ i z = pt Φ i y := by
  obtain ⟨ε, hε, he⟩ := two_roots (y := y) (z := I * sq (-(y * y))) (sq_neg_mul hy.l.2).symm
  cases i
  · refine ⟨ε * sq (y * y + 2), ?_, ?_, ?_⟩
    · rw [hε.mul, sq_mul hy.r.2]
    · rw [← hε.pp (fA hy), ← he]
    · have := kA Φ hε hy
      rw [← he, H.a ε hε, sub_eq_zero] at this
      exact this.symm
  · refine ⟨ε * -sq (y * y + 2), ?_, ?_, ?_⟩
    · rw [hε.mul, neg_mul_neg, sq_mul hy.r.2]
    · rw [← hε.pp (fB hy), ← he]
    · have := kB Φ hε hy
      have h2 := (crn Φ hε.neg).1
      rw [H.a _ hε.neg, neg_neg] at h2
      rw [← he, ← h2, sub_eq_zero] at this
      exact this.symm

theorem KC1 {ε : ℂ} (h : Es ε) : KC Φ ε = KC Φ 1 := by
  rcases h with h | h
  · rw [h]
  · rw [h]; exact ((crn Φ (Or.inl rfl)).2).symm

theorem stepC (H : Ok Φ) (i : Bool) {y : ℂ} (hy : SU (y * y)) :
    ∃ z, z * z = y * y + 2 * I ∧ PP (!i) z = PP i y ∧ pt Φ (!i) z + cc0 Φ (!i) = pt Φ i y + cc0 Φ i := by
  obtain ⟨ε, hε, he⟩ := two_roots (y := y) (z := sq (y * y)) (sq_mul hy.l.2).symm
  refine ⟨ε * sq (y * y + 2 * I), by rw [hε.mul, sq_mul hy.r.2], ?_⟩
  cases i
  · constructor
    · show PP true _ = _
      rw [← hε.pp (fC hy), ← he]
    · have := kC Φ hε hy
      rw [← he, KC1 hε] at this
      simp only [cc0, Bool.not_false, if_true, Bool.false_eq_true, if_false]
      rw [← this]; abel
  · constructor
    · show PP false _ = _
      rw [hε.pp (fD hy), ← he]
    · have := kD Φ hε hy
      rw [← he, H.d ε hε, KC1 hε] at this
      simp only [cc0, Bool.not_true, if_true, Bool.false_eq_true, if_false]
      rw [← this]; abel

theorem to_ST {x y : ℂ} (hx : BX' x) (hy : BX' y) (h : y.re = x.re + 2) : ST x := by
  have h1 := abs_lt.1 hx.1
  have h2 := abs_lt.1 hy.1
  exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, hx.2⟩
theorem to_SU {x y : ℂ} (hx : BX' x) (hy : BX' y) (h : y.im = x.im + 2) : SU x := by
  have h1 := abs_lt.1 hx.2
  have h2 := abs_lt.1 hy.2
  exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, hx.1⟩

theorem cons_core (H : Ok Φ) {i j : Bool} {y z : ℂ} (hy : y ∈ DD) (hz : z ∈ DD) (h : PP i y = PP j z)
    {m n : ℤ} (hl : z * z = y * y + (2 * m + 2 * n * I)) (h1 : i = j → Even n) (h2 : i ≠ j → n ≠ 0)
    (hmn : (n = 0 ∧ m = 0) ∨ (n = 0 ∧ m = 1) ∨ (n = 1 ∧ (m = -1 ∨ m = 0 ∨ m = 1))) :
    pt Φ i y + cc0 Φ i = pt Φ j z + cc0 Φ j := by
  have hre : (z * z).re = (y * y).re + 2 * m := by rw [hl]; simp
  have him : (z * z).im = (y * y).im + 2 * n := by rw [hl]; simp
  rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hm⟩
  · have hij : i = j := by by_contra hc; exact h2 hc rfl
    subst hij
    rw [same_y hy h (by rw [hl]; simp)]
  · have hij : i = j := by by_contra hc; exact h2 hc rfl
    subst hij
    obtain ⟨w, w1, w2, w3⟩ := stepA H i (y := y) (to_ST hy hz (by rw [hre]; simp))
    have hw : z = w := same_y (by show BX' _; rw [w1]; have := hz; change BX' _ at this; rw [hl] at this; simpa using this) (w2.trans h)
      (by rw [hl, w1]; simp)
    rw [hw, w3]
  · have hij : j = !i := by
      by_cases hc : i = j
      · exact absurd (h1 hc) (by decide)
      · cases i <;> cases j <;> simp_all
    subst hij
    have hSU := to_SU hy hz (by rw [him]; simp)
    rcases hm with rfl | rfl | rfl
    · -- step on the other side
      obtain ⟨w, w1, w2, w3⟩ := stepA H (!i) (y := z) (to_ST hz hy (by rw [hre]; push_cast; ring))
      obtain ⟨v, v1, v2, v3⟩ := stepC H i hSU
      have hv : v ∈ DD := by
        show BX' _; rw [v1]; exact (SU_DD hSU).2
      have hw : w = v := same_y hv (v2.trans (h.trans w2.symm)) (by rw [w1, v1, hl]; push_cast; ring)
      rw [← v3, ← w3, hw]
    · obtain ⟨v, v1, v2, v3⟩ := stepC H i hSU
      have hv : v ∈ DD := by
        show BX' _; rw [v1]; exact (SU_DD hSU).2
      have hw : z = v := same_y hv (v2.trans h) (by rw [v1, hl]; push_cast; ring)
      rw [← v3, hw]
    · have hST := to_ST hy hz (by rw [hre]; push_cast; ring)
      obtain ⟨w, w1, w2, w3⟩ := stepA H i (y := y) hST
      have hwD : w ∈ DD := by show BX' _; rw [w1]; exact (ST_DD hST).2
      have hSU' : SU (w * w) := to_SU hwD hz (by rw [w1, him]; simp)
      obtain ⟨v, v1, v2, v3⟩ := stepC H i hSU'
      have hv : v ∈ DD := by
        show BX' _; rw [v1]; exact (SU_DD hSU').2
      have hw : z = v := same_y hv (v2.trans (w2.trans h)) (by rw [v1, w1, hl]; push_cast; ring)
      rw [← w3, ← v3, hw]

theorem cons (H : Ok Φ) {i j : Bool} {y z : ℂ} (hy : y ∈ DD) (hz : z ∈ DD) (h : PP i y = PP j z) :
    pt Φ i y + cc0 Φ i = pt Φ j z + cc0 Φ j := by
  obtain ⟨m, n, hl, h1, h2⟩ := PP_lat2 i j y z h
  obtain ⟨hm, hn⟩ := lat_eq hy hz hl
  have hl' : y * y = z * z + (2 * ((-m : ℤ) : ℂ) + 2 * ((-n : ℤ) : ℂ) * I) := by
    rw [hl]; push_cast; ring
  have h1' : j = i → Even (-n) := fun hc => (h1 hc.symm).neg
  have h2' : j ≠ i → -n ≠ 0 := fun hc => neg_ne_zero.2 (h2 (Ne.symm hc))
  by_cases hc : (n = 0 ∧ m = 0) ∨ (n = 0 ∧ m = 1) ∨ (n = 1 ∧ (m = -1 ∨ m = 0 ∨ m = 1))
  · exact cons_core H hy hz h hl h1 h2 hc
  · exact (cons_core H hz hy h.symm hl' h1' h2' (by omega)).symm

/-- consistent functionals vanish on loops -/
theorem ok_zero (H : Ok Φ) {p : MM} (γ : Path p p) : Φ.f γ = 0 := by
  classical
  choose s1 s2 q1 q2 q3 using PP_cov
  have hF := Φ.global (fun p => pt Φ (s1 p) (s2 p) + cc0 Φ (s1 p)) (fun p => ?_) γ
  · rw [hF, sub_self]
  · have hD : s2 p ∈ DD := DD_of_le (q1 p) (q2 p)
    obtain ⟨e, he1, he2, he3⟩ := PP_loc (s1 p) (s2 p) hD
    have hp : e (s2 p) = p := by rw [he3 _ he1, q3]
    have hpt : p ∈ e.target := by rw [← hp]; exact e.map_source he1
    refine ⟨e.target, e.open_target.mem_nhds hpt, fun q δ hδ => ?_⟩
    have c1 : Continuous fun t => e.symm (δ t) := by
      rw [continuous_iff_continuousAt]
      intro t
      exact ContinuousAt.comp_of_eq (g := e.symm) (f := δ) (e.continuousAt_symm (hδ t)) δ.continuous.continuousAt rfl
    have c2 : ∀ t, e.symm (δ t) ∈ DD := fun t => he2 (e.map_target (hδ t))
    have c3 : ∀ t, PP (s1 p) (e.symm (δ t)) = δ t := fun t => by
      rw [← he3 _ (e.map_target (hδ t))]; exact e.right_inv (hδ t)
    have k := pt_path Φ (s1 p) ⟨fun t => e.symm (δ t), c1⟩ c2 δ (fun t => (c3 t).symm)
    simp only [ContinuousMap.coe_mk] at k
    have k0 : e.symm (δ 0) = s2 p := by
      have := e.left_inv he1
      rw [hp] at this
      rw [δ.source, this]
    have hq : PP (s1 p) (e.symm (δ 1)) = PP (s1 q) (s2 q) := by rw [c3, δ.target, q3]
    have k1 := cons H (c2 1) (DD_of_le (q1 q) (q2 q)) hq
    rw [k, k0, ← k1]; abel
end pot
end OX
end M_H3

section M_H4
open Complex Filter Topology
namespace OX

/-! ### four maps to the circle -/
noncomputable def SS (p : MM) : ℝ := p.1.2.re + p.1.2.im
theorem SS_cont : Continuous SS := by unfold SS; fun_prop

theorem SS_zero {p : MM} (h : SS p = 0) : uu p.1 = 1 ∧ p.1.1.im ≤ 0 := by
  unfold SS at h
  have hr := uu_re p.1
  have hi := uu_im p.1
  have hn := uu_norm p
  have e1 : p.1.2.im = -p.1.2.re := by linarith
  have e2 : (p.1.2 * p.1.2).re = 0 := by rw [mul_re, e1]; ring
  have e3 : (p.1.2 * p.1.2).im = -2 * p.1.2.re ^ 2 := by rw [mul_im, e1]; ring
  rw [e2] at hi
  rw [e3] at hr
  have h1 : (uu p.1).re ^ 2 = 1 := by
    have := Complex.sq_norm (uu p.1)
    rw [hn, normSq_apply, hi] at this
    linarith
  have h2 : -1 ≤ p.1.1.im := by
    have := (abs_le.1 ((abs_im_le_norm p.1.1).trans p.2.1.le)).1
    exact this
  have h3 : 0 ≤ (uu p.1).re := by nlinarith [sq_nonneg p.1.2.re]
  have h4 : (uu p.1).re = 1 := by nlinarith
  exact ⟨Complex.ext h4 hi, by nlinarith [sq_nonneg p.1.2.re]⟩

noncomputable def uC (p : MM) : Circle := ⟨uu p.1, by simpa [Submonoid.unitSphere] using uu_norm p⟩
noncomputable def sC (p : MM) : Circle := ⟨p.1.1, by simpa [Submonoid.unitSphere] using p.2.1⟩
theorem uC_cont : Continuous uC := (uu_cont.comp continuous_subtype_val).subtype_mk _
theorem sC_cont : Continuous sC := (continuous_fst.comp continuous_subtype_val).subtype_mk _

theorem sC_sq {p : MM} (h : p.1.1.im = 0) : sC p * sC p = 1 := by
  apply Circle.ext
  have h1 : p.1.1.re ^ 2 = 1 := by
    have := Complex.sq_norm p.1.1
    rw [p.2.1, normSq_apply, h] at this
    linarith
  show p.1.1 * p.1.1 = 1
  apply Complex.ext
  · rw [mul_re, h, one_re]; linarith
  · rw [mul_im, h, one_im]; ring

def Sg (σ : ℝ) : Prop := σ = 1 ∨ σ = -1
theorem Sg.z {σ s : ℝ} (h : Sg σ) (h1 : 0 = σ * s) : s = 0 := by
  rcases h with h | h <;> rw [h] at h1 <;> linarith

noncomputable def tP (σ : ℝ) (hσ : Sg σ) : C(MM, Circle) :=
  ⟨fun p => if 0 ≤ σ * SS p then uC p else 1, by
    refine Continuous.if_le uC_cont continuous_const continuous_const (continuous_const.mul SS_cont) ?_
    intro p hp
    exact Circle.ext (SS_zero (hσ.z hp)).1⟩

noncomputable def tR (σ : ℝ) (hσ : Sg σ) : C(MM, Circle) :=
  ⟨fun p => if 0 ≤ min (σ * SS p) p.1.1.im then sC p * sC p else 1, by
    refine Continuous.if_le (sC_cont.mul sC_cont) continuous_const continuous_const
      ((continuous_const.mul SS_cont).min (continuous_im.comp (continuous_fst.comp continuous_subtype_val))) ?_
    intro p hp
    apply sC_sq
    rcases min_choice (σ * SS p) p.1.1.im with h | h
    · rw [h] at hp
      have h1 := (SS_zero (hσ.z hp)).2
      have h2 := min_le_right (σ * SS p) p.1.1.im
      rw [h, ← hp] at h2
      linarith
    · rw [h] at hp; exact hp.symm⟩

variable {σ : ℝ} (hσ : Sg σ) {p : MM}
theorem tP_one (h : uu p.1 = 1) : tP σ hσ p = 1 := by
  show (if _ then _ else _) = _
  split_ifs
  · exact Circle.ext h
  · rfl
theorem tP_pos (h : 0 ≤ σ * SS p) : tP σ hσ p = uC p := if_pos h
theorem tP_neg (h : σ * SS p ≤ 0) : tP σ hσ p = 1 := by
  rcases h.lt_or_eq with h | h
  · exact if_neg (not_le.2 h)
  · exact tP_one hσ (SS_zero (hσ.z h.symm)).1
theorem tR_one (h : p.1.1.im ≤ 0) : tR σ hσ p = 1 := by
  show (if _ then _ else _) = _
  split_ifs with h1
  · exact sC_sq (le_antisymm h (h1.trans (min_le_right _ _)))
  · rfl
theorem tR_pos (h : 0 ≤ σ * SS p) (h2 : 0 ≤ p.1.1.im) : tR σ hσ p = sC p * sC p := if_pos (le_min h h2)
theorem tR_neg (h : σ * SS p ≤ 0) : tR σ hσ p = 1 := by
  rcases h.lt_or_eq with h | h
  · refine if_neg (not_le.2 (lt_of_le_of_lt (min_le_left _ _) h))
  · exact tR_one hσ (SS_zero (hσ.z h.symm)).2

theorem pt_wind (θ : C(MM, Circle)) (i : Bool) {y : ℂ} (hy : y ∈ DD) (l : ℝ → ℝ) (hl : Continuous l)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Circle.exp (l t) = θ (PP i (t * y))) : pt (wind θ) i y = l 1 - l 0 := by
  unfold pt
  rw [dif_pos hy]
  exact wind_eq θ _ l hl (fun t => h t t.2.1 t.2.2)

theorem pt_wind0 (θ : C(MM, Circle)) (i : Bool) {y : ℂ} (hy : y ∈ DD)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → θ (PP i (t * y)) = 1) : pt (wind θ) i y = 0 := by
  rw [pt_wind θ i hy (fun _ => 0) continuous_const (fun t h0 h1 => by rw [h t h0 h1, Circle.exp_zero]), sub_self]

/-! ### signs on rays -/
theorem gX_sg {X : ℂ} (hX : BX' X) (h0 : X ≠ 0) : gX X = 0 ∨ (0 < (gX X).re ∧
    (gX X).re * (gX X).im * 2 = (Hh X / X).im) := by
  right
  have h1 := gX_sq (X := X) (fun _ => trivial) h0
  constructor
  · unfold gX; rw [if_neg (Hh_ne hX h0)]; exact sq_re (Hh_sl hX h0)
  · rw [← h1, mul_im]; ring

theorem tt_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t * t ≤ 1 := by nlinarith

theorem S_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ (w1 t).re + (w1 t).im := by
  rcases h0.eq_or_lt with h | h
  · rw [← h]; simp [w1]
  have ht := tt_le h0 h1
  have hp : 0 < t * t := by positivity
  have hX : BX' ((t * t : ℝ) : ℂ) := ⟨by rw [ofReal_re, abs_of_pos hp]; linarith, by rw [ofReal_im, abs_zero]; norm_num⟩
  have e : w1 t = (t : ℂ) * gX ((t * t : ℝ) : ℂ) := by unfold w1; push_cast; rfl
  have him : (Hh ((t * t : ℝ) : ℂ) / ((t * t : ℝ) : ℂ)).im = (1 - Real.cos (Real.pi * (t * t))) / (t * t) := by
    rw [div_ofReal_im, Hh_im, ofReal_re, ofReal_im]; simp
  rw [e, re_ofReal_mul, im_ofReal_mul]
  rcases gX_sg hX (by exact_mod_cast hp.ne') with h2 | ⟨h2, h3⟩
  · rw [h2]; simp
  · rw [him] at h3
    have : 0 ≤ (1 - Real.cos (Real.pi * (t * t))) / (t * t) :=
      div_nonneg (by linarith [Real.cos_le_one (Real.pi * (t * t))]) hp.le
    rw [← h3] at this
    have : 0 ≤ (gX ((t * t : ℝ) : ℂ)).im := by
      by_contra hc; push Not at hc; nlinarith
    positivity

theorem S_I {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ (w1 (t * I)).re + (w1 (t * I)).im := by
  rcases h0.eq_or_lt with h | h
  · rw [← h]; simp [w1]
  have ht := tt_le h0 h1
  have hp : 0 < t * t := by positivity
  have hX : BX' ((-(t * t) : ℝ) : ℂ) :=
    ⟨by rw [ofReal_re, abs_neg, abs_of_pos hp]; linarith, by rw [ofReal_im, abs_zero]; norm_num⟩
  have e : w1 (t * I) = (t : ℂ) * (I * gX ((-(t * t) : ℝ) : ℂ)) := by
    unfold w1
    rw [show (t : ℂ) * I * (t * I) = ((-(t * t) : ℝ) : ℂ) by push_cast; linear_combination (t * t : ℂ) * I_mul_I]
    ring
  have him : (Hh ((-(t * t) : ℝ) : ℂ) / ((-(t * t) : ℝ) : ℂ)).im =
      (1 - Real.cos (Real.pi * (t * t))) / (-(t * t)) := by
    rw [div_ofReal_im, Hh_im, ofReal_re, ofReal_im, mul_neg, Real.cos_neg]; simp
  rw [e, re_ofReal_mul, im_ofReal_mul, I_mul_re, I_mul_im]
  rcases gX_sg hX (by exact_mod_cast (neg_neg_of_pos hp).ne) with h2 | ⟨h2, h3⟩
  · rw [h2]; simp
  · rw [him] at h3
    have : (1 - Real.cos (Real.pi * (t * t))) / (-(t * t)) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (by linarith [Real.cos_le_one (Real.pi * (t * t))]) (by linarith)
    rw [← h3] at this
    have : (gX ((-(t * t) : ℝ) : ℂ)).im ≤ 0 := by
      by_contra hc; push Not at hc
      have := mul_pos h2 hc
      linarith
    nlinarith [mul_nonneg h0 h2.le, mul_nonneg h0 (neg_nonneg.2 this)]

theorem S_e {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ (w1 (t * e8)).re + (w1 (t * e8)).im := by
  rcases h0.eq_or_lt with h | h
  · rw [← h]; simp [w1]
  have ht := tt_le h0 h1
  have hp : 0 < t * t := by positivity
  have hX : BX' (((t * t : ℝ) : ℂ) * I) := by
    constructor
    · rw [re_ofReal_mul, I_re, mul_zero, abs_zero]; norm_num
    · rw [im_ofReal_mul, I_im, mul_one, abs_of_pos hp]; linarith
  have e : w1 (t * e8) = (t : ℂ) * (e8 * gX (((t * t : ℝ) : ℂ) * I)) := by
    unfold w1
    rw [show (t : ℂ) * e8 * (t * e8) = ((t * t : ℝ) : ℂ) * I by push_cast; linear_combination (t * t : ℂ) * e8_sq]
    ring
  have hH : Hh (((t * t : ℝ) : ℂ) * I) = ((Real.sin (Real.pi * (t * t) / 2) : ℝ) : ℂ) * I := by
    apply Complex.ext
    · rw [Hh_re, re_ofReal_mul, re_ofReal_mul, I_re]; simp
    · rw [Hh_im, re_ofReal_mul, im_ofReal_mul, im_ofReal_mul, I_re, I_im]; simp
  have him : (Hh (((t * t : ℝ) : ℂ) * I) / (((t * t : ℝ) : ℂ) * I)).im = 0 := by
    rw [hH, mul_div_mul_right _ _ I_ne_zero, ← ofReal_div, ofReal_im]
  have hne : ((t * t : ℝ) : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hp.ne') I_ne_zero
  rw [e, re_ofReal_mul, im_ofReal_mul]
  rcases gX_sg hX hne with h2 | ⟨h2, h3⟩
  · rw [h2]; simp
  · rw [him] at h3
    have h4 : (gX (((t * t : ℝ) : ℂ) * I)).im = 0 := by
      rcases mul_eq_zero.1 h3 with h5 | h5
      · rcases mul_eq_zero.1 h5 with h6 | h6
        · exact absurd h6 h2.ne'
        · exact h6
      · norm_num at h5
    rw [mul_re, mul_im, h4, e8_eq]
    have := e8_re
    have h7 : 0 ≤ t * (e8.re * (gX (((t * t : ℝ) : ℂ) * I)).re) := by positivity
    linarith

theorem ex_circ (t : ℝ) : ((Circle.exp (Real.pi * t) : Circle) : ℂ) = ex t := by
  rw [Circle.coe_exp]; rfl

/-- sign of the functional on rays -/
theorem SS_ray {ε : ℝ} (hε : Sg ε) (i : Bool) (t : ℝ) (y : ℂ) :
    SS (PP i (t * ((ε : ℂ) * y))) = ε * SS (PP i (t * y)) := by
  rcases hε with h | h
  · rw [h]; simp
  · rw [h, show (t : ℂ) * (((-1 : ℝ) : ℂ) * y) = -(t * y) by push_cast; ring, PP_neg]
    simp [SS, io]; ring

theorem Sg.mul {ε : ℝ} (h : Sg ε) (h' : Sg σ) : σ * ε = 1 ∨ σ * ε = -1 := by
  rcases h with h | h <;> rcases h' with h' | h' <;> rw [h, h'] <;> norm_num

theorem Sg.es {ε : ℝ} (h : Sg ε) : Es (ε : ℂ) := by
  rcases h with h | h <;> rw [h]
  · left; simp
  · right; simp

theorem ray_sq {ε : ℝ} (h : Sg ε) (t : ℝ) (y : ℂ) : (t * ((ε : ℂ) * y)) * (t * ((ε : ℂ) * y)) =
    ((t * t : ℝ) : ℂ) * (y * y) := by
  have := h.es.mul y
  push_cast; linear_combination (t * t : ℂ) * this

theorem SSf (y : ℂ) : SS (PP false y) = (w1 y).re + (w1 y).im := by unfold SS; rw [PPf_w]
theorem SSt (y : ℂ) : SS (PP true y) = (w1 ((starRingEnd ℂ) y)).re + (w1 ((starRingEnd ℂ) y)).im := by
  unfold SS; rw [PPt_w]

theorem DD_one : (1 : ℂ) ∈ DD := by show BX' _; constructor <;> simp; norm_num
theorem DD_I : I ∈ DD := by show BX' _; rw [I_mul_I]; constructor <;> simp; norm_num
theorem DD_e : e8 ∈ DD := by show BX' _; rw [e8_sq]; constructor <;> simp; norm_num
theorem DD_ec : (starRingEnd ℂ) e8 ∈ DD := DD_conj DD_e

section table
variable {ε : ℝ} (hε : Sg ε)
include hε

theorem uC_ray (i : Bool) (t : ℝ) (y : ℂ) (r : ℝ) (hr : (y * y).re = r) :
    uC (PP i (t * ((ε : ℂ) * y))) = Circle.exp (Real.pi * (t * t * r)) := by
  apply Circle.ext
  rw [ex_circ]
  show uu _ = _
  rw [uu_PP, ray_sq hε, re_ofReal_mul, hr]

theorem tPf {y : ℂ} (hy : y ∈ DD) (r : ℝ) (hr : (y * y).re = r)
    (hs : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ (w1 (t * y)).re + (w1 (t * y)).im) :
    pt (wind (tP σ hσ)) false ((ε : ℂ) * y) = if σ * ε = 1 then Real.pi * r else 0 := by
  rcases hε.mul hσ with h | h
  · rw [if_pos h, pt_wind _ false (hε.es.dd hy) (fun t => Real.pi * (t * t * r)) (by fun_prop)]
    · simp
    · intro t h0 h1
      rw [tP_pos hσ, uC_ray hε false t y r hr]
      rw [SS_ray hε, ← mul_assoc, h, one_mul, SSf]
      exact hs t h0 h1
  · rw [if_neg (by rw [h]; norm_num)]
    refine pt_wind0 _ _ (hε.es.dd hy) fun t h0 h1 => tP_neg hσ ?_
    rw [SS_ray hε, ← mul_assoc, h, SSf]
    have := hs t h0 h1
    linarith

theorem tP0 (i : Bool) {y : ℂ} (hy : y ∈ DD) (hr : (y * y).re = 0) :
    pt (wind (tP σ hσ)) i ((ε : ℂ) * y) = 0 := by
  refine pt_wind0 _ _ (hε.es.dd hy) fun t h0 h1 => tP_one hσ ?_
  rw [uu_PP, ray_sq hε, re_ofReal_mul, hr, mul_zero]
  unfold ex; simp

theorem tR0 (i : Bool) {y : ℂ} (hy : y ∈ DD)
    (hr : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (PP i (t * ((ε : ℂ) * y))).1.1.im ≤ 0) :
    pt (wind (tR σ hσ)) i ((ε : ℂ) * y) = 0 :=
  pt_wind0 _ _ (hε.es.dd hy) fun t h0 h1 => tR_one hσ (hr t h0 h1)

omit hε in
theorem sin_ray {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ Real.sin (Real.pi * (t * t / 2)) := by
  have h2 := tt_le h0 h1
  have hp := Real.pi_pos
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [mul_nonneg h0 h0])

theorem tR_fe : pt (wind (tR σ hσ)) false ((ε : ℂ) * e8) = if σ * ε = 1 then Real.pi else 0 := by
  rcases hε.mul hσ with h | h
  · rw [if_pos h, pt_wind _ false (hε.es.dd DD_e) (fun t => Real.pi * (t * t)) (by fun_prop)]
    · simp
    · intro t h0 h1
      have hs : (PP false (t * ((ε : ℂ) * e8))).1.1 = ex (t * t / 2) := by
        rw [s_P1, ray_sq hε, im_ofReal_mul, e8_sq, I_im, mul_one]
      rw [tR_pos hσ]
      · apply Circle.ext
        rw [ex_circ]
        show _ = (PP false _).1.1 * (PP false _).1.1
        rw [hs, ← ex_add]; congr 1; ring
      · rw [SS_ray hε, ← mul_assoc, h, one_mul, SSf]
        exact S_e h0 h1
      · rw [hs, ex_im]; exact sin_ray h0 h1
  · rw [if_neg (by rw [h]; norm_num)]
    refine pt_wind0 _ _ (hε.es.dd DD_e) fun t h0 h1 => tR_neg hσ ?_
    rw [SS_ray hε, ← mul_assoc, h, SSf]
    have := S_e h0 h1
    linarith

theorem tR_tc : pt (wind (tR σ hσ)) true ((ε : ℂ) * (starRingEnd ℂ) e8) = if σ * ε = 1 then -Real.pi else 0 := by
  have hc : ∀ t : ℝ, (starRingEnd ℂ) (t * (starRingEnd ℂ) e8) = t * e8 := fun t => by simp
  rcases hε.mul hσ with h | h
  · rw [if_pos h, pt_wind _ true (hε.es.dd DD_ec) (fun t => Real.pi * (-(t * t))) (by fun_prop)]
    · simp
    · intro t h0 h1
      have hs : (PP true (t * ((ε : ℂ) * (starRingEnd ℂ) e8))).1.1 = ex (-(t * t / 2) + 1) := by
        rw [s_P2, ray_sq hε, im_ofReal_mul, e8c_sq, neg_im, I_im]; congr 1; ring
      rw [tR_pos hσ]
      · apply Circle.ext
        rw [ex_circ]
        show _ = (PP true _).1.1 * (PP true _).1.1
        rw [hs, ← ex_add, ← ex_two]; congr 1; ring
      · rw [SS_ray hε, ← mul_assoc, h, one_mul, SSt, hc]
        exact S_e h0 h1
      · rw [hs, ex_im, mul_add, mul_one, Real.sin_add_pi, mul_neg, Real.sin_neg, neg_neg]; exact sin_ray h0 h1
  · rw [if_neg (by rw [h]; norm_num)]
    refine pt_wind0 _ _ (hε.es.dd DD_ec) fun t h0 h1 => tR_neg hσ ?_
    rw [SS_ray hε, ← mul_assoc, h, SSt, hc]
    have := S_e h0 h1
    linarith

theorem WP : KA (wind (tP σ hσ)) ε = (if σ * ε = 1 then -(2 * Real.pi) else 0) ∧
    KC (wind (tP σ hσ)) ε = 0 ∧ KD (wind (tP σ hσ)) ε = 0 := by
  have a1 := tPf hσ hε DD_one 1 (by simp) (fun t h0 h1 => by rw [mul_one]; exact S_one h0 h1)
  have a2 := tPf hσ hε DD_I (-1) (by simp) (fun t h0 h1 => S_I h0 h1)
  rw [mul_one] at a1
  refine ⟨?_, ?_, ?_⟩
  · unfold KA; rw [a1, a2]; split_ifs <;> ring
  · unfold KC
    rw [tP0 hσ hε false DD_ec (by rw [e8c_sq]; simp), tP0 hσ hε true DD_e (by rw [e8_sq]; simp), sub_self]
  · unfold KD
    rw [tP0 hσ hε true DD_ec (by rw [e8c_sq]; simp), tP0 hσ hε false DD_e (by rw [e8_sq]; simp), sub_self]

theorem WR : KA (wind (tR σ hσ)) ε = 0 ∧
    KC (wind (tR σ hσ)) ε = 0 ∧ KD (wind (tR σ hσ)) ε = (if σ * ε = 1 then 2 * Real.pi else 0) := by
  have a1 := tR0 hσ hε false DD_one (fun t h0 h1 => by
    rw [s_P1, ray_sq hε, im_ofReal_mul, ex_im]; simp)
  have a2 := tR0 hσ hε false DD_I (fun t h0 h1 => by
    rw [s_P1, ray_sq hε, im_ofReal_mul, ex_im]; simp)
  have a3 := tR0 hσ hε false DD_ec (fun t h0 h1 => by
    rw [s_P1, ray_sq hε, im_ofReal_mul, ex_im, e8c_sq, neg_im, I_im,
      show Real.pi * (t * t * -1 / 2) = -(Real.pi * (t * t / 2)) by ring, Real.sin_neg]
    linarith [sin_ray h0 h1])
  have a4 := tR0 hσ hε true DD_e (fun t h0 h1 => by
    rw [s_P2, ray_sq hε, im_ofReal_mul, ex_im, e8_sq, I_im, mul_add, mul_one, mul_one, Real.sin_add_pi]
    linarith [sin_ray h0 h1])
  rw [mul_one] at a1
  refine ⟨?_, ?_, ?_⟩
  · unfold KA; rw [a1, a2, sub_self]
  · unfold KC; rw [a3, a4, sub_self]
  · unfold KD; rw [tR_fe hσ hε, tR_tc hσ hε]; split_ifs <;> ring
end table

/-! ### the homology -/
section homol
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

theorem pt_map (ψ : A →+ B) (Φ : PF MM A) (i : Bool) (y : ℂ) : pt (Φ.map ψ) i y = ψ (pt Φ i y) := by
  unfold pt
  split_ifs
  · rfl
  · rw [map_zero]

noncomputable abbrev x0 : MM := PP false 0
noncomputable abbrev Uu : PF MM (Ab x0) := univ x0

noncomputable def gg4 : Fin 4 → Ab x0 := ![KA Uu ((1 : ℝ) : ℂ), KA Uu ((-1 : ℝ) : ℂ),
  KD Uu ((1 : ℝ) : ℂ) - KC Uu ((1 : ℝ) : ℂ), KD Uu ((-1 : ℝ) : ℂ) - KC Uu ((-1 : ℝ) : ℂ)]

noncomputable def Fz : (Fin 4 → ℤ) →+ Ab x0 where
  toFun := fun n => ∑ j, n j • gg4 j
  map_zero' := by simp
  map_add' := fun n m => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem gg4_mem (j : Fin 4) : gg4 j ∈ Fz.range := by
  refine ⟨Pi.single j 1, ?_⟩
  show ∑ k, (Pi.single j (1 : ℤ) : Fin 4 → ℤ) k • gg4 k = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; rw [Pi.single_eq_of_ne hb, zero_smul]
  · simp

theorem Fz_surj : Function.Surjective Fz := by
  intro a
  obtain ⟨γ, rfl⟩ := cl_surj x0 a
  set ψ := QuotientAddGroup.mk' Fz.range with hψ
  have hz : ∀ j, ψ (gg4 j) = 0 := fun j => (QuotientAddGroup.eq_zero_iff _).2 (gg4_mem j)
  have mA : ∀ ε, KA (Uu.map ψ) ε = ψ (KA Uu ε) := fun ε => by unfold KA; rw [pt_map, pt_map, map_sub]
  have mC : ∀ ε, KC (Uu.map ψ) ε = ψ (KC Uu ε) := fun ε => by unfold KC; rw [pt_map, pt_map, map_sub]
  have mD : ∀ ε, KD (Uu.map ψ) ε = ψ (KD Uu ε) := fun ε => by unfold KD; rw [pt_map, pt_map, map_sub]
  have H : Ok (Uu.map ψ) := by
    have h0 := hz 0
    have h1 := hz 1
    have h2 := hz 2
    have h3 := hz 3
    simp only [gg4, Matrix.cons_val, ofReal_one, ofReal_neg, map_sub] at h0 h1 h2 h3
    constructor
    · rintro ε (rfl | rfl)
      · rw [mA]; exact h0
      · rw [mA]; exact h1
    · rintro ε (rfl | rfl)
      · rw [mD, mC]; exact sub_eq_zero.1 h2
      · rw [mD, mC]; exact sub_eq_zero.1 h3
  have h := ok_zero H γ
  have h1 : ψ (cl x0 γ) = 0 := by rw [← univ_loop x0 γ]; exact h
  exact (QuotientAddGroup.eq_zero_iff _).1 h1

theorem om_ex (W : PF MM ℝ) : ∃ ω : Ab x0 →+ ℝ, ∀ ε, Es ε → ω (KA Uu ε) = KA W ε ∧
    ω (KD Uu ε - KC Uu ε) = KD W ε - KC W ε := by
  obtain ⟨ω, h, hω⟩ := univ_hom x0 W
  have key : ∀ i y, y ∈ DD → ω (pt Uu i y) = pt W i y + h (PP i 0) - h (PP i y) := by
    intro i y hy
    unfold pt
    rw [dif_pos hy, dif_pos hy]
    exact hω _
  refine ⟨ω, fun ε hε => ⟨?_, ?_⟩⟩
  · have e : PP false (ε * I) = PP false ε := by
      have := hε.pp (fA ST.m1)
      rwa [neg_neg, sq_one, show (-1 : ℂ) + 2 = 1 by norm_num, sq_one, mul_one, mul_one] at this
    have d1 := key false _ (hε.dd DD_I)
    have d2 := key false (ε * 1) (hε.dd DD_one)
    rw [mul_one] at d2
    unfold KA; rw [map_sub, d1, d2, e]; ring
  · have e1 : PP false (ε * (starRingEnd ℂ) e8) = PP true (ε * e8) := by
      have := hε.pp (fC SU.mI)
      rwa [show -I + 2 * I = I by ring, e8_conj] at this
    have e2 : PP false (ε * e8) = PP true (ε * (starRingEnd ℂ) e8) := by
      have := hε.pp (fD SU.mI)
      rwa [show -I + 2 * I = I by ring, e8_conj] at this
    unfold KD KC
    rw [map_sub, map_sub, map_sub, key false _ (hε.dd DD_e), key true _ (hε.dd DD_ec),
      key false _ (hε.dd DD_ec), key true _ (hε.dd DD_e), e1, e2]; ring

theorem Fz_inj : Function.Injective Fz := by
  rw [injective_iff_map_eq_zero]
  intro n hn
  have hn' : n 0 • gg4 0 + n 1 • gg4 1 + n 2 • gg4 2 + n 3 • gg4 3 = 0 := by
    rw [← Fin.sum_univ_four (fun j => n j • gg4 j)]; exact hn
  have s1 : Sg 1 := Or.inl rfl
  have s2 : Sg (-1) := Or.inr rfl
  have hpi := Real.pi_pos.ne'
  have key : ∀ W : PF MM ℝ, (n 0 : ℝ) * KA W ((1 : ℝ) : ℂ) + n 1 * KA W ((-1 : ℝ) : ℂ) +
      n 2 * (KD W ((1 : ℝ) : ℂ) - KC W ((1 : ℝ) : ℂ)) + n 3 * (KD W ((-1 : ℝ) : ℂ) - KC W ((-1 : ℝ) : ℂ)) = 0 := by
    intro W
    obtain ⟨ω, hω⟩ := om_ex W
    have h := congrArg ω hn'
    simp only [map_add, map_zsmul, map_zero, gg4, Matrix.cons_val] at h
    rw [(hω _ s1.es).1, (hω _ s1.es).2, (hω _ s2.es).1, (hω _ s2.es).2] at h
    simpa only [zsmul_eq_mul] using h
  have k1 := key (wind (tP 1 s1))
  have k2 := key (wind (tP (-1) s2))
  have k3 := key (wind (tR 1 s1))
  have k4 := key (wind (tR (-1) s2))
  rw [(WP s1 s1).1, (WP s1 s1).2.1, (WP s1 s1).2.2, (WP s1 s2).1, (WP s1 s2).2.1, (WP s1 s2).2.2] at k1
  rw [(WP s2 s1).1, (WP s2 s1).2.1, (WP s2 s1).2.2, (WP s2 s2).1, (WP s2 s2).2.1, (WP s2 s2).2.2] at k2
  rw [(WR s1 s1).1, (WR s1 s1).2.1, (WR s1 s1).2.2, (WR s1 s2).1, (WR s1 s2).2.1, (WR s1 s2).2.2] at k3
  rw [(WR s2 s1).1, (WR s2 s1).2.1, (WR s2 s1).2.2, (WR s2 s2).1, (WR s2 s2).2.1, (WR s2 s2).2.2] at k4
  norm_num [hpi] at k1 k2 k3 k4
  funext j
  fin_cases j
  · exact k1
  · exact k2
  · exact k3
  · exact k4

theorem H1_iso : Nonempty (Ab x0 ≃+ (Fin (2 * 2) → ℤ)) :=
  ⟨(AddEquiv.ofBijective Fz ⟨Fz_inj, Fz_surj⟩).symm⟩
end homol
end OX
end M_H4

theorem OMA.solution : type_of% @OMA.S_mo_315246.main := by
  obtain ⟨A, Γ, h1, h2, h3, h4⟩ := OX.MM_geo
  exact ⟨2, le_rfl, OX.MM, inferInstance, inferInstance, inferInstance, inferInstance, OX.x0, OX.H1_iso, A, Γ,
    h1, h2, h3, h4⟩
