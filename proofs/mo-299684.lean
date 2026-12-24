import OMAStatements.S_mo_299684
-- Upstream: lefttosolve statements/mo-299684.lean (declaration OMA.S_mo_299684.main)
-- Credit: @TataSatyaPratheek

namespace OMA.D299684

open Filter Topology

/-- The norm sequence: `x 0 = e^2`, `x (k+1) = x k + log (x k)`. -/
noncomputable def xs : ℕ → ℝ
  | 0 => Real.exp 2
  | k + 1 => xs k + Real.log (xs k)

lemma xs_zero : xs 0 = Real.exp 2 := rfl

lemma xs_succ (k : ℕ) : xs (k + 1) = xs k + Real.log (xs k) := rfl

lemma xs_ge (k : ℕ) : Real.exp 2 + 2 * k ≤ xs k ∧ 2 ≤ Real.log (xs k) := by
  induction k with
  | zero => simp [xs_zero]
  | succ k ih =>
    have h1 : Real.exp 2 + 2 * ((k + 1 : ℕ) : ℝ) ≤ xs (k + 1) := by
      rw [xs_succ]; push_cast; linarith [ih.1, ih.2]
    refine ⟨h1, ?_⟩
    have h2 : Real.exp 2 ≤ xs (k + 1) := by
      have : (0 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by positivity
      linarith
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log (xs (k + 1)) := Real.log_le_log (Real.exp_pos 2) h2

lemma exp2_ge : (7 : ℝ) ≤ Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

lemma xs_ge_seven (k : ℕ) : 7 ≤ xs k := by
  have := (xs_ge k).1; have : (0:ℝ) ≤ 2 * k := by positivity
  linarith [exp2_ge]

lemma xs_pos (k : ℕ) : 0 < xs k := by linarith [xs_ge_seven k]

lemma log_xs_ge (k : ℕ) : 2 ≤ Real.log (xs k) := (xs_ge k).2

lemma xs_ge_succ (k : ℕ) : (k : ℝ) + 1 ≤ xs k := by
  have := (xs_ge k).1; have : (0:ℝ) ≤ k := by positivity
  linarith [exp2_ge]

lemma xs_strictMono : StrictMono xs := by
  apply strictMono_nat_of_lt_succ
  intro k; rw [xs_succ]; linarith [log_xs_ge k]

lemma xs_tendsto : Tendsto xs atTop atTop :=
  tendsto_atTop_mono (fun k => xs_ge_succ k)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

/-- lower bound for the count: indices `i` with `e^2 + i L ≤ y` satisfy `x i ≤ y`. -/
lemma xs_le_of (L : ℝ) (hL : 0 ≤ L) (i : ℕ) (hi : Real.exp 2 + i * L ≤ Real.exp L) :
    xs i ≤ Real.exp 2 + i * L := by
  induction i with
  | zero => simp [xs_zero]
  | succ i ih =>
    have hi' : Real.exp 2 + i * L ≤ Real.exp L := by
      push_cast at hi; nlinarith
    have h1 := ih hi'
    have h2 : Real.log (xs i) ≤ L := by
      rw [← Real.log_exp L]
      exact Real.log_le_log (xs_pos i) (h1.trans hi')
    rw [xs_succ]; push_cast; nlinarith

/-- upper bound helper: `x (m + d) ≥ d log m` for `m ≥ 1`. -/
lemma xs_ge_mul (m d : ℕ) (hm : 1 ≤ m) : (d : ℝ) * Real.log m ≤ xs (m + d) := by
  induction d with
  | zero => simp [(xs_pos m).le]
  | succ d ih =>
    have h1 : Real.log m ≤ Real.log (xs (m + d)) := by
      apply Real.log_le_log (by exact_mod_cast hm)
      have := xs_ge_succ (m + d); push_cast at this
      have : (0:ℝ) ≤ d := by positivity
      linarith
    rw [show m + (d + 1) = (m + d) + 1 by ring, xs_succ]; push_cast; linarith

lemma card_eq_ncard (y : ℝ) : Nat.card {k : ℕ // xs k ≤ y} = Set.ncard {k : ℕ | xs k ≤ y} :=
  (Nat.card_coe_set_eq _)

lemma finite_le (y : ℝ) : Set.Finite {k : ℕ | xs k ≤ y} := by
  apply (Set.finite_lt_nat (⌈y⌉₊)).subset
  intro k hk
  simp only [Set.mem_setOf_eq] at hk ⊢
  have := xs_ge_succ k
  have : (k : ℝ) < ⌈y⌉₊ := by linarith [Nat.le_ceil y]
  exact_mod_cast this

lemma card_ge (L : ℝ) (hL : 2 ≤ L) :
    (Real.exp L - Real.exp 2) / L ≤ (Nat.card {k : ℕ // xs k ≤ Real.exp L} : ℝ) := by
  set n := ⌊(Real.exp L - Real.exp 2) / L⌋₊ + 1 with hn
  have hsub : (↑(Finset.range n) : Set ℕ) ⊆ {k : ℕ | xs k ≤ Real.exp L} := by
    intro i hi
    simp only [Finset.coe_range, Set.mem_Iio] at hi
    simp only [Set.mem_setOf_eq]
    have hLpos : 0 < L := by linarith
    have hexp : Real.exp 2 ≤ Real.exp L := Real.exp_le_exp.mpr hL
    have hi2 : (i : ℝ) ≤ (Real.exp L - Real.exp 2) / L := by
      have : i ≤ ⌊(Real.exp L - Real.exp 2) / L⌋₊ := by omega
      exact (Nat.cast_le.mpr this).trans (Nat.floor_le (div_nonneg (by linarith) hLpos.le))
    have hi3 : Real.exp 2 + i * L ≤ Real.exp L := by
      rw [le_div_iff₀ hLpos] at hi2; linarith
    exact (xs_le_of L (by linarith) i hi3).trans hi3
  have := Set.ncard_le_ncard hsub (finite_le _)
  rw [Set.ncard_coe_finset, Finset.card_range] at this
  rw [card_eq_ncard]
  calc (Real.exp L - Real.exp 2) / L ≤ (n : ℝ) := by
        rw [hn]; push_cast; exact (Nat.lt_floor_add_one _).le
    _ ≤ _ := by exact_mod_cast this

lemma log_lt_half (L : ℝ) (hL : 0 < L) : Real.log L < L / 2 := by
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ L / 2 by linarith)
  have : L < Real.exp (L / 2) := by nlinarith
  calc Real.log L < Real.log (Real.exp (L / 2)) := Real.log_lt_log hL this
    _ = L / 2 := Real.log_exp _

lemma card_le (L : ℝ) (hL : 2 ≤ L) :
    (Nat.card {k : ℕ // xs k ≤ Real.exp L} : ℝ) ≤
      Real.exp L / L ^ 2 + 3 + Real.exp L / (L - 2 * Real.log L) := by
  have hLpos : 0 < L := by linarith
  set y := Real.exp L with hy
  have hypos : 0 < y := Real.exp_pos L
  set m := ⌈y / L ^ 2⌉₊ + 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hm2 : (2 : ℝ) ≤ m := by
    have : 0 < ⌈y / L ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
    rw [hm]; push_cast
    have : (1 : ℝ) ≤ ⌈y / L ^ 2⌉₊ := by exact_mod_cast this
    linarith
  have hlogm : 0 < Real.log m := Real.log_pos (by linarith)
  have hmge : y / L ^ 2 ≤ m := by
    rw [hm]; push_cast; linarith [Nat.le_ceil (y / L ^ 2)]
  have hmle : (m : ℝ) ≤ y / L ^ 2 + 2 := by
    rw [hm]; push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ y / L ^ 2 by positivity)]
  have hlogm2 : L - 2 * Real.log L ≤ Real.log m := by
    have : Real.log (y / L ^ 2) ≤ Real.log m := Real.log_le_log (by positivity) hmge
    rw [Real.log_div hypos.ne' (by positivity), hy, Real.log_exp, Real.log_pow] at this
    push_cast at this; linarith
  have hD : 0 < L - 2 * Real.log L := by linarith [log_lt_half L hLpos]
  set d := ⌊y / Real.log m⌋₊ + 1 with hd
  have hdy : y < d * Real.log m := by
    rw [hd]; push_cast
    have := Nat.lt_floor_add_one (y / Real.log m)
    rwa [div_lt_iff₀ hlogm] at this
  have hsub : {k : ℕ | xs k ≤ y} ⊆ (↑(Finset.range (m + d)) : Set ℕ) := by
    intro k hk
    simp only [Set.mem_setOf_eq] at hk
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h; push_neg at h
    have h1 := xs_ge_mul m d hm1
    have h2 : xs (m + d) ≤ xs k := xs_strictMono.monotone h
    linarith
  have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Finset.card_range] at this
  rw [card_eq_ncard]
  have hdle : (d : ℝ) ≤ y / (L - 2 * Real.log L) + 1 := by
    rw [hd]; push_cast
    have h1 := Nat.floor_le (show 0 ≤ y / Real.log m by positivity)
    have h2 : y / Real.log m ≤ y / (L - 2 * Real.log L) :=
      div_le_div_of_nonneg_left hypos.le hD hlogm2
    linarith
  calc (Set.ncard {k : ℕ | xs k ≤ y} : ℝ) ≤ ((m + d : ℕ) : ℝ) := by exact_mod_cast this
    _ ≤ _ := by push_cast; linarith

lemma prime_geodesic :
    Tendsto (fun L : ℝ => (Nat.card {k : ℕ // xs k ≤ Real.exp L} : ℝ) / (Real.exp L / L))
      atTop (𝓝 1) := by
  have hlo : Tendsto (fun L : ℝ => 1 - Real.exp 2 * Real.exp (-L)) atTop (𝓝 1) := by
    have : Tendsto (fun L : ℝ => Real.exp (-L)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    simpa using (this.const_mul (Real.exp 2)).const_sub 1
  have hhi : Tendsto (fun L : ℝ => L⁻¹ + 3 * (L * Real.exp (-L)) +
      1 / (1 - 2 * (Real.log L / L))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h2 : Tendsto (fun L : ℝ => L * Real.exp (-L)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h3 : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h4 : Tendsto (fun L : ℝ => 1 / (1 - 2 * (Real.log L / L))) atTop (𝓝 1) := by
      have := ((h3.const_mul 2).const_sub 1)
      simp only [mul_zero, sub_zero] at this
      simpa using this.inv₀ one_ne_zero
    simpa using (h1.add (h2.const_mul 3)).add h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with L hL
    have hLpos : 0 < L := by linarith
    have hq : 0 < Real.exp L / L := by positivity
    rw [le_div_iff₀ hq]
    have := card_ge L hL
    have e1 : Real.exp 2 * Real.exp (-L) * Real.exp L = Real.exp 2 := by
      rw [mul_assoc, ← Real.exp_add]; simp
    calc (1 - Real.exp 2 * Real.exp (-L)) * (Real.exp L / L)
        = (Real.exp L - Real.exp 2) / L := by
          rw [sub_mul, one_mul, mul_div_assoc', e1]; ring
      _ ≤ _ := this
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with L hL
    have hLpos : 0 < L := by linarith
    have hq : 0 < Real.exp L / L := by positivity
    rw [div_le_iff₀ hq]
    have := card_le L hL
    have hD : 0 < L - 2 * Real.log L := by linarith [log_lt_half L hLpos]
    have e1 : Real.exp (-L) * Real.exp L = 1 := by rw [← Real.exp_add]; simp
    have hE : 0 < Real.exp L := Real.exp_pos L
    calc (Nat.card {k : ℕ // xs k ≤ Real.exp L} : ℝ)
        ≤ Real.exp L / L ^ 2 + 3 + Real.exp L / (L - 2 * Real.log L) := this
      _ = (L⁻¹ + 3 * (L * Real.exp (-L)) + 1 / (1 - 2 * (Real.log L / L))) *
            (Real.exp L / L) := by
          have h1 : 1 - 2 * (Real.log L / L) = (L - 2 * Real.log L) / L := by
            field_simp
          have hD' := hD.ne'
          have hE' := hE.ne'
          have hL' := hLpos.ne'
          rw [h1, Real.exp_neg]
          field_simp

end OMA.D299684
namespace OMA.D299684

open Filter Topology

/-- `u k = log (x k)`. -/
noncomputable def u (k : ℕ) : ℝ := Real.log (xs k)

lemma u_ge (k : ℕ) : 2 ≤ u k := log_xs_ge k

lemma exp_u (k : ℕ) : Real.exp (u k) = xs k := Real.exp_log (xs_pos k)

/-- the comparison sequence `exp (-(p u_k)) = x_k ^ (-p)`. -/
noncomputable def sk (p : ℝ) (k : ℕ) : ℝ := Real.exp (-(p * u k))

lemma summable_sk (p : ℝ) (hp : 1 < p) : Summable (sk p) := by
  have h : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-p)) := by
    have := (Real.summable_nat_rpow (p := -p)).mpr (by linarith)
    have h2 := (summable_nat_add_iff 1).mpr this
    simpa using h2
  refine Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) (fun k => ?_) h
  have e : sk p k = xs k ^ (-p) := by
    rw [sk, Real.rpow_def_of_pos (xs_pos k), u]; ring_nf
  rw [e]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (xs_ge_succ k) (by linarith)

lemma exp_neg_one_le : Real.exp (-1) ≤ 1 / 2 := by
  have := Real.add_one_le_exp 1
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma exp_neg_two_le : Real.exp (-2) ≤ 1 / 2 := by
  have := exp2_ge
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma cpow_xs (k : ℕ) (c : ℂ) : (xs k : ℂ) ^ c = Complex.exp ((u k : ℂ) * c) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (xs_pos k).ne'), u,
    Complex.ofReal_log (xs_pos k).le]

/-- the factors `x_k ^ (-(s+j))`. -/
noncomputable def z (k j : ℕ) (s : ℂ) : ℂ := (xs k : ℂ) ^ (-(s + (j : ℂ)))

lemma norm_z (k j : ℕ) (s : ℂ) : ‖z k j s‖ = Real.exp (-(u k * (s.re + j))) := by
  rw [z, cpow_xs, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]
  ring

lemma z_half (k j : ℕ) (s : ℂ) (hs : 1 / 2 ≤ s.re) : ‖z k j s‖ ≤ 1 / 2 * (1 / 2) ^ j := by
  rw [norm_z]
  have hu := u_ge k
  have hj : (0 : ℝ) ≤ j := by positivity
  have h1 : -(u k * (s.re + j)) ≤ -1 + j * (-2) := by nlinarith
  calc Real.exp (-(u k * (s.re + j))) ≤ Real.exp (-1 + j * (-2)) := Real.exp_le_exp.mpr h1
    _ = Real.exp (-1) * Real.exp (-2) ^ j := by rw [Real.exp_add, Real.exp_nat_mul]
    _ ≤ 1 / 2 * (1 / 2) ^ j := by
        gcongr
        · exact exp_neg_one_le
        · exact exp_neg_two_le

lemma z_le_half (k j : ℕ) (s : ℂ) (hs : 1 / 2 ≤ s.re) : ‖z k j s‖ ≤ 1 / 2 := by
  have := z_half k j s hs
  have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith [norm_nonneg (z k j s)]

lemma z_succ_le (k j : ℕ) (s : ℂ) (hs : 3 / 4 ≤ s.re) :
    ‖z k (j + 1) s‖ ≤ sk (3 / 2) k * (1 / 2) ^ j := by
  rw [norm_z, sk]
  have hu := u_ge k
  have hj : (0 : ℝ) ≤ j := by positivity
  have h1 : -(u k * (s.re + ((j + 1 : ℕ) : ℝ))) ≤ -(3 / 2 * u k) + j * (-2) := by
    push_cast; nlinarith
  calc Real.exp (-(u k * (s.re + ((j + 1 : ℕ) : ℝ))))
      ≤ Real.exp (-(3 / 2 * u k) + j * (-2)) := Real.exp_le_exp.mpr h1
    _ = Real.exp (-(3 / 2 * u k)) * Real.exp (-2) ^ j := by rw [Real.exp_add, Real.exp_nat_mul]
    _ ≤ Real.exp (-(3 / 2 * u k)) * (1 / 2) ^ j := by
        gcongr; exact exp_neg_two_le

lemma z_zero_sq_le (k : ℕ) (s : ℂ) (hs : 3 / 4 ≤ s.re) : ‖z k 0 s‖ ^ 2 ≤ sk (3 / 2) k := by
  rw [norm_z, sk, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hu := u_ge k
  push_cast; nlinarith

/-- `log (1 - z)`. -/
noncomputable def ell (k j : ℕ) (s : ℂ) : ℂ := Complex.log (1 - z k j s)

lemma norm_ell_le (k j : ℕ) (s : ℂ) (hs : 1 / 2 ≤ s.re) :
    ‖ell k j s‖ ≤ 3 / 2 * ‖z k j s‖ := by
  have h := Complex.norm_log_one_add_half_le_self (z := -z k j s)
    (by rw [norm_neg]; exact z_le_half k j s hs)
  rw [norm_neg, ← sub_eq_add_neg] at h
  exact h

lemma norm_ell_add_le (k j : ℕ) (s : ℂ) (hs : 1 / 2 ≤ s.re) :
    ‖ell k j s + z k j s‖ ≤ ‖z k j s‖ ^ 2 := by
  have hz := z_le_half k j s hs
  have h := Complex.norm_log_one_add_sub_self_le (z := -z k j s)
    (by rw [norm_neg]; linarith)
  rw [norm_neg, ← sub_eq_add_neg, sub_neg_eq_add] at h
  refine h.trans ?_
  have h1 : (1 - ‖z k j s‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h2 : 0 ≤ ‖z k j s‖ ^ 2 := by positivity
  calc ‖z k j s‖ ^ 2 * (1 - ‖z k j s‖)⁻¹ / 2 ≤ ‖z k j s‖ ^ 2 * 2 / 2 := by gcongr
    _ = ‖z k j s‖ ^ 2 := by ring

lemma summable_ell (k : ℕ) (s : ℂ) (hs : 1 / 2 ≤ s.re) : Summable (fun j => ell k j s) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num) (by norm_num :
    (1 / 2 : ℝ) < 1)).mul_left (3 / 2 * (1 / 2))) (fun j => ?_)
  calc ‖ell k j s‖ ≤ 3 / 2 * ‖z k j s‖ := norm_ell_le k j s hs
    _ ≤ 3 / 2 * (1 / 2 * (1 / 2) ^ j) := by gcongr; exact z_half k j s hs
    _ = 3 / 2 * (1 / 2) * (1 / 2) ^ j := by ring

/-- the inner logarithmic sum. -/
noncomputable def A (k : ℕ) (s : ℂ) : ℂ := ∑' j, ell k j s

/-- the remainder term `A k s + x_k^(-s)`. -/
noncomputable def r (k : ℕ) (s : ℂ) : ℂ := A k s + z k 0 s

lemma r_bound (k : ℕ) (s : ℂ) (hs : 3 / 4 ≤ s.re) : ‖r k s‖ ≤ 4 * sk (3 / 2) k := by
  have hs' : 1 / 2 ≤ s.re := by linarith
  have hsum := summable_ell k s hs'
  have hA : A k s = ell k 0 s + ∑' j, ell k (j + 1) s := hsum.tsum_eq_zero_add
  have hg : Summable (fun j : ℕ => 3 / 2 * (sk (3 / 2) k * (1 / 2) ^ j)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      (sk (3 / 2) k)).mul_left (3 / 2)
  have hb : ∀ j, ‖ell k (j + 1) s‖ ≤ 3 / 2 * (sk (3 / 2) k * (1 / 2) ^ j) := fun j =>
    (norm_ell_le k (j + 1) s hs').trans (by gcongr; exact z_succ_le k j s hs)
  have htail : ‖∑' j, ell k (j + 1) s‖ ≤ 3 * sk (3 / 2) k := by
    refine (tsum_of_norm_bounded hg.hasSum hb).trans (le_of_eq ?_)
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have h0 : ‖ell k 0 s + z k 0 s‖ ≤ sk (3 / 2) k :=
    (norm_ell_add_le k 0 s hs').trans (z_zero_sq_le k s hs)
  rw [r, hA, show ell k 0 s + ∑' j, ell k (j + 1) s + z k 0 s
      = (ell k 0 s + z k 0 s) + ∑' j, ell k (j + 1) s by ring]
  calc _ ≤ ‖ell k 0 s + z k 0 s‖ + ‖∑' j, ell k (j + 1) s‖ := norm_add_le _ _
    _ ≤ sk (3 / 2) k + 3 * sk (3 / 2) k := add_le_add h0 htail
    _ = 4 * sk (3 / 2) k := by ring

lemma continuous_z (k j : ℕ) : Continuous (fun s => z k j s) := by
  unfold z
  exact (continuous_id.add continuous_const).neg.const_cpow
    (Or.inl (by exact_mod_cast (xs_pos k).ne'))

/-- the half-plane `re s > 3/4`. -/
def V : Set ℂ := {s | 3 / 4 < s.re}

lemma isOpen_V : IsOpen V := isOpen_lt continuous_const Complex.continuous_re

lemma continuousOn_ell (k j : ℕ) : ContinuousOn (fun s => ell k j s) V := by
  unfold ell
  refine ((continuous_const.sub (continuous_z k j)).continuousOn).clog (fun s hs => ?_)
  have hz := z_le_half k j s (by simp only [V, Set.mem_setOf_eq] at hs; linarith)
  show 1 - z k j s ∈ Complex.slitPlane
  rw [sub_eq_add_neg]
  exact Complex.mem_slitPlane_of_norm_lt_one (by rw [norm_neg]; linarith)

lemma continuousOn_r (k : ℕ) : ContinuousOn (fun s => r k s) V := by
  unfold r A
  refine ContinuousOn.add ?_ (continuous_z k 0).continuousOn
  refine continuousOn_tsum (fun j => continuousOn_ell k j)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num :
      (1 / 2 : ℝ) < 1)).mul_left (3 / 2 * (1 / 2))) (fun j s hs => ?_)
  have hs' : 1 / 2 ≤ s.re := by simp only [V, Set.mem_setOf_eq] at hs; linarith
  calc ‖ell k j s‖ ≤ 3 / 2 * ‖z k j s‖ := norm_ell_le k j s hs'
    _ ≤ 3 / 2 * (1 / 2 * (1 / 2) ^ j) := by gcongr; exact z_half k j s hs'
    _ = 3 / 2 * (1 / 2) * (1 / 2) ^ j := by ring

/-- the full remainder. -/
noncomputable def R (s : ℂ) : ℂ := ∑' k, r k s

lemma continuousAt_R : ContinuousAt R 1 := by
  have h : ContinuousOn R V :=
    continuousOn_tsum (fun k => continuousOn_r k) ((summable_sk (3 / 2) (by norm_num)).mul_left 4)
      (fun k s hs => r_bound k s (by simp only [V, Set.mem_setOf_eq] at hs; linarith))
  exact h.continuousAt (isOpen_V.mem_nhds (by simp [V]; norm_num))

/-- `E0 s = ∑ x_k^(-s)`. -/
noncomputable def E0 (s : ℂ) : ℂ := ∑' k, z k 0 s

lemma summable_z0 (s : ℂ) (hs : 1 < s.re) : Summable (fun k => z k 0 s) := by
  refine Summable.of_norm_bounded (summable_sk s.re hs) (fun k => ?_)
  rw [norm_z, sk]; apply le_of_eq; congr 1; push_cast; ring

lemma prod_eq (s : ℂ) (hs : 1 < s.re) :
    ∏' k : ℕ, ∏' j : ℕ, (1 - ((xs k : ℂ) ^ (-(s + (j : ℂ))))) = Complex.exp (R s - E0 s) := by
  have hs' : 1 / 2 ≤ s.re := by linarith
  have hinner : ∀ k, ∏' j : ℕ, (1 - ((xs k : ℂ) ^ (-(s + (j : ℂ))))) = Complex.exp (A k s) := by
    intro k
    have h := (summable_ell k s hs').hasSum.cexp
    have e : (Complex.exp ∘ fun j => ell k j s) =
        fun j : ℕ => 1 - (xs k : ℂ) ^ (-(s + (j : ℂ))) := by
      funext j
      simp only [Function.comp, ell]
      rw [Complex.exp_log]
      · rfl
      intro h0
      have : z k j s = 1 := by rw [sub_eq_zero] at h0; exact h0.symm
      have := z_le_half k j s hs'
      rw [‹z k j s = 1›] at this; norm_num at this
    rw [e] at h
    exact h.tprod_eq
  simp_rw [hinner]
  have hr : Summable (fun k => r k s) :=
    Summable.of_norm_bounded ((summable_sk (3 / 2) (by norm_num)).mul_left 4)
      (fun k => r_bound k s (by linarith))
  have hsum : HasSum (fun k => A k s) (R s - E0 s) := by
    have e : (fun k => A k s) = fun k => r k s - z k 0 s := by
      funext k; simp [r]
    rw [e]
    exact hr.hasSum.sub (summable_z0 s hs).hasSum
  exact hsum.cexp.tprod_eq

end OMA.D299684
namespace OMA.D299684

open Filter Topology

lemma uz_bound (η : ℝ) (hη : 0 < η) (k : ℕ) (w : ℂ) (hw : 1 + η ≤ w.re) :
    ‖(u k : ℂ) * z k 0 w‖ ≤ 2 / η * sk (1 + η / 2) k := by
  have hu := u_ge k
  rw [norm_mul, norm_z, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have h1 : Real.exp (-(u k * (w.re + ((0 : ℕ) : ℝ)))) ≤ Real.exp (-(u k * (1 + η))) :=
    Real.exp_le_exp.mpr (by push_cast; nlinarith)
  have h2 : u k ≤ 2 / η * Real.exp (η / 2 * u k) := by
    have := Real.add_one_le_exp (η / 2 * u k)
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]; nlinarith
  calc u k * Real.exp (-(u k * (w.re + ((0 : ℕ) : ℝ))))
      ≤ (2 / η * Real.exp (η / 2 * u k)) * Real.exp (-(u k * (1 + η))) :=
        mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)
    _ = 2 / η * sk (1 + η / 2) k := by
        rw [sk, mul_assoc, ← Real.exp_add]; congr 2; ring

lemma summable_uz (s : ℂ) (hs : 1 < s.re) : Summable (fun k => (u k : ℂ) * z k 0 s) :=
  Summable.of_norm_bounded ((summable_sk _ (by linarith)).mul_left _)
    (fun k => uz_bound ((s.re - 1) / 2) (by linarith) k s (by linarith))

lemma hasDerivAt_E0 (s : ℂ) (hs : 1 < s.re) :
    HasDerivAt E0 (∑' k, -((u k : ℂ) * z k 0 s)) s := by
  set η := (s.re - 1) / 2 with hη
  have hηpos : 0 < η := by linarith
  set t : Set ℂ := {w | 1 + η < w.re} with ht_def
  have ht : IsOpen t := isOpen_lt continuous_const Complex.continuous_re
  have hpc : IsPreconnected t := (convex_halfSpace_re_gt (1 + η)).isPreconnected
  have hst : s ∈ t := by simp only [t, Set.mem_setOf_eq]; linarith
  have hder : ∀ k w, w ∈ t → HasDerivAt (fun w => z k 0 w) (-((u k : ℂ) * z k 0 w)) w := by
    intro k w _
    have hu : ((u k : ℝ) : ℂ) = Complex.log (xs k) := by
      unfold u; exact Complex.ofReal_log (xs_pos k).le
    have h1 : HasDerivAt (fun x : ℂ => -(x + ((0 : ℕ) : ℂ))) (-1) w :=
      ((hasDerivAt_id' w).add_const _).neg
    have h := h1.const_cpow (c := (xs k : ℂ)) (Or.inl (by exact_mod_cast (xs_pos k).ne'))
    have e : -((u k : ℂ) * z k 0 w) =
        (xs k : ℂ) ^ (-(w + ((0 : ℕ) : ℂ))) * Complex.log (xs k) * -1 := by
      rw [hu, z]; ring
    rw [e]; exact h
  have hbound : ∀ k w, w ∈ t → ‖-((u k : ℂ) * z k 0 w)‖ ≤ 2 / η * sk (1 + η / 2) k := by
    intro k w hw
    simp only [t, Set.mem_setOf_eq] at hw
    rw [norm_neg]; exact uz_bound η hηpos k w hw.le
  exact hasDerivAt_tsum_of_isPreconnected ((summable_sk _ (by linarith)).mul_left _) ht hpc hder
    hbound hst (summable_z0 s hs) hst

/-- `a k w = x_k ^ (-w)`. -/
noncomputable def a (k : ℕ) (w : ℂ) : ℂ := Complex.exp (-((u k : ℂ) * w))

/-- `μ k = u_k / x_k`. -/
noncomputable def mu (k : ℕ) : ℝ := u k * Real.exp (-u k)

lemma mu_eq (k : ℕ) : mu k = u k / xs k := by
  rw [mu, Real.exp_neg, exp_u, div_eq_mul_inv]

lemma mu_nonneg (k : ℕ) : 0 ≤ mu k := by
  rw [mu]; have := u_ge k; positivity

lemma mu_le_one (k : ℕ) : mu k ≤ 1 := by
  rw [mu_eq, div_le_one (xs_pos k), u]
  linarith [Real.log_le_sub_one_of_pos (xs_pos k)]

lemma u_succ (k : ℕ) : u (k + 1) = u k + Real.log (1 + mu k) := by
  have h : xs (k + 1) = xs k * (1 + mu k) := by
    rw [xs_succ, mu_eq, mul_add, mul_one, mul_div_cancel₀ _ (xs_pos k).ne', u]
  rw [u, h, Real.log_mul (xs_pos k).ne' (by linarith [mu_nonneg k]), ← u]

lemma lam_le (k : ℕ) : 0 ≤ Real.log (1 + mu k) ∧ Real.log (1 + mu k) ≤ mu k ∧
    mu k - Real.log (1 + mu k) ≤ mu k ^ 2 := by
  have h0 := mu_nonneg k
  refine ⟨Real.log_nonneg (by linarith), ?_, ?_⟩
  · linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + mu k by linarith)]
  · have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + mu k by linarith)
    have h2 : mu k - mu k ^ 2 ≤ 1 - (1 + mu k)⁻¹ := by
      rw [show 1 - (1 + mu k)⁻¹ = mu k / (1 + mu k) by field_simp; ring]
      rw [le_div_iff₀ (by linarith)]
      nlinarith [pow_two_nonneg (mu k), mul_nonneg h0 (pow_two_nonneg (mu k))]
    linarith

lemma mu_sq_le (k : ℕ) : mu k ^ 2 ≤ 16 * sk (3 / 2) k := by
  have hu := u_ge k
  have h1 : u k ≤ 4 * Real.exp (u k / 4) := by
    have := Real.add_one_le_exp (u k / 4); linarith
  have h2 : mu k ≤ 4 * Real.exp (-(3 / 4 * u k)) := by
    rw [mu]
    calc u k * Real.exp (-u k) ≤ 4 * Real.exp (u k / 4) * Real.exp (-u k) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 4 * Real.exp (-(3 / 4 * u k)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have h3 := mu_nonneg k
  calc mu k ^ 2 ≤ (4 * Real.exp (-(3 / 4 * u k))) ^ 2 := pow_le_pow_left₀ h3 h2 2
    _ = 16 * sk (3 / 2) k := by
        rw [sk, mul_pow, ← Real.exp_nat_mul]; norm_num; ring

lemma D_bound (k : ℕ) (w : ℂ) (hw0 : 0 < w.re) (hw1 : ‖w‖ ≤ 1 / 2) :
    ‖(u k : ℂ) * z k 0 (w + 1) - (a k w - a (k + 1) w) / w‖ ≤ 32 * sk (3 / 2) k := by
  have hw : w ≠ 0 := by
    intro h; rw [h] at hw0; simp at hw0
  set lam := Real.log (1 + mu k) with hlam
  obtain ⟨hl0, hl1, hl2⟩ := lam_le k
  have hz : z k 0 (w + 1) = a k w * (Real.exp (-u k) : ℂ) := by
    rw [z, cpow_xs, a, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have ha : a (k + 1) w = a k w * Complex.exp (-((lam : ℂ) * w)) := by
    rw [a, a, ← Complex.exp_add, u_succ]
    congr 1; push_cast; ring
  have key : (u k : ℂ) * z k 0 (w + 1) - (a k w - a (k + 1) w) / w =
      a k w * (((mu k - lam : ℝ) : ℂ) +
        (Complex.exp (-((lam : ℂ) * w)) - 1 - (-((lam : ℂ) * w))) / w) := by
    rw [hz, ha, mu]
    push_cast
    field_simp
    ring
  rw [key, norm_mul]
  have hnA : ‖a k w‖ ≤ 1 := by
    rw [a, Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    have : (-((u k : ℂ) * w)).re = -(u k * w.re) := by simp [Complex.mul_re]
    rw [this]; have := u_ge k; nlinarith
  have hlw : ‖-((lam : ℂ) * w)‖ ≤ 1 := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
    have := mu_le_one k
    nlinarith [norm_nonneg w]
  have hE := Complex.norm_exp_sub_one_sub_id_le hlw
  have hq : ‖(Complex.exp (-((lam : ℂ) * w)) - 1 - (-((lam : ℂ) * w))) / w‖ ≤ mu k ^ 2 := by
    rw [norm_div]
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    rw [div_le_iff₀ hwpos]
    refine hE.trans ?_
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0, mul_pow]
    have h1 : lam ^ 2 ≤ mu k ^ 2 := pow_le_pow_left₀ hl0 hl1 2
    have h2 : ‖w‖ ^ 2 ≤ ‖w‖ := by nlinarith [norm_nonneg w]
    calc lam ^ 2 * ‖w‖ ^ 2 ≤ mu k ^ 2 * ‖w‖ := by
          apply mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := rfl
  have hr : ‖(((mu k - lam : ℝ) : ℂ))‖ ≤ mu k ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; exact hl2
  have hin := (norm_add_le _ _).trans (add_le_add hr hq)
  have hmu := mu_sq_le k
  calc ‖a k w‖ * ‖_‖ ≤ 1 * (mu k ^ 2 + mu k ^ 2) :=
        mul_le_mul hnA hin (norm_nonneg _) zero_le_one
    _ ≤ 32 * sk (3 / 2) k := by linarith

lemma tendsto_a (w : ℂ) (hw0 : 0 < w.re) : Tendsto (fun n => a n w) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hn : ∀ n, ‖a n w‖ = Real.exp (-(u n * w.re)) := by
    intro n; rw [a, Complex.norm_exp]; congr 1; simp [Complex.mul_re]
  simp_rw [hn]
  have hu : Tendsto u atTop atTop := Real.tendsto_log_atTop.comp xs_tendsto
  exact Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (hu.atTop_mul_const hw0))

lemma tsum_uz (w : ℂ) (hw0 : 0 < w.re) (hw1 : ‖w‖ ≤ 1 / 2) :
    ∑' k, (u k : ℂ) * z k 0 (w + 1) = a 0 w / w +
      ∑' k, ((u k : ℂ) * z k 0 (w + 1) - (a k w - a (k + 1) w) / w) := by
  have hs : 1 < (w + 1).re := by simp; linarith
  have hD : Summable (fun k => (u k : ℂ) * z k 0 (w + 1) - (a k w - a (k + 1) w) / w) :=
    Summable.of_norm_bounded ((summable_sk (3 / 2) (by norm_num)).mul_left 32)
      (fun k => D_bound k w hw0 hw1)
  have hUZ := summable_uz (w + 1) hs
  have hT : Summable (fun k => (a k w - a (k + 1) w) / w) := by
    have := hUZ.sub hD
    have e : (fun k => (u k : ℂ) * z k 0 (w + 1) - ((u k : ℂ) * z k 0 (w + 1) -
        (a k w - a (k + 1) w) / w)) = fun k => (a k w - a (k + 1) w) / w := by
      funext k; ring
    rw [e] at this; exact this
  have hTsum : ∑' k, (a k w - a (k + 1) w) / w = a 0 w / w := by
    have h1 := hT.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun n => ∑ k ∈ Finset.range n, (a k w - a (k + 1) w) / w) atTop
        (𝓝 (a 0 w / w)) := by
      have : ∀ n, ∑ k ∈ Finset.range n, (a k w - a (k + 1) w) / w = (a 0 w - a n w) / w := by
        intro n; rw [← Finset.sum_div, Finset.sum_range_sub']
      simp_rw [this]
      have := ((tendsto_a w hw0).const_sub (a 0 w)).div_const w
      simpa using this
    exact tendsto_nhds_unique h1 h2
  rw [← hTsum, ← hT.tsum_add hD]
  congr 1; funext k; ring

/-- `G0 s = E0 s + log (s - 1)`. -/
noncomputable def G0 (s : ℂ) : ℂ := E0 s + Complex.log (s - 1)

/-- the half-disc. -/
def U : Set ℂ := Metric.ball 1 (1 / 2) ∩ {s | 1 < s.re}

lemma convex_U : Convex ℝ U := (convex_ball 1 (1 / 2)).inter (convex_halfSpace_re_gt 1)

/-- the Lipschitz constant. -/
noncomputable def Mc : ℝ := 32 * ∑' k, sk (3 / 2) k + 4

lemma hasDerivAt_G0 (s : ℂ) (hs : s ∈ U) :
    HasDerivAt G0 ((∑' k, -((u k : ℂ) * z k 0 s)) + 1 / (s - 1)) s := by
  have hre : 1 < s.re := hs.2
  have h1 := hasDerivAt_E0 s hre
  have h2 : HasDerivAt (fun t => Complex.log (t - 1)) (1 / (s - 1)) s :=
    ((hasDerivAt_id s).sub_const 1).clog (Or.inl (by simp; linarith))
  exact h1.add h2

lemma deriv_bound (s : ℂ) (hs : s ∈ U) :
    ‖(∑' k, -((u k : ℂ) * z k 0 s)) + 1 / (s - 1)‖ ≤ Mc := by
  set w := s - 1 with hw
  have hs2 : 1 < s.re := hs.2
  have hw0 : 0 < w.re := by simp [w]; linarith
  have hw1 : ‖w‖ ≤ 1 / 2 := by
    have := hs.1; rw [Metric.mem_ball, dist_eq_norm] at this; exact this.le
  have hwne : w ≠ 0 := by intro h; rw [h] at hw0; simp at hw0
  have hsw : s = w + 1 := by simp [w]
  rw [tsum_neg, hsw, tsum_uz w hw0 hw1]
  set Dsum := ∑' k, ((u k : ℂ) * z k 0 (w + 1) - (a k w - a (k + 1) w) / w)
  have e : -(a 0 w / w + Dsum) + 1 / w = (1 - a 0 w) / w - Dsum := by
    field_simp; ring
  rw [e]
  have hD : ‖Dsum‖ ≤ 32 * ∑' k, sk (3 / 2) k := by
    rw [← tsum_mul_left]
    exact tsum_of_norm_bounded ((summable_sk (3 / 2) (by norm_num)).mul_left 32).hasSum
      (fun k => D_bound k w hw0 hw1)
  have ha0 : ‖(1 - a 0 w) / w‖ ≤ 4 := by
    have hu0 : u 0 = 2 := by rw [u, xs_zero, Real.log_exp]
    have h2w : ‖-((u 0 : ℂ) * w)‖ ≤ 1 := by
      rw [hu0, norm_neg, norm_mul]; simp; linarith
    have := Complex.norm_exp_sub_one_le h2w
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hwne), norm_sub_rev, a]
    refine this.trans (le_of_eq ?_)
    rw [hu0, norm_neg, norm_mul]; simp; ring
  calc ‖(1 - a 0 w) / w - Dsum‖ ≤ ‖(1 - a 0 w) / w‖ + ‖Dsum‖ := norm_sub_le _ _
    _ ≤ 4 + 32 * ∑' k, sk (3 / 2) k := add_le_add ha0 hD
    _ = Mc := by rw [Mc]; ring

lemma Mc_nonneg : 0 ≤ Mc := by
  rw [Mc]
  have : 0 ≤ ∑' k, sk (3 / 2) k := tsum_nonneg (fun k => (Real.exp_pos _).le)
  linarith

lemma G0_lip (x : ℂ) (hx : x ∈ U) (y : ℂ) (hy : y ∈ U) : ‖G0 y - G0 x‖ ≤ Mc * ‖y - x‖ :=
  convex_U.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hasDerivAt_G0 s hs).hasDerivWithinAt) (fun s hs => deriv_bound s hs) hx hy

lemma U_neBot : (𝓝[U] (1 : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  set t := min (ε / 2) (1 / 4) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 4 := min_le_right _ _
  have ht2 : t ≤ ε / 2 := min_le_left _ _
  refine ⟨1 + (t : ℂ), ⟨?_, ?_⟩, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]; simp; rw [abs_of_pos ht0]; linarith
  · simp; linarith
  · rw [dist_eq_norm]; simp; rw [abs_of_pos ht0]; linarith

lemma exists_lim : ∃ l, Tendsto G0 (𝓝[U] 1) (𝓝 l) := by
  haveI := U_neBot
  refine cauchy_map_iff_exists_tendsto.mp ?_
  rw [Metric.cauchy_iff]
  refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
  have hM := Mc_nonneg
  refine ⟨G0 '' (U ∩ Metric.ball 1 (ε / (2 * (Mc + 1)))), ?_, ?_⟩
  · rw [Filter.mem_map]
    apply Filter.mem_of_superset (inter_mem_nhdsWithin U
      (Metric.ball_mem_nhds (1 : ℂ) (show 0 < ε / (2 * (Mc + 1)) by positivity)))
    intro x hx; exact ⟨x, hx, rfl⟩
  · rintro _ ⟨x, ⟨hxU, hxb⟩, rfl⟩ _ ⟨y, ⟨hyU, hyb⟩, rfl⟩
    rw [dist_eq_norm]
    have h := G0_lip y hyU x hxU
    rw [Metric.mem_ball, dist_eq_norm] at hxb hyb
    have hxy : ‖x - y‖ < ε / (Mc + 1) := by
      calc ‖x - y‖ = ‖(x - 1) - (y - 1)‖ := by ring_nf
        _ ≤ ‖x - 1‖ + ‖y - 1‖ := norm_sub_le _ _
        _ < ε / (2 * (Mc + 1)) + ε / (2 * (Mc + 1)) := add_lt_add hxb hyb
        _ = ε / (Mc + 1) := by field_simp; ring
    have h2 : Mc * ‖x - y‖ ≤ Mc * (ε / (Mc + 1)) := mul_le_mul_of_nonneg_left hxy.le hM
    have h3 : Mc * (ε / (Mc + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
    linarith

lemma exists_selberg : ∃ S : ℂ → ℂ, (∀ s : ℂ, 1 < s.re →
      S s = ∏' k : ℕ, ∏' j : ℕ, (1 - ((xs k : ℂ) ^ (-(s + (j : ℂ)))))) ∧
      DifferentiableAt ℂ S 1 := by
  obtain ⟨l, hl⟩ := exists_lim
  set c := Complex.exp (R 1 - l) with hc
  refine ⟨fun s => if 1 < s.re then Complex.exp (R s - E0 s) else c * (s - 1),
    fun s hs => by simp only [hs, if_true]; exact (prod_eq s hs).symm, ?_⟩
  refine (show HasDerivAt _ c (1 : ℂ) from hasDerivAt_iff_tendsto_slope.mpr ?_).differentiableAt
  set F : ℂ → ℂ := fun s => if 1 < s.re then Complex.exp (R s - G0 s) else c with hF
  have hH : Tendsto (fun s => Complex.exp (R s - G0 s)) (𝓝[{s : ℂ | 1 < s.re}] 1) (𝓝 c) := by
    have hR : Tendsto R (𝓝[{s : ℂ | 1 < s.re}] 1) (𝓝 (R 1)) :=
      continuousAt_R.tendsto.mono_left nhdsWithin_le_nhds
    have hG : Tendsto G0 (𝓝[{s : ℂ | 1 < s.re}] 1) (𝓝 l) := by
      have e : 𝓝[U] (1 : ℂ) = 𝓝[{s : ℂ | 1 < s.re}] 1 :=
        nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 1 (by norm_num)))
      rw [← e]; exact hl
    exact (Complex.continuous_exp.tendsto _).comp (hR.sub hG)
  have hFt : Tendsto F (𝓝 1) (𝓝 c) := by
    refine Tendsto.if ?_ ?_
    · exact hH
    · exact tendsto_const_nhds.mono_left inf_le_left
  refine (hFt.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have h1 : ¬ (1 < (1 : ℂ).re) := by simp
  simp only [F, slope, vsub_eq_sub, smul_eq_mul, h1, if_false, sub_self, mul_zero, sub_zero]
  split_ifs with h
  · rw [G0, show R s - (E0 s + Complex.log (s - 1)) = (R s - E0 s) - Complex.log (s - 1) by ring,
      Complex.exp_sub, Complex.exp_log hs1]
    field_simp
  · field_simp

end OMA.D299684
namespace OMA.D299684

open Filter Topology

/-- a spectral zeta with prescribed derivative `b` at `0`. -/
noncomputable def zetaB (b : ℂ) (w : ℂ) : ℂ :=
  if 1 < w.re then ∑' n : ℕ, ((((n + 1 : ℕ) : ℝ) : ℂ) ^ (-w)) else b * w

lemma zetaB_eventually (b : ℂ) : zetaB b =ᶠ[𝓝 0] fun w => b * w := by
  have h : {w : ℂ | w.re < 1} ∈ 𝓝 (0 : ℂ) :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by simp)
  filter_upwards [h] with w hw
  have : ¬ (1 < w.re) := not_lt.mpr (le_of_lt hw)
  simp [zetaB, this]

lemma zetaB_hasDerivAt (b : ℂ) : HasDerivAt (zetaB b) b 0 := by
  have h := (hasDerivAt_id (0 : ℂ)).const_mul b
  simp only [mul_one] at h
  exact h.congr_of_eventuallyEq (zetaB_eventually b)

/-- the bundled data with spectral-zeta derivative `b` at `0`. -/
noncomputable def mkData (b : ℂ) (S : ℂ → ℂ)
    (hS1 : ∀ s : ℂ, 1 < s.re →
      S s = ∏' k : ℕ, ∏' j : ℕ, (1 - ((xs k : ℂ) ^ (-(s + (j : ℂ))))))
    (hS2 : DifferentiableAt ℂ S 1) : OMA.S_mo_299684.CompactHyperbolicSurfaceData where
  genus := 2
  genus_ge_two := le_rfl
  lam := fun n => (n : ℝ)
  lam_zero := by simp
  lam_pos := fun n => by positivity
  lam_mono := Nat.mono_cast
  lam_tendsto_atTop := tendsto_natCast_atTop_atTop
  lam_weyl := by
    have e : (1 : ℝ) / (((2 : ℕ) : ℝ) - 1) = 1 := by norm_num
    rw [e]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  norm := xs
  norm_gt_one := fun k => by linarith [xs_ge_seven k]
  norm_tendsto_atTop := xs_tendsto
  norm_finite_below := finite_le
  norm_prime_geodesic := prime_geodesic
  specZeta := zetaB b
  specZeta_agree := fun w hw => by simp [zetaB, hw]
  specZeta_differentiableAt_zero := (zetaB_hasDerivAt b).differentiableAt
  selberg := S
  selberg_agree := hS1
  selberg_differentiableAt_one := hS2

end OMA.D299684

open OMA.D299684 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_299684.main) := by
  intro H
  obtain ⟨S, hS1, hS2⟩ := exists_selberg
  obtain ⟨C, -, hC⟩ := H 2 le_rfl
  have h0 := hC (mkData 0 S hS1 hS2) rfl
  have h1 := hC (mkData 1 S hS1 hS2) rfl
  have d0 : OMA.S_mo_299684.detPrime (mkData 0 S hS1 hS2) = Complex.exp (-0) := by
    simp only [OMA.S_mo_299684.detPrime, mkData, (zetaB_hasDerivAt 0).deriv]
  have d1 : OMA.S_mo_299684.detPrime (mkData 1 S hS1 hS2) = Complex.exp (-1) := by
    simp only [OMA.S_mo_299684.detPrime, mkData, (zetaB_hasDerivAt 1).deriv]
  have h0' : Complex.exp (-0) = C * deriv S 1 := by rw [← d0]; exact h0
  have h1' : Complex.exp (-1) = C * deriv S 1 := by rw [← d1]; exact h1
  have heq : Complex.exp (-0) = Complex.exp (-1) := by rw [h0', h1']
  have hn := congrArg (fun x : ℂ => ‖x‖) heq
  simp only [Complex.norm_exp, neg_zero, Complex.zero_re, Real.exp_zero, Complex.neg_re,
    Complex.one_re] at hn
  have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith
