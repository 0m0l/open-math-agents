import OMAReductions.R_mo_234062_R2

/-! Step mo-234062.R2.H1 (wDB, scratch draft 8 Dec 2026; not filed): base cases N ≤ 30. -/



open Finset Real

namespace WDB234A

noncomputable def coef (N k : ℕ) (ρ : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (N - k), ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * ρ ^ (N - 1 - k - q)

lemma coef_pos {N k : ℕ} (hk : k < N) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < coef N k ρ := by
  unfold coef
  apply Finset.sum_pos'
  · intro q _; positivity
  · refine ⟨N - 1 - k, ?_, ?_⟩
    · simp only [Finset.mem_range]; omega
    · have h1 : N - 1 - k - (N - 1 - k) = 0 := by omega
      have h2 : k + (N - 1 - k) = N - 1 := by omega
      rw [h1, h2, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]
      exact_mod_cast Nat.choose_pos (by omega)

/-- The statement's `moment` (copied from statements/mo-234062.lean). -/
def moment {R : Type*} [CommSemiring R] {N : ℕ} (a r : Fin N → R) (k : ℕ) : R :=
  ∑ j : Fin N, ∑ q ∈ Finset.range (N - k),
    ((N - 1).choose q : R) * ((N - 1).choose (k + q) : R) * r j ^ (N - 1 - k - q) * a j ^ k

lemma moment_eq {N : ℕ} (a : Fin N → ℂ) (k : ℕ) :
    moment a (fun j => (Complex.normSq (a j) : ℂ)) k =
      ∑ j : Fin N, (coef N k (Complex.normSq (a j)) : ℂ) * a j ^ k := by
  unfold moment coef
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  push_cast; ring

/-- `|p - q|` on naturals. -/
def dd (p q : ℕ) : ℕ := (p - q) + (q - p)

lemma dd_self (p : ℕ) : dd p p = 0 := by simp [dd]

lemma dd_lt {N p q : ℕ} (hp : p < N) (hq : q < N) : dd p q < N := by unfold dd; omega

lemma dd_pos {p q : ℕ} (h : p ≠ q) : 1 ≤ dd p q := by unfold dd; omega

/-- The Fejér test quantity. -/
noncomputable def S (N : ℕ) (ss ρ : ℝ) (w : ℂ) : ℝ :=
  ∑ p ∈ range N, ∑ q ∈ range N,
    coef N (dd p q) ρ * (w ^ dd p q).re / (coef N (dd p q) ss * ss ^ dd p q)

lemma S_self {N : ℕ} {ss : ℝ} (hss : 0 < ss) : S N ss ss (ss : ℂ) = (N : ℝ) ^ 2 := by
  unfold S
  have h : ∀ p ∈ range N, ∀ q ∈ range N,
      coef N (dd p q) ss * (((ss : ℂ)) ^ dd p q).re / (coef N (dd p q) ss * ss ^ dd p q) = 1 := by
    intro p hp q hq
    rw [Finset.mem_range] at hp hq
    have hc := coef_pos (dd_lt hp hq) hss.le
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have : 0 < ss ^ dd p q := pow_pos hss _
    field_simp
  rw [Finset.sum_congr rfl (fun p hp => Finset.sum_congr rfl (h p hp))]
  simp [sq]

/-- The hypothesis makes the Fejér test sum explicit. -/
lemma sum_S {N : ℕ} (a : Fin N → ℂ) (j0 : Fin N) (ss : ℝ)
    (hyp : ∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) :
    ∑ j, S N ss (Complex.normSq (a j)) (a j * (starRingEnd ℂ) (a j0)) =
      (N : ℝ) * ∑ j, coef N 0 (Complex.normSq (a j)) / coef N 0 ss := by
  unfold S
  rw [Finset.sum_comm]
  have hinner : ∀ p ∈ range N, ∑ j, ∑ q ∈ range N,
      coef N (dd p q) (Complex.normSq (a j)) * ((a j * (starRingEnd ℂ) (a j0)) ^ dd p q).re /
        (coef N (dd p q) ss * ss ^ dd p q) =
      ∑ j, coef N 0 (Complex.normSq (a j)) / coef N 0 ss := by
    intro p hp
    rw [Finset.mem_range] at hp
    rw [Finset.sum_comm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp)]
    have hrest : ∑ q ∈ (range N).erase p, ∑ j,
        coef N (dd p q) (Complex.normSq (a j)) * ((a j * (starRingEnd ℂ) (a j0)) ^ dd p q).re /
          (coef N (dd p q) ss * ss ^ dd p q) = 0 := by
      refine Finset.sum_eq_zero (fun q hq => ?_)
      rw [Finset.mem_erase, Finset.mem_range] at hq
      set d := dd p q with hd
      have hd1 : 1 ≤ d := dd_pos (Ne.symm hq.1)
      have hdN : d < N := dd_lt hp hq.2
      rw [← Finset.sum_div]
      have hz : ∑ j, coef N d (Complex.normSq (a j)) * ((a j * (starRingEnd ℂ) (a j0)) ^ d).re = 0 := by
        have hm := hyp d hd1 hdN
        rw [moment_eq] at hm
        have : (∑ j, coef N d (Complex.normSq (a j)) * ((a j * (starRingEnd ℂ) (a j0)) ^ d).re) =
            ((starRingEnd ℂ) (a j0) ^ d * ∑ j, (coef N d (Complex.normSq (a j)) : ℂ) * a j ^ d).re := by
          rw [Finset.mul_sum, Complex.re_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [mul_pow]
          rw [show (starRingEnd ℂ) (a j0) ^ d * ((coef N d (Complex.normSq (a j)) : ℂ) * a j ^ d) =
              (coef N d (Complex.normSq (a j)) : ℂ) * (a j ^ d * (starRingEnd ℂ) (a j0) ^ d) by ring]
          rw [Complex.re_ofReal_mul]
        rw [this, hm, mul_zero, Complex.zero_re]
      rw [hz, zero_div]
    rw [hrest, add_zero]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [dd_self]
  rw [Finset.sum_congr rfl hinner]
  simp

def elementary {R : Type*} [CommSemiring R] {N : ℕ} (a : Fin N → R) (k : ℕ) : R :=
  ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∏ j ∈ s, a j

/-- With constant squared modulus the `k`-th moment is the weight times the `k`-th power sum. -/
lemma moment_const {N : ℕ} (a : Fin N → ℂ) (ρ : ℝ) (k : ℕ) :
    moment a (fun _ => (ρ : ℂ)) k = (coef N k ρ : ℂ) * ∑ j, a j ^ k := by
  unfold moment coef
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  push_cast
  ring

lemma eval_esymm {N : ℕ} (a : Fin N → ℂ) (k : ℕ) :
    MvPolynomial.eval a (MvPolynomial.esymm (Fin N) ℂ k) = elementary a k := by
  unfold elementary
  rw [MvPolynomial.esymm, map_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [map_prod]
  simp [MvPolynomial.eval_X]

lemma eval_psum {N : ℕ} (a : Fin N → ℂ) (n : ℕ) :
    MvPolynomial.eval a (MvPolynomial.psum (Fin N) ℂ n) = ∑ j, a j ^ n := by
  simp [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.eval_X]

/-- Newton: vanishing power sums `1..m` force vanishing elementary symmetric functions `1..m`. -/
lemma elementary_eq_zero_of_psum {N : ℕ} (a : Fin N → ℂ) (m : ℕ)
    (hp : ∀ n, 1 ≤ n → n ≤ m → ∑ j, a j ^ n = 0) :
    ∀ k, 1 ≤ k → k ≤ m → elementary a k = 0 := by
  intro k hk1 hkm
  have h := congrArg (MvPolynomial.eval a) (MvPolynomial.mul_esymm_eq_sum (Fin N) ℂ k)
  simp only [map_mul, map_pow, map_neg, map_one, map_sum, map_natCast] at h
  rw [eval_esymm] at h
  have hz : ∑ x ∈ antidiagonal k with x.1 < k,
      (-1 : ℂ) ^ x.1 * MvPolynomial.eval a (MvPolynomial.esymm (Fin N) ℂ x.1) *
        MvPolynomial.eval a (MvPolynomial.psum (Fin N) ℂ x.2) = 0 := by
    refine Finset.sum_eq_zero (fun x hx => ?_)
    rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [eval_psum, hp x.2 (by omega) (by omega), mul_zero]
  rw [hz, mul_zero] at h
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  exact (mul_eq_zero.mp h).resolve_left hk

/-- STEP S2: if all `|a_j|²` are equal, the hypothesis of mo-234062 gives its conclusion. -/
theorem equal_moduli_case {N : ℕ} (a : Fin N → ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hmod : ∀ j, Complex.normSq (a j) = ρ)
    (hyp : ∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) :
    ∀ k : ℕ, 1 ≤ k → k < N → elementary a k = 0 := by
  have hr : (fun j => (Complex.normSq (a j) : ℂ)) = fun _ => (ρ : ℂ) := by
    funext j; rw [hmod j]
  have hp : ∀ n, 1 ≤ n → n ≤ N - 1 → ∑ j, a j ^ n = 0 := by
    intro n hn1 hn2
    have h := hyp n hn1 (by omega)
    rw [hr, moment_const] at h
    have hc : (coef N n ρ : ℂ) ≠ 0 := by
      exact_mod_cast (coef_pos (by omega) hρ).ne'
    exact (mul_eq_zero.mp h).resolve_left hc
  intro k hk1 hkN
  exact elementary_eq_zero_of_psum a (N - 1) hp k hk1 (by omega)

/-- `Σ_{p,q<N} cos(|p-q| θ) = |Σ_p e^{ipθ}|² ≥ 0`. -/
lemma fejer_sq (N : ℕ) (θ : ℝ) :
    0 ≤ ∑ p ∈ range N, ∑ q ∈ range N, Real.cos ((dd p q : ℝ) * θ) := by
  have h : ∀ p q : ℕ, Real.cos ((dd p q : ℝ) * θ) =
      Real.cos ((p : ℝ) * θ) * Real.cos ((q : ℝ) * θ) + Real.sin ((p : ℝ) * θ) * Real.sin ((q : ℝ) * θ) := by
    intro p q
    rw [← Real.cos_sub]
    rcases le_total q p with hqp | hpq
    · have : (dd p q : ℝ) = (p : ℝ) - q := by
        unfold dd; rw [Nat.sub_eq_zero_of_le hqp, add_zero, Nat.cast_sub hqp]
      rw [this]; ring_nf
    · have : (dd p q : ℝ) = (q : ℝ) - p := by
        unfold dd; rw [Nat.sub_eq_zero_of_le hpq, zero_add, Nat.cast_sub hpq]
      rw [this, ← Real.cos_neg]; ring_nf
  simp_rw [h, Finset.sum_add_distrib, ← Finset.sum_mul_sum]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

end WDB234A

namespace WDB234X

open Finset WDB234A

lemma coef_palin {N k : ℕ} (hk : k < N) {ss : ℝ} (hss : 0 < ss) :
    coef N k ss = ss ^ (N - 1 - k) * coef N k (1 / ss) := by
  unfold coef
  rw [Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  rw [Finset.mem_range] at hq
  have h1 : N - 1 - k - (N - k - 1 - q) = q := by omega
  have h2 : k + (N - k - 1 - q) = N - 1 - q := by omega
  rw [h1, h2]
  have hc1 : (N - 1).choose (N - k - 1 - q) = (N - 1).choose (k + q) := by
    rw [show N - k - 1 - q = (N - 1) - (k + q) by omega]; exact Nat.choose_symm (by omega)
  have hc2 : (N - 1).choose (N - 1 - q) = (N - 1).choose q := Nat.choose_symm (by omega)
  rw [hc1, hc2]
  have hpow : ss ^ (N - 1 - k) * (1 / ss) ^ (N - 1 - k - q) = ss ^ q := by
    have hsplit : ss ^ (N - 1 - k) = ss ^ q * ss ^ (N - 1 - k - q) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit, one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hss.ne'), mul_one]
  rw [← hpow]
  ring

end WDB234X

namespace WDB234Y

open Finset WDB234A

/-- Diagonal-1 Fejér quantity `Wd = S − N·Q_0(ρ)/Q_0(ss) + N`. -/
noncomputable def Wd (N : ℕ) (ss ρ : ℝ) (w : ℂ) : ℝ :=
  S N ss ρ w - (N : ℝ) * (coef N 0 ρ / coef N 0 ss) + N

end WDB234Y

namespace WDB234Y

open Finset WDB234A

/-- Double sum over `|p − q|` = diagonal + twice the off-diagonal counts `N − k`. -/
lemma sum_dd (g : ℕ → ℝ) (N : ℕ) :
    ∑ p ∈ range N, ∑ q ∈ range N, g (dd p q) =
      (N : ℝ) * g 0 + 2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * g k := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hrow : ∑ q ∈ range (n + 1), g (dd n q) = g 0 + ∑ k ∈ Ico 1 (n + 1), g k := by
      rw [sum_range_succ]
      have h1 : dd n n = 0 := by simp [dd]
      rw [h1, add_comm]
      congr 1
      rw [← sum_range_reflect]
      rw [sum_Ico_eq_sum_range]
      refine sum_congr (by simp) (fun q hq => ?_)
      rw [mem_range] at hq
      congr 1; simp only [dd]; omega
    have hcol : ∀ p ∈ range n, g (dd p n) = g (n - p) := by
      intro p hp; rw [mem_range] at hp; congr 1; simp only [dd]; omega
    have hsplit : ∑ p ∈ range (n + 1), ∑ q ∈ range (n + 1), g (dd p q) =
        ∑ p ∈ range n, ∑ q ∈ range n, g (dd p q) + ∑ p ∈ range n, g (dd p n) +
          ∑ q ∈ range (n + 1), g (dd n q) := by
      rw [sum_range_succ]
      congr 1
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun p _ => ?_)
      rw [sum_range_succ]
    have hcolsum : ∑ p ∈ range n, g (dd p n) = ∑ k ∈ Ico 1 (n + 1), g k := by
      rw [sum_congr rfl hcol, ← sum_range_reflect, sum_Ico_eq_sum_range]
      refine sum_congr (by simp) (fun q hq => ?_)
      rw [mem_range] at hq
      congr 1; omega
    rw [hsplit, ih, hcolsum, hrow]
    have hIco : ∑ k ∈ Ico 1 (n + 1), ((↑(n + 1) : ℝ) - k) * g k =
        ∑ k ∈ Ico 1 (n + 1), (((n : ℝ) - k) * g k + g k) := by
      refine sum_congr rfl (fun k _ => ?_); push_cast; ring
    rw [hIco, sum_add_distrib]
    have htop : ∑ k ∈ Ico 1 (n + 1), ((n : ℝ) - k) * g k = ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * g k := by
      by_cases hn : n = 0
      · subst hn; simp
      · rw [sum_Ico_succ_top (by omega : 1 ≤ n)]; simp
    rw [htop]
    push_cast
    ring

/-- **Single-sum form**: `Wd N ss ρ w = N + 2 Σ_{k=1}^{N−1} (N−k)·Q_k(ρ) Re(w^k) / (Q_k(ss) ss^k)`. With `|w|² = ρ·ss` and
`w = |w| e^{iθ}` the summand is `(N−k) λ_k cos(kθ)`, `λ_k = (ρ/ss)^{k/2} Q_k(ρ)/Q_k(ss)`: this is the inequality (W). -/
lemma Wd_eq (N : ℕ) (ss ρ : ℝ) (w : ℂ) :
    Wd N ss ρ w = N + 2 * ∑ k ∈ Ico 1 N,
      ((N : ℝ) - k) * (coef N k ρ * (w ^ k).re / (coef N k ss * ss ^ k)) := by
  have h := sum_dd (fun d => coef N d ρ * (w ^ d).re / (coef N d ss * ss ^ d)) N
  beta_reduce at h
  unfold Wd S
  rw [h]
  simp only [pow_zero, Complex.one_re, mul_one]
  ring

/-- Polar form of the real part of a power. -/
lemma re_pow_polar (w : ℂ) (k : ℕ) : (w ^ k).re = ‖w‖ ^ k * Real.cos (k * Complex.arg w) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
  rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow]
  rw [show (k : ℂ) * (↑(Complex.arg w) * Complex.I) = ↑((k : ℝ) * Complex.arg w) * Complex.I by push_cast; ring]
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- **Pin identity** (every point can be a pin): if `a_i ≠ 0`, the diag-1 Fejér quantities seen from `i` sum to zero over `j ≠ i`. -/
lemma pin_zero {N : ℕ} (hN : 2 ≤ N) (a : Fin N → ℂ) (i : Fin N)
    (hyp : ∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0)
    (hpos : 0 < Complex.normSq (a i)) :
    ∑ j ∈ univ.erase i, Wd N (Complex.normSq (a i)) (Complex.normSq (a j)) (a j * (starRingEnd ℂ) (a i)) = 0 := by
  classical
  set ss := Complex.normSq (a i) with hss
  have hsum := sum_S a i ss hyp
  have hc0 : 0 < coef N 0 ss := coef_pos (by omega) hpos.le
  set F : Fin N → ℝ := fun j => Wd N ss (Complex.normSq (a j)) (a j * (starRingEnd ℂ) (a i)) with hF
  have hWsum : ∑ j, F j = (N : ℝ) ^ 2 := by
    simp only [hF, Wd]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hself : F i = (N : ℝ) ^ 2 := by
    simp only [hF, Wd]
    rw [Complex.mul_conj, S_self hpos, div_self hc0.ne']
    ring
  have h := Finset.add_sum_erase univ F (Finset.mem_univ i)
  rw [hWsum, hself] at h
  linarith

/-- Fejér positivity in single-sum form: `0 ≤ N + 2 Σ_{k=1}^{N−1} (N−k) cos(kθ)` (= |Σ_{p<N} e^{ipθ}|²). -/
lemma fejer_cos_nonneg (N : ℕ) (θ : ℝ) :
    0 ≤ (N : ℝ) + 2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * Real.cos (k * θ) := by
  have h := sum_dd (fun d => Real.cos ((d : ℝ) * θ)) N
  beta_reduce at h
  have h0 := fejer_sq N θ
  rw [h] at h0
  simpa using h0

end WDB234Y

namespace WDB234LR

open Finset Real WDB234A WDB234Y

/-- `φ_k(s) = √s^k · Q_k(s)` (`Q_k = coef N k`, palindromic form). -/
noncomputable def phi (N k : ℕ) (s : ℝ) : ℝ := Real.sqrt s ^ k * coef N k s

lemma phi_pos {N k : ℕ} (hk : k < N) {s : ℝ} (hs : 0 < s) : 0 < phi N k s := by
  unfold phi
  have h1 := coef_pos hk hs.le
  have h2 : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  positivity

/-- Weighted pin sum: for every weight vector `c`, `Σ_i c_i R_i = 0`. -/
lemma wpin_zero {N : ℕ} (hN : 2 ≤ N) (a : Fin N → ℂ)
    (hyp : ∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0)
    (hpos : ∀ i, 0 < Complex.normSq (a i)) (c : Fin N → ℝ) :
    ∑ i, c i * ∑ j ∈ univ.erase i,
      Wd N (Complex.normSq (a i)) (Complex.normSq (a j)) (a j * (starRingEnd ℂ) (a i)) = 0 :=
  Finset.sum_eq_zero (fun i _ => by rw [pin_zero hN a i hyp (hpos i), mul_zero])

lemma sum_erase_eq {N : ℕ} (G : Fin N → Fin N → ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, G i j = ∑ i, ∑ j, G i j - ∑ i, G i i := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]

/-- Symmetrisation of an off-diagonal double sum. -/
lemma pair_symm {N : ℕ} (F : Fin N → Fin N → ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, F i j = ∑ i, ∑ j ∈ univ.erase i, (F i j + F j i) / 2 := by
  have h1 := sum_erase_eq F
  have h2 := sum_erase_eq (fun i j => (F i j + F j i) / 2)
  rw [h1, h2]
  have hc : ∑ i, ∑ j, F j i = ∑ i, ∑ j, F i j := Finset.sum_comm
  have e : ∑ i, ∑ j, (F i j + F j i) / 2 = (∑ i, ∑ j, F i j + ∑ i, ∑ j, F j i) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib, Finset.sum_div]
  have d : ∑ i, (F i i + F i i) / 2 = ∑ i, F i i := Finset.sum_congr rfl (fun i _ => by ring)
  rw [e, hc, d]
  ring

/-- `Wd` in `φ`-ratio form: `Wd = N + 2 Σ_k (N−k) (φ_k(ρ)/φ_k(ss)) cos(k arg w)` when `|w|² = ss ρ`. -/
lemma Wd_phi (N : ℕ) {ss ρ : ℝ} (hss : 0 < ss) (hρ : 0 < ρ) (w : ℂ) (hw : Complex.normSq w = ss * ρ) :
    Wd N ss ρ w = N + 2 * ∑ k ∈ Ico 1 N,
      ((N : ℝ) - k) * (phi N k ρ / phi N k ss * Real.cos (k * Complex.arg w)) := by
  rw [Wd_eq]
  refine congrArg (fun z => (N : ℝ) + 2 * z) (Finset.sum_congr rfl (fun k hk => ?_))
  have hkN : k < N := (Finset.mem_Ico.mp hk).2
  have hc := coef_pos hkN hss.le
  have hs0 : 0 < Real.sqrt ss := Real.sqrt_pos.mpr hss
  have hnorm : ‖w‖ = Real.sqrt ss * Real.sqrt ρ := by
    rw [← Real.sqrt_mul hss.le, ← hw, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hsq : ss ^ k = Real.sqrt ss ^ k * Real.sqrt ss ^ k := by
    rw [← mul_pow, Real.mul_self_sqrt hss.le]
  rw [re_pow_polar, hnorm, hsq, mul_pow]
  unfold phi
  have h1 : Real.sqrt ss ^ k ≠ 0 := pow_ne_zero _ hs0.ne'
  have h2 : coef N k ss ≠ 0 := hc.ne'
  field_simp

lemma cos_arg_conj (w : ℂ) (k : ℕ) :
    Real.cos (k * Complex.arg ((starRingEnd ℂ) w)) = Real.cos (k * Complex.arg w) := by
  rw [Complex.arg_conj]
  split_ifs with h
  · rw [h]
  · rw [mul_neg, Real.cos_neg]

/-- `h_k(i,j) = log φ_k(s_j) − log φ_k(s_i)`. -/
noncomputable def hk {N : ℕ} (a : Fin N → ℂ) (k : ℕ) (i j : Fin N) : ℝ :=
  Real.log (phi N k (Complex.normSq (a j))) - Real.log (phi N k (Complex.normSq (a i)))

/-- `Wd(s, ρ, 0) = N` (a zero point: `φ_k(0) = 0` for `k ≥ 1`, here `Re(0^k) = 0`). -/
lemma Wd_zero_w (N : ℕ) (ss ρ : ℝ) : Wd N ss ρ 0 = N := by
  rw [Wd_eq]
  have h : ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (coef N k ρ * ((0 : ℂ) ^ k).re / (coef N k ss * ss ^ k)) = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
    rw [zero_pow hk0, Complex.zero_re, mul_zero, zero_div, mul_zero]
  rw [h, mul_zero, add_zero]

/-- Equal moduli: `Wd(s, s, w) = D(arg w) ≥ 0` (Fejér square) when `|w|² = s²`. -/
lemma Wd_equal_nonneg (N : ℕ) {s : ℝ} (hs : 0 < s) (w : ℂ) (hw : Complex.normSq w = s * s) :
    0 ≤ Wd N s s w := by
  rw [Wd_phi N hs hs w hw]
  have : ∀ k ∈ Ico 1 N, ((N : ℝ) - k) * (phi N k s / phi N k s * Real.cos (k * Complex.arg w)) =
      ((N : ℝ) - k) * Real.cos (k * Complex.arg w) := by
    intro k hk
    have hkN : k < N := (Finset.mem_Ico.mp hk).2
    rw [div_self (phi_pos hkN hs).ne', one_mul]
  rw [Finset.sum_congr rfl this]
  exact fejer_cos_nonneg N _

/-- **REDUCTION TO THE PER-PAIR LEMMA** (dossier R8.10/R8.11): if for some exponent `lam` the pair inequality
`s^lam·Wd(s, s', w) + s'^lam·Wd(s', s, w̄) > 0` holds whenever `0 < s < s'` and `|w|² = s s'`, then every solution of the
hypothesis with all `a_j ≠ 0` has equal moduli (then `WDB234A.equal_moduli_case` gives the conclusion). -/
theorem equal_moduli_of_PP {N : ℕ} (hN : 2 ≤ N) (lam : ℝ)
    (hPP : ∀ (s s' : ℝ) (w : ℂ), 0 < s → s < s' → Complex.normSq w = s * s' →
      0 < s ^ lam * Wd N s s' w + s' ^ lam * Wd N s' s ((starRingEnd ℂ) w))
    (a : Fin N → ℂ)
    (hyp : ∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0)
    (hpos : ∀ i, 0 < Complex.normSq (a i)) :
    ∀ i j, Complex.normSq (a i) = Complex.normSq (a j) := by
  classical
  set c : Fin N → ℝ := fun i => Complex.normSq (a i) ^ lam with hc
  set G : Fin N → Fin N → ℝ := fun i j =>
    c i * Wd N (Complex.normSq (a i)) (Complex.normSq (a j)) (a j * (starRingEnd ℂ) (a i)) +
    c j * Wd N (Complex.normSq (a j)) (Complex.normSq (a i)) (a i * (starRingEnd ℂ) (a j)) with hG
  have hconj : ∀ i j, (starRingEnd ℂ) (a j * (starRingEnd ℂ) (a i)) = a i * (starRingEnd ℂ) (a j) := by
    intro i j; rw [map_mul, Complex.conj_conj, mul_comm]
  have hnorm : ∀ i j, Complex.normSq (a j * (starRingEnd ℂ) (a i)) =
      Complex.normSq (a i) * Complex.normSq (a j) := by
    intro i j; rw [Complex.normSq_mul, Complex.normSq_conj, mul_comm]
  have hGpos : ∀ i j, Complex.normSq (a i) ≠ Complex.normSq (a j) → 0 < G i j := by
    intro i j hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := hPP _ _ (a j * (starRingEnd ℂ) (a i)) (hpos i) h (hnorm i j)
      rw [hconj i j] at h1
      exact h1
    · have h1 := hPP _ _ (a i * (starRingEnd ℂ) (a j)) (hpos j) h (hnorm j i)
      rw [hconj j i] at h1
      simp only [hG, hc]
      linarith
  have hGnn : ∀ i j, 0 ≤ G i j := by
    intro i j
    by_cases hne : Complex.normSq (a i) = Complex.normSq (a j)
    · have h1 := Wd_equal_nonneg N (hpos i) (a j * (starRingEnd ℂ) (a i)) (by rw [hnorm, hne])
      have h2 := Wd_equal_nonneg N (hpos j) (a i * (starRingEnd ℂ) (a j)) (by rw [hnorm, hne])
      simp only [hG, hc]
      rw [hne] at h1 ⊢
      have hc0 : 0 ≤ Complex.normSq (a j) ^ lam := Real.rpow_nonneg (hpos j).le _
      nlinarith [mul_nonneg hc0 h1, mul_nonneg hc0 h2]
    · exact (hGpos i j hne).le
  have h0 := wpin_zero hN a hyp hpos c
  simp only [Finset.mul_sum] at h0
  rw [pair_symm] at h0
  have hsum0 : ∑ i, ∑ j ∈ univ.erase i, G i j / 2 = 0 := h0
  have hnn : ∀ i ∈ (univ : Finset (Fin N)), 0 ≤ ∑ j ∈ univ.erase i, G i j / 2 :=
    fun i _ => Finset.sum_nonneg (fun j _ => by have := hGnn i j; linarith)
  intro i j
  by_contra hne
  have hij : i ≠ j := by rintro rfl; exact hne rfl
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (Finset.mem_univ i)
  have hij0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by have := hGnn i j; linarith)).mp hi j
    (Finset.mem_erase.mpr ⟨fun h => hij h.symm, Finset.mem_univ j⟩)
  have := hGpos i j hne
  linarith

/-- **mo-234062 FROM THE PER-PAIR LEMMA** (all points nonzero): `PP(N, lam)` ⇒ the conclusion. -/
theorem main_of_PP_pos {N : ℕ} (hN : 2 ≤ N) (lam : ℝ)
    (hPP : ∀ (s s' : ℝ) (w : ℂ), 0 < s → s < s' → Complex.normSq w = s * s' →
      0 < s ^ lam * Wd N s s' w + s' ^ lam * Wd N s' s ((starRingEnd ℂ) w))
    (a : Fin N → ℂ)
    (hyp : ∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0)
    (hpos : ∀ i, 0 < Complex.normSq (a i)) :
    ∀ k : ℕ, 1 ≤ k → k < N → elementary a k = 0 := by
  obtain ⟨i0⟩ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have heq := equal_moduli_of_PP hN lam hPP a hyp hpos
  exact equal_moduli_case a (Complex.normSq (a i0)) (Complex.normSq_nonneg _) (fun j => heq j i0) hyp

end WDB234LR

namespace WDB234LR

open Finset Real WDB234A WDB234Y

/-- Symmetrisation of an off-diagonal double sum over a subset `S`. -/
lemma pair_symm_on {N : ℕ} (S : Finset (Fin N)) (F : Fin N → Fin N → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, F i j = ∑ i ∈ S, ∑ j ∈ S.erase i, (F i j + F j i) / 2 := by
  have e1 : ∀ G : Fin N → Fin N → ℝ,
      ∑ i ∈ S, ∑ j ∈ S.erase i, G i j = ∑ i ∈ S, ∑ j ∈ S, G i j - ∑ i ∈ S, G i i := by
    intro G
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.sum_erase_eq_sub hi]
  have h1 := e1 F
  have h2 := e1 (fun i j => (F i j + F j i) / 2)
  rw [h1, h2]
  have hc : ∑ i ∈ S, ∑ j ∈ S, F j i = ∑ i ∈ S, ∑ j ∈ S, F i j := Finset.sum_comm
  have e : ∑ i ∈ S, ∑ j ∈ S, (F i j + F j i) / 2 =
      (∑ i ∈ S, ∑ j ∈ S, F i j + ∑ i ∈ S, ∑ j ∈ S, F j i) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib, Finset.sum_div]
  have d : ∑ i ∈ S, (F i i + F i i) / 2 = ∑ i ∈ S, F i i := Finset.sum_congr rfl (fun i _ => by ring)
  rw [e, hc, d]
  ring

/-- **mo-234062 FROM THE PER-PAIR LEMMA** (general configurations, zero points included). -/
theorem main_of_PP {N : ℕ} (hN : 2 ≤ N) (lam : ℝ)
    (hPP : ∀ (s s' : ℝ) (w : ℂ), 0 < s → s < s' → Complex.normSq w = s * s' →
      0 < s ^ lam * Wd N s s' w + s' ^ lam * Wd N s' s ((starRingEnd ℂ) w))
    (a : Fin N → ℂ)
    (hyp : ∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) :
    ∀ k : ℕ, 1 ≤ k → k < N → elementary a k = 0 := by
  classical
  by_cases hall : ∀ i, 0 < Complex.normSq (a i)
  · exact main_of_PP_pos hN lam hPP a hyp hall
  by_cases hnone : ∀ i, Complex.normSq (a i) = 0
  · exact equal_moduli_case a 0 le_rfl hnone hyp
  exfalso
  obtain ⟨i0, hi0⟩ := not_forall.mp hnone
  have hi0' : 0 < Complex.normSq (a i0) := lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm hi0)
  obtain ⟨j0, hj0⟩ := not_forall.mp hall
  set P := (univ : Finset (Fin N)).filter (fun i => 0 < Complex.normSq (a i)) with hP
  set Z := (univ : Finset (Fin N)).filter (fun i => ¬ 0 < Complex.normSq (a i)) with hZ
  have hj0Z : j0 ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩
  have hi0P : i0 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0'⟩
  have hzero : ∀ j ∈ Z, a j = 0 := by
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    exact Complex.normSq_eq_zero.mp (le_antisymm (not_lt.mp h) (Complex.normSq_nonneg _))
  set c : Fin N → ℝ := fun i => Complex.normSq (a i) ^ lam with hc
  -- each pin at a nonzero point splits into nonzero partners and zero partners (each zero partner contributes N)
  have hsplit : ∀ i ∈ P, ∑ j ∈ univ.erase i,
      Wd N (Complex.normSq (a i)) (Complex.normSq (a j)) (a j * (starRingEnd ℂ) (a i)) =
      ∑ j ∈ P.erase i, Wd N (Complex.normSq (a i)) (Complex.normSq (a j)) (a j * (starRingEnd ℂ) (a i)) +
        Z.card * (N : ℝ) := by
    intro i hi
    have hiZ : i ∉ Z := fun h => (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp hi).2
    have hU : univ.erase i = P.erase i ∪ Z := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, hP, hZ, Finset.mem_filter, true_and]
      constructor
      · intro hji; by_cases hj : 0 < Complex.normSq (a j)
        · exact Or.inl ⟨hji, hj⟩
        · exact Or.inr hj
      · rintro (⟨hji, _⟩ | hj)
        · exact hji
        · rintro rfl; exact hj (Finset.mem_filter.mp hi).2
    have hdisj : Disjoint (P.erase i) Z := by
      rw [Finset.disjoint_left]
      intro j hj hjZ
      exact (Finset.mem_filter.mp hjZ).2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
    rw [hU, Finset.sum_union hdisj]
    congr 1
    rw [Finset.sum_congr rfl (fun j hj => by rw [hzero j hj, zero_mul, Wd_zero_w])]
    simp
  have hpin : ∀ i ∈ P, ∑ j ∈ P.erase i,
      Wd N (Complex.normSq (a i)) (Complex.normSq (a j)) (a j * (starRingEnd ℂ) (a i)) = -(Z.card * (N : ℝ)) := by
    intro i hi
    have h := pin_zero hN a i hyp (Finset.mem_filter.mp hi).2
    rw [hsplit i hi] at h
    linarith
  -- weighted sum over the nonzero points
  have hsum : ∑ i ∈ P, ∑ j ∈ P.erase i,
      c i * Wd N (Complex.normSq (a i)) (Complex.normSq (a j)) (a j * (starRingEnd ℂ) (a i)) =
      -(Z.card * (N : ℝ)) * ∑ i ∈ P, c i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [← Finset.mul_sum, hpin i hi]; ring
  have hneg : ∑ i ∈ P, ∑ j ∈ P.erase i,
      c i * Wd N (Complex.normSq (a i)) (Complex.normSq (a j)) (a j * (starRingEnd ℂ) (a i)) < 0 := by
    rw [hsum]
    have hZc : (0 : ℝ) < Z.card := by exact_mod_cast Finset.card_pos.mpr ⟨j0, hj0Z⟩
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hcP : 0 < ∑ i ∈ P, c i :=
      Finset.sum_pos (fun i hi => Real.rpow_pos_of_pos (Finset.mem_filter.mp hi).2 _) ⟨i0, hi0P⟩
    nlinarith [mul_pos hZc hN0]
  -- but the same sum is a sum of nonnegative pair terms
  have hnn : 0 ≤ ∑ i ∈ P, ∑ j ∈ P.erase i,
      c i * Wd N (Complex.normSq (a i)) (Complex.normSq (a j)) (a j * (starRingEnd ℂ) (a i)) := by
    rw [pair_symm_on]
    refine Finset.sum_nonneg (fun i hi => Finset.sum_nonneg (fun j hj => ?_))
    have hpi := (Finset.mem_filter.mp hi).2
    have hpj := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
    have hnorm : ∀ i j, Complex.normSq (a j * (starRingEnd ℂ) (a i)) =
        Complex.normSq (a i) * Complex.normSq (a j) := by
      intro i j; rw [Complex.normSq_mul, Complex.normSq_conj, mul_comm]
    have hconj : ∀ i j, (starRingEnd ℂ) (a j * (starRingEnd ℂ) (a i)) = a i * (starRingEnd ℂ) (a j) := by
      intro i j; rw [map_mul, Complex.conj_conj, mul_comm]
    rcases lt_trichotomy (Complex.normSq (a i)) (Complex.normSq (a j)) with h | h | h
    · have h1 := hPP _ _ (a j * (starRingEnd ℂ) (a i)) hpi h (hnorm i j)
      rw [hconj i j] at h1
      simp only [hc]; linarith
    · have h1 := Wd_equal_nonneg N hpi (a j * (starRingEnd ℂ) (a i)) (by rw [hnorm, h])
      have h2 := Wd_equal_nonneg N hpj (a i * (starRingEnd ℂ) (a j)) (by rw [hnorm, h])
      simp only [hc]
      rw [h] at h1 ⊢
      have hc0 : 0 ≤ Complex.normSq (a j) ^ lam := Real.rpow_nonneg hpj.le _
      nlinarith [mul_nonneg hc0 h1, mul_nonneg hc0 h2]
    · have h1 := hPP _ _ (a i * (starRingEnd ℂ) (a j)) hpj h (hnorm j i)
      rw [hconj j i] at h1
      simp only [hc]; linarith
  linarith

end WDB234LR

namespace WDB234LR

open Finset Real WDB234A WDB234Y

lemma coef_le_coef {N k : ℕ} {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s') : coef N k s ≤ coef N k s' := by
  unfold coef
  refine Finset.sum_le_sum (fun q _ => ?_)
  have h1 : s ^ (N - 1 - k - q) ≤ s' ^ (N - 1 - k - q) := pow_le_pow_left₀ hs hss _
  have h0 : (0:ℝ) ≤ ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left h1 h0

lemma coef_le_ratio {N k : ℕ} {s s' : ℝ} (hs : 0 < s) (hss : s ≤ s') :
    coef N k s' ≤ (s' / s) ^ (N - 1 - k) * coef N k s := by
  unfold coef
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun q _ => ?_)
  have hr : 1 ≤ s' / s := (one_le_div hs).mpr hss
  have e1 : s' ^ (N - 1 - k - q) = (s' / s) ^ (N - 1 - k - q) * s ^ (N - 1 - k - q) := by
    rw [← mul_pow, div_mul_cancel₀ _ hs.ne']
  have e2 : (s' / s) ^ (N - 1 - k - q) ≤ (s' / s) ^ (N - 1 - k) := pow_le_pow_right₀ hr (by omega)
  have h0 : (0:ℝ) ≤ ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * s ^ (N - 1 - k - q) := by
    positivity
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_right e2 h0]

lemma q_facts {s s' : ℝ} (hs : 0 < s) (hss : s ≤ s') :
    1 ≤ Real.sqrt s' / Real.sqrt s ∧ (Real.sqrt s' / Real.sqrt s) ^ 2 = s' / s ∧
      Real.sqrt s' = (Real.sqrt s' / Real.sqrt s) * Real.sqrt s := by
  have h0 : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  refine ⟨?_, ?_, ?_⟩
  · rw [one_le_div h0]; exact Real.sqrt_le_sqrt hss
  · rw [div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hs.le]
  · rw [div_mul_cancel₀ _ h0.ne']

/-- Ratio bounds (`k ≥ 1`, `q = √s'/√s`): `φ_k(s') ≤ q^(2(N−1)−1)·φ_k(s)` and `q·φ_k(s) ≤ φ_k(s')`. -/
lemma phi_ratio_bounds {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N) {s s' : ℝ} (hs : 0 < s) (hss : s ≤ s') :
    phi N k s' ≤ (Real.sqrt s' / Real.sqrt s) ^ (2 * (N - 1) - 1) * phi N k s ∧
    (Real.sqrt s' / Real.sqrt s) * phi N k s ≤ phi N k s' := by
  obtain ⟨hq1, hq2, hq3⟩ := q_facts hs hss
  have hs' : 0 < s' := lt_of_lt_of_le hs hss
  have hc := coef_pos hkN hs.le
  have hc' := coef_pos hkN hs'.le
  have hsk : 0 ≤ Real.sqrt s ^ k := pow_nonneg (Real.sqrt_nonneg _) k
  set q := Real.sqrt s' / Real.sqrt s with hq
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq1
  constructor
  · have hr := coef_le_ratio (N := N) (k := k) hs hss
    rw [← hq2] at hr
    unfold phi
    rw [hq3, mul_pow]
    have hexp : q ^ k * (q ^ 2) ^ (N - 1 - k) = q ^ (2 * (N - 1) - k) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have hmono : q ^ (2 * (N - 1) - k) ≤ q ^ (2 * (N - 1) - 1) := pow_le_pow_right₀ hq1 (by omega)
    calc q ^ k * Real.sqrt s ^ k * coef N k s'
        ≤ q ^ k * Real.sqrt s ^ k * ((q ^ 2) ^ (N - 1 - k) * coef N k s) :=
          mul_le_mul_of_nonneg_left hr (mul_nonneg (pow_nonneg hq0.le k) hsk)
      _ = q ^ (2 * (N - 1) - k) * (Real.sqrt s ^ k * coef N k s) := by rw [← hexp]; ring
      _ ≤ q ^ (2 * (N - 1) - 1) * (Real.sqrt s ^ k * coef N k s) :=
          mul_le_mul_of_nonneg_right hmono (mul_nonneg hsk hc.le)
  · unfold phi
    rw [hq3, mul_pow]
    have hcc := coef_le_coef (N := N) (k := k) hs.le hss
    have hqk : q ≤ q ^ k := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ k := pow_le_pow_right₀ hq1 hk
    calc q * (Real.sqrt s ^ k * coef N k s) ≤ q ^ k * (Real.sqrt s ^ k * coef N k s') :=
          mul_le_mul hqk (mul_le_mul_of_nonneg_left hcc hsk) (mul_nonneg hsk hc.le) (pow_nonneg hq0.le k)
      _ = q ^ k * Real.sqrt s ^ k * coef N k s' := by ring

lemma sum_Nk (N : ℕ) : ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | hn
    · subst h; simp
    · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n)]
      have e : ∑ k ∈ Ico 1 n, (((n + 1 : ℕ) : ℝ) - k) * 2 = ∑ k ∈ Ico 1 n, (((n : ℝ) - k) * 2 + 2) := by
        refine Finset.sum_congr rfl (fun k _ => ?_); push_cast; ring
      rw [e, Finset.sum_add_distrib, ih, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hn1]; push_cast; ring

/-- **TAIL OF THE PER-PAIR LEMMA** (all `N`, all `s`): if `λ ≥ N − 1` and `√s'/√s > 2(N−1)` (i.e. `s' > 4(N−1)²·s`), the pair
inequality holds. -/
theorem tail_pos {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : (N : ℝ) - 1 ≤ lam) {s s' : ℝ} (hs : 0 < s)
    (hbig : 2 * ((N : ℝ) - 1) < Real.sqrt s' / Real.sqrt s) (w : ℂ) (hw : Complex.normSq w = s * s') :
    0 < s ^ lam * Wd N s s' w + s' ^ lam * Wd N s' s ((starRingEnd ℂ) w) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h0 : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hss : s ≤ s' := by
    have h1 : 1 < Real.sqrt s' / Real.sqrt s := by linarith
    rw [one_lt_div h0] at h1
    exact ((Real.sqrt_lt_sqrt_iff hs.le).mp h1).le
  have hs' : 0 < s' := lt_of_lt_of_le hs hss
  obtain ⟨hq1, hq2, hq3⟩ := q_facts hs hss
  set q := Real.sqrt s' / Real.sqrt s with hq
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq1
  set S : ℝ := ∑ k ∈ Ico 1 N, ((N : ℝ) - k) with hS
  have hS2 : S * 2 = (N : ℝ) * ((N : ℝ) - 1) := by rw [hS, Finset.sum_mul]; exact sum_Nk N
  have hNk : ∀ k ∈ Ico 1 N, (0 : ℝ) ≤ (N : ℝ) - k := by
    intro k hk; have := (Finset.mem_Ico.mp hk).2
    have : (k : ℝ) < N := by exact_mod_cast this
    linarith
  -- lower bounds of the two Wd's
  have hW1 : (N : ℝ) - 2 * (S * q ^ (2 * (N - 1) - 1)) ≤ Wd N s s' w := by
    rw [Wd_phi N hs hs' w hw]
    have : -(S * q ^ (2 * (N - 1) - 1)) ≤ ∑ k ∈ Ico 1 N,
        ((N : ℝ) - k) * (phi N k s' / phi N k s * Real.cos (k * Complex.arg w)) := by
      rw [hS, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hk1 := (Finset.mem_Ico.mp hk).1
      have hkN := (Finset.mem_Ico.mp hk).2
      have hp := phi_pos hkN hs
      have hb := (phi_ratio_bounds hk1 hkN hs hss).1
      have hr : phi N k s' / phi N k s ≤ q ^ (2 * (N - 1) - 1) := by rw [div_le_iff₀ hp]; exact hb
      have hr0 : 0 ≤ phi N k s' / phi N k s := (div_pos (phi_pos hkN hs') hp).le
      have hcos := Real.neg_one_le_cos (k * Complex.arg w)
      have hm : -(q ^ (2 * (N - 1) - 1)) ≤ phi N k s' / phi N k s * Real.cos (k * Complex.arg w) := by
        nlinarith
      have := hNk k hk
      nlinarith
    linarith
  have hW2 : (N : ℝ) - 2 * (S * (1 / q)) ≤ Wd N s' s ((starRingEnd ℂ) w) := by
    have hw' : Complex.normSq ((starRingEnd ℂ) w) = s' * s := by rw [Complex.normSq_conj, hw, mul_comm]
    rw [Wd_phi N hs' hs _ hw']
    have : -(S * (1 / q)) ≤ ∑ k ∈ Ico 1 N,
        ((N : ℝ) - k) * (phi N k s / phi N k s' * Real.cos (k * Complex.arg ((starRingEnd ℂ) w))) := by
      rw [hS, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hk1 := (Finset.mem_Ico.mp hk).1
      have hkN := (Finset.mem_Ico.mp hk).2
      have hp' := phi_pos hkN hs'
      have hb := (phi_ratio_bounds hk1 hkN hs hss).2
      have hr : phi N k s / phi N k s' ≤ 1 / q := by
        rw [div_le_div_iff₀ hp' hq0]; linarith
      have hr0 : 0 ≤ phi N k s / phi N k s' := (div_pos (phi_pos hkN hs) hp').le
      have hcos := Real.neg_one_le_cos (k * Complex.arg ((starRingEnd ℂ) w))
      have hm : -(1 / q) ≤ phi N k s / phi N k s' * Real.cos (k * Complex.arg ((starRingEnd ℂ) w)) := by
        nlinarith
      have := hNk k hk
      nlinarith
    linarith
  -- powers: s^λ q^(2(N−1)−1) ≤ s'^λ / q
  have hsl : 0 < s ^ lam := Real.rpow_pos_of_pos hs lam
  have hs'l : 0 < s' ^ lam := Real.rpow_pos_of_pos hs' lam
  have hpow : s ^ lam * q ^ (2 * (N - 1) - 1) ≤ s' ^ lam / q := by
    have hq2' : q ^ (2 * (N - 1)) = (s' / s) ^ ((N - 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, ← hq2, ← pow_mul]
    have hmono : (s' / s) ^ ((N - 1 : ℕ) : ℝ) ≤ (s' / s) ^ lam := by
      apply Real.rpow_le_rpow_of_exponent_le ((one_le_div hs).mpr hss)
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have hsplit : s' ^ lam = s ^ lam * (s' / s) ^ lam := by
      rw [← Real.mul_rpow hs.le (div_nonneg hs'.le hs.le), show s * (s' / s) = s' by field_simp]
    have hqe : q ^ (2 * (N - 1) - 1) * q = q ^ (2 * (N - 1)) := by
      rw [← pow_succ]; congr 1; omega
    rw [le_div_iff₀ hq0, hsplit, mul_assoc, hqe, hq2']
    exact mul_le_mul_of_nonneg_left hmono hsl.le
  -- combine
  have hS0 : 0 ≤ S := Finset.sum_nonneg hNk
  have hNpos : (0 : ℝ) < N := by linarith
  have h4 : 4 * S < (N : ℝ) * q := by nlinarith [mul_lt_mul_of_pos_left hbig hNpos, hS2]
  have hfin : s ^ lam * Wd N s s' w + s' ^ lam * Wd N s' s ((starRingEnd ℂ) w) ≥
      s ^ lam * (N : ℝ) + s' ^ lam * ((N : ℝ) - 4 * S / q) := by
    have a1 := mul_le_mul_of_nonneg_left hW1 hsl.le
    have a2 := mul_le_mul_of_nonneg_left hW2 hs'l.le
    have a3 : s ^ lam * (2 * (S * q ^ (2 * (N - 1) - 1))) ≤ 2 * S * (s' ^ lam / q) := by
      nlinarith [mul_le_mul_of_nonneg_left hpow (by linarith : (0:ℝ) ≤ 2 * S)]
    have a4 : s' ^ lam * ((N : ℝ) - 2 * (S * (1 / q))) = s' ^ lam * (N : ℝ) - 2 * S * (s' ^ lam / q) := by
      ring
    have a5 : s' ^ lam * ((N : ℝ) - 4 * S / q) = s' ^ lam * (N : ℝ) - 4 * S * (s' ^ lam / q) := by
      ring
    nlinarith [a1, a2, a3, a4, a5]
  have hpos : 0 < (N : ℝ) - 4 * S / q := by
    rw [sub_pos, div_lt_iff₀ hq0]; linarith
  nlinarith [mul_pos hs'l hpos, mul_pos hsl hNpos]

/-- **hPP FROM THE COMPACT CORE**: for `λ ≥ N − 1`, the per-pair inequality for all `0 < s < s'` follows from the inequality on the
core `s < s' ≤ 4(N−1)²·s` (more precisely `√s'/√s ≤ 2(N−1)`); the tail is `tail_pos`. -/
theorem hPP_of_core {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : (N : ℝ) - 1 ≤ lam)
    (hcore : ∀ (s s' : ℝ) (w : ℂ), 0 < s → s < s' → Real.sqrt s' / Real.sqrt s ≤ 2 * ((N : ℝ) - 1) →
      Complex.normSq w = s * s' → 0 < s ^ lam * Wd N s s' w + s' ^ lam * Wd N s' s ((starRingEnd ℂ) w)) :
    ∀ (s s' : ℝ) (w : ℂ), 0 < s → s < s' → Complex.normSq w = s * s' →
      0 < s ^ lam * Wd N s s' w + s' ^ lam * Wd N s' s ((starRingEnd ℂ) w) := by
  intro s s' w hs hss hw
  rcases le_or_gt (Real.sqrt s' / Real.sqrt s) (2 * ((N : ℝ) - 1)) with h | h
  · exact hcore s s' w hs hss h hw
  · exact tail_pos hN hlam hs h w hw

/-- **mo-234062 FROM THE CORE**: `λ ≥ N − 1` and the per-pair inequality on the compact-ratio core ⇒ main's conclusion. -/
theorem main_of_core {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : (N : ℝ) - 1 ≤ lam)
    (hcore : ∀ (s s' : ℝ) (w : ℂ), 0 < s → s < s' → Real.sqrt s' / Real.sqrt s ≤ 2 * ((N : ℝ) - 1) →
      Complex.normSq w = s * s' → 0 < s ^ lam * Wd N s s' w + s' ^ lam * Wd N s' s ((starRingEnd ℂ) w))
    (a : Fin N → ℂ)
    (hyp : ∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) :
    ∀ k : ℕ, 1 ≤ k → k < N → elementary a k = 0 :=
  main_of_PP hN lam (hPP_of_core hN hlam hcore) a hyp

end WDB234LR

namespace WDB234P

open Finset Real WDB234A WDB234Y WDB234LR

/-- `x·Q_k'(x)` for `Q_k = coef N k` (palindromic form). -/
noncomputable def coefD (N k : ℕ) (x : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (N - k), ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) *
    ((N - 1 - k - q : ℕ) : ℝ) * x ^ (N - 1 - k - q)

/-- `ν_k(σ) = μ_k(σ) − m/2`, `μ_k(σ) = k/2 + σ Q_k'(σ)/Q_k(σ)` (wDG's `ν_k`; `μ_k = k/2 + E[p]` for weights `C(m,p)C(m,p+k)σ^p`). -/
noncomputable def nuP (N k : ℕ) (σ : ℝ) : ℝ :=
  (k : ℝ) / 2 + coefD N k σ / coef N k σ - ((N : ℝ) - 1) / 2

/-- Symbol of the Toeplitz matrix of Lemma (P): `m/2` at `k = 0`, `ν_k(σ)` at `k ≥ 1`. -/
noncomputable def pent (N : ℕ) (σ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then ((N : ℝ) - 1) / 2 else nuP N k σ

/-- Quadratic form of the `N × N` Toeplitz matrix with symbol `A`: `Σ_{p,q<N} x_p x_q A(|p−q|)`. -/
noncomputable def qf {N : ℕ} (A : ℕ → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ p : Fin N, ∑ q : Fin N, x p * x q * A (dd p.1 q.1)

/-- **LEMMA (P2)** (wDH/manager 8 Dec): for all `σ1, σ2 ≥ 1`, `Toep((m/2)²; ν_k(σ1)ν_k(σ2)) ≻ 0`. -/
def LemmaP2 (N : ℕ) : Prop :=
  ∀ σ1 σ2 : ℝ, 1 ≤ σ1 → 1 ≤ σ2 → ∀ x : Fin N → ℝ, x ≠ 0 →
    0 < qf (fun k => pent N σ1 k * pent N σ2 k) x

/-- **LEMMA (P)** (wDG run 4; FALSE for large N): for every `σ ≥ 1`, `Toep(m/2; ν_1(σ), …, ν_m(σ)) ≻ 0`. -/
def LemmaP (N : ℕ) : Prop :=
  ∀ σ : ℝ, 1 ≤ σ → ∀ x : Fin N → ℝ, x ≠ 0 → 0 < qf (pent N σ) x

/-- Toeplitz matrix with symbol `A`. -/
noncomputable def tmat (N : ℕ) (A : ℕ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun p q => A (dd p.1 q.1)

lemma dd_swap (p q : ℕ) : dd p q = dd q p := by unfold dd; omega

lemma tmat_herm (N : ℕ) (A : ℕ → ℝ) : (tmat N A).IsHermitian :=
  Matrix.IsHermitian.ext fun p q => by
    simp only [tmat, Matrix.of_apply, star_trivial]
    rw [dd_swap]

lemma dot_tmat (N : ℕ) (A : ℕ → ℝ) (x : Fin N → ℝ) :
    dotProduct (star x) ((tmat N A).mulVec x) = qf A x := by
  simp only [qf, tmat, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => by ring))

lemma posDef_tmat {N : ℕ} {A : ℕ → ℝ} (h : ∀ x : Fin N → ℝ, x ≠ 0 → 0 < qf A x) :
    (tmat N A).PosDef :=
  Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨tmat_herm N A, fun x hx => by rw [dot_tmat]; exact h x hx⟩

lemma qf_pos_of_posDef {N : ℕ} {A : ℕ → ℝ} (h : (tmat N A).PosDef) :
    ∀ x : Fin N → ℝ, x ≠ 0 → 0 < qf A x := by
  intro x hx
  have h2 := (Matrix.posDef_iff_dotProduct_mulVec.mp h).2 hx
  rwa [dot_tmat] at h2

lemma qf_nonneg_of_psd {N : ℕ} {A : ℕ → ℝ} (h : (tmat N A).PosSemidef) (x : Fin N → ℝ) :
    0 ≤ qf A x := by
  have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 x
  rwa [dot_tmat] at h2

lemma psd_tmat {N : ℕ} {A : ℕ → ℝ} (h : ∀ x : Fin N → ℝ, 0 ≤ qf A x) : (tmat N A).PosSemidef :=
  Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨tmat_herm N A, fun x => by rw [dot_tmat]; exact h x⟩

lemma tmat_hadamard (N : ℕ) (A B : ℕ → ℝ) :
    Matrix.hadamard (tmat N A) (tmat N B) = tmat N (fun k => A k * B k) := by
  ext p q
  simp only [tmat, Matrix.hadamard_apply, Matrix.of_apply]

/-- **(P) ⇒ (P2)** (Schur product theorem). -/
theorem lemmaP2_of_P {N : ℕ} (hP : LemmaP N) : LemmaP2 N := by
  intro σ1 σ2 h1 h2 x hx
  have hH := Matrix.PosDef.hadamard (posDef_tmat (hP σ1 h1)) (posDef_tmat (hP σ2 h2))
  rw [tmat_hadamard] at hH
  exact qf_pos_of_posDef hH x hx

lemma qf_congr {N : ℕ} {A B : ℕ → ℝ} (h : ∀ k, k < N → A k = B k) (x : Fin N → ℝ) :
    qf A x = qf B x := by
  unfold qf
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
  rw [h _ (dd_lt p.2 q.2)]

lemma qf_sub {N : ℕ} (A B : ℕ → ℝ) (x : Fin N → ℝ) :
    qf A x - qf B x = qf (fun k => A k - B k) x := by
  unfold qf
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun q _ => by ring)

lemma qf_smul {N : ℕ} (c : ℝ) (A : ℕ → ℝ) (x : Fin N → ℝ) :
    qf (fun k => c * A k) x = c * qf A x := by
  unfold qf
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun q _ => by ring)

lemma qf_ones {N : ℕ} (x : Fin N → ℝ) : qf (fun _ => (1 : ℝ)) x = (∑ p, x p) ^ 2 := by
  simp only [qf, mul_one]
  rw [sq, Finset.sum_mul_sum]

/-- Hadamard powers of a PSD Toeplitz matrix are PSD (Schur product theorem). -/
lemma psd_pow {N : ℕ} {Z : ℕ → ℝ} (hZ : (tmat N Z).PosSemidef) (n : ℕ) :
    (tmat N (fun k => Z k ^ n)).PosSemidef := by
  induction n with
  | zero =>
    refine psd_tmat (fun x => ?_)
    simp only [pow_zero]
    rw [qf_ones]
    positivity
  | succ n ih =>
    have h := Matrix.PosSemidef.hadamard ih hZ
    rw [tmat_hadamard] at h
    simpa only [pow_succ] using h

lemma qf_nonneg_of_pos {N : ℕ} {A : ℕ → ℝ} (h : ∀ x : Fin N → ℝ, x ≠ 0 → 0 < qf A x)
    (x : Fin N → ℝ) : 0 ≤ qf A x := by
  by_cases hx : x = 0
  · subst hx; simp [qf]
  · exact (h x hx).le

/-- **STEP 1 (Schur powers)**: `Toep(Z²) ≻ 0 ⇒ Toep(cosh Z) ≻ 0`
(`Toep(cosh Z) = Σ_j Toep(Z²)^{∘j}/(2j)!`; every term PSD, the `j = 1` term PD). -/
lemma qf_cosh_pos {N : ℕ} {Z : ℕ → ℝ}
    (hZ2 : ∀ x : Fin N → ℝ, x ≠ 0 → 0 < qf (fun k => Z k ^ 2) x) :
    ∀ x : Fin N → ℝ, x ≠ 0 → 0 < qf (fun k => Real.cosh (Z k)) x := by
  intro x hx
  have hPSD : (tmat N (fun k => Z k ^ 2)).PosSemidef := (posDef_tmat hZ2).posSemidef
  have hsum : HasSum (fun n : ℕ => ∑ p : Fin N, ∑ q : Fin N,
      x p * x q * (Z (dd p.1 q.1) ^ (2 * n) / ((2 * n).factorial : ℝ)))
      (qf (fun k => Real.cosh (Z k)) x) := by
    unfold qf
    refine hasSum_sum (fun p _ => hasSum_sum (fun q _ => ?_))
    exact (Real.hasSum_cosh _).mul_left _
  have hterm : ∀ n : ℕ, (∑ p : Fin N, ∑ q : Fin N,
      x p * x q * (Z (dd p.1 q.1) ^ (2 * n) / ((2 * n).factorial : ℝ))) =
      qf (fun k => Z k ^ (2 * n)) x / ((2 * n).factorial : ℝ) := by
    intro n
    simp only [qf, Finset.sum_div]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => by ring))
  have hsum' : HasSum (fun n : ℕ => qf (fun k => Z k ^ (2 * n)) x / ((2 * n).factorial : ℝ))
      (qf (fun k => Real.cosh (Z k)) x) := by
    convert hsum using 1
    exact (funext hterm).symm
  have hnn : ∀ n : ℕ, 0 ≤ qf (fun k => Z k ^ (2 * n)) x / ((2 * n).factorial : ℝ) := by
    intro n
    have h := qf_nonneg_of_psd (psd_pow hPSD n) x
    have e : qf (fun k => Z k ^ (2 * n)) x = qf (fun k => (Z k ^ 2) ^ n) x :=
      qf_congr (fun k _ => by simp only [pow_mul]) x
    rw [e]
    exact div_nonneg h (by positivity)
  have h1 : 0 < qf (fun k => Z k ^ (2 * 1)) x / ((2 * 1).factorial : ℝ) := by
    have e : qf (fun k => Z k ^ (2 * 1)) x = qf (fun k => Z k ^ 2) x :=
      qf_congr (fun k _ => by norm_num) x
    rw [e]
    exact div_pos (hZ2 x hx) (by positivity)
  exact lt_of_lt_of_le h1 (le_hasSum hsum' 1 (fun j _ => hnn j))

lemma hasDerivAt_exp_pow (n : ℕ) (u : ℝ) :
    HasDerivAt (fun v => Real.exp v ^ n) ((n : ℝ) * Real.exp u ^ n) u := by
  refine ((Real.hasDerivAt_exp u).fun_pow n).congr_deriv ?_
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

lemma hasDerivAt_coef_exp (N k : ℕ) (u : ℝ) :
    HasDerivAt (fun v => coef N k (Real.exp v)) (coefD N k (Real.exp u)) u := by
  unfold coef coefD
  refine HasDerivAt.fun_sum (fun q _ => ?_)
  have h := (hasDerivAt_exp_pow (N - 1 - k - q) u).const_mul
    (((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ))
  refine h.congr_deriv ?_
  ring

/-- `E_0(u) = (m/2)u`, `E_k(u) = ((k−m)/2)u + log Q_k(e^u)` (`= log φ_k(e^u) − (m/2)u`). -/
noncomputable def Eent (N k : ℕ) (u : ℝ) : ℝ :=
  if k = 0 then ((N : ℝ) - 1) / 2 * u
  else ((k : ℝ) / 2 - ((N : ℝ) - 1) / 2) * u + Real.log (coef N k (Real.exp u))

lemma Eent_zero (N : ℕ) (u : ℝ) : Eent N 0 u = ((N : ℝ) - 1) / 2 * u := by
  rw [Eent, if_pos rfl]

lemma Eent_ne {N k : ℕ} (hk0 : k ≠ 0) (u : ℝ) :
    Eent N k u = ((k : ℝ) / 2 - ((N : ℝ) - 1) / 2) * u + Real.log (coef N k (Real.exp u)) := by
  rw [Eent, if_neg hk0]

/-- `dE_k/du = pent(e^u)_k` (`= m/2` at `k = 0`, `ν_k(e^u)` at `k ≥ 1`). -/
lemma hasDerivAt_Eent {N k : ℕ} (hk : k < N) (u : ℝ) :
    HasDerivAt (Eent N k) (pent N (Real.exp u) k) u := by
  by_cases h0 : k = 0
  · subst h0
    have e : Eent N 0 = fun v => ((N : ℝ) - 1) / 2 * v := funext (Eent_zero N)
    rw [e, pent, if_pos rfl]
    exact ((hasDerivAt_id' u).const_mul (((N : ℝ) - 1) / 2)).congr_deriv (by ring)
  · have e : Eent N k = fun v => ((k : ℝ) / 2 - ((N : ℝ) - 1) / 2) * v +
        Real.log (coef N k (Real.exp v)) := funext (Eent_ne h0)
    rw [e]
    have hc : coef N k (Real.exp u) ≠ 0 := (coef_pos hk (Real.exp_pos u).le).ne'
    have h1 := (hasDerivAt_id' u).const_mul ((k : ℝ) / 2 - ((N : ℝ) - 1) / 2)
    have h2 := (hasDerivAt_coef_exp N k u).log hc
    refine (h1.add h2).congr_deriv ?_
    rw [pent, if_neg h0, nuP]
    ring

lemma hasDerivAt_qf {N : ℕ} (x : Fin N → ℝ) {A : ℕ → ℝ → ℝ} {A' : ℕ → ℝ} {t : ℝ}
    (h : ∀ k, k < N → HasDerivAt (A k) (A' k) t) :
    HasDerivAt (fun s => qf (fun k => A k s) x) (qf A' x) t := by
  show HasDerivAt (fun s => ∑ p : Fin N, ∑ q : Fin N, x p * x q * A (dd p.1 q.1) s)
    (∑ p : Fin N, ∑ q : Fin N, x p * x q * A' (dd p.1 q.1)) t
  exact HasDerivAt.fun_sum (fun p _ => HasDerivAt.fun_sum (fun q _ =>
    (h _ (dd_lt p.2 q.2)).const_mul (x p * x q)))

lemma lt_of_hasDerivAt_pos {F F' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ t, HasDerivAt F (F' t) t) (hpos : ∀ t, a < t → t < b → 0 < F' t) : F a < F b := by
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope F F' hab
    (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => hd y)
  have h1 := hpos c hc.1 hc.2
  rw [hcd] at h1
  have hba : 0 < b - a := sub_pos.mpr hab
  have h3 := (div_pos_iff_of_pos_right hba).mp h1
  linarith

/-- `E_k` is even for `1 ≤ k < N` (palindromy `Q_k(1/x) = x^{−(m−k)} Q_k(x)`; equivalently `ν_k(1/σ) = −ν_k(σ)`). -/
lemma Eent_neg {N k : ℕ} (hk0 : k ≠ 0) (hk : k < N) (u : ℝ) : Eent N k (-u) = Eent N k u := by
  rw [Eent_ne hk0, Eent_ne hk0]
  have hpal := WDB234X.coef_palin hk (Real.exp_pos u)
  have he : Real.exp (-u) = 1 / Real.exp u := by rw [Real.exp_neg, one_div]
  have hc := coef_pos hk (Real.exp_pos (-u)).le
  rw [he] at hc ⊢
  rw [hpal, Real.log_mul (pow_ne_zero _ (Real.exp_pos u).ne') hc.ne', Real.log_pow, Real.log_exp]
  have hcast : ((N - 1 - k : ℕ) : ℝ) = (N : ℝ) - 1 - k := by
    rw [Nat.cast_sub (show k ≤ N - 1 by omega), Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
  rw [hcast]
  ring

lemma qf_diag {N : ℕ} (c : ℝ) (x : Fin N → ℝ) :
    qf (fun k => if k = 0 then c else 0) x = c * ∑ p, x p ^ 2 := by
  unfold qf
  beta_reduce
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.sum_eq_single p]
  · rw [dd_self, if_pos rfl]; ring
  · intro q _ hqp
    have hne : dd p.1 q.1 ≠ 0 := by
      have h1 := dd_pos (fun h => hqp (Fin.ext h.symm))
      omega
    rw [if_neg hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ p) h

lemma sumsq_pos {N : ℕ} {x : Fin N → ℝ} (hx : x ≠ 0) : 0 < ∑ p, x p ^ 2 := by
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hx
  have hp' : x p ≠ 0 := by simpa using hp
  have h1 : 0 < x p ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hp'))
  have h2 : x p ^ 2 ≤ ∑ q, x q ^ 2 :=
    Finset.single_le_sum (fun q _ => sq_nonneg (x q)) (Finset.mem_univ p)
  linarith

/-- **STEP 2 (product-measure average)**, `0 ≤ a < b`: `Toep((E(b)−E(a))²) ≻ 0` from (P2), via
`H(u,v) = x^T Toep((E(u)−E(a))(E(v)−E(a))) x`, `∂_u∂_v H = x^T Toep(pent(e^u)pent(e^v)) x > 0`, `H(a,·) = H(·,a) = 0`. -/
lemma qfH_pos {N : ℕ} (hP2 : LemmaP2 N) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {x : Fin N → ℝ} (hx : x ≠ 0) :
    0 < qf (fun k => (Eent N k b - Eent N k a) * (Eent N k b - Eent N k a)) x := by
  have hG : ∀ v : ℝ, 0 ≤ v →
      0 < qf (fun k => (Eent N k b - Eent N k a) * pent N (Real.exp v) k) x := by
    intro v hv
    have h : qf (fun k => (Eent N k a - Eent N k a) * pent N (Real.exp v) k) x <
        qf (fun k => (Eent N k b - Eent N k a) * pent N (Real.exp v) k) x :=
      lt_of_hasDerivAt_pos
        (F := fun u => qf (fun k => (Eent N k u - Eent N k a) * pent N (Real.exp v) k) x)
        (F' := fun u => qf (fun k => pent N (Real.exp u) k * pent N (Real.exp v) k) x) hab
        (fun t => hasDerivAt_qf x (fun k hk =>
          ((hasDerivAt_Eent hk t).sub_const (Eent N k a)).mul_const (pent N (Real.exp v) k)))
        (fun t ht _ => hP2 _ _ (Real.one_le_exp (by linarith)) (Real.one_le_exp hv) x hx)
    have h0 : qf (fun k => (Eent N k a - Eent N k a) * pent N (Real.exp v) k) x = 0 := by
      simp [qf]
    linarith
  have h : qf (fun k => (Eent N k b - Eent N k a) * (Eent N k a - Eent N k a)) x <
      qf (fun k => (Eent N k b - Eent N k a) * (Eent N k b - Eent N k a)) x :=
    lt_of_hasDerivAt_pos
      (F := fun v => qf (fun k => (Eent N k b - Eent N k a) * (Eent N k v - Eent N k a)) x)
      (F' := fun v => qf (fun k => (Eent N k b - Eent N k a) * pent N (Real.exp v) k) x) hab
      (fun t => hasDerivAt_qf x (fun k hk =>
        ((hasDerivAt_Eent hk t).sub_const (Eent N k a)).const_mul (Eent N k b - Eent N k a)))
      (fun t ht _ => hG t (by linarith))
  have h0 : qf (fun k => (Eent N k b - Eent N k a) * (Eent N k a - Eent N k a)) x = 0 := by
    simp [qf]
  linarith

/-- STEP 2 for `a < b`, `a + b ≥ 0` (the part `[a, −a]` cancels by the evenness of `E_k`). -/
lemma qfZ2_pos {N : ℕ} (hN : 2 ≤ N) (hP2 : LemmaP2 N) {a b : ℝ} (hab : a < b) (hsum : 0 ≤ a + b)
    {x : Fin N → ℝ} (hx : x ≠ 0) :
    0 < qf (fun k => (Eent N k b - Eent N k a) ^ 2) x := by
  rcases le_or_gt 0 a with ha | ha
  · have h := qfH_pos hP2 ha hab hx
    have e : qf (fun k => (Eent N k b - Eent N k a) ^ 2) x =
        qf (fun k => (Eent N k b - Eent N k a) * (Eent N k b - Eent N k a)) x :=
      qf_congr (fun k _ => by ring) x
    rw [e]
    exact h
  · have hc0 : 0 < -a := by linarith
    have hcb : -a ≤ b := by linarith
    have hdiff : qf (fun k => (Eent N k b - Eent N k a) ^ 2) x -
        qf (fun k => (Eent N k b - Eent N k (-a)) * (Eent N k b - Eent N k (-a))) x =
        (((N : ℝ) - 1) ^ 2 * b * -a) * ∑ p, x p ^ 2 := by
      rw [qf_sub, ← qf_diag]
      refine qf_congr (fun k hk => ?_) x
      beta_reduce
      by_cases h0 : k = 0
      · subst h0
        rw [Eent_zero, Eent_zero, Eent_zero, if_pos rfl]
        ring
      · have ea : Eent N k a = Eent N k (-a) := (Eent_neg h0 hk a).symm
        rw [ea, if_neg h0]
        ring
    have hH : 0 ≤ qf (fun k => (Eent N k b - Eent N k (-a)) * (Eent N k b - Eent N k (-a))) x := by
      rcases eq_or_lt_of_le hcb with h | h
      · rw [h]
        simp [qf]
      · exact (qfH_pos hP2 hc0.le h hx).le
    have hx2 := sumsq_pos hx
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hm : 0 < (N : ℝ) - 1 := by linarith
    have hb : 0 < b := by linarith
    have hpos : 0 < ((N : ℝ) - 1) ^ 2 * b * -a := mul_pos (mul_pos (pow_pos hm 2) hb) hc0
    have h4 := mul_pos hpos hx2
    linarith

/-- STEP 2 for every pair `a < b` (inversion `(a, b) ↦ (−b, −a)` when `a + b < 0`). -/
lemma qfZ2_all {N : ℕ} (hN : 2 ≤ N) (hP2 : LemmaP2 N) {a b : ℝ} (hab : a < b) :
    ∀ x : Fin N → ℝ, x ≠ 0 → 0 < qf (fun k => (Eent N k b - Eent N k a) ^ 2) x := by
  intro x hx
  rcases le_or_gt 0 (a + b) with h | h
  · exact qfZ2_pos hN hP2 hab h hx
  · have h2 := qfZ2_pos hN hP2 (show -b < -a by linarith) (show 0 ≤ -b + -a by linarith) hx
    have e : qf (fun k => (Eent N k (-a) - Eent N k (-b)) ^ 2) x =
        qf (fun k => (Eent N k b - Eent N k a) ^ 2) x := by
      refine qf_congr (fun k hk => ?_) x
      beta_reduce
      by_cases h0 : k = 0
      · subst h0
        rw [Eent_zero, Eent_zero, Eent_zero, Eent_zero]
        ring
      · rw [Eent_neg h0 hk, Eent_neg h0 hk]
        ring
    rw [← e]
    exact h2

/-- Steps 1 + 2: `Toep(cosh(E(b) − E(a))) ≻ 0` for every pair `a < b`. -/
lemma cosh_pd_pair {N : ℕ} (hN : 2 ≤ N) (hP2 : LemmaP2 N) {a b : ℝ} (hab : a < b) :
    ∀ x : Fin N → ℝ, x ≠ 0 → 0 < qf (fun k => Real.cosh (Eent N k b - Eent N k a)) x :=
  qf_cosh_pos (qfZ2_all hN hP2 hab)

lemma cos_dd (p q : ℕ) (θ : ℝ) :
    Real.cos ((dd p q : ℝ) * θ) = Real.cos (p * θ) * Real.cos (q * θ) + Real.sin (p * θ) * Real.sin (q * θ) := by
  rcases le_total p q with h | h
  · have e : dd p q = q - p := by unfold dd; omega
    rw [e, Nat.cast_sub h, sub_mul, Real.cos_sub]
    ring
  · have e : dd p q = p - q := by unfold dd; omega
    rw [e, Nat.cast_sub h, sub_mul, Real.cos_sub]

/-- Fejér vectors: `N C_0 + 2Σ(N−k) C_k cos kθ = x_c^T Toep(C) x_c + x_s^T Toep(C) x_s`. -/
lemma fejer_qf (N : ℕ) (C : ℕ → ℝ) (θ : ℝ) :
    (N : ℝ) * C 0 + 2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (C k * Real.cos (k * θ)) =
      qf C (fun p : Fin N => Real.cos (p.1 * θ)) + qf C (fun p : Fin N => Real.sin (p.1 * θ)) := by
  have h := sum_dd (fun k => C k * Real.cos (k * θ)) N
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at h
  rw [← h]
  simp only [Finset.sum_range]
  unfold qf
  beta_reduce
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [cos_dd]
  ring

lemma phi_exp {N k : ℕ} (hk : k < N) (u : ℝ) :
    phi N k (Real.exp u) = Real.exp ((k : ℝ) / 2 * u + Real.log (coef N k (Real.exp u))) := by
  unfold phi
  have hc := coef_pos hk (Real.exp_pos u).le
  have hsq : Real.sqrt (Real.exp u) = Real.exp (u / 2) := by
    have e : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    exact Real.sqrt_mul_self (Real.exp_pos _).le
  rw [hsq, Real.exp_add, Real.exp_log hc, ← Real.exp_nat_mul,
    show (k : ℝ) * (u / 2) = (k : ℝ) / 2 * u by ring]

lemma term_k {N k : ℕ} (hk0 : k ≠ 0) (hk : k < N) (a b c : ℝ) :
    Real.exp (a * ((N : ℝ) - 1)) * (phi N k (Real.exp b) / phi N k (Real.exp a) * c) +
      Real.exp (b * ((N : ℝ) - 1)) * (phi N k (Real.exp a) / phi N k (Real.exp b) * c) =
    2 * Real.exp (((N : ℝ) - 1) / 2 * (a + b)) * (Real.cosh (Eent N k b - Eent N k a) * c) := by
  rw [phi_exp hk, phi_exp hk, Eent_ne hk0, Eent_ne hk0, Real.cosh_eq]
  set La := Real.log (coef N k (Real.exp a))
  set Lb := Real.log (coef N k (Real.exp b))
  set m := (N : ℝ) - 1
  have e1 : Real.exp (a * m) * (Real.exp ((k : ℝ) / 2 * b + Lb) / Real.exp ((k : ℝ) / 2 * a + La)) =
      Real.exp (m / 2 * (a + b)) *
        Real.exp (((k : ℝ) / 2 - m / 2) * b + Lb - (((k : ℝ) / 2 - m / 2) * a + La)) := by
    rw [← Real.exp_sub, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (b * m) * (Real.exp ((k : ℝ) / 2 * a + La) / Real.exp ((k : ℝ) / 2 * b + Lb)) =
      Real.exp (m / 2 * (a + b)) *
        Real.exp (-(((k : ℝ) / 2 - m / 2) * b + Lb - (((k : ℝ) / 2 - m / 2) * a + La))) := by
    rw [← Real.exp_sub, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination c * e1 + c * e2

lemma term_0 (N : ℕ) (a b : ℝ) :
    Real.exp (a * ((N : ℝ) - 1)) + Real.exp (b * ((N : ℝ) - 1)) =
      2 * Real.exp (((N : ℝ) - 1) / 2 * (a + b)) * Real.cosh (Eent N 0 b - Eent N 0 a) := by
  rw [Eent_zero, Eent_zero, Real.cosh_eq]
  set m := (N : ℝ) - 1
  have e1 : Real.exp (m / 2 * (a + b)) * Real.exp (m / 2 * b - m / 2 * a) = Real.exp (b * m) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (m / 2 * (a + b)) * Real.exp (-(m / 2 * b - m / 2 * a)) = Real.exp (a * m) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination -e1 - e2

/-- **Pair identity** (λ = m): `F = 2 (ss')^{m/2} [N cosh Z_0 + 2Σ(N−k) cosh Z_k cos kθ]`, `s = e^a`, `s' = e^b`. -/
lemma pair_cosh {N : ℕ} (a b θ : ℝ) :
    Real.exp a ^ ((N : ℝ) - 1) * ((N : ℝ) + 2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) *
        (phi N k (Real.exp b) / phi N k (Real.exp a) * Real.cos (k * θ))) +
      Real.exp b ^ ((N : ℝ) - 1) * ((N : ℝ) + 2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) *
        (phi N k (Real.exp a) / phi N k (Real.exp b) * Real.cos (k * θ))) =
      2 * Real.exp (((N : ℝ) - 1) / 2 * (a + b)) *
        ((N : ℝ) * Real.cosh (Eent N 0 b - Eent N 0 a) + 2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) *
          (Real.cosh (Eent N k b - Eent N k a) * Real.cos (k * θ))) := by
  rw [← Real.exp_mul, ← Real.exp_mul]
  have hs : ∑ k ∈ Ico 1 N, (Real.exp (a * ((N : ℝ) - 1)) * (((N : ℝ) - k) *
        (phi N k (Real.exp b) / phi N k (Real.exp a) * Real.cos (k * θ))) +
      Real.exp (b * ((N : ℝ) - 1)) * (((N : ℝ) - k) *
        (phi N k (Real.exp a) / phi N k (Real.exp b) * Real.cos (k * θ)))) =
      2 * Real.exp (((N : ℝ) - 1) / 2 * (a + b)) * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) *
        (Real.cosh (Eent N k b - Eent N k a) * Real.cos (k * θ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk1 := Finset.mem_Ico.mp hk
    have h := term_k (N := N) (k := k) (by omega) hk1.2 a b (Real.cos (k * θ))
    linear_combination ((N : ℝ) - k) * h
  have h0 := term_0 N a b
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  linear_combination (N : ℝ) * h0 + 2 * hs

/-- **PER-PAIR LEMMA FROM (P2)** (λ = m = N − 1), every pair `0 < s < s'`. -/
theorem hPP_of_P2 {N : ℕ} (hN : 2 ≤ N) (hP2 : LemmaP2 N) :
    ∀ (s s' : ℝ) (w : ℂ), 0 < s → s < s' → Complex.normSq w = s * s' →
      0 < s ^ ((N : ℝ) - 1) * Wd N s s' w + s' ^ ((N : ℝ) - 1) * Wd N s' s ((starRingEnd ℂ) w) := by
  intro s s' w hs hss hw
  have hs' : 0 < s' := lt_trans hs hss
  have hw' : Complex.normSq ((starRingEnd ℂ) w) = s' * s := by
    rw [Complex.normSq_conj, hw, mul_comm]
  rw [Wd_phi N hs hs' w hw, Wd_phi N hs' hs _ hw']
  simp only [cos_arg_conj]
  set θ := Complex.arg w
  obtain ⟨a, rfl⟩ : ∃ a, s = Real.exp a := ⟨Real.log s, (Real.exp_log hs).symm⟩
  obtain ⟨b, rfl⟩ : ∃ b, s' = Real.exp b := ⟨Real.log s', (Real.exp_log hs').symm⟩
  have hab : a < b := Real.exp_lt_exp.mp hss
  rw [pair_cosh a b θ, fejer_qf N (fun k => Real.cosh (Eent N k b - Eent N k a)) θ]
  have hpd := cosh_pd_pair hN hP2 hab
  have hxc : (fun p : Fin N => Real.cos (p.1 * θ)) ≠ 0 := by
    intro h
    have h1 := congrFun h ⟨0, by omega⟩
    simp at h1
  have h1 := hpd _ hxc
  have h2 := qf_nonneg_of_pos hpd (fun p : Fin N => Real.sin (p.1 * θ))
  have hE : 0 < 2 * Real.exp (((N : ℝ) - 1) / 2 * (a + b)) := by positivity
  exact mul_pos hE (by linarith)

/-- **hcore FROM (P2)** (the hypothesis of `main_of_core` with `λ = N − 1`). -/
theorem hcore_of_P2 {N : ℕ} (hN : 2 ≤ N) (hP2 : LemmaP2 N) :
    ∀ (s s' : ℝ) (w : ℂ), 0 < s → s < s' → Real.sqrt s' / Real.sqrt s ≤ 2 * ((N : ℝ) - 1) →
      Complex.normSq w = s * s' →
      0 < s ^ ((N : ℝ) - 1) * Wd N s s' w + s' ^ ((N : ℝ) - 1) * Wd N s' s ((starRingEnd ℂ) w) :=
  fun s s' w hs hss _ hw => hPP_of_P2 hN hP2 s s' w hs hss hw

/-- **mo-234062 FROM LEMMA (P2)**: for every `N ≥ 2`, `LemmaP2 N` ⇒ main's conclusion for `N`. -/
theorem main_of_P2 {N : ℕ} (hN : 2 ≤ N) (hP2 : LemmaP2 N) (a : Fin N → ℂ)
    (hyp : ∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) :
    ∀ k : ℕ, 1 ≤ k → k < N → elementary a k = 0 :=
  main_of_core hN (le_refl _) (hcore_of_P2 hN hP2) a hyp

/-- **mo-234062 FROM LEMMA (P)** (corollary route). -/
theorem main_of_P {N : ℕ} (hN : 2 ≤ N) (hP : LemmaP N) (a : Fin N → ℂ)
    (hyp : ∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) :
    ∀ k : ℕ, 1 ≤ k → k < N → elementary a k = 0 :=
  main_of_P2 hN (lemmaP2_of_P hP) a hyp

end WDB234P

namespace WDB234P

open Finset Real WDB234A WDB234Y WDB234LR

lemma coefD_le (N k : ℕ) (hk : k < N) {x : ℝ} (hx : 0 ≤ x) :
    coefD N k x ≤ ((N : ℝ) - 1 - k) * coef N k x := by
  unfold coefD coef
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun q hq => ?_)
  have hle : ((N - 1 - k - q : ℕ) : ℝ) ≤ (N : ℝ) - 1 - k := by
    have h1 : ((N - 1 - k - q : ℕ) : ℝ) ≤ ((N - 1 - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
    have hc : ((N - 1 - k : ℕ) : ℝ) = (N : ℝ) - 1 - k := by
      rw [Nat.cast_sub (show k ≤ N - 1 by omega), Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
    linarith
  have hnn : 0 ≤ ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q) := by
    positivity
  nlinarith [mul_le_mul_of_nonneg_right hle hnn]

end WDB234P

namespace WDB234P

open Finset Real WDB234A WDB234Y WDB234LR

/-- cast normaliser: closes `((q : ℚ) : ℝ) = r`-type goals whether or not `push_cast` already finishes them. -/

noncomputable def chebF {ι : Type*} (w : ι → ℝ) (n : ι → ℕ) (x y : ℝ) (i j : ι) : ℝ :=
  w i * w j * (n i : ℝ) * (y ^ n i * x ^ n j - x ^ n i * y ^ n j)

/-- Chebyshev rearrangement: `x ↦ (Σ w n x^n)/(Σ w x^n)` is nondecreasing on `(0, ∞)` (cross-multiplied form). -/
lemma cheb_ratio {ι : Type*} (s : Finset ι) (w : ι → ℝ) (n : ι → ℕ) (hw : ∀ i, 0 ≤ w i)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (∑ i ∈ s, w i * (n i : ℝ) * x ^ n i) * (∑ j ∈ s, w j * y ^ n j) ≤
      (∑ i ∈ s, w i * (n i : ℝ) * y ^ n i) * (∑ j ∈ s, w j * x ^ n j) := by
  have key : ∀ i j, 0 ≤ ((n i : ℝ) - n j) * (y ^ n i * x ^ n j - x ^ n i * y ^ n j) := by
    intro i j
    rcases le_total (n j) (n i) with h | h
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
      rw [hd]
      have e : (((n j + d : ℕ) : ℝ) - n j) * (y ^ (n j + d) * x ^ n j - x ^ (n j + d) * y ^ n j) =
          (d : ℝ) * ((x * y) ^ n j * (y ^ d - x ^ d)) := by push_cast; ring
      rw [e]
      exact mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (pow_nonneg (mul_nonneg hx.le (le_trans hx.le hxy)) _) (sub_nonneg.mpr (pow_le_pow_left₀ hx.le hxy d)))
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
      rw [hd]
      have e : ((n i : ℝ) - ((n i + d : ℕ) : ℝ)) * (y ^ n i * x ^ (n i + d) - x ^ n i * y ^ (n i + d)) =
          (d : ℝ) * ((x * y) ^ n i * (y ^ d - x ^ d)) := by push_cast; ring
      rw [e]
      exact mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (pow_nonneg (mul_nonneg hx.le (le_trans hx.le hxy)) _) (sub_nonneg.mpr (pow_le_pow_left₀ hx.le hxy d)))
  have hT : (∑ i ∈ s, w i * (n i : ℝ) * y ^ n i) * (∑ j ∈ s, w j * x ^ n j) -
      (∑ i ∈ s, w i * (n i : ℝ) * x ^ n i) * (∑ j ∈ s, w j * y ^ n j) =
      ∑ i ∈ s, ∑ j ∈ s, chebF w n x y i j := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by unfold chebF; ring)
  have hT' : ∑ i ∈ s, ∑ j ∈ s, chebF w n x y j i = ∑ i ∈ s, ∑ j ∈ s, chebF w n x y i j :=
    Finset.sum_comm
  have hsum : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (chebF w n x y i j + chebF w n x y j i) := by
    refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_))
    have e : chebF w n x y i j + chebF w n x y j i =
        w i * w j * (((n i : ℝ) - n j) * (y ^ n i * x ^ n j - x ^ n i * y ^ n j)) := by
      unfold chebF; ring
    rw [e]
    exact mul_nonneg (mul_nonneg (hw i) (hw j)) (key i j)
  have hsplit : ∑ i ∈ s, ∑ j ∈ s, (chebF w n x y i j + chebF w n x y j i) =
      ∑ i ∈ s, ∑ j ∈ s, chebF w n x y i j + ∑ i ∈ s, ∑ j ∈ s, chebF w n x y j i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_add_distrib)
  rw [hsplit, hT'] at hsum
  linarith

/-- `ν_k` is nondecreasing in `σ > 0`. -/
lemma nuP_mono {N k : ℕ} (hk : k < N) {σ σ' : ℝ} (hσ : 0 < σ) (hσσ : σ ≤ σ') :
    nuP N k σ ≤ nuP N k σ' := by
  have hC := coef_pos hk hσ.le
  have hC' := coef_pos hk (lt_of_lt_of_le hσ hσσ).le
  have h : coefD N k σ / coef N k σ ≤ coefD N k σ' / coef N k σ' := by
    rw [div_le_div_iff₀ hC hC']
    have h2 := cheb_ratio (Finset.range (N - k))
      (fun q => ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ)) (fun q => N - 1 - k - q)
      (fun q => by positivity) hσ hσσ
    unfold coefD coef
    exact h2
  unfold nuP
  linarith

lemma pent_mono {N k : ℕ} (hk : k < N) {σ σ' : ℝ} (hσ : 0 < σ) (hσσ : σ ≤ σ') :
    pent N σ k ≤ pent N σ' k := by
  unfold pent
  by_cases h0 : k = 0
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0]
    exact nuP_mono hk hσ hσσ

lemma nuP_le_top {N k : ℕ} (hk : k < N) {σ : ℝ} (hσ : 0 < σ) : nuP N k σ ≤ ((N : ℝ) - 1 - k) / 2 := by
  have hc := coef_pos hk hσ.le
  have h1 := coefD_le N k hk hσ.le
  have hr1 : coefD N k σ / coef N k σ ≤ (N : ℝ) - 1 - k := by
    rw [div_le_iff₀ hc]; linarith
  unfold nuP
  linarith

/-- Gershgorin for a symmetric kernel: `Σ x_p x_q R_pq ≥ −Σ_p x_p² Σ_q |R_pq|`. -/
lemma gersh {N : ℕ} (R : Fin N → Fin N → ℝ) (hR : ∀ p q, R p q = R q p) (x : Fin N → ℝ) :
    -(∑ p, x p ^ 2 * ∑ q, |R p q|) ≤ ∑ p, ∑ q, x p * x q * R p q := by
  have ht : ∀ p q, -((x p ^ 2 * |R p q| + x q ^ 2 * |R p q|) / 2) ≤ x p * x q * R p q := by
    intro p q
    have h1 : -(|x p * x q| * |R p q|) ≤ x p * x q * R p q := by
      rw [← abs_mul]; exact neg_abs_le _
    have h2 : |x p * x q| ≤ (x p ^ 2 + x q ^ 2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|x p| - |x q|), sq_abs (x p), sq_abs (x q)]
    nlinarith [abs_nonneg (R p q)]
  have hsum := Finset.sum_le_sum (fun p (_ : p ∈ (univ : Finset (Fin N))) =>
    Finset.sum_le_sum (fun q (_ : q ∈ (univ : Finset (Fin N))) => ht p q))
  have e2 : ∑ p : Fin N, ∑ q : Fin N, x q ^ 2 * |R p q| = ∑ p : Fin N, ∑ q : Fin N, x p ^ 2 * |R p q| := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => by rw [hR q p]))
  have e3 : ∑ p : Fin N, ∑ q : Fin N, -((x p ^ 2 * |R p q| + x q ^ 2 * |R p q|) / 2) =
      -(1 / 2) * ∑ p : Fin N, ∑ q : Fin N, x p ^ 2 * |R p q| +
        -(1 / 2) * ∑ p : Fin N, ∑ q : Fin N, x q ^ 2 * |R p q| := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun q _ => by ring)
  have e4 : ∑ p : Fin N, x p ^ 2 * ∑ q, |R p q| = ∑ p : Fin N, ∑ q : Fin N, x p ^ 2 * |R p q| :=
    Finset.sum_congr rfl (fun p _ => Finset.mul_sum _ _ _)
  rw [e3, e2] at hsum
  rw [e4]
  linarith

/-- The ℚ row quantity checked by the kernel. -/
def rowQ (N : ℕ) (A0 Ub : ℕ → ℚ) (L : Fin N → Fin N → ℚ) (D : Fin N → ℚ) (ε : ℚ) (p : Fin N) : ℚ :=
  ∑ q : Fin N, |A0 (dd p.1 q.1) - (if p = q then ε else 0) - ∑ i, L p i * D i * L q i| +
    ∑ q : Fin N, (Ub (dd p.1 q.1) - A0 (dd p.1 q.1))

/-- One grid-point check (decidable over ℚ). -/
def CheckPt (N : ℕ) (A0 Ub : ℕ → ℚ) (L : Fin N → Fin N → ℚ) (D : Fin N → ℚ) (ε : ℚ) : Prop :=
  (∀ i, 0 ≤ D i) ∧ ∀ p, rowQ N A0 Ub L D ε p < ε

instance (N : ℕ) (A0 Ub : ℕ → ℚ) (L : Fin N → Fin N → ℚ) (D : Fin N → ℚ) (ε : ℚ) :
    Decidable (CheckPt N A0 Ub L D ε) :=
  inferInstanceAs (Decidable ((∀ i, 0 ≤ D i) ∧ ∀ p, rowQ N A0 Ub L D ε p < ε))

lemma cover (g : ℕ → ℝ) (n : ℕ) (σ : ℝ) (h0 : g 0 ≤ σ) :
    g n ≤ σ ∨ ∃ i, i < n ∧ g i ≤ σ ∧ σ ≤ g (i + 1) := by
  induction n with
  | zero => exact Or.inl h0
  | succ n ih =>
    rcases ih with h | ⟨i, hi, h1, h2⟩
    · rcases le_or_gt (g (n + 1)) σ with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨n, Nat.lt_succ_self n, h, h'.le⟩
    · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩

end WDB234P

namespace WDB234P

open Finset Real WDB234A WDB234Y WDB234LR


/-- `2^{s(m−k)}·Q_k(P/2^s)` as a natural number. -/
def CZ (N k P s : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (N - k), (N - 1).choose q * (N - 1).choose (k + q) * P ^ (N - 1 - k - q) * 2 ^ (s * q)

/-- `2^{s(m−k)}·σQ_k'(σ)` at `σ = P/2^s`. -/
def DZ (N k P s : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (N - k), (N - 1).choose q * (N - 1).choose (k + q) * (N - 1 - k - q) *
    P ^ (N - 1 - k - q) * 2 ^ (s * q)

lemma two_pow_split (s n q : ℕ) : (2 : ℝ) ^ (s * (n + q)) = 2 ^ (s * n) * 2 ^ (s * q) := by
  rw [← pow_add, Nat.mul_add]

lemma coef_dyadic {N k : ℕ} (hk : k < N) (P s : ℕ) :
    coef N k ((P : ℝ) / 2 ^ s) = (CZ N k P s : ℝ) / 2 ^ (s * (N - 1 - k)) := by
  unfold coef CZ
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  rw [Finset.mem_range] at hq
  have hsplit : N - 1 - k = (N - 1 - k - q) + q := by omega
  rw [hsplit, two_pow_split, div_pow, ← pow_mul, show N - 1 - k - q + q - q = N - 1 - k - q by omega]
  have h1 : (2 : ℝ) ^ (s * (N - 1 - k - q)) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ (s * q) ≠ 0 := by positivity
  first | (field_simp; done) | (field_simp; ring)

lemma coefD_dyadic {N k : ℕ} (hk : k < N) (P s : ℕ) :
    coefD N k ((P : ℝ) / 2 ^ s) = (DZ N k P s : ℝ) / 2 ^ (s * (N - 1 - k)) := by
  unfold coefD DZ
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  rw [Finset.mem_range] at hq
  have hsplit : N - 1 - k = (N - 1 - k - q) + q := by omega
  rw [hsplit, two_pow_split, div_pow, ← pow_mul, show N - 1 - k - q + q - q = N - 1 - k - q by omega]
  have h1 : (2 : ℝ) ^ (s * (N - 1 - k - q)) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ (s * q) ≠ 0 := by positivity
  first | (field_simp; done) | (field_simp; ring)

lemma CZ_pos {N k : ℕ} (hk : k < N) {P : ℕ} (hP : 0 < P) (s : ℕ) : (0 : ℝ) < CZ N k P s := by
  have h := coef_pos hk (show (0 : ℝ) ≤ (P : ℝ) / 2 ^ s by positivity)
  rw [coef_dyadic hk] at h
  have hT : (0 : ℝ) < 2 ^ (s * (N - 1 - k)) := by positivity
  exact (div_pos_iff_of_pos_right hT).mp h

lemma pent_dyadic {N k : ℕ} (hk0 : k ≠ 0) (hk : k < N) {P : ℕ} (hP : 0 < P) (s : ℕ) :
    pent N ((P : ℝ) / 2 ^ s) k =
      (((k : ℝ) - ((N : ℝ) - 1)) * (CZ N k P s : ℝ) + 2 * (DZ N k P s : ℝ)) / (2 * (CZ N k P s : ℝ)) := by
  unfold pent
  rw [if_neg hk0]
  unfold nuP
  rw [coef_dyadic hk, coefD_dyadic hk]
  have hC := CZ_pos hk hP s
  have hT : (2 : ℝ) ^ (s * (N - 1 - k)) ≠ 0 := by positivity
  have hC' : (CZ N k P s : ℝ) ≠ 0 := hC.ne'
  first | (field_simp; done) | (field_simp; ring)

/-- Integer bound check at a grid point: `lo_k/2^F ≤ pent(P/2^s)_k ≤ hi_k/2^F` for all `k < N`. -/
def BndOK (N P s F : ℕ) (lo hi : List ℤ) : Prop :=
  (2 * lo.getD 0 0 ≤ ((N : ℤ) - 1) * 2 ^ F ∧ ((N : ℤ) - 1) * 2 ^ F ≤ 2 * hi.getD 0 0) ∧
  ∀ k : Fin N, k.1 ≠ 0 →
    2 * lo.getD k.1 0 * (CZ N k.1 P s : ℤ) ≤ (((k.1 : ℤ) - ((N : ℤ) - 1)) * (CZ N k.1 P s : ℤ) +
        2 * (DZ N k.1 P s : ℤ)) * 2 ^ F ∧
      (((k.1 : ℤ) - ((N : ℤ) - 1)) * (CZ N k.1 P s : ℤ) + 2 * (DZ N k.1 P s : ℤ)) * 2 ^ F ≤
        2 * hi.getD k.1 0 * (CZ N k.1 P s : ℤ)

instance (N P s F : ℕ) (lo hi : List ℤ) : Decidable (BndOK N P s F lo hi) :=
  inferInstanceAs (Decidable (_ ∧ ∀ k : Fin N, _))

lemma bnd_sound {N P s F : ℕ} {lo hi : List ℤ} (hP : 0 < P) (h : BndOK N P s F lo hi) (k : ℕ) (hk : k < N) :
    ((lo.getD k 0 : ℤ) : ℝ) / 2 ^ F ≤ pent N ((P : ℝ) / 2 ^ s) k ∧
      pent N ((P : ℝ) / 2 ^ s) k ≤ ((hi.getD k 0 : ℤ) : ℝ) / 2 ^ F := by
  have hF : (0 : ℝ) < 2 ^ F := by positivity
  by_cases h0 : k = 0
  · subst h0
    obtain ⟨h1, h2⟩ := h.1
    have h1' : (2 * ((lo.getD 0 0 : ℤ) : ℝ)) ≤ ((N : ℝ) - 1) * 2 ^ F := by exact_mod_cast h1
    have h2' : ((N : ℝ) - 1) * 2 ^ F ≤ 2 * ((hi.getD 0 0 : ℤ) : ℝ) := by exact_mod_cast h2
    unfold pent
    rw [if_pos rfl]
    constructor
    · rw [div_le_div_iff₀ hF (by norm_num)]; linarith
    · rw [div_le_div_iff₀ (by norm_num) hF]; linarith
  · have hk' : 2 * lo.getD k 0 * (CZ N k P s : ℤ) ≤ (((k : ℤ) - ((N : ℤ) - 1)) * (CZ N k P s : ℤ) +
          2 * (DZ N k P s : ℤ)) * 2 ^ F ∧
        (((k : ℤ) - ((N : ℤ) - 1)) * (CZ N k P s : ℤ) + 2 * (DZ N k P s : ℤ)) * 2 ^ F ≤
          2 * hi.getD k 0 * (CZ N k P s : ℤ) := h.2 ⟨k, hk⟩ h0
    obtain ⟨h1, h2⟩ := hk'
    have hC := CZ_pos hk hP s
    rw [pent_dyadic h0 hk hP s]
    have h1' : 2 * ((lo.getD k 0 : ℤ) : ℝ) * (CZ N k P s : ℝ) ≤
        (((k : ℝ) - ((N : ℝ) - 1)) * (CZ N k P s : ℝ) + 2 * (DZ N k P s : ℝ)) * 2 ^ F := by exact_mod_cast h1
    have h2' : (((k : ℝ) - ((N : ℝ) - 1)) * (CZ N k P s : ℝ) + 2 * (DZ N k P s : ℝ)) * 2 ^ F ≤
        2 * ((hi.getD k 0 : ℤ) : ℝ) * (CZ N k P s : ℝ) := by exact_mod_cast h2
    constructor
    · rw [div_le_div_iff₀ hF (by positivity)]; linarith
    · rw [div_le_div_iff₀ (by positivity) hF]; linarith

def LzF {N : ℕ} (Ls : List (List ℤ)) (p i : Fin N) : ℤ := (Ls.getD p.1 []).getD i.1 0

def DzF {N : ℕ} (Ds : List ℤ) (i : Fin N) : ℤ := Ds.getD i.1 0

/-- `(LDLᵀ)_pq` in integers (scale `2^{3F}`). -/
def GZ {N : ℕ} (Ls : List (List ℤ)) (Ds : List ℤ) (p q : Fin N) : ℤ :=
  ∑ i : Fin N, LzF Ls p i * DzF Ds i * LzF Ls q i

/-- Symmetric access (the kernel computes each unordered pair once). -/
def GZs {N : ℕ} (Ls : List (List ℤ)) (Ds : List ℤ) (p q : Fin N) : ℤ :=
  if p.1 ≤ q.1 then GZ Ls Ds p q else GZ Ls Ds q p

/-- Scaled (×2^{3F}) integer row quantity. -/
def rowZ (N F : ℕ) (lo ub : ℕ → ℤ) (Ls : List (List ℤ)) (Ds : List ℤ) (e : ℤ) (p : Fin N) : ℤ :=
  ∑ q : Fin N, |lo (dd p.1 q.1) * 2 ^ (2 * F) - (if p = q then e * 2 ^ (2 * F) else 0) - GZs Ls Ds p q| +
    ∑ q : Fin N, (ub (dd p.1 q.1) * 2 ^ (2 * F) - lo (dd p.1 q.1) * 2 ^ (2 * F))

def CheckZ (N F : ℕ) (lo ub : ℕ → ℤ) (Ls : List (List ℤ)) (Ds : List ℤ) (e : ℤ) : Prop :=
  (∀ i : Fin N, 0 ≤ DzF Ds i) ∧ ∀ p : Fin N, rowZ N F lo ub Ls Ds e p < e * 2 ^ (2 * F)

instance (N F : ℕ) (lo ub : ℕ → ℤ) (Ls : List (List ℤ)) (Ds : List ℤ) (e : ℤ) :
    Decidable (CheckZ N F lo ub Ls Ds e) :=
  inferInstanceAs (Decidable ((∀ i : Fin N, 0 ≤ DzF Ds i) ∧ ∀ p : Fin N, rowZ N F lo ub Ls Ds e p < e * 2 ^ (2 * F)))

/-- Tail symbol `Uinf` scaled by `2^F` (`F ≥ 1`): `(m−k)·2^{F−1}` (`k ≥ 1`), `m·2^{F−1}` (`k = 0`). -/
def UinfZ (N F : ℕ) (k : ℕ) : ℤ :=
  if k = 0 then ((N : ℤ) - 1) * 2 ^ (F - 1) else ((N : ℤ) - 1 - k) * 2 ^ (F - 1)

lemma pent_le_UinfZ {N F k : ℕ} (hF : 1 ≤ F) (hk : k < N) {σ : ℝ} (hσ : 0 < σ) :
    pent N σ k ≤ ((UinfZ N F k : ℤ) : ℝ) / 2 ^ F := by
  have hF2 : (2 : ℝ) ^ F = 2 * 2 ^ (F - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : (0 : ℝ) < 2 ^ (F - 1) := by positivity
  unfold UinfZ pent
  by_cases h0 : k = 0
  · rw [if_pos h0, if_pos h0]
    have e : ((((N : ℤ) - 1) * 2 ^ (F - 1) : ℤ) : ℝ) / 2 ^ F = ((N : ℝ) - 1) / 2 := by
      rw [hF2]; push_cast; first | (field_simp; done) | (field_simp; ring)
    rw [e]
  · rw [if_neg h0, if_neg h0]
    have h := nuP_le_top hk hσ
    have e : ((((N : ℤ) - 1 - k) * 2 ^ (F - 1) : ℤ) : ℝ) / 2 ^ F = ((N : ℝ) - 1 - k) / 2 := by
      rw [hF2]; push_cast; first | (field_simp; done) | (field_simp; ring)
    rw [e]
    exact h

def UbZAt (N F : ℕ) (grid : List ℕ) (his : List (List ℤ)) (i : ℕ) : ℕ → ℤ :=
  if i + 1 < grid.length then (fun k => (his.getD (i + 1) []).getD k 0) else UinfZ N F

end WDB234P

namespace WDB234LV

open Finset

def dd (p q : ℕ) : ℕ := (p - q) + (q - p)

lemma dd_comm (p q : ℕ) : dd p q = dd q p := by unfold dd; omega

/-- `(T_{n+1} v)_k`. -/
noncomputable def tv (C : ℕ → ℝ) (n : ℕ) (v : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ range (n + 1), C (dd k i) * v i

/-- Quadratic form on the first `n+1` coordinates. -/
noncomputable def Qf (C : ℕ → ℝ) (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ p ∈ range (n + 1), ∑ q ∈ range (n + 1), x p * x q * C (dd p q)

/-- Hypotheses on real sequences `Dp j = Δ_{j−1}`, `D j = Δ_j`, `A j i`, `B j` (the casted integer recursion). -/
structure LevRel (C : ℕ → ℝ) (m : ℕ) (Dp D : ℕ → ℝ) (A : ℕ → ℕ → ℝ) (B : ℕ → ℝ) : Prop where
  A0 : ∀ i, A 0 i = if i = 0 then 1 else 0
  D0 : D 0 = C 0
  Dp0 : Dp 0 = 1
  hB : ∀ j, j < m → B j = ∑ i ∈ range (j + 1), A j i * C (j + 1 - i)
  hDp : ∀ j, j < m → Dp (j + 1) = D j
  hD : ∀ j, j < m → Dp j * D (j + 1) = D j * D j - B j * B j
  hA : ∀ j, j < m → ∀ i, Dp j * A (j + 1) i =
    if i ≤ j + 1 then D j * (if i ≤ j then A j i else 0) - B j * (if 1 ≤ i then A j (j + 1 - i) else 0) else 0
  pos : ∀ j, j ≤ m → 0 < D j

lemma LevRel.Dp_pos {C : ℕ → ℝ} {m : ℕ} {Dp D : ℕ → ℝ} {A : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (h : LevRel C m Dp D A B) : ∀ j, j ≤ m → 0 < Dp j := by
  intro j hj
  rcases j with _ | j
  · rw [h.Dp0]; norm_num
  · rw [h.hDp j (by omega)]; exact h.pos j (by omega)

lemma LevRel.lead {C : ℕ → ℝ} {m : ℕ} {Dp D : ℕ → ℝ} {A : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (h : LevRel C m Dp D A B) : ∀ j, j ≤ m → A j 0 = Dp j := by
  intro j
  induction j with
  | zero => intro _; rw [h.A0, if_pos rfl, h.Dp0]
  | succ j ih =>
    intro hj
    have e := h.hA j (by omega) 0
    rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), ih (by omega), mul_zero, sub_zero] at e
    have hp := h.Dp_pos j (by omega)
    rw [h.hDp j (by omega)]
    have e2 : Dp j * A (j + 1) 0 = Dp j * D j := by rw [e]; ring
    exact mul_left_cancel₀ hp.ne' e2

/-- Reflection of a sum over `range (n+1)`. -/
lemma sum_reflect (n : ℕ) (f : ℕ → ℝ) : ∑ i ∈ range (n + 1), f (n - i) = ∑ i ∈ range (n + 1), f i := by
  have := Finset.sum_range_reflect f (n + 1)
  simpa using this

lemma dd_reflect {n k i : ℕ} (hk : k ≤ n) (hi : i ≤ n) : dd k (n - i) = dd (n - k) i := by
  unfold dd; omega

/-- Forward Yule–Walker: `(T_{j+1} A_j)_k = Δ_j δ_{k0}` for `k ≤ j`. -/
lemma LevRel.yw {C : ℕ → ℝ} {m : ℕ} {Dp D : ℕ → ℝ} {A : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (h : LevRel C m Dp D A B) : ∀ j, j ≤ m → ∀ k, k ≤ j → tv C j (A j) k = if k = 0 then D j else 0 := by
  intro j
  induction j with
  | zero =>
    intro _ k hk
    have hk0 : k = 0 := by omega
    subst hk0
    unfold tv
    rw [Finset.sum_range_one, h.A0, if_pos rfl, if_pos rfl, h.D0]
    simp [dd]
  | succ j ih =>
    intro hj k hk
    have hjm : j < m := by omega
    have hp := h.Dp_pos j (by omega)
    -- S1: the [A;0] part, S2: the [0; rev A] part
    have hS1 : ∑ i ∈ range (j + 2), C (dd k i) * (if i ≤ j then A j i else 0) =
        if k ≤ j then (if k = 0 then D j else 0) else B j := by
      rw [Finset.sum_range_succ, if_neg (by omega), mul_zero, add_zero]
      have e : ∑ i ∈ range (j + 1), C (dd k i) * (if i ≤ j then A j i else 0) = tv C j (A j) k := by
        unfold tv
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [if_pos (by simp at hi; omega)]
      rw [e]
      by_cases hkj : k ≤ j
      · rw [if_pos hkj]; exact ih (by omega) k hkj
      · rw [if_neg hkj]
        have hk' : k = j + 1 := by omega
        subst hk'
        unfold tv
        rw [h.hB j hjm]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hi' : i ≤ j := by simp at hi; omega
        rw [show dd (j + 1) i = j + 1 - i by unfold dd; omega]
        ring
    have hS2 : ∑ i ∈ range (j + 2), C (dd k i) * (if 1 ≤ i then A j (j + 1 - i) else 0) =
        if k = 0 then B j else (if k = j + 1 then D j else 0) := by
      have e1 := sum_reflect (j + 1) (fun i => C (dd k i) * (if 1 ≤ i then A j (j + 1 - i) else 0))
      beta_reduce at e1
      rw [← e1, Finset.sum_range_succ, if_neg (by omega), mul_zero, add_zero]
      have e2 : ∀ i ∈ range (j + 1), C (dd k (j + 1 - i)) * (if 1 ≤ j + 1 - i then A j (j + 1 - (j + 1 - i)) else 0) =
          C (dd k (j + 1 - i)) * A j i := by
        intro i hi
        have hi' : i ≤ j := by simp at hi; omega
        rw [if_pos (by omega), show j + 1 - (j + 1 - i) = i by omega]
      rw [Finset.sum_congr rfl e2]
      by_cases hk0 : k = 0
      · subst hk0
        rw [if_pos rfl, h.hB j hjm]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [show dd 0 (j + 1 - i) = j + 1 - i by unfold dd; omega]
        ring
      · rw [if_neg hk0]
        have e3 : ∀ i ∈ range (j + 1), C (dd k (j + 1 - i)) * A j i = C (dd (j + 1 - k) i) * A j i := by
          intro i hi
          have hi' : i ≤ j := by simp at hi; omega
          rw [dd_reflect (n := j + 1) (by omega) (by omega)]
        rw [Finset.sum_congr rfl e3]
        have := ih (by omega) (j + 1 - k) (by omega)
        unfold tv at this
        rw [this]
        by_cases hkj : k = j + 1
        · rw [if_pos (by omega), if_pos hkj]
        · rw [if_neg (by omega), if_neg hkj]
    -- combine
    have key : Dp j * tv C (j + 1) (A (j + 1)) k =
        D j * (if k ≤ j then (if k = 0 then D j else 0) else B j) -
          B j * (if k = 0 then B j else (if k = j + 1 then D j else 0)) := by
      rw [← hS1, ← hS2]
      unfold tv
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have e := h.hA j hjm i
      have hi' : i ≤ j + 1 := by simp at hi; omega
      rw [if_pos hi'] at e
      calc Dp j * (C (dd k i) * A (j + 1) i) = C (dd k i) * (Dp j * A (j + 1) i) := by ring
        _ = _ := by rw [e]; ring
    have hk2 : Dp j * tv C (j + 1) (A (j + 1)) k = Dp j * (if k = 0 then D (j + 1) else 0) := by
      rw [key]
      by_cases hk0 : k = 0
      · subst hk0
        rw [if_pos (by omega), if_pos rfl, if_pos rfl, if_pos rfl, h.hD j hjm]
      · rw [if_neg hk0, if_neg hk0, if_neg hk0, mul_zero]
        by_cases hkj : k ≤ j
        · rw [if_pos hkj, if_neg (by omega)]; ring
        · rw [if_neg hkj, if_pos (by omega)]; ring
    exact mul_left_cancel₀ hp.ne' hk2

/-- Backward Yule–Walker for `b_n(i) = A_n(n − i)`. -/
lemma LevRel.yw_back {C : ℕ → ℝ} {m : ℕ} {Dp D : ℕ → ℝ} {A : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (h : LevRel C m Dp D A B) (n : ℕ) (hn : n ≤ m) (k : ℕ) (hk : k ≤ n) :
    tv C n (fun i => A n (n - i)) k = if k = n then D n else 0 := by
  unfold tv
  have e1 := sum_reflect n (fun i => C (dd k i) * A n (n - i))
  beta_reduce at e1
  rw [← e1]
  have e2 : ∀ i ∈ range (n + 1), C (dd k (n - i)) * A n (n - (n - i)) = C (dd (n - k) i) * A n i := by
    intro i hi
    have hi' : i ≤ n := by simp at hi; omega
    rw [show n - (n - i) = i by omega, dd_reflect hk hi']
  rw [Finset.sum_congr rfl e2]
  have := h.yw n hn (n - k) (by omega)
  unfold tv at this
  rw [this]
  by_cases hkn : k = n
  · rw [if_pos (by omega), if_pos hkn]
  · rw [if_neg (by omega), if_neg hkn]

/-- **Levinson ⇒ PSD**: `Q_n(x) ≥ 0` for every `n ≤ m`. -/
theorem LevRel.psd {C : ℕ → ℝ} {m : ℕ} {Dp D : ℕ → ℝ} {A : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (h : LevRel C m Dp D A B) : ∀ n, n ≤ m → ∀ x : ℕ → ℝ, 0 ≤ Qf C n x := by
  intro n
  induction n with
  | zero =>
    intro _ x
    unfold Qf
    simp only [Nat.zero_add, Finset.sum_range_one]
    have : C (dd 0 0) = D 0 := by rw [h.D0]; simp [dd]
    rw [this]
    exact mul_nonneg (mul_self_nonneg _) (h.pos 0 (by omega)).le
  | succ n ih =>
    intro hn x
    have hDn := h.pos n (by omega)
    have hDn1 := h.pos (n + 1) hn
    set b : ℕ → ℝ := fun i => A (n + 1) (n + 1 - i) with hb
    have hbl : b (n + 1) = D n := by
      simp only [hb, Nat.sub_self]
      rw [h.lead (n + 1) hn, h.hDp n (by omega)]
    have htb : ∀ p, p ≤ n + 1 → tv C (n + 1) b p = if p = n + 1 then D (n + 1) else 0 :=
      fun p hp => h.yw_back (n + 1) hn p hp
    set t : ℝ := x (n + 1) / D n with ht
    set z : ℕ → ℝ := fun i => x i - t * b i with hzdef
    have hx : ∀ i, x i = t * b i + z i := by intro i; simp only [hzdef]; ring
    have hz : z (n + 1) = 0 := by
      simp only [hzdef, hbl, ht]; field_simp; ring
    have last : ∀ g : ℕ → ℝ, ∑ p ∈ range (n + 2), g p * (if p = n + 1 then D (n + 1) else 0) = g (n + 1) * D (n + 1) := by
      intro g
      rw [Finset.sum_eq_single (n + 1)]
      · rw [if_pos rfl]
      · intro p _ hp; rw [if_neg hp, mul_zero]
      · intro hh; exact absurd (Finset.mem_range.mpr (by omega)) hh
    have hTb : ∀ g : ℕ → ℝ, ∑ p ∈ range (n + 2), g p * tv C (n + 1) b p = g (n + 1) * D (n + 1) := by
      intro g
      rw [← last g]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      rw [htb p (by simp at hp; omega)]
    have hQb : Qf C (n + 1) b = D n * D (n + 1) := by
      unfold Qf
      have e : ∀ p ∈ range (n + 1 + 1), ∑ q ∈ range (n + 1 + 1), b p * b q * C (dd p q) = b p * tv C (n + 1) b p := by
        intro p _
        unfold tv
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun q _ => by ring)
      rw [Finset.sum_congr rfl e, hTb b, hbl]
    have hX1 : ∑ p ∈ range (n + 1 + 1), ∑ q ∈ range (n + 1 + 1), b p * z q * C (dd p q) = 0 := by
      rw [Finset.sum_comm]
      have e : ∀ q ∈ range (n + 1 + 1), ∑ p ∈ range (n + 1 + 1), b p * z q * C (dd p q) = z q * tv C (n + 1) b q := by
        intro q _
        unfold tv
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by rw [dd_comm]; ring)
      rw [Finset.sum_congr rfl e, hTb z, hz, zero_mul]
    have hX2 : ∑ p ∈ range (n + 1 + 1), ∑ q ∈ range (n + 1 + 1), z p * b q * C (dd p q) = 0 := by
      have e : ∀ p ∈ range (n + 1 + 1), ∑ q ∈ range (n + 1 + 1), z p * b q * C (dd p q) = z p * tv C (n + 1) b p := by
        intro p _
        unfold tv
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun q _ => by ring)
      rw [Finset.sum_congr rfl e, hTb z, hz, zero_mul]
    have hQz : Qf C (n + 1) z = Qf C n z := by
      unfold Qf
      rw [Finset.sum_range_succ]
      have e0 : ∑ q ∈ range (n + 1 + 1), z (n + 1) * z q * C (dd (n + 1) q) = 0 := by
        rw [hz]; simp
      rw [e0, add_zero]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.sum_range_succ, hz, mul_zero, zero_mul, add_zero]
    have expand : Qf C (n + 1) x = t ^ 2 * Qf C (n + 1) b +
        t * ∑ p ∈ range (n + 1 + 1), ∑ q ∈ range (n + 1 + 1), b p * z q * C (dd p q) +
        t * ∑ p ∈ range (n + 1 + 1), ∑ q ∈ range (n + 1 + 1), z p * b q * C (dd p q) + Qf C (n + 1) z := by
      unfold Qf
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [hx p, hx q]
      ring
    rw [expand, hQb, hX1, hX2, hQz, mul_zero, add_zero, add_zero]
    have h1 := ih (by omega) z
    have h2 : 0 ≤ t ^ 2 * (D n * D (n + 1)) := mul_nonneg (sq_nonneg _) (mul_pos hDn hDn1).le
    linarith

def levB (C : ℕ → ℤ) (A : ℕ → ℤ) (j : ℕ) : ℤ := ∑ i ∈ range (j + 1), A i * C (j + 1 - i)

def levNumA (C : ℕ → ℤ) (D : ℤ) (A : ℕ → ℤ) (j i : ℕ) : ℤ :=
  if i ≤ j + 1 then D * (if i ≤ j then A i else 0) - levB C A j * (if 1 ≤ i then A (j + 1 - i) else 0) else 0

/-- State `(Δ_{j−1}, Δ_j, A_j)` of the fraction-free Levinson recursion. -/
def levS (C : ℕ → ℤ) : ℕ → ℤ × ℤ × (ℕ → ℤ)
  | 0 => (1, C 0, fun i => if i = 0 then 1 else 0)
  | j + 1 =>
    let s := levS C j
    (s.2.1, (s.2.1 * s.2.1 - levB C s.2.2 j * levB C s.2.2 j) / s.1, fun i => levNumA C s.2.1 s.2.2 j i / s.1)

/-- Decidable Levinson check of order `m` (exact divisions + positive `Δ_0..Δ_m`). -/
def LevOK (C : ℕ → ℤ) (m : ℕ) : Prop :=
  (∀ j : Fin m, (levS C j.1).1 ∣ ((levS C j.1).2.1 * (levS C j.1).2.1 -
      levB C (levS C j.1).2.2 j.1 * levB C (levS C j.1).2.2 j.1) ∧
    ∀ i : Fin (j.1 + 2), (levS C j.1).1 ∣ levNumA C (levS C j.1).2.1 (levS C j.1).2.2 j.1 i.1) ∧
  ∀ j : Fin (m + 1), 0 < (levS C j.1).2.1

instance (C : ℕ → ℤ) (m : ℕ) : Decidable (LevOK C m) :=
  inferInstanceAs (Decidable ((∀ j : Fin m, (levS C j.1).1 ∣ ((levS C j.1).2.1 * (levS C j.1).2.1 -
      levB C (levS C j.1).2.2 j.1 * levB C (levS C j.1).2.2 j.1) ∧
    ∀ i : Fin (j.1 + 2), (levS C j.1).1 ∣ levNumA C (levS C j.1).2.1 (levS C j.1).2.2 j.1 i.1) ∧
  ∀ j : Fin (m + 1), 0 < (levS C j.1).2.1))

lemma levS_succ (C : ℕ → ℤ) (j : ℕ) : levS C (j + 1) =
    ((levS C j).2.1, ((levS C j).2.1 * (levS C j).2.1 - levB C (levS C j).2.2 j * levB C (levS C j).2.2 j) / (levS C j).1,
      fun i => levNumA C (levS C j).2.1 (levS C j).2.2 j i / (levS C j).1) := rfl

/-- **The integer check gives the real Levinson relations.** -/
theorem levRel_of_ok {C : ℕ → ℤ} {m : ℕ} (h : LevOK C m) :
    LevRel (fun k => (C k : ℝ)) m (fun j => ((levS C j).1 : ℝ)) (fun j => ((levS C j).2.1 : ℝ))
      (fun j i => ((levS C j).2.2 i : ℝ)) (fun j => (levB C (levS C j).2.2 j : ℝ)) where
  A0 := by
    intro i
    show (((if i = 0 then (1 : ℤ) else 0) : ℤ) : ℝ) = if i = 0 then 1 else 0
    split_ifs <;> simp
  D0 := rfl
  Dp0 := by show ((1 : ℤ) : ℝ) = 1; simp
  hB := by
    intro j _
    simp only [levB, Int.cast_sum, Int.cast_mul]
  hDp := by
    intro j _
    rw [levS_succ]
  hD := by
    intro j hj
    have hdiv := (h.1 ⟨j, hj⟩).1
    simp only at hdiv
    rw [levS_succ]
    simp only
    rw [← Int.cast_mul, Int.mul_ediv_cancel' hdiv]
    push_cast
    ring
  hA := by
    intro j hj i
    rw [levS_succ]
    simp only
    by_cases hi : i ≤ j + 1
    · have hdiv := (h.1 ⟨j, hj⟩).2 ⟨i, (show i < j + 2 by omega)⟩
      simp only at hdiv
      rw [← Int.cast_mul, Int.mul_ediv_cancel' hdiv]
      unfold levNumA
      rw [if_pos hi, if_pos hi]
      push_cast
      split_ifs <;> simp
    · unfold levNumA
      rw [if_neg hi, if_neg hi]
      simp
  pos := by
    intro j hj
    have := h.2 ⟨j, by omega⟩
    simp only at this
    exact_mod_cast this

/-- **Integer Levinson check ⇒ Toeplitz form ≥ 0** (order `m`, symbol cast to ℝ). -/
theorem qform_nonneg_of_levOK {C : ℕ → ℤ} {m : ℕ} (h : LevOK C m) (x : ℕ → ℝ) :
    0 ≤ ∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1), x p * x q * (C (dd p q) : ℝ) :=
  (levRel_of_ok h).psd m le_rfl x

end WDB234LV

namespace WDB234LV

open Finset

/-- List access as a function. -/
def lget (l : List ℤ) (t : ℕ) : ℤ := l.getD t 0

/-- One Levinson step on a list-valued state `(Δ_{j−1}, Δ_j, [A_j(0), …, A_j(j)])`. -/
def levStep (C : ℕ → ℤ) (j : ℕ) (s : ℤ × ℤ × List ℤ) : ℤ × ℤ × List ℤ :=
  (s.2.1, (s.2.1 * s.2.1 - levB C (lget s.2.2) j * levB C (lget s.2.2) j) / s.1,
    (List.range (j + 2)).map (fun i => levNumA C s.2.1 (lget s.2.2) j i / s.1))

/-- Exact-division conditions at step `j`. -/
def levCond (C : ℕ → ℤ) (j : ℕ) (s : ℤ × ℤ × List ℤ) : Bool :=
  decide (s.1 ∣ (s.2.1 * s.2.1 - levB C (lget s.2.2) j * levB C (lget s.2.2) j)) &&
    (List.range (j + 2)).all (fun i => decide (s.1 ∣ levNumA C s.2.1 (lget s.2.2) j i))

/-- One pass over the recursion (`n` remaining steps, current index `j`). -/
def levGo (C : ℕ → ℤ) : ℕ → ℕ → ℤ × ℤ × List ℤ → Bool
  | _, 0, s => decide (0 < s.2.1)
  | j, n + 1, s => decide (0 < s.2.1) && (levCond C j s && levGo C (j + 1) n (levStep C j s))

/-- **Kernel-friendly Levinson check** of order `m`. -/
def levOKb (C : ℕ → ℤ) (m : ℕ) : Bool := levGo C 0 m (1, C 0, [1])

/-- The list state represents `levS C j`. -/
def Rep (C : ℕ → ℤ) (j : ℕ) (s : ℤ × ℤ × List ℤ) : Prop :=
  s.1 = (levS C j).1 ∧ s.2.1 = (levS C j).2.1 ∧ lget s.2.2 = (levS C j).2.2

lemma getD_map_range (f : ℕ → ℤ) (n t : ℕ) :
    ((List.range n).map f).getD t 0 = if t < n then f t else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : t < n
  · rw [List.getElem?_range h, if_pos h]
    rfl
  · rw [List.getElem?_eq_none (by simpa using h), if_neg h]
    rfl

lemma rep_zero (C : ℕ → ℤ) : Rep C 0 (1, C 0, [1]) := by
  refine ⟨rfl, rfl, ?_⟩
  funext t
  show [(1 : ℤ)].getD t 0 = (if t = 0 then 1 else 0)
  cases t with
  | zero => simp
  | succ n => simp

end WDB234LV

namespace WDB234LV

open Finset

/-- `Σ a_i c_i` over the common prefix. -/
def ldot : List ℤ → List ℤ → ℤ
  | a :: as, c :: cs => a * c + ldot as cs
  | _, _ => 0

/-- `Σ_{i ≤ j} A_j(i)·C(j+1−i)` with `R = [C(j), …, C(1)]` and `c = C(j+1)`. -/
def zB (A R : List ℤ) (c : ℤ) : ℤ := ldot A (c :: R)

/-- Numerators of the next predictor: `D·[A;0] − B·[0;rev A]`. -/
def zV (D B : ℤ) (A : List ℤ) : List ℤ := List.zipWith (fun a r => D * a - B * r) (A ++ [0]) (0 :: A.reverse)

/-- One pass: `n` steps left, state `(Δ_{j−1}, Δ_j, A_j, R_j)`, remaining symbol `cs = [C(j+1), …]`. -/
def levZ : ℕ → ℤ → ℤ → List ℤ → List ℤ → List ℤ → Bool
  | 0, _, D, _, _, _ => decide (0 < D)
  | _ + 1, _, D, _, _, [] => decide (0 < D)
  | n + 1, Dp, D, A, R, c :: cs =>
    decide (0 < D) && (decide (Dp ∣ (D * D - zB A R c * zB A R c)) &&
      ((zV D (zB A R c) A).all (fun v => decide (Dp ∣ v)) &&
        levZ n D ((D * D - zB A R c * zB A R c) / Dp) ((zV D (zB A R c) A).map (fun v => v / Dp)) (c :: R) cs))

lemma getD_ge (l : List ℤ) {t : ℕ} (h : l.length ≤ t) : l.getD t 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

lemma getD_zipWith0 (f : ℤ → ℤ → ℤ) (hf : f 0 0 = 0) :
    ∀ (l1 l2 : List ℤ), l1.length = l2.length → ∀ t, (List.zipWith f l1 l2).getD t 0 = f (l1.getD t 0) (l2.getD t 0)
  | [], [], _, t => by simp [hf]
  | a :: as, b :: bs, _, 0 => by simp
  | a :: as, b :: bs, h, t + 1 => by
    simp only [List.zipWith_cons_cons, List.getD_cons_succ]
    exact getD_zipWith0 f hf as bs (by simpa using h) t
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

lemma getD_map_div (Dp : ℤ) : ∀ (l : List ℤ) (t : ℕ), (l.map (fun v => v / Dp)).getD t 0 = l.getD t 0 / Dp
  | [], t => by simp
  | a :: l, 0 => by simp
  | a :: l, t + 1 => by
    simp only [List.map_cons, List.getD_cons_succ]
    exact getD_map_div Dp l t

lemma getD_append_zero : ∀ (l : List ℤ) (t : ℕ), (l ++ [0]).getD t 0 = l.getD t 0
  | [], 0 => by simp
  | [], t + 1 => by simp
  | a :: l, 0 => by simp
  | a :: l, t + 1 => by
    simp only [List.cons_append, List.getD_cons_succ]
    exact getD_append_zero l t

lemma getD_reverse' (l : List ℤ) {t : ℕ} (h : t < l.length) : l.reverse.getD t 0 = l.getD (l.length - 1 - t) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_reverse h, ← List.getD_eq_getElem?_getD]

lemma zV_getD {D B : ℤ} {A : List ℤ} {j : ℕ} (hlen : A.length = j + 1) (t : ℕ) :
    (zV D B A).getD t 0 =
      if t ≤ j + 1 then D * (if t ≤ j then lget A t else 0) - B * (if 1 ≤ t then lget A (j + 1 - t) else 0) else 0 := by
  unfold zV
  rw [getD_zipWith0 _ (by simp) _ _ (by simp [hlen]), getD_append_zero]
  by_cases ht : t ≤ j + 1
  · rw [if_pos ht]
    have e1 : A.getD t 0 = if t ≤ j then lget A t else 0 := by
      by_cases h2 : t ≤ j
      · rw [if_pos h2]; rfl
      · rw [if_neg h2]; exact getD_ge A (by omega)
    have e2 : (0 :: A.reverse).getD t 0 = if 1 ≤ t then lget A (j + 1 - t) else 0 := by
      cases t with
      | zero => simp
      | succ t' =>
        rw [if_pos (by omega), List.getD_cons_succ, getD_reverse' A (by omega), hlen]
        unfold lget
        congr 1
        omega
    rw [e1, e2]
  · rw [if_neg ht, getD_ge A (by omega)]
    have e2 : (0 :: A.reverse).getD t 0 = 0 := by
      cases t with
      | zero => omega
      | succ t' =>
        rw [List.getD_cons_succ]
        exact getD_ge _ (by simp; omega)
    rw [e2]
    ring

lemma ldot_eq : ∀ (A R : List ℤ), A.length = R.length → ldot A R = ∑ i ∈ range A.length, lget A i * lget R i
  | [], [], _ => by simp [ldot]
  | a :: A, r :: R, h => by
    rw [ldot, ldot_eq A R (by simpa using h), List.length_cons, Finset.sum_range_succ']
    simp only [lget, List.getD_cons_succ, List.getD_cons_zero]
    ring
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

lemma R_succ (C : ℕ → ℤ) (j : ℕ) :
    C (j + 1) :: (List.range j).map (fun i => C (j - i)) = (List.range (j + 1)).map (fun i => C (j + 1 - i)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  have hf : ((fun i => C (j + 1 - i)) ∘ Nat.succ) = (fun i => C (j - i)) := by
    funext i
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.add_sub_add_right]
  rw [hf]
  rfl

lemma zB_eq {C : ℕ → ℤ} {j : ℕ} {A : List ℤ} (hlen : A.length = j + 1) :
    zB A ((List.range j).map (fun i => C (j - i))) (C (j + 1)) = levB C (lget A) j := by
  unfold zB levB
  rw [R_succ, ldot_eq _ _ (by simp [hlen]), hlen]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  unfold lget
  rw [getD_map_range, if_pos hi]

lemma getD_drop' (l : List ℤ) (i t : ℕ) : (l.drop i).getD t 0 = l.getD (i + t) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]

theorem levZ_sound (Cl : List ℤ) : ∀ (n j : ℕ) (Dp D : ℤ) (A R cs : List ℤ),
    Dp = (levS (fun k => Cl.getD k 0) j).1 → D = (levS (fun k => Cl.getD k 0) j).2.1 → A.length = j + 1 →
    lget A = (levS (fun k => Cl.getD k 0) j).2.2 → R = (List.range j).map (fun i => Cl.getD (j - i) 0) →
    cs = Cl.drop (j + 1) → n = cs.length → levZ n Dp D A R cs = true →
    (∀ j', j ≤ j' → j' < j + n →
      ((levS (fun k => Cl.getD k 0) j').1 ∣ ((levS (fun k => Cl.getD k 0) j').2.1 * (levS (fun k => Cl.getD k 0) j').2.1 -
          levB (fun k => Cl.getD k 0) (levS (fun k => Cl.getD k 0) j').2.2 j' *
            levB (fun k => Cl.getD k 0) (levS (fun k => Cl.getD k 0) j').2.2 j') ∧
        ∀ i, i < j' + 2 → (levS (fun k => Cl.getD k 0) j').1 ∣
          levNumA (fun k => Cl.getD k 0) (levS (fun k => Cl.getD k 0) j').2.1 (levS (fun k => Cl.getD k 0) j').2.2 j' i)) ∧
    (∀ j', j ≤ j' → j' ≤ j + n → 0 < (levS (fun k => Cl.getD k 0) j').2.1)
  | 0, j, Dp, D, A, R, cs, _, hD, _, _, _, _, _, h => by
    refine ⟨fun j' h1 h2 => absurd h2 (by omega), fun j' h1 h2 => ?_⟩
    have hj : j' = j := by omega
    subst hj
    simp only [levZ, decide_eq_true_eq] at h
    rw [← hD]
    exact h
  | n + 1, j, Dp, D, A, R, [], _, _, _, _, _, _, hn, _ => by simp at hn
  | n + 1, j, Dp, D, A, R, c :: cs, hDp, hD, hlen, hA, hR, hcs, hn, h => by
    set C : ℕ → ℤ := fun k => Cl.getD k 0 with hC
    have hc : c = C (j + 1) := by
      have := congrArg (fun l : List ℤ => l.getD 0 0) hcs
      simp only [List.getD_cons_zero] at this
      rw [this, getD_drop']
    have hcs' : cs = Cl.drop (j + 2) := by
      have := congrArg List.tail hcs
      simp only [List.tail_cons] at this
      rw [this, List.tail_drop]
    have hR' : R = (List.range j).map (fun i => C (j - i)) := hR
    have hB : zB A R c = levB C (levS C j).2.2 j := by
      rw [hR', hc, zB_eq hlen, hA]
    simp only [levZ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨hpos, hdiv, hall, hgo⟩ := h
    have hV : ∀ t, (zV D (zB A R c) A).getD t 0 = levNumA C (levS C j).2.1 (levS C j).2.2 j t := by
      intro t
      rw [zV_getD hlen, hB, hD, hA]
      unfold levNumA
      rfl
    have hlenV : (zV D (zB A R c) A).length = j + 2 := by
      unfold zV; simp [hlen]
    have ih := levZ_sound Cl n (j + 1) D ((D * D - zB A R c * zB A R c) / Dp) ((zV D (zB A R c) A).map (fun v => v / Dp))
      (c :: R) cs
      (by rw [levS_succ, hD])
      (by rw [levS_succ, hB, hD, hDp])
      (by simp [hlenV])
      (by
        funext t
        show ((zV D (zB A R c) A).map (fun v => v / Dp)).getD t 0 = (levS C (j + 1)).2.2 t
        rw [getD_map_div, hV, levS_succ, hDp])
      (by rw [hR', hc, R_succ])
      hcs'
      (by simpa using hn)
      hgo
    have hcj : ((levS C j).1 ∣ ((levS C j).2.1 * (levS C j).2.1 - levB C (levS C j).2.2 j * levB C (levS C j).2.2 j)) ∧
        ∀ i, i < j + 2 → (levS C j).1 ∣ levNumA C (levS C j).2.1 (levS C j).2.2 j i := by
      refine ⟨?_, fun i hi => ?_⟩
      · rw [← hDp, ← hD, ← hB]; exact hdiv
      · rw [← hDp, ← hV i]
        have hmem : (zV D (zB A R c) A).getD i 0 ∈ zV D (zB A R c) A := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          exact List.getElem_mem _
        exact hall _ hmem
    refine ⟨fun j' h1 h2 => ?_, fun j' h1 h2 => ?_⟩
    · rcases Nat.eq_or_lt_of_le h1 with h | h
      · subst h
        exact hcj
      · exact ih.1 j' (by omega) (by simp at hn; omega)
    · rcases Nat.eq_or_lt_of_le h1 with h | h
      · subst h
        rw [← hD]
        exact hpos
      · exact ih.2 j' (by omega) (by simp at hn; omega)

/-- **Soundness of the O(N²) Levinson check.** -/
theorem levOK_of_levZ {c0 : ℤ} {cs : List ℤ} (h : levZ cs.length 1 c0 [1] [] cs = true) :
    LevOK (fun k => (c0 :: cs).getD k 0) cs.length := by
  have hs := levZ_sound (c0 :: cs) cs.length 0 1 c0 [1] [] cs rfl rfl rfl (rep_zero _).2.2 rfl rfl rfl h
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have hj := j.2
    have := hs.1 j.1 (Nat.zero_le _) (by omega)
    exact ⟨this.1, fun i => this.2 i.1 i.2⟩
  · have hj := j.2
    exact hs.2 j.1 (Nat.zero_le _) (by omega)

/-- `lo − e·δ₀` as a list (kernel input of `levZ`). -/
def shiftE (lo : List ℤ) (e : ℤ) : List ℤ :=
  match lo with
  | [] => [-e]
  | a :: r => (a - e) :: r

lemma shiftE_getD (lo : List ℤ) (e : ℤ) (k : ℕ) : (shiftE lo e).getD k 0 = lo.getD k 0 - if k = 0 then e else 0 := by
  cases lo with
  | nil => cases k <;> simp [shiftE]
  | cons a r => cases k <;> simp [shiftE]

/-- Kernel input form: Levinson check of `lo − e·δ₀` of order `N − 1`. -/
def levZOK (N : ℕ) (lo : List ℤ) (e : ℤ) : Bool :=
  match shiftE lo e with
  | [] => false
  | c0 :: cs => decide (cs.length = N - 1) && levZ cs.length 1 c0 [1] [] cs

theorem levOK_of_levZOK {N : ℕ} {lo : List ℤ} {e : ℤ} (h : levZOK N lo e = true) :
    LevOK (fun k => lo.getD k 0 - if k = 0 then e else 0) (N - 1) := by
  have hf : (fun k => lo.getD k 0 - if k = 0 then e else 0) = (fun k => (shiftE lo e).getD k 0) := by
    funext k; rw [shiftE_getD]
  rw [hf]
  unfold levZOK at h
  revert h
  cases shiftE lo e with
  | nil => intro h; simp at h
  | cons c0 cs =>
    intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [← h.1]
    exact levOK_of_levZ h.2

end WDB234LV

namespace WDB234P

open Finset Real WDB234A WDB234Y WDB234LR

def CheckL (N : ℕ) (lo ub : ℕ → ℤ) (e : ℤ) : Prop :=
  WDB234LV.levOKb (fun k => lo k - if k = 0 then e else 0) (N - 1) = true ∧
    ∀ p : Fin N, ∑ q : Fin N, (ub (dd p.1 q.1) - lo (dd p.1 q.1)) < e

instance (N : ℕ) (lo ub : ℕ → ℤ) (e : ℤ) : Decidable (CheckL N lo ub e) :=
  inferInstanceAs (Decidable (WDB234LV.levOKb (fun k => lo k - if k = 0 then e else 0) (N - 1) = true ∧
    ∀ p : Fin N, ∑ q : Fin N, (ub (dd p.1 q.1) - lo (dd p.1 q.1)) < e))

lemma qf_add {N : ℕ} (A B : ℕ → ℝ) (x : Fin N → ℝ) :
    qf (fun k => A k + B k) x = qf A x + qf B x := by
  unfold qf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun q _ => by ring)

/-- Bridge: the `Fin N` Toeplitz form equals the `range N` form of `WDB234LV` (with `x' i = x ⟨i, _⟩`). -/
lemma qf_eq_range {N : ℕ} (c : ℕ → ℝ) (x : Fin N → ℝ) :
    qf c x = ∑ p ∈ range N, ∑ q ∈ range N,
      (if h : p < N then x ⟨p, h⟩ else 0) * (if h : q < N then x ⟨q, h⟩ else 0) * c (WDB234LV.dd p q) := by
  unfold qf
  rw [← Fin.sum_univ_eq_sum_range (fun p => ∑ q ∈ range N,
      (if h : p < N then x ⟨p, h⟩ else 0) * (if h : q < N then x ⟨q, h⟩ else 0) * c (WDB234LV.dd p q)) N]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Fin.sum_univ_eq_sum_range (fun q => (if h : (p : ℕ) < N then x ⟨p, h⟩ else 0) *
      (if h : q < N then x ⟨q, h⟩ else 0) * c (WDB234LV.dd p q)) N]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [dif_pos p.2, dif_pos q.2]
  rfl

end WDB234P

namespace WDB234P

open Finset Real WDB234A WDB234Y WDB234LR

/-- Gershgorin for a Toeplitz row, O(N) form: `Σ_q f(|p−q|) ≤ f 0 + 2 Σ_{1≤k<N} f k` for `f ≥ 0`. -/
lemma sum_dd_le {N : ℕ} (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (p : Fin N) :
    ∑ q : Fin N, f (dd p.1 q.1) ≤ f 0 + 2 * ∑ k ∈ Finset.Ico 1 N, f k := by
  have hp := p.2
  have hsplit : ∑ q : Fin N, f (dd p.1 q.1) =
      ∑ q ∈ Finset.filter (fun q => q ≤ p.1) (Finset.range N), f (dd p.1 q) +
        ∑ q ∈ Finset.filter (fun q => ¬ q ≤ p.1) (Finset.range N), f (dd p.1 q) := by
    rw [Fin.sum_univ_eq_sum_range (fun q => f (dd p.1 q)) N,
      Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun q => q ≤ p.1) (fun q => f (dd p.1 q))]
  have hinj1 : Set.InjOn (fun q => p.1 - q) ↑(Finset.filter (fun q => q ≤ p.1) (Finset.range N)) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
    have hab' : p.1 - a = p.1 - b := hab
    omega
  have hinj2 : Set.InjOn (fun q => q - p.1) ↑(Finset.filter (fun q => ¬ q ≤ p.1) (Finset.range N)) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
    have hab' : a - p.1 = b - p.1 := hab
    omega
  have h1 : ∑ q ∈ Finset.filter (fun q => q ≤ p.1) (Finset.range N), f (dd p.1 q) ≤ ∑ k ∈ Finset.range N, f k := by
    have e : ∑ q ∈ Finset.filter (fun q => q ≤ p.1) (Finset.range N), f (dd p.1 q) =
        ∑ q ∈ Finset.filter (fun q => q ≤ p.1) (Finset.range N), f ((fun q => p.1 - q) q) := by
      refine Finset.sum_congr rfl (fun q hq => ?_)
      rw [Finset.mem_filter] at hq
      obtain ⟨_, hq2⟩ := hq
      show f (dd p.1 q) = f (p.1 - q)
      unfold dd
      congr 1
      omega
    rw [e, ← Finset.sum_image hinj1]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun i _ _ => hf i)
    rw [Finset.mem_image] at hk
    obtain ⟨q, hq, rfl⟩ := hk
    rw [Finset.mem_filter, Finset.mem_range] at hq
    rw [Finset.mem_range]
    show p.1 - q < N
    omega
  have h2 : ∑ q ∈ Finset.filter (fun q => ¬ q ≤ p.1) (Finset.range N), f (dd p.1 q) ≤ ∑ k ∈ Finset.Ico 1 N, f k := by
    have e : ∑ q ∈ Finset.filter (fun q => ¬ q ≤ p.1) (Finset.range N), f (dd p.1 q) =
        ∑ q ∈ Finset.filter (fun q => ¬ q ≤ p.1) (Finset.range N), f ((fun q => q - p.1) q) := by
      refine Finset.sum_congr rfl (fun q hq => ?_)
      rw [Finset.mem_filter] at hq
      obtain ⟨_, hq2⟩ := hq
      show f (dd p.1 q) = f (q - p.1)
      unfold dd
      congr 1
      omega
    rw [e, ← Finset.sum_image hinj2]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun i _ _ => hf i)
    rw [Finset.mem_image] at hk
    obtain ⟨q, hq, rfl⟩ := hk
    rw [Finset.mem_filter, Finset.mem_range] at hq
    rw [Finset.mem_Ico]
    show 1 ≤ q - p.1 ∧ q - p.1 < N
    omega
  have h3 : ∑ k ∈ Finset.range N, f k = f 0 + ∑ k ∈ Finset.Ico 1 N, f k := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < N by omega)] <;> simp
  have h4 : 0 ≤ ∑ k ∈ Finset.Ico 1 N, f k := Finset.sum_nonneg (fun k _ => hf k)
  rw [hsplit]
  linarith

/-- Midpoint symbol (scaled by 2) as a list. -/
def midL (N : ℕ) (lol : List ℤ) (ub : ℕ → ℤ) : List ℤ := (List.range N).map (fun k => lol.getD k 0 + ub k)

/-- **Optimised Levinson check at a grid interval** (decidable; O(N²) kernel work). -/
def CheckL2 (N : ℕ) (lol : List ℤ) (ub : ℕ → ℤ) (e : ℤ) : Prop :=
  WDB234LV.levZOK N (midL N lol ub) (2 * e) = true ∧
    |ub 0 - lol.getD 0 0| + 2 * ∑ k ∈ Finset.Ico 1 N, |ub k - lol.getD k 0| < 2 * e

instance (N : ℕ) (lol : List ℤ) (ub : ℕ → ℤ) (e : ℤ) : Decidable (CheckL2 N lol ub e) :=
  inferInstanceAs (Decidable (WDB234LV.levZOK N (midL N lol ub) (2 * e) = true ∧
    |ub 0 - lol.getD 0 0| + 2 * ∑ k ∈ Finset.Ico 1 N, |ub k - lol.getD k 0| < 2 * e))

/-- **Optimised Levinson check ⇒ PD on the interval.** -/
theorem checkL2_qf {N F : ℕ} (hN : 1 ≤ N) {lol : List ℤ} {ub : ℕ → ℤ} {e : ℤ} (hc : CheckL2 N lol ub e) (σ : ℝ)
    (hA : ∀ k, k < N → ((lol.getD k 0 : ℤ) : ℝ) / 2 ^ F ≤ pent N σ k ∧ pent N σ k ≤ ((ub k : ℤ) : ℝ) / 2 ^ F) :
    ∀ x : Fin N → ℝ, x ≠ 0 → 0 < qf (pent N σ) x := by
  intro x hx
  obtain ⟨hlev, hrow⟩ := hc
  have hF : (0 : ℝ) < 2 ^ F := by positivity
  set A' : ℕ → ℝ := fun k => 2 * (2 ^ F * pent N σ k) with hA'
  set Cz : ℕ → ℝ := fun k => ((lol.getD k 0 + ub k - if k = 0 then 2 * e else 0 : ℤ) : ℝ) with hCz
  -- (1) Levinson part
  have h1 : 0 ≤ qf Cz x := by
    have h0 : 0 ≤ qf (fun k => (((midL N lol ub).getD k 0 - if k = 0 then 2 * e else 0 : ℤ) : ℝ)) x := by
      rw [qf_eq_range]
      have h := WDB234LV.qform_nonneg_of_levOK (WDB234LV.levOK_of_levZOK hlev) (fun i => if h : i < N then x ⟨i, h⟩ else 0)
      rw [show N - 1 + 1 = N by omega] at h
      exact h
    have hc : qf (fun k => (((midL N lol ub).getD k 0 - if k = 0 then 2 * e else 0 : ℤ) : ℝ)) x = qf Cz x := by
      refine qf_congr (fun k hk => ?_) x
      simp only [hCz]
      unfold midL
      rw [WDB234LV.getD_map_range, if_pos hk]
    rw [← hc]
    exact h0
  -- (2) splitting
  have hsplit : qf A' x = qf Cz x + (2 * e : ℝ) * ∑ p, x p ^ 2 +
      qf (fun k => A' k - ((lol.getD k 0 : ℤ) : ℝ) - ((ub k : ℤ) : ℝ)) x := by
    have e1 : qf A' x = qf (fun k => Cz k + ((if k = 0 then (2 * e : ℝ) else 0) +
        (A' k - ((lol.getD k 0 : ℤ) : ℝ) - ((ub k : ℤ) : ℝ)))) x := by
      refine qf_congr (fun k _ => ?_) x
      simp only [hA', hCz]
      push_cast
      split_ifs <;> ring
    rw [e1, qf_add, qf_add, qf_diag]
    ring
  -- (3) Gershgorin on A' − lo − ub, O(N) row bound
  have hsym : ∀ p q : Fin N, (A' (dd p.1 q.1) - ((lol.getD (dd p.1 q.1) 0 : ℤ) : ℝ) - ((ub (dd p.1 q.1) : ℤ) : ℝ)) =
      (A' (dd q.1 p.1) - ((lol.getD (dd q.1 p.1) 0 : ℤ) : ℝ) - ((ub (dd q.1 p.1) : ℤ) : ℝ)) := by
    intro p q; rw [dd_swap]
  have hG := gersh (fun p q : Fin N => A' (dd p.1 q.1) - ((lol.getD (dd p.1 q.1) 0 : ℤ) : ℝ) - ((ub (dd p.1 q.1) : ℤ) : ℝ)) hsym x
  have hqfR : qf (fun k => A' k - ((lol.getD k 0 : ℤ) : ℝ) - ((ub k : ℤ) : ℝ)) x =
      ∑ p : Fin N, ∑ q : Fin N, x p * x q *
        (A' (dd p.1 q.1) - ((lol.getD (dd p.1 q.1) 0 : ℤ) : ℝ) - ((ub (dd p.1 q.1) : ℤ) : ℝ)) := rfl
  have hT : |((ub 0 : ℤ) : ℝ) - ((lol.getD 0 0 : ℤ) : ℝ)| +
      2 * ∑ k ∈ Finset.Ico 1 N, |((ub k : ℤ) : ℝ) - ((lol.getD k 0 : ℤ) : ℝ)| < 2 * (e : ℝ) := by
    have h0 : ((|ub 0 - lol.getD 0 0| + 2 * ∑ k ∈ Finset.Ico 1 N, |ub k - lol.getD k 0| : ℤ) : ℝ) < ((2 * e : ℤ) : ℝ) :=
      Int.cast_lt.mpr hrow
    push_cast at h0
    exact h0
  have hrowR : ∀ p : Fin N, ∑ q : Fin N,
      |A' (dd p.1 q.1) - ((lol.getD (dd p.1 q.1) 0 : ℤ) : ℝ) - ((ub (dd p.1 q.1) : ℤ) : ℝ)| < 2 * (e : ℝ) := by
    intro p
    have hle : ∀ q : Fin N, |A' (dd p.1 q.1) - ((lol.getD (dd p.1 q.1) 0 : ℤ) : ℝ) - ((ub (dd p.1 q.1) : ℤ) : ℝ)| ≤
        |((ub (dd p.1 q.1) : ℤ) : ℝ) - ((lol.getD (dd p.1 q.1) 0 : ℤ) : ℝ)| := by
      intro q
      obtain ⟨k1, k2⟩ := hA _ (dd_lt p.2 q.2)
      rw [div_le_iff₀ hF] at k1
      rw [le_div_iff₀ hF] at k2
      rw [abs_le]
      constructor
      · have : -|((ub (dd p.1 q.1) : ℤ) : ℝ) - ((lol.getD (dd p.1 q.1) 0 : ℤ) : ℝ)| ≤
            -(((ub (dd p.1 q.1) : ℤ) : ℝ) - ((lol.getD (dd p.1 q.1) 0 : ℤ) : ℝ)) := neg_le_neg (le_abs_self _)
        simp only [hA']
        nlinarith
      · have := le_abs_self (((ub (dd p.1 q.1) : ℤ) : ℝ) - ((lol.getD (dd p.1 q.1) 0 : ℤ) : ℝ))
        simp only [hA']
        nlinarith
    have hsum := sum_dd_le (fun k => |((ub k : ℤ) : ℝ) - ((lol.getD k 0 : ℤ) : ℝ)|) (fun k => abs_nonneg _) p
    calc ∑ q : Fin N, |A' (dd p.1 q.1) - ((lol.getD (dd p.1 q.1) 0 : ℤ) : ℝ) - ((ub (dd p.1 q.1) : ℤ) : ℝ)|
        ≤ ∑ q : Fin N, |((ub (dd p.1 q.1) : ℤ) : ℝ) - ((lol.getD (dd p.1 q.1) 0 : ℤ) : ℝ)| :=
          Finset.sum_le_sum (fun q _ => hle q)
      _ ≤ |((ub 0 : ℤ) : ℝ) - ((lol.getD 0 0 : ℤ) : ℝ)| +
            2 * ∑ k ∈ Finset.Ico 1 N, |((ub k : ℤ) : ℝ) - ((lol.getD k 0 : ℤ) : ℝ)| := hsum
      _ < 2 * (e : ℝ) := hT
  have hpos : 0 < ∑ p : Fin N, x p ^ 2 * (2 * (e : ℝ) - ∑ q : Fin N,
      |A' (dd p.1 q.1) - ((lol.getD (dd p.1 q.1) 0 : ℤ) : ℝ) - ((ub (dd p.1 q.1) : ℤ) : ℝ)|) := by
    obtain ⟨p0, hp0⟩ := Function.ne_iff.mp hx
    have hp0' : x p0 ≠ 0 := by simpa using hp0
    refine Finset.sum_pos' (fun p _ => mul_nonneg (sq_nonneg _) (by linarith [hrowR p]))
      ⟨p0, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hp0')))
        (by linarith [hrowR p0])⟩
  have e5 : ∑ p : Fin N, x p ^ 2 * (2 * (e : ℝ) - ∑ q : Fin N,
      |A' (dd p.1 q.1) - ((lol.getD (dd p.1 q.1) 0 : ℤ) : ℝ) - ((ub (dd p.1 q.1) : ℤ) : ℝ)|) =
      2 * (e : ℝ) * ∑ p : Fin N, x p ^ 2 - ∑ p : Fin N, x p ^ 2 * ∑ q : Fin N,
        |A' (dd p.1 q.1) - ((lol.getD (dd p.1 q.1) 0 : ℤ) : ℝ) - ((ub (dd p.1 q.1) : ℤ) : ℝ)| := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  have hA'pos : 0 < qf A' x := by
    rw [hsplit, hqfR]
    linarith
  have h2 : qf A' x = 2 * (2 ^ F * qf (pent N σ) x) := by
    rw [show A' = fun k => 2 * (2 ^ F * pent N σ k) from rfl, qf_smul, qf_smul]
  rw [h2] at hA'pos
  have h3 : 0 < 2 ^ F * qf (pent N σ) x := pos_of_mul_pos_right hA'pos (by norm_num)
  exact pos_of_mul_pos_right h3 (by positivity)

/-- **LemmaP N FROM AN OPTIMISED LEVINSON CERTIFICATE** (all hypotheses decidable: discharge with `decide +kernel`). -/
theorem lemmaP_of_certL2 (N s F : ℕ) (hF : 1 ≤ F) (hN : 1 ≤ N) (grid : List ℕ) (los his : List (List ℤ)) (Es : List ℤ)
    (hlen : 0 < grid.length)
    (hg0 : grid.getD 0 0 = 2 ^ s) (hpos : ∀ i : Fin grid.length, 0 < grid.getD i.1 0)
    (hbnd : ∀ i : Fin grid.length, BndOK N (grid.getD i.1 0) s F (los.getD i.1 []) (his.getD i.1 []))
    (hcheck : ∀ i : Fin grid.length, CheckL2 N (los.getD i.1 []) (UbZAt N F grid his i.1) (Es.getD i.1 0)) :
    LemmaP N := by
  intro σ hσ x hx
  set g : ℕ → ℝ := fun i => ((grid.getD i 0 : ℕ) : ℝ) / 2 ^ s with hgdef
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  have hg0' : g 0 ≤ σ := by
    simp only [hgdef, hg0]; push_cast; rw [div_self hs.ne']; exact hσ
  have hσ0 : 0 < σ := by linarith
  have hgpos : ∀ i, i < grid.length → 0 < g i := by
    intro i hi
    simp only [hgdef]
    have := hpos ⟨i, hi⟩
    have h' : (0 : ℝ) < ((grid.getD i 0 : ℕ) : ℝ) := by exact_mod_cast this
    exact div_pos h' (by positivity)
  rcases cover g (grid.length - 1) σ hg0' with h | ⟨i, hi, h1, h2⟩
  · have hn : grid.length - 1 < grid.length := by omega
    have hc : CheckL2 N (los.getD (grid.length - 1) []) (UbZAt N F grid his (grid.length - 1))
        (Es.getD (grid.length - 1) 0) := hcheck ⟨grid.length - 1, hn⟩
    have hU : UbZAt N F grid his (grid.length - 1) = UinfZ N F := by
      unfold UbZAt; rw [if_neg (by omega)]
    rw [hU] at hc
    have hb := hbnd ⟨grid.length - 1, hn⟩
    have hPpos : 0 < grid.getD (grid.length - 1) 0 := hpos ⟨grid.length - 1, hn⟩
    refine checkL2_qf (F := F) hN hc σ (fun k hk => ⟨?_, pent_le_UinfZ hF hk hσ0⟩) x hx
    exact le_trans (bnd_sound hPpos hb k hk).1 (pent_mono hk (hgpos _ hn) h)
  · have hi' : i < grid.length := by omega
    have hi1 : i + 1 < grid.length := by omega
    have hc : CheckL2 N (los.getD i []) (UbZAt N F grid his i) (Es.getD i 0) := hcheck ⟨i, hi'⟩
    have hU : UbZAt N F grid his i = (fun k => (his.getD (i + 1) []).getD k 0) := by
      unfold UbZAt; rw [if_pos hi1]
    rw [hU] at hc
    have hb := hbnd ⟨i, hi'⟩
    have hb1 := hbnd ⟨i + 1, hi1⟩
    have hPpos : 0 < grid.getD i 0 := hpos ⟨i, hi'⟩
    have hPpos1 : 0 < grid.getD (i + 1) 0 := hpos ⟨i + 1, hi1⟩
    refine checkL2_qf (F := F) hN hc σ (fun k hk => ⟨?_, ?_⟩) x hx
    · exact le_trans (bnd_sound hPpos hb k hk).1 (pent_mono hk (hgpos _ hi') h1)
    · exact le_trans (pent_mono hk hσ0 h2) (bnd_sound hPpos1 hb1 k hk).2

end WDB234P
namespace WDB234P
open Finset Real WDB234A WDB234Y WDB234LR
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=2 F=16 (1 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP2 : List ℕ := [1024]
set_option maxRecDepth 200000 in
noncomputable def certLo2 : List (List ℤ) := [[32768, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi2 : List (List ℤ) := certLo2.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE2 : List ℤ := [16384]
set_option maxRecDepth 200000 in
abbrev V2 (i : ℕ) : Prop := BndOK 2 (gridP2.getD i 0) 10 16 (certLo2.getD i []) (certHi2.getD i []) ∧
  CheckL2 2 (certLo2.getD i []) (UbZAt 2 16 gridP2 certHi2 i) (certE2.getD i 0)
set_option maxRecDepth 200000 in
theorem g2_0 : ∀ r, r < 1 → V2 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v2_0 : V2 0 := g2_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem len2 : gridP2.length = 1 := rfl
set_option maxRecDepth 200000 in
theorem vall2 : ∀ i : Fin gridP2.length, V2 i.1
  | ⟨0, _⟩ => v2_0
  | ⟨n + 1, h⟩ => absurd h (by rw [len2]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP2 : LemmaP 2 :=
  lemmaP_of_certL2 2 10 16 (by norm_num) (by norm_num) gridP2 certLo2 certHi2 certE2
    (by rw [len2]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall2 i).1) (fun i => (vall2 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=3 F=16 (1 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP3 : List ℕ := [1024]
set_option maxRecDepth 200000 in
noncomputable def certLo3 : List (List ℤ) := [[65536, 0, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi3 : List (List ℤ) := certLo3.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE3 : List ℤ := [37566]
set_option maxRecDepth 200000 in
abbrev V3 (i : ℕ) : Prop := BndOK 3 (gridP3.getD i 0) 10 16 (certLo3.getD i []) (certHi3.getD i []) ∧
  CheckL2 3 (certLo3.getD i []) (UbZAt 3 16 gridP3 certHi3 i) (certE3.getD i 0)
set_option maxRecDepth 200000 in
theorem g3_0 : ∀ r, r < 1 → V3 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v3_0 : V3 0 := g3_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem len3 : gridP3.length = 1 := rfl
set_option maxRecDepth 200000 in
theorem vall3 : ∀ i : Fin gridP3.length, V3 i.1
  | ⟨0, _⟩ => v3_0
  | ⟨n + 1, h⟩ => absurd h (by rw [len3]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP3 : LemmaP 3 :=
  lemmaP_of_certL2 3 10 16 (by norm_num) (by norm_num) gridP3 certLo3 certHi3 certE3
    (by rw [len3]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall3 i).1) (fun i => (vall3 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=4 F=16 (2 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP4 : List ℕ := [1024, 7929]
set_option maxRecDepth 200000 in
noncomputable def certLo4 : List (List ℤ) := [[98304, 0, 0, 0], [98304, 45895, 25272, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi4 : List (List ℤ) := certLo4.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE4 : List ℤ := [71287, 29499]
set_option maxRecDepth 200000 in
abbrev V4 (i : ℕ) : Prop := BndOK 4 (gridP4.getD i 0) 10 16 (certLo4.getD i []) (certHi4.getD i []) ∧
  CheckL2 4 (certLo4.getD i []) (UbZAt 4 16 gridP4 certHi4 i) (certE4.getD i 0)
set_option maxRecDepth 200000 in
theorem g4_0 : ∀ r, r < 2 → V4 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v4_0 : V4 0 := g4_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v4_1 : V4 1 := g4_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem len4 : gridP4.length = 2 := rfl
set_option maxRecDepth 200000 in
theorem vall4 : ∀ i : Fin gridP4.length, V4 i.1
  | ⟨0, _⟩ => v4_0
  | ⟨1, _⟩ => v4_1
  | ⟨n + 2, h⟩ => absurd h (by rw [len4]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP4 : LemmaP 4 :=
  lemmaP_of_certL2 4 10 16 (by norm_num) (by norm_num) gridP4 certLo4 certHi4 certE4
    (by rw [len4]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall4 i).1) (fun i => (vall4 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=5 F=16 (4 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP5 : List ℕ := [1024, 4307, 17418, 474397]
set_option maxRecDepth 200000 in
noncomputable def certLo5 : List (List ℤ) := [[131072, 0, 0, 0, 0], [131072, 47717, 36575, 20179, 0], [131072, 79467, 56290, 29129, 0], [131072, 97462, 65160, 32626, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi5 : List (List ℤ) := certLo5.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE5 : List ℤ := [104766, 60511, 30412, 9899]
set_option maxRecDepth 200000 in
abbrev V5 (i : ℕ) : Prop := BndOK 5 (gridP5.getD i 0) 10 16 (certLo5.getD i []) (certHi5.getD i []) ∧
  CheckL2 5 (certLo5.getD i []) (UbZAt 5 16 gridP5 certHi5 i) (certE5.getD i 0)
set_option maxRecDepth 200000 in
theorem g5_0 : ∀ r, r < 4 → V5 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v5_0 : V5 0 := g5_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v5_1 : V5 1 := g5_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v5_2 : V5 2 := g5_0 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v5_3 : V5 3 := g5_0 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem len5 : gridP5.length = 4 := rfl
set_option maxRecDepth 200000 in
theorem vall5 : ∀ i : Fin gridP5.length, V5 i.1
  | ⟨0, _⟩ => v5_0
  | ⟨1, _⟩ => v5_1
  | ⟨2, _⟩ => v5_2
  | ⟨3, _⟩ => v5_3
  | ⟨n + 4, h⟩ => absurd h (by rw [len5]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP5 : LemmaP 5 :=
  lemmaP_of_certL2 5 10 16 (by norm_num) (by norm_num) gridP5 certLo5 certHi5 certE5
    (by rw [len5]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall5 i).1) (fun i => (vall5 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=6 F=16 (5 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP6 : List ℕ := [1024, 3182, 8930, 27474, 178967]
set_option maxRecDepth 200000 in
noncomputable def certLo6 : List (List ℤ) := [[163840, 0, 0, 0, 0, 0], [163840, 48049, 41385, 30789, 16812, 0], [163840, 84625, 69967, 49756, 26026, 0], [163840, 110965, 87298, 59790, 30413, 0], [163840, 127445, 96460, 64607, 32395, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi6 : List (List ℤ) := certLo6.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE6 : List ℤ := [137420, 93471, 58181, 32493, 13336]
set_option maxRecDepth 200000 in
abbrev V6 (i : ℕ) : Prop := BndOK 6 (gridP6.getD i 0) 10 16 (certLo6.getD i []) (certHi6.getD i []) ∧
  CheckL2 6 (certLo6.getD i []) (UbZAt 6 16 gridP6 certHi6 i) (certE6.getD i 0)
set_option maxRecDepth 200000 in
theorem g6_0 : ∀ r, r < 5 → V6 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v6_0 : V6 0 := g6_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v6_1 : V6 1 := g6_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v6_2 : V6 2 := g6_0 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v6_3 : V6 3 := g6_0 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v6_4 : V6 4 := g6_0 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem len6 : gridP6.length = 5 := rfl
set_option maxRecDepth 200000 in
theorem vall6 : ∀ i : Fin gridP6.length, V6 i.1
  | ⟨0, _⟩ => v6_0
  | ⟨1, _⟩ => v6_1
  | ⟨2, _⟩ => v6_2
  | ⟨3, _⟩ => v6_3
  | ⟨4, _⟩ => v6_4
  | ⟨n + 5, h⟩ => absurd h (by rw [len6]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP6 : LemmaP 6 :=
  lemmaP_of_certL2 6 10 16 (by norm_num) (by norm_num) gridP6 certLo6 certHi6 certE6
    (by rw [len6]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall6 i).1) (fun i => (vall6 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=7 F=16 (6 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP7 : List ℕ := [1024, 2635, 6136, 14346, 37052, 145367]
set_option maxRecDepth 200000 in
noncomputable def certLo7 : List (List ℤ) := [[196608, 0, 0, 0, 0, 0, 0], [196608, 48289, 43844, 36583, 26701, 14427, 0], [196608, 86921, 77407, 62919, 44603, 23395, 0], [196608, 118090, 101976, 80358, 55424, 28401, 0], [196608, 141565, 118072, 90674, 61368, 31005, 0], [196608, 157294, 127485, 96262, 64440, 32309, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi7 : List (List ℤ) := certLo7.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE7 : List ℤ := [170121, 125630, 89153, 58522, 35177, 17547]
set_option maxRecDepth 200000 in
abbrev V7 (i : ℕ) : Prop := BndOK 7 (gridP7.getD i 0) 10 16 (certLo7.getD i []) (certHi7.getD i []) ∧
  CheckL2 7 (certLo7.getD i []) (UbZAt 7 16 gridP7 certHi7 i) (certE7.getD i 0)
set_option maxRecDepth 200000 in
theorem g7_0 : ∀ r, r < 6 → V7 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v7_0 : V7 0 := g7_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v7_1 : V7 1 := g7_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v7_2 : V7 2 := g7_0 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v7_3 : V7 3 := g7_0 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v7_4 : V7 4 := g7_0 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v7_5 : V7 5 := g7_0 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem len7 : gridP7.length = 6 := rfl
set_option maxRecDepth 200000 in
theorem vall7 : ∀ i : Fin gridP7.length, V7 i.1
  | ⟨0, _⟩ => v7_0
  | ⟨1, _⟩ => v7_1
  | ⟨2, _⟩ => v7_2
  | ⟨3, _⟩ => v7_3
  | ⟨4, _⟩ => v7_4
  | ⟨5, _⟩ => v7_5
  | ⟨n + 6, h⟩ => absurd h (by rw [len7]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP7 : LemmaP 7 :=
  lemmaP_of_certL2 7 10 16 (by norm_num) (by norm_num) gridP7 certLo7 certHi7 certE7
    (by rw [len7]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall7 i).1) (fun i => (vall7 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=8 F=16 (7 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP8 : List ℕ := [1024, 2306, 4737, 9622, 20070, 45788, 136398]
set_option maxRecDepth 200000 in
noncomputable def certLo8 : List (List ℤ) := [[229376, 0, 0, 0, 0, 0, 0, 0], [229376, 48403, 45217, 39962, 32710, 23558, 12615, 0], [229376, 88075, 81485, 70969, 57054, 40276, 21119, 0], [229376, 121871, 110881, 94568, 74393, 51438, 26464, 0], [229376, 149830, 133157, 111020, 85652, 58275, 29586, 0], [229376, 171640, 148613, 121526, 92434, 62225, 31334, 0], [229376, 187049, 158331, 127713, 96271, 64400, 32279, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi8 : List (List ℤ) := certLo8.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE8 : List ℤ := [202738, 156889, 120969, 88099, 60343, 38374, 22575]
set_option maxRecDepth 200000 in
abbrev V8 (i : ℕ) : Prop := BndOK 8 (gridP8.getD i 0) 10 16 (certLo8.getD i []) (certHi8.getD i []) ∧
  CheckL2 8 (certLo8.getD i []) (UbZAt 8 16 gridP8 certHi8 i) (certE8.getD i 0)
set_option maxRecDepth 200000 in
theorem g8_0 : ∀ r, r < 7 → V8 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v8_0 : V8 0 := g8_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v8_1 : V8 1 := g8_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v8_2 : V8 2 := g8_0 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v8_3 : V8 3 := g8_0 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v8_4 : V8 4 := g8_0 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v8_5 : V8 5 := g8_0 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v8_6 : V8 6 := g8_0 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem len8 : gridP8.length = 7 := rfl
set_option maxRecDepth 200000 in
theorem vall8 : ∀ i : Fin gridP8.length, V8 i.1
  | ⟨0, _⟩ => v8_0
  | ⟨1, _⟩ => v8_1
  | ⟨2, _⟩ => v8_2
  | ⟨3, _⟩ => v8_3
  | ⟨4, _⟩ => v8_4
  | ⟨5, _⟩ => v8_5
  | ⟨6, _⟩ => v8_6
  | ⟨n + 7, h⟩ => absurd h (by rw [len8]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP8 : LemmaP 8 :=
  lemmaP_of_certL2 8 10 16 (by norm_num) (by norm_num) gridP8 certLo8 certHi8 certE8
    (by rw [len8]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall8 i).1) (fun i => (vall8 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=9 F=16 (9 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP9 : List ℕ := [1024, 2085, 3917, 7250, 13498, 25948, 53852, 134912, 810597]
set_option maxRecDepth 200000 in
noncomputable def certLo9 : List (List ℤ) := [[262144, 0, 0, 0, 0, 0, 0, 0, 0], [262144, 48396, 46000, 42030, 36516, 29501, 21037, 11182, 0], [262144, 88840, 83991, 76094, 65386, 52143, 36651, 19185, 0], [262144, 124327, 116461, 104129, 88115, 69146, 47832, 24657, 0], [262144, 154972, 143163, 125890, 104780, 80977, 55258, 28146, 0], [262144, 180774, 163950, 141670, 116181, 88705, 59934, 30279, 0], [262144, 201455, 179010, 152322, 123508, 93500, 62761, 31545, 0], [262144, 216753, 189058, 159025, 127956, 96343, 64411, 32274, 0], [262144, 227097, 195295, 163016, 130544, 97973, 65347, 32685, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi9 : List (List ℤ) := certLo9.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE9 : List ℤ := [235164, 188260, 152628, 118758, 88563, 62759, 41799, 26186, 11936]
set_option maxRecDepth 200000 in
abbrev V9 (i : ℕ) : Prop := BndOK 9 (gridP9.getD i 0) 10 16 (certLo9.getD i []) (certHi9.getD i []) ∧
  CheckL2 9 (certLo9.getD i []) (UbZAt 9 16 gridP9 certHi9 i) (certE9.getD i 0)
set_option maxRecDepth 200000 in
theorem g9_0 : ∀ r, r < 8 → V9 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v9_0 : V9 0 := g9_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v9_1 : V9 1 := g9_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v9_2 : V9 2 := g9_0 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v9_3 : V9 3 := g9_0 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v9_4 : V9 4 := g9_0 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v9_5 : V9 5 := g9_0 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v9_6 : V9 6 := g9_0 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v9_7 : V9 7 := g9_0 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g9_1 : ∀ r, r < 1 → V9 (8 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v9_8 : V9 8 := g9_1 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem len9 : gridP9.length = 9 := rfl
set_option maxRecDepth 200000 in
theorem vall9 : ∀ i : Fin gridP9.length, V9 i.1
  | ⟨0, _⟩ => v9_0
  | ⟨1, _⟩ => v9_1
  | ⟨2, _⟩ => v9_2
  | ⟨3, _⟩ => v9_3
  | ⟨4, _⟩ => v9_4
  | ⟨5, _⟩ => v9_5
  | ⟨6, _⟩ => v9_6
  | ⟨7, _⟩ => v9_7
  | ⟨8, _⟩ => v9_8
  | ⟨n + 9, h⟩ => absurd h (by rw [len9]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP9 : LemmaP 9 :=
  lemmaP_of_certL2 9 10 16 (by norm_num) (by norm_num) gridP9 certLo9 certHi9 certE9
    (by rw [len9]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall9 i).1) (fun i => (vall9 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=10 F=16 (10 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP10 : List ℕ := [1024, 1932, 3401, 5856, 10083, 17628, 31886, 61653, 136997, 475216]
set_option maxRecDepth 200000 in
noncomputable def certLo10 : List (List ℤ) := [[294912, 0, 0, 0, 0, 0, 0, 0, 0, 0], [294912, 48525, 46649, 43533, 39192, 33647, 26924, 19052, 10065, 0], [294912, 89766, 86017, 79853, 71388, 60766, 48149, 33705, 17602, 0], [294912, 126209, 120287, 110748, 97991, 82449, 64532, 44614, 23013, 0], [294912, 158574, 149905, 136477, 119252, 99069, 76600, 52356, 26725, 0], [294912, 186970, 174718, 156941, 135349, 111117, 85026, 57593, 29170, 0], [294912, 211288, 194528, 172296, 146842, 119391, 90638, 60997, 30728, 0], [294912, 231232, 209385, 183115, 154597, 124806, 94230, 63140, 31697, 0], [294912, 246470, 219725, 190253, 159548, 128188, 96440, 64444, 32281, 0], [294912, 257241, 226466, 194723, 162578, 130229, 97761, 65219, 32627, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi10 : List (List ℤ) := certLo10.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE10 : List ℤ := [267912, 220051, 182846, 149554, 118162, 90037, 65599, 45234, 29562, 16345]
set_option maxRecDepth 200000 in
abbrev V10 (i : ℕ) : Prop := BndOK 10 (gridP10.getD i 0) 10 16 (certLo10.getD i []) (certHi10.getD i []) ∧
  CheckL2 10 (certLo10.getD i []) (UbZAt 10 16 gridP10 certHi10 i) (certE10.getD i 0)
set_option maxRecDepth 200000 in
theorem g10_0 : ∀ r, r < 8 → V10 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v10_0 : V10 0 := g10_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v10_1 : V10 1 := g10_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v10_2 : V10 2 := g10_0 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v10_3 : V10 3 := g10_0 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v10_4 : V10 4 := g10_0 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v10_5 : V10 5 := g10_0 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v10_6 : V10 6 := g10_0 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v10_7 : V10 7 := g10_0 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g10_1 : ∀ r, r < 2 → V10 (8 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v10_8 : V10 8 := g10_1 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v10_9 : V10 9 := g10_1 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem len10 : gridP10.length = 10 := rfl
set_option maxRecDepth 200000 in
theorem vall10 : ∀ i : Fin gridP10.length, V10 i.1
  | ⟨0, _⟩ => v10_0
  | ⟨1, _⟩ => v10_1
  | ⟨2, _⟩ => v10_2
  | ⟨3, _⟩ => v10_3
  | ⟨4, _⟩ => v10_4
  | ⟨5, _⟩ => v10_5
  | ⟨6, _⟩ => v10_6
  | ⟨7, _⟩ => v10_7
  | ⟨8, _⟩ => v10_8
  | ⟨9, _⟩ => v10_9
  | ⟨n + 10, h⟩ => absurd h (by rw [len10]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP10 : LemmaP 10 :=
  lemmaP_of_certL2 10 10 16 (by norm_num) (by norm_num) gridP10 certLo10 certHi10 certE10
    (by rw [len10]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall10 i).1) (fun i => (vall10 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=11 F=16 (11 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP11 : List ℕ := [1024, 1812, 3027, 4926, 8016, 13104, 21821, 37573, 68424, 138648, 369783]
set_option maxRecDepth 200000 in
noncomputable def certLo11 : List (List ℤ) := [[327680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [327680, 48384, 46882, 44384, 40897, 36433, 31005, 24628, 17321, 9104, 0], [327680, 90263, 87281, 82351, 75533, 66904, 56555, 44585, 31098, 16202, 0], [327680, 127405, 122782, 115233, 104963, 92215, 77249, 60318, 41659, 21489, 0], [327680, 161183, 154558, 143976, 129964, 113060, 93758, 72482, 49582, 25344, 0], [327680, 191323, 182164, 168088, 150164, 129297, 106188, 81364, 55211, 28017, 0], [327680, 218064, 205628, 187643, 165853, 141445, 115200, 87635, 59098, 29830, 0], [327680, 241297, 224770, 202741, 177448, 150122, 121469, 91908, 61704, 31029, 0], [327680, 260682, 239516, 213735, 185568, 156034, 125655, 94719, 63398, 31801, 0], [327680, 275947, 250178, 221299, 190984, 159898, 128352, 96512, 64470, 32287, 0], [327680, 287187, 257445, 226257, 194456, 162340, 130041, 97626, 65134, 32587, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi11 : List (List ℤ) := certLo11.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE11 : List ℤ := [299990, 252065, 212990, 180851, 148305, 118845, 92286, 68799, 48950, 33201, 21521]
set_option maxRecDepth 200000 in
abbrev V11 (i : ℕ) : Prop := BndOK 11 (gridP11.getD i 0) 10 16 (certLo11.getD i []) (certHi11.getD i []) ∧
  CheckL2 11 (certLo11.getD i []) (UbZAt 11 16 gridP11 certHi11 i) (certE11.getD i 0)
set_option maxRecDepth 200000 in
theorem g11_0 : ∀ r, r < 8 → V11 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v11_0 : V11 0 := g11_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v11_1 : V11 1 := g11_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v11_2 : V11 2 := g11_0 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v11_3 : V11 3 := g11_0 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v11_4 : V11 4 := g11_0 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v11_5 : V11 5 := g11_0 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v11_6 : V11 6 := g11_0 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v11_7 : V11 7 := g11_0 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g11_1 : ∀ r, r < 3 → V11 (8 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v11_8 : V11 8 := g11_1 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v11_9 : V11 9 := g11_1 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v11_10 : V11 10 := g11_1 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem len11 : gridP11.length = 11 := rfl
set_option maxRecDepth 200000 in
theorem vall11 : ∀ i : Fin gridP11.length, V11 i.1
  | ⟨0, _⟩ => v11_0
  | ⟨1, _⟩ => v11_1
  | ⟨2, _⟩ => v11_2
  | ⟨3, _⟩ => v11_3
  | ⟨4, _⟩ => v11_4
  | ⟨5, _⟩ => v11_5
  | ⟨6, _⟩ => v11_6
  | ⟨7, _⟩ => v11_7
  | ⟨8, _⟩ => v11_8
  | ⟨9, _⟩ => v11_9
  | ⟨10, _⟩ => v11_10
  | ⟨n + 11, h⟩ => absurd h (by rw [len11]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP11 : LemmaP 11 :=
  lemmaP_of_certL2 11 10 16 (by norm_num) (by norm_num) gridP11 certLo11 certHi11 certE11
    (by rw [len11]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall11 i).1) (fun i => (vall11 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=12 F=16 (13 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP12 : List ℕ := [1024, 1724, 2754, 4288, 6653, 10343, 16247, 26012, 42953, 74517, 140777, 319962, 1531971]
set_option maxRecDepth 200000 in
noncomputable def certLo12 : List (List ℤ) := [[360448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [360448, 48490, 47254, 45196, 42320, 38634, 34144, 28859, 22790, 15948, 8347, 0], [360448, 90737, 88301, 84263, 78656, 71523, 62915, 52893, 41521, 28869, 15004, 0], [360448, 128494, 124769, 118640, 110218, 99645, 87077, 72679, 56618, 39053, 20134, 0], [360448, 163141, 157902, 149395, 137907, 123767, 107305, 88836, 68641, 46967, 24026, 0], [360448, 194629, 187535, 176272, 161459, 143708, 123561, 101472, 77808, 52861, 26864, 0], [360448, 223103, 213656, 199203, 180880, 159628, 136163, 111016, 84576, 57127, 28882, 0], [360448, 248573, 236115, 218101, 196279, 171841, 145568, 117979, 89420, 60133, 30285, 0], [360448, 270944, 254753, 233022, 207970, 180835, 152334, 122896, 92792, 62201, 31242, 0], [360448, 289959, 269495, 244234, 216445, 187193, 157028, 126261, 95075, 63589, 31879, 0], [360448, 305320, 280503, 252223, 222309, 191506, 160170, 128490, 96576, 64496, 32294, 0], [360448, 316980, 288263, 257643, 226200, 194328, 162206, 129926, 97539, 65076, 32558, 0], [360448, 325310, 293478, 261185, 228703, 196127, 163496, 130831, 98143, 65439, 32724, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi12 : List (List ℤ) := certLo12.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE12 : List ℤ := [332746, 283483, 243310, 211026, 178860, 148391, 120366, 94972, 72362, 52859, 36928, 24773, 12481]
set_option maxRecDepth 200000 in
abbrev V12 (i : ℕ) : Prop := BndOK 12 (gridP12.getD i 0) 10 16 (certLo12.getD i []) (certHi12.getD i []) ∧
  CheckL2 12 (certLo12.getD i []) (UbZAt 12 16 gridP12 certHi12 i) (certE12.getD i 0)
set_option maxRecDepth 200000 in
theorem g12_0 : ∀ r, r < 8 → V12 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v12_0 : V12 0 := g12_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v12_1 : V12 1 := g12_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v12_2 : V12 2 := g12_0 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v12_3 : V12 3 := g12_0 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v12_4 : V12 4 := g12_0 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v12_5 : V12 5 := g12_0 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v12_6 : V12 6 := g12_0 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v12_7 : V12 7 := g12_0 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g12_1 : ∀ r, r < 5 → V12 (8 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v12_8 : V12 8 := g12_1 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v12_9 : V12 9 := g12_1 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v12_10 : V12 10 := g12_1 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v12_11 : V12 11 := g12_1 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v12_12 : V12 12 := g12_1 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem len12 : gridP12.length = 13 := rfl
set_option maxRecDepth 200000 in
theorem vall12 : ∀ i : Fin gridP12.length, V12 i.1
  | ⟨0, _⟩ => v12_0
  | ⟨1, _⟩ => v12_1
  | ⟨2, _⟩ => v12_2
  | ⟨3, _⟩ => v12_3
  | ⟨4, _⟩ => v12_4
  | ⟨5, _⟩ => v12_5
  | ⟨6, _⟩ => v12_6
  | ⟨7, _⟩ => v12_7
  | ⟨8, _⟩ => v12_8
  | ⟨9, _⟩ => v12_9
  | ⟨10, _⟩ => v12_10
  | ⟨11, _⟩ => v12_11
  | ⟨12, _⟩ => v12_12
  | ⟨n + 13, h⟩ => absurd h (by rw [len12]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP12 : LemmaP 12 :=
  lemmaP_of_certL2 12 10 16 (by norm_num) (by norm_num) gridP12 certLo12 certHi12 certE12
    (by rw [len12]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall12 i).1) (fun i => (vall12 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=13 F=16 (14 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP13 : List ℕ := [1024, 1654, 2550, 3833, 5716, 8556, 12855, 19536, 30278, 48296, 80483, 143762, 294194, 888638]
set_option maxRecDepth 200000 in
noncomputable def certLo13 : List (List ℤ) := [[393216, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [393216, 48605, 47568, 45842, 43429, 40332, 36556, 32106, 26989, 21212, 14782, 7708, 0], [393216, 91330, 89296, 85918, 81215, 75213, 67944, 59443, 49752, 38915, 26979, 13991, 0], [393216, 129686, 126603, 121511, 114474, 105573, 94907, 82584, 68715, 53412, 36789, 18951, 0], [393216, 164905, 160637, 153645, 144090, 132172, 118106, 102110, 84396, 65159, 44578, 22811, 0], [393216, 197596, 191907, 182713, 170370, 155271, 137803, 118319, 97128, 74497, 50646, 25762, 0], [393216, 227372, 219943, 208202, 192835, 174507, 153795, 131168, 107004, 81597, 55179, 27932, 0], [393216, 254446, 244824, 230146, 211585, 190103, 166427, 141090, 114481, 86882, 58504, 29503, 0], [393216, 278888, 266482, 248521, 226745, 202345, 176103, 148539, 120001, 90731, 60897, 30624, 0], [393216, 300569, 284729, 263317, 238524, 211597, 183261, 153958, 123964, 93464, 62583, 31407, 0], [393216, 319277, 299477, 274722, 247306, 218333, 188384, 157785, 126736, 95361, 63745, 31944, 0], [393216, 334697, 310779, 283082, 253564, 223044, 191919, 160402, 128617, 96642, 64526, 32304, 0], [393216, 346748, 319007, 288946, 257858, 226232, 194289, 162144, 129863, 97487, 65040, 32540, 0], [393216, 355625, 324711, 292894, 260704, 228324, 195834, 163275, 130670, 98032, 65371, 32692, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi13 : List (List ℤ) := certLo13.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE13 : List ℤ := [365599, 315480, 273872, 240076, 209685, 178013, 148903, 122237, 97820, 75906, 56676, 40674, 28052, 17099]
set_option maxRecDepth 200000 in
abbrev V13 (i : ℕ) : Prop := BndOK 13 (gridP13.getD i 0) 10 16 (certLo13.getD i []) (certHi13.getD i []) ∧
  CheckL2 13 (certLo13.getD i []) (UbZAt 13 16 gridP13 certHi13 i) (certE13.getD i 0)
set_option maxRecDepth 200000 in
theorem g13_0 : ∀ r, r < 8 → V13 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v13_0 : V13 0 := g13_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v13_1 : V13 1 := g13_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v13_2 : V13 2 := g13_0 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v13_3 : V13 3 := g13_0 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v13_4 : V13 4 := g13_0 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v13_5 : V13 5 := g13_0 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v13_6 : V13 6 := g13_0 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v13_7 : V13 7 := g13_0 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g13_1 : ∀ r, r < 6 → V13 (8 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v13_8 : V13 8 := g13_1 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v13_9 : V13 9 := g13_1 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v13_10 : V13 10 := g13_1 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v13_11 : V13 11 := g13_1 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v13_12 : V13 12 := g13_1 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v13_13 : V13 13 := g13_1 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem len13 : gridP13.length = 14 := rfl
set_option maxRecDepth 200000 in
theorem vall13 : ∀ i : Fin gridP13.length, V13 i.1
  | ⟨0, _⟩ => v13_0
  | ⟨1, _⟩ => v13_1
  | ⟨2, _⟩ => v13_2
  | ⟨3, _⟩ => v13_3
  | ⟨4, _⟩ => v13_4
  | ⟨5, _⟩ => v13_5
  | ⟨6, _⟩ => v13_6
  | ⟨7, _⟩ => v13_7
  | ⟨8, _⟩ => v13_8
  | ⟨9, _⟩ => v13_9
  | ⟨10, _⟩ => v13_10
  | ⟨11, _⟩ => v13_11
  | ⟨12, _⟩ => v13_12
  | ⟨13, _⟩ => v13_13
  | ⟨n + 14, h⟩ => absurd h (by rw [len13]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP13 : LemmaP 13 :=
  lemmaP_of_certL2 13 10 16 (by norm_num) (by norm_num) gridP13 certLo13 certHi13 certE13
    (by rw [len13]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall13 i).1) (fun i => (vall13 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=14 F=16 (16 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP14 : List ℕ := [1024, 1595, 2383, 3477, 5029, 7286, 10574, 15454, 22868, 34530, 53569, 86420, 147785, 280879, 685353, 9991916]
set_option maxRecDepth 200000 in
noncomputable def certLo14 : List (List ℤ) := [[425984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [425984, 48590, 47710, 46244, 44194, 41563, 38352, 34565, 30206, 25279, 19789, 13742, 7144, 0], [425984, 91615, 89894, 87032, 83042, 77939, 71743, 64476, 56164, 46836, 36522, 25256, 13070, 0], [425984, 130486, 127895, 123603, 117649, 110083, 100966, 90368, 78363, 65031, 50450, 34700, 17858, 0], [425984, 166379, 162827, 156976, 148922, 138786, 126709, 112838, 97326, 80318, 61955, 42369, 21681, 0], [425984, 199947, 195275, 187645, 177266, 164387, 149270, 132175, 113344, 92996, 71328, 48511, 24692, 0], [425984, 230860, 224852, 215177, 202243, 186493, 168350, 148195, 126356, 103107, 78675, 53249, 26981, 0], [425984, 259277, 251631, 239583, 223865, 205175, 184110, 161151, 136679, 110991, 84317, 56838, 28695, 0], [425984, 285283, 275584, 260805, 242137, 220551, 196780, 171358, 144671, 117004, 88566, 59511, 29959, 0], [425984, 308974, 296682, 278842, 257177, 232871, 206708, 179211, 150729, 121506, 91713, 61474, 30880, 0], [425984, 330171, 314689, 293608, 269088, 242381, 214222, 185063, 155188, 124787, 93989, 62884, 31538, 0], [425984, 348672, 329492, 305220, 278167, 249468, 219731, 189300, 158387, 127123, 95600, 63877, 32000, 0], [425984, 364172, 341078, 313933, 284795, 254550, 223630, 192272, 160614, 128741, 96711, 64560, 32317, 0], [425984, 376564, 349734, 320207, 289466, 258081, 226314, 194304, 162129, 129838, 97461, 65020, 32529, 0], [425984, 385941, 355899, 324548, 292645, 260460, 228110, 195657, 163135, 130564, 97957, 65324, 32670, 0], [425984, 392693, 360128, 327461, 294754, 262027, 229288, 196542, 163791, 131037, 98280, 65521, 32761, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi14 : List (List ℤ) := certLo14.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE14 : List ℤ := [398037, 347189, 304696, 269936, 240044, 208222, 178183, 150294, 124733, 101011, 79534, 60460, 44340, 31319, 21419, 9271]
set_option maxRecDepth 200000 in
abbrev V14 (i : ℕ) : Prop := BndOK 14 (gridP14.getD i 0) 10 16 (certLo14.getD i []) (certHi14.getD i []) ∧
  CheckL2 14 (certLo14.getD i []) (UbZAt 14 16 gridP14 certHi14 i) (certE14.getD i 0)
set_option maxRecDepth 200000 in
theorem g14_0 : ∀ r, r < 8 → V14 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v14_0 : V14 0 := g14_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v14_1 : V14 1 := g14_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v14_2 : V14 2 := g14_0 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v14_3 : V14 3 := g14_0 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v14_4 : V14 4 := g14_0 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v14_5 : V14 5 := g14_0 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v14_6 : V14 6 := g14_0 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v14_7 : V14 7 := g14_0 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g14_1 : ∀ r, r < 8 → V14 (8 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v14_8 : V14 8 := g14_1 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v14_9 : V14 9 := g14_1 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v14_10 : V14 10 := g14_1 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v14_11 : V14 11 := g14_1 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v14_12 : V14 12 := g14_1 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v14_13 : V14 13 := g14_1 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v14_14 : V14 14 := g14_1 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v14_15 : V14 15 := g14_1 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem len14 : gridP14.length = 16 := rfl
set_option maxRecDepth 200000 in
theorem vall14 : ∀ i : Fin gridP14.length, V14 i.1
  | ⟨0, _⟩ => v14_0
  | ⟨1, _⟩ => v14_1
  | ⟨2, _⟩ => v14_2
  | ⟨3, _⟩ => v14_3
  | ⟨4, _⟩ => v14_4
  | ⟨5, _⟩ => v14_5
  | ⟨6, _⟩ => v14_6
  | ⟨7, _⟩ => v14_7
  | ⟨8, _⟩ => v14_8
  | ⟨9, _⟩ => v14_9
  | ⟨10, _⟩ => v14_10
  | ⟨11, _⟩ => v14_11
  | ⟨12, _⟩ => v14_12
  | ⟨13, _⟩ => v14_13
  | ⟨14, _⟩ => v14_14
  | ⟨15, _⟩ => v14_15
  | ⟨n + 16, h⟩ => absurd h (by rw [len14]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP14 : LemmaP 14 :=
  lemmaP_of_certL2 14 10 16 (by norm_num) (by norm_num) gridP14 certLo14 certHi14 certE14
    (by rw [len14]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall14 i).1) (fun i => (vall14 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=15 F=16 (17 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP15 : List ℕ := [1024, 1546, 2250, 3203, 4510, 6341, 8944, 12657, 18057, 26107, 38470, 58148, 91009, 149489, 266995, 564421, 2163501]
set_option maxRecDepth 200000 in
noncomputable def certLo15 : List (List ℤ) := [[458752, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [458752, 48572, 47815, 46555, 44793, 42529, 39766, 36505, 32749, 28501, 23764, 18542, 12837, 6655, 0], [458752, 91949, 90471, 88013, 84581, 80185, 74839, 68556, 61354, 53252, 44269, 34429, 23755, 12270, 0], [458752, 131348, 129133, 125459, 120348, 113833, 105954, 96756, 86290, 74610, 61772, 47835, 32855, 16891, 0], [458752, 167706, 164697, 159723, 152842, 144133, 133687, 121603, 107989, 92951, 76597, 59029, 40346, 20641, 0], [458752, 201746, 197836, 191410, 182594, 171547, 158443, 143465, 126795, 108605, 89057, 68296, 46456, 23656, 0], [458752, 233633, 228666, 220578, 209613, 196059, 180216, 162369, 142785, 121698, 99314, 75812, 51343, 26035, 0], [458752, 263114, 256889, 246888, 233558, 217375, 198789, 178198, 155940, 132295, 107493, 81723, 55138, 27862, 0], [458752, 290362, 282597, 270381, 254472, 235587, 214331, 191193, 166556, 140718, 113907, 86304, 58048, 29250, 0], [458752, 315488, 305803, 291040, 272386, 250812, 227050, 201635, 174954, 147291, 118855, 89802, 60252, 30294, 0], [458752, 338500, 326410, 308791, 287331, 263202, 237191, 209820, 181447, 152316, 122602, 92431, 61897, 31068, 0], [458752, 359278, 344235, 323567, 299393, 272967, 245036, 216062, 186341, 156069, 125379, 94368, 63102, 31633, 0], [458752, 377619, 359130, 335413, 308782, 280406, 250920, 220689, 189936, 158806, 127393, 95765, 63969, 32038, 0], [458752, 393206, 371013, 344490, 315788, 285860, 255179, 224007, 192497, 160745, 128814, 96748, 64577, 32322, 0], [458752, 405965, 380129, 351206, 320861, 289754, 258192, 226338, 194287, 162095, 129801, 97429, 64997, 32517, 0], [458752, 415863, 386790, 355971, 324401, 292442, 260257, 227928, 195503, 163011, 130468, 97888, 65280, 32649, 0], [458752, 423212, 391495, 359260, 326814, 294262, 261648, 228996, 196318, 163623, 130914, 98195, 65469, 32736, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi15 : List (List ℤ) := certLo15.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE15 : List ℤ := [430453, 379285, 335853, 299384, 268807, 238743, 207818, 179037, 152376, 127602, 104605, 83553, 64591, 48419, 34981, 24536, 13621]
set_option maxRecDepth 200000 in
abbrev V15 (i : ℕ) : Prop := BndOK 15 (gridP15.getD i 0) 10 16 (certLo15.getD i []) (certHi15.getD i []) ∧
  CheckL2 15 (certLo15.getD i []) (UbZAt 15 16 gridP15 certHi15 i) (certE15.getD i 0)
set_option maxRecDepth 200000 in
theorem g15_0 : ∀ r, r < 8 → V15 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v15_0 : V15 0 := g15_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v15_1 : V15 1 := g15_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v15_2 : V15 2 := g15_0 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v15_3 : V15 3 := g15_0 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v15_4 : V15 4 := g15_0 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v15_5 : V15 5 := g15_0 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v15_6 : V15 6 := g15_0 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v15_7 : V15 7 := g15_0 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g15_1 : ∀ r, r < 8 → V15 (8 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v15_8 : V15 8 := g15_1 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v15_9 : V15 9 := g15_1 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v15_10 : V15 10 := g15_1 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v15_11 : V15 11 := g15_1 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v15_12 : V15 12 := g15_1 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v15_13 : V15 13 := g15_1 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v15_14 : V15 14 := g15_1 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v15_15 : V15 15 := g15_1 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g15_2 : ∀ r, r < 1 → V15 (16 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v15_16 : V15 16 := g15_2 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem len15 : gridP15.length = 17 := rfl
set_option maxRecDepth 200000 in
theorem vall15 : ∀ i : Fin gridP15.length, V15 i.1
  | ⟨0, _⟩ => v15_0
  | ⟨1, _⟩ => v15_1
  | ⟨2, _⟩ => v15_2
  | ⟨3, _⟩ => v15_3
  | ⟨4, _⟩ => v15_4
  | ⟨5, _⟩ => v15_5
  | ⟨6, _⟩ => v15_6
  | ⟨7, _⟩ => v15_7
  | ⟨8, _⟩ => v15_8
  | ⟨9, _⟩ => v15_9
  | ⟨10, _⟩ => v15_10
  | ⟨11, _⟩ => v15_11
  | ⟨12, _⟩ => v15_12
  | ⟨13, _⟩ => v15_13
  | ⟨14, _⟩ => v15_14
  | ⟨15, _⟩ => v15_15
  | ⟨16, _⟩ => v15_16
  | ⟨n + 17, h⟩ => absurd h (by rw [len15]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP15 : LemmaP 15 :=
  lemmaP_of_certL2 15 10 16 (by norm_num) (by norm_num) gridP15 certLo15 certHi15 certE15
    (by rw [len15]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall15 i).1) (fun i => (vall15 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=16 F=16 (18 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP16 : List ℕ := [1024, 1506, 2143, 2983, 4105, 5634, 7756, 10709, 14854, 20794, 29479, 42550, 62806, 95627, 152050, 258619, 498194, 1333371]
set_option maxRecDepth 200000 in
noncomputable def certLo16 : List (List ℤ) := [[491520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [491520, 48663, 48005, 46907, 45372, 43400, 40991, 38148, 34872, 31165, 27029, 22466, 17478, 12070, 6242, 0], [491520, 92397, 91111, 88972, 85982, 82150, 77484, 71992, 65687, 58582, 50691, 42028, 32610, 22454, 11577, 0], [491520, 132140, 130223, 127038, 122602, 116934, 110061, 102015, 92829, 82541, 71191, 58821, 45474, 31192, 16020, 0], [491520, 168900, 166313, 162028, 156081, 148524, 139417, 128829, 116833, 103508, 88933, 73187, 56347, 38489, 19683, 0], [491520, 203444, 200113, 194616, 187035, 177469, 166038, 152869, 138095, 121847, 104252, 85430, 65494, 44548, 22688, 0], [491520, 236120, 231931, 225062, 215665, 203928, 190058, 174264, 156752, 137712, 117320, 95734, 73092, 49520, 25124, 0], [491520, 266666, 261473, 253034, 241626, 227568, 211186, 192788, 172657, 151037, 128143, 104154, 79226, 53487, 27048, 0], [491520, 295029, 288640, 278396, 264773, 248273, 229364, 208457, 185897, 161968, 136903, 110888, 84077, 56595, 28541, 0], [491520, 321396, 313548, 301214, 285172, 266149, 244761, 221498, 196747, 170803, 143898, 116208, 87875, 59007, 29692, 0], [491520, 345773, 336119, 321392, 302774, 281232, 257498, 232107, 205446, 177801, 149380, 120341, 90801, 60853, 30567, 0], [491520, 368206, 356304, 338895, 317629, 293671, 267805, 240558, 212288, 183246, 153609, 123505, 93029, 62251, 31227, 0], [491520, 388537, 373895, 353614, 329768, 303609, 275897, 247103, 217531, 187383, 156799, 125878, 94691, 63290, 31716, 0], [491520, 406655, 388803, 365614, 339390, 311329, 282089, 252055, 221462, 190464, 159162, 127628, 95912, 64051, 32073, 0], [491520, 422332, 400966, 375034, 346753, 317134, 286689, 255700, 224336, 192704, 160873, 128891, 96791, 64597, 32329, 0], [491520, 435382, 410483, 382148, 352196, 321366, 290009, 258313, 226387, 194296, 162085, 129783, 97410, 64982, 32509, 0], [491520, 445756, 417616, 387324, 356088, 324359, 292341, 260140, 227814, 195402, 162925, 130400, 97839, 65248, 32633, 0], [491520, 453639, 422768, 390975, 358799, 326428, 293945, 261391, 228790, 196155, 163497, 130820, 98129, 65428, 32717, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi16 : List (List ℤ) := certLo16.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE16 : List ℤ := [463347, 411544, 366476, 328898, 297603, 268971, 238159, 208215, 180524, 154507, 130409, 107848, 87265, 68666, 52373, 38652, 27673, 18443]
set_option maxRecDepth 200000 in
abbrev V16 (i : ℕ) : Prop := BndOK 16 (gridP16.getD i 0) 10 16 (certLo16.getD i []) (certHi16.getD i []) ∧
  CheckL2 16 (certLo16.getD i []) (UbZAt 16 16 gridP16 certHi16 i) (certE16.getD i 0)
set_option maxRecDepth 200000 in
theorem g16_0 : ∀ r, r < 8 → V16 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v16_0 : V16 0 := g16_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v16_1 : V16 1 := g16_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v16_2 : V16 2 := g16_0 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v16_3 : V16 3 := g16_0 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v16_4 : V16 4 := g16_0 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v16_5 : V16 5 := g16_0 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v16_6 : V16 6 := g16_0 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v16_7 : V16 7 := g16_0 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g16_1 : ∀ r, r < 8 → V16 (8 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v16_8 : V16 8 := g16_1 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v16_9 : V16 9 := g16_1 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v16_10 : V16 10 := g16_1 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v16_11 : V16 11 := g16_1 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v16_12 : V16 12 := g16_1 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v16_13 : V16 13 := g16_1 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v16_14 : V16 14 := g16_1 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v16_15 : V16 15 := g16_1 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g16_2 : ∀ r, r < 2 → V16 (16 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v16_16 : V16 16 := g16_2 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v16_17 : V16 17 := g16_2 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem len16 : gridP16.length = 18 := rfl
set_option maxRecDepth 200000 in
theorem vall16 : ∀ i : Fin gridP16.length, V16 i.1
  | ⟨0, _⟩ => v16_0
  | ⟨1, _⟩ => v16_1
  | ⟨2, _⟩ => v16_2
  | ⟨3, _⟩ => v16_3
  | ⟨4, _⟩ => v16_4
  | ⟨5, _⟩ => v16_5
  | ⟨6, _⟩ => v16_6
  | ⟨7, _⟩ => v16_7
  | ⟨8, _⟩ => v16_8
  | ⟨9, _⟩ => v16_9
  | ⟨10, _⟩ => v16_10
  | ⟨11, _⟩ => v16_11
  | ⟨12, _⟩ => v16_12
  | ⟨13, _⟩ => v16_13
  | ⟨14, _⟩ => v16_14
  | ⟨15, _⟩ => v16_15
  | ⟨16, _⟩ => v16_16
  | ⟨17, _⟩ => v16_17
  | ⟨n + 18, h⟩ => absurd h (by rw [len16]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP16 : LemmaP 16 :=
  lemmaP_of_certL2 16 10 16 (by norm_num) (by norm_num) gridP16 certLo16 certHi16 certE16
    (by rw [len16]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall16 i).1) (fun i => (vall16 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=17 F=16 (20 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP17 : List ℕ := [1024, 1470, 2048, 2799, 3779, 5084, 6849, 9253, 12536, 17081, 23511, 32752, 46411, 67179, 99975, 154720, 253048, 455957, 1018925, 6309502]
set_option maxRecDepth 200000 in
noncomputable def certLo17 : List (List ℤ) := [[524288, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [524288, 48592, 48015, 47054, 45709, 43980, 41869, 39376, 36503, 33251, 29620, 25613, 21232, 16478, 11353, 5859, 0], [524288, 92483, 91358, 89484, 86866, 83508, 79414, 74593, 69050, 62796, 55840, 48192, 39864, 30868, 21216, 10922, 0], [524288, 132705, 131030, 128246, 124362, 119392, 113356, 106272, 98166, 89064, 78994, 67986, 56071, 43282, 29652, 15214, 0], [524288, 169918, 167668, 163936, 158746, 152132, 144135, 134801, 124185, 112340, 99327, 85203, 70030, 53865, 36769, 18795, 0], [524288, 204981, 202103, 197343, 190752, 182397, 172360, 160729, 147601, 133073, 117244, 100208, 82059, 62884, 42766, 21780, 0], [524288, 238241, 234654, 228746, 220613, 210381, 198193, 184198, 168551, 151402, 132893, 113158, 92320, 70489, 47767, 24244, 0], [524288, 269631, 265226, 258016, 248174, 235916, 221471, 205072, 186940, 167280, 146279, 124100, 100889, 76771, 51855, 26237, 0], [524288, 298956, 293597, 284903, 273174, 258754, 241987, 223200, 202684, 180692, 157443, 133118, 107874, 81840, 55124, 27818, 0], [524288, 326327, 319834, 309434, 295624, 278922, 259809, 238702, 215952, 191845, 166614, 140447, 113496, 85884, 57712, 29061, 0], [524288, 351930, 344054, 331681, 315592, 296522, 275086, 251779, 226986, 201004, 174064, 146343, 117980, 89086, 59746, 30032, 0], [524288, 375672, 366098, 351471, 332954, 311508, 287859, 262542, 235947, 208358, 179987, 150992, 121491, 91577, 61321, 30781, 0], [524288, 397625, 385950, 368795, 347769, 324021, 298335, 271242, 243103, 214174, 184633, 154613, 124210, 93497, 62530, 31353, 0], [524288, 417668, 403434, 383554, 360052, 334179, 306700, 278099, 248686, 218673, 188204, 157380, 126278, 94951, 63442, 31784, 0], [524288, 435658, 418418, 395749, 369935, 342193, 313205, 283372, 252943, 222081, 190893, 159456, 127824, 96035, 64121, 32103, 0], [524288, 451445, 430866, 405513, 377653, 348345, 318138, 287336, 256122, 224612, 192883, 160986, 128960, 96830, 64617, 32337, 0], [524288, 464764, 440765, 413012, 383455, 352907, 321760, 290226, 258427, 226441, 194316, 162086, 129775, 97399, 64972, 32503, 0], [524288, 475581, 448354, 418592, 387697, 356205, 324360, 292290, 260068, 227738, 195330, 162863, 130350, 97800, 65222, 32621, 0], [524288, 483988, 453957, 422613, 390714, 358531, 326183, 293732, 261210, 228640, 196034, 163401, 130748, 98078, 65395, 32702, 0], [524288, 490253, 457961, 425432, 392808, 360136, 327437, 294720, 261992, 229256, 196515, 163769, 131019, 98267, 65513, 32757, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi17 : List (List ℤ) := certLo17.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE17 : List ℤ := [495522, 443186, 398160, 359033, 326812, 298394, 268366, 237833, 209074, 182466, 157066, 133573, 111540, 91206, 72819, 56350, 42373, 30918, 21956, 10820]
set_option maxRecDepth 200000 in
abbrev V17 (i : ℕ) : Prop := BndOK 17 (gridP17.getD i 0) 10 16 (certLo17.getD i []) (certHi17.getD i []) ∧
  CheckL2 17 (certLo17.getD i []) (UbZAt 17 16 gridP17 certHi17 i) (certE17.getD i 0)
set_option maxRecDepth 200000 in
theorem g17_0 : ∀ r, r < 8 → V17 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v17_0 : V17 0 := g17_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v17_1 : V17 1 := g17_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v17_2 : V17 2 := g17_0 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v17_3 : V17 3 := g17_0 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v17_4 : V17 4 := g17_0 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v17_5 : V17 5 := g17_0 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v17_6 : V17 6 := g17_0 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v17_7 : V17 7 := g17_0 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g17_1 : ∀ r, r < 8 → V17 (8 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v17_8 : V17 8 := g17_1 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v17_9 : V17 9 := g17_1 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v17_10 : V17 10 := g17_1 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v17_11 : V17 11 := g17_1 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v17_12 : V17 12 := g17_1 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v17_13 : V17 13 := g17_1 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v17_14 : V17 14 := g17_1 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v17_15 : V17 15 := g17_1 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g17_2 : ∀ r, r < 4 → V17 (16 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v17_16 : V17 16 := g17_2 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v17_17 : V17 17 := g17_2 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v17_18 : V17 18 := g17_2 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v17_19 : V17 19 := g17_2 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem len17 : gridP17.length = 20 := rfl
set_option maxRecDepth 200000 in
theorem vall17 : ∀ i : Fin gridP17.length, V17 i.1
  | ⟨0, _⟩ => v17_0
  | ⟨1, _⟩ => v17_1
  | ⟨2, _⟩ => v17_2
  | ⟨3, _⟩ => v17_3
  | ⟨4, _⟩ => v17_4
  | ⟨5, _⟩ => v17_5
  | ⟨6, _⟩ => v17_6
  | ⟨7, _⟩ => v17_7
  | ⟨8, _⟩ => v17_8
  | ⟨9, _⟩ => v17_9
  | ⟨10, _⟩ => v17_10
  | ⟨11, _⟩ => v17_11
  | ⟨12, _⟩ => v17_12
  | ⟨13, _⟩ => v17_13
  | ⟨14, _⟩ => v17_14
  | ⟨15, _⟩ => v17_15
  | ⟨16, _⟩ => v17_16
  | ⟨17, _⟩ => v17_17
  | ⟨18, _⟩ => v17_18
  | ⟨19, _⟩ => v17_19
  | ⟨n + 20, h⟩ => absurd h (by rw [len17]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP17 : LemmaP 17 :=
  lemmaP_of_certL2 17 10 16 (by norm_num) (by norm_num) gridP17 certLo17 certHi17 certE17
    (by rw [len17]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall17 i).1) (fun i => (vall17 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=18 F=16 (21 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP18 : List ℕ := [1024, 1439, 1971, 2647, 3515, 4642, 6138, 8137, 10801, 14395, 19314, 26165, 35904, 50004, 71061, 103682, 156454, 247748, 423955, 843816, 2658948]
set_option maxRecDepth 200000 in
noncomputable def certLo18 : List (List ℤ) := [[557056, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [557056, 48530, 48021, 47172, 45983, 44456, 42590, 40387, 37847, 34970, 31759, 28213, 24335, 20125, 15585, 10717, 5521, 0], [557056, 92796, 91801, 90142, 87824, 84848, 81219, 76941, 72019, 66461, 60272, 53460, 46034, 38001, 29372, 20155, 10361, 0], [557056, 133278, 131801, 129342, 125911, 121516, 116170, 109887, 102684, 94581, 85596, 75753, 65073, 53582, 41304, 28263, 14487, 0], [557056, 170916, 168939, 165655, 161082, 155242, 148164, 139881, 130429, 119851, 108188, 95486, 81790, 67146, 51599, 35197, 17983, 0], [557056, 206293, 203780, 199615, 193834, 186481, 177612, 167292, 155588, 142573, 128323, 112910, 96410, 78894, 60431, 41087, 20923, 0], [557056, 240065, 236954, 231815, 224712, 215729, 204964, 192526, 178529, 163088, 146316, 128322, 109209, 89074, 68007, 46089, 23397, 0], [557056, 272171, 268381, 262147, 253583, 242833, 230060, 215434, 199126, 181300, 162111, 141702, 120202, 97728, 74383, 50261, 25442, 0], [557056, 302290, 297723, 290256, 280084, 267440, 252573, 235732, 217152, 197047, 175611, 153012, 129397, 104895, 79616, 53655, 27092, 0], [557056, 330570, 325096, 316224, 304273, 289602, 272573, 253520, 232742, 210499, 187009, 162459, 137003, 110771, 83871, 56394, 28415, 0], [557056, 357114, 350561, 340074, 326158, 309342, 290114, 268895, 246038, 221831, 196507, 170253, 143223, 115538, 87298, 58586, 29468, 0], [557056, 381997, 374138, 361789, 345726, 326680, 305267, 281980, 257205, 231238, 204311, 176602, 148249, 119364, 90033, 60326, 30299, 0], [557056, 405248, 395790, 381310, 362945, 341641, 318121, 292918, 266423, 238922, 210628, 181701, 152260, 122399, 92191, 61693, 30950, 0], [557056, 426754, 415335, 398473, 377725, 354224, 328752, 301840, 273858, 245062, 215637, 185717, 155401, 124766, 93867, 62751, 31452, 0], [557056, 446530, 432726, 413278, 390154, 364595, 337376, 308989, 279756, 249894, 219553, 188841, 157834, 126591, 95156, 63562, 31837, 0], [557056, 464469, 447845, 425714, 400330, 372927, 344208, 314592, 284341, 253625, 222561, 191230, 159688, 127978, 96133, 64176, 32127, 0], [557056, 480336, 460551, 435802, 408387, 379414, 349464, 318864, 287813, 256437, 224819, 193016, 161070, 129010, 96858, 64631, 32341, 0], [557056, 493957, 470863, 443715, 414575, 384327, 353405, 322045, 290385, 258511, 226479, 194327, 162083, 129765, 97388, 64963, 32498, 0], [557056, 505222, 478924, 449717, 419185, 387945, 356286, 324358, 292247, 260008, 227675, 195270, 162809, 130306, 97767, 65200, 32610, 0], [557056, 514144, 484986, 454119, 422519, 390540, 358340, 326000, 293566, 261066, 228518, 195933, 163321, 130686, 98034, 65367, 32688, 0], [557056, 520927, 489398, 457260, 424873, 392360, 359775, 327144, 294483, 261801, 229103, 196393, 163675, 130949, 98218, 65482, 32742, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi18 : List (List ℤ) := certLo18.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE18 : List ℤ := [527699, 476018, 428902, 389316, 355394, 327222, 298534, 267542, 238197, 210583, 184624, 160185, 136911, 115417, 95487, 77072, 60610, 46316, 34358, 24819, 15234]
set_option maxRecDepth 200000 in
abbrev V18 (i : ℕ) : Prop := BndOK 18 (gridP18.getD i 0) 10 16 (certLo18.getD i []) (certHi18.getD i []) ∧
  CheckL2 18 (certLo18.getD i []) (UbZAt 18 16 gridP18 certHi18 i) (certE18.getD i 0)
set_option maxRecDepth 200000 in
theorem g18_0 : ∀ r, r < 8 → V18 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v18_0 : V18 0 := g18_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v18_1 : V18 1 := g18_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v18_2 : V18 2 := g18_0 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v18_3 : V18 3 := g18_0 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v18_4 : V18 4 := g18_0 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v18_5 : V18 5 := g18_0 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v18_6 : V18 6 := g18_0 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v18_7 : V18 7 := g18_0 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g18_1 : ∀ r, r < 8 → V18 (8 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v18_8 : V18 8 := g18_1 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v18_9 : V18 9 := g18_1 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v18_10 : V18 10 := g18_1 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v18_11 : V18 11 := g18_1 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v18_12 : V18 12 := g18_1 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v18_13 : V18 13 := g18_1 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v18_14 : V18 14 := g18_1 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v18_15 : V18 15 := g18_1 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g18_2 : ∀ r, r < 5 → V18 (16 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v18_16 : V18 16 := g18_2 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v18_17 : V18 17 := g18_2 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v18_18 : V18 18 := g18_2 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v18_19 : V18 19 := g18_2 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v18_20 : V18 20 := g18_2 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem len18 : gridP18.length = 21 := rfl
set_option maxRecDepth 200000 in
theorem vall18 : ∀ i : Fin gridP18.length, V18 i.1
  | ⟨0, _⟩ => v18_0
  | ⟨1, _⟩ => v18_1
  | ⟨2, _⟩ => v18_2
  | ⟨3, _⟩ => v18_3
  | ⟨4, _⟩ => v18_4
  | ⟨5, _⟩ => v18_5
  | ⟨6, _⟩ => v18_6
  | ⟨7, _⟩ => v18_7
  | ⟨8, _⟩ => v18_8
  | ⟨9, _⟩ => v18_9
  | ⟨10, _⟩ => v18_10
  | ⟨11, _⟩ => v18_11
  | ⟨12, _⟩ => v18_12
  | ⟨13, _⟩ => v18_13
  | ⟨14, _⟩ => v18_14
  | ⟨15, _⟩ => v18_15
  | ⟨16, _⟩ => v18_16
  | ⟨17, _⟩ => v18_17
  | ⟨18, _⟩ => v18_18
  | ⟨19, _⟩ => v18_19
  | ⟨20, _⟩ => v18_20
  | ⟨n + 21, h⟩ => absurd h (by rw [len18]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP18 : LemmaP 18 :=
  lemmaP_of_certL2 18 10 16 (by norm_num) (by norm_num) gridP18 certLo18 certHi18 certE18
    (by rw [len18]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall18 i).1) (fun i => (vall18 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=19 F=16 (23 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP19 : List ℕ := [1024, 1414, 1904, 2520, 3299, 4291, 5576, 7272, 9496, 12431, 16356, 21659, 28947, 39164, 53820, 75295, 107855, 159251, 245228, 402070, 738507, 1788420, 66958264]
set_option maxRecDepth 200000 in
noncomputable def certLo19 : List (List ℤ) := [[589824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [589824, 48687, 48231, 47472, 46410, 45044, 43377, 41406, 39135, 36562, 33689, 30516, 27044, 23275, 19209, 14847, 10191, 5241, 0], [589824, 93030, 92143, 90665, 88598, 85944, 82707, 78888, 74492, 69524, 63988, 57890, 51235, 44030, 36281, 27997, 19183, 9848, 0], [589824, 133889, 132575, 130386, 127330, 123412, 118641, 113028, 106584, 99324, 91262, 82414, 72797, 62430, 51330, 39517, 27011, 13832, 0], [589824, 171973, 170219, 167303, 163237, 158037, 151724, 144321, 135855, 126356, 115855, 104387, 91985, 78687, 64527, 49543, 33770, 17244, 0], [589824, 207754, 205534, 201851, 196728, 190197, 182297, 173075, 162581, 150867, 137992, 124012, 108986, 92972, 76027, 58204, 39559, 20141, 0], [589824, 241819, 239090, 234571, 228308, 220357, 210789, 199681, 187118, 173188, 157977, 141574, 124064, 105528, 86043, 65682, 44513, 22599, 0], [589824, 274557, 271254, 265802, 258278, 248782, 237429, 224343, 209655, 193493, 175983, 157244, 137388, 116519, 94731, 72111, 48737, 24678, 0], [589824, 305498, 301544, 295049, 286140, 274979, 261745, 246625, 229802, 211455, 191745, 170822, 148822, 125863, 102052, 77482, 52237, 26388, 0], [589824, 334646, 329948, 322275, 311838, 298886, 283685, 266496, 247564, 227112, 205338, 182414, 158490, 133694, 108137, 81913, 55104, 27780, 0], [589824, 362146, 356577, 347561, 335429, 320557, 303315, 284049, 263063, 240619, 216939, 192210, 166587, 140199, 113154, 85542, 57438, 28906, 0], [589824, 387983, 381384, 370828, 356831, 339927, 320609, 299303, 276364, 252079, 226683, 200363, 173272, 145530, 117239, 88479, 59318, 29809, 0], [589824, 412250, 404411, 392088, 376054, 357035, 335648, 312384, 287629, 261681, 234770, 207074, 178734, 149860, 120538, 90840, 60821, 30528, 0], [589824, 434993, 425644, 411303, 393082, 371914, 348518, 323425, 297027, 269611, 241392, 212530, 183148, 153339, 123177, 92720, 62015, 31098, 0], [589824, 456207, 445008, 428399, 407894, 384610, 359326, 332576, 304733, 276056, 246734, 216904, 186667, 156100, 125264, 94202, 62953, 31544, 0], [589824, 475740, 462303, 443230, 420436, 395156, 368169, 339975, 310903, 281177, 250953, 220340, 189420, 158253, 126885, 95351, 63678, 31888, 0], [589824, 493541, 477456, 455809, 430818, 403727, 375258, 345844, 315759, 285182, 254234, 223002, 191545, 159910, 128130, 96231, 64232, 32151, 0], [589824, 509438, 490359, 466163, 439164, 410506, 380799, 350392, 319496, 288248, 256737, 225025, 193156, 161163, 129069, 96894, 64650, 32349, 0], [589824, 523262, 500997, 474422, 445683, 415726, 385024, 353835, 322311, 290548, 258608, 226533, 194355, 162094, 129767, 97385, 64959, 32495, 0], [589824, 534856, 509445, 480786, 450616, 419632, 388161, 356377, 324381, 292234, 259976, 227635, 195229, 162772, 130274, 97742, 65183, 32601, 0], [589824, 544228, 515931, 485549, 454256, 422487, 390440, 358217, 325874, 293447, 260959, 228425, 195855, 163257, 130636, 97997, 65343, 32677, 0], [589824, 551510, 520750, 489015, 456875, 424528, 392063, 359522, 326931, 294305, 261653, 228982, 196296, 163599, 130892, 98177, 65456, 32730, 0], [589824, 556902, 524191, 491452, 458701, 425944, 393185, 360423, 327659, 294895, 262130, 229365, 196599, 163833, 131067, 98300, 65533, 32766, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi19 : List (List ℤ) := certLo19.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE19 : List ℤ := [561023, 507346, 460476, 419950, 384592, 354934, 328450, 297783, 267688, 239341, 212209, 186796, 162910, 140414, 119012, 99261, 81031, 64570, 50047, 37773, 27772, 19856, 8575]
set_option maxRecDepth 200000 in
abbrev V19 (i : ℕ) : Prop := BndOK 19 (gridP19.getD i 0) 10 16 (certLo19.getD i []) (certHi19.getD i []) ∧
  CheckL2 19 (certLo19.getD i []) (UbZAt 19 16 gridP19 certHi19 i) (certE19.getD i 0)
set_option maxRecDepth 200000 in
theorem g19_0 : ∀ r, r < 8 → V19 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v19_0 : V19 0 := g19_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v19_1 : V19 1 := g19_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v19_2 : V19 2 := g19_0 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v19_3 : V19 3 := g19_0 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v19_4 : V19 4 := g19_0 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v19_5 : V19 5 := g19_0 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v19_6 : V19 6 := g19_0 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v19_7 : V19 7 := g19_0 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g19_1 : ∀ r, r < 8 → V19 (8 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v19_8 : V19 8 := g19_1 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v19_9 : V19 9 := g19_1 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v19_10 : V19 10 := g19_1 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v19_11 : V19 11 := g19_1 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v19_12 : V19 12 := g19_1 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v19_13 : V19 13 := g19_1 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v19_14 : V19 14 := g19_1 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v19_15 : V19 15 := g19_1 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g19_2 : ∀ r, r < 7 → V19 (16 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v19_16 : V19 16 := g19_2 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v19_17 : V19 17 := g19_2 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v19_18 : V19 18 := g19_2 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v19_19 : V19 19 := g19_2 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v19_20 : V19 20 := g19_2 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v19_21 : V19 21 := g19_2 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v19_22 : V19 22 := g19_2 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem len19 : gridP19.length = 23 := rfl
set_option maxRecDepth 200000 in
theorem vall19 : ∀ i : Fin gridP19.length, V19 i.1
  | ⟨0, _⟩ => v19_0
  | ⟨1, _⟩ => v19_1
  | ⟨2, _⟩ => v19_2
  | ⟨3, _⟩ => v19_3
  | ⟨4, _⟩ => v19_4
  | ⟨5, _⟩ => v19_5
  | ⟨6, _⟩ => v19_6
  | ⟨7, _⟩ => v19_7
  | ⟨8, _⟩ => v19_8
  | ⟨9, _⟩ => v19_9
  | ⟨10, _⟩ => v19_10
  | ⟨11, _⟩ => v19_11
  | ⟨12, _⟩ => v19_12
  | ⟨13, _⟩ => v19_13
  | ⟨14, _⟩ => v19_14
  | ⟨15, _⟩ => v19_15
  | ⟨16, _⟩ => v19_16
  | ⟨17, _⟩ => v19_17
  | ⟨18, _⟩ => v19_18
  | ⟨19, _⟩ => v19_19
  | ⟨20, _⟩ => v19_20
  | ⟨21, _⟩ => v19_21
  | ⟨22, _⟩ => v19_22
  | ⟨n + 23, h⟩ => absurd h (by rw [len19]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP19 : LemmaP 19 :=
  lemmaP_of_certL2 19 10 16 (by norm_num) (by norm_num) gridP19 certLo19 certHi19 certE19
    (by rw [len19]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall19 i).1) (fun i => (vall19 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=20 F=16 (24 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP20 : List ℕ := [1024, 1390, 1845, 2411, 3114, 3998, 5118, 6567, 8446, 10889, 14072, 18273, 23903, 31544, 42118, 57081, 78694, 110968, 160823, 241747, 383360, 662825, 1378624, 5728579]
set_option maxRecDepth 200000 in
noncomputable def certLo20 : List (List ℤ) := [[622592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [622592, 48619, 48211, 47531, 46580, 45358, 43864, 42099, 40065, 37760, 35185, 32342, 29231, 25851, 22205, 18293, 14115, 9673, 4968, 0], [622592, 93179, 92383, 91059, 89206, 86826, 83922, 80495, 76548, 72085, 67109, 61624, 55634, 49144, 42159, 34684, 26725, 18287, 9376, 0], [622592, 134445, 133267, 131306, 128566, 125050, 120767, 115723, 109927, 103389, 96120, 88132, 79437, 70050, 59983, 49253, 37873, 25861, 13231, 0], [622592, 172832, 171265, 168659, 165021, 160365, 154704, 148056, 140439, 131877, 122392, 112011, 100759, 88665, 75756, 62061, 47609, 32429, 16550, 0], [622592, 209051, 207075, 203793, 199221, 193383, 186306, 178025, 168575, 157998, 146335, 133632, 119934, 105288, 89738, 73331, 56112, 38122, 19405, 0], [622592, 243408, 240991, 236985, 231419, 224334, 215781, 205815, 194501, 181902, 168089, 153130, 137093, 120047, 102055, 83180, 63483, 43019, 21841, 0], [622592, 276467, 273562, 268755, 262101, 253668, 243539, 231804, 218562, 203912, 187954, 170786, 152501, 133188, 112931, 91807, 69889, 47242, 23927, 0], [622592, 308053, 304598, 298901, 291050, 281156, 269349, 255768, 240553, 223846, 205782, 186488, 166082, 144672, 122356, 99223, 75353, 50818, 25681, 0], [622592, 338027, 333948, 327253, 318083, 306610, 293029, 277539, 260335, 241600, 221507, 200208, 177842, 154531, 130383, 105491, 79939, 53799, 27134, 0], [622592, 366268, 361477, 353659, 343035, 329868, 314434, 297004, 277829, 257138, 235132, 211986, 187850, 162854, 137108, 110706, 83731, 56249, 28322, 0], [622592, 392933, 387313, 378218, 365990, 351008, 333653, 314271, 293173, 270621, 246839, 222014, 196301, 169829, 142706, 115021, 86850, 58255, 29290, 0], [622592, 418141, 411541, 400983, 386982, 370073, 350750, 329439, 306493, 282202, 256800, 230474, 203377, 175630, 147334, 118569, 89402, 59889, 30075, 0], [622592, 441869, 434096, 421863, 405929, 387011, 365720, 342544, 317869, 291993, 265146, 237509, 209221, 180393, 151113, 121453, 91469, 61207, 30707, 0], [622592, 464179, 454985, 440843, 422830, 401861, 378645, 353714, 327458, 300168, 272060, 243295, 213999, 184268, 154175, 123780, 93131, 62264, 31212, 0], [622592, 485080, 474153, 457862, 437666, 414661, 389620, 363079, 335416, 306895, 277707, 247995, 217861, 187385, 156629, 125640, 94455, 63104, 31613, 0], [622592, 504440, 491418, 472780, 450376, 425427, 398716, 370753, 341876, 312315, 282231, 251740, 220925, 189851, 158564, 127102, 95494, 63762, 31926, 0], [622592, 522233, 506721, 485602, 461046, 434306, 406119, 376935, 347039, 316619, 285805, 254686, 223328, 191778, 160073, 128240, 96301, 64272, 32168, 0], [622592, 538247, 519895, 496287, 469737, 441422, 411983, 381788, 351065, 319959, 288567, 256956, 225173, 193255, 161227, 129109, 96916, 64661, 32353, 0], [622592, 552314, 530898, 504928, 476619, 446978, 416516, 385514, 354139, 322498, 290660, 258671, 226565, 194367, 162095, 129762, 97378, 64952, 32491, 0], [622592, 564304, 539792, 511705, 481920, 451208, 419939, 388311, 356438, 324391, 292216, 259944, 227596, 195190, 162736, 130243, 97719, 65167, 32593, 0], [622592, 574122, 546712, 516842, 485878, 454337, 422456, 390359, 358115, 325768, 293346, 260867, 228344, 195786, 163200, 130592, 97965, 65322, 32666, 0], [622592, 581898, 551948, 520647, 488775, 456611, 424276, 391835, 359321, 326758, 294157, 261528, 228878, 196212, 163532, 130841, 98140, 65433, 32719, 0], [622592, 587845, 555802, 523401, 490854, 458233, 425571, 392882, 360176, 327457, 294730, 261995, 229256, 196512, 163765, 131016, 98264, 65511, 32756, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi20 : List (List ℤ) := certLo20.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE20 : List ℤ := [593156, 539650, 492507, 450109, 414362, 382863, 356545, 327832, 297881, 268181, 240443, 214433, 189550, 166197, 144184, 123177, 103717, 85484, 68883, 54150, 41391, 30918, 22576, 12510]
set_option maxRecDepth 200000 in
abbrev V20 (i : ℕ) : Prop := BndOK 20 (gridP20.getD i 0) 10 16 (certLo20.getD i []) (certHi20.getD i []) ∧
  CheckL2 20 (certLo20.getD i []) (UbZAt 20 16 gridP20 certHi20 i) (certE20.getD i 0)
set_option maxRecDepth 200000 in
theorem g20_0 : ∀ r, r < 8 → V20 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v20_0 : V20 0 := g20_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v20_1 : V20 1 := g20_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v20_2 : V20 2 := g20_0 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v20_3 : V20 3 := g20_0 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v20_4 : V20 4 := g20_0 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v20_5 : V20 5 := g20_0 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v20_6 : V20 6 := g20_0 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v20_7 : V20 7 := g20_0 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g20_1 : ∀ r, r < 8 → V20 (8 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v20_8 : V20 8 := g20_1 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v20_9 : V20 9 := g20_1 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v20_10 : V20 10 := g20_1 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v20_11 : V20 11 := g20_1 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v20_12 : V20 12 := g20_1 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v20_13 : V20 13 := g20_1 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v20_14 : V20 14 := g20_1 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v20_15 : V20 15 := g20_1 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g20_2 : ∀ r, r < 8 → V20 (16 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v20_16 : V20 16 := g20_2 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v20_17 : V20 17 := g20_2 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v20_18 : V20 18 := g20_2 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v20_19 : V20 19 := g20_2 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v20_20 : V20 20 := g20_2 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v20_21 : V20 21 := g20_2 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v20_22 : V20 22 := g20_2 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v20_23 : V20 23 := g20_2 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem len20 : gridP20.length = 24 := rfl
set_option maxRecDepth 200000 in
theorem vall20 : ∀ i : Fin gridP20.length, V20 i.1
  | ⟨0, _⟩ => v20_0
  | ⟨1, _⟩ => v20_1
  | ⟨2, _⟩ => v20_2
  | ⟨3, _⟩ => v20_3
  | ⟨4, _⟩ => v20_4
  | ⟨5, _⟩ => v20_5
  | ⟨6, _⟩ => v20_6
  | ⟨7, _⟩ => v20_7
  | ⟨8, _⟩ => v20_8
  | ⟨9, _⟩ => v20_9
  | ⟨10, _⟩ => v20_10
  | ⟨11, _⟩ => v20_11
  | ⟨12, _⟩ => v20_12
  | ⟨13, _⟩ => v20_13
  | ⟨14, _⟩ => v20_14
  | ⟨15, _⟩ => v20_15
  | ⟨16, _⟩ => v20_16
  | ⟨17, _⟩ => v20_17
  | ⟨18, _⟩ => v20_18
  | ⟨19, _⟩ => v20_19
  | ⟨20, _⟩ => v20_20
  | ⟨21, _⟩ => v20_21
  | ⟨22, _⟩ => v20_22
  | ⟨23, _⟩ => v20_23
  | ⟨n + 24, h⟩ => absurd h (by rw [len20]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP20 : LemmaP 20 :=
  lemmaP_of_certL2 20 10 16 (by norm_num) (by norm_num) gridP20 certLo20 certHi20 certE20
    (by rw [len20]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall20 i).1) (fun i => (vall20 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=21 F=16 (25 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP21 : List ℕ := [1024, 1370, 1794, 2315, 2954, 3745, 4734, 5991, 7599, 9660, 12308, 15735, 20232, 26199, 34215, 45190, 60469, 82250, 114158, 162388, 238754, 367252, 606260, 1141560, 3086829]
set_option maxRecDepth 200000 in
noncomputable def certLo21 : List (List ℤ) := [[655360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [655360, 48706, 48338, 47724, 46865, 45761, 44411, 42817, 40978, 38895, 36568, 33998, 31185, 28129, 24831, 21292, 17513, 13493, 9233, 4735, 0], [655360, 93375, 92658, 91463, 89791, 87643, 85021, 81926, 78361, 74328, 69829, 64868, 59447, 53570, 47240, 40462, 33240, 25578, 17481, 8953, 0], [655360, 134851, 133790, 132023, 129553, 126384, 122520, 117967, 112732, 106820, 100242, 93004, 85118, 76594, 67441, 57672, 47298, 36331, 24784, 12669, 0], [655360, 173519, 172111, 169768, 166497, 162305, 157204, 151205, 144324, 136577, 127982, 118557, 108324, 97303, 85516, 72986, 59736, 45789, 31168, 15897, 0], [655360, 209999, 208230, 205289, 201189, 195945, 189580, 182116, 173581, 164006, 153423, 141866, 129370, 115973, 101710, 86619, 70736, 54098, 36740, 18696, 0], [655360, 244717, 242562, 238985, 234008, 227660, 219977, 211002, 200779, 189361, 176798, 163146, 148459, 132792, 116198, 98731, 80440, 61376, 41586, 21113, 0], [655360, 278126, 275549, 271278, 265351, 257817, 248735, 238173, 226204, 212904, 198352, 182627, 165806, 147963, 129170, 109495, 89003, 67753, 45801, 23201, 0], [655360, 310227, 307178, 302141, 295173, 286355, 275780, 263550, 249775, 234564, 218027, 200268, 181390, 161486, 140644, 118945, 96465, 73271, 49426, 24985, 0], [655360, 340864, 337288, 331397, 323286, 313078, 300915, 286945, 271322, 254194, 235704, 215985, 195159, 173339, 150624, 127105, 102864, 77973, 52494, 26486, 0], [655360, 369928, 365755, 358909, 349540, 337834, 323993, 308227, 290739, 271719, 251343, 229768, 207134, 183566, 159172, 134047, 108272, 81922, 55057, 27734, 0], [655360, 397448, 392591, 384669, 373913, 360593, 344994, 327393, 308047, 287188, 265019, 241717, 217433, 192296, 166418, 139893, 112801, 85211, 57181, 28763, 0], [655360, 423570, 417916, 408770, 396477, 381424, 363993, 344535, 323362, 300739, 276890, 252001, 226228, 199700, 172526, 144793, 116577, 87940, 58937, 29610, 0], [655360, 448296, 441704, 431158, 417171, 400276, 380967, 359667, 336732, 312451, 287058, 260740, 233649, 205909, 177617, 148857, 119695, 90185, 60375, 30302, 0], [655360, 471614, 463905, 451762, 435927, 417110, 395914, 372827, 348233, 322430, 295648, 268069, 239833, 211053, 181816, 152194, 122245, 92015, 61544, 30863, 0], [655360, 493596, 484540, 470578, 452753, 431966, 408916, 384133, 358009, 330835, 302829, 274156, 244941, 215281, 185252, 154915, 124317, 93498, 62489, 31315, 0], [655360, 514176, 503492, 487489, 467576, 444827, 420011, 393666, 366171, 337796, 308735, 279133, 249096, 218706, 188026, 157105, 125981, 94686, 63244, 31676, 0], [655360, 533342, 520692, 502450, 480407, 455767, 429317, 401573, 372880, 343476, 313526, 283151, 252437, 221451, 190243, 158850, 127304, 95628, 63842, 31962, 0], [655360, 551015, 536030, 515411, 491274, 464875, 436964, 408006, 378296, 348033, 317351, 286345, 255085, 223620, 191990, 160223, 128343, 96367, 64311, 32185, 0], [655360, 567035, 549374, 526341, 500238, 472269, 443101, 413124, 382577, 351616, 320346, 288838, 257145, 225304, 193344, 161285, 129145, 96937, 64672, 32357, 0], [655360, 581286, 560692, 535326, 507455, 478140, 447925, 417118, 385899, 354386, 322653, 290754, 258725, 226593, 194379, 162096, 129757, 97372, 64947, 32488, 0], [655360, 593587, 569976, 542480, 513098, 482675, 451622, 420160, 388419, 356479, 324393, 292195, 259912, 227560, 195154, 162703, 130215, 97697, 65152, 32585, 0], [655360, 603857, 577346, 548010, 517393, 486094, 454391, 422429, 390292, 358031, 325680, 293260, 260788, 228273, 195725, 163150, 130552, 97935, 65303, 32657, 0], [655360, 612118, 583006, 552164, 520580, 488611, 456419, 424085, 391656, 359160, 326614, 294032, 261422, 228789, 196138, 163473, 130795, 98108, 65412, 32709, 0], [655360, 618561, 587248, 555222, 522904, 490437, 457885, 425279, 392637, 359970, 327285, 294586, 261876, 229158, 196434, 163704, 130969, 98231, 65490, 32746, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi21 : List (List ℤ) := certLo21.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE21 : List ℤ := [626196, 571337, 523578, 480422, 443503, 411564, 384536, 357517, 327897, 298152, 269540, 242757, 217093, 192583, 169590, 147638, 127045, 107712, 89629, 73134, 58223, 45216, 34236, 25388, 17138]
set_option maxRecDepth 200000 in
abbrev V21 (i : ℕ) : Prop := BndOK 21 (gridP21.getD i 0) 10 16 (certLo21.getD i []) (certHi21.getD i []) ∧
  CheckL2 21 (certLo21.getD i []) (UbZAt 21 16 gridP21 certHi21 i) (certE21.getD i 0)
set_option maxRecDepth 200000 in
theorem g21_0 : ∀ r, r < 8 → V21 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v21_0 : V21 0 := g21_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v21_1 : V21 1 := g21_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v21_2 : V21 2 := g21_0 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v21_3 : V21 3 := g21_0 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v21_4 : V21 4 := g21_0 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v21_5 : V21 5 := g21_0 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v21_6 : V21 6 := g21_0 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v21_7 : V21 7 := g21_0 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g21_1 : ∀ r, r < 8 → V21 (8 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v21_8 : V21 8 := g21_1 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v21_9 : V21 9 := g21_1 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v21_10 : V21 10 := g21_1 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v21_11 : V21 11 := g21_1 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v21_12 : V21 12 := g21_1 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v21_13 : V21 13 := g21_1 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v21_14 : V21 14 := g21_1 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v21_15 : V21 15 := g21_1 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g21_2 : ∀ r, r < 8 → V21 (16 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v21_16 : V21 16 := g21_2 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v21_17 : V21 17 := g21_2 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v21_18 : V21 18 := g21_2 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v21_19 : V21 19 := g21_2 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v21_20 : V21 20 := g21_2 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v21_21 : V21 21 := g21_2 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v21_22 : V21 22 := g21_2 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v21_23 : V21 23 := g21_2 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g21_3 : ∀ r, r < 1 → V21 (24 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v21_24 : V21 24 := g21_3 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem len21 : gridP21.length = 25 := rfl
set_option maxRecDepth 200000 in
theorem vall21 : ∀ i : Fin gridP21.length, V21 i.1
  | ⟨0, _⟩ => v21_0
  | ⟨1, _⟩ => v21_1
  | ⟨2, _⟩ => v21_2
  | ⟨3, _⟩ => v21_3
  | ⟨4, _⟩ => v21_4
  | ⟨5, _⟩ => v21_5
  | ⟨6, _⟩ => v21_6
  | ⟨7, _⟩ => v21_7
  | ⟨8, _⟩ => v21_8
  | ⟨9, _⟩ => v21_9
  | ⟨10, _⟩ => v21_10
  | ⟨11, _⟩ => v21_11
  | ⟨12, _⟩ => v21_12
  | ⟨13, _⟩ => v21_13
  | ⟨14, _⟩ => v21_14
  | ⟨15, _⟩ => v21_15
  | ⟨16, _⟩ => v21_16
  | ⟨17, _⟩ => v21_17
  | ⟨18, _⟩ => v21_18
  | ⟨19, _⟩ => v21_19
  | ⟨20, _⟩ => v21_20
  | ⟨21, _⟩ => v21_21
  | ⟨22, _⟩ => v21_22
  | ⟨23, _⟩ => v21_23
  | ⟨24, _⟩ => v21_24
  | ⟨n + 25, h⟩ => absurd h (by rw [len21]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP21 : LemmaP 21 :=
  lemmaP_of_certL2 21 10 16 (by norm_num) (by norm_num) gridP21 certLo21 certHi21 certE21
    (by rw [len21]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall21 i).1) (fun i => (vall21 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=22 F=16 (27 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP22 : List ℕ := [1024, 1351, 1749, 2231, 2819, 3535, 4418, 5521, 6921, 8686, 10924, 13768, 17428, 22183, 28428, 36729, 47970, 63440, 85228, 116739, 163478, 235899, 353523, 561874, 986844, 2169301, 15000469]
set_option maxRecDepth 200000 in
noncomputable def certLo22 : List (List ℤ) := [[688128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [688128, 48648, 48315, 47759, 46981, 45981, 44760, 43316, 41651, 39765, 37658, 35330, 32781, 30013, 27025, 23818, 20392, 16748, 12886, 8807, 4511, 0], [688128, 93564, 92914, 91830, 90313, 88365, 85986, 83177, 79941, 76278, 72191, 67682, 62753, 57408, 51648, 45476, 38897, 31913, 24527, 16744, 8567, 0], [688128, 135209, 134248, 132648, 130411, 127540, 124037, 119907, 115155, 109786, 103807, 97224, 90044, 82275, 73926, 65005, 55521, 45484, 34903, 23788, 12150, 0], [688128, 174324, 173050, 170930, 167967, 164169, 159543, 154099, 147847, 140800, 132971, 124376, 115029, 104947, 94148, 82648, 70467, 57624, 44136, 30023, 15305, 0], [688128, 211101, 209504, 206849, 203145, 198403, 192639, 185871, 178119, 169407, 159759, 149202, 137763, 125471, 112357, 98448, 83776, 68371, 52262, 35477, 18047, 0], [688128, 246124, 244186, 240968, 236485, 230758, 223813, 215683, 206402, 196008, 184542, 172047, 158566, 144143, 128822, 112648, 95663, 77909, 59428, 40257, 20436, 0], [688128, 279782, 277476, 273650, 268331, 261555, 253365, 243811, 232949, 220837, 207538, 193114, 177628, 161141, 143714, 125406, 106273, 86368, 65742, 44442, 22514, 0], [688128, 312410, 309694, 305199, 298965, 291051, 281525, 270463, 257948, 244068, 228909, 212557, 195097, 176609, 157172, 136856, 115731, 93859, 71298, 48102, 24321, 0], [688128, 343578, 340410, 335177, 327947, 318807, 307861, 295222, 281008, 265337, 248327, 230091, 210733, 190354, 169044, 146888, 123963, 100337, 76074, 51230, 25856, 0], [688128, 373310, 369634, 363582, 355258, 344794, 332341, 318056, 302103, 284636, 265805, 245746, 224587, 202442, 179412, 155590, 131058, 105887, 80142, 53880, 27151, 0], [688128, 401515, 397266, 390301, 380777, 368887, 354843, 338862, 321153, 301912, 281317, 259529, 236690, 212925, 188342, 163038, 137094, 110583, 83567, 56100, 28231, 0], [688128, 428366, 423461, 415465, 404613, 391184, 375466, 357743, 338275, 317296, 295011, 271598, 247208, 221972, 196001, 169388, 142213, 114546, 86444, 57958, 29131, 0], [688128, 453881, 448215, 439048, 426730, 411648, 394187, 374699, 353496, 330843, 306966, 282050, 256253, 229702, 202505, 174752, 146517, 117863, 88843, 59501, 29876, 0], [688128, 478074, 471515, 461016, 447083, 430246, 410994, 389749, 366865, 342631, 317280, 291002, 263947, 236238, 207976, 179243, 150105, 120618, 90828, 60774, 30489, 0], [688128, 500944, 493327, 481310, 465617, 446944, 425887, 402929, 378452, 352754, 326068, 298575, 270417, 241706, 212532, 182967, 153069, 122887, 92459, 61817, 30990, 0], [688128, 522569, 513682, 499939, 482348, 461786, 438944, 414348, 388389, 361362, 333486, 304928, 275815, 246246, 216299, 186036, 155505, 124746, 93791, 62668, 31398, 0], [688128, 542894, 532478, 516798, 497205, 474749, 450192, 424072, 396772, 368566, 339653, 310180, 280257, 249967, 219376, 188535, 157483, 126252, 94869, 63354, 31726, 0], [688128, 561921, 549661, 531845, 510193, 485893, 459731, 432230, 403744, 374515, 344716, 314471, 283872, 252985, 221865, 190551, 159075, 127462, 95733, 63904, 31989, 0], [688128, 579585, 565130, 545025, 521326, 495287, 467671, 438954, 409446, 379351, 348812, 317929, 286774, 255402, 223853, 192158, 160342, 128424, 96419, 64340, 32198, 0], [688128, 595685, 578699, 556247, 530603, 502994, 474110, 444360, 414000, 383193, 352053, 320655, 289057, 257298, 225409, 193414, 161331, 129174, 96953, 64680, 32360, 0], [688128, 610149, 590356, 565598, 538176, 509197, 479241, 448637, 417583, 386204, 354583, 322778, 290830, 258769, 226615, 194386, 162096, 129753, 97366, 64941, 32484, 0], [688128, 622742, 600020, 573126, 544162, 514041, 483215, 451929, 420328, 388502, 356510, 324392, 292176, 259883, 227527, 195121, 162673, 130189, 97676, 65138, 32578, 0], [688128, 633432, 607827, 579046, 548796, 517754, 486240, 454424, 422402, 390234, 357959, 325603, 293185, 260717, 228210, 195670, 163104, 130516, 97908, 65285, 32648, 0], [688128, 642182, 613927, 583567, 552289, 520530, 488491, 456273, 423934, 391511, 359026, 326494, 293926, 261330, 228711, 196073, 163420, 130755, 98078, 65393, 32700, 0], [688128, 649105, 618558, 586936, 554865, 522566, 490134, 457619, 425048, 392438, 359799, 327139, 294462, 261773, 229073, 196364, 163649, 130927, 98201, 65471, 32737, 0], [688128, 654425, 621998, 589401, 556736, 524037, 491318, 458587, 425848, 393103, 360354, 327601, 294846, 262090, 229332, 196572, 163812, 131051, 98289, 65526, 32763, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi22 : List (List ℤ) := certLo22.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE22 : List ℤ := [658355, 604070, 554525, 511965, 472946, 440088, 411923, 387031, 357417, 327820, 298460, 271036, 244737, 219596, 195595, 173083, 151554, 131312, 112238, 94122, 77601, 62403, 49153, 37750, 28344, 20882, 10320]
set_option maxRecDepth 200000 in
abbrev V22 (i : ℕ) : Prop := BndOK 22 (gridP22.getD i 0) 10 16 (certLo22.getD i []) (certHi22.getD i []) ∧
  CheckL2 22 (certLo22.getD i []) (UbZAt 22 16 gridP22 certHi22 i) (certE22.getD i 0)
set_option maxRecDepth 200000 in
theorem g22_0 : ∀ r, r < 8 → V22 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v22_0 : V22 0 := g22_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v22_1 : V22 1 := g22_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v22_2 : V22 2 := g22_0 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v22_3 : V22 3 := g22_0 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v22_4 : V22 4 := g22_0 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v22_5 : V22 5 := g22_0 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v22_6 : V22 6 := g22_0 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v22_7 : V22 7 := g22_0 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g22_1 : ∀ r, r < 8 → V22 (8 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v22_8 : V22 8 := g22_1 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v22_9 : V22 9 := g22_1 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v22_10 : V22 10 := g22_1 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v22_11 : V22 11 := g22_1 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v22_12 : V22 12 := g22_1 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v22_13 : V22 13 := g22_1 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v22_14 : V22 14 := g22_1 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v22_15 : V22 15 := g22_1 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g22_2 : ∀ r, r < 8 → V22 (16 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v22_16 : V22 16 := g22_2 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v22_17 : V22 17 := g22_2 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v22_18 : V22 18 := g22_2 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v22_19 : V22 19 := g22_2 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v22_20 : V22 20 := g22_2 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v22_21 : V22 21 := g22_2 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v22_22 : V22 22 := g22_2 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v22_23 : V22 23 := g22_2 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g22_3 : ∀ r, r < 3 → V22 (24 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v22_24 : V22 24 := g22_3 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v22_25 : V22 25 := g22_3 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v22_26 : V22 26 := g22_3 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem len22 : gridP22.length = 27 := rfl
set_option maxRecDepth 200000 in
theorem vall22 : ∀ i : Fin gridP22.length, V22 i.1
  | ⟨0, _⟩ => v22_0
  | ⟨1, _⟩ => v22_1
  | ⟨2, _⟩ => v22_2
  | ⟨3, _⟩ => v22_3
  | ⟨4, _⟩ => v22_4
  | ⟨5, _⟩ => v22_5
  | ⟨6, _⟩ => v22_6
  | ⟨7, _⟩ => v22_7
  | ⟨8, _⟩ => v22_8
  | ⟨9, _⟩ => v22_9
  | ⟨10, _⟩ => v22_10
  | ⟨11, _⟩ => v22_11
  | ⟨12, _⟩ => v22_12
  | ⟨13, _⟩ => v22_13
  | ⟨14, _⟩ => v22_14
  | ⟨15, _⟩ => v22_15
  | ⟨16, _⟩ => v22_16
  | ⟨17, _⟩ => v22_17
  | ⟨18, _⟩ => v22_18
  | ⟨19, _⟩ => v22_19
  | ⟨20, _⟩ => v22_20
  | ⟨21, _⟩ => v22_21
  | ⟨22, _⟩ => v22_22
  | ⟨23, _⟩ => v22_23
  | ⟨24, _⟩ => v22_24
  | ⟨25, _⟩ => v22_25
  | ⟨26, _⟩ => v22_26
  | ⟨n + 27, h⟩ => absurd h (by rw [len22]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP22 : LemmaP 22 :=
  lemmaP_of_certL2 22 10 16 (by norm_num) (by norm_num) gridP22 certLo22 certHi22 certE22
    (by rw [len22]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall22 i).1) (fun i => (vall22 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=23 F=16 (28 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP23 : List ℕ := [1024, 1334, 1707, 2155, 2696, 3350, 4145, 5124, 6347, 7878, 9798, 12211, 15250, 19124, 24110, 30628, 39215, 50735, 66437, 88217, 119178, 164447, 233160, 342143, 527037, 878569, 1711321, 5414254]
set_option maxRecDepth 200000 in
noncomputable def certLo23 : List (List ℤ) := [[720896, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [720896, 48599, 48296, 47790, 47083, 46173, 45062, 43748, 42234, 40517, 38600, 36481, 34162, 31642, 28922, 26002, 22883, 19565, 16047, 12332, 8418, 4307, 0], [720896, 93534, 92943, 91957, 90578, 88807, 86643, 84088, 81144, 77810, 74090, 69984, 65494, 60623, 55372, 49744, 43741, 37365, 30620, 23508, 16032, 8194, 0], [720896, 135369, 134496, 133042, 131008, 128397, 125211, 121453, 117127, 112237, 106787, 100783, 94230, 87135, 79502, 71340, 62656, 53455, 43748, 33540, 22840, 11657, 0], [720896, 174738, 173582, 171657, 168967, 165516, 161310, 156357, 150665, 144243, 137101, 129250, 120703, 111472, 101572, 91015, 79816, 67990, 55553, 42520, 28906, 14727, 0], [720896, 211925, 210478, 208071, 204710, 200405, 195167, 189009, 181947, 173999, 165184, 155521, 145034, 133744, 121676, 108852, 95298, 81037, 66095, 50497, 34265, 17425, 0], [720896, 247268, 245517, 242606, 238548, 233358, 227056, 219666, 211213, 201728, 191241, 179787, 167399, 154114, 139967, 124994, 109231, 92714, 75477, 57555, 38980, 19785, 0], [720896, 281218, 279142, 275694, 270894, 264769, 257350, 248675, 238787, 227732, 215556, 202310, 188045, 172811, 156659, 139639, 121798, 103183, 83839, 63809, 43134, 21852, 0], [720896, 314114, 311681, 307647, 302043, 294911, 286300, 276270, 264883, 252206, 238308, 223260, 207132, 189990, 171901, 152928, 133131, 112568, 91291, 69351, 46794, 23663, 0], [720896, 345823, 342996, 338318, 331838, 323618, 313735, 302274, 289327, 274987, 259350, 242507, 224549, 205562, 185627, 164819, 143210, 120863, 97839, 74192, 49974, 25229, 0], [720896, 376220, 372956, 367567, 360128, 350733, 339494, 326532, 311973, 295943, 278566, 259959, 240232, 219487, 197820, 175315, 152050, 128096, 103517, 78369, 52703, 26566, 0], [720896, 405214, 401460, 395283, 386793, 376130, 363451, 348924, 332717, 314990, 295898, 275582, 254169, 231778, 208510, 184460, 159708, 134328, 108383, 81930, 55020, 27697, 0], [720896, 432730, 428425, 421371, 411730, 399703, 385508, 369367, 351494, 332089, 311333, 289388, 266397, 242487, 217767, 192332, 166264, 139635, 112508, 84937, 56968, 28644, 0], [720896, 458940, 454006, 445964, 435054, 421557, 405767, 387969, 368425, 347372, 325016, 301534, 277080, 251783, 225754, 199086, 171861, 144146, 115999, 87471, 58605, 29437, 0], [720896, 483881, 478219, 469060, 456750, 441677, 424224, 404745, 383549, 360903, 337031, 312121, 286328, 259781, 232588, 204838, 176605, 147954, 118936, 89596, 59972, 30097, 0], [720896, 507675, 501160, 490726, 476871, 460116, 440944, 419778, 396967, 372801, 347513, 321291, 294288, 266627, 238408, 209714, 180612, 151158, 121399, 91373, 61113, 30647, 0], [720896, 530213, 522692, 510809, 495269, 476750, 455842, 433022, 408672, 383090, 356508, 329108, 301034, 272399, 243294, 213792, 183951, 153820, 123439, 92841, 62053, 31100, 0], [720896, 551578, 542853, 529325, 511964, 491625, 468990, 444580, 418788, 391909, 364163, 335721, 306712, 277235, 247371, 217183, 186719, 156021, 125122, 94050, 62826, 31471, 0], [720896, 571726, 561557, 546181, 526892, 504716, 480408, 454507, 427397, 399356, 370587, 341240, 311428, 281237, 250734, 219971, 188989, 157822, 126497, 95035, 63456, 31773, 0], [720896, 590590, 578691, 561276, 539999, 516027, 490146, 462883, 434599, 405544, 375894, 345779, 315292, 284504, 253472, 222236, 190830, 159280, 127608, 95830, 63962, 32016, 0], [720896, 608141, 594186, 574580, 551315, 525635, 498315, 469844, 440539, 410617, 380224, 349466, 318420, 287143, 255677, 224056, 192306, 160447, 128496, 96466, 64367, 32209, 0], [720896, 624284, 607943, 586062, 560877, 533632, 505038, 475522, 445354, 414706, 383700, 352417, 320917, 289243, 257430, 225501, 193476, 161372, 129199, 96968, 64686, 32362, 0], [720896, 638912, 619895, 595747, 568783, 540150, 510463, 480072, 449189, 417951, 386448, 354743, 322880, 290893, 258804, 226632, 194391, 162094, 129747, 97359, 64935, 32481, 0], [720896, 651825, 629963, 603672, 575133, 545323, 514732, 483629, 452174, 420467, 388574, 356539, 324394, 292162, 259859, 227500, 195093, 162647, 130167, 97659, 65126, 32572, 0], [720896, 662901, 638192, 609977, 580105, 549331, 518016, 486353, 454451, 422381, 390187, 357899, 325539, 293121, 260657, 228155, 195622, 163064, 130483, 97884, 65269, 32640, 0], [720896, 672116, 644725, 614866, 583908, 552372, 520494, 488400, 456158, 423813, 391392, 358914, 326392, 293835, 261250, 228642, 196016, 163374, 130718, 98052, 65376, 32691, 0], [720896, 679528, 649763, 618563, 586754, 554632, 522328, 489910, 457415, 424866, 392277, 359659, 327017, 294358, 261684, 228999, 196303, 163600, 130890, 98174, 65453, 32728, 0], [720896, 685312, 653558, 621303, 588845, 556285, 523665, 491009, 458328, 425629, 392918, 360198, 327470, 294736, 261998, 229256, 196511, 163764, 131014, 98263, 65510, 32755, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi23 : List (List ℤ) := certLo23.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE23 : List ℤ := [690533, 635420, 585853, 542657, 503560, 469070, 439846, 414661, 387443, 358076, 328600, 299621, 272638, 246872, 222698, 199044, 176860, 155624, 135371, 116375, 98554, 82040, 66784, 53152, 41369, 31473, 23477, 14645]
set_option maxRecDepth 200000 in
abbrev V23 (i : ℕ) : Prop := BndOK 23 (gridP23.getD i 0) 10 16 (certLo23.getD i []) (certHi23.getD i []) ∧
  CheckL2 23 (certLo23.getD i []) (UbZAt 23 16 gridP23 certHi23 i) (certE23.getD i 0)
set_option maxRecDepth 200000 in
theorem g23_0 : ∀ r, r < 8 → V23 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v23_0 : V23 0 := g23_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v23_1 : V23 1 := g23_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v23_2 : V23 2 := g23_0 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v23_3 : V23 3 := g23_0 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v23_4 : V23 4 := g23_0 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v23_5 : V23 5 := g23_0 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v23_6 : V23 6 := g23_0 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v23_7 : V23 7 := g23_0 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g23_1 : ∀ r, r < 8 → V23 (8 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v23_8 : V23 8 := g23_1 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v23_9 : V23 9 := g23_1 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v23_10 : V23 10 := g23_1 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v23_11 : V23 11 := g23_1 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v23_12 : V23 12 := g23_1 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v23_13 : V23 13 := g23_1 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v23_14 : V23 14 := g23_1 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v23_15 : V23 15 := g23_1 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g23_2 : ∀ r, r < 8 → V23 (16 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v23_16 : V23 16 := g23_2 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v23_17 : V23 17 := g23_2 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v23_18 : V23 18 := g23_2 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v23_19 : V23 19 := g23_2 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v23_20 : V23 20 := g23_2 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v23_21 : V23 21 := g23_2 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v23_22 : V23 22 := g23_2 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v23_23 : V23 23 := g23_2 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g23_3 : ∀ r, r < 4 → V23 (24 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v23_24 : V23 24 := g23_3 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v23_25 : V23 25 := g23_3 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v23_26 : V23 26 := g23_3 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v23_27 : V23 27 := g23_3 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem len23 : gridP23.length = 28 := rfl
set_option maxRecDepth 200000 in
theorem vall23 : ∀ i : Fin gridP23.length, V23 i.1
  | ⟨0, _⟩ => v23_0
  | ⟨1, _⟩ => v23_1
  | ⟨2, _⟩ => v23_2
  | ⟨3, _⟩ => v23_3
  | ⟨4, _⟩ => v23_4
  | ⟨5, _⟩ => v23_5
  | ⟨6, _⟩ => v23_6
  | ⟨7, _⟩ => v23_7
  | ⟨8, _⟩ => v23_8
  | ⟨9, _⟩ => v23_9
  | ⟨10, _⟩ => v23_10
  | ⟨11, _⟩ => v23_11
  | ⟨12, _⟩ => v23_12
  | ⟨13, _⟩ => v23_13
  | ⟨14, _⟩ => v23_14
  | ⟨15, _⟩ => v23_15
  | ⟨16, _⟩ => v23_16
  | ⟨17, _⟩ => v23_17
  | ⟨18, _⟩ => v23_18
  | ⟨19, _⟩ => v23_19
  | ⟨20, _⟩ => v23_20
  | ⟨21, _⟩ => v23_21
  | ⟨22, _⟩ => v23_22
  | ⟨23, _⟩ => v23_23
  | ⟨24, _⟩ => v23_24
  | ⟨25, _⟩ => v23_25
  | ⟨26, _⟩ => v23_26
  | ⟨27, _⟩ => v23_27
  | ⟨n + 28, h⟩ => absurd h (by rw [len23]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP23 : LemmaP 23 :=
  lemmaP_of_certL2 23 10 16 (by norm_num) (by norm_num) gridP23 certLo23 certHi23 certE23
    (by rw [len23]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall23 i).1) (fun i => (vall23 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=24 F=16 (29 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP24 : List ℕ := [1024, 1319, 1672, 2092, 2592, 3193, 3917, 4798, 5883, 7234, 8904, 10970, 13555, 16799, 20903, 26143, 32938, 41814, 53619, 69564, 91470, 122297, 166660, 232787, 334974, 503020, 805937, 1448492, 3464623]
set_option maxRecDepth 200000 in
noncomputable def certLo24 : List (List ℤ) := [[753664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [753664, 48601, 48324, 47861, 47214, 46383, 45366, 44165, 42780, 41210, 39456, 37518, 35396, 33091, 30602, 27930, 25076, 22039, 18819, 15418, 11835, 8070, 4125, 0], [753664, 93784, 93242, 92340, 91077, 89454, 87471, 85130, 82431, 79376, 75965, 72199, 68081, 63611, 58791, 53624, 48110, 42252, 36052, 29512, 22634, 15421, 7875, 0], [753664, 135887, 135088, 133757, 131895, 129503, 126584, 123140, 119174, 114688, 109688, 104175, 98156, 91634, 84614, 77102, 69104, 60624, 51669, 42246, 32361, 22020, 11231, 0], [753664, 175379, 174323, 172564, 170106, 166952, 163105, 158573, 153360, 147475, 140925, 133719, 125866, 117376, 108260, 98530, 88196, 77270, 65766, 53694, 41069, 27903, 14209, 0], [753664, 212888, 211569, 209373, 206307, 202376, 197589, 191957, 185491, 178206, 170116, 161237, 151587, 141183, 130043, 118188, 105637, 92410, 78528, 64011, 48879, 33154, 16854, 0], [753664, 248609, 247015, 244366, 240669, 235936, 230183, 223428, 215690, 206994, 197362, 186822, 175402, 163129, 150033, 136144, 121491, 106105, 90014, 73249, 55837, 37807, 19185, 0], [753664, 282914, 281030, 277899, 273537, 267962, 261200, 253279, 244231, 234093, 222901, 210696, 197518, 183410, 168412, 152567, 135916, 118499, 100354, 81520, 62034, 41929, 21241, 0], [753664, 316113, 313914, 310264, 305187, 298713, 290880, 281732, 271319, 259692, 246908, 233021, 218090, 202172, 185321, 167593, 149039, 129712, 109657, 88923, 67550, 45580, 23051, 0], [753664, 348377, 345831, 341611, 335754, 328306, 319325, 308876, 297029, 283860, 269444, 253858, 237177, 219476, 200823, 181287, 160931, 139815, 117994, 95520, 72440, 48801, 24641, 0], [753664, 379295, 376368, 371526, 364823, 356329, 346128, 334313, 320983, 306238, 290180, 272908, 254517, 235097, 214732, 193501, 171475, 148723, 125304, 101275, 76685, 51583, 26008, 0], [753664, 408786, 405438, 399913, 392290, 382673, 371179, 357938, 343083, 326745, 309053, 290130, 270089, 249035, 227064, 204265, 180715, 156487, 131643, 106241, 80332, 53962, 27172, 0], [753664, 437048, 433227, 426943, 418311, 407477, 394607, 379874, 363451, 345505, 326194, 305660, 284036, 261438, 237972, 213731, 188797, 163242, 137132, 110522, 83462, 55997, 28164, 0], [753664, 464001, 459648, 452516, 442774, 430629, 416304, 400025, 382012, 362467, 341573, 319494, 296375, 272341, 247504, 221957, 195784, 169056, 141835, 114176, 86124, 57721, 29002, 0], [753664, 489694, 484733, 476650, 465687, 452130, 436275, 418409, 398798, 377679, 355259, 331717, 307204, 281853, 255772, 229057, 201786, 174029, 145842, 117277, 88376, 59175, 29707, 0], [753664, 514166, 508506, 499349, 487042, 471972, 454521, 435044, 413849, 391204, 367333, 342423, 316630, 290083, 262890, 235140, 206907, 178255, 149236, 119895, 90271, 60396, 30297, 0], [753664, 537549, 531072, 520693, 506904, 490218, 471117, 450017, 427270, 403162, 377928, 351755, 324796, 297176, 268994, 240334, 211263, 181838, 152105, 122103, 91865, 61420, 30792, 0], [753664, 559737, 552301, 540537, 525132, 506752, 485977, 463282, 439046, 413568, 387080, 359764, 331767, 303201, 274158, 244712, 214922, 184838, 154500, 123942, 93191, 62270, 31201, 0], [753664, 580824, 572245, 558910, 541757, 521621, 499174, 474936, 449297, 422553, 394929, 366594, 337681, 308290, 278503, 248383, 217982, 187341, 156494, 125469, 94289, 62974, 31539, 0], [753664, 600774, 590827, 575725, 556714, 534798, 510722, 485023, 458091, 430205, 401572, 372344, 342637, 312539, 282119, 251430, 220516, 189409, 158139, 126727, 95192, 63551, 31817, 0], [753664, 619524, 607942, 590886, 569949, 546278, 520654, 493612, 465517, 436623, 407112, 377118, 346736, 316042, 285092, 253929, 222589, 191098, 159479, 127751, 95927, 64021, 32042, 0], [753664, 637059, 623532, 604362, 581480, 556124, 529071, 500822, 471703, 441938, 411678, 381036, 350090, 318900, 287511, 255959, 224270, 192465, 160563, 128578, 96520, 64399, 32223, 0], [753664, 653231, 637443, 616065, 591293, 564377, 536048, 506747, 476755, 446255, 415372, 384195, 352786, 321192, 289448, 257581, 225611, 193555, 161427, 129236, 96991, 64699, 32367, 0], [753664, 667974, 649632, 626031, 599484, 571172, 541734, 511541, 480818, 449713, 418321, 386710, 354928, 323009, 290981, 258863, 226671, 194415, 162107, 129754, 97362, 64936, 32480, 0], [753664, 681076, 659993, 634264, 606128, 576616, 546251, 515324, 484011, 452420, 420622, 388668, 356593, 324420, 292170, 259857, 227490, 195080, 162633, 130154, 97648, 65118, 32568, 0], [753664, 692473, 668591, 640915, 611409, 580897, 549777, 518264, 486482, 454509, 422395, 390174, 357871, 325502, 293081, 260617, 228117, 195589, 163035, 130460, 97866, 65257, 32634, 0], [753664, 702087, 675516, 646145, 615504, 584188, 552473, 520502, 488358, 456091, 423735, 391311, 358835, 326317, 293766, 261189, 228589, 195971, 163337, 130689, 98030, 65362, 32684, 0], [753664, 709922, 680924, 650146, 618602, 586661, 554489, 522170, 489753, 457266, 424729, 392153, 359548, 326920, 294273, 261612, 228937, 196253, 163559, 130859, 98151, 65439, 32721, 0], [753664, 716133, 685055, 653152, 620909, 588493, 555977, 523399, 490779, 458129, 425458, 392771, 360071, 327362, 294644, 261921, 229192, 196459, 163722, 130982, 98240, 65495, 32748, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi24 : List (List ℤ) := certLo24.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE24 : List ℤ := [723046, 668358, 617666, 572367, 533700, 498565, 468260, 442101, 417321, 387507, 357370, 329060, 301158, 274530, 249130, 225364, 202085, 180273, 159363, 139366, 120565, 102666, 86123, 70706, 56964, 44865, 34525, 26083, 19307]
set_option maxRecDepth 200000 in
abbrev V24 (i : ℕ) : Prop := BndOK 24 (gridP24.getD i 0) 10 16 (certLo24.getD i []) (certHi24.getD i []) ∧
  CheckL2 24 (certLo24.getD i []) (UbZAt 24 16 gridP24 certHi24 i) (certE24.getD i 0)
set_option maxRecDepth 200000 in
theorem g24_0 : ∀ r, r < 8 → V24 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v24_0 : V24 0 := g24_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v24_1 : V24 1 := g24_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v24_2 : V24 2 := g24_0 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v24_3 : V24 3 := g24_0 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v24_4 : V24 4 := g24_0 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v24_5 : V24 5 := g24_0 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v24_6 : V24 6 := g24_0 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v24_7 : V24 7 := g24_0 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g24_1 : ∀ r, r < 8 → V24 (8 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v24_8 : V24 8 := g24_1 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v24_9 : V24 9 := g24_1 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v24_10 : V24 10 := g24_1 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v24_11 : V24 11 := g24_1 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v24_12 : V24 12 := g24_1 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v24_13 : V24 13 := g24_1 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v24_14 : V24 14 := g24_1 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v24_15 : V24 15 := g24_1 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g24_2 : ∀ r, r < 8 → V24 (16 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v24_16 : V24 16 := g24_2 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v24_17 : V24 17 := g24_2 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v24_18 : V24 18 := g24_2 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v24_19 : V24 19 := g24_2 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v24_20 : V24 20 := g24_2 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v24_21 : V24 21 := g24_2 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v24_22 : V24 22 := g24_2 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v24_23 : V24 23 := g24_2 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g24_3 : ∀ r, r < 5 → V24 (24 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v24_24 : V24 24 := g24_3 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v24_25 : V24 25 := g24_3 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v24_26 : V24 26 := g24_3 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v24_27 : V24 27 := g24_3 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v24_28 : V24 28 := g24_3 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem len24 : gridP24.length = 29 := rfl
set_option maxRecDepth 200000 in
theorem vall24 : ∀ i : Fin gridP24.length, V24 i.1
  | ⟨0, _⟩ => v24_0
  | ⟨1, _⟩ => v24_1
  | ⟨2, _⟩ => v24_2
  | ⟨3, _⟩ => v24_3
  | ⟨4, _⟩ => v24_4
  | ⟨5, _⟩ => v24_5
  | ⟨6, _⟩ => v24_6
  | ⟨7, _⟩ => v24_7
  | ⟨8, _⟩ => v24_8
  | ⟨9, _⟩ => v24_9
  | ⟨10, _⟩ => v24_10
  | ⟨11, _⟩ => v24_11
  | ⟨12, _⟩ => v24_12
  | ⟨13, _⟩ => v24_13
  | ⟨14, _⟩ => v24_14
  | ⟨15, _⟩ => v24_15
  | ⟨16, _⟩ => v24_16
  | ⟨17, _⟩ => v24_17
  | ⟨18, _⟩ => v24_18
  | ⟨19, _⟩ => v24_19
  | ⟨20, _⟩ => v24_20
  | ⟨21, _⟩ => v24_21
  | ⟨22, _⟩ => v24_22
  | ⟨23, _⟩ => v24_23
  | ⟨24, _⟩ => v24_24
  | ⟨25, _⟩ => v24_25
  | ⟨26, _⟩ => v24_26
  | ⟨27, _⟩ => v24_27
  | ⟨28, _⟩ => v24_28
  | ⟨n + 29, h⟩ => absurd h (by rw [len24]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP24 : LemmaP 24 :=
  lemmaP_of_certL2 24 10 16 (by norm_num) (by norm_num) gridP24 certLo24 certHi24 certE24
    (by rw [len24]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall24 i).1) (fun i => (vall24 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=25 F=16 (31 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP25 : List ℕ := [1024, 1306, 1640, 2036, 2502, 3055, 3716, 4510, 5479, 6668, 8130, 9921, 12130, 14872, 18287, 22595, 28057, 35087, 44202, 56230, 72261, 94071, 124448, 167466, 230428, 326204, 478641, 741221, 1253631, 2563101, 10695012]
set_option maxRecDepth 200000 in
noncomputable def certLo25 : List (List ℤ) := [[786432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [786432, 48697, 48442, 48017, 47422, 46657, 45722, 44617, 43343, 41899, 40285, 38502, 36550, 34429, 32139, 29680, 27053, 24257, 21294, 18163, 14864, 11398, 7765, 3965, 0], [786432, 93968, 93470, 92641, 91481, 89989, 88167, 86015, 83534, 80724, 77587, 74124, 70334, 66221, 61785, 57027, 51948, 46551, 40838, 34809, 28466, 21812, 14848, 7576, 0], [786432, 136412, 135677, 134454, 132741, 130542, 127856, 124687, 121037, 116907, 112301, 107222, 101672, 95657, 89179, 82244, 74854, 67015, 58733, 50011, 40854, 31270, 21262, 10836, 0], [786432, 176138, 175168, 173553, 171296, 168397, 164862, 160695, 155899, 150482, 144448, 137806, 130562, 122724, 114301, 105302, 95735, 85611, 74940, 63731, 51996, 39744, 26987, 13735, 0], [786432, 213777, 212569, 210557, 207747, 204143, 199751, 194581, 188641, 181941, 174494, 166312, 157408, 147797, 137494, 126515, 114875, 102591, 89680, 76159, 62045, 47355, 32106, 16315, 0], [786432, 249732, 248276, 245855, 242474, 238143, 232873, 226678, 219575, 211581, 202714, 192997, 182451, 171099, 158964, 146072, 132446, 118112, 103094, 87418, 71107, 54186, 36679, 18610, 0], [786432, 284213, 282497, 279644, 275666, 270577, 264395, 257144, 248847, 239533, 229232, 217976, 205796, 192728, 178805, 164063, 148535, 132256, 115260, 97579, 79247, 60293, 40748, 20641, 0], [786432, 317689, 315693, 312377, 307759, 301862, 294715, 286352, 276810, 266131, 254359, 241539, 227717, 212940, 197256, 180710, 163347, 145213, 126348, 106795, 86592, 65777, 44384, 22448, 0], [786432, 350178, 347876, 344058, 338749, 331985, 323810, 314271, 303426, 291332, 278051, 263644, 248175, 231705, 214294, 196001, 176881, 156989, 136375, 115086, 93168, 70663, 47609, 24043, 0], [786432, 381579, 378943, 374576, 368518, 360820, 351546, 340766, 328559, 315004, 300184, 284180, 267073, 248941, 229856, 209890, 189108, 167572, 145339, 122462, 98990, 74968, 50438, 25436, 0], [786432, 411647, 408644, 403678, 396808, 388108, 377669, 365589, 351973, 336928, 320559, 302971, 284261, 264524, 243844, 222304, 199977, 176930, 153226, 128921, 104065, 78705, 52883, 26636, 0], [786432, 440473, 437063, 431438, 423682, 413902, 402223, 388779, 373708, 357147, 339229, 320078, 299812, 278537, 256350, 233341, 209588, 185164, 160133, 134551, 108470, 81936, 54989, 27666, 0], [786432, 468098, 464233, 457877, 449149, 438202, 425205, 410335, 393770, 375679, 356222, 335545, 313781, 291048, 267451, 243085, 218031, 192363, 166144, 139431, 112274, 84715, 56794, 28546, 0], [786432, 494468, 490090, 482920, 473128, 460923, 446533, 430186, 412103, 392487, 371524, 349378, 326194, 302099, 277202, 251600, 225374, 198596, 171328, 143623, 115529, 87087, 58330, 29292, 0], [786432, 519742, 514779, 506693, 495726, 482163, 466302, 448430, 428812, 407686, 385259, 361709, 337190, 311832, 285745, 259023, 231747, 203984, 175792, 147222, 118315, 89110, 59638, 29926, 0], [786432, 543844, 538210, 529093, 516833, 501816, 484420, 464996, 443853, 421258, 397433, 372566, 346812, 320302, 293142, 265423, 237219, 208593, 179598, 150281, 120677, 90821, 60741, 30460, 0], [786432, 566904, 560488, 550200, 536517, 519946, 500959, 479970, 457327, 433316, 408171, 382080, 355196, 327644, 299526, 270923, 241904, 212527, 182838, 152877, 122677, 92267, 61671, 30909, 0], [786432, 588831, 581500, 569886, 554652, 536448, 515843, 493308, 469219, 443874, 417507, 390302, 362403, 333926, 304964, 275592, 245869, 215846, 185564, 155057, 124353, 93477, 62448, 31284, 0], [786432, 609717, 601301, 588185, 571270, 551367, 529139, 505099, 479638, 453054, 425571, 397363, 368562, 339272, 309576, 279538, 249211, 218637, 187852, 156883, 125754, 94486, 63095, 31595, 0], [786432, 629449, 619745, 604946, 586245, 564620, 540805, 515338, 488609, 460900, 432422, 403331, 373745, 343755, 313430, 282827, 251990, 220953, 189746, 158392, 126910, 95318, 63628, 31852, 0], [786432, 648072, 636829, 620164, 599602, 576264, 550931, 524137, 496255, 467544, 438192, 408334, 378074, 347486, 316630, 285551, 254286, 222863, 191306, 159633, 127860, 96001, 64065, 32062, 0], [786432, 665580, 652506, 633809, 611350, 586351, 559599, 531600, 502691, 473104, 442997, 412485, 381653, 350563, 319262, 287787, 256168, 224426, 192581, 160646, 128635, 96557, 64420, 32233, 0], [786432, 681773, 666568, 645736, 621417, 594870, 566838, 537779, 507987, 477654, 446913, 415857, 384552, 353049, 321385, 289588, 257681, 225682, 193604, 161459, 129255, 97002, 64705, 32369, 0], [786432, 696620, 678994, 655989, 629907, 601954, 572798, 542830, 512290, 481336, 450071, 418567, 386878, 355040, 323082, 291026, 258888, 226682, 194418, 162105, 129749, 97356, 64931, 32478, 0], [786432, 710002, 689729, 664604, 636909, 607725, 577611, 546882, 515727, 484265, 452576, 420713, 388715, 356610, 324419, 292157, 259837, 227468, 195057, 162611, 130135, 97633, 65108, 32562, 0], [786432, 721725, 698715, 671624, 642522, 612301, 581399, 550055, 518407, 486543, 454520, 422375, 390136, 357823, 325451, 293029, 260568, 228073, 195549, 163001, 130433, 97846, 65244, 32628, 0], [786432, 731751, 706057, 677221, 646934, 615866, 584333, 552501, 520467, 488290, 456007, 423645, 391221, 358748, 326237, 293694, 261124, 228533, 195923, 163297, 130658, 98008, 65347, 32677, 0], [786432, 740044, 711873, 681563, 650315, 618578, 586554, 554348, 522019, 489603, 457124, 424597, 392034, 359441, 326825, 294190, 261540, 228877, 196202, 163519, 130827, 98128, 65424, 32714, 0], [786432, 746730, 716386, 684872, 652869, 620615, 588216, 555726, 523174, 490579, 457954, 425304, 392636, 359954, 327261, 294558, 261848, 229131, 196409, 163683, 130952, 98218, 65481, 32741, 0], [786432, 751949, 719797, 687339, 654758, 622115, 589437, 556736, 524020, 491294, 458560, 425820, 393077, 360329, 327579, 294827, 262073, 229317, 196560, 163802, 131043, 98283, 65522, 32761, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi25 : List (List ℤ) := certLo25.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE25 : List ℤ := [756262, 700215, 650215, 602943, 562598, 527357, 495803, 469657, 444942, 417377, 387340, 358349, 330333, 302901, 277304, 252218, 228740, 205777, 184239, 163248, 143574, 125022, 107073, 90529, 75206, 61098, 48690, 37927, 29017, 21758, 12242]
set_option maxRecDepth 200000 in
abbrev V25 (i : ℕ) : Prop := BndOK 25 (gridP25.getD i 0) 10 16 (certLo25.getD i []) (certHi25.getD i []) ∧
  CheckL2 25 (certLo25.getD i []) (UbZAt 25 16 gridP25 certHi25 i) (certE25.getD i 0)
set_option maxRecDepth 200000 in
theorem g25_0 : ∀ r, r < 8 → V25 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v25_0 : V25 0 := g25_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_1 : V25 1 := g25_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_2 : V25 2 := g25_0 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_3 : V25 3 := g25_0 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_4 : V25 4 := g25_0 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_5 : V25 5 := g25_0 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_6 : V25 6 := g25_0 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_7 : V25 7 := g25_0 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g25_1 : ∀ r, r < 8 → V25 (8 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v25_8 : V25 8 := g25_1 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_9 : V25 9 := g25_1 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_10 : V25 10 := g25_1 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_11 : V25 11 := g25_1 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_12 : V25 12 := g25_1 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_13 : V25 13 := g25_1 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_14 : V25 14 := g25_1 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_15 : V25 15 := g25_1 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g25_2 : ∀ r, r < 8 → V25 (16 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v25_16 : V25 16 := g25_2 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_17 : V25 17 := g25_2 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_18 : V25 18 := g25_2 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_19 : V25 19 := g25_2 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_20 : V25 20 := g25_2 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_21 : V25 21 := g25_2 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_22 : V25 22 := g25_2 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_23 : V25 23 := g25_2 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g25_3 : ∀ r, r < 7 → V25 (24 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v25_24 : V25 24 := g25_3 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_25 : V25 25 := g25_3 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_26 : V25 26 := g25_3 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_27 : V25 27 := g25_3 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_28 : V25 28 := g25_3 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_29 : V25 29 := g25_3 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v25_30 : V25 30 := g25_3 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem len25 : gridP25.length = 31 := rfl
set_option maxRecDepth 200000 in
theorem vall25 : ∀ i : Fin gridP25.length, V25 i.1
  | ⟨0, _⟩ => v25_0
  | ⟨1, _⟩ => v25_1
  | ⟨2, _⟩ => v25_2
  | ⟨3, _⟩ => v25_3
  | ⟨4, _⟩ => v25_4
  | ⟨5, _⟩ => v25_5
  | ⟨6, _⟩ => v25_6
  | ⟨7, _⟩ => v25_7
  | ⟨8, _⟩ => v25_8
  | ⟨9, _⟩ => v25_9
  | ⟨10, _⟩ => v25_10
  | ⟨11, _⟩ => v25_11
  | ⟨12, _⟩ => v25_12
  | ⟨13, _⟩ => v25_13
  | ⟨14, _⟩ => v25_14
  | ⟨15, _⟩ => v25_15
  | ⟨16, _⟩ => v25_16
  | ⟨17, _⟩ => v25_17
  | ⟨18, _⟩ => v25_18
  | ⟨19, _⟩ => v25_19
  | ⟨20, _⟩ => v25_20
  | ⟨21, _⟩ => v25_21
  | ⟨22, _⟩ => v25_22
  | ⟨23, _⟩ => v25_23
  | ⟨24, _⟩ => v25_24
  | ⟨25, _⟩ => v25_25
  | ⟨26, _⟩ => v25_26
  | ⟨27, _⟩ => v25_27
  | ⟨28, _⟩ => v25_28
  | ⟨29, _⟩ => v25_29
  | ⟨30, _⟩ => v25_30
  | ⟨n + 31, h⟩ => absurd h (by rw [len25]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP25 : LemmaP 25 :=
  lemmaP_of_certL2 25 10 16 (by norm_num) (by norm_num) gridP25 certLo25 certHi25 certE25
    (by rw [len25]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall25 i).1) (fun i => (vall25 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=26 F=16 (32 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP26 : List ℕ := [1024, 1293, 1610, 1982, 2420, 2934, 3542, 4266, 5138, 6199, 7493, 9065, 10986, 13338, 16238, 19841, 24335, 30019, 37250, 46598, 58783, 74967, 96702, 126538, 168528, 229020, 318925, 458840, 691237, 1118044, 2070259, 5531918]
set_option maxRecDepth 200000 in
noncomputable def certLo26 : List (List ℤ) := [[819200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [819200, 48610, 48376, 47985, 47438, 46734, 45874, 44858, 43686, 42358, 40874, 39234, 37439, 35488, 33381, 31119, 28702, 26130, 23403, 20522, 17486, 14296, 10953, 7455, 3804, 0], [819200, 94013, 93555, 92791, 91722, 90349, 88670, 86688, 84402, 81814, 78923, 75731, 72238, 68446, 64355, 59966, 55281, 50301, 45026, 39460, 33602, 27454, 21019, 14297, 7290, 0], [819200, 136543, 135867, 134741, 133166, 131141, 128669, 125752, 122390, 118585, 114341, 109659, 104542, 98992, 93014, 86610, 79783, 72538, 64878, 56807, 48330, 39450, 30173, 20502, 10443, 0], [819200, 176719, 175826, 174339, 172260, 169590, 166332, 162490, 158067, 153068, 147497, 141361, 134665, 127415, 119618, 111282, 102413, 93019, 83109, 72691, 61773, 50364, 38473, 26109, 13282, 0], [819200, 214676, 213565, 211715, 209128, 205810, 201765, 197000, 191522, 185339, 178460, 170896, 162657, 153755, 144202, 134010, 123193, 111764, 99736, 87125, 73944, 60208, 45931, 31128, 15812, 0], [819200, 250891, 249554, 247330, 244224, 240243, 235395, 229691, 223145, 215770, 207581, 198594, 188829, 178302, 167034, 155044, 142352, 128980, 114948, 100278, 84989, 69104, 52642, 35624, 18070, 0], [819200, 285659, 284087, 281473, 277825, 273154, 267476, 260806, 253166, 244576, 235061, 224646, 213357, 201222, 188270, 174529, 160028, 144797, 128863, 112257, 95005, 77135, 58674, 39648, 20082, 0], [819200, 319334, 317511, 314481, 310258, 304859, 298307, 290628, 281851, 272009, 261136, 249270, 236448, 222709, 208093, 192637, 176381, 159363, 141621, 123189, 104104, 84398, 64105, 43255, 21877, 0], [819200, 352122, 350027, 346549, 341708, 335529, 328047, 319301, 309332, 298187, 285916, 272569, 258198, 242854, 226589, 209453, 191495, 172761, 153299, 133150, 112356, 90955, 68986, 46482, 23477, 0], [819200, 383935, 381543, 377578, 372067, 365051, 356578, 346702, 335484, 322988, 309281, 294430, 278504, 261566, 243683, 224915, 205321, 184958, 163878, 142131, 119762, 96814, 73329, 49342, 24888, 0], [819200, 414517, 411803, 407308, 401075, 393161, 383635, 372572, 360056, 346172, 331008, 314650, 297183, 278687, 259239, 238912, 217775, 195889, 173314, 150104, 126307, 101971, 77135, 51838, 26116, 0], [819200, 443937, 440866, 435792, 428774, 419894, 409246, 396934, 383069, 367762, 351125, 333263, 314279, 294268, 273320, 251515, 228930, 205633, 181687, 157147, 132065, 106488, 80456, 54009, 27180, 0], [819200, 472131, 468666, 462954, 455082, 445161, 433321, 419702, 404445, 387692, 369579, 350233, 329774, 308309, 285938, 262750, 238825, 214236, 189045, 163311, 137084, 110411, 83331, 55882, 28095, 0], [819200, 499169, 495265, 488847, 480039, 468995, 455888, 440902, 424215, 406001, 386420, 365622, 343739, 320891, 297184, 272712, 247558, 221793, 195483, 168683, 141443, 113807, 85812, 57493, 28880, 0], [819200, 525103, 520703, 513497, 503660, 491403, 476954, 460545, 442398, 422719, 401694, 379488, 356246, 332095, 307146, 281493, 255220, 228397, 201087, 173343, 145211, 116733, 87944, 58874, 29551, 0], [819200, 549870, 544908, 536823, 525858, 512296, 496436, 478565, 458948, 437822, 415394, 391844, 367324, 341965, 315877, 289155, 261877, 234113, 205920, 177349, 148441, 119235, 89762, 60049, 30121, 0], [819200, 573626, 568019, 558941, 546731, 531767, 514427, 495058, 473969, 451425, 427647, 402824, 377112, 350640, 323515, 295828, 267653, 239055, 210086, 180792, 151210, 121375, 91313, 61050, 30606, 0], [819200, 596290, 589936, 579739, 566165, 549710, 530841, 509965, 487429, 463518, 438465, 412459, 385653, 358172, 330118, 301574, 272610, 243283, 213640, 183721, 153561, 123187, 92625, 61894, 31014, 0], [819200, 617978, 610750, 599282, 584215, 566184, 545747, 523371, 499428, 474217, 447971, 420875, 393075, 364688, 335807, 306508, 276853, 246892, 216666, 186211, 155554, 124722, 93734, 62607, 31358, 0], [819200, 638593, 630336, 617437, 600757, 581089, 559080, 535241, 509961, 483539, 456201, 428121, 399435, 370249, 340646, 310692, 280441, 249936, 219213, 188302, 157226, 126007, 94661, 63203, 31645, 0], [819200, 658213, 648734, 634222, 615818, 594473, 570912, 545669, 519138, 491603, 463278, 434321, 404855, 374970, 344740, 314222, 283461, 252494, 221349, 190053, 158624, 127079, 95434, 63699, 31884, 0], [819200, 676713, 665784, 649487, 629282, 606266, 581214, 554662, 526988, 498457, 469261, 439540, 409399, 378916, 348153, 317158, 285968, 254612, 223116, 191499, 159777, 127964, 96070, 64107, 32081, 0], [819200, 694115, 681467, 663225, 641178, 616534, 590080, 562331, 533635, 504226, 474273, 443894, 413178, 382189, 350978, 319583, 288034, 256356, 224569, 192686, 160723, 128688, 96592, 64441, 32241, 0], [819200, 710385, 695719, 675406, 651527, 625338, 597599, 568781, 539188, 509022, 478422, 447487, 416287, 384875, 353291, 321565, 289722, 257779, 225752, 193653, 161492, 129277, 97015, 64712, 32372, 0], [819200, 725363, 708394, 685955, 660320, 632717, 603838, 574092, 543735, 512931, 481792, 450396, 418799, 387041, 355154, 323160, 291077, 258920, 226701, 194427, 162108, 129748, 97353, 64928, 32476, 0], [819200, 738911, 719409, 694876, 667621, 638768, 608910, 578382, 547389, 516061, 484483, 452714, 420796, 388761, 356630, 324422, 292149, 259822, 227450, 195038, 162593, 130119, 97620, 65099, 32558, 0], [819200, 750938, 728768, 702257, 673563, 643638, 612961, 581790, 550281, 518530, 486600, 454534, 422363, 390108, 357786, 325409, 292987, 260527, 228034, 195515, 162972, 130409, 97828, 65232, 32622, 0], [819200, 761352, 736515, 708219, 678292, 647479, 616135, 584449, 552530, 520445, 488239, 455941, 423572, 391147, 358676, 326169, 293631, 261068, 228484, 195881, 163263, 130631, 97988, 65334, 32671, 0], [819200, 770092, 742742, 712907, 681965, 650439, 618569, 586480, 554244, 521902, 489485, 457009, 424489, 391934, 359350, 326744, 294119, 261478, 228824, 196158, 163483, 130799, 98108, 65411, 32708, 0], [819200, 777223, 747626, 716517, 684765, 652682, 620407, 588010, 555531, 522996, 490418, 457808, 425175, 392522, 359854, 327174, 294483, 261784, 229077, 196365, 163647, 130924, 98198, 65468, 32735, 0], [819200, 782868, 751364, 719239, 686860, 654352, 621770, 589142, 556484, 523803, 491106, 458398, 425680, 392956, 360225, 327490, 294751, 262009, 229264, 196517, 163767, 131016, 98264, 65510, 32755, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi26 : List (List ℤ) := certLo26.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE26 : List ℤ := [788116, 732585, 681125, 635558, 593090, 556473, 524254, 496731, 472460, 446697, 417048, 388064, 359203, 331611, 305177, 279304, 255203, 231568, 209447, 187793, 167480, 147684, 129133, 111649, 94972, 79415, 65263, 52570, 41425, 32015, 24268, 16730]
set_option maxRecDepth 200000 in
abbrev V26 (i : ℕ) : Prop := BndOK 26 (gridP26.getD i 0) 10 16 (certLo26.getD i []) (certHi26.getD i []) ∧
  CheckL2 26 (certLo26.getD i []) (UbZAt 26 16 gridP26 certHi26 i) (certE26.getD i 0)
set_option maxRecDepth 200000 in
theorem g26_0 : ∀ r, r < 8 → V26 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v26_0 : V26 0 := g26_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_1 : V26 1 := g26_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_2 : V26 2 := g26_0 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_3 : V26 3 := g26_0 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_4 : V26 4 := g26_0 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_5 : V26 5 := g26_0 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_6 : V26 6 := g26_0 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_7 : V26 7 := g26_0 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g26_1 : ∀ r, r < 8 → V26 (8 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v26_8 : V26 8 := g26_1 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_9 : V26 9 := g26_1 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_10 : V26 10 := g26_1 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_11 : V26 11 := g26_1 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_12 : V26 12 := g26_1 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_13 : V26 13 := g26_1 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_14 : V26 14 := g26_1 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_15 : V26 15 := g26_1 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g26_2 : ∀ r, r < 8 → V26 (16 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v26_16 : V26 16 := g26_2 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_17 : V26 17 := g26_2 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_18 : V26 18 := g26_2 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_19 : V26 19 := g26_2 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_20 : V26 20 := g26_2 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_21 : V26 21 := g26_2 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_22 : V26 22 := g26_2 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_23 : V26 23 := g26_2 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g26_3 : ∀ r, r < 8 → V26 (24 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v26_24 : V26 24 := g26_3 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_25 : V26 25 := g26_3 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_26 : V26 26 := g26_3 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_27 : V26 27 := g26_3 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_28 : V26 28 := g26_3 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_29 : V26 29 := g26_3 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_30 : V26 30 := g26_3 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v26_31 : V26 31 := g26_3 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem len26 : gridP26.length = 32 := rfl
set_option maxRecDepth 200000 in
theorem vall26 : ∀ i : Fin gridP26.length, V26 i.1
  | ⟨0, _⟩ => v26_0
  | ⟨1, _⟩ => v26_1
  | ⟨2, _⟩ => v26_2
  | ⟨3, _⟩ => v26_3
  | ⟨4, _⟩ => v26_4
  | ⟨5, _⟩ => v26_5
  | ⟨6, _⟩ => v26_6
  | ⟨7, _⟩ => v26_7
  | ⟨8, _⟩ => v26_8
  | ⟨9, _⟩ => v26_9
  | ⟨10, _⟩ => v26_10
  | ⟨11, _⟩ => v26_11
  | ⟨12, _⟩ => v26_12
  | ⟨13, _⟩ => v26_13
  | ⟨14, _⟩ => v26_14
  | ⟨15, _⟩ => v26_15
  | ⟨16, _⟩ => v26_16
  | ⟨17, _⟩ => v26_17
  | ⟨18, _⟩ => v26_18
  | ⟨19, _⟩ => v26_19
  | ⟨20, _⟩ => v26_20
  | ⟨21, _⟩ => v26_21
  | ⟨22, _⟩ => v26_22
  | ⟨23, _⟩ => v26_23
  | ⟨24, _⟩ => v26_24
  | ⟨25, _⟩ => v26_25
  | ⟨26, _⟩ => v26_26
  | ⟨27, _⟩ => v26_27
  | ⟨28, _⟩ => v26_28
  | ⟨29, _⟩ => v26_29
  | ⟨30, _⟩ => v26_30
  | ⟨31, _⟩ => v26_31
  | ⟨n + 32, h⟩ => absurd h (by rw [len26]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP26 : LemmaP 26 :=
  lemmaP_of_certL2 26 10 16 (by norm_num) (by norm_num) gridP26 certLo26 certHi26 certE26
    (by rw [len26]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall26 i).1) (fun i => (vall26 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=27 F=16 (34 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP27 : List ℕ := [1024, 1282, 1584, 1935, 2345, 2825, 3386, 4050, 4841, 5792, 6947, 8339, 10027, 12067, 14560, 17615, 21387, 26086, 31965, 39431, 48978, 61333, 77618, 99317, 128857, 169857, 227999, 313308, 442898, 652008, 1017172, 1757511, 3824710, 28259482]
set_option maxRecDepth 200000 in
noncomputable def certLo27 : List (List ℤ) := [[851968, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [851968, 48675, 48458, 48096, 47589, 46938, 46143, 45202, 44118, 42888, 41515, 39997, 38335, 36529, 34579, 32485, 30247, 27866, 25341, 22673, 19862, 16908, 13811, 10572, 7190, 3666, 0], [851968, 94222, 93797, 93091, 92101, 90830, 89276, 87441, 85325, 82928, 80251, 77294, 74058, 70545, 66754, 62686, 58343, 53726, 48835, 43671, 38236, 32531, 26557, 20316, 13808, 7036, 0], [851968, 136842, 136217, 135176, 133719, 131847, 129561, 126862, 123752, 120231, 116303, 111967, 107228, 102087, 96546, 90608, 84276, 77553, 70442, 62946, 55069, 46814, 38184, 29184, 19818, 10088, 0], [851968, 177136, 176312, 174939, 173019, 170553, 167543, 163992, 159903, 155279, 150125, 144445, 138243, 131524, 124295, 116559, 108325, 99597, 90382, 80688, 70520, 59887, 48796, 37254, 25269, 12848, 0], [851968, 215434, 214409, 212701, 210314, 207250, 203513, 199109, 194043, 188323, 181954, 174945, 167306, 159044, 150170, 140695, 130628, 119981, 108765, 96992, 84674, 71823, 58451, 44570, 30193, 15332, 0], [851968, 251845, 250614, 248565, 245703, 242032, 237559, 232294, 226246, 219426, 211846, 203520, 194462, 184686, 174209, 163047, 151216, 138734, 125618, 111886, 97556, 82646, 67172, 51153, 34607, 17550, 0], [851968, 286907, 285462, 283058, 279701, 275400, 270168, 264016, 256961, 249020, 240212, 230558, 220078, 208796, 196735, 183918, 170371, 156116, 141180, 125586, 109358, 92521, 75098, 57112, 38586, 19541, 0], [851968, 320817, 319146, 316366, 312489, 307528, 301500, 294426, 286330, 277236, 267173, 256171, 244260, 231473, 217841, 203398, 188176, 172208, 155527, 138163, 120149, 101513, 82285, 62494, 42165, 21325, 0], [851968, 353794, 351879, 348697, 344265, 338601, 331733, 323689, 314503, 304214, 292859, 280481, 267121, 252822, 237629, 221583, 204727, 187101, 168748, 149704, 130007, 109693, 88796, 67348, 45380, 22922, 0], [851968, 386009, 383830, 380212, 375179, 368759, 360991, 351917, 341585, 330046, 317354, 303564, 288732, 272915, 256166, 238541, 220090, 200863, 180909, 160272, 138996, 117120, 94683, 71720, 48265, 24348, 0], [851968, 417073, 414607, 410517, 404838, 397611, 388889, 378731, 367204, 354375, 340317, 325102, 308800, 291480, 273212, 254058, 234081, 213338, 191883, 169766, 147036, 123736, 99906, 75584, 50805, 25600, 0], [851968, 447065, 444284, 439680, 433301, 425205, 415465, 404164, 391389, 377231, 361780, 345128, 327361, 308565, 288818, 268195, 246766, 224595, 201740, 178258, 154198, 129605, 104522, 78986, 53033, 26695, 0], [851968, 475783, 472658, 467495, 460358, 451332, 440515, 428017, 413952, 398436, 381583, 363503, 344300, 324073, 302910, 280897, 258108, 234614, 210476, 185752, 160493, 134745, 108550, 81946, 54966, 27641, 0], [851968, 503441, 499934, 494153, 486190, 476158, 464192, 450435, 435034, 418131, 399867, 380369, 359760, 338149, 315636, 292310, 268252, 243535, 218222, 192371, 166032, 139252, 112071, 84524, 56645, 28461, 0], [851968, 529977, 526045, 519582, 510714, 499599, 486413, 471341, 454565, 436261, 416591, 395704, 373735, 350804, 327017, 302468, 277240, 251406, 225029, 198166, 170866, 143173, 115125, 86755, 58093, 29167, 0], [851968, 555448, 551037, 543815, 533955, 521670, 507192, 490751, 472573, 452861, 431804, 409567, 386295, 362116, 337139, 311461, 285163, 258317, 230984, 203219, 175068, 146571, 117764, 88678, 59340, 29773, 0], [851968, 579909, 574955, 566881, 555929, 542384, 526540, 508685, 489084, 467973, 445561, 422024, 397517, 372170, 346093, 319380, 292112, 264356, 236171, 207607, 178707, 149507, 120039, 90332, 60409, 30292, 0], [851968, 603286, 597711, 588683, 576535, 561640, 544370, 525072, 504052, 481571, 457855, 433089, 407429, 381006, 353926, 326281, 298145, 269582, 240646, 211382, 181829, 152019, 121982, 91742, 61319, 30733, 0], [851968, 625720, 619428, 609322, 595857, 579520, 560768, 540007, 517580, 493770, 468811, 442890, 416163, 388754, 360767, 332284, 303375, 274099, 244503, 214628, 184508, 154172, 123644, 92946, 62095, 31109, 0], [851968, 647131, 640005, 628682, 613783, 595925, 575657, 553441, 529646, 504570, 478447, 451462, 423763, 395468, 366670, 337447, 307861, 277963, 247795, 217392, 186785, 155997, 125051, 93964, 62751, 31425, 0], [851968, 667530, 659426, 646733, 630282, 610841, 589047, 565404, 540303, 514040, 486844, 458892, 430321, 401237, 371727, 341856, 311681, 281245, 250585, 219731, 188708, 157537, 126236, 94820, 63301, 31691, 0], [851968, 686995, 677732, 663497, 645382, 624312, 601002, 575984, 549649, 522289, 494117, 465296, 435949, 406171, 376037, 345605, 314921, 284024, 252943, 221704, 190329, 158833, 127233, 95539, 63763, 31914, 0], [851968, 705410, 694775, 678829, 658968, 636265, 611488, 585175, 557707, 529355, 500314, 470728, 440706, 410329, 379659, 348747, 317632, 286344, 254909, 223348, 191676, 159910, 128059, 96135, 64146, 32099, 0], [851968, 722804, 710542, 692721, 671063, 646756, 620587, 593080, 564587, 535353, 505549, 475300, 444696, 413806, 382682, 351365, 319886, 288271, 256539, 224709, 192792, 160800, 128742, 96628, 64462, 32251, 0], [851968, 739084, 724915, 705092, 681636, 655797, 628344, 599763, 570366, 540366, 509906, 479091, 447996, 416675, 385171, 353517, 321737, 289850, 257875, 225822, 193703, 161527, 129300, 97029, 64719, 32375, 0], [851968, 754122, 737771, 715878, 690684, 663430, 634829, 605307, 575133, 544482, 513471, 482185, 450682, 419006, 387190, 355260, 323233, 291127, 258953, 226720, 194438, 162112, 129749, 97352, 64926, 32474, 0], [851968, 767870, 749086, 725124, 698301, 669776, 640172, 609846, 579016, 547822, 516356, 484682, 452846, 420881, 388812, 356658, 324433, 292149, 259815, 227439, 195025, 162580, 130107, 97610, 65092, 32554, 0], [851968, 780148, 758777, 732837, 704549, 674924, 644473, 613480, 582112, 550476, 518642, 486657, 454555, 422360, 390090, 357759, 325377, 292953, 260493, 228003, 195486, 162947, 130389, 97812, 65221, 32616, 0], [851968, 790915, 766910, 739151, 709589, 679037, 647887, 616350, 584549, 552561, 520435, 488203, 455891, 423515, 391087, 358617, 326112, 293579, 261021, 228442, 195845, 163233, 130607, 97970, 65322, 32665, 0], [851968, 800054, 773520, 744171, 713544, 682239, 650530, 618565, 586425, 554162, 521809, 489387, 456913, 424397, 391848, 359272, 326673, 294056, 261423, 228776, 196118, 163450, 130774, 98089, 65398, 32702, 0], [851968, 807610, 778771, 748082, 716594, 684692, 652547, 620250, 587849, 555375, 522849, 490283, 457685, 425064, 392423, 359766, 327096, 294416, 261726, 229028, 196324, 163614, 130899, 98179, 65456, 32729, 0], [851968, 813679, 782843, 751068, 718903, 686539, 654061, 621511, 588913, 556282, 523625, 490950, 458261, 425560, 392851, 360134, 327411, 294684, 261952, 229216, 196477, 163736, 130992, 98246, 65499, 32750, 0], [851968, 818431, 785939, 753309, 720624, 687912, 655183, 622445, 589700, 556951, 524198, 491442, 458685, 425926, 393166, 360405, 327643, 294881, 262118, 229354, 196590, 163825, 131061, 98296, 65531, 32765, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi27 : List (List ℤ) := certLo27.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE27 : List ℤ := [821141, 765038, 712006, 665735, 624064, 585359, 553067, 524323, 499153, 475819, 446904, 418098, 388307, 360645, 333374, 307301, 282396, 257942, 235155, 212819, 191490, 171455, 151882, 133501, 115905, 99179, 83737, 69324, 56450, 44919, 35092, 26903, 20294, 10068]
set_option maxRecDepth 200000 in
abbrev V27 (i : ℕ) : Prop := BndOK 27 (gridP27.getD i 0) 10 16 (certLo27.getD i []) (certHi27.getD i []) ∧
  CheckL2 27 (certLo27.getD i []) (UbZAt 27 16 gridP27 certHi27 i) (certE27.getD i 0)
set_option maxRecDepth 200000 in
theorem g27_0 : ∀ r, r < 8 → V27 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v27_0 : V27 0 := g27_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_1 : V27 1 := g27_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_2 : V27 2 := g27_0 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_3 : V27 3 := g27_0 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_4 : V27 4 := g27_0 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_5 : V27 5 := g27_0 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_6 : V27 6 := g27_0 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_7 : V27 7 := g27_0 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g27_1 : ∀ r, r < 8 → V27 (8 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v27_8 : V27 8 := g27_1 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_9 : V27 9 := g27_1 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_10 : V27 10 := g27_1 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_11 : V27 11 := g27_1 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_12 : V27 12 := g27_1 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_13 : V27 13 := g27_1 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_14 : V27 14 := g27_1 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_15 : V27 15 := g27_1 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g27_2 : ∀ r, r < 8 → V27 (16 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v27_16 : V27 16 := g27_2 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_17 : V27 17 := g27_2 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_18 : V27 18 := g27_2 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_19 : V27 19 := g27_2 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_20 : V27 20 := g27_2 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_21 : V27 21 := g27_2 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_22 : V27 22 := g27_2 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_23 : V27 23 := g27_2 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g27_3 : ∀ r, r < 8 → V27 (24 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v27_24 : V27 24 := g27_3 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_25 : V27 25 := g27_3 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_26 : V27 26 := g27_3 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_27 : V27 27 := g27_3 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_28 : V27 28 := g27_3 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_29 : V27 29 := g27_3 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_30 : V27 30 := g27_3 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_31 : V27 31 := g27_3 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g27_4 : ∀ r, r < 2 → V27 (32 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v27_32 : V27 32 := g27_4 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v27_33 : V27 33 := g27_4 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem len27 : gridP27.length = 34 := rfl
set_option maxRecDepth 200000 in
theorem vall27 : ∀ i : Fin gridP27.length, V27 i.1
  | ⟨0, _⟩ => v27_0
  | ⟨1, _⟩ => v27_1
  | ⟨2, _⟩ => v27_2
  | ⟨3, _⟩ => v27_3
  | ⟨4, _⟩ => v27_4
  | ⟨5, _⟩ => v27_5
  | ⟨6, _⟩ => v27_6
  | ⟨7, _⟩ => v27_7
  | ⟨8, _⟩ => v27_8
  | ⟨9, _⟩ => v27_9
  | ⟨10, _⟩ => v27_10
  | ⟨11, _⟩ => v27_11
  | ⟨12, _⟩ => v27_12
  | ⟨13, _⟩ => v27_13
  | ⟨14, _⟩ => v27_14
  | ⟨15, _⟩ => v27_15
  | ⟨16, _⟩ => v27_16
  | ⟨17, _⟩ => v27_17
  | ⟨18, _⟩ => v27_18
  | ⟨19, _⟩ => v27_19
  | ⟨20, _⟩ => v27_20
  | ⟨21, _⟩ => v27_21
  | ⟨22, _⟩ => v27_22
  | ⟨23, _⟩ => v27_23
  | ⟨24, _⟩ => v27_24
  | ⟨25, _⟩ => v27_25
  | ⟨26, _⟩ => v27_26
  | ⟨27, _⟩ => v27_27
  | ⟨28, _⟩ => v27_28
  | ⟨29, _⟩ => v27_29
  | ⟨30, _⟩ => v27_30
  | ⟨31, _⟩ => v27_31
  | ⟨32, _⟩ => v27_32
  | ⟨33, _⟩ => v27_33
  | ⟨n + 34, h⟩ => absurd h (by rw [len27]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP27 : LemmaP 27 :=
  lemmaP_of_certL2 27 10 16 (by norm_num) (by norm_num) gridP27 certLo27 certHi27 certE27
    (by rw [len27]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall27 i).1) (fun i => (vall27 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=28 F=16 (35 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP28 : List ℕ := [1024, 1271, 1559, 1893, 2279, 2728, 3250, 3861, 4581, 5439, 6474, 7718, 9209, 10997, 13154, 15774, 18964, 22878, 27722, 33773, 41375, 51075, 63549, 79802, 101287, 130292, 169994, 225699, 306096, 425942, 613255, 927789, 1519897, 2907388, 9046041]
set_option maxRecDepth 200000 in
noncomputable def certLo28 : List (List ℤ) := [[884736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [884736, 48582, 48381, 48047, 47578, 46976, 46239, 45370, 44366, 43228, 41958, 40553, 39015, 37344, 35539, 33601, 31530, 29326, 26989, 24520, 21917, 19183, 16315, 13316, 10185, 6921, 3526, 0], [884736, 94246, 93853, 93198, 92281, 91103, 89663, 87962, 86001, 83779, 81297, 78556, 75556, 72298, 68782, 65009, 60980, 56695, 52155, 47362, 42316, 37018, 31470, 25671, 19623, 13328, 6787, 0], [884736, 137198, 136619, 135652, 134301, 132563, 130442, 127936, 125048, 121779, 118130, 114103, 109699, 104920, 99768, 94245, 88354, 82097, 75477, 68495, 61156, 53460, 45413, 37016, 28273, 19187, 9761, 0], [884736, 177672, 176908, 175635, 173854, 171567, 168775, 165481, 161686, 157394, 152607, 147330, 141565, 135318, 128591, 121391, 113722, 105588, 96996, 87951, 78458, 68524, 58155, 47356, 36135, 24497, 12450, 0], [884736, 216191, 215242, 213660, 211448, 208609, 205146, 201063, 196364, 191054, 185140, 178628, 171525, 163838, 155576, 146746, 137358, 127420, 116942, 105934, 94406, 82367, 69828, 56800, 43292, 29316, 14881, 0], [884736, 252902, 251764, 249868, 247219, 243820, 239678, 234798, 229190, 222861, 215822, 208083, 199655, 190551, 180785, 170368, 159316, 147642, 135360, 122487, 109037, 95025, 80466, 65375, 49769, 33660, 17066, 0], [884736, 288150, 286816, 284596, 281495, 277520, 272681, 266987, 260452, 253089, 244913, 235940, 226189, 215678, 204426, 192452, 179778, 166423, 152409, 137756, 122485, 106617, 90172, 73172, 55635, 37581, 19030, 0], [884736, 322184, 320645, 318085, 314512, 309937, 304373, 297837, 290347, 281923, 272589, 262367, 251284, 239366, 226639, 213131, 198869, 183883, 168198, 151844, 134846, 117232, 99027, 80257, 60946, 41117, 20794, 0], [884736, 355319, 353561, 350639, 346564, 341353, 335026, 327605, 319119, 309596, 299068, 287568, 275133, 261796, 247594, 232565, 216743, 200164, 182865, 164878, 146238, 126976, 107124, 86710, 65765, 44314, 22384, 0], [884736, 387806, 385811, 382497, 377881, 371988, 364844, 356485, 346947, 336272, 324504, 311687, 297868, 283094, 267411, 250867, 233505, 215371, 196506, 176952, 156747, 135929, 114534, 92594, 70142, 47207, 23817, 0], [884736, 419365, 417113, 413376, 408178, 401553, 393541, 384189, 373549, 361677, 348630, 334468, 319250, 303037, 285886, 267854, 248995, 229362, 209003, 187966, 166295, 144031, 121214, 97878, 74058, 49786, 25091, 0], [884736, 449797, 447266, 443071, 437247, 429840, 420907, 410511, 398722, 385613, 371260, 355738, 339122, 321485, 302896, 283422, 263127, 242070, 220306, 197887, 174860, 151271, 127160, 102565, 77520, 52059, 26209, 0], [884736, 479037, 476202, 471512, 465013, 456770, 446860, 435368, 422386, 408008, 392329, 375443, 357440, 338407, 318424, 297567, 275909, 253513, 230440, 206745, 182479, 157687, 132411, 106689, 80557, 54046, 27185, 0], [884736, 507173, 504005, 498773, 491542, 482401, 471453, 458809, 444588, 428909, 411889, 393640, 374268, 353872, 332545, 310371, 287426, 263779, 239495, 214629, 189234, 163356, 137036, 110311, 83216, 55781, 28034, 0], [884736, 534281, 530744, 524915, 516886, 506776, 494721, 480867, 465362, 448354, 429983, 410379, 389664, 367950, 345336, 321913, 297762, 272955, 247556, 221622, 195205, 168350, 141097, 113483, 85538, 57293, 28772, 0], [884736, 560301, 556353, 549866, 540966, 529813, 516585, 501467, 484643, 466290, 446572, 425637, 403621, 380644, 356814, 332223, 306955, 281083, 254670, 227773, 200441, 172716, 144638, 116241, 87553, 58601, 29410, 0], [884736, 585300, 580892, 573674, 563820, 551543, 537071, 520638, 502466, 482762, 461711, 439480, 416214, 392039, 367067, 341393, 315099, 288256, 260927, 233165, 205017, 176522, 147717, 118633, 89297, 59732, 29960, 0], [884736, 609335, 604406, 596371, 585469, 571979, 556195, 538402, 518861, 497810, 475453, 451970, 427514, 402213, 376180, 349509, 322279, 294559, 266407, 237874, 209002, 179829, 150386, 120703, 90802, 60706, 30433, 0], [884736, 632441, 626916, 617963, 605908, 591117, 573955, 554765, 533848, 511468, 487846, 463168, 437589, 411241, 384232, 356651, 328575, 300068, 271183, 241967, 212458, 182690, 152691, 122487, 92098, 61543, 30839, 0], [884736, 654553, 648344, 638361, 625044, 608866, 590276, 569672, 547395, 523725, 498895, 473094, 446476, 419167, 391272, 362873, 334042, 304838, 275308, 245493, 215429, 185145, 154666, 124013, 93204, 62257, 31185, 0], [884736, 675790, 668785, 657636, 642937, 625289, 605227, 583206, 559592, 534682, 508711, 481863, 454289, 426107, 397412, 368283, 338782, 308962, 278865, 248529, 217982, 187251, 156357, 125317, 94149, 62866, 31479, 0], [884736, 696065, 688129, 675668, 659473, 640289, 618739, 595322, 570425, 544346, 517315, 489511, 461072, 432107, 402704, 372931, 342843, 312488, 281901, 251114, 220153, 189039, 157790, 126422, 94949, 63381, 31728, 0], [884736, 715378, 706347, 692414, 674618, 653854, 630825, 606058, 579947, 552783, 524785, 496118, 466908, 437253, 407228, 376893, 346298, 315481, 284474, 253302, 221987, 190548, 158999, 127353, 95621, 63814, 31937, 0], [884736, 733711, 723387, 707818, 688333, 665975, 641503, 615456, 588220, 560068, 531201, 501769, 471881, 441623, 411060, 380243, 349212, 318002, 286636, 255138, 223525, 191811, 160010, 128131, 96183, 64175, 32112, 0], [884736, 751099, 739242, 721873, 700637, 676699, 650846, 623607, 595343, 566305, 536669, 506565, 476089, 445310, 414286, 383056, 351656, 320112, 288445, 256672, 224808, 192865, 160852, 128779, 96651, 64475, 32256, 0], [884736, 767391, 753740, 734441, 711444, 685989, 658854, 630536, 601360, 571545, 541243, 510565, 479587, 448369, 416956, 385382, 353673, 321852, 289934, 257934, 225863, 193730, 161544, 129310, 97034, 64721, 32375, 0], [884736, 782551, 766832, 745517, 720796, 693921, 665624, 636349, 606378, 575896, 545029, 513864, 482466, 450882, 419146, 387286, 355323, 323273, 291149, 258963, 226722, 194435, 162106, 129742, 97346, 64921, 32472, 0], [884736, 796485, 778445, 755092, 728737, 700573, 671250, 641149, 610501, 579457, 548116, 516549, 484804, 452919, 420919, 388826, 356655, 324420, 292130, 259792, 227415, 195002, 162559, 130089, 97596, 65082, 32549, 0], [884736, 809046, 788503, 763173, 735328, 706031, 675830, 645033, 613824, 582317, 550590, 518696, 486671, 454543, 422331, 390051, 357715, 325331, 292908, 260451, 227964, 195452, 162918, 130365, 97795, 65209, 32610, 0], [884736, 820136, 797011, 769841, 740684, 710423, 679491, 648124, 616458, 584578, 552542, 520387, 488139, 455819, 423439, 391012, 358545, 326045, 293517, 260966, 228394, 195804, 163199, 130580, 97950, 65309, 32658, 0], [884736, 829701, 804041, 775227, 744953, 713895, 682369, 650544, 618514, 586340, 554061, 521701, 489279, 456808, 424298, 391756, 359188, 326598, 293989, 261364, 228726, 196076, 163416, 130747, 98069, 65385, 32695, 0], [884736, 837715, 809698, 779475, 748283, 716585, 684589, 652404, 620092, 587690, 555222, 522704, 490149, 457563, 424953, 392323, 359678, 327018, 294348, 261667, 228979, 196283, 163581, 130873, 98161, 65444, 32723, 0], [884736, 844225, 814128, 782747, 750825, 718627, 686268, 653808, 621281, 588705, 556095, 523458, 490802, 458129, 425444, 392749, 360045, 327334, 294617, 261894, 229168, 196438, 163704, 130968, 98229, 65488, 32744, 0], [884736, 849402, 817543, 785235, 752745, 720163, 687528, 654859, 622169, 589463, 556746, 524021, 491289, 458551, 425810, 393065, 360318, 327568, 294817, 262063, 229309, 196553, 163796, 131038, 98279, 65520, 32760, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi28 : List (List ℤ) := certLo28.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE28 : List ℤ := [852884, 797453, 745078, 696437, 654211, 615210, 581164, 551209, 525709, 503486, 477136, 447603, 417908, 389375, 362070, 335163, 309538, 285061, 261584, 238580, 217046, 195911, 175707, 156384, 138191, 120489, 103898, 88330, 73792, 60558, 48797, 38531, 29821, 22754, 14492]
set_option maxRecDepth 200000 in
abbrev V28 (i : ℕ) : Prop := BndOK 28 (gridP28.getD i 0) 10 16 (certLo28.getD i []) (certHi28.getD i []) ∧
  CheckL2 28 (certLo28.getD i []) (UbZAt 28 16 gridP28 certHi28 i) (certE28.getD i 0)
set_option maxRecDepth 200000 in
theorem g28_0 : ∀ r, r < 8 → V28 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v28_0 : V28 0 := g28_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_1 : V28 1 := g28_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_2 : V28 2 := g28_0 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_3 : V28 3 := g28_0 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_4 : V28 4 := g28_0 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_5 : V28 5 := g28_0 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_6 : V28 6 := g28_0 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_7 : V28 7 := g28_0 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g28_1 : ∀ r, r < 8 → V28 (8 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v28_8 : V28 8 := g28_1 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_9 : V28 9 := g28_1 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_10 : V28 10 := g28_1 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_11 : V28 11 := g28_1 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_12 : V28 12 := g28_1 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_13 : V28 13 := g28_1 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_14 : V28 14 := g28_1 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_15 : V28 15 := g28_1 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g28_2 : ∀ r, r < 8 → V28 (16 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v28_16 : V28 16 := g28_2 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_17 : V28 17 := g28_2 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_18 : V28 18 := g28_2 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_19 : V28 19 := g28_2 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_20 : V28 20 := g28_2 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_21 : V28 21 := g28_2 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_22 : V28 22 := g28_2 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_23 : V28 23 := g28_2 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g28_3 : ∀ r, r < 8 → V28 (24 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v28_24 : V28 24 := g28_3 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_25 : V28 25 := g28_3 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_26 : V28 26 := g28_3 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_27 : V28 27 := g28_3 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_28 : V28 28 := g28_3 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_29 : V28 29 := g28_3 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_30 : V28 30 := g28_3 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_31 : V28 31 := g28_3 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g28_4 : ∀ r, r < 3 → V28 (32 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v28_32 : V28 32 := g28_4 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_33 : V28 33 := g28_4 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v28_34 : V28 34 := g28_4 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem len28 : gridP28.length = 35 := rfl
set_option maxRecDepth 200000 in
theorem vall28 : ∀ i : Fin gridP28.length, V28 i.1
  | ⟨0, _⟩ => v28_0
  | ⟨1, _⟩ => v28_1
  | ⟨2, _⟩ => v28_2
  | ⟨3, _⟩ => v28_3
  | ⟨4, _⟩ => v28_4
  | ⟨5, _⟩ => v28_5
  | ⟨6, _⟩ => v28_6
  | ⟨7, _⟩ => v28_7
  | ⟨8, _⟩ => v28_8
  | ⟨9, _⟩ => v28_9
  | ⟨10, _⟩ => v28_10
  | ⟨11, _⟩ => v28_11
  | ⟨12, _⟩ => v28_12
  | ⟨13, _⟩ => v28_13
  | ⟨14, _⟩ => v28_14
  | ⟨15, _⟩ => v28_15
  | ⟨16, _⟩ => v28_16
  | ⟨17, _⟩ => v28_17
  | ⟨18, _⟩ => v28_18
  | ⟨19, _⟩ => v28_19
  | ⟨20, _⟩ => v28_20
  | ⟨21, _⟩ => v28_21
  | ⟨22, _⟩ => v28_22
  | ⟨23, _⟩ => v28_23
  | ⟨24, _⟩ => v28_24
  | ⟨25, _⟩ => v28_25
  | ⟨26, _⟩ => v28_26
  | ⟨27, _⟩ => v28_27
  | ⟨28, _⟩ => v28_28
  | ⟨29, _⟩ => v28_29
  | ⟨30, _⟩ => v28_30
  | ⟨31, _⟩ => v28_31
  | ⟨32, _⟩ => v28_32
  | ⟨33, _⟩ => v28_33
  | ⟨34, _⟩ => v28_34
  | ⟨n + 35, h⟩ => absurd h (by rw [len28]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP28 : LemmaP 28 :=
  lemmaP_of_certL2 28 10 16 (by norm_num) (by norm_num) gridP28 certLo28 certHi28 certE28
    (by rw [len28]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall28 i).1) (fun i => (vall28 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=29 F=16 (37 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP29 : List ℕ := [1024, 1262, 1537, 1853, 2218, 2638, 3125, 3690, 4352, 5132, 6061, 7175, 8501, 10088, 11981, 14252, 16995, 20333, 24408, 29426, 35631, 43417, 53248, 65807, 82058, 103386, 131819, 170384, 223972, 300130, 411675, 582518, 858482, 1348294, 2373909, 5521588, 175249748]
set_option maxRecDepth 200000 in
noncomputable def certLo29 : List (List ℤ) := [[917504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [917504, 48700, 48513, 48201, 47764, 47203, 46517, 45706, 44771, 43711, 42526, 41217, 39784, 38227, 36545, 34738, 32808, 30754, 28575, 26273, 23847, 21298, 18625, 15828, 12909, 9866, 6700, 3411, 0], [917504, 94400, 94035, 93425, 92572, 91476, 90136, 88553, 86727, 84659, 82349, 79797, 77004, 73970, 70695, 67181, 63428, 59436, 55206, 50740, 46036, 41097, 35924, 30516, 24875, 19002, 12898, 6563, 0], [917504, 137329, 136790, 135893, 134636, 133022, 131051, 128722, 126038, 122999, 119606, 115861, 111764, 107318, 102523, 97383, 91897, 86069, 79901, 73394, 66551, 59374, 51865, 44028, 35864, 27377, 18568, 9442, 0], [917504, 178057, 177348, 176165, 174510, 172385, 169790, 166727, 163198, 159206, 154752, 149840, 144473, 138653, 132386, 125673, 118520, 110930, 102908, 94458, 85586, 76296, 66592, 56481, 45968, 35058, 23756, 12068, 0], [917504, 216683, 215802, 214335, 212282, 209647, 206432, 202639, 198273, 193338, 187838, 181779, 175166, 168006, 160305, 152070, 143307, 134025, 124231, 113934, 103141, 91860, 80102, 67873, 55184, 42043, 28459, 14442, 0], [917504, 253673, 252617, 250860, 248403, 245251, 241406, 236876, 231667, 225784, 219237, 212034, 204184, 195697, 186584, 176856, 166524, 155600, 144097, 132027, 119402, 106235, 92540, 78330, 63617, 48414, 32735, 16593, 0], [917504, 289139, 287904, 285849, 282977, 279295, 274809, 269528, 263461, 256621, 249019, 240668, 231583, 221779, 211271, 200077, 188213, 175696, 162545, 148776, 134407, 119457, 103943, 87883, 71295, 54196, 36602, 18531, 0], [917504, 323457, 322035, 319668, 316364, 312131, 306979, 300922, 293974, 286151, 277472, 267957, 257625, 246499, 234602, 221955, 208582, 194508, 179756, 164349, 148311, 131666, 114436, 96644, 78312, 59460, 40111, 20284, 0], [917504, 356774, 355154, 352459, 348699, 343887, 338038, 331171, 323307, 314471, 304687, 293983, 282388, 269931, 256643, 242554, 227695, 212097, 195791, 178806, 161172, 142918, 124072, 104660, 84708, 64243, 43288, 21866, 0], [917504, 389346, 387512, 384466, 380219, 374790, 368202, 360481, 351657, 341763, 330834, 318907, 306022, 292216, 277529, 262002, 245672, 228579, 210760, 192251, 173088, 153304, 132933, 112005, 90549, 68595, 46169, 23296, 0], [917504, 421236, 419172, 415745, 410973, 404883, 397505, 388877, 379040, 368038, 355920, 342733, 328528, 313355, 297264, 280304, 262523, 243966, 224679, 204705, 184082, 162851, 141048, 118707, 95861, 72539, 48771, 24582, 0], [917504, 452081, 449768, 445931, 440596, 433800, 425585, 416002, 405107, 392959, 379619, 365151, 349617, 333080, 315601, 297238, 278048, 258085, 237399, 216040, 194051, 171476, 148352, 124719, 100608, 76052, 51081, 25722, 0], [917504, 481947, 479362, 475081, 469139, 461585, 452479, 441888, 429886, 416549, 401957, 386187, 369317, 351423, 332577, 312847, 292297, 270989, 248978, 226317, 203055, 179237, 154903, 130091, 104837, 79173, 53128, 26728, 0], [917504, 510645, 507766, 503003, 496407, 488044, 477993, 466345, 453194, 438637, 422772, 405696, 387500, 368274, 348100, 327056, 305212, 282635, 259387, 235521, 211089, 186137, 160708, 134838, 108563, 81914, 54920, 27607, 0], [917504, 538262, 535060, 529772, 522467, 513235, 502182, 489423, 475079, 459271, 442119, 423737, 404232, 383705, 362248, 339947, 316879, 293114, 268715, 243739, 218238, 192258, 165840, 139022, 111837, 84317, 56488, 28374, 0], [917504, 564879, 561319, 555455, 547378, 537210, 525090, 511164, 495585, 478499, 460049, 440366, 419575, 397785, 375097, 351604, 327384, 302511, 277050, 251056, 224582, 197672, 170367, 142703, 114711, 86421, 57857, 29043, 0], [917504, 590561, 586603, 580100, 571179, 560000, 546742, 531593, 514738, 496352, 476601, 455634, 433586, 410579, 386719, 362100, 336805, 310907, 284469, 257549, 230194, 202448, 174350, 145934, 117228, 88259, 59051, 29625, 0], [917504, 615247, 610844, 603633, 593787, 581520, 567059, 550637, 532476, 512782, 491742, 469520, 446263, 422097, 397133, 371466, 345179, 318342, 291019, 263263, 235119, 206629, 177829, 148749, 119416, 89855, 60086, 30129, 0], [917504, 639001, 634093, 626093, 615234, 601793, 586062, 568322, 548834, 527834, 505527, 482091, 457678, 432419, 406425, 379789, 352593, 324904, 296781, 268275, 239428, 210279, 180859, 151196, 121315, 91237, 60981, 30564, 0], [917504, 661760, 656281, 647399, 635431, 620736, 603676, 584587, 563769, 541483, 517950, 493355, 467854, 441578, 414634, 387115, 359096, 330642, 301806, 272635, 243168, 213440, 183478, 153307, 122950, 92426, 61750, 30937, 0], [917504, 683670, 677534, 667659, 654473, 638437, 619991, 599528, 577384, 553839, 529125, 503432, 476912, 449695, 421882, 393560, 364799, 335659, 306189, 276430, 246417, 216180, 185744, 155132, 124362, 93450, 62411, 31257, 0], [917504, 704654, 697758, 686768, 672254, 654799, 634928, 613088, 589643, 564889, 539059, 512341, 484884, 456808, 428210, 399169, 369749, 340003, 309974, 279700, 249211, 218533, 187688, 156695, 125569, 94326, 62976, 31531, 0], [917504, 724731, 716952, 704706, 688753, 669813, 648496, 625294, 600593, 574690, 547819, 520157, 491847, 462998, 433699, 404020, 374019, 343741, 313226, 282505, 251603, 220545, 189347, 158027, 126598, 95071, 63456, 31763, 0], [917504, 743906, 735089, 721436, 703938, 683464, 660701, 636175, 610278, 583304, 555474, 526957, 497879, 468342, 438423, 408185, 377676, 346937, 316001, 284894, 253639, 222254, 190756, 159157, 127469, 95701, 63862, 31960, 0], [917504, 762163, 752123, 736903, 717770, 695739, 671558, 645767, 618752, 590794, 562098, 532814, 503057, 472915, 442455, 411731, 380784, 349648, 318351, 286915, 255358, 223697, 191943, 160109, 128202, 96232, 64204, 32125, 0], [917504, 779471, 767989, 751045, 730214, 706634, 681090, 654115, 626077, 597232, 567763, 537804, 507454, 476788, 445862, 414721, 383400, 351927, 320324, 288610, 256799, 224904, 192937, 160904, 128815, 96674, 64489, 32262, 0], [917504, 795770, 782597, 763795, 741240, 716159, 689337, 661279, 632321, 602691, 572548, 542005, 511145, 480031, 448709, 417216, 385580, 353823, 321964, 290017, 257994, 225905, 193759, 161563, 129321, 97040, 64724, 32376, 0], [917504, 811034, 795902, 775139, 750877, 724375, 696380, 667352, 637584, 607272, 576548, 545506, 514214, 482722, 451068, 419279, 387380, 355387, 323315, 291176, 258977, 226729, 194436, 162104, 129737, 97341, 64917, 32469, 0], [917504, 825125, 807781, 785017, 759123, 731318, 702277, 672402, 641938, 611046, 579834, 548375, 516724, 484919, 452990, 420960, 388845, 356659, 324413, 292116, 259775, 227396, 194984, 162542, 130074, 97584, 65073, 32545, 0], [917504, 837923, 818167, 793437, 766035, 737070, 707125, 676529, 645481, 614108, 582491, 550690, 518746, 486687, 454535, 422309, 390019, 357678, 325293, 292869, 260414, 227930, 195422, 162892, 130344, 97778, 65198, 32605, 0], [917504, 849358, 827071, 800479, 771726, 741760, 711050, 679854, 648325, 616558, 584614, 552537, 520355, 488092, 455763, 423379, 390951, 358486, 325989, 293466, 260919, 228352, 195768, 163169, 130557, 97932, 65297, 32652, 0], [917504, 859285, 834481, 806206, 776292, 745489, 714153, 682472, 650558, 618477, 586274, 553978, 521611, 489188, 456719, 424213, 391676, 359115, 326531, 293929, 261312, 228681, 196038, 163384, 130722, 98051, 65374, 32689, 0], [917504, 867706, 840516, 810775, 779894, 748410, 716571, 684506, 652288, 619962, 587556, 555091, 522579, 490032, 457455, 424854, 392234, 359598, 326947, 294285, 261613, 228933, 196244, 163549, 130849, 98143, 65432, 32718, 0], [917504, 874660, 845316, 814347, 782682, 750658, 718426, 686062, 653609, 621093, 588532, 555937, 523316, 490673, 458014, 425341, 392658, 359964, 327263, 294556, 261842, 229124, 196401, 163675, 130945, 98212, 65477, 32739, 0], [917504, 880260, 849058, 817090, 784807, 752364, 719829, 687236, 654605, 621946, 589267, 556574, 523869, 491155, 458434, 425707, 392975, 360240, 327500, 294758, 262014, 229267, 196519, 163769, 131017, 98264, 65510, 32755, 0], [917504, 884591, 851875, 819133, 786380, 753622, 720862, 688099, 655336, 622571, 589806, 557040, 524274, 491508, 458741, 425975, 393208, 360441, 327674, 294907, 262139, 229372, 196605, 163837, 131070, 98302, 65535, 32767, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi29 : List (List ℤ) := certLo29.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE29 : List ℤ := [886409, 829112, 775188, 728054, 683611, 645240, 609825, 579630, 552596, 529349, 506176, 477330, 448767, 419138, 390827, 363839, 338021, 312568, 288312, 264516, 242377, 220602, 199791, 179863, 160767, 142480, 124997, 108541, 92844, 78181, 64810, 52609, 41976, 32884, 25335, 19098, 8578]
set_option maxRecDepth 200000 in
abbrev V29 (i : ℕ) : Prop := BndOK 29 (gridP29.getD i 0) 10 16 (certLo29.getD i []) (certHi29.getD i []) ∧
  CheckL2 29 (certLo29.getD i []) (UbZAt 29 16 gridP29 certHi29 i) (certE29.getD i 0)
set_option maxRecDepth 200000 in
theorem g29_0 : ∀ r, r < 8 → V29 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v29_0 : V29 0 := g29_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_1 : V29 1 := g29_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_2 : V29 2 := g29_0 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_3 : V29 3 := g29_0 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_4 : V29 4 := g29_0 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_5 : V29 5 := g29_0 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_6 : V29 6 := g29_0 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_7 : V29 7 := g29_0 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g29_1 : ∀ r, r < 8 → V29 (8 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v29_8 : V29 8 := g29_1 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_9 : V29 9 := g29_1 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_10 : V29 10 := g29_1 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_11 : V29 11 := g29_1 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_12 : V29 12 := g29_1 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_13 : V29 13 := g29_1 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_14 : V29 14 := g29_1 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_15 : V29 15 := g29_1 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g29_2 : ∀ r, r < 8 → V29 (16 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v29_16 : V29 16 := g29_2 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_17 : V29 17 := g29_2 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_18 : V29 18 := g29_2 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_19 : V29 19 := g29_2 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_20 : V29 20 := g29_2 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_21 : V29 21 := g29_2 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_22 : V29 22 := g29_2 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_23 : V29 23 := g29_2 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g29_3 : ∀ r, r < 8 → V29 (24 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v29_24 : V29 24 := g29_3 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_25 : V29 25 := g29_3 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_26 : V29 26 := g29_3 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_27 : V29 27 := g29_3 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_28 : V29 28 := g29_3 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_29 : V29 29 := g29_3 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_30 : V29 30 := g29_3 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_31 : V29 31 := g29_3 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g29_4 : ∀ r, r < 5 → V29 (32 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v29_32 : V29 32 := g29_4 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_33 : V29 33 := g29_4 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_34 : V29 34 := g29_4 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_35 : V29 35 := g29_4 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v29_36 : V29 36 := g29_4 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem len29 : gridP29.length = 37 := rfl
set_option maxRecDepth 200000 in
theorem vall29 : ∀ i : Fin gridP29.length, V29 i.1
  | ⟨0, _⟩ => v29_0
  | ⟨1, _⟩ => v29_1
  | ⟨2, _⟩ => v29_2
  | ⟨3, _⟩ => v29_3
  | ⟨4, _⟩ => v29_4
  | ⟨5, _⟩ => v29_5
  | ⟨6, _⟩ => v29_6
  | ⟨7, _⟩ => v29_7
  | ⟨8, _⟩ => v29_8
  | ⟨9, _⟩ => v29_9
  | ⟨10, _⟩ => v29_10
  | ⟨11, _⟩ => v29_11
  | ⟨12, _⟩ => v29_12
  | ⟨13, _⟩ => v29_13
  | ⟨14, _⟩ => v29_14
  | ⟨15, _⟩ => v29_15
  | ⟨16, _⟩ => v29_16
  | ⟨17, _⟩ => v29_17
  | ⟨18, _⟩ => v29_18
  | ⟨19, _⟩ => v29_19
  | ⟨20, _⟩ => v29_20
  | ⟨21, _⟩ => v29_21
  | ⟨22, _⟩ => v29_22
  | ⟨23, _⟩ => v29_23
  | ⟨24, _⟩ => v29_24
  | ⟨25, _⟩ => v29_25
  | ⟨26, _⟩ => v29_26
  | ⟨27, _⟩ => v29_27
  | ⟨28, _⟩ => v29_28
  | ⟨29, _⟩ => v29_29
  | ⟨30, _⟩ => v29_30
  | ⟨31, _⟩ => v29_31
  | ⟨32, _⟩ => v29_32
  | ⟨33, _⟩ => v29_33
  | ⟨34, _⟩ => v29_34
  | ⟨35, _⟩ => v29_35
  | ⟨36, _⟩ => v29_36
  | ⟨n + 37, h⟩ => absurd h (by rw [len29]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP29 : LemmaP 29 :=
  lemmaP_of_certL2 29 10 16 (by norm_num) (by norm_num) gridP29 certLo29 certHi29 certE29
    (by rw [len29]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall29 i).1) (fun i => (vall29 i).2)
-- generated by .oma/scratch/wDB/r9/gencertL6.py N=30 F=16 (38 grid points)
set_option maxRecDepth 200000 in
noncomputable def gridP30 : List ℕ := [1024, 1253, 1516, 1818, 2164, 2561, 3017, 3543, 4153, 4868, 5710, 6718, 7910, 9321, 11001, 13004, 15395, 18269, 21749, 25977, 31157, 37561, 45520, 55515, 68210, 84539, 105837, 133904, 171670, 223445, 296276, 401246, 559080, 807363, 1229857, 2047373, 4106459, 16491226]
set_option maxRecDepth 200000 in
noncomputable def certLo30 : List (List ℤ) := [[950272, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [950272, 48688, 48514, 48223, 47816, 47293, 46654, 45899, 45027, 44040, 42936, 41716, 40381, 38929, 37362, 35679, 33880, 31965, 29935, 27789, 25528, 23152, 20660, 18053, 15331, 12494, 9542, 6476, 3295, 0], [950272, 94430, 94090, 93522, 92727, 91705, 90457, 88982, 87280, 85353, 83200, 80821, 78217, 75388, 72336, 69059, 65559, 61835, 57890, 53723, 49334, 44725, 39897, 34849, 29582, 24098, 18397, 12479, 6347, 0], [950272, 137649, 137147, 136310, 135138, 133632, 131792, 129619, 127114, 124277, 121110, 117613, 113787, 109634, 105155, 100351, 95224, 89776, 84007, 77921, 71518, 64801, 57772, 50432, 42784, 34829, 26572, 18012, 9154, 0], [950272, 178577, 177915, 176812, 175269, 173287, 170866, 168008, 164715, 160989, 156831, 152244, 147230, 141792, 135933, 129656, 122964, 115861, 108350, 100435, 92121, 83410, 74308, 64818, 54945, 44694, 34069, 23075, 11717, 0], [950272, 217525, 216703, 215335, 213421, 210964, 207964, 204425, 200350, 195743, 190606, 184944, 178763, 172066, 164860, 157149, 148940, 140239, 131053, 121388, 111251, 100649, 89589, 78080, 66128, 53741, 40927, 27693, 14048, 0], [950272, 254711, 253728, 252092, 249804, 246867, 243285, 239061, 234202, 228713, 222601, 215872, 208534, 200595, 192065, 182951, 173265, 163015, 152212, 140866, 128989, 116591, 103683, 90277, 76383, 62013, 47178, 31891, 16161, 0], [950272, 290408, 289260, 287349, 284678, 281251, 277075, 272156, 266502, 260123, 253028, 245228, 236735, 227561, 217720, 207225, 196090, 184331, 171961, 158997, 145452, 131344, 116686, 101495, 85786, 69575, 52875, 35703, 18073, 0], [950272, 324853, 323534, 321338, 318270, 314338, 309550, 303916, 297448, 290160, 282067, 273184, 263528, 253118, 241971, 230108, 217548, 204311, 190418, 175889, 160743, 145003, 128687, 111816, 94409, 76486, 58066, 39166, 19805, 0], [950272, 358386, 356886, 354390, 350905, 346443, 341015, 334636, 327323, 319097, 309977, 299986, 289147, 277486, 265028, 251799, 237825, 223132, 207748, 191697, 175007, 157702, 139807, 121348, 102347, 82827, 62812, 42322, 21378, 0], [950272, 391080, 389386, 386572, 382646, 377622, 371520, 364360, 356166, 346964, 336785, 325657, 313613, 300686, 286908, 272315, 256939, 240813, 223971, 206446, 188267, 169467, 150075, 130118, 109626, 88623, 67136, 45188, 22802, 0], [950272, 423321, 421419, 418259, 413856, 408230, 401405, 393412, 384283, 374055, 362767, 350457, 337170, 322946, 307829, 291860, 275082, 257535, 239260, 220293, 200674, 180436, 159613, 138239, 116343, 93954, 71100, 47807, 24099, 0], [950272, 454572, 452446, 448916, 444004, 437736, 430147, 421278, 411172, 399879, 387448, 373933, 359386, 343860, 327408, 310082, 291932, 273006, 253350, 233009, 212023, 190434, 168278, 145590, 122403, 98748, 74655, 50149, 25256, 0], [950272, 484784, 482416, 478489, 473030, 466078, 457680, 447889, 436764, 424368, 410765, 396023, 380207, 363381, 345610, 326953, 307471, 287216, 266243, 244599, 222332, 199483, 176093, 152198, 127834, 103032, 77821, 52229, 26280, 0], [950272, 514042, 511411, 507052, 501004, 493319, 484059, 473295, 461103, 447564, 432760, 416771, 399678, 381559, 362486, 342531, 321759, 300231, 278006, 255135, 231668, 207651, 183124, 158125, 132690, 106850, 80636, 54073, 27187, 0], [950272, 542285, 539367, 534539, 527855, 519383, 509207, 497418, 484115, 469398, 453367, 436121, 417755, 398357, 378014, 356802, 334795, 312059, 288654, 264638, 240061, 214969, 189403, 163403, 137002, 110232, 83123, 55698, 27984, 0], [950272, 569461, 566228, 560890, 553517, 544202, 533054, 520190, 505734, 489809, 472537, 454034, 434408, 413762, 392189, 369774, 346596, 322723, 298221, 273146, 247550, 221478, 194972, 168071, 140806, 113209, 85306, 57122, 28680, 0], [950272, 595661, 592081, 586183, 578061, 567839, 555656, 541664, 526013, 508854, 490330, 470575, 449710, 427850, 405094, 381533, 357250, 332316, 306795, 280746, 254218, 227258, 199904, 172193, 144157, 115825, 87221, 58369, 29289, 0], [950272, 620953, 616986, 610469, 601528, 590327, 577044, 561868, 544984, 526570, 506789, 485794, 463718, 440684, 416798, 392154, 366835, 340914, 314455, 287514, 260140, 232376, 204260, 175827, 147105, 118121, 88899, 59459, 29821, 0], [950272, 645286, 640888, 633685, 623851, 611596, 597149, 580741, 562594, 542914, 521887, 499678, 476433, 452278, 427324, 401667, 375389, 348561, 321246, 293497, 265360, 236877, 208083, 179008, 149680, 120124, 90360, 60407, 30282, 0], [950272, 668721, 663836, 655871, 645057, 631668, 615991, 598307, 578876, 557930, 535675, 512288, 487921, 462706, 436752, 410155, 382994, 355338, 327246, 298769, 269949, 240824, 211428, 181787, 151926, 121868, 91630, 61230, 30682, 0], [950272, 691300, 685862, 677043, 665154, 650546, 633577, 614580, 593852, 571651, 548198, 523678, 498247, 472036, 445153, 417690, 389723, 361316, 332525, 303396, 273968, 244275, 214346, 184207, 153879, 123382, 92732, 61943, 31028, 0], [950272, 712962, 706893, 697118, 684054, 668149, 649837, 629505, 607486, 584058, 559454, 533861, 507435, 480302, 452568, 424318, 395624, 366545, 337130, 307423, 277458, 247266, 216872, 186299, 155565, 124687, 93680, 62556, 31326, 0], [950272, 733744, 726947, 716100, 701754, 684475, 664779, 643105, 619817, 595205, 569507, 542908, 515560, 487583, 459076, 430117, 400772, 371095, 341130, 310914, 280479, 249850, 219051, 188101, 157015, 125809, 94494, 63081, 31581, 0], [950272, 753664, 746023, 733970, 718235, 699514, 678409, 655404, 630882, 605142, 578417, 550888, 522696, 493954, 464751, 435160, 405238, 375034, 344585, 313924, 283079, 252072, 220922, 189646, 158258, 126769, 95190, 63531, 31798, 0], [950272, 772729, 764100, 750696, 733465, 713252, 690731, 666424, 640723, 613924, 586249, 557869, 528914, 499486, 469666, 439516, 409087, 378421, 347551, 316504, 285305, 253971, 222520, 190965, 159317, 127587, 95783, 63913, 31983, 0], [950272, 790931, 781138, 766227, 747409, 725672, 701755, 676197, 649387, 621607, 593067, 563920, 534285, 504250, 473886, 443248, 412378, 381313, 350079, 318701, 287197, 255585, 223876, 192082, 160214, 128279, 96284, 64236, 32139, 0], [950272, 808165, 797008, 780442, 759974, 736719, 711457, 684725, 656894, 628228, 598914, 569090, 538859, 508297, 477463, 446404, 415157, 383750, 352208, 320548, 288787, 256939, 225013, 193019, 160965, 128858, 96704, 64506, 32270, 0], [950272, 824465, 811708, 793347, 771192, 746453, 719918, 692102, 663347, 633890, 603894, 573478, 542730, 511712, 480476, 449059, 417491, 385795, 353991, 322094, 290117, 258070, 225962, 193801, 161592, 129341, 97053, 64731, 32379, 0], [950272, 839749, 825139, 804878, 781043, 754891, 727181, 698386, 668813, 638663, 608077, 577153, 545964, 514561, 482984, 451265, 419428, 387491, 355468, 323374, 291217, 259005, 226747, 194446, 162109, 129740, 97341, 64917, 32469, 0], [950272, 853965, 837245, 815024, 789564, 762098, 733328, 703670, 673384, 642639, 611551, 580197, 548637, 516911, 485051, 453081, 421020, 388883, 356681, 324423, 292118, 259771, 227389, 194975, 162532, 130066, 97577, 65068, 32542, 0], [950272, 866952, 847912, 823744, 796764, 768120, 738423, 708023, 677133, 645889, 614382, 582673, 550807, 518816, 486724, 454550, 422307, 390007, 357659, 325270, 292845, 260389, 227906, 195400, 162873, 130328, 97766, 65190, 32601, 0], [950272, 878665, 857158, 831119, 802760, 773082, 742591, 711566, 680173, 648517, 616666, 584667, 552552, 520346, 488067, 455728, 423339, 390908, 358442, 325947, 293426, 260882, 228320, 195740, 163145, 130537, 97918, 65287, 32648, 0], [950272, 888942, 864939, 837183, 807622, 777070, 745921, 714385, 682584, 650596, 618470, 586239, 553927, 521550, 489123, 456653, 424148, 391615, 359057, 326478, 293881, 261269, 228644, 196006, 163358, 130701, 98036, 65364, 32684, 0], [950272, 897759, 871349, 842074, 811496, 780225, 748542, 716595, 684471, 652220, 619876, 587463, 554996, 522487, 489943, 457371, 424777, 392163, 359533, 326890, 294235, 261569, 228895, 196212, 163523, 130828, 98128, 65423, 32713, 0], [950272, 905121, 876500, 845934, 814523, 782674, 750568, 718300, 685922, 653467, 620956, 588403, 555816, 523204, 490571, 457921, 425258, 392583, 359898, 327205, 294505, 261798, 229086, 196370, 163650, 130925, 98198, 65468, 32735, 0], [950272, 911110, 880552, 848924, 816849, 784547, 752113, 719597, 687025, 654414, 621775, 589114, 556437, 523747, 491046, 458337, 425621, 392900, 360173, 327443, 294709, 261971, 229231, 196489, 163745, 130999, 98251, 65502, 32751, 0], [950272, 915867, 883679, 851203, 818611, 785960, 753276, 720571, 687852, 655124, 622388, 589647, 556901, 524153, 491402, 458648, 425893, 393137, 360379, 327621, 294861, 262101, 229340, 196578, 163816, 131053, 98290, 65527, 32763, 0]]
set_option maxRecDepth 200000 in
noncomputable def certHi30 : List (List ℤ) := certLo30.map (fun l => l.map (· + 1))
set_option maxRecDepth 200000 in
noncomputable def certE30 : List ℤ := [918836, 860918, 808193, 759201, 714893, 674516, 638582, 606758, 579818, 555272, 534708, 506939, 477627, 449203, 420713, 392530, 365786, 340235, 315113, 291156, 268204, 245681, 224187, 203614, 183893, 164967, 146520, 129225, 112684, 97123, 82340, 68852, 56393, 45411, 35889, 27887, 21339, 12305]
set_option maxRecDepth 200000 in
abbrev V30 (i : ℕ) : Prop := BndOK 30 (gridP30.getD i 0) 10 16 (certLo30.getD i []) (certHi30.getD i []) ∧
  CheckL2 30 (certLo30.getD i []) (UbZAt 30 16 gridP30 certHi30 i) (certE30.getD i 0)
set_option maxRecDepth 200000 in
theorem g30_0 : ∀ r, r < 8 → V30 (0 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v30_0 : V30 0 := g30_0 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_1 : V30 1 := g30_0 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_2 : V30 2 := g30_0 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_3 : V30 3 := g30_0 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_4 : V30 4 := g30_0 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_5 : V30 5 := g30_0 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_6 : V30 6 := g30_0 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_7 : V30 7 := g30_0 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g30_1 : ∀ r, r < 8 → V30 (8 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v30_8 : V30 8 := g30_1 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_9 : V30 9 := g30_1 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_10 : V30 10 := g30_1 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_11 : V30 11 := g30_1 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_12 : V30 12 := g30_1 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_13 : V30 13 := g30_1 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_14 : V30 14 := g30_1 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_15 : V30 15 := g30_1 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g30_2 : ∀ r, r < 8 → V30 (16 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v30_16 : V30 16 := g30_2 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_17 : V30 17 := g30_2 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_18 : V30 18 := g30_2 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_19 : V30 19 := g30_2 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_20 : V30 20 := g30_2 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_21 : V30 21 := g30_2 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_22 : V30 22 := g30_2 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_23 : V30 23 := g30_2 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g30_3 : ∀ r, r < 8 → V30 (24 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v30_24 : V30 24 := g30_3 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_25 : V30 25 := g30_3 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_26 : V30 26 := g30_3 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_27 : V30 27 := g30_3 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_28 : V30 28 := g30_3 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_29 : V30 29 := g30_3 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_30 : V30 30 := g30_3 6 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_31 : V30 31 := g30_3 7 (by norm_num)
set_option maxRecDepth 200000 in
theorem g30_4 : ∀ r, r < 6 → V30 (32 + r) := by decide +kernel
set_option maxRecDepth 200000 in
theorem v30_32 : V30 32 := g30_4 0 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_33 : V30 33 := g30_4 1 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_34 : V30 34 := g30_4 2 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_35 : V30 35 := g30_4 3 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_36 : V30 36 := g30_4 4 (by norm_num)
set_option maxRecDepth 200000 in
theorem v30_37 : V30 37 := g30_4 5 (by norm_num)
set_option maxRecDepth 200000 in
theorem len30 : gridP30.length = 38 := rfl
set_option maxRecDepth 200000 in
theorem vall30 : ∀ i : Fin gridP30.length, V30 i.1
  | ⟨0, _⟩ => v30_0
  | ⟨1, _⟩ => v30_1
  | ⟨2, _⟩ => v30_2
  | ⟨3, _⟩ => v30_3
  | ⟨4, _⟩ => v30_4
  | ⟨5, _⟩ => v30_5
  | ⟨6, _⟩ => v30_6
  | ⟨7, _⟩ => v30_7
  | ⟨8, _⟩ => v30_8
  | ⟨9, _⟩ => v30_9
  | ⟨10, _⟩ => v30_10
  | ⟨11, _⟩ => v30_11
  | ⟨12, _⟩ => v30_12
  | ⟨13, _⟩ => v30_13
  | ⟨14, _⟩ => v30_14
  | ⟨15, _⟩ => v30_15
  | ⟨16, _⟩ => v30_16
  | ⟨17, _⟩ => v30_17
  | ⟨18, _⟩ => v30_18
  | ⟨19, _⟩ => v30_19
  | ⟨20, _⟩ => v30_20
  | ⟨21, _⟩ => v30_21
  | ⟨22, _⟩ => v30_22
  | ⟨23, _⟩ => v30_23
  | ⟨24, _⟩ => v30_24
  | ⟨25, _⟩ => v30_25
  | ⟨26, _⟩ => v30_26
  | ⟨27, _⟩ => v30_27
  | ⟨28, _⟩ => v30_28
  | ⟨29, _⟩ => v30_29
  | ⟨30, _⟩ => v30_30
  | ⟨31, _⟩ => v30_31
  | ⟨32, _⟩ => v30_32
  | ⟨33, _⟩ => v30_33
  | ⟨34, _⟩ => v30_34
  | ⟨35, _⟩ => v30_35
  | ⟨36, _⟩ => v30_36
  | ⟨37, _⟩ => v30_37
  | ⟨n + 38, h⟩ => absurd h (by rw [len30]; omega)
set_option maxRecDepth 200000 in
theorem lemmaP30 : LemmaP 30 :=
  lemmaP_of_certL2 30 10 16 (by norm_num) (by norm_num) gridP30 certLo30 certHi30 certE30
    (by rw [len30]; norm_num) (by decide +kernel) (by decide +kernel) (fun i => (vall30 i).1) (fun i => (vall30 i).2)
set_option maxRecDepth 200000 in
theorem lemmaP_range (N : ℕ) (h0 : 2 ≤ N) (h1 : N ≤ 30) : LemmaP N := by
  interval_cases N
  · exact lemmaP2
  · exact lemmaP3
  · exact lemmaP4
  · exact lemmaP5
  · exact lemmaP6
  · exact lemmaP7
  · exact lemmaP8
  · exact lemmaP9
  · exact lemmaP10
  · exact lemmaP11
  · exact lemmaP12
  · exact lemmaP13
  · exact lemmaP14
  · exact lemmaP15
  · exact lemmaP16
  · exact lemmaP17
  · exact lemmaP18
  · exact lemmaP19
  · exact lemmaP20
  · exact lemmaP21
  · exact lemmaP22
  · exact lemmaP23
  · exact lemmaP24
  · exact lemmaP25
  · exact lemmaP26
  · exact lemmaP27
  · exact lemmaP28
  · exact lemmaP29
  · exact lemmaP30
/- **mo-234062 for every N with 2 ≤ N ≤ 30** (kernel-checked Levinson certificates of LemmaP N). -/
set_option maxRecDepth 200000 in
theorem main_range (N : ℕ) (h0 : 2 ≤ N) (h1 : N ≤ 30) (a : Fin N → ℂ)
    (hyp : ∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) :
    ∀ k : ℕ, 1 ≤ k → k < N → elementary a k = 0 :=
  main_of_P (by omega) (lemmaP_range N h0 h1) a hyp
end WDB234P

theorem OMA.solution : OMA.R_mo_234062_R2.H1 := by
  intro N hN a hyp k hk1 hkN
  exact WDB234P.main_range N (by omega) hN a hyp k hk1 hkN
