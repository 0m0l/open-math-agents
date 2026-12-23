import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1
import Mathlib

-- Credit: @chunter18

/-!
# Minor arcs: the short-interval Fourier energy of λ is small away from rationals of small height

Write `E = ∑_{x<N} |∑_{r<2m} λ(b+x+r+1) e(αr)|²` with `H = 2m`, where `α` is at distance more than
`Q/(qm)` from every `a/q` with `q ≤ Q`. The proof is elementary and uses only finite sums.

* Turán–Kubilius over a finite set `PS` of primes `p ≥ P_min` with `L = ∑_{p∈PS} 1/p ≥ 64/e`:
  `λ = u + v` with `u = λ(1 - ω/L)`, `v = λω/L`. Then `∑_{n≤X} (1 - ω(n)/L)² ≤ (X + 2|PS|)/L`
  (exact floor counts), which gives `E_u ≤ H² (X + 2|PS|)/L`.
* `v(n) = -(1/L) ∑_{p∣n} λ(n/p)`. Cauchy–Schwarz with weights `1/p` gives
  `E_v ≤ (1/L) ∑_p p ∑_y |z_p(y)|²`, where `z_p(y)` collects the multiples of `p` in the window.
* For each `p`, write `y = pt + c` with `c < p`. The multiples of `p` in `(y, y+H]` are `p k` for
  `k ∈ [t+1, t+⌊(c+H)/p⌋]`. So `∑_y |z_p(y)|²` is a sum of plain `k`-window energies of `λ`
  twisted by `pα`.
* Parseval on `ℤ/Tℤ` in the variable `k`, with the same transform `Bh` of `λ` for every `p`, gives
  `∑_p p ∑_y |z_p(y)|² ≤ sup_u (∑_p p ∑_c |D_{h_c}(pα - u)|²) · (K + H + P + 1)`, where `D_h` is the
  geometric sum and `K ≈ X/P_min`.
* Kernel bound: `p ∑_c |D_{h_c}(γ)|² ≤ min(4H², p²/(4‖γ‖²))`. Dirichlet approximation in lowest
  terms gives `a/q` with `Q < q ≤ m/Q` (here the minor-arc hypothesis is used). The points `pα`,
  `p ≤ P < q`, are then well spaced: at most `2qδ + 3` lie within `δ` of any `u`. A dyadic-shell
  sum then bounds the kernel by `80 H²`, uniformly in `u`.
* Assembly: `E ≤ 2E_u + 2E_v ≤ (e/2 + e/2) m² N` once `L ≥ 64/e`, `P_min ≥ 10240/e`, `Q ≥ P`,
  `m ≥ Q`, and `N` is large.

This follows the strategy of Matomäki, Radziwiłł and Tao (arXiv:1503.05121, §3). The dilation step
of the integral version is replaced by regrouping the windows into residue classes mod `p`, so that
only finite Parseval identities are needed.
-/

namespace OMA.ChowlaMinorArc

open Finset Complex





noncomputable def ee (t : ℝ) : ℂ := Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

lemma ee_add (s t : ℝ) : ee (s + t) = ee s * ee t := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma norm_ee (t : ℝ) : ‖ee t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma ee_int (n : ℤ) : ee n = 1 := by
  unfold ee; rw [Complex.exp_eq_one_iff]; exact ⟨n, by push_cast; ring⟩

lemma ee_zero : ee 0 = 1 := by simpa using ee_int 0

lemma ee_eq_one_iff (t : ℝ) : ee t = 1 ↔ ∃ n : ℤ, t = n := by
  constructor
  · intro h
    unfold ee at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    refine ⟨n, ?_⟩
    have h2 : ((2 * Real.pi * t : ℝ) : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have := hn
      push_cast at this ⊢
      have h3 : (2 * Real.pi * t : ℂ) * I = (n * (2 * Real.pi) : ℂ) * I := by rw [this]; ring
      exact mul_right_cancel₀ hI h3
    have h4 := Complex.ofReal_injective h2
    have hpi : (0:ℝ) < 2 * Real.pi := by positivity
    nlinarith [h4]
  · rintro ⟨n, rfl⟩; exact ee_int n

lemma ee_pow (t : ℝ) (k : ℕ) : ee t ^ k = ee (k * t) := by
  induction k with
  | zero => simp [ee_zero]
  | succ k ih => rw [pow_succ, ih, ← ee_add]; congr 1; push_cast; ring

lemma conj_ee (t : ℝ) : (starRingEnd ℂ) (ee t) = ee (-t) := by
  unfold ee; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

lemma ee_mul_conj (s t : ℝ) : ee s * (starRingEnd ℂ) (ee t) = ee (s - t) := by
  rw [conj_ee, ← ee_add]; ring_nf

/-- orthogonality -/
lemma sum_ee_range (T : ℕ) (hT : 0 < T) (d : ℤ) :
    ∑ ξ ∈ range T, ee (d * ξ / T) = if (T : ℤ) ∣ d then (T : ℂ) else 0 := by
  have hTr : (T : ℝ) ≠ 0 := by positivity
  have hpow : ∀ ξ : ℕ, ee (d * ξ / T) = ee (d / T) ^ ξ := by
    intro ξ; rw [ee_pow]; congr 1; field_simp
  simp_rw [hpow]
  split_ifs with h
  · obtain ⟨c, hc⟩ := h
    have : ee (d / T) = 1 := by
      rw [show (d : ℝ) / T = (c : ℤ) by rw [hc]; push_cast; field_simp]; exact ee_int c
    simp [this]
  · have hne : ee (d / T) ≠ 1 := by
      intro h1
      obtain ⟨n, hn⟩ := (ee_eq_one_iff _).mp h1
      apply h
      refine ⟨n, ?_⟩
      have : (d : ℝ) = T * n := by field_simp at hn; linarith
      exact_mod_cast this
    rw [geom_sum_eq hne, ee_pow]
    have : ee (T * (d / T)) = 1 := by
      rw [show (T : ℝ) * (d / T) = (d : ℤ) by field_simp]; exact ee_int d
    rw [this]; simp

lemma normsq_eq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.mul_conj, Complex.sq_norm]

/-- Parseval on an integer interval of length `T`. -/
lemma parseval (T : ℕ) (hT : 0 < T) (s : ℤ) (f : ℤ → ℂ) :
    ∑ ξ ∈ range T, ‖∑ u ∈ Ico s (s + T), f u * ee (u * ξ / T)‖ ^ 2 =
      T * ∑ u ∈ Ico s (s + T), ‖f u‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp_rw [normsq_eq, map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  have key : ∀ u ∈ Ico s (s + T), ∀ u' ∈ Ico s (s + T),
      ∑ ξ ∈ range T, f u * ee (u * ξ / T) * ((starRingEnd ℂ) (f u') *
        (starRingEnd ℂ) (ee (u' * ξ / T))) =
      if u = u' then (T : ℂ) * (f u * (starRingEnd ℂ) (f u)) else 0 := by
    intro u hu u' hu'
    have : ∀ ξ ∈ range T, f u * ee (u * ξ / T) * ((starRingEnd ℂ) (f u') *
        (starRingEnd ℂ) (ee (u' * ξ / T))) =
        f u * (starRingEnd ℂ) (f u') * ee (((u - u' : ℤ) : ℝ) * ξ / T) := by
      intro ξ _
      rw [show ((u - u' : ℤ) : ℝ) * ξ / T = u * ξ / T - u' * ξ / T by push_cast; ring,
        ← ee_mul_conj]; ring
    rw [sum_congr rfl this, ← mul_sum, sum_ee_range T hT]
    rw [mem_Ico] at hu hu'
    by_cases h : u = u'
    · subst h; simp; ring
    · rw [if_neg h, if_neg]; · simp
      rintro ⟨c, hc⟩
      apply h
      have h1 : u - u' < T := by omega
      have h2 : -(T : ℤ) < u - u' := by omega
      have hc0 : c = 0 := by
        rcases lt_trichotomy c 0 with hc' | hc' | hc'
        · have : (T : ℤ) * c ≤ -T := by nlinarith
          omega
        · exact hc'
        · have : (T : ℤ) ≤ T * c := by nlinarith
          omega
      subst hc0; omega
  rw [sum_congr rfl fun u hu => (sum_comm.trans (sum_congr rfl fun u' hu' => key u hu u' hu'))]
  simp only [sum_ite_eq, mem_Ico]
  apply sum_congr rfl
  intro u hu
  rw [if_pos (mem_Ico.mp hu)]

/-- distance to the nearest integer -/
noncomputable def dn (x : ℝ) : ℝ := |x - round x|

lemma dn_nonneg (x : ℝ) : 0 ≤ dn x := abs_nonneg _

lemma dn_le_half (x : ℝ) : dn x ≤ 1 / 2 := abs_sub_round x

lemma dn_le (x : ℝ) (z : ℤ) : dn x ≤ |x - z| := round_le x z

lemma abs_sin_pi_ge (δ : ℝ) (hδ : |δ| ≤ 1 / 2) : 2 * |δ| ≤ |Real.sin (Real.pi * δ)| := by
  have hpi := Real.pi_pos
  rcases le_or_gt 0 δ with h | h
  · rw [abs_of_nonneg h] at hδ ⊢
    have := Real.mul_le_sin (x := Real.pi * δ) (by positivity) (by nlinarith)
    have e : 2 / Real.pi * (Real.pi * δ) = 2 * δ := by field_simp
    rw [e] at this
    exact this.trans (le_abs_self _)
  · rw [abs_of_neg h] at hδ ⊢
    have := Real.mul_le_sin (x := Real.pi * (-δ)) (by nlinarith) (by nlinarith)
    have e : 2 / Real.pi * (Real.pi * (-δ)) = 2 * (-δ) := by field_simp
    rw [e, show Real.pi * -δ = -(Real.pi * δ) by ring, Real.sin_neg] at this
    rw [abs_of_neg (by nlinarith)]
    linarith

lemma norm_ee_sub_one (γ : ℝ) : 4 * dn γ ≤ ‖ee γ - 1‖ := by
  have e1 : ee γ = Complex.exp (Complex.I * ((2 * Real.pi * γ : ℝ) : ℂ)) := by
    unfold ee; rw [mul_comm]
  rw [e1, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  set n := round γ
  have hs : Real.sin (2 * Real.pi * γ / 2) = (-1) ^ n * Real.sin (Real.pi * (γ - n)) := by
    rw [← Real.sin_add_int_mul_pi]; congr 1; ring
  have hz : |((-1 : ℝ) ^ n)| = 1 := by rw [abs_zpow]; simp
  rw [hs, abs_mul, hz, one_mul]
  have := abs_sin_pi_ge (γ - n) (abs_sub_round γ)
  unfold dn
  norm_num
  linarith

lemma geom_le (γ : ℝ) (h : ℕ) : ‖∑ s ∈ range h, ee (s * γ)‖ ≤ h := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_ee]

lemma geom_le2 (γ : ℝ) (h : ℕ) : 2 * dn γ * ‖∑ s ∈ range h, ee (s * γ)‖ ≤ 1 := by
  by_cases hω : ee γ = 1
  · obtain ⟨n, hn⟩ := (ee_eq_one_iff γ).mp hω
    have : dn γ = 0 := by unfold dn; rw [hn, round_intCast]; simp
    rw [this]; simp
  · have hsum : ∑ s ∈ range h, ee (s * γ) = (ee γ ^ h - 1) / (ee γ - 1) := by
      rw [← geom_sum_eq hω]; simp_rw [ee_pow]
    rw [hsum, norm_div]
    have h1 : ‖ee γ ^ h - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, norm_ee]; norm_num
    have h2 := norm_ee_sub_one γ
    have hpos : 0 < ‖ee γ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hω)
    rw [mul_div_assoc', div_le_one hpos]
    nlinarith [dn_nonneg γ, norm_nonneg (ee γ ^ h - 1)]




lemma card_Icc_ceil_floor_le (A B : ℝ) (h : A ≤ B) :
    ((Icc ⌈A⌉ ⌊B⌋).card : ℝ) ≤ B - A + 1 := by
  rw [Int.card_Icc]
  have h1 := Int.floor_le B
  have h2 := Int.le_ceil A
  rcases le_or_gt (⌊B⌋ + 1 - ⌈A⌉) 0 with hx | hx
  · rw [Int.toNat_of_nonpos hx]; push_cast; linarith
  · have h3 : (((⌊B⌋ + 1 - ⌈A⌉).toNat : ℕ) : ℝ) = ((⌊B⌋ + 1 - ⌈A⌉ : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hx.le]
    rw [h3]; push_cast
    linarith

/-- At most `2 q δ + 3` integers `0 ≤ p < q` have `p α` within `δ` of `u` modulo 1, when `α` is
within `1/q²` of a reduced fraction `a/q`. -/
lemma count_le (α u δ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q) (hcop : IsCoprime a (q : ℤ))
    (hβ : (q : ℝ) * |q * α - a| ≤ 1) (hδ : 0 ≤ δ) (S : Finset ℕ) (hS : S ⊆ range q) :
    ((S.filter (fun p : ℕ => dn ((p : ℝ) * α - u) ≤ δ)).card : ℝ) ≤ 2 * q * δ + 3 := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  set A : ℝ := q * u - q * δ - 1
  set B : ℝ := q * u + q * δ + 1
  let z : ℕ → ℤ := fun i => i * a - q * round (i * α - u)
  have hmaps : ∀ i ∈ S.filter (fun p : ℕ => dn ((p : ℝ) * α - u) ≤ δ), z i ∈ Icc ⌈A⌉ ⌊B⌋ := by
    intro i hi
    rw [mem_filter] at hi
    have hi' : i < q := mem_range.mp (hS hi.1)
    have hir : (i : ℝ) < q := by exact_mod_cast hi'
    have hd := hi.2
    unfold dn at hd
    have key : ((z i : ℤ) : ℝ) - q * u =
        q * (i * α - u - round (i * α - u)) - i * (q * α - a) := by
      simp only [z]; push_cast; ring
    have h1 : |(i : ℝ) * (q * α - a)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ i)]
      calc (i : ℝ) * |q * α - a| ≤ q * |q * α - a| :=
            mul_le_mul_of_nonneg_right hir.le (abs_nonneg _)
        _ ≤ 1 := hβ
    have h2 : |(q : ℝ) * (i * α - u - round (i * α - u))| ≤ q * δ := by
      rw [abs_mul, abs_of_pos hqr]; exact mul_le_mul_of_nonneg_left hd hqr.le
    have h3 := abs_le.mp h1
    have h4 := abs_le.mp h2
    rw [mem_Icc, Int.ceil_le, Int.le_floor]
    constructor <;> linarith
  have hinj : Set.InjOn z (S.filter (fun p : ℕ => dn ((p : ℝ) * α - u) ≤ δ) : Set ℕ) := by
    intro i hi j hj hij
    simp only [coe_filter, Set.mem_ofPred_eq] at hi hj
    have hi' : i < q := mem_range.mp (hS hi.1)
    have hj' : j < q := mem_range.mp (hS hj.1)
    simp only [z] at hij
    have hdvd : (q : ℤ) ∣ ((i : ℤ) - j) * a := by
      refine ⟨round (i * α - u) - round (j * α - u), ?_⟩
      linarith
    have := hcop.symm.dvd_of_dvd_mul_right hdvd
    obtain ⟨c, hc⟩ := this
    have hlt1 : (i : ℤ) - j < q := by omega
    have hlt2 : -(q : ℤ) < (i : ℤ) - j := by omega
    have hc0 : c = 0 := by
      rcases lt_trichotomy c 0 with h | h | h
      · have : (q : ℤ) * c ≤ -q := by nlinarith
        omega
      · exact h
      · have : (q : ℤ) ≤ q * c := by nlinarith
        omega
    subst hc0
    omega
  have hcard := card_le_card_of_injOn z hmaps hinj
  have hAB : A ≤ B := by simp only [A, B]; nlinarith
  calc ((S.filter (fun p : ℕ => dn ((p : ℝ) * α - u) ≤ δ)).card : ℝ) ≤ (Icc ⌈A⌉ ⌊B⌋).card := by
        exact_mod_cast hcard
    _ ≤ B - A + 1 := card_Icc_ceil_floor_le A B hAB
    _ = 2 * q * δ + 3 := by simp only [A, B]; ring



lemma shell_pt (X C δ δ₀ : ℝ) (hX0 : 0 ≤ X) (hXC : X ≤ C) (hXδ : X * δ ^ 2 ≤ C * δ₀ ^ 2)
    (hδ₀ : 0 < δ₀) (S : ℕ) (hS : δ ≤ 2 ^ S * δ₀) :
    X ≤ C * ∑ s ∈ range (S + 1), 4 * (1 / 4 : ℝ) ^ s * (if δ ≤ 2 ^ s * δ₀ then 1 else 0) := by
  have hC : 0 ≤ C := hX0.trans hXC
  have hnn : ∀ s ∈ range (S + 1), (0 : ℝ) ≤ 4 * (1 / 4 : ℝ) ^ s * (if δ ≤ 2 ^ s * δ₀ then 1 else 0) :=
    fun s _ => by positivity
  induction S with
  | zero => simp at hS; simp [hS]; linarith
  | succ S ih =>
    rw [sum_range_succ, mul_add]
    by_cases h : δ ≤ 2 ^ S * δ₀
    · have := ih h (fun s hs => hnn s (by simp at hs ⊢; omega))
      have : 0 ≤ C * (4 * (1 / 4 : ℝ) ^ (S + 1) * (if δ ≤ 2 ^ (S + 1) * δ₀ then 1 else 0)) := by
        positivity
      linarith
    · push Not at h
      rw [if_pos hS]
      have h0 : 0 ≤ C * ∑ s ∈ range (S + 1), 4 * (1 / 4 : ℝ) ^ s *
          (if δ ≤ 2 ^ s * δ₀ then 1 else 0) :=
        mul_nonneg hC (sum_nonneg fun s hs => hnn s (by simp at hs ⊢; omega))
      have hp : (0 : ℝ) < 2 ^ S * δ₀ := by positivity
      have h2 : (2 ^ S * δ₀) ^ 2 < δ ^ 2 := by nlinarith
      have h3 : X * (2 ^ S * δ₀) ^ 2 ≤ C * δ₀ ^ 2 := by nlinarith
      have h4 : X * (4 : ℝ) ^ S ≤ C := by
        have e : (2 ^ S * δ₀) ^ 2 = (4 : ℝ) ^ S * δ₀ ^ 2 := by
          rw [mul_pow, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 S]
        rw [e] at h3
        have hδ2 : 0 < δ₀ ^ 2 := by positivity
        nlinarith
      have h5 : X ≤ C * (4 * (1 / 4 : ℝ) ^ (S + 1) * 1) := by
        have e : 4 * (1 / 4 : ℝ) ^ (S + 1) * 1 = 1 / 4 ^ S := by
          rw [pow_succ]; field_simp; rw [← mul_pow]; norm_num
        rw [e, mul_one_div, le_div_iff₀ (by positivity)]
        exact h4
      linarith

lemma geom4 (n : ℕ) : ∑ s ∈ range n, (1 / 4 : ℝ) ^ s ≤ 4 / 3 := by
  rw [geom_sum_eq (by norm_num)]
  have : (0 : ℝ) ≤ (1 / 4) ^ n := by positivity
  rw [div_le_iff_of_neg (by norm_num)]
  linarith

/-- Dyadic-shell summation. -/
lemma shell_sum (S : Finset ℕ) (X δ : ℕ → ℝ) (C δ₀ A B : ℝ) (hδ₀ : 0 < δ₀)
    (hX0 : ∀ p ∈ S, 0 ≤ X p) (hXC : ∀ p ∈ S, X p ≤ C)
    (hXδ : ∀ p ∈ S, X p * δ p ^ 2 ≤ C * δ₀ ^ 2) (hδ : ∀ p ∈ S, δ p ≤ 1 / 2)
    (hcount : ∀ s : ℕ, ((S.filter (fun p => δ p ≤ 2 ^ s * δ₀)).card : ℝ) ≤ A + B * 2 ^ s)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∑ p ∈ S, X p ≤ C * (6 * A + 8 * B) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / (2 * δ₀)) (by norm_num : (1 : ℝ) < 2)
  have hn' : ∀ p ∈ S, δ p ≤ 2 ^ n * δ₀ := by
    intro p hp
    have : 1 / 2 ≤ 2 ^ n * δ₀ := by
      rw [div_lt_iff₀ (by positivity)] at hn; nlinarith
    linarith [hδ p hp]
  set w : ℕ → ℝ := fun s => 4 * (1 / 4 : ℝ) ^ s
  calc ∑ p ∈ S, X p ≤ ∑ p ∈ S, C * ∑ s ∈ range (n + 1), w s *
        (if δ p ≤ 2 ^ s * δ₀ then 1 else 0) :=
        sum_le_sum fun p hp => shell_pt _ _ _ _ (hX0 p hp) (hXC p hp) (hXδ p hp) hδ₀ n (hn' p hp)
    _ = C * ∑ s ∈ range (n + 1), w s * ((S.filter (fun p => δ p ≤ 2 ^ s * δ₀)).card : ℝ) := by
        rw [← mul_sum, sum_comm]
        congr 1
        apply sum_congr rfl; intro s _
        rw [← mul_sum, sum_boole]
    _ ≤ C * ∑ s ∈ range (n + 1), w s * (A + B * 2 ^ s) := by
        gcongr with s
        exact hcount s
    _ ≤ C * (6 * A + 8 * B) := by
        gcongr
        have e : ∑ s ∈ range (n + 1), w s * (A + B * 2 ^ s) =
            4 * A * ∑ s ∈ range (n + 1), (1 / 4 : ℝ) ^ s +
              4 * B * ∑ s ∈ range (n + 1), (1 / 2 : ℝ) ^ s := by
          simp only [w, mul_sum, ← sum_add_distrib]
          apply sum_congr rfl; intro s _
          have : (1 / 4 : ℝ) ^ s * 2 ^ s = (1 / 2) ^ s := by
            rw [← mul_pow]; norm_num
          rw [← this]; ring
        rw [e]
        have h1 := geom4 (n + 1)
        have h2 := sum_geometric_two_le (n + 1)
        nlinarith



/-- number of prime divisors of `n` in `PS`, as a real number -/
noncomputable def om (PS : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ PS, if p ∣ n then (1 : ℝ) else 0

lemma nat_div_ge (X p : ℕ) (hp : 0 < p) : (X : ℝ) / p - 1 ≤ ((X / p : ℕ) : ℝ) := by
  have h := Nat.div_add_mod X p
  have h2 := Nat.mod_lt X hp
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_sub_one hpr.ne', div_le_iff₀ hpr]
  have h3 : (X : ℝ) = p * (X / p : ℕ) + (X % p : ℕ) := by exact_mod_cast h.symm
  have h4 : ((X % p : ℕ) : ℝ) < p := by exact_mod_cast h2
  nlinarith

lemma sum_om (PS : Finset ℕ) (X : ℕ) (hP : ∀ p ∈ PS, 0 < p) :
    (X : ℝ) * (∑ p ∈ PS, (1 : ℝ) / p) - PS.card ≤ ∑ n ∈ Ioc 0 X, om PS n := by
  unfold om
  rw [sum_comm]
  simp_rw [sum_boole, Nat.Ioc_filter_dvd_card_eq_div]
  rw [mul_sum, card_eq_sum_ones, Nat.cast_sum, ← sum_sub_distrib]
  apply sum_le_sum; intro p hp
  have := nat_div_ge X p (hP p hp)
  push_cast
  rw [mul_one_div]; linarith

lemma sum_om_sq (PS : Finset ℕ) (X : ℕ) (hP : ∀ p ∈ PS, p.Prime) :
    ∑ n ∈ Ioc 0 X, om PS n ^ 2 ≤
      X * (∑ p ∈ PS, (1 : ℝ) / p) + X * (∑ p ∈ PS, (1 : ℝ) / p) ^ 2 := by
  unfold om
  simp_rw [sq, sum_mul_sum]
  have hcount : ∀ p ∈ PS, ∀ p' ∈ PS, ∑ n ∈ Ioc 0 X,
      (if p ∣ n then (1 : ℝ) else 0) * (if p' ∣ n then (1 : ℝ) else 0) ≤
      (if p = p' then (X : ℝ) / p else 0) + X * ((1 : ℝ) / p * (1 / p')) := by
    intro p hp p' hp'
    have hpp : 0 < p := (hP p hp).pos
    have hpp' : 0 < p' := (hP p' hp').pos
    simp_rw [ite_zero_mul_ite_zero, mul_one, Finset.sum_boole]
    by_cases h : p = p'
    · subst h
      simp only [and_self, if_true, Nat.Ioc_filter_dvd_card_eq_div]
      have := Nat.cast_div_le (α := ℝ) (m := X) (n := p)
      have : (0 : ℝ) ≤ X * ((1 : ℝ) / p * (1 / p)) := by positivity
      linarith
    · rw [if_neg h, zero_add]
      have hfil : (Ioc 0 X).filter (fun n => p ∣ n ∧ p' ∣ n) = (Ioc 0 X).filter (fun n => p * p' ∣ n) := by
        apply filter_congr; intro n _
        constructor
        · rintro ⟨h1, h2⟩
          exact Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes (hP p hp) (hP p' hp')).mpr h) h1 h2
        · intro h3
          exact ⟨dvd_trans (dvd_mul_right p p') h3, dvd_trans (dvd_mul_left p' p) h3⟩
      rw [hfil, Nat.Ioc_filter_dvd_card_eq_div]
      have := Nat.cast_div_le (α := ℝ) (m := X) (n := p * p')
      push_cast at this
      calc _ ≤ (X : ℝ) / (p * p') := this
        _ = _ := by field_simp
  calc _ ≤ ∑ p ∈ PS, ∑ p' ∈ PS, ((if p = p' then (X : ℝ) / p else 0) + X * ((1 : ℝ) / p * (1 / p'))) := by
        rw [sum_comm]
        apply sum_le_sum; intro p hp
        rw [sum_comm]
        apply sum_le_sum; intro p' hp'
        exact hcount p hp p' hp'
    _ = _ := by
        simp only [sum_add_distrib]
        congr 1
        · rw [mul_sum]
          apply sum_congr rfl; intro p hp
          rw [sum_ite_eq, if_pos hp, mul_one_div]
        · rw [mul_sum]
          apply sum_congr rfl; intro p _
          rw [mul_sum]

/-- Turán–Kubilius over a finite set of primes, with `L = ∑ 1/p`. -/
lemma turan_kubilius (PS : Finset ℕ) (X : ℕ) (hP : ∀ p ∈ PS, p.Prime)
    (hL : 0 < ∑ p ∈ PS, (1 : ℝ) / p) :
    ∑ n ∈ Ioc 0 X, (1 - om PS n / ∑ p ∈ PS, (1 : ℝ) / p) ^ 2 ≤
      (X + 2 * PS.card) / ∑ p ∈ PS, (1 : ℝ) / p := by
  set L := ∑ p ∈ PS, (1 : ℝ) / p
  have h1 := sum_om PS X (fun p hp => (hP p hp).pos)
  have h2 := sum_om_sq PS X hP
  have e : ∑ n ∈ Ioc 0 X, (1 - om PS n / L) ^ 2 =
      X - 2 / L * ∑ n ∈ Ioc 0 X, om PS n + 1 / L ^ 2 * ∑ n ∈ Ioc 0 X, om PS n ^ 2 := by
    rw [mul_sum, mul_sum]
    have : (X : ℝ) = ∑ n ∈ Ioc 0 X, (1 : ℝ) := by simp
    rw [this, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro n _
    field_simp; ring
  rw [e, le_div_iff₀ hL]
  have h3 : 2 / L * (X * L - PS.card) ≤ 2 / L * ∑ n ∈ Ioc 0 X, om PS n :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : 1 / L ^ 2 * ∑ n ∈ Ioc 0 X, om PS n ^ 2 ≤ 1 / L ^ 2 * (X * L + X * L ^ 2) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have e3 : 2 / L * (X * L - PS.card) = 2 * X - 2 * PS.card / L := by field_simp
  have e4 : 1 / L ^ 2 * (X * L + X * L ^ 2) = X / L + X := by field_simp
  rw [e3] at h3; rw [e4] at h4
  have e5 : (X - 2 / L * ∑ n ∈ Ioc 0 X, om PS n + 1 / L ^ 2 * ∑ n ∈ Ioc 0 X, om PS n ^ 2) * L
      ≤ (X - (2 * X - 2 * PS.card / L) + (X / L + X)) * L :=
    mul_le_mul_of_nonneg_right (by linarith) hL.le
  calc _ ≤ (X - (2 * X - 2 * PS.card / L) + (X / L + X)) * L := e5
    _ = _ := by field_simp; ring


-- PART E
/-- Parseval for short window sums: the window sums of `B` with twist `γ` have energy at most
the `ℓ²`-mass of `B` against the twisted Dirichlet kernel. -/
lemma window_parseval (B : ℤ → ℂ) (K' : ℕ) (hB : ∀ k : ℤ, k ∉ Ico (1 : ℤ) K' → B k = 0)
    (h T Kt : ℕ) (hT0 : 0 < T) (hT : K' + h ≤ T) (hKt : Kt + h ≤ T) (γ : ℝ) :
    ∑ t ∈ range Kt, ‖∑ s ∈ range h, B (t + 1 + s) * ee (s * γ)‖ ^ 2 ≤
      (1 / T) * ∑ ξ ∈ range T, ‖∑ k ∈ Ico (1 : ℤ) K', B k * ee (k * ξ / T)‖ ^ 2 *
        ‖∑ s ∈ range h, ee (s * (γ - ξ / T))‖ ^ 2 := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT0
  set f : ℤ → ℂ := fun t => ∑ s ∈ range h, B (t + 1 + s) * ee (s * γ) with hf
  -- step 1: extend to an integer interval of length T
  have step1 : ∑ t ∈ range Kt, ‖∑ s ∈ range h, B (t + 1 + s) * ee (s * γ)‖ ^ 2 ≤
      ∑ t ∈ Ico (-(h : ℤ)) (-(h : ℤ) + T), ‖f t‖ ^ 2 := by
    have e : ∑ t ∈ range Kt, ‖∑ s ∈ range h, B (t + 1 + s) * ee (s * γ)‖ ^ 2 =
        ∑ t ∈ (range Kt).image (fun n : ℕ => (n : ℤ)), ‖f t‖ ^ 2 := by
      rw [sum_image (fun x _ y _ hxy => by exact_mod_cast hxy)]
    rw [e]
    apply sum_le_sum_of_subset_of_nonneg
    · intro t ht
      simp only [mem_image, mem_range] at ht
      obtain ⟨n, hn, rfl⟩ := ht
      simp only [mem_Ico]; omega
    · intros; positivity
  -- step 2: the transform of `f`
  have step2 : ∀ ξ : ℕ, ∑ t ∈ Ico (-(h : ℤ)) (-(h : ℤ) + T), f t * ee (t * ξ / T) =
      (∑ k ∈ Ico (1 : ℤ) K', B k * ee (k * ξ / T)) * ee (-(ξ / T)) *
        ∑ s ∈ range h, ee (s * (γ - ξ / T)) := by
    intro ξ
    simp only [hf]
    conv_lhs => simp only [sum_mul]
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro s hs
    have hs' : s < h := mem_range.mp hs
    have inner : ∑ t ∈ Ico (-(h : ℤ)) (-(h : ℤ) + T), B (t + 1 + s) * ee (s * γ) * ee (t * ξ / T) =
        ee (s * γ) * ee (-((1 + s) * ξ / T)) * ∑ k ∈ Ico (1 : ℤ) K', B k * ee (k * ξ / T) := by
      have e1 := sum_Ico_add' (fun k : ℤ => B k * ee (s * γ) * ee ((k - (1 + s)) * ξ / T))
        (-(h : ℤ)) (-(h : ℤ) + T) (1 + s)
      have e2 : ∀ t : ℤ, B (t + 1 + s) * ee (s * γ) * ee (t * ξ / T) =
          B (t + (1 + s)) * ee (s * γ) * ee ((((t + (1 + s) : ℤ) : ℝ) - (1 + s)) * ξ / T) := by
        intro t; rw [add_assoc]; congr 2; push_cast; ring
      simp_rw [e2]
      rw [e1]
      rw [← sum_subset (s₁ := Ico (1 : ℤ) K')]
      · rw [mul_sum]
        apply sum_congr rfl; intro k _
        rw [show (((k : ℤ) : ℝ) - (1 + s)) * ξ / T = -((1 + s) * ξ / T) + k * ξ / T by ring,
          ee_add]
        ring
      · intro k hk
        simp only [mem_Ico] at hk ⊢
        omega
      · intro k _ hk
        rw [hB k hk]; simp
    rw [inner]
    have hh : ee (-(ξ / T)) * ee (s * (γ - ξ / T)) = ee (s * γ) * ee (-((1 + s) * ξ / T)) := by
      rw [← ee_add, ← ee_add]; congr 1; ring
    rw [mul_assoc (∑ k ∈ Ico (1 : ℤ) K', B k * ee (k * ξ / T)), hh]; ring
  calc _ ≤ ∑ t ∈ Ico (-(h : ℤ)) (-(h : ℤ) + T), ‖f t‖ ^ 2 := step1
    _ = (1 / T) * ∑ ξ ∈ range T, ‖∑ t ∈ Ico (-(h : ℤ)) (-(h : ℤ) + T), f t * ee (t * ξ / T)‖ ^ 2 := by
        rw [parseval T hT0]; field_simp
    _ = _ := by
        congr 1; apply sum_congr rfl; intro ξ _
        rw [step2, norm_mul, norm_mul, norm_ee, mul_one, mul_pow]

-- PART E2
lemma regroup (p K : ℕ) (f : ℕ → ℝ) :
    ∑ y ∈ range (p * K), f y = ∑ c ∈ range p, ∑ t ∈ range K, f (p * t + c) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [mul_add, mul_one, sum_range_add, ih, ← sum_add_distrib]
    apply sum_congr rfl; intro c _; rw [sum_range_succ]

/-- the `p`-part of a window: `∑_{r<H, p ∣ y+r+1} λ((y+r+1)/p) e(α r)` -/
noncomputable def zp (α : ℝ) (H p y : ℕ) : ℂ :=
  ∑ r ∈ range H, (if p ∣ y + r + 1 then
    ((ArithmeticFunction.liouville ((y + r + 1) / p) : ℤ) : ℂ) else 0) * ee (α * r)

lemma filter_eq_image (p t c H : ℕ) (hp : 0 < p) (hc : c < p) :
    (range H).filter (fun r => p ∣ p * t + c + r + 1) =
      (range ((c + H) / p)).image (fun s => p * s + (p - 1 - c)) := by
  ext r
  simp only [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨hr, hd⟩
    have hd' : p ∣ c + r + 1 := by
      have : p * t + c + r + 1 = p * t + (c + r + 1) := by ring
      rw [this] at hd
      exact (Nat.dvd_add_right (dvd_mul_right p t)).mp hd
    obtain ⟨j, hj⟩ := hd'
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h; simp at hj
      · exact h
    refine ⟨j - 1, ?_, ?_⟩
    · rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hp, Nat.sub_add_cancel hj1, mul_comm]
      omega
    · have : p * (j - 1) = p * j - p := Nat.mul_sub_one p j
      have : p ≤ p * j := Nat.le_mul_of_pos_right p hj1
      omega
  · rintro ⟨s, hs, rfl⟩
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hp] at hs
    have e : (s + 1) * p = p * s + p := by ring
    refine ⟨by omega, ⟨t + s + 1, ?_⟩⟩
    have e2 : p * (t + s + 1) = p * t + p * s + p := by ring
    omega

lemma zp_eq (α : ℝ) (H p t c : ℕ) (hp : 0 < p) (hc : c < p) :
    zp α H p (p * t + c) = ee (α * (p - 1 - c : ℕ)) *
      ∑ s ∈ range ((c + H) / p),
        ((ArithmeticFunction.liouville (t + 1 + s) : ℤ) : ℂ) * ee (s * (p * α)) := by
  unfold zp
  simp_rw [ite_mul, zero_mul]
  rw [← sum_filter, filter_eq_image p t c H hp hc, sum_image]
  · rw [mul_sum]
    apply sum_congr rfl; intro s _
    have e : p * t + c + (p * s + (p - 1 - c)) + 1 = p * (t + 1 + s) := by
      have e2 : p * (t + 1 + s) = p * t + p + p * s := by ring
      omega
    rw [e, Nat.mul_div_cancel_left _ hp]
    rw [mul_left_comm, ← ee_add]
    congr 2
    push_cast; ring
  · intro x _ y _ hxy
    simp only at hxy
    exact Nat.eq_of_mul_eq_mul_left hp (by omega)

-- PART E3
lemma norm_liouville_le (n : ℕ) : ‖((ArithmeticFunction.liouville n : ℤ) : ℂ)‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [ArithmeticFunction.liouville_apply hn]; simp

/-- one prime: the windows meeting multiples of `p`, regrouped by residue class -/
lemma zp_energy (α : ℝ) (H p K N b : ℕ) (hp : 0 < p) (hK : b + N ≤ p * K) :
    ∑ x ∈ range N, ‖zp α H p (b + x)‖ ^ 2 ≤
      ∑ c ∈ range p, ∑ t ∈ range K, ‖∑ s ∈ range ((c + H) / p),
        ((ArithmeticFunction.liouville (t + 1 + s) : ℤ) : ℂ) * ee (s * (p * α))‖ ^ 2 := by
  calc ∑ x ∈ range N, ‖zp α H p (b + x)‖ ^ 2
      = ∑ y ∈ (range N).image (fun x => b + x), ‖zp α H p y‖ ^ 2 := by
        rw [sum_image (fun x _ y _ h => by omega)]
    _ ≤ ∑ y ∈ range (p * K), ‖zp α H p y‖ ^ 2 := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro y hy; simp only [mem_image, mem_range] at hy ⊢; omega
        · intros; positivity
    _ = _ := by
        rw [regroup]
        apply sum_congr rfl; intro c hc
        apply sum_congr rfl; intro t _
        rw [zp_eq α H p t c hp (mem_range.mp hc), norm_mul, norm_ee, one_mul]

/-- all primes together, by Parseval in the variable `k` -/
lemma V_bound (PS : Finset ℕ) (P : ℕ) (hPS : ∀ p ∈ PS, 0 < p ∧ p ≤ P) (α : ℝ) (H K N b : ℕ)
    (hK : ∀ p ∈ PS, b + N ≤ p * K) (S : ℝ) (hS0 : 0 ≤ S)
    (hS : ∀ u : ℝ, ∑ p ∈ PS, (p : ℝ) * ∑ c ∈ range p,
      ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - u))‖ ^ 2 ≤ S) :
    ∑ p ∈ PS, (p : ℝ) * ∑ x ∈ range N, ‖zp α H p (b + x)‖ ^ 2 ≤ S * (K + H + P + 1) := by
  set K' : ℕ := K + H + P + 1 with hK'
  set T : ℕ := K' + H + K + P + 1 with hT
  have hT0 : 0 < T := by omega
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT0
  set B : ℤ → ℂ := fun k => if 1 ≤ k ∧ k < K' then
    ((ArithmeticFunction.liouville k.toNat : ℤ) : ℂ) else 0 with hB
  have hBsupp : ∀ k : ℤ, k ∉ Ico (1 : ℤ) K' → B k = 0 := by
    intro k hk; simp only [mem_Ico] at hk; simp only [hB]; rw [if_neg hk]
  set Bh : ℕ → ℂ := fun ξ => ∑ k ∈ Ico (1 : ℤ) K', B k * ee (k * ξ / T) with hBh
  -- each residue class
  have hpc : ∀ p ∈ PS, ∀ c ∈ range p,
      ∑ t ∈ range K, ‖∑ s ∈ range ((c + H) / p),
        ((ArithmeticFunction.liouville (t + 1 + s) : ℤ) : ℂ) * ee (s * (p * α))‖ ^ 2 ≤
      (1 / T) * ∑ ξ ∈ range T, ‖Bh ξ‖ ^ 2 *
        ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - ξ / T))‖ ^ 2 := by
    intro p hp c hc
    have hpP := hPS p hp
    have hc' := mem_range.mp hc
    have hh : (c + H) / p ≤ c + H := Nat.div_le_self _ _
    have e : ∀ t ∈ range K, ∑ s ∈ range ((c + H) / p),
        ((ArithmeticFunction.liouville (t + 1 + s) : ℤ) : ℂ) * ee (s * (p * α)) =
        ∑ s ∈ range ((c + H) / p), B ((t : ℤ) + 1 + s) * ee (s * (p * α)) := by
      intro t ht
      apply sum_congr rfl; intro s hs
      have ht' := mem_range.mp ht
      have hs' := mem_range.mp hs
      simp only [hB]
      rw [if_pos (by constructor <;> omega)]
      congr 3
    rw [sum_congr rfl fun t ht => by rw [e t ht]]
    exact window_parseval B K' hBsupp _ T K hT0 (by omega) (by omega) (p * α)
  -- Parseval for B
  have hB2 : ∑ ξ ∈ range T, ‖Bh ξ‖ ^ 2 ≤ T * K' := by
    have e : ∀ ξ ∈ range T, Bh ξ = ∑ k ∈ Ico (1 : ℤ) (1 + T), B k * ee (k * ξ / T) := by
      intro ξ _
      simp only [hBh]
      apply sum_subset
      · intro k hk; simp only [mem_Ico] at hk ⊢; omega
      · intro k _ hk; rw [hBsupp k hk, zero_mul]
    rw [sum_congr rfl fun ξ hξ => by rw [e ξ hξ], parseval T hT0]
    apply mul_le_mul_of_nonneg_left _ hTr.le
    calc ∑ k ∈ Ico (1 : ℤ) (1 + T), ‖B k‖ ^ 2 ≤ ∑ k ∈ Ico (1 : ℤ) (1 + T),
          (if k ∈ Ico (1 : ℤ) K' then (1 : ℝ) else 0) := by
          apply sum_le_sum; intro k _
          by_cases hk : k ∈ Ico (1 : ℤ) K'
          · rw [if_pos hk]
            simp only [hB]
            split_ifs
            · have := norm_liouville_le k.toNat
              nlinarith [norm_nonneg ((ArithmeticFunction.liouville k.toNat : ℤ) : ℂ)]
            · simp
          · rw [if_neg hk, hBsupp k hk]; simp
      _ = K' - 1 := by
          rw [sum_boole]
          have : (Ico (1 : ℤ) (1 + T)).filter (fun k => k ∈ Ico (1 : ℤ) K') = Ico (1 : ℤ) K' := by
            ext k; simp only [mem_filter, mem_Ico]; omega
          rw [this, Int.card_Ico]
          have : ((K' : ℤ) - 1).toNat = K' - 1 := by omega
          rw [this]; push_cast [show 1 ≤ K' by omega]; ring
      _ ≤ K' := by linarith
  calc ∑ p ∈ PS, (p : ℝ) * ∑ x ∈ range N, ‖zp α H p (b + x)‖ ^ 2
      ≤ ∑ p ∈ PS, (p : ℝ) * ∑ c ∈ range p, (1 / T) * ∑ ξ ∈ range T, ‖Bh ξ‖ ^ 2 *
          ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - ξ / T))‖ ^ 2 := by
        apply sum_le_sum; intro p hp
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (zp_energy α H p K N b (hPS p hp).1 (hK p hp)).trans ?_
        exact sum_le_sum fun c hc => hpc p hp c hc
    _ = (1 / T) * ∑ ξ ∈ range T, ‖Bh ξ‖ ^ 2 * ∑ p ∈ PS, (p : ℝ) * ∑ c ∈ range p,
          ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - ξ / T))‖ ^ 2 := by
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl; intro p _
        rw [sum_comm]
        apply sum_congr rfl; intro c _
        apply sum_congr rfl; intro ξ _
        ring
    _ ≤ (1 / T) * ∑ ξ ∈ range T, ‖Bh ξ‖ ^ 2 * S := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum; intro ξ _
        exact mul_le_mul_of_nonneg_left (hS _) (by positivity)
    _ ≤ (1 / T) * ((T * K') * S) := by
        rw [← sum_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hB2 hS0
    _ = S * (K + H + P + 1) := by
        rw [hK']; push_cast; field_simp

-- PART E4
/-- the kernel bound on the minor arcs, uniformly in the frequency `u` -/
lemma kernel_bound (PS : Finset ℕ) (P H q : ℕ) (a : ℤ) (α : ℝ)
    (hPS : ∀ p ∈ PS, 0 < p ∧ p ≤ P) (hPq : P < q) (hP1 : 1 ≤ P) (hPH : P ≤ H)
    (hqPH : 2 * q * P ≤ H) (hcop : IsCoprime a (q : ℤ)) (hβ : (q : ℝ) * |q * α - a| ≤ 1)
    (u : ℝ) :
    ∑ p ∈ PS, (p : ℝ) * ∑ c ∈ range p, ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - u))‖ ^ 2
      ≤ 80 * (H : ℝ) ^ 2 := by
  have hq : 0 < q := by omega
  have hHr : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP1
  set δ₀ : ℝ := P / (4 * H) with hδ₀
  have hδ₀0 : 0 < δ₀ := by positivity
  have key := shell_sum PS (fun p => (p : ℝ) * ∑ c ∈ range p,
      ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - u))‖ ^ 2)
    (fun p => dn (p * α - u)) (4 * (H : ℝ) ^ 2) δ₀ 3 (1 / 4) hδ₀0
    (fun p _ => by positivity)
    (by
      intro p hp
      obtain ⟨hp0, hpP⟩ := hPS p hp
      have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
      have hD : ∀ c ∈ range p, ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - u))‖ ^ 2 ≤
          (2 * H / p) ^ 2 := by
        intro c hc
        have hc' := mem_range.mp hc
        have h1 := geom_le (p * α - u) ((c + H) / p)
        have h2 : ((c + H) / p) * p ≤ c + H := Nat.div_mul_le_self _ _
        have h3 : (((c + H) / p : ℕ) : ℝ) * p ≤ 2 * H := by
          have : ((c + H) / p) * p ≤ 2 * H := by omega
          exact_mod_cast this
        have h4 : (((c + H) / p : ℕ) : ℝ) ≤ 2 * H / p := by rw [le_div_iff₀ hpr]; exact h3
        have h5 := norm_nonneg (∑ s ∈ range ((c + H) / p), ee (s * (p * α - u)))
        nlinarith
      calc (p : ℝ) * ∑ c ∈ range p, ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - u))‖ ^ 2
          ≤ (p : ℝ) * ∑ c ∈ range p, (2 * (H : ℝ) / (p : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_le_sum hD) hpr.le
        _ = 4 * (H : ℝ) ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp; ring)
    (by
      intro p hp
      obtain ⟨hp0, hpP⟩ := hPS p hp
      have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
      have hpP' : (p : ℝ) ≤ P := by exact_mod_cast hpP
      have hD : ∀ c ∈ range p, ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - u))‖ ^ 2 *
          dn (p * α - u) ^ 2 ≤ 1 / 4 := by
        intro c _
        have h1 := geom_le2 (p * α - u) ((c + H) / p)
        have h2 := norm_nonneg (∑ s ∈ range ((c + H) / p), ee (s * (p * α - u)))
        have h3 := dn_nonneg (p * α - u)
        have hy : 0 ≤ dn (p * α - u) * ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - u))‖ :=
          mul_nonneg h3 h2
        have hy2 : dn (p * α - u) * ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - u))‖ ≤ 1 / 2 := by
          linarith
        calc ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - u))‖ ^ 2 * dn (p * α - u) ^ 2
            = (dn (p * α - u) * ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - u))‖) ^ 2 := by ring
          _ ≤ (1 / 2) ^ 2 := by gcongr
          _ = 1 / 4 := by norm_num
      calc (p : ℝ) * (∑ c ∈ range p, ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - u))‖ ^ 2) *
            dn (p * α - u) ^ 2
          = p * ∑ c ∈ range p, ‖∑ s ∈ range ((c + H) / p), ee (s * (p * α - u))‖ ^ 2 *
            dn (p * α - u) ^ 2 := by rw [mul_assoc, sum_mul]
        _ ≤ p * ∑ c ∈ range p, (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left (sum_le_sum hD) hpr.le
        _ = p ^ 2 / 4 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
        _ ≤ P ^ 2 / 4 := by gcongr
        _ = 4 * (H : ℝ) ^ 2 * δ₀ ^ 2 := by rw [hδ₀]; field_simp)
    (fun p _ => dn_le_half _)
    (by
      intro s
      have hsub : PS ⊆ range q := fun p hp => mem_range.mpr (by have := (hPS p hp).2; omega)
      have h := count_le α u (2 ^ s * δ₀) a q hq hcop hβ (by positivity) PS hsub
      have h2 : 2 * (q : ℝ) * (2 ^ s * δ₀) ≤ 1 / 4 * 2 ^ s := by
        have : (2 * q * P : ℕ) ≤ (H : ℝ) := by exact_mod_cast hqPH
        push_cast at this
        rw [hδ₀]
        have e : 2 * (q : ℝ) * (2 ^ s * (P / (4 * H))) = 2 ^ s * (2 * q * P) / (4 * H) := by
          field_simp
        rw [e, div_le_iff₀ (by positivity)]
        have : (0 : ℝ) < 2 ^ s := by positivity
        nlinarith
      linarith)
    (by positivity) (by norm_num) (by norm_num)
  calc _ ≤ 4 * (H : ℝ) ^ 2 * (6 * 3 + 8 * (1 / 4)) := key
    _ = 80 * (H : ℝ) ^ 2 := by ring



/-- Dirichlet approximation with a reduced fraction. -/
lemma dirichlet_reduced (α : ℝ) {D : ℕ} (hD : 0 < D) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ D ∧ IsCoprime a (q : ℤ) ∧ |(q : ℝ) * α - a| ≤ 1 / ((D : ℝ) + 1) := by
  obtain ⟨j, k, hk0, hkD, hjk⟩ := Real.exists_int_int_abs_mul_sub_le α hD
  set g : ℤ := (Int.gcd j k : ℤ) with hg
  have hg0 : 0 < g := by
    have := Int.gcd_pos_of_ne_zero_right j hk0.ne'
    rw [hg]; exact_mod_cast this
  obtain ⟨a, ha⟩ : g ∣ j := by rw [hg]; exact Int.gcd_dvd_left j k
  obtain ⟨q', hq'⟩ : g ∣ k := by rw [hg]; exact Int.gcd_dvd_right j k
  have hq'pos : 0 < q' := by
    rcases lt_trichotomy q' 0 with h | h | h
    · nlinarith
    · rw [h, mul_zero] at hq'; omega
    · exact h
  have hcop : IsCoprime a q' := by
    have := isCoprime_div_gcd_div_gcd (p := j) (q := k) hk0.ne'
    rw [← Int.coe_gcd, ← hg] at this
    have e1 : j / g = a := by rw [ha]; exact Int.mul_ediv_cancel_left _ hg0.ne'
    have e2 : k / g = q' := by rw [hq']; exact Int.mul_ediv_cancel_left _ hg0.ne'
    rwa [e1, e2] at this
  refine ⟨a, q'.toNat, ?_, ?_, ?_, ?_⟩
  · omega
  · have : q' ≤ k := by nlinarith
    omega
  · rwa [Int.toNat_of_nonneg hq'pos.le]
  · have hcast : ((q'.toNat : ℕ) : ℝ) = (q' : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hq'pos.le]
    rw [hcast]
    have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg0
    have hkR : (k : ℝ) * α - j = g * ((q' : ℝ) * α - a) := by
      rw [ha, hq']; push_cast; ring
    rw [hkR, abs_mul, abs_of_pos (by exact_mod_cast hg0 : (0:ℝ) < g)] at hjk
    have h0 : 0 ≤ |(q' : ℝ) * α - a| := abs_nonneg _
    nlinarith

/-- On the minor arcs the Dirichlet denominator exceeds `Q`. -/
lemma minor_denominator (α : ℝ) {m Q : ℕ} (hQ : 1 ≤ Q) (hQm : Q ≤ m)
    (hmin : ∀ (a : ℤ) (q : ℕ), 1 ≤ q → q ≤ Q → (Q : ℝ) < (q : ℝ) * m * |α - (a : ℝ) / q|) :
    ∃ (a : ℤ) (q : ℕ), Q < q ∧ q ≤ m / Q ∧ IsCoprime a (q : ℤ) ∧
      |(q : ℝ) * α - a| ≤ 1 / (((m / Q : ℕ) : ℝ) + 1) := by
  have hD : 0 < m / Q := Nat.div_pos hQm (by omega)
  obtain ⟨a, q, hq1, hqD, hcop, happ⟩ := dirichlet_reduced α hD
  refine ⟨a, q, ?_, hqD, hcop, happ⟩
  by_contra hle
  rw [not_lt] at hle
  have h := hmin a q hq1 hle
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
  have hrw : (q : ℝ) * m * |α - (a : ℝ) / q| = m * |(q : ℝ) * α - a| := by
    have : (q : ℝ) * α - a = q * (α - a / q) := by field_simp
    rw [this, abs_mul, abs_of_pos hqR]; ring
  rw [hrw] at h
  -- m < (m/Q + 1) Q
  have hlt : (m : ℝ) < (((m / Q : ℕ) : ℝ) + 1) * Q := by
    have : m < (m / Q + 1) * Q := by
      have := Nat.lt_div_mul_add (a := m) (b := Q) (by omega)
      linarith [Nat.div_add_mod m Q, Nat.mod_lt m (show 0 < Q by omega)]
    exact_mod_cast this
  have hD1 : (0 : ℝ) < ((m / Q : ℕ) : ℝ) + 1 := by positivity
  have h2 : (m : ℝ) * |(q : ℝ) * α - a| ≤ m * (1 / (((m / Q : ℕ) : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left happ (by positivity)
  have h3 : (m : ℝ) * (1 / (((m / Q : ℕ) : ℝ) + 1)) < Q := by
    rw [mul_one_div, div_lt_iff₀ hD1]; linarith
  linarith


-- PART E5
noncomputable def lam (n : ℕ) : ℝ := ((ArithmeticFunction.liouville n : ℤ) : ℝ)

lemma abs_lam_le (n : ℕ) : |lam n| ≤ 1 := by
  unfold lam
  by_cases hn : n = 0
  · simp [hn]
  · rw [ArithmeticFunction.liouville_apply hn]; simp

lemma liouville_prime_mul (p k : ℕ) (hp : p.Prime) :
    ArithmeticFunction.liouville (p * k) = - ArithmeticFunction.liouville k := by
  rw [ArithmeticFunction.liouville_apply_mul, ArithmeticFunction.liouville_apply hp.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp]; ring

lemma v_eq (PS : Finset ℕ) (hPS : ∀ p ∈ PS, p.Prime) (L : ℝ) (n : ℕ) :
    lam n * (om PS n / L) = -(1 / L) * ∑ p ∈ PS,
      (if p ∣ n then ((ArithmeticFunction.liouville (n / p) : ℤ) : ℝ) else 0) := by
  have h1 : lam n * om PS n = ∑ p ∈ PS, (if p ∣ n then lam n else 0) := by
    unfold om; rw [mul_sum]; apply sum_congr rfl; intro p _; split_ifs <;> simp
  have h2 : ∀ p ∈ PS, (if p ∣ n then lam n else 0) =
      -(if p ∣ n then ((ArithmeticFunction.liouville (n / p) : ℤ) : ℝ) else 0) := by
    intro p hp
    split_ifs with h
    · obtain ⟨k, rfl⟩ := h
      rw [Nat.mul_div_cancel_left _ (hPS p hp).pos]
      unfold lam; rw [liouville_prime_mul p k (hPS p hp)]; push_cast; ring
    · simp
  rw [mul_div_assoc', h1, sum_congr rfl h2, sum_neg_distrib]; ring

lemma Ev_bound (PS : Finset ℕ) (hPS : ∀ p ∈ PS, p.Prime) (hL : 0 < ∑ p ∈ PS, (1 : ℝ) / p)
    (α : ℝ) (H N b : ℕ) :
    ∑ x ∈ range N, ‖∑ r ∈ range H, ((lam (b + x + r + 1) *
      (om PS (b + x + r + 1) / ∑ p ∈ PS, (1 : ℝ) / p) : ℝ) : ℂ) * ee (α * r)‖ ^ 2 ≤
    (1 / ∑ p ∈ PS, (1 : ℝ) / p) * ∑ p ∈ PS, (p : ℝ) * ∑ x ∈ range N, ‖zp α H p (b + x)‖ ^ 2 := by
  set L := ∑ p ∈ PS, (1 : ℝ) / p with hLdef
  have hx : ∀ x ∈ range N, ‖∑ r ∈ range H, ((lam (b + x + r + 1) *
      (om PS (b + x + r + 1) / L) : ℝ) : ℂ) * ee (α * r)‖ ^ 2 ≤
      (1 / L) * ∑ p ∈ PS, (p : ℝ) * ‖zp α H p (b + x)‖ ^ 2 := by
    intro x _
    have e : ∑ r ∈ range H, ((lam (b + x + r + 1) * (om PS (b + x + r + 1) / L) : ℝ) : ℂ) *
        ee (α * r) = -((1 / L : ℝ) : ℂ) * ∑ p ∈ PS, zp α H p (b + x) := by
      simp_rw [v_eq PS hPS L]
      unfold zp
      push_cast
      simp_rw [mul_sum, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl; intro p _
      apply sum_congr rfl; intro r _
      split_ifs <;> push_cast <;> ring
    rw [e, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      mul_pow]
    have cs := sq_sum_div_le_sum_sq_div PS (fun p => ‖zp α H p (b + x)‖)
      (g := fun p => (1 : ℝ) / p) (fun p hp => by have := (hPS p hp).pos; positivity)
    have hn : ‖∑ p ∈ PS, zp α H p (b + x)‖ ^ 2 ≤ (∑ p ∈ PS, ‖zp α H p (b + x)‖) ^ 2 := by
      gcongr; exact norm_sum_le _ _
    rw [div_le_iff₀ hL] at cs
    have e2 : ∑ p ∈ PS, ‖zp α H p (b + x)‖ ^ 2 / (1 / (p : ℝ)) =
        ∑ p ∈ PS, (p : ℝ) * ‖zp α H p (b + x)‖ ^ 2 := by
      apply sum_congr rfl; intro p _; field_simp
    rw [e2] at cs
    have : (1 / L) ^ 2 * ‖∑ p ∈ PS, zp α H p (b + x)‖ ^ 2 ≤
        (1 / L) ^ 2 * ((∑ p ∈ PS, (p : ℝ) * ‖zp α H p (b + x)‖ ^ 2) * L) :=
      mul_le_mul_of_nonneg_left (hn.trans cs) (by positivity)
    calc _ ≤ (1 / L) ^ 2 * ((∑ p ∈ PS, (p : ℝ) * ‖zp α H p (b + x)‖ ^ 2) * L) := this
      _ = _ := by field_simp
  calc _ ≤ ∑ x ∈ range N, (1 / L) * ∑ p ∈ PS, (p : ℝ) * ‖zp α H p (b + x)‖ ^ 2 := sum_le_sum hx
    _ = _ := by
        rw [← mul_sum, sum_comm]
        congr 1
        apply sum_congr rfl; intro p _
        rw [mul_sum]

lemma Eu_bound (PS : Finset ℕ) (L α : ℝ) (H N b X : ℕ) (hX : b + N + H ≤ X) :
    ∑ x ∈ range N, ‖∑ r ∈ range H, ((lam (b + x + r + 1) *
      (1 - om PS (b + x + r + 1) / L) : ℝ) : ℂ) * ee (α * r)‖ ^ 2 ≤
    (H : ℝ) ^ 2 * ∑ n ∈ Ioc 0 X, (1 - om PS n / L) ^ 2 := by
  set f : ℕ → ℝ := fun n => (1 - om PS n / L) ^ 2 with hf
  have hx : ∀ x ∈ range N, ‖∑ r ∈ range H, ((lam (b + x + r + 1) *
      (1 - om PS (b + x + r + 1) / L) : ℝ) : ℂ) * ee (α * r)‖ ^ 2 ≤
      H * ∑ r ∈ range H, f (b + x + r + 1) := by
    intro x _
    have h1 := norm_sum_le (range H) (fun r => ((lam (b + x + r + 1) *
      (1 - om PS (b + x + r + 1) / L) : ℝ) : ℂ) * ee (α * r))
    have h2 := sq_sum_le_card_mul_sum_sq (s := range H) (f := fun r => ‖((lam (b + x + r + 1) *
      (1 - om PS (b + x + r + 1) / L) : ℝ) : ℂ) * ee (α * r)‖)
    simp only [card_range] at h2
    have h3 : ∀ r ∈ range H, ‖((lam (b + x + r + 1) *
        (1 - om PS (b + x + r + 1) / L) : ℝ) : ℂ) * ee (α * r)‖ ^ 2 ≤ f (b + x + r + 1) := by
      intro r _
      rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
      have := abs_lam_le (b + x + r + 1)
      have h4 : lam (b + x + r + 1) ^ 2 ≤ 1 := by nlinarith [abs_nonneg (lam (b + x + r + 1)), sq_abs (lam (b + x + r + 1))]
      simp only [hf]
      nlinarith [sq_nonneg (1 - om PS (b + x + r + 1) / L)]
    calc _ ≤ (∑ r ∈ range H, ‖((lam (b + x + r + 1) *
          (1 - om PS (b + x + r + 1) / L) : ℝ) : ℂ) * ee (α * r)‖) ^ 2 := by
          gcongr
      _ ≤ _ := h2
      _ ≤ H * ∑ r ∈ range H, f (b + x + r + 1) := by
          gcongr with r hr; exact h3 r hr
  have hr : ∀ r ∈ range H, ∑ x ∈ range N, f (b + x + r + 1) ≤ ∑ n ∈ Ioc 0 X, f n := by
    intro r hr
    have hr' := mem_range.mp hr
    calc ∑ x ∈ range N, f (b + x + r + 1) = ∑ n ∈ (range N).image (fun x => b + x + r + 1), f n := by
          rw [sum_image (fun x _ y _ h => by omega)]
      _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro n hn; simp only [mem_image, mem_range, mem_Ioc] at hn ⊢; omega
          · intros; simp only [hf]; positivity
  calc _ ≤ ∑ x ∈ range N, H * ∑ r ∈ range H, f (b + x + r + 1) := sum_le_sum hx
    _ = H * ∑ r ∈ range H, ∑ x ∈ range N, f (b + x + r + 1) := by rw [← mul_sum, sum_comm]
    _ ≤ H * ∑ r ∈ range H, ∑ n ∈ Ioc 0 X, f n := by gcongr with r hr'; exact hr r hr'
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

lemma E_split (PS : Finset ℕ) (L α : ℝ) (H N b : ℕ) :
    ∑ x ∈ range N, ‖∑ r ∈ range H, ((ArithmeticFunction.liouville (b + x + r + 1) : ℤ) : ℂ) *
      ee (α * r)‖ ^ 2 ≤
    2 * ∑ x ∈ range N, ‖∑ r ∈ range H, ((lam (b + x + r + 1) *
      (1 - om PS (b + x + r + 1) / L) : ℝ) : ℂ) * ee (α * r)‖ ^ 2 +
    2 * ∑ x ∈ range N, ‖∑ r ∈ range H, ((lam (b + x + r + 1) *
      (om PS (b + x + r + 1) / L) : ℝ) : ℂ) * ee (α * r)‖ ^ 2 := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum; intro x _
  have e : ∑ r ∈ range H, ((ArithmeticFunction.liouville (b + x + r + 1) : ℤ) : ℂ) * ee (α * r) =
      ∑ r ∈ range H, ((lam (b + x + r + 1) * (1 - om PS (b + x + r + 1) / L) : ℝ) : ℂ) * ee (α * r) +
      ∑ r ∈ range H, ((lam (b + x + r + 1) * (om PS (b + x + r + 1) / L) : ℝ) : ℂ) * ee (α * r) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro r _
    unfold lam; push_cast; ring
  rw [e]
  set A := ∑ r ∈ range H, ((lam (b + x + r + 1) * (1 - om PS (b + x + r + 1) / L) : ℝ) : ℂ) * ee (α * r)
  set B := ∑ r ∈ range H, ((lam (b + x + r + 1) * (om PS (b + x + r + 1) / L) : ℝ) : ℂ) * ee (α * r)
  have := norm_add_le A B
  have h0 : 0 ≤ ‖A + B‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖A‖ - ‖B‖), norm_nonneg A, norm_nonneg B]

-- PART E6
lemma exists_primes (Pmin : ℕ) (B : ℝ) :
    ∃ PS : Finset ℕ, (∀ p ∈ PS, p.Prime ∧ Pmin ≤ p) ∧ B ≤ ∑ p ∈ PS, (1 : ℝ) / p := by
  set f : ℕ → ℝ := Set.indicator {p | p.Prime ∧ Pmin ≤ p} (fun n => (1 : ℝ) / n) with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => Set.indicator_nonneg (fun _ _ => by positivity) _
  have hns : ¬ Summable f := by
    intro hs
    apply not_summable_one_div_on_primes
    set g : ℕ → ℝ := Set.indicator {p | p.Prime ∧ p < Pmin} (fun n => (1 : ℝ) / n)
    have hg : Summable g := by
      apply summable_of_ne_finset_zero (s := range Pmin)
      intro n hn
      simp only [mem_range, not_lt] at hn
      simp only [g, Set.indicator, Set.mem_ofPred_eq]
      rw [if_neg (by omega)]
    have e : Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) = f + g := by
      ext n
      simp only [f, g, Pi.add_apply, Set.indicator, Set.mem_ofPred_eq]
      by_cases hp : n.Prime
      · by_cases h : Pmin ≤ n
        · rw [if_pos hp, if_pos ⟨hp, h⟩, if_neg (by omega)]; ring
        · rw [if_pos hp, if_neg (by omega), if_pos ⟨hp, by omega⟩]; ring
      · rw [if_neg hp, if_neg (by tauto), if_neg (by tauto)]; ring
    rw [e]; exact hs.add hg
  have : ∃ n, B < ∑ i ∈ range n, f i := by
    by_contra h
    push Not at h
    exact hns (summable_of_sum_range_le hf0 h)
  obtain ⟨n, hn⟩ := this
  refine ⟨(range n).filter (fun p => p.Prime ∧ Pmin ≤ p), fun p hp => (mem_filter.mp hp).2, ?_⟩
  rw [sum_filter]
  refine hn.le.trans (le_of_eq ?_)
  apply sum_congr rfl; intro i _
  simp only [f, Set.indicator, Set.mem_ofPred_eq]
  split_ifs <;> simp_all

lemma cm_le (m N : ℕ) (c : ℝ) (hc : 0 ≤ c) (hmN : m * m ≤ N) (hcN : c ^ 2 ≤ N) :
    c * m ≤ N := by
  have h1 : ((m * m : ℕ) : ℝ) ≤ N := by exact_mod_cast hmN
  push_cast at h1
  rcases le_or_gt (m : ℝ) c with h | h
  · nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  · nlinarith

set_option maxHeartbeats 2000000 in
/-- The minor-arc hypothesis `H2`. -/
theorem minor_arc :
  ∀ e : ℝ, 0 < e → ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → ∃ M : ℕ, ∀ᶠ N : ℕ in Filter.atTop,
    ∀ m : ℕ, M ≤ m → 0 < m → m*m ≤ N → ∀ b : ℕ, b ≤ N → ∀ α : ℝ,
      (∀ (a : ℤ) (q : ℕ), 1 ≤ q → q ≤ Q → (Q : ℝ) < (q : ℝ) * m * |α - (a : ℝ) / q|) →
      (∑ x ∈ range N, ‖∑ r ∈ range (2*m),
        (ArithmeticFunction.liouville (b+x+r+1) : ℂ) *
          Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖^2) ≤
        e * (m : ℝ)^2 * (N : ℝ) := by
  intro e he
  set c : ℝ := 10240 / e with hc
  have hc0 : 0 < c := by positivity
  set Pmin : ℕ := ⌈c⌉₊ + 2 with hPmin
  have hPminr : c ≤ Pmin := by
    have := Nat.le_ceil c; rw [hPmin]; push_cast; linarith
  have hPmin0 : 0 < Pmin := by omega
  obtain ⟨PS, hPS, hLB⟩ := exists_primes Pmin (max (64 / e) 1)
  set L : ℝ := ∑ p ∈ PS, (1 : ℝ) / p with hL
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hLB
  have hL64 : 64 / e ≤ L := (le_max_left _ _).trans hLB
  have hL0 : 0 < L := by linarith
  have hPSp : ∀ p ∈ PS, p.Prime := fun p hp => (hPS p hp).1
  set P : ℕ := PS.sup id + 1 with hP
  have hpP : ∀ p ∈ PS, 0 < p ∧ p ≤ P := fun p hp =>
    ⟨(hPSp p hp).pos, by have := le_sup (f := id) hp; simp only [id] at this; omega⟩
  refine ⟨P, fun Q hQ => ⟨Q, ?_⟩⟩
  have hQ1 : 1 ≤ Q := by omega
  filter_upwards [Filter.eventually_ge_atTop (⌈c ^ 2⌉₊ + ⌈c / 2 * (P + 2)⌉₊ + 2 * PS.card + 4)]
    with N hN
  intro m hm hm0 hmN b hb α hmin
  -- reals
  have hNr : (⌈c ^ 2⌉₊ + ⌈c / 2 * (P + 2)⌉₊ + 2 * PS.card + 4 : ℝ) ≤ N := by exact_mod_cast hN
  have hc2 : c ^ 2 ≤ N := by have := Nat.le_ceil (c ^ 2); linarith [Nat.cast_nonneg (α := ℝ) ⌈c / 2 * (P + 2)⌉₊]
  have hcP : c / 2 * (P + 2) ≤ N := by have := Nat.le_ceil (c / 2 * (P + 2)); linarith [Nat.cast_nonneg (α := ℝ) ⌈c ^ 2⌉₊]
  have hcard : (2 * PS.card : ℝ) ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) ⌈c ^ 2⌉₊, Nat.cast_nonneg (α := ℝ) ⌈c / 2 * (P + 2)⌉₊]
  have hcm : c * m ≤ N := cm_le m N c hc0.le hmN hc2
  have hm2 : 2 * m ≤ N := by
    rcases Nat.lt_or_ge m 2 with h | h
    · have : (4 : ℝ) ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) ⌈c ^ 2⌉₊, Nat.cast_nonneg (α := ℝ) ⌈c / 2 * (P + 2)⌉₊, Nat.cast_nonneg (α := ℝ) PS.card]
      have : 4 ≤ N := by exact_mod_cast this
      omega
    · calc 2 * m ≤ m * m := Nat.mul_le_mul_right m h
        _ ≤ N := hmN
  set H : ℕ := 2 * m with hH
  set X : ℕ := 2 * N + H with hX
  -- the Dirichlet denominator
  obtain ⟨a, q, hQq, hqD, hcop, happ⟩ := minor_denominator α hQ1 (by omega) hmin
  have hqQ : q * Q ≤ m := by
    have := Nat.mul_le_mul_right Q hqD
    exact this.trans (Nat.div_mul_le_self m Q)
  have hβ : (q : ℝ) * |q * α - a| ≤ 1 := by
    have hD : (q : ℝ) ≤ ((m / Q : ℕ) : ℝ) := by exact_mod_cast hqD
    have hD1 : (0 : ℝ) < ((m / Q : ℕ) : ℝ) + 1 := by positivity
    calc (q : ℝ) * |q * α - a| ≤ q * (1 / (((m / Q : ℕ) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left happ (by positivity)
      _ ≤ 1 := by rw [mul_one_div, div_le_one hD1]; linarith
  have hqP : q * P ≤ q * Q := Nat.mul_le_mul_left q (by omega)
  have e2qP : 2 * q * P = 2 * (q * P) := by ring
  have hker := kernel_bound PS P H q a α hpP (by omega) (by omega) (by omega)
    (by omega) hcop hβ
  -- the block length
  set K : ℕ := X / Pmin + 1 with hK
  have hKp : ∀ p ∈ PS, b + N ≤ p * K := by
    intro p hp
    have h1 : X < Pmin * K := Nat.lt_mul_div_succ X hPmin0
    have h2 : Pmin * K ≤ p * K := Nat.mul_le_mul_right K (hPS p hp).2
    omega
  have hV := V_bound PS P hpP α H K N b hKp (80 * (H : ℝ) ^ 2) (by positivity) hker
  have hEv := Ev_bound PS hPSp hL0 α H N b
  have hEu := Eu_bound PS L α H N b X (by omega)
  have hTK := turan_kubilius PS X hPSp hL0
  have hsplit := E_split PS L α H N b
  -- rewrite the target
  have etarget : ∀ x r : ℕ, (ArithmeticFunction.liouville (b+x+r+1) : ℂ) *
      Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I) =
      ((ArithmeticFunction.liouville (b + x + r + 1) : ℤ) : ℂ) * ee (α * r) := by
    intro x r; unfold ee; congr 3; ring
  simp_rw [etarget]
  -- numerics
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  have hNpos : (0 : ℝ) < N := by linarith [hcm, mul_pos hc0 hmr]
  have hXr : (X : ℝ) = 2 * N + 2 * m := by simp only [hX, hH]; push_cast; ring
  have hHr : (H : ℝ) = 2 * m := by simp only [hH]; push_cast; ring
  have hm2r : (2 * m : ℝ) ≤ N := by exact_mod_cast hm2
  have hKr : (K : ℝ) ≤ X / Pmin + 1 := by
    simp only [hK]; push_cast
    have := Nat.cast_div_le (α := ℝ) (m := X) (n := Pmin)
    linarith
  have hPmr : (0 : ℝ) < Pmin := by exact_mod_cast hPmin0
  have hXP : (X : ℝ) / Pmin ≤ e * N / 2560 := by
    rw [div_le_iff₀ hPmr]
    have : (X : ℝ) ≤ 3 * N := by rw [hXr]; linarith
    have h1 : 10240 ≤ e * Pmin := by
      have := mul_le_mul_of_nonneg_left hPminr he.le
      rw [hc, mul_div_cancel₀ _ he.ne'] at this; exact this
    have h2 := mul_le_mul_of_nonneg_right h1 hNpos.le
    linarith
  have hm_small : (2 * m : ℝ) ≤ e * N / 5120 := by
    have : c * m = 10240 / e * m := by rw [hc]
    have h2 : (10240 / e) * m ≤ N := by rw [← this]; exact hcm
    rw [div_mul_eq_mul_div, div_le_iff₀ he] at h2
    linarith
  have hP_small : (P : ℝ) + 2 ≤ e * N / 5120 := by
    have : c / 2 * (P + 2) = 5120 / e * (P + 2) := by rw [hc]; ring
    rw [this, div_mul_eq_mul_div, div_le_iff₀ he] at hcP
    linarith
  have hEu' : ∑ x ∈ range N, ‖∑ r ∈ range H, ((lam (b + x + r + 1) *
      (1 - om PS (b + x + r + 1) / L) : ℝ) : ℂ) * ee (α * r)‖ ^ 2 ≤ e / 4 * m ^ 2 * N := by
    refine hEu.trans ?_
    have h1 : (H : ℝ) ^ 2 * ∑ n ∈ Ioc 0 X, (1 - om PS n / L) ^ 2 ≤ (H : ℝ) ^ 2 * ((X + 2 * PS.card) / L) :=
      mul_le_mul_of_nonneg_left hTK (by positivity)
    refine h1.trans ?_
    rw [hHr]
    have h2 : (X : ℝ) + 2 * PS.card ≤ 4 * N := by rw [hXr]; linarith
    have h3 : 1 / L ≤ e / 64 := by
      have h4 := (div_le_iff₀ he).mp hL64
      rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
    calc (2 * (m : ℝ)) ^ 2 * ((X + 2 * PS.card) / L) = 4 * m ^ 2 * (X + 2 * PS.card) * (1 / L) := by ring
      _ ≤ 4 * m ^ 2 * (4 * N) * (e / 64) := by gcongr
      _ = e / 4 * m ^ 2 * N := by ring
  have hEv' : ∑ x ∈ range N, ‖∑ r ∈ range H, ((lam (b + x + r + 1) *
      (om PS (b + x + r + 1) / L) : ℝ) : ℂ) * ee (α * r)‖ ^ 2 ≤ e / 4 * m ^ 2 * N := by
    refine hEv.trans ?_
    have h1 : (1 / L) * ∑ p ∈ PS, (p : ℝ) * ∑ x ∈ range N, ‖zp α H p (b + x)‖ ^ 2 ≤
        (1 / L) * (80 * (H : ℝ) ^ 2 * (K + H + P + 1)) :=
      mul_le_mul_of_nonneg_left hV (by positivity)
    refine h1.trans ?_
    have hL' : 1 / L ≤ 1 := by rw [div_le_one hL0]; exact hL1
    have hsum : (K : ℝ) + H + P + 1 ≤ e * N / 1280 := by
      rw [hHr]; linarith
    calc (1 / L) * (80 * (H : ℝ) ^ 2 * (K + H + P + 1)) ≤ 1 * (80 * (H : ℝ) ^ 2 * (K + H + P + 1)) := by
          gcongr
      _ ≤ 1 * (80 * (H : ℝ) ^ 2 * (e * N / 1280)) := by gcongr
      _ = e / 4 * m ^ 2 * N := by rw [hHr]; ring
  calc _ ≤ _ := hsplit
    _ ≤ 2 * (e / 4 * m ^ 2 * N) + 2 * (e / 4 * m ^ 2 * N) := by gcongr
    _ = e * m ^ 2 * N := by ring


end OMA.ChowlaMinorArc

theorem OMA.solution :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1.H2 :=
  OMA.ChowlaMinorArc.minor_arc
