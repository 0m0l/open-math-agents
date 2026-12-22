import OMAReductions.R_mo_436469_R1
import Mathlib

/-!
Pigeonhole (Dirichlet / Siegel's lemma style). Write `a = x` real and `M = max 1 |x|`.
The `(B + 1) ^ (k + 1)` polynomials with coefficients in `0..B` take values at `x` in an interval
`[lo, lo + T]` with `T = B * ∑ |x| ^ i ≤ B (k + 1) M ^ k`. Split it into
`N = (B + 1) ^ (k + 1) - 1` buckets of width `L = T / N`; two different coefficient vectors land
in the same bucket. Their difference `p` is a nonzero integer polynomial of degree at most `k`
with coefficients in `[-B, B]` and `|p(x)| ≤ T / N ≤ (k + 1) M ^ k / B ^ k ≤ (2 M) ^ k / B ^ k`,
using `N ≥ B ^ (k + 1)` and `k + 1 ≤ 2 ^ k`. The polynomial with a given coefficient vector is
`(degreeLTEquiv ℤ (k + 1)).symm`.
-/

namespace OMA.Mo436469Aux

/-- A real number in `[0, N]` lies in the closed unit interval starting at its clipped floor. -/
theorem bucket_bounds (u : ℝ) (N : ℕ) (hN : 1 ≤ N) (hu0 : 0 ≤ u) (huN : u ≤ N) :
    ((min ⌊u⌋₊ (N - 1) : ℕ) : ℝ) ≤ u ∧ u ≤ ((min ⌊u⌋₊ (N - 1) : ℕ) : ℝ) + 1 := by
  by_cases h : ⌊u⌋₊ ≤ N - 1
  · rw [min_eq_left h]
    exact ⟨Nat.floor_le hu0, (Nat.lt_floor_add_one u).le⟩
  · rw [min_eq_right (by omega)]
    have h1 : ((N - 1 : ℕ) : ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast (by omega : N - 1 ≤ ⌊u⌋₊)
    have h2 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
    exact ⟨h1.trans (Nat.floor_le hu0), by linarith⟩

theorem succ_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ]; omega

end OMA.Mo436469Aux

open Polynomial OMA.Mo436469Aux in
theorem OMA.solution : OMA.R_mo_436469_R1.H3 := by
  intro a ha k B hB
  -- `a` is the real number `x`.
  obtain ⟨x, hx⟩ : ∃ x : ℝ, a = (x : ℂ) := ⟨a.re, Complex.ext (by simp) (by simp [ha])⟩
  subst hx
  have hnorm : ‖(x : ℂ)‖ = |x| := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = max 1 |x| := ⟨_, rfl⟩
  rw [← hMdef]
  have hM1 : 1 ≤ M := hMdef ▸ le_max_left _ _
  have hM0 : 0 ≤ M := by linarith
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  -- coefficient vectors with entries in `0..B`, and their values at `x`
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin (k + 1) → ℕ),
      S = Fintype.piFinset (fun _ => Finset.range (B + 1)) := ⟨_, rfl⟩
  have hSmem : ∀ c ∈ S, ∀ i, c i ≤ B := by
    intro c hc i
    rw [hS, Fintype.mem_piFinset] at hc
    have := Finset.mem_range.mp (hc i)
    omega
  have hScard : S.card = (B + 1) ^ (k + 1) := by
    rw [hS, Fintype.card_piFinset]
    simp
  obtain ⟨val, hval⟩ : ∃ val : (Fin (k + 1) → ℕ) → ℝ,
      val = fun c => ∑ i : Fin (k + 1), (c i : ℝ) * x ^ (i : ℕ) := ⟨_, rfl⟩
  obtain ⟨lo, hlo⟩ : ∃ lo : ℝ, lo = ∑ i : Fin (k + 1), (B : ℝ) * min 0 (x ^ (i : ℕ)) :=
    ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ i : Fin (k + 1), (B : ℝ) * |x ^ (i : ℕ)| := ⟨_, rfl⟩
  -- every value lies in `[lo, lo + T]`
  have hrange : ∀ c ∈ S, lo ≤ val c ∧ val c ≤ lo + T := by
    intro c hc
    have hterm : ∀ i : Fin (k + 1), (B : ℝ) * min 0 (x ^ (i : ℕ)) ≤ (c i : ℝ) * x ^ (i : ℕ) ∧
        (c i : ℝ) * x ^ (i : ℕ) ≤ (B : ℝ) * min 0 (x ^ (i : ℕ)) + (B : ℝ) * |x ^ (i : ℕ)| := by
      intro i
      have hci : (c i : ℝ) ≤ B := by exact_mod_cast hSmem c hc i
      have hci0 : (0 : ℝ) ≤ c i := Nat.cast_nonneg _
      rcases le_total 0 (x ^ (i : ℕ)) with h | h
      · rw [min_eq_left h, abs_of_nonneg h]
        constructor <;> nlinarith
      · rw [min_eq_right h, abs_of_nonpos h]
        constructor <;> nlinarith
    rw [hval, hlo, hT]
    constructor
    · exact Finset.sum_le_sum fun i _ => (hterm i).1
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => (hterm i).2
  -- size of the range
  have hTpos : 0 < T := by
    rw [hT]
    have h0 : (0 : ℝ) < (B : ℝ) * |x ^ ((0 : Fin (k + 1)) : ℕ)| := by simp [hBpos]
    exact lt_of_lt_of_le h0 (Finset.single_le_sum
      (f := fun i : Fin (k + 1) => (B : ℝ) * |x ^ (i : ℕ)|) (fun i _ => by positivity)
      (Finset.mem_univ (0 : Fin (k + 1))))
  have hTle : T ≤ (B : ℝ) * (k + 1) * M ^ k := by
    rw [hT]
    have hterm : ∀ i : Fin (k + 1), (B : ℝ) * |x ^ (i : ℕ)| ≤ (B : ℝ) * M ^ k := by
      intro i
      apply mul_le_mul_of_nonneg_left _ hBpos.le
      rw [abs_pow]
      calc |x| ^ (i : ℕ) ≤ M ^ (i : ℕ) :=
            pow_le_pow_left₀ (abs_nonneg x) (hMdef ▸ le_max_right _ _) _
        _ ≤ M ^ k := pow_le_pow_right₀ hM1 (by omega)
    calc ∑ i : Fin (k + 1), (B : ℝ) * |x ^ (i : ℕ)| ≤ ∑ _i : Fin (k + 1), (B : ℝ) * M ^ k :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (B : ℝ) * (k + 1) * M ^ k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  -- buckets
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (B + 1) ^ (k + 1) - 1 := ⟨_, rfl⟩
  have hBpow : B ^ (k + 1) < (B + 1) ^ (k + 1) :=
    Nat.pow_lt_pow_left (Nat.lt_succ_self B) (Nat.succ_ne_zero k)
  have hN1 : 1 ≤ N := by
    have : 1 ≤ B ^ (k + 1) := Nat.one_le_pow _ _ hB
    omega
  have hNB : (B : ℝ) ^ (k + 1) ≤ N := by
    have : B ^ (k + 1) ≤ N := by omega
    exact_mod_cast this
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = T / N := ⟨_, rfl⟩
  have hLpos : 0 < L := hL ▸ div_pos hTpos hNpos
  have hcard : (Finset.range N).card < S.card := by
    rw [Finset.card_range, hScard]
    omega
  have hmaps : ∀ c ∈ S, min ⌊(val c - lo) / L⌋₊ (N - 1) ∈ Finset.range N := by
    intro c _
    rw [Finset.mem_range]
    have := min_le_right ⌊(val c - lo) / L⌋₊ (N - 1)
    omega
  obtain ⟨c, hc, c', hc', hne, hbucket⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  -- the two values are within one bucket width
  have hu : ∀ d ∈ S, 0 ≤ (val d - lo) / L ∧ (val d - lo) / L ≤ N := by
    intro d hd
    obtain ⟨h1, h2⟩ := hrange d hd
    constructor
    · exact div_nonneg (by linarith) hLpos.le
    · rw [div_le_iff₀ hLpos, hL]
      field_simp
      linarith
  have hclose : |val c - val c'| ≤ L := by
    obtain ⟨hu0, huN⟩ := hu c hc
    obtain ⟨hu0', huN'⟩ := hu c' hc'
    have b1 := bucket_bounds _ N hN1 hu0 huN
    have b2 := bucket_bounds _ N hN1 hu0' huN'
    rw [hbucket] at b1
    have hdiff : |(val c - lo) / L - (val c' - lo) / L| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
    have heq : val c - val c' = L * ((val c - lo) / L - (val c' - lo) / L) := by
      field_simp
      ring
    rw [heq, abs_mul, abs_of_pos hLpos]
    calc L * |(val c - lo) / L - (val c' - lo) / L| ≤ L * 1 :=
          mul_le_mul_of_nonneg_left hdiff hLpos.le
      _ = L := mul_one L
  -- the polynomial with coefficient vector `c - c'`
  obtain ⟨w, hw⟩ : ∃ w : Fin (k + 1) → ℤ, w = fun i => (c i : ℤ) - (c' i : ℤ) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : degreeLT ℤ (k + 1), q = (degreeLTEquiv ℤ (k + 1)).symm w := ⟨_, rfl⟩
  have hqcoeff : ∀ i : Fin (k + 1), (q : ℤ[X]).coeff i = w i := by
    intro i
    have h := congrFun ((degreeLTEquiv ℤ (k + 1)).apply_symm_apply w) i
    rw [← hq] at h
    exact h
  have hqdeg : (q : ℤ[X]).degree < (k + 1 : ℕ) := mem_degreeLT.mp q.2
  have hwne : w ≠ 0 := by
    intro h0
    apply hne
    funext i
    have := congrFun h0 i
    rw [hw] at this
    simp only [Pi.zero_apply, sub_eq_zero, Nat.cast_inj] at this
    exact this
  have hqne : (q : ℤ[X]) ≠ 0 := by
    intro h0
    apply hwne
    have hq0 : q = 0 := Subtype.ext h0
    have := congrArg (degreeLTEquiv ℤ (k + 1)) hq0
    rw [hq, LinearEquiv.apply_symm_apply, map_zero] at this
    exact this
  have hqnat : (q : ℤ[X]).natDegree < k + 1 :=
    (natDegree_lt_iff_degree_lt hqne).mpr hqdeg
  refine ⟨q, hqne, by omega, ?_, ?_⟩
  · -- the value bound
    have heval : aeval (x : ℂ) (q : ℤ[X]) = ((val c - val c' : ℝ) : ℂ) := by
      rw [aeval_eq_sum_range' hqnat, Finset.sum_range, hval]
      simp only
      rw [← Finset.sum_sub_distrib]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hqcoeff i, hw, zsmul_eq_mul]
      push_cast
      ring
    rw [heval, Complex.norm_real, Real.norm_eq_abs]
    refine hclose.trans ?_
    rw [hL]
    have hBk : (0 : ℝ) < (B : ℝ) ^ k := pow_pos hBpos k
    have h2k : ((k : ℝ) + 1) ≤ 2 ^ k := by exact_mod_cast succ_le_two_pow k
    rw [div_le_div_iff₀ hNpos hBk]
    calc T * (B : ℝ) ^ k ≤ (B : ℝ) * (k + 1) * M ^ k * (B : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hTle hBk.le
      _ = ((k : ℝ) + 1) * M ^ k * (B : ℝ) ^ (k + 1) := by ring
      _ ≤ 2 ^ k * M ^ k * (N : ℝ) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right h2k (pow_nonneg hM0 k)) hNB
            (by positivity) (by positivity)
      _ = (2 * M) ^ k * (N : ℝ) := by rw [mul_pow]
  · -- the coefficient bound
    intro i
    by_cases hi : i < k + 1
    · have h := hqcoeff ⟨i, hi⟩
      simp only at h
      rw [h, hw]
      simp only
      push_cast
      have h1 : ((c ⟨i, hi⟩ : ℕ) : ℝ) ≤ B := by exact_mod_cast hSmem c hc _
      have h2 : ((c' ⟨i, hi⟩ : ℕ) : ℝ) ≤ B := by exact_mod_cast hSmem c' hc' _
      have h3 : (0 : ℝ) ≤ ((c ⟨i, hi⟩ : ℕ) : ℝ) := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ ((c' ⟨i, hi⟩ : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> linarith
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp only [Int.cast_zero, abs_zero]
      exact hBpos.le
