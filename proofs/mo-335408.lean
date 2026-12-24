import OMAStatements.S_mo_335408
import Mathlib

-- Problem: mo-335408
-- Upstream: https://mathoverflow.net/questions/335408
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_335408
open OMA.S_mo_335408 Finset

lemma conv {K : Type*} [Field K] (Q : Polynomial K) (a : ℕ → K)
    {k n : ℕ} (h : Q.natDegree ≤ k) (hn : k ≤ n) :
    PowerSeries.coeff n ((Q : PowerSeries K) * PowerSeries.mk a) =
      ∑ i ∈ range (k + 1), Q.coeff i * a (n - i) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (Q : PowerSeries K) *
      PowerSeries.coeff j (PowerSeries.mk a))]
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ hn))
  intro i _ hi
  rw [mem_range] at hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i by omega), zero_mul]

lemma equivBound (K : Type*) [Field K] (a : ℕ → K) (k : ℕ) :
    DenominatorBound a k ↔ RecurrenceBound a k := by
  constructor
  · rintro ⟨P,Q,h0,hk,e⟩
    refine ⟨Q.coeff,h0,P.natDegree + k + 1,?_⟩
    intro n hn
    rw [← conv Q a hk (by omega : k ≤ n), e, Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · rintro ⟨c,h0,N,hN⟩
    let Q := PowerSeries.trunc (k+1) (PowerSeries.mk c)
    have hk : Q.natDegree ≤ k := Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _)
    have hc (i : ℕ) (hi : i < k+1) : Q.coeff i = c i := by
      simp [Q, PowerSeries.coeff_trunc, hi]
    refine ⟨PowerSeries.trunc (N+k) ((Q : PowerSeries K) * PowerSeries.mk a),
      Q, (hc 0 (by omega)).trans h0, hk, ?_⟩
    ext n
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split
    · rfl
    · rw [conv Q a hk (by omega : k ≤ n), ← hN n (by omega)]
      exact sum_congr rfl fun i hi => by rw [hc i (mem_range.mp hi)]

def up (d n : ℕ) := (n+d-1)/d

lemma up_le {d : ℕ} (hd : 0 < d) (n t : ℕ) : up d n ≤ t ↔ n ≤ d*t := by
  unfold up
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul, mul_comm t d]
  omega

lemma formula {p d : ℕ} (hp : Nat.Prime p) (hd : 0 < d) (n : ℕ) :
    counts p d n = (p : ℚ) ^ (n - up d n) := by
  have he (x : ℕ) : p ^ n ∣ (x+1)^d ↔ p ^ up d n ∣ x+1 := by
    rw [hp.pow_dvd_iff_le_factorization (by positivity),
        hp.pow_dvd_iff_le_factorization (by positivity), Nat.factorization_pow,
        Finsupp.smul_apply, smul_eq_mul, up_le hd]
  unfold counts
  simp_rw [he]
  rw [Nat.card_multiples, Nat.pow_div ((up_le hd n n).mpr
    (Nat.le_mul_of_pos_left n hd)) hp.pos, Nat.cast_pow]

lemma step {p d : ℕ} (hp : Nat.Prime p) (hd : 0 < d) (n : ℕ) :
    counts p d (n+d) = (p : ℚ) ^ (d-1) * counts p d n := by
  have hu : up d (n+d) = up d n + 1 := by
    unfold up
    rw [show n+d+d-1 = (n+d-1)+d*1 by omega, Nat.add_mul_div_left _ _ hd]
  have hl := (up_le hd n n).mpr (Nat.le_mul_of_pos_left n hd)
  rw [formula hp hd, formula hp hd, hu, ← pow_add]
  congr 1
  omega

lemma block {d : ℕ} (hd : 0 < d) (N i : ℕ) (hi : i < d) :
    up d (d*(N+1)-i) = N+1 := by
  apply le_antisymm ((up_le hd _ _).mpr (Nat.sub_le _ _))
  by_contra! h
  have hh := (up_le hd (d*(N+1)-i) N).mp (by omega)
  rw [Nat.mul_succ] at hh
  omega

lemma lower {p d k : ℕ} (hp : Nat.Prime p) (hd : 0 < d)
    (h : RecurrenceBound (counts p d) k) : d ≤ k := by
  by_contra! hk
  obtain ⟨c,hc,N,hN⟩ := h
  let m := d*(N+1)
  have hm : N+1 ≤ m := Nat.le_mul_of_pos_left _ hd
  have jump : counts p d (m+1) = counts p d m := by
    have hu : up d (m+1) = N+2 := by
      convert block hd (N+1) (d-1) (by omega) using 2
      rw [Nat.mul_succ d (N+1)]
      unfold m
      omega
    rw [formula hp hd, formula hp hd, hu, show up d m = N+1 by
      simpa [m] using block hd N 0 hd]
    congr 1
    omega
  have slope (i : ℕ) (hi : i < d) (hi0 : i ≠ 0) :
      counts p d (m+1-i) = (p : ℚ) * counts p d (m-i) := by
    have hu : up d (m+1-i) = N+1 := by
      rw [show m+1-i = m-(i-1) by omega]
      exact block hd N _ (by omega)
    have hl := (up_le hd (m-i) (m-i)).mpr (Nat.le_mul_of_pos_left _ hd)
    have hb : up d (m-i) = N+1 := block hd N i hi
    rw [formula hp hd, formula hp hd, hu, hb,
      show m+1-i-(N+1) = (m-i-(N+1))+1 by omega, pow_succ, mul_comm]
  have diff := congrArg₂ (fun x y : ℚ => x - (p : ℚ)*y)
    (hN (m+1) (by omega)) (hN m (by omega))
  rw [mul_sum, ← sum_sub_distrib, sum_eq_single 0] at diff
  · simp only [Nat.sub_zero, hc, one_mul, jump, mul_zero, sub_zero] at diff
    have hn : counts p d m ≠ 0 := by
      rw [formula hp hd]
      exact pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    have he : (p : ℚ) = 1 := mul_right_cancel₀ hn (by
      rw [one_mul]
      exact (sub_eq_zero.mp diff).symm)
    exact hp.ne_one (by exact_mod_cast he)
  · intro i hi hi0
    rw [mem_range] at hi
    rw [slope i (by omega) hi0]
    ring
  · simp

end OMA.Aux_mo_335408

open OMA.Aux_mo_335408 OMA.S_mo_335408 Finset

theorem OMA.solution : type_of% @OMA.S_mo_335408.main := by
  refine ⟨equivBound, ?_⟩
  intro p d hp hd k
  rw [equivBound]
  refine ⟨lower hp hd, ?_⟩
  intro hk
  refine ⟨fun i => (if i = 0 then 1 else 0) -
    (if i = d then (p : ℚ)^(d-1) else 0), by simp [Nat.ne_of_lt hd], d, ?_⟩
  intro n hn
  simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, one_mul, sum_ite_eq',
    mem_range, Nat.zero_lt_succ, if_true, Nat.sub_zero, show d < k+1 by omega]
  exact sub_eq_zero.mpr (by simpa [Nat.sub_add_cancel hn] using step hp hd (n-d))
