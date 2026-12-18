import FormalConjectures.Wikipedia.GoldbachConjecture
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
A binary circle-method reduction for Goldbach.

At even n above 50000, use the square of the sharp von Mangoldt polynomial
on the unit additive circle. Orthogonality gives the exact ordered count.
Disjoint Farey balls of radius Q/(q n) supply the centered real integrals
in H1; their actual complement supplies the oscillatory integral in H2.
Taking real parts leaves at least 2n/5. The Chebyshev estimate inherited
from the R3 argument charges at most 3n/10 to nonprime terms.

The bounded range is proved here by the R2.H1 small-prime checker. Neither
bounded verification nor Fourier extraction is an analytic hypothesis.
-/
namespace OMA.R_GoldbachConjecture_goldbach_R4

-- Finite checker adapted from the R2.H1 proof by @caa1982.
private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
   167, 173, 179, 181, 191, 193, 197, 199, 211, 223]

private def checkDivs (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps =>
    if p * p > n then true
    else if n % p == 0 then false
    else checkDivs n ps

private def isPrimeFast (n : ℕ) : Bool :=
  if n < 2 then false else checkDivs n smallPrimes

private lemma smallPrimes_spec :
    smallPrimes.Pairwise (· ≤ ·) ∧
    (∀ p ∈ smallPrimes, p.Prime) ∧
    (∀ p : ℕ, p < 227 → p.Prime → p ∈ smallPrimes) := by
  decide +kernel

private lemma checkDivs_sound (n : ℕ) (ps : List ℕ) (hsort : ps.Pairwise (· ≤ ·))
    (h : checkDivs n ps = true) : ∀ p ∈ ps, p * p ≤ n → ¬ p ∣ n := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have ⟨hp_le, hps_sort⟩ := List.pairwise_cons.mp hsort
    unfold checkDivs at h
    split_ifs at h with h1 h2
    · intro q hq hqle
      rcases List.mem_cons.mp hq with rfl | hq'
      · omega
      · have hpq : p ≤ q := hp_le q hq'
        have : p * p ≤ q * q := Nat.mul_le_mul hpq hpq
        omega
    · simp only [beq_iff_eq] at h2
      have hndvd : ¬ p ∣ n := fun hd => h2 (Nat.mod_eq_zero_of_dvd hd)
      intro q hq hqle
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hndvd
      · exact ih hps_sort h q hq' hqle

private lemma prime_of_isPrimeFast {n : ℕ} (hn : n < 51529) (h : isPrimeFast n = true) :
    n.Prime := by
  unfold isPrimeFast at h
  split_ifs at h with hlt
  have hall := checkDivs_sound n smallPrimes smallPrimes_spec.1 h
  by_contra hnp
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ n := Nat.minFac_dvd n
  have hpsq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hp_lt : p < 227 := by nlinarith
  have hpmem : p ∈ smallPrimes := smallPrimes_spec.2.2 p hp_lt hp
  exact hall p hpmem (by nlinarith) hpdvd

private def hasGoldbach (n : ℕ) : Bool :=
  smallPrimes.any fun p => decide (p < n) && isPrimeFast (n - p)

private def checkChunk (lo len : ℕ) : Bool :=
  match len with
  | 0 => true
  | r + 1 => hasGoldbach (2 * lo) && checkChunk (lo + 1) r

private lemma checkChunk_sound (lo len : ℕ) (h : checkChunk lo len = true) :
    ∀ m : ℕ, lo ≤ m → m < lo + len → hasGoldbach (2 * m) = true := by
  induction len generalizing lo with
  | zero => intro m h1 h2; omega
  | succ r ih =>
    unfold checkChunk at h
    simp only [Bool.and_eq_true] at h
    intro m hm1 hm2
    rcases eq_or_lt_of_le hm1 with rfl | hlt
    · exact h.1
    · exact ih (lo + 1) h.2 m (by omega) (by omega)

private lemma chk0 : checkChunk 2 2499 = true := by decide +kernel
private lemma chk1 : checkChunk 2501 2500 = true := by decide +kernel
private lemma chk2 : checkChunk 5001 2500 = true := by decide +kernel
private lemma chk3 : checkChunk 7501 2500 = true := by decide +kernel
private lemma chk4 : checkChunk 10001 2500 = true := by decide +kernel
private lemma chk5 : checkChunk 12501 2500 = true := by decide +kernel
private lemma chk6 : checkChunk 15001 2500 = true := by decide +kernel
private lemma chk7 : checkChunk 17501 2500 = true := by decide +kernel
private lemma chk8 : checkChunk 20001 2500 = true := by decide +kernel
private lemma chk9 : checkChunk 22501 2500 = true := by decide +kernel

/-- The even integers from four through fifty thousand are covered in the kernel. -/
theorem finite_goldbach :
    ∀ n : ℕ, 2 < n → Even n → n ≤ 50000 →
      ∃ p q, Prime p ∧ Prime q ∧ n = p + q := by
  intro n hn2 heven hn50k
  obtain ⟨m, rfl⟩ := heven
  have hm_eq : m + m = 2 * m := by ring
  rw [hm_eq] at hn2 hn50k ⊢
  have hgb : hasGoldbach (2 * m) = true := by
    by_cases h0 : m < 2501
    · exact checkChunk_sound 2 2499 chk0 m (by omega) (by omega)
    by_cases h1 : m < 5001
    · exact checkChunk_sound 2501 2500 chk1 m (by omega) (by omega)
    by_cases h2 : m < 7501
    · exact checkChunk_sound 5001 2500 chk2 m (by omega) (by omega)
    by_cases h3 : m < 10001
    · exact checkChunk_sound 7501 2500 chk3 m (by omega) (by omega)
    by_cases h4 : m < 12501
    · exact checkChunk_sound 10001 2500 chk4 m (by omega) (by omega)
    by_cases h5 : m < 15001
    · exact checkChunk_sound 12501 2500 chk5 m (by omega) (by omega)
    by_cases h6 : m < 17501
    · exact checkChunk_sound 15001 2500 chk6 m (by omega) (by omega)
    by_cases h7 : m < 20001
    · exact checkChunk_sound 17501 2500 chk7 m (by omega) (by omega)
    by_cases h8 : m < 22501
    · exact checkChunk_sound 20001 2500 chk8 m (by omega) (by omega)
    exact checkChunk_sound 22501 2500 chk9 m (by omega) (by omega)
  simp only [hasGoldbach, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hgb
  obtain ⟨p, hp_mem, hp_lt, hq_fast⟩ := hgb
  have hp : p.Prime := smallPrimes_spec.2.1 p hp_mem
  have hq : (2 * m - p).Prime := prime_of_isPrimeFast (by omega) hq_fast
  exact ⟨p, 2 * m - p, Nat.prime_iff.mp hp, Nat.prime_iff.mp hq, by omega⟩

-- Prime-power estimate adapted from R3 by @AB6162.
open Finset ArithmeticFunction
open scoped BigOperators

private noncomputable def Lam (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n

private noncomputable def T (n : ℕ) : ℝ :=
  ∑ x ∈ Finset.Icc 1 (n - 1), Lam x * Lam (n - x)

private noncomputable def good (n : ℕ) : ℝ :=
  ∑ x ∈ (Finset.Icc 1 (n - 1)).filter (fun x => Nat.Prime x ∧ Nat.Prime (n - x)),
    Lam x * Lam (n - x)

private noncomputable def bad (n : ℕ) : ℝ :=
  ∑ x ∈ (Finset.Icc 1 (n - 1)).filter (fun x => ¬ (Nat.Prime x ∧ Nat.Prime (n - x))),
    Lam x * Lam (n - x)

private noncomputable def properPowers (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun q => IsPrimePow q ∧ ¬ Nat.Prime q)

private noncomputable def P (n : ℕ) : ℝ := ∑ q ∈ properPowers n, Lam q

private noncomputable def cbrt (n : ℕ) : ℕ := Nat.floor ((n : ℝ) ^ (1 / 3 : ℝ))

private noncomputable def Sbound (n : ℕ) : ℝ :=
  (cbrt n / 2 + 1 : ℕ) * Real.log n + Real.log 4 * (Nat.sqrt n : ℝ)

lemma T_eq_good_add_bad (n : ℕ) : T n = good n + bad n := by
  unfold T good bad
  rw [Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (n - 1))
    (fun x => Nat.Prime x ∧ Nat.Prime (n - x))
    (fun x => Lam x * Lam (n - x))]

lemma card_odd_le_half (x : ℕ) :
    ((Finset.Icc 2 x).filter (fun p => p = 2 ∨ p % 2 = 1)).card ≤ x / 2 + 1 := by
  have hsub : (Finset.Icc 2 x).filter (fun p => p = 2 ∨ p % 2 = 1) ⊆
      insert 2 ((Finset.Icc 1 (x / 2)).image (fun j => 2 * j + 1)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_image] at hp ⊢
    rcases hp.2 with rfl | hodd
    · exact Or.inl rfl
    · right
      refine ⟨p / 2, ⟨by omega, by omega⟩, by omega⟩
  calc ((Finset.Icc 2 x).filter (fun p => p = 2 ∨ p % 2 = 1)).card
      ≤ (insert 2 ((Finset.Icc 1 (x / 2)).image (fun j => 2 * j + 1))).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.Icc 1 (x / 2)).image (fun j => 2 * j + 1)).card + 1 :=
        Finset.card_insert_le (2 : ℕ) _
    _ ≤ (Finset.Icc 1 (x / 2)).card + 1 :=
        Nat.add_le_add_right Finset.card_image_le 1
    _ = x / 2 + 1 := by simp

lemma card_prime_le_half (x : ℕ) :
    ((Finset.Icc 2 x).filter Nat.Prime).card ≤ x / 2 + 1 := by
  refine (Finset.card_le_card ?_).trans (card_odd_le_half x)
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
  exact ⟨hp.1, hp.2.eq_two_or_odd⟩


lemma fiber_le (n p : ℕ) (hp : Nat.Prime p) (hp2 : p ^ 2 ≤ n) :
    (∑ m ∈ ((Finset.Icc 1 n).filter (fun q => IsPrimePow q ∧ ¬ Nat.Prime q)).filter
        (fun m => Nat.minFac m = p), Lam m) ≤
      ((Nat.log p n - 1 : ℕ) : ℝ) * Real.log p := by
  classical
  let M := (Finset.Icc 1 n).filter (fun q => IsPrimePow q ∧ ¬ Nat.Prime q)
  have hfib_sub : M.filter (fun m => Nat.minFac m = p) ⊆
      (Finset.Icc 2 (Nat.log p n)).image (fun k => p ^ k) := by
    intro m hm
    simp only [M, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at hm ⊢
    obtain ⟨⟨⟨_, hmn⟩, hpp, hnp⟩, hmf⟩ := hm
    obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    have hqmf : Nat.minFac (q ^ k) = q := by
      rw [Nat.pow_minFac (by omega), hq.minFac_eq]
    rw [hqmf] at hmf
    subst hmf
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      simp only [pow_one] at hnp
      exact hnp hq
    have hkle : k ≤ Nat.log q n := Nat.le_log_of_pow_le hq.one_lt hmn
    exact ⟨k, ⟨hk2, hkle⟩, rfl⟩
  have hK2 : 2 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt hp2
  calc (∑ m ∈ M.filter (fun m => Nat.minFac m = p), Lam m)
      ≤ ∑ m ∈ (Finset.Icc 2 (Nat.log p n)).image (fun k => p ^ k), Lam m :=
        Finset.sum_le_sum_of_subset_of_nonneg hfib_sub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ k ∈ Finset.Icc 2 (Nat.log p n), Lam (p ^ k) :=
        Finset.sum_image_le_of_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = ∑ _k ∈ Finset.Icc 2 (Nat.log p n), Real.log (p : ℝ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_Icc] at hk
        simp only [Lam]
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
          ArithmeticFunction.vonMangoldt_apply_prime hp]
    _ = ((Finset.Icc 2 (Nat.log p n)).card : ℝ) * Real.log (p : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((Nat.log p n - 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
        have hcard : (Finset.Icc 2 (Nat.log p n)).card = Nat.log p n - 1 := by
          rw [Nat.card_Icc]
          omega
        rw [hcard]

lemma bad_le (n : ℕ) (hn : 2 ≤ n) : bad n ≤ 2 * Real.log n * P n := by
  classical
  let bs := (Finset.Icc 1 (n - 1)).filter (fun x => ¬ (Nat.Prime x ∧ Nat.Prime (n - x)))
  have hbad : bad n = ∑ x ∈ bs, Lam x * Lam (n - x) := rfl
  let sP := bs.filter (fun x => Nat.Prime x)
  let sN := bs.filter (fun x => ¬ Nat.Prime x)
  have hsplit : (∑ x ∈ bs, Lam x * Lam (n - x)) =
      (∑ x ∈ sP, Lam x * Lam (n - x)) + (∑ x ∈ sN, Lam x * Lam (n - x)) :=
    (Finset.sum_filter_add_sum_filter_not bs (fun x => Nat.Prime x)
      (fun x => Lam x * Lam (n - x))).symm
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hnonprime : (∑ x ∈ sN, Lam x * Lam (n - x)) ≤ Real.log n * P n := by
    have hpt : (∑ x ∈ sN, Lam x * Lam (n - x)) ≤
        Real.log n * (∑ x ∈ sN, Lam x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      rw [Finset.mem_filter] at hx
      obtain ⟨hxbs, hxnp⟩ := hx
      rw [Finset.mem_filter] at hxbs
      obtain ⟨hxIcc, _⟩ := hxbs
      rw [Finset.mem_Icc] at hxIcc
      have hlog : Lam (n - x) ≤ Real.log n := by
        refine ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log ?_ ?_)
        · exact_mod_cast (by omega : 0 < n - x)
        · exact_mod_cast (by omega : n - x ≤ n)
      calc Lam x * Lam (n - x) ≤ Lam x * Real.log n :=
            mul_le_mul_of_nonneg_left hlog ArithmeticFunction.vonMangoldt_nonneg
        _ = Real.log n * Lam x := by ring
    have hsum_le : (∑ x ∈ sN, Lam x) ≤ P n := by
      have hsub : (sN.filter (fun x => Lam x ≠ 0)) ⊆ properPowers n := by
        intro x hx
        rw [Finset.mem_filter] at hx
        obtain ⟨hxN, hxlam⟩ := hx
        rw [Finset.mem_filter] at hxN
        obtain ⟨hxbs, hxnp⟩ := hxN
        rw [Finset.mem_filter] at hxbs
        obtain ⟨hxIcc, _⟩ := hxbs
        rw [Finset.mem_Icc] at hxIcc
        rw [properPowers, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hxIcc.1, by omega⟩,
          ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hxlam, hxnp⟩
      have heq : (∑ x ∈ sN, Lam x) = ∑ x ∈ sN.filter (fun x => Lam x ≠ 0), Lam x := by
        rw [← Finset.sum_filter_add_sum_filter_not sN (fun x => Lam x ≠ 0)]
        have hz : (∑ x ∈ sN.filter (fun x => ¬ (Lam x ≠ 0)), Lam x) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [Finset.mem_filter] at hx
          simpa using hx.2
        rw [hz, add_zero]
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    exact hpt.trans (mul_le_mul_of_nonneg_left hsum_le hlog_nn)
  have hprime : (∑ x ∈ sP, Lam x * Lam (n - x)) ≤ Real.log n * P n := by
    have hpt : (∑ x ∈ sP, Lam x * Lam (n - x)) ≤
        Real.log n * (∑ x ∈ sP, Lam (n - x)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      rw [Finset.mem_filter] at hx
      obtain ⟨hxbs, hxp⟩ := hx
      rw [Finset.mem_filter] at hxbs
      obtain ⟨hxIcc, _⟩ := hxbs
      rw [Finset.mem_Icc] at hxIcc
      have hle : Lam x ≤ Real.log n := by
        refine ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log ?_ ?_)
        · exact_mod_cast (by omega : 0 < x)
        · exact_mod_cast (by omega : x ≤ n)
      calc Lam x * Lam (n - x) ≤ Real.log n * Lam (n - x) :=
            mul_le_mul_of_nonneg_right hle ArithmeticFunction.vonMangoldt_nonneg
        _ = Real.log n * Lam (n - x) := rfl
    have hsum_le : (∑ x ∈ sP, Lam (n - x)) ≤ P n := by
      let t := (sP.filter (fun x => Lam (n - x) ≠ 0)).image (fun x => n - x)
      have hinj : Set.InjOn (fun x => n - x) ((sP.filter (fun x => Lam (n - x) ≠ 0)) : Set ℕ) := by
        intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_filter] at ha hb
        obtain ⟨hasP, _⟩ := ha
        obtain ⟨hbsP, _⟩ := hb
        rw [Finset.mem_filter] at hasP hbsP
        obtain ⟨habs, _⟩ := hasP
        obtain ⟨hbbs, _⟩ := hbsP
        rw [Finset.mem_filter] at habs hbbs
        obtain ⟨haIcc, _⟩ := habs
        obtain ⟨hbIcc, _⟩ := hbbs
        rw [Finset.mem_Icc] at haIcc hbIcc
        change n - a = n - b at hab
        omega
      have hsub : t ⊆ properPowers n := by
        intro y hy
        dsimp only [t] at hy
        rw [Finset.mem_image] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        rw [Finset.mem_filter] at hx
        obtain ⟨hxP, hxlam⟩ := hx
        rw [Finset.mem_filter] at hxP
        obtain ⟨hxbs, hxp⟩ := hxP
        rw [Finset.mem_filter] at hxbs
        obtain ⟨hxIcc, hbadp⟩ := hxbs
        rw [Finset.mem_Icc] at hxIcc
        have hnpx : ¬ Nat.Prime (n - x) := by
          intro h
          exact hbadp ⟨hxp, h⟩
        rw [properPowers, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩,
          ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hxlam, hnpx⟩
      have heq : (∑ x ∈ sP, Lam (n - x)) =
          ∑ x ∈ sP.filter (fun x => Lam (n - x) ≠ 0), Lam (n - x) := by
        rw [← Finset.sum_filter_add_sum_filter_not sP (fun x => Lam (n - x) ≠ 0)]
        have hz : (∑ x ∈ sP.filter (fun x => ¬ (Lam (n - x) ≠ 0)), Lam (n - x)) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [Finset.mem_filter] at hx
          simpa using hx.2
        rw [hz, add_zero]
      rw [heq]
      calc (∑ x ∈ sP.filter (fun x => Lam (n - x) ≠ 0), Lam (n - x))
          = ∑ y ∈ t, Lam y := by
              dsimp only [t]
              rw [Finset.sum_image]
              intro a ha b hb hab
              exact hinj ha hb hab
        _ ≤ P n := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    exact hpt.trans (mul_le_mul_of_nonneg_left hsum_le hlog_nn)
  rw [hbad, hsplit]
  calc (∑ x ∈ sP, Lam x * Lam (n - x)) + (∑ x ∈ sN, Lam x * Lam (n - x))
      ≤ Real.log n * P n + Real.log n * P n := add_le_add hprime hnonprime
    _ = 2 * Real.log n * P n := by ring

lemma P_le_Sbound (n : ℕ) (hn : 1 ≤ n) :
    P n ≤ Sbound n := by
  classical
  let M := (Finset.Icc 1 n).filter (fun q => IsPrimePow q ∧ ¬ Nat.Prime q)
  let B := (Finset.Icc 2 (Nat.sqrt n)).filter Nat.Prime
  have hP : P n = ∑ m ∈ M, Lam m := rfl
  have hmaps : ∀ m ∈ M, Nat.minFac m ∈ B := by
    intro m hm
    simp only [M, B, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    obtain ⟨⟨hm1, hmn⟩, hpp, hnp⟩ := hm
    obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      simp only [pow_one] at hnp
      exact hnp hq
    have hmf : Nat.minFac (q ^ k) = q := by
      rw [Nat.pow_minFac (by omega), hq.minFac_eq]
    rw [hmf]
    have hpsq : q * q ≤ n := by
      calc q * q = q ^ 2 := (sq q).symm
        _ ≤ q ^ k := Nat.pow_le_pow_right hq.pos hk2
        _ ≤ n := hmn
    have hple : q ≤ Nat.sqrt n := Nat.le_sqrt.mpr hpsq
    exact ⟨⟨hq.two_le, hple⟩, hq⟩
  rw [hP, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hsum_split :
      (∑ p ∈ B, ∑ m ∈ M.filter (fun m => Nat.minFac m = p), Lam m) =
      (∑ p ∈ B.filter (fun p => p ≤ cbrt n), ∑ m ∈ M.filter (fun m => Nat.minFac m = p), Lam m) +
      (∑ p ∈ B.filter (fun p => ¬ p ≤ cbrt n), ∑ m ∈ M.filter (fun m => Nat.minFac m = p), Lam m) := by
    exact (Finset.sum_filter_add_sum_filter_not B (fun p => p ≤ cbrt n)
      (fun p => ∑ m ∈ M.filter (fun m => Nat.minFac m = p), Lam m)).symm
  rw [hsum_split]
  have hB1 : (∑ p ∈ B.filter (fun p => p ≤ cbrt n),
      ∑ m ∈ M.filter (fun m => Nat.minFac m = p), Lam m) ≤
      (cbrt n / 2 + 1 : ℕ) * Real.log n := by
    have hcard : (B.filter (fun p => p ≤ cbrt n)).card ≤ cbrt n / 2 + 1 := by
      refine (Finset.card_le_card ?_).trans (card_prime_le_half (cbrt n))
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      obtain ⟨hpB, hp_le⟩ := hp
      rw [Finset.mem_filter] at hpB
      obtain ⟨hpIcc, hpprime⟩ := hpB
      rw [Finset.mem_Icc] at hpIcc ⊢
      exact ⟨⟨hpIcc.1, hp_le⟩, hpprime⟩
    calc (∑ p ∈ B.filter (fun p => p ≤ cbrt n),
        ∑ m ∈ M.filter (fun m => Nat.minFac m = p), Lam m)
        ≤ ∑ p ∈ B.filter (fun p => p ≤ cbrt n), Real.log n := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpB : p ∈ B := (Finset.mem_filter.mp hp).1
          have hp_le : p ≤ cbrt n := (Finset.mem_filter.mp hp).2
          rw [Finset.mem_filter] at hpB
          obtain ⟨hpIcc, hpprime⟩ := hpB
          rw [Finset.mem_Icc] at hpIcc
          have hp2 : p ^ 2 ≤ n := by
            calc p ^ 2 ≤ (Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left hpIcc.2 2
              _ = Nat.sqrt n * Nat.sqrt n := by rw [pow_two]
              _ ≤ n := Nat.sqrt_le n
          have hfib := fiber_le n p hpprime hp2
          refine hfib.trans ?_
          have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpprime.one_le)
          have hK : ((Nat.log p n - 1 : ℕ) : ℝ) ≤ (Nat.log p n : ℝ) := by
            exact_mod_cast Nat.sub_le (Nat.log p n) 1
          refine (mul_le_mul_of_nonneg_right hK hlogp_nn).trans ?_
          have hpK : p ^ Nat.log p n ≤ n := Nat.pow_log_le_self p (by omega)
          calc (Nat.log p n : ℝ) * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ Nat.log p n) := by
                rw [Real.log_pow]
            _ ≤ Real.log (n : ℝ) := by
                refine Real.log_le_log ?_ ?_
                · exact pow_pos (by exact_mod_cast hpprime.pos) _
                · exact_mod_cast hpK
      _ = (B.filter (fun p => p ≤ cbrt n)).card * Real.log n := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (cbrt n / 2 + 1 : ℕ) * Real.log n := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg (by exact_mod_cast hn))
  have hB2 : (∑ p ∈ B.filter (fun p => ¬ p ≤ cbrt n),
      ∑ m ∈ M.filter (fun m => Nat.minFac m = p), Lam m) ≤ Real.log 4 * (Nat.sqrt n : ℝ) := by
    calc (∑ p ∈ B.filter (fun p => ¬ p ≤ cbrt n),
        ∑ m ∈ M.filter (fun m => Nat.minFac m = p), Lam m)
        ≤ ∑ p ∈ B.filter (fun p => ¬ p ≤ cbrt n), Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpB : p ∈ B := (Finset.mem_filter.mp hp).1
          have hp_gt : cbrt n < p := by
            have := (Finset.mem_filter.mp hp).2
            simpa using this
          rw [Finset.mem_filter] at hpB
          obtain ⟨hpIcc, hpprime⟩ := hpB
          rw [Finset.mem_Icc] at hpIcc
          have hp2 : p ^ 2 ≤ n := by
            calc p ^ 2 ≤ (Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left hpIcc.2 2
              _ = Nat.sqrt n * Nat.sqrt n := by rw [pow_two]
              _ ≤ n := Nat.sqrt_le n
          have hK2 : 2 ≤ Nat.log p n := Nat.le_log_of_pow_le hpprime.one_lt hp2
          have hn_lt : n < p ^ 3 := by
            have hfloor : (cbrt n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
              unfold cbrt
              exact Nat.floor_le (by positivity)
            have hnext : (n : ℝ) ^ (1 / 3 : ℝ) < (cbrt n : ℝ) + 1 := by
              unfold cbrt
              exact Nat.lt_floor_add_one _
            have hp_gt_real : (cbrt n : ℝ) + 1 ≤ (p : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt hp_gt
            have hbase : (n : ℝ) ^ (1 / 3 : ℝ) < (p : ℝ) := lt_of_lt_of_le hnext hp_gt_real
            have hcube : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (n : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              norm_num
            have hp3 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) < (p : ℝ) ^ (3 : ℕ) :=
              pow_lt_pow_left₀ hbase (by positivity) (by norm_num)
            rw [hcube] at hp3
            exact_mod_cast hp3
          have hK3 : Nat.log p n < 3 := by
            rw [Nat.log_lt_iff_lt_pow hpprime.one_lt (by omega)]
            exact hn_lt
          have hKeq : Nat.log p n = 2 := by omega
          have hfib := fiber_le n p hpprime hp2
          rw [hKeq] at hfib
          simpa using hfib
      _ ≤ Chebyshev.theta (Nat.sqrt n) := by
          rw [Chebyshev.theta_eq_sum_primesLE_log]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro p hp
            rw [Finset.mem_filter] at hp
            obtain ⟨hpB, _⟩ := hp
            rw [Finset.mem_filter] at hpB
            obtain ⟨hpIcc, hpprime⟩ := hpB
            rw [Finset.mem_Icc] at hpIcc
            exact Nat.mem_primesLE.mpr ⟨hpIcc.2, hpprime⟩
          · intro p hp _
            exact Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_le (Nat.prime_of_mem_primesLE hp)))
      _ ≤ Real.log 4 * (Nat.sqrt n : ℝ) :=
          Chebyshev.theta_le_log4_mul_x (by positivity)
  calc (∑ p ∈ B.filter (fun p => p ≤ cbrt n), ∑ m ∈ M.filter (fun m => Nat.minFac m = p), Lam m) +
        (∑ p ∈ B.filter (fun p => ¬ p ≤ cbrt n), ∑ m ∈ M.filter (fun m => Nat.minFac m = p), Lam m)
      ≤ (cbrt n / 2 + 1 : ℕ) * Real.log n + Real.log 4 * (Nat.sqrt n : ℝ) := add_le_add hB1 hB2
    _ = Sbound n := rfl

lemma log_four_le : Real.log 4 ≤ (3 : ℝ) / 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 4)]
  have h1 := Real.exp_one_gt_d9
  have h2 : (Real.exp ((3 : ℝ) / 2)) ^ 2 = Real.exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h1c : (16 : ℝ) < (Real.exp 1) ^ 3 := by
    have hpow : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ (by linarith : (2.7 : ℝ) < Real.exp 1) (by norm_num) (by norm_num)
    norm_num at hpow ⊢
    linarith
  have hsq : (4 : ℝ) ^ 2 ≤ (Real.exp ((3 : ℝ) / 2)) ^ 2 := by
    rw [h2, h3]
    nlinarith [h1c]
  have hpos : 0 ≤ Real.exp ((3 : ℝ) / 2) := (Real.exp_pos _).le
  nlinarith [hsq, hpos]

lemma log_six_le : Real.log 6 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 6)]
  have h1 := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h2]
  nlinarith [h1, Real.exp_pos 1]

lemma log_le_two_rpow (n : ℕ) (hn : 50000 ≤ n) :
    Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 6) := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set u : ℝ := (n : ℝ) ^ ((1 : ℝ) / 6) with hu
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hnpos _
  have hu6 : u ^ 6 = (n : ℝ) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
    norm_num
  have hu_ge : 6 ≤ u := by
    by_contra hlt
    push Not at hlt
    have h6 : u ^ 6 < (6 : ℝ) ^ 6 := pow_lt_pow_left₀ hlt hu_pos.le (by norm_num)
    rw [hu6] at h6
    norm_num at h6
    have hnR : (50000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_u : Real.log u ≤ u / 3 := by
    have hlog6 : Real.log 6 ≤ 2 := log_six_le
    have hsplit : Real.log u = Real.log 6 + Real.log (u / 6) := by
      have h6ne : (6 : ℝ) ≠ 0 := by norm_num
      have hune : u / 6 ≠ 0 := by positivity
      have := Real.log_mul h6ne hune
      rw [mul_div_cancel₀ u h6ne] at this
      exact this
    have hlog : Real.log (u / 6) ≤ u / 6 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    linarith
  have hlog_n : Real.log (n : ℝ) = 6 * Real.log u := by
    rw [← hu6, Real.log_pow]
    norm_num
  rw [hlog_n]
  nlinarith

lemma bad_le_three_tenths (n : ℕ) (hn : 50000 < n) : bad n ≤ (3 : ℝ) / 10 * n := by
  have hn' : 50000 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hb := bad_le n hn2
  have hP := P_le_Sbound n hn1
  have hbP : bad n ≤ 2 * Real.log n * Sbound n := by
    refine hb.trans ?_
    exact mul_le_mul_of_nonneg_left hP (by positivity)
  set w : ℝ := (n : ℝ) ^ ((1 : ℝ) / 6) with hw
  have hw_pos : 0 < w := Real.rpow_pos_of_pos hnpos _
  have hw6 : w ^ 6 = (n : ℝ) := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
    norm_num
  have hw_ge : 6 ≤ w := by
    by_contra hlt
    push Not at hlt
    have h6 : w ^ 6 < (6 : ℝ) ^ 6 := pow_lt_pow_left₀ hlt hw_pos.le (by norm_num)
    rw [hw6] at h6
    norm_num at h6
    have hnR : (50000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'
    linarith
  have hw2 : w ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
    norm_num
  have hw3 : w ^ 3 = (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
    norm_num
  have hcbrt : ((cbrt n / 2 + 1 : ℕ) : ℝ) ≤ w ^ 2 / 2 + 1 := by
    have hfloor : (cbrt n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
      unfold cbrt
      exact Nat.floor_le (by positivity)
    have hdiv : ((cbrt n / 2 : ℕ) : ℝ) ≤ (cbrt n : ℝ) / 2 := Nat.cast_div_le
    have hcast : ((cbrt n / 2 + 1 : ℕ) : ℝ) = ((cbrt n / 2 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast, hw2]
    linarith
  have hsqrt : (Nat.sqrt n : ℝ) ≤ w ^ 3 := by
    have hsq : ((Nat.sqrt n : ℝ)) ^ 2 ≤ (n : ℝ) := by
      have h := Nat.sqrt_le n
      have hcast : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
      simpa [pow_two] using hcast
    have hsqrt_nn : 0 ≤ (Nat.sqrt n : ℝ) := by positivity
    have hsqrt_eq : ((Nat.sqrt n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) = (Nat.sqrt n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hsqrt_le : (Nat.sqrt n : ℝ) ≤ ((n : ℝ)) ^ ((1 : ℝ) / 2) := by
      rw [← hsqrt_eq]
      exact Real.rpow_le_rpow (by positivity) hsq (by norm_num)
    rw [hw3]
    exact hsqrt_le
  have hS : Sbound n ≤ (w ^ 2 / 2 + 1) * Real.log n + Real.log 4 * w ^ 3 := by
    unfold Sbound
    refine add_le_add ?_ ?_
    · exact mul_le_mul_of_nonneg_right hcbrt hlog_nn
    · exact mul_le_mul_of_nonneg_left hsqrt (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
  have hlogw : Real.log (n : ℝ) ≤ 2 * w := by
    simpa [hw] using log_le_two_rpow n hn'
  have hS2 : Sbound n ≤ (w ^ 2 / 2 + 1) * (2 * w) + Real.log 4 * w ^ 3 := by
    refine hS.trans ?_
    have hcoef : 0 ≤ w ^ 2 / 2 + 1 := by positivity
    have h1 : (w ^ 2 / 2 + 1) * Real.log n ≤ (w ^ 2 / 2 + 1) * (2 * w) :=
      mul_le_mul_of_nonneg_left hlogw hcoef
    linarith
  have hprod : 2 * Real.log n * Sbound n ≤
      (4 * w) * ((w ^ 2 / 2 + 1) * (2 * w) + Real.log 4 * w ^ 3) := by
    have hleft : 2 * Real.log n ≤ 4 * w := by linarith
    have hSnn : 0 ≤ Sbound n := by
      unfold Sbound
      exact add_nonneg (mul_nonneg (by positivity) hlog_nn)
        (mul_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)) (by positivity))
    exact mul_le_mul hleft hS2 hSnn (by positivity)
  have hpoly : (4 * w) * ((w ^ 2 / 2 + 1) * (2 * w) + Real.log 4 * w ^ 3) ≤ (3 : ℝ) / 10 * w ^ 6 := by
    have hlog4 : Real.log 4 ≤ (3 : ℝ) / 2 := log_four_le
    have hw2ge : (36 : ℝ) ≤ w ^ 2 := by nlinarith [hw_ge, hw_pos]
    have hpoly2 : 10 * w ^ 4 + 8 * w ^ 2 ≤ (3 : ℝ) / 10 * w ^ 6 := by
      nlinarith [hw2ge, sq_nonneg (w ^ 2 - 36)]
    have hcoef : 4 * Real.log 4 ≤ 6 := by linarith
    nlinarith [hpoly2, hcoef, sq_nonneg w]
  have hmain : 2 * Real.log n * Sbound n ≤ (3 : ℝ) / 10 * n := by
    refine hprod.trans ?_
    refine hpoly.trans ?_
    rw [hw6]
  exact hbP.trans hmain


theorem goldbach_of_count (n : ℕ) (hn : 50000 < n)
    (hT : (3 : ℝ) / 10 * n < T n) : ∃ p q, Prime p ∧ Prime q ∧ n = p + q := by
  have hbad : bad n ≤ (3 : ℝ) / 10 * n := bad_le_three_tenths n hn
  have hsplit := T_eq_good_add_bad n
  have hgood : 0 < good n := by linarith
  let s := (Finset.Icc 1 (n - 1)).filter (fun x => Nat.Prime x ∧ Nat.Prime (n - x))
  have hs : 0 < ∑ x ∈ s, Lam x * Lam (n - x) := hgood
  have hne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hs
    exact lt_irrefl 0 hs
  obtain ⟨x, hx⟩ := hne
  rw [Finset.mem_filter] at hx
  obtain ⟨hxIcc, hxp, hxq⟩ := hx
  rw [Finset.mem_Icc] at hxIcc
  exact ⟨x, n - x, Nat.prime_iff.mp hxp, Nat.prime_iff.mp hxq, by omega⟩

open MeasureTheory

-- Coefficient extraction for a finite sum, as in the ternary reduction.
theorem coefficient {ι : Type*} (s : Finset ι) (k : ι → ℤ) (w : ι → ℂ) (n : ℤ) :
    fourierCoeff (T := 1) (fun x => ∑ j ∈ s, w j * fourier (k j) x) n =
      ∑ j ∈ s, if k j = n then w j else 0 := by
  classical
  let f (j : ι) (x : AddCircle (1:ℝ)) := w j * fourier (k j) x
  have intl (j : ι) : Integrable (f j) AddCircle.haarAddCircle :=
    (continuous_const.mul (fourier (k j)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := congrFun (fourierCoeff.sum s f (fun j _ => intl j)) n
  change fourierCoeff (T := 1) (fun x => ∑ j ∈ s, f j x) n = _
  rw [show (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, f j by ext x; simp]
  rw [h, Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  dsimp only [f]
  rw [fourierCoeff.const_mul, fourierCoeff_fourier]
  by_cases he : k j=n
  · simp [he]
  · simp [he]

/-- Expand the square before extracting its coefficient, so the constraint is
an equality of natural numbers, not a congruence modulo a finite period. -/
private theorem square_coeff (s : Finset ℕ) (u : ℕ → ℂ) (n : ℕ) :
    fourierCoeff (T := 1) (fun α => (∑ a ∈ s, u a * fourier (a : ℤ) α)^2) n =
      ∑ a ∈ s, ∑ b ∈ s, if a+b = n then u a * u b else 0 := by
  let g (i : ℕ × ℕ) : ℤ := (i.1 : ℤ) + i.2
  let w (i : ℕ × ℕ) : ℂ := u i.1 * u i.2
  have expand (α : AddCircle (1 : ℝ)) :
      (∑ a ∈ s, u a * fourier (a : ℤ) α)^2 =
      ∑ i ∈ s ×ˢ s, w i * fourier (g i) α := by
    rw [pow_two, sum_mul_sum, sum_product]
    simp only [g, w, fourier_add]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  simp_rw [expand]
  rw [coefficient, sum_product]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have e : g (a,b) = n ↔ a+b = n := by dsimp [g]; omega
  simp only [w,e]

private noncomputable def S (n : ℕ) (α : AddCircle (1 : ℝ)) : ℂ :=
  ∑ k ∈ Icc 1 n, (Lam k : ℂ) * fourier (k : ℤ) α

private noncomputable def K (n : ℕ) (α : AddCircle (1 : ℝ)) : ℂ :=
  S n α ^ 2 * fourier (-(n : ℤ)) α

/-- Fourier orthogonality for the binary von Mangoldt convolution on Haar
probability measure. Both summands are positive indices: a and n-a. -/
theorem fourier_identity (n : ℕ) :
    (∫ α : AddCircle (1 : ℝ), (∑ k ∈ Icc 1 n, (vonMangoldt k : ℂ) * fourier (k : ℤ) α)^2 *
      fourier (-(n : ℤ)) α ∂AddCircle.haarAddCircle) =
      ((∑ a ∈ Icc 1 (n-1), vonMangoldt a * vonMangoldt (n-a) : ℝ) : ℂ) := by
  change (∫ α, K n α ∂AddCircle.haarAddCircle) = (T n : ℂ)
  let u := fun k : ℕ => (Lam k : ℂ)
  calc
    _ = fourierCoeff (fun α => S n α ^ 2) n :=
      integral_congr_ae (ae_of_all _ fun α => mul_comm _ _)
    _ = ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 n, if a+b = n then u a * u b else 0 :=
      square_coeff (Icc 1 n) u n
    _ = ∑ a ∈ Icc 1 (n-1), ∑ b ∈ Icc 1 n, if a+b = n then u a * u b else 0 := by
      symm
      apply sum_subset
      · intro a ha
        obtain ⟨lo,hi⟩ := mem_Icc.mp ha
        exact mem_Icc.mpr ⟨lo,by omega⟩
      · intro a ha hout
        apply sum_eq_zero
        intro b hb
        simp only [mem_Icc] at ha hout hb
        exact if_neg (by omega)
    _ = (T n : ℂ) := by
      unfold T
      push_cast
      apply sum_congr rfl
      intro a ha
      obtain ⟨alo,ahi⟩ := mem_Icc.mp ha
      have hb : n-a ∈ Icc 1 n := mem_Icc.mpr ⟨by omega,Nat.sub_le _ _⟩
      rw [sum_eq_single_of_mem (n-a) hb]
      · exact if_pos (by omega)
      · intro b _ hne
        exact if_neg (by omega)

private theorem kernel_integrable (n : ℕ) : Integrable (K n) AddCircle.haarAddCircle := by
  have hS : Continuous (S n) := continuous_finsetSum _ fun k _ =>
    continuous_const.mul (fourier (k : ℤ)).continuous
  exact ((hS.pow 2).mul (fourier (-(n : ℤ))).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

-- Quotient-circle geometry adapted from the ternary reduction R1.H1.R1.H2.R1.
/-- Lifting a rational arc through the quotient automatically includes its wrap around zero. -/
theorem lift_ball_iff (s c ε : ℝ) :
    (s : AddCircle (1:ℝ)) ∈ Metric.ball (c : AddCircle (1:ℝ)) ε ↔
      ∃ k : ℤ, c + k - ε < s ∧ s < c + k + ε := by
  rw [Metric.mem_ball, dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
  constructor
  · intro h
    use round (s-c)
    exact ⟨by linarith only [(abs_lt.mp h).1], by linarith only [(abs_lt.mp h).2]⟩
  · rintro ⟨k,lo,hi⟩
    apply (round_le (s-c) k).trans_lt
    exact abs_lt.mpr ⟨by linarith only [lo,hi], by linarith only [lo,hi]⟩

/-- Read either restricted Haar integral as an ordinary one over one period.
This allows estimates in real-coordinate form to be supplied without a
separate boundary convention at zero or at rational centers. -/
theorem lift_arc_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (M : Set (AddCircle (1:ℝ))) (hM : MeasurableSet M) (f : AddCircle (1:ℝ) → E) :
    (∫ α in M, f α ∂AddCircle.haarAddCircle) =
      ∫ t in Set.Ioc a (a+1) ∩ (((↑) : ℝ → AddCircle (1:ℝ)) ⁻¹' M), f t := by
  rw [← integral_indicator hM, AddCircle.integral_haarAddCircle]
  simp only [inv_one, one_smul]
  rw [← UnitAddCircle.integral_preimage a]
  have e : (fun t : ℝ => M.indicator f (t : AddCircle (1:ℝ))) =
      (((↑) : ℝ → AddCircle (1:ℝ)) ⁻¹' M).indicator (fun t : ℝ => f t) := by
    funext t
    by_cases h : (t : AddCircle (1:ℝ)) ∈ M <;> simp [Set.indicator, h]
  rw [e, setIntegral_indicator (hM.preimage AddCircle.measurable_mk')]

/-- A small circle ball is exactly one translated real integration interval.
Equality of the integrals includes the null endpoint, even at center zero. -/
theorem centered_arc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c ε : ℝ) (h0 : 0 ≤ ε) (hε : ε ≤ 1/2) (f : AddCircle (1:ℝ) → E) :
    (∫ α in Metric.ball (c : AddCircle (1:ℝ)) ε, f α ∂AddCircle.haarAddCircle) =
      ∫ t in -ε..ε, f ((c+t : ℝ) : AddCircle (1:ℝ)) := by
  let m := Metric.ball (c : AddCircle (1:ℝ)) ε
  have e : Set.Ioc (c-1/2) (c-1/2+1) ∩ (((↑) : ℝ → AddCircle (1:ℝ)) ⁻¹' m) = Set.Ioo (c-ε) (c+ε) := by
    ext y
    constructor
    · rintro ⟨⟨lo,hi⟩,hy⟩
      have near : |y-c| ≤ |(1:ℝ)|/2 := by rw [abs_one]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      change dist (y : AddCircle (1:ℝ)) (c : AddCircle (1:ℝ)) < ε at hy
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 near] at hy
      exact ⟨by linarith only [(abs_lt.mp hy).1], by linarith only [(abs_lt.mp hy).2]⟩
    · rintro ⟨lo,hi⟩
      refine ⟨⟨by linarith, by linarith⟩, (lift_ball_iff y c ε).2 ⟨0, ?_⟩⟩
      simpa only [Int.cast_zero, add_zero] using And.intro lo hi
  change (∫ α in m, f α ∂AddCircle.haarAddCircle) = _
  rw [lift_arc_integral (c-1/2) m Metric.isOpen_ball.measurableSet, e,
    intervalIntegral.integral_comp_add_left (fun t : ℝ => f t) c,
    show c + -ε = c-ε by ring, intervalIntegral.integral_of_le (by linarith)]
  exact setIntegral_congr_set Ioo_ae_eq_Ioc

/-- Reduced numerators in one complete period give distinct rational points.
The integer in the estimate is arbitrary, so this includes the seam of the circle. -/
theorem farey_shift (q r a b : ℕ) (hq : 0 < q) (hr : 0 < r) (ha : a < q) (hb : b < r)
    (hqa : a.Coprime q) (hrb : b.Coprime r) (hne : (q,a) ≠ (r,b)) (k : ℤ) :
    1/((q:ℝ)*r) ≤ |(a:ℝ)/q - b/r - k| := by
  have Q : (0:ℝ) < q := by exact_mod_cast hq
  have R : (0:ℝ) < r := by exact_mod_cast hr
  let m : ℤ := (a:ℤ)*r - (b:ℤ)*q - k*q*r
  have e : ((a:ℝ)/q - b/r - k)*((q:ℝ)*r) = (m:ℝ) := by
    dsimp [m]; push_cast; field_simp
  have hm : m ≠ 0 := by
    intro z
    rw [z, Int.cast_zero] at e
    have d := (mul_eq_zero.mp e).resolve_right (mul_pos Q R).ne'
    have aq : (a:ℝ)/q < 1 := (div_lt_one Q).2 (by exact_mod_cast ha)
    have br : (b:ℝ)/r < 1 := (div_lt_one R).2 (by exact_mod_cast hb)
    have a0 : (0:ℝ) ≤ a/q := by positivity
    have b0 : (0:ℝ) ≤ b/r := by positivity
    have k1 : k < 1 := by exact_mod_cast (show (k:ℝ) < 1 by linarith only [d,aq,b0])
    have km : -1 < k := by exact_mod_cast (show -(1:ℝ) < k by linarith only [d,br,a0])
    have kz : k = 0 := by omega
    have eqn : a*r=b*q := by
      dsimp [m] at z
      rw [kz,zero_mul,zero_mul,sub_zero,sub_eq_zero] at z
      exact_mod_cast z
    have qr : q ∣ r := hqa.symm.dvd_of_dvd_mul_left (show q ∣ a*r by rw [eqn]; exact dvd_mul_left _ _)
    have rq : r ∣ q := hrb.symm.dvd_of_dvd_mul_left (show r ∣ b*q by rw [← eqn]; exact dvd_mul_left _ _)
    have eqr := Nat.dvd_antisymm qr rq
    subst r
    exact hne (Prod.ext rfl (Nat.eq_of_mul_eq_mul_right hq eqn))
  apply (div_le_iff₀ (mul_pos Q R)).2
  have bound : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hm
  rwa [← e, abs_mul, abs_of_pos (mul_pos Q R)] at bound

/- Cap the logarithmic cutoff at half the integer square root. This keeps the
usual radius Q/(q n) and gives strict Farey separation even at the finite cutoff. -/
private noncomputable def cutoff (n : ℕ) : ℕ :=
  min ⌊(Real.log (n : ℝ))^2⌋₊ (n.sqrt / 2)

private def cells (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 Q) ×ˢ (range Q)).filter (fun i : ℕ × ℕ => i.2 < i.1 ∧ i.2.Coprime i.1)

private noncomputable def radius (n q : ℕ) : ℝ := (cutoff n : ℝ) / ((q : ℝ) * n)

private noncomputable def cell (n : ℕ) (i : ℕ × ℕ) : Set (AddCircle (1 : ℝ)) :=
  Metric.ball (((i.2 : ℝ) / i.1 : ℝ) : AddCircle (1 : ℝ)) (radius n i.1)

private noncomputable def major (n : ℕ) : Set (AddCircle (1 : ℝ)) :=
  ⋃ i ∈ cells (cutoff n), cell n i

private theorem cell_data {Q : ℕ} {i : ℕ × ℕ} (h : i ∈ cells Q) :
    (0 < i.1 ∧ i.1 ≤ Q) ∧ i.2 < i.1 ∧ i.2.Coprime i.1 := by
  obtain ⟨hprod,hlt,hcop⟩ := mem_filter.mp h
  exact ⟨mem_Icc.mp (mem_product.mp hprod).1,hlt,hcop⟩

private theorem twice_cutoff (n : ℕ) : 2 * cutoff n ≤ n.sqrt := by
  have h : cutoff n ≤ n.sqrt / 2 := min_le_right _ _
  omega

private theorem radius_bounds (n q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    0 ≤ radius n q ∧ radius n q ≤ 1/2 := by
  have N : (0 : ℝ) < n := by exact_mod_cast hn
  have Q : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have bound : (2 : ℝ) * cutoff n ≤ n := by
    exact_mod_cast (twice_cutoff n).trans (Nat.sqrt_le_self n)
  have den := mul_le_mul_of_nonneg_right Q N.le
  dsimp only [radius]
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity)).2
    linarith only [bound,den]

/-- The sum of two radii is strictly smaller than the Farey spacing. -/
theorem farey_budget (n q r : ℕ) (hn : 0 < n) (hq : 0 < q) (hr : 0 < r)
    (hq' : q ≤ cutoff n) (hr' : r ≤ cutoff n) :
    radius n q + radius n r < 1 / ((q : ℝ)*r) := by
  have N : (0 : ℝ) < n := by exact_mod_cast hn
  have qpos : (0 : ℝ) < q := by exact_mod_cast hq
  have rpos : (0 : ℝ) < r := by exact_mod_cast hr
  have sq : (2 * cutoff n) * (2 * cutoff n) ≤ n :=
    (Nat.mul_le_mul (twice_cutoff n) (twice_cutoff n)).trans (Nat.sqrt_le n)
  have sqR : ((2 : ℝ) * cutoff n) * (2 * cutoff n) ≤ n := by exact_mod_cast sq
  have plus : (q : ℝ) + r ≤ cutoff n + (cutoff n : ℝ) := by
    exact_mod_cast Nat.add_le_add hq' hr'
  have budget : (cutoff n : ℝ) * ((q : ℝ) + r) < n := by
    linarith only [mul_le_mul_of_nonneg_left plus (Nat.cast_nonneg (α := ℝ) (cutoff n)),sqR,N]
  calc
    _ = ((cutoff n : ℝ)*((q : ℝ)+r)/n) / ((q : ℝ)*r) := by
      unfold radius
      field_simp
      ring
    _ < _ := div_lt_div_of_pos_right ((div_lt_one N).2 budget) (mul_pos qpos rpos)

/-- Disjoint on the quotient circle itself, including the arc around zero. -/
theorem major_pairwise (n : ℕ) (hn : 0 < n) :
    Set.Pairwise (cells (cutoff n) : Set (ℕ × ℕ)) (fun i j => Disjoint (cell n i) (cell n j)) := by
  rintro ⟨q,a⟩ hp ⟨r,b⟩ hp' ne
  obtain ⟨qr,ha,hca⟩ := cell_data hp
  obtain ⟨rr,hb,hcb⟩ := cell_data hp'
  apply Metric.ball_disjoint_ball
  apply (farey_budget n q r hn qr.1 rr.1 qr.2 rr.2).le.trans
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
  exact farey_shift q r a b qr.1 rr.1 ha hb hca hcb ne _

private theorem major_measurable (n : ℕ) : MeasurableSet (major n) := by
  apply IsOpen.measurableSet
  unfold major
  repeat' (apply isOpen_iUnion; intro)
  exact Metric.isOpen_ball

/-- Disjoint union and normalized Haar measure turn the major integral into
ordinary centered Lebesgue integrals, with no factor of the period. -/
theorem major_cells (n : ℕ) (hn : 0 < n) (f : AddCircle (1 : ℝ) → ℂ)
    (hf : Integrable f AddCircle.haarAddCircle) :
    (∫ α in major n, f α ∂AddCircle.haarAddCircle) =
      ∑ i ∈ cells (cutoff n), ∫ t in -(radius n i.1)..radius n i.1,
        f ((((i.2 : ℝ)/i.1 + t) : ℝ) : AddCircle (1 : ℝ)) := by
  unfold major
  rw [integral_biUnion_finset (s := cell n) _ (fun _ _ => Metric.isOpen_ball.measurableSet)
    (major_pairwise n hn) (fun _ _ => hf.integrableOn)]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨lo,hi'⟩ := radius_bounds n i.1 hn (cell_data hi).1.1
  exact centered_arc ((i.2 : ℝ)/i.1) (radius n i.1) lo hi' f

private noncomputable def majorSum (n : ℕ) : ℂ :=
  ∑ i ∈ cells (cutoff n), ∫ t in -(radius n i.1)..radius n i.1,
    K n ((((i.2 : ℝ)/i.1 + t) : ℝ) : AddCircle (1 : ℝ))

private noncomputable def minorIntegral (n : ℕ) : ℂ :=
  ∫ α in (major n)ᶜ, K n α ∂AddCircle.haarAddCircle

/-- The minor arcs are the actual complement, not a further estimate or an
independent choice of integration domain. -/
theorem circle_dissection (n : ℕ) (hn : 0 < n) :
    (T n : ℂ) = majorSum n + minorIntegral n := by
  change (T n : ℂ) = _ + ∫ α in (major n)ᶜ, K n α ∂AddCircle.haarAddCircle
  have h : (∫ α, K n α ∂AddCircle.haarAddCircle) = (T n : ℂ) := fourier_identity n
  rw [← h, ← integral_add_compl (major_measurable n) (kernel_integrable n),
    major_cells n hn (K n) (kernel_integrable n)]
  rfl

/-- The only lower bound needed: the real part of the explicit centered sum. -/
def H1 : Prop := ∀ n : ℕ, 50000 < n → Even n →
  let Q := min ⌊(Real.log (n : ℝ))^2⌋₊ (n.sqrt / 2)
  let D := ((Icc 1 Q) ×ˢ (range Q)).filter (fun i : ℕ × ℕ => i.2 < i.1 ∧ i.2.Coprime i.1)
  let R := fun q : ℕ => (Q : ℝ) / ((q : ℝ) * n)
  let F := fun α : AddCircle (1 : ℝ) =>
    ∑ k ∈ Icc 1 n, (vonMangoldt k : ℂ) * fourier (k : ℤ) α
  let G := fun α => F α ^ 2 * fourier (-(n : ℤ)) α
  (n : ℝ) ≤ (∑ i ∈ D, ∫ t in -(R i.1)..R i.1,
    G ((((i.2 : ℝ)/i.1 + t) : ℝ) : AddCircle (1 : ℝ))).re

/-- Control the modulus of the oscillatory integral, not the integral of
the modulus: cancellation within the minor arcs is available. -/
def H2 : Prop := ∀ n : ℕ, 50000 < n → Even n →
  let Q := min ⌊(Real.log (n : ℝ))^2⌋₊ (n.sqrt / 2)
  let D := ((Icc 1 Q) ×ˢ (range Q)).filter (fun i : ℕ × ℕ => i.2 < i.1 ∧ i.2.Coprime i.1)
  let R := fun q : ℕ => (Q : ℝ) / ((q : ℝ) * n)
  let M := ⋃ i ∈ D, Metric.ball (((i.2 : ℝ)/i.1 : ℝ) : AddCircle (1 : ℝ)) (R i.1)
  let F := fun α : AddCircle (1 : ℝ) =>
    ∑ k ∈ Icc 1 n, (vonMangoldt k : ℂ) * fourier (k : ℤ) α
  let G := fun α => F α ^ 2 * fourier (-(n : ℤ)) α
  ‖∫ α in Mᶜ, G α ∂AddCircle.haarAddCircle‖ ≤ (3 : ℝ)/5 * n

/-- The two analytic budgets leave at least two fifths of n in the full
weighted count. Only three tenths can come from terms with a nonprime. -/
theorem count_lower (h1 : H1) (h2 : H2) (n : ℕ) (hn : 50000 < n) (he : Even n) :
    (2 : ℝ)/5 * n ≤ T n := by
  have A : (n : ℝ) ≤ (majorSum n).re := h1 n hn he
  have B : ‖minorIntegral n‖ ≤ (3 : ℝ)/5 * n := h2 n hn he
  have total := congrArg Complex.re (circle_dissection n (by omega))
  rw [Complex.add_re, Complex.ofReal_re] at total
  have neg := Complex.re_le_norm (-(minorIntegral n))
  rw [Complex.neg_re, norm_neg] at neg
  linarith only [A,B,total,neg]

theorem main : H1 → H2 → type_of% @GoldbachConjecture.goldbach := by
  intro h1 h2 n hn he
  by_cases hsmall : n ≤ 50000
  · exact finite_goldbach n hn he hsmall
  · have hlarge : 50000 < n := by omega
    apply goldbach_of_count n hlarge
    have positive : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    linarith only [count_lower h1 h2 n hlarge he,positive]

end OMA.R_GoldbachConjecture_goldbach_R4
