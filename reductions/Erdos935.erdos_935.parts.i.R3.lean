import FormalConjectures.ErdosProblems.«935»
import Mathlib.Algebra.Polynomial.Roots

-- Credit: @steven-khimba
/-!
# Erdős 935 (i) via a polynomial cover and a fixed-shift radical estimate

The radical estimate for squarefree polynomials suggested by the Granville–Langevin
argument can be obtained here using just integer polynomials. H1 is the abc
estimate for a fixed difference. H2 asks for a polynomial with two distinguished
fibres, supported on a polynomial of degree at most one more than its own,
containing any prescribed finite set of integers.

Apply H2 to 0, -1, ..., -l. Remove these l+1 roots from the auxiliary
polynomial. The remaining factor costs at most D-l degrees, where D is
the degree of P. H1 applied to P(n) then bounds the radical of the block
from below with exponent arbitrarily close to l. Finally Q₂(M) rad(M)² ≤ M².
-/

open Filter Polynomial Finset
namespace OMA.R_Erdos935_erdos_935_parts_i_R3

/-- A fixed nonzero difference, with the constant allowed to depend on it. -/
def H1 : Prop :=
  ∀ k : ℤ, k ≠ 0 → ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧
    ∀ z : ℤ, k.natAbs < z → (z : ℝ) ≤
      K * ((∏ p ∈ (z * (z-k)).natAbs.primeFactors, p : ℕ) : ℝ) ^ (1+δ)

/-- A polynomial cover with a degree budget for the two fibres. -/
def H2 : Prop :=
  ∀ A : Finset ℤ, ∃ (P U : ℤ[X]) (k : ℤ) (m : ℕ),
    k ≠ 0 ∧ P.leadingCoeff > 0 ∧ 0 < P.natDegree ∧ U ≠ 0 ∧
    U.natDegree ≤ P.natDegree + 1 ∧ P * (P - C k) ∣ U^m ∧
    ∀ a ∈ A, (X - C a) ∣ U

/- Extract the marked linear factors, each once, from the covering polynomial. -/
namespace E935
open Polynomial Finset

private theorem remove_linear (l : ℕ) (U : ℤ[X]) (hu : U ≠ 0)
    (h : ∀ i : ℕ, i < l → eval (-(i : ℤ)) U = 0) :
    ∃ T : ℤ[X], T ≠ 0 ∧ U = (∏ i ∈ range l, (X + C (i : ℤ))) * T ∧
      U.natDegree = l + T.natDegree := by
  induction l generalizing U with
  | zero => exact ⟨U,hu,by simp,by simp⟩
  | succ l ih =>
    obtain ⟨V,hV⟩ := dvd_iff_isRoot.mpr (show IsRoot U (-(l : ℤ)) from h l (by omega))
    rw [map_neg, sub_neg_eq_add] at hV
    have hv : V ≠ 0 := by intro e; simp [e] at hV; exact hu hV
    have hl : ∀ i : ℕ, i < l → eval (-(i : ℤ)) V = 0 := by
      intro i hi
      have hh := h i (by omega)
      rw [hV,eval_mul,eval_add,eval_X,eval_C] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by omega)
    obtain ⟨T,ht,he,hd⟩ := ih V hv hl
    have hx : (X + C (l : ℤ)) ≠ 0 := by
      intro e; rw [e, zero_mul] at hV; exact hu hV
    refine ⟨T,ht,?_,?_⟩
    · rw [hV,he,prod_range_succ]; ring
    · rw [hV, natDegree_mul hx hv, natDegree_X_add_C, hd]; omega

theorem extract_certificate
    (cover : ∀ A : Finset ℤ, ∃ (P U : ℤ[X]) (k : ℤ) (m : ℕ),
      k ≠ 0 ∧ P.leadingCoeff > 0 ∧ 0 < P.natDegree ∧ U ≠ 0 ∧
      U.natDegree ≤ P.natDegree + 1 ∧ P * (P - C k) ∣ U^m ∧
      ∀ a ∈ A, (X - C a) ∣ U)
    (l : ℕ) : ∃ (P T : ℤ[X]) (k : ℤ) (m : ℕ), T ≠ 0 ∧ k ≠ 0 ∧
      P.leadingCoeff > 0 ∧ 0 < P.natDegree ∧ T.natDegree + l ≤ P.natDegree ∧
      P * (P - C k) ∣ ((∏ i ∈ range (l+1), (X + C (i : ℤ))) * T)^m := by
  obtain ⟨P,U,k,m,hk,hp,hd,hu,hdg,hdiv,hr⟩ := cover ((range (l+1)).image (fun i : ℕ => -(i : ℤ)))
  have he : ∀ i : ℕ, i < l+1 → eval (-(i : ℤ)) U = 0 := fun i hi =>
    dvd_iff_isRoot.mp (hr _ (mem_image_of_mem _ (mem_range.mpr hi)))
  obtain ⟨T,ht,heq,hdeg⟩ := remove_linear (l+1) U hu he
  exact ⟨P,T,k,m,ht,hk,hp,hd,by omega,by rw [← heq]; exact hdiv⟩
end E935

/- Evaluating a polynomial certificate for a consecutive interval. -/
open Polynomial Filter Finset

namespace E935

private theorem partial_bound (P : ℤ[X]) (d n : ℕ) (hn : 1 ≤ n) :
    |∑ i ∈ range (d+1), P.coeff i * (n : ℤ)^i| ≤
      (∑ i ∈ range (d+1), |P.coeff i|) * (n : ℤ)^d := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul, abs_pow, abs_of_nonneg (Int.natCast_nonneg n)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hn)
    (Nat.le_of_lt_succ (mem_range.mp hi))) (abs_nonneg _)

private theorem lower_bound (P : ℤ[X]) (hp : 0 < P.leadingCoeff)
    (hd : 0 < P.natDegree) (k : ℤ) :
    ∀ᶠ n : ℕ in atTop, (k.natAbs : ℤ) < P.eval (n : ℤ) ∧
      (n : ℝ)^P.natDegree ≤ 2 * ((P.eval (n : ℤ) : ℤ) : ℝ) := by
  let d := P.natDegree - 1
  have he : P.natDegree = d + 1 := by omega
  let S := ∑ i ∈ range (d+1), |P.coeff i|
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℤ)).eventually (eventually_ge_atTop (2*S)),
    eventually_gt_atTop (2*k.natAbs)] with n hn hS hk
  have h1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have lead : 1 ≤ P.coeff (d+1) := by
    rw [← he]; exact hp
  have hle : (n : ℤ)^P.natDegree ≤ 2 * P.eval (n : ℤ) := by
    rw [eval_eq_sum_range, he, sum_range_succ]
    have h := (abs_le.mp (partial_bound P d n hn)).1
    change -(S * (n : ℤ)^d) ≤ _ at h
    have hu := mul_le_mul_of_nonneg_right hS (show 0 ≤ (n : ℤ)^d by positivity)
    have hv := mul_le_mul_of_nonneg_right lead (show 0 ≤ (n : ℤ)^(d+1) by positivity)
    rw [pow_succ] at hv ⊢
    linarith
  constructor
  · have hh := pow_le_pow_right₀ h1 hd
    rw [pow_one] at hh
    omega
  · exact_mod_cast hle

private theorem upper_bound (T : ℤ[X]) (ht : T ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      T.eval (n : ℤ) ≠ 0 ∧ ((T.eval (n : ℤ)).natAbs : ℝ) ≤ B * (n : ℝ)^T.natDegree := by
  let S := ∑ i ∈ range (T.natDegree+1), |T.coeff i|
  have hs : 0 ≤ S := sum_nonneg fun i _ => abs_nonneg _
  refine ⟨((S+1 : ℤ) : ℝ), by exact_mod_cast (show 0 < S+1 by omega), ?_⟩
  have hf := (finite_setOfPred_isRoot ht).eventually_cofinite_notMem
  have hh : ∀ᶠ z : ℤ in atTop, T.eval z ≠ 0 := hf.filter_mono atTop_le_cofinite
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually hh] with n hn h
  refine ⟨h, ?_⟩
  have hv : ((T.eval (n : ℤ)).natAbs : ℤ) ≤ (S+1) * (n : ℤ)^T.natDegree := by
    rw [Int.natCast_natAbs, eval_eq_sum_range]
    exact (partial_bound _ _ _ hn).trans
      (mul_le_mul_of_nonneg_right (show S ≤ S + 1 by omega) (by positivity))
  have hv' := (Int.cast_le (R := ℝ)).mpr hv
  simp only [Int.cast_natCast, Int.cast_mul, Int.cast_pow] at hv'
  exact hv'

private theorem rad_transfer {x a b m : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : x ∣ (a*b)^m) :
    (∏ p ∈ x.primeFactors, p) ≤ (∏ p ∈ a.primeFactors, p) * b := by
  have hab := mul_ne_zero ha hb
  have hsub : x.primeFactors ⊆ a.primeFactors ∪ b.primeFactors := by
    have hm := Nat.primeFactors_mono hd (pow_ne_zero m hab)
    by_cases h : m = 0
    · simp [h] at hm
      rcases hm with rfl | rfl <;> simp
    rw [Nat.primeFactors_pow _ h, Nat.primeFactors_mul ha hb] at hm
    exact hm
  have hpos : 0 < (∏ p ∈ a.primeFactors, p) * b :=
    mul_pos (prod_pos fun _ h => Nat.pos_of_mem_primeFactors h) (Nat.pos_of_ne_zero hb)
  refine Nat.le_of_dvd hpos ((prod_dvd_prod_of_subset _ _ id hsub).trans ?_)
  refine dvd_trans ?_ (mul_dvd_mul_left _ (Nat.prod_primeFactors_dvd b))
  rw [← prod_union_inter]
  exact dvd_mul_right _ _

private theorem eval_interval (n l : ℕ) :
    eval (n : ℤ) (∏ i ∈ range (l+1), (X + C (i : ℤ))) =
      ((∏ m ∈ Icc n (n+l), m : ℕ) : ℤ) := by
  rw [eval_prod, Nat.cast_prod]
  refine prod_bij (fun i _ => n+i) ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_range] at hi; rw [mem_Icc]; omega
  · intros; omega
  · intro b hb; rw [mem_Icc] at hb; exact ⟨b-n, mem_range.mpr (by omega), by omega⟩
  · intros; simp

end E935

namespace E935

theorem transfer (l : ℕ) (P T : ℤ[X]) (k : ℤ) (m : ℕ) (ht : T ≠ 0)
    (hp : P.leadingCoeff > 0) (hd : 0 < P.natDegree)
    (hdiv : P * (P - C k) ∣ ((∏ i ∈ range (l+1), (X + C (i : ℤ))) * T)^m)
    (δ : ℝ) (hdlt : 0 < δ)
    (hshift : ∃ K : ℝ, 0 < K ∧ ∀ z : ℤ, k.natAbs < z → (z : ℝ) ≤
      K * ((∏ p ∈ (z * (z-k)).natAbs.primeFactors, p : ℕ) : ℝ) ^ (1+δ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ)^P.natDegree ≤ K *
      (((∏ p ∈ (∏ j ∈ Icc n (n+l), j).primeFactors, p : ℕ) : ℝ) *
      (n : ℝ)^T.natDegree) ^ (1+δ) := by
  obtain ⟨B,hB,hT⟩ := upper_bound T ht
  obtain ⟨K,hK,hs⟩ := hshift
  refine ⟨2 * K * B^(1+δ), by positivity, ?_⟩
  filter_upwards [lower_bound P hp hd k, hT, eventually_gt_atTop 0] with n hn htn hn0
  let z := P.eval (n : ℤ)
  let a := ∏ j ∈ Icc n (n+l), j
  let b := (T.eval (n : ℤ)).natAbs
  have ha : 0 < a := prod_pos fun j hj => hn0.trans_le (mem_Icc.mp hj).1
  have hb : b ≠ 0 := Int.natAbs_ne_zero.mpr htn.1
  have hdv : (z * (z-k)).natAbs ∣ (a*b)^m := by
    obtain ⟨q,hq⟩ := hdiv
    have hh := congrArg (eval (n : ℤ)) hq
    rw [eval_pow, eval_mul, eval_interval, eval_mul, eval_mul, eval_sub, eval_C] at hh
    have hi := congrArg Int.natAbs hh
    rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul] at hi
    exact ⟨_, hi⟩
  let r := (∏ p ∈ a.primeFactors, p : ℕ)
  let s := (∏ p ∈ (z * (z-k)).natAbs.primeFactors, p : ℕ)
  have he : (s : ℝ) ≤ (r : ℝ) * (b : ℝ) := by
    exact_mod_cast (rad_transfer ha.ne' hb hdv)
  have hr : (s : ℝ) ≤ B * (r * (n : ℝ)^T.natDegree) := by
    refine (he.trans (mul_le_mul_of_nonneg_left htn.2 (by positivity))).trans_eq ?_
    ring
  calc
    _ ≤ 2 * (z : ℝ) := hn.2
    _ ≤ 2 * (K * (s : ℝ)^(1+δ)) := by gcongr; exact hs z hn.1
    _ ≤ 2 * (K * (B * (r * (n : ℝ)^T.natDegree))^(1+δ)) := by
      gcongr
    _ = 2 * K * B^(1+δ) * (r * (n : ℝ)^T.natDegree)^(1+δ) := by
      rw [Real.mul_rpow hB.le (by positivity)]
      ring
end E935

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e123e2b36501ac044cc3c7a538c70b62c26bad82/proofs/Erdos935.erdos_935.parts.iii.R1.H2.R1.H2.R1.H2.lean
section
-- P. Erdős (1976), Problems and results on number theoretic properties of consecutive integers
-- and related questions, pp. 25–44. https://www.erdosproblems.com/935
-- Erdős 935(iii), reduction by tox5tox5. Mathlib's Nat factorization API
-- (Stuart Presnell and contributors) lets us compare the exponents prime by prime.
private theorem qr_bound : ∀ m : ℕ, 0 < m →
    Erdos367.B 2 m * (∏ p ∈ m.primeFactors, p) ^ 2 ≤ m ^ 2 := by
  intro m hm
  unfold Erdos367.B
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hm.ne']
  rw [Nat.support_factorization, Finset.prod_filter, ← Finset.prod_pow,
      ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod' fun p hp => ?_
  have h := (Nat.prime_of_mem_primeFactors hp).pos
  have he : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  rw [← pow_mul]
  split_ifs
  · rw [← pow_add]
    exact Nat.pow_le_pow_right h (by omega)
  · rw [one_mul]
    exact Nat.pow_le_pow_right h (by omega)
end

open Filter
open scoped BigOperators

namespace E935

private lemma interval_product_le (l n : ℕ) (hn : l ≤ n) :
    ∏ m ∈ Finset.Icc n (n + l), m ≤ (2 * n) ^ (l + 1) := by
  calc
    ∏ m ∈ Finset.Icc n (n + l), m ≤ ∏ _m ∈ Finset.Icc n (n + l), (2 * n) := by
      gcongr with m hm
      have hm' := (Finset.mem_Icc.mp hm).2
      omega
    _ = (2 * n) ^ (l + 1) := by
      rw [Finset.prod_const, Nat.card_Icc]
      congr 1
      omega

theorem finish (l D t : ℕ) (hl : 1 ≤ l) (ht : t + l ≤ D)
    (h : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      (n : ℝ)^D ≤ K * (((∏ p ∈ (∏ m ∈ Finset.Icc n (n+l), m).primeFactors,
        p : ℕ) : ℝ) * (n : ℝ)^t) ^ (1+δ))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + l), m) : ℕ) : ℝ) <
        (n : ℝ) ^ (2 + ε) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ((t : ℝ) + l) / ε)
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  have hgap : 2 * ((t : ℝ) + l) < ε * (N + 1) := by
    apply (div_lt_iff₀ he).mp at hN
    linarith
  obtain ⟨K, hK, hABC⟩ := h (1 / (N + 1 : ℝ)) (by positivity)
  let A : ℕ := 2 * ((l + 1) * (N + 2))
  let C : ℝ := K ^ (2 * (N + 1)) * 2 ^ A
  let g : ℝ := ε * (N + 2) - 2 * ((t : ℝ) + l)
  have hg : 0 < g := by
    dsimp [g]
    have : ε * (N + 1) < ε * (N + 2) := by
      gcongr
      norm_num
    linarith
  have hC : 0 < C := by dsimp [C]; positivity
  let cutoff : ℕ := ⌈C ^ (1 / g)⌉₊ + 1
  filter_upwards [hABC, eventually_ge_atTop (max (max l 1) cutoff)] with n habc hn
  have hnbase : max l 1 ≤ n := le_trans (le_max_left _ _) hn
  have hncut : cutoff ≤ n := le_trans (le_max_right _ _) hn
  have hnl : l ≤ n := le_trans (le_max_left _ _) hnbase
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hnbase
  have hroot : C ^ (1 / g) < (n : ℝ) := by
    have hceil : C ^ (1 / g) ≤ (⌈C ^ (1 / g)⌉₊ : ℝ) := Nat.le_ceil _
    have hcast : ((⌈C ^ (1 / g)⌉₊ : ℕ) : ℝ) < n := by
      exact_mod_cast (show ⌈C ^ (1 / g)⌉₊ < n by
        dsimp [cutoff] at hncut
        omega)
    exact hceil.trans_lt hcast
  have hCn : C < (n : ℝ) ^ g := by
    have hp := Real.rpow_lt_rpow (by positivity : 0 ≤ C ^ (1 / g)) hroot hg
    calc
      C = (C ^ (1 / g)) ^ g := by
        rw [← Real.rpow_mul hC.le]
        congr 1
        field_simp
        rw [Real.rpow_one]
      _ < (n : ℝ) ^ g := hp
  set M : ℕ := ∏ m ∈ Finset.Icc n (n + l), m with hM
  set R : ℕ := ∏ p ∈ M.primeFactors, p with hR
  set Q : ℕ := Erdos367.B 2 M with hQ
  have hM0 : 0 < M := by
    rw [hM]
    exact Finset.prod_pos fun m hm => lt_of_lt_of_le (by omega) (Finset.mem_Icc.mp hm).1
  have hR0 : 0 < R := by
    rw [hR]
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hQR : Q * R ^ 2 ≤ M ^ 2 := by
    rw [hQ, hR]
    exact qr_bound M hM0
  have hMle : M ≤ (2 * n) ^ (l + 1) := by
    rw [hM]
    exact interval_product_le l n hnl
  change (n : ℝ)^D ≤ K * (((R : ℕ) : ℝ) * (n : ℝ)^t) ^
    (1 + 1 / ((N : ℝ) + 1)) at habc
  have hrbase : 0 ≤ (R : ℝ) * (n : ℝ)^t := by positivity
  have hrpow :
      ((((R : ℕ) : ℝ) * (n : ℝ)^t) ^ (1 + 1 / ((N : ℝ) + 1))) ^ (N + 1) =
        (((R : ℕ) : ℝ) * (n : ℝ)^t) ^ (N + 2) := by
    have hexp : (1 + 1 / ((N : ℝ) + 1)) * ((N + 1 : ℕ) : ℝ) = ((N + 2 : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrbase]
    rw [hexp, Real.rpow_natCast]
  have habcpow :
      (n : ℝ) ^ (D * (N + 1)) ≤
        K ^ (N + 1) * (((R : ℕ) : ℝ) * (n : ℝ)^t) ^ (N + 2) := by
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ)^D) habc (N + 1)
    rw [mul_pow, hrpow] at hp
    rwa [← pow_mul] at hp
  have hQRr : (Q : ℝ) * (R : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by exact_mod_cast hQR
  have hQRpow :
      (Q : ℝ) ^ (N + 2) * (R : ℝ) ^ (2 * (N + 2)) ≤
        (M : ℝ) ^ (2 * (N + 2)) := by
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (Q : ℝ) * (R : ℝ)^2) hQRr (N + 2)
    calc
      (Q : ℝ) ^ (N + 2) * (R : ℝ) ^ (2 * (N + 2)) =
          ((Q : ℝ) * (R : ℝ)^2) ^ (N + 2) := by
            rw [mul_pow, ← pow_mul]
      _ ≤ ((M : ℝ)^2) ^ (N + 2) := hp
      _ = (M : ℝ) ^ (2 * (N + 2)) := by rw [pow_mul]
  have habc2 :
      (n : ℝ) ^ (2 * (D * (N + 1))) ≤
        K ^ (2 * (N + 1)) * (R : ℝ) ^ (2 * (N + 2)) *
          (n : ℝ) ^ (2 * (t * (N + 2))) := by
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ) ^ (D * (N + 1))) habcpow 2
    calc
      (n : ℝ) ^ (2 * (D * (N + 1))) = ((n : ℝ) ^ (D * (N + 1)))^2 := by
        rw [mul_comm 2, pow_mul]
      _ ≤ (K ^ (N + 1) * (((R : ℕ) : ℝ) * (n : ℝ)^t) ^ (N + 2))^2 := hp
      _ = K ^ (2 * (N + 1)) * (R : ℝ) ^ (2 * (N + 2)) *
          (n : ℝ) ^ (2 * (t * (N + 2))) := by
        simp only [mul_pow, pow_mul]
        ring
  have hcombo :
      (Q : ℝ) ^ (N + 2) * (n : ℝ) ^ (2 * (D * (N + 1))) ≤
        K ^ (2 * (N + 1)) * (M : ℝ) ^ (2 * (N + 2)) *
          (n : ℝ) ^ (2 * (t * (N + 2))) := by
    calc
      (Q : ℝ) ^ (N + 2) * (n : ℝ) ^ (2 * (D * (N + 1))) ≤
          (Q : ℝ) ^ (N + 2) *
            (K ^ (2 * (N + 1)) * (R : ℝ) ^ (2 * (N + 2)) *
              (n : ℝ) ^ (2 * (t * (N + 2)))) := by gcongr
      _ = K ^ (2 * (N + 1)) *
          ((Q : ℝ) ^ (N + 2) * (R : ℝ) ^ (2 * (N + 2))) *
            (n : ℝ) ^ (2 * (t * (N + 2))) := by ring
      _ ≤ K ^ (2 * (N + 1)) * (M : ℝ) ^ (2 * (N + 2)) *
          (n : ℝ) ^ (2 * (t * (N + 2))) := by gcongr
  have hMler : (M : ℝ) ≤ (2 * (n : ℝ)) ^ (l + 1) := by
    exact_mod_cast hMle
  have htwo :
      (((2 : ℝ) * n) ^ (l + 1)) ^ (2 * (N + 2)) =
        2 ^ A * (n : ℝ) ^ A := by
    have hexp : (l + 1) * (2 * (N + 2)) = A := by
      dsimp [A]
      ring
    rw [← pow_mul, hexp, mul_pow]
  have hcombobound :
      (Q : ℝ) ^ (N + 2) * (n : ℝ) ^ (2 * (D * (N + 1))) ≤
        C * (n : ℝ) ^ (A + 2 * (t * (N + 2))) := by
    calc
      (Q : ℝ) ^ (N + 2) * (n : ℝ) ^ (2 * (D * (N + 1))) ≤
          K ^ (2 * (N + 1)) * (M : ℝ) ^ (2 * (N + 2)) *
            (n : ℝ) ^ (2 * (t * (N + 2))) := hcombo
      _ ≤ K ^ (2 * (N + 1)) *
          (((2 : ℝ) * n) ^ (l + 1)) ^ (2 * (N + 2)) *
            (n : ℝ) ^ (2 * (t * (N + 2))) := by gcongr
      _ = C * (n : ℝ) ^ (A + 2 * (t * (N + 2))) := by
        rw [htwo, pow_add]
        dsimp [C]
        ring
  change (Q : ℝ) < (n : ℝ) ^ (2 + ε)
  by_contra hc
  push Not at hc
  have hcpow :
      (n : ℝ) ^ ((2 + ε) * (N + 2 : ℝ)) ≤ (Q : ℝ) ^ (N + 2) := by
    have hxpow : 0 ≤ (n : ℝ) ^ (2 + ε) := Real.rpow_nonneg (by positivity) _
    have hp := pow_le_pow_left₀ hxpow hc (N + 2)
    calc
      (n : ℝ) ^ ((2 + ε) * (N + 2 : ℝ)) =
          ((n : ℝ) ^ (2 + ε)) ^ (N + 2) := by
            simpa using Real.rpow_mul_natCast (show 0 ≤ (n : ℝ) by positivity) (2 + ε) (N + 2)
      _ ≤ (Q : ℝ) ^ (N + 2) := hp
  have hlower :
      (n : ℝ) ^ ((2 + ε) * (N + 2 : ℝ) + (2 * (D * (N + 1)) : ℕ)) ≤
        (Q : ℝ) ^ (N + 2) * (n : ℝ) ^ (2 * (D * (N + 1))) := by
    rw [Real.rpow_add (by positivity), Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right hcpow (by positivity)
  have hexp :
      ((A + 2 * (t * (N + 2)) : ℕ) : ℝ) + g ≤
        (2 + ε) * (N + 2 : ℝ) + (2 * (D * (N + 1)) : ℕ) := by
    have ht' : (t : ℝ) + l ≤ D := by exact_mod_cast ht
    dsimp [A, g]
    push_cast
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ D - (t + l) by linarith)
      (show (0 : ℝ) ≤ N + 1 by positivity)]
  have hbase : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hpower :
      (n : ℝ) ^ (((A + 2 * (t * (N + 2)) : ℕ) : ℝ) + g) ≤
        (n : ℝ) ^ ((2 + ε) * (N + 2 : ℝ) + (2 * (D * (N + 1)) : ℕ)) :=
    Real.rpow_le_rpow_of_exponent_le hbase hexp
  have hbad :
      (n : ℝ) ^ (A + 2 * (t * (N + 2))) * (n : ℝ) ^ g ≤
        C * (n : ℝ) ^ (A + 2 * (t * (N + 2))) := by
    calc
      (n : ℝ) ^ (A + 2 * (t * (N + 2))) * (n : ℝ) ^ g =
          (n : ℝ) ^ (((A + 2 * (t * (N + 2)) : ℕ) : ℝ) + g) := by
            rw [Real.rpow_add (by positivity), Real.rpow_natCast]
      _ ≤ (n : ℝ) ^ ((2 + ε) * (N + 2 : ℝ) + (2 * (D * (N + 1)) : ℕ)) := hpower
      _ ≤ (Q : ℝ) ^ (N + 2) * (n : ℝ) ^ (2 * (D * (N + 1))) := hlower
      _ ≤ C * (n : ℝ) ^ (A + 2 * (t * (N + 2))) := hcombobound
  have hcancel : (n : ℝ) ^ g ≤ C := by
    have hfac : 0 < (n : ℝ) ^ (A + 2 * (t * (N + 2))) := by positivity
    apply (mul_le_mul_iff_left₀ hfac).mp
    simpa [mul_comm] using hbad
  exact (not_le_of_gt hCn) hcancel

end E935


theorem main : H1 → H2 → type_of% @Erdos935.erdos_935.parts.i := by
  intro hshift hcover ε he l hl
  obtain ⟨P,T,k,m,ht,hk,hp,hd,hdeg,hdiv⟩ :=
    E935.extract_certificate hcover l
  exact E935.finish l P.natDegree T.natDegree hl hdeg (fun δ hδ =>
    E935.transfer l P T k m ht hp hd hdiv δ hδ (hshift k hk δ hδ)) ε he

end OMA.R_Erdos935_erdos_935_parts_i_R3
