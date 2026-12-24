import OMAStatements.S_arxiv_2211_16302
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_2211_16302 PowerSeries

variable {A : Type} [CommRing A] [Algebra ℚ A]

theorem part1 (D : Derivation ℚ A A) (φ u : A) (h : D u = D φ * u) (i : ℕ) :
    D^[i] u = expDerivSeq D φ i * u := by
  induction i with
  | zero => simp [expDerivSeq]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, D.leibniz, h]
    simp only [expDerivSeq, smul_eq_mul]
    ring

theorem low (f g : HahnSeries ℤ A) (p q : ℤ) (hf : ∀ k < p, f.coeff k = 0)
    (hg : ∀ k < q, g.coeff k = 0) :
    (∀ k < p + q, (f * g).coeff k = 0) ∧ (f * g).coeff (p + q) = f.coeff p * g.coeff q ∧
    (f * g).coeff (p + q + 1) = f.coeff p * g.coeff (q+1) + f.coeff (p+1) * g.coeff q := by
  have key : ∀ (n : ℤ) (s : Finset (ℤ × ℤ)), (∀ x ∈ s, x.1 + x.2 = n) →
      (∀ x : ℤ × ℤ, x.1 + x.2 = n → p ≤ x.1 → q ≤ x.2 → x ∈ s) →
      (f * g).coeff n = ∑ x ∈ s, f.coeff x.1 * g.coeff x.2 := by
    intro n s hs hs'
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_congr_of_eq_on_inter
    · intro x hx hn
      rw [Finset.mem_antidiagonal] at hx
      refine absurd (hs' x hx.2.2 ?_ ?_) hn
      · exact not_lt.1 fun h => hx.1 (hf _ h)
      · exact not_lt.1 fun h => hx.2.1 (hg _ h)
    · intro x hx hn
      by_contra h
      apply hn
      rw [Finset.mem_antidiagonal]
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h, hs x hx⟩
    · intros; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [key k ∅ (by simp) (fun x h1 h2 h3 => by omega), Finset.sum_empty]
  · rw [key (p+q) {(p, q)} (by simp) (fun x h1 h2 h3 => by
      rw [Finset.mem_singleton, Prod.ext_iff]; dsimp only; omega), Finset.sum_singleton]
  · rw [key (p+q+1) {(p, q+1), (p+1, q)} (by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> dsimp only <;> omega) (fun x h1 h2 h3 => by
      rw [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.ext_iff]; dsimp only; omega),
      Finset.sum_pair (by rw [Ne, Prod.ext_iff]; dsimp only; omega)]

theorem asym (D : Derivation ℚ A A) (φ : HahnSeries ℤ A) (h : ∀ k : ℤ, k < -1 → φ.coeff k = 0) (i : ℕ) :
    (∀ k : ℤ, k < -(i : ℤ) → (expDerivSeq (extDerivFun D) φ i).coeff k = 0) ∧
    (expDerivSeq (extDerivFun D) φ i).coeff (-(i : ℤ)) = (D (φ.coeff (-1))) ^ i ∧
    (expDerivSeq (extDerivFun D) φ i).coeff (-(i : ℤ) + 1) =
      (i : A) * ((D (φ.coeff (-1))) ^ (i - 1) * D (φ.coeff 0)) +
      (i.choose 2 : A) * ((D (φ.coeff (-1))) ^ (i - 2) * (D (D (φ.coeff (-1))))) := by
  induction i with
  | zero =>
    refine ⟨fun k hk => ?_, ?_, ?_⟩
    · have : k ≠ 0 := by omega
      simp [expDerivSeq, this]
    · simp [expDerivSeq]
    · simp [expDerivSeq]
  | succ i ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have hψ : ∀ k : ℤ, k < -1 → (extDerivFun D φ).coeff k = 0 := fun k hk => by
      change D (φ.coeff k) = 0
      rw [h k hk, map_zero]
    obtain ⟨l0, l1, l2⟩ := low (extDerivFun D φ) _ (-1) (-(i:ℤ)) hψ h0
    have e1 : (-((i+1 : ℕ) : ℤ)) = -1 + -(i:ℤ) := by push_cast; ring
    have hc : ∀ k, (expDerivSeq (extDerivFun D) φ (i+1)).coeff k =
        D ((expDerivSeq (extDerivFun D) φ i).coeff k) +
        (extDerivFun D φ * expDerivSeq (extDerivFun D) φ i).coeff k := fun k => rfl
    refine ⟨fun k hk => ?_, ?_, ?_⟩
    · rw [hc, h0 k (by omega), l0 k (by omega), map_zero, add_zero]
    · rw [hc, h0 _ (by omega), map_zero, zero_add, e1, l1]
      change D (φ.coeff (-1)) * _ = _
      rw [h1, pow_succ']
    · rw [hc, e1, l2]
      have e2 : -1 + -(i:ℤ) + 1 = -(i:ℤ) := by ring
      have e3 : (-1 : ℤ) + 1 = 0 := by ring
      rw [e2, e3, h1, h2]
      change _ + (D (φ.coeff (-1)) * _ + D (φ.coeff 0) * _) = _
      rw [D.leibniz_pow, Nat.choose_succ_succ', Nat.choose_one_right]
      simp only [smul_eq_mul, nsmul_eq_mul]
      rcases i with _ | _ | i
      · simp
      · simp [Nat.choose]; ring
      · simp only [Nat.add_sub_cancel, show i + 1 + 1 - 1 = i + 1 by omega,
          show i + 1 + 1 + 1 - 2 = i + 1 by omega, show i + 1 + 1 + 1 - 1 = i + 2 by omega,
          show i + 1 + 1 - 2 = i by omega]
        push_cast
        ring

noncomputable def E (D : Derivation ℚ A A) (f : A⟦X⟧) : A⟦X⟧ := PowerSeries.mk fun n => D (coeff n f)

theorem faa (D : Derivation ℚ A A) (φ : A) (n : ℕ) :
    expDerivSeq D φ n = faaDiBruno D φ n := by
  classical
  let q : ℕ → A := fun n => algebraMap ℚ A ((n.factorial : ℚ)⁻¹)
  let f : A⟦X⟧ := PowerSeries.mk fun n => if n = 0 then 0 else q n * D^[n] φ
  let G : ℕ → A := fun n => ∑ k ∈ Finset.range (n+1), q k * coeff n (f ^ k)
  have hf0 : constantCoeff f = 0 := by
    simp [f, ← coeff_zero_eq_constantCoeff_apply]
  have hvan : ∀ n k, n < k → coeff n (f ^ k) = 0 := by
    intro n k hk
    have : (X : A⟦X⟧) ^ k ∣ f ^ k := pow_dvd_pow_of_dvd (X_dvd_iff.2 hf0) k
    exact X_pow_dvd_iff.1 this n hk
  have hG : ∀ n N, n ≤ N → G n = ∑ k ∈ Finset.range (N+1), q k * coeff n (f ^ k) := by
    intro n N h
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ hk
    rw [Finset.mem_range] at hk
    rw [hvan n k (by omega), mul_zero]
  have hq : ∀ n, q (n+1) * ((n:A)+1) = q n := by
    intro n
    have : ((n:A)+1) = algebraMap ℚ A ((n:ℚ)+1) := by simp
    simp only [q]
    rw [this, ← map_mul]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    have : (n.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  have hDq : ∀ n x, D (q n * x) = q n * D x := by
    intro n x
    simp only [q]
    rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def]
  have hE : ∀ a b : A⟦X⟧, E D (a * b) = a * E D b + b * E D a := by
    intro a b
    rw [mul_comm b (E D a)]
    ext m
    simp only [E, coeff_mk, map_add, coeff_mul, map_sum, D.leibniz, smul_eq_mul]
    rw [Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hEpow : ∀ k : ℕ, E D (f ^ (k+1)) = ((k:A⟦X⟧)+1) * f ^ k * E D f := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ f (k+1), hE, ih]
      push_cast
      ring
  have hEf : E D f = d⁄dX A f - PowerSeries.C (D φ) := by
    ext m
    simp only [E, coeff_mk, map_sub, coeff_derivative, coeff_C, f]
    rcases m with _ | m
    · have : q 1 = 1 := by simp [q]
      simp [this]
    · simp only [Nat.succ_ne_zero, if_false, sub_zero]
      rw [hDq, ← Function.iterate_succ_apply' D]
      rw [← hq (m+1)]
      push_cast
      ring
  have hstep : ∀ n, G (n+1) * ((n:A)+1) = D (G n) + D φ * G n := by
    intro n
    have h1 : G (n+1) * ((n:A)+1) = ∑ k ∈ Finset.range (n+2), q k * coeff n (d⁄dX A (f^k)) := by
      simp only [G, Finset.sum_mul, coeff_derivative, mul_assoc]
    have h2 : ∀ k, q (k+1) * coeff n (d⁄dX A (f^(k+1))) =
        q k * coeff n (E D (f^k * 1) ) * 0 + q k * coeff n (f^k * d⁄dX A f) := by
      intro k
      rw [derivative_pow, ← hq k]
      have : ((k+1 : ℕ) : A⟦X⟧) * f ^ (k+1-1) * d⁄dX A f = PowerSeries.C ((k:A)+1) * (f^k * d⁄dX A f) := by
        simp [mul_assoc]
      rw [this, coeff_C_mul]
      ring
    have h3 : D (G n) = ∑ k ∈ Finset.range (n+2), q k * coeff n (E D (f^k)) := by
      rw [hG n (n+1) (by omega), map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hDq]; simp [E]
    have h4 : ∀ k, q (k+1) * coeff n (E D (f^(k+1))) = q k * coeff n (f^k * E D f) := by
      intro k
      rw [hEpow, ← hq k]
      have : ((k:A⟦X⟧)+1) * f ^ k * E D f = PowerSeries.C ((k:A)+1) * (f^k * E D f) := by
        simp [mul_assoc]
      rw [this, coeff_C_mul]
      ring
    have h5 : E D (1 : A⟦X⟧) = 0 := by
      ext m
      simp only [E, coeff_mk, coeff_one, map_zero]
      split <;> simp
    rw [h1, h3, Finset.sum_range_succ' _ (n+1), Finset.sum_range_succ' _ (n+1)]
    simp only [h2, h4, mul_zero, zero_add, pow_zero, h5, map_zero, add_zero, derivative_one]
    rw [hG n n le_rfl, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hEf, mul_sub, map_sub, mul_comm (f^k) (PowerSeries.C (D φ)), coeff_C_mul]
    ring
  have hB : ∀ n, expDerivSeq D φ n = (n.factorial : A) * G n := by
    intro n
    induction n with
    | zero => simp [expDerivSeq, G, q]
    | succ n ih =>
      have : D (n.factorial : A) = 0 := D.map_natCast _
      simp only [expDerivSeq]
      rw [ih, D.leibniz, this, Nat.factorial_succ]
      simp only [smul_eq_mul, mul_zero, add_zero]
      push_cast
      linear_combination (-(n.factorial : A)) * hstep n
  rw [hB]
  unfold faaDiBruno
  rw [Algebra.smul_def, map_natCast]
  congr 1
  let g : Fin n → A := fun j => q (j.1+1) * D^[j.1+1] φ
  let F : A⟦X⟧ := ∑ j : Fin n, PowerSeries.C (g j) * X ^ (j.1+1)
  have hFf : ∀ m ≤ n, coeff m F = coeff m f := by
    intro m hm
    simp only [F, map_sum, coeff_C_mul_X_pow]
    rcases m with _ | m
    · rw [Finset.sum_eq_zero (fun j _ => by simp)]
      simp [f]
    · rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin n)]
      · simp [f, g]
      · intro j _ hj
        rw [if_neg]
        intro h
        exact hj (Fin.ext (by simp; omega))
      · simp
  have hpow : ∀ k, coeff n (f^k) = coeff n (F^k) := by
    intro k
    have h1 : trunc (n+1) F = trunc (n+1) f := by
      ext m
      rw [coeff_trunc, coeff_trunc]
      split
      · exact hFf m (by omega)
      · rfl
    have h2 : trunc (n+1) (F^k) = trunc (n+1) (f^k) := by
      rw [← trunc_trunc_pow, h1, trunc_trunc_pow]
    have := congrArg (fun p => Polynomial.coeff p n) h2
    simpa [coeff_trunc] using this.symm
  have hmulti : ∀ k, q k * coeff n (f^k) = ∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
      if ∑ j : Fin n, (j.1+1) * m j = n then ∏ j, q (m j) * g j ^ m j else 0 := by
    intro k
    rw [hpow]
    simp only [F]
    rw [Finset.sum_pow_eq_sum_piAntidiag, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_piAntidiag] at hm
    have e : ∏ j : Fin n, (PowerSeries.C (g j) * X ^ (j.1+1)) ^ m j
        = PowerSeries.C (∏ j, g j ^ m j) * X ^ (∑ j : Fin n, (j.1+1) * m j) := by
      simp only [mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_prod, map_pow]
    rw [e, ← map_natCast (PowerSeries.C (R := A)), coeff_C_mul, coeff_C_mul_X_pow]
    by_cases h : ∑ j : Fin n, (j.1+1) * m j = n
    · rw [if_pos h.symm, if_pos h, Finset.prod_mul_distrib, ← mul_assoc]
      congr 1
      simp only [q]
      rw [← map_prod, ← map_natCast (algebraMap ℚ A), ← map_mul]
      congr 1
      have hs := Nat.multinomial_spec Finset.univ m
      rw [hm.1] at hs
      have hs' : (∏ j, ((m j).factorial : ℚ)) * (Nat.multinomial Finset.univ m : ℚ) = (k.factorial : ℚ) := by
        exact_mod_cast hs
      rw [← hs', Finset.prod_inv_distrib]
      have a : (∏ j, ((m j).factorial : ℚ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun j _ => by positivity
      have b : (Nat.multinomial Finset.univ m : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.multinomial_pos Finset.univ m).ne'
      field_simp
    · rw [if_neg (Ne.symm h), if_neg h, mul_zero, mul_zero]
  simp only [G, hmulti]
  rw [← Finset.sum_biUnion]
  swap
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro m ha hb
    rw [Finset.mem_piAntidiag] at ha hb
    exact hab (ha.1.symm.trans hb.1)
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun m _ => ?_
  · ext m
    simp only [partitionsOf, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_piAntidiag,
      Finset.mem_range, Fintype.mem_piFinset, Finset.mem_univ, implies_true, and_true]
    constructor
    · rintro ⟨⟨k, _, _⟩, h⟩
      refine ⟨fun j => ?_, h⟩
      have h1 : (j.1+1) * m j ≤ ∑ j : Fin n, (j.1+1) * m j :=
        Finset.single_le_sum (f := fun j : Fin n => (j.1+1) * m j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have h2 : m j ≤ (j.1+1) * m j := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · rintro ⟨_, h⟩
      refine ⟨⟨∑ j, m j, ?_, rfl⟩, h⟩
      have : ∑ j, m j ≤ ∑ j : Fin n, (j.1+1) * m j :=
        Finset.sum_le_sum fun j _ => Nat.le_mul_of_pos_left _ (by omega)
      omega
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp only [g, q]
    rw [Algebra.smul_def, mul_pow, ← mul_assoc, ← map_pow, ← map_mul]
    congr 2
    push_cast
    rw [mul_inv, mul_comm, inv_pow]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_16302.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A _ _ D φ u h i
    exact OMA_H_S.part1 D φ u h i
  · intro A _ _ D φ i
    exact OMA_H_S.faa D φ i
  · intro A _ _ D φ h i
    obtain ⟨h0, h1, h2⟩ := OMA_H_S.asym D φ h i
    refine ⟨h0, h1, ?_⟩
    rw [h2, Algebra.smul_def, Algebra.smul_def, map_natCast]
    have : (((i * (i - 1) : ℕ) : ℚ) / 2) = (i.choose 2 : ℚ) := by
      rw [Nat.cast_choose_two]
      rcases i with _ | i
      · simp
      · push_cast [Nat.add_sub_cancel]; ring
    rw [this, map_natCast]
  · intro A _ _ D φ a ha h R hR P0 P1 z
    rw [HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_sum]
    have hterm : ∀ i : Fin (a+1), (R i * OMA.S_arxiv_2211_16302.expDerivSeq (OMA.S_arxiv_2211_16302.extDerivFun D) φ i.1).coeff (0 - ((a:ℤ)-1))
        = (R i).coeff ((i.1:ℤ) - a) * ((i.1 : A) * (z ^ (i.1 - 1) * D (φ.coeff 0)) +
            (i.1.choose 2 : A) * (z ^ (i.1 - 2) * D (D (φ.coeff (-1)))))
          + (R i).coeff ((i.1:ℤ) - a + 1) * z ^ i.1 := by
      intro i
      obtain ⟨h0, h1, h2⟩ := OMA_H_S.asym D φ h i.1
      obtain ⟨_, _, l2⟩ := OMA_H_S.low (R i) _ _ _ (hR i) h0
      have e : (0 - ((a:ℤ)-1)) = ((i.1:ℤ) - a) + -(i.1:ℤ) + 1 := by ring
      rw [e, l2, h1, h2]
    simp only [hterm]
    simp only [P0, P1, Polynomial.derivative_sum, Polynomial.derivative_C_mul_X_pow,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : ((i.1.choose 2 : ℕ) : A) = algebraMap ℚ A (1/2) * ((i.1 : A) * ((i.1 - 1 : ℕ) : A)) := by
      rw [← map_natCast (algebraMap ℚ A), ← map_natCast (algebraMap ℚ A) i.1,
        ← map_natCast (algebraMap ℚ A) (i.1 - 1), ← map_mul, ← map_mul]
      congr 1
      rw [Nat.cast_choose_two]
      rcases i.1 with _ | n
      · simp
      · push_cast [Nat.add_sub_cancel]; ring
    rw [hc, Algebra.smul_def, show i.1 - 1 - 1 = i.1 - 2 by omega]
    ring
  · intro i
    apply OMA_H_S.part1
    rw [PowerSeries.derivative_exp, PowerSeries.derivative_X, one_mul]
