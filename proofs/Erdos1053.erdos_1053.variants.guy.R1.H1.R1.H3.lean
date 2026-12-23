import OMAReductions.R_Erdos1053_erdos_1053_variants_guy_R1_H1_R1
import Mathlib

-- Step Erdos1053.erdos_1053.variants.guy.R1.H1.R1.H3: for fixed b, d, r there are only finitely
-- many odd m with d * sigma(m) = b * m and at most r distinct prime factors (a Dickson-type
-- finiteness statement).

/-!
Proof (elementary, no sequences). Write m as the product of its prime power components q = p^v.
Fix K >= 1 and F > 2r(b+d)K^(3r), and suppose no prime p of m and no component q of m lies in
(K, F]. Then each component has q <= K (type C), or p <= K and q > F (type A), or p > F (type P).
Using sigma(q)(p-1) = pq - 1 on the type A components, the equation becomes
  X * U * sigma(P) = Y * A' * P,
with X = d * sigma(C) * prod_A p, Y = b * C * prod_A (p-1), U = prod_A (pq-1), A' = prod_A pq.
Both U/A' and P/sigma(P) are within a factor 1 - r/F of 1, and X, Y < F/(2r), which forces X = Y.
Then U * sigma(P) = A' * P; the right side is odd and U is even unless there is no type A
component; then sigma(P) = P, so there is no type P component either. Hence m <= K^r.
So for every K a solution m has m <= K^r or has a prime or a component in (K, F(K)]. Iterating
2r+1 times (there are at most 2r primes and components) bounds every solution.
-/

open scoped ArithmeticFunction.sigma
open Finset

namespace D9E1053

/-- Geometric sum, written with `p = t + 1`. -/
theorem geo (t v : ℕ) : (∑ k ∈ range (v + 1), (t + 1) ^ k) * t + 1 = (t + 1) ^ (v + 1) := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [sum_range_succ, pow_succ (t + 1) (v + 1)]
    generalize (∑ k ∈ range (v + 1), (t + 1) ^ k) = S at ih ⊢
    generalize (t + 1) ^ (v + 1) = Q at ih ⊢
    nlinarith [ih]

theorem sig_pp {p : ℕ} (hp : p.Prime) (v : ℕ) : σ 1 (p ^ v) * (p - 1) + 1 = p * p ^ v := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  obtain ⟨t, rfl⟩ : ∃ t, p = t + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  rw [Nat.add_sub_cancel, geo, pow_succ, mul_comm]

/-- Products of factors that are close stay close. -/
theorem prod_close (F : ℕ) (s : Finset ℕ) (a b : ℕ → ℕ)
    (h : ∀ i ∈ s, a i ≤ b i ∧ F * b i ≤ F * a i + b i) :
    ∏ i ∈ s, a i ≤ ∏ i ∈ s, b i ∧
      F * ∏ i ∈ s, b i ≤ F * ∏ i ∈ s, a i + s.card * ∏ i ∈ s, b i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨h3, h4⟩ := h i (mem_insert_self i s)
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi]
    refine ⟨Nat.mul_le_mul h3 h1, ?_⟩
    generalize ∏ j ∈ s, a j = A at h1 h2 ⊢
    generalize ∏ j ∈ s, b j = B at h1 h2 ⊢
    nlinarith [Nat.mul_le_mul_right B h4, Nat.mul_le_mul_left (a i) h2,
      Nat.mul_le_mul_left (s.card * B) h3]

theorem le_two_of_close (F r c e : ℕ) (hF : 2 * r ≤ F) (hF0 : 0 < F)
    (h : F * e ≤ F * c + r * e) : e ≤ 2 * c := by
  have : F * e ≤ F * (2 * c) := by nlinarith [Nat.mul_le_mul_right e hF]
  exact Nat.le_of_mul_le_mul_left this hF0

theorem close_eq (X Y a b c e F r : ℕ) (hab : a ≤ b) (hab' : F * b ≤ F * a + r * b)
    (hce : c ≤ e) (hce' : F * e ≤ F * c + r * e) (h : X * a * e = Y * b * c)
    (ha : 0 < a) (hc : 0 < c) (hX : 2 * r * X < F) (hY : 2 * r * Y < F) : X = Y := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have he : 0 < e := lt_of_lt_of_le hc hce
  have hF0 : 0 < F := by omega
  rcases lt_trichotomy X Y with hlt | heq | hgt
  · exfalso
    have hF : 2 * r ≤ F := by
      have : 2 * r * 1 ≤ 2 * r * Y := Nat.mul_le_mul_left _ (by omega)
      omega
    have he2 : e ≤ 2 * c := le_two_of_close F r c e hF hF0 hce'
    have h1 : (X + 1) * c ≤ X * e := by
      have h3 : b * ((X + 1) * c) ≤ b * (X * e) := by
        calc b * ((X + 1) * c) ≤ b * (Y * c) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlt)
          _ = X * a * e := by rw [h]; ring
          _ ≤ b * (X * e) := by nlinarith [Nat.mul_le_mul_left (X * e) hab]
      exact Nat.le_of_mul_le_mul_left h3 hb
    have h2 : F * c ≤ 2 * r * X * c := by
      nlinarith [Nat.mul_le_mul_left F h1, Nat.mul_le_mul_left X hce',
        Nat.mul_le_mul_left (X * r) he2]
    have := Nat.le_of_mul_le_mul_right h2 hc
    omega
  · exact heq
  · exfalso
    have hF : 2 * r ≤ F := by
      have : 2 * r * 1 ≤ 2 * r * X := Nat.mul_le_mul_left _ (by omega)
      omega
    have hb2 : b ≤ 2 * a := le_two_of_close F r a b hF hF0 hab'
    have h1 : (Y + 1) * a ≤ Y * b := by
      have h3 : e * ((Y + 1) * a) ≤ e * (Y * b) := by
        calc e * ((Y + 1) * a) ≤ e * (X * a) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hgt)
          _ = Y * b * c := by rw [← h]; ring
          _ ≤ e * (Y * b) := by nlinarith [Nat.mul_le_mul_left (Y * b) hce]
      exact Nat.le_of_mul_le_mul_left h3 he
    have h2 : F * a ≤ 2 * r * Y * a := by
      nlinarith [Nat.mul_le_mul_left F h1, Nat.mul_le_mul_left Y hab',
        Nat.mul_le_mul_left (Y * r) hb2]
    have := Nat.le_of_mul_le_mul_right h2 ha
    omega

theorem close_pt (F u w Q : ℕ) (hg : (Q + w) * (F + u) + 1 = (F + u + 1) * Q) :
    F * (Q + w) ≤ F * Q + (Q + w) := by
  nlinarith

/-- The core: if no prime and no prime power component lies in `(K, F]`, all components are at
most `K`. -/
theorem core (b d r K F : ℕ) (S : Finset ℕ) (q s : ℕ → ℕ) (hK : 1 ≤ K) (hd : 0 < d)
    (hr : S.card ≤ r) (hF : 2 * r * ((b + d) * K ^ (3 * r)) < F)
    (hodd : ∀ p ∈ S, Odd p ∧ Odd (q p))
    (hgeo : ∀ p ∈ S, s p * (p - 1) + 1 = p * q p)
    (hlt : ∀ p ∈ S, q p < s p)
    (hsq : ∀ p ∈ S, q p ≤ K → s p ≤ K ^ 2)
    (hgap : ∀ p ∈ S, (p ≤ K ∨ F < p) ∧ (q p ≤ K ∨ F < q p))
    (heq : d * ∏ p ∈ S, s p = b * ∏ p ∈ S, q p) :
    ∏ p ∈ S, q p ≤ K ^ r := by
  classical
  have hF1 : 1 ≤ F := by omega
  obtain ⟨C, hC⟩ : ∃ C, C = S.filter (fun p => q p ≤ K) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = S.filter (fun p => ¬ q p ≤ K) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = N.filter (fun p => p ≤ K) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = N.filter (fun p => ¬ p ≤ K) := ⟨_, rfl⟩
  have split : ∀ f : ℕ → ℕ,
      ∏ p ∈ S, f p = (∏ p ∈ C, f p) * ((∏ p ∈ A, f p) * ∏ p ∈ P, f p) := by
    intro f
    rw [hA, hP, prod_filter_mul_prod_filter_not, hC, hN, prod_filter_mul_prod_filter_not]
  have hCS : ∀ p ∈ C, p ∈ S ∧ q p ≤ K := by
    intro p hp; rw [hC, mem_filter] at hp; exact hp
  have hNS : ∀ p ∈ N, p ∈ S ∧ F < q p := by
    intro p hp; rw [hN, mem_filter] at hp
    exact ⟨hp.1, ((hgap p hp.1).2).resolve_left hp.2⟩
  have hAS : ∀ p ∈ A, p ∈ S ∧ F < q p ∧ p ≤ K := by
    intro p hp; rw [hA, mem_filter] at hp
    exact ⟨(hNS p hp.1).1, (hNS p hp.1).2, hp.2⟩
  have hPS : ∀ p ∈ P, p ∈ S ∧ F < p := by
    intro p hp; rw [hP, mem_filter] at hp
    exact ⟨(hNS p hp.1).1, ((hgap p (hNS p hp.1).1).1).resolve_left hp.2⟩
  have hNr : N.card ≤ r := by rw [hN]; exact (card_filter_le _ _).trans hr
  have hCr : C.card ≤ r := by rw [hC]; exact (card_filter_le _ _).trans hr
  have hAr : A.card ≤ r := by rw [hA]; exact (card_filter_le _ _).trans hNr
  have hPr : P.card ≤ r := by rw [hP]; exact (card_filter_le _ _).trans hNr
  have hKr : ∀ n, n ≤ r → K ^ n ≤ K ^ r := fun n hn => Nat.pow_le_pow_right hK hn
  -- the pieces
  obtain ⟨SC, hSC⟩ : ∃ x, x = ∏ p ∈ C, s p := ⟨_, rfl⟩
  obtain ⟨QC, hQC⟩ : ∃ x, x = ∏ p ∈ C, q p := ⟨_, rfl⟩
  obtain ⟨SA, hSA⟩ : ∃ x, x = ∏ p ∈ A, s p := ⟨_, rfl⟩
  obtain ⟨QA, hQA⟩ : ∃ x, x = ∏ p ∈ A, q p := ⟨_, rfl⟩
  obtain ⟨SP, hSP⟩ : ∃ x, x = ∏ p ∈ P, s p := ⟨_, rfl⟩
  obtain ⟨QP, hQP⟩ : ∃ x, x = ∏ p ∈ P, q p := ⟨_, rfl⟩
  obtain ⟨RA, hRA⟩ : ∃ x, x = ∏ p ∈ A, p := ⟨_, rfl⟩
  obtain ⟨PhA, hPhA⟩ : ∃ x, x = ∏ p ∈ A, (p - 1) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ x, x = ∏ p ∈ A, (p * q p - 1) := ⟨_, rfl⟩
  obtain ⟨Ap, hAp⟩ : ∃ x, x = ∏ p ∈ A, (p * q p) := ⟨_, rfl⟩
  have heq' : d * (SC * (SA * SP)) = b * (QC * (QA * QP)) := by
    rw [hSC, hSA, hSP, hQC, hQA, hQP, ← split s, ← split q]; exact heq
  have hUeq : SA * PhA = U := by
    rw [hSA, hPhA, hU, ← prod_mul_distrib]
    exact prod_congr rfl (fun p hp => Nat.eq_sub_of_add_eq (hgeo p (hAS p hp).1))
  have hApeq : Ap = RA * QA := by rw [hAp, hRA, hQA, ← prod_mul_distrib]
  have hXY : (d * SC * RA) * U * SP = (b * QC * PhA) * Ap * QP := by
    calc (d * SC * RA) * U * SP = (d * (SC * (SA * SP))) * (PhA * RA) := by rw [← hUeq]; ring
      _ = (b * (QC * (QA * QP))) * (PhA * RA) := by rw [heq']
      _ = (b * QC * PhA) * Ap * QP := by rw [hApeq]; ring
  -- sizes
  have hSCb : SC ≤ K ^ (2 * r) := by
    rw [hSC, pow_mul]
    exact (prod_le_pow_card _ _ _ (fun p hp => hsq p (hCS p hp).1 (hCS p hp).2)).trans
      (Nat.pow_le_pow_right (Nat.pow_pos hK) hCr)
  have hQCb : QC ≤ K ^ r := by
    rw [hQC]; exact (prod_le_pow_card _ _ _ (fun p hp => (hCS p hp).2)).trans (hKr _ hCr)
  have hRAb : RA ≤ K ^ r := by
    rw [hRA]; exact (prod_le_pow_card _ _ _ (fun p hp => (hAS p hp).2.2)).trans (hKr _ hAr)
  have hPhAb : PhA ≤ K ^ r := by
    rw [hPhA]
    exact (prod_le_pow_card _ _ _
      (fun p hp => (Nat.sub_le p 1).trans (hAS p hp).2.2)).trans (hKr _ hAr)
  have hK3 : K ^ (3 * r) = K ^ (2 * r) * K ^ r := by rw [← pow_add]; congr 1; ring
  have hK3' : K ^ r * K ^ r ≤ K ^ (3 * r) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right hK (by omega)
  have hXb : d * SC * RA ≤ d * K ^ (3 * r) := by
    rw [hK3, mul_assoc]; exact Nat.mul_le_mul_left d (Nat.mul_le_mul hSCb hRAb)
  have hYb : b * QC * PhA ≤ b * K ^ (3 * r) := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left b ((Nat.mul_le_mul hQCb hPhAb).trans hK3')
  have hFX : 2 * r * (d * SC * RA) < F := by
    have h1 : 2 * r * (d * SC * RA) ≤ 2 * r * (d * K ^ (3 * r)) := Nat.mul_le_mul_left _ hXb
    have h2 : 2 * r * (d * K ^ (3 * r)) ≤ 2 * r * ((b + d) * K ^ (3 * r)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    omega
  have hFY : 2 * r * (b * QC * PhA) < F := by
    have h1 : 2 * r * (b * QC * PhA) ≤ 2 * r * (b * K ^ (3 * r)) := Nat.mul_le_mul_left _ hYb
    have h2 : 2 * r * (b * K ^ (3 * r)) ≤ 2 * r * ((b + d) * K ^ (3 * r)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    omega
  -- closeness
  have cA := prod_close F A (fun p => p * q p - 1) (fun p => p * q p) (by
    intro p hp
    obtain ⟨hpS, hFq, -⟩ := hAS p hp
    have hp1 : 1 ≤ p := (hodd p hpS).1.pos
    have hle : q p ≤ p * q p := Nat.le_mul_of_pos_left _ hp1
    obtain ⟨n, hn⟩ : ∃ n, p * q p = n + 1 := ⟨p * q p - 1, by omega⟩
    simp only [hn, Nat.add_sub_cancel]
    refine ⟨Nat.le_succ n, ?_⟩
    have : F ≤ n := by omega
    rw [Nat.mul_succ]; omega)
  have cP := prod_close F P q s (by
    intro p hp
    obtain ⟨hpS, hFp⟩ := hPS p hp
    have hg := hgeo p hpS
    have hl := hlt p hpS
    obtain ⟨t, rfl⟩ : ∃ t, p = t + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hg
    obtain ⟨u, rfl⟩ : ∃ u, t = F + u := ⟨t - F, by omega⟩
    obtain ⟨w, hw⟩ : ∃ w, s (F + u + 1) = q (F + u + 1) + w := ⟨_, (Nat.add_sub_cancel' hl.le).symm⟩
    rw [hw] at hg ⊢
    exact ⟨Nat.le_add_right _ _, close_pt F u w _ hg⟩)
  rw [← hU, ← hAp] at cA
  rw [← hQP, ← hSP] at cP
  have cA2 : F * Ap ≤ F * U + r * Ap :=
    cA.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hAr) _)
  have cP2 : F * SP ≤ F * QP + r * SP :=
    cP.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hPr) _)
  have hU0 : 0 < U := by
    rw [hU]
    refine prod_pos (fun p hp => ?_)
    obtain ⟨hpS, hFq, -⟩ := hAS p hp
    have hp1 : 1 ≤ p := (hodd p hpS).1.pos
    have hle : q p ≤ p * q p := Nat.le_mul_of_pos_left _ hp1
    omega
  have hQP0 : 0 < QP := by
    rw [hQP]; exact prod_pos (fun p hp => (hodd p (hPS p hp).1).2.pos)
  have hXeqY : d * SC * RA = b * QC * PhA :=
    close_eq _ _ U Ap QP SP F r cA.1 cA2 cP.1 cP2 hXY hU0 hQP0 hFX hFY
  have hX0 : 0 < d * SC * RA := by
    refine Nat.mul_pos (Nat.mul_pos hd ?_) ?_
    · rw [hSC]; exact prod_pos (fun p hp => lt_of_le_of_lt (Nat.zero_le _) (hlt p (hCS p hp).1))
    · rw [hRA]; exact prod_pos (fun p hp => (hodd p (hAS p hp).1).1.pos)
  have hcancel : U * SP = Ap * QP := by
    have h' : (d * SC * RA) * (U * SP) = (d * SC * RA) * (Ap * QP) := by
      calc (d * SC * RA) * (U * SP) = (d * SC * RA) * U * SP := (mul_assoc _ _ _).symm
        _ = (b * QC * PhA) * Ap * QP := hXY
        _ = (d * SC * RA) * Ap * QP := by rw [hXeqY]
        _ = (d * SC * RA) * (Ap * QP) := mul_assoc _ _ _
    exact Nat.eq_of_mul_eq_mul_left hX0 h'
  -- parity: no component of type A
  have hAe : A = ∅ := by
    by_contra hne
    obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.2 hne
    have hev : Even (p * q p - 1) := by
      obtain ⟨k, hk⟩ := (hodd p (hAS p hp).1).1.mul (hodd p (hAS p hp).1).2
      exact ⟨k, by omega⟩
    have hdvd : p * q p - 1 ∣ U := by
      rw [hU]; exact dvd_prod_of_mem (fun p => p * q p - 1) hp
    have hevL : Even (U * SP) := (hev.two_dvd.trans hdvd).mul_right SP |> even_iff_two_dvd.2
    have hoddR : Odd (Ap * QP) := by
      refine Odd.mul ?_ ?_
      · rw [hAp]
        exact prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
          (fun p hp => (hodd p (hAS p hp).1).1.mul (hodd p (hAS p hp).1).2)
      · rw [hQP]
        exact prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
          (fun p hp => (hodd p (hPS p hp).1).2)
    rw [hcancel] at hevL
    exact (Nat.not_even_iff_odd.2 hoddR) hevL
  have hPe : P = ∅ := by
    by_contra hne
    have hne' := nonempty_iff_ne_empty.2 hne
    have hlt' : QP < SP := by
      rw [hQP, hSP]
      exact prod_lt_prod_of_nonempty (fun p hp => (hodd p (hPS p hp).1).2.pos)
        (fun p hp => hlt p (hPS p hp).1) hne'
    have hU1 : U = 1 := by rw [hU, hAe, prod_empty]
    have hAp1 : Ap = 1 := by rw [hAp, hAe, prod_empty]
    rw [hU1, hAp1, one_mul, one_mul] at hcancel
    omega
  have hall : ∀ p ∈ S, q p ≤ K := by
    intro p hp
    by_contra hq
    have hpN : p ∈ N := by rw [hN, mem_filter]; exact ⟨hp, hq⟩
    by_cases hpK : p ≤ K
    · have : p ∈ A := by rw [hA, mem_filter]; exact ⟨hpN, hpK⟩
      rw [hAe] at this; exact absurd this (notMem_empty p)
    · have : p ∈ P := by rw [hP, mem_filter]; exact ⟨hpN, hpK⟩
      rw [hPe] at this; exact absurd this (notMem_empty p)
  exact (prod_le_pow_card _ _ _ hall).trans (hKr _ hr)

theorem key (b d r K F m : ℕ) (hK : 1 ≤ K) (hd : 0 < d) (hmodd : Odd m)
    (heq : d * σ 1 m = b * m) (hr : m.primeFactors.card ≤ r)
    (hF : 2 * r * ((b + d) * K ^ (3 * r)) < F)
    (hgap : ∀ p ∈ m.primeFactors,
      (p ≤ K ∨ F < p) ∧ (p ^ m.factorization p ≤ K ∨ F < p ^ m.factorization p)) :
    m ≤ K ^ r := by
  have hm0 : m ≠ 0 := hmodd.pos.ne'
  have hmq : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
    have := Nat.prod_factorization_pow_eq_self hm0
    rw [Nat.prod_factorization_eq_prod_primeFactors] at this
    exact this
  have hms : σ 1 m = ∏ p ∈ m.primeFactors, σ 1 (p ^ m.factorization p) := by
    rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _
      ArithmeticFunction.isMultiplicative_sigma hm0,
      Nat.prod_factorization_eq_prod_primeFactors]
  have hmain := core b d r K F m.primeFactors (fun p => p ^ m.factorization p)
    (fun p => σ 1 (p ^ m.factorization p)) hK hd hr hF
    (fun p hp => by
      have hpo : Odd p := hmodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
      exact ⟨hpo, hpo.pow⟩)
    (fun p hp => sig_pp (Nat.prime_of_mem_primeFactors hp) _)
    (fun p hp => by
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hv : 0 < m.factorization p :=
        hpp.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp)
      have hq2 : 2 ≤ p ^ m.factorization p := hpp.two_le.trans (Nat.le_self_pow hv.ne' p)
      have hg := sig_pp hpp (m.factorization p)
      obtain ⟨t, rfl⟩ : ∃ t, p = t + 1 := ⟨p - 1, by have := hpp.pos; omega⟩
      rw [Nat.add_sub_cancel] at hg
      by_contra hc
      have hc' := Nat.mul_le_mul_right t (not_lt.1 hc)
      nlinarith)
    (fun p hp hqK => by
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hv : 0 < m.factorization p :=
        hpp.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp)
      have hpq : p ≤ p ^ m.factorization p := Nat.le_self_pow hv.ne' p
      have hg := sig_pp hpp (m.factorization p)
      have h1 : σ 1 (p ^ m.factorization p) ≤ σ 1 (p ^ m.factorization p) * (p - 1) :=
        Nat.le_mul_of_pos_right _ (by have := hpp.two_le; omega)
      have h2 : p * p ^ m.factorization p ≤ K * K := Nat.mul_le_mul (hpq.trans hqK) hqK
      rw [sq]; omega)
    hgap (by rw [← hms, hmq]; exact heq)
  rw [hmq] at hmain
  exact hmain

/-- Number of primes and of prime power components of `m` that are at most `K`. -/
def cnt (m K : ℕ) : ℕ :=
  (m.primeFactors.filter (fun p => p ≤ K)).card +
    (m.primeFactors.filter (fun p => p ^ m.factorization p ≤ K)).card

theorem cnt_lt (m K F : ℕ) (hKF : K ≤ F)
    (h : ∃ p ∈ m.primeFactors, (K < p ∧ p ≤ F) ∨
      (K < p ^ m.factorization p ∧ p ^ m.factorization p ≤ F)) : cnt m K < cnt m F := by
  have m1 : m.primeFactors.filter (fun p => p ≤ K) ⊆ m.primeFactors.filter (fun p => p ≤ F) := by
    intro x hx; rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hKF⟩
  have m2 : m.primeFactors.filter (fun p => p ^ m.factorization p ≤ K) ⊆
      m.primeFactors.filter (fun p => p ^ m.factorization p ≤ F) := by
    intro x hx; rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hKF⟩
  have c1 := card_le_card m1
  have c2 := card_le_card m2
  obtain ⟨p, hp, hcase | hcase⟩ := h
  · have : (m.primeFactors.filter (fun p => p ≤ K)).card <
        (m.primeFactors.filter (fun p => p ≤ F)).card :=
      card_lt_card ((ssubset_iff_of_subset m1).2
        ⟨p, mem_filter.2 ⟨hp, hcase.2⟩, fun hx => by
          have := (mem_filter.1 hx).2; omega⟩)
    unfold cnt; omega
  · have : (m.primeFactors.filter (fun p => p ^ m.factorization p ≤ K)).card <
        (m.primeFactors.filter (fun p => p ^ m.factorization p ≤ F)).card :=
      card_lt_card ((ssubset_iff_of_subset m2).2
        ⟨p, mem_filter.2 ⟨hp, hcase.2⟩, fun hx => by
          have := (mem_filter.1 hx).2; omega⟩)
    unfold cnt; omega

theorem main_thm (b d r : ℕ) (hd : Odd d) :
    {m : ℕ | Odd m ∧ d * σ 1 m = b * m ∧ m.primeFactors.card ≤ r}.Finite := by
  have hd0 : 0 < d := hd.pos
  have step : ∀ j : ℕ, ∃ K : ℕ, 1 ≤ K ∧ ∀ m : ℕ, Odd m → d * σ 1 m = b * m →
      m.primeFactors.card ≤ r → m ≤ K ^ r ∨ j ≤ cnt m K := by
    intro j
    induction j with
    | zero => exact ⟨1, le_rfl, fun m _ _ _ => Or.inr (Nat.zero_le _)⟩
    | succ j ih =>
      obtain ⟨K, hK, hKm⟩ := ih
      obtain ⟨F, hF⟩ : ∃ F, F = 2 * r * ((b + d) * K ^ (3 * r)) + K + 1 := ⟨_, rfl⟩
      have hKF : K ≤ F := by omega
      have hmono : K ^ r ≤ F ^ r := Nat.pow_le_pow_left hKF r
      refine ⟨F, by omega, fun m hm heq hr => ?_⟩
      by_cases hgap : ∀ p ∈ m.primeFactors,
          (p ≤ K ∨ F < p) ∧ (p ^ m.factorization p ≤ K ∨ F < p ^ m.factorization p)
      · exact Or.inl ((key b d r K F m hK hd0 hm heq hr (by omega) hgap).trans hmono)
      · rcases hKm m hm heq hr with h | h
        · exact Or.inl (h.trans hmono)
        · right
          have hex : ∃ p ∈ m.primeFactors, (K < p ∧ p ≤ F) ∨
              (K < p ^ m.factorization p ∧ p ^ m.factorization p ≤ F) := by
            by_contra hne
            apply hgap
            intro p hp
            by_contra hc
            exact hne ⟨p, hp, by omega⟩
          have := cnt_lt m K F hKF hex
          omega
  obtain ⟨K, -, hKm⟩ := step (2 * r + 1)
  refine (Set.finite_Iic (K ^ r)).subset ?_
  rintro m ⟨hm, heq, hr⟩
  rcases hKm m hm heq hr with h | h
  · exact h
  · exfalso
    have c1 := card_filter_le m.primeFactors (fun p => p ≤ K)
    have c2 := card_filter_le m.primeFactors (fun p => p ^ m.factorization p ≤ K)
    unfold cnt at h
    omega

end D9E1053

theorem OMA.solution : OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H1_R1.H3 :=
  fun b d r hd => D9E1053.main_thm b d r hd
