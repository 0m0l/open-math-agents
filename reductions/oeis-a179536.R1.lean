import OMAStatements.S_oeis_a179536
import Mathlib

-- Reduction oeis-a179536.R1 of A179536 (Z.-W. Sun, conjectures of Jul 17 2010).
-- Credit: @MK-Henry
-- Parts 3, 4 and 5 of main are proved here completely.
-- Part 1 is kept as H1 and part 2 as H2, verbatim.
-- Step 1 (lemma part4): part 4 follows from a divisibility for a single sum,
--   (m+1) divides e(m) = sum_(j <= m/2) (260j+107) (-324)^j C(2j,j)^2 C(2(m-2j), m-2j).
--   a(k) = sum_j (-324)^j C(2j,j)^2 C(k,2j)^2, because C(k,j) C(k-j,j) = C(k,2j) C(2j,j);
--   with col(n,m) = sum_(k<n) C(k,m)^2 and sum_(k<n) (2k-m+1) C(k,m)^2 = (m+1) C(n,m+1)^2 this gives
--   T(n) = sum_j (-324)^j C(2j,j)^2 (130 (2j+1) C(n,2j+1)^2 + (260j+107) col(n,2j)),
--   where (2j+1) C(n,2j+1)^2 is a multiple of n.
--   The columns satisfy (m+1) col(n,m) - 2(2m+3) col(n,m+1) = -C(n,m+1)^2 (2n-3m-3), again a multiple of n.
--   Abel summation turns sum_m c(m) col(n,m), with c(2j) = (260j+107) (-324)^j C(2j,j)^2 and c(odd) = 0,
--   into sum_m B(m) times these multiples of n, where (m+1) B(m) - 2(2m+1) B(m-1) = c(m).
--   In generating functions B = E / sqrt(1-4t) with (t E)' = C / sqrt(1-4t), C = sum c(m) t^m, that is
--   B(m) = sum_(l <= m) (e(l)/(l+1)) C(2(m-l), m-l), an integer once (m+1) divides e(m); the check uses
--   sum_(i+j=N) C(2i,i) C(2j,j) = 4^N (lemma conv4). The steps reverse, so the divisibility is
--   equivalent to part 4.
-- Step 2 (lemma h3_holds): the divisibility, by a rational certificate.
--   With A = y + 1/y, B = z - 324/z and the functional L(A^i B^j) = constant term, one has
--   L(A^i B^j) = cx(i) cy(j) with cx(2i) = C(2i,i), cy(2j) = C(2j,j) (-324)^j, zero for odd indices,
--   and the moments B(m) above equal L((AB)^m E) for an explicit rational function E = K/F.
--   In u = 1/A, v = 1/B the certificate is the pair of identities (lemma cert_alg) for
--   G = n1/Ft, H = n2/Ft and the moment series k/Ft, where Ft = u^7 v^7 F(1/u,1/v) has constant term 16;
--   n1, n2, k, Ft are integer polynomials (defs n1F, n2F, kF, ftF).
--   Integration by parts against xi = sum cx(i) cy(j) u^i v^j, whose coefficients satisfy
--   (i+2) cx(i+2) = 4 (i+1) cx(i) and (j+2) cy(j+2) = -1296 (j+1) cy(j) (lemmas pdeA, pdeB, ibpA, ibpB),
--   turns the identities into the recursion (m+1) beta(m) - 2(2m+1) beta(m-1) = 2 c(m) for the
--   coefficients beta(m) of u^(m+1) v^m in (k/Ft) xi (lemma star_coeff).
--   Undoing the convolution with C(2n,n) (lemma conv_back) gives 2 e(m) = (m+1) y. All of this runs in
--   ZMod o for the odd part o of m+1, where 16 is a unit, so o divides e(m) (lemma odd_part).
--   For the two-adic part, 2^t dividing m+1 divides every summand 4^j C(2(m-2j), m-2j) (lemma two_part,
--   from (n+1) | C(2n,n) and (n+1) C(2n+2,n+1) = 2 (2n+1) C(2n,n)).
-- Step 3 (theorem part5): T(p) = p (130 (-1/p) + 107) mod p^2 for primes p > 3.
--   With p = 2m+1 the decomposition of step 1 gives T(p) = 130 p (-324)^m C(2m,m)^2 + p B(p-1) mod p^2
--   (lemma T_mod), and (-324)^m C(2m,m)^2 = (-1)^m = (-1/p) mod p because C(2r,r) = (-4)^r C(m,r) mod p
--   (lemmas cb_mod, cb_sq_mod, jac_neg_one). So part 5 amounts to B(p-1) = 107 mod p (lemma part5_of).
--   Modulo p^2 the moments beta(j) of step 2 equal 2 B(j) for j < p, hence beta(p-1) = 2 B(p-1) mod p
--   (lemma beta_mod). Modulo p only the box [0,p] x [0,p-1] of (k/Ft) xi matters: there
--   xi = ((1-4u^2)(1+1296v^2))^m, and 1/Ft = Ft^(p-1)/16 because Ft^p = Ft(u^p,v^p) = 16 in the box
--   (lemmas box_mul, xi_box, ft_frob, inv_box). So 16 beta(p-1) is the coefficient c of u^p v^(p-1)
--   in k Ft^(p-1) ((1-4u^2)(1+1296v^2))^m.
--   In u and t = uv, c is the coefficient of u^(2p-1) t^(p-1) in N L^(p-1) h^m with N = G1 + D1 u,
--   L = beta~ u + t alpha~, h = (u^2 + 1296 t^2)(1 - 4u^2) (lemmas rho_coeff, bridge_main).
--   As C(p-1,j) = (-1)^j mod p, the coefficients U, V of u^(p-1), u^(2p-1) satisfy
--   beta~^p U - (t alpha~)^p V = beta~^(2p-1) M(-t alpha~/beta~) with M = N h^m (lemmas hom_coeff, hom_eval),
--   and two polynomial identities make the right side -S0^p t^(p-1) (1-4t)^m. Frobenius (contract_step)
--   turns this into beta~ U' - t alpha~ V' = -t S0 = t (beta~ G1 - t alpha~ D1) for U' = contract_p(tU),
--   V' = contract_p(tV) of degree at most 7, and a Bezout certificate x beta~ + y t alpha~ = 2^6 5^24
--   forces V' = t D1 (lemma bezout_zero). Hence c = D1(0) = 3424, beta(p-1) = 214 and B(p-1) = 107
--   for p >= 7 (lemma main_poly). The case p = 5 is a direct computation (lemma T_five).
-- Step 4 (theorem part3): S(p) = 0 mod p^2 for primes p > 3 with (-13/p) = -1 (lemma t3as_inert).
--   With p = 2m+1 and w = -324, the column relation of step 1 gives (2r+1) C(2r,r) col(p,r) = p mod p^2,
--   hence S(p) = sum_(j <= m) p u_j w^j mod p^2, u_j = prod_(i<j) 2(2i+1)^3/((i+1)(4i+3)(4i+5))
--   (lemmas t3nm_col, t3nm_step1, t3nm_U).
--   Bailey's product formula, coefficientwise sum_j u_j 4^j C(j,n-j) (-1)^(n-j) = sum_k A_k B_(n-k) with
--   A_k = prod_(i<k) (2i+1)^2/((i+1)(4i+5)) and B_k = prod_(i<k) (2i+1)^2/((i+1)(4i+3)), is proved by a
--   three-term recurrence satisfied by both sides (lemma t3ba_bailey).
--   In the companion matrix M = [[0,81],[1,1]] over Q_p one has 4M(1-M) = w, and the valuations of p A_k and
--   B_l (lemmas t3nm_F, t3nm_I, t3nm_AB) cut everything down to S(p) = F(M) I(M) mod p^2 with
--   F = sum_(k <= m) p A_k X^k, I = sum_(l <= m) B_l X^l (lemma t3ch_chain; for p = 3 mod 4, A and B swap roles).
--   Mod p, F = c X^e P and I = (1-X)^e P for one polynomial P, with e = (p-1)/4 or (p+1)/4 and c a unit
--   (lemma t3fa_factor, from a terminating Euler transformation, lemma t3es_euler). As X(1-X) = -81 is a unit
--   and X^2 - X - 81 has two distinct roots mod p (p is not 5 or 13), S(p) = 0 mod p forces P to vanish at
--   both roots, so F(M) = I(M) = 0 mod p and S(p) = 0 mod p^2 (lemmas t3as_companion, t3as_roots, t3as_final).
--   S(p) = 0 mod p: by Wilson-type reflection S(p) = (16w)^m sum_(k <= p/4) C(2k,k)^2 C(4k,2k) (256w)^(-k)
--   mod p (lemma t3s6_modp); Clausen's identity mod p (Z.-H. Sun, arXiv:1104.3047; lemma t3es_sun) makes this a
--   unit times H^2 with H = [x^(p-1)] (x^3 + 4x^2 + a0 x)^m, a0 = 2 - 5 sqrt(13)/9 (lemma t3s6_hasse).
--   H = 0 is Cartier's argument for the curve y^2 = x^3 + 4x^2 + a0 x, which has complex multiplication by
--   Z[sqrt(-13)]: the endomorphism sqrt(-13) is x -> N(x)/D(x)^2 with explicit N, D (deg 13, 6) satisfying
--   N^3 + 4N^2 D^2 + a0 N D^4 = c (x^3 + 4x^2 + a0 x) W^2, W = N'D - 2ND', c = -1/13 (lemma t3ca_hasse_zero).
--   Taking the part with exponents = p-1 mod p of f(N,D)^m W in characteristic p gives H x^(p-1) W^p on one side
--   and c^m H x^(p-1) W^p on the other; c^m = -1 for inert p, so H = 0 (lemma t3cb_cartier).
--   The case p = 5 is a direct computation, S(5) = 3719525 = 25 * 148781 (lemma t3as_S5).
namespace OMA.R_oeis_a179536_R1

open OMA.S_oeis_a179536 Finset

lemma chooseAcross (n m : ℕ) :
    ((m : ℤ) + 1) * (n.choose (m + 1) : ℤ) = ((n : ℤ) - m) * (n.choose m : ℤ) := by
  by_cases h : m ≤ n
  · have e : ((n.choose (m + 1) : ℤ) * ((m : ℤ) + 1)) = (n.choose m : ℤ) * ((n : ℤ) - m) := by
      have := congrArg (fun t : ℕ => (t : ℤ)) (Nat.choose_succ_right_eq n m)
      push_cast [h] at this; exact this
    linear_combination e
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < m),
      Nat.choose_eq_zero_of_lt (by omega : n < m + 1)]

/-- Weighted column sum: `∑_{k<n} (2k - m + 1) C(k,m)^2 = (m+1) C(n,m+1)^2`. -/
lemma wtSum (n m : ℕ) :
    ∑ k ∈ range n, (2 * (k : ℤ) - m + 1) * (k.choose m : ℤ) ^ 2 =
      ((m : ℤ) + 1) * (n.choose (m + 1) : ℤ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ']
    have h := chooseAcross n m
    push_cast
    linear_combination (-2 * (n.choose m : ℤ)) * h

/-- Column relation: `(m+1) col(m) - 2(2m+3) col(m+1) = -C(n,m+1)^2 (2n-3m-3)`. -/
lemma colRel (n m : ℕ) :
    ((m : ℤ) + 1) * ∑ k ∈ range n, (k.choose m : ℤ) ^ 2 -
        2 * (2 * (m : ℤ) + 3) * ∑ k ∈ range n, (k.choose (m + 1) : ℤ) ^ 2 =
      -(n.choose (m + 1) : ℤ) ^ 2 * (2 * (n : ℤ) - 3 * m - 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, Nat.choose_succ_succ']
    have h := chooseAcross n m
    push_cast
    linear_combination ih + (-4 * (n.choose (m + 1) : ℤ) - 2 * (n.choose m : ℤ)) * h

lemma dvd_wt (n m : ℕ) : (n : ℤ) ∣ ((m : ℤ) + 1) * (n.choose (m + 1) : ℤ) ^ 2 := by
  cases n with
  | zero => simp
  | succ n =>
    have h := congrArg (fun t : ℕ => (t : ℤ)) (Nat.add_one_mul_choose_eq n m)
    push_cast at h
    refine ⟨(n.choose m : ℤ) * ((n + 1).choose (m + 1) : ℤ), ?_⟩
    push_cast
    linear_combination (-((n + 1).choose (m + 1) : ℤ)) * h

lemma dvd_rel (n m : ℕ) : (n : ℤ) ∣ -(n.choose (m + 1) : ℤ) ^ 2 * (2 * (n : ℤ) - 3 * m - 3) := by
  cases n with
  | zero => simp
  | succ n =>
    have h := congrArg (fun t : ℕ => (t : ℤ)) (Nat.add_one_mul_choose_eq n m)
    push_cast at h
    refine ⟨((n + 1).choose (m + 1) : ℤ) *
      (3 * (n.choose m : ℤ) - 2 * ((n + 1).choose (m + 1) : ℤ)), ?_⟩
    push_cast
    linear_combination (-3 * ((n + 1).choose (m + 1) : ℤ)) * h

lemma col_zero (n m : ℕ) (h : n ≤ m) : ∑ k ∈ range n, (k.choose m : ℤ) ^ 2 = 0 := by
  apply sum_eq_zero
  intro k hk
  rw [mem_range] at hk
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp

lemma sum_even (f : ℕ → ℤ) (hf : ∀ i, i % 2 = 1 → f i = 0) (m : ℕ) :
    ∑ i ∈ range (m + 1), f i = ∑ j ∈ range (m / 2 + 1), f (2 * j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [show (m + 1) / 2 = m / 2 by omega, hf (m + 1) (by omega), add_zero]
    · rw [show (m + 1) / 2 + 1 = m / 2 + 1 + 1 by omega, Finset.sum_range_succ _ (m / 2 + 1)]
      congr 2
      omega

/-- `∑_{i+j=N} C(2i,i) C(2j,j) = 4^N`. -/
lemma conv4 (N : ℕ) :
    ∑ p ∈ antidiagonal N, (Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ) = 4 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hv : ∀ k : ℕ, ((k : ℤ) + 1) * (Nat.centralBinom (k + 1) : ℤ) =
        2 * (2 * (k : ℤ) + 1) * (Nat.centralBinom k : ℤ) := fun k => by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have h1 : ∑ p ∈ antidiagonal (N + 1), (p.1 : ℤ) * ((Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ)) +
        ∑ p ∈ antidiagonal (N + 1), (p.2 : ℤ) * ((Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ)) =
        ((N : ℤ) + 1) * ∑ p ∈ antidiagonal (N + 1), (Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ) := by
      rw [← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro p hp
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      have e : (p.1 : ℤ) + p.2 = (N : ℤ) + 1 := by exact_mod_cast hp
      linear_combination ((Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ)) * e
    have h2 : ∑ p ∈ antidiagonal (N + 1), (p.2 : ℤ) * ((Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ)) =
        ∑ p ∈ antidiagonal (N + 1), (p.1 : ℤ) * ((Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ)) := by
      rw [← Finset.Nat.sum_antidiagonal_swap]
      apply sum_congr rfl
      intro p _
      simp only [Prod.fst_swap, Prod.snd_swap]
      ring
    have h3 : ∑ p ∈ antidiagonal (N + 1), (p.1 : ℤ) * ((Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ)) =
        2 * ∑ p ∈ antidiagonal N, (2 * (p.1 : ℤ) + 1) * ((Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ)) := by
      rw [Finset.Nat.sum_antidiagonal_succ, mul_sum]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      apply sum_congr rfl
      intro p _
      push_cast
      linear_combination (Nat.centralBinom p.2 : ℤ) * hv p.1
    have h4 : ∑ p ∈ antidiagonal N, (2 * (p.2 : ℤ) + 1) * ((Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ)) =
        ∑ p ∈ antidiagonal N, (2 * (p.1 : ℤ) + 1) * ((Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ)) := by
      rw [← Finset.Nat.sum_antidiagonal_swap]
      apply sum_congr rfl
      intro p _
      simp only [Prod.fst_swap, Prod.snd_swap]
      ring
    have h5 : ∑ p ∈ antidiagonal N, (2 * (p.1 : ℤ) + 1) * ((Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ)) +
        ∑ p ∈ antidiagonal N, (2 * (p.2 : ℤ) + 1) * ((Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ)) =
        (2 * (N : ℤ) + 2) * 4 ^ N := by
      rw [← ih, ← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro p hp
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      have e : (p.1 : ℤ) + p.2 = (N : ℤ) := by exact_mod_cast hp
      linear_combination (2 * (Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ)) * e
    have key : ((N : ℤ) + 1) * ∑ p ∈ antidiagonal (N + 1), (Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ) =
        ((N : ℤ) + 1) * 4 ^ (N + 1) := by
      rw [pow_succ]
      linear_combination (-1 : ℤ) * h1 + h2 + 2 * h3 - 2 * h4 + 2 * h5
    exact mul_left_cancel₀ (by positivity) key

open PowerSeries in
lemma assoc4 (c : ℕ → ℤ) (N : ℕ) :
    ∑ p ∈ antidiagonal N, (∑ q ∈ antidiagonal p.1, c q.1 * (Nat.centralBinom q.2 : ℤ)) *
        (Nat.centralBinom p.2 : ℤ) =
      ∑ p ∈ antidiagonal N, c p.1 * 4 ^ p.2 := by
  have hVV : (PowerSeries.mk fun k => (Nat.centralBinom k : ℤ)) * (PowerSeries.mk fun k => (Nat.centralBinom k : ℤ)) =
      PowerSeries.mk fun k => (4 : ℤ) ^ k := by
    ext n
    rw [coeff_mul, coeff_mk]
    simp only [coeff_mk]
    exact conv4 n
  have h := congrArg (coeff N) (mul_assoc (PowerSeries.mk c) (PowerSeries.mk fun k => (Nat.centralBinom k : ℤ))
    (PowerSeries.mk fun k => (Nat.centralBinom k : ℤ)))
  rw [hVV] at h
  simp only [coeff_mul, coeff_mk] at h
  exact h

lemma brec (c E : ℕ → ℤ)
    (hE : ∀ m : ℕ, ((m : ℤ) + 1) * E m = ∑ q ∈ antidiagonal m, c q.1 * (Nat.centralBinom q.2 : ℤ))
    (m : ℕ) :
    ((m : ℤ) + 2) * (∑ p ∈ antidiagonal (m + 1), E p.1 * (Nat.centralBinom p.2 : ℤ)) -
      2 * (2 * (m : ℤ) + 3) * (∑ p ∈ antidiagonal m, E p.1 * (Nat.centralBinom p.2 : ℤ)) =
      c (m + 1) := by
  have hv : ∀ k : ℕ, ((k : ℤ) + 1) * (Nat.centralBinom (k + 1) : ℤ) =
      2 * (2 * (k : ℤ) + 1) * (Nat.centralBinom k : ℤ) := fun k => by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have hterm : ((m : ℤ) + 2) * ∑ p ∈ antidiagonal m, E p.1 * (Nat.centralBinom (p.2 + 1) : ℤ) -
      2 * (2 * (m : ℤ) + 3) * ∑ p ∈ antidiagonal m, E p.1 * (Nat.centralBinom p.2 : ℤ) =
      ∑ p ∈ antidiagonal m, ((p.1 : ℤ) + 1) * E p.1 * (Nat.centralBinom (p.2 + 1) : ℤ) -
        4 * ∑ p ∈ antidiagonal m, ((p.1 : ℤ) + 1) * E p.1 * (Nat.centralBinom p.2 : ℤ) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    have e : (m : ℤ) = p.1 + p.2 := by exact_mod_cast hp.symm
    rw [e]
    linear_combination E p.1 * hv p.2
  have hG : ∀ N : ℕ, ∑ p ∈ antidiagonal N, ((p.1 : ℤ) + 1) * E p.1 * (Nat.centralBinom p.2 : ℤ) =
      ∑ p ∈ antidiagonal N, c p.1 * 4 ^ p.2 := fun N => by
    rw [← assoc4]
    apply sum_congr rfl
    intro p _
    rw [hE]
  have hG1 := hG (m + 1)
  have hG0 := hG m
  rw [Finset.Nat.sum_antidiagonal_succ'] at hG1
  rw [Finset.Nat.sum_antidiagonal_succ'] at hG1
  rw [Finset.Nat.sum_antidiagonal_succ']
  have h4 : ∑ p ∈ antidiagonal m, c p.1 * 4 ^ (p.2 + 1) = 4 * ∑ p ∈ antidiagonal m, c p.1 * 4 ^ p.2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    ring
  simp only [Nat.centralBinom_zero, Nat.cast_one, mul_one, pow_zero] at hG1 ⊢
  push_cast at hG1
  linear_combination hterm + hG1 - 4 * hG0 + h4

lemma abel (c B col : ℕ → ℤ) (h0 : B 0 = c 0)
    (hrec : ∀ m : ℕ, ((m : ℤ) + 2) * B (m + 1) - 2 * (2 * (m : ℤ) + 3) * B m = c (m + 1)) (M : ℕ) :
    ∑ m ∈ range (M + 1), c m * col m =
      ∑ m ∈ range (M + 1), B m * (((m : ℤ) + 1) * col m - 2 * (2 * (m : ℤ) + 3) * col (m + 1)) +
        2 * (2 * (M : ℤ) + 3) * B M * col (M + 1) := by
  induction M with
  | zero =>
    simp only [zero_add, sum_range_one, Nat.cast_zero]
    rw [h0]
    ring
  | succ M ih =>
    rw [Finset.sum_range_succ _ (M + 1), Finset.sum_range_succ _ (M + 1), ih, ← hrec M]
    push_cast
    ring

lemma a_eq (n k : ℕ) (hk : k < n) :
    a k = ∑ j ∈ range n, (-324 : ℤ) ^ j * (Nat.centralBinom j : ℤ) ^ 2 * (k.choose (2 * j) : ℤ) ^ 2 := by
  unfold a
  rw [← sum_range_add_sum_Ico _ (show k + 1 ≤ n by omega)]
  have hz : ∑ j ∈ Ico (k + 1) n,
      (-324 : ℤ) ^ j * (Nat.centralBinom j : ℤ) ^ 2 * (k.choose (2 * j) : ℤ) ^ 2 = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [mem_Ico] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega : k < 2 * j)]
    simp
  rw [hz, add_zero]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  have key : (k.choose j) * ((k - j).choose j) = k.choose (2 * j) * Nat.centralBinom j := by
    by_cases h2 : 2 * j ≤ k
    · rw [Nat.centralBinom_eq_two_mul_choose]
      have := Nat.choose_mul (n := k) (k := 2 * j) (s := j) (by omega)
      rw [show 2 * j - j = j by omega] at this
      exact this.symm
    · rw [Nat.choose_eq_zero_of_lt (by omega : k - j < j),
        Nat.choose_eq_zero_of_lt (by omega : k < 2 * j)]
      simp
  have key' : (k.choose j : ℤ) * ((k - j).choose j : ℤ) =
      (k.choose (2 * j) : ℤ) * (Nat.centralBinom j : ℤ) := by exact_mod_cast key
  calc (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 * (-324) ^ j
      = ((k.choose j : ℤ) * ((k - j).choose j : ℤ)) ^ 2 * (-324) ^ j := by ring
    _ = _ := by rw [key']; ring

lemma part4
    (h3 : ∀ m : ℕ, ((m : ℤ) + 1) ∣ ∑ j ∈ Finset.range (m / 2 + 1),
      (260 * (j : ℤ) + 107) * (-324) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
        ((2 * (m - 2 * j)).choose (m - 2 * j) : ℤ)) :
    ∀ n : ℕ, 1 ≤ n → T n ≡ 0 [ZMOD (n : ℤ)] := by
  intro n hn
  rw [Int.modEq_zero_iff_dvd]
  let c : ℕ → ℤ := fun i => if i % 2 = 0 then
    (260 * ((i / 2 : ℕ) : ℤ) + 107) * (-324) ^ (i / 2) * (Nat.centralBinom (i / 2) : ℤ) ^ 2 else 0
  have hc2 : ∀ j, c (2 * j) = (260 * (j : ℤ) + 107) * (-324) ^ j * (Nat.centralBinom j : ℤ) ^ 2 := by
    intro j
    simp only [c, show 2 * j % 2 = 0 by omega, if_true, show 2 * j / 2 = j by omega]
  have hcodd : ∀ i, i % 2 = 1 → c i = 0 := by
    intro i hi
    simp only [c, show ¬ (i % 2 = 0) by omega, if_false]
  let e : ℕ → ℤ := fun m => ∑ q ∈ antidiagonal m, c q.1 * (Nat.centralBinom q.2 : ℤ)
  have he : ∀ m : ℕ, ((m : ℤ) + 1) ∣ e m := by
    intro m
    have hconv : e m = ∑ j ∈ Finset.range (m / 2 + 1),
        (260 * (j : ℤ) + 107) * (-324) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
          ((2 * (m - 2 * j)).choose (m - 2 * j) : ℤ) := by
      simp only [e]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => c i * (Nat.centralBinom j : ℤ)) m]
      rw [sum_even (fun i => c i * (Nat.centralBinom (m - i) : ℤ))
        (fun i hi => by simp only [hcodd i hi, zero_mul]) m]
      apply sum_congr rfl
      intro j _
      rw [hc2, Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose]
    rw [hconv]
    exact h3 m
  let E : ℕ → ℤ := fun m => e m / ((m : ℤ) + 1)
  have hE : ∀ m : ℕ, ((m : ℤ) + 1) * E m = ∑ q ∈ antidiagonal m, c q.1 * (Nat.centralBinom q.2 : ℤ) :=
    fun m => Int.mul_ediv_cancel' (he m)
  let B : ℕ → ℤ := fun m => ∑ p ∈ antidiagonal m, E p.1 * (Nat.centralBinom p.2 : ℤ)
  have hB0 : B 0 = c 0 := by
    have := hE 0
    simp only [B, Nat.cast_zero, zero_add, one_mul, Finset.Nat.antidiagonal_zero, sum_singleton,
      Nat.centralBinom_zero, Nat.cast_one, mul_one] at this ⊢
    exact this
  have hrec : ∀ m : ℕ, ((m : ℤ) + 2) * B (m + 1) - 2 * (2 * (m : ℤ) + 3) * B m = c (m + 1) :=
    fun m => brec c E hE m
  let col : ℕ → ℤ := fun m => ∑ k ∈ range n, (k.choose m : ℤ) ^ 2
  -- decomposition of T n
  have hT : T n = ∑ j ∈ range n, (-324 : ℤ) ^ j * (Nat.centralBinom j : ℤ) ^ 2 *
        (130 * ((2 * (j : ℤ) + 1) * (n.choose (2 * j + 1) : ℤ) ^ 2)) +
      ∑ j ∈ range n, c (2 * j) * col (2 * j) := by
    have step : T n = ∑ j ∈ range n, (-324 : ℤ) ^ j * (Nat.centralBinom j : ℤ) ^ 2 *
        ∑ k ∈ range n, (260 * (k : ℤ) + 237) * (k.choose (2 * j) : ℤ) ^ 2 := by
      unfold T
      rw [sum_congr rfl (fun k hk => by rw [a_eq n k (mem_range.mp hk)])]
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro k _
      ring
    rw [step, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have hw := wtSum n (2 * j)
    push_cast at hw
    have hsplit : ∑ k ∈ range n, (260 * (k : ℤ) + 237) * (k.choose (2 * j) : ℤ) ^ 2 =
        130 * ∑ k ∈ range n, (2 * (k : ℤ) - 2 * j + 1) * (k.choose (2 * j) : ℤ) ^ 2 +
          (260 * (j : ℤ) + 107) * ∑ k ∈ range n, (k.choose (2 * j) : ℤ) ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      ring
    rw [hsplit, hw, hc2]
    simp only [col]
    ring
  rw [hT]
  apply dvd_add
  · apply dvd_sum
    intro j _
    apply Dvd.dvd.mul_left
    apply Dvd.dvd.mul_left
    have := dvd_wt n (2 * j)
    push_cast at this
    exact this
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hev := sum_even (fun i => c i * col i) (fun i hi => by simp only [hcodd i hi, zero_mul])
      (2 * n' + 1)
    rw [show (2 * n' + 1) / 2 + 1 = n' + 1 by omega] at hev
    rw [← hev, abel c B col hB0 hrec (2 * n' + 1)]
    have hcz : col (2 * n' + 1 + 1) = 0 := col_zero (n' + 1) _ (by omega)
    rw [hcz, mul_zero, add_zero]
    apply dvd_sum
    intro m _
    apply Dvd.dvd.mul_left
    have hr := colRel (n' + 1) m
    have hd := dvd_rel (n' + 1) m
    simp only [col]
    rw [hr]
    exact hd

section cert
variable {P : Type*} [CommRing P] {Base : Type*} [CommSemiring Base] [Algebra Base P]

lemma derivative_inverse (D : Derivation Base P P) (p z : P) (h : p * z = 1) :
    D z = -(D p) * z ^ 2 := by
  have hh := congrArg D h
  rw [Derivation.leibniz, Derivation.map_one_eq_zero] at hh
  simp only [smul_eq_mul] at hh
  linear_combination z * hh - (D z) * h

set_option maxHeartbeats 4000000 in
/-- The rational certificate, for any pair of derivations acting like the Euler operators. -/
lemma cert_alg (D0 D1 : Derivation Base P P) (u v iF : P)
    (hu0 : D0 u = u) (hv0 : D0 v = 0) (hu1 : D1 u = 0) (hv1 : D1 v = v)
    (hF : (-68024448 * u ^ 7 * v ^ 7 - 34012224 * u ^ 6 * v ^ 7 + 64245312 * u ^ 6 * v ^ 6 - 60466176 * u ^ 5 * v ^ 6 - 24420042 * u ^ 5 * v ^ 5 + 22694499 * u ^ 4 * v ^ 5 + 4794633 * u ^ 4 * v ^ 4 + 46656 * u ^ 3 * v ^ 4 - 492318 * u ^ 3 * v ^ 3 - 477576 * u ^ 2 * v ^ 3 + 34065 * u ^ 2 * v ^ 2 + 24912 * u * v ^ 2 - 416 * u * v + 68 * v + 16) * iF = 1) :
    ∃ G H E : P, E = (1564562304 * u ^ 7 * v ^ 6 - 2074745664 * u ^ 6 * v ^ 6 - 1216881792 * u ^ 6 * v ^ 5 + 1107286848 * u ^ 5 * v ^ 5 + 367980246 * u ^ 5 * v ^ 4 + 70642287 * u ^ 4 * v ^ 4 - 53088696 * u ^ 4 * v ^ 3 - 58879872 * u ^ 3 * v ^ 3 + 4578606 * u ^ 3 * v ^ 2 + 3628152 * u ^ 2 * v ^ 2 - 83682 * u ^ 2 * v + 25344 * u * v + 3424 * u - 580) * iF ∧
      (v * (G - (1 - 4 * u ^ 2) * D0 G) + u * (H - (1 + 1296 * v ^ 2) * D1 H) =
        v * (1 - 2 * u * v) * E - 214 * u * v) ∧
      (v * (1 - 4 * u ^ 2) * G + u * (1 + 1296 * v ^ 2) * H =
        v * (1 - 4 * u * v) * E - 260 * u * v) := by
  have hnum : ∀ (D : Derivation Base P P) (n : ℕ) [n.AtLeastTwo],
      D (no_index (OfNat.ofNat n : P)) = 0 := fun D n _ => D.map_natCast n
  have dF0 : D0 (-68024448 * u ^ 7 * v ^ 7 - 34012224 * u ^ 6 * v ^ 7 + 64245312 * u ^ 6 * v ^ 6 - 60466176 * u ^ 5 * v ^ 6 - 24420042 * u ^ 5 * v ^ 5 + 22694499 * u ^ 4 * v ^ 5 + 4794633 * u ^ 4 * v ^ 4 + 46656 * u ^ 3 * v ^ 4 - 492318 * u ^ 3 * v ^ 3 - 477576 * u ^ 2 * v ^ 3 + 34065 * u ^ 2 * v ^ 2 + 24912 * u * v ^ 2 - 416 * u * v + 68 * v + 16) = (-476171136 * u ^ 7 * v ^ 7 - 204073344 * u ^ 6 * v ^ 7 + 385471872 * u ^ 6 * v ^ 6 - 302330880 * u ^ 5 * v ^ 6 - 122100210 * u ^ 5 * v ^ 5 + 90777996 * u ^ 4 * v ^ 5 + 19178532 * u ^ 4 * v ^ 4 + 139968 * u ^ 3 * v ^ 4 - 1476954 * u ^ 3 * v ^ 3 - 955152 * u ^ 2 * v ^ 3 + 68130 * u ^ 2 * v ^ 2 + 24912 * u * v ^ 2 - 416 * u * v) := by
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
      nsmul_eq_mul, hu0, hv0, hnum]
    ring
  have dF1 : D1 (-68024448 * u ^ 7 * v ^ 7 - 34012224 * u ^ 6 * v ^ 7 + 64245312 * u ^ 6 * v ^ 6 - 60466176 * u ^ 5 * v ^ 6 - 24420042 * u ^ 5 * v ^ 5 + 22694499 * u ^ 4 * v ^ 5 + 4794633 * u ^ 4 * v ^ 4 + 46656 * u ^ 3 * v ^ 4 - 492318 * u ^ 3 * v ^ 3 - 477576 * u ^ 2 * v ^ 3 + 34065 * u ^ 2 * v ^ 2 + 24912 * u * v ^ 2 - 416 * u * v + 68 * v + 16) = (-476171136 * u ^ 7 * v ^ 7 - 238085568 * u ^ 6 * v ^ 7 + 385471872 * u ^ 6 * v ^ 6 - 362797056 * u ^ 5 * v ^ 6 - 122100210 * u ^ 5 * v ^ 5 + 113472495 * u ^ 4 * v ^ 5 + 19178532 * u ^ 4 * v ^ 4 + 186624 * u ^ 3 * v ^ 4 - 1476954 * u ^ 3 * v ^ 3 - 1432728 * u ^ 2 * v ^ 3 + 68130 * u ^ 2 * v ^ 2 + 49824 * u * v ^ 2 - 416 * u * v + 68 * v) := by
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
      nsmul_eq_mul, hu1, hv1, hnum]
    ring
  have dN1 : D0 (-2857026816 * u ^ 6 * v ^ 7 + 2567922912 * u ^ 5 * v ^ 6 + 3306744 * u ^ 5 * v ^ 5 - 914550912 * u ^ 4 * v ^ 5 + 1778031 * u ^ 4 * v ^ 4 + 166072032 * u ^ 3 * v ^ 4 - 979776 * u ^ 3 * v ^ 3 - 13973472 * u ^ 2 * v ^ 3 + 56376 * u ^ 2 * v ^ 2 + 953856 * u * v ^ 2 + 9984 * u * v - 580) = (-17142160896 * u ^ 6 * v ^ 7 + 12839614560 * u ^ 5 * v ^ 6 + 16533720 * u ^ 5 * v ^ 5 - 3658203648 * u ^ 4 * v ^ 5 + 7112124 * u ^ 4 * v ^ 4 + 498216096 * u ^ 3 * v ^ 4 - 2939328 * u ^ 3 * v ^ 3 - 27946944 * u ^ 2 * v ^ 3 + 112752 * u ^ 2 * v ^ 2 + 953856 * u * v ^ 2 + 9984 * u * v) := by
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
      nsmul_eq_mul, hu0, hv0, hnum]
    ring
  have dN2 : D1 (13226976 * u ^ 6 * v ^ 6 + 2204496 * u ^ 5 * v ^ 6 + 7112124 * u ^ 5 * v ^ 5 - 1981422 * u ^ 4 * v ^ 5 - 3919104 * u ^ 4 * v ^ 4 + 705672 * u ^ 3 * v ^ 4 + 225504 * u ^ 3 * v ^ 3 - 128142 * u ^ 2 * v ^ 3 + 39936 * u ^ 2 * v ^ 2 + 10782 * u * v ^ 2 - 2320 * u * v - 736 * v) = (79361856 * u ^ 6 * v ^ 6 + 13226976 * u ^ 5 * v ^ 6 + 35560620 * u ^ 5 * v ^ 5 - 9907110 * u ^ 4 * v ^ 5 - 15676416 * u ^ 4 * v ^ 4 + 2822688 * u ^ 3 * v ^ 4 + 676512 * u ^ 3 * v ^ 3 - 384426 * u ^ 2 * v ^ 3 + 79872 * u ^ 2 * v ^ 2 + 21564 * u * v ^ 2 - 2320 * u * v - 736 * v) := by
    simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
      nsmul_eq_mul, hu1, hv1, hnum]
    ring
  have hi0 : D0 iF = -(-476171136 * u ^ 7 * v ^ 7 - 204073344 * u ^ 6 * v ^ 7 + 385471872 * u ^ 6 * v ^ 6 - 302330880 * u ^ 5 * v ^ 6 - 122100210 * u ^ 5 * v ^ 5 + 90777996 * u ^ 4 * v ^ 5 + 19178532 * u ^ 4 * v ^ 4 + 139968 * u ^ 3 * v ^ 4 - 1476954 * u ^ 3 * v ^ 3 - 955152 * u ^ 2 * v ^ 3 + 68130 * u ^ 2 * v ^ 2 + 24912 * u * v ^ 2 - 416 * u * v) * iF ^ 2 := by rw [derivative_inverse D0 _ _ hF, dF0]
  have hi1 : D1 iF = -(-476171136 * u ^ 7 * v ^ 7 - 238085568 * u ^ 6 * v ^ 7 + 385471872 * u ^ 6 * v ^ 6 - 362797056 * u ^ 5 * v ^ 6 - 122100210 * u ^ 5 * v ^ 5 + 113472495 * u ^ 4 * v ^ 5 + 19178532 * u ^ 4 * v ^ 4 + 186624 * u ^ 3 * v ^ 4 - 1476954 * u ^ 3 * v ^ 3 - 1432728 * u ^ 2 * v ^ 3 + 68130 * u ^ 2 * v ^ 2 + 49824 * u * v ^ 2 - 416 * u * v + 68 * v) * iF ^ 2 := by rw [derivative_inverse D1 _ _ hF, dF1]
  refine ⟨(-2857026816 * u ^ 6 * v ^ 7 + 2567922912 * u ^ 5 * v ^ 6 + 3306744 * u ^ 5 * v ^ 5 - 914550912 * u ^ 4 * v ^ 5 + 1778031 * u ^ 4 * v ^ 4 + 166072032 * u ^ 3 * v ^ 4 - 979776 * u ^ 3 * v ^ 3 - 13973472 * u ^ 2 * v ^ 3 + 56376 * u ^ 2 * v ^ 2 + 953856 * u * v ^ 2 + 9984 * u * v - 580) * iF, (13226976 * u ^ 6 * v ^ 6 + 2204496 * u ^ 5 * v ^ 6 + 7112124 * u ^ 5 * v ^ 5 - 1981422 * u ^ 4 * v ^ 5 - 3919104 * u ^ 4 * v ^ 4 + 705672 * u ^ 3 * v ^ 4 + 225504 * u ^ 3 * v ^ 3 - 128142 * u ^ 2 * v ^ 3 + 39936 * u ^ 2 * v ^ 2 + 10782 * u * v ^ 2 - 2320 * u * v - 736 * v) * iF, (1564562304 * u ^ 7 * v ^ 6 - 2074745664 * u ^ 6 * v ^ 6 - 1216881792 * u ^ 6 * v ^ 5 + 1107286848 * u ^ 5 * v ^ 5 + 367980246 * u ^ 5 * v ^ 4 + 70642287 * u ^ 4 * v ^ 4 - 53088696 * u ^ 4 * v ^ 3 - 58879872 * u ^ 3 * v ^ 3 + 4578606 * u ^ 3 * v ^ 2 + 3628152 * u ^ 2 * v ^ 2 - 83682 * u ^ 2 * v + 25344 * u * v + 3424 * u - 580) * iF, rfl, ?_, ?_⟩
  · rw [Derivation.leibniz, Derivation.leibniz, hi0, hi1, dN1, dN2]
    simp only [smul_eq_mul]
    linear_combination (-(214 * u * v * (1 + (-68024448 * u ^ 7 * v ^ 7 - 34012224 * u ^ 6 * v ^ 7 + 64245312 * u ^ 6 * v ^ 6 - 60466176 * u ^ 5 * v ^ 6 - 24420042 * u ^ 5 * v ^ 5 + 22694499 * u ^ 4 * v ^ 5 + 4794633 * u ^ 4 * v ^ 4 + 46656 * u ^ 3 * v ^ 4 - 492318 * u ^ 3 * v ^ 3 - 477576 * u ^ 2 * v ^ 3 + 34065 * u ^ 2 * v ^ 2 + 24912 * u * v ^ 2 - 416 * u * v + 68 * v + 16) * iF) + (-65439518976 * u ^ 8 * v ^ 8 - 107002456704 * u ^ 7 * v ^ 8 + 47360132352 * u ^ 7 * v ^ 7 - 2857026816 * u ^ 6 * v ^ 8 - 41797244160 * u ^ 6 * v ^ 7 - 12690994788 * u ^ 6 * v ^ 6 + 2567922912 * u ^ 5 * v ^ 7 + 19337405886 * u ^ 5 * v ^ 6 + 1526632434 * u ^ 5 * v ^ 5 - 914550912 * u ^ 4 * v ^ 6 - 1070495676 * u ^ 4 * v ^ 5 - 51658884 * u ^ 4 * v ^ 4 + 166072032 * u ^ 3 * v ^ 5 - 35418384 * u ^ 3 * v ^ 4 - 674262 * u ^ 3 * v ^ 3 - 13973472 * u ^ 2 * v ^ 4 - 627120 * u ^ 2 * v ^ 3 + 79748 * u ^ 2 * v ^ 2 + 953856 * u * v ^ 3 - 26504 * u * v ^ 2 - 3424 * u * v) * iF)) * hF
  · linear_combination (-260 * u * v) * hF

end cert

section ps
open MvPowerSeries
variable {R : Type*} [CommRing R]

-- ix m k is the exponent of u^m v^k.
variable (ix : ℕ → ℕ → (Fin 2 →₀ ℕ))
variable (hix : ∀ m k, ix m k = Finsupp.single 0 m + Finsupp.single 1 k)

section idx
include hix

lemma ix_zero (m k : ℕ) : ix m k 0 = m := by simp [hix]

lemma ix_one (m k : ℕ) : ix m k 1 = k := by simp [hix]

lemma ix_eta (d : Fin 2 →₀ ℕ) : ix (d 0) (d 1) = d := by
  ext i
  fin_cases i
  · exact ix_zero ix hix _ _
  · exact ix_one ix hix _ _

lemma ix_succ_left (m k : ℕ) : ix (m + 1) k = Finsupp.single 0 1 + ix m k := by
  ext i
  fin_cases i <;> simp [hix] <;> omega

lemma ix_succ_right (m k : ℕ) : ix m (k + 1) = Finsupp.single 1 1 + ix m k := by
  ext i
  fin_cases i <;> simp [hix] <;> omega

lemma cu_succ (m k : ℕ) (f : MvPowerSeries (Fin 2) R) :
    coeff (ix (m + 1) k) ((X 0 : MvPowerSeries (Fin 2) R) * f) = coeff (ix m k) f := by
  rw [X_def, ix_succ_left ix hix, coeff_add_monomial_mul, one_mul]

lemma cv_succ (m k : ℕ) (f : MvPowerSeries (Fin 2) R) :
    coeff (ix m (k + 1)) ((X 1 : MvPowerSeries (Fin 2) R) * f) = coeff (ix m k) f := by
  rw [X_def, ix_succ_right ix hix, coeff_add_monomial_mul, one_mul]

lemma cu_zero (k : ℕ) (f : MvPowerSeries (Fin 2) R) :
    coeff (ix 0 k) ((X 0 : MvPowerSeries (Fin 2) R) * f) = 0 := by
  rw [X_def, coeff_monomial_mul, if_neg]
  intro h
  have h0 := h 0
  simp [hix] at h0

lemma cv_zero (m : ℕ) (f : MvPowerSeries (Fin 2) R) :
    coeff (ix m 0) ((X 1 : MvPowerSeries (Fin 2) R) * f) = 0 := by
  rw [X_def, coeff_monomial_mul, if_neg]
  intro h
  have h0 := h 1
  simp [hix] at h0

end idx

lemma c_ofNat (d : Fin 2 →₀ ℕ) (n : ℕ) [n.AtLeastTwo] (F : MvPowerSeries (Fin 2) R) :
    coeff d ((OfNat.ofNat n : MvPowerSeries (Fin 2) R) * F) = (OfNat.ofNat n : R) * coeff d F := by
  have e : (OfNat.ofNat n : MvPowerSeries (Fin 2) R) = C (OfNat.ofNat n : R) := (map_ofNat C n).symm
  rw [e, coeff_C_mul]

lemma c2 (d : Fin 2 →₀ ℕ) (F : MvPowerSeries (Fin 2) R) :
    coeff d (2 * F) = 2 * coeff d F := c_ofNat d 2 F
lemma c4 (d : Fin 2 →₀ ℕ) (F : MvPowerSeries (Fin 2) R) :
    coeff d (4 * F) = 4 * coeff d F := c_ofNat d 4 F
lemma c214 (d : Fin 2 →₀ ℕ) (F : MvPowerSeries (Fin 2) R) :
    coeff d (214 * F) = 214 * coeff d F := c_ofNat d 214 F
lemma c260 (d : Fin 2 →₀ ℕ) (F : MvPowerSeries (Fin 2) R) :
    coeff d (260 * F) = 260 * coeff d F := c_ofNat d 260 F
lemma c1296 (d : Fin 2 →₀ ℕ) (F : MvPowerSeries (Fin 2) R) :
    coeff d (1296 * F) = 1296 * coeff d F := c_ofNat d 1296 F

lemma coeff_X_mul_pderiv (i : Fin 2) (d : Fin 2 →₀ ℕ) (f : MvPowerSeries (Fin 2) R) :
    coeff d ((X i : MvPowerSeries (Fin 2) R) * pderiv R i f) = (d i : R) * coeff d f := by
  rw [X_def, coeff_monomial_mul]
  split_ifs with h
  · rw [coeff_pderiv, one_mul]
    have e : d - Finsupp.single i 1 + Finsupp.single i 1 = d := tsub_add_cancel_of_le h
    rw [e]
    have h1 : 1 ≤ d i := by simpa using h i
    have e2n : (d - Finsupp.single i 1 : Fin 2 →₀ ℕ) i + 1 = d i := by
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      omega
    have e2 : (((d - Finsupp.single i 1 : Fin 2 →₀ ℕ) i : ℕ) : R) + 1 = (d i : R) := by
      rw [← e2n]
      push_cast
      ring
    rw [e2]
    ring
  · have h1 : d i = 0 := by
      by_contra hne
      apply h
      intro j
      by_cases hj : j = i
      · subst hj
        simp
        omega
      · simp [Finsupp.single_eq_of_ne hj]
    rw [h1]
    simp

-- th 0 and th 1 are the Euler operators u d/du and v d/dv.
variable (th : Fin 2 → Derivation R (MvPowerSeries (Fin 2) R) (MvPowerSeries (Fin 2) R))
variable (hth : ∀ i, th i = (X i : MvPowerSeries (Fin 2) R) • pderiv R i)

section euler
include hth

lemma th_apply (i : Fin 2) (f : MvPowerSeries (Fin 2) R) :
    th i f = (X i : MvPowerSeries (Fin 2) R) * pderiv R i f := by
  rw [hth]
  rfl

lemma th_X_self (i : Fin 2) : th i (X i : MvPowerSeries (Fin 2) R) = X i := by
  rw [th_apply th hth, pderiv_X_self, mul_one]

lemma th_X_ne {i j : Fin 2} (h : j ≠ i) : th i (X j : MvPowerSeries (Fin 2) R) = 0 := by
  rw [th_apply th hth, pderiv_X_of_ne h, mul_zero]

lemma coeff_th (i : Fin 2) (d : Fin 2 →₀ ℕ) (f : MvPowerSeries (Fin 2) R) :
    coeff d (th i f) = (d i : R) * coeff d f := by
  rw [th_apply th hth]
  exact coeff_X_mul_pderiv i d f

end euler

section xi
variable (cx cy : ℕ → R) (xi : MvPowerSeries (Fin 2) R)
variable (hxi : ∀ m k, coeff (ix m k) xi = cx m * cy k)
variable (hcx1 : cx 1 = 0) (hcx : ∀ i : ℕ, ((i : R) + 2) * cx (i + 2) = 4 * ((i : R) + 1) * cx i)
variable (hcy1 : cy 1 = 0)
variable (hcy : ∀ j : ℕ, ((j : R) + 2) * cy (j + 2) = -1296 * ((j : R) + 1) * cy j)

include hix hth hxi hcx1 hcx in
lemma pdeA : th 0 xi - 4 * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 0 : MvPowerSeries (Fin 2) R) * th 0 xi)) =
    4 * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 0 : MvPowerSeries (Fin 2) R) * xi)) := by
  ext d
  rw [← ix_eta ix hix d]
  generalize d 0 = m
  generalize d 1 = k
  rw [map_sub, c4, c4]
  rcases m with _ | m
  · rw [cu_zero ix hix, cu_zero ix hix, coeff_th th hth, ix_zero ix hix]
    simp
  rcases m with _ | i
  · simp only [cu_succ ix hix, cu_zero ix hix, coeff_th th hth, ix_zero ix hix, hxi, hcx1]
    simp
  · simp only [cu_succ ix hix, coeff_th th hth, ix_zero ix hix, hxi]
    push_cast
    linear_combination cy k * hcx i

include hix hth hxi hcy1 hcy in
lemma pdeB : th 1 xi + 1296 * ((X 1 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) * th 1 xi)) =
    -(1296 * ((X 1 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) * xi))) := by
  ext d
  rw [← ix_eta ix hix d]
  generalize d 0 = m
  generalize d 1 = k
  rw [map_add, map_neg, c1296, c1296]
  rcases k with _ | k
  · rw [cv_zero ix hix, cv_zero ix hix, coeff_th th hth, ix_one ix hix]
    simp
  rcases k with _ | j
  · simp only [cv_succ ix hix, cv_zero ix hix, coeff_th th hth, ix_one ix hix, hxi, hcy1]
    simp
  · simp only [cv_succ ix hix, coeff_th th hth, ix_one ix hix, hxi]
    push_cast
    linear_combination cx m * hcy j

include hix hth hxi hcx1 hcx in
/-- Integration by parts in `u`. -/
lemma ibpA (S : MvPowerSeries (Fin 2) R) (m : ℕ) :
    coeff (ix (m + 1) m) (((C (m : R) + 1) * S -
      4 * C (m : R) * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 0 : MvPowerSeries (Fin 2) R) * S)) -
      (th 0 S - 4 * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 0 : MvPowerSeries (Fin 2) R) * th 0 S)))) * xi) = 0 := by
  have hL : th 0 (S * xi) = S * th 0 xi + xi * th 0 S := by
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
  have hP := pdeA ix hix th hth cx cy xi hxi hcx1 hcx
  have key : ((C (m : R) + 1) * S -
      4 * C (m : R) * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 0 : MvPowerSeries (Fin 2) R) * S)) -
      (th 0 S - 4 * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 0 : MvPowerSeries (Fin 2) R) * th 0 S)))) * xi =
      C (m : R) * (S * xi) + S * xi - th 0 (S * xi) +
        4 * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 0 : MvPowerSeries (Fin 2) R) * th 0 (S * xi))) -
        4 * (C (m : R) * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 0 : MvPowerSeries (Fin 2) R) * (S * xi)))) +
        4 * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 0 : MvPowerSeries (Fin 2) R) * (S * xi))) := by
    rw [hL]
    linear_combination S * hP
  rw [key]
  rcases m with _ | j
  · simp only [map_add, map_sub, coeff_C_mul, c4, coeff_th th hth, ix_zero ix hix, cu_succ ix hix, cu_zero ix hix]
    push_cast
    ring
  · simp only [map_add, map_sub, coeff_C_mul, c4, coeff_th th hth, ix_zero ix hix, cu_succ ix hix]
    push_cast
    ring

include hix hth hxi hcy1 hcy in
/-- Integration by parts in `v`. -/
lemma ibpB (S : MvPowerSeries (Fin 2) R) (m : ℕ) :
    coeff (ix m (m + 1)) (((C (m : R) + 1) * S +
      1296 * C (m : R) * ((X 1 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) * S)) -
      (th 1 S + 1296 * ((X 1 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) * th 1 S)))) * xi) = 0 := by
  have hL : th 1 (S * xi) = S * th 1 xi + xi * th 1 S := by
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
  have hP := pdeB ix hix th hth cx cy xi hxi hcy1 hcy
  have key : ((C (m : R) + 1) * S +
      1296 * C (m : R) * ((X 1 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) * S)) -
      (th 1 S + 1296 * ((X 1 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) * th 1 S)))) * xi =
      C (m : R) * (S * xi) + S * xi - th 1 (S * xi) -
        1296 * ((X 1 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) * th 1 (S * xi))) +
        1296 * (C (m : R) * ((X 1 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) * (S * xi)))) -
        1296 * ((X 1 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) * (S * xi))) := by
    rw [hL]
    linear_combination S * hP
  rw [key]
  rcases m with _ | j
  · simp only [map_add, map_sub, coeff_C_mul, c1296, coeff_th th hth, ix_one ix hix, cv_succ ix hix, cv_zero ix hix]
    push_cast
    ring
  · simp only [map_add, map_sub, coeff_C_mul, c1296, coeff_th th hth, ix_one ix hix, cv_succ ix hix]
    push_cast
    ring

variable (G H E : MvPowerSeries (Fin 2) R)
variable (I0 : (X 1 : MvPowerSeries (Fin 2) R) * (G - (1 - 4 * (X 0 : MvPowerSeries (Fin 2) R) ^ 2) * th 0 G) +
    (X 0 : MvPowerSeries (Fin 2) R) * (H - (1 + 1296 * (X 1 : MvPowerSeries (Fin 2) R) ^ 2) * th 1 H) =
  (X 1 : MvPowerSeries (Fin 2) R) * (1 - 2 * (X 0 : MvPowerSeries (Fin 2) R) * (X 1 : MvPowerSeries (Fin 2) R)) * E -
    214 * (X 0 : MvPowerSeries (Fin 2) R) * (X 1 : MvPowerSeries (Fin 2) R))
variable (I1 : (X 1 : MvPowerSeries (Fin 2) R) * (1 - 4 * (X 0 : MvPowerSeries (Fin 2) R) ^ 2) * G +
    (X 0 : MvPowerSeries (Fin 2) R) * (1 + 1296 * (X 1 : MvPowerSeries (Fin 2) R) ^ 2) * H =
  (X 1 : MvPowerSeries (Fin 2) R) * (1 - 4 * (X 0 : MvPowerSeries (Fin 2) R) * (X 1 : MvPowerSeries (Fin 2) R)) * E -
    260 * (X 0 : MvPowerSeries (Fin 2) R) * (X 1 : MvPowerSeries (Fin 2) R))

include hix hth hxi hcx1 hcx hcy1 hcy I0 I1 in
/-- The coefficient form of the certificate: a recursion for the moments. -/
lemma star_coeff (m : ℕ) :
    ((m : R) + 1) * coeff (ix (m + 1) m) (E * xi) -
      (2 + 4 * (m : R)) * coeff (ix m m) ((X 1 : MvPowerSeries (Fin 2) R) * (E * xi)) -
      (214 + 260 * (m : R)) * (cx m * cy m) = 0 := by
  have hA := ibpA ix hix th hth cx cy xi hxi hcx1 hcx G m
  have hB := ibpB ix hix th hth cx cy xi hxi hcy1 hcy H m
  have hstar : (X 1 : MvPowerSeries (Fin 2) R) * (((C (m : R) + 1) * G -
      4 * C (m : R) * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 0 : MvPowerSeries (Fin 2) R) * G)) -
      (th 0 G - 4 * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 0 : MvPowerSeries (Fin 2) R) * th 0 G)))) * xi) +
      (X 0 : MvPowerSeries (Fin 2) R) * (((C (m : R) + 1) * H +
      1296 * C (m : R) * ((X 1 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) * H)) -
      (th 1 H + 1296 * ((X 1 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) * th 1 H)))) * xi) =
      C (m : R) * ((X 1 : MvPowerSeries (Fin 2) R) * (E * xi)) + (X 1 : MvPowerSeries (Fin 2) R) * (E * xi) -
      2 * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) *
        ((X 1 : MvPowerSeries (Fin 2) R) * (E * xi)))) -
      4 * (C (m : R) * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) *
        ((X 1 : MvPowerSeries (Fin 2) R) * (E * xi))))) -
      214 * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) * xi)) -
      260 * (C (m : R) * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) * xi))) := by
    linear_combination xi * I0 + C (m : R) * xi * I1
  have hc := congrArg (coeff (ix (m + 1) (m + 1))) hstar
  simp only [map_add, map_sub, cv_succ ix hix, cu_succ ix hix, coeff_C_mul, c2, c4, c214, c260, hxi] at hc
  linear_combination -hc + hA + hB

end xi
end ps

section conv
open PowerSeries
variable {R : Type*} [CommRing R]

lemma p2 (k : ℕ) (F : R⟦X⟧) : coeff k (2 * F) = 2 * coeff k F := by
  have e : (2 : R⟦X⟧) = C (2 : R) := (map_ofNat C 2).symm
  rw [e, coeff_C_mul]

lemma p4 (k : ℕ) (F : R⟦X⟧) : coeff k (4 * F) = 4 * coeff k F := by
  have e : (4 : R⟦X⟧) = C (4 : R) := (map_ofNat C 4).symm
  rw [e, coeff_C_mul]

lemma p6 (k : ℕ) (F : R⟦X⟧) : coeff k (6 * F) = 6 * coeff k F := by
  have e : (6 : R⟦X⟧) = C (6 : R) := (map_ofNat C 6).symm
  rw [e, coeff_C_mul]

lemma coeff_X_mul_D (f : R⟦X⟧) (n : ℕ) :
    coeff n (X * derivative R f) = (n : R) * coeff n f := by
  rcases n with _ | k
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

lemma hW_lem : (1 - 4 * X) * derivative R (PowerSeries.mk fun n => (Nat.centralBinom n : R)) =
    2 * (PowerSeries.mk fun n => (Nat.centralBinom n : R)) := by
  ext n
  rw [sub_mul, one_mul, mul_assoc, map_sub, p4, p2, coeff_derivative, coeff_mk, coeff_mk]
  rcases n with _ | k
  · rw [coeff_zero_X_mul]
    have h1 : Nat.centralBinom 1 = 2 := rfl
    simp [h1]
  · rw [coeff_succ_X_mul, coeff_derivative, coeff_mk]
    have h1 := congrArg (Nat.cast : ℕ → R) (Nat.succ_mul_centralBinom_succ (k + 1))
    push_cast at h1
    push_cast
    linear_combination h1

lemma hD_lem : derivative R (1 - 4 * X : R⟦X⟧) = -4 := by
  have h4 : derivative R (4 : R⟦X⟧) = 0 := (derivative R).map_natCast 4
  rw [map_sub, (derivative R).leibniz, derivative_X, h4, derivative_one]
  simp

lemma hc_lem (β c : ℕ → R) (h0 : β 0 = c 0)
    (hrec : ∀ j : ℕ, ((j : R) + 2) * β (j + 1) - 2 * (2 * (j : R) + 3) * β j = c (j + 1)) :
    PowerSeries.mk c = (1 - 4 * X) * derivative R (X * PowerSeries.mk β) - 2 * (X * PowerSeries.mk β) := by
  have hl : derivative R (X * PowerSeries.mk β) = X * derivative R (PowerSeries.mk β) + PowerSeries.mk β := by
    rw [(derivative R).leibniz, derivative_X]
    simp only [smul_eq_mul, mul_one]
  rw [hl, show (1 - 4 * X) * (X * derivative R (PowerSeries.mk β) + PowerSeries.mk β) - 2 * (X * PowerSeries.mk β) =
    PowerSeries.mk β + X * derivative R (PowerSeries.mk β) - X * (6 * PowerSeries.mk β + 4 * (X * derivative R (PowerSeries.mk β))) by ring]
  ext n
  rcases n with _ | k
  · simp [h0]
  · rw [map_sub, map_add, coeff_X_mul_D, coeff_succ_X_mul, map_add, p6, p4, coeff_X_mul_D]
    simp only [coeff_mk]
    have := hrec k
    push_cast
    linear_combination -this

lemma key_lem (B : R⟦X⟧) :
    derivative R (X * (B * ((1 - 4 * X) * PowerSeries.mk fun n => (Nat.centralBinom n : R)))) =
      ((1 - 4 * X) * derivative R (X * B) - 2 * (X * B)) * (PowerSeries.mk fun n => (Nat.centralBinom n : R)) := by
  rw [show X * (B * ((1 - 4 * X) * PowerSeries.mk fun n => (Nat.centralBinom n : R))) =
      (X * B) * ((1 - 4 * X) * PowerSeries.mk fun n => (Nat.centralBinom n : R)) by ring,
    (derivative R).leibniz (X * B), (derivative R).leibniz (1 - 4 * X), hD_lem]
  simp only [smul_eq_mul]
  linear_combination (X * B) * (hW_lem (R := R))

/-- Undoing the convolution with `C(2n,n)`. -/
lemma conv_back (β c : ℕ → R) (h0 : β 0 = c 0)
    (hrec : ∀ j : ℕ, ((j : R) + 2) * β (j + 1) - 2 * (2 * (j : R) + 3) * β j = c (j + 1)) (l : ℕ) :
    ∃ y : R, ∑ p ∈ antidiagonal l, c p.1 * (Nat.centralBinom p.2 : R) = ((l : R) + 1) * y := by
  refine ⟨coeff l (PowerSeries.mk β * ((1 - 4 * X) * PowerSeries.mk fun n => (Nat.centralBinom n : R))), ?_⟩
  have hm := coeff_mul l (PowerSeries.mk c) (PowerSeries.mk fun n => (Nat.centralBinom n : R))
  simp only [coeff_mk] at hm
  rw [← hm, hc_lem β c h0 hrec, ← key_lem (PowerSeries.mk β), coeff_derivative, coeff_succ_X_mul]
  ring

end conv

/-- The two-adic part. -/
lemma two_part (t : ℕ) : ∀ k n : ℕ, 2 ^ t ∣ n + k + 1 → 2 ^ t ∣ 2 ^ k * Nat.centralBinom n := by
  intro k
  induction k with
  | zero =>
    intro n h
    simpa using h.trans (Nat.succ_dvd_centralBinom n)
  | succ k ih =>
    intro n h
    have h1 := ih (n + 1) (by rwa [show n + 1 + k + 1 = n + (k + 1) + 1 by ring])
    have e : 2 ^ (k + 1) * Nat.centralBinom n * (2 * n + 1) =
        2 ^ k * Nat.centralBinom (n + 1) * (n + 1) := by
      have := Nat.succ_mul_centralBinom_succ n
      calc 2 ^ (k + 1) * Nat.centralBinom n * (2 * n + 1)
          = 2 ^ k * (2 * (2 * n + 1) * Nat.centralBinom n) := by ring
        _ = 2 ^ k * ((n + 1) * Nat.centralBinom (n + 1)) := by rw [this]
        _ = 2 ^ k * Nat.centralBinom (n + 1) * (n + 1) := by ring
    have h2 : 2 ^ t ∣ 2 ^ (k + 1) * Nat.centralBinom n * (2 * n + 1) := by
      rw [e]
      exact Dvd.dvd.mul_right h1 _
    have hcop : Nat.Coprime (2 ^ t) (2 * n + 1) := by
      apply Nat.Coprime.pow_left
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      omega
    exact hcop.dvd_of_dvd_mul_right h2

section final
open MvPowerSeries

lemma cx_one (R : Type*) [CommRing R] (cx : ℕ → R)
    (hcxd : ∀ i, cx i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : R) else 0) : cx 1 = 0 := by
  rw [hcxd]
  simp

lemma cy_one (R : Type*) [CommRing R] (cy : ℕ → R)
    (hcyd : ∀ i, cy i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : R) * (-324) ^ (i / 2) else 0) :
    cy 1 = 0 := by
  rw [hcyd]
  simp

lemma cb_succ (R : Type*) [CommRing R] (j : ℕ) :
    ((j : R) + 1) * (Nat.centralBinom (j + 1) : R) = 2 * (2 * (j : R) + 1) * (Nat.centralBinom j : R) := by
  have h := congrArg (Nat.cast : ℕ → R) (Nat.succ_mul_centralBinom_succ j)
  push_cast at h
  exact h

lemma cx_rec (R : Type*) [CommRing R] (cx : ℕ → R)
    (hcxd : ∀ i, cx i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : R) else 0) (i : ℕ) :
    ((i : R) + 2) * cx (i + 2) = 4 * ((i : R) + 1) * cx i := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · simp only [hcxd, show (2 * j + 2) % 2 = 0 by omega, show 2 * j % 2 = 0 by omega, if_true,
      show (2 * j + 2) / 2 = j + 1 by omega, show 2 * j / 2 = j by omega]
    push_cast
    linear_combination 2 * cb_succ R j
  · simp only [hcxd, show (2 * j + 1 + 2) % 2 = 1 by omega, show (2 * j + 1) % 2 = 1 by omega]
    simp

lemma cy_rec (R : Type*) [CommRing R] (cy : ℕ → R)
    (hcyd : ∀ i, cy i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : R) * (-324) ^ (i / 2) else 0)
    (i : ℕ) : ((i : R) + 2) * cy (i + 2) = -1296 * ((i : R) + 1) * cy i := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · simp only [hcyd, show (2 * j + 2) % 2 = 0 by omega, show 2 * j % 2 = 0 by omega, if_true,
      show (2 * j + 2) / 2 = j + 1 by omega, show 2 * j / 2 = j by omega]
    push_cast
    linear_combination (-648 : R) * (-324) ^ j * cb_succ R j
  · simp only [hcyd, show (2 * j + 1 + 2) % 2 = 1 by omega, show (2 * j + 1) % 2 = 1 by omega]
    simp

lemma cprime_eq (R : Type*) [CommRing R] (cx cy : ℕ → R) (cI : ℕ → ℤ)
    (hcxd : ∀ i, cx i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : R) else 0)
    (hcyd : ∀ i, cy i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : R) * (-324) ^ (i / 2) else 0)
    (hcI : ∀ i, cI i = if i % 2 = 0 then
      (260 * ((i / 2 : ℕ) : ℤ) + 107) * (-324) ^ (i / 2) * (Nat.centralBinom (i / 2) : ℤ) ^ 2 else 0)
    (i : ℕ) : (214 + 260 * (i : R)) * (cx i * cy i) = 2 * ((cI i : ℤ) : R) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · simp only [hcxd, hcyd, hcI, show 2 * j % 2 = 0 by omega, if_true, show 2 * j / 2 = j by omega]
    push_cast
    ring
  · simp only [hcxd, hcyd, hcI, show (2 * j + 1) % 2 = 1 by omega]
    simp

/-- `Ft` is a unit when `16` is. -/
lemma ft_unit (R : Type*) [CommRing R] (w : Rˣ) (hw : (w : R) = 16) :
    ∃ iF : MvPowerSeries (Fin 2) R, (-68024448 * (X 0 : MvPowerSeries (Fin 2) R) ^ 7 * (X 1 : MvPowerSeries (Fin 2) R) ^ 7 - 34012224 * (X 0 : MvPowerSeries (Fin 2) R) ^ 6 * (X 1 : MvPowerSeries (Fin 2) R) ^ 7 + 64245312 * (X 0 : MvPowerSeries (Fin 2) R) ^ 6 * (X 1 : MvPowerSeries (Fin 2) R) ^ 6 - 60466176 * (X 0 : MvPowerSeries (Fin 2) R) ^ 5 * (X 1 : MvPowerSeries (Fin 2) R) ^ 6 - 24420042 * (X 0 : MvPowerSeries (Fin 2) R) ^ 5 * (X 1 : MvPowerSeries (Fin 2) R) ^ 5 + 22694499 * (X 0 : MvPowerSeries (Fin 2) R) ^ 4 * (X 1 : MvPowerSeries (Fin 2) R) ^ 5 + 4794633 * (X 0 : MvPowerSeries (Fin 2) R) ^ 4 * (X 1 : MvPowerSeries (Fin 2) R) ^ 4 + 46656 * (X 0 : MvPowerSeries (Fin 2) R) ^ 3 * (X 1 : MvPowerSeries (Fin 2) R) ^ 4 - 492318 * (X 0 : MvPowerSeries (Fin 2) R) ^ 3 * (X 1 : MvPowerSeries (Fin 2) R) ^ 3 - 477576 * (X 0 : MvPowerSeries (Fin 2) R) ^ 2 * (X 1 : MvPowerSeries (Fin 2) R) ^ 3 + 34065 * (X 0 : MvPowerSeries (Fin 2) R) ^ 2 * (X 1 : MvPowerSeries (Fin 2) R) ^ 2 + 24912 * (X 0 : MvPowerSeries (Fin 2) R) * (X 1 : MvPowerSeries (Fin 2) R) ^ 2 - 416 * (X 0 : MvPowerSeries (Fin 2) R) * (X 1 : MvPowerSeries (Fin 2) R) + 68 * (X 1 : MvPowerSeries (Fin 2) R) + 16) * iF = 1 := by
  refine ⟨invOfUnit _ w, mul_invOfUnit _ w ?_⟩
  have h16 : constantCoeff (16 : MvPowerSeries (Fin 2) R) = 16 := map_ofNat _ 16
  rw [hw]
  simp [constantCoeff_X, h16]

/-- The odd part: `o ∣ e(m)` for odd `o` dividing `m + 1`. -/
lemma odd_part (o : ℕ) (ho : Odd o) (m : ℕ) (hm : (o : ℤ) ∣ (m : ℤ) + 1) (cI : ℕ → ℤ)
    (hcI : ∀ i, cI i = if i % 2 = 0 then
      (260 * ((i / 2 : ℕ) : ℤ) + 107) * (-324) ^ (i / 2) * (Nat.centralBinom (i / 2) : ℤ) ^ 2 else 0) :
    (o : ℤ) ∣ ∑ q ∈ antidiagonal m, cI q.1 * (Nat.centralBinom q.2 : ℤ) := by
  obtain ⟨r, hr⟩ := ho
  have h0 : ((2 * r + 1 : ℕ) : ZMod o) = 0 := by
    rw [← hr]
    exact ZMod.natCast_self o
  have h2 : (2 : ZMod o) * (-(r : ZMod o)) = 1 := by
    push_cast at h0
    linear_combination -h0
  have h16 : (16 : ZMod o) * (-(r : ZMod o)) ^ 4 = 1 := by
    linear_combination ((2 : ZMod o) ^ 3 * (-(r : ZMod o)) ^ 3 + (2 : ZMod o) ^ 2 * (-(r : ZMod o)) ^ 2 +
      2 * (-(r : ZMod o)) + 1) * h2
  obtain ⟨w, hw⟩ : ∃ w : (ZMod o)ˣ, (w : ZMod o) = 16 :=
    ⟨⟨16, (-(r : ZMod o)) ^ 4, h16, by rw [mul_comm]; exact h16⟩, rfl⟩
  obtain ⟨ix, hix⟩ : ∃ ix : ℕ → ℕ → (Fin 2 →₀ ℕ),
      ∀ m k, ix m k = Finsupp.single 0 m + Finsupp.single 1 k := ⟨_, fun _ _ => rfl⟩
  obtain ⟨th, hth⟩ : ∃ th : Fin 2 → Derivation (ZMod o) (MvPowerSeries (Fin 2) (ZMod o))
      (MvPowerSeries (Fin 2) (ZMod o)),
      ∀ i, th i = (X i : MvPowerSeries (Fin 2) (ZMod o)) • pderiv (ZMod o) i := ⟨_, fun _ => rfl⟩
  obtain ⟨cx, hcxd⟩ : ∃ cx : ℕ → ZMod o,
      ∀ i, cx i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : ZMod o) else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨cy, hcyd⟩ : ∃ cy : ℕ → ZMod o,
      ∀ i, cy i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : ZMod o) * (-324) ^ (i / 2) else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨xi, hxi⟩ : ∃ xi : MvPowerSeries (Fin 2) (ZMod o), ∀ m k, coeff (ix m k) xi = cx m * cy k :=
    ⟨fun d => cx (d 0) * cy (d 1), fun m k => by
      show cx (ix m k 0) * cy (ix m k 1) = _
      rw [ix_zero ix hix, ix_one ix hix]⟩
  obtain ⟨iF, hF⟩ := ft_unit (ZMod o) w hw
  obtain ⟨G, H, E, -, I0, I1⟩ := cert_alg (th 0) (th 1) (X 0 : MvPowerSeries (Fin 2) (ZMod o)) (X 1) iF
    (th_X_self th hth 0) (th_X_ne th hth (by decide)) (th_X_ne th hth (by decide)) (th_X_self th hth 1) hF
  have star := star_coeff ix hix th hth cx cy xi hxi (cx_one _ cx hcxd) (cx_rec _ cx hcxd)
    (cy_one _ cy hcyd) (cy_rec _ cy hcyd) G H E I0 I1
  obtain ⟨y, hy⟩ := conv_back
    (fun j => coeff (ix (j + 1) j) (E * xi))
    (fun i => (214 + 260 * (i : ZMod o)) * (cx i * cy i))
    (by
      have s := star 0
      rw [cv_zero ix hix] at s
      push_cast at s ⊢
      linear_combination s)
    (by
      intro j
      have s := star (j + 1)
      rw [cv_succ ix hix] at s
      push_cast at s ⊢
      linear_combination s) m
  have hm1 : ((m : ZMod o) + 1) = 0 := by
    have := (CharP.intCast_eq_zero_iff (ZMod o) o ((m : ℤ) + 1)).mpr hm
    push_cast at this
    exact this
  rw [hm1, zero_mul] at hy
  have e1 : ∑ p ∈ antidiagonal m, (214 + 260 * (p.1 : ZMod o)) * (cx p.1 * cy p.1) *
      (Nat.centralBinom p.2 : ZMod o) =
      2 * (((∑ q ∈ antidiagonal m, cI q.1 * (Nat.centralBinom q.2 : ℤ) : ℤ)) : ZMod o) := by
    push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    rw [cprime_eq (ZMod o) cx cy cI hcxd hcyd hcI]
    ring
  rw [e1] at hy
  have hz : (((∑ q ∈ antidiagonal m, cI q.1 * (Nat.centralBinom q.2 : ℤ) : ℤ)) : ZMod o) = 0 := by
    linear_combination (-(r : ZMod o)) * hy -
      (((∑ q ∈ antidiagonal m, cI q.1 * (Nat.centralBinom q.2 : ℤ) : ℤ)) : ZMod o) * h2
  exact (CharP.intCast_eq_zero_iff (ZMod o) o _).mp hz

/-- H3 of the first version of this reduction, now proved. -/
lemma h3_holds : ∀ m : ℕ, ((m : ℤ) + 1) ∣ ∑ j ∈ Finset.range (m / 2 + 1),
    (260 * (j : ℤ) + 107) * (-324) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
      ((2 * (m - 2 * j)).choose (m - 2 * j) : ℤ) := by
  intro m
  obtain ⟨t, o, ho, hmo⟩ := Nat.exists_eq_two_pow_mul_odd (n := m + 1) (by omega)
  have hmz : (m : ℤ) + 1 = 2 ^ t * (o : ℤ) := by exact_mod_cast hmo
  obtain ⟨cI, hcI⟩ : ∃ cI : ℕ → ℤ, ∀ i, cI i = if i % 2 = 0 then
      (260 * ((i / 2 : ℕ) : ℤ) + 107) * (-324) ^ (i / 2) * (Nat.centralBinom (i / 2) : ℤ) ^ 2 else 0 :=
    ⟨_, fun _ => rfl⟩
  have hconv : ∑ q ∈ antidiagonal m, cI q.1 * (Nat.centralBinom q.2 : ℤ) =
      ∑ j ∈ Finset.range (m / 2 + 1), (260 * (j : ℤ) + 107) * (-324) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
        ((2 * (m - 2 * j)).choose (m - 2 * j) : ℤ) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => cI i * (Nat.centralBinom j : ℤ)) m]
    rw [sum_even (fun i => cI i * (Nat.centralBinom (m - i) : ℤ))
      (fun i hi => by simp only [hcI, show ¬ (i % 2 = 0) by omega, if_false, zero_mul]) m]
    apply sum_congr rfl
    intro j _
    simp only [hcI, show 2 * j % 2 = 0 by omega, if_true, show 2 * j / 2 = j by omega]
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose]
  have hodd : (o : ℤ) ∣ ∑ j ∈ Finset.range (m / 2 + 1), (260 * (j : ℤ) + 107) * (-324) ^ j *
      ((2 * j).choose j : ℤ) ^ 2 * ((2 * (m - 2 * j)).choose (m - 2 * j) : ℤ) := by
    rw [← hconv]
    exact odd_part o ho m ⟨2 ^ t, by rw [hmz]; ring⟩ cI hcI
  have htwo : (2 : ℤ) ^ t ∣ ∑ j ∈ Finset.range (m / 2 + 1), (260 * (j : ℤ) + 107) * (-324) ^ j *
      ((2 * j).choose j : ℤ) ^ 2 * ((2 * (m - 2 * j)).choose (m - 2 * j) : ℤ) := by
    apply Finset.dvd_sum
    intro j hj
    have hj' : 2 * j ≤ m := by
      have := Finset.mem_range.mp hj
      omega
    have hd := two_part t (2 * j) (m - 2 * j) ⟨o, by rw [← hmo]; omega⟩
    have hd' : (2 : ℤ) ^ t ∣ (2 : ℤ) ^ (2 * j) * (Nat.centralBinom (m - 2 * j) : ℤ) := by
      exact_mod_cast hd
    rw [← Nat.centralBinom_eq_two_mul_choose, ← Nat.centralBinom_eq_two_mul_choose]
    have e : (260 * (j : ℤ) + 107) * (-324) ^ j * (Nat.centralBinom j : ℤ) ^ 2 *
        (Nat.centralBinom (m - 2 * j) : ℤ) =
        ((2 : ℤ) ^ (2 * j) * (Nat.centralBinom (m - 2 * j) : ℤ)) *
          ((260 * (j : ℤ) + 107) * (-81) ^ j * (Nat.centralBinom j : ℤ) ^ 2) := by
      rw [pow_mul, show (-324 : ℤ) = 2 ^ 2 * (-81) by norm_num, mul_pow]
      ring
    rw [e]
    exact Dvd.dvd.mul_right hd' _
  have hcop : IsCoprime ((2 : ℤ) ^ t) (o : ℤ) := by
    apply IsCoprime.pow_left
    obtain ⟨r, hr⟩ := ho
    exact ⟨-(r : ℤ), 1, by rw [hr]; push_cast; ring⟩
  rw [hmz]
  exact hcop.mul_dvd htwo hodd

end final

-- Part 5.

lemma t5c_sum_single (N i0 : ℕ) (hi0 : i0 < N) (f : ℕ → ℤ) (d v : ℤ) (hv : f i0 = v)
    (hf : ∀ i, i < N → i ≠ i0 → d ∣ f i) :
    d ∣ (∑ i ∈ range N, f i) - v := by
  rw [← Finset.add_sum_erase (range N) f (mem_range.mpr hi0), hv,
    show ∀ a b : ℤ, a + b - a = b from fun a b => by ring]
  apply dvd_sum
  intro i hi
  rw [mem_erase, mem_range] at hi
  exact hf i hi.2 hi.1

lemma t5c_dvd_sq (p k : ℕ) (hpp : p.Prime) (hk0 : k ≠ 0) (hkp : k ≠ p) :
    (p : ℤ) ^ 2 ∣ (p.choose k : ℤ) ^ 2 := by
  rcases lt_or_gt_of_ne hkp with h | h
  · apply pow_dvd_pow_of_dvd
    exact_mod_cast hpp.dvd_choose_self hk0 h
  · rw [Nat.choose_eq_zero_of_lt h]
    simp

lemma t5c_hc2 (cI : ℕ → ℤ) (hcI : ∀ i, cI i = if i % 2 = 0 then
      (260 * ((i / 2 : ℕ) : ℤ) + 107) * (-324) ^ (i / 2) * (Nat.centralBinom (i / 2) : ℤ) ^ 2 else 0)
    (j : ℕ) :
    cI (2 * j) = (260 * (j : ℤ) + 107) * (-324) ^ j * (Nat.centralBinom j : ℤ) ^ 2 := by
  rw [hcI]
  simp only [show 2 * j % 2 = 0 by omega, if_true, show 2 * j / 2 = j by omega]

lemma t5c_hcodd (cI : ℕ → ℤ) (hcI : ∀ i, cI i = if i % 2 = 0 then
      (260 * ((i / 2 : ℕ) : ℤ) + 107) * (-324) ^ (i / 2) * (Nat.centralBinom (i / 2) : ℤ) ^ 2 else 0)
    (i : ℕ) (hi : i % 2 = 1) : cI i = 0 := by
  rw [hcI]
  simp only [show ¬ (i % 2 = 0) by omega, if_false]

/-- `C(2r, r) = (-4)^r C(m, r)` modulo `p = 2m+1`. -/
lemma cb_mod (p m : ℕ) [Fact p.Prime] (hp : p = 2 * m + 1) (r : ℕ) (hr : r ≤ m) :
    (Nat.centralBinom r : ZMod p) = (-4) ^ r * (m.choose r : ZMod p) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have ih' := ih (by omega)
    have h1 : ((r : ZMod p) + 1) * (Nat.centralBinom (r + 1) : ZMod p) =
        2 * (2 * (r : ZMod p) + 1) * (Nat.centralBinom r : ZMod p) := by
      have := congrArg (fun t : ℕ => (t : ZMod p)) (Nat.succ_mul_centralBinom_succ r)
      push_cast at this
      linear_combination this
    have h2 : (m.choose (r + 1) : ZMod p) * ((r : ZMod p) + 1) =
        (m.choose r : ZMod p) * ((m : ZMod p) - r) := by
      have := congrArg (fun t : ℕ => (t : ZMod p)) (Nat.choose_succ_right_eq m r)
      push_cast [show r ≤ m by omega] at this
      exact this
    have hpz : (2 * (m : ZMod p) + 1) = 0 := by
      have h0 : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by
        rw [← hp]; exact ZMod.natCast_self p
      exact_mod_cast h0
    have hne : ((r : ZMod p) + 1) ≠ 0 := by
      have h' : ((r + 1 : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
        intro hd
        have := Nat.le_of_dvd (by omega) hd
        omega
      exact_mod_cast h'
    apply mul_left_cancel₀ hne
    linear_combination h1 + 2 * (2 * (r : ZMod p) + 1) * ih' +
      (2 * (-4 : ZMod p) ^ r * (m.choose r : ZMod p)) * hpz - (-4 : ZMod p) ^ (r + 1) * h2

/-- The integer sequence `B` of the Abel summation, given the divisibility `h3`. -/
lemma B_exists (h3 : ∀ m : ℕ, ((m : ℤ) + 1) ∣ ∑ j ∈ Finset.range (m / 2 + 1),
      (260 * (j : ℤ) + 107) * (-324) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
        ((2 * (m - 2 * j)).choose (m - 2 * j) : ℤ))
    (cI : ℕ → ℤ) (hcI : ∀ i, cI i = if i % 2 = 0 then
      (260 * ((i / 2 : ℕ) : ℤ) + 107) * (-324) ^ (i / 2) * (Nat.centralBinom (i / 2) : ℤ) ^ 2 else 0) :
    ∃ B : ℕ → ℤ, B 0 = cI 0 ∧
      ∀ m : ℕ, ((m : ℤ) + 2) * B (m + 1) - 2 * (2 * (m : ℤ) + 3) * B m = cI (m + 1) := by
  have hc2 : ∀ j, cI (2 * j) = (260 * (j : ℤ) + 107) * (-324) ^ j * (Nat.centralBinom j : ℤ) ^ 2 :=
    t5c_hc2 cI hcI
  have hcodd : ∀ i, i % 2 = 1 → cI i = 0 := t5c_hcodd cI hcI
  let e : ℕ → ℤ := fun m => ∑ q ∈ antidiagonal m, cI q.1 * (Nat.centralBinom q.2 : ℤ)
  have he : ∀ m : ℕ, ((m : ℤ) + 1) ∣ e m := by
    intro m
    have hconv : e m = ∑ j ∈ Finset.range (m / 2 + 1),
        (260 * (j : ℤ) + 107) * (-324) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
          ((2 * (m - 2 * j)).choose (m - 2 * j) : ℤ) := by
      simp only [e]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => cI i * (Nat.centralBinom j : ℤ)) m]
      rw [sum_even (fun i => cI i * (Nat.centralBinom (m - i) : ℤ))
        (fun i hi => by simp only [hcodd i hi, zero_mul]) m]
      apply sum_congr rfl
      intro j _
      rw [hc2, Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose]
    rw [hconv]
    exact h3 m
  let E : ℕ → ℤ := fun m => e m / ((m : ℤ) + 1)
  have hE : ∀ m : ℕ, ((m : ℤ) + 1) * E m = ∑ q ∈ antidiagonal m, cI q.1 * (Nat.centralBinom q.2 : ℤ) :=
    fun m => Int.mul_ediv_cancel' (he m)
  let B : ℕ → ℤ := fun m => ∑ p ∈ antidiagonal m, E p.1 * (Nat.centralBinom p.2 : ℤ)
  have hB0 : B 0 = cI 0 := by
    have := hE 0
    simp only [B, Nat.cast_zero, zero_add, one_mul, Finset.Nat.antidiagonal_zero, sum_singleton,
      Nat.centralBinom_zero, Nat.cast_one, mul_one] at this ⊢
    exact this
  exact ⟨B, hB0, fun m => brec cI E hE m⟩

/-- `T(p) = p (130 (-324)^m C(2m,m)^2 + B(p-1))` modulo `p^2`. -/
lemma T_mod (p m : ℕ) (hpp : p.Prime) (hp : p = 2 * m + 1) (cI B : ℕ → ℤ)
    (hcI : ∀ i, cI i = if i % 2 = 0 then
      (260 * ((i / 2 : ℕ) : ℤ) + 107) * (-324) ^ (i / 2) * (Nat.centralBinom (i / 2) : ℤ) ^ 2 else 0)
    (hB0 : B 0 = cI 0)
    (hrec : ∀ m : ℕ, ((m : ℤ) + 2) * B (m + 1) - 2 * (2 * (m : ℤ) + 3) * B m = cI (m + 1)) :
    T p ≡ p * (130 * ((-324) ^ m * (Nat.centralBinom m : ℤ) ^ 2) + B (2 * m)) [ZMOD (p : ℤ) ^ 2] := by
  have hc2 : ∀ j, cI (2 * j) = (260 * (j : ℤ) + 107) * (-324) ^ j * (Nat.centralBinom j : ℤ) ^ 2 :=
    t5c_hc2 cI hcI
  have hcodd : ∀ i, i % 2 = 1 → cI i = 0 := t5c_hcodd cI hcI
  let col : ℕ → ℤ := fun k => ∑ i ∈ range p, (i.choose k : ℤ) ^ 2
  have hT : T p = ∑ j ∈ range p, (-324 : ℤ) ^ j * (Nat.centralBinom j : ℤ) ^ 2 *
        (130 * ((2 * (j : ℤ) + 1) * (p.choose (2 * j + 1) : ℤ) ^ 2)) +
      ∑ j ∈ range p, cI (2 * j) * col (2 * j) := by
    have step : T p = ∑ j ∈ range p, (-324 : ℤ) ^ j * (Nat.centralBinom j : ℤ) ^ 2 *
        ∑ k ∈ range p, (260 * (k : ℤ) + 237) * (k.choose (2 * j) : ℤ) ^ 2 := by
      unfold T
      rw [sum_congr rfl (fun k hk => by rw [a_eq p k (mem_range.mp hk)])]
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro k _
      ring
    rw [step, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have hw := wtSum p (2 * j)
    push_cast at hw
    have hsplit : ∑ k ∈ range p, (260 * (k : ℤ) + 237) * (k.choose (2 * j) : ℤ) ^ 2 =
        130 * ∑ k ∈ range p, (2 * (k : ℤ) - 2 * j + 1) * (k.choose (2 * j) : ℤ) ^ 2 +
          (260 * (j : ℤ) + 107) * ∑ k ∈ range p, (k.choose (2 * j) : ℤ) ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      ring
    rw [hsplit, hw, hc2]
    simp only [col]
    ring
  have hS2 : ∑ j ∈ range p, cI (2 * j) * col (2 * j) =
      ∑ i ∈ range (4 * m + 1 + 1), B i * (-(p.choose (i + 1) : ℤ) ^ 2 *
        (2 * (p : ℤ) - 3 * (i : ℤ) - 3)) := by
    have hev := sum_even (fun i => cI i * col i) (fun i hi => by simp only [hcodd i hi, zero_mul])
      (4 * m + 1)
    rw [show (4 * m + 1) / 2 + 1 = p by omega] at hev
    rw [← hev, abel cI B col hB0 hrec (4 * m + 1)]
    have hcz : col (4 * m + 1 + 1) = 0 := col_zero p _ (by omega)
    rw [hcz, mul_zero, add_zero]
    apply sum_congr rfl
    intro i _
    simp only [col]
    rw [colRel p i]
  rw [hT, hS2, Int.modEq_iff_dvd]
  have hpZ : (p : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hp
  have hC1 : p.choose (2 * m + 1) = 1 := by rw [← hp]; exact Nat.choose_self p
  have d1 : (p : ℤ) ^ 2 ∣ (∑ j ∈ range p, (-324 : ℤ) ^ j * (Nat.centralBinom j : ℤ) ^ 2 *
        (130 * ((2 * (j : ℤ) + 1) * (p.choose (2 * j + 1) : ℤ) ^ 2))) -
        (-324 : ℤ) ^ m * (Nat.centralBinom m : ℤ) ^ 2 * (130 * (p : ℤ)) := by
    apply t5c_sum_single p m (by omega)
    · simp only [hC1, Nat.cast_one]
      linear_combination (-130 * ((-324 : ℤ) ^ m * (Nat.centralBinom m : ℤ) ^ 2)) * hpZ
    · intro j hj hjm
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_left
        (t5c_dvd_sq p (2 * j + 1) hpp (by omega) (by omega)) _) _) _
  have d2 : (p : ℤ) ^ 2 ∣ (∑ i ∈ range (4 * m + 1 + 1), B i * (-(p.choose (i + 1) : ℤ) ^ 2 *
        (2 * (p : ℤ) - 3 * (i : ℤ) - 3))) - B (2 * m) * (p : ℤ) := by
    apply t5c_sum_single (4 * m + 1 + 1) (2 * m) (by omega)
    · simp only [hC1, Nat.cast_one]
      push_cast
      linear_combination (-3 * B (2 * m)) * hpZ
    · intro i hi him
      apply Dvd.dvd.mul_left
      apply Dvd.dvd.mul_right
      rw [dvd_neg]
      exact t5c_dvd_sq p (i + 1) hpp (by omega) (by omega)
  obtain ⟨k1, hk1⟩ := d1
  obtain ⟨k2, hk2⟩ := d2
  refine ⟨-(k1 + k2), ?_⟩
  linear_combination (-1 : ℤ) * hk1 - hk2

/-- `(-324)^m C(2m,m)^2 = (-1)^m` modulo `p = 2m+1 ≥ 5`. -/
lemma cb_sq_mod (p m : ℕ) (hpp : p.Prime) (hp : p = 2 * m + 1) (h5 : 5 ≤ p) :
    (-324 : ℤ) ^ m * (Nat.centralBinom m : ℤ) ^ 2 ≡ (-1) ^ m [ZMOD p] := by
  have := Fact.mk hpp
  have hcb := cb_mod p m hp m le_rfl
  rw [Nat.choose_self, Nat.cast_one, mul_one] at hcb
  have h72 : ¬ p ∣ 72 := by
    intro hd
    have h' : p ∣ 2 ^ 3 * 3 ^ 2 := by simpa using hd
    rcases (Nat.Prime.dvd_mul hpp).mp h' with h | h
    · have := Nat.le_of_dvd (by norm_num) (hpp.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by norm_num) (hpp.dvd_of_dvd_pow h); omega
  have h72' : (72 : ZMod p) ≠ 0 := by
    intro h0
    apply h72
    have h1 : ((72 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    exact (CharP.cast_eq_zero_iff (ZMod p) p 72).mp h1
  have hF := ZMod.pow_card_sub_one_eq_one h72'
  rw [show p - 1 = 2 * m by omega, pow_mul] at hF
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [hcb]
  have e1 : ((-4 : ZMod p) ^ m) ^ 2 = 16 ^ m := by
    rw [← pow_mul, pow_mul']; norm_num
  have e2 : (-324 : ZMod p) ^ m * 16 ^ m = (-1) ^ m * (72 ^ 2) ^ m := by
    rw [← mul_pow, ← mul_pow]; norm_num
  rw [e1, e2, hF, mul_one]

lemma jac_neg_one (p m : ℕ) (hp : p = 2 * m + 1) : jacobiSym (-1) p = (-1) ^ m := by
  rw [jacobiSym.at_neg_one ⟨m, hp⟩]
  rcases Nat.even_or_odd m with he | ho
  · rw [ZMod.χ₄_nat_one_mod_four (by obtain ⟨r, hr⟩ := he; omega), he.neg_one_pow]
  · rw [ZMod.χ₄_nat_three_mod_four (by obtain ⟨r, hr⟩ := ho; omega), ho.neg_one_pow]

/-- Part 5 for `p = 2m+1 ≥ 5`, once `B(p-1) = 107` modulo `p`. -/
lemma part5_of (p m : ℕ) (hpp : p.Prime) (hp : p = 2 * m + 1) (h5 : 5 ≤ p) (cI B : ℕ → ℤ)
    (hcI : ∀ i, cI i = if i % 2 = 0 then
      (260 * ((i / 2 : ℕ) : ℤ) + 107) * (-324) ^ (i / 2) * (Nat.centralBinom (i / 2) : ℤ) ^ 2 else 0)
    (hB0 : B 0 = cI 0)
    (hrec : ∀ m : ℕ, ((m : ℤ) + 2) * B (m + 1) - 2 * (2 * (m : ℤ) + 3) * B m = cI (m + 1))
    (hB : B (2 * m) ≡ 107 [ZMOD p]) :
    T p ≡ p * (130 * jacobiSym (-1) p + 107) [ZMOD (p : ℤ) ^ 2] := by
  have h1 := T_mod p m hpp hp cI B hcI hB0 hrec
  have h2 := cb_sq_mod p m hpp hp h5
  rw [jac_neg_one p m hp]
  refine h1.trans ?_
  have h3 : 130 * ((-324 : ℤ) ^ m * (Nat.centralBinom m : ℤ) ^ 2) + B (2 * m) ≡
      130 * (-1) ^ m + 107 [ZMOD p] := (h2.mul_left 130).add hB
  have h4 := Int.ModEq.mul_left' (c := (p : ℤ)) h3
  rw [sq (p : ℤ)]
  exact h4

/-- Part 5 for `p = 5`, by direct computation. -/
lemma T_five : T 5 ≡ 5 * (130 * jacobiSym (-1) 5 + 107) [ZMOD (5 : ℤ) ^ 2] := by
  rw [jac_neg_one 5 2 rfl]
  have hT : T 5 = 4753537385 := by
    unfold T a
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
  rw [hT]
  decide

/-- `C(2m, j) = (-1)^j` modulo `p = 2m+1`. -/
lemma choose_pred_mod (p m : ℕ) [Fact p.Prime] (hp : p = 2 * m + 1) (j : ℕ) (hj : j ≤ 2 * m) :
    ((2 * m).choose j : ZMod p) = (-1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := Nat.choose_succ_succ (2 * m) j
    have hdvd : p ∣ (2 * m + 1).choose (j + 1) := by
      rw [← hp]
      exact (Fact.out : p.Prime).dvd_choose_self (by omega) (by omega)
    have h0 : (((2 * m + 1).choose (j + 1) : ℕ) : ZMod p) = 0 :=
      (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hdvd
    rw [h1] at h0
    push_cast at h0
    rw [ih (by omega)] at h0
    rw [pow_succ]
    linear_combination h0

section mainpoly
open Polynomial

/-- Coefficients of `(b X + c)^(2m)` when `C(2m, j) = (-1)^j`. -/
lemma Lpow_coeff {A : Type*} [CommRing A] (m : ℕ) (b c : A)
    (hch : ∀ j ≤ 2 * m, ((2 * m).choose j : A) = (-1) ^ j) (j : ℕ) :
    ((C b * X + C c) ^ (2 * m)).coeff j =
      if j ≤ 2 * m then (-1) ^ j * b ^ j * c ^ (2 * m - j) else 0 := by
  rw [add_pow, finsetSum_coeff]
  have hterm : ∀ k ∈ range (2 * m + 1),
      ((C b * X) ^ k * C c ^ (2 * m - k) * ((2 * m).choose k : A[X])).coeff j =
        if j = k then b ^ k * c ^ (2 * m - k) * ((2 * m).choose k : A) else 0 := by
    intro k _
    rw [show (C b * X) ^ k * C c ^ (2 * m - k) * ((2 * m).choose k : A[X]) =
      C (b ^ k * c ^ (2 * m - k) * ((2 * m).choose k : A)) * X ^ k by
        simp only [mul_pow, map_mul, map_pow, map_natCast]; ring]
    rw [coeff_C_mul_X_pow]
  rw [sum_congr rfl hterm, sum_ite_eq]
  split_ifs with h1 h2 h2
  · rw [hch j h2]; ring
  · simp only [mem_range] at h1; omega
  · simp only [mem_range] at h1; omega
  · rfl

/-- The two coefficients `2m` and `4m+1` of `M (b X + c)^(2m)` combine to the homogenised `M`. -/
lemma hom_coeff {A : Type*} [CommRing A] (m : ℕ) (b c : A)
    (hch : ∀ j ≤ 2 * m, ((2 * m).choose j : A) = (-1) ^ j) (M : A[X])
    (hM : M.natDegree ≤ 4 * m + 1) :
    b ^ (2 * m + 1) * (M * (C b * X + C c) ^ (2 * m)).coeff (2 * m) -
        c ^ (2 * m + 1) * (M * (C b * X + C c) ^ (2 * m)).coeff (4 * m + 1) =
      ∑ i ∈ range (4 * m + 2), M.coeff i * (-c) ^ i * b ^ (4 * m + 1 - i) := by
  have hMs : M = ∑ i ∈ range (4 * m + 2), C (M.coeff i) * X ^ i := by
    conv_lhs => rw [M.as_sum_range' (4 * m + 2) (by omega)]
    simp only [C_mul_X_pow_eq_monomial]
  have hc : ∀ n, (M * (C b * X + C c) ^ (2 * m)).coeff n =
      ∑ i ∈ range (4 * m + 2), M.coeff i *
        (if i ≤ n then ((C b * X + C c) ^ (2 * m)).coeff (n - i) else 0) := by
    intro n
    conv_lhs => rw [hMs]
    rw [sum_mul, finsetSum_coeff]
    apply sum_congr rfl
    intro i _
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  rw [hc, hc, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  simp only [Lpow_coeff m b c hch]
  by_cases h : i ≤ 2 * m
  · rw [if_pos h, if_pos (by omega : 2 * m - i ≤ 2 * m), if_pos (by omega : i ≤ 4 * m + 1),
      if_neg (by omega : ¬ (4 * m + 1 - i ≤ 2 * m))]
    have ex1 : 2 * m - (2 * m - i) = i := by omega
    have ex2 : 4 * m + 1 - i = (2 * m + 1) + (2 * m - i) := by omega
    rw [ex1, ex2, neg_pow c i, neg_one_pow_eq_pow_mod_two (2 * m - i),
      neg_one_pow_eq_pow_mod_two i, show (2 * m - i) % 2 = i % 2 by omega]
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, i = 2 * m + 1 + k := ⟨i - (2 * m + 1), by omega⟩
    rw [if_neg h, if_pos (by omega : 2 * m + 1 + k ≤ 4 * m + 1),
      if_pos (by omega : 4 * m + 1 - (2 * m + 1 + k) ≤ 2 * m)]
    have ex1 : 4 * m + 1 - (2 * m + 1 + k) = 2 * m - k := by omega
    have ex2 : 2 * m - (2 * m - k) = k := by omega
    rw [ex1, ex2, neg_pow c, neg_one_pow_eq_pow_mod_two (2 * m - k),
      neg_one_pow_eq_pow_mod_two (2 * m + 1 + k)]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · rw [show (2 * m - k) % 2 = 0 by omega, show (2 * m + 1 + k) % 2 = 1 by omega]
      ring
    · rw [show (2 * m - k) % 2 = 1 by omega, show (2 * m + 1 + k) % 2 = 0 by omega]
      ring

lemma natDegree_M {A : Type*} [CommRing A] (m : ℕ) (G D t : A) :
    ((C G + C D * X) * ((X ^ 2 + C (1296 * t ^ 2)) * (1 - C 4 * X ^ 2)) ^ m).natDegree ≤
      4 * m + 1 := by
  have h1 : (C G + C D * X : A[X]).natDegree ≤ 1 := by compute_degree
  have h2 : ((X ^ 2 + C (1296 * t ^ 2)) * (1 - C 4 * X ^ 2) : A[X]).natDegree ≤ 4 := by
    compute_degree
  calc _ ≤ (C G + C D * X : A[X]).natDegree +
        (((X ^ 2 + C (1296 * t ^ 2)) * (1 - C 4 * X ^ 2) : A[X]) ^ m).natDegree := natDegree_mul_le
    _ ≤ 1 + m * 4 := add_le_add h1 (natDegree_pow_le.trans (Nat.mul_le_mul_left m h2))
    _ = 4 * m + 1 := by ring

/-- The homogenised `M` at the root of `b X + c`. -/
lemma hom_eval {A : Type*} [CommRing A] [IsDomain A] (m : ℕ) (b c G D t S h0 : A) (hb : b ≠ 0)
    (id1 : b * G - c * D = -S)
    (id2 : (c ^ 2 + 1296 * t ^ 2 * b ^ 2) * (b ^ 2 - 4 * c ^ 2) = h0) :
    ∑ i ∈ range (4 * m + 2),
        ((C G + C D * X) * ((X ^ 2 + C (1296 * t ^ 2)) * (1 - C 4 * X ^ 2)) ^ m).coeff i *
          (-c) ^ i * b ^ (4 * m + 1 - i) = -S * h0 ^ m := by
  have hdeg := natDegree_M m G D t
  obtain ⟨M, hM⟩ : ∃ M : A[X],
      M = (C G + C D * X) * ((X ^ 2 + C (1296 * t ^ 2)) * (1 - C 4 * X ^ 2)) ^ m := ⟨_, rfl⟩
  rw [← hM] at hdeg ⊢
  have hinj : Function.Injective (algebraMap A (FractionRing A)) :=
    IsFractionRing.injective A (FractionRing A)
  have hb' : algebraMap A (FractionRing A) b ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb
  obtain ⟨y, hyb⟩ : ∃ y : FractionRing A,
      algebraMap A (FractionRing A) b * y = -algebraMap A (FractionRing A) c :=
    ⟨-algebraMap A (FractionRing A) c / algebraMap A (FractionRing A) b, by field_simp⟩
  apply hinj
  have hsum : algebraMap A (FractionRing A)
      (∑ i ∈ range (4 * m + 2), M.coeff i * (-c) ^ i * b ^ (4 * m + 1 - i)) =
      algebraMap A (FractionRing A) b ^ (4 * m + 1) * M.eval₂ (algebraMap A (FractionRing A)) y := by
    rw [eval₂_eq_sum_range' (algebraMap A (FractionRing A)) (by omega : M.natDegree < 4 * m + 2),
      map_sum, mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    have e : 4 * m + 1 = i + (4 * m + 1 - i) := by omega
    rw [map_mul, map_mul, map_pow, map_pow, map_neg, ← hyb]
    conv_rhs => rw [e]
    ring
  have hN : algebraMap A (FractionRing A) b *
      (C G + C D * X).eval₂ (algebraMap A (FractionRing A)) y = algebraMap A (FractionRing A) (-S) := by
    simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X]
    rw [← id1, map_sub, map_mul, map_mul]
    linear_combination algebraMap A (FractionRing A) D * hyb
  have hH : algebraMap A (FractionRing A) b ^ 4 *
      ((X ^ 2 + C (1296 * t ^ 2)) * (1 - C 4 * X ^ 2)).eval₂ (algebraMap A (FractionRing A)) y =
      algebraMap A (FractionRing A) h0 := by
    simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, eval₂_sub, eval₂_one]
    rw [← id2]
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]
    linear_combination (algebraMap A (FractionRing A) b * y - algebraMap A (FractionRing A) c) *
      (algebraMap A (FractionRing A) b ^ 2 -
        4 * ((algebraMap A (FractionRing A) b * y) ^ 2 + algebraMap A (FractionRing A) c ^ 2) -
        4 * (1296 * algebraMap A (FractionRing A) t ^ 2 * algebraMap A (FractionRing A) b ^ 2)) * hyb
  have hev : M.eval₂ (algebraMap A (FractionRing A)) y =
      (C G + C D * X).eval₂ (algebraMap A (FractionRing A)) y *
        (((X ^ 2 + C (1296 * t ^ 2)) * (1 - C 4 * X ^ 2)).eval₂ (algebraMap A (FractionRing A)) y) ^ m := by
    rw [hM, eval₂_mul, eval₂_pow]
  rw [hsum, hev, show algebraMap A (FractionRing A) (-S * h0 ^ m) =
      algebraMap A (FractionRing A) (-S) * algebraMap A (FractionRing A) h0 ^ m by
    rw [map_mul, map_pow], ← hN, ← hH]
  ring

/-- Applying `contract p` after multiplying by `X`. -/
lemma contract_step (p m : ℕ) [Fact p.Prime] (hp : p = 2 * m + 1) (b c S U V : (ZMod p)[X])
    (h : b ^ p * U - c ^ p * V = -(S ^ p * (X ^ (2 * m) * (1 - C 4 * X) ^ m))) :
    b * contract p (X * U) - c * contract p (X * V) = -(X * S) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hcs : ∀ f g : (ZMod p)[X], contract p (f - g) = contract p f - contract p g := by
    intro f g; ext n; simp only [coeff_contract hp0, coeff_sub]
  have hcn : ∀ f : (ZMod p)[X], contract p (-f) = -contract p f := by
    intro f; ext n; simp only [coeff_contract hp0, coeff_neg]
  have hdeg : ((1 - C 4 * X) ^ m : (ZMod p)[X]).natDegree ≤ m := by
    have h1 : (1 - C 4 * X : (ZMod p)[X]).natDegree ≤ 1 := by compute_degree
    calc _ ≤ m * (1 - C 4 * X : (ZMod p)[X]).natDegree := natDegree_pow_le
      _ ≤ m * 1 := Nat.mul_le_mul_left m h1
      _ = m := by ring
  have hQ : contract p (X ^ p * (1 - C 4 * X) ^ m) = (X : (ZMod p)[X]) := by
    ext n
    rw [coeff_contract hp0, coeff_X_pow_mul', coeff_X]
    by_cases h0 : n = 0
    · subst h0
      rw [if_neg (show ¬ (p ≤ 0 * p) by omega), if_neg (show ¬ (1 = 0) by omega)]
    by_cases h1 : n = 1
    · subst h1
      rw [if_pos (show p ≤ 1 * p by omega), if_pos rfl, show 1 * p - p = 0 by omega,
        coeff_zero_eq_eval_zero]
      simp
    · have h2 : 2 * p ≤ n * p := Nat.mul_le_mul_right p (by omega)
      rw [if_neg (show ¬ (1 = n) by omega), if_pos (show p ≤ n * p by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hXp : (X : (ZMod p)[X]) ^ p = X * X ^ (2 * m) := by
    rw [← pow_succ']
    exact congrArg (fun k => (X : (ZMod p)[X]) ^ k) hp
  have h2 : (X * U) * expand (ZMod p) p b - (X * V) * expand (ZMod p) p c =
      -((X ^ p * (1 - C 4 * X) ^ m) * expand (ZMod p) p S) := by
    rw [ZMod.expand_card, ZMod.expand_card, ZMod.expand_card, hXp]
    linear_combination X * h
  have h3 := congrArg (contract p) h2
  rw [hcs, hcn, contract_mul_expand hp0, contract_mul_expand hp0, contract_mul_expand hp0,
    hQ] at h3
  linear_combination h3

/-- A Bezout certificate forces a low-degree solution of `b P = c Q` with `Q(0) = 0` to vanish. -/
lemma bezout_zero (p : ℕ) [Fact p.Prime] (b c x y P Q : (ZMod p)[X]) (D : ZMod p) (hD : D ≠ 0)
    (hbez : x * b + y * c = C D) (hb7 : b.natDegree = 7) (hb0 : b.coeff 0 ≠ 0)
    (hQ : Q.natDegree ≤ 7) (hQ0 : Q.coeff 0 = 0) (hPQ : b * P = c * Q) : Q = 0 := by
  have hdvd : b ∣ C D * Q := ⟨x * Q + y * P, by linear_combination (-Q) * hbez - y * hPQ⟩
  have hu : IsUnit (C D : (ZMod p)[X]) := isUnit_C.mpr hD.isUnit
  obtain ⟨r, hr⟩ := hu.dvd_mul_left.mp hdvd
  have hbne : b ≠ 0 := by
    rintro rfl
    simp at hb7
  by_contra hQne
  have hrne : r ≠ 0 := by
    rintro rfl
    apply hQne
    rw [hr, mul_zero]
  have hdeg := natDegree_mul hbne hrne
  rw [← hr, hb7] at hdeg
  have hr0 : r.natDegree = 0 := by omega
  have hc0 : Q.coeff 0 = b.coeff 0 * r.coeff 0 := by rw [hr, mul_coeff_zero]
  rw [hQ0] at hc0
  have hrc : r.coeff 0 = 0 := by
    rcases mul_eq_zero.mp hc0.symm with h | h
    · exact absurd h hb0
    · exact h
  apply hrne
  rw [eq_C_of_natDegree_eq_zero hr0, hrc, map_zero]

lemma cdeg_add {R : Type*} [CommRing R] (f g : R[X][X]) (d : ℕ)
    (hf : ∀ n, (f.coeff n).natDegree ≤ d) (hg : ∀ n, (g.coeff n).natDegree ≤ d) :
    ∀ n, ((f + g).coeff n).natDegree ≤ d := by
  intro n
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans (max_le (hf n) (hg n))

lemma cdeg_sub {R : Type*} [CommRing R] (f g : R[X][X]) (d : ℕ)
    (hf : ∀ n, (f.coeff n).natDegree ≤ d) (hg : ∀ n, (g.coeff n).natDegree ≤ d) :
    ∀ n, ((f - g).coeff n).natDegree ≤ d := by
  intro n
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hf n) (hg n))

lemma cdeg_mul {R : Type*} [CommRing R] (f g : R[X][X]) (d e : ℕ)
    (hf : ∀ n, (f.coeff n).natDegree ≤ d) (hg : ∀ n, (g.coeff n).natDegree ≤ e) :
    ∀ n, ((f * g).coeff n).natDegree ≤ d + e := by
  intro n
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro x _
  exact natDegree_mul_le.trans (add_le_add (hf _) (hg _))

lemma cdeg_C {R : Type*} [CommRing R] (a : R[X]) :
    ∀ n, ((C a : R[X][X]).coeff n).natDegree ≤ a.natDegree := by
  intro n
  rw [coeff_C]
  split_ifs <;> simp

lemma cdeg_X {R : Type*} [CommRing R] : ∀ n, ((X : R[X][X]).coeff n).natDegree ≤ 0 := by
  intro n
  rw [coeff_X]
  split_ifs <;> simp

lemma cdeg_one {R : Type*} [CommRing R] : ∀ n, ((1 : R[X][X]).coeff n).natDegree ≤ 0 := by
  intro n
  rw [coeff_one]
  split_ifs <;> simp

lemma cdeg_pow {R : Type*} [CommRing R] (f : R[X][X]) (d : ℕ)
    (hf : ∀ n, (f.coeff n).natDegree ≤ d) (k : ℕ) :
    ∀ n, ((f ^ k).coeff n).natDegree ≤ k * d := by
  induction k with
  | zero => intro n; rw [pow_zero, zero_mul]; exact cdeg_one n
  | succ k ih =>
    intro n
    rw [pow_succ, Nat.succ_mul]
    exact cdeg_mul _ _ _ _ ih hf n

/-- Nonvanishing of numbers built from the primes `2, 3, 5` modulo `p ≥ 7`. -/
lemma small_ne_zero (p : ℕ) [Fact p.Prime] (h7 : 7 ≤ p) (a b c : ℕ) :
    ((2 ^ a * 3 ^ b * 5 ^ c : ℕ) : ZMod p) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h
  have hpr : p.Prime := Fact.out
  rcases (Nat.Prime.dvd_mul hpr).mp h with h | h
  · rcases (Nat.Prime.dvd_mul hpr).mp h with h | h
    · have := Nat.le_of_dvd (by norm_num) (hpr.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by norm_num) (hpr.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by norm_num) (hpr.dvd_of_dvd_pow h); omega

/-- The main lemma modulo `p`: the coefficient of `u^(2p-1) t^(p-1)`. -/
lemma main_poly (p m : ℕ) [Fact p.Prime] (hp : p = 2 * m + 1) (h7 : 7 ≤ p)
    (al be G1 D1 : (ZMod p)[X])
    (hal : al = 68 + 24912 * X - 477576 * X ^ 2 + 46656 * X ^ 3 + 22694499 * X ^ 4 -
      60466176 * X ^ 5 - 34012224 * X ^ 6)
    (hbe : be = 16 - 416 * X + 34065 * X ^ 2 - 492318 * X ^ 3 + 4794633 * X ^ 4 -
      24420042 * X ^ 5 + 64245312 * X ^ 6 - 68024448 * X ^ 7)
    (hG1 : G1 = -580 + 25344 * X + 3628152 * X ^ 2 - 58879872 * X ^ 3 + 70642287 * X ^ 4 +
      1107286848 * X ^ 5 - 2074745664 * X ^ 6)
    (hD1 : D1 = 3424 - 83682 * X + 4578606 * X ^ 2 - 53088696 * X ^ 3 + 367980246 * X ^ 4 -
      1216881792 * X ^ 5 + 1564562304 * X ^ 6) :
    (((C G1 + C D1 * X) * (C be * X + C (X * al)) ^ (2 * m) *
      ((X ^ 2 + C (1296 * X ^ 2)) * (1 - C 4 * X ^ 2)) ^ m : (ZMod p)[X][X]).coeff
        (4 * m + 1)).coeff (2 * m) = 3424 := by
  subst hp
  have hp0 : 2 * m + 1 ≠ 0 := by omega
  -- the polynomials S0 and the Bezout pair
  obtain ⟨S0, hS0⟩ : ∃ S0 : (ZMod (2 * m + 1))[X], S0 = 9280 - 413952 * X + 51858684 * X ^ 2 -
      2106059616 * X ^ 3 + 16617359628 * X ^ 4 + 257585594832 * X ^ 5 -
      15093991356381 * X ^ 6 + 265863595803660 * X ^ 7 - 2233634618190159 * X ^ 8 +
      10025674646191128 * X ^ 9 - 19544291290136448 * X ^ 10 - 20426643003515904 * X ^ 11 +
      155401015571582976 * X ^ 12 - 194347672079597568 * X ^ 13 := ⟨_, rfl⟩
  obtain ⟨xb, hxb⟩ : ∃ xb : (ZMod (2 * m + 1))[X], xb = 238418579101562500 +
      6532317306145219536 * X - 176622764467579475832 * X ^ 2 + 138643696147579031520 * X ^ 3 +
      7925488708029940508067 * X ^ 4 - 22041332317889397955584 * X ^ 5 -
      12305801957819567565888 * X ^ 6 := ⟨_, rfl⟩
  obtain ⟨yb, hyb⟩ : ∃ yb : (ZMod (2 * m + 1))[X], yb = -78455117530492832 -
      9174217328491267521 * X + 150600304603582774686 * X ^ 2 - 1604561279149235828745 * X ^ 3 +
      8511501080592212577354 * X ^ 4 - 22915590467905516392000 * X ^ 5 +
      24611603915639135131776 * X ^ 6 := ⟨_, rfl⟩
  have id1 : be * G1 - X * al * D1 = -S0 := by
    rw [hbe, hG1, hal, hD1, hS0]; ring
  have id2 : ((X * al) ^ 2 + 1296 * X ^ 2 * be ^ 2) * (be ^ 2 - 4 * (X * al) ^ 2) =
      X ^ 2 * (1 - C 4 * X) * S0 ^ 2 := by
    rw [hbe, hal, hS0, show (C 4 : (ZMod (2 * m + 1))[X]) = 4 from map_ofNat C 4]; ring
  have hbez : xb * be + yb * (X * al) = C 3814697265625000000 := by
    rw [hxb, hyb, hbe, hal,
      show (C 3814697265625000000 : (ZMod (2 * m + 1))[X]) = 3814697265625000000 from
        map_ofNat C _]
    ring
  -- small facts
  have h16 : (16 : ZMod (2 * m + 1)) ≠ 0 := by simpa using small_ne_zero (2 * m + 1) h7 4 0 0
  have hD : (3814697265625000000 : ZMod (2 * m + 1)) ≠ 0 := by
    simpa using small_ne_zero (2 * m + 1) h7 6 0 24
  have hbe0 : be.coeff 0 = 16 := by
    rw [hbe, coeff_zero_eq_eval_zero]; simp
  have hD10 : D1.coeff 0 = 3424 := by
    rw [hD1, coeff_zero_eq_eval_zero]; simp
  have hbne : be ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hbe0
    exact h16 hbe0.symm
  have hdbe : be.natDegree ≤ 7 := by rw [hbe]; compute_degree
  have hbe7 : be.natDegree = 7 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero hdbe
    have hc7 : be.coeff 7 = -68024448 := by
      rw [hbe]
      simp only [coeff_add, coeff_sub, coeff_ofNat_mul, coeff_X_pow, coeff_X]
      norm_num
    rw [hc7, neg_ne_zero]
    simpa using small_ne_zero (2 * m + 1) h7 7 12 0
  have hdG1 : G1.natDegree ≤ 6 := by rw [hG1]; compute_degree
  have hdD1 : D1.natDegree ≤ 6 := by rw [hD1]; compute_degree
  have hdal : (X * al).natDegree ≤ 7 := by rw [hal]; compute_degree
  have h1296 : (1296 * X ^ 2 : (ZMod (2 * m + 1))[X]).natDegree ≤ 2 := by compute_degree
  have hch : ∀ j ≤ 2 * m, ((2 * m).choose j : (ZMod (2 * m + 1))[X]) = (-1) ^ j := by
    intro j hj
    have := congrArg (C : ZMod (2 * m + 1) → (ZMod (2 * m + 1))[X])
      (choose_pred_mod (2 * m + 1) m rfl j hj)
    simpa using this
  -- the coefficients U0, V0
  have hreord : (C G1 + C D1 * X) * (C be * X + C (X * al)) ^ (2 * m) *
      ((X ^ 2 + C (1296 * X ^ 2)) * (1 - C 4 * X ^ 2)) ^ m =
      ((C G1 + C D1 * X) * ((X ^ 2 + C (1296 * X ^ 2)) * (1 - C 4 * X ^ 2)) ^ m) *
        (C be * X + C (X * al)) ^ (2 * m) := by ring
  obtain ⟨U0, hU0⟩ : ∃ U0, U0 = ((C G1 + C D1 * X) * (C be * X + C (X * al)) ^ (2 * m) *
      ((X ^ 2 + C (1296 * X ^ 2)) * (1 - C 4 * X ^ 2)) ^ m : (ZMod (2 * m + 1))[X][X]).coeff
        (2 * m) := ⟨_, rfl⟩
  obtain ⟨V0, hV0⟩ : ∃ V0, V0 = ((C G1 + C D1 * X) * (C be * X + C (X * al)) ^ (2 * m) *
      ((X ^ 2 + C (1296 * X ^ 2)) * (1 - C 4 * X ^ 2)) ^ m : (ZMod (2 * m + 1))[X][X]).coeff
        (4 * m + 1) := ⟨_, rfl⟩
  rw [← hV0]
  have E1 := hom_coeff m be (X * al) hch _ (natDegree_M m G1 D1 X)
  rw [← hreord, ← hU0, ← hV0] at E1
  have E2 := hom_eval m be (X * al) G1 D1 X S0 _ hbne id1 id2
  have E4 : be ^ (2 * m + 1) * U0 - (X * al) ^ (2 * m + 1) * V0 =
      -(S0 ^ (2 * m + 1) * (X ^ (2 * m) * (1 - C 4 * X) ^ m)) := by
    rw [E1, E2, mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
  have E5 := contract_step (2 * m + 1) m rfl be (X * al) S0 U0 V0 E4
  have hPQ : be * (contract (2 * m + 1) (X * U0) - X * G1) =
      X * al * (contract (2 * m + 1) (X * V0) - X * D1) := by
    linear_combination E5 - X * id1
  -- degree of V0
  have cN : ∀ n, ((C G1 + C D1 * X : (ZMod (2 * m + 1))[X][X]).coeff n).natDegree ≤ 6 :=
    cdeg_add _ _ 6 (fun n => (cdeg_C G1 n).trans hdG1)
      (fun n => (cdeg_mul _ _ _ _ (cdeg_C D1) cdeg_X n).trans (by omega))
  have cL : ∀ n, ((C be * X + C (X * al) : (ZMod (2 * m + 1))[X][X]).coeff n).natDegree ≤ 7 :=
    cdeg_add _ _ 7 (fun n => (cdeg_mul _ _ _ _ (cdeg_C be) cdeg_X n).trans (by omega))
      (fun n => (cdeg_C (X * al) n).trans hdal)
  have ch : ∀ n, (((X ^ 2 + C (1296 * X ^ 2)) * (1 - C 4 * X ^ 2) :
      (ZMod (2 * m + 1))[X][X]).coeff n).natDegree ≤ 2 + 0 :=
    cdeg_mul _ _ _ _
      (cdeg_add _ _ 2 (fun n => (cdeg_pow _ _ cdeg_X 2 n).trans (by omega))
        (fun n => (cdeg_C _ n).trans h1296))
      (cdeg_sub _ _ 0 cdeg_one
        (fun n => (cdeg_mul _ _ _ _ (cdeg_C 4) (cdeg_pow _ _ cdeg_X 2) n).trans (by simp)))
  have cg := cdeg_mul _ _ _ _ (cdeg_mul _ _ _ _ cN (cdeg_pow _ _ cL (2 * m))) (cdeg_pow _ _ ch m)
  have hV0deg : V0.natDegree ≤ 16 * m + 6 := by
    rw [hV0]
    exact (cg (4 * m + 1)).trans (by ring_nf; omega)
  have hcV : (contract (2 * m + 1) (X * V0)).natDegree ≤ 7 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_contract hp0]
    apply coeff_eq_zero_of_natDegree_lt
    have h1 : (X * V0).natDegree ≤ 16 * m + 7 :=
      natDegree_mul_le.trans (by have := natDegree_X_le (R := ZMod (2 * m + 1)); omega)
    have h2 : 8 * (2 * m + 1) ≤ N * (2 * m + 1) := Nat.mul_le_mul_right _ (by omega)
    linarith
  have hQdeg : (contract (2 * m + 1) (X * V0) - X * D1).natDegree ≤ 7 := by
    refine (natDegree_sub_le _ _).trans (max_le hcV ?_)
    exact natDegree_mul_le.trans (by have := natDegree_X_le (R := ZMod (2 * m + 1)); omega)
  have hQ0 : (contract (2 * m + 1) (X * V0) - X * D1).coeff 0 = 0 := by
    rw [coeff_sub, coeff_contract hp0, zero_mul, coeff_X_mul_zero, coeff_X_mul_zero, sub_zero]
  have hQ := bezout_zero (2 * m + 1) be (X * al) xb yb _ _ _ hD hbez hbe7
    (by rw [hbe0]; exact h16) hQdeg hQ0 hPQ
  have hfin : (contract (2 * m + 1) (X * V0)).coeff 1 = (X * D1).coeff 1 := by
    rw [sub_eq_zero.mp hQ]
  have hX1 : (X * D1 : (ZMod (2 * m + 1))[X]).coeff 1 = D1.coeff 0 := coeff_X_mul D1 0
  rw [coeff_contract hp0, one_mul, coeff_X_mul, hX1, hD10] at hfin
  exact hfin

end mainpoly

section bridge
open MvPowerSeries

lemma t5b_key (x y x' y' : ℕ) :
    (Finsupp.single 0 x + Finsupp.single 1 y : Fin 2 →₀ ℕ) = Finsupp.single 0 x' + Finsupp.single 1 y' ↔
      x = x' ∧ y = y' := by
  constructor
  · intro h
    have h0 := congrArg (fun f => f 0) h
    have h1 := congrArg (fun f => f 1) h
    simp at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma t5b_rho_mono {R : Type*} [CommRing R] (n k : ℕ) (r : R) :
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (C : R →+* MvPowerSeries (Fin 2) R)
        ((X 0 : MvPowerSeries (Fin 2) R) * X 1)) (X 0) (Polynomial.monomial n (Polynomial.monomial k r))
      = monomial (Finsupp.single 0 (n + k) + Finsupp.single 1 k) r := by
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
  rw [show (C r : MvPowerSeries (Fin 2) R) * ((X 0 : MvPowerSeries (Fin 2) R) * X 1) ^ k * X 0 ^ n
      = C r * (X 0 ^ (n + k) * X 1 ^ k) by ring, X_pow_eq, X_pow_eq, monomial_mul_monomial,
    ← monomial_zero_eq_C_apply, monomial_mul_monomial]
  simp only [zero_add, mul_one]

/-- Coefficients of `ρ Y`, where `ρ` sends the outer variable `u` to `X 0` and the inner
variable `t` to `X 0 * X 1`, so that `ρ (u^a t^b) = X 0 ^ (a + b) * X 1 ^ b`. -/
lemma rho_coeff {R : Type*} [CommRing R] (Y : Polynomial (Polynomial R)) (a b : ℕ) :
    coeff (Finsupp.single 0 (a + b) + Finsupp.single 1 b)
      (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (C : R →+* MvPowerSeries (Fin 2) R)
        ((X 0 : MvPowerSeries (Fin 2) R) * X 1)) (X 0) Y) = (Y.coeff a).coeff b := by
  induction Y using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
  | monomial n c =>
    induction c using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
    | monomial k r =>
      rw [t5b_rho_mono, MvPowerSeries.coeff_monomial]
      have key : (Finsupp.single 0 (a + b) + Finsupp.single 1 b : Fin 2 →₀ ℕ) =
          Finsupp.single 0 (n + k) + Finsupp.single 1 k ↔ n = a ∧ k = b := by
        rw [t5b_key]; omega
      simp only [key]
      by_cases h1 : n = a <;> by_cases h2 : k = b <;> simp [h1, h2, Polynomial.coeff_monomial]

end bridge

section box
open MvPowerSeries



/-- Coefficients in the box `[0, A] × [0, B]` of a product only see the box. -/
lemma box_mul {R : Type*} [CommRing R] (ix : ℕ → ℕ → (Fin 2 →₀ ℕ))
    (hix : ∀ m k, ix m k = Finsupp.single 0 m + Finsupp.single 1 k)
    (A B : ℕ) (f f' g g' : MvPowerSeries (Fin 2) R)
    (hf : ∀ a b, a ≤ A → b ≤ B → coeff (ix a b) f = coeff (ix a b) f')
    (hg : ∀ a b, a ≤ A → b ≤ B → coeff (ix a b) g = coeff (ix a b) g') :
    ∀ a b, a ≤ A → b ≤ B → coeff (ix a b) (f * g) = coeff (ix a b) (f' * g') := by
  intro a b ha hb
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have h0 : q.1 0 + q.2 0 = a := by
    have := congrArg (fun f => f 0) hq
    simpa [hix] using this
  have h1 : q.1 1 + q.2 1 = b := by
    have := congrArg (fun f => f 1) hq
    simpa [hix] using this
  have e1 : q.1 = ix (q.1 0) (q.1 1) := by
    rw [hix]; ext i; fin_cases i <;> simp
  have e2 : q.2 = ix (q.2 0) (q.2 1) := by
    rw [hix]; ext i; fin_cases i <;> simp
  rw [e1, e2, hf (q.1 0) (q.1 1) (by omega) (by omega), hg (q.2 0) (q.2 1) (by omega) (by omega)]

/-- `Ft^p = Ft(u^p, v^p)` is `16` in the box `[0, p] × [0, p-1]`. -/
lemma ft_frob (p : ℕ) [Fact p.Prime] (ix : ℕ → ℕ → (Fin 2 →₀ ℕ))
    (hix : ∀ m k, ix m k = Finsupp.single 0 m + Finsupp.single 1 k)
    (Ft : MvPowerSeries (Fin 2) (ZMod p))
    (hFt : Ft = -68024448 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 7 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 7 - 34012224 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 7 + 64245312 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 - 60466176 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 - 24420042 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 + 22694499 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 + 4794633 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 + 46656 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 - 492318 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 - 477576 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 + 34065 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 + 24912 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 - 416 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) + 68 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) + 16) :
    ∀ a b, a ≤ p → b ≤ p - 1 →
      coeff (ix a b) (Ft ^ p) = coeff (ix a b) (16 : MvPowerSeries (Fin 2) (ZMod p)) := by
  have hpp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hpp.two_le
  have hinj : Function.Injective (algebraMap (ZMod p) (MvPowerSeries (Fin 2) (ZMod p))) := by
    intro x y h
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply] at h
    simpa using MvPowerSeries.C_injective h
  have : CharP (MvPowerSeries (Fin 2) (ZMod p)) p := charP_of_injective_algebraMap hinj p
  obtain ⟨G, hG⟩ : ∃ G : MvPowerSeries (Fin 2) (ZMod p), Ft = 16 + X 1 * G :=
    ⟨-68024448 * X 0 ^ 7 * X 1 ^ 6 - 34012224 * X 0 ^ 6 * X 1 ^ 6 + 64245312 * X 0 ^ 6 * X 1 ^ 5
      - 60466176 * X 0 ^ 5 * X 1 ^ 5 - 24420042 * X 0 ^ 5 * X 1 ^ 4 + 22694499 * X 0 ^ 4 * X 1 ^ 4
      + 4794633 * X 0 ^ 4 * X 1 ^ 3 + 46656 * X 0 ^ 3 * X 1 ^ 3 - 492318 * X 0 ^ 3 * X 1 ^ 2
      - 477576 * X 0 ^ 2 * X 1 ^ 2 + 34065 * X 0 ^ 2 * X 1 + 24912 * X 0 * X 1 - 416 * X 0 + 68,
      by rw [hFt]; ring⟩
  intro a b ha hb
  rw [hG, ← frobenius_def (R := MvPowerSeries (Fin 2) (ZMod p)) p]
  simp only [map_add, map_mul, map_ofNat, frobenius_def]
  rw [X_pow_eq, coeff_monomial_mul, if_neg, add_zero]
  intro h
  have h1 := h 1
  rw [hix] at h1
  simp at h1
  omega

/-- In the box, the inverse of `Ft` is `Ft^(p-1) / 16`. -/
lemma inv_box (p : ℕ) [Fact p.Prime] (ix : ℕ → ℕ → (Fin 2 →₀ ℕ))
    (hix : ∀ m k, ix m k = Finsupp.single 0 m + Finsupp.single 1 k)
    (Ft iF : MvPowerSeries (Fin 2) (ZMod p)) (hF : Ft * iF = 1)
    (hFp : ∀ a b, a ≤ p → b ≤ p - 1 →
      coeff (ix a b) (Ft ^ p) = coeff (ix a b) (16 : MvPowerSeries (Fin 2) (ZMod p)))
    (i16 : ZMod p) (h16 : 16 * i16 = 1) :
    ∀ a b, a ≤ p → b ≤ p - 1 → coeff (ix a b) iF = coeff (ix a b) (Ft ^ (p - 1) * C i16) := by
  have hpp : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hpp.one_lt.le
  have e1 : Ft ^ (p - 1) * iF ^ p = iF := by
    calc Ft ^ (p - 1) * iF ^ p = Ft ^ (p - 1) * (iF ^ (p - 1) * iF) := by
          rw [← pow_succ, Nat.sub_add_cancel hp1]
      _ = (Ft * iF) ^ (p - 1) * iF := by rw [mul_pow, mul_assoc]
      _ = iF := by rw [hF, one_pow, one_mul]
  have e2 : Ft ^ p * iF ^ p = 1 := by rw [← mul_pow, hF, one_pow]
  have e3 : C i16 * (16 : MvPowerSeries (Fin 2) (ZMod p)) = 1 := by
    rw [← map_ofNat (C : ZMod p →+* MvPowerSeries (Fin 2) (ZMod p)) 16, ← map_mul, mul_comm, h16,
      map_one]
  have sA : ∀ a b, a ≤ p → b ≤ p - 1 →
      coeff (ix a b) (16 * iF ^ p) = coeff (ix a b) (1 : MvPowerSeries (Fin 2) (ZMod p)) := by
    intro a b ha hb
    rw [← e2]
    exact box_mul ix hix p (p - 1) 16 (Ft ^ p) (iF ^ p) (iF ^ p)
      (fun a b ha hb => (hFp a b ha hb).symm) (fun _ _ _ _ => rfl) a b ha hb
  have sB : ∀ a b, a ≤ p → b ≤ p - 1 → coeff (ix a b) (iF ^ p) = coeff (ix a b) (C i16) := by
    intro a b ha hb
    calc coeff (ix a b) (iF ^ p) = coeff (ix a b) (C i16 * (16 * iF ^ p)) := by
          rw [← mul_assoc, e3, one_mul]
      _ = coeff (ix a b) (C i16 * 1) :=
          box_mul ix hix p (p - 1) _ _ _ _ (fun _ _ _ _ => rfl) sA a b ha hb
      _ = coeff (ix a b) (C i16) := by rw [mul_one]
  intro a b ha hb
  calc coeff (ix a b) iF = coeff (ix a b) (Ft ^ (p - 1) * iF ^ p) := by rw [e1]
    _ = coeff (ix a b) (Ft ^ (p - 1) * C i16) :=
        box_mul ix hix p (p - 1) _ _ _ _ (fun _ _ _ _ => rfl) sB a b ha hb

lemma t5b_binom {R : Type*} [CommRing R] (i : Fin 2) (c : R) (m : ℕ) :
    (1 + C c * X i ^ 2 : MvPowerSeries (Fin 2) R) ^ m =
      ∑ j ∈ Finset.range (m + 1), monomial (Finsupp.single i (2 * j)) (c ^ j * (m.choose j : R)) := by
  rw [add_comm, add_pow]
  apply Finset.sum_congr rfl
  intro j _
  rw [one_pow, mul_one, mul_pow, ← map_pow, ← pow_mul, X_pow_eq,
    ← map_natCast (C : R →+* MvPowerSeries (Fin 2) R) (m.choose j), ← monomial_zero_eq_C_apply,
    ← monomial_zero_eq_C_apply, monomial_mul_monomial, monomial_mul_monomial]
  simp only [zero_add, add_zero, mul_one]

lemma t5b_coeff_mono2 {R : Type*} [CommRing R] (a b x y : ℕ) (α β : R) :
    coeff (Finsupp.single 0 a + Finsupp.single 1 b)
      (monomial (Finsupp.single 0 x) α * monomial (Finsupp.single 1 y) β : MvPowerSeries (Fin 2) R) =
      (if a = x then α else 0) * (if b = y then β else 0) := by
  rw [monomial_mul_monomial, coeff_monomial]
  simp only [t5b_key]
  by_cases h1 : a = x <;> by_cases h2 : b = y <;> simp [h1, h2]

lemma t5b_sum_even {R : Type*} [CommRing R] (m a : ℕ) (f : ℕ → R) :
    ∑ j ∈ Finset.range (m + 1), (if a = 2 * j then f j else 0) =
      if a % 2 = 0 ∧ a / 2 ≤ m then f (a / 2) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (a / 2)]
    · exact if_pos (by omega)
    · intro j _ hj; exact if_neg (by omega)
    · intro hj; simp at hj; omega
  · apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    exact if_neg (by omega)

/-- In the box, `xi` is the polynomial `((1 - 4u^2)(1 + 1296v^2))^m`. -/
lemma xi_box (p m : ℕ) [Fact p.Prime] (hp : p = 2 * m + 1) (ix : ℕ → ℕ → (Fin 2 →₀ ℕ))
    (hix : ∀ m k, ix m k = Finsupp.single 0 m + Finsupp.single 1 k) (cx cy : ℕ → ZMod p)
    (hcxd : ∀ i, cx i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : ZMod p) else 0)
    (hcyd : ∀ i, cy i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : ZMod p) * (-324) ^ (i / 2) else 0)
    (xi : MvPowerSeries (Fin 2) (ZMod p)) (hxi : ∀ m k, coeff (ix m k) xi = cx m * cy k) :
    ∀ a b, a ≤ p → b ≤ p - 1 → coeff (ix a b) xi =
      coeff (ix a b) (((1 - 4 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2) *
        (1 + 1296 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2)) ^ m) := by
  intro a b ha hb
  have e0 : (1 - 4 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2) = 1 + C (-4) * X 0 ^ 2 := by
    rw [map_neg, map_ofNat]; ring
  have e1 : (1 + 1296 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2) = 1 + C 1296 * X 1 ^ 2 := by
    rw [map_ofNat]
  rw [hxi, e0, e1, mul_pow, t5b_binom, t5b_binom, Finset.sum_mul_sum, hix, map_sum]
  simp only [map_sum, t5b_coeff_mono2]
  rw [← Finset.sum_mul_sum, t5b_sum_even, t5b_sum_even, hcxd, hcyd]
  by_cases ha2 : a % 2 = 0
  · rw [if_pos ha2, if_pos (show a % 2 = 0 ∧ a / 2 ≤ m from ⟨ha2, by omega⟩),
      cb_mod p m hp (a / 2) (by omega)]
    by_cases hb2 : b % 2 = 0
    · rw [if_pos hb2, if_pos (show b % 2 = 0 ∧ b / 2 ≤ m from ⟨hb2, by omega⟩),
        cb_mod p m hp (b / 2) (by omega)]
      have h4 : ((-4 : ZMod p)) ^ (b / 2) * (-324) ^ (b / 2) = 1296 ^ (b / 2) := by
        rw [← mul_pow]; norm_num
      rw [← h4]; ring
    · rw [if_neg hb2, if_neg (show ¬ (b % 2 = 0 ∧ b / 2 ≤ m) by tauto)]
  · rw [if_neg ha2, if_neg (show ¬ (a % 2 = 0 ∧ a / 2 ≤ m) by tauto), zero_mul, zero_mul]

end box

section bridge_sec
open Polynomial

/-- The main lemma, transported by `u ↦ u, t ↦ u v` to the coefficient of `u^p v^(p-1)`
of `k Ft^(p-1) W^m` with `W = (1 - 4u^2)(1 + 1296v^2)`. -/
lemma bridge_main (p m : ℕ) [Fact p.Prime] (hp : p = 2 * m + 1) (h7 : 7 ≤ p)
    (ix : ℕ → ℕ → (Fin 2 →₀ ℕ)) (hix : ∀ m k, ix m k = Finsupp.single 0 m + Finsupp.single 1 k)
    (Kb Fb : MvPowerSeries (Fin 2) (ZMod p)) (hKb : Kb = 1564562304 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 7 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 - 2074745664 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 - 1216881792 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 + 1107286848 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 + 367980246 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 + 70642287 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 - 53088696 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 - 58879872 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 + 4578606 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 + 3628152 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 - 83682 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) + 25344 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) + 3424 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) - 580) (hFb : Fb = -68024448 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 7 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 7 - 34012224 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 7 + 64245312 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 - 60466176 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 - 24420042 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 + 22694499 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 + 4794633 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 + 46656 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 - 492318 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 - 477576 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 + 34065 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 + 24912 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 - 416 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) + 68 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) + 16) :
    MvPowerSeries.coeff (ix (2 * m + 1) (2 * m)) (Kb * Fb ^ (2 * m) *
      ((1 - 4 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2) *
        (1 + 1296 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2)) ^ m) = 3424 := by
  obtain ⟨W, hW⟩ : ∃ W : MvPowerSeries (Fin 2) (ZMod p),
      W = (1 - 4 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2) *
        (1 + 1296 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2) := ⟨_, rfl⟩
  rw [← hW]
  obtain ⟨al, hal⟩ : ∃ al : (ZMod p)[X], al = 68 + 24912 * X - 477576 * X ^ 2 + 46656 * X ^ 3 +
      22694499 * X ^ 4 - 60466176 * X ^ 5 - 34012224 * X ^ 6 := ⟨_, rfl⟩
  obtain ⟨be, hbe⟩ : ∃ be : (ZMod p)[X], be = 16 - 416 * X + 34065 * X ^ 2 - 492318 * X ^ 3 +
      4794633 * X ^ 4 - 24420042 * X ^ 5 + 64245312 * X ^ 6 - 68024448 * X ^ 7 := ⟨_, rfl⟩
  obtain ⟨G1, hG1⟩ : ∃ G1 : (ZMod p)[X], G1 = -580 + 25344 * X + 3628152 * X ^ 2 -
      58879872 * X ^ 3 + 70642287 * X ^ 4 + 1107286848 * X ^ 5 - 2074745664 * X ^ 6 := ⟨_, rfl⟩
  obtain ⟨D1, hD1⟩ : ∃ D1 : (ZMod p)[X], D1 = 3424 - 83682 * X + 4578606 * X ^ 2 -
      53088696 * X ^ 3 + 367980246 * X ^ 4 - 1216881792 * X ^ 5 + 1564562304 * X ^ 6 := ⟨_, rfl⟩
  have hmain := main_poly p m hp h7 al be G1 D1 hal hbe hG1 hD1
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (ZMod p)[X][X] →+* MvPowerSeries (Fin 2) (ZMod p),
      ρ = eval₂RingHom (eval₂RingHom (MvPowerSeries.C : ZMod p →+* MvPowerSeries (Fin 2) (ZMod p))
        ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) * MvPowerSeries.X 1))
        (MvPowerSeries.X 0) := ⟨_, rfl⟩
  have hc := rho_coeff ((C G1 + C D1 * X) * (C be * X + C (X * al)) ^ (2 * m) *
      ((X ^ 2 + C (1296 * X ^ 2)) * (1 - C 4 * X ^ 2)) ^ m : (ZMod p)[X][X]) (4 * m + 1) (2 * m)
  rw [hmain, ← hρ] at hc
  have hN : ρ (C G1 + C D1 * X) = Kb := by
    rw [hρ, hKb, hG1, hD1]
    simp only [coe_eval₂RingHom, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
      eval₂_ofNat, eval₂_neg]
    ring
  have hL : ρ (C be * X + C (X * al)) = MvPowerSeries.X 0 * Fb := by
    rw [hρ, hFb, hbe, hal]
    simp only [coe_eval₂RingHom, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
      eval₂_ofNat]
    ring
  have hH : ρ ((X ^ 2 + C (1296 * X ^ 2)) * (1 - C 4 * X ^ 2)) = MvPowerSeries.X 0 ^ 2 * W := by
    rw [hρ, hW]
    simp only [coe_eval₂RingHom, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
      eval₂_ofNat, eval₂_one]
    ring
  rw [map_mul ρ, map_mul ρ, map_pow ρ, map_pow ρ, hN, hL, hH] at hc
  have e1 : Finsupp.single 0 (4 * m + 1 + 2 * m) + Finsupp.single 1 (2 * m) =
      Finsupp.single (0 : Fin 2) (4 * m) + ix (2 * m + 1) (2 * m) := by
    ext i
    fin_cases i <;> simp [hix] <;> omega
  have e2 : Kb * (MvPowerSeries.X 0 * Fb) ^ (2 * m) * (MvPowerSeries.X 0 ^ 2 * W) ^ m =
      MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) (4 * m)) (1 : ZMod p) *
        (Kb * Fb ^ (2 * m) * W ^ m) := by
    rw [← MvPowerSeries.X_pow_eq]
    ring
  rw [e1, e2, MvPowerSeries.coeff_add_monomial_mul, one_mul] at hc
  exact hc

end bridge_sec

section part5_sec
open MvPowerSeries

/-- The moment `B(p-1)` is `107` modulo `p`: compare the moments modulo `p^2` with the certificate
moments, reduce modulo `p`, cut everything down to the box `[0,p] × [0,p-1]` and use the main lemma. -/
lemma beta_mod (p m : ℕ) [hpf : Fact p.Prime] (hp : p = 2 * m + 1) (h7 : 7 ≤ p) (cI B : ℕ → ℤ)
    (hcI : ∀ i, cI i = if i % 2 = 0 then
      (260 * ((i / 2 : ℕ) : ℤ) + 107) * (-324) ^ (i / 2) * (Nat.centralBinom (i / 2) : ℤ) ^ 2 else 0)
    (hB0 : B 0 = cI 0)
    (hrec : ∀ m : ℕ, ((m : ℤ) + 2) * B (m + 1) - 2 * (2 * (m : ℤ) + 3) * B m = cI (m + 1)) :
    ((B (2 * m) : ℤ) : ZMod p) = 107 := by
  have hpp : p.Prime := hpf.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hpp.ne_zero⟩
  -- the certificate moments modulo p^2
  have hcop16 : Nat.Coprime 16 (p ^ 2) := by
    have h2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hpp).mpr (by omega)
    exact Nat.Coprime.pow 4 2 h2p
  obtain ⟨w, hw⟩ : ∃ w : (ZMod (p ^ 2))ˣ, (w : ZMod (p ^ 2)) = 16 :=
    ⟨ZMod.unitOfCoprime 16 hcop16, by rw [ZMod.coe_unitOfCoprime]; norm_num⟩
  obtain ⟨ix, hix⟩ : ∃ ix : ℕ → ℕ → (Fin 2 →₀ ℕ),
      ∀ m k, ix m k = Finsupp.single 0 m + Finsupp.single 1 k := ⟨_, fun _ _ => rfl⟩
  obtain ⟨th, hth⟩ : ∃ th : Fin 2 → Derivation (ZMod (p ^ 2)) (MvPowerSeries (Fin 2) (ZMod (p ^ 2)))
      (MvPowerSeries (Fin 2) (ZMod (p ^ 2))),
      ∀ i, th i = (X i : MvPowerSeries (Fin 2) (ZMod (p ^ 2))) • pderiv (ZMod (p ^ 2)) i :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨cx, hcxd⟩ : ∃ cx : ℕ → ZMod (p ^ 2),
      ∀ i, cx i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : ZMod (p ^ 2)) else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨cy, hcyd⟩ : ∃ cy : ℕ → ZMod (p ^ 2),
      ∀ i, cy i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : ZMod (p ^ 2)) * (-324) ^ (i / 2)
        else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨xi, hxi⟩ : ∃ xi : MvPowerSeries (Fin 2) (ZMod (p ^ 2)),
      ∀ m k, coeff (ix m k) xi = cx m * cy k :=
    ⟨fun d => cx (d 0) * cy (d 1), fun m k => by
      show cx (ix m k 0) * cy (ix m k 1) = _
      rw [ix_zero ix hix, ix_one ix hix]⟩
  obtain ⟨iF, hF⟩ := ft_unit (ZMod (p ^ 2)) w hw
  obtain ⟨G, H, E, hE, I0, I1⟩ := cert_alg (th 0) (th 1)
    (X 0 : MvPowerSeries (Fin 2) (ZMod (p ^ 2))) (X 1) iF
    (th_X_self th hth 0) (th_X_ne th hth (by decide)) (th_X_ne th hth (by decide))
    (th_X_self th hth 1) hF
  have star := star_coeff ix hix th hth cx cy xi hxi (cx_one _ cx hcxd) (cx_rec _ cx hcxd)
    (cy_one _ cy hcyd) (cy_rec _ cy hcyd) G H E I0 I1
  obtain ⟨bet, hbet⟩ : ∃ bet : ℕ → ZMod (p ^ 2), ∀ j, bet j = coeff (ix (j + 1) j) (E * xi) :=
    ⟨_, fun _ => rfl⟩
  -- comparison with the integer moments B
  have hD0 : bet 0 - 2 * ((B 0 : ℤ) : ZMod (p ^ 2)) = 0 := by
    have s := star 0
    rw [cv_zero ix hix, cprime_eq (ZMod (p ^ 2)) cx cy cI hcxd hcyd hcI 0, ← hbet 0] at s
    rw [hB0]
    push_cast at s ⊢
    linear_combination s
  have hDrec : ∀ j : ℕ, ((j : ZMod (p ^ 2)) + 2) *
      (bet (j + 1) - 2 * ((B (j + 1) : ℤ) : ZMod (p ^ 2))) =
      (4 * (j : ZMod (p ^ 2)) + 6) * (bet j - 2 * ((B j : ℤ) : ZMod (p ^ 2))) := by
    intro j
    have s := star (j + 1)
    rw [cv_succ ix hix, cprime_eq (ZMod (p ^ 2)) cx cy cI hcxd hcyd hcI (j + 1), ← hbet (j + 1),
      ← hbet j] at s
    have hr := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) (hrec j)
    push_cast at s hr ⊢
    linear_combination s - 2 * hr
  have hDz : ∀ j, j + 1 ≤ 2 * m → bet j - 2 * ((B j : ℤ) : ZMod (p ^ 2)) = 0 := by
    intro j
    induction j with
    | zero => intro _; exact hD0
    | succ j ih =>
      intro hj
      have hu : IsUnit ((j : ZMod (p ^ 2)) + 2) := by
        have e : ((j + 2 : ℕ) : ZMod (p ^ 2)) = (j : ZMod (p ^ 2)) + 2 := by push_cast; ring
        rw [← e, ZMod.isUnit_iff_coprime]
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hpp]
        intro hd
        have := Nat.le_of_dvd (by omega) hd
        omega
      have h := hDrec j
      rw [ih (by omega), mul_zero] at h
      exact hu.mul_right_eq_zero.mp h
  obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 1 := ⟨2 * m - 1, by omega⟩
  have hpD : ((p : ℕ) : ZMod (p ^ 2)) * (bet (2 * m) - 2 * ((B (2 * m) : ℤ) : ZMod (p ^ 2))) = 0 := by
    have h := hDrec k
    rw [hDz k (by omega), mul_zero, ← hk] at h
    have e : ((p : ℕ) : ZMod (p ^ 2)) = (k : ZMod (p ^ 2)) + 2 := by
      rw [congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) (show p = k + 2 by omega)]
      push_cast
      ring
    rw [e]
    exact h
  -- reduction modulo p
  have hdvd : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ZMod (p ^ 2) →+* ZMod p, ψ = ZMod.castHom hdvd (ZMod p) := ⟨_, rfl⟩
  have hcast : ψ (bet (2 * m)) = 2 * ((B (2 * m) : ℤ) : ZMod p) := by
    obtain ⟨v, hv⟩ : ∃ v : ℕ, ((v : ℕ) : ZMod (p ^ 2)) =
        bet (2 * m) - 2 * ((B (2 * m) : ℤ) : ZMod (p ^ 2)) := ⟨_, ZMod.natCast_zmod_val _⟩
    rw [← hv] at hpD
    have h1 : ((p * v : ℕ) : ZMod (p ^ 2)) = 0 := by push_cast; exact hpD
    rw [CharP.cast_eq_zero_iff (ZMod (p ^ 2)) (p ^ 2), pow_two] at h1
    have h2 : p ∣ v := Nat.dvd_of_mul_dvd_mul_left hpp.pos h1
    have h3 : ψ (bet (2 * m) - 2 * ((B (2 * m) : ℤ) : ZMod (p ^ 2))) = 0 := by
      rw [← hv, map_natCast, CharP.cast_eq_zero_iff (ZMod p) p]
      exact h2
    rw [map_sub, map_mul, map_intCast, map_ofNat] at h3
    linear_combination h3
  have hβ : ψ (bet (2 * m)) = coeff (ix (2 * m + 1) (2 * m)) (map ψ (E * xi)) := by
    rw [coeff_map, hbet]
  -- the reduced series
  obtain ⟨cxp, hcxp⟩ : ∃ cxp : ℕ → ZMod p,
      ∀ i, cxp i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : ZMod p) else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨cyp, hcyp⟩ : ∃ cyp : ℕ → ZMod p,
      ∀ i, cyp i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : ZMod p) * (-324) ^ (i / 2)
        else 0 := ⟨_, fun _ => rfl⟩
  have hxip : ∀ a b, coeff (ix a b) (map ψ xi) = cxp a * cyp b := by
    intro a b
    have h324 : ψ (324 : ZMod (p ^ 2)) = 324 := by
      rw [show (324 : ZMod (p ^ 2)) = ((324 : ℕ) : ZMod (p ^ 2)) by norm_num, map_natCast]
      norm_num
    rw [coeff_map, hxi, map_mul, hcxd, hcyd, hcxp, hcyp]
    split_ifs <;> simp [h324]
  obtain ⟨Kb, hKb⟩ : ∃ Kb : MvPowerSeries (Fin 2) (ZMod p), Kb = 1564562304 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 7 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 - 2074745664 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 - 1216881792 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 + 1107286848 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 + 367980246 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 + 70642287 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 - 53088696 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 - 58879872 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 + 4578606 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 + 3628152 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 - 83682 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) + 25344 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) + 3424 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) - 580 := ⟨_, rfl⟩
  obtain ⟨Fb, hFb⟩ : ∃ Fb : MvPowerSeries (Fin 2) (ZMod p), Fb = -68024448 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 7 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 7 - 34012224 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 7 + 64245312 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 - 60466176 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 - 24420042 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 + 22694499 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 + 4794633 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 + 46656 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 - 492318 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 - 477576 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 + 34065 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 + 24912 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 - 416 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) + 68 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) + 16 := ⟨_, rfl⟩
  have hmapE : map ψ E = Kb * map ψ iF := by
    rw [hE, hKb]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_X]
  have hFi : Fb * map ψ iF = 1 := by
    have h := congrArg (map ψ) hF
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_X, map_one] at h
    rw [hFb]
    exact h
  -- the box [0,p] × [0,p-1]
  have h16 : (16 : ZMod p) ≠ 0 := by simpa using small_ne_zero p h7 4 0 0
  have hFp := ft_frob p ix hix Fb hFb
  have hiF := inv_box p ix hix Fb (map ψ iF) hFi hFp (16 : ZMod p)⁻¹ (mul_inv_cancel₀ h16)
  have hxib := xi_box p m hp ix hix cxp cyp hcxp hcyp (map ψ xi) hxip
  have hK : ∀ a b, a ≤ p → b ≤ p - 1 → coeff (ix a b) Kb = coeff (ix a b) Kb :=
    fun _ _ _ _ => rfl
  have hc := box_mul ix hix p (p - 1) _ _ _ _ (box_mul ix hix p (p - 1) _ _ _ _ hK hiF) hxib
    (2 * m + 1) (2 * m) (by omega) (by omega)
  have hmain := bridge_main p m hp h7 ix hix Kb Fb hKb hFb
  rw [show p - 1 = 2 * m by omega] at hc
  rw [show Kb * (Fb ^ (2 * m) * C (16 : ZMod p)⁻¹) *
      ((1 - 4 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2) *
        (1 + 1296 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2)) ^ m =
      C (16 : ZMod p)⁻¹ * (Kb * Fb ^ (2 * m) *
      ((1 - 4 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2) *
        (1 + 1296 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2)) ^ m) by ring,
    coeff_C_mul, hmain] at hc
  have hfin : ψ (bet (2 * m)) = 214 := by
    rw [hβ, map_mul, hmapE, hc, show (3424 : ZMod p) = 16 * 214 by norm_num, ← mul_assoc,
      inv_mul_cancel₀ h16, one_mul]
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using small_ne_zero p h7 1 0 0
  apply mul_left_cancel₀ h2
  linear_combination -hcast + hfin

/-- Part 5 of the statement. -/
theorem part5 : ∀ p : ℕ, p.Prime → 3 < p →
    T p ≡ p * (130 * jacobiSym (-1) p + 107) [ZMOD (p : ℤ) ^ 2] := by
  intro p hpp hp3
  obtain ⟨cI, hcI⟩ : ∃ cI : ℕ → ℤ, ∀ i, cI i = if i % 2 = 0 then
      (260 * ((i / 2 : ℕ) : ℤ) + 107) * (-324) ^ (i / 2) * (Nat.centralBinom (i / 2) : ℤ) ^ 2 else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB0, hrec⟩ := B_exists h3_holds cI hcI
  by_cases h5 : p = 5
  · subst h5
    exact T_five
  obtain ⟨m, hm⟩ := hpp.odd_of_ne_two (by omega)
  have := Fact.mk hpp
  have h7 : 7 ≤ p := by omega
  have hB := beta_mod p m hm h7 cI B hcI hB0 hrec
  refine part5_of p m hpp hm (by omega) cI B hcI hB0 hrec ?_
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by rw [hB]; norm_num)

end part5_sec

section t3fa
open Finset

theorem t3fa_factor (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (n e c : ℕ)
    (hcase : (p = 4 * n + 1 ∧ e = n ∧ c = 5) ∨ (p = 4 * n + 3 ∧ e = n + 1 ∧ c = 3))
    (heuler : ∀ (n e : ℕ), (∀ i : ℕ, 0 < i → i ≤ 2 * n + e → (i : ZMod p) ≠ 0) →
      ∀ (β π : ℕ → ZMod p), β 0 = 1 →
      (∀ l : ℕ, β (l + 1) * (((l : ZMod p) + 1) * ((l : ZMod p) - ((2 * n + e : ℕ) : ZMod p))) =
        β l * ((l : ZMod p) - ((n + e : ℕ) : ZMod p)) ^ 2) →
      π 0 = 1 →
      (∀ j : ℕ, π (j + 1) * (((j : ZMod p) + 1) * ((j : ZMod p) - ((2 * n + e : ℕ) : ZMod p))) =
        π j * ((j : ZMod p) - (n : ZMod p)) ^ 2) →
      ∑ l ∈ Finset.range (n + e + 1), Polynomial.C (β l) * Polynomial.X ^ l =
        (1 - Polynomial.X) ^ e * ∑ j ∈ Finset.range (n + 1), Polynomial.C (π j) * Polynomial.X ^ j)
    (a b : ℕ → ZMod p)
    (ha : ∀ k, k < n + e → a (k + 1) * (((k : ZMod p) + 1) * (4 * (k : ZMod p) + (c : ZMod p))) = a k * (2 * k + 1) ^ 2)
    (hz : ∀ k, k < e → a k = 0) (hne : a e ≠ 0)
    (hb0 : b 0 = 1)
    (hb : ∀ l, l < n + e → b (l + 1) * (((l : ZMod p) + 1) * (4 * (l : ZMod p) + ((8 - c : ℕ) : ZMod p))) = b l * (2 * l + 1) ^ 2) :
    ∃ P : Polynomial (ZMod p),
      ∑ k ∈ Finset.range (n + e + 1), Polynomial.C (a k) * Polynomial.X ^ k =
        Polynomial.C (a e) * Polynomial.X ^ e * P ∧
      ∑ l ∈ Finset.range (n + e + 1), Polynomial.C (b l) * Polynomial.X ^ l = (1 - Polynomial.X) ^ e * P := by
  -- the unit 4
  have h4 : (4 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((4 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  -- the congruences modulo p, in both cases
  obtain ⟨F1, F2, F3, G1, G2, hlt⟩ :
      (∀ j : ℕ, ((e + j : ℕ) : ZMod p) + 1 = (j : ZMod p) - ((2 * n + e : ℕ) : ZMod p)) ∧
      (∀ j : ℕ, 4 * ((e + j : ℕ) : ZMod p) + (c : ZMod p) = 4 * ((j : ZMod p) + 1)) ∧
      (∀ j : ℕ, 2 * ((e + j : ℕ) : ZMod p) + 1 = 2 * ((j : ZMod p) - (n : ZMod p))) ∧
      (∀ l : ℕ, 4 * (l : ZMod p) + ((8 - c : ℕ) : ZMod p) =
        4 * ((l : ZMod p) - ((2 * n + e : ℕ) : ZMod p))) ∧
      (∀ l : ℕ, 2 * (l : ZMod p) + 1 = 2 * ((l : ZMod p) - ((n + e : ℕ) : ZMod p))) ∧
      2 * n + e < p := by
    rcases hcase with ⟨hp, he, hc⟩ | ⟨hp, he, hc⟩
    · subst e c
      have h0 : ((4 * n + 1 : ℕ) : ZMod p) = 0 := by rw [← hp]; exact ZMod.natCast_self p
      push_cast at h0
      refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun l => ?_, fun l => ?_, by omega⟩
      · push_cast; linear_combination h0
      · push_cast; linear_combination h0
      · push_cast; linear_combination h0
      · rw [show (8 - 5 : ℕ) = 3 from rfl]; push_cast; linear_combination 3 * h0
      · push_cast; linear_combination h0
    · subst e c
      have h0 : ((4 * n + 3 : ℕ) : ZMod p) = 0 := by rw [← hp]; exact ZMod.natCast_self p
      push_cast at h0
      refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun l => ?_, fun l => ?_, by omega⟩
      · push_cast; linear_combination h0
      · push_cast; linear_combination h0
      · push_cast; linear_combination h0
      · rw [show (8 - 3 : ℕ) = 5 from rfl]; push_cast; linear_combination 3 * h0
      · push_cast; linear_combination h0
  -- the auxiliary sequences
  obtain ⟨π, hπ⟩ : ∃ π : ℕ → ZMod p, ∀ j, π j = if j ≤ n then (a e)⁻¹ * a (e + j) else 0 :=
    ⟨fun j => if j ≤ n then (a e)⁻¹ * a (e + j) else 0, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ZMod p, ∀ l, β l = if l ≤ n + e then b l else 0 :=
    ⟨fun l => if l ≤ n + e then b l else 0, fun _ => rfl⟩
  have hπ0 : π 0 = 1 := by
    rw [hπ, if_pos (Nat.zero_le _), add_zero, inv_mul_cancel₀ hne]
  have hβ0 : β 0 = 1 := by rw [hβ, if_pos (Nat.zero_le _), hb0]
  have hπrec : ∀ j : ℕ, π (j + 1) * (((j : ZMod p) + 1) *
      ((j : ZMod p) - ((2 * n + e : ℕ) : ZMod p))) = π j * ((j : ZMod p) - (n : ZMod p)) ^ 2 := by
    intro j
    rcases Nat.lt_or_ge j n with hj | hj
    · rw [hπ, hπ, if_pos (show j + 1 ≤ n by omega), if_pos (show j ≤ n by omega),
        show e + (j + 1) = e + j + 1 by ring]
      have H := ha (e + j) (by omega)
      rw [F1 j, F2 j, F3 j] at H
      apply mul_left_cancel₀ h4
      linear_combination (a e)⁻¹ * H
    · rw [hπ (j + 1), if_neg (show ¬ (j + 1 ≤ n) by omega), zero_mul]
      rcases Nat.eq_or_lt_of_le hj with hj' | hj'
      · rw [← hj', sub_self]; ring
      · rw [hπ j, if_neg (show ¬ (j ≤ n) by omega), zero_mul]
  have hβrec : ∀ l : ℕ, β (l + 1) * (((l : ZMod p) + 1) *
      ((l : ZMod p) - ((2 * n + e : ℕ) : ZMod p))) =
      β l * ((l : ZMod p) - ((n + e : ℕ) : ZMod p)) ^ 2 := by
    intro l
    rcases Nat.lt_or_ge l (n + e) with hl | hl
    · rw [hβ, hβ, if_pos (show l + 1 ≤ n + e by omega), if_pos (show l ≤ n + e by omega)]
      have H := hb l hl
      rw [G1 l, G2 l] at H
      apply mul_left_cancel₀ h4
      linear_combination H
    · rw [hβ (l + 1), if_neg (show ¬ (l + 1 ≤ n + e) by omega), zero_mul]
      rcases Nat.eq_or_lt_of_le hl with hl' | hl'
      · rw [← hl', sub_self]; ring
      · rw [hβ l, if_neg (show ¬ (l ≤ n + e) by omega), zero_mul]
  have hnz : ∀ i : ℕ, 0 < i → i ≤ 2 * n + e → (i : ZMod p) ≠ 0 := by
    intro i hi0 hi h
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h
    have := Nat.le_of_dvd hi0 h
    omega
  have HE := heuler n e hnz β π hβ0 hβrec hπ0 hπrec
  refine ⟨∑ j ∈ Finset.range (n + 1), Polynomial.C (π j) * Polynomial.X ^ j, ?_, ?_⟩
  · have hz0 : ∑ k ∈ Finset.range e, Polynomial.C (a k) * Polynomial.X ^ k = 0 :=
      Finset.sum_eq_zero (fun k hk => by rw [hz k (Finset.mem_range.mp hk), map_zero, zero_mul])
    rw [show n + e + 1 = e + (n + 1) by ring, Finset.sum_range_add, hz0, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
    rw [hπ j, if_pos hjn,
      show Polynomial.C (a (e + j)) = Polynomial.C (a e) * Polynomial.C ((a e)⁻¹ * a (e + j)) by
        rw [← Polynomial.C_mul, mul_inv_cancel_left₀ hne], pow_add]
    ring
  · rw [← HE]
    refine Finset.sum_congr rfl (fun l hl => ?_)
    have hln : l ≤ n + e := by have := Finset.mem_range.mp hl; omega
    rw [hβ l, if_pos hln]

end t3fa

section t3es
open Finset

open Polynomial in
lemma t3es_coeffM {F : Type*} [Field F] (α γ : F) (y : F[X]) (N : ℕ) :
    (X * (1 - X) * derivative (derivative y) + (-C γ - (1 - 2 * C α) * X) * derivative y -
        C α ^ 2 * y).coeff N =
      ((N : F) + 1) * ((N : F) - γ) * y.coeff (N + 1) - ((N : F) - α) ^ 2 * y.coeff N := by
  have e1 : X * (1 - X) * derivative (derivative y) + (-C γ - (1 - 2 * C α) * X) * derivative y -
        C α ^ 2 * y = X * derivative (derivative y) - X * (X * derivative (derivative y)) -
        C γ * derivative y - C (1 - 2 * α) * (X * derivative y) - C (α ^ 2) * y := by
    simp only [map_sub, map_one, map_mul, map_pow, map_ofNat]
    ring
  rw [e1]
  rcases N with _ | _ | N <;>
    simp only [coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X_mul_zero,
      coeff_derivative] <;>
    push_cast <;> ring

open Polynomial in
lemma t3es_transform {F : Type*} [Field F] (e : ℕ) (α α' γ : F[X])
    (he : (e : F[X]) = 2 * α - γ) (hα' : α' = γ - α) (w : F[X]) :
    (1 - X) ^ 2 * (X * (1 - X) * derivative (derivative ((1 - X) ^ e * w)) +
        (-γ - (1 - 2 * α) * X) * derivative ((1 - X) ^ e * w) - α ^ 2 * ((1 - X) ^ e * w)) =
      (1 - X) ^ (e + 2) * (X * (1 - X) * derivative (derivative w) +
        (-γ - (1 - 2 * α') * X) * derivative w - α' ^ 2 * w) := by
  have hDu : derivative (1 - X : F[X]) = -1 := by simp
  have h1 : (1 - X) * derivative ((1 - X : F[X]) ^ e) = -(e : F[X]) * (1 - X) ^ e := by
    rw [derivative_pow, hDu]
    rcases e with _ | e
    · simp
    · simp only [Nat.add_sub_cancel, map_natCast]
      push_cast
      ring
  have h2 : (1 - X) ^ 2 * derivative (derivative ((1 - X : F[X]) ^ e)) =
      (e : F[X]) * ((e : F[X]) - 1) * (1 - X) ^ e := by
    have h3 := congrArg derivative h1
    rw [derivative_mul, hDu, derivative_mul, derivative_neg, derivative_natCast] at h3
    linear_combination (1 - X) * h3 + (1 - (e : F[X])) * h1
  simp only [derivative_mul, derivative_add]
  subst hα'
  rw [pow_add]
  linear_combination (X * (1 - X) * w) * h2 +
    (2 * X * (1 - X) ^ 2 * derivative w + (-γ - (1 - 2 * α) * X) * (1 - X) * w) * h1 +
    ((1 - X) ^ e * w * (1 - X) * ((e : F[X]) * X + γ * (1 - X)) -
      2 * X * (1 - X) ^ 2 * (1 - X) ^ e * derivative w) * he

open Polynomial in
theorem t3es_euler {F : Type*} [Field F] (n e : ℕ)
    (hF : ∀ i : ℕ, 0 < i → i ≤ 2 * n + e → (i : F) ≠ 0)
    (β π : ℕ → F) (hβ0 : β 0 = 1)
    (hβ : ∀ l : ℕ, β (l + 1) * (((l : F) + 1) * ((l : F) - ((2 * n + e : ℕ) : F))) =
      β l * ((l : F) - ((n + e : ℕ) : F)) ^ 2)
    (hπ0 : π 0 = 1)
    (hπ : ∀ j : ℕ, π (j + 1) * (((j : F) + 1) * ((j : F) - ((2 * n + e : ℕ) : F))) =
      π j * ((j : F) - (n : F)) ^ 2) :
    ∑ l ∈ Finset.range (n + e + 1), Polynomial.C (β l) * Polynomial.X ^ l =
      (1 - Polynomial.X) ^ e * ∑ j ∈ Finset.range (n + 1), Polynomial.C (π j) * Polynomial.X ^ j := by
  have hsumc : ∀ (f : ℕ → F) (M N : ℕ),
      (∑ l ∈ Finset.range M, C (f l) * X ^ l).coeff N = if N < M then f N else 0 := by
    intro f M N
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range]
  generalize hW : (∑ j ∈ Finset.range (n + 1), C (π j) * X ^ j) = W
  have hWc : ∀ N, W.coeff N = if N < n + 1 then π N else 0 := by
    intro N
    rw [← hW, hsumc]
  have hMW : X * (1 - X) * derivative (derivative W) +
      (-C ((2 * n + e : ℕ) : F) - (1 - 2 * C (n : F)) * X) * derivative W -
      C (n : F) ^ 2 * W = 0 := by
    ext N
    rw [t3es_coeffM, coeff_zero, hWc, hWc]
    rcases lt_trichotomy N n with h | h | h
    · rw [if_pos (by omega), if_pos (by omega)]
      linear_combination hπ N
    · subst h
      rw [if_neg (by omega), if_pos (by omega)]
      ring
    · rw [if_neg (by omega), if_neg (by omega)]
      ring
  have hMQ : X * (1 - X) * derivative (derivative ((1 - X) ^ e * W)) +
      (-C ((2 * n + e : ℕ) : F) - (1 - 2 * C ((n + e : ℕ) : F)) * X) *
        derivative ((1 - X) ^ e * W) -
      C ((n + e : ℕ) : F) ^ 2 * ((1 - X) ^ e * W) = 0 := by
    have ht := t3es_transform e (C ((n + e : ℕ) : F)) (C (n : F)) (C ((2 * n + e : ℕ) : F))
      (by rw [← map_natCast C e, show (2 : F[X]) = C 2 from (map_ofNat C 2).symm, ← map_mul,
        ← map_sub]; congr 1; push_cast; ring)
      (by rw [← map_sub]; congr 1; push_cast; ring) W
    rw [hMW, mul_zero] at ht
    have hne : (1 - X : F[X]) ^ 2 ≠ 0 := by
      apply pow_ne_zero
      intro h
      have := congrArg (fun p : F[X] => p.coeff 0) h
      simp at this
    exact (mul_eq_zero.mp ht).resolve_left hne
  have hrec : ∀ N : ℕ, ((N : F) + 1) * ((N : F) - ((2 * n + e : ℕ) : F)) *
      ((1 - X) ^ e * W).coeff (N + 1) =
      ((N : F) - ((n + e : ℕ) : F)) ^ 2 * ((1 - X) ^ e * W).coeff N := by
    intro N
    have h := congrArg (fun p : F[X] => p.coeff N) hMQ
    simp only [t3es_coeffM, coeff_zero] at h
    linear_combination h
  have hQ0 : ((1 - X) ^ e * W).coeff 0 = 1 := by
    rw [mul_coeff_zero, coeff_zero_eq_eval_zero ((1 - X) ^ e), hWc]
    simp [hπ0]
  have hQβ : ∀ N, N ≤ n + e → ((1 - X) ^ e * W).coeff N = β N := by
    intro N
    induction N with
    | zero => intro _; rw [hQ0, hβ0]
    | succ N ih =>
      intro hN
      have h1 := hrec N
      have h2 := hβ N
      rw [ih (by omega)] at h1
      have hN1 : (N : F) + 1 ≠ 0 := by
        have := hF (N + 1) (by omega) (by omega)
        push_cast at this
        exact this
      have hN2 : (N : F) - ((2 * n + e : ℕ) : F) ≠ 0 := by
        have := hF (2 * n + e - N) (by omega) (by omega)
        rw [Nat.cast_sub (by omega)] at this
        intro h
        apply this
        linear_combination -h
      apply mul_left_cancel₀ (mul_ne_zero hN1 hN2)
      linear_combination h1 - h2
  have hdeg : ((1 - X : F[X]) ^ e * W).natDegree ≤ n + e := by
    have h1 : (1 - X : F[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have h2 : W.natDegree ≤ n := by
      rw [← hW]
      apply natDegree_sum_le_of_forall_le
      intro j hj
      rw [Finset.mem_range] at hj
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    calc ((1 - X : F[X]) ^ e * W).natDegree ≤ ((1 - X : F[X]) ^ e).natDegree + W.natDegree :=
          natDegree_mul_le
      _ ≤ e * 1 + n := add_le_add (natDegree_pow_le_of_le e h1) h2
      _ = n + e := by ring
  ext N
  rw [hsumc]
  by_cases hN : N ≤ n + e
  · rw [if_pos (by omega), hQβ N hN]
  · rw [if_neg (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

lemma t3es_chs (k j : ℕ) :
    ((j : ℚ) + 1) * (k.choose (j + 1) : ℚ) = ((k : ℚ) - j) * (k.choose j : ℚ) := by
  by_cases h : j ≤ k
  · have := congrArg (fun t : ℕ => (t : ℚ)) (Nat.choose_succ_right_eq k j)
    push_cast [h] at this
    linear_combination this
  · simp [Nat.choose_eq_zero_of_lt (by omega : k < j),
      Nat.choose_eq_zero_of_lt (by omega : k < j + 1)]

lemma t3es_chd (k j : ℕ) :
    (k.choose (j + 1) : ℚ) = ((k : ℚ) - j) / ((j : ℚ) + 1) * (k.choose j : ℚ) := by
  have h := t3es_chs k j
  have hj : (j : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  linear_combination h

lemma t3es_chp (k j : ℕ) :
    ((k + 1).choose (j + 1) : ℚ) = ((k : ℚ) + 1) / ((j : ℚ) + 1) * (k.choose j : ℚ) := by
  have h := congrArg (fun t : ℕ => (t : ℚ)) (Nat.add_one_mul_choose_eq k j)
  push_cast at h
  have hj : (j : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  linear_combination -h

lemma t3es_cb (k : ℕ) :
    ((k : ℚ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℚ) =
      2 * (2 * (k : ℚ) + 1) * ((2 * k).choose k : ℚ) := by
  have := Nat.succ_mul_centralBinom_succ k
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at this
  exact_mod_cast this

lemma t3es_cb4 (k : ℕ) :
    (2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 2) * ((4 * (k + 1)).choose (2 * (k + 1)) : ℚ) =
      4 * (4 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3) * ((4 * k).choose (2 * k) : ℚ) := by
  have h1 := t3es_cb (2 * k)
  have h2 := t3es_cb (2 * k + 1)
  rw [show 2 * (2 * k + 1 + 1) = 4 * (k + 1) by ring, show 2 * k + 1 + 1 = 2 * (k + 1) by ring] at h2
  rw [show 2 * (2 * k) = 4 * k by ring] at h1
  push_cast at h1 h2
  linear_combination (2 * (k : ℚ) + 1) * h2 + 2 * (4 * (k : ℚ) + 3) * h1

lemma t3es_wz (m : ℕ) (f0 f1 f2 G : ℕ → ℚ) (c0 c1 c2 : ℚ)
    (hterm : ∀ k, k < m + 1 → c0 * f0 k + c1 * f1 k + c2 * f2 k = G (k + 1) - G k)
    (hG0 : G 0 = 0)
    (hbd : G (m + 1) + c1 * f1 (m + 1) + c2 * f2 (m + 1) + c2 * f2 (m + 1 + 1) = 0) :
    c0 * ∑ k ∈ range (m + 1), f0 k + c1 * ∑ k ∈ range (m + 1 + 1), f1 k +
      c2 * ∑ k ∈ range (m + 1 + 1 + 1), f2 k = 0 := by
  have hsum : ∑ k ∈ range (m + 1), (c0 * f0 k + c1 * f1 k + c2 * f2 k) = G (m + 1) - G 0 := by
    rw [← Finset.sum_range_sub G (m + 1)]
    exact Finset.sum_congr rfl (fun k hk => hterm k (mem_range.mp hk))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  rw [Finset.sum_range_succ f1 (m + 1), Finset.sum_range_succ f2 (m + 1 + 1),
    Finset.sum_range_succ f2 (m + 1)]
  linear_combination hsum + hbd - hG0

lemma t3es_uniq (S T c0 c1 c2 : ℕ → ℚ) (hc2 : ∀ m, c2 m ≠ 0)
    (hS : ∀ m, c0 m * S m + c1 m * S (m + 1) + c2 m * S (m + 1 + 1) = 0)
    (hT : ∀ m, c0 m * T m + c1 m * T (m + 1) + c2 m * T (m + 1 + 1) = 0)
    (h0 : S 0 = T 0) (h1 : S 1 = T 1) : ∀ m, S m = T m := by
  have key : ∀ m, S m = T m ∧ S (m + 1) = T (m + 1) := by
    intro m
    induction m with
    | zero => exact ⟨h0, h1⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have e := hS m
      have f := hT m
      rw [ih.1, ih.2] at e
      exact mul_left_cancel₀ (hc2 m) (by linear_combination e - f)
  exact fun m => (key m).1

theorem t3es_sun (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((2 * k).choose k : ℤ) ^ 2 * ((4 * k).choose (2 * k) : ℤ) *
        (k.choose (n - k) : ℤ) * (-64) ^ (n - k) =
      ∑ k ∈ Finset.range (n + 1), ((2 * k).choose k : ℤ) * ((4 * k).choose (2 * k) : ℤ) *
        ((2 * (n - k)).choose (n - k) : ℤ) * ((4 * (n - k)).choose (2 * (n - k)) : ℤ) := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℚ, ∀ k, s k =
      ((2 * k).choose k : ℚ) ^ 2 * ((4 * k).choose (2 * k) : ℚ) := ⟨_, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℚ, ∀ k, g k =
      ((2 * k).choose k : ℚ) * ((4 * k).choose (2 * k) : ℚ) := ⟨_, fun _ => rfl⟩
  have hs1 : ∀ k : ℕ, s (k + 1) = 8 * (2 * (k : ℚ) + 1) * (4 * (k : ℚ) + 1) *
      (4 * (k : ℚ) + 3) / ((k : ℚ) + 1) ^ 3 * s k := by
    intro k
    have ha := t3es_cb k
    have hb := t3es_cb4 k
    have hk2 : 2 * (2 * (k : ℚ) + 1) ≠ 0 := by positivity
    have h' : ((k : ℚ) + 1) ^ 3 * s (k + 1) =
        8 * (2 * (k : ℚ) + 1) * (4 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3) * s k := by
      simp only [hs]
      apply mul_left_cancel₀ hk2
      linear_combination ((k : ℚ) + 1) ^ 2 * ((2 * (k + 1)).choose (k + 1) : ℚ) ^ 2 * hb +
        4 * (4 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3) * ((4 * k).choose (2 * k) : ℚ) *
          (((k : ℚ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℚ) +
            2 * (2 * (k : ℚ) + 1) * ((2 * k).choose k : ℚ)) * ha
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
    linear_combination h'
  have hg1 : ∀ k : ℕ, g (k + 1) = 4 * (4 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3) /
      ((k : ℚ) + 1) ^ 2 * g k := by
    intro k
    have ha := t3es_cb k
    have hb := t3es_cb4 k
    have hk2 : 2 * (2 * (k : ℚ) + 1) ≠ 0 := by positivity
    have h' : ((k : ℚ) + 1) ^ 2 * g (k + 1) =
        4 * (4 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3) * g k := by
      simp only [hg]
      apply mul_left_cancel₀ hk2
      linear_combination ((k : ℚ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℚ) * hb +
        4 * (4 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3) * ((4 * k).choose (2 * k) : ℚ) * ha
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
    linear_combination h'
  have hs0 : s 0 = 1 := by simp [hs]
  have hg0 : g 0 = 1 := by simp [hg]
  have hg01 : g 1 = 12 := by
    have h := hg1 0
    rw [hg0] at h
    norm_num at h
    exact h
  have hs11 : s 1 = 24 := by
    have h := hs1 0
    rw [hs0] at h
    norm_num at h
    exact h
  obtain ⟨SL, hSL⟩ : ∃ SL : ℕ → ℚ, ∀ m, SL m =
      ∑ k ∈ range (m + 1), s k * (k.choose (m - k) : ℚ) * (-64) ^ (m - k) := ⟨_, fun _ => rfl⟩
  obtain ⟨SR, hSR⟩ : ∃ SR : ℕ → ℚ, ∀ m, SR m =
      ∑ k ∈ range (m + 1), g k * g (m - k) := ⟨_, fun _ => rfl⟩
  have recL : ∀ m : ℕ, 1024 * ((m : ℚ) + 1) * (2 * (m : ℚ) + 1) * (2 * (m : ℚ) + 3) * SL m +
      (-8 * (2 * (m : ℚ) + 3) * (8 * (m : ℚ) ^ 2 + 24 * (m : ℚ) + 19)) * SL (m + 1) +
      ((m : ℚ) + 2) ^ 3 * SL (m + 1 + 1) = 0 := by
    intro m
    simp only [hSL]
    refine t3es_wz m (fun k => s k * (k.choose (m - k) : ℚ) * (-64) ^ (m - k))
      (fun k => s k * (k.choose (m + 1 - k) : ℚ) * (-64) ^ (m + 1 - k))
      (fun k => s k * (k.choose (m + 1 + 1 - k) : ℚ) * (-64) ^ (m + 1 + 1 - k))
      (fun k => -((m : ℚ) + 2) * (k : ℚ) ^ 2 *
        (s k * (k.choose (m + 1 + 1 - k) : ℚ) * (-64) ^ (m + 1 + 1 - k))) _ _ _ ?_ ?_ ?_
    · intro k hk
      obtain ⟨j, rfl⟩ : ∃ j, m = k + j := ⟨m - k, by omega⟩
      rw [show k + j - k = j by omega, show k + j + 1 - k = j + 1 by omega,
        show k + j + 1 + 1 - k = j + 1 + 1 by omega,
        show k + j + 1 + 1 - (k + 1) = j + 1 by omega]
      rw [t3es_chd k (j + 1), t3es_chd k j, t3es_chp k j, hs1 k]
      have hj1 : (j : ℚ) + 1 ≠ 0 := by positivity
      have hj2 : (j : ℚ) + 1 + 1 ≠ 0 := by positivity
      have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    · simp
    · simp only [Nat.sub_self, show m + 2 - (m + 1) = 1 by omega,
        Nat.choose_zero_right,
        Nat.choose_one_right, pow_zero, pow_one, hs1 (m + 1)]
      have hm2 : (m : ℚ) + 1 + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
  have recR : ∀ m : ℕ, 1024 * ((m : ℚ) + 1) * (2 * (m : ℚ) + 1) * (2 * (m : ℚ) + 3) * SR m +
      (-8 * (2 * (m : ℚ) + 3) * (8 * (m : ℚ) ^ 2 + 24 * (m : ℚ) + 19)) * SR (m + 1) +
      ((m : ℚ) + 2) ^ 3 * SR (m + 1 + 1) = 0 := by
    intro m
    simp only [hSR]
    refine t3es_wz m (fun k => g k * g (m - k)) (fun k => g k * g (m + 1 - k))
      (fun k => g k * g (m + 1 + 1 - k))
      (fun k => 4 * (k : ℚ) ^ 2 * (16 * (m : ℚ) ^ 2 - 16 * (m : ℚ) * k + 55 * (m : ℚ) -
        26 * (k : ℚ) + 46) * g k * g (m + 1 - k) / ((m + 1 + 1 - k : ℕ) : ℚ) ^ 2) _ _ _ ?_ ?_ ?_
    · intro k hk
      obtain ⟨j, rfl⟩ : ∃ j, m = k + j := ⟨m - k, by omega⟩
      rw [show k + j - k = j by omega, show k + j + 1 - k = j + 1 by omega,
        show k + j + 1 + 1 - k = j + 1 + 1 by omega,
        show k + j + 1 + 1 - (k + 1) = j + 1 by omega,
        show k + j + 1 - (k + 1) = j by omega]
      rw [hg1 (j + 1), hg1 j, hg1 k]
      have hj1 : (j : ℚ) + 1 ≠ 0 := by positivity
      have hj2 : (j : ℚ) + 1 + 1 ≠ 0 := by positivity
      have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    · simp
    · simp only [Nat.sub_self, show m + 2 - (m + 1) = 1 by omega,
        hg1 (m + 1), hg0, hg01]
      have hm2 : (m : ℚ) + 1 + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
  have h0 : SL 0 = SR 0 := by
    rw [hSL, hSR]
    simp [hs0, hg0]
  have h1 : SL 1 = SR 1 := by
    rw [hSL, hSR]
    simp [Finset.sum_range_succ, hs0, hg0, hg01, hs11]
    norm_num
  have key := t3es_uniq SL SR
    (fun m => 1024 * ((m : ℚ) + 1) * (2 * (m : ℚ) + 1) * (2 * (m : ℚ) + 3))
    (fun m => -8 * (2 * (m : ℚ) + 3) * (8 * (m : ℚ) ^ 2 + 24 * (m : ℚ) + 19))
    (fun m => ((m : ℚ) + 2) ^ 3) (fun m => (by positivity : ((m : ℚ) + 2) ^ 3 ≠ 0)) recL recR h0 h1 n
  rw [hSL, hSR] at key
  simp only [hs, hg] at key
  apply Int.cast_injective (α := ℚ)
  push_cast
  simp only [mul_assoc] at key ⊢
  exact key

end t3es

section t3ca
open Finset Polynomial

set_option maxHeartbeats 4000000 in
theorem t3ca_A {R : Type*} [CommRing R] (x Na Nb Da Db Wa Wb : R)
    (hNa : Na = -(6908733 * x ^ 13) - 179627058 * x ^ 12 - 2714364432 * x ^ 11 - 25500389382 * x ^ 10 - 154096730775 * x ^ 9 - 626419426932 * x ^ 8 - 1769046115824 * x ^ 7 - 3522033556236 * x ^ 6 - 4931695770651 * x ^ 5 - 4753262635290 * x ^ 4 - 3000285808416 * x ^ 3 - 1115240571822 * x ^ 2 - 184790658481 * x ^ 1) (hNb : Nb = 32240754 * x ^ 12 + 695479122 * x ^ 11 + 6991126038 * x ^ 10 + 42685734780 * x ^ 9 + 173722394196 * x ^ 8 + 490643206092 * x ^ 7 + 976836253068 * x ^ 6 + 1367806303656 * x ^ 5 + 1318317858234 * x ^ 4 + 832129563330 * x ^ 3 + 309312082014 * x ^ 2 + 51251707260 * x ^ 1) (hDa : Da = 9477 * x ^ 6 + 34749 * x ^ 5 + 283257 * x ^ 4 + 638118 * x ^ 3 + 782145 * x ^ 2 + 450957 * x ^ 1 + 84305 * x ^ 0) (hDb : Db = -(22113 * x ^ 5) - 71604 * x ^ 4 - 177606 * x ^ 3 - 216918 * x ^ 2 - 125073 * x ^ 1 - 23382 * x ^ 0) (hWa : Wa = -(65474062641 * x ^ 18) - 720214689051 * x ^ 17 - 15080859094977 * x ^ 16 - 165343832856072 * x ^ 15 - 1050640458512580 * x ^ 14 - 4664761294752468 * x ^ 13 - 15729437435535252 * x ^ 12 - 42292692879895224 * x ^ 11 - 96164502278594958 * x ^ 10 - 198959377186383138 * x ^ 9 - 393832240765858206 * x ^ 8 - 731973437322501816 * x ^ 7 - 1191864021680562516 * x ^ 6 - 1586200362756213204 * x ^ 5 - 1634893655231489796 * x ^ 4 - 1241490657651286536 * x ^ 3 - 650456005462605225 * x ^ 2 - 209416122313536411 * x ^ 1 - 31157552912233865 * x ^ 0) (hWb : Wb = 458318438487 * x ^ 17 + 6067263138066 * x ^ 16 + 48247109270568 * x ^ 15 + 288823065066432 * x ^ 14 + 1288515541864356 * x ^ 13 + 4360681785141864 * x ^ 12 + 11729970934612632 * x ^ 11 + 26671322714911056 * x ^ 10 + 55181409431575050 * x ^ 9 + 109229410580666220 * x ^ 8 + 203012904648070296 * x ^ 7 + 330563603349888480 * x ^ 6 + 439932826236700836 * x ^ 5 + 453437915682144744 * x ^ 4 + 344327555705478696 * x ^ 3 + 180404036932992912 * x ^ 2 + 58081582070022615 * x ^ 1 + 8641550357157042 * x ^ 0) :
    234*Da^4*Na - 845*Da^4*Nb - 3380*Da^3*Db*Na + 12168*Da^3*Db*Nb + 18252*Da^2*Db^2*Na - 65910*Da^2*Db^2*Nb + 468*Da^2*Na^2 + 6084*Da^2*Nb^2 - 43940*Da*Db^3*Na + 158184*Da*Db^3*Nb + 24336*Da*Db*Na*Nb + 39546*Db^4*Na - 142805*Db^4*Nb + 6084*Db^2*Na^2 + 79092*Db^2*Nb^2 + 117*Na^3 + 4563*Na*Nb^2 + 9*Wa^2*x^3 + 36*Wa^2*x^2 + 18*Wa^2*x - 130*Wa*Wb*x + 117*Wb^2*x^3 + 468*Wb^2*x^2 + 234*Wb^2*x = 0 := by
  subst hNa hNb hDa hDb hWa hWb
  ring

set_option maxHeartbeats 4000000 in
theorem t3ca_B {R : Type*} [CommRing R] (x Na Nb Da Db Wa Wb : R)
    (hNa : Na = -(6908733 * x ^ 13) - 179627058 * x ^ 12 - 2714364432 * x ^ 11 - 25500389382 * x ^ 10 - 154096730775 * x ^ 9 - 626419426932 * x ^ 8 - 1769046115824 * x ^ 7 - 3522033556236 * x ^ 6 - 4931695770651 * x ^ 5 - 4753262635290 * x ^ 4 - 3000285808416 * x ^ 3 - 1115240571822 * x ^ 2 - 184790658481 * x ^ 1) (hNb : Nb = 32240754 * x ^ 12 + 695479122 * x ^ 11 + 6991126038 * x ^ 10 + 42685734780 * x ^ 9 + 173722394196 * x ^ 8 + 490643206092 * x ^ 7 + 976836253068 * x ^ 6 + 1367806303656 * x ^ 5 + 1318317858234 * x ^ 4 + 832129563330 * x ^ 3 + 309312082014 * x ^ 2 + 51251707260 * x ^ 1) (hDa : Da = 9477 * x ^ 6 + 34749 * x ^ 5 + 283257 * x ^ 4 + 638118 * x ^ 3 + 782145 * x ^ 2 + 450957 * x ^ 1 + 84305 * x ^ 0) (hDb : Db = -(22113 * x ^ 5) - 71604 * x ^ 4 - 177606 * x ^ 3 - 216918 * x ^ 2 - 125073 * x ^ 1 - 23382 * x ^ 0) (hWa : Wa = -(65474062641 * x ^ 18) - 720214689051 * x ^ 17 - 15080859094977 * x ^ 16 - 165343832856072 * x ^ 15 - 1050640458512580 * x ^ 14 - 4664761294752468 * x ^ 13 - 15729437435535252 * x ^ 12 - 42292692879895224 * x ^ 11 - 96164502278594958 * x ^ 10 - 198959377186383138 * x ^ 9 - 393832240765858206 * x ^ 8 - 731973437322501816 * x ^ 7 - 1191864021680562516 * x ^ 6 - 1586200362756213204 * x ^ 5 - 1634893655231489796 * x ^ 4 - 1241490657651286536 * x ^ 3 - 650456005462605225 * x ^ 2 - 209416122313536411 * x ^ 1 - 31157552912233865 * x ^ 0) (hWb : Wb = 458318438487 * x ^ 17 + 6067263138066 * x ^ 16 + 48247109270568 * x ^ 15 + 288823065066432 * x ^ 14 + 1288515541864356 * x ^ 13 + 4360681785141864 * x ^ 12 + 11729970934612632 * x ^ 11 + 26671322714911056 * x ^ 10 + 55181409431575050 * x ^ 9 + 109229410580666220 * x ^ 8 + 203012904648070296 * x ^ 7 + 330563603349888480 * x ^ 6 + 439932826236700836 * x ^ 5 + 453437915682144744 * x ^ 4 + 344327555705478696 * x ^ 3 + 180404036932992912 * x ^ 2 + 58081582070022615 * x ^ 1 + 8641550357157042 * x ^ 0) :
    -65*Da^4*Na + 234*Da^4*Nb + 936*Da^3*Db*Na - 3380*Da^3*Db*Nb - 5070*Da^2*Db^2*Na + 18252*Da^2*Db^2*Nb + 936*Da^2*Na*Nb + 12168*Da*Db^3*Na - 43940*Da*Db^3*Nb + 936*Da*Db*Na^2 + 12168*Da*Db*Nb^2 - 10985*Db^4*Na + 39546*Db^4*Nb + 12168*Db^2*Na*Nb + 351*Na^2*Nb + 1521*Nb^3 - 5*Wa^2*x + 18*Wa*Wb*x^3 + 72*Wa*Wb*x^2 + 36*Wa*Wb*x - 65*Wb^2*x = 0 := by
  subst hNa hNb hDa hDb hWa hWb
  ring

set_option maxHeartbeats 1000000 in
theorem t3ca_relWa {R : Type*} [CommRing R] (x Na Nb Da Db Na1 Nb1 Da1 Db1 Wa : R)
    (hNa : Na = -(6908733 * x ^ 13) - 179627058 * x ^ 12 - 2714364432 * x ^ 11 - 25500389382 * x ^ 10 - 154096730775 * x ^ 9 - 626419426932 * x ^ 8 - 1769046115824 * x ^ 7 - 3522033556236 * x ^ 6 - 4931695770651 * x ^ 5 - 4753262635290 * x ^ 4 - 3000285808416 * x ^ 3 - 1115240571822 * x ^ 2 - 184790658481 * x ^ 1) (hNb : Nb = 32240754 * x ^ 12 + 695479122 * x ^ 11 + 6991126038 * x ^ 10 + 42685734780 * x ^ 9 + 173722394196 * x ^ 8 + 490643206092 * x ^ 7 + 976836253068 * x ^ 6 + 1367806303656 * x ^ 5 + 1318317858234 * x ^ 4 + 832129563330 * x ^ 3 + 309312082014 * x ^ 2 + 51251707260 * x ^ 1) (hDa : Da = 9477 * x ^ 6 + 34749 * x ^ 5 + 283257 * x ^ 4 + 638118 * x ^ 3 + 782145 * x ^ 2 + 450957 * x ^ 1 + 84305 * x ^ 0) (hDb : Db = -(22113 * x ^ 5) - 71604 * x ^ 4 - 177606 * x ^ 3 - 216918 * x ^ 2 - 125073 * x ^ 1 - 23382 * x ^ 0) (hNa1 : Na1 = -(89813529 * x ^ 12) - 2155524696 * x ^ 11 - 29858008752 * x ^ 10 - 255003893820 * x ^ 9 - 1386870576975 * x ^ 8 - 5011355415456 * x ^ 7 - 12383322810768 * x ^ 6 - 21132201337416 * x ^ 5 - 24658478853255 * x ^ 4 - 19013050541160 * x ^ 3 - 9000857425248 * x ^ 2 - 2230481143644 * x ^ 1 - 184790658481 * x ^ 0) (hNb1 : Nb1 = 386889048 * x ^ 11 + 7650270342 * x ^ 10 + 69911260380 * x ^ 9 + 384171613020 * x ^ 8 + 1389779153568 * x ^ 7 + 3434502442644 * x ^ 6 + 5861017518408 * x ^ 5 + 6839031518280 * x ^ 4 + 5273271432936 * x ^ 3 + 2496388689990 * x ^ 2 + 618624164028 * x ^ 1 + 51251707260 * x ^ 0) (hDa1 : Da1 = 56862 * x ^ 5 + 173745 * x ^ 4 + 1133028 * x ^ 3 + 1914354 * x ^ 2 + 1564290 * x ^ 1 + 450957 * x ^ 0) (hDb1 : Db1 = -(110565 * x ^ 4) - 286416 * x ^ 3 - 532818 * x ^ 2 - 433836 * x ^ 1 - 125073 * x ^ 0)
    (hWa : Wa = -(65474062641 * x ^ 18) - 720214689051 * x ^ 17 - 15080859094977 * x ^ 16 - 165343832856072 * x ^ 15 - 1050640458512580 * x ^ 14 - 4664761294752468 * x ^ 13 - 15729437435535252 * x ^ 12 - 42292692879895224 * x ^ 11 - 96164502278594958 * x ^ 10 - 198959377186383138 * x ^ 9 - 393832240765858206 * x ^ 8 - 731973437322501816 * x ^ 7 - 1191864021680562516 * x ^ 6 - 1586200362756213204 * x ^ 5 - 1634893655231489796 * x ^ 4 - 1241490657651286536 * x ^ 3 - 650456005462605225 * x ^ 2 - 209416122313536411 * x ^ 1 - 31157552912233865 * x ^ 0) :
    Wa = Na1 * Da + 13 * Nb1 * Db - 2 * Na * Da1 - 26 * Nb * Db1 := by
  subst hNa hNb hDa hDb hNa1 hNb1 hDa1 hDb1 hWa
  ring

set_option maxHeartbeats 1000000 in
theorem t3ca_relWb {R : Type*} [CommRing R] (x Na Nb Da Db Na1 Nb1 Da1 Db1 Wb : R)
    (hNa : Na = -(6908733 * x ^ 13) - 179627058 * x ^ 12 - 2714364432 * x ^ 11 - 25500389382 * x ^ 10 - 154096730775 * x ^ 9 - 626419426932 * x ^ 8 - 1769046115824 * x ^ 7 - 3522033556236 * x ^ 6 - 4931695770651 * x ^ 5 - 4753262635290 * x ^ 4 - 3000285808416 * x ^ 3 - 1115240571822 * x ^ 2 - 184790658481 * x ^ 1) (hNb : Nb = 32240754 * x ^ 12 + 695479122 * x ^ 11 + 6991126038 * x ^ 10 + 42685734780 * x ^ 9 + 173722394196 * x ^ 8 + 490643206092 * x ^ 7 + 976836253068 * x ^ 6 + 1367806303656 * x ^ 5 + 1318317858234 * x ^ 4 + 832129563330 * x ^ 3 + 309312082014 * x ^ 2 + 51251707260 * x ^ 1) (hDa : Da = 9477 * x ^ 6 + 34749 * x ^ 5 + 283257 * x ^ 4 + 638118 * x ^ 3 + 782145 * x ^ 2 + 450957 * x ^ 1 + 84305 * x ^ 0) (hDb : Db = -(22113 * x ^ 5) - 71604 * x ^ 4 - 177606 * x ^ 3 - 216918 * x ^ 2 - 125073 * x ^ 1 - 23382 * x ^ 0) (hNa1 : Na1 = -(89813529 * x ^ 12) - 2155524696 * x ^ 11 - 29858008752 * x ^ 10 - 255003893820 * x ^ 9 - 1386870576975 * x ^ 8 - 5011355415456 * x ^ 7 - 12383322810768 * x ^ 6 - 21132201337416 * x ^ 5 - 24658478853255 * x ^ 4 - 19013050541160 * x ^ 3 - 9000857425248 * x ^ 2 - 2230481143644 * x ^ 1 - 184790658481 * x ^ 0) (hNb1 : Nb1 = 386889048 * x ^ 11 + 7650270342 * x ^ 10 + 69911260380 * x ^ 9 + 384171613020 * x ^ 8 + 1389779153568 * x ^ 7 + 3434502442644 * x ^ 6 + 5861017518408 * x ^ 5 + 6839031518280 * x ^ 4 + 5273271432936 * x ^ 3 + 2496388689990 * x ^ 2 + 618624164028 * x ^ 1 + 51251707260 * x ^ 0) (hDa1 : Da1 = 56862 * x ^ 5 + 173745 * x ^ 4 + 1133028 * x ^ 3 + 1914354 * x ^ 2 + 1564290 * x ^ 1 + 450957 * x ^ 0) (hDb1 : Db1 = -(110565 * x ^ 4) - 286416 * x ^ 3 - 532818 * x ^ 2 - 433836 * x ^ 1 - 125073 * x ^ 0)
    (hWb : Wb = 458318438487 * x ^ 17 + 6067263138066 * x ^ 16 + 48247109270568 * x ^ 15 + 288823065066432 * x ^ 14 + 1288515541864356 * x ^ 13 + 4360681785141864 * x ^ 12 + 11729970934612632 * x ^ 11 + 26671322714911056 * x ^ 10 + 55181409431575050 * x ^ 9 + 109229410580666220 * x ^ 8 + 203012904648070296 * x ^ 7 + 330563603349888480 * x ^ 6 + 439932826236700836 * x ^ 5 + 453437915682144744 * x ^ 4 + 344327555705478696 * x ^ 3 + 180404036932992912 * x ^ 2 + 58081582070022615 * x ^ 1 + 8641550357157042 * x ^ 0) :
    Wb = Na1 * Db + Nb1 * Da - 2 * Na * Db1 - 2 * Nb * Da1 := by
  subst hNa hNb hDa hDb hNa1 hNb1 hDa1 hDb1 hWb
  ring

set_option maxHeartbeats 1000000 in
theorem t3ca_dNa {R : Type*} [CommRing R] (P P1 : R[X])
    (h : P = -(6908733 * X ^ 13) - 179627058 * X ^ 12 - 2714364432 * X ^ 11 - 25500389382 * X ^ 10 - 154096730775 * X ^ 9 - 626419426932 * X ^ 8 - 1769046115824 * X ^ 7 - 3522033556236 * X ^ 6 - 4931695770651 * X ^ 5 - 4753262635290 * X ^ 4 - 3000285808416 * X ^ 3 - 1115240571822 * X ^ 2 - 184790658481 * X ^ 1)
    (h1 : P1 = -(89813529 * X ^ 12) - 2155524696 * X ^ 11 - 29858008752 * X ^ 10 - 255003893820 * X ^ 9 - 1386870576975 * X ^ 8 - 5011355415456 * X ^ 7 - 12383322810768 * X ^ 6 - 21132201337416 * X ^ 5 - 24658478853255 * X ^ 4 - 19013050541160 * X ^ 3 - 9000857425248 * X ^ 2 - 2230481143644 * X ^ 1 - 184790658481 * X ^ 0) :
    derivative P = P1 := by
  subst h h1
  simp only [derivative_sub, derivative_neg, derivative_mul, derivative_ofNat, derivative_X_pow, zero_mul, zero_add, map_ofNat, Nat.cast_ofNat, Nat.cast_one, map_one]
  ring

set_option maxHeartbeats 1000000 in
theorem t3ca_dNb {R : Type*} [CommRing R] (P P1 : R[X])
    (h : P = 32240754 * X ^ 12 + 695479122 * X ^ 11 + 6991126038 * X ^ 10 + 42685734780 * X ^ 9 + 173722394196 * X ^ 8 + 490643206092 * X ^ 7 + 976836253068 * X ^ 6 + 1367806303656 * X ^ 5 + 1318317858234 * X ^ 4 + 832129563330 * X ^ 3 + 309312082014 * X ^ 2 + 51251707260 * X ^ 1)
    (h1 : P1 = 386889048 * X ^ 11 + 7650270342 * X ^ 10 + 69911260380 * X ^ 9 + 384171613020 * X ^ 8 + 1389779153568 * X ^ 7 + 3434502442644 * X ^ 6 + 5861017518408 * X ^ 5 + 6839031518280 * X ^ 4 + 5273271432936 * X ^ 3 + 2496388689990 * X ^ 2 + 618624164028 * X ^ 1 + 51251707260 * X ^ 0) :
    derivative P = P1 := by
  subst h h1
  simp only [derivative_add, derivative_mul, derivative_ofNat, derivative_X_pow, zero_mul, zero_add, map_ofNat, Nat.cast_ofNat, Nat.cast_one, map_one]
  ring

set_option maxHeartbeats 1000000 in
theorem t3ca_dDa {R : Type*} [CommRing R] (P P1 : R[X])
    (h : P = 9477 * X ^ 6 + 34749 * X ^ 5 + 283257 * X ^ 4 + 638118 * X ^ 3 + 782145 * X ^ 2 + 450957 * X ^ 1 + 84305 * X ^ 0)
    (h1 : P1 = 56862 * X ^ 5 + 173745 * X ^ 4 + 1133028 * X ^ 3 + 1914354 * X ^ 2 + 1564290 * X ^ 1 + 450957 * X ^ 0) :
    derivative P = P1 := by
  subst h h1
  simp only [derivative_add, derivative_mul, derivative_ofNat, derivative_X_pow, zero_mul, zero_add, map_ofNat, Nat.cast_ofNat, Nat.cast_one, map_one, Nat.cast_zero, map_zero, mul_zero, add_zero]
  ring

set_option maxHeartbeats 1000000 in
theorem t3ca_dDb {R : Type*} [CommRing R] (P P1 : R[X])
    (h : P = -(22113 * X ^ 5) - 71604 * X ^ 4 - 177606 * X ^ 3 - 216918 * X ^ 2 - 125073 * X ^ 1 - 23382 * X ^ 0)
    (h1 : P1 = -(110565 * X ^ 4) - 286416 * X ^ 3 - 532818 * X ^ 2 - 433836 * X ^ 1 - 125073 * X ^ 0) :
    derivative P = P1 := by
  subst h h1
  simp only [derivative_sub, derivative_neg, derivative_mul, derivative_ofNat, derivative_X_pow, zero_mul, zero_add, map_ofNat, Nat.cast_ofNat, Nat.cast_one, map_one, Nat.cast_zero, map_zero, mul_zero, sub_zero]
  ring

set_option maxHeartbeats 1000000 in
theorem t3ca_cDa {R : Type*} [CommRing R] (P : R[X])
    (h : P = 9477 * X ^ 6 + 34749 * X ^ 5 + 283257 * X ^ 4 + 638118 * X ^ 3 + 782145 * X ^ 2 + 450957 * X ^ 1 + 84305 * X ^ 0) :
    P.coeff 6 = 9477 := by
  subst h
  simp only [coeff_add, coeff_ofNat_mul, coeff_X_pow]
  norm_num

set_option maxHeartbeats 1000000 in
theorem t3ca_cDb {R : Type*} [CommRing R] (P : R[X])
    (h : P = -(22113 * X ^ 5) - 71604 * X ^ 4 - 177606 * X ^ 3 - 216918 * X ^ 2 - 125073 * X ^ 1 - 23382 * X ^ 0) :
    P.coeff 6 = 0 := by
  subst h
  simp only [coeff_sub, coeff_neg, coeff_ofNat_mul, coeff_X_pow]
  norm_num

set_option maxHeartbeats 1000000 in
theorem t3ca_cWa {R : Type*} [CommRing R] (P : R[X])
    (h : P = -(65474062641 * X ^ 18) - 720214689051 * X ^ 17 - 15080859094977 * X ^ 16 - 165343832856072 * X ^ 15 - 1050640458512580 * X ^ 14 - 4664761294752468 * X ^ 13 - 15729437435535252 * X ^ 12 - 42292692879895224 * X ^ 11 - 96164502278594958 * X ^ 10 - 198959377186383138 * X ^ 9 - 393832240765858206 * X ^ 8 - 731973437322501816 * X ^ 7 - 1191864021680562516 * X ^ 6 - 1586200362756213204 * X ^ 5 - 1634893655231489796 * X ^ 4 - 1241490657651286536 * X ^ 3 - 650456005462605225 * X ^ 2 - 209416122313536411 * X ^ 1 - 31157552912233865 * X ^ 0) :
    P.coeff 18 = -65474062641 := by
  subst h
  simp only [coeff_sub, coeff_neg, coeff_ofNat_mul, coeff_X_pow]
  norm_num

set_option maxHeartbeats 1000000 in
theorem t3ca_cWb {R : Type*} [CommRing R] (P : R[X])
    (h : P = 458318438487 * X ^ 17 + 6067263138066 * X ^ 16 + 48247109270568 * X ^ 15 + 288823065066432 * X ^ 14 + 1288515541864356 * X ^ 13 + 4360681785141864 * X ^ 12 + 11729970934612632 * X ^ 11 + 26671322714911056 * X ^ 10 + 55181409431575050 * X ^ 9 + 109229410580666220 * X ^ 8 + 203012904648070296 * X ^ 7 + 330563603349888480 * X ^ 6 + 439932826236700836 * X ^ 5 + 453437915682144744 * X ^ 4 + 344327555705478696 * X ^ 3 + 180404036932992912 * X ^ 2 + 58081582070022615 * X ^ 1 + 8641550357157042 * X ^ 0) :
    P.coeff 18 = 0 := by
  subst h
  simp only [coeff_add, coeff_ofNat_mul, coeff_X_pow]
  norm_num

theorem t3ca_trinomial {R : Type*} [CommRing R] (a0 : R) (m : ℕ) :
    ((X ^ 3 + 4 * X ^ 2 + C a0 * X : R[X]) ^ m).coeff (2 * m) =
      ∑ i ∈ Finset.range (m + 1), (m.choose (2 * i) : R) * ((2 * i).choose i : R) *
        4 ^ (m - 2 * i) * a0 ^ i := by
  have hf : (X ^ 3 + 4 * X ^ 2 + C a0 * X : R[X]) = (X ^ 3 + C a0 * X) + C 4 * X ^ 2 := by
    rw [map_ofNat C 4]
    ring
  have hexp : ((X ^ 3 + C a0 * X) + C 4 * X ^ 2 : R[X]) ^ m =
      ∑ j ∈ range (m + 1), ∑ k ∈ range (j + 1),
        C (a0 ^ (j - k) * 4 ^ (m - j) * (j.choose k : R) * (m.choose j : R)) *
          X ^ (3 * k + (j - k) + 2 * (m - j)) := by
    rw [add_pow]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [add_pow, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [map_mul, map_pow, map_natCast, map_ofNat]
    ring
  rw [hf, hexp, finsetSum_coeff]
  simp_rw [finsetSum_coeff, coeff_C_mul_X_pow]
  have step1 : ∀ j ∈ range (m + 1),
      (∑ k ∈ range (j + 1), if 2 * m = 3 * k + (j - k) + 2 * (m - j) then
        a0 ^ (j - k) * 4 ^ (m - j) * (j.choose k : R) * (m.choose j : R) else 0) =
      ∑ k ∈ range (m + 1), if j = 2 * k then
        a0 ^ (j - k) * 4 ^ (m - j) * (j.choose k : R) * (m.choose j : R) else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← Finset.sum_subset (s₁ := range (j + 1)) (s₂ := range (m + 1))]
    · refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [Finset.mem_range] at hk
      have e : (2 * m = 3 * k + (j - k) + 2 * (m - j)) ↔ (j = 2 * k) := by omega
      simp only [e]
    · intro k hk
      simp only [Finset.mem_range] at hk ⊢
      omega
    · intro k _ hk
      simp only [Finset.mem_range] at hk
      have : ¬ (j = 2 * k) := by omega
      simp only [this, if_false]
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · have e : 2 * i - i = i := by omega
    rw [e]
    ring
  · simp only [Finset.mem_range, not_lt] at h
    rw [Nat.choose_eq_zero_of_lt (by omega : m < 2 * i)]
    simp

theorem t3ca_W {R : Type*} [CommRing R] (S Na Nb Da Db Na1 Nb1 Da1 Db1 Wa Wb : R)
    (hS : S ^ 2 = 13)
    (hWa : Wa = Na1 * Da + 13 * Nb1 * Db - 2 * Na * Da1 - 26 * Nb * Db1)
    (hWb : Wb = Na1 * Db + Nb1 * Da - 2 * Na * Db1 - 2 * Nb * Da1) :
    (Na1 + S * Nb1) * (Da + S * Db) - 2 * (Na + S * Nb) * (Da1 + S * Db1) = Wa + S * Wb := by
  rw [hWa, hWb]
  linear_combination (Nb1 * Db - 2 * Nb * Db1) * hS

theorem t3ca_scale {R : Type*} [CommRing R] (N D W x a c S : R)
    (hE : 13 * (9 * N ^ 3 + 36 * N ^ 2 * D ^ 2 + (18 - 5 * S) * N * D ^ 4) +
      (9 * x ^ 3 + 36 * x ^ 2 + (18 - 5 * S) * x) * W ^ 2 = 0)
    (ha : 9 * a = 18 - 5 * S) (hc : 13 * c = -1) :
    117 * (N ^ 3 + 4 * N ^ 2 * D ^ 2 + a * N * D ^ 4 - c * (x ^ 3 + 4 * x ^ 2 + a * x) * W ^ 2) = 0 := by
  linear_combination hE + (13 * N * D ^ 4 + x * W ^ 2) * ha -
    (9 * x ^ 3 + 36 * x ^ 2 + 9 * a * x) * W ^ 2 * hc

set_option maxHeartbeats 1000000 in
theorem t3ca_split {R : Type*} [CommRing R] (S Na Nb Da Db Wa Wb x N D W : R)
    (hS : S ^ 2 = 13) (hN : N = Na + S * Nb) (hD : D = Da + S * Db) (hW : W = Wa + S * Wb)
    (hA : 234*Da^4*Na - 845*Da^4*Nb - 3380*Da^3*Db*Na + 12168*Da^3*Db*Nb + 18252*Da^2*Db^2*Na - 65910*Da^2*Db^2*Nb + 468*Da^2*Na^2 + 6084*Da^2*Nb^2 - 43940*Da*Db^3*Na + 158184*Da*Db^3*Nb + 24336*Da*Db*Na*Nb + 39546*Db^4*Na - 142805*Db^4*Nb + 6084*Db^2*Na^2 + 79092*Db^2*Nb^2 + 117*Na^3 + 4563*Na*Nb^2 + 9*Wa^2*x^3 + 36*Wa^2*x^2 + 18*Wa^2*x - 130*Wa*Wb*x + 117*Wb^2*x^3 + 468*Wb^2*x^2 + 234*Wb^2*x = 0)
    (hB : -65*Da^4*Na + 234*Da^4*Nb + 936*Da^3*Db*Na - 3380*Da^3*Db*Nb - 5070*Da^2*Db^2*Na + 18252*Da^2*Db^2*Nb + 936*Da^2*Na*Nb + 12168*Da*Db^3*Na - 43940*Da*Db^3*Nb + 936*Da*Db*Na^2 + 12168*Da*Db*Nb^2 - 10985*Db^4*Na + 39546*Db^4*Nb + 12168*Db^2*Na*Nb + 351*Na^2*Nb + 1521*Nb^3 - 5*Wa^2*x + 18*Wa*Wb*x^3 + 72*Wa*Wb*x^2 + 36*Wa*Wb*x - 65*Wb^2*x = 0) :
    13 * (9 * N ^ 3 + 36 * N ^ 2 * D ^ 2 + (18 - 5 * S) * N * D ^ 4) +
      (9 * x ^ 3 + 36 * x ^ 2 + (18 - 5 * S) * x) * W ^ 2 = 0 := by
  subst hN hD hW
  linear_combination hA + S * hB + (-65*Da^4*Nb - 260*Da^3*Db*Na - 260*Da^3*Db*Nb*S + 936*Da^3*Db*Nb - 390*Da^2*Db^2*Na*S + 1404*Da^2*Db^2*Na - 390*Da^2*Db^2*Nb*S^2 + 1404*Da^2*Db^2*Nb*S - 5070*Da^2*Db^2*Nb + 468*Da^2*Nb^2 - 260*Da*Db^3*Na*S^2 + 936*Da*Db^3*Na*S - 3380*Da*Db^3*Na - 260*Da*Db^3*Nb*S^3 + 936*Da*Db^3*Nb*S^2 - 3380*Da*Db^3*Nb*S + 12168*Da*Db^3*Nb + 1872*Da*Db*Na*Nb + 936*Da*Db*Nb^2*S - 65*Db^4*Na*S^3 + 234*Db^4*Na*S^2 - 845*Db^4*Na*S + 3042*Db^4*Na - 65*Db^4*Nb*S^4 + 234*Db^4*Nb*S^3 - 845*Db^4*Nb*S^2 + 3042*Db^4*Nb*S - 10985*Db^4*Nb + 468*Db^2*Na^2 + 936*Db^2*Na*Nb*S + 468*Db^2*Nb^2*S^2 + 6084*Db^2*Nb^2 + 351*Na*Nb^2 + 117*Nb^3*S - 5*S*Wb^2*x - 10*Wa*Wb*x + 9*Wb^2*x^3 + 36*Wb^2*x^2 + 18*Wb^2*x) * hS

set_option maxHeartbeats 1000000 in
theorem t3ca_hasse_zero (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hp13 : p ≠ 13) (m : ℕ) (hm : p = 2 * m + 1)
    {K : Type*} [Field K] [IsAlgClosed K] [CharP K p]
    (hinert : (-13 : K) ^ m = -1) (s : K) (hs : s ^ 2 = 13)
    (hcart : ∀ (a0 c : K) (N D : Polynomial K), c ^ m = -1 → D ≠ 0 →
      Polynomial.derivative N * D - 2 * N * Polynomial.derivative D ≠ 0 →
      N ^ 3 + 4 * N ^ 2 * D ^ 2 + Polynomial.C a0 * N * D ^ 4 =
        Polynomial.C c * (Polynomial.X ^ 3 + 4 * Polynomial.X ^ 2 + Polynomial.C a0 * Polynomial.X) *
          (Polynomial.derivative N * D - 2 * N * Polynomial.derivative D) ^ 2 →
      ((Polynomial.X ^ 3 + 4 * Polynomial.X ^ 2 + Polynomial.C a0 * Polynomial.X) ^ m).coeff (p - 1) = 0) :
    ∑ i ∈ Finset.range (m + 1), (m.choose (2 * i) : K) * ((2 * i).choose i : K) * 4 ^ (m - 2 * i) *
      (2 - 5 * s / 9) ^ i = 0 := by
  have h3 : (3 : K) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : K) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff K p] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have h13 : (13 : K) ≠ 0 := by
    intro h
    have h' : ((13 : ℕ) : K) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff K p] at h'
    rcases (by norm_num : Nat.Prime 13).eq_one_or_self_of_dvd p h' with h1 | h1 <;> omega
  have h9 : (9 : K) ≠ 0 := by
    have e : (9 : K) = 3 * 3 := by norm_num
    rw [e]; exact mul_ne_zero h3 h3
  obtain ⟨Na, hNa⟩ : ∃ q : K[X], q = -(6908733 * X ^ 13) - 179627058 * X ^ 12 - 2714364432 * X ^ 11 - 25500389382 * X ^ 10 - 154096730775 * X ^ 9 - 626419426932 * X ^ 8 - 1769046115824 * X ^ 7 - 3522033556236 * X ^ 6 - 4931695770651 * X ^ 5 - 4753262635290 * X ^ 4 - 3000285808416 * X ^ 3 - 1115240571822 * X ^ 2 - 184790658481 * X ^ 1 := ⟨_, rfl⟩
  obtain ⟨Nb, hNb⟩ : ∃ q : K[X], q = 32240754 * X ^ 12 + 695479122 * X ^ 11 + 6991126038 * X ^ 10 + 42685734780 * X ^ 9 + 173722394196 * X ^ 8 + 490643206092 * X ^ 7 + 976836253068 * X ^ 6 + 1367806303656 * X ^ 5 + 1318317858234 * X ^ 4 + 832129563330 * X ^ 3 + 309312082014 * X ^ 2 + 51251707260 * X ^ 1 := ⟨_, rfl⟩
  obtain ⟨Da, hDa⟩ : ∃ q : K[X], q = 9477 * X ^ 6 + 34749 * X ^ 5 + 283257 * X ^ 4 + 638118 * X ^ 3 + 782145 * X ^ 2 + 450957 * X ^ 1 + 84305 * X ^ 0 := ⟨_, rfl⟩
  obtain ⟨Db, hDb⟩ : ∃ q : K[X], q = -(22113 * X ^ 5) - 71604 * X ^ 4 - 177606 * X ^ 3 - 216918 * X ^ 2 - 125073 * X ^ 1 - 23382 * X ^ 0 := ⟨_, rfl⟩
  obtain ⟨Na1, hNa1⟩ : ∃ q : K[X], q = -(89813529 * X ^ 12) - 2155524696 * X ^ 11 - 29858008752 * X ^ 10 - 255003893820 * X ^ 9 - 1386870576975 * X ^ 8 - 5011355415456 * X ^ 7 - 12383322810768 * X ^ 6 - 21132201337416 * X ^ 5 - 24658478853255 * X ^ 4 - 19013050541160 * X ^ 3 - 9000857425248 * X ^ 2 - 2230481143644 * X ^ 1 - 184790658481 * X ^ 0 := ⟨_, rfl⟩
  obtain ⟨Nb1, hNb1⟩ : ∃ q : K[X], q = 386889048 * X ^ 11 + 7650270342 * X ^ 10 + 69911260380 * X ^ 9 + 384171613020 * X ^ 8 + 1389779153568 * X ^ 7 + 3434502442644 * X ^ 6 + 5861017518408 * X ^ 5 + 6839031518280 * X ^ 4 + 5273271432936 * X ^ 3 + 2496388689990 * X ^ 2 + 618624164028 * X ^ 1 + 51251707260 * X ^ 0 := ⟨_, rfl⟩
  obtain ⟨Da1, hDa1⟩ : ∃ q : K[X], q = 56862 * X ^ 5 + 173745 * X ^ 4 + 1133028 * X ^ 3 + 1914354 * X ^ 2 + 1564290 * X ^ 1 + 450957 * X ^ 0 := ⟨_, rfl⟩
  obtain ⟨Db1, hDb1⟩ : ∃ q : K[X], q = -(110565 * X ^ 4) - 286416 * X ^ 3 - 532818 * X ^ 2 - 433836 * X ^ 1 - 125073 * X ^ 0 := ⟨_, rfl⟩
  obtain ⟨Wa, hWa⟩ : ∃ q : K[X], q = -(65474062641 * X ^ 18) - 720214689051 * X ^ 17 - 15080859094977 * X ^ 16 - 165343832856072 * X ^ 15 - 1050640458512580 * X ^ 14 - 4664761294752468 * X ^ 13 - 15729437435535252 * X ^ 12 - 42292692879895224 * X ^ 11 - 96164502278594958 * X ^ 10 - 198959377186383138 * X ^ 9 - 393832240765858206 * X ^ 8 - 731973437322501816 * X ^ 7 - 1191864021680562516 * X ^ 6 - 1586200362756213204 * X ^ 5 - 1634893655231489796 * X ^ 4 - 1241490657651286536 * X ^ 3 - 650456005462605225 * X ^ 2 - 209416122313536411 * X ^ 1 - 31157552912233865 * X ^ 0 := ⟨_, rfl⟩
  obtain ⟨Wb, hWb⟩ : ∃ q : K[X], q = 458318438487 * X ^ 17 + 6067263138066 * X ^ 16 + 48247109270568 * X ^ 15 + 288823065066432 * X ^ 14 + 1288515541864356 * X ^ 13 + 4360681785141864 * X ^ 12 + 11729970934612632 * X ^ 11 + 26671322714911056 * X ^ 10 + 55181409431575050 * X ^ 9 + 109229410580666220 * X ^ 8 + 203012904648070296 * X ^ 7 + 330563603349888480 * X ^ 6 + 439932826236700836 * X ^ 5 + 453437915682144744 * X ^ 4 + 344327555705478696 * X ^ 3 + 180404036932992912 * X ^ 2 + 58081582070022615 * X ^ 1 + 8641550357157042 * X ^ 0 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ q : K[X], q = Na + C s * Nb := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ q : K[X], q = Da + C s * Db := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ q : K[X], q = Wa + C s * Wb := ⟨_, rfl⟩
  have hS : (C s) ^ 2 = (13 : K[X]) := by
    rw [← map_pow, hs, map_ofNat]
  have hWa' := t3ca_relWa X Na Nb Da Db Na1 Nb1 Da1 Db1 Wa hNa hNb hDa hDb hNa1 hNb1 hDa1 hDb1 hWa
  have hWb' := t3ca_relWb X Na Nb Da Db Na1 Nb1 Da1 Db1 Wb hNa hNb hDa hDb hNa1 hNb1 hDa1 hDb1 hWb
  have hWeq : derivative N * D - 2 * N * derivative D = W := by
    rw [hN, hD, hW, derivative_add, derivative_add, derivative_C_mul, derivative_C_mul,
      t3ca_dNa Na Na1 hNa hNa1, t3ca_dNb Nb Nb1 hNb hNb1, t3ca_dDa Da Da1 hDa hDa1,
      t3ca_dDb Db Db1 hDb hDb1]
    exact t3ca_W (C s) Na Nb Da Db Na1 Nb1 Da1 Db1 Wa Wb hS hWa' hWb'
  have hE := t3ca_split (C s) Na Nb Da Db Wa Wb X N D W hS hN hD hW
    (t3ca_A X Na Nb Da Db Wa Wb hNa hNb hDa hDb hWa hWb)
    (t3ca_B X Na Nb Da Db Wa Wb hNa hNb hDa hDb hWa hWb)
  have hc : (-1 / 13 : K) ^ m = -1 := by
    have e : (-1 / 13 : K) = (-13)⁻¹ := by rw [inv_neg, neg_div, one_div]
    rw [e, inv_pow, hinert, inv_neg, inv_one]
  have hDne : D ≠ 0 := by
    intro h0
    have h6 := congrArg (fun q : K[X] => q.coeff 6) h0
    simp only [hD, coeff_add, coeff_C_mul, coeff_zero, t3ca_cDa Da hDa, t3ca_cDb Db hDb,
      mul_zero, add_zero] at h6
    have e : (9477 : K) = 3 ^ 6 * 13 := by norm_num
    rw [e] at h6
    exact mul_ne_zero (pow_ne_zero 6 h3) h13 h6
  have hWne : W ≠ 0 := by
    intro h0
    have h18 := congrArg (fun q : K[X] => q.coeff 18) h0
    simp only [hW, coeff_add, coeff_C_mul, coeff_zero, t3ca_cWa Wa hWa, t3ca_cWb Wb hWb,
      mul_zero, add_zero, neg_eq_zero] at h18
    have e : (65474062641 : K) = 3 ^ 18 * 13 ^ 2 := by norm_num
    rw [e] at h18
    exact mul_ne_zero (pow_ne_zero 18 h3) (pow_ne_zero 2 h13) h18
  have ha : (9 : K[X]) * C (2 - 5 * s / 9) = 18 - 5 * C s := by
    have hK : (9 : K) * (2 - 5 * s / 9) = 18 - 5 * s := by
      field_simp
      ring
    rw [show (9 : K[X]) = C (9 : K) from (map_ofNat C 9).symm, ← map_mul, hK, map_sub, map_mul,
      map_ofNat, map_ofNat]
  have hc13 : (13 : K[X]) * C (-1 / 13) = -1 := by
    have hK : (13 : K) * (-1 / 13) = -1 := by
      field_simp
    rw [show (13 : K[X]) = C (13 : K) from (map_ofNat C 13).symm, ← map_mul, hK, map_neg, map_one]
  have h117 : (117 : K[X]) ≠ 0 := by
    have e : (117 : K[X]) = C (3 * 3 * 13) := by
      rw [map_mul, map_mul, map_ofNat, map_ofNat]; norm_num
    rw [e, Ne, C_eq_zero]
    exact mul_ne_zero (mul_ne_zero h3 h3) h13
  have h0 := t3ca_scale N D W X (C (2 - 5 * s / 9)) (C (-1 / 13)) (C s) hE ha hc13
  have hcm : N ^ 3 + 4 * N ^ 2 * D ^ 2 + C (2 - 5 * s / 9) * N * D ^ 4 =
      C (-1 / 13) * (X ^ 3 + 4 * X ^ 2 + C (2 - 5 * s / 9) * X) * W ^ 2 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h h117
    · exact sub_eq_zero.mp h
  have key := hcart (2 - 5 * s / 9) (-1 / 13) N D hc hDne (by rw [hWeq]; exact hWne)
    (by rw [hWeq]; exact hcm)
  rw [show p - 1 = 2 * m by omega] at key
  exact (t3ca_trinomial (2 - 5 * s / 9) m).symm.trans key

end t3ca

section t3nm
open OMA.S_oeis_a179536 Finset

lemma t3nm_cb (p : ℕ) (hp : p.Prime) : (p : ℤ) ^ 2 ∣ ((2 * p).choose p : ℤ) - 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  have hv := Nat.add_choose_eq (n + 1) (n + 1) (n + 1)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ'] at hv
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, mul_one] at hv
  have key : (((n + 1 + (n + 1)).choose (n + 1) : ℕ) : ℤ) - 2 =
      ∑ i ∈ range n, (((n + 1).choose (i + 1) : ℕ) : ℤ) * (((n + 1).choose (n + 1 - (i + 1)) : ℕ) : ℤ) := by
    rw [hv]; push_cast; ring
  rw [show 2 * (n + 1) = n + 1 + (n + 1) by ring, key]
  apply Finset.dvd_sum
  intro i hi
  rw [Finset.mem_range] at hi
  rw [pow_two]
  apply mul_dvd_mul
  · exact_mod_cast hp.dvd_choose_self (by omega) (by omega)
  · exact_mod_cast hp.dvd_choose_self (by omega) (by omega)

theorem t3nm_col (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (r : ℕ) (hr : r ≤ 2 * m) :
    ((p : ℤ) ^ 2 ∣ (2 * r + 1) * ((2 * r).choose r : ℤ) * ∑ k ∈ Finset.range p, (k.choose r : ℤ) ^ 2 - p) ∧
    (m ≤ r → (p : ℤ) ^ 3 ∣ (2 * r + 1) * ((2 * r).choose r : ℤ) * ∑ k ∈ Finset.range p, (k.choose r : ℤ) ^ 2 - p) := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℤ, ∀ r, E r =
      (2 * r + 1) * ((2 * r).choose r : ℤ) * ∑ k ∈ Finset.range p, (k.choose r : ℤ) ^ 2 :=
    ⟨_, fun _ => rfl⟩
  rw [← hE]
  have hpZ : (p : ℤ) = 2 * m + 1 := by rw [hm]; push_cast; ring
  have hdiff : ∀ r : ℕ, ((r : ℤ) + 1) * (E (r + 1) - E r) =
      (2 * r + 1) * ((2 * r).choose r : ℤ) * (p.choose (r + 1) : ℤ) ^ 2 * (2 * p - 3 * r - 3) := by
    intro r
    have h1 : ((r : ℤ) + 1) * ((2 * (r + 1)).choose (r + 1) : ℤ) =
        2 * (2 * r + 1) * ((2 * r).choose r : ℤ) := by
      have := Nat.succ_mul_centralBinom_succ r
      rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at this
      exact_mod_cast this
    have h2 := colRel p r
    rw [hE, hE]
    push_cast
    linear_combination (2 * (r : ℤ) + 3) * (∑ k ∈ Finset.range p, (k.choose (r + 1) : ℤ) ^ 2) * h1 -
      (2 * (r : ℤ) + 1) * ((2 * r).choose r : ℤ) * h2
  have hpdvdC : ∀ r, m ≤ r → r < p → (p : ℤ) ∣ (2 * r + 1) * ((2 * r).choose r : ℤ) := by
    intro r hr1 hr2
    have hfac : (2 * r + 1).factorial = ((2 * r + 1) * (2 * r).choose r) * (r.factorial * r.factorial) := by
      rw [Nat.factorial_succ]
      have := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
      rw [show 2 * r - r = r by omega] at this
      rw [← this]; ring
    have h1 : p ∣ (2 * r + 1).factorial := (hp.dvd_factorial).mpr (by omega)
    rw [hfac] at h1
    rcases (Nat.Prime.dvd_mul hp).mp h1 with h | h
    · exact_mod_cast h
    · exfalso
      rcases (Nat.Prime.dvd_mul hp).mp h with h' | h' <;>
      · have := (hp.dvd_factorial).mp h'; omega
  have hcop : ∀ r, r + 1 < p → ∀ n : ℕ, IsCoprime ((p : ℤ) ^ n) ((r : ℤ) + 1) := by
    intro r hr n
    have h1 : Nat.Coprime p (r + 1) := Nat.coprime_of_lt_prime (by omega) hr hp
    have h2 : Nat.Coprime (p ^ n) (r + 1) := Nat.Coprime.pow_left n h1
    have h3 := Nat.isCoprime_iff_coprime.mpr h2
    exact_mod_cast h3
  have hstep : ∀ r, r + 1 ≤ 2 * m →
      ((p : ℤ) ^ 2 ∣ E (r + 1) - E r) ∧ (m ≤ r → (p : ℤ) ^ 3 ∣ E (r + 1) - E r) := by
    intro r hr
    have hK : (p : ℤ) ∣ (p.choose (r + 1) : ℤ) := by
      exact_mod_cast hp.dvd_choose_self (by omega) (by omega)
    have hK2 : (p : ℤ) ^ 2 ∣ (p.choose (r + 1) : ℤ) ^ 2 := pow_dvd_pow_of_dvd hK 2
    constructor
    · apply (hcop r (by omega) 2).dvd_of_dvd_mul_left
      rw [hdiff]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hK2 _) _
    · intro hmr
      apply (hcop r (by omega) 3).dvd_of_dvd_mul_left
      rw [hdiff]
      have h3 := mul_dvd_mul (hpdvdC r hmr (by omega)) hK2
      rw [show (p : ℤ) * (p : ℤ) ^ 2 = (p : ℤ) ^ 3 by ring] at h3
      exact Dvd.dvd.mul_right h3 _
  have hbase : (p : ℤ) ^ 3 ∣ E (2 * m) - p := by
    have hcol : ∑ k ∈ Finset.range p, (k.choose (2 * m) : ℤ) ^ 2 = 1 := by
      rw [hm, Finset.sum_range_succ, col_zero (2 * m) (2 * m) le_rfl, Nat.choose_self] <;> simp
    have hrel : ((2 * m + 1 : ℕ) : ℤ) * ((2 * (2 * m + 1)).choose (2 * m + 1) : ℤ) =
        2 * (2 * ((2 * m : ℕ) : ℤ) + 1) * ((2 * (2 * m)).choose (2 * m) : ℤ) := by
      have := Nat.succ_mul_centralBinom_succ (2 * m)
      rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at this
      exact_mod_cast this
    obtain ⟨t, ht⟩ := t3nm_cb p hp
    rw [hm] at ht
    push_cast at ht
    rw [hE, hcol, mul_one]
    have h2 : 2 * ((2 * ((2 * m : ℕ) : ℤ) + 1) * ((2 * (2 * m)).choose (2 * m) : ℤ) - p) =
        (p : ℤ) ^ 3 * t := by
      rw [hpZ]
      push_cast at hrel ⊢
      linear_combination -hrel + (2 * (m : ℤ) + 1) * ht
    have hc2 : IsCoprime ((p : ℤ) ^ 3) 2 := by
      have h1 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
      have h3 := Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow_left 3 h1)
      exact_mod_cast h3
    exact hc2.dvd_of_dvd_mul_left ⟨t, h2⟩
  have main : ∀ d, d ≤ 2 * m →
      ((p : ℤ) ^ 2 ∣ E (2 * m - d) - p) ∧ (m ≤ 2 * m - d → (p : ℤ) ^ 3 ∣ E (2 * m - d) - p) := by
    intro d
    induction d with
    | zero =>
      intro _
      have hb := hbase
      simp only [Nat.sub_zero]
      exact ⟨Dvd.dvd.trans (pow_dvd_pow _ (by norm_num)) hb, fun _ => hb⟩
    | succ d ih =>
      intro hd
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hs := hstep (2 * m - (d + 1)) (by omega)
      rw [show 2 * m - (d + 1) + 1 = 2 * m - d by omega] at hs
      have e : E (2 * m - (d + 1)) - p = (E (2 * m - d) - p) - (E (2 * m - d) - E (2 * m - (d + 1))) := by
        ring
      rw [e]
      refine ⟨dvd_sub ih1 hs.1, fun hmd => dvd_sub (ih2 (by omega)) (hs.2 hmd)⟩
  have := main (2 * m - r) (by omega)
  rw [show 2 * m - (2 * m - r) = r by omega] at this
  exact this
lemma t3nm_q (p : ℕ) [Fact p.Prime] :
    0 < (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ < 1 ∧ (p : ℝ)⁻¹ * p = 1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  exact ⟨inv_pos.mpr hp0, inv_lt_one_of_one_lt₀ hp, inv_mul_cancel₀ hp0.ne'⟩

lemma t3nm_unitN (p : ℕ) [Fact p.Prime] (n c : ℕ) (h1 : c * p < n) (h2 : n < c * p + p) :
    ‖(n : ℚ_[p])‖ = 1 := by
  rw [Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)]
  rintro ⟨k, rfl⟩
  have h3 : c < k := Nat.lt_of_mul_lt_mul_right (a := p) (by rw [mul_comm k p]; exact h1)
  have h4 : k < c + 1 :=
    Nat.lt_of_mul_lt_mul_right (a := p) (by rw [add_mul, one_mul, mul_comm k p]; exact h2)
  omega

lemma t3nm_n3p (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) : ‖((3 * p : ℕ) : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [Nat.cast_mul, norm_mul, Padic.norm_p, t3nm_unitN p 3 0 (by omega) (by omega), one_mul]

lemma t3nm_zdvd (p : ℕ) [Fact p.Prime] (z : ℤ) (n : ℕ) (h : (p : ℤ) ^ n ∣ z) :
    ‖(z : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n := by
  have h1 := (Padic.norm_int_le_pow_iff_dvd z n).mpr h
  rwa [zpow_neg, zpow_natCast, ← inv_pow] at h1

lemma t3nm_divq (p : ℕ) [Fact p.Prime] {x y B : ℝ} (h : x * (p : ℝ)⁻¹ = y)
    (hy : y ≤ B * (p : ℝ)⁻¹) : x ≤ B := by
  obtain ⟨hq0, -, -⟩ := t3nm_q p
  exact le_of_mul_le_mul_right (by rw [h]; exact hy) hq0

lemma t3nm_Ubd (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (U : ℕ → ℚ_[p])
    (hU0 : U 0 = 1)
    (hU : ∀ j : ℕ, U (j + 1) * (((j : ℚ_[p]) + 1) * (4 * j + 3) * (4 * j + 5)) =
      U j * (2 * (2 * j + 1) ^ 3)) :
    (∀ j, 2 * j < m → ‖U j‖ ≤ 1) ∧ (∀ j, j ≤ m → ‖U j‖ ≤ p) ∧
    (∀ j, m < j → j < p → ‖U j‖ ≤ (if 4 * j + 3 ≤ 3 * p then (p : ℝ)⁻¹ ^ 2 else (p : ℝ)⁻¹)) := by
  obtain ⟨hq0, hq1, hqp⟩ := t3nm_q p
  have hU' : ∀ j : ℕ, U (j + 1) * (((j + 1 : ℕ) : ℚ_[p]) * ((4 * j + 3 : ℕ) : ℚ_[p]) *
      ((4 * j + 5 : ℕ) : ℚ_[p])) = U j * (((2 : ℕ) : ℚ_[p]) * ((2 * j + 1 : ℕ) : ℚ_[p]) ^ 3) := by
    intro j
    push_cast
    linear_combination hU j
  have hn : ∀ j : ℕ, ‖U (j + 1)‖ * (‖((j + 1 : ℕ) : ℚ_[p])‖ * ‖((4 * j + 3 : ℕ) : ℚ_[p])‖ *
      ‖((4 * j + 5 : ℕ) : ℚ_[p])‖) = ‖U j‖ * (‖((2 : ℕ) : ℚ_[p])‖ * ‖((2 * j + 1 : ℕ) : ℚ_[p])‖ ^ 3) := by
    intro j
    have h := congrArg norm (hU' j)
    simp only [norm_mul, norm_pow] at h
    exact h
  have h2 : ‖((2 : ℕ) : ℚ_[p])‖ = 1 := t3nm_unitN p 2 0 (by omega) (by omega)
  have U1 : ∀ j, 2 * j < m → ‖U j‖ ≤ 1 := by
    intro j
    induction j with
    | zero => intro _; simp [hU0]
    | succ j ih =>
      intro hj
      have h := hn j
      rw [t3nm_unitN p (j + 1) 0 (by omega) (by omega), t3nm_unitN p (4 * j + 3) 0 (by omega) (by omega),
        t3nm_unitN p (4 * j + 5) 0 (by omega) (by omega), h2,
        t3nm_unitN p (2 * j + 1) 0 (by omega) (by omega)] at h
      simp only [one_mul, mul_one, one_pow] at h
      rw [h]
      exact ih (by omega)
  have U2 : ∀ j, j ≤ m → ‖U j‖ ≤ p := by
    intro j
    induction j with
    | zero => intro _; rw [hU0, norm_one]; exact_mod_cast (Fact.out : p.Prime).one_lt.le
    | succ j ih =>
      intro hj
      by_cases hA : 2 * (j + 1) < m
      · exact le_trans (U1 _ hA) (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
      have h := hn j
      by_cases hB : 2 * j < m
      · have hy := U1 j hB
        rw [t3nm_unitN p (j + 1) 0 (by omega) (by omega), h2,
          t3nm_unitN p (2 * j + 1) 0 (by omega) (by omega)] at h
        rcases (show m = 2 * j + 1 ∨ m = 2 * j + 2 by omega) with hmj | hmj
        · rw [show 4 * j + 3 = p by omega, Padic.norm_p,
            t3nm_unitN p (4 * j + 5) 1 (by omega) (by omega)] at h
          simp only [one_mul, mul_one, one_pow] at h
          apply t3nm_divq p h
          rw [mul_comm, hqp]; exact hy
        · rw [show 4 * j + 5 = p by omega, Padic.norm_p,
            t3nm_unitN p (4 * j + 3) 0 (by omega) (by omega)] at h
          simp only [one_mul, mul_one, one_pow] at h
          apply t3nm_divq p h
          rw [mul_comm, hqp]; exact hy
      · rw [t3nm_unitN p (j + 1) 0 (by omega) (by omega), t3nm_unitN p (4 * j + 3) 1 (by omega) (by omega),
          t3nm_unitN p (4 * j + 5) 1 (by omega) (by omega), h2,
          t3nm_unitN p (2 * j + 1) 0 (by omega) (by omega)] at h
        simp only [one_mul, mul_one, one_pow] at h
        rw [h]
        exact ih (by omega)
  refine ⟨U1, U2, ?_⟩
  have U3 : ∀ d, m + 1 + d < p →
      ‖U (m + 1 + d)‖ ≤ (if 4 * (m + 1 + d) + 3 ≤ 3 * p then (p : ℝ)⁻¹ ^ 2 else (p : ℝ)⁻¹) := by
    intro d
    induction d with
    | zero =>
      intro _
      have h := hn m
      rw [t3nm_unitN p (m + 1) 0 (by omega) (by omega), t3nm_unitN p (4 * m + 3) 2 (by omega) (by omega),
        t3nm_unitN p (4 * m + 5) 2 (by omega) (by omega), h2, show 2 * m + 1 = p by omega,
        Padic.norm_p] at h
      simp only [one_mul, mul_one, one_pow] at h
      rw [show m + 1 + 0 = m + 1 by omega, h, if_pos (show 4 * (m + 1) + 3 ≤ 3 * p by omega)]
      calc ‖U m‖ * (p : ℝ)⁻¹ ^ 3 ≤ p * (p : ℝ)⁻¹ ^ 3 := by
            gcongr
            exact U2 m le_rfl
        _ = (p : ℝ)⁻¹ ^ 2 := by
            rw [show (p : ℝ) * (p : ℝ)⁻¹ ^ 3 = ((p : ℝ)⁻¹ * p) * (p : ℝ)⁻¹ ^ 2 by ring, hqp, one_mul]
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have h := hn (m + 1 + d)
      rw [show m + 1 + (d + 1) = m + 1 + d + 1 by omega] at hd ⊢
      generalize hj : m + 1 + d = j at h ih' hd ⊢
      rw [t3nm_unitN p (j + 1) 0 (by omega) (by omega), h2,
        t3nm_unitN p (2 * j + 1) 1 (by omega) (by omega)] at h
      by_cases hA : 4 * (j + 1) + 3 ≤ 3 * p
      · rw [if_pos (show 4 * j + 3 ≤ 3 * p by omega)] at ih'
        rw [t3nm_unitN p (4 * j + 3) 2 (by omega) (by omega),
          t3nm_unitN p (4 * j + 5) 2 (by omega) (by omega)] at h
        simp only [one_mul, mul_one, one_pow] at h
        rw [h, if_pos hA]
        exact ih'
      · rw [if_neg hA]
        by_cases hB : 4 * j + 3 ≤ 3 * p
        · rw [if_pos hB] at ih'
          rcases (show 4 * j + 3 = 3 * p ∨ 4 * j + 5 = 3 * p by omega) with hC | hC
          · rw [hC, t3nm_n3p p hp7, t3nm_unitN p (4 * j + 5) 3 (by omega) (by omega)] at h
            simp only [one_mul, mul_one, one_pow] at h
            apply t3nm_divq p h
            rw [← pow_two]; exact ih'
          · rw [hC, t3nm_n3p p hp7, t3nm_unitN p (4 * j + 3) 2 (by omega) (by omega)] at h
            simp only [one_mul, mul_one, one_pow] at h
            apply t3nm_divq p h
            rw [← pow_two]; exact ih'
        · rw [if_neg hB] at ih'
          rw [t3nm_unitN p (4 * j + 3) 3 (by omega) (by omega),
            t3nm_unitN p (4 * j + 5) 3 (by omega) (by omega)] at h
          simp only [one_mul, mul_one, one_pow] at h
          rw [h]
          exact ih'
  intro j hj1 hj2
  have := U3 (j - (m + 1)) (by omega)
  rwa [show m + 1 + (j - (m + 1)) = j by omega] at this

theorem t3nm_U (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (U : ℕ → ℚ_[p])
    (hU0 : U 0 = 1)
    (hU : ∀ j : ℕ, U (j + 1) * (((j : ℚ_[p]) + 1) * (4 * j + 3) * (4 * j + 5)) = U j * (2 * (2 * j + 1) ^ 3)) :
    (∀ j, m < j → j < p → ‖(p : ℚ_[p]) * U j‖ ≤ (p : ℝ)⁻¹ ^ 2) ∧ (∀ j, 2 * j < m → ‖(p : ℚ_[p]) * U j‖ ≤ (p : ℝ)⁻¹) := by
  obtain ⟨hq0, hq1, hqp⟩ := t3nm_q p
  obtain ⟨U1, -, U3⟩ := t3nm_Ubd p hp7 m hm U hU0 hU
  constructor
  · intro j hj1 hj2
    have h := U3 j hj1 hj2
    have h' : ‖U j‖ ≤ (p : ℝ)⁻¹ := by
      split_ifs at h with hc
      · exact le_trans h (by rw [pow_two]; exact mul_le_of_le_one_left hq0.le hq1.le)
      · exact h
    rw [norm_mul, Padic.norm_p, pow_two]
    exact mul_le_mul_of_nonneg_left h' hq0.le
  · intro j hj
    rw [norm_mul, Padic.norm_p]
    calc (p : ℝ)⁻¹ * ‖U j‖ ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (U1 j hj) hq0.le
      _ = (p : ℝ)⁻¹ := mul_one _

theorem t3nm_F (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (c i0 : ℕ) (hc : c = 3 ∨ c = 5)
    (hi0 : p = 4 * i0 + c) (P : ℕ → ℚ_[p]) (h0 : P 0 = 1)
    (hP : ∀ k : ℕ, P (k + 1) * (((k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + (c : ℚ_[p]))) = P k * (2 * k + 1) ^ 2) :
    (∀ k ≤ i0, ‖(p : ℚ_[p]) * P k‖ ≤ (p : ℝ)⁻¹) ∧
    (∀ k, i0 < k → k ≤ m → ‖(p : ℚ_[p]) * P k‖ = 1) ∧
    (∀ k, m < k → k < p → ‖(p : ℚ_[p]) * P k‖ ≤ (p : ℝ)⁻¹ ^ 2) := by
  obtain ⟨hq0, hq1, hqp⟩ := t3nm_q p
  have hP' : ∀ k : ℕ, P (k + 1) * (((k + 1 : ℕ) : ℚ_[p]) * ((4 * k + c : ℕ) : ℚ_[p])) =
      P k * ((2 * k + 1 : ℕ) : ℚ_[p]) ^ 2 := by
    intro k
    push_cast
    linear_combination hP k
  have hn : ∀ k : ℕ, ‖P (k + 1)‖ * (‖((k + 1 : ℕ) : ℚ_[p])‖ * ‖((4 * k + c : ℕ) : ℚ_[p])‖) =
      ‖P k‖ * ‖((2 * k + 1 : ℕ) : ℚ_[p])‖ ^ 2 := by
    intro k
    have h := congrArg norm (hP' k)
    simp only [norm_mul, norm_pow] at h
    exact h
  have F1 : ∀ k ≤ i0, ‖P k‖ = 1 := by
    intro k
    induction k with
    | zero => intro _; rw [h0, norm_one]
    | succ k ih =>
      intro hk
      have h := hn k
      rw [t3nm_unitN p (k + 1) 0 (by omega) (by omega), t3nm_unitN p (4 * k + c) 0 (by omega) (by omega),
        t3nm_unitN p (2 * k + 1) 0 (by omega) (by omega), ih (by omega)] at h
      simpa using h
  have hi0m : i0 < m := by omega
  have F2 : ∀ d, i0 + 1 + d ≤ m → ‖P (i0 + 1 + d)‖ = p := by
    intro d
    induction d with
    | zero =>
      intro _
      have h := hn i0
      rw [t3nm_unitN p (i0 + 1) 0 (by omega) (by omega), show 4 * i0 + c = p by omega, Padic.norm_p,
        t3nm_unitN p (2 * i0 + 1) 0 (by omega) (by omega), F1 i0 le_rfl] at h
      simp only [one_mul, mul_one, one_pow] at h
      rw [show i0 + 1 + 0 = i0 + 1 by omega]
      calc ‖P (i0 + 1)‖ = ‖P (i0 + 1)‖ * ((p : ℝ)⁻¹ * p) := by rw [hqp, mul_one]
        _ = (‖P (i0 + 1)‖ * (p : ℝ)⁻¹) * p := by ring
        _ = p := by rw [h, one_mul]
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have h := hn (i0 + 1 + d)
      rw [show i0 + 1 + (d + 1) = i0 + 1 + d + 1 by omega] at hd ⊢
      generalize hk : i0 + 1 + d = k at h ih' hd ⊢
      rw [t3nm_unitN p (k + 1) 0 (by omega) (by omega), t3nm_unitN p (4 * k + c) 1 (by omega) (by omega),
        t3nm_unitN p (2 * k + 1) 0 (by omega) (by omega), ih'] at h
      simpa using h
  have F2' : ∀ k, i0 < k → k ≤ m → ‖P k‖ = p := by
    intro k hk1 hk2
    have := F2 (k - (i0 + 1)) (by omega)
    rwa [show i0 + 1 + (k - (i0 + 1)) = k by omega] at this
  have F3 : ∀ d, m + 1 + d < p → ‖P (m + 1 + d)‖ ≤ (p : ℝ)⁻¹ := by
    intro d
    induction d with
    | zero =>
      intro _
      have h := hn m
      rw [t3nm_unitN p (m + 1) 0 (by omega) (by omega), t3nm_unitN p (4 * m + c) 2 (by omega) (by omega),
        show 2 * m + 1 = p by omega, Padic.norm_p, F2' m hi0m le_rfl] at h
      simp only [one_mul, mul_one, one_pow] at h
      rw [show m + 1 + 0 = m + 1 by omega, h]
      exact le_of_eq (by
        rw [show (p : ℝ) * (p : ℝ)⁻¹ ^ 2 = ((p : ℝ)⁻¹ * p) * (p : ℝ)⁻¹ by ring, hqp, one_mul])
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have h := hn (m + 1 + d)
      rw [show m + 1 + (d + 1) = m + 1 + d + 1 by omega] at hd ⊢
      generalize hk : m + 1 + d = k at h ih' hd ⊢
      rw [t3nm_unitN p (k + 1) 0 (by omega) (by omega),
        t3nm_unitN p (2 * k + 1) 1 (by omega) (by omega)] at h
      rcases lt_or_gt_of_ne (show 4 * k + c ≠ 3 * p by omega) with h3 | h3
      · rw [t3nm_unitN p (4 * k + c) 2 (by omega) (by omega)] at h
        simp only [one_mul, mul_one, one_pow] at h
        rw [h]; exact ih'
      · rw [t3nm_unitN p (4 * k + c) 3 (by omega) (by omega)] at h
        simp only [one_mul, mul_one, one_pow] at h
        rw [h]; exact ih'
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [norm_mul, Padic.norm_p, F1 k hk, mul_one]
  · intro k hk1 hk2
    rw [norm_mul, Padic.norm_p, F2' k hk1 hk2, hqp]
  · intro k hk1 hk2
    have := F3 (k - (m + 1)) (by omega)
    rw [show m + 1 + (k - (m + 1)) = k by omega] at this
    rw [norm_mul, Padic.norm_p, pow_two]
    exact mul_le_mul_of_nonneg_left this hq0.le

theorem t3nm_I (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (c i0 : ℕ) (hc : c = 3 ∨ c = 5)
    (hi0 : 3 * p = 4 * i0 + c) (P : ℕ → ℚ_[p]) (h0 : P 0 = 1)
    (hP : ∀ k : ℕ, P (k + 1) * (((k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + (c : ℚ_[p]))) = P k * (2 * k + 1) ^ 2) :
    (∀ l ≤ m, ‖P l‖ ≤ 1) ∧ (∀ l, m < l → l < p → ‖P l‖ ≤ (p : ℝ)⁻¹) ∧
    (∀ l, m < l → l ≤ i0 → ‖P l‖ ≤ (p : ℝ)⁻¹ ^ 2) := by
  obtain ⟨hq0, hq1, hqp⟩ := t3nm_q p
  have hP' : ∀ k : ℕ, P (k + 1) * (((k + 1 : ℕ) : ℚ_[p]) * ((4 * k + c : ℕ) : ℚ_[p])) =
      P k * ((2 * k + 1 : ℕ) : ℚ_[p]) ^ 2 := by
    intro k
    push_cast
    linear_combination hP k
  have hn : ∀ k : ℕ, ‖P (k + 1)‖ * (‖((k + 1 : ℕ) : ℚ_[p])‖ * ‖((4 * k + c : ℕ) : ℚ_[p])‖) =
      ‖P k‖ * ‖((2 * k + 1 : ℕ) : ℚ_[p])‖ ^ 2 := by
    intro k
    have h := congrArg norm (hP' k)
    simp only [norm_mul, norm_pow] at h
    exact h
  have hodd : ∀ k : ℕ, ‖((2 * k + 1 : ℕ) : ℚ_[p])‖ ^ 2 ≤ 1 := by
    intro k
    have h1 : ‖((2 * k + 1 : ℕ) : ℚ_[p])‖ ≤ 1 := by
      have := Padic.norm_int_le_one (p := p) ((2 * k + 1 : ℕ) : ℤ)
      rwa [Int.cast_natCast] at this
    exact pow_le_one₀ (norm_nonneg _) h1
  have I1 : ∀ l ≤ m, ‖P l‖ ≤ 1 := by
    intro l
    induction l with
    | zero => intro _; simp [h0]
    | succ l ih =>
      intro hl
      have h := hn l
      rw [t3nm_unitN p (l + 1) 0 (by omega) (by omega)] at h
      rcases lt_or_gt_of_ne (show 4 * l + c ≠ p by omega) with h3 | h3
      · rw [t3nm_unitN p (4 * l + c) 0 (by omega) (by omega)] at h
        simp only [one_mul, mul_one] at h
        rw [h]
        exact mul_le_one₀ (ih (by omega)) (by positivity) (hodd l)
      · rw [t3nm_unitN p (4 * l + c) 1 (by omega) (by omega)] at h
        simp only [one_mul, mul_one] at h
        rw [h]
        exact mul_le_one₀ (ih (by omega)) (by positivity) (hodd l)
  have I2 : ∀ d, m + 1 + d < p →
      ‖P (m + 1 + d)‖ ≤ (if m + 1 + d ≤ i0 then (p : ℝ)⁻¹ ^ 2 else (p : ℝ)⁻¹) := by
    intro d
    induction d with
    | zero =>
      intro _
      have h := hn m
      rw [t3nm_unitN p (m + 1) 0 (by omega) (by omega), t3nm_unitN p (4 * m + c) 2 (by omega) (by omega),
        show 2 * m + 1 = p by omega, Padic.norm_p] at h
      simp only [one_mul, mul_one] at h
      rw [show m + 1 + 0 = m + 1 by omega, h]
      have h4 : ‖P m‖ * (p : ℝ)⁻¹ ^ 2 ≤ (p : ℝ)⁻¹ ^ 2 :=
        mul_le_of_le_one_left (by positivity) (I1 m le_rfl)
      split_ifs
      · exact h4
      · exact le_trans h4 (by rw [pow_two]; exact mul_le_of_le_one_left hq0.le hq1.le)
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have h := hn (m + 1 + d)
      rw [show m + 1 + (d + 1) = m + 1 + d + 1 by omega] at hd ⊢
      generalize hk : m + 1 + d = k at h ih' hd ⊢
      rw [t3nm_unitN p (k + 1) 0 (by omega) (by omega),
        t3nm_unitN p (2 * k + 1) 1 (by omega) (by omega)] at h
      by_cases hA : k + 1 ≤ i0
      · rw [if_pos (show k ≤ i0 by omega)] at ih'
        rw [t3nm_unitN p (4 * k + c) 2 (by omega) (by omega)] at h
        simp only [one_mul, mul_one, one_pow] at h
        rw [h, if_pos hA]; exact ih'
      · rw [if_neg hA]
        by_cases hB : k = i0
        · rw [if_pos (show k ≤ i0 by omega)] at ih'
          rw [show 4 * k + c = 3 * p by omega, t3nm_n3p p hp7] at h
          simp only [one_mul, mul_one, one_pow] at h
          apply t3nm_divq p h
          rw [← pow_two]; exact ih'
        · rw [if_neg (show ¬ k ≤ i0 by omega)] at ih'
          rw [t3nm_unitN p (4 * k + c) 3 (by omega) (by omega)] at h
          simp only [one_mul, mul_one, one_pow] at h
          rw [h]; exact ih'
  refine ⟨I1, ?_, ?_⟩
  · intro l hl1 hl2
    have h := I2 (l - (m + 1)) (by omega)
    rw [show m + 1 + (l - (m + 1)) = l by omega] at h
    split_ifs at h with hc
    · exact le_trans h (by rw [pow_two]; exact mul_le_of_le_one_left hq0.le hq1.le)
    · exact h
  · intro l hl1 hl2
    have h := I2 (l - (m + 1)) (by omega)
    rw [show m + 1 + (l - (m + 1)) = l by omega, if_pos hl2] at h
    exact h

lemma t3nm_FI (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : p = 2 * m + 1) (i0 i1 : ℕ)
    (hsum : i0 + i1 + 1 = 2 * m) (X Y : ℕ → ℚ_[p])
    (hF1 : ∀ k ≤ i0, ‖(p : ℚ_[p]) * X k‖ ≤ (p : ℝ)⁻¹)
    (hF2 : ∀ k, i0 < k → k ≤ m → ‖(p : ℚ_[p]) * X k‖ = 1)
    (hF3 : ∀ k, m < k → k < p → ‖(p : ℚ_[p]) * X k‖ ≤ (p : ℝ)⁻¹ ^ 2)
    (hI1 : ∀ l ≤ m, ‖Y l‖ ≤ 1) (hI2 : ∀ l, m < l → l < p → ‖Y l‖ ≤ (p : ℝ)⁻¹)
    (hI3 : ∀ l, m < l → l ≤ i1 → ‖Y l‖ ≤ (p : ℝ)⁻¹ ^ 2) :
    ∀ k l : ℕ, k + l ≤ 2 * m → (m < k ∨ m < l) → ‖(p : ℚ_[p]) * X k * Y l‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  obtain ⟨hq0, hq1, hqp⟩ := t3nm_q p
  intro k l hkl hor
  rw [norm_mul]
  rcases hor with hk | hl
  · calc ‖(p : ℚ_[p]) * X k‖ * ‖Y l‖ ≤ (p : ℝ)⁻¹ ^ 2 * 1 :=
          mul_le_mul (hF3 k hk (by omega)) (hI1 l (by omega)) (norm_nonneg _) (by positivity)
      _ = (p : ℝ)⁻¹ ^ 2 := mul_one _
  · by_cases hk : k ≤ i0
    · calc ‖(p : ℚ_[p]) * X k‖ * ‖Y l‖ ≤ (p : ℝ)⁻¹ * (p : ℝ)⁻¹ :=
            mul_le_mul (hF1 k hk) (hI2 l hl (by omega)) (norm_nonneg _) hq0.le
        _ = (p : ℝ)⁻¹ ^ 2 := (pow_two _).symm
    · rw [hF2 k (by omega) (by omega), one_mul]
      exact hI3 l hl (by omega)

theorem t3nm_AB (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (A B : ℕ → ℚ_[p])
    (hA0 : A 0 = 1) (hA : ∀ k : ℕ, A (k + 1) * (((k : ℚ_[p]) + 1) * (4 * k + 5)) = A k * (2 * k + 1) ^ 2)
    (hB0 : B 0 = 1) (hB : ∀ k : ℕ, B (k + 1) * (((k : ℚ_[p]) + 1) * (4 * k + 3)) = B k * (2 * k + 1) ^ 2) :
    ∀ k l : ℕ, k + l ≤ 2 * m → (m < k ∨ m < l) → ‖(p : ℚ_[p]) * A k * B l‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  have hA' : ∀ k : ℕ, A (k + 1) * (((k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + ((5 : ℕ) : ℚ_[p]))) =
      A k * (2 * k + 1) ^ 2 := by
    intro k
    push_cast
    linear_combination hA k
  have hB' : ∀ k : ℕ, B (k + 1) * (((k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + ((3 : ℕ) : ℚ_[p]))) =
      B k * (2 * k + 1) ^ 2 := by
    intro k
    push_cast
    linear_combination hB k
  rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
  · obtain ⟨F1, F2, F3⟩ := t3nm_F p hp7 m hm 5 (t - 1) (Or.inr rfl) (by omega) A hA0 hA'
    obtain ⟨I1, I2, I3⟩ := t3nm_I p hp7 m hm 3 (3 * t) (Or.inl rfl) (by omega) B hB0 hB'
    exact t3nm_FI p m hm (t - 1) (3 * t) (by omega) A B F1 F2 F3 I1 I2 I3
  · obtain ⟨F1, F2, F3⟩ := t3nm_F p hp7 m hm 3 t (Or.inl rfl) (by omega) B hB0 hB'
    obtain ⟨I1, I2, I3⟩ := t3nm_I p hp7 m hm 5 (3 * t + 1) (Or.inr rfl) (by omega) A hA0 hA'
    intro k l hkl hor
    have := t3nm_FI p m hm t (3 * t + 1) (by omega) B A F1 F2 F3 I1 I2 I3 l k (by omega) hor.symm
    rwa [mul_assoc, mul_comm (B l), ← mul_assoc] at this
theorem t3nm_step1 (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (U : ℕ → ℚ_[p])
    (hU0 : U 0 = 1)
    (hU : ∀ j : ℕ, U (j + 1) * (((j : ℚ_[p]) + 1) * (4 * j + 3) * (4 * j + 5)) = U j * (2 * (2 * j + 1) ^ 3)) :
    ‖((S p : ℤ) : ℚ_[p]) - ∑ j ∈ Finset.range (m + 1), (p : ℚ_[p]) * U j * (-324) ^ j‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  have hpp : p.Prime := Fact.out
  obtain ⟨hq0, hq1, hqp⟩ := t3nm_q p
  obtain ⟨U1, U2, -⟩ := t3nm_Ubd p hp7 m hm U hU0 hU
  obtain ⟨col, hcol⟩ : ∃ col : ℕ → ℤ, ∀ r, col r = ∑ k ∈ Finset.range p, (k.choose r : ℤ) ^ 2 :=
    ⟨_, fun _ => rfl⟩
  have hS : S p = ∑ j ∈ Finset.range (m + 1),
      (-324 : ℤ) ^ j * (Nat.centralBinom j : ℤ) ^ 2 * col (2 * j) := by
    have h1 : S p = ∑ j ∈ Finset.range p,
        (-324 : ℤ) ^ j * (Nat.centralBinom j : ℤ) ^ 2 * col (2 * j) := by
      unfold S
      rw [Finset.sum_congr rfl (fun k hk => a_eq p k (Finset.mem_range.mp hk)), Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [hcol, Finset.mul_sum]
    rw [h1, ← Finset.sum_range_add_sum_Ico _ (show m + 1 ≤ p by omega)]
    have hz : ∑ j ∈ Finset.Ico (m + 1) p,
        (-324 : ℤ) ^ j * (Nat.centralBinom j : ℤ) ^ 2 * col (2 * j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Ico] at hj
      rw [hcol, col_zero p (2 * j) (by omega), mul_zero]
    rw [hz, add_zero]
  have hD : ∀ j : ℕ, U j * (((2 * (2 * j) + 1) * Nat.centralBinom (2 * j) : ℕ) : ℚ_[p]) =
      ((Nat.centralBinom j : ℕ) : ℚ_[p]) ^ 2 := by
    intro j
    induction j with
    | zero => simp [hU0]
    | succ j ih =>
      have hc1 : ((j : ℚ_[p]) + 1) * (Nat.centralBinom (j + 1) : ℚ_[p]) =
          2 * (2 * j + 1) * (Nat.centralBinom j : ℚ_[p]) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ j
      have e1 : (2 * (j : ℚ_[p]) + 1) * (Nat.centralBinom (2 * j + 1) : ℚ_[p]) =
          2 * (2 * (2 * (j : ℚ_[p])) + 1) * (Nat.centralBinom (2 * j) : ℚ_[p]) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ (2 * j)
      have e2 : (2 * ((j : ℚ_[p]) + 1)) * (Nat.centralBinom (2 * (j + 1)) : ℚ_[p]) =
          2 * (2 * (2 * (j : ℚ_[p]) + 1) + 1) * (Nat.centralBinom (2 * j + 1) : ℚ_[p]) := by
        have := Nat.succ_mul_centralBinom_succ (2 * j + 1)
        rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring] at this
        exact_mod_cast this
      push_cast at ih ⊢
      have hK : ((j : ℚ_[p]) + 1) ^ 2 * (2 * j + 1) * (4 * j + 3) * (4 * j + 5) ≠ 0 := by
        have h : ((((j + 1) ^ 2 * (2 * j + 1) * (4 * j + 3) * (4 * j + 5) : ℕ)) : ℚ_[p]) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by positivity)
        push_cast at h
        exact h
      refine mul_right_cancel₀ hK ?_
      have hd1 : ((j : ℚ_[p]) + 1) * (2 * j + 1) * ((2 * (2 * ((j : ℚ_[p]) + 1)) + 1) *
          (Nat.centralBinom (2 * (j + 1)) : ℚ_[p])) =
          2 * (4 * j + 3) * (4 * j + 5) * ((2 * (2 * (j : ℚ_[p])) + 1) *
          (Nat.centralBinom (2 * j) : ℚ_[p])) := by
        linear_combination ((2 * (j : ℚ_[p]) + 1) * (4 * j + 5) / 2) * e2 +
          ((4 * (j : ℚ_[p]) + 5) * (4 * j + 3)) * e1
      linear_combination ((j : ℚ_[p]) + 1) * (2 * j + 1) * ((2 * (2 * ((j : ℚ_[p]) + 1)) + 1) *
          (Nat.centralBinom (2 * (j + 1)) : ℚ_[p])) * hU j +
        U j * 2 * (2 * (j : ℚ_[p]) + 1) ^ 3 * hd1 +
        4 * (2 * (j : ℚ_[p]) + 1) ^ 3 * (4 * j + 3) * (4 * j + 5) * ih -
        (2 * (j : ℚ_[p]) + 1) * (4 * j + 3) * (4 * j + 5) *
          (((j : ℚ_[p]) + 1) * (Nat.centralBinom (j + 1) : ℚ_[p]) +
            2 * (2 * j + 1) * (Nat.centralBinom j : ℚ_[p])) * hc1
  have hterm : ∀ j ∈ Finset.range (m + 1),
      ‖(-324 : ℚ_[p]) ^ j * U j * (((2 * ((2 * j : ℕ) : ℤ) + 1) * (Nat.centralBinom (2 * j) : ℤ) *
        col (2 * j) - p : ℤ) : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
    intro j hj
    rw [Finset.mem_range] at hj
    obtain ⟨h2, h3⟩ := t3nm_col p hpp (by omega) m hm (2 * j) (by omega)
    rw [← hcol (2 * j), ← Nat.centralBinom_eq_two_mul_choose] at h2 h3
    have hw : ‖(-324 : ℚ_[p]) ^ j‖ ≤ 1 := by
      rw [norm_pow]
      apply pow_le_one₀ (norm_nonneg _)
      have := Padic.norm_int_le_one (p := p) (-324)
      push_cast at this
      exact this
    rw [norm_mul, norm_mul]
    by_cases hjm : 2 * j < m
    · calc ‖(-324 : ℚ_[p]) ^ j‖ * ‖U j‖ * ‖(((2 * ((2 * j : ℕ) : ℤ) + 1) * (Nat.centralBinom (2 * j) : ℤ) *
            col (2 * j) - p : ℤ) : ℚ_[p])‖ ≤ 1 * 1 * (p : ℝ)⁻¹ ^ 2 := by
            gcongr
            · exact U1 j hjm
            · exact t3nm_zdvd p _ 2 h2
        _ = (p : ℝ)⁻¹ ^ 2 := by ring
    · calc ‖(-324 : ℚ_[p]) ^ j‖ * ‖U j‖ * ‖(((2 * ((2 * j : ℕ) : ℤ) + 1) * (Nat.centralBinom (2 * j) : ℤ) *
            col (2 * j) - p : ℤ) : ℚ_[p])‖ ≤ 1 * p * (p : ℝ)⁻¹ ^ 3 := by
            gcongr
            · exact U2 j (by omega)
            · exact t3nm_zdvd p _ 3 (h3 (by omega))
        _ = (p : ℝ)⁻¹ ^ 2 := by
            rw [show (1 : ℝ) * p * (p : ℝ)⁻¹ ^ 3 = ((p : ℝ)⁻¹ * p) * (p : ℝ)⁻¹ ^ 2 by ring, hqp, one_mul]
  have heq : ((S p : ℤ) : ℚ_[p]) - ∑ j ∈ Finset.range (m + 1), (p : ℚ_[p]) * U j * (-324) ^ j =
      ∑ j ∈ Finset.range (m + 1), (-324 : ℚ_[p]) ^ j * U j *
        (((2 * ((2 * j : ℕ) : ℤ) + 1) * (Nat.centralBinom (2 * j) : ℤ) * col (2 * j) - p : ℤ) : ℚ_[p]) := by
    rw [hS]
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have h := hD j
    push_cast at h
    linear_combination (-(-324 : ℚ_[p]) ^ j * (col (2 * j) : ℚ_[p])) * h
  rw [heq]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) hterm

end t3nm

section t3ch
open OMA.S_oeis_a179536 Finset
open Polynomial

lemma t3ch_coeff_one_sub_X_pow {R : Type*} [CommRing R] (j i : ℕ) :
    (((1 : R[X]) - X) ^ j).coeff i = (-1) ^ i * (j.choose i : R) := by
  have h1 : (1 : R[X]) - X = C (-1) * (X + C (-1)) := by
    simp only [map_neg, map_one]; ring
  rw [h1, mul_pow, ← C_pow, coeff_C_mul, coeff_X_add_C_pow]
  rcases le_or_gt i j with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, pow_add]
    have hd : ((-1 : R) ^ d) * ((-1) ^ d) = 1 := by rw [← mul_pow]; norm_num
    linear_combination ((-1 : R) ^ i * ((i + d).choose i : R)) * hd
  · rw [Nat.choose_eq_zero_of_lt h]; simp

lemma t3ch_coeffQ {R : Type*} [CommRing R] (j n : ℕ) :
    (((X : R[X]) * (1 - X)) ^ j).coeff n =
      if j ≤ n then (-1) ^ (n - j) * (j.choose (n - j) : R) else 0 := by
  rw [mul_pow, coeff_X_pow_mul', t3ch_coeff_one_sub_X_pow]

lemma t3ch_coeff_trunc {R : Type*} [CommRing R] (f : ℕ → R) (m n : ℕ) :
    (∑ k ∈ range (m + 1), monomial k (f k)).coeff n = if n ≤ m then f n else 0 := by
  simp [finsetSum_coeff, coeff_monomial]

lemma t3ch_sum_le {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p]) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h

lemma t3ch_pow_entry {p : ℕ} [Fact p.Prime] (M : Matrix (Fin 2) (Fin 2) ℚ_[p])
    (hM : M = !![0, 81; 1, 1]) (n : ℕ) (i j : Fin 2) : ‖(M ^ n) i j‖ ≤ 1 := by
  have hN : M = (!![0, 81; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ_[p]) := by
    rw [hM]; ext a b; fin_cases a <;> fin_cases b <;> simp
  rw [hN, ← Matrix.map_pow]
  simp only [Matrix.map_apply, eq_intCast]
  exact Padic.norm_int_le_one _

lemma t3ch_aeval_entry {p : ℕ} [Fact p.Prime] (M : Matrix (Fin 2) (Fin 2) ℚ_[p])
    (hM : ∀ n i j, ‖(M ^ n) i j‖ ≤ 1) (D : ℚ_[p][X]) {C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ n, ‖D.coeff n‖ ≤ C) (i j : Fin 2) : ‖(aeval M D) i j‖ ≤ C := by
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  refine t3ch_sum_le _ _ hC fun n _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
  calc ‖D.coeff n‖ * ‖(M ^ n) i j‖ ≤ C * 1 := mul_le_mul (hD n) (hM n i j) (norm_nonneg _) hC
    _ = C := mul_one C

lemma t3ch_smul_one_entry {p : ℕ} [Fact p.Prime] (c : ℚ_[p]) {C : ℝ} (hC : 0 ≤ C)
    (hc : ‖c‖ ≤ C) (i j : Fin 2) :
    ‖(c • (1 : Matrix (Fin 2) (Fin 2) ℚ_[p])) i j‖ ≤ C := by
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp [hc, hC]

lemma t3ch_int_term {p : ℕ} [Fact p.Prime] (j n : ℕ) :
    ‖(4 : ℚ_[p]) ^ j * ((-1) ^ (n - j) * (j.choose (n - j) : ℚ_[p]))‖ ≤ 1 := by
  have h : (4 : ℚ_[p]) ^ j * ((-1) ^ (n - j) * (j.choose (n - j) : ℚ_[p])) =
      (((4 : ℤ) ^ j * ((-1) ^ (n - j) * (j.choose (n - j) : ℤ)) : ℤ) : ℚ_[p]) := by
    push_cast; ring
  rw [h]
  exact Padic.norm_int_le_one _

lemma t3ch_coeffD (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : p = 2 * m + 1)
    (U A B : ℕ → ℚ_[p])
    (hUbig : ∀ j, m < j → j < p → ‖(p : ℚ_[p]) * U j‖ ≤ (p : ℝ)⁻¹ ^ 2)
    (hAB : ∀ k l : ℕ, k + l ≤ 2 * m → (m < k ∨ m < l) →
      ‖(p : ℚ_[p]) * A k * B l‖ ≤ (p : ℝ)⁻¹ ^ 2)
    (hbailey : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1),
      U j * 4 ^ j * ((j.choose (n - j) : ℕ) : ℚ_[p]) * (-1) ^ (n - j) =
      ∑ k ∈ Finset.range (n + 1), A k * B (n - k)) (n : ℕ) :
    ‖((∑ j ∈ range p, C ((p : ℚ_[p]) * U j * 4 ^ j) * ((X : ℚ_[p][X]) * (1 - X)) ^ j) -
      (∑ k ∈ range (m + 1), monomial k ((p : ℚ_[p]) * A k)) *
      (∑ l ∈ range (m + 1), monomial l (B l))).coeff n‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  have hC : (0 : ℝ) ≤ (p : ℝ)⁻¹ ^ 2 := by positivity
  have hA : ∀ k, (∑ k ∈ range (m + 1), monomial k ((p : ℚ_[p]) * A k)).coeff k =
      if k ≤ m then (p : ℚ_[p]) * A k else 0 := fun k => t3ch_coeff_trunc _ m k
  have hB : ∀ l, (∑ l ∈ range (m + 1), monomial l (B l)).coeff l =
      if l ≤ m then B l else 0 := fun l => t3ch_coeff_trunc _ m l
  rw [coeff_sub, coeff_mul]
  simp only [hA, hB]
  simp only [finsetSum_coeff, coeff_C_mul, t3ch_coeffQ]
  rcases lt_or_ge n p with hn | hn
  · -- n < p: Bailey's identity
    have h1 : ∑ j ∈ range p, (p : ℚ_[p]) * U j * 4 ^ j *
        (if j ≤ n then (-1) ^ (n - j) * (j.choose (n - j) : ℚ_[p]) else 0)
        = ∑ x ∈ antidiagonal n, (p : ℚ_[p]) * A x.1 * B x.2 := by
      have hf : (range p).filter (fun j => j ≤ n) = range (n + 1) := by
        ext j; simp only [mem_filter, mem_range]; omega
      simp only [mul_ite, mul_zero]
      rw [← sum_filter, hf, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have h2 := congrArg (fun t => (p : ℚ_[p]) * t) (hbailey n)
      simp only [mul_sum] at h2
      rw [Nat.succ_eq_add_one]
      refine Eq.trans ?_ (h2.trans ?_)
      · refine sum_congr rfl fun j _ => ?_
        ring
      · refine sum_congr rfl fun j _ => ?_
        ring
    rw [h1, ← sum_sub_distrib]
    refine t3ch_sum_le _ _ hC fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : x.1 ≤ m
    · by_cases h2 : x.2 ≤ m
      · simp [h1, h2]
      · simp only [h1, h2, if_true, if_false, mul_zero, sub_zero]
        exact hAB x.1 x.2 (by omega) (by omega)
    · simp only [h1, if_false, zero_mul, sub_zero]
      exact hAB x.1 x.2 (by omega) (by omega)
  · -- p ≤ n: only large j contribute
    have h0 : ∑ x ∈ antidiagonal n, (if x.1 ≤ m then (p : ℚ_[p]) * A x.1 else 0) *
        (if x.2 ≤ m then B x.2 else 0) = 0 := by
      refine sum_eq_zero fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases h1 : x.1 ≤ m
      · have h2 : ¬ x.2 ≤ m := by omega
        simp [h2]
      · simp [h1]
    rw [h0, sub_zero]
    refine t3ch_sum_le _ _ hC fun j hj => ?_
    rw [mem_range] at hj
    by_cases hjn : j ≤ n
    · rw [if_pos hjn]
      by_cases hjm : m < j
      · have he : (p : ℚ_[p]) * U j * 4 ^ j * ((-1) ^ (n - j) * (j.choose (n - j) : ℚ_[p])) =
            ((p : ℚ_[p]) * U j) * ((4 : ℚ_[p]) ^ j * ((-1) ^ (n - j) * (j.choose (n - j) : ℚ_[p]))) := by
          ring
        rw [he, norm_mul]
        calc ‖(p : ℚ_[p]) * U j‖ * ‖(4 : ℚ_[p]) ^ j * ((-1) ^ (n - j) * (j.choose (n - j) : ℚ_[p]))‖
            ≤ (p : ℝ)⁻¹ ^ 2 * 1 :=
              mul_le_mul (hUbig j hjm hj) (t3ch_int_term j n) (norm_nonneg _) hC
          _ = (p : ℝ)⁻¹ ^ 2 := mul_one _
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
    · rw [if_neg hjn]
      simp

theorem t3ch_chain (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1)
    (U A B : ℕ → ℚ_[p])
    (hstep1 : ‖((S p : ℤ) : ℚ_[p]) - ∑ j ∈ Finset.range (m + 1), (p : ℚ_[p]) * U j * (-324) ^ j‖ ≤ (p : ℝ)⁻¹ ^ 2)
    (hUbig : ∀ j, m < j → j < p → ‖(p : ℚ_[p]) * U j‖ ≤ (p : ℝ)⁻¹ ^ 2)
    (hAB : ∀ k l : ℕ, k + l ≤ 2 * m → (m < k ∨ m < l) → ‖(p : ℚ_[p]) * A k * B l‖ ≤ (p : ℝ)⁻¹ ^ 2)
    (hbailey : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), U j * 4 ^ j * ((j.choose (n - j) : ℕ) : ℚ_[p]) * (-1) ^ (n - j) =
      ∑ k ∈ Finset.range (n + 1), A k * B (n - k))
    (M : Matrix (Fin 2) (Fin 2) ℚ_[p]) (hM : M = !![0, 81; 1, 1]) :
    ∀ i j : Fin 2, ‖(((S p : ℤ) : ℚ_[p]) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) -
      (∑ k ∈ Finset.range (m + 1), ((p : ℚ_[p]) * A k) • M ^ k) *
      (∑ l ∈ Finset.range (m + 1), B l • M ^ l)) i j‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  intro i j
  have hC : (0 : ℝ) ≤ (p : ℝ)⁻¹ ^ 2 := by positivity
  have hMQ : M * (1 - M) = algebraMap ℚ_[p] (Matrix (Fin 2) (Fin 2) ℚ_[p]) (-81) := by
    rw [hM, Algebra.algebraMap_eq_smul_one]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hAPA : aeval M (∑ k ∈ range (m + 1), monomial k ((p : ℚ_[p]) * A k)) =
      ∑ k ∈ range (m + 1), ((p : ℚ_[p]) * A k) • M ^ k := by
    rw [map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hAPB : aeval M (∑ l ∈ range (m + 1), monomial l (B l)) =
      ∑ l ∈ range (m + 1), B l • M ^ l := by
    rw [map_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hAP : aeval M (∑ j ∈ range p, C ((p : ℚ_[p]) * U j * 4 ^ j) * ((X : ℚ_[p][X]) * (1 - X)) ^ j)
      = (∑ j ∈ range p, (p : ℚ_[p]) * U j * (-324) ^ j) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
    rw [map_sum, sum_smul]
    refine sum_congr rfl fun j _ => ?_
    have hQ : aeval M ((X : ℚ_[p][X]) * (1 - X)) = M * (1 - M) := by simp
    rw [map_mul, aeval_C, map_pow, hQ, hMQ, ← map_pow, ← map_mul, Algebra.algebraMap_eq_smul_one]
    congr 1
    rw [show (-324 : ℚ_[p]) = 4 * (-81) by norm_num, mul_pow]
    ring
  have hdecomp : ((S p : ℤ) : ℚ_[p]) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) -
      (∑ k ∈ Finset.range (m + 1), ((p : ℚ_[p]) * A k) • M ^ k) *
      (∑ l ∈ Finset.range (m + 1), B l • M ^ l) =
      (((S p : ℤ) : ℚ_[p]) - ∑ j ∈ range p, (p : ℚ_[p]) * U j * (-324) ^ j) •
        (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) +
      aeval M ((∑ j ∈ range p, C ((p : ℚ_[p]) * U j * 4 ^ j) * ((X : ℚ_[p][X]) * (1 - X)) ^ j) -
        (∑ k ∈ range (m + 1), monomial k ((p : ℚ_[p]) * A k)) *
        (∑ l ∈ range (m + 1), monomial l (B l))) := by
    rw [map_sub, map_mul, hAP, hAPA, hAPB, sub_smul]
    abel
  rw [hdecomp, Matrix.add_apply]
  refine le_trans (Padic.nonarchimedean _ _) (max_le ?_ ?_)
  · refine t3ch_smul_one_entry _ hC ?_ i j
    rw [← sum_range_add_sum_Ico _ (show m + 1 ≤ p by omega), ← sub_sub, sub_eq_add_neg]
    refine le_trans (Padic.nonarchimedean _ _) (max_le hstep1 ?_)
    rw [norm_neg]
    refine t3ch_sum_le _ _ hC fun j hj => ?_
    rw [mem_Ico] at hj
    rw [norm_mul]
    have h324 : ((-324 : ℚ_[p])) ^ j = (((-324 : ℤ) ^ j : ℤ) : ℚ_[p]) := by push_cast; ring
    calc ‖(p : ℚ_[p]) * U j‖ * ‖(-324 : ℚ_[p]) ^ j‖ ≤ (p : ℝ)⁻¹ ^ 2 * 1 := by
          refine mul_le_mul (hUbig j (by omega) hj.2) ?_ (norm_nonneg _) hC
          rw [h324]; exact Padic.norm_int_le_one _
      _ = (p : ℝ)⁻¹ ^ 2 := mul_one _
  · exact t3ch_aeval_entry M (t3ch_pow_entry M hM) _ hC
      (t3ch_coeffD p m hm U A B hUbig hAB hbailey) i j

end t3ch

section t3s6
open OMA.S_oeis_a179536 Finset

/-- A natural number strictly between `0` and `p` is nonzero in characteristic `p`. -/
lemma t3s6_ne {R : Type*} [AddGroupWithOne R] (p : ℕ) [CharP R p] (n : ℕ) (h0 : 0 < n) (hn : n < p) :
    (n : R) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff R p]
  intro h
  have := Nat.le_of_dvd h0 h
  omega

/-- Closed form `U j (4j+1) C(4j,2j) = C(2j,j)^2` of the hypergeometric coefficients. -/
lemma t3s6_closed (p : ℕ) [Fact p.Prime] (U : ℕ → ℚ_[p]) (hU0 : U 0 = 1)
    (hU : ∀ j : ℕ, U (j + 1) * (((j : ℚ_[p]) + 1) * (4 * j + 3) * (4 * j + 5)) =
      U j * (2 * (2 * j + 1) ^ 3))
    (j : ℕ) : U j * (4 * j + 1) * (Nat.centralBinom (2 * j) : ℚ_[p]) =
      (Nat.centralBinom j : ℚ_[p]) ^ 2 := by
  induction j with
  | zero => simp [hU0]
  | succ j ih =>
    have R1 := hU j
    have R3 : ((j : ℚ_[p]) + 1) * (Nat.centralBinom (j + 1) : ℚ_[p]) =
        2 * (2 * j + 1) * (Nat.centralBinom j : ℚ_[p]) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ j
    have R4 : (2 * (j : ℚ_[p]) + 1) * (Nat.centralBinom (2 * j + 1) : ℚ_[p]) =
        2 * (2 * (2 * j) + 1) * (Nat.centralBinom (2 * j) : ℚ_[p]) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ (2 * j)
    have R5 : (2 * (j : ℚ_[p]) + 1 + 1) * (Nat.centralBinom (2 * j + 1 + 1) : ℚ_[p]) =
        2 * (2 * (2 * j + 1) + 1) * (Nat.centralBinom (2 * j + 1) : ℚ_[p]) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ (2 * j + 1)
    have hM : (2 * (j : ℚ_[p]) + 1) * (2 * j + 2) * (j + 1) * (4 * j + 3) ≠ 0 := by
      have h : (((2 * j + 1) * (2 * j + 2) * (j + 1) * (4 * j + 3) : ℕ) : ℚ_[p]) ≠ 0 := by
        exact_mod_cast (by positivity : (2 * j + 1) * (2 * j + 2) * (j + 1) * (4 * j + 3) ≠ 0)
      push_cast at h
      exact h
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
    push_cast
    apply mul_left_cancel₀ hM
    linear_combination
      U (j + 1) * (4 * (j : ℚ_[p]) + 5) * (2 * j + 1) * (j + 1) * (4 * j + 3) * R5 +
      2 * U (j + 1) * (4 * (j : ℚ_[p]) + 5) * (j + 1) * (4 * j + 3) ^ 2 * R4 +
      4 * (4 * (j : ℚ_[p]) + 3) * (4 * j + 1) * (Nat.centralBinom (2 * j) : ℚ_[p]) * R1 +
      8 * (4 * (j : ℚ_[p]) + 3) * (2 * j + 1) ^ 3 * ih -
      2 * (2 * (j : ℚ_[p]) + 1) * (4 * j + 3) * ((j + 1) * (Nat.centralBinom (j + 1) : ℚ_[p]) +
        2 * (2 * j + 1) * (Nat.centralBinom j : ℚ_[p])) * R3

/-- Ratio of consecutive `s_k = C(2k,k)^2 C(4k,2k)`. -/
lemma t3s6_srec (k : ℕ) :
    (((2 * (k + 1)).choose (k + 1) : ℕ) : ℤ) ^ 2 * (((4 * (k + 1)).choose (2 * (k + 1)) : ℕ) : ℤ) *
        ((k : ℤ) + 1) ^ 3 =
      8 * (2 * k + 1) * (4 * k + 1) * (4 * k + 3) *
        ((((2 * k).choose k : ℕ) : ℤ) ^ 2 * (((4 * k).choose (2 * k) : ℕ) : ℤ)) := by
  have e1 : (2 * (k + 1)).choose (k + 1) = Nat.centralBinom (k + 1) :=
    (Nat.centralBinom_eq_two_mul_choose _).symm
  have e2 : (4 * (k + 1)).choose (2 * (k + 1)) = Nat.centralBinom (2 * k + 1 + 1) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    congr 1
    ring
  have e3 : (2 * k).choose k = Nat.centralBinom k := (Nat.centralBinom_eq_two_mul_choose _).symm
  have e4 : (4 * k).choose (2 * k) = Nat.centralBinom (2 * k) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    congr 1
    ring
  rw [e1, e2, e3, e4]
  have R3 : ((k : ℤ) + 1) * (Nat.centralBinom (k + 1) : ℤ) =
      2 * (2 * k + 1) * (Nat.centralBinom k : ℤ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have R4 : (2 * (k : ℤ) + 1) * (Nat.centralBinom (2 * k + 1) : ℤ) =
      2 * (2 * (2 * k) + 1) * (Nat.centralBinom (2 * k) : ℤ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ (2 * k)
  have R5 : (2 * (k : ℤ) + 1 + 1) * (Nat.centralBinom (2 * k + 1 + 1) : ℤ) =
      2 * (2 * (2 * k + 1) + 1) * (Nat.centralBinom (2 * k + 1) : ℤ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ (2 * k + 1)
  have hne : (2 * (2 * (k : ℤ) + 1)) ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  linear_combination 4 * (2 * (k : ℤ) + 1) ^ 3 * (Nat.centralBinom k : ℤ) ^ 2 * R5 +
    8 * (2 * (k : ℤ) + 1) ^ 2 * (4 * k + 3) * (Nat.centralBinom k : ℤ) ^ 2 * R4 +
    ((k + 1) * (Nat.centralBinom (k + 1) : ℤ) + 2 * (2 * k + 1) * (Nat.centralBinom k : ℤ)) *
      2 * (k + 1) * (2 * k + 1) * (Nat.centralBinom (2 * k + 1 + 1) : ℤ) * R3

/-- `C(4m+1, 2m+1) = C(2p-1, p) = 1` modulo `p = 2m+1` (Lucas). -/
lemma t3s6_lucas (p m : ℕ) [Fact p.Prime] (hm : p = 2 * m + 1) :
    (((4 * m + 1).choose (2 * m + 1) : ℕ) : ZMod p) = 1 := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 4 * m + 1) (k := 2 * m + 1) (p := p)
  have h1 : (4 * m + 1) % p = 2 * m := by
    rw [hm, show 4 * m + 1 = 2 * m + 1 * (2 * m + 1) by ring, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : (2 * m + 1) % p = 0 := by rw [hm]; exact Nat.mod_self _
  have h3 : (4 * m + 1) / p = 1 := by
    rw [hm, show 4 * m + 1 = 2 * m + 1 * (2 * m + 1) by ring, Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt (by omega)]
  have h4 : (2 * m + 1) / p = 1 := by rw [hm]; exact Nat.div_self (by omega)
  rw [h1, h2, h3, h4, Nat.choose_zero_right, Nat.choose_self] at h
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr h]
  simp

/-- Residues of `p`-adic integers of norm `< 1` vanish. -/
lemma t3s6_phi0 (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) (hx : ‖(x : ℚ_[p])‖ < 1) :
    PadicInt.toZMod x = 0 := by
  have hx' : ‖x‖ < 1 := hx
  obtain ⟨c, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd x).mp hx'
  rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]

theorem t3s6_modp (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hp13 : p ≠ 13) (m : ℕ) (hm : p = 2 * m + 1)
    (U : ℕ → ℚ_[p]) (hU0 : U 0 = 1)
    (hU : ∀ j : ℕ, U (j + 1) * (((j : ℚ_[p]) + 1) * (4 * j + 3) * (4 * j + 5)) = U j * (2 * (2 * j + 1) ^ 3))
    (hstep1 : ‖((S p : ℤ) : ℚ_[p]) - ∑ j ∈ Finset.range (m + 1), (p : ℚ_[p]) * U j * (-324) ^ j‖ ≤ (p : ℝ)⁻¹ ^ 2) :
    ((S p : ℤ) : ZMod p) = (16 * (-324)) ^ m * ∑ k ∈ Finset.range (m / 2 + 1),
      (((2 * k).choose k : ℕ) : ZMod p) ^ 2 * (((4 * k).choose (2 * k) : ℕ) : ZMod p) * ((256 * (-324) : ZMod p)⁻¹) ^ k := by
  have hpp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hpinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hpinv0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
  -- norms of naturals
  have hn1 : ∀ n : ℕ, 0 < n → n < p → ‖(n : ℚ_[p])‖ = 1 := by
    intro n h0 hn
    rw [Padic.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hpp).mpr (fun h => by have := Nat.le_of_dvd h0 h; omega)
  have hnle : ∀ n : ℕ, ‖(n : ℚ_[p])‖ ≤ 1 := by
    intro n
    have := Padic.norm_int_le_one (p := p) (n : ℤ)
    simpa using this
  have hrec : ∀ j : ℕ, ‖U (j + 1)‖ * ‖(((j + 1) * (4 * j + 3) * (4 * j + 5) : ℕ) : ℚ_[p])‖ =
      ‖U j‖ * ‖((2 * (2 * j + 1) ^ 3 : ℕ) : ℚ_[p])‖ := by
    intro j
    rw [← norm_mul, ← norm_mul]
    congr 1
    push_cast
    exact hU j
  have hY : ∀ j : ℕ, j < m → ‖((2 * (2 * j + 1) ^ 3 : ℕ) : ℚ_[p])‖ = 1 := by
    intro j hj
    rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, hn1 2 (by norm_num) (by omega),
      hn1 (2 * j + 1) (by omega) (by omega)]
    norm_num
  have hmono : ∀ j : ℕ, j < m → ‖U j‖ ≤ ‖U (j + 1)‖ := by
    intro j hj
    have h := hrec j
    rw [hY j hj, mul_one] at h
    rw [← h]
    exact mul_le_of_le_one_right (norm_nonneg _) (hnle _)
  have hsmall : ∀ j : ℕ, 2 * j < m → ‖U j‖ ≤ 1 := by
    intro j
    induction j with
    | zero => intro _; simp [hU0]
    | succ j ih =>
      intro hj
      have h := hrec j
      rw [hY j (by omega), mul_one] at h
      have hX : ‖(((j + 1) * (4 * j + 3) * (4 * j + 5) : ℕ) : ℚ_[p])‖ = 1 := by
        rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul, hn1 (j + 1) (by omega) (by omega),
          hn1 (4 * j + 3) (by omega) (by omega), hn1 (4 * j + 5) (by omega) (by omega)]
        norm_num
      rw [hX, mul_one] at h
      rw [h]
      exact ih (by omega)
  -- the top coefficient
  have hD : (((4 * m + 1).choose (2 * m + 1) : ℕ) : ZMod p) = 1 := t3s6_lucas p m hm
  have hpcast : (p : ℚ_[p]) = 2 * (m : ℚ_[p]) + 1 := by
    have h : ((2 * m + 1 : ℕ) : ℚ_[p]) = 2 * (m : ℚ_[p]) + 1 := by push_cast; ring
    rw [← h, ← hm]
  have htop : U m * ((p : ℚ_[p]) * ((4 * m + 1).choose (2 * m + 1) : ℕ)) =
      (Nat.centralBinom m : ℚ_[p]) ^ 2 := by
    have h := t3s6_closed p U hU0 hU m
    have hn : (4 * m + 1) * Nat.centralBinom (2 * m) =
        (4 * m + 1).choose (2 * m + 1) * (2 * m + 1) := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (2 * m) = 4 * m by ring]
      exact Nat.add_one_mul_choose_eq (4 * m) (2 * m)
    have hn' : (4 * (m : ℚ_[p]) + 1) * (Nat.centralBinom (2 * m) : ℚ_[p]) =
        ((4 * m + 1).choose (2 * m + 1) : ℕ) * (2 * (m : ℚ_[p]) + 1) := by
      exact_mod_cast hn
    rw [hpcast]
    linear_combination h - U m * hn'
  have hDnorm : ‖(((4 * m + 1).choose (2 * m + 1) : ℕ) : ℚ_[p])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd hpp]
    intro hd
    rw [← CharP.cast_eq_zero_iff (ZMod p) p, hD] at hd
    exact one_ne_zero hd
  have htopnorm : ‖(p : ℚ_[p]) * U m‖ ≤ 1 := by
    have h := congrArg norm htop
    rw [norm_mul, norm_mul, hDnorm, mul_one, norm_pow] at h
    rw [norm_mul, mul_comm, h]
    exact pow_le_one₀ (norm_nonneg _) (hnle _)
  have hdown : ∀ d j : ℕ, j + d = m → ‖U j‖ ≤ ‖U m‖ := by
    intro d
    induction d with
    | zero => intro j hj; rw [show j = m by omega]
    | succ d ih => intro j hj; exact (hmono j (by omega)).trans (ih (j + 1) (by omega))
  have hint : ∀ j : ℕ, j ≤ m → ‖(p : ℚ_[p]) * U j‖ ≤ 1 := by
    intro j hj
    refine le_trans ?_ htopnorm
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hdown (m - j) j (by omega)) (norm_nonneg _)
  -- the p-adic integers y_j = p U_j
  have hZex : ∀ j : ℕ, ∃ z : ℤ_[p], j ≤ m → (z : ℚ_[p]) = (p : ℚ_[p]) * U j := by
    intro j
    by_cases hj : j ≤ m
    · exact ⟨⟨_, hint j hj⟩, fun _ => rfl⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose Z hZ using hZex
  have hZrec : ∀ j : ℕ, j < m → Z j * ((2 * (2 * j + 1) ^ 3 : ℕ) : ℤ_[p]) =
      Z (j + 1) * (((j + 1) * (4 * j + 3) * (4 * j + 5) : ℕ) : ℤ_[p]) := by
    intro j hj
    apply PadicInt.ext
    simp only [PadicInt.coe_mul, PadicInt.coe_natCast, hZ j (by omega), hZ (j + 1) (by omega)]
    push_cast
    linear_combination (-(p : ℚ_[p])) * hU j
  have hr0 : ∀ j : ℕ, 2 * j < m → PadicInt.toZMod (Z j) = 0 := by
    intro j hj
    apply t3s6_phi0
    rw [hZ j (by omega), norm_mul, Padic.norm_p]
    calc (p : ℝ)⁻¹ * ‖U j‖ ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (hsmall j hj) hpinv0
      _ < 1 := by rwa [mul_one]
  have hZtop : Z m * (((4 * m + 1).choose (2 * m + 1) : ℕ) : ℤ_[p]) =
      ((Nat.centralBinom m : ℕ) : ℤ_[p]) ^ 2 := by
    apply PadicInt.ext
    simp only [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_pow, hZ m le_rfl]
    linear_combination htop
  have hcbm : (Nat.centralBinom m : ZMod p) = (-4) ^ m := by
    rw [cb_mod p m hm m le_rfl, Nat.choose_self, Nat.cast_one, mul_one]
  have hrm : PadicInt.toZMod (Z m) = 16 ^ m := by
    have h := congrArg PadicInt.toZMod hZtop
    rw [map_mul, map_pow, map_natCast, map_natCast, hD, mul_one, hcbm] at h
    rw [h, ← pow_mul, mul_comm m 2, pow_mul]
    norm_num
  have E2 : 2 * (m : ZMod p) + 1 = 0 := by
    have h : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [← hm]; exact ZMod.natCast_self p
    exact_mod_cast h
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast t3s6_ne (R := ZMod p) p 2 (by norm_num) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast t3s6_ne (R := ZMod p) p 3 (by norm_num) (by omega)
  have hrk : ∀ k : ℕ, k ≤ m / 2 → PadicInt.toZMod (Z (m - k)) * 256 ^ k =
      16 ^ m * ((((2 * k).choose k : ℕ) : ZMod p) ^ 2 * (((4 * k).choose (2 * k) : ℕ) : ZMod p)) := by
    intro k
    induction k with
    | zero => intro _; simp [hrm]
    | succ k ih =>
      intro hk
      have E3 := ih (by omega)
      have hrel := congrArg PadicInt.toZMod (hZrec (m - (k + 1)) (by omega))
      rw [show m - (k + 1) + 1 = m - k by omega] at hrel
      simp only [map_mul, map_natCast] at hrel
      push_cast [Nat.cast_sub (show k + 1 ≤ m by omega), Nat.cast_sub (show k ≤ m by omega)] at hrel
      have E1 : PadicInt.toZMod (Z (m - (k + 1))) * (2 * (2 * ((m : ZMod p) - k - 1) + 1) ^ 3) =
          PadicInt.toZMod (Z (m - k)) * (((m : ZMod p) - k) * (4 * ((m : ZMod p) - k - 1) + 3) *
            (4 * ((m : ZMod p) - k - 1) + 5)) := by
        linear_combination hrel
      have E4 := congrArg (Int.cast : ℤ → ZMod p) (t3s6_srec k)
      push_cast at E4
      have hk1 : ((k : ZMod p) + 1) ≠ 0 := by
        exact_mod_cast t3s6_ne (R := ZMod p) p (k + 1) (by omega) (by omega)
      have hne : (32 * ((k : ZMod p) + 1) ^ 3) ≠ 0 := by
        rw [show (32 : ZMod p) = 2 ^ 5 by norm_num]
        exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hk1)
      apply mul_left_cancel₀ hne
      set r0 := PadicInt.toZMod (Z (m - k))
      set r1 := PadicInt.toZMod (Z (m - (k + 1)))
      set X := (m : ZMod p)
      set K := (k : ZMod p)
      linear_combination (-2 * 256 * (256 : ZMod p) ^ k) * E1 +
        256 * (2 * K + 1) * (4 * K + 1) * (4 * K + 3) * E3 - 32 * (16 : ZMod p) ^ m * E4 +
        256 * (256 : ZMod p) ^ k * (-48*K^2*r0 + 48*K^2*r1 + 48*K*X*r0 - 48*K*X*r1 - 24*K*r0 +
          72*K*r1 - 16*X^2*r0 + 16*X^2*r1 + 8*X*r0 - 32*X*r1 - 3*r0 + 28*r1) * E2
  -- reduce S modulo p
  have hS : ((S p : ℤ) : ZMod p) = ∑ j ∈ range (m + 1), PadicInt.toZMod (Z j) * (-324) ^ j := by
    have hdiff : PadicInt.toZMod (((S p : ℤ) : ℤ_[p]) -
        ∑ j ∈ range (m + 1), Z j * ((-324 : ℤ) : ℤ_[p]) ^ j) = 0 := by
      apply t3s6_phi0
      have hc : (((((S p : ℤ) : ℤ_[p]) - ∑ j ∈ range (m + 1), Z j * ((-324 : ℤ) : ℤ_[p]) ^ j : ℤ_[p])) :
          ℚ_[p]) = ((S p : ℤ) : ℚ_[p]) - ∑ j ∈ range (m + 1), (p : ℚ_[p]) * U j * (-324) ^ j := by
        rw [PadicInt.coe_sub, PadicInt.coe_intCast, PadicInt.coe_sum]
        congr 1
        refine sum_congr rfl (fun j hj => ?_)
        rw [PadicInt.coe_mul, PadicInt.coe_pow, hZ j (by simp only [mem_range] at hj; omega),
          PadicInt.coe_intCast]
        push_cast
        ring
      rw [hc]
      refine lt_of_le_of_lt hstep1 ?_
      nlinarith
    rw [map_sub, sub_eq_zero, map_intCast] at hdiff
    rw [hdiff, map_sum]
    refine sum_congr rfl (fun j _ => ?_)
    rw [map_mul, map_pow, map_intCast]
    push_cast
    ring
  -- reindex
  have hw0 : (-324 : ZMod p) ≠ 0 := by
    rw [show (-324 : ZMod p) = -(2 ^ 2 * 3 ^ 4) by norm_num, neg_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  have h256 : (256 : ZMod p) ≠ 0 := by
    rw [show (256 : ZMod p) = 2 ^ 8 by norm_num]
    exact pow_ne_zero _ h2
  rw [hS, mul_sum, ← sum_range_reflect (fun j => PadicInt.toZMod (Z j) * (-324 : ZMod p) ^ j) (m + 1)]
  simp only [show ∀ j, m + 1 - 1 - j = m - j from fun j => by omega]
  have hsub : range (m / 2 + 1) ⊆ range (m + 1) := by
    intro x; simp only [mem_range]; omega
  have key : ∀ (k : ℕ) (w A r T : ZMod p), k ≤ m → w ≠ 0 → A ≠ 0 → r * A ^ k = 16 ^ m * T →
      r * w ^ (m - k) = (16 * w) ^ m * (T * ((A * w)⁻¹) ^ k) := by
    intro k w A r T hk hw hA hr
    have hpw : w ^ (m - k) * w ^ k = w ^ m := by rw [← pow_add, Nat.sub_add_cancel hk]
    have hinv : ((A * w)⁻¹) ^ k * (A * w) ^ k = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (mul_ne_zero hA hw), one_pow]
    apply mul_right_cancel₀ (pow_ne_zero k (mul_ne_zero hA hw))
    linear_combination (w ^ (m - k) * w ^ k) * hr + (16 ^ m * T) * hpw - (16 ^ m * w ^ m * T) * hinv
  rw [← sum_subset hsub ?_]
  · refine sum_congr rfl (fun k hk => ?_)
    have hk' : k ≤ m / 2 := by simp only [mem_range] at hk; omega
    exact key k (-324) 256 _ _ (by omega) hw0 h256 (hrk k hk')
  · intro k hk hk'
    simp only [mem_range] at hk hk'
    rw [hr0 (m - k) (by omega), zero_mul]

/-- Truncated Clausen identity, for coefficient sequences vanishing on `(N, 2N]`. -/
lemma t3s6_clausen {K : Type*} [CommRing K] (N : ℕ) (sK gK : ℕ → K)
    (hs0 : ∀ k, N < k → k ≤ 2 * N → sK k = 0) (hg0 : ∀ k, N < k → k ≤ 2 * N → gK k = 0)
    (hsun : ∀ n, ∑ k ∈ range (n + 1), sK k * (k.choose (n - k) : K) * (-64) ^ (n - k) =
      ∑ k ∈ range (n + 1), gK k * gK (n - k))
    (x : K) :
    ∑ k ∈ range (N + 1), sK k * (x * (1 - 64 * x)) ^ k = (∑ k ∈ range (N + 1), gK k * x ^ k) ^ 2 := by
  have hpow : ∀ k : ℕ, (x * (1 - 64 * x)) ^ k =
      ∑ l ∈ range (k + 1), (k.choose l : K) * (-64) ^ l * x ^ (k + l) := by
    intro k
    rw [mul_pow, show (1 - 64 * x) = (-64 * x) + 1 by ring, add_pow, mul_sum]
    refine sum_congr rfl (fun l _ => ?_)
    rw [one_pow, mul_one, pow_add, mul_pow]
    ring
  have hsub : range (N + 1) ⊆ range (2 * N + 1) := by intro y; simp only [mem_range]; omega
  have hA : ∑ k ∈ range (2 * N + 1), ∑ l ∈ range (2 * N + 1 - k),
      sK k * ((k.choose l : K) * (-64) ^ l * x ^ (k + l)) =
      ∑ k ∈ range (N + 1), sK k * (x * (1 - 64 * x)) ^ k := by
    rw [← sum_subset hsub ?_]
    · refine sum_congr rfl (fun k hk => ?_)
      have hk' : k ≤ N := by simp only [mem_range] at hk; omega
      rw [hpow, mul_sum]
      symm
      apply sum_subset
      · intro y; simp only [mem_range]; omega
      · intro l hl hl'
        simp only [mem_range] at hl hl'
        rw [Nat.choose_eq_zero_of_lt (by omega : k < l)]
        simp
    · intro k hk hk'
      simp only [mem_range] at hk hk'
      rw [hs0 k (by omega) (by omega)]
      simp
  have hB : ∑ k ∈ range (2 * N + 1), ∑ l ∈ range (2 * N + 1 - k), gK k * gK l * x ^ (k + l) =
      ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1), gK k * gK l * x ^ (k + l) := by
    rw [← sum_subset hsub ?_]
    · refine sum_congr rfl (fun k hk => ?_)
      have hk' : k ≤ N := by simp only [mem_range] at hk; omega
      symm
      apply sum_subset
      · intro y; simp only [mem_range]; omega
      · intro l hl hl'
        simp only [mem_range] at hl hl'
        rw [hg0 l (by omega) (by omega)]
        ring
    · intro k hk hk'
      simp only [mem_range] at hk hk'
      rw [hg0 k (by omega) (by omega)]
      simp
  have hF : ∀ n, ∑ k ∈ range (n + 1), sK k * ((k.choose (n - k) : K) * (-64) ^ (n - k) *
      x ^ (k + (n - k))) = x ^ n * ∑ k ∈ range (n + 1), gK k * gK (n - k) := by
    intro n
    rw [← hsun n, mul_sum]
    refine sum_congr rfl (fun k hk => ?_)
    have : k + (n - k) = n := by simp only [mem_range] at hk; omega
    rw [this]
    ring
  have hG : ∀ n, ∑ k ∈ range (n + 1), gK k * gK (n - k) * x ^ (k + (n - k)) =
      x ^ n * ∑ k ∈ range (n + 1), gK k * gK (n - k) := by
    intro n
    rw [mul_sum]
    refine sum_congr rfl (fun k hk => ?_)
    have : k + (n - k) = n := by simp only [mem_range] at hk; omega
    rw [this]
    ring
  calc ∑ k ∈ range (N + 1), sK k * (x * (1 - 64 * x)) ^ k
      = ∑ k ∈ range (2 * N + 1), ∑ l ∈ range (2 * N + 1 - k),
          sK k * ((k.choose l : K) * (-64) ^ l * x ^ (k + l)) := hA.symm
    _ = ∑ n ∈ range (2 * N + 1), ∑ k ∈ range (n + 1),
          sK k * ((k.choose (n - k) : K) * (-64) ^ (n - k) * x ^ (k + (n - k))) :=
        (sum_range_diag_flip (2 * N + 1)
          (fun k l => sK k * ((k.choose l : K) * (-64) ^ l * x ^ (k + l)))).symm
    _ = ∑ n ∈ range (2 * N + 1), ∑ k ∈ range (n + 1), gK k * gK (n - k) * x ^ (k + (n - k)) := by
        refine sum_congr rfl (fun n _ => ?_)
        rw [hF, hG]
    _ = ∑ k ∈ range (2 * N + 1), ∑ l ∈ range (2 * N + 1 - k), gK k * gK l * x ^ (k + l) :=
        sum_range_diag_flip (2 * N + 1) (fun k l => gK k * gK l * x ^ (k + l))
    _ = ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1), gK k * gK l * x ^ (k + l) := hB
    _ = (∑ k ∈ range (N + 1), gK k * x ^ k) ^ 2 := by
        rw [sq, sum_mul_sum]
        refine sum_congr rfl (fun k _ => sum_congr rfl (fun l _ => ?_))
        rw [pow_add]
        ring

theorem t3s6_hasse (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hp13 : p ≠ 13) (m : ℕ) (hm : p = 2 * m + 1)
    {K : Type*} [Field K] [Algebra (ZMod p) K] (s : K) (hs : s ^ 2 = 13)
    (hsun : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), ((2 * k).choose k : ℤ) ^ 2 * ((4 * k).choose (2 * k) : ℤ) *
        (k.choose (n - k) : ℤ) * (-64) ^ (n - k) =
      ∑ k ∈ Finset.range (n + 1), ((2 * k).choose k : ℤ) * ((4 * k).choose (2 * k) : ℤ) *
        ((2 * (n - k)).choose (n - k) : ℤ) * ((4 * (n - k)).choose (2 * (n - k)) : ℤ)) :
    algebraMap (ZMod p) K ((16 * (-324)) ^ m * ∑ k ∈ Finset.range (m / 2 + 1),
      (((2 * k).choose k : ℕ) : ZMod p) ^ 2 * (((4 * k).choose (2 * k) : ℕ) : ZMod p) * ((256 * (-324) : ZMod p)⁻¹) ^ k) =
    (-324 : K) ^ m * (∑ i ∈ Finset.range (m + 1), (m.choose (2 * i) : K) * ((2 * i).choose i : K) *
      4 ^ (m - 2 * i) * (2 - 5 * s / 9) ^ i) ^ 2 := by
  have hpp : p.Prime := Fact.out
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have h2 : (2 : K) ≠ 0 := by exact_mod_cast t3s6_ne (R := K) p 2 (by norm_num) (by omega)
  have h3 : (3 : K) ≠ 0 := by exact_mod_cast t3s6_ne (R := K) p 3 (by norm_num) (by omega)
  have h9 : (9 : K) ≠ 0 := by rw [show (9 : K) = 3 ^ 2 by norm_num]; exact pow_ne_zero _ h3
  have h16 : (16 : K) ≠ 0 := by rw [show (16 : K) = 2 ^ 4 by norm_num]; exact pow_ne_zero _ h2
  have h256 : (256 : K) ≠ 0 := by rw [show (256 : K) = 2 ^ 8 by norm_num]; exact pow_ne_zero _ h2
  obtain ⟨sK, hsK⟩ : ∃ f : ℕ → K, ∀ k, f k = ((2 * k).choose k : K) ^ 2 * ((4 * k).choose (2 * k) : K) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨gK, hgK⟩ : ∃ f : ℕ → K, ∀ k, f k = ((2 * k).choose k : K) * ((4 * k).choose (2 * k) : K) :=
    ⟨_, fun _ => rfl⟩
  have hvan : ∀ k, m / 2 < k → k ≤ 2 * (m / 2) → ((4 * k).choose (2 * k) : K) = 0 := by
    intro k hk1 hk2
    have hd : p ∣ (4 * k).choose (2 * k) := by
      have := hpp.dvd_choose_add (a := 2 * k) (b := 2 * k) (by omega) (by omega) (by omega)
      rwa [show 2 * k + 2 * k = 4 * k by ring] at this
    exact (CharP.cast_eq_zero_iff K p _).mpr hd
  have hsunK : ∀ n, ∑ k ∈ range (n + 1), sK k * (k.choose (n - k) : K) * (-64) ^ (n - k) =
      ∑ k ∈ range (n + 1), gK k * gK (n - k) := by
    intro n
    have h := congrArg (Int.cast : ℤ → K) (hsun n)
    push_cast at h
    refine Eq.trans ?_ (h.trans ?_)
    · refine sum_congr rfl (fun k _ => ?_)
      rw [hsK]
    · refine sum_congr rfl (fun k _ => ?_)
      rw [hgK, hgK]
      ring
  obtain ⟨a0, ha0⟩ : ∃ a0 : K, a0 = 2 - 5 * s / 9 := ⟨_, rfl⟩
  obtain ⟨x0, hx0⟩ : ∃ x0 : K, x0 = a0 / 256 := ⟨_, rfl⟩
  have h9a : 9 * a0 = 18 - 5 * s := by
    rw [ha0]
    linear_combination (-5 : K) * mul_div_cancel₀ s h9
  have h256x : 256 * x0 = a0 := by
    rw [hx0]
    exact mul_div_cancel₀ a0 h256
  have hz0 : ((256 : K) * -324)⁻¹ = x0 * (1 - 64 * x0) := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination 25 * hs + (2304 * x0 - 18 - 5 * s) * (9 * h256x + h9a)
  have hcl := t3s6_clausen (m / 2) sK gK
    (fun k h1 h2 => by rw [hsK, hvan k h1 h2]; ring)
    (fun k h1 h2 => by rw [hgK, hvan k h1 h2]; ring) hsunK x0
  have hcb : ∀ i, 2 * i ≤ m → ((4 * i).choose (2 * i) : K) = 16 ^ i * (m.choose (2 * i) : K) := by
    intro i hi
    have h := congrArg (algebraMap (ZMod p) K) (cb_mod p m hm (2 * i) hi)
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (2 * i) = 4 * i by ring] at h
    simp only [map_mul, map_pow, map_natCast, map_neg, map_ofNat] at h
    rw [h, pow_mul]
    norm_num
  have hH : (∑ k ∈ range (m / 2 + 1), gK k * x0 ^ k) * 4 ^ m =
      ∑ i ∈ range (m + 1), (m.choose (2 * i) : K) * ((2 * i).choose i : K) * 4 ^ (m - 2 * i) * a0 ^ i := by
    rw [sum_mul]
    symm
    rw [← sum_subset (show range (m / 2 + 1) ⊆ range (m + 1) by
      intro y; simp only [mem_range]; omega) ?_]
    · refine sum_congr rfl (fun i hi => ?_)
      have hi' : 2 * i ≤ m := by simp only [mem_range] at hi; omega
      rw [hgK, hcb i hi', hx0, div_pow]
      have h4 : (4 : K) ^ m = 4 ^ (m - 2 * i) * 16 ^ i := by
        rw [show (16 : K) = 4 ^ 2 by norm_num, ← pow_mul, ← pow_add, Nat.sub_add_cancel hi']
      have h256i : (256 : K) ^ i = 16 ^ i * 16 ^ i := by
        rw [← mul_pow]
        norm_num
      rw [h4, h256i]
      have h16i : (16 : K) ^ i ≠ 0 := pow_ne_zero _ h16
      have hq := div_mul_cancel₀ (a0 ^ i) (mul_ne_zero h16i h16i)
      linear_combination (-((m.choose (2 * i) : K) * ((2 * i).choose i : K) * 4 ^ (m - 2 * i))) * hq
    · intro i hi hi'
      simp only [mem_range] at hi hi'
      rw [Nat.choose_eq_zero_of_lt (by omega : m < 2 * i)]
      simp
  simp only [map_mul, map_pow, map_sum, map_natCast, map_inv₀, map_neg, map_ofNat]
  rw [← ha0, ← hH, hz0]
  rw [show ∑ k ∈ range (m / 2 + 1), ((2 * k).choose k : K) ^ 2 * ((4 * k).choose (2 * k) : K) *
      (x0 * (1 - 64 * x0)) ^ k = ∑ k ∈ range (m / 2 + 1), sK k * (x0 * (1 - 64 * x0)) ^ k from
    sum_congr rfl (fun k _ => by rw [hsK])]
  rw [hcl, mul_pow (16 : K) (-324) m, show (16 : K) ^ m = 4 ^ m * 4 ^ m by rw [← mul_pow]; norm_num]
  ring

end t3s6

section t3cb
open Finset

section t3cbmain

open Polynomial

section t3cbsec

variable {K : Type*} [Field K] (p : ℕ) [hpf : Fact p.Prime]

lemma t3cb_coeff_pi (P : K[X]) (n : ℕ) :
    (contract p (X * P)).coeff n = if n = 0 then 0 else P.coeff (n * p - 1) := by
  rw [coeff_contract hpf.out.ne_zero]
  split_ifs with h
  · subst h; simp
  · have hpos : 0 < n * p := Nat.mul_pos (Nat.pos_of_ne_zero h) hpf.out.pos
    obtain ⟨k, hk⟩ : ∃ k, n * p = k + 1 := ⟨n * p - 1, by omega⟩
    rw [hk, coeff_X_mul, Nat.add_sub_cancel]

lemma t3cb_pi_add (P Q : K[X]) :
    contract p (X * (P + Q)) = contract p (X * P) + contract p (X * Q) := by
  rw [mul_add, contract_add hpf.out.ne_zero]

lemma t3cb_pi_neg (P : K[X]) : contract p (X * -P) = -contract p (X * P) := by
  ext n
  simp only [coeff_contract hpf.out.ne_zero, coeff_neg, mul_neg]

lemma t3cb_pi_sub (P Q : K[X]) :
    contract p (X * (P - Q)) = contract p (X * P) - contract p (X * Q) := by
  ext n
  simp only [coeff_contract hpf.out.ne_zero, coeff_sub, mul_sub]

lemma t3cb_pi_C_mul (a : K) (P : K[X]) :
    contract p (X * (C a * P)) = C a * contract p (X * P) := by
  ext n
  rw [coeff_contract hpf.out.ne_zero, coeff_C_mul, coeff_contract hpf.out.ne_zero,
    mul_left_comm, coeff_C_mul]

lemma t3cb_pi_sum {ι : Type*} (s : Finset ι) (a : ι → K) (T : ι → K[X]) :
    contract p (X * ∑ i ∈ s, C (a i) * T i) = ∑ i ∈ s, C (a i) * contract p (X * T i) := by
  ext n
  rw [coeff_contract hpf.out.ne_zero, mul_sum, finsetSum_coeff, finsetSum_coeff]
  apply sum_congr rfl
  intro i _
  rw [coeff_C_mul, mul_left_comm, coeff_C_mul, coeff_contract hpf.out.ne_zero]

lemma t3cb_pi_small (P : K[X]) (h : P.natDegree < 2 * p - 1) :
    contract p (X * P) = C (P.coeff (p - 1)) * X := by
  ext n
  rw [t3cb_coeff_pi, coeff_C_mul_X]
  rcases Nat.lt_trichotomy n 1 with hn | hn | hn
  · have h0 : n = 0 := by omega
    simp [h0]
  · subst hn
    simp
  · rw [if_neg (by omega), if_neg (by omega)]
    apply coeff_eq_zero_of_natDegree_lt
    have : 2 * p ≤ n * p := Nat.mul_le_mul_right p hn
    omega

variable [CharP K p]

lemma t3cb_pi_deriv (Q : K[X]) : contract p (X * derivative Q) = 0 := by
  ext n
  rw [t3cb_coeff_pi, coeff_zero]
  split_ifs with h
  · rfl
  · have hpos : 0 < n * p := Nat.mul_pos (Nat.pos_of_ne_zero h) hpf.out.pos
    rw [coeff_derivative]
    have h0 : ((n * p - 1 : ℕ) : K) + 1 = 0 := by
      rw [← Nat.cast_succ, show (n * p - 1).succ = n * p by omega,
        CharP.cast_eq_zero_iff K p]
      exact dvd_mul_left p n
    rw [h0, mul_zero]

lemma t3cb_pow_expand (A : K[X]) : A ^ p = expand K p (map (frobenius K p) A) := by
  rw [← map_expand, map_frobenius_expand]

lemma t3cb_pi_pow_mul (A B : K[X]) :
    contract p (X * (A ^ p * B)) = map (frobenius K p) A * contract p (X * B) := by
  rw [t3cb_pow_expand p A,
    show X * (expand K p (map (frobenius K p) A) * B) =
      (X * B) * expand K p (map (frobenius K p) A) by ring,
    contract_mul_expand hpf.out.ne_zero, mul_comm]

lemma t3cb_dlog_mul (N1 N2 : K[X])
    (h1 : contract p (X * (N1 ^ (p - 1) * derivative N1)) =
      X * map (frobenius K p) (derivative N1))
    (h2 : contract p (X * (N2 ^ (p - 1) * derivative N2)) =
      X * map (frobenius K p) (derivative N2)) :
    contract p (X * ((N1 * N2) ^ (p - 1) * derivative (N1 * N2))) =
      X * map (frobenius K p) (derivative (N1 * N2)) := by
  have key : ∀ s : ℕ, (N1 * N2) ^ s * (derivative N1 * N2 + N1 * derivative N2) =
      N2 ^ (s + 1) * (N1 ^ s * derivative N1) + N1 ^ (s + 1) * (N2 ^ s * derivative N2) := by
    intro s
    ring
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hpf.out.one_lt.le
  rw [derivative_mul, key, hp1, t3cb_pi_add, t3cb_pi_pow_mul, t3cb_pi_pow_mul, h1, h2,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul]
  ring

lemma t3cb_dlog [IsAlgClosed K] (N : K[X]) :
    contract p (X * (N ^ (p - 1) * derivative N)) = X * map (frobenius K p) (derivative N) := by
  suffices hs : ∀ n, ∀ N : K[X], N.natDegree ≤ n →
      contract p (X * (N ^ (p - 1) * derivative N)) =
        X * map (frobenius K p) (derivative N) from hs _ N le_rfl
  have hconst : ∀ a : K, contract p (X * (C a ^ (p - 1) * derivative (C a))) =
      X * map (frobenius K p) (derivative (C a)) := by
    intro a
    rw [derivative_C, mul_zero, mul_zero, Polynomial.map_zero, mul_zero, ← C_0, contract_C]
  intro n
  induction n with
  | zero =>
    intro N hN
    rw [eq_C_of_natDegree_le_zero hN]
    exact hconst _
  | succ n ih =>
    intro N hN
    by_cases h0 : N.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero h0]
      exact hconst _
    · obtain ⟨α, hα⟩ := IsAlgClosed.exists_root N (fun hd =>
        h0 (natDegree_eq_zero_iff_degree_le_zero.mpr hd.le))
      have hdec : (X - C α) * (N /ₘ (X - C α)) = N := mul_divByMonic_eq_iff_isRoot.mpr hα
      have hQ : (N /ₘ (X - C α)).natDegree ≤ n := by
        rw [natDegree_divByMonic N (monic_X_sub_C α), natDegree_X_sub_C]
        omega
      rw [← hdec]
      apply t3cb_dlog_mul p _ _ _ (ih _ hQ)
      have hdeg : ((X - C α) ^ (p - 1)).natDegree = p - 1 := by
        rw [natDegree_pow, natDegree_X_sub_C, mul_one]
      have hcoef : ((X - C α) ^ (p - 1)).coeff (p - 1) = 1 := by
        have h := ((monic_X_sub_C α).pow (p - 1)).coeff_natDegree
        rwa [hdeg] at h
      have hp2 := hpf.out.two_le
      rw [derivative_X_sub_C, mul_one, t3cb_pi_small p _ (by omega), hcoef,
        Polynomial.map_one, C_1]
      ring

end t3cbsec

lemma t3cb_hom_eval {K : Type*} [Field K] (F : K[X]) (d : ℕ) (hF : F.natDegree ≤ d)
    (N E : K[X]) (hE : E ≠ 0) :
    algebraMap K[X] (FractionRing K[X])
        (∑ k ∈ range (d + 1), C (F.coeff k) * N ^ k * E ^ (d - k)) =
      algebraMap K[X] (FractionRing K[X]) E ^ d *
        F.eval₂ ((algebraMap K[X] (FractionRing K[X])).comp C)
          (algebraMap K[X] (FractionRing K[X]) N / algebraMap K[X] (FractionRing K[X]) E) := by
  have hE' : algebraMap K[X] (FractionRing K[X]) E ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (FractionRing K[X]))).mpr hE
  rw [eval₂_eq_sum_range' _ (by omega : F.natDegree < d + 1), map_sum, mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  have e : d = k + (d - k) := by omega
  rw [map_mul, map_mul, map_pow, map_pow, RingHom.comp_apply, div_pow]
  conv_rhs => rw [e, pow_add]
  field_simp

lemma t3cb_hom {K : Type*} [Field K] (F : K[X]) (d m : ℕ) (hF : F.natDegree ≤ d)
    (N E : K[X]) (hE : E ≠ 0) :
    (∑ k ∈ range (d + 1), C (F.coeff k) * N ^ k * E ^ (d - k)) ^ m =
      ∑ k ∈ range (d * m + 1), C ((F ^ m).coeff k) * N ^ k * E ^ (d * m - k) := by
  apply IsFractionRing.injective K[X] (FractionRing K[X])
  have hFm : (F ^ m).natDegree ≤ d * m := by
    calc (F ^ m).natDegree ≤ m * F.natDegree := natDegree_pow_le
      _ ≤ m * d := Nat.mul_le_mul_left m hF
      _ = d * m := mul_comm m d
  rw [map_pow, t3cb_hom_eval F d hF N E hE, t3cb_hom_eval (F ^ m) (d * m) hFm N E hE,
    eval₂_pow, mul_pow, pow_mul]

theorem t3cb_cartier (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1)
    {K : Type*} [Field K] [IsAlgClosed K] [CharP K p] (a0 c : K) (hc : c ^ m = -1)
    (N D : Polynomial K) (hD : D ≠ 0)
    (hW : Polynomial.derivative N * D - 2 * N * Polynomial.derivative D ≠ 0)
    (hid : N ^ 3 + 4 * N ^ 2 * D ^ 2 + Polynomial.C a0 * N * D ^ 4 =
      Polynomial.C c * (Polynomial.X ^ 3 + 4 * Polynomial.X ^ 2 + Polynomial.C a0 * Polynomial.X) *
        (Polynomial.derivative N * D - 2 * N * Polynomial.derivative D) ^ 2) :
    ((Polynomial.X ^ 3 + 4 * Polynomial.X ^ 2 + Polynomial.C a0 * Polynomial.X) ^ m).coeff (p - 1) = 0 := by
  set f : K[X] := X ^ 3 + 4 * X ^ 2 + C a0 * X with hf
  set W : K[X] := derivative N * D - 2 * N * derivative D with hWdef
  have hfdeg : f.natDegree ≤ 3 := by rw [hf]; compute_degree
  have hfm : (f ^ m).natDegree ≤ 3 * m := by
    calc (f ^ m).natDegree ≤ m * f.natDegree := natDegree_pow_le
      _ ≤ m * 3 := Nat.mul_le_mul_left m hfdeg
      _ = 3 * m := mul_comm m 3
  have hfsum : ∑ k ∈ range (3 + 1), C (f.coeff k) * N ^ k * (D ^ 2) ^ (3 - k) =
      N ^ 3 + 4 * N ^ 2 * D ^ 2 + C a0 * N * D ^ 4 := by
    have c0 : f.coeff 0 = 0 := by rw [hf]; simp
    have c1 : f.coeff 1 = a0 := by rw [hf]; simp
    have c2 : f.coeff 2 = 4 := by rw [hf]; simp
    have c3 : f.coeff 3 = 1 := by rw [hf]; simp
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero,
      c0, c1, c2, c3, C_0, C_1, map_ofNat C 4]
    norm_num only
    ring
  have hhom := t3cb_hom f 3 m hfdeg N (D ^ 2) (pow_ne_zero 2 hD)
  rw [hfsum] at hhom
  have hterm : ∀ k ∈ range (3 * m + 1),
      contract p (X * (N ^ k * ((D ^ 2) ^ (3 * m - k) * W))) =
        if k = p - 1 then X * map (frobenius K p) W else 0 := by
    intro k hk
    rw [mem_range] at hk
    split_ifs with hkp
    · have e1 : ∀ A B : K[X], A ^ (2 * m) * ((B ^ 2) ^ m * (derivative A * B - 2 * A * derivative B)) =
          B ^ (2 * m + 1) * (A ^ (2 * m) * derivative A) -
            C 2 * (A ^ (2 * m + 1) * (B ^ (2 * m) * derivative B)) := by
        intro A B
        rw [map_ofNat C 2]
        ring
      rw [hkp, show p - 1 = 2 * m by omega, show 3 * m - 2 * m = m by omega, hWdef, e1 N D, ← hm,
        show 2 * m = p - 1 by omega, t3cb_pi_sub, t3cb_pi_pow_mul, t3cb_pi_C_mul, t3cb_pi_pow_mul,
        t3cb_dlog, t3cb_dlog]
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat]
      rw [map_ofNat C 2]
      ring
    · set J := 3 * m - k with hJ
      have hJk : 2 * J + 1 + 2 * (k + 1) = 3 * p := by omega
      have hJK : (2 * (J : K) + 1) = -2 * ((k : K) + 1) := by
        have h3 : ((2 * J + 1 + 2 * (k + 1) : ℕ) : K) = 0 := by
          rw [hJk, CharP.cast_eq_zero_iff K p]
          exact dvd_mul_left p 3
        push_cast at h3
        linear_combination h3
      have hder : C ((k : K) + 1) * (N ^ k * ((D ^ 2) ^ J * W)) =
          derivative (N ^ (k + 1) * D ^ (2 * J + 1)) := by
        rw [derivative_mul, derivative_pow_succ, derivative_pow_succ]
        push_cast
        rw [hJK, hWdef]
        simp only [map_mul, map_neg, map_add, map_one, map_natCast, map_ofNat]
        ring
      have hk1 : ((k : K) + 1) ≠ 0 := by
        rw [Ne, ← Nat.cast_succ, CharP.cast_eq_zero_iff K p]
        intro hdvd
        have := Nat.eq_of_dvd_of_lt_two_mul (Nat.succ_ne_zero k) hdvd (by omega)
        omega
      have h0 := congrArg (contract p) (congrArg (X * ·) hder)
      rw [t3cb_pi_C_mul, t3cb_pi_deriv] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by rw [C_eq_zero]; exact hk1)
  have hs : ∀ k ∈ range (3 * m + 1),
      C ((f ^ m).coeff k) * contract p (X * (N ^ k * ((D ^ 2) ^ (3 * m - k) * W))) =
        if k = p - 1 then C ((f ^ m).coeff (p - 1)) * (X * map (frobenius K p) W) else 0 := by
    intro k hk
    rw [hterm k hk]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  have hL : contract p (X * ((N ^ 3 + 4 * N ^ 2 * D ^ 2 + C a0 * N * D ^ 4) ^ m * W)) =
      C ((f ^ m).coeff (p - 1)) * (X * map (frobenius K p) W) := by
    rw [hhom, sum_mul]
    simp_rw [mul_assoc]
    rw [t3cb_pi_sum, sum_congr rfl hs, sum_ite_eq', if_pos (mem_range.mpr (by omega))]
  have hR : (N ^ 3 + 4 * N ^ 2 * D ^ 2 + C a0 * N * D ^ 4) ^ m * W = -(W ^ p * f ^ m) := by
    have key : ∀ Y Z : K[X], (C c * Z * Y ^ 2) ^ m * Y = -(Y ^ (2 * m + 1) * Z ^ m) := by
      intro Y Z
      rw [mul_pow, mul_pow, ← C_pow, hc, map_neg, map_one]
      ring
    rw [hid, hm]
    exact key W f
  have hR2 : contract p (X * (W ^ p * f ^ m)) =
      map (frobenius K p) W * (C ((f ^ m).coeff (p - 1)) * X) := by
    rw [t3cb_pi_pow_mul, t3cb_pi_small p (f ^ m) (by omega)]
  rw [hR, t3cb_pi_neg, hR2] at hL
  have h2 : C (2 * (f ^ m).coeff (p - 1)) * (X * map (frobenius K p) W) = 0 := by
    rw [map_mul, map_ofNat C 2]
    linear_combination -hL
  have hσ : map (frobenius K p) W ≠ 0 :=
    (Polynomial.map_ne_zero_iff (frobenius K p).injective).mpr hW
  have hCH : C (2 * (f ^ m).coeff (p - 1)) = 0 := (mul_eq_zero.mp h2).resolve_right (mul_ne_zero X_ne_zero hσ)
  rw [C_eq_zero] at hCH
  have h2ne : (2 : K) ≠ 0 := by
    have h2n : ((2 : ℕ) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    exact_mod_cast h2n
  exact (mul_eq_zero.mp hCH).resolve_left h2ne

end t3cbmain

end t3cb

section t3ba
open Finset

-- C(j,i+1) (i+1) = C(j,i) (j-i), read in a field
lemma t3ba_choose_succ {K : Type*} [Field K] (j i : ℕ) :
    ((j.choose (i + 1) : ℕ) : K) * ((i : K) + 1) = ((j.choose i : ℕ) : K) * ((j : K) - i) := by
  rcases le_or_gt i j with h | h
  · have h2 : ((j.choose (i + 1) * (i + 1) : ℕ) : K) = ((j.choose i * (j - i) : ℕ) : K) := by
      rw [Nat.choose_succ_right_eq]
    push_cast [Nat.cast_sub h] at h2
    exact h2
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]
    simp

-- one telescoping step on the product side, with C l = B (l+1)/(2l+1)^2
lemma t3ba_prod_step {K : Type*} [Field K] (A B C : ℕ → K)
    (hA : ∀ k : ℕ, A (k + 1) * (((k : K) + 1) * (4 * k + 5)) = A k * (2 * k + 1) ^ 2)
    (hC1 : ∀ l : ℕ, C l * (2 * (l : K) + 1) ^ 2 = B (l + 1))
    (hC2 : ∀ l : ℕ, C l * (((l : K) + 1) * (4 * l + 3)) = B l)
    (G : ℕ → ℕ → K)
    (hG : ∀ m k, G m k = A k * C (m + 1 - k) * (-(k : K) * (4 * (k : K) + 1)
      * (4 * (k : K) ^ 2 + 4 * (k : K) * (m : K) + 4 * (k : K) - 8 * (m : K) ^ 2 - 24 * (m : K) - 17)))
    (n k : ℕ) (hk : k ≤ n) :
    16 * ((n : K) + 1) ^ 3 * (A k * B (n - k))
      - 8 * (2 * (n : K) + 3) * (2 * (n : K) ^ 2 + 6 * n + 5) * (A k * B (n + 1 - k))
      + ((n : K) + 2) * (4 * n + 7) * (4 * n + 9) * (A k * B (n + 1 + 1 - k))
      = G n (k + 1) - G n k := by
  obtain ⟨t, rfl⟩ : ∃ t, n = k + t := ⟨n - k, by omega⟩
  rw [hG, hG]
  have e0 : k + t - k = t := by omega
  have e1 : k + t + 1 - k = t + 1 := by omega
  have e2 : k + t + 1 + 1 - k = t + 1 + 1 := by omega
  have e3 : k + t + 1 - (k + 1) = t := by omega
  simp only [e0, e1, e2, e3]
  have h1 := hA k
  have h2 := hC2 t
  have h3 := hC1 t
  have h4 := hC1 (t + 1)
  have h5 := hC2 (t + 1)
  push_cast at h4 h5 ⊢
  have hCC : C (t + 1) * (((t : K) + 1 + 1) * (4 * ((t : K) + 1) + 3)) = C t * (2 * (t : K) + 1) ^ 2 := by
    linear_combination h5 - h3
  linear_combination (-16*A k*((k:K) + (t:K) + 1)^3) * h2 + (8*A k*(2*(k:K) + 2*(t:K) + 3)*(2*(k:K)^2 + 4*(k:K)*(t:K) + 6*(k:K) + 2*(t:K)^2 + 6*(t:K) + 5)) * h3 + (-A k*((k:K) + (t:K) + 2)*(4*(k:K) + 4*(t:K) + 7)*(4*(k:K) + 4*(t:K) + 9)) * h4 + (-C t*(12*(k:K)*(t:K) + 8*(k:K) + 8*(t:K)^2 + 20*(t:K) + 9)) * h1 + (A k*(16*(k:K)^3 + 48*(k:K)^2*(t:K) + 68*(k:K)^2 + 48*(k:K)*(t:K)^2 + 156*(k:K)*(t:K) + 124*(k:K) + 16*(t:K)^3 + 84*(t:K)^2 + 144*(t:K) + 81)) * hCC

-- one telescoping step on the u side
lemma t3ba_u_step {K : Type*} [Field K] [CharZero K] (U : ℕ → K)
    (hU : ∀ j : ℕ, U (j + 1) * (((j : K) + 1) * (4 * j + 3) * (4 * j + 5)) = U j * (2 * (2 * j + 1) ^ 3))
    (F : ℕ → ℕ → K) (hF : ∀ m j, F m j = U j * 4 ^ j * ((j.choose (m - j) : ℕ) : K) * (-1) ^ (m - j))
    (H : ℕ → ℕ → K) (hH : ∀ m j, H m j = U j * 4 ^ j * ((j.choose (m + 2 - j) : ℕ) : K)
      * (-1) ^ (m + j) * (-(4 * (j : K) - 1) * (4 * (j : K) + 1) * ((m : K) + 2)))
    (n j : ℕ) (hj : j ≤ n) :
    16 * ((n : K) + 1) ^ 3 * F n j - 8 * (2 * (n : K) + 3) * (2 * (n : K) ^ 2 + 6 * n + 5) * F (n + 1) j
      + ((n : K) + 2) * (4 * n + 7) * (4 * n + 9) * F (n + 1 + 1) j = H n (j + 1) - H n j := by
  obtain ⟨i, rfl⟩ : ∃ i, n = j + i := ⟨n - j, by omega⟩
  rw [hF, hF, hF, hH, hH]
  have e0 : j + i - j = i := by omega
  have e1 : j + i + 1 - j = i + 1 := by omega
  have e2 : j + i + 1 + 1 - j = i + 1 + 1 := by omega
  have e3 : j + i + 2 - (j + 1) = i + 1 := by omega
  simp only [e0, e1, e2, e3]
  rw [Nat.choose_succ_succ']
  have s1 : (-1 : K) ^ (j + i + j) = (-1) ^ i := by
    rw [show j + i + j = i + 2 * j by ring, pow_add, pow_mul]; simp
  have s2 : (-1 : K) ^ (j + i + (j + 1)) = -(-1) ^ i := by
    rw [show j + i + (j + 1) = i + 2 * j + 1 by ring, pow_succ, pow_add, pow_mul]; simp
  rw [s1, s2]
  have hy := t3ba_choose_succ (K := K) j i
  have hz := t3ba_choose_succ (K := K) j (i + 1)
  have hU' := hU j
  push_cast at hy hz hU' ⊢
  have hD : ((i : K) + 1) * ((i : K) + 1 + 1) ≠ 0 := by
    have : ((i + 1) * (i + 1 + 1) : ℕ) ≠ 0 := by positivity
    exact_mod_cast this
  apply mul_left_cancel₀ hD
  linear_combination (16*(4:K)^j*(-1:K)^i*U j*((i:K) + 1)*((i:K) + 2)*((i:K) + (j:K) + 2)*((i:K) + 2*(j:K) + 2)) * hz + (4*(4:K)^j*(-1:K)^i*((i:K) + 2)*(4*(i:K)^3*U j + 16*(i:K)^2*(j:K)*U j + 16*(i:K)^2*U j - 16*(i:K)*(j:K)^2*U (j + 1) + 28*(i:K)*(j:K)^2*U j - 32*(i:K)*(j:K)*U (j + 1) + 52*(i:K)*(j:K)*U j - 15*(i:K)*U (j + 1) + 24*(i:K)*U j - 16*(j:K)^3*U (j + 1) + 16*(j:K)^3*U j - 64*(j:K)^2*U (j + 1) + 52*(j:K)^2*U j - 79*(j:K)*U (j + 1) + 48*(j:K)*U j - 30*U (j + 1) + 14*U j)) * hy + (-4*(4:K)^j*(-1:K)^i*((j.choose i : ℕ) : K)*((i:K) + 2)*((i:K) + (j:K) + 2)) * hU'

-- recurrence for the u side
lemma t3ba_L_rec {K : Type*} [Field K] [CharZero K] (U : ℕ → K)
    (hU : ∀ j : ℕ, U (j + 1) * (((j : K) + 1) * (4 * j + 3) * (4 * j + 5)) = U j * (2 * (2 * j + 1) ^ 3))
    (F : ℕ → ℕ → K) (hF : ∀ m j, F m j = U j * 4 ^ j * ((j.choose (m - j) : ℕ) : K) * (-1) ^ (m - j))
    (n : ℕ) :
    16 * ((n : K) + 1) ^ 3 * (∑ j ∈ range (n + 1), F n j)
      - 8 * (2 * (n : K) + 3) * (2 * (n : K) ^ 2 + 6 * n + 5) * (∑ j ∈ range (n + 1 + 1), F (n + 1) j)
      + ((n : K) + 2) * (4 * n + 7) * (4 * n + 9) * (∑ j ∈ range (n + 1 + 1 + 1), F (n + 1 + 1) j)
      = 0 := by
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ℕ → K, ∀ m j, H m j = U j * 4 ^ j * ((j.choose (m + 2 - j) : ℕ) : K)
      * (-1) ^ (m + j) * (-(4 * (j : K) - 1) * (4 * (j : K) + 1) * ((m : K) + 2)) :=
    ⟨_, fun _ _ => rfl⟩
  have key : ∑ j ∈ range (n + 1), (16 * ((n : K) + 1) ^ 3 * F n j
      - 8 * (2 * (n : K) + 3) * (2 * (n : K) ^ 2 + 6 * n + 5) * F (n + 1) j
      + ((n : K) + 2) * (4 * n + 7) * (4 * n + 9) * F (n + 1 + 1) j) = H n (n + 1) - H n 0 := by
    rw [← Finset.sum_range_sub (H n)]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    exact t3ba_u_step U hU F hF H hH n j (by simp at hj; omega)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at key
  have e1 : ∑ j ∈ range (n + 1 + 1), F (n + 1) j
      = ∑ j ∈ range (n + 1), F (n + 1) j + F (n + 1) (n + 1) := Finset.sum_range_succ _ _
  have e2 : ∑ j ∈ range (n + 1 + 1 + 1), F (n + 1 + 1) j
      = ∑ j ∈ range (n + 1), F (n + 1 + 1) j + F (n + 1 + 1) (n + 1) + F (n + 1 + 1) (n + 1 + 1) := by
    rw [Finset.sum_range_succ _ (n + 1 + 1), Finset.sum_range_succ _ (n + 1)]
  have b1 : F (n + 1) (n + 1) = U (n + 1) * 4 ^ (n + 1) := by rw [hF]; simp
  have b2 : F (n + 1 + 1) (n + 1) = -(((n : K) + 1) * (U (n + 1) * 4 ^ (n + 1))) := by
    rw [hF, show n + 1 + 1 - (n + 1) = 1 by omega, Nat.choose_one_right]; push_cast; ring
  have b3 : F (n + 1 + 1) (n + 1 + 1) = U (n + 1 + 1) * 4 ^ (n + 1 + 1) := by rw [hF]; simp
  have h0 : H n 0 = 0 := by rw [hH, Nat.choose_eq_zero_of_lt (by omega)]; simp
  have h1 : H n (n + 1) = U (n + 1) * 4 ^ (n + 1) * ((n : K) + 1) * (4 * n + 3) * (4 * n + 5)
      * ((n : K) + 2) := by
    have s : (-1 : K) ^ (n + (n + 1)) = -1 := by
      rw [show n + (n + 1) = 2 * n + 1 by ring, pow_succ, pow_mul]; simp
    rw [hH, show n + 2 - (n + 1) = 1 by omega, Nat.choose_one_right, s]
    push_cast
    ring
  have hU' := hU (n + 1)
  push_cast at hU'
  rw [e1, e2, b1, b2, b3]
  rw [h0, h1] at key
  linear_combination key + 4 ^ (n + 1 + 1) * hU'

-- recurrence for the product side
lemma t3ba_R_rec {K : Type*} [Field K] [CharZero K] (A B : ℕ → K)
    (hA : ∀ k : ℕ, A (k + 1) * (((k : K) + 1) * (4 * k + 5)) = A k * (2 * k + 1) ^ 2)
    (hB : ∀ k : ℕ, B (k + 1) * (((k : K) + 1) * (4 * k + 3)) = B k * (2 * k + 1) ^ 2)
    (P : ℕ → ℕ → K) (hP : ∀ m k, P m k = A k * B (m - k))
    (n : ℕ) :
    16 * ((n : K) + 1) ^ 3 * (∑ k ∈ range (n + 1), P n k)
      - 8 * (2 * (n : K) + 3) * (2 * (n : K) ^ 2 + 6 * n + 5) * (∑ k ∈ range (n + 1 + 1), P (n + 1) k)
      + ((n : K) + 2) * (4 * n + 7) * (4 * n + 9) * (∑ k ∈ range (n + 1 + 1 + 1), P (n + 1 + 1) k)
      = 0 := by
  have hl : ∀ l : ℕ, (2 * (l : K) + 1) ≠ 0 := fun l => by
    exact_mod_cast (show 2 * l + 1 ≠ 0 by omega)
  obtain ⟨C, hC⟩ : ∃ C : ℕ → K, ∀ l, C l = B (l + 1) / (2 * (l : K) + 1) ^ 2 := ⟨_, fun _ => rfl⟩
  have hC1 : ∀ l : ℕ, C l * (2 * (l : K) + 1) ^ 2 = B (l + 1) := fun l => by
    rw [hC]; exact div_mul_cancel₀ _ (pow_ne_zero 2 (hl l))
  have hC2 : ∀ l : ℕ, C l * (((l : K) + 1) * (4 * l + 3)) = B l := fun l => by
    apply mul_right_cancel₀ (pow_ne_zero 2 (hl l))
    linear_combination (((l : K) + 1) * (4 * l + 3)) * hC1 l + hB l
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ → K, ∀ m k, G m k = A k * C (m + 1 - k) * (-(k : K) * (4 * (k : K) + 1)
      * (4 * (k : K) ^ 2 + 4 * (k : K) * (m : K) + 4 * (k : K) - 8 * (m : K) ^ 2 - 24 * (m : K) - 17)) :=
    ⟨_, fun _ _ => rfl⟩
  have key : ∑ k ∈ range (n + 1), (16 * ((n : K) + 1) ^ 3 * P n k
      - 8 * (2 * (n : K) + 3) * (2 * (n : K) ^ 2 + 6 * n + 5) * P (n + 1) k
      + ((n : K) + 2) * (4 * n + 7) * (4 * n + 9) * P (n + 1 + 1) k) = G n (n + 1) - G n 0 := by
    rw [← Finset.sum_range_sub (G n)]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [hP, hP, hP]
    exact t3ba_prod_step A B C hA hC1 hC2 G hG n k (by simp at hk; omega)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at key
  have e1 : ∑ k ∈ range (n + 1 + 1), P (n + 1) k
      = ∑ k ∈ range (n + 1), P (n + 1) k + P (n + 1) (n + 1) := Finset.sum_range_succ _ _
  have e2 : ∑ k ∈ range (n + 1 + 1 + 1), P (n + 1 + 1) k
      = ∑ k ∈ range (n + 1), P (n + 1 + 1) k + P (n + 1 + 1) (n + 1) + P (n + 1 + 1) (n + 1 + 1) := by
    rw [Finset.sum_range_succ _ (n + 1 + 1), Finset.sum_range_succ _ (n + 1)]
  have b1 : P (n + 1) (n + 1) = A (n + 1) * B 0 := by rw [hP]; simp
  have b2 : P (n + 1 + 1) (n + 1) = A (n + 1) * B 1 := by
    rw [hP, show n + 1 + 1 - (n + 1) = 1 by omega]
  have b3 : P (n + 1 + 1) (n + 1 + 1) = A (n + 1 + 1) * B 0 := by rw [hP]; simp
  have h0 : G n 0 = 0 := by rw [hG]; simp
  have h1 : G n (n + 1) = A (n + 1) * C 0 * (((n : K) + 1) * (4 * n + 5) * (8 * n + 9)) := by
    rw [hG, show n + 1 - (n + 1) = 0 by omega]
    push_cast
    ring
  have hC0 : C 0 = B 1 := by
    have h := hC1 0
    simp only [Nat.cast_zero, mul_zero, zero_add, one_pow, mul_one] at h
    linear_combination h
  have hA' := hA (n + 1)
  push_cast at hA'
  have hB1 : B 1 * 3 = B 0 := by
    have h := hB 0
    simp only [Nat.cast_zero, zero_add, mul_zero] at h
    linear_combination h
  rw [e1, e2, b1, b2, b3]
  rw [h0, h1] at key
  linear_combination key + (4 * (n : K) + 7) * B 0 * hA'
    + A (n + 1) * (16 * (n : K) ^ 3 + 68 * (n : K) ^ 2 + 104 * (n : K) + 57) * hB1
    + A (n + 1) * (((n : K) + 1) * (4 * n + 5) * (8 * n + 9)) * hC0

theorem t3ba_bailey {K : Type*} [Field K] [CharZero K] (U A B : ℕ → K)
    (hU0 : U 0 = 1)
    (hU : ∀ j : ℕ, U (j + 1) * (((j : K) + 1) * (4 * j + 3) * (4 * j + 5)) = U j * (2 * (2 * j + 1) ^ 3))
    (hA0 : A 0 = 1) (hA : ∀ k : ℕ, A (k + 1) * (((k : K) + 1) * (4 * k + 5)) = A k * (2 * k + 1) ^ 2)
    (hB0 : B 0 = 1) (hB : ∀ k : ℕ, B (k + 1) * (((k : K) + 1) * (4 * k + 3)) = B k * (2 * k + 1) ^ 2)
    (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), U j * 4 ^ j * ((j.choose (n - j) : ℕ) : K) * (-1) ^ (n - j) =
      ∑ k ∈ Finset.range (n + 1), A k * B (n - k) := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ → K, ∀ m j,
      F m j = U j * 4 ^ j * ((j.choose (m - j) : ℕ) : K) * (-1) ^ (m - j) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ → K, ∀ m k, P m k = A k * B (m - k) := ⟨_, fun _ _ => rfl⟩
  have hL : ∑ j ∈ Finset.range (n + 1), U j * 4 ^ j * ((j.choose (n - j) : ℕ) : K) * (-1) ^ (n - j)
      = ∑ j ∈ range (n + 1), F n j := by simp only [hF]
  have hR : ∑ k ∈ Finset.range (n + 1), A k * B (n - k) = ∑ k ∈ range (n + 1), P n k := by
    simp only [hP]
  rw [hL, hR]
  have u1 : U 1 = 2 / 15 := by
    have h := hU 0
    simp only [Nat.cast_zero, zero_add, mul_zero, hU0] at h
    linear_combination h / 15
  have a1 : A 1 = 1 / 5 := by
    have h := hA 0
    simp only [Nat.cast_zero, zero_add, mul_zero, hA0] at h
    linear_combination h / 5
  have b1 : B 1 = 1 / 3 := by
    have h := hB 0
    simp only [Nat.cast_zero, zero_add, mul_zero, hB0] at h
    linear_combination h / 3
  have main : ∀ m, (∑ j ∈ range (m + 1), F m j = ∑ k ∈ range (m + 1), P m k) ∧
      (∑ j ∈ range (m + 1 + 1), F (m + 1) j = ∑ k ∈ range (m + 1 + 1), P (m + 1) k) := by
    intro m
    induction m with
    | zero =>
      constructor
      · simp [hF, hP, hU0, hA0, hB0]
      · simp [Finset.sum_range_succ, hF, hP, hU0, hA0, hB0, u1, a1, b1]
        norm_num
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have h1 := t3ba_L_rec U hU F hF m
      have h2 := t3ba_R_rec A B hA hB P hP m
      rw [ih.1, ih.2] at h1
      have ha : ((m : K) + 2) * (4 * m + 7) * (4 * m + 9) ≠ 0 := by
        have : ((m + 2) * (4 * m + 7) * (4 * m + 9) : ℕ) ≠ 0 := by positivity
        exact_mod_cast this
      apply mul_left_cancel₀ ha
      linear_combination h1 - h2
  exact (main n).1

end t3ba

section t3as
open Polynomial
open OMA.S_oeis_a179536 Finset Polynomial

lemma t3as_aeval_Q {R : Type*} [CommRing R] :
    Polynomial.aeval (!![0, 81; 1, 1] : Matrix (Fin 2) (Fin 2) R) (X ^ 2 - X - C 81 : R[X]) = 0 := by
  simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.algebraMap_matrix_apply]

lemma t3as_monic {R : Type*} [CommRing R] [Nontrivial R] : (X ^ 2 - X - C 81 : R[X]).Monic := by
  monicity!

lemma t3as_companion {R : Type*} [CommRing R] [Nontrivial R] (g : R[X])
    (h : Polynomial.aeval (!![0, 81; 1, 1] : Matrix (Fin 2) (Fin 2) R) g = 0) :
    (X ^ 2 - X - C 81 : R[X]) ∣ g := by
  have hQ := t3as_monic (R := R)
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hQ]
  set r := g %ₘ (X ^ 2 - X - C 81) with hr
  have hrev : Polynomial.aeval (!![0, 81; 1, 1] : Matrix (Fin 2) (Fin 2) R) r = 0 := by
    have := Polynomial.modByMonic_add_div g (X ^ 2 - X - C 81)
    rw [← this, map_add, map_mul, t3as_aeval_Q, zero_mul, add_zero] at h
    exact h
  have hdeg : r.degree < 2 := by
    have := Polynomial.degree_modByMonic_lt g hQ
    rwa [show (X ^ 2 - X - C 81 : R[X]).degree = 2 by compute_degree!] at this
  have h1 : r.degree ≤ 1 := by
    by_cases h0 : r = 0
    · rw [h0]; simp
    · rw [Polynomial.degree_eq_natDegree h0] at hdeg ⊢
      exact_mod_cast (show r.natDegree ≤ 1 by
        have : r.natDegree < 2 := by exact_mod_cast hdeg
        omega)
  have hform := Polynomial.eq_X_add_C_of_degree_le_one h1
  rw [hform] at hrev ⊢
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hrev
  have e00 := congrFun (congrFun hrev 0) 0
  have e10 := congrFun (congrFun hrev 1) 0
  simp at e00 e10
  rw [e00, e10]
  simp

lemma t3as_toZMod_eq_zero {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

lemma t3as_norm_le_inv {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) (h : ‖x‖ < 1) : ‖x‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨y, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd x).mp h
  rw [norm_mul, PadicInt.norm_p]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one y)

lemma t3as_cast_ne {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p] (hp7 : 7 ≤ p) (hp13 : p ≠ 13)
    (q : ℕ) (hq : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 13) : (q : K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K p]
  intro hd
  have hpp : p.Prime := Fact.out
  rcases hq with rfl | rfl | rfl | rfl
  · have := Nat.le_of_dvd (by norm_num) hd; omega
  · have := Nat.le_of_dvd (by norm_num) hd; omega
  · have := Nat.le_of_dvd (by norm_num) hd; omega
  · exact hp13 ((Nat.prime_dvd_prime_iff_eq hpp (by norm_num)).mp hd)

lemma t3as_roots (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hp13 : p ≠ 13) (κ : ZMod p) (hκ : κ ≠ 0)
    (e : ℕ) (P : (ZMod p)[X])
    (hdiv : (X ^ 2 - X - C 81 : (ZMod p)[X]) ∣ C κ * X ^ e * (1 - X) ^ e * P ^ 2) :
    (X ^ 2 - X - C 81 : (ZMod p)[X]) ∣ P := by
  set K := AlgebraicClosure (ZMod p)
  set φ := algebraMap (ZMod p) K
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (13 : K) (by norm_num : 0 < 2)
  have h2 : (2 : K) ≠ 0 := by exact_mod_cast t3as_cast_ne (K := K) hp7 hp13 2 (by norm_num)
  have h5 : (5 : K) ≠ 0 := by exact_mod_cast t3as_cast_ne (K := K) hp7 hp13 5 (by norm_num)
  have h13 : (13 : K) ≠ 0 := by exact_mod_cast t3as_cast_ne (K := K) hp7 hp13 13 (by norm_num)
  have h3 : (3 : K) ≠ 0 := by exact_mod_cast t3as_cast_ne (K := K) hp7 hp13 3 (by norm_num)
  have h81 : (81 : K) ≠ 0 := by
    have : (81 : K) = 3 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero _ h3
  have hs0 : s ≠ 0 := by
    rintro rfl; apply h13; rw [← hs]; ring
  have hi : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ h2
  obtain ⟨r1, hr1⟩ : ∃ r : K, r = (1 + 5 * s) * (2 : K)⁻¹ := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ r : K, r = (1 - 5 * s) * (2 : K)⁻¹ := ⟨_, rfl⟩
  have hsum : r1 + r2 = 1 := by rw [hr1, hr2]; linear_combination hi
  have hprod : r1 * r2 = -81 := by
    rw [hr1, hr2]
    linear_combination (-81 * (2 * (2 : K)⁻¹ + 1)) * hi + (-25 * ((2 : K)⁻¹) ^ 2) * hs
  have hQmap : (X ^ 2 - X - C 81 : (ZMod p)[X]).map φ = (X - C r1) * (X - C r2) := by
    have e1 : (X ^ 2 - X - C 81 : (ZMod p)[X]).map φ = X ^ 2 - X - C 81 := by
      simp [Polynomial.map_sub, Polynomial.map_pow, map_ofNat]
    rw [e1]
    have e2 : (X - C r1) * (X - C r2) = X ^ 2 - C (r1 + r2) * X + C (r1 * r2) := by
      simp only [C_add, C_mul]; ring
    rw [e2, hsum, hprod, C_1, C_neg]; ring
  have hdivK := Polynomial.map_dvd φ hdiv
  rw [hQmap] at hdivK
  have hval : ∀ r : K, (X - C r) ∣ (C κ * X ^ e * (1 - X) ^ e * P ^ 2).map φ → r * (1 - r) ≠ 0 →
      (P.map φ).IsRoot r := by
    intro r hr hr0
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot] at hr
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_sub, Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one] at hr
    have hκ' : φ κ ≠ 0 := by
      intro h; apply hκ; exact (map_eq_zero_iff φ φ.injective).mp h
    have hr1 : r ≠ 0 := left_ne_zero_of_mul hr0
    have hr2 : 1 - r ≠ 0 := right_ne_zero_of_mul hr0
    have : (P.map φ).eval r ^ 2 = 0 := by
      rcases mul_eq_zero.mp hr with h | h
      · exfalso
        rcases mul_eq_zero.mp h with h' | h'
        · rcases mul_eq_zero.mp h' with h'' | h''
          · exact hκ' h''
          · exact pow_ne_zero e hr1 h''
        · exact pow_ne_zero e hr2 h'
      · exact h
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hr1d : (X - C r1) ∣ (C κ * X ^ e * (1 - X) ^ e * P ^ 2).map φ :=
    (dvd_mul_right _ _).trans hdivK
  have hr2d : (X - C r2) ∣ (C κ * X ^ e * (1 - X) ^ e * P ^ 2).map φ :=
    (dvd_mul_left _ _).trans hdivK
  have h1r1 : 1 - r1 = r2 := by linear_combination -hsum
  have h1r2 : 1 - r2 = r1 := by linear_combination -hsum
  have hP1 := hval r1 hr1d (by rw [h1r1, hprod]; exact neg_ne_zero.mpr h81)
  have hP2 := hval r2 hr2d (by rw [h1r2, mul_comm, hprod]; exact neg_ne_zero.mpr h81)
  obtain ⟨Q1, hQ1⟩ := Polynomial.dvd_iff_isRoot.mpr hP1
  have hQ1r : Q1.IsRoot r2 := by
    have h := hP2
    rw [hQ1, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at h
    have hne : r2 - r1 ≠ 0 := by
      have hd : r2 - r1 = -5 * s := by rw [hr1, hr2]; linear_combination (-5 * s) * hi
      rw [hd, neg_mul]
      exact neg_ne_zero.mpr (mul_ne_zero h5 hs0)
    exact (mul_eq_zero.mp h).resolve_left hne
  obtain ⟨Q2, hQ2⟩ := Polynomial.dvd_iff_isRoot.mpr hQ1r
  have hdvdK : (X ^ 2 - X - C 81 : (ZMod p)[X]).map φ ∣ P.map φ := by
    rw [hQmap, hQ1, hQ2, ← mul_assoc]; exact dvd_mul_right _ _
  exact (Polynomial.map_dvd_map φ φ.injective t3as_monic).mp hdvdK

lemma t3as_smul_map {α β : Type*} [CommRing α] [CommRing β] (f : α →+* β) (c : α)
    (A : Matrix (Fin 2) (Fin 2) α) : f.mapMatrix (c • A) = f c • f.mapMatrix A := by
  ext i j; simp [RingHom.mapMatrix_apply]

theorem t3as_final (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hp13 : p ≠ 13) (m n e cF cI : ℕ)
    (hm : p = 2 * m + 1) (hme : m = n + e)
    (Fs Is : ℕ → ℚ_[p])
    (hF : ∀ k : ℕ, Fs (k + 1) * (((k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + (cF : ℚ_[p]))) =
      Fs k * (2 * k + 1) ^ 2)
    (hI0 : Is 0 = 1)
    (hI : ∀ k : ℕ, Is (k + 1) * (((k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + (cI : ℚ_[p]))) =
      Is k * (2 * k + 1) ^ 2)
    (nF1 : ∀ k, k < e → ‖(p : ℚ_[p]) * Fs k‖ ≤ (p : ℝ)⁻¹)
    (nF2 : ∀ k, e ≤ k → k ≤ m → ‖(p : ℚ_[p]) * Fs k‖ = 1)
    (nI1 : ∀ l ≤ m, ‖Is l‖ ≤ 1)
    (hfact : ∀ a b : ℕ → ZMod p,
      (∀ k, k < n + e → a (k + 1) * (((k : ZMod p) + 1) * (4 * (k : ZMod p) + (cF : ZMod p))) =
        a k * (2 * k + 1) ^ 2) →
      (∀ k, k < e → a k = 0) → a e ≠ 0 → b 0 = 1 →
      (∀ l, l < n + e → b (l + 1) * (((l : ZMod p) + 1) * (4 * (l : ZMod p) + (cI : ZMod p))) =
        b l * (2 * l + 1) ^ 2) →
      ∃ P : Polynomial (ZMod p),
        ∑ k ∈ Finset.range (n + e + 1), Polynomial.C (a k) * Polynomial.X ^ k =
          Polynomial.C (a e) * Polynomial.X ^ e * P ∧
        ∑ l ∈ Finset.range (n + e + 1), Polynomial.C (b l) * Polynomial.X ^ l =
          (1 - Polynomial.X) ^ e * P)
    (hS0 : ((S p : ℤ) : ZMod p) = 0)
    (M : Matrix (Fin 2) (Fin 2) ℚ_[p]) (hM : M = !![0, 81; 1, 1])
    (hchain : ∀ i j : Fin 2, ‖(((S p : ℤ) : ℚ_[p]) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) -
      (∑ k ∈ Finset.range (m + 1), ((p : ℚ_[p]) * Fs k) • M ^ k) *
      (∑ l ∈ Finset.range (m + 1), Is l • M ^ l)) i j‖ ≤ (p : ℝ)⁻¹ ^ 2) :
    (p : ℤ) ^ 2 ∣ S p := by
  classical
  have hpp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hinv1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hinvpos : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hinv2 : (p : ℝ)⁻¹ ^ 2 < 1 := by
    calc (p : ℝ)⁻¹ ^ 2 ≤ (p : ℝ)⁻¹ := by
          rw [sq]; exact mul_le_of_le_one_left hinvpos hinv1.le
      _ < 1 := hinv1
  have hem : e ≤ m := by omega
  have hFint : ∀ k ≤ m, ‖(p : ℚ_[p]) * Fs k‖ ≤ 1 := by
    intro k hk
    rcases lt_or_ge k e with h | h
    · exact (nF1 k h).trans hinv1.le
    · exact (nF2 k h hk).le
  have hliftA : ∀ k, ∃ y : ℤ_[p], k ≤ m → (y : ℚ_[p]) = (p : ℚ_[p]) * Fs k := by
    intro k
    by_cases hk : k ≤ m
    · exact ⟨⟨_, hFint k hk⟩, fun _ => rfl⟩
    · exact ⟨0, fun h => absurd h hk⟩
  have hliftB : ∀ k, ∃ y : ℤ_[p], k ≤ m → (y : ℚ_[p]) = Is k := by
    intro k
    by_cases hk : k ≤ m
    · exact ⟨⟨_, nI1 k hk⟩, fun _ => rfl⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose az haz using hliftA
  choose bz hbz using hliftB
  have hc2 : ((2 : ℤ_[p]) : ℚ_[p]) = 2 := map_ofNat (PadicInt.Coe.ringHom (p := p)) 2
  have hc4 : ((4 : ℤ_[p]) : ℚ_[p]) = 4 := map_ofNat (PadicInt.Coe.ringHom (p := p)) 4
  have hc81 : ((81 : ℤ_[p]) : ℚ_[p]) = 81 := map_ofNat (PadicInt.Coe.ringHom (p := p)) 81
  set ρ : ℤ_[p] →+* ZMod p := PadicInt.toZMod with hρ
  have hrecA : ∀ k, k < n + e → az (k + 1) * (((k : ℤ_[p]) + 1) * (4 * (k : ℤ_[p]) + (cF : ℤ_[p]))) =
      az k * (2 * k + 1) ^ 2 := by
    intro k hk
    apply Subtype.ext
    simp only [PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_natCast,
      PadicInt.coe_one, hc2, hc4]
    rw [haz (k + 1) (by omega), haz k (by omega)]
    linear_combination (p : ℚ_[p]) * hF k
  have hrecB : ∀ k, k < n + e → bz (k + 1) * (((k : ℤ_[p]) + 1) * (4 * (k : ℤ_[p]) + (cI : ℤ_[p]))) =
      bz k * (2 * k + 1) ^ 2 := by
    intro k hk
    apply Subtype.ext
    simp only [PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_natCast,
      PadicInt.coe_one, hc2, hc4]
    rw [hbz (k + 1) (by omega), hbz k (by omega)]
    exact hI k
  have ha : ∀ k, k < n + e → ρ (az (k + 1)) * (((k : ZMod p) + 1) * (4 * (k : ZMod p) + (cF : ZMod p))) =
      ρ (az k) * (2 * k + 1) ^ 2 := by
    intro k hk
    have := congrArg ρ (hrecA k hk)
    simpa only [map_mul, map_add, map_natCast, map_pow, map_ofNat, map_one] using this
  have hb : ∀ k, k < n + e → ρ (bz (k + 1)) * (((k : ZMod p) + 1) * (4 * (k : ZMod p) + (cI : ZMod p))) =
      ρ (bz k) * (2 * k + 1) ^ 2 := by
    intro k hk
    have := congrArg ρ (hrecB k hk)
    simpa only [map_mul, map_add, map_natCast, map_pow, map_ofNat, map_one] using this
  have hz : ∀ k, k < e → ρ (az k) = 0 := by
    intro k hk
    rw [hρ, t3as_toZMod_eq_zero, PadicInt.norm_def, haz k (by omega)]
    exact (nF1 k hk).trans_lt hinv1
  have hne : ρ (az e) ≠ 0 := by
    rw [hρ, Ne, t3as_toZMod_eq_zero, PadicInt.norm_def, haz e hem, nF2 e le_rfl hem]
    exact lt_irrefl 1
  have hb0 : ρ (bz 0) = 1 := by
    have : bz 0 = 1 := Subtype.ext (by rw [hbz 0 (by omega), hI0]; rfl)
    rw [this, map_one]
  obtain ⟨P, hPF, hPI⟩ := hfact (fun k => ρ (az k)) (fun k => ρ (bz k)) ha hz hne hb0 hb
  set Mz : Matrix (Fin 2) (Fin 2) ℤ_[p] := !![0, 81; 1, 1] with hMz
  set Fz := ∑ k ∈ range (m + 1), az k • Mz ^ k with hFz
  set Iz := ∑ l ∈ range (m + 1), bz l • Mz ^ l with hIz
  set κ : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom with hκ
  have hκv : ∀ x : ℤ_[p], κ x = (x : ℚ_[p]) := fun x => rfl
  have hMq : κ.mapMatrix Mz = M := by
    rw [hM]; ext i j; fin_cases i <;> fin_cases j <;> simp [hMz, RingHom.mapMatrix_apply, hκv, hc81]
  have hFq : κ.mapMatrix Fz = ∑ k ∈ range (m + 1), ((p : ℚ_[p]) * Fs k) • M ^ k := by
    rw [hFz, map_sum]
    apply sum_congr rfl
    intro k hk
    rw [t3as_smul_map, map_pow, hMq, hκv, haz k (by simp at hk; omega)]
  have hIq : κ.mapMatrix Iz = ∑ l ∈ range (m + 1), Is l • M ^ l := by
    rw [hIz, map_sum]
    apply sum_congr rfl
    intro k hk
    rw [t3as_smul_map, map_pow, hMq, hκv, hbz k (by simp at hk; omega)]
  have hSq : κ.mapMatrix (((S p : ℤ) : ℤ_[p]) • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) - Fz * Iz) =
      ((S p : ℤ) : ℚ_[p]) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) -
        (∑ k ∈ Finset.range (m + 1), ((p : ℚ_[p]) * Fs k) • M ^ k) *
        (∑ l ∈ Finset.range (m + 1), Is l • M ^ l) := by
    rw [map_sub, map_mul, t3as_smul_map, map_one, hFq, hIq, map_intCast]
  have hsmall : ∀ i j, ‖(((S p : ℤ) : ℤ_[p]) • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) - Fz * Iz) i j‖ ≤
      (p : ℝ)⁻¹ ^ 2 := by
    intro i j
    have := hchain i j
    rw [← hSq, RingHom.mapMatrix_apply, Matrix.map_apply, hκv] at this
    rwa [PadicInt.norm_def]
  set Mr : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 81; 1, 1] with hMr
  have hMr' : ρ.mapMatrix Mz = Mr := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hMz, hMr, RingHom.mapMatrix_apply, map_ofNat ρ 81]
  have hFr : ρ.mapMatrix Fz = Polynomial.aeval Mr
      (∑ k ∈ Finset.range (n + e + 1), Polynomial.C (ρ (az k)) * Polynomial.X ^ k) := by
    rw [hFz, ← hme, map_sum, map_sum]
    apply sum_congr rfl
    intro k _
    rw [t3as_smul_map, map_pow, hMr', map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hIr : ρ.mapMatrix Iz = Polynomial.aeval Mr
      (∑ l ∈ Finset.range (n + e + 1), Polynomial.C (ρ (bz l)) * Polynomial.X ^ l) := by
    rw [hIz, ← hme, map_sum, map_sum]
    apply sum_congr rfl
    intro k _
    rw [t3as_smul_map, map_pow, hMr', map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hzero : ρ.mapMatrix (((S p : ℤ) : ℤ_[p]) • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) - Fz * Iz) = 0 := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply, hρ, t3as_toZMod_eq_zero]
    exact (hsmall i j).trans_lt hinv2
  have hprodz : ρ.mapMatrix (Fz * Iz) = 0 := by
    have h1 := hzero
    have hS' : ρ ((S p : ℤ) : ℤ_[p]) = 0 := by rw [map_intCast]; exact hS0
    rw [map_sub, t3as_smul_map, map_one, hS', zero_smul, zero_sub, neg_eq_zero] at h1
    exact h1
  rw [map_mul, hFr, hIr, ← map_mul, hPF, hPI] at hprodz
  have hdiv := t3as_companion _ hprodz
  have hdiv' : (X ^ 2 - X - C 81 : (ZMod p)[X]) ∣ C (ρ (az e)) * X ^ e * (1 - X) ^ e * P ^ 2 := by
    have : C (ρ (az e)) * X ^ e * P * ((1 - X) ^ e * P) = C (ρ (az e)) * X ^ e * (1 - X) ^ e * P ^ 2 := by
      ring
    rwa [this] at hdiv
  have hQP := t3as_roots p hp7 hp13 (ρ (az e)) hne e P hdiv'
  have hP0 : Polynomial.aeval Mr P = 0 := by
    obtain ⟨q, hq⟩ := hQP
    rw [hq, map_mul, hMr, t3as_aeval_Q, zero_mul]
  have hF0 : ρ.mapMatrix Fz = 0 := by rw [hFr, hPF, map_mul, hP0, mul_zero]
  have hI0' : ρ.mapMatrix Iz = 0 := by rw [hIr, hPI, map_mul, hP0, mul_zero]
  have hFs : ∀ i j, ‖Fz i j‖ ≤ (p : ℝ)⁻¹ := by
    intro i j
    apply t3as_norm_le_inv
    rw [← t3as_toZMod_eq_zero]
    have := congrFun (congrFun hF0 i) j
    rwa [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply] at this
  have hIs : ∀ i j, ‖Iz i j‖ ≤ (p : ℝ)⁻¹ := by
    intro i j
    apply t3as_norm_le_inv
    rw [← t3as_toZMod_eq_zero]
    have := congrFun (congrFun hI0' i) j
    rwa [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply] at this
  have hFI : ‖(Fz * Iz) 0 0‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    refine (PadicInt.nonarchimedean _ _).trans (max_le ?_ ?_) <;> rw [norm_mul, sq] <;>
      exact mul_le_mul (hFs _ _) (hIs _ _) (norm_nonneg _) hinvpos
  have hS : ‖((S p : ℤ) : ℤ_[p])‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
    have e0 : ((S p : ℤ) : ℤ_[p]) = (((S p : ℤ) : ℤ_[p]) • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) - Fz * Iz) 0 0 +
        (Fz * Iz) 0 0 := by
      simp [Matrix.sub_apply, Matrix.smul_apply]
    rw [e0]
    exact (PadicInt.nonarchimedean _ _).trans (max_le (hsmall 0 0) hFI)
  have h2 : ‖((S p : ℤ) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-((2 : ℕ) : ℤ)) := by
    rwa [zpow_neg, zpow_natCast, ← inv_pow]
  exact_mod_cast PadicInt.norm_int_le_pow_iff_dvd.mp h2

lemma t3as_inert (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) (hj : jacobiSym p 13 = -jacobiSym (-1) p)
    (m : ℕ) (hm : p = 2 * m + 1) : p ≠ 13 ∧ (-13 : ZMod p) ^ m = -1 := by
  have hp13 : p ≠ 13 := by
    rintro rfl
    norm_num at hj
  refine ⟨hp13, ?_⟩
  have hodd : Odd p := ⟨m, hm⟩
  have hrec : jacobiSym ((13 : ℕ) : ℤ) p = jacobiSym (p : ℤ) 13 :=
    jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num) hodd
  have hsq : jacobiSym (-1) p ^ 2 = 1 := by
    apply jacobiSym.sq_one
    simp
  have hneg : jacobiSym (-13) p = -1 := by
    rw [show (-13 : ℤ) = -1 * 13 by norm_num, jacobiSym.mul_left]
    push_cast at hrec
    rw [hrec, hj]
    linear_combination -hsq
  have hl := legendreSym.eq_pow p (-13)
  rw [jacobiSym.legendreSym.to_jacobiSym, hneg, show p / 2 = m by omega] at hl
  push_cast at hl
  exact hl.symm

lemma t3as_seq (p : ℕ) [Fact p.Prime] (c : ℕ) (hc : 0 < c) : ∃ P : ℕ → ℚ_[p], P 0 = 1 ∧
    ∀ k : ℕ, P (k + 1) * (((k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + (c : ℚ_[p]))) = P k * (2 * k + 1) ^ 2 := by
  refine ⟨fun k => Nat.rec (1 : ℚ_[p])
    (fun k x => x * (2 * k + 1) ^ 2 / (((k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + (c : ℚ_[p])))) k, rfl,
    fun k => ?_⟩
  dsimp only
  rw [div_mul_cancel₀]
  have : (((k + 1) * (4 * k + c) : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  push_cast at this
  exact this

theorem t3as_big (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hp13 : p ≠ 13) (m : ℕ) (hm : p = 2 * m + 1)
    (hinert : (-13 : ZMod p) ^ m = -1) : (p : ℤ) ^ 2 ∣ S p := by
  obtain ⟨U, hU0, hU⟩ : ∃ U : ℕ → ℚ_[p], U 0 = 1 ∧ ∀ j : ℕ,
      U (j + 1) * (((j : ℚ_[p]) + 1) * (4 * j + 3) * (4 * j + 5)) = U j * (2 * (2 * j + 1) ^ 3) := by
    refine ⟨fun j => Nat.rec (1 : ℚ_[p])
      (fun j x => x * (2 * (2 * j + 1) ^ 3) / (((j : ℚ_[p]) + 1) * (4 * j + 3) * (4 * j + 5))) j, rfl,
      fun j => ?_⟩
    dsimp only
    rw [div_mul_cancel₀]
    have : (((j + 1) * (4 * j + 3) * (4 * j + 5) : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    push_cast at this
    exact this
  obtain ⟨A, hA0, hA'⟩ := t3as_seq p 5 (by norm_num)
  obtain ⟨B, hB0, hB'⟩ := t3as_seq p 3 (by norm_num)
  have hA : ∀ k : ℕ, A (k + 1) * (((k : ℚ_[p]) + 1) * (4 * k + 5)) = A k * (2 * k + 1) ^ 2 := by
    intro k; have := hA' k; push_cast at this; exact this
  have hB : ∀ k : ℕ, B (k + 1) * (((k : ℚ_[p]) + 1) * (4 * k + 3)) = B k * (2 * k + 1) ^ 2 := by
    intro k; have := hB' k; push_cast at this; exact this
  have hbailey := t3ba_bailey U A B hU0 hU hA0 hA hB0 hB
  have hstep1 := t3nm_step1 p hp7 m hm U hU0 hU
  have hUb := (t3nm_U p hp7 m hm U hU0 hU).1
  have hAB := t3nm_AB p hp7 m hm A B hA0 hA hB0 hB
  have hch := t3ch_chain p hp7 m hm U A B hstep1 hUb hAB hbailey _ rfl
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (13 : AlgebraicClosure (ZMod p)) (by norm_num : 0 < 2)
  have hinK : (-13 : AlgebraicClosure (ZMod p)) ^ m = -1 := by
    have := congrArg (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) hinert
    rw [map_pow, map_neg, map_neg, map_one, map_ofNat] at this
    exact this
  have hH := t3ca_hasse_zero p hp7 hp13 m hm hinK s hs
    (fun a0 c N D hc hD hW hid => t3cb_cartier p hp7 m hm a0 c hc N D hD hW hid)
  have hS6 := t3s6_modp p hp7 hp13 m hm U hU0 hU hstep1
  have hS6' := t3s6_hasse p hp7 hp13 m hm s hs t3es_sun
  rw [← hS6, hH] at hS6'
  have hS0 : ((S p : ℤ) : ZMod p) = 0 := by
    have : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((S p : ℤ) : ZMod p) = 0 := by
      rw [hS6']; ring
    exact (map_eq_zero_iff _ (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective).mp this
  rcases Nat.even_or_odd m with ⟨n, hn⟩ | ⟨n, hn⟩
  · have hp : p = 4 * n + 1 := by omega
    have nF := t3nm_F p hp7 m hm 5 (n - 1) (by norm_num) (by omega) A hA0 hA'
    have nI := t3nm_I p hp7 m hm 3 (3 * n) (by norm_num) (by omega) B hB0 hB'
    refine t3as_final p hp7 hp13 m n n 5 3 hm (by omega) A B hA' hB0 hB' ?_ ?_ nI.1 ?_ hS0 _ rfl hch
    · intro k hk; exact nF.1 k (by omega)
    · intro k hk1 hk2; exact nF.2.1 k (by omega) hk2
    · intro a b ha hz hne hb0 hb
      exact t3fa_factor p hp7 n n 5 (Or.inl ⟨hp, rfl, rfl⟩) (fun n e => t3es_euler (F := ZMod p) n e)
        a b ha hz hne hb0 hb
  · have hp : p = 4 * n + 3 := by omega
    have nF := t3nm_F p hp7 m hm 3 n (by norm_num) (by omega) B hB0 hB'
    have nI := t3nm_I p hp7 m hm 5 (3 * n + 1) (by norm_num) (by omega) A hA0 hA'
    have hswap : (∑ k ∈ Finset.range (m + 1), ((p : ℚ_[p]) * B k) • (!![0, 81; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ_[p]) ^ k) *
        (∑ l ∈ Finset.range (m + 1), A l • (!![0, 81; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ_[p]) ^ l) =
        (∑ k ∈ Finset.range (m + 1), ((p : ℚ_[p]) * A k) • (!![0, 81; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ_[p]) ^ k) *
        (∑ l ∈ Finset.range (m + 1), B l • (!![0, 81; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ_[p]) ^ l) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro l _
      rw [smul_mul_smul, smul_mul_smul, ← pow_add, ← pow_add, add_comm l k]
      congr 1; ring
    refine t3as_final p hp7 hp13 m n (n + 1) 3 5 hm (by omega) B A hB' hA0 hA' ?_ ?_ nI.1 ?_ hS0 _ rfl
      (by rw [hswap]; exact hch)
    · intro k hk; exact nF.1 k (by omega)
    · intro k hk1 hk2; exact nF.2.1 k (by omega) hk2
    · intro a b ha hz hne hb0 hb
      exact t3fa_factor p hp7 n (n + 1) 3 (Or.inr ⟨hp, rfl, rfl⟩) (fun n e => t3es_euler (F := ZMod p) n e)
        a b ha hz hne hb0 hb

lemma t3as_S5 : (5 : ℤ) ^ 2 ∣ S 5 := by
  have hS : S 5 = 3719525 := by
    unfold S a
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
  rw [hS]; norm_num

/-- Part 3 of the statement. -/
theorem part3 : ∀ p : ℕ, p.Prime → 3 < p → jacobiSym p 13 = -jacobiSym (-1) p →
    S p ≡ 0 [ZMOD (p : ℤ) ^ 2] := by
  intro p hpp hp3 hj
  rw [Int.modEq_zero_iff_dvd]
  by_cases h5 : p = 5
  · subst h5
    exact_mod_cast t3as_S5
  obtain ⟨m, hm⟩ := hpp.odd_of_ne_two (by omega)
  have := Fact.mk hpp
  have hp7 : 7 ≤ p := by omega
  obtain ⟨hp13, hinert⟩ := t3as_inert p hp3 hj m hm
  exact t3as_big p hp7 hp13 m hm hinert

end t3as

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → jacobiSym p 13 = 1 → jacobiSym (-1) p = 1 →
    ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 13 * y ^ 2 → S p ≡ 4 * x ^ 2 - 2 * p [ZMOD (p : ℤ) ^ 2]

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → jacobiSym p 13 = -1 → jacobiSym (-1) p = -1 →
    ∀ x y : ℤ, 2 * (p : ℤ) = x ^ 2 + 13 * y ^ 2 → S p ≡ 2 * x ^ 2 - 2 * p [ZMOD (p : ℤ) ^ 2]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a179536.main := by
  intro h1 h2
  exact ⟨h1, h2, part3, part4 h3_holds, part5⟩

end OMA.R_oeis_a179536_R1
