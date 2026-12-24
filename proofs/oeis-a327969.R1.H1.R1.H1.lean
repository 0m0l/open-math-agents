-- Credit: @GusEllerm
import OMAReductions.R_oeis_a327969_R1_H1_R1

namespace OMA.P_oeis_a327969_R1_H1_R1_H1

open OMA.S_oeis_a327969 Finset

private lemma nth_prime_pos (i : ℕ) : 0 < Nat.nth Nat.Prime i :=
  (Nat.prime_nth_prime i).pos

private lemma nth_prime_two_le (i : ℕ) : 2 ≤ Nat.nth Nat.Prime i :=
  (Nat.prime_nth_prime i).two_le

private lemma nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma expAux_pos : ∀ fuel s u : ℕ, 0 < expAux fuel s u
  | 0, _, _ => by simp [expAux]
  | fuel + 1, s, u =>
    Nat.mul_pos (pow_pos (nth_prime_pos s) _) (expAux_pos fuel (s + 1) (u / Nat.nth Nat.Prime s))

/-- Every prime dividing `expAux fuel s u` is at least `Nat.nth Nat.Prime s`. -/
private lemma expAux_not_dvd_of_lt :
    ∀ (fuel s u i : ℕ), i < s → ¬ Nat.nth Nat.Prime i ∣ expAux fuel s u
  | 0, _, _, i, _ => by
    simp only [expAux]
    intro hdvd
    exact (Nat.prime_nth_prime i).ne_one (Nat.dvd_one.mp hdvd)
  | fuel + 1, s, u, i, his => by
    simp only [expAux]
    intro hdvd
    have hi : (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime i
    rcases hi.dvd_mul.mp hdvd with hpow | hrest
    · have hd : Nat.nth Nat.Prime i ∣ Nat.nth Nat.Prime s := hi.dvd_of_dvd_pow hpow
      have heq : Nat.nth Nat.Prime i = Nat.nth Nat.Prime s :=
        ((Nat.prime_nth_prime s).dvd_iff_eq hi.ne_one).mp hd |>.symm
      exact absurd heq (ne_of_lt (nth_prime_strictMono his))
    · exact expAux_not_dvd_of_lt fuel (s + 1) (u / Nat.nth Nat.Prime s) i (by omega) hrest

/-- If `expAux fuel s u = 1` and `u < fuel`, then `u = 0`. -/
private lemma expAux_eq_one_imp_zero :
    ∀ (fuel s u : ℕ), u < fuel → expAux fuel s u = 1 → u = 0
  | 0, _, _, hlt, _ => by omega
  | fuel + 1, s, u, hlt, heq => by
    simp only [expAux] at heq
    have hfac := mul_eq_one.mp heq
    have hp2 : 2 ≤ Nat.nth Nat.Prime s := nth_prime_two_le s
    have hmod0 : u % Nat.nth Nat.Prime s = 0 := by
      by_contra hne
      have hge : 2 ≤ Nat.nth Nat.Prime s ^ (u % Nat.nth Nat.Prime s) :=
        le_trans hp2 (Nat.le_self_pow hne _)
      omega
    by_cases hu0 : u = 0
    · exact hu0
    · have hdiv_lt' : u / Nat.nth Nat.Prime s < fuel := by
        have hlt_u : u / Nat.nth Nat.Prime s < u := Nat.div_lt_self (by omega) hp2
        omega
      have hdiv0 : u / Nat.nth Nat.Prime s = 0 :=
        expAux_eq_one_imp_zero fuel (s + 1) (u / Nat.nth Nat.Prime s) hdiv_lt' hfac.2
      have := Nat.div_add_mod u (Nat.nth Nat.Prime s)
      rw [hdiv0, hmod0] at this
      omega

/-- Core digit-recovery induction on `k`. -/
private lemma expAux_eq_prod_imp :
    ∀ (k fuel s u : ℕ), u < fuel →
      expAux fuel s u = ∏ i ∈ range k, Nat.nth Nat.Prime (s + i) →
      u = ∑ i ∈ range k, ∏ j ∈ range i, Nat.nth Nat.Prime (s + j) := by
  intro k
  induction k with
  | zero =>
    intro fuel s u hlt heq
    simp only [range_zero, prod_empty, sum_empty] at heq ⊢
    exact expAux_eq_one_imp_zero fuel s u hlt heq
  | succ k ih =>
    intro fuel s u hlt heq
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hp_prime : (Nat.nth Nat.Prime s).Prime := Nat.prime_nth_prime s
      have hp2 : 2 ≤ Nat.nth Nat.Prime s := hp_prime.two_le
      have hprod_split :
          (∏ i ∈ range (k + 1), Nat.nth Nat.Prime (s + i)) =
            Nat.nth Nat.Prime s * ∏ i ∈ range k, Nat.nth Nat.Prime (s + 1 + i) := by
        rw [Finset.prod_range_succ']
        simp only [Nat.add_zero]
        rw [mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 1; omega
      simp only [expAux] at heq
      rw [hprod_split] at heq
      -- Neither trailing product is divisible by p_s
      have hnot_dvd_lhs : ¬ Nat.nth Nat.Prime s ∣ expAux fuel' (s + 1) (u / Nat.nth Nat.Prime s) :=
        expAux_not_dvd_of_lt fuel' (s + 1) (u / Nat.nth Nat.Prime s) s (Nat.lt_succ_self s)
      have hnot_dvd_rhs : ¬ Nat.nth Nat.Prime s ∣ ∏ i ∈ range k, Nat.nth Nat.Prime (s + 1 + i) := by
        intro hdvd
        obtain ⟨i, -, hpi⟩ := (Prime.dvd_finsetProd_iff hp_prime.prime _).mp hdvd
        have hpeq : Nat.nth Nat.Prime s = Nat.nth Nat.Prime (s + 1 + i) :=
          ((Nat.prime_nth_prime (s + 1 + i)).dvd_iff_eq hp_prime.ne_one).mp hpi |>.symm
        exact absurd hpeq (ne_of_lt (nth_prime_strictMono (by omega)))
      -- Compare p_s-adic valuations of both sides to get u % p_s = 1
      have hmod1 : u % Nat.nth Nat.Prime s = 1 := by
        have hpos_rhs : ∏ i ∈ range k, Nat.nth Nat.Prime (s + 1 + i) ≠ 0 :=
          ne_of_gt (Finset.prod_pos fun i _ => nth_prime_pos _)
        have hpos_lhs : expAux fuel' (s + 1) (u / Nat.nth Nat.Prime s) ≠ 0 :=
          ne_of_gt (expAux_pos _ _ _)
        have hv := congrArg (fun m => m.factorization (Nat.nth Nat.Prime s)) heq
        rw [Nat.factorization_mul (pow_ne_zero _ hp_prime.ne_zero) hpos_lhs,
          Nat.factorization_mul hp_prime.ne_zero hpos_rhs,
          Finsupp.add_apply, Finsupp.add_apply,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          hp_prime.factorization_self, mul_one,
          Nat.factorization_eq_zero_of_not_dvd hnot_dvd_lhs,
          Nat.factorization_eq_zero_of_not_dvd hnot_dvd_rhs,
          add_zero, add_zero] at hv
        exact hv
      -- Cancel p_s from both sides
      rw [hmod1, pow_one] at heq
      have hrest : expAux fuel' (s + 1) (u / Nat.nth Nat.Prime s) =
          ∏ i ∈ range k, Nat.nth Nat.Prime (s + 1 + i) :=
        Nat.eq_of_mul_eq_mul_left hp_prime.pos heq
      -- Bound u / p_s < fuel'
      have hu_pos : 0 < u := by
        by_contra h0
        have : u = 0 := by omega
        subst this
        simp at hmod1
      have hdiv_lt : u / Nat.nth Nat.Prime s < fuel' := by
        have h1 : u / Nat.nth Nat.Prime s < u := Nat.div_lt_self hu_pos hp2
        omega
      -- Apply IH
      have hdiv_eq := ih fuel' (s + 1) (u / Nat.nth Nat.Prime s) hdiv_lt hrest
      -- Reassemble u = 1 + p_s * (u / p_s)
      have hsum_split :
          (∑ i ∈ range (k + 1), ∏ j ∈ range i, Nat.nth Nat.Prime (s + j)) =
            1 + Nat.nth Nat.Prime s * ∑ i ∈ range k, ∏ j ∈ range i, Nat.nth Nat.Prime (s + 1 + j) := by
        rw [Finset.sum_range_succ']
        simp only [range_zero, prod_empty]
        rw [add_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.prod_range_succ']
        simp only [Nat.add_zero]
        rw [mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        congr 1; omega
      have hdivmod := Nat.div_add_mod u (Nat.nth Nat.Prime s)
      rw [hsum_split, ← hdiv_eq]
      omega

private lemma H1_proof : OMA.R_oeis_a327969_R1_H1_R1.H1 := by
  intro u k _ heq
  have h := expAux_eq_prod_imp k (u + 1) 0 u (Nat.lt_succ_self u) (by simpa [expf] using heq)
  simpa using h

end OMA.P_oeis_a327969_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a327969_R1_H1_R1.H1 :=
  OMA.P_oeis_a327969_R1_H1_R1_H1.H1_proof
