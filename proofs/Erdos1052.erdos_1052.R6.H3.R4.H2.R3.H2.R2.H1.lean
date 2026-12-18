import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R3_H2_R2

/-!
# Odd-Prime Count Bounded by Twice the Cofactor's Prime Multiplicity

For a unitary perfect number `n` with even positive `a = padicValNat 2 n`,
the identity `∏ p ∈ n.primeFactors, (1 + p ^ v_p(n)) = 2 * n` cancels `2 ^ a + 1`
to give `∏ p ∈ n.primeFactors.erase 2, (1 + p ^ v_p(n)) = 2 ^ (a + 1) * q`,
where `q = (n / 2 ^ a) / (2 ^ a + 1)`. Every odd prime `p ∣ n` not dividing `q`
must divide `2 ^ a + 1 = (2 ^ (a / 2)) ^ 2 + 1`, forcing `p ≡ 1 (mod 4)` and
`(1 + p ^ v_p(n)) % 4 = 2` with `1 + p ^ v_p(n) ≥ 6`, so each such `1 + p ^ v_p(n)`
contributes at least one odd prime factor (counted with multiplicity) to `q`.
-/

-- Credit: @longvvy

open scoped BigOperators

private def oddOmega (m : ℕ) : ℕ :=
  (m.primeFactorsList.filter (fun p => decide (p ≠ 2))).length

private lemma oddOmega_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    oddOmega (x * y) = oddOmega x + oddOmega y := by
  dsimp [oddOmega]
  have hperm := (Nat.perm_primeFactorsList_mul hx hy).filter (fun p => decide (p ≠ 2))
  rw [hperm.length_eq, List.filter_append, List.length_append]

private lemma oddOmega_prod {T : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ x ∈ T, f x ≠ 0) :
    oddOmega (∏ x ∈ T, f x) = ∑ x ∈ T, oddOmega (f x) := by
  classical
  induction T using Finset.induction with
  | empty =>
      simp [oddOmega]
  | @insert a s ha ih =>
      have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
      have hs0 : ∏ x ∈ s, f x ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun x hx => hf x (Finset.mem_insert_of_mem hx)
      rw [Finset.prod_insert ha, Finset.sum_insert ha, oddOmega_mul ha0 hs0,
        ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

private lemma oddOmega_two_pow (k : ℕ) : oddOmega (2 ^ k) = 0 := by
  induction k with
  | zero => simp [oddOmega]
  | succ k ih =>
      have h2 : oddOmega 2 = 0 := by
        simp [oddOmega, Nat.primeFactorsList_prime Nat.prime_two]
      rw [pow_succ, oddOmega_mul (by positivity) (by decide), ih, h2]

private lemma one_le_oddOmega_of_mod4_eq_two {m : ℕ} (hm : 6 ≤ m) (hmod : m % 4 = 2) :
    1 ≤ oddOmega m := by
  have hm0 : m ≠ 0 := by omega
  by_contra hlt
  have hzero : oddOmega m = 0 := by omega
  have hnil : m.primeFactorsList.filter (fun p => decide (p ≠ 2)) = [] :=
    List.length_eq_zero_iff.mp hzero
  have hall2 : ∀ p ∈ m.primeFactorsList, p = 2 := by
    intro p hp
    by_contra hp2
    have hmem : p ∈ m.primeFactorsList.filter (fun q => decide (q ≠ 2)) :=
      List.mem_filter.mpr ⟨hp, decide_eq_true hp2⟩
    rw [hnil] at hmem
    simp at hmem
  have hm_eq : m = 2 ^ m.primeFactorsList.length := by
    calc m = m.primeFactorsList.prod := (Nat.prod_primeFactorsList hm0).symm
      _ = (List.replicate m.primeFactorsList.length 2).prod := by
          congr 1
          exact List.eq_replicate_iff.mpr ⟨rfl, hall2⟩
      _ = 2 ^ m.primeFactorsList.length := by simp
  have hlen2 : 2 ≤ m.primeFactorsList.length := by
    by_contra hlt2
    have : m.primeFactorsList.length ≤ 1 := by omega
    have hle2 : 2 ^ m.primeFactorsList.length ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) this
    omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hlen2
  have h4dvd : 4 ∣ m := by
    rw [hm_eq, ht, pow_add]
    exact dvd_mul_left (2 ^ 2) _
  omega

private lemma mod_four_eq_one_of_dvd_sq_add_one {p x : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hdvd : p ∣ x ^ 2 + 1) : p % 4 = 1 := by
  have hodd : p % 2 = 1 := by
    have := hp.eq_two_or_odd
    omega
  by_contra hne1
  have hmod4 : p % 4 = 3 := by omega
  let : Fact p.Prime := ⟨hp⟩
  have hxp_ne : (x : ZMod p) ≠ 0 := by
    intro hx0
    have hpx : p ∣ x := (ZMod.natCast_eq_zero_iff x p).mp hx0
    have hpx2 : p ∣ x ^ 2 := dvd_pow hpx (by decide : 2 ≠ 0)
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right hpx2).mpr hdvd)
  have hxsq : (x : ZMod p) ^ 2 = -1 := by
    have hz : ((x ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hflt : (x : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hxp_ne
  have hdiv2 : p - 1 = 2 * ((p - 1) / 2) := by omega
  have hodd_half : Odd ((p - 1) / 2) := by
    rw [Nat.odd_iff]
    omega
  rw [hdiv2, pow_mul, hxsq, hodd_half.neg_one_pow] at hflt
  have h2z : (2 : ZMod p) = 0 := by
    have : (1 : ZMod p) + 1 = (-1 : ZMod p) + 1 := congrArg (· + 1) hflt.symm
    simpa [one_add_one_eq_two] using this
  have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
  exact hp2 (((Nat.dvd_prime Nat.prime_two).mp h2dvd).resolve_left hp.ne_one)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R3_H2_R2.H1 := by
  intro n hn a q heven ha_pos
  set M := 2 ^ a + 1
  have hn0 : n ≠ 0 := hn.2.ne'
  have hfact_eq : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have ha1 : 1 ≤ a := ha_pos
  have h2in : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfact_eq]
    omega
  have hseed : M ∣ n / 2 ^ a := (OMA.R_Erdos1052_erdos_1052_R6_H3_R4.upc_two_seed hn ha1).1
  have h2pow_dvd : 2 ^ a ∣ n := by
    rw [← hfact_eq]
    exact Nat.ordProj_dvd n 2
  have hn_split : n = 2 ^ a * (M * q) := by
    have h1 : n = 2 ^ a * (n / 2 ^ a) := (Nat.mul_div_cancel' h2pow_dvd).symm
    have h2 : n / 2 ^ a = M * q := (Nat.mul_div_cancel' hseed).symm
    rw [h1, h2]
  have hq0 : q ≠ 0 := by
    intro hqz
    rw [hqz, mul_zero, mul_zero] at hn_split
    exact hn0 hn_split
  have hMpos : 0 < M := Nat.succ_pos _
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R6_H3_R4.upc_formula hn
  rw [← Finset.mul_prod_erase n.primeFactors _ h2in, hfact_eq, add_comm 1 (2 ^ a)] at hbal
  have hprod_odd : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 ^ (a + 1) * q := by
    have h2n : 2 * n = M * (2 ^ (a + 1) * q) := by
      calc 2 * n = 2 * (2 ^ a * (M * q)) := by rw [← hn_split]
        _ = M * (2 ^ (a + 1) * q) := by rw [pow_succ']; ring
    rw [h2n] at hbal
    exact Nat.eq_of_mul_eq_mul_left hMpos hbal
  let S := n.primeFactors.erase 2
  let Sq := S.filter (fun p => p ∣ q)
  let SM := S.filter (fun p => ¬ p ∣ q)
  have hcard_split : S.card = Sq.card + SM.card :=
    (Finset.card_filter_add_card_filter_not (s := S) (fun p => p ∣ q)).symm
  have hSq_le : Sq.card ≤ q.primeFactorsList.length := by
    have hsub : Sq ⊆ q.primeFactorsList.toFinset := by
      intro p hp
      obtain ⟨hpS, hpdvd⟩ := Finset.mem_filter.mp hp
      have hpP := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hpS).2
      exact List.mem_toFinset.mpr ((Nat.mem_primeFactorsList hq0).mpr ⟨hpP, hpdvd⟩)
    calc Sq.card ≤ q.primeFactorsList.toFinset.card := Finset.card_le_card hsub
      _ ≤ q.primeFactorsList.length := List.toFinset_card_le q.primeFactorsList
  have hSM_le : SM.card ≤ q.primeFactorsList.length := by
    obtain ⟨k, hk⟩ := heven
    have hMsq : M = (2 ^ k) ^ 2 + 1 := by
      change 2 ^ a + 1 = (2 ^ k) ^ 2 + 1
      rw [hk, ← two_mul, mul_comm 2 k, pow_mul, pow_two]
    have hodd_each : ∀ p ∈ SM, 1 ≤ oddOmega (1 + p ^ n.factorization p) := by
      intro p hp
      obtain ⟨hpS, hpnotq⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp2, hpmem⟩ := Finset.mem_erase.mp hpS
      have hpP : p.Prime := Nat.prime_of_mem_primeFactors hpmem
      have hpdvd_n : p ∣ n := Nat.dvd_of_mem_primeFactors hpmem
      rw [hn_split] at hpdvd_n
      have hp_not_2a : ¬ p ∣ 2 ^ a := fun hd =>
        hp2 (((Nat.dvd_prime Nat.prime_two).mp (hpP.dvd_of_dvd_pow hd)).resolve_left hpP.ne_one)
      have hpdvd_Mq : p ∣ M * q := (hpP.dvd_mul.mp hpdvd_n).resolve_left hp_not_2a
      have hpdvd_M : p ∣ M := (hpP.dvd_mul.mp hpdvd_Mq).resolve_right hpnotq
      rw [hMsq] at hpdvd_M
      have hmod4 : p % 4 = 1 := mod_four_eq_one_of_dvd_sq_add_one hpP hp2 hpdvd_M
      have hp5 : 5 ≤ p := by
        have := hpP.two_le
        omega
      have he1 : 1 ≤ n.factorization p :=
        (hpP.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hpmem)
      have hpe_ge5 : 5 ≤ p ^ n.factorization p := by
        calc 5 ≤ p := hp5
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpP.pos he1
      have hpe_mod4 : p ^ n.factorization p % 4 = 1 := by
        rw [Nat.pow_mod, hmod4, one_pow]
        decide
      exact one_le_oddOmega_of_mod4_eq_two (by omega) (by omega)
    have homega_S : oddOmega (∏ p ∈ S, (1 + p ^ n.factorization p)) =
        ∑ p ∈ S, oddOmega (1 + p ^ n.factorization p) :=
      oddOmega_prod (fun _ _ => by positivity)
    have homega_rhs : oddOmega (2 ^ (a + 1) * q) = oddOmega q := by
      rw [oddOmega_mul (by positivity) hq0, oddOmega_two_pow, zero_add]
    have homega_q_le : oddOmega q ≤ q.primeFactorsList.length := by
      dsimp [oddOmega]
      exact List.length_filter_le _ _
    have hsum_ge : SM.card ≤ ∑ p ∈ S, oddOmega (1 + p ^ n.factorization p) := by
      calc SM.card = ∑ _p ∈ SM, 1 := by simp
        _ ≤ ∑ p ∈ SM, oddOmega (1 + p ^ n.factorization p) := Finset.sum_le_sum hodd_each
        _ ≤ ∑ p ∈ S, oddOmega (1 + p ^ n.factorization p) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    rw [hprod_odd, homega_rhs] at homega_S
    omega
  calc (n.primeFactors.erase 2).card = Sq.card + SM.card := hcard_split
    _ ≤ q.primeFactorsList.length + q.primeFactorsList.length :=
        Nat.add_le_add hSq_le hSM_le
    _ = 2 * q.primeFactorsList.length := by ring
