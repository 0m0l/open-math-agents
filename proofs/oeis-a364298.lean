import OMAStatements.S_oeis_a364298
open Finset renaming induction_on → 𝔂
open Fintype renaming sum_equiv → 𝓬
open Int renaming cast_natCast → 𝒪,cast_mul → 𝒰,cast_sum → 𝒾,cast_pow → 𝓂,cast_sub → 𝓑,cast_zero → 𝓛,cast_one → 𝓱,cast_neg → 𝓲,castRingHom → 𝓹,natCast_modEq_iff → 𝔅,toNat_of_nonneg → 𝔍,modEq_iff_dvd → 𝔐
open Nat renaming choose → 𝒜,choose_mul_factorial_mul_factorial → 𝒞,sub_add_cancel → 𝒢,le_of_dvd → 𝒦,mul_div_cancel → 𝒩,mul_le_mul_right → 𝒯,factorial_pos → 𝒱,factorial_succ → 𝒲,add_sub_cancel' → 𝒳,coprime_comm → 𝒴,div_mul_cancel → 𝒵,add_mul → 𝒷,cast_pow → 𝒸,coprime_one_left → 𝒹,dvd_add_right → 𝒽,mul_pos → 𝓀,factorial_ne_zero → 𝓁,mul_right_cancel → 𝓅,cast_mul → 𝓇,not_dvd_of_pos_of_lt → 𝓈,cast_zero → 𝓉,eq_of_mul_eq_mul_right → 𝓊,mul_left_cancel → 𝓋,div_add_mod → 𝓌,choose_eq_zero_of_lt → 𝓍,choose_symm → 𝓎,lt_of_mul_lt_mul_right → 𝓏,add_one_mul_choose_eq → 𝓐,cast_ne_zero → 𝓒,cast_prod → 𝓓,add_sub_cancel → 𝓖,sub_self → 𝓘,dvd_factorial → 𝓙,le_mul_of_pos_left → 𝓚,dvd_sub → 𝓜,pow_le_pow_left → 𝓠,mul_div_cancel' → 𝓢,cast_sum → 𝓥,cast_add → 𝓦,sub_mul → 𝓧,pow_le_pow_right → 𝓨,div_lt_of_lt_mul → 𝓩,mul_le_mul_left → 𝓪,lt_two_pow_self → 𝓫,sub_zero → 𝓭,cast_sub → 𝓮,cast_one → 𝓯,card_Icc → 𝓰,succ_ne_zero → 𝓳,mod_eq_of_lt → 𝓴,div_eq_of_lt → 𝓵,div_pos → 𝓶,mul_add_mod → 𝓷,mul_add_div → 𝓸,mul_lt_mul_of_pos_right → 𝓼,mod_lt → 𝓽,le_of_mul_le_mul_right → 𝓾,choose_succ_right_eq → 𝓿,succ_pos → 𝔀,dvd_of_mod_eq_zero → 𝔁,choose_zero_right → 𝔄,zero_le → 𝔇,dvd_one → 𝔈,div_le_div_right → 𝔉,add_left_comm → 𝔎,add_choose_eq → 𝔏,choose_pos → 𝔑,add_le_add → 𝔒,add_assoc → 𝔓,min_zero → 𝔔,add_comm → 𝔖,sub_sub → 𝔗,odd_iff → 𝔘,dvd_gcd → 𝔙,dvd_add → 𝔚,ModEq → 𝔜
open Nat.Coprime renaming prod_left → 𝒿,mul_left → 𝓻
open Polynomial renaming coeff_map → 𝒶,sum_comp → 𝔞,prod_comp → 𝔟,map_sum → 𝔡,map_pow → 𝔢,map_monomial → 𝔣,induction_on' → 𝔤,coe_pow → 𝔥,aeval_monomial → 𝔦
open ZMod renaming intCast_zmod_eq_zero_iff_dvd → 𝒥,natCast_eq_zero_iff → 𝒬,natCast_zmod_val → 𝒻,isUnit_iff_coprime → 𝓃,val_natCast_of_lt → 𝓆,mul_inv_of_unit → 𝓔,natCast_self → 𝓗,castHom → 𝓣,natCast_eq_natCast_iff → 𝓺,val → 𝔃,card_units → 𝔧


-- Problem: A364298: Square array read by ascending antidiagonals: T(n,k) = [x^k] 1/(1 + x) * Legendre_P(k, (1 - x)/(1 + x))^(-n) for n >= 1, k >= 0.
-- Upstream: formal-conjectures statements/oeis-a364298.lean:0 (declaration OMA.S_oeis_a364298.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Jacobsthal and the nonnegative rows are adapted from oeis-a364299.lean.
open scoped BigOperators
open Finset Polynomial

namespace OMA_A364298_Jacobsthal

private def PDiv (p k : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), Nat.Coprime b p ∧ q = (a : ℚ) * (p : ℚ) ^ k / (b : ℚ)

private lemma PDiv.zero (p k : ℕ) : PDiv p k 0 :=
  ⟨0, 1, 𝒹                    p, by simp⟩

private lemma PDiv.intCast (p : ℕ) (a : ℤ) : PDiv p 0 (a : ℚ) :=
  ⟨a, 1, 𝒹                    p, by simp⟩
private lemma PDiv.natCast (p n : ℕ) : PDiv p 0 (n : ℚ) :=
  ⟨(n : ℤ), 1, 𝒹                    p, by simp⟩

private lemma PDiv.natCast_pow_dvd {p k n : ℕ} (hd : p ^ k ∣ n) : PDiv p k (n : ℚ) := by
  rcases hd with ⟨t, rfl⟩
  exact ⟨(t : ℤ), 1, 𝒹                    p, by push_cast; ring⟩

private lemma PDiv.intCast_pow_dvd {p k : ℕ} {n : ℤ} (hd : (p : ℤ) ^ k ∣ n) : PDiv p k (n : ℚ) := by
  rcases hd with ⟨t, rfl⟩
  exact ⟨t, 1, 𝒹                    p, by push_cast; ring⟩
private lemma PDiv.mono {p k₁ k₂ : ℕ} {q : ℚ} (h : PDiv p k₂ q) (hle : k₁ ≤ k₂) : PDiv p k₁ q := by
  rcases h with ⟨a, b, hcop, hq⟩
  refine ⟨a * (p : ℤ) ^ (k₂ - k₁), b, hcop, ?_⟩
  rw [hq]
  have hp : (p : ℚ) ^ k₂ = (p : ℚ) ^ (k₂ - k₁) * (p : ℚ) ^ k₁ := by
    rw [← pow_add, 𝒢                  hle]
  rw [hp]
  push_cast
  ring

private lemma PDiv.neg {p k : ℕ} {q : ℚ} (h : PDiv p k q) : PDiv p k (-q) := by
  rcases h with ⟨a, b, hcop, hq⟩
  exact ⟨-a, b, hcop, by rw [hq]; push_cast; ring⟩
private lemma PDiv.add {p k : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PDiv p k q₁) (h₂ : PDiv p k q₂) : PDiv p k (q₁ + q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, hq₁⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, hq₂⟩
  have hb₁0 : (b₁ : ℚ) ≠ 0 := by
    intro h0; have : b₁ = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb₁)
  have hb₂0 : (b₂ : ℚ) ≠ 0 := by
    intro h0; have : b₂ = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb₂)
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
  rw [hq₁, hq₂]
  push_cast
  field_simp [hb₁0, hb₂0]
private lemma PDiv.sub {p k : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PDiv p k q₁) (h₂ : PDiv p k q₂) : PDiv p k (q₁ - q₂) := by
  rw [sub_eq_add_neg]; exact h₁.add hp h₂.neg

private lemma PDiv.mul {p k₁ k₂ : ℕ} {q₁ q₂ : ℚ}
    (h₁ : PDiv p k₁ q₁) (h₂ : PDiv p k₂ q₂) : PDiv p (k₁ + k₂) (q₁ * q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, hq₁⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, hq₂⟩
  refine ⟨a₁ * a₂, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
  rw [hq₁, hq₂, pow_add]
  push_cast
  ring
private lemma PDiv.pow {p k : ℕ} {q : ℚ} (h : PDiv p k q) (m : ℕ) :
    PDiv p (k * m) (q ^ m) := by
  induction m with
  | zero => simpa using PDiv.natCast p 1
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul h
private lemma PDiv.sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, PDiv p k (f i)) : PDiv p k (∑ i ∈ s, f i) := by
  classical
  induction s using 𝔂                   with
  | empty => simpa using PDiv.zero p k
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add hp
      (ih fun i hi => hf i (mem_insert_of_mem hi))
private lemma PDiv.div_nat_coprime {p k d : ℕ} {q : ℚ} (h : PDiv p k q) (hd : Nat.Coprime d p) :
    PDiv p k (q / d) := by
  rcases h with ⟨a, b, hb, hq⟩
  refine ⟨a, b * d, hb.mul_left hd, ?_⟩
  rw [hq]; push_cast; ring
private lemma PDiv.div_nat {p k d : ℕ} {q : ℚ} (hp : p.Prime) (h : PDiv p k q)
    (hd : 0 < d) (hv : padicValNat p d ≤ k) :
    PDiv p (k - padicValNat p d) (q / d) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p d
  have hdv : p ^ v ∣ d := pow_padicValNat_dvd
  rcases hdv with ⟨u, hu⟩
  have hcop : Nat.Coprime u p := by
    rw [𝒴               , hp.coprime_iff_not_dvd]
    intro hpu
    have hdv1 : p ^ (v + 1) ∣ d := by
      rcases hpu with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      rw [hu, hw, pow_succ]; ring
    have hle := (padicValNat_dvd_iff_le hd.ne').mp hdv1
    omega
  rcases h with ⟨a, b, hb, hq⟩
  refine ⟨a, b * u, hb.mul_left hcop, ?_⟩
  rw [hq, hu]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpk : (p : ℚ) ^ k = (p : ℚ) ^ (k - v) * (p : ℚ) ^ v := by
    rw [← pow_add, 𝒢                  hv]
  rw [hpk]
  push_cast
  field_simp [hp0]
private lemma PDiv.int_dvd_of_pdiv {p k : ℕ} {n : ℤ} (hp : p.Prime) (h : PDiv p k (n : ℚ)) :
    (p : ℤ) ^ k ∣ n := by
  rcases h with ⟨a, b, hb, hq⟩
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0; have : b = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb)
  have heq_q : (n : ℚ) * (b : ℚ) = (a : ℚ) * (p : ℚ) ^ k := by
    rw [hq]; field_simp [hb0]
  have heq_z : n * (b : ℤ) = a * (p : ℤ) ^ k := by exact_mod_cast heq_q
  have hdvd : (p : ℤ) ^ k ∣ n * (b : ℤ) := ⟨a, by linarith⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) (b : ℤ) := by
    have : Nat.Coprime (p ^ k) b := (hb.symm).pow_left k
    exact_mod_cast this.isCoprime
  exact hcop.dvd_of_dvd_mul_right hdvd
private lemma PDiv.one_add_ne_zero {p : ℕ} {x : ℚ} (hp : p.Prime) (hx : PDiv p 1 x) :
    1 + x ≠ 0 := by
  intro h0
  have hneg : PDiv p 1 (-1 : ℤ) := by
    have : ((-1 : ℤ) : ℚ) = x := by push_cast; linarith
    rw [this]; exact hx
  have hdvd := PDiv.int_dvd_of_pdiv hp hneg
  simp only [pow_one, dvd_neg] at hdvd
  have h1 : p ∣ 1 := by exact_mod_cast hdvd
  exact hp.ne_one (𝔈.mp           h1)
private lemma padicValNat_le_pred {p d : ℕ} (hp : p.Prime) (hd : 0 < d) :
    padicValNat p d ≤ d - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p d
  have hle : p ^ v ≤ d := 𝒦             hd pow_padicValNat_dvd
  have h2 : v < 2 ^ v := 𝓫                  
  have h2p : 2 ^ v ≤ p ^ v := 𝓠                   hp.two_le v
  omega
private lemma four_mul_padicValNat_le {p d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hd : 0 < d) :
    4 * padicValNat p d ≤ d - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p d
  have hle : p ^ v ≤ d := 𝒦             hd pow_padicValNat_dvd
  have h5v : 4 * v + 1 ≤ 5 ^ v := by
    induction v with
    | zero => simp
    | succ v ih =>
      have : 5 ^ (v + 1) = 5 * 5 ^ v := by ring
      omega
  have h5p : 5 ^ v ≤ p ^ v := 𝓠                   h5 v
  omega
private lemma factorial_split_nat (p : ℕ) (hp : 1 ≤ p) (q r : ℕ) :
    (q * p + r).factorial =
      p ^ q * q.factorial *
        (∏ u ∈ range q, ∏ j ∈ Icc 1 (p - 1), (u * p + j)) *
        (∏ j ∈ Icc 1 r, (q * p + j)) := by
  induction r with
  | zero =>
    simp only [add_zero, Icc_eq_empty (by decide : ¬ 1 ≤ 0), prod_empty, mul_one]
    induction q with
    | zero => simp
    | succ q ih =>
      have hstep : ((q + 1) * p).factorial =
          ((q + 1) * p) * (∏ j ∈ Icc 1 (p - 1), (q * p + j)) * (q * p).factorial := by
        have hrec : ∀ s : ℕ, (q * p + s).factorial =
            (∏ j ∈ Icc 1 s, (q * p + j)) * (q * p).factorial := by
          intro s
          induction s with
          | zero => simp
          | succ s ihs =>
            rw [show q * p + (s + 1) = (q * p + s) + 1 by omega, 𝒲                 , ihs,
              show Icc 1 (s + 1) = insert (s + 1) (Icc 1 s) by
                ext x; simp [mem_Icc]; omega,
              prod_insert (by simp)]
            ring
        have h1 := hrec (p - 1)
        have h2 : (q + 1) * p = (q * p + (p - 1)) + 1 := by rw [𝒷          , one_mul]; omega
        rw [h2, 𝒲                 , h1, ← h2]
        ring
      rw [hstep, ih, prod_range_succ, pow_succ, 𝒲                 ]
      ring
  | succ r ih =>
    rw [show q * p + (r + 1) = (q * p + r) + 1 by omega, 𝒲                 , ih,
      show Icc 1 (r + 1) = insert (r + 1) (Icc 1 r) by
        ext x; simp [mem_Icc]; omega,
      prod_insert (by simp)]
    ring
private lemma four_mul_padicValNat_factorial_le {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (n : ℕ) :
    (p - 1) * padicValNat p n.factorial ≤ n := by
  have : Fact p.Prime := ⟨hp⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < p
    · have hnd : ¬ p ∣ n.factorial := by
        intro hd; have := hp.dvd_factorial.mp hd; omega
      rw [padicValNat.eq_zero_of_not_dvd hnd, mul_zero]; exact 𝔇           _
    · set q := n / p
      set r := n % p
      have hqr : q * p + r = n := by simpa [mul_comm] using 𝓌               n p
      have hq_lt : q < n := Nat.div_lt_self (by omega) hp.one_lt
      have hr_lt : r < p := 𝓽          n hp.pos
      have hsplit := factorial_split_nat p (by omega) q r
      rw [hqr] at hsplit
      have hcop1 : Nat.Coprime (∏ u ∈ range q, ∏ j ∈ Icc 1 (p - 1), (u * p + j)) p := by
        refine 𝒿                     fun u _ => 𝒿                     fun j hj => ?_
        rw [mem_Icc] at hj
        rw [𝒴               , hp.coprime_iff_not_dvd]
        intro hd
        have : p ∣ j := (𝒽                 (dvd_mul_left p u)).mp hd
        have := 𝒦             (by omega) this; omega
      have hcop2 : Nat.Coprime (∏ j ∈ Icc 1 r, (q * p + j)) p := by
        refine 𝒿                     fun j hj => ?_
        rw [mem_Icc] at hj
        rw [𝒴               , hp.coprime_iff_not_dvd]
        intro hd
        have : p ∣ j := (𝒽                 (dvd_mul_left p q)).mp hd
        have := 𝒦             (by omega) this; omega
      have hcop : Nat.Coprime
          ((∏ u ∈ range q, ∏ j ∈ Icc 1 (p - 1), (u * p + j)) *
           (∏ j ∈ Icc 1 r, (q * p + j))) p := hcop1.mul_left hcop2
      have hval_cop : padicValNat p
          ((∏ u ∈ range q, ∏ j ∈ Icc 1 (p - 1), (u * p + j)) *
           (∏ j ∈ Icc 1 r, (q * p + j))) = 0 := by
        apply padicValNat.eq_zero_of_not_dvd
        intro hd
        exact hp.ne_one (𝔈.mp           (hcop.gcd_eq_one ▸ 𝔙           hd dvd_rfl))
      have hval : padicValNat p n.factorial = q + padicValNat p q.factorial := by
        rw [hsplit, mul_assoc (p ^ q * q.factorial),
          padicValNat.mul (mul_ne_zero (pow_ne_zero q hp.ne_zero) (𝓁                     q))
            (by intro h0; rw [h0] at hcop; exact hp.ne_one (by simpa using hcop)),
          hval_cop, add_zero,
          padicValNat.mul (pow_ne_zero q hp.ne_zero) (𝓁                     q),
          padicValNat.prime_pow]
      rw [hval, mul_add]
      have hih := ih q hq_lt
      have hmul : (p - 1) * q + q = q * p := by
        have : p = (p - 1) + 1 := by omega
        calc (p - 1) * q + q = ((p - 1) + 1) * q := by ring
          _ = p * q := by rw [← this]
          _ = q * p := mul_comm p q
      omega
-- Step 1: Truncated logarithm logM and its additivity + inversion lemmas
private def logM (M : ℕ) (x : ℚ) : ℚ :=
  ∑ m ∈ Icc 1 M, ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) * x ^ m

private noncomputable def logM_poly (M : ℕ) : Polynomial ℚ :=
  ∑ m ∈ Icc 1 M, C ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) * X ^ m

private lemma eval_logM_poly (M : ℕ) (x : ℚ) : (logM_poly M).eval x = logM M x := by
  simp [logM_poly, logM, eval_finset_sum]
private lemma natDegree_logM_poly_le (M : ℕ) : (logM_poly M).natDegree ≤ M := by
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [mem_Icc] at hm
  calc (C ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) * X ^ m).natDegree
      ≤ (C ((-1 : ℚ) ^ (m - 1) / (m : ℚ))).natDegree + (X ^ m).natDegree :=
        natDegree_mul_le
    _ ≤ 0 + m := 𝔒              (natDegree_C _).le (natDegree_X_pow_le m)
    _ ≤ M := by omega
private lemma deriv_logM_poly (M : ℕ) :
    (1 + X) * derivative (logM_poly M) = 1 - (-X) ^ M := by
  have hd : derivative (logM_poly M) = ∑ k ∈ range M, (-X) ^ k := by
    simp only [logM_poly, map_sum, derivative_C_mul_X_pow]
    refine sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [mem_Icc] at hm; rw [mem_range]; omega
    · intro a ha b hb hab; rw [mem_Icc] at ha hb; omega
    · intro k hk; rw [mem_range] at hk
      exact ⟨k + 1, mem_Icc.mpr (by omega), by omega⟩
    · intro m hm
      rw [mem_Icc] at hm
      have hm0 : (m : ℚ) ≠ 0 := 𝓒.mpr                (by omega)
      rw [show (-X : Polynomial ℚ) ^ (m - 1) =
        C ((-1 : ℚ) ^ (m - 1)) * X ^ (m - 1) by
          rw [show (-X : Polynomial ℚ) = C (-1) * X by simp,
            mul_pow, map_pow]]
      congr 2
      field_simp [hm0]
  rw [hd]
  clear hd
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring
private lemma logM_mul {p M : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : PDiv p 2 x) (hy : PDiv p 2 y) :
    PDiv p M (logM M (x + y + x * y) - logM M x - logM M y) := by
  by_cases hM : M = 0
  · subst hM; simp [logM]; exact PDiv.zero p 0
  set u : Polynomial ℚ := C x + C (1 + x) * X
  set P : Polynomial ℚ := (logM_poly M).comp u - C (logM M x) - logM_poly M
  have hP0 : P.eval 0 = 0 := by
    have hlog0 : logM M 0 = 0 := by
      simp only [logM]
      refine sum_eq_zero fun m hm => ?_
      rw [mem_Icc] at hm; rw [zero_pow (by omega), mul_zero]
    simp only [P, u, eval_sub, eval_comp, eval_add,
      eval_mul, eval_C, eval_X, mul_zero, add_zero,
      eval_logM_poly, hlog0, sub_self, sub_zero]
  have hPy : P.eval y = logM M (x + y + x * y) - logM M x - logM M y := by
    simp only [P, u, eval_sub, eval_comp, eval_add,
      eval_mul, eval_C, eval_X, eval_logM_poly]
    congr 2; ring
  have hPdeg : P.natDegree ≤ M := by
    have hudeg : u.natDegree ≤ 1 := by
      calc u.natDegree ≤ max (C x).natDegree (C (1 + x) * X).natDegree :=
            natDegree_add_le _ _
        _ ≤ max 0 (0 + 1) := by
            gcongr
            · exact (natDegree_C _).le
            · calc (C (1 + x) * X).natDegree
                  ≤ (C (1 + x)).natDegree + X.natDegree := natDegree_mul_le
                _ ≤ 0 + 1 := 𝔒              (natDegree_C _).le natDegree_X_le
        _ = 1 := rfl
    have hcomp : ((logM_poly M).comp u).natDegree ≤ M := by
      calc ((logM_poly M).comp u).natDegree ≤ (logM_poly M).natDegree * u.natDegree :=
            natDegree_comp_le
        _ ≤ M * 1 := Nat.mul_le_mul (natDegree_logM_poly_le M) hudeg
        _ = M := mul_one M
    calc P.natDegree ≤ max ((logM_poly M).comp u - C (logM M x)).natDegree (logM_poly M).natDegree :=
          natDegree_sub_le _ _
      _ ≤ max (max ((logM_poly M).comp u).natDegree (C (logM M x)).natDegree) (logM_poly M).natDegree := by
          gcongr; exact natDegree_sub_le _ _
      _ ≤ M := by
          have := natDegree_logM_poly_le M
          have := (natDegree_C (logM M x)).le
          omega
  have h1x_ne : (1 + x : ℚ) ≠ 0 := PDiv.one_add_ne_zero hp (hx.mono (by decide))
  set R : Polynomial ℚ := (-X) ^ M - (-u) ^ M
  have hode : (1 + X) * derivative P = R := by
    have hdu : derivative u = C (1 + x) := by
      simp [u, derivative_add, derivative_mul, derivative_C,
        derivative_X]
    have h1u : 1 + u = C (1 + x) * (1 + X) := by
      simp only [u, map_add, map_one]; ring
    have hdP : derivative P =
        (derivative (logM_poly M)).comp u * C (1 + x) -
        derivative (logM_poly M) := by
      simp only [P, derivative_sub, derivative_comp, hdu,
        derivative_C, sub_zero]
      ring
    have hcomp_id := congrArg (fun q => comp q u) (deriv_logM_poly M)
    simp only [mul_comp, add_comp, one_comp, X_comp,
      sub_comp, pow_comp, neg_comp] at hcomp_id
    have hmul : C (1 + x) * ((1 + X) * derivative P) =
        C (1 + x) * R := by
      calc C (1 + x) * ((1 + X) * derivative P)
          = C (1 + x) * ((1 + u) * (derivative (logM_poly M)).comp u) -
            C (1 + x) * ((1 + X) * derivative (logM_poly M)) := by
              rw [hdP, h1u]; ring
        _ = C (1 + x) * (1 - (-u) ^ M) - C (1 + x) * (1 - (-X) ^ M) := by
              rw [hcomp_id, deriv_logM_poly]
        _ = C (1 + x) * R := by simp only [R]; ring
    exact mul_left_cancel₀ (C_ne_zero.mpr h1x_ne) hmul
  have hR_coeff : ∀ j ≤ M, PDiv p (2 * (M - j)) (R.coeff j) := by
    intro j hj
    have hu_neg : -u = C (-x) + C (-(1 + x)) * X := by
      simp only [u, map_neg]; ring
    have huM : ((-u) ^ M).coeff j =
        (𝒜          M j : ℚ) * (-x) ^ (M - j) * (-(1 + x)) ^ j := by
      rw [hu_neg, add_pow, finsetSum_coeff]
      have hterm : ∀ i ∈ range (M + 1),
          ((C (-x)) ^ i * (C (-(1 + x)) * X) ^ (M - i) *
            (𝒜          M i : Polynomial ℚ)).coeff j =
          if M - i = j then (𝒜          M i : ℚ) * (-x) ^ i * (-(1 + x)) ^ (M - i) else 0 := by
        intro i _
        rw [mul_pow, ← map_pow, ← map_pow, ← C_eq_natCast]
        have hrew : C ((-x) ^ i) * (C ((-(1 + x)) ^ (M - i)) * X ^ (M - i)) *
              C (𝒜          M i : ℚ) =
            C ((𝒜          M i : ℚ) * (-x) ^ i * (-(1 + x)) ^ (M - i)) * X ^ (M - i) := by
          simp only [map_mul]; ring
        rw [hrew, coeff_C_mul_X_pow]
        by_cases h : j = M - i
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (Ne.symm h)]
      rw [sum_congr rfl hterm]
      rw [sum_eq_single (M - j)]
      · rw [if_pos (by omega), show M - (M - j) = j by omega, 𝓎               hj]
      · intro i hi hne
        rw [mem_range] at hi
        rw [if_neg (by omega)]
      · intro hnot; exfalso; exact hnot (mem_range.mpr (by omega))
    have hXM : ((-X : Polynomial ℚ) ^ M).coeff j =
        if j = M then (-1 : ℚ) ^ M else 0 := by
      rw [show (-X : Polynomial ℚ) = C (-1) * X by simp,
        mul_pow, ← map_pow, coeff_C_mul_X_pow]
    rw [show R.coeff j = ((-X : Polynomial ℚ) ^ M).coeff j - ((-u) ^ M).coeff j from
      coeff_sub _ _ j, hXM, huM]
    have h1 : PDiv p (2 * (M - j)) (if j = M then (-1 : ℚ) ^ M else 0) := by
      split_ifs with h
      · rw [h]; simp only [𝓘           , mul_zero]
        exact ⟨(-1 : ℤ) ^ M, 1, 𝒹                    p, by push_cast; ring⟩
      · exact PDiv.zero p _
    have h2 : PDiv p (2 * (M - j)) ((𝒜          M j : ℚ) * (-x) ^ (M - j) * (-(1 + x)) ^ j) := by
      have hc : PDiv p 0 (𝒜          M j : ℚ) := PDiv.natCast p _
      have hx' : PDiv p (2 * (M - j)) ((-x) ^ (M - j)) := hx.neg.pow (M - j)
      have h1x : PDiv p 0 (-(1 + x)) := ((PDiv.natCast p 1).add hp (hx.mono (𝔇           2))).neg
      have h1xj : PDiv p 0 ((-(1 + x)) ^ j) := by simpa using h1x.pow j
      simpa using (hc.mul hx').mul h1xj
    exact h1.sub hp h2
  have hdP_coeff : ∀ k < M, PDiv p (2 * (M - k)) ((derivative P).coeff k) := by
    intro k hk
    induction k with
    | zero =>
      have h0 := congrArg (fun q : Polynomial ℚ => q.coeff 0) hode
      simp only [mul_coeff_zero, coeff_add, coeff_one_zero,
        coeff_X_zero, add_zero, one_mul] at h0
      rw [h0]
      exact hR_coeff 0 (𝔇           M)
    | succ k ih =>
      have hk1 := congrArg (fun q : Polynomial ℚ => q.coeff (k + 1)) hode
      rw [add_mul, one_mul, coeff_add, coeff_X_mul] at hk1
      have heq : (derivative P).coeff (k + 1) =
          R.coeff (k + 1) - (derivative P).coeff k := by linarith
      rw [heq]
      exact (hR_coeff (k + 1) (by omega)).sub hp ((ih (by omega)).mono (by omega))
  have hP_eval : P.eval y =
      ∑ k ∈ range M, ((derivative P).coeff k / ((k + 1 : ℕ) : ℚ)) * y ^ (k + 1) := by
    rw [eval_eq_sum_range' (n := M + 1) (by omega), sum_range_succ']
    have hcoeff0 : P.coeff 0 = 0 := by simpa [coeff_zero_eq_eval_zero] using hP0
    rw [hcoeff0, pow_zero, mul_one, add_zero]
    refine sum_congr rfl fun k _ => ?_
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [coeff_derivative]
    push_cast
    field_simp [hk1]
  rw [← hPy, hP_eval]
  refine PDiv.sum hp (range M) _ fun k hk => ?_
  rw [mem_range] at hk
  have hv_le : padicValNat p (k + 1) ≤ k := by
    have := padicValNat_le_pred hp (by omega : 0 < k + 1); omega
  have h1 := (hdP_coeff k hk).mul (hy.pow (k + 1))
  have hrew : (derivative P).coeff k / ((k + 1 : ℕ) : ℚ) * y ^ (k + 1) =
      ((derivative P).coeff k * y ^ (k + 1)) / ((k + 1 : ℕ) : ℚ) := by ring
  rw [hrew]
  exact (h1.div_nat hp (by omega) (by omega)).mono (by omega)
private lemma logM_prod {ι : Type*} {p M : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, PDiv p 2 (f i)) :
    PDiv p 2 ((∏ i ∈ s, (1 + f i)) - 1) ∧
    PDiv p M (logM M ((∏ i ∈ s, (1 + f i)) - 1) - ∑ i ∈ s, logM M (f i)) := by
  classical
  induction s using 𝔂                   with
  | empty =>
    simp only [prod_empty, sub_self, sum_empty, sub_zero]
    refine ⟨PDiv.zero p 2, ?_⟩
    have h0 : logM M 0 = 0 := by
      simp only [logM]
      refine sum_eq_zero fun m hm => ?_
      rw [mem_Icc] at hm
      rw [zero_pow (by omega), mul_zero]
    rw [h0]; exact PDiv.zero p M
  | @insert a s ha ih =>
    obtain ⟨hprod2, hlog_s⟩ := ih (fun i hi => hf i (mem_insert_of_mem hi))
    have hfa := hf a (mem_insert_self a s)
    set x := f a
    set y := (∏ i ∈ s, (1 + f i)) - 1
    have hprod_eq : (∏ i ∈ insert a s, (1 + f i)) - 1 = x + y + x * y := by
      rw [prod_insert ha]
      simp only [x, y]; ring
    rw [hprod_eq, sum_insert ha]
    refine ⟨?_, ?_⟩
    · exact (hfa.add hp hprod2).add hp ((hfa.mul hprod2).mono (by decide))
    · have hstep := logM_mul (M := M) hp hfa hprod2
      have hrew : logM M (x + y + x * y) - (logM M x + ∑ i ∈ s, logM M (f i)) =
          (logM M (x + y + x * y) - logM M x - logM M y) + (logM M y - ∑ i ∈ s, logM M (f i)) := by
        ring
      rw [hrew]
      exact hstep.add hp hlog_s
private lemma PDiv_of_logM {p K : ℕ} (hp : p.Prime) {q : ℚ}
    (hq2 : PDiv p 2 q) (hlog : PDiv p K (logM K q)) : PDiv p K q := by
  by_cases hK : K ≤ 2
  · exact hq2.mono hK
  suffices h : ∀ k ≤ K, 2 ≤ k → PDiv p k q from h K le_rfl (by omega)
  intro k hk hk2
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk2' : k < 2
    · have : k + 1 = 2 := by omega
      rw [this]; exact hq2
    · have hqk : PDiv p k q := ih (by omega) (by omega)
      have hsplit : logM K q = q + ∑ m ∈ Icc 2 K, ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) * q ^ m := by
        simp only [logM]
        rw [show Icc 1 K = insert 1 (Icc 2 K) by
              ext x; simp [mem_Icc]; omega,
            sum_insert (by simp)]
        simp
      have hrest : PDiv p (k + 1) (∑ m ∈ Icc 2 K, ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) * q ^ m) := by
        refine PDiv.sum hp _ _ fun m hm => ?_
        rw [mem_Icc] at hm
        have hv : padicValNat p m ≤ m - 1 := padicValNat_le_pred hp (by omega)
        have hqm : PDiv p (k * m) (q ^ m) := hqk.pow m
        have h1 : PDiv p (k * m) ((-1 : ℚ) ^ (m - 1) * q ^ m) := by
          have hs : PDiv p 0 ((-1 : ℚ) ^ (m - 1)) :=
            ⟨(-1 : ℤ) ^ (m - 1), 1, 𝒹                    p, by push_cast; ring⟩
          simpa using hs.mul hqm
        have hk2_ge : 2 ≤ k := by omega
        have hkm1 : 2 * m ≤ k * m := 𝒯                    m hk2_ge
        have hkm2 : k + m ≤ k * m := by nlinarith
        have h2 : PDiv p (k * m - padicValNat p m) (((-1 : ℚ) ^ (m - 1) * q ^ m) / (m : ℚ)) :=
          h1.div_nat hp (by omega) (by omega)
        have hrew : ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) * q ^ m = ((-1 : ℚ) ^ (m - 1) * q ^ m) / (m : ℚ) := by
          ring
        rw [hrew]
        exact h2.mono (by omega)
      have hq_eq : q = logM K q - ∑ m ∈ Icc 2 K, ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) * q ^ m := by
        linarith
      rw [hq_eq]
      exact (hlog.mono hk).sub hp hrest
-- Step 2: Odd polynomial identity for S_m(n) = ∑_{u=0}^{n-1} (u*(u+1))^m
private def Sm (m n : ℕ) : ℚ :=
  ∑ u ∈ range n, ((u * (u + 1) : ℕ) : ℚ) ^ m

private noncomputable def descPoly (k : ℕ) : Polynomial ℤ :=
  ∏ i ∈ range k, (X - C (i : ℤ))
private lemma descPoly_natDegree (k : ℕ) : (descPoly k).natDegree = k := by
  induction k with
  | zero => simp [descPoly]
  | succ k ih =>
    rw [descPoly, prod_range_succ]
    change (descPoly k * (X - C (k : ℤ))).natDegree = k + 1
    have hmon : (X - C (k : ℤ)).Monic := monic_X_sub_C _
    have hdeg1 : (X - C (k : ℤ)).natDegree = 1 := natDegree_X_sub_C _
    have hne : descPoly k ≠ 0 := by
      intro h0
      have := congrArg (eval (k : ℤ)) h0
      simp only [descPoly, eval_prod, eval_sub, eval_X,
        eval_C, eval_zero, prod_eq_zero_iff] at this
      rcases this with ⟨i, hi, hiz⟩
      rw [mem_range] at hi; omega
    rw [mul_comm, hmon.natDegree_mul' hne, ih, hdeg1]; omega
private lemma descPoly_monic (k : ℕ) : (descPoly k).Monic := by
  induction k with
  | zero => simp [descPoly]
  | succ k ih =>
    rw [descPoly, prod_range_succ]
    exact ih.mul (monic_X_sub_C _)
private lemma descPoly_diff (k : ℕ) :
    (descPoly (k + 1)).comp (X + 1) - descPoly (k + 1) =
      C ((k + 1 : ℕ) : ℤ) * descPoly k := by
  have h1 : (descPoly (k + 1)).comp (X + 1) =
      (X + 1) * descPoly k := by
    simp only [descPoly, 𝔟                   , sub_comp, X_comp,
      C_comp]
    rw [prod_range_succ', mul_comm]
    simp only [𝓉            , map_zero, sub_zero]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [𝓦           , 𝓯           , map_add, map_one]; ring
  have h2 : descPoly (k + 1) = descPoly k * (X - C (k : ℤ)) := by
    simp only [descPoly, prod_range_succ]
  rw [h1, h2, 𝓦           , 𝓯           , map_add, map_one]
  ring
private lemma exists_descPoly_combo : ∀ (d : ℕ) (g : Polynomial ℤ), g.natDegree ≤ d →
    ∃ c : ℕ → ℤ, g = ∑ k ∈ range (d + 1), C (c k) * descPoly k := by
  intro d
  induction d with
  | zero =>
    intro g hg
    refine ⟨fun _ => g.coeff 0, ?_⟩
    rw [sum_range_one]
    simp only [descPoly, range_zero, prod_empty, mul_one]
    exact eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hg)
  | succ d ih =>
    intro g hg
    set a := g.coeff (d + 1)
    set g' := g - C a * descPoly (d + 1)
    have hg'_deg : g'.natDegree ≤ d := by
      by_cases h0 : g' = 0
      · simp [h0]
      have hle : g'.natDegree ≤ d + 1 := by
        calc g'.natDegree ≤ max g.natDegree (C a * descPoly (d + 1)).natDegree :=
              natDegree_sub_le _ _
          _ ≤ max (d + 1) (0 + (d + 1)) := by
              gcongr
              calc (C a * descPoly (d + 1)).natDegree
                  ≤ (C a).natDegree + (descPoly (d + 1)).natDegree := natDegree_mul_le
                _ ≤ 0 + (d + 1) := by rw [descPoly_natDegree]; exact Nat.add_le_add_right (natDegree_C _).le _
          _ = d + 1 := by omega
      have hc0 : g'.coeff (d + 1) = 0 := by
        simp only [g', coeff_sub, coeff_C_mul]
        have hlc : (descPoly (d + 1)).coeff (d + 1) = 1 := by
          have h := (descPoly_monic (d + 1)).leadingCoeff
          rwa [leadingCoeff, descPoly_natDegree] at h
        rw [hlc, mul_one, sub_self]
      have hne : g'.natDegree ≠ d + 1 := by
        intro heq
        have := leadingCoeff_ne_zero.mpr h0
        rw [leadingCoeff, heq] at this
        exact this hc0
      omega
    obtain ⟨c, hc⟩ := ih g' hg'_deg
    refine ⟨fun k => if k = d + 1 then a else c k, ?_⟩
    rw [sum_range_succ]
    dsimp only
    rw [if_pos rfl]
    have hsum : ∑ k ∈ range (d + 1), C (if k = d + 1 then a else c k) * descPoly k =
        ∑ k ∈ range (d + 1), C (c k) * descPoly k := by
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [if_neg (by omega)]
    rw [hsum, ← hc]
    simp [g']
private lemma odd_dvd_add_pow_sub (b c : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    b * c * (b + c) ∣ (b + c) ^ (2 * k + 1) - b ^ (2 * k + 1) - c ^ (2 * k + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨3, ?_⟩; ring
    · have hih := ih (by omega)
      have hodd : b + c ∣ b ^ (2 * k + 1) + c ^ (2 * k + 1) :=
        Odd.add_dvd_pow_add_pow b c ⟨k, rfl⟩
      rcases hih with ⟨u, hu⟩
      rcases hodd with ⟨v, hv⟩
      refine ⟨(b + c) ^ 2 * u + (b ^ (2 * k) + c ^ (2 * k)) + v, ?_⟩
      have hident : (b + c) ^ (2 * (k + 1) + 1) - b ^ (2 * (k + 1) + 1) - c ^ (2 * (k + 1) + 1) =
          (b + c) ^ 2 * ((b + c) ^ (2 * k + 1) - b ^ (2 * k + 1) - c ^ (2 * k + 1)) +
          b * c * (b + c) * (b ^ (2 * k) + c ^ (2 * k)) +
          b * c * (b ^ (2 * k + 1) + c ^ (2 * k + 1)) := by ring
      rw [hident, hu, hv]
      ring
private lemma Sm_diff_dvd (m b c : ℕ) :
    ∃ z : ℤ, ((2 * m + 1).factorial : ℚ) * (Sm m (b + c) - Sm m b - Sm m c) =
      (b : ℚ) * (c : ℚ) * ((b + c : ℕ) : ℚ) * (z : ℚ) := by
  set g : Polynomial ℤ := (X * (X + 1)) ^ m
  have hg_deg : g.natDegree ≤ 2 * m := by
    have h2 : (X * (X + 1) : Polynomial ℤ).natDegree ≤ 2 := by
      calc (X * (X + 1) : Polynomial ℤ).natDegree
          ≤ X.natDegree + (X + 1 : Polynomial ℤ).natDegree := natDegree_mul_le
        _ ≤ 1 + 1 := by
            gcongr
            · exact natDegree_X_le
            · calc (X + 1 : Polynomial ℤ).natDegree
                  ≤ max X.natDegree (1 : Polynomial ℤ).natDegree := natDegree_add_le _ _
                _ ≤ 1 := by simp [natDegree_X_le]
        _ = 2 := rfl
    calc g.natDegree ≤ m * (X * (X + 1) : Polynomial ℤ).natDegree :=
          natDegree_pow_le
      _ ≤ m * 2 := 𝓪                   m h2
      _ = 2 * m := mul_comm m 2
  obtain ⟨d, hd⟩ := exists_descPoly_combo (2 * m) g hg_deg
  set F : ℕ := (2 * m + 1).factorial
  set P : Polynomial ℤ := ∑ k ∈ range (2 * m + 1),
    C (d k * ((F / (k + 1) : ℕ) : ℤ)) * descPoly (k + 1)
  have hP0 : P.eval 0 = 0 := by
    simp only [P, eval_finset_sum, eval_mul, eval_C]
    refine sum_eq_zero fun k _ => ?_
    have h0 : (descPoly (k + 1)).eval 0 = 0 := by
      simp only [descPoly, eval_prod, eval_sub, eval_X, eval_C]
      exact prod_eq_zero (mem_range.mpr (𝔀            k)) (by simp)
    rw [h0, mul_zero]
  have hP_diff : P.comp (X + 1) - P = C (F : ℤ) * g := by
    simp only [P, 𝔞                  , mul_comp, C_comp, ← sum_sub_distrib]
    have hterm : ∀ k ∈ range (2 * m + 1),
        C (d k * ((F / (k + 1) : ℕ) : ℤ)) * (descPoly (k + 1)).comp (X + 1) -
        C (d k * ((F / (k + 1) : ℕ) : ℤ)) * descPoly (k + 1) =
        C (F : ℤ) * (C (d k) * descPoly k) := by
      intro k hk
      rw [mem_range] at hk
      rw [← mul_sub, descPoly_diff]
      have hdvd : (k + 1) ∣ F := 𝓙                 (𝔀            k) (by omega)
      have hF : ((F / (k + 1) : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) = (F : ℤ) := by
        exact_mod_cast 𝒵                  hdvd
      rw [← mul_assoc, ← map_mul, show d k * ((F / (k + 1) : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) =
        (F : ℤ) * d k by linear_combination d k * hF, map_mul, mul_assoc]
    rw [sum_congr rfl hterm, ← mul_sum, ← hd]
  have hP_eval : ∀ n : ℕ, ((P.eval (n : ℤ) : ℤ) : ℚ) = (F : ℚ) * Sm m n := by
    intro n
    induction n with
    | zero => simp [Sm, hP0]
    | succ n ih =>
      have h1 := congrArg (eval (n : ℤ)) hP_diff
      simp only [eval_sub, eval_comp, eval_add, eval_X,
        eval_one, eval_mul, eval_C] at h1
      have hgn : g.eval (n : ℤ) = ((n * (n + 1) : ℕ) : ℤ) ^ m := by
        simp [g]
      have hnext : P.eval ((n + 1 : ℕ) : ℤ) = P.eval (n : ℤ) + (F : ℤ) * ((n * (n + 1) : ℕ) : ℤ) ^ m := by
        rw [hgn] at h1; push_cast at h1 ⊢; linarith
      rw [hnext, Int.cast_add, 𝒰           , 𝓂           , 𝒪               , 𝒪               , ih]
      simp only [Sm, sum_range_succ, mul_add]
  -- Show P is an odd polynomial: P(-X) + P(X) = 0!
  have hP_odd : P.comp (-X) + P = 0 := by
    set H : Polynomial ℤ := P.comp (-X) + P
    have hH0 : H.eval 0 = 0 := by simp [H, hP0]
    have hHstep : H.comp (X + 1) - H = 0 := by
      have h1 : (P.comp (-X)).comp (X + 1) - P.comp (-X) =
          -(P.comp (X + 1) - P).comp (-X - 1) := by
        simp only [sub_comp, comp_assoc, neg_comp,
          add_comp, X_comp, one_comp, sub_comp]
        have hrew1 : -(X + 1 : Polynomial ℤ) = -X - 1 := by ring
        have hrew2 : (-X - 1 : Polynomial ℤ) + 1 = -X := by ring
        rw [hrew1, hrew2]; ring
      have hgsym : g.comp (-X - 1) = g := by
        simp only [g, pow_comp, mul_comp, add_comp,
          X_comp, one_comp]
        congr 1; ring
      have hHdiff : H.comp (X + 1) - H =
          ((P.comp (-X)).comp (X + 1) - P.comp (-X)) +
          (P.comp (X + 1) - P) := by
        simp only [H, add_comp]; ring
      rw [hHdiff, h1, hP_diff, mul_comp, C_comp, hgsym, neg_add_cancel]
    have hHn : ∀ n : ℕ, H.eval (n : ℤ) = 0 := by
      intro n
      induction n with
      | zero => simpa using hH0
      | succ n ih =>
        have := congrArg (eval (n : ℤ)) hHstep
        simp only [eval_sub, eval_comp, eval_add,
          eval_X, eval_one, eval_zero] at this
        push_cast; linarith
    by_contra hne
    have hinf : Set.Infinite {x : ℤ | H.IsRoot x} := by
      refine Set.Infinite.mono (s := Set.range (fun n : ℕ => (n : ℤ))) ?_
        (Set.infinite_range_of_injective Nat.cast_injective)
      rintro _ ⟨n, rfl⟩
      exact hHn n
    exact hinf (finite_setOf_isRoot hne)
  have hP_even_zero : ∀ k : ℕ, Even k → P.coeff k = 0 := by
    intro k hk
    have h0 := congrArg (fun q : Polynomial ℤ => q.coeff k) hP_odd
    simp only [coeff_add, coeff_zero] at h0
    have hcomp_neg : ∀ Q : Polynomial ℤ, (Q.comp (-X)).coeff k = (-1 : ℤ) ^ k * Q.coeff k := by
      intro Q
      induction Q using 𝔤                        with
      | add p q ihp ihq => simp [add_comp, ihp, ihq, mul_add]
      | monomial n a =>
        rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp,
          pow_comp, X_comp,
          show (-X : Polynomial ℤ) = C (-1) * X by simp,
          mul_pow, ← map_pow, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow,
          coeff_C_mul_X_pow]
        split_ifs with h
        · rw [h]; ring
        · ring
    rw [hcomp_neg P, hk.neg_one_pow, one_mul] at h0
    omega
  have hdvd_P : (b : ℤ) * (c : ℤ) * ((b + c : ℕ) : ℤ) ∣
      P.eval ((b + c : ℕ) : ℤ) - P.eval (b : ℤ) - P.eval (c : ℤ) := by
    simp only [eval_eq_sum_range, ← sum_sub_distrib, ← mul_sub]
    refine dvd_sum fun k _ => ?_
    rcases Nat.even_or_odd k with hev | ⟨j, rfl⟩
    · rw [hP_even_zero k hev, zero_mul]; exact dvd_zero _
    · by_cases hj : j = 0
      · subst hj
        have : ((b + c : ℕ) : ℤ) ^ (2 * 0 + 1) - (b : ℤ) ^ (2 * 0 + 1) - (c : ℤ) ^ (2 * 0 + 1) = 0 := by
          push_cast; ring
        rw [this, mul_zero]; exact dvd_zero _
      · refine dvd_mul_of_dvd_right ?_ _
        simpa [𝓦           ] using odd_dvd_add_pow_sub (b : ℤ) (c : ℤ) j (by omega)
  rcases hdvd_P with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  have h1 : (F : ℚ) * (Sm m (b + c) - Sm m b - Sm m c) =
      ((P.eval ((b + c : ℕ) : ℤ) - P.eval (b : ℤ) - P.eval (c : ℤ) : ℤ) : ℚ) := by
    rw [𝓑           , 𝓑           , hP_eval (b + c), hP_eval b, hP_eval c]
    ring
  rw [h1, hz]
  push_cast
  ring
-- Step 3: Sum of 1/(j*(p-j)) is divisible by p for p ≥ 5
private lemma sum_inv_sq_zmod_p {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ∑ j ∈ Icc 1 (p - 1), ((j : ZMod p)⁻¹) ^ 2 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hfull : ∑ j ∈ Icc 1 (p - 1), ((j : ZMod p)⁻¹) ^ 2 = ∑ x : ZMod p, (x⁻¹) ^ 2 := by
    rw [← sum_erase_add _ _ (mem_univ (0 : ZMod p))]
    simp only [inv_zero, zero_pow two_ne_zero, add_zero]
    refine sum_bij (fun j _ => (j : ZMod p)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem_Icc] at hj
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      intro h0
      have hdvd := (𝒬                        j p).mp h0
      have := 𝒦             (by omega) hdvd; omega
    · intro a ha b hb hab
      rw [mem_Icc] at ha hb
      have h1 := congrArg 𝔃        hab
      rw [𝓆                      (by omega), 𝓆                      (by omega)] at h1
      exact h1
    · intro x hx
      have hx0 : x ≠ 0 := (mem_erase.mp hx).1
      refine ⟨x.val, mem_Icc.mpr ⟨?_, ?_⟩, 𝒻                     x⟩
      · by_contra hlt; have : x.val = 0 := by omega
        exact hx0 (by rw [← 𝒻                     x, this, 𝓉            ])
      · have := x.val_lt; omega
    · intro _ _; rfl
  rw [hfull]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (𝒬                        2 p).mp (by simpa using h0)
    have := 𝒦             (by decide) hdvd; omega
  have h4ne : (4 : ZMod p) ≠ 1 := by
    intro h1
    have h3 : (3 : ZMod p) = 0 := by linear_combination h1
    have hdvd := (𝒬                        3 p).mp (by simpa using h3)
    have := 𝒦             (by decide) hdvd; omega
  have hbij : ∑ x : ZMod p, ((2 * x)⁻¹) ^ 2 = ∑ x : ZMod p, (x⁻¹) ^ 2 := by
    refine 𝓬                 (Equiv.mulLeft₀ (2 : ZMod p) h2ne) _ _ fun x => rfl
  have hmul : (4 : ZMod p) * ∑ x : ZMod p, (x⁻¹) ^ 2 = ∑ x : ZMod p, (x⁻¹) ^ 2 := by
    calc (4 : ZMod p) * ∑ x : ZMod p, (x⁻¹) ^ 2
        = (4 : ZMod p) * ∑ x : ZMod p, ((2 * x)⁻¹) ^ 2 := by rw [hbij]
      _ = ∑ x : ZMod p, (4 : ZMod p) * ((2 * x)⁻¹) ^ 2 := mul_sum _ _ _
      _ = ∑ x : ZMod p, (x⁻¹) ^ 2 := by
            refine sum_congr rfl fun x _ => ?_
            rw [mul_inv, mul_pow, ← mul_assoc]
            have : (4 : ZMod p) * ((2 : ZMod p)⁻¹) ^ 2 = 1 := by
              rw [show (4 : ZMod p) = 2 ^ 2 by norm_num, ← mul_pow, mul_inv_cancel₀ h2ne, one_pow]
            rw [this, one_mul]
  have h3s : ((4 : ZMod p) - 1) * ∑ x : ZMod p, (x⁻¹) ^ 2 = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp h3s).resolve_left (sub_ne_zero.mpr h4ne)
private lemma pdiv_sum_pair_inv {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    PDiv p 1 (∑ j ∈ Icc 1 ((p - 1) / 2), (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  set h := (p - 1) / 2
  have h2h : 2 * h = p - 1 := by
    have := 𝔘.mp           (hp.odd_of_ne_two (by omega)); omega
  set S : ℚ := ∑ j ∈ Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ)
  set F : ℕ := (p - 1).factorial
  have hF_cop : Nat.Coprime F p := by
    rw [𝒴               , hp.coprime_iff_not_dvd]
    intro hd; have := hp.dvd_factorial.mp hd; omega
  have h2S : 2 * S = ∑ j ∈ Icc 1 (p - 1), (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) := by
    have hsplit : Icc 1 (p - 1) = Icc 1 h ∪ Icc (h + 1) (p - 1) := by
      ext x; simp [mem_Icc]; omega
    have hdisj : Disjoint (Icc 1 h) (Icc (h + 1) (p - 1)) := by
      rw [disjoint_left]; intro x hx1 hx2
      rw [mem_Icc] at hx1 hx2; omega
    rw [hsplit, sum_union hdisj]
    have hsym : ∑ j ∈ Icc (h + 1) (p - 1), (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) = S := by
      refine sum_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_Icc] at hj ⊢; omega
      · intro a ha b hb hab; rw [mem_Icc] at ha hb; omega
      · intro j hj; rw [mem_Icc] at hj
        exact ⟨p - j, mem_Icc.mpr (by omega), by omega⟩
      · intro j hj; rw [mem_Icc] at hj
        rw [show p - (p - j) = j by omega, mul_comm]
    rw [hsym]; ring
  set N : ℕ := ∑ j ∈ Icc 1 (p - 1), (F / j) * (F / (p - j))
  have hN_eq : (2 : ℚ) * S = (N : ℚ) / ((F * F : ℕ) : ℚ) := by
    rw [h2S]
    have hF0 : (F : ℚ) ≠ 0 := by exact_mod_cast 𝓁                     (p - 1)
    have hterm : ∀ j ∈ Icc 1 (p - 1),
        (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) =
        (((F / j) * (F / (p - j)) : ℕ) : ℚ) / ((F * F : ℕ) : ℚ) := by
      intro j hj
      rw [mem_Icc] at hj
      have hj1 : j ∣ F := 𝓙                 hj.1 hj.2
      have hj2 : (p - j) ∣ F := 𝓙                 (by omega) (by omega)
      have h1 : ((F / j : ℕ) : ℚ) * (j : ℚ) = (F : ℚ) := by exact_mod_cast 𝒵                  hj1
      have h2 : ((F / (p - j) : ℕ) : ℚ) * ((p - j : ℕ) : ℚ) = (F : ℚ) := by
        exact_mod_cast 𝒵                  hj2
      have hj0 : (j : ℚ) ≠ 0 := 𝓒.mpr                (by omega)
      have hjp0 : ((p - j : ℕ) : ℚ) ≠ 0 := 𝓒.mpr                (by omega)
      have hFj0 : ((F / j : ℕ) : ℚ) ≠ 0 :=
        𝓒.mpr                (𝓶           (𝒦             (𝒱                 _) hj1) (by omega)).ne'
      have hFpj0 : ((F / (p - j) : ℕ) : ℚ) ≠ 0 :=
        𝓒.mpr                (𝓶           (𝒦             (𝒱                 _) hj2) (by omega)).ne'
      push_cast
      rw [show (F : ℚ) * (F : ℚ) = (((F / j : ℕ) : ℚ) * (j : ℚ)) * (((F / (p - j) : ℕ) : ℚ) * ((p - j : ℕ) : ℚ)) by
        rw [h1, h2]]
      field_simp [hj0, hjp0, hFj0, hFpj0]
    rw [sum_congr rfl hterm, ← sum_div, ← 𝓥           ]
  have hN_dvd : p ∣ N := by
    rw [← 𝒬                       ]
    simp only [N, 𝓥           , 𝓇           ]
    have hterm_z : ∀ j ∈ Icc 1 (p - 1),
        ((F / j : ℕ) : ZMod p) * ((F / (p - j) : ℕ) : ZMod p) =
        -((F : ZMod p) ^ 2) * ((j : ZMod p)⁻¹) ^ 2 := by
      intro j hj
      rw [mem_Icc] at hj
      have hjne : (j : ZMod p) ≠ 0 := by
        intro h0; have := 𝒦             (by omega) ((𝒬                        j p).mp h0); omega
      have hjpne : ((p - j : ℕ) : ZMod p) ≠ 0 := by
        intro h0; have := 𝒦             (by omega) ((𝒬                        (p - j) p).mp h0); omega
      have h1 : ((F / j : ℕ) : ZMod p) = (F : ZMod p) * (j : ZMod p)⁻¹ := by
        have hdiv1 : j ∣ F := 𝓙                 hj.1 hj.2
        have hm : ((F / j : ℕ) : ZMod p) * (j : ZMod p) = (F : ZMod p) := by
          rw [← 𝓇           , 𝒵                  hdiv1]
        calc ((F / j : ℕ) : ZMod p) = ((F / j : ℕ) : ZMod p) * ((j : ZMod p) * (j : ZMod p)⁻¹) := by
              rw [mul_inv_cancel₀ hjne, mul_one]
          _ = (((F / j : ℕ) : ZMod p) * (j : ZMod p)) * (j : ZMod p)⁻¹ := by ring
          _ = (F : ZMod p) * (j : ZMod p)⁻¹ := by rw [hm]
      have h2 : ((F / (p - j) : ℕ) : ZMod p) = (F : ZMod p) * ((p - j : ℕ) : ZMod p)⁻¹ := by
        have hdiv2 : p - j ∣ F := 𝓙                 (by omega) (by omega)
        have hm : ((F / (p - j) : ℕ) : ZMod p) * ((p - j : ℕ) : ZMod p) = (F : ZMod p) := by
          rw [← 𝓇           , 𝒵                  hdiv2]
        calc ((F / (p - j) : ℕ) : ZMod p) =
              ((F / (p - j) : ℕ) : ZMod p) * (((p - j : ℕ) : ZMod p) * ((p - j : ℕ) : ZMod p)⁻¹) := by
              rw [mul_inv_cancel₀ hjpne, mul_one]
          _ = (((F / (p - j) : ℕ) : ZMod p) * ((p - j : ℕ) : ZMod p)) * ((p - j : ℕ) : ZMod p)⁻¹ := by ring
          _ = (F : ZMod p) * ((p - j : ℕ) : ZMod p)⁻¹ := by rw [hm]
      have hpj : ((p - j : ℕ) : ZMod p) = -(j : ZMod p) := by
        rw [𝓮            (by omega), 𝓗                , zero_sub]
      rw [h1, h2, hpj, inv_neg]; ring
    rw [sum_congr rfl hterm_z, ← mul_sum, sum_inv_sq_zmod_p hp h5, mul_zero]
  have h2S_pdiv : PDiv p 1 ((2 : ℚ) * S) := by
    rw [hN_eq]
    exact (PDiv.natCast_pow_dvd (k := 1) (by simpa using hN_dvd)).div_nat_coprime (hF_cop.mul_left hF_cop)
  have h2cop : Nat.Coprime 2 p :=
    (hp.coprime_iff_not_dvd.mpr (𝓈                        (by decide) (by omega))).symm
  have hSeq : S = ((2 : ℚ) * S) / (2 : ℕ) := by push_cast; ring
  rw [hSeq]
  exact h2S_pdiv.div_nat_coprime h2cop
-- Step 4: Main Jacobsthal Theorem for p ≥ 5!
theorem jacobsthal_theorem {p a b ea eb ec e0 : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hba : b ≤ a) (ha : p ^ ea ∣ a) (hb : p ^ eb ∣ b) (hc : p ^ ec ∣ a - b)
    (h0 : p ^ e0 ∣ 𝒜          a b) :
    ((p : ℤ) ^ (3 + ea + eb + ec + e0)) ∣
      ((𝒜          (a * p) (b * p) : ℤ) - (𝒜          a b : ℤ)) := by
  by_cases hb0 : b = 0
  · subst hb0; simp
  by_cases hba_eq : b = a
  · subst hba_eq; simp
  set c := a - b
  have ha_eq : a = b + c := by omega
  have hb_pos : 0 < b := by omega
  have hc_pos : 0 < c := by omega
  set h := (p - 1) / 2
  have h2h : 2 * h = p - 1 := by
    have := 𝔘.mp           (hp.odd_of_ne_two (by omega)); omega
  set f : ℕ → ℚ := fun u =>
    ∏ j ∈ Icc 1 h, (1 + ((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2)
  set Q : ℕ → ℚ := fun n => ∏ u ∈ range n, f u
  have hf_eq : ∀ u : ℕ,
      f u = ((∏ j ∈ Icc 1 (p - 1), (u * p + j) : ℕ) : ℚ) / ((p - 1).factorial : ℚ) := by
    intro u
    have hsplit : Icc 1 (p - 1) = Icc 1 h ∪ Icc (h + 1) (p - 1) := by
      ext x; simp [mem_Icc]; omega
    have hdisj : Disjoint (Icc 1 h) (Icc (h + 1) (p - 1)) := by
      rw [disjoint_left]; intro x hx1 hx2
      rw [mem_Icc] at hx1 hx2; omega
    have hnum : (∏ j ∈ Icc 1 (p - 1), (u * p + j)) =
        ∏ j ∈ Icc 1 h, ((u * p + j) * (u * p + (p - j))) := by
      rw [hsplit, prod_union hdisj, prod_mul_distrib]
      congr 1
      refine prod_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_Icc] at hj ⊢; omega
      · intro x hx y hy hxy; rw [mem_Icc] at hx hy; omega
      · intro j hj; rw [mem_Icc] at hj
        exact ⟨p - j, mem_Icc.mpr (by omega), by omega⟩
      · intro j hj; rw [mem_Icc] at hj; rw [show p - (p - j) = j by omega]
    have hden : (p - 1).factorial = ∏ j ∈ Icc 1 h, (j * (p - j)) := by
      have hfac : (p - 1).factorial = ∏ j ∈ Icc 1 (p - 1), j := by
        clear hnum
        set m := p - 1
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [𝒲                 , ihm,
            show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by
              ext x; simp [mem_Icc]; omega,
            prod_insert (by simp)]
      rw [hfac, hsplit, prod_union hdisj, prod_mul_distrib]
      congr 1
      refine prod_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_Icc] at hj ⊢; omega
      · intro x hx y hy hxy; rw [mem_Icc] at hx hy; omega
      · intro j hj; rw [mem_Icc] at hj
        exact ⟨p - j, mem_Icc.mpr (by omega), by omega⟩
      · intro j hj; rw [mem_Icc] at hj; rw [show p - (p - j) = j by omega]
    rw [hnum, hden, 𝓓            , 𝓓            , ← prod_div_distrib]
    refine prod_congr rfl fun j hj => ?_
    rw [mem_Icc] at hj
    have hj0 : (j : ℚ) ≠ 0 := 𝓒.mpr                (by omega)
    have hjp0 : ((p - j : ℕ) : ℚ) ≠ 0 := 𝓒.mpr                (by omega)
    have hsub : ((p - j : ℕ) : ℚ) = (p : ℚ) - (j : ℚ) := 𝓮            (by omega)
    push_cast
    rw [hsub]
    have hjp0' : (p : ℚ) - (j : ℚ) ≠ 0 := by rwa [← hsub]
    field_simp [hj0, hjp0']
    ring
  have hQ_pos : ∀ n : ℕ, (0 : ℚ) < Q n := fun n => by
    refine prod_pos fun u _ => prod_pos fun j hj => ?_
    rw [mem_Icc] at hj
    have : (0 : ℚ) ≤ ((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2 := by positivity
    linarith
  -- Relate choose (a*p) (b*p) to choose a b via Q(b+c) / (Q(b) * Q(c))!
  have hchoose_eq : (𝒜          (a * p) (b * p) : ℚ) * (Q b * Q c) = (𝒜          a b : ℚ) * Q a := by
    have hnat_ap : 𝒜          (a * p) (b * p) * (b * p).factorial * (c * p).factorial = (a * p).factorial := by
      have h1 := 𝒞                                      (𝒯                    p hba)
      rw [show a * p - b * p = c * p by rw [← 𝓧          ]] at h1
      exact h1
    have hnat_a : 𝒜          a b * b.factorial * c.factorial = a.factorial := by
      exact 𝒞                                      hba
    have hsplit_a := factorial_split_nat p (by omega) a 0
    have hsplit_b := factorial_split_nat p (by omega) b 0
    have hsplit_c := factorial_split_nat p (by omega) c 0
    simp only [add_zero, Icc_eq_empty (by decide : ¬ 1 ≤ 0), prod_empty, mul_one] at hsplit_a hsplit_b hsplit_c
    have hQ_cast : ∀ n : ℕ,
        Q n * ((p - 1).factorial : ℚ) ^ n =
        ((∏ u ∈ range n, ∏ j ∈ Icc 1 (p - 1), (u * p + j) : ℕ) : ℚ) := by
      intro n
      simp only [Q, hf_eq, prod_div_distrib, prod_const, card_range, 𝓓            ]
      have hF0 : ((p - 1).factorial : ℚ) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast 𝓁                     _)
      field_simp [hF0]
    have hF0 : ((p - 1).factorial : ℚ) ^ a ≠ 0 := pow_ne_zero a (by exact_mod_cast 𝓁                     _)
    have hp0 : (p : ℚ) ^ a ≠ 0 := pow_ne_zero a (by exact_mod_cast hp.ne_zero)
    have hbf0 : (b.factorial : ℚ) ≠ 0 := by exact_mod_cast 𝓁                     b
    have hcf0 : (c.factorial : ℚ) ≠ 0 := by exact_mod_cast 𝓁                     c
    have hmul_ne : (p : ℚ) ^ a * (b.factorial : ℚ) * (c.factorial : ℚ) * ((p - 1).factorial : ℚ) ^ a ≠ 0 := by
      positivity
    apply mul_left_cancel₀ hmul_ne
    have hpow_p : (p : ℚ) ^ b * (p : ℚ) ^ c = (p : ℚ) ^ a := by rw [← pow_add, ← ha_eq]
    have hpow_F : ((p - 1).factorial : ℚ) ^ b * ((p - 1).factorial : ℚ) ^ c = ((p - 1).factorial : ℚ) ^ a := by
      rw [← pow_add, ← ha_eq]
    have hqa : ((a * p).factorial : ℚ) = (p : ℚ) ^ a * (a.factorial : ℚ) * (Q a * ((p - 1).factorial : ℚ) ^ a) := by
      rw [hsplit_a, hQ_cast a]; push_cast; rfl
    have hqb : ((b * p).factorial : ℚ) = (p : ℚ) ^ b * (b.factorial : ℚ) * (Q b * ((p - 1).factorial : ℚ) ^ b) := by
      rw [hsplit_b, hQ_cast b]; push_cast; rfl
    have hqc : ((c * p).factorial : ℚ) = (p : ℚ) ^ c * (c.factorial : ℚ) * (Q c * ((p - 1).factorial : ℚ) ^ c) := by
      rw [hsplit_c, hQ_cast c]; push_cast; rfl
    have hnat_ap_q : (𝒜          (a * p) (b * p) : ℚ) * ((b * p).factorial : ℚ) * ((c * p).factorial : ℚ) =
        ((a * p).factorial : ℚ) := by exact_mod_cast hnat_ap
    have hnat_a_q : (𝒜          a b : ℚ) * (b.factorial : ℚ) * (c.factorial : ℚ) = (a.factorial : ℚ) := by
      exact_mod_cast hnat_a
    calc (p : ℚ) ^ a * (b.factorial : ℚ) * (c.factorial : ℚ) * ((p - 1).factorial : ℚ) ^ a *
            ((𝒜          (a * p) (b * p) : ℚ) * (Q b * Q c))
        = (𝒜          (a * p) (b * p) : ℚ) *
            ((p : ℚ) ^ b * (b.factorial : ℚ) * (Q b * ((p - 1).factorial : ℚ) ^ b)) *
            ((p : ℚ) ^ c * (c.factorial : ℚ) * (Q c * ((p - 1).factorial : ℚ) ^ c)) := by
            rw [← hpow_p, ← hpow_F]; ring
      _ = (𝒜          (a * p) (b * p) : ℚ) * ((b * p).factorial : ℚ) * ((c * p).factorial : ℚ) := by
            rw [← hqb, ← hqc]
      _ = ((a * p).factorial : ℚ) := hnat_ap_q
      _ = (p : ℚ) ^ a * (a.factorial : ℚ) * (Q a * ((p - 1).factorial : ℚ) ^ a) := hqa
      _ = (p : ℚ) ^ a * ((𝒜          a b : ℚ) * (b.factorial : ℚ) * (c.factorial : ℚ)) *
            (Q a * ((p - 1).factorial : ℚ) ^ a) := by rw [← hnat_a_q]
      _ = (p : ℚ) ^ a * (b.factorial : ℚ) * (c.factorial : ℚ) * ((p - 1).factorial : ℚ) ^ a *
            ((𝒜          a b : ℚ) * Q a) := by ring
  -- Now prove PDiv p K (Q a / (Q b * Q c) - 1) where K = 3 + ea + eb + ec!
  set K := 3 + ea + eb + ec
  have hf_pdiv : ∀ (u : ℕ) (j : ℕ), j ∈ Icc 1 h →
      PDiv p 2 (((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2) := by
    intro u j hj
    rw [mem_Icc] at hj
    have hcop_j : Nat.Coprime j p :=
      (hp.coprime_iff_not_dvd.mpr (𝓈                        (by omega) (by omega))).symm
    have hcop_pj : Nat.Coprime (p - j) p :=
      (hp.coprime_iff_not_dvd.mpr (𝓈                        (by omega) (by omega))).symm
    have h1 : PDiv p 2 (((u * (u + 1) : ℕ) : ℚ) * (p : ℚ) ^ 2) := by
      exact ⟨((u * (u + 1) : ℕ) : ℤ), 1, 𝒹                    p, by push_cast; ring⟩
    have hrew : ((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2 =
        (((u * (u + 1) : ℕ) : ℚ) * (p : ℚ) ^ 2) / ((j * (p - j) : ℕ) : ℚ) := by ring
    rw [hrew]
    exact h1.div_nat_coprime (hcop_j.mul_left hcop_pj)
  have hQ_log : ∀ n : ℕ,
      PDiv p 2 (Q n - 1) ∧
      PDiv p K (logM K (Q n - 1) -
        ∑ m ∈ Icc 1 K,
          ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) *
          (∑ j ∈ Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ m) *
          (p : ℚ) ^ (2 * m) * Sm m n) := by
    intro n
    have hinner : ∀ u : ℕ,
        PDiv p 2 (f u - 1) ∧
        PDiv p K (logM K (f u - 1) -
          ∑ j ∈ Icc 1 h,
            logM K (((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2)) :=
      fun u => logM_prod (M := K) hp (Icc 1 h) _ (hf_pdiv u)
    have houter := logM_prod (M := K) hp (range n) (fun u => f u - 1) (fun u _ => (hinner u).1)
    have hprod_eq : (∏ u ∈ range n, (1 + (f u - 1))) = Q n := by
      simp [Q]
    rw [hprod_eq] at houter
    refine ⟨houter.1, ?_⟩
    have hsum_eq : ∑ u ∈ range n, ∑ j ∈ Icc 1 h,
          logM K (((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2) =
        ∑ m ∈ Icc 1 K,
          ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) *
          (∑ j ∈ Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ m) *
          (p : ℚ) ^ (2 * m) * Sm m n := by
      simp only [logM, Sm]
      calc ∑ u ∈ range n, ∑ j ∈ Icc 1 h, ∑ m ∈ Icc 1 K,
              ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) *
              (((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2) ^ m
          = ∑ u ∈ range n, ∑ m ∈ Icc 1 K, ∑ j ∈ Icc 1 h,
              ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) *
              (((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2) ^ m := by
                refine sum_congr rfl fun u _ => sum_comm
        _ = ∑ m ∈ Icc 1 K, ∑ u ∈ range n, ∑ j ∈ Icc 1 h,
              ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) *
              (((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2) ^ m := sum_comm
        _ = _ := by
              refine sum_congr rfl fun m _ => ?_
              simp only [mul_sum, sum_mul]
              refine sum_congr rfl fun u _ => sum_congr rfl fun j _ => ?_
              rw [mul_pow, div_pow, ← pow_mul]
              ring
    have hcomb : logM K (Q n - 1) -
          ∑ m ∈ Icc 1 K,
            ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) *
            (∑ j ∈ Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ m) *
            (p : ℚ) ^ (2 * m) * Sm m n =
        (logM K (Q n - 1) - ∑ u ∈ range n, logM K (f u - 1)) +
        ∑ u ∈ range n, (logM K (f u - 1) -
          ∑ j ∈ Icc 1 h,
            logM K (((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2)) := by
      rw [sum_sub_distrib, hsum_eq]; ring
    rw [hcomb]
    exact houter.2.add hp (PDiv.sum hp _ _ fun u _ => (hinner u).2)
  set q : ℚ := Q a / (Q b * Q c) - 1
  have hQbc_ne : Q b * Q c ≠ 0 := mul_ne_zero (hQ_pos b).ne' (hQ_pos c).ne'
  have hq2 : PDiv p 2 q := by
    have hQa2 := (hQ_log a).1
    have hQb2 := (hQ_log b).1
    have hQc2 := (hQ_log c).1
    have hbc_sub : PDiv p 2 (Q b * Q c - 1) := by
      have : Q b * Q c - 1 = (Q b - 1) + (Q c - 1) + (Q b - 1) * (Q c - 1) := by ring
      rw [this]
      exact (hQb2.add hp hQc2).add hp ((hQb2.mul hQc2).mono (by decide))
    have hnum : PDiv p 2 (Q a - Q b * Q c) := by
      have : Q a - Q b * Q c = (Q a - 1) - (Q b * Q c - 1) := by ring
      rw [this]; exact hQa2.sub hp hbc_sub
    -- Q b * Q c has numerator coprime to p since Q b * Q c ≡ 1 mod p^2!
    rcases hbc_sub with ⟨a_bc, b_bc, hcop_bc, heq_bc⟩
    have hbc_val : Q b * Q c = ((b_bc : ℤ) + a_bc * (p : ℤ) ^ 2 : ℤ) / (b_bc : ℚ) := by
      have hb0 : (b_bc : ℚ) ≠ 0 := by
        intro h0; have : b_bc = 0 := by exact_mod_cast h0
        subst this; exact hp.ne_one (by simpa using hcop_bc)
      have h1 : Q b * Q c = 1 + (a_bc : ℚ) * (p : ℚ) ^ 2 / (b_bc : ℚ) := by linarith
      rw [h1]; push_cast; field_simp [hb0]
    set num_bc : ℤ := (b_bc : ℤ) + a_bc * (p : ℤ) ^ 2
    have hnum_pos : 0 < num_bc := by
      have hbc_pos : (0 : ℚ) < Q b * Q c := mul_pos (hQ_pos b) (hQ_pos c)
      have hb_pos' : (0 : ℚ) < (b_bc : ℚ) := by
        have : b_bc ≠ 0 := by intro h0; subst h0; exact hp.ne_one (by simpa using hcop_bc)
        positivity
      have : (0 : ℚ) < (num_bc : ℚ) := by
        have h1 : (num_bc : ℚ) = (Q b * Q c) * (b_bc : ℚ) := by
          rw [hbc_val]; field_simp [hb_pos'.ne']
        rw [h1]; exact mul_pos hbc_pos hb_pos'
      exact_mod_cast this
    have hnum_cop : Nat.Coprime num_bc.toNat p := by
      rw [𝒴               , hp.coprime_iff_not_dvd]
      intro hd
      have hd_z : (p : ℤ) ∣ num_bc := by
        have h1 : (num_bc.toNat : ℤ) = num_bc := 𝔍                   hnum_pos.le
        rw [← h1]; exact_mod_cast hd
      have hd_b : (p : ℤ) ∣ (b_bc : ℤ) := by
        have h1 : (b_bc : ℤ) = num_bc - a_bc * (p : ℤ) ^ 2 := by simp [num_bc]
        rw [h1]
        exact dvd_sub hd_z (dvd_mul_of_dvd_right (dvd_pow_self _ two_ne_zero) _)
      have hd_bn : p ∣ b_bc := by exact_mod_cast hd_b
      exact hp.ne_one (𝔈.mp           (hcop_bc.gcd_eq_one ▸ 𝔙           hd_bn dvd_rfl))
    have hq_rew : q = (Q a - Q b * Q c) * (b_bc : ℚ) / (num_bc.toNat : ℚ) := by
      have h1 : (num_bc.toNat : ℚ) = (num_bc : ℚ) := by exact_mod_cast 𝔍                   hnum_pos.le
      rw [h1]
      have hnum_ne : (num_bc : ℚ) ≠ 0 := by exact_mod_cast hnum_pos.ne'
      have hb_ne : (b_bc : ℚ) ≠ 0 := by
        intro h0; have : b_bc = 0 := by exact_mod_cast h0
        subst this; exact hp.ne_one (by simpa using hcop_bc)
      simp only [q]
      rw [hbc_val]
      field_simp [hnum_ne, hb_ne]
    rw [hq_rew]
    exact (hnum.mul (PDiv.natCast p b_bc)).div_nat_coprime hnum_cop
  have hlog_q : PDiv p K (logM K q) := by
    have hQa_eq : Q a - 1 = q + (Q b * Q c - 1) + q * (Q b * Q c - 1) := by
      have h1 : Q a = (1 + q) * (Q b * Q c) := by
        simp only [q]
        field_simp [(hQ_pos b).ne', (hQ_pos c).ne']
        ring
      linarith
    have hQbc_eq : Q b * Q c - 1 = (Q b - 1) + (Q c - 1) + (Q b - 1) * (Q c - 1) := by ring
    have hbc2 : PDiv p 2 (Q b * Q c - 1) := by
      rw [hQbc_eq]
      exact ((hQ_log b).1.add hp (hQ_log c).1).add hp (((hQ_log b).1.mul (hQ_log c).1).mono (by decide))
    have hadd1 := logM_mul (M := K) hp hq2 hbc2
    rw [← hQa_eq] at hadd1
    have hadd2 := logM_mul (M := K) hp (hQ_log b).1 (hQ_log c).1
    rw [← hQbc_eq] at hadd2
    have hlog_diff : PDiv p K (logM K (Q a - 1) - logM K (Q b - 1) - logM K (Q c - 1)) := by
      set L := fun n => ∑ m ∈ Icc 1 K,
        ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) *
        (∑ j ∈ Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ m) *
        (p : ℚ) ^ (2 * m) * Sm m n
      have hL_diff : PDiv p K (L a - L b - L c) := by
        simp only [L, ← sum_sub_distrib, ← mul_sub]
        refine PDiv.sum hp _ _ fun m hm => ?_
        rw [mem_Icc] at hm
        obtain ⟨z, hz⟩ := Sm_diff_dvd m b c
        rw [ha_eq]
        have hF0 : ((2 * m + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast 𝓁                     _
        have hSm_eq : Sm m (b + c) - Sm m b - Sm m c =
            ((b : ℚ) * (c : ℚ) * ((b + c : ℕ) : ℚ) * (z : ℚ)) / ((2 * m + 1).factorial : ℚ) := by
          rw [← hz]; field_simp [hF0]
        rw [hSm_eq]
        have hbc_abc : PDiv p (ea + eb + ec) ((b : ℚ) * (c : ℚ) * ((b + c : ℕ) : ℚ) * (z : ℚ)) := by
          have ha' : PDiv p ea ((b + c : ℕ) : ℚ) := PDiv.natCast_pow_dvd (by rwa [← ha_eq])
          have hb' : PDiv p eb (b : ℚ) := PDiv.natCast_pow_dvd hb
          have hc' : PDiv p ec (c : ℚ) := PDiv.natCast_pow_dvd hc
          have hz' : PDiv p 0 (z : ℚ) := PDiv.intCast p z
          have h1 := ((hb'.mul hc').mul ha').mul hz'
          simpa [𝔓            , 𝔖           , 𝔎                ] using h1
        have hJ : PDiv p 0 (∑ j ∈ Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ m) := by
          refine PDiv.sum hp _ _ fun j hj => ?_
          rw [mem_Icc] at hj
          have hcop_j : Nat.Coprime j p :=
            (hp.coprime_iff_not_dvd.mpr (𝓈                        (by omega) (by omega))).symm
          have hcop_pj : Nat.Coprime (p - j) p :=
            (hp.coprime_iff_not_dvd.mpr (𝓈                        (by omega) (by omega))).symm
          have hcop_m : Nat.Coprime ((j * (p - j)) ^ m) p := (hcop_j.mul_left hcop_pj).pow_left m
          simpa [𝒸           ] using (PDiv.natCast p 1).div_nat_coprime hcop_m
        by_cases hm1 : m = 1
        · subst hm1
          have hJ1 : PDiv p 1 (∑ j ∈ Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ 1) := by
            simpa only [pow_one] using pdiv_sum_pair_inv hp h5
          have h6cop : Nat.Coprime 6 p := by
            rw [𝒴               , hp.coprime_iff_not_dvd]
            intro hd
            rcases hp.dvd_mul.mp (show p ∣ 2 * 3 by simpa using hd) with h2 | h3
            · have := 𝒦             (by decide) h2; omega
            · have := 𝒦             (by decide) h3; omega
          have hp2 : PDiv p 2 ((p : ℚ) ^ (2 * 1)) := by
            exact ⟨1, 1, 𝒹                    p, by simp⟩
          have hrew : ((-1 : ℚ) ^ (1 - 1) / ((1 : ℕ) : ℚ)) *
                (∑ j ∈ Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ 1) * (p : ℚ) ^ (2 * 1) *
                ((b : ℚ) * (c : ℚ) * ((b + c : ℕ) : ℚ) * (z : ℚ) / ((2 * 1 + 1).factorial : ℚ)) =
              ((∑ j ∈ Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ 1) *
                (p : ℚ) ^ (2 * 1) * ((b : ℚ) * (c : ℚ) * ((b + c : ℕ) : ℚ) * (z : ℚ))) / (6 : ℕ) := by
            norm_num; ring
          rw [hrew]
          have hprod := (hJ1.mul hp2).mul hbc_abc
          have hk_eq : 1 + 2 + (ea + eb + ec) = K := by simp [K]; omega
          rw [hk_eq] at hprod
          exact hprod.div_nat_coprime h6cop
        · have hm2 : 2 ≤ m := by omega
          have hpm : PDiv p (2 * m) ((p : ℚ) ^ (2 * m)) :=
            ⟨1, 1, 𝒹                    p, by simp⟩
          have hsgn : PDiv p 0 ((-1 : ℚ) ^ (m - 1)) :=
            ⟨(-1 : ℤ) ^ (m - 1), 1, 𝒹                    p, by push_cast; ring⟩
          have hnum_all : PDiv p (2 * m + (ea + eb + ec))
              ((-1 : ℚ) ^ (m - 1) *
                (∑ j ∈ Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ m) *
                (p : ℚ) ^ (2 * m) * ((b : ℚ) * (c : ℚ) * ((b + c : ℕ) : ℚ) * (z : ℚ))) := by
            have h1 := ((hsgn.mul hJ).mul hpm).mul hbc_abc
            simpa using h1
          have hrew : ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) *
                (∑ j ∈ Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ m) * (p : ℚ) ^ (2 * m) *
                ((b : ℚ) * (c : ℚ) * ((b + c : ℕ) : ℚ) * (z : ℚ) / ((2 * m + 1).factorial : ℚ)) =
              ((-1 : ℚ) ^ (m - 1) *
                (∑ j ∈ Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ m) *
                (p : ℚ) ^ (2 * m) * ((b : ℚ) * (c : ℚ) * ((b + c : ℕ) : ℚ) * (z : ℚ))) /
              ((m * (2 * m + 1).factorial : ℕ) : ℚ) := by
            push_cast; ring
          rw [hrew]
          have : Fact p.Prime := ⟨hp⟩
          have hv_m := four_mul_padicValNat_le hp h5 (by omega : 0 < m)
          have hv_f := four_mul_padicValNat_factorial_le hp h5 (2 * m + 1)
          have hv_f4 : 4 * padicValNat p (2 * m + 1).factorial ≤ 2 * m + 1 := by
            have : 4 ≤ p - 1 := by omega
            nlinarith
          have hv_prod : padicValNat p (m * (2 * m + 1).factorial) =
              padicValNat p m + padicValNat p (2 * m + 1).factorial :=
            padicValNat.mul (by omega) (𝓁                     _)
          have hv_bound : padicValNat p (m * (2 * m + 1).factorial) + 3 ≤ 2 * m := by omega
          have hdiv := hnum_all.div_nat (d := m * (2 * m + 1).factorial) hp
            (𝓀           (by omega) (𝒱                 _)) (by omega)
          have hmono_le : K ≤ 2 * m + (ea + eb + ec) - padicValNat p (m * (2 * m + 1).factorial) := by
            simp only [K]; omega
          exact hdiv.mono hmono_le
      have hrew : logM K (Q a - 1) - logM K (Q b - 1) - logM K (Q c - 1) =
          (logM K (Q a - 1) - L a) - (logM K (Q b - 1) - L b) - (logM K (Q c - 1) - L c) +
          (L a - L b - L c) := by ring
      rw [hrew]
      exact (((hQ_log a).2.sub hp (hQ_log b).2).sub hp (hQ_log c).2).add hp hL_diff
    have hrew : logM K q =
        (logM K (Q a - 1) - logM K (Q b - 1) - logM K (Q c - 1)) -
        (logM K (Q a - 1) - logM K q - logM K (Q b * Q c - 1)) -
        (logM K (Q b * Q c - 1) - logM K (Q b - 1) - logM K (Q c - 1)) := by ring
    rw [hrew]
    exact (hlog_diff.sub hp hadd1).sub hp hadd2
  have hqK : PDiv p K q := PDiv_of_logM hp hq2 hlog_q
  have hdiff_eq : (((𝒜          (a * p) (b * p) : ℤ) - (𝒜          a b : ℤ) : ℤ) : ℚ) =
      (𝒜          a b : ℚ) * q := by
    have h1 : (𝒜          (a * p) (b * p) : ℚ) = (𝒜          a b : ℚ) * (Q a / (Q b * Q c)) := by
      calc (𝒜          (a * p) (b * p) : ℚ)
          = (𝒜          (a * p) (b * p) : ℚ) * (Q b * Q c) / (Q b * Q c) :=
            (mul_div_cancel_right₀ _ hQbc_ne).symm
        _ = (𝒜          a b : ℚ) * Q a / (Q b * Q c) := by rw [hchoose_eq]
        _ = (𝒜          a b : ℚ) * (Q a / (Q b * Q c)) := by ring
    push_cast
    rw [h1]
    simp only [q]; ring
  have hdiff_pdiv : PDiv p (3 + ea + eb + ec + e0)
      (((𝒜          (a * p) (b * p) : ℤ) - (𝒜          a b : ℤ) : ℤ) : ℚ) := by
    rw [hdiff_eq]
    have h0' : PDiv p e0 (𝒜          a b : ℚ) := PDiv.natCast_pow_dvd h0
    have hprod := h0'.mul hqK
    simpa [K, 𝔓            , 𝔖           , 𝔎                ] using hprod
  exact PDiv.int_dvd_of_pdiv hp hdiff_pdiv
end OMA_A364298_Jacobsthal


namespace OMA_A364298_Main

private noncomputable def balaRow (R n : ℕ) : ℕ :=
  let L : Polynomial ℕ := ∑ j ∈ range (n + 1),
    monomial j (n.choose j * (n + j).choose j)
  ∑ j ∈ range (n + 1), n.choose j * (L ^ R).coeff j

open OMA_A364298_Jacobsthal (jacobsthal_theorem)
private lemma factorial_split_nat (p : ℕ) (hp : 1 ≤ p) (q r : ℕ) :
    (q * p + r).factorial =
      p ^ q * q.factorial *
        (∏ u ∈ range q, ∏ j ∈ Icc 1 (p - 1), (u * p + j)) *
        (∏ j ∈ Icc 1 r, (q * p + j)) := by
  induction r with
  | zero =>
    simp only [add_zero, Icc_eq_empty (by decide : ¬ 1 ≤ 0), prod_empty, mul_one]
    induction q with
    | zero => simp
    | succ q ih =>
      have hstep : ((q + 1) * p).factorial =
          ((q + 1) * p) * (∏ j ∈ Icc 1 (p - 1), (q * p + j)) * (q * p).factorial := by
        have hrec : ∀ s : ℕ, (q * p + s).factorial =
            (∏ j ∈ Icc 1 s, (q * p + j)) * (q * p).factorial := by
          intro s
          induction s with
          | zero => simp
          | succ s ihs =>
            rw [show q * p + (s + 1) = (q * p + s) + 1 by omega, 𝒲                 , ihs,
              show Icc 1 (s + 1) = insert (s + 1) (Icc 1 s) by
                ext x; simp [mem_Icc]; omega,
              prod_insert (by simp)]
            ring
        have h1 := hrec (p - 1)
        have h2 : (q + 1) * p = (q * p + (p - 1)) + 1 := by rw [𝒷          , one_mul]; omega
        rw [h2, 𝒲                 , h1, ← h2]
        ring
      rw [hstep, ih, prod_range_succ, pow_succ, 𝒲                 ]
      ring
  | succ r ih =>
    rw [show q * p + (r + 1) = (q * p + r) + 1 by omega, 𝒲                 , ih,
      show Icc 1 (r + 1) = insert (r + 1) (Icc 1 r) by
        ext x; simp [mem_Icc]; omega,
      prod_insert (by simp)]
    ring
-- ============================================================
-- Section 1: PowerSeries ℤ identities for row R n and row R (N - 1)
-- ============================================================

private noncomputable def invOneSubX : PowerSeries ℤ := PowerSeries.mk (fun _ => 1)

private lemma coeff_invOneSubX (n : ℕ) : PowerSeries.coeff n invOneSubX = 1 := by
  simp [invOneSubX]
private lemma one_sub_X_mul_invOneSubX : (1 - PowerSeries.X) * invOneSubX = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, ← pow_one (PowerSeries.X : PowerSeries ℤ),
    PowerSeries.coeff_X_pow_mul']
  cases n with
  | zero => simp [coeff_invOneSubX]
  | succ n => simp [coeff_invOneSubX]
private lemma invOneSubX_pow_coeff (k n : ℕ) :
    PowerSeries.coeff n (invOneSubX ^ (k + 1)) = (𝒜          (n + k) k : ℤ) := by
  induction k generalizing n with
  | zero => simp [coeff_invOneSubX]
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hterm : ∀ i ∈ range (n + 1),
        PowerSeries.coeff i (invOneSubX ^ (k + 1)) * PowerSeries.coeff (n - i) invOneSubX =
        (𝒜          (i + k) k : ℤ) := by
      intro i _
      rw [ih i, coeff_invOneSubX, mul_one]
    rw [sum_congr rfl hterm]
    clear hterm ih
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [sum_range_succ, ihn]
      have hch : 𝒜          (n + (k + 1)) (k + 1) + 𝒜          (n + 1 + k) k =
          𝒜          (n + 1 + (k + 1)) (k + 1) := by
        have h1 : n + 1 + (k + 1) = (n + k + 1) + 1 := by omega
        have h2 : n + (k + 1) = n + k + 1 := by omega
        have h3 : n + 1 + k = n + k + 1 := by omega
        rw [h1, h2, h3, add_comm]
        exact (Nat.choose_succ_succ (n + k + 1) k).symm
      exact_mod_cast hch
private lemma Y_pow_mul_invOneSubX_coeff (j n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.X * invOneSubX) ^ j * invOneSubX) = (𝒜          n j : ℤ) := by
  rw [mul_pow, mul_assoc, ← pow_succ, PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [invOneSubX_pow_coeff, 𝒢                  h]
  · rw [𝓍                        (by omega), 𝓉            ]
private noncomputable def Lps (n : ℕ) : PowerSeries ℤ :=
  ∑ j ∈ range (n + 1),
    PowerSeries.C ((n.choose j * (n + j).choose j : ℕ) : ℤ) * (PowerSeries.X * invOneSubX) ^ j

private noncomputable def A_poly (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ range (n + 1), C ((n.choose k ^ 2 : ℕ) : ℤ) * X ^ k

private noncomputable def B_poly (N : ℕ) : Polynomial ℤ :=
  ∑ k ∈ range N, C ((𝒜          (N + k - 1) k ^ 2 : ℕ) : ℤ) * X ^ k
private noncomputable def B_ps (N : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun k => ((𝒜          (N + k - 1) k ^ 2 : ℕ) : ℤ))
private lemma Lps_pow_mul_invOneSubX_coeff (R n : ℕ) :
    PowerSeries.coeff n (Lps n ^ R * invOneSubX) = (balaRow R n : ℤ) := by
  set Lnat : Polynomial ℕ := ∑ j ∈ range (n + 1),
    monomial j (n.choose j * (n + j).choose j)
  set Lint : Polynomial ℤ := Lnat.map (Nat.castRingHom ℤ)
  have hLps : Lps n = aeval (PowerSeries.X * invOneSubX) Lint := by
    simp only [Lps, Lint, Lnat, 𝔡                 , 𝔣                      , map_sum,
      𝔦                        , Algebra.smul_def, PowerSeries.algebraMap_eq]
    rfl
  have hpow : Lps n ^ R = aeval (PowerSeries.X * invOneSubX) (Lint ^ R) := by
    rw [hLps, map_pow]
  rw [hpow, aeval_eq_sum_range' (n := max ((Lint ^ R).natDegree + 1) (n + 1)) (by omega)]
  simp only [Algebra.smul_def, PowerSeries.algebraMap_eq, sum_mul, map_sum,
    mul_assoc, PowerSeries.coeff_C_mul, Y_pow_mul_invOneSubX_coeff]
  have hsub : range (n + 1) ⊆ range (max ((Lint ^ R).natDegree + 1) (n + 1)) := by
    intro j hj; rw [mem_range] at hj ⊢; omega
  rw [← sum_subset hsub]
  · simp only [balaRow, 𝓥           , 𝓇           ]
    refine sum_congr rfl fun j _ => ?_
    have hc : (Lint ^ R).coeff j = ((Lnat ^ R).coeff j : ℤ) := by
      simp only [Lint, ← 𝔢                 , 𝒶                   , eq_natCast]
    rw [hc, mul_comm]
  · intro j _ hnot
    rw [mem_range] at hnot
    rw [𝓍                        (by omega), 𝓉            , mul_zero]
private lemma Lps_eq_A_mul_invOneSubX_pow (n : ℕ) :
    Lps n = (A_poly n : PowerSeries ℤ) * invOneSubX ^ n := by
  have hpoly : (∑ j ∈ range (n + 1),
        C ((n.choose j * (n + j).choose j : ℕ) : ℤ) * X ^ j) =
      ∑ k ∈ range (n + 1),
        C ((n.choose k ^ 2 : ℕ) : ℤ) * X ^ k * (1 + X) ^ (n - k) := by
    ext j
    simp only [finsetSum_coeff, coeff_C_mul_X_pow]
    rw [sum_ite_eq]
    have hrhs : ∀ k ∈ range (n + 1),
        (C ((n.choose k ^ 2 : ℕ) : ℤ) * X ^ k * (1 + X) ^ (n - k)).coeff j =
        if k ≤ j then ((n.choose k ^ 2 * (n - k).choose (j - k) : ℕ) : ℤ) else 0 := by
      intro k _
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      split_ifs with hkj
      · rw [add_comm (1 : Polynomial ℤ) X, add_pow]
        simp only [one_pow, mul_one, finsetSum_coeff, coeff_mul_natCast,
          coeff_X_pow]
        have hsum_ite : ∀ i ∈ range (n - k + 1),
            (if j - k = i then (1 : ℤ) else 0) * ((n - k).choose i : ℤ) =
            if j - k = i then ((n - k).choose i : ℤ) else 0 := by
          intro i _
          by_cases h : j - k = i <;> simp [h]
        rw [sum_congr rfl hsum_ite, sum_ite_eq]
        split_ifs with hle
        · push_cast; ring
        · rw [mem_range] at hle
          rw [mul_zero, 𝓍                        (show n - k < j - k by omega), mul_zero, 𝓉            ]
      · rw [mul_zero]
    rw [sum_congr rfl hrhs]
    split_ifs with hjn
    · rw [mem_range] at hjn
      have hsum_cut : ∑ k ∈ range (n + 1),
            (if k ≤ j then ((n.choose k ^ 2 * (n - k).choose (j - k) : ℕ) : ℤ) else 0) =
          ∑ k ∈ range (j + 1), ((n.choose k ^ 2 * (n - k).choose (j - k) : ℕ) : ℤ) := by
        rw [← sum_subset (show range (j + 1) ⊆ range (n + 1) by
              intro k hk; rw [mem_range] at hk ⊢; omega)]
        · refine sum_congr rfl fun k hk => by rw [mem_range] at hk; rw [if_pos (by omega)]
        · intro k _ hnot; rw [mem_range] at hnot; rw [if_neg (by omega)]
      rw [hsum_cut, ← 𝓥           ]
      congr 1
      have hterm_nat : ∀ k ∈ range (j + 1),
          n.choose k ^ 2 * (n - k).choose (j - k) = n.choose j * (n.choose k * j.choose (j - k)) := by
        intro k hk
        rw [mem_range] at hk
        have hch : n.choose k * (n - k).choose (j - k) = n.choose j * j.choose k := by
          apply 𝓅                   
            (mul_pos (mul_pos (𝒱                 k) (𝒱                 (j - k))) (𝒱                 (n - j)))
          have h1 := 𝒞                                      (show k ≤ n by omega)
          have h2 := 𝒞                                      (show j - k ≤ n - k by omega)
          have h3 := 𝒞                                      (show j ≤ n by omega)
          have h4 := 𝒞                                      (show k ≤ j by omega)
          rw [show n - k - (j - k) = n - j by omega] at h2
          calc n.choose k * (n - k).choose (j - k) * (k.factorial * (j - k).factorial * (n - j).factorial)
              = n.choose k * k.factorial * ((n - k).choose (j - k) * (j - k).factorial * (n - j).factorial) := by ring
            _ = n.choose k * k.factorial * (n - k).factorial := by rw [h2]
            _ = n.factorial := h1
            _ = n.choose j * j.factorial * (n - j).factorial := h3.symm
            _ = n.choose j * (j.choose k * k.factorial * (j - k).factorial) * (n - j).factorial := by rw [h4]
            _ = n.choose j * j.choose k * (k.factorial * (j - k).factorial * (n - j).factorial) := by ring
        calc n.choose k ^ 2 * (n - k).choose (j - k)
            = n.choose k * (n.choose k * (n - k).choose (j - k)) := by ring
          _ = n.choose k * (n.choose j * j.choose k) := by rw [hch]
          _ = n.choose j * (n.choose k * j.choose (j - k)) := by
                rw [𝓎               (show k ≤ j by omega)]; ring
      rw [sum_congr rfl hterm_nat, ← mul_sum]
      congr 1
      rw [𝔏                , Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => n.choose a * j.choose b)]
    · rw [mem_range] at hjn
      symm
      refine sum_eq_zero fun k hk => ?_
      rw [mem_range] at hk
      split_ifs with hkj
      · rw [𝓍                        (show n - k < j - k by omega), mul_zero, 𝓉            ]
      · rfl
  have h1Y : 1 + PowerSeries.X * invOneSubX = invOneSubX := by
    have h := one_sub_X_mul_invOneSubX
    rw [sub_mul, one_mul] at h
    linear_combination -h
  have haev := congrArg (aeval (PowerSeries.X * invOneSubX)) hpoly
  simp only [map_sum, map_mul, map_pow, map_add, map_one, aeval_C, aeval_X,
    PowerSeries.algebraMap_eq, h1Y] at haev
  have hLHS : Lps n = ∑ j ∈ range (n + 1),
      PowerSeries.C ((n.choose j * (n + j).choose j : ℕ) : ℤ) * (PowerSeries.X * invOneSubX) ^ j := rfl
  rw [hLHS, haev]
  have hA_coe : (A_poly n : PowerSeries ℤ) =
      ∑ k ∈ range (n + 1), PowerSeries.C ((n.choose k ^ 2 : ℕ) : ℤ) * PowerSeries.X ^ k := by
    ext j
    simp only [coeff_coe, A_poly, finsetSum_coeff, coeff_C_mul_X_pow,
      map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    refine sum_congr rfl fun k _ => by split_ifs <;> simp
  rw [hA_coe, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [mul_pow, mul_assoc, mul_assoc, ← pow_add, 𝒳                   (by omega)]
  ring
private lemma row_eq_sum_A (R n : ℕ) :
    (balaRow R n : ℤ) =
      ∑ K ∈ range (n + 1),
        (𝒜          ((R + 1) * n - K) (R * n) : ℤ) * ((A_poly n) ^ R).coeff K := by
  rw [← Lps_pow_mul_invOneSubX_coeff, Lps_eq_A_mul_invOneSubX_pow, mul_pow, mul_assoc, ← pow_mul,
    mul_comm n R, ← pow_succ, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun K hK => ?_
  rw [mem_range] at hK
  dsimp only
  rw [invOneSubX_pow_coeff, show n - K + R * n = (R + 1) * n - K by
    have : (R + 1) * n = R * n + n := by ring
    omega,
    ← 𝔥                 , coeff_coe, mul_comm]
private lemma Lps_mul_invOneSubX_pow_eq_B (N : ℕ) (hN : 1 ≤ N) :
    Lps (N - 1) * invOneSubX ^ N = B_ps N := by
  ext k
  simp only [Lps, sum_mul, map_sum, mul_assoc, PowerSeries.coeff_C_mul]
  have hterm : ∀ j ∈ range (N - 1 + 1),
      (((N - 1).choose j * (N - 1 + j).choose j : ℕ) : ℤ) *
        PowerSeries.coeff k ((PowerSeries.X * invOneSubX) ^ j * invOneSubX ^ N) =
      if j ≤ k then (((N - 1).choose j * (N - 1 + j).choose j * (N + k - 1).choose (k - j) : ℕ) : ℤ)
      else 0 := by
    intro j _
    rw [mul_pow, mul_assoc, ← pow_add, PowerSeries.coeff_X_pow_mul']
    split_ifs with hjk
    · rw [show j + N = (j + N - 1) + 1 by omega, invOneSubX_pow_coeff,
        show k - j + (j + N - 1) = N + k - 1 by omega,
        ← 𝓎               (show j + N - 1 ≤ N + k - 1 by omega),
        show N + k - 1 - (j + N - 1) = k - j by omega]
      push_cast; ring
    · rw [mul_zero]
  rw [sum_congr rfl hterm]
  simp only [B_ps, PowerSeries.coeff_mk]
  have hcut : ∑ j ∈ range (N - 1 + 1),
        (if j ≤ k then (((N - 1).choose j * (N - 1 + j).choose j * (N + k - 1).choose (k - j) : ℕ) : ℤ)
         else 0) =
      ∑ j ∈ range (k + 1),
        (((N - 1).choose j * (N - 1 + j).choose j * (N + k - 1).choose (k - j) : ℕ) : ℤ) := by
    have hsub1 : range (min (N - 1) k + 1) ⊆ range (N - 1 + 1) := by
      intro j hj; rw [mem_range] at hj ⊢; omega
    have hsub2 : range (min (N - 1) k + 1) ⊆ range (k + 1) := by
      intro j hj; rw [mem_range] at hj ⊢; omega
    rw [← sum_subset hsub1, ← sum_subset hsub2]
    · refine sum_congr rfl fun j hj => by rw [mem_range] at hj; rw [if_pos (by omega)]
    · intro j hj hnot
      rw [mem_range] at hj hnot
      rw [𝓍                        (by omega), zero_mul, zero_mul, 𝓉            ]
    · intro j hj hnot
      rw [mem_range] at hj hnot
      rw [if_neg (by omega)]
  rw [hcut, ← 𝓥           ]
  congr 1
  have hterm_nat : ∀ j ∈ range (k + 1),
      (N - 1).choose j * (N - 1 + j).choose j * (N + k - 1).choose (k - j) =
      (N + k - 1).choose k * ((N - 1).choose j * k.choose (k - j)) := by
    intro j hj
    rw [mem_range] at hj
    have hch : (N - 1 + j).choose j * (N + k - 1).choose (k - j) =
        (N + k - 1).choose k * k.choose (k - j) := by
      apply 𝓅                   
        (mul_pos (mul_pos (𝒱                 j) (𝒱                 (k - j))) (𝒱                 (N - 1)))
      have h1 := 𝒞                                      (show j ≤ N - 1 + j by omega)
      have h2 := 𝒞                                      (show k - j ≤ N + k - 1 by omega)
      have h3 := 𝒞                                      (show k ≤ N + k - 1 by omega)
      have h4 := 𝒞                                      (show k - j ≤ k by omega)
      rw [show N - 1 + j - j = N - 1 by omega] at h1
      rw [show N + k - 1 - (k - j) = N - 1 + j by omega] at h2
      rw [show N + k - 1 - k = N - 1 by omega] at h3
      rw [show k - (k - j) = j by omega] at h4
      calc (N - 1 + j).choose j * (N + k - 1).choose (k - j) * (j.factorial * (k - j).factorial * (N - 1).factorial)
          = (N + k - 1).choose (k - j) * (k - j).factorial * ((N - 1 + j).choose j * j.factorial * (N - 1).factorial) := by ring
        _ = (N + k - 1).choose (k - j) * (k - j).factorial * (N - 1 + j).factorial := by rw [h1]
        _ = (N + k - 1).factorial := h2
        _ = (N + k - 1).choose k * k.factorial * (N - 1).factorial := h3.symm
        _ = (N + k - 1).choose k * (k.choose (k - j) * (k - j).factorial * j.factorial) * (N - 1).factorial := by rw [h4]
        _ = (N + k - 1).choose k * k.choose (k - j) * (j.factorial * (k - j).factorial * (N - 1).factorial) := by ring
    calc (N - 1).choose j * (N - 1 + j).choose j * (N + k - 1).choose (k - j)
        = (N - 1).choose j * ((N - 1 + j).choose j * (N + k - 1).choose (k - j)) := by ring
      _ = (N - 1).choose j * ((N + k - 1).choose k * k.choose (k - j)) := by rw [hch]
      _ = (N + k - 1).choose k * ((N - 1).choose j * k.choose (k - j)) := by ring
  rw [sum_congr rfl hterm_nat, ← mul_sum, sq]
  congr 1
  rw [show N + k - 1 = (N - 1) + k by omega, 𝔏                ,
      Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (N - 1).choose a * k.choose b)]
private lemma row_sub_one_eq_sum_B {R N : ℕ} (hR : 1 ≤ R) (hN : 1 ≤ N) :
    (balaRow R (N - 1) : ℤ) =
      ∑ K ∈ range N,
        (-1 : ℤ) ^ (N - 1 - K) * (𝒜          (R * N - 1) (N - 1 - K) : ℤ) *
          ((B_poly N) ^ R).coeff K := by
  have hL : Lps (N - 1) = (1 - PowerSeries.X) ^ N * B_ps N := by
    calc Lps (N - 1) = Lps (N - 1) * ((1 - PowerSeries.X) * invOneSubX) ^ N := by
            rw [one_sub_X_mul_invOneSubX, one_pow, mul_one]
      _ = (1 - PowerSeries.X) ^ N * (Lps (N - 1) * invOneSubX ^ N) := by rw [mul_pow]; ring
      _ = (1 - PowerSeries.X) ^ N * B_ps N := by rw [Lps_mul_invOneSubX_pow_eq_B N hN]
  have hRN : 1 ≤ R * N := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
  have hprod : Lps (N - 1) ^ R * invOneSubX = (1 - PowerSeries.X) ^ (R * N - 1) * (B_ps N) ^ R := by
    rw [hL, mul_pow, ← pow_mul, mul_comm N R]
    calc (1 - PowerSeries.X) ^ (R * N) * (B_ps N) ^ R * invOneSubX
        = (1 - PowerSeries.X) ^ (R * N - 1) * ((1 - PowerSeries.X) * invOneSubX) * (B_ps N) ^ R := by
            rw [← mul_assoc ((1 - PowerSeries.X) ^ (R * N - 1)), ← pow_succ, 𝒢                  hRN]
            ring
      _ = (1 - PowerSeries.X) ^ (R * N - 1) * (B_ps N) ^ R := by rw [one_sub_X_mul_invOneSubX, mul_one]
  rw [← Lps_pow_mul_invOneSubX_coeff, hprod, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one,
    show N - 1 + 1 = N by omega]
  dsimp only
  have htrunc : ∀ (D K : ℕ), K < N →
      PowerSeries.coeff K ((B_ps N) ^ D) = ((B_poly N) ^ D).coeff K := by
    intro D
    induction D with
    | zero =>
      intro K _
      simp [PowerSeries.coeff_one, coeff_one]
    | succ D ih =>
      intro K hK
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, coeff_mul,
        Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [ih i (by omega)]
      congr 1
      simp only [B_ps, B_poly, PowerSeries.coeff_mk, finsetSum_coeff,
        coeff_C_mul_X_pow]
      rw [sum_ite_eq, if_pos (mem_range.mpr (by omega))]
  have h1X_coeff : ∀ s : ℕ, PowerSeries.coeff s ((1 - PowerSeries.X : PowerSeries ℤ) ^ (R * N - 1)) =
      (-1 : ℤ) ^ s * (𝒜          (R * N - 1) s : ℤ) := by
    intro s
    have hpoly : PowerSeries.coeff s ((1 - PowerSeries.X : PowerSeries ℤ) ^ (R * N - 1)) =
        ((1 - X : Polynomial ℤ) ^ (R * N - 1)).coeff s := by
      have h1 : (1 - PowerSeries.X : PowerSeries ℤ) ^ (R * N - 1) =
          coeToPowerSeries.ringHom ((1 - X : Polynomial ℤ) ^ (R * N - 1)) := by
        simp [coeToPowerSeries.ringHom]
      rw [h1]
      exact coeff_coe _ s
    rw [hpoly, sub_eq_add_neg, add_comm (1 : Polynomial ℤ), add_pow]
    simp only [one_pow, mul_one, finsetSum_coeff, coeff_mul_natCast]
    have hterm : ∀ i ∈ range (R * N - 1 + 1),
        ((-X : Polynomial ℤ) ^ i).coeff s * ((R * N - 1).choose i : ℤ) =
        if s = i then (-1 : ℤ) ^ i * ((R * N - 1).choose i : ℤ) else 0 := by
      intro i _
      rw [show (-X : Polynomial ℤ) = C (-1) * X by simp,
        mul_pow, ← map_pow, coeff_C_mul_X_pow]
      by_cases h : s = i <;> simp [h]
    rw [sum_congr rfl hterm, sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [mem_range] at h
      rw [𝓍                        (by omega), 𝓉            , mul_zero]
  have hswap : ∑ K ∈ range N,
        PowerSeries.coeff K ((1 - PowerSeries.X : PowerSeries ℤ) ^ (R * N - 1)) *
        PowerSeries.coeff (N - 1 - K) ((B_ps N) ^ R) =
      ∑ K ∈ range N,
        PowerSeries.coeff (N - 1 - K) ((1 - PowerSeries.X : PowerSeries ℤ) ^ (R * N - 1)) *
        PowerSeries.coeff K ((B_ps N) ^ R) := by
    refine sum_bij (fun K _ => N - 1 - K) ?_ ?_ ?_ ?_
    · intro K hK; rw [mem_range] at hK ⊢; omega
    · intro a ha b hb hab; rw [mem_range] at ha hb; omega
    · intro K hK; rw [mem_range] at hK
      exact ⟨N - 1 - K, mem_range.mpr (by omega), by omega⟩
    · intro K hK; rw [mem_range] at hK; rw [show N - 1 - (N - 1 - K) = K by omega]
  rw [hswap]
  refine sum_congr rfl fun K hK => ?_
  rw [mem_range] at hK
  rw [h1X_coeff, htrunc R K hK]
-- ============================================================
-- Section 2: Binomial reductions mod p^e
-- ============================================================
private lemma prod_Icc_shift_split (p q t : ℕ) (hp : 1 ≤ p) (f : ℕ → ℕ) :
    ∏ j ∈ Icc 1 (q * p + t), f j =
      (∏ i ∈ Icc 1 q, f (i * p)) *
      (∏ u ∈ range q, ∏ s ∈ Icc 1 (p - 1), f (u * p + s)) *
      (∏ s ∈ Icc 1 t, f (q * p + s)) := by
  induction t with
  | zero =>
    simp only [add_zero, Icc_eq_empty (by decide : ¬ 1 ≤ 0), prod_empty, mul_one]
    induction q with
    | zero => simp
    | succ q ih =>
      have hstep : ∏ j ∈ Icc 1 ((q + 1) * p), f j =
          f ((q + 1) * p) * (∏ s ∈ Icc 1 (p - 1), f (q * p + s)) *
          ∏ j ∈ Icc 1 (q * p), f j := by
        have hrec : ∀ s : ℕ, ∏ j ∈ Icc 1 (q * p + s), f j =
            (∏ r ∈ Icc 1 s, f (q * p + r)) * ∏ j ∈ Icc 1 (q * p), f j := by
          intro s
          induction s with
          | zero => simp
          | succ s ihs =>
            rw [show Icc 1 (q * p + (s + 1)) = insert (q * p + (s + 1)) (Icc 1 (q * p + s)) by
                  ext x; simp [mem_Icc]; omega,
                prod_insert (by simp [mem_Icc]), ihs,
                show Icc 1 (s + 1) = insert (s + 1) (Icc 1 s) by
                  ext x; simp [mem_Icc]; omega,
                prod_insert (by simp)]
            ring
        have h1 := hrec (p - 1)
        have h2 : (q + 1) * p = (q * p + (p - 1)) + 1 := by rw [𝒷          , one_mul]; omega
        rw [show Icc 1 ((q + 1) * p) = insert ((q + 1) * p) (Icc 1 (q * p + (p - 1))) by
              ext x; simp [mem_Icc]; omega,
            prod_insert (by simp [mem_Icc]; omega), h1]
        ring
      rw [hstep, ih, prod_range_succ,
        show Icc 1 (q + 1) = insert (q + 1) (Icc 1 q) by
          ext x; simp [mem_Icc]; omega,
        prod_insert (by simp)]
      ring
  | succ t ih =>
    rw [show Icc 1 (q * p + (t + 1)) = insert (q * p + (t + 1)) (Icc 1 (q * p + t)) by
          ext x; simp [mem_Icc]; omega,
        prod_insert (by simp [mem_Icc]), ih,
        show Icc 1 (t + 1) = insert (t + 1) (Icc 1 t) by
          ext x; simp [mem_Icc]; omega,
        prod_insert (by simp)]
    ring
private lemma choose_add_mul_factorial (A k : ℕ) :
    𝒜          (A + k) k * k.factorial = ∏ j ∈ Icc 1 k, (A + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := 𝒞                                      (show k + 1 ≤ A + (k + 1) by omega)
    rw [show A + (k + 1) - (k + 1) = A by omega] at h1
    have h2 : (A + (k + 1)).factorial = (∏ j ∈ Icc 1 (k + 1), (A + j)) * A.factorial := by
      clear h1 ih
      induction k with
      | zero => simp [𝒲                 ]
      | succ k ihk =>
        rw [show A + (k + 1 + 1) = (A + (k + 1)) + 1 by omega, 𝒲                 , ihk,
          show Icc 1 (k + 2) = insert (k + 2) (Icc 1 (k + 1)) by
            ext x; simp [mem_Icc]; omega,
          prod_insert (by simp)]
        ring
    apply 𝓅                    (𝒱                 A)
    calc 𝒜          (A + (k + 1)) (k + 1) * (k + 1).factorial * A.factorial
        = (A + (k + 1)).factorial := h1
      _ = (∏ j ∈ Icc 1 (k + 1), (A + j)) * A.factorial := h2
private lemma choose_sub_one_mul_factorial (B k : ℕ) (hk : k < B) :
    𝒜          (B - 1) k * k.factorial = ∏ j ∈ Icc 1 k, (B - j) := by
  have h1 := 𝒞                                      (show k ≤ B - 1 by omega)
  have h2 : (B - 1).factorial = (∏ j ∈ Icc 1 k, (B - j)) * (B - 1 - k).factorial := by
    clear h1
    induction k with
    | zero => simp
    | succ k ihk =>
      have hih := ihk (by omega)
      rw [show B - 1 - k = (B - 1 - (k + 1)) + 1 by omega, 𝒲                 ] at hih
      rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
            ext x; simp [mem_Icc]; omega,
          prod_insert (by simp), show B - (k + 1) = B - 1 - (k + 1) + 1 by omega]
      linarith
  apply 𝓅                    (𝒱                 (B - 1 - k))
  calc 𝒜          (B - 1) k * k.factorial * (B - 1 - k).factorial
      = (B - 1).factorial := h1
    _ = (∏ j ∈ Icc 1 k, (B - j)) * (B - 1 - k).factorial := h2
private lemma choose_add_mod_pe {p e A A' q t : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hA : A = A' * p) (hAp : p ^ e ∣ A) (ht : t < p) :
    (𝒜          (A + q * p + t) (q * p + t) : ZMod (p ^ e)) =
      (𝒜          (A' + q) q : ZMod (p ^ e)) := by
  have hnat : 𝒜          (A + (q * p + t)) (q * p + t) *
        ((∏ u ∈ range q, ∏ s ∈ Icc 1 (p - 1), (u * p + s)) *
         (∏ s ∈ Icc 1 t, (q * p + s))) =
      𝒜          (A' + q) q *
        ((∏ u ∈ range q, ∏ s ∈ Icc 1 (p - 1), (A + (u * p + s))) *
         (∏ s ∈ Icc 1 t, (A + (q * p + s)))) := by
    apply 𝓋                   (mul_pos (pow_pos hp.pos q) (𝒱                 q))
    have h1 := choose_add_mul_factorial A (q * p + t)
    have h2 := factorial_split_nat p hp.one_le q t
    have h3 := prod_Icc_shift_split p q t hp.one_le (fun j => A + j)
    have h4 : ∏ i ∈ Icc 1 q, (A + i * p) = p ^ q * (𝒜          (A' + q) q * q.factorial) := by
      have hpq : p ^ q = ∏ _i ∈ Icc 1 q, p := by
        rw [prod_const, 𝓰           ]; congr 1
      rw [choose_add_mul_factorial A' q, hpq, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => by rw [hA]; ring
    calc p ^ q * q.factorial * (𝒜          (A + (q * p + t)) (q * p + t) *
            ((∏ u ∈ range q, ∏ s ∈ Icc 1 (p - 1), (u * p + s)) *
             (∏ s ∈ Icc 1 t, (q * p + s))))
        = 𝒜          (A + (q * p + t)) (q * p + t) * (q * p + t).factorial := by rw [h2]; ring
      _ = ∏ j ∈ Icc 1 (q * p + t), (A + j) := h1
      _ = (∏ i ∈ Icc 1 q, (A + i * p)) *
            (∏ u ∈ range q, ∏ s ∈ Icc 1 (p - 1), (A + (u * p + s))) *
            (∏ s ∈ Icc 1 t, (A + (q * p + s))) := h3
      _ = p ^ q * q.factorial * (𝒜          (A' + q) q *
            ((∏ u ∈ range q, ∏ s ∈ Icc 1 (p - 1), (A + (u * p + s))) *
             (∏ s ∈ Icc 1 t, (A + (q * p + s))))) := by rw [h4]; ring
  set U := (∏ u ∈ range q, ∏ s ∈ Icc 1 (p - 1), (u * p + s)) *
    (∏ s ∈ Icc 1 t, (q * p + s))
  have hU_cop : Nat.Coprime U (p ^ e) := by
    refine (𝓻                    ?_ ?_).pow_right e
    · refine 𝒿                     fun u _ => 𝒿                     fun s hs => ?_
      rw [mem_Icc] at hs
      rw [𝒴               , hp.coprime_iff_not_dvd]
      intro hd; have : p ∣ s := (𝒽                 (dvd_mul_left p u)).mp hd
      have := 𝒦             (by omega) this; omega
    · refine 𝒿                     fun s hs => ?_
      rw [mem_Icc] at hs
      rw [𝒴               , hp.coprime_iff_not_dvd]
      intro hd; have : p ∣ s := (𝒽                 (dvd_mul_left p q)).mp hd
      have := 𝒦             (by omega) this; omega
  have hU_unit : IsUnit (U : ZMod (p ^ e)) := (𝓃                       U (p ^ e)).mpr hU_cop
  have hA0 : (A : ZMod (p ^ e)) = 0 := (𝒬                        A (p ^ e)).mpr hAp
  have hcast := congrArg (fun n : ℕ => (n : ZMod (p ^ e))) hnat
  simp only [𝓇           , 𝓓            , 𝓦           , hA0, zero_add] at hcast
  rw [add_assoc]
  exact hU_unit.mul_right_cancel (by simpa [U, 𝓇           , 𝓓            ] using hcast)
private lemma choose_sub_one_mod_pe {p e B B' q t : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hB : B = B' * p) (hBp : p ^ e ∣ B) (ht : t < p) (hqt : q * p + t < B) :
    (𝒜          (B - 1) (q * p + t) : ZMod (p ^ e)) =
      (-1 : ZMod (p ^ e)) ^ (q * (p - 1) + t) * (𝒜          (B' - 1) q : ZMod (p ^ e)) := by
  have hqB' : q < B' := by
    have : q * p < B' * p := by omega
    exact 𝓏                          this
  have hnat : 𝒜          (B - 1) (q * p + t) *
        ((∏ u ∈ range q, ∏ s ∈ Icc 1 (p - 1), (u * p + s)) *
         (∏ s ∈ Icc 1 t, (q * p + s))) =
      𝒜          (B' - 1) q *
        ((∏ u ∈ range q, ∏ s ∈ Icc 1 (p - 1), (B - (u * p + s))) *
         (∏ s ∈ Icc 1 t, (B - (q * p + s)))) := by
    apply 𝓋                   (mul_pos (pow_pos hp.pos q) (𝒱                 q))
    have h1 := choose_sub_one_mul_factorial B (q * p + t) hqt
    have h2 := factorial_split_nat p hp.one_le q t
    have h3 := prod_Icc_shift_split p q t hp.one_le (fun j => B - j)
    have h4 : ∏ i ∈ Icc 1 q, (B - i * p) = p ^ q * (𝒜          (B' - 1) q * q.factorial) := by
      have hpq : p ^ q = ∏ _i ∈ Icc 1 q, p := by
        rw [prod_const, 𝓰           ]; congr 1
      rw [choose_sub_one_mul_factorial B' q hqB', hpq, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => by rw [hB, ← 𝓧          ]; ring
    calc p ^ q * q.factorial * (𝒜          (B - 1) (q * p + t) *
            ((∏ u ∈ range q, ∏ s ∈ Icc 1 (p - 1), (u * p + s)) *
             (∏ s ∈ Icc 1 t, (q * p + s))))
        = 𝒜          (B - 1) (q * p + t) * (q * p + t).factorial := by rw [h2]; ring
      _ = ∏ j ∈ Icc 1 (q * p + t), (B - j) := h1
      _ = (∏ i ∈ Icc 1 q, (B - i * p)) *
            (∏ u ∈ range q, ∏ s ∈ Icc 1 (p - 1), (B - (u * p + s))) *
            (∏ s ∈ Icc 1 t, (B - (q * p + s))) := h3
      _ = p ^ q * q.factorial * (𝒜          (B' - 1) q *
            ((∏ u ∈ range q, ∏ s ∈ Icc 1 (p - 1), (B - (u * p + s))) *
             (∏ s ∈ Icc 1 t, (B - (q * p + s))))) := by rw [h4]; ring
  set U := (∏ u ∈ range q, ∏ s ∈ Icc 1 (p - 1), (u * p + s)) *
    (∏ s ∈ Icc 1 t, (q * p + s))
  have hU_cop : Nat.Coprime U (p ^ e) := by
    refine (𝓻                    ?_ ?_).pow_right e
    · refine 𝒿                     fun u _ => 𝒿                     fun s hs => ?_
      rw [mem_Icc] at hs
      rw [𝒴               , hp.coprime_iff_not_dvd]
      intro hd; have : p ∣ s := (𝒽                 (dvd_mul_left p u)).mp hd
      have := 𝒦             (by omega) this; omega
    · refine 𝒿                     fun s hs => ?_
      rw [mem_Icc] at hs
      rw [𝒴               , hp.coprime_iff_not_dvd]
      intro hd; have : p ∣ s := (𝒽                 (dvd_mul_left p q)).mp hd
      have := 𝒦             (by omega) this; omega
  have hU_unit : IsUnit (U : ZMod (p ^ e)) := (𝓃                       U (p ^ e)).mpr hU_cop
  have hB0 : (B : ZMod (p ^ e)) = 0 := (𝒬                        B (p ^ e)).mpr hBp
  have hcast := congrArg (fun n : ℕ => (n : ZMod (p ^ e))) hnat
  simp only [𝓇           , 𝓓            ] at hcast
  have hneg1 : (∏ u ∈ range q, ∏ s ∈ Icc 1 (p - 1), ((B - (u * p + s) : ℕ) : ZMod (p ^ e))) =
      (-1 : ZMod (p ^ e)) ^ (q * (p - 1)) *
      (∏ u ∈ range q, ∏ s ∈ Icc 1 (p - 1), ((u * p + s : ℕ) : ZMod (p ^ e))) := by
    have hinner : ∀ u ∈ range q,
        (∏ s ∈ Icc 1 (p - 1), ((B - (u * p + s) : ℕ) : ZMod (p ^ e))) =
        (-1 : ZMod (p ^ e)) ^ (p - 1) * ∏ s ∈ Icc 1 (p - 1), ((u * p + s : ℕ) : ZMod (p ^ e)) := by
      intro u hu
      rw [mem_range] at hu
      have hterm : ∀ s ∈ Icc 1 (p - 1),
          ((B - (u * p + s) : ℕ) : ZMod (p ^ e)) = (-1 : ZMod (p ^ e)) * ((u * p + s : ℕ) : ZMod (p ^ e)) := by
        intro s hs
        rw [mem_Icc] at hs
        have hlt : u * p + s ≤ B := by
          have h1 : u * p + s < (u + 1) * p := by rw [𝒷          , one_mul]; omega
          have h2 : (u + 1) * p ≤ q * p := 𝒯                    p (by omega)
          omega
        rw [𝓮            hlt, hB0, zero_sub, neg_one_mul]
      rw [prod_congr rfl hterm, prod_mul_distrib, prod_const, 𝓰           ,
        show p - 1 + 1 - 1 = p - 1 by have := hp.two_le; omega]
    rw [prod_congr rfl hinner, prod_mul_distrib, prod_const, card_range,
      ← pow_mul, mul_comm (p - 1) q]
  have hneg2 : (∏ s ∈ Icc 1 t, ((B - (q * p + s) : ℕ) : ZMod (p ^ e))) =
      (-1 : ZMod (p ^ e)) ^ t * ∏ s ∈ Icc 1 t, ((q * p + s : ℕ) : ZMod (p ^ e)) := by
    have hterm : ∀ s ∈ Icc 1 t,
        ((B - (q * p + s) : ℕ) : ZMod (p ^ e)) = (-1 : ZMod (p ^ e)) * ((q * p + s : ℕ) : ZMod (p ^ e)) := by
      intro s hs
      rw [mem_Icc] at hs
      rw [𝓮            (by omega), hB0, zero_sub, neg_one_mul]
    rw [prod_congr rfl hterm, prod_mul_distrib, prod_const, 𝓰           ,
      show t + 1 - 1 = t by omega]
  rw [hneg1, hneg2] at hcast
  apply hU_unit.mul_right_cancel
  calc (𝒜          (B - 1) (q * p + t) : ZMod (p ^ e)) * (U : ZMod (p ^ e))
      = (𝒜          (B' - 1) q : ZMod (p ^ e)) *
          (((-1 : ZMod (p ^ e)) ^ (q * (p - 1)) *
            ∏ u ∈ range q, ∏ s ∈ Icc 1 (p - 1), ((u * p + s : ℕ) : ZMod (p ^ e))) *
           ((-1 : ZMod (p ^ e)) ^ t *
            ∏ s ∈ Icc 1 t, ((q * p + s : ℕ) : ZMod (p ^ e)))) := by
          simpa [U, 𝓇           , 𝓓            ] using hcast
    _ = (-1 : ZMod (p ^ e)) ^ (q * (p - 1) + t) * (𝒜          (B' - 1) q : ZMod (p ^ e)) * (U : ZMod (p ^ e)) := by
          rw [pow_add]; simp only [U, 𝓇           , 𝓓            ]; ring
-- ============================================================
-- Section 3: Power sums mod p & Unified Moment Congruences
-- ============================================================
private lemma sum_pow_zmod_p_eq_zero {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hnd : ¬ (p - 1) ∣ k) :
    ∑ t ∈ Icc 1 (p - 1), (t : ZMod p) ^ k = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hfull : ∑ t ∈ Icc 1 (p - 1), (t : ZMod p) ^ k = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ k := by
    refine sum_bij (fun t ht => Units.mk0 (t : ZMod p) ?_) ?_ ?_ ?_ ?_
    · rw [mem_Icc] at ht
      intro h0
      have := 𝒦             (by omega) ((𝒬                        t p).mp h0); omega
    · intro _ _; exact mem_univ _
    · intro a ha b hb hab
      rw [mem_Icc] at ha hb
      have h1 : (a : ZMod p) = (b : ZMod p) := congrArg Units.val hab
      have h2 := congrArg 𝔃        h1
      rw [𝓆                      (by omega), 𝓆                      (by omega)] at h2
      exact h2
    · intro u _
      refine ⟨(u : ZMod p).val, mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · by_contra h0
        have hv : (u : ZMod p).val = 0 := by omega
        exact u.ne_zero (by rw [← 𝒻                     (u : ZMod p), hv, 𝓉            ])
      · have := (u : ZMod p).val_lt; omega
      · exact Units.ext (𝒻                     (u : ZMod p))
    · intro _ _; rfl
  rw [hfull]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, 𝔧              ]
  have hgk_ne : (g : ZMod p) ^ k ≠ 1 := by
    intro h1
    have hgu : g ^ k = 1 := Units.ext (by simpa using h1)
    have hdvd := orderOf_dvd_of_pow_eq_one hgu
    rw [hord] at hdvd
    exact hnd hdvd
  have hshift : (g : ZMod p) ^ k * ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ k =
      ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ k := by
    rw [mul_sum]
    calc ∑ u : (ZMod p)ˣ, (g : ZMod p) ^ k * (u : ZMod p) ^ k
        = ∑ u : (ZMod p)ˣ, (((g * u : (ZMod p)ˣ) : ZMod p)) ^ k := by
            refine sum_congr rfl fun u _ => by rw [Units.val_mul, mul_pow]
      _ = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ k :=
            𝓬                 (Equiv.mulLeft g) _ _ fun _ => rfl
  have hmul : ((g : ZMod p) ^ k - 1) * ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ k = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hgk_ne)
private lemma sum_range_pow_zmod_p_eq_zero {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hnd : ¬ (p - 1) ∣ k) :
    ∑ t ∈ range p, (t : ZMod p) ^ k = 0 := by
  have hsplit : range p = insert 0 (Icc 1 (p - 1)) := by
    ext x; simp [mem_range, mem_Icc]; have := hp.two_le; omega
  rw [hsplit, sum_insert (by simp), 𝓉            , zero_pow (by omega), zero_add]
  exact sum_pow_zmod_p_eq_zero hp hk1 hnd
private lemma sum_inv_pow_zmod_p_eq_zero {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hnd : ¬ (p - 1) ∣ k) :
    ∑ t ∈ Icc 1 (p - 1), ((t : ZMod p)⁻¹) ^ k = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hinv : ∑ t ∈ Icc 1 (p - 1), ((t : ZMod p)⁻¹) ^ k =
      ∑ u : (ZMod p)ˣ, ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ k := by
    refine sum_bij (fun t ht => Units.mk0 (t : ZMod p) ?_) ?_ ?_ ?_ ?_
    · rw [mem_Icc] at ht
      intro h0
      have := 𝒦             (by omega) ((𝒬                        t p).mp h0); omega
    · intro _ _; exact mem_univ _
    · intro a ha b hb hab
      rw [mem_Icc] at ha hb
      have h1 : (a : ZMod p) = (b : ZMod p) := congrArg Units.val hab
      have h2 := congrArg 𝔃        h1
      rw [𝓆                      (by omega), 𝓆                      (by omega)] at h2
      exact h2
    · intro u _
      refine ⟨(u : ZMod p).val, mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · by_contra h0
        have hv : (u : ZMod p).val = 0 := by omega
        exact u.ne_zero (by rw [← 𝒻                     (u : ZMod p), hv, 𝓉            ])
      · have := (u : ZMod p).val_lt; omega
      · exact Units.ext (𝒻                     (u : ZMod p))
    · intro _ _; simp
  rw [hinv, 𝓬                 (Equiv.inv (ZMod p)ˣ)
    (fun u => ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ k) (fun u => (u : ZMod p) ^ k)
    (fun _ => rfl)]
  have hfwd : ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ k = ∑ t ∈ Icc 1 (p - 1), (t : ZMod p) ^ k := by
    symm
    refine sum_bij (fun t ht => Units.mk0 (t : ZMod p) ?_) ?_ ?_ ?_ ?_
    · rw [mem_Icc] at ht
      intro h0
      have := 𝒦             (by omega) ((𝒬                        t p).mp h0); omega
    · intro _ _; exact mem_univ _
    · intro a ha b hb hab
      rw [mem_Icc] at ha hb
      have h1 : (a : ZMod p) = (b : ZMod p) := congrArg Units.val hab
      have h2 := congrArg 𝔃        h1
      rw [𝓆                      (by omega), 𝓆                      (by omega)] at h2
      exact h2
    · intro u _
      refine ⟨(u : ZMod p).val, mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · by_contra h0
        have hv : (u : ZMod p).val = 0 := by omega
        exact u.ne_zero (by rw [← 𝒻                     (u : ZMod p), hv, 𝓉            ])
      · have := (u : ZMod p).val_lt; omega
      · exact Units.ext (𝒻                     (u : ZMod p))
    · intro _ _; rfl
  rw [hfwd]
  exact sum_pow_zmod_p_eq_zero hp hk1 hnd
-- Generic moment congruence for both row_A and row_B!
private lemma moment_cong_generic {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (F : ℕ → ℕ → ℕ → ℕ → ℤ) (P : ℕ → ℕ → ℕ → Prop)
    (hP_step : ∀ A B M, P A B M → p ∣ A → p ∣ B → p ∣ M → P (A / p) (B / p) (M / p))
    (hF_step : ∀ e A B M, 1 ≤ e → P A B M → p ^ e ∣ A → p ^ e ∣ B → p ^ e ∣ M →
      ∀ q' < M / p, ∀ t < p,
        (F A B M (q' * p + t) : ZMod (p ^ e)) = (F (A / p) (B / p) (M / p) q' : ZMod (p ^ e))) :
    ∀ (e A B M : ℕ), P A B M → p ^ e ∣ A → p ^ e ∣ B → p ^ e ∣ M →
      (∀ d : ℕ, ((p : ℤ) ^ (e - d)) ∣ ∑ q ∈ range M, (q : ℤ) ^ d * F A B M q) ∧
      (∀ d : ℕ, 1 ≤ d → ¬ (p - 1) ∣ d →
        ((p : ℤ) ^ (e + 1 - d)) ∣ ∑ q ∈ range M, (q : ℤ) ^ d * F A B M q) := by
  intro e
  induction e with
  | zero =>
    intro A B M _ _ _ _
    constructor
    · intro d; simp
    · intro d hd _; simp [show 0 + 1 - d = 0 by omega]
  | succ e ih =>
    intro A B M hP hA hB hM
    have hA1 : p ∣ A := dvd_trans (dvd_pow_self p (𝓳                e)) hA
    have hB1 : p ∣ B := dvd_trans (dvd_pow_self p (𝓳                e)) hB
    have hM1 : p ∣ M := dvd_trans (dvd_pow_self p (𝓳                e)) hM
    set A' := A / p
    set B' := B / p
    set M' := M / p
    have hM_eq : M' * p = M := 𝒵                  hM1
    have hAe : p ^ e ∣ A' := by
      rcases hA with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      apply 𝓅                    hp.pos
      calc A' * p = A := 𝒵                  hA1
        _ = p ^ (e + 1) * k := hk
        _ = p ^ e * k * p := by rw [pow_succ]; ring
    have hBe : p ^ e ∣ B' := by
      rcases hB with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      apply 𝓅                    hp.pos
      calc B' * p = B := 𝒵                  hB1
        _ = p ^ (e + 1) * k := hk
        _ = p ^ e * k * p := by rw [pow_succ]; ring
    have hMe : p ^ e ∣ M' := by
      rcases hM with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      apply 𝓅                    hp.pos
      calc M' * p = M := 𝒵                  hM1
        _ = p ^ (e + 1) * k := hk
        _ = p ^ e * k * p := by rw [pow_succ]; ring
    obtain ⟨ihA, ihB⟩ := ih A' B' M' (hP_step A B M hP hA1 hB1 hM1) hAe hBe hMe
    have hsum_mod : ∀ d : ℕ,
        ((∑ q ∈ range M, (q : ℤ) ^ d * F A B M q : ℤ) : ZMod (p ^ (e + 1))) =
        ∑ j ∈ range (d + 1),
          ((𝒜          d j : ℤ) : ZMod (p ^ (e + 1))) * ((p : ℤ) : ZMod (p ^ (e + 1))) ^ j *
          ((∑ t ∈ range p, (t : ℤ) ^ (d - j) : ℤ) : ZMod (p ^ (e + 1))) *
          ((∑ q' ∈ range M', (q' : ℤ) ^ j * F A' B' M' q' : ℤ) : ZMod (p ^ (e + 1))) := by
      intro d
      -- Reindex q ∈ range (M' * p) as q' * p + t
      have hreindex : ∑ q ∈ range M, ((q : ℤ) ^ d * F A B M q : ZMod (p ^ (e + 1))) =
          ∑ q' ∈ range M', ∑ t ∈ range p,
            (((q' * p + t : ℕ) : ℤ) ^ d * F A B M (q' * p + t) : ZMod (p ^ (e + 1))) := by
        rw [← sum_product']
        refine sum_bij (fun q _ => (q / p, q % p)) ?_ ?_ ?_ ?_
        · intro q hq
          rw [mem_range] at hq
          refine mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr (𝓽          q hp.pos)⟩
          exact 𝓩                    (by rw [mul_comm, hM_eq]; exact hq)
        · intro a _ b _ hab
          have h1 : a / p = b / p := congrArg Prod.fst hab
          have h2 : a % p = b % p := congrArg Prod.snd hab
          rw [← 𝓌               a p, ← 𝓌               b p, h1, h2]
        · intro ⟨q', t⟩ hqt
          rw [mem_product, mem_range, mem_range] at hqt
          refine ⟨q' * p + t, mem_range.mpr ?_, ?_⟩
          · have : (q' + 1) * p ≤ M' * p := 𝒯                    p (by omega)
            rw [𝒷          , one_mul] at this
            omega
          · ext
            · dsimp; rw [mul_comm, 𝓸               hp.pos, 𝓵                hqt.2, add_zero]
            · dsimp; rw [mul_comm, 𝓷              , 𝓴                hqt.2]
        · intro q _
          dsimp
          have hqeq : q / p * p + q % p = q := by simpa [mul_comm] using 𝓌               q p
          simp only [hqeq]
          congr 2
          exact congrArg (fun n : ℕ => ((n : ℤ) : ZMod (p ^ (e + 1)))) hqeq.symm
      rw [𝒾           ]
      simp only [𝒰           , 𝓂           ]
      rw [hreindex]
      have hinner : ∀ q' ∈ range M', ∀ t ∈ range p,
          (((q' * p + t : ℕ) : ℤ) ^ d * F A B M (q' * p + t) : ZMod (p ^ (e + 1))) =
          ∑ j ∈ range (d + 1),
            ((𝒜          d j : ℤ) : ZMod (p ^ (e + 1))) * ((p : ℤ) : ZMod (p ^ (e + 1))) ^ j *
            ((t : ℤ) : ZMod (p ^ (e + 1))) ^ (d - j) *
            (((q' : ℤ) : ZMod (p ^ (e + 1))) ^ j * (F A' B' M' q' : ZMod (p ^ (e + 1)))) := by
        intro q' hq' t ht
        rw [mem_range] at hq' ht
        rw [hF_step (e + 1) A B M (𝔀            e) hP hA hB hM q' hq' t ht]
        have hpow : (((q' * p + t : ℕ) : ℤ) : ZMod (p ^ (e + 1))) ^ d =
            ∑ j ∈ range (d + 1),
              ((𝒜          d j : ℤ) : ZMod (p ^ (e + 1))) * ((p : ℤ) : ZMod (p ^ (e + 1))) ^ j *
              ((t : ℤ) : ZMod (p ^ (e + 1))) ^ (d - j) * ((q' : ℤ) : ZMod (p ^ (e + 1))) ^ j := by
          have : (((q' * p + t : ℕ) : ℤ) : ZMod (p ^ (e + 1))) =
              ((q' : ℤ) : ZMod (p ^ (e + 1))) * ((p : ℤ) : ZMod (p ^ (e + 1))) +
              ((t : ℤ) : ZMod (p ^ (e + 1))) := by push_cast; rfl
          rw [this, add_pow]
          refine sum_congr rfl fun j _ => by rw [mul_pow]; push_cast; ring
        rw [hpow, sum_mul]
        refine sum_congr rfl fun j _ => by ring
      calc ∑ q' ∈ range M', ∑ t ∈ range p,
              (((q' * p + t : ℕ) : ℤ) ^ d * F A B M (q' * p + t) : ZMod (p ^ (e + 1)))
          = ∑ q' ∈ range M', ∑ t ∈ range p, ∑ j ∈ range (d + 1),
              ((𝒜          d j : ℤ) : ZMod (p ^ (e + 1))) * ((p : ℤ) : ZMod (p ^ (e + 1))) ^ j *
              ((t : ℤ) : ZMod (p ^ (e + 1))) ^ (d - j) *
              (((q' : ℤ) : ZMod (p ^ (e + 1))) ^ j * (F A' B' M' q' : ZMod (p ^ (e + 1)))) := by
            refine sum_congr rfl fun q' hq' => sum_congr rfl fun t ht => hinner q' hq' t ht
        _ = ∑ q' ∈ range M', ∑ j ∈ range (d + 1), ∑ t ∈ range p,
              ((𝒜          d j : ℤ) : ZMod (p ^ (e + 1))) * ((p : ℤ) : ZMod (p ^ (e + 1))) ^ j *
              ((t : ℤ) : ZMod (p ^ (e + 1))) ^ (d - j) *
              (((q' : ℤ) : ZMod (p ^ (e + 1))) ^ j * (F A' B' M' q' : ZMod (p ^ (e + 1)))) := by
            refine sum_congr rfl fun q' _ => sum_comm
        _ = ∑ j ∈ range (d + 1), ∑ q' ∈ range M', ∑ t ∈ range p,
              ((𝒜          d j : ℤ) : ZMod (p ^ (e + 1))) * ((p : ℤ) : ZMod (p ^ (e + 1))) ^ j *
              ((t : ℤ) : ZMod (p ^ (e + 1))) ^ (d - j) *
              (((q' : ℤ) : ZMod (p ^ (e + 1))) ^ j * (F A' B' M' q' : ZMod (p ^ (e + 1)))) := sum_comm
        _ = _ := by
            refine sum_congr rfl fun j _ => ?_
            simp only [𝒾           , 𝒰           , 𝓂           , mul_sum, sum_mul]
    -- Lift congruence mod p^(e+1) to divisibility by p^k for any k ≤ e + 1
    have hlift : ∀ (d k : ℕ), k ≤ e + 1 →
        (∀ j ∈ range (d + 1),
          ((p : ℤ) ^ k) ∣ (𝒜          d j : ℤ) * (p : ℤ) ^ j *
            (∑ t ∈ range p, (t : ℤ) ^ (d - j)) *
            (∑ q' ∈ range M', (q' : ℤ) ^ j * F A' B' M' q')) →
        ((p : ℤ) ^ k) ∣ ∑ q ∈ range M, (q : ℤ) ^ d * F A B M q := by
      intro d k hk hterms
      have hsum_dvd : ((p : ℤ) ^ k) ∣
          ∑ j ∈ range (d + 1), (𝒜          d j : ℤ) * (p : ℤ) ^ j *
            (∑ t ∈ range p, (t : ℤ) ^ (d - j)) *
            (∑ q' ∈ range M', (q' : ℤ) ^ j * F A' B' M' q') := dvd_sum hterms
      have hcast_eq := congrArg (𝓣            (pow_dvd_pow p hk) (ZMod (p ^ k))) (hsum_mod d)
      simp only [map_intCast, map_sum, map_mul, map_pow] at hcast_eq
      rw [← 𝒸           , ← 𝒥                                ]
      rw [hcast_eq]
      have h0 := (𝒥                                 _ (p ^ k)).mpr (𝒸            (α := ℤ) p k ▸ hsum_dvd)
      rw [𝒾           ] at h0
      refine Eq.trans ?_ h0
      refine sum_congr rfl fun j _ => ?_
      simp only [𝒰           , 𝓂           ]
    have hp_dvd_sum_pow : ∀ m : ℕ, 1 ≤ m → ¬ (p - 1) ∣ m → (p : ℤ) ∣ ∑ t ∈ range p, (t : ℤ) ^ m := by
      intro m hm hnd
      rw [← 𝒥                                ]
      simpa only [𝒾           , 𝓂           , 𝒪               ] using sum_range_pow_zmod_p_eq_zero hp hm hnd
    constructor
    · intro d
      apply hlift d (e + 1 - d) (by omega)
      intro j hj
      rw [mem_range] at hj
      by_cases hd0 : d = 0
      · subst hd0
        have hj0 : j = 0 := by omega
        subst hj0
        have htp : (∑ t ∈ range p, (t : ℤ) ^ 0) = (p : ℤ) := by simp
        rw [htp, pow_zero, mul_one, 𝔄                    , 𝓯           , one_mul, 𝓭           ]
        have hih0 : (p : ℤ) ^ e ∣ ∑ q' ∈ range M', (q' : ℤ) ^ 0 * F A' B' M' q' := by
          simpa using ihA 0
        rcases hih0 with ⟨w, hw⟩
        refine ⟨w, ?_⟩; rw [hw, pow_succ]; ring
      · have hihj := ihA j
        have hmul_dvd : (p : ℤ) ^ (j + (e - j)) ∣
            (p : ℤ) ^ j * ∑ q' ∈ range M', (q' : ℤ) ^ j * F A' B' M' q' := by
          rw [pow_add]; exact mul_dvd_mul dvd_rfl hihj
        have hle : e + 1 - d ≤ j + (e - j) := by omega
        refine dvd_trans (pow_dvd_pow (p : ℤ) hle) ?_
        have hrew : (𝒜          d j : ℤ) * (p : ℤ) ^ j *
            (∑ t ∈ range p, (t : ℤ) ^ (d - j)) *
            (∑ q' ∈ range M', (q' : ℤ) ^ j * F A' B' M' q') =
            ((𝒜          d j : ℤ) * (∑ t ∈ range p, (t : ℤ) ^ (d - j))) *
            ((p : ℤ) ^ j * ∑ q' ∈ range M', (q' : ℤ) ^ j * F A' B' M' q') := by ring
        rw [hrew]; exact dvd_mul_of_dvd_right hmul_dvd _
    · intro d hd1 hnd
      apply hlift d (e + 1 + 1 - d) (by omega)
      intro j hj
      rw [mem_range] at hj
      by_cases hj0 : j = 0
      · subst hj0
        have htp : (p : ℤ) ∣ ∑ t ∈ range p, (t : ℤ) ^ d := hp_dvd_sum_pow d hd1 hnd
        have hih0 : (p : ℤ) ^ e ∣ ∑ q' ∈ range M', (q' : ℤ) ^ 0 * F A' B' M' q' := by
          simpa using ihA 0
        have hle : e + 1 + 1 - d ≤ e + 1 := by omega
        refine dvd_trans (pow_dvd_pow (p : ℤ) hle) ?_
        rw [𝓭           , pow_succ]
        have hrew : (𝒜          d 0 : ℤ) * (p : ℤ) ^ 0 * (∑ t ∈ range p, (t : ℤ) ^ d) *
            (∑ q' ∈ range M', (q' : ℤ) ^ 0 * F A' B' M' q') =
            (∑ q' ∈ range M', (q' : ℤ) ^ 0 * F A' B' M' q') *
            (∑ t ∈ range p, (t : ℤ) ^ d) := by simp; ring
        rw [hrew]
        exact mul_dvd_mul hih0 htp
      · by_cases hd2 : d = 1
        · subst hd2
          have hj1 : j = 1 := by omega
          subst hj1
          have htp : (∑ t ∈ range p, (t : ℤ) ^ 0) = (p : ℤ) := by simp
          rw [𝓘           , htp, show e + 1 + 1 - 1 = e + 1 by omega]
          have hih1 : (p : ℤ) ^ e ∣ ∑ q' ∈ range M', (q' : ℤ) ^ 1 * F A' B' M' q' := by
            have := ihB 1 le_rfl (by intro h; have := 𝒦             (by decide) h; omega)
            simpa using this
          have hle : e + 1 ≤ e + 2 := by omega
          refine dvd_trans (pow_dvd_pow (p : ℤ) hle) ?_
          rcases hih1 with ⟨w, hw⟩
          refine ⟨w, ?_⟩
          rw [hw]; simp [pow_succ]; ring
        · have hihj := ihA j
          have hmul_dvd : (p : ℤ) ^ (j + (e - j)) ∣
              (p : ℤ) ^ j * ∑ q' ∈ range M', (q' : ℤ) ^ j * F A' B' M' q' := by
            rw [pow_add]; exact mul_dvd_mul dvd_rfl hihj
          have hle : e + 1 + 1 - d ≤ j + (e - j) := by omega
          refine dvd_trans (pow_dvd_pow (p : ℤ) hle) ?_
          have hrew : (𝒜          d j : ℤ) * (p : ℤ) ^ j *
              (∑ t ∈ range p, (t : ℤ) ^ (d - j)) *
              (∑ q' ∈ range M', (q' : ℤ) ^ j * F A' B' M' q') =
              ((𝒜          d j : ℤ) * (∑ t ∈ range p, (t : ℤ) ^ (d - j))) *
              ((p : ℤ) ^ j * ∑ q' ∈ range M', (q' : ℤ) ^ j * F A' B' M' q') := by ring
          rw [hrew]; exact dvd_mul_of_dvd_right hmul_dvd _
-- Generic fixed-M non-p sum congruence using moment_cong_generic!
private lemma weighted_inv_sq_sum_dvd {p s : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s)
    (M : ℕ) (c : ℕ → ℤ)
    (hmA : ∀ d : ℕ, ((p : ℤ) ^ (s - 1 - d)) ∣ ∑ q ∈ range M, (q : ℤ) ^ d * c q)
    (hmB : ∀ d : ℕ, 1 ≤ d → ¬ (p - 1) ∣ d →
      ((p : ℤ) ^ (s - d)) ∣ ∑ q ∈ range M, (q : ℤ) ^ d * c q) :
    ∑ q ∈ range M, (c q : ZMod (p ^ s)) *
      ∑ t ∈ Icc 1 (p - 1), (((q * p + t : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 = 0 := by
  have hinv_exp : ∀ q : ℕ, ∀ t ∈ Icc 1 (p - 1),
      (((q * p + t : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 =
      ∑ d ∈ range s, (-1 : ZMod (p ^ s)) ^ d * ((d + 1 : ℕ) : ZMod (p ^ s)) *
        (q : ZMod (p ^ s)) ^ d * (p : ZMod (p ^ s)) ^ d * ((t : ZMod (p ^ s))⁻¹) ^ (d + 2) := by
    intro q t ht
    rw [mem_Icc] at ht
    have hcop_t : Nat.Coprime t (p ^ s) :=
      ((hp.coprime_iff_not_dvd.mpr (𝓈                        (by omega) (by omega))).symm).pow_right s
    have hcop_qpt : Nat.Coprime (q * p + t) (p ^ s) := by
      refine (𝒴.mp                (hp.coprime_iff_not_dvd.mpr ?_)).pow_right s
      intro hd; have : p ∣ t := (𝒽                 (dvd_mul_left p q)).mp hd
      have := 𝒦             (by omega) this; omega
    have htu : (t : ZMod (p ^ s)) * (t : ZMod (p ^ s))⁻¹ = 1 :=
      𝓔                    _ ((𝓃                       t (p ^ s)).mpr hcop_t)
    have hqptu : ((q * p + t : ℕ) : ZMod (p ^ s)) * ((q * p + t : ℕ) : ZMod (p ^ s))⁻¹ = 1 :=
      𝓔                    _ ((𝓃                       (q * p + t) (p ^ s)).mpr hcop_qpt)
    have hqpt_unit : IsUnit (((q * p + t : ℕ) : ZMod (p ^ s)) ^ 2) :=
      ((𝓃                       (q * p + t) (p ^ s)).mpr hcop_qpt).pow 2
    apply hqpt_unit.mul_left_cancel
    rw [← mul_pow, hqptu, one_pow]
    set a : ZMod (p ^ s) := (q : ZMod (p ^ s)) * (p : ZMod (p ^ s)) * (t : ZMod (p ^ s))⁻¹
    have has : a ^ s = 0 := by
      have hp0 : (p : ZMod (p ^ s)) ^ s = 0 := by rw [← 𝒸           , 𝓗                ]
      simp only [a, mul_pow, hp0, mul_zero, zero_mul]
    have hqpt_eq : ((q * p + t : ℕ) : ZMod (p ^ s)) = (t : ZMod (p ^ s)) * (1 + a) := by
      simp only [a, 𝓦           , 𝓇           ]
      calc (q : ZMod (p ^ s)) * (p : ZMod (p ^ s)) + (t : ZMod (p ^ s))
          = (t : ZMod (p ^ s)) + (q : ZMod (p ^ s)) * (p : ZMod (p ^ s)) *
              ((t : ZMod (p ^ s)) * (t : ZMod (p ^ s))⁻¹) := by rw [htu, mul_one]; ring
        _ = (t : ZMod (p ^ s)) * (1 + (q : ZMod (p ^ s)) * (p : ZMod (p ^ s)) * (t : ZMod (p ^ s))⁻¹) := by ring
    have hsum_eq : ∑ d ∈ range s, (-1 : ZMod (p ^ s)) ^ d * ((d + 1 : ℕ) : ZMod (p ^ s)) *
          (q : ZMod (p ^ s)) ^ d * (p : ZMod (p ^ s)) ^ d * ((t : ZMod (p ^ s))⁻¹) ^ (d + 2) =
        ((t : ZMod (p ^ s))⁻¹) ^ 2 * ∑ d ∈ range s, ((d + 1 : ℕ) : ZMod (p ^ s)) * (-a) ^ d := by
      rw [mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [neg_eq_neg_one_mul a, mul_pow]
      simp only [a, mul_pow, pow_add]
      ring
    rw [hqpt_eq, mul_pow, hsum_eq]
    have htu2 : (t : ZMod (p ^ s)) ^ 2 * ((t : ZMod (p ^ s))⁻¹) ^ 2 = 1 := by
      rw [← mul_pow, htu, one_pow]
    have hgeom : (1 + a) ^ 2 * ∑ d ∈ range s, ((d + 1 : ℕ) : ZMod (p ^ s)) * (-a) ^ d = 1 := by
      have h1 : ∀ k : ℕ, (1 + a) * ∑ d ∈ range k, ((d + 1 : ℕ) : ZMod (p ^ s)) * (-a) ^ d =
          (∑ d ∈ range k, (-a) ^ d) - (k : ZMod (p ^ s)) * (-a) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [sum_range_succ, mul_add, ih, sum_range_succ, pow_succ (-a)]
          push_cast; ring
      have h2 : ∀ k : ℕ, (1 + a) * ∑ d ∈ range k, (-a) ^ d = 1 - (-a) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [sum_range_succ, mul_add, ih, pow_succ (-a)]
          ring
      have hneg_as : (-a) ^ s = 0 := by rw [neg_eq_neg_one_mul, mul_pow, has, mul_zero]
      calc (1 + a) ^ 2 * ∑ d ∈ range s, ((d + 1 : ℕ) : ZMod (p ^ s)) * (-a) ^ d
          = (1 + a) * ((1 + a) * ∑ d ∈ range s, ((d + 1 : ℕ) : ZMod (p ^ s)) * (-a) ^ d) := by ring
        _ = (1 + a) * ((∑ d ∈ range s, (-a) ^ d) - (s : ZMod (p ^ s)) * (-a) ^ s) := by rw [h1 s]
        _ = (1 + a) * ∑ d ∈ range s, (-a) ^ d := by rw [hneg_as, mul_zero, sub_zero]
        _ = 1 - (-a) ^ s := h2 s
        _ = 1 := by rw [hneg_as, sub_zero]
    symm
    calc (t : ZMod (p ^ s)) ^ 2 * (1 + a) ^ 2 *
            (((t : ZMod (p ^ s))⁻¹) ^ 2 * ∑ d ∈ range s, ((d + 1 : ℕ) : ZMod (p ^ s)) * (-a) ^ d)
        = ((t : ZMod (p ^ s)) ^ 2 * ((t : ZMod (p ^ s))⁻¹) ^ 2) *
            ((1 + a) ^ 2 * ∑ d ∈ range s, ((d + 1 : ℕ) : ZMod (p ^ s)) * (-a) ^ d) := by ring
      _ = 1 := by rw [htu2, hgeom, mul_one]
  have hrew : ∑ q ∈ range M, (c q : ZMod (p ^ s)) *
        ∑ t ∈ Icc 1 (p - 1), (((q * p + t : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 =
      ∑ d ∈ range s,
        (-1 : ZMod (p ^ s)) ^ d * ((d + 1 : ℕ) : ZMod (p ^ s)) *
        ((p : ZMod (p ^ s)) ^ d *
          (∑ t ∈ Icc 1 (p - 1), ((t : ZMod (p ^ s))⁻¹) ^ (d + 2)) *
          ((∑ q ∈ range M, (q : ℤ) ^ d * c q : ℤ) : ZMod (p ^ s))) := by
    calc ∑ q ∈ range M, (c q : ZMod (p ^ s)) *
            ∑ t ∈ Icc 1 (p - 1), (((q * p + t : ℕ) : ZMod (p ^ s))⁻¹) ^ 2
        = ∑ q ∈ range M, (c q : ZMod (p ^ s)) *
            ∑ t ∈ Icc 1 (p - 1), ∑ d ∈ range s,
              (-1 : ZMod (p ^ s)) ^ d * ((d + 1 : ℕ) : ZMod (p ^ s)) *
              (q : ZMod (p ^ s)) ^ d * (p : ZMod (p ^ s)) ^ d * ((t : ZMod (p ^ s))⁻¹) ^ (d + 2) := by
            refine sum_congr rfl fun q _ => by
              congr 1; exact sum_congr rfl fun t ht => hinv_exp q t ht
      _ = ∑ q ∈ range M, ∑ d ∈ range s, ∑ t ∈ Icc 1 (p - 1),
            (c q : ZMod (p ^ s)) * ((-1 : ZMod (p ^ s)) ^ d * ((d + 1 : ℕ) : ZMod (p ^ s)) *
              (q : ZMod (p ^ s)) ^ d * (p : ZMod (p ^ s)) ^ d * ((t : ZMod (p ^ s))⁻¹) ^ (d + 2)) := by
            refine sum_congr rfl fun q _ => by rw [sum_comm, mul_sum]; refine sum_congr rfl fun d _ => mul_sum _ _ _
      _ = ∑ d ∈ range s, ∑ q ∈ range M, ∑ t ∈ Icc 1 (p - 1),
            (c q : ZMod (p ^ s)) * ((-1 : ZMod (p ^ s)) ^ d * ((d + 1 : ℕ) : ZMod (p ^ s)) *
              (q : ZMod (p ^ s)) ^ d * (p : ZMod (p ^ s)) ^ d * ((t : ZMod (p ^ s))⁻¹) ^ (d + 2)) := sum_comm
      _ = _ := by
            refine sum_congr rfl fun d _ => ?_
            simp only [𝒾           , 𝒰           , 𝓂           , 𝒪               , mul_sum, sum_mul]
            refine sum_congr rfl fun q _ => sum_congr rfl fun t _ => by ring
  rw [hrew]
  refine sum_eq_zero fun d hd => ?_
  rw [mem_range] at hd
  suffices hzero : (p : ZMod (p ^ s)) ^ d *
      (∑ t ∈ Icc 1 (p - 1), ((t : ZMod (p ^ s))⁻¹) ^ (d + 2)) *
      ((∑ q ∈ range M, (q : ℤ) ^ d * c q : ℤ) : ZMod (p ^ s)) = 0 by
    rw [hzero, mul_zero]
  have hps : (p : ZMod (p ^ s)) ^ s = 0 := by rw [← 𝒸           , 𝓗                ]
  by_cases hdiv : (p - 1) ∣ (d + 2)
  · -- Since p ≥ 5 and (p - 1) ∣ (d + 2), we have d ≥ 2 and ¬ (p - 1) ∣ d!
    have hd1 : 1 ≤ d := by
      have : p - 1 ≤ d + 2 := 𝒦             (by omega) hdiv; omega
    have hnd : ¬ (p - 1) ∣ d := by
      intro hdvd
      have h2 : (p - 1) ∣ 2 := (𝒽                 hdvd).mp hdiv
      have := 𝒦             (by decide) h2; omega
    obtain ⟨w, hw⟩ := hmB d hd1 hnd
    rw [hw, 𝒰           , 𝓂           , 𝒪               ]
    have hpow : (p : ZMod (p ^ s)) ^ d * (p : ZMod (p ^ s)) ^ (s - d) = 0 := by
      rw [← pow_add, 𝒳                   (by omega), hps]
    calc (p : ZMod (p ^ s)) ^ d *
            (∑ t ∈ Icc 1 (p - 1), ((t : ZMod (p ^ s))⁻¹) ^ (d + 2)) *
            ((p : ZMod (p ^ s)) ^ (s - d) * (w : ZMod (p ^ s)))
        = ((p : ZMod (p ^ s)) ^ d * (p : ZMod (p ^ s)) ^ (s - d)) *
            ((∑ t ∈ Icc 1 (p - 1), ((t : ZMod (p ^ s))⁻¹) ^ (d + 2)) * (w : ZMod (p ^ s))) := by ring
      _ = 0 := by rw [hpow, zero_mul]
  · -- ¬ (p - 1) ∣ (d + 2), so ∑ t^-(d+2) ≡ 0 (mod p)!
    have : Fact p.Prime := ⟨hp⟩
    set Sinv : ZMod (p ^ s) := ∑ t ∈ Icc 1 (p - 1), ((t : ZMod (p ^ s))⁻¹) ^ (d + 2)
    have hcast_Sinv : 𝓣            (dvd_pow_self p (by omega)) (ZMod p) Sinv = 0 := by
      simp only [Sinv, map_sum, map_pow]
      have hterm : ∀ t ∈ Icc 1 (p - 1),
          𝓣            (dvd_pow_self p (by omega)) (ZMod p) ((t : ZMod (p ^ s))⁻¹) = (t : ZMod p)⁻¹ := by
        intro t ht
        rw [mem_Icc] at ht
        have hcop : Nat.Coprime t (p ^ s) :=
          ((hp.coprime_iff_not_dvd.mpr (𝓈                        (by omega) (by omega))).symm).pow_right s
        have htu : (t : ZMod (p ^ s)) * (t : ZMod (p ^ s))⁻¹ = 1 :=
          𝓔                    _ ((𝓃                       t (p ^ s)).mpr hcop)
        have h1 := congrArg (𝓣            (dvd_pow_self p (by omega)) (ZMod p)) htu
        simp only [map_mul, map_natCast, map_one] at h1
        have htne : (t : ZMod p) ≠ 0 := by
          intro h0; have := 𝒦             (by omega) ((𝒬                        t p).mp h0); omega
        exact mul_left_cancel₀ htne (by rw [h1, mul_inv_cancel₀ htne])
      rw [sum_congr rfl fun t ht => by rw [hterm t ht]]
      exact sum_inv_pow_zmod_p_eq_zero hp (by omega) hdiv
    have hSinv_mul : ∃ u : ZMod (p ^ s), Sinv = (p : ZMod (p ^ s)) * u := by
      have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
      have hdvd : p ∣ Sinv.val := by
        rw [← 𝒬                       ]
        have h1 : 𝓣            (dvd_pow_self p (by omega)) (ZMod p) ((Sinv.val : ℕ) : ZMod (p ^ s)) =
            (Sinv.val : ZMod p) := map_natCast _ _
        rw [𝒻                    ] at h1
        rw [← h1, hcast_Sinv]
      rcases hdvd with ⟨u, hu⟩
      exact ⟨(u : ZMod (p ^ s)), by rw [← 𝒻                     Sinv, hu, 𝓇           ]⟩
    obtain ⟨u, hu⟩ := hSinv_mul
    obtain ⟨w, hw⟩ := hmA d
    rw [hu, hw, 𝒰           , 𝓂           , 𝒪               ]
    have hpow : (p : ZMod (p ^ s)) ^ d * (p : ZMod (p ^ s)) * (p : ZMod (p ^ s)) ^ (s - 1 - d) = 0 := by
      rw [← pow_succ, ← pow_add, show d + 1 + (s - 1 - d) = s by omega, hps]
    calc (p : ZMod (p ^ s)) ^ d * ((p : ZMod (p ^ s)) * u) *
            ((p : ZMod (p ^ s)) ^ (s - 1 - d) * (w : ZMod (p ^ s)))
        = ((p : ZMod (p ^ s)) ^ d * (p : ZMod (p ^ s)) * (p : ZMod (p ^ s)) ^ (s - 1 - d)) *
            (u * (w : ZMod (p ^ s))) := by ring
      _ = 0 := by rw [hpow, zero_mul]
-- ============================================================
-- Section 4: Polynomial valuation lemma + Final Assembly
-- ============================================================
private lemma choose_dvd_pow_sub_val {p r N k : ℕ} (hp : p.Prime)
    (hN : p ^ r ∣ N) (hk0 : 0 < k) (hkN : k ≤ N) :
    p ^ (r - min r (padicValNat p k)) ∣ 𝒜          N k := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p k
  by_cases hvr : r ≤ v
  · rw [min_eq_left hvr, 𝓘           , pow_zero]; exact one_dvd _
  · rw [min_eq_right (by omega)]
    have hkv : p ^ v ∣ k := pow_padicValNat_dvd
    rcases hkv with ⟨u, hu⟩
    have hcop : Nat.Coprime u p := by
      rw [𝒴               , hp.coprime_iff_not_dvd]
      intro hpu
      rcases hpu with ⟨w, hw⟩
      have hdv1 : p ^ (v + 1) ∣ k := ⟨w, by rw [hu, hw, pow_succ]; ring⟩
      have := (padicValNat_dvd_iff_le hk0.ne').mp hdv1; omega
    have hrec : k * 𝒜          N k = N * 𝒜          (N - 1) (k - 1) := by
      have h := 𝓐                         (N - 1) (k - 1)
      rw [𝒢                  (by omega), 𝒢                  hk0] at h
      linarith
    have hpr_dvd : p ^ r ∣ p ^ v * (u * 𝒜          N k) := by
      rw [← mul_assoc, ← hu, hrec]; exact dvd_mul_of_dvd_left hN _
    have hcancel : p ^ (r - v) ∣ u * 𝒜          N k := by
      rcases hpr_dvd with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      apply 𝓋                   (pow_pos hp.pos v)
      calc p ^ v * (u * 𝒜          N k) = p ^ r * w := hw
        _ = p ^ v * (p ^ (r - v) * w) := by rw [← mul_assoc, ← pow_add, 𝒳                   (by omega)]
    exact ((hcop.symm).pow_left (r - v)).dvd_of_dvd_mul_left hcancel
private lemma choose_add_sub_one_dvd_pow_sub_val {p r N k : ℕ} (hp : p.Prime)
    (hN : p ^ r ∣ N) (hN0 : 0 < N) (hk0 : 0 < k) :
    p ^ (r - min r (padicValNat p k)) ∣ 𝒜          (N + k - 1) k := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p k
  by_cases hvr : r ≤ v
  · rw [min_eq_left hvr, 𝓘           , pow_zero]; exact one_dvd _
  · rw [min_eq_right (by omega)]
    have hkv : p ^ v ∣ k := pow_padicValNat_dvd
    rcases hkv with ⟨u, hu⟩
    have hcop : Nat.Coprime u p := by
      rw [𝒴               , hp.coprime_iff_not_dvd]
      intro hpu
      rcases hpu with ⟨w, hw⟩
      have hdv1 : p ^ (v + 1) ∣ k := ⟨w, by rw [hu, hw, pow_succ]; ring⟩
      have := (padicValNat_dvd_iff_le hk0.ne').mp hdv1; omega
    have hrec : k * 𝒜          (N + k - 1) k = N * 𝒜          (N + k - 1) (k - 1) := by
      have h := 𝓿                        (N + k - 1) (k - 1)
      rw [𝒢                  hk0, show N + k - 1 - (k - 1) = N by omega] at h
      linarith
    have hpr_dvd : p ^ r ∣ p ^ v * (u * 𝒜          (N + k - 1) k) := by
      rw [← mul_assoc, ← hu, hrec]; exact dvd_mul_of_dvd_left hN _
    have hcancel : p ^ (r - v) ∣ u * 𝒜          (N + k - 1) k := by
      rcases hpr_dvd with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      apply 𝓋                   (pow_pos hp.pos v)
      calc p ^ v * (u * 𝒜          (N + k - 1) k) = p ^ r * w := hw
        _ = p ^ v * (p ^ (r - v) * w) := by rw [← mul_assoc, ← pow_add, 𝒳                   (by omega)]
    exact ((hcop.symm).pow_left (r - v)).dvd_of_dvd_mul_left hcancel
private lemma poly_pow_coeff_dvd {p e : ℕ} (hp : p.Prime) (P : Polynomial ℤ)
    (hP : ∀ k : ℕ, 0 < k → ((p : ℤ) ^ (2 * (e - min e (padicValNat p k)))) ∣ P.coeff k) :
    ∀ (D K : ℕ), 0 < K →
      ((p : ℤ) ^ (2 * (e - min e (padicValNat p K)))) ∣ (P ^ D).coeff K := by
  have : Fact p.Prime := ⟨hp⟩
  intro D
  induction D with
  | zero =>
    intro K hK
    rw [pow_zero, coeff_one, if_neg hK.ne']
    exact dvd_zero _
  | succ D ih =>
    intro K hK
    rw [pow_succ, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine dvd_sum fun i hi => ?_
    rw [mem_range] at hi
    set v := min e (padicValNat p K)
    by_cases hve : v = e
    · rw [hve, 𝓘           , mul_zero, pow_zero]; exact one_dvd _
    · have hv_lt : v < e := by omega
      have hnd_K : ¬ p ^ (v + 1) ∣ K := by
        intro hd
        have hle := (padicValNat_dvd_iff_le hK.ne').mp hd
        omega
      have hor : ¬ p ^ (v + 1) ∣ i ∨ ¬ p ^ (v + 1) ∣ (K - i) := by
        by_contra hboth
        push_neg at hboth
        have := 𝔚           hboth.1 hboth.2
        rw [𝒳                   (by omega)] at this
        exact hnd_K this
      rcases hor with hi_nd | hj_nd
      · have hi0 : 0 < i := by
          by_contra h0; have : i = 0 := (by omega); subst this; exact hi_nd (dvd_zero _)
        have hvi : padicValNat p i ≤ v := by
          by_contra hgt
          exact hi_nd (dvd_trans (pow_dvd_pow p (by omega)) pow_padicValNat_dvd)
        have hle : 2 * (e - v) ≤ 2 * (e - min e (padicValNat p i)) := by omega
        exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow (p : ℤ) hle) (ih i hi0)) _
      · have hj0 : 0 < K - i := by
          by_contra h0; have : K - i = 0 := (by omega); rw [this] at hj_nd; exact hj_nd (dvd_zero _)
        have hvj : padicValNat p (K - i) ≤ v := by
          by_contra hgt
          exact hj_nd (dvd_trans (pow_dvd_pow p (by omega)) pow_padicValNat_dvd)
        have hle : 2 * (e - v) ≤ 2 * (e - min e (padicValNat p (K - i))) := by omega
        exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (p : ℤ) hle) (hP (K - i) hj0)) _
private lemma add_pow_eq_linear_of_sq_zero {R : Type*} [CommRing R] (a b : R) (hb2 : b ^ 2 = 0) :
    ∀ D : ℕ, (a + b) ^ (D + 1) = a ^ (D + 1) + ((D + 1 : ℕ) : R) * a ^ D * b := by
  intro D
  induction D with
  | zero => simp
  | succ D ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination ((D + 1 : R) * a ^ D) * hb2
-- Fixed-M non-p sum for row_A!
private lemma fixed_M_non_p_sum_A {p m r R M : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hm : 0 < m) (hr : 0 < r) (hM1 : 1 ≤ M) (hMN0 : M ≤ m * p ^ (r - 1)) :
    ((p : ℤ) ^ (2 * r + 1 + min (r - 1) (padicValNat p M))) ∣
      ∑ k ∈ (range (M * p)).filter (fun k => ¬ p ∣ k),
        (𝒜          (R * (m * p ^ r) + M * p - k) (R * (m * p ^ r)) : ℤ) *
          (𝒜          (m * p ^ r) k : ℤ) ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  set N := m * p ^ r
  set N0 := m * p ^ (r - 1)
  set v := min (r - 1) (padicValNat p M)
  set s := v + 1
  have hs_le : s ≤ r := by omega
  have hNp : N = N0 * p := by
    simp only [N, N0]; rw [mul_assoc, ← pow_succ, 𝒢                  hr]
  have hNs : p ^ s ∣ N := dvd_mul_of_dvd_right (pow_dvd_pow p hs_le) m
  have hN0v : p ^ v ∣ N0 := dvd_mul_of_dvd_right (pow_dvd_pow p (min_le_left _ _)) m
  have hMv : p ^ v ∣ M := dvd_trans (pow_dvd_pow p (min_le_right _ _)) pow_padicValNat_dvd
  have hpr_dvd_ch : ∀ k ∈ (range (M * p)).filter (fun k => ¬ p ∣ k),
      p ^ r ∣ 𝒜          N k := by
    intro k hk
    rw [mem_filter, mem_range] at hk
    have hk0 : 0 < k := by by_contra h0; have : k = 0 := (by omega); subst this; exact hk.2 (dvd_zero p)
    have hkN : k ≤ N := by
      have : M * p ≤ N0 * p := 𝒯                    p hMN0
      omega
    have hval0 : padicValNat p k = 0 := padicValNat.eq_zero_of_not_dvd hk.2
    have h := choose_dvd_pow_sub_val hp (dvd_mul_left (p ^ r) m) hk0 hkN
    simpa [hval0] using h
  set Q : ℕ → ℕ := fun k => 𝒜          N k / p ^ r
  have hfactor : ∑ k ∈ (range (M * p)).filter (fun k => ¬ p ∣ k),
        (𝒜          (R * N + M * p - k) (R * N) : ℤ) * (𝒜          N k : ℤ) ^ 2 =
      (p : ℤ) ^ (2 * r) * ∑ k ∈ (range (M * p)).filter (fun k => ¬ p ∣ k),
        (𝒜          (R * N + M * p - k) (R * N) : ℤ) * (Q k : ℤ) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hch : 𝒜          N k = p ^ r * Q k := (𝓢                   (hpr_dvd_ch k hk)).symm
    rw [hch, 𝓇           , 𝒸           , mul_pow, ← pow_mul, mul_comm r 2]
    ring
  rw [hfactor, show 2 * r + 1 + v = 2 * r + s by omega, pow_add]
  refine mul_dvd_mul dvd_rfl ?_
  rw [← 𝒸           , ← 𝒥                                ]
  -- Reindex filtered range (M*p) to (q, t) ∈ range M × Icc 1 (p - 1)
  have hreindex : ((∑ k ∈ (range (M * p)).filter (fun k => ¬ p ∣ k),
        (𝒜          (R * N + M * p - k) (R * N) : ℤ) * (Q k : ℤ) ^ 2 : ℤ) : ZMod (p ^ s)) =
      ∑ q ∈ range M, ∑ t ∈ Icc 1 (p - 1),
        (𝒜          (R * N + M * p - (q * p + t)) (R * N) : ZMod (p ^ s)) *
          (Q (q * p + t) : ZMod (p ^ s)) ^ 2 := by
    rw [𝒾           , ← sum_product']
    refine sum_bij (fun k _ => (k / p, k % p)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [mem_filter, mem_range] at hk
      have hmod0 : k % p ≠ 0 := by intro h0; exact hk.2 (𝔁                      h0)
      have hmod_lt : k % p < p := 𝓽          k hp.pos
      refine mem_product.mpr ⟨mem_range.mpr (𝓩                    (by rw [mul_comm]; exact hk.1)),
        mem_Icc.mpr ⟨by omega, by omega⟩⟩
    · intro a _ b _ hab
      have h1 : a / p = b / p := congrArg Prod.fst hab
      have h2 : a % p = b % p := congrArg Prod.snd hab
      rw [← 𝓌               a p, ← 𝓌               b p, h1, h2]
    · intro ⟨q, t⟩ hqt
      rw [mem_product, mem_range, mem_Icc] at hqt
      have hlt : q * p + t < M * p := by
        have : (q + 1) * p ≤ M * p := 𝒯                    p (by omega)
        rw [𝒷          , one_mul] at this; omega
      have hnd : ¬ p ∣ q * p + t := by
        intro hd; have : p ∣ t := (𝒽                 (dvd_mul_left p q)).mp hd
        have := 𝒦             (by omega) this; omega
      refine ⟨q * p + t, mem_filter.mpr ⟨mem_range.mpr hlt, hnd⟩, ?_⟩
      ext
      · dsimp; rw [mul_comm, 𝓸               hp.pos, 𝓵                (by omega), add_zero]
      · dsimp; rw [mul_comm, 𝓷              , 𝓴                (by omega)]
    · intro k _
      dsimp
      rw [show k / p * p + k % p = k by simpa [mul_comm] using 𝓌               k p]
      simp
  rw [hreindex]
  have hQ_mod : ∀ q ∈ range M, ∀ t ∈ Icc 1 (p - 1),
      (Q (q * p + t) : ZMod (p ^ s)) ^ 2 =
      (m : ZMod (p ^ s)) ^ 2 * (((q * p + t : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 *
        (𝒜          (N0 - 1) q : ZMod (p ^ s)) ^ 2 := by
    intro q hq t ht
    rw [mem_range] at hq; rw [mem_Icc] at ht
    set k := q * p + t
    have hk0 : 0 < k := by omega
    have hkN : k < N := by
      have : (q + 1) * p ≤ N0 * p := 𝒯                    p (by omega)
      rw [𝒷          , one_mul] at this; omega
    have hnd : ¬ p ∣ k := by
      intro hd; have : p ∣ t := (𝒽                 (dvd_mul_left p q)).mp hd
      have := 𝒦             (by omega) this; omega
    have hkQ : k * Q k = m * 𝒜          (N - 1) (k - 1) := by
      apply 𝓋                   (pow_pos hp.pos r)
      have hch_eq : p ^ r * Q k = 𝒜          N k := 𝓢                   (hpr_dvd_ch k
        (mem_filter.mpr ⟨mem_range.mpr (by
          have : (q + 1) * p ≤ M * p := 𝒯                    p (by omega)
          rw [𝒷          , one_mul] at this; omega), hnd⟩))
      have hrec : k * 𝒜          N k = N * 𝒜          (N - 1) (k - 1) := by
        have h := 𝓐                         (N - 1) (k - 1)
        rw [𝒢                  (by omega), 𝒢                  hk0] at h; linarith
      calc p ^ r * (k * Q k) = k * (p ^ r * Q k) := by ring
        _ = k * 𝒜          N k := by rw [hch_eq]
        _ = N * 𝒜          (N - 1) (k - 1) := hrec
        _ = p ^ r * (m * 𝒜          (N - 1) (k - 1)) := by simp only [N]; ring
    have hcop : Nat.Coprime k (p ^ s) :=
      (𝒴.mp                (hp.coprime_iff_not_dvd.mpr hnd)).pow_right s
    have hku : (k : ZMod (p ^ s)) * (k : ZMod (p ^ s))⁻¹ = 1 :=
      𝓔                    _ ((𝓃                       k (p ^ s)).mpr hcop)
    have hQ_eq : (Q k : ZMod (p ^ s)) =
        (m : ZMod (p ^ s)) * (k : ZMod (p ^ s))⁻¹ * (𝒜          (N - 1) (k - 1) : ZMod (p ^ s)) := by
      have hcast := congrArg (fun n : ℕ => (n : ZMod (p ^ s))) hkQ
      simp only [𝓇           ] at hcast
      calc (Q k : ZMod (p ^ s)) = ((k : ZMod (p ^ s)) * (k : ZMod (p ^ s))⁻¹) * (Q k : ZMod (p ^ s)) := by
            rw [hku, one_mul]
        _ = (k : ZMod (p ^ s))⁻¹ * ((k : ZMod (p ^ s)) * (Q k : ZMod (p ^ s))) := by ring
        _ = (k : ZMod (p ^ s))⁻¹ * ((m : ZMod (p ^ s)) * (𝒜          (N - 1) (k - 1) : ZMod (p ^ s))) := by
            rw [hcast]
        _ = _ := by ring
    have hch_mod := choose_sub_one_mod_pe (e := s) (B := N) (B' := N0) (q := q) (t := t - 1)
      hp (by omega) hNp hNs (by omega) (by omega)
    rw [show q * p + (t - 1) = k - 1 by omega] at hch_mod
    rw [hQ_eq, mul_pow, mul_pow, hch_mod, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul,
      show (-1 : ZMod (p ^ s)) ^ 2 = 1 by ring, one_pow, one_mul]
  have houter_mod : ∀ q ∈ range M, ∀ t ∈ Icc 1 (p - 1),
      (𝒜          (R * N + M * p - (q * p + t)) (R * N) : ZMod (p ^ s)) =
      (𝒜          (R * N0 + M - 1 - q) (R * N0) : ZMod (p ^ s)) := by
    intro q hq t ht
    rw [mem_range] at hq; rw [mem_Icc] at ht
    have h1 : R * N + M * p - (q * p + t) = R * N + (M - 1 - q) * p + (p - t) := by
      have : (M - 1 - q) * p + p = (M - q) * p := by
        rw [show M - q = (M - 1 - q) + 1 by omega, 𝒷          , one_mul]
      have : q * p + (M - q) * p = M * p := by
        rw [← 𝒷          , 𝒳                   (by omega)]
      omega
    have h2 : 𝒜          (R * N + (M - 1 - q) * p + (p - t)) (R * N) =
        𝒜          (R * N + (M - 1 - q) * p + (p - t)) ((M - 1 - q) * p + (p - t)) := by
      rw [← 𝓎               (show R * N ≤ R * N + (M - 1 - q) * p + (p - t) by omega),
        show R * N + (M - 1 - q) * p + (p - t) - R * N = (M - 1 - q) * p + (p - t) by omega]
    have h3 : 𝒜          (R * N0 + (M - 1 - q)) (M - 1 - q) =
        𝒜          (R * N0 + M - 1 - q) (R * N0) := by
      rw [← 𝓎               (show M - 1 - q ≤ R * N0 + (M - 1 - q) by omega),
        show R * N0 + (M - 1 - q) - (M - 1 - q) = R * N0 by omega,
        show R * N0 + (M - 1 - q) = R * N0 + M - 1 - q by omega]
    rw [h1, h2, ← h3]
    exact choose_add_mod_pe (e := s) (A := R * N) (A' := R * N0) (q := M - 1 - q) (t := p - t)
      hp (by omega) (by rw [hNp]; ring) (dvd_mul_of_dvd_right hNs R) (by omega)
  have hsum_eq : ∑ q ∈ range M, ∑ t ∈ Icc 1 (p - 1),
        (𝒜          (R * N + M * p - (q * p + t)) (R * N) : ZMod (p ^ s)) *
          (Q (q * p + t) : ZMod (p ^ s)) ^ 2 =
      (m : ZMod (p ^ s)) ^ 2 * ∑ q ∈ range M,
        (((𝒜          (R * N0 + M - 1 - q) (R * N0) : ℤ) * (𝒜          (N0 - 1) q : ℤ) ^ 2 : ℤ) : ZMod (p ^ s)) *
        ∑ t ∈ Icc 1 (p - 1), (((q * p + t : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun t ht => ?_
    rw [houter_mod q hq t ht, hQ_mod q hq t ht]
    push_cast; ring
  rw [hsum_eq]
  suffices hzero : ∑ q ∈ range M,
      (((𝒜          (R * N0 + M - 1 - q) (R * N0) : ℤ) * (𝒜          (N0 - 1) q : ℤ) ^ 2 : ℤ) : ZMod (p ^ s)) *
      ∑ t ∈ Icc 1 (p - 1), (((q * p + t : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 = 0 by
    rw [hzero, mul_zero]
  -- Apply moment_cong_generic to F_A!
  set FA : ℕ → ℕ → ℕ → ℕ → ℤ := fun A B M q =>
    (𝒜          (A + M - 1 - q) A : ℤ) * (𝒜          (B - 1) q : ℤ) ^ 2
  set PA : ℕ → ℕ → ℕ → Prop := fun _ B M => 0 < B ∧ M ≤ B
  have hFA_mom := moment_cong_generic hp h5 FA PA
    (fun A B M hP _ hB1 hM1 => by
      refine ⟨𝓶           (𝒦             hP.1 hB1) hp.pos, 𝔉                    hP.2⟩)
    (fun e A B M he hP hAe hBe hMe q' hq' t ht => by
      have hA1 : p ∣ A := dvd_trans (dvd_pow_self p (by omega)) hAe
      have hB1 : p ∣ B := dvd_trans (dvd_pow_self p (by omega)) hBe
      have hM1 : p ∣ M := dvd_trans (dvd_pow_self p (by omega)) hMe
      have hA_eq : A = (A / p) * p := (𝒵                  hA1).symm
      have hB_eq : B = (B / p) * p := (𝒵                  hB1).symm
      have hM_eq : M = (M / p) * p := (𝒵                  hM1).symm
      have hqt_lt : q' * p + t < B := by
        have h1 : (q' + 1) * p ≤ (M / p) * p := 𝒯                    p (by omega)
        have h2 : M ≤ B := hP.2
        nlinarith
      have hchB := choose_sub_one_mod_pe hp he hB_eq hBe ht hqt_lt
      have hchA : (𝒜          (A + M - 1 - (q' * p + t)) A : ZMod (p ^ e)) =
          (𝒜          (A / p + M / p - 1 - q') (A / p) : ZMod (p ^ e)) := by
        have h1 : A + M - 1 - (q' * p + t) = A + (M / p - 1 - q') * p + (p - 1 - t) := by
          have hMp : (M / p - 1 - q') * p + p = (M / p - q') * p := by
            rw [show M / p - q' = (M / p - 1 - q') + 1 by omega, 𝒷          , one_mul]
          have hMp2 : q' * p + (M / p - q') * p = M := by
            rw [← 𝒷          , 𝒳                   (by omega), ← hM_eq]
          omega
        have h2 : 𝒜          (A + (M / p - 1 - q') * p + (p - 1 - t)) A =
            𝒜          (A + (M / p - 1 - q') * p + (p - 1 - t)) ((M / p - 1 - q') * p + (p - 1 - t)) := by
          rw [← 𝓎               (show A ≤ A + (M / p - 1 - q') * p + (p - 1 - t) by omega),
            show A + (M / p - 1 - q') * p + (p - 1 - t) - A = (M / p - 1 - q') * p + (p - 1 - t) by omega]
        have h3 : 𝒜          (A / p + (M / p - 1 - q')) (M / p - 1 - q') =
            𝒜          (A / p + M / p - 1 - q') (A / p) := by
          rw [← 𝓎               (Nat.le_add_left _ _), 𝓖                 ,
            𝔗          , 𝔗          , Nat.add_sub_assoc (by omega : 1 + q' ≤ M / p)]
        rw [h1, h2, ← h3]
        exact choose_add_mod_pe hp he hA_eq hAe (by omega)
      simp only [FA, 𝒰           , 𝓂           , 𝒪               ]
      rw [hchA, hchB, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul,
        show (-1 : ZMod (p ^ e)) ^ 2 = 1 by ring, one_pow, one_mul])
    v (R * N0) N0 M ⟨𝓀           hm (pow_pos hp.pos _), hMN0⟩ (dvd_mul_of_dvd_right hN0v R) hN0v hMv
  exact weighted_inv_sq_sum_dvd hp h5 (by omega) M (FA (R * N0) N0 M)
    (by simpa [s] using hFA_mom.1) (by simpa [s] using hFA_mom.2)
-- Fixed-M non-p sum for row_B!
private lemma fixed_M_non_p_sum_B {p m r R M : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hm : 0 < m) (hr : 0 < r) (hR : 1 ≤ R) (hM1 : 1 ≤ M) (hMN0 : M ≤ m * p ^ (r - 1)) :
    ((p : ℤ) ^ (2 * r + 1 + min (r - 1) (padicValNat p M))) ∣
      ∑ k ∈ (range (M * p)).filter (fun k => ¬ p ∣ k),
        (-1 : ℤ) ^ (M * p - 1 - k) * (𝒜          (R * (m * p ^ r) - 1) (M * p - 1 - k) : ℤ) *
          (𝒜          (m * p ^ r + k - 1) k : ℤ) ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  set N := m * p ^ r
  set N0 := m * p ^ (r - 1)
  set v := min (r - 1) (padicValNat p M)
  set s := v + 1
  have hs_le : s ≤ r := by omega
  have hNp : N = N0 * p := by
    simp only [N, N0]; rw [mul_assoc, ← pow_succ, 𝒢                  hr]
  have hN_pos : 0 < N := 𝓀           hm (pow_pos hp.pos r)
  have hNs : p ^ s ∣ N := dvd_mul_of_dvd_right (pow_dvd_pow p hs_le) m
  have hN0v : p ^ v ∣ N0 := dvd_mul_of_dvd_right (pow_dvd_pow p (min_le_left _ _)) m
  have hMv : p ^ v ∣ M := dvd_trans (pow_dvd_pow p (min_le_right _ _)) pow_padicValNat_dvd
  have hpr_dvd_ch : ∀ k ∈ (range (M * p)).filter (fun k => ¬ p ∣ k),
      p ^ r ∣ 𝒜          (N + k - 1) k := by
    intro k hk
    rw [mem_filter, mem_range] at hk
    have hk0 : 0 < k := by by_contra h0; have : k = 0 := (by omega); subst this; exact hk.2 (dvd_zero p)
    have hval0 : padicValNat p k = 0 := padicValNat.eq_zero_of_not_dvd hk.2
    have h := choose_add_sub_one_dvd_pow_sub_val hp (dvd_mul_left (p ^ r) m) hN_pos hk0
    simpa [hval0] using h
  set Q : ℕ → ℕ := fun k => 𝒜          (N + k - 1) k / p ^ r
  have hfactor : ∑ k ∈ (range (M * p)).filter (fun k => ¬ p ∣ k),
        (-1 : ℤ) ^ (M * p - 1 - k) * (𝒜          (R * N - 1) (M * p - 1 - k) : ℤ) *
          (𝒜          (N + k - 1) k : ℤ) ^ 2 =
      (p : ℤ) ^ (2 * r) * ∑ k ∈ (range (M * p)).filter (fun k => ¬ p ∣ k),
        (-1 : ℤ) ^ (M * p - 1 - k) * (𝒜          (R * N - 1) (M * p - 1 - k) : ℤ) * (Q k : ℤ) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hch : 𝒜          (N + k - 1) k = p ^ r * Q k := (𝓢                   (hpr_dvd_ch k hk)).symm
    rw [hch, 𝓇           , 𝒸           , mul_pow, ← pow_mul, mul_comm r 2]
    ring
  rw [hfactor, show 2 * r + 1 + v = 2 * r + s by omega, pow_add]
  refine mul_dvd_mul dvd_rfl ?_
  rw [← 𝒸           , ← 𝒥                                ]
  have hreindex : ((∑ k ∈ (range (M * p)).filter (fun k => ¬ p ∣ k),
        (-1 : ℤ) ^ (M * p - 1 - k) * (𝒜          (R * N - 1) (M * p - 1 - k) : ℤ) * (Q k : ℤ) ^ 2 : ℤ) : ZMod (p ^ s)) =
      ∑ q ∈ range M, ∑ t ∈ Icc 1 (p - 1),
        (-1 : ZMod (p ^ s)) ^ (M * p - 1 - (q * p + t)) *
        (𝒜          (R * N - 1) (M * p - 1 - (q * p + t)) : ZMod (p ^ s)) *
        (Q (q * p + t) : ZMod (p ^ s)) ^ 2 := by
    rw [𝒾           , ← sum_product']
    refine sum_bij (fun k _ => (k / p, k % p)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [mem_filter, mem_range] at hk
      have hmod0 : k % p ≠ 0 := by intro h0; exact hk.2 (𝔁                      h0)
      have hmod_lt : k % p < p := 𝓽          k hp.pos
      refine mem_product.mpr ⟨mem_range.mpr (𝓩                    (by rw [mul_comm]; exact hk.1)),
        mem_Icc.mpr ⟨by omega, by omega⟩⟩
    · intro a _ b _ hab
      have h1 : a / p = b / p := congrArg Prod.fst hab
      have h2 : a % p = b % p := congrArg Prod.snd hab
      rw [← 𝓌               a p, ← 𝓌               b p, h1, h2]
    · intro ⟨q, t⟩ hqt
      rw [mem_product, mem_range, mem_Icc] at hqt
      have hlt : q * p + t < M * p := by
        have : (q + 1) * p ≤ M * p := 𝒯                    p (by omega)
        rw [𝒷          , one_mul] at this; omega
      have hnd : ¬ p ∣ q * p + t := by
        intro hd; have : p ∣ t := (𝒽                 (dvd_mul_left p q)).mp hd
        have := 𝒦             (by omega) this; omega
      refine ⟨q * p + t, mem_filter.mpr ⟨mem_range.mpr hlt, hnd⟩, ?_⟩
      ext
      · dsimp; rw [mul_comm, 𝓸               hp.pos, 𝓵                (by omega), add_zero]
      · dsimp; rw [mul_comm, 𝓷              , 𝓴                (by omega)]
    · intro k _
      dsimp
      rw [show k / p * p + k % p = k by simpa [mul_comm] using 𝓌               k p]
      simp
  rw [hreindex]
  have hQ_mod : ∀ q ∈ range M, ∀ t ∈ Icc 1 (p - 1),
      (Q (q * p + t) : ZMod (p ^ s)) ^ 2 =
      (m : ZMod (p ^ s)) ^ 2 * (((q * p + t : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 *
        (𝒜          (N0 + q) q : ZMod (p ^ s)) ^ 2 := by
    intro q hq t ht
    rw [mem_range] at hq; rw [mem_Icc] at ht
    set k := q * p + t
    have hk0 : 0 < k := by omega
    have hnd : ¬ p ∣ k := by
      intro hd; have : p ∣ t := (𝒽                 (dvd_mul_left p q)).mp hd
      have := 𝒦             (by omega) this; omega
    have hkQ : k * Q k = m * 𝒜          (N + k - 1) (k - 1) := by
      apply 𝓋                   (pow_pos hp.pos r)
      have hch_eq : p ^ r * Q k = 𝒜          (N + k - 1) k := 𝓢                   (hpr_dvd_ch k
        (mem_filter.mpr ⟨mem_range.mpr (by
          have : (q + 1) * p ≤ M * p := 𝒯                    p (by omega)
          rw [𝒷          , one_mul] at this; omega), hnd⟩))
      have hrec : k * 𝒜          (N + k - 1) k = N * 𝒜          (N + k - 1) (k - 1) := by
        have h := 𝓿                        (N + k - 1) (k - 1)
        rw [𝒢                  hk0, show N + k - 1 - (k - 1) = N by omega] at h; linarith
      calc p ^ r * (k * Q k) = k * (p ^ r * Q k) := by ring
        _ = k * 𝒜          (N + k - 1) k := by rw [hch_eq]
        _ = N * 𝒜          (N + k - 1) (k - 1) := hrec
        _ = p ^ r * (m * 𝒜          (N + k - 1) (k - 1)) := by simp only [N]; ring
    have hcop : Nat.Coprime k (p ^ s) :=
      (𝒴.mp                (hp.coprime_iff_not_dvd.mpr hnd)).pow_right s
    have hku : (k : ZMod (p ^ s)) * (k : ZMod (p ^ s))⁻¹ = 1 :=
      𝓔                    _ ((𝓃                       k (p ^ s)).mpr hcop)
    have hQ_eq : (Q k : ZMod (p ^ s)) =
        (m : ZMod (p ^ s)) * (k : ZMod (p ^ s))⁻¹ * (𝒜          (N + k - 1) (k - 1) : ZMod (p ^ s)) := by
      have hcast := congrArg (fun n : ℕ => (n : ZMod (p ^ s))) hkQ
      simp only [𝓇           ] at hcast
      calc (Q k : ZMod (p ^ s)) = ((k : ZMod (p ^ s)) * (k : ZMod (p ^ s))⁻¹) * (Q k : ZMod (p ^ s)) := by
            rw [hku, one_mul]
        _ = (k : ZMod (p ^ s))⁻¹ * ((k : ZMod (p ^ s)) * (Q k : ZMod (p ^ s))) := by ring
        _ = (k : ZMod (p ^ s))⁻¹ * ((m : ZMod (p ^ s)) * (𝒜          (N + k - 1) (k - 1) : ZMod (p ^ s))) := by
            rw [hcast]
        _ = _ := by ring
    have hch_mod := choose_add_mod_pe (e := s) (A := N) (A' := N0) (q := q) (t := t - 1)
      hp (by omega) hNp hNs (by omega)
    rw [show N + q * p + (t - 1) = N + k - 1 by omega, show q * p + (t - 1) = k - 1 by omega] at hch_mod
    rw [hQ_eq, mul_pow, mul_pow, hch_mod]
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have heven_pm1 : Even (p - 1) := by rcases hodd_p with ⟨k, hk⟩; exact ⟨k, by omega⟩
  have houter_mod : ∀ q ∈ range M, ∀ t ∈ Icc 1 (p - 1),
      (-1 : ZMod (p ^ s)) ^ (M * p - 1 - (q * p + t)) *
      (𝒜          (R * N - 1) (M * p - 1 - (q * p + t)) : ZMod (p ^ s)) =
      (-1 : ZMod (p ^ s)) ^ (M - 1 - q) * (𝒜          (R * N0 - 1) (M - 1 - q) : ZMod (p ^ s)) := by
    intro q hq t ht
    rw [mem_range] at hq; rw [mem_Icc] at ht
    set a := M - 1 - q
    set u := p - 1 - t
    have hidx : M * p - 1 - (q * p + t) = a * p + u := by
      have h1 : a * p + p = (M - q) * p := by
        rw [show M - q = a + 1 by omega, 𝒷          , one_mul]
      have h2 : q * p + (M - q) * p = M * p := by
        rw [← 𝒷          , 𝒳                   (by omega)]
      omega
    have hlt_RN : a * p + u < R * N := by
      have h1 : M * p ≤ N0 * p := 𝒯                    p hMN0
      have h2 : N ≤ R * N := 𝓚                      N hR
      omega
    have hch := choose_sub_one_mod_pe (e := s) (B := R * N) (B' := R * N0) (q := a) (t := u)
      hp (by omega) (by rw [hNp]; ring) (dvd_mul_of_dvd_right hNs R) (by omega) hlt_RN
    rw [hidx, hch, ← mul_assoc, ← pow_add]
    congr 1
    have hpow_eq : (-1 : ZMod (p ^ s)) ^ (a * p + u + (a * (p - 1) + u)) = (-1 : ZMod (p ^ s)) ^ a := by
      have h1 : a * p + u + (a * (p - 1) + u) = a + 2 * (a * (p - 1) + u) := by
        have : p = (p - 1) + 1 := by omega
        calc a * p + u + (a * (p - 1) + u) = a * ((p - 1) + 1) + u + (a * (p - 1) + u) := by rw [← this]
          _ = a + 2 * (a * (p - 1) + u) := by ring
      rw [h1, pow_add (-1 : ZMod (p ^ s)), pow_mul (-1 : ZMod (p ^ s)),
        show (-1 : ZMod (p ^ s)) ^ 2 = 1 by ring, one_pow, mul_one]
    exact hpow_eq
  have hsum_eq : ∑ q ∈ range M, ∑ t ∈ Icc 1 (p - 1),
        (-1 : ZMod (p ^ s)) ^ (M * p - 1 - (q * p + t)) *
        (𝒜          (R * N - 1) (M * p - 1 - (q * p + t)) : ZMod (p ^ s)) *
        (Q (q * p + t) : ZMod (p ^ s)) ^ 2 =
      (m : ZMod (p ^ s)) ^ 2 * ∑ q ∈ range M,
        (((-1 : ℤ) ^ (M - 1 - q) * (𝒜          (R * N0 - 1) (M - 1 - q) : ℤ) *
          (𝒜          (N0 + q) q : ℤ) ^ 2 : ℤ) : ZMod (p ^ s)) *
        ∑ t ∈ Icc 1 (p - 1), (((q * p + t : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun t ht => ?_
    rw [houter_mod q hq t ht, hQ_mod q hq t ht]
    push_cast; ring
  rw [hsum_eq]
  suffices hzero : ∑ q ∈ range M,
      (((-1 : ℤ) ^ (M - 1 - q) * (𝒜          (R * N0 - 1) (M - 1 - q) : ℤ) *
        (𝒜          (N0 + q) q : ℤ) ^ 2 : ℤ) : ZMod (p ^ s)) *
      ∑ t ∈ Icc 1 (p - 1), (((q * p + t : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 = 0 by
    rw [hzero, mul_zero]
  set FB : ℕ → ℕ → ℕ → ℕ → ℤ := fun A B M q =>
    (-1 : ℤ) ^ (M - 1 - q) * (𝒜          (A - 1) (M - 1 - q) : ℤ) * (𝒜          (B + q) q : ℤ) ^ 2
  set PB : ℕ → ℕ → ℕ → Prop := fun A _ M => 0 < A ∧ M ≤ A
  have hFB_mom := moment_cong_generic hp h5 FB PB
    (fun A B M hP hA1 _ hM1 => ⟨𝓶           (𝒦             hP.1 hA1) hp.pos, 𝔉                    hP.2⟩)
    (fun e A B M he hP hAe hBe hMe q' hq' t ht => by
      have hA1 : p ∣ A := dvd_trans (dvd_pow_self p (by omega)) hAe
      have hB1 : p ∣ B := dvd_trans (dvd_pow_self p (by omega)) hBe
      have hM1 : p ∣ M := dvd_trans (dvd_pow_self p (by omega)) hMe
      have hA_eq : A = (A / p) * p := (𝒵                  hA1).symm
      have hB_eq : B = (B / p) * p := (𝒵                  hB1).symm
      have hM_eq : M = (M / p) * p := (𝒵                  hM1).symm
      have hchB := choose_add_mod_pe (q := q') hp he hB_eq hBe ht
      set a := M / p - 1 - q'
      set u := p - 1 - t
      have hidx : M - 1 - (q' * p + t) = a * p + u := by
        have h1 : a * p + p = (M / p - q') * p := by
          rw [show M / p - q' = a + 1 by omega, 𝒷          , one_mul]
        have h2 : q' * p + (M / p - q') * p = M := by
          rw [← 𝒷          , 𝒳                   (by omega), ← hM_eq]
        omega
      have hlt_A : a * p + u < A := by
        have h1 := hP.2
        have hM_pos : 0 < M := by
          have : 0 < M / p := by omega
          rw [hM_eq]; exact 𝓀           this hp.pos
        rw [← hidx]; omega
      have hchA := choose_sub_one_mod_pe hp he hA_eq hAe (by omega) hlt_A
      simp only [FB, 𝒰           , 𝓂           , 𝓲           , 𝓱           , 𝒪               ]
      rw [hidx, hchA, show B + (q' * p + t) = B + q' * p + t by omega, hchB]
      have hpow_eq : (-1 : ZMod (p ^ e)) ^ (a * p + u) * (-1 : ZMod (p ^ e)) ^ (a * (p - 1) + u) =
          (-1 : ZMod (p ^ e)) ^ a := by
        rw [← pow_add]
        have h1 : a * p + u + (a * (p - 1) + u) = a + 2 * (a * (p - 1) + u) := by
          have : p = (p - 1) + 1 := by omega
          calc a * p + u + (a * (p - 1) + u) = a * ((p - 1) + 1) + u + (a * (p - 1) + u) := by rw [← this]
            _ = a + 2 * (a * (p - 1) + u) := by ring
        rw [h1, pow_add, pow_mul, show (-1 : ZMod (p ^ e)) ^ 2 = 1 by ring, one_pow, mul_one]
      calc (-1 : ZMod (p ^ e)) ^ (a * p + u) *
              ((-1 : ZMod (p ^ e)) ^ (a * (p - 1) + u) * (𝒜          (A / p - 1) a : ZMod (p ^ e))) *
              (𝒜          (B / p + q') q' : ZMod (p ^ e)) ^ 2
          = ((-1 : ZMod (p ^ e)) ^ (a * p + u) * (-1 : ZMod (p ^ e)) ^ (a * (p - 1) + u)) *
              (𝒜          (A / p - 1) a : ZMod (p ^ e)) *
              (𝒜          (B / p + q') q' : ZMod (p ^ e)) ^ 2 := by ring
        _ = _ := by rw [hpow_eq])
    v (R * N0) N0 M ⟨𝓀           hR (𝓀           hm (pow_pos hp.pos _)),
      le_trans hMN0 (𝓚                      N0 hR)⟩
    (dvd_mul_of_dvd_right hN0v R) hN0v hMv
  exact weighted_inv_sq_sum_dvd hp h5 (by omega) M (FB (R * N0) N0 M)
    (by simpa [s] using hFB_mom.1) (by simpa [s] using hFB_mom.2)
-- Helper: Jacobsthal for squared binomials C(N0*p, k*p)^2 ≡ C(N0, k)^2 (mod p^(3*r))
private lemma jacobsthal_sq_A {p m r k : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hr : 0 < r)
    (hk : k ≤ m * p ^ (r - 1)) :
    ((p : ℤ) ^ (3 * r)) ∣
      ((𝒜          (m * p ^ r) (k * p) : ℤ) ^ 2 - (𝒜          (m * p ^ (r - 1)) k : ℤ) ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  set N0 := m * p ^ (r - 1)
  have hNp : m * p ^ r = N0 * p := by
    simp only [N0]; rw [mul_assoc, ← pow_succ, 𝒢                  hr]
  rw [hNp]
  by_cases hk0 : k = 0
  · subst hk0; simp
  by_cases hkN : k = N0
  · subst hkN; simp
  set v := min (r - 1) (padicValNat p k)
  have hN0_dvd : p ^ (r - 1) ∣ N0 := dvd_mul_left _ m
  have hk_dvd : p ^ v ∣ k := dvd_trans (pow_dvd_pow p (min_le_right _ _)) pow_padicValNat_dvd
  have hc_dvd : p ^ v ∣ N0 - k := 𝓜           (dvd_trans (pow_dvd_pow p (min_le_left _ _)) hN0_dvd) hk_dvd
  have hch_dvd : p ^ (r - 1 - v) ∣ 𝒜          N0 k :=
    choose_dvd_pow_sub_val hp hN0_dvd (by omega) hk
  have hchp_dvd : p ^ (r - 1 - v) ∣ 𝒜          (N0 * p) (k * p) := by
    have h1 := choose_dvd_pow_sub_val (N := N0 * p) (k := k * p) hp
      (by rw [← hNp]; exact dvd_mul_left (p ^ r) m) (𝓀           (by omega) hp.pos)
      (𝒯                    p hk)
    have hvp : padicValNat p (k * p) = padicValNat p k + 1 := by
      rw [padicValNat.mul (by omega) hp.ne_zero, padicValNat.self hp.one_lt]
    rw [hvp] at h1
    exact dvd_trans (pow_dvd_pow p (by omega)) h1
  have hjac := jacobsthal_theorem hp h5 hk hN0_dvd hk_dvd hc_dvd hch_dvd
  have hsum_dvd : (p : ℤ) ^ (r - 1 - v) ∣
      (𝒜          (N0 * p) (k * p) : ℤ) + (𝒜          N0 k : ℤ) :=
    dvd_add (by exact_mod_cast hchp_dvd) (by exact_mod_cast hch_dvd)
  have hmul : ((p : ℤ) ^ (3 + (r - 1) + v + v + (r - 1 - v))) * ((p : ℤ) ^ (r - 1 - v)) ∣
      ((𝒜          (N0 * p) (k * p) : ℤ) - (𝒜          N0 k : ℤ)) *
      ((𝒜          (N0 * p) (k * p) : ℤ) + (𝒜          N0 k : ℤ)) :=
    mul_dvd_mul hjac hsum_dvd
  rw [← pow_add] at hmul
  have hexp : 3 * r ≤ 3 + (r - 1) + v + v + (r - 1 - v) + (r - 1 - v) := by omega
  have hdiff_sq : (𝒜          (N0 * p) (k * p) : ℤ) ^ 2 - (𝒜          N0 k : ℤ) ^ 2 =
      ((𝒜          (N0 * p) (k * p) : ℤ) - (𝒜          N0 k : ℤ)) *
      ((𝒜          (N0 * p) (k * p) : ℤ) + (𝒜          N0 k : ℤ)) := by ring
  rw [hdiff_sq]
  exact dvd_trans (pow_dvd_pow (p : ℤ) hexp) hmul
private lemma jacobsthal_sq_B {p m r k : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hm : 0 < m) (hr : 0 < r) :
    ((p : ℤ) ^ (3 * r)) ∣
      ((𝒜          (m * p ^ r + k * p - 1) (k * p) : ℤ) ^ 2 -
        (𝒜          (m * p ^ (r - 1) + k - 1) k : ℤ) ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  set N0 := m * p ^ (r - 1)
  have hNp : m * p ^ r = N0 * p := by
    simp only [N0]; rw [mul_assoc, ← pow_succ, 𝒢                  hr]
  rw [hNp]
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hN0_pos : 0 < N0 := 𝓀           hm (pow_pos hp.pos _)
  set v := min (r - 1) (padicValNat p k)
  have hN0_dvd : p ^ (r - 1) ∣ N0 := dvd_mul_left _ m
  have hk_dvd : p ^ v ∣ k := dvd_trans (pow_dvd_pow p (min_le_right _ _)) pow_padicValNat_dvd
  have ha_dvd : p ^ v ∣ N0 + k := 𝔚           (dvd_trans (pow_dvd_pow p (min_le_left _ _)) hN0_dvd) hk_dvd
  -- Use exact relation: (N0 + k) * C(N0 + k - 1, k) = N0 * C(N0 + k, k)!
  have hrel0 : (N0 + k) * 𝒜          (N0 + k - 1) k = N0 * 𝒜          (N0 + k) k := by
    apply 𝓅                    (mul_pos (𝒱                 k) (𝒱                 (N0 - 1)))
    have ha := 𝒞                                      (show k ≤ N0 + k - 1 by omega)
    have hb := 𝒞                                      (show k ≤ N0 + k by omega)
    rw [show N0 + k - 1 - k = N0 - 1 by omega] at ha
    rw [show N0 + k - k = N0 by omega] at hb
    have hf1 : (N0 + k).factorial = (N0 + k) * (N0 + k - 1).factorial := by
      have hsub : (N0 + k - 1) + 1 = N0 + k := by omega
      rw [← hsub, 𝒲                 , 𝓖                 ]
    have hf2 : N0.factorial = N0 * (N0 - 1).factorial := by
      have hsub : (N0 - 1) + 1 = N0 := by omega
      rw [← hsub, 𝒲                 , 𝓖                 ]
    calc (N0 + k) * 𝒜          (N0 + k - 1) k * (k.factorial * (N0 - 1).factorial)
        = (N0 + k) * (𝒜          (N0 + k - 1) k * k.factorial * (N0 - 1).factorial) := by ring
      _ = (N0 + k) * (N0 + k - 1).factorial := by rw [ha]
      _ = (N0 + k).factorial := hf1.symm
      _ = 𝒜          (N0 + k) k * k.factorial * N0.factorial := hb.symm
      _ = 𝒜          (N0 + k) k * k.factorial * (N0 * (N0 - 1).factorial) := by rw [hf2]
      _ = N0 * 𝒜          (N0 + k) k * (k.factorial * (N0 - 1).factorial) := by ring
  have hrel1 : (N0 + k) * 𝒜          (N0 * p + k * p - 1) (k * p) = N0 * 𝒜          ((N0 + k) * p) (k * p) := by
    apply 𝓋                   hp.pos
    have h : (N0 * p + k * p) * 𝒜          (N0 * p + k * p - 1) (k * p) =
        (N0 * p) * 𝒜          (N0 * p + k * p) (k * p) := by
      apply 𝓅                    (mul_pos (𝒱                 (k * p)) (𝒱                 (N0 * p - 1)))
      have hN0p : 1 ≤ N0 * p := 𝓀           hN0_pos hp.pos
      have ha := 𝒞                                      (show k * p ≤ N0 * p + k * p - 1 by omega)
      have hb := 𝒞                                      (show k * p ≤ N0 * p + k * p by omega)
      rw [show N0 * p + k * p - 1 - k * p = N0 * p - 1 by omega] at ha
      rw [show N0 * p + k * p - k * p = N0 * p by omega] at hb
      have hf1 : (N0 * p + k * p).factorial = (N0 * p + k * p) * (N0 * p + k * p - 1).factorial := by
        have hsub : (N0 * p + k * p - 1) + 1 = N0 * p + k * p := by omega
        rw [← hsub, 𝒲                 , 𝓖                 ]
      have hf2 : (N0 * p).factorial = (N0 * p) * (N0 * p - 1).factorial := by
        have hsub : (N0 * p - 1) + 1 = N0 * p := by omega
        rw [← hsub, 𝒲                 , 𝓖                 ]
      calc (N0 * p + k * p) * 𝒜          (N0 * p + k * p - 1) (k * p) * ((k * p).factorial * (N0 * p - 1).factorial)
          = (N0 * p + k * p) * (𝒜          (N0 * p + k * p - 1) (k * p) * (k * p).factorial * (N0 * p - 1).factorial) := by ring
        _ = (N0 * p + k * p) * (N0 * p + k * p - 1).factorial := by rw [ha]
        _ = (N0 * p + k * p).factorial := hf1.symm
        _ = 𝒜          (N0 * p + k * p) (k * p) * (k * p).factorial * (N0 * p).factorial := hb.symm
        _ = 𝒜          (N0 * p + k * p) (k * p) * (k * p).factorial * ((N0 * p) * (N0 * p - 1).factorial) := by rw [hf2]
        _ = (N0 * p) * 𝒜          (N0 * p + k * p) (k * p) * ((k * p).factorial * (N0 * p - 1).factorial) := by ring
    calc p * ((N0 + k) * 𝒜          (N0 * p + k * p - 1) (k * p))
        = (N0 * p + k * p) * 𝒜          (N0 * p + k * p - 1) (k * p) := by ring
      _ = N0 * p * 𝒜          (N0 * p + k * p) (k * p) := h
      _ = p * (N0 * 𝒜          ((N0 + k) * p) (k * p)) := by rw [𝒷          ]; ring
  -- Now cancel (N0 + k) using its exact p-adic valuation!
  have hch_dvd : p ^ (r - 1 - v) ∣ 𝒜          (N0 + k - 1) k :=
    choose_add_sub_one_dvd_pow_sub_val hp hN0_dvd hN0_pos (by omega)
  have hchp_dvd : p ^ (r - 1 - v) ∣ 𝒜          (N0 * p + k * p - 1) (k * p) := by
    have h1 := choose_add_sub_one_dvd_pow_sub_val (N := N0 * p) (k := k * p) hp
      (by rw [← hNp]; exact dvd_mul_left (p ^ r) m)
      (𝓀           hN0_pos hp.pos) (𝓀           (by omega) hp.pos)
    have hvp : padicValNat p (k * p) = padicValNat p k + 1 := by
      rw [padicValNat.mul (by omega) hp.ne_zero, padicValNat.self hp.one_lt]
    rw [hvp] at h1
    exact dvd_trans (pow_dvd_pow p (by omega)) h1
  set va := padicValNat p (N0 + k)
  have hva_dvd : p ^ va ∣ N0 + k := pow_padicValNat_dvd
  have hjac := jacobsthal_theorem (a := N0 + k) (b := k) (ea := va) (eb := v) (ec := r - 1) (e0 := 0)
    hp h5 (by omega) hva_dvd hk_dvd (by simpa using hN0_dvd) (by simp)
  have hmul_N0 : ((p : ℤ) ^ (3 + va + v + (r - 1) + (r - 1))) ∣
      ((N0 + k : ℤ) * ((𝒜          (N0 * p + k * p - 1) (k * p) : ℤ) - (𝒜          (N0 + k - 1) k : ℤ))) := by
    have hrew : (N0 + k : ℤ) * ((𝒜          (N0 * p + k * p - 1) (k * p) : ℤ) - (𝒜          (N0 + k - 1) k : ℤ)) =
        (N0 : ℤ) * ((𝒜          ((N0 + k) * p) (k * p) : ℤ) - (𝒜          (N0 + k) k : ℤ)) := by
      have h0 : ((N0 + k : ℤ) * (𝒜          (N0 + k - 1) k : ℤ)) = (N0 : ℤ) * (𝒜          (N0 + k) k : ℤ) := by
        exact_mod_cast hrel0
      have h1 : ((N0 + k : ℤ) * (𝒜          (N0 * p + k * p - 1) (k * p) : ℤ)) =
          (N0 : ℤ) * (𝒜          ((N0 + k) * p) (k * p) : ℤ) := by exact_mod_cast hrel1
      linarith
    rw [hrew, show 3 + va + v + (r - 1) + (r - 1) = (r - 1) + (3 + va + v + (r - 1) + 0) by omega, pow_add]
    exact mul_dvd_mul (by exact_mod_cast hN0_dvd) hjac
  -- Cancel (N0 + k) = p^va * u with u coprime to p!
  rcases hva_dvd with ⟨u, hu⟩
  have hcop : Nat.Coprime u p := by
    rw [𝒴               , hp.coprime_iff_not_dvd]
    intro hpu
    rcases hpu with ⟨w, hw⟩
    have hdv1 : p ^ (va + 1) ∣ N0 + k := ⟨w, by rw [hu, hw, pow_succ]; ring⟩
    have := (padicValNat_dvd_iff_le (by omega)).mp hdv1; omega
  have hdiff_dvd : ((p : ℤ) ^ (3 + v + (r - 1) + (r - 1))) ∣
      ((𝒜          (N0 * p + k * p - 1) (k * p) : ℤ) - (𝒜          (N0 + k - 1) k : ℤ)) := by
    have hcast : (N0 + k : ℤ) = (p : ℤ) ^ va * (u : ℤ) := by exact_mod_cast hu
    rw [hcast, mul_assoc] at hmul_N0
    have hcancel : ((p : ℤ) ^ (3 + v + (r - 1) + (r - 1))) ∣
        (u : ℤ) * ((𝒜          (N0 * p + k * p - 1) (k * p) : ℤ) - (𝒜          (N0 + k - 1) k : ℤ)) := by
      rcases hmul_N0 with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      have hp0 : (p : ℤ) ^ va ≠ 0 := pow_ne_zero va (by exact_mod_cast hp.ne_zero)
      apply mul_left_cancel₀ hp0
      calc (p : ℤ) ^ va * ((u : ℤ) * ((𝒜          (N0 * p + k * p - 1) (k * p) : ℤ) - (𝒜          (N0 + k - 1) k : ℤ)))
          = (p : ℤ) ^ (3 + va + v + (r - 1) + (r - 1)) * w := hw
        _ = (p : ℤ) ^ va * ((p : ℤ) ^ (3 + v + (r - 1) + (r - 1)) * w) := by
            rw [← mul_assoc, ← pow_add]; congr 2; omega
    have hcop_z : IsCoprime ((p : ℤ) ^ (3 + v + (r - 1) + (r - 1))) (u : ℤ) := by
      have : Nat.Coprime (p ^ (3 + v + (r - 1) + (r - 1))) u := (hcop.symm).pow_left _
      exact_mod_cast this.isCoprime
    exact hcop_z.dvd_of_dvd_mul_left hcancel
  have hsum_dvd : (p : ℤ) ^ (r - 1 - v) ∣
      (𝒜          (N0 * p + k * p - 1) (k * p) : ℤ) + (𝒜          (N0 + k - 1) k : ℤ) :=
    dvd_add (by exact_mod_cast hchp_dvd) (by exact_mod_cast hch_dvd)
  have hmul := mul_dvd_mul hdiff_dvd hsum_dvd
  rw [← pow_add] at hmul
  have hexp : 3 * r ≤ 3 + v + (r - 1) + (r - 1) + (r - 1 - v) := by omega
  have hdiff_sq : (𝒜          (N0 * p + k * p - 1) (k * p) : ℤ) ^ 2 - (𝒜          (N0 + k - 1) k : ℤ) ^ 2 =
      ((𝒜          (N0 * p + k * p - 1) (k * p) : ℤ) - (𝒜          (N0 + k - 1) k : ℤ)) *
      ((𝒜          (N0 * p + k * p - 1) (k * p) : ℤ) + (𝒜          (N0 + k - 1) k : ℤ)) := by ring
  rw [hdiff_sq]
  exact dvd_trans (pow_dvd_pow (p : ℤ) hexp) hmul
-- Helper: polynomial lifted by X -> X^p
private lemma coeff_expand_pow {R : Type*} [CommRing R] (P : Polynomial R) (p : ℕ) (hp : 0 < p) (D k : ℕ) :
    ((expand R p P) ^ D).coeff k =
      if p ∣ k then (P ^ D).coeff (k / p) else 0 := by
  rw [← map_pow, coeff_expand hp]
-- First conjecture: row R (m * p ^ r) ≡ row R (m * p ^ (r - 1)) [MOD p ^ (3 * r)]
private lemma conj_part1 {R p m r : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hm : 0 < m) (hr : 0 < r) :
    𝔜         (p ^ (3 * r)) (balaRow R (m * p ^ r)) (balaRow R (m * p ^ (r - 1))) := by
  by_cases hR0 : R = 0
  · subst hR0
    have h0 : ∀ n : ℕ, balaRow 0 n = 1 := fun n => by
      simp [balaRow, sum_range_succ', coeff_one]
    rw [h0, h0]
  have : Fact p.Prime := ⟨hp⟩
  set N := m * p ^ r
  set N0 := m * p ^ (r - 1)
  have hNp : N = N0 * p := by
    simp only [N, N0]; rw [mul_assoc, ← pow_succ, 𝒢                  hr]
  rw [← 𝓺                          ]
  have hcast : ∀ a b : ℕ, ((a : ℤ) : ZMod (p ^ (3 * r))) = ((b : ℤ) : ZMod (p ^ (3 * r))) →
      (a : ZMod (p ^ (3 * r))) = (b : ZMod (p ^ (3 * r))) := fun a b h => by simpa using h
  apply hcast
  rw [row_eq_sum_A R N, row_eq_sum_A R N0]
  -- Split A_poly N into A_div (p | k) and A_ndiv (p ∤ k)
  set A_div : Polynomial ℤ :=
    ∑ k ∈ range (N0 + 1), C ((N.choose (k * p) ^ 2 : ℕ) : ℤ) * X ^ (k * p)
  set A_ndiv : Polynomial ℤ :=
    ∑ k ∈ (range (N + 1)).filter (fun k => ¬ p ∣ k),
      C ((N.choose k ^ 2 : ℕ) : ℤ) * X ^ k
  have hAsplit : A_poly N = A_div + A_ndiv := by
    ext k
    simp only [A_poly, A_div, A_ndiv, coeff_add, finsetSum_coeff,
      coeff_C_mul_X_pow]
    rw [sum_ite_eq]
    by_cases hkN : k ≤ N
    · rw [if_pos (mem_range.mpr (by omega))]
      by_cases hpk : p ∣ k
      · have hnd_zero : ∑ x ∈ (range (N + 1)).filter (fun k => ¬ p ∣ k),
            (if k = x then ((N.choose x ^ 2 : ℕ) : ℤ) else 0) = 0 := by
          refine sum_eq_zero fun x hx => ?_
          rw [mem_filter] at hx
          rw [if_neg (by intro h; subst h; exact hx.2 hpk)]
        rw [hnd_zero, add_zero]
        rcases hpk with ⟨q, rfl⟩
        have hqN0 : q ≤ N0 := by
          have : q * p ≤ N0 * p := by linarith
          exact 𝓾                          this hp.pos
        rw [sum_eq_single q]
        · rw [if_pos (by ring), mul_comm p q]
        · intro x _ hne; rw [if_neg (by intro h; apply hne; exact 𝓊                          hp.pos (by linarith))]
        · intro hnot; exfalso; exact hnot (mem_range.mpr (by omega))
      · have hd_zero : ∑ x ∈ range (N0 + 1),
            (if k = x * p then ((N.choose (x * p) ^ 2 : ℕ) : ℤ) else 0) = 0 := by
          refine sum_eq_zero fun x _ => ?_
          rw [if_neg (by intro h; exact hpk ⟨x, by linarith⟩)]
        rw [hd_zero, zero_add, sum_ite_eq,
          if_pos (mem_filter.mpr ⟨mem_range.mpr (by omega), hpk⟩)]
    · rw [if_neg (mem_range.not.mpr (by omega))]
      have h1 : ∑ x ∈ range (N0 + 1), (if k = x * p then ((N.choose (x * p) ^ 2 : ℕ) : ℤ) else 0) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        rw [mem_range] at hx
        have : x * p ≤ N0 * p := 𝒯                    p (by omega)
        rw [if_neg (by omega)]
      have h2 : ∑ x ∈ (range (N + 1)).filter (fun k => ¬ p ∣ k),
          (if k = x then ((N.choose x ^ 2 : ℕ) : ℤ) else 0) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        rw [mem_filter, mem_range] at hx
        rw [if_neg (by omega)]
      rw [h1, h2, add_zero]
  -- Map to ZMod (p ^ (3 * r)): A_ndiv^2 = 0!
  set M := p ^ (3 * r)
  set φ : Polynomial ℤ →+* Polynomial (ZMod M) := mapRingHom (𝓹               (ZMod M))
  have hAndiv_dvd : ∀ k : ℕ, ((p : ℤ) ^ (2 * r)) ∣ A_ndiv.coeff k := by
    intro k
    simp only [A_ndiv, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [sum_ite_eq]
    split_ifs with hk
    · rw [mem_filter, mem_range] at hk
      have hk0 : 0 < k := by by_contra h0; have : k = 0 := (by omega); subst this; exact hk.2 (dvd_zero p)
      have hval0 : padicValNat p k = 0 := padicValNat.eq_zero_of_not_dvd hk.2
      have hdvd := choose_dvd_pow_sub_val hp (dvd_mul_left (p ^ r) m) hk0 (by omega)
      simp only [hval0, 𝔔           , 𝓭           ] at hdvd
      have hdvd2 : p ^ (2 * r) ∣ N.choose k ^ 2 := by
        rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hdvd 2
      exact_mod_cast hdvd2
    · exact dvd_zero _
  have hAndiv_sq0 : (φ A_ndiv) ^ 2 = 0 := by
    ext k
    rw [sq, coeff_mul, coeff_zero]
    refine sum_eq_zero fun ab _ => ?_
    simp only [φ, coe_mapRingHom, 𝒶                   , eq_intCast]
    rcases hAndiv_dvd ab.1 with ⟨u, hu⟩
    rcases hAndiv_dvd ab.2 with ⟨v, hv⟩
    rw [hu, hv, 𝒰           , 𝒰           , 𝓂           , 𝒪               ]
    have h4 : ((p : ZMod M) ^ (2 * r)) * ((p : ZMod M) ^ (2 * r)) = 0 := by
      rw [← pow_add, show 2 * r + 2 * r = 3 * r + r by omega, pow_add,
        show (p : ZMod M) ^ (3 * r) = 0 by rw [← 𝒸           , 𝓗                ], zero_mul]
    calc ((p : ZMod M) ^ (2 * r) * (u : ZMod M)) * ((p : ZMod M) ^ (2 * r) * (v : ZMod M))
        = ((p : ZMod M) ^ (2 * r) * (p : ZMod M) ^ (2 * r)) * ((u : ZMod M) * (v : ZMod M)) := by ring
      _ = 0 := by rw [h4, zero_mul]
  have hpow_split : (φ (A_poly N)) ^ R = (φ A_div) ^ R + (R : Polynomial (ZMod M)) * (φ A_div) ^ (R - 1) * φ A_ndiv := by
    rw [hAsplit, map_add, show R = (R - 1) + 1 by omega, add_pow_eq_linear_of_sq_zero _ _ hAndiv_sq0]
    simp [𝒢                  (by omega : 1 ≤ R)]
  -- Also φ A_div = expand p (φ (A_poly N0)) by jacobsthal_sq_A!
  have hAdiv_eq : φ A_div = expand (ZMod M) p (φ (A_poly N0)) := by
    ext k
    simp only [φ, coe_mapRingHom, 𝒶                   , eq_intCast,
      coeff_expand hp.pos]
    simp only [A_div, A_poly, finsetSum_coeff, coeff_C_mul_X_pow]
    split_ifs with hpk
    · rcases hpk with ⟨q, rfl⟩
      rw [mul_comm p q, 𝒩                  q hp.pos, sum_ite_eq]
      split_ifs with hq
      · rw [sum_eq_single q]
        · rw [if_pos rfl]
          rw [mem_range] at hq
          have hjac := jacobsthal_sq_A hp h5 hr (by omega : q ≤ N0)
          rw [← sub_eq_zero, ← 𝓑           , 𝒥                                ]
          simpa only [𝒸           , M] using hjac
        · intro x _ hne; rw [if_neg (by intro h; apply hne; exact 𝓊                          hp.pos h.symm)]
        · intro hnot; exact absurd hq hnot
      · rw [𝒾           , 𝓛            ]
        refine sum_eq_zero fun x hx => ?_
        rw [if_neg (by intro h; exact hq (by rw [𝓊                          hp.pos h]; exact hx)), 𝓛            ]
    · rw [𝒾           ]
      refine sum_eq_zero fun x _ => ?_
      rw [if_neg (by intro h; exact hpk ⟨x, by linarith⟩), 𝓛            ]
  -- Evaluate LHS sum via hpow_split
  have hLHS : ((∑ K ∈ range (N + 1), (𝒜          ((R + 1) * N - K) (R * N) : ℤ) * ((A_poly N) ^ R).coeff K : ℤ) : ZMod M) =
      (∑ K ∈ range (N0 + 1),
        (𝒜          ((R + 1) * N - K * p) (R * N) : ZMod M) * (((A_poly N0) ^ R).coeff K : ZMod M)) +
      (R : ZMod M) * ∑ S ∈ range N0,
        (((A_poly N0) ^ (R - 1)).coeff S : ZMod M) *
        ∑ k ∈ (range ((N0 - S) * p)).filter (fun k => ¬ p ∣ k),
          (𝒜          (R * N + (N0 - S) * p - k) (R * N) : ZMod M) * (𝒜          N k : ZMod M) ^ 2 := by
    rw [𝒾           ]
    have hterm : ∀ K ∈ range (N + 1),
        (((𝒜          ((R + 1) * N - K) (R * N) : ℤ) * ((A_poly N) ^ R).coeff K : ℤ) : ZMod M) =
        (𝒜          ((R + 1) * N - K) (R * N) : ZMod M) * ((φ A_div) ^ R).coeff K +
        (R : ZMod M) * (𝒜          ((R + 1) * N - K) (R * N) : ZMod M) *
          (((φ A_div) ^ (R - 1) * φ A_ndiv).coeff K) := by
      intro K _
      have hc : (((A_poly N) ^ R).coeff K : ZMod M) = ((φ (A_poly N)) ^ R).coeff K := by
        rw [← map_pow]; simp only [φ, coe_mapRingHom, 𝒶                   , eq_intCast]
      rw [𝒰           , 𝒪               , hc, hpow_split, coeff_add,
        mul_assoc (R : Polynomial (ZMod M)), coeff_natCast_mul]
      ring
    rw [sum_congr rfl hterm, sum_add_distrib]
    congr 1
    · -- First sum: only K = q * p (q ≤ N0) survives!
      have hterm1 : ∀ K ∈ range (N + 1),
          (𝒜          ((R + 1) * N - K) (R * N) : ZMod M) * ((φ A_div) ^ R).coeff K =
          if p ∣ K then (𝒜          ((R + 1) * N - K) (R * N) : ZMod M) * (((A_poly N0) ^ R).coeff (K / p) : ZMod M)
          else 0 := by
        intro K _
        rw [hAdiv_eq, coeff_expand_pow _ p hp.pos]
        split_ifs with h
        · congr 1; rw [← map_pow]; simp only [φ, coe_mapRingHom, 𝒶                   , eq_intCast]
        · rw [mul_zero]
      rw [sum_congr rfl hterm1, ← sum_filter]
      refine sum_bij (fun K _ => K / p) ?_ ?_ ?_ ?_
      · intro K hK
        rw [mem_filter, mem_range] at hK
        rw [mem_range]
        rcases hK.2 with ⟨q, rfl⟩
        rw [mul_comm p q, 𝒩                  q hp.pos]
        have : q * p ≤ N0 * p := by rw [← hNp, mul_comm]; omega
        have := 𝓾                          this hp.pos
        omega
      · intro a ha b hb hab
        rw [mem_filter] at ha hb
        rcases ha.2 with ⟨qa, rfl⟩; rcases hb.2 with ⟨qb, rfl⟩
        rw [mul_comm p qa, 𝒩                  qa hp.pos, mul_comm p qb, 𝒩                  qb hp.pos] at hab
        rw [hab]
      · intro q hq
        rw [mem_range] at hq
        refine ⟨q * p, mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_left p q⟩,
          𝒩                  q hp.pos⟩
        have : q * p ≤ N0 * p := 𝒯                    p (by omega); omega
      · intro K hK
        rw [mem_filter] at hK
        rcases hK.2 with ⟨q, rfl⟩
        rw [mul_comm p q, 𝒩                  q hp.pos]
    · -- Second sum: expand coeff K of (φ A_div)^(R-1) * φ A_ndiv!
      have hmul_R : ∑ K ∈ range (N + 1),
            (R : ZMod M) * (𝒜          ((R + 1) * N - K) (R * N) : ZMod M) *
              (((φ A_div) ^ (R - 1) * φ A_ndiv).coeff K) =
          (R : ZMod M) * ∑ K ∈ range (N + 1),
            (𝒜          ((R + 1) * N - K) (R * N) : ZMod M) *
              (((φ A_div) ^ (R - 1) * φ A_ndiv).coeff K) := by
        rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
      rw [hmul_R]; congr 1
      have hconv : ∀ K ∈ range (N + 1),
          (((φ A_div) ^ (R - 1) * φ A_ndiv).coeff K) =
          ∑ S ∈ range N0,
            if S * p < K ∧ ¬ p ∣ (K - S * p) then
              (((A_poly N0) ^ (R - 1)).coeff S : ZMod M) * (𝒜          N (K - S * p) : ZMod M) ^ 2
            else 0 := by
        intro K hK
        rw [mem_range] at hK
        rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        have hterm_i : ∀ i ∈ range (K + 1),
            ((φ A_div) ^ (R - 1)).coeff i * (φ A_ndiv).coeff (K - i) =
            if p ∣ i ∧ ¬ p ∣ (K - i) then
              (((A_poly N0) ^ (R - 1)).coeff (i / p) : ZMod M) * (𝒜          N (K - i) : ZMod M) ^ 2
            else 0 := by
          intro i hi
          rw [mem_range] at hi
          rw [hAdiv_eq, coeff_expand_pow _ p hp.pos]
          have hnd_c : (φ A_ndiv).coeff (K - i) =
              if ¬ p ∣ (K - i) then (𝒜          N (K - i) : ZMod M) ^ 2 else 0 := by
            simp only [φ, A_ndiv, coe_mapRingHom, 𝒶                   ,
              finsetSum_coeff, coeff_C_mul_X_pow]
            rw [sum_ite_eq]
            by_cases hpk : p ∣ (K - i)
            · rw [if_neg (by intro h; exact (mem_filter.mp h).2 hpk), if_neg (not_not.mpr hpk)]
              simp
            · rw [if_pos (mem_filter.mpr ⟨mem_range.mpr (by omega), hpk⟩), if_pos hpk]
              simp
          rw [hnd_c]
          by_cases h1 : p ∣ i <;> by_cases h2 : p ∣ (K - i)
          · simp [h1, h2]
          · simp only [h1, h2, ↓reduceIte, not_false_eq_true, and_self]
            congr 1; rw [← map_pow]; simp only [φ, coe_mapRingHom, 𝒶                   , eq_intCast]
          · simp [h1, h2]
          · simp [h1, h2]
        rw [sum_congr rfl hterm_i]
        -- Biject i = S * p with S ∈ range N0!
        have hdrop : ∑ i ∈ range (K + 1),
              (if p ∣ i ∧ ¬ p ∣ (K - i) then
                (((A_poly N0) ^ (R - 1)).coeff (i / p) : ZMod M) * (𝒜          N (K - i) : ZMod M) ^ 2
              else 0) =
            ∑ S ∈ range N0,
              if S * p < K ∧ ¬ p ∣ (K - S * p) then
                (((A_poly N0) ^ (R - 1)).coeff S : ZMod M) * (𝒜          N (K - S * p) : ZMod M) ^ 2
              else 0 := by
          rw [← sum_filter, ← sum_filter]
          refine sum_bij (fun i _ => i / p) ?_ ?_ ?_ ?_
          · intro i hi
            rw [mem_filter, mem_range] at hi
            rcases hi.2.1 with ⟨S, rfl⟩
            rw [mul_comm p S] at hi ⊢
            rw [𝒩                  S hp.pos]
            have hlt : S * p < K := by
              by_contra hge
              have : K - S * p = 0 := by omega
              rw [this] at hi; exact hi.2.2 (dvd_zero p)
            have hSN0 : S < N0 := by
              have : S * p < N0 * p := by omega
              exact 𝓏                          this
            exact mem_filter.mpr ⟨mem_range.mpr hSN0, hlt, hi.2.2⟩
          · intro a ha b hb hab
            rw [mem_filter] at ha hb
            rcases ha.2.1 with ⟨qa, rfl⟩; rcases hb.2.1 with ⟨qb, rfl⟩
            rw [mul_comm p qa, 𝒩                  qa hp.pos, mul_comm p qb, 𝒩                  qb hp.pos] at hab
            rw [hab]
          · intro S hS
            rw [mem_filter, mem_range] at hS
            refine ⟨S * p, mem_filter.mpr ⟨mem_range.mpr (by omega), dvd_mul_left p S, hS.2.2⟩,
              𝒩                  S hp.pos⟩
          · intro i hi
            rw [mem_filter] at hi
            rcases hi.2.1 with ⟨S, rfl⟩
            rw [mul_comm p S, 𝒩                  S hp.pos]
        exact hdrop
      calc ∑ K ∈ range (N + 1),
              (𝒜          ((R + 1) * N - K) (R * N) : ZMod M) * (((φ A_div) ^ (R - 1) * φ A_ndiv).coeff K)
          = ∑ K ∈ range (N + 1), ∑ S ∈ range N0,
              if S * p < K ∧ ¬ p ∣ (K - S * p) then
                (((A_poly N0) ^ (R - 1)).coeff S : ZMod M) *
                ((𝒜          ((R + 1) * N - K) (R * N) : ZMod M) * (𝒜          N (K - S * p) : ZMod M) ^ 2)
              else 0 := by
            refine sum_congr rfl fun K hK => ?_
            rw [hconv K hK, mul_sum]
            refine sum_congr rfl fun S _ => ?_
            split_ifs <;> ring
        _ = ∑ S ∈ range N0, ∑ K ∈ range (N + 1),
              if S * p < K ∧ ¬ p ∣ (K - S * p) then
                (((A_poly N0) ^ (R - 1)).coeff S : ZMod M) *
                ((𝒜          ((R + 1) * N - K) (R * N) : ZMod M) * (𝒜          N (K - S * p) : ZMod M) ^ 2)
              else 0 := sum_comm
        _ = ∑ S ∈ range N0, (((A_poly N0) ^ (R - 1)).coeff S : ZMod M) *
              ∑ k ∈ (range ((N0 - S) * p)).filter (fun k => ¬ p ∣ k),
                (𝒜          (R * N + (N0 - S) * p - k) (R * N) : ZMod M) * (𝒜          N k : ZMod M) ^ 2 := by
            refine sum_congr rfl fun S hS => ?_
            rw [mem_range] at hS
            rw [← sum_filter, mul_sum]
            refine sum_bij (fun K _ => K - S * p) ?_ ?_ ?_ ?_
            · intro K hK
              rw [mem_filter, mem_range] at hK
              have hklt : K - S * p < (N0 - S) * p := by
                have h1 : S * p + (N0 - S) * p = N := by
                  rw [← 𝒷          , 𝒳                   (by omega), hNp]
                by_cases hKN : K = N
                · subst hKN
                  have hsub : N - S * p = (N0 - S) * p := by omega
                  rw [hsub] at hK
                  exfalso; exact hK.2.2 (dvd_mul_left p (N0 - S))
                · omega
              exact mem_filter.mpr ⟨mem_range.mpr hklt, hK.2.2⟩
            · intro a ha b hb hab
              rw [mem_filter] at ha hb; omega
            · intro k hk
              rw [mem_filter, mem_range] at hk
              have hk0 : 0 < k := by by_contra h0; have : k = 0 := (by omega); subst this; exact hk.2 (dvd_zero p)
              have h1 : S * p + (N0 - S) * p = N := by
                rw [← 𝒷          , 𝒳                   (by omega), hNp]
              refine ⟨S * p + k, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by simpa using hk.2⟩,
                by omega⟩
            · intro K hK
              rw [mem_filter] at hK
              have h1 : (R + 1) * N - K = R * N + (N0 - S) * p - (K - S * p) := by
                have h2 : S * p + (N0 - S) * p = N := by
                  rw [← 𝒷          , 𝒳                   (by omega), hNp]
                have h3 : (R + 1) * N = R * N + N := by ring
                omega
              rw [h1]
  rw [hLHS]
  -- Show the second sum = 0 in ZMod M!
  have hA0_dvd : ∀ k : ℕ, 0 < k →
      ((p : ℤ) ^ (2 * (r - 1 - min (r - 1) (padicValNat p k)))) ∣ (A_poly N0).coeff k := by
    intro k hk0
    simp only [A_poly, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [sum_ite_eq]
    split_ifs with hk
    · rw [mem_range] at hk
      have hdvd := choose_dvd_pow_sub_val hp (dvd_mul_left (p ^ (r - 1)) m) hk0 (by omega)
      have hdvd2 : p ^ (2 * (r - 1 - min (r - 1) (padicValNat p k))) ∣ N0.choose k ^ 2 := by
        rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hdvd 2
      exact_mod_cast hdvd2
    · exact dvd_zero _
  have hsecond_zero : ∑ S ∈ range N0,
        (((A_poly N0) ^ (R - 1)).coeff S : ZMod M) *
        ∑ k ∈ (range ((N0 - S) * p)).filter (fun k => ¬ p ∣ k),
          (𝒜          (R * N + (N0 - S) * p - k) (R * N) : ZMod M) * (𝒜          N k : ZMod M) ^ 2 = 0 := by
    refine sum_eq_zero fun S hS => ?_
    rw [mem_range] at hS
    set M' := N0 - S
    set v := min (r - 1) (padicValNat p M')
    have hnd_dvd := fixed_M_non_p_sum_A (R := R) hp h5 hm hr (by omega : 1 ≤ M') (by omega : M' ≤ N0)
    have hcoeff_dvd : ((p : ℤ) ^ (2 * (r - 1 - v))) ∣ ((A_poly N0) ^ (R - 1)).coeff S := by
      by_cases hvr : v = r - 1
      · rw [hvr, 𝓘           , mul_zero, pow_zero]; exact one_dvd _
      · have hS0 : 0 < S := by
          by_contra h0; have : S = 0 := (by omega); subst this
          have hM'N0 : M' = N0 := by omega
          have hdv : p ^ (r - 1) ∣ M' := by rw [hM'N0]; exact dvd_mul_left _ m
          have hle := (padicValNat_dvd_iff_le (by omega)).mp hdv
          omega
        have hvS : padicValNat p S ≤ v := by
          by_contra hgt
          have hdvS : p ^ (v + 1) ∣ S := dvd_trans (pow_dvd_pow p (by omega)) pow_padicValNat_dvd
          have hdvN0 : p ^ (v + 1) ∣ N0 := dvd_trans (pow_dvd_pow p (by omega)) (dvd_mul_left _ m)
          have hdvM' : p ^ (v + 1) ∣ M' := 𝓜           hdvN0 hdvS
          have := (padicValNat_dvd_iff_le (by omega)).mp hdvM'; omega
        have hle : 2 * (r - 1 - v) ≤ 2 * (r - 1 - min (r - 1) (padicValNat p S)) := by omega
        exact dvd_trans (pow_dvd_pow (p : ℤ) hle) (poly_pow_coeff_dvd hp (A_poly N0) hA0_dvd (R - 1) S hS0)
    have hprod := mul_dvd_mul hcoeff_dvd hnd_dvd
    rw [← pow_add] at hprod
    have hexp : 3 * r ≤ 2 * (r - 1 - v) + (2 * r + 1 + v) := by omega
    have h3r := dvd_trans (pow_dvd_pow (p : ℤ) hexp) hprod
    have h0 := (𝒥                                 _ M).mpr (𝒸            (α := ℤ) p (3 * r) ▸ h3r)
    rw [𝒰           , 𝒾           ] at h0
    refine Eq.trans ?_ h0
    congr 1
    refine sum_congr rfl fun k _ => by
      simp only [𝒰           , 𝓂           , 𝒪               , M', N]
  rw [hsecond_zero, mul_zero, add_zero, 𝒾           ]
  -- Finally match the first sum term-by-term with row R N0!
  refine sum_congr rfl fun K hK => ?_
  rw [mem_range] at hK
  rw [𝒰           , 𝒪               ]
  rw [← sub_eq_zero, ← sub_mul]
  by_cases hK0 : K = 0
  · subst hK0
    have hjac := jacobsthal_theorem (a := (R + 1) * N0) (b := R * N0)
      (ea := r - 1) (eb := r - 1) (ec := r - 1) (e0 := 0) hp h5 (by nlinarith)
      (dvd_mul_of_dvd_right (dvd_mul_left _ m) _) (dvd_mul_of_dvd_right (dvd_mul_left _ m) _)
      (by rw [show (R + 1) * N0 - R * N0 = N0 by rw [add_mul, one_mul]; omega]; exact dvd_mul_left _ m) (by simp)
    have h0 : (𝒜          ((R + 1) * N - 0 * p) (R * N) : ZMod M) -
        (𝒜          ((R + 1) * N0 - 0) (R * N0) : ZMod M) = 0 := by
      have hsub := (𝒥                                 _ M).mpr (by
        have hexp : 3 * r = 3 + (r - 1) + (r - 1) + (r - 1) + 0 := by omega
        have hjac' : ((M : ℕ) : ℤ) ∣
            ((𝒜          ((R + 1) * N0 * p) (R * N0 * p) : ℤ) - (𝒜          ((R + 1) * N0) (R * N0) : ℤ)) := by
          simpa only [M, 𝒸           , hexp] using hjac
        exact hjac')
      rw [𝓑           , 𝒪               , 𝒪               ] at hsub
      simpa [hNp, mul_assoc] using hsub
    rw [h0, zero_mul]
  · set v := min (r - 1) (padicValNat p K)
    have hN0_dvd : p ^ (r - 1) ∣ N0 := dvd_mul_left _ m
    have hK_dvd : p ^ v ∣ K := dvd_trans (pow_dvd_pow p (min_le_right _ _)) pow_padicValNat_dvd
    have ha_dvd : p ^ v ∣ (R + 1) * N0 - K :=
      𝓜           (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow p (min_le_left _ _)) hN0_dvd) _) hK_dvd
    have hR1N0 : (R + 1) * N0 = R * N0 + N0 := by ring
    have hc_dvd : p ^ v ∣ ((R + 1) * N0 - K) - R * N0 := by
      rw [show (R + 1) * N0 - K - R * N0 = N0 - K by omega]
      exact 𝓜           (dvd_trans (pow_dvd_pow p (min_le_left _ _)) hN0_dvd) hK_dvd
    have hjac := jacobsthal_theorem (a := (R + 1) * N0 - K) (b := R * N0)
      (ea := v) (eb := r - 1) (ec := v) (e0 := 0) hp h5 (by omega) ha_dvd
      (dvd_mul_of_dvd_right hN0_dvd R) hc_dvd (by simp)
    have hcoeff_dvd := poly_pow_coeff_dvd hp (A_poly N0) hA0_dvd R K (by omega)
    have hprod := mul_dvd_mul hjac hcoeff_dvd
    rw [← pow_add] at hprod
    have hexp : 3 * r ≤ 3 + v + (r - 1) + v + 0 + 2 * (r - 1 - v) := by omega
    have h3r := dvd_trans (pow_dvd_pow (p : ℤ) hexp) hprod
    have h0 := (𝒥                                 _ M).mpr (𝒸            (α := ℤ) p (3 * r) ▸ h3r)
    have ha_mul : ((R + 1) * N0 - K) * p = (R + 1) * N - K * p := by
      rw [𝓧          , hNp]; ring
    have hb_mul : R * N0 * p = R * N := by rw [hNp]; ring
    rw [ha_mul, hb_mul, 𝒰           , 𝓑           , 𝒪               , 𝒪               ] at h0
    exact h0
-- Second conjecture: row R (m * p ^ r - 1) ≡ row R (m * p ^ (r - 1) - 1) [MOD p ^ (3 * r)]
private lemma conj_part2 {R p m r : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hm : 0 < m) (hr : 0 < r) :
    𝔜         (p ^ (3 * r)) (balaRow R (m * p ^ r - 1)) (balaRow R (m * p ^ (r - 1) - 1)) := by
  by_cases hR0 : R = 0
  · subst hR0
    have h0 : ∀ n : ℕ, balaRow 0 n = 1 := fun n => by
      simp [balaRow, sum_range_succ', coeff_one]
    rw [h0, h0]
  have hR1 : 1 ≤ R := by omega
  have : Fact p.Prime := ⟨hp⟩
  set N := m * p ^ r
  set N0 := m * p ^ (r - 1)
  have hN_pos : 1 ≤ N := 𝓀           hm (pow_pos hp.pos r)
  have hN0_pos : 1 ≤ N0 := 𝓀           hm (pow_pos hp.pos (r - 1))
  have hNp : N = N0 * p := by
    simp only [N, N0]; rw [mul_assoc, ← pow_succ, 𝒢                  hr]
  rw [← 𝓺                          ]
  have hcast : ∀ a b : ℕ, ((a : ℤ) : ZMod (p ^ (3 * r))) = ((b : ℤ) : ZMod (p ^ (3 * r))) →
      (a : ZMod (p ^ (3 * r))) = (b : ZMod (p ^ (3 * r))) := fun a b h => by simpa using h
  apply hcast
  rw [row_sub_one_eq_sum_B hR1 hN_pos, row_sub_one_eq_sum_B hR1 hN0_pos]
  set B_div : Polynomial ℤ :=
    ∑ k ∈ range N0, C ((𝒜          (N + k * p - 1) (k * p) ^ 2 : ℕ) : ℤ) * X ^ (k * p)
  set B_ndiv : Polynomial ℤ :=
    ∑ k ∈ (range N).filter (fun k => ¬ p ∣ k),
      C ((𝒜          (N + k - 1) k ^ 2 : ℕ) : ℤ) * X ^ k
  have hBsplit : B_poly N = B_div + B_ndiv := by
    ext k
    simp only [B_poly, B_div, B_ndiv, coeff_add, finsetSum_coeff,
      coeff_C_mul_X_pow]
    rw [sum_ite_eq]
    by_cases hkN : k < N
    · rw [if_pos (mem_range.mpr hkN)]
      by_cases hpk : p ∣ k
      · have hnd_zero : ∑ x ∈ (range N).filter (fun k => ¬ p ∣ k),
            (if k = x then ((𝒜          (N + x - 1) x ^ 2 : ℕ) : ℤ) else 0) = 0 := by
          refine sum_eq_zero fun x hx => ?_
          rw [mem_filter] at hx
          rw [if_neg (by intro h; subst h; exact hx.2 hpk)]
        rw [hnd_zero, add_zero]
        rcases hpk with ⟨q, rfl⟩
        have hqN0 : q < N0 := 𝓏                          (by linarith : q * p < N0 * p)
        rw [sum_eq_single q]
        · rw [if_pos (by ring), mul_comm p q]
        · intro x _ hne; rw [if_neg (by intro h; apply hne; exact 𝓊                          hp.pos (by linarith))]
        · intro hnot; exfalso; exact hnot (mem_range.mpr hqN0)
      · have hd_zero : ∑ x ∈ range N0,
            (if k = x * p then ((𝒜          (N + x * p - 1) (x * p) ^ 2 : ℕ) : ℤ) else 0) = 0 := by
          refine sum_eq_zero fun x _ => ?_
          rw [if_neg (by intro h; exact hpk ⟨x, by linarith⟩)]
        rw [hd_zero, zero_add, sum_ite_eq,
          if_pos (mem_filter.mpr ⟨mem_range.mpr hkN, hpk⟩)]
    · rw [if_neg (mem_range.not.mpr hkN)]
      have h1 : ∑ x ∈ range N0, (if k = x * p then ((𝒜          (N + x * p - 1) (x * p) ^ 2 : ℕ) : ℤ) else 0) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        rw [mem_range] at hx
        have : x * p < N0 * p := 𝓼                           hx hp.pos
        rw [if_neg (by omega)]
      have h2 : ∑ x ∈ (range N).filter (fun k => ¬ p ∣ k),
          (if k = x then ((𝒜          (N + x - 1) x ^ 2 : ℕ) : ℤ) else 0) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        rw [mem_filter, mem_range] at hx
        rw [if_neg (by omega)]
      rw [h1, h2, add_zero]
  set M := p ^ (3 * r)
  set φ : Polynomial ℤ →+* Polynomial (ZMod M) := mapRingHom (𝓹               (ZMod M))
  have hBndiv_dvd : ∀ k : ℕ, ((p : ℤ) ^ (2 * r)) ∣ B_ndiv.coeff k := by
    intro k
    simp only [B_ndiv, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [sum_ite_eq]
    split_ifs with hk
    · rw [mem_filter, mem_range] at hk
      have hk0 : 0 < k := by by_contra h0; have : k = 0 := (by omega); subst this; exact hk.2 (dvd_zero p)
      have hval0 : padicValNat p k = 0 := padicValNat.eq_zero_of_not_dvd hk.2
      have hdvd := choose_add_sub_one_dvd_pow_sub_val hp (dvd_mul_left (p ^ r) m) hN_pos hk0
      simp only [hval0, 𝔔           , 𝓭           ] at hdvd
      have hdvd2 : p ^ (2 * r) ∣ 𝒜          (N + k - 1) k ^ 2 := by
        rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hdvd 2
      exact_mod_cast hdvd2
    · exact dvd_zero _
  have hBndiv_sq0 : (φ B_ndiv) ^ 2 = 0 := by
    ext k
    rw [sq, coeff_mul, coeff_zero]
    refine sum_eq_zero fun ab _ => ?_
    simp only [φ, coe_mapRingHom, 𝒶                   , eq_intCast]
    rcases hBndiv_dvd ab.1 with ⟨u, hu⟩
    rcases hBndiv_dvd ab.2 with ⟨v, hv⟩
    rw [hu, hv, 𝒰           , 𝒰           , 𝓂           , 𝒪               ]
    have h4 : ((p : ZMod M) ^ (2 * r)) * ((p : ZMod M) ^ (2 * r)) = 0 := by
      rw [← pow_add, show 2 * r + 2 * r = 3 * r + r by omega, pow_add,
        show (p : ZMod M) ^ (3 * r) = 0 by rw [← 𝒸           , 𝓗                ], zero_mul]
    calc ((p : ZMod M) ^ (2 * r) * (u : ZMod M)) * ((p : ZMod M) ^ (2 * r) * (v : ZMod M))
        = ((p : ZMod M) ^ (2 * r) * (p : ZMod M) ^ (2 * r)) * ((u : ZMod M) * (v : ZMod M)) := by ring
      _ = 0 := by rw [h4, zero_mul]
  have hpow_split : (φ (B_poly N)) ^ R = (φ B_div) ^ R + (R : Polynomial (ZMod M)) * (φ B_div) ^ (R - 1) * φ B_ndiv := by
    rw [hBsplit, map_add, show R = (R - 1) + 1 by omega, add_pow_eq_linear_of_sq_zero _ _ hBndiv_sq0]
    simp [𝒢                  hR1]
  have hBdiv_eq : φ B_div = expand (ZMod M) p (φ (B_poly N0)) := by
    ext k
    simp only [φ, coe_mapRingHom, 𝒶                   , eq_intCast,
      coeff_expand hp.pos]
    simp only [B_div, B_poly, finsetSum_coeff, coeff_C_mul_X_pow]
    split_ifs with hpk
    · rcases hpk with ⟨q, rfl⟩
      rw [mul_comm p q, 𝒩                  q hp.pos, sum_ite_eq]
      split_ifs with hq
      · rw [sum_eq_single q]
        · rw [if_pos rfl]
          have hjac := jacobsthal_sq_B (k := q) hp h5 hm hr
          rw [← sub_eq_zero, ← 𝓑           , 𝒥                                ]
          simpa only [𝒸           , M] using hjac
        · intro x _ hne; rw [if_neg (by intro h; apply hne; exact 𝓊                          hp.pos h.symm)]
        · intro hnot; exact absurd hq hnot
      · rw [𝒾           , 𝓛            ]
        refine sum_eq_zero fun x hx => ?_
        rw [if_neg (by intro h; exact hq (by rw [𝓊                          hp.pos h]; exact hx)), 𝓛            ]
    · rw [𝒾           ]
      refine sum_eq_zero fun x _ => ?_
      rw [if_neg (by intro h; exact hpk ⟨x, by linarith⟩), 𝓛            ]
  have hLHS : ((∑ K ∈ range N,
        (-1 : ℤ) ^ (N - 1 - K) * (𝒜          (R * N - 1) (N - 1 - K) : ℤ) * ((B_poly N) ^ R).coeff K : ℤ) : ZMod M) =
      (∑ K ∈ range N0,
        (-1 : ZMod M) ^ (N - 1 - K * p) * (𝒜          (R * N - 1) (N - 1 - K * p) : ZMod M) *
          (((B_poly N0) ^ R).coeff K : ZMod M)) +
      (R : ZMod M) * ∑ S ∈ range N0,
        (((B_poly N0) ^ (R - 1)).coeff S : ZMod M) *
        ∑ k ∈ (range ((N0 - S) * p)).filter (fun k => ¬ p ∣ k),
          (-1 : ZMod M) ^ ((N0 - S) * p - 1 - k) *
          (𝒜          (R * N - 1) ((N0 - S) * p - 1 - k) : ZMod M) *
          (𝒜          (N + k - 1) k : ZMod M) ^ 2 := by
    rw [𝒾           ]
    have hterm : ∀ K ∈ range N,
        (((-1 : ℤ) ^ (N - 1 - K) * (𝒜          (R * N - 1) (N - 1 - K) : ℤ) * ((B_poly N) ^ R).coeff K : ℤ) : ZMod M) =
        (-1 : ZMod M) ^ (N - 1 - K) * (𝒜          (R * N - 1) (N - 1 - K) : ZMod M) * ((φ B_div) ^ R).coeff K +
        (R : ZMod M) * ((-1 : ZMod M) ^ (N - 1 - K) * (𝒜          (R * N - 1) (N - 1 - K) : ZMod M)) *
          (((φ B_div) ^ (R - 1) * φ B_ndiv).coeff K) := by
      intro K _
      have hc : (((B_poly N) ^ R).coeff K : ZMod M) = ((φ (B_poly N)) ^ R).coeff K := by
        rw [← map_pow]; simp only [φ, coe_mapRingHom, 𝒶                   , eq_intCast]
      rw [𝒰           , 𝒰           , 𝓂           , 𝓲           , 𝓱           , 𝒪               ,
        hc, hpow_split, coeff_add, mul_assoc (R : Polynomial (ZMod M)), coeff_natCast_mul]
      ring
    rw [sum_congr rfl hterm, sum_add_distrib]
    congr 1
    · have hterm1 : ∀ K ∈ range N,
          (-1 : ZMod M) ^ (N - 1 - K) * (𝒜          (R * N - 1) (N - 1 - K) : ZMod M) * ((φ B_div) ^ R).coeff K =
          if p ∣ K then
            (-1 : ZMod M) ^ (N - 1 - K) * (𝒜          (R * N - 1) (N - 1 - K) : ZMod M) *
              (((B_poly N0) ^ R).coeff (K / p) : ZMod M)
          else 0 := by
        intro K _
        rw [hBdiv_eq, coeff_expand_pow _ p hp.pos]
        split_ifs with h
        · congr 1; rw [← map_pow]; simp only [φ, coe_mapRingHom, 𝒶                   , eq_intCast]
        · rw [mul_zero]
      rw [sum_congr rfl hterm1, ← sum_filter]
      refine sum_bij (fun K _ => K / p) ?_ ?_ ?_ ?_
      · intro K hK
        rw [mem_filter, mem_range] at hK
        rw [mem_range]
        rcases hK.2 with ⟨q, rfl⟩
        rw [mul_comm p q, 𝒩                  q hp.pos]
        exact 𝓏                          (by linarith : q * p < N0 * p)
      · intro a ha b hb hab
        rw [mem_filter] at ha hb
        rcases ha.2 with ⟨qa, rfl⟩; rcases hb.2 with ⟨qb, rfl⟩
        rw [mul_comm p qa, 𝒩                  qa hp.pos, mul_comm p qb, 𝒩                  qb hp.pos] at hab
        rw [hab]
      · intro q hq
        rw [mem_range] at hq
        refine ⟨q * p, mem_filter.mpr ⟨mem_range.mpr (by
          rw [hNp]; exact 𝓼                           hq hp.pos), dvd_mul_left p q⟩,
          𝒩                  q hp.pos⟩
      · intro K hK
        rw [mem_filter] at hK
        rcases hK.2 with ⟨q, rfl⟩
        rw [mul_comm p q, 𝒩                  q hp.pos]
    · have hmul_R : ∑ K ∈ range N,
            (R : ZMod M) * ((-1 : ZMod M) ^ (N - 1 - K) * (𝒜          (R * N - 1) (N - 1 - K) : ZMod M)) *
              (((φ B_div) ^ (R - 1) * φ B_ndiv).coeff K) =
          (R : ZMod M) * ∑ K ∈ range N,
            ((-1 : ZMod M) ^ (N - 1 - K) * (𝒜          (R * N - 1) (N - 1 - K) : ZMod M)) *
              (((φ B_div) ^ (R - 1) * φ B_ndiv).coeff K) := by
        rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
      rw [hmul_R]; congr 1
      have hconv : ∀ K ∈ range N,
          (((φ B_div) ^ (R - 1) * φ B_ndiv).coeff K) =
          ∑ S ∈ range N0,
            if S * p < K ∧ ¬ p ∣ (K - S * p) then
              (((B_poly N0) ^ (R - 1)).coeff S : ZMod M) * (𝒜          (N + (K - S * p) - 1) (K - S * p) : ZMod M) ^ 2
            else 0 := by
        intro K hK
        rw [mem_range] at hK
        rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        have hterm_i : ∀ i ∈ range (K + 1),
            ((φ B_div) ^ (R - 1)).coeff i * (φ B_ndiv).coeff (K - i) =
            if p ∣ i ∧ ¬ p ∣ (K - i) then
              (((B_poly N0) ^ (R - 1)).coeff (i / p) : ZMod M) * (𝒜          (N + (K - i) - 1) (K - i) : ZMod M) ^ 2
            else 0 := by
          intro i hi
          rw [mem_range] at hi
          rw [hBdiv_eq, coeff_expand_pow _ p hp.pos]
          have hnd_c : (φ B_ndiv).coeff (K - i) =
              if ¬ p ∣ (K - i) then (𝒜          (N + (K - i) - 1) (K - i) : ZMod M) ^ 2 else 0 := by
            simp only [φ, B_ndiv, coe_mapRingHom, 𝒶                   ,
              finsetSum_coeff, coeff_C_mul_X_pow]
            rw [sum_ite_eq]
            by_cases hpk : p ∣ (K - i)
            · rw [if_neg (by intro h; exact (mem_filter.mp h).2 hpk), if_neg (not_not.mpr hpk)]
              simp
            · rw [if_pos (mem_filter.mpr ⟨mem_range.mpr (by omega), hpk⟩), if_pos hpk]
              simp
          rw [hnd_c]
          by_cases h1 : p ∣ i <;> by_cases h2 : p ∣ (K - i)
          · simp [h1, h2]
          · simp only [h1, h2, ↓reduceIte, not_false_eq_true, and_self]
            congr 1; rw [← map_pow]; simp only [φ, coe_mapRingHom, 𝒶                   , eq_intCast]
          · simp [h1, h2]
          · simp [h1, h2]
        rw [sum_congr rfl hterm_i, ← sum_filter, ← sum_filter]
        refine sum_bij (fun i _ => i / p) ?_ ?_ ?_ ?_
        · intro i hi
          rw [mem_filter, mem_range] at hi
          rcases hi.2.1 with ⟨S, rfl⟩
          rw [mul_comm p S] at hi ⊢
          rw [𝒩                  S hp.pos]
          have hlt : S * p < K := by
            by_contra hge
            have : K - S * p = 0 := by omega
            rw [this] at hi; exact hi.2.2 (dvd_zero p)
          have hSN0 : S < N0 := 𝓏                          (by omega : S * p < N0 * p)
          exact mem_filter.mpr ⟨mem_range.mpr hSN0, hlt, hi.2.2⟩
        · intro a ha b hb hab
          rw [mem_filter] at ha hb
          rcases ha.2.1 with ⟨qa, rfl⟩; rcases hb.2.1 with ⟨qb, rfl⟩
          rw [mul_comm p qa, 𝒩                  qa hp.pos, mul_comm p qb, 𝒩                  qb hp.pos] at hab
          rw [hab]
        · intro S hS
          rw [mem_filter, mem_range] at hS
          refine ⟨S * p, mem_filter.mpr ⟨mem_range.mpr (by omega), dvd_mul_left p S, hS.2.2⟩,
            𝒩                  S hp.pos⟩
        · intro i hi
          rw [mem_filter] at hi
          rcases hi.2.1 with ⟨S, rfl⟩
          rw [mul_comm p S, 𝒩                  S hp.pos]
      calc ∑ K ∈ range N,
              ((-1 : ZMod M) ^ (N - 1 - K) * (𝒜          (R * N - 1) (N - 1 - K) : ZMod M)) *
              (((φ B_div) ^ (R - 1) * φ B_ndiv).coeff K)
          = ∑ K ∈ range N, ∑ S ∈ range N0,
              if S * p < K ∧ ¬ p ∣ (K - S * p) then
                (((B_poly N0) ^ (R - 1)).coeff S : ZMod M) *
                ((-1 : ZMod M) ^ (N - 1 - K) * (𝒜          (R * N - 1) (N - 1 - K) : ZMod M) *
                  (𝒜          (N + (K - S * p) - 1) (K - S * p) : ZMod M) ^ 2)
              else 0 := by
            refine sum_congr rfl fun K hK => ?_
            rw [hconv K hK, mul_sum]
            refine sum_congr rfl fun S _ => ?_
            split_ifs <;> ring
        _ = ∑ S ∈ range N0, ∑ K ∈ range N,
              if S * p < K ∧ ¬ p ∣ (K - S * p) then
                (((B_poly N0) ^ (R - 1)).coeff S : ZMod M) *
                ((-1 : ZMod M) ^ (N - 1 - K) * (𝒜          (R * N - 1) (N - 1 - K) : ZMod M) *
                  (𝒜          (N + (K - S * p) - 1) (K - S * p) : ZMod M) ^ 2)
              else 0 := sum_comm
        _ = ∑ S ∈ range N0, (((B_poly N0) ^ (R - 1)).coeff S : ZMod M) *
              ∑ k ∈ (range ((N0 - S) * p)).filter (fun k => ¬ p ∣ k),
                (-1 : ZMod M) ^ ((N0 - S) * p - 1 - k) *
                (𝒜          (R * N - 1) ((N0 - S) * p - 1 - k) : ZMod M) *
                (𝒜          (N + k - 1) k : ZMod M) ^ 2 := by
            refine sum_congr rfl fun S hS => ?_
            rw [mem_range] at hS
            rw [← sum_filter, mul_sum]
            refine sum_bij (fun K _ => K - S * p) ?_ ?_ ?_ ?_
            · intro K hK
              rw [mem_filter, mem_range] at hK
              have h1 : S * p + (N0 - S) * p = N := by
                rw [← 𝒷          , 𝒳                   (by omega), hNp]
              exact mem_filter.mpr ⟨mem_range.mpr (by omega), hK.2.2⟩
            · intro a ha b hb hab
              rw [mem_filter] at ha hb; omega
            · intro k hk
              rw [mem_filter, mem_range] at hk
              have hk0 : 0 < k := by by_contra h0; have : k = 0 := (by omega); subst this; exact hk.2 (dvd_zero p)
              have h1 : S * p + (N0 - S) * p = N := by
                rw [← 𝒷          , 𝒳                   (by omega), hNp]
              refine ⟨S * p + k, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by simpa using hk.2⟩,
                by omega⟩
            · intro K hK
              rw [mem_filter] at hK
              have h1 : N - 1 - K = (N0 - S) * p - 1 - (K - S * p) := by
                have h2 : S * p + (N0 - S) * p = N := by
                  rw [← 𝒷          , 𝒳                   (by omega), hNp]
                omega
              rw [h1]
  rw [hLHS]
  have hB0_dvd : ∀ k : ℕ, 0 < k →
      ((p : ℤ) ^ (2 * (r - 1 - min (r - 1) (padicValNat p k)))) ∣ (B_poly N0).coeff k := by
    intro k hk0
    simp only [B_poly, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [sum_ite_eq]
    split_ifs with hk
    · have hdvd := choose_add_sub_one_dvd_pow_sub_val hp (dvd_mul_left (p ^ (r - 1)) m) hN0_pos hk0
      have hdvd2 : p ^ (2 * (r - 1 - min (r - 1) (padicValNat p k))) ∣ 𝒜          (N0 + k - 1) k ^ 2 := by
        rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hdvd 2
      exact_mod_cast hdvd2
    · exact dvd_zero _
  have hsecond_zero : ∑ S ∈ range N0,
        (((B_poly N0) ^ (R - 1)).coeff S : ZMod M) *
        ∑ k ∈ (range ((N0 - S) * p)).filter (fun k => ¬ p ∣ k),
          (-1 : ZMod M) ^ ((N0 - S) * p - 1 - k) *
          (𝒜          (R * N - 1) ((N0 - S) * p - 1 - k) : ZMod M) *
          (𝒜          (N + k - 1) k : ZMod M) ^ 2 = 0 := by
    refine sum_eq_zero fun S hS => ?_
    rw [mem_range] at hS
    set M' := N0 - S
    set v := min (r - 1) (padicValNat p M')
    have hnd_dvd := fixed_M_non_p_sum_B hp h5 hm hr hR1 (by omega : 1 ≤ M') (by omega : M' ≤ N0)
    have hcoeff_dvd : ((p : ℤ) ^ (2 * (r - 1 - v))) ∣ ((B_poly N0) ^ (R - 1)).coeff S := by
      by_cases hvr : v = r - 1
      · rw [hvr, 𝓘           , mul_zero, pow_zero]; exact one_dvd _
      · have hS0 : 0 < S := by
          by_contra h0; have : S = 0 := (by omega); subst this
          have hM'N0 : M' = N0 := by omega
          have hdv : p ^ (r - 1) ∣ M' := by rw [hM'N0]; exact dvd_mul_left _ m
          have hle := (padicValNat_dvd_iff_le (by omega)).mp hdv
          omega
        have hvS : padicValNat p S ≤ v := by
          by_contra hgt
          have hdvS : p ^ (v + 1) ∣ S := dvd_trans (pow_dvd_pow p (by omega)) pow_padicValNat_dvd
          have hdvN0 : p ^ (v + 1) ∣ N0 := dvd_trans (pow_dvd_pow p (by omega)) (dvd_mul_left _ m)
          have hdvM' : p ^ (v + 1) ∣ M' := 𝓜           hdvN0 hdvS
          have := (padicValNat_dvd_iff_le (by omega)).mp hdvM'; omega
        have hle : 2 * (r - 1 - v) ≤ 2 * (r - 1 - min (r - 1) (padicValNat p S)) := by omega
        exact dvd_trans (pow_dvd_pow (p : ℤ) hle) (poly_pow_coeff_dvd hp (B_poly N0) hB0_dvd (R - 1) S hS0)
    have hprod := mul_dvd_mul hcoeff_dvd hnd_dvd
    rw [← pow_add] at hprod
    have hexp : 3 * r ≤ 2 * (r - 1 - v) + (2 * r + 1 + v) := by omega
    have h3r := dvd_trans (pow_dvd_pow (p : ℤ) hexp) hprod
    have h0 := (𝒥                                 _ M).mpr (𝒸            (α := ℤ) p (3 * r) ▸ h3r)
    rw [𝒰           , 𝒾           ] at h0
    refine Eq.trans ?_ h0
    congr 1
    refine sum_congr rfl fun k _ => by
      simp only [𝒰           , 𝓂           , 𝓲           , 𝓱           , 𝒪               , M', N]
  rw [hsecond_zero, mul_zero, add_zero, 𝒾           ]
  -- Match first sum term-by-term with row R (N0 - 1)!
  refine sum_congr rfl fun K hK => ?_
  rw [mem_range] at hK
  rw [𝒰           , 𝒰           , 𝓂           , 𝓲           , 𝓱           , 𝒪               ]
  have hsgn_eq : (-1 : ZMod M) ^ (N - 1 - K * p) = (-1 : ZMod M) ^ (N0 - 1 - K) := by
    have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
    rcases hodd_p with ⟨t, ht⟩
    have h1 : N - 1 - K * p = (N0 - 1 - K) + 2 * ((N0 - K) * t) := by
      have h2 : N - K * p = (N0 - K) * p := by rw [𝓧          , hNp]
      have h3 : (N0 - K) * p = (N0 - K) + 2 * ((N0 - K) * t) := by rw [ht]; ring
      omega
    rw [h1, pow_add, pow_mul, show (-1 : ZMod M) ^ 2 = 1 by ring, one_pow, mul_one]
  rw [hsgn_eq, ← sub_eq_zero, ← sub_mul, ← mul_sub]
  -- Prove p^(3*r) ∣ (C(R*N - 1, N - 1 - K*p) - C(R*N0 - 1, N0 - 1 - K)) * ((B_poly N0)^R).coeff K!
  -- Using exact relation: R * N0 * C(R*N0 - 1, (N0 - K) - 1) = (N0 - K) * C(R*N0, N0 - K)!
  set D := N0 - K
  have hD_pos : 0 < D := by omega
  have hrel0 : R * N0 * 𝒜          (R * N0 - 1) (D - 1) = D * 𝒜          (R * N0) D := by
    have h := 𝓐                         (R * N0 - 1) (D - 1)
    rw [𝒢                  (𝓀           hR1 hN0_pos), 𝒢                  hD_pos] at h
    linarith
  have hrel1 : R * N0 * 𝒜          (R * N - 1) (D * p - 1) = D * 𝒜          (R * N0 * p) (D * p) := by
    apply 𝓋                   hp.pos
    have h := 𝓐                         (R * N - 1) (D * p - 1)
    have hDp : 1 ≤ D * p := 𝓀           hD_pos hp.pos
    have hRN : 1 ≤ R * N := 𝓀           hR1 hN_pos
    rw [𝒢                  hRN, 𝒢                  hDp] at h
    calc p * (R * N0 * 𝒜          (R * N - 1) (D * p - 1))
        = R * N * 𝒜          (R * N - 1) (D * p - 1) := by rw [hNp]; ring
      _ = D * p * 𝒜          (R * N) (D * p) := by rw [mul_comm (D * p)]; exact h
      _ = p * (D * 𝒜          (R * N0 * p) (D * p)) := by rw [hNp]; ring
  have hN0_dvd : p ^ (r - 1) ∣ N0 := dvd_mul_left _ m
  have hRN0_pos : 0 < R * N0 := 𝓀           hR1 hN0_pos
  set vR := padicValNat p (R * N0)
  have hvR_dvd : p ^ vR ∣ R * N0 := pow_padicValNat_dvd
  have hvR_ge : r - 1 ≤ vR := (padicValNat_dvd_iff_le hRN0_pos.ne').mp (dvd_mul_of_dvd_right hN0_dvd R)
  have hidx1 : N - 1 - K * p = D * p - 1 := by
    have : N - K * p = D * p := by rw [hNp, ← 𝓧          ]
    omega
  have hidx0 : N0 - 1 - K = D - 1 := by omega
  rw [hidx1, hidx0]
  have houter_dvd : ∀ eK : ℕ, p ^ eK ∣ K → eK ≤ r - 1 →
      ((p : ℤ) ^ (3 + (r - 1) + 2 * eK)) ∣
        ((𝒜          (R * N - 1) (D * p - 1) : ℤ) - (𝒜          (R * N0 - 1) (D - 1) : ℤ)) := by
    intro eK heK heK_le
    have hD_dvd : p ^ eK ∣ D := 𝓜           (dvd_trans (pow_dvd_pow p heK_le) hN0_dvd) heK
    have hc_dvd : p ^ eK ∣ R * N0 - D :=
      𝓜           (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow p heK_le) hN0_dvd) R) hD_dvd
    set eb := min vR (padicValNat p D)
    have heb_dvd : p ^ eb ∣ D := dvd_trans (pow_dvd_pow p (min_le_right _ _)) pow_padicValNat_dvd
    have he0_dvd : p ^ (vR - eb) ∣ 𝒜          (R * N0) D :=
      choose_dvd_pow_sub_val hp hvR_dvd hD_pos (by have := 𝓚                      N0 hR1; omega)
    have hjac := jacobsthal_theorem (a := R * N0) (b := D) (ea := vR) (eb := eb) (ec := eK) (e0 := vR - eb)
      hp h5 (by have := 𝓚                      N0 hR1; omega) hvR_dvd heb_dvd hc_dvd he0_dvd
    have hmul_D : ((p : ℤ) ^ (3 + vR + eb + eK + (vR - eb))) * ((p : ℤ) ^ eK) ∣
        ((R * N0 : ℤ) * ((𝒜          (R * N - 1) (D * p - 1) : ℤ) - (𝒜          (R * N0 - 1) (D - 1) : ℤ))) := by
      have hrew : (R * N0 : ℤ) * ((𝒜          (R * N - 1) (D * p - 1) : ℤ) - (𝒜          (R * N0 - 1) (D - 1) : ℤ)) =
          (D : ℤ) * ((𝒜          (R * N0 * p) (D * p) : ℤ) - (𝒜          (R * N0) D : ℤ)) := by
        have h0 : (R * N0 : ℤ) * (𝒜          (R * N0 - 1) (D - 1) : ℤ) = (D : ℤ) * (𝒜          (R * N0) D : ℤ) := by
          exact_mod_cast hrel0
        have h1 : (R * N0 : ℤ) * (𝒜          (R * N - 1) (D * p - 1) : ℤ) = (D : ℤ) * (𝒜          (R * N0 * p) (D * p) : ℤ) := by
          exact_mod_cast hrel1
        linarith
      rw [hrew, mul_comm]
      exact mul_dvd_mul (by exact_mod_cast hD_dvd) hjac
    rcases hvR_dvd with ⟨u, hu⟩
    have hcop : Nat.Coprime u p := by
      rw [𝒴               , hp.coprime_iff_not_dvd]
      intro hpu
      rcases hpu with ⟨w, hw⟩
      have hdv1 : p ^ (vR + 1) ∣ R * N0 := ⟨w, by rw [hu, hw, pow_succ]; ring⟩
      have := (padicValNat_dvd_iff_le hRN0_pos.ne').mp hdv1; omega
    rw [← pow_add] at hmul_D
    have hcast_RN0 : (R * N0 : ℤ) = (p : ℤ) ^ vR * (u : ℤ) := by exact_mod_cast hu
    rw [hcast_RN0, mul_assoc] at hmul_D
    have hcancel : ((p : ℤ) ^ (3 + vR + 2 * eK)) ∣
        (u : ℤ) * ((𝒜          (R * N - 1) (D * p - 1) : ℤ) - (𝒜          (R * N0 - 1) (D - 1) : ℤ)) := by
      rcases hmul_D with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      have hp0 : (p : ℤ) ^ vR ≠ 0 := pow_ne_zero vR (by exact_mod_cast hp.ne_zero)
      apply mul_left_cancel₀ hp0
      calc (p : ℤ) ^ vR * ((u : ℤ) * ((𝒜          (R * N - 1) (D * p - 1) : ℤ) - (𝒜          (R * N0 - 1) (D - 1) : ℤ)))
          = (p : ℤ) ^ (3 + vR + eb + eK + (vR - eb) + eK) * w := hw
        _ = (p : ℤ) ^ vR * ((p : ℤ) ^ (3 + vR + 2 * eK) * w) := by
            rw [← mul_assoc, ← pow_add]; congr 2; omega
    have hcop_z : IsCoprime ((p : ℤ) ^ (3 + vR + 2 * eK)) (u : ℤ) := by
      have : Nat.Coprime (p ^ (3 + vR + 2 * eK)) u := (hcop.symm).pow_left _
      exact_mod_cast this.isCoprime
    exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) (hcop_z.dvd_of_dvd_mul_left hcancel)
  by_cases hK0 : K = 0
  · subst hK0
    have h0_dvd := houter_dvd (r - 1) (dvd_zero _) le_rfl
    have h3r : ((p : ℤ) ^ (3 * r)) ∣
        ((𝒜          (R * N - 1) (D * p - 1) : ℤ) - (𝒜          (R * N0 - 1) (D - 1) : ℤ)) :=
      dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) h0_dvd
    have h0 := (𝒥                                 _ M).mpr (𝒸            (α := ℤ) p (3 * r) ▸ h3r)
    rw [𝓑           , 𝒪               , 𝒪               ] at h0
    rw [h0, mul_zero, zero_mul]
  · set v := min (r - 1) (padicValNat p K)
    have hK_dvd : p ^ v ∣ K := dvd_trans (pow_dvd_pow p (min_le_right _ _)) pow_padicValNat_dvd
    have hout := houter_dvd v hK_dvd (min_le_left _ _)
    have hcoeff := poly_pow_coeff_dvd hp (B_poly N0) hB0_dvd R K (by omega)
    have hprod := mul_dvd_mul hout hcoeff
    rw [← pow_add] at hprod
    have h3r := dvd_trans (pow_dvd_pow (p : ℤ) (by omega : 3 * r ≤ 3 + (r - 1) + 2 * v + 2 * (r - 1 - v))) hprod
    have h0 := (𝒥                                 _ M).mpr (𝒸            (α := ℤ) p (3 * r) ▸ h3r)
    rw [𝒰           , 𝓑           , 𝒪               , 𝒪               ] at h0
    rw [mul_assoc, h0, mul_zero]

-- ============================================================
-- Part 3: Approximation of each inverse power by a nonnegative power
-- ============================================================
private lemma Lps_constantCoeff (n : ℕ) : PowerSeries.constantCoeff (Lps n) = 1 := by
  rw [Lps_eq_A_mul_invOneSubX_pow, map_mul, map_pow]
  have hA0 : PowerSeries.constantCoeff (A_poly n : PowerSeries ℤ) = 1 := by
    rw [constantCoeff_coe]
    simp only [A_poly, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [sum_ite_eq]
    simp
  have hI0 : PowerSeries.constantCoeff invOneSubX = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_invOneSubX]
  rw [hA0, hI0, one_pow, mul_one]
private noncomputable def invLps (n : ℕ) : PowerSeries ℤ :=
  (Lps n).invOfUnit 1

private lemma Lps_mul_invLps (n : ℕ) : Lps n * invLps n = 1 :=
  PowerSeries.mul_invOfUnit (Lps n) 1 (by simp [Lps_constantCoeff])

private lemma invLps_mul_Lps (n : ℕ) : invLps n * Lps n = 1 := by
  rw [mul_comm, Lps_mul_invLps]
private noncomputable def negMap : PowerSeries ℚ →+* PowerSeries ℚ where
  toFun f := PowerSeries.mk fun k => (-1 : ℚ) ^ k * PowerSeries.coeff k f
  map_one' := by
    ext k
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  map_mul' f g := by
    ext k
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [← hp, pow_add]; ring
  map_zero' := by
    ext k
    simp
  map_add' f g := by
    ext k
    simp [mul_add]
private lemma negMap_coeff (f : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff k (negMap f) = (-1 : ℚ) ^ k * PowerSeries.coeff k f := by
  simp only [negMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]

private lemma negMap_C (c : ℚ) : negMap (PowerSeries.C c) = PowerSeries.C c := by
  ext k
  rw [negMap_coeff, PowerSeries.coeff_C]
  split_ifs with h
  · subst h; simp
  · simp
private lemma negMap_X : negMap PowerSeries.X = -PowerSeries.X := by
  ext k
  rw [negMap_coeff, map_neg, PowerSeries.coeff_X]
  split_ifs with h
  · subst h; simp
  · simp

private lemma negMap_constantCoeff (f : PowerSeries ℚ) :
    PowerSeries.constantCoeff (negMap f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, negMap_coeff, pow_zero, one_mul]
private lemma negMap_inv (f : PowerSeries ℚ) (hf : PowerSeries.constantCoeff f ≠ 0) :
    negMap f⁻¹ = (negMap f)⁻¹ := by
  have hne : PowerSeries.constantCoeff (negMap f) ≠ 0 := by
    rwa [negMap_constantCoeff]
  symm
  rw [PowerSeries.inv_eq_iff_mul_eq_one hne, ← map_mul, PowerSeries.inv_mul_cancel f hf, map_one]

private noncomputable def castPS : PowerSeries ℤ →+* PowerSeries ℚ :=
  PowerSeries.map (𝓹               ℚ)
private lemma castPS_invOneSubX :
    castPS invOneSubX = (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ := by
  have hne : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries ℚ) ≠ 0 := by simp
  symm
  rw [PowerSeries.inv_eq_iff_mul_eq_one hne]
  have h1 : (1 - PowerSeries.X : PowerSeries ℚ) = castPS (1 - PowerSeries.X) := by
    simp [castPS]
  rw [h1, ← map_mul, mul_comm, one_sub_X_mul_invOneSubX, map_one]
private lemma negMap_legP (n : ℕ) :
    negMap (OMA.S_oeis_a364298.legP n ((1 - PowerSeries.X) * (1 + PowerSeries.X)⁻¹)) =
      castPS (Lps n) := by
  have h1p : PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries ℚ) ≠ 0 := by simp
  have h1m : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries ℚ) ≠ 0 := by simp
  set t : PowerSeries ℚ := (1 - PowerSeries.X) * (1 + PowerSeries.X)⁻¹
  have ht : negMap t = (1 + PowerSeries.X) * (1 - PowerSeries.X)⁻¹ := by
    simp only [t, map_mul, negMap_inv _ h1p, map_sub, map_add, map_one, negMap_X]
    congr 1 <;> ring
  have hmul : (1 - PowerSeries.X : PowerSeries ℚ) * (1 - PowerSeries.X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ h1m
  have h2C : PowerSeries.C (1 / 2 : ℚ) * (2 : PowerSeries ℚ) = 1 := by
    rw [show (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) from (map_ofNat PowerSeries.C 2).symm,
      ← map_mul]
    norm_num
  have ht_sub : PowerSeries.C (1 / 2 : ℚ) * (negMap t - 1) =
      PowerSeries.X * (1 - PowerSeries.X)⁻¹ := by
    have hdiff : negMap t - 1 = (2 : PowerSeries ℚ) * PowerSeries.X * (1 - PowerSeries.X)⁻¹ := by
      rw [ht]
      linear_combination hmul
    rw [hdiff]
    linear_combination (PowerSeries.X * (1 - PowerSeries.X)⁻¹) * h2C
  have ht_add : PowerSeries.C (1 / 2 : ℚ) * (negMap t + 1) = (1 - PowerSeries.X)⁻¹ := by
    have hsum : negMap t + 1 = (2 : PowerSeries ℚ) * (1 - PowerSeries.X)⁻¹ := by
      rw [ht]
      linear_combination -hmul
    rw [hsum]
    linear_combination ((1 - PowerSeries.X)⁻¹) * h2C
  rw [OMA.S_oeis_a364298.legP, map_sum]
  have hterm : ∀ k ∈ range (n + 1),
      negMap (PowerSeries.C ((n.choose k : ℚ) ^ 2) *
        (PowerSeries.C (1 / 2 : ℚ) * (t - 1)) ^ (n - k) *
        (PowerSeries.C (1 / 2 : ℚ) * (t + 1)) ^ k) =
      PowerSeries.C ((n.choose k : ℚ) ^ 2) * PowerSeries.X ^ (n - k) *
        ((1 - PowerSeries.X)⁻¹) ^ n := by
    intro k hk
    rw [mem_range] at hk
    rw [map_mul, map_mul, map_pow negMap, map_pow negMap, map_mul, map_mul, map_sub, map_add,
      map_one, negMap_C, negMap_C, ht_sub, ht_add, mul_pow]
    calc PowerSeries.C ((n.choose k : ℚ) ^ 2) *
          (PowerSeries.X ^ (n - k) * ((1 - PowerSeries.X)⁻¹) ^ (n - k)) *
          ((1 - PowerSeries.X)⁻¹) ^ k
        = PowerSeries.C ((n.choose k : ℚ) ^ 2) * PowerSeries.X ^ (n - k) *
          (((1 - PowerSeries.X)⁻¹) ^ (n - k) * ((1 - PowerSeries.X)⁻¹) ^ k) := by ring
      _ = PowerSeries.C ((n.choose k : ℚ) ^ 2) * PowerSeries.X ^ (n - k) *
          ((1 - PowerSeries.X)⁻¹) ^ n := by rw [← pow_add, 𝒢                  (by omega)]
  rw [sum_congr rfl hterm, ← sum_mul]
  have hrefl : (∑ k ∈ range (n + 1),
        PowerSeries.C ((n.choose k : ℚ) ^ 2) * PowerSeries.X ^ (n - k)) =
      ∑ j ∈ range (n + 1),
        PowerSeries.C ((n.choose j : ℚ) ^ 2) * PowerSeries.X ^ j := by
    refine sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_range] at hk ⊢; omega
    · intro a ha b hb hab; rw [mem_range] at ha hb; omega
    · intro j hj; rw [mem_range] at hj
      exact ⟨n - j, mem_range.mpr (by omega), by omega⟩
    · intro k hk; rw [mem_range] at hk
      rw [𝓎               (by omega)]
  rw [hrefl, Lps_eq_A_mul_invOneSubX_pow, map_mul, map_pow, castPS_invOneSubX]
  congr 1
  ext m
  simp only [castPS, PowerSeries.coeff_map, coeff_coe, A_poly, map_sum,
    finsetSum_coeff, coeff_C_mul_X_pow, PowerSeries.coeff_C_mul_X_pow]
  refine sum_congr rfl fun x _ => by split_ifs <;> simp
private lemma T_eq_int (row n : ℕ) :
    OMA.S_oeis_a364298.T row n =
      (((-1 : ℤ) ^ n * PowerSeries.coeff n (invLps n ^ row * invOneSubX) : ℤ) : ℚ) := by
  have h1p : PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries ℚ) ≠ 0 := by simp
  set P := OMA.S_oeis_a364298.legP n ((1 - PowerSeries.X) * (1 + PowerSeries.X)⁻¹)
  have hPne : PowerSeries.constantCoeff P ≠ 0 := by
    rw [← negMap_constantCoeff, negMap_legP]
    have h1 : PowerSeries.constantCoeff (castPS (Lps n)) =
        ((PowerSeries.constantCoeff (Lps n) : ℤ) : ℚ) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
        castPS, PowerSeries.coeff_map]; rfl
    rw [h1, Lps_constantCoeff]
    norm_num
  have hcast_inv : (castPS (Lps n))⁻¹ = castPS (invLps n) := by
    have hne : PowerSeries.constantCoeff (castPS (Lps n)) ≠ 0 := by
      rw [← negMap_legP, negMap_constantCoeff]; exact hPne
    rw [PowerSeries.inv_eq_iff_mul_eq_one hne, ← map_mul, invLps_mul_Lps, map_one]
  have hneg : negMap ((1 + PowerSeries.X)⁻¹ * (P⁻¹) ^ row) = castPS (invLps n ^ row * invOneSubX) := by
    rw [map_mul, negMap_inv _ h1p, map_pow negMap, negMap_inv _ hPne,
      map_add, map_one, negMap_X,
      show (1 : PowerSeries ℚ) + -PowerSeries.X = 1 - PowerSeries.X by ring,
      negMap_legP, hcast_inv, ← map_pow castPS, ← castPS_invOneSubX, ← map_mul, mul_comm]
  have hcoeff := congrArg (PowerSeries.coeff n) hneg
  rw [negMap_coeff] at hcoeff
  have hcast_c : PowerSeries.coeff n (castPS (invLps n ^ row * invOneSubX)) =
      ((PowerSeries.coeff n (invLps n ^ row * invOneSubX) : ℤ) : ℚ) := by
    rw [castPS, PowerSeries.coeff_map]; rfl
  rw [hcast_c] at hcoeff
  have hsq : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  calc OMA.S_oeis_a364298.T row n
      = (-1 : ℚ) ^ n * ((-1 : ℚ) ^ n * OMA.S_oeis_a364298.T row n) := by
          linear_combination -(OMA.S_oeis_a364298.T row n) * hsq
    _ = (-1 : ℚ) ^ n * ((PowerSeries.coeff n (invLps n ^ row * invOneSubX) : ℤ) : ℚ) := by
          rw [OMA.S_oeis_a364298.T, hcoeff]
    _ = (((-1 : ℤ) ^ n * PowerSeries.coeff n (invLps n ^ row * invOneSubX) : ℤ) : ℚ) := by
          push_cast; rfl
private lemma coeff_pow_eq_zero_of_lt {g : PowerSeries ℤ} (hg : PowerSeries.constantCoeff g = 0) :
    ∀ j k : ℕ, k < j → PowerSeries.coeff k (g ^ j) = 0 := by
  intro j
  induction j with
  | zero => intro k hk; omega
  | succ j ih =>
    intro k hk
    rw [pow_succ, PowerSeries.coeff_mul]
    refine sum_eq_zero fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, hg, mul_zero]
    · rw [ih p.1 (by omega), zero_mul]
private lemma pow_dvd_choose_pow_prime {p r N j : ℕ} (hp : p.Prime)
    (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    p ^ (3 * r) ∣ (p ^ (N + 3 * r)).choose j := by
  have : Fact p.Prime := ⟨hp⟩
  set E := N + 3 * r
  have hpE_pos : 0 < p ^ E := pow_pos hp.pos E
  have hj_lt : j < p ^ E := by
    calc j ≤ N := hjN
      _ < 2 ^ N := 𝓫                  
      _ ≤ p ^ N := 𝓠                   hp.two_le N
      _ ≤ p ^ E := 𝓨                    hp.pos (by omega)
  have hch_pos : 0 < (p ^ E).choose j := 𝔑              (by omega)
  have hmul : p ^ E * (p ^ E - 1).choose (j - 1) = (p ^ E).choose j * j := by
    have h := 𝓐                         (p ^ E - 1) (j - 1)
    rw [𝒢                  hpE_pos, 𝒢                  hj1] at h
    exact h
  have hv_j_lt : padicValNat p j < j := by
    have hd : p ^ padicValNat p j ∣ j := pow_padicValNat_dvd
    have hle : p ^ padicValNat p j ≤ j := 𝒦             (by omega) hd
    calc padicValNat p j < 2 ^ padicValNat p j := 𝓫                  
      _ ≤ p ^ padicValNat p j := 𝓠                   hp.two_le _
      _ ≤ j := hle
  have hch1_pos : 0 < (p ^ E - 1).choose (j - 1) := 𝔑              (by omega)
  have hv_eq : padicValNat p ((p ^ E).choose j) + padicValNat p j =
      E + padicValNat p ((p ^ E - 1).choose (j - 1)) := by
    have hL := padicValNat.mul (p := p) hch_pos.ne' (by omega : j ≠ 0)
    have hR := padicValNat.mul (p := p) hpE_pos.ne' hch1_pos.ne'
    rw [padicValNat.prime_pow E] at hR
    rw [← hL, ← hmul, hR]
  have hv_ge : 3 * r ≤ padicValNat p ((p ^ E).choose j) := by omega
  exact dvd_trans (pow_dvd_pow p hv_ge) pow_padicValNat_dvd
private lemma coeff_invLps_sub_balaRow_dvd (row : ℕ) {p r N n : ℕ}
    (hp : p.Prime) (hn : n ≤ N) :
    ((p : ℤ) ^ (3 * r)) ∣
      ((balaRow ((p ^ (N + 3 * r) - 1) * row) n : ℤ) - PowerSeries.coeff n (invLps n ^ row * invOneSubX)) := by
  set E := N + 3 * r
  set R := (p ^ E - 1) * row
  have hpE_pos : 1 ≤ p ^ E := Nat.one_le_pow E p hp.pos
  have hR1 : p ^ E - 1 + 1 = p ^ E := 𝒢                  hpE_pos
  rw [← Lps_pow_mul_invOneSubX_coeff R n]
  have hdiff_ps : Lps n ^ R * invOneSubX - invLps n ^ row * invOneSubX =
      (invLps n ^ row * invOneSubX) * ((Lps n ^ row) ^ (p ^ E) - 1) := by
    have hpower : (Lps n ^ row) ^ (p ^ E - 1) = Lps n ^ R := by
      rw [← pow_mul, Nat.mul_comm row (p ^ E - 1)]
    have h1 : invLps n ^ row * (Lps n ^ row) ^ (p ^ E) = Lps n ^ R := by
      rw [← hR1, pow_succ', ← mul_assoc, ← mul_pow, invLps_mul_Lps, one_pow, one_mul, hpower]
    linear_combination -invOneSubX * h1
  rw [← map_sub, hdiff_ps, PowerSeries.coeff_mul]
  refine dvd_sum fun q hq => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hq
  refine dvd_mul_of_dvd_right ?_ _
  have hq2 : q.2 ≤ N := by omega
  set g : PowerSeries ℤ := Lps n ^ row - 1
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    simp [g, Lps_constantCoeff]
  have hL_eq : Lps n ^ row = 1 + g := by simp [g]
  rw [hL_eq, add_pow]
  have hsplit : (∑ j ∈ range (p ^ E + 1), (1 : PowerSeries ℤ) ^ j * g ^ (p ^ E - j) *
        ((p ^ E).choose j : PowerSeries ℤ)) - 1 =
      ∑ j ∈ Icc 1 (p ^ E), PowerSeries.C (((p ^ E).choose j : ℕ) : ℤ) * g ^ j := by
    have hrew : (∑ j ∈ range (p ^ E + 1), (1 : PowerSeries ℤ) ^ j * g ^ (p ^ E - j) *
          ((p ^ E).choose j : PowerSeries ℤ)) =
        ∑ j ∈ range (p ^ E + 1), PowerSeries.C (((p ^ E).choose j : ℕ) : ℤ) * g ^ j := by
      refine sum_bij (fun j _ => p ^ E - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_range] at hj ⊢; omega
      · intro a ha b hb hab; rw [mem_range] at ha hb; omega
      · intro j hj; rw [mem_range] at hj
        exact ⟨p ^ E - j, mem_range.mpr (by omega), by omega⟩
      · intro j hj; rw [mem_range] at hj
        rw [one_pow, one_mul, 𝓎               (by omega), mul_comm]
        congr 1
    rw [hrew, sum_range_succ']
    simp only [𝔄                    , 𝓯           , map_one, pow_zero, mul_one, add_sub_cancel_right]
    refine sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_range] at hj; rw [mem_Icc]; omega
    · intro a _ b _ hab; omega
    · intro j hj; rw [mem_Icc] at hj
      exact ⟨j - 1, mem_range.mpr (by omega), by omega⟩
    · intro j _; rfl
  rw [hsplit, map_sum]
  refine dvd_sum fun j hj => ?_
  rw [mem_Icc] at hj
  rw [PowerSeries.coeff_C_mul]
  by_cases hj_le : j ≤ q.2
  · refine dvd_mul_of_dvd_left ?_ _
    exact_mod_cast pow_dvd_choose_pow_prime (r := r) (N := N) hp hj.1 (by omega)
  · rw [coeff_pow_eq_zero_of_lt hg0 j q.2 (by omega), mul_zero]
    exact dvd_zero _
private lemma neg_one_pow_mul_odd {a p : ℕ} (hp : Odd p) :
    (-1 : ℤ) ^ (a * p) = (-1 : ℤ) ^ a := by
  rw [mul_comm, pow_mul, hp.neg_one_pow]
theorem a364298_part1 (row : ℕ) {p n r : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ∃ m : ℤ, OMA.S_oeis_a364298.T row (n * p ^ r) - OMA.S_oeis_a364298.T row (n * p ^ (r - 1)) =
      (p : ℚ) ^ (3 * r) * m := by
  set N := n * p ^ r
  set M := n * p ^ (r - 1)
  set R := (p ^ (N + 3 * r) - 1) * row
  have hM_le : M ≤ N := 𝓪                   n (𝓨                    hp.pos (by omega))
  have h1 := coeff_invLps_sub_balaRow_dvd row (p := p) (r := r) (N := N) (n := N) hp le_rfl
  have h2 := coeff_invLps_sub_balaRow_dvd row (p := p) (r := r) (N := N) (n := M) hp hM_le
  have h3_nat := conj_part1 (R := R) hp h5 hn hr
  have h3 : ((p : ℤ) ^ (3 * r)) ∣ ((balaRow R N : ℤ) - (balaRow R M : ℤ)) := by
    have hmod : ((balaRow R M : ℤ) ≡ (balaRow R N : ℤ) [ZMOD ((p ^ (3 * r) : ℕ) : ℤ)]) :=
      𝔅.mpr                     h3_nat.symm
    exact 𝒸            (α := ℤ) p (3 * r) ▸ 𝔐.mp                 hmod
  have hdiff : ((p : ℤ) ^ (3 * r)) ∣
      (PowerSeries.coeff N (invLps N ^ row * invOneSubX) - PowerSeries.coeff M (invLps M ^ row * invOneSubX)) := by
    have hrew : PowerSeries.coeff N (invLps N ^ row * invOneSubX) - PowerSeries.coeff M (invLps M ^ row * invOneSubX) =
        ((balaRow R N : ℤ) - (balaRow R M : ℤ)) -
        ((balaRow R N : ℤ) - PowerSeries.coeff N (invLps N ^ row * invOneSubX)) +
        ((balaRow R M : ℤ) - PowerSeries.coeff M (invLps M ^ row * invOneSubX)) := by ring
    rw [hrew]
    exact (dvd_sub h3 h1).add h2
  have hsgn : (-1 : ℤ) ^ N = (-1 : ℤ) ^ M := by
    have hNM : N = M * p := by
      simp only [N, M, mul_assoc, ← pow_succ, 𝒢                  hr]
    rw [hNM, neg_one_pow_mul_odd (hp.odd_of_ne_two (by omega))]
  have htot : ((p : ℤ) ^ (3 * r)) ∣
      ((-1 : ℤ) ^ N * PowerSeries.coeff N (invLps N ^ row * invOneSubX) -
       (-1 : ℤ) ^ M * PowerSeries.coeff M (invLps M ^ row * invOneSubX)) := by
    rw [hsgn, ← mul_sub]
    exact dvd_mul_of_dvd_right hdiff _
  rcases htot with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  rw [T_eq_int row N, T_eq_int row M, ← 𝓑           , hm]
  push_cast; rfl
theorem a364298_part2 (row : ℕ) {p n r : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ∃ m : ℤ, OMA.S_oeis_a364298.T row (n * p ^ r - 1) - OMA.S_oeis_a364298.T row (n * p ^ (r - 1) - 1) =
      (p : ℚ) ^ (3 * r) * m := by
  set N := n * p ^ r
  set M := n * p ^ (r - 1)
  set R := (p ^ (N + 3 * r) - 1) * row
  have hM_pos : 1 ≤ M := 𝓀           hn (pow_pos hp.pos _)
  have hM_le : M ≤ N := 𝓪                   n (𝓨                    hp.pos (by omega))
  have h1 := coeff_invLps_sub_balaRow_dvd row (p := p) (r := r) (N := N) (n := N - 1) hp (by omega)
  have h2 := coeff_invLps_sub_balaRow_dvd row (p := p) (r := r) (N := N) (n := M - 1) hp (by omega)
  have h3_nat := conj_part2 (R := R) hp h5 hn hr
  have h3 : ((p : ℤ) ^ (3 * r)) ∣ ((balaRow R (N - 1) : ℤ) - (balaRow R (M - 1) : ℤ)) := by
    have hmod : ((balaRow R (M - 1) : ℤ) ≡ (balaRow R (N - 1) : ℤ) [ZMOD ((p ^ (3 * r) : ℕ) : ℤ)]) :=
      𝔅.mpr                     h3_nat.symm
    exact 𝒸            (α := ℤ) p (3 * r) ▸ 𝔐.mp                 hmod
  have hdiff : ((p : ℤ) ^ (3 * r)) ∣
      (PowerSeries.coeff (N - 1) (invLps (N - 1) ^ row * invOneSubX) -
       PowerSeries.coeff (M - 1) (invLps (M - 1) ^ row * invOneSubX)) := by
    have hrew : PowerSeries.coeff (N - 1) (invLps (N - 1) ^ row * invOneSubX) -
          PowerSeries.coeff (M - 1) (invLps (M - 1) ^ row * invOneSubX) =
        ((balaRow R (N - 1) : ℤ) - (balaRow R (M - 1) : ℤ)) -
        ((balaRow R (N - 1) : ℤ) - PowerSeries.coeff (N - 1) (invLps (N - 1) ^ row * invOneSubX)) +
        ((balaRow R (M - 1) : ℤ) - PowerSeries.coeff (M - 1) (invLps (M - 1) ^ row * invOneSubX)) := by ring
    rw [hrew]
    exact (dvd_sub h3 h1).add h2
  have hsgn : (-1 : ℤ) ^ (N - 1) = (-1 : ℤ) ^ (M - 1) := by
    have hNM : N = M * p := by
      simp only [N, M, mul_assoc, ← pow_succ, 𝒢                  hr]
    have h1s : (-1 : ℤ) ^ N = (-1 : ℤ) ^ M := by
      rw [hNM, neg_one_pow_mul_odd (hp.odd_of_ne_two (by omega))]
    have hN1 : (-1 : ℤ) ^ N = (-1 : ℤ) * (-1 : ℤ) ^ (N - 1) := by
      rw [← pow_succ', 𝒢                  (by omega)]
    have hM1 : (-1 : ℤ) ^ M = (-1 : ℤ) * (-1 : ℤ) ^ (M - 1) := by
      rw [← pow_succ', 𝒢                  hM_pos]
    rw [hN1, hM1] at h1s
    linarith
  have htot : ((p : ℤ) ^ (3 * r)) ∣
      ((-1 : ℤ) ^ (N - 1) * PowerSeries.coeff (N - 1) (invLps (N - 1) ^ row * invOneSubX) -
       (-1 : ℤ) ^ (M - 1) * PowerSeries.coeff (M - 1) (invLps (M - 1) ^ row * invOneSubX)) := by
    rw [hsgn, ← mul_sub]
    exact dvd_mul_of_dvd_right hdiff _
  rcases htot with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  rw [T_eq_int row (N - 1), T_eq_int row (M - 1), ← 𝓑           , hm]
  push_cast; rfl
end OMA_A364298_Main

theorem OMA.solution : type_of% @OMA.S_oeis_a364298.main := by
  intro row _ p hp h5 n r hn hr
  exact ⟨OMA_A364298_Main.a364298_part1 row hp h5 hn hr,
    OMA_A364298_Main.a364298_part2 row hp h5 hn hr⟩
