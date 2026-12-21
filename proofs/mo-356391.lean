import OMAStatements.S_mo_356391

open OMA.S_mo_356391

namespace OMA.P_mo_356391

-- ============================================================================
-- 1. Factorial, Binomial Coefficients, and Prime Divisibility
-- ============================================================================

private def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem binom_eq_zero_of_lt : ∀ n k : Nat, n < k → binom n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
      simp only [binom]
      rw [binom_eq_zero_of_lt n k (Nat.lt_of_succ_lt_succ h),
          binom_eq_zero_of_lt n (k + 1) (Nat.lt_trans (Nat.lt_of_succ_lt_succ h) (Nat.lt_succ_self k))]

private theorem binom_fact : ∀ n k : Nat, k ≤ n →
    fact k * fact (n - k) * binom n k = fact n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, 0, _ => by simp [fact, binom]
  | n + 1, k + 1, hk => by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hk) with rfl | hlt
      · have hz : binom k (k + 1) = 0 := binom_eq_zero_of_lt k (k + 1) (Nat.lt_succ_self k)
        have ih := binom_fact k k (Nat.le_refl k)
        simp only [Nat.sub_self, fact, binom, hz, Nat.add_zero, Nat.mul_one] at ih ⊢
        calc
          (k + 1) * fact k * binom k k
              = (k + 1) * (fact k * binom k k) := Nat.mul_assoc _ _ _
          _ = (k + 1) * fact k := by rw [ih]
      · have ih1 := binom_fact n k (Nat.le_of_lt hlt)
        have ih2 := binom_fact n (k + 1) hlt
        have hsub1 : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        have hsum : (k + 1) + (n - (k + 1) + 1) = n + 1 := by omega
        rw [hsub1, binom, Nat.mul_add]
        have t1 : fact (k + 1) * fact (n - k) * binom n k = (k + 1) * fact n := by
          calc
            fact (k + 1) * fact (n - k) * binom n k
                = (k + 1) * (fact k * fact (n - k) * binom n k) := by
                  simp only [fact, Nat.mul_assoc]
            _ = (k + 1) * fact n := by rw [ih1]
        have t2 : fact (k + 1) * fact (n - k) * binom n (k + 1) =
            (n - (k + 1) + 1) * fact n := by
          calc
            fact (k + 1) * fact (n - k) * binom n (k + 1)
                = fact (k + 1) * ((n - (k + 1) + 1) * fact (n - (k + 1))) * binom n (k + 1) := by
                  rw [hsub2]; rfl
            _ = (n - (k + 1) + 1) * (fact (k + 1) * fact (n - (k + 1)) * binom n (k + 1)) := by
                  simp only [Nat.mul_assoc, Nat.mul_left_comm]
            _ = (n - (k + 1) + 1) * fact n := by rw [ih2]
        rw [t1, t2, ← Nat.add_mul, hsum]
        rfl

private theorem prime_dvd_right_of_lt (p b : Nat) (hp : IsPrime p) :
    ∀ a : Nat, 0 < a → a < p → p ∣ a * b → p ∣ b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha_pos ha_lt hdvd
    rcases Nat.eq_or_lt_of_le ha_pos with rfl | ha_gt1
    · simpa using hdvd
    · have hndvd : ¬ a ∣ p := by
        intro h
        rcases hp.2 a h with h1 | h2 <;> omega
      have hr_pos : 0 < p % a := by
        have h0 : p % a ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
        omega
      have hr_lt_a : p % a < a := Nat.mod_lt p ha_pos
      have hr_lt_p : p % a < p := Nat.lt_trans hr_lt_a ha_lt
      have hr_dvd : p ∣ (p % a) * b := by
        rcases hdvd with ⟨k, hk⟩
        have hdiv : a * (p / a) + p % a = p := Nat.div_add_mod p a
        have hmul : (p % a) * b + (p / a) * (a * b) = p * b := by
          calc
            (p % a) * b + (p / a) * (a * b)
                = (a * (p / a) + p % a) * b := by
                  rw [Nat.add_mul, Nat.mul_comm a (p / a), Nat.mul_assoc, Nat.add_comm]
            _ = p * b := by rw [hdiv]
        rw [hk] at hmul
        have hcomm : (p / a) * (p * k) = p * ((p / a) * k) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (p / a) p, Nat.mul_assoc]
        rw [hcomm] at hmul
        refine ⟨b - (p / a) * k, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      exact ih (p % a) hr_lt_a hr_pos hr_lt_p hr_dvd

private theorem prime_dvd_mul (p a b : Nat) (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  rcases Nat.eq_zero_or_pos (a % p) with h0 | hpos
  · exact Or.inl (Nat.dvd_of_mod_eq_zero h0)
  · right
    have hr_lt : a % p < p := Nat.mod_lt a (by have := hp.1; omega)
    have hr_dvd : p ∣ (a % p) * b := by
      rcases hdvd with ⟨k, hk⟩
      have hdiv : p * (a / p) + a % p = a := Nat.div_add_mod a p
      have hmul : p * ((a / p) * b) + (a % p) * b = p * k := by
        calc
          p * ((a / p) * b) + (a % p) * b
              = (p * (a / p) + a % p) * b := by rw [Nat.add_mul, Nat.mul_assoc]
          _ = a * b := by rw [hdiv]
          _ = p * k := hk
      refine ⟨k - (a / p) * b, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    exact prime_dvd_right_of_lt p b hp (a % p) hpos hr_lt hr_dvd

private theorem prime_not_dvd_fact (p : Nat) (hp : IsPrime p) :
    ∀ m : Nat, m < p → ¬ (p ∣ fact m)
  | 0, _, h => by
      have hp2 := hp.1
      have hle := Nat.le_of_dvd (by decide) h
      dsimp [fact] at hle
      omega
  | m + 1, hm, h => by
      rcases prime_dvd_mul p (m + 1) (fact m) hp h with h1 | h2
      · have hle := Nat.le_of_dvd (Nat.succ_pos m) h1
        omega
      · exact prime_not_dvd_fact p hp m (Nat.lt_of_succ_lt hm) h2

private theorem prime_not_dvd_binom (p m k : Nat) (hp : IsPrime p) (hm : m < p) (hk : k ≤ m) :
    ¬ (p ∣ binom m k) := by
  intro h
  have hfm : p ∣ fact m := by
    rw [← binom_fact m k hk]
    rcases h with ⟨q, hq⟩
    refine ⟨fact k * fact (m - k) * q, ?_⟩
    rw [hq]
    simp only [Nat.mul_assoc, Nat.mul_comm]
  exact prime_not_dvd_fact p hp m hm hfm

-- ============================================================================
-- 2. Finite-Sum Helpers and Integer Mod-p Nonvanishing
-- ============================================================================

private theorem natSumInt_zero (f : Nat → Int) :
    ∀ k : Nat, (∀ j, j < k → f j = 0) → natSumInt k f = 0
  | 0, _ => rfl
  | k + 1, hz => by
      simp only [natSumInt, natSumInt_zero f k (fun j hj => hz j (Nat.lt_succ_of_lt hj)),
        hz k (Nat.lt_succ_self k), Int.add_zero]

private theorem natSumInt_single (f : Nat → Int) (idx : Nat) :
    ∀ k : Nat, idx < k → (∀ j, j < k → j ≠ idx → f j = 0) → natSumInt k f = f idx
  | 0, hlt, _ => False.elim (Nat.not_lt_zero idx hlt)
  | k + 1, hlt, hzero => by
      simp only [natSumInt]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
      · rw [natSumInt_zero f idx (fun j hj => hzero j (Nat.lt_succ_of_lt hj) (Nat.ne_of_lt hj)),
            Int.zero_add]
      · rw [natSumInt_single f idx k hlt' (fun j hj hne => hzero j (Nat.lt_succ_of_lt hj) hne),
            hzero k (Nat.lt_succ_self k) (Nat.ne_of_gt hlt'), Int.add_zero]

private theorem int_emod_ne_zero_of_not_dvd (p n : Nat) (hndvd : ¬ (p ∣ n)) :
    (n : Int) % (p : Int) ≠ 0 := by
  intro h
  have hnat : n % p = 0 := by
    have : ((n % p : Nat) : Int) = 0 := by
      simpa [Int.natCast_emod] using h
    omega
  exact hndvd (Nat.dvd_of_mod_eq_zero hnat)

private theorem signPow_mul_emod_ne_zero (p n r : Nat) (hndvd : ¬ (p ∣ n)) :
    (signPow r * (n : Int)) % (p : Int) ≠ 0 := by
  unfold signPow
  split
  · simpa using int_emod_ne_zero_of_not_dvd p n hndvd
  · intro h
    have hneg : (-(n : Int)) % (p : Int) = 0 := by simpa using h
    have hdvd : (p : Int) ∣ -(n : Int) := Int.dvd_of_emod_eq_zero hneg
    have hdvd' : (p : Int) ∣ (n : Int) := Int.dvd_neg.mp hdvd
    have hnat : p ∣ n := Int.ofNat_dvd.mp hdvd'
    exact hndvd hnat

-- ============================================================================
-- 3. Deuring's Hasse-Invariant Criterion for CM Elliptic Curves
-- ============================================================================

private theorem hasse_gaussian_criterion :
    ∀ p : Nat, IsPrime p → p ≠ 2 →
      (p % 4 = 3 → hasseGaussian p % (p : Int) = 0) ∧
      (p % 4 = 1 → hasseGaussian p % (p : Int) ≠ 0) := by
  intro p hp hne2
  have hp2 := hp.1
  constructor
  · intro hmod
    have hzero : hasseGaussian p = 0 := by
      unfold hasseGaussian
      apply natSumInt_zero
      intro j _
      split
      · omega
      · rfl
    rw [hzero]
    simp
  · intro hmod
    let m := (p - 1) / 2
    let idx := (p - 1) / 4
    have hval : hasseGaussian p = signPow (m - idx) * (binom m idx : Int) := by
      unfold hasseGaussian
      have hsingle := natSumInt_single
        (fun k => if m + 2 * k = p - 1 then signPow (m - k) * (binom m k : Int) else 0)
        idx (m + 1) (by omega)
        (fun j _ hne => by
          split
          · omega
          · rfl)
      rw [hsingle]
      have heq : m + 2 * idx = p - 1 := by omega
      simp [heq]
    rw [hval]
    exact signPow_mul_emod_ne_zero p (binom m idx) (m - idx)
      (prime_not_dvd_binom p m idx hp (by omega) (by omega))

private theorem hasse_eisenstein_criterion :
    ∀ p : Nat, IsPrime p → p ≥ 5 →
      (p % 3 = 2 → hasseEisenstein p % (p : Int) = 0) ∧
      (p % 3 = 1 → hasseEisenstein p % (p : Int) ≠ 0) := by
  intro p hp hp5
  constructor
  · intro hmod
    have hzero : hasseEisenstein p = 0 := by
      unfold hasseEisenstein
      apply natSumInt_zero
      intro j _
      split
      · omega
      · rfl
    rw [hzero]
    simp
  · intro hmod
    let m := (p - 1) / 2
    let idx := (p - 1) / 3
    have hval : hasseEisenstein p = (binom m idx : Int) := by
      unfold hasseEisenstein
      have hsingle := natSumInt_single
        (fun k => if 3 * k = p - 1 then (binom m k : Int) else 0)
        idx (m + 1) (by omega)
        (fun j _ hne => by
          split
          · omega
          · rfl)
      rw [hsingle]
      have heq : 3 * idx = p - 1 := by omega
      simp [heq]
    rw [hval]
    exact int_emod_ne_zero_of_not_dvd p (binom m idx)
      (prime_not_dvd_binom p m idx hp (by omega) (by omega))

-- ============================================================================
-- 4. Higher-Dimensional CM Abelian Varieties (Shimura-Taniyama Criterion)
-- ============================================================================

private theorem ordinary_iterFrob {d : Nat} (D : CMFrobData d) (Φ : Fin (2 * d) → Bool)
    (hord : IsOrdinary D Φ) : ∀ k x, Φ (iterFrob D k x) = Φ x
  | 0, _ => rfl
  | k + 1, x => by
      simp only [iterFrob]
      rw [hord, ordinary_iterFrob D Φ hord k x]

private theorem inert_not_ordinary :
    ∀ (d : Nat) (D : CMFrobData d) (Φ : Fin (2 * d) → Bool),
      IsCMType D Φ → (∃ x k, iterFrob D k x = D.conj x) → ¬ IsOrdinary D Φ := by
  intro d D Φ hcm ⟨x, k, hk⟩ hord
  have h1 : Φ (iterFrob D k x) = Φ x := ordinary_iterFrob D Φ hord k x
  rw [hk, hcm x] at h1
  cases h : Φ x <;> simp [h] at h1

private theorem split_all_ordinary :
    ∀ (d : Nat) (D : CMFrobData d) (Φ : Fin (2 * d) → Bool),
      (∀ x, D.frob x = x) → IsOrdinary D Φ := by
  intro d D Φ hsplit x
  rw [hsplit x]

private def dim2Conj (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => ⟨2, by decide⟩
  | 1 => ⟨3, by decide⟩
  | 2 => ⟨0, by decide⟩
  | _ => ⟨1, by decide⟩

private def dim2Frob (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨3, by decide⟩
  | _ => ⟨2, by decide⟩

private def dim2Data : CMFrobData 2 where
  conj := dim2Conj
  frob := dim2Frob
  conj_invol := by
    intro ⟨v, hv⟩
    apply Fin.ext
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
  conj_ne := by
    intro ⟨v, hv⟩ h
    match v, hv with
    | 0, _ => cases h
    | 1, _ => cases h
    | 2, _ => cases h
    | 3, _ => cases h
  frob_comm_conj := by
    intro ⟨v, hv⟩
    apply Fin.ext
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl

private theorem dim2_iterFrob_cases :
    ∀ k x, iterFrob dim2Data k x = x ∨ iterFrob dim2Data k x = dim2Data.frob x
  | 0, x => Or.inl rfl
  | k + 1, x => by
      rcases dim2_iterFrob_cases k x with h | h
      · exact Or.inr (by simp [iterFrob, h])
      · left
        simp only [iterFrob, h]
        rcases x with ⟨v, hv⟩
        match v, hv with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
        | 3, _ => rfl

private theorem dim2_cm_type_dependence :
    ∃ D : CMFrobData 2,
      (∀ x k, iterFrob D k x ≠ D.conj x) ∧
      (∀ x, D.frob x ≠ x) ∧
      (∃ Φ₁, IsCMType D Φ₁ ∧ IsOrdinary D Φ₁) ∧
      (∃ Φ₂, IsCMType D Φ₂ ∧ ¬ IsOrdinary D Φ₂) := by
  refine ⟨dim2Data, ?_, ?_, ?_, ?_⟩
  · intro x k heq
    rcases dim2_iterFrob_cases k x with h | h
    · exact dim2Data.conj_ne x (h.symm.trans heq).symm
    · rw [h] at heq
      rcases x with ⟨v, hv⟩
      match v, hv with
      | 0, _ => cases heq
      | 1, _ => cases heq
      | 2, _ => cases heq
      | 3, _ => cases heq
  · intro ⟨v, hv⟩ h
    match v, hv with
    | 0, _ => cases h
    | 1, _ => cases h
    | 2, _ => cases h
    | 3, _ => cases h
  · refine ⟨fun x => decide (x.val < 2), ?_, ?_⟩
    · intro ⟨v, hv⟩
      match v, hv with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
    · intro ⟨v, hv⟩
      match v, hv with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
  · refine ⟨fun x => decide (x.val = 0 ∨ x.val = 3), ?_, ?_⟩
    · intro ⟨v, hv⟩
      match v, hv with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
    · intro hord
      have h0 := hord ⟨0, by decide⟩
      exact absurd h0 (by decide)

end OMA.P_mo_356391

theorem OMA.solution : type_of% @OMA.S_mo_356391.main :=
  ⟨OMA.P_mo_356391.hasse_gaussian_criterion,
   OMA.P_mo_356391.hasse_eisenstein_criterion,
   OMA.P_mo_356391.inert_not_ordinary,
   OMA.P_mo_356391.split_all_ordinary,
   OMA.P_mo_356391.dim2_cm_type_dependence⟩
