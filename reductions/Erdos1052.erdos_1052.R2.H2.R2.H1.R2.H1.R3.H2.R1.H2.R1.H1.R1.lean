import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R1_H2_R1_H1_R1

open scoped BigOperators Classical

private lemma three_dvd_add_one {a : ℕ} (ha : Odd a) : 3 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := ha
  have hm : 2 ^ (2 * k + 1) % 3 = 2 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
        pow_add, Nat.mul_mod, ih] <;> decide
  exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hm])

private lemma three_pow_dvd_add_one :
    ∀ k a : ℕ, Odd a → 3 ^ k ∣ a → 3 ^ (k + 1) ∣ 2 ^ a + 1 := by
  intro k
  induction k with
  | zero =>
    intro a ha _
    simpa using three_dvd_add_one ha
  | succ k ih =>
    intro a ha hd
    rw [pow_succ] at hd
    obtain ⟨m, hm⟩ := hd
    let t := 3 ^ k * m
    have hat : a = t * 3 := by
      dsimp only [t]
      rw [hm] <;> ac_rfl
    have ht : Odd t := by
      rcases Nat.even_or_odd t with he | ho
      · obtain ⟨i, hi⟩ := he
        obtain ⟨j, hj⟩ := ha
        omega
      · exact ho
    let x := 2 ^ t
    have hxmod : x % 3 = 2 := by
      have h := Nat.mod_eq_zero_of_dvd (three_dvd_add_one ht)
      change (x + 1) % 3 = 0 at h
      rw [Nat.add_mod] at h
      omega
    let j := x / 3
    have hx : x = 3 * j + 2 := by
      have h := Nat.mod_add_div x 3
      dsimp only [j]
      omega
    have hcube : x ^ 3 + 1 = (x + 1) * (3 * (3 * j ^ 2 + 3 * j + 1)) := by
      rw [hx]
      ring
    have hsmall : 3 ^ (k + 1) ∣ x + 1 := ih t ht ⟨m, rfl⟩
    rw [hat, pow_mul]
    change 3 ^ (k + 1 + 1) ∣ x ^ 3 + 1
    rw [hcube, pow_succ]
    exact Nat.mul_dvd_mul hsmall (dvd_mul_right _ _)

private lemma three_part_dvd {a : ℕ} (ha : Odd a) :
    3 ^ (a.factorization 3 + 1) ∣ 2 ^ a + 1 := by
  have hp3 : Nat.Prime 3 := by decide
  exact three_pow_dvd_add_one _ a ha
    ((hp3.pow_dvd_iff_le_factorization ha.pos.ne').mpr le_rfl)

private lemma remove_coprime_factor {n x y : ℕ}
    (hc : Nat.Coprime n x) (h : n ∣ x * y) : n ∣ y :=
  hc.dvd_of_dvd_mul_left h

private lemma coprime_of_prime_not_dvd {p n : ℕ} (hp : p.Prime) (h : ¬ p ∣ n) :
    Nat.Coprime n p :=
  (hp.coprime_iff_not_dvd.mpr h).symm

private lemma split_prime_product {c : ℕ} (S : Finset ℕ) :
    ∀ n : ℕ, (∀ p ∈ S, p.Prime) → (n ∣ c * ∏ p ∈ S, p) →
      ∃ d : ℕ, ∃ T : Finset ℕ, T ⊆ S ∧ d ∣ c ∧ n = d * ∏ p ∈ T, p := by
  induction S using Finset.induction_on with
  | empty =>
    intro n _ hd
    refine ⟨n, ∅, ?_, by simpa using hd, by simp⟩
    intro p hp
    exact hp
  | @insert q S hq ih =>
    intro n hprime hd
    have hqp := hprime q (Finset.mem_insert_self q S)
    have hSp : ∀ p ∈ S, p.Prime :=
      fun p hp => hprime p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hq] at hd
    have hd' : n ∣ q * (c * ∏ p ∈ S, p) := by
      rw [show q * (c * ∏ p ∈ S, p) = c * (q * ∏ p ∈ S, p) by ac_rfl]
      exact hd
    by_cases hqn : q ∣ n
    · obtain ⟨m, rfl⟩ := hqn
      have hm : m ∣ c * ∏ p ∈ S, p := by
        obtain ⟨k, hk⟩ := hd'
        refine ⟨k, mul_left_cancel₀ hqp.ne_zero ?_⟩
        simpa only [mul_assoc] using hk
      obtain ⟨d, T, hTS, hdc, he⟩ := ih m hSp hm
      have hqT : q ∉ T := fun h => hq (hTS h)
      refine ⟨d, insert q T, ?_, hdc, ?_⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hTS hp)
      · rw [he, Finset.prod_insert hqT] <;> ac_rfl
    · have hn := remove_coprime_factor (coprime_of_prime_not_dvd hqp hqn) hd'
      obtain ⟨d, T, hTS, hdc, he⟩ := ih n hSp hn
      exact ⟨d, T, fun p hp => Finset.mem_insert_of_mem (hTS hp), hdc, he⟩

private lemma mem_of_prime_dvd_prod {p : ℕ} (hp : p.Prime) (T : Finset ℕ) :
    (∀ q ∈ T, q.Prime) → (p ∣ ∏ q ∈ T, q) → p ∈ T := by
  induction T using Finset.induction_on with
  | empty =>
    intro _ hd
    exact (hp.not_dvd_one (by simpa using hd)).elim
  | @insert q T hq ih =>
    intro hprime hd
    rw [Finset.prod_insert hq] at hd
    rcases hp.dvd_mul.mp hd with hpq | hpT
    · rcases (Nat.dvd_prime (hprime q (Finset.mem_insert_self q T))).mp hpq with h | h
      · exact (hp.ne_one h).elim
      · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert_of_mem
        (ih (fun r hr => hprime r (Finset.mem_insert_of_mem hr)) hpT)

private lemma unitary_split {a c : ℕ} (hc : Odd c) (ha : 0 < a) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) := by
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hpow0 : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 ha.ne'
  have hc2 : ¬ 2 ∣ c := by
    obtain ⟨k, rfl⟩ := hc
    omega
  have h2nc : 2 ∉ c.primeFactors := fun h => hc2 (Nat.dvd_of_mem_primeFactors h)
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    ext p
    simp only [Finset.mem_insert, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hpp, hd, _⟩
      rcases hpp.dvd_mul.mp hd with hd | hd
      · have hp2 : p ∣ 2 := hpp.dvd_of_dvd_pow hd
        exact Or.inl (le_antisymm (Nat.le_of_dvd (by decide) hp2) hpp.two_le)
      · exact Or.inr ⟨hpp, hd, hc0⟩
    · rintro (rfl | ⟨hpp, hd, _⟩)
      · exact ⟨Nat.prime_two, dvd_mul_of_dvd_left h2a c, mul_ne_zero hpow0 hc0⟩
      · exact ⟨hpp, dvd_mul_of_dvd_right hd (2 ^ a), mul_ne_zero hpow0 hc0⟩
  have hf2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul hpow0 hc0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hc2, add_zero]
  have hprod :
      (∏ p ∈ c.primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
        ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : p ≠ 2 := fun h => h2nc (h ▸ hp)
    rw [Nat.factorization_mul hpow0 hc0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hp2, zero_add]
  rw [hpf, Finset.prod_insert h2nc, hf2, hprod, add_comm 1 (2 ^ a)]

private lemma three_budget {a c v : ℕ} {S : Finset ℕ}
    (ha : Odd a) (hc : c ≠ 0) (hv : v ≠ 0) (hSp : ∀ p ∈ S, p.Prime)
    (hbal : ((2 ^ a + 1) * v) * (∏ p ∈ S, (1 + p)) =
      (2 ^ (a + 1) * c) * (∏ p ∈ S, p)) :
    a.factorization 3 + 1 + v.factorization 3 +
        (S.filter (fun q => q % 3 = 2)).card ≤
      c.factorization 3 + (if 3 ∈ S then 1 else 0) := by
  have hp3 : Nat.Prime 3 := by decide
  have hP0 : (2 : ℕ) ^ a + 1 ≠ 0 := Nat.succ_ne_zero _
  have hP : a.factorization 3 + 1 ≤ ((2 : ℕ) ^ a + 1).factorization 3 :=
    (hp3.pow_dvd_iff_le_factorization hP0).mp (three_part_dvd ha)
  have hshift_ne : ∀ p ∈ S, 1 + p ≠ 0 := by
    intro p _
    exact Nat.ne_of_gt (Nat.zero_lt_succ p) ∘ (by
      intro h
      simpa only [Nat.add_comm 1 p] using h)
  have hshift0 : (∏ p ∈ S, (1 + p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hshift_ne
  have hshift :
      (S.filter (fun q => q % 3 = 2)).card ≤
        (∏ p ∈ S, (1 + p)).factorization 3 := by
    rw [Nat.factorization_prod hshift_ne, Finsupp.finsetSum_apply]
    calc
      _ = ∑ p ∈ S, (if p % 3 = 2 then 1 else 0) := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p hpS
        split_ifs with hp
        · apply hp3.factorization_pos_of_dvd (hshift_ne p hpS)
          apply Nat.dvd_of_mod_eq_zero
          rw [Nat.add_mod, hp] <;> decide
        · exact Nat.zero_le _
  have hS0 : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hSp p hp).ne_zero)
  have hSf : (∏ p ∈ S, p).factorization 3 = if 3 ∈ S then 1 else 0 := by
    rw [Nat.factorization_prod (fun p hp => (hSp p hp).ne_zero), Finsupp.finsetSum_apply]
    split_ifs with h3S
    · rw [Finset.sum_eq_single 3]
      · exact hp3.factorization_self
      · intro p hp hne
        rw [(hSp p hp).factorization, Finsupp.single_eq_of_ne (Ne.symm hne)]
      · exact fun h => (h h3S).elim
    · apply Finset.sum_eq_zero
      intro p hp
      have hne : 3 ≠ p := fun h => h3S (h.symm ▸ hp)
      rw [(hSp p hp).factorization, Finsupp.single_eq_of_ne hne]
  have h20 : (2 : ℕ) ^ (a + 1) ≠ 0 := pow_ne_zero _ (by decide)
  have h2f : ((2 : ℕ) ^ (a + 1)).factorization 3 = 0 := by
    rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne (by decide : 3 ≠ 2)]
  have hfac := congrArg (fun n : ℕ => n.factorization 3) hbal
  change (((2 ^ a + 1) * v) * (∏ p ∈ S, (1 + p))).factorization 3 =
    ((2 ^ (a + 1) * c) * (∏ p ∈ S, p)).factorization 3 at hfac
  rw [Nat.factorization_mul (mul_ne_zero hP0 hv) hshift0, Finsupp.add_apply,
    Nat.factorization_mul hP0 hv, Finsupp.add_apply,
    Nat.factorization_mul (mul_ne_zero h20 hc) hS0, Finsupp.add_apply,
    Nat.factorization_mul h20 hc, Finsupp.add_apply, h2f, zero_add, hSf] at hfac
  omega

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → (¬ 3 ∣ c) →
    ∃ B : ℕ, ∀ (a d : ℕ) (S T : Finset ℕ),
      let v := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
      Odd a → 5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 ((2 ^ a + 1) * v) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ c) →
      T ⊆ S → d ∣ c → 2 ^ a + 1 = d * (∏ p ∈ T, p) →
      3 ∈ T → (¬ 3 ∣ a) → v.factorization 3 = 0 →
      (∀ q ∈ S, q % 3 ≠ 2) →
      (d * v) * (∏ p ∈ S, (1 + p)) = (2 ^ (a + 1) * c) * (∏ p ∈ S \ T, p) →
      Nat.gcd (2 ^ a + 1) (∏ q ∈ S, ordCompl[2] (1 + q)) ≤ Nat.sqrt c →
      (T.filter (fun p => B < p)).card ≤ 1

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → 3 ∣ c →
    ∃ B : ℕ, ∀ (a d : ℕ) (S T : Finset ℕ),
      let v := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
      Odd a → 5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 ((2 ^ a + 1) * v) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ c) →
      T ⊆ S → d ∣ c → 2 ^ a + 1 = d * (∏ p ∈ T, p) →
      3 ^ (a.factorization 3 + 1) ∣ d →
      a.factorization 3 + 1 + v.factorization 3 +
        (S.filter (fun q => q % 3 = 2)).card ≤ c.factorization 3 →
      (d * v) * (∏ p ∈ S, (1 + p)) = (2 ^ (a + 1) * c) * (∏ p ∈ S \ T, p) →
      Nat.gcd (2 ^ a + 1) (∏ q ∈ S, ordCompl[2] (1 + q)) ≤ Nat.sqrt c →
      (T.filter (fun p => B < p)).card ≤ 1

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R1_H2_R1.H1 := by
  classical
  intro h1 h2 c hc hcPower
  let B : ℕ := if h : 3 ∣ c then (h2 c hc hcPower h).choose
    else (h1 c hc hcPower h).choose
  refine ⟨max c B, ?_⟩
  intro a S
  let b := 2 ^ a * c
  let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  change Odd a → 5 ≤ a → 3 ∣ 2 ^ a + 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    Nat.gcd (2 ^ a + 1) (∏ q ∈ S, ordCompl[2] (1 + q)) ≤ Nat.sqrt c →
    (∀ p ∈ (2 ^ a + 1).primeFactors, c < p →
      p ∈ S ∧ ¬ p ^ 2 ∣ 2 ^ a + 1 ∧ ∀ q ∈ S, ¬ p ∣ 1 + q) →
    ((2 ^ a + 1).primeFactors.filter (fun p => max c B < p)).card ≤ 1
  intro ha ha5 h3 hS4 hSI hSp hbal hgcd _
  let P : ℕ := 2 ^ a + 1
  let v := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  have ha0 : 0 < a := by omega
  have hv0 : v ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p _
    rw [Nat.add_comm]
    exact Nat.succ_ne_zero _
  have hSI' : S ⊆ Finset.Icc 3 (P * v) := by
    simpa only [u, b, P, v, unitary_split hc ha0] using hSI
  have hSp' : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ c := by
    intro p hp
    exact ⟨(hSp p hp).1, fun hd => (hSp p hp).2 (dvd_mul_of_dvd_right hd (2 ^ a))⟩
  have hbal' : (P * v) * (∏ p ∈ S, (1 + p)) =
      (2 ^ (a + 1) * c) * (∏ p ∈ S, p) := by
    calc
      _ = (2 * b) * (∏ p ∈ S, p) := by
        simpa only [u, b, P, v, unitary_split hc ha0] using hbal
      _ = _ := by
        dsimp only [b]
        rw [pow_succ] <;> ac_rfl
  have hP2 : ¬ 2 ∣ P := by
    intro hd
    exact Nat.prime_two.not_dvd_one
      ((Nat.dvd_add_right (dvd_pow_self 2 ha0.ne')).mp hd)
  have hcop : Nat.Coprime P (2 ^ (a + 1)) :=
    (coprime_of_prime_not_dvd Nat.prime_two hP2).pow_right _
  have hPd : P ∣ c * (∏ p ∈ S, p) := by
    apply remove_coprime_factor hcop
    rw [← mul_assoc, ← hbal']
    exact dvd_mul_of_dvd_left (dvd_mul_right P v) _
  obtain ⟨d, T, hTS, hdc, he⟩ :=
    split_prime_product S P (fun p hp => (hSp' p hp).1) hPd
  have hTp : ∀ p ∈ T, p.Prime := fun p hp => (hSp' p (hTS hp)).1
  have hT0 : (∏ p ∈ T, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hTp p hp).ne_zero)
  have hprod : (∏ p ∈ S \ T, p) * (∏ p ∈ T, p) = ∏ p ∈ S, p :=
    Finset.prod_sdiff hTS
  have hcancel : (d * v) * (∏ p ∈ S, (1 + p)) =
      (2 ^ (a + 1) * c) * (∏ p ∈ S \ T, p) := by
    apply mul_left_cancel₀ hT0
    calc
      _ = (P * v) * (∏ p ∈ S, (1 + p)) := by rw [he] <;> ac_rfl
      _ = (2 ^ (a + 1) * c) * (∏ p ∈ S, p) := hbal'
      _ = _ := by rw [← hprod] <;> ac_rfl
  have hbudget := three_budget ha hc.pos.ne' hv0
    (fun p hp => (hSp' p hp).1) hbal'
  have hp3 : Nat.Prime 3 := by decide
  have htail : (T.filter (fun p => B < p)).card ≤ 1 := by
    by_cases hc3 : 3 ∣ c
    · have h3S : 3 ∉ S := fun h => (hSp' 3 h).2 hc3
      have h3T : ¬ 3 ∣ ∏ p ∈ T, p :=
        fun hd => h3S (hTS (mem_of_prime_dvd_prod hp3 T hTp hd))
      have hpowCop : Nat.Coprime (3 ^ (a.factorization 3 + 1)) (∏ p ∈ T, p) :=
        ((coprime_of_prime_not_dvd hp3 h3T).pow_right _).symm
      have h3d : 3 ^ (a.factorization 3 + 1) ∣ d := by
        have hd := three_part_dvd ha
        change 3 ^ (a.factorization 3 + 1) ∣ P at hd
        rw [he, mul_comm d] at hd
        exact remove_coprime_factor hpowCop hd
      rw [if_neg h3S, add_zero] at hbudget
      simpa only [B, dif_pos hc3] using
        (h2 c hc hcPower hc3).choose_spec a d S T ha ha5 hS4 hSI' hSp'
          hTS hdc he h3d hbudget hcancel hgcd
    · have hcf : c.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd hc3
      have h3S : 3 ∈ S := by
        by_contra h
        rw [hcf, if_neg h] at hbudget
        omega
      rw [hcf, if_pos h3S] at hbudget
      have h3a : ¬ 3 ∣ a := by
        intro hd
        have h := hp3.factorization_pos_of_dvd ha0.ne' hd
        omega
      have hvf : v.factorization 3 = 0 := by omega
      have hmod : ∀ q ∈ S, q % 3 ≠ 2 := by
        intro q hq hm
        have hpos : 0 < (S.filter (fun p => p % 3 = 2)).card :=
          Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hm⟩⟩
        omega
      have h3prod : 3 ∣ d * (∏ p ∈ T, p) := by
        rw [← he]
        exact h3
      have h3T : 3 ∈ T := by
        rcases hp3.dvd_mul.mp h3prod with hd | ht
        · exact (hc3 (hd.trans hdc)).elim
        · exact mem_of_prime_dvd_prod hp3 T hTp ht
      simpa only [B, dif_neg hc3] using
        (h1 c hc hcPower hc3).choose_spec a d S T ha ha5 hS4 hSI' hSp'
          hTS hdc he h3T h3a hvf hmod hcancel hgcd
  have hsub : (P.primeFactors.filter (fun p => max c B < p)) ⊆
      T.filter (fun p => B < p) := by
    intro p hp
    obtain ⟨hpf, hlt⟩ := Finset.mem_filter.mp hp
    have hpd : p ∣ d * (∏ q ∈ T, q) := by
      rw [← he]
      exact Nat.dvd_of_mem_primeFactors hpf
    have hp' := Nat.prime_of_mem_primeFactors hpf
    rcases hp'.dvd_mul.mp hpd with hd | ht
    · exact (Nat.not_dvd_of_pos_of_lt hc.pos
        (lt_of_le_of_lt (le_max_left c B) hlt) (hd.trans hdc)).elim
    · exact Finset.mem_filter.mpr
        ⟨mem_of_prime_dvd_prod hp' T hTp ht, lt_of_le_of_lt (le_max_right c B) hlt⟩
  exact (Finset.card_le_card hsub).trans htail

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R1_H2_R1_H1_R1
