import OMAReductions.R_oeis_a005479_R1_H2_R1

namespace OMA.R_oeis_a005479_R1_H2_R1_H2_R1

open OMA.S_oeis_a005479

private lemma lucas_0 : lucas 0 = 2 := rfl
private lemma lucas_1 : lucas 1 = 1 := rfl
private lemma lucas_2 : lucas 2 = 3 := rfl
private lemma lucas_4 : lucas 4 = 7 := rfl
private lemma lucas_8 : lucas 8 = 47 := rfl
private lemma lucas_16 : lucas 16 = 2207 := rfl
private lemma lucas_add_two (k : ℕ) : lucas (k + 2) = lucas (k + 1) + lucas k := rfl

private lemma lucas_pos (k : ℕ) : 0 < lucas k := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k ih0 ih1 =>
      rw [lucas_add_two]
      omega

private lemma lucas_lt_succ (k : ℕ) (hk : 1 ≤ k) : lucas k < lucas (k + 1) := by
  cases k with
  | zero => omega
  | succ k =>
      cases k with
      | zero => decide
      | succ k =>
          have hpos := lucas_pos (k + 1)
          change lucas (k + 2) < lucas (k + 3)
          rw [show k + 3 = (k + 1) + 2 by omega, lucas_add_two (k + 1), show k + 1 + 1 = k + 2 by omega]
          omega

private lemma lucas_strictMono_ge1 {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) : lucas m < lucas n := by
  induction hmn with
  | refl => exact lucas_lt_succ m hm
  | @step n hlt ih => exact lt_trans ih (lucas_lt_succ n (le_trans hm (le_of_lt hlt)))

private lemma lucas_le_mono_ge1 {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : lucas m ≤ lucas n := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (lucas_strictMono_ge1 hm hlt)

private lemma lucas_add_sub_int (b : ℕ) :
    ∀ a : ℕ, b ≤ a → (lucas (a + b) : ℤ) + (-1 : ℤ) ^ b * (lucas (a - b) : ℤ) = (lucas a : ℤ) * (lucas b : ℤ) := by
  induction b using Nat.twoStepInduction with
  | zero =>
      intro a _
      simp [lucas_0]
      ring
  | one =>
      intro a ha
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' ha
      rw [show c + 1 + 1 = c + 2 by omega, show c + 1 - 1 = c by omega, lucas_add_two, lucas_1]
      push_cast
      ring
  | more b ih0 ih1 =>
      intro a hba
      have h0 := ih0 a (by omega)
      have h1 := ih1 a (by omega)
      have heq0 : a - b = (a - (b + 2)) + 2 := by omega
      have heq1 : a - (b + 1) = (a - (b + 2)) + 1 := by omega
      rw [heq0, lucas_add_two] at h0
      rw [heq1, show a + (b + 1) = a + b + 1 by omega] at h1
      rw [show a + (b + 2) = (a + b) + 2 by omega, lucas_add_two, lucas_add_two]
      rw [show (-1 : ℤ) ^ (b + 2) = (-1 : ℤ) ^ b by rw [pow_add]; ring]
      rw [show (-1 : ℤ) ^ (b + 1) = -(-1 : ℤ) ^ b by rw [pow_succ]; ring] at h1
      push_cast at h0 h1 ⊢
      linarith

private lemma lucas_dvd_mul_odd (m t : ℕ) : lucas m ∣ lucas (m * (2 * t + 1)) := by
  rw [← Int.natCast_dvd_natCast]
  induction t with
  | zero => simp
  | succ t ih =>
      have hid := lucas_add_sub_int m (m * (2 * t + 2)) (by nlinarith)
      have hadd : m * (2 * t + 2) + m = m * (2 * (t + 1) + 1) := by ring
      have hsub : m * (2 * t + 2) - m = m * (2 * t + 1) := by
        calc
          m * (2 * t + 2) - m = m * (2 * t + 1) + m - m := by ring_nf
          _ = m * (2 * t + 1) := Nat.add_sub_cancel _ _
      rw [hadd, hsub] at hid
      have heq : (lucas (m * (2 * (t + 1) + 1)) : ℤ) =
          (lucas (m * (2 * t + 2)) : ℤ) * (lucas m : ℤ) - (-1 : ℤ) ^ m * (lucas (m * (2 * t + 1)) : ℤ) := by
        linarith
      rw [heq]
      exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right ih _)

private lemma not_prime_of_dvd_lt {n d : ℕ} (hd1 : 1 < d) (hdn : d < n) (hdvd : d ∣ n) : ¬ n.Prime := by
  intro hn
  rcases hn.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

private lemma lucas_two_mul_even (m : ℕ) (hm : 2 ∣ m) : lucas (2 * m) = lucas m ^ 2 - 2 := by
  have hid := lucas_add_sub_int m m le_rfl
  obtain ⟨k, rfl⟩ := hm
  have hm1 : (-1 : ℤ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  rw [show 2 * k + 2 * k = 2 * (2 * k) by omega, show 2 * k - 2 * k = 0 by omega, lucas_0, hm1] at hid
  rw [← sq] at hid
  norm_num at hid
  have hid2 : lucas (2 * (2 * k)) + 2 = lucas (2 * k) ^ 2 := by
    rw [← Int.ofNat_inj]
    push_cast
    exact hid
  omega

private lemma lucas_two_pow_eq (a : ℕ) (ha : 1 ≤ a) :
    lucas (2 ^ a) = Nat.iterate (fun x => x * x - 2) (a - 1) 3 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ha
  induction b with
  | zero => simp [lucas_2]
  | succ b ih =>
      have h1 : 1 ≤ b + 1 := by omega
      have ih' := ih h1
      have h2m : 2 ∣ 2 ^ (b + 1) := dvd_pow_self 2 (by omega)
      rw [show b + 1 + 1 = (b + 1) + 1 by omega, pow_succ', lucas_two_mul_even _ h2m, ih']
      simp only [Nat.add_sub_cancel, Function.iterate_succ_apply']
      ring

private lemma lucas_two_pow_ge_three (a : ℕ) (ha : 1 ≤ a) : 3 ≤ lucas (2 ^ a) := by
  have h2 : 2 ≤ 2 ^ a := Nat.le_self_pow (by omega) 2
  calc
    3 = lucas 2 := rfl
    _ ≤ lucas (2 ^ a) := lucas_le_mono_ge1 (by omega) h2

private lemma sq_sub_two_mod (x q : ℕ) (hx : 2 ≤ x) (hq : 2 ≤ q) :
    (x * x - 2) % q = ((x % q) * (x % q) + (q - 2)) % q := by
  have h2x : 2 ≤ x * x := by nlinarith
  have hcm : (((x * x - 2 : ℕ) : ZMod q)) = (((x % q) * (x % q) + (q - 2) : ℕ) : ZMod q) := by
    rw [Nat.cast_sub h2x]
    push_cast
    rw [Nat.cast_sub hq, ZMod.natCast_self]
    simp only [ZMod.natCast_mod]
    ring
  rw [ZMod.natCast_eq_natCast_iff] at hcm
  exact hcm

private lemma lucas_two_pow_mod_eq (q : ℕ) (hq : 2 ≤ q) (a : ℕ) (ha : 1 ≤ a) :
    lucas (2 ^ a) % q = Nat.iterate (fun x => (x * x + (q - 2)) % q) (a - 1) (3 % q) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ha
  induction b with
  | zero => simp [lucas_2]
  | succ b ih =>
      have h1 : 1 ≤ b + 1 := by omega
      have ih' := ih h1
      have h2m : 2 ∣ 2 ^ (b + 1) := dvd_pow_self 2 (by omega)
      have hx2 : 2 ≤ lucas (2 ^ (b + 1)) := le_trans (by omega) (lucas_two_pow_ge_three (b + 1) h1)
      rw [show b + 1 + 1 = (b + 1) + 1 by omega, pow_succ', lucas_two_mul_even _ h2m, sq]
      rw [sq_sub_two_mod _ q hx2 hq, ih']
      simp only [Nat.add_sub_cancel, Function.iterate_succ_apply']

private lemma not_prime_of_mod_iter (a q : ℕ) (ha : 1 ≤ a) (hq1 : 1 < q)
    (hql : q < lucas (2 ^ a))
    (hiter : Nat.iterate (fun x => (x * x + (q - 2)) % q) (a - 1) (3 % q) = 0) :
    ¬ (lucas (2 ^ a)).Prime := by
  have hdvd : q ∣ lucas (2 ^ a) := by
    rw [Nat.dvd_iff_mod_eq_zero, lucas_two_pow_mod_eq q (by omega) a ha]
    exact hiter
  exact not_prime_of_dvd_lt hq1 hql hdvd

private lemma flt_two_pow_sub_one (n : ℕ) (hn : n.Prime) (h2 : 2 < n) :
    ((2 : ZMod n) ^ (n - 1)) = 1 := by
  have : Fact n.Prime := ⟨hn⟩
  have hdvd : ¬ n ∣ 2 := fun h => by
    have := Nat.le_of_dvd (by decide) h
    omega
  have hne : (2 : ZMod n) ≠ 0 := by
    intro h
    have h0 : ((2 : ℕ) : ZMod n) = 0 := by simpa using h
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hdvd h0
  exact ZMod.pow_card_sub_one_eq_one hne

private lemma pow_iter_inv (m B : ℕ) :
    ∀ st : ℕ × ℕ × ℕ,
      let s := Nat.iterate (fun st : ℕ × ℕ × ℕ =>
        (if st.2.2 % 2 = 1 then (st.1 * st.2.1) % m else st.1,
         (st.2.1 * st.2.1) % m,
         st.2.2 / 2)) B st
      s.2.2 = st.2.2 / 2 ^ B ∧
      ((s.1 : ZMod m) * (s.2.1 : ZMod m) ^ s.2.2 = (st.1 : ZMod m) * (st.2.1 : ZMod m) ^ st.2.2) := by
  induction B with
  | zero =>
      intro st
      simp
  | succ B ih =>
      intro st
      simp only [Function.iterate_succ_apply]
      set step1 : ℕ × ℕ × ℕ :=
        (if st.2.2 % 2 = 1 then (st.1 * st.2.1) % m else st.1,
         (st.2.1 * st.2.1) % m,
         st.2.2 / 2)
      obtain ⟨hdiv, hmod⟩ := ih step1
      refine ⟨?_, ?_⟩
      · rw [hdiv, Nat.div_div_eq_div_mul, pow_succ']
      · rw [hmod]
        dsimp [step1]
        by_cases hodd : st.2.2 % 2 = 1
        · rw [if_pos hodd]
          have he : st.2.2 = 2 * (st.2.2 / 2) + 1 := by omega
          conv_rhs => rw [he]
          rw [pow_add, pow_one, pow_mul']
          simp only [Nat.cast_mul, ZMod.natCast_mod, sq]
          ring
        · rw [if_neg hodd]
          have he : st.2.2 = 2 * (st.2.2 / 2) := by omega
          conv_rhs => rw [he]
          rw [pow_mul']
          simp only [Nat.cast_mul, ZMod.natCast_mod, sq]
          ring

private lemma not_prime_of_fermat_iter (n B : ℕ) (hn2 : 2 < n) (hB : n - 1 < 2 ^ B)
    (hfail : (Nat.iterate (fun st : ℕ × ℕ × ℕ =>
      (if st.2.2 % 2 = 1 then (st.1 * st.2.1) % n else st.1,
       (st.2.1 * st.2.1) % n,
       st.2.2 / 2)) B (1, 2, n - 1)).1 % n ≠ 1) :
    ¬ n.Prime := by
  intro hn
  obtain ⟨hdiv, hmod⟩ := pow_iter_inv n B (1, 2, n - 1)
  have hz : (Nat.iterate (fun st : ℕ × ℕ × ℕ =>
      (if st.2.2 % 2 = 1 then (st.1 * st.2.1) % n else st.1,
       (st.2.1 * st.2.1) % n,
       st.2.2 / 2)) B (1, 2, n - 1)).2.2 = 0 := by
    rw [hdiv, Nat.div_eq_of_lt hB]
  rw [hz, pow_zero, mul_one] at hmod
  simp only [Nat.cast_one, Nat.cast_ofNat, one_mul] at hmod
  rw [flt_two_pow_sub_one n hn hn2] at hmod
  have hcm : ((Nat.iterate (fun st : ℕ × ℕ × ℕ =>
      (if st.2.2 % 2 = 1 then (st.1 * st.2.1) % n else st.1,
       (st.2.1 * st.2.1) % n,
       st.2.2 / 2)) B (1, 2, n - 1)).1 : ZMod n) = ((1 : ℕ) : ZMod n) := by
    simpa using hmod
  rw [ZMod.natCast_eq_natCast_iff] at hcm
  dsimp [Nat.ModEq] at hcm
  rw [Nat.mod_eq_of_lt (by omega : 1 < n)] at hcm
  exact hfail hcm

private lemma not_prime_l5 : ¬ (lucas (2 ^ 5)).Prime := by
  apply not_prime_of_mod_iter 5 1087 (by omega) (by decide)
  · rw [lucas_two_pow_eq 5 (by omega)]
    decide
  · decide

private lemma not_prime_l6 : ¬ (lucas (2 ^ 6)).Prime := by
  apply not_prime_of_mod_iter 6 127 (by omega) (by decide)
  · calc
      127 < 2207 := by decide
      _ = lucas (2 ^ 4) := by decide
      _ ≤ lucas (2 ^ 6) := lucas_le_mono_ge1 (by omega) (by decide)
  · decide

private lemma not_prime_l7 : ¬ (lucas (2 ^ 7)).Prime := by
  apply not_prime_of_mod_iter 7 119809 (by omega) (by decide)
  · calc
      119809 < lucas (2 ^ 5) := by rw [lucas_two_pow_eq 5 (by omega)]; decide
      _ ≤ lucas (2 ^ 7) := lucas_le_mono_ge1 (by omega) (by decide)
  · decide

private lemma not_prime_l8 : ¬ (lucas (2 ^ 8)).Prime := by
  apply not_prime_of_mod_iter 8 34303 (by omega) (by decide)
  · calc
      34303 < lucas (2 ^ 5) := by rw [lucas_two_pow_eq 5 (by omega)]; decide
      _ ≤ lucas (2 ^ 8) := lucas_le_mono_ge1 (by omega) (by decide)
  · decide

private lemma not_prime_l9 : ¬ (lucas (2 ^ 9)).Prime := by
  apply not_prime_of_mod_iter 9 21503 (by omega) (by decide)
  · calc
      21503 < lucas (2 ^ 5) := by rw [lucas_two_pow_eq 5 (by omega)]; decide
      _ ≤ lucas (2 ^ 9) := lucas_le_mono_ge1 (by omega) (by decide)
  · decide

private lemma not_prime_l12 : ¬ (lucas (2 ^ 12)).Prime := by
  apply not_prime_of_mod_iter 12 65241089 (by omega) (by decide)
  · calc
      65241089 < lucas (2 ^ 6) := by rw [lucas_two_pow_eq 6 (by omega)]; decide
      _ ≤ lucas (2 ^ 12) := lucas_le_mono_ge1 (by omega) (by decide)
  · decide

private lemma not_prime_l18 : ¬ (lucas (2 ^ 18)).Prime := by
  apply not_prime_of_mod_iter 18 524287 (by omega) (by decide)
  · calc
      524287 < lucas (2 ^ 5) := by rw [lucas_two_pow_eq 5 (by omega)]; decide
      _ ≤ lucas (2 ^ 18) := lucas_le_mono_ge1 (by omega) (by decide)
  · decide

private lemma not_prime_l30 : ¬ (lucas (2 ^ 30)).Prime := by
  apply not_prime_of_mod_iter 30 2147483647 (by omega) (by decide)
  · calc
      2147483647 < lucas (2 ^ 6) := by rw [lucas_two_pow_eq 6 (by omega)]; decide
      _ ≤ lucas (2 ^ 30) := lucas_le_mono_ge1 (by omega) (by decide)
  · decide

private lemma not_prime_l10 : ¬ (lucas (2 ^ 10)).Prime := by
  rw [lucas_two_pow_eq 10 (by omega)]
  apply not_prime_of_fermat_iter _ 720
  · decide
  · rw [show (720 : ℕ) = 180 * 4 by decide, pow_mul]
    decide
  · set_option maxRecDepth 8192 in decide

private lemma not_prime_l11 : ¬ (lucas (2 ^ 11)).Prime := by
  rw [lucas_two_pow_eq 11 (by omega)]
  apply not_prime_of_fermat_iter _ 1440
  · decide
  · rw [show (1440 : ℕ) = 180 * 8 by decide, pow_mul]
    decide
  · set_option maxRecDepth 8192 in decide

/-- Every Lucas prime with index `2 ^ a` and `13 ≤ a ≤ 17` is composite. -/
def H1 : Prop :=
  ∀ a : ℕ, 13 ≤ a → a ≤ 17 → ¬ (lucas (2 ^ a)).Prime

/-- Every Lucas prime with index `2 ^ a` and `19 ≤ a ≤ 29` is composite. -/
def H2 : Prop :=
  ∀ a : ℕ, 19 ≤ a → a ≤ 29 → ¬ (lucas (2 ^ a)).Prime

/-- Every Lucas prime with odd index exponent `a ≥ 31` (`k = 2 ^ a`) is composite. -/
def H3 : Prop :=
  ∀ a : ℕ, 31 ≤ a → a % 2 = 1 → ¬ (lucas (2 ^ a)).Prime

/-- Every Lucas prime with even index exponent `a ≥ 31` (`k = 2 ^ a`) is composite. -/
def H4 : Prop :=
  ∀ a : ℕ, 31 ≤ a → a % 2 = 0 → ¬ (lucas (2 ^ a)).Prime

section

private lemma lucas_prime_index_eq_two_pow {k : ℕ} (hk1 : 1 ≤ k) (hknp : ¬ k.Prime)
    (hkp : (lucas k).Prime) : ∃ a : ℕ, 2 ≤ a ∧ k = 2 ^ a := by
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk_eq : k = 1 := by omega
    subst hk_eq
    rw [lucas_1] at hkp
    exact Nat.not_prime_one hkp
  obtain ⟨a, b, hb_odd, hk_eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k ≠ 0)
  have hb_eq : b = 1 := by
    by_contra hb1
    have hb_ge3 : 3 ≤ b := by
      rcases hb_odd with ⟨t, rfl⟩
      omega
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · simp only [pow_zero, one_mul] at hk_eq
      set q := k.minFac
      have hq_prime : q.Prime := Nat.minFac_prime (by omega)
      have hq_dvd : q ∣ k := Nat.minFac_dvd k
      have hq_ne : q ≠ k := fun h => hknp (h ▸ hq_prime)
      have hq_odd : Odd q := by
        rw [hk_eq] at hq_dvd
        exact hb_odd.of_dvd_nat hq_dvd
      have hq_ge3 : 3 ≤ q := by
        rcases hq_odd with ⟨t, hqt⟩
        have := hq_prime.two_le
        omega
      rcases hq_odd with ⟨t, hqt⟩
      set m := k / q
      have hkm : k = m * q := (Nat.div_mul_cancel hq_dvd).symm
      have hm_ge2 : 2 ≤ m := by
        have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) hq_prime.pos
        by_contra hm_lt
        have hm1 : m = 1 := by omega
        rw [hm1, one_mul] at hkm
        exact hq_ne hkm.symm
      have hdvd : lucas m ∣ lucas k := by
        rw [hkm, hqt]
        exact lucas_dvd_mul_odd m t
      have hlt : lucas m < lucas k := by
        apply lucas_strictMono_ge1 (by omega)
        nlinarith
      have h1lt : 1 < lucas m := by
        have : 3 ≤ lucas m := lucas_le_mono_ge1 (by omega) hm_ge2
        omega
      exact not_prime_of_dvd_lt h1lt hlt hdvd hkp
    · set m := 2 ^ a
      have hm_ge2 : 2 ≤ m := Nat.le_self_pow (by omega) 2
      rcases hb_odd with ⟨t, hbt⟩
      have hdvd : lucas m ∣ lucas k := by
        rw [hk_eq, hbt]
        exact lucas_dvd_mul_odd m t
      have hlt : lucas m < lucas k := by
        apply lucas_strictMono_ge1 (by omega)
        rw [hk_eq]
        nlinarith
      have h1lt : 1 < lucas m := by
        have : 3 ≤ lucas m := lucas_le_mono_ge1 (by omega) hm_ge2
        omega
      exact not_prime_of_dvd_lt h1lt hlt hdvd hkp
  rw [hb_eq, mul_one] at hk_eq
  refine ⟨a, ?_, hk_eq⟩
  by_contra ha2
  have ha_cases : a = 0 ∨ a = 1 := by omega
  rcases ha_cases with rfl | rfl
  · simp at hk_eq; omega
  · simp at hk_eq
    subst hk_eq
    exact hknp Nat.prime_two

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a005479_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 p hp
  rcases hp with ⟨k, hk1, hknp, rfl, hkp⟩
  obtain ⟨a, ha2, rfl⟩ := lucas_prime_index_eq_two_pow hk1 hknp hkp
  rcases Nat.lt_trichotomy a 4 with ha4 | rfl | ha4
  · have : a = 2 ∨ a = 3 := by omega
    rcases this with rfl | rfl
    · simp [lucas_4]
    · simp [lucas_8]
  · simp [lucas_16]
  · by_cases ha5 : a = 5
    · subst ha5; exact absurd hkp not_prime_l5
    · by_cases ha6 : a = 6
      · subst ha6; exact absurd hkp not_prime_l6
      · by_cases ha7 : a = 7
        · subst ha7; exact absurd hkp not_prime_l7
        · by_cases ha8 : a = 8
          · subst ha8; exact absurd hkp not_prime_l8
          · by_cases ha9 : a = 9
            · subst ha9; exact absurd hkp not_prime_l9
            · by_cases ha10 : a = 10
              · subst ha10; exact absurd hkp not_prime_l10
              · by_cases ha11 : a = 11
                · subst ha11; exact absurd hkp not_prime_l11
                · by_cases ha12 : a = 12
                  · subst ha12; exact absurd hkp not_prime_l12
                  · by_cases ha17 : a ≤ 17
                    · exact absurd hkp (h1 a (by omega) ha17)
                    · by_cases ha18 : a = 18
                      · subst ha18; exact absurd hkp not_prime_l18
                      · by_cases ha29 : a ≤ 29
                        · exact absurd hkp (h2 a (by omega) ha29)
                        · by_cases ha30 : a = 30
                          · subst ha30; exact absurd hkp not_prime_l30
                          · rcases Nat.mod_two_eq_zero_or_one a with heven | hodd
                            · exact absurd hkp (h4 a (by omega) heven)
                            · exact absurd hkp (h3 a (by omega) hodd)

end

end OMA.R_oeis_a005479_R1_H2_R1_H2_R1
