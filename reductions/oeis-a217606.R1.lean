import OMAStatements.S_oeis_a217606

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private lemma getLastD_append_singleton (l : List ℕ) (x d : ℕ) :
    (l ++ [x]).getLastD d = x := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b tl' => exact ih

private lemma a_zero : OMA.S_oeis_a217606.a 0 = 13 := rfl

private lemma a_succ (n : ℕ) :
    OMA.S_oeis_a217606.a (n + 1) =
      sInf {p : ℕ | p.Prime ∧ 3 < p ∧ p ∉ OMA.S_oeis_a217606.terms n ∧
        ((p + OMA.S_oeis_a217606.a n) / 2).Prime} := by
  unfold OMA.S_oeis_a217606.a
  rw [OMA.S_oeis_a217606.terms, getLastD_append_singleton]

private lemma terms_succ_eq (n : ℕ) :
    OMA.S_oeis_a217606.terms (n + 1) =
      OMA.S_oeis_a217606.terms n ++ [OMA.S_oeis_a217606.a (n + 1)] := by
  rw [a_succ, OMA.S_oeis_a217606.terms]
  rfl

private lemma mem_terms_iff (n x : ℕ) :
    x ∈ OMA.S_oeis_a217606.terms n ↔ ∃ k ≤ n, OMA.S_oeis_a217606.a k = x := by
  induction n with
  | zero =>
    simp only [OMA.S_oeis_a217606.terms, List.mem_singleton, Nat.le_zero, exists_eq_left]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  | succ n ih =>
    rw [terms_succ_eq, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨k, hkn, hk⟩ | rfl)
      · exact ⟨k, by omega, hk⟩
      · exact ⟨n + 1, le_refl _, rfl⟩
    · rintro ⟨k, hkn1, hk⟩
      rcases eq_or_lt_of_le hkn1 with rfl | hlt
      · exact Or.inr hk.symm
      · exact Or.inl ⟨k, by omega, hk⟩

private lemma prime_gt_three_mod_twelve {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
  have hp2 : ¬ 2 ∣ p := fun h2 => by
    rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
  have hp3' : ¬ 3 ∣ p := fun h3 => by
    rcases hp.eq_one_or_self_of_dvd 3 h3 with h | h <;> omega
  omega

private lemma not_prime_of_dvd_gt {m d : ℕ} (hd : d ∣ m) (hd1 : 1 < d) (hdm : d < m) :
    ¬ m.Prime := by
  intro hm
  rcases hm.eq_one_or_self_of_dvd d hd with h | h <;> omega

private lemma mod_twelve_lock {p q : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (_hq : q.Prime) (hq3 : 3 < q) (hq1 : q % 12 = 1)
    (hmid : ((p + q) / 2).Prime) :
    p % 12 = 1 := by
  have hq13 : 13 ≤ q := by omega
  rcases prime_gt_three_mod_twelve hp hp3 with h1 | h5 | h7 | h11
  · exact h1
  · exfalso
    have hdvd : 3 ∣ (p + q) / 2 := ⟨2 * (p / 12 + q / 12) + 1, by omega⟩
    exact not_prime_of_dvd_gt hdvd (by omega) (by omega) hmid
  · exfalso
    have hdvd : 2 ∣ (p + q) / 2 := ⟨3 * (p / 12 + q / 12) + 2, by omega⟩
    exact not_prime_of_dvd_gt hdvd (by omega) (by omega) hmid
  · exfalso
    have hdvd : 2 ∣ (p + q) / 2 := ⟨3 * (p / 12 + q / 12) + 3, by omega⟩
    exact not_prime_of_dvd_gt hdvd (by omega) (by omega) hmid

private lemma mod_twelve_trap {p q : ℕ} (_hp : p.Prime) (hp3 : 3 < p)
    (hq_bad : q = 0 ∨ (q.Prime ∧ 3 < q ∧ q % 12 ≠ 1))
    (hmid : ((p + q) / 2).Prime) :
    p % 12 ≠ 1 := by
  intro hp1
  have hp13 : 13 ≤ p := by omega
  rcases hq_bad with rfl | ⟨hq, hq3, hq_ne1⟩
  · have hdvd : 2 ∣ (p + 0) / 2 := ⟨3 * (p / 12), by omega⟩
    exact not_prime_of_dvd_gt hdvd (by omega) (by omega) hmid
  · rcases prime_gt_three_mod_twelve hq hq3 with h1 | h5 | h7 | h11
    · exact hq_ne1 h1
    · have hdvd : 3 ∣ (p + q) / 2 := ⟨2 * (p / 12 + q / 12) + 1, by omega⟩
      exact not_prime_of_dvd_gt hdvd (by omega) (by omega) hmid
    · have hdvd : 2 ∣ (p + q) / 2 := ⟨3 * (p / 12 + q / 12) + 2, by omega⟩
      exact not_prime_of_dvd_gt hdvd (by omega) (by omega) hmid
    · have hdvd : 2 ∣ (p + q) / 2 := ⟨3 * (p / 12 + q / 12) + 3, by omega⟩
      exact not_prime_of_dvd_gt hdvd (by omega) (by omega) hmid

private lemma a_step_dichotomy (n : ℕ) :
    OMA.S_oeis_a217606.a (n + 1) = 0 ∨
      ((OMA.S_oeis_a217606.a (n + 1)).Prime ∧
        3 < OMA.S_oeis_a217606.a (n + 1) ∧
        OMA.S_oeis_a217606.a (n + 1) ∉ OMA.S_oeis_a217606.terms n ∧
        ((OMA.S_oeis_a217606.a (n + 1) + OMA.S_oeis_a217606.a n) / 2).Prime) := by
  set S := {p : ℕ | p.Prime ∧ 3 < p ∧ p ∉ OMA.S_oeis_a217606.terms n ∧
    ((p + OMA.S_oeis_a217606.a n) / 2).Prime} with hS_def
  by_cases hne : S.Nonempty
  · right
    have hmem : sInf S ∈ S := Nat.sInf_mem hne
    have ha_eq : OMA.S_oeis_a217606.a (n + 1) = sInf S := by
      rw [a_succ, ← hS_def]
    rw [ha_eq]
    exact hmem
  · left
    have hemp : S = ∅ := by
      ext p
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hp
      exact hne ⟨p, hp⟩
    rw [a_succ, ← hS_def, hemp, Nat.sInf_empty]

private lemma a_good_or_bad (n : ℕ) :
    ((OMA.S_oeis_a217606.a n).Prime ∧ 3 < OMA.S_oeis_a217606.a n) ∨
      OMA.S_oeis_a217606.a n = 0 := by
  rcases n with _ | m
  · left
    rw [a_zero]
    exact ⟨by norm_num, by omega⟩
  · rcases a_step_dichotomy m with h0 | ⟨hp, hp3, _, _⟩
    · exact Or.inr h0
    · exact Or.inl ⟨hp, hp3⟩

private lemma trap_persists {m₀ : ℕ}
    (hbad0 : OMA.S_oeis_a217606.a m₀ = 0 ∨
      ((OMA.S_oeis_a217606.a m₀).Prime ∧ 3 < OMA.S_oeis_a217606.a m₀ ∧
        OMA.S_oeis_a217606.a m₀ % 12 ≠ 1)) :
    ∀ k : ℕ, m₀ ≤ k →
      OMA.S_oeis_a217606.a k = 0 ∨
        ((OMA.S_oeis_a217606.a k).Prime ∧ 3 < OMA.S_oeis_a217606.a k ∧
          OMA.S_oeis_a217606.a k % 12 ≠ 1) := by
  intro k hmk
  obtain ⟨d, rfl⟩ : ∃ d, k = m₀ + d := ⟨k - m₀, by omega⟩
  induction d with
  | zero => simpa using hbad0
  | succ d ih =>
    have ihd := ih (by omega)
    have hstep := a_step_dichotomy (m₀ + d)
    have heq : m₀ + (d + 1) = (m₀ + d) + 1 := by omega
    rw [heq]
    rcases hstep with h0 | ⟨hp, hp3, _, hmid⟩
    · exact Or.inl h0
    · exact Or.inr ⟨hp, hp3, mod_twelve_trap hp hp3 ihd hmid⟩

private lemma all_prime_and_mod_twelve_of_all_prime
    (hall : ∀ n : ℕ, (OMA.S_oeis_a217606.a n).Prime) :
    ∀ n : ℕ, 3 < OMA.S_oeis_a217606.a n ∧ OMA.S_oeis_a217606.a n % 12 = 1 := by
  intro n
  induction n with
  | zero =>
    rw [a_zero]
    exact ⟨by omega, by omega⟩
  | succ n ih =>
    rcases a_step_dichotomy n with h0 | ⟨hp, hp3, _, hmid⟩
    · exfalso
      have hp1 := hall (n + 1)
      rw [h0] at hp1
      exact Nat.not_prime_zero hp1
    · exact ⟨hp3, mod_twelve_lock hp hp3 (hall n) ih.1 ih.2 hmid⟩

private lemma injective_a_of_all_prime
    (hall : ∀ n : ℕ, (OMA.S_oeis_a217606.a n).Prime) :
    Function.Injective OMA.S_oeis_a217606.a := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · rcases eq_or_lt_of_le (Nat.le_of_not_lt hlt) with rfl | hji
    · rfl
    · exact (this hij.symm hji).symm
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rcases a_step_dichotomy m with h0 | ⟨_, _, hnot_mem, _⟩
  · exfalso
    have hp := hall (m + 1)
    rw [h0] at hp
    exact Nat.not_prime_zero hp
  · exfalso
    apply hnot_mem
    rw [mem_terms_iff]
    exact ⟨i, by omega, hij⟩

private def isSmallPrimeBool (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ (n = 2 ∨ n % 2 ≠ 0) ∧ (n = 3 ∨ n % 3 ≠ 0) ∧ (n = 5 ∨ n % 5 ≠ 0) ∧
    (n = 7 ∨ n % 7 ≠ 0) ∧ (n = 11 ∨ n % 11 ≠ 0) ∧ (n = 13 ∨ n % 13 ≠ 0))

private lemma isSmallPrimeBool_eq_true_iff {n : ℕ} (hn : n < 289) :
    isSmallPrimeBool n = true ↔ n.Prime := by
  simp only [isSmallPrimeBool, decide_eq_true_eq]
  constructor
  · rintro ⟨h2, hd2, hd3, hd5, hd7, hd11, hd13⟩
    by_contra hnp
    set q := n.minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_two : 2 ≤ q := hq_prime.two_le
    obtain ⟨m, hm_eq⟩ : q ∣ n := Nat.minFac_dvd n
    have hm_gt1 : 1 < m := by
      rcases m with _ | _ | m'
      · omega
      · have hn_eq : n = q := by omega
        exact False.elim (hnp (hn_eq ▸ hq_prime))
      · omega
    have hmf_m_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_m_dvd_n : m.minFac ∣ n := by
      rw [hm_eq]
      exact dvd_mul_of_dvd_right (Nat.minFac_dvd m) q
    have hq_le_mf : q ≤ m.minFac := Nat.minFac_le_of_dvd hmf_m_prime.two_le hmf_m_dvd_n
    have hmf_le_m : m.minFac ≤ m := Nat.minFac_le (by omega)
    have hq_lt_17 : q < 17 := by nlinarith
    have hq2 : q = 2 ∨ q % 2 ≠ 0 := by
      by_cases h : q % 2 = 0
      · rcases hq_prime.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h1 | hself
        · omega
        · exact Or.inl hself.symm
      · exact Or.inr h
    have hq3 : q = 3 ∨ q % 3 ≠ 0 := by
      by_cases h : q % 3 = 0
      · rcases hq_prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | hself
        · omega
        · exact Or.inl hself.symm
      · exact Or.inr h
    have hq_cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by omega
    have hmod0 : n % q = 0 := Nat.mod_eq_zero_of_dvd ⟨m, hm_eq⟩
    rcases hq_cases with hq | hq | hq | hq | hq | hq
    · rw [hq] at hmod0 hq_prime
      exact hd2.elim (fun h => hnp (h ▸ hq_prime)) (fun hc => hc hmod0)
    · rw [hq] at hmod0 hq_prime
      exact hd3.elim (fun h => hnp (h ▸ hq_prime)) (fun hc => hc hmod0)
    · rw [hq] at hmod0 hq_prime
      exact hd5.elim (fun h => hnp (h ▸ hq_prime)) (fun hc => hc hmod0)
    · rw [hq] at hmod0 hq_prime
      exact hd7.elim (fun h => hnp (h ▸ hq_prime)) (fun hc => hc hmod0)
    · rw [hq] at hmod0 hq_prime
      exact hd11.elim (fun h => hnp (h ▸ hq_prime)) (fun hc => hc hmod0)
    · rw [hq] at hmod0 hq_prime
      exact hd13.elim (fun h => hnp (h ▸ hq_prime)) (fun hc => hc hmod0)
  · intro hp
    have check_d : ∀ d : ℕ, 1 < d → n = d ∨ n % d ≠ 0 := by
      intro d hd1
      by_cases h : n % d = 0
      · rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h) with h1 | hself
        · omega
        · exact Or.inl hself.symm
      · exact Or.inr h
    exact ⟨hp.two_le, check_d 2 (by omega), check_d 3 (by omega), check_d 5 (by omega),
      check_d 7 (by omega), check_d 11 (by omega), check_d 13 (by omega)⟩

private lemma sInf_step_eq {n q r : ℕ} {l : List ℕ}
    (ht : OMA.S_oeis_a217606.terms n = l)
    (hq_eq : l.getLastD 0 = q)
    (hq_prime : q.Prime) (hq3 : 3 < q) (hq1 : q % 12 = 1)
    (hr_prime : r.Prime) (hr3 : 3 < r) (hr_lt : r < 289) (hmid_lt : (r + q) / 2 < 289)
    (hr_not_mem : r ∉ l)
    (hr_mid : ((r + q) / 2).Prime)
    (hmin : ∀ k ∈ List.range ((r - 1) / 12 + 1),
      ¬ (1 ≤ k ∧ 12 * k + 1 < r ∧ (12 * k + 1) ∉ l ∧
        isSmallPrimeBool (12 * k + 1) = true ∧
        isSmallPrimeBool ((12 * k + 1 + q) / 2) = true)) :
    OMA.S_oeis_a217606.terms (n + 1) = l ++ [r] := by
  rw [terms_succ_eq, a_succ, ht]
  have han : OMA.S_oeis_a217606.a n = q := by
    unfold OMA.S_oeis_a217606.a
    rw [ht, hq_eq]
  rw [han]
  congr 2
  set S := {p : ℕ | p.Prime ∧ 3 < p ∧ p ∉ l ∧ ((p + q) / 2).Prime}
  have hrS : r ∈ S := ⟨hr_prime, hr3, hr_not_mem, hr_mid⟩
  have hle : sInf S ≤ r := Nat.sInf_le hrS
  have hmem : sInf S ∈ S := Nat.sInf_mem ⟨r, hrS⟩
  by_contra hne
  have hlt : sInf S < r := by omega
  rcases hmem with ⟨hp1, hp3, hp_not, hpmid⟩
  have hp12 : sInf S % 12 = 1 := mod_twelve_lock hp1 hp3 hq_prime hq3 hq1 hpmid
  set k := sInf S / 12
  have hk_eq : 12 * k + 1 = sInf S := by omega
  have hk_mem : k ∈ List.range ((r - 1) / 12 + 1) := by
    rw [List.mem_range]
    omega
  apply hmin k hk_mem
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · rwa [hk_eq]
  · rw [hk_eq, isSmallPrimeBool_eq_true_iff (by omega)]
    exact hp1
  · rw [hk_eq, isSmallPrimeBool_eq_true_iff (by omega)]
    exact hpmid

private lemma terms_six :
    OMA.S_oeis_a217606.terms 6 = [13, 61, 73, 181, 37, 97, 109] := by
  have t0 : OMA.S_oeis_a217606.terms 0 = [13] := rfl
  have t1 : OMA.S_oeis_a217606.terms 1 = [13, 61] :=
    sInf_step_eq (q := 13) t0 rfl (by norm_num) (by omega) (by omega)
      (by norm_num) (by omega) (by omega) (by omega) (by decide) (by norm_num) (by decide)
  have t2 : OMA.S_oeis_a217606.terms 2 = [13, 61, 73] :=
    sInf_step_eq (q := 61) t1 rfl (by norm_num) (by omega) (by omega)
      (by norm_num) (by omega) (by omega) (by omega) (by decide) (by norm_num) (by decide)
  have t3 : OMA.S_oeis_a217606.terms 3 = [13, 61, 73, 181] :=
    sInf_step_eq (q := 73) t2 rfl (by norm_num) (by omega) (by omega)
      (by norm_num) (by omega) (by omega) (by omega) (by decide) (by norm_num) (by decide)
  have t4 : OMA.S_oeis_a217606.terms 4 = [13, 61, 73, 181, 37] :=
    sInf_step_eq (q := 181) t3 rfl (by norm_num) (by omega) (by omega)
      (by norm_num) (by omega) (by omega) (by omega) (by decide) (by norm_num) (by decide)
  have t5 : OMA.S_oeis_a217606.terms 5 = [13, 61, 73, 181, 37, 97] :=
    sInf_step_eq (q := 37) t4 rfl (by norm_num) (by omega) (by omega)
      (by norm_num) (by omega) (by omega) (by omega) (by decide) (by norm_num) (by decide)
  exact sInf_step_eq (q := 97) t5 rfl (by norm_num) (by omega) (by omega)
    (by norm_num) (by omega) (by omega) (by omega) (by decide) (by norm_num) (by decide)

private lemma small_primes_in_terms_six_bool :
    ∀ k ∈ List.range 13, isSmallPrimeBool (12 * k + 1) = true →
      (12 * k + 1) ∈ ([13, 61, 73, 181, 37, 97, 109] : List ℕ) := by
  decide

private lemma exists_n_for_lt_157 {p : ℕ} (hp : p.Prime) (hp12 : p % 12 = 1) (hlt : p < 157) :
    ∃ n : ℕ, OMA.S_oeis_a217606.a n = p := by
  have hmem_list : p ∈ OMA.S_oeis_a217606.terms 6 := by
    rw [terms_six]
    set k := p / 12
    have hk_eq : 12 * k + 1 = p := by omega
    rw [← hk_eq]
    apply small_primes_in_terms_six_bool k (List.mem_range.mpr (by omega))
    rw [hk_eq, isSmallPrimeBool_eq_true_iff (by omega)]
    exact hp
  obtain ⟨k, _, hk⟩ := (mem_terms_iff 6 p).mp hmem_list
  exact ⟨k, hk⟩

private lemma main_from_hyps
    (h1 : ∀ k : ℕ, (OMA.S_oeis_a217606.a k).Prime)
    (h2 : (∀ k : ℕ, (OMA.S_oeis_a217606.a k).Prime) →
      ∀ p : ℕ, p.Prime → 157 ≤ p → p % 24 = 1 → ∃ n : ℕ, OMA.S_oeis_a217606.a n = p)
    (h3 : (∀ k : ℕ, (OMA.S_oeis_a217606.a k).Prime) →
      ∀ p : ℕ, p.Prime → 157 ≤ p → p % 24 = 13 → ∃ n : ℕ, OMA.S_oeis_a217606.a n = p) :
    type_of% @OMA.S_oeis_a217606.main := by
  intro p hp hp12
  by_cases hlt : p < 157
  · exact exists_n_for_lt_157 hp hp12 hlt
  · have hge : 157 ≤ p := by omega
    have hm24 : p % 24 = 1 ∨ p % 24 = 13 := by omega
    rcases hm24 with h24_1 | h24_13
    · exact h2 h1 p hp hge h24_1
    · exact h3 h1 p hp hge h24_13

namespace OMA.R_oeis_a217606_R1

/-- Global non-stalling of the prime-averaging chain: every term a(k) is prime. -/
def H1 : Prop :=
  ∀ k : ℕ, (OMA.S_oeis_a217606.a k).Prime

/-- Conditional surjectivity onto primes p ≥ 157 with p ≡ 1 (mod 24) given non-stalling. -/
def H2 : Prop :=
  (∀ k : ℕ, (OMA.S_oeis_a217606.a k).Prime) →
    ∀ p : ℕ, p.Prime → 157 ≤ p → p % 24 = 1 → ∃ n : ℕ, OMA.S_oeis_a217606.a n = p

/-- Conditional surjectivity onto primes p ≥ 157 with p ≡ 13 (mod 24) given non-stalling. -/
def H3 : Prop :=
  (∀ k : ℕ, (OMA.S_oeis_a217606.a k).Prime) →
    ∀ p : ℕ, p.Prime → 157 ≤ p → p % 24 = 13 → ∃ n : ℕ, OMA.S_oeis_a217606.a n = p

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a217606.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a217606.main) :
    H1 ∧ H2 ∧ H3 := by
  have _hinj := @injective_a_of_all_prime
  have _hmod12 := @all_prime_and_mod_twelve_of_all_prime
  refine ⟨?_, ?_, ?_⟩
  · intro m₀
    by_contra hnot_prime
    have ha0 : OMA.S_oeis_a217606.a m₀ = 0 := by
      rcases a_good_or_bad m₀ with ⟨hp, _⟩ | h0
      · exact False.elim (hnot_prime hp)
      · exact h0
    have htrap := trap_persists (m₀ := m₀) (Or.inl ha0)
    let B : ℕ := (OMA.S_oeis_a217606.terms m₀).foldr max 13
    have hle_B : ∀ x ∈ OMA.S_oeis_a217606.terms m₀, x ≤ B := by
      dsimp [B]
      induction (OMA.S_oeis_a217606.terms m₀) with
      | nil => simp
      | cons hd tl ih =>
        intro x hx
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hx with rfl | htl
        · exact le_max_left _ _
        · exact le_trans (ih x htl) (le_max_right _ _)
    obtain ⟨P, hPB, hP_prime, hP_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq B (q := 12) (a := 1) (by omega) (by decide)
    have hP12 : P % 12 = 1 := hP_mod
    obtain ⟨n, han⟩ := hmain P hP_prime hP12
    by_cases hnm : n ≤ m₀
    · have hmem : P ∈ OMA.S_oeis_a217606.terms m₀ :=
        (mem_terms_iff m₀ P).mpr ⟨n, hnm, han⟩
      have := hle_B P hmem
      omega
    · rcases htrap n (by omega) with hn0 | ⟨_, _, hne1⟩
      · rw [han] at hn0
        exact hP_prime.ne_zero hn0
      · rw [han] at hne1
        exact hne1 hP12
  · intro _ p hp _ hp24
    exact hmain p hp (by omega)
  · intro _ p hp _ hp24
    exact hmain p hp (by omega)

end OMA.R_oeis_a217606_R1
