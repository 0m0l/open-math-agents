import OMAStatements.S_oeis_a213187

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private lemma iterate_succ_def (f : ℕ → ℕ) (k x : ℕ) :
    f^[k + 1] x = f^[k] (f x) := rfl

private lemma p_zero : OMA.S_oeis_a213187.p 0 = 0 := by
  unfold OMA.S_oeis_a213187.p
  have hemp : {q : ℕ | 0 < q ∧ q.Prime ∧ (2 * (0 + 1) - q).Prime} = ∅ := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hq1, hq2⟩
    have h2 : 2 ≤ q := hq1.two_le
    have hsub : 2 * (0 + 1) - q = 0 := by omega
    rw [hsub] at hq2
    exact Nat.not_prime_zero hq2
  rw [hemp, Nat.sInf_empty]

private lemma a_zero : OMA.S_oeis_a213187.a 0 = 0 := by
  unfold OMA.S_oeis_a213187.a
  rw [p_zero]
  decide

private lemma iterate_fixed {x : ℕ} (hx : OMA.S_oeis_a213187.a x = x) (k : ℕ) :
    OMA.S_oeis_a213187.a^[k] x = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_def, hx, ih]

private lemma p_of_succ_prime {n : ℕ} (hp : (n + 1).Prime) :
    OMA.S_oeis_a213187.p n = n + 1 := by
  unfold OMA.S_oeis_a213187.p
  set S := {q : ℕ | n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime}
  have hmem : n + 1 ∈ S := by
    refine ⟨by omega, hp, ?_⟩
    have hsub : 2 * (n + 1) - (n + 1) = n + 1 := by omega
    rwa [hsub]
  have hle : sInf S ≤ n + 1 := Nat.sInf_le hmem
  have hsInf_mem : sInf S ∈ S := Nat.sInf_mem ⟨n + 1, hmem⟩
  have hgt : n < sInf S := hsInf_mem.1
  omega

private lemma p_eq_of_witness {n r : ℕ}
    (hnr : n < r) (hr1 : r.Prime) (hr2 : (2 * (n + 1) - r).Prime)
    (hmin : ∀ q : ℕ, n < q → q < r → ¬ (q.Prime ∧ (2 * (n + 1) - q).Prime)) :
    OMA.S_oeis_a213187.p n = r := by
  unfold OMA.S_oeis_a213187.p
  set S := {q : ℕ | n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime}
  have hrS : r ∈ S := ⟨hnr, hr1, hr2⟩
  have hle : sInf S ≤ r := Nat.sInf_le hrS
  have hmem : sInf S ∈ S := Nat.sInf_mem ⟨r, hrS⟩
  by_contra hne
  have hlt : sInf S < r := by omega
  exact hmin (sInf S) hmem.1 hlt ⟨hmem.2.1, hmem.2.2⟩

private lemma a_three : OMA.S_oeis_a213187.a 3 = 5 := by
  have hp : OMA.S_oeis_a213187.p 3 = 5 := by
    apply p_eq_of_witness (by omega) (by norm_num) (by norm_num)
    intro q hgt hlt
    have hq4 : q = 4 := by omega
    subst hq4
    rintro ⟨hq, _⟩
    exact (by norm_num : ¬ Nat.Prime 4) hq
  unfold OMA.S_oeis_a213187.a
  rw [hp]
  decide

private lemma a_four : OMA.S_oeis_a213187.a 4 = 5 := by
  have hp : OMA.S_oeis_a213187.p 4 = 5 := p_of_succ_prime (by norm_num)
  unfold OMA.S_oeis_a213187.a
  rw [hp]
  decide

private lemma a_five : OMA.S_oeis_a213187.a 5 = 4 := by
  have hp : OMA.S_oeis_a213187.p 5 = 7 := by
    apply p_eq_of_witness (by omega) (by norm_num) (by norm_num)
    intro q hgt hlt
    have hq6 : q = 6 := by omega
    subst hq6
    rintro ⟨hq, _⟩
    exact (by norm_num : ¬ Nat.Prime 6) hq
  unfold OMA.S_oeis_a213187.a
  rw [hp]
  decide

private lemma a_six : OMA.S_oeis_a213187.a 6 = 4 := by
  have hp : OMA.S_oeis_a213187.p 6 = 7 := p_of_succ_prime (by norm_num)
  unfold OMA.S_oeis_a213187.a
  rw [hp]
  decide

private lemma a_seven : OMA.S_oeis_a213187.a 7 = 6 := by
  have hp : OMA.S_oeis_a213187.p 7 = 11 := by
    apply p_eq_of_witness (by omega) (by norm_num) (by norm_num)
    intro q hgt hlt
    rcases (show q = 8 ∨ q = 9 ∨ q = 10 by omega) with rfl | rfl | rfl <;>
      · rintro ⟨hq, _⟩
        norm_num at hq
  unfold OMA.S_oeis_a213187.a
  rw [hp]
  decide

private lemma a_eight : OMA.S_oeis_a213187.a 8 = 6 := by
  have hp : OMA.S_oeis_a213187.p 8 = 11 := by
    apply p_eq_of_witness (by omega) (by norm_num) (by norm_num)
    intro q hgt hlt
    rcases (show q = 9 ∨ q = 10 by omega) with rfl | rfl <;>
      · rintro ⟨hq, _⟩
        norm_num at hq
  unfold OMA.S_oeis_a213187.a
  rw [hp]
  decide

private lemma a_ten : OMA.S_oeis_a213187.a 10 = 6 := by
  have hp : OMA.S_oeis_a213187.p 10 = 11 := p_of_succ_prime (by norm_num)
  unfold OMA.S_oeis_a213187.a
  rw [hp]
  decide

private lemma a_seventeen : OMA.S_oeis_a213187.a 17 = 10 := by
  have hp : OMA.S_oeis_a213187.p 17 = 19 := by
    apply p_eq_of_witness (by omega) (by norm_num) (by norm_num)
    intro q hgt hlt
    have hq18 : q = 18 := by omega
    subst hq18
    rintro ⟨hq, _⟩
    exact (by norm_num : ¬ Nat.Prime 18) hq
  unfold OMA.S_oeis_a213187.a
  rw [hp]
  decide

private lemma reaches_four_small {b : ℕ} (hb3 : 3 ≤ b) (hb8 : b ≤ 8) :
    ∃ k : ℕ, OMA.S_oeis_a213187.a^[k] b = 4 := by
  rcases (show b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, by rw [iterate_succ_def, a_three, iterate_succ_def, a_five]; rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, by rw [iterate_succ_def, a_five]; rfl⟩
  · exact ⟨1, by rw [iterate_succ_def, a_six]; rfl⟩
  · exact ⟨2, by rw [iterate_succ_def, a_seven, iterate_succ_def, a_six]; rfl⟩
  · exact ⟨2, by rw [iterate_succ_def, a_eight, iterate_succ_def, a_six]; rfl⟩

private lemma reaches_four_seventeen :
    ∃ k : ℕ, OMA.S_oeis_a213187.a^[k] 17 = 4 := by
  exact ⟨3, by
    rw [iterate_succ_def, a_seventeen, iterate_succ_def, a_ten, iterate_succ_def, a_six]
    rfl⟩

private lemma odd_prime_upper_bound {n q : ℕ}
    (hn2 : 2 ≤ n) (hnq : n < q) (hq1 : q.Prime) (hq2 : (2 * (n + 1) - q).Prime) :
    q % 2 = 1 ∧ q ≤ 2 * n - 1 := by
  have hq_odd : q % 2 = 1 := by
    by_contra hev
    have hdvd : 2 ∣ q := ⟨q / 2, by omega⟩
    rcases hq1.eq_one_or_self_of_dvd 2 hdvd with h1 | hself <;> omega
  have hrem_ge2 : 2 ≤ 2 * (n + 1) - q := hq2.two_le
  have hrem_ne2 : 2 * (n + 1) - q ≠ 2 := by omega
  omega

private lemma main_from_hyps
    (h1 : ∀ n : ℕ, 5 ≤ n → ∃ q : ℕ, n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime ∧
      (4 ∣ q + 1 → q < 2 * n - 1))
    (h2 : ∀ q : ℕ, q.Prime → 13 ≤ q → q % 4 = 1 → ∃ k : ℕ, OMA.S_oeis_a213187.a^[k] q = 4) :
    type_of% @OMA.S_oeis_a213187.main := by
  have _h17 := reaches_four_seventeen
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro hb3
    by_cases hb8 : b ≤ 8
    · exact reaches_four_small hb3 hb8
    · obtain ⟨q, hbq, hq1, hq2, hq_strict⟩ := h1 b (by omega)
      set S := {r : ℕ | b < r ∧ r.Prime ∧ (2 * (b + 1) - r).Prime}
      have hqS : q ∈ S := ⟨hbq, hq1, hq2⟩
      have hp_eq : OMA.S_oeis_a213187.p b = sInf S := rfl
      set q₀ := OMA.S_oeis_a213187.p b
      have hq₀S : q₀ ∈ S := by
        rw [hp_eq]
        exact Nat.sInf_mem ⟨q, hqS⟩
      have hq₀_le_q : q₀ ≤ q := by
        rw [hp_eq]
        exact Nat.sInf_le hqS
      rcases hq₀S with ⟨hbq₀, hq₀1, hq₀2⟩
      obtain ⟨hq_odd, hq_le⟩ := odd_prime_upper_bound (by omega) hbq hq1 hq2
      obtain ⟨hq₀_odd, _⟩ := odd_prime_upper_bound (by omega) hbq₀ hq₀1 hq₀2
      by_cases hdvd4 : 4 ∣ q₀ + 1
      · have hq₀_lt : q₀ < 2 * b - 1 := by
          rcases eq_or_lt_of_le hq₀_le_q with heq | hlt
          · rw [heq] at hdvd4 ⊢
            exact hq_strict hdvd4
          · omega
        have hab_eq : OMA.S_oeis_a213187.a b = (q₀ + 1) / 2 := by
          unfold OMA.S_oeis_a213187.a
          rw [if_pos hdvd4]
        have hab_lt : OMA.S_oeis_a213187.a b < b := by omega
        have hab_ge3 : 3 ≤ OMA.S_oeis_a213187.a b := by omega
        obtain ⟨k, hk⟩ := ih (OMA.S_oeis_a213187.a b) hab_lt hab_ge3
        exact ⟨k + 1, by rw [iterate_succ_def, hk]⟩
      · have hab_eq : OMA.S_oeis_a213187.a b = q₀ := by
          unfold OMA.S_oeis_a213187.a
          rw [if_neg hdvd4]
        have hq₀_mod4 : q₀ % 4 = 1 := by
          by_contra hm
          have hm3 : q₀ % 4 = 3 := by omega
          exact hdvd4 ⟨(q₀ + 1) / 4, by omega⟩
        have hq₀_ge13 : 13 ≤ q₀ := by omega
        obtain ⟨k, hk⟩ := h2 q₀ hq₀1 hq₀_ge13 hq₀_mod4
        exact ⟨k + 1, by rw [iterate_succ_def, hab_eq, hk]⟩

namespace OMA.R_oeis_a213187_R1

/-- Goldbach admissibility and non-fixed contraction for n ≥ 5: there exists a prime q > n with
2(n + 1) - q prime such that if 4 ∣ q + 1 then q < 2n - 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∃ q : ℕ, n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime ∧
    (4 ∣ q + 1 → q < 2 * n - 1)

/-- Convergence to 4 starting solely at primes q ≡ 1 (mod 4) with q ≥ 13. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 13 ≤ q → q % 4 = 1 → ∃ k : ℕ, OMA.S_oeis_a213187.a^[k] q = 4

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a213187.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a213187.main) :
    H1 ∧ H2 := by
  refine ⟨?_, ?_⟩
  · intro n hn5
    set S := {q : ℕ | n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime}
    have hne : S.Nonempty := by
      by_contra hnot
      have hemp : S = ∅ := by
        ext q
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hq
        exact hnot ⟨q, hq⟩
      have hp0 : OMA.S_oeis_a213187.p n = 0 := by
        change sInf S = 0
        rw [hemp, Nat.sInf_empty]
      have ha0 : OMA.S_oeis_a213187.a n = 0 := by
        unfold OMA.S_oeis_a213187.a
        rw [hp0]
        decide
      obtain ⟨k, hk⟩ := hmain n (by omega)
      rcases k with _ | k'
      · change n = 4 at hk
        omega
      · rw [iterate_succ_def, ha0, iterate_fixed a_zero] at hk
        omega
    set q₀ := OMA.S_oeis_a213187.p n
    have hq₀S : q₀ ∈ S := Nat.sInf_mem hne
    rcases hq₀S with ⟨hnq₀, hq₀1, hq₀2⟩
    obtain ⟨_, hq₀_le⟩ := odd_prime_upper_bound (by omega) hnq₀ hq₀1 hq₀2
    refine ⟨q₀, hnq₀, hq₀1, hq₀2, ?_⟩
    intro hdvd4
    rcases eq_or_lt_of_le hq₀_le with heq | hlt
    · exfalso
      have han : OMA.S_oeis_a213187.a n = n := by
        unfold OMA.S_oeis_a213187.a
        rw [if_pos hdvd4]
        omega
      obtain ⟨k, hk⟩ := hmain n (by omega)
      rw [iterate_fixed han] at hk
      omega
    · exact hlt
  · intro q _ hq13 _
    exact hmain q (by omega)

end OMA.R_oeis_a213187_R1
