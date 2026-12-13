/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Sudharsan Rajendiran (upstream commit b33985314adaae459b6d15ccbad5e24683a08cc9).
Proof from @LiJiaHua1024 (PR #185838, commit 3e26c091dd2c76b57389f76f34646d4ca2a667e9).
Source: https://github.com/lefttosolve2/open-math-agents/blob/3e26c091dd2c76b57389f76f34646d4ca2a667e9/proofs/oeis-a361825.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a361825

-- Credit: @LiJiaHua1024

namespace OMA.Proof_oeis_a361825

open OMA.S_oeis_a361825

lemma q0 {s : ℕ} (hs : 0 < s) : ∃ p, p.«Prime» ∧ ¬ p ∣ s := by
  obtain ⟨p, hp_le, hp_prime⟩ := Nat.exists_infinite_primes (s + 1)
  refine ⟨p, hp_prime, fun hdvd => ?_⟩
  have := Nat.le_of_dvd hs hdvd
  omega

lemma q1 {s : ℕ} (hs : 0 < s) :
    (leastNonDivPrime s).«Prime» ∧ ¬ (leastNonDivPrime s) ∣ s :=
  Nat.sInf_mem (q0 hs)

lemma q2 {s p : ℕ} (hp : p.«Prime») (hnd : ¬ p ∣ s) :
    leastNonDivPrime s ≤ p :=
  Nat.sInf_le ⟨hp, hnd⟩

lemma q3 {s q : ℕ} (hq : q.«Prime») (hlt : q < leastNonDivPrime s) :
    q ∣ s := by
  by_contra hnd
  exact not_le_of_gt hlt (q2 hq hnd)

lemma q4 {s : ℕ} (hs : s % 2 = 1) : leastNonDivPrime s = 2 := by
  have hs0 : 0 < s := by omega
  have hle : leastNonDivPrime s ≤ 2 := q2 Nat.«prime_two» (by omega)
  have hge : 2 ≤ leastNonDivPrime s := (q1 hs0).1.two_le
  omega

lemma q5 {s : ℕ} (hs : 0 < s) (h2 : 2 ∣ s) (h3 : ¬ 3 ∣ s) :
    leastNonDivPrime s = 3 := by
  have hle : leastNonDivPrime s ≤ 3 := q2 Nat.«prime_three» h3
  obtain ⟨hpr, hnd⟩ := q1 hs
  have hge : 2 ≤ leastNonDivPrime s := hpr.two_le
  have hne2 : leastNonDivPrime s ≠ 2 := fun h => hnd (h ▸ h2)
  omega

lemma q6 {s : ℕ} (hs : 0 < s) (h2 : 2 ∣ s) (h3 : 3 ∣ s) (h5 : ¬ 5 ∣ s) :
    leastNonDivPrime s = 5 := by
  have hle : leastNonDivPrime s ≤ 5 := q2 (by decide) h5
  obtain ⟨hpr, hnd⟩ := q1 hs
  have hge : 2 ≤ leastNonDivPrime s := hpr.two_le
  have hne2 : leastNonDivPrime s ≠ 2 := fun h => hnd (h ▸ h2)
  have hne3 : leastNonDivPrime s ≠ 3 := fun h => hnd (h ▸ h3)
  have hne4 : leastNonDivPrime s ≠ 4 := fun h => absurd (h ▸ hpr) (by decide)
  omega

lemma q7 {s : ℕ} (hs : 0 < s) (h30 : 30 ∣ s) :
    7 ≤ leastNonDivPrime s := by
  obtain ⟨hpr, hnd⟩ := q1 hs
  by_contra hlt
  have hcases : leastNonDivPrime s = 0 ∨ leastNonDivPrime s = 1 ∨ leastNonDivPrime s = 2 ∨
      leastNonDivPrime s = 3 ∨ leastNonDivPrime s = 4 ∨ leastNonDivPrime s = 5 ∨
      leastNonDivPrime s = 6 := by omega
  rcases hcases with h | h | h | h | h | h | h
  · exact absurd (h ▸ hpr) (by decide)
  · exact absurd (h ▸ hpr) (by decide)
  · exact hnd (h ▸ dvd_trans (by decide : 2 ∣ 30) h30)
  · exact hnd (h ▸ dvd_trans (by decide : 3 ∣ 30) h30)
  · exact absurd (h ▸ hpr) (by decide)
  · exact hnd (h ▸ dvd_trans (by decide : 5 ∣ 30) h30)
  · exact absurd (h ▸ hpr) (by decide)

lemma q8 {r : ℕ} (hr : 1 ≤ r) :
    leastNonDivPrime (30 * (4 * r + 1)) ≤ 60 * r + 1 := by
  obtain ⟨q, hq_pr, hq_gt, hq_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (30 * r + 1) (by omega)
  have hq_odd : q ≠ 60 * r + 2 := by
    intro heq
    have hdvd : 2 ∣ q := by omega
    rcases hq_pr.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
  have hq_le1 : q ≤ 60 * r + 1 := by omega
  have hq_nd : ¬ q ∣ 30 * (4 * r + 1) := by
    intro hdvd
    rcases hq_pr.dvd_mul.1 hdvd with h1 | h2
    · have := Nat.le_of_dvd (by decide) h1; omega
    · have := Nat.le_of_dvd (by omega) h2; omega
  exact (q2 hq_pr hq_nd).trans hq_le1

lemma q9 {s p : ℕ} (hp : p ≤ leastNonDivPrime s) :
    primorial (p - 1) ∣ s := by
  unfold primorial
  apply Finset.«prod_primes_dvd» s (fun _ hq => (Finset.mem_filter.1 hq).2.«prime»)
  intro q hq
  obtain ⟨hq_mem, hq_pr⟩ := Finset.mem_filter.1 hq
  rw [Finset.mem_range] at hq_mem
  have hqp : q < p := by
    have := hq_pr.two_le
    omega
  exact q3 hq_pr (lt_of_lt_of_le hqp hp)

lemma q10 {l : List ℕ} (hl : 0 < l.getD 0 0 + l.getD 1 0) :
    ({m | 0 < m ∧ m ∉ l ∧ leastNonDivPrime (l.getD 0 0 + l.getD 1 0) ∣ m} : Set ℕ).Nonempty := by
  set p := leastNonDivPrime (l.getD 0 0 + l.getD 1 0)
  have hp : 0 < p := (q1 hl).1.pos
  refine ⟨(l.sum + 1) * p, Nat.mul_pos (Nat.succ_pos _) hp, ?_, dvd_mul_left p _⟩
  intro hmem
  have hle : (l.sum + 1) * p ≤ l.sum := List.le_sum_of_mem hmem
  have hge : l.sum + 1 ≤ (l.sum + 1) * p := Nat.le_mul_of_pos_right _ hp
  omega

lemma q11 {l : List ℕ} (hl : 0 < l.getD 0 0 + l.getD 1 0) :
    0 < next l ∧ next l ∉ l ∧ leastNonDivPrime (l.getD 0 0 + l.getD 1 0) ∣ next l :=
  Nat.sInf_mem (q10 hl)

lemma q12 {l : List ℕ} {m : ℕ} (hm0 : 0 < m) (hml : m ∉ l)
    (hdvd : leastNonDivPrime (l.getD 0 0 + l.getD 1 0) ∣ m) : next l ≤ m :=
  Nat.sInf_le ⟨hm0, hml, hdvd⟩

noncomputable def q13 : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | m + 2 => next (terms m)

lemma q14 (m : ℕ) : (terms m).reverse = (List.range (m + 2)).«map» q13 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [terms, ih, List.range_succ, q13]

lemma q15 (m x : ℕ) : x ∈ terms m ↔ ∃ i < m + 2, q13 i = x := by
  rw [← List.mem_reverse, q14, List.mem_map]
  simp

lemma q16 (m : ℕ) : (terms m).getD 0 0 = q13 (m + 1) := by cases m <;> rfl

lemma q17 (m : ℕ) : (terms m).getD 1 0 = q13 m := by
  cases m with
  | zero => rfl
  | succ m => cases m <;> rfl

lemma q18 : ∀ m, 0 < q13 m
  | 0 => by decide
  | 1 => by decide
  | m + 2 => by
    have hsum : 0 < (terms m).getD 0 0 + (terms m).getD 1 0 := by
      rw [q16, q17]; have := q18 m; omega
    exact (q11 hsum).1

lemma q19 (m : ℕ) :
    0 < q13 (m + 2) ∧ (∀ i < m + 2, q13 i ≠ q13 (m + 2)) ∧
      leastNonDivPrime (q13 (m + 1) + q13 m) ∣ q13 (m + 2) := by
  have hsum : 0 < (terms m).getD 0 0 + (terms m).getD 1 0 := by
    rw [q16, q17]; have := q18 m; omega
  obtain ⟨hpos, hnotmem, hdvd⟩ := q11 hsum
  rw [q16, q17] at hdvd
  rw [q15] at hnotmem
  exact ⟨hpos, fun i hi h => hnotmem ⟨i, hi, h⟩, hdvd⟩

lemma q20 {m x : ℕ} (hx0 : 0 < x) (hunused : ∀ i < m + 2, q13 i ≠ x)
    (hdvd : leastNonDivPrime (q13 (m + 1) + q13 m) ∣ x) : q13 (m + 2) ≤ x := by
  apply q12 hx0
  · rw [q15]; rintro ⟨i, hi, rfl⟩; exact hunused i hi rfl
  · rwa [q16, q17]

lemma q21 : Function.Injective q13 := by
  suffices ∀ i j, i < j → q13 i ≠ q13 j by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (this i j hlt)
    · rfl
    · exact absurd hij.symm (this j i hgt)
  intro i j hij
  rcases j with _ | _ | m
  · omega
  · have : i = 0 := by omega
    subst this; decide
  · exact (q19 m).2.1 i hij

lemma q22 {n : ℕ} (hn : 1 ≤ n) : a n = q13 (n - 1) := by
  unfold a
  rw [q14]
  have hlt : n - 1 < ((List.range (n + 2)).«map» q13).length := by rw [List.length_map, List.length_range]; omega
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_range]

-- Import candidate construction inline
lemma q23 {N j x : ℕ} (hcop : Nat.Coprime N x) :
    Nat.Coprime N (j * N + x) := by
  rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
  by_contra hne
  obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
  have hqN : q ∣ N := dvd_trans hq_dvd (Nat.gcd_dvd_left _ _)
  have hqsum : q ∣ j * N + x := dvd_trans hq_dvd (Nat.gcd_dvd_right _ _)
  have hqx : q ∣ x := (Nat.dvd_add_right (dvd_mul_of_dvd_right hqN j)).1 hqsum
  have hq1 : q ∣ 1 := hcop ▸ Nat.dvd_gcd hqN hqx
  have := Nat.le_of_dvd one_pos hq1
  have := hq_pr.two_le
  omega

lemma q24 {N p T : ℕ} (hN : 0 < N) (G : Finset ℕ)
    (hcard : p ≤ G.card)
    (hG : ∀ x ∈ G, 0 < x ∧ Nat.Coprime N x ∧ x * p ≤ 2 * N)
    (hp2 : 2 < p) (hT : 1 ≤ T) :
    ∃ U : Finset ℕ, T + 1 ≤ U.card ∧ ∀ u ∈ U, 0 < u ∧ Nat.Coprime N u ∧ u * p ≤ 2 * N * T := by
  have hG_lt : ∀ x ∈ G, x < N := by
    intro x hx
    have hxp := (hG x hx).2.2
    nlinarith
  by_cases hlt : T < G.card
  · refine ⟨G, by omega, fun x hx => ?_⟩
    obtain ⟨hx0, hcop, hle⟩ := hG x hx
    exact ⟨hx0, hcop, le_trans hle (Nat.le_mul_of_pos_right (2 * N) hT)⟩
  · have hge : G.card ≤ T := Nat.le_of_not_lt hlt
    have hGpos : 0 < G.card := by omega
    let q := T / G.card
    have hq1 : 1 ≤ q := Nat.div_pos hge hGpos
    let f : ℕ × ℕ → ℕ := fun y => y.1 * N + y.2
    let P := Finset.range (q + 1) ×ˢ G
    have hinj : Set.InjOn f P := by
      rintro ⟨j1, x1⟩ h1 ⟨j2, x2⟩ h2 heq
      simp only [P, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
      have hx1 : x1 < N := hG_lt x1 h1.2
      have hx2 : x2 < N := hG_lt x2 h2.2
      dsimp [f] at heq
      have hj : j1 = j2 := by
        have hdiv1 : (j1 * N + x1) / N = j1 := by
          rw [mul_comm, Nat.mul_add_div hN, Nat.div_eq_zero_iff.2 (Or.inr hx1), add_zero]
        have hdiv2 : (j2 * N + x2) / N = j2 := by
          rw [mul_comm, Nat.mul_add_div hN, Nat.div_eq_zero_iff.2 (Or.inr hx2), add_zero]
        rw [← hdiv1, heq, hdiv2]
      subst hj
      exact Prod.ext rfl (Nat.add_left_cancel heq)
    refine ⟨P.image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range]
      have hgt : T < G.card * (q + 1) := Nat.«lt_mul_div_succ» T hGpos
      nlinarith
    · intro u hu
      rcases Finset.mem_image.1 hu with ⟨⟨j, x⟩, hjx, rfl⟩
      simp only [P, Finset.mem_product, Finset.mem_range] at hjx
      obtain ⟨hj, hx⟩ := hjx
      obtain ⟨hx0, hcop, _⟩ := hG x hx
      have hxN : x < N := hG_lt x hx
      refine ⟨by dsimp [f]; omega, q23 hcop, ?_⟩
      dsimp [f]
      have hu_le : j * N + x ≤ (q + 1) * N := by nlinarith
      have hqp : q * G.card ≤ T := Nat.div_mul_le_self T G.card
      have hq2 : q + 1 ≤ 2 * q := by omega
      calc (j * N + x) * p
          ≤ ((q + 1) * N) * p := Nat.mul_le_mul_right p hu_le
        _ ≤ ((2 * q) * N) * G.card := Nat.mul_le_mul (Nat.mul_le_mul_right N hq2) hcard
        _ = 2 * N * (q * G.card) := by ring
        _ ≤ 2 * N * T := Nat.mul_le_mul_left (2 * N) hqp

lemma q25 {p : ℕ} (hp : p.«Prime») (hp37 : 37 ≤ p) :
    32 * p ≤ (primorial (p - 1)).divisors.card := by
  set N := primorial (p - 1)
  have hN0 : N ≠ 0 := primorial_ne_zero (p - 1)
  set L := Nat.log 2 p
  have hL5 : 5 ≤ L := Nat.le_log_of_pow_le (by decide) (by omega)
  have hp_lt_pow : p < 2 ^ (L + 1) := Nat.«lt_pow_succ_log_self» (by decide) p
  have hpow_le_p : 2 ^ L ≤ p := Nat.pow_log_le_self 2 (by omega)
  have hpow_lt_p : 2 ^ L < p := by
    rcases eq_or_lt_of_le hpow_le_p with heq | hlt
    · exfalso
      have hdvd : 2 ∣ p := by rw [← heq]; exact dvd_pow_self 2 (by omega)
      rcases hp.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
    · exact hlt
  let Llow : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
  have hLlow_nodup : Llow.Nodup := by decide
  have hLlow_prime : ∀ q ∈ Llow, q.«Prime» ∧ q ≤ 31 := by decide
  let Plow : Finset ℕ := Llow.toFinset
  have hPlow_card : Plow.card = 11 := by rw [List.toFinset_card_of_nodup hLlow_nodup]; rfl
  have hPlow_prime : ∀ q ∈ Plow, q.«Prime» ∧ q ≤ 31 :=
    fun q hq => hLlow_prime q (List.mem_toFinset.1 hq)
  let bp : ℕ → ℕ := fun m =>
    Classical.choose (Nat.exists_prime_lt_and_le_two_mul (2 ^ (m + 5)) (by positivity))
  have hbp_spec : ∀ m, (bp m).«Prime» ∧ 2 ^ (m + 5) < bp m ∧ bp m ≤ 2 ^ (m + 6) := by
    intro m
    have hspec :=
      Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul (2 ^ (m + 5)) (by positivity))
    have heq : 2 * 2 ^ (m + 5) = 2 ^ (m + 6) := by ring
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.trans_eq heq⟩
  have hbp_inj : Function.Injective bp := by
    suffices ∀ m1 m2, m1 < m2 → bp m1 < bp m2 by
      intro m1 m2 heq
      rcases lt_trichotomy m1 m2 with h | rfl | h
      · exact absurd heq (ne_of_lt (this m1 m2 h))
      · rfl
      · exact absurd heq (ne_of_gt (this m2 m1 h))
    intro m1 m2 hlt
    have h1 := (hbp_spec m1).2.2
    have h2 := (hbp_spec m2).2.1
    have hpow : 2 ^ (m1 + 6) ≤ 2 ^ (m2 + 5) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let Phigh : Finset ℕ := (Finset.range (L - 5)).image bp
  have hPhigh_card : Phigh.card = L - 5 := by
    rw [Finset.card_image_of_injective _ hbp_inj, Finset.card_range]
  have hdisj : Disjoint Plow Phigh := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have hle31 : q ≤ 31 := (hPlow_prime q hq1).2
    rcases Finset.mem_image.1 hq2 with ⟨m, _, rfl⟩
    have hgt := (hbp_spec m).2.1
    have h32 : 32 ≤ 2 ^ (m + 5) := by
      have : 2 ^ 5 ≤ 2 ^ (m + 5) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    omega
  let P := Plow ∪ Phigh
  have hP_card : P.card = L + 6 := by
    rw [Finset.card_union_of_disjoint hdisj, hPlow_card, hPhigh_card]; omega
  have hP_sub : ∀ q ∈ P, q.«Prime» ∧ q ≤ p - 1 := by
    intro q hq
    rcases Finset.mem_union.1 hq with hq1 | hq2
    · obtain ⟨hpr, hle⟩ := hPlow_prime q hq1; exact ⟨hpr, by omega⟩
    · rcases Finset.mem_image.1 hq2 with ⟨m, hm, rfl⟩
      rw [Finset.mem_range] at hm
      obtain ⟨hpr, _, hle⟩ := hbp_spec m
      have hpow : 2 ^ (m + 6) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
      exact ⟨hpr, by omega⟩
  let prodMap : Finset ℕ → ℕ := fun S => ∏ q ∈ S, q
  have hmap_mem : ∀ S ∈ P.powerset, prodMap S ∈ N.divisors := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    rw [Nat.mem_divisors]
    refine ⟨?_, hN0⟩
    unfold N primorial
    apply Finset.«prod_dvd_prod_of_subset» S {q ∈ Finset.range (p - 1 + 1) | q.«Prime»} id
    intro q hq
    obtain ⟨hpr, hle⟩ := hP_sub q (hS hq)
    simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hpr⟩
  have hmap_inj : Set.InjOn prodMap P.powerset := by
    intro S1 hS1 S2 hS2 heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hS1 hS2
    have hp1 : (∏ q ∈ S1, q).primeFactors = S1 :=
      Nat.primeFactors_prod (fun q hq => (hP_sub q (hS1 hq)).1)
    have hp2 : (∏ q ∈ S2, q).primeFactors = S2 :=
      Nat.primeFactors_prod (fun q hq => (hP_sub q (hS2 hq)).1)
    rw [← hp1, ← hp2]
    exact congrArg Nat.primeFactors heq
  have hcard_le : P.powerset.card ≤ N.divisors.card := by
    calc P.powerset.card
        = (P.powerset.image prodMap).card := (Finset.card_image_of_injOn hmap_inj).symm
      _ ≤ N.divisors.card := Finset.card_le_card (by
          intro x hx
          rcases Finset.mem_image.1 hx with ⟨S, hS, rfl⟩
          exact hmap_mem S hS)
  rw [Finset.card_powerset, hP_card] at hcard_le
  have hpow32 : 2 ^ (L + 6) = 32 * 2 ^ (L + 1) := by ring
  nlinarith

lemma q26 {p : ℕ} (hp : p.«Prime») (hp37 : 37 ≤ p) :
    let N := primorial (p - 1)
    ∃ G : Finset ℕ, p ≤ G.card ∧ ∀ x ∈ G, 0 < x ∧ Nat.Coprime N x ∧ x * p ≤ 2 * N := by
  intro N
  have hNpos : 0 < N := primorial_pos (p - 1)
  have hNsq : Squarefree N := squarefree_primorial (p - 1)
  let Dgood := N.divisors.filter (fun d => p ≤ d ∧ p ≤ N / d)
  let Dbad := Finset.range p ∪ (Finset.range p).image (fun e => N / e)
  have hsub : N.divisors ⊆ Dgood ∪ Dbad := by
    intro d hd
    by_cases hgood : p ≤ d ∧ p ≤ N / d
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hd, hgood⟩)
    · apply Finset.mem_union_right
      by_cases hdp : d < p
      · exact Finset.mem_union_left _ (Finset.mem_range.2 hdp)
      · have hndp : N / d < p := by omega
        apply Finset.mem_union_right
        refine Finset.mem_image.2 ⟨N / d, Finset.mem_range.2 hndp, ?_⟩
        exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (primorial_ne_zero (p - 1))
  have hDbad_card : Dbad.card ≤ 2 * p := by
    calc Dbad.card
        ≤ (Finset.range p).card + ((Finset.range p).image (fun e => N / e)).card :=
          Finset.card_union_le _ _
      _ ≤ p + p := by
          have := Finset.card_image_le (f := fun e => N / e) (s := Finset.range p)
          rw [Finset.card_range] at this ⊢; omega
      _ = 2 * p := by ring
  have hdiv_card : 32 * p ≤ N.divisors.card := q25 hp hp37
  have hDgood_card : 30 * p ≤ Dgood.card := by
    have hu : N.divisors.card ≤ Dgood.card + Dbad.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  let sfn : ℕ → ℕ := fun d => d + N / d
  let G := Dgood.image sfn
  have hG_card : p ≤ G.card := by
    have h2 : Dgood.card ≤ 2 * G.card := by
      apply Finset.card_le_mul_card_image Dgood 2
      intro y hy
      rcases Finset.mem_image.1 hy with ⟨d0, hd0, rfl⟩
      have hd0_dvd : d0 ∣ N := Nat.dvd_of_mem_divisors (Finset.mem_filter.1 hd0).1
      have hd0_mul : d0 * (N / d0) = N := Nat.mul_div_cancel' hd0_dvd
      have hsub_pair : Dgood.filter (fun d => sfn d = sfn d0) ⊆ {d0, N / d0} := by
        intro d hd
        have hdf0 := Finset.mem_filter.1 hd
        have hdf1 := Finset.mem_filter.1 hdf0.1
        have hd_dvd : d ∣ N := Nat.dvd_of_mem_divisors hdf1.1
        have hd_mul : d * (N / d) = N := Nat.mul_div_cancel' hd_dvd
        have hsum : d + N / d = d0 + N / d0 := hdf0.2
        have hzero : ((d : ℤ) - d0) * ((d : ℤ) - (N / d0 : ℤ)) = 0 := by
          have hm1 : (d : ℤ) * (N / d : ℤ) = N := by exact_mod_cast hd_mul
          have hm2 : (d0 : ℤ) * (N / d0 : ℤ) = N := by exact_mod_cast hd0_mul
          have hs : (d : ℤ) + (N / d : ℤ) = (d0 : ℤ) + (N / d0 : ℤ) := by exact_mod_cast hsum
          calc ((d : ℤ) - d0) * ((d : ℤ) - (N / d0 : ℤ))
              = (d : ℤ) * ((d : ℤ) + (N / d : ℤ) - ((d0 : ℤ) + (N / d0 : ℤ))) +
                  ((d0 : ℤ) * (N / d0 : ℤ) - (d : ℤ) * (N / d : ℤ)) := by ring
            _ = 0 := by rw [hs, hm1, hm2]; ring
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases mul_eq_zero.1 hzero with h1 | h2
        · left; omega
        · right; omega
      exact (Finset.card_le_card hsub_pair).trans (Finset.card_insert_le _ _)
    omega
  refine ⟨G, hG_card, ?_⟩
  intro x hx
  rcases Finset.mem_image.1 hx with ⟨d, hd, rfl⟩
  have hdf := Finset.mem_filter.1 hd
  have hd_dvd : d ∣ N := Nat.dvd_of_mem_divisors hdf.1
  have hpd : p ≤ d := hdf.2.1
  have hpnd : p ≤ N / d := hdf.2.2
  have hmul : d * (N / d) = N := Nat.mul_div_cancel' hd_dvd
  refine ⟨by dsimp [sfn]; omega, ?_, ?_⟩
  · dsimp [sfn]
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hqN : q ∣ N := dvd_trans hq_dvd (Nat.gcd_dvd_left _ _)
    have hqsum : q ∣ d + N / d := dvd_trans hq_dvd (Nat.gcd_dvd_right _ _)
    rw [← hmul] at hqN
    rcases hq_pr.dvd_mul.1 hqN with hqd | hqnd
    · have hqnd : q ∣ N / d := (Nat.dvd_add_right hqd).1 hqsum
      have hqq : q * q ∣ N := by rw [← hmul]; exact mul_dvd_mul hqd hqnd
      have h1 : q = 1 := Nat.isUnit_iff.1 (hNsq q hqq)
      have := hq_pr.two_le; omega
    · have hqd : q ∣ d := (Nat.dvd_add_left hqnd).1 hqsum
      have hqq : q * q ∣ N := by rw [← hmul]; exact mul_dvd_mul hqd hqnd
      have h1 : q = 1 := Nat.isUnit_iff.1 (hNsq q hqq)
      have := hq_pr.two_le; omega
  · dsimp [sfn]
    have hpp : p * p ≤ N := by rw [← hmul]; exact Nat.mul_le_mul hpd hpnd
    have hineq : ((d : ℤ) - p) * ((N / d : ℤ) - p) ≥ 0 :=
      mul_nonneg (by omega) (by omega)
    have hmulZ : (d : ℤ) * (N / d : ℤ) = N := by exact_mod_cast hmul
    have hppZ : (p : ℤ) * p ≤ N := by exact_mod_cast hpp
    have hgoalZ : ((d : ℤ) + (N / d : ℤ)) * p ≤ 2 * (N : ℤ) := by nlinarith
    exact_mod_cast hgoalZ

lemma q27 {p : ℕ} (hp : p.«Prime») (hp13 : 13 ≤ p) (hp31 : p ≤ 31) :
    let N := primorial (p - 1)
    ∃ G : Finset ℕ, p ≤ G.card ∧ ∀ x ∈ G, 0 < x ∧ Nat.Coprime N x ∧ x * p ≤ 2 * N := by
  intro N
  let L31 : List ℕ := [1, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173]
  have hnodup : L31.Nodup := by decide
  have hL31_prop : ∀ x ∈ L31, 0 < x ∧ x ≤ 173 ∧ (x = 1 ∨ (x.«Prime» ∧ 31 ≤ x)) := by
    intro x hx
    simp only [L31, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  let G : Finset ℕ := L31.toFinset
  have hG_card : G.card = 31 := by rw [List.toFinset_card_of_nodup hnodup]; rfl
  refine ⟨G, by omega, ?_⟩
  intro x hx
  obtain ⟨hx0, hxle, hpr_or⟩ := hL31_prop x (List.mem_toFinset.1 hx)
  refine ⟨hx0, ?_, ?_⟩
  · rcases hpr_or with rfl | ⟨hxpr, hx31⟩
    · exact Nat.coprime_one_right N
    · rw [Nat.coprime_comm]
      refine hxpr.coprime_iff_not_dvd.2 (fun hdvd => ?_)
      have hle : x ≤ p - 1 := (hxpr.dvd_primorial_iff).1 hdvd
      omega
  · by_cases hp13_eq : p = 13
    · subst hp13_eq
      have hN12 : N = 2310 := by decide
      omega
    · have hp17 : 17 ≤ p := by
        by_contra hlt
        have hp_cases : p = 14 ∨ p = 15 ∨ p = 16 := by omega
        rcases hp_cases with rfl | rfl | rfl <;> exact absurd hp (by decide)
      have hN16 : primorial 16 ≤ N := primorial_mono (by omega)
      have h16 : primorial 16 = 30030 := by decide
      nlinarith

def q28 (r : ℕ) : ℕ :=
  if r = 0 then 1 else if r = 1 then 7 else if r = 2 then 11 else if r = 3 then 13
  else if r = 4 then 17 else if r = 5 then 19 else if r = 6 then 23 else 29

def q29 (s : ℕ) : ℕ := q28 (s % 8)

lemma q30 {r : ℕ} (hr : r < 8) :
    0 < q28 r ∧ q28 r < 30 ∧ Nat.Coprime 30 (q28 r) ∧ q28 r ≤ 4 * r + 3 := by
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma q31 (s : ℕ) :
    0 < q29 s ∧ q29 s < 30 ∧ Nat.Coprime 30 (q29 s) ∧ q29 s ≤ 4 * (s % 8) + 3 :=
  q30 (Nat.mod_lt s (by decide))

lemma q32 {a q13 : ℕ} (ha : a < 8) (hb : q13 < 8) (hab : a < q13) :
    q28 a < q28 q13 := by
  have h1 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  have h2 : q13 = 0 ∨ q13 = 1 ∨ q13 = 2 ∨ q13 = 3 ∨ q13 = 4 ∨ q13 = 5 ∨ q13 = 6 ∨ q13 = 7 := by omega
  revert hab
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

lemma q33 {r p : ℕ} (hr : 1 ≤ r) (hp : p.«Prime»)
    (hp7 : 7 ≤ p) (hp_le : p ≤ 60 * r + 1) :
    let N := primorial (p - 1)
    let M := N / 30
    let T := r / M
    ∃ U : Finset ℕ, T + 1 ≤ U.card ∧ ∀ u ∈ U, 0 < u ∧ Nat.Coprime N u ∧ u * p ≤ 60 * r + 1 := by
  intro N M T
  have h30_dvd : 30 ∣ N := by
    have h5 : primorial 5 = 30 := by decide
    rw [← h5]; exact primorial_dvd_primorial (by omega)
  have h30M : 30 * M = N := Nat.mul_div_cancel' h30_dvd
  by_cases hT0 : T = 0
  · refine ⟨{1}, by rw [hT0]; decide, fun u hu => ?_⟩
    rw [Finset.mem_singleton] at hu; subst hu
    exact ⟨one_pos, Nat.coprime_one_right N, by omega⟩
  · have hT1 : 1 ≤ T := Nat.pos_of_ne_zero hT0
    have hTM : T * M ≤ r := Nat.div_mul_le_self r M
    have h2NT : 2 * N * T ≤ 60 * r := by
      calc 2 * N * T = 2 * (30 * M) * T := by rw [h30M]
        _ = 60 * (T * M) := by ring
        _ ≤ 60 * r := Nat.mul_le_mul_left 60 hTM
    by_cases hp_eq7 : p = 7
    · subst hp_eq7
      have hN7 : N = 30 := by decide
      have hM7 : M = 1 := by omega
      have hT7 : T = r := by dsimp [T]; rw [hM7, Nat.div_one]
      let f7 : ℕ → ℕ := fun i => 30 * (i / 8) + q29 i
      have hf7_inj : Function.Injective f7 := by
        suffices ∀ i1 i2, i1 < i2 → f7 i1 < f7 i2 by
          intro i1 i2 heq
          rcases lt_trichotomy i1 i2 with h | rfl | h
          · exact absurd heq (ne_of_lt (this i1 i2 h))
          · rfl
          · exact absurd heq (ne_of_gt (this i2 i1 h))
        intro i1 i2 hlt
        dsimp [f7, q29]
        have hr1 := (q30 (Nat.mod_lt i1 (by decide))).2.1
        have hr2 := (q30 (Nat.mod_lt i2 (by decide))).1
        by_cases hq : i1 / 8 < i2 / 8
        · omega
        · have hqeq : i1 / 8 = i2 / 8 := Nat.le_antisymm (Nat.div_le_div_right hlt.le) (by omega)
          have hmod_lt : i1 % 8 < i2 % 8 := by
            have hd1 := Nat.div_add_mod i1 8
            have hd2 := Nat.div_add_mod i2 8
            omega
          have hres_lt := q32 (Nat.mod_lt i1 (by decide)) (Nat.mod_lt i2 (by decide)) hmod_lt
          omega
      refine ⟨(Finset.range (r + 1)).image f7, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ hf7_inj, Finset.card_range, hT7]
      · intro u hu
        rcases Finset.mem_image.1 hu with ⟨i, hi, rfl⟩
        rw [Finset.mem_range] at hi
        obtain ⟨hpos, _, hcop, hle_res⟩ := q31 i
        refine ⟨by dsimp [f7]; omega, ?_, ?_⟩
        · dsimp [f7]; rw [hN7, mul_comm]; exact q23 hcop
        · dsimp [f7]; have hd := Nat.div_add_mod i 8; omega
    · by_cases hp_eq11 : p = 11
      · subst hp_eq11
        have hN11 : N = 210 := by decide
        by_cases hT8 : T ≤ 8
        · let L9 : List ℕ := [1, 11, 13, 17, 19, 23, 29, 31, 37]
          have hL9_nodup : L9.Nodup := by decide
          have hL9_prop : ∀ u ∈ L9, 0 < u ∧ Nat.Coprime 210 u ∧ u ≤ 37 := by decide
          let U9 : Finset ℕ := L9.toFinset
          have hU9_card : U9.card = 9 := by rw [List.toFinset_card_of_nodup hL9_nodup]; rfl
          refine ⟨U9, by omega, fun u hu => ?_⟩
          obtain ⟨hu0, hcop, hule⟩ := hL9_prop u (List.mem_toFinset.1 hu)
          rw [hN11] at h2NT ⊢
          exact ⟨hu0, hcop, by omega⟩
        · let L11 : List ℕ := [1, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
          have hL11_nodup : L11.Nodup := by decide
          have hL11_prop : ∀ x ∈ L11, 0 < x ∧ Nat.Coprime 210 x ∧ x < 210 := by decide
          let G11 : Finset ℕ := L11.toFinset
          have hG11_card : G11.card = 11 := by rw [List.toFinset_card_of_nodup hL11_nodup]; rfl
          let q := T / 11
          let f : ℕ × ℕ → ℕ := fun y => y.1 * 210 + y.2
          let P := Finset.range (q + 1) ×ˢ G11
          have hinj : Set.InjOn f P := by
            rintro ⟨j1, x1⟩ h1 ⟨j2, x2⟩ h2 heq
            simp only [P, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
            have hx1 := (hL11_prop x1 (List.mem_toFinset.1 h1.2)).2.2
            have hx2 := (hL11_prop x2 (List.mem_toFinset.1 h2.2)).2.2
            dsimp [f] at heq
            have hj : j1 = j2 := by omega
            subst hj
            exact Prod.ext rfl (by omega)
          refine ⟨P.image f, ?_, ?_⟩
          · rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range, hG11_card]
            omega
          · intro u hu
            rcases Finset.mem_image.1 hu with ⟨⟨j, x⟩, hjx, rfl⟩
            simp only [P, Finset.mem_product, Finset.mem_range] at hjx
            obtain ⟨hj, hx⟩ := hjx
            obtain ⟨hx0, hcop, hxlt⟩ := hL11_prop x (List.mem_toFinset.1 hx)
            rw [hN11] at h2NT ⊢
            refine ⟨by dsimp [f]; omega, q23 hcop, ?_⟩
            dsimp [f]; omega
      · have hp13 : 13 ≤ p := by
          by_contra hlt
          have hcases : p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 12 := by omega
          rcases hcases with rfl | rfl | rfl | rfl <;> exact absurd hp (by decide)
        have hG_ex : ∃ G : Finset ℕ, p ≤ G.card ∧ ∀ x ∈ G, 0 < x ∧ Nat.Coprime N x ∧ x * p ≤ 2 * N := by
          by_cases hp31 : p ≤ 31
          · exact q27 hp hp13 hp31
          · have hp37 : 37 ≤ p := by
              by_contra hlt
              have hcases : p = 32 ∨ p = 33 ∨ p = 34 ∨ p = 35 ∨ p = 36 := by omega
              rcases hcases with rfl | rfl | rfl | rfl | rfl <;> exact absurd hp (by decide)
            exact q26 hp hp37
        obtain ⟨G, hG_card, hG_spec⟩ := hG_ex
        obtain ⟨U, hU_card, hU_spec⟩ :=
          q24 (primorial_pos (p - 1)) G hG_card hG_spec (by omega) hT1
        refine ⟨U, hU_card, fun u hu => ?_⟩
        obtain ⟨hu0, hcop, hule⟩ := hU_spec u hu
        exact ⟨hu0, hcop, le_trans hule (h2NT.trans (by omega))⟩

lemma q34 {q : ℕ} (hq : q.«Prime») (hd : q ∣ 30) : q = 2 ∨ q = 3 ∨ q = 5 := by
  have h30 : (30 : ℕ) = 2 * (3 * 5) := rfl
  rw [h30] at hd
  rcases hq.dvd_mul.1 hd with h2 | h15
  · left; exact ((Nat.dvd_prime Nat.«prime_two»).1 h2).resolve_left hq.«ne_one»
  · right
    rcases hq.dvd_mul.1 h15 with h3 | h5
    · left; exact ((Nat.dvd_prime Nat.«prime_three»).1 h3).resolve_left hq.«ne_one»
    · right; exact ((Nat.dvd_prime (by decide : Nat.«Prime» 5)).1 h5).resolve_left hq.«ne_one»

lemma q35 {r p : ℕ} (hp7 : 7 ≤ p)
    (hdiv_r : (primorial (p - 1) / 30) ∣ 4 * r + 1) :
    ((Finset.range r).filter (fun r' => (primorial (p - 1) / 30) ∣ 4 * r' + 1)).card ≤
      r / (primorial (p - 1) / 30) := by
  set N := primorial (p - 1)
  set M := N / 30
  have h30_dvd : 30 ∣ N := by
    have h5 : primorial 5 = 30 := by decide
    rw [← h5]; exact primorial_dvd_primorial (by omega)
  have h30M : 30 * M = N := Nat.mul_div_cancel' h30_dvd
  have hNpos : 0 < N := primorial_pos (p - 1)
  have hMpos : 0 < M := by omega
  have hNsq : Squarefree N := squarefree_primorial (p - 1)
  have hModd : ¬ 2 ∣ M := by
    intro h2M
    have h4N : 2 * 2 ∣ N := by
      rcases h2M with ⟨t, ht⟩
      exact ⟨15 * t, by omega⟩
    have := Nat.isUnit_iff.1 (hNsq 2 h4N)
    omega
  have hcop4 : Nat.Coprime 4 M := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hq4 : q ∣ 4 := dvd_trans hq_dvd (Nat.gcd_dvd_left _ _)
    have hqM : q ∣ M := dvd_trans hq_dvd (Nat.gcd_dvd_right _ _)
    have hq2 : q = 2 := by
      have h4 : (4 : ℕ) = 2 * 2 := rfl
      rw [h4] at hq4
      have h2 := hq_pr.dvd_mul.1 hq4
      rcases h2 with h | h <;> { have := Nat.le_of_dvd (by decide) h; have := hq_pr.two_le; omega }
    exact hModd (hq2 ▸ hqM)
  let B := (Finset.range r).filter (fun r' => M ∣ 4 * r' + 1)
  let g : ℕ → ℕ := fun r' => (r - r') / M - 1
  have hg_spec : ∀ r' ∈ B, g r' ∈ Finset.range (r / M) ∧ r' = r - (g r' + 1) * M := by
    intro r' hr'
    obtain ⟨hr'_lt, hdiv_r'⟩ := Finset.mem_filter.1 hr'
    rw [Finset.mem_range] at hr'_lt
    have hsub_dvd : M ∣ 4 * (r - r') := by
      have heq : 4 * (r - r') = (4 * r + 1) - (4 * r' + 1) := by omega
      rw [heq]
      exact Nat.dvd_sub hdiv_r hdiv_r'
    have hM_dvd : M ∣ r - r' := hcop4.symm.dvd_of_dvd_mul_left hsub_dvd
    have hmul : (r - r') / M * M = r - r' := Nat.div_mul_cancel hM_dvd
    have hM_le : M ≤ r - r' := Nat.le_of_dvd (by omega) hM_dvd
    have hq_pos : 1 ≤ (r - r') / M := Nat.div_pos hM_le hMpos
    have hq_le : (r - r') / M ≤ r / M := Nat.div_le_div_right (by omega)
    refine ⟨Finset.mem_range.2 (by dsimp [g]; omega), ?_⟩
    dsimp [g]
    have hg1 : (r - r') / M - 1 + 1 = (r - r') / M := by omega
    rw [hg1, hmul]
    omega
  have hg_inj : Set.InjOn g B := by
    intro r1 hr1 r2 hr2 heq
    have h1 := (hg_spec r1 hr1).2
    have h2 := (hg_spec r2 hr2).2
    rw [h1, h2, heq]
  calc B.card
      = (B.image g).card := (Finset.card_image_of_injOn hg_inj).symm
    _ ≤ (Finset.range (r / M)).card := Finset.card_le_card (by
        intro y hy
        rcases Finset.mem_image.1 hy with ⟨r', hr', rfl⟩
        exact (hg_spec r' hr').1)
    _ = r / M := Finset.card_range _

-- Part 3: q44 and clockwork structure!
def q36 (k : ℕ) : ℕ :=
  if k % 3 = 1 then 12 * (k / 3) + 3
  else if k % 3 = 2 then 12 * (k / 3) + 9
  else if k % 15 = 0 then 60 * (k / 15) + 5
  else if k % 15 = 6 then 60 * (k / 15) + 25
  else if k % 15 = 9 then 60 * (k / 15) + 35
  else if k % 15 = 12 then 60 * (k / 15) + 55
  else 0

lemma q37 (m : ℕ) : q36 (3 * m + 1) = 12 * m + 3 := by
  unfold q36; rw [if_pos (by omega)]; omega

lemma q38 (m : ℕ) : q36 (3 * m + 2) = 12 * m + 9 := by
  unfold q36; rw [if_neg (by omega), if_pos (by omega)]; omega

lemma q39 (r : ℕ) : q36 (15 * r) = 60 * r + 5 := by
  unfold q36
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega

lemma q40 (r : ℕ) : q36 (15 * r + 6) = 60 * r + 25 := by
  unfold q36
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega

lemma q41 (r : ℕ) : q36 (15 * r + 9) = 60 * r + 35 := by
  unfold q36
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega

lemma q42 (r : ℕ) : q36 (15 * r + 12) = 60 * r + 55 := by
  unfold q36
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega

lemma q43 {k : ℕ} (hk : k % 15 ≠ 3) :
    q36 k % 2 = 1 ∧ 1 < q36 k ∧ ¬ Nat.Coprime (q36 k) 30 := by
  unfold q36
  split_ifs with h1 h2 h3 h4 h5 h6
  · refine ⟨by omega, by omega, ?_⟩
    intro hcop
    have h3 : 3 ∣ Nat.gcd (12 * (k / 3) + 3) 30 := Nat.dvd_gcd (by omega) (by decide)
    rw [Nat.coprime_iff_gcd_eq_one.1 hcop] at h3; omega
  · refine ⟨by omega, by omega, ?_⟩
    intro hcop
    have h3 : 3 ∣ Nat.gcd (12 * (k / 3) + 9) 30 := Nat.dvd_gcd (by omega) (by decide)
    rw [Nat.coprime_iff_gcd_eq_one.1 hcop] at h3; omega
  · refine ⟨by omega, by omega, ?_⟩
    intro hcop
    have h5 : 5 ∣ Nat.gcd (60 * (k / 15) + 5) 30 := Nat.dvd_gcd (by omega) (by decide)
    rw [Nat.coprime_iff_gcd_eq_one.1 hcop] at h5; omega
  · refine ⟨by omega, by omega, ?_⟩
    intro hcop
    have h5 : 5 ∣ Nat.gcd (60 * (k / 15) + 25) 30 := Nat.dvd_gcd (by omega) (by decide)
    rw [Nat.coprime_iff_gcd_eq_one.1 hcop] at h5; omega
  · refine ⟨by omega, by omega, ?_⟩
    intro hcop
    have h5 : 5 ∣ Nat.gcd (60 * (k / 15) + 35) 30 := Nat.dvd_gcd (by omega) (by decide)
    rw [Nat.coprime_iff_gcd_eq_one.1 hcop] at h5; omega
  · refine ⟨by omega, by omega, ?_⟩
    intro hcop
    have h5 : 5 ∣ Nat.gcd (60 * (k / 15) + 55) 30 := Nat.dvd_gcd (by omega) (by decide)
    rw [Nat.coprime_iff_gcd_eq_one.1 hcop] at h5; omega
  · exfalso; omega

def q44 (k : ℕ) : Prop :=
  q13 (3 * k + 1) = 4 * k + 2 ∧
  q13 (3 * k + 2) = 4 * k + 4 ∧
  (k % 15 ≠ 3 → q13 (3 * k + 3) = q36 k) ∧
  (k % 15 = 3 → leastNonDivPrime (8 * k + 6) ∣ q13 (3 * k + 3) ∧
    Nat.Coprime (q13 (3 * k + 3)) 30 ∧ 1 < q13 (3 * k + 3))

lemma q45 {k : ℕ} (h : q44 k) : q13 (3 * k + 3) % 2 = 1 := by
  by_cases hk : k % 15 = 3
  · obtain ⟨_, hcop, _⟩ := h.2.2.2 hk
    by_contra heven
    have h2 : 2 ∣ q13 (3 * k + 3) := by omega
    have h2g : 2 ∣ Nat.gcd (q13 (3 * k + 3)) 30 := Nat.dvd_gcd h2 (by decide)
    rw [Nat.coprime_iff_gcd_eq_one.1 hcop] at h2g; omega
  · rw [h.2.2.1 hk]
    exact (q43 hk).1

lemma q46 (k : ℕ) (ih : ∀ k' < k, q44 k') : q13 (3 * k + 1) = 4 * k + 2 := by
  rcases k with _ | k0
  · rfl
  · have hidx : 3 * (k0 + 1) + 1 = (3 * k0 + 2) + 2 := by omega
    rw [hidx]
    have hk0 := ih k0 (by omega)
    have hodd : q13 (3 * k0 + 3) % 2 = 1 := q45 hk0
    have heven : q13 (3 * k0 + 2) = 4 * k0 + 4 := hk0.2.1
    have hp2 : leastNonDivPrime (q13 (3 * k0 + 2 + 1) + q13 (3 * k0 + 2)) = 2 := by
      apply q4
      have : 3 * k0 + 2 + 1 = 3 * k0 + 3 := by omega
      rw [this, heven]; omega
    have hunused : ∀ i < (3 * k0 + 2) + 2, q13 i ≠ 4 * (k0 + 1) + 2 := by
      intro i hi
      rcases eq_or_ne i 0 with rfl | hi0
      · change 1 ≠ _; omega
      · let j := (i - 1) / 3
        have hj_le : j ≤ k0 := by omega
        have hj_inv : q44 j := ih j (by omega)
        have hrem : i = 3 * j + 1 ∨ i = 3 * j + 2 ∨ i = 3 * j + 3 := by omega
        rcases hrem with hi1 | hi2 | hi3
        · rw [hi1, hj_inv.1]; omega
        · rw [hi2, hj_inv.2.1]; omega
        · rw [hi3]; have := q45 hj_inv; omega
    have hle : q13 ((3 * k0 + 2) + 2) ≤ 4 * (k0 + 1) + 2 := by
      apply q20 (by omega) hunused
      rw [hp2]; exact ⟨2 * k0 + 3, by omega⟩
    obtain ⟨hpos, hneq, hdvd⟩ := q19 (3 * k0 + 2)
    rw [hp2] at hdvd
    by_contra hne
    have hlt : q13 ((3 * k0 + 2) + 2) ≤ 4 * k0 + 4 := by omega
    set x := q13 ((3 * k0 + 2) + 2)
    by_cases hx4 : x % 4 = 2
    · let j := (x - 2) / 4
      have hj : j ≤ k0 := by omega
      have hbj : q13 (3 * j + 1) = x := by rw [(ih j (by omega)).1]; omega
      exact hneq (3 * j + 1) (by omega) hbj
    · let j := (x - 4) / 4
      have hj : j ≤ k0 := by omega
      have hbj : q13 (3 * j + 2) = x := by rw [(ih j (by omega)).2.1]; omega
      exact hneq (3 * j + 2) (by omega) hbj

lemma q47 (k : ℕ) (ih : ∀ k' < k, q44 k') (hb1 : q13 (3 * k + 1) = 4 * k + 2) :
    q13 (3 * k + 2) = 4 * k + 4 := by
  have hidx : 3 * k + 2 = (3 * k) + 2 := by omega
  rw [hidx]
  have hb0_odd : q13 (3 * k) % 2 = 1 := by
    rcases k with _ | k0
    · rfl
    · have : 3 * (k0 + 1) = 3 * k0 + 3 := by omega
      rw [this]; exact q45 (ih k0 (by omega))
  have hp2 : leastNonDivPrime (q13 (3 * k + 1) + q13 (3 * k)) = 2 := by
    apply q4; rw [hb1]; omega
  have hunused : ∀ i < 3 * k + 2, q13 i ≠ 4 * k + 4 := by
    intro i hi
    rcases eq_or_ne i 0 with rfl | hi0
    · change 1 ≠ _; omega
    · let j := (i - 1) / 3
      have hrem : (j ≤ k ∧ i = 3 * j + 1) ∨ (j < k ∧ i = 3 * j + 2) ∨ (j < k ∧ i = 3 * j + 3) := by omega
      rcases hrem with ⟨hj, hi1⟩ | ⟨hj, hi2⟩ | ⟨hj, hi3⟩
      · rw [hi1]
        rcases eq_or_lt_of_le hj with hjk | hlt
        · rw [hjk, hb1]; omega
        · rw [(ih j hlt).1]; omega
      · rw [hi2, (ih j hj).2.1]; omega
      · rw [hi3]; have := q45 (ih j hj); omega
  have hle : q13 (3 * k + 2) ≤ 4 * k + 4 := by
    apply q20 (by omega) hunused
    rw [hp2]; exact ⟨2 * k + 2, by omega⟩
  obtain ⟨hpos, hneq, hdvd⟩ := q19 (3 * k)
  rw [hp2] at hdvd
  change 0 < q13 (3 * k + 2) at hpos
  change 2 ∣ q13 (3 * k + 2) at hdvd
  by_contra hne
  have hlt : q13 (3 * k + 2) ≤ 4 * k + 2 := by omega
  set x := q13 (3 * k + 2)
  by_cases hx4 : x % 4 = 2
  · let j := (x - 2) / 4
    have hj : j ≤ k := by omega
    have hbj : q13 (3 * j + 1) = x := by
      rcases eq_or_lt_of_le hj with hjk | hltj
      · rw [hjk, hb1]; omega
      · rw [(ih j hltj).1]; omega
    exact hneq (3 * j + 1) (by omega) hbj
  · let j := (x - 4) / 4
    have hj : j < k := by omega
    have hbj : q13 (3 * j + 2) = x := by rw [(ih j hj).2.1]; omega
    exact hneq (3 * j + 2) (by omega) hbj

lemma q48 {k : ℕ} (ih : ∀ k' < k, q44 k')
    (hb1 : q13 (3 * k + 1) = 4 * k + 2) (hb2 : q13 (3 * k + 2) = 4 * k + 4)
    {x : ℕ} (hx0 : 0 < x) (hxe : x % 2 = 0) (hxle : x ≤ 4 * k + 4) :
    ∃ i < 3 * k + 3, q13 i = x := by
  by_cases hx4 : x % 4 = 2
  · let j := (x - 2) / 4
    have hj : j ≤ k := by omega
    refine ⟨3 * j + 1, by omega, ?_⟩
    rcases eq_or_lt_of_le hj with hjk | hlt
    · rw [hjk, hb1]; omega
    · rw [(ih j hlt).1]; omega
  · let j := (x - 4) / 4
    have hj : j ≤ k := by omega
    refine ⟨3 * j + 2, by omega, ?_⟩
    rcases eq_or_lt_of_le hj with hjk | hlt
    · rw [hjk, hb2]; omega
    · rw [(ih j hlt).2.1]; omega

lemma q49 {k : ℕ} (ih : ∀ k' < k, q44 k')
    (hb1 : q13 (3 * k + 1) = 4 * k + 2) (hb2 : q13 (3 * k + 2) = 4 * k + 4)
    {i : ℕ} (hi : i < 3 * k + 3) :
    (i = 0 ∧ q13 i = 1) ∨
    (∃ j ≤ k, (i = 3 * j + 1 ∧ q13 i = 4 * j + 2) ∨ (i = 3 * j + 2 ∧ q13 i = 4 * j + 4)) ∨
    (∃ j < k, i = 3 * j + 3 ∧ q44 j) := by
  rcases eq_or_ne i 0 with rfl | hi0
  · left; exact ⟨rfl, rfl⟩
  · right
    let j := (i - 1) / 3
    have hcases : (j ≤ k ∧ i = 3 * j + 1) ∨ (j ≤ k ∧ i = 3 * j + 2) ∨ (j < k ∧ i = 3 * j + 3) := by omega
    rcases hcases with ⟨hj, hi1⟩ | ⟨hj, hi2⟩ | ⟨hj, hi3⟩
    · left; refine ⟨j, hj, Or.inl ⟨hi1, ?_⟩⟩
      rw [hi1]
      rcases eq_or_lt_of_le hj with hjk | hlt
      · rw [hjk]; exact hb1
      · exact (ih j hlt).1
    · left; refine ⟨j, hj, Or.inr ⟨hi2, ?_⟩⟩
      rw [hi2]
      rcases eq_or_lt_of_le hj with hjk | hlt
      · rw [hjk]; exact hb2
      · exact (ih j hlt).2.1
    · right; exact ⟨j, hj, hi3, ih j hj⟩

lemma q50 {k : ℕ} (ih : ∀ k' < k, q44 k')
    {x : ℕ} (hx_odd : x % 2 = 1) (hx3 : 3 ∣ x)
    (hbound : (k % 3 = 1 ∧ x < 12 * (k / 3) + 3) ∨
              (k % 3 = 2 ∧ x < 12 * (k / 3) + 9) ∨
              (k % 3 = 0 ∧ x < 12 * (k / 3) - 3) ∨
              (k % 15 = 3 ∧ 1 ≤ k / 15 ∧ x ≤ 60 * (k / 15) + 9)) :
    ∃ i < 3 * k + 3, q13 i = x := by
  by_cases hx12 : x % 12 = 3
  · let j0 := x / 12
    let j := 3 * j0 + 1
    have hj_lt : j < k := by omega
    refine ⟨3 * j + 3, by omega, ?_⟩
    rw [(ih j hj_lt).2.2.1 (by omega)]
    unfold q36
    rw [if_pos (by omega)]
    omega
  · have hx12_9 : x % 12 = 9 := by omega
    let j0 := x / 12
    let j := 3 * j0 + 2
    have hj_lt : j < k := by omega
    refine ⟨3 * j + 3, by omega, ?_⟩
    rw [(ih j hj_lt).2.2.1 (by omega)]
    unfold q36
    rw [if_neg (by omega), if_pos (by omega)]
    omega

lemma q51 {k : ℕ} (ih : ∀ k' < k, q44 k')
    {x : ℕ} (hx_odd : x % 2 = 1) (hx5 : 5 ∣ x)
    (hbound : (k % 15 = 0 ∧ x < 60 * (k / 15) + 5) ∨
              (k % 15 = 6 ∧ x < 60 * (k / 15) + 25) ∨
              (k % 15 = 9 ∧ x < 60 * (k / 15) + 35) ∨
              (k % 15 = 12 ∧ x < 60 * (k / 15) + 55) ∨
              (k % 15 = 3 ∧ 1 ≤ k / 15 ∧ x ≤ 60 * (k / 15) + 5)) :
    ∃ i < 3 * k + 3, q13 i = x := by
  by_cases hx3 : 3 ∣ x
  · -- handled by mul3!
    by_cases hx12 : x % 12 = 3
    · let j := 3 * (x / 12) + 1
      have hj_lt : j < k := by omega
      refine ⟨3 * j + 3, by omega, ?_⟩
      rw [(ih j hj_lt).2.2.1 (by omega)]; unfold q36; rw [if_pos (by omega)]; omega
    · let j := 3 * (x / 12) + 2
      have hj_lt : j < k := by omega
      refine ⟨3 * j + 3, by omega, ?_⟩
      rw [(ih j hj_lt).2.2.1 (by omega)]; unfold q36; rw [if_neg (by omega), if_pos (by omega)]; omega
  · let r0 := x / 60
    have hrem : x % 60 = 5 ∨ x % 60 = 25 ∨ x % 60 = 35 ∨ x % 60 = 55 := by omega
    rcases hrem with hr5 | hr25 | hr35 | hr55
    · let j := 15 * r0
      have hj_lt : j < k := by omega
      refine ⟨3 * j + 3, by omega, ?_⟩
      rw [(ih j hj_lt).2.2.1 (by omega), q39]; omega
    · let j := 15 * r0 + 6
      have hj_lt : j < k := by omega
      refine ⟨3 * j + 3, by omega, ?_⟩
      rw [(ih j hj_lt).2.2.1 (by omega), q40]; omega
    · let j := 15 * r0 + 9
      have hj_lt : j < k := by omega
      refine ⟨3 * j + 3, by omega, ?_⟩
      rw [(ih j hj_lt).2.2.1 (by omega), q41]; omega
    · let j := 15 * r0 + 12
      have hj_lt : j < k := by omega
      refine ⟨3 * j + 3, by omega, ?_⟩
      rw [(ih j hj_lt).2.2.1 (by omega), q42]; omega

lemma q52 {k : ℕ} (ih : ∀ k' < k, q44 k')
    (hb1 : q13 (3 * k + 1) = 4 * k + 2) (hb2 : q13 (3 * k + 2) = 4 * k + 4)
    (hk : k % 15 ≠ 3) :
    ∀ i < 3 * k + 3, q13 i ≠ q36 k := by
  obtain ⟨hoddt_odd, hoddt_gt1, hoddt_ncop⟩ := q43 hk
  intro i hi heq
  rcases q49 ih hb1 hb2 hi with ⟨_, hb0⟩ | ⟨j, _, h1 | h2⟩ | ⟨j, hj, hi3, hj_inv⟩
  · omega
  · omega
  · omega
  · by_cases hj3 : j % 15 = 3
    · have hcop := (hj_inv.2.2.2 hj3).2.1
      rw [← hi3, heq] at hcop
      exact hoddt_ncop hcop
    · rw [hi3, hj_inv.2.2.1 hj3] at heq
      have hval : ∀ m, m % 15 ≠ 3 →
          (m % 3 = 1 ∧ q36 m = 12 * (m / 3) + 3) ∨
          (m % 3 = 2 ∧ q36 m = 12 * (m / 3) + 9) ∨
          (m % 15 = 0 ∧ q36 m = 60 * (m / 15) + 5) ∨
          (m % 15 = 6 ∧ q36 m = 60 * (m / 15) + 25) ∨
          (m % 15 = 9 ∧ q36 m = 60 * (m / 15) + 35) ∨
          (m % 15 = 12 ∧ q36 m = 60 * (m / 15) + 55) := by
        intro m hm; unfold q36; split_ifs <;> omega
      have h1 := hval j hj3
      have h2 := hval k hk
      omega

lemma q53 {k : ℕ} (ih : ∀ k' < k, q44 k')
    (hb1 : q13 (3 * k + 1) = 4 * k + 2) (hb2 : q13 (3 * k + 2) = 4 * k + 4)
    {i : ℕ} (hi : i < 3 * k + 3) (hgt1 : 1 < q13 i) (hcop : Nat.Coprime (q13 i) 30) :
    ∃ r', 15 * r' + 3 < k ∧ i = 3 * (15 * r' + 3) + 3 := by
  have hodd : q13 i % 2 = 1 := by
    by_contra he
    have h2 : 2 ∣ Nat.gcd (q13 i) 30 := Nat.dvd_gcd (by omega) (by decide)
    rw [Nat.coprime_iff_gcd_eq_one.1 hcop] at h2; omega
  rcases q49 ih hb1 hb2 hi with ⟨_, hb0⟩ | ⟨j, _, h1 | h2⟩ | ⟨j, hj, hi3, hj_inv⟩
  · omega
  · omega
  · omega
  · by_cases hj3 : j % 15 = 3
    · refine ⟨j / 15, by omega, by omega⟩
    · exfalso
      rw [hi3, hj_inv.2.2.1 hj3] at hcop
      exact (q43 hj3).2.2 hcop

theorem q54 (k : ℕ) : q44 k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hb1 : q13 (3 * k + 1) = 4 * k + 2 := q46 k ih
    have hb2 : q13 (3 * k + 2) = 4 * k + 4 := q47 k ih hb1
    have hsum : q13 (3 * k + 1 + 1) + q13 (3 * k + 1) = 8 * k + 6 := by
      have : 3 * k + 1 + 1 = 3 * k + 2 := by omega
      rw [this, hb2, hb1]; omega
    have hidx : 3 * k + 3 = (3 * k + 1) + 2 := by omega
    refine ⟨hb1, hb2, ?_, ?_⟩
    · intro hk_ne3
      by_cases hk3 : k % 3 = 1 ∨ k % 3 = 2
      · -- Case p = 3
        have hp3 : leastNonDivPrime (8 * k + 6) = 3 :=
          q5 (by omega) ⟨4 * k + 3, by omega⟩ (by omega)
        have hdvd_t : 3 ∣ q36 k := by unfold q36; split_ifs <;> omega
        have hpos_t : 0 < q36 k := by have := (q43 hk_ne3).2.1; omega
        have hle : q13 (3 * k + 3) ≤ q36 k := by
          rw [hidx]
          apply q20 hpos_t (q52 ih hb1 hb2 hk_ne3)
          rw [hsum, hp3]; exact hdvd_t
        obtain ⟨hpos, hneq, hdvd⟩ := q19 (3 * k + 1)
        rw [← hidx] at hpos hneq hdvd
        rw [hsum, hp3] at hdvd
        by_contra hne
        have hlt : q13 (3 * k + 3) < q36 k := by omega
        by_cases he : q13 (3 * k + 3) % 2 = 0
        · have hle_even : q13 (3 * k + 3) ≤ 4 * k + 4 := by
            unfold q36 at hlt; split_ifs at hlt <;> omega
          obtain ⟨i, hi, hbi⟩ := q48 ih hb1 hb2 hpos he hle_even
          exact hneq i hi hbi
        · have hodd : q13 (3 * k + 3) % 2 = 1 := by omega
          have hb_bound : (k % 3 = 1 ∧ q13 (3 * k + 3) < 12 * (k / 3) + 3) ∨
              (k % 3 = 2 ∧ q13 (3 * k + 3) < 12 * (k / 3) + 9) ∨
              (k % 3 = 0 ∧ q13 (3 * k + 3) < 12 * (k / 3) - 3) ∨
              (k % 15 = 3 ∧ 1 ≤ k / 15 ∧ q13 (3 * k + 3) ≤ 60 * (k / 15) + 9) := by
            rcases hk3 with h1 | h2
            · left; unfold q36 at hlt; rw [if_pos h1] at hlt; exact ⟨h1, hlt⟩
            · right; left; unfold q36 at hlt; rw [if_neg (by omega), if_pos h2] at hlt; exact ⟨h2, hlt⟩
          obtain ⟨i, hi, hbi⟩ := q50 ih hodd hdvd hb_bound
          exact hneq i hi hbi
      · -- Case p = 5 (k % 15 in {0, 6, 9, 12})
        have hk15 : k % 15 = 0 ∨ k % 15 = 6 ∨ k % 15 = 9 ∨ k % 15 = 12 := by omega
        have hp5 : leastNonDivPrime (8 * k + 6) = 5 :=
          q6 (by omega) ⟨4 * k + 3, by omega⟩ (by omega) (by omega)
        have hdvd_t : 5 ∣ q36 k := by unfold q36; split_ifs <;> omega
        have hpos_t : 0 < q36 k := by have := (q43 hk_ne3).2.1; omega
        have hle : q13 (3 * k + 3) ≤ q36 k := by
          rw [hidx]
          apply q20 hpos_t (q52 ih hb1 hb2 hk_ne3)
          rw [hsum, hp5]; exact hdvd_t
        obtain ⟨hpos, hneq, hdvd⟩ := q19 (3 * k + 1)
        rw [← hidx] at hpos hneq hdvd
        rw [hsum, hp5] at hdvd
        by_contra hne
        have hlt : q13 (3 * k + 3) < q36 k := by omega
        by_cases he : q13 (3 * k + 3) % 2 = 0
        · have hle_even : q13 (3 * k + 3) ≤ 4 * k + 4 := by
            rcases hdvd with ⟨t, ht⟩
            unfold q36 at hlt; split_ifs at hlt <;> omega
          obtain ⟨i, hi, hbi⟩ := q48 ih hb1 hb2 hpos he hle_even
          exact hneq i hi hbi
        · have hodd : q13 (3 * k + 3) % 2 = 1 := by omega
          have hb_bound : (k % 15 = 0 ∧ q13 (3 * k + 3) < 60 * (k / 15) + 5) ∨
              (k % 15 = 6 ∧ q13 (3 * k + 3) < 60 * (k / 15) + 25) ∨
              (k % 15 = 9 ∧ q13 (3 * k + 3) < 60 * (k / 15) + 35) ∨
              (k % 15 = 12 ∧ q13 (3 * k + 3) < 60 * (k / 15) + 55) ∨
              (k % 15 = 3 ∧ 1 ≤ k / 15 ∧ q13 (3 * k + 3) ≤ 60 * (k / 15) + 5) := by
            unfold q36 at hlt
            rcases hk15 with h0 | h6 | h9 | h12 <;> split_ifs at hlt <;> omega
          obtain ⟨i, hi, hbi⟩ := q51 ih hodd hdvd hb_bound
          exact hneq i hi hbi
    · -- Case k % 15 = 3 (p >= 7)
      intro hk3
      let r := k / 15
      have hk_eq : k = 15 * r + 3 := by omega
      have h8k6 : 8 * k + 6 = 30 * (4 * r + 1) := by omega
      set p := leastNonDivPrime (8 * k + 6)
      obtain ⟨hpos, hneq, hdvd⟩ := q19 (3 * k + 1)
      rw [← hidx] at hpos hneq hdvd
      rw [hsum] at hdvd
      have hp_pr : p.«Prime» := (q1 (by omega)).1
      have hp7 : 7 ≤ p := by
        dsimp [p]; rw [h8k6]
        exact q7 (by omega) ⟨4 * r + 1, rfl⟩
      have hgt1 : 1 < q13 (3 * k + 3) := by
        have hge : p ≤ q13 (3 * k + 3) := Nat.le_of_dvd hpos hdvd
        omega
      refine ⟨hdvd, ?_, hgt1⟩
      rcases eq_or_ne r 0 with hr0 | hr_ne0
      · -- Base case r = 0 (k = 3)
        have hk3_val : k = 3 := by omega
        have hp_eq7 : p = 7 := by
          have hle7 : p ≤ 7 := by
            dsimp [p]; rw [hk3_val]; exact q2 (by decide) (by decide)
          omega
        have h7_unused : ∀ i < 3 * k + 3, q13 i ≠ 7 := by
          intro i hi hbi
          obtain ⟨r', hr'_lt, _⟩ := q53 ih hb1 hb2 hi
            (by rw [hbi]; decide) (by rw [hbi]; decide)
          omega
        have hle7 : q13 (3 * k + 3) ≤ 7 := by
          rw [hidx]
          apply q20 (by decide) h7_unused
          rw [hsum]; change p ∣ 7; rw [hp_eq7]
        have hge7 : 7 ≤ q13 (3 * k + 3) := by
          have := Nat.le_of_dvd hpos hdvd; omega
        have hb_eq7 : q13 (3 * k + 3) = 7 := by omega
        rw [hb_eq7]; decide
      · -- Inductive case r >= 1
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr_ne0
        have hp_le : p ≤ 60 * r + 1 := by
          dsimp [p]; rw [h8k6]; exact q8 hr1
        set N := primorial (p - 1)
        set M := N / 30
        have h30_dvd : 30 ∣ N := by
          have h5 : primorial 5 = 30 := by decide
          rw [← h5]; exact primorial_dvd_primorial (by omega)
        have h30M : 30 * M = N := Nat.mul_div_cancel' h30_dvd
        have hN_dvd : N ∣ 30 * (4 * r + 1) := by
          rw [← h8k6]; exact q9 le_rfl
        have hM_dvd : M ∣ 4 * r + 1 := by
          rw [← h30M] at hN_dvd
          exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 30)).1 hN_dvd
        obtain ⟨U, hU_card, hU_spec⟩ := q33 hr1 hp_pr hp7 hp_le
        let C := U.image (fun u => u * p)
        have hC_card : r / M + 1 ≤ C.card := by
          have hinj_mul : Function.Injective (fun u => u * p) :=
            fun u1 u2 heq => Nat.mul_right_cancel hp_pr.pos heq
          rw [Finset.card_image_of_injective _ hinj_mul]
          exact hU_card
        let B := (Finset.range r).filter (fun r' => M ∣ 4 * r' + 1)
        have hB_card : B.card ≤ r / M := q35 hp7 hM_dvd
        -- Show C is not contained in B.image (fun r' => q13 (3 * (15 * r' + 3) + 3))
        let usedB := B.image (fun r' => q13 (3 * (15 * r' + 3) + 3))
        have husedB_card : usedB.card ≤ r / M :=
          (Finset.card_image_le).trans hB_card
        have hex_unused_C : ∃ x ∈ C, x ∉ usedB := by
          by_contra hall
          have hsub : C ⊆ usedB := fun x hx => by
            by_contra hxnot; exact hall ⟨x, hx, hxnot⟩
          have := Finset.card_le_card hsub
          omega
        obtain ⟨x, hxC, hx_not_B⟩ := hex_unused_C
        rcases Finset.mem_image.1 hxC with ⟨u, huU, rfl⟩
        obtain ⟨hu0, hucop, hule⟩ := hU_spec u huU
        have hx_cop30 : Nat.Coprime (u * p) 30 := by
          apply Nat.Coprime.mul_left
          · change Nat.Coprime N u at hucop
            rw [Nat.coprime_comm]
            rw [← h30M] at hucop
            exact (Nat.coprime_mul_iff_left.1 hucop).1
          · refine hp_pr.coprime_iff_not_dvd.2 (fun hd => ?_)
            rcases q34 hp_pr hd with h | h | h <;> omega
        have hx_unused : ∀ i < 3 * k + 3, q13 i ≠ u * p := by
          intro i hi hbi
          have hxgt1 : 1 < u * p := by nlinarith
          obtain ⟨r', hr'_lt, rfl⟩ :=
            q53 ih hb1 hb2 hi (by rw [hbi]; exact hxgt1) (by rw [hbi]; exact hx_cop30)
          have hr'_lt_r : r' < r := by omega
          have hr'_inv := ih (15 * r' + 3) hr'_lt
          obtain ⟨hdvd_r', _, _⟩ := hr'_inv.2.2.2 (by omega)
          rw [hbi] at hdvd_r'
          set pr' := leastNonDivPrime (8 * (15 * r' + 3) + 6)
          have hpr'_pr : pr'.Prime := (q1 (by omega)).1
          have hp_le_pr' : p ≤ pr' := by
            by_contra hlt_p
            have hle_p1 : pr' ≤ p - 1 := by omega
            have hpr'_dvd_N : pr' ∣ N := hpr'_pr.dvd_primorial_iff.2 hle_p1
            rcases hpr'_pr.dvd_mul.1 hdvd_r' with hpr'_u | hpr'_p
            · have hg1 : pr' ∣ Nat.gcd N u := Nat.dvd_gcd hpr'_dvd_N hpr'_u
              rw [Nat.coprime_iff_gcd_eq_one.1 hucop] at hg1
              have := Nat.le_of_dvd one_pos hg1
              have := hpr'_pr.two_le; omega
            · rcases hp_pr.eq_one_or_self_of_dvd pr' hpr'_p with h1 | heq_p
              · have := hpr'_pr.two_le; omega
              · omega
          have hN_dvd_r' : N ∣ 30 * (4 * r' + 1) := by
            have hsum_r' : 8 * (15 * r' + 3) + 6 = 30 * (4 * r' + 1) := by omega
            rw [← hsum_r']
            exact q9 hp_le_pr'
          have hM_dvd_r' : M ∣ 4 * r' + 1 := by
            rw [← h30M] at hN_dvd_r'
            exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 30)).1 hN_dvd_r'
          have hr'_in_B : r' ∈ B :=
            Finset.mem_filter.2 ⟨Finset.mem_range.2 hr'_lt_r, hM_dvd_r'⟩
          exact hx_not_B (Finset.mem_image.2 ⟨r', hr'_in_B, hbi⟩)
        have hle_b : q13 (3 * k + 3) ≤ 60 * r + 1 := by
          have hle_up : q13 (3 * k + 3) ≤ u * p := by
            rw [hidx]
            apply q20 (Nat.mul_pos hu0 hp_pr.pos) hx_unused
            rw [hsum]; exact dvd_mul_left p u
          exact hle_up.trans hule
        -- Now prove Coprime (q13 (3 * k + 3)) 30!
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hg_ne1
        obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd hg_ne1
        have hqb : q ∣ q13 (3 * k + 3) := dvd_trans hq_dvd (Nat.gcd_dvd_left _ _)
        have hq30 : q ∣ 30 := dvd_trans hq_dvd (Nat.gcd_dvd_right _ _)
        have hq235 : q = 2 ∨ q = 3 ∨ q = 5 := q34 hq_pr hq30
        by_cases he : q13 (3 * k + 3) % 2 = 0
        · obtain ⟨i, hi, hbi⟩ := q48 ih hb1 hb2 hpos he (by omega)
          exact hneq i hi hbi
        · have hodd : q13 (3 * k + 3) % 2 = 1 := by omega
          rcases hq235 with rfl | rfl | rfl
          · omega
          · obtain ⟨i, hi, hbi⟩ := q50 ih hodd hqb
              (Or.inr (Or.inr (Or.inr ⟨hk3, by omega, by omega⟩)))
            exact hneq i hi hbi
          · obtain ⟨i, hi, hbi⟩ := q51 ih hodd hqb
              (Or.inr (Or.inr (Or.inr (Or.inr ⟨hk3, by omega, by omega⟩))))
            exact hneq i hi hbi

lemma q55 {m : ℕ} (hm : 1 ≤ m) : ∃ i, q13 i = m := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · exact ⟨0, rfl⟩
  · by_cases heven : m % 2 = 0
    · by_cases hm4 : m % 4 = 2
      · let k := (m - 2) / 4
        exact ⟨3 * k + 1, by rw [(q54 k).1]; omega⟩
      · let k := (m - 4) / 4
        exact ⟨3 * k + 2, by rw [(q54 k).2.1]; omega⟩
    · set p := m.minFac
      have hp_pr : p.«Prime» := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      have hp3 : 3 ≤ p := by
        have h2 := hp_pr.two_le
        have hne2 : p ≠ 2 := fun h => by
          have : 2 ∣ m := h ▸ hp_dvd; omega
        omega
      set N := primorial (p - 1)
      have h2_dvd : 2 ∣ N := hp_pr.two_le |> fun _ =>
        Nat.«Prime».dvd_primorial_iff Nat.«prime_two» |>.2 (by omega)
      set Q := N / 2
      have h2Q : 2 * Q = N := Nat.mul_div_cancel' h2_dvd
      have hNpos : 0 < N := primorial_pos (p - 1)
      have hQpos : 0 < Q := by omega
      have hNsq : Squarefree N := squarefree_primorial (p - 1)
      have hQodd : Q % 2 = 1 := by
        by_contra hQe
        have h4N : 2 * 2 ∣ N := ⟨Q / 2, by omega⟩
        have := Nat.isUnit_iff.1 (hNsq 2 h4N); omega
      let k0 := if Q % 4 = 3 then (Q - 3) / 4 else (3 * Q - 3) / 4
      have hQ_dvd_k0 : Q ∣ 4 * k0 + 3 := by
        dsimp [k0]
        split_ifs with hQ4
        · exact ⟨1, by omega⟩
        · exact ⟨3, by omega⟩
      let ks : ℕ → ℕ := fun s =>
        if p ∣ 4 * (k0 + (p * s) * Q) + 3 then k0 + (p * s + 1) * Q else k0 + (p * s) * Q
      have hks_strict : ∀ s1 s2, s1 < s2 → ks s1 < ks s2 := by
        intro s1 s2 hlt
        dsimp [ks]
        have hps : p * s1 + 1 ≤ p * s2 := by
          have : p * (s1 + 1) ≤ p * s2 := Nat.mul_le_mul_left p hlt
          linarith
        split_ifs <;> nlinarith
      have hks_prime : ∀ s, leastNonDivPrime (8 * ks s + 6) = p := by
        intro s
        have hQ_dvd_s : Q ∣ 4 * ks s + 3 := by
          rcases hQ_dvd_k0 with ⟨c, hc⟩
          dsimp [ks]
          split_ifs
          · refine ⟨c + 4 * (p * s + 1), by ring_nf; linarith⟩
          · refine ⟨c + 4 * (p * s), by ring_nf; linarith⟩
        have hN_dvd_s : N ∣ 8 * ks s + 6 := by
          rcases hQ_dvd_s with ⟨d, hd⟩
          refine ⟨d, ?_⟩
          calc 8 * ks s + 6 = 2 * (4 * ks s + 3) := by omega
            _ = 2 * (Q * d) := by rw [hd]
            _ = (2 * Q) * d := by ring
            _ = N * d := by rw [h2Q]
        have hp_nd_4 : ¬ p ∣ 4 * ks s + 3 := by
          dsimp [ks]
          split_ifs with hps_dvd
          · intro hboth
            have hdiff : 4 * (k0 + (p * s + 1) * Q) + 3 =
                (4 * (k0 + p * s * Q) + 3) + 2 * (2 * Q) := by ring
            rw [h2Q] at hdiff
            have hp_2N : p ∣ 2 * N := (Nat.dvd_add_right hps_dvd).1 (hdiff ▸ hboth)
            rcases hp_pr.dvd_mul.1 hp_2N with hp2 | hpN
            · have := Nat.le_of_dvd (by decide) hp2; omega
            · have := hp_pr.dvd_primorial_iff.1 hpN; omega
          · exact hps_dvd
        have hp_nd : ¬ p ∣ 8 * ks s + 6 := by
          intro hd
          have : 8 * ks s + 6 = 2 * (4 * ks s + 3) := by omega
          rw [this] at hd
          rcases hp_pr.dvd_mul.1 hd with hp2 | hp4
          · have := Nat.le_of_dvd (by decide) hp2; omega
          · exact hp_nd_4 hp4
        apply le_antisymm (q2 hp_pr hp_nd)
        by_contra hlt_p
        set q := leastNonDivPrime (8 * ks s + 6)
        have h8pos : 0 < 8 * ks s + 6 := by omega
        obtain ⟨hq_pr, hq_nd⟩ := q1 h8pos
        have hqp1 : q ≤ p - 1 := by omega
        have hq_N : q ∣ N := hq_pr.dvd_primorial_iff.2 hqp1
        exact hq_nd (dvd_trans hq_N hN_dvd_s)
      by_contra hno
      have hall_ne : ∀ i, q13 i ≠ m := fun i h => hno ⟨i, h⟩
      let idx : ℕ → ℕ := fun s => 3 * ks s + 3
      have hidx_inj : Function.Injective (fun s => q13 (idx s)) := by
        intro s1 s2 heq
        have hi_eq : idx s1 = idx s2 := q21 heq
        dsimp [idx] at hi_eq
        rcases lt_trichotomy s1 s2 with h | rfl | h
        · have := hks_strict s1 s2 h; omega
        · rfl
        · have := hks_strict s2 s1 h; omega
      have hmem_Ico : ∀ s, q13 (idx s) ∈ Finset.Ico 1 m := by
        intro s
        have hk_inv := q54 (ks s)
        have hsum_s : q13 (3 * ks s + 1 + 1) + q13 (3 * ks s + 1) = 8 * ks s + 6 := by
          have : 3 * ks s + 1 + 1 = 3 * ks s + 2 := by omega
          rw [this, hk_inv.2.1, hk_inv.1]; omega
        have hle_m : q13 (idx s) ≤ m := by
          have : idx s = (3 * ks s + 1) + 2 := rfl
          rw [this]
          apply q20 (by omega) (fun i _ => hall_ne i)
          rw [hsum_s, hks_prime s]; exact hp_dvd
        have hpos_s : 0 < q13 (idx s) := q18 (idx s)
        have hne_m : q13 (idx s) ≠ m := hall_ne (idx s)
        exact Finset.mem_Ico.2 ⟨hpos_s, by omega⟩
      have hcard_le : ((Finset.range (m + 1)).image (fun s => q13 (idx s))).card ≤ (Finset.Ico 1 m).card :=
        Finset.card_le_card (by
          intro y hy
          rcases Finset.mem_image.1 hy with ⟨s, _, rfl⟩
          exact hmem_Ico s)
      rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_range, Nat.card_Ico] at hcard_le
      omega

theorem q56 : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    change 1 ≤ a n
    rw [q22 hn]
    exact q18 (n - 1)
  · intro n1 hn1 n2 hn2 heq
    change 1 ≤ n1 at hn1
    change 1 ≤ n2 at hn2
    rw [q22 hn1, q22 hn2] at heq
    have := q21 heq
    omega
  · intro m hm
    change 1 ≤ m at hm
    obtain ⟨i, rfl⟩ := q55 hm
    refine ⟨i + 1, ?_, ?_⟩
    · change 1 ≤ i + 1; omega
    · rw [q22 (by omega), Nat.add_sub_cancel]

end OMA.Proof_oeis_a361825

theorem OMA.solution : type_of% @OMA.S_oeis_a361825.main :=
  OMA.Proof_oeis_a361825.q56
