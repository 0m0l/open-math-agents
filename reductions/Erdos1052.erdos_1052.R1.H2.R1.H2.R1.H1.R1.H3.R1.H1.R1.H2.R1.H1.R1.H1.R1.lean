import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1

/-!
# Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1`

Built collaboratively via The HOMIES BOARD (Kevin, Neon, Codex, Fable, KimiK),
reducing hypothesis `H1` of our merged `#81044` (`a % 32 = 16`, `S = {3967, 65537, w}`,
`w ∈ {20809, 21031, 22531, 23011, 24391}`) by:
1. Tightening the no-31 forest packing (`16381` child `≥ 33548287` using `19423 ∈ P`,
   `F223` via `TreeCert 1769281`, `Fc9` via `TreeCert 2031103`, `Fm17` via `TreeCert 131071`,
   `Fhigh ≤ 100000029 / 10^8` for `S.card = 3` and `w ≥ 20809`, `F_65537` via `262147`
   and tail `≥ 8192 * 65537`), eliminating `w = 20809` and `w = 24391` outright.
2. Splitting the three surviving primes into single-prime children (`H1`: `w = 21031`,
   `H2`: `w = 22531`, `H3`: `w = 23011`), each with 12-14 forced simple primes in `P`
   (including `126943, 131071, 155383` in all three and `262147, 524287` in `H1` and `H3`).
3. Proving deep 2-adic valuation floors (`16 ∣ v 21031`, `32 ∣ v 22531` via `859841 ∣ 22531^16 + 1`,
   `16 ∣ v 23011`, plus higher `2 mod 3` and `< 2224` exclusions).
4. Proving pure simple-prime payment divisibilities for `3967 ^ (v 3967)` and `223` in all
   three children, and for `w ^ (v w)` in `H1` (`21031`) and `H2` (`22531`).
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1
-- Credit: @KevinBigham

namespace Erdos1052H1R1H1R1

open Finset

/- ### 1. Verified primes, arithmetic helpers, forest packing, and unitary-perfect setup -/


private lemma prime_3 : Nat.Prime 3 := by norm_num
private lemma prime_5 : Nat.Prime 5 := by norm_num
private lemma prime_7 : Nat.Prime 7 := by norm_num
private lemma prime_19 : Nat.Prime 19 := by norm_num
private lemma prime_31 : Nat.Prime 31 := by norm_num
private lemma prime_223 : Nat.Prime 223 := by norm_num
private lemma prime_607 : Nat.Prime 607 := by norm_num
private lemma prime_3967 : Nat.Prime 3967 := by norm_num
private lemma prime_7933 : Nat.Prime 7933 := by norm_num
private lemma prime_8191 : Nat.Prime 8191 := by norm_num
private lemma prime_19423 : Nat.Prime 19423 := by norm_num
private lemma prime_63487 : Nat.Prime 63487 := by norm_num
private lemma prime_126943 : Nat.Prime 126943 := by norm_num
private lemma prime_63463 : Nat.Prime 63463 := by norm_num
private lemma prime_131071 : Nat.Prime 131071 := by norm_num
private lemma prime_155383 : Nat.Prime 155383 := by norm_num

private lemma not_prime_of_mul {n a b : ℕ} (ha : 1 < a) (hb : 1 < b) (h : a * b = n) :
    ¬ n.Prime :=
  Nat.not_prime_of_dvd_of_lt ⟨b, h.symm⟩ ha (by nlinarith)

private lemma nat_cases_2 (t : ℕ) : t = 0 ∨ 1 ≤ t := by omega
private lemma nat_cases_3 (t : ℕ) : t = 0 ∨ t = 1 ∨ 2 ≤ t := by omega
private lemma nat_cases_4 (t : ℕ) : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t := by omega
private lemma nat_cases_5 (t : ℕ) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ 4 ≤ t := by omega
private lemma nat_cases_6 (t : ℕ) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ 5 ≤ t := by omega
private lemma nat_cases_7 (t : ℕ) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ 6 ≤ t := by omega
private lemma nat_cases_9 (t : ℕ) :
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ 8 ≤ t := by omega
private lemma nat_cases_16 (t : ℕ) :
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨
    t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ 15 ≤ t := by omega

private lemma prime_16381 : Nat.Prime 16381 := by norm_num
private lemma prime_524287 : Nat.Prime 524287 := by norm_num
private lemma prime_1048573 : Nat.Prime 1048573 := by norm_num

private lemma prime_65537 : Nat.Prime 65537 := by norm_num

private lemma prime_20809 : Nat.Prime 20809 := by norm_num
private lemma prime_21031 : Nat.Prime 21031 := by norm_num
private lemma prime_22531 : Nat.Prime 22531 := by norm_num
private lemma prime_23011 : Nat.Prime 23011 := by norm_num
private lemma prime_24391 : Nat.Prime 24391 := by norm_num

/- ### 2. Factor-2 and factor-4 telescoping bounds and elementary `∏ (1 + x)` inequality -/

private lemma ratio_anti {a b : ℚ} (hb : 0 < b) (hab : b ≤ a) :
    (a + 2) / (a + 1) ≤ (b + 2) / (b + 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma prod_ratio_le_aux (n : ℕ) {f : ℕ → ℚ} {y0 : ℚ}
    (hy0 : 0 < y0) (hf : ∀ i < n, (2 : ℚ) ^ i * y0 ≤ f i) :
    ∏ i ∈ Finset.range n, (f i + 2) / (f i + 1) ≤
      (2 : ℚ) ^ n * (y0 + 2) / ((2 : ℚ) ^ n * y0 + 2) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, pow_zero, one_mul]
    rw [div_self (by linarith)]
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hih := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hfn : (2 : ℚ) ^ n * y0 ≤ f n := hf n (Nat.lt_succ_self n)
    have hpos2 : (0 : ℚ) < (2 : ℚ) ^ n * y0 := by positivity
    have hstep : (f n + 2) / (f n + 1) ≤ ((2 : ℚ) ^ n * y0 + 2) / ((2 : ℚ) ^ n * y0 + 1) :=
      ratio_anti hpos2 hfn
    have hnonneg : (0 : ℚ) ≤ (f n + 2) / (f n + 1) := by
      have : (0 : ℚ) < f n := lt_of_lt_of_le hpos2 hfn
      positivity
    have hmul := mul_le_mul hih hstep hnonneg (by positivity)
    refine hmul.trans ?_
    have h1 : (0 : ℚ) < (2 : ℚ) ^ n * y0 + 2 := by linarith
    have h2 : (0 : ℚ) < (2 : ℚ) ^ n * y0 + 1 := by linarith
    have h3 : (0 : ℚ) < (2 : ℚ) ^ (n + 1) * y0 + 2 := by
      have : (0 : ℚ) < (2 : ℚ) ^ (n + 1) * y0 := by positivity
      linarith
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h1 h2) h3]
    apply le_of_eq
    rw [pow_succ]
    ring

private lemma prod_ratio_le_of_doubling {n : ℕ} {f : ℕ → ℚ} {y0 : ℚ}
    (hy0 : 0 < y0) (hf : ∀ i < n, (2 : ℚ) ^ i * y0 ≤ f i) :
    ∏ i ∈ Finset.range n, (f i + 2) / (f i + 1) ≤ (y0 + 2) / y0 := by
  refine (prod_ratio_le_aux n hy0 hf).trans ?_
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  rw [div_le_div_iff₀ (by nlinarith) hy0]
  nlinarith

private lemma prod_four_aux (m : ℕ) {z : ℚ} (hz : 2 ≤ z) :
    ∏ j ∈ Finset.range (m + 1), (3 * (4 : ℚ) ^ j * z - 1) / (3 * (4 : ℚ) ^ j * z - 4) =
      (3 * (4 : ℚ) ^ m * z - 1) / ((4 : ℚ) ^ m * (3 * z - 4)) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    have h4m : (1 : ℚ) ≤ (4 : ℚ) ^ m := one_le_pow₀ (by norm_num)
    have h4m1 : (1 : ℚ) ≤ (4 : ℚ) ^ (m + 1) := one_le_pow₀ (by norm_num)
    have h1 : (0 : ℚ) < (4 : ℚ) ^ m * (3 * z - 4) := by nlinarith
    have h2 : (0 : ℚ) < 3 * (4 : ℚ) ^ (m + 1) * z - 4 := by nlinarith
    have h3 : (0 : ℚ) < (4 : ℚ) ^ (m + 1) * (3 * z - 4) := by nlinarith
    rw [div_mul_div_comm, div_eq_div_iff (mul_pos h1 h2).ne' h3.ne']
    rw [pow_succ]
    ring

private lemma prod_four_le (n : ℕ) {z : ℚ} (hz : 2 ≤ z) :
    ∏ j ∈ Finset.range n, ((4 : ℚ) ^ j * z) / ((4 : ℚ) ^ j * z - 1) ≤
      (3 * z) / (3 * z - 4) := by
  cases n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    rw [one_le_div (by linarith)]
    linarith
  | succ m =>
    have hle1 : ∏ j ∈ Finset.range (m + 1), ((4 : ℚ) ^ j * z) / ((4 : ℚ) ^ j * z - 1) ≤
        ∏ j ∈ Finset.range (m + 1), (3 * (4 : ℚ) ^ j * z - 1) / (3 * (4 : ℚ) ^ j * z - 4) := by
      refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => ?_)
      · have h4j : (1 : ℚ) ≤ (4 : ℚ) ^ j := one_le_pow₀ (by norm_num)
        have : (0 : ℚ) < (4 : ℚ) ^ j * z - 1 := by nlinarith
        positivity
      · have h4j : (1 : ℚ) ≤ (4 : ℚ) ^ j := one_le_pow₀ (by norm_num)
        have h1 : (0 : ℚ) < (4 : ℚ) ^ j * z - 1 := by nlinarith
        have h2 : (0 : ℚ) < 3 * (4 : ℚ) ^ j * z - 4 := by nlinarith
        rw [div_le_div_iff₀ h1 h2]
        nlinarith
    refine hle1.trans ?_
    rw [prod_four_aux m hz]
    have h4m : (0 : ℚ) < (4 : ℚ) ^ m := by positivity
    have h3z : (0 : ℚ) < 3 * z - 4 := by linarith
    rw [div_le_div_iff₀ (mul_pos h4m h3z) h3z]
    nlinarith

private lemma one_le_prod_rat {α : Type*} [DecidableEq α]
    {s : Finset α} {f : α → ℚ} (h1 : ∀ x ∈ s, 1 ≤ f x) :
    1 ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h1 a (Finset.mem_insert_self a t)
    have ht1 := ih (fun x hx => h1 x (Finset.mem_insert_of_mem hx))
    nlinarith

private lemma prod_le_prod_of_subset_ge_one {α : Type*} [DecidableEq α]
    {s t : Finset α} {f : α → ℚ} (hst : s ⊆ t) (h1 : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hst]
  have hge : 1 ≤ ∏ x ∈ t \ s, f x :=
    one_le_prod_rat (fun x hx => h1 x (Finset.mem_sdiff.mp hx).1)
  have hnn : 0 ≤ ∏ x ∈ s, f x :=
    Finset.prod_nonneg (fun x hx => by linarith [h1 x (hst hx)])
  nlinarith

private lemma prod_le_prod_range_of_inj {α : Type*} [DecidableEq α]
    {s : Finset α} {N : ℕ} {g : α → ℕ} {u : α → ℚ} {v : ℕ → ℚ}
    (hg_lt : ∀ x ∈ s, g x < N)
    (hg_inj : Set.InjOn g s)
    (huv : ∀ x ∈ s, u x ≤ v (g x))
    (hu0 : ∀ x ∈ s, 0 ≤ u x)
    (hv1 : ∀ i < N, 1 ≤ v i) :
    ∏ x ∈ s, u x ≤ ∏ i ∈ Finset.range N, v i := by
  calc ∏ x ∈ s, u x
      ≤ ∏ x ∈ s, v (g x) := Finset.prod_le_prod hu0 huv
    _ = ∏ i ∈ s.image g, v i := (Finset.prod_image (by simpa [Set.InjOn] using hg_inj)).symm
    _ ≤ ∏ i ∈ Finset.range N, v i :=
        prod_le_prod_of_subset_ge_one
          (fun i hi => by
            rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
            exact Finset.mem_range.mpr (hg_lt x hx))
          (fun i hi => hv1 i (Finset.mem_range.mp hi))

private lemma prod_one_add_le_inv_one_sub_sum {α : Type*} [DecidableEq α]
    (s : Finset α) (x : α → ℚ)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hsum : ∑ i ∈ s, x i < 1) :
    ∏ i ∈ s, (1 + x i) ≤ 1 / (1 - ∑ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ x a := hx0 a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ x i := fun i hi => hx0 i (Finset.mem_insert_of_mem hi)
    have htsum_nn : 0 ≤ ∑ i ∈ t, x i := Finset.sum_nonneg ht0
    have hsum_ins : x a + ∑ i ∈ t, x i < 1 := by rwa [Finset.sum_insert ha] at hsum
    have htsum : ∑ i ∈ t, x i < 1 := by linarith
    have hih := ih ht0 htsum
    have hmul : (1 + x a) * ∏ i ∈ t, (1 + x i) ≤ (1 + x a) * (1 / (1 - ∑ i ∈ t, x i)) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    refine hmul.trans ?_
    have hd1 : 0 < 1 - ∑ i ∈ t, x i := by linarith
    have hd2 : 0 < 1 - (x a + ∑ i ∈ t, x i) := by linarith
    rw [mul_one_div, div_le_div_iff₀ hd1 hd2]
    nlinarith

/- ### 3. Refined 1-step forest-to-starts peeling -/

private lemma two_mul_le_succ_of_dvd {q p : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hd : q ∣ p + 1) : 2 * q ≤ p + 1 := by
  have h2p : 2 ∣ p + 1 := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨m + 1, by omega⟩
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2p hd)

private noncomputable def buildChain (A : Finset ℕ) : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | k + 1, x =>
    if h : ∃ p ∈ A, x ∣ p + 1 then
      x :: buildChain A k (Classical.choose h)
    else [x]

private lemma buildChain_spec (A : Finset ℕ)
    (hA_prime : ∀ p ∈ A, p.Prime ∧ 3 ≤ p) :
    ∀ k x, x ∈ A → (A.filter (· > x)).card ≤ k →
      let L := buildChain A k x
      ∃ hL : L ≠ [],
        L[0]'(List.length_pos_of_ne_nil hL) = x ∧
        (∀ y ∈ L, y ∈ A) ∧
        (∀ i, (hi : i + 1 < L.length) → L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) ∧
        (∀ p ∈ A, ¬ L.getLast hL ∣ p + 1) := by
  intro k
  induction k with
  | zero =>
    intro x hx hcard
    have hno : ∀ p ∈ A, ¬ x ∣ p + 1 := by
      intro p hp hd
      have h2 := two_mul_le_succ_of_dvd (hA_prime x hx).1 (hA_prime x hx).2
        (hA_prime p hp).1 (hA_prime p hp).2 hd
      have hgt : p > x := by have := (hA_prime x hx).2; omega
      have hmem : p ∈ A.filter (· > x) := Finset.mem_filter.mpr ⟨hp, hgt⟩
      have hpos := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    refine ⟨by simp [buildChain], rfl, ?_, ?_, ?_⟩
    · intro y hy
      simp only [buildChain, List.mem_singleton] at hy
      exact hy ▸ hx
    · intro i hi
      simp [buildChain] at hi
    · simpa [buildChain] using hno
  | succ k ih =>
    intro x hx hcard
    by_cases h : ∃ p ∈ A, x ∣ p + 1
    · set y := Classical.choose h
      have hyA : y ∈ A := (Classical.choose_spec h).1
      have hxy : x ∣ y + 1 := (Classical.choose_spec h).2
      have h2xy : 2 * x ≤ y + 1 :=
        two_mul_le_succ_of_dvd (hA_prime x hx).1 (hA_prime x hx).2
          (hA_prime y hyA).1 (hA_prime y hyA).2 hxy
      have hlt : x < y := by have := (hA_prime x hx).2; omega
      have hsub : A.filter (· > y) ⊂ A.filter (· > x) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨y, Finset.mem_filter.mpr ⟨hyA, hlt⟩, by simp⟩
        · intro z hz
          have ⟨hzA, hzy⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hzA, lt_trans hlt hzy⟩
      have hcard' : (A.filter (· > y)).card ≤ k := by
        have := Finset.card_lt_card hsub
        omega
      obtain ⟨hL', hhead', hmem', hstep', hlast'⟩ := ih y hyA hcard'
      have hdef : buildChain A (k + 1) x = x :: buildChain A k y := by
        simp [buildChain, h, y]
      refine ⟨by rw [hdef]; simp, ?_, ?_, ?_, ?_⟩
      · simp [hdef]
      · intro z hz
        rw [hdef] at hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hx
        · exact hmem' z hz'
      · intro i hi
        cases i with
        | zero =>
          simp only [hdef, List.getElem_cons_zero, List.getElem_cons_succ, hhead']
          exact ⟨hxy, h2xy⟩
        | succ j =>
          simp only [hdef, List.getElem_cons_succ]
          exact hstep' j (by simpa [hdef] using hi)
      · intro p hp
        have hgl : (buildChain A (k + 1) x).getLast (by rw [hdef]; simp) =
            (buildChain A k y).getLast hL' := by
          simp [hdef, List.getLast_cons hL']
        rw [hgl]
        exact hlast' p hp
    · have hdef : buildChain A (k + 1) x = [x] := by simp [buildChain, h]
      refine ⟨by rw [hdef]; simp, by simp [hdef], ?_, ?_, ?_⟩
      · intro z hz
        rw [hdef, List.mem_singleton] at hz
        exact hz ▸ hx
      · intro i hi
        simp [hdef] at hi
      · intro p hp hd
        have hgl : (buildChain A (k + 1) x).getLast (by rw [hdef]; simp) = x := by
          simp [hdef]
        rw [hgl] at hd
        exact h ⟨p, hp, hd⟩

private lemma chain_doubling {L : List ℕ} (hL : L ≠ [])
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1) :
    ∀ i, (hi : i < L.length) →
      2 ^ i * (L[0]'(List.length_pos_of_ne_nil hL) - 1) ≤ L[i] - 1 := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have hi' : i < L.length := Nat.lt_of_succ_lt hi
    have hprev := ih hi'
    have hs := hstep i hi
    have hli : 3 ≤ L[i] := hge3 _ (List.getElem_mem hi')
    have hli1 : 3 ≤ L[i + 1] := hge3 _ (List.getElem_mem hi)
    have h2 : 2 * (L[i] - 1) ≤ L[i + 1] - 1 := by omega
    calc 2 ^ (i + 1) * (L[0]'(List.length_pos_of_ne_nil hL) - 1)
        = 2 * (2 ^ i * (L[0]'(List.length_pos_of_ne_nil hL) - 1)) := by ring
      _ ≤ 2 * (L[i] - 1) := Nat.mul_le_mul_left 2 hprev
      _ ≤ L[i + 1] - 1 := h2

private lemma chain_strictMono {L : List ℕ}
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1) :
    ∀ i j, (hi : i < L.length) → (hj : j < L.length) → i < j → L[i] < L[j] := by
  intro i j hi hj hij
  induction j with
  | zero => omega
  | succ j ih =>
    have hj' : j < L.length := Nat.lt_of_succ_lt hj
    have hs := hstep j hj
    have hlj : 3 ≤ L[j] := hge3 _ (List.getElem_mem hj')
    have hlt1 : L[j] < L[j + 1] := by omega
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
    · exact lt_trans (ih hj' hlt) hlt1
    · exact hlt1

private lemma chain_prod_le {L : List ℕ} (hL : L ≠ [])
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1) :
    ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤
      ((L[0]'(List.length_pos_of_ne_nil hL) : ℚ) + 1) /
        ((L[0]'(List.length_pos_of_ne_nil hL) : ℚ) - 1) := by
  have hLpos : 0 < L.length := List.length_pos_of_ne_nil hL
  have hnodup : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    ext
    dsimp only at heq ⊢
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (chain_strictMono hge3 hstep i j hi hj hlt) heq
    · exact ne_of_gt (chain_strictMono hge3 hstep j i hj hi hgt) heq
  have hfin_eq : ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p =
      ∏ i ∈ Finset.range L.length, ((L.getD i 0 : ℚ) + 1) / (L.getD i 0 : ℚ) := by
    rw [List.prod_toFinset _ hnodup]
    clear hnodup hge3 hstep hL hLpos
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [Finset.prod_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, mul_comm]
      rw [ih]
  rw [hfin_eq]
  have hx0_ge3 : 3 ≤ L[0]'hLpos := hge3 _ (List.getElem_mem hLpos)
  have hy0 : (0 : ℚ) < (L[0]'hLpos : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (L[0]'hLpos : ℚ) := by exact_mod_cast hx0_ge3
    linarith
  have hcongr : ∏ i ∈ Finset.range L.length, ((L.getD i 0 : ℚ) + 1) / (L.getD i 0 : ℚ) =
      ∏ i ∈ Finset.range L.length, (((L.getD i 0 : ℚ) - 1) + 2) / (((L.getD i 0 : ℚ) - 1) + 1) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    ring
  rw [hcongr]
  have hdbl := chain_doubling hL hge3 hstep
  have hle := prod_ratio_le_of_doubling (n := L.length)
    (f := fun i => (L.getD i 0 : ℚ) - 1) (y0 := (L[0]'hLpos : ℚ) - 1) hy0 (fun i hi => by
      have hget : L.getD i 0 = L[i] := List.getD_eq_getElem _ _ hi
      rw [hget]
      have h1 := hdbl i hi
      have hli : 3 ≤ L[i] := hge3 _ (List.getElem_mem hi)
      have h1q : ((2 ^ i * (L[0]'hLpos - 1) : ℕ) : ℚ) ≤ ((L[i] - 1 : ℕ) : ℚ) := by exact_mod_cast h1
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_sub (by omega : 1 ≤ L[0]'hLpos), Nat.cast_sub (by omega : 1 ≤ L[i]),
        Nat.cast_one] at h1q
      exact h1q)
  refine hle.trans_eq ?_
  ring

private lemma chain_prod_le_refined {L : List ℕ} (hL : L ≠ []) {c_lb : ℕ} (hc3 : 3 ≤ c_lb)
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1)
    (hnext : ∀ (h1 : 1 < L.length), c_lb ≤ L[1]'h1) :
    ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤
      (((L[0]'(List.length_pos_of_ne_nil hL) : ℚ) + 1) / (L[0]'(List.length_pos_of_ne_nil hL) : ℚ)) *
        (((c_lb : ℚ) + 1) / ((c_lb : ℚ) - 1)) := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons x rest =>
    cases rest with
    | nil =>
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
        Finset.prod_empty, mul_one, List.getElem_cons_zero]
      have hx3 : (3 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hge3 x (by simp)
      have hc3q : (3 : ℚ) ≤ (c_lb : ℚ) := by exact_mod_cast hc3
      have hge1 : (1 : ℚ) ≤ ((c_lb : ℚ) + 1) / ((c_lb : ℚ) - 1) := by
        rw [one_le_div (by linarith)]; linarith
      have hnn : (0 : ℚ) ≤ ((x : ℚ) + 1) / (x : ℚ) := by positivity
      calc ((x : ℚ) + 1) / (x : ℚ)
          = (((x : ℚ) + 1) / (x : ℚ)) * 1 := (mul_one _).symm
        _ ≤ (((x : ℚ) + 1) / (x : ℚ)) * (((c_lb : ℚ) + 1) / ((c_lb : ℚ) - 1)) :=
            mul_le_mul_of_nonneg_left hge1 hnn
    | cons y rest' =>
      have hy_ge : c_lb ≤ y := by
        have h1 : 1 < (x :: y :: rest').length := by simp
        have := hnext h1
        simpa using this
      set R := y :: rest'
      have hRne : R ≠ [] := List.cons_ne_nil _ _
      have hx_not_R : x ∉ R.toFinset := by
        intro hxR
        have hxR' : x ∈ R := List.mem_toFinset.mp hxR
        obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hxR'
        have hj' : j + 1 < (x :: y :: rest').length := by
          dsimp only [R] at hj; simp only [List.length_cons] at hj ⊢; omega
        have hlt := chain_strictMono hge3 hstep 0 (j + 1) (by simp) hj' (by omega)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
        exact ne_of_lt hlt hj_eq.symm
      rw [List.toFinset_cons, Finset.prod_insert hx_not_R]
      have hR_prod : ∏ p ∈ R.toFinset, ((p : ℚ) + 1) / p ≤ ((y : ℚ) + 1) / ((y : ℚ) - 1) := by
        have hcp := chain_prod_le (L := R) hRne (fun u hu => hge3 u (List.mem_cons_of_mem x hu))
          (fun i hi => by
            have := hstep (i + 1) (by simp [R] at hi ⊢; omega)
            simpa [R] using this)
        simpa [R] using hcp
      have hy_le : ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ ((c_lb : ℚ) + 1) / ((c_lb : ℚ) - 1) := by
        have hc3q : (3 : ℚ) ≤ (c_lb : ℚ) := by exact_mod_cast hc3
        have hyq : (c_lb : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy_ge
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have hxnn : (0 : ℚ) ≤ ((x : ℚ) + 1) / (x : ℚ) := by
        have : (3 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hge3 x (by simp)
        positivity
      simp only [List.getElem_cons_zero]
      exact mul_le_mul_of_nonneg_left (hR_prod.trans hy_le) hxnn

private lemma forest_prod_le_refined {A : Finset ℕ} {cap : ℕ → ℚ}
    (hA_prime : ∀ p ∈ A, p.Prime ∧ 3 ≤ p)
    (hA_uniq : ∀ q ∈ A, ∀ p₁ ∈ A, ∀ p₂ ∈ A, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hcap1 : ∀ s ∈ A, 1 ≤ cap s)
    (hcap_chain : ∀ L : List ℕ, (hL : L ≠ []) → (∀ y ∈ L, y ∈ A) →
      (∀ i, (hi : i + 1 < L.length) → L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) →
      ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ cap (L[0]'(List.length_pos_of_ne_nil hL))) :
    ∏ p ∈ A, ((p : ℚ) + 1) / p ≤
      ∏ s ∈ A.filter (fun s => ∀ r ∈ A, ¬ r ∣ s + 1), cap s := by
  classical
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | h m ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    · set s := A.min' hne
      have hsA : s ∈ A := Finset.min'_mem A hne
      have hsStart : s ∈ A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1) := by
        refine Finset.mem_filter.mpr ⟨hsA, fun r hr hd => ?_⟩
        have h2 := two_mul_le_succ_of_dvd (hA_prime r hr).1 (hA_prime r hr).2
          (hA_prime s hsA).1 (hA_prime s hsA).2 hd
        have hle := Finset.min'_le A r hr
        have hr3 := (hA_prime r hr).2
        omega
      obtain ⟨hL, hhead, hmemL, hstepL, hlastL⟩ :=
        buildChain_spec A hA_prime (A.filter (· > s)).card s hsA le_rfl
      set L := buildChain A (A.filter (· > s)).card s
      set C := L.toFinset
      have hCA : C ⊆ A := fun y hy => hmemL y (List.mem_toFinset.mp hy)
      have hsC : s ∈ C := by
        rw [List.mem_toFinset, ← hhead]
        exact List.getElem_mem (List.length_pos_of_ne_nil hL)
      set A' := A \ C
      have hA'sub : A' ⊆ A := Finset.sdiff_subset
      have hcard' : A'.card < m := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hCA ⟨s, hsC⟩)
      have hIH := ih A'.card hcard'
        (fun p hp => hA_prime p (hA'sub hp))
        (fun q hq p₁ hp₁ p₂ hp₂ => hA_uniq q (hA'sub hq) p₁ (hA'sub hp₁) p₂ (hA'sub hp₂))
        (fun u hu => hcap1 u (hA'sub hu))
        (fun L' hL' hmem' hstep' => hcap_chain L' hL' (fun y hy => hA'sub (hmem' y hy)) hstep')
        rfl
      have hchain : ∏ p ∈ C, ((p : ℚ) + 1) / p ≤ cap s := by
        have := hcap_chain L hL hmemL hstepL
        rwa [hhead] at this
      have hstarts_sub : A'.filter (fun u => ∀ r ∈ A', ¬ r ∣ u + 1) ⊆
          (A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1)).erase s := by
        intro u hu
        have ⟨huA', huNo⟩ := Finset.mem_filter.mp hu
        have ⟨huA, huNC⟩ := Finset.mem_sdiff.mp huA'
        refine Finset.mem_erase.mpr ⟨fun h => huNC (h ▸ hsC), Finset.mem_filter.mpr ⟨huA, ?_⟩⟩
        intro r hrA hdru
        by_cases hrC : r ∈ C
        · have hrL : r ∈ L := List.mem_toFinset.mp hrC
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrL
          by_cases hi1 : i + 1 < L.length
          · have hd1 : L[i] ∣ L[i + 1] + 1 := (hstepL i hi1).1
            have hLi1A : L[i + 1] ∈ A := hmemL _ (List.getElem_mem hi1)
            have heq := hA_uniq L[i] hrA u huA L[i + 1] hLi1A hdru hd1
            exact huNC (List.mem_toFinset.mpr (heq ▸ List.getElem_mem hi1))
          · have hilast : i = L.length - 1 := by omega
            have hgl : L[i] = L.getLast hL := by
              rw [List.getLast_eq_getElem]
              congr 1
            exact hlastL u huA (hgl ▸ hdru)
        · exact huNo r (Finset.mem_sdiff.mpr ⟨hrA, hrC⟩) hdru
      have hst_ge1 : ∀ t ∈ (A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1)).erase s, 1 ≤ cap t := by
        intro t ht
        exact hcap1 t (Finset.mem_filter.mp (Finset.mem_of_mem_erase ht)).1
      have hprod_st := prod_le_prod_of_subset_ge_one hstarts_sub hst_ge1
      have hprod_split : ∏ p ∈ A, ((p : ℚ) + 1) / p =
          (∏ p ∈ C, ((p : ℚ) + 1) / p) * (∏ p ∈ A', ((p : ℚ) + 1) / p) := by
        rw [mul_comm, Finset.prod_sdiff hCA]
      rw [hprod_split]
      have hnnA' : 0 ≤ ∏ p ∈ A', ((p : ℚ) + 1) / p :=
        Finset.prod_nonneg (fun p _ => by positivity)
      have hnnS : 0 ≤ cap s := le_trans zero_le_one (hcap1 s hsA)
      calc (∏ p ∈ C, ((p : ℚ) + 1) / p) * (∏ p ∈ A', ((p : ℚ) + 1) / p)
          ≤ cap s * (∏ u ∈ A'.filter (fun u => ∀ r ∈ A', ¬ r ∣ u + 1), cap u) :=
            mul_le_mul hchain hIH hnnA' hnnS
        _ ≤ cap s * (∏ u ∈ (A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1)).erase s, cap u) :=
            mul_le_mul_of_nonneg_left hprod_st hnnS
        _ = ∏ u ∈ A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1), cap u :=
            Finset.mul_prod_erase _ cap hsStart

/- ### 4. Factor-4 fiber bounds, `S`-weight bounds, and finite smooth Euler sum -/

private lemma odd_exp_of_mod_three {e m x : ℕ} (hx : x % 3 = 1) (hm : m % 3 = 1)
    (heq : x + 1 = 2 ^ e * m) : Odd e := by
  by_contra hnot
  rw [Nat.not_odd_iff_even] at hnot
  obtain ⟨t, rfl⟩ := hnot
  have h2t : 2 ^ (t + t) % 3 = 1 := by
    have : 2 ^ (t + t) = 4 ^ t := by rw [← two_mul, pow_mul]; norm_num
    rw [this, Nat.pow_mod]; simp
  have hl : (x + 1) % 3 = 2 := by omega
  have hr : (2 ^ (t + t) * m) % 3 = 1 := by rw [Nat.mul_mod, h2t, hm]
  omega

private lemma even_exp_of_mod_three {e m x : ℕ} (hx : x % 3 = 1) (hm : m % 3 = 2)
    (heq : x + 1 = 2 ^ e * m) : Even e := by
  by_contra hnot
  rw [Nat.not_even_iff_odd] at hnot
  obtain ⟨t, rfl⟩ := hnot
  have h2t : 2 ^ (2 * t + 1) % 3 = 2 := by
    have : 2 ^ (2 * t + 1) = 4 ^ t * 2 := by rw [pow_succ, pow_mul]; norm_num
    rw [this, Nat.mul_mod, Nat.pow_mod]; simp
  have hl : (x + 1) % 3 = 2 := by omega
  have hr : (2 ^ (2 * t + 1) * m) % 3 = 1 := by rw [Nat.mul_mod, h2t, hm]
  omega

private lemma factor4_fiber_bound {F : Finset ℕ} {z0 : ℕ} (hz0 : 2 ≤ z0)
    (hF : ∀ s ∈ F, ∃ j : ℕ, s + 1 = 2 * 4 ^ j * z0) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (3 * (z0 : ℚ)) / (3 * (z0 : ℚ) - 4) := by
  classical
  let idx : ℕ → ℕ := fun s => if h : ∃ j : ℕ, s + 1 = 2 * 4 ^ j * z0 then Classical.choose h else 0
  have hidx_spec : ∀ s ∈ F, s + 1 = 2 * 4 ^ (idx s) * z0 := fun s hs => by
    have hex := hF s hs
    simpa [idx, hex] using Classical.choose_spec hex
  let N := F.sup idx + 1
  let v : ℕ → ℚ := fun j => ((4 : ℚ) ^ j * (z0 : ℚ)) / ((4 : ℚ) ^ j * (z0 : ℚ) - 1)
  have hle_range : ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ ∏ j ∈ Finset.range N, v j := by
    refine prod_le_prod_range_of_inj (g := idx) (u := fun s => ((s : ℚ) + 1) / ((s : ℚ) - 1))
      (v := v) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      have hsup : idx s ≤ F.sup idx := Finset.le_sup (f := idx) hs
      omega
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 := hidx_spec s₁ hs₁
      have h2 := hidx_spec s₂ hs₂
      rw [heq] at h1
      omega
    · intro s hs
      have hnat := hidx_spec s hs
      have hq : (s : ℚ) + 1 = 2 * ((4 : ℚ) ^ (idx s) * (z0 : ℚ)) := by
        have : ((s + 1 : ℕ) : ℚ) = ((2 * 4 ^ (idx s) * z0 : ℕ) : ℚ) := by exact_mod_cast hnat
        push_cast at this
        linarith
      have hsub : (s : ℚ) - 1 = 2 * ((4 : ℚ) ^ (idx s) * (z0 : ℚ) - 1) := by linarith
      dsimp only [v]
      rw [hq, hsub]
      apply le_of_eq
      have h4j : (1 : ℚ) ≤ (4 : ℚ) ^ (idx s) := one_le_pow₀ (by norm_num)
      have hz0q : (2 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz0
      have hpos : (0 : ℚ) < (4 : ℚ) ^ (idx s) * (z0 : ℚ) - 1 := by nlinarith
      rw [div_eq_div_iff (by linarith) hpos.ne']
      ring
    · intro s hs
      have hnat := hidx_spec s hs
      have h4j : 1 ≤ 4 ^ (idx s) := Nat.one_le_pow _ _ (by norm_num)
      have hs3 : 3 ≤ s := by nlinarith
      have : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs3
      have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
      positivity
    · intro j _
      dsimp only [v]
      have h4j : (1 : ℚ) ≤ (4 : ℚ) ^ j := one_le_pow₀ (by norm_num)
      have hz0q : (2 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz0
      rw [one_le_div (by nlinarith)]
      linarith
  refine hle_range.trans ?_
  exact prod_four_le N (by exact_mod_cast hz0)

private lemma qr_fiber_bound {F : Finset ℕ} {M : ℕ} (hM : 8 ≤ M)
    (hF : ∀ s ∈ F, s + 1 = 2 ^ ((s + 1).factorization 2) * M ∧ 1 ≤ (s + 1).factorization 2) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (M : ℚ) / ((M : ℚ) - 2) := by
  let N := F.sup (fun s : ℕ => (s + 1).factorization 2) + 1
  let v : ℕ → ℚ := fun i => (((2 ^ i * M - 2 : ℕ) : ℚ) + 2) / (((2 ^ i * M - 2 : ℕ) : ℚ) + 1)
  have hge8 : ∀ i : ℕ, 8 ≤ 2 ^ i * M := fun i => by
    have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    nlinarith
  have hle_range : ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ ∏ i ∈ Finset.range N, v i := by
    refine prod_le_prod_range_of_inj
      (g := fun s : ℕ => (s + 1).factorization 2 - 1)
      (u := fun s : ℕ => ((s : ℚ) + 1) / ((s : ℚ) - 1))
      (v := v) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      have hsup : (s + 1).factorization 2 ≤ F.sup (fun x : ℕ => (x + 1).factorization 2) :=
        Finset.le_sup (f := fun x : ℕ => (x + 1).factorization 2) hs
      omega
    · intro s₁ hs₁ s₂ hs₂ heq
      dsimp only at heq
      have h1 := hF s₁ hs₁
      have h2 := hF s₂ hs₂
      have hf : (s₁ + 1).factorization 2 = (s₂ + 1).factorization 2 := by omega
      have : s₁ + 1 = s₂ + 1 := by rw [h1.1, h2.1, hf]
      omega
    · intro s hs
      obtain ⟨hpow, hge1⟩ := hF s hs
      set i := (s + 1).factorization 2 - 1
      have hs_eq : (s : ℚ) + 1 = 2 * ((2 ^ i * M : ℕ) : ℚ) := by
        have hnat : s + 1 = 2 * (2 ^ i * M) := by
          rw [hpow, ← mul_assoc, ← pow_succ']
          congr 2; omega
        exact_mod_cast hnat
      have hs_sub : (s : ℚ) - 1 = 2 * (((2 ^ i * M : ℕ) : ℚ) - 1) := by linarith
      dsimp only [v]
      rw [Nat.cast_sub (by have := hge8 i; omega : 2 ≤ 2 ^ i * M), Nat.cast_ofNat]
      rw [hs_eq, hs_sub]
      apply le_of_eq
      have h8q : (8 : ℚ) ≤ ((2 ^ i * M : ℕ) : ℚ) := by exact_mod_cast hge8 i
      rw [div_eq_div_iff (by linarith) (by linarith)]
      ring
    · intro s hs
      obtain ⟨hpow, _⟩ := hF s hs
      have h8s : 8 ≤ s + 1 := by
        rw [hpow]
        have : 1 ≤ 2 ^ (s + 1).factorization 2 := Nat.one_le_two_pow
        nlinarith
      have hs7 : (7 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (show 7 ≤ s by omega)
      have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
      positivity
    · intro i _
      dsimp only [v]
      have : (0 : ℚ) ≤ ((2 ^ i * M - 2 : ℕ) : ℚ) := by positivity
      rw [one_le_div (by linarith)]
      linarith
  refine hle_range.trans ?_
  have hy0 : (0 : ℚ) < (M : ℚ) - 2 := by
    have : (8 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
    linarith
  have hres := prod_ratio_le_of_doubling (n := N)
    (f := fun i => ((2 ^ i * M - 2 : ℕ) : ℚ))
    (y0 := (M : ℚ) - 2) hy0 (fun i _ => by
      have hnat : 2 ^ i * (M - 2) ≤ 2 ^ i * M - 2 := by
        have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
        have hmul : 2 ^ i * (M - 2) + 2 ^ i * 2 = 2 ^ i * M := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 2 ≤ M)]
        omega
      have hq : ((2 ^ i * (M - 2) : ℕ) : ℚ) ≤ ((2 ^ i * M - 2 : ℕ) : ℚ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_sub (by omega : 2 ≤ M), Nat.cast_ofNat] at hq
      exact hq)
  refine hres.trans_eq ?_
  ring

private lemma geom_sum_inv_le (w N : ℕ) (hw : 2 ≤ w) :
    ∑ k ∈ Finset.range N, (1 : ℚ) / ((w : ℚ) ^ k) ≤ (w : ℚ) / ((w : ℚ) - 1) := by
  have hwq : (2 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw
  have hne : (1 / (w : ℚ)) ≠ 1 := by
    intro h
    have : (1 : ℚ) = (w : ℚ) := by
      have := (div_eq_iff (by linarith : (w : ℚ) ≠ 0)).mp h
      linarith
    linarith
  have hcongr : ∑ k ∈ Finset.range N, (1 : ℚ) / ((w : ℚ) ^ k) =
      ∑ k ∈ Finset.range N, (1 / (w : ℚ)) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_div_pow]
  rw [hcongr, geom_sum_eq hne]
  have hnn : (0 : ℚ) ≤ (1 / (w : ℚ)) ^ N := by positivity
  have hden : 1 / (w : ℚ) - 1 = -(((w : ℚ) - 1) / (w : ℚ)) := by
    field_simp [show (w : ℚ) ≠ 0 by linarith]
    ring
  have hnum : (1 / (w : ℚ)) ^ N - 1 ≥ -1 := by linarith
  have hpos : (0 : ℚ) < ((w : ℚ) - 1) / (w : ℚ) := by
    apply div_pos <;> linarith
  rw [hden, div_neg]
  have hle : (1 - (1 / (w : ℚ)) ^ N) / (((w : ℚ) - 1) / (w : ℚ)) ≤
      1 / (((w : ℚ) - 1) / (w : ℚ)) :=
    div_le_div_of_nonneg_right (by linarith) hpos.le
  have hneg : -(((1 / (w : ℚ)) ^ N - 1) / (((w : ℚ) - 1) / (w : ℚ))) =
      (1 - (1 / (w : ℚ)) ^ N) / (((w : ℚ) - 1) / (w : ℚ)) := by ring
  rw [hneg]
  refine hle.trans_eq ?_
  rw [one_div_div]

private lemma smooth_sum_le (T : Finset ℕ) (hT : ∀ w ∈ T, w.Prime) (N : ℕ) :
    ∀ K : Finset ℕ,
      (∀ M ∈ K, 0 < M ∧ (∀ r, r.Prime → r ∣ M → r ∈ T) ∧ ∀ w ∈ T, M.factorization w < N) →
      ∑ M ∈ K, (1 : ℚ) / (M : ℚ) ≤ ∏ w ∈ T, ((w : ℚ) / ((w : ℚ) - 1)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro K hK
    have hKsub : K ⊆ ({1} : Finset ℕ) := by
      intro M hM
      rw [Finset.mem_singleton]
      by_contra hne
      obtain ⟨r, hrp, hrdvd⟩ := Nat.exists_prime_and_dvd hne
      have := (hK M hM).2.1 r hrp hrdvd
      simp at this
    calc ∑ M ∈ K, (1 : ℚ) / (M : ℚ)
        ≤ ∑ M ∈ ({1} : Finset ℕ), (1 : ℚ) / (M : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hKsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
      _ = ∏ w ∈ (∅ : Finset ℕ), ((w : ℚ) / ((w : ℚ) - 1)) := by simp
  | insert w T hw ih =>
    intro K hK
    have hwp : w.Prime := hT w (Finset.mem_insert_self w T)
    have hT' : ∀ u ∈ T, u.Prime := fun u hu => hT u (Finset.mem_insert_of_mem hu)
    have hmaps : ∀ M ∈ K, M.factorization w ∈ Finset.range N := fun M hM =>
      Finset.mem_range.mpr ((hK M hM).2.2 w (Finset.mem_insert_self w T))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.prod_insert hw]
    have hstep : ∀ k ∈ Finset.range N,
        ∑ M ∈ K.filter (fun M => M.factorization w = k), (1 : ℚ) / (M : ℚ) ≤
          ((1 : ℚ) / ((w : ℚ) ^ k)) * ∏ u ∈ T, ((u : ℚ) / ((u : ℚ) - 1)) := by
      intro k _
      set Fk := K.filter (fun M => M.factorization w = k)
      set Kk := Fk.image (fun M => M / w ^ k)
      have hinj : Set.InjOn (fun M => M / w ^ k) Fk := by
        intro M₁ hM₁ M₂ hM₂ heq
        dsimp only at heq
        have ⟨_, h1f⟩ := Finset.mem_filter.mp hM₁
        have ⟨_, h2f⟩ := Finset.mem_filter.mp hM₂
        have hd1 : w ^ k ∣ M₁ := h1f ▸ Nat.ordProj_dvd M₁ w
        have hd2 : w ^ k ∣ M₂ := h2f ▸ Nat.ordProj_dvd M₂ w
        calc M₁ = w ^ k * (M₁ / w ^ k) := (Nat.mul_div_cancel' hd1).symm
          _ = w ^ k * (M₂ / w ^ k) := by rw [heq]
          _ = M₂ := Nat.mul_div_cancel' hd2
      have hsum_eq : ∑ M ∈ Fk, (1 : ℚ) / (M : ℚ) =
          ((1 : ℚ) / ((w : ℚ) ^ k)) * ∑ M' ∈ Kk, (1 : ℚ) / (M' : ℚ) := by
        rw [Finset.mul_sum, Finset.sum_image (by simpa [Set.InjOn] using hinj)]
        refine Finset.sum_congr rfl fun M hM => ?_
        have ⟨_, hMf⟩ := Finset.mem_filter.mp hM
        have hd : w ^ k ∣ M := hMf ▸ Nat.ordProj_dvd M w
        have hnat : w ^ k * (M / w ^ k) = M := Nat.mul_div_cancel' hd
        have hq : ((w : ℚ) ^ k) * ((M / w ^ k : ℕ) : ℚ) = (M : ℚ) := by exact_mod_cast hnat
        rw [← hq]
        ring
      rw [hsum_eq]
      refine mul_le_mul_of_nonneg_left (ih hT' Kk ?_) (by positivity)
      intro M' hM'
      rcases Finset.mem_image.mp hM' with ⟨M, hMF, rfl⟩
      have ⟨hMK, hMf⟩ := Finset.mem_filter.mp hMF
      have hMI := hK M hMK
      have hd : w ^ k ∣ M := hMf ▸ Nat.ordProj_dvd M w
      have hM'dvd : M / w ^ k ∣ M := Nat.div_dvd_of_dvd hd
      have hM'pos : 0 < M / w ^ k := by
        have hnat : w ^ k * (M / w ^ k) = M := Nat.mul_div_cancel' hd
        by_contra h0
        have : M / w ^ k = 0 := Nat.eq_zero_of_not_pos h0
        rw [this, mul_zero] at hnat
        linarith only [hnat, hMI.1]
      refine ⟨hM'pos, ?_, ?_⟩
      · intro r hrp hrdvd
        have hrM : r ∣ M := hrdvd.trans hM'dvd
        have hrIn := hMI.2.1 r hrp hrM
        rcases Finset.mem_insert.mp hrIn with hrw | hrT
        · exfalso
          have hord : M / w ^ k = ordCompl[w] M := by rw [← hMf]
          rw [hrw, hord] at hrdvd
          exact Nat.not_dvd_ordCompl hwp (by omega) hrdvd
        · exact hrT
      · intro u hu
        have hle := (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hM'dvd u
        exact lt_of_le_of_lt hle (hMI.2.2 u (Finset.mem_insert_of_mem hu))
    calc ∑ k ∈ Finset.range N, ∑ M ∈ K.filter (fun M => M.factorization w = k), (1 : ℚ) / (M : ℚ)
        ≤ ∑ k ∈ Finset.range N, ((1 : ℚ) / ((w : ℚ) ^ k)) * ∏ u ∈ T, ((u : ℚ) / ((u : ℚ) - 1)) :=
          Finset.sum_le_sum hstep
      _ = (∑ k ∈ Finset.range N, (1 : ℚ) / ((w : ℚ) ^ k)) * ∏ u ∈ T, ((u : ℚ) / ((u : ℚ) - 1)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ((w : ℚ) / ((w : ℚ) - 1)) * ∏ u ∈ T, ((u : ℚ) / ((u : ℚ) - 1)) := by
          refine mul_le_mul_of_nonneg_right (geom_sum_inv_le w N hwp.two_le) ?_
          refine Finset.prod_nonneg fun u hu => ?_
          have hu2 : (2 : ℚ) ≤ (u : ℚ) := by exact_mod_cast (hT' u hu).two_le
          have : (0 : ℚ) < (u : ℚ) - 1 := by linarith
          positivity

private lemma prod_one_add_sub_sum_le {α : Type*} [DecidableEq α]
    (s : Finset α) (b : α → ℚ) (c : ℚ)
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hbc : ∀ i ∈ s, b i ≤ c) :
    (∏ i ∈ s, (1 + b i)) - 1 - ∑ i ∈ s, b i ≤ (1 + c) ^ s.card - 1 - (s.card : ℚ) * c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have ha0 : 0 ≤ b a := hb0 a (Finset.mem_insert_self a t)
    have hac : b a ≤ c := hbc a (Finset.mem_insert_self a t)
    have hc0 : 0 ≤ c := le_trans ha0 hac
    have ht0 : ∀ i ∈ t, 0 ≤ b i := fun i hi => hb0 i (Finset.mem_insert_of_mem hi)
    have htc : ∀ i ∈ t, b i ≤ c := fun i hi => hbc i (Finset.mem_insert_of_mem hi)
    have hih := ih ht0 htc
    have hPge1 : 1 ≤ ∏ i ∈ t, (1 + b i) := one_le_prod_rat (fun i hi => by linarith [ht0 i hi])
    have hP_le : ∏ i ∈ t, (1 + b i) ≤ (1 + c) ^ t.card := by
      calc ∏ i ∈ t, (1 + b i)
          ≤ ∏ _i ∈ t, (1 + c) := Finset.prod_le_prod (fun i hi => by linarith [ht0 i hi]) (fun i hi => by linarith [htc i hi])
        _ = (1 + c) ^ t.card := by simp
    have hCge1 : (1 : ℚ) ≤ (1 + c) ^ t.card := one_le_pow₀ (by linarith)
    have h1 : b a * ((∏ i ∈ t, (1 + b i)) - 1) ≤ c * ((1 + c) ^ t.card - 1) :=
      mul_le_mul hac (by linarith) (by linarith) hc0
    push_cast [pow_succ']
    linarith


private lemma higher_S_bound_gen {S F : Finset ℕ} {wlb : ℕ} {eps B : ℚ}
    (h3967 : 3967 ∈ S) (hcard3 : S.card ≤ 3) (hwlb : 3967 ≤ wlb)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hother : ∀ w ∈ S.erase 3967, wlb ≤ w)
    (heps : ∀ k : ℕ, k ≤ 2 →
      (3967 / 3966 : ℚ) * ((1 + 1 / ((wlb : ℚ) - 1)) ^ k - 1 - (k : ℚ) * (1 / ((wlb : ℚ) - 1))) +
      (1 / 3966 : ℚ) * ((k : ℚ) * (1 / ((wlb : ℚ) - 1))) +
      ((3967 / 3966 : ℚ) - 1 - (1 / 3967 : ℚ)) +
      (k : ℚ) * (1 / ((wlb : ℚ) * ((wlb : ℚ) - 1))) ≤ eps)
    (heps3 : 3 * eps < 1) (hB : 1 / (1 - 3 * eps) ≤ B)
    (hF : ∀ s ∈ F, s.Prime ∧ 3 ≤ s ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r ∈ S) ∧
      ordCompl[2] (s + 1) ≠ 1 ∧ ∀ w ∈ S, ordCompl[2] (s + 1) ≠ w) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ B := by
  classical
  let key : ℕ → ℕ := fun s => ordCompl[2] (s + 1)
  let K : Finset ℕ := F.image key
  have hfib : ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) =
      ∏ M ∈ K, ∏ s ∈ F.filter (fun s => key s = M), ((s : ℚ) + 1) / ((s : ℚ) - 1) :=
    (Finset.prod_fiberwise_of_maps_to (fun s hs => Finset.mem_image_of_mem key hs) _).symm
  rw [hfib]
  have hK_info : ∀ M ∈ K, 3967 * 3967 ≤ M ∧ 0 < M ∧ M ≠ 1 ∧ (∀ w ∈ S, M ≠ w) ∧
      (∀ r : ℕ, r.Prime → r ∣ M → r ∈ S) := by
    intro M hM
    rcases Finset.mem_image.mp hM with ⟨s, hs, rfl⟩
    have hsI := hF s hs
    have hpos : 0 < key s := Nat.ordCompl_pos 2 (by omega)
    have hne1 : key s ≠ 1 := hsI.2.2.2.1
    have hnew : ∀ w ∈ S, key s ≠ w := hsI.2.2.2.2
    have hdivS : ∀ r : ℕ, r.Prime → r ∣ key s → r ∈ S := by
      intro r hrp hrdvd
      have hr2 : r ≠ 2 := by
        intro h2; subst h2
        exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : s + 1 ≠ 0) hrdvd
      exact hsI.2.2.1 r hrp hr2 (hrdvd.trans (Nat.ordCompl_dvd (s + 1) 2))
    obtain ⟨r₁, hr₁p, hr₁d⟩ := Nat.exists_prime_and_dvd hne1
    obtain ⟨m, hm⟩ := hr₁d
    have hr₁S : r₁ ∈ S := hdivS r₁ hr₁p ⟨m, hm⟩
    have hm1 : m ≠ 1 := by
      intro h1; rw [h1, mul_one] at hm
      exact hnew r₁ hr₁S hm
    obtain ⟨r₂, hr₂p, hr₂m⟩ := Nat.exists_prime_and_dvd hm1
    have hr₂S : r₂ ∈ S := hdivS r₂ hr₂p (hr₂m.trans ⟨r₁, by rw [mul_comm]; exact hm⟩)
    have hr₁ge : 3967 ≤ r₁ := (hS_prime r₁ hr₁S).2
    have hr₂ge : 3967 ≤ r₂ := (hS_prime r₂ hr₂S).2
    have hm_ge : r₂ ≤ m := Nat.le_of_dvd (by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, mul_zero] at hm
      linarith only [hm, hpos]) hr₂m
    have hbig : 3967 * 3967 ≤ key s := by
      rw [hm]
      exact Nat.mul_le_mul hr₁ge (le_trans hr₂ge hm_ge)
    exact ⟨hbig, hpos, hne1, hnew, hdivS⟩
  have hstep1 : ∏ M ∈ K, ∏ s ∈ F.filter (fun s => key s = M), ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤
      ∏ M ∈ K, (1 + (3 : ℚ) / (M : ℚ)) := by
    refine Finset.prod_le_prod (fun M _ => Finset.prod_nonneg (fun s hs => ?_)) (fun M hM => ?_)
    · have hs3 : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (hF s (Finset.mem_filter.mp hs).1).2.1
      have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
      positivity
    · have hMI := hK_info M hM
      have hqr : ∏ s ∈ F.filter (fun s => key s = M), ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤
          (M : ℚ) / ((M : ℚ) - 2) := by
        refine qr_fiber_bound (by omega) (fun s hs => ?_)
        have ⟨hsF, hks⟩ := Finset.mem_filter.mp hs
        have hsI := hF s hsF
        have h2s : 2 ∣ s + 1 := by
          obtain ⟨k, hk⟩ := hsI.1.odd_of_ne_two (by omega)
          exact ⟨k + 1, by omega⟩
        have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * M := by
          have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
          dsimp only [key] at hks
          rw [hks] at this
          exact this.symm
        exact ⟨hpow, Nat.prime_two.factorization_pos_of_dvd (by omega) h2s⟩
      refine hqr.trans ?_
      have hM6 : (6 : ℚ) ≤ (M : ℚ) := by exact_mod_cast (show 6 ≤ M by omega)
      have h1 : (0 : ℚ) < (M : ℚ) - 2 := by linarith
      have h2 : (0 : ℚ) < (M : ℚ) := by linarith
      rw [show (1 : ℚ) + 3 / (M : ℚ) = ((M : ℚ) + 3) / (M : ℚ) by field_simp [h2.ne']]
      rw [div_le_div_iff₀ h1 h2]
      nlinarith
  refine hstep1.trans ?_
  let N := K.sup (fun M => S.sup (fun w => M.factorization w)) + 2
  let K' := K ∪ insert 1 S
  have hdisj : Disjoint K (insert 1 S) := by
    rw [Finset.disjoint_left]
    intro M hMK hM1S
    have hMI := hK_info M hMK
    rcases Finset.mem_insert.mp hM1S with rfl | hMS
    · exact hMI.2.2.1 rfl
    · exact hMI.2.2.2.1 M hMS rfl
  have h1notS : (1 : ℕ) ∉ S := fun h1 => (hS_prime 1 h1).1.ne_one rfl
  have hK'_sum : ∑ M ∈ K', (1 : ℚ) / (M : ℚ) ≤ ∏ w ∈ S, ((w : ℚ) / ((w : ℚ) - 1)) := by
    refine smooth_sum_le S (fun w hw => (hS_prime w hw).1) N K' ?_
    intro M hM
    rcases Finset.mem_union.mp hM with hMK | hM1S
    · have hMI := hK_info M hMK
      refine ⟨hMI.2.1, hMI.2.2.2.2, fun w hw => ?_⟩
      have h1 : M.factorization w ≤ S.sup (fun u => M.factorization u) := Finset.le_sup hw
      have h2 : S.sup (fun u => M.factorization u) ≤ K.sup (fun x => S.sup (fun u => x.factorization u)) :=
        Finset.le_sup (f := fun x => S.sup (fun u => x.factorization u)) hMK
      omega
    · rcases Finset.mem_insert.mp hM1S with rfl | hMS
      · refine ⟨by norm_num, fun r hrp hrdvd => (hrp.not_dvd_one hrdvd).elim, fun w _ => ?_⟩
        simp; omega
      · have hMp := (hS_prime M hMS).1
        refine ⟨hMp.pos, fun r hrp hrdvd => ?_, fun w hw => ?_⟩
        · rw [(Nat.prime_dvd_prime_iff_eq hrp hMp).mp hrdvd]; exact hMS
        · by_cases hwM : w = M
          · rw [hwM, hMp.factorization_self]; omega
          · rw [hMp.factorization, Finsupp.single_eq_of_ne hwM]; omega
  have hsum_split : ∑ M ∈ K', (1 : ℚ) / (M : ℚ) =
      (∑ M ∈ K, (1 : ℚ) / (M : ℚ)) + 1 + ∑ w ∈ S, (1 : ℚ) / (w : ℚ) := by
    dsimp only [K']
    rw [Finset.sum_union hdisj, Finset.sum_insert h1notS]
    simp; ring
  have hsum_K : ∑ M ∈ K, (1 : ℚ) / (M : ℚ) ≤ eps := by
    set S' := S.erase 3967
    let b : ℕ → ℚ := fun w => 1 / ((w : ℚ) - 1)
    have hwlb_q : (3967 : ℚ) ≤ (wlb : ℚ) := by exact_mod_cast hwlb
    have hprod_split : ∏ w ∈ S, ((w : ℚ) / ((w : ℚ) - 1)) =
        (3967 / 3966 : ℚ) * ∏ w ∈ S', (1 + b w) := by
      have h1 := Finset.mul_prod_erase S (fun w : ℕ => (w : ℚ) / ((w : ℚ) - 1)) h3967
      rw [← h1]
      have h3967v : ((3967 : ℕ) : ℚ) / (((3967 : ℕ) : ℚ) - 1) = (3967 / 3966 : ℚ) := by norm_num
      rw [h3967v]
      congr 1
      refine Finset.prod_congr rfl fun w hw => ?_
      have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
      dsimp only [b]
      field_simp [show (w : ℚ) - 1 ≠ 0 by linarith]
      ring
    have hsum_S_split : ∑ w ∈ S, (1 : ℚ) / (w : ℚ) =
        (1 / 3967 : ℚ) + ∑ w ∈ S', (1 : ℚ) / (w : ℚ) := by
      have h1 := Finset.add_sum_erase S (fun w : ℕ => (1 : ℚ) / (w : ℚ)) h3967
      rw [← h1]
      dsimp only [S']
      norm_num
    have hcardS' : S'.card ≤ 2 := by
      have hce : S'.card = S.card - 1 := Finset.card_erase_of_mem h3967
      omega
    have hmono := prod_one_add_sub_sum_le S' b (1 / ((wlb : ℚ) - 1))
      (fun w hw => by
        have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
        have : (0 : ℚ) < (w : ℚ) - 1 := by linarith
        dsimp only [b]; positivity)
      (fun w hw => by
        have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
        dsimp only [b]
        exact one_div_le_one_div_of_le (by linarith) (by linarith))
    have hsum_b_le : ∑ w ∈ S', b w ≤ (S'.card : ℚ) * (1 / ((wlb : ℚ) - 1)) := by
      calc ∑ w ∈ S', b w ≤ ∑ _w ∈ S', (1 / ((wlb : ℚ) - 1)) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
            dsimp only [b]
            exact one_div_le_one_div_of_le (by linarith) (by linarith)
        _ = (S'.card : ℚ) * (1 / ((wlb : ℚ) - 1)) := by simp
    have hdiff_sum : ∑ w ∈ S', (b w - (1 : ℚ) / (w : ℚ)) ≤
        (S'.card : ℚ) * (1 / ((wlb : ℚ) * ((wlb : ℚ) - 1))) := by
      calc ∑ w ∈ S', (b w - (1 : ℚ) / (w : ℚ))
          ≤ ∑ _w ∈ S', (1 / ((wlb : ℚ) * ((wlb : ℚ) - 1))) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
            dsimp only [b]
            have h1 : (0 : ℚ) < (w : ℚ) - 1 := by linarith
            have h2 : (0 : ℚ) < (w : ℚ) := by linarith
            have heq : 1 / ((w : ℚ) - 1) - 1 / (w : ℚ) = 1 / ((w : ℚ) * ((w : ℚ) - 1)) := by
              field_simp [h1.ne', h2.ne']; ring
            rw [heq]
            have hpos_d : (0 : ℚ) < (wlb : ℚ) * ((wlb : ℚ) - 1) := by nlinarith
            exact one_div_le_one_div_of_le hpos_d (by nlinarith)
        _ = (S'.card : ℚ) * (1 / ((wlb : ℚ) * ((wlb : ℚ) - 1))) := by simp
    have hcard_bound := heps S'.card hcardS'
    rw [Finset.sum_sub_distrib] at hdiff_sum
    linarith [hK'_sum, hsum_split, hprod_split, hsum_S_split, hmono, hsum_b_le, hdiff_sum, hcard_bound]
  have hsum3 : ∑ M ∈ K, (3 : ℚ) / (M : ℚ) ≤ 3 * eps := by
    have heq : ∑ M ∈ K, (3 : ℚ) / (M : ℚ) = 3 * ∑ M ∈ K, (1 : ℚ) / (M : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => by ring
    rw [heq]
    linarith
  have hprod_inv := prod_one_add_le_inv_one_sub_sum K (fun M => (3 : ℚ) / (M : ℚ))
    (fun M _ => by positivity) (by linarith)
  refine hprod_inv.trans ?_
  have hden : 1 - 3 * eps ≤ 1 - ∑ M ∈ K, (3 : ℚ) / (M : ℚ) := by linarith
  have h1 : 1 / (1 - ∑ M ∈ K, (3 : ℚ) / (M : ℚ)) ≤ 1 / (1 - 3 * eps) :=
    one_div_le_one_div_of_le (by linarith) hden
  exact h1.trans hB


/- ### 6. Arithmetic helpers and refined child/start lower bounds -/

private lemma odd_pow_mul_ge {s q : ℕ} (hs_mod3 : s % 3 = 1) (hq_mod3 : q % 3 = 1)
    (hpure : ordCompl[2] (s + 1) = q) :
    ∃ t : ℕ, s + 1 = 2 ^ (2 * t + 1) * q := by
  have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * q := by
    have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
    rw [hpure] at this; exact this.symm
  obtain ⟨t, ht⟩ := odd_exp_of_mod_three hs_mod3 hq_mod3 hpow
  exact ⟨t, by rw [← ht]; exact hpow⟩

private lemma two_mul_three_primes_le {s q r : ℕ} (hs_p : s.Prime) (hs3 : 3 ≤ s)
    (hq_p : q.Prime) (hq3 : 3 ≤ q) (hr_p : r.Prime) (hr2 : r ≠ 2) (hqr : r ≠ q)
    (hq_dvd : q ∣ s + 1) (hr_dvd : r ∣ s + 1) : 2 * q * r ≤ s + 1 := by
  have h2s : 2 ∣ s + 1 := by
    obtain ⟨k, hk⟩ := hs_p.odd_of_ne_two (by omega)
    exact ⟨k + 1, by omega⟩
  have hcop2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq_p).mpr (by omega)
  have hcop2r : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr_p).mpr hr2.symm
  have hcopqr : Nat.Coprime q r := (Nat.coprime_primes hq_p hr_p).mpr hqr.symm
  have h2q : 2 * q ∣ s + 1 := hcop2q.mul_dvd_of_dvd_of_dvd h2s hq_dvd
  exact Nat.le_of_dvd (by omega) ((hcop2r.mul_left hcopqr).mul_dvd_of_dvd_of_dvd h2q hr_dvd)

private lemma exists_other_odd_prime {s q : ℕ} (hq_p : q.Prime) (hq3 : 3 ≤ q)
    (hq_dvd : q ∣ s + 1) (hq_sqf : ¬ q ^ 2 ∣ s + 1) (hne : ordCompl[2] (s + 1) ≠ q) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ q ∧ r ∣ s + 1 := by
  set oc := ordCompl[2] (s + 1)
  have hoc_eq : 2 ^ (s + 1).factorization 2 * oc = s + 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
  have hqoc : q ∣ oc :=
    ((Nat.coprime_primes hq_p Nat.prime_two).mpr (by omega)).pow_right _ |>.dvd_of_dvd_mul_left
      (hoc_eq.symm ▸ hq_dvd)
  obtain ⟨m, hm⟩ := hqoc
  have hm1 : m ≠ 1 := by
    intro h1; rw [h1, mul_one] at hm; exact hne hm
  obtain ⟨r, hrp, hrm⟩ := Nat.exists_prime_and_dvd hm1
  have hroc : r ∣ oc := hrm.trans (hm ▸ dvd_mul_left m q)
  have hr2 : r ≠ 2 := by
    intro h2; subst h2
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : s + 1 ≠ 0) hroc
  have hrdvd : r ∣ s + 1 := hroc.trans (Nat.ordCompl_dvd (s + 1) 2)
  have hrneq : r ≠ q := by
    intro hrq
    have hq2 : q ^ 2 ∣ oc := by rw [hm, pow_two]; exact mul_dvd_mul_left q (hrq ▸ hrm)
    exact hq_sqf (hq2.trans (Nat.ordCompl_dvd (s + 1) 2))
  exact ⟨r, hrp, hr2, hrneq, hrdvd⟩

private lemma two_prime_odd_pow_or_third {s q r : ℕ} (hs_p : s.Prime) (hs3 : 3 ≤ s)
    (hs_mod3 : s % 3 = 1) (hq_p : q.Prime) (_hq3 : 3 ≤ q) (hq_mod3 : q % 3 = 1)
    (hr_p : r.Prime) (_hr3 : 3 ≤ r) (hr_mod3 : r % 3 = 1) (hqr : r ≠ q)
    (hq_dvd : q ∣ s + 1) (hr_dvd : r ∣ s + 1)
    (hq_sqf : ¬ q ^ 2 ∣ s + 1) (hr_sqf : ¬ r ^ 2 ∣ s + 1) :
    (∃ t : ℕ, s + 1 = 2 ^ (2 * t + 1) * (q * r)) ∨
    (∃ w : ℕ, w.Prime ∧ w ≠ 2 ∧ w ≠ q ∧ w ≠ r ∧ w ∣ s + 1 ∧ 2 * q * r * w ≤ s + 1) := by
  set oc := ordCompl[2] (s + 1)
  have hoc_eq : 2 ^ (s + 1).factorization 2 * oc = s + 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
  have hqoc : q ∣ oc :=
    ((Nat.coprime_primes hq_p Nat.prime_two).mpr (by omega)).pow_right _ |>.dvd_of_dvd_mul_left
      (hoc_eq.symm ▸ hq_dvd)
  have hroc : r ∣ oc :=
    ((Nat.coprime_primes hr_p Nat.prime_two).mpr (by omega)).pow_right _ |>.dvd_of_dvd_mul_left
      (hoc_eq.symm ▸ hr_dvd)
  have hqroc : q * r ∣ oc :=
    ((Nat.coprime_primes hq_p hr_p).mpr hqr.symm).mul_dvd_of_dvd_of_dvd hqoc hroc
  obtain ⟨m, hm⟩ := hqroc
  by_cases hm1 : m = 1
  · left
    have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * (q * r) := by
      conv_lhs => rw [← hoc_eq]
      rw [hm, hm1, mul_one]
    have hqrm3 : (q * r) % 3 = 1 := by rw [Nat.mul_mod, hq_mod3, hr_mod3]
    obtain ⟨t, ht⟩ := odd_exp_of_mod_three hs_mod3 hqrm3 hpow
    exact ⟨t, by rw [← ht]; exact hpow⟩
  · right
    obtain ⟨w, hwp, hwm⟩ := Nat.exists_prime_and_dvd hm1
    have hwoc : w ∣ oc := hwm.trans (hm ▸ dvd_mul_left m (q * r))
    have hw2 : w ≠ 2 := by
      intro h2; subst h2
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : s + 1 ≠ 0) hwoc
    have hwdvd : w ∣ s + 1 := hwoc.trans (Nat.ordCompl_dvd (s + 1) 2)
    have hwq : w ≠ q := by
      intro hwq'
      have hq2 : q ^ 2 ∣ oc := by
        rw [hm, pow_two]
        calc q * q ∣ q * m := mul_dvd_mul_left q (hwq' ▸ hwm)
          _ ∣ (q * m) * r := dvd_mul_right _ _
          _ = q * r * m := by ring
      exact hq_sqf (hq2.trans (Nat.ordCompl_dvd (s + 1) 2))
    have hwr : w ≠ r := by
      intro hwr'
      have hr2' : r ^ 2 ∣ oc := by
        rw [hm, pow_two]
        calc r * r ∣ r * m := mul_dvd_mul_left r (hwr' ▸ hwm)
          _ ∣ (r * m) * q := dvd_mul_right _ _
          _ = q * r * m := by ring
      exact hr_sqf (hr2'.trans (Nat.ordCompl_dvd (s + 1) 2))
    have h2s : 2 ∣ s + 1 := by
      obtain ⟨k, hk⟩ := hs_p.odd_of_ne_two (by omega)
      exact ⟨k + 1, by omega⟩
    have hcop2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq_p).mpr (by omega)
    have hcop2r : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr_p).mpr (by omega)
    have hcop2w : Nat.Coprime 2 w := (Nat.coprime_primes Nat.prime_two hwp).mpr hw2.symm
    have hcopqr : Nat.Coprime q r := (Nat.coprime_primes hq_p hr_p).mpr hqr.symm
    have hcopqw : Nat.Coprime q w := (Nat.coprime_primes hq_p hwp).mpr hwq.symm
    have hcoprw : Nat.Coprime r w := (Nat.coprime_primes hr_p hwp).mpr hwr.symm
    have h2q : 2 * q ∣ s + 1 := hcop2q.mul_dvd_of_dvd_of_dvd h2s hq_dvd
    have h2qr : 2 * q * r ∣ s + 1 := (hcop2r.mul_left hcopqr).mul_dvd_of_dvd_of_dvd h2q hr_dvd
    have h2qrw : 2 * q * r * w ∣ s + 1 :=
      ((hcop2w.mul_left hcopqw).mul_left hcoprw).mul_dvd_of_dvd_of_dvd h2qr hwdvd
    exact ⟨w, hwp, hw2, hwq, hwr, hwdvd, Nat.le_of_dvd (by omega) h2qrw⟩


private lemma mersenne_cases {s : ℕ} (hs_p : s.Prime) (hs_lo : 2224 ≤ s) (hs_mod3 : s % 3 = 1)
    (hs_ne8191 : s ≠ 8191) (hoc1 : ordCompl[2] (s + 1) = 1) :
    s = 131071 ∨ s = 524287 ∨ ∃ j : ℕ, s + 1 = 2 * 4 ^ j * (2 ^ 30) := by
  have hpow : s + 1 = 2 ^ (s + 1).factorization 2 := by
    have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
    rw [hoc1, mul_one] at this; exact this.symm
  obtain ⟨t, ht⟩ := odd_exp_of_mod_three (m := 1) hs_mod3 (by norm_num) (by rw [mul_one]; exact hpow)
  rcases nat_cases_16 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ht15
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; exact (hs_ne8191 (by linarith only [hpow])).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 7) (b := 4681) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · left; norm_num [ht] at hpow; linarith only [hpow]
  · right; left; norm_num [ht] at hpow; linarith only [hpow]
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 7) (b := 299593) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 47) (b := 178481) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 31) (b := 1082401) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 7) (b := 19173961) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 233) (b := 2304167) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · right; right
    refine ⟨t - 15, ?_⟩
    rw [hpow, ht]
    have hexp : 2 * t + 1 = 1 + 2 * (t - 15) + 30 := by omega
    rw [hexp, pow_add, pow_add, pow_one, pow_mul]
    norm_num

private lemma pure_3967_cases {s : ℕ} (hs_p : s.Prime) (_hs_lo : 2224 ≤ s) (hs_mod3 : s % 3 = 1)
    (hs_ne7933 : s ≠ 7933) (hoc : ordCompl[2] (s + 1) = 3967) :
    s = 126943 ∨ s = 2031103 ∨ ∃ j : ℕ, s + 1 = 2 * 4 ^ j * (65536 * 3967) := by
  obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num) hoc
  rcases nat_cases_9 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ht8
  · norm_num at ht; exact (hs_ne7933 (by linarith only [ht])).elim
  · norm_num at ht
    exact (not_prime_of_mul (a := 5) (b := 6347) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · left; norm_num at ht; linarith only [ht]
  · norm_num at ht
    exact (not_prime_of_mul (a := 5) (b := 101555) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · right; left; norm_num at ht; linarith only [ht]
  · norm_num at ht
    exact (not_prime_of_mul (a := 5) (b := 1624883) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · norm_num at ht
    exact (not_prime_of_mul (a := 11) (b := 2954333) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · norm_num at ht
    exact (not_prime_of_mul (a := 5) (b := 25998131) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · right; right
    refine ⟨t - 8, ?_⟩
    rw [ht]
    have hexp : 2 * t + 1 = 1 + 2 * (t - 8) + 16 := by omega
    rw [hexp, pow_add, pow_add, pow_one, pow_mul]
    norm_num; ring


/- ### 7. Unitary-perfect balance and supplier lemmas -/

private lemma up_balance_nat {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne'] at hsum
  exact ⟨hpos, hsum⟩

private lemma up_prod_rat {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p = 2 := by
  obtain ⟨hpos, hbal⟩ := up_balance_nat hn
  have hn_prod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self hpos.ne'
    rwa [Finsupp.prod, Nat.support_factorization] at h
  have hden_ne : (∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  rw [Finset.prod_div_distrib]
  have hnum_eq : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) = (2 * n : ℚ) := by
    have hq : ((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) : ℚ) = ((2 * n : ℕ) : ℚ) := by
      exact_mod_cast hbal
    simpa [Nat.cast_prod, Nat.cast_add, Nat.cast_pow, Nat.cast_mul] using hq
  have hden_eq : ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p = (n : ℚ) := by
    have hq : ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
      exact_mod_cast hn_prod
    simpa [Nat.cast_prod, Nat.cast_pow] using hq
  rw [hnum_eq, hden_eq]
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  field_simp [hn0]

private lemma simple_unique_supplier {n q p₁ p₂ : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq1 : n.factorization q = 1)
    (hp₁ : p₁ ∈ n.primeFactors) (hp₂ : p₂ ∈ n.primeFactors)
    (hd₁ : q ∣ 1 + p₁ ^ n.factorization p₁) (hd₂ : q ∣ 1 + p₂ ^ n.factorization p₂) :
    p₁ = p₂ := by
  by_contra hne
  obtain ⟨hpos, hbal⟩ := up_balance_nat hn
  have hsub : ({p₁, p₂} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset hp₁ (Finset.singleton_subset_iff.mpr hp₂)
  have hprod_dvd : (1 + p₁ ^ n.factorization p₁) * (1 + p₂ ^ n.factorization p₂) ∣ 2 * n := by
    rw [← hbal]
    have h := Finset.prod_dvd_prod_of_subset ({p₁, p₂} : Finset ℕ) n.primeFactors
      (fun p => 1 + p ^ n.factorization p) hsub
    rwa [Finset.prod_pair hne] at h
  have hq2_dvd : q ^ 2 ∣ 2 * n :=
    (pow_two q ▸ mul_dvd_mul hd₁ hd₂).trans hprod_dvd
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hq.ne_zero) (by omega)).mpr hq2_dvd q
  rw [hq.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq2, zero_add, hq1] at hle
  omega

private lemma simple_sqf_supplier {n q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq1 : n.factorization q = 1)
    (hp : p ∈ n.primeFactors) : ¬ q ^ 2 ∣ 1 + p ^ n.factorization p := by
  intro hd
  obtain ⟨hpos, hbal⟩ := up_balance_nat hn
  have hq2_dvd : q ^ 2 ∣ 2 * n := by
    rw [← hbal]
    exact hd.trans (Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hp)
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hq.ne_zero) (by omega)).mpr hq2_dvd q
  rw [hq.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq2, zero_add, hq1] at hle
  omega

private lemma dvd_n_of_dvd_shift {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∈ n.primeFactors := by
  obtain ⟨hpos, hbal⟩ := up_balance_nat hn
  have hq2n : q ∣ 2 * n := by
    rw [← hbal]
    exact hd.trans (Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hp)
  have hcop : Nat.Coprime q 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact Nat.mem_primeFactors.mpr ⟨hq, hcop.dvd_of_dvd_mul_left hq2n, hpos.ne'⟩


private def bpowModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc, m => acc % m
  | fuel + 1, b, e, acc, m =>
    if e = 0 then acc % m
    else bpowModAux fuel ((b * b) % m) (e / 2) (if e % 2 = 0 then acc else (acc * b) % m) m

private lemma bpowModAux_eq : ∀ (fuel b e acc m : ℕ), e < 2 ^ fuel →
    bpowModAux fuel b e acc m = (acc * b ^ e) % m
  | 0, b, e, acc, m, hlt => by
    have he : e = 0 := by omega
    subst he; simp [bpowModAux]
  | fuel + 1, b, e, acc, m, hlt => by
    unfold bpowModAux
    split_ifs with h0 hev
    · subst h0; simp
    · have hlt' : e / 2 < 2 ^ fuel := by rw [pow_succ] at hlt; omega
      rw [bpowModAux_eq fuel ((b * b) % m) (e / 2) acc m hlt']
      have he : e = 2 * (e / 2) := by omega
      conv_rhs => rw [he, pow_mul, sq]
      rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
    · have hlt' : e / 2 < 2 ^ fuel := by rw [pow_succ] at hlt; omega
      rw [bpowModAux_eq fuel ((b * b) % m) (e / 2) ((acc * b) % m) m hlt']
      have he : e = 2 * (e / 2) + 1 := by omega
      conv_rhs => rw [he, pow_add, pow_one, pow_mul, sq]
      rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      have hassoc : acc * b * (b * b) ^ (e / 2) = acc * ((b * b) ^ (e / 2) * b) := by ring
      rw [hassoc]

private def bpowMod (fuel a e m : ℕ) : ℕ := bpowModAux fuel (a % m) e 1 m

private lemma bpowMod_eq (fuel a e m : ℕ) (hlt : e < 2 ^ fuel) :
    bpowMod fuel a e m = a ^ e % m := by
  unfold bpowMod
  rw [bpowModAux_eq fuel (a % m) e 1 m hlt, one_mul, ← Nat.pow_mod]

private def pow2SqModAux : ℕ → ℕ → ℕ → ℕ
  | 0, cur, m => cur % m
  | k + 1, cur, m => pow2SqModAux k ((cur * cur) % m) m

private lemma pow2SqModAux_eq : ∀ (k cur m : ℕ),
    pow2SqModAux k cur m = cur ^ (2 ^ k) % m
  | 0, cur, m => by simp [pow2SqModAux]
  | k + 1, cur, m => by
    simp only [pow2SqModAux]
    rw [pow2SqModAux_eq k ((cur * cur) % m) m, ← Nat.pow_mod, ← sq, ← pow_mul, ← pow_succ']

private def pow2SqMod (s m : ℕ) : ℕ := pow2SqModAux s 2 m

private lemma pow2SqMod_eq (s m : ℕ) : pow2SqMod s m = 2 ^ (2 ^ s) % m :=
  pow2SqModAux_eq s 2 m

private lemma dvd_fermat_of_pow2SqMod {s p : ℕ} (hp : 1 < p) (h : pow2SqMod s p = p - 1) :
    p ∣ Nat.fermatNumber s := by
  rw [Nat.fermatNumber]
  have hmod : 2 ^ (2 ^ s) % p = p - 1 := by rw [← pow2SqMod_eq, h]
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod]
  have : p - 1 + 1 % p = p := by
    rw [Nat.mod_eq_of_lt hp]; omega
  rw [this, Nat.mod_self]

private lemma zmod_pow_eq_one_of_bpowMod {fuel a e p : ℕ} (hp : 1 < p) (hlt : e < 2 ^ fuel)
    (h : bpowMod fuel a e p = 1) : (a : ZMod p) ^ e = 1 := by
  have hm : a ^ e % p = 1 % p := by
    rw [← bpowMod_eq fuel a e p hlt, h, Nat.mod_eq_of_lt hp]
  have hcast : ((a ^ e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hm
  simpa using hcast

private lemma zmod_pow_ne_one_of_bpowMod {fuel a e p : ℕ} (hp : 1 < p) (hlt : e < 2 ^ fuel)
    (h : bpowMod fuel a e p ≠ 1) : (a : ZMod p) ^ e ≠ 1 := by
  intro heq
  apply h
  have hcast : ((a ^ e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using heq
  have hm := (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 p).mp hcast
  rw [bpowMod_eq fuel a e p hlt, hm, Nat.mod_eq_of_lt hp]


private lemma ordCompl_two_eq {m k r : ℕ} (hr : r % 2 = 1) (h : m = 2 ^ k * r) :
    ordCompl[2] m = r := by
  have hnd : ¬ 2 ∣ r := by omega
  have hr0 : r ≠ 0 := by omega
  have hf : m.factorization 2 = k := by
    rw [h, Nat.factorization_mul (by positivity) hr0, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  have h1 : 2 ^ k * ordCompl[2] m = 2 ^ k * r := by
    calc 2 ^ k * ordCompl[2] m
        = 2 ^ m.factorization 2 * ordCompl[2] m := by rw [hf]
      _ = m := Nat.ordProj_mul_ordCompl_eq_self m 2
      _ = 2 ^ k * r := h
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ k) h1

private lemma odd_dvd_ordCompl {m r : ℕ} (hr : r % 2 = 1) (hd : r ∣ m) : r ∣ ordCompl[2] m := by
  have hcop : Nat.Coprime r (2 ^ m.factorization 2) :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hr)).pow_right _
  have hmul := Nat.ordProj_mul_ordCompl_eq_self m 2
  change 2 ^ m.factorization 2 * ordCompl[2] m = m at hmul
  rw [← hmul] at hd
  exact hcop.dvd_of_dvd_mul_left hd


private lemma prime_odd_mod2 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) : p % 2 = 1 := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega); omega


private lemma erase_triple_eq {S : Finset ℕ} {a b c : ℕ}
    (hS : S = {a, b, c}) (hb : b ≠ a) (hc : c ≠ a) : S.erase a = {b, c} := by
  ext u
  simp only [hS, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, h1 | h2 | h3⟩
    · exact (hne h1).elim
    · exact Or.inl h2
    · exact Or.inr h3
  · rintro (rfl | rfl)
    · exact ⟨hb, Or.inr (Or.inl rfl)⟩
    · exact ⟨hc, Or.inr (Or.inr rfl)⟩


private lemma odd_3967_dvd_31 {e : ℕ} (hodd : e % 2 = 1) : 31 ∣ 1 + 3967 ^ e := by
  have h1 : 3967 + 1 ∣ 3967 ^ e + 1 := by
    simpa using (Nat.odd_iff.mpr hodd).nat_add_dvd_pow_add_pow 3967 1
  have h31 : 31 ∣ 3967 + 1 := by decide
  simpa [add_comm] using dvd_trans h31 h1


private lemma h1_setup_P_basic {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz7756 : ∀ z ∈ S, z ≠ 3967 → 7756 ≤ z)
    (h3n : 3 ∣ n) (h5n : 5 ∣ n) (h7n : 7 ∣ n) (h19n : 19 ∣ n)
    (h31n : 31 ∣ n) (h223n : 223 ∣ n) (h607n : 607 ∣ n)
    (h3967S : 3967 ∈ S)
    (hall2224 : ∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hmod2 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ 7756 ≤ q) :
    let K0 : Finset ℕ := {3, 5, 7, 19, 31, 223, 607}
    let P : Finset ℕ := n.primeFactors \ insert 2 (K0 ∪ S)
    0 < n ∧
    (∀ u ∈ S, u.Prime ∧ 3967 ≤ u) ∧
    S ⊆ n.primeFactors ∧
    (∀ u ∈ S, 2 ≤ n.factorization u) ∧
    2 ∉ S ∧
    K0 ⊆ n.primeFactors ∧
    Disjoint K0 S ∧
    (∀ q ∈ K0, n.factorization q = 1) ∧
    P ⊆ n.primeFactors ∧
    (∀ p ∈ P, n.factorization p = 1) ∧
    (∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967) := by
  classical
  obtain ⟨hpos, _⟩ := up_balance_nat h
  have hS_prime : ∀ u ∈ S, u.Prime ∧ 3967 ≤ u := fun u hu => by
    refine ⟨((hS u).mp hu).1, ?_⟩
    by_cases h39 : u = 3967
    · rw [h39]
    · exact le_trans (by norm_num) (hz7756 u hu h39)
  have hS_pf : S ⊆ n.primeFactors := fun u hu => by
    have ⟨hup, _, hu2⟩ := (hS u).mp hu
    exact Nat.mem_primeFactors.mpr ⟨hup, dvd_trans (dvd_pow_self u (by norm_num)) hu2, hpos.ne'⟩
  have hS_v2 : ∀ u ∈ S, 2 ≤ n.factorization u := fun u hu =>
    (((hS u).mp hu).1.pow_dvd_iff_le_factorization hpos.ne').mp ((hS u).mp hu).2.2
  have hS_ne2 : 2 ∉ S := fun h2 => ((hS 2).mp h2).2.1 rfl
  let K0 : Finset ℕ := {3, 5, 7, 19, 31, 223, 607}
  have hK0_pf : K0 ⊆ n.primeFactors := by
    intro q hq
    simp only [K0, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨prime_3, h3n, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_5, h5n, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_7, h7n, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_19, h19n, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_31, h31n, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_223, h223n, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨prime_607, h607n, hpos.ne'⟩
  have hK0_disjS : Disjoint K0 S := by
    rw [Finset.disjoint_left]
    intro q hq hqS
    have hqge := (hS_prime q hqS).2
    simp only [K0, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hqge
  have hK0_v1 : ∀ q ∈ K0, n.factorization q = 1 := fun q hq => by
    have hqpf := hK0_pf hq
    have hqp := (Nat.mem_primeFactors.mp hqpf).1
    have hqdvd := (Nat.mem_primeFactors.mp hqpf).2.1
    have hpos_v : 1 ≤ n.factorization q := hqp.factorization_pos_of_dvd hpos.ne' hqdvd
    have hqNS : q ∉ S := Finset.disjoint_left.mp hK0_disjS hq
    have hqne2 : q ≠ 2 := by
      simp only [K0, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hnot2 : ¬ 2 ≤ n.factorization q := fun h2 =>
      hqNS ((hS q).mpr ⟨hqp, hqne2, (hqp.pow_dvd_iff_le_factorization hpos.ne').mpr h2⟩)
    exact Nat.le_antisymm (Nat.lt_succ_iff.mp (lt_of_not_ge hnot2)) hpos_v
  let P : Finset ℕ := n.primeFactors \ insert 2 (K0 ∪ S)
  have hP_sub : P ⊆ n.primeFactors := Finset.sdiff_subset
  have hP_v1 : ∀ p ∈ P, n.factorization p = 1 := fun p hp => by
    have ⟨hppf, hpN⟩ := Finset.mem_sdiff.mp hp
    have ⟨hpp, hpdvd, _⟩ := Nat.mem_primeFactors.mp hppf
    have hpos_v : 1 ≤ n.factorization p := hpp.factorization_pos_of_dvd hpos.ne' hpdvd
    have hpne2 : p ≠ 2 := fun h2 => hpN (Finset.mem_insert.mpr (Or.inl h2))
    have hpNS : p ∉ S := fun hS' => hpN (Finset.mem_insert.mpr (Or.inr (Finset.mem_union_right _ hS')))
    have hnot2 : ¬ 2 ≤ n.factorization p := fun h2 =>
      hpNS ((hS p).mpr ⟨hpp, hpne2, (hpp.pow_dvd_iff_le_factorization hpos.ne').mpr h2⟩)
    exact Nat.le_antisymm (Nat.lt_succ_iff.mp (lt_of_not_ge hnot2)) hpos_v
  have hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967 := fun p hp => by
    have ⟨hppf, hpN⟩ := Finset.mem_sdiff.mp hp
    have ⟨hpp, hpdvd, _⟩ := Nat.mem_primeFactors.mp hppf
    have hpne2 : p ≠ 2 := fun h2 => hpN (Finset.mem_insert.mpr (Or.inl h2))
    have hpNK0 : p ∉ K0 := fun hK => hpN (Finset.mem_insert.mpr (Or.inr (Finset.mem_union_left _ hK)))
    have hpNS : p ∉ S := fun hS' => hpN (Finset.mem_insert.mpr (Or.inr (Finset.mem_union_right _ hS')))
    have hp2224 : 2224 ≤ p := by
      by_contra hlt
      rcases hall2224 p hpp hpdvd (lt_of_not_ge hlt) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hpne2 rfl
      · exact hpNK0 (by simp [K0])
      · exact hpNK0 (by simp [K0])
      · exact hpNK0 (by simp [K0])
      · exact hpNK0 (by simp [K0])
      · exact hpNK0 (by simp [K0])
      · exact hpNK0 (by simp [K0])
      · exact hpNK0 (by simp [K0])
    have hpm3 : p % 3 = 1 := by
      have hne0 : p % 3 ≠ 0 := fun h0 => by
        have h3 := (Nat.prime_dvd_prime_iff_eq prime_3 hpp).mp (Nat.dvd_of_mod_eq_zero h0)
        rw [← h3] at hp2224; norm_num at hp2224
      have hne2 : p % 3 ≠ 2 := fun h2 => hpNS (hmod2 p hpp
        (ne_of_gt (lt_of_lt_of_le (by norm_num) hp2224))
        (ne_of_gt (lt_of_lt_of_le (by norm_num) hp2224)) h2 hpdvd).1
      have hlt3 : p % 3 < 3 := Nat.mod_lt p (by decide)
      clear h hS hz7756 h3n h5n h7n h19n h31n h223n h607n hall2224 hmod2 hS_prime hS_pf hS_v2 hK0_pf hK0_disjS hK0_v1 hP_sub hP_v1
      omega
    exact ⟨hpp, hp2224, hpm3, fun h => hpNS (h ▸ h3967S)⟩
  exact ⟨hpos, hS_prime, hS_pf, hS_v2, hS_ne2, hK0_pf, hK0_disjS, hK0_v1, hP_sub, hP_v1, hP_prop⟩

private lemma h1_setup_P_div {n : ℕ} {S P : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (h3967S : 3967 ∈ S)
    (hall2224 : ∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hodd : n.factorization 3967 % 2 = 1)
    (hpos : 0 < n) (hS_pf : S ⊆ n.primeFactors)
    (hK0_pf : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ n.primeFactors)
    (hK0_v1 : ∀ q ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), n.factorization q = 1)
    (hP_def : P = n.primeFactors \ insert 2 (({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ∪ S))
    (hP_sub : P ⊆ n.primeFactors)
    (hP_v1 : ∀ p ∈ P, n.factorization p = 1)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967) :
    (∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r) ∧
    (∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r ∈ S) ∧
    (∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂) ∧
    (∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1) := by
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := (up_balance_nat h).2
  have hv31 : n.factorization 31 = 1 := hK0_v1 31 (by simp)
  have hv3 : n.factorization 3 = 1 := hK0_v1 3 (by simp)
  have hv5 : n.factorization 5 = 1 := hK0_v1 5 (by simp)
  have hv7 : n.factorization 7 = 1 := hK0_v1 7 (by simp)
  have hv19 : n.factorization 19 = 1 := hK0_v1 19 (by simp)
  have hv223 : n.factorization 223 = 1 := hK0_v1 223 (by simp)
  have hv607 : n.factorization 607 = 1 := hK0_v1 607 (by simp)
  have hP_no31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r := by
    intro p hp r hrp hr2 hrdvd
    have hpI := hP_prop p hp
    have hpv1 := hP_v1 p hp
    have hpdvd2n : p + 1 ∣ 2 * n := by
      have := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) (hP_sub hp)
      rw [hbal, hpv1, pow_one, add_comm] at this; exact this
    have hrn : r ∣ n := by
      rcases hrp.dvd_mul.mp (dvd_trans hrdvd hpdvd2n) with hr2' | hrn
      · exact (hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp hr2')).elim
      · exact hrn
    by_contra hlt
    have hr223 : r < 223 := lt_of_not_ge hlt
    rcases hall2224 r hrp hrn (lt_trans hr223 (by norm_num)) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hr2 rfl
    · have h3p : (p + 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hrdvd
      have hm1 := hpI.2.2.1; clear h hall2224 hodd hS_pf hK0_pf hK0_v1 hP_def hP_sub hP_v1 hP_prop hbal; omega
    · have h5 := simple_unique_supplier h prime_5 (by norm_num) hv5 (hP_sub hp)
        (hK0_pf (by simp : 19 ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ)))
        (by rw [hpv1, pow_one, add_comm]; exact hrdvd) (by rw [hv19]; decide)
      have h22 := hpI.2.1; rw [h5] at h22; norm_num at h22
    · have h7 := simple_unique_supplier h prime_7 (by norm_num) hv7 (hP_sub hp)
        (hK0_pf (by simp : 223 ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ)))
        (by rw [hpv1, pow_one, add_comm]; exact hrdvd) (by rw [hv223]; decide)
      have h22 := hpI.2.1; rw [h7] at h22; norm_num at h22
    · have h19 := simple_unique_supplier h prime_19 (by norm_num) hv19 (hP_sub hp)
        (hK0_pf (by simp : 607 ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ)))
        (by rw [hpv1, pow_one, add_comm]; exact hrdvd) (by rw [hv607]; decide)
      have h22 := hpI.2.1; rw [h19] at h22; norm_num at h22
    · have h31 := simple_unique_supplier h prime_31 (by norm_num) hv31 (hP_sub hp) (hS_pf h3967S)
        (by rw [hpv1, pow_one, add_comm]; exact hrdvd) (odd_3967_dvd_31 hodd)
      exact hpI.2.2.2 h31
    · exact absurd hr223 (by decide)
    · exact absurd hr223 (by decide)
  have hP_div : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r ∈ S := by
    intro p hp r hrp hr2 hrdvd
    have hpv1 := hP_v1 p hp
    have hpdvd2n : p + 1 ∣ 2 * n := by
      have := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) (hP_sub hp)
      rw [hbal, hpv1, pow_one, add_comm] at this; exact this
    have hrn : r ∣ n := by
      rcases hrp.dvd_mul.mp (dvd_trans hrdvd hpdvd2n) with hr2' | hrn
      · exact (hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp hr2')).elim
      · exact hrn
    have hr223 := hP_no31 p hp r hrp hr2 hrdvd
    by_cases hrS : r ∈ S
    · exact Or.inr (Or.inr (Or.inr (Or.inr hrS)))
    · by_cases hr223' : r = 223
      · exact Or.inr (Or.inr (Or.inl hr223'))
      · by_cases hr607' : r = 607
        · exact Or.inr (Or.inr (Or.inr (Or.inl hr607')))
        · left
          rw [hP_def]
          refine Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hrp, hrn, hpos.ne'⟩, ?_⟩
          intro hmem
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hmem
          rcases hmem with rfl | (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hS'
          · exact hr2 rfl
          · norm_num at hr223
          · norm_num at hr223
          · norm_num at hr223
          · norm_num at hr223
          · norm_num at hr223
          · exact hr223' rfl
          · exact hr607' rfl
          · exact hrS hS'
  have hP_uniq : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂ := by
    intro q hq p₁ hp₁ p₂ hp₂ hd₁ hd₂
    have ⟨hqp, hq2, hqv1⟩ : q.Prime ∧ q ≠ 2 ∧ n.factorization q = 1 := by
      rcases hq with hqP | rfl | rfl | rfl
      · exact ⟨(hP_prop q hqP).1, ne_of_gt (lt_of_lt_of_le (by norm_num) (hP_prop q hqP).2.1), hP_v1 q hqP⟩
      · exact ⟨prime_31, by norm_num, hv31⟩
      · exact ⟨prime_223, by norm_num, hv223⟩
      · exact ⟨prime_607, by norm_num, hv607⟩
    exact simple_unique_supplier h hqp hq2 hqv1 (hP_sub hp₁) (hP_sub hp₂)
      (by rw [hP_v1 p₁ hp₁, pow_one, add_comm]; exact hd₁)
      (by rw [hP_v1 p₂ hp₂, pow_one, add_comm]; exact hd₂)
  have hP_sqf : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1 := by
    intro q hq p hp hq2d
    have ⟨hqp, hq2, hqv1⟩ : q.Prime ∧ q ≠ 2 ∧ n.factorization q = 1 := by
      rcases hq with hqP | rfl | rfl | rfl
      · exact ⟨(hP_prop q hqP).1, ne_of_gt (lt_of_lt_of_le (by norm_num) (hP_prop q hqP).2.1), hP_v1 q hqP⟩
      · exact ⟨prime_31, by norm_num, hv31⟩
      · exact ⟨prime_223, by norm_num, hv223⟩
      · exact ⟨prime_607, by norm_num, hv607⟩
    have hpdvd2n : p + 1 ∣ 2 * n := by
      have := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) (hP_sub hp)
      rw [hbal, hP_v1 p hp, pow_one, add_comm] at this; exact this
    have hq2n : q ^ 2 ∣ n := by
      have hcop : Nat.Coprime (q ^ 2) 2 := (Nat.coprime_two_right.mpr (hqp.odd_of_ne_two hq2)).pow_left 2
      exact hcop.dvd_of_dvd_mul_left (dvd_trans hq2d hpdvd2n)
    have hle := (hqp.pow_dvd_iff_le_factorization hpos.ne').mp hq2n
    rw [hqv1] at hle; norm_num at hle
  exact ⟨hP_no31, hP_div, hP_uniq, hP_sqf⟩



private lemma higher_S_bound_card3_20809 {S F : Finset ℕ}
    (h3967 : 3967 ∈ S) (hcard3 : S.card = 3)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hother : ∀ w ∈ S.erase 3967, 20809 ≤ w)
    (hF : ∀ s ∈ F, s.Prime ∧ 3 ≤ s ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r ∈ S) ∧
      ordCompl[2] (s + 1) ≠ 1 ∧ ∀ w ∈ S, ordCompl[2] (s + 1) ≠ w) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (100000029 / 100000000 : ℚ) :=
  higher_S_bound_gen (wlb := 20809) (eps := 95 / 10 ^ 9) (B := 100000029 / 100000000)
    h3967 (le_of_eq hcard3) (by norm_num) hS_prime hother
    (fun k hk => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> norm_num)
    (by norm_num) (by norm_num) hF

/- ### 2. `TreeCert` with optional excluded prime `excl ∉ P` and `WSlot` fiber bounds -/

private def isCompWit (m d : ℕ) : Bool :=
  Nat.blt 1 d && Nat.blt d m && (m % d == 0)

private def isBadChild (excl m d : ℕ) : Bool :=
  (d == 0 && excl != 0 && m == excl) || isCompWit m d

private lemma not_prime_of_isCompWit {m d : ℕ} (h : isCompWit m d = true) : ¬ m.Prime := by
  simp only [isCompWit, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h3) h1 h2

private lemma false_of_isBadChild {P : Finset ℕ} {excl y d : ℕ}
    (hexcl : excl ≠ 0 → excl ∉ P) (hyP : y ∈ P) (hyp : y.Prime)
    (hbad : isBadChild excl y d = true) : False := by
  simp only [isBadChild, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hbad
  rcases hbad with ⟨⟨_, hne0⟩, hyex⟩ | hcomp
  · exact hexcl hne0 (hyex ▸ hyP)
  · exact not_prime_of_isCompWit hcomp hyp

private lemma child_next_cases_no31_446 {a y : ℕ} (ha_p : a.Prime) (ha3 : 3 ≤ a) (ha_m3 : a % 3 = 1)
    (hy_p : y.Prime) (hy3 : 3 ≤ y) (hy_m3 : y % 3 = 1)
    (hdvd : a ∣ y + 1) (hsqf : ¬ a ^ 2 ∣ y + 1)
    (hodd223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ y + 1 → 223 ≤ r) :
    y = 2 * a - 1 ∨ y = 8 * a - 1 ∨ y = 32 * a - 1 ∨ y = 128 * a - 1 ∨ 446 * a - 1 ≤ y := by
  by_cases hoc : ordCompl[2] (y + 1) = a
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hy_m3 ha_m3 hoc
    rcases nat_cases_5 t with rfl | rfl | rfl | rfl | ht4
    · left; norm_num at ht; omega
    · right; left; norm_num at ht; omega
    · right; right; left; norm_num at ht; omega
    · right; right; right; left; norm_num at ht; omega
    · right; right; right; right
      have hpow : 512 ≤ 2 ^ (2 * t + 1) := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 9 ≤ 2 * t + 1 by omega)
        norm_num at this; exact this
      have hmul := Nat.mul_le_mul_right a hpow
      omega
  · right; right; right; right
    obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime ha_p (by omega) hdvd hsqf hoc
    have hr223 := hodd223 r hrp hr2 hrdvd
    have h2ar := two_mul_three_primes_le hy_p hy3 ha_p (by omega) hrp hr2 hrne hdvd hrdvd
    have hmul : 446 * a ≤ 2 * a * r := by nlinarith
    omega

private lemma child_lb_16381_h1 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 16381 ∣ c + 1) (hsqf : ¬ 16381 ^ 2 ∣ c + 1) (hsqf223 : ¬ 223 ^ 2 ∣ c + 1)
    (hodd223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r)
    (hdiv2224 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → r = 223 ∨ 2224 ≤ r) :
    33548287 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 16381
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num : 16381 % 3 = 1) hoc
    rcases nat_cases_6 t with rfl | rfl | rfl | rfl | rfl | ht5
    · norm_num at ht
      exact (not_prime_of_mul (a := 181) (b := 181) (by norm_num) (by norm_num) (by clear * - ht; omega) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 18721) (by norm_num) (by norm_num) (by clear * - ht; omega) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 19) (b := 27589) (by norm_num) (by norm_num) (by clear * - ht; omega) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 233) (b := 8999) (by norm_num) (by norm_num) (by clear * - ht; omega) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 1198153) (by norm_num) (by norm_num) (by clear * - ht; omega) hc_p).elim
    · have hpow : 2048 ≤ 2 ^ (2 * t + 1) := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 11 ≤ 2 * t + 1 by clear * - ht5; omega)
        norm_num at this; exact this
      have hmul := Nat.mul_le_mul_right 16381 hpow
      clear * - ht hmul; omega
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_16381 (by norm_num) hdvd hsqf hoc
    rcases hdiv2224 r hrp hr2 hrdvd with rfl | hr2224
    · rcases two_prime_odd_pow_or_third hc_p hc3 hc_mod3 prime_16381 (by norm_num) (by norm_num)
          prime_223 (by norm_num) (by norm_num) (by norm_num) hdvd hrdvd hsqf hsqf223 with
        ⟨t, ht⟩ | ⟨r', hr'p, hr'2, _, _, hr'd, hr'le⟩
      · rcases nat_cases_3 t with rfl | rfl | ht2
        · norm_num at ht
          exact (not_prime_of_mul (a := 5) (b := 1461185) (by norm_num) (by norm_num) (by clear * - ht; omega) hc_p).elim
        · norm_num at ht
          exact (not_prime_of_mul (a := 43) (b := 679621) (by norm_num) (by norm_num) (by clear * - ht; omega) hc_p).elim
        · have hpow : 32 ≤ 2 ^ (2 * t + 1) := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 5 ≤ 2 * t + 1 by clear * - ht2; omega)
            norm_num at this; exact this
          have hmul := Nat.mul_le_mul_right (16381 * 223) hpow
          clear * - ht hmul; omega
      · have hr'223ge : 223 ≤ r' := hodd223 r' hr'p hr'2 hr'd
        clear * - hr'le hr'223ge; nlinarith
    · have h2cr := two_mul_three_primes_le hc_p hc3 prime_16381 (by norm_num) hrp hr2 hrne hdvd hrdvd
      have hmul : 2 * 16381 * 2224 ≤ 2 * 16381 * r := Nat.mul_le_mul_left (2 * 16381) hr2224
      clear * - h2cr hmul; omega

private lemma start_223_cases_h1 {s : ℕ} (hs_p : s.Prime) (hs_lo : 2224 ≤ s) (hs_mod3 : s % 3 = 1)
    (hdvd : 223 ∣ s + 1) (hsqf : ¬ 223 ^ 2 ∣ s + 1)
    (hdiv : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r = 223 ∨ r = 3967 ∨ 20809 ≤ r) :
    s = 1769281 ∨ 7077127 ≤ s := by
  have hs3 : 3 ≤ s := le_trans (by norm_num) hs_lo
  by_cases hoc : ordCompl[2] (s + 1) = 223
  · right
    obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num) hoc
    rcases nat_cases_9 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ht8
    · norm_num at ht; clear * - ht hs_lo; omega
    · norm_num at ht; clear * - ht hs_lo; omega
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 1427) (by norm_num) (by norm_num) (by clear * - ht; omega) hs_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 17) (b := 1679) (by norm_num) (by norm_num) (by clear * - ht; omega) hs_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 22835) (by norm_num) (by norm_num) (by clear * - ht; omega) hs_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 13) (b := 35131) (by norm_num) (by norm_num) (by clear * - ht; omega) hs_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 365363) (by norm_num) (by norm_num) (by clear * - ht; omega) hs_p).elim
    · norm_num at ht; clear * - ht; omega
    · have hpow : 131072 ≤ 2 ^ (2 * t + 1) := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 17 ≤ 2 * t + 1 by clear * - ht8; omega)
        norm_num at this; exact this
      have hm := Nat.mul_le_mul_right 223 hpow
      clear * - ht hm; omega
  · obtain ⟨r, hrp, hr2, hr223, hrdvd⟩ := exists_other_odd_prime prime_223 (by norm_num) hdvd hsqf hoc
    rcases hdiv r hrp hr2 hrdvd with rfl | rfl | hr20809
    · exact (hr223 rfl).elim
    · by_cases hsq39 : 3967 ^ 2 ∣ s + 1
      · right
        have hle := Nat.le_of_dvd (Nat.succ_pos s) hsq39
        clear * - hle; omega
      · rcases two_prime_odd_pow_or_third hs_p hs3 hs_mod3 prime_223 (by norm_num) (by norm_num)
            prime_3967 (by norm_num) (by norm_num) (by norm_num) hdvd hrdvd hsqf hsq39 with
          ⟨t, ht⟩ | ⟨r', hr'p, hr'2, hr'223, hr'3967, hr'd, hr'le⟩
        · rcases nat_cases_2 t with rfl | ht1
          · left; norm_num at ht; clear * - ht; omega
          · right
            have hpow : 8 ≤ 2 ^ (2 * t + 1) := by
              have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 3 ≤ 2 * t + 1 by clear * - ht1; omega)
              norm_num at this; exact this
            have hm := Nat.mul_le_mul_right (223 * 3967) hpow
            clear * - ht hm; omega
        · right
          have hr'ge : 20809 ≤ r' := by
            rcases hdiv r' hr'p hr'2 hr'd with h | h | h
            · exact (hr'223 h).elim
            · exact (hr'3967 h).elim
            · exact h
          clear * - hr'le hr'ge; nlinarith
    · right
      have h2sr := two_mul_three_primes_le hs_p hs3 prime_223 (by norm_num) hrp hr2 hr223 hdvd hrdvd
      have hm := Nat.mul_le_mul_left (2 * 223) hr20809
      clear * - h2sr hm; omega

private inductive TreeCert
  | std
  | peel2 (sub : TreeCert)
  | peel8 (d2 : ℕ) (sub : TreeCert)
  | peel32sub (d2 d8 : ℕ) (sub : TreeCert)
  | peel128sub (d2 d8 d32 : ℕ) (sub : TreeCert)
  | peel446 (d2 d8 d32 d128 : ℕ)
  deriving Repr

private def validTree (excl s : ℕ) : TreeCert → Bool
  | .std => true
  | .peel2 sub => validTree excl (2 * s - 1) sub
  | .peel8 d2 sub => isBadChild excl (2 * s - 1) d2 && validTree excl (8 * s - 1) sub
  | .peel32sub d2 d8 sub =>
      isBadChild excl (2 * s - 1) d2 && isBadChild excl (8 * s - 1) d8 &&
      validTree excl (32 * s - 1) sub
  | .peel128sub d2 d8 d32 sub =>
      isBadChild excl (2 * s - 1) d2 && isBadChild excl (8 * s - 1) d8 &&
      isBadChild excl (32 * s - 1) d32 && validTree excl (128 * s - 1) sub
  | .peel446 d2 d8 d32 d128 =>
      isBadChild excl (2 * s - 1) d2 && isBadChild excl (8 * s - 1) d8 &&
      isBadChild excl (32 * s - 1) d32 && isBadChild excl (128 * s - 1) d128

private def evalTree (s : ℕ) : TreeCert → ℕ × ℕ
  | .std => (s + 1, s - 1)
  | .peel2 sub => let r := evalTree (2 * s - 1) sub; ((s + 1) * r.1, s * r.2)
  | .peel8 _ sub => let r := evalTree (8 * s - 1) sub; ((s + 1) * r.1, s * r.2)
  | .peel32sub _ _ sub => let r := evalTree (32 * s - 1) sub; ((s + 1) * r.1, s * r.2)
  | .peel128sub _ _ _ sub => let r := evalTree (128 * s - 1) sub; ((s + 1) * r.1, s * r.2)
  | .peel446 _ _ _ _ => ((s + 1) * (446 * s), s * (446 * s - 2))

private lemma evalTree_pos_and_ge : ∀ (c : TreeCert) (s : ℕ), 3 ≤ s →
    0 < (evalTree s c).2 ∧ ((s : ℚ) + 1) / (s : ℚ) ≤ ((evalTree s c).1 : ℚ) / ((evalTree s c).2 : ℚ)
  | .std, s, hs => by
    refine ⟨by simp [evalTree]; omega, ?_⟩
    simp only [evalTree]
    have hsq : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
    have hsub : ((s - 1 : ℕ) : ℚ) = (s : ℚ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ s)
    rw [hsub]; push_cast
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  | .peel2 sub, s, hs => by
    have ⟨hpos, hge⟩ := evalTree_pos_and_ge sub (2 * s - 1) (by omega)
    have hge1 : (1 : ℚ) ≤ ((evalTree (2 * s - 1) sub).1 : ℚ) / ((evalTree (2 * s - 1) sub).2 : ℚ) := by
      refine le_trans ?_ hge
      have hsq : (5 : ℚ) ≤ ((2 * s - 1 : ℕ) : ℚ) := by exact_mod_cast (show 5 ≤ 2 * s - 1 by omega)
      rw [one_le_div (by linarith)]; linarith
    refine ⟨by simp only [evalTree]; exact Nat.mul_pos (by omega) hpos, ?_⟩
    simp only [evalTree]; push_cast
    rw [mul_div_mul_comm]
    exact le_mul_of_one_le_right (by positivity) hge1
  | .peel8 _ sub, s, hs => by
    have ⟨hpos, hge⟩ := evalTree_pos_and_ge sub (8 * s - 1) (by omega)
    have hge1 : (1 : ℚ) ≤ ((evalTree (8 * s - 1) sub).1 : ℚ) / ((evalTree (8 * s - 1) sub).2 : ℚ) := by
      refine le_trans ?_ hge
      have hsq : (23 : ℚ) ≤ ((8 * s - 1 : ℕ) : ℚ) := by exact_mod_cast (show 23 ≤ 8 * s - 1 by omega)
      rw [one_le_div (by linarith)]; linarith
    refine ⟨by simp only [evalTree]; exact Nat.mul_pos (by omega) hpos, ?_⟩
    simp only [evalTree]; push_cast
    rw [mul_div_mul_comm]
    exact le_mul_of_one_le_right (by positivity) hge1
  | .peel32sub _ _ sub, s, hs => by
    have ⟨hpos, hge⟩ := evalTree_pos_and_ge sub (32 * s - 1) (by omega)
    have hge1 : (1 : ℚ) ≤ ((evalTree (32 * s - 1) sub).1 : ℚ) / ((evalTree (32 * s - 1) sub).2 : ℚ) := by
      refine le_trans ?_ hge
      have hsq : (95 : ℚ) ≤ ((32 * s - 1 : ℕ) : ℚ) := by exact_mod_cast (show 95 ≤ 32 * s - 1 by omega)
      rw [one_le_div (by linarith)]; linarith
    refine ⟨by simp only [evalTree]; exact Nat.mul_pos (by omega) hpos, ?_⟩
    simp only [evalTree]; push_cast
    rw [mul_div_mul_comm]
    exact le_mul_of_one_le_right (by positivity) hge1
  | .peel128sub _ _ _ sub, s, hs => by
    have ⟨hpos, hge⟩ := evalTree_pos_and_ge sub (128 * s - 1) (by omega)
    have hge1 : (1 : ℚ) ≤ ((evalTree (128 * s - 1) sub).1 : ℚ) / ((evalTree (128 * s - 1) sub).2 : ℚ) := by
      refine le_trans ?_ hge
      have hsq : (383 : ℚ) ≤ ((128 * s - 1 : ℕ) : ℚ) := by exact_mod_cast (show 383 ≤ 128 * s - 1 by omega)
      rw [one_le_div (by linarith)]; linarith
    refine ⟨by simp only [evalTree]; exact Nat.mul_pos (by omega) hpos, ?_⟩
    simp only [evalTree]; push_cast
    rw [mul_div_mul_comm]
    exact le_mul_of_one_le_right (by positivity) hge1
  | .peel446 _ _ _ _, s, hs => by
    refine ⟨by simp only [evalTree]; exact Nat.mul_pos (by omega) (by omega), ?_⟩
    simp only [evalTree]
    have hsq : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
    have hsub : ((446 * s - 2 : ℕ) : ℚ) = 446 * (s : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    push_cast; rw [hsub, mul_div_mul_comm]
    exact le_mul_of_one_le_right (by positivity) (by rw [one_le_div (by linarith)]; linarith)

private lemma evalTree_ge_one (c : TreeCert) {s : ℕ} (hs : 3 ≤ s) :
    (1 : ℚ) ≤ ((evalTree s c).1 : ℚ) / ((evalTree s c).2 : ℚ) := by
  have hge := (evalTree_pos_and_ge c s hs).2
  have hsq : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
  exact le_trans (by rw [one_le_div (by linarith)]; linarith) hge

private lemma chain_prod_le_treeCert {P : Finset ℕ} {excl : ℕ}
    (hexcl : excl ≠ 0 → excl ∉ P)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hP_no31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r)
    (hP_sqf : ∀ q ∈ P, ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1) :
    ∀ (c : TreeCert) (L : List ℕ) (hL : L ≠ []),
      (∀ u ∈ L, u ∈ P) →
      (∀ i (hi : i + 1 < L.length), L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) →
      validTree excl (L[0]'(List.length_pos_of_ne_nil hL)) c = true →
      ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤
        ((evalTree (L[0]'(List.length_pos_of_ne_nil hL)) c).1 : ℚ) /
        ((evalTree (L[0]'(List.length_pos_of_ne_nil hL)) c).2 : ℚ)
  | .std, L, hL, hmemL, hstepL, _ => by
    have hge3 : ∀ y ∈ L, 3 ≤ y := fun y hy => le_trans (by norm_num) (hP_prop y (hmemL y hy)).2.1
    have hcp := chain_prod_le hL hge3 (fun i hi => (hstepL i hi).2)
    set s := L[0]'(List.length_pos_of_ne_nil hL)
    have hs3 : 3 ≤ s := hge3 s (List.getElem_mem (List.length_pos_of_ne_nil hL))
    have hsub : ((s - 1 : ℕ) : ℚ) = (s : ℚ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ s)
    simpa [evalTree, hsub] using hcp
  | .peel2 sub, L, hL, hmemL, hstepL, hval => by
    cases L with
    | nil => exact (hL rfl).elim
    | cons a rest =>
      have haP : a ∈ P := hmemL a (by simp)
      have haI := hP_prop a haP
      have ha3 : 3 ≤ a := le_trans (by norm_num) haI.2.1
      cases rest with
      | nil =>
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
          Finset.prod_empty, mul_one, List.getElem_cons_zero]
        exact (evalTree_pos_and_ge (.peel2 sub) a ha3).2
      | cons y rest' =>
        have hyP : y ∈ P := hmemL y (by simp)
        have hyI := hP_prop y hyP
        have hadvd : a ∣ y + 1 := by simpa using (hstepL 0 (by simp)).1
        have hge3 : ∀ u ∈ (a :: y :: rest'), 3 ≤ u := fun u hu => le_trans (by norm_num) (hP_prop u (hmemL u hu)).2.1
        have hdbl : ∀ i, (hi : i + 1 < (a :: y :: rest').length) → 2 * (a :: y :: rest')[i] ≤ (a :: y :: rest')[i + 1] + 1 :=
          fun i hi => (hstepL i hi).2
        have ha_not_R : a ∉ (y :: rest').toFinset := by
          intro haR
          obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp haR)
          have hj' : j + 1 < (a :: y :: rest').length := by simp only [List.length_cons] at hj ⊢; omega
          have hlt := chain_strictMono hge3 hdbl 0 (j + 1) (by simp) hj' (by omega)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
          exact ne_of_lt hlt hj_eq.symm
        rw [List.toFinset_cons, Finset.prod_insert ha_not_R]
        simp only [List.getElem_cons_zero, validTree, evalTree] at hval ⊢
        push_cast; rw [mul_div_mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hcases := child_next_cases_no31_446 haI.1 ha3 haI.2.2.1 hyI.1 (le_trans (by norm_num) hyI.2.1)
          hyI.2.2.1 hadvd (hP_sqf a haP y hyP) (hP_no31 y hyP)
        have hstepR : ∀ i (hi : i + 1 < (y :: rest').length),
            (y :: rest')[i] ∣ (y :: rest')[i + 1] + 1 ∧ 2 * (y :: rest')[i] ≤ (y :: rest')[i + 1] + 1 := fun i hi => by
          have := hstepL (i + 1) (by simp only [List.length_cons] at hi ⊢; omega); simpa using this
        rcases hcases with hy2 | hy_ge8
        · have hih := chain_prod_le_treeCert hexcl hP_prop hP_no31 hP_sqf sub (y :: rest') (List.cons_ne_nil _ _)
            (fun u hu => hmemL u (List.mem_cons_of_mem a hu)) hstepR (by simpa [hy2] using hval)
          simpa [hy2] using hih
        · have hyge : 8 * a - 1 ≤ y := by rcases hy_ge8 with h8 | h32 | h128 | h446 <;> omega
          have hcp := chain_prod_le (L := y :: rest') (List.cons_ne_nil _ _)
            (fun u hu => hge3 u (List.mem_cons_of_mem a hu)) (fun i hi => (hstepR i hi).2)
          simp only [List.getElem_cons_zero] at hcp; push_cast at hcp
          have hge_sub := (evalTree_pos_and_ge sub (2 * a - 1) (by omega)).2
          refine hcp.trans (le_trans ?_ hge_sub)
          have haq : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha3
          have hyq : 8 * (a : ℚ) - 1 ≤ (y : ℚ) := by
            have h1 : ((8 * a - 1 : ℕ) : ℚ) ≤ (y : ℚ) := by exact_mod_cast hyge
            rw [Nat.cast_sub (by omega)] at h1; push_cast at h1; exact h1
          have h2a : ((2 * a - 1 : ℕ) : ℚ) = 2 * (a : ℚ) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [h2a, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  | .peel8 d2 sub, L, hL, hmemL, hstepL, hval => by
    cases L with
    | nil => exact (hL rfl).elim
    | cons a rest =>
      have haP : a ∈ P := hmemL a (by simp)
      have haI := hP_prop a haP
      have ha3 : 3 ≤ a := le_trans (by norm_num) haI.2.1
      cases rest with
      | nil =>
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
          Finset.prod_empty, mul_one, List.getElem_cons_zero]
        exact (evalTree_pos_and_ge (.peel8 d2 sub) a ha3).2
      | cons y rest' =>
        have hyP : y ∈ P := hmemL y (by simp)
        have hyI := hP_prop y hyP
        have hadvd : a ∣ y + 1 := by simpa using (hstepL 0 (by simp)).1
        have hge3 : ∀ u ∈ (a :: y :: rest'), 3 ≤ u := fun u hu => le_trans (by norm_num) (hP_prop u (hmemL u hu)).2.1
        have hdbl : ∀ i, (hi : i + 1 < (a :: y :: rest').length) → 2 * (a :: y :: rest')[i] ≤ (a :: y :: rest')[i + 1] + 1 :=
          fun i hi => (hstepL i hi).2
        have ha_not_R : a ∉ (y :: rest').toFinset := by
          intro haR
          obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp haR)
          have hj' : j + 1 < (a :: y :: rest').length := by simp only [List.length_cons] at hj ⊢; omega
          have hlt := chain_strictMono hge3 hdbl 0 (j + 1) (by simp) hj' (by omega)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
          exact ne_of_lt hlt hj_eq.symm
        rw [List.toFinset_cons, Finset.prod_insert ha_not_R]
        simp only [List.getElem_cons_zero, validTree, Bool.and_eq_true, evalTree] at hval ⊢
        obtain ⟨hd2, hsub⟩ := hval
        push_cast; rw [mul_div_mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hcases := child_next_cases_no31_446 haI.1 ha3 haI.2.2.1 hyI.1 (le_trans (by norm_num) hyI.2.1)
          hyI.2.2.1 hadvd (hP_sqf a haP y hyP) (hP_no31 y hyP)
        have hstepR : ∀ i (hi : i + 1 < (y :: rest').length),
            (y :: rest')[i] ∣ (y :: rest')[i + 1] + 1 ∧ 2 * (y :: rest')[i] ≤ (y :: rest')[i + 1] + 1 := fun i hi => by
          have := hstepL (i + 1) (by simp only [List.length_cons] at hi ⊢; omega); simpa using this
        rcases hcases with hy2 | hy8 | hy_ge32
        · exact (false_of_isBadChild hexcl hyP hyI.1 (hy2 ▸ hd2)).elim
        · have hih := chain_prod_le_treeCert hexcl hP_prop hP_no31 hP_sqf sub (y :: rest') (List.cons_ne_nil _ _)
            (fun u hu => hmemL u (List.mem_cons_of_mem a hu)) hstepR (by simpa [hy8] using hsub)
          simpa [hy8] using hih
        · have hyge : 32 * a - 1 ≤ y := by rcases hy_ge32 with h32 | h128 | h446 <;> omega
          have hcp := chain_prod_le (L := y :: rest') (List.cons_ne_nil _ _)
            (fun u hu => hge3 u (List.mem_cons_of_mem a hu)) (fun i hi => (hstepR i hi).2)
          simp only [List.getElem_cons_zero] at hcp; push_cast at hcp
          have hge_sub := (evalTree_pos_and_ge sub (8 * a - 1) (by omega)).2
          refine hcp.trans (le_trans ?_ hge_sub)
          have haq : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha3
          have hyq : 32 * (a : ℚ) - 1 ≤ (y : ℚ) := by
            have h1 : ((32 * a - 1 : ℕ) : ℚ) ≤ (y : ℚ) := by exact_mod_cast hyge
            rw [Nat.cast_sub (by omega)] at h1; push_cast at h1; exact h1
          have h8a : ((8 * a - 1 : ℕ) : ℚ) = 8 * (a : ℚ) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [h8a, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  | .peel32sub d2 d8 sub, L, hL, hmemL, hstepL, hval => by
    cases L with
    | nil => exact (hL rfl).elim
    | cons a rest =>
      have haP : a ∈ P := hmemL a (by simp)
      have haI := hP_prop a haP
      have ha3 : 3 ≤ a := le_trans (by norm_num) haI.2.1
      cases rest with
      | nil =>
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
          Finset.prod_empty, mul_one, List.getElem_cons_zero]
        exact (evalTree_pos_and_ge (.peel32sub d2 d8 sub) a ha3).2
      | cons y rest' =>
        have hyP : y ∈ P := hmemL y (by simp)
        have hyI := hP_prop y hyP
        have hadvd : a ∣ y + 1 := by simpa using (hstepL 0 (by simp)).1
        have hge3 : ∀ u ∈ (a :: y :: rest'), 3 ≤ u := fun u hu => le_trans (by norm_num) (hP_prop u (hmemL u hu)).2.1
        have hdbl : ∀ i, (hi : i + 1 < (a :: y :: rest').length) → 2 * (a :: y :: rest')[i] ≤ (a :: y :: rest')[i + 1] + 1 :=
          fun i hi => (hstepL i hi).2
        have ha_not_R : a ∉ (y :: rest').toFinset := by
          intro haR
          obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp haR)
          have hj' : j + 1 < (a :: y :: rest').length := by simp only [List.length_cons] at hj ⊢; omega
          have hlt := chain_strictMono hge3 hdbl 0 (j + 1) (by simp) hj' (by omega)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
          exact ne_of_lt hlt hj_eq.symm
        rw [List.toFinset_cons, Finset.prod_insert ha_not_R]
        simp only [List.getElem_cons_zero, validTree, Bool.and_eq_true, evalTree] at hval ⊢
        obtain ⟨⟨hd2, hd8⟩, hsub⟩ := hval
        push_cast; rw [mul_div_mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hcases := child_next_cases_no31_446 haI.1 ha3 haI.2.2.1 hyI.1 (le_trans (by norm_num) hyI.2.1)
          hyI.2.2.1 hadvd (hP_sqf a haP y hyP) (hP_no31 y hyP)
        have hstepR : ∀ i (hi : i + 1 < (y :: rest').length),
            (y :: rest')[i] ∣ (y :: rest')[i + 1] + 1 ∧ 2 * (y :: rest')[i] ≤ (y :: rest')[i + 1] + 1 := fun i hi => by
          have := hstepL (i + 1) (by simp only [List.length_cons] at hi ⊢; omega); simpa using this
        rcases hcases with hy2 | hy8 | hy32 | hy_ge128
        · exact (false_of_isBadChild hexcl hyP hyI.1 (hy2 ▸ hd2)).elim
        · exact (false_of_isBadChild hexcl hyP hyI.1 (hy8 ▸ hd8)).elim
        · have hih := chain_prod_le_treeCert hexcl hP_prop hP_no31 hP_sqf sub (y :: rest') (List.cons_ne_nil _ _)
            (fun u hu => hmemL u (List.mem_cons_of_mem a hu)) hstepR (by simpa [hy32] using hsub)
          simpa [hy32] using hih
        · have hyge : 128 * a - 1 ≤ y := by rcases hy_ge128 with h128 | h446 <;> omega
          have hcp := chain_prod_le (L := y :: rest') (List.cons_ne_nil _ _)
            (fun u hu => hge3 u (List.mem_cons_of_mem a hu)) (fun i hi => (hstepR i hi).2)
          simp only [List.getElem_cons_zero] at hcp; push_cast at hcp
          have hge_sub := (evalTree_pos_and_ge sub (32 * a - 1) (by omega)).2
          refine hcp.trans (le_trans ?_ hge_sub)
          have haq : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha3
          have hyq : 128 * (a : ℚ) - 1 ≤ (y : ℚ) := by
            have h1 : ((128 * a - 1 : ℕ) : ℚ) ≤ (y : ℚ) := by exact_mod_cast hyge
            rw [Nat.cast_sub (by omega)] at h1; push_cast at h1; exact h1
          have h32a : ((32 * a - 1 : ℕ) : ℚ) = 32 * (a : ℚ) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [h32a, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  | .peel128sub d2 d8 d32 sub, L, hL, hmemL, hstepL, hval => by
    cases L with
    | nil => exact (hL rfl).elim
    | cons a rest =>
      have haP : a ∈ P := hmemL a (by simp)
      have haI := hP_prop a haP
      have ha3 : 3 ≤ a := le_trans (by norm_num) haI.2.1
      cases rest with
      | nil =>
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
          Finset.prod_empty, mul_one, List.getElem_cons_zero]
        exact (evalTree_pos_and_ge (.peel128sub d2 d8 d32 sub) a ha3).2
      | cons y rest' =>
        have hyP : y ∈ P := hmemL y (by simp)
        have hyI := hP_prop y hyP
        have hadvd : a ∣ y + 1 := by simpa using (hstepL 0 (by simp)).1
        have hge3 : ∀ u ∈ (a :: y :: rest'), 3 ≤ u := fun u hu => le_trans (by norm_num) (hP_prop u (hmemL u hu)).2.1
        have hdbl : ∀ i, (hi : i + 1 < (a :: y :: rest').length) → 2 * (a :: y :: rest')[i] ≤ (a :: y :: rest')[i + 1] + 1 :=
          fun i hi => (hstepL i hi).2
        have ha_not_R : a ∉ (y :: rest').toFinset := by
          intro haR
          obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp haR)
          have hj' : j + 1 < (a :: y :: rest').length := by simp only [List.length_cons] at hj ⊢; omega
          have hlt := chain_strictMono hge3 hdbl 0 (j + 1) (by simp) hj' (by omega)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
          exact ne_of_lt hlt hj_eq.symm
        rw [List.toFinset_cons, Finset.prod_insert ha_not_R]
        simp only [List.getElem_cons_zero, validTree, Bool.and_eq_true, evalTree] at hval ⊢
        obtain ⟨⟨⟨hd2, hd8⟩, hd32⟩, hsub⟩ := hval
        push_cast; rw [mul_div_mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hcases := child_next_cases_no31_446 haI.1 ha3 haI.2.2.1 hyI.1 (le_trans (by norm_num) hyI.2.1)
          hyI.2.2.1 hadvd (hP_sqf a haP y hyP) (hP_no31 y hyP)
        have hstepR : ∀ i (hi : i + 1 < (y :: rest').length),
            (y :: rest')[i] ∣ (y :: rest')[i + 1] + 1 ∧ 2 * (y :: rest')[i] ≤ (y :: rest')[i + 1] + 1 := fun i hi => by
          have := hstepL (i + 1) (by simp only [List.length_cons] at hi ⊢; omega); simpa using this
        rcases hcases with hy2 | hy8 | hy32 | hy128 | hy446
        · exact (false_of_isBadChild hexcl hyP hyI.1 (hy2 ▸ hd2)).elim
        · exact (false_of_isBadChild hexcl hyP hyI.1 (hy8 ▸ hd8)).elim
        · exact (false_of_isBadChild hexcl hyP hyI.1 (hy32 ▸ hd32)).elim
        · have hih := chain_prod_le_treeCert hexcl hP_prop hP_no31 hP_sqf sub (y :: rest') (List.cons_ne_nil _ _)
            (fun u hu => hmemL u (List.mem_cons_of_mem a hu)) hstepR (by simpa [hy128] using hsub)
          simpa [hy128] using hih
        · have hcp := chain_prod_le (L := y :: rest') (List.cons_ne_nil _ _)
            (fun u hu => hge3 u (List.mem_cons_of_mem a hu)) (fun i hi => (hstepR i hi).2)
          simp only [List.getElem_cons_zero] at hcp; push_cast at hcp
          have hge_sub := (evalTree_pos_and_ge sub (128 * a - 1) (by omega)).2
          refine hcp.trans (le_trans ?_ hge_sub)
          have haq : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha3
          have hyq : 446 * (a : ℚ) - 1 ≤ (y : ℚ) := by
            have h1 : ((446 * a - 1 : ℕ) : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy446
            rw [Nat.cast_sub (by omega)] at h1; push_cast at h1; exact h1
          have h128a : ((128 * a - 1 : ℕ) : ℚ) = 128 * (a : ℚ) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [h128a, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  | .peel446 d2 d8 d32 d128, L, hL, hmemL, hstepL, hval => by
    cases L with
    | nil => exact (hL rfl).elim
    | cons a rest =>
      have haP : a ∈ P := hmemL a (by simp)
      have haI := hP_prop a haP
      have ha3 : 3 ≤ a := le_trans (by norm_num) haI.2.1
      cases rest with
      | nil =>
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
          Finset.prod_empty, mul_one, List.getElem_cons_zero]
        exact (evalTree_pos_and_ge (.peel446 d2 d8 d32 d128) a ha3).2
      | cons y rest' =>
        have hyP : y ∈ P := hmemL y (by simp)
        have hyI := hP_prop y hyP
        have hadvd : a ∣ y + 1 := by simpa using (hstepL 0 (by simp)).1
        have hge3 : ∀ u ∈ (a :: y :: rest'), 3 ≤ u := fun u hu => le_trans (by norm_num) (hP_prop u (hmemL u hu)).2.1
        have hdbl : ∀ i, (hi : i + 1 < (a :: y :: rest').length) → 2 * (a :: y :: rest')[i] ≤ (a :: y :: rest')[i + 1] + 1 :=
          fun i hi => (hstepL i hi).2
        have ha_not_R : a ∉ (y :: rest').toFinset := by
          intro haR
          obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp haR)
          have hj' : j + 1 < (a :: y :: rest').length := by simp only [List.length_cons] at hj ⊢; omega
          have hlt := chain_strictMono hge3 hdbl 0 (j + 1) (by simp) hj' (by omega)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
          exact ne_of_lt hlt hj_eq.symm
        rw [List.toFinset_cons, Finset.prod_insert ha_not_R]
        simp only [List.getElem_cons_zero, validTree, Bool.and_eq_true, evalTree] at hval ⊢
        obtain ⟨⟨⟨hd2, hd8⟩, hd32⟩, hd128⟩ := hval
        have hsub : ((446 * a - 2 : ℕ) : ℚ) = 446 * (a : ℚ) - 2 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        push_cast; rw [hsub, mul_div_mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hcases := child_next_cases_no31_446 haI.1 ha3 haI.2.2.1 hyI.1 (le_trans (by norm_num) hyI.2.1)
          hyI.2.2.1 hadvd (hP_sqf a haP y hyP) (hP_no31 y hyP)
        have hyge : 446 * a - 1 ≤ y := by
          rcases hcases with hy2 | hy8 | hy32 | hy128 | hy446
          · exact (false_of_isBadChild hexcl hyP hyI.1 (hy2 ▸ hd2)).elim
          · exact (false_of_isBadChild hexcl hyP hyI.1 (hy8 ▸ hd8)).elim
          · exact (false_of_isBadChild hexcl hyP hyI.1 (hy32 ▸ hd32)).elim
          · exact (false_of_isBadChild hexcl hyP hyI.1 (hy128 ▸ hd128)).elim
          · exact hy446
        have hcp := chain_prod_le (L := y :: rest') (List.cons_ne_nil _ _)
          (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
          (fun i hi => by have := hdbl (i + 1) (by simp only [List.length_cons] at hi ⊢; omega); simpa using this)
        simp only [List.getElem_cons_zero] at hcp; push_cast at hcp
        refine hcp.trans ?_
        have haq : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha3
        have hyq : 446 * (a : ℚ) - 1 ≤ (y : ℚ) := by
          have h1 : ((446 * a - 1 : ℕ) : ℚ) ≤ (y : ℚ) := by exact_mod_cast hyge
          rw [Nat.cast_sub (by omega)] at h1; push_cast at h1; exact h1
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/- ### 3. Unified `H1Bundle` packing engine (with `excl ∉ P`) -/

private inductive WSlot
  | dead (d : ℕ)
  | live (c : TreeCert)
  deriving Repr

private def validWSlot (excl x : ℕ) : WSlot → Bool
  | .dead d => isBadChild excl x d
  | .live c => validTree excl x c

private def evalWSlot (x : ℕ) : WSlot → ℕ × ℕ
  | .dead _ => (1, 1)
  | .live c => evalTree x c

private lemma evalWSlot_pos_and_ge1 (sl : WSlot) {x : ℕ} (hx : 3 ≤ x) :
    0 < (evalWSlot x sl).2 ∧ (1 : ℚ) ≤ ((evalWSlot x sl).1 : ℚ) / ((evalWSlot x sl).2 : ℚ) := by
  cases sl with
  | dead d => simp [evalWSlot]
  | live c => exact ⟨(evalTree_pos_and_ge c x hx).1, evalTree_ge_one c hx⟩

private def validOptTree (excl x : ℕ) : Option TreeCert → Bool
  | none => excl != 0 && x == excl
  | some c => validTree excl x c

private def evalOptTree (x : ℕ) : Option TreeCert → ℕ × ℕ
  | none => (1, 1)
  | some c => evalTree x c

private lemma evalOptTree_pos_and_ge1 (oc : Option TreeCert) {x : ℕ} (hx : 3 ≤ x) :
    0 < (evalOptTree x oc).2 ∧ (1 : ℚ) ≤ ((evalOptTree x oc).1 : ℚ) / ((evalOptTree x oc).2 : ℚ) := by
  cases oc with
  | none => simp [evalOptTree]
  | some c => exact ⟨(evalTree_pos_and_ge c x hx).1, evalTree_ge_one c hx⟩

private structure H1Bundle where
  w : ℕ
  excl : ℕ
  c19 : TreeCert
  c223 : TreeCert
  c131 : Option TreeCert
  c524 : Option TreeCert
  c79 : TreeCert
  c126 : Option TreeCert
  c203 : TreeCert
  c262 : Option TreeCert
  s2 : WSlot
  s8 : WSlot
  s32 : WSlot
  s128 : WSlot
  s512 : WSlot
  s2048 : WSlot
  deriving Repr

private def mulP (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 * b.1, a.2 * b.2)

private lemma mulP_val (a b : ℕ × ℕ) (ha : 0 < a.2) (hb : 0 < b.2) :
    0 < (mulP a b).2 ∧
    ((mulP a b).1 : ℚ) / ((mulP a b).2 : ℚ) =
      ((a.1 : ℚ) / (a.2 : ℚ)) * ((b.1 : ℚ) / (b.2 : ℚ)) := by
  refine ⟨Nat.mul_pos ha hb, ?_⟩
  simp only [mulP]; push_cast; rw [mul_div_mul_comm]

private def validBundle (b : H1Bundle) : Bool :=
  validTree b.excl 19423 b.c19 &&
  validTree b.excl 1769281 b.c223 &&
  validOptTree b.excl 131071 b.c131 &&
  validOptTree b.excl 524287 b.c524 &&
  validTree b.excl 7933 b.c79 &&
  validOptTree b.excl 126943 b.c126 &&
  validTree b.excl 2031103 b.c203 &&
  validOptTree b.excl 262147 b.c262 &&
  validWSlot b.excl (2 * b.w - 1) b.s2 &&
  validWSlot b.excl (8 * b.w - 1) b.s8 &&
  validWSlot b.excl (32 * b.w - 1) b.s32 &&
  validWSlot b.excl (128 * b.w - 1) b.s128 &&
  validWSlot b.excl (512 * b.w - 1) b.s512 &&
  validWSlot b.excl (2048 * b.w - 1) b.s2048

private def evalBundle (b : H1Bundle) : ℕ × ℕ :=
  let p1 := mulP (evalTree 19423 b.c19) (evalTree 1769281 b.c223)
  let p2 := mulP (8192 * 16382 * 33548288, 8191 * 16381 * 33548286) (evalOptTree 131071 b.c131)
  let p3 := mulP (evalOptTree 524287 b.c524) (3221225472, 3221225468)
  let p4 := mulP (evalTree 7933 b.c79) (evalOptTree 126943 b.c126)
  let p5 := mulP (evalTree 2031103 b.c203) (779943936, 779943932)
  let p6 := mulP (100000029, 100000000) (evalOptTree 262147 b.c262)
  let p7 := (3 * 8192 * 65537, 3 * 8192 * 65537 - 4)
  let pw1 := mulP (evalWSlot (2 * b.w - 1) b.s2) (evalWSlot (8 * b.w - 1) b.s8)
  let pw2 := mulP (evalWSlot (32 * b.w - 1) b.s32) (evalWSlot (128 * b.w - 1) b.s128)
  let pw3 := mulP (evalWSlot (512 * b.w - 1) b.s512) (evalWSlot (2048 * b.w - 1) b.s2048)
  let pw4 := (3 * 4096 * b.w, 3 * 4096 * b.w - 4)
  let base := mulP (mulP (mulP p1 p2) (mulP p3 p4)) (mulP (mulP p5 p6) p7)
  let wtot := mulP (mulP pw1 pw2) (mulP pw3 pw4)
  mulP base wtot

private def bundleBeatsLo (b : H1Bundle) : Bool :=
  let r := evalBundle b
  -- r.1 / r.2 < (4196191 / 4194304) / (1000000003 / 1000000000)
  -- iff r.1 * 4194304 * 1000000003 < r.2 * 4196191 * 1000000000
  Nat.blt (r.1 * 4194304 * 1000000003) (r.2 * 4196191 * 1000000000)

private def checkBundle (b : H1Bundle) : Bool :=
  validBundle b && bundleBeatsLo b

private lemma evalBundle_rat (b : H1Bundle) (hw : 20809 ≤ b.w) :
    0 < (evalBundle b).2 ∧
    ((evalBundle b).1 : ℚ) / ((evalBundle b).2 : ℚ) =
      (((evalTree 19423 b.c19).1 : ℚ) / ((evalTree 19423 b.c19).2 : ℚ)) *
      (((evalTree 1769281 b.c223).1 : ℚ) / ((evalTree 1769281 b.c223).2 : ℚ)) *
      ((8192 / 8191 : ℚ) * (16382 / 16381 : ℚ) * (33548288 / 33548286 : ℚ)) *
      (((evalOptTree 131071 b.c131).1 : ℚ) / ((evalOptTree 131071 b.c131).2 : ℚ)) *
      (((evalOptTree 524287 b.c524).1 : ℚ) / ((evalOptTree 524287 b.c524).2 : ℚ)) *
      (3221225472 / 3221225468 : ℚ) *
      (((evalTree 7933 b.c79).1 : ℚ) / ((evalTree 7933 b.c79).2 : ℚ)) *
      (((evalOptTree 126943 b.c126).1 : ℚ) / ((evalOptTree 126943 b.c126).2 : ℚ)) *
      (((evalTree 2031103 b.c203).1 : ℚ) / ((evalTree 2031103 b.c203).2 : ℚ)) *
      (779943936 / 779943932 : ℚ) *
      (100000029 / 100000000 : ℚ) *
      (((evalOptTree 262147 b.c262).1 : ℚ) / ((evalOptTree 262147 b.c262).2 : ℚ)) *
      ((3 * ((8192 * 65537 : ℕ) : ℚ)) / (3 * ((8192 * 65537 : ℕ) : ℚ) - 4)) *
      (((evalWSlot (2 * b.w - 1) b.s2).1 : ℚ) / ((evalWSlot (2 * b.w - 1) b.s2).2 : ℚ)) *
      (((evalWSlot (8 * b.w - 1) b.s8).1 : ℚ) / ((evalWSlot (8 * b.w - 1) b.s8).2 : ℚ)) *
      (((evalWSlot (32 * b.w - 1) b.s32).1 : ℚ) / ((evalWSlot (32 * b.w - 1) b.s32).2 : ℚ)) *
      (((evalWSlot (128 * b.w - 1) b.s128).1 : ℚ) / ((evalWSlot (128 * b.w - 1) b.s128).2 : ℚ)) *
      (((evalWSlot (512 * b.w - 1) b.s512).1 : ℚ) / ((evalWSlot (512 * b.w - 1) b.s512).2 : ℚ)) *
      (((evalWSlot (2048 * b.w - 1) b.s2048).1 : ℚ) / ((evalWSlot (2048 * b.w - 1) b.s2048).2 : ℚ)) *
      ((3 * ((4096 * b.w : ℕ) : ℚ)) / (3 * ((4096 * b.w : ℕ) : ℚ) - 4)) := by
  have hp19 := (evalTree_pos_and_ge b.c19 19423 (by norm_num)).1
  have hp223 := (evalTree_pos_and_ge b.c223 1769281 (by norm_num)).1
  have hp131 := (evalOptTree_pos_and_ge1 b.c131 (by norm_num : 3 ≤ 131071)).1
  have hp524 := (evalOptTree_pos_and_ge1 b.c524 (by norm_num : 3 ≤ 524287)).1
  have hp79 := (evalTree_pos_and_ge b.c79 7933 (by norm_num)).1
  have hp126 := (evalOptTree_pos_and_ge1 b.c126 (by norm_num : 3 ≤ 126943)).1
  have hp203 := (evalTree_pos_and_ge b.c203 2031103 (by norm_num)).1
  have hp262 := (evalOptTree_pos_and_ge1 b.c262 (by norm_num : 3 ≤ 262147)).1
  have hps2 := (evalWSlot_pos_and_ge1 b.s2 (by omega : 3 ≤ 2 * b.w - 1)).1
  have hps8 := (evalWSlot_pos_and_ge1 b.s8 (by omega : 3 ≤ 8 * b.w - 1)).1
  have hps32 := (evalWSlot_pos_and_ge1 b.s32 (by omega : 3 ≤ 32 * b.w - 1)).1
  have hps128 := (evalWSlot_pos_and_ge1 b.s128 (by omega : 3 ≤ 128 * b.w - 1)).1
  have hps512 := (evalWSlot_pos_and_ge1 b.s512 (by omega : 3 ≤ 512 * b.w - 1)).1
  have hps2048 := (evalWSlot_pos_and_ge1 b.s2048 (by omega : 3 ≤ 2048 * b.w - 1)).1
  have h1 := mulP_val _ _ hp19 hp223
  have h2 := mulP_val (8192 * 16382 * 33548288, 8191 * 16381 * 33548286) _ (by norm_num) hp131
  have h3 := mulP_val _ (3221225472, 3221225468) hp524 (by norm_num)
  have h4 := mulP_val _ _ hp79 hp126
  have h5 := mulP_val _ (779943936, 779943932) hp203 (by norm_num)
  have h6 := mulP_val (100000029, 100000000) _ (by norm_num) hp262
  have h12 := mulP_val _ _ h1.1 h2.1
  have h34 := mulP_val _ _ h3.1 h4.1
  have h1234 := mulP_val _ _ h12.1 h34.1
  have h56 := mulP_val _ _ h5.1 h6.1
  have h567 := mulP_val _ (3 * 8192 * 65537, 3 * 8192 * 65537 - 4) h56.1 (by norm_num)
  have hbase := mulP_val _ _ h1234.1 h567.1
  have hw1 := mulP_val _ _ hps2 hps8
  have hw2 := mulP_val _ _ hps32 hps128
  have hw3 := mulP_val _ _ hps512 hps2048
  have hw12 := mulP_val _ _ hw1.1 hw2.1
  have hw34 := mulP_val _ (3 * 4096 * b.w, 3 * 4096 * b.w - 4) hw3.1 (by omega)
  have hwtot := mulP_val _ _ hw12.1 hw34.1
  have hall := mulP_val _ _ hbase.1 hwtot.1
  refine ⟨by simpa only [evalBundle] using hall.1, ?_⟩
  dsimp only [evalBundle]
  rw [hall.2, hbase.2, hwtot.2, h1234.2, h567.2, h12.2, h34.2, h56.2, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2,
      hw12.2, hw34.2, hw1.2, hw2.2, hw3.2]
  have hc81 : ((8192 * 16382 * 33548288 : ℕ) : ℚ) / ((8191 * 16381 * 33548286 : ℕ) : ℚ) =
      (8192 / 8191 : ℚ) * (16382 / 16381 : ℚ) * (33548288 / 33548286 : ℚ) := by norm_num
  have hc65 : ((3 * 8192 * 65537 : ℕ) : ℚ) / ((3 * 8192 * 65537 - 4 : ℕ) : ℚ) =
      (3 * ((8192 * 65537 : ℕ) : ℚ)) / (3 * ((8192 * 65537 : ℕ) : ℚ) - 4) := by norm_num
  have hcw : ((3 * 4096 * b.w : ℕ) : ℚ) / ((3 * 4096 * b.w - 4 : ℕ) : ℚ) =
      (3 * ((4096 * b.w : ℕ) : ℚ)) / (3 * ((4096 * b.w : ℕ) : ℚ) - 4) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hc81, hc65, hcw]
  push_cast; ring

private lemma bundle_lt_lo (b : H1Bundle) (hw : 20809 ≤ b.w) (hbeat : bundleBeatsLo b = true) :
    ((evalBundle b).1 : ℚ) / ((evalBundle b).2 : ℚ) <
      (4196191 / 4194304 : ℚ) / (1000000003 / 1000000000 : ℚ) := by
  have hpos := (evalBundle_rat b hw).1
  simp only [bundleBeatsLo, Nat.blt_eq] at hbeat
  have hq : ((evalBundle b).1 : ℚ) * 4194304 * 1000000003 < ((evalBundle b).2 : ℚ) * 4196191 * 1000000000 := by
    exact_mod_cast hbeat
  have hd : (0 : ℚ) < ((evalBundle b).2 : ℚ) := by exact_mod_cast hpos
  rw [div_lt_iff₀ hd]
  linarith

private lemma fiber_65537_bound_h1 {P Fz : Finset ℕ} {excl : ℕ}
    (_hexcl : excl ≠ 0 → excl ∉ P)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hFz : ∀ s ∈ Fz, s ∈ P ∧ ordCompl[2] (s + 1) = 65537)
    (cap : ℕ → ℚ) (oc : Option TreeCert)
    (_hval : validOptTree excl 262147 oc = true)
    (hcap4 : ∀ s ∈ Fz, s = 262147 →
      cap s ≤ ((evalOptTree 262147 oc).1 : ℚ) / ((evalOptTree 262147 oc).2 : ℚ))
    (hcap_std : ∀ s ∈ Fz, s ≠ 262147 → cap s = ((s : ℚ) + 1) / ((s : ℚ) - 1))
    (hcap_nn : ∀ s ∈ Fz, 0 ≤ cap s) :
    ∏ s ∈ Fz, cap s ≤
      (((evalOptTree 262147 oc).1 : ℚ) / ((evalOptTree 262147 oc).2 : ℚ)) *
      ((3 * ((8192 * 65537 : ℕ) : ℚ)) / (3 * ((8192 * 65537 : ℕ) : ℚ) - 4)) := by
  classical
  set F4 := Fz.filter (fun s => s = 262147)
  set Ftail := Fz \ F4
  have hsplit : Fz.prod cap = F4.prod cap * Ftail.prod cap := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  have hB4 : F4.prod cap ≤ ((evalOptTree 262147 oc).1 : ℚ) / ((evalOptTree 262147 oc).2 : ℚ) := by
    rcases F4.eq_empty_or_nonempty with hE | ⟨y, hy⟩
    · rw [hE, Finset.prod_empty]; exact (evalOptTree_pos_and_ge1 oc (by norm_num : 3 ≤ 262147)).2
    · have hy4 : y = 262147 := (Finset.mem_filter.mp hy).2
      have hEq : F4 = {262147} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hy4 ▸ hy, fun s hs => (Finset.mem_filter.mp hs).2⟩
      rw [hEq, Finset.prod_singleton]
      exact hcap4 262147 (hy4 ▸ (Finset.mem_filter.mp hy).1) rfl
  have hBtail : Ftail.prod cap ≤ (3 * ((8192 * 65537 : ℕ) : ℚ)) / (3 * ((8192 * 65537 : ℕ) : ℚ) - 4) := by
    have hcongr : Ftail.prod cap = ∏ s ∈ Ftail, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun s hs => ?_)
      have ⟨hsFz, hsN4⟩ := Finset.mem_sdiff.mp hs
      exact hcap_std s hsFz (fun h => hsN4 (Finset.mem_filter.mpr ⟨hsFz, h⟩))
    rw [hcongr]
    refine factor4_fiber_bound (F := Ftail) (z0 := 8192 * 65537) (by norm_num) (fun s hs => ?_)
    have ⟨hsFz, hsN4⟩ := Finset.mem_sdiff.mp hs
    have hne4 : s ≠ 262147 := fun h => hsN4 (Finset.mem_filter.mpr ⟨hsFz, h⟩)
    have ⟨hsP, hoc⟩ := hFz s hsFz
    have hsI := hP_prop s hsP
    have hs_ge22 : 2224 ≤ s := hsI.2.1
    have h2s : 2 ∣ s + 1 := by
      obtain ⟨k, hk⟩ := hsI.1.odd_of_ne_two (by clear hoc; omega)
      exact ⟨k + 1, by clear hoc; omega⟩
    have he1 : 1 ≤ (s + 1).factorization 2 := Nat.prime_two.factorization_pos_of_dvd (by clear hoc; omega) h2s
    have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * 65537 := by
      have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
      rw [hoc] at this; exact this.symm
    obtain ⟨t, ht⟩ := even_exp_of_mod_three hsI.2.2.1 (by norm_num : 65537 % 3 = 2) hpow
    have ht7 : 7 ≤ t := by
      by_contra hlt
      have htlt : t < 7 := lt_of_not_ge hlt
      rcases nat_cases_7 t with rfl | rfl | rfl | rfl | rfl | rfl | ht6
      · omega
      · rw [ht] at hpow; norm_num at hpow; exact hne4 (by omega)
      · rw [ht] at hpow; norm_num at hpow
        exact not_prime_of_isCompWit (m := 1048591) (d := 19) (by decide) (by rw [show 1048591 = s by omega]; exact hsI.1)
      · rw [ht] at hpow; norm_num at hpow
        exact not_prime_of_isCompWit (m := 4194367) (d := 53) (by decide) (by rw [show 4194367 = s by omega]; exact hsI.1)
      · rw [ht] at hpow; norm_num at hpow
        exact not_prime_of_isCompWit (m := 16777471) (d := 3079) (by decide) (by rw [show 16777471 = s by omega]; exact hsI.1)
      · rw [ht] at hpow; norm_num at hpow
        exact not_prime_of_isCompWit (m := 67109887) (d := 13) (by decide) (by rw [show 67109887 = s by omega]; exact hsI.1)
      · have ht6eq : t = 6 := by omega
        subst ht6eq; rw [ht] at hpow; norm_num at hpow
        exact not_prime_of_isCompWit (m := 268439551) (d := 37) (by decide) (by rw [show 268439551 = s by omega]; exact hsI.1)
    refine ⟨t - 7, ?_⟩
    rw [hpow, ht]
    have hexp : t + t = 2 * (t - 7) + 14 := by omega
    rw [hexp, pow_add, pow_mul]; norm_num; ring
  have hnn_tail : (0 : ℚ) ≤ Ftail.prod cap := Finset.prod_nonneg (fun s hs => hcap_nn s (Finset.sdiff_subset hs))
  rw [hsplit]
  exact mul_le_mul hB4 hBtail hnn_tail (le_trans zero_le_one (evalOptTree_pos_and_ge1 oc (by norm_num : 3 ≤ 262147)).2)

private lemma fiber_w_bound_h1 {P Fw : Finset ℕ} {w excl : ℕ}
    (_hexcl : excl ≠ 0 → excl ∉ P)
    (hw_ge : 20809 ≤ w) (hw_m3 : w % 3 = 1)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hFw : ∀ s ∈ Fw, s ∈ P ∧ ordCompl[2] (s + 1) = w)
    (cap : ℕ → ℚ) (s2 s8 s32 s128 s512 s2048 : WSlot)
    (_hv2 : validWSlot excl (2 * w - 1) s2 = true)
    (_hv8 : validWSlot excl (8 * w - 1) s8 = true)
    (_hv32 : validWSlot excl (32 * w - 1) s32 = true)
    (_hv128 : validWSlot excl (128 * w - 1) s128 = true)
    (_hv512 : validWSlot excl (512 * w - 1) s512 = true)
    (_hv2048 : validWSlot excl (2048 * w - 1) s2048 = true)
    (hc2 : 2 * w - 1 ∈ Fw → cap (2 * w - 1) ≤ ((evalWSlot (2 * w - 1) s2).1 : ℚ) / ((evalWSlot (2 * w - 1) s2).2 : ℚ))
    (hc8 : 8 * w - 1 ∈ Fw → cap (8 * w - 1) ≤ ((evalWSlot (8 * w - 1) s8).1 : ℚ) / ((evalWSlot (8 * w - 1) s8).2 : ℚ))
    (hc32 : 32 * w - 1 ∈ Fw → cap (32 * w - 1) ≤ ((evalWSlot (32 * w - 1) s32).1 : ℚ) / ((evalWSlot (32 * w - 1) s32).2 : ℚ))
    (hc128 : 128 * w - 1 ∈ Fw → cap (128 * w - 1) ≤ ((evalWSlot (128 * w - 1) s128).1 : ℚ) / ((evalWSlot (128 * w - 1) s128).2 : ℚ))
    (hc512 : 512 * w - 1 ∈ Fw → cap (512 * w - 1) ≤ ((evalWSlot (512 * w - 1) s512).1 : ℚ) / ((evalWSlot (512 * w - 1) s512).2 : ℚ))
    (hc2048 : 2048 * w - 1 ∈ Fw → cap (2048 * w - 1) ≤ ((evalWSlot (2048 * w - 1) s2048).1 : ℚ) / ((evalWSlot (2048 * w - 1) s2048).2 : ℚ))
    (hcap_std : ∀ s ∈ Fw, s ≠ 2 * w - 1 → s ≠ 8 * w - 1 → s ≠ 32 * w - 1 →
      s ≠ 128 * w - 1 → s ≠ 512 * w - 1 → s ≠ 2048 * w - 1 → cap s = ((s : ℚ) + 1) / ((s : ℚ) - 1))
    (hcap_nn : ∀ s ∈ Fw, 0 ≤ cap s) :
    ∏ s ∈ Fw, cap s ≤
      (((evalWSlot (2 * w - 1) s2).1 : ℚ) / ((evalWSlot (2 * w - 1) s2).2 : ℚ)) *
      (((evalWSlot (8 * w - 1) s8).1 : ℚ) / ((evalWSlot (8 * w - 1) s8).2 : ℚ)) *
      (((evalWSlot (32 * w - 1) s32).1 : ℚ) / ((evalWSlot (32 * w - 1) s32).2 : ℚ)) *
      (((evalWSlot (128 * w - 1) s128).1 : ℚ) / ((evalWSlot (128 * w - 1) s128).2 : ℚ)) *
      (((evalWSlot (512 * w - 1) s512).1 : ℚ) / ((evalWSlot (512 * w - 1) s512).2 : ℚ)) *
      (((evalWSlot (2048 * w - 1) s2048).1 : ℚ) / ((evalWSlot (2048 * w - 1) s2048).2 : ℚ)) *
      ((3 * ((4096 * w : ℕ) : ℚ)) / (3 * ((4096 * w : ℕ) : ℚ) - 4)) := by
  classical
  have hpeel : ∀ (A : Finset ℕ) (x : ℕ) (sl : WSlot), A ⊆ Fw → 3 ≤ x →
      (x ∈ Fw → cap x ≤ ((evalWSlot x sl).1 : ℚ) / ((evalWSlot x sl).2 : ℚ)) →
      A.prod cap ≤ (((evalWSlot x sl).1 : ℚ) / ((evalWSlot x sl).2 : ℚ)) * (A.erase x).prod cap := by
    intro A x sl hAF hx hcx
    by_cases hxA : x ∈ A
    · rw [← Finset.mul_prod_erase A cap hxA]
      exact mul_le_mul_of_nonneg_right (hcx (hAF hxA))
        (Finset.prod_nonneg (fun s hs => hcap_nn s (hAF (Finset.erase_subset _ _ hs))))
    · rw [Finset.erase_eq_of_notMem hxA]
      exact le_mul_of_one_le_left (Finset.prod_nonneg (fun s hs => hcap_nn s (hAF hs)))
        (evalWSlot_pos_and_ge1 sl hx).2
  set A1 := Fw.erase (2 * w - 1)
  set A2 := A1.erase (8 * w - 1)
  set A3 := A2.erase (32 * w - 1)
  set A4 := A3.erase (128 * w - 1)
  set A5 := A4.erase (512 * w - 1)
  set A6 := A5.erase (2048 * w - 1)
  have hA1 : A1 ⊆ Fw := Finset.erase_subset _ _
  have hA2 : A2 ⊆ Fw := (Finset.erase_subset _ _).trans hA1
  have hA3 : A3 ⊆ Fw := (Finset.erase_subset _ _).trans hA2
  have hA4 : A4 ⊆ Fw := (Finset.erase_subset _ _).trans hA3
  have hA5 : A5 ⊆ Fw := (Finset.erase_subset _ _).trans hA4
  have hA6 : A6 ⊆ Fw := (Finset.erase_subset _ _).trans hA5
  have hBtail : A6.prod cap ≤ (3 * ((4096 * w : ℕ) : ℚ)) / (3 * ((4096 * w : ℕ) : ℚ) - 4) := by
    have hcongr : A6.prod cap = ∏ s ∈ A6, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun s hs => ?_)
      have hne2048 : s ≠ 2048 * w - 1 := (Finset.mem_erase.mp hs).1
      have hs5 := (Finset.mem_erase.mp hs).2
      have hne512 : s ≠ 512 * w - 1 := (Finset.mem_erase.mp hs5).1
      have hs4 := (Finset.mem_erase.mp hs5).2
      have hne128 : s ≠ 128 * w - 1 := (Finset.mem_erase.mp hs4).1
      have hs3 := (Finset.mem_erase.mp hs4).2
      have hne32 : s ≠ 32 * w - 1 := (Finset.mem_erase.mp hs3).1
      have hs2 := (Finset.mem_erase.mp hs3).2
      have hne8 : s ≠ 8 * w - 1 := (Finset.mem_erase.mp hs2).1
      have hs1 := (Finset.mem_erase.mp hs2).2
      have hne2 : s ≠ 2 * w - 1 := (Finset.mem_erase.mp hs1).1
      exact hcap_std s (hA6 hs) hne2 hne8 hne32 hne128 hne512 hne2048
    rw [hcongr]
    refine factor4_fiber_bound (F := A6) (z0 := 4096 * w) (by omega) (fun s hs => ?_)
    have hne2048 : s ≠ 2048 * w - 1 := (Finset.mem_erase.mp hs).1
    have hs5 := (Finset.mem_erase.mp hs).2
    have hne512 : s ≠ 512 * w - 1 := (Finset.mem_erase.mp hs5).1
    have hs4 := (Finset.mem_erase.mp hs5).2
    have hne128 : s ≠ 128 * w - 1 := (Finset.mem_erase.mp hs4).1
    have hs3 := (Finset.mem_erase.mp hs4).2
    have hne32 : s ≠ 32 * w - 1 := (Finset.mem_erase.mp hs3).1
    have hs2 := (Finset.mem_erase.mp hs3).2
    have hne8 : s ≠ 8 * w - 1 := (Finset.mem_erase.mp hs2).1
    have hs1 := (Finset.mem_erase.mp hs2).2
    have hne2 : s ≠ 2 * w - 1 := (Finset.mem_erase.mp hs1).1
    have ⟨hsP, hoc⟩ := hFw s (hA6 hs)
    have hsI := hP_prop s hsP
    obtain ⟨t, ht⟩ := odd_pow_mul_ge hsI.2.2.1 hw_m3 hoc
    have ht6 : 6 ≤ t := by
      rcases nat_cases_7 t with rfl | rfl | rfl | rfl | rfl | rfl | ht6
      · norm_num at ht; exact (hne2 (by omega)).elim
      · norm_num at ht; exact (hne8 (by omega)).elim
      · norm_num at ht; exact (hne32 (by omega)).elim
      · norm_num at ht; exact (hne128 (by omega)).elim
      · norm_num at ht; exact (hne512 (by omega)).elim
      · norm_num at ht; exact (hne2048 (by omega)).elim
      · exact ht6
    refine ⟨t - 6, ?_⟩
    rw [ht]
    have hexp : 2 * t + 1 = 2 * (t - 6) + 13 := by omega
    rw [hexp, pow_add, pow_mul]; norm_num; ring
  have g1 := hpeel Fw (2 * w - 1) s2 Subset.rfl (by omega) hc2
  have g2 := hpeel A1 (8 * w - 1) s8 hA1 (by omega) hc8
  have g3 := hpeel A2 (32 * w - 1) s32 hA2 (by omega) hc32
  have g4 := hpeel A3 (128 * w - 1) s128 hA3 (by omega) hc128
  have g5 := hpeel A4 (512 * w - 1) s512 hA4 (by omega) hc512
  have g6 := hpeel A5 (2048 * w - 1) s2048 hA5 (by omega) hc2048
  have hp2 : (0 : ℚ) ≤ ((evalWSlot (2 * w - 1) s2).1 : ℚ) / ((evalWSlot (2 * w - 1) s2).2 : ℚ) :=
    le_trans zero_le_one (evalWSlot_pos_and_ge1 s2 (by omega)).2
  have hp8 : (0 : ℚ) ≤ ((evalWSlot (8 * w - 1) s8).1 : ℚ) / ((evalWSlot (8 * w - 1) s8).2 : ℚ) :=
    le_trans zero_le_one (evalWSlot_pos_and_ge1 s8 (by omega)).2
  have hp32 : (0 : ℚ) ≤ ((evalWSlot (32 * w - 1) s32).1 : ℚ) / ((evalWSlot (32 * w - 1) s32).2 : ℚ) :=
    le_trans zero_le_one (evalWSlot_pos_and_ge1 s32 (by omega)).2
  have hp128 : (0 : ℚ) ≤ ((evalWSlot (128 * w - 1) s128).1 : ℚ) / ((evalWSlot (128 * w - 1) s128).2 : ℚ) :=
    le_trans zero_le_one (evalWSlot_pos_and_ge1 s128 (by omega)).2
  have hp512 : (0 : ℚ) ≤ ((evalWSlot (512 * w - 1) s512).1 : ℚ) / ((evalWSlot (512 * w - 1) s512).2 : ℚ) :=
    le_trans zero_le_one (evalWSlot_pos_and_ge1 s512 (by omega)).2
  have hp2048 : (0 : ℚ) ≤ ((evalWSlot (2048 * w - 1) s2048).1 : ℚ) / ((evalWSlot (2048 * w - 1) s2048).2 : ℚ) :=
    le_trans zero_le_one (evalWSlot_pos_and_ge1 s2048 (by omega)).2
  have hstep6 : A5.prod cap ≤
      (((evalWSlot (2048 * w - 1) s2048).1 : ℚ) / ((evalWSlot (2048 * w - 1) s2048).2 : ℚ)) *
      ((3 * ((4096 * w : ℕ) : ℚ)) / (3 * ((4096 * w : ℕ) : ℚ) - 4)) :=
    g6.trans (mul_le_mul_of_nonneg_left hBtail hp2048)
  have hstep5 := g5.trans (mul_le_mul_of_nonneg_left hstep6 hp512)
  have hstep4 := g4.trans (mul_le_mul_of_nonneg_left hstep5 hp128)
  have hstep3 := g3.trans (mul_le_mul_of_nonneg_left hstep4 hp32)
  have hstep2 := g2.trans (mul_le_mul_of_nonneg_left hstep3 hp8)
  have hstep1 := g1.trans (mul_le_mul_of_nonneg_left hstep2 hp2)
  simpa only [mul_assoc] using hstep1



/- ### 4. Master packing contradiction theorem `packing_contra_h1` -/

private def capH1 (b : H1Bundle) (s : ℕ) : ℚ :=
  if s = 19423 then ((evalTree 19423 b.c19).1 : ℚ) / ((evalTree 19423 b.c19).2 : ℚ)
  else if s = 1769281 then ((evalTree 1769281 b.c223).1 : ℚ) / ((evalTree 1769281 b.c223).2 : ℚ)
  else if s = 8191 then (8192 / 8191 : ℚ) * (16382 / 16381 : ℚ) * (33548288 / 33548286 : ℚ)
  else if s = 131071 then ((evalOptTree 131071 b.c131).1 : ℚ) / ((evalOptTree 131071 b.c131).2 : ℚ)
  else if s = 524287 then ((evalOptTree 524287 b.c524).1 : ℚ) / ((evalOptTree 524287 b.c524).2 : ℚ)
  else if s = 7933 then ((evalTree 7933 b.c79).1 : ℚ) / ((evalTree 7933 b.c79).2 : ℚ)
  else if s = 126943 then ((evalOptTree 126943 b.c126).1 : ℚ) / ((evalOptTree 126943 b.c126).2 : ℚ)
  else if s = 2031103 then ((evalTree 2031103 b.c203).1 : ℚ) / ((evalTree 2031103 b.c203).2 : ℚ)
  else if s = 262147 then ((evalOptTree 262147 b.c262).1 : ℚ) / ((evalOptTree 262147 b.c262).2 : ℚ)
  else if s = 2 * b.w - 1 then ((evalWSlot (2 * b.w - 1) b.s2).1 : ℚ) / ((evalWSlot (2 * b.w - 1) b.s2).2 : ℚ)
  else if s = 8 * b.w - 1 then ((evalWSlot (8 * b.w - 1) b.s8).1 : ℚ) / ((evalWSlot (8 * b.w - 1) b.s8).2 : ℚ)
  else if s = 32 * b.w - 1 then ((evalWSlot (32 * b.w - 1) b.s32).1 : ℚ) / ((evalWSlot (32 * b.w - 1) b.s32).2 : ℚ)
  else if s = 128 * b.w - 1 then ((evalWSlot (128 * b.w - 1) b.s128).1 : ℚ) / ((evalWSlot (128 * b.w - 1) b.s128).2 : ℚ)
  else if s = 512 * b.w - 1 then ((evalWSlot (512 * b.w - 1) b.s512).1 : ℚ) / ((evalWSlot (512 * b.w - 1) b.s512).2 : ℚ)
  else if s = 2048 * b.w - 1 then ((evalWSlot (2048 * b.w - 1) b.s2048).1 : ℚ) / ((evalWSlot (2048 * b.w - 1) b.s2048).2 : ℚ)
  else ((s : ℚ) + 1) / ((s : ℚ) - 1)

private lemma packing_contra_h1 {S P : Finset ℕ} (b : H1Bundle)
    (hSeq : S = {3967, 65537, b.w})
    (hcard3 : S.card = 3)
    (hS_prime : ∀ u ∈ S, u.Prime ∧ 3967 ≤ u)
    (hw_ge : 20809 ≤ b.w) (hw_le : b.w ≤ 24391) (hw_m3 : b.w % 3 = 1)
    (h19P : 19423 ∈ P) (h81P : 8191 ∈ P) (h16P : 16381 ∈ P)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ≠ 3967)
    (hP_no31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r)
    (hP_div : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r ∈ S)
    (hP_uniq : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP_sqf : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1)
    (hlo : (4196191 / 4194304 : ℚ) / (1000000003 / 1000000000 : ℚ) ≤ ∏ p ∈ P, ((p : ℚ) + 1) / p)
    (hexcl : b.excl ≠ 0 → b.excl ∉ P)
    (hchk : checkBundle b = true) : False := by
  classical
  simp only [checkBundle, validBundle, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv19, hv223⟩, hv131⟩, hv524⟩, hv79⟩, hv126⟩, hv203⟩, hv262⟩,
    hvs2⟩, hvs8⟩, hvs32⟩, hvs128⟩, hvs512⟩, hvs2048⟩, hbeat⟩ := hchk
  have h3967S : 3967 ∈ S := by rw [hSeq]; simp
  have h65S : 65537 ∈ S := by rw [hSeq]; simp
  have hwS : b.w ∈ S := by rw [hSeq]; simp
  have hwp : b.w.Prime := (hS_prime b.w hwS).1
  have hwodd : b.w % 2 = 1 := prime_odd_mod2 hwp (by omega)
  have hother20 : ∀ u ∈ S.erase 3967, 20809 ≤ u := by
    intro u hu
    rw [erase_triple_eq hSeq (by decide) (by omega), Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> omega
  -- Custom cap function matching our exact bundle components!
  let cap : ℕ → ℚ := capH1 b
  have hcap_ge1 : ∀ s ∈ P, 1 ≤ cap s := by
    intro s hs
    have hs3 : 3 ≤ s := le_trans (by norm_num) (hP_prop s hs).2.1
    dsimp only [cap, capH1]
    by_cases h1 : s = 19423; · rw [if_pos h1]; exact evalTree_ge_one _ (by norm_num)
    rw [if_neg h1]
    by_cases h2 : s = 1769281; · rw [if_pos h2]; exact evalTree_ge_one _ (by norm_num)
    rw [if_neg h2]
    by_cases h3 : s = 8191; · rw [if_pos h3]; norm_num
    rw [if_neg h3]
    by_cases h4 : s = 131071; · rw [if_pos h4]; exact (evalOptTree_pos_and_ge1 _ (by norm_num)).2
    rw [if_neg h4]
    by_cases h5 : s = 524287; · rw [if_pos h5]; exact (evalOptTree_pos_and_ge1 _ (by norm_num)).2
    rw [if_neg h5]
    by_cases h6 : s = 7933; · rw [if_pos h6]; exact evalTree_ge_one _ (by norm_num)
    rw [if_neg h6]
    by_cases h7 : s = 126943; · rw [if_pos h7]; exact (evalOptTree_pos_and_ge1 _ (by norm_num)).2
    rw [if_neg h7]
    by_cases h8 : s = 2031103; · rw [if_pos h8]; exact evalTree_ge_one _ (by norm_num)
    rw [if_neg h8]
    by_cases h9 : s = 262147; · rw [if_pos h9]; exact (evalOptTree_pos_and_ge1 _ (by norm_num)).2
    rw [if_neg h9]
    by_cases h10 : s = 2 * b.w - 1; · rw [if_pos h10]; exact (evalWSlot_pos_and_ge1 _ (by clear * - hw_ge; omega)).2
    rw [if_neg h10]
    by_cases h11 : s = 8 * b.w - 1; · rw [if_pos h11]; exact (evalWSlot_pos_and_ge1 _ (by clear * - hw_ge; omega)).2
    rw [if_neg h11]
    by_cases h12 : s = 32 * b.w - 1; · rw [if_pos h12]; exact (evalWSlot_pos_and_ge1 _ (by clear * - hw_ge; omega)).2
    rw [if_neg h12]
    by_cases h13 : s = 128 * b.w - 1; · rw [if_pos h13]; exact (evalWSlot_pos_and_ge1 _ (by clear * - hw_ge; omega)).2
    rw [if_neg h13]
    by_cases h14 : s = 512 * b.w - 1; · rw [if_pos h14]; exact (evalWSlot_pos_and_ge1 _ (by clear * - hw_ge; omega)).2
    rw [if_neg h14]
    by_cases h15 : s = 2048 * b.w - 1; · rw [if_pos h15]; exact (evalWSlot_pos_and_ge1 _ (by clear * - hw_ge; omega)).2
    rw [if_neg h15]
    have hsq : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs3
    rw [one_le_div (by linarith)]; linarith
  -- Helper for Option TreeCert chain
  have hopt_chain : ∀ (x : ℕ) (oc : Option TreeCert) (L : List ℕ) (hL : L ≠ []),
      L[0]'(List.length_pos_of_ne_nil hL) = x →
      (∀ u ∈ L, u ∈ P) →
      (∀ i (hi : i + 1 < L.length), L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) →
      validOptTree b.excl x oc = true →
      ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ ((evalOptTree x oc).1 : ℚ) / ((evalOptTree x oc).2 : ℚ) := by
    intro x oc L hL hx hmem hstep hvoc
    cases oc with
    | none =>
      simp only [validOptTree, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hvoc
      have hxP : x ∈ P := hx ▸ hmem _ (List.getElem_mem (List.length_pos_of_ne_nil hL))
      exact (hexcl hvoc.1 (hvoc.2 ▸ hxP)).elim
    | some c =>
      have ht := chain_prod_le_treeCert hexcl hP_prop hP_no31 (fun q hq => hP_sqf q (Or.inl hq))
        c L hL hmem hstep (by rw [hx]; exact hvoc)
      simpa [hx, evalOptTree] using ht
  -- Helper for WSlot chain
  have hwslot_chain : ∀ (x : ℕ) (sl : WSlot) (L : List ℕ) (hL : L ≠ []),
      L[0]'(List.length_pos_of_ne_nil hL) = x →
      (∀ u ∈ L, u ∈ P) →
      (∀ i (hi : i + 1 < L.length), L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) →
      validWSlot b.excl x sl = true →
      ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ ((evalWSlot x sl).1 : ℚ) / ((evalWSlot x sl).2 : ℚ) := by
    intro x sl L hL hx hmem hstep hvsl
    cases sl with
    | dead d =>
      have hxP : x ∈ P := hx ▸ hmem _ (List.getElem_mem (List.length_pos_of_ne_nil hL))
      exact (false_of_isBadChild hexcl hxP (hP_prop x hxP).1 hvsl).elim
    | live c =>
      have ht := chain_prod_le_treeCert hexcl hP_prop hP_no31 (fun q hq => hP_sqf q (Or.inl hq))
        c L hL hmem hstep (by rw [hx]; exact hvsl)
      simpa [hx, evalWSlot] using ht
  -- Prove hcap_chain
  have hcap_chain : ∀ L : List ℕ, (hL : L ≠ []) → (∀ u ∈ L, u ∈ P) →
      (∀ i (hi : i + 1 < L.length), L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) →
      ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ cap (L[0]'(List.length_pos_of_ne_nil hL)) := by
    intro L hL hmem hstep
    set x := L[0]'(List.length_pos_of_ne_nil hL)
    have hx_eq : L[0]'(List.length_pos_of_ne_nil hL) = x := rfl
    dsimp only [cap, capH1]
    by_cases h19 : x = 19423
    · rw [if_pos h19]
      have ht := chain_prod_le_treeCert hexcl hP_prop hP_no31 (fun q hq => hP_sqf q (Or.inl hq))
        b.c19 L hL hmem hstep (by rw [hx_eq, h19]; exact hv19); simpa [hx_eq, h19] using ht
    rw [if_neg h19]
    by_cases h223 : x = 1769281
    · rw [if_pos h223]
      have ht := chain_prod_le_treeCert hexcl hP_prop hP_no31 (fun q hq => hP_sqf q (Or.inl hq))
        b.c223 L hL hmem hstep (by rw [hx_eq, h223]; exact hv223); simpa [hx_eq, h223] using ht
    rw [if_neg h223]
    by_cases h81 : x = 8191
    · rw [if_pos h81]
      -- Special tight 8191 -> 16381 -> >= 33548287 chain!
      cases L with
      | nil => exact (hL rfl).elim
      | cons a rest =>
        have ha81 : a = 8191 := by simpa [x] using h81
        have hge3 : ∀ u ∈ (a :: rest), 3 ≤ u := fun u hu => le_trans (by norm_num) (hP_prop u (hmem u hu)).2.1
        have hdbl : ∀ i (hi : i + 1 < (a :: rest).length), 2 * (a :: rest)[i] ≤ (a :: rest)[i + 1] + 1 :=
          fun i hi => (hstep i hi).2
        cases rest with
        | nil =>
          simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
            Finset.prod_empty, mul_one, ha81]; norm_num
        | cons y rest' =>
          have hyP : y ∈ P := hmem y (by simp)
          have hyI := hP_prop y hyP
          have ha_not_R : a ∉ (y :: rest').toFinset := by
            intro haR
            obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp haR)
            have hj' : j + 1 < (a :: y :: rest').length := by simp only [List.length_cons] at hj ⊢; omega
            have hlt := chain_strictMono hge3 hdbl 0 (j + 1) (by simp) hj' (by omega)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
            exact ne_of_lt hlt hj_eq.symm
          rw [List.toFinset_cons, Finset.prod_insert ha_not_R, ha81]
          -- Since 16381 ∈ P and 8191 ∣ 16381 + 1, by hP_uniq we MUST have y = 16381!
          have hy16 : y = 16381 := hP_uniq 8191 (Or.inl h81P) y hyP 16381 h16P
            (by simpa [ha81] using (hstep 0 (by simp)).1) (by decide)
          have hR_bound : ∏ p ∈ (y :: rest').toFinset, ((p : ℚ) + 1) / p ≤
              (16382 / 16381 : ℚ) * (33548288 / 33548286 : ℚ) := by
            have href := chain_prod_le_refined (L := y :: rest') (List.cons_ne_nil _ _) (c_lb := 33548287) (by norm_num)
              (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
              (fun i hi => by have := hdbl (i + 1) (by simp only [List.length_cons] at hi ⊢; omega); simpa using this)
              (fun hlen => by
                have hlen2 : 2 < (a :: y :: rest').length := by simp only [List.length_cons] at hlen ⊢; omega
                have hzP := hmem _ (List.getElem_mem hlen2)
                have hzI := hP_prop _ hzP
                have hz_ne19 : (a :: y :: rest')[2] ≠ 19423 := by
                  intro heq
                  have hd16 := (hstep 1 hlen2).1
                  rw [heq] at hd16
                  simp only [List.getElem_cons_succ, List.getElem_cons_zero, hy16] at hd16
                  exact absurd hd16 (by clear * -; decide)
                have hno607 : ¬ 607 ∣ (a :: y :: rest')[2] + 1 := fun hd607 =>
                  hz_ne19 (hP_uniq 607 (Or.inr (Or.inr (Or.inr rfl))) _ hzP 19423 h19P hd607 (by clear * -; decide))
                have hdiv2224 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ (a :: y :: rest')[2] + 1 → r = 223 ∨ 2224 ≤ r := by
                  intro r hrp hr2 hrdvd
                  rcases hP_div _ hzP r hrp hr2 hrdvd with hrP | rfl | rfl | rfl | hrS
                  · exact Or.inr (hP_prop r hrP).2.1
                  · have h223 := hP_no31 _ hzP 31 prime_31 (by norm_num) hrdvd; clear * - h223; omega
                  · exact Or.inl rfl
                  · exact (hno607 hrdvd).elim
                  · exact Or.inr (le_trans (by norm_num) (hS_prime r hrS).2)
                exact child_lb_16381_h1 hzI.1 (le_trans (by norm_num) hzI.2.1) hzI.2.2.1
                  (by simpa [hy16] using (hstep 1 hlen2).1) (hP_sqf 16381 (Or.inl h16P) _ hzP)
                  (hP_sqf 223 (Or.inr (Or.inr (Or.inl rfl))) _ hzP)
                  (hP_no31 _ hzP) hdiv2224)
            refine href.trans_eq ?_; simp only [List.getElem_cons_zero, hy16]; norm_num
          have hcast81 : (((8191 : ℕ) : ℚ) + 1) / ((8191 : ℕ) : ℚ) = (8192 / 8191 : ℚ) := by norm_num
          rw [hcast81, mul_assoc]
          exact mul_le_mul_of_nonneg_left hR_bound (by norm_num)
    rw [if_neg h81]
    by_cases h131 : x = 131071; · rw [if_pos h131]; exact hopt_chain 131071 b.c131 L hL h131 hmem hstep hv131
    rw [if_neg h131]
    by_cases h524 : x = 524287; · rw [if_pos h524]; exact hopt_chain 524287 b.c524 L hL h524 hmem hstep hv524
    rw [if_neg h524]
    by_cases h79 : x = 7933
    · rw [if_pos h79]
      have ht := chain_prod_le_treeCert hexcl hP_prop hP_no31 (fun q hq => hP_sqf q (Or.inl hq))
        b.c79 L hL hmem hstep (by rw [hx_eq, h79]; exact hv79); simpa [hx_eq, h79] using ht
    rw [if_neg h79]
    by_cases h126 : x = 126943; · rw [if_pos h126]; exact hopt_chain 126943 b.c126 L hL h126 hmem hstep hv126
    rw [if_neg h126]
    by_cases h203 : x = 2031103
    · rw [if_pos h203]
      have ht := chain_prod_le_treeCert hexcl hP_prop hP_no31 (fun q hq => hP_sqf q (Or.inl hq))
        b.c203 L hL hmem hstep (by rw [hx_eq, h203]; exact hv203); simpa [hx_eq, h203] using ht
    rw [if_neg h203]
    by_cases h262 : x = 262147; · rw [if_pos h262]; exact hopt_chain 262147 b.c262 L hL h262 hmem hstep hv262
    rw [if_neg h262]
    by_cases hs2 : x = 2 * b.w - 1; · rw [if_pos hs2]; exact hwslot_chain (2 * b.w - 1) b.s2 L hL hs2 hmem hstep hvs2
    rw [if_neg hs2]
    by_cases hs8 : x = 8 * b.w - 1; · rw [if_pos hs8]; exact hwslot_chain (8 * b.w - 1) b.s8 L hL hs8 hmem hstep hvs8
    rw [if_neg hs8]
    by_cases hs32 : x = 32 * b.w - 1; · rw [if_pos hs32]; exact hwslot_chain (32 * b.w - 1) b.s32 L hL hs32 hmem hstep hvs32
    rw [if_neg hs32]
    by_cases hs128 : x = 128 * b.w - 1; · rw [if_pos hs128]; exact hwslot_chain (128 * b.w - 1) b.s128 L hL hs128 hmem hstep hvs128
    rw [if_neg hs128]
    by_cases hs512 : x = 512 * b.w - 1; · rw [if_pos hs512]; exact hwslot_chain (512 * b.w - 1) b.s512 L hL hs512 hmem hstep hvs512
    rw [if_neg hs512]
    by_cases hs2048 : x = 2048 * b.w - 1; · rw [if_pos hs2048]; exact hwslot_chain (2048 * b.w - 1) b.s2048 L hL hs2048 hmem hstep hvs2048
    rw [if_neg hs2048]
    have hge3 : ∀ u ∈ L, 3 ≤ u := fun u hu => le_trans (by norm_num) (hP_prop u (hmem u hu)).2.1
    exact chain_prod_le hL hge3 (fun i hi => (hstep i hi).2)
  -- Helper: when none of the 15 special keys match s, cap s = (s+1)/(s-1)
  -- Notice ALL 15 special keys have DISTINCT values because 20809 <= b.w <= 24391!
  have hcap_std_of_ne : ∀ s : ℕ,
      s ≠ 19423 → s ≠ 1769281 → s ≠ 8191 → s ≠ 131071 → s ≠ 524287 →
      s ≠ 7933 → s ≠ 126943 → s ≠ 2031103 → s ≠ 262147 →
      s ≠ 2 * b.w - 1 → s ≠ 8 * b.w - 1 → s ≠ 32 * b.w - 1 →
      s ≠ 128 * b.w - 1 → s ≠ 512 * b.w - 1 → s ≠ 2048 * b.w - 1 →
      cap s = ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
    intro s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    dsimp only [cap, capH1]
    simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  -- Helper: none of {2,8,32,128,512,2048}*b.w - 1 equals any of the 9 fixed keys!
  have hne_w_of_oc : ∀ s : ℕ, ordCompl[2] (s + 1) ≠ b.w →
      s ≠ 2 * b.w - 1 ∧ s ≠ 8 * b.w - 1 ∧ s ≠ 32 * b.w - 1 ∧
      s ≠ 128 * b.w - 1 ∧ s ≠ 512 * b.w - 1 ∧ s ≠ 2048 * b.w - 1 := by
    intro s hoc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact hoc (by rw [h]; exact ordCompl_two_eq (k := 1) hwodd (by omega))
    · intro h; exact hoc (by rw [h]; exact ordCompl_two_eq (k := 3) hwodd (by omega))
    · intro h; exact hoc (by rw [h]; exact ordCompl_two_eq (k := 5) hwodd (by omega))
    · intro h; exact hoc (by rw [h]; exact ordCompl_two_eq (k := 7) hwodd (by omega))
    · intro h; exact hoc (by rw [h]; exact ordCompl_two_eq (k := 9) hwodd (by omega))
    · intro h; exact hoc (by rw [h]; exact ordCompl_two_eq (k := 11) hwodd (by omega))
  -- Apply forest_prod_le_refined!
  set Starts := P.filter (fun s => ∀ r ∈ P, ¬ r ∣ s + 1)
  have hforest : ∏ p ∈ P, ((p : ℚ) + 1) / p ≤ Starts.prod cap :=
    forest_prod_le_refined
      (fun p hp => let h := hP_prop p hp; ⟨h.1, le_trans (by norm_num) h.2.1⟩)
      (fun q hq => hP_uniq q (Or.inl hq)) hcap_ge1 hcap_chain
  -- Partition Starts exactly as in #81044!
  set F607 := Starts.filter (fun s => 607 ∣ s + 1)
  set R1 := Starts \ F607
  set F223 := R1.filter (fun s => 223 ∣ s + 1)
  set R2 := R1 \ F223
  set Fm13 := R2.filter (fun s => s = 8191)
  set R3 := R2 \ Fm13
  set Fm17 := R3.filter (fun s => s = 131071)
  set R4 := R3 \ Fm17
  set Fm19 := R4.filter (fun s => ordCompl[2] (s + 1) = 1)
  set R5 := R4 \ Fm19
  set Fc1 := R5.filter (fun s => s = 7933)
  set R6 := R5 \ Fc1
  set Fc5 := R6.filter (fun s => s = 126943)
  set R7 := R6 \ Fc5
  set Fc9 := R7.filter (fun s => ordCompl[2] (s + 1) = 3967)
  set R8 := R7 \ Fc9
  set Fz := R8.filter (fun s => ordCompl[2] (s + 1) = 65537)
  set R9 := R8 \ Fz
  set Fw := R9.filter (fun s => ordCompl[2] (s + 1) = b.w)
  set Fhigh := R9 \ Fw
  have hStP : Starts ⊆ P := Finset.filter_subset _ _
  have hR1St : R1 ⊆ Starts := Finset.sdiff_subset
  have hR2R1 : R2 ⊆ R1 := Finset.sdiff_subset
  have hR3R2 : R3 ⊆ R2 := Finset.sdiff_subset
  have hR4R3 : R4 ⊆ R3 := Finset.sdiff_subset
  have hR5R4 : R5 ⊆ R4 := Finset.sdiff_subset
  have hR6R5 : R6 ⊆ R5 := Finset.sdiff_subset
  have hR7R6 : R7 ⊆ R6 := Finset.sdiff_subset
  have hR8R7 : R8 ⊆ R7 := Finset.sdiff_subset
  have hR9R8 : R9 ⊆ R8 := Finset.sdiff_subset
  have hsplit_aux : ∀ (A : Finset ℕ) (p : ℕ → Prop) [DecidablePred p],
      A.prod cap = (A.filter p).prod cap * (A \ A.filter p).prod cap := by
    intro A p _
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset p A)]
  have hpart : Starts.prod cap =
      F607.prod cap * F223.prod cap * Fm13.prod cap * Fm17.prod cap * Fm19.prod cap *
      Fc1.prod cap * Fc5.prod cap * Fc9.prod cap * Fhigh.prod cap * Fz.prod cap * Fw.prod cap := by
    have e1 := hsplit_aux Starts (fun s => 607 ∣ s + 1)
    have e2 := hsplit_aux R1 (fun s => 223 ∣ s + 1)
    have e3 := hsplit_aux R2 (fun s => s = 8191)
    have e4 := hsplit_aux R3 (fun s => s = 131071)
    have e5 := hsplit_aux R4 (fun s => ordCompl[2] (s + 1) = 1)
    have e6 := hsplit_aux R5 (fun s => s = 7933)
    have e7 := hsplit_aux R6 (fun s => s = 126943)
    have e8 := hsplit_aux R7 (fun s => ordCompl[2] (s + 1) = 3967)
    have e9 := hsplit_aux R8 (fun s => ordCompl[2] (s + 1) = 65537)
    have e10 := hsplit_aux R9 (fun s => ordCompl[2] (s + 1) = b.w)
    change Starts.prod cap = F607.prod cap * R1.prod cap at e1
    change R1.prod cap = F223.prod cap * R2.prod cap at e2
    change R2.prod cap = Fm13.prod cap * R3.prod cap at e3
    change R3.prod cap = Fm17.prod cap * R4.prod cap at e4
    change R4.prod cap = Fm19.prod cap * R5.prod cap at e5
    change R5.prod cap = Fc1.prod cap * R6.prod cap at e6
    change R6.prod cap = Fc5.prod cap * R7.prod cap at e7
    change R7.prod cap = Fc9.prod cap * R8.prod cap at e8
    change R8.prod cap = Fz.prod cap * R9.prod cap at e9
    change R9.prod cap = Fw.prod cap * Fhigh.prod cap at e10
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]; ring
  have hcap_nn : ∀ T : Finset ℕ, T ⊆ P → (0 : ℚ) ≤ T.prod cap :=
    fun T hTP => Finset.prod_nonneg (fun s hs => le_trans zero_le_one (hcap_ge1 s (hTP hs)))
  have hR2_oddS : ∀ s ∈ R2, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r ∈ S := by
    intro s hs r hrp hr2 hrdvd
    have hsR1 := hR2R1 hs
    have hsN223 : s ∉ F223 := (Finset.mem_sdiff.mp hs).2
    have hsN607 : s ∉ F607 := (Finset.mem_sdiff.mp hsR1).2
    have hsSt := hR1St hsR1
    have ⟨hsP, hsNoP⟩ := Finset.mem_filter.mp hsSt
    rcases hP_div s hsP r hrp hr2 hrdvd with hrP | rfl | rfl | rfl | hrS
    · exact (hsNoP r hrP hrdvd).elim
    · have := hP_no31 s hsP 31 prime_31 (by norm_num) hrdvd; omega
    · exact (hsN223 (Finset.mem_filter.mpr ⟨hsR1, hrdvd⟩)).elim
    · exact (hsN607 (Finset.mem_filter.mpr ⟨hsSt, hrdvd⟩)).elim
    · exact hrS
  -- 1. F607 (since 19423 ∈ P and 607 ∣ 19423+1, any s ∈ F607 MUST equal 19423!)
  have hB_607 : F607.prod cap ≤ ((evalTree 19423 b.c19).1 : ℚ) / ((evalTree 19423 b.c19).2 : ℚ) := by
    rcases F607.eq_empty_or_nonempty with hE | ⟨s0, hs0⟩
    · rw [hE, Finset.prod_empty]; exact evalTree_ge_one _ (by norm_num)
    · have hs0eq : s0 = 19423 := hP_uniq 607 (Or.inr (Or.inr (Or.inr rfl))) s0
        (hStP (Finset.mem_filter.mp hs0).1) 19423 h19P (Finset.mem_filter.mp hs0).2 (by decide)
      have hEq : F607 = {19423} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hs0eq ▸ hs0, fun y hy =>
        hP_uniq 607 (Or.inr (Or.inr (Or.inr rfl))) y (hStP (Finset.mem_filter.mp hy).1)
          19423 h19P (Finset.mem_filter.mp hy).2 (by decide)⟩
      rw [hEq, Finset.prod_singleton]; dsimp only [cap, capH1]; simp
  -- 2. F223 (either empty, or singleton s0 with s0 = 1769281 or 7077127 ≤ s0!)
  have hB_223 : F223.prod cap ≤ ((evalTree 1769281 b.c223).1 : ℚ) / ((evalTree 1769281 b.c223).2 : ℚ) := by
    rcases F223.eq_empty_or_nonempty with hE | ⟨s0, hs0⟩
    · rw [hE, Finset.prod_empty]; exact evalTree_ge_one _ (by norm_num)
    · have hEq : F223 = {s0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hs0, fun y hy =>
        hP_uniq 223 (Or.inr (Or.inr (Or.inl rfl))) y (hStP (hR1St (Finset.mem_filter.mp hy).1))
          s0 (hStP (hR1St (Finset.mem_filter.mp hs0).1)) (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hs0).2⟩
      rw [hEq, Finset.prod_singleton]
      have hs0R1 := (Finset.mem_filter.mp hs0).1
      have hs0P := hStP (hR1St hs0R1)
      have hs0I := hP_prop s0 hs0P
      have hd223 := (Finset.mem_filter.mp hs0).2
      have hdiv223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s0 + 1 → r = 223 ∨ r = 3967 ∨ 20809 ≤ r := by
        intro r hrp hr2 hrdvd
        rcases hP_div s0 hs0P r hrp hr2 hrdvd with hrP | rfl | rfl | rfl | hrS
        · exact ((Finset.mem_filter.mp (hR1St hs0R1)).2 r hrP hrdvd).elim
        · have := hP_no31 s0 hs0P 31 prime_31 (by norm_num) hrdvd; omega
        · exact Or.inl rfl
        · exact ((Finset.mem_sdiff.mp hs0R1).2 (Finset.mem_filter.mpr ⟨hR1St hs0R1, hrdvd⟩)).elim
        · by_cases h39 : r = 3967
          · exact Or.inr (Or.inl h39)
          · exact Or.inr (Or.inr (hother20 r (Finset.mem_erase.mpr ⟨h39, hrS⟩)))
      rcases start_223_cases_h1 hs0I.1 hs0I.2.1 hs0I.2.2.1 hd223
          (hP_sqf 223 (Or.inr (Or.inr (Or.inl rfl))) s0 hs0P) hdiv223 with rfl | hge7M
      · dsimp only [cap, capH1]; simp
      · have hne_w : ordCompl[2] (s0 + 1) ≠ b.w := by
          intro hoc
          have h223d := odd_dvd_ordCompl (by decide : 223 % 2 = 1) hd223
          rw [hoc] at h223d
          have := (Nat.prime_dvd_prime_iff_eq prime_223 hwp).mp h223d; omega
        have ⟨hw2, hw8, hw32, hw128, hw512, hw2048⟩ := hne_w_of_oc s0 hne_w
        have hcaps0 := hcap_std_of_ne s0 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) hw2 hw8 hw32 hw128 hw512 hw2048
        change cap s0 ≤ _
        rw [hcaps0]
        have hs0q : (7077127 : ℚ) ≤ (s0 : ℚ) := by exact_mod_cast hge7M
        have h1 : ((s0 : ℚ) + 1) / ((s0 : ℚ) - 1) ≤ (((1769281 : ℕ) : ℚ) + 1) / ((1769281 : ℕ) : ℚ) := by
          push_cast; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        exact h1.trans (evalTree_pos_and_ge b.c223 1769281 (by norm_num)).2
  -- 3. Fm13 (8191)
  have hB_m13 : Fm13.prod cap ≤ (8192 / 8191 : ℚ) * (16382 / 16381 : ℚ) * (33548288 / 33548286 : ℚ) := by
    rcases Fm13.eq_empty_or_nonempty with hE | ⟨y, hy⟩
    · rw [hE, Finset.prod_empty]; norm_num
    · have hy81 : y = 8191 := (Finset.mem_filter.mp hy).2
      have hEq : Fm13 = {8191} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hy81 ▸ hy, fun s hs => (Finset.mem_filter.mp hs).2⟩
      rw [hEq, Finset.prod_singleton]; dsimp only [cap, capH1]; simp
  -- 4. Fm17 (131071)
  have hB_m17 : Fm17.prod cap ≤ ((evalOptTree 131071 b.c131).1 : ℚ) / ((evalOptTree 131071 b.c131).2 : ℚ) := by
    rcases Fm17.eq_empty_or_nonempty with hE | ⟨y, hy⟩
    · rw [hE, Finset.prod_empty]; exact (evalOptTree_pos_and_ge1 _ (by norm_num)).2
    · have hy131 : y = 131071 := (Finset.mem_filter.mp hy).2
      have hEq : Fm17 = {131071} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hy131 ▸ hy, fun s hs => (Finset.mem_filter.mp hs).2⟩
      rw [hEq, Finset.prod_singleton]; dsimp only [cap, capH1]; simp
  -- 5. Fm19 (524287 and Mersenne >= 2^31 - 1)
  have hB_m19 : Fm19.prod cap ≤
      (((evalOptTree 524287 b.c524).1 : ℚ) / ((evalOptTree 524287 b.c524).2 : ℚ)) *
      (3221225472 / 3221225468 : ℚ) := by
    set Fm19a := Fm19.filter (fun s => s = 524287)
    set Fm31 := Fm19 \ Fm19a
    have hsplit := hsplit_aux Fm19 (fun s => s = 524287)
    change Fm19.prod cap = Fm19a.prod cap * Fm31.prod cap at hsplit
    rw [hsplit]
    have hA : Fm19a.prod cap ≤ ((evalOptTree 524287 b.c524).1 : ℚ) / ((evalOptTree 524287 b.c524).2 : ℚ) := by
      rcases Fm19a.eq_empty_or_nonempty with hE | ⟨y, hy⟩
      · rw [hE, Finset.prod_empty]; exact (evalOptTree_pos_and_ge1 _ (by norm_num)).2
      · have hy524 : y = 524287 := (Finset.mem_filter.mp hy).2
        have hEq : Fm19a = {524287} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hy524 ▸ hy, fun s hs => (Finset.mem_filter.mp hs).2⟩
        rw [hEq, Finset.prod_singleton]; dsimp only [cap, capH1]; simp
    have hB : Fm31.prod cap ≤ (3221225472 / 3221225468 : ℚ) := by
      have hcongr : Fm31.prod cap = ∏ s ∈ Fm31, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
        refine Finset.prod_congr rfl (fun s hs => ?_)
        have ⟨hsFm19, hsN524⟩ := Finset.mem_sdiff.mp hs
        have ⟨hsR4, hoc1⟩ := Finset.mem_filter.mp hsFm19
        have hsR3 := hR4R3 hsR4
        have hsR2 := hR3R2 hsR3
        have hne81 : s ≠ 8191 := fun h => (Finset.mem_sdiff.mp hsR3).2 (Finset.mem_filter.mpr ⟨hsR2, h⟩)
        have hne131 : s ≠ 131071 := fun h => (Finset.mem_sdiff.mp hsR4).2 (Finset.mem_filter.mpr ⟨hsR3, h⟩)
        have hne524 : s ≠ 524287 := fun h => hsN524 (Finset.mem_filter.mpr ⟨hsFm19, h⟩)
        have ⟨hw2, hw8, hw32, hw128, hw512, hw2048⟩ := hne_w_of_oc s (by omega)
        refine hcap_std_of_ne s ?_ ?_ hne81 hne131 hne524 ?_ ?_ ?_ ?_ hw2 hw8 hw32 hw128 hw512 hw2048
        · intro h; rw [h, ordCompl_two_eq (m := 19423 + 1) (k := 5) (r := 607) (by decide) (by norm_num)] at hoc1; omega
        · intro h; rw [h, ordCompl_two_eq (m := 1769281 + 1) (k := 1) (r := 884641) (by decide) (by norm_num)] at hoc1; omega
        · intro h; rw [h, ordCompl_two_eq (m := 7933 + 1) (k := 1) (r := 3967) (by decide) (by norm_num)] at hoc1; omega
        · intro h; rw [h, ordCompl_two_eq (m := 126943 + 1) (k := 5) (r := 3967) (by decide) (by norm_num)] at hoc1; omega
        · intro h; rw [h, ordCompl_two_eq (m := 2031103 + 1) (k := 9) (r := 3967) (by decide) (by norm_num)] at hoc1; omega
        · intro h; rw [h, ordCompl_two_eq (m := 262147 + 1) (k := 2) (r := 65537) (by decide) (by norm_num)] at hoc1; omega
      rw [hcongr]
      have hfac := factor4_fiber_bound (F := Fm31) (z0 := 2 ^ 30) (by norm_num) (fun s hs => by
        have ⟨hsFm19, hsN524⟩ := Finset.mem_sdiff.mp hs
        have ⟨hsR4, hoc1⟩ := Finset.mem_filter.mp hsFm19
        have hsR3 := hR4R3 hsR4
        have hsR2 := hR3R2 hsR3
        have hsI := hP_prop s (hStP (hR1St (hR2R1 hsR2)))
        have hne81 : s ≠ 8191 := fun h => (Finset.mem_sdiff.mp hsR3).2 (Finset.mem_filter.mpr ⟨hsR2, h⟩)
        have hne131 : s ≠ 131071 := fun h => (Finset.mem_sdiff.mp hsR4).2 (Finset.mem_filter.mpr ⟨hsR3, h⟩)
        have hne524 : s ≠ 524287 := fun h => hsN524 (Finset.mem_filter.mpr ⟨hsFm19, h⟩)
        rcases mersenne_cases hsI.1 hsI.2.1 hsI.2.2.1 hne81 hoc1 with h131 | h524 | hex
        · exact (hne131 h131).elim
        · exact (hne524 h524).elim
        · exact hex)
      exact hfac.trans (by norm_num)
    exact mul_le_mul hA hB
      (hcap_nn Fm31 (Finset.sdiff_subset.trans (((Finset.filter_subset _ _).trans hR4R3).trans hR3R2 |>.trans hR2R1 |>.trans hR1St |>.trans hStP)))
      (le_trans zero_le_one (evalOptTree_pos_and_ge1 _ (by norm_num)).2)
  -- 6. Fc1 (7933)
  have hB_c1 : Fc1.prod cap ≤ ((evalTree 7933 b.c79).1 : ℚ) / ((evalTree 7933 b.c79).2 : ℚ) := by
    rcases Fc1.eq_empty_or_nonempty with hE | ⟨y, hy⟩
    · rw [hE, Finset.prod_empty]; exact evalTree_ge_one _ (by norm_num)
    · have hy79 : y = 7933 := (Finset.mem_filter.mp hy).2
      have hEq : Fc1 = {7933} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hy79 ▸ hy, fun s hs => (Finset.mem_filter.mp hs).2⟩
      rw [hEq, Finset.prod_singleton]; dsimp only [cap, capH1]; simp
  -- 7. Fc5 (126943)
  have hB_c5 : Fc5.prod cap ≤ ((evalOptTree 126943 b.c126).1 : ℚ) / ((evalOptTree 126943 b.c126).2 : ℚ) := by
    rcases Fc5.eq_empty_or_nonempty with hE | ⟨y, hy⟩
    · rw [hE, Finset.prod_empty]; exact (evalOptTree_pos_and_ge1 _ (by norm_num)).2
    · have hy126 : y = 126943 := (Finset.mem_filter.mp hy).2
      have hEq : Fc5 = {126943} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hy126 ▸ hy, fun s hs => (Finset.mem_filter.mp hs).2⟩
      rw [hEq, Finset.prod_singleton]; dsimp only [cap, capH1]; simp
  -- 8. Fc9 (2031103 and higher 2^k * 3967 - 1)
  have hB_c9 : Fc9.prod cap ≤
      (((evalTree 2031103 b.c203).1 : ℚ) / ((evalTree 2031103 b.c203).2 : ℚ)) *
      (779943936 / 779943932 : ℚ) := by
    set Fc9a := Fc9.filter (fun s => s = 2031103)
    set Fc17 := Fc9 \ Fc9a
    have hsplit := hsplit_aux Fc9 (fun s => s = 2031103)
    change Fc9.prod cap = Fc9a.prod cap * Fc17.prod cap at hsplit
    rw [hsplit]
    have hA : Fc9a.prod cap ≤ ((evalTree 2031103 b.c203).1 : ℚ) / ((evalTree 2031103 b.c203).2 : ℚ) := by
      rcases Fc9a.eq_empty_or_nonempty with hE | ⟨y, hy⟩
      · rw [hE, Finset.prod_empty]; exact evalTree_ge_one _ (by norm_num)
      · have hy203 : y = 2031103 := (Finset.mem_filter.mp hy).2
        have hEq : Fc9a = {2031103} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hy203 ▸ hy, fun s hs => (Finset.mem_filter.mp hs).2⟩
        rw [hEq, Finset.prod_singleton]; dsimp only [cap, capH1]; simp
    have hB : Fc17.prod cap ≤ (779943936 / 779943932 : ℚ) := by
      have hcongr : Fc17.prod cap = ∏ s ∈ Fc17, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
        refine Finset.prod_congr rfl (fun s hs => ?_)
        have ⟨hsFc9, hsN203⟩ := Finset.mem_sdiff.mp hs
        have ⟨hsR7, hoc39⟩ := Finset.mem_filter.mp hsFc9
        have hsR6 := hR7R6 hsR7
        have hsR5 := hR6R5 hsR6
        have hne79 : s ≠ 7933 := fun h => (Finset.mem_sdiff.mp hsR6).2 (Finset.mem_filter.mpr ⟨hsR5, h⟩)
        have hne126 : s ≠ 126943 := fun h => (Finset.mem_sdiff.mp hsR7).2 (Finset.mem_filter.mpr ⟨hsR6, h⟩)
        have hne203 : s ≠ 2031103 := fun h => hsN203 (Finset.mem_filter.mpr ⟨hsFc9, h⟩)
        have ⟨hw2, hw8, hw32, hw128, hw512, hw2048⟩ := hne_w_of_oc s (by omega)
        refine hcap_std_of_ne s ?_ ?_ ?_ ?_ ?_ hne79 hne126 hne203 ?_ hw2 hw8 hw32 hw128 hw512 hw2048
        · intro h; rw [h, ordCompl_two_eq (m := 19423 + 1) (k := 5) (r := 607) (by decide) (by norm_num)] at hoc39; omega
        · intro h; rw [h, ordCompl_two_eq (m := 1769281 + 1) (k := 1) (r := 884641) (by decide) (by norm_num)] at hoc39; omega
        · intro h; rw [h, ordCompl_two_eq (m := 8191 + 1) (k := 13) (r := 1) (by decide) (by norm_num)] at hoc39; omega
        · intro h; rw [h, ordCompl_two_eq (m := 131071 + 1) (k := 17) (r := 1) (by decide) (by norm_num)] at hoc39; omega
        · intro h; rw [h, ordCompl_two_eq (m := 524287 + 1) (k := 19) (r := 1) (by decide) (by norm_num)] at hoc39; omega
        · intro h; rw [h, ordCompl_two_eq (m := 262147 + 1) (k := 2) (r := 65537) (by decide) (by norm_num)] at hoc39; omega
      rw [hcongr]
      have hfac := factor4_fiber_bound (F := Fc17) (z0 := 65536 * 3967) (by norm_num) (fun s hs => by
        have ⟨hsFc9, hsN203⟩ := Finset.mem_sdiff.mp hs
        have ⟨hsR7, hoc39⟩ := Finset.mem_filter.mp hsFc9
        have hsR6 := hR7R6 hsR7
        have hsR5 := hR6R5 hsR6
        have hsI := hP_prop s (hStP (hR1St (hR2R1 (hR3R2 (hR4R3 (hR5R4 hsR5))))))
        have hne79 : s ≠ 7933 := fun h => (Finset.mem_sdiff.mp hsR6).2 (Finset.mem_filter.mpr ⟨hsR5, h⟩)
        have hne126 : s ≠ 126943 := fun h => (Finset.mem_sdiff.mp hsR7).2 (Finset.mem_filter.mpr ⟨hsR6, h⟩)
        have hne203 : s ≠ 2031103 := fun h => hsN203 (Finset.mem_filter.mpr ⟨hsFc9, h⟩)
        rcases pure_3967_cases hsI.1 hsI.2.1 hsI.2.2.1 hne79 hoc39 with h126 | h203 | hex
        · exact (hne126 h126).elim
        · exact (hne203 h203).elim
        · exact hex)
      exact hfac.trans (by norm_num)
    exact mul_le_mul hA hB
      (hcap_nn Fc17 (Finset.sdiff_subset.trans (((Finset.filter_subset _ _).trans hR7R6).trans hR6R5 |>.trans hR5R4 |>.trans hR4R3 |>.trans hR3R2 |>.trans hR2R1 |>.trans hR1St |>.trans hStP)))
      (le_trans zero_le_one (evalTree_ge_one _ (by norm_num)))
  -- 9. Fhigh (<= 100000029 / 10^8 via higher_S_bound_card3_20809!)
  have hB_high : Fhigh.prod cap ≤ (100000029 / 100000000 : ℚ) := by
    have hcongr : Fhigh.prod cap = ∏ s ∈ Fhigh, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun s hs => ?_)
      have ⟨hsR9, hsNw⟩ := Finset.mem_sdiff.mp hs
      have ⟨hsR8, hsNz⟩ := Finset.mem_sdiff.mp hsR9
      have hsR7 := hR8R7 hsR8
      have hsR6 := hR7R6 hsR7
      have hsR5 := hR6R5 hsR6
      have hsR4 := hR5R4 hsR5
      have hsR3 := hR4R3 hsR4
      have hsR2 := hR3R2 hsR3
      have hoc_ne1 : ordCompl[2] (s + 1) ≠ 1 := fun h => (Finset.mem_sdiff.mp hsR5).2 (Finset.mem_filter.mpr ⟨hsR4, h⟩)
      have hoc_ne39 : ordCompl[2] (s + 1) ≠ 3967 := fun h => (Finset.mem_sdiff.mp hsR8).2 (Finset.mem_filter.mpr ⟨hsR7, h⟩)
      have hoc_ne65 : ordCompl[2] (s + 1) ≠ 65537 := fun h => hsNz (Finset.mem_filter.mpr ⟨hsR8, h⟩)
      have hoc_new : ordCompl[2] (s + 1) ≠ b.w := fun h => hsNw (Finset.mem_filter.mpr ⟨hsR9, h⟩)
      have ⟨hw2, hw8, hw32, hw128, hw512, hw2048⟩ := hne_w_of_oc s hoc_new
      have hoddS := hR2_oddS s hsR2
      refine hcap_std_of_ne s ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw2 hw8 hw32 hw128 hw512 hw2048
      · intro h; subst h; have := hoddS 607 prime_607 (by norm_num) (by decide); have := hS_prime 607 this; omega
      · intro h; subst h; have := hoddS 223 prime_223 (by norm_num) (by decide); have := hS_prime 223 this; omega
      · intro h; subst h; exact hoc_ne1 (ordCompl_two_eq (k := 13) (by decide) (by norm_num))
      · intro h; subst h; exact hoc_ne1 (ordCompl_two_eq (k := 17) (by decide) (by norm_num))
      · intro h; subst h; exact hoc_ne1 (ordCompl_two_eq (k := 19) (by decide) (by norm_num))
      · intro h; subst h; exact hoc_ne39 (ordCompl_two_eq (k := 1) (by decide) (by norm_num))
      · intro h; subst h; exact hoc_ne39 (ordCompl_two_eq (k := 5) (by decide) (by norm_num))
      · intro h; subst h; exact hoc_ne39 (ordCompl_two_eq (k := 9) (by decide) (by norm_num))
      · intro h; subst h; exact hoc_ne65 (ordCompl_two_eq (k := 2) (by decide) (by norm_num))
    rw [hcongr]
    refine higher_S_bound_card3_20809 h3967S hcard3 hS_prime hother20 (fun s hs => ?_)
    have ⟨hsR9, hsNw⟩ := Finset.mem_sdiff.mp hs
    have ⟨hsR8, hsNz⟩ := Finset.mem_sdiff.mp hsR9
    have hsR7 := hR8R7 hsR8
    have hsR5 := hR6R5 (hR7R6 hsR7)
    have hsR4 := hR5R4 hsR5
    have hsR2 := hR3R2 (hR4R3 hsR4)
    have hsI := hP_prop s (hStP (hR1St (hR2R1 hsR2)))
    refine ⟨hsI.1, le_trans (by norm_num) hsI.2.1, hR2_oddS s hsR2,
      fun h => (Finset.mem_sdiff.mp hsR5).2 (Finset.mem_filter.mpr ⟨hsR4, h⟩), fun u hu heq => ?_⟩
    rw [hSeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact (Finset.mem_sdiff.mp hsR8).2 (Finset.mem_filter.mpr ⟨hsR7, heq⟩)
    · exact hsNz (Finset.mem_filter.mpr ⟨hsR8, heq⟩)
    · exact hsNw (Finset.mem_filter.mpr ⟨hsR9, heq⟩)
  -- 10. Fz (65537)
  have hFz_sub : Fz ⊆ P := (((Finset.filter_subset _ _).trans hR8R7).trans hR7R6 |>.trans hR6R5 |>.trans hR5R4 |>.trans hR4R3 |>.trans hR3R2 |>.trans hR2R1 |>.trans hR1St |>.trans hStP)
  have hB_z : Fz.prod cap ≤
      (((evalOptTree 262147 b.c262).1 : ℚ) / ((evalOptTree 262147 b.c262).2 : ℚ)) *
      ((3 * ((8192 * 65537 : ℕ) : ℚ)) / (3 * ((8192 * 65537 : ℕ) : ℚ) - 4)) := by
    refine fiber_65537_bound_h1 hexcl hP_prop (fun s hs => ⟨hFz_sub hs, (Finset.mem_filter.mp hs).2⟩)
      cap b.c262 hv262
      (fun s _ hs262 => by rw [hs262]; dsimp only [cap, capH1]; simp)
      (fun s hs hne262 => by
        have hoc := (Finset.mem_filter.mp hs).2
        have ⟨hw2, hw8, hw32, hw128, hw512, hw2048⟩ := hne_w_of_oc s (by omega)
        refine hcap_std_of_ne s ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hne262 hw2 hw8 hw32 hw128 hw512 hw2048
        · intro h; rw [h, ordCompl_two_eq (m := 19423 + 1) (k := 5) (r := 607) (by decide) (by norm_num)] at hoc; omega
        · intro h; rw [h, ordCompl_two_eq (m := 1769281 + 1) (k := 1) (r := 884641) (by decide) (by norm_num)] at hoc; omega
        · intro h; rw [h, ordCompl_two_eq (m := 8191 + 1) (k := 13) (r := 1) (by decide) (by norm_num)] at hoc; omega
        · intro h; rw [h, ordCompl_two_eq (m := 131071 + 1) (k := 17) (r := 1) (by decide) (by norm_num)] at hoc; omega
        · intro h; rw [h, ordCompl_two_eq (m := 524287 + 1) (k := 19) (r := 1) (by decide) (by norm_num)] at hoc; omega
        · intro h; rw [h, ordCompl_two_eq (m := 7933 + 1) (k := 1) (r := 3967) (by decide) (by norm_num)] at hoc; omega
        · intro h; rw [h, ordCompl_two_eq (m := 126943 + 1) (k := 5) (r := 3967) (by decide) (by norm_num)] at hoc; omega
        · intro h; rw [h, ordCompl_two_eq (m := 2031103 + 1) (k := 9) (r := 3967) (by decide) (by norm_num)] at hoc; omega)
      (fun s hs => le_trans zero_le_one (hcap_ge1 s (hFz_sub hs)))
  -- 11. Fw (b.w)
  have hFw_sub : Fw ⊆ P := ((((Finset.filter_subset _ _).trans hR9R8).trans hR8R7).trans hR7R6 |>.trans hR6R5 |>.trans hR5R4 |>.trans hR4R3 |>.trans hR3R2 |>.trans hR2R1 |>.trans hR1St |>.trans hStP)
  have hB_w : Fw.prod cap ≤
      (((evalWSlot (2 * b.w - 1) b.s2).1 : ℚ) / ((evalWSlot (2 * b.w - 1) b.s2).2 : ℚ)) *
      (((evalWSlot (8 * b.w - 1) b.s8).1 : ℚ) / ((evalWSlot (8 * b.w - 1) b.s8).2 : ℚ)) *
      (((evalWSlot (32 * b.w - 1) b.s32).1 : ℚ) / ((evalWSlot (32 * b.w - 1) b.s32).2 : ℚ)) *
      (((evalWSlot (128 * b.w - 1) b.s128).1 : ℚ) / ((evalWSlot (128 * b.w - 1) b.s128).2 : ℚ)) *
      (((evalWSlot (512 * b.w - 1) b.s512).1 : ℚ) / ((evalWSlot (512 * b.w - 1) b.s512).2 : ℚ)) *
      (((evalWSlot (2048 * b.w - 1) b.s2048).1 : ℚ) / ((evalWSlot (2048 * b.w - 1) b.s2048).2 : ℚ)) *
      ((3 * ((4096 * b.w : ℕ) : ℚ)) / (3 * ((4096 * b.w : ℕ) : ℚ) - 4)) := by
    refine fiber_w_bound_h1 hexcl hw_ge hw_m3 hP_prop (fun s hs => ⟨hFw_sub hs, (Finset.mem_filter.mp hs).2⟩)
      cap b.s2 b.s8 b.s32 b.s128 b.s512 b.s2048 hvs2 hvs8 hvs32 hvs128 hvs512 hvs2048
      (fun _ => by
        dsimp only [cap, capH1]
        rw [if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_pos rfl])
      (fun _ => by
        dsimp only [cap, capH1]
        rw [if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_pos rfl])
      (fun _ => by
        dsimp only [cap, capH1]
        rw [if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_pos rfl])
      (fun _ => by
        dsimp only [cap, capH1]
        rw [if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_pos rfl])
      (fun _ => by
        dsimp only [cap, capH1]
        rw [if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_pos rfl])
      (fun _ => by
        dsimp only [cap, capH1]
        rw [if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_neg (by clear * - hw_ge hw_le; omega), if_neg (by clear * - hw_ge hw_le; omega),
            if_pos rfl])
      (fun s hs hne2 hne8 hne32 hne128 hne512 hne2048 => by
        have hoc := (Finset.mem_filter.mp hs).2
        refine hcap_std_of_ne s ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hne2 hne8 hne32 hne128 hne512 hne2048
        · intro h; rw [h, ordCompl_two_eq (m := 19423 + 1) (k := 5) (r := 607) (by decide) (by norm_num)] at hoc; omega
        · intro h; rw [h, ordCompl_two_eq (m := 1769281 + 1) (k := 1) (r := 884641) (by decide) (by norm_num)] at hoc; omega
        · intro h; rw [h, ordCompl_two_eq (m := 8191 + 1) (k := 13) (r := 1) (by decide) (by norm_num)] at hoc; omega
        · intro h; rw [h, ordCompl_two_eq (m := 131071 + 1) (k := 17) (r := 1) (by decide) (by norm_num)] at hoc; omega
        · intro h; rw [h, ordCompl_two_eq (m := 524287 + 1) (k := 19) (r := 1) (by decide) (by norm_num)] at hoc; omega
        · intro h; rw [h, ordCompl_two_eq (m := 7933 + 1) (k := 1) (r := 3967) (by decide) (by norm_num)] at hoc; omega
        · intro h; rw [h, ordCompl_two_eq (m := 126943 + 1) (k := 5) (r := 3967) (by decide) (by norm_num)] at hoc; omega
        · intro h; rw [h, ordCompl_two_eq (m := 2031103 + 1) (k := 9) (r := 3967) (by decide) (by norm_num)] at hoc; omega
        · intro h; rw [h, ordCompl_two_eq (m := 262147 + 1) (k := 2) (r := 65537) (by decide) (by norm_num)] at hoc; omega)
      (fun s hs => le_trans zero_le_one (hcap_ge1 s (hFw_sub hs)))
  -- Multiply all 11 bounds together and compare with evalBundle b < lo!
  have hnn607 := hcap_nn F607 ((Finset.filter_subset _ _).trans hStP)
  have hnn223 := hcap_nn F223 (((Finset.filter_subset _ _).trans hR1St).trans hStP)
  have hnnm13 := hcap_nn Fm13 ((((Finset.filter_subset _ _).trans hR2R1).trans hR1St).trans hStP)
  have hnnm17 := hcap_nn Fm17 (((((Finset.filter_subset _ _).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnnm19 := hcap_nn Fm19 ((((((Finset.filter_subset _ _).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnnc1  := hcap_nn Fc1 (((((((Finset.filter_subset _ _).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnnc5  := hcap_nn Fc5 ((((((((Finset.filter_subset _ _).trans hR6R5).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnnc9  := hcap_nn Fc9 (((((((((Finset.filter_subset _ _).trans hR7R6).trans hR6R5).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnnhi  := hcap_nn Fhigh (((((((((Finset.sdiff_subset.trans hR9R8).trans hR8R7).trans hR7R6).trans hR6R5).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St |>.trans hStP)
  have hnnz   := hcap_nn Fz hFz_sub
  have hnnw   := hcap_nn Fw hFw_sub
  have g_607 : (0 : ℚ) ≤ ((evalTree 19423 b.c19).1 : ℚ) / ((evalTree 19423 b.c19).2 : ℚ) :=
    le_trans zero_le_one (evalTree_ge_one _ (by norm_num))
  have g_223 : (0 : ℚ) ≤ ((evalTree 1769281 b.c223).1 : ℚ) / ((evalTree 1769281 b.c223).2 : ℚ) :=
    le_trans zero_le_one (evalTree_ge_one _ (by norm_num))
  have g_m13 : (0 : ℚ) ≤ (8192 / 8191 : ℚ) * (16382 / 16381 : ℚ) * (33548288 / 33548286 : ℚ) := by norm_num
  have g_m17 : (0 : ℚ) ≤ ((evalOptTree 131071 b.c131).1 : ℚ) / ((evalOptTree 131071 b.c131).2 : ℚ) :=
    le_trans zero_le_one (evalOptTree_pos_and_ge1 _ (by norm_num)).2
  have g_m19 : (0 : ℚ) ≤ (((evalOptTree 524287 b.c524).1 : ℚ) / ((evalOptTree 524287 b.c524).2 : ℚ)) *
      (3221225472 / 3221225468 : ℚ) :=
    mul_nonneg (le_trans zero_le_one (evalOptTree_pos_and_ge1 _ (by norm_num)).2) (by norm_num)
  have g_c1 : (0 : ℚ) ≤ ((evalTree 7933 b.c79).1 : ℚ) / ((evalTree 7933 b.c79).2 : ℚ) :=
    le_trans zero_le_one (evalTree_ge_one _ (by norm_num))
  have g_c5 : (0 : ℚ) ≤ ((evalOptTree 126943 b.c126).1 : ℚ) / ((evalOptTree 126943 b.c126).2 : ℚ) :=
    le_trans zero_le_one (evalOptTree_pos_and_ge1 _ (by norm_num)).2
  have g_c9 : (0 : ℚ) ≤ (((evalTree 2031103 b.c203).1 : ℚ) / ((evalTree 2031103 b.c203).2 : ℚ)) *
      (779943936 / 779943932 : ℚ) :=
    mul_nonneg (le_trans zero_le_one (evalTree_ge_one _ (by norm_num))) (by norm_num)
  have g_hi : (0 : ℚ) ≤ (100000029 / 100000000 : ℚ) := by norm_num
  have g_z : (0 : ℚ) ≤ (((evalOptTree 262147 b.c262).1 : ℚ) / ((evalOptTree 262147 b.c262).2 : ℚ)) *
      ((3 * ((8192 * 65537 : ℕ) : ℚ)) / (3 * ((8192 * 65537 : ℕ) : ℚ) - 4)) :=
    mul_nonneg (le_trans zero_le_one (evalOptTree_pos_and_ge1 _ (by norm_num)).2) (by norm_num)
  have m1 := mul_le_mul hB_607 hB_223 hnn223 g_607
  have gn1 := mul_nonneg g_607 g_223
  have m2 := mul_le_mul m1 hB_m13 hnnm13 gn1
  have gn2 := mul_nonneg gn1 g_m13
  have m3 := mul_le_mul m2 hB_m17 hnnm17 gn2
  have gn3 := mul_nonneg gn2 g_m17
  have m4 := mul_le_mul m3 hB_m19 hnnm19 gn3
  have gn4 := mul_nonneg gn3 g_m19
  have m5 := mul_le_mul m4 hB_c1 hnnc1 gn4
  have gn5 := mul_nonneg gn4 g_c1
  have m6 := mul_le_mul m5 hB_c5 hnnc5 gn5
  have gn6 := mul_nonneg gn5 g_c5
  have m7 := mul_le_mul m6 hB_c9 hnnc9 gn6
  have gn7 := mul_nonneg gn6 g_c9
  have m8 := mul_le_mul m7 hB_high hnnhi gn7
  have gn8 := mul_nonneg gn7 g_hi
  have m9 := mul_le_mul m8 hB_z hnnz gn8
  have gn9 := mul_nonneg gn8 g_z
  have m10 := mul_le_mul m9 hB_w hnnw gn9
  have htot : ∏ p ∈ P, ((p : ℚ) + 1) / p ≤ ((evalBundle b).1 : ℚ) / ((evalBundle b).2 : ℚ) := by
    refine hforest.trans ?_
    rw [hpart, (evalBundle_rat b hw_ge).2]
    simpa only [mul_assoc] using m10
  exact not_lt_of_ge (hlo.trans htot) (bundle_lt_lo b hw_ge hbeat)



/- ### 5. Certified `H1Bundle` instances (2 kills + 25 forced primes, verified by `decide`) -/

private def bun_kill_20809 : H1Bundle :=
  { w := 20809, excl := 0
    c19 := (TreeCert.peel8 5 (TreeCert.peel446 5 89 5 7))
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := (some (TreeCert.peel32sub 11 13 (TreeCert.peel8 7 (TreeCert.peel32sub 17 5 TreeCert.std))))
    c524 := (some (TreeCert.peel2 (TreeCert.peel446 5 7 5 13)))
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := (some (TreeCert.peel128sub 5 211 5 (TreeCert.peel128sub 5 2239 5 (TreeCert.peel446 5 11 5 13))))
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := (some (TreeCert.peel446 7 5 2017 5))
    s2 := WSlot.live (TreeCert.peel2 (TreeCert.peel446 5 11 5 271))
    s8 := WSlot.live (TreeCert.peel446 7 19 31 7)
    s32 := WSlot.dead 257
    s128 := WSlot.dead 11
    s512 := WSlot.dead 313
    s2048 := WSlot.dead 149 }

private lemma chk_bun_kill_20809 : checkBundle bun_kill_20809 = true := by decide +kernel

private def bun_kill_24391 : H1Bundle :=
  { w := 24391, excl := 0
    c19 := (TreeCert.peel8 5 (TreeCert.peel446 5 89 5 7))
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := (some (TreeCert.peel32sub 11 13 (TreeCert.peel8 7 (TreeCert.peel32sub 17 5 TreeCert.std))))
    c524 := (some (TreeCert.peel2 (TreeCert.peel446 5 7 5 13)))
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := (some (TreeCert.peel128sub 5 211 5 (TreeCert.peel128sub 5 2239 5 (TreeCert.peel446 5 11 5 13))))
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := (some (TreeCert.peel446 7 5 2017 5))
    s2 := WSlot.live (TreeCert.peel2 (TreeCert.peel2 (TreeCert.peel8 19 (TreeCert.peel2 TreeCert.std))))
    s8 := WSlot.live (TreeCert.peel446 29 5 7 5)
    s32 := WSlot.dead 59
    s128 := WSlot.dead 673
    s512 := WSlot.live (TreeCert.peel8 269 (TreeCert.peel32sub 13 5 (TreeCert.peel8 5 (TreeCert.peel446 5 97 5 659))))
    s2048 := WSlot.dead 19 }

private lemma chk_bun_kill_24391 : checkBundle bun_kill_24391 = true := by decide +kernel

private def bun_21031_155383 : H1Bundle :=
  { w := 21031, excl := 155383
    c19 := (TreeCert.peel446 5 0 5 11)
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := (some (TreeCert.peel32sub 11 13 (TreeCert.peel8 7 (TreeCert.peel32sub 17 5 TreeCert.std))))
    c524 := (some (TreeCert.peel2 (TreeCert.peel446 5 7 5 13)))
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := (some (TreeCert.peel128sub 5 211 5 (TreeCert.peel128sub 5 2239 5 (TreeCert.peel446 5 11 5 13))))
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := (some (TreeCert.peel446 7 5 2017 5))
    s2 := WSlot.live (TreeCert.peel2 (TreeCert.peel8 83 (TreeCert.peel2 (TreeCert.peel446 5 7 5 2069))))
    s8 := WSlot.live (TreeCert.peel446 97 5 7 5)
    s32 := WSlot.dead 11
    s128 := WSlot.dead 17
    s512 := WSlot.dead 41
    s2048 := WSlot.dead 367 }

private lemma chk_bun_21031_155383 : checkBundle bun_21031_155383 = true := by decide +kernel

private def bun_21031_131071 : H1Bundle :=
  { w := 21031, excl := 131071
    c19 := (TreeCert.peel8 5 (TreeCert.peel446 5 89 5 7))
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := none
    c524 := (some (TreeCert.peel2 (TreeCert.peel446 5 7 5 13)))
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := (some (TreeCert.peel128sub 5 211 5 (TreeCert.peel128sub 5 2239 5 (TreeCert.peel446 5 11 5 13))))
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := (some (TreeCert.peel446 7 5 2017 5))
    s2 := WSlot.live (TreeCert.peel2 (TreeCert.peel8 83 (TreeCert.peel2 (TreeCert.peel446 5 7 5 2069))))
    s8 := WSlot.live (TreeCert.peel446 97 5 7 5)
    s32 := WSlot.dead 11
    s128 := WSlot.dead 17
    s512 := WSlot.dead 41
    s2048 := WSlot.dead 367 }

private lemma chk_bun_21031_131071 : checkBundle bun_21031_131071 = true := by decide +kernel

private def bun_21031_126943 : H1Bundle :=
  { w := 21031, excl := 126943
    c19 := (TreeCert.peel8 5 (TreeCert.peel446 5 89 5 7))
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := (some (TreeCert.peel32sub 11 13 (TreeCert.peel8 7 (TreeCert.peel32sub 17 5 TreeCert.std))))
    c524 := (some (TreeCert.peel2 (TreeCert.peel446 5 7 5 13)))
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := none
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := (some (TreeCert.peel446 7 5 2017 5))
    s2 := WSlot.live (TreeCert.peel2 (TreeCert.peel8 83 (TreeCert.peel2 (TreeCert.peel446 5 7 5 2069))))
    s8 := WSlot.live (TreeCert.peel446 97 5 7 5)
    s32 := WSlot.dead 11
    s128 := WSlot.dead 17
    s512 := WSlot.dead 41
    s2048 := WSlot.dead 367 }

private lemma chk_bun_21031_126943 : checkBundle bun_21031_126943 = true := by decide +kernel

private def bun_21031_262147 : H1Bundle :=
  { w := 21031, excl := 262147
    c19 := (TreeCert.peel8 5 (TreeCert.peel446 5 89 5 7))
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := (some (TreeCert.peel32sub 11 13 (TreeCert.peel8 7 (TreeCert.peel32sub 17 5 TreeCert.std))))
    c524 := (some (TreeCert.peel2 (TreeCert.peel446 5 7 5 13)))
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := (some (TreeCert.peel128sub 5 211 5 (TreeCert.peel128sub 5 2239 5 (TreeCert.peel446 5 11 5 13))))
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := none
    s2 := WSlot.live (TreeCert.peel2 (TreeCert.peel8 83 (TreeCert.peel2 (TreeCert.peel446 5 7 5 2069))))
    s8 := WSlot.live (TreeCert.peel446 97 5 7 5)
    s32 := WSlot.dead 11
    s128 := WSlot.dead 17
    s512 := WSlot.dead 41
    s2048 := WSlot.dead 367 }

private lemma chk_bun_21031_262147 : checkBundle bun_21031_262147 = true := by decide +kernel

private def bun_21031_524287 : H1Bundle :=
  { w := 21031, excl := 524287
    c19 := (TreeCert.peel8 5 (TreeCert.peel446 5 89 5 7))
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := (some (TreeCert.peel32sub 11 13 (TreeCert.peel8 7 (TreeCert.peel32sub 17 5 TreeCert.std))))
    c524 := none
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := (some (TreeCert.peel128sub 5 211 5 (TreeCert.peel128sub 5 2239 5 (TreeCert.peel446 5 11 5 13))))
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := (some (TreeCert.peel446 7 5 2017 5))
    s2 := WSlot.live (TreeCert.peel2 (TreeCert.peel8 83 (TreeCert.peel2 (TreeCert.peel446 5 7 5 2069))))
    s8 := WSlot.live (TreeCert.peel446 97 5 7 5)
    s32 := WSlot.dead 11
    s128 := WSlot.dead 17
    s512 := WSlot.dead 41
    s2048 := WSlot.dead 367 }

private lemma chk_bun_21031_524287 : checkBundle bun_21031_524287 = true := by decide +kernel

private def bun_21031_42061 : H1Bundle :=
  { w := 21031, excl := 42061
    c19 := (TreeCert.peel8 5 (TreeCert.peel446 5 89 5 7))
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := (some (TreeCert.peel32sub 11 13 (TreeCert.peel8 7 (TreeCert.peel32sub 17 5 TreeCert.std))))
    c524 := (some (TreeCert.peel2 (TreeCert.peel446 5 7 5 13)))
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := (some (TreeCert.peel128sub 5 211 5 (TreeCert.peel128sub 5 2239 5 (TreeCert.peel446 5 11 5 13))))
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := (some (TreeCert.peel446 7 5 2017 5))
    s2 := WSlot.dead 0
    s8 := WSlot.live (TreeCert.peel446 97 5 7 5)
    s32 := WSlot.dead 11
    s128 := WSlot.dead 17
    s512 := WSlot.dead 41
    s2048 := WSlot.dead 367 }

private lemma chk_bun_21031_42061 : checkBundle bun_21031_42061 = true := by decide +kernel

private def bun_21031_84121 : H1Bundle :=
  { w := 21031, excl := 84121
    c19 := (TreeCert.peel8 5 (TreeCert.peel446 5 89 5 7))
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := (some (TreeCert.peel32sub 11 13 (TreeCert.peel8 7 (TreeCert.peel32sub 17 5 TreeCert.std))))
    c524 := (some (TreeCert.peel2 (TreeCert.peel446 5 7 5 13)))
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := (some (TreeCert.peel128sub 5 211 5 (TreeCert.peel128sub 5 2239 5 (TreeCert.peel446 5 11 5 13))))
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := (some (TreeCert.peel446 7 5 2017 5))
    s2 := WSlot.live (TreeCert.peel32sub 0 29 (TreeCert.peel8 19 (TreeCert.peel446 7 5 19 5)))
    s8 := WSlot.live (TreeCert.peel446 97 5 7 5)
    s32 := WSlot.dead 11
    s128 := WSlot.dead 17
    s512 := WSlot.dead 41
    s2048 := WSlot.dead 367 }

private lemma chk_bun_21031_84121 : checkBundle bun_21031_84121 = true := by decide +kernel

private def bun_21031_168247 : H1Bundle :=
  { w := 21031, excl := 168247
    c19 := (TreeCert.peel8 5 (TreeCert.peel446 5 89 5 7))
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := (some (TreeCert.peel32sub 11 13 (TreeCert.peel8 7 (TreeCert.peel32sub 17 5 TreeCert.std))))
    c524 := (some (TreeCert.peel2 (TreeCert.peel446 5 7 5 13)))
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := (some (TreeCert.peel128sub 5 211 5 (TreeCert.peel128sub 5 2239 5 (TreeCert.peel446 5 11 5 13))))
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := (some (TreeCert.peel446 7 5 2017 5))
    s2 := WSlot.live (TreeCert.peel2 (TreeCert.peel8 83 (TreeCert.peel2 (TreeCert.peel446 5 7 5 2069))))
    s8 := WSlot.dead 0
    s32 := WSlot.dead 11
    s128 := WSlot.dead 17
    s512 := WSlot.dead 41
    s2048 := WSlot.dead 367 }

private lemma chk_bun_21031_168247 : checkBundle bun_21031_168247 = true := by decide +kernel

private def bun_21031_672967 : H1Bundle :=
  { w := 21031, excl := 672967
    c19 := (TreeCert.peel8 5 (TreeCert.peel446 5 89 5 7))
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := (some (TreeCert.peel32sub 11 13 (TreeCert.peel8 7 (TreeCert.peel32sub 17 5 TreeCert.std))))
    c524 := (some (TreeCert.peel2 (TreeCert.peel446 5 7 5 13)))
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := (some (TreeCert.peel128sub 5 211 5 (TreeCert.peel128sub 5 2239 5 (TreeCert.peel446 5 11 5 13))))
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := (some (TreeCert.peel446 7 5 2017 5))
    s2 := WSlot.live (TreeCert.peel2 (TreeCert.peel446 83 0 7 89))
    s8 := WSlot.live (TreeCert.peel446 97 5 7 5)
    s32 := WSlot.dead 11
    s128 := WSlot.dead 17
    s512 := WSlot.dead 41
    s2048 := WSlot.dead 367 }

private lemma chk_bun_21031_672967 : checkBundle bun_21031_672967 = true := by decide +kernel

private def bun_22531_155383 : H1Bundle :=
  { w := 22531, excl := 155383
    c19 := (TreeCert.peel446 5 0 5 11)
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := (some (TreeCert.peel32sub 11 13 (TreeCert.peel8 7 (TreeCert.peel32sub 17 5 TreeCert.std))))
    c524 := (some (TreeCert.peel2 (TreeCert.peel446 5 7 5 13)))
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := (some (TreeCert.peel128sub 5 211 5 (TreeCert.peel128sub 5 2239 5 (TreeCert.peel446 5 11 5 13))))
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := (some (TreeCert.peel446 7 5 2017 5))
    s2 := WSlot.live (TreeCert.peel2 (TreeCert.peel2 (TreeCert.peel446 11 37 79 53)))
    s8 := WSlot.live (TreeCert.peel32sub 7 5 (TreeCert.peel446 5 7 5 71))
    s32 := WSlot.live (TreeCert.peel2 (TreeCert.peel446 31 337 7 317))
    s128 := WSlot.dead 43
    s512 := WSlot.dead 821
    s2048 := WSlot.dead 13 }

private lemma chk_bun_22531_155383 : checkBundle bun_22531_155383 = true := by decide +kernel

private def bun_22531_131071 : H1Bundle :=
  { w := 22531, excl := 131071
    c19 := (TreeCert.peel8 5 (TreeCert.peel446 5 89 5 7))
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := none
    c524 := (some (TreeCert.peel2 (TreeCert.peel446 5 7 5 13)))
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := (some (TreeCert.peel128sub 5 211 5 (TreeCert.peel128sub 5 2239 5 (TreeCert.peel446 5 11 5 13))))
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := (some (TreeCert.peel446 7 5 2017 5))
    s2 := WSlot.live (TreeCert.peel2 (TreeCert.peel2 (TreeCert.peel446 11 37 79 53)))
    s8 := WSlot.live (TreeCert.peel32sub 7 5 (TreeCert.peel446 5 7 5 71))
    s32 := WSlot.live (TreeCert.peel2 (TreeCert.peel446 31 337 7 317))
    s128 := WSlot.dead 43
    s512 := WSlot.dead 821
    s2048 := WSlot.dead 13 }

private lemma chk_bun_22531_131071 : checkBundle bun_22531_131071 = true := by decide +kernel

private def bun_22531_126943 : H1Bundle :=
  { w := 22531, excl := 126943
    c19 := (TreeCert.peel8 5 (TreeCert.peel446 5 89 5 7))
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := (some (TreeCert.peel32sub 11 13 (TreeCert.peel8 7 (TreeCert.peel32sub 17 5 TreeCert.std))))
    c524 := (some (TreeCert.peel2 (TreeCert.peel446 5 7 5 13)))
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := none
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := (some (TreeCert.peel446 7 5 2017 5))
    s2 := WSlot.live (TreeCert.peel2 (TreeCert.peel2 (TreeCert.peel446 11 37 79 53)))
    s8 := WSlot.live (TreeCert.peel32sub 7 5 (TreeCert.peel446 5 7 5 71))
    s32 := WSlot.live (TreeCert.peel2 (TreeCert.peel446 31 337 7 317))
    s128 := WSlot.dead 43
    s512 := WSlot.dead 821
    s2048 := WSlot.dead 13 }

private lemma chk_bun_22531_126943 : checkBundle bun_22531_126943 = true := by decide +kernel

private def bun_22531_45061 : H1Bundle :=
  { w := 22531, excl := 45061
    c19 := (TreeCert.peel8 5 (TreeCert.peel446 5 89 5 7))
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := (some (TreeCert.peel32sub 11 13 (TreeCert.peel8 7 (TreeCert.peel32sub 17 5 TreeCert.std))))
    c524 := (some (TreeCert.peel2 (TreeCert.peel446 5 7 5 13)))
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := (some (TreeCert.peel128sub 5 211 5 (TreeCert.peel128sub 5 2239 5 (TreeCert.peel446 5 11 5 13))))
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := (some (TreeCert.peel446 7 5 2017 5))
    s2 := WSlot.dead 0
    s8 := WSlot.live (TreeCert.peel32sub 7 5 (TreeCert.peel446 5 7 5 71))
    s32 := WSlot.live (TreeCert.peel2 (TreeCert.peel446 31 337 7 317))
    s128 := WSlot.dead 43
    s512 := WSlot.dead 821
    s2048 := WSlot.dead 13 }

private lemma chk_bun_22531_45061 : checkBundle bun_22531_45061 = true := by decide +kernel

private def bun_22531_90121 : H1Bundle :=
  { w := 22531, excl := 90121
    c19 := (TreeCert.peel8 5 (TreeCert.peel446 5 89 5 7))
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := (some (TreeCert.peel32sub 11 13 (TreeCert.peel8 7 (TreeCert.peel32sub 17 5 TreeCert.std))))
    c524 := (some (TreeCert.peel2 (TreeCert.peel446 5 7 5 13)))
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := (some (TreeCert.peel128sub 5 211 5 (TreeCert.peel128sub 5 2239 5 (TreeCert.peel446 5 11 5 13))))
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := (some (TreeCert.peel446 7 5 2017 5))
    s2 := WSlot.live (TreeCert.peel446 0 19 7 101)
    s8 := WSlot.live (TreeCert.peel32sub 7 5 (TreeCert.peel446 5 7 5 71))
    s32 := WSlot.live (TreeCert.peel2 (TreeCert.peel446 31 337 7 317))
    s128 := WSlot.dead 43
    s512 := WSlot.dead 821
    s2048 := WSlot.dead 13 }

private lemma chk_bun_22531_90121 : checkBundle bun_22531_90121 = true := by decide +kernel

private def bun_22531_180241 : H1Bundle :=
  { w := 22531, excl := 180241
    c19 := (TreeCert.peel8 5 (TreeCert.peel446 5 89 5 7))
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := (some (TreeCert.peel32sub 11 13 (TreeCert.peel8 7 (TreeCert.peel32sub 17 5 TreeCert.std))))
    c524 := (some (TreeCert.peel2 (TreeCert.peel446 5 7 5 13)))
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := (some (TreeCert.peel128sub 5 211 5 (TreeCert.peel128sub 5 2239 5 (TreeCert.peel446 5 11 5 13))))
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := (some (TreeCert.peel446 7 5 2017 5))
    s2 := WSlot.live (TreeCert.peel2 (TreeCert.peel128sub 0 13 1447 (TreeCert.peel2 (TreeCert.peel446 5 53 5 79))))
    s8 := WSlot.live (TreeCert.peel32sub 7 5 (TreeCert.peel446 5 7 5 71))
    s32 := WSlot.live (TreeCert.peel2 (TreeCert.peel446 31 337 7 317))
    s128 := WSlot.dead 43
    s512 := WSlot.dead 821
    s2048 := WSlot.dead 13 }

private lemma chk_bun_22531_180241 : checkBundle bun_22531_180241 = true := by decide +kernel

private def bun_22531_180247 : H1Bundle :=
  { w := 22531, excl := 180247
    c19 := (TreeCert.peel8 5 (TreeCert.peel446 5 89 5 7))
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := (some (TreeCert.peel32sub 11 13 (TreeCert.peel8 7 (TreeCert.peel32sub 17 5 TreeCert.std))))
    c524 := (some (TreeCert.peel2 (TreeCert.peel446 5 7 5 13)))
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := (some (TreeCert.peel128sub 5 211 5 (TreeCert.peel128sub 5 2239 5 (TreeCert.peel446 5 11 5 13))))
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := (some (TreeCert.peel446 7 5 2017 5))
    s2 := WSlot.live (TreeCert.peel2 (TreeCert.peel2 (TreeCert.peel446 11 37 79 53)))
    s8 := WSlot.dead 0
    s32 := WSlot.live (TreeCert.peel2 (TreeCert.peel446 31 337 7 317))
    s128 := WSlot.dead 43
    s512 := WSlot.dead 821
    s2048 := WSlot.dead 13 }

private lemma chk_bun_22531_180247 : checkBundle bun_22531_180247 = true := by decide +kernel

private def bun_23011_155383 : H1Bundle :=
  { w := 23011, excl := 155383
    c19 := (TreeCert.peel446 5 0 5 11)
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := (some (TreeCert.peel32sub 11 13 (TreeCert.peel8 7 (TreeCert.peel32sub 17 5 TreeCert.std))))
    c524 := (some (TreeCert.peel2 (TreeCert.peel446 5 7 5 13)))
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := (some (TreeCert.peel128sub 5 211 5 (TreeCert.peel128sub 5 2239 5 (TreeCert.peel446 5 11 5 13))))
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := (some (TreeCert.peel446 7 5 2017 5))
    s2 := WSlot.live (TreeCert.peel2 (TreeCert.peel2 (TreeCert.peel446 23 11 7 97)))
    s8 := WSlot.live (TreeCert.peel446 13 5 23 5)
    s32 := WSlot.dead 7
    s128 := WSlot.live (TreeCert.peel2 (TreeCert.peel446 5 487 5 13))
    s512 := WSlot.dead 47
    s2048 := WSlot.dead 7 }

private lemma chk_bun_23011_155383 : checkBundle bun_23011_155383 = true := by decide +kernel

private def bun_23011_131071 : H1Bundle :=
  { w := 23011, excl := 131071
    c19 := (TreeCert.peel8 5 (TreeCert.peel446 5 89 5 7))
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := none
    c524 := (some (TreeCert.peel2 (TreeCert.peel446 5 7 5 13)))
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := (some (TreeCert.peel128sub 5 211 5 (TreeCert.peel128sub 5 2239 5 (TreeCert.peel446 5 11 5 13))))
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := (some (TreeCert.peel446 7 5 2017 5))
    s2 := WSlot.live (TreeCert.peel2 (TreeCert.peel2 (TreeCert.peel446 23 11 7 97)))
    s8 := WSlot.live (TreeCert.peel446 13 5 23 5)
    s32 := WSlot.dead 7
    s128 := WSlot.live (TreeCert.peel2 (TreeCert.peel446 5 487 5 13))
    s512 := WSlot.dead 47
    s2048 := WSlot.dead 7 }

private lemma chk_bun_23011_131071 : checkBundle bun_23011_131071 = true := by decide +kernel

private def bun_23011_126943 : H1Bundle :=
  { w := 23011, excl := 126943
    c19 := (TreeCert.peel8 5 (TreeCert.peel446 5 89 5 7))
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := (some (TreeCert.peel32sub 11 13 (TreeCert.peel8 7 (TreeCert.peel32sub 17 5 TreeCert.std))))
    c524 := (some (TreeCert.peel2 (TreeCert.peel446 5 7 5 13)))
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := none
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := (some (TreeCert.peel446 7 5 2017 5))
    s2 := WSlot.live (TreeCert.peel2 (TreeCert.peel2 (TreeCert.peel446 23 11 7 97)))
    s8 := WSlot.live (TreeCert.peel446 13 5 23 5)
    s32 := WSlot.dead 7
    s128 := WSlot.live (TreeCert.peel2 (TreeCert.peel446 5 487 5 13))
    s512 := WSlot.dead 47
    s2048 := WSlot.dead 7 }

private lemma chk_bun_23011_126943 : checkBundle bun_23011_126943 = true := by decide +kernel

private def bun_23011_262147 : H1Bundle :=
  { w := 23011, excl := 262147
    c19 := (TreeCert.peel8 5 (TreeCert.peel446 5 89 5 7))
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := (some (TreeCert.peel32sub 11 13 (TreeCert.peel8 7 (TreeCert.peel32sub 17 5 TreeCert.std))))
    c524 := (some (TreeCert.peel2 (TreeCert.peel446 5 7 5 13)))
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := (some (TreeCert.peel128sub 5 211 5 (TreeCert.peel128sub 5 2239 5 (TreeCert.peel446 5 11 5 13))))
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := none
    s2 := WSlot.live (TreeCert.peel2 (TreeCert.peel2 (TreeCert.peel446 23 11 7 97)))
    s8 := WSlot.live (TreeCert.peel446 13 5 23 5)
    s32 := WSlot.dead 7
    s128 := WSlot.live (TreeCert.peel2 (TreeCert.peel446 5 487 5 13))
    s512 := WSlot.dead 47
    s2048 := WSlot.dead 7 }

private lemma chk_bun_23011_262147 : checkBundle bun_23011_262147 = true := by decide +kernel

private def bun_23011_524287 : H1Bundle :=
  { w := 23011, excl := 524287
    c19 := (TreeCert.peel8 5 (TreeCert.peel446 5 89 5 7))
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := (some (TreeCert.peel32sub 11 13 (TreeCert.peel8 7 (TreeCert.peel32sub 17 5 TreeCert.std))))
    c524 := none
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := (some (TreeCert.peel128sub 5 211 5 (TreeCert.peel128sub 5 2239 5 (TreeCert.peel446 5 11 5 13))))
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := (some (TreeCert.peel446 7 5 2017 5))
    s2 := WSlot.live (TreeCert.peel2 (TreeCert.peel2 (TreeCert.peel446 23 11 7 97)))
    s8 := WSlot.live (TreeCert.peel446 13 5 23 5)
    s32 := WSlot.dead 7
    s128 := WSlot.live (TreeCert.peel2 (TreeCert.peel446 5 487 5 13))
    s512 := WSlot.dead 47
    s2048 := WSlot.dead 7 }

private lemma chk_bun_23011_524287 : checkBundle bun_23011_524287 = true := by decide +kernel

private def bun_23011_46021 : H1Bundle :=
  { w := 23011, excl := 46021
    c19 := (TreeCert.peel8 5 (TreeCert.peel446 5 89 5 7))
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := (some (TreeCert.peel32sub 11 13 (TreeCert.peel8 7 (TreeCert.peel32sub 17 5 TreeCert.std))))
    c524 := (some (TreeCert.peel2 (TreeCert.peel446 5 7 5 13)))
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := (some (TreeCert.peel128sub 5 211 5 (TreeCert.peel128sub 5 2239 5 (TreeCert.peel446 5 11 5 13))))
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := (some (TreeCert.peel446 7 5 2017 5))
    s2 := WSlot.dead 0
    s8 := WSlot.live (TreeCert.peel446 13 5 23 5)
    s32 := WSlot.dead 7
    s128 := WSlot.live (TreeCert.peel2 (TreeCert.peel446 5 487 5 13))
    s512 := WSlot.dead 47
    s2048 := WSlot.dead 7 }

private lemma chk_bun_23011_46021 : checkBundle bun_23011_46021 = true := by decide +kernel

private def bun_23011_92041 : H1Bundle :=
  { w := 23011, excl := 92041
    c19 := (TreeCert.peel8 5 (TreeCert.peel446 5 89 5 7))
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := (some (TreeCert.peel32sub 11 13 (TreeCert.peel8 7 (TreeCert.peel32sub 17 5 TreeCert.std))))
    c524 := (some (TreeCert.peel2 (TreeCert.peel446 5 7 5 13)))
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := (some (TreeCert.peel128sub 5 211 5 (TreeCert.peel128sub 5 2239 5 (TreeCert.peel446 5 11 5 13))))
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := (some (TreeCert.peel446 7 5 2017 5))
    s2 := WSlot.live (TreeCert.peel446 0 347 19 11)
    s8 := WSlot.live (TreeCert.peel446 13 5 23 5)
    s32 := WSlot.dead 7
    s128 := WSlot.live (TreeCert.peel2 (TreeCert.peel446 5 487 5 13))
    s512 := WSlot.dead 47
    s2048 := WSlot.dead 7 }

private lemma chk_bun_23011_92041 : checkBundle bun_23011_92041 = true := by decide +kernel

private def bun_23011_184081 : H1Bundle :=
  { w := 23011, excl := 184081
    c19 := (TreeCert.peel8 5 (TreeCert.peel446 5 89 5 7))
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := (some (TreeCert.peel32sub 11 13 (TreeCert.peel8 7 (TreeCert.peel32sub 17 5 TreeCert.std))))
    c524 := (some (TreeCert.peel2 (TreeCert.peel446 5 7 5 13)))
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := (some (TreeCert.peel128sub 5 211 5 (TreeCert.peel128sub 5 2239 5 (TreeCert.peel446 5 11 5 13))))
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := (some (TreeCert.peel446 7 5 2017 5))
    s2 := WSlot.live (TreeCert.peel2 (TreeCert.peel446 0 97 23 613))
    s8 := WSlot.live (TreeCert.peel446 13 5 23 5)
    s32 := WSlot.dead 7
    s128 := WSlot.live (TreeCert.peel2 (TreeCert.peel446 5 487 5 13))
    s512 := WSlot.dead 47
    s2048 := WSlot.dead 7 }

private lemma chk_bun_23011_184081 : checkBundle bun_23011_184081 = true := by decide +kernel

private def bun_23011_184087 : H1Bundle :=
  { w := 23011, excl := 184087
    c19 := (TreeCert.peel8 5 (TreeCert.peel446 5 89 5 7))
    c223 := (TreeCert.peel8 13 (TreeCert.peel2 (TreeCert.peel446 5 13 5 11083)))
    c131 := (some (TreeCert.peel32sub 11 13 (TreeCert.peel8 7 (TreeCert.peel32sub 17 5 TreeCert.std))))
    c524 := (some (TreeCert.peel2 (TreeCert.peel446 5 7 5 13)))
    c79 := (TreeCert.peel8 5 (TreeCert.peel446 5 7 5 17))
    c126 := (some (TreeCert.peel128sub 5 211 5 (TreeCert.peel128sub 5 2239 5 (TreeCert.peel446 5 11 5 13))))
    c203 := (TreeCert.peel8 5 (TreeCert.peel446 5 37 5 11))
    c262 := (some (TreeCert.peel446 7 5 2017 5))
    s2 := WSlot.live (TreeCert.peel2 (TreeCert.peel2 (TreeCert.peel446 23 11 7 97)))
    s8 := WSlot.dead 0
    s32 := WSlot.dead 7
    s128 := WSlot.live (TreeCert.peel2 (TreeCert.peel446 5 487 5 13))
    s512 := WSlot.dead 47
    s2048 := WSlot.dead 7 }

private lemma chk_bun_23011_184087 : checkBundle bun_23011_184087 = true := by decide +kernel



/- ### 6. Lucas primality certificates, 2-adic floors, and simple-prime payment divisibilities -/

private lemma prime_286721 : Nat.Prime 286721 := by
  have : Fact (1 < 286721) := ⟨by norm_num⟩
  refine lucas_primality 286721 (11 : ZMod 286721)
    (zmod_pow_eq_one_of_bpowMod (fuel := 20) (by norm_num) (by norm_num) (by decide)) ?_
  intro q hqp hqd
  have hq : q ∣ 2 ^ 13 * 5 * 7 := by rwa [show 2 ^ 13 * 5 * 7 = 286721 - 1 by norm_num]
  rcases hqp.dvd_mul.mp hq with hq1 | h7
  · rcases hqp.dvd_mul.mp hq1 with h2 | h5
    · have hq2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h2)
      rw [hq2]; exact zmod_pow_ne_one_of_bpowMod (fuel := 20) (by norm_num) (by norm_num) (by decide)
    · have hq5 := (Nat.prime_dvd_prime_iff_eq hqp prime_5).mp h5
      rw [hq5]; exact zmod_pow_ne_one_of_bpowMod (fuel := 20) (by norm_num) (by norm_num) (by decide)
  · have hq7 := (Nat.prime_dvd_prime_iff_eq hqp prime_7).mp h7
    rw [hq7]; exact zmod_pow_ne_one_of_bpowMod (fuel := 20) (by norm_num) (by norm_num) (by decide)

private lemma prime_345089 : Nat.Prime 345089 := by
  have : Fact (1 < 345089) := ⟨by norm_num⟩
  refine lucas_primality 345089 (3 : ZMod 345089)
    (zmod_pow_eq_one_of_bpowMod (fuel := 20) (by norm_num) (by norm_num) (by decide)) ?_
  intro q hqp hqd
  have hq : q ∣ 2 ^ 10 * 337 := by rwa [show 2 ^ 10 * 337 = 345089 - 1 by norm_num]
  rcases hqp.dvd_mul.mp hq with h2 | h337
  · have hq2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h2)
    rw [hq2]; exact zmod_pow_ne_one_of_bpowMod (fuel := 20) (by norm_num) (by norm_num) (by decide)
  · have hq337 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num : Nat.Prime 337)).mp h337
    rw [hq337]; exact zmod_pow_ne_one_of_bpowMod (fuel := 20) (by norm_num) (by norm_num) (by decide)

private lemma prime_859841 : Nat.Prime 859841 := by
  have : Fact (1 < 859841) := ⟨by norm_num⟩
  refine lucas_primality 859841 (3 : ZMod 859841)
    (zmod_pow_eq_one_of_bpowMod (fuel := 21) (by norm_num) (by norm_num) (by decide)) ?_
  intro q hqp hqd
  have hq : q ∣ 2 ^ 6 * 5 * 2687 := by rwa [show 2 ^ 6 * 5 * 2687 = 859841 - 1 by norm_num]
  rcases hqp.dvd_mul.mp hq with hq1 | h2687
  · rcases hqp.dvd_mul.mp hq1 with h2 | h5
    · have hq2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h2)
      rw [hq2]; exact zmod_pow_ne_one_of_bpowMod (fuel := 21) (by norm_num) (by norm_num) (by decide)
    · have hq5 := (Nat.prime_dvd_prime_iff_eq hqp prime_5).mp h5
      rw [hq5]; exact zmod_pow_ne_one_of_bpowMod (fuel := 21) (by norm_num) (by norm_num) (by decide)
  · have hq2687 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num : Nat.Prime 2687)).mp h2687
    rw [hq2687]; exact zmod_pow_ne_one_of_bpowMod (fuel := 21) (by norm_num) (by norm_num) (by decide)

private lemma prime_4163009 : Nat.Prime 4163009 := by
  have : Fact (1 < 4163009) := ⟨by norm_num⟩
  refine lucas_primality 4163009 (3 : ZMod 4163009)
    (zmod_pow_eq_one_of_bpowMod (fuel := 23) (by norm_num) (by norm_num) (by decide)) ?_
  intro q hqp hqd
  have hq : q ∣ 2 ^ 6 * 29 * 2243 := by rwa [show 2 ^ 6 * 29 * 2243 = 4163009 - 1 by norm_num]
  rcases hqp.dvd_mul.mp hq with hq1 | h2243
  · rcases hqp.dvd_mul.mp hq1 with h2 | h29
    · have hq2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h2)
      rw [hq2]; exact zmod_pow_ne_one_of_bpowMod (fuel := 23) (by norm_num) (by norm_num) (by decide)
    · have hq29 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num : Nat.Prime 29)).mp h29
      rw [hq29]; exact zmod_pow_ne_one_of_bpowMod (fuel := 23) (by norm_num) (by norm_num) (by decide)
  · have hq2243 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num : Nat.Prime 2243)).mp h2243
    rw [hq2243]; exact zmod_pow_ne_one_of_bpowMod (fuel := 23) (by norm_num) (by norm_num) (by decide)

private lemma prime_15935489 : Nat.Prime 15935489 := by
  have : Fact (1 < 15935489) := ⟨by norm_num⟩
  refine lucas_primality 15935489 (3 : ZMod 15935489)
    (zmod_pow_eq_one_of_bpowMod (fuel := 25) (by norm_num) (by norm_num) (by decide)) ?_
  intro q hqp hqd
  have hq : q ∣ 2 ^ 11 * 31 * 251 := by rwa [show 2 ^ 11 * 31 * 251 = 15935489 - 1 by norm_num]
  rcases hqp.dvd_mul.mp hq with hq1 | h251
  · rcases hqp.dvd_mul.mp hq1 with h2 | h31
    · have hq2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h2)
      rw [hq2]; exact zmod_pow_ne_one_of_bpowMod (fuel := 25) (by norm_num) (by norm_num) (by decide)
    · have hq31 := (Nat.prime_dvd_prime_iff_eq hqp prime_31).mp h31
      rw [hq31]; exact zmod_pow_ne_one_of_bpowMod (fuel := 25) (by norm_num) (by norm_num) (by decide)
  · have hq251 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num : Nat.Prime 251)).mp h251
    rw [hq251]; exact zmod_pow_ne_one_of_bpowMod (fuel := 25) (by norm_num) (by norm_num) (by decide)

private lemma dvd_pow_add_one_of_bpowMod {fuel w e q : ℕ} (hq : 1 < q) (hlt : e < 2 ^ fuel)
    (h : bpowMod fuel w e q = q - 1) : q ∣ w ^ e + 1 := by
  have hm : w ^ e % q = q - 1 := by rw [← bpowMod_eq fuel w e q hlt]; exact h
  have hmod : (w ^ e + 1) % q = 0 := by
    rw [Nat.add_mod, hm, Nat.mod_eq_of_lt hq]
    have : q - 1 + 1 = q := by omega
    rw [this, Nat.mod_self]
  exact Nat.dvd_of_mod_eq_zero hmod

private lemma layer_dvd_pow {w e d : ℕ} (hl : e % (2 * d) = d) : w ^ d + 1 ∣ w ^ e + 1 := by
  have hdm := Nat.div_add_mod e (2 * d)
  rw [hl] at hdm
  have he : e = d * (2 * (e / (2 * d)) + 1) := by linarith
  rw [he, pow_mul]
  simpa using (show Odd (2 * (e / (2 * d)) + 1) from ⟨e / (2 * d), rfl⟩).nat_add_dvd_pow_add_pow (w ^ d) 1

private lemma excl_w_low {n w d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hall2224 : ∀ r : ℕ, r.Prime → r ∣ n → r < 2224 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607)
    (hwp : w.Prime) (hwn : w ∣ n)
    (hqp : q.Prime) (hqlt : q < 2224)
    (hqne : q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 19 ∧ q ≠ 31 ∧ q ≠ 223 ∧ q ≠ 607)
    (hqd : q ∣ w ^ d + 1) : n.factorization w % (2 * d) ≠ d := by
  intro hl
  have hpos := (up_balance_nat h).1
  have hwmem : w ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hwp, hwn, hpos.ne'⟩
  have h2n : q ∣ 2 * n := by
    have := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hwmem
    rw [(up_balance_nat h).2, add_comm] at this
    exact (hqd.trans (layer_dvd_pow hl)).trans this
  have hqn : q ∣ n := ((Nat.coprime_primes hqp Nat.prime_two).mpr hqne.1).dvd_of_dvd_mul_left h2n
  rcases hall2224 q hqp hqn hqlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma excl_w_mod3_eq_two {n w d q : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hSeq : S = {3967, 65537, w}) (hwm3 : w % 3 = 1)
    (hmod2 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r % 3 = 2 → r ∣ n →
      r ∈ S ∧ Even (n.factorization r) ∧ 7756 ≤ r)
    (hwp : w.Prime) (hwn : w ∣ n)
    (hqp : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hq65 : q ≠ 65537) (hqm3 : q % 3 = 2)
    (hqd : q ∣ w ^ d + 1) : n.factorization w % (2 * d) ≠ d := by
  intro hl
  have hpos := (up_balance_nat h).1
  have hwmem : w ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hwp, hwn, hpos.ne'⟩
  have h2n : q ∣ 2 * n := by
    have := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hwmem
    rw [(up_balance_nat h).2, add_comm] at this
    exact (hqd.trans (layer_dvd_pow hl)).trans this
  have hqn : q ∣ n := ((Nat.coprime_primes hqp Nat.prime_two).mpr hq2).dvd_of_dvd_mul_left h2n
  have hqS := (hmod2 q hqp hq2 hq5 hqm3 hqn).1
  rw [hSeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hqS
  rcases hqS with rfl | rfl | rfl
  · omega
  · exact hq65 rfl
  · omega

private lemma not_dvd_one_add_pow_of_mod4_eq_three {q b e : ℕ}
    (hq : q.Prime) (hq4 : q % 4 = 3) (he : Even e) : ¬ q ∣ 1 + b ^ e := by
  intro hd
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, hk⟩ := he
  have h0 : ((1 + b ^ e : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  have hsq : ((b : ZMod q) ^ k) ^ 2 = -1 := by
    rw [← pow_mul, show k * 2 = e by omega]
    exact eq_neg_of_add_eq_zero_right h0
  have hex : IsSquare (-1 : ZMod q) := ⟨(b : ZMod q) ^ k, by rw [← pow_two]; exact hsq.symm⟩
  have hnot : q % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp hex
  exact hnot hq4

private lemma not_dvd_one_add_pow_of_odd_pow_eq_one {q b e m : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hm : Odd m) (hb : b ^ m % q = 1) : ¬ q ∣ 1 + b ^ e := by
  intro hd
  have : Fact q.Prime := ⟨hq⟩
  have h0 : ((1 + b ^ e : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  have hbe : (b : ZMod q) ^ e = -1 := eq_neg_of_add_eq_zero_right h0
  have hbm : (b : ZMod q) ^ m = 1 := by
    have h1 : ((b ^ m : ℕ) : ZMod q) = ((b ^ m % q : ℕ) : ZMod q) := by
      rw [ZMod.natCast_mod]
    rw [hb] at h1
    simpa using h1
  have hneg1 : (-1 : ZMod q) ^ m = 1 := by
    calc (-1 : ZMod q) ^ m = ((b : ZMod q) ^ e) ^ m := by rw [hbe]
      _ = ((b : ZMod q) ^ m) ^ e := by rw [← pow_mul, mul_comm, pow_mul]
      _ = 1 ^ e := by rw [hbm]
      _ = 1 := one_pow e
  rw [hm.neg_one_pow] at hneg1
  have h2z : (2 : ZMod q) = 0 := by
    have : (-1 : ZMod q) - 1 = 0 := by rw [hneg1, sub_self]
    linear_combination -this
  have hq2d : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2z)
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2d)

private lemma not_223_dvd_one_add_3967_pow {e : ℕ} (hnd3 : ¬ 3 ∣ e) : ¬ 223 ∣ 1 + 3967 ^ e := by
  intro hd
  have : Fact (Nat.Prime 223) := ⟨prime_223⟩
  have h0 : ((1 + 3967 ^ e : ℕ) : ZMod 223) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  have hbe : (3967 : ZMod 223) ^ e = -1 := eq_neg_of_add_eq_zero_right h0
  have h2e : (3967 : ZMod 223) ^ (2 * e) = 1 := by
    rw [mul_comm, pow_mul, hbe]; norm_num
  have h74 : (3967 : ZMod 223) ^ 74 ≠ 1 :=
    zmod_pow_ne_one_of_bpowMod (fuel := 8) (by norm_num) (by norm_num) (by clear * -; decide)
  have h222 : (3967 : ZMod 223) ^ 222 = 1 :=
    zmod_pow_eq_one_of_bpowMod (fuel := 9) (by norm_num) (by norm_num) (by clear * -; decide)
  have hord_dvd_222 : orderOf (3967 : ZMod 223) ∣ 222 := orderOf_dvd_of_pow_eq_one h222
  have hord_ndvd_74 : ¬ orderOf (3967 : ZMod 223) ∣ 74 := fun h =>
    h74 (orderOf_dvd_iff_pow_eq_one.mp h)
  have h3_dvd_ord : 3 ∣ orderOf (3967 : ZMod 223) := by
    obtain ⟨k, hk⟩ := hord_dvd_222
    by_contra hnd
    have hcop : Nat.Coprime (orderOf (3967 : ZMod 223)) 3 :=
      (prime_3.coprime_iff_not_dvd.mpr hnd).symm
    have h74d : orderOf (3967 : ZMod 223) ∣ 74 := by
      have : orderOf (3967 : ZMod 223) ∣ 3 * 74 := ⟨k, by linarith⟩
      exact hcop.dvd_of_dvd_mul_left this
    exact hord_ndvd_74 h74d
  have hord_dvd_2e : orderOf (3967 : ZMod 223) ∣ 2 * e := orderOf_dvd_of_pow_eq_one h2e
  have h3_dvd_2e : 3 ∣ 2 * e := dvd_trans h3_dvd_ord hord_dvd_2e
  exact hnd3 ((by clear * -; decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3_dvd_2e)

private lemma simple_prime_payment_dvd {n r : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hrp : r.Prime) (_hr2 : r ≠ 2) (_hrn : r ∣ n)
    (hno2 : ¬ r ∣ 1 + 2 ^ n.factorization 2)
    (hnoS : ∀ q ∈ S, ¬ r ∣ 1 + q ^ n.factorization q) :
    r ^ n.factorization r ∣
      ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1 ∧ r ∣ p + 1), (p + 1) := by
  classical
  have ⟨hpos, hbal⟩ := up_balance_nat h
  set A := n.primeFactors.filter (fun p => n.factorization p = 1 ∧ r ∣ p + 1)
  set B := n.primeFactors \ A
  have hsplit : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      (∏ p ∈ A, (1 + p ^ n.factorization p)) * (∏ p ∈ B, (1 + p ^ n.factorization p)) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  have hAeq : ∏ p ∈ A, (1 + p ^ n.factorization p) = ∏ p ∈ A, (p + 1) := by
    refine Finset.prod_congr rfl (fun p hp => by
      rw [(Finset.mem_filter.mp hp).2.1, pow_one, add_comm])
  have hBcop : Nat.Coprime (r ^ n.factorization r) (∏ p ∈ B, (1 + p ^ n.factorization p)) := by
    refine Nat.Coprime.pow_left _ (Nat.Coprime.prod_right (fun p hp => ?_))
    refine hrp.coprime_iff_not_dvd.mpr (fun hd => ?_)
    have ⟨hppf, hpNA⟩ := Finset.mem_sdiff.mp hp
    have ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hppf
    by_cases hp2 : p = 2
    · exact hno2 (hp2 ▸ hd)
    · by_cases hv1 : n.factorization p = 1
      · rw [hv1, pow_one, add_comm] at hd
        exact hpNA (Finset.mem_filter.mpr ⟨hppf, hv1, hd⟩)
      · have hvpos : 1 ≤ n.factorization p := hpp.factorization_pos_of_dvd hpos.ne' hpn
        have hpS : p ∈ S := (hS p).mpr ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hpos.ne').mpr (by omega)⟩
        exact hnoS p hpS hd
  have hrv : r ^ n.factorization r ∣ 2 * n :=
    dvd_trans (Nat.ordProj_dvd n r) (dvd_mul_left n 2)
  rw [← hbal, hsplit, hAeq] at hrv
  exact hBcop.dvd_of_dvd_mul_right hrv



/- ### 7. Core dispatch for `H1` (`a > 64`): kill `20809, 24391` and certify all 3 single-prime children -/

private lemma s_own_bound_h1 {S : Finset ℕ} {a w : ℕ} {v : ℕ → ℕ}
    (hSeq : S = {3967, 65537, w}) (ha65 : 65 ≤ a) (hw20 : 20809 ≤ w) (hw24 : w ≤ 24391)
    (hv39 : 7 ≤ v 3967) (hv65 : 2 ≤ v 65537) (hvw : 2 ≤ v w) :
    ((1 + (2 : ℚ) ^ a) / (2 : ℚ) ^ a) *
      ∏ z ∈ S, ((1 + (z : ℚ) ^ v z) / (z : ℚ) ^ v z) ≤ (1000000003 / 1000000000 : ℚ) := by
  have h2a : (1 + (2 : ℚ) ^ a) / (2 : ℚ) ^ a ≤ (1 + (2 : ℚ) ^ 65) / (2 : ℚ) ^ 65 := by
    have hpow : (2 : ℚ) ^ 65 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha65
    rw [add_div, div_self (by positivity), add_div, div_self (by positivity)]
    linarith [one_div_le_one_div_of_le (by positivity) hpow]
  have h39 : (1 + (3967 : ℚ) ^ v 3967) / (3967 : ℚ) ^ v 3967 ≤ (1 + (3967 : ℚ) ^ 7) / (3967 : ℚ) ^ 7 := by
    have hpow : (3967 : ℚ) ^ 7 ≤ (3967 : ℚ) ^ v 3967 := pow_le_pow_right₀ (by norm_num) hv39
    rw [add_div, div_self (by positivity), add_div, div_self (by positivity)]
    linarith [one_div_le_one_div_of_le (by positivity) hpow]
  have h65 : (1 + (65537 : ℚ) ^ v 65537) / (65537 : ℚ) ^ v 65537 ≤ (1 + (65537 : ℚ) ^ 2) / (65537 : ℚ) ^ 2 := by
    have hpow : (65537 : ℚ) ^ 2 ≤ (65537 : ℚ) ^ v 65537 := pow_le_pow_right₀ (by norm_num) hv65
    rw [add_div, div_self (by positivity), add_div, div_self (by positivity)]
    linarith [one_div_le_one_div_of_le (by positivity) hpow]
  have hw : (1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w ≤ (1 + (20809 : ℚ) ^ 2) / (20809 : ℚ) ^ 2 := by
    have hwq : (20809 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw20
    have hpow : (20809 : ℚ) ^ 2 ≤ (w : ℚ) ^ v w :=
      le_trans (pow_le_pow_left₀ (by norm_num) hwq 2) (pow_le_pow_right₀ (by linarith) hvw)
    rw [add_div, div_self (by positivity), add_div, div_self (by positivity)]
    linarith [one_div_le_one_div_of_le (by positivity) hpow]
  have hSprod : ∏ z ∈ S, ((1 + (z : ℚ) ^ v z) / (z : ℚ) ^ v z) =
      ((1 + (3967 : ℚ) ^ v 3967) / (3967 : ℚ) ^ v 3967) *
      (((1 + (65537 : ℚ) ^ v 65537) / (65537 : ℚ) ^ v 65537) *
       ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w)) := by
    rw [hSeq, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega), Finset.prod_singleton]
    push_cast; ring
  rw [hSprod]
  have hm1 := mul_le_mul h65 hw (by positivity) (by positivity)
  have hm2 := mul_le_mul h39 hm1 (by positivity) (by positivity)
  have hm3 := mul_le_mul h2a hm2 (by positivity) (by positivity)
  exact hm3.trans (by norm_num)

private lemma mem_P_to_dvd_v1 {n p : ℕ} {P : Finset ℕ}
    (hP_sub : P ⊆ n.primeFactors) (hP_v1 : ∀ q ∈ P, n.factorization q = 1) (hp : p ∈ P) :
    p ∣ n ∧ n.factorization p = 1 :=
  ⟨(Nat.mem_primeFactors.mp (hP_sub hp)).2.1, hP_v1 p hp⟩

private lemma h1_dispatch {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz7756 : ∀ z ∈ S, z ≠ 3967 → 7756 ≤ z)
    (h3n : 3 ∣ n) (h5n : 5 ∣ n) (h7n : 7 ∣ n) (h19n : 19 ∣ n)
    (h31n : 31 ∣ n) (h223n : 223 ∣ n) (h607n : 607 ∣ n) (h3967S : 3967 ∈ S)
    (hall2224 : ∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hmod2 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ 7756 ≤ q)
    (hodd : n.factorization 3967 % 2 = 1) (hge7 : 7 ≤ n.factorization 3967)
    (hnd39 : ∀ d ∈ ({3, 5, 11, 13, 17, 23, 29} : Finset ℕ), ¬ d ∣ n.factorization 3967)
    (ha16 : padicValNat 2 n % 32 = 16) (h65S : 65537 ∈ S) (h128_65 : 128 ∣ n.factorization 65537)
    (hcard3 : S.card = 3)
    (h79n : 7933 ∣ n) (h81n : 8191 ∣ n) (h16n : 16381 ∣ n) (h19n' : 19423 ∣ n) (h63n : 63463 ∣ n)
    (hv79 : n.factorization 7933 = 1) (hv81 : n.factorization 8191 = 1) (hv16 : n.factorization 16381 = 1)
    (hv19' : n.factorization 19423 = 1) (hv63 : n.factorization 63463 = 1)
    (hwin : ∃ w ∈ S, S = {3967, 65537, w} ∧ w ∈ ({20809, 21031, 22531, 23011, 24391} : Finset ℕ))
    (ha65 : 65 ≤ padicValNat 2 n) :
    (S = {3967, 65537, 21031} ∧
      16 ∣ n.factorization 21031 ∧
      n.factorization 21031 % 64 ≠ 32 ∧ n.factorization 21031 % 128 ≠ 64 ∧
      n.factorization 21031 % 256 ≠ 128 ∧ n.factorization 21031 % 2048 ≠ 1024 ∧
      (∀ p ∈ ({7933, 8191, 16381, 19423, 42061, 63463, 84121, 126943, 131071, 155383, 168247, 262147, 524287, 672967} : Finset ℕ),
        p ∣ n ∧ n.factorization p = 1) ∧
      (3967 ^ n.factorization 3967 ∣ ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1 ∧ 3967 ∣ p + 1), (p + 1)) ∧
      (21031 ^ n.factorization 21031 ∣ ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1 ∧ 21031 ∣ p + 1), (p + 1)) ∧
      (∃ p ∈ n.primeFactors, n.factorization p = 1 ∧ 223 ∣ p + 1)) ∨
    (S = {3967, 65537, 22531} ∧
      32 ∣ n.factorization 22531 ∧
      n.factorization 22531 % 256 ≠ 128 ∧ n.factorization 22531 % 1024 ≠ 512 ∧
      (∀ p ∈ ({7933, 8191, 16381, 19423, 45061, 63463, 90121, 126943, 131071, 155383, 180241, 180247} : Finset ℕ),
        p ∣ n ∧ n.factorization p = 1) ∧
      (3967 ^ n.factorization 3967 ∣ ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1 ∧ 3967 ∣ p + 1), (p + 1)) ∧
      (22531 ^ n.factorization 22531 ∣ ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1 ∧ 22531 ∣ p + 1), (p + 1)) ∧
      (∃ p ∈ n.primeFactors, n.factorization p = 1 ∧ 223 ∣ p + 1)) ∨
    (S = {3967, 65537, 23011} ∧
      16 ∣ n.factorization 23011 ∧
      n.factorization 23011 % 256 ≠ 128 ∧ n.factorization 23011 % 2048 ≠ 1024 ∧
      (∀ p ∈ ({7933, 8191, 16381, 19423, 46021, 63463, 92041, 126943, 131071, 155383, 184081, 184087, 262147, 524287} : Finset ℕ),
        p ∣ n ∧ n.factorization p = 1) ∧
      (3967 ^ n.factorization 3967 ∣ ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1 ∧ 3967 ∣ p + 1), (p + 1)) ∧
      (∃ p ∈ n.primeFactors, n.factorization p = 1 ∧ 223 ∣ p + 1)) := by
  classical
  have ha_pos : 0 < padicValNat 2 n := lt_of_lt_of_le (by norm_num) ha65
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat ha_pos
  obtain ⟨hpos, hS_prime, hS_pf, hS_v2, hS_ne2, hK0_pf, hK0_disjS, hK0_v1,
    hP_sub, hP_v1, hP_prop⟩ :=
    h1_setup_P_basic h hS hz7756 h3n h5n h7n h19n h31n h223n h607n h3967S hall2224 hmod2
  let K0 : Finset ℕ := {3, 5, 7, 19, 31, 223, 607}
  let P : Finset ℕ := n.primeFactors \ insert 2 (K0 ∪ S)
  obtain ⟨hP_no31, hP_div, hP_uniq, hP_sqf⟩ :=
    h1_setup_P_div h h3967S hall2224 hodd hpos hS_pf hK0_pf hK0_v1 rfl hP_sub hP_v1 hP_prop
  obtain ⟨w, hwS, hSeq, hw_mem⟩ := hwin
  have hw_bounds : (w = 20809 ∨ w = 21031 ∨ w = 22531 ∨ w = 23011 ∨ w = 24391) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hw_mem
  have hw20 : 20809 ≤ w := by rcases hw_bounds with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hw24 : w ≤ 24391 := by rcases hw_bounds with rfl | rfl | rfl | rfl | rfl <;> norm_num
  -- Prove 8191, 16381, 19423 ∈ P!
  have memP_of_v1 : ∀ q : ℕ, q.Prime → q ∣ n → n.factorization q = 1 → 2224 ≤ q → q ∈ P := by
    intro q hqp hqn hqv1 hq22
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqn, hpos.ne'⟩, ?_⟩
    intro hmem
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, K0] at hmem
    rcases hmem with rfl | (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hqS
    · norm_num at hq22
    · norm_num at hq22
    · norm_num at hq22
    · norm_num at hq22
    · norm_num at hq22
    · norm_num at hq22
    · norm_num at hq22
    · norm_num at hq22
    · have h2 := hS_v2 q hqS; clear * - hqv1 h2; omega
  have h81P : 8191 ∈ P := memP_of_v1 8191 prime_8191 h81n hv81 (by norm_num)
  have h16P : 16381 ∈ P := memP_of_v1 16381 prime_16381 h16n hv16 (by norm_num)
  have h19P : 19423 ∈ P := memP_of_v1 19423 prime_19423 h19n' hv19' (by norm_num)
  -- Derive tight hlo: (4196191 / 4194304) / (1000000003 / 1000000000) <= prod_{p in P} (p+1)/p
  have hlo : (4196191 / 4194304 : ℚ) / (1000000003 / 1000000000 : ℚ) ≤ ∏ p ∈ P, ((p : ℚ) + 1) / p := by
    have hup_rat := up_prod_rat h
    have hdisj1 : Disjoint ({2} : Finset ℕ) (K0 ∪ S) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_union]
      rintro (hK | hS')
      · simp only [K0, Finset.mem_insert, Finset.mem_singleton] at hK
        rcases hK with h | h | h | h | h | h | h <;> norm_num at h
      · exact hS_ne2 hS'
    have hsub_all : insert 2 (K0 ∪ S) ⊆ n.primeFactors := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hKS
      · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hpos.ne'⟩
      · rcases Finset.mem_union.mp hKS with hK | hS'
        · exact hK0_pf hK
        · exact hS_pf hS'
    have hunion : P ∪ insert 2 (K0 ∪ S) = n.primeFactors := Finset.sdiff_union_of_subset hsub_all
    rw [← hunion, Finset.prod_union Finset.sdiff_disjoint] at hup_rat
    have h2_not : 2 ∉ K0 ∪ S := by rwa [← Finset.disjoint_singleton_left]
    rw [Finset.prod_insert h2_not, Finset.prod_union hK0_disjS] at hup_rat
    have hP_eq : ∏ p ∈ P, (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p =
        ∏ p ∈ P, ((p : ℚ) + 1) / p :=
      Finset.prod_congr rfl (fun p hp => by rw [hP_v1 p hp, pow_one, add_comm])
    have hv3 := hK0_v1 3 (by simp)
    have hv5 := hK0_v1 5 (by simp)
    have hv7 := hK0_v1 7 (by simp)
    have hv19 := hK0_v1 19 (by simp)
    have hv31 := hK0_v1 31 (by simp)
    have hv223 := hK0_v1 223 (by simp)
    have hv607 := hK0_v1 607 (by simp)
    have hK0_eq : ∏ q ∈ K0, (1 + (q : ℚ) ^ n.factorization q) / (q : ℚ) ^ n.factorization q =
        (8388608 / 4196191 : ℚ) := by
      simp only [K0]
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
          Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
          Finset.prod_singleton, hv3, hv5, hv7, hv19, hv31, hv223, hv607]
      norm_num
    have h2_eq : (1 + ((2 : ℕ) : ℚ) ^ n.factorization 2) / ((2 : ℕ) : ℚ) ^ n.factorization 2 =
        (1 + (2 : ℚ) ^ padicValNat 2 n) / (2 : ℚ) ^ padicValNat 2 n := by
      rw [Nat.factorization_def n Nat.prime_two]; norm_num
    rw [hP_eq, hK0_eq, h2_eq] at hup_rat
    have hown := s_own_bound_h1 hSeq ha65 hw20 hw24 hge7 (hS_v2 65537 h65S) (hS_v2 w hwS)
    have hP_eq2 : (∏ p ∈ P, ((p : ℚ) + 1) / p) *
        (((1 + (2 : ℚ) ^ padicValNat 2 n) / (2 : ℚ) ^ padicValNat 2 n) *
          ∏ z ∈ S, ((1 + (z : ℚ) ^ n.factorization z) / (z : ℚ) ^ n.factorization z)) =
        (4196191 / 4194304 : ℚ) := by
      linear_combination (4196191 / 8388608 : ℚ) * hup_rat
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 1000000003 / 1000000000)]
    have hP_nn : (0 : ℚ) ≤ ∏ p ∈ P, ((p : ℚ) + 1) / p := Finset.prod_nonneg (fun p hp => by
      have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hP_prop p hp).2.1
      exact div_nonneg (by linarith) hp0.le)
    calc (4196191 / 4194304 : ℚ)
        = (∏ p ∈ P, ((p : ℚ) + 1) / p) * (((1 + (2 : ℚ) ^ padicValNat 2 n) / (2 : ℚ) ^ padicValNat 2 n) *
            ∏ z ∈ S, ((1 + (z : ℚ) ^ n.factorization z) / (z : ℚ) ^ n.factorization z)) := hP_eq2.symm
      _ ≤ (∏ p ∈ P, ((p : ℚ) + 1) / p) * (1000000003 / 1000000000 : ℚ) :=
          mul_le_mul_of_nonneg_left hown hP_nn
  -- Helper: even exponents of 2 and 65537
  have hv2_even : Even (n.factorization 2) := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact ⟨padicValNat 2 n / 2, by clear * - ha16; omega⟩
  have hv65_even : Even (n.factorization 65537) := by
    obtain ⟨k, hk⟩ := h128_65; exact ⟨64 * k, by clear * - hk; omega⟩
  have h3967n : 3967 ∣ n := (Nat.mem_primeFactors.mp (hS_pf h3967S)).2.1
  have hnd3_39 : ¬ 3 ∣ n.factorization 3967 := hnd39 3 (by simp)
  -- Helper: 3967 payment and 223 payment (valid whenever Even (v w)!)
  have mk_pay_3967_223 : Even (n.factorization w) →
      (3967 ^ n.factorization 3967 ∣
        ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1 ∧ 3967 ∣ p + 1), (p + 1)) ∧
      (∃ p ∈ n.primeFactors, n.factorization p = 1 ∧ 223 ∣ p + 1) := by
    intro hvw_even
    have hpay39 : 3967 ^ n.factorization 3967 ∣
        ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1 ∧ 3967 ∣ p + 1), (p + 1) := by
      refine simple_prime_payment_dvd h hS prime_3967 (by clear * -; decide) h3967n
        (not_dvd_one_add_pow_of_mod4_eq_three prime_3967 (by clear * -; decide) hv2_even) (fun q hqS => ?_)
      rw [hSeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hqS
      rcases hqS with rfl | rfl | rfl
      · intro hd
        have h1 : 3967 ∣ 1 := (Nat.dvd_add_left (dvd_pow_self 3967 (by clear * - hge7; omega))).mp hd
        exact absurd h1 (by clear * -; decide)
      · exact not_dvd_one_add_pow_of_mod4_eq_three prime_3967 (by clear * -; decide) hv65_even
      · exact not_dvd_one_add_pow_of_mod4_eq_three prime_3967 (by clear * -; decide) hvw_even
    have hpay223_dvd : 223 ^ n.factorization 223 ∣
        ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1 ∧ 223 ∣ p + 1), (p + 1) := by
      refine simple_prime_payment_dvd h hS prime_223 (by clear * -; decide) h223n
        (not_dvd_one_add_pow_of_mod4_eq_three prime_223 (by clear * -; decide) hv2_even) (fun q hqS => ?_)
      rw [hSeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hqS
      rcases hqS with rfl | rfl | rfl
      · exact not_223_dvd_one_add_3967_pow hnd3_39
      · exact not_dvd_one_add_pow_of_mod4_eq_three prime_223 (by clear * -; decide) hv65_even
      · exact not_dvd_one_add_pow_of_mod4_eq_three prime_223 (by clear * -; decide) hvw_even
    have hv223_1 : n.factorization 223 = 1 := hK0_v1 223 (by simp)
    rw [hv223_1, pow_one] at hpay223_dvd
    have hne_empty : (n.primeFactors.filter (fun p => n.factorization p = 1 ∧ 223 ∣ p + 1)).Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.prod_empty] at hpay223_dvd
      exact absurd hpay223_dvd (by clear * -; decide)
    obtain ⟨p, hp⟩ := hne_empty
    have hp' := Finset.mem_filter.mp hp
    exact ⟨hpay39, ⟨p, hp'.1, hp'.2.1, hp'.2.2⟩⟩
  -- Case split on the 5 primes w ∈ {20809, 21031, 22531, 23011, 24391}!
  rcases hw_bounds with rfl | rfl | rfl | rfl | rfl
  · -- w = 20809: KILLED OUTRIGHT!
    exact (packing_contra_h1 bun_kill_20809 hSeq hcard3 hS_prime (by clear * -; decide) (by clear * -; decide) rfl
      h19P h81P h16P hP_prop hP_no31 hP_div hP_uniq hP_sqf hlo (fun h => (h rfl).elim) chk_bun_kill_20809).elim
  · -- w = 21031: Child H1!
    left
    have hwn : 21031 ∣ n := (Nat.mem_primeFactors.mp (hS_pf hwS)).2.1
    have hf : ∀ (b : H1Bundle), b.w = 21031 → checkBundle b = true → b.excl ∈ P := by
      intro b hbw hchk
      by_contra hnot
      exact packing_contra_h1 b (by simpa [hbw] using hSeq) hcard3 hS_prime
        (by rw [hbw]; norm_num) (by rw [hbw]; norm_num) (by rw [hbw]) h19P h81P h16P hP_prop hP_no31 hP_div hP_uniq hP_sqf
        hlo (fun _ => hnot) hchk
    have hp155 := hf bun_21031_155383 rfl chk_bun_21031_155383
    have hp131 := hf bun_21031_131071 rfl chk_bun_21031_131071
    have hp126 := hf bun_21031_126943 rfl chk_bun_21031_126943
    have hp262 := hf bun_21031_262147 rfl chk_bun_21031_262147
    have hp524 := hf bun_21031_524287 rfl chk_bun_21031_524287
    have hp420 := hf bun_21031_42061 rfl chk_bun_21031_42061
    have hp841 := hf bun_21031_84121 rfl chk_bun_21031_84121
    have hp168 := hf bun_21031_168247 rfl chk_bun_21031_168247
    have hp672 := hf bun_21031_672967 rfl chk_bun_21031_672967
    -- 2-adic exclusions for 21031
    have hm0 : n.factorization 21031 % 2 ≠ 1 :=
      excl_w_low (d := 1) h hall2224 prime_21031 hwn (by norm_num : Nat.Prime 11) (by norm_num) (by clear * -; decide)
        (dvd_pow_add_one_of_bpowMod (fuel := 2) (e := 1) (by norm_num) (by norm_num) (by clear * -; decide +kernel))
    have hm1 : n.factorization 21031 % 4 ≠ 2 :=
      excl_w_low (d := 2) h hall2224 prime_21031 hwn (by norm_num : Nat.Prime 241) (by norm_num) (by clear * -; decide)
        (dvd_pow_add_one_of_bpowMod (fuel := 3) (e := 2) (by norm_num) (by norm_num) (by clear * -; decide +kernel))
    have hm2 : n.factorization 21031 % 8 ≠ 4 :=
      excl_w_low (d := 4) h hall2224 prime_21031 hwn (by norm_num : Nat.Prime 17) (by norm_num) (by clear * -; decide)
        (dvd_pow_add_one_of_bpowMod (fuel := 4) (e := 4) (by norm_num) (by norm_num) (by clear * -; decide +kernel))
    have hm3 : n.factorization 21031 % 16 ≠ 8 :=
      excl_w_low (d := 8) h hall2224 prime_21031 hwn (by norm_num : Nat.Prime 97) (by norm_num) (by clear * -; decide)
        (dvd_pow_add_one_of_bpowMod (fuel := 5) (e := 8) (by norm_num) (by norm_num) (by clear * -; decide +kernel))
    have hd16 : 16 ∣ n.factorization 21031 := Nat.dvd_of_mod_eq_zero (by clear * - hm0 hm1 hm2 hm3; omega)
    have hm5 : n.factorization 21031 % 64 ≠ 32 :=
      excl_w_mod3_eq_two (d := 32) h hSeq (by clear * -; decide) hmod2 prime_21031 hwn prime_4163009
        (by clear * -; decide) (by clear * -; decide) (by clear * -; decide) (by clear * -; decide)
        (dvd_pow_add_one_of_bpowMod (fuel := 7) (e := 32) (by norm_num) (by norm_num) (by clear * -; decide +kernel))
    have hm6 : n.factorization 21031 % 128 ≠ 64 :=
      excl_w_low (d := 64) h hall2224 prime_21031 hwn (by norm_num : Nat.Prime 641) (by norm_num) (by clear * -; decide)
        (dvd_pow_add_one_of_bpowMod (fuel := 8) (e := 64) (by norm_num) (by norm_num) (by clear * -; decide +kernel))
    have hm7 : n.factorization 21031 % 256 ≠ 128 :=
      excl_w_low (d := 128) h hall2224 prime_21031 hwn (by norm_num : Nat.Prime 257) (by norm_num) (by clear * -; decide)
        (dvd_pow_add_one_of_bpowMod (fuel := 9) (e := 128) (by norm_num) (by norm_num) (by clear * -; decide +kernel))
    have hm10 : n.factorization 21031 % 2048 ≠ 1024 :=
      excl_w_mod3_eq_two (d := 1024) h hSeq (by clear * -; decide) hmod2 prime_21031 hwn prime_286721
        (by clear * -; decide) (by clear * -; decide) (by clear * -; decide) (by clear * -; decide)
        (dvd_pow_add_one_of_bpowMod (fuel := 12) (e := 1024) (by norm_num) (by norm_num) (by clear * -; decide +kernel))
    have hvw_even : Even (n.factorization 21031) := by obtain ⟨k, hk⟩ := hd16; exact ⟨8 * k, by clear * - hk; omega⟩
    obtain ⟨hpay39, hpay223⟩ := mk_pay_3967_223 hvw_even
    have hpayw : 21031 ^ n.factorization 21031 ∣
        ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1 ∧ 21031 ∣ p + 1), (p + 1) := by
      refine simple_prime_payment_dvd h hS prime_21031 (by clear * -; decide) hwn
        (not_dvd_one_add_pow_of_mod4_eq_three prime_21031 (by clear * -; decide) hv2_even) (fun q hqS => ?_)
      rw [hSeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hqS
      rcases hqS with rfl | rfl | rfl
      · refine not_dvd_one_add_pow_of_odd_pow_eq_one prime_21031 (by clear * -; decide) (by clear * -; decide : Odd 701) ?_
        rw [← bpowMod_eq 11 3967 701 21031 (by norm_num)]; clear * -; decide +kernel
      · exact not_dvd_one_add_pow_of_mod4_eq_three prime_21031 (by clear * -; decide) hv65_even
      · intro hd
        have h1 : 21031 ∣ 1 := (Nat.dvd_add_left (dvd_pow_self 21031 (by have h2 := hS_v2 21031 hwS; clear * - h2; omega))).mp hd
        exact absurd h1 (by clear * -; decide)
    have hforced : ∀ p ∈ ({7933, 8191, 16381, 19423, 42061, 63463, 84121, 126943, 131071, 155383, 168247, 262147, 524287, 672967} : Finset ℕ),
        p ∣ n ∧ n.factorization p = 1 := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨h79n, hv79⟩
      · exact ⟨h81n, hv81⟩
      · exact ⟨h16n, hv16⟩
      · exact ⟨h19n', hv19'⟩
      · exact mem_P_to_dvd_v1 hP_sub hP_v1 hp420
      · exact ⟨h63n, hv63⟩
      · exact mem_P_to_dvd_v1 hP_sub hP_v1 hp841
      · exact mem_P_to_dvd_v1 hP_sub hP_v1 hp126
      · exact mem_P_to_dvd_v1 hP_sub hP_v1 hp131
      · exact mem_P_to_dvd_v1 hP_sub hP_v1 hp155
      · exact mem_P_to_dvd_v1 hP_sub hP_v1 hp168
      · exact mem_P_to_dvd_v1 hP_sub hP_v1 hp262
      · exact mem_P_to_dvd_v1 hP_sub hP_v1 hp524
      · exact mem_P_to_dvd_v1 hP_sub hP_v1 hp672
    exact ⟨hSeq, hd16, hm5, hm6, hm7, hm10, hforced, hpay39, hpayw, hpay223⟩
  · -- w = 22531: Child H2!
    right; left
    have hwn : 22531 ∣ n := (Nat.mem_primeFactors.mp (hS_pf hwS)).2.1
    have hf : ∀ (b : H1Bundle), b.w = 22531 → checkBundle b = true → b.excl ∈ P := by
      intro b hbw hchk
      by_contra hnot
      exact packing_contra_h1 b (by simpa [hbw] using hSeq) hcard3 hS_prime
        (by rw [hbw]; norm_num) (by rw [hbw]; norm_num) (by rw [hbw]) h19P h81P h16P hP_prop hP_no31 hP_div hP_uniq hP_sqf
        hlo (fun _ => hnot) hchk
    have hp155 := hf bun_22531_155383 rfl chk_bun_22531_155383
    have hp131 := hf bun_22531_131071 rfl chk_bun_22531_131071
    have hp126 := hf bun_22531_126943 rfl chk_bun_22531_126943
    have hp450 := hf bun_22531_45061 rfl chk_bun_22531_45061
    have hp901 := hf bun_22531_90121 rfl chk_bun_22531_90121
    have hp1801 := hf bun_22531_180241 rfl chk_bun_22531_180241
    have hp1807 := hf bun_22531_180247 rfl chk_bun_22531_180247
    -- 2-adic exclusions for 22531 (pushes all the way to 32 | v 22531!)
    have hm0 : n.factorization 22531 % 2 ≠ 1 :=
      excl_w_low (d := 1) h hall2224 prime_22531 hwn (by norm_num : Nat.Prime 43) (by norm_num) (by clear * -; decide)
        (dvd_pow_add_one_of_bpowMod (fuel := 2) (e := 1) (by norm_num) (by norm_num) (by clear * -; decide +kernel))
    have hm1 : n.factorization 22531 % 4 ≠ 2 :=
      excl_w_low (d := 2) h hall2224 prime_22531 hwn (by norm_num : Nat.Prime 797) (by norm_num) (by clear * -; decide)
        (dvd_pow_add_one_of_bpowMod (fuel := 3) (e := 2) (by norm_num) (by norm_num) (by clear * -; decide +kernel))
    have hm2 : n.factorization 22531 % 8 ≠ 4 :=
      excl_w_low (d := 4) h hall2224 prime_22531 hwn (by norm_num : Nat.Prime 113) (by norm_num) (by clear * -; decide)
        (dvd_pow_add_one_of_bpowMod (fuel := 4) (e := 4) (by norm_num) (by norm_num) (by clear * -; decide +kernel))
    have hm3 : n.factorization 22531 % 16 ≠ 8 :=
      excl_w_low (d := 8) h hall2224 prime_22531 hwn (by norm_num : Nat.Prime 17) (by norm_num) (by clear * -; decide)
        (dvd_pow_add_one_of_bpowMod (fuel := 5) (e := 8) (by norm_num) (by norm_num) (by clear * -; decide +kernel))
    have hm4 : n.factorization 22531 % 32 ≠ 16 :=
      excl_w_mod3_eq_two (d := 16) h hSeq (by clear * -; decide) hmod2 prime_22531 hwn prime_859841
        (by clear * -; decide) (by clear * -; decide) (by clear * -; decide) (by clear * -; decide)
        (dvd_pow_add_one_of_bpowMod (fuel := 6) (e := 16) (by norm_num) (by norm_num) (by clear * -; decide +kernel))
    have hd32 : 32 ∣ n.factorization 22531 := Nat.dvd_of_mod_eq_zero (by clear * - hm0 hm1 hm2 hm3 hm4; omega)
    have hm7 : n.factorization 22531 % 256 ≠ 128 :=
      excl_w_low (d := 128) h hall2224 prime_22531 hwn (by norm_num : Nat.Prime 257) (by norm_num) (by clear * -; decide)
        (dvd_pow_add_one_of_bpowMod (fuel := 9) (e := 128) (by norm_num) (by norm_num) (by clear * -; decide +kernel))
    have hm9 : n.factorization 22531 % 1024 ≠ 512 :=
      excl_w_mod3_eq_two (d := 512) h hSeq (by clear * -; decide) hmod2 prime_22531 hwn prime_345089
        (by clear * -; decide) (by clear * -; decide) (by clear * -; decide) (by clear * -; decide)
        (dvd_pow_add_one_of_bpowMod (fuel := 11) (e := 512) (by norm_num) (by norm_num) (by clear * -; decide +kernel))
    have hvw_even : Even (n.factorization 22531) := by obtain ⟨k, hk⟩ := hd32; exact ⟨16 * k, by clear * - hk; omega⟩
    obtain ⟨hpay39, hpay223⟩ := mk_pay_3967_223 hvw_even
    have hpayw : 22531 ^ n.factorization 22531 ∣
        ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1 ∧ 22531 ∣ p + 1), (p + 1) := by
      refine simple_prime_payment_dvd h hS prime_22531 (by clear * -; decide) hwn
        (not_dvd_one_add_pow_of_mod4_eq_three prime_22531 (by clear * -; decide) hv2_even) (fun q hqS => ?_)
      rw [hSeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hqS
      rcases hqS with rfl | rfl | rfl
      · refine not_dvd_one_add_pow_of_odd_pow_eq_one prime_22531 (by clear * -; decide) (by clear * -; decide : Odd 3755) ?_
        rw [← bpowMod_eq 13 3967 3755 22531 (by norm_num)]; clear * -; decide +kernel
      · exact not_dvd_one_add_pow_of_mod4_eq_three prime_22531 (by clear * -; decide) hv65_even
      · intro hd
        have h1 : 22531 ∣ 1 := (Nat.dvd_add_left (dvd_pow_self 22531 (by have h2 := hS_v2 22531 hwS; clear * - h2; omega))).mp hd
        exact absurd h1 (by clear * -; decide)
    have hforced : ∀ p ∈ ({7933, 8191, 16381, 19423, 45061, 63463, 90121, 126943, 131071, 155383, 180241, 180247} : Finset ℕ),
        p ∣ n ∧ n.factorization p = 1 := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨h79n, hv79⟩
      · exact ⟨h81n, hv81⟩
      · exact ⟨h16n, hv16⟩
      · exact ⟨h19n', hv19'⟩
      · exact mem_P_to_dvd_v1 hP_sub hP_v1 hp450
      · exact ⟨h63n, hv63⟩
      · exact mem_P_to_dvd_v1 hP_sub hP_v1 hp901
      · exact mem_P_to_dvd_v1 hP_sub hP_v1 hp126
      · exact mem_P_to_dvd_v1 hP_sub hP_v1 hp131
      · exact mem_P_to_dvd_v1 hP_sub hP_v1 hp155
      · exact mem_P_to_dvd_v1 hP_sub hP_v1 hp1801
      · exact mem_P_to_dvd_v1 hP_sub hP_v1 hp1807
    exact ⟨hSeq, hd32, hm7, hm9, hforced, hpay39, hpayw, hpay223⟩
  · -- w = 23011: Child H3!
    right; right
    have hwn : 23011 ∣ n := (Nat.mem_primeFactors.mp (hS_pf hwS)).2.1
    have hf : ∀ (b : H1Bundle), b.w = 23011 → checkBundle b = true → b.excl ∈ P := by
      intro b hbw hchk
      by_contra hnot
      exact packing_contra_h1 b (by simpa [hbw] using hSeq) hcard3 hS_prime
        (by rw [hbw]; norm_num) (by rw [hbw]; norm_num) (by rw [hbw]) h19P h81P h16P hP_prop hP_no31 hP_div hP_uniq hP_sqf
        hlo (fun _ => hnot) hchk
    have hp155 := hf bun_23011_155383 rfl chk_bun_23011_155383
    have hp131 := hf bun_23011_131071 rfl chk_bun_23011_131071
    have hp126 := hf bun_23011_126943 rfl chk_bun_23011_126943
    have hp262 := hf bun_23011_262147 rfl chk_bun_23011_262147
    have hp524 := hf bun_23011_524287 rfl chk_bun_23011_524287
    have hp460 := hf bun_23011_46021 rfl chk_bun_23011_46021
    have hp920 := hf bun_23011_92041 rfl chk_bun_23011_92041
    have hp1841 := hf bun_23011_184081 rfl chk_bun_23011_184081
    have hp1847 := hf bun_23011_184087 rfl chk_bun_23011_184087
    -- 2-adic exclusions for 23011
    have hm0 : n.factorization 23011 % 2 ≠ 1 :=
      excl_w_low (d := 1) h hall2224 prime_23011 hwn (by norm_num : Nat.Prime 11) (by norm_num) (by clear * -; decide)
        (dvd_pow_add_one_of_bpowMod (fuel := 2) (e := 1) (by norm_num) (by norm_num) (by clear * -; decide +kernel))
    have hm1 : n.factorization 23011 % 4 ≠ 2 :=
      excl_w_low (d := 2) h hall2224 prime_23011 hwn (by norm_num : Nat.Prime 97) (by norm_num) (by clear * -; decide)
        (dvd_pow_add_one_of_bpowMod (fuel := 3) (e := 2) (by norm_num) (by norm_num) (by clear * -; decide +kernel))
    have hm2 : n.factorization 23011 % 8 ≠ 4 :=
      excl_w_low (d := 4) h hall2224 prime_23011 hwn (by norm_num : Nat.Prime 617) (by norm_num) (by clear * -; decide)
        (dvd_pow_add_one_of_bpowMod (fuel := 4) (e := 4) (by norm_num) (by norm_num) (by clear * -; decide +kernel))
    have hm3 : n.factorization 23011 % 16 ≠ 8 :=
      excl_w_low (d := 8) h hall2224 prime_23011 hwn (by norm_num : Nat.Prime 17) (by norm_num) (by clear * -; decide)
        (dvd_pow_add_one_of_bpowMod (fuel := 5) (e := 8) (by norm_num) (by norm_num) (by clear * -; decide +kernel))
    have hd16 : 16 ∣ n.factorization 23011 := Nat.dvd_of_mod_eq_zero (by clear * - hm0 hm1 hm2 hm3; omega)
    have hm7 : n.factorization 23011 % 256 ≠ 128 :=
      excl_w_low (d := 128) h hall2224 prime_23011 hwn (by norm_num : Nat.Prime 257) (by norm_num) (by clear * -; decide)
        (dvd_pow_add_one_of_bpowMod (fuel := 9) (e := 128) (by norm_num) (by norm_num) (by clear * -; decide +kernel))
    have hm10 : n.factorization 23011 % 2048 ≠ 1024 :=
      excl_w_mod3_eq_two (d := 1024) h hSeq (by clear * -; decide) hmod2 prime_23011 hwn prime_15935489
        (by clear * -; decide) (by clear * -; decide) (by clear * -; decide) (by clear * -; decide)
        (dvd_pow_add_one_of_bpowMod (fuel := 12) (e := 1024) (by norm_num) (by norm_num) (by clear * -; decide +kernel))
    have hvw_even : Even (n.factorization 23011) := by obtain ⟨k, hk⟩ := hd16; exact ⟨8 * k, by clear * - hk; omega⟩
    obtain ⟨hpay39, hpay223⟩ := mk_pay_3967_223 hvw_even
    have hforced : ∀ p ∈ ({7933, 8191, 16381, 19423, 46021, 63463, 92041, 126943, 131071, 155383, 184081, 184087, 262147, 524287} : Finset ℕ),
        p ∣ n ∧ n.factorization p = 1 := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨h79n, hv79⟩
      · exact ⟨h81n, hv81⟩
      · exact ⟨h16n, hv16⟩
      · exact ⟨h19n', hv19'⟩
      · exact mem_P_to_dvd_v1 hP_sub hP_v1 hp460
      · exact ⟨h63n, hv63⟩
      · exact mem_P_to_dvd_v1 hP_sub hP_v1 hp920
      · exact mem_P_to_dvd_v1 hP_sub hP_v1 hp126
      · exact mem_P_to_dvd_v1 hP_sub hP_v1 hp131
      · exact mem_P_to_dvd_v1 hP_sub hP_v1 hp155
      · exact mem_P_to_dvd_v1 hP_sub hP_v1 hp1841
      · exact mem_P_to_dvd_v1 hP_sub hP_v1 hp1847
      · exact mem_P_to_dvd_v1 hP_sub hP_v1 hp262
      · exact mem_P_to_dvd_v1 hP_sub hP_v1 hp524
    exact ⟨hSeq, hd16, hm7, hm10, hforced, hpay39, hpay223⟩
  · -- w = 24391: KILLED OUTRIGHT!
    exact (packing_contra_h1 bun_kill_24391 hSeq hcard3 hS_prime (by clear * -; decide) (by clear * -; decide) rfl
      h19P h81P h16P hP_prop hP_no31 hP_div hP_uniq hP_sqf hlo (fun h => (h rfl).elim) chk_bun_kill_24391).elim

end Erdos1052H1R1H1R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n; let v := n.factorization
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n → q ∈ S ∧ Even (v q) ∧ 7756 ≤ q) →
    a % 32 = 16 → ¬ 3 ∣ a → ¬ 7 ∣ a → ¬ 17 ∣ a →
    v 3967 % 2 = 1 → 7 ≤ v 3967 →
    (∀ d ∈ ({3, 5, 11, 13, 17, 23, 29} : Finset ℕ), ¬ d ∣ v 3967) →
    128 ∣ v 65537 → S = {3967, 65537, 21031} →
    16 ∣ v 21031 → v 21031 % 64 ≠ 32 → v 21031 % 128 ≠ 64 →
    v 21031 % 256 ≠ 128 → v 21031 % 2048 ≠ 1024 →
    (∀ p ∈ ({7933, 8191, 16381, 19423, 42061, 63463, 84121, 126943, 131071, 155383, 168247, 262147, 524287, 672967} : Finset ℕ),
      p ∣ n ∧ v p = 1) →
    (3967 ^ v 3967 ∣ ∏ p ∈ n.primeFactors.filter (fun p => v p = 1 ∧ 3967 ∣ p + 1), (p + 1)) →
    (21031 ^ v 21031 ∣ ∏ p ∈ n.primeFactors.filter (fun p => v p = 1 ∧ 21031 ∣ p + 1), (p + 1)) →
    (∃ p ∈ n.primeFactors, v p = 1 ∧ 223 ∣ p + 1) →
    a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n; let v := n.factorization
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n → q ∈ S ∧ Even (v q) ∧ 7756 ≤ q) →
    a % 32 = 16 → ¬ 3 ∣ a → ¬ 7 ∣ a → ¬ 17 ∣ a →
    v 3967 % 2 = 1 → 7 ≤ v 3967 →
    (∀ d ∈ ({3, 5, 11, 13, 17, 23, 29} : Finset ℕ), ¬ d ∣ v 3967) →
    128 ∣ v 65537 → S = {3967, 65537, 22531} →
    32 ∣ v 22531 → v 22531 % 256 ≠ 128 → v 22531 % 1024 ≠ 512 →
    (∀ p ∈ ({7933, 8191, 16381, 19423, 45061, 63463, 90121, 126943, 131071, 155383, 180241, 180247} : Finset ℕ),
      p ∣ n ∧ v p = 1) →
    (3967 ^ v 3967 ∣ ∏ p ∈ n.primeFactors.filter (fun p => v p = 1 ∧ 3967 ∣ p + 1), (p + 1)) →
    (22531 ^ v 22531 ∣ ∏ p ∈ n.primeFactors.filter (fun p => v p = 1 ∧ 22531 ∣ p + 1), (p + 1)) →
    (∃ p ∈ n.primeFactors, v p = 1 ∧ 223 ∣ p + 1) →
    a ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n; let v := n.factorization
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n → q ∈ S ∧ Even (v q) ∧ 7756 ≤ q) →
    a % 32 = 16 → ¬ 3 ∣ a → ¬ 7 ∣ a → ¬ 17 ∣ a →
    v 3967 % 2 = 1 → 7 ≤ v 3967 →
    (∀ d ∈ ({3, 5, 11, 13, 17, 23, 29} : Finset ℕ), ¬ d ∣ v 3967) →
    128 ∣ v 65537 → S = {3967, 65537, 23011} →
    16 ∣ v 23011 → v 23011 % 256 ≠ 128 → v 23011 % 2048 ≠ 1024 →
    (∀ p ∈ ({7933, 8191, 16381, 19423, 46021, 63463, 92041, 126943, 131071, 155383, 184081, 184087, 262147, 524287} : Finset ℕ),
      p ∣ n ∧ v p = 1) →
    (3967 ^ v 3967 ∣ ∏ p ∈ n.primeFactors.filter (fun p => v p = 1 ∧ 3967 ∣ p + 1), (p + 1)) →
    (∃ p ∈ n.primeFactors, v p = 1 ∧ 223 ∣ p + 1) →
    a ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max (max (max A1 A2) A3) 64, ?_⟩
  intro n h hsq S hS hz7756 _hprod h3n h5n h7n h19n h31n h223n h607n h3967S _hcard4
    hall2224 hmod2 _hcase ha16ex _ha64ex hodd hge7 hnd39
    ha16 h65S h128_65 hcard3 h79n h81n h16n h19n' h63n hv79 hv81 hv16 hv19' hv63 hwin
  rcases le_or_gt (padicValNat 2 n) 64 with hle64 | hgt64
  · exact hle64.trans (le_max_right _ _)
  · obtain ⟨hnd3a, hnd7a, hnd17a⟩ := ha16ex ha16
    rcases Erdos1052H1R1H1R1.h1_dispatch h hS hz7756 h3n h5n h7n h19n h31n h223n h607n h3967S
        hall2224 hmod2 hodd hge7 hnd39 ha16 h65S h128_65 hcard3
        h79n h81n h16n h19n' h63n hv79 hv81 hv16 hv19' hv63 hwin (Nat.succ_le_of_lt hgt64) with
      ⟨hSeq, hd16, hm5, hm6, hm7, hm10, hforced, hpay39, hpayw, hpay223⟩ |
      ⟨hSeq, hd32, hm7, hm9, hforced, hpay39, hpayw, hpay223⟩ |
      ⟨hSeq, hd16, hm7, hm10, hforced, hpay39, hpay223⟩
    · exact (h1 n h hsq S hS h3n h5n h7n h19n h31n h223n h607n hall2224 hmod2
        ha16 hnd3a hnd7a hnd17a hodd hge7 hnd39 h128_65 hSeq hd16 hm5 hm6 hm7 hm10
        hforced hpay39 hpayw hpay223).trans
        (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
    · exact (h2 n h hsq S hS h3n h5n h7n h19n h31n h223n h607n hall2224 hmod2
        ha16 hnd3a hnd7a hnd17a hodd hge7 hnd39 h128_65 hSeq hd32 hm7 hm9
        hforced hpay39 hpayw hpay223).trans
        (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
    · exact (h3 n h hsq S hS h3n h5n h7n h19n h31n h223n h607n hall2224 hmod2
        ha16 hnd3a hnd7a hnd17a hodd hge7 hnd39 h128_65 hSeq hd16 hm7 hm10
        hforced hpay39 hpay223).trans
        ((le_max_right _ _).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
