/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @SudharsanAnimations (upstream commit 8325adc21a6bf957ff87ac72e5f75bd2317b7d00).
Proof from @bufoproover (PR #198341, commit 21d149fdf350e51c0fbdea25abb9bc3c73dba3bc).
Source: https://github.com/bufoproover/open-math-agents/blob/21d149fdf350e51c0fbdea25abb9bc3c73dba3bc/proofs/oeis-a325237.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a325237

namespace OMA.S_oeis_a325237

abbrev ratio (k : ℕ) : ℚ := (k.totient : ℚ) / k

lemma ratio_mul {a b : ℕ} (h : a.Coprime b) : ratio (a*b) = ratio a * ratio b := by
  unfold ratio
  simp only [Nat.totient_mul h, Nat.cast_mul, mul_div_mul_comm]

lemma ratio_prime {p : ℕ} (h : Nat.Prime p) : ratio p = ((p : ℚ) - 1) / p := by
  unfold ratio
  rw [Nat.totient_prime h, Nat.cast_sub h.one_le, Nat.cast_one]

lemma bound_even {p k : ℕ} (hp : Nat.Prime p) (h2p : 2 < p)
    (hk : 0 < k) (hs : Squarefree k) (hpk : p ∣ k) (he : Even k) :
    ratio k ≤ ratio p * (1/2 : ℚ) := by
  obtain ⟨a, rfl⟩ := even_iff_two_dvd.mp he
  have hpa : p ∣ a := ((hp.dvd_mul).mp hpk).resolve_left (fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega)
  obtain ⟨b, rfl⟩ := hpa
  have hco := Nat.coprime_of_squarefree_mul hs
  have hs' := (Nat.squarefree_mul_iff.mp hs).2.2
  rw [ratio_mul hco, ratio_mul (Nat.coprime_of_squarefree_mul hs')]
  have hb : (0 : ℚ) < b := by exact_mod_cast (show 0 < b by by_contra! h; interval_cases b; simp at hk)
  have hr : ratio b ≤ 1 := (div_le_iff₀ hb).2 (by simpa using (show (b.totient : ℚ) ≤ b by exact_mod_cast Nat.totient_le b))
  have ht : (0 : ℚ) ≤ ratio p := by positivity
  have htwo : ratio 2 = 1/2 := by norm_num [ratio]
  rw [htwo]
  nlinarith [mul_nonneg ht (sub_nonneg.mpr hr)]

abbrev witness (p : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ Squarefree m ∧ (∀ q : ℕ, q.Prime → q ∣ m → q < p) ∧
    1/2 < ratio m ∧ ratio p * ratio m < 1/2

lemma prime_prod_data {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p) :
    let m := ∏ x ∈ s, x
    0 < m ∧ Squarefree m ∧ (∀ q : ℕ, q.Prime → q ∣ m → q ∈ s) ∧
      ratio m = ∏ q ∈ s, ((q : ℚ) - 1) / q := by
  dsimp only
  induction s using Finset.induction_on with
  | empty =>
    simp [ratio]
    exact fun _ h => h.ne_one
  | insert q s hq ih =>
    have hqp := hp q (Finset.mem_insert_self q s)
    obtain ⟨hm, hs, hf, hr⟩ := ih (fun p h => hp p (Finset.mem_insert_of_mem h))
    have hcp := hqp.coprime_iff_not_dvd.mpr (fun hd => hq (hf q hqp hd))
    rw [Finset.prod_insert hq, Finset.prod_insert hq, ratio_mul hcp, ratio_prime hqp, hr]
    refine ⟨Nat.mul_pos hqp.pos hm, Nat.squarefree_mul_iff.mpr ⟨hcp, hqp.squarefree, hs⟩, ?_, rfl⟩
    intro p hpp hpd
    rcases hpp.dvd_mul.mp hpd with hd | hd
    · have he := (Nat.dvd_prime hqp).mp hd
      exact Finset.mem_insert.mpr (Or.inl (he.resolve_left hpp.ne_one))
    · exact Finset.mem_insert_of_mem (hf p hpp hd)

lemma witness_of_set_range {p lo hi : ℕ} (hp : p.Prime) (hlo : lo ≤ p) (hhi : p ≤ hi)
    (s : Finset ℕ) (hs : ∀ q ∈ s, Nat.Prime q ∧ q < lo) (r : ℚ)
    (hr : (∏ q ∈ s, ((q : ℚ) - 1) / q) = r) (hr' : 1/2 < r)
    (hbound : ((hi : ℚ)-1)*r < hi/2) : witness p := by
  obtain ⟨hm, hsq, hfac, hRat⟩ := prime_prod_data (fun q hq => (hs q hq).1)
  rw [hr] at hRat
  refine ⟨_, hm, hsq, fun q hq hdiv => ((hs q (hfac q hq hdiv)).2.trans_le hlo), hRat ▸ hr', ?_⟩
  rw [hRat, ratio_prime hp, div_mul_eq_mul_div]
  apply (div_lt_iff₀ (by exact_mod_cast hp.pos)).2
  have hP : (p : ℚ) ≤ hi := by exact_mod_cast hhi
  nlinarith only [mul_nonneg (sub_nonneg.mpr hP) (show 0 ≤ r - 1/2 by linarith), hbound]

lemma witness_small {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (hbig : p ≤ 1048576) : witness p := by
  by_cases h1 : p ≤ 15
  · refine witness_of_set_range hp h7 h1 {3,5} (by intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num) (8/15) ?_ (by norm_num) (by norm_num)
    norm_num [Finset.prod_insert]
  by_cases h2 : p ≤ 17
  · refine witness_of_set_range hp (show 16 ≤ p by omega) h2 {3,7,11} ?_ (40/77) ?_ (by norm_num) (by norm_num)
    · intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
  by_cases h3 : p ≤ 255
  · refine witness_of_set_range hp (show 18 ≤ p by omega) h3 {3,5,17} ?_ (128/255) ?_ (by norm_num) (by norm_num)
    · intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
  by_cases h4 : p ≤ 257
  · refine witness_of_set_range hp (show 256 ≤ p by omega) h4 {3,5,19,97} ?_ ((2/3)*(4/5)*(18/19)*(96/97)) ?_ (by norm_num) (by norm_num)
    · intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
  by_cases h5 : p ≤ 65535
  · refine witness_of_set_range hp (show 258 ≤ p by omega) h5 {3,5,17,257} ?_ (32768/65535) ?_ (by norm_num) (by norm_num)
    · intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]
  · refine witness_of_set_range hp (show 65536 ≤ p by omega) hbig {3,5,17,263,9587} ?_
      ((2/3)*(4/5)*(16/17)*(262/263)*(9586/9587)) ?_ (by norm_num) (by norm_num)
    · intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.prod_insert]

lemma bigBinom {n : ℕ} (hn : 2 < n) :
    let P := 2*n
    let S := (Finset.Ioc n P).filter Nat.Prime
    n.centralBinom ≤ P ^ (P.sqrt + S.card) * 4^(P/3) := by
  intro P S
  let f := fun x : ℕ => x ^ n.centralBinom.factorization x
  have hP : 0 < P := by dsimp [P]; omega
  have hs : S ⊆ Finset.range (P+1) := by
    intro p hp
    have ha := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    exact Finset.mem_range.mpr (by omega)
  have ht : Finset.range (P/3+1) ⊆ Finset.range (P+1) \ S := by
    intro p hp
    have ha := Finset.mem_range.mp hp
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), fun hx => ?_⟩
    have hb := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1).1
    dsimp [P] at ha
    omega
  have ht' : (∏ x ∈ Finset.range (P+1) \ S, f x) = ∏ x ∈ Finset.range (P/3+1), f x := by
    symm
    apply Finset.prod_subset ht
    intro p hp hp'
    have hx := Finset.mem_sdiff.mp hp
    have hpP := Finset.mem_range.mp hx.1
    have hpp : P/3 < p := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hp'
    by_cases hprime : p.Prime
    · have hpn : p ≤ n := by
        by_contra! h
        exact hx.2 (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h, by omega⟩, hprime⟩)
      have hh : 2*n < 3*p := by dsimp [P] at hpp; omega
      simp [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hpn hh]
    · simp [f, Nat.factorization_eq_zero_of_not_prime _ hprime]
  have hS : ∏ x ∈ S, f x ≤ P^S.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.pow_factorization_choose_le hP)
  have hsmall : ∏ x ∈ Finset.range (P/3+1), f x ≤ P ^ P.sqrt * 4^(P/3) := by
    let T := (Finset.range (P/3+1)).filter Nat.Prime
    have ht : ∏ x ∈ T, f x = ∏ x ∈ Finset.range (P/3+1), f x := by
      refine Finset.prod_filter_of_ne (fun p _ h => ?_)
      contrapose h
      simp [f, Nat.factorization_eq_zero_of_not_prime _ h]
    rw [← ht, ← Finset.prod_filter_mul_prod_filter_not T (· ≤ P.sqrt)]
    apply mul_le_mul'
    · have hS : (T.filter (· ≤ P.sqrt)).card ≤ P.sqrt := by
        have hsub : T.filter (· ≤ P.sqrt) ⊆ Finset.Icc 1 P.sqrt := by
          intro p hp
          have hx := Finset.mem_filter.mp hp
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hx.1).2.one_le, hx.2⟩
        simpa using Finset.card_le_card hsub
      refine le_trans (Finset.prod_le_prod (g := fun _ => P) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.pow_factorization_choose_le hP)) ?_
      rw [Finset.prod_const]
      exact pow_right_mono₀ hP hS
    · refine le_trans (Finset.prod_le_prod (g := id) (fun _ _ => Nat.zero_le _) (fun p hp => ?_)) ?_
      · have hx := Finset.mem_filter.mp hp
        exact (pow_right_mono₀ (Finset.mem_filter.mp hx.1).2.one_le
          (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hx.2)))).trans (pow_one p).le
      · refine le_trans (Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) (fun _ _ => Nat.zero_le _) ?_) (primorial_le_four_pow _)
        exact fun p hp _ => (Finset.mem_filter.mp hp).2.one_le
  calc
    n.centralBinom = (∏ x ∈ Finset.range (P+1) \ S, f x) * ∏ x ∈ S, f x := by
      rw [Finset.prod_sdiff hs]
      exact n.prod_pow_factorization_centralBinom.symm
    _ ≤ (P ^ P.sqrt * 4^(P/3)) * P^S.card := mul_le_mul' (ht' ▸ hsmall) hS
    _ = _ := by rw [pow_add]; ac_rfl

lemma manyPrimes {n : ℕ} (hn : 2^20 ≤ 2*n) :
    8 * (2*n).sqrt < ((Finset.Ioc n (2*n)).filter Nat.Prime).card := by
  let P := 2*n
  let r := P.sqrt
  have hP : 2^20 ≤ P := hn
  have hr : 1024 ≤ r := by
    exact Nat.le_sqrt.mpr (by norm_num; omega)
  have hrr : r*r ≤ P := by simpa [r, pow_two] using Nat.sqrt_le' P
  have hrr' : P < (r+1)*(r+1) := by simpa [r, pow_two] using Nat.lt_succ_sqrt' P
  have hlog2 : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hrR : (1024 : ℝ) ≤ r := by exact_mod_cast hr
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hlog : Real.log (P : ℝ) ≤ (r : ℝ) / 32 * Real.log 2 := by
    have h1 : Real.log (P : ℝ) ≤ Real.log (((r : ℝ)+1)^2) :=
      Real.log_le_log hPpos (by exact_mod_cast (show P ≤ (r+1)^2 by simpa [pow_two] using hrr'.le))
    have h2 := Real.log_le_sub_one_of_pos (show 0 < ((r : ℝ)+1)/1024 by positivity)
    rw [Real.log_div (by positivity) (by norm_num), show (1024 : ℝ) = 2^10 by norm_num, Real.log_pow] at h2
    rw [Real.log_pow] at h1
    have hh := mul_nonneg (show 0 ≤ (r : ℝ) - 1024 by linarith) (show 0 ≤ Real.log 2 - 1/2 by linarith)
    norm_num at h1 h2
    nlinarith only [h1, h2, hh, hrR, hlog2]
  by_contra! hs
  change _ ≤ 8 * r at hs
  have hn' : 4 ≤ n := by dsimp [P] at hP; omega
  have hb := bigBinom (show 2 < n by omega)
  change n.centralBinom ≤ P ^ (r + _) * 4^(P/3) at hb
  have hb' : n.centralBinom ≤ P ^ (9*r) * 4^(P/3) := by
    apply hb.trans
    gcongr
    · omega
    · omega
  have hlt := Nat.four_pow_lt_mul_centralBinom n hn'
  have hlt' : 4^n < P^(9*r+1) * 4^(P/3) := by
    calc
      4^n < n * n.centralBinom := hlt
      _ ≤ P * (P^(9*r) * 4^(P/3)) := mul_le_mul' (by dsimp [P]; omega) hb'
      _ = _ := by rw [pow_succ]; ac_rfl
  have hrhs : (0 : ℝ) < (4 : ℝ)^n := by positivity
  have hl : Real.log ((4 : ℝ)^n) < Real.log ((P : ℝ)^(9*r+1) * (4 : ℝ)^(P/3)) :=
    Real.log_lt_log hrhs (by exact_mod_cast hlt')
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    show (4 : ℝ) = 2^2 by norm_num, Real.log_pow] at hl
  have hdiv : ((P/3 : ℕ) : ℝ) ≤ (P : ℝ)/3 := by
    apply (le_div_iff₀ (by norm_num)).2
    exact_mod_cast (Nat.div_mul_le_self P 3)
  have hnr : (P : ℝ) = 2 * (n : ℝ) := by simp [P]
  have hsq : (r : ℝ)*(r : ℝ) ≤ P := by exact_mod_cast hrr
  have he : ((9*r+1 : ℕ) : ℝ) * ((r : ℝ)/32) ≤ (P : ℝ)/3 := by
    push_cast
    nlinarith
  have hb1 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ ((9*r+1 : ℕ) : ℝ) by positivity)
  have hb2 := mul_le_mul_of_nonneg_right he (show 0 ≤ Real.log 2 by linarith)
  have hb3 := mul_le_mul_of_nonneg_right hdiv (show 0 ≤ (2 : ℝ)*Real.log 2 by linarith)
  rw [← mul_assoc] at hb1
  rw [hnr] at hb2 hb3
  norm_num at hl hb1 hb2
  linarith only [hl,hb1,hb2,hb3]

noncomputable abbrev wght (q : ℕ) : ℝ := Real.log ((q : ℝ) / ((q : ℝ) - 1))

lemma wght_pos {q : ℕ} (hq : 2 ≤ q) : 0 < wght q := by
  have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
  exact Real.log_pos ((lt_div_iff₀ (by linarith)).2 (by linarith))

lemma wght_le {q : ℕ} (hq : 2 ≤ q) : wght q ≤ 1 / ((q : ℝ) - 1) := by
  have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h' : 0 < (q : ℝ) - 1 := by linarith
  have hh := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < (q : ℝ)) h')
  have he : (q : ℝ) / ((q : ℝ) - 1) - 1 = 1 / ((q : ℝ) - 1) := by field_simp; ring
  exact hh.trans_eq he

lemma wght_step {a b : ℕ} (ha : 2 ≤ a) (hab : b < 2*a) (hb : a ≤ b) :
    wght a ≤ 2 * wght b := by
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (a:ℝ) ≤ b := by exact_mod_cast hb
  have hab' : (b:ℝ) + 1 ≤ 2 * (a:ℝ) := by exact_mod_cast (show b+1 ≤ 2*a by omega)
  have hapos : 0 < (a:ℝ)-1 := by linarith
  have hbpos : 0 < (b:ℝ)-1 := by linarith
  have hh : (a:ℝ)/((a:ℝ)-1) ≤ ((b:ℝ)/((b:ℝ)-1))^2 := by
    rw [div_pow, div_le_div_iff₀ hapos (sq_pos_of_pos hbpos)]
    have h := mul_nonneg (show 0 ≤ (b:ℝ)-1/2 by linarith) (show 0 ≤ 2*(a:ℝ)-(b:ℝ)-1 by linarith)
    nlinarith only [h, hbpos]
  have hh' := Real.log_le_log (div_pos (by linarith : 0 < (a:ℝ)) hapos) hh
  rwa [Real.log_pow, Nat.cast_two] at hh'

lemma wght_diff {p a b : ℕ} (hp : 7 ≤ p) (ha : p < 2*a) (hab : a < b) (hb : b ≤ p) :
    ((b : ℝ) - a) / (p : ℝ)^2 ≤ wght a - wght b ∧ wght a - wght b < wght p := by
  have hp' : (7:ℝ) ≤ p := by exact_mod_cast hp
  have ha' : (p:ℝ)+1 ≤ 2*(a:ℝ) := by exact_mod_cast (show p+1 ≤ 2*a by omega)
  have hab' : (a:ℝ) < b := by exact_mod_cast hab
  have hb' : (b:ℝ) ≤ p := by exact_mod_cast hb
  have hapos : 0 < (a:ℝ)-1 := by linarith
  have hbpos : 0 < (b:ℝ)-1 := by linarith
  have hppos : 0 < (p:ℝ)-1 := by linarith
  have hA : 0 < (a:ℝ)*((b:ℝ)-1) := mul_pos (by linarith) hbpos
  have hB : 0 < (b:ℝ)*((a:ℝ)-1) := mul_pos (by linarith) hapos
  have he : wght a - wght b = Real.log ((a:ℝ)*((b:ℝ)-1) / ((b:ℝ)*((a:ℝ)-1))) := by
    unfold wght
    rw [← Real.log_div (div_pos (by linarith : 0 < (a:ℝ)) hapos).ne'
      (div_pos (by linarith : 0 < (b:ℝ)) hbpos).ne']
    congr 1
    field_simp [hapos.ne', hbpos.ne', show (b:ℝ) ≠ 0 by linarith]
  rw [he]
  constructor
  · have hlog' := Real.one_sub_inv_le_log_of_pos (div_pos hA hB)
    rw [inv_div] at hlog'
    refine le_trans ?_ hlog'
    have he' : 1 - ((b:ℝ)*((a:ℝ)-1)) / ((a:ℝ)*((b:ℝ)-1)) =
       ((b:ℝ)-a)/((a:ℝ)*((b:ℝ)-1)) := by
      apply (eq_div_iff hA.ne').2
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hA.ne']
      ring
    rw [he']
    gcongr
    calc
      (a:ℝ)*((b:ℝ)-1) ≤ (p:ℝ)*(p:ℝ) := mul_le_mul (by linarith) (by linarith) hbpos.le (by linarith)
      _ = (p:ℝ)^2 := by ring
  · apply Real.log_lt_log (div_pos hA hB)
    have h1 : (a:ℝ)/((a:ℝ)-1) ≤ ((p:ℝ)+1)/((p:ℝ)-1) := by
      rw [div_le_div_iff₀ hapos hppos]
      nlinarith only [ha']
    have h2 : ((b:ℝ)-1)/(b:ℝ) ≤ ((p:ℝ)-1)/(p:ℝ) := by
      rw [div_le_div_iff₀ (by linarith : 0 < (b:ℝ)) (by linarith : 0 < (p:ℝ))]
      nlinarith only [hb']
    calc
      _ = ((a:ℝ)/((a:ℝ)-1))*(((b:ℝ)-1)/(b:ℝ)) := by rw [div_mul_div_comm]; ring_nf
      _ ≤ (((p:ℝ)+1)/((p:ℝ)-1))*(((p:ℝ)-1)/(p:ℝ)) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = ((p:ℝ)+1)/(p:ℝ) := by field_simp
      _ < (p:ℝ)/((p:ℝ)-1) := by
        rw [div_lt_div_iff₀ (by linarith : 0 < (p:ℝ)) hppos]
        nlinarith

abbrev Has (s : Finset ℕ) (z : ℝ) : Prop :=
  ∃ t : Finset ℕ, t ⊆ s ∧ ∑ q ∈ t, wght q = z

abbrev Mesh (s : Finset ℕ) (ε a b : ℝ) : Prop :=
  Has s a ∧ a ≤ b ∧ ∀ x, a < x → x ≤ b → ∃ z, Has s z ∧ x-ε < z ∧ z < x

lemma has_mono {s t : Finset ℕ} {z : ℝ} (h : s ⊆ t) (hz : Has s z) : Has t z := by
  obtain ⟨u, hu, hz⟩ := hz
  exact ⟨u, hu.trans h, hz⟩

lemma has_add {s t : Finset ℕ} {q : ℕ} {z : ℝ} (h : s ⊆ t) (hq : q ∈ t)
    (hqs : q ∉ s) (hz : Has s z) : Has t (z+wght q) := by
  obtain ⟨u, hu, hz⟩ := hz
  exact ⟨insert q u, Finset.insert_subset_iff.mpr ⟨hq, hu.trans h⟩, by
    rw [Finset.sum_insert (fun hh => hqs (hu hh)), hz, add_comm]⟩

lemma mesh_two {s t : Finset ℕ} {ε a b c d : ℝ} (h : Mesh s ε a b) (hcd : c ≤ d)
    (hc : ∀ z, Has s z → Has t (z+c)) (hd : ∀ z, Has s z → Has t (z+d))
    (hg : d-c ≤ b-a ∨ d-c < ε) : Mesh t ε (a+c) (b+d) := by
  refine ⟨hc a h.1, by linarith [h.2.1], ?_⟩
  intro x hx hy
  by_cases hx' : x ≤ b+c
  · obtain ⟨z, hz, hzl, hzu⟩ := h.2.2 (x-c) (by linarith) (by linarith)
    exact ⟨z+c, hc z hz, by linarith, by linarith⟩
  by_cases hx'' : a+d < x
  · obtain ⟨z, hz, hzl, hzu⟩ := h.2.2 (x-d) (by linarith) (by linarith)
    exact ⟨z+d, hd z hz, by linarith, by linarith⟩
  exact ⟨a+c, hc a h.1, by rcases hg with hg | hg <;> linarith, hx⟩

lemma mesh_insert {s : Finset ℕ} {ε a b : ℝ} {q : ℕ} (h : Mesh s ε a b)
    (hq : q ∉ s) (hpos : 0 ≤ wght q) (hspan : wght q ≤ b-a) :
    Mesh (insert q s) ε a (b+wght q) := by
  simpa only [add_zero] using mesh_two h hpos
    (fun z hz => by simpa only [add_zero] using has_mono (Finset.subset_insert q s) hz)
    (fun z hz => has_add (Finset.subset_insert q s) (Finset.mem_insert_self q s) hq hz)
    (Or.inl (by linarith) : wght q - 0 ≤ b-a ∨ wght q - 0 < ε)

lemma mesh_seed {p : ℕ} (hp : 7 ≤ p) (d j : ℕ) (s : Finset ℕ)
    (hs : ∀ x ∈ s, p < 2*x ∧ x < p) (hcnt : d+2*j ≤ s.card) :
    ∃ a b, Mesh s (wght p) a b ∧ a ≤ (j : ℝ)*(3/p) ∧ (j : ℝ)*d/(p : ℝ)^2 ≤ b-a := by
  induction j generalizing s with
  | zero =>
    refine ⟨0, 0, ⟨⟨∅, Finset.empty_subset _, by simp⟩, le_rfl, ?_⟩, by simp, by simp⟩
    intro x hx hxx
    exact (hx.not_ge hxx).elim
  | succ j ih =>
    have hn : s.Nonempty := Finset.card_pos.mp (by omega)
    let u := s.min' hn
    let v := s.max' hn
    have hu : u ∈ s := s.min'_mem hn
    have hv : v ∈ s := s.max'_mem hn
    have hcard : s.card ≤ v+1-u := by
      have hsub : s ⊆ Finset.Icc u v := fun x hx =>
        Finset.mem_Icc.mpr ⟨s.min'_le x hx, s.le_max' x hx⟩
      simpa using Finset.card_le_card hsub
    have huv : u < v := by omega
    let t := (s.erase u).erase v
    have htu : u ∉ t := fun h => (Finset.notMem_erase u s) (Finset.mem_of_mem_erase h)
    have htv : v ∉ t := Finset.notMem_erase v _
    have hts : t ⊆ s := (Finset.erase_subset v _).trans (Finset.erase_subset u _)
    have htcard : t.card = s.card - 2 := by
      dsimp [t]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by omega, hv⟩), Finset.card_erase_of_mem hu]
      omega
    obtain ⟨a,b,hab,hal,hbl⟩ := ih t (fun x hx => hs x (hts hx)) (by omega)
    obtain ⟨hlo,hhi⟩ := wght_diff hp (hs u hu).1 huv (hs v hv).2.le
    have hd : (d : ℝ) ≤ (v:ℝ)-u := by
      apply le_sub_iff_add_le.mpr
      exact_mod_cast (show d+u ≤ v by omega)
    have hδ : (d : ℝ)/(p : ℝ)^2 ≤ wght u-wght v :=
      (div_le_div_of_nonneg_right hd (by positivity)).trans hlo
    have hmesh := mesh_two hab (show wght v ≤ wght u by
      have h0 : (0:ℝ) ≤ (d : ℝ)/(p : ℝ)^2 := by positivity
      linarith only [h0,hδ]) (fun _ => has_add hts hv htv) (fun _ => has_add hts hu htu) (Or.inr hhi)
    have hwp : wght v ≤ 3 / (p : ℝ) := by
      have hvp : p < 2*v := (hs v hv).1
      have hc : (p : ℝ)+1 ≤ 2*(v : ℝ) := by exact_mod_cast (show p+1 ≤ 2*v by omega)
      have hpr : (7 : ℝ) ≤ p := by exact_mod_cast hp
      apply (wght_le (show 2 ≤ v by omega)).trans
      rw [div_le_div_iff₀ (by linarith : 0 < (v:ℝ)-1) (by linarith : 0 < (p:ℝ))]
      linarith
    refine ⟨a+wght v, b+wght u, hmesh, ?_, ?_⟩
    · push_cast
      linarith only [hal, hwp]
    · push_cast
      rw [add_mul, add_div, one_mul]
      linarith only [hbl, hδ]

lemma prime_down {q : ℕ} (hq : q.Prime) (h7 : 7 < q) :
    ∃ t : ℕ, t.Prime ∧ 7 ≤ t ∧ t < q ∧ q < 2*t := by
  by_cases h : q < 14
  · exact ⟨7, by norm_num, le_rfl, h7, h⟩
  have ho : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  obtain ⟨t, ht, h1, h2⟩ := Nat.bertrand (q/2) (by omega)
  exact ⟨t, ht, by omega, by omega, by omega⟩

lemma mesh_descend {p : ℕ} {ε a : ℝ} (q : ℕ) (s : Finset ℕ) (b : ℝ)
    (hq : q.Prime) (h7 : 7 ≤ q) (hqp : q < p)
    (hs : ∀ r ∈ s, r.Prime ∧ q < r ∧ r < p)
    (hm : Mesh s ε a b) (hspan : wght q ≤ b-a) :
    ∃ t c, (∀ r ∈ t, r.Prime ∧ r < p) ∧ Mesh t ε a c ∧ b+wght 7+wght 5+wght 3 ≤ c := by
  induction q using Nat.strong_induction_on generalizing s b with
  | h q ih =>
    have hp0 := wght_pos (show 2 ≤ q by omega)
    have hm' := mesh_insert hm (fun h => (lt_irrefl q) (hs q h).2.1) hp0.le hspan
    have hs' : ∀ r ∈ insert q s, r.Prime ∧ q ≤ r ∧ r < p := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact ⟨hq, le_rfl, hqp⟩
      · exact ⟨(hs r hr).1, (hs r hr).2.1.le, (hs r hr).2.2⟩
    by_cases he : q = 7
    · subst q
      have h5n : 5 ∉ insert 7 s := fun h => by have := (hs' 5 h).2.1; omega
      have h5 := wght_pos (by decide : 2 ≤ 5)
      have h3 := wght_pos (by decide : 2 ≤ 3)
      have h57 := wght_step (by decide : 2 ≤ 5) (by decide : 7 < 2*5) (by decide : 5 ≤ 7)
      have h35 := wght_step (by decide : 2 ≤ 3) (by decide : 5 < 2*3) (by decide : 3 ≤ 5)
      have h5span : wght 5 ≤ b+wght 7-a := by linarith only [hspan,h57]
      have hm5 := mesh_insert hm' h5n h5.le h5span
      have h3n : 3 ∉ insert 5 (insert 7 s) := by
        intro h
        rcases Finset.mem_insert.mp h with h | h
        · omega
        · have := (hs' 3 h).2.1; omega
      refine ⟨_, b+wght 7+wght 5+wght 3, ?_, mesh_insert hm5 h3n h3.le (by linarith only [h5span,h35]), le_rfl⟩
      intro r hr
      simp only [Finset.mem_insert] at hr
      rcases hr with rfl | rfl | rfl | hr
      · exact ⟨by norm_num, by omega⟩
      · exact ⟨by norm_num, by omega⟩
      · exact ⟨hq,hqp⟩
      · exact ⟨(hs r hr).1,(hs r hr).2.2⟩
    · obtain ⟨u, hup, hu7, huq, hqu⟩ := prime_down hq (by omega)
      have hstep := wght_step (by omega : 2 ≤ u) hqu huq.le
      obtain ⟨t,c,ht,hmc,hc⟩ := ih u huq (insert q s) (b+wght q) hup hu7 (huq.trans hqp)
        (fun r hr => ⟨(hs' r hr).1, huq.trans_le (hs' r hr).2.1, (hs' r hr).2.2⟩) hm'
        (by linarith only [hstep,hspan])
      exact ⟨t,c,ht,hmc,by linarith only [hc,hp0]⟩

lemma sevenFiveThree : Real.log 2 < wght 7 + wght 5 + wght 3 := by
  simp only [wght,Nat.cast_ofNat, show (7:ℝ)-1=6 by norm_num,
    show (5:ℝ)-1=4 by norm_num, show (3:ℝ)-1=2 by norm_num]
  rw [← Real.log_mul (by norm_num : (7/6 : ℝ) ≠ 0) (by norm_num : (5/4 : ℝ) ≠ 0),
    ← Real.log_mul (by norm_num : ((7/6)*(5/4) : ℝ) ≠ 0) (by norm_num : (3/2 : ℝ) ≠ 0)]
  exact Real.log_lt_log (by norm_num) (by norm_num)

lemma large_mesh {p : ℕ} (hp : p.Prime) (hbig : 1048576 < p) :
    ∃ t : Finset ℕ, (∀ r ∈ t, r.Prime ∧ r < p) ∧
      Real.log 2-wght p < ∑ q ∈ t, wght q ∧ (∑ q ∈ t, wght q) < Real.log 2 := by
  have ho : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  let n := p/2
  let P := 2*n
  let r := P.sqrt
  let s := (Finset.Ioc n P).filter Nat.Prime
  have hP : P+1 = p := by dsimp [P,n]; omega
  have hr : 1024 ≤ r := by apply Nat.le_sqrt.mpr; norm_num; omega
  have hcnt : 8*r < s.card := manyPrimes (show 2^20 ≤ P by norm_num; omega)
  have hs : ∀ x ∈ s, x.Prime ∧ p < 2*x ∧ x < p := by
    intro x hx
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1
    exact ⟨(Finset.mem_filter.mp hx).2, by dsimp [P,n] at *; omega, by omega⟩
  obtain ⟨a,b,hm,ha,hb⟩ := mesh_seed (show 7 ≤ p by omega) (4*r) (2*r) s
    (fun x hx => (hs x hx).2) (by omega)
  obtain ⟨q,hqp,hql,hqu⟩ := Nat.bertrand (p/4) (by omega)
  have hpR : (1048576:ℝ) < p := by exact_mod_cast hbig
  have hrR : (1024:ℝ) ≤ r := by exact_mod_cast hr
  have hqr : (p:ℝ) ≤ 4*(q:ℝ) := by exact_mod_cast (show p ≤ 4*q by omega)
  have hqR : (2:ℝ) ≤ q := by exact_mod_cast hqp.two_le
  have hr2 : (r:ℝ)^2 ≤ p := by exact_mod_cast (show r^2 ≤ p from (Nat.sqrt_le' P).trans (by omega))
  have hr2' : (p:ℝ) ≤ ((r:ℝ)+1)^2 := by exact_mod_cast (show p ≤ (r+1)^2 from by
    have h : P < (r+1)^2 := Nat.lt_succ_sqrt' P
    omega)
  have hh : 5*(p:ℝ) ≤ 8*(r:ℝ)^2 := by
    nlinarith only [hr2', hrR, sq_nonneg ((r:ℝ)-1024)]
  have hqle : wght q ≤ 5/(p:ℝ) := by
    apply (wght_le hqp.two_le).trans
    rw [div_le_div_iff₀ (by linarith : 0 < (q:ℝ)-1) (by linarith : 0 < (p:ℝ))]
    linarith only [hpR,hqr]
  have hspan : wght q ≤ b-a := by
    apply hqle.trans
    apply le_trans _ hb
    push_cast
    have he : 5/(p:ℝ) = (5*(p:ℝ))/(p:ℝ)^2 := by field_simp
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith only [hh]) (by positivity)
  have halo : a < Real.log 2 := by
    apply ha.trans_lt
    have hrr : 12*(r:ℝ) < (p:ℝ) := by nlinarith only [hrR,hr2,sq_nonneg ((r:ℝ)-1024)]
    apply lt_trans _ (show (1/2:ℝ) < Real.log 2 by linarith [Real.log_two_gt_d9])
    push_cast
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith : 0 < (p:ℝ))]
    linarith only [hrr]
  obtain ⟨u,c,hu,hmesh,hc⟩ := mesh_descend q s b hqp (by omega) (by omega)
    (fun x hx => ⟨(hs x hx).1, by have := (hs x hx).2.1; omega, (hs x hx).2.2⟩) hm hspan
  have ha0 : 0 ≤ a := by
    obtain ⟨t,ht,he⟩ := hm.1
    rw [←he]
    apply Finset.sum_nonneg
    exact fun x hx => (wght_pos (hs x (ht hx)).1.two_le).le
  have hb0 : 0 ≤ b := ha0.trans hm.2.1
  obtain ⟨z,⟨t,ht,he⟩,hl,hh⟩ := hmesh.2.2 (Real.log 2) halo (by linarith only [hc,hb0,sevenFiveThree])
  exact ⟨t,fun x hx => hu x (ht hx),he ▸ hl,he ▸ hh⟩

lemma wght_ratio {q : ℕ} (hq : q.Prime) : wght q = -Real.log ((ratio q : ℚ) : ℝ) := by
  rw [ratio_prime hq]
  push_cast
  unfold wght
  rw [← inv_div, Real.log_inv]

lemma witness_from_logs {p : ℕ} (hp : p.Prime) {s : Finset ℕ} (hs : ∀ x ∈ s, x.Prime ∧ x < p)
    {m : ℕ} (hm : 0 < m) (hRat : ratio m = ∏ q ∈ s, ((q : ℚ) - 1) / q)
    (hl : Real.log 2-wght p < ∑ q ∈ s, wght q) (hu : (∑ q ∈ s, wght q) < Real.log 2) :
    1/2 < ratio m ∧ ratio p * ratio m < 1/2 := by
  have hpos : (0:ℚ) < ratio m := by positivity
  have hposR : (0:ℝ) < (ratio m : ℝ) := by exact_mod_cast hpos
  have hpN := hp.pos
  have hpR : (0:ℝ) < (ratio p : ℝ) := by exact_mod_cast (show (0:ℚ) < ratio p by positivity)
  have hsum : (∑ q ∈ s, wght q) = -Real.log (ratio m : ℝ) := by
    rw [hRat]
    push_cast
    rw [Real.log_prod (by
      intro q hq
      have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (hs q hq).1.two_le
      exact (div_pos (by linarith : 0 < (q:ℝ)-1) (by linarith : 0 < (q:ℝ))).ne')]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    simpa only [ratio_prime (hs q hq).1, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, Rat.cast_one] using
      wght_ratio (hs q hq).1
  rw [hsum, wght_ratio hp] at hl
  rw [hsum] at hu
  have hhalf : Real.log (1/2:ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hcast : ((1/2:ℚ):ℝ) = (1/2:ℝ) := by norm_num
  constructor
  · have hh : Real.log (1/2:ℝ) < Real.log (ratio m : ℝ) := by linarith only [hhalf,hu]
    apply (Rat.cast_lt (K := ℝ)).mp
    rw [hcast]
    exact (Real.log_lt_log_iff (by norm_num) hposR).mp hh
  · have hh : Real.log ((ratio p : ℝ)*(ratio m : ℝ)) < Real.log (1/2:ℝ) := by
      rw [Real.log_mul hpR.ne' hposR.ne', hhalf]
      linarith only [hl]
    apply (Rat.cast_lt (K := ℝ)).mp
    rw [Rat.cast_mul, hcast]
    exact (Real.log_lt_log_iff (mul_pos hpR hposR) (by norm_num)).mp hh

lemma witness_large {p : ℕ} (hp : p.Prime) (hbig : 1048576 < p) : witness p := by
  obtain ⟨t,ht,hl,hu⟩ := large_mesh hp hbig
  obtain ⟨hm,hs,hfac,hrat⟩ := prime_prod_data (fun q hq => (ht q hq).1)
  obtain ⟨hr,hr'⟩ := witness_from_logs hp ht hm hrat hl hu
  exact ⟨_, hm, hs, fun q hq hd => (ht q (hfac q hq hd)).2, hr, hr'⟩

end OMA.S_oeis_a325237

open OMA.S_oeis_a325237

theorem OMA.solution : type_of% @OMA.S_oeis_a325237.main := by
  intro n k hn hk hmin
  let p := Nat.nth Nat.Prime (n - 1)
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  have h7 := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (show 3 ≤ n - 1 by omega)
  rw [Nat.nth_prime_three_eq_seven] at h7
  change 7 ≤ p at h7
  obtain ⟨hksq, hpk, _, _⟩ := hk
  have hkpos : 0 < k := Nat.pos_of_ne_zero hksq.ne_zero
  obtain ⟨m, hm, hs, hb, hr, hr'⟩ : witness p := by
    by_cases hh : p ≤ 1048576
    · exact witness_small hp h7 hh
    · exact witness_large hp (lt_of_not_ge hh)
  have hcp : p.Coprime m := hp.coprime_iff_not_dvd.mpr (fun h => (lt_irrefl p) (hb p hp h))
  have hpr : (0 : ℚ) < ratio p := by have := hp.pos; positivity
  have ht : Cand n (p*m) := by
    refine ⟨Nat.squarefree_mul_iff.mpr ⟨hcp, hp.squarefree, hs⟩, dvd_mul_right p m, ?_, ?_⟩
    · intro q hq hd
      rcases hq.dvd_mul.mp hd with hd | hd
      · exact Nat.le_of_dvd hp.pos hd
      · exact (hb q hq hd).le
    · change 0 < 1/2 - ratio (p*m)
      rw [ratio_mul hcp]
      linarith
  rcases Nat.even_or_odd k with he | ho
  · exfalso
    have hh := mul_lt_mul_of_pos_left hr hpr
    have hke := bound_even hp (by omega) hkpos hksq hpk he
    have hmin' := hmin (p*m) ht
    change 1/2 - ratio k ≤ 1/2 - ratio (p*m) at hmin'
    rw [ratio_mul hcp] at hmin'
    linarith
  · exact ho
