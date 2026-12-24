import FormalConjectures.ErdosProblems.«1100»

open scoped ArithmeticFunction.omega
open Finset

namespace E1100S

lemma omega_eq_card (n : ℕ) : ω n = n.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]; rfl

lemma divisor_sum_le (n : ℕ) (hn : Squarefree n) (x : ℝ) (hx : 0 ≤ x) :
    ∑ d ∈ n.divisors, x ^ (ω d) ≤ (x + 1) ^ (ω n) := by
  classical
  have hinj : Set.InjOn Nat.primeFactors (n.divisors : Set ℕ) := fun a ha b hb hab => by
    rw [← Nat.prod_primeFactors_of_squarefree (hn.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha)),
      ← Nat.prod_primeFactors_of_squarefree (hn.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb)), hab]
  calc ∑ d ∈ n.divisors, x ^ (ω d) = ∑ t ∈ n.divisors.image Nat.primeFactors, x ^ t.card := by
        rw [sum_image hinj]; exact sum_congr rfl fun d _ => by rw [omega_eq_card]
    _ ≤ ∑ t ∈ n.primeFactors.powerset, x ^ t.card := sum_le_sum_of_subset_of_nonneg
        (fun t ht => by obtain ⟨d, hd, rfl⟩ := mem_image.1 ht; exact mem_powerset.2 (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hn.ne_zero))
        fun _ _ _ => pow_nonneg hx _
    _ = (x + 1) ^ (ω n) := by rw [omega_eq_card, ← sum_pow_mul_eq_add_pow x 1 n.primeFactors]; simp

lemma sum_comp_le {ι : Type*} (S : Finset ι) (f : ι → ℕ) (T : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ d, 0 ≤ w d) (hmaps : ∀ i ∈ S, f i ∈ T) (hinj : Set.InjOn f S) :
    ∑ i ∈ S, w (f i) ≤ ∑ d ∈ T, w d := by
  classical
  rw [← sum_image hinj]
  exact sum_le_sum_of_subset_of_nonneg (fun d hd => by obtain ⟨i, hi, rfl⟩ := mem_image.1 hd; exact hmaps i hi) fun d _ _ => hw d

lemma tauPerp_le (n : ℕ) (hn : Squarefree n) (y : ℝ) (hy1 : 1 ≤ y) (hy3 : y ^ 3 = 2) :
    (Erdos1100.tauPerp n : ℝ) ≤ 2 * (y ^ (ω n) * (3 / 2 : ℝ) ^ (ω n)) + (3 : ℝ) ^ (ω n) / y ^ (2 * ω n) := by
  classical
  set k := ω n
  have hy0 : 0 < y := by linarith
  have hn0 : n ≠ 0 := hn.ne_zero; have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  have hf : (Set.ofPred (· ∣ n)).Finite := (Set.finite_Iic n).subset fun d hd => Nat.le_of_dvd hnpos hd
  have hcard : hf.toFinset.card = n.divisors.card := by congr 1; ext d; simp [hn0]
  set S := univ.filter fun i : Fin (n.divisors.card - 1) => Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) ((i : ℕ) + 1))
  have hdvd (i : ℕ) (hi : i < n.divisors.card) : Nat.nth (· ∣ n) i ∣ n := Nat.nth_mem_of_lt_card hf (hcard ▸ hi)
  have hmono (i j : ℕ) (hij : i < j) (hj : j < n.divisors.card) : Nat.nth (· ∣ n) i < Nat.nth (· ∣ n) j :=
    Nat.nth_lt_nth_of_lt_card hf hij (hcard ▸ hj)
  set w1 : ℕ → ℝ := fun d => y ^ k * (1 / 2 : ℝ) ^ (ω d); set w3 : ℕ → ℝ := fun d => (2 : ℝ) ^ (ω d) / y ^ (2 * k)
  have hsum1 : ∑ d ∈ n.divisors, w1 d ≤ y ^ k * (3 / 2 : ℝ) ^ k := by
    rw [← mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := divisor_sum_le n hn (1 / 2 : ℝ) (by norm_num); norm_num at this ⊢; exact this
  have hsum3 : ∑ d ∈ n.divisors, w3 d ≤ (3 : ℝ) ^ k / y ^ (2 * k) := by
    rw [← sum_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := divisor_sum_le n hn 2 (by norm_num); norm_num at this ⊢; exact this
  have hT1 : ∑ i ∈ S, w1 (Nat.nth (· ∣ n) (i : ℕ)) ≤ ∑ d ∈ n.divisors, w1 d :=
    sum_comp_le S (fun i => Nat.nth (· ∣ n) (i : ℕ)) n.divisors w1 (fun _ => by positivity)
      (fun i _ => Nat.mem_divisors.2 ⟨hdvd i (by omega), hn0⟩)
      fun i _ j _ hij => Fin.ext (Nat.nth_injOn hf (by rw [Set.mem_Iio, hcard]; omega) (by rw [Set.mem_Iio, hcard]; omega) hij)
  have hT2 : ∑ i ∈ S, w1 (Nat.nth (· ∣ n) ((i : ℕ) + 1)) ≤ ∑ d ∈ n.divisors, w1 d :=
    sum_comp_le S (fun i => Nat.nth (· ∣ n) ((i : ℕ) + 1)) n.divisors w1 (fun _ => by positivity)
      (fun i _ => Nat.mem_divisors.2 ⟨hdvd _ (by omega), hn0⟩)
      fun i _ j _ hij => Fin.ext (by simpa using Nat.nth_injOn hf (by rw [Set.mem_Iio, hcard]; omega) (by rw [Set.mem_Iio, hcard]; omega) hij)
  have hT3 : ∑ i ∈ S, w3 (Nat.nth (· ∣ n) (i : ℕ) * Nat.nth (· ∣ n) ((i : ℕ) + 1)) ≤ ∑ d ∈ n.divisors, w3 d :=
    sum_comp_le S (fun i => Nat.nth (· ∣ n) (i : ℕ) * Nat.nth (· ∣ n) ((i : ℕ) + 1)) n.divisors w3 (fun _ => by positivity)
      (fun i hi => Nat.mem_divisors.2 ⟨(mem_filter.1 hi).2.mul_dvd_of_dvd_of_dvd (hdvd _ (by omega)) (hdvd _ (by omega)), hn0⟩)
      (StrictMonoOn.injOn fun i _ j _ hij => mul_lt_mul'' (hmono _ _ hij (by omega)) (hmono _ _ (by omega) (by omega)) (Nat.zero_le _) (Nat.zero_le _))
  have hpt : ∀ i ∈ S, (1 : ℝ) ≤ w1 (Nat.nth (· ∣ n) (i : ℕ)) + w1 (Nat.nth (· ∣ n) ((i : ℕ) + 1)) +
      w3 (Nat.nth (· ∣ n) (i : ℕ) * Nat.nth (· ∣ n) ((i : ℕ) + 1)) := fun i hi => by
    dsimp [w1, w3]; rw [ArithmeticFunction.cardDistinctFactors_mul (mem_filter.1 hi).2]
    set a := ω (Nat.nth (· ∣ n) (i : ℕ)); set b := ω (Nat.nth (· ∣ n) ((i : ℕ) + 1))
    have key (m : ℕ) (hm : 3 * m ≤ k) : 1 ≤ y ^ k * (1 / 2 : ℝ) ^ m := by
      have h1 : (2 : ℝ) ^ m ≤ y ^ k := by rw [← hy3, ← pow_mul]; exact pow_le_pow_right₀ hy1 hm
      calc (1 : ℝ) = (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m := by rw [← mul_pow]; norm_num
        _ ≤ y ^ k * (1 / 2 : ℝ) ^ m := mul_le_mul_of_nonneg_right h1 (by positivity)
    have hA : 0 ≤ y ^ k * (1 / 2 : ℝ) ^ a := by positivity
    have hB : 0 ≤ y ^ k * (1 / 2 : ℝ) ^ b := by positivity
    have hC : 0 ≤ (2 : ℝ) ^ (a + b) / y ^ (2 * k) := by positivity
    by_cases ha : 3 * a ≤ k
    · linarith [key a ha]
    by_cases hb : 3 * b ≤ k
    · linarith [key b hb]
    have h1 : y ^ (2 * k) ≤ (2 : ℝ) ^ (a + b) := (pow_le_pow_right₀ hy1 (by omega : 2 * k ≤ 3 * (a + b))).trans_eq (by rw [pow_mul, hy3])
    have h2 : 1 ≤ (2 : ℝ) ^ (a + b) / y ^ (2 * k) := (le_div_iff₀ (by positivity)).2 (by linarith)
    linarith
  change (S.card : ℝ) ≤ _
  calc (S.card : ℝ) = ∑ _i ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ S, (w1 (Nat.nth (· ∣ n) (i : ℕ)) + w1 (Nat.nth (· ∣ n) ((i : ℕ) + 1)) + w3 (Nat.nth (· ∣ n) (i : ℕ) * Nat.nth (· ∣ n) ((i : ℕ) + 1))) := sum_le_sum hpt
    _ = _ := by rw [sum_add_distrib, sum_add_distrib]
    _ ≤ 2 * (y ^ k * (3 / 2 : ℝ) ^ k) + (3 : ℝ) ^ k / y ^ (2 * k) := by linarith [hT1, hT2, hT3, hsum1, hsum3]

def Good (n d : ℕ) : Prop := ∃ d', (d ∣ n ∧ d' ∣ n ∧ d < d' ∧ ∀ e, e ∣ n → d < e → e < d' → False) ∧ Nat.Coprime d d'

lemma card_le_tauPerp (n : ℕ) (hn : 0 < n) (S : Finset ℕ) (hS : ∀ d ∈ S, Good n d) : S.card ≤ Erdos1100.tauPerp n := by
  have hf : (Set.ofPred (· ∣ n)).Finite := (Set.finite_Iic n).subset fun d hd => Nat.le_of_dvd hn hd
  have hcard : hf.toFinset.card = n.divisors.card := by congr 1; ext d; simp [hn.ne']
  set T := univ.filter fun i : Fin (n.divisors.card - 1) => Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) ((i : ℕ) + 1))
  have hsub : S ⊆ T.image fun i : Fin (n.divisors.card - 1) => Nat.nth (· ∣ n) (i : ℕ) := fun d hd => by
    obtain ⟨d', ⟨hdn, hd'n, hlt, hnone⟩, hcop⟩ := hS d hd
    have hi : Nat.nth (· ∣ n) (Nat.count (· ∣ n) d) = d := Nat.nth_count hdn
    have hj : Nat.nth (· ∣ n) (Nat.count (· ∣ n) d') = d' := Nat.nth_count hd'n
    have hij : Nat.count (· ∣ n) d < Nat.count (· ∣ n) d' := Nat.count_strict_mono hdn hlt
    have hjc : Nat.count (· ∣ n) d' < hf.toFinset.card := Nat.count_lt_card hf hd'n
    have hj1 : Nat.count (· ∣ n) d' = Nat.count (· ∣ n) d + 1 := by
      by_contra hne; have h1 : Nat.count (· ∣ n) d + 1 < Nat.count (· ∣ n) d' := by omega
      have ha := Nat.nth_lt_nth_of_lt_card hf (Nat.lt_succ_self (Nat.count (· ∣ n) d)) (h1.trans hjc)
      have hb := Nat.nth_lt_nth_of_lt_card hf h1 hjc; rw [hi] at ha; rw [hj] at hb
      exact hnone _ (Nat.nth_mem_of_lt_card hf (h1.trans hjc)) ha hb
    refine mem_image.2 ⟨⟨Nat.count (· ∣ n) d, by omega⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, hi⟩
    show Nat.Coprime (Nat.nth (· ∣ n) (Nat.count (· ∣ n) d)) (Nat.nth (· ∣ n) (Nat.count (· ∣ n) d + 1))
    rw [hi, ← hj1, hj]; exact hcop
  exact (card_le_card hsub).trans card_image_le

lemma dvd_mul_prime_cases {N P e : ℕ} (hP : P.Prime) (h : e ∣ N * P) : ∃ a, a ∣ N ∧ (e = a ∨ e = a * P) := by
  obtain ⟨a, f, ha, hf, rfl⟩ := dvd_mul.1 h
  exact ((Nat.dvd_prime hP).1 hf).elim (fun h1 => ⟨a, ha, Or.inl (by rw [h1, mul_one])⟩) fun h1 => ⟨a, ha, Or.inr (by rw [h1])⟩

lemma dvd_mul_two_primes {N p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (h : e ∣ N * p * q) :
    ∃ a, a ∣ N ∧ (e = a ∨ e = a * p ∨ e = a * q ∨ e = a * p * q) := by
  obtain ⟨b, f, hb, hf, rfl⟩ := dvd_mul.1 h; obtain ⟨a, ha, hb'⟩ := dvd_mul_prime_cases hp hb
  rcases (Nat.dvd_prime hq).1 hf with hf1 | hf1 <;> rcases hb' with hb1 | hb1
  · exact ⟨a, ha, Or.inl (by rw [hf1, hb1, mul_one])⟩
  · exact ⟨a, ha, Or.inr (Or.inl (by rw [hf1, hb1, mul_one]))⟩
  · exact ⟨a, ha, Or.inr (Or.inr (Or.inl (by rw [hf1, hb1])))⟩
  · exact ⟨a, ha, Or.inr (Or.inr (Or.inr (by rw [hf1, hb1])))⟩

lemma coprime_lt_prime {N P : ℕ} (hN : 0 < N) (hP : P.Prime) (hNP : N < P) : Nat.Coprime N P :=
  Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hP).2 fun h => by have := Nat.le_of_dvd hN h; omega)

lemma step {N p q : ℕ} (hN : 0 < N) (hp : p.Prime) (hq : q.Prime) (hNp : N < p) (hpq : p < q)
    (hclose : (q - p) * N < p) (S : Finset ℕ) (hS : ∀ d ∈ S, Good N d) :
    ∃ S' : Finset ℕ, (∀ d ∈ S', Good (N * p * q) d) ∧ 2 * S.card + 2 ≤ S'.card := by
  classical
  have hSlt : ∀ d ∈ S, 0 < d ∧ d < N := fun d hd => by
    obtain ⟨d', ⟨hdN, hd'N, hlt, -⟩, -⟩ := hS d hd; exact ⟨Nat.pos_of_dvd_of_pos hdN hN, lt_of_lt_of_le hlt (Nat.le_of_dvd hN hd'N)⟩
  set T := S.image (q * ·)
  have hTge : ∀ x ∈ T, q ≤ x := fun x hx => by obtain ⟨d, hd, rfl⟩ := mem_image.1 hx; exact Nat.le_mul_of_pos_right q (hSlt d hd).1
  have hdisj : Disjoint S T := disjoint_left.2 fun a ha haT => by have := hTge a haT; have := (hSlt a ha).2; omega
  have hp_nin : p ∉ S ∪ T := fun h => (mem_union.1 h).elim (fun h => by have := (hSlt p h).2; omega) fun h => by have := hTge p h; omega
  have hN_nin : N ∉ insert p (S ∪ T) := fun h => (mem_insert.1 h).elim (by omega) fun h =>
    (mem_union.1 h).elim (fun h => by have := (hSlt N h).2; omega) fun h => by have := hTge N h; omega
  refine ⟨insert N (insert p (S ∪ T)), fun x hx => ?_, ?_⟩
  · rcases mem_insert.1 hx with hx | hx
    · rw [hx]
      refine ⟨p, ⟨dvd_mul_of_dvd_left (dvd_mul_right N p) q, dvd_mul_of_dvd_left (dvd_mul_left p N) q, hNp, fun e he h1 h2 => ?_⟩, coprime_lt_prime hN hp hNp⟩
      obtain ⟨a, ha, rfl | rfl | rfl | rfl⟩ := dvd_mul_two_primes hp hq he
      · have := Nat.le_of_dvd hN ha; omega
      · have := Nat.le_mul_of_pos_left p (Nat.pos_of_dvd_of_pos ha hN); omega
      · have := Nat.le_mul_of_pos_left q (Nat.pos_of_dvd_of_pos ha hN); omega
      · have := Nat.le_mul_of_pos_left q (Nat.mul_pos (Nat.pos_of_dvd_of_pos ha hN) hp.pos); omega
    rcases mem_insert.1 hx with hx | hx
    · rw [hx]
      have hq2 : q < 2 * p := by have := Nat.le_mul_of_pos_right (q - p) hN; omega
      refine ⟨q, ⟨dvd_mul_of_dvd_left (dvd_mul_left p N) q, dvd_mul_left q (N * p), hpq, fun e he h1 h2 => ?_⟩, (Nat.coprime_primes hp hq).2 hpq.ne⟩
      obtain ⟨a, ha, rfl | rfl | rfl | rfl⟩ := dvd_mul_two_primes hp hq he
      · have := Nat.le_of_dvd hN ha; omega
      · have ha0 := Nat.pos_of_dvd_of_pos ha hN
        rcases Nat.lt_or_ge a 2 with ha2 | ha2
        · have : a = 1 := by omega
          subst this; omega
        · have := Nat.mul_le_mul_right p ha2; omega
      · have := Nat.le_mul_of_pos_left q (Nat.pos_of_dvd_of_pos ha hN); omega
      · have := Nat.le_mul_of_pos_left q (Nat.mul_pos (Nat.pos_of_dvd_of_pos ha hN) hp.pos); omega
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨d', ⟨hdN, hd'N, hlt, hnone⟩, hcop⟩ := hS x hx
      refine ⟨d', ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdN p) q, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd'N p) q, hlt, fun e he h1 h2 => ?_⟩, hcop⟩
      have hd'le := Nat.le_of_dvd hN hd'N
      obtain ⟨a, ha, rfl | rfl | rfl | rfl⟩ := dvd_mul_two_primes hp hq he
      · exact hnone _ ha h1 h2
      · have := Nat.le_mul_of_pos_left p (Nat.pos_of_dvd_of_pos ha hN); omega
      · have := Nat.le_mul_of_pos_left q (Nat.pos_of_dvd_of_pos ha hN); omega
      · have := Nat.le_mul_of_pos_left q (Nat.mul_pos (Nat.pos_of_dvd_of_pos ha hN) hp.pos); omega
    · obtain ⟨d, hd, rfl⟩ := mem_image.1 hx
      obtain ⟨d', ⟨hdN, hd'N, hlt, hnone⟩, hcop⟩ := hS d hd
      have hd0 := Nat.pos_of_dvd_of_pos hdN hN; have hd'le := Nat.le_of_dvd hN hd'N
      have hlt' : q * d < p * d' := by
        have h1 : q * d = p * d + (q - p) * d := by rw [← Nat.add_mul]; congr 1; omega
        have h2 := Nat.mul_le_mul_left (q - p) (by omega : d ≤ N)
        have h3 := Nat.mul_le_mul_left p hlt; rw [Nat.mul_succ] at h3; omega
      obtain ⟨c, hc⟩ := hdN; obtain ⟨c', hc'⟩ := hd'N
      refine ⟨p * d', ⟨⟨c * p, by rw [hc]; ring⟩, ⟨c' * q, by rw [hc']; ring⟩, hlt', fun e he h1 h2 => ?_⟩,
        ((Nat.coprime_primes hq hp).2 hpq.ne').mul_right ((Nat.Prime.coprime_iff_not_dvd hq).2 fun h => by have := Nat.le_of_dvd (by omega) h; omega) |>.mul_left
          ((coprime_lt_prime hd0 hp (by omega)).mul_right hcop)⟩
      obtain ⟨a, ha, rfl | rfl | rfl | rfl⟩ := dvd_mul_two_primes hp hq he
      · have := Nat.le_of_dvd hN ha; have := Nat.le_mul_of_pos_right q hd0; omega
      · exact hnone a ha (Nat.lt_of_mul_lt_mul_right ((mul_comm q d ▸ Nat.mul_le_mul_left d hpq.le).trans_lt h1))
          (Nat.lt_of_mul_lt_mul_right (mul_comm p d' ▸ h2))
      · exact hnone a ha (Nat.lt_of_mul_lt_mul_right (mul_comm q d ▸ h1))
          (Nat.lt_of_mul_lt_mul_right (h2.trans_le (mul_comm p d' ▸ Nat.mul_le_mul_left d' hpq.le)))
      · have h3 : p * q ≤ a * p * q := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_dvd_of_pos ha hN)
        have h4 : p * d' < p * q := Nat.mul_lt_mul_of_pos_left (by omega) hp.pos; omega
  · rw [card_insert_of_notMem hN_nin, card_insert_of_notMem hp_nin, card_union_of_disjoint hdisj,
      card_image_of_injective _ fun _ _ h => Nat.eq_of_mul_eq_mul_left hq.pos h]; omega

lemma close_primes (N : ℕ) (hN : 0 < N) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N < p ∧ p < q ∧ (q - p) * N < p := by
  have sep_sum : ∀ (n : ℕ) (F : Finset ℕ), F.card = n → ∀ L : ℝ, 0 < L → (∀ x ∈ F, L ≤ x) →
      (∀ x ∈ F, ∀ y ∈ F, x < y → (x : ℝ) * (N + 1) ≤ y * N) → ∑ x ∈ F, (1 : ℝ) / x ≤ (N + 1) / L := fun n => by
    induction n with
    | zero => intro F hF L hL _ _; rw [card_eq_zero.1 hF, sum_empty]; positivity
    | succ n ih =>
      intro F hF L hL hLF hsep
      have hne : F.Nonempty := card_pos.1 (by omega); set m := F.min' hne
      have hmF : m ∈ F := min'_mem F hne; have hLm : L ≤ m := hLF m hmF; have hm0 : (0 : ℝ) < m := hL.trans_le hLm
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      rw [← add_sum_erase F _ hmF]
      have hrest := ih (F.erase m) (by rw [card_erase_of_mem hmF]; omega) (m * (N + 1) / N) (by positivity)
        (fun x hx => by
          have hxF := mem_of_mem_erase hx
          have := hsep m hmF x hxF (lt_of_le_of_ne (min'_le F x hxF) (ne_of_mem_erase hx).symm)
          rw [div_le_iff₀ hN0]; linarith)
        fun x hx y hy => hsep x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
      have e : ((N : ℝ) + 1) / (m * (N + 1) / N) = N / m := by field_simp
      calc 1 / (m : ℝ) + ∑ x ∈ F.erase m, 1 / (x : ℝ) ≤ 1 / m + N / m := by rw [← e]; linarith
        _ = (N + 1) / m := by ring
        _ ≤ (N + 1) / L := div_le_div_of_nonneg_left (by positivity) hL hLm
  by_contra h; push Not at h
  have hsum := one_half_le_sum_primes_ge_one_div (2 * N + 3)
  set k := 2 * N + 3; set F := (4 ^ (k.primesBelow.card + 1)).succ.primesBelow \ k.primesBelow
  have hFmem : ∀ x ∈ F, x.Prime ∧ k ≤ x := fun x hx => by
    rw [mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow] at hx
    exact ⟨hx.1.2, by by_contra h'; exact hx.2 ⟨by omega, hx.1.2⟩⟩
  have hle := sep_sum F.card F rfl (k : ℝ) (by positivity) (fun x hx => by exact_mod_cast (hFmem x hx).2) fun x hx y hy hxy => by
    have := (hFmem x hx).2
    have h2 : (x : ℝ) ≤ ((y - x : ℕ) : ℝ) * N := by exact_mod_cast h x y (hFmem x hx).1 (hFmem y hy).1 (by omega) hxy
    rw [Nat.cast_sub hxy.le] at h2; linarith
  have hk' : ((N : ℝ) + 1) / k < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; dsimp [k]; push_cast; linarith
  linarith

lemma exists_good_even : ∀ m : ℕ, ∃ n : ℕ, ∃ S : Finset ℕ, 0 < n ∧ Squarefree n ∧ ω n = 2 * m ∧
    (∀ d ∈ S, Good n d) ∧ 2 ^ (m + 1) ≤ S.card + 2
  | 0 => ⟨1, ∅, Nat.one_pos, squarefree_one, by simp, by simp, by simp⟩
  | m + 1 => by
    obtain ⟨n, S, hn, hsq, hω, hS, hcard⟩ := exists_good_even m
    obtain ⟨p, q, hp, hq, hnp, hpq, hclose⟩ := close_primes n hn
    obtain ⟨S', hS', hcard'⟩ := step hn hp hq hnp hpq hclose S hS
    have hNp := coprime_lt_prime hn hp hnp; have hNq := coprime_lt_prime hn hq (by omega)
    have hNpq := hNq.mul_left ((Nat.coprime_primes hp hq).2 hpq.ne)
    refine ⟨n * p * q, S', Nat.mul_pos (Nat.mul_pos hn hp.pos) hq.pos,
      Nat.squarefree_mul_iff.2 ⟨hNpq, Nat.squarefree_mul_iff.2 ⟨hNp, hsq, hp.squarefree⟩, hq.squarefree⟩, ?_, hS', by rw [pow_succ]; omega⟩
    rw [ArithmeticFunction.cardDistinctFactors_mul hNpq, ArithmeticFunction.cardDistinctFactors_mul hNp,
      ArithmeticFunction.cardDistinctFactors_apply_prime hp, ArithmeticFunction.cardDistinctFactors_apply_prime hq, hω]; ring

lemma exists_good (k : ℕ) : ∃ n : ℕ, ∃ S : Finset ℕ, 0 < n ∧ Squarefree n ∧ ω n = k ∧
    (∀ d ∈ S, Good n d) ∧ 2 ^ (k / 2 + 1) ≤ S.card + 2 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · obtain ⟨n, S, hn, hsq, hω, hS, hcard⟩ := exists_good_even m
    exact ⟨n, S, hn, hsq, hω, hS, by rwa [show 2 * m / 2 = m by omega]⟩
  · obtain ⟨n, S, hn, hsq, hω, hS, hcard⟩ := exists_good_even m
    obtain ⟨P, hP1, hP⟩ := Nat.exists_infinite_primes (n + 1)
    have hNP := coprime_lt_prime hn hP (by omega)
    refine ⟨n * P, S, Nat.mul_pos hn hP.pos, Nat.squarefree_mul_iff.2 ⟨hNP, hsq, hP.squarefree⟩,
      by rw [ArithmeticFunction.cardDistinctFactors_mul hNP, ArithmeticFunction.cardDistinctFactors_apply_prime hP, hω],
      fun d hd => ?_, by rwa [show (2 * m + 1) / 2 = m by omega]⟩
    obtain ⟨d', ⟨hdN, hd'N, hlt, hnone⟩, hcop⟩ := hS d hd
    refine ⟨d', ⟨dvd_mul_of_dvd_left hdN P, dvd_mul_of_dvd_left hd'N P, hlt, fun e he h1 h2 => ?_⟩, hcop⟩
    obtain ⟨a, ha, rfl | rfl⟩ := dvd_mul_prime_cases hP he
    · exact hnone _ ha h1 h2
    · have := Nat.le_of_dvd hn hd'N; have := Nat.le_mul_of_pos_left P (Nat.pos_of_dvd_of_pos ha hn); omega

end E1100S

theorem OMA.solution : type_of% @Erdos1100.erdos_1100.variants.erdos_simonovits := by
  set y : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hy1 : 1 ≤ y := Real.one_le_rpow (by norm_num) (by norm_num)
  have hy3 : y ^ 3 = 2 := by dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  set B : ℝ := 3 * y / 2; have hB0 : 0 < B := by positivity
  have hylt : y < 13 / 10 := by
    by_contra h; push Not at h
    have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 13 / 10) h 3; rw [hy3] at h2; norm_num at h2
  have hbound (k n : ℕ) (hn : Squarefree n) (hk : ω n = k) : (Erdos1100.tauPerp n : ℝ) ≤ 3 * B ^ k := by
    have h := E1100S.tauPerp_le n hn y hy1 hy3; rw [hk] at h
    have e1 : y ^ k * (3 / 2 : ℝ) ^ k = B ^ k := by rw [← mul_pow]; congr 1; dsimp [B]; ring
    have e2 : (3 : ℝ) ^ k / y ^ (2 * k) = B ^ k := by
      rw [pow_mul, ← div_pow]; congr 1; dsimp [B]; rw [div_eq_div_iff (by positivity) (by norm_num)]; linear_combination (-3 : ℝ) * hy3
    rw [e1, e2] at h; linarith
  have hg_le (k : ℕ) : (Erdos1100.g k : ℝ) ≤ 3 * B ^ k :=
    (Nat.cast_le.2 (csSup_le' (by rintro _ ⟨n, hn, hk, rfl⟩; exact Nat.le_floor (hbound k n hn hk)))).trans (Nat.floor_le (by positivity))
  have hg_ge (k : ℕ) : (2 : ℝ) ^ (k / 2 + 1) ≤ Erdos1100.g k + 2 := by
    obtain ⟨n, S, hn, hsq, hω, hS, hcard⟩ := E1100S.exists_good k
    have h1 := E1100S.card_le_tauPerp n hn S hS
    have h2 : Erdos1100.tauPerp n ≤ Erdos1100.g k := le_csSup ⟨⌊3 * B ^ k⌋₊, fun _ ⟨n', hn', hk', ht'⟩ => ht' ▸ Nat.le_floor (hbound k n' hn' hk')⟩ ⟨n, hsq, hω, rfl⟩
    exact_mod_cast (by omega : 2 ^ (k / 2 + 1) ≤ Erdos1100.g k + 2)
  refine ⟨fun r hr0 hr => ?_, 1 / 20, by norm_num, ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 4] with k hk
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs15 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
    have h1 : r ^ k < Real.sqrt 2 ^ k := pow_lt_pow_left₀ hr hr0 (by omega)
    have h4 : (4 : ℝ) ≤ 2 ^ (k / 2) := (by norm_num : (4 : ℝ) = 2 ^ 2).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    have h2 : Real.sqrt 2 ^ k ≤ (2 : ℝ) ^ (k / 2 + 1) - 2 := by
      obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
      · rw [show 2 * m / 2 = m by omega] at h4 ⊢; rw [pow_mul, hs2, pow_succ (2 : ℝ) m]; linarith
      · rw [show (2 * m + 1) / 2 = m by omega] at h4 ⊢; rw [pow_succ (Real.sqrt 2), pow_mul, hs2, pow_succ (2 : ℝ) m]
        nlinarith [mul_nonneg (pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) m) (sub_nonneg.2 hs15)]
    linarith [hg_ge k]
  · filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt ((lt_div_iff₀ hB0).2 (by dsimp [B]; linarith) : 1 < (39 / 20 : ℝ) / B)).eventually_gt_atTop 3] with k hk
    calc (Erdos1100.g k : ℝ) ≤ 3 * B ^ k := hg_le k
      _ < ((39 / 20) / B) ^ k * B ^ k := mul_lt_mul_of_pos_right hk (by positivity)
      _ = (2 - 1 / 20) ^ k := by rw [← mul_pow, div_mul_cancel₀ _ hB0.ne']; norm_num
