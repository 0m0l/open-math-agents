import OMAReductions.R_Erdos396_erdos_396_R15_H2_R1

/-! A digit count weighted by the prime factorization of a factorial. -/
open Finset

private lemma digit_count (p L : ℕ) (hp : 3 ≤ p) (m b : ℕ) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n < L * p^(m+1) ∧ n % p < b ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ m+1 → n % p^a + n % p^a < p^a) :
    s.card ≤ b * ((p+1)/2)^m * L := by
  let u := s.image (fun n => n / p)
  have hcard : s.card ≤ b * u.card := by
    rw [← card_range b, ← card_product]
    apply card_le_card_of_injOn (fun n => (n % p, n / p))
    · intro n hn
      exact mem_product.mpr ⟨mem_range.mpr (hs n hn).2.1, mem_image_of_mem _ hn⟩
    intro i _ j _ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    exact (Nat.mod_add_div i p).symm.trans (by rw [h₁,h₂,Nat.mod_add_div])
  have hu : ∀ x ∈ u, x < L * p^m ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ m → x % p^a + x % p^a < p^a := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    obtain ⟨hlt, _, hc⟩ := hs n hn
    constructor
    · rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p), mul_assoc, ← pow_succ]
      exact hlt
    intro a ha ham
    have h := hc (a+1) (by omega) (by omega)
    rw [pow_succ'] at h
    rw [← Nat.mod_mul_right_div_self]
    refine Nat.lt_of_mul_lt_mul_left (a := p) ?_
    rw [mul_add]
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_div_le _ _) (Nat.mul_div_le _ _)) h
  cases m with
  | zero =>
    simp only [pow_zero, mul_one] at hu ⊢
    exact hcard.trans (Nat.mul_le_mul_left b ((card_le_card
      (show u ⊆ range L from fun x hx => mem_range.mpr (hu x hx).1)).trans_eq (card_range L)))
  | succ m =>
    have h := digit_count p L hp m ((p+1)/2) u (by
      intro x hx
      obtain ⟨hlt,hc⟩ := hu x hx
      have h := hc 1 (by omega) (by omega)
      rw [pow_one] at h
      exact ⟨hlt, by omega, hc⟩)
    exact hcard.trans ((Nat.mul_le_mul_left b h).trans_eq (by rw [pow_succ']; ring))

private lemma budget (T : ℕ) (P : Finset ℕ) (hP : P ⊆ T.factorial.primeFactors) :
    ∑ p ∈ P, Nat.log 2 p * (T / p) ≤ (Nat.log 2 T + 1) * T := by
  apply (pow_le_pow_iff_right₀  (by decide : (1 : ℕ) < 2)).mp
  rw [← Finset.prod_pow_eq_pow_sum, pow_mul]
  refine le_trans (b := T.factorial) ?_ ((Nat.factorial_le_pow T).trans
    (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) T).le _))
  have ht := (Nat.factorial_pos T).ne'
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self ht, Finsupp.prod]
  refine le_trans (b := ∏ p ∈ P, p ^ T.factorial.factorization p) ?_ ?_
  · apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p h
    have hp := (Nat.mem_primeFactors.mp (hP h)).1
    rw [pow_mul]
    refine (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hp.ne_zero) _).trans
      (Nat.pow_le_pow_right hp.pos ?_)
    rw [Nat.factorization_factorial hp (show Nat.log p T < Nat.log p T + 2 by omega)]
    simpa using (single_le_sum (f := fun i => T / p^i) (s := Ico 1 (Nat.log p T + 2))
      (fun _ _ => Nat.zero_le _) (show 1 ∈ Ico 1 (Nat.log p T + 2) by simp))
  apply prod_le_prod_of_subset_of_one_le hP (fun _ _ => Nat.zero_le _)
  intro p h _
  exact Nat.one_le_pow _ _ (Nat.mem_primeFactors.mp h).1.pos

private lemma growth (p : ℕ) (hp : 3 ≤ p) (m : ℕ) (hm : 3 ≤ m) :
    ((p+1)/2)^m * (m+2)^2 ≤ 25 * p^m := by
  let q := (p+1)/2
  have hq : 3*q ≤ 2*p := by unfold q; omega
  change q^m * _ ≤ _
  induction m, hm using Nat.le_induction with
  | base =>
    norm_num
    exact (Nat.mul_le_mul_right 25 (Nat.pow_le_pow_left (show q ≤ p by omega) 3)).trans_eq
      (mul_comm _ _)
  | succ m hm ih =>
    have h : 2*(m+1+2)^2 ≤ 3*(m+2)^2 := by nlinarith
    have h' : q*(m+1+2)^2 ≤ (m+2)^2*p := by
      nlinarith only [Nat.mul_le_mul_right ((m+1+2)^2) hq, Nat.mul_le_mul_left p h]
    rw [pow_succ, pow_succ p, mul_assoc]
    exact (Nat.mul_le_mul_left _ h').trans (by rw [← mul_assoc, ← mul_assoc]; exact Nat.mul_le_mul_right _ ih)

private lemma local_bound (T M b d p : ℕ) (hM : 0 < M) (hp : 3 ≤ p) (ht : 0 < T)
    (hr : 100*b*d*M + 4 ≤ Nat.log p T) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n < M*T ∧ n % p < b ∧
      ∀ a : ℕ, 1 ≤ a → p^a ≤ T → n % p^a + n % p^a < p^a) :
    s.card * d * (Nat.log 2 T + 1) ≤ Nat.log 2 p * (T / p) := by
  let m := Nat.log p T - 1
  have em : Nat.log p T = m+1 := by unfold m; omega
  have hpow := Nat.pow_log_le_self p ht.ne'
  rw [em] at hpow
  let A := T / p^(m+1)
  let L := M * (A+1)
  have hA : 1 ≤ A := (Nat.le_div_iff_mul_le (by positivity : 0 < p^(m+1))).mpr
    (by simpa using hpow)
  have hL : p^m * L ≤ 2*M*(T/p) := by
    have hdiv : p^m * A ≤ T/p := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
      calc
        _ = A * p^(m+1) := by ring
        _ ≤ T := Nat.div_mul_le_self _ _
    calc
      _ ≤ p^m * (M * (2*A)) := by unfold L; gcongr; omega
      _ = 2*M*(p^m*A) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hdiv
  have hc := digit_count p L hp m b s (by
    intro n hn
    obtain ⟨hlt, hb, ha⟩ := hs n hn
    refine ⟨hlt.trans_le ?_, hb, fun a h h' => ha a h ((Nat.pow_le_pow_right
      (by omega : 0 < p) h').trans hpow)⟩
    unfold L
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    exact ((Nat.div_lt_iff_lt_mul (by positivity : 0 < p^(m+1))).mp
      (Nat.lt_succ_self A)).le)
  have hlog : Nat.log 2 T + 1 ≤ 2*Nat.log 2 p*(m+2) := by
    have h := Nat.lt_pow_succ_log_self (by omega : 1 < p) T
    rw [em] at h
    have h2 : 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) (by simp <;> omega)
    apply Nat.log_lt_of_lt_pow ht.ne'
    rw [pow_mul]
    exact h.trans_le (Nat.pow_le_pow_left ((Nat.lt_pow_succ_log_self
      (by decide : 1 < 2) p).le.trans (Nat.pow_le_pow_right (by decide) (by omega))) _)
  let q := (p+1)/2
  refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 50*M)
  calc
    _ ≤ 50*M * (b*q^m*L*d*(2*Nat.log 2 p*(m+2))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) hlog)
    _ = q^m * ((100*b*d*M)*(m+2)) * L * Nat.log 2 p := by ring
    _ ≤ q^m * ((m+2)*(m+2)) * L * Nat.log 2 p := by gcongr; omega
    _ ≤ 25*p^m * L * Nat.log 2 p := by
      rw [← sq]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (growth p hp m (by omega)))
    _ = 25*(p^m*L)*Nat.log 2 p := by ring
    _ ≤ 25*(2*M*(T/p))*Nat.log 2 p := by gcongr
    _ = _ := by ring

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R15_H2_R1.H2 := by
  classical
  intro k B d hB hd
  let M := ∏ q ∈ (Icc 1 B).filter Nat.Prime, q ^ (k+1)
  have hm : k+2 ≤ M := OMA.R_Erdos396_erdos_396_R15.primorial_pow_ge_succ_succ hB
  have hM : 0 < M := by omega
  let r := 100*(k+1)*d*M + 4
  have hr : 1 ≤ r := by unfold r; omega
  refine ⟨r, 1, hr, ?_⟩
  intro T ht
  let P := T.factorial.primeFactors.filter (fun p => B < p ∧ p^r ≤ T)
  let S := fun p : ℕ => (range (M*T)).filter (fun n => n % p < k+1 ∧
    ∀ a : ℕ, 1 ≤ a → p^a ≤ T → n % p^a + n % p^a < p^a)
  let U := P.biUnion S
  let f := fun t : ℕ => M*(t+1)-1
  let E := (range T).filter (fun t => f t ∈ U)
  refine ⟨E, ?_, ?_⟩
  · have he : E.card ≤ U.card := by
      apply card_le_card_of_injOn f
      · exact fun _ h => (mem_filter.mp h).2
      intro i _ j _ h
      unfold f at h
      rw [Nat.mul_succ, Nat.mul_succ] at h
      exact Nat.eq_of_mul_eq_mul_left hM (by omega)
    rw [Nat.le_div_iff_mul_le hd]
    refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < Nat.log 2 T + 1)
    calc
      _ ≤ (∑ p ∈ P, (S p).card) * d * (Nat.log 2 T + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (he.trans card_biUnion_le))
      _ ≤ ∑ p ∈ P, Nat.log 2 p * (T / p) := by
        rw [sum_mul, sum_mul]
        apply sum_le_sum
        intro p h
        obtain ⟨_, hbp, hp⟩ := mem_filter.mp h
        apply local_bound T M (k+1) d p hM (by omega) ht
          (Nat.le_log_of_pow_le (by omega) hp)
        intro n hn
        exact ⟨mem_range.mp (mem_filter.mp hn).1, (mem_filter.mp hn).2⟩
      _ ≤ _ := (budget T P (filter_subset _ _)).trans_eq (mul_comm _ _)
  intro t ht' p hp hbp hpow
  change (∃ j ≤ k, p ∣ f t - j) → _ → t ∈ E
  rintro ⟨j,hj,hdiv⟩ hc
  have hpt : p ≤ T := (show p ≤ p^r by
    simpa using Nat.pow_le_pow_right hp.pos hr).trans hpow
  have hmem : p ∈ P := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hp, Nat.dvd_factorial hp.pos hpt, (Nat.factorial_pos T).ne'⟩, hbp, hpow⟩
  refine mem_filter.mpr ⟨mem_range.mpr ht', mem_biUnion.mpr ⟨p, hmem,
    mem_filter.mpr ⟨mem_range.mpr ?_, ?_, hc⟩⟩⟩
  · have h := Nat.mul_le_mul_left M ht'
    change M*(t+1) ≤ M*T at h
    exact lt_of_lt_of_le (Nat.sub_lt (Nat.mul_pos hM (Nat.succ_pos t)) (by decide : 0 < 1)) h
  have hjn : j ≤ f t := by unfold f; rw [Nat.mul_succ]; omega
  have he : f t % p = j := by
    calc
      _ = ((f t - j) + j) % p := by rw [Nat.sub_add_cancel hjn]
      _ = j := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, zero_add,
        Nat.mod_mod, Nat.mod_eq_of_lt (by omega : j < p)]
  exact he.trans_lt (Nat.lt_succ_of_le hj)
