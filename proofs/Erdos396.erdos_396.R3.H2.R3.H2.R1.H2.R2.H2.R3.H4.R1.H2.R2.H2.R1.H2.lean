import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3_H4_R1_H2_R2_H2_R1

/-!
## A uniform density bound for small-prime failures

At a prime p, write n + 1 = log_p X rounded down and s = n / 8.
A failed test at m implies either p^(s+2) divides m or at most s
of the n low digits of m/p produce a carry by themselves. Count the
second alternative with digit weights, and sum by charging p against
its exponent in X!.

The digit weights adapt @AllInStride's method in
proofs/Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R1.H2.R2.H1.lean.
The factorial calculation follows WindowBlocks in
reductions/Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R3.H2.R4.lean.
-/

/-!
Use the logarithm of T! to sum over primes. This keeps the digit
weights integral and avoids any estimate on the distribution of primes.
-/

open Finset

private lemma log_weight {p T : ℕ} (hp : p.Prime) (ht : 0 < T) :
    Nat.log 2 T + 1 ≤ 2 * (Nat.log p T + 1) * Nat.log 2 p := by
  have hp1 : 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide)
    (by simpa using hp.two_le)
  have h : T < 2 ^ ((Nat.log 2 p + 1) * (Nat.log p T + 1)) := by
    rw [pow_mul]
    exact (Nat.lt_pow_succ_log_self hp.one_lt T).trans_le
      (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le _)
  have hlt := Nat.log_lt_of_lt_pow ht.ne' h
  calc
    _ ≤ (Nat.log 2 p + 1) * (Nat.log p T + 1) := hlt
    _ ≤ (2 * Nat.log 2 p) * (Nat.log p T + 1) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/-- Summing a per-prime estimate against the prime exponents of T!. -/
private lemma weighted_sum {T : ℕ} {S : Finset ℕ} {f : ℕ → ℕ} (ht : 0 < T)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ p ≤ T)
    (hf : ∀ p ∈ S, 2 * (Nat.log p T + 1) * f p ≤ T / p) :
    ∑ p ∈ S, f p ≤ T := by
  have sub : S ⊆ T.factorial.primeFactors := by
    intro p h
    obtain ⟨hp, ht'⟩ := hs p h
    exact Nat.mem_primeFactors.mpr ⟨hp, hp.dvd_factorial.mpr ht', Nat.factorial_ne_zero _⟩
  apply Nat.le_of_mul_le_mul_right (c := Nat.log 2 T + 1) _ (by omega)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [sum_mul, ← prod_pow_eq_pow_sum]
  calc
    _ ≤ ∏ p ∈ S, p ^ T.factorial.factorization p := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p h
      have hp := (hs p h).1
      have hfac : T / p ≤ T.factorial.factorization p := by
        have hmul := (Nat.factorization_le_iff_dvd
          (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero T)).mpr
          (Nat.factorial_dvd_factorial (Nat.mul_div_le T p)) p
        rw [Nat.factorization_factorial_mul hp] at hmul
        omega
      calc
        _ ≤ 2 ^ (f p * (2 * (Nat.log p T + 1) * Nat.log 2 p)) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (log_weight hp ht))
        _ = (2 ^ Nat.log 2 p) ^ (2 * (Nat.log p T + 1) * f p) := by
          rw [← pow_mul]; congr 1; ring
        _ ≤ p ^ (2 * (Nat.log p T + 1) * f p) :=
          Nat.pow_le_pow_left (Nat.pow_log_le_self _ hp.ne_zero) _
        _ ≤ _ := Nat.pow_le_pow_right hp.pos ((hf p h).trans hfac)
    _ ≤ ∏ p ∈ T.factorial.primeFactors, p ^ T.factorial.factorization p := by
      apply prod_le_prod_of_subset_of_one_le' sub
      intro p h _
      exact Nat.one_le_pow _ _ (Nat.mem_primeFactors.mp h).1.pos
    _ = T.factorial := (Nat.prod_primeFactors_pow_factorization
      (Nat.factorial_ne_zero T)).symm
    _ ≤ T ^ T := Nat.factorial_le_pow T
    _ ≤ (2 ^ (Nat.log 2 T + 1)) ^ T :=
      Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) T).le _
    _ = _ := by rw [← pow_mul, mul_comm]


private def H (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, m => (if p ≤ 2*(m%p) then 1 else 0) + H p n (m/p)

private def W (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, m => (if p ≤ 2*(m%p) then 1 else 2) * W p n (m/p)

private lemma weight (p n m : ℕ) : 2^H p n m * W p n m = 2^n := by
  induction n generalizing m with
  | zero => simp [H,W]
  | succ n ih =>
    simp only [H,W]
    split_ifs
    · rw [pow_add, pow_one, one_mul, mul_assoc, ih, pow_succ']
    · rw [zero_add, mul_left_comm, ih, pow_succ']

private lemma cb_balance {p : ℕ} (_hp : p.Prime) (m : ℕ) :
    m.centralBinom.factorization p + 2*m.factorial.factorization p =
    (2*m).factorial.factorization p := by
  have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2*m by omega)
  rw [show 2*m-m=m by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
  have z := congrArg (fun t : ℕ => t.factorization p) h
  rw [Nat.factorization_mul (mul_ne_zero (Nat.centralBinom_ne_zero m)
    (Nat.factorial_ne_zero m)) (Nat.factorial_ne_zero m),
    Nat.factorization_mul (Nat.centralBinom_ne_zero m) (Nat.factorial_ne_zero m)] at z
  simp only [Finsupp.add_apply] at z
  omega

private lemma digit_lower {p : ℕ} (hp : p.Prime) (n m : ℕ) :
    H p n m ≤ m.centralBinom.factorization p := by
  induction n generalizing m with
  | zero => simp [H]
  | succ n ih =>
    let : Fact p.Prime := ⟨hp⟩
    let d := if p ≤ 2*(m%p) then 1 else 0
    have low : 2*(m/p) + d ≤ 2*m/p := by
      apply (Nat.le_div_iff_mul_le hp.pos).mpr
      have h := Nat.div_add_mod m p
      dsimp [d]
      have h2 := Nat.mul_div_le m p
      split_ifs <;> nlinarith
    have high := (Nat.factorization_le_iff_dvd
      (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
      (Nat.factorial_dvd_factorial (show p*(2*(m/p)+d) ≤ 2*m from
        (Nat.mul_le_mul_left p low).trans (Nat.mul_div_le _ _))) p
    rw [Nat.factorization_factorial_mul hp] at high
    have hh := (Nat.factorization_le_iff_dvd
      (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
      (Nat.factorial_dvd_factorial (Nat.le_add_right (2*(m/p)) d)) p
    have shift : m.factorial.factorization p = (m/p).factorial.factorization p + m/p := by
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
      have h := padicValNat_factorial_mul_add (p := p) (m/p) (Nat.mod_lt m hp.pos)
      rw [Nat.div_add_mod, padicValNat_factorial_mul] at h
      exact h
    change d + H p n (m/p) ≤ _
    have := ih (m/p)
    have := cb_balance hp m
    have := cb_balance hp (m/p)
    omega

private lemma sum_weights (p : ℕ) :
    (∑ d ∈ range p, if p ≤ 2*d then 1 else 2) = p + (p+1)/2 := by
  have h : (∑ d ∈ range p, if p ≤ 2*d then (1:ℕ) else 2) =
      ∑ d ∈ range p, (1 + (if d < (p+1)/2 then 1 else 0)) := by
    apply sum_congr rfl
    intro d hd
    split_ifs <;> omega
  rw [h, sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one, ← card_filter]
  have hsub : ((range p).filter fun d => d < (p+1)/2) = range ((p+1)/2) := by
    ext d; simp only [mem_filter, mem_range]; omega
  rw [hsub, card_range]

private lemma sum_blocks (p Q : ℕ) (f : ℕ → ℕ) :
    (∑ m ∈ range (p * Q), f m) = ∑ q ∈ range Q, ∑ d ∈ range p, f (p*q+d) := by
  induction Q with
  | zero => simp
  | succ Q ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

private lemma block_weights {p : ℕ} (hp : p.Prime) (n M : ℕ) :
    (∑ m ∈ range (p^n*M), W p n m) = (p+(p+1)/2)^n*M := by
  induction n with
  | zero => simp [W]
  | succ n ih =>
    rw [pow_succ', mul_assoc, sum_blocks]
    have hinner : ∀ q ∈ range (p^n*M),
        (∑ d ∈ range p, W p (n+1) (p*q+d)) = (p+(p+1)/2) * W p n q := by
      intro q hq
      rw [← sum_weights, sum_mul]
      apply sum_congr rfl
      intro d hd
      have hd' := mem_range.mp hd
      simp only [W, Nat.mul_add_mod, Nat.mod_eq_of_lt hd',
        Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hd', add_zero]
    rw [sum_congr rfl hinner, ← mul_sum, ih, pow_succ', mul_assoc]

private lemma count_low {p : ℕ} (hp : p.Prime) (n M s : ℕ) :
    2^n * ((range (p^n*M)).filter fun m => H p n m ≤ s).card ≤
    2^s * ((p+(p+1)/2)^n*M) := by
  rw [← block_weights hp, mul_sum, card_filter, mul_sum]
  apply sum_le_sum
  intro m hm
  split_ifs with h
  · rw [mul_one, ← weight p n m]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)
  · simp

private lemma square_power (s : ℕ) (hs : 4 ≤ s) : s^2 ≤ 2^s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [pow_succ 2]
    nlinarith

private lemma budget {A n : ℕ} (hn : 1280*A+41 ≤ n) :
    16*A*(n+2) ≤ 2^(n/8) := by
  let s := n/8
  have ha : 160*A ≤ s := by unfold s; omega
  have hs : n+2 ≤ 10*s := by unfold s; omega
  calc
    _ ≤ 16*A*(10*s) := Nat.mul_le_mul_left _ hs
    _ = 160*A*s := by ring
    _ ≤ s^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ ha
    _ ≤ _ := square_power s (by unfold s; omega)

private lemma geometric (n : ℕ) : 2^(n/8) * 2^(n/8) * 5^n ≤ 6^n := by
  let s := n/8
  have he : n = 8*s + n%8 := (Nat.div_add_mod n 8).symm
  change 2^s * 2^s * 5^n ≤ 6^n
  calc
    _ = (2 * 2 * 5^8)^s * 5^(n%8) := by
      conv_lhs => rhs; rw [he, pow_add, pow_mul]
      rw [mul_pow, mul_pow]
      ring
    _ ≤ (6^8)^s * 6^(n%8) := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
      (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← pow_mul, ← pow_add, ← he]

private lemma shrink {A n p : ℕ} (hp : p.Prime) (hn : 1280*A+41 ≤ n) :
    16*A*(n+2)*2^(n/8)*(p+(p+1)/2)^n ≤ 2^n*p^n := by
  have hp2 := hp.two_le
  have h : (p+(p+1)/2)*3 ≤ 5*p := by omega
  apply Nat.le_of_mul_le_mul_right (c := 3^n) _ (by positivity)
  calc
    _ = 16*A*(n+2)*2^(n/8)*((p+(p+1)/2)*3)^n := by rw [mul_pow]; ring
    _ ≤ 2^(n/8)*2^(n/8)*(5*p)^n := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (budget hn)) (Nat.pow_le_pow_left h _)
    _ = 2^(n/8)*2^(n/8)*5^n*p^n := by rw [mul_pow]; ring
    _ ≤ 6^n*p^n := Nat.mul_le_mul_right _ (geometric n)
    _ = _ := by rw [show (6:ℕ) = 2*3 by decide, mul_pow]; ring

private lemma round_up {X d : ℕ} (hd : 0 < d) (h : d ≤ X) :
    X/d+1 ≤ 2*(X/d) := by
  have : 1 ≤ X/d := (Nat.le_div_iff_mul_le hd).mpr (by rwa [one_mul])
  omega

private lemma count_high {A n X p : ℕ} (hp : p.Prime) (hn : 1280*A+41 ≤ n)
    (hx : p^(n+1) ≤ X) :
    8*A*(n+2)*((range X).filter fun m => p^(n/8+2) ∣ m).card ≤ X/p := by
  let d := p^(n/8+2)
  have hd : 0 < d := pow_pos hp.pos _
  have hx' : d ≤ X := (Nat.pow_le_pow_right hp.pos (by omega : n/8+2 ≤ n+1)).trans hx
  have hc : ((range X).filter fun m => d ∣ m).card ≤ X/d+1 := by
    rw [← card_range (X/d+1)]
    apply card_le_card_of_injOn (fun m => m/d)
    · intro m hm
      exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.div_le_div_right
        (mem_range.mp (mem_filter.mp hm).1).le))
    · intro m hm l hl h
      exact (Nat.mul_div_cancel' (mem_filter.mp hm).2).symm.trans
        ((congrArg (d * ·) h).trans (Nat.mul_div_cancel' (mem_filter.mp hl).2))
  have hs : 16*A*(n+2) ≤ p^(n/8+1) :=
    (budget hn).trans ((Nat.pow_le_pow_left hp.two_le _).trans
      (Nat.pow_le_pow_right hp.pos (by omega)))
  apply (Nat.le_div_iff_mul_le hp.pos).mpr
  calc
    _ ≤ 8*A*(n+2)*(2*(X/d))*p :=
      Nat.mul_le_mul_right p (Nat.mul_le_mul_left _ (hc.trans (round_up hd hx')))
    _ = X/d * (16*A*(n+2)) * p := by ring
    _ ≤ X/d * p^(n/8+1) * p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
    _ = X/d*d := by unfold d; rw [mul_assoc, ← pow_succ]
    _ ≤ X := Nat.div_mul_le_self _ _

private lemma count_few {A n X p : ℕ} (hp : p.Prime) (hn : 1280*A+41 ≤ n)
    (hx : p^(n+1) ≤ X) :
    8*A*(n+2)*((range X).filter fun m => p ∣ m ∧ H p n (m/p) ≤ n/8).card ≤ X/p := by
  let c := X / p^(n+1)
  have hc : c+1 ≤ 2*c := round_up (pow_pos hp.pos _) hx
  let S := (range X).filter fun m => p ∣ m ∧ H p n (m/p) ≤ n/8
  have hm : S.card ≤ ((range (p^n*(c+1))).filter fun m => H p n m ≤ n/8).card := by
    apply card_le_card_of_injOn (fun m => m/p)
    · intro m hm
      obtain ⟨hl,_,h⟩ := mem_filter.mp hm
      refine mem_filter.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr ?_),h⟩
      rw [mul_right_comm, ← pow_succ]
      exact (mem_range.mp hl).trans (Nat.lt_mul_div_succ X (pow_pos hp.pos _))
    · intro m hm l hl h
      exact (Nat.mul_div_cancel' (mem_filter.mp hm).2.1).symm.trans
        ((congrArg (p * ·) h).trans (Nat.mul_div_cancel' (mem_filter.mp hl).2.1))
  have hl := (Nat.mul_le_mul_left (2^n) hm).trans (count_low hp n (c+1) (n/8))
  apply (Nat.le_div_iff_mul_le hp.pos).mpr
  apply Nat.le_of_mul_le_mul_left (c := 2^n) _ (by positivity)
  calc
    _ = 8*A*(n+2)*(2^n*S.card)*p := by unfold S; ring
    _ ≤ 8*A*(n+2)*(2^(n/8)*((p+(p+1)/2)^n*(2*c)))*p :=
      Nat.mul_le_mul_right p (Nat.mul_le_mul_left _ (hl.trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc))))
    _ = 16*A*(n+2)*2^(n/8)*(p+(p+1)/2)^n*c*p := by ring
    _ ≤ 2^n*p^n*c*p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (shrink hp hn))
    _ = 2^n*(c*p^(n+1)) := by rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

private def failures (p X : ℕ) :=
  (range X).filter fun m => m.centralBinom.factorization p < m.factorization p

private lemma prime_bound {A p X : ℕ} (hp : p.Prime) (hx : 0 < X)
    (h : 1280*A+42 ≤ Nat.log p X) :
    2*(Nat.log p X+1)*(2*A*(failures p X).card) ≤ X/p := by
  let n := Nat.log p X - 1
  have he : Nat.log p X = n+1 := by unfold n; omega
  have hn : 1280*A+41 ≤ n := by omega
  have hX : p^(n+1) ≤ X := he ▸ Nat.pow_log_le_self p hx.ne'
  let S := (range X).filter fun m => p^(n/8+2) ∣ m
  let T := (range X).filter fun m => p ∣ m ∧ H p n (m/p) ≤ n/8
  have hc : (failures p X).card ≤ S.card + T.card := by
    refine le_trans (card_le_card ?_) (card_union_le S T)
    intro m hm
    obtain ⟨hl,hb⟩ := mem_filter.mp hm
    have hm0 : m ≠ 0 := by
      intro hz
      subst m
      simp at hb
    by_cases hv : n/8+2 ≤ m.factorization p
    · exact mem_union_left _ (mem_filter.mpr ⟨hl, (hp.pow_dvd_iff_le_factorization hm0).mpr hv⟩)
    have hd := digit_lower hp (n+1) m
    rw [H] at hd
    exact mem_union_right _ (mem_filter.mpr ⟨hl,
      (hp.dvd_iff_one_le_factorization hm0).mpr (by omega),by omega⟩)
  have hs : 8*A*(n+2)*S.card ≤ X/p := count_high hp hn hX
  have ht : 8*A*(n+2)*T.card ≤ X/p := count_few hp hn hX
  have hm := Nat.mul_le_mul_left (8*A*(n+2)) hc
  rw [mul_add _ S.card T.card] at hm
  rw [he, show 2*(n+1+1)*(2*A*(failures p X).card) =
      4*A*(n+2)*(failures p X).card by ring]
  have hi : 8*A*(n+2)*(failures p X).card =
      2*(4*A*(n+2)*(failures p X).card) := by ring
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3_H4_R1_H2_R2_H2_R1.H2 := by
  classical
  intro A hA
  let r := 1280*A+42
  refine ⟨r, by unfold r; omega, 1, ?_⟩
  intro X hx
  let S := (range (X+1)).filter fun p => p.Prime ∧ p^r ≤ X
  have hs : ∀ p ∈ S, p.Prime ∧ p ≤ X := by
    intro p hp
    exact ⟨(mem_filter.mp hp).2.1, Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)⟩
  have hw : ∑ p ∈ S, 2*A*(failures p X).card ≤ X := by
    apply weighted_sum hx hs
    intro p hp
    have hp' := (hs p hp).1
    exact prime_bound hp' hx (Nat.le_log_of_pow_le hp'.one_lt (mem_filter.mp hp).2.2)
  rw [← mul_sum, mul_assoc] at hw
  refine lt_of_le_of_lt (Nat.mul_le_mul_left A (le_trans (card_le_card ?_)
    (card_biUnion_le (s := S) (t := fun p => failures p X)))) (by omega)
  intro m hm
  obtain ⟨hl,p,hp,hx',hb⟩ := mem_filter.mp hm
  have hle : p ≤ X := by
    calc
      _ = p^1 := (pow_one _).symm
      _ ≤ p^r := Nat.pow_le_pow_right hp.pos (by unfold r; omega)
      _ ≤ _ := hx'
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle),
    hp,hx'⟩,mem_filter.mpr ⟨hl,hb⟩⟩
