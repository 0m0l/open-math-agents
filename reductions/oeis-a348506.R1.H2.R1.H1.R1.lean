import OMAReductions.R_oeis_a348506_R1_H2_R1

/-!
# Effective bounds for the odd unitary quotient
Credit: @connoranderson
-/

open Finset
namespace OMA.R_oeis_a348506_R1_H2_R1_H1_R1

/-- For a product of factors, the relative shortfall is bounded by the
sum of the individual relative shortfalls. We keep all denominators cleared. -/
theorem relative_gap {s : Finset ℕ} {f g : ℕ → ℕ} {M : ℕ}
    (hs : s.Nonempty) (hpos : ∀ i ∈ s, 0 < f i)
    (hslt : ∀ i ∈ s, g i ≤ f i)
    (hnear : ∀ i ∈ s, M * f i < M * g i + f i) :
    M * (∏ i ∈ s, f i) < M * (∏ i ∈ s, g i) + s.card * (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert p s hps ih =>
    have hsub : ∀ j ∈ s, j ∈ insert p s := fun _ hj => mem_insert_of_mem hj
    have hp := hnear p (mem_insert_self p s)
    rw [prod_insert hps, prod_insert hps, card_insert_of_notMem hps]
    have hprod : 0 < ∏ i ∈ s, f i := prod_pos fun j hj => hpos j (hsub j hj)
    have hrec : M * (∏ i ∈ s, f i) ≤
        M * (∏ i ∈ s, g i) + s.card * (∏ i ∈ s, f i) := by
      rcases s.eq_empty_or_nonempty with h | h
      · simp [h]
      exact (ih h (fun j hj => hpos j (hsub j hj))
        (fun j hj => hslt j (hsub j hj)) (fun j hj => hnear j (hsub j hj))).le
    have hgp := hslt p (mem_insert_self p s)
    calc
      M * (f p * ∏ i ∈ s, f i) < (M * g p + f p) * (∏ i ∈ s, f i) := by
        rw [← mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right hp hprod
      _ = g p * (M * ∏ i ∈ s, f i) + f p * (∏ i ∈ s, f i) := by ring
      _ ≤ g p * (M * (∏ i ∈ s, g i) + s.card * (∏ i ∈ s, f i)) +
          f p * (∏ i ∈ s, f i) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hrec) _
      _ ≤ M * (g p * ∏ i ∈ s, g i) + (s.card + 1) * (f p * ∏ i ∈ s, f i) := by
        have h := Nat.mul_le_mul_right (s.card * ∏ i ∈ s, f i) hgp
        nlinarith only [h]

theorem local_loss (p e : ℕ) (hp : 2 ≤ p) :
    (∑ i ∈ range (e+1), p^i) * (p-1) + (p+1) = (1+p^e) * p := by
  rw [geom_sum_mul_of_one_le (by omega : 1 ≤ p), pow_succ, add_mul, one_mul]
  have h : 0 < p^e * p := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  omega

theorem local_pos (p e : ℕ) :
    0 < ∑ i ∈ range (e+1), p^i := by
  rw [sum_range_succ']
  simp

/-- If a rational product is attained, one prime power is already small.
The bound does not need the exponent data or the right numerator b. -/
theorem small_factor {s : Finset ℕ} {e : ℕ → ℕ} {a b : ℕ}
    (hs : s.Nonempty) (hp : ∀ p ∈ s, 2 ≤ p) (ha : 0 < a)
    (heq : a * (∏ p ∈ s, ∑ i ∈ range (e p+1), p^i) =
      b * (∏ p ∈ s, (1+p^(e p)))) :
    ∃ p ∈ s, 1+p^(e p) ≤ 2 * s.card * a * (∏ q ∈ s, q) := by
  let P := ∏ q ∈ s, q
  let Q := ∏ q ∈ s, (q-1)
  let D := ∏ q ∈ s, (1+q^(e q))
  let G := ∏ q ∈ s, ∑ i ∈ range (e q+1), q^i
  let M := s.card * a * P
  let f := fun p => (1+p^(e p))*p
  let g := fun p => (∑ i ∈ range (e p+1), p^i)*(p-1)
  have hf : ∀ p ∈ s, 0 < f p :=
    fun p h => Nat.mul_pos (by omega) (by have := hp p h; omega)
  have hg : ∀ p ∈ s, 0 < g p :=
    fun p h => Nat.mul_pos (local_pos _ _) (by have := hp p h; omega)
  have hfg : ∀ p ∈ s, g p < f p := by
    intro p h
    change _ < (1+p^(e p))*p
    rw [← local_loss p (e p) (hp p h)]
    exact Nat.lt_add_of_pos_right (by omega)
  have hstrict : b*Q < a*P := by
    have h := prod_lt_prod_of_nonempty hg hfg hs
    dsimp only [f, g] at h
    rw [prod_mul_distrib, prod_mul_distrib] at h
    change G * Q < D * P at h
    have h' := Nat.mul_lt_mul_of_pos_left h ha
    change a * G = b * D at heq
    rw [← mul_assoc, heq, mul_assoc, mul_left_comm b, mul_left_comm a] at h'
    exact Nat.lt_of_mul_lt_mul_left h'
  by_contra! hbig
  have hnear : ∀ p ∈ s, M * f p < M * g p + f p := by
    intro p h
    have hM : 2*M < 1+p^(e p) := by
      simpa only [M, P, mul_assoc] using hbig p h
    have hl : M*(p+1) < f p := by
      calc
        M*(p+1) ≤ M*(2*p) := Nat.mul_le_mul_left _ (by have := hp p h; omega)
        _ = 2*M*p := by ring
        _ < f p := Nat.mul_lt_mul_of_pos_right hM (by have := hp p h; omega)
    have hloc : g p + (p+1) = f p := local_loss p (e p) (hp p h)
    calc
      M * f p = M * g p + M * (p+1) := by rw [← mul_add, hloc]
      _ < M * g p + f p := Nat.add_lt_add_left hl _
  have hgap := relative_gap hs hf (fun p h => (hfg p h).le) hnear
  dsimp only [f, g] at hgap
  rw [prod_mul_distrib, prod_mul_distrib] at hgap
  change M*(D*P) < M*(G*Q) + s.card*(D*P) at hgap
  change a * G = b * D at heq
  apply hgap.not_ge
  calc
    M*(G*Q) + s.card*(D*P) = s.card*P*((a*G)*Q + D) := by unfold M; ring
    _ = s.card*P*D*(b*Q+1) := by rw [heq]; ring
    _ ≤ s.card*P*D*(a*P) := Nat.mul_le_mul_left _ hstrict
    _ = M*(D*P) := by unfold M; ring

theorem next_budget (p e : ℕ) (hp : 2 ≤ p) :
    (∑ i ∈ range (e+1), p^i) ≤ (1+p^e) * p := by
  have h := Nat.mul_le_mul_left (∑ i ∈ range (e+1), p^i) (show 1 ≤ p-1 by omega)
  rw [mul_one] at h
  exact h.trans ((Nat.le_add_right _ _).trans_eq (local_loss p e hp))

/-- Each step costs at most the current budget and squares the next one. -/
theorem finite_box (s : Finset ℕ) (e : ℕ → ℕ) (a b C : ℕ)
    (hp : ∀ p ∈ s, 2 ≤ p) (ha : 0 < a)
    (hc : 2*s.card*a*(∏ p ∈ s, p) ≤ C)
    (heq : a * (∏ p ∈ s, ∑ i ∈ range (e p+1), p^i) =
      b * (∏ p ∈ s, (1+p^(e p)))) :
    C * (∏ p ∈ s, (1+p^(e p))) ≤ C^(2^s.card) := by
  induction s using Finset.strongInductionOn generalizing a b C with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | hs
    · simp [he]
    obtain ⟨p,hp',hsmall⟩ := small_factor hs hp ha heq
    let t := s.erase p
    let A := ∑ i ∈ range (e p+1), p^i
    let B := 1+p^(e p)
    have hB : B ≤ C := hsmall.trans hc
    have ht : t.card + 1 = s.card := card_erase_add_one hp'
    have hC : 2*t.card*(a*A)*(∏ q ∈ t, q) ≤ C*B := by
      calc
        _ ≤ 2*s.card*(a*(B*p))*(∏ q ∈ t, q) := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
            (Nat.mul_le_mul_left 2 (show t.card ≤ s.card by omega))
            (Nat.mul_le_mul_left a (next_budget p (e p) (hp p hp'))))
        _ = (2*s.card*a*(∏ q ∈ s, q))*B := by
          rw [← prod_erase_mul s (fun q => q) hp']
          unfold t
          ring
        _ ≤ C*B := Nat.mul_le_mul_right _ hc
    rw [← prod_erase_mul s (fun q => ∑ i ∈ range (e q+1), q^i) hp',
        ← prod_erase_mul s (fun q => 1+q^(e q)) hp'] at heq
    have heq' : a*A * (∏ q ∈ t, ∑ i ∈ range (e q+1), q^i) =
        b*B * (∏ q ∈ t, (1+q^(e q))) := by
      unfold A B t
      rw [mul_right_comm a, mul_right_comm b, mul_assoc, mul_assoc, heq]
    have hrec := ih t (erase_ssubset hp') (a*A) (b*B) (C*B)
      (fun q hq => hp q (mem_of_mem_erase hq)) (Nat.mul_pos ha (local_pos _ _)) hC heq'
    calc
      _ = C*B * (∏ q ∈ t, (1+q^(e q))) := by
        rw [← prod_erase_mul s (fun q => 1+q^(e q)) hp']
        unfold t B
        ring
      _ ≤ (C*B)^(2^t.card) := hrec
      _ ≤ (C^2)^(2^t.card) := by
        rw [sq]
        exact Nat.pow_le_pow_left (Nat.mul_le_mul_left C hB) _
      _ = C^(2^s.card) := by
        rw [← pow_mul, mul_comm 2, ← pow_succ, show t.card+1 = s.card from ht]

/-- An effective bound that applies simultaneously to every nonempty
subcollection of the prime powers after clearing the complementary product. -/
theorem subset_bound {s : Finset ℕ} {e : ℕ → ℕ} {c : ℕ}
    (hp : ∀ p ∈ s, 2 ≤ p)
    (heq : (∏ p ∈ s, ∑ i ∈ range (e p+1), p^i) =
      (∏ p ∈ s, (1+p^(e p))) * c)
    (t : Finset ℕ) (ht : t ⊆ s) (ht' : t.Nonempty) :
    ∃ p ∈ t, 1+p^(e p) ≤
      2*t.card*(∏ q ∈ s \ t, ∑ i ∈ range (e q+1), q^i)*(∏ q ∈ t, q) := by
  apply small_factor (b := (∏ q ∈ s \ t, (1+q^(e q))) * c)
    ht' (fun p h => hp p (ht h)) (prod_pos fun _ _ => local_pos _ _)
  rw [prod_sdiff ht, mul_right_comm _ c, prod_sdiff ht]
  exact heq

theorem exponent_box {s : Finset ℕ} {e : ℕ → ℕ} {c : ℕ}
    (hp : ∀ p ∈ s, 2 ≤ p)
    (heq : (∏ p ∈ s, ∑ i ∈ range (e p+1), p^i) =
      (∏ p ∈ s, (1+p^(e p))) * c) :
    ∀ p ∈ s, e p < (Nat.log p (1+2*s.card*(∏ q ∈ s, q))+1)*(2^s.card-1) := by
  let C := 1+2*s.card*(∏ q ∈ s, q)
  have hb : C * (∏ p ∈ s, (1+p^(e p))) ≤ C^(2^s.card) :=
    finite_box s e 1 c C hp (by decide) (by rw [mul_one]; unfold C; omega)
      (by rw [one_mul, heq, mul_comm])
  intro p h
  have hr : 0 < ∏ q ∈ s.erase p, (1+q^(e q)) := prod_pos fun _ _ => by omega
  have hC : 0 < C := by unfold C; omega
  rw [← prod_erase_mul s (fun q => 1+q^(e q)) h] at hb
  have h2 : 0 < 2^s.card := pow_pos (by decide) _
  have hr' : 1+p^(e p) ≤ C^(2^s.card-1) := by
    apply Nat.le_of_mul_le_mul_left _ hC
    rw [← pow_succ', Nat.sub_add_cancel h2]
    exact (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hr)).trans hb
  by_contra! hlarge
  have hlim := Nat.lt_pow_succ_log_self (show 1 < p from hp p h) C
  have hb' : C^(2^s.card-1) ≤ p^(e p) := by
    calc
      _ ≤ (p^(Nat.log p C + 1))^(2^s.card-1) := Nat.pow_le_pow_left hlim.le _
      _ ≤ p^(e p) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by have := hp p h; omega) hlarge
  omega

/-- Compare with an initial segment of the permitted primes. -/
theorem support_floor {s t : Finset ℕ} {m c : ℕ}
    (hs : ∀ p ∈ s, 2 ≤ p) (ht : ∀ q ∈ t, 2 ≤ q)
    (hm : 2 ≤ m) (hlo : ∀ p ∈ s, p ∉ t → m ≤ p)
    (hhi : ∀ q ∈ t, q ≤ m)
    (hbound : (∏ p ∈ t, p) ≤ c * (∏ p ∈ t, (p-1)))
    (hlarge : c * (∏ p ∈ s, (p-1)) < ∏ p ∈ s, p) : t.card < s.card := by
  by_contra! hle
  let f := fun p : ℕ => (p : ℚ) / ((p-1 : ℕ) : ℚ)
  have hf : ∀ p, 0 ≤ f p := fun p => by unfold f; positivity
  have mono : ∀ p q : ℕ, 2 ≤ p → p ≤ q → f q ≤ f p := by
    intro p q h hpq
    unfold f
    rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < q-1 by omega))
      (by exact_mod_cast (show 0 < p-1 by omega)), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    linarith [show (p : ℚ) ≤ q from by exact_mod_cast hpq]
  have hm' : 1 ≤ f m := by
    unfold f
    rw [one_le_div (by exact_mod_cast (show 0 < m-1 by omega))]
    exact_mod_cast Nat.sub_le m 1
  have hc : (s \ t).card ≤ (t \ s).card := by
    have h := card_sdiff_add_card_inter s t
    have h' := card_sdiff_add_card_inter t s
    rw [inter_comm] at h'
    omega
  have hd : (∏ p ∈ s \ t, f p) ≤ (∏ p ∈ t \ s, f p) := by
    calc
      _ ≤ ∏ _ ∈ s \ t, f m := prod_le_prod (fun p _ => hf p) (fun p h =>
        mono m p hm (hlo p (mem_sdiff.mp h).1 (mem_sdiff.mp h).2))
      _ ≤ ∏ _ ∈ t \ s, f m := by
        rw [prod_const, prod_const]
        exact pow_le_pow_right₀ hm' hc
      _ ≤ _ := prod_le_prod (fun _ _ => hf m) (fun p h =>
        mono p m (ht p (mem_sdiff.mp h).1) (hhi p (mem_sdiff.mp h).1))
  have he : (∏ p ∈ s, f p) ≤ (∏ p ∈ t, f p) := by
    rw [← prod_sdiff (show s ∩ t ⊆ s from inter_subset_left), ← prod_sdiff (show s ∩ t ⊆ t from inter_subset_right),
      sdiff_inter_self_left, sdiff_inter_self_right]
    exact mul_le_mul_of_nonneg_right hd (prod_nonneg (fun p _ => hf p))
  have hdpos (u : Finset ℕ) (hu : ∀ p ∈ u, 2 ≤ p) :
      0 < ∏ p ∈ u, ((p-1 : ℕ) : ℚ) :=
    prod_pos fun p h => by exact_mod_cast (show 0 < p-1 by have := hu p h; omega)
  have h1 : (c : ℚ) < ∏ p ∈ s, f p := by
    unfold f
    rw [prod_div_distrib, lt_div_iff₀ (hdpos s hs)]
    rw [← Nat.cast_prod (f := fun p : ℕ => p)]
    exact_mod_cast hlarge
  have h2 : (∏ p ∈ t, f p) ≤ (c : ℚ) := by
    unfold f
    rw [prod_div_distrib, div_le_iff₀ (hdpos t ht)]
    rw [← Nat.cast_prod (f := fun p : ℕ => p)]
    exact_mod_cast hbound
  exact h1.not_ge (he.trans h2)

theorem support_size {s : Finset ℕ}
    (hp : ∀ p ∈ s, p.Prime)
    (h : 3 * (∏ p ∈ s, (p-1)) < ∏ p ∈ s, p) :
    3 ≤ s.card ∧ (2 ∉ s → 8 ≤ s.card) := by
  have hs : ∀ p ∈ s, 2 ≤ p := fun p h => (hp p h).two_le
  constructor
  · have hu := support_floor (t := {2,3}) (m := 3) hs (by decide) (by decide)
      (fun p h' h'' => by simp only [mem_insert, mem_singleton] at h''; have := hs p h'; omega)
      (by decide) (by decide) h
    exact (show 3 ≤ ({2,3} : Finset ℕ).card + 1 by decide).trans hu
  · intro h2
    let t : Finset ℕ := {3,5,7,11,13,17,19}
    have hlist : ∀ p ∈ range 19, Nat.Prime p → p ≠ 2 → p ∈ t := by decide
    have hl : ∀ p ∈ s, p ∉ t → 19 ≤ p := by
      intro p h' hn
      by_contra! hlt
      exact hn (hlist p (mem_range.mpr hlt) (hp p h') (by rintro rfl; exact h2 h'))
    have hu := support_floor (t := t) (m := 19) hs (by decide) (by decide) hl
      (by decide) (by decide) h
    exact (show 8 ≤ t.card + 1 by decide).trans hu

/-- Bounded exponent test with a repeated factor of two. -/
def H1 : Prop :=
  ∀ (s : Finset ℕ) (e : ℕ → ℕ) (c : ℕ), 2 ∈ s → 3 ≤ s.card →
    (∀ p ∈ s, Nat.Prime p) →
    (∀ p ∈ s, 2 ≤ e p) →
    (∀ p ∈ s, e p < (Nat.log p (1+2*s.card*(∏ q ∈ s, q))+1)*(2^s.card-1)) →
    (∀ t : Finset ℕ, t ⊆ s → t.Nonempty → ∃ p ∈ t, 1+p^(e p) ≤
      2*t.card*(∏ q ∈ s \ t, ∑ i ∈ range (e q+1), q^i)*(∏ q ∈ t, q)) →
    3 ≤ c → Odd c →
    c * (∏ p ∈ s, (p-1)) < (∏ p ∈ s, p) →
    (0 : ℤ) = (∑ p ∈ s, if p = 2 then 0 else
      if Even (e p) then -1 else (padicValNat 2 (e p+1) : ℤ) - 1) →
    (∏ p ∈ s, ∑ i ∈ range (e p + 1), p^i) ≠
      (∏ p ∈ s, (1+p^(e p))) * c

/-- Bounded exponent test without a repeated factor of two. -/
def H2 : Prop :=
  ∀ (s : Finset ℕ) (e : ℕ → ℕ) (c : ℕ), 2 ∉ s → 8 ≤ s.card →
    (∀ p ∈ s, Nat.Prime p) →
    (∀ p ∈ s, 2 ≤ e p) →
    (∀ p ∈ s, e p < (Nat.log p (1+2*s.card*(∏ q ∈ s, q))+1)*(2^s.card-1)) →
    (∀ t : Finset ℕ, t ⊆ s → t.Nonempty → ∃ p ∈ t, 1+p^(e p) ≤
      2*t.card*(∏ q ∈ s \ t, ∑ i ∈ range (e q+1), q^i)*(∏ q ∈ t, q)) →
    3 ≤ c → Odd c →
    c * (∏ p ∈ s, (p-1)) < (∏ p ∈ s, p) →
    (0 : ℤ) = (∑ p ∈ s, if p = 2 then 0 else
      if Even (e p) then -1 else (padicValNat 2 (e p+1) : ℤ) - 1) →
    (∏ p ∈ s, ∑ i ∈ range (e p + 1), p^i) ≠
      (∏ p ∈ s, (1+p^(e p))) * c

theorem main : H1 → H2 → OMA.R_oeis_a348506_R1_H2_R1.H1 := by
  intro h₁ h₂ k c _ hc ho hcand
  let s := k.primeFactors.filter (fun p => 2 ≤ k.factorization p)
  obtain ⟨hs, hv, he⟩ := hcand
  change c * (∏ p ∈ s, (p-1)) < (∏ p ∈ s, p) at hs
  change (∏ p ∈ s, ∑ i ∈ range (k.factorization p + 1), p^i) =
      (∏ p ∈ s, (1+p^(k.factorization p))) * c at he
  change (padicValNat 2 c : ℤ) = ∑ p ∈ s, (if p = 2 then 0 else
      if Even (k.factorization p) then -1 else (padicValNat 2 (k.factorization p+1) : ℤ) - 1) at hv
  have hv0 : padicValNat 2 c = 0 :=
    padicValNat.eq_zero_of_not_dvd (by have := Nat.odd_iff.mp ho; omega)
  rw [hv0, Nat.cast_zero] at hv
  have hp : ∀ p ∈ s, Nat.Prime p :=
    fun _ h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have he2 : ∀ p ∈ s, 2 ≤ k.factorization p := fun _ h => (mem_filter.mp h).2
  have hp2 : ∀ p ∈ s, 2 ≤ p := fun p h => (hp p h).two_le
  have hn := support_size hp (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hs)
  have hb := exponent_box hp2 he
  have ht := subset_bound hp2 he
  by_cases h : 2 ∈ s
  · exact h₁ s k.factorization c h hn.1 hp he2 hb ht hc ho hs hv he
  · exact h₂ s k.factorization c h (hn.2 h) hp he2 hb ht hc ho hs hv he

end OMA.R_oeis_a348506_R1_H2_R1_H1_R1
