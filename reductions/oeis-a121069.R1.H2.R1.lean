import OMAReductions.R_oeis_a121069_R1

/-!
# An effective score separation for jumping champions

Write D = p#, L = 2pD and S(d) = ∏ (q-1)/(q-2) over odd primes dividing d.
At this scale the score S(d)/(L+d) has a uniform, explicit winner. Relative
to D, every other even d scores at most

* 1 - 1/(4p) outside (D,2D),
* 1 - 2/p² inside (D,2D).

In fact all rivals are dominated by two scores: doubling D, or replacing
p by its next prime (theorem runners).
No conjecture on primes enters the comparison. The proof compares missing
and extra prime factors simultaneously with the size ratio d/D.

The remaining inputs concern actual counts of consecutive gaps. They
are sufficient one-sided estimates, normalized by the observed count
of gap 2. They are NOT asserted to follow from known prime estimates.
For context see Goldston and Ledoan, arXiv:1102.4879.
-/

-- Credit: @Falcury

namespace OMA.R_oeis_a121069_R1_H2_R1
open Finset OMA.S_oeis_a121069

lemma growth {p : ℚ} (hp : 5 ≤ p) (k : ℕ) :
    ((p+1)/p)^(k+1) * (2*p+2) ≤ (2*p+(p+2)^(k+1)) := by
  have P : 0 < p := by linarith
  induction k with
  | zero =>
    rw [zero_add, pow_one, pow_one]
    field_simp
    nlinarith
  | succ k ih =>
    have hpow : 2 ≤ (p+2)^(k+1) := by
      rw [pow_succ]
      nlinarith [one_le_pow₀ (show 1 ≤ p+2 by linarith) (n:=k)]
    rw [pow_succ _ (k+1),pow_succ (p+2) (k+1)]
    calc
      _ = (p+1)/p * (((p+1)/p)^(k+1) * (2*p+2)) := by ring
      _ ≤ 2 * ((2*p+(p+2)^(k+1))) := by
        exact mul_le_mul (by field_simp; linarith) ih (by positivity) (by norm_num)
      _ ≤ _ := by nlinarith

lemma ratio {p q w r : ℚ} {a b : ℕ} (hp : 5 ≤ p) (hq : p+2 ≤ q)
    (hw : 0 ≤ w) (hr : 0 < r)
    (hs : w * ((p-1)/(p-2))^a ≤ ((q-1)/(q-2))^b)
    (hn : q^b ≤ r*p^a) (hem : a = 0 → b = 0 → 2 ≤ r) :
    w * (2*p+2) ≤ 2*p+r ∨
    (1 < r ∧ r < 2 ∧ q ≤ r*p ∧ w*((p-1)/(p-2)) ≤ (q-1)/(q-2)) := by
  have P : 0 < p := by linarith
  have P2 : 0 < p-2 := by linarith
  have Q : 0 < q := by linarith
  have Q2 : 0 < q-2 := by linarith
  let U := (p-1)/(p-2)
  let V := (q-1)/(q-2)
  have hu : 0 < U := div_pos (by linarith) P2
  have hv : 0 < V := div_pos (by linarith) Q2
  have hvu : V ≤ U := by unfold U V; field_simp; linarith
  have hv' : V ≤ (p+1)/p := by unfold V; field_simp; linarith
  change w * U^a ≤ V^b at hs
  rcases lt_trichotomy a b with h|h|h
  · left
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ b from h)
    rw [show b = a+(k+1) by omega, pow_add] at hs hn
    have hw' : w ≤ V^(k+1) := by
      apply le_of_mul_le_mul_right _ (pow_pos hu a)
      exact hs.trans ((mul_comm _ _).le.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hvu a) (by positivity)))
    have hr' : (p+2)^(k+1) ≤ r := by
      apply le_of_mul_le_mul_right _ (pow_pos P a)
      rw [mul_comm]
      exact (mul_le_mul (pow_le_pow_left₀ P.le (by linarith : p ≤ q) a)
        (pow_le_pow_left₀ (by positivity) hq (k+1)) (by positivity) (by positivity)).trans hn
    exact (mul_le_mul_of_nonneg_right (hw'.trans (pow_le_pow_left₀ hv.le hv' _))
      (by positivity : 0 ≤ 2*p+2)).trans ((growth hp k).trans (by linarith))
  · subst b
    have hw' : w ≤ 1 := by
      apply le_of_mul_le_mul_right _ (pow_pos hu a)
      rw [one_mul]
      exact hs.trans (pow_le_pow_left₀ hv.le hvu a)
    by_cases h2 : 2 ≤ r
    · left; nlinarith
    have ha : a ≠ 0 := fun h0 => h2 (hem h0 h0)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
    have hq' : q ≤ r*p := by
      apply le_of_mul_le_mul_right _ (pow_pos P k)
      calc
        _ ≤ q * q^k := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ P.le (by linarith : p ≤ q) k) Q.le
        _ = q^(k+1) := by rw [pow_succ]; ring
        _ ≤ _ := hn
        _ = _ := by rw [pow_succ]; ring
    right
    refine ⟨by nlinarith,lt_of_not_ge h2,hq',?_⟩
    change w * U ≤ V
    rw [pow_succ,pow_succ] at hs
    apply le_of_mul_le_mul_right _ (pow_pos hu k)
    calc
      _ = w * (U ^ k * U) := by ring
      _ ≤ _ := hs
      _ = V * V^k := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hvu k) hv.le
  · left
    have hw' : w * U ≤ 1 := by
      apply le_of_mul_le_mul_right _ (pow_pos hu b)
      have hU1 : 1 ≤ U := by unfold U; field_simp; linarith
      calc
        _ = w * U^(b+1) := by rw [pow_succ]; ring
        _ ≤ w * U^a := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU1 h) hw
        _ ≤ _ := hs
        _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ hv.le hvu b
    apply le_trans _ (show 2*p ≤ 2*p+r by linarith)
    apply le_of_mul_le_mul_right _ hu
    calc
      _ = (w*U) * (2*p+2) := by ring
      _ ≤ 1 * (2*p+2) := mul_le_mul_of_nonneg_right hw' (by positivity)
      _ ≤ _ := by unfold U; field_simp; nlinarith

lemma factors {A B : Finset ℕ} (f : ℕ → ℚ) (U V : ℚ)
    (hU : 0 ≤ U) (hf : ∀ i ∈ A ∪ B, 0 < f i)
    (hx : ∀ i ∈ A \ B, U ≤ f i) (hy : ∀ i ∈ B \ A, f i ≤ V) :
    ((∏ i ∈ B, f i) / ∏ i ∈ A, f i) * U ^ (A \ B).card ≤ V ^ (B \ A).card := by
  have hA := prod_sdiff (f:=f) (show A ∩ B ⊆ A from inter_subset_left)
  have hB := prod_sdiff (f:=f) (show A ∩ B ⊆ B from inter_subset_right)
  rw [sdiff_inter_self_left] at hA
  rw [sdiff_inter_self_right] at hB
  have hC : 0 < ∏ i ∈ A ∩ B, f i := prod_pos fun i hi =>
    hf i (mem_union_left _ (mem_inter.mp hi).1)
  have hX : 0 < ∏ i ∈ A \ B, f i := prod_pos fun i hi =>
    hf i (mem_union_left _ (mem_sdiff.mp hi).1)
  have hY : ∀ i ∈ B \ A, 0 ≤ f i := fun i hi =>
    (hf i (mem_union_right _ (mem_sdiff.mp hi).1)).le
  have ha : U ^ (A \ B).card ≤ ∏ i ∈ A \ B, f i := by
    simpa using prod_le_prod (s:=A \ B) (f:=fun _ => U) (fun _ _ => hU) hx
  have hb : (∏ i ∈ B \ A, f i) ≤ V ^ (B \ A).card := by
    simpa using prod_le_prod (g:=fun _ => V) hY hy
  rw [← hA, ← hB, mul_div_mul_right _ _ hC.ne']
  exact (mul_le_mul_of_nonneg_left ha (div_nonneg (prod_nonneg hY) hX.le)).trans
    ((div_mul_cancel₀ _ hX.ne').le.trans hb)

lemma sizes {A B : Finset ℕ} (p q : ℕ) {d D : ℕ} (hD : 0 < D)
    (hA : ∏ i ∈ A, i = D) (hB : (∏ i ∈ B, i) ≤ d)
    (hx : ∀ i ∈ A \ B, i ≤ p) (hy : ∀ i ∈ B \ A, q ≤ i) :
    (q:ℚ) ^ (B \ A).card ≤ (d:ℚ) / D * (p:ℚ) ^ (A \ B).card := by
  have ha := prod_sdiff (f:=fun i => i) (show A ∩ B ⊆ A from inter_subset_left)
  have hb := prod_sdiff (f:=fun i => i) (show A ∩ B ⊆ B from inter_subset_right)
  rw [sdiff_inter_self_left,hA] at ha
  rw [sdiff_inter_self_right] at hb
  have hu : (∏ i ∈ A \ B, i) ≤ p ^ (A \ B).card := by
    simpa using prod_le_prod (g:=fun _ => p) (fun _ _ => Nat.zero_le _) hx
  have hv : q ^ (B \ A).card ≤ ∏ i ∈ B \ A, i := by
    simpa using prod_le_prod (s:=B \ A) (f:=fun _ => q) (fun _ _ => Nat.zero_le _) hy
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hD : 0 < (D:ℚ))]
  suffices q ^ (B \ A).card * D ≤ d * p ^ (A \ B).card by exact_mod_cast this
  rw [← ha, mul_left_comm, mul_comm]
  exact Nat.mul_le_mul (((Nat.mul_le_mul_right _ hv).trans_eq hb).trans hB) hu

lemma factor_pos (i : ℕ) (hi : i.Prime) :
    0 < (if i = 2 then (1:ℚ) else ((i:ℚ)-1)/(i-2)) := by
  split
  · norm_num
  · have hi' : (3:ℚ) ≤ i := by exact_mod_cast (show 3 ≤ i by have := hi.two_le; omega)
    exact div_pos (by linarith) (by linarith)

/-- Either doubling D does at least as well, or swapping its last prime
for the next one does. q may even be a lower bound for that next prime. -/
theorem alternatives {p q d : ℕ} (_hp : p.Prime) (hp5 : 5 ≤ p) (hq : p+2 ≤ q)
    (hnext : ∀ i : ℕ, i.Prime → p < i → q ≤ i)
    (hd : 0 < d) (he : 2 ∣ d) (hne : d ≠ primorial p) :
    let S := fun n : ℕ => ∏ i ∈ n.primeFactors, if i = 2 then (1:ℚ) else ((i:ℚ)-1)/(i-2)
    let w := S d / S (primorial p)
    let r := (d:ℚ) / primorial p
    w * (2*p+2) ≤ 2*p+r ∨
    (1 < r ∧ r < 2 ∧ q ≤ r*p ∧ w*(((p:ℚ)-1)/(p-2)) ≤ ((q:ℚ)-1)/(q-2)) := by
  let A := p.primesLE
  let B := d.primeFactors
  let F := fun i : ℕ => if i = 2 then (1:ℚ) else ((i:ℚ)-1)/(i-2)
  let U := ((p:ℚ)-1)/(p-2)
  let V := ((q:ℚ)-1)/(q-2)
  have P : (5:ℚ) ≤ p := by exact_mod_cast hp5
  have Q : (p:ℚ)+2 ≤ q := by exact_mod_cast hq
  have P2 : 0 < (p:ℚ)-2 := by linarith
  have Q2 : 0 < (q:ℚ)-2 := by linarith
  have hm : ∀ i ∈ A, i ≤ p ∧ i.Prime := fun _ h => Nat.mem_primesLE.mp h
  have hn : ∀ i ∈ B \ A, q ≤ i := by
    intro i hi
    obtain ⟨hb,ha⟩ := mem_sdiff.mp hi
    have h := (Nat.mem_primeFactors.mp hb).1
    exact hnext i h (lt_of_not_ge (fun hle => ha (Nat.mem_primesLE.mpr ⟨hle,h⟩)))
  have hf : ∀ i ∈ A ∪ B, 0 < F i := by
    intro i hi
    apply factor_pos
    rcases mem_union.mp hi with h|h
    · exact (hm i h).2
    · exact (Nat.mem_primeFactors.mp h).1
  have hx : ∀ i ∈ A \ B, U ≤ F i := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
    obtain ⟨hle,hpr⟩ := hm i ha
    have h2 : i ≠ 2 := by
      rintro rfl
      exact hb (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,he,hd.ne'⟩)
    have h3 : (3:ℚ) ≤ i := by exact_mod_cast (show 3 ≤ i by have := hpr.two_le; omega)
    have hi' : 0 < (i:ℚ)-2 := by linarith
    have hle' : (i:ℚ) ≤ p := by exact_mod_cast hle
    simp only [U,F,if_neg h2]
    field_simp
    linarith
  have hy : ∀ i ∈ B \ A, F i ≤ V := by
    intro i hi
    have hle := hn i hi
    have hi' : (q:ℚ) ≤ i := by exact_mod_cast hle
    have h2 : 0 < (i:ℚ)-2 := by linarith
    simp only [V,F,if_neg (show i ≠ 2 by omega)]
    field_simp
    linarith
  have hD := primorial_pos p
  have hu : 0 ≤ U := (div_pos (by linarith) P2).le
  have ha : ∏ i ∈ A, i = primorial p := rfl
  have hb : (∏ i ∈ B, i) ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd _)
  have hsz := sizes p q hD ha hb (fun i hi => (hm i (mem_sdiff.mp hi).1).1) hn
  have hfac := factors F U V hu hf hx hy
  have hwa : 0 < ∏ i ∈ A, F i := prod_pos fun i hi => hf _ (mem_union_left _ hi)
  have hwb : 0 < ∏ i ∈ B, F i := prod_pos fun i hi => hf _ (mem_union_right _ hi)
  dsimp only
  rw [primeFactors_primorial]
  apply ratio P Q (div_pos hwb hwa).le (by positivity) hfac hsz
  intro h₁ h₂
  have hab := Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h₁))
    (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h₂))
  have hdvd : primorial p ∣ d := by
    rw [← ha,hab]
    exact Nat.prod_primeFactors_dvd _
  obtain ⟨k,hk⟩ := hdvd
  have hk2 : 2 ≤ k := by
    by_contra! h
    interval_cases k
    · simp [hk] at hd
    · simp [hk] at hne
  apply (le_div_iff₀ (by positivity : 0 < (primorial p:ℚ))).mpr
  exact_mod_cast (show 2 * primorial p ≤ d by rw [hk,mul_comm]; exact Nat.mul_le_mul_left _ hk2)

/-- Both bounds correspond to actual gaps in the arithmetic score model.
The second candidate is R = (D/p) * q. No gap-count estimate is used. -/
theorem runners {p q d : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hq : p+2 ≤ q)
    (hq' : q.Prime) (hnext : ∀ i : ℕ, i.Prime → p < i → q ≤ i)
    (hd : 0 < d) (he : 2 ∣ d) (hne : d ≠ primorial p) :
    let D := primorial p
    let R := (∏ i ∈ p.primesLE.erase p, i) * q
    let score := fun n : ℕ =>
      (∏ i ∈ n.primeFactors, if i = 2 then (1:ℚ) else ((i:ℚ)-1)/(i-2)) /
        (2*(p:ℚ) + (n:ℚ)/D)
    score d ≤ max (score (2*D)) (score R) := by
  let F := fun i : ℕ => if i = 2 then (1:ℚ) else ((i:ℚ)-1)/(i-2)
  let S := fun n : ℕ => ∏ i ∈ n.primeFactors, F i
  let D := primorial p
  let A := p.primesLE.erase p
  let T := ∏ i ∈ A, i
  let R := T*q
  have P : 0 < (p:ℚ) := by exact_mod_cast hp.pos
  have P2 : 0 < (p:ℚ)-2 := by
    have h : (5:ℚ) ≤ p := by exact_mod_cast hp5
    linarith
  have hD : 0 < D := primorial_pos p
  have hD' : (0:ℚ) < D := by positivity
  have hm : p ∈ p.primesLE := Nat.mem_primesLE.mpr ⟨le_rfl,hp⟩
  have ht : T * p = D := prod_erase_mul _ (fun i => i) hm
  have ht' : (T:ℚ)*p = D := by exact_mod_cast ht
  have h2 : (2*D).primeFactors = D.primeFactors := by
    rw [Nat.primeFactors_mul (by decide) hD.ne', Nat.prime_two.primeFactors]
    apply union_eq_right.mpr
    rw [singleton_subset_iff,show D = primorial p from rfl,primeFactors_primorial]
    exact Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩
  have hs : S (2*D) = S D := by unfold S; rw [h2]
  have hqA : q ∉ A := by
    intro h
    have := (Nat.mem_primesLE.mp (mem_of_mem_erase h)).1
    omega
  have htt : 0 < T := prod_pos fun i hi =>
    (Nat.prime_of_mem_primesLE (mem_of_mem_erase hi)).pos
  have hT : T.primeFactors = A := Nat.primeFactors_prod fun _ h =>
    Nat.prime_of_mem_primesLE (mem_of_mem_erase h)
  have heq : S R * (((p:ℚ)-1)/(p-2)) = S D * (((q:ℚ)-1)/(q-2)) := by
    have hf := prod_erase_mul p.primesLE F hm
    have hfp : F p = ((p:ℚ)-1)/(p-2) := if_neg (by omega)
    have hfq : F q = ((q:ℚ)-1)/(q-2) := if_neg (by omega)
    unfold S
    rw [show R = T*q from rfl,Nat.primeFactors_mul htt.ne' hq'.ne_zero,hT,
      hq'.primeFactors,union_comm,singleton_union,prod_insert hqA,
      show D = primorial p from rfl,primeFactors_primorial,← hf,← hfp,← hfq]
    change F q * (∏ i ∈ A, F i) * F p = ((∏ i ∈ A, F i) * F p) * F q
    ring
  have hS (n : ℕ) : 0 < S n := prod_pos fun _ hi => factor_pos _ (Nat.mem_primeFactors.mp hi).1
  have hrr : (R:ℚ)/D*p = q := by
    rw [div_mul_eq_mul_div,div_eq_iff hD'.ne',show R = T*q from rfl, Nat.cast_mul,← ht']
    ring
  let r := (d:ℚ)/D
  have hr : 0 < r := by unfold r; positivity
  change S d / (2*(p:ℚ)+r) ≤ max (S (2*D) / (2*(p:ℚ)+ (↑(2*D : ℕ):ℚ)/D))
    (S R / (2*(p:ℚ)+(R:ℚ)/D))
  rcases alternatives hp hp5 hq hnext hd he hne with h | ⟨_,_,h1,h2'⟩
  · apply le_max_of_le_left
    rw [hs, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hD'.ne']
    change S d / S D * (2*(p:ℚ)+2) ≤ 2*p+r at h
    rw [div_mul_eq_mul_div,div_le_iff₀ (hS D),mul_comm _ (S D)] at h
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr h
  · apply le_max_of_le_right
    have hle : (R:ℚ)/D ≤ r := by
      apply le_of_mul_le_mul_right _ P
      exact hrr.le.trans h1
    have hl : S d ≤ S R := by
      change S d / S D * (((p:ℚ)-1)/(p-2)) ≤ ((q:ℚ)-1)/(q-2) at h2'
      rw [div_mul_eq_mul_div,div_le_iff₀ (hS D),mul_comm _ (S D),← heq] at h2'
      exact le_of_mul_le_mul_right h2' (div_pos (by linarith) P2)
    exact div_le_div₀ (hS R).le hl (by positivity) (by linarith)

lemma slack {p w r : ℚ} (hp : 5 ≤ p) (hr : 0 < r)
    (h : w * (2*p+2) ≤ 2*p+r ∨
      (1 < r ∧ r < 2 ∧ p+2 ≤ r*p ∧ w*((p-1)/(p-2)) ≤ (p+2-1)/(p+2-2))) :
    w * (2*p+1) * (1 + if 1 < r ∧ r < 2 then 1/p^2 else 1/(8*p)) ≤
      (1-1/(2*p^2)) * (2*p+r) := by
  have P : 0 < p := by linarith
  have P2 : 0 < p-2 := by linarith
  have hc : 0 ≤ 1-1/(2*p^2) := by field_simp; nlinarith
  rcases h with h|⟨h1,h2,_,h⟩
  · have H : (2*p+1) * (1 + if 1 < r ∧ r < 2 then 1/p^2 else 1/(8*p)) ≤
        (1-1/(2*p^2)) * (2*p+2) := by
      split <;> field_simp <;> nlinarith
    apply le_of_mul_le_mul_right _ (show 0 < 2*p+2 by positivity)
    let e := (1 + if 1 < r ∧ r < 2 then 1/p^2 else 1/(8*p))
    have he : 0 < e := by unfold e; split <;> positivity
    calc
      _ = (w * (2*p+2)) * ((2*p+1) * e) := by unfold e; ring
      _ ≤ (2*p+r) * ((1-1/(2*p^2)) * (2*p+2)) :=
        mul_le_mul h H (by positivity) (by positivity)
      _ = _ := by ring
  · rw [if_pos ⟨h1,h2⟩]
    have hww : w ≤ 1-2/p^2 := by
      apply le_of_mul_le_mul_right _ (div_pos (by linarith : 0 < p-1) P2)
      apply h.trans
      rw [show p+2-2 = p by ring]
      field_simp
      nlinarith
    have H : w * (1+1/p^2) ≤ 1-1/(2*p^2) := by
      apply le_trans (mul_le_mul_of_nonneg_right hww (by positivity : 0 ≤ 1+1/p^2))
      field_simp
      nlinarith
    rw [mul_right_comm]
    exact mul_le_mul H (by linarith) (by positivity) hc

lemma transfer {p W V M m c r : ℚ} (hp : 5 ≤ p) (hr : 0 < r)
    (hV : 0 < V) (hc : 0 ≤ c)
    (hlo : c * V * (1-1/(2*p^2)) ≤ M * (2*p+1))
    (hhi : m * (2*p+r) ≤ c * W * (1 + if 1 < r ∧ r < 2 then 1/p^2 else 1/(8*p)))
    (hs : W/V * (2*p+1) * (1 + if 1 < r ∧ r < 2 then 1/p^2 else 1/(8*p)) ≤
      (1-1/(2*p^2)) * (2*p+r)) : m ≤ M := by
  let e := 1 + if 1 < r ∧ r < 2 then 1/p^2 else 1/(8*p)
  have P : 0 < p := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < (2*p+r)*(2*p+1) by positivity)
  calc
    _ = m * (2*p+r) * (2*p+1) := by ring
    _ ≤ c * W * e * (2*p+1) := mul_le_mul_of_nonneg_right hhi (by positivity)
    _ = c * V * (W/V * (2*p+1) * e) := by field_simp
    _ ≤ c * V * ((1-1/(2*p^2)) * (2*p+r)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = c * V * (1-1/(2*p^2)) * (2*p+r) := by ring
    _ ≤ M * (2*p+1) * (2*p+r) := mul_le_mul_of_nonneg_right hlo (by positivity)
    _ = _ := by ring

-- Reuse of my finite gap inequalities from PR 302389.
/-- A sharp lower bound for the total length of a multiset of positive
even integers when each value occurs at most m times. -/
theorem capacity {α : Type*} (A : Finset α) (g : α → ℕ) {m : ℕ} (hm : 0 < m)
    (pos : ∀ i ∈ A, 0 < g i) (even : ∀ i ∈ A, 2 ∣ g i)
    (cap : ∀ d, (A.filter fun i => g i = d).card ≤ m) :
    A.card^2 + m*A.card ≤ m * ∑ i ∈ A, g i := by
  classical
  have count (L : ℕ) : (A.filter fun i => g i ≤ 2*L).card ≤ L*m := by
    have sub : (A.filter fun i => g i ≤ 2*L) ⊆
        (range L).biUnion fun d => A.filter fun i => g i = 2*(d+1) := by
      intro i hi
      obtain ⟨hi,hg⟩ := mem_filter.mp hi
      obtain ⟨d,hd⟩ := even i hi
      have := pos i hi
      exact mem_biUnion.mpr ⟨d-1,mem_range.mpr (by omega),mem_filter.mpr ⟨hi,by omega⟩⟩
    refine ((card_le_card sub).trans card_biUnion_le).trans ?_
    simpa using sum_le_sum (s:=range L) (fun d _ => cap (2*(d+1)))
  have deficit (L : ℕ) : (∑ i ∈ A, (2*(L+1)-g i)) ≤ L*(L+1)*m := by
    induction L with
    | zero =>
      have van : ∀ i ∈ A, 2*(0+1)-g i = 0 := by
        intro i hi
        have := pos i hi
        have := even i hi
        omega
      rw [sum_eq_zero van]
      omega
    | succ L ih =>
      have step (i) (hi : i ∈ A) :
          2*(L+1+1)-g i = (2*(L+1)-g i) + 2*(if g i ≤ 2*(L+1) then 1 else 0) := by
        have := even i hi
        split <;> omega
      rw [sum_congr rfl step,sum_add_distrib,← mul_sum,← card_filter]
      nlinarith only [ih,count (L+1)]
  let L := A.card/m
  have lo : L*m ≤ A.card := Nat.div_mul_le_self _ _
  have hi : A.card ≤ (L+1)*m := by
    have := Nat.mod_lt A.card hm
    have q := Nat.mod_add_div A.card m
    rw [add_mul,one_mul,mul_comm L m]
    unfold L
    omega
  have pay := sum_le_sum (s:=A) fun i _ =>
    (show 2*(L+1) ≤ g i + (2*(L+1)-g i) by omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib] at pay
  have paid := pay.trans (Nat.add_le_add_left (deficit L) _)
  have r := Nat.mul_le_mul_left m paid
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le lo
  rw [hb] at hi r ⊢
  nlinarith only [r,Nat.mul_le_mul_left b hi]

theorem quadratic {m n k S D : ℕ} (hm : 0 < m) (hk : 0 < k)
    (bound : n^2+m*n ≤ m*S) :
    4*(n+k*m)^2*(D+k*(k-1)) ≤
      (S+m*D+(2*k-1)*(n+k*m))^2 := by
  let N := n+k*m
  let G := D+k*(k-1)
  let H := S+m*D+(2*k-1)*N
  have b : N^2 + m^2*G ≤ m*H := by
    unfold G H N
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 1+j-1=j by omega,show 2*(1+j)-1=1+2*j by omega]
    nlinarith only [bound]
  change 4*N^2*G ≤ H^2
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < m^2)
  have am (x y : ℕ) : 2*x*y ≤ x^2+y^2 := by
    rcases le_total x y with h|h
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h; nlinarith
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h; nlinarith
  nlinarith only [Nat.pow_le_pow_left b 2,am (N^2) (m^2*G)]

/-- Bound the combined sizes of any k tied modes. -/
theorem tied {α : Type*} (A : Finset α) (g : α → ℕ) {m : ℕ} (hm : 0 < m)
    (pos : ∀ i ∈ A, 0 < g i) (even : ∀ i ∈ A, 2 ∣ g i)
    (cap : ∀ d, (A.filter fun i => g i = d).card ≤ m)
    (T : Finset ℕ) (ne : T.Nonempty)
    (attain : ∀ d ∈ T, (A.filter fun i => g i = d).card = m) :
    4*A.card^2*((∑ d ∈ T,d)+T.card*(T.card-1)) ≤
      ((∑ i ∈ A,g i)+(2*T.card-1)*A.card)^2 := by
  let J := A.filter fun i => g i ∈ T
  let B := A.filter fun i => g i ∉ T
  have mp : ∀ i ∈ J, g i ∈ T := fun i hi => (mem_filter.mp hi).2
  have fib (d) (hd : d ∈ T) : (J.filter fun i => g i = d).card = m := by
    rw [← attain d hd]
    congr 1
    ext i
    simp only [J,mem_filter]
    grind
  have cnt : J.card = T.card*m := by
    have e := sum_fiberwise_of_maps_to mp (fun _ => (1:ℕ))
    simp only [sum_const,smul_eq_mul,mul_one] at e
    rw [← e,sum_congr rfl fib,sum_const,smul_eq_mul]
  have mass : (∑ i ∈ J, g i) = m * ∑ d ∈ T, d := by
    rw [← sum_fiberwise_of_maps_to mp g,mul_sum]
    refine sum_congr rfl fun d hd => ?_
    rw [sum_congr rfl (fun i hi => (mem_filter.mp hi).2 : ∀ i ∈ J.filter (fun i => g i = d), g i = d),
      sum_const,smul_eq_mul,fib d hd]
  have c : A.card = B.card + T.card*m := by
    rw [← cnt,add_comm]
    exact (card_filter_add_card_filter_not (s:=A) fun i => g i ∈ T).symm
  have s : (∑ i ∈ A, g i) = (∑ i ∈ B, g i) + m * ∑ d ∈ T, d := by
    rw [← mass,add_comm]
    exact (sum_filter_add_sum_filter_not A (fun i => g i ∈ T) g).symm
  have sub : B ⊆ A := filter_subset _ _
  have small := capacity B g hm (fun i hi => pos i (sub hi)) (fun i hi => even i (sub hi))
    (fun d => (card_le_card (filter_subset_filter _ sub)).trans (cap d))
  rw [c,s]
  exact quadratic hm (card_pos.mpr ne) small

/-- Count gaps after the exceptional gap 1, using the index just after 2. -/
theorem tally (n d : ℕ) :
    gapCount (Nat.nth Nat.Prime (n+1)) d =
      ((range n).filter fun i => Nat.nth Nat.Prime (i+2)-Nat.nth Nat.Prime (i+1)=d).card
      + if 1=d then 1 else 0 := by
  let P := Nat.nth Nat.Prime
  have inc : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hsize : n+1+2 ≤ P (n+1) := Nat.add_two_le_nth_prime _
  have fe : ((range (P (n+1))).filter fun i => P (i+1) ≤ P (n+1) ∧ P (i+1)-P i = d) =
      ((range (n+1)).filter fun i => P (i+1)-P i=d) := by
    ext i
    simp only [mem_filter,mem_range,inc.le_iff_le]
    omega
  unfold gapCount
  change ((range (P (n+1))).filter fun i => P (i+1) ≤ P (n+1) ∧ P (i+1)-P i = d).card = _
  rw [fe,card_filter,sum_range_succ',card_filter]
  simp only [P,Nat.zero_add,Nat.nth_prime_one_eq_three,Nat.nth_prime_zero_eq_two]

theorem gaps_even (i : ℕ) : 0 < Nat.nth Nat.Prime (i+2) - Nat.nth Nat.Prime (i+1) ∧
    2 ∣ Nat.nth Nat.Prime (i+2) - Nat.nth Nat.Prime (i+1) := by
  have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self (i+1))
  have a := (Nat.prime_nth_prime (i+1)).eq_two_or_odd
  have b := (Nat.prime_nth_prime (i+2)).eq_two_or_odd
  have := Nat.add_two_le_nth_prime (i+1)
  change Nat.nth Nat.Prime (i+1) < Nat.nth Nat.Prime (i+2) at inc
  omega

theorem total (n : ℕ) :
    (∑ i ∈ range n, (Nat.nth Nat.Prime (i+2) - Nat.nth Nat.Prime (i+1))) =
      Nat.nth Nat.Prime (n+1)-3 := by
  have mono : Monotone (fun i : ℕ => Nat.nth Nat.Prime (i+1)) :=
    fun _ _ h => (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  simpa only [Nat.zero_add,Nat.nth_prime_one_eq_three] using sum_range_tsub mono n

/-- An unconditional simultaneous bound at every prime cutoff.
Here n counts the gaps between odd primes. -/
theorem joint (n : ℕ) (T : Finset ℕ) (ne : T.Nonempty)
    (wins : ∀ d ∈ T, 1 < d ∧ IsJumpingChampion (Nat.nth Nat.Prime (n+1)) d) :
    4*n^2*((∑ d ∈ T,d)+T.card*(T.card-1)) ≤
      (Nat.nth Nat.Prime (n+1)-3+(2*T.card-1)*n)^2 := by
  let x := Nat.nth Nat.Prime (n+1)
  let g (i : ℕ) := Nat.nth Nat.Prime (i+2)-Nat.nth Nat.Prime (i+1)
  obtain ⟨d,hd⟩ := ne
  obtain ⟨_,pos,cap⟩ := wins d hd
  have ub (b) : ((range n).filter fun i => g i=b).card ≤ gapCount x d := by
    have := cap b
    rw [tally n b] at this
    exact (Nat.le_add_right _ _).trans this
  have eq (b) (hb : b ∈ T) : ((range n).filter fun i => g i=b).card = gapCount x d := by
    obtain ⟨hi,_,win⟩ := wins b hb
    have ge := win d
    rw [tally n b,if_neg (by omega : ¬1=b),add_zero] at ge
    exact le_antisymm (ub b) ge
  have h := tied (range n) g pos (fun i _ => (gaps_even i).1) (fun i _ => (gaps_even i).2)
    ub T ⟨d,hd⟩ eq
  unfold g at h
  rwa [card_range,total] at h

theorem single (n d : ℕ) (hd : 1 < d) (win : IsJumpingChampion (Nat.nth Nat.Prime (n+1)) d) :
    4*n^2*d ≤ (Nat.nth Nat.Prime (n+1)-3+n)^2 := by
  simpa using joint n {d} (by simp) (by simpa using And.intro hd win)

theorem advance (n d : ℕ) :
    gapCount (Nat.nth Nat.Prime (n+2)) d =
      gapCount (Nat.nth Nat.Prime (n+1)) d +
        if Nat.nth Nat.Prime (n+2)-Nat.nth Nat.Prime (n+1) = d then 1 else 0 := by
  rw [tally (n+1),tally n,card_filter,card_filter,sum_range_succ]
  omega

theorem gap_le {x d : ℕ} (h : 0 < gapCount x d) : d ≤ x := by
  obtain ⟨i,hi⟩ := card_pos.mp h
  obtain ⟨_,u,v⟩ := mem_filter.mp hi
  omega

theorem frequent {n e : ℕ} (he : 2 ≤ gapCount (Nat.nth Nat.Prime (n+1)) e) :
    1 < e ∧ 2 ∣ e := by
  rw [tally] at he
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 <
    ((range n).filter fun i => Nat.nth Nat.Prime (i+2)-Nat.nth Nat.Prime (i+1)=e).card by
      split at he <;> omega)
  have := (mem_filter.mp hi).2
  obtain ⟨a,b⟩ := gaps_even i
  omega

theorem twos (n : ℕ) (hn : 2 ≤ n) : 2 ≤ gapCount (Nat.nth Nat.Prime (n+1)) 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [advance 1,advance 0,tally 0]
    norm_num [Nat.nth_prime_one_eq_three,Nat.nth_prime_two_eq_five,Nat.nth_prime_three_eq_seven]
  | succ n _ ih =>
    rw [advance n]
    omega

/-- Lower estimate at one prime cutoff in a unit window on the log scale. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → ∃ n : ℕ, 2 ≤ n ∧
  let x := Nat.nth Nat.Prime (n+1)
  let D := primorial p
  let L : ℝ := 2*(p:ℝ)*D
  let S := fun m : ℕ => ∏ i ∈ m.primeFactors, if i = 2 then (1:ℚ) else ((i:ℚ)-1)/(i-2)
  L ≤ Real.log x ∧ Real.log x ≤ L+1 ∧
  (gapCount x 2 : ℚ) * (2*p) * S D * (1-1/(2*(p:ℚ)^2)) ≤
    (gapCount x D : ℚ) * (2*p+1)

/-- Coarser estimate outside the open interval (D,2D). -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n : ℕ, 2 ≤ n →
  let x := Nat.nth Nat.Prime (n+1)
  let D := primorial p
  let L : ℝ := 2*(p:ℝ)*D
  let S := fun m : ℕ => ∏ i ∈ m.primeFactors, if i = 2 then (1:ℚ) else ((i:ℚ)-1)/(i-2)
  L ≤ Real.log x → Real.log x ≤ L+1 →
  ∀ d : ℕ, 1 < d → 2 ∣ d → (d < D ∨ 2*D ≤ d) →
    4*n^2*d ≤ (x-3+n)^2 →
    (gapCount x d : ℚ) * (2*p+(d:ℚ)/D) ≤
      (gapCount x 2 : ℚ) * (2*p) * S d * (1+1/(8*(p:ℚ)))

/-- Finer estimate only between D and 2D. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n : ℕ, 2 ≤ n →
  let x := Nat.nth Nat.Prime (n+1)
  let D := primorial p
  let L : ℝ := 2*(p:ℝ)*D
  let S := fun m : ℕ => ∏ i ∈ m.primeFactors, if i = 2 then (1:ℚ) else ((i:ℚ)-1)/(i-2)
  L ≤ Real.log x → Real.log x ≤ L+1 →
  ∀ d : ℕ, 1 < d → 2 ∣ d → (D < d ∧ d < 2*D) →
    4*n^2*d ≤ (x-3+n)^2 →
    (gapCount x d : ℚ) * (2*p+(d:ℚ)/D) ≤
      (gapCount x 2 : ℚ) * (2*p) * S d * (1+1/(p:ℚ)^2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a121069_R1.H2 := by
  intro h₁ h₂ h₃ p hp hp5
  obtain ⟨n,hn,lo,hi,hl⟩ := h₁ p hp hp5
  let x := Nat.nth Nat.Prime (n+1)
  let D := primorial p
  let S := fun m : ℕ => ∏ i ∈ m.primeFactors, if i = 2 then (1:ℚ) else ((i:ℚ)-1)/(i-2)
  have hD : 0 < D := primorial_pos p
  have P : (5:ℚ) ≤ p := by exact_mod_cast hp5
  have hD' : (0:ℚ) < D := by positivity
  obtain ⟨d,_,hb⟩ := exists_max_image (range (x+1)) (gapCount x) (by simp)
  have cap (i : ℕ) : gapCount x i ≤ gapCount x d := by
    by_cases h : 0 < gapCount x i
    · exact hb i (mem_range.mpr (Nat.lt_succ_of_le (gap_le h)))
    · omega
  have hm := (twos n hn).trans (cap 2)
  obtain ⟨hd,he⟩ := frequent hm
  have win : IsJumpingChampion x d := ⟨by omega,cap⟩
  refine ⟨x,Nat.prime_nth_prime _,?_⟩
  by_cases hne : d = D
  · change IsJumpingChampion x D
    rw [← hne]
    exact win
  have bound := single n d hd win
  have hnext : ∀ i : ℕ, i.Prime → p < i → p+2 ≤ i := by
    intro i hi hip
    have := hi.eq_two_or_odd
    have := hp.eq_two_or_odd
    omega
  have hpos : 0 < d := by omega
  have hr : 0 < (d:ℚ)/D := by positivity
  have ha := alternatives hp hp5 le_rfl hnext hpos he hne
  push_cast at ha
  have hsl := slack P hr ha
  have hc : 0 < S D := prod_pos fun i h => factor_pos i (Nat.mem_primeFactors.mp h).1
  have hupper : (gapCount x d : ℚ) * (2*p+(d:ℚ)/D) ≤
      (gapCount x 2 : ℚ) * (2*p) * S d *
        (1 + if 1 < (d:ℚ)/D ∧ (d:ℚ)/D < 2 then 1/(p:ℚ)^2 else 1/(8*(p:ℚ))) := by
    have iff' : (1 < (d:ℚ)/D ∧ (d:ℚ)/D < 2) ↔ (D < d ∧ d < 2*D) := by
      rw [lt_div_iff₀ hD', div_lt_iff₀ hD',one_mul]
      norm_cast
    split
    · rename_i h
      exact h₃ p hp hp5 n hn lo hi d hd he (iff'.mp h) bound
    · rename_i h
      have := mt iff'.mpr h
      exact h₂ p hp hp5 n hn lo hi d hd he (by omega) bound
  have ht : (gapCount x d:ℚ) ≤ gapCount x D := transfer P hr hc (by positivity) hl hupper hsl
  have hs : gapCount x d ≤ gapCount x D := by exact_mod_cast ht
  exact ⟨win.1.trans_le hs,fun i => (cap i).trans hs⟩

end OMA.R_oeis_a121069_R1_H2_R1
