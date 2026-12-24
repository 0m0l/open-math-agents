import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1

/-
# Five large primes after 3⁴ · 5² · 13

We prove the uniform result for five increasing prime powers after
B = 26325, all five primes larger than 600. Size forces exponent one,
the first prime below 2100 and the last below 300000.
Distinct divisors of B represent all sums in [12,26000] and all
positive even numbers below 12 except 2. The interval grows by
adjoining each prime. Deleting the last prime yields a deficient
proper divisor, so the excess is within the new upper endpoint.
An excess of 2 is impossible modulo 3. Indeed σ(B) ≡ 2 and each
of the five successors is either 0 or 2 modulo 3, so their product
times σ(B) can only be 0 or 1.

Reference: W. Fang, arXiv:2207.12906, Theorem 1.1 and Proposition 3.1.
-/

namespace FiveTail

open Finset ArithmeticFunction

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L16-L17 (via LTS Wiki)
def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L34-L34 (via LTS Wiki)
def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L36-L38 (via LTS Wiki)
def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L40-L63 (via LTS Wiki)
lemma testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [Finset.sum_insert hnot, hs]
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L65-L67 (via LTS Wiki)
def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := (1 <<< (b + 1 - a)) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L69-L79 (via LTS Wiki)
lemma cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb


lemma extend {m q L U : ℕ} (hm : 0 < m) (hq : q.Prime) (hc : q.Coprime m)
    (hL : 0 < L) (hw : (q+1)*L ≤ U) (h : Covered m.divisors L U) :
    Covered (m*q).divisors L (U*q) := by
  intro x hl hu
  have pos := hq.pos
  have sub := Nat.divisors_subset_of_dvd (Nat.mul_pos hm pos).ne' (dvd_mul_right m q)
  by_cases small : x ≤ U
  · obtain ⟨s, hs, he⟩ := h x hl small
    exact ⟨s, hs.trans sub, he⟩
  let a := (x-L) % q + L
  let b := (x-L) / q
  have high : q+L ≤ U := by
    rw [add_mul, one_mul] at hw
    exact (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hL) _).trans hw
  obtain ⟨s, hs, se⟩ := h a (Nat.le_add_left ..)
    (by dsimp [a]; have := Nat.mod_lt (x-L) pos; omega)
  have low : L ≤ b := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [mul_comm]
    rw [add_mul, one_mul] at hw
    omega
  have up : b ≤ U := by
    apply (Nat.div_le_iff_le_mul pos).mpr
    omega
  obtain ⟨t, ht, te⟩ := h b low up
  have disj : Disjoint s (t.image (q*·)) := by
    rw [disjoint_left]
    intro d hd hmem
    obtain ⟨i, _, rfl⟩ := mem_image.mp hmem
    exact hq.coprime_iff_not_dvd.mp hc ((dvd_mul_right q i).trans (Nat.mem_divisors.mp (hs hd)).1)
  refine ⟨s ∪ t.image (q*·), union_subset (hs.trans sub) ?_, ?_⟩
  · intro d hd
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
    rw [Nat.mem_divisors, mul_comm q]
    exact ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp (ht hi)).1 q, (Nat.mul_pos hm pos).ne'⟩
  · rw [sum_union disj, sum_image (mul_right_injective₀ pos.ne').injOn, se,
      ← mul_sum, te]
    dsimp [a,b]
    have := Nat.mod_add_div (x-L) q
    omega

lemma prime_divisor_sum {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  simpa [sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) hp

lemma omit_excess {n d E : ℕ} (hn : 0 < n) (hd : d ∣ n) (hl : E < n)
    (hx : E + 2*n = sigma 1 n) (hs : ∃ s ⊆ d.divisors, ∑ i ∈ s, i = E) :
    n.Pseudoperfect := by
  obtain ⟨s, hsub, hsum⟩ := hs
  have h : s ⊆ n.properDivisors := by
    intro i hi
    have hle : i ≤ ∑ j ∈ s, j := single_le_sum (fun j _ => Nat.zero_le j) hi
    exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp (hsub hi)).1.trans hd,
      hle.trans_lt (hsum ▸ hl)⟩
  refine ⟨hn, n.properDivisors \ s, sdiff_subset, ?_⟩
  have htotal := sum_sdiff (f := fun i : ℕ => i) h
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hx
  omega

/-- Only small divisors are needed to start the interval. -/
def seed : List ℕ :=
  [1,3,5,9,13,15,25,27,39,45,65,75,81,117,135,195,225,
   325,351,405,585,675,975,1053,1755,2025,2925,5265,8775]

lemma seed_mem : seed.toFinset ⊆ Nat.divisors 26325 := by
  have h : ∀ d ∈ seed, d ∣ 26325 := by decide +kernel
  intro d hd
  exact Nat.mem_divisors.mpr ⟨h d (List.mem_toFinset.mp hd), by decide⟩

lemma seed_cover : Covered (Nat.divisors 26325) 12 26000 := by
  have c := cover_of_bitIntervalOk (ds := seed) (a := 12) (b := 26000)
    (by decide +kernel) (by decide +kernel)
  intro x lo hi
  obtain ⟨t, ht, he⟩ := c x lo hi
  exact ⟨t, ht.trans seed_mem, he⟩

lemma seed_low {x : ℕ} (hx : 0 < x) (hl : x < 12) (hev : 2 ∣ x) (h₂ : x ≠ 2) :
    ∃ t ⊆ Nat.divisors 26325, ∑ i ∈ t, i = x := by
  have small : ∀ i : Fin 12, 0 < i.val → 2 ∣ i.val → i.val ≠ 2 →
      (subsetBits seed).testBit i.val = true := by decide +kernel
  obtain ⟨t, ht, he⟩ := testBit_subsetBits (ds := seed) (by decide +kernel)
    (small ⟨x, hl⟩ hx hev h₂)
  exact ⟨t, ht.trans seed_mem, he⟩

lemma base_sigma : sigma 1 26325 = 52514 := by
  rw [show (26325:ℕ) = 3^4*5^2*13 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^4*5^2) 13),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^4) (5^2)),
    sigma_one_apply_prime_pow Nat.prime_three, sigma_one_apply_prime_pow Nat.prime_five,
    prime_divisor_sum (by decide : Nat.Prime 13)]
  decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9baac9f7a8bb6649fe359ca4440551ce4a46860e/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H2.R2.H3.R1.H2.lean#L443-L455 (via LTS Wiki)
private lemma no_large_prime_dvd_26325 :
    ∀ p : ℕ, p.Prime → 13 < p → ¬ p ∣ 26325 := by
  intro p hp h13 hd
  have h26325 : 26325 = 3 ^ 4 * (5 ^ 2 * 13) := by norm_num
  rw [h26325] at hd
  rcases hp.dvd_mul.mp hd with h3 | h513
  · have : p = 3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow h3) |>.resolve_left hp.ne_one
    omega
  · rcases hp.dvd_mul.mp h513 with h5 | h13d
    · have : p = 5 := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp (hp.dvd_of_dvd_pow h5) |>.resolve_left hp.ne_one
      omega
    · have : p = 13 := (Nat.dvd_prime (by decide : Nat.Prime 13)).mp h13d |>.resolve_left hp.ne_one
      omega

lemma base_coprime {p : ℕ} (hp : p.Prime) (lo : 600 < p) : p.Coprime 26325 :=
  hp.coprime_iff_not_dvd.mpr (no_large_prime_dvd_26325 p hp (by omega))

/-- Keep the divisor sum together with the interval of subset sums
as each of the five remaining primes is adjoined. -/
structure Pack (n S U : ℕ) : Prop where
  pos : 0 < n
  value : sigma 1 n = S
  sums : Covered n.divisors 12 U

lemma Pack.add {n S U p : ℕ} (h : Pack n S U) (hp : p.Prime) (hc : p.Coprime n)
    (room : (p+1)*12 ≤ U) : Pack (n*p) (S*(p+1)) (U*p) where
  pos := Nat.mul_pos h.pos hp.pos
  value := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hc.symm, h.value, prime_divisor_sum hp]
  sums := extend h.pos hp hc (by decide) room h.sums

lemma discard {m S U q : ℕ} (hm : Pack m S U) (hq : q.Prime) (hc : q.Coprime m)
    (hroom : (q+1)*12 ≤ U) (hu : 2*m ≤ U*q)
    (hw : (m*q).Weird) (hd : ∀ d ∈ (m*q).properDivisors, d.Deficient) :
    ∃ E : ℕ, 0 < E ∧ E < 12 ∧ E + 2*(m*q) = S*(q+1) := by
  have pack := hm.add hq hc hroom
  have hdef := hd m (Nat.mem_properDivisors.mpr
    ⟨dvd_mul_right m q, by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hm.pos⟩)
  have sl : S < 2*m := by
    rw [← hm.value, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hdef
    omega
  have high : 2*(m*q) < S*(q+1) := by
    rw [← pack.value, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have ha := hw.1
    unfold Nat.Abundant at ha
    omega
  let E := S*(q+1) - 2*(m*q)
  have hE : E + 2*(m*q) = S*(q+1) := Nat.sub_add_cancel high.le
  have low : E < 2*m := by
    have step := Nat.mul_le_mul_right q sl.le
    rw [mul_add, mul_one, ← mul_assoc] at hE
    omega
  have below : E < m*q := low.trans_le (by simpa [mul_comm] using Nat.mul_le_mul_left m hq.two_le)
  refine ⟨E, by omega, ?_, hE⟩
  by_contra! hn
  exact hw.2 (omit_excess pack.pos (dvd_refl _) below (hE.trans pack.value.symm)
    (pack.sums E hn (low.le.trans hu)))

/-- Appending a large prime either makes the divisor sum zero modulo three
or multiplies its nonzero residue by two. -/
lemma step_mod {n p e : ℕ} (hp : p.Prime) (lo : 600 < p) (h : n%3 = 0 ∨ n%3 = e) :
    (n*(p+1))%3 = 0 ∨ (n*(p+1))%3 = (e*2)%3 := by
  have h₀ : ¬3 ∣ p := by
    intro d
    rcases (Nat.dvd_prime hp).mp d with hd | hd <;> omega
  rw [Nat.mul_mod]
  rcases h with h | h
  · simp [h]
  rcases (show (p+1)%3 = 0 ∨ (p+1)%3 = 2 by omega) with h₁ | h₁
  · simp [h₁]
  · exact Or.inr (by rw [h, h₁])

lemma no_two {P p q r s : ℕ} (hP : P.Prime) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (lo : 600 < P) (Pp : P < p) (pq : p < q)
    (qr : q < r) (rs : r < s)
    (he : 2 + 2*(26325*P*p*q*r*s) = 52514*(P+1)*(p+1)*(q+1)*(r+1)*(s+1)) : False := by
  have a := step_mod hP lo (show 52514%3 = 0 ∨ 52514%3 = 2 by decide)
  have b := step_mod hp (by omega) a
  have c := step_mod hq (by omega) b
  have d := step_mod hr (by omega) c
  have e := step_mod hs (by omega) d
  rw [← he] at e
  simp only [mul_assoc] at e
  omega

lemma squarefree {P p q r s : ℕ} (hP : P.Prime) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (lo : 600 < P) (Pp : P < p) (pq : p < q)
    (qr : q < r) (rs : r < s)
    (size : 26325*P*p*q*r*s < 10^21) (hw : (26325*P*p*q*r*s).Weird)
    (hd : ∀ x ∈ (26325*P*p*q*r*s).properDivisors, x.Deficient) : False := by
  have upper : P < 2100 := by
    by_contra! h
    have bad := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 26325 h) (show 2100 ≤ p by omega)) (show 2100 ≤ q by omega))
      (show 2100 ≤ r by omega)) (show 2100 ≤ s by omega)).trans_lt size
    exact absurd bad (by decide)
  have lower : 26325*600*600*600*600 ≤ 26325*P*p*q*r := by
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ lo.le)
      (by omega)) (by omega)) (by omega)
  have cap : s < 300000 := by
    have := (Nat.mul_le_mul_right s lower).trans_lt size
    omega
  have c₀ : Pack 26325 52514 26000 := ⟨by decide, base_sigma, seed_cover⟩
  have c₁ := c₀.add hP (base_coprime hP lo) (by omega)
  have c₂ := c₁.add hp ((base_coprime hp (by omega)).mul_right
    ((Nat.coprime_primes hp hP).mpr Pp.ne')) (by omega)
  have c₃ := c₂.add hq (((base_coprime hq (by omega)).mul_right
    ((Nat.coprime_primes hq hP).mpr (by omega))).mul_right ((Nat.coprime_primes hq hp).mpr pq.ne'))
    (by have := Nat.mul_le_mul_left (26000*P) (show 1 ≤ p by omega); omega)
  have cr : r.Coprime (26325*P*p*q) := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨base_coprime hr (by omega), (Nat.coprime_primes hr hP).mpr (by omega)⟩,
      (Nat.coprime_primes hr hp).mpr (by omega)⟩, (Nat.coprime_primes hr hq).mpr qr.ne'⟩
  have room : (r+1)*12 ≤ 26000*P*p*q := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 26000 lo.le)
      (show 1 ≤ p by omega)) (show 1 ≤ q by omega)
    omega
  have c₄ := c₃.add hr cr room
  have cs : s.Coprime (26325*P*p*q*r) := by
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨base_coprime hs (by omega), (Nat.coprime_primes hs hP).mpr (by omega)⟩,
      (Nat.coprime_primes hs hp).mpr (by omega)⟩, (Nat.coprime_primes hs hq).mpr (by omega)⟩,
      (Nat.coprime_primes hs hr).mpr rs.ne'⟩
  have room' : (s+1)*12 ≤ 26000*P*p*q*r := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 26000 lo.le)
      (show 1 ≤ p by omega)) (show 1 ≤ q by omega)) (show 1 ≤ r by omega)
    omega
  have hu : 2*(26325*P*p*q*r) ≤ 26000*P*p*q*r*s := by
    have h := Nat.mul_le_mul_left (26000*P*p*q*r) (show 600 ≤ s by omega)
    apply le_trans _ h
    have := Nat.zero_le (P*p*q*r)
    nlinarith only [this]
  obtain ⟨E, hpos, hsmall, he⟩ := discard c₄ hs cs room' hu hw hd
  have ev : 2 ∣ E := by
    simp only [mul_assoc] at he
    omega
  have h₂ : E ≠ 2 := by
    rintro rfl
    exact no_two hP hp hq hr hs lo Pp pq qr rs he
  have hn : 0 < 26325*P*p*q*r*s := Nat.mul_pos c₄.pos hs.pos
  have div : 26325 ∣ 26325*P*p*q*r*s := by
    simp only [mul_assoc]
    exact dvd_mul_right _ _
  have hl : E < 26325*P*p*q*r*s := by
    have := Nat.le_of_dvd hn div
    omega
  exact hw.2 (omit_excess hn div hl (he.trans (c₄.add hs cs room').value.symm)
    (seed_low hpos hsmall ev h₂))

/-- The size bound forces all five exponents to be one. -/
lemma five {P p q r s a b c d e : ℕ} (hP : P.Prime) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (lo : 600 < P) (Pp : P < p) (pq : p < q)
    (qr : q < r) (rs : r < s) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) (size : 26325*P^a*p^b*q^c*r^d*s^e < 10^21)
    (hw : (26325*P^a*p^b*q^c*r^d*s^e).Weird)
    (hdef : ∀ x ∈ (26325*P^a*p^b*q^c*r^d*s^e).properDivisors, x.Deficient) : False := by
  have cut : a+b+c+d+e < 6 := by
    by_contra! h
    have bound : 26325*600^6 ≤ 26325*P^a*p^b*q^c*r^d*s^e := by
      apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 600) h))
      simp only [pow_add, ← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left lo.le a)) (Nat.pow_le_pow_left (by omega) b))
        (Nat.pow_le_pow_left (by omega) c)) (Nat.pow_le_pow_left (by omega) d))
        (Nat.pow_le_pow_left (by omega) e)
    exact absurd (bound.trans_lt size) (by decide)
  have ha' : a=1 := by omega
  have hb' : b=1 := by omega
  have hc' : c=1 := by omega
  have hd' : d=1 := by omega
  have he' : e=1 := by omega
  simp only [ha', hb', hc', hd', he', pow_one] at size hw hdef
  exact squarefree hP hp hq hr hs lo Pp pq qr rs size hw hdef

/-- The slot version with the first of the five primes specified. -/
def Case (P : ℕ) : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,4,true),(5,2,true),(13,1,true),(P,1,false)] (P+2) 4 (10^21)

lemma fixed (P : ℕ) (gt : 600 < P) : Case P := by
  intro xs ys hslots _
  obtain ⟨hx, hy, len⟩ := hslots
  obtain ⟨⟨u, i⟩, x₁, hi, hxs1, rfl⟩ := List.forall₂_cons_left_iff.mp hx
  obtain ⟨⟨v, j⟩, x₂, hj, hxs2, rfl⟩ := List.forall₂_cons_left_iff.mp hxs1
  obtain ⟨⟨w, k⟩, x₃, hk, hxs3, rfl⟩ := List.forall₂_cons_left_iff.mp hxs2
  obtain ⟨⟨t, a⟩, x₄, ha, hxs4, rfl⟩ := List.forall₂_cons_left_iff.mp hxs3
  obtain rfl := List.forall₂_nil_left_iff.mp hxs4
  obtain ⟨⟨p, b⟩, ⟨q, c⟩, ⟨r, d⟩, ⟨s, e⟩, rfl⟩ := List.length_eq_four.mp len
  dsimp only at hi hj hk ha
  obtain ⟨_, rfl, _, ei⟩ := hi
  obtain ⟨_, rfl, _, ej⟩ := hj
  obtain ⟨_, rfl, _, ek⟩ := hk
  obtain ⟨hP, rfl, hₐ, _⟩ := ha
  dsimp only [List.foldr] at hy
  obtain ⟨low, _, hp, _, hₐ₁, pq, _, hq, _, hₐ₂, qr, _, hr, _, hₐ₃, rs, _, hs, _, hₐ₄, _⟩ := hy
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← ei rfl, ← ej rfl, ← ek rfl, pow_one, ← mul_assoc,
    show (3:ℕ)^4*5^2*13 = 26325 by decide]
  exact five hP hp hq hr hs gt (by omega) (by omega) (by omega)
    (by omega) hₐ hₐ₁ hₐ₂ hₐ₃ hₐ₄

end FiveTail

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1.H3 := by
  exact ⟨FiveTail.fixed 661 (by decide), FiveTail.fixed 673 (by decide), FiveTail.fixed 691 (by decide)⟩
