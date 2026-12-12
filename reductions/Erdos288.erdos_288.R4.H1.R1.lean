import OMAReductions.R_Erdos288_erdos_288_R4

/-!
# Two independent residues for the complementary divisor

Write L = lcm(1,...,b) and v = L/c. The complementary divisor idea also
appears in the singleton variant R3. Here we recover v *twice*, using
disjoint sets of primes. The second recovery uses the two multiples p, 2p
of primes in (3b/7,b/2]. To justify it we bound the left endpoint and
show that every prime in (b/16,b] divides the denominator for large b.
The latter argument works with any fixed cutoff in place of 16.

H1 is a prime product estimate. H2 is a one-variable test involving only
natural numbers. Neither the left endpoint nor an integral harmonic sum
occurs in either question.
-/

namespace OMA.R_Erdos288_erdos_288_R4_H1_R1

open Finset

/-- A consequence of the prime number theorem. The logarithms of the two
sides, divided by b, tend to 1 and 15/16 + 1/14 respectively. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ b : ℕ, B ≤ b →
    let L := (Icc 1 b).lcm id
    let U := ∏ p ∈ (Ioc (b / 16) b).filter Nat.Prime, p
    let P := ∏ p ∈ (Ioc (b / 2) b).filter Nat.Prime, p
    let Q := ∏ p ∈ (Ioc (3 * b / 7) (b / 2)).filter Nat.Prime, p
    L < U * min P Q

/-- Only bounded endpoints give coincident positive residues whose common
value divides the part of L left after removing the primes above b/16. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ b : ℕ,
    let L := (Icc 1 b).lcm id
    let U := ∏ p ∈ (Ioc (b / 16) b).filter Nat.Prime, p
    let S := (Ioc (b / 2) b).filter Nat.Prime
    let T := (Ioc (3 * b / 7) (b / 2)).filter Nat.Prime
    let P := ∏ p ∈ S, p
    let Q := ∏ p ∈ T, p
    let r := P - (∑ p ∈ S, L / p) % P
    let s := Q - (∑ p ∈ T, (L / p + L / (2 * p))) % Q
    r = s → U * r ∣ L → b ≤ B

/-- The first a terms cost at most 3/4 + 1/(4a). If a > 3b/7,
the tail and the singleton cannot bring this up to one for large b. -/
lemma left_bound {a b c N : ℕ} (ha : 1 ≤ a) (hab : 2 * a ≤ b) (hbc : b < c)
    (hb : 100 ≤ b)
    (hs : (∑ x ∈ Icc a b, (x : ℚ)⁻¹) + (c : ℚ)⁻¹ = (N : ℚ)) :
    a ≤ 3 * b / 7 := by
  by_contra! h
  have hsplit : (∑ x ∈ Icc a (2 * a - 1), (x : ℚ)⁻¹) +
      (∑ x ∈ Icc (2 * a) b, (x : ℚ)⁻¹) = ∑ x ∈ Icc a b, (x : ℚ)⁻¹ := by
    have e : Icc a (2 * a - 1) = Ico a (2 * a) := by
      ext x
      simp only [mem_Icc, mem_Ico]
      omega
    rw [e, ← Ico_succ_right_eq_Icc, ← Ico_succ_right_eq_Icc]
    exact sum_Ico_consecutive _ (by omega) (by change 2 * a ≤ b + 1; omega)
  have hfirst := Erdos288.sum_range_inv_le a ha a (by omega)
  have e := Erdos288.H_eq_sum_range a (2 * a - 1)
  rw [show 2 * a - 1 + 1 - a = a by omega] at e
  rw [← e] at hfirst
  have htail := Erdos288.H_le_card_div (2 * a) b (by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat] at htail
  have ha' : (42 : ℚ) ≤ a := by exact_mod_cast (show 42 ≤ a by omega)
  have hpos : (0 : ℚ) < a := by linarith
  have hm : 3 * ((b + 1 - 2 * a : ℕ) : ℚ) ≤ (a : ℚ) + 3 := by
    exact_mod_cast (show 3 * (b + 1 - 2 * a) ≤ a + 3 by omega)
  have hc : (c : ℚ)⁻¹ ≤ 1 / a := by
    rw [one_div]
    exact inv_anti₀ hpos (by exact_mod_cast (show a ≤ c by omega))
  have hlt : (a : ℚ) / a - a * ((a : ℚ) - 1) / (4 * (a : ℚ)^2) +
      ((b + 1 - 2 * a : ℕ) : ℚ) / (2 * a) + 1 / a < 1 := by
    field_simp
    nlinarith
  have hn : (N : ℚ) < 1 := by linarith
  have hp := Erdos288.H_pos_nl2 a b ha (by omega)
  have hn' : (0 : ℚ) < N := by rw [← hs]; positivity
  have : N < 1 := by exact_mod_cast hn
  have : 0 < N := by exact_mod_cast hn'
  omega

/-- If a prime p has fewer than k multiples up to b, rescaling their
reciprocals by p k! gives a positive integer at most k k!. -/
lemma scaled_multiples {a b p k : ℕ} (ha : 1 ≤ a) (hab : 2 * a ≤ b)
    (hp : 0 < p) (hpb : p ≤ b) (hb : b < k * p) :
    let M := (Icc a b).filter (fun x => p ∣ x)
    ∃ t : ℕ, 0 < t ∧ t ≤ k * k.factorial ∧
      (t : ℚ) = p * (k.factorial : ℚ) * ∑ x ∈ M, (x : ℚ)⁻¹ := by
  intro M
  have hm : M.Nonempty := by
    refine ⟨p * (b / p), mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, Nat.mul_div_le b p⟩,
      dvd_mul_right _ _⟩⟩
    have h₁ := Nat.mod_add_div b p
    have h₂ := Nat.mod_lt b hp
    have h₃ := Nat.le_mul_of_pos_right p (Nat.div_pos hpb hp)
    omega
  have hx : ∀ x ∈ M, 0 < x ∧ p * (x / p) = x ∧ x / p ≤ k := by
    intro x h
    obtain ⟨hi, hd⟩ := mem_filter.mp h
    obtain ⟨hl, hu⟩ := mem_Icc.mp hi
    exact ⟨by omega, Nat.mul_div_cancel' hd,
      ((Nat.div_lt_iff_lt_mul hp).mpr (hu.trans_lt hb)).le⟩
  have hcard : M.card ≤ k := by
    have hsub : M.card ≤ (Icc 1 k).card := by
      apply card_le_card_of_injOn (fun x => x / p)
      · intro x h
        obtain ⟨hpos, he, hk⟩ := hx x h
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hpos (mem_filter.mp h).2) hp, hk⟩
      · intro x h y h' e
        exact (hx x h).2.1.symm.trans ((congrArg (p * ·) e).trans (hx y h').2.1)
    simpa using hsub
  have hdiv : ∀ x ∈ M, x / p ∣ k.factorial := by
    intro x h
    exact Nat.dvd_factorial
      (Nat.div_pos (Nat.le_of_dvd (hx x h).1 (mem_filter.mp h).2) hp) (hx x h).2.2
  refine ⟨∑ x ∈ M, k.factorial / (x / p), ?_, ?_, ?_⟩
  · apply sum_pos _ hm
    intro x h
    exact Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos k) (hdiv x h))
      (Nat.div_pos (Nat.le_of_dvd (hx x h).1 (mem_filter.mp h).2) hp)
  · refine (sum_le_card_nsmul M _ k.factorial (fun x _ => Nat.div_le_self _ _)).trans ?_
    simpa using Nat.mul_le_mul_right k.factorial hcard
  · rw [Nat.cast_sum, mul_sum]
    apply sum_congr rfl
    intro x h
    have he : k.factorial / (x / p) * x = p * k.factorial := by
      calc
        _ = k.factorial / (x / p) * (p * (x / p)) := by rw [(hx x h).2.1]
        _ = p * (k.factorial / (x / p) * (x / p)) := by ring
        _ = _ := by rw [Nat.div_mul_cancel (hdiv x h)]
    rw [← div_eq_mul_inv, eq_div_iff (by exact_mod_cast (hx x h).1.ne')]
    exact_mod_cast he

/-- There is no cancellation of these large primes in the denominator. -/
lemma forced_prime {a b p k : ℕ} (ha : 1 ≤ a) (hab : 2 * a ≤ b)
    (hp : p.Prime) (hpb : p ≤ b) (hb : b < k * p) (hk : k * k.factorial < p) :
    p ∣ (∑ x ∈ Icc a b, (x : ℚ)⁻¹).den := by
  by_contra h
  let M := (Icc a b).filter (fun x => p ∣ x)
  let q : ℚ := ∑ x ∈ M, (x : ℚ)⁻¹
  have hq : ¬ p ∣ q.den := by
    have he : q = (∑ x ∈ Icc a b, (x : ℚ)⁻¹) -
        ∑ x ∈ (Icc a b).filter (fun x => ¬p ∣ x), (x : ℚ)⁻¹ :=
      eq_sub_of_add_eq (sum_filter_add_sum_filter_not _ (fun x => p ∣ x) _)
    rw [he]
    exact Erdos288.NL5.PI_sub hp h (Erdos288.NL5.PI_sum hp _ fun _ hx => (mem_filter.mp hx).2)
  obtain ⟨t, ht, hle, he⟩ := scaled_multiples ha hab hp.pos hpb hb
  change (t : ℚ) = p * (k.factorial : ℚ) * q at he
  have hi : (↑(t * q.den) : ℤ) = (p : ℤ) * (k.factorial * q.num) := by
    have e : (t : ℚ) * q.den = p * ((k.factorial : ℚ) * q.num) := by
      rw [he, ← Rat.mul_den_eq_num]
      ring
    exact_mod_cast e
  have hd : p ∣ t * q.den := Int.natCast_dvd_natCast.mp ⟨_, hi⟩
  have hpt := (hp.dvd_mul.mp hd).resolve_right hq
  exact (not_lt_of_ge (Nat.le_of_dvd ht hpt)) (hle.trans_lt hk)

lemma clears {b x : ℕ} (hx : 1 ≤ x) (hxb : x ≤ b) : x ∣ (Icc 1 b).lcm id :=
  dvd_lcm (f := id) (mem_Icc.mpr ⟨hx, hxb⟩)

lemma den_dvd {a b : ℕ} (ha : 1 ≤ a) :
    (∑ x ∈ Icc a b, (x : ℚ)⁻¹).den ∣ (Icc 1 b).lcm id := by
  refine (Rat.den_sum_dvd_lcm_den _ _).trans (lcm_dvd ?_)
  intro x hx
  obtain ⟨hl, hu⟩ := mem_Icc.mp hx
  rw [Rat.inv_natCast_den, if_neg (show x ≠ 0 by omega)]
  exact clears (by omega) hu

lemma cleared_sum {a b c N L v : ℕ} (ha : 1 ≤ a) (hbc : b < c)
    (hl : L = (Icc 1 b).lcm id) (hv : L = c * v)
    (hs : (∑ x ∈ Icc a b, (x : ℚ)⁻¹) + (c : ℚ)⁻¹ = (N : ℚ)) :
    (∑ x ∈ Icc a b, L / x) + v = L * N := by
  have he : (∑ x ∈ Icc a b, ((L / x : ℕ) : ℚ)) =
      (L : ℚ) * ∑ x ∈ Icc a b, (x : ℚ)⁻¹ := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    obtain ⟨hlx, hxb⟩ := mem_Icc.mp hx
    have hd : x ∣ L := hl.symm ▸ clears (ha.trans hlx) hxb
    rw [← div_eq_mul_inv, eq_div_iff (by exact_mod_cast (show x ≠ 0 by omega))]
    exact_mod_cast Nat.div_mul_cancel hd
  have he' : (v : ℚ) = L * (c : ℚ)⁻¹ := by
    rw [← div_eq_mul_inv, eq_div_iff (by exact_mod_cast (show c ≠ 0 by omega))]
    exact_mod_cast (mul_comm v c).trans hv.symm
  have heq := congrArg (fun z : ℚ => (L : ℚ) * z) hs
  rw [mul_add, ← he, ← he'] at heq
  exact_mod_cast heq

lemma vanish {p L x : ℕ} (hp : p.Prime) (hd : p ∣ L) (hx : x ∣ L) (hn : ¬p ∣ x) :
    p ∣ L / x := by
  apply Or.resolve_left _ hn
  apply hp.dvd_mul.mp
  rwa [Nat.mul_div_cancel' hx]

/-- The one-multiple congruence follows directly from the parent partner law. -/
lemma one_multiple {p L c v : ℕ} (hp : p.Prime) (hd : p ∣ L)
    (hv : L = c * v) (h : p ^ 2 ∣ p + c) : p ∣ L / p + v := by
  apply Nat.dvd_of_mul_dvd_mul_left hp.pos
  rw [mul_add, Nat.mul_div_cancel' hd, hv, ← add_mul, add_comm c p, ← pow_two]
  exact dvd_mul_of_dvd_left h _

/-- For a prime between b/3 and b/2 with a ≤ p, exactly two summands survive. -/
lemma two_multiples {a b p L v N : ℕ} (ha : 1 ≤ a) (hp : p.Prime)
    (hap : a ≤ p) (hpb : 2 * p ≤ b) (hb : b < 3 * p)
    (hl : L = (Icc 1 b).lcm id) (hs : (∑ x ∈ Icc a b, L / x) + v = L * N) :
    p ∣ L / p + L / (2 * p) + v := by
  have hd : p ∣ L := hl.symm ▸ clears hp.pos (by omega)
  have hm : (Icc a b).filter (fun x => p ∣ x) = {p, 2 * p} := by
    ext x
    simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨hax, hxb⟩, ⟨m, rfl⟩⟩
      have hm : m < 3 := Nat.lt_of_mul_lt_mul_left (by rw [mul_comm p 3]; omega)
      interval_cases m
      · rw [mul_zero] at hax
        omega
      · exact Or.inl (mul_one p)
      · exact Or.inr (mul_comm p 2)
    · rintro (rfl | rfl)
      · exact ⟨⟨hap, by omega⟩, dvd_refl _⟩
      · exact ⟨⟨by omega, hpb⟩, dvd_mul_left _ _⟩
  have hr : p ∣ ∑ x ∈ (Icc a b).filter (fun x => ¬p ∣ x), L / x := by
    apply dvd_sum
    intro x hx
    obtain ⟨hi, hn⟩ := mem_filter.mp hx
    obtain ⟨hax, hxb⟩ := mem_Icc.mp hi
    exact vanish hp hd (hl.symm ▸ clears (ha.trans hax) hxb) hn
  rw [← sum_filter_add_sum_filter_not _ (fun x => p ∣ x), hm,
    sum_pair (show p ≠ 2 * p by omega), add_right_comm] at hs
  apply (Nat.dvd_add_iff_left hr).mpr
  rw [hs]
  exact dvd_mul_of_dvd_left hd _

/-- Assemble local divisibilities and identify the positive representative. -/
lemma recover {S : Finset ℕ} {v : ℕ} {f : ℕ → ℕ}
    (hprime : ∀ p ∈ S, p.Prime)
    (hdiag : ∀ p ∈ S, p ∣ f p + v)
    (hoff : ∀ p ∈ S, ∀ q ∈ S, q ≠ p → p ∣ f q)
    (hv : 0 < v) (hsmall : v < ∏ p ∈ S, p) :
    (∏ p ∈ S, p) - (∑ p ∈ S, f p) % (∏ p ∈ S, p) = v := by
  let P := ∏ p ∈ S, p
  let A := ∑ p ∈ S, f p
  have hd : P ∣ A + v := by
    apply prod_primes_dvd _ (fun p h => (hprime p h).prime)
    intro p h
    dsimp only [A]
    rw [← add_sum_erase S f h, add_right_comm]
    exact Nat.dvd_add (hdiag p h) (dvd_sum fun q hq =>
      hoff p h q (mem_of_mem_erase hq) (ne_of_mem_erase hq))
  change P - A % P = v
  change v < P at hsmall
  have hm := Nat.mod_lt A (hv.trans hsmall)
  have hd' : P ∣ A % P + v := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod]
    exact Nat.dvd_iff_mod_eq_zero.mp hd
  obtain ⟨m, he⟩ := hd'
  have hm' : m < 2 := Nat.lt_of_mul_lt_mul_left (by rw [← he]; omega)
  interval_cases m <;> simp only [mul_zero, mul_one] at he <;> omega

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R4.H1 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨B + C + 100 + 16 * (16 * Nat.factorial 16), ?_⟩
  intro a b c N ha hab hbc hden hpartner hs
  by_contra! hb
  let L := (Icc 1 b).lcm id
  let U := ∏ p ∈ (Ioc (b / 16) b).filter Nat.Prime, p
  let S := (Ioc (b / 2) b).filter Nat.Prime
  let T := (Ioc (3 * b / 7) (b / 2)).filter Nat.Prime
  let P := ∏ p ∈ S, p
  let Q := ∏ p ∈ T, p
  have hsize : L < U * min P Q := hB b (by omega)
  have hL : L ≠ 0 := lcm_ne_zero_iff.mpr fun x hx =>
    (show 0 < x from (mem_Icc.mp hx).1).ne'
  have hc : c ∣ L := by rw [hden]; exact den_dvd ha
  obtain ⟨v, hv⟩ := hc
  have hvpos : 0 < v := Nat.pos_of_ne_zero fun e => hL (by rw [hv, e, mul_zero])
  have hu : U ∣ c := by
    rw [hden]
    apply prod_primes_dvd _ (fun p h => (mem_filter.mp h).2.prime)
    intro p h
    obtain ⟨hi, hp⟩ := mem_filter.mp h
    obtain ⟨hl, hr⟩ := mem_Ioc.mp hi
    exact forced_prime (k := 16) ha hab hp hr (by omega) (by omega)
  have huv : U * v ∣ L := by rw [hv]; exact Nat.mul_dvd_mul hu (dvd_refl _)
  have hsmall : v < min P Q :=
    Nat.lt_of_mul_lt_mul_left ((Nat.le_of_dvd (Nat.pos_of_ne_zero hL) huv).trans_lt hsize)
  have hleft := left_bound ha hab hbc (by omega) hs
  have hsum := cleared_sum ha hbc (show L = (Icc 1 b).lcm id from rfl) hv hs
  have hr : P - (∑ p ∈ S, L / p) % P = v := by
    refine recover (S := S) (f := fun p => L / p) (fun p h => (mem_filter.mp h).2)
      ?_ ?_ hvpos (lt_min_iff.mp hsmall).1
    · intro p h
      obtain ⟨hi, hp⟩ := mem_filter.mp h
      obtain ⟨hl, hu'⟩ := mem_Ioc.mp hi
      exact one_multiple hp (clears hp.pos hu') hv (hpartner p hp hu' (by omega))
    · intro p h q hq hne
      obtain ⟨hi, hp⟩ := mem_filter.mp h
      obtain ⟨hj, hq'⟩ := mem_filter.mp hq
      exact vanish hp (clears hp.pos (mem_Ioc.mp hi).2) (clears hq'.pos (mem_Ioc.mp hj).2)
        (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hq').mp hd).symm)
  have ht : Q - (∑ p ∈ T, (L / p + L / (2 * p))) % Q = v := by
    refine recover (S := T) (f := fun p => L / p + L / (2 * p))
      (fun p h => (mem_filter.mp h).2) ?_ ?_ hvpos (lt_min_iff.mp hsmall).2
    · intro p h
      obtain ⟨hi, hp⟩ := mem_filter.mp h
      obtain ⟨hl, hu'⟩ := mem_Ioc.mp hi
      exact two_multiples ha hp (by omega) (by omega) (by omega) rfl hsum
    · intro p h q hq hne
      obtain ⟨hi, hp⟩ := mem_filter.mp h
      obtain ⟨hj, hq'⟩ := mem_filter.mp hq
      rw [mem_Ioc] at hi hj
      have hd : p ∣ L := clears hp.pos (by omega)
      have hn : ¬p ∣ q := fun e => hne ((Nat.prime_dvd_prime_iff_eq hp hq').mp e).symm
      have hn2 : ¬p ∣ 2 := fun e => by have := Nat.le_of_dvd (by decide : 0 < 2) e; omega
      exact Nat.dvd_add (vanish hp hd (clears hq'.pos (by omega)) hn)
        (vanish hp hd (clears (by omega) (by omega)) (fun e => (hp.dvd_mul.mp e).elim hn2 hn))
  have hbound := hC b (hr.trans ht.symm) (hr.symm ▸ huv)
  omega

end OMA.R_Erdos288_erdos_288_R4_H1_R1
