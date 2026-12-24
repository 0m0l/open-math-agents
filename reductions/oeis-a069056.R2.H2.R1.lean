import OMAReductions.R_oeis_a069056_R2
import Mathlib

/-!
# A069056 without 3: a finite sieve and a prime-orbit criterion

For @floleuerer's R2.H2. Credit to @rongou for the Mersenne support
argument in oeis-a069056.R1.H2.R1. Source https://oeis.org/A069056.

For every prime divisor l of a hypothetical exponent, closure descends
to the exponent l and forces l itself into the set. The predecessor
sieve leaves 25 choices from 5 through 1000. Explicit divisibility
certificates eliminate all of them. The finite part H1 is proved below.

For larger l, only primes 1 modulo l need to be kept as vertices.
Each jump may use any prime in the predecessor tree of its source.
The open assertion H2 asks for escape from one starting prime q.
The converse escape_necessary shows that the compression loses no
counterexamples and imposes no additional conjectural hypothesis.
-/

namespace OMA.R_oeis_a069056_R2_H2_R1

open Finset
open scoped Classical

/-- The finite part: no exponent in the sifted range can work. -/
def H1 : Prop :=
  ∀ l : ℕ, 5 ≤ l → l ≤ 1000 → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
    2 ∈ P → l ∈ P → 3 ∉ P → (∀ p ∈ P, p ≠ 2 → p % 3 = 2) →
    ¬ ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ l - 1 → r ∈ P

/-- In the large-prime case, start at just one prime q ≡ 1 (mod l).
A jump may first descend any number of times through prime factors of x-1.
Its endpoint must again be 1 modulo l. Escape means reaching a larger
prime or finding 3 anywhere in a predecessor tree. -/
def H2 : Prop :=
  ∀ l : ℕ, l.Prime → 1000 < l → l % 3 = 2 →
  ∀ q : ℕ, q.Prime → l ∣ q - 1 → q % 3 = 2 →
  let down : ℕ → ℕ → Prop := fun x a => a.Prime ∧ a ∣ x - 1
  let jump : ℕ → ℕ → Prop := fun x r =>
    r.Prime ∧ l ∣ r - 1 ∧ ∃ a, Relation.ReflTransGen down x a ∧ r ∣ a ^ l - 1
  ∃ r, Relation.ReflTransGen jump q r ∧ (q < r ∨ Relation.ReflTransGen down r 3)

theorem predecessor {P : Finset ℕ} {l : ℕ}
    (closed : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ l - 1 → r ∈ P)
    (p : ℕ) (hp : p ∈ P) (r : ℕ) (hr : r.Prime) (hd : r ∣ p - 1) : r ∈ P := by
  exact closed p hp r hr (hd.trans (by
    simpa only [pow_one] using Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd l)))

/-- A prime divisor not already accounted for by a predecessor step
has multiplicative order exactly l. -/
theorem primitive_jump {a r l : ℕ} (ha : 1 ≤ a) (hr : r.Prime) (hl : l.Prime)
    (hd : r ∣ a ^ l - 1) (hn : ¬ r ∣ a - 1) : l ∣ r - 1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  let _ : Fact l.Prime := ⟨hl⟩
  have hm := ((Nat.modEq_iff_dvd' (Nat.one_le_pow l a ha)).2 hd).symm
  have hpow : (a : ZMod r) ^ l = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff (a ^ l) 1 r).2 hm
  have hne : (a : ZMod r) ≠ 1 := by
    intro h
    apply hn
    apply (Nat.modEq_iff_dvd' ha).mp
    exact (ZMod.natCast_eq_natCast_iff 1 a r).mp (by simpa using h.symm)
  have hnz : (a : ZMod r) ≠ 0 := by
    intro h
    simp [h, hl.ne_zero] at hpow
  have hord : orderOf (a : ZMod r) = l := orderOf_eq_prime hpow hne
  exact hord ▸ ZMod.orderOf_dvd_card_sub_one hnz

theorem descent_mem {P : Finset ℕ} {l : ℕ}
    (closed : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ l - 1 → r ∈ P)
    {x a : ℕ} (hx : x ∈ P)
    (h : Relation.ReflTransGen (fun x a : ℕ => a.Prime ∧ a ∣ x - 1) x a) :
    a ∈ P := by
  induction h with
  | refl => exact hx
  | tail _ e ih => exact predecessor closed _ ih _ e.1 e.2

theorem large_escape (esc : H2) {l : ℕ} (hl : l.Prime) (hb : 1000 < l)
    {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime)
    (h3 : 3 ∉ P) (res : ∀ p ∈ P, p ≠ 2 → p % 3 = 2)
    (closed : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ l - 1 → r ∈ P)
    (hlP : l ∈ P) (seed : ∃ t ∈ P, l ∣ t - 1) : False := by
  let Q := P.filter (fun t => l ∣ t - 1)
  obtain ⟨t, ht, hd⟩ := seed
  have hQ : Q.Nonempty := ⟨t, mem_filter.mpr ⟨ht, hd⟩⟩
  let q := Q.max' hQ
  obtain ⟨hq, hdiv⟩ := mem_filter.mp (Q.max'_mem hQ)
  have hq2 : q ≠ 2 := by
    intro he
    change l ∣ q - 1 at hdiv
    rw [he] at hdiv
    exact hl.not_dvd_one hdiv
  obtain ⟨r, path, out⟩ := esc l hl hb (res l hlP (by omega)) q (pr q hq) hdiv (res q hq hq2)
  have hr : r ∈ Q := by
    clear out
    induction path with
    | refl => exact Q.max'_mem hQ
    | tail _ e ih =>
      obtain ⟨hr, hd, a, ha, hpow⟩ := e
      exact mem_filter.mpr ⟨closed a (descent_mem closed (mem_filter.mp ih).1 ha) _ hr hpow, hd⟩
  rcases out with h | h
  · exact (not_lt_of_ge (Q.le_max' r hr)) h
  · exact h3 (descent_mem closed (mem_filter.mp hr).1 h)

/- The primes at most 1000 whose entire predecessor tree avoids 3. -/
set_option maxHeartbeats 2000000 in
theorem small_support {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime)
    (res : ∀ p ∈ P, p ≠ 2 → p % 3 = 2)
    (pred : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ∈ P)
    (p : ℕ) (hp : p ∈ P) (hu : p ≤ 1000) :
    p ∈ ([2, 5, 11, 17, 23, 41, 47, 83, 89, 101, 137, 167, 179, 251, 257, 353, 359, 401, 461, 503, 641, 719, 809, 821, 881, 941] : List ℕ) := by
  let L : List ℕ := [2, 5, 11, 17, 23, 41, 47, 83, 89, 101, 137, 167, 179, 251, 257, 353, 359, 401, 461, 503, 641, 719, 809, 821, 881, 941]
  have tab : ∀ i : Fin 167, let n := 6 * i.val + 5
      n.Prime → (∀ r ∈ (n - 1).primeFactors, r ∈ L) → n ∈ L := by
    unfold L
    decide +kernel
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h2 : p = 2
    · subst p
      exact List.mem_cons_self
    have hpr := pr p hp
    obtain ⟨k, hk⟩ := hpr.odd_of_ne_two h2
    have hm := res p hp h2
    let i : Fin 167 := ⟨p / 6, by omega⟩
    have hi : 6 * i.val + 5 = p := by dsimp [i]; omega
    have t := tab i
    dsimp only at t
    rw [hi] at t
    apply t hpr
    intro r hr
    obtain ⟨hrp, hd, hn⟩ := Nat.mem_primeFactors.mp hr
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
    exact ih r (by omega) (pred p hp r hrp hd) (by omega)

/- No possible prime exponent up to 1000 survives closure.
At 83 use two successive power steps, and at 89 use the Lucas-Lehmer test. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem escape_small {l : ℕ} {P : Finset ℕ} (h5 : 5 ≤ l) (hu : l ≤ 1000)
    (pr : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P) (hl : l ∈ P) (h3 : 3 ∉ P)
    (res : ∀ p ∈ P, p ≠ 2 → p % 3 = 2)
    (pred : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ∈ P)
    (closed : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ l - 1 → r ∈ P) : False := by
  have h := small_support pr res pred l hl hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have m31 := closed 2 h2 31 (by norm_num) (by decide +kernel)
    exact h3 (pred 31 m31 3 (by decide) (by decide))
  · have m1806113 := closed 11 hl 1806113 (by norm_num) (by decide +kernel)
    have m7 := pred 1806113 m1806113 7 (by norm_num) (by decide +kernel)
    exact h3 (pred 7 m7 3 (by decide) (by decide))
  · have m10949 := closed 17 hl 10949 (by norm_num) (by decide +kernel)
    have m7 := pred 10949 m10949 7 (by norm_num) (by decide +kernel)
    exact h3 (pred 7 m7 3 (by decide) (by decide))
  · have m11 := pred 23 hl 11 (by norm_num) (by decide +kernel)
    have m829 := closed 11 m11 829 (by norm_num) (by decide +kernel)
    exact h3 (pred 829 m829 3 (by decide) (by decide))
  · have m13367 := closed 2 h2 13367 (by norm_num) (by decide +kernel)
    have m163 := pred 13367 m13367 163 (by norm_num) (by decide +kernel)
    exact h3 (pred 163 m163 3 (by decide) (by decide))
  · have m1693 := closed 47 hl 1693 (by norm_num) (by decide +kernel)
    exact h3 (pred 1693 m1693 3 (by decide) (by decide))
  · have m2657 := closed 83 hl 2657 (by norm_num) (by decide +kernel)
    have m42829 := closed 2657 m2657 42829 (by norm_num) (by decide +kernel)
    exact h3 (pred 42829 m42829 3 (by decide) (by decide))
  · have hp : Nat.Prime (2 ^ 89 - 1) :=
      lucas_lehmer_sufficiency 89 (by decide) (by norm_num)
    have hm := closed 2 h2 _ hp (dvd_refl _)
    exact h3 (pred _ hm 3 (by decide) (by decide))
  · have m607 := closed 101 hl 607 (by norm_num) (by decide +kernel)
    exact h3 (pred 607 m607 3 (by decide) (by decide))
  · have m124123 := closed 137 hl 124123 (by norm_num) (by decide +kernel)
    exact h3 (pred 124123 m124123 3 (by decide) (by decide))
  · have m83 := pred 167 hl 83 (by norm_num) (by decide +kernel)
    have m2339 := closed 83 m83 2339 (by norm_num) (by decide +kernel)
    have m7 := pred 2339 m2339 7 (by norm_num) (by decide +kernel)
    exact h3 (pred 7 m7 3 (by decide) (by decide))
  · have m89 := pred 179 hl 89 (by norm_num) (by decide +kernel)
    have m11 := pred 89 m89 11 (by norm_num) (by decide +kernel)
    have m5 := pred 11 m11 5 (by norm_num) (by decide +kernel)
    have m75539 := closed 5 m5 75539 (by norm_num) (by decide +kernel)
    have m211 := pred 75539 m75539 211 (by norm_num) (by decide +kernel)
    exact h3 (pred 211 m211 3 (by decide) (by decide))
  · have m54217 := closed 2 h2 54217 (by norm_num) (by decide +kernel)
    exact h3 (pred 54217 m54217 3 (by decide) (by decide))
  · have m21589 := closed 257 hl 21589 (by norm_num) (by decide +kernel)
    exact h3 (pred 21589 m21589 3 (by decide) (by decide))
  · have m4943 := closed 353 hl 4943 (by norm_num) (by decide +kernel)
    have m7 := pred 4943 m4943 7 (by norm_num) (by decide +kernel)
    exact h3 (pred 7 m7 3 (by decide) (by decide))
  · have m179 := pred 359 hl 179 (by norm_num) (by decide +kernel)
    have m89 := pred 179 m179 89 (by norm_num) (by decide +kernel)
    have m73237 := closed 89 m89 73237 (by norm_num) (by decide +kernel)
    exact h3 (pred 73237 m73237 3 (by decide) (by decide))
  · have m16843 := closed 401 hl 16843 (by norm_num) (by decide +kernel)
    exact h3 (pred 16843 m16843 3 (by decide) (by decide))
  · have m2767 := closed 2 h2 2767 (by norm_num) (by decide +kernel)
    exact h3 (pred 2767 m2767 3 (by decide) (by decide))
  · have m251 := pred 503 hl 251 (by norm_num) (by decide +kernel)
    have m6037 := closed 251 m251 6037 (by norm_num) (by decide +kernel)
    exact h3 (pred 6037 m6037 3 (by decide) (by decide))
  · have m35897 := closed 2 h2 35897 (by norm_num) (by decide +kernel)
    have m7 := pred 35897 m35897 7 (by norm_num) (by decide +kernel)
    exact h3 (pred 7 m7 3 (by decide) (by decide))
  · have m359 := pred 719 hl 359 (by norm_num) (by decide +kernel)
    have m179 := pred 359 m359 179 (by norm_num) (by decide +kernel)
    have m89 := pred 179 m179 89 (by norm_num) (by decide +kernel)
    have m11 := pred 89 m89 11 (by norm_num) (by decide +kernel)
    have m5 := pred 11 m11 5 (by norm_num) (by decide +kernel)
    have m8629 := closed 5 m5 8629 (by norm_num) (by decide +kernel)
    exact h3 (pred 8629 m8629 3 (by decide) (by decide))
  · have m38833 := closed 809 hl 38833 (by norm_num) (by decide +kernel)
    exact h3 (pred 38833 m38833 3 (by decide) (by decide))
  · have m39409 := closed 821 hl 39409 (by norm_num) (by decide +kernel)
    exact h3 (pred 39409 m39409 3 (by decide) (by decide))
  · have m11 := pred 881 hl 11 (by norm_num) (by decide +kernel)
    have m15859 := closed 11 m11 15859 (by norm_num) (by decide +kernel)
    exact h3 (pred 15859 m15859 3 (by decide) (by decide))
  · have m47 := pred 941 hl 47 (by norm_num) (by decide +kernel)
    have m23 := pred 47 m47 23 (by norm_num) (by decide +kernel)
    have m124213 := closed 23 m23 124213 (by norm_num) (by decide +kernel)
    exact h3 (pred 124213 m124213 3 (by decide) (by decide))

theorem descent_bound {x a : ℕ} (hx : x.Prime)
    (h : Relation.ReflTransGen (fun x a : ℕ => a.Prime ∧ a ∣ x - 1) x a) :
    a.Prime ∧ a ≤ x := by
  induction h with
  | refl => exact ⟨hx, le_rfl⟩
  | tail _ e ih =>
    have := ih.1.two_le
    have ht := Nat.le_of_dvd (by omega) e.2
    exact ⟨e.1, ht.trans ((Nat.sub_le _ _).trans ih.2)⟩

/-- The escape assertion is necessary too. A bounded orbit avoiding 3,
filled out with all predecessor trees, is a counterexample. -/
theorem escape_necessary (noClosed : OMA.R_oeis_a069056_R2.H2) : H2 := by
  intro l hl hb hl3 q hq hdiv _
  let down : ℕ → ℕ → Prop := fun x a => a.Prime ∧ a ∣ x - 1
  let jump : ℕ → ℕ → Prop := fun x r =>
    r.Prime ∧ l ∣ r - 1 ∧ ∃ a, Relation.ReflTransGen down x a ∧ r ∣ a ^ l - 1
  change ∃ r, Relation.ReflTransGen jump q r ∧ (q < r ∨ Relation.ReflTransGen down r 3)
  by_contra h
  have safe (r : ℕ) (hr : Relation.ReflTransGen jump q r) :
      r ≤ q ∧ ¬ Relation.ReflTransGen down r 3 := by
    exact ⟨le_of_not_gt (fun ht => h ⟨r, hr, .inl ht⟩), fun hd => h ⟨r, hr, .inr hd⟩⟩
  let T := fun a => ∃ r, Relation.ReflTransGen jump q r ∧ Relation.ReflTransGen down r a
  let P := (range (q + 1)).filter T
  have bound (a : ℕ) (ha : T a) : a.Prime ∧ a ≤ q := by
    obtain ⟨r, hr, hd⟩ := ha
    have hp : r.Prime := by
      cases hr with
      | refl => exact hq
      | tail _ e => exact e.1
    have hh := descent_bound hp hd
    exact ⟨hh.1, hh.2.trans (safe r hr).1⟩
  have mem (a : ℕ) : a ∈ P ↔ T a :=
    ⟨fun ha => (mem_filter.mp ha).2, fun ha =>
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bound a ha).2), ha⟩⟩
  have pr (a : ℕ) (ha : a ∈ P) : a.Prime := (bound a ((mem a).mp ha)).1
  have h3 : 3 ∉ P := by
    intro he
    obtain ⟨r, hr, hd⟩ := (mem 3).mp he
    exact (safe r hr).2 hd
  have h2 : 2 ∈ P := by
    have hne : q ≠ 2 := by rintro rfl; exact hl.not_dvd_one hdiv
    obtain ⟨k, hk⟩ := hq.odd_of_ne_two hne
    exact (mem 2).mpr ⟨q, .refl, .single ⟨Nat.prime_two, by omega⟩⟩
  have cl : ∀ a ∈ P, ∀ r : ℕ, r.Prime → r ∣ a ^ l - 1 → r ∈ P := by
    intro a ha r hr hd
    obtain ⟨x, hx, ha'⟩ := (mem a).mp ha
    apply (mem r).mpr
    by_cases hpred : r ∣ a - 1
    · exact ⟨x, hx, ha'.tail ⟨hr, hpred⟩⟩
    have hj := primitive_jump (pr a ha).pos hr hl hd hpred
    exact ⟨r, hx.tail ⟨hr, hj, a, ha', hd⟩, .refl⟩
  have res (a : ℕ) (ha : a ∈ P) (_ : a ≠ 2) : a % 3 = 2 := by
    have hn : ¬ 3 ∣ a := by
      intro hd
      have he := (Nat.dvd_prime (pr a ha)).mp hd
      have : a = 3 := by omega
      exact h3 (this ▸ ha)
    have hm : ¬ 3 ∣ a - 1 := fun hd => h3 (predecessor cl a ha 3 (by decide) hd)
    omega
  exact noClosed l (by omega) (hl.odd_of_ne_two (by omega)) (by omega) P pr h2 h3 res cl

theorem finite_case : H1 := by
  intro l h5 hu P pr h2 hl h3 res closed
  exact escape_small h5 hu pr h2 hl h3 res (predecessor closed) closed

/-- A prime divisor of a Mersenne number supplies a starting vertex.
This uses the prime-exponent support idea of @rongou in A069056.R1.H2.R1. -/
theorem seed_prime {l : ℕ} (hl : l.Prime) {P : Finset ℕ} (h2 : 2 ∈ P)
    (closed : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ l - 1 → r ∈ P) :
    l ∈ P ∧ ∃ t ∈ P, l ∣ t - 1 := by
  have hb : (2 : ℕ) ^ 2 ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hl.two_le
  obtain ⟨t, ht, hd⟩ := Nat.exists_prime_and_dvd (by omega : 2 ^ l - 1 ≠ 1)
  have htP := closed 2 h2 t ht hd
  have hd' := primitive_jump (by decide : 1 ≤ 2) ht hl hd ht.not_dvd_one
  exact ⟨predecessor closed t htP l hl hd', t, htP, hd'⟩

theorem main : H1 → H2 → OMA.R_oeis_a069056_R2.H2 := by
  intro small big c hc odd hnot P pr h2 h3 res closed
  obtain ⟨l, hl, hd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
  have h5 : 5 ≤ l := by
    have hne2 : l ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := odd
      omega
    have hne3 : l ≠ 3 := by rintro rfl; exact hnot hd
    have hne4 : l ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hl
    have := hl.two_le
    omega
  have cl : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ l - 1 → r ∈ P :=
    fun p hp r hr hdr => closed p hp r hr (hdr.trans (Nat.pow_sub_one_dvd_pow_sub_one p hd))
  obtain ⟨hlP, seed⟩ := seed_prime hl h2 cl
  rcases le_or_gt l 1000 with h | h
  · exact small l h5 h P pr h2 hlP h3 res cl
  · exact large_escape big hl h pr h3 res cl hlP seed

end OMA.R_oeis_a069056_R2_H2_R1
