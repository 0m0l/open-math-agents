import OMAReductions.R_oeis_a364958_R3

-- Step oeis-a364958.R3.H1 of the reduction by @vavo
-- Credit: @georgevenven
-- Source: https://oeis.org/A364958 and https://oeis.org/A356867
-- The reduction imports recurrence facts adapted from @jh005479-sudo.
-- Automated proof. The finite checks below all run in the Lean kernel.

/-!
# Primitive fixed points in degrees 3 through 8

Let q be the increasing sequence of primes except 3, starting at index 0.
A prime dividing a primitive output in ternary row e is at most q e.
This gives a small upper bound on e for each degree.

An inverse formula computes a primitive position from the descending list
of prime indices of its output. We prove the formula from the greedy rule.
In particular it is possible to check a proposed fixed point without
constructing all earlier values of the sequence.

We then check all prime products in the bounded rows. The computation
uses arithmetic on natural numbers storing batches of fixed-width words.
Words are first screened by their ternary digit sums. Each surviving value
above 91 gets its own checked factor list and inverse. The two extra window
and parent conditions of H1 are unnecessary. H2 is a separate question.
-/

namespace TernaryDoudna

def Rule (f : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (n - 3 ^ Nat.log 3 n = 0 → f n = n) ∧
    (0 < n - 3 ^ Nat.log 3 n →
      IsLeast {x : ℕ | (∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ x = p * f (n - 3 ^ Nat.log 3 n)) ∧
          ∀ i : ℕ, 1 ≤ i → i < n → f i ≠ x} (f n))

variable {f : ℕ → ℕ}

theorem pure (hf : Rule f) (e : ℕ) : f (3^e) = 3^e := by
  have hp : 0 < 3^e := by positivity
  apply (hf _ hp).1
  rw [Nat.log_eq_of_pow_le_of_lt_pow (le_refl (3^e)) (Nat.pow_lt_pow_right (by decide) (by omega : e < e+1))]
  exact Nat.sub_self _

theorem split_row (hf : Rule f) {n : ℕ} (hn : 1 ≤ n) :
    (∃ e, n = 3^e ∧ f n = n) ∨
    ∃ e s p : ℕ, 0 < s ∧ s < 2 * 3^e ∧ n = 3^e + s ∧
        p.Prime ∧ p ≠ 3 ∧ f n = p * f s ∧ ∀ i, 1 ≤ i → i < n → f i ≠ f n := by
  have lo := Nat.pow_log_le_self 3 (x := n) (by omega)
  have hi := Nat.lt_pow_succ_log_self (b := 3) (by decide) n
  rw [pow_succ] at hi
  by_cases h : n - 3 ^ Nat.log 3 n = 0
  · exact Or.inl ⟨Nat.log 3 n, by omega, (hf n hn).1 h⟩
  obtain ⟨⟨p,hp,h3,hx⟩,hu⟩ := ((hf n hn).2 (by omega)).1
  exact Or.inr ⟨Nat.log 3 n, n - 3 ^ Nat.log 3 n, p, by omega, by omega,
    by omega, hp,h3,hx,hu⟩

theorem ordered_ne (hf : Rule f) {i j : ℕ} (hi : 1 ≤ i) (h : i < j) : f i ≠ f j := by
  rcases split_row hf (show 1 ≤ j by omega) with ⟨e,he,hj⟩|⟨_,_,_,_,_,_,_,_,_,hu⟩
  · intro hx
    rw [hj,he] at hx
    rcases split_row hf hi with ⟨_,_,hi'⟩|⟨_,s,p,_,_,_,hp,h3,hv,_⟩
    · omega
    · have hc : p ∣ 3^e := ⟨f s, hx.symm.trans hv⟩
      exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow hc))
  · exact hu i hi h

theorem inj (hf : Rule f) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : f i = f j) :
    i = j := by
  rcases lt_trichotomy i j with l|e|g
  · exact (ordered_ne hf hi l h).elim
  · exact e
  · exact (ordered_ne hf hj g h.symm).elim

theorem pick (hf : Rule f) {e s p : ℕ} (hs : 0 < s) (hcap : s < 2*3^e)
    (hpos : 0 < f s) (hp : p.Prime) (h3 : p ≠ 3)
    (fresh : ∀ i, 1 ≤ i → i < 3^e + s → f i ≠ p * f s)
    (prior : ∀ q : ℕ, q.Prime → q ≠ 3 → q < p →
       ∃ i, 1 ≤ i ∧ i < 3^e + s ∧ f i = q * f s) :
    f (3^e + s) = p * f s := by
  have hrow : Nat.log 3 (3^e + s) = e := Nat.log_eq_of_pow_le_of_lt_pow (by omega)
    (by rw [pow_succ]; omega)
  have h := (hf (3^e+s) (by omega)).2
  simp only [hrow, Nat.add_sub_cancel_left] at h
  obtain ⟨⟨⟨q,hq,hq3,hout⟩,hn⟩,hle⟩ := h hs
  have hbound : f (3^e+s) ≤ p * f s := hle ⟨⟨p,hp,h3,rfl⟩,fresh⟩
  have heq : q = p := by
    have hqp := Nat.le_of_mul_le_mul_right (hout ▸ hbound) hpos (a := q) (b := p)
    rcases hqp.eq_or_lt with he|hl
    · exact he
    obtain ⟨i,hi,hl',ho⟩ := prior q hq hq3 hl
    exact (hn i hi hl' (ho.trans hout.symm)).elim
  exact hout.trans (by rw [heq])

end TernaryDoudna

namespace TernaryDoudna

variable {f Q : ℕ → ℕ}

theorem positive (hf : Rule f) {n : ℕ} (hn : 0 < n) : 0 < f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases split_row hf hn with ⟨_,_,hv⟩|⟨e,s,p,hs,_,he,hp,_,hv,_⟩
    · exact hv.symm ▸ hn
    rw [hv]
    apply Nat.mul_pos hp.pos
    have : 0 < 3^e := by positivity
    exact ih s (by omega) hs

theorem unused_bound (hf : Rule f) {e s q : ℕ} (hs : 0 < s)
    (hc : s < 2*3^e) (hq : q.Prime) (h3 : q ≠ 3)
    (fresh : ∀ i, 1 ≤ i → i < 3^e + s → f i ≠ q * f s) :
    f (3^e+s) ≤ q * f s := by
  have hrow : Nat.log 3 (3^e + s) = e := Nat.log_eq_of_pow_le_of_lt_pow (by omega)
    (by rw [pow_succ]; omega)
  have h := (hf (3^e+s) (by omega)).2
  simp only [hrow, Nat.add_sub_cancel_left] at h
  exact (h hs).2 ⟨⟨q,hq,h3,rfl⟩,fresh⟩

private theorem lower_row {i e h s : ℕ} (hi : i < 3^(e+1)) (he : i = 3^h+s) :
    h ≤ e := by
  by_contra! hgt
  have := Nat.pow_le_pow_right (by decide : 0 < 3) hgt
  omega

/-- Every prime divisor apart from 3 is bounded by the prime of its row.
Only strict increase of the chosen primes Q is needed. -/
theorem row_bound (hf : Rule f) (hQ : StrictMono Q)
    (hq : ∀ i, (Q i).Prime ∧ Q i ≠ 3) (n : ℕ) :
    ∀ e, 0 < n → n < 3^(e+1) →
    ∀ p : ℕ, p.Prime → p ≠ 3 → p ∣ f n → p ≤ Q e := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro e hn hne p hp hp3 hpd
    rcases split_row hf hn with ⟨a,ha,hv⟩|⟨k,s,q,hs,hc,he,hqp,hq3,hv,_⟩
    · rw [hv,ha] at hpd
      exact (hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
        (hp.dvd_of_dvd_pow hpd))).elim
    have hke := lower_row hne he
    have hk : 0 < 3^k := by positivity
    have h3k : n < 3^(k+1) := by rw [pow_succ]; omega
    have hsn : s < n := by omega
    rw [hv] at hpd
    rcases hp.dvd_mul.mp hpd with hpq|hps
    · have epq := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
      subst p
      refine le_trans ?_ (hQ.monotone hke)
      apply Nat.le_of_mul_le_mul_right _ (positive hf hs)
      rw [← hv, he]
      apply unused_bound hf hs hc (hq k).1 (hq k).2
      intro i hi hlt hit
      have hin : i < n := by omega
      rcases split_row hf hi with ⟨a,ha,hw⟩|⟨b,t,r,ht,hb,he',hr,hr3,hw,_⟩
      · have hprime : Q k ∣ 3^a := ⟨f s,by rw [← ha,← hw,hit]⟩
        exact (hq k).2 ((Nat.prime_dvd_prime_iff_eq (hq k).1 Nat.prime_three).mp
          ((hq k).1.dvd_of_dvd_pow hprime))
      have hbk := lower_row (lt_trans hin h3k) he'
      have hh := hw.symm.trans hit
      have hdiv : Q k ∣ r * f t := ⟨f s,hh⟩
      rcases (hq k).1.dvd_mul.mp hdiv with hrq | hqt
      · have er := (Nat.prime_dvd_prime_iff_eq (hq k).1 hr).mp hrq
        subst r
        have hts := inj hf ht hs (Nat.mul_left_cancel (hq k).1.pos hh)
        subst t
        have hltb : b < k := by
          by_contra! h
          have := Nat.pow_le_pow_right (by decide : 0 < 3) h
          omega
        exact (hQ hltb).not_ge (ih i hin b hi (by rw [pow_succ]; omega)
          _ (hq k).1 (hq k).2 ⟨f s,hw⟩)
      -- Q k comes from the parent. This forces a repeated leading exponent.
      have ht2 : t < 2*3^k := lt_of_lt_of_le hb
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbk))
      have htlow : 3^k ≤ t := by
        by_contra! h
        cases k with
        | zero => simp at h; omega
        | succ k =>
          exact (hQ (show k < k+1 by omega)).not_ge
            (ih t (by omega) k ht h _ (hq _).1 (hq _).2 hqt)
      have hbk' : b = k := by
        by_contra h
        have ha := Nat.pow_le_pow_right (by decide : 0 < 3) (show b+1 ≤ k by omega)
        rw [pow_succ] at ha
        omega
      subst b
      have hts : t < s := by omega
      rcases split_row hf ht with ⟨a,ha,hz⟩|⟨c,u,v,hu,hcu,ht',hv',hv3,hz,_⟩
      · rw [hz,ha] at hqt
        exact (hq k).2 ((Nat.prime_dvd_prime_iff_eq (hq k).1 Nat.prime_three).mp
          ((hq k).1.dvd_of_dvd_pow hqt))
      have hck : c = k := by
        rcases lt_trichotomy c k with h|h|h
        · have ha := Nat.pow_le_pow_right (by decide : 0 < 3) h
          rw [pow_succ] at ha
          omega
        · exact h
        · have ha := Nat.pow_le_pow_right (by decide : 0 < 3) h
          rw [pow_succ] at ha
          omega
      subst c
      have hu3 : u < 3^k := by omega
      rw [hz] at hqt
      have hvq : Q k = v := by
        rcases (hq k).1.dvd_mul.mp hqt with hqv|hqu
        · exact (Nat.prime_dvd_prime_iff_eq (hq k).1 hv').mp hqv
        cases k with
        | zero => simp at hu3; omega
        | succ k =>
          exact ((hQ (show k < k+1 by omega)).not_ge
            (ih u (by omega) k hu hu3 _ (hq _).1 (hq _).2 hqu)).elim
      subst v
      rw [hz, mul_left_comm] at hh
      have hru := Nat.mul_left_cancel (hq k).1.pos hh
      have hle : f t ≤ r * f u := by
        rw [ht']
        apply unused_bound hf hu hcu hr hr3
        intro j hj hjt
        rw [hru]
        exact ordered_ne hf hj (by omega)
      rw [hz] at hle
      have hqr := Nat.le_of_mul_le_mul_right hle (positive hf hu)
      have hrq := ih i hin k hi (lt_trans hin h3k) r hr hr3 ⟨f t,hw⟩
      have hr' : r = Q k := le_antisymm hrq hqr
      subst r
      exact ordered_ne hf ht hts (hz.trans hru)
    · exact ih s hsn e hs (lt_trans hsn hne) p hp hp3 hps

end TernaryDoudna

namespace TernaryDoudna

/-- Zero-based enumeration of the allowed multipliers, as in the A364958
reduction by @vavo on Left to Solve. -/
def allowed (p : ℕ) := p.Prime ∧ p ≠ 3
instance (p : ℕ) : Decidable (allowed p) := by unfold allowed; infer_instance
noncomputable def q : ℕ → ℕ := Nat.nth allowed

theorem inf_primes : (Set.ofPred allowed).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro i
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes (i+5)
  exact ⟨p,⟨h,by omega⟩,by omega⟩

theorem qmono : StrictMono q := Nat.nth_strictMono inf_primes

theorem q_allowed (i : ℕ) : allowed (q i) :=
  Nat.nth_mem_of_infinite inf_primes i

theorem q_eq {i p : ℕ} (h : allowed p) (hi : Nat.count allowed p = i) :
    q i = p := by
  rw [← hi]
  exact Nat.nth_count h

theorem upper {f : ℕ → ℕ} (hf : Rule f) {n e : ℕ} (hn : 0 < n)
    (he : n < 3^(e+1)) {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hpd : p ∣ f n) :
    p ≤ q e := row_bound hf qmono q_allowed _ e hn he _ hp hp3 hpd

private theorem prod_bound (c : ℕ) (L : List ℕ) (h : ∀ i ∈ L, i ≤ c) :
    L.prod ≤ c^L.length := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem fixed_bound {f : ℕ → ℕ} (hf : Rule f) {n : ℕ} (hn : 0 < n)
    (h3 : ¬ 3 ∣ n) (heq : f n = n) :
    n ≤ q (Nat.log 3 n) ^ n.primeFactorsList.length := by
  refine le_trans (Nat.prod_primeFactorsList hn.ne').symm.le (prod_bound _ _ ?_)
  intro p hp
  have hd := Nat.dvd_of_mem_primeFactorsList hp
  have hp3 : p ≠ 3 := by rintro rfl; exact h3 hd
  exact upper hf hn (Nat.lt_pow_succ_log_self (by decide : 1 < 3) n)
    (Nat.prime_of_mem_primeFactorsList hp) hp3 (by rwa [heq])

end TernaryDoudna

/-!
Dyadic estimate from the least common multiple, following the A364958
reduction by @vavo, with a cutoff for the improved bound q_e.
-/
namespace TernaryDoudna

private theorem dyadic (k : ℕ) :
    2^k ≤ (k+1) + k * Nat.primeCounting (2^k) := by
  have h : (0:ℕ) < 2^k := by positivity
  have hl : Nat.lcmUpto (2^k) ≤ (2^k)^Nat.primeCounting (2^k) := by
    rw [Nat.lcmUpto_eq_prod_pow_log, ← Nat.primesLE_card_eq_primeCounting]
    calc
      _ ≤ ∏ _p ∈ Nat.primesLE (2^k), 2^k :=
        Finset.prod_le_prod' fun p _ => Nat.pow_log_le_self p h.ne'
      _ = _ := by simp
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply le_trans (Chebyshev.two_pow_le_mul_lcmUpto _)
  rw [pow_add, pow_mul, pow_succ _ k]
  exact Nat.mul_le_mul (by omega) hl

private theorem lower (k : ℕ) (hk : 11 ≤ k) :
    k + 1 + k * (10 * k + 10) < 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith

private theorem count_gap (n : ℕ) : Nat.count Nat.Prime n ≤ Nat.count allowed n + 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ]
    by_cases h : n = 3
    · subst n; decide
    by_cases hp : n.Prime <;> simp [allowed, h, hp] <;> omega

theorem late_q (e : ℕ) (he : 110 ≤ e) : q e ≤ 2^(e/10) := by
  let k := e/10
  have hk : 11 ≤ k := by unfold k; omega
  have hp : 10*k+10 < Nat.primeCounting (2^k) := by
    by_contra! h
    exact (lower k hk).not_ge ((dyadic k).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left k h) (k+1)))
  by_contra! h
  have hmono := Nat.monotone_primeCounting' (show 2^k+1 ≤ q e by exact h)
  have hg := count_gap (q e)
  have hx : Nat.count allowed (q e) = e := Nat.count_nth_of_infinite inf_primes e
  change Nat.primeCounting (2^k) ≤ Nat.count Nat.Prime (q e) at hmono
  have : e < 10*k+10 := by dsimp [k]; omega
  omega

theorem late_power {e d : ℕ} (he : 110 ≤ e) (hd : d ≤ 14) :
    q e ^ d < 3^e := by
  have ht := Nat.pow_le_pow_left (late_q e he) d
  apply lt_of_le_of_lt (ht.trans (Nat.pow_le_pow_right (by positivity) hd))
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  apply lt_of_lt_of_le (Nat.pow_lt_pow_left (by decide : (2:ℕ)^14 < 3^10)
    (show e/10 ≠ 0 by omega))
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cutoff {f : ℕ → ℕ} (hf : Rule f) {n : ℕ} (hn : 0 < n)
    (h3 : ¬ 3 ∣ n) (heq : f n = n) (hd : n.primeFactorsList.length ≤ 14) :
    Nat.log 3 n < 110 := by
  by_contra! h
  exact (late_power h hd).not_ge
    ((Nat.pow_log_le_self 3 hn.ne').trans (fixed_bound hf hn h3 heq))

end TernaryDoudna

namespace TernaryDoudna

/-- Certified upper bounds on the ternary exponent, indexed by degree. -/
def lastRow : ℕ → ℕ
  | 1 => 1
  | 2 => 5
  | 3 => 9
  | 4 => 14
  | 5 => 19
  | 6 => 25
  | 7 => 31
  | 8 => 37
  | 9 => 43
  | 10 => 49
  | 11 => 56
  | 12 => 62
  | 13 => 69
  | 14 => 76
  | _ => 0

private theorem step_le {p n r : ℕ} (hn : q n ≤ p) (hr : allowed r) (hpr : p < r) :
    q (n+1) ≤ r := by
  have he : q (Nat.count allowed r) = r := Nat.nth_count hr
  have hlt : n < Nat.count allowed r :=
    qmono.lt_iff_lt.mp ((lt_of_le_of_lt hn hpr).trans_eq he.symm)
  exact (qmono.monotone hlt).trans_eq he

private theorem pos0 : q 0 ≤ 2 := (q_eq (p := 2) (i := 0) (by decide) (by decide)).le
private theorem pos1 : q 1 ≤ 5 := step_le pos0 (by decide +kernel) (by decide)
private theorem pos2 : q 2 ≤ 7 := step_le pos1 (by decide +kernel) (by decide)
private theorem pos3 : q 3 ≤ 11 := step_le pos2 (by decide +kernel) (by decide)
private theorem pos4 : q 4 ≤ 13 := step_le pos3 (by decide +kernel) (by decide)
private theorem pos5 : q 5 ≤ 17 := step_le pos4 (by decide +kernel) (by decide)
private theorem pos6 : q 6 ≤ 19 := step_le pos5 (by decide +kernel) (by decide)
private theorem pos7 : q 7 ≤ 23 := step_le pos6 (by decide +kernel) (by decide)
private theorem pos8 : q 8 ≤ 29 := step_le pos7 (by decide +kernel) (by decide)
private theorem pos9 : q 9 ≤ 31 := step_le pos8 (by decide +kernel) (by decide)
private theorem pos10 : q 10 ≤ 37 := step_le pos9 (by decide +kernel) (by decide)
private theorem pos11 : q 11 ≤ 41 := step_le pos10 (by decide +kernel) (by decide)
private theorem pos12 : q 12 ≤ 43 := step_le pos11 (by decide +kernel) (by decide)
private theorem pos13 : q 13 ≤ 47 := step_le pos12 (by decide +kernel) (by decide)
private theorem pos14 : q 14 ≤ 53 := step_le pos13 (by decide +kernel) (by decide)
private theorem pos15 : q 15 ≤ 59 := step_le pos14 (by decide +kernel) (by decide)
private theorem pos16 : q 16 ≤ 61 := step_le pos15 (by decide +kernel) (by decide)
private theorem pos17 : q 17 ≤ 67 := step_le pos16 (by decide +kernel) (by decide)
private theorem pos18 : q 18 ≤ 71 := step_le pos17 (by decide +kernel) (by decide)
private theorem pos19 : q 19 ≤ 73 := step_le pos18 (by decide +kernel) (by decide)
private theorem pos20 : q 20 ≤ 79 := step_le pos19 (by decide +kernel) (by decide)
private theorem pos21 : q 21 ≤ 83 := step_le pos20 (by decide +kernel) (by decide)
private theorem pos22 : q 22 ≤ 89 := step_le pos21 (by decide +kernel) (by decide)
private theorem pos23 : q 23 ≤ 97 := step_le pos22 (by decide +kernel) (by decide)
private theorem pos24 : q 24 ≤ 101 := step_le pos23 (by decide +kernel) (by decide)
private theorem pos25 : q 25 ≤ 103 := step_le pos24 (by decide +kernel) (by decide)
private theorem pos26 : q 26 ≤ 107 := step_le pos25 (by decide +kernel) (by decide)
private theorem pos27 : q 27 ≤ 109 := step_le pos26 (by decide +kernel) (by decide)
private theorem pos28 : q 28 ≤ 113 := step_le pos27 (by decide +kernel) (by decide)
private theorem pos29 : q 29 ≤ 127 := step_le pos28 (by decide +kernel) (by decide)
private theorem pos30 : q 30 ≤ 131 := step_le pos29 (by decide +kernel) (by decide)
private theorem pos31 : q 31 ≤ 137 := step_le pos30 (by decide +kernel) (by decide)
private theorem pos32 : q 32 ≤ 139 := step_le pos31 (by decide +kernel) (by decide)
private theorem pos33 : q 33 ≤ 149 := step_le pos32 (by decide +kernel) (by decide)
private theorem pos34 : q 34 ≤ 151 := step_le pos33 (by decide +kernel) (by decide)
private theorem pos35 : q 35 ≤ 157 := step_le pos34 (by decide +kernel) (by decide)
private theorem pos36 : q 36 ≤ 163 := step_le pos35 (by decide +kernel) (by decide)
private theorem pos37 : q 37 ≤ 167 := step_le pos36 (by decide +kernel) (by decide)
private theorem pos38 : q 38 ≤ 173 := step_le pos37 (by decide +kernel) (by decide)
private theorem pos39 : q 39 ≤ 179 := step_le pos38 (by decide +kernel) (by decide)
private theorem pos40 : q 40 ≤ 181 := step_le pos39 (by decide +kernel) (by decide)
private theorem pos41 : q 41 ≤ 191 := step_le pos40 (by decide +kernel) (by decide)
private theorem pos42 : q 42 ≤ 193 := step_le pos41 (by decide +kernel) (by decide)
private theorem pos43 : q 43 ≤ 197 := step_le pos42 (by decide +kernel) (by decide)
private theorem pos44 : q 44 ≤ 199 := step_le pos43 (by decide +kernel) (by decide)
private theorem pos45 : q 45 ≤ 211 := step_le pos44 (by decide +kernel) (by decide)
private theorem pos46 : q 46 ≤ 223 := step_le pos45 (by decide +kernel) (by decide)
private theorem pos47 : q 47 ≤ 227 := step_le pos46 (by decide +kernel) (by decide)
private theorem pos48 : q 48 ≤ 229 := step_le pos47 (by decide +kernel) (by decide)
private theorem pos49 : q 49 ≤ 233 := step_le pos48 (by decide +kernel) (by decide)
private theorem pos50 : q 50 ≤ 239 := step_le pos49 (by decide +kernel) (by decide)
private theorem pos51 : q 51 ≤ 241 := step_le pos50 (by decide +kernel) (by decide)
private theorem pos52 : q 52 ≤ 251 := step_le pos51 (by decide +kernel) (by decide)
private theorem pos53 : q 53 ≤ 257 := step_le pos52 (by decide +kernel) (by decide)
private theorem pos54 : q 54 ≤ 263 := step_le pos53 (by decide +kernel) (by decide)
private theorem pos55 : q 55 ≤ 269 := step_le pos54 (by decide +kernel) (by decide)
private theorem pos56 : q 56 ≤ 271 := step_le pos55 (by decide +kernel) (by decide)
private theorem pos57 : q 57 ≤ 277 := step_le pos56 (by decide +kernel) (by decide)
private theorem pos58 : q 58 ≤ 281 := step_le pos57 (by decide +kernel) (by decide)
private theorem pos59 : q 59 ≤ 283 := step_le pos58 (by decide +kernel) (by decide)
private theorem pos60 : q 60 ≤ 293 := step_le pos59 (by decide +kernel) (by decide)
private theorem pos61 : q 61 ≤ 307 := step_le pos60 (by decide +kernel) (by decide)
private theorem pos62 : q 62 ≤ 311 := step_le pos61 (by decide +kernel) (by decide)
private theorem pos63 : q 63 ≤ 313 := step_le pos62 (by decide +kernel) (by decide)
private theorem pos64 : q 64 ≤ 317 := step_le pos63 (by decide +kernel) (by decide)
private theorem pos65 : q 65 ≤ 331 := step_le pos64 (by decide +kernel) (by decide)
private theorem pos66 : q 66 ≤ 337 := step_le pos65 (by decide +kernel) (by decide)
private theorem pos67 : q 67 ≤ 347 := step_le pos66 (by decide +kernel) (by decide)
private theorem pos68 : q 68 ≤ 349 := step_le pos67 (by decide +kernel) (by decide)
private theorem pos69 : q 69 ≤ 353 := step_le pos68 (by decide +kernel) (by decide)
private theorem pos70 : q 70 ≤ 359 := step_le pos69 (by decide +kernel) (by decide)
private theorem pos71 : q 71 ≤ 367 := step_le pos70 (by decide +kernel) (by decide)
private theorem pos72 : q 72 ≤ 373 := step_le pos71 (by decide +kernel) (by decide)
private theorem pos73 : q 73 ≤ 379 := step_le pos72 (by decide +kernel) (by decide)
private theorem pos74 : q 74 ≤ 383 := step_le pos73 (by decide +kernel) (by decide)
private theorem pos75 : q 75 ≤ 389 := step_le pos74 (by decide +kernel) (by decide)
private theorem pos76 : q 76 ≤ 397 := step_le pos75 (by decide +kernel) (by decide)
private theorem pos77 : q 77 ≤ 401 := step_le pos76 (by decide +kernel) (by decide)
private theorem pos78 : q 78 ≤ 409 := step_le pos77 (by decide +kernel) (by decide)
private theorem pos79 : q 79 ≤ 419 := step_le pos78 (by decide +kernel) (by decide)
private theorem pos80 : q 80 ≤ 421 := step_le pos79 (by decide +kernel) (by decide)
private theorem pos81 : q 81 ≤ 431 := step_le pos80 (by decide +kernel) (by decide)
private theorem pos82 : q 82 ≤ 433 := step_le pos81 (by decide +kernel) (by decide)
private theorem pos83 : q 83 ≤ 439 := step_le pos82 (by decide +kernel) (by decide)
private theorem pos84 : q 84 ≤ 443 := step_le pos83 (by decide +kernel) (by decide)
private theorem pos85 : q 85 ≤ 449 := step_le pos84 (by decide +kernel) (by decide)
private theorem pos86 : q 86 ≤ 457 := step_le pos85 (by decide +kernel) (by decide)
private theorem pos87 : q 87 ≤ 461 := step_le pos86 (by decide +kernel) (by decide)
private theorem pos88 : q 88 ≤ 463 := step_le pos87 (by decide +kernel) (by decide)
private theorem pos89 : q 89 ≤ 467 := step_le pos88 (by decide +kernel) (by decide)
private theorem pos90 : q 90 ≤ 479 := step_le pos89 (by decide +kernel) (by decide)
private theorem pos91 : q 91 ≤ 487 := step_le pos90 (by decide +kernel) (by decide)
private theorem pos92 : q 92 ≤ 491 := step_le pos91 (by decide +kernel) (by decide)
private theorem pos93 : q 93 ≤ 499 := step_le pos92 (by decide +kernel) (by decide)
private theorem pos94 : q 94 ≤ 503 := step_le pos93 (by decide +kernel) (by decide)
private theorem pos95 : q 95 ≤ 509 := step_le pos94 (by decide +kernel) (by decide)
private theorem pos96 : q 96 ≤ 521 := step_le pos95 (by decide +kernel) (by decide)
private theorem pos97 : q 97 ≤ 523 := step_le pos96 (by decide +kernel) (by decide)
private theorem pos98 : q 98 ≤ 541 := step_le pos97 (by decide +kernel) (by decide)
private theorem pos99 : q 99 ≤ 547 := step_le pos98 (by decide +kernel) (by decide)
private theorem pos100 : q 100 ≤ 557 := step_le pos99 (by decide +kernel) (by decide)
private theorem pos101 : q 101 ≤ 563 := step_le pos100 (by decide +kernel) (by decide)
private theorem pos102 : q 102 ≤ 569 := step_le pos101 (by decide +kernel) (by decide)
private theorem pos103 : q 103 ≤ 571 := step_le pos102 (by decide +kernel) (by decide)
private theorem pos104 : q 104 ≤ 577 := step_le pos103 (by decide +kernel) (by decide)
private theorem pos105 : q 105 ≤ 587 := step_le pos104 (by decide +kernel) (by decide)
private theorem pos106 : q 106 ≤ 593 := step_le pos105 (by decide +kernel) (by decide)
private theorem pos107 : q 107 ≤ 599 := step_le pos106 (by decide +kernel) (by decide)
private theorem pos108 : q 108 ≤ 601 := step_le pos107 (by decide +kernel) (by decide)
private theorem pos109 : q 109 ≤ 607 := step_le pos108 (by decide +kernel) (by decide)

private theorem outside {e d b m p : ℕ} (h₁ : b ≤ e) (h₂ : e ≤ m)
    (hp : q m ≤ p) (h : p^d < 3^b) : q e ^ d < 3^e := by
  exact lt_of_le_of_lt (Nat.pow_le_pow_left ((qmono.monotone h₂).trans hp) d)
    (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) h₁))

theorem bound_row {e d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 14) (h : 3^e ≤ q e ^ d) :
    e ≤ lastRow d := by
  have he : e < 110 := by
    by_contra! hx
    exact (late_power hx hd').not_ge h
  by_contra! hfail
  apply h.not_gt
  interval_cases d
  · change 1 < e at hfail
    by_cases h2 : e ≤ 2
    · exact outside (b := 2) (by omega) h2 pos2 (by decide +kernel)
    by_cases h7 : e ≤ 7
    · exact outside (b := 3) (by omega) h7 pos7 (by decide +kernel)
    exact outside (b := 8) (by omega) (by omega) pos109 (by decide +kernel)
  · change 5 < e at hfail
    by_cases h7 : e ≤ 7
    · exact outside (b := 6) (by omega) h7 pos7 (by decide +kernel)
    by_cases h20 : e ≤ 20
    · exact outside (b := 8) (by omega) h20 pos20 (by decide +kernel)
    exact outside (b := 21) (by omega) (by omega) pos109 (by decide +kernel)
  · change 9 < e at hfail
    by_cases h10 : e ≤ 10
    · exact outside (b := 10) (by omega) h10 pos10 (by decide +kernel)
    by_cases h14 : e ≤ 14
    · exact outside (b := 11) (by omega) h14 pos14 (by decide +kernel)
    by_cases h51 : e ≤ 51
    · exact outside (b := 15) (by omega) h51 pos51 (by decide +kernel)
    exact outside (b := 52) (by omega) (by omega) pos109 (by decide +kernel)
  · change 14 < e at hfail
    by_cases h16 : e ≤ 16
    · exact outside (b := 15) (by omega) h16 pos16 (by decide +kernel)
    by_cases h25 : e ≤ 25
    · exact outside (b := 17) (by omega) h25 pos25 (by decide +kernel)
    exact outside (b := 26) (by omega) (by omega) pos109 (by decide +kernel)
  · change 19 < e at hfail
    by_cases h20 : e ≤ 20
    · exact outside (b := 20) (by omega) h20 pos20 (by decide +kernel)
    by_cases h23 : e ≤ 23
    · exact outside (b := 21) (by omega) h23 pos23 (by decide +kernel)
    by_cases h42 : e ≤ 42
    · exact outside (b := 24) (by omega) h42 pos42 (by decide +kernel)
    exact outside (b := 43) (by omega) (by omega) pos109 (by decide +kernel)
  · change 25 < e at hfail
    by_cases h28 : e ≤ 28
    · exact outside (b := 26) (by omega) h28 pos28 (by decide +kernel)
    by_cases h44 : e ≤ 44
    · exact outside (b := 29) (by omega) h44 pos44 (by decide +kernel)
    exact outside (b := 45) (by omega) (by omega) pos109 (by decide +kernel)
  · change 31 < e at hfail
    by_cases h34 : e ≤ 34
    · exact outside (b := 32) (by omega) h34 pos34 (by decide +kernel)
    by_cases h51 : e ≤ 51
    · exact outside (b := 35) (by omega) h51 pos51 (by decide +kernel)
    exact outside (b := 52) (by omega) (by omega) pos109 (by decide +kernel)
  · change 37 < e at hfail
    by_cases h40 : e ≤ 40
    · exact outside (b := 38) (by omega) h40 pos40 (by decide +kernel)
    by_cases h57 : e ≤ 57
    · exact outside (b := 41) (by omega) h57 pos57 (by decide +kernel)
    exact outside (b := 58) (by omega) (by omega) pos109 (by decide +kernel)
  · change 43 < e at hfail
    by_cases h45 : e ≤ 45
    · exact outside (b := 44) (by omega) h45 pos45 (by decide +kernel)
    by_cases h56 : e ≤ 56
    · exact outside (b := 46) (by omega) h56 pos56 (by decide +kernel)
    exact outside (b := 57) (by omega) (by omega) pos109 (by decide +kernel)
  · change 49 < e at hfail
    by_cases h51 : e ≤ 51
    · exact outside (b := 50) (by omega) h51 pos51 (by decide +kernel)
    by_cases h60 : e ≤ 60
    · exact outside (b := 52) (by omega) h60 pos60 (by decide +kernel)
    exact outside (b := 61) (by omega) (by omega) pos109 (by decide +kernel)
  · change 56 < e at hfail
    by_cases h60 : e ≤ 60
    · exact outside (b := 57) (by omega) h60 pos60 (by decide +kernel)
    by_cases h83 : e ≤ 83
    · exact outside (b := 61) (by omega) h83 pos83 (by decide +kernel)
    exact outside (b := 84) (by omega) (by omega) pos109 (by decide +kernel)
  · change 62 < e at hfail
    by_cases h64 : e ≤ 64
    · exact outside (b := 63) (by omega) h64 pos64 (by decide +kernel)
    by_cases h74 : e ≤ 74
    · exact outside (b := 65) (by omega) h74 pos74 (by decide +kernel)
    exact outside (b := 75) (by omega) (by omega) pos109 (by decide +kernel)
  · change 69 < e at hfail
    by_cases h71 : e ≤ 71
    · exact outside (b := 70) (by omega) h71 pos71 (by decide +kernel)
    by_cases h83 : e ≤ 83
    · exact outside (b := 72) (by omega) h83 pos83 (by decide +kernel)
    exact outside (b := 84) (by omega) (by omega) pos109 (by decide +kernel)
  · change 76 < e at hfail
    by_cases h79 : e ≤ 79
    · exact outside (b := 77) (by omega) h79 pos79 (by decide +kernel)
    by_cases h97 : e ≤ 97
    · exact outside (b := 80) (by omega) h97 pos97 (by decide +kernel)
    exact outside (b := 98) (by omega) (by omega) pos109 (by decide +kernel)

theorem fixed_row {f : ℕ → ℕ} (hf : Rule f) {n : ℕ} (hn : 0 < n)
    (h3 : ¬ 3 ∣ n) (heq : f n = n) (hd : 1 ≤ n.primeFactorsList.length)
    (hd' : n.primeFactorsList.length ≤ 14) :
    Nat.log 3 n ≤ lastRow n.primeFactorsList.length :=
  bound_row hd hd' ((Nat.pow_log_le_self 3 hn.ne').trans (fixed_bound hf hn h3 heq))

end TernaryDoudna

/-! Arithmetic on lists of fixed-width words stored in a single natural number.
The low word of a vector has index zero. All bounds here are proved in ℕ. -/
namespace TernaryDoudna.Bits

def slot (w x i : ℕ) := x / 2^(w*i) % 2^w

def Packed (w n x : ℕ) (f : ℕ → ℕ) : Prop :=
  x < 2^(w*n) ∧ ∀ i, i < n → slot w x i = f i

namespace Packed
variable {w n x y a b c d : ℕ} {f g : ℕ → ℕ}

theorem width (hx : Packed w n x f) {i : ℕ} (hi : i < n) : f i < 2^w := by
  rw [← hx.2 i hi]
  exact Nat.mod_lt _ (by positivity)

theorem zero : Packed w 0 0 f := by simp [Packed]

theorem zero_iff : Packed w 0 x f ↔ x = 0 := by simp [Packed]

theorem ext (hx : Packed w n x f) (h : ∀ i, i < n → f i = g i) : Packed w n x g :=
  ⟨hx.1, fun i hi => (hx.2 i hi).trans (h i hi)⟩

theorem low (hx : Packed w (n+1) x f) : x % 2^w = f 0 := by
  simpa [slot] using hx.2 0 (by omega)

theorem tail (hx : Packed w (n+1) x f) :
    Packed w n (x/2^w) (fun i => f (i+1)) := by
  constructor
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← Nat.mul_succ]
    exact hx.1
  · intro i hi
    dsimp only
    rw [← hx.2 (i+1) (by omega)]
    simp only [slot,Nat.div_div_eq_div_mul,← pow_add, Nat.mul_succ]
    rw [Nat.add_comm w]

theorem cons (ha : a < 2^w) (h : Packed w n x (fun i => f (i+1)))
    (he : a = f 0) : Packed w (n+1) (a + 2^w*x) f := by
  constructor
  · rw [Nat.mul_succ, pow_add, Nat.mul_comm (2^(w*n))]
    have ht := Nat.mul_le_mul_left (2^w) (show x+1 ≤ 2^(w*n) from h.1)
    rw [Nat.mul_succ] at ht
    omega
  rintro (_|i) hi
  · simp [slot,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,he.symm]
  · have hv := h.2 i (by omega)
    dsimp only at hv
    rw [← hv]
    simp only [slot,Nat.mul_succ,pow_add]
    rw [Nat.mul_comm _ (2^w), ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, zero_add]

private theorem rebuild (hx : Packed w (n+1) x f) :
    x = f 0 + 2^w * (x/2^w) := by
  rw [← hx.low,Nat.mod_add_div]

theorem scale (hx : Packed w n x f) (c : ℕ)
    (h : ∀ i, i < n → f i * c < 2^w) :
    Packed w n (x*c) (fun i => f i * c) := by
  induction n generalizing x f with
  | zero => rw [zero_iff.mp hx,zero_mul]; exact zero
  | succ n ih =>
    rw [show x*c = f 0*c+2^w*((x/2^w)*c) by
      conv_lhs => rw [hx.rebuild]
      rw [Nat.add_mul,Nat.mul_assoc]]
    exact cons (h 0 (by omega)) (ih hx.tail (fun i hi => h _ (by omega))) rfl

theorem plus (hx : Packed w n x f) (hy : Packed w n y g)
    (h : ∀ i, i < n → f i + g i < 2^w) :
    Packed w n (x+y) (fun i => f i + g i) := by
  induction n generalizing x y f g with
  | zero => rw [zero_iff.mp hx,zero_iff.mp hy]; exact zero
  | succ n ih =>
    rw [show x+y = (f 0+g 0)+2^w*(x/2^w+y/2^w) by
      conv_lhs => rw [hx.rebuild,hy.rebuild]
      rw [Nat.mul_add]; omega]
    exact cons (h 0 (by omega)) (ih hx.tail hy.tail (fun i hi => h _ (by omega))) rfl

theorem mono (hx : Packed w n x f) (hy : Packed w n y g)
    (h : ∀ i, i < n → f i ≤ g i) : x ≤ y := by
  induction n generalizing x y f g with
  | zero => rw [zero_iff.mp hx,zero_iff.mp hy]
  | succ n ih =>
    exact hx.rebuild.trans_le ((Nat.add_le_add (h 0 (by omega)) (Nat.mul_le_mul_left _
       (ih hx.tail hy.tail (fun i hi => h _ (by omega))))).trans_eq hy.rebuild.symm)

theorem minus (hx : Packed w n x f) (hy : Packed w n y g)
    (h : ∀ i, i < n → g i ≤ f i) :
    Packed w n (x-y) (fun i => f i - g i) := by
  induction n generalizing x y f g with
  | zero => rw [zero_iff.mp hx,zero_iff.mp hy]; exact zero
  | succ n ih =>
    have ht := ih hx.tail hy.tail (fun i hi => h _ (by omega))
    have hle := hy.tail.mono hx.tail (fun i hi => h _ (by omega))
    have h0 := h 0 (by omega)
    have b := Nat.mul_le_mul_left (2^w) hle
    rw [show x-y = (f 0-g 0)+2^w*(x/2^w-y/2^w) by
      conv_lhs => rw [hx.rebuild,hy.rebuild]
      rw [Nat.mul_sub]; omega]
    exact cons (lt_of_le_of_lt (Nat.sub_le _ _) (hx.width (by omega))) ht rfl


theorem band (hx : Packed w n x f) (hy : Packed w n y g) :
    Packed w n (x &&& y) (fun i => f i &&& g i) := by
  refine ⟨Nat.and_lt_two_pow _ hy.1, ?_⟩
  intro i hi
  simp only [slot, Nat.and_div_two_pow, Nat.and_mod_two_pow]
  exact congrArg₂ (· &&& ·) (hx.2 i hi) (hy.2 i hi)

theorem const (hx : Packed w n x (fun _ => 1)) (c : ℕ) (hc : c < 2^w) :
    Packed w n (x*c) (fun _ => c) := by
  simpa only [one_mul] using hx.scale c (by intros; simpa only [one_mul] using hc)

theorem cut (hx : Packed w n x f) (ho : Packed w n y (fun _ => 1))
    (hk : a+b ≤ w) :
    Packed w n ((x >>> a) &&& (y * (2^b-1))) (fun i => f i / 2^a % 2^b) := by
  have hm := ho.const (2^b-1) (by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show b ≤ w by omega)
    have : 0 < 2^b := by positivity
    omega)
  refine ⟨Nat.and_lt_two_pow _ hm.1, ?_⟩
  intro i hi
  change slot w ((x >>> a) &&& (y * (2^b-1))) i = f i / 2^a % 2^b
  have hd : 2^b ∣ 2^w := Nat.pow_dvd_pow 2 (by omega)
  have hd' : 2^a * 2^b ∣ 2^w := by rw [← pow_add]; exact Nat.pow_dvd_pow 2 hk
  rw [slot, Nat.and_div_two_pow,Nat.and_mod_two_pow,show (y * (2^b-1)) / 2^(w*i) % 2^w =
    2^b-1 from hm.2 i hi,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ hd]
  rw [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul, Nat.mul_comm,← Nat.div_div_eq_div_mul,
    ← Nat.mod_mul_right_div_self,← Nat.mod_mod_of_dvd _ hd',Nat.mod_mul_right_div_self]
  change (slot w x i / 2^a) % 2^b = _
  rw [hx.2 i hi]
theorem trim (hx : Packed w n x f) (ho : Packed w n y (fun _ => 1))
    (hk : a+b ≤ w) (h : ∀ i, i < n → f i / 2^a < 2^b) :
    Packed w n ((x >>> a) &&& (y * (2^b-1))) (fun i => f i / 2^a) :=
  (hx.cut ho hk).ext (fun i hi => Nat.mod_eq_of_lt (h i hi))

theorem even_slot (i : ℕ) : slot w x (2*i) = slot (w+w) x i % 2^w := by
  rw [slot,slot,pow_add,Nat.mod_mul_right_mod,show w*(2*i)=(w+w)*i by ring]

theorem odd_slot (i : ℕ) : slot w x (2*i+1) = slot (w+w) x i / 2^w := by
  rw [slot,slot,pow_add,Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul,← pow_add,
    show w*(2*i+1)=(w+w)*i+w by ring]

theorem pair (hx : Packed w (2*n) x f) :
    Packed (w+w) n x (fun i => f (2*i) + 2^w*f (2*i+1)) := by
  refine ⟨by rw [show (w+w)*n = w*(2*n) by ring]; exact hx.1,?_⟩
  intro i hi
  dsimp only
  rw [← hx.2 _ (by omega),← hx.2 (2*i+1) (by omega), even_slot, odd_slot,
    Nat.mod_add_div]

theorem split (hx : Packed (w+w) n x f)
    (h : ∀ i, i<n → f i = g (2*i) + 2^w * g (2*i+1))
    (hl : ∀ i, i<n → g (2*i) < 2^w) :
    Packed w (2*n) x g := by
  refine ⟨by rw [show w*(2*n)=(w+w)*n by ring];exact hx.1,?_⟩
  intro j hj
  let i := j/2
  have hi : i < n := by dsimp [i]; omega
  rcases (show j=2*i ∨ j=2*i+1 by dsimp [i]; omega) with ht|ht
  · rw [ht,even_slot,hx.2 _ hi,h _ hi,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hl _ hi)]
  · rw [ht,odd_slot,hx.2 _ hi,h _ hi,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (hl _ hi), zero_add]

theorem double (ho : Packed (w+w) n y (fun _ => 1)) (hw : 0 < w) :
    Packed w (2*n) (y*(2^w+1)) (fun _ => 1) := by
  have hp := Nat.pow_lt_pow_right (by decide : 1 < 2) hw
  have hp' : 2 ≤ 2^w := by rw [pow_zero] at hp;omega
  have hc : 2^w+1 < 2^(w+w) := by
    rw [pow_add]
    have := Nat.mul_le_mul_right (2^w) hp'
    omega
  exact (ho.const _ hc).split (by intros; simp [Nat.add_comm]) (by intros; exact hp)

end Packed
end TernaryDoudna.Bits

/-! Divide many words at once using a proved reciprocal and separate
two equal-length strings of ternary digits. -/
namespace TernaryDoudna.Bits

def divOK (w M d c s b : ℕ) : Prop :=
  0 < d ∧ 2^s ≤ c*d ∧ (M-1)*(c*d-2^s) < 2^s ∧
  (M-1)*c < 2^w ∧ s+b ≤ w ∧ M ≤ 2^b*d

private theorem exact_quotient {w M d c s b x : ℕ} (h : divOK w M d c s b) (hx : x < M) :
    x*c / 2^s = x/d := by
  obtain ⟨hd,hle,hr,_⟩ := h
  refine Nat.div_eq_of_lt_le ?_ ?_
  · exact le_trans (Nat.mul_le_mul_left _ hle)
      (by rw [Nat.mul_comm c, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self x d))
  apply Nat.lt_of_mul_lt_mul_right (a := d)
  have hx' : x < (x/d+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (by omega)
  have hu : x*(c*d-2^s) < 2^s := lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (show x ≤ M-1 by omega)) hr
  rw [Nat.mul_sub] at hu
  have hz := Nat.mul_le_mul_right (2^s) (show x+1 ≤ (x/d+1)*d from hx')
  rw [Nat.succ_mul,Nat.mul_assoc,Nat.mul_comm d] at hz
  rw [Nat.mul_assoc, Nat.mul_assoc _ (2^s)]
  omega

def quot (x o c s b : ℕ) :=
  ((x*c) >>> s) &&& (o * (2^b-1))

variable {w n x o M d c s b : ℕ} {f : ℕ → ℕ}

theorem quot_ok (hx : Packed w n x f) (ho : Packed w n o (fun _ => 1))
    (h : divOK w M d c s b) (hM : ∀ i, i<n → f i < M) :
    Packed w n (quot x o c s b) (fun i => f i / d) := by
  have hm := hx.scale c fun i hi => lt_of_le_of_lt
    (Nat.mul_le_mul_right c (show f i ≤ M-1 by have := hM i hi; omega)) h.2.2.2.1
  have hd := hm.trim ho h.2.2.2.2.1 (by
    intro i hi
    rw [exact_quotient h (hM i hi)]
    exact (Nat.div_lt_iff_lt_mul h.1).mpr ((hM i hi).trans_le h.2.2.2.2.2))
  exact hd.ext (fun i hi => exact_quotient h (hM i hi))

def pieces (d : ℕ) (f : ℕ → ℕ) (j : ℕ) :=
  if j%2 = 0 then f (j/2) % d else f (j/2) / d

theorem pieces_even (i : ℕ) : pieces d f (2*i) = f i % d := by
  simp [pieces]

theorem pieces_odd (i : ℕ) : pieces d f (2*i+1) = f i / d := by
  simp [pieces,show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega]

theorem piece_lt (hd : 0 < d) (hM : ∀ i, i<n → f i < d*d) :
    ∀ i, i<2*n → pieces d f i < d := by
  intro i hi
  rw [pieces]
  split
  · exact Nat.mod_lt _ hd
  · exact (Nat.div_lt_iff_lt_mul hd).mpr (hM _ (by omega))

def separate (x o w d c s b : ℕ) :=
  x + quot x o c s b * (2^w-d)

theorem separate_ok (hx : Packed (w+w) n x f) (ho : Packed (w+w) n o (fun _ => 1))
    (h : divOK (w+w) (d*d) d c s b) (ht : d ≤ 2^w) (hM : ∀ i, i<n → f i < d*d) :
    Packed w (2*n) (separate x o w d c s b) (pieces d f) := by
  have ht' : ∀ i, i<n → f i + f i/d * (2^w-d) = f i%d + 2^w*(f i/d) := by
    intro i _
    rw [Nat.mul_sub, Nat.mul_comm (f i/d), Nat.mul_comm (f i/d) d]
    have := Nat.mod_add_div (f i) d
    have := Nat.mul_le_mul_right (f i/d) ht
    omega
  have hs : ∀ i, i<n → f i + f i/d * (2^w-d) < 2^(w+w) := by
    intro i hi
    rw [ht' i hi, pow_add]
    have hc := (Nat.mod_lt (f i) h.1).trans_le ht
    have hb := ((Nat.div_lt_iff_lt_mul h.1).mpr (hM i hi)).trans_le ht
    have := Nat.mul_le_mul_left (2^w) (show f i/d+1 ≤ 2^w from hb)
    rw [Nat.mul_succ] at this
    omega
  have hy := (quot_ok hx ho h hM).scale (2^w-d)
    (fun i hi => lt_of_le_of_lt (Nat.le_add_left _ _) (hs i hi))
  apply (hx.plus hy hs).split
  · intro i hi
    rw [pieces_even,pieces_odd]
    exact ht' i hi
  · intro i _
    rw [pieces_even]
    exact (Nat.mod_lt (f i) h.1).trans_le ht

end TernaryDoudna.Bits

namespace TernaryDoudna.Bits

def wt (x : ℕ) := (Nat.digits 3 x).sum

theorem wt_zero : wt 0 = 0 := by simp [wt]
theorem wt_step (x : ℕ) : wt x = x % 3 + wt (x/3) := by
  by_cases h : x = 0
  · simp [h]
  unfold wt
  rw [Nat.digits_eq_cons_digits_div (by decide : 1<3) h,List.sum_cons]

theorem wt_split (k x : ℕ) :
    wt (x % 3^k) + wt (x / 3^k) = wt x := by
  induction k generalizing x with
  | zero => rw [pow_zero,Nat.mod_one,Nat.div_one,wt_zero,zero_add]
  | succ k ih =>
    rw [pow_succ',wt_step (x % (3*3^k)), Nat.mod_mul_right_mod,
      Nat.mod_mul_right_div_self,← Nat.div_div_eq_div_mul,Nat.add_assoc,ih,← wt_step]

theorem wt_small {k x : ℕ} (h : x < 3^k) : wt x ≤ 2*k := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero] at h
    rw [show x=0 by omega,wt_zero]
  | succ k ih =>
    rw [pow_succ] at h
    have := ih ((Nat.div_lt_iff_lt_mul (by decide : 0<3)).mpr h)
    rw [wt_step]
    omega

theorem wt_five {x : ℕ} (h : x < 243) :
    x = wt x + (x / 3 + x / 9 + x / 27 + x / 81)*2 := by
  have h1 := wt_step x
  have h2 := wt_step (x/3)
  have h3 := wt_step (x/3/3)
  have h4 := wt_step (x/3/3/3)
  have h5 := wt_step (x/3/3/3/3)
  rw [show x/3/3/3/3/3 = 0 by omega,wt_zero] at h5
  rw [show x/9=x/3/3 by rw [Nat.div_div_eq_div_mul],
    show x/27=x/3/3/3 by simp only [Nat.div_div_eq_div_mul],
    show x/81=x/3/3/3/3 by simp only [Nat.div_div_eq_div_mul]]
  omega

def five (x o : ℕ) :=
  x - (quot x o 171 9 7 + quot x o 57 9 7 + quot x o 19 9 7 + quot x o 203 14 2)*2

variable {w n x o k : ℕ} {f : ℕ → ℕ}

theorem five_ok (hx : Packed 16 n x f) (ho : Packed 16 n o (fun _ => 1))
    (hm : ∀ i, i<n → f i < 243) :
    Packed 16 n (five x o) (fun i => wt (f i)) := by
  have h1 := quot_ok hx ho (show divOK 16 243 3 171 9 7 by unfold divOK; decide +kernel) hm
  have h2 := quot_ok hx ho (show divOK 16 243 9 57 9 7 by unfold divOK; decide +kernel) hm
  have h3 := quot_ok hx ho (show divOK 16 243 27 19 9 7 by unfold divOK; decide +kernel) hm
  have h4 := quot_ok hx ho (show divOK 16 243 81 203 14 2 by unfold divOK; decide +kernel) hm
  have ha := h1.plus h2 (by intro i hi; have := hm i hi; omega)
  have hb := ha.plus h3 (by intro i hi; have := hm i hi; omega)
  have hc := hb.plus h4 (by intro i hi; have := hm i hi; omega)
  have hd := hc.scale 2 (by intro i hi; have := hm i hi; omega)
  have he := hx.minus hd (by intro i hi; have := wt_five (hm i hi);omega)
  exact he.ext (by intro i hi;have := wt_five (hm i hi); omega)

def combine (x o w : ℕ) :=
  (x &&& (o*255)) + ((x >>> w) &&& (o*255))

theorem combine_ok (hw : 8 ≤ w) (hk : k ≤ 20) (hm : ∀ i, i<n → f i < 3^k*3^k)
    (ho : Packed (w+w) n o (fun _ => 1))
    (hx : Packed w (2*n) x (fun i => wt (pieces (3^k) f i))) :
    Packed (w+w) n (combine x o w) (fun i => wt (f i)) := by
  have h := hx.pair
  have ha := h.cut ho (show 0+8 ≤ w+w by omega)
  have hb := h.cut ho (show w+8 ≤ w+w by omega)
  have md := piece_lt (by positivity) hm
  have bound : 2^8 ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
  have low : Packed (w+w) n (x &&& (o*255)) (fun i => wt (f i % 3^k)) := by
    rw [show x = x >>> 0 by simp]
    apply ha.ext
    intro i hi
    have hh := wt_small (md (2*i) (by omega))
    have hv := Nat.pow_dvd_pow 2 hw
    rw [pow_zero, Nat.div_one, Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hv _),
      Nat.add_zero, Nat.mod_mod,Nat.mod_eq_of_lt (show wt (pieces (3^k) f (2*i)) < 2^8 by omega),
      pieces_even]
  have high : Packed (w+w) n ((x >>> w) &&& (o*255)) (fun i => wt (f i / 3^k)) := by
    apply hb.ext
    intro i hi
    have hh := wt_small (md (2*i) (by omega))
    have hh' := wt_small (md (2*i+1) (by omega))
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by omega), zero_add,
      Nat.mod_eq_of_lt (by omega), pieces_odd]
  have hs := low.plus high (by
    intro i hi
    have hm' := hm i hi
    rw [← pow_add] at hm'
    rw [wt_split]
    have := wt_small hm'
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 8 ≤ w+w by omega)
    omega)
  exact hs.ext (fun i _ => wt_split k (f i))

end TernaryDoudna.Bits

/-! Screen a batch of numbers by ternary digit sum and a common lower bound.
Each 128-bit word holds fewer than forty ternary digits, with zero padding.
The three stages separate strings of 20, 10 and 5 ternary digits. -/
namespace TernaryDoudna.Bits

def weights (x o : ℕ) :=
  let a := separate x o 64 3486784401 5680603774321544121 94 32
  let u := o * (2^64+1)
  let b := separate a u 32 59049 4766803447 48 16
  let v := u * (2^32+1)
  let c := separate b v 16 243 69043 24 8
  let r := v * (2^16+1)
  combine (combine (combine (five c r) v 16) u 32) o 64

def hits (x o lo D : ℕ) :=
  let t := weights x o
  (o*2^64) &&& (x + o*(2^64-lo)) &&& (t + o*(2^64-D)) &&& (o*(2^64+D) - t)

variable {n x o lo D : ℕ} {f : ℕ → ℕ}

theorem weights_ok (hx : Packed 128 n x f) (ho : Packed 128 n o (fun _ => 1))
    (hm : ∀ i, i<n → f i < 3^40) :
    Packed 128 n (weights x o) (fun i => wt (f i)) := by
  have h1 := separate_ok (w:=64) (d:=3^20) (c:=5680603774321544121) (s:=94) (b:=32)
    hx ho (by unfold divOK; decide +kernel) (by decide +kernel) hm
  have o1 := Packed.double (w:=64) ho (by decide)
  have m1 := piece_lt (d:=3^20) (by decide) hm
  have h2 := separate_ok (w:=32) (d:=3^10) (c:=4766803447) (s:=48) (b:=16)
    h1 o1 (by unfold divOK; decide +kernel) (by decide +kernel) m1
  have o2 := Packed.double (w:=32) o1 (by decide)
  have m2 := piece_lt (d:=3^10) (by decide) m1
  have h3 := separate_ok (w:=16) (d:=3^5) (c:=69043) (s:=24) (b:=8)
    h2 o2 (by unfold divOK; decide +kernel) (by decide +kernel) m2
  have o3 := Packed.double (w:=16) o2 (by decide)
  have m3 := piece_lt (d:=3^5) (by decide) m2
  have h4 := five_ok h3 o3 m3
  have h5 := combine_ok (w:=16) (k:=5) (by decide) (by decide) m2 o2 h4
  have h6 := combine_ok (w:=32) (k:=10) (by decide) (by decide) m1 o1 h5
  exact combine_ok (w:=64) (k:=20) (by decide) (by decide) hm ho h6

private theorem mark {z : ℕ} (hle : 2^64 ≤ z) (hlt : z < 2^65) :
    z.testBit 64 = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq,
    Nat.div_eq_of_lt_le (k:=1) (by omega) (by omega)]
  decide

theorem hits_ok (hx : Packed 128 n x f) (ho : Packed 128 n o (fun _ => 1))
    (hm : ∀ i, i<n → f i < 3^40) (hl : lo ≤ 2^64) (ht : D ≤ 80)
    (hc : hits x o lo D = 0) {i : ℕ} (hi : i<n) (hle : lo ≤ f i) :
    wt (f i) ≠ D := by
  intro he
  have hs := weights_ok hx ho hm
  have h1 := ho.const (2^64) (by decide)
  have h2 := hx.plus (ho.const (2^64-lo) (by omega)) (by
    intro j hj; have := hm j hj; omega)
  have h3 := hs.plus (ho.const (2^64-D) (by omega)) (by
    intro j hj; have := wt_small (hm j hj); omega)
  have h4 := (ho.const (2^64+D) (by omega)).minus hs (by
    intro j hj; have := wt_small (hm j hj); omega)
  have h := (((h1.band h2).band h3).band h4).2 i hi
  unfold hits at hc
  dsimp only at hc
  rw [hc] at h
  have eq := congrArg (fun j => Nat.testBit j 64) h
  have hm' := hm i hi
  have hl' := mark (z:=f i + (2^64-lo)) (by omega) (by omega)
  have ha := mark (z:=wt (f i) + (2^64-D)) (by omega) (by omega)
  have hb := mark (z:=2^64+D-wt (f i)) (by omega) (by omega)
  simp only [Nat.testBit_and,Nat.testBit_two_pow_self,hl',ha,hb,slot,Nat.zero_div,
    Nat.zero_mod] at eq
  contradiction

end TernaryDoudna.Bits

namespace TernaryDoudna.Bits

/-- The word count and the number storing the words, least significant first. -/
structure Box where
  size : ℕ
  bits : ℕ

def ones (n : ℕ) := ((1 <<< (128*n)) - 1) / (2^128 - 1)
def Box.cat (a b : Box) : Box :=
  ⟨a.size + b.size, a.bits + (b.bits <<< (128*a.size))⟩

def collect (r : List ℕ → Box) : List ℕ → Box
  | [] => ⟨0,0⟩
  | a::t =>
    let b := r (a::t)
    Box.cat ⟨b.size,b.bits*a⟩ (collect r t)

def boxes : ℕ → List ℕ → Box
  | 0 => fun _ => ⟨1,1⟩
  | k+1 => collect (boxes k)

/-- Each successive factor may repeat or drop, never increase. -/
def walk (r : ℕ → List ℕ → Bool) (c : ℕ) : List ℕ → Bool
  | [] => true
  | a::t => r (c*a) (a::t) && walk r c t

def batch (k c lo D : ℕ) (ps : List ℕ) : Bool :=
  let u := boxes k ps
  hits (u.bits*c) (ones u.size) lo D == 0

def scan (leaf : ℕ → Bool) (lo D : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0 => fun c _ => decide (c < lo) || leaf c
  | k+1 => fun c ps => decide (c*ps.headD 0^(k+1) < lo) ||
      (decide (k+1 ≤ 4) && batch (k+1) c lo D ps) ||
      walk (scan leaf lo D k) c ps

end TernaryDoudna.Bits

namespace TernaryDoudna.Bits

private theorem ones_prod (n : ℕ) :
    (2^128 - 1) * ones n + 1 = 2^(128*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hv : 2^128-1 ∣ 2^(128*(n+1))-1 := by
      refine ⟨1+2^128 * ones n,?_⟩
      rw [Nat.mul_succ,pow_add,← ih]
      omega
    rw [ones,Nat.shiftLeft_eq,one_mul,Nat.mul_div_cancel' hv]
    exact Nat.sub_add_cancel (Nat.pow_pos (by decide))

theorem ones_ok (n : ℕ) : Packed 128 n (ones n) (fun _ => 1) := by
  induction n with
  | zero => exact Packed.zero
  | succ n ih =>
    have h := ones_prod n
    have h' := ones_prod (n+1)
    rw [Nat.mul_succ,pow_add,← h] at h'
    rw [show ones (n+1) = 1+2^128*ones n by omega]
    exact Packed.cons (by decide) ih rfl

variable {n m x y k a : ℕ} {f g : ℕ → ℕ}

theorem Packed.join (hx : Packed 128 n x f) (hy : Packed 128 m y g) :
    Packed 128 (n+m) (x + (y <<< (128*n))) (fun i => if i<n then f i else g (i-n)) := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm y]
  induction n generalizing x f with
  | zero =>
    have := Packed.zero_iff.mp hx
    simpa [this] using hy
  | succ n ih =>
    have h := ih hx.tail
    have hr : x + 2^(128*(n+1))*y =
        f 0 + 2^128*(x/2^128 + 2^(128*n)*y) := by
      rw [← hx.low,Nat.mul_succ,pow_add,Nat.mul_comm (2^(128*n)),Nat.mul_add,
        ← Nat.add_assoc,Nat.mod_add_div, Nat.mul_assoc]
    rw [hr, Nat.succ_add]
    apply Packed.cons (hx.width (by omega)) _ (by simp)
    exact h.ext (by intro i _;simp)

abbrev Down (p : List ℕ) := p.Pairwise (· ≥ ·)
abbrev Small (p : List ℕ) := ∀ a ∈ p, a ≤ 167

/-- Content required of a batch. The representation is allowed to contain
extra entries, but each descending product must occur somewhere. -/
def Covers (u : Box) (k : ℕ) (p : List ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Packed 128 u.size u.bits f ∧
    (∀ i, i<u.size → f i ≤ 167^k) ∧
    ∀ l : List ℕ, l.length = k → Down l → l ⊆ p → ∃ i, i<u.size ∧ f i = l.prod

theorem step_or_skip {a b : ℕ} {t l : List ℕ} (hp : Down (a::t))
    (hd : Down (b::l)) (hu : b::l ⊆ a::t) :
    (b = a ∧ l ⊆ a::t) ∨ b::l ⊆ t := by
  have hy : b ∈ a::t := hu (by simp)
  rcases List.mem_cons.mp hy with rfl|h
  · exact Or.inl ⟨rfl,fun _ hi => hu (List.mem_cons_of_mem _ hi)⟩
  by_cases he : b=a
  · exact Or.inl ⟨he,fun _ hi => hu (List.mem_cons_of_mem _ hi)⟩
  have hlt : b < a := lt_of_le_of_ne ((List.pairwise_cons.mp hp).1 b h) he
  right
  intro c hc
  have hl : c ≤ b := by
    rcases List.mem_cons.mp hc with rfl|hh
    · exact le_rfl
    exact (List.pairwise_cons.mp hd).1 _ hh
  exact (List.mem_cons.mp (hu hc)).resolve_left (by omega)

theorem collect_ok {r : List ℕ → Box} (hk : k+1 ≤ 8)
    (hr : ∀ p, Down p → Small p → Covers (r p) k p)
    (p : List ℕ) (hp : Down p) (hs : Small p) : Covers (collect r p) (k+1) p := by
  induction p with
  | nil =>
    refine ⟨fun _ => 0,Packed.zero,?_,?_⟩
    · intro i hi; exact (Nat.not_lt_zero i hi).elim
    · rintro (_|⟨b,l⟩) hl _ hu
      · simp at hl
      · have : b ∈ ([]:List ℕ) := hu (by simp)
        contradiction
  | cons a t ih =>
    obtain ⟨f,hf,hb,hm⟩ := hr (a::t) hp hs
    obtain ⟨g,hg,hb',hm'⟩ := ih (List.pairwise_cons.mp hp).2
      (fun b h => hs b (List.mem_cons_of_mem _ h))
    have hu : ∀ i, i<(r (a::t)).size → f i*a ≤ 167^(k+1) := by
      intro i hi
      rw [pow_succ]
      exact Nat.mul_le_mul (hb i hi) (hs a (by simp))
    have ha := hf.scale a fun i hi => lt_of_le_of_lt
      ((hu i hi).trans (Nat.pow_le_pow_right (by decide) hk)) (by decide +kernel)
    have hv := ha.join hg
    rw [collect]
    refine ⟨_,hv, ?_,?_⟩
    · intro i hi
      change i < (r (a::t)).size + (collect r t).size at hi
      split
      · exact hu i (by omega)
      · exact hb' _ (by omega)
    · rintro (_|⟨b,l⟩) hl hd ht
      · simp at hl
      rcases step_or_skip hp hd ht with ⟨rfl,hs'⟩|hs'
      · obtain ⟨i,hi,he⟩ := hm l (by simpa using hl) (List.pairwise_cons.mp hd).2 hs'
        exact ⟨i,lt_of_lt_of_le hi (Nat.le_add_right _ _),by simp [hi,he,Nat.mul_comm]⟩
      · obtain ⟨i,hi,he⟩ := hm' _ hl hd hs'
        refine ⟨(r (a::t)).size + i, Nat.add_lt_add_left hi _,?_⟩
        simp [he]

theorem boxes_ok (hk : k ≤ 8) (p : List ℕ) (hp : Down p) (hs : Small p) :
    Covers (boxes k p) k p := by
  induction k generalizing p with
  | zero =>
    refine ⟨fun _ => 1, ones_ok 1, fun _ _ => by simp, ?_⟩
    intro l hl _ _
    exact ⟨0,by exact Nat.zero_lt_one,by rw [List.length_eq_zero_iff.mp hl]; rfl⟩
  | succ k ih =>
    exact collect_ok hk (ih (by omega)) p hp hs

end TernaryDoudna.Bits

namespace TernaryDoudna.Bits

variable {k c lo D : ℕ} {leaf : ℕ → Bool} {p l : List ℕ}

theorem batch_ok (hk : k ≤ 8) (hp : Down p) (hs : Small p) (hl : l.length = k)
    (hd : Down l) (hu : l ⊆ p) (hm : c*167^k < 3^40) (hb : lo ≤ 2^64)
    (ht : D ≤ 80) (he : lo ≤ c*l.prod) (hw : wt (c*l.prod) = D) :
    batch k c lo D p ≠ true := by
  intro h
  obtain ⟨f,hf,hc,hm'⟩ := boxes_ok hk p hp hs
  obtain ⟨i,hi,hi'⟩ := hm' l hl hd hu
  have hbig : ∀ j, j<(boxes k p).size → f j*c < 3^40 := by
    intro j hj
    rw [Nat.mul_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (hc _ hj)) hm
  have hx := hf.scale c (fun j hj => (hbig j hj).trans (by decide +kernel))
  unfold batch at h
  have h0 := eq_of_beq h
  rw [← hi',Nat.mul_comm] at he hw
  exact hits_ok hx (ones_ok _) hbig hb ht h0 hi he hw

theorem walk_ok {a : ℕ} {r : ℕ → List ℕ → Bool}
    (hp : Down p) (hs : Small p) (hd : Down (a::l)) (hu : a::l ⊆ p)
    (ht : walk r c p = true) :
    ∃ t : List ℕ, Down t ∧ Small t ∧ l ⊆ t ∧ a ≤ 167 ∧ r (c*a) t = true := by
  induction p with
  | nil =>
    have : a ∈ ([]:List ℕ) := hu (by simp)
    contradiction
  | cons b t ih =>
    rw [walk, Bool.and_eq_true] at ht
    rcases step_or_skip hp hd hu with ⟨rfl,hs'⟩|hs'
    · exact ⟨_,hp,hs,hs',hs _ (by simp),ht.1⟩
    exact ih (List.pairwise_cons.mp hp).2
      (fun _ hh => hs _ (List.mem_cons_of_mem _ hh)) hs' ht.2

theorem scan_ok (hk : k ≤ 8) (hp : Down p) (hs : Small p) (hl : l.length = k)
    (hd : Down l) (hu : l ⊆ p) (hm : c*167^k < 3^40) (hb : lo ≤ 2^64)
    (ht : D ≤ 80) (he : lo ≤ c*l.prod) (hw : wt (c*l.prod) = D)
    (h : scan leaf lo D k c p = true) : leaf (c*l.prod) = true := by
  induction k generalizing c p l with
  | zero =>
    rw [List.length_eq_zero_iff.mp hl,List.prod_nil,mul_one] at he ⊢
    simpa only [scan,decide_eq_false he.not_gt,Bool.false_or] using h
  | succ k ih =>
    simp only [scan,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with (h|⟨_,h⟩)|h
    · have hm' : l.prod ≤ p.headD 0 ^ (k+1) := by
        rw [← hl]
        apply List.prod_le_pow_card
        intro a ha
        have ha' := hu ha
        cases p with
        | nil => contradiction
        | cons b t =>
          rw [List.headD_cons]
          rcases List.mem_cons.mp ha' with rfl|ht'
          · exact le_rfl
          exact (List.pairwise_cons.mp hp).1 a ht'
      exact (h.not_ge (he.trans (Nat.mul_le_mul_left c hm'))).elim
    · exact (batch_ok hk hp hs hl hd hu hm hb ht he hw h).elim
    cases l with
    | nil => simp at hl
    | cons a l =>
      obtain ⟨t,hd',hs',hu',ha,h'⟩ := walk_ok hp hs hd hu h
      have hc : c*a*167^k < 3^40 := by
        rw [Nat.mul_assoc]
        rw [pow_succ'] at hm
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ha)) hm
      rw [List.prod_cons,← Nat.mul_assoc] at he hw ⊢
      exact ih (by omega) hd' hs' (by simpa using hl) (List.pairwise_cons.mp hd).2 hu' hc he hw h'

end TernaryDoudna.Bits

namespace TernaryDoudna.Bits

def primes : List ℕ := [2,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,
  73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167]
def qp (i : ℕ) := primes.getD i 0
def base (d : ℕ) := if d = 5 ∨ d = 7 then 2 else 1
def rest (d : ℕ) := if d = 5 ∨ d = 7 then d-1 else d
def ps (d j : ℕ) :=
  (primes.take (j+1) |>.drop (if d%2=0 then 1 else 0)).reverse

/-- The three leading prime indices are h, i, j. -/
def zone (leaf : ℕ → Bool) (d r : ℕ) : Bool :=
  let h := r / 1444
  let i := r / 38 % 38
  let j := r % 38
  decide (h < i ∨ i < j ∨ (d%2=0 ∧ j=0)) ||
    scan leaf (3^h) (d+1) (rest d - 3) (base d * qp h * qp i * qp j) (ps d j)

def Span (p : ℕ → Bool) (a b : ℕ) := ∀ r, a ≤ r → r < b → p r = true

theorem section_ok {p : ℕ → Bool} {a b : ℕ}
    (h : (List.range' a (b-a)).all p = true) : Span p a b := by
  intro r hr hr'
  exact List.all_eq_true.mp h _ ((List.mem_range'_1).mpr (by omega))

theorem together {p : ℕ → Bool} {a b c : ℕ} (h : Span p a b) (h' : Span p b c) :
    Span p a c := fun r hr hr' =>
  if t : r < b then h r hr t else h' r (by omega) hr'

end TernaryDoudna.Bits

namespace TernaryDoudna
open Bits

/-- In this section a list is in descending order, with repeated entries.
The list of prime indices is empty for the primitive output 1. -/
def htop (y : List ℕ) := y.headD 0

def entry (y : List ℕ) (i : ℕ) := y.getD i 0

def seek (y : List ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if htop y + 2*(i+1) ≤ entry y (i+1) + y.length then i+1 else seek y i

def cut (y : List ℕ) := seek y (y.length - 1)
def lead (y : List ℕ) := htop y + cut y

def special (y : List ℕ) : Prop :=
  cut y + 1 < y.length ∧ entry y (cut y + 1) + y.length = htop y + 2*cut y + 1

instance (y : List ℕ) : Decidable (special y) := by unfold special; infer_instance

def del (y : List ℕ) := if special y then cut y + 1 else 0
def next (y : List ℕ) := y.eraseIdx (del y)

def go : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | _+1, [] => 1
  | k+1, a::t => 3^lead (a::t) + go k (next (a::t))

def pos (y : List ℕ) := go y.length y

/-- A short list of possible factors. Each result of this auxiliary
procedure will be checked again in the leaf predicate. -/
def recover : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, m =>
    if m ≤ 1 then [] else
    let i := ((List.range 38).reverse.find? (fun j => m % qp j == 0)).getD 0
    i :: recover k (m / qp i)

def digitSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, m => if m ≤ 2 then m else m%3 + digitSum k (m/3)

def leafCheck (d m : ℕ) : Bool :=
  if m ≤ 91 ∨ digitSum 40 m ≠ d+1 then true else
  let y := recover 8 m
  decide (y.Pairwise (· ≥ ·)) && y.all (· < 38) &&
    ((y.map qp).prod == m) && (pos y != m)

end TernaryDoudna

namespace TernaryDoudna.Bits

theorem qp_facts : ∀ i : Fin 38, allowed (qp i) ∧ qp i ≤ 167 := by
  unfold allowed
  decide +kernel

private theorem location : ∀ p : Fin 168, allowed p → ∃ i : Fin 38, qp i = p := by
  unfold allowed
  decide +kernel

private theorem order : ∀ i j : Fin 38, i.val < j.val → qp i < qp j := by
  decide +kernel

theorem qp_eq {i : ℕ} (hi : i < 38) : qp i = q i := by
  induction i with
  | zero => exact (q_eq (p := 2) (i := 0) (by decide) (by decide)).symm
  | succ i ih =>
    have hold := ih (by omega)
    have ha : allowed (qp (i+1)) := (qp_facts ⟨i+1,hi⟩).1
    have hm : q i < qp (i+1) := hold ▸ order ⟨i,by omega⟩ ⟨i+1,hi⟩ (by simp)
    have hj : q (Nat.count allowed (qp (i+1))) = qp (i+1) := Nat.nth_count ha
    have hu : q (i+1) ≤ qp (i+1) :=
      (qmono.monotone (show i+1 ≤ Nat.count allowed (qp (i+1)) from
        qmono.lt_iff_lt.mp (hm.trans_eq hj.symm))).trans_eq hj
    have hb : q (i+1) < 168 := Nat.lt_succ_of_le (hu.trans (qp_facts ⟨i+1,hi⟩).2)
    obtain ⟨j,hj'⟩ := location ⟨q (i+1),hb⟩ (q_allowed (i+1))
    change qp j = q (i+1) at hj'
    have hle : i < j.val := by
      have ht := qmono (show i < i+1 by omega)
      by_contra! hc
      rcases hc.eq_or_lt with h|h
      · rw [h,hold] at hj'
        omega
      have hx : qp j < qp i := order j ⟨i,by omega⟩ h
      omega
    rcases (show i+1 ≤ j.val from hle).eq_or_lt with h|h
    · rw [← h] at hj'
      exact hj'
    have hx : qp (i+1) < qp j := order ⟨i+1,hi⟩ j h
    omega

theorem find_q {p e : ℕ} (hp : allowed p) (hb : p ≤ q e) (he : e < 38) :
    ∃ i ≤ e, p = qp i := by
  have hz : p < 168 := Nat.lt_succ_of_le
    ((hb.trans_eq (qp_eq he).symm).trans (qp_facts ⟨e,he⟩).2)
  obtain ⟨i,hi⟩ := location ⟨p,hz⟩ hp
  change qp i.val = p at hi
  refine ⟨i.val, qmono.le_iff_le.mp ?_, hi.symm⟩
  rwa [← qp_eq i.isLt, hi]

private theorem prime_chain : primes.Pairwise (· ≤ ·) := by decide +kernel
private theorem prime_size : ∀ a ∈ primes, a ≤ 167 := by decide +kernel

theorem ps_sorted (d j : ℕ) : Down (ps d j) := by
  rw [Down,ps,List.pairwise_reverse]
  exact prime_chain.sublist ((List.drop_sublist _ _).trans (List.take_sublist _ _))

theorem ps_small (d j : ℕ) : Small (ps d j) := by
  intro a ha
  rw [ps,List.mem_reverse] at ha
  exact prime_size a (List.mem_of_mem_take (List.mem_of_mem_drop ha))

theorem ps_mem {i j d : ℕ} (hij : i ≤ j) (hj : j < 38)
    (he : d%2 = 0 → i ≥ 1) : qp i ∈ ps d j := by
  let a := if d%2 = 0 then 1 else 0
  have ha : a ≤ i := by dsimp [a]; split <;> omega
  have hl : primes.length = 38 := rfl
  rw [ps,List.mem_reverse,List.mem_drop_iff_getElem]
  refine ⟨i-a,?_,?_⟩
  · rw [List.length_take]
    change i-a+a < _
    omega
  · rw [List.getElem_take,qp,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show i<primes.length by omega)]
    simp only [Option.getD_some]
    congr 1
    change a+(i-a) = i
    omega

end TernaryDoudna.Bits

namespace TernaryDoudna.Bits

variable {n d e : ℕ} {f : ℕ → ℕ}

private theorem strip (hn : 0 < n) (hd : n.primeFactorsList.length = d)
    (hw : wt n = d+1) :
    ∃ l : List ℕ, Down l ∧ l.length = rest d ∧ base d * l.prod = n ∧
      l ⊆ n.primeFactorsList ∧ (d%2 = 0 → 2 ∉ l) := by
  have hp := Nat.modEq_digits_sum 2 3 (by decide) n
  change n%2 = wt n % 2 at hp
  rw [hw] at hp
  have hs : Down (n.primeFactorsList.reverse) :=
    List.pairwise_reverse.mpr (Nat.primeFactorsList_sorted n).pairwise
  by_cases h : d=5 ∨ d=7
  · have hm : 2 ∈ n.primeFactorsList :=
      (Nat.mem_primeFactorsList_iff_dvd hn.ne' Nat.prime_two).mpr
        (Nat.dvd_of_mod_eq_zero (by omega))
    refine ⟨(n.primeFactorsList.erase 2).reverse,
      List.pairwise_reverse.mpr ((Nat.primeFactorsList_sorted n).pairwise.sublist List.erase_sublist),
      ?_,?_,?_,by omega⟩
    · rw [List.length_reverse,List.length_erase_of_mem hm,rest,if_pos h,hd]
    · rw [base,if_pos h,List.prod_reverse,List.prod_erase hm,Nat.prod_primeFactorsList hn.ne']
    · intro a ha
      exact List.erase_sublist.subset (List.mem_reverse.mp ha)
  refine ⟨n.primeFactorsList.reverse,hs,?_,?_,fun _ ha => List.mem_reverse.mp ha,?_⟩
  · rw [List.length_reverse,rest,if_neg h,hd]
  · rw [base,if_neg h,List.prod_reverse,one_mul,Nat.prod_primeFactorsList hn.ne']
  · intro h2 hmem
    have := Nat.dvd_of_mem_primeFactorsList (List.mem_reverse.mp hmem)
    omega

private theorem rank_witness (hf : Rule f) (hn : 0 < n) (h3 : ¬3 ∣ n)
    (he : Nat.log 3 n = e) (he' : e ≤ 37) (hfix : f n = n)
    {p : ℕ} (hp : p ∈ n.primeFactorsList) :
    ∃ i ≤ e, p = qp i := by
  have hpr := Nat.prime_of_mem_primeFactorsList hp
  have hv := Nat.dvd_of_mem_primeFactorsList hp
  have ht : p ≠ 3 := by rintro rfl; exact h3 hv
  have hm := upper hf hn (Nat.lt_pow_succ_log_self (by decide : 1<3) n)
    hpr ht (show p ∣ f n by rwa [hfix])
  rw [he] at hm
  exact find_q ⟨hpr,ht⟩ hm (by omega)

/-- Every candidate in the stated range reaches the grouped finite checks. -/
theorem cover (hf : Rule f) (hn : 0 < n) (h3 : ¬3 ∣ n) (hfix : f n = n)
    (hd : n.primeFactorsList.length = d) (hlo : 3 ≤ d) (hhi : d ≤ 8)
    (hw : wt n = d+1) (hz : Span (zone (leafCheck d) d) 0 (1444*(lastRow d+1))) :
    leafCheck d n = true := by
  have hb := fixed_row hf hn h3 hfix (by omega) (by omega)
  rw [hd] at hb
  have hm : lastRow d ≤ 37 := by interval_cases d <;> decide
  have he : Nat.log 3 n ≤ 37 := hb.trans hm
  obtain ⟨l,hdown,hl,hprod,hsub,hodd⟩ := strip hn hd hw
  have hr : 3 ≤ rest d := by unfold rest; split <;> omega
  have hlen : 3 ≤ l.length := hl.symm ▸ hr
  obtain ⟨a,b,c,t,rfl⟩ : ∃ a b c t, l=a::b::c::t := by
    rcases l with _|⟨a,_|⟨b,_|⟨c,t⟩⟩⟩ <;> simp_all only [List.length_nil,List.length_cons]
    all_goals first | omega | exact ⟨_,_,_,_,rfl⟩
  have rh := fun {p : ℕ} (hh : p ∈ a::b::c::t) =>
    rank_witness hf hn h3 rfl he hfix (hsub hh)
  obtain ⟨h,hh,ha⟩ := rh (p:=a) (by simp)
  obtain ⟨i,hi,hi'⟩ := rh (p:=b) (by simp)
  obtain ⟨j,hj,hj'⟩ := rh (p:=c) (by simp)
  subst a b c
  have rel {v w : ℕ} (hv : v ≤ Nat.log 3 n) (hw : w ≤ Nat.log 3 n)
      (hlt : qp v ≤ qp w) : v ≤ w := by
    rw [qp_eq (by omega),qp_eq (i:=w) (by omega)] at hlt
    exact qmono.le_iff_le.mp hlt
  have hp₁ := List.pairwise_cons.mp hdown
  have hp₂ := List.pairwise_cons.mp hp₁.2
  have hp₃ := List.pairwise_cons.mp hp₂.2
  have hh' := rel hi hh (hp₁.1 _ (by simp))
  have hi'' := rel hj hi (hp₂.1 _ (by simp))
  have never {v : ℕ} (hv : qp v ∈ qp h :: qp i :: qp j :: t) (hd2 : d%2=0) :
      v ≥ 1 := by
    by_contra! hh0
    rw [show v=0 by omega,show qp 0=2 by rfl] at hv
    exact hodd hd2 hv
  have hj0 : d%2=0 → j≥1 := never (by simp)
  have htail : t ⊆ ps d j := by
    intro z hzt
    obtain ⟨v,hv,rfl⟩ := rh (p:=z) (by simp [hzt])
    exact ps_mem (rel hv hj (hp₃.1 _ hzt)) (by omega) (never (by simp [hzt]))
  let r := 1444*h+38*i+j
  have hzone := hz r (by omega) (by dsimp [r];omega)
  simp only [zone, show r/1444=h by dsimp [r];omega,
    show r/38%38=i by dsimp [r];omega, show r%38=j by dsimp [r];omega,
    decide_eq_false (show ¬ (h < i ∨ i < j ∨ d%2 = 0 ∧ j=0) by omega),Bool.false_or] at hzone
  simp only [List.prod_cons,← Nat.mul_assoc] at hprod
  have hr' : rest d ≤ 8 := by unfold rest;split <;>omega
  have hbase : base d * 167^(rest d) ≤ 167^8 := by interval_cases d <;> decide +kernel
  have high : base d * qp h * qp i * qp j * 167^(rest d-3) < 3^40 := by
    have ha : qp h ≤ 167 := (qp_facts ⟨h,by omega⟩).2
    have hi2 : qp i ≤ 167 := (qp_facts ⟨i,by omega⟩).2
    have hj2 : qp j ≤ 167 := (qp_facts ⟨j,by omega⟩).2
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left (base d) ha) hi2) hj2))
    have heq : base d*167*167*167*167^(rest d-3) = base d*167^(rest d) := by
      rw [show base d*167*167*167 = base d*167^3 by ring,Nat.mul_assoc,
        ← pow_add, Nat.add_sub_of_le hr]
    exact heq.trans_lt (lt_of_le_of_lt hbase (by decide +kernel))
  have hminimum : 3^h ≤ n := (Nat.pow_le_pow_right (by decide) hh).trans
    (Nat.pow_log_le_self 3 hn.ne')
  have hthreshold : 3^h ≤ 2^64 := (Nat.pow_le_pow_right (by decide : 0<3)
    (show h≤37 by omega)).trans (by decide +kernel)
  have hresult := scan_ok (by omega) (ps_sorted d j) (ps_small d j)
    (show t.length = rest d - 3 by simp only [List.length_cons] at hl;omega)
    hp₃.2 htail high hthreshold (by omega) (by rwa [hprod]) (by rwa [hprod]) hzone
  rwa [hprod] at hresult

end TernaryDoudna.Bits

/-! Crossing indices and the position obtained by deleting one prime at a time. -/
namespace TernaryDoudna
open Bits

variable {y z : List ℕ} {i j : ℕ}

theorem ent (h : i < y.length) : entry y i = y[i] := by
  rw [entry,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  rfl

theorem ent_zero (y : List ℕ) : entry y 0 = htop y := by cases y <;> rfl

theorem decreasing (hd : Down y) (h : i ≤ j) (hj : j < y.length) :
    entry y j ≤ entry y i := by
  rw [ent hj,ent (h.trans_lt hj)]
  rcases h.eq_or_lt with rfl|hl
  · exact le_rfl
  exact List.pairwise_iff_getElem.mp hd _ _ _ _ hl

theorem below_top (hd : Down y) (hi : i < y.length) : entry y i ≤ htop y := by
  rw [← ent_zero]
  exact decreasing hd (Nat.zero_le _) hi

theorem down_iff :
    Down y ↔ ∀ i j, i < j → j < y.length → entry y j ≤ entry y i := by
  constructor
  · intro h _ _ hlt hj
    exact decreasing h hlt.le hj
  intro h
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  rw [← ent hi,← ent hj]
  exact h _ _ hij hj

private theorem seek_spec (y : List ℕ) (n : ℕ) :
    seek y n ≤ n ∧ htop y + 2*seek y n ≤ entry y (seek y n) + y.length ∧
    ∀ i, i ≤ n → htop y + 2*i ≤ entry y i + y.length → i ≤ seek y n := by
  induction n with
  | zero =>
    rw [seek,ent_zero]
    exact ⟨le_rfl,by omega,fun _ hi _ => hi⟩
  | succ n ih =>
    rw [seek]
    split
    · rename_i h
      exact ⟨le_rfl,h,fun _ hi _ => hi⟩
    · rename_i h
      refine ⟨by omega,ih.2.1,?_⟩
      intro i hi ht
      by_cases hn : i = n+1
      · subst i;contradiction
      exact ih.2.2 i (by omega) ht

theorem cut_lt (hy : 0 < y.length) : cut y < y.length := by
  have := (seek_spec y (y.length-1)).1
  unfold cut
  omega

theorem passes (y : List ℕ) : htop y + 2*cut y ≤ entry y (cut y) + y.length :=
  (seek_spec y (y.length-1)).2.1

theorem through (hy : i < y.length)
    (h : htop y + 2*i ≤ entry y i + y.length) : i ≤ cut y :=
  (seek_spec y (y.length-1)).2.2 _ (by omega) h

theorem later (hi : i < y.length) (hlt : cut y < i) :
    entry y i + y.length < htop y + 2*i := by
  by_contra! he
  exact hlt.not_ge (through hi he)

theorem limit (hy : cut y+1 < y.length) :
    entry y (cut y+1) + y.length ≤ htop y + 2*cut y + 1 := by
  have := later hy (by omega)
  omega

theorem ordinary (hn : ¬special y) (hi : cut y+1 < y.length) :
    entry y (cut y+1) + y.length ≤ htop y + 2*cut y := by
  have := limit hi
  unfold special at hn
  omega

theorem half (hd : Down y) (hy : 0 < y.length) : 2*cut y ≤ y.length := by
  have := below_top hd (cut_lt hy)
  have := passes y
  omega

theorem identify (hd : Down y) (hi : i < y.length)
    (yes : htop y + 2*i ≤ entry y i + y.length)
    (no : i+1 < y.length → entry y (i+1) + y.length < htop y + 2*(i+1)) :
    cut y = i := by
  have hm := through hi yes
  by_contra h
  have hc := cut_lt (show 0<y.length by omega)
  have := no (by omega)
  have := decreasing hd (show i+1≤cut y by omega) hc
  have := passes y
  omega

theorem del_lt (hy : 0 < y.length) : del y < y.length := by
  rw [del]
  split
  · exact (by assumption : special y).1
  · exact hy

theorem next_len (hy : 0 < y.length) : (next y).length + 1 = y.length := by
  rw [next,List.length_eraseIdx_of_lt (del_lt hy)]
  omega

theorem next_down (hd : Down y) : Down (next y) :=
  hd.sublist (List.eraseIdx_sublist _ _)

theorem next_ent (hy : 0 < y.length) (hi : i < (next y).length) :
    entry (next y) i = if i < del y then entry y i else entry y (i+1) := by
  have := next_len hy
  rw [ent hi]
  unfold next at *
  rw [List.getElem_eraseIdx]
  split
  · exact (ent (by omega)).symm
  · exact (ent (by omega)).symm

theorem next_perm (hy : 0 < y.length) : (entry y (del y) :: next y).Perm y := by
  rw [ent (del_lt hy)]
  exact List.getElem_cons_eraseIdx_perm (del_lt hy)

theorem split_pos (hy : 0 < y.length) : pos y = 3^lead y + pos (next y) := by
  have hl := next_len hy
  cases y with
  | nil => contradiction
  | cons a t =>
    change (next (a::t)).length+1 = t.length+1 at hl
    rw [pos,List.length_cons,go,pos,Nat.succ.inj hl]

theorem pos_pos (y : List ℕ) : 0 < pos y := by
  by_cases h : 0 < y.length
  · rw [split_pos h]
    positivity
  · rw [List.length_eq_zero_iff.mp (by omega : y.length=0)]
    exact Nat.zero_lt_one

theorem lead_le_pos (hy : 0 < y.length) : 3^lead y ≤ pos y := by
  rw [split_pos hy]
  exact Nat.le_add_right _ _

theorem lead_ordinary (hd : Down y) (hy : 0<y.length) (ho : ¬special y)
    (hn : 0 < (next y).length) : lead (next y) < lead y := by
  let s := cut (next y)
  have hs : s < (next y).length := cut_lt hn
  have hv := next_len hy
  have he : entry (next y) s = entry y (s+1) := by
    rw [next_ent hy hs,del,if_neg ho,if_neg (by omega)]
  have he0 : htop (next y) = entry y 1 := by
    rw [← ent_zero,next_ent hy hn,del,if_neg ho,if_neg (by omega)]
  have ht := below_top hd (show 1<y.length by omega)
  have hpass : htop (next y)+2*s ≤ entry (next y) s+(next y).length := passes _
  by_contra! h
  change htop y+cut y ≤ htop (next y)+s at h
  have hl : cut y ≤ s := by omega
  have := decreasing hd (show cut y+1 ≤ s+1 by omega) (by omega)
  have := ordinary ho (by omega)
  omega

theorem lead_special (hd : Down y) (hs : special y) :
    0 < lead y ∧ 0 < (next y).length ∧ lead (next y) = lead y ∧ ¬special (next y) := by
  obtain ⟨hi,he⟩ := hs
  have hy : 0 < y.length := by omega
  have hL := next_len hy
  have hdel : del y = cut y+1 := if_pos (show special y from ⟨hi,he⟩)
  have hh : htop (next y) = htop y := by
    rw [← ent_zero,next_ent hy (by omega),hdel,if_pos (by omega),ent_zero]
  have hval : entry (next y) (cut y) = entry y (cut y) := by
    rw [next_ent hy (by omega),hdel,if_pos (by omega)]
  have hprev := decreasing hd (show cut y ≤ cut y+1 by omega) hi
  have hafter : cut y+1 < (next y).length →
      entry (next y) (cut y+1) + (next y).length ≤ htop y+2*cut y := by
    intro ht
    rw [next_ent hy ht,hdel,if_neg (by omega)]
    have := decreasing hd (show cut y+1 ≤ cut y+1+1 by omega) (by omega)
    omega
  have hc : cut (next y) = cut y := identify (next_down hd) (by omega) (by omega)
    (fun ht => by have := hafter ht; omega)
  refine ⟨by unfold lead;omega,by omega,by rw [lead,lead,hh,hc],?_⟩
  rw [special,hc,hh]
  intro h
  have := hafter h.1
  omega

end TernaryDoudna

namespace TernaryDoudna
open Bits
variable {y z : List ℕ}

theorem length_induction {motive : List ℕ → Prop} (l : List ℕ)
    (ind : ∀ l, (∀ z : List ℕ, z.length < l.length → motive z) → motive l) : motive l := by
  suffices aux : ∀ n, ∀ s : List ℕ, s.length = n → motive s from aux _ l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hs
    exact ind s (fun t ht => ih t.length (by omega) t rfl)

theorem size_bound (hd : Down y) (hy : 0<y.length) :
    pos y < 3^(lead y+1) ∧ pos (next y) < 2*3^lead y ∧
    (¬special y → 0 < lead y → pos y < 2*3^lead y) := by
  induction y using length_induction with
  | ind y ih =>
    have hl := next_len hy
    have hpow : 0 < 3^lead y := by positivity
    have hs := split_pos hy
    rw [pow_succ]
    have htail : pos (next y) < 2*3^lead y ∧
        (¬special y → 0 < lead y → pos (next y) < 3^lead y) := by
      by_cases hn : 0 < (next y).length
      · have hb := ih (next y) (by omega) (next_down hd) hn
        by_cases h : special y
        · obtain ⟨hp,_,he,ho⟩ := lead_special hd h
          have := hb.2.2 ho (by omega)
          rw [he] at this
          exact ⟨this,fun hx => (hx h).elim⟩
        have hh := lead_ordinary hd hy h hn
        have hv := hb.1.trans_le (Nat.pow_le_pow_right (by decide) hh)
        exact ⟨by omega, fun _ _ => hv⟩
      have hm : pos (next y) = 1 := by
        rw [List.length_eq_zero_iff.mp (show (next y).length=0 by omega)]
        rfl
      refine ⟨by omega, fun _ he => ?_⟩
      rw [hm]
      exact Nat.one_lt_pow he.ne' (by decide)
    refine ⟨by omega,htail.1,?_⟩
    intro hn hp
    have := htail.2 hn hp
    omega

theorem double_lower (hd : Down y) (hs : special y) : 2*3^lead y ≤ pos y := by
  obtain ⟨_,hn,hh,_⟩ := lead_special hd hs
  have hb := lead_le_pos hn
  rw [hh] at hb
  have := hs.1
  rw [split_pos (by omega)]
  omega

def Below (y z : List ℕ) : Prop :=
  y.length = z.length ∧ (∀ i, i<y.length → entry y i ≤ entry z i) ∧ y.sum < z.sum

/-- When the leading exponents agree, the deletion moves right and the
removed value cannot increase. This includes the change of the maximum. -/
theorem compare_leads (hy : Down y) (hz : Down z) (hl : 0<y.length) (h : Below y z) :
    lead y ≤ lead z ∧ (lead y = lead z →
      del y ≤ del z ∧ entry z (del z) ≤ entry y (del y)) := by
  have hlen := h.1
  have hmax := h.2.1 0 hl
  rw [ent_zero,ent_zero] at hmax
  have hc := cut_lt hl
  have hc' := cut_lt (show 0<z.length by omega)
  have hp := passes y
  have hpt := h.2.1 (cut y) hc
  unfold lead
  by_cases hs : cut y ≤ cut z
  · refine ⟨by omega,?_⟩
    intro he
    have h₁ : htop y = htop z := by omega
    have h₂ : cut y = cut z := by omega
    by_cases he' : special y
    · obtain ⟨hi,hv⟩ := he'
      have ht := h.2.1 _ hi
      rw [h₂] at ht
      have := limit (y:=z) (by omega)
      rw [h₂] at hv
      have hzs : special z := ⟨by omega,by omega⟩
      rw [del,del,if_pos (show special y from ⟨hi,by rwa [h₂]⟩),if_pos hzs,h₂]
      omega
    rw [del,if_neg he',ent_zero,h₁]
    exact ⟨Nat.zero_le _,below_top hz (del_lt (by omega))⟩
  have hi : cut z+1 < z.length := by omega
  have hq := limit hi
  have hm := decreasing hz (show cut z+1 ≤ cut y by omega) (by omega)
  refine ⟨by omega,?_⟩
  intro he
  have hr : cut y = cut z+1 := by omega
  rw [hr] at hp hpt hm
  have hzs : special z := ⟨hi,by omega⟩
  have hyo : ¬special y := by
    rintro ⟨h1,h2⟩
    have hd := decreasing hy (show cut y ≤ cut y+1 by omega) h1
    rw [hr] at hd h2
    omega
  have hb := below_top hy hc
  rw [hr] at hb
  rw [del,del,if_neg hyo,if_pos hzs,ent_zero]
  omega

theorem below_next (hy : Down y) (hz : Down z) (hl : 0<y.length)
    (h : Below y z) (he : lead y = lead z) : Below (next y) (next z) := by
  obtain ⟨hdel,hval⟩ := (compare_leads hy hz hl h).2 he
  have hlen := h.1
  have hzl : 0<z.length := by omega
  have := next_len hl
  have := next_len hzl
  refine ⟨by omega,?_,?_⟩
  · intro i hi
    rw [next_ent hl hi,next_ent hzl (by omega)]
    split <;> split
    · exact h.2.1 _ (by omega)
    · omega
    · exact (decreasing hy (show i ≤ i+1 by omega) (by omega)).trans (h.2.1 _ (by omega))
    · exact h.2.1 _ (by omega)
  have h₁ := (next_perm hl).sum_eq
  have h₂ := (next_perm hzl).sum_eq
  rw [List.sum_cons] at h₁ h₂
  have := h.2.2
  omega

theorem pos_strict (hy : Down y) (hz : Down z) (h : Below y z) : pos y < pos z := by
  induction y using length_induction generalizing z with
  | ind y ih =>
    have hlen := h.1
    have hl : 0 < y.length := by
      by_contra! he
      have ht := h.2.2
      rw [List.length_eq_zero_iff.mp (by omega : y.length=0),
        List.length_eq_zero_iff.mp (by omega : z.length=0)] at ht
      exact (lt_irrefl _ ht)
    have hzl : 0<z.length := by omega
    rcases (compare_leads hy hz hl h).1.eq_or_lt with he|he
    · have := next_len hl
      have ht := ih (next y) (by omega) (next_down hy) (next_down hz) (below_next hy hz hl h he)
      rw [split_pos hl,split_pos hzl,he]
      exact Nat.add_lt_add_left ht _
    exact (size_bound hy hl).1.trans_le
      ((Nat.pow_le_pow_right (by decide) he).trans (lead_le_pos hzl))

end TernaryDoudna

namespace TernaryDoudna
open Bits
variable {z : List ℕ} {i j t : ℕ}

theorem entry_cons_succ (z : List ℕ) (t j : ℕ) : entry (t::z) (j+1) = entry z j := by
  rfl

theorem entry_insert (hj : j ≤ z.length) (hi : i < z.length+1) :
    entry (z.insertIdx j t) i =
      if i<j then entry z i else if i=j then t else entry z (i-1) := by
  have ht := List.length_insertIdx_of_le_length hj t
  rw [ent (show i<(z.insertIdx j t).length by omega),List.getElem_insertIdx]
  split
  · exact (ent (by omega)).symm
  split
  · rfl
  · exact (ent (by omega)).symm

theorem insert_down (hd : Down z) (hj : j ≤ z.length)
    (left : ∀ u, u<j → t ≤ entry z u) (right : ∀ u, j≤u → u<z.length → entry z u ≤ t) :
    Down (z.insertIdx j t) := by
  rw [down_iff]
  intro a b hab hb
  rw [List.length_insertIdx_of_le_length hj] at hb
  rw [entry_insert hj hb,entry_insert hj (by omega)]
  split_ifs <;> first
    | omega
    | exact decreasing hd (by omega) (by omega)
    | exact left _ (by omega)
    | exact right _ (by omega) (by omega)

private theorem larger_front {e : ℕ} (hd : Down z) (hz : 0 < z.length)
    (he : lead z < e) :
    ∃ y, Down y ∧ 0<y.length ∧ lead y=e ∧ next y=z := by
  classical
  let P := fun j : ℕ => j=0 ∨ e+j ≤ entry z (j-1)+z.length+1
  let j := Nat.findGreatest P z.length
  have hj : j ≤ z.length := Nat.findGreatest_le _
  have ha : P j := Nat.findGreatest_spec (Nat.zero_le z.length) (show P 0 from Or.inl rfl)
  have hb : j < z.length → entry z j + z.length < e+j := by
    intro hi
    have hn : ¬P (j+1) := Nat.findGreatest_is_greatest (by exact Nat.lt_succ_self j) hi
    simp only [P,Nat.add_sub_cancel] at hn
    omega
  have hw : htop z+j ≤ e := by
    unfold lead at he
    by_contra! hn
    let s := e-htop z
    have hs : s < j := by dsimp [s];omega
    have hv := decreasing hd (show s ≤ j-1 by omega) (by omega)
    have htt := ha.resolve_left (show j≠0 by omega)
    have hu : s ≤ cut z := through (by omega) (by dsimp [s] at *;omega)
    dsimp [s] at hu
    omega
  let t := e-j
  have ht : htop z ≤ t := by dsimp [t];omega
  have heq : t+j=e := by dsimp [t];omega
  have htop' : htop (t::z) = t := rfl
  have hv : Down (t::z) := by
    apply List.pairwise_cons.mpr
    refine ⟨?_,hd⟩
    intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_iff_getElem.mp ha
    rw [← ent hu]
    exact (below_top hd hu).trans ht
  have yes : htop (t::z) + 2*j ≤ entry (t::z) j + (t::z).length := by
    rw [htop',List.length_cons]
    by_cases hj0 : j=0
    · rw [hj0,ent_zero,htop'];omega
    have hjp := ha.resolve_left hj0
    have hv' : entry (t::z) j = entry z (j-1) := by
      conv_lhs => arg 2; rw [show j=j-1+1 by omega]
      exact entry_cons_succ _ _ _
    omega
  have tight : j+1 < (t::z).length →
      entry (t::z) (j+1)+(t::z).length ≤ htop (t::z)+2*j := by
    rw [List.length_cons,htop',entry_cons_succ]
    intro hh
    have := hb (by omega)
    omega
  have hc : cut (t::z) = j := identify hv (by simp; omega) yes
    (by intro hh; have := tight hh; omega)
  have hn : ¬special (t::z) := by
    rw [special,hc]
    intro hs
    have := tight hs.1
    omega
  exact ⟨t::z,hv,by simp,by rw [lead,hc,htop',heq],
    by rw [next,del,if_neg hn,List.eraseIdx_zero];rfl⟩

theorem repeated_front (hd : Down z) (hz : 0 < z.length)
    (ho : ¬special z) (he : 0<lead z) :
    ∃ y, Down y ∧ 0<y.length ∧ lead y=lead z ∧ next y=z := by
  have hr := cut_lt hz
  have hpass := passes z
  have hw : z.length ≤ htop z + 2*cut z := by
    by_cases hi : cut z+1 < z.length
    · have := ordinary ho hi
      omega
    unfold lead at he
    omega
  let t := htop z + 2*cut z - z.length
  have heq : t+z.length = htop z + 2*cut z := Nat.sub_add_cancel hw
  let y := z.insertIdx (cut z+1) t
  have hy : y.length = z.length+1 := List.length_insertIdx_of_le_length hr t
  have hd' : Down y := by
    apply insert_down hd hr
    · intro u hu
      have := decreasing hd (show u≤cut z by omega) hr
      omega
    intro u hu hut
    have := ordinary ho (by omega)
    have := decreasing hd (show cut z+1 ≤ u from hu) hut
    omega
  have h₁ : htop y = htop z := by
    rw [← ent_zero,← ent_zero]
    exact (entry_insert (t:=t) (i:=0) (j:=cut z+1) hr (by omega)).trans
      (if_pos (by omega))
  have h₂ : entry y (cut z) = entry z (cut z) :=
    (entry_insert (t:=t) (i:=cut z) (j:=cut z+1) hr (by omega)).trans
      (if_pos (by omega))
  have h₃ : entry y (cut z+1)=t := by
    rw [show y=z.insertIdx (cut z+1) t by rfl,entry_insert hr (by omega)]
    simp
  have hc : cut y = cut z :=
    identify hd' (by omega) (by omega) (by intro;omega)
  have hs : special y := by rw [special,hc];omega
  refine ⟨y,hd',by omega,by rw [lead,lead,h₁,hc],?_⟩
  rw [next,del,if_pos hs,hc]
  exact List.eraseIdx_insertIdx_self t

theorem add_row (hd : Down z) {e : ℕ} (hs : pos z < 2*3^e) :
    ∃ y, Down y ∧ pos y = 3^e+pos z := by
  by_cases hz : 0<z.length
  · have he : lead z ≤ e := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0<3) h
      rw [pow_succ] at this
      have := lead_le_pos hz
      omega
    obtain ⟨y,hy,hl,heq,hnext⟩ : ∃ y, Down y ∧ 0<y.length ∧ lead y=e ∧ next y=z := by
      rcases he.eq_or_lt with rfl|h
      · have ho : ¬special z := fun hh => hs.not_ge (double_lower hd hh)
        apply repeated_front hd hz ho
        by_contra! h
        rw [show lead z=0 by omega,pow_zero] at hs
        rw [split_pos hz,show lead z=0 by omega,pow_zero] at hs
        have := pos_pos (next z)
        omega
      exact larger_front hd hz h
    exact ⟨y,hy,by rw [split_pos hl,heq,hnext]⟩
  rw [List.length_eq_zero_iff.mp (show z.length=0 by omega)]
  refine ⟨[e],by simp [Down],?_⟩
  have hc : cut [e] = 0 := rfl
  have hn : ¬special [e] := by simp [special,hc]
  rw [split_pos (by simp),lead,hc,next,del,if_neg hn,List.eraseIdx_zero]
  rfl

end TernaryDoudna

namespace TernaryDoudna
open Bits

theorem positions {n : ℕ} (hn : 0<n) (h3 : ¬3 ∣ n) : ∃ y, Down y ∧ pos y=n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let e := Nat.log 3 n
    let k := n-3^e
    have hlo : 3^e ≤ n := Nat.pow_log_le_self 3 hn.ne'
    have hu : n < 3^(e+1) := Nat.lt_pow_succ_log_self (by decide) n
    rw [pow_succ] at hu
    have heq : 3^e + k=n := Nat.add_sub_of_le hlo
    have hp : 0<3^e := by positivity
    have hdiv : e ≠ 0 → 3 ∣ 3^e := fun h => dvd_pow_self _ h
    by_cases h : k=0
    · have hz : e=0 := by
        by_contra he
        apply h3
        rw [← heq,h,add_zero]
        exact hdiv he
      rw [← heq,hz,h,pow_zero,add_zero]
      exact ⟨[],by simp [Down],rfl⟩
    have hk : ¬3 ∣ k := by
      intro hv
      by_cases hh : e=0
      · rw [hh,pow_zero] at heq hu
        omega
      apply h3
      rw [← heq]
      exact dvd_add (hdiv hh) hv
    obtain ⟨z,hd,hz⟩ := ih k (by omega) (by omega) hk
    obtain ⟨y,hy,hh⟩ := add_row hd (show pos z < 2*3^e by omega)
    exact ⟨y,hy,by omega⟩

def put (p : ℕ) (l : List ℕ) := List.orderedInsert (· ≥ ·) p l

variable {p t : ℕ} {l y z : List ℕ}

theorem put_perm (p : ℕ) (l : List ℕ) : (put p l).Perm (p::l) := List.perm_orderedInsert _ _ _
theorem put_down (p : ℕ) (hd : Down l) : Down (put p l) := hd.orderedInsert p _
theorem put_length (p : ℕ) (l : List ℕ) : (put p l).length = l.length+1 :=
  (put_perm p l).length_eq

private theorem put_cons (p a : ℕ) (l : List ℕ) :
    put p (a::l) = if p≥a then p::a::l else a::put p l :=
  List.orderedInsert_cons _ p a l

private theorem replace_head {a : ℕ} (hd : Down (a::l)) (hp : p≤a) :
    ∀ i, i<(a::l).length → entry (put p l) i ≤ entry (a::l) i := by
  induction l generalizing a with
  | nil =>
    intro i hi
    rw [List.length_singleton] at hi
    rw [show i=0 by omega]
    exact hp
  | cons b l ih =>
    have hd' := List.pairwise_cons.mp hd
    have hba : b≤a := hd'.1 _ (by simp)
    rw [put_cons]
    split
    · rintro (_|i) _
      · exact hp
      rw [entry_cons_succ,entry_cons_succ]
    rename_i h
    rintro (_|i) hi
    · exact hba
    rw [entry_cons_succ,entry_cons_succ]
    exact ih hd'.2 (by omega) _ (by simpa using hi)

private theorem put_mono (hd : Down l) (hp : p<t) :
    ∀ i, i<(put p l).length → entry (put p l) i ≤ entry (put t l) i := by
  induction l with
  | nil =>
    intro i hi
    rw [put_length,List.length_nil] at hi
    rw [show i=0 by omega]
    exact hp.le
  | cons a l ih =>
    rw [put_cons,put_cons]
    split_ifs with h h' h'
    · rintro (_|i) _
      · exact hp.le
      rw [entry_cons_succ,entry_cons_succ]
    · omega
    · rintro (_|i) hi
      · exact h'
      rw [entry_cons_succ,entry_cons_succ]
      exact replace_head hd (by omega) _ (by simpa [put_length] using hi)
    · rintro (_|i) hi
      · exact le_rfl
      rw [entry_cons_succ,entry_cons_succ]
      exact ih (List.pairwise_cons.mp hd).2 _ (by simpa using hi)

theorem smaller (hd : Down l) (hp : p<t) : pos (put p l) < pos (put t l) := by
  apply pos_strict (put_down p hd) (put_down t hd)
  refine ⟨by rw [put_length,put_length], put_mono hd hp,?_⟩
  rw [(put_perm p l).sum_eq,(put_perm t l).sum_eq,List.sum_cons,List.sum_cons]
  omega

theorem undo (hd : Down y) (hy : 0<y.length) : put (entry y (del y)) (next y) = y :=
  List.Perm.eq_of_pairwise' (put_down _ (next_down hd)) hd
    ((put_perm _ _).trans (next_perm hy))

noncomputable def val (y : List ℕ) := (y.map q).prod

theorem val_put (p : ℕ) (l : List ℕ) : val (put p l) = q p * val l :=
  ((put_perm p l).map q).prod_eq

theorem val_unique (hy : Down y) (hz : Down z) (h : val y = val z) : y=z := by
  have ha (l : List ℕ) : (l.map q).Perm (val l).primeFactorsList := by
    apply Nat.primeFactorsList_unique rfl
    intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact (q_allowed _).1
  have hc (l : List ℕ) (hd : Down l) : Down (l.map q) :=
    List.pairwise_map.mpr (hd.imp fun h' => qmono.monotone h')
  have hm := ha y
  rw [h] at hm
  exact (List.map_injective_iff.mpr qmono.injective)
    (List.Perm.eq_of_pairwise' (hc _ hy) (hc _ hz) (hm.trans (ha z).symm))

theorem primitive (y : List ℕ) : ¬3 ∣ val y := by
  induction y with
  | nil => change ¬3 ∣ 1;decide
  | cons i y ih =>
    change ¬3 ∣ q i * val y
    intro h
    have hp := q_allowed i
    rcases Nat.prime_three.dvd_mul.mp h with hc|hc
    · exact hp.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.1).mp hc).symm
    exact ih hc

end TernaryDoudna

namespace TernaryDoudna
open Bits

variable {f : ℕ → ℕ}

theorem image_multiple (hf : Rule f) {n : ℕ} (hn : 0<n) (hd : 3 ∣ n) : 3 ∣ f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases split_row hf hn with ⟨_,_,h⟩|⟨e,s,p,hs,hcap,he,_,_,hv,_⟩
    · rwa [h]
    have hp : 0<3^e := by positivity
    rw [hv]
    apply dvd_mul_of_dvd_right
    apply ih s (by omega) hs
    by_cases hz : e=0
    · rw [hz,pow_zero] at he hcap
      omega
    have := dvd_pow_self (3:ℕ) hz
    omega

/-- A random-access inverse of the primitive part of the greedy sequence.
No unproved assertion of bijectivity is used. -/
theorem inverse (hf : Rule f) (y : List ℕ) (hd : Down y) :
    f (pos y) = val y := by
  suffices H : ∀ n : ℕ, ∀ z, Down z → pos z=n → f n=val z from H _ y hd rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hz he
    by_cases hl : 0<z.length
    · let t := entry z (del z)
      have hd' := next_down hz
      have hu : put t (next z) = z := undo hz hl
      have hv : val z = q t * val (next z) := (congrArg val hu.symm).trans (val_put t (next z))
      have hshape : n = 3^lead z + pos (next z) := he.symm.trans (split_pos hl)
      have hs := pos_pos (next z)
      have hstep := (size_bound hz hl).2.1
      have hp : 0<3^lead z := by positivity
      have hval := ih (pos (next z)) (by omega) _ hd' rfl
      rw [hshape,hv,← hval]
      apply pick hf hs hstep (positive hf hs) (q_allowed t).1 (q_allowed t).2
      · intro i hi hin hh
        rw [hval,← hv] at hh
        have h3 : ¬3 ∣ i := by
          intro h3
          exact primitive z (hh ▸ image_multiple hf hi h3)
        obtain ⟨u,hdu,heq⟩ := positions hi h3
        have hv' := ih i (by omega) _ hdu heq
        have huz := val_unique hdu hz (hv'.symm.trans hh)
        rw [huz,he] at heq
        omega
      · intro p hpr h3 hlt
        let j := Nat.count allowed p
        have hj : q j = p := Nat.nth_count (show allowed p from ⟨hpr,h3⟩)
        have hjt := qmono.lt_iff_lt.mp (hj.trans_lt hlt)
        have hs' := smaller hd' hjt
        rw [hu,he] at hs'
        refine ⟨pos (put j (next z)),pos_pos _,by omega,?_⟩
        rw [ih _ hs' _ (put_down _ hd') rfl, val_put,hj,hval]
    have he' : z=[] := List.length_eq_zero_iff.mp (by omega)
    subst z
    rw [← he]
    exact pure hf 0

end TernaryDoudna

namespace TernaryDoudna.Bits

/- Each checked interval concerns a consecutive range of the three leading prime indices.
The tree of applications of together forces coverage, independently of the cut points. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000000 in
theorem checked3 : Span (zone (leafCheck 3) 3) 0 14440 := by
  have v3_0 : Span (zone (leafCheck 3) 3) 0 880 := section_ok (by decide +kernel)
  have v3_1 : Span (zone (leafCheck 3) 3) 880 1760 := section_ok (by decide +kernel)
  have v3_2 : Span (zone (leafCheck 3) 3) 1760 2640 := section_ok (by decide +kernel)
  have v3_3 : Span (zone (leafCheck 3) 3) 2640 3520 := section_ok (by decide +kernel)
  have v3_4 : Span (zone (leafCheck 3) 3) 3520 4400 := section_ok (by decide +kernel)
  have v3_5 : Span (zone (leafCheck 3) 3) 4400 5280 := section_ok (by decide +kernel)
  have v3_6 : Span (zone (leafCheck 3) 3) 5280 6160 := section_ok (by decide +kernel)
  have v3_7 : Span (zone (leafCheck 3) 3) 6160 7040 := section_ok (by decide +kernel)
  have v3_8 : Span (zone (leafCheck 3) 3) 7040 7920 := section_ok (by decide +kernel)
  have v3_9 : Span (zone (leafCheck 3) 3) 7920 8800 := section_ok (by decide +kernel)
  have v3_10 : Span (zone (leafCheck 3) 3) 8800 9680 := section_ok (by decide +kernel)
  have v3_11 : Span (zone (leafCheck 3) 3) 9680 10560 := section_ok (by decide +kernel)
  have v3_12 : Span (zone (leafCheck 3) 3) 10560 11440 := section_ok (by decide +kernel)
  have v3_13 : Span (zone (leafCheck 3) 3) 11440 12320 := section_ok (by decide +kernel)
  have v3_14 : Span (zone (leafCheck 3) 3) 12320 13200 := section_ok (by decide +kernel)
  have v3_15 : Span (zone (leafCheck 3) 3) 13200 14080 := section_ok (by decide +kernel)
  have v3_16 : Span (zone (leafCheck 3) 3) 14080 14440 := section_ok (by decide +kernel)
  exact (together (together (together (together v3_0 v3_1) (together v3_2 v3_3)) (together (together v3_4 v3_5) (together v3_6 v3_7))) (together (together (together v3_8 v3_9) (together v3_10 v3_11)) (together (together v3_12 v3_13) (together v3_14 (together v3_15 v3_16)))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000000 in
theorem checked4 : Span (zone (leafCheck 4) 4) 0 21660 := by
  have v4_0 : Span (zone (leafCheck 4) 4) 0 880 := section_ok (by decide +kernel)
  have v4_1 : Span (zone (leafCheck 4) 4) 880 1760 := section_ok (by decide +kernel)
  have v4_2 : Span (zone (leafCheck 4) 4) 1760 2640 := section_ok (by decide +kernel)
  have v4_3 : Span (zone (leafCheck 4) 4) 2640 3520 := section_ok (by decide +kernel)
  have v4_4 : Span (zone (leafCheck 4) 4) 3520 4400 := section_ok (by decide +kernel)
  have v4_5 : Span (zone (leafCheck 4) 4) 4400 5280 := section_ok (by decide +kernel)
  have v4_6 : Span (zone (leafCheck 4) 4) 5280 6160 := section_ok (by decide +kernel)
  have v4_7 : Span (zone (leafCheck 4) 4) 6160 7040 := section_ok (by decide +kernel)
  have v4_8 : Span (zone (leafCheck 4) 4) 7040 7920 := section_ok (by decide +kernel)
  have v4_9 : Span (zone (leafCheck 4) 4) 7920 8800 := section_ok (by decide +kernel)
  have v4_10 : Span (zone (leafCheck 4) 4) 8800 9680 := section_ok (by decide +kernel)
  have v4_11 : Span (zone (leafCheck 4) 4) 9680 10560 := section_ok (by decide +kernel)
  have v4_12 : Span (zone (leafCheck 4) 4) 10560 11440 := section_ok (by decide +kernel)
  have v4_13 : Span (zone (leafCheck 4) 4) 11440 12320 := section_ok (by decide +kernel)
  have v4_14 : Span (zone (leafCheck 4) 4) 12320 13200 := section_ok (by decide +kernel)
  have v4_15 : Span (zone (leafCheck 4) 4) 13200 14080 := section_ok (by decide +kernel)
  have v4_16 : Span (zone (leafCheck 4) 4) 14080 14960 := section_ok (by decide +kernel)
  have v4_17 : Span (zone (leafCheck 4) 4) 14960 15840 := section_ok (by decide +kernel)
  have v4_18 : Span (zone (leafCheck 4) 4) 15840 16720 := section_ok (by decide +kernel)
  have v4_19 : Span (zone (leafCheck 4) 4) 16720 17600 := section_ok (by decide +kernel)
  have v4_20 : Span (zone (leafCheck 4) 4) 17600 18480 := section_ok (by decide +kernel)
  have v4_21 : Span (zone (leafCheck 4) 4) 18480 19360 := section_ok (by decide +kernel)
  have v4_22 : Span (zone (leafCheck 4) 4) 19360 20240 := section_ok (by decide +kernel)
  have v4_23 : Span (zone (leafCheck 4) 4) 20240 21120 := section_ok (by decide +kernel)
  have v4_24 : Span (zone (leafCheck 4) 4) 21120 21660 := section_ok (by decide +kernel)
  exact (together (together (together (together v4_0 (together v4_1 v4_2)) (together v4_3 (together v4_4 v4_5))) (together (together v4_6 (together v4_7 v4_8)) (together v4_9 (together v4_10 v4_11)))) (together (together (together v4_12 (together v4_13 v4_14)) (together v4_15 (together v4_16 v4_17))) (together (together v4_18 (together v4_19 v4_20)) (together (together v4_21 v4_22) (together v4_23 v4_24)))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000000 in
theorem checked5 : Span (zone (leafCheck 5) 5) 0 28880 := by
  have v5_0 : Span (zone (leafCheck 5) 5) 0 880 := section_ok (by decide +kernel)
  have v5_1 : Span (zone (leafCheck 5) 5) 880 1760 := section_ok (by decide +kernel)
  have v5_2 : Span (zone (leafCheck 5) 5) 1760 2640 := section_ok (by decide +kernel)
  have v5_3 : Span (zone (leafCheck 5) 5) 2640 3520 := section_ok (by decide +kernel)
  have v5_4 : Span (zone (leafCheck 5) 5) 3520 4400 := section_ok (by decide +kernel)
  have v5_5 : Span (zone (leafCheck 5) 5) 4400 5280 := section_ok (by decide +kernel)
  have v5_6 : Span (zone (leafCheck 5) 5) 5280 6160 := section_ok (by decide +kernel)
  have v5_7 : Span (zone (leafCheck 5) 5) 6160 7040 := section_ok (by decide +kernel)
  have v5_8 : Span (zone (leafCheck 5) 5) 7040 7920 := section_ok (by decide +kernel)
  have v5_9 : Span (zone (leafCheck 5) 5) 7920 8800 := section_ok (by decide +kernel)
  have v5_10 : Span (zone (leafCheck 5) 5) 8800 9680 := section_ok (by decide +kernel)
  have v5_11 : Span (zone (leafCheck 5) 5) 9680 10560 := section_ok (by decide +kernel)
  have v5_12 : Span (zone (leafCheck 5) 5) 10560 11440 := section_ok (by decide +kernel)
  have v5_13 : Span (zone (leafCheck 5) 5) 11440 12320 := section_ok (by decide +kernel)
  have v5_14 : Span (zone (leafCheck 5) 5) 12320 13200 := section_ok (by decide +kernel)
  have v5_15 : Span (zone (leafCheck 5) 5) 13200 14080 := section_ok (by decide +kernel)
  have v5_16 : Span (zone (leafCheck 5) 5) 14080 14960 := section_ok (by decide +kernel)
  have v5_17 : Span (zone (leafCheck 5) 5) 14960 15840 := section_ok (by decide +kernel)
  have v5_18 : Span (zone (leafCheck 5) 5) 15840 16720 := section_ok (by decide +kernel)
  have v5_19 : Span (zone (leafCheck 5) 5) 16720 17600 := section_ok (by decide +kernel)
  have v5_20 : Span (zone (leafCheck 5) 5) 17600 18480 := section_ok (by decide +kernel)
  have v5_21 : Span (zone (leafCheck 5) 5) 18480 19360 := section_ok (by decide +kernel)
  have v5_22 : Span (zone (leafCheck 5) 5) 19360 20240 := section_ok (by decide +kernel)
  have v5_23 : Span (zone (leafCheck 5) 5) 20240 21120 := section_ok (by decide +kernel)
  have v5_24 : Span (zone (leafCheck 5) 5) 21120 22000 := section_ok (by decide +kernel)
  have v5_25 : Span (zone (leafCheck 5) 5) 22000 22880 := section_ok (by decide +kernel)
  have v5_26 : Span (zone (leafCheck 5) 5) 22880 23760 := section_ok (by decide +kernel)
  have v5_27 : Span (zone (leafCheck 5) 5) 23760 24640 := section_ok (by decide +kernel)
  have v5_28 : Span (zone (leafCheck 5) 5) 24640 25520 := section_ok (by decide +kernel)
  have v5_29 : Span (zone (leafCheck 5) 5) 25520 26400 := section_ok (by decide +kernel)
  have v5_30 : Span (zone (leafCheck 5) 5) 26400 27280 := section_ok (by decide +kernel)
  have v5_31 : Span (zone (leafCheck 5) 5) 27280 28160 := section_ok (by decide +kernel)
  have v5_32 : Span (zone (leafCheck 5) 5) 28160 28880 := section_ok (by decide +kernel)
  exact (together (together (together (together (together v5_0 v5_1) (together v5_2 v5_3)) (together (together v5_4 v5_5) (together v5_6 v5_7))) (together (together (together v5_8 v5_9) (together v5_10 v5_11)) (together (together v5_12 v5_13) (together v5_14 v5_15)))) (together (together (together (together v5_16 v5_17) (together v5_18 v5_19)) (together (together v5_20 v5_21) (together v5_22 v5_23))) (together (together (together v5_24 v5_25) (together v5_26 v5_27)) (together (together v5_28 v5_29) (together v5_30 (together v5_31 v5_32))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000000 in
theorem checked6 : Span (zone (leafCheck 6) 6) 0 37544 := by
  have v6_0 : Span (zone (leafCheck 6) 6) 0 880 := section_ok (by decide +kernel)
  have v6_1 : Span (zone (leafCheck 6) 6) 880 1760 := section_ok (by decide +kernel)
  have v6_2 : Span (zone (leafCheck 6) 6) 1760 2640 := section_ok (by decide +kernel)
  have v6_3 : Span (zone (leafCheck 6) 6) 2640 3520 := section_ok (by decide +kernel)
  have v6_4 : Span (zone (leafCheck 6) 6) 3520 4400 := section_ok (by decide +kernel)
  have v6_5 : Span (zone (leafCheck 6) 6) 4400 5280 := section_ok (by decide +kernel)
  have v6_6 : Span (zone (leafCheck 6) 6) 5280 6160 := section_ok (by decide +kernel)
  have v6_7 : Span (zone (leafCheck 6) 6) 6160 7040 := section_ok (by decide +kernel)
  have v6_8 : Span (zone (leafCheck 6) 6) 7040 7920 := section_ok (by decide +kernel)
  have v6_9 : Span (zone (leafCheck 6) 6) 7920 8800 := section_ok (by decide +kernel)
  have v6_10 : Span (zone (leafCheck 6) 6) 8800 9680 := section_ok (by decide +kernel)
  have v6_11 : Span (zone (leafCheck 6) 6) 9680 10560 := section_ok (by decide +kernel)
  have v6_12 : Span (zone (leafCheck 6) 6) 10560 11440 := section_ok (by decide +kernel)
  have v6_13 : Span (zone (leafCheck 6) 6) 11440 12320 := section_ok (by decide +kernel)
  have v6_14 : Span (zone (leafCheck 6) 6) 12320 13200 := section_ok (by decide +kernel)
  have v6_15 : Span (zone (leafCheck 6) 6) 13200 14080 := section_ok (by decide +kernel)
  have v6_16 : Span (zone (leafCheck 6) 6) 14080 14960 := section_ok (by decide +kernel)
  have v6_17 : Span (zone (leafCheck 6) 6) 14960 15840 := section_ok (by decide +kernel)
  have v6_18 : Span (zone (leafCheck 6) 6) 15840 16720 := section_ok (by decide +kernel)
  have v6_19 : Span (zone (leafCheck 6) 6) 16720 17600 := section_ok (by decide +kernel)
  have v6_20 : Span (zone (leafCheck 6) 6) 17600 18480 := section_ok (by decide +kernel)
  have v6_21 : Span (zone (leafCheck 6) 6) 18480 19360 := section_ok (by decide +kernel)
  have v6_22 : Span (zone (leafCheck 6) 6) 19360 20240 := section_ok (by decide +kernel)
  have v6_23 : Span (zone (leafCheck 6) 6) 20240 21120 := section_ok (by decide +kernel)
  have v6_24 : Span (zone (leafCheck 6) 6) 21120 22000 := section_ok (by decide +kernel)
  have v6_25 : Span (zone (leafCheck 6) 6) 22000 22880 := section_ok (by decide +kernel)
  have v6_26 : Span (zone (leafCheck 6) 6) 22880 23760 := section_ok (by decide +kernel)
  have v6_27 : Span (zone (leafCheck 6) 6) 23760 24640 := section_ok (by decide +kernel)
  have v6_28 : Span (zone (leafCheck 6) 6) 24640 25520 := section_ok (by decide +kernel)
  have v6_29 : Span (zone (leafCheck 6) 6) 25520 26400 := section_ok (by decide +kernel)
  have v6_30 : Span (zone (leafCheck 6) 6) 26400 27280 := section_ok (by decide +kernel)
  have v6_31 : Span (zone (leafCheck 6) 6) 27280 28160 := section_ok (by decide +kernel)
  have v6_32 : Span (zone (leafCheck 6) 6) 28160 29040 := section_ok (by decide +kernel)
  have v6_33 : Span (zone (leafCheck 6) 6) 29040 29920 := section_ok (by decide +kernel)
  have v6_34 : Span (zone (leafCheck 6) 6) 29920 30800 := section_ok (by decide +kernel)
  have v6_35 : Span (zone (leafCheck 6) 6) 30800 31680 := section_ok (by decide +kernel)
  have v6_36 : Span (zone (leafCheck 6) 6) 31680 32560 := section_ok (by decide +kernel)
  have v6_37 : Span (zone (leafCheck 6) 6) 32560 33440 := section_ok (by decide +kernel)
  have v6_38 : Span (zone (leafCheck 6) 6) 33440 34320 := section_ok (by decide +kernel)
  have v6_39 : Span (zone (leafCheck 6) 6) 34320 35200 := section_ok (by decide +kernel)
  have v6_40 : Span (zone (leafCheck 6) 6) 35200 36080 := section_ok (by decide +kernel)
  have v6_41 : Span (zone (leafCheck 6) 6) 36080 36960 := section_ok (by decide +kernel)
  have v6_42 : Span (zone (leafCheck 6) 6) 36960 37544 := section_ok (by decide +kernel)
  exact (together (together (together (together (together v6_0 v6_1) (together v6_2 (together v6_3 v6_4))) (together (together v6_5 v6_6) (together v6_7 (together v6_8 v6_9)))) (together (together (together v6_10 v6_11) (together v6_12 (together v6_13 v6_14))) (together (together v6_15 (together v6_16 v6_17)) (together v6_18 (together v6_19 v6_20))))) (together (together (together (together v6_21 v6_22) (together v6_23 (together v6_24 v6_25))) (together (together v6_26 (together v6_27 v6_28)) (together v6_29 (together v6_30 v6_31)))) (together (together (together v6_32 v6_33) (together v6_34 (together v6_35 v6_36))) (together (together v6_37 (together v6_38 v6_39)) (together v6_40 (together v6_41 v6_42))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000000 in
theorem checked7 : Span (zone (leafCheck 7) 7) 0 46208 := by
  have v7_0 : Span (zone (leafCheck 7) 7) 0 880 := section_ok (by decide +kernel)
  have v7_1 : Span (zone (leafCheck 7) 7) 880 1760 := section_ok (by decide +kernel)
  have v7_2 : Span (zone (leafCheck 7) 7) 1760 2640 := section_ok (by decide +kernel)
  have v7_3 : Span (zone (leafCheck 7) 7) 2640 3520 := section_ok (by decide +kernel)
  have v7_4 : Span (zone (leafCheck 7) 7) 3520 4400 := section_ok (by decide +kernel)
  have v7_5 : Span (zone (leafCheck 7) 7) 4400 5280 := section_ok (by decide +kernel)
  have v7_6 : Span (zone (leafCheck 7) 7) 5280 6160 := section_ok (by decide +kernel)
  have v7_7 : Span (zone (leafCheck 7) 7) 6160 7040 := section_ok (by decide +kernel)
  have v7_8 : Span (zone (leafCheck 7) 7) 7040 7920 := section_ok (by decide +kernel)
  have v7_9 : Span (zone (leafCheck 7) 7) 7920 8800 := section_ok (by decide +kernel)
  have v7_10 : Span (zone (leafCheck 7) 7) 8800 9680 := section_ok (by decide +kernel)
  have v7_11 : Span (zone (leafCheck 7) 7) 9680 10560 := section_ok (by decide +kernel)
  have v7_12 : Span (zone (leafCheck 7) 7) 10560 11440 := section_ok (by decide +kernel)
  have v7_13 : Span (zone (leafCheck 7) 7) 11440 12320 := section_ok (by decide +kernel)
  have v7_14 : Span (zone (leafCheck 7) 7) 12320 13200 := section_ok (by decide +kernel)
  have v7_15 : Span (zone (leafCheck 7) 7) 13200 14080 := section_ok (by decide +kernel)
  have v7_16 : Span (zone (leafCheck 7) 7) 14080 14960 := section_ok (by decide +kernel)
  have v7_17 : Span (zone (leafCheck 7) 7) 14960 15840 := section_ok (by decide +kernel)
  have v7_18 : Span (zone (leafCheck 7) 7) 15840 16720 := section_ok (by decide +kernel)
  have v7_19 : Span (zone (leafCheck 7) 7) 16720 17600 := section_ok (by decide +kernel)
  have v7_20 : Span (zone (leafCheck 7) 7) 17600 18480 := section_ok (by decide +kernel)
  have v7_21 : Span (zone (leafCheck 7) 7) 18480 19360 := section_ok (by decide +kernel)
  have v7_22 : Span (zone (leafCheck 7) 7) 19360 20240 := section_ok (by decide +kernel)
  have v7_23 : Span (zone (leafCheck 7) 7) 20240 21120 := section_ok (by decide +kernel)
  have v7_24 : Span (zone (leafCheck 7) 7) 21120 22000 := section_ok (by decide +kernel)
  have v7_25 : Span (zone (leafCheck 7) 7) 22000 22880 := section_ok (by decide +kernel)
  have v7_26 : Span (zone (leafCheck 7) 7) 22880 23760 := section_ok (by decide +kernel)
  have v7_27 : Span (zone (leafCheck 7) 7) 23760 24640 := section_ok (by decide +kernel)
  have v7_28 : Span (zone (leafCheck 7) 7) 24640 25520 := section_ok (by decide +kernel)
  have v7_29 : Span (zone (leafCheck 7) 7) 25520 26400 := section_ok (by decide +kernel)
  have v7_30 : Span (zone (leafCheck 7) 7) 26400 27280 := section_ok (by decide +kernel)
  have v7_31 : Span (zone (leafCheck 7) 7) 27280 28160 := section_ok (by decide +kernel)
  have v7_32 : Span (zone (leafCheck 7) 7) 28160 29040 := section_ok (by decide +kernel)
  have v7_33 : Span (zone (leafCheck 7) 7) 29040 29920 := section_ok (by decide +kernel)
  have v7_34 : Span (zone (leafCheck 7) 7) 29920 30800 := section_ok (by decide +kernel)
  have v7_35 : Span (zone (leafCheck 7) 7) 30800 31680 := section_ok (by decide +kernel)
  have v7_36 : Span (zone (leafCheck 7) 7) 31680 32560 := section_ok (by decide +kernel)
  have v7_37 : Span (zone (leafCheck 7) 7) 32560 33440 := section_ok (by decide +kernel)
  have v7_38 : Span (zone (leafCheck 7) 7) 33440 34320 := section_ok (by decide +kernel)
  have v7_39 : Span (zone (leafCheck 7) 7) 34320 35200 := section_ok (by decide +kernel)
  have v7_40 : Span (zone (leafCheck 7) 7) 35200 36080 := section_ok (by decide +kernel)
  have v7_41 : Span (zone (leafCheck 7) 7) 36080 36960 := section_ok (by decide +kernel)
  have v7_42 : Span (zone (leafCheck 7) 7) 36960 37840 := section_ok (by decide +kernel)
  have v7_43 : Span (zone (leafCheck 7) 7) 37840 38720 := section_ok (by decide +kernel)
  have v7_44 : Span (zone (leafCheck 7) 7) 38720 39600 := section_ok (by decide +kernel)
  have v7_45 : Span (zone (leafCheck 7) 7) 39600 40480 := section_ok (by decide +kernel)
  have v7_46 : Span (zone (leafCheck 7) 7) 40480 41360 := section_ok (by decide +kernel)
  have v7_47 : Span (zone (leafCheck 7) 7) 41360 42240 := section_ok (by decide +kernel)
  have v7_48 : Span (zone (leafCheck 7) 7) 42240 43120 := section_ok (by decide +kernel)
  have v7_49 : Span (zone (leafCheck 7) 7) 43120 44000 := section_ok (by decide +kernel)
  have v7_50 : Span (zone (leafCheck 7) 7) 44000 44880 := section_ok (by decide +kernel)
  have v7_51 : Span (zone (leafCheck 7) 7) 44880 45760 := section_ok (by decide +kernel)
  have v7_52 : Span (zone (leafCheck 7) 7) 45760 46208 := section_ok (by decide +kernel)
  exact (together (together (together (together (together v7_0 (together v7_1 v7_2)) (together v7_3 (together v7_4 v7_5))) (together (together v7_6 (together v7_7 v7_8)) (together (together v7_9 v7_10) (together v7_11 v7_12)))) (together (together (together v7_13 (together v7_14 v7_15)) (together v7_16 (together v7_17 v7_18))) (together (together v7_19 (together v7_20 v7_21)) (together (together v7_22 v7_23) (together v7_24 v7_25))))) (together (together (together (together v7_26 (together v7_27 v7_28)) (together v7_29 (together v7_30 v7_31))) (together (together v7_32 (together v7_33 v7_34)) (together (together v7_35 v7_36) (together v7_37 v7_38)))) (together (together (together v7_39 (together v7_40 v7_41)) (together (together v7_42 v7_43) (together v7_44 v7_45))) (together (together v7_46 (together v7_47 v7_48)) (together (together v7_49 v7_50) (together v7_51 v7_52))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000000 in
theorem checked8 : Span (zone (leafCheck 8) 8) 0 54872 := by
  have v8_0 : Span (zone (leafCheck 8) 8) 0 880 := section_ok (by decide +kernel)
  have v8_1 : Span (zone (leafCheck 8) 8) 880 1760 := section_ok (by decide +kernel)
  have v8_2 : Span (zone (leafCheck 8) 8) 1760 2640 := section_ok (by decide +kernel)
  have v8_3 : Span (zone (leafCheck 8) 8) 2640 3520 := section_ok (by decide +kernel)
  have v8_4 : Span (zone (leafCheck 8) 8) 3520 4400 := section_ok (by decide +kernel)
  have v8_5 : Span (zone (leafCheck 8) 8) 4400 5280 := section_ok (by decide +kernel)
  have v8_6 : Span (zone (leafCheck 8) 8) 5280 6160 := section_ok (by decide +kernel)
  have v8_7 : Span (zone (leafCheck 8) 8) 6160 7040 := section_ok (by decide +kernel)
  have v8_8 : Span (zone (leafCheck 8) 8) 7040 7920 := section_ok (by decide +kernel)
  have v8_9 : Span (zone (leafCheck 8) 8) 7920 8800 := section_ok (by decide +kernel)
  have v8_10 : Span (zone (leafCheck 8) 8) 8800 9680 := section_ok (by decide +kernel)
  have v8_11 : Span (zone (leafCheck 8) 8) 9680 10560 := section_ok (by decide +kernel)
  have v8_12 : Span (zone (leafCheck 8) 8) 10560 11440 := section_ok (by decide +kernel)
  have v8_13 : Span (zone (leafCheck 8) 8) 11440 12320 := section_ok (by decide +kernel)
  have v8_14 : Span (zone (leafCheck 8) 8) 12320 13200 := section_ok (by decide +kernel)
  have v8_15 : Span (zone (leafCheck 8) 8) 13200 14080 := section_ok (by decide +kernel)
  have v8_16 : Span (zone (leafCheck 8) 8) 14080 14960 := section_ok (by decide +kernel)
  have v8_17 : Span (zone (leafCheck 8) 8) 14960 15840 := section_ok (by decide +kernel)
  have v8_18 : Span (zone (leafCheck 8) 8) 15840 16720 := section_ok (by decide +kernel)
  have v8_19 : Span (zone (leafCheck 8) 8) 16720 17600 := section_ok (by decide +kernel)
  have v8_20 : Span (zone (leafCheck 8) 8) 17600 18480 := section_ok (by decide +kernel)
  have v8_21 : Span (zone (leafCheck 8) 8) 18480 19360 := section_ok (by decide +kernel)
  have v8_22 : Span (zone (leafCheck 8) 8) 19360 20240 := section_ok (by decide +kernel)
  have v8_23 : Span (zone (leafCheck 8) 8) 20240 21120 := section_ok (by decide +kernel)
  have v8_24 : Span (zone (leafCheck 8) 8) 21120 22000 := section_ok (by decide +kernel)
  have v8_25 : Span (zone (leafCheck 8) 8) 22000 22880 := section_ok (by decide +kernel)
  have v8_26 : Span (zone (leafCheck 8) 8) 22880 23760 := section_ok (by decide +kernel)
  have v8_27 : Span (zone (leafCheck 8) 8) 23760 24640 := section_ok (by decide +kernel)
  have v8_28 : Span (zone (leafCheck 8) 8) 24640 25209 := section_ok (by decide +kernel)
  have v8_29 : Span (zone (leafCheck 8) 8) 25209 26089 := section_ok (by decide +kernel)
  have v8_30 : Span (zone (leafCheck 8) 8) 26089 26654 := section_ok (by decide +kernel)
  have v8_31 : Span (zone (leafCheck 8) 8) 26654 27534 := section_ok (by decide +kernel)
  have v8_32 : Span (zone (leafCheck 8) 8) 27534 28098 := section_ok (by decide +kernel)
  have v8_33 : Span (zone (leafCheck 8) 8) 28098 28177 := section_ok (by decide +kernel)
  have v8_34 : Span (zone (leafCheck 8) 8) 28177 29057 := section_ok (by decide +kernel)
  have v8_35 : Span (zone (leafCheck 8) 8) 29057 29542 := section_ok (by decide +kernel)
  have v8_36 : Span (zone (leafCheck 8) 8) 29542 29621 := section_ok (by decide +kernel)
  have v8_37 : Span (zone (leafCheck 8) 8) 29621 30501 := section_ok (by decide +kernel)
  have v8_38 : Span (zone (leafCheck 8) 8) 30501 30987 := section_ok (by decide +kernel)
  have v8_39 : Span (zone (leafCheck 8) 8) 30987 31065 := section_ok (by decide +kernel)
  have v8_40 : Span (zone (leafCheck 8) 8) 31065 31138 := section_ok (by decide +kernel)
  have v8_41 : Span (zone (leafCheck 8) 8) 31138 32018 := section_ok (by decide +kernel)
  have v8_42 : Span (zone (leafCheck 8) 8) 32018 32431 := section_ok (by decide +kernel)
  have v8_43 : Span (zone (leafCheck 8) 8) 32431 32534 := section_ok (by decide +kernel)
  have v8_44 : Span (zone (leafCheck 8) 8) 32534 32584 := section_ok (by decide +kernel)
  have v8_45 : Span (zone (leafCheck 8) 8) 32584 32623 := section_ok (by decide +kernel)
  have v8_46 : Span (zone (leafCheck 8) 8) 32623 33503 := section_ok (by decide +kernel)
  have v8_47 : Span (zone (leafCheck 8) 8) 33503 33903 := section_ok (by decide +kernel)
  have v8_48 : Span (zone (leafCheck 8) 8) 33903 33986 := section_ok (by decide +kernel)
  have v8_49 : Span (zone (leafCheck 8) 8) 33986 34029 := section_ok (by decide +kernel)
  have v8_50 : Span (zone (leafCheck 8) 8) 34029 34068 := section_ok (by decide +kernel)
  have v8_51 : Span (zone (leafCheck 8) 8) 34068 34105 := section_ok (by decide +kernel)
  have v8_52 : Span (zone (leafCheck 8) 8) 34105 34109 := section_ok (by decide +kernel)
  have v8_53 : Span (zone (leafCheck 8) 8) 34109 34989 := section_ok (by decide +kernel)
  have v8_54 : Span (zone (leafCheck 8) 8) 34989 35353 := section_ok (by decide +kernel)
  have v8_55 : Span (zone (leafCheck 8) 8) 35353 35431 := section_ok (by decide +kernel)
  have v8_56 : Span (zone (leafCheck 8) 8) 35431 35473 := section_ok (by decide +kernel)
  have v8_57 : Span (zone (leafCheck 8) 8) 35473 35512 := section_ok (by decide +kernel)
  have v8_58 : Span (zone (leafCheck 8) 8) 35512 35549 := section_ok (by decide +kernel)
  have v8_59 : Span (zone (leafCheck 8) 8) 35549 35553 := section_ok (by decide +kernel)
  have v8_60 : Span (zone (leafCheck 8) 8) 35553 35589 := section_ok (by decide +kernel)
  have v8_61 : Span (zone (leafCheck 8) 8) 35589 35592 := section_ok (by decide +kernel)
  have v8_62 : Span (zone (leafCheck 8) 8) 35592 36472 := section_ok (by decide +kernel)
  have v8_63 : Span (zone (leafCheck 8) 8) 36472 36799 := section_ok (by decide +kernel)
  have v8_64 : Span (zone (leafCheck 8) 8) 36799 36877 := section_ok (by decide +kernel)
  have v8_65 : Span (zone (leafCheck 8) 8) 36877 36918 := section_ok (by decide +kernel)
  have v8_66 : Span (zone (leafCheck 8) 8) 36918 36956 := section_ok (by decide +kernel)
  have v8_67 : Span (zone (leafCheck 8) 8) 36956 36993 := section_ok (by decide +kernel)
  have v8_68 : Span (zone (leafCheck 8) 8) 36993 36997 := section_ok (by decide +kernel)
  have v8_69 : Span (zone (leafCheck 8) 8) 36997 37033 := section_ok (by decide +kernel)
  have v8_70 : Span (zone (leafCheck 8) 8) 37033 37036 := section_ok (by decide +kernel)
  have v8_71 : Span (zone (leafCheck 8) 8) 37036 37070 := section_ok (by decide +kernel)
  have v8_72 : Span (zone (leafCheck 8) 8) 37070 37074 := section_ok (by decide +kernel)
  have v8_73 : Span (zone (leafCheck 8) 8) 37074 37954 := section_ok (by decide +kernel)
  have v8_74 : Span (zone (leafCheck 8) 8) 37954 38244 := section_ok (by decide +kernel)
  have v8_75 : Span (zone (leafCheck 8) 8) 38244 38322 := section_ok (by decide +kernel)
  have v8_76 : Span (zone (leafCheck 8) 8) 38322 38362 := section_ok (by decide +kernel)
  have v8_77 : Span (zone (leafCheck 8) 8) 38362 38401 := section_ok (by decide +kernel)
  have v8_78 : Span (zone (leafCheck 8) 8) 38401 38438 := section_ok (by decide +kernel)
  have v8_79 : Span (zone (leafCheck 8) 8) 38438 38471 := section_ok (by decide +kernel)
  have v8_80 : Span (zone (leafCheck 8) 8) 38471 38479 := section_ok (by decide +kernel)
  have v8_81 : Span (zone (leafCheck 8) 8) 38479 38512 := section_ok (by decide +kernel)
  have v8_82 : Span (zone (leafCheck 8) 8) 38512 38517 := section_ok (by decide +kernel)
  have v8_83 : Span (zone (leafCheck 8) 8) 38517 38519 := section_ok (by decide +kernel)
  have v8_84 : Span (zone (leafCheck 8) 8) 38519 38552 := section_ok (by decide +kernel)
  have v8_85 : Span (zone (leafCheck 8) 8) 38552 38556 := section_ok (by decide +kernel)
  have v8_86 : Span (zone (leafCheck 8) 8) 38556 38558 := section_ok (by decide +kernel)
  have v8_87 : Span (zone (leafCheck 8) 8) 38558 39438 := section_ok (by decide +kernel)
  have v8_88 : Span (zone (leafCheck 8) 8) 39438 39690 := section_ok (by decide +kernel)
  have v8_89 : Span (zone (leafCheck 8) 8) 39690 39767 := section_ok (by decide +kernel)
  have v8_90 : Span (zone (leafCheck 8) 8) 39767 39807 := section_ok (by decide +kernel)
  have v8_91 : Span (zone (leafCheck 8) 8) 39807 39845 := section_ok (by decide +kernel)
  have v8_92 : Span (zone (leafCheck 8) 8) 39845 39882 := section_ok (by decide +kernel)
  have v8_93 : Span (zone (leafCheck 8) 8) 39882 39915 := section_ok (by decide +kernel)
  have v8_94 : Span (zone (leafCheck 8) 8) 39915 39923 := section_ok (by decide +kernel)
  have v8_95 : Span (zone (leafCheck 8) 8) 39923 39956 := section_ok (by decide +kernel)
  have v8_96 : Span (zone (leafCheck 8) 8) 39956 39961 := section_ok (by decide +kernel)
  have v8_97 : Span (zone (leafCheck 8) 8) 39961 39963 := section_ok (by decide +kernel)
  have v8_98 : Span (zone (leafCheck 8) 8) 39963 39996 := section_ok (by decide +kernel)
  have v8_99 : Span (zone (leafCheck 8) 8) 39996 40000 := section_ok (by decide +kernel)
  have v8_100 : Span (zone (leafCheck 8) 8) 40000 40002 := section_ok (by decide +kernel)
  have v8_101 : Span (zone (leafCheck 8) 8) 40002 40034 := section_ok (by decide +kernel)
  have v8_102 : Span (zone (leafCheck 8) 8) 40034 40038 := section_ok (by decide +kernel)
  have v8_103 : Span (zone (leafCheck 8) 8) 40038 40040 := section_ok (by decide +kernel)
  have v8_104 : Span (zone (leafCheck 8) 8) 40040 40041 := section_ok (by decide +kernel)
  have v8_105 : Span (zone (leafCheck 8) 8) 40041 40921 := section_ok (by decide +kernel)
  have v8_106 : Span (zone (leafCheck 8) 8) 40921 41170 := section_ok (by decide +kernel)
  have v8_107 : Span (zone (leafCheck 8) 8) 41170 41245 := section_ok (by decide +kernel)
  have v8_108 : Span (zone (leafCheck 8) 8) 41245 41286 := section_ok (by decide +kernel)
  have v8_109 : Span (zone (leafCheck 8) 8) 41286 41323 := section_ok (by decide +kernel)
  have v8_110 : Span (zone (leafCheck 8) 8) 41323 41329 := section_ok (by decide +kernel)
  have v8_111 : Span (zone (leafCheck 8) 8) 41329 41365 := section_ok (by decide +kernel)
  have v8_112 : Span (zone (leafCheck 8) 8) 41365 41368 := section_ok (by decide +kernel)
  have v8_113 : Span (zone (leafCheck 8) 8) 41368 41403 := section_ok (by decide +kernel)
  have v8_114 : Span (zone (leafCheck 8) 8) 41403 41406 := section_ok (by decide +kernel)
  have v8_115 : Span (zone (leafCheck 8) 8) 41406 41437 := section_ok (by decide +kernel)
  have v8_116 : Span (zone (leafCheck 8) 8) 41437 41443 := section_ok (by decide +kernel)
  have v8_117 : Span (zone (leafCheck 8) 8) 41443 41445 := section_ok (by decide +kernel)
  have v8_118 : Span (zone (leafCheck 8) 8) 41445 41472 := section_ok (by decide +kernel)
  have v8_119 : Span (zone (leafCheck 8) 8) 41472 41481 := section_ok (by decide +kernel)
  have v8_120 : Span (zone (leafCheck 8) 8) 41481 41483 := section_ok (by decide +kernel)
  have v8_121 : Span (zone (leafCheck 8) 8) 41483 41485 := section_ok (by decide +kernel)
  have v8_122 : Span (zone (leafCheck 8) 8) 41485 41515 := section_ok (by decide +kernel)
  have v8_123 : Span (zone (leafCheck 8) 8) 41515 41520 := section_ok (by decide +kernel)
  have v8_124 : Span (zone (leafCheck 8) 8) 41520 41522 := section_ok (by decide +kernel)
  have v8_125 : Span (zone (leafCheck 8) 8) 41522 41523 := section_ok (by decide +kernel)
  have v8_126 : Span (zone (leafCheck 8) 8) 41523 41524 := section_ok (by decide +kernel)
  have v8_127 : Span (zone (leafCheck 8) 8) 41524 42404 := section_ok (by decide +kernel)
  have v8_128 : Span (zone (leafCheck 8) 8) 42404 42650 := section_ok (by decide +kernel)
  have v8_129 : Span (zone (leafCheck 8) 8) 42650 42694 := section_ok (by decide +kernel)
  have v8_130 : Span (zone (leafCheck 8) 8) 42694 42733 := section_ok (by decide +kernel)
  have v8_131 : Span (zone (leafCheck 8) 8) 42733 42771 := section_ok (by decide +kernel)
  have v8_132 : Span (zone (leafCheck 8) 8) 42771 42807 := section_ok (by decide +kernel)
  have v8_133 : Span (zone (leafCheck 8) 8) 42807 42812 := section_ok (by decide +kernel)
  have v8_134 : Span (zone (leafCheck 8) 8) 42812 42847 := section_ok (by decide +kernel)
  have v8_135 : Span (zone (leafCheck 8) 8) 42847 42850 := section_ok (by decide +kernel)
  have v8_136 : Span (zone (leafCheck 8) 8) 42850 42882 := section_ok (by decide +kernel)
  have v8_137 : Span (zone (leafCheck 8) 8) 42882 42887 := section_ok (by decide +kernel)
  have v8_138 : Span (zone (leafCheck 8) 8) 42887 42889 := section_ok (by decide +kernel)
  have v8_139 : Span (zone (leafCheck 8) 8) 42889 42917 := section_ok (by decide +kernel)
  have v8_140 : Span (zone (leafCheck 8) 8) 42917 42925 := section_ok (by decide +kernel)
  have v8_141 : Span (zone (leafCheck 8) 8) 42925 42927 := section_ok (by decide +kernel)
  have v8_142 : Span (zone (leafCheck 8) 8) 42927 42929 := section_ok (by decide +kernel)
  have v8_143 : Span (zone (leafCheck 8) 8) 42929 42959 := section_ok (by decide +kernel)
  have v8_144 : Span (zone (leafCheck 8) 8) 42959 42964 := section_ok (by decide +kernel)
  have v8_145 : Span (zone (leafCheck 8) 8) 42964 42966 := section_ok (by decide +kernel)
  have v8_146 : Span (zone (leafCheck 8) 8) 42966 42967 := section_ok (by decide +kernel)
  have v8_147 : Span (zone (leafCheck 8) 8) 42967 42968 := section_ok (by decide +kernel)
  have v8_148 : Span (zone (leafCheck 8) 8) 42968 42996 := section_ok (by decide +kernel)
  have v8_149 : Span (zone (leafCheck 8) 8) 42996 43001 := section_ok (by decide +kernel)
  have v8_150 : Span (zone (leafCheck 8) 8) 43001 43003 := section_ok (by decide +kernel)
  have v8_151 : Span (zone (leafCheck 8) 8) 43003 43005 := section_ok (by decide +kernel)
  have v8_152 : Span (zone (leafCheck 8) 8) 43005 43006 := section_ok (by decide +kernel)
  have v8_153 : Span (zone (leafCheck 8) 8) 43006 43007 := section_ok (by decide +kernel)
  have v8_154 : Span (zone (leafCheck 8) 8) 43007 43887 := section_ok (by decide +kernel)
  have v8_155 : Span (zone (leafCheck 8) 8) 43887 44100 := section_ok (by decide +kernel)
  have v8_156 : Span (zone (leafCheck 8) 8) 44100 44175 := section_ok (by decide +kernel)
  have v8_157 : Span (zone (leafCheck 8) 8) 44175 44214 := section_ok (by decide +kernel)
  have v8_158 : Span (zone (leafCheck 8) 8) 44214 44250 := section_ok (by decide +kernel)
  have v8_159 : Span (zone (leafCheck 8) 8) 44250 44255 := section_ok (by decide +kernel)
  have v8_160 : Span (zone (leafCheck 8) 8) 44255 44290 := section_ok (by decide +kernel)
  have v8_161 : Span (zone (leafCheck 8) 8) 44290 44294 := section_ok (by decide +kernel)
  have v8_162 : Span (zone (leafCheck 8) 8) 44294 44327 := section_ok (by decide +kernel)
  have v8_163 : Span (zone (leafCheck 8) 8) 44327 44332 := section_ok (by decide +kernel)
  have v8_164 : Span (zone (leafCheck 8) 8) 44332 44334 := section_ok (by decide +kernel)
  have v8_165 : Span (zone (leafCheck 8) 8) 44334 44367 := section_ok (by decide +kernel)
  have v8_166 : Span (zone (leafCheck 8) 8) 44367 44370 := section_ok (by decide +kernel)
  have v8_167 : Span (zone (leafCheck 8) 8) 44370 44372 := section_ok (by decide +kernel)
  have v8_168 : Span (zone (leafCheck 8) 8) 44372 44373 := section_ok (by decide +kernel)
  have v8_169 : Span (zone (leafCheck 8) 8) 44373 44404 := section_ok (by decide +kernel)
  have v8_170 : Span (zone (leafCheck 8) 8) 44404 44408 := section_ok (by decide +kernel)
  have v8_171 : Span (zone (leafCheck 8) 8) 44408 44410 := section_ok (by decide +kernel)
  have v8_172 : Span (zone (leafCheck 8) 8) 44410 44411 := section_ok (by decide +kernel)
  have v8_173 : Span (zone (leafCheck 8) 8) 44411 44412 := section_ok (by decide +kernel)
  have v8_174 : Span (zone (leafCheck 8) 8) 44412 44441 := section_ok (by decide +kernel)
  have v8_175 : Span (zone (leafCheck 8) 8) 44441 44446 := section_ok (by decide +kernel)
  have v8_176 : Span (zone (leafCheck 8) 8) 44446 44448 := section_ok (by decide +kernel)
  have v8_177 : Span (zone (leafCheck 8) 8) 44448 44449 := section_ok (by decide +kernel)
  have v8_178 : Span (zone (leafCheck 8) 8) 44449 44450 := section_ok (by decide +kernel)
  have v8_179 : Span (zone (leafCheck 8) 8) 44450 44451 := section_ok (by decide +kernel)
  have v8_180 : Span (zone (leafCheck 8) 8) 44451 44478 := section_ok (by decide +kernel)
  have v8_181 : Span (zone (leafCheck 8) 8) 44478 44483 := section_ok (by decide +kernel)
  have v8_182 : Span (zone (leafCheck 8) 8) 44483 44485 := section_ok (by decide +kernel)
  have v8_183 : Span (zone (leafCheck 8) 8) 44485 44487 := section_ok (by decide +kernel)
  have v8_184 : Span (zone (leafCheck 8) 8) 44487 44488 := section_ok (by decide +kernel)
  have v8_185 : Span (zone (leafCheck 8) 8) 44488 44489 := section_ok (by decide +kernel)
  have v8_186 : Span (zone (leafCheck 8) 8) 44489 44490 := section_ok (by decide +kernel)
  have v8_187 : Span (zone (leafCheck 8) 8) 44490 45339 := section_ok (by decide +kernel)
  have v8_188 : Span (zone (leafCheck 8) 8) 45339 45618 := section_ok (by decide +kernel)
  have v8_189 : Span (zone (leafCheck 8) 8) 45618 45659 := section_ok (by decide +kernel)
  have v8_190 : Span (zone (leafCheck 8) 8) 45659 45697 := section_ok (by decide +kernel)
  have v8_191 : Span (zone (leafCheck 8) 8) 45697 45731 := section_ok (by decide +kernel)
  have v8_192 : Span (zone (leafCheck 8) 8) 45731 45738 := section_ok (by decide +kernel)
  have v8_193 : Span (zone (leafCheck 8) 8) 45738 45772 := section_ok (by decide +kernel)
  have v8_194 : Span (zone (leafCheck 8) 8) 45772 45776 := section_ok (by decide +kernel)
  have v8_195 : Span (zone (leafCheck 8) 8) 45776 45778 := section_ok (by decide +kernel)
  have v8_196 : Span (zone (leafCheck 8) 8) 45778 45811 := section_ok (by decide +kernel)
  have v8_197 : Span (zone (leafCheck 8) 8) 45811 45815 := section_ok (by decide +kernel)
  have v8_198 : Span (zone (leafCheck 8) 8) 45815 45817 := section_ok (by decide +kernel)
  have v8_199 : Span (zone (leafCheck 8) 8) 45817 45849 := section_ok (by decide +kernel)
  have v8_200 : Span (zone (leafCheck 8) 8) 45849 45853 := section_ok (by decide +kernel)
  have v8_201 : Span (zone (leafCheck 8) 8) 45853 45855 := section_ok (by decide +kernel)
  have v8_202 : Span (zone (leafCheck 8) 8) 45855 45856 := section_ok (by decide +kernel)
  have v8_203 : Span (zone (leafCheck 8) 8) 45856 45886 := section_ok (by decide +kernel)
  have v8_204 : Span (zone (leafCheck 8) 8) 45886 45890 := section_ok (by decide +kernel)
  have v8_205 : Span (zone (leafCheck 8) 8) 45890 45892 := section_ok (by decide +kernel)
  have v8_206 : Span (zone (leafCheck 8) 8) 45892 45893 := section_ok (by decide +kernel)
  have v8_207 : Span (zone (leafCheck 8) 8) 45893 45894 := section_ok (by decide +kernel)
  have v8_208 : Span (zone (leafCheck 8) 8) 45894 45895 := section_ok (by decide +kernel)
  have v8_209 : Span (zone (leafCheck 8) 8) 45895 45923 := section_ok (by decide +kernel)
  have v8_210 : Span (zone (leafCheck 8) 8) 45923 45928 := section_ok (by decide +kernel)
  have v8_211 : Span (zone (leafCheck 8) 8) 45928 45930 := section_ok (by decide +kernel)
  have v8_212 : Span (zone (leafCheck 8) 8) 45930 45931 := section_ok (by decide +kernel)
  have v8_213 : Span (zone (leafCheck 8) 8) 45931 45932 := section_ok (by decide +kernel)
  have v8_214 : Span (zone (leafCheck 8) 8) 45932 45933 := section_ok (by decide +kernel)
  have v8_215 : Span (zone (leafCheck 8) 8) 45933 45934 := section_ok (by decide +kernel)
  have v8_216 : Span (zone (leafCheck 8) 8) 45934 45958 := section_ok (by decide +kernel)
  have v8_217 : Span (zone (leafCheck 8) 8) 45958 45965 := section_ok (by decide +kernel)
  have v8_218 : Span (zone (leafCheck 8) 8) 45965 45967 := section_ok (by decide +kernel)
  have v8_219 : Span (zone (leafCheck 8) 8) 45967 45969 := section_ok (by decide +kernel)
  have v8_220 : Span (zone (leafCheck 8) 8) 45969 45970 := section_ok (by decide +kernel)
  have v8_221 : Span (zone (leafCheck 8) 8) 45970 45971 := section_ok (by decide +kernel)
  have v8_222 : Span (zone (leafCheck 8) 8) 45971 45972 := section_ok (by decide +kernel)
  have v8_223 : Span (zone (leafCheck 8) 8) 45972 45973 := section_ok (by decide +kernel)
  have v8_224 : Span (zone (leafCheck 8) 8) 45973 45974 := section_ok (by decide +kernel)
  have v8_225 : Span (zone (leafCheck 8) 8) 45974 46854 := section_ok (by decide +kernel)
  have v8_226 : Span (zone (leafCheck 8) 8) 46854 47105 := section_ok (by decide +kernel)
  have v8_227 : Span (zone (leafCheck 8) 8) 47105 47144 := section_ok (by decide +kernel)
  have v8_228 : Span (zone (leafCheck 8) 8) 47144 47182 := section_ok (by decide +kernel)
  have v8_229 : Span (zone (leafCheck 8) 8) 47182 47218 := section_ok (by decide +kernel)
  have v8_230 : Span (zone (leafCheck 8) 8) 47218 47221 := section_ok (by decide +kernel)
  have v8_231 : Span (zone (leafCheck 8) 8) 47221 47255 := section_ok (by decide +kernel)
  have v8_232 : Span (zone (leafCheck 8) 8) 47255 47259 := section_ok (by decide +kernel)
  have v8_233 : Span (zone (leafCheck 8) 8) 47259 47261 := section_ok (by decide +kernel)
  have v8_234 : Span (zone (leafCheck 8) 8) 47261 47294 := section_ok (by decide +kernel)
  have v8_235 : Span (zone (leafCheck 8) 8) 47294 47297 := section_ok (by decide +kernel)
  have v8_236 : Span (zone (leafCheck 8) 8) 47297 47299 := section_ok (by decide +kernel)
  have v8_237 : Span (zone (leafCheck 8) 8) 47299 47300 := section_ok (by decide +kernel)
  have v8_238 : Span (zone (leafCheck 8) 8) 47300 47332 := section_ok (by decide +kernel)
  have v8_239 : Span (zone (leafCheck 8) 8) 47332 47335 := section_ok (by decide +kernel)
  have v8_240 : Span (zone (leafCheck 8) 8) 47335 47337 := section_ok (by decide +kernel)
  have v8_241 : Span (zone (leafCheck 8) 8) 47337 47338 := section_ok (by decide +kernel)
  have v8_242 : Span (zone (leafCheck 8) 8) 47338 47339 := section_ok (by decide +kernel)
  have v8_243 : Span (zone (leafCheck 8) 8) 47339 47369 := section_ok (by decide +kernel)
  have v8_244 : Span (zone (leafCheck 8) 8) 47369 47373 := section_ok (by decide +kernel)
  have v8_245 : Span (zone (leafCheck 8) 8) 47373 47375 := section_ok (by decide +kernel)
  have v8_246 : Span (zone (leafCheck 8) 8) 47375 47376 := section_ok (by decide +kernel)
  have v8_247 : Span (zone (leafCheck 8) 8) 47376 47377 := section_ok (by decide +kernel)
  have v8_248 : Span (zone (leafCheck 8) 8) 47377 47378 := section_ok (by decide +kernel)
  have v8_249 : Span (zone (leafCheck 8) 8) 47378 47405 := section_ok (by decide +kernel)
  have v8_250 : Span (zone (leafCheck 8) 8) 47405 47410 := section_ok (by decide +kernel)
  have v8_251 : Span (zone (leafCheck 8) 8) 47410 47412 := section_ok (by decide +kernel)
  have v8_252 : Span (zone (leafCheck 8) 8) 47412 47413 := section_ok (by decide +kernel)
  have v8_253 : Span (zone (leafCheck 8) 8) 47413 47414 := section_ok (by decide +kernel)
  have v8_254 : Span (zone (leafCheck 8) 8) 47414 47415 := section_ok (by decide +kernel)
  have v8_255 : Span (zone (leafCheck 8) 8) 47415 47416 := section_ok (by decide +kernel)
  have v8_256 : Span (zone (leafCheck 8) 8) 47416 47417 := section_ok (by decide +kernel)
  have v8_257 : Span (zone (leafCheck 8) 8) 47417 47418 := section_ok (by decide +kernel)
  have v8_258 : Span (zone (leafCheck 8) 8) 47418 47448 := section_ok (by decide +kernel)
  have v8_259 : Span (zone (leafCheck 8) 8) 47448 47450 := section_ok (by decide +kernel)
  have v8_260 : Span (zone (leafCheck 8) 8) 47450 47451 := section_ok (by decide +kernel)
  have v8_261 : Span (zone (leafCheck 8) 8) 47451 47452 := section_ok (by decide +kernel)
  have v8_262 : Span (zone (leafCheck 8) 8) 47452 47453 := section_ok (by decide +kernel)
  have v8_263 : Span (zone (leafCheck 8) 8) 47453 47454 := section_ok (by decide +kernel)
  have v8_264 : Span (zone (leafCheck 8) 8) 47454 47455 := section_ok (by decide +kernel)
  have v8_265 : Span (zone (leafCheck 8) 8) 47455 47456 := section_ok (by decide +kernel)
  have v8_266 : Span (zone (leafCheck 8) 8) 47456 47457 := section_ok (by decide +kernel)
  have v8_267 : Span (zone (leafCheck 8) 8) 47457 48337 := section_ok (by decide +kernel)
  have v8_268 : Span (zone (leafCheck 8) 8) 48337 48627 := section_ok (by decide +kernel)
  have v8_269 : Span (zone (leafCheck 8) 8) 48627 48666 := section_ok (by decide +kernel)
  have v8_270 : Span (zone (leafCheck 8) 8) 48666 48703 := section_ok (by decide +kernel)
  have v8_271 : Span (zone (leafCheck 8) 8) 48703 48705 := section_ok (by decide +kernel)
  have v8_272 : Span (zone (leafCheck 8) 8) 48705 48741 := section_ok (by decide +kernel)
  have v8_273 : Span (zone (leafCheck 8) 8) 48741 48743 := section_ok (by decide +kernel)
  have v8_274 : Span (zone (leafCheck 8) 8) 48743 48744 := section_ok (by decide +kernel)
  have v8_275 : Span (zone (leafCheck 8) 8) 48744 48778 := section_ok (by decide +kernel)
  have v8_276 : Span (zone (leafCheck 8) 8) 48778 48781 := section_ok (by decide +kernel)
  have v8_277 : Span (zone (leafCheck 8) 8) 48781 48782 := section_ok (by decide +kernel)
  have v8_278 : Span (zone (leafCheck 8) 8) 48782 48783 := section_ok (by decide +kernel)
  have v8_279 : Span (zone (leafCheck 8) 8) 48783 48815 := section_ok (by decide +kernel)
  have v8_280 : Span (zone (leafCheck 8) 8) 48815 48818 := section_ok (by decide +kernel)
  have v8_281 : Span (zone (leafCheck 8) 8) 48818 48820 := section_ok (by decide +kernel)
  have v8_282 : Span (zone (leafCheck 8) 8) 48820 48821 := section_ok (by decide +kernel)
  have v8_283 : Span (zone (leafCheck 8) 8) 48821 48822 := section_ok (by decide +kernel)
  have v8_284 : Span (zone (leafCheck 8) 8) 48822 48852 := section_ok (by decide +kernel)
  have v8_285 : Span (zone (leafCheck 8) 8) 48852 48856 := section_ok (by decide +kernel)
  have v8_286 : Span (zone (leafCheck 8) 8) 48856 48858 := section_ok (by decide +kernel)
  have v8_287 : Span (zone (leafCheck 8) 8) 48858 48859 := section_ok (by decide +kernel)
  have v8_288 : Span (zone (leafCheck 8) 8) 48859 48860 := section_ok (by decide +kernel)
  have v8_289 : Span (zone (leafCheck 8) 8) 48860 48861 := section_ok (by decide +kernel)
  have v8_290 : Span (zone (leafCheck 8) 8) 48861 48862 := section_ok (by decide +kernel)
  have v8_291 : Span (zone (leafCheck 8) 8) 48862 48894 := section_ok (by decide +kernel)
  have v8_292 : Span (zone (leafCheck 8) 8) 48894 48896 := section_ok (by decide +kernel)
  have v8_293 : Span (zone (leafCheck 8) 8) 48896 48897 := section_ok (by decide +kernel)
  have v8_294 : Span (zone (leafCheck 8) 8) 48897 48898 := section_ok (by decide +kernel)
  have v8_295 : Span (zone (leafCheck 8) 8) 48898 48899 := section_ok (by decide +kernel)
  have v8_296 : Span (zone (leafCheck 8) 8) 48899 48900 := section_ok (by decide +kernel)
  have v8_297 : Span (zone (leafCheck 8) 8) 48900 48901 := section_ok (by decide +kernel)
  have v8_298 : Span (zone (leafCheck 8) 8) 48901 48932 := section_ok (by decide +kernel)
  have v8_299 : Span (zone (leafCheck 8) 8) 48932 48934 := section_ok (by decide +kernel)
  have v8_300 : Span (zone (leafCheck 8) 8) 48934 48935 := section_ok (by decide +kernel)
  have v8_301 : Span (zone (leafCheck 8) 8) 48935 48936 := section_ok (by decide +kernel)
  have v8_302 : Span (zone (leafCheck 8) 8) 48936 48937 := section_ok (by decide +kernel)
  have v8_303 : Span (zone (leafCheck 8) 8) 48937 48938 := section_ok (by decide +kernel)
  have v8_304 : Span (zone (leafCheck 8) 8) 48938 48939 := section_ok (by decide +kernel)
  have v8_305 : Span (zone (leafCheck 8) 8) 48939 48940 := section_ok (by decide +kernel)
  have v8_306 : Span (zone (leafCheck 8) 8) 48940 49820 := section_ok (by decide +kernel)
  have v8_307 : Span (zone (leafCheck 8) 8) 49820 50149 := section_ok (by decide +kernel)
  have v8_308 : Span (zone (leafCheck 8) 8) 50149 50187 := section_ok (by decide +kernel)
  have v8_309 : Span (zone (leafCheck 8) 8) 50187 50223 := section_ok (by decide +kernel)
  have v8_310 : Span (zone (leafCheck 8) 8) 50223 50226 := section_ok (by decide +kernel)
  have v8_311 : Span (zone (leafCheck 8) 8) 50226 50227 := section_ok (by decide +kernel)
  have v8_312 : Span (zone (leafCheck 8) 8) 50227 50262 := section_ok (by decide +kernel)
  have v8_313 : Span (zone (leafCheck 8) 8) 50262 50264 := section_ok (by decide +kernel)
  have v8_314 : Span (zone (leafCheck 8) 8) 50264 50265 := section_ok (by decide +kernel)
  have v8_315 : Span (zone (leafCheck 8) 8) 50265 50266 := section_ok (by decide +kernel)
  have v8_316 : Span (zone (leafCheck 8) 8) 50266 50299 := section_ok (by decide +kernel)
  have v8_317 : Span (zone (leafCheck 8) 8) 50299 50302 := section_ok (by decide +kernel)
  have v8_318 : Span (zone (leafCheck 8) 8) 50302 50303 := section_ok (by decide +kernel)
  have v8_319 : Span (zone (leafCheck 8) 8) 50303 50304 := section_ok (by decide +kernel)
  have v8_320 : Span (zone (leafCheck 8) 8) 50304 50305 := section_ok (by decide +kernel)
  have v8_321 : Span (zone (leafCheck 8) 8) 50305 50336 := section_ok (by decide +kernel)
  have v8_322 : Span (zone (leafCheck 8) 8) 50336 50340 := section_ok (by decide +kernel)
  have v8_323 : Span (zone (leafCheck 8) 8) 50340 50341 := section_ok (by decide +kernel)
  have v8_324 : Span (zone (leafCheck 8) 8) 50341 50342 := section_ok (by decide +kernel)
  have v8_325 : Span (zone (leafCheck 8) 8) 50342 50343 := section_ok (by decide +kernel)
  have v8_326 : Span (zone (leafCheck 8) 8) 50343 50344 := section_ok (by decide +kernel)
  have v8_327 : Span (zone (leafCheck 8) 8) 50344 50345 := section_ok (by decide +kernel)
  have v8_328 : Span (zone (leafCheck 8) 8) 50345 50377 := section_ok (by decide +kernel)
  have v8_329 : Span (zone (leafCheck 8) 8) 50377 50379 := section_ok (by decide +kernel)
  have v8_330 : Span (zone (leafCheck 8) 8) 50379 50380 := section_ok (by decide +kernel)
  have v8_331 : Span (zone (leafCheck 8) 8) 50380 50381 := section_ok (by decide +kernel)
  have v8_332 : Span (zone (leafCheck 8) 8) 50381 50382 := section_ok (by decide +kernel)
  have v8_333 : Span (zone (leafCheck 8) 8) 50382 50383 := section_ok (by decide +kernel)
  have v8_334 : Span (zone (leafCheck 8) 8) 50383 50384 := section_ok (by decide +kernel)
  have v8_335 : Span (zone (leafCheck 8) 8) 50384 50415 := section_ok (by decide +kernel)
  have v8_336 : Span (zone (leafCheck 8) 8) 50415 50417 := section_ok (by decide +kernel)
  have v8_337 : Span (zone (leafCheck 8) 8) 50417 50418 := section_ok (by decide +kernel)
  have v8_338 : Span (zone (leafCheck 8) 8) 50418 50419 := section_ok (by decide +kernel)
  have v8_339 : Span (zone (leafCheck 8) 8) 50419 50420 := section_ok (by decide +kernel)
  have v8_340 : Span (zone (leafCheck 8) 8) 50420 50421 := section_ok (by decide +kernel)
  have v8_341 : Span (zone (leafCheck 8) 8) 50421 50422 := section_ok (by decide +kernel)
  have v8_342 : Span (zone (leafCheck 8) 8) 50422 50423 := section_ok (by decide +kernel)
  have v8_343 : Span (zone (leafCheck 8) 8) 50423 51303 := section_ok (by decide +kernel)
  have v8_344 : Span (zone (leafCheck 8) 8) 51303 51748 := section_ok (by decide +kernel)
  have v8_345 : Span (zone (leafCheck 8) 8) 51748 51785 := section_ok (by decide +kernel)
  have v8_346 : Span (zone (leafCheck 8) 8) 51785 51787 := section_ok (by decide +kernel)
  have v8_347 : Span (zone (leafCheck 8) 8) 51787 51788 := section_ok (by decide +kernel)
  have v8_348 : Span (zone (leafCheck 8) 8) 51788 51824 := section_ok (by decide +kernel)
  have v8_349 : Span (zone (leafCheck 8) 8) 51824 51826 := section_ok (by decide +kernel)
  have v8_350 : Span (zone (leafCheck 8) 8) 51826 51827 := section_ok (by decide +kernel)
  have v8_351 : Span (zone (leafCheck 8) 8) 51827 51828 := section_ok (by decide +kernel)
  have v8_352 : Span (zone (leafCheck 8) 8) 51828 51863 := section_ok (by decide +kernel)
  have v8_353 : Span (zone (leafCheck 8) 8) 51863 51864 := section_ok (by decide +kernel)
  have v8_354 : Span (zone (leafCheck 8) 8) 51864 51865 := section_ok (by decide +kernel)
  have v8_355 : Span (zone (leafCheck 8) 8) 51865 51866 := section_ok (by decide +kernel)
  have v8_356 : Span (zone (leafCheck 8) 8) 51866 51867 := section_ok (by decide +kernel)
  have v8_357 : Span (zone (leafCheck 8) 8) 51867 51901 := section_ok (by decide +kernel)
  have v8_358 : Span (zone (leafCheck 8) 8) 51901 51902 := section_ok (by decide +kernel)
  have v8_359 : Span (zone (leafCheck 8) 8) 51902 51903 := section_ok (by decide +kernel)
  have v8_360 : Span (zone (leafCheck 8) 8) 51903 51904 := section_ok (by decide +kernel)
  have v8_361 : Span (zone (leafCheck 8) 8) 51904 51905 := section_ok (by decide +kernel)
  have v8_362 : Span (zone (leafCheck 8) 8) 51905 51906 := section_ok (by decide +kernel)
  have v8_363 : Span (zone (leafCheck 8) 8) 51906 52786 := section_ok (by decide +kernel)
  have v8_364 : Span (zone (leafCheck 8) 8) 52786 53271 := section_ok (by decide +kernel)
  have v8_365 : Span (zone (leafCheck 8) 8) 53271 53308 := section_ok (by decide +kernel)
  have v8_366 : Span (zone (leafCheck 8) 8) 53308 53310 := section_ok (by decide +kernel)
  have v8_367 : Span (zone (leafCheck 8) 8) 53310 53346 := section_ok (by decide +kernel)
  have v8_368 : Span (zone (leafCheck 8) 8) 53346 53348 := section_ok (by decide +kernel)
  have v8_369 : Span (zone (leafCheck 8) 8) 53348 53349 := section_ok (by decide +kernel)
  have v8_370 : Span (zone (leafCheck 8) 8) 53349 53350 := section_ok (by decide +kernel)
  have v8_371 : Span (zone (leafCheck 8) 8) 53350 53385 := section_ok (by decide +kernel)
  have v8_372 : Span (zone (leafCheck 8) 8) 53385 53386 := section_ok (by decide +kernel)
  have v8_373 : Span (zone (leafCheck 8) 8) 53386 53387 := section_ok (by decide +kernel)
  have v8_374 : Span (zone (leafCheck 8) 8) 53387 53388 := section_ok (by decide +kernel)
  have v8_375 : Span (zone (leafCheck 8) 8) 53388 53389 := section_ok (by decide +kernel)
  have v8_376 : Span (zone (leafCheck 8) 8) 53389 54269 := section_ok (by decide +kernel)
  have v8_377 : Span (zone (leafCheck 8) 8) 54269 54871 := section_ok (by decide +kernel)
  have v8_378 : Span (zone (leafCheck 8) 8) 54871 54872 := section_ok (by decide +kernel)
  exact (together (together (together (together (together (together (together (together v8_0 v8_1) (together v8_2 (together v8_3 v8_4))) (together (together v8_5 (together v8_6 v8_7)) (together v8_8 (together v8_9 v8_10)))) (together (together (together v8_11 (together v8_12 v8_13)) (together v8_14 (together v8_15 v8_16))) (together (together v8_17 (together v8_18 v8_19)) (together v8_20 (together v8_21 v8_22))))) (together (together (together (together v8_23 (together v8_24 v8_25)) (together v8_26 (together v8_27 v8_28))) (together (together v8_29 (together v8_30 v8_31)) (together v8_32 (together v8_33 v8_34)))) (together (together (together v8_35 (together v8_36 v8_37)) (together v8_38 (together v8_39 v8_40))) (together (together v8_41 (together v8_42 v8_43)) (together v8_44 (together v8_45 v8_46)))))) (together (together (together (together (together v8_47 v8_48) (together v8_49 (together v8_50 v8_51))) (together (together v8_52 (together v8_53 v8_54)) (together v8_55 (together v8_56 v8_57)))) (together (together (together v8_58 (together v8_59 v8_60)) (together v8_61 (together v8_62 v8_63))) (together (together v8_64 (together v8_65 v8_66)) (together v8_67 (together v8_68 v8_69))))) (together (together (together (together v8_70 (together v8_71 v8_72)) (together v8_73 (together v8_74 v8_75))) (together (together v8_76 (together v8_77 v8_78)) (together v8_79 (together v8_80 v8_81)))) (together (together (together v8_82 (together v8_83 v8_84)) (together v8_85 (together v8_86 v8_87))) (together (together v8_88 (together v8_89 v8_90)) (together v8_91 (together v8_92 v8_93))))))) (together (together (together (together (together (together v8_94 v8_95) (together v8_96 (together v8_97 v8_98))) (together (together v8_99 (together v8_100 v8_101)) (together v8_102 (together v8_103 v8_104)))) (together (together (together v8_105 (together v8_106 v8_107)) (together v8_108 (together v8_109 v8_110))) (together (together v8_111 (together v8_112 v8_113)) (together v8_114 (together v8_115 v8_116))))) (together (together (together (together v8_117 (together v8_118 v8_119)) (together v8_120 (together v8_121 v8_122))) (together (together v8_123 (together v8_124 v8_125)) (together v8_126 (together v8_127 v8_128)))) (together (together (together v8_129 (together v8_130 v8_131)) (together v8_132 (together v8_133 v8_134))) (together (together v8_135 (together v8_136 v8_137)) (together v8_138 (together v8_139 v8_140)))))) (together (together (together (together (together v8_141 (together v8_142 v8_143)) (together v8_144 (together v8_145 v8_146))) (together (together v8_147 (together v8_148 v8_149)) (together v8_150 (together v8_151 v8_152)))) (together (together (together v8_153 (together v8_154 v8_155)) (together v8_156 (together v8_157 v8_158))) (together (together v8_159 (together v8_160 v8_161)) (together v8_162 (together v8_163 v8_164))))) (together (together (together (together v8_165 (together v8_166 v8_167)) (together v8_168 (together v8_169 v8_170))) (together (together v8_171 (together v8_172 v8_173)) (together v8_174 (together v8_175 v8_176)))) (together (together (together v8_177 (together v8_178 v8_179)) (together v8_180 (together v8_181 v8_182))) (together (together v8_183 (together v8_184 v8_185)) (together v8_186 (together v8_187 v8_188)))))))) (together (together (together (together (together (together (together v8_189 v8_190) (together v8_191 (together v8_192 v8_193))) (together (together v8_194 (together v8_195 v8_196)) (together v8_197 (together v8_198 v8_199)))) (together (together (together v8_200 (together v8_201 v8_202)) (together v8_203 (together v8_204 v8_205))) (together (together v8_206 (together v8_207 v8_208)) (together v8_209 (together v8_210 v8_211))))) (together (together (together (together v8_212 (together v8_213 v8_214)) (together v8_215 (together v8_216 v8_217))) (together (together v8_218 (together v8_219 v8_220)) (together v8_221 (together v8_222 v8_223)))) (together (together (together v8_224 (together v8_225 v8_226)) (together v8_227 (together v8_228 v8_229))) (together (together v8_230 (together v8_231 v8_232)) (together v8_233 (together v8_234 v8_235)))))) (together (together (together (together (together v8_236 (together v8_237 v8_238)) (together v8_239 (together v8_240 v8_241))) (together (together v8_242 (together v8_243 v8_244)) (together v8_245 (together v8_246 v8_247)))) (together (together (together v8_248 (together v8_249 v8_250)) (together v8_251 (together v8_252 v8_253))) (together (together v8_254 (together v8_255 v8_256)) (together v8_257 (together v8_258 v8_259))))) (together (together (together (together v8_260 (together v8_261 v8_262)) (together v8_263 (together v8_264 v8_265))) (together (together v8_266 (together v8_267 v8_268)) (together v8_269 (together v8_270 v8_271)))) (together (together (together v8_272 (together v8_273 v8_274)) (together v8_275 (together v8_276 v8_277))) (together (together v8_278 (together v8_279 v8_280)) (together v8_281 (together v8_282 v8_283))))))) (together (together (together (together (together (together v8_284 v8_285) (together v8_286 (together v8_287 v8_288))) (together (together v8_289 (together v8_290 v8_291)) (together v8_292 (together v8_293 v8_294)))) (together (together (together v8_295 (together v8_296 v8_297)) (together v8_298 (together v8_299 v8_300))) (together (together v8_301 (together v8_302 v8_303)) (together v8_304 (together v8_305 v8_306))))) (together (together (together (together v8_307 (together v8_308 v8_309)) (together v8_310 (together v8_311 v8_312))) (together (together v8_313 (together v8_314 v8_315)) (together v8_316 (together v8_317 v8_318)))) (together (together (together v8_319 (together v8_320 v8_321)) (together v8_322 (together v8_323 v8_324))) (together (together v8_325 (together v8_326 v8_327)) (together v8_328 (together v8_329 v8_330)))))) (together (together (together (together (together v8_331 (together v8_332 v8_333)) (together v8_334 (together v8_335 v8_336))) (together (together v8_337 (together v8_338 v8_339)) (together v8_340 (together v8_341 v8_342)))) (together (together (together v8_343 (together v8_344 v8_345)) (together v8_346 (together v8_347 v8_348))) (together (together v8_349 (together v8_350 v8_351)) (together v8_352 (together v8_353 v8_354))))) (together (together (together (together v8_355 (together v8_356 v8_357)) (together v8_358 (together v8_359 v8_360))) (together (together v8_361 (together v8_362 v8_363)) (together v8_364 (together v8_365 v8_366)))) (together (together (together v8_367 (together v8_368 v8_369)) (together v8_370 (together v8_371 v8_372))) (together (together v8_373 (together v8_374 v8_375)) (together v8_376 (together v8_377 v8_378)))))))))

end TernaryDoudna.Bits

namespace TernaryDoudna
open Bits

theorem digit_checked {k m : ℕ} (h : m < 3^k) : digitSum k m = wt m := by
  induction k generalizing m with
  | zero =>
    have hm : m=0 := by rw [pow_zero] at h;omega
    rw [digitSum,hm,wt_zero]
  | succ k ih =>
    rw [digitSum,wt_step]
    split
    · rename_i hu
      rw [Nat.mod_eq_of_lt (by omega : m<3), Nat.div_eq_of_lt (by omega),wt_zero,Nat.add_zero]
    rw [pow_succ] at h
    rw [ih ((Nat.div_lt_iff_lt_mul (by decide : 0<3)).mpr h)]

theorem leaf_sound {d n : ℕ} {f : ℕ → ℕ} (hf : Rule f) (hn : 91<n) (hsize : n < 3^40)
    (hw : wt n = d+1) (hc : leafCheck d n = true) : f n ≠ n := by
  intro he
  rw [leafCheck,digit_checked hsize,hw,if_neg (by omega)] at hc
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at hc
  obtain ⟨⟨⟨hpair,ht⟩,hp⟩,hne⟩ := hc
  let y := recover 8 n
  have hq : y.map qp = y.map q := List.map_inj_left.mpr fun _ hi =>
    qp_eq (of_decide_eq_true (List.all_eq_true.mp ht _ hi))
  rw [hq] at hp
  exact hne (inj hf (pos_pos _) (by omega) ((inverse hf _ hpair).trans (hp.trans he.symm)))

theorem low_degrees {f : ℕ → ℕ} (hf : Rule f) {n : ℕ} (hn : 91 < n) (h3 : ¬3 ∣ n)
    (hd : 3 ≤ n.primeFactorsList.length) (hd' : n.primeFactorsList.length ≤ 8)
    (hw : (Nat.digits 3 n).sum = n.primeFactorsList.length+1) : f n ≠ n := by
  intro he
  have hc : ∀ d, 3 ≤ d → d ≤ 8 →
      Span (zone (leafCheck d) d) 0 (1444*(lastRow d+1)) := by
    intro d hv hv'
    interval_cases d
    · exact checked3
    · exact checked4
    · exact checked5
    · exact checked6
    · exact checked7
    · exact checked8
  have he' := fixed_row hf (by omega) h3 he (by omega) (by omega)
  have hu : ∀ d, 3 ≤ d → d ≤ 8 → lastRow d ≤ 37 := by
    intro d hv hv'
    interval_cases d <;> decide
  have hs : n < 3^40 := (Nat.lt_pow_succ_log_self (by decide : 1<3) n).trans_le
    (Nat.pow_le_pow_right (by decide) (by have := hu _ hd hd';omega))
  exact leaf_sound hf hn hs hw (cover hf (by omega) h3 he rfl hd hd' hw (hc _ hd hd')) he

end TernaryDoudna

namespace TernaryDoudna
open OMA.S_oeis_a364958

theorem registered : Rule a := by
  intro n hn
  have hl := Nat.pow_log_le_self 3 (x:=n) (by omega)
  constructor
  · intro hx
    have hpow : n = 3^Nat.log 3 n := by omega
    exact (congrArg a hpow).trans
      ((Semiprime.recurrenceFacts.2.2.1 _).trans hpow.symm)
  intro hx
  obtain ⟨p,hp,hv,hm⟩ := Semiprime.recurrenceFacts.2.2.2 n _ hn rfl hx
  change p.Prime ∧ p ≠ 3 ∧ ∀ i, 0 < i → i < n → a i ≠ p * a (n - 3^Nat.log 3 n) at hp
  constructor
  · exact ⟨⟨p,hp.1,hp.2.1,hv⟩,by rw [hv];exact hp.2.2⟩
  · rintro v ⟨⟨q,hq,h3,hv'⟩,hnew⟩
    rw [hv,hv']
    rw [hv'] at hnew
    apply Nat.mul_le_mul_right
    apply hm
    exact ⟨hq,h3,hnew⟩

end TernaryDoudna

theorem OMA.solution : OMA.R_oeis_a364958_R3.H1 := by
  intro n hn h3 d _e hd hu _ _hw _
  exact TernaryDoudna.low_degrees TernaryDoudna.registered hn h3 hd hu _hw
