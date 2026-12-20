import OMAReductions.R_oeis_a325480_R1
import Mathlib

/-!
# A325480, lengths 3 to 20: maximality of the listed terms

Let `m ∈ S n`, `3 ≤ n ≤ 20`. As in the reduction of the lengths 21 to 39, every prime `p ≤ n`
divides an entry of the window and a prime `p > n` divides at most one entry, so at least `π(n)`
entries are `n`-smooth (`a325480h2_swb`).

* Bound. If two smooth entries are at distance at most `2`, Størmer's theorem for the primes up
  to `19` (Lehmer's method, the Pell equation table below, taken from our proof of
  oeis-a034878.R1.H1.R1.H1.R1.H1: `X^2 - 1` is `19`-smooth only for `X ≤ 23718421`) bounds them
  by `23718420`. Otherwise the smooth entries are at least `3` apart; counting shows this
  happens only for `n = 4, 10, 16` with smooth entries exactly at the positions `0, 3, 6, ...`.
  If `3 ∣ m`, dividing by `3` gives two consecutive smooth numbers. If not, the odd entries
  among them are `{5, 7, 11, 13}`-units (`{2}`-units for `n = 4`) that differ by `6` or `12` and
  have disjoint prime supports, so two of them are prime powers `p^a + d = q^b`; each such
  equation is excluded beyond small exponents by a congruence certificate. So `m ≤ 35577630`.
* Finite part. A dense window contains two smooth entries `x < y ≤ x + 3`. We walk through
  all `19`-smooth `x ≤ 35577650`: either none of `x + 1, x + 2, x + 3` is `19`-smooth, or
  `x ≤ 1715`, or for every prime level `P ≤ 19` fewer than `π(P)` of the integers in
  `[x - 18, x + 20)` are `P`-smooth. Windows with `m ≤ 1715` are counted exactly with a sliding
  window; the seven dense windows above the listed terms have too many prime divisors.
-/

open Finset OMA.S_oeis_a325480

theorem a325480h2_small_dvd {p n : ℕ} (m : ℕ) (hp : 0 < p) (hle : p ≤ n) :
    ∃ j < n, p ∣ m + j := by
  by_cases hz : m % p = 0
  · exact ⟨0, by omega, by simpa using Nat.dvd_of_mod_eq_zero hz⟩
  · refine ⟨p - m%p, by have := Nat.mod_lt m hp; omega, m / p + 1, ?_⟩
    have h := Nat.mod_add_div m p
    have hlt := Nat.mod_lt m hp
    rw [Nat.mul_add, Nat.mul_one]
    omega

theorem a325480h2_large_unique {m n p i j : ℕ} (hnp : n ≤ p) (hi : i<n) (hj : j<n)
    (hpi : p ∣ m+i) (hpj : p ∣ m+j) : i=j := by
  have h {x y : ℕ} (hx : x < y) (hy : y < n) (hpx : p ∣ m+x) (hpy : p ∣ m+y) : False := by
    have hd := Nat.dvd_sub hpy hpx
    have he : (m+y) - (m+x) = y-x := by omega
    rw [he] at hd
    have := Nat.le_of_dvd (by omega : 0 < y-x) hd
    omega
  by_contra ne
  rcases lt_or_gt_of_ne ne with hh | hh
  · exact h hh hj hpi hpj
  · exact h hh hi hpj hpi

theorem a325480h2_swb {m n : ℕ} (hm : m ∈ S n) :
    ((range (n+1)).filter Nat.Prime).card ≤ ((range n).filter (fun j => (∀ p ∈ (m+j).primeFactors, p ≤ n))).card := by
  obtain ⟨hmpos, hcard⟩ := hm
  let P := (∏ j ∈ range n, (m+j)).primeFactors
  have hp0 : (∏ j ∈ range n, (m+j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by intros;omega)
  have inc {p j : ℕ} (hj : j < n) (hp : p ∈ (m+j).primeFactors) : p ∈ P := by
    apply Nat.mem_primeFactors.mpr
    exact ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans
      (Finset.dvd_prod_of_mem (fun j => m+j) (mem_range.mpr hj)), hp0⟩
  have hsmall : (range (n+1)).filter Nat.Prime ⊆ P.filter (· ≤ n) := by
    intro p hp
    obtain ⟨hpn, hprime⟩ := mem_filter.mp hp
    have hle : p ≤ n := by have := mem_range.mp hpn; omega
    obtain ⟨j,hj,hd⟩ := a325480h2_small_dvd m hprime.pos hle
    exact mem_filter.mpr ⟨inc hj (Nat.mem_primeFactors.mpr ⟨hprime,hd,by omega⟩), hle⟩
  let bad := (range n).filter (fun j => ¬(∀ p ∈ (m+j).primeFactors, p ≤ n))
  have he (j : bad) : ∃ p, p ∈ (m+j.val).primeFactors ∧ n < p := by
    have hn := (mem_filter.mp j.property).2
    change ¬ (∀ p ∈ (m+j.val).primeFactors, p ≤ n) at hn
    push Not at hn
    exact hn
  choose f hf using he
  let g (j : bad) : P.filter (fun p => ¬p ≤ n) :=
    ⟨f j, mem_filter.mpr ⟨inc (mem_range.mp (mem_filter.mp j.property).1) (hf j).1,
      Nat.not_le.mpr (hf j).2⟩⟩
  have hg : Function.Injective g := by
    intro i j e
    apply Subtype.ext
    have eq : f i = f j := congrArg Subtype.val e
    exact a325480h2_large_unique (hf i).2.le (mem_range.mp (mem_filter.mp i.property).1)
      (mem_range.mp (mem_filter.mp j.property).1)
      (Nat.dvd_of_mem_primeFactors (hf i).1) (eq ▸ Nat.dvd_of_mem_primeFactors (hf j).1)
  have hbad := Finset.card_le_card_of_injective hg
  have hs := Finset.card_le_card hsmall
  have ht := Finset.card_filter_add_card_filter_not (s := range n) (fun j => (∀ p ∈ (m+j).primeFactors, p ≤ n))
  have hv := Finset.card_filter_add_card_filter_not (s := P) (fun p => p ≤ n)
  change P.card ≤ n at hcard
  change bad.card ≤ _ at hbad
  change _ + bad.card = _ at ht
  rw [Finset.card_range] at ht
  omega

theorem a325480h2_pcs {m n : ℕ} (hm : m ∈ S n) :
    n.primeCounting ≤ ((range n).filter (fun j => (∀ p ∈ (m+j).primeFactors, p ≤ n))).card := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact a325480h2_swb hm

/-- A set of naturals in `[lo, lo + L)` whose elements are pairwise at least `G` apart. -/
theorem a325480h2_sparse (G : ℕ) (hG : 0 < G) (S : Finset ℕ) (lo L : ℕ)
    (hS : ∀ a ∈ S, lo ≤ a ∧ a < lo + L) (hgap : ∀ a ∈ S, ∀ b ∈ S, a < b → a + G ≤ b) :
    S.card ≤ (L + G - 1) / G := by
  have h := card_le_card_of_injOn (s := S) (t := range ((L + G - 1) / G)) (fun a => (a - lo) / G)
    (by
      intro a ha
      have := hS a ha
      simp only [coe_range, Set.mem_Iio]
      apply Nat.div_lt_of_lt_mul
      have : L + G - 1 = (L + G - 1) / G * G + (L + G - 1) % G := (Nat.div_add_mod' _ _).symm
      have := Nat.mod_lt (L + G - 1) hG
      rw [Nat.mul_comm]; omega)
    (by
      intro a ha b hb hab
      simp only at hab
      by_contra hne
      have ha' := hS a ha
      have hb' := hS b hb
      rcases lt_or_gt_of_ne hne with h | h
      · have := hgap a ha b hb h
        have : (a - lo) / G + 1 ≤ (b - lo) / G := by
          rw [show b - lo = (a - lo) + G + (b - a - G) by omega, Nat.add_assoc,
            Nat.add_comm G, ← Nat.add_assoc]
          rw [Nat.add_div_right _ hG]
          have := Nat.div_le_div_right (c := G) (show a - lo ≤ a - lo + (b - a - G) by omega)
          omega
        omega
      · have := hgap b hb a ha h
        have : (b - lo) / G + 1 ≤ (a - lo) / G := by
          rw [show a - lo = (b - lo) + G + (a - b - G) by omega, Nat.add_assoc,
            Nat.add_comm G, ← Nat.add_assoc]
          rw [Nat.add_div_right _ hG]
          have := Nat.div_le_div_right (c := G) (show b - lo ≤ b - lo + (a - b - G) by omega)
          omega
        omega)
  simpa using h

/-- Pairwise `3`-separated subsets of `range n` with more than `(n+1)/3` elements, `3 ∣ n - 1`,
contain every multiple of `3` below `n`. -/
theorem a325480h2_ap (A : Finset ℕ) (n : ℕ) (hA : A ⊆ range n)
    (hgap : ∀ a ∈ A, ∀ b ∈ A, a < b → a + 3 ≤ b) (hn : n % 3 = 1) (hc : (n + 1) / 3 < A.card)
    (k : ℕ) (hk : 3 * k < n) : 3 * k ∈ A := by
  by_contra h
  have h1 := a325480h2_sparse 3 (by norm_num) (A.filter (· < 3 * k)) 0 (3 * k)
    (by intro a ha; rw [mem_filter] at ha; omega)
    (by intro a ha b hb hab; exact hgap a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
  have h2 := a325480h2_sparse 3 (by norm_num) (A.filter (fun a => ¬ a < 3 * k)) (3 * k + 1)
    (n - 3 * k - 1)
    (by
      intro a ha
      rw [mem_filter] at ha
      have := mem_range.mp (hA ha.1)
      have : a ≠ 3 * k := fun e => h (e ▸ ha.1)
      omega)
    (by intro a ha b hb hab; exact hgap a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
  have h3 := Finset.card_filter_add_card_filter_not (s := A) (fun a => a < 3 * k)
  omega

/-- Divide out the factor `q` as long as possible (the first argument is fuel). -/
def a325480h2_st_strip (q : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | f + 1, n => if n % q = 0 then a325480h2_st_strip q f (n / q) else n

/-- The part of `n` coprime to all primes up to `19`. -/
def a325480h2_st_cof (n : ℕ) : ℕ :=
  a325480h2_st_strip 19 n (a325480h2_st_strip 17 n (a325480h2_st_strip 13 n (a325480h2_st_strip 11 n
    (a325480h2_st_strip 7 n (a325480h2_st_strip 5 n (a325480h2_st_strip 3 n (a325480h2_st_strip 2 n n)))))))

/-- Coordinates of the `k`-th power of `x1 + y1 √D`. -/
def a325480h2_st_pw (D x1 y1 : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 => match a325480h2_st_pw D x1 y1 k with
    | (a, b) => (a * x1 + D * b * y1, a * y1 + b * x1)

/-- Trial division primality test. -/
def a325480h2_st_primeB (n : ℕ) : Bool :=
  2 ≤ n && (List.range n).all (fun q => q < 2 || n < q * q || n % q != 0)

/-- `n` has a divisor in `[2, n)`. -/
def a325480h2_st_hasDiv (n : ℕ) : Bool :=
  (List.range n).any (fun q => 2 ≤ q && n % q == 0)

/-- Power residue certificate `(p, l, r)` showing that `x1 + y1 √D` is not a `p`-th power. -/
def a325480h2_st_cert (D x1 y1 p : ℕ) (c : ℕ × ℕ × ℕ) : Bool :=
  c.1 == p && a325480h2_st_primeB c.2.1 && (c.2.1 - 1) % p == 0 &&
    (c.2.2 * c.2.2) % c.2.1 == D % c.2.1 &&
    ((x1 + y1 * c.2.2) % c.2.1) ^ ((c.2.1 - 1) / p) % c.2.1 != 1

/-- Certificate that `x1 + y1 √D` is the fundamental solution. -/
def a325480h2_st_fund (D x1 y1 s2 s3 B : ℕ) (cs : List (ℕ × ℕ × ℕ)) : Bool :=
  2 * s2 * s2 < x1 + 1 && x1 + 1 < 2 * (s2 + 1) * (s2 + 1) &&
  4 * s3 * s3 * s3 < x1 + 3 * s3 && x1 + 3 * (s3 + 1) < 4 * (s3 + 1) * (s3 + 1) * (s3 + 1) &&
  x1 * x1 < (D + 1) ^ (B + 1) &&
  (List.range (B + 1)).all (fun p => p < 5 || a325480h2_st_hasDiv p || cs.any (a325480h2_st_cert D x1 y1 p))

def a325480h2_st_M : List ℕ := [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 27, 35, 49]

/-- All per-`D` checks. -/
def a325480h2_st_ok (D x1 y1 s2 s3 B : ℕ) (cs : List (ℕ × ℕ × ℕ)) : Bool :=
  x1 * x1 == D * y1 * y1 + 1 && 2 ≤ x1 && a325480h2_st_fund D x1 y1 s2 s3 B cs &&
  a325480h2_st_M.all (fun d => a325480h2_st_cof (a325480h2_st_pw D x1 y1 d).2 != 1) &&
  (List.range 11).all (fun k =>
    a325480h2_st_cof (a325480h2_st_pw D x1 y1 k).2 != 1 || (a325480h2_st_pw D x1 y1 k).1 ≤ 23718421)

/-- Subset products of a list. -/
def a325480h2_st_sp : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => a325480h2_st_sp ps ++ (a325480h2_st_sp ps).map (fun d => p * d)

/-- One step of `U_{j+2} = 2 c U_{j+1} - U_j` modulo `q`. -/
def a325480h2_st_f (q c : ℕ) (s : ℕ × ℕ) : ℕ × ℕ := (s.2, (2 * c * s.2 + (q - 1) * s.1) % q)

/-- A period of the sequence `a325480h2_st_f` started at `(0, 1)`. -/
def a325480h2_st_per (q c : ℕ) : ℕ :=
  ((List.range (2 * q)).find? (fun j =>
    ((a325480h2_st_f q c)^[j + 1] (0, 1)).1 == 0 && ((a325480h2_st_f q c)^[j + 1] (0, 1)).2 == 1)).getD 0 + 1

/-- Lehmer's lemma for `q`, `c`: `U_d(c)` is a unit mod `q` for primes `d ≥ 23`. -/
def a325480h2_st_uchk (q c : ℕ) : Bool :=
  ((a325480h2_st_f q c)^[a325480h2_st_per q c] (0, 1)).1 == 0 &&
  ((a325480h2_st_f q c)^[a325480h2_st_per q c] (0, 1)).2 == 1 &&
  (List.range (a325480h2_st_per q c + 1)).all (fun e => e < 23 || a325480h2_st_per q c % e != 0 || a325480h2_st_hasDiv e) &&
  (List.range (a325480h2_st_per q c)).all (fun j =>
    Nat.gcd j (a325480h2_st_per q c) != 1 || ((a325480h2_st_f q c)^[j] (0, 1)).1 != 0)

/-- Smoothness: all prime factors are at most `19`. -/
def a325480h2_st_sm (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 19

theorem a325480h2_st_sm_of_dvd {m n : ℕ} (h : m ∣ n) (hn : a325480h2_st_sm n) : a325480h2_st_sm m :=
  fun p hp hpm => hn p hp (hpm.trans h)

theorem a325480h2_st_mem_P (p : ℕ) (hp : p.Prime) (h : p ≤ 19) :
    p ∈ [2, 3, 5, 7, 11, 13, 17, 19] := by
  have := hp.two_le
  interval_cases p <;> first | decide | (exfalso; norm_num at hp)

theorem a325480h2_st_strip_dvd (q : ℕ) : ∀ f n : ℕ, a325480h2_st_strip q f n ∣ n
  | 0, n => by simp [a325480h2_st_strip]
  | f + 1, n => by
    simp only [a325480h2_st_strip]
    split_ifs with h
    · exact (a325480h2_st_strip_dvd q f (n / q)).trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h))
    · exact dvd_rfl

theorem a325480h2_st_strip_ndvd (q : ℕ) (hq : 2 ≤ q) :
    ∀ f n : ℕ, 0 < n → n ≤ f → ¬ q ∣ a325480h2_st_strip q f n
  | 0, n, h0, hf => by omega
  | f + 1, n, h0, hf => by
    simp only [a325480h2_st_strip]
    split_ifs with h
    · have hqn : q ≤ n := Nat.le_of_dvd h0 (Nat.dvd_of_mod_eq_zero h)
      have h1 : 0 < n / q := Nat.div_pos hqn (by omega)
      have h2 : n / q < n := Nat.div_lt_self h0 (by omega)
      exact a325480h2_st_strip_ndvd q hq f (n / q) h1 (by omega)
    · exact fun hd => h (Nat.mod_eq_zero_of_dvd hd)

theorem a325480h2_st_fold (n : ℕ) (hn : 0 < n) : ∀ (qs : List ℕ) (m : ℕ), (∀ q ∈ qs, 2 ≤ q) →
    m ∣ n → 0 < m →
    qs.foldl (fun m q => a325480h2_st_strip q n m) m ∣ m ∧
    0 < qs.foldl (fun m q => a325480h2_st_strip q n m) m ∧
    ∀ q ∈ qs, ¬ q ∣ qs.foldl (fun m q => a325480h2_st_strip q n m) m
  | [], m, _, _, hm0 => by simp [hm0]
  | q :: qs, m, hq, hmn, hm0 => by
    simp only [List.foldl_cons]
    have d1 := a325480h2_st_strip_dvd q n m
    have p1 : 0 < a325480h2_st_strip q n m := Nat.pos_of_dvd_of_pos d1 hm0
    have n1 := a325480h2_st_strip_ndvd q (hq q (by simp)) n m hm0 (Nat.le_of_dvd hn hmn)
    obtain ⟨d2, p2, n2⟩ := a325480h2_st_fold n hn qs (a325480h2_st_strip q n m)
      (fun q' h => hq q' (by simp [h])) (d1.trans hmn) p1
    refine ⟨d2.trans d1, p2, ?_⟩
    intro q' hq'
    rcases List.mem_cons.1 hq' with rfl | h
    · exact fun h' => n1 (h'.trans d2)
    · exact n2 q' h

theorem a325480h2_st_cof_eq_one (n : ℕ) (hn : 0 < n) (hs : a325480h2_st_sm n) : a325480h2_st_cof n = 1 := by
  obtain ⟨d, -, nd⟩ := a325480h2_st_fold n hn [2, 3, 5, 7, 11, 13, 17, 19] n (by decide) dvd_rfl hn
  unfold a325480h2_st_cof
  by_contra hne
  have hp := Nat.minFac_prime hne
  have hpd := Nat.minFac_dvd ([2, 3, 5, 7, 11, 13, 17, 19].foldl (fun m q => a325480h2_st_strip q n m) n)
  exact nd _ (a325480h2_st_mem_P _ hp (hs _ hp (hpd.trans d))) hpd

theorem a325480h2_st_hasDiv_of_prime (p : ℕ) (hp : p.Prime) : a325480h2_st_hasDiv p = false := by
  unfold a325480h2_st_hasDiv
  rw [List.any_eq_false]
  intro q hq
  simp only [List.mem_range] at hq
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and]
  intro h2 hmod
  have := hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod)
  omega

theorem a325480h2_st_prime_of_primeB (n : ℕ) (h : a325480h2_st_primeB n = true) : n.Prime := by
  unfold a325480h2_st_primeB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h2, h⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm2 hms hmd => ?_⟩
  have hmm : m * m ≤ n := Nat.le_sqrt.1 hms
  have hmn : m < n := by nlinarith
  rcases h m hmn with (h' | h') | h'
  · omega
  · omega
  · exact h' (Nat.mod_eq_zero_of_dvd hmd)

theorem a325480h2_st_pw_succ (D x1 y1 k : ℕ) : a325480h2_st_pw D x1 y1 (k + 1) =
    ((a325480h2_st_pw D x1 y1 k).1 * x1 + D * (a325480h2_st_pw D x1 y1 k).2 * y1,
     (a325480h2_st_pw D x1 y1 k).1 * y1 + (a325480h2_st_pw D x1 y1 k).2 * x1) := rfl

theorem a325480h2_st_pw_add (D x1 y1 j : ℕ) : ∀ k, a325480h2_st_pw D x1 y1 (j + k) =
    ((a325480h2_st_pw D x1 y1 j).1 * (a325480h2_st_pw D x1 y1 k).1 +
      D * (a325480h2_st_pw D x1 y1 j).2 * (a325480h2_st_pw D x1 y1 k).2,
     (a325480h2_st_pw D x1 y1 j).1 * (a325480h2_st_pw D x1 y1 k).2 +
      (a325480h2_st_pw D x1 y1 j).2 * (a325480h2_st_pw D x1 y1 k).1)
  | 0 => by simp [a325480h2_st_pw]
  | k + 1 => by
    rw [← add_assoc, a325480h2_st_pw_succ, a325480h2_st_pw_add D x1 y1 j k, a325480h2_st_pw_succ]
    ext <;> simp only <;> ring

theorem a325480h2_st_pw_dvd (D x1 y1 d : ℕ) :
    ∀ e, (a325480h2_st_pw D x1 y1 d).2 ∣ (a325480h2_st_pw D x1 y1 (d * e)).2
  | 0 => by simp [a325480h2_st_pw]
  | e + 1 => by
    rw [Nat.mul_succ, a325480h2_st_pw_add]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left (a325480h2_st_pw_dvd D x1 y1 d e) _)

theorem a325480h2_st_pw_rec (D x1 y1 : ℕ) (h : x1 * x1 = D * y1 * y1 + 1) (k : ℕ) :
    (a325480h2_st_pw D x1 y1 (k + 2)).2 + (a325480h2_st_pw D x1 y1 k).2 =
      2 * x1 * (a325480h2_st_pw D x1 y1 (k + 1)).2 := by
  rw [a325480h2_st_pw_succ D x1 y1 (k + 1), a325480h2_st_pw_succ D x1 y1 k]
  dsimp only
  have : (a325480h2_st_pw D x1 y1 k).2 * (x1 * x1) =
      (a325480h2_st_pw D x1 y1 k).2 * (D * y1 * y1 + 1) := by rw [h]
  nlinarith [this]

theorem a325480h2_st_pw_two (D x1 y1 : ℕ) (hx : 2 ≤ x1) (k : ℕ) :
    2 * (a325480h2_st_pw D x1 y1 (k + 1)).2 ≤ (a325480h2_st_pw D x1 y1 (k + 2)).2 := by
  rw [a325480h2_st_pw_succ D x1 y1 (k + 1)]
  dsimp only
  nlinarith

theorem a325480h2_st_pw_ge (D x1 y1 : ℕ) (hx : 2 ≤ x1) : ∀ k, y1 ≤ (a325480h2_st_pw D x1 y1 (k + 1)).2
  | 0 => by simp [a325480h2_st_pw]
  | k + 1 => by
    show y1 ≤ (a325480h2_st_pw D x1 y1 (k + 2)).2
    have := a325480h2_st_pw_two D x1 y1 hx k
    have := a325480h2_st_pw_ge D x1 y1 hx k
    omega

theorem a325480h2_st_pow_eq (D x1 y1 : ℕ) (ε : Pell.Solution₁ (D : ℤ)) (hx : ε.x = x1)
    (hy : ε.y = y1) : ∀ k : ℕ, (ε ^ k).x = ((a325480h2_st_pw D x1 y1 k).1 : ℤ) ∧
      (ε ^ k).y = ((a325480h2_st_pw D x1 y1 k).2 : ℤ)
  | 0 => by simp [a325480h2_st_pw, Pell.Solution₁.x_one, Pell.Solution₁.y_one]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := a325480h2_st_pow_eq D x1 y1 ε hx hy k
    rw [pow_succ, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul, h1, h2, hx, hy, a325480h2_st_pw_succ]
    push_cast
    constructor <;> ring

theorem a325480h2_st_x_sq {d : ℤ} (ζ : Pell.Solution₁ d) : (ζ ^ 2).x = 2 * ζ.x ^ 2 - 1 := by
  rw [pow_two, Pell.Solution₁.x_mul]
  linear_combination (-1 : ℤ) * ζ.prop

theorem a325480h2_st_x_cube {d : ℤ} (ζ : Pell.Solution₁ d) :
    (ζ ^ 3).x = 4 * ζ.x ^ 3 - 3 * ζ.x := by
  rw [pow_succ, pow_two, Pell.Solution₁.x_mul, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
  linear_combination (-3 * ζ.x) * ζ.prop

theorem a325480h2_st_x_pow_ge {d : ℤ} (hd : 0 ≤ d) (ζ : Pell.Solution₁ d) (hx : 0 < ζ.x)
    (hy : 0 ≤ ζ.y) : ∀ k : ℕ, ζ.x ^ k ≤ (ζ ^ k).x ∧ 0 ≤ (ζ ^ k).y
  | 0 => by simp
  | k + 1 => by
    obtain ⟨h1, h2⟩ := a325480h2_st_x_pow_ge hd ζ hx hy k
    rw [pow_succ, pow_succ, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
    have h3 : 0 ≤ ζ.x ^ k := by positivity
    have h4 : 0 ≤ (ζ ^ k).x := h3.trans h1
    constructor
    · have := mul_le_mul_of_nonneg_right h1 hx.le
      have := mul_nonneg hd (mul_nonneg h2 hy)
      linarith
    · have := mul_nonneg h4 hy
      have := mul_nonneg h2 hx.le
      linarith

theorem a325480h2_st_cert_sound (D x1 y1 p : ℕ) (c : ℕ × ℕ × ℕ)
    (hc : a325480h2_st_cert D x1 y1 p c = true)
    (ζ : Pell.Solution₁ (D : ℤ)) (hx : (ζ ^ p).x = x1) (hy : (ζ ^ p).y = y1) : False := by
  obtain ⟨p', l, r⟩ := c
  unfold a325480h2_st_cert at hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨⟨-, hl⟩, hpl⟩, hr⟩, hne⟩ := hc
  have hl := a325480h2_st_prime_of_primeB l hl
  have := Fact.mk hl
  apply hne
  have hR : (r : ZMod l) * (r : ZMod l) = (D : ZMod l) := by
    have := (ZMod.natCast_eq_natCast_iff' (r * r) D l).2 hr
    push_cast at this
    simpa using this
  have hv : ∀ σ τ : Pell.Solution₁ (D : ℤ),
      ((σ * τ).x : ZMod l) + ((σ * τ).y : ZMod l) * (r : ZMod l) =
        ((σ.x : ZMod l) + (σ.y : ZMod l) * (r : ZMod l)) *
          ((τ.x : ZMod l) + (τ.y : ZMod l) * (r : ZMod l)) := by
    intro σ τ
    rw [Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
    push_cast
    linear_combination (-(σ.y : ZMod l) * (τ.y : ZMod l)) * hR
  have hpow : ∀ k : ℕ, ((ζ ^ k).x : ZMod l) + ((ζ ^ k).y : ZMod l) * (r : ZMod l) =
      ((ζ.x : ZMod l) + (ζ.y : ZMod l) * (r : ZMod l)) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, hv, ih, pow_succ]
  have hu : ((ζ.x : ZMod l) + (ζ.y : ZMod l) * (r : ZMod l)) ≠ 0 := by
    intro h0
    have h1 : ((ζ.x : ZMod l) + (ζ.y : ZMod l) * (r : ZMod l)) *
        ((ζ.x : ZMod l) - (ζ.y : ZMod l) * (r : ZMod l)) = 1 := by
      have := congrArg (fun z : ℤ => (z : ZMod l)) ζ.prop
      push_cast at this
      linear_combination this - (ζ.y : ZMod l) ^ 2 * hR
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hferm := ZMod.pow_card_sub_one_eq_one hu
  have hdiv : p ∣ l - 1 := Nat.dvd_of_mod_eq_zero hpl
  have key : ((x1 : ZMod l) + (y1 : ZMod l) * (r : ZMod l)) ^ ((l - 1) / p) = 1 := by
    have h := hpow p
    rw [hx, hy] at h
    push_cast at h
    rw [h, ← pow_mul, Nat.mul_div_cancel' hdiv, hferm]
  have hl1 : 1 < l := hl.one_lt
  have hcast : ((((x1 + y1 * r) % l) ^ ((l - 1) / p) % l : ℕ) : ZMod l) = ((1 : ℕ) : ZMod l) := by
    rw [ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_mod]
    push_cast
    exact key
  have := (ZMod.natCast_eq_natCast_iff' _ _ l).1 hcast
  rwa [Nat.mod_mod, Nat.mod_eq_of_lt hl1] at this

theorem a325480h2_st_not_pow (D x1 y1 s2 s3 B : ℕ) (cs : List (ℕ × ℕ × ℕ))
    (hf : a325480h2_st_fund D x1 y1 s2 s3 B cs = true)
    (ζ : Pell.Solution₁ (D : ℤ)) (hζx : 0 < ζ.x) (hζy : 0 < ζ.y) (p : ℕ) (hp : p.Prime)
    (hx : (ζ ^ p).x = x1) (hy : (ζ ^ p).y = y1) : False := by
  unfold a325480h2_st_fund at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, List.any_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨h2a, h2b⟩, h3a⟩, h3b⟩, hB⟩, hcs⟩ := hf
  have hp2 := hp.two_le
  rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p) with rfl | rfl | rfl | hp5
  · rw [a325480h2_st_x_sq] at hx
    have h2a' : (2 * s2 * s2 : ℤ) < x1 + 1 := by exact_mod_cast h2a
    have h2b' : (x1 + 1 : ℤ) < 2 * (s2 + 1) * (s2 + 1) := by exact_mod_cast h2b
    rcases le_or_gt ζ.x s2 with h | h
    · nlinarith
    · nlinarith
  · rw [a325480h2_st_x_cube] at hx
    have h3a' : (4 * s3 * s3 * s3 : ℤ) < x1 + 3 * s3 := by exact_mod_cast h3a
    have h3b' : (x1 + 3 * (s3 + 1) : ℤ) < 4 * (s3 + 1) * (s3 + 1) * (s3 + 1) := by
      exact_mod_cast h3b
    have hs0 : (0 : ℤ) ≤ s3 := by positivity
    rcases le_or_gt ζ.x s3 with h | h
    · have h1 : 0 ≤ (s3 - ζ.x : ℤ) := by linarith
      have h2 : 0 ≤ 4 * ((s3 : ℤ) ^ 2 + s3 * ζ.x + ζ.x ^ 2) - 3 := by nlinarith
      nlinarith [mul_nonneg h1 h2]
    · have h1 : 0 ≤ (ζ.x - (s3 + 1) : ℤ) := by linarith
      have h2 : 0 ≤ 4 * ((ζ.x : ℤ) ^ 2 + ζ.x * (s3 + 1) + (s3 + 1) ^ 2) - 3 := by nlinarith
      nlinarith [mul_nonneg h1 h2]
  · exact absurd hp (by norm_num)
  · by_cases hpB : p ≤ B
    · rcases hcs p (by omega) with (h | h) | ⟨c, -, hcert⟩
      · omega
      · rw [a325480h2_st_hasDiv_of_prime p hp] at h
        exact absurd h (by decide)
      · exact a325480h2_st_cert_sound D x1 y1 p c hcert ζ hx hy
    · have hd0 : (0 : ℤ) ≤ D := by positivity
      obtain ⟨hge, -⟩ := a325480h2_st_x_pow_ge hd0 ζ hζx hζy.le p
      have hsq : (D : ℤ) + 1 ≤ ζ.x ^ 2 := by
        have := ζ.prop_x
        have : (1 : ℤ) ≤ ζ.y ^ 2 := by nlinarith
        nlinarith
      have hB' : (x1 : ℤ) * x1 < ((D : ℤ) + 1) ^ (B + 1) := by exact_mod_cast hB
      have e1 : ((D : ℤ) + 1) ^ (B + 1) ≤ ((D : ℤ) + 1) ^ p :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have e2 : ((D : ℤ) + 1) ^ p ≤ (ζ.x ^ 2) ^ p := pow_le_pow_left₀ (by positivity) hsq p
      have e3 : (ζ.x ^ 2) ^ p = (ζ.x ^ p) ^ 2 := by ring
      have e4 : (ζ.x ^ p) ^ 2 ≤ (x1 : ℤ) ^ 2 := by
        rw [← hx]; exact pow_le_pow_left₀ (by positivity) hge 2
      nlinarith

theorem a325480h2_st_isFund (D x1 y1 s2 s3 B : ℕ) (cs : List (ℕ × ℕ × ℕ)) (hx1 : 2 ≤ x1)
    (hf : a325480h2_st_fund D x1 y1 s2 s3 B cs = true)
    (ε : Pell.Solution₁ (D : ℤ)) (hx : ε.x = x1) (hy : ε.y = y1) : Pell.IsFundamental ε := by
  have h1x : 1 < ε.x := by rw [hx]; exact_mod_cast hx1
  obtain ⟨η, hη⟩ := Pell.IsFundamental.exists_of_not_isSquare
    (Pell.Solution₁.d_pos_of_one_lt_x h1x) (Pell.Solution₁.d_nonsquare_of_one_lt_x h1x)
  obtain ⟨m, hm⟩ := hη.eq_pow_of_nonneg (by linarith) (by rw [hy]; positivity)
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · interval_cases m
    · rw [pow_zero] at hm
      rw [hm, Pell.Solution₁.x_one] at h1x
      exact absurd h1x (lt_irrefl _)
    · rw [pow_one] at hm
      rw [hm]; exact hη
  · exfalso
    have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    obtain ⟨t, ht⟩ := Nat.minFac_dvd m
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h, mul_zero] at ht; omega
      · exact h
    have hε : ε = (η ^ t) ^ m.minFac := by rw [hm, ← pow_mul, mul_comm, ← ht]
    have hζx : 0 < (η ^ t).x := Pell.Solution₁.x_pow_pos hη.x_pos t
    have hζy : 0 < (η ^ t).y := by
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      exact Pell.Solution₁.y_pow_succ_pos hη.x_pos hη.2.1 t'
    rw [hε] at hx hy
    exact a325480h2_st_not_pow D x1 y1 s2 s3 B cs hf (η ^ t) hζx hζy _ hp hx hy

theorem a325480h2_st_Ufin : [2, 3, 5, 7, 11, 13, 17, 19].all
    (fun q => (List.range q).all (fun c => a325480h2_st_uchk q c)) = true := by
  decide +kernel

theorem a325480h2_st_Mfin : (List.range 23).all (fun p => (List.range 11).all (fun k =>
    p * k < 11 || a325480h2_st_M.any (fun m => p * k % m == 0))) = true := by
  decide +kernel

theorem a325480h2_st_uchk_sound (q c : ℕ) (h : a325480h2_st_uchk q c = true) (d : ℕ) (hd : d.Prime)
    (hd23 : 23 ≤ d) : ((a325480h2_st_f q c)^[d] (0, 1)).1 ≠ 0 := by
  unfold a325480h2_st_uchk at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hT : 0 < a325480h2_st_per q c := by unfold a325480h2_st_per; omega
  have hper : Function.IsPeriodicPt (a325480h2_st_f q c) (a325480h2_st_per q c) (0, 1) := by
    unfold Function.IsPeriodicPt Function.IsFixedPt
    exact Prod.ext h1 h2
  have hcop : Nat.Coprime d (a325480h2_st_per q c) := by
    rw [Nat.Prime.coprime_iff_not_dvd hd]
    intro hdT
    rcases h3 d (by have := Nat.le_of_dvd hT hdT; omega) with (h | h) | h
    · omega
    · exact h (Nat.mod_eq_zero_of_dvd hdT)
    · rw [a325480h2_st_hasDiv_of_prime d hd] at h
      exact absurd h (by decide)
  rw [← hper.iterate_mod_apply]
  rcases h4 (d % a325480h2_st_per q c) (Nat.mod_lt _ hT) with h | h
  · exfalso
    apply h
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop
  · exact h

theorem a325480h2_st_iter (q c : ℕ) (hq : 2 ≤ q) (U : ℕ → ℕ) (x1 : ℕ) (hc : c = x1 % q)
    (h0 : U 0 = 0) (h1 : U 1 = 1) (hrec : ∀ j, U (j + 2) + U j = 2 * x1 * U (j + 1)) :
    ∀ j, (a325480h2_st_f q c)^[j] (0, 1) = (U j % q, U (j + 1) % q)
  | 0 => by simp [h0, h1, Nat.mod_eq_of_lt (by omega : 1 < q)]
  | j + 1 => by
    rw [Function.iterate_succ_apply', a325480h2_st_iter q c hq U x1 hc h0 h1 hrec j]
    unfold a325480h2_st_f
    refine Prod.ext rfl ?_
    show (2 * c * (U (j + 1) % q) + (q - 1) * (U j % q)) % q = U (j + 2) % q
    apply (ZMod.natCast_eq_natCast_iff' _ _ q).1
    have hrz : ((U (j + 2) : ℕ) : ZMod q) + (U j : ZMod q) =
        2 * (x1 : ZMod q) * (U (j + 1) : ZMod q) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod q) (hrec j)
    have hq1 : ((q - 1 : ℕ) : ZMod q) = -1 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self]
      simp
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hq1, ZMod.natCast_mod,
      ZMod.natCast_mod, hc, ZMod.natCast_mod]
    push_cast
    linear_combination -hrz

theorem a325480h2_st_big_prime (D x1 y1 : ℕ) (hpell : x1 * x1 = D * y1 * y1 + 1) (hx1 : 2 ≤ x1)
    (hy1 : 0 < y1) (d : ℕ) (hd : d.Prime) (hd23 : 23 ≤ d)
    (hs : a325480h2_st_sm (a325480h2_st_pw D x1 y1 d).2) : False := by
  set U : ℕ → ℕ := fun j => (a325480h2_st_pw D x1 y1 j).2 / y1 with hUdef
  have hdv : ∀ j, y1 ∣ (a325480h2_st_pw D x1 y1 j).2 := fun j => by
    have := a325480h2_st_pw_dvd D x1 y1 1 j
    rwa [one_mul, (show (a325480h2_st_pw D x1 y1 1).2 = y1 by simp [a325480h2_st_pw])] at this
  have hU : ∀ j, (a325480h2_st_pw D x1 y1 j).2 = y1 * U j := fun j =>
    (Nat.mul_div_cancel' (hdv j)).symm
  have hU0 : U 0 = 0 := by simp [U, a325480h2_st_pw]
  have hU1 : U 1 = 1 := by simp [U, a325480h2_st_pw, Nat.div_self hy1]
  have hUrec : ∀ j, U (j + 2) + U j = 2 * x1 * U (j + 1) := by
    intro j
    have := a325480h2_st_pw_rec D x1 y1 hpell j
    rw [hU, hU, hU] at this
    apply Nat.eq_of_mul_eq_mul_left hy1
    rw [mul_add, this]
    ring
  have hnd : ∀ q ∈ [2, 3, 5, 7, 11, 13, 17, 19], ¬ q ∣ U d := by
    intro q hq hqd
    have hq2 : 2 ≤ q := by simp at hq; omega
    have hchk : a325480h2_st_uchk q (x1 % q) = true :=
      List.all_eq_true.1 (List.all_eq_true.1 a325480h2_st_Ufin q hq) (x1 % q)
        (List.mem_range.2 (Nat.mod_lt _ (by omega)))
    have := a325480h2_st_uchk_sound q (x1 % q) hchk d hd hd23
    rw [a325480h2_st_iter q (x1 % q) hq2 U x1 rfl hU0 hU1 hUrec d] at this
    exact this (Nat.mod_eq_zero_of_dvd hqd)
  have hsU : a325480h2_st_sm (U d) := a325480h2_st_sm_of_dvd (by rw [hU]; exact dvd_mul_left _ _) hs
  have hUd1 : U d = 1 := by
    by_contra hne
    have hp := Nat.minFac_prime hne
    exact hnd _ (a325480h2_st_mem_P _ hp (hsU _ hp (Nat.minFac_dvd _))) (Nat.minFac_dvd _)
  have hge := a325480h2_st_pw_two D x1 y1 hx1 (d - 2)
  have hge2 := a325480h2_st_pw_ge D x1 y1 hx1 (d - 2)
  rw [show d - 2 + 2 = d by omega, hU d, hUd1] at hge
  omega

theorem a325480h2_st_Mlem (k : ℕ) (hk : 11 ≤ k) :
    ∃ d, d ∣ k ∧ (d ∈ a325480h2_st_M ∨ (d.Prime ∧ 23 ≤ d)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  have hk1 : k ≠ 1 := by omega
  have hp := Nat.minFac_prime hk1
  by_cases hp23 : 23 ≤ k.minFac
  · exact ⟨k.minFac, Nat.minFac_dvd k, Or.inr ⟨hp, hp23⟩⟩
  · obtain ⟨k', hk'⟩ := Nat.minFac_dvd k
    have hp2 := hp.two_le
    by_cases hk'11 : 11 ≤ k'
    · have hlt : k' < k := by rw [hk']; nlinarith
      obtain ⟨d, hd, hdM⟩ := ih k' hlt hk'11
      exact ⟨d, hd.trans (Dvd.intro_left _ hk'.symm), hdM⟩
    · have := List.all_eq_true.1 (List.all_eq_true.1 a325480h2_st_Mfin k.minFac
        (List.mem_range.2 (by omega))) k' (List.mem_range.2 (by omega))
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at this
      rcases this with h | ⟨m, hm, hmk⟩
      · rw [← hk'] at h; omega
      · exact ⟨m, by rw [hk']; exact Nat.dvd_of_mod_eq_zero hmk, Or.inl hm⟩

theorem a325480h2_st_sp_mem : ∀ (ps : List ℕ) (D : ℕ), (∀ p ∈ ps, 2 ≤ p) → Squarefree D →
    (∀ p, p.Prime → p ∣ D → p ∈ ps) → D ∈ a325480h2_st_sp ps
  | [], D, _, _, hD => by
    simp only [a325480h2_st_sp, List.mem_singleton]
    exact Nat.eq_one_iff_not_exists_prime_dvd.2 (fun p hp hpd => by simpa using hD p hp hpd)
  | p :: ps, D, hps, hsq, hD => by
    simp only [a325480h2_st_sp, List.mem_append, List.mem_map]
    by_cases hpD : p ∣ D
    · right
      obtain ⟨D', rfl⟩ := hpD
      refine ⟨D', a325480h2_st_sp_mem ps D' (fun q hq => hps q (List.mem_cons_of_mem _ hq))
        hsq.of_mul_right ?_, rfl⟩
      intro q hq hqD'
      rcases List.mem_cons.1 (hD q hq (dvd_mul_of_dvd_right hqD' p)) with rfl | h
      · exfalso
        have := Nat.isUnit_iff.1 (hsq q (mul_dvd_mul_left q hqD'))
        have := hps q (List.mem_cons_self ..)
        omega
      · exact h
    · left
      refine a325480h2_st_sp_mem ps D (fun q hq => hps q (List.mem_cons_of_mem _ hq)) hsq ?_
      intro q hq hqD
      rcases List.mem_cons.1 (hD q hq hqD) with rfl | h
      · exact absurd hqD hpD
      · exact h

theorem a325480h2_st_entry (D x1 y1 s2 s3 B : ℕ) (cs : List (ℕ × ℕ × ℕ))
    (h : a325480h2_st_ok D x1 y1 s2 s3 B cs = true) (x y : ℕ) (hy : 0 < y)
    (hxy : x ^ 2 = D * y ^ 2 + 1) (hs : a325480h2_st_sm y) : x ≤ 23718421 := by
  unfold a325480h2_st_ok at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hpell, hx1⟩, hf⟩, hM⟩, hK⟩ := h
  have hy1 : 0 < y1 := by
    rcases Nat.eq_zero_or_pos y1 with h | h
    · subst h; nlinarith
    · exact h
  have hpellz : ((x1 : ℤ)) ^ 2 - (D : ℤ) * (y1 : ℤ) ^ 2 = 1 := by
    have := congrArg (Nat.cast : ℕ → ℤ) hpell
    push_cast at this
    linear_combination this
  have hxyz : ((x : ℤ)) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = 1 := by
    have := congrArg (Nat.cast : ℕ → ℤ) hxy
    push_cast at this
    linear_combination this
  set ε : Pell.Solution₁ (D : ℤ) := Pell.Solution₁.mk x1 y1 hpellz with hεdef
  have hεx : ε.x = x1 := Pell.Solution₁.x_mk _ _ _
  have hεy : ε.y = y1 := Pell.Solution₁.y_mk _ _ _
  have hfund : Pell.IsFundamental ε := a325480h2_st_isFund D x1 y1 s2 s3 B cs hx1 hf ε hεx hεy
  set σ : Pell.Solution₁ (D : ℤ) := Pell.Solution₁.mk x y hxyz with hσdef
  have hσx : σ.x = x := Pell.Solution₁.x_mk _ _ _
  have hσy : σ.y = y := Pell.Solution₁.y_mk _ _ _
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; simp at hxy
    · exact h
  obtain ⟨k, hk⟩ := hfund.eq_pow_of_nonneg (by rw [hσx]; exact_mod_cast hx0)
    (by rw [hσy]; positivity)
  obtain ⟨hkx, hky⟩ := a325480h2_st_pow_eq D x1 y1 ε hεx hεy k
  rw [← hk, hσx] at hkx
  rw [← hk, hσy] at hky
  have hx' : x = (a325480h2_st_pw D x1 y1 k).1 := by exact_mod_cast hkx
  have hy' : y = (a325480h2_st_pw D x1 y1 k).2 := by exact_mod_cast hky
  have hk10 : k ≤ 10 := by
    by_contra hk11
    obtain ⟨d, ⟨e, rfl⟩, hd⟩ := a325480h2_st_Mlem k (by omega)
    have hsd : a325480h2_st_sm (a325480h2_st_pw D x1 y1 d).2 :=
      a325480h2_st_sm_of_dvd (a325480h2_st_pw_dvd D x1 y1 d e) (hy' ▸ hs)
    rcases hd with hdM | ⟨hdp, hd23⟩
    · apply hM d hdM
      apply a325480h2_st_cof_eq_one _ _ hsd
      have hd1 : 1 ≤ d := by
        rcases Nat.eq_zero_or_pos d with h0 | h0
        · rw [h0, zero_mul] at hk11; omega
        · exact h0
      have := a325480h2_st_pw_ge D x1 y1 hx1 (d - 1)
      rw [show d - 1 + 1 = d by omega] at this
      omega
    · exact a325480h2_st_big_prime D x1 y1 hpell hx1 hy1 d hdp hd23 hsd
  rcases hK k (by omega) with h | h
  · exact absurd (a325480h2_st_cof_eq_one _ (hy' ▸ hy) (hy' ▸ hs)) h
  · rw [hx']; exact h

def a325480h2_st_T : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (2, 3, 2, 1, 1, 2, []),
  (3, 2, 1, 1, 1, 1, []),
  (5, 9, 4, 2, 1, 2, []),
  (6, 5, 2, 1, 1, 1, []),
  (7, 8, 3, 2, 1, 2, []),
  (10, 19, 6, 3, 1, 2, []),
  (11, 10, 3, 2, 1, 1, []),
  (13, 649, 180, 18, 5, 4, []),
  (14, 15, 4, 2, 1, 2, []),
  (15, 4, 1, 1, 1, 1, []),
  (17, 33, 8, 4, 2, 2, []),
  (19, 170, 39, 9, 3, 3, []),
  (21, 55, 12, 5, 2, 2, []),
  (22, 197, 42, 9, 3, 3, []),
  (26, 51, 10, 5, 2, 2, []),
  (30, 11, 2, 2, 1, 1, []),
  (33, 23, 4, 3, 1, 1, []),
  (34, 35, 6, 4, 2, 2, []),
  (35, 6, 1, 1, 1, 1, []),
  (38, 37, 6, 4, 2, 1, []),
  (39, 25, 4, 3, 1, 1, []),
  (42, 13, 2, 2, 1, 1, []),
  (51, 50, 7, 5, 2, 1, []),
  (55, 89, 12, 6, 2, 2, []),
  (57, 151, 20, 8, 3, 2, []),
  (65, 129, 16, 8, 3, 2, []),
  (66, 65, 8, 5, 2, 1, []),
  (70, 251, 30, 11, 4, 2, []),
  (77, 351, 40, 13, 4, 2, []),
  (78, 53, 6, 5, 2, 1, []),
  (85, 285769, 30996, 378, 41, 5, [(5, 101, 40)]),
  (91, 1574, 165, 28, 7, 3, []),
  (95, 39, 4, 4, 2, 1, []),
  (102, 101, 10, 7, 3, 1, []),
  (105, 41, 4, 4, 2, 1, []),
  (110, 21, 2, 3, 1, 1, []),
  (114, 1025, 96, 22, 6, 2, []),
  (119, 120, 11, 7, 3, 2, []),
  (130, 6499, 570, 57, 11, 3, []),
  (133, 2588599, 224460, 1137, 86, 6, [(5, 11, 1)]),
  (143, 12, 1, 2, 1, 1, []),
  (154, 21295, 1716, 103, 17, 3, []),
  (165, 1079, 84, 23, 6, 2, []),
  (170, 339, 26, 13, 4, 2, []),
  (182, 27, 2, 3, 2, 1, []),
  (187, 1682, 123, 29, 7, 2, []),
  (190, 52021, 3774, 161, 23, 4, []),
  (195, 14, 1, 2, 1, 1, []),
  (209, 46551, 3220, 152, 22, 4, []),
  (210, 29, 2, 3, 2, 1, []),
  (221, 1665, 112, 28, 7, 2, []),
  (231, 76, 5, 6, 2, 1, []),
  (238, 11663, 756, 76, 14, 3, []),
  (247, 85292, 5427, 206, 27, 4, []),
  (255, 16, 1, 2, 1, 1, []),
  (266, 685, 42, 18, 5, 2, []),
  (273, 727, 44, 19, 5, 2, []),
  (285, 2431, 144, 34, 8, 2, []),
  (286, 561835, 33222, 530, 51, 4, []),
  (323, 18, 1, 3, 1, 1, []),
  (330, 109, 6, 7, 3, 1, []),
  (357, 3401, 180, 41, 9, 2, []),
  (374, 3365, 174, 41, 9, 2, []),
  (385, 95831, 4884, 218, 28, 3, []),
  (390, 79, 4, 6, 2, 1, []),
  (399, 20, 1, 3, 1, 1, []),
  (418, 33857, 1656, 130, 20, 3, []),
  (429, 1524095, 73584, 872, 72, 4, []),
  (442, 883, 42, 21, 6, 2, []),
  (455, 64, 3, 5, 2, 1, []),
  (462, 43, 2, 4, 2, 1, []),
  (494, 73035, 3286, 191, 26, 3, []),
  (510, 271, 12, 11, 4, 1, []),
  (546, 701, 30, 18, 5, 2, []),
  (561, 522785, 22072, 511, 50, 4, []),
  (570, 191, 8, 9, 3, 1, []),
  (595, 18514, 759, 96, 16, 3, []),
  (627, 626, 25, 17, 5, 1, []),
  (646, 305, 12, 12, 4, 1, []),
  (663, 103, 4, 7, 3, 1, []),
  (665, 13719, 532, 82, 15, 2, []),
  (714, 4115, 154, 45, 10, 2, []),
  (715, 75646, 2829, 194, 26, 3, []),
  (741, 7352695, 270108, 1917, 122, 4, []),
  (770, 111, 4, 7, 3, 1, []),
  (798, 113, 4, 7, 3, 1, []),
  (858, 703, 24, 18, 5, 1, []),
  (910, 181, 6, 9, 3, 1, []),
  (935, 1376, 45, 26, 7, 2, []),
  (969, 13588951, 436540, 2606, 150, 4, []),
  (1001, 1060905, 33532, 728, 64, 4, []),
  (1045, 456191, 14112, 477, 48, 3, []),
  (1105, 1623132289, 48828432, 28488, 740, 6, [(5, 11, 4)]),
  (1122, 67, 2, 5, 2, 1, []),
  (1155, 34, 1, 4, 2, 1, []),
  (1190, 69, 2, 5, 2, 1, []),
  (1235, 246, 7, 11, 4, 1, []),
  (1254, 362405, 10234, 425, 44, 3, []),
  (1309, 803170174072265, 22199221738044, 20039587, 58557, 9, [(5, 31, 10), (7, 29, 2)]),
  (1326, 2549, 70, 35, 8, 2, []),
  (1330, 1246589, 34182, 789, 67, 3, []),
  (1365, 25271, 684, 112, 18, 2, []),
  (1430, 13311, 352, 81, 14, 2, []),
  (1463, 153, 4, 8, 3, 1, []),
  (1482, 77, 2, 6, 2, 1, []),
  (1547, 118, 3, 7, 3, 1, []),
  (1615, 3284569, 81732, 1281, 93, 4, []),
  (1729, 44611924489705, 1072885712316, 4722918, 22342, 8, [(5, 71, 5), (7, 43, 3)]),
  (1785, 169, 4, 9, 3, 1, []),
  (1870, 19682191, 455148, 3137, 170, 4, []),
  (1938, 1937, 44, 31, 7, 1, []),
  (1995, 134, 3, 8, 3, 1, []),
  (2002, 11325887, 253128, 2379, 141, 4, []),
  (2090, 20481, 448, 101, 17, 2, []),
  (2145, 28159, 608, 118, 19, 2, []),
  (2210, 4419, 94, 47, 10, 2, []),
  (2261, 951, 20, 21, 6, 1, []),
  (2310, 769, 16, 19, 5, 1, []),
  (2431, 189161350676, 3836541735, 307539, 3616, 6, [(5, 61, 28)]),
  (2470, 2426111, 48816, 1101, 84, 3, []),
  (2618, 307, 6, 12, 4, 1, []),
  (2717, 417, 8, 14, 4, 1, []),
  (2730, 209, 4, 10, 3, 1, []),
  (2805, 74359, 1404, 192, 26, 2, []),
  (2926, 273337816949, 5053154310, 369687, 4088, 6, [(5, 71, 21)]),
  (3003, 274, 5, 11, 4, 1, []),
  (3094, 5499853978555, 98876026314, 1658290, 11119, 7, [(5, 11, 5), (7, 29, 7)]),
  (3135, 56, 1, 5, 2, 1, []),
  (3230, 341, 6, 13, 4, 1, []),
  (3315, 12494, 217, 79, 14, 2, []),
  (3458, 12349, 210, 78, 14, 2, []),
  (3553, 1308524604187890583, 21952515342262236, 808864823, 689033, 10, [(5, 31, 9), (7, 71, 28)]),
  (3570, 239, 4, 10, 3, 1, []),
  (3705, 126202751, 2073360, 7943, 315, 4, []),
  (3927, 188, 3, 9, 3, 1, []),
  (3990, 379, 6, 13, 4, 1, []),
  (4199, 324, 5, 12, 4, 1, []),
  (4290, 131, 2, 8, 3, 1, []),
  (4389, 265, 4, 11, 4, 1, []),
  (4522, 143687501, 2136750, 8476, 329, 4, []),
  (4641, 545, 8, 16, 5, 1, []),
  (4845, 6059722591, 87057432, 55044, 1148, 5, [(5, 31, 3)]),
  (4862, 90507, 1298, 212, 28, 2, []),
  (5005, 44268809311, 625742712, 148776, 2228, 5, [(5, 31, 13)]),
  (5187, 3457, 48, 41, 9, 1, []),
  (5434, 160161299, 2172690, 8948, 342, 4, []),
  (5610, 749, 10, 19, 5, 1, []),
  (6006, 155, 2, 8, 3, 1, []),
  (6270, 4751, 60, 48, 10, 1, []),
  (6545, 7040991, 87032, 1876, 120, 3, []),
  (6630, 21659, 266, 104, 17, 2, []),
  (6783, 3212, 39, 40, 9, 1, []),
  (7106, 6132769345, 72751848, 55374, 1153, 5, [(5, 31, 10)]),
  (7293, 38926601, 455820, 4411, 213, 3, []),
  (7315, 3079, 36, 39, 9, 1, []),
  (7410, 312131, 3626, 395, 42, 2, []),
  (7735, 672281, 7644, 579, 55, 2, []),
  (7854, 573035, 6466, 535, 52, 2, []),
  (8151, 693824, 7685, 588, 55, 2, []),
  (8398, 4046849, 44160, 1422, 100, 3, []),
  (8645, 402039, 4324, 448, 46, 2, []),
  (8778, 70643, 754, 187, 26, 2, []),
  (9282, 9827, 102, 70, 13, 2, []),
  (9690, 330751, 3360, 406, 43, 2, []),
  (10010, 2001, 20, 31, 7, 1, []),
  (10374, 375233585, 3684076, 13697, 454, 4, []),
  (10659, 11607650, 112431, 2409, 142, 3, []),
  (11305, 3732946479902359, 35108839958604, 43202699, 97723, 7, [(5, 61, 9), (7, 29, 13)]),
  (12155, 441, 4, 14, 4, 1, []),
  (12597, 117613940599, 1047913020, 242501, 3086, 5, [(5, 41, 16)]),
  (13090, 10002970781, 87429738, 70721, 1357, 4, []),
  (13566, 54296299, 466170, 5210, 238, 3, []),
  (13585, 284744536284158081, 2443011875875056, 377322498, 414443, 8, [(5, 71, 33), (7, 29, 10)]),
  (14586, 76398035, 632578, 6180, 267, 3, []),
  (14630, 2661, 22, 36, 8, 1, []),
  (15015, 3431, 28, 41, 9, 1, []),
  (15470, 1629109, 13098, 902, 74, 2, []),
  (16302, 178751, 1400, 298, 35, 2, []),
  (17017, 309651497, 2373732, 12442, 426, 4, []),
  (17290, 1975740088321, 15025617024, 993916, 7904, 5, [(5, 61, 24)]),
  (17765, 406081719, 3046708, 14249, 466, 4, []),
  (19019, 25397945, 184164, 3563, 185, 3, []),
  (19635, 1121, 8, 23, 6, 1, []),
  (20995, 8022285326366, 55365619647, 2002783, 12610, 5, [(5, 31, 15)]),
  (21318, 21317, 146, 103, 17, 1, []),
  (21945, 3004586089, 20282284, 38759, 909, 4, []),
  (22610, 6704529, 44588, 1830, 118, 3, []),
  (23205, 47721311, 313272, 4884, 228, 3, []),
  (24310, 1871, 12, 30, 7, 1, []),
  (24871, 13630705119495001, 86431430078700, 82555148, 150482, 7, [(5, 41, 5), (7, 43, 19)]),
  (25194, 659146766523725, 4152728739314, 18154156, 54824, 6, [(5, 11, 2)]),
  (25935, 3704, 23, 43, 9, 1, []),
  (27170, 989, 6, 22, 6, 1, []),
  (29393, 24676213226601, 143931733820, 3512564, 18340, 5, [(5, 11, 1)]),
  (30030, 4159, 24, 45, 10, 1, []),
  (33915, 28729, 156, 119, 19, 1, []),
  (34034, 2543376835, 13786506, 35660, 859, 4, []),
  (35530, 675192133598509, 3582034547094, 18373787, 55265, 6, [(5, 71, 32)]),
  (36465, 3434831542999, 17987356140, 1310502, 9504, 5, [(5, 31, 3)]),
  (38038, 5851, 30, 54, 11, 1, []),
  (39270, 1189, 6, 24, 6, 1, []),
  (40755, 54911, 272, 165, 23, 2, []),
  (41990, 1542263631, 7526372, 27769, 727, 3, []),
  (43890, 419, 2, 14, 4, 1, []),
  (46189, 18645756161036250254287160594778625, 86758237470381438680540739974304, 96555052071438111, 167047508687, 14, [(5, 41, 8), (7, 113, 56), (11, 67, 19), (13, 157, 38)]),
  (46410, 174929, 812, 295, 35, 2, []),
  (49742, 639556149, 2867590, 17882, 542, 3, []),
  (51051, 85433074, 378115, 6535, 277, 3, []),
  (51870, 911, 4, 21, 6, 1, []),
  (53295, 1616, 7, 28, 7, 1, []),
  (57057, 26753, 112, 115, 18, 1, []),
  (58786, 73449277081267567530205, 302935779463416243078, 191636735884, 26382088, 9, [(5, 31, 14), (7, 113, 34)]),
  (62985, 1952934569, 7781604, 31248, 787, 3, []),
  (67830, 4281108539, 16437862, 46266, 1022, 3, []),
  (72930, 4861, 18, 49, 10, 1, []),
  (74613, 22388341249, 81962400, 105802, 1775, 4, []),
  (81510, 571, 2, 16, 5, 1, []),
  (85085, 5235200293751, 17947617300, 1617899, 10938, 5, [(5, 71, 13)]),
  (88179, 1645377826, 5540935, 28682, 743, 3, []),
  (92378, 4863, 16, 49, 10, 1, []),
  (95095, 139371532209064, 451955039349, 8347800, 32661, 5, [(5, 31, 7)]),
  (102102, 5792513, 18128, 1701, 113, 2, []),
  (106590, 711673462721, 2179829576, 596520, 5624, 4, []),
  (114114, 1000697699, 2962330, 22368, 630, 3, []),
  (124355, 8181249, 23200, 2022, 126, 2, []),
  (125970, 5911528559, 16655828, 54366, 1139, 3, []),
  (138567, 10445385224, 28060445, 72268, 1377, 3, []),
  (146965, 2654547678719, 6924422688, 1152073, 8722, 4, []),
  (149226, 6463535, 16732, 1797, 117, 2, []),
  (170170, 24751, 60, 111, 18, 1, []),
  (176358, 8399, 20, 64, 12, 1, []),
  (190190, 1060841781, 2432522, 23030, 642, 3, []),
  (230945, 166960639, 347424, 9136, 346, 3, []),
  (248710, 11969, 24, 77, 14, 1, []),
  (255255, 1267111, 2508, 795, 68, 2, []),
  (277134, 309260470871734799, 587461632350660, 393230511, 426011, 6, [(5, 191, 39)]),
  (285285, 675770838945929, 1265202316188, 18381659, 55281, 5, [(5, 61, 7)]),
  (293930, 31580531711, 58250208, 125659, 1991, 3, []),
  (323323, 1419263, 2496, 842, 70, 2, []),
  (373065, 12016782337595881, 19674148336492, 77513812, 144292, 5, [(5, 131, 34)]),
  (440895, 664, 1, 18, 5, 1, []),
  (461890, 329540717427494949505030867131869, 484886176336583551028915219862, 12836290691385400, 43512733200, 11, [(5, 41, 5), (7, 29, 6), (11, 23, 2)]),
  (510510, 1429, 2, 26, 7, 1, []),
  (570570, 110385939091, 146136698, 234931, 3021, 3, []),
  (646646, 4874715, 6062, 1561, 106, 2, []),
  (692835, 122343358279, 146982452, 247329, 3127, 3, []),
  (746130, 1606818751, 1860200, 28344, 737, 3, []),
  (881790, 27890114251, 29700770, 118089, 1910, 3, []),
  (969969, 12231773852593716695, 12419683134452564, 2473031929, 1451475, 6, [(5, 41, 14)]),
  (1385670, 955652084469809, 811838987988, 21859232, 62050, 4, []),
  (1616615, 106932503404, 84102021, 231227, 2990, 3, []),
  (1939938, 60327312256690753, 43313178145496, 173676872, 247068, 5, [(5, 41, 8)]),
  (3233230, 4036903892227333959514032661739, 2245071156129804883433689038, 1420722332517394, 10030659149, 9, [(5, 61, 13), (7, 29, 7)]),
  (4849845, 888484511162249, 403446481020, 21077055, 60561, 4, []),
  (9699690, 69158780182494876719, 22205900901368228, 5880424312, 2585805, 5, [(5, 31, 10)])]

set_option maxRecDepth 100000 in
theorem a325480h2_st_T_ok : a325480h2_st_T.all (fun e => a325480h2_st_ok e.1 e.2.1 e.2.2.1 e.2.2.2.1
    e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2) = true := by
  decide +kernel

theorem a325480h2_st_Dcover : (a325480h2_st_sp [2, 3, 5, 7, 11, 13, 17, 19]).all
    (fun d => d == 1 || a325480h2_st_T.any (fun e => e.1 == d)) = true := by
  decide +kernel

theorem a325480h2_ecert (p q d A0 M T1 T2 : ℕ) (hT1 : 0 < T1) (hT2 : 0 < T2)
    (h1 : q ^ (A0 + T1) % M = q ^ A0 % M) (h2 : p ^ T2 % M = 1 % M)
    (hc : ∀ i < T1, ∀ j < T2, (p ^ j + d) % M ≠ q ^ (A0 + i) % M) :
    ∀ a b, p ^ a + d = q ^ b → b < A0 := by
  have hq : ∀ c, q ^ (A0 + c) % M = q ^ (A0 + c % T1) % M := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      rcases Nat.lt_or_ge c T1 with h | h
      · rw [Nat.mod_eq_of_lt h]
      · have e : A0 + c = (A0 + T1) + (c - T1) := by omega
        rw [e, pow_add, Nat.mul_mod, h1, ← Nat.mul_mod, ← pow_add, ih (c - T1) (by omega),
          Nat.mod_eq_sub_mod h]
  have hp : ∀ a, p ^ a % M = p ^ (a % T2) % M := by
    intro a
    have e : p ^ a = (p ^ T2) ^ (a / T2) * p ^ (a % T2) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [e, Nat.mul_mod, Nat.pow_mod, h2, ← Nat.pow_mod, one_pow, ← Nat.mul_mod, one_mul]
  intro a b h
  by_contra hb
  obtain ⟨c, rfl⟩ : ∃ c, b = A0 + c := ⟨b - A0, by omega⟩
  apply hc (c % T1) (Nat.mod_lt _ hT1) (a % T2) (Nat.mod_lt _ hT2)
  have : (p ^ a + d) % M = (p ^ (a % T2) + d) % M := by rw [Nat.add_mod, hp a, ← Nat.add_mod]
  rw [← this, h, hq c]
set_option maxRecDepth 100000 in
theorem a325480h2_e5_7_6 (a b : ℕ) (h : 5 ^ a + 6 = 7 ^ b) : 7 ^ b ≤ 2197 := by
  have hb := a325480h2_ecert 5 7 6 2 1421 7 42 (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide +kernel) a b h
  interval_cases b <;> norm_num

set_option maxRecDepth 100000 in
theorem a325480h2_e5_7_12 (a b : ℕ) (h : 5 ^ a + 12 = 7 ^ b) : 7 ^ b ≤ 2197 := by
  have hb := a325480h2_ecert 5 7 12 1 56 2 6 (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide +kernel) a b h
  interval_cases b <;> norm_num

set_option maxRecDepth 100000 in
theorem a325480h2_e5_11_6 (a b : ℕ) (h : 5 ^ a + 6 = 11 ^ b) : 11 ^ b ≤ 2197 := by
  have hb := a325480h2_ecert 5 11 6 2 11132 22 110 (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide +kernel) a b h
  interval_cases b <;> norm_num

set_option maxRecDepth 100000 in
theorem a325480h2_e5_11_12 (a b : ℕ) (h : 5 ^ a + 12 = 11 ^ b) : 11 ^ b ≤ 2197 := by
  have hb := a325480h2_ecert 5 11 12 1 22 1 5 (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide +kernel) a b h
  interval_cases b <;> norm_num

set_option maxRecDepth 100000 in
theorem a325480h2_e5_13_6 (a b : ℕ) (h : 5 ^ a + 6 = 13 ^ b) : 13 ^ b ≤ 2197 := by
  have hb := a325480h2_ecert 5 13 6 1 26 1 4 (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide +kernel) a b h
  interval_cases b <;> norm_num

set_option maxRecDepth 100000 in
theorem a325480h2_e5_13_12 (a b : ℕ) (h : 5 ^ a + 12 = 13 ^ b) : 13 ^ b ≤ 2197 := by
  have hb := a325480h2_ecert 5 13 12 2 8957 13 52 (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide +kernel) a b h
  interval_cases b <;> norm_num

set_option maxRecDepth 100000 in
theorem a325480h2_e7_5_6 (a b : ℕ) (h : 7 ^ a + 6 = 5 ^ b) : 5 ^ b ≤ 2197 := by
  have hb := a325480h2_ecert 7 5 6 1 20 1 4 (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide +kernel) a b h
  interval_cases b <;> norm_num

set_option maxRecDepth 100000 in
theorem a325480h2_e7_5_12 (a b : ℕ) (h : 7 ^ a + 12 = 5 ^ b) : 5 ^ b ≤ 2197 := by
  have hb := a325480h2_ecert 7 5 12 1 20 1 4 (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide +kernel) a b h
  interval_cases b <;> norm_num

set_option maxRecDepth 100000 in
theorem a325480h2_e7_11_6 (a b : ℕ) (h : 7 ^ a + 6 = 11 ^ b) : 11 ^ b ≤ 2197 := by
  have hb := a325480h2_ecert 7 11 6 1 55 1 20 (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide +kernel) a b h
  interval_cases b <;> norm_num

set_option maxRecDepth 100000 in
theorem a325480h2_e7_11_12 (a b : ℕ) (h : 7 ^ a + 12 = 11 ^ b) : 11 ^ b ≤ 2197 := by
  have hb := a325480h2_ecert 7 11 12 1 55 1 20 (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide +kernel) a b h
  interval_cases b <;> norm_num

set_option maxRecDepth 100000 in
theorem a325480h2_e7_13_6 (a b : ℕ) (h : 7 ^ a + 6 = 13 ^ b) : 13 ^ b ≤ 2197 := by
  have hb := a325480h2_ecert 7 13 6 2 8957 13 156 (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide +kernel) a b h
  interval_cases b <;> norm_num

set_option maxRecDepth 100000 in
theorem a325480h2_e7_13_12 (a b : ℕ) (h : 7 ^ a + 12 = 13 ^ b) : 13 ^ b ≤ 2197 := by
  have hb := a325480h2_ecert 7 13 12 2 8957 13 156 (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide +kernel) a b h
  interval_cases b <;> norm_num

set_option maxRecDepth 100000 in
theorem a325480h2_e11_5_6 (a b : ℕ) (h : 11 ^ a + 6 = 5 ^ b) : 5 ^ b ≤ 2197 := by
  have hb := a325480h2_ecert 11 5 6 1 10 1 1 (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide +kernel) a b h
  interval_cases b <;> norm_num

set_option maxRecDepth 100000 in
theorem a325480h2_e11_5_12 (a b : ℕ) (h : 11 ^ a + 12 = 5 ^ b) : 5 ^ b ≤ 2197 := by
  have hb := a325480h2_ecert 11 5 12 1 10 1 1 (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide +kernel) a b h
  interval_cases b <;> norm_num

set_option maxRecDepth 100000 in
theorem a325480h2_e11_7_6 (a b : ℕ) (h : 11 ^ a + 6 = 7 ^ b) : 7 ^ b ≤ 2197 := by
  have hb := a325480h2_ecert 11 7 6 2 2107 6 21 (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide +kernel) a b h
  interval_cases b <;> norm_num

set_option maxRecDepth 100000 in
theorem a325480h2_e11_7_12 (a b : ℕ) (h : 11 ^ a + 12 = 7 ^ b) : 7 ^ b ≤ 2197 := by
  have hb := a325480h2_ecert 11 7 12 1 133 3 3 (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide +kernel) a b h
  interval_cases b <;> norm_num

set_option maxRecDepth 100000 in
theorem a325480h2_e11_13_6 (a b : ℕ) (h : 11 ^ a + 6 = 13 ^ b) : 13 ^ b ≤ 2197 := by
  have hb := a325480h2_ecert 11 13 6 1 39 1 12 (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide +kernel) a b h
  interval_cases b <;> norm_num

set_option maxRecDepth 100000 in
theorem a325480h2_e11_13_12 (a b : ℕ) (h : 11 ^ a + 12 = 13 ^ b) : 13 ^ b ≤ 2197 := by
  have hb := a325480h2_ecert 11 13 12 2 8957 13 156 (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide +kernel) a b h
  interval_cases b <;> norm_num

set_option maxRecDepth 100000 in
theorem a325480h2_e13_5_6 (a b : ℕ) (h : 13 ^ a + 6 = 5 ^ b) : 5 ^ b ≤ 2197 := by
  have hb := a325480h2_ecert 13 5 6 1 20 1 4 (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide +kernel) a b h
  interval_cases b <;> norm_num

set_option maxRecDepth 100000 in
theorem a325480h2_e13_5_12 (a b : ℕ) (h : 13 ^ a + 12 = 5 ^ b) : 5 ^ b ≤ 2197 := by
  have hb := a325480h2_ecert 13 5 12 3 12625 25 100 (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide +kernel) a b h
  interval_cases b <;> norm_num

set_option maxRecDepth 100000 in
theorem a325480h2_e13_7_6 (a b : ℕ) (h : 13 ^ a + 6 = 7 ^ b) : 7 ^ b ≤ 2197 := by
  have hb := a325480h2_ecert 13 7 6 2 1421 7 14 (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide +kernel) a b h
  interval_cases b <;> norm_num

set_option maxRecDepth 100000 in
theorem a325480h2_e13_7_12 (a b : ℕ) (h : 13 ^ a + 12 = 7 ^ b) : 7 ^ b ≤ 2197 := by
  have hb := a325480h2_ecert 13 7 12 1 14 1 2 (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide +kernel) a b h
  interval_cases b <;> norm_num

set_option maxRecDepth 100000 in
theorem a325480h2_e13_11_6 (a b : ℕ) (h : 13 ^ a + 6 = 11 ^ b) : 11 ^ b ≤ 2197 := by
  have hb := a325480h2_ecert 13 11 6 1 55 1 20 (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide +kernel) a b h
  interval_cases b <;> norm_num

set_option maxRecDepth 100000 in
theorem a325480h2_e13_11_12 (a b : ℕ) (h : 13 ^ a + 12 = 11 ^ b) : 11 ^ b ≤ 2197 := by
  have hb := a325480h2_ecert 13 11 12 1 55 1 20 (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide +kernel) a b h
  interval_cases b <;> norm_num

theorem a325480h2_eqb (p q d a b : ℕ) (hp : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13)
    (hq : q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13) (hpq : p ≠ q) (hd : d = 6 ∨ d = 12)
    (h : p ^ a + d = q ^ b) : q ^ b ≤ 2197 := by
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    rcases hd with rfl | rfl
  · exact absurd rfl hpq
  · exact absurd rfl hpq
  · exact a325480h2_e5_7_6 a b h
  · exact a325480h2_e5_7_12 a b h
  · exact a325480h2_e5_11_6 a b h
  · exact a325480h2_e5_11_12 a b h
  · exact a325480h2_e5_13_6 a b h
  · exact a325480h2_e5_13_12 a b h
  · exact a325480h2_e7_5_6 a b h
  · exact a325480h2_e7_5_12 a b h
  · exact absurd rfl hpq
  · exact absurd rfl hpq
  · exact a325480h2_e7_11_6 a b h
  · exact a325480h2_e7_11_12 a b h
  · exact a325480h2_e7_13_6 a b h
  · exact a325480h2_e7_13_12 a b h
  · exact a325480h2_e11_5_6 a b h
  · exact a325480h2_e11_5_12 a b h
  · exact a325480h2_e11_7_6 a b h
  · exact a325480h2_e11_7_12 a b h
  · exact absurd rfl hpq
  · exact absurd rfl hpq
  · exact a325480h2_e11_13_6 a b h
  · exact a325480h2_e11_13_12 a b h
  · exact a325480h2_e13_5_6 a b h
  · exact a325480h2_e13_5_12 a b h
  · exact a325480h2_e13_7_6 a b h
  · exact a325480h2_e13_7_12 a b h
  · exact a325480h2_e13_11_6 a b h
  · exact a325480h2_e13_11_12 a b h
  · exact absurd rfl hpq
  · exact absurd rfl hpq

theorem a325480h2_X (X : ℕ) (hX : 2 ≤ X) (hs : a325480h2_st_sm (X ^ 2 - 1)) : X ≤ 23718421 := by
  have h4 : 4 ≤ X ^ 2 := by nlinarith
  have hN : 0 < X ^ 2 - 1 := by omega
  obtain ⟨D, y, hD0, hy0, hDy, hDsq⟩ := Nat.sq_mul_squarefree_of_pos hN
  have hsD : a325480h2_st_sm D := a325480h2_st_sm_of_dvd (Dvd.intro_left _ hDy) hs
  have hyN : y ∣ X ^ 2 - 1 := by
    rw [← hDy]; exact Dvd.intro (y * D) (by ring)
  have hsy : a325480h2_st_sm y := a325480h2_st_sm_of_dvd hyN hs
  have hDy' : D * y ^ 2 = X ^ 2 - 1 := by rw [mul_comm]; exact hDy
  have hxy : X ^ 2 = D * y ^ 2 + 1 := by
    rw [hDy']; omega
  have hD1 : D ≠ 1 := by
    rintro rfl
    rcases Nat.lt_or_ge y X with h | h <;> nlinarith
  have hmem : D ∈ a325480h2_st_sp [2, 3, 5, 7, 11, 13, 17, 19] :=
    a325480h2_st_sp_mem _ D (by decide) hDsq (fun p hp hpd => a325480h2_st_mem_P p hp (hsD p hp hpd))
  have hcov := List.all_eq_true.1 a325480h2_st_Dcover D hmem
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hcov
  rcases hcov with h | ⟨e, he, heD⟩
  · exact absurd h hD1
  · have hok := List.all_eq_true.1 a325480h2_st_T_ok e he
    obtain ⟨D', x1, y1, s2, s3, B, cs⟩ := e
    dsimp only at heD hok
    subst heD
    exact a325480h2_st_entry D' x1 y1 s2 s3 B cs hok X y hy0 hxy hsy

theorem a325480h2_pair1 (x : ℕ) (hx : 0 < x) (h1 : a325480h2_st_sm x)
    (h2 : a325480h2_st_sm (x + 1)) : x ≤ 11859210 := by
  have e0 : (2 * x + 1) ^ 2 = 4 * (x * (x + 1)) + 1 := by ring
  have e : (2 * x + 1) ^ 2 - 1 = 4 * (x * (x + 1)) := by omega
  have := a325480h2_X (2 * x + 1) (by omega) (by
    rw [e]
    intro p hp hpd
    rcases (Nat.Prime.dvd_mul hp).1 hpd with h | h
    · exact (Nat.le_of_dvd (by norm_num) h).trans (by norm_num)
    · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
      · exact h1 p hp h
      · exact h2 p hp h)
  omega

theorem a325480h2_pair2 (x : ℕ) (hx : 0 < x) (h1 : a325480h2_st_sm x)
    (h2 : a325480h2_st_sm (x + 2)) : x ≤ 23718420 := by
  rcases Nat.even_or_odd x with ⟨u, hu⟩ | ⟨u, hu⟩
  · have hu1 := a325480h2_pair1 u (by omega)
      (a325480h2_st_sm_of_dvd ⟨2, by omega⟩ h1)
      (a325480h2_st_sm_of_dvd ⟨2, by omega⟩ h2)
    omega
  · have e0 : (x + 1) ^ 2 = x * (x + 2) + 1 := by ring
    have e : (x + 1) ^ 2 - 1 = x * (x + 2) := by omega
    have := a325480h2_X (x + 1) (by omega) (by
      rw [e]
      intro p hp hpd
      rcases (Nat.Prime.dvd_mul hp).1 hpd with h | h
      · exact h1 p hp h
      · exact h2 p hp h)
    omega

theorem a325480h2_ppow (u : ℕ) (hu : u ≠ 0) (h1 : u.primeFactors.card = 1) :
    ∃ p ∈ u.primeFactors, ∃ k, 0 < k ∧ u = p ^ k := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
  have hpm : p ∈ u.primeFactors := by rw [hp]; simp
  have he := Nat.eq_prime_pow_of_unique_prime_dvd hu (p := p) (fun hd hdu => by
    have : _ ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hd, hdu, hu⟩
    rw [hp] at this; simpa using this)
  refine ⟨p, hpm, _, ?_, he⟩
  by_contra h0
  rw [show u.primeFactorsList.length = 0 by omega, pow_zero] at he
  subst he
  simp at h1

def a325480h2_S4 : Finset ℕ := {5, 7, 11, 13}

theorem a325480h2_disj (u d : ℕ) (hd : d = 6 ∨ d = 12) (hs : u.primeFactors ⊆ a325480h2_S4) :
    Disjoint u.primeFactors (u + d).primeFactors := by
  rw [Finset.disjoint_left]
  intro q hq1 hq2
  have h1 := Nat.dvd_of_mem_primeFactors hq1
  have h2 := Nat.dvd_of_mem_primeFactors hq2
  have h3 : q ∣ d := (Nat.dvd_add_right h1).mp h2
  have := hs hq1
  simp only [a325480h2_S4, Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl <;> exact absurd h3 (by decide)

theorem a325480h2_two (u d : ℕ) (hu : u ≠ 0) (hd : d = 6 ∨ d = 12)
    (hsu : u.primeFactors ⊆ a325480h2_S4) (hsv : (u + d).primeFactors ⊆ a325480h2_S4)
    (h1 : u.primeFactors.card = 1) (h2 : (u + d).primeFactors.card = 1) : u + d ≤ 2197 := by
  obtain ⟨p, hp, a, ha, hua⟩ := a325480h2_ppow u hu h1
  obtain ⟨q, hq, b, hb, hvb⟩ := a325480h2_ppow (u + d) (by omega) h2
  have hpq : p ≠ q := by
    rintro rfl
    exact Finset.disjoint_left.mp (a325480h2_disj u d hd hsu) hp hq
  have mem4 : ∀ r ∈ a325480h2_S4, r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 := by
    intro r hr; simpa [a325480h2_S4] using hr
  rw [hvb]
  exact a325480h2_eqb p q d a b (mem4 p (hsu hp)) (mem4 q (hsv hq)) hpq hd (by rw [← hua, ← hvb])

theorem a325480h2_card_pos (u : ℕ) (hu : 1 < u) : 1 ≤ u.primeFactors.card :=
  Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hu)

theorem a325480h2_card_union (A B : Finset ℕ) (h : Disjoint A B) : (A ∪ B).card = A.card + B.card := by
  have := Finset.card_union_add_card_inter A B
  rw [Finset.disjoint_iff_inter_eq_empty.mp h, Finset.card_empty] at this
  omega

theorem a325480h2_triple (o : ℕ) (h0 : 0 < o) (s0 : o.primeFactors ⊆ a325480h2_S4)
    (s6 : (o + 6).primeFactors ⊆ a325480h2_S4) (s12 : (o + 12).primeFactors ⊆ a325480h2_S4) :
    o ≤ 2197 := by
  by_cases ho : o = 1
  · omega
  have c0 := a325480h2_card_pos o (by omega)
  have c6 := a325480h2_card_pos (o + 6) (by omega)
  have c12 := a325480h2_card_pos (o + 12) (by omega)
  have d1 := a325480h2_disj o 6 (by norm_num) s0
  have d2 : Disjoint (o + 6).primeFactors (o + 12).primeFactors := by
    have := a325480h2_disj (o + 6) 6 (by norm_num) s6
    rwa [show o + 6 + 6 = o + 12 by omega] at this
  have d3 := a325480h2_disj o 12 (by norm_num) s0
  have u1 := a325480h2_card_union _ _ d1
  have u2 := a325480h2_card_union (o.primeFactors ∪ (o + 6).primeFactors) (o + 12).primeFactors
    (Finset.disjoint_union_left.mpr ⟨d3, d2⟩)
  have hsub : o.primeFactors ∪ (o + 6).primeFactors ∪ (o + 12).primeFactors ⊆ a325480h2_S4 :=
    Finset.union_subset (Finset.union_subset s0 s6) s12
  have h4 := Finset.card_le_card hsub
  have hS4 : a325480h2_S4.card = 4 := by decide
  rcases (show (o.primeFactors.card = 1 ∧ (o + 6).primeFactors.card = 1) ∨
      (o.primeFactors.card = 1 ∧ (o + 12).primeFactors.card = 1) ∨
      ((o + 6).primeFactors.card = 1 ∧ (o + 12).primeFactors.card = 1) by omega) with
    ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have := a325480h2_two o 6 (by omega) (by norm_num) s0 s6 e1 e2; omega
  · have := a325480h2_two o 12 (by omega) (by norm_num) s0 s12 e1 e2; omega
  · have := a325480h2_two (o + 6) 6 (by omega) (by norm_num) s6 (by rw [Nat.add_assoc]; exact s12)
      e1 (by rw [Nat.add_assoc]; exact e2)
    omega

theorem a325480h2_pairT (o : ℕ) (h0 : 0 < o) (s0 : o.primeFactors ⊆ {5, 7})
    (s6 : (o + 6).primeFactors ⊆ {5, 7}) : o ≤ 2197 := by
  by_cases ho : o = 1
  · omega
  have c0 := a325480h2_card_pos o (by omega)
  have c6 := a325480h2_card_pos (o + 6) (by omega)
  have sub : ({5, 7} : Finset ℕ) ⊆ a325480h2_S4 := by decide
  have d1 := a325480h2_disj o 6 (by norm_num) (s0.trans sub)
  have u1 := a325480h2_card_union _ _ d1
  have h4 := Finset.card_le_card (Finset.union_subset s0 s6)
  have h2 : ({5, 7} : Finset ℕ).card = 2 := by decide
  have := a325480h2_two o 6 (by omega) (by norm_num) (s0.trans sub) (s6.trans sub) (by omega)
    (by omega)
  omega

theorem a325480h2_sm_conv {n v : ℕ} (hn : n ≤ 20) (hv : v ≠ 0)
    (h : ∀ p ∈ v.primeFactors, p ≤ n) : a325480h2_st_sm v := fun p hp hpd => by
  have := h p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hv⟩)
  by_contra hc
  have : p = 20 := by omega
  subst this; norm_num at hp

theorem a325480h2_sub4 (v : ℕ) (h2 : ¬ 2 ∣ v) (h3 : ¬ 3 ∣ v)
    (h : ∀ p ∈ v.primeFactors, p ≤ 16) : v.primeFactors ⊆ a325480h2_S4 := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hle := h p hp
  have := hpp.two_le
  interval_cases p <;> (first | contradiction | decide | (exfalso; norm_num at hpp))

theorem a325480h2_sub57 (v : ℕ) (h2 : ¬ 2 ∣ v) (h3 : ¬ 3 ∣ v)
    (h : ∀ p ∈ v.primeFactors, p ≤ 10) : v.primeFactors ⊆ {5, 7} := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hle := h p hp
  have := hpp.two_le
  interval_cases p <;> (first | contradiction | decide | (exfalso; norm_num at hpp))

theorem a325480h2_one (v : ℕ) (hv : v ≠ 0) (h2 : ¬ 2 ∣ v) (h3 : ¬ 3 ∣ v)
    (h : ∀ p ∈ v.primeFactors, p ≤ 4) : v = 1 := by
  have : v.primeFactors = ∅ := by
    ext p
    simp only [Finset.notMem_empty, iff_false]
    intro hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hle := h p hp
    have := hpp.two_le
    interval_cases p
    · exact h2 hd
    · exact h3 hd
    · norm_num at hpp
  rcases Nat.primeFactors_eq_empty.mp this with h0 | h1
  · exact absurd h0 hv
  · exact h1

theorem a325480h2_bound (n m : ℕ) (hn3 : 3 ≤ n) (hn20 : n ≤ 20) (hm : m ∈ S n) :
    m ≤ 35577630 := by
  have hm1 : 1 ≤ m := hm.1
  have hcard := a325480h2_pcs hm
  set A := (range n).filter (fun j => (∀ p ∈ (m + j).primeFactors, p ≤ n)) with hAdef
  have memA : ∀ j, j ∈ A ↔ j < n ∧ ∀ p ∈ (m + j).primeFactors, p ≤ n := by
    intro j; simp [hAdef]
  have smA : ∀ j ∈ A, a325480h2_st_sm (m + j) := fun j hj =>
    a325480h2_sm_conv hn20 (by omega) ((memA j).1 hj).2
  by_cases hg : ∃ a ∈ A, ∃ b ∈ A, a < b ∧ b ≤ a + 2
  · obtain ⟨a, ha, b, hb, hab, hb2⟩ := hg
    rcases (show b = a + 1 ∨ b = a + 2 by omega) with rfl | rfl
    · have := a325480h2_pair1 (m + a) (by omega) (smA a ha) (by simpa [Nat.add_assoc] using smA _ hb)
      omega
    · have := a325480h2_pair2 (m + a) (by omega) (smA a ha) (by simpa [Nat.add_assoc] using smA _ hb)
      omega
  push Not at hg
  have hgap : ∀ a ∈ A, ∀ b ∈ A, a < b → a + 3 ≤ b := fun a ha b hb hab => by
    have := hg a ha b hb hab; omega
  have hsp := a325480h2_sparse 3 (by norm_num) A 0 n
    (fun a ha => by have := ((memA a).1 ha).1; omega) hgap
  have h3case : ∀ k, 3 * k + 3 < n → 3 * k ∈ A → 3 * k + 3 ∈ A → 3 ∣ m → m ≤ 35577630 := by
    intro k hk h0 h1 h3m
    obtain ⟨u, rfl⟩ := h3m
    have hu := a325480h2_pair1 (u + k) (by omega)
      (a325480h2_st_sm_of_dvd ⟨3, by ring⟩ (smA _ h0))
      (a325480h2_st_sm_of_dvd ⟨3, by ring⟩ (smA _ h1))
    omega
  have hn2 : ∀ v, v % 2 = 1 → ¬ 2 ∣ v := fun v h hd => by omega
  have hn3' : ∀ v, ¬ 3 ∣ m → ¬ 3 ∣ m + 3 * v := fun v h hd => by omega
  have hcase : (n + 2) / 3 < n.primeCounting ∨ n = 4 ∨ n = 10 ∨ n = 16 := by
    interval_cases n <;> decide
  rcases hcase with h | rfl | rfl | rfl
  · omega
  · have hpc : Nat.primeCounting 4 = 2 := by decide
    have hap := fun k hk => a325480h2_ap A 4 (filter_subset _ _) hgap (by norm_num) (by omega) k hk
    have p0 : 0 ∈ A := hap 0 (by norm_num)
    have p3 : 3 ∈ A := hap 1 (by norm_num)
    by_cases h3m : 3 ∣ m
    · exact h3case 0 (by norm_num) p0 p3 h3m
    rcases Nat.even_or_odd m with ⟨u, hu⟩ | ⟨u, hu⟩
    · have := a325480h2_one (m + 3) (by omega) (hn2 _ (by omega)) (hn3' 1 h3m) ((memA 3).1 p3).2
      omega
    · have := a325480h2_one m (by omega) (hn2 _ (by omega)) h3m (by simpa using ((memA 0).1 p0).2)
      omega
  · have hpc : Nat.primeCounting 10 = 4 := by decide
    have hap := fun k hk => a325480h2_ap A 10 (filter_subset _ _) hgap (by norm_num) (by omega) k hk
    have p0 : 0 ∈ A := hap 0 (by norm_num)
    have p3 : 3 ∈ A := hap 1 (by norm_num)
    have p6 : 6 ∈ A := hap 2 (by norm_num)
    have p9 : 9 ∈ A := hap 3 (by norm_num)
    by_cases h3m : 3 ∣ m
    · exact h3case 0 (by norm_num) p0 p3 h3m
    rcases Nat.even_or_odd m with ⟨u, hu⟩ | ⟨u, hu⟩
    · have := a325480h2_pairT (m + 3) (by omega)
        (a325480h2_sub57 _ (hn2 _ (by omega)) (hn3' 1 h3m) ((memA 3).1 p3).2)
        (a325480h2_sub57 _ (hn2 _ (by omega)) (by have := hn3' 3 h3m; rwa [show m + 3 * 3 = m + 3 + 6 by omega] at this)
          (by rw [show m + 3 + 6 = m + 9 by omega]; exact ((memA 9).1 p9).2))
      omega
    · have := a325480h2_pairT m (by omega)
        (a325480h2_sub57 _ (hn2 _ (by omega)) h3m (by simpa using ((memA 0).1 p0).2))
        (a325480h2_sub57 _ (hn2 _ (by omega)) (hn3' 2 h3m) ((memA 6).1 p6).2)
      omega
  · have hpc : Nat.primeCounting 16 = 6 := by decide
    have hap := fun k hk => a325480h2_ap A 16 (filter_subset _ _) hgap (by norm_num) (by omega) k hk
    have p0 : 0 ∈ A := hap 0 (by norm_num)
    have p3 : 3 ∈ A := hap 1 (by norm_num)
    have p6 : 6 ∈ A := hap 2 (by norm_num)
    have p9 : 9 ∈ A := hap 3 (by norm_num)
    have p12 : 12 ∈ A := hap 4 (by norm_num)
    have p15 : 15 ∈ A := hap 5 (by norm_num)
    by_cases h3m : 3 ∣ m
    · exact h3case 0 (by norm_num) p0 p3 h3m
    rcases Nat.even_or_odd m with ⟨u, hu⟩ | ⟨u, hu⟩
    · have := a325480h2_triple (m + 3) (by omega)
        (a325480h2_sub4 _ (hn2 _ (by omega)) (hn3' 1 h3m) ((memA 3).1 p3).2)
        (a325480h2_sub4 _ (hn2 _ (by omega)) (by have := hn3' 3 h3m; rwa [show m + 3 * 3 = m + 3 + 6 by omega] at this)
          (by rw [show m + 3 + 6 = m + 9 by omega]; exact ((memA 9).1 p9).2))
        (a325480h2_sub4 _ (hn2 _ (by omega)) (by have := hn3' 5 h3m; rwa [show m + 3 * 5 = m + 3 + 12 by omega] at this)
          (by rw [show m + 3 + 12 = m + 15 by omega]; exact ((memA 15).1 p15).2))
      omega
    · have := a325480h2_triple m (by omega)
        (a325480h2_sub4 _ (hn2 _ (by omega)) h3m (by simpa using ((memA 0).1 p0).2))
        (a325480h2_sub4 _ (hn2 _ (by omega)) (hn3' 2 h3m) ((memA 6).1 p6).2)
        (a325480h2_sub4 _ (hn2 _ (by omega)) (hn3' 4 h3m) ((memA 12).1 p12).2)
      omega

/-- The product of the primes up to `n` (for `2 ≤ n ≤ 20`). -/
def a325480h2_qb (n : ℕ) : ℕ :=
  if n < 5 then 6 else if n < 7 then 30 else if n < 11 then 210 else if n < 13 then 2310 else
    if n < 17 then 30030 else if n < 19 then 510510 else 9699690

def a325480h2_qp (n : ℕ) : ℕ := Nat.pow (a325480h2_qb n) 34

def a325480h2_Q : ℕ := Nat.pow 9699690 34

def a325480h2_fb (Q v : ℕ) : ℕ := cond (Nat.beq (Nat.mod Q v) 0) 1 0

/-- Number of `t < L` with `Q % (c + t) = 0`. -/
def a325480h2_cnt (Q c L : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.add acc (a325480h2_fb Q (Nat.add c k))) L

def a325480h2_lp (NB p : ℕ) (g : ℕ → Bool) (f : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih x => cond (Nat.ble x NB) (Bool.and (g x) (ih (Nat.mul x p))) true) f

def a325480h2_W (NB : ℕ) (leaf : ℕ → Bool) (ps : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) leaf (fun p _ ih => a325480h2_lp NB p ih 35) ps

def a325480h2_NB : ℕ := 35577650

def a325480h2_P7 : List ℕ := [3, 5, 7, 11, 13, 17, 19]

/-- Sliding window check: `k` windows starting at `m`, `c` the current count. -/
def a325480h2_sl (Q n pl : ℕ) (ex : ℕ → Bool) (k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ ih m c => Bool.and (Bool.or (Nat.blt c pl) (ex m))
      (ih (Nat.add m 1) (Nat.sub (Nat.add c (a325480h2_fb Q (Nat.add m n))) (a325480h2_fb Q m)))) k

def a325480h2_exL : List (ℕ × ℕ) := [(10, 243), (11, 240), (11, 242), (12, 239), (12, 240),
  (12, 241), (12, 242)]

def a325480h2_ex (n m : ℕ) : Bool := decide ((n, m) ∈ a325480h2_exL)

/-- Prime levels `P` with `π(P)`. -/
def a325480h2_LV : List (ℕ × ℕ) := [(3, 2), (5, 3), (7, 4), (11, 5), (13, 6), (17, 7), (19, 8)]

def a325480h2_leaf (x : ℕ) : Bool :=
  Bool.or (Bool.and (Nat.blt 0 (Nat.mod a325480h2_Q (Nat.add x 1)))
    (Bool.and (Nat.blt 0 (Nat.mod a325480h2_Q (Nat.add x 2)))
      (Nat.blt 0 (Nat.mod a325480h2_Q (Nat.add x 3)))))
    (Bool.or (Nat.ble x 1715) (a325480h2_LV.all (fun e =>
      Nat.blt (a325480h2_cnt (a325480h2_qp e.1) (Nat.sub x 18) 38) e.2)))


theorem a325480h2_dvd_pow {v Q : ℕ} (hv : v ≠ 0) (hv2 : v < 2 ^ 34) (hQ : Q ≠ 0)
    (h : ∀ p ∈ v.primeFactors, p ∣ Q) : v ∣ Q ^ 34 := by
  rw [← Nat.factorization_le_iff_dvd hv (pow_ne_zero _ hQ)]
  intro p
  rw [Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p ∈ v.primeFactors
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have h1 : 0 < Q.factorization p := hpp.factorization_pos_of_dvd hQ (h p hp)
    have h3 : p ^ v.factorization p ≤ v := Nat.ordProj_le p hv
    have h4 : 2 ^ v.factorization p ≤ p ^ v.factorization p :=
      Nat.pow_le_pow_left hpp.two_le _
    have h5 : v.factorization p < 34 := by
      by_contra hc
      have : 2 ^ 34 ≤ 2 ^ v.factorization p := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    nlinarith
  · have : v.factorization p = 0 := by
      by_cases hpp : p.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd
          (fun hd => hp (Nat.mem_primeFactors.mpr ⟨hpp, hd, hv⟩))
      · exact Nat.factorization_eq_zero_of_not_prime v hpp
    omega

theorem a325480h2_qb_dvd (n p : ℕ) (hn : n ≤ 20) (hp : p.Prime) (hpn : p ≤ n) :
    p ∣ a325480h2_qb n := by
  have hp2 := hp.two_le
  have hp39 : p ≤ 20 := by omega
  interval_cases p <;> first
    | (norm_num at hp; done)
    | (unfold a325480h2_qb; split_ifs <;> first | omega | decide)

theorem a325480h2_qb_pos (n : ℕ) : a325480h2_qb n ≠ 0 := by
  unfold a325480h2_qb
  split_ifs <;> decide

theorem a325480h2_fb_one (n v : ℕ) (hn : n ≤ 20) (hv : v ≠ 0) (hv2 : v < 2 ^ 34)
    (h : ∀ p ∈ v.primeFactors, p ≤ n) : a325480h2_fb (a325480h2_qp n) v = 1 := by
  have hd := a325480h2_dvd_pow hv hv2 (a325480h2_qb_pos n)
    (fun p hp => a325480h2_qb_dvd n p hn (Nat.prime_of_mem_primeFactors hp) (h p hp))
  have : Nat.mod (a325480h2_qp n) v = 0 := Nat.mod_eq_zero_of_dvd hd
  unfold a325480h2_fb
  rw [this]; rfl

theorem a325480h2_Q_eq : a325480h2_Q = a325480h2_qp 19 := by decide

theorem a325480h2_cnt_succ (Q c L : ℕ) :
    a325480h2_cnt Q c (L + 1) = a325480h2_cnt Q c L + a325480h2_fb Q (c + L) := rfl

theorem a325480h2_fb_le (Q v : ℕ) : a325480h2_fb Q v ≤ 1 := by
  unfold a325480h2_fb; cases Nat.beq (Nat.mod Q v) 0 <;> simp

/-- The Boolean count bounds the true count. -/
theorem a325480h2_cnt_ge (P : ℕ → Prop) [DecidablePred P] (Q c : ℕ)
    : ∀ L, (∀ t, t < L → P (c + t) → a325480h2_fb Q (c + t) = 1) →
      ((range L).filter (fun t => P (c + t))).card ≤ a325480h2_cnt Q c L := by
  intro L
  induction L with
  | zero => intro _; simp [a325480h2_cnt]
  | succ L ih =>
    intro hP
    have ih := ih (fun t ht => hP t (by omega))
    rw [range_add_one, filter_insert, a325480h2_cnt_succ]
    split_ifs with h
    · have := hP L (by omega) h
      calc (insert L ((range L).filter (fun t => P (c + t)))).card
          ≤ ((range L).filter (fun t => P (c + t))).card + 1 := card_insert_le _ _
        _ ≤ _ := by omega
    · omega

theorem a325480h2_win_le (P : ℕ → Prop) [DecidablePred P] (m n c L : ℕ) (h1 : c ≤ m)
    (h2 : m + n ≤ c + L) :
    ((range n).filter (fun j => P (m + j))).card ≤ ((range L).filter (fun t => P (c + t))).card := by
  apply card_le_card_of_injOn (fun j => j + (m - c))
  · intro j hj
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hj ⊢
    refine ⟨by omega, ?_⟩
    have e : c + (j + (m - c)) = m + j := by omega
    rw [e]; exact hj.2
  · intro a _ b _ hab
    simp only at hab
    omega

theorem a325480h2_slide (Q m : ℕ) : ∀ n, a325480h2_cnt Q (m + 1) n + a325480h2_fb Q m =
    a325480h2_cnt Q m n + a325480h2_fb Q (m + n) := by
  intro n
  induction n with
  | zero => simp [a325480h2_cnt]
  | succ n ih =>
    rw [a325480h2_cnt_succ, a325480h2_cnt_succ]
    have e1 : m + 1 + n = m + (n + 1) := by omega
    rw [e1]
    omega

theorem a325480h2_sl_sound (Q n pl : ℕ) (ex : ℕ → Bool) : ∀ k m c,
    c = a325480h2_cnt Q m n → a325480h2_sl Q n pl ex k m c = true →
    ∀ m', m ≤ m' → m' < m + k → a325480h2_cnt Q m' n < pl ∨ ex m' = true := by
  intro k
  induction k with
  | zero => intro m c _ _ m' h1 h2; omega
  | succ k ih =>
    intro m c hc h m' h1 h2
    have h' : Bool.and (Bool.or (Nat.blt c pl) (ex m)) (a325480h2_sl Q n pl ex k (Nat.add m 1)
      (Nat.sub (Nat.add c (a325480h2_fb Q (Nat.add m n))) (a325480h2_fb Q m))) = true := h
    rw [Bool.and_eq_true, Bool.or_eq_true] at h'
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e
      rcases h'.1 with h3 | h3
      · left; rw [← hc]; simpa [Nat.blt_eq] using h3
      · right; exact h3
    · have hs := a325480h2_slide Q m n
      refine ih (m + 1) _ ?_ h'.2 m' (by omega) (by omega)
      show c + a325480h2_fb Q (m + n) - a325480h2_fb Q m = _
      omega

theorem a325480h2_lp_sound (NB p : ℕ) (hp0 : 0 < p) (g : ℕ → Bool) : ∀ f x, a325480h2_lp NB p g f x = true →
    ∀ e < f, x * p ^ e ≤ NB → g (x * p ^ e) = true := by
  intro f
  induction f with
  | zero => intro x _ e he; omega
  | succ f ih =>
    intro x h e he hle
    have h' : cond (Nat.ble x NB) (Bool.and (g x) (a325480h2_lp NB p g f (Nat.mul x p))) true
      = true := h
    have hx : x ≤ NB := le_trans (Nat.le_mul_of_pos_right x (Nat.pow_pos hp0)) hle
    have hb : Nat.ble x NB = true := Nat.ble_eq_true_of_le hx
    rw [hb] at h'
    simp only [cond_true, Bool.and_eq_true] at h'
    rcases e with _ | e
    · simpa using h'.1
    · have := ih (x * p) h'.2 e (by omega) (by rw [Nat.pow_succ] at hle; rw [Nat.mul_assoc, Nat.mul_comm p]; simpa [Nat.mul_assoc] using hle)
      rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p, ← Nat.mul_assoc]; exact this

theorem a325480h2_lp_of (NB p : ℕ) (g : ℕ → Bool) : ∀ f x,
    (∀ e < f, x * p ^ e ≤ NB → g (x * p ^ e) = true) → a325480h2_lp NB p g f x = true := by
  intro f
  induction f with
  | zero => intro x _; rfl
  | succ f ih =>
    intro x h
    show cond (Nat.ble x NB) (Bool.and (g x) (a325480h2_lp NB p g f (Nat.mul x p))) true = true
    by_cases hx : x ≤ NB
    · rw [Nat.ble_eq_true_of_le hx]
      simp only [cond_true, Bool.and_eq_true]
      refine ⟨by simpa using h 0 (by omega) (by simpa using hx), ih (x * p) ?_⟩
      intro e he hle
      have := h (e + 1) (by omega) (by rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p, ← Nat.mul_assoc]; exact hle)
      rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p, ← Nat.mul_assoc] at this; exact this
    · cases hb : Nat.ble x NB
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) hx

theorem a325480h2_W_sound (NB : ℕ) (hNB : NB < 2 ^ 35) (leaf : ℕ → Bool) : ∀ (ps : List ℕ),
    (∀ p ∈ ps, p.Prime) → ∀ x, 0 < x → a325480h2_W NB leaf ps x = true →
    ∀ w, w ≠ 0 → (∀ q ∈ w.primeFactors, q ∈ ps) → x * w ≤ NB → leaf (x * w) = true := by
  intro ps
  induction ps with
  | nil =>
    intro _ x _ h w hw hq _
    have : w.primeFactors = ∅ := by
      ext q; simp only [Finset.notMem_empty, iff_false]; intro hq'; simpa using hq q hq'
    rcases Nat.primeFactors_eq_empty.mp this with h0 | h1
    · exact absurd h0 hw
    · subst h1; rw [Nat.mul_one]; exact h
  | cons p ps ih =>
    intro hpr x hx h w hw hq hle
    have hp : p.Prime := hpr p (by simp)
    have h' : a325480h2_lp NB p (a325480h2_W NB leaf ps) 35 x = true := h
    set e := w.factorization p
    set w' := w / p ^ e
    have hw1 : p ^ e * w' = w := Nat.ordProj_mul_ordCompl_eq_self w p
    have hw'pos : 0 < w' := Nat.ordCompl_pos p hw
    have hpe : p ^ e ≤ w := Nat.ordProj_le p hw
    have hxw : w ≤ x * w := Nat.le_mul_of_pos_left w hx
    have he : e < 35 := by
      by_contra hc
      have h2 : 2 ^ 35 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le _
      omega
    have hle2 : x * p ^ e ≤ NB := by
      have : x * p ^ e ≤ x * p ^ e * w' := Nat.le_mul_of_pos_right _ hw'pos
      calc x * p ^ e ≤ x * p ^ e * w' := this
        _ = x * w := by rw [← hw1, Nat.mul_assoc]
        _ ≤ NB := hle
    have hW := a325480h2_lp_sound NB p hp.pos _ 35 x h' e he hle2
    have hndvd : ¬ p ∣ w' := Nat.not_dvd_ordCompl hp hw
    have := ih (fun q hq => hpr q (by simp [hq])) (x * p ^ e)
      (Nat.mul_pos hx (Nat.pow_pos hp.pos)) hW w' (by omega) (by
        intro q hq'
        have hqw : q ∈ w.primeFactors :=
          Nat.primeFactors_mono (Nat.ordCompl_dvd w p) hw hq'
        rcases List.mem_cons.mp (hq q hqw) with e1 | e1
        · subst e1; exact absurd (Nat.dvd_of_mem_primeFactors hq') hndvd
        · exact e1) (by rw [Nat.mul_assoc, hw1]; exact hle)
    rw [Nat.mul_assoc, hw1] at this
    exact this

theorem a325480h2_fb_mod (Q v : ℕ) (h : a325480h2_fb Q v = 1) : Q % v = 0 := by
  unfold a325480h2_fb at h
  cases hb : Nat.beq (Nat.mod Q v) 0
  · rw [hb] at h; exact absurd h (by decide)
  · exact Nat.eq_of_beq_eq_true hb


theorem a325480h2_leaf_spec (x : ℕ) (h : a325480h2_leaf x = true)
    (hor : a325480h2_Q % (x + 1) = 0 ∨ a325480h2_Q % (x + 2) = 0 ∨ a325480h2_Q % (x + 3) = 0)
    (hx : ¬ x ≤ 1715) :
    ∀ e ∈ a325480h2_LV, a325480h2_cnt (a325480h2_qp e.1) (x - 18) 38 < e.2 := by
  unfold a325480h2_leaf at h
  have hz : Nat.blt 0 0 = false := rfl
  have hb : Nat.ble x 1715 = false := by
    cases hb : Nat.ble x 1715
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hb) hx
  have h' : a325480h2_LV.all (fun e =>
      Nat.blt (a325480h2_cnt (a325480h2_qp e.1) (Nat.sub x 18) 38) e.2) = true := by
    rcases hor with e | e | e
    · have e' : Nat.mod a325480h2_Q (Nat.add x 1) = 0 := e
      rw [e', hz, hb] at h
      simpa only [Bool.false_and, Bool.false_or] using h
    · have e' : Nat.mod a325480h2_Q (Nat.add x 2) = 0 := e
      rw [e', hz, hb] at h
      simpa only [Bool.false_and, Bool.and_false, Bool.false_or] using h
    · have e' : Nat.mod a325480h2_Q (Nat.add x 3) = 0 := e
      rw [e', hz, hb] at h
      simpa only [Bool.false_and, Bool.and_false, Bool.false_or] using h
  intro e he
  have := List.all_eq_true.mp h' e he
  simpa [Nat.blt_eq] using this

theorem a325480h2_too_many {m n : ℕ}
    (hs : n < ((range n).biUnion (fun j => (m+j).primeFactors)).card) :
    m ∉ S n := by
  intro he
  apply (not_lt_of_ge ?_) hs
  apply (Finset.card_le_card ?_).trans he.2
  apply Finset.biUnion_subset.mpr
  intro j hj
  apply Nat.primeFactors_mono (Finset.dvd_prod_of_mem (fun i => m+i) hj)
  exact (Finset.prod_pos (fun i _ => Nat.add_pos_left (by have := he.1; omega : 0 < m) i)).ne'

set_option maxRecDepth 16384 in
theorem a325480h2_x1 : 243 ∉ S 10 := a325480h2_too_many (by decide +kernel)
set_option maxRecDepth 16384 in
theorem a325480h2_x2 : 240 ∉ S 11 := a325480h2_too_many (by decide +kernel)
set_option maxRecDepth 16384 in
theorem a325480h2_x3 : 242 ∉ S 11 := a325480h2_too_many (by decide +kernel)
set_option maxRecDepth 16384 in
theorem a325480h2_x4 : 239 ∉ S 12 := a325480h2_too_many (by decide +kernel)
set_option maxRecDepth 16384 in
theorem a325480h2_x5 : 240 ∉ S 12 := a325480h2_too_many (by decide +kernel)
set_option maxRecDepth 16384 in
theorem a325480h2_x6 : 241 ∉ S 12 := a325480h2_too_many (by decide +kernel)
set_option maxRecDepth 16384 in
theorem a325480h2_x7 : 242 ∉ S 12 := a325480h2_too_many (by decide +kernel)

theorem a325480h2_excl {n m : ℕ} (h : (n, m) ∈ a325480h2_exL) : m ∉ S n := by
  simp only [a325480h2_exL, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact a325480h2_x1
  · exact a325480h2_x2
  · exact a325480h2_x3
  · exact a325480h2_x4
  · exact a325480h2_x5
  · exact a325480h2_x6
  · exact a325480h2_x7

theorem a325480h2_main_n (i T lev pl : ℕ) (h1 : 3 ≤ i + 3) (h2 : i + 3 ≤ 20)
    (hlv : (lev, pl) ∈ a325480h2_LV) (hq : a325480h2_qp (i + 3) = a325480h2_qp lev)
    (hpl : pl ≤ (i + 3).primeCounting) (hpl2 : (i + 3 + 3) / 4 < pl)
    (hG : ∀ m', T < m' → m' ≤ 1715 →
      a325480h2_cnt (a325480h2_qp (i + 3)) m' (i + 3) < pl ∨ a325480h2_ex (i + 3) m' = true)
    (hTop : ∀ z, 0 < z → z ≤ a325480h2_NB → (∀ p ∈ z.primeFactors, p ≤ 19) →
      a325480h2_leaf z = true) :
    ∀ m ∈ S (i + 3), m ≤ T := by
  intro m hm
  by_contra hTm
  push Not at hTm
  have hm0 : 1 ≤ m := hm.1
  have hB := a325480h2_bound (i + 3) m h1 h2 hm
  have hden := a325480h2_pcs hm
  by_cases hM : m ≤ 1715
  · rcases hG m hTm hM with h | h
    · have hle := a325480h2_cnt_ge (fun v => ∀ p ∈ v.primeFactors, p ≤ (i + 3))
        (a325480h2_qp (i + 3)) m (i + 3) (fun t ht hP =>
          a325480h2_fb_one (i + 3) (m + t) h2 (by omega) (by omega) hP)
      omega
    · exact a325480h2_excl (of_decide_eq_true h) hm
  · set A := (range (i + 3)).filter (fun j => (∀ p ∈ (m + j).primeFactors, p ≤ (i + 3))) with hA
    have hpair : ∃ a ∈ A, ∃ b ∈ A, a < b ∧ b ≤ a + 3 := by
      by_contra hg
      push Not at hg
      have := a325480h2_sparse 4 (by norm_num) A 0 (i + 3)
        (fun a ha => by have := (mem_range.mp (mem_filter.mp ha).1); omega)
        (fun a ha b hb hab => by have := hg a ha b hb hab; omega)
      omega
    obtain ⟨a, ha, b, hb, hab, hgap⟩ := hpair
    rw [hA, mem_filter, mem_range] at ha hb
    have w19 : ∀ v : ℕ, (∀ p ∈ v.primeFactors, p ≤ i + 3) → ∀ p ∈ v.primeFactors, p ≤ 19 := by
      intro v hv p hp
      have := hv p hp
      by_contra hc
      have : p = 20 := by omega
      subst this; have := Nat.prime_of_mem_primeFactors hp; norm_num at this
    have hleaf := hTop (m + a) (by omega) (by unfold a325480h2_NB; omega) (w19 _ ha.2)
    have hQy : a325480h2_Q % (m + b) = 0 := by
      rw [a325480h2_Q_eq]
      exact a325480h2_fb_mod _ _ (a325480h2_fb_one 19 (m + b) (by norm_num) (by omega) (by omega)
        (w19 _ hb.2))
    have hor : a325480h2_Q % (m + a + 1) = 0 ∨ a325480h2_Q % (m + a + 2) = 0 ∨
        a325480h2_Q % (m + a + 3) = 0 := by
      rcases (show b = a + 1 ∨ b = a + 2 ∨ b = a + 3 by omega) with e | e | e <;> subst e
      · left; rw [Nat.add_assoc]; exact hQy
      · right; left; rw [Nat.add_assoc]; exact hQy
      · right; right; rw [Nat.add_assoc]; exact hQy
    have hlt := a325480h2_leaf_spec (m + a) hleaf hor (by omega) (lev, pl) hlv
    rw [← hq] at hlt
    have c2 := a325480h2_win_le (fun v => ∀ p ∈ v.primeFactors, p ≤ (i + 3)) m (i + 3)
      (m + a - 18) 38 (by omega) (by omega)
    have c3 := a325480h2_cnt_ge (fun v => ∀ p ∈ v.primeFactors, p ≤ (i + 3))
      (a325480h2_qp (i + 3)) (m + a - 18) 38
      (fun t ht hP => a325480h2_fb_one (i + 3) _ h2 (by omega) (by omega) hP)
    have hlt' : a325480h2_cnt (a325480h2_qp (i + 3)) (m + a - 18) 38 < pl := hlt
    have c2' : A.card ≤ _ := c2
    omega
set_option maxRecDepth 100000 in
def a325480h2_cA0 : 1 * 2 ^ 0 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 0) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA1 : 1 * 2 ^ 1 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA2 : 1 * 2 ^ 2 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA3 : 1 * 2 ^ 3 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA4 : 1 * 2 ^ 4 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA5 : 1 * 2 ^ 5 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA6 : 1 * 2 ^ 6 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA7 : 1 * 2 ^ 7 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA8 : 1 * 2 ^ 8 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA9 : 1 * 2 ^ 9 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA10 : 1 * 2 ^ 10 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA11 : 1 * 2 ^ 11 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA12 : 1 * 2 ^ 12 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA13 : 1 * 2 ^ 13 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA14 : 1 * 2 ^ 14 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA15 : 1 * 2 ^ 15 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA16 : 1 * 2 ^ 16 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA17 : 1 * 2 ^ 17 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA18 : 1 * 2 ^ 18 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA19 : 1 * 2 ^ 19 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA20 : 1 * 2 ^ 20 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA21 : 1 * 2 ^ 21 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA22 : 1 * 2 ^ 22 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA23 : 1 * 2 ^ 23 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 23) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA24 : 1 * 2 ^ 24 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 24) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA25 : 1 * 2 ^ 25 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 25) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA26 : 1 * 2 ^ 26 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 26) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA27 : 1 * 2 ^ 27 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 27) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA28 : 1 * 2 ^ 28 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 28) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA29 : 1 * 2 ^ 29 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 29) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA30 : 1 * 2 ^ 30 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 30) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA31 : 1 * 2 ^ 31 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 31) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA32 : 1 * 2 ^ 32 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 32) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA33 : 1 * 2 ^ 33 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 33) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def a325480h2_cA34 : 1 * 2 ^ 34 ≤ a325480h2_NB → a325480h2_W a325480h2_NB a325480h2_leaf a325480h2_P7 (1 * 2 ^ 34) = true := by
  decide +kernel

theorem a325480h2_top : ∀ z, 0 < z → z ≤ a325480h2_NB → (∀ p ∈ z.primeFactors, p ≤ 19) →
    a325480h2_leaf z = true := by
  have hW : a325480h2_W a325480h2_NB a325480h2_leaf (2 :: a325480h2_P7) 1 = true := by
    show a325480h2_lp a325480h2_NB 2 (a325480h2_W a325480h2_NB a325480h2_leaf
      a325480h2_P7) 35 1 = true
    apply a325480h2_lp_of
    intro a ha hle
    interval_cases a
    · exact a325480h2_cA0 hle
    · exact a325480h2_cA1 hle
    · exact a325480h2_cA2 hle
    · exact a325480h2_cA3 hle
    · exact a325480h2_cA4 hle
    · exact a325480h2_cA5 hle
    · exact a325480h2_cA6 hle
    · exact a325480h2_cA7 hle
    · exact a325480h2_cA8 hle
    · exact a325480h2_cA9 hle
    · exact a325480h2_cA10 hle
    · exact a325480h2_cA11 hle
    · exact a325480h2_cA12 hle
    · exact a325480h2_cA13 hle
    · exact a325480h2_cA14 hle
    · exact a325480h2_cA15 hle
    · exact a325480h2_cA16 hle
    · exact a325480h2_cA17 hle
    · exact a325480h2_cA18 hle
    · exact a325480h2_cA19 hle
    · exact a325480h2_cA20 hle
    · exact a325480h2_cA21 hle
    · exact a325480h2_cA22 hle
    · exact a325480h2_cA23 hle
    · exact a325480h2_cA24 hle
    · exact a325480h2_cA25 hle
    · exact a325480h2_cA26 hle
    · exact a325480h2_cA27 hle
    · exact a325480h2_cA28 hle
    · exact a325480h2_cA29 hle
    · exact a325480h2_cA30 hle
    · exact a325480h2_cA31 hle
    · exact a325480h2_cA32 hle
    · exact a325480h2_cA33 hle
    · exact a325480h2_cA34 hle
  intro z hz hzN hz19
  have := a325480h2_W_sound a325480h2_NB (by unfold a325480h2_NB; norm_num) a325480h2_leaf
    (2 :: a325480h2_P7) (by
      intro p hp
      simp only [a325480h2_P7, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    1 (by norm_num) hW z (by omega) (by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have h19 := hz19 q hq
      have h2 := hqp.two_le
      simp only [a325480h2_P7, List.mem_cons, List.not_mem_nil, or_false]
      interval_cases q <;> first | (norm_num at hqp; done) | simp) (by omega)
  simpa using this

set_option maxRecDepth 100000 in
def a325480h2_g3 : a325480h2_sl (a325480h2_qp (0 + 3)) (0 + 3) 2 (a325480h2_ex (0 + 3)) 1699 17
    (a325480h2_cnt (a325480h2_qp (0 + 3)) 17 (0 + 3)) = true := by decide +kernel

theorem a325480h2_G3 : ∀ m', 16 < m' → m' ≤ 1715 →
    a325480h2_cnt (a325480h2_qp (0 + 3)) m' (0 + 3) < 2 ∨ a325480h2_ex (0 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h2_sl_sound _ _ _ _ 1699 17 _ rfl a325480h2_g3 m' (by omega) (by omega)

set_option maxRecDepth 100000 in
def a325480h2_g4 : a325480h2_sl (a325480h2_qp (1 + 3)) (1 + 3) 2 (a325480h2_ex (1 + 3)) 1691 25
    (a325480h2_cnt (a325480h2_qp (1 + 3)) 25 (1 + 3)) = true := by decide +kernel

theorem a325480h2_G4 : ∀ m', 24 < m' → m' ≤ 1715 →
    a325480h2_cnt (a325480h2_qp (1 + 3)) m' (1 + 3) < 2 ∨ a325480h2_ex (1 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h2_sl_sound _ _ _ _ 1691 25 _ rfl a325480h2_g4 m' (by omega) (by omega)

set_option maxRecDepth 100000 in
def a325480h2_g5 : a325480h2_sl (a325480h2_qp (2 + 3)) (2 + 3) 3 (a325480h2_ex (2 + 3)) 1691 25
    (a325480h2_cnt (a325480h2_qp (2 + 3)) 25 (2 + 3)) = true := by decide +kernel

theorem a325480h2_G5 : ∀ m', 24 < m' → m' ≤ 1715 →
    a325480h2_cnt (a325480h2_qp (2 + 3)) m' (2 + 3) < 3 ∨ a325480h2_ex (2 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h2_sl_sound _ _ _ _ 1691 25 _ rfl a325480h2_g5 m' (by omega) (by omega)

set_option maxRecDepth 100000 in
def a325480h2_g6 : a325480h2_sl (a325480h2_qp (3 + 3)) (3 + 3) 3 (a325480h2_ex (3 + 3)) 1670 46
    (a325480h2_cnt (a325480h2_qp (3 + 3)) 46 (3 + 3)) = true := by decide +kernel

theorem a325480h2_G6 : ∀ m', 45 < m' → m' ≤ 1715 →
    a325480h2_cnt (a325480h2_qp (3 + 3)) m' (3 + 3) < 3 ∨ a325480h2_ex (3 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h2_sl_sound _ _ _ _ 1670 46 _ rfl a325480h2_g6 m' (by omega) (by omega)

set_option maxRecDepth 100000 in
def a325480h2_g7 : a325480h2_sl (a325480h2_qp (4 + 3)) (4 + 3) 4 (a325480h2_ex (4 + 3)) 1667 49
    (a325480h2_cnt (a325480h2_qp (4 + 3)) 49 (4 + 3)) = true := by decide +kernel

theorem a325480h2_G7 : ∀ m', 48 < m' → m' ≤ 1715 →
    a325480h2_cnt (a325480h2_qp (4 + 3)) m' (4 + 3) < 4 ∨ a325480h2_ex (4 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h2_sl_sound _ _ _ _ 1667 49 _ rfl a325480h2_g7 m' (by omega) (by omega)

set_option maxRecDepth 100000 in
def a325480h2_g8 : a325480h2_sl (a325480h2_qp (5 + 3)) (5 + 3) 4 (a325480h2_ex (5 + 3)) 1666 50
    (a325480h2_cnt (a325480h2_qp (5 + 3)) 50 (5 + 3)) = true := by decide +kernel

theorem a325480h2_G8 : ∀ m', 49 < m' → m' ≤ 1715 →
    a325480h2_cnt (a325480h2_qp (5 + 3)) m' (5 + 3) < 4 ∨ a325480h2_ex (5 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h2_sl_sound _ _ _ _ 1666 50 _ rfl a325480h2_g8 m' (by omega) (by omega)

set_option maxRecDepth 100000 in
def a325480h2_g9 : a325480h2_sl (a325480h2_qp (6 + 3)) (6 + 3) 4 (a325480h2_ex (6 + 3)) 1595 121
    (a325480h2_cnt (a325480h2_qp (6 + 3)) 121 (6 + 3)) = true := by decide +kernel

theorem a325480h2_G9 : ∀ m', 120 < m' → m' ≤ 1715 →
    a325480h2_cnt (a325480h2_qp (6 + 3)) m' (6 + 3) < 4 ∨ a325480h2_ex (6 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h2_sl_sound _ _ _ _ 1595 121 _ rfl a325480h2_g9 m' (by omega) (by omega)

set_option maxRecDepth 100000 in
def a325480h2_g10 : a325480h2_sl (a325480h2_qp (7 + 3)) (7 + 3) 4 (a325480h2_ex (7 + 3)) 1595 121
    (a325480h2_cnt (a325480h2_qp (7 + 3)) 121 (7 + 3)) = true := by decide +kernel

theorem a325480h2_G10 : ∀ m', 120 < m' → m' ≤ 1715 →
    a325480h2_cnt (a325480h2_qp (7 + 3)) m' (7 + 3) < 4 ∨ a325480h2_ex (7 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h2_sl_sound _ _ _ _ 1595 121 _ rfl a325480h2_g10 m' (by omega) (by omega)

set_option maxRecDepth 100000 in
def a325480h2_g11 : a325480h2_sl (a325480h2_qp (8 + 3)) (8 + 3) 5 (a325480h2_ex (8 + 3)) 1590 126
    (a325480h2_cnt (a325480h2_qp (8 + 3)) 126 (8 + 3)) = true := by decide +kernel

theorem a325480h2_G11 : ∀ m', 125 < m' → m' ≤ 1715 →
    a325480h2_cnt (a325480h2_qp (8 + 3)) m' (8 + 3) < 5 ∨ a325480h2_ex (8 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h2_sl_sound _ _ _ _ 1590 126 _ rfl a325480h2_g11 m' (by omega) (by omega)

set_option maxRecDepth 100000 in
def a325480h2_g12 : a325480h2_sl (a325480h2_qp (9 + 3)) (9 + 3) 5 (a325480h2_ex (9 + 3)) 1526 190
    (a325480h2_cnt (a325480h2_qp (9 + 3)) 190 (9 + 3)) = true := by decide +kernel

theorem a325480h2_G12 : ∀ m', 189 < m' → m' ≤ 1715 →
    a325480h2_cnt (a325480h2_qp (9 + 3)) m' (9 + 3) < 5 ∨ a325480h2_ex (9 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h2_sl_sound _ _ _ _ 1526 190 _ rfl a325480h2_g12 m' (by omega) (by omega)

set_option maxRecDepth 100000 in
def a325480h2_g13 : a325480h2_sl (a325480h2_qp (10 + 3)) (10 + 3) 6 (a325480h2_ex (10 + 3)) 1475 241
    (a325480h2_cnt (a325480h2_qp (10 + 3)) 241 (10 + 3)) = true := by decide +kernel

theorem a325480h2_G13 : ∀ m', 240 < m' → m' ≤ 1715 →
    a325480h2_cnt (a325480h2_qp (10 + 3)) m' (10 + 3) < 6 ∨ a325480h2_ex (10 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h2_sl_sound _ _ _ _ 1475 241 _ rfl a325480h2_g13 m' (by omega) (by omega)

set_option maxRecDepth 100000 in
def a325480h2_g14 : a325480h2_sl (a325480h2_qp (11 + 3)) (11 + 3) 6 (a325480h2_ex (11 + 3)) 1475 241
    (a325480h2_cnt (a325480h2_qp (11 + 3)) 241 (11 + 3)) = true := by decide +kernel

theorem a325480h2_G14 : ∀ m', 240 < m' → m' ≤ 1715 →
    a325480h2_cnt (a325480h2_qp (11 + 3)) m' (11 + 3) < 6 ∨ a325480h2_ex (11 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h2_sl_sound _ _ _ _ 1475 241 _ rfl a325480h2_g14 m' (by omega) (by omega)

set_option maxRecDepth 100000 in
def a325480h2_g15 : a325480h2_sl (a325480h2_qp (12 + 3)) (12 + 3) 6 (a325480h2_ex (12 + 3)) 1365 351
    (a325480h2_cnt (a325480h2_qp (12 + 3)) 351 (12 + 3)) = true := by decide +kernel

theorem a325480h2_G15 : ∀ m', 350 < m' → m' ≤ 1715 →
    a325480h2_cnt (a325480h2_qp (12 + 3)) m' (12 + 3) < 6 ∨ a325480h2_ex (12 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h2_sl_sound _ _ _ _ 1365 351 _ rfl a325480h2_g15 m' (by omega) (by omega)

set_option maxRecDepth 100000 in
def a325480h2_g16 : a325480h2_sl (a325480h2_qp (13 + 3)) (13 + 3) 6 (a325480h2_ex (13 + 3)) 1365 351
    (a325480h2_cnt (a325480h2_qp (13 + 3)) 351 (13 + 3)) = true := by decide +kernel

theorem a325480h2_G16 : ∀ m', 350 < m' → m' ≤ 1715 →
    a325480h2_cnt (a325480h2_qp (13 + 3)) m' (13 + 3) < 6 ∨ a325480h2_ex (13 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h2_sl_sound _ _ _ _ 1365 351 _ rfl a325480h2_g16 m' (by omega) (by omega)

set_option maxRecDepth 100000 in
def a325480h2_g17 : a325480h2_sl (a325480h2_qp (14 + 3)) (14 + 3) 7 (a325480h2_ex (14 + 3)) 1365 351
    (a325480h2_cnt (a325480h2_qp (14 + 3)) 351 (14 + 3)) = true := by decide +kernel

theorem a325480h2_G17 : ∀ m', 350 < m' → m' ≤ 1715 →
    a325480h2_cnt (a325480h2_qp (14 + 3)) m' (14 + 3) < 7 ∨ a325480h2_ex (14 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h2_sl_sound _ _ _ _ 1365 351 _ rfl a325480h2_g17 m' (by omega) (by omega)

set_option maxRecDepth 100000 in
def a325480h2_g18 : a325480h2_sl (a325480h2_qp (15 + 3)) (15 + 3) 7 (a325480h2_ex (15 + 3)) 1365 351
    (a325480h2_cnt (a325480h2_qp (15 + 3)) 351 (15 + 3)) = true := by decide +kernel

theorem a325480h2_G18 : ∀ m', 350 < m' → m' ≤ 1715 →
    a325480h2_cnt (a325480h2_qp (15 + 3)) m' (15 + 3) < 7 ∨ a325480h2_ex (15 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h2_sl_sound _ _ _ _ 1365 351 _ rfl a325480h2_g18 m' (by omega) (by omega)

set_option maxRecDepth 100000 in
def a325480h2_g19 : a325480h2_sl (a325480h2_qp (16 + 3)) (16 + 3) 8 (a325480h2_ex (16 + 3)) 1341 375
    (a325480h2_cnt (a325480h2_qp (16 + 3)) 375 (16 + 3)) = true := by decide +kernel

theorem a325480h2_G19 : ∀ m', 374 < m' → m' ≤ 1715 →
    a325480h2_cnt (a325480h2_qp (16 + 3)) m' (16 + 3) < 8 ∨ a325480h2_ex (16 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h2_sl_sound _ _ _ _ 1341 375 _ rfl a325480h2_g19 m' (by omega) (by omega)

set_option maxRecDepth 100000 in
def a325480h2_g20 : a325480h2_sl (a325480h2_qp (17 + 3)) (17 + 3) 8 (a325480h2_ex (17 + 3)) 1221 495
    (a325480h2_cnt (a325480h2_qp (17 + 3)) 495 (17 + 3)) = true := by decide +kernel

theorem a325480h2_G20 : ∀ m', 494 < m' → m' ≤ 1715 →
    a325480h2_cnt (a325480h2_qp (17 + 3)) m' (17 + 3) < 8 ∨ a325480h2_ex (17 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h2_sl_sound _ _ _ _ 1221 495 _ rfl a325480h2_g20 m' (by omega) (by omega)

open OMA.R_oeis_a325480_R1 in
theorem OMA.solution : OMA.R_oeis_a325480_R1.H2 := by
  intro i hi
  interval_cases i
  · exact a325480h2_main_n 0 16 3 2 (by norm_num) (by norm_num) (by decide) (by decide)
      (by decide) (by norm_num) a325480h2_G3 a325480h2_top
  · exact a325480h2_main_n 1 24 3 2 (by norm_num) (by norm_num) (by decide) (by decide)
      (by decide) (by norm_num) a325480h2_G4 a325480h2_top
  · exact a325480h2_main_n 2 24 5 3 (by norm_num) (by norm_num) (by decide) (by decide)
      (by decide) (by norm_num) a325480h2_G5 a325480h2_top
  · exact a325480h2_main_n 3 45 5 3 (by norm_num) (by norm_num) (by decide) (by decide)
      (by decide) (by norm_num) a325480h2_G6 a325480h2_top
  · exact a325480h2_main_n 4 48 7 4 (by norm_num) (by norm_num) (by decide) (by decide)
      (by decide) (by norm_num) a325480h2_G7 a325480h2_top
  · exact a325480h2_main_n 5 49 7 4 (by norm_num) (by norm_num) (by decide) (by decide)
      (by decide) (by norm_num) a325480h2_G8 a325480h2_top
  · exact a325480h2_main_n 6 120 7 4 (by norm_num) (by norm_num) (by decide) (by decide)
      (by decide) (by norm_num) a325480h2_G9 a325480h2_top
  · exact a325480h2_main_n 7 120 7 4 (by norm_num) (by norm_num) (by decide) (by decide)
      (by decide) (by norm_num) a325480h2_G10 a325480h2_top
  · exact a325480h2_main_n 8 125 11 5 (by norm_num) (by norm_num) (by decide) (by decide)
      (by decide) (by norm_num) a325480h2_G11 a325480h2_top
  · exact a325480h2_main_n 9 189 11 5 (by norm_num) (by norm_num) (by decide) (by decide)
      (by decide) (by norm_num) a325480h2_G12 a325480h2_top
  · exact a325480h2_main_n 10 240 13 6 (by norm_num) (by norm_num) (by decide) (by decide)
      (by decide) (by norm_num) a325480h2_G13 a325480h2_top
  · exact a325480h2_main_n 11 240 13 6 (by norm_num) (by norm_num) (by decide) (by decide)
      (by decide) (by norm_num) a325480h2_G14 a325480h2_top
  · exact a325480h2_main_n 12 350 13 6 (by norm_num) (by norm_num) (by decide) (by decide)
      (by decide) (by norm_num) a325480h2_G15 a325480h2_top
  · exact a325480h2_main_n 13 350 13 6 (by norm_num) (by norm_num) (by decide) (by decide)
      (by decide) (by norm_num) a325480h2_G16 a325480h2_top
  · exact a325480h2_main_n 14 350 17 7 (by norm_num) (by norm_num) (by decide) (by decide)
      (by decide) (by norm_num) a325480h2_G17 a325480h2_top
  · exact a325480h2_main_n 15 350 17 7 (by norm_num) (by norm_num) (by decide) (by decide)
      (by decide) (by norm_num) a325480h2_G18 a325480h2_top
  · exact a325480h2_main_n 16 374 19 8 (by norm_num) (by norm_num) (by decide) (by decide)
      (by decide) (by norm_num) a325480h2_G19 a325480h2_top
  · exact a325480h2_main_n 17 494 19 8 (by norm_num) (by norm_num) (by decide) (by decide)
      (by decide) (by norm_num) a325480h2_G20 a325480h2_top
