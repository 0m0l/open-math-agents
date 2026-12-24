import OMAReductions.R_oeis_a034878_R1_H2_R1
import Mathlib

-- Port: the Stormer bound and census below are copied verbatim from
-- proofs/oeis-a034878.R1.H1.R1.H1.lean (lefttosolve main), itself built on the proved steps
-- oeis-a034878.R1.H1.R1.H1.R1.H1 / .R1.H2. The odd-case helpers follow
-- reductions/oeis-a034878.R1.H1.R1.lean (smooth19_of_count).

/-!
# Step oeis-a034878.R1.H1.R1.H1: Lehmer's Table A count for 19-smooth consecutive pairs

Every finite set of positive `n` with `n(n+1)` free of primes above 19 has at most 167 elements
(the largest such `n` is 11859210).

-- Builds on proofs/oeis-a034878.R1.H1.R1.H1.R1.H1.lean (lefttosolve main): the Størmer/Pell
-- development below is that file, ported verbatim with its header intact (Lehmer 1964 attributed
-- there); it is reused as `stormer_bound`.
-- Builds on proofs/oeis-a034878.R1.H1.R1.H1.R1.H2.lean (lefttosolve main): the certified census
-- below is that file, ported verbatim and reused as `census`.
-/


/-!
# Størmer's problem for the primes up to 19 (Lehmer 1964): no 19-smooth pair beyond 11859210

Let `n > 0` with `n(n+1)` 19-smooth. Put `x = 2n+1`; then `x^2 - 1 = 4n(n+1) = D y^2` with `D`
squarefree (`Nat.sq_mul_squarefree_of_pos`). Both `D` and `y` are 19-smooth, so `D` is a product
of a subset of `{2,3,5,...,19}` (`stormer_sp_mem`), and `D ≠ 1`. Hence `(x, y)` solves the Pell
equation `x^2 - D y^2 = 1`, one of 255 equations.

* `stormer_T` lists, for every such `D`, the fundamental solution `(x1, y1)` (computed by
  continued fractions) together with a certificate that it is fundamental: if it were `ζ^p` for
  a solution `ζ` and a prime `p`, then `p = 2` and `p = 3` are excluded because `x1 = 2a^2 - 1`
  and `x1 = 4a^3 - 3a` have no integer root (`a` is trapped between `s` and `s+1`), large `p`
  by the size bound `x1^2 ≥ (D+1)^p`, and the remaining primes `5 ≤ p ≤ B` by a power residue
  certificate `(p, l, r)`: `r^2 = D` mod the prime `l`, `p ∣ l - 1`, and
  `(x1 + y1 r)^((l-1)/p) ≠ 1` mod `l` (`stormer_cert_sound`).
* By Mathlib's `Pell.IsFundamental.eq_pow_of_nonneg`, `(x, y) = (x1 + y1 √D)^k = (x_k, y_k)`.
  Since `y_d ∣ y_k` whenever `d ∣ k` (`stormer_pw_dvd`), and every `k ≥ 11` has a divisor `d`
  in `M = {11,...,21,25,27,35,49}` or a prime divisor `d ≥ 23` (`stormer_Mlem`), it suffices that
  `y_d` is never smooth for such `d`:
  - for `d ∈ M` this is a direct computation (`stormer_cof` strips the primes up to 19);
  - for a prime `d ≥ 23`, `y_d = y1 U_d` where `U_{j+2} = 2 x1 U_{j+1} - U_j`; modulo every
    `q ≤ 19` the sequence `U` is periodic with a period having no prime factor `≥ 23`, and
    `U_j ≢ 0` for `j` coprime to the period (`stormer_Ufin`, a finite check over all residues
    of `x1`), so `U_d > 1` has no prime factor `≤ 19` (`stormer_big_prime`).
* So `k ≤ 10`, and the table check enumerates these `k`: whenever `y_k` is smooth,
  `x_k ≤ 23718421`, i.e. `n ≤ 11859210`.

All finite checks are Boolean functions evaluated by `decide +kernel`.
-/

/-- Divide out the factor `q` as long as possible (the first argument is fuel). -/
def stormer_strip (q : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | f + 1, n => if n % q = 0 then stormer_strip q f (n / q) else n

/-- The part of `n` coprime to all primes up to `19`. -/
def stormer_cof (n : ℕ) : ℕ :=
  stormer_strip 19 n (stormer_strip 17 n (stormer_strip 13 n (stormer_strip 11 n
    (stormer_strip 7 n (stormer_strip 5 n (stormer_strip 3 n (stormer_strip 2 n n)))))))

/-- Coordinates of the `k`-th power of `x1 + y1 √D`. -/
def stormer_pw (D x1 y1 : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 => match stormer_pw D x1 y1 k with
    | (a, b) => (a * x1 + D * b * y1, a * y1 + b * x1)

/-- Trial division primality test. -/
def stormer_primeB (n : ℕ) : Bool :=
  2 ≤ n && (List.range n).all (fun q => q < 2 || n < q * q || n % q != 0)

/-- `n` has a divisor in `[2, n)`. -/
def stormer_hasDiv (n : ℕ) : Bool :=
  (List.range n).any (fun q => 2 ≤ q && n % q == 0)

/-- Power residue certificate `(p, l, r)` showing that `x1 + y1 √D` is not a `p`-th power. -/
def stormer_cert (D x1 y1 p : ℕ) (c : ℕ × ℕ × ℕ) : Bool :=
  c.1 == p && stormer_primeB c.2.1 && (c.2.1 - 1) % p == 0 &&
    (c.2.2 * c.2.2) % c.2.1 == D % c.2.1 &&
    ((x1 + y1 * c.2.2) % c.2.1) ^ ((c.2.1 - 1) / p) % c.2.1 != 1

/-- Certificate that `x1 + y1 √D` is the fundamental solution. -/
def stormer_fund (D x1 y1 s2 s3 B : ℕ) (cs : List (ℕ × ℕ × ℕ)) : Bool :=
  2 * s2 * s2 < x1 + 1 && x1 + 1 < 2 * (s2 + 1) * (s2 + 1) &&
  4 * s3 * s3 * s3 < x1 + 3 * s3 && x1 + 3 * (s3 + 1) < 4 * (s3 + 1) * (s3 + 1) * (s3 + 1) &&
  x1 * x1 < (D + 1) ^ (B + 1) &&
  (List.range (B + 1)).all (fun p => p < 5 || stormer_hasDiv p || cs.any (stormer_cert D x1 y1 p))

def stormer_M : List ℕ := [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 27, 35, 49]

/-- All per-`D` checks. -/
def stormer_ok (D x1 y1 s2 s3 B : ℕ) (cs : List (ℕ × ℕ × ℕ)) : Bool :=
  x1 * x1 == D * y1 * y1 + 1 && 2 ≤ x1 && stormer_fund D x1 y1 s2 s3 B cs &&
  stormer_M.all (fun d => stormer_cof (stormer_pw D x1 y1 d).2 != 1) &&
  (List.range 11).all (fun k =>
    stormer_cof (stormer_pw D x1 y1 k).2 != 1 || (stormer_pw D x1 y1 k).1 ≤ 23718421)

/-- Subset products of a list. -/
def stormer_sp : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => stormer_sp ps ++ (stormer_sp ps).map (fun d => p * d)

/-- One step of `U_{j+2} = 2 c U_{j+1} - U_j` modulo `q`. -/
def stormer_f (q c : ℕ) (s : ℕ × ℕ) : ℕ × ℕ := (s.2, (2 * c * s.2 + (q - 1) * s.1) % q)

/-- A period of the sequence `stormer_f` started at `(0, 1)`. -/
def stormer_per (q c : ℕ) : ℕ :=
  ((List.range (2 * q)).find? (fun j =>
    ((stormer_f q c)^[j + 1] (0, 1)).1 == 0 && ((stormer_f q c)^[j + 1] (0, 1)).2 == 1)).getD 0 + 1

/-- Lehmer's lemma for `q`, `c`: `U_d(c)` is a unit mod `q` for primes `d ≥ 23`. -/
def stormer_uchk (q c : ℕ) : Bool :=
  ((stormer_f q c)^[stormer_per q c] (0, 1)).1 == 0 &&
  ((stormer_f q c)^[stormer_per q c] (0, 1)).2 == 1 &&
  (List.range (stormer_per q c + 1)).all (fun e => e < 23 || stormer_per q c % e != 0 || stormer_hasDiv e) &&
  (List.range (stormer_per q c)).all (fun j =>
    Nat.gcd j (stormer_per q c) != 1 || ((stormer_f q c)^[j] (0, 1)).1 != 0)

/-- Smoothness: all prime factors are at most `19`. -/
def stormer_sm (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 19

theorem stormer_sm_of_dvd {m n : ℕ} (h : m ∣ n) (hn : stormer_sm n) : stormer_sm m :=
  fun p hp hpm => hn p hp (hpm.trans h)

theorem stormer_mem_P (p : ℕ) (hp : p.Prime) (h : p ≤ 19) :
    p ∈ [2, 3, 5, 7, 11, 13, 17, 19] := by
  have := hp.two_le
  interval_cases p <;> first | decide | (exfalso; norm_num at hp)

theorem stormer_strip_dvd (q : ℕ) : ∀ f n : ℕ, stormer_strip q f n ∣ n
  | 0, n => by simp [stormer_strip]
  | f + 1, n => by
    simp only [stormer_strip]
    split_ifs with h
    · exact (stormer_strip_dvd q f (n / q)).trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h))
    · exact dvd_rfl

theorem stormer_strip_ndvd (q : ℕ) (hq : 2 ≤ q) :
    ∀ f n : ℕ, 0 < n → n ≤ f → ¬ q ∣ stormer_strip q f n
  | 0, n, h0, hf => by omega
  | f + 1, n, h0, hf => by
    simp only [stormer_strip]
    split_ifs with h
    · have hqn : q ≤ n := Nat.le_of_dvd h0 (Nat.dvd_of_mod_eq_zero h)
      have h1 : 0 < n / q := Nat.div_pos hqn (by omega)
      have h2 : n / q < n := Nat.div_lt_self h0 (by omega)
      exact stormer_strip_ndvd q hq f (n / q) h1 (by omega)
    · exact fun hd => h (Nat.mod_eq_zero_of_dvd hd)

theorem stormer_fold (n : ℕ) (hn : 0 < n) : ∀ (qs : List ℕ) (m : ℕ), (∀ q ∈ qs, 2 ≤ q) →
    m ∣ n → 0 < m →
    qs.foldl (fun m q => stormer_strip q n m) m ∣ m ∧
    0 < qs.foldl (fun m q => stormer_strip q n m) m ∧
    ∀ q ∈ qs, ¬ q ∣ qs.foldl (fun m q => stormer_strip q n m) m
  | [], m, _, _, hm0 => by simp [hm0]
  | q :: qs, m, hq, hmn, hm0 => by
    simp only [List.foldl_cons]
    have d1 := stormer_strip_dvd q n m
    have p1 : 0 < stormer_strip q n m := Nat.pos_of_dvd_of_pos d1 hm0
    have n1 := stormer_strip_ndvd q (hq q (by simp)) n m hm0 (Nat.le_of_dvd hn hmn)
    obtain ⟨d2, p2, n2⟩ := stormer_fold n hn qs (stormer_strip q n m)
      (fun q' h => hq q' (by simp [h])) (d1.trans hmn) p1
    refine ⟨d2.trans d1, p2, ?_⟩
    intro q' hq'
    rcases List.mem_cons.1 hq' with rfl | h
    · exact fun h' => n1 (h'.trans d2)
    · exact n2 q' h

theorem stormer_cof_eq_one (n : ℕ) (hn : 0 < n) (hs : stormer_sm n) : stormer_cof n = 1 := by
  obtain ⟨d, -, nd⟩ := stormer_fold n hn [2, 3, 5, 7, 11, 13, 17, 19] n (by decide) dvd_rfl hn
  unfold stormer_cof
  by_contra hne
  have hp := Nat.minFac_prime hne
  have hpd := Nat.minFac_dvd ([2, 3, 5, 7, 11, 13, 17, 19].foldl (fun m q => stormer_strip q n m) n)
  exact nd _ (stormer_mem_P _ hp (hs _ hp (hpd.trans d))) hpd

theorem stormer_hasDiv_of_prime (p : ℕ) (hp : p.Prime) : stormer_hasDiv p = false := by
  unfold stormer_hasDiv
  rw [List.any_eq_false]
  intro q hq
  simp only [List.mem_range] at hq
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and]
  intro h2 hmod
  have := hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod)
  omega

theorem stormer_prime_of_primeB (n : ℕ) (h : stormer_primeB n = true) : n.Prime := by
  unfold stormer_primeB at h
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

theorem stormer_pw_succ (D x1 y1 k : ℕ) : stormer_pw D x1 y1 (k + 1) =
    ((stormer_pw D x1 y1 k).1 * x1 + D * (stormer_pw D x1 y1 k).2 * y1,
     (stormer_pw D x1 y1 k).1 * y1 + (stormer_pw D x1 y1 k).2 * x1) := rfl

theorem stormer_pw_add (D x1 y1 j : ℕ) : ∀ k, stormer_pw D x1 y1 (j + k) =
    ((stormer_pw D x1 y1 j).1 * (stormer_pw D x1 y1 k).1 +
      D * (stormer_pw D x1 y1 j).2 * (stormer_pw D x1 y1 k).2,
     (stormer_pw D x1 y1 j).1 * (stormer_pw D x1 y1 k).2 +
      (stormer_pw D x1 y1 j).2 * (stormer_pw D x1 y1 k).1)
  | 0 => by simp [stormer_pw]
  | k + 1 => by
    rw [← add_assoc, stormer_pw_succ, stormer_pw_add D x1 y1 j k, stormer_pw_succ]
    ext <;> simp only <;> ring

theorem stormer_pw_dvd (D x1 y1 d : ℕ) :
    ∀ e, (stormer_pw D x1 y1 d).2 ∣ (stormer_pw D x1 y1 (d * e)).2
  | 0 => by simp [stormer_pw]
  | e + 1 => by
    rw [Nat.mul_succ, stormer_pw_add]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left (stormer_pw_dvd D x1 y1 d e) _)

theorem stormer_pw_rec (D x1 y1 : ℕ) (h : x1 * x1 = D * y1 * y1 + 1) (k : ℕ) :
    (stormer_pw D x1 y1 (k + 2)).2 + (stormer_pw D x1 y1 k).2 =
      2 * x1 * (stormer_pw D x1 y1 (k + 1)).2 := by
  rw [stormer_pw_succ D x1 y1 (k + 1), stormer_pw_succ D x1 y1 k]
  dsimp only
  have : (stormer_pw D x1 y1 k).2 * (x1 * x1) =
      (stormer_pw D x1 y1 k).2 * (D * y1 * y1 + 1) := by rw [h]
  nlinarith [this]

theorem stormer_pw_two (D x1 y1 : ℕ) (hx : 2 ≤ x1) (k : ℕ) :
    2 * (stormer_pw D x1 y1 (k + 1)).2 ≤ (stormer_pw D x1 y1 (k + 2)).2 := by
  rw [stormer_pw_succ D x1 y1 (k + 1)]
  dsimp only
  nlinarith

theorem stormer_pw_ge (D x1 y1 : ℕ) (hx : 2 ≤ x1) : ∀ k, y1 ≤ (stormer_pw D x1 y1 (k + 1)).2
  | 0 => by simp [stormer_pw]
  | k + 1 => by
    show y1 ≤ (stormer_pw D x1 y1 (k + 2)).2
    have := stormer_pw_two D x1 y1 hx k
    have := stormer_pw_ge D x1 y1 hx k
    omega

theorem stormer_pow_eq (D x1 y1 : ℕ) (ε : Pell.Solution₁ (D : ℤ)) (hx : ε.x = x1)
    (hy : ε.y = y1) : ∀ k : ℕ, (ε ^ k).x = ((stormer_pw D x1 y1 k).1 : ℤ) ∧
      (ε ^ k).y = ((stormer_pw D x1 y1 k).2 : ℤ)
  | 0 => by simp [stormer_pw, Pell.Solution₁.x_one, Pell.Solution₁.y_one]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := stormer_pow_eq D x1 y1 ε hx hy k
    rw [pow_succ, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul, h1, h2, hx, hy, stormer_pw_succ]
    push_cast
    constructor <;> ring

theorem stormer_x_sq {d : ℤ} (ζ : Pell.Solution₁ d) : (ζ ^ 2).x = 2 * ζ.x ^ 2 - 1 := by
  rw [pow_two, Pell.Solution₁.x_mul]
  linear_combination (-1 : ℤ) * ζ.prop

theorem stormer_x_cube {d : ℤ} (ζ : Pell.Solution₁ d) :
    (ζ ^ 3).x = 4 * ζ.x ^ 3 - 3 * ζ.x := by
  rw [pow_succ, pow_two, Pell.Solution₁.x_mul, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
  linear_combination (-3 * ζ.x) * ζ.prop

theorem stormer_x_pow_ge {d : ℤ} (hd : 0 ≤ d) (ζ : Pell.Solution₁ d) (hx : 0 < ζ.x)
    (hy : 0 ≤ ζ.y) : ∀ k : ℕ, ζ.x ^ k ≤ (ζ ^ k).x ∧ 0 ≤ (ζ ^ k).y
  | 0 => by simp
  | k + 1 => by
    obtain ⟨h1, h2⟩ := stormer_x_pow_ge hd ζ hx hy k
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

theorem stormer_cert_sound (D x1 y1 p : ℕ) (c : ℕ × ℕ × ℕ)
    (hc : stormer_cert D x1 y1 p c = true)
    (ζ : Pell.Solution₁ (D : ℤ)) (hx : (ζ ^ p).x = x1) (hy : (ζ ^ p).y = y1) : False := by
  obtain ⟨p', l, r⟩ := c
  unfold stormer_cert at hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨⟨-, hl⟩, hpl⟩, hr⟩, hne⟩ := hc
  have hl := stormer_prime_of_primeB l hl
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

theorem stormer_not_pow (D x1 y1 s2 s3 B : ℕ) (cs : List (ℕ × ℕ × ℕ))
    (hf : stormer_fund D x1 y1 s2 s3 B cs = true)
    (ζ : Pell.Solution₁ (D : ℤ)) (hζx : 0 < ζ.x) (hζy : 0 < ζ.y) (p : ℕ) (hp : p.Prime)
    (hx : (ζ ^ p).x = x1) (hy : (ζ ^ p).y = y1) : False := by
  unfold stormer_fund at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, List.any_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨h2a, h2b⟩, h3a⟩, h3b⟩, hB⟩, hcs⟩ := hf
  have hp2 := hp.two_le
  rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p) with rfl | rfl | rfl | hp5
  · rw [stormer_x_sq] at hx
    have h2a' : (2 * s2 * s2 : ℤ) < x1 + 1 := by exact_mod_cast h2a
    have h2b' : (x1 + 1 : ℤ) < 2 * (s2 + 1) * (s2 + 1) := by exact_mod_cast h2b
    rcases le_or_gt ζ.x s2 with h | h
    · nlinarith
    · nlinarith
  · rw [stormer_x_cube] at hx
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
      · rw [stormer_hasDiv_of_prime p hp] at h
        exact absurd h (by decide)
      · exact stormer_cert_sound D x1 y1 p c hcert ζ hx hy
    · have hd0 : (0 : ℤ) ≤ D := by positivity
      obtain ⟨hge, -⟩ := stormer_x_pow_ge hd0 ζ hζx hζy.le p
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

theorem stormer_isFund (D x1 y1 s2 s3 B : ℕ) (cs : List (ℕ × ℕ × ℕ)) (hx1 : 2 ≤ x1)
    (hf : stormer_fund D x1 y1 s2 s3 B cs = true)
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
    exact stormer_not_pow D x1 y1 s2 s3 B cs hf (η ^ t) hζx hζy _ hp hx hy

theorem stormer_Ufin : [2, 3, 5, 7, 11, 13, 17, 19].all
    (fun q => (List.range q).all (fun c => stormer_uchk q c)) = true := by
  decide +kernel

theorem stormer_Mfin : (List.range 23).all (fun p => (List.range 11).all (fun k =>
    p * k < 11 || stormer_M.any (fun m => p * k % m == 0))) = true := by
  decide +kernel

theorem stormer_uchk_sound (q c : ℕ) (h : stormer_uchk q c = true) (d : ℕ) (hd : d.Prime)
    (hd23 : 23 ≤ d) : ((stormer_f q c)^[d] (0, 1)).1 ≠ 0 := by
  unfold stormer_uchk at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hT : 0 < stormer_per q c := by unfold stormer_per; omega
  have hper : Function.IsPeriodicPt (stormer_f q c) (stormer_per q c) (0, 1) := by
    unfold Function.IsPeriodicPt Function.IsFixedPt
    exact Prod.ext h1 h2
  have hcop : Nat.Coprime d (stormer_per q c) := by
    rw [Nat.Prime.coprime_iff_not_dvd hd]
    intro hdT
    rcases h3 d (by have := Nat.le_of_dvd hT hdT; omega) with (h | h) | h
    · omega
    · exact h (Nat.mod_eq_zero_of_dvd hdT)
    · rw [stormer_hasDiv_of_prime d hd] at h
      exact absurd h (by decide)
  rw [← hper.iterate_mod_apply]
  rcases h4 (d % stormer_per q c) (Nat.mod_lt _ hT) with h | h
  · exfalso
    apply h
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop
  · exact h

theorem stormer_iter (q c : ℕ) (hq : 2 ≤ q) (U : ℕ → ℕ) (x1 : ℕ) (hc : c = x1 % q)
    (h0 : U 0 = 0) (h1 : U 1 = 1) (hrec : ∀ j, U (j + 2) + U j = 2 * x1 * U (j + 1)) :
    ∀ j, (stormer_f q c)^[j] (0, 1) = (U j % q, U (j + 1) % q)
  | 0 => by simp [h0, h1, Nat.mod_eq_of_lt (by omega : 1 < q)]
  | j + 1 => by
    rw [Function.iterate_succ_apply', stormer_iter q c hq U x1 hc h0 h1 hrec j]
    unfold stormer_f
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

theorem stormer_big_prime (D x1 y1 : ℕ) (hpell : x1 * x1 = D * y1 * y1 + 1) (hx1 : 2 ≤ x1)
    (hy1 : 0 < y1) (d : ℕ) (hd : d.Prime) (hd23 : 23 ≤ d)
    (hs : stormer_sm (stormer_pw D x1 y1 d).2) : False := by
  set U : ℕ → ℕ := fun j => (stormer_pw D x1 y1 j).2 / y1 with hUdef
  have hdv : ∀ j, y1 ∣ (stormer_pw D x1 y1 j).2 := fun j => by
    have := stormer_pw_dvd D x1 y1 1 j
    rwa [one_mul, (show (stormer_pw D x1 y1 1).2 = y1 by simp [stormer_pw])] at this
  have hU : ∀ j, (stormer_pw D x1 y1 j).2 = y1 * U j := fun j =>
    (Nat.mul_div_cancel' (hdv j)).symm
  have hU0 : U 0 = 0 := by simp [U, stormer_pw]
  have hU1 : U 1 = 1 := by simp [U, stormer_pw, Nat.div_self hy1]
  have hUrec : ∀ j, U (j + 2) + U j = 2 * x1 * U (j + 1) := by
    intro j
    have := stormer_pw_rec D x1 y1 hpell j
    rw [hU, hU, hU] at this
    apply Nat.eq_of_mul_eq_mul_left hy1
    rw [mul_add, this]
    ring
  have hnd : ∀ q ∈ [2, 3, 5, 7, 11, 13, 17, 19], ¬ q ∣ U d := by
    intro q hq hqd
    have hq2 : 2 ≤ q := by simp at hq; omega
    have hchk : stormer_uchk q (x1 % q) = true :=
      List.all_eq_true.1 (List.all_eq_true.1 stormer_Ufin q hq) (x1 % q)
        (List.mem_range.2 (Nat.mod_lt _ (by omega)))
    have := stormer_uchk_sound q (x1 % q) hchk d hd hd23
    rw [stormer_iter q (x1 % q) hq2 U x1 rfl hU0 hU1 hUrec d] at this
    exact this (Nat.mod_eq_zero_of_dvd hqd)
  have hsU : stormer_sm (U d) := stormer_sm_of_dvd (by rw [hU]; exact dvd_mul_left _ _) hs
  have hUd1 : U d = 1 := by
    by_contra hne
    have hp := Nat.minFac_prime hne
    exact hnd _ (stormer_mem_P _ hp (hsU _ hp (Nat.minFac_dvd _))) (Nat.minFac_dvd _)
  have hge := stormer_pw_two D x1 y1 hx1 (d - 2)
  have hge2 := stormer_pw_ge D x1 y1 hx1 (d - 2)
  rw [show d - 2 + 2 = d by omega, hU d, hUd1] at hge
  omega

theorem stormer_Mlem (k : ℕ) (hk : 11 ≤ k) :
    ∃ d, d ∣ k ∧ (d ∈ stormer_M ∨ (d.Prime ∧ 23 ≤ d)) := by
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
    · have := List.all_eq_true.1 (List.all_eq_true.1 stormer_Mfin k.minFac
        (List.mem_range.2 (by omega))) k' (List.mem_range.2 (by omega))
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at this
      rcases this with h | ⟨m, hm, hmk⟩
      · rw [← hk'] at h; omega
      · exact ⟨m, by rw [hk']; exact Nat.dvd_of_mod_eq_zero hmk, Or.inl hm⟩

theorem stormer_sp_mem : ∀ (ps : List ℕ) (D : ℕ), (∀ p ∈ ps, 2 ≤ p) → Squarefree D →
    (∀ p, p.Prime → p ∣ D → p ∈ ps) → D ∈ stormer_sp ps
  | [], D, _, _, hD => by
    simp only [stormer_sp, List.mem_singleton]
    exact Nat.eq_one_iff_not_exists_prime_dvd.2 (fun p hp hpd => by simpa using hD p hp hpd)
  | p :: ps, D, hps, hsq, hD => by
    simp only [stormer_sp, List.mem_append, List.mem_map]
    by_cases hpD : p ∣ D
    · right
      obtain ⟨D', rfl⟩ := hpD
      refine ⟨D', stormer_sp_mem ps D' (fun q hq => hps q (List.mem_cons_of_mem _ hq))
        hsq.of_mul_right ?_, rfl⟩
      intro q hq hqD'
      rcases List.mem_cons.1 (hD q hq (dvd_mul_of_dvd_right hqD' p)) with rfl | h
      · exfalso
        have := Nat.isUnit_iff.1 (hsq q (mul_dvd_mul_left q hqD'))
        have := hps q (List.mem_cons_self ..)
        omega
      · exact h
    · left
      refine stormer_sp_mem ps D (fun q hq => hps q (List.mem_cons_of_mem _ hq)) hsq ?_
      intro q hq hqD
      rcases List.mem_cons.1 (hD q hq hqD) with rfl | h
      · exact absurd hqD hpD
      · exact h

theorem stormer_entry (D x1 y1 s2 s3 B : ℕ) (cs : List (ℕ × ℕ × ℕ))
    (h : stormer_ok D x1 y1 s2 s3 B cs = true) (x y : ℕ) (hy : 0 < y)
    (hxy : x ^ 2 = D * y ^ 2 + 1) (hs : stormer_sm y) : x ≤ 23718421 := by
  unfold stormer_ok at h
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
  have hfund : Pell.IsFundamental ε := stormer_isFund D x1 y1 s2 s3 B cs hx1 hf ε hεx hεy
  set σ : Pell.Solution₁ (D : ℤ) := Pell.Solution₁.mk x y hxyz with hσdef
  have hσx : σ.x = x := Pell.Solution₁.x_mk _ _ _
  have hσy : σ.y = y := Pell.Solution₁.y_mk _ _ _
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; simp at hxy
    · exact h
  obtain ⟨k, hk⟩ := hfund.eq_pow_of_nonneg (by rw [hσx]; exact_mod_cast hx0)
    (by rw [hσy]; positivity)
  obtain ⟨hkx, hky⟩ := stormer_pow_eq D x1 y1 ε hεx hεy k
  rw [← hk, hσx] at hkx
  rw [← hk, hσy] at hky
  have hx' : x = (stormer_pw D x1 y1 k).1 := by exact_mod_cast hkx
  have hy' : y = (stormer_pw D x1 y1 k).2 := by exact_mod_cast hky
  have hk10 : k ≤ 10 := by
    by_contra hk11
    obtain ⟨d, ⟨e, rfl⟩, hd⟩ := stormer_Mlem k (by omega)
    have hsd : stormer_sm (stormer_pw D x1 y1 d).2 :=
      stormer_sm_of_dvd (stormer_pw_dvd D x1 y1 d e) (hy' ▸ hs)
    rcases hd with hdM | ⟨hdp, hd23⟩
    · apply hM d hdM
      apply stormer_cof_eq_one _ _ hsd
      have hd1 : 1 ≤ d := by
        rcases Nat.eq_zero_or_pos d with h0 | h0
        · rw [h0, zero_mul] at hk11; omega
        · exact h0
      have := stormer_pw_ge D x1 y1 hx1 (d - 1)
      rw [show d - 1 + 1 = d by omega] at this
      omega
    · exact stormer_big_prime D x1 y1 hpell hx1 hy1 d hdp hd23 hsd
  rcases hK k (by omega) with h | h
  · exact absurd (stormer_cof_eq_one _ (hy' ▸ hy) (hy' ▸ hs)) h
  · rw [hx']; exact h

def stormer_T : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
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
theorem stormer_T_ok : stormer_T.all (fun e => stormer_ok e.1 e.2.1 e.2.2.1 e.2.2.2.1
    e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2) = true := by
  decide +kernel

theorem stormer_Dcover : (stormer_sp [2, 3, 5, 7, 11, 13, 17, 19]).all
    (fun d => d == 1 || stormer_T.any (fun e => e.1 == d)) = true := by
  decide +kernel

theorem stormer_bound (n : ℕ) (hn : 0 < n)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n * (n + 1) → p ≤ 19) : n ≤ 11859210 := by
  have hN : 0 < 4 * (n * (n + 1)) := by positivity
  obtain ⟨D, y, hD0, hy0, hDy, hDsq⟩ := Nat.sq_mul_squarefree_of_pos hN
  have hsN : stormer_sm (4 * (n * (n + 1))) := by
    intro p hp hpd
    rcases (Nat.Prime.dvd_mul hp).1 hpd with h | h
    · exact (Nat.le_of_dvd (by norm_num) h).trans (by norm_num)
    · exact hs p hp h
  have hsD : stormer_sm D := stormer_sm_of_dvd (Dvd.intro_left _ hDy) hsN
  have hyN : y ∣ 4 * (n * (n + 1)) := by
    rw [← hDy]; exact Dvd.intro (y * D) (by ring)
  have hsy : stormer_sm y := stormer_sm_of_dvd hyN hsN
  have hDy' : D * y ^ 2 = 4 * (n * (n + 1)) := by rw [mul_comm]; exact hDy
  have hxy : (2 * n + 1) ^ 2 = D * y ^ 2 + 1 := by
    rw [hDy']; ring
  have hD1 : D ≠ 1 := by
    rintro rfl
    rcases le_or_gt y (2 * n) with h | h <;> nlinarith
  have hmem : D ∈ stormer_sp [2, 3, 5, 7, 11, 13, 17, 19] :=
    stormer_sp_mem _ D (by decide) hDsq (fun p hp hpd => stormer_mem_P p hp (hsD p hp hpd))
  have hcov := List.all_eq_true.1 stormer_Dcover D hmem
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hcov
  rcases hcov with h | ⟨e, he, heD⟩
  · exact absurd h hD1
  · have hok := List.all_eq_true.1 stormer_T_ok e he
    obtain ⟨D', x1, y1, s2, s3, B, cs⟩ := e
    dsimp only at heD hok
    subst heD
    have := stormer_entry D' x1 y1 s2 s3 B cs hok (2 * n + 1) y hy0 hxy hsy
    omega


/-! A positive `n` with `n (n + 1)` free of primes above `19` is `2 ^ a * 3 ^ b * ... * 19 ^ h`. The kernel
runs over all such exponent tuples with product at most `11859210` (pruning a branch once its partial product
is too large), and for each product `m` either finds `m` in the table or finds a divisor `r > 1` of `m + 1`
with no prime factor up to `19` (what is left of `m + 1` after dividing out the primes up to `19`), so that
`m + 1` has a prime factor above `19`. -/

/-- The table of `H2`. -/
def a034878_T : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 32, 33, 34, 35, 38, 39, 44, 48, 49, 50, 51, 54, 55, 56, 63, 64, 65, 75, 76, 77, 80, 84, 90, 95, 98, 99, 104, 119, 120, 125, 132, 135, 143, 152, 153, 168, 169, 170, 175, 189, 195, 208, 209, 220, 224, 242, 255, 272, 285, 288, 323, 324, 342, 350, 351, 360, 363, 374, 384, 399, 440, 441, 455, 475, 494, 512, 539, 560, 594, 624, 675, 714, 728, 832, 935, 968, 1000, 1088, 1155, 1215, 1224, 1274, 1330, 1444, 1520, 1539, 1700, 1715, 1728, 2057, 2079, 2375, 2400, 2430, 2431, 2499, 2600, 2925, 3024, 3135, 3249, 4095, 4199, 4224, 4374, 4913, 5775, 5831, 5928, 5984, 6174, 6655, 6859, 9800, 10240, 10647, 10829, 12375, 12635, 13376, 14079, 14364, 14399, 23408, 27455, 28560, 28899, 31212, 37179, 43680, 89375, 104975, 123200, 165375, 194480, 228095, 336140, 601425, 633555, 709631, 5909760, 11859210]

theorem a034878_small (q : ℕ) (hq : q.Prime) (h : q ≤ 19) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 := by
  interval_cases q <;> first | omega | (exfalso; norm_num at hq)

/-- A positive number with no prime factor above `19` is a product of powers of the primes up to `19`. -/
theorem a034878_form (m : ℕ) (hm : 0 < m) (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 19) :
    ∃ a b c d e f g h : ℕ, m = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f * 17 ^ g * 19 ^ h := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h1 : m = 1
    · exact ⟨0, 0, 0, 0, 0, 0, 0, 0, by simp [h1]⟩
    have hp := Nat.minFac_prime h1
    obtain ⟨k, hk⟩ := Nat.minFac_dvd m
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0, mul_zero] at hk
        omega
      · exact h0
    have h2k : 2 * k ≤ m.minFac * k := Nat.mul_le_mul_right k hp.two_le
    have hlt : k < m := by
      calc k < 2 * k := by omega
        _ ≤ m.minFac * k := h2k
        _ = m := hk.symm
    have hks : ∀ p : ℕ, p.Prime → p ∣ k → p ≤ 19 := fun p pp hpk =>
      hs p pp (by rw [hk]; exact dvd_mul_of_dvd_right hpk _)
    obtain ⟨a, b, c, d, e, f, g, h, hkf⟩ := ih k hlt hk0 hks
    have h19 := hs _ hp (Nat.minFac_dvd m)
    rcases a034878_small _ hp h19 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> rw [h2] at hk
    · exact ⟨a + 1, b, c, d, e, f, g, h, by rw [hk, hkf]; ring⟩
    · exact ⟨a, b + 1, c, d, e, f, g, h, by rw [hk, hkf]; ring⟩
    · exact ⟨a, b, c + 1, d, e, f, g, h, by rw [hk, hkf]; ring⟩
    · exact ⟨a, b, c, d + 1, e, f, g, h, by rw [hk, hkf]; ring⟩
    · exact ⟨a, b, c, d, e + 1, f, g, h, by rw [hk, hkf]; ring⟩
    · exact ⟨a, b, c, d, e, f + 1, g, h, by rw [hk, hkf]; ring⟩
    · exact ⟨a, b, c, d, e, f, g + 1, h, by rw [hk, hkf]; ring⟩
    · exact ⟨a, b, c, d, e, f, g, h + 1, by rw [hk, hkf]; ring⟩

/-- What is left of `x` after dividing out `p`, at most `f` times. -/
def a034878_dv (p : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x => if x % p == 0 then a034878_dv p f (x / p) else x

/-- What is left of `x` after dividing out the primes up to `19`. -/
def a034878_strip (x : ℕ) : ℕ :=
  a034878_dv 19 30 (a034878_dv 17 30 (a034878_dv 13 30 (a034878_dv 11 30
    (a034878_dv 7 30 (a034878_dv 5 30 (a034878_dv 3 30 (a034878_dv 2 30 x)))))))

/-- A witness that `x` has a prime factor above `19`. -/
def a034878_wit (x : ℕ) : Bool :=
  let r := a034878_strip x
  r != 1 && x % r == 0 && r % 2 != 0 && r % 3 != 0 && r % 5 != 0 && r % 7 != 0 && r % 11 != 0 &&
    r % 13 != 0 && r % 17 != 0 && r % 19 != 0

theorem a034878_wit_sound (x : ℕ) (h : a034878_wit x = true) (hs : ∀ p : ℕ, p.Prime → p ∣ x → p ≤ 19) :
    False := by
  simp only [a034878_wit, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  generalize a034878_strip x = r at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩, h23⟩ := h
  have hq := Nat.minFac_prime h1
  have hqr : r.minFac ∣ r := Nat.minFac_dvd r
  have hqx : r.minFac ∣ x := dvd_trans hqr (Nat.dvd_of_mod_eq_zero h2)
  have hle := hs _ hq hqx
  rcases a034878_small _ hq hle with e | e | e | e | e | e | e | e <;> rw [e] at hqr <;> omega

/-- The check for one product `m`: too large, or `m + 1` has a prime factor above `19`, or `m` is listed. -/
def a034878_leaf (m : ℕ) : Bool :=
  decide (11859210 < m) || a034878_wit (m + 1) || decide (m ∈ a034878_T)

theorem a034878_leaf_sound (m : ℕ) (hl : a034878_leaf m = true) (hm : m ≤ 11859210)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m + 1 → p ≤ 19) : m ∈ a034878_T := by
  simp only [a034878_leaf, Bool.or_eq_true, decide_eq_true_eq] at hl
  rcases hl with (h | h) | h
  · omega
  · exact (a034878_wit_sound (m + 1) h hs).elim
  · exact h
def a034878_chk : Bool :=
  (List.range 24).all fun a =>
    decide (11859210 < 2 ^ a) ||
    (List.range 15).all fun b =>
      decide (11859210 < 2 ^ a * 3 ^ b) ||
      (List.range 11).all fun c =>
        decide (11859210 < 2 ^ a * 3 ^ b * 5 ^ c) ||
        (List.range 9).all fun d =>
          decide (11859210 < 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) ||
          (List.range 7).all fun e =>
            decide (11859210 < 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e) ||
            (List.range 7).all fun f =>
              decide (11859210 < 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f) ||
              (List.range 6).all fun g =>
                decide (11859210 < 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f * 17 ^ g) ||
                (List.range 6).all fun h =>
                  a034878_leaf (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f * 17 ^ g * 19 ^ h)

theorem a034878_chk_ok : a034878_chk = true := by decide +kernel

theorem census (n : ℕ) (hn : 0 < n) (hN : n ≤ 11859210)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n * (n + 1) → p ≤ 19) :
    n ∈ (([
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
    13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26,
    27, 32, 33, 34, 35, 38, 39, 44, 48, 49, 50, 51,
    54, 55, 56, 63, 64, 65, 75, 76, 77, 80, 84, 90,
    95, 98, 99, 104, 119, 120, 125, 132, 135, 143, 152, 153,
    168, 169, 170, 175, 189, 195, 208, 209, 220, 224, 242, 255,
    272, 285, 288, 323, 324, 342, 350, 351, 360, 363, 374, 384,
    399, 440, 441, 455, 475, 494, 512, 539, 560, 594, 624, 675,
    714, 728, 832, 935, 968, 1000, 1088, 1155, 1215, 1224, 1274, 1330,
    1444, 1520, 1539, 1700, 1715, 1728, 2057, 2079, 2375, 2400, 2430, 2431,
    2499, 2600, 2925, 3024, 3135, 3249, 4095, 4199, 4224, 4374, 4913, 5775,
    5831, 5928, 5984, 6174, 6655, 6859, 9800, 10240, 10647, 10829, 12375, 12635,
    13376, 14079, 14364, 14399, 23408, 27455, 28560, 28899, 31212, 37179, 43680, 89375,
    104975, 123200, 165375, 194480, 228095, 336140, 601425, 633555, 709631, 5909760, 11859210] : List ℕ)) := by
  have hs0 : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 19 := fun p pp h => hs p pp (dvd_mul_of_dvd_left h _)
  have hs1 : ∀ p : ℕ, p.Prime → p ∣ n + 1 → p ≤ 19 := fun p pp h => hs p pp (dvd_mul_of_dvd_right h _)
  obtain ⟨a, b, c, d, e, f, g, h, hf⟩ := a034878_form n hn hs0
  have hc := a034878_chk_ok
  simp only [a034878_chk, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hc
  have q1 : 2 ^ a ≤ n := Nat.le_of_dvd hn ⟨3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f * 17 ^ g * 19 ^ h, by subst hf; ring⟩
  have q2 : 2 ^ a * 3 ^ b ≤ n := Nat.le_of_dvd hn ⟨5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f * 17 ^ g * 19 ^ h, by subst hf; ring⟩
  have q3 : 2 ^ a * 3 ^ b * 5 ^ c ≤ n := Nat.le_of_dvd hn ⟨7 ^ d * 11 ^ e * 13 ^ f * 17 ^ g * 19 ^ h, by subst hf; ring⟩
  have q4 : 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d ≤ n := Nat.le_of_dvd hn ⟨11 ^ e * 13 ^ f * 17 ^ g * 19 ^ h, by subst hf; ring⟩
  have q5 : 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e ≤ n := Nat.le_of_dvd hn ⟨13 ^ f * 17 ^ g * 19 ^ h, by subst hf; ring⟩
  have q6 : 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f ≤ n := Nat.le_of_dvd hn ⟨17 ^ g * 19 ^ h, by subst hf; ring⟩
  have q7 : 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f * 17 ^ g ≤ n := Nat.le_of_dvd hn ⟨19 ^ h, by subst hf; ring⟩
  have q8 : 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f * 17 ^ g * 19 ^ h ≤ n := Nat.le_of_dvd hn ⟨1, by subst hf; ring⟩
  have r0 : 2 ^ a ≤ n := Nat.le_of_dvd hn ⟨3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f * 17 ^ g * 19 ^ h, by subst hf; ring⟩
  have x0 : a < 24 := by
    by_contra hx
    have h1 : 2 ^ 24 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (2 : ℕ) ^ 24 ≤ 11859210 := le_trans h1 (le_trans r0 hN)
    norm_num at h2
  have r1 : 3 ^ b ≤ n := Nat.le_of_dvd hn ⟨2 ^ a * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f * 17 ^ g * 19 ^ h, by subst hf; ring⟩
  have x1 : b < 15 := by
    by_contra hx
    have h1 : 3 ^ 15 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (3 : ℕ) ^ 15 ≤ 11859210 := le_trans h1 (le_trans r1 hN)
    norm_num at h2
  have r2 : 5 ^ c ≤ n := Nat.le_of_dvd hn ⟨2 ^ a * 3 ^ b * 7 ^ d * 11 ^ e * 13 ^ f * 17 ^ g * 19 ^ h, by subst hf; ring⟩
  have x2 : c < 11 := by
    by_contra hx
    have h1 : 5 ^ 11 ≤ 5 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (5 : ℕ) ^ 11 ≤ 11859210 := le_trans h1 (le_trans r2 hN)
    norm_num at h2
  have r3 : 7 ^ d ≤ n := Nat.le_of_dvd hn ⟨2 ^ a * 3 ^ b * 5 ^ c * 11 ^ e * 13 ^ f * 17 ^ g * 19 ^ h, by subst hf; ring⟩
  have x3 : d < 9 := by
    by_contra hx
    have h1 : 7 ^ 9 ≤ 7 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (7 : ℕ) ^ 9 ≤ 11859210 := le_trans h1 (le_trans r3 hN)
    norm_num at h2
  have r4 : 11 ^ e ≤ n := Nat.le_of_dvd hn ⟨2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 13 ^ f * 17 ^ g * 19 ^ h, by subst hf; ring⟩
  have x4 : e < 7 := by
    by_contra hx
    have h1 : 11 ^ 7 ≤ 11 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (11 : ℕ) ^ 7 ≤ 11859210 := le_trans h1 (le_trans r4 hN)
    norm_num at h2
  have r5 : 13 ^ f ≤ n := Nat.le_of_dvd hn ⟨2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 17 ^ g * 19 ^ h, by subst hf; ring⟩
  have x5 : f < 7 := by
    by_contra hx
    have h1 : 13 ^ 7 ≤ 13 ^ f := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (13 : ℕ) ^ 7 ≤ 11859210 := le_trans h1 (le_trans r5 hN)
    norm_num at h2
  have r6 : 17 ^ g ≤ n := Nat.le_of_dvd hn ⟨2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f * 19 ^ h, by subst hf; ring⟩
  have x6 : g < 6 := by
    by_contra hx
    have h1 : 17 ^ 6 ≤ 17 ^ g := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (17 : ℕ) ^ 6 ≤ 11859210 := le_trans h1 (le_trans r6 hN)
    norm_num at h2
  have r7 : 19 ^ h ≤ n := Nat.le_of_dvd hn ⟨2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f * 17 ^ g, by subst hf; ring⟩
  have x7 : h < 6 := by
    by_contra hx
    have h1 : 19 ^ 6 ≤ 19 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (19 : ℕ) ^ 6 ≤ 11859210 := le_trans h1 (le_trans r7 hN)
    norm_num at h2
  rcases hc a x0 with hx | hc
  · exact absurd (lt_of_lt_of_le hx (le_trans q1 hN)) (lt_irrefl _)
  rcases hc b x1 with hx | hc
  · exact absurd (lt_of_lt_of_le hx (le_trans q2 hN)) (lt_irrefl _)
  rcases hc c x2 with hx | hc
  · exact absurd (lt_of_lt_of_le hx (le_trans q3 hN)) (lt_irrefl _)
  rcases hc d x3 with hx | hc
  · exact absurd (lt_of_lt_of_le hx (le_trans q4 hN)) (lt_irrefl _)
  rcases hc e x4 with hx | hc
  · exact absurd (lt_of_lt_of_le hx (le_trans q5 hN)) (lt_irrefl _)
  rcases hc f x5 with hx | hc
  · exact absurd (lt_of_lt_of_le hx (le_trans q6 hN)) (lt_irrefl _)
  rcases hc g x6 with hx | hc
  · exact absurd (lt_of_lt_of_le hx (le_trans q7 hN)) (lt_irrefl _)
  have hl := hc h x7
  rw [← hf] at hl
  exact a034878_leaf_sound n hl hN hs1


/-! ## The odd case

Following `smooth19_of_count` in reductions/oeis-a034878.R1.H1.R1.lean (even case): by the census
`k - 1` lies in Lehmer's table. For each odd candidate, cancelling the factorial containing the
largest prime `P ≤ k` leaves a Jordan–Pólya number `k (k-1) ⋯ (k-d+1)` with `d ≤ k - P`, and the
prime budget `p!^(v_p N) ∣ N` refutes all of them except `81 · 80 = 6480`, done by hand.
-/

namespace A034878Odd

open OMA.S_oeis_a034878

theorem blocks {p : ℕ} (hp : 0 < p) (b : ℕ) :
    p.factorial^b * b.factorial ∣ (p*b).factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h := Nat.factorial_mul_factorial_dvd_factorial_add (p-1) (p*b)
    have h1 := mul_dvd_mul_left (p*(b+1)) h
    have he : p*(b+1) = (p-1+p*b)+1 := by rw [Nat.mul_add,Nat.mul_one]; omega
    have step : (p*b).factorial * (p.factorial*(b+1)) ∣ (p*(b+1)).factorial := by
      calc
        _ = (p*(b+1))*((p-1).factorial*(p*b).factorial) := by
          rw [← Nat.mul_factorial_pred hp.ne']; ring
        _ ∣ (p*(b+1))*(p-1+p*b).factorial := h1
        _ = (p*(b+1)).factorial := by conv_rhs => rw [he,Nat.factorial_succ,← he]
    calc
      _ = (p.factorial^b*b.factorial)*(p.factorial*(b+1)) := by
        rw [pow_succ,Nat.factorial_succ]; ring
      _ ∣ _ := (mul_dvd_mul_right ih _).trans step

theorem prime_factorial_power {p : ℕ} (hp : p.Prime) (n : ℕ) :
    p.factorial^(n.factorial.factorization p) ∣ n.factorial := by
  let : Fact p.Prime := ⟨hp⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · simp [hn]
    have hb := ih (n/p) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt)
    have he : n.factorial.factorization p = (n/p).factorial.factorization p+n/p := by
      simp only [Nat.factorization_def _ hp]
      rw [← padicValNat_mul_div_factorial (p := p) n,padicValNat_factorial_mul]
    rw [he,pow_add,mul_comm]
    exact ((mul_dvd_mul_left _ hb).trans (blocks hp.pos (n/p))).trans
      (Nat.factorial_dvd_factorial (Nat.mul_div_le n p))

theorem prod_pos (l : List ℕ) : 0 < (l.map Nat.factorial).prod := by
  induction l with
  | nil => decide
  | cons m l ih => exact Nat.mul_pos (Nat.factorial_pos _) ih

theorem prime_budget {N p : ℕ} (h : IsJordanPolya N) (hp : p.Prime) :
    p.factorial^(N.factorization p) ∣ N := by
  obtain ⟨l,rfl⟩ := h
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons,List.prod_cons,Nat.factorization_mul (Nat.factorial_ne_zero _)
      (prod_pos l).ne',Finsupp.add_apply,pow_add]
    exact Nat.mul_dvd_mul (prime_factorial_power hp m) ih

theorem split_prime {P : ℕ} (hP : P.Prime) (w : List ℕ) (hw : P ∣ (w.map Nat.factorial).prod) :
    ∃ m ∈ w, P ≤ m ∧ ∃ rest : List ℕ,
      (w.map Nat.factorial).prod = m.factorial*(rest.map Nat.factorial).prod := by
  induction w with
  | nil => exact (hP.not_dvd_one (by simpa using hw)).elim
  | cons a t ih =>
    rw [List.map_cons,List.prod_cons] at hw
    rcases hP.dvd_mul.mp hw with ha|ht
    · exact ⟨a,List.mem_cons_self,hP.dvd_factorial.mp ha,t,rfl⟩
    · obtain ⟨m,hm,hmP,v,hv⟩ := ih ht
      exact ⟨m,List.mem_cons_of_mem _ hm,hmP,a::v,by simp only [List.map_cons,List.prod_cons,hv]; ring⟩

theorem extract {k p : ℕ} (hk : 3 ≤ k) (hp : p.Prime) (hpk : p ≤ k)
    (hs : InA034878 k) : ∃ d, 0 < d ∧ d ≤ k-p ∧ IsJordanPolya (k.descFactorial d) := by
  obtain ⟨l,hlt,hprod⟩ := hs
  let P := Nat.findGreatest Nat.Prime k
  have hP : P.Prime := Nat.findGreatest_spec hpk hp
  have hpP : p ≤ P := Nat.le_findGreatest hpk hp
  have hdiv : P ∣ (l.map Nat.factorial).prod := by
    rw [hprod]; exact Nat.dvd_factorial hP.pos (Nat.findGreatest_le k)
  obtain ⟨m,hm,hpm,w,hw⟩ := split_prime hP l hdiv
  have hmk := hlt m hm
  let d := k-m
  have hf := Nat.factorial_mul_descFactorial (show d ≤ k by dsimp [d]; omega)
  rw [show k-d=m by dsimp [d]; omega] at hf
  rw [hprod,← hf] at hw
  have ht : IsJordanPolya (k.descFactorial d) :=
    ⟨w,(Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m) hw).symm⟩
  exact ⟨d,by dsimp [d]; omega,by dsimp [d]; omega,ht⟩

theorem jp_eq_one_of_odd {k : ℕ} (hjp : IsJordanPolya k) (hodd : ¬ 2 ∣ k) :
    k = 1 := by
  obtain ⟨l, rfl⟩ := hjp
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons] at hodd ⊢
    have ha : a.factorial = 1 := by
      apply Nat.factorial_eq_one.mpr
      by_contra! h
      exact hodd (dvd_mul_of_dvd_left (Nat.dvd_factorial (by decide) h) _)
    simpa [ha] using ih (by simpa [ha] using hodd)

theorem fact_le_of_dvd {m N : ℕ} (hN : 0 < N) (B : ℕ) (hB : ¬ B.factorial ∣ N)
    (h : m.factorial ∣ N) : m < B := by
  by_contra hc
  exact hB ((Nat.factorial_dvd_factorial (by omega)).trans h)

theorem not_jp_54 : ¬ IsJordanPolya 54 := by
  rintro ⟨l, hl⟩
  obtain ⟨m, -, hm, rest, hr⟩ := split_prime Nat.prime_three l (by rw [hl]; decide)
  rw [hl] at hr
  have hd : m.factorial ∣ 54 := ⟨_, hr⟩
  have := fact_le_of_dvd (by decide) 4 (by decide) hd
  have hm3 : m = 3 := by omega
  subst hm3
  have h9 : (rest.map Nat.factorial).prod = 9 := by
    have : (54:ℕ) = 6 * 9 := by norm_num
    rw [this, show (3:ℕ).factorial = 6 by decide] at hr
    omega
  have := jp_eq_one_of_odd ⟨rest, h9⟩ (by decide)
  omega

theorem not_jp_6480 : ¬ IsJordanPolya 6480 := by
  rintro ⟨l, hl⟩
  obtain ⟨m, -, hm, rest, hr⟩ := split_prime (by norm_num : Nat.Prime 5) l (by rw [hl]; decide)
  rw [hl] at hr
  have hd : m.factorial ∣ 6480 := ⟨_, hr⟩
  have := fact_le_of_dvd (by decide) 7 (by decide) hd
  have hcase : m = 5 ∨ m = 6 := by omega
  rcases hcase with rfl | rfl
  · rw [show (5:ℕ).factorial = 120 by decide] at hr
    have h54 : (rest.map Nat.factorial).prod = 54 := by omega
    exact not_jp_54 ⟨rest, h54⟩
  · rw [show (6:ℕ).factorial = 720 by decide] at hr
    have h9 : (rest.map Nat.factorial).prod = 9 := by omega
    have := jp_eq_one_of_odd ⟨rest, h9⟩ (by decide)
    omega

def ps : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43]

def check (n : ℕ) : Bool := ps.all (fun p => (List.range 10).all
    (fun e => decide (p^e ∣ n → p.factorial^e ∣ n)))

theorem hcheck {n : ℕ} (h : IsJordanPolya n) : check n = true := by
  have primes : ps.all (fun p => decide p.Prime) = true := by decide +kernel
  have hn : n ≠ 0 := by obtain ⟨l,rfl⟩ := h; exact (prod_pos l).ne'
  apply List.all_eq_true.mpr
  intro p hp
  have hp' := of_decide_eq_true (List.all_eq_true.mp primes p hp)
  apply List.all_eq_true.mpr
  intro e _
  apply decide_eq_true
  intro hd
  exact (Nat.pow_dvd_pow _ ((hp'.pow_dvd_iff_le_factorization hn).mp hd)).trans (prime_budget h hp')

def anchors : List (ℕ × ℕ) := [(81, 79), (10241, 10223),
  (27, 23), (33, 31), (35, 31), (49, 47), (51, 47), (57, 53), (65, 61), (77, 73), (121, 113),
  (171, 167), (209, 199), (221, 211), (225, 223), (273, 271), (289, 283), (325, 317), (343, 337),
  (385, 383), (495, 491), (513, 509), (561, 557), (625, 619), (715, 709), (833, 829), (1001, 997),
  (1089, 1087), (1275, 1259), (1331, 1327), (1445, 1439), (1521, 1511), (1729, 1723), (2401, 2399),
  (2431, 2423), (2601, 2593), (3025, 3023), (4225, 4219), (5985, 5981), (9801, 9791),
  (13377, 13367), (14365, 14347), (23409, 23399), (28561, 28559), (31213, 31193), (43681, 43669),
  (123201, 123191), (194481, 194479), (336141, 336121), (5909761, 5909759), (11859211, 11859187)]

theorem passed : anchors.all (fun a =>
    decide (2 ≤ a.2 ∧ a.2.minFac = a.2 ∧ a.2 ≤ a.1) &&
    (List.range (a.1-a.2+1)).all (fun d => decide (d < 1) || !(check (a.1.descFactorial d)) ||
      decide (a.1.descFactorial d = 6480))) = true := by
  decide +kernel

def L : List ℕ := [
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
    13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26,
    27, 32, 33, 34, 35, 38, 39, 44, 48, 49, 50, 51,
    54, 55, 56, 63, 64, 65, 75, 76, 77, 80, 84, 90,
    95, 98, 99, 104, 119, 120, 125, 132, 135, 143, 152, 153,
    168, 169, 170, 175, 189, 195, 208, 209, 220, 224, 242, 255,
    272, 285, 288, 323, 324, 342, 350, 351, 360, 363, 374, 384,
    399, 440, 441, 455, 475, 494, 512, 539, 560, 594, 624, 675,
    714, 728, 832, 935, 968, 1000, 1088, 1155, 1215, 1224, 1274, 1330,
    1444, 1520, 1539, 1700, 1715, 1728, 2057, 2079, 2375, 2400, 2430, 2431,
    2499, 2600, 2925, 3024, 3135, 3249, 4095, 4199, 4224, 4374, 4913, 5775,
    5831, 5928, 5984, 6174, 6655, 6859, 9800, 10240, 10647, 10829, 12375, 12635,
    13376, 14079, 14364, 14399, 23408, 27455, 28560, 28899, 31212, 37179, 43680, 89375,
    104975, 123200, 165375, 194480, 228095, 336140, 601425, 633555, 709631, 5909760, 11859210]

def isP (n : ℕ) : Bool := decide (2 ≤ n) && n.minFac == n

theorem isP_sound {n : ℕ} (h : isP n = true) : n.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact Nat.prime_def_minFac.mpr h

theorem cover : L.all (fun n => decide (n+1 < 3) || decide (2 ∣ n+1) || isP (n+1) || isP n ||
    (isP (n-1) && decide ((n+1) % 16 ≠ 1)) || decide (n+1 = 9) ||
    anchors.any (fun a => a.1 == n+1)) = true := by
  decide +kernel

end A034878Odd

open A034878Odd in
theorem OMA.solution : OMA.R_oeis_a034878_R1_H2_R1.H1 := by
  intro k hk3 hnp hprev hodd hcase hsm hseq
  have hn : 0 < k-1 := by omega
  have hs' : ∀ p : ℕ, p.Prime → p ∣ (k-1)*(k-1+1) → p ≤ 19 := by
    intro p hp hd
    apply hsm p hp
    rwa [show k-1+1 = k by omega, Nat.mul_comm] at hd
  have hL : k-1 ∈ L := census (k-1) hn (stormer_bound (k-1) hn hs') hs'
  have H := List.all_eq_true.mp cover (k-1) hL
  simp only [show k-1+1=k by omega, show k-1-1=k-2 by omega, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at H
  rcases H with (((((h|h)|h)|h)|⟨h1,h2⟩)|h)|⟨a,ha,haK⟩
  · omega
  · exact (hodd h).elim
  · exact (hnp (isP_sound h)).elim
  · exact (hprev (isP_sound h)).elim
  · rcases hcase with hc | hc
    · exact (hc (isP_sound h1)).elim
    · exact (h2 hc).elim
  · exact h
  · exfalso
    have cert := List.all_eq_true.mp passed a ha
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true'] at cert
    obtain ⟨⟨h2, hmin, hle⟩, hd⟩ := cert
    have hpr : a.2.Prime := Nat.prime_def_minFac.mpr ⟨h2, hmin⟩
    obtain ⟨d, hd0, hdk, hjp⟩ := extract hk3 hpr (haK ▸ hle) hseq
    rcases hd d (by omega) with (h|h)|h
    · omega
    · rw [haK] at h
      rw [hcheck hjp] at h
      exact absurd h (by decide)
    · rw [haK] at h
      rw [h] at hjp
      exact not_jp_6480 hjp
