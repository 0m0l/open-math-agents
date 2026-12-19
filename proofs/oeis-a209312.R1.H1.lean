import OMAReductions.R_oeis_a209312_R1

-- Step oeis-a209312.R1.H1: hypothesis H1 of reduction oeis-a209312.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 2 < n → n ≤ 3000 → 0 < a n
-- For each n a witness p (a practical number below n) is listed. Odd n > 3 use the case n - p, n + p both prime; even n
-- mostly use the case n - p, n + p both practical.
-- Practicality is certified by the ascending divisor list d1 < d2 < ... with d_{i+1} ≤ 1 + (d1 + ... + di); the list
-- is computed from the divisors up to sqrt and checked complete, so it equals `Nat.divisors` (adapted from our
-- oeis-a210452.R1.H1 step, submitted, not yet on main). Primality below 6241 is by trial division by the primes
-- below 79. Heavy checks sit in `PLift` defs so they elaborate one at a time (trick from @Genbox's
-- proofs/OeisA111291.colton_conjecture.R1.H1.lean).

namespace OMA.A209312H1

open OMA.S_oeis_a209312

/-- Given a lower bound and a running sum, the list is strictly increasing from the bound and each entry is at most one
more than the running sum of the entries before it (plus the given sum). -/
def cmp : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | p, acc, d :: ds => decide (p < d) && decide (d ≤ acc + 1) && cmp d (acc + d) ds

theorem cmp_lt : ∀ (D : List ℕ) (p acc : ℕ), cmp p acc D = true → (∀ x ∈ D, p < x) ∧ D.Nodup
  | [], _, _, _ => by simp
  | d :: ds, p, acc, h => by
    simp only [cmp, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, _⟩, h3⟩ := h
    obtain ⟨ih1, ih2⟩ := cmp_lt ds d (acc + d) h3
    refine ⟨?_, List.nodup_cons.mpr ⟨fun hm => (ih1 d hm).false, ih2⟩⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact lt_trans h1 (ih1 x hx)

theorem cmp_rep : ∀ (D : List ℕ) (p acc : ℕ), cmp p acc D = true →
    ∀ k ≤ acc + D.sum, ∃ S : List ℕ, S.Sublist D ∧ ∃ j ≤ acc, k = j + S.sum
  | [], _, acc, _, k, hk => ⟨[], List.Sublist.slnil, k, by simpa using hk, by simp⟩
  | d :: ds, p, acc, h, k, hk => by
    simp only [cmp, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, h2⟩, h3⟩ := h
    obtain ⟨S, hS, j, hj, hk'⟩ := cmp_rep ds d (acc + d) h3 k (by simp [List.sum_cons] at hk; omega)
    by_cases hja : j ≤ acc
    · exact ⟨S, hS.cons d, j, hja, hk'⟩
    · exact ⟨d :: S, hS.cons_cons d, j - d, by omega, by simp [List.sum_cons]; omega⟩

/-- Certificate that `M` is practical: `D` is the ascending divisor list, checked complete given `M < (s+1)²`. -/
def pracC (M s : ℕ) (D : List ℕ) : Bool :=
  decide (0 < M) && decide (M < (s + 1) * (s + 1)) && D.all (fun d => M % d == 0) &&
    (List.range (s + 1)).all (fun x => x == 0 || M % x != 0 || (D.contains x && D.contains (M / x))) && cmp 0 0 D

theorem pracC_sound (M s : ℕ) (D : List ℕ) (h : pracC M s D = true) : Practical M := by
  unfold pracC at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨hM, hs⟩, hdiv⟩, hcov⟩, hc⟩ := h
  have hnd := (cmp_lt D 0 0 hc).2
  have hdivs : M.divisors = D.toFinset := by
    ext x
    rw [Nat.mem_divisors, List.mem_toFinset]
    constructor
    · rintro ⟨hx, -⟩
      have hx0 : 0 < x := Nat.pos_of_dvd_of_pos hx hM
      obtain ⟨e, he⟩ := hx
      have he0 : 0 < e := by rcases Nat.eq_zero_or_pos e with h0 | h0 <;> [simp [h0] at he; exact h0] <;> omega
      by_cases hxx : x * x ≤ M
      · have hxs : x < s + 1 := by
          by_contra hc'
          have : (s + 1) * (s + 1) ≤ x * x := Nat.mul_le_mul (by omega) (by omega)
          omega
        rcases hcov x hxs with (h0 | h0) | h0
        · omega
        · exact absurd (Nat.mod_eq_zero_of_dvd ⟨e, he⟩) h0
        · exact h0.1
      · have hex : e < x := by
          by_contra hc'
          have : x * x ≤ x * e := Nat.mul_le_mul_left x (by omega)
          omega
        have hes : e < s + 1 := by
          by_contra hc'
          have h1 : (s + 1) * (s + 1) ≤ e * e := Nat.mul_le_mul (by omega) (by omega)
          have h2 : e * e ≤ x * e := Nat.mul_le_mul_right e hex.le
          rw [Nat.mul_comm x e] at h2
          rw [Nat.mul_comm x e] at he
          omega
        rcases hcov e hes with (h0 | h0) | h0
        · omega
        · exact absurd (Nat.mod_eq_zero_of_dvd ⟨x, by rw [he, Nat.mul_comm]⟩) h0
        · have : M / e = x := by rw [he, Nat.mul_comm]; exact Nat.mul_div_cancel_left x he0
          rw [← this]; exact h0.2
    · intro hx
      exact ⟨Nat.dvd_of_mod_eq_zero (hdiv x hx), by omega⟩
  refine ⟨hM, fun k hk => ?_⟩
  rw [hdivs, List.sum_toFinset _ hnd] at hk
  obtain ⟨S, hS, j, hj, hkS⟩ := cmp_rep D 0 0 hc k (by simpa using hk)
  refine ⟨S.toFinset, ?_, ?_⟩
  · intro x hx
    rw [hdivs, List.mem_toFinset]
    exact hS.subset (List.mem_toFinset.mp hx)
  · rw [List.sum_toFinset _ (hS.nodup hnd)]
    simp only [List.map_id']
    omega

/-- The divisors of `M` that are at most `s`, in ascending order. -/
def small (M s : ℕ) : List ℕ := (List.range (s + 1)).filter (fun x => x != 0 && M % x == 0)

/-- The divisors of `M` in ascending order, from the divisors up to `s` and their cofactors. -/
def divL (M s : ℕ) : List ℕ := small M s ++ (((small M s).reverse.filter (fun x => x * x != M)).map (M / ·))

def pracB (M : ℕ) : Bool := pracC M M.sqrt (divL M M.sqrt)

theorem pracB_sound (M : ℕ) (h : pracB M = true) : Practical M := pracC_sound _ _ _ h

/-- The primes below 79. -/
def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

theorem L_cover : (List.range 79).all (fun m => decide (m < 2) || L.any fun q => m % q == 0) = true := by decide +kernel

theorem L_cover' (m : ℕ) (h2 : 2 ≤ m) (h : m < 79) : ∃ q ∈ L, q ∣ m := by
  have := List.all_eq_true.mp L_cover m (List.mem_range.mpr h)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at this
  rcases this with h' | ⟨q, hq, hm⟩
  · omega
  · exact ⟨q, hq, Nat.dvd_of_mod_eq_zero hm⟩

/-- Trial division by the primes below 79, valid below 6241 = 79². -/
def primeB (p : ℕ) : Bool := decide (2 ≤ p) && decide (p < 6241) && L.all fun q => decide (p < q * q) || p % q != 0

theorem primeB_sound (p : ℕ) (h : primeB p = true) : p.Prime := by
  unfold primeB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, hlt⟩, hm⟩ := h
  refine Nat.prime_def_le_sqrt.mpr ⟨h2, fun m hm2 hms hd => ?_⟩
  have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
  have hm79 : m < 79 := by nlinarith
  obtain ⟨q, hqL, hqm⟩ := L_cover' m hm2 hm79
  have hqle : q ≤ m := Nat.le_of_dvd (by omega) hqm
  rcases hm q hqL with h | h
  · have : q * q ≤ m * m := Nat.mul_le_mul hqle hqle
    omega
  · exact h (Nat.mod_eq_zero_of_dvd (hqm.trans hd))

/-- `p` is a witness for `n`. -/
def goodW (n p : ℕ) : Bool :=
  decide (p < n) && pracB p && ((primeB (n - p) && primeB (n + p)) || (pracB (n - p) && pracB (n + p)))

theorem goodW_sound (n p : ℕ) (h : goodW n p = true) : P n p := by
  unfold goodW at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨pracB_sound _ h2, h1, ?_⟩
  rcases h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · exact Or.inl ⟨primeB_sound _ h4, primeB_sound _ h5⟩
  · exact Or.inr ⟨pracB_sound _ h4, pracB_sound _ h5⟩

/-- Each list entry, in order, is a witness for the given start, then the start plus one, and so on. -/
def goodL : ℕ → List ℕ → Bool
  | _, [] => true
  | n, p :: ps => goodW n p && goodL (n + 1) ps

theorem goodL_sound : ∀ (ps : List ℕ) (a : ℕ), goodL a ps = true → ∀ n, a ≤ n → n < a + ps.length → ∃ p, P n p
  | [], _, _, n, h1, h2 => by simp at h2; omega
  | p :: ps, a, h, n, h1, h2 => by
    simp only [goodL, Bool.and_eq_true] at h
    by_cases hn : n = a
    · exact ⟨p, hn ▸ goodW_sound a p h.1⟩
    · exact goodL_sound ps (a + 1) h.2 n (by omega) (by simp at h2; omega)

def W0 : List ℕ :=
  [1, 1, 2, 1, 4, 4, 2, 2, 6, 1, 6, 2, 2, 4, 6, 1, 12, 4, 2, 2, 6, 4, 6, 2, 4, 4, 12, 1, 12, 4, 4, 2, 6, 4, 6, 2, 2, 8, 12, 1,
  24, 4, 2, 18, 6, 6, 12, 30, 8, 4, 6, 6, 12, 8, 4, 2, 12, 1, 18, 2, 4, 8, 6, 6, 6, 4, 2, 30, 12, 1, 6, 54, 4, 4, 6, 6, 18, 8, 2, 2,
  24, 4, 12, 2, 16, 8, 18, 6, 12, 4, 4, 6, 6, 8, 30, 2, 2, 4, 12, 1]

def c0 : PLift (goodL 3 W0 = true) := ⟨by decide +kernel⟩

def W1 : List ℕ :=
  [6, 4, 2, 2, 6, 1, 30, 2, 2, 8, 24, 6, 12, 4, 20, 78, 12, 8, 18, 18, 16, 4, 12, 6, 24, 16, 2, 2, 18, 12, 6, 6, 4, 4, 30, 1, 12, 20, 32, 2,
  6, 12, 6, 126, 16, 8, 18, 1, 12, 8, 4, 42, 18, 6, 6, 2, 8, 16, 12, 6, 36, 4, 2, 54, 30, 8, 12, 30, 8, 4, 6, 6, 18, 16, 4, 2, 12, 1, 18, 42,
  16, 8, 6, 6, 6, 8, 8, 30, 42, 1, 30, 2, 2, 4, 30, 1, 42, 4, 28, 2]

def c1 : PLift (goodL 103 W1 = true) := ⟨by decide +kernel⟩

def W2 : List ℕ :=
  [24, 4, 6, 2, 16, 8, 18, 6, 12, 4, 16, 6, 18, 8, 6, 2, 8, 4, 30, 2, 60, 4, 2, 2, 30, 1, 48, 30, 2, 8, 6, 6, 6, 16, 4, 18, 12, 1, 30, 18,
  20, 16, 6, 6, 24, 8, 8, 30, 12, 12, 24, 2, 16, 4, 6, 2, 18, 4, 20, 2, 6, 8, 42, 6, 4, 4, 12, 1, 42, 8, 4, 2, 6, 4, 6, 2, 2, 8, 12, 1,
  54, 4, 8, 66, 6, 12, 18, 18, 20, 12, 24, 6, 12, 8, 16, 42, 18, 6, 30, 2]

def c2 : PLift (goodL 203 W2 = true) := ⟨by decide +kernel⟩

def W3 : List ℕ :=
  [64, 4, 12, 2, 24, 4, 2, 2, 42, 1, 36, 6, 2, 4, 36, 6, 12, 16, 28, 2, 30, 12, 12, 54, 20, 8, 18, 6, 18, 8, 16, 30, 18, 6, 30, 2, 8, 20, 48, 6,
  6, 4, 8, 6, 36, 1, 18, 2, 2, 12, 6, 6, 18, 4, 40, 6, 42, 8, 12, 2, 4, 4, 18, 2, 30, 16, 20, 30, 12, 8, 6, 6, 8, 8, 24, 18, 30, 12, 2, 2,
  36, 6, 12, 6, 56, 4, 30, 6, 18, 8, 4, 2, 6, 4, 24, 2, 2, 8, 18, 6]

def c3 : PLift (goodL 303 W3 = true) := ⟨by decide +kernel⟩

def W4 : List ℕ :=
  [6, 4, 4, 42, 24, 8, 12, 30, 28, 4, 30, 6, 6, 16, 16, 2, 30, 1, 12, 42, 40, 8, 6, 6, 6, 12, 20, 30, 12, 1, 24, 42, 4, 4, 6, 18, 18, 8, 2, 78,
  24, 4, 12, 30, 16, 8, 18, 18, 12, 4, 4, 6, 6, 6, 84, 2, 2, 4, 18, 1, 24, 4, 2, 2, 24, 8, 30, 6, 8, 4, 6, 6, 12, 20, 80, 2, 12, 16, 18, 18,
  4, 16, 6, 18, 54, 8, 2, 30, 12, 12, 6, 18, 4, 16, 6, 2, 42, 4, 2, 2]

def c4 : PLift (goodL 403 W4 = true) := ⟨by decide +kernel⟩

def W5 : List ℕ :=
  [54, 8, 18, 6, 16, 4, 48, 30, 12, 8, 56, 18, 6, 4, 30, 42, 28, 8, 42, 1, 24, 4, 16, 6, 36, 16, 42, 2, 32, 12, 24, 6, 12, 4, 80, 6, 18, 12, 78, 2,
  20, 16, 24, 6, 24, 4, 8, 30, 42, 6, 54, 54, 8, 4, 36, 12, 12, 16, 40, 18, 6, 6, 42, 54, 4, 8, 48, 1, 30, 28, 4, 42, 12, 18, 30, 2, 8, 20, 12, 6,
  36, 4, 8, 54, 30, 12, 12, 30, 28, 16, 6, 6, 18, 16, 4, 18, 42, 1, 30, 42]

def c5 : PLift (goodL 503 W5 = true) := ⟨by decide +kernel⟩

def W6 : List ℕ :=
  [4, 4, 12, 6, 6, 8, 8, 2, 42, 4, 6, 2, 2, 4, 24, 1, 12, 4, 20, 2, 24, 16, 6, 18, 20, 12, 12, 18, 12, 8, 20, 234, 18, 12, 6, 162, 8, 20, 42, 1,
  30, 4, 2, 2, 6, 18, 42, 30, 8, 8, 6, 6, 36, 16, 4, 42, 18, 1, 30, 18, 20, 16, 12, 6, 6, 28, 8, 30, 12, 12, 54, 30, 2, 4, 24, 6, 48, 20, 20, 2,
  36, 12, 24, 42, 4, 8, 12, 6, 18, 8, 16, 234, 48, 6, 36, 2, 40, 4, 18, 2]

def c6 : PLift (goodL 603 W6 = true) := ⟨by decide +kernel⟩

def W7 : List ℕ :=
  [30, 24, 4, 126, 54, 6, 18, 30, 28, 8, 30, 12, 24, 12, 16, 18, 42, 6, 12, 18, 4, 4, 48, 24, 84, 8, 28, 30, 12, 4, 6, 6, 8, 8, 36, 2, 12, 4, 2, 2,
  66, 16, 6, 66, 4, 8, 48, 6, 18, 8, 20, 390, 54, 12, 30, 2, 2, 20, 60, 6, 6, 4, 4, 66, 6, 12, 18, 30, 2, 12, 54, 6, 36, 8, 20, 42, 18, 12, 30, 2,
  40, 16, 12, 6, 36, 4, 20, 30, 18, 8, 36, 66, 112, 4, 24, 18, 12, 16, 28, 18]

def c7 : PLift (goodL 703 W7 = true) := ⟨by decide +kernel⟩

def W8 : List ℕ :=
  [6, 6, 18, 6, 20, 8, 12, 1, 42, 20, 16, 2, 6, 4, 6, 2, 8, 8, 60, 1, 36, 4, 2, 6, 30, 1, 78, 2, 8, 32, 6, 6, 24, 4, 16, 198, 18, 20, 12, 198,
  16, 16, 18, 18, 36, 16, 28, 18, 12, 12, 24, 42, 2, 24, 30, 1, 48, 20, 2, 2, 24, 4, 12, 2, 40, 28, 12, 12, 12, 8, 64, 6, 12, 6, 90, 18, 2, 16, 60, 1,
  24, 4, 2, 66, 24, 8, 30, 30, 28, 4, 36, 6, 12, 16, 40, 2, 12, 12, 18, 90]

def c8 : PLift (goodL 803 W8 = true) := ⟨by decide +kernel⟩

def W9 : List ℕ :=
  [16, 8, 24, 6, 30, 12, 2, 42, 30, 12, 6, 54, 4, 4, 30, 6, 90, 8, 100, 2, 60, 4, 42, 2, 20, 8, 18, 6, 78, 4, 4, 66, 6, 16, 30, 42, 2, 12, 12, 18,
  24, 8, 8, 78, 6, 12, 42, 30, 32, 16, 24, 18, 36, 4, 20, 78, 12, 8, 78, 522, 56, 4, 12, 6, 30, 16, 2, 2, 42, 12, 36, 6, 8, 4, 6, 6, 12, 12, 28, 2,
  30, 16, 48, 6, 4, 4, 42, 18, 72, 8, 16, 42, 18, 4, 90, 378, 32, 8, 18, 12]

def c9 : PLift (goodL 903 W9 = true) := ⟨by decide +kernel⟩

def W10 : List ℕ :=
  [6, 4, 8, 306, 24, 16, 12, 30, 2, 12, 36, 6, 6, 8, 4, 18, 42, 1, 12, 2, 40, 16, 6, 6, 6, 4, 20, 6, 18, 1, 36, 2, 4, 4, 24, 2, 30, 4, 8, 2,
  60, 12, 6, 54, 16, 8, 168, 1, 12, 12, 40, 234, 6, 24, 6, 90, 28, 4, 30, 1, 24, 24, 4, 234, 36, 12, 18, 30, 20, 8, 24, 18, 12, 12, 16, 42, 18, 24, 12, 18,
  20, 4, 24, 6, 36, 32, 2, 2, 60, 1, 24, 6, 2, 4, 6, 6, 30, 20, 8, 2]

def c10 : PLift (goodL 1003 W10 = true) := ⟨by decide +kernel⟩

def W11 : List ℕ :=
  [6, 12, 12, 42, 16, 8, 78, 6, 18, 8, 4, 90, 66, 6, 54, 2, 32, 20, 30, 6, 6, 4, 28, 90, 24, 6, 42, 30, 40, 12, 30, 6, 18, 8, 140, 270, 42, 12, 12, 2,
  20, 4, 36, 2, 24, 4, 32, 2, 42, 1, 60, 6, 32, 4, 6, 18, 42, 16, 32, 42, 54, 12, 36, 18, 4, 8, 18, 18, 42, 12, 20, 30, 12, 24, 24, 198, 8, 4, 78, 6,
  30, 32, 32, 2, 6, 12, 60, 42, 40, 8, 30, 6, 42, 8, 4, 162, 18, 16, 30, 2]

def c11 : PLift (goodL 1103 W11 = true) := ⟨by decide +kernel⟩

def W12 : List ℕ :=
  [80, 20, 12, 18, 6, 8, 8, 6, 18, 12, 84, 66, 2, 16, 66, 30, 18, 4, 8, 18, 6, 6, 12, 126, 4, 4, 48, 1, 18, 8, 4, 306, 42, 4, 66, 78, 88, 8, 18, 12,
  6, 4, 32, 42, 30, 6, 48, 66, 28, 20, 24, 6, 24, 16, 20, 42, 30, 12, 30, 558, 40, 16, 36, 6, 30, 20, 20, 30, 12, 18, 24, 42, 16, 4, 84, 1, 42, 8, 2, 78,
  6, 4, 6, 198, 4, 8, 12, 1, 12, 4, 4, 6, 6, 6, 6, 2, 2, 12, 18, 1]

def c12 : PLift (goodL 1203 W12 = true) := ⟨by decide +kernel⟩

def W13 : List ℕ :=
  [24, 8, 2, 6, 120, 8, 12, 162, 8, 32, 6, 2, 12, 4, 304, 2, 42, 1, 108, 162, 4, 8, 36, 6, 96, 16, 32, 30, 30, 12, 96, 18, 32, 16, 30, 6, 42, 20, 20, 30,
  24, 24, 54, 30, 20, 4, 60, 18, 30, 8, 56, 54, 54, 4, 66, 42, 40, 8, 72, 18, 36, 4, 64, 6, 6, 8, 78, 2, 80, 4, 54, 2, 48, 4, 4, 2, 60, 12, 78, 522,
  16, 8, 24, 6, 60, 12, 100, 18, 18, 12, 66, 78, 28, 4, 30, 6, 72, 8, 28, 2]

def c13 : PLift (goodL 1303 W13 = true) := ⟨by decide +kernel⟩

def W14 : List ℕ :=
  [30, 4, 24, 2, 40, 8, 42, 6, 12, 4, 40, 42, 96, 12, 36, 66, 20, 20, 12, 6, 24, 16, 2, 54, 54, 1, 30, 54, 2, 24, 6, 6, 12, 20, 56, 66, 12, 12, 12, 42,
  4, 28, 6, 6, 24, 8, 2, 90, 42, 1, 6, 2, 4, 16, 24, 6, 12, 4, 28, 162, 24, 6, 6, 234, 16, 4, 18, 6, 12, 8, 20, 2, 24, 4, 6, 2, 8, 4, 30, 1,
  60, 4, 2, 2, 6, 1, 42, 6, 2, 4, 6, 6, 36, 8, 196, 2, 12, 4, 30, 2]

def c14 : PLift (goodL 1403 W14 = true) := ⟨by decide +kernel⟩

def W15 : List ℕ :=
  [20, 8, 6, 6, 24, 4, 100, 30, 12, 8, 30, 1386, 16, 4, 6, 18, 30, 16, 28, 18, 30, 6, 42, 42, 4, 8, 30, 18, 48, 28, 80, 162, 24, 18, 6, 2, 28, 20, 18, 6,
  54, 4, 56, 342, 24, 12, 18, 150, 2, 16, 30, 6, 12, 84, 64, 342, 48, 6, 18, 78, 4, 4, 6, 18, 96, 28, 2, 30, 12, 12, 6, 90, 4, 8, 6, 12, 30, 20, 2, 42,
  24, 16, 36, 234, 20, 84, 18, 6, 108, 8, 100, 294, 12, 28, 30, 2, 2, 32, 18, 18]

def c15 : PLift (goodL 1503 W15 = true) := ⟨by decide +kernel⟩

def W16 : List ℕ :=
  [6, 20, 4, 66, 6, 1, 12, 90, 2, 12, 6, 18, 6, 16, 4, 78, 18, 1, 42, 2, 4, 40, 12, 6, 30, 4, 8, 90, 78, 8, 24, 66, 28, 4, 30, 18, 18, 16, 28, 342,
  24, 6, 18, 330, 20, 8, 48, 30, 42, 12, 16, 726, 42, 16, 36, 162, 40, 4, 48, 12, 6, 8, 2, 126, 30, 1, 72, 30, 88, 8, 36, 18, 18, 4, 20, 306, 42, 16, 12, 18,
  16, 12, 48, 6, 60, 8, 20, 150, 120, 18, 30, 2, 2, 4, 90, 1, 42, 20, 8, 198]

def c16 : PLift (goodL 1603 W16 = true) := ⟨by decide +kernel⟩

def W17 : List ℕ :=
  [6, 12, 36, 714, 40, 8, 12, 18, 12, 16, 20, 414, 6, 6, 24, 2, 112, 20, 12, 1, 24, 4, 16, 1026, 6, 8, 30, 30, 200, 4, 180, 6, 12, 40, 4, 2, 72, 20, 18, 78,
  80, 16, 78, 18, 6, 12, 28, 150, 150, 12, 6, 270, 32, 20, 90, 18, 18, 32, 28, 2, 126, 4, 12, 2, 20, 8, 132, 6, 12, 4, 104, 1242, 156, 6, 24, 42, 32, 12, 168, 12,
  6, 8, 2, 414, 90, 1, 12, 30, 32, 28, 84, 12, 6, 4, 64, 594, 12, 6, 60, 486]

def c17 : PLift (goodL 1703 W17 = true) := ⟨by decide +kernel⟩

def W18 : List ℕ :=
  [20, 36, 18, 24, 24, 16, 140, 90, 78, 12, 54, 342, 32, 24, 6, 12, 42, 20, 80, 2, 90, 24, 36, 126, 4, 8, 18, 6, 30, 8, 56, 66, 12, 12, 36, 2, 8, 16, 30, 6,
  90, 4, 56, 54, 24, 8, 18, 30, 20, 4, 120, 6, 24, 16, 56, 2, 12, 12, 72, 42, 16, 8, 42, 6, 6, 12, 2, 30, 60, 1, 6, 558, 2, 4, 30, 1, 120, 8, 8, 510,
  6, 4, 108, 66, 20, 16, 12, 18, 60, 12, 20, 6, 6, 8, 36, 78, 32, 20, 12, 2]

def c18 : PLift (goodL 1803 W18 = true) := ⟨by decide +kernel⟩

def W19 : List ℕ :=
  [30, 4, 28, 2, 6, 28, 42, 90, 40, 8, 36, 6, 36, 16, 16, 18, 12, 12, 90, 1302, 56, 20, 24, 6, 60, 8, 140, 30, 18, 1, 54, 2, 64, 16, 36, 6, 60, 4, 8, 42,
  30, 8, 66, 126, 40, 4, 48, 1, 78, 8, 20, 414, 24, 4, 96, 198, 28, 8, 12, 12, 30, 4, 32, 594, 36, 8, 18, 150, 40, 4, 24, 6, 24, 8, 104, 2, 48, 4, 30, 2,
  4, 16, 12, 12, 126, 12, 40, 90, 12, 8, 6, 294, 2, 20, 66, 1, 12, 16, 2, 378]

def c19 : PLift (goodL 1903 W19 = true) := ⟨by decide +kernel⟩

def W20 : List ℕ :=
  [24, 6, 6, 150, 4, 8, 30, 30, 18, 12, 16, 714, 12, 32, 66, 702, 8, 4, 18, 6, 6, 24, 28, 2, 54, 1, 150, 126, 32, 8, 6, 6, 18, 12, 104, 342, 42, 12, 12, 378,
  40, 4, 18, 6, 36, 24, 20, 2, 12, 6, 36, 234, 28, 8, 30, 6, 30, 12, 8, 690, 24, 6, 48, 90, 64, 4, 30, 18, 18, 8, 56, 306, 6, 4, 60, 78, 100, 8, 18, 1,
  30, 4, 2, 294, 24, 1, 72, 66, 8, 20, 6, 6, 42, 16, 16, 198, 12, 12, 12, 54]

def c20 : PLift (goodL 2003 W20 = true) := ⟨by decide +kernel⟩

def W21 : List ℕ :=
  [40, 16, 6, 6, 24, 20, 20, 210, 30, 1, 24, 42, 16, 4, 36, 6, 120, 8, 8, 2, 84, 4, 12, 2, 16, 28, 180, 1, 48, 108, 4, 234, 6, 6, 6, 18, 2, 16, 12, 1,
  60, 16, 8, 1110, 6, 28, 12, 150, 88, 24, 54, 24, 24, 28, 4, 2, 48, 18, 18, 462, 80, 36, 78, 24, 36, 8, 100, 210, 42, 12, 30, 126, 32, 20, 36, 18, 42, 4, 40, 198,
  30, 6, 54, 234, 56, 12, 48, 6, 12, 8, 80, 306, 42, 12, 54, 2, 88, 40, 72, 6]

def c21 : PLift (goodL 2103 W21 = true) := ⟨by decide +kernel⟩

def W22 : List ℕ :=
  [66, 4, 2, 2106, 66, 12, 30, 90, 32, 28, 60, 6, 36, 16, 4, 330, 78, 6, 18, 66, 16, 16, 12, 6, 24, 28, 8, 150, 78, 12, 54, 666, 32, 4, 30, 1, 108, 40, 2, 2,
  30, 12, 6, 1254, 4, 8, 108, 6, 30, 128, 16, 126, 12, 6, 36, 558, 8, 20, 48, 6, 24, 24, 28, 594, 30, 1, 18, 30, 2, 16, 36, 6, 6, 20, 4, 1242, 72, 24, 12, 126,
  140, 4, 12, 18, 6, 8, 8, 90, 18, 4, 54, 6, 2, 8, 54, 2, 12, 4, 8, 2]

def c22 : PLift (goodL 2203 W22 = true) := ⟨by decide +kernel⟩

def W23 : List ℕ :=
  [6, 16, 36, 1026, 40, 12, 42, 1, 30, 8, 20, 234, 18, 6, 24, 162, 32, 20, 12, 18, 54, 28, 16, 1458, 30, 24, 18, 30, 20, 28, 24, 66, 42, 16, 4, 42, 42, 1, 30, 858,
  4, 24, 6, 6, 36, 28, 2, 30, 42, 42, 84, 54, 16, 4, 24, 18, 12, 8, 20, 858, 30, 4, 18, 66, 16, 8, 12, 30, 132, 4, 16, 6, 18, 16, 6, 2, 2, 12, 30, 1,
  6, 8, 4, 6, 6, 12, 48, 30, 2, 16, 54, 18, 108, 4, 20, 462, 18, 8, 120, 918]

def c23 : PLift (goodL 2303 W23 = true) := ⟨by decide +kernel⟩

def W24 : List ℕ :=
  [20, 4, 6, 6, 30, 28, 28, 2, 12, 18, 24, 6, 32, 4, 6, 18, 48, 12, 128, 42, 24, 6, 42, 6, 220, 8, 12, 12, 42, 32, 40, 2, 12, 4, 66, 2, 2, 8, 18, 6,
  60, 4, 28, 54, 30, 12, 72, 30, 80, 12, 6, 6, 18, 8, 16, 90, 18, 18, 78, 2, 4, 16, 66, 18, 84, 28, 80, 30, 60, 8, 84, 1326, 2, 84, 54, 18, 42, 16, 40, 2,
  60, 24, 18, 66, 64, 8, 42, 6, 180, 8, 56, 54, 36, 12, 24, 2, 32, 20, 42, 6]

def c24 : PLift (goodL 2403 W24 = true) := ⟨by decide +kernel⟩

def W25 : List ℕ :=
  [36, 4, 88, 42, 84, 12, 42, 90, 160, 32, 36, 6, 42, 32, 40, 342, 60, 24, 18, 702, 20, 24, 66, 18, 24, 20, 88, 30, 90, 12, 60, 126, 4, 16, 6, 18, 18, 20, 2, 162,
  66, 6, 6, 2, 4, 4, 72, 1, 162, 4, 4, 2, 24, 4, 36, 2, 20, 16, 18, 12, 96, 12, 128, 66, 24, 6, 48, 90, 20, 20, 126, 18, 18, 16, 56, 2, 30, 20, 78, 162,
  80, 8, 6, 6, 30, 12, 32, 42, 42, 1, 54, 306, 64, 4, 66, 6, 48, 24, 8, 2]

def c25 : PLift (goodL 2503 W25 = true) := ⟨by decide +kernel⟩

def W26 : List ℕ :=
  [54, 24, 12, 54, 56, 16, 78, 18, 60, 12, 4, 66, 6, 12, 60, 42, 2, 20, 12, 18, 66, 64, 8, 2, 6, 4, 78, 2, 40, 8, 24, 6, 42, 4, 20, 90, 18, 12, 48, 18,
  64, 16, 12, 6, 30, 16, 28, 150, 42, 12, 6, 2010, 8, 4, 36, 1, 12, 20, 2, 2, 30, 24, 6, 234, 4, 36, 60, 18, 12, 8, 16, 126, 12, 12, 6, 522, 8, 20, 18, 18,
  6, 4, 2, 306, 24, 1, 18, 30, 2, 12, 6, 6, 12, 8, 80, 522, 12, 20, 12, 2]

def c26 : PLift (goodL 2603 W26 = true) := ⟨by decide +kernel⟩

def W27 : List ℕ :=
  [4, 16, 6, 54, 24, 20, 2, 150, 18, 1, 6, 294, 4, 12, 24, 12, 12, 16, 8, 1518, 30, 4, 6, 1026, 40, 8, 72, 1, 18, 4, 20, 234, 6, 8, 30, 78, 28, 4, 12, 12,
  24, 8, 4, 198, 6, 4, 18, 90, 2, 8, 24, 18, 36, 4, 80, 210, 18, 24, 30, 462, 56, 20, 12, 6, 36, 16, 20, 90, 18, 12, 24, 726, 104, 24, 24, 6, 12, 20, 260, 78,
  6, 24, 18, 126, 56, 28, 12, 1, 42, 8, 4, 66, 6, 12, 6, 1302, 2, 16, 60, 1]

def c27 : PLift (goodL 2703 W27 = true) := ⟨by decide +kernel⟩

def W28 : List ℕ :=
  [54, 4, 28, 54, 30, 8, 42, 90, 8, 4, 24, 6, 18, 16, 16, 2, 18, 12, 30, 78, 20, 8, 36, 6, 24, 12, 28, 30, 12, 12, 84, 414, 2, 4, 60, 6, 48, 20, 112, 2,
  54, 6, 12, 486, 4, 8, 12, 6, 120, 8, 56, 306, 54, 6, 60, 2, 2, 20, 18, 18, 156, 48, 32, 234, 30, 12, 18, 30, 140, 28, 30, 12, 42, 36, 20, 378, 18, 18, 90, 450,
  4, 28, 24, 30, 30, 28, 28, 30, 12, 6, 60, 486, 8, 16, 60, 18, 150, 20, 100, 2]

def c28 : PLift (goodL 2803 W28 = true) := ⟨by decide +kernel⟩

def W29 : List ℕ :=
  [6, 24, 48, 6, 20, 4, 30, 6, 60, 8, 4, 2, 12, 4, 84, 2, 100, 8, 18, 6, 126, 4, 28, 66, 30, 12, 42, 30, 80, 12, 6, 6, 18, 8, 20, 78, 30, 12, 108, 2,
  56, 16, 18, 6, 90, 4, 88, 90, 12, 8, 66, 54, 2, 4, 54, 6, 42, 8, 8, 2, 6, 4, 198, 2, 4, 8, 30, 1, 288, 4, 64, 414, 36, 6, 24, 558, 40, 12, 18, 6,
  66, 8, 16, 234, 24, 12, 72, 2, 20, 16, 30, 6, 24, 4, 40, 702, 42, 1]

def c29 : PLift (goodL 2903 W29 = true) := ⟨by decide +kernel⟩

theorem allP (n : ℕ) (h1 : 2 < n) (h2 : n ≤ 3000) : ∃ p, P n p := by
  by_cases h0' : n < 103
  · exact goodL_sound W0 3 c0.down n (by omega) (by simp [W0]; omega)
  by_cases h1' : n < 203
  · exact goodL_sound W1 103 c1.down n (by omega) (by simp [W1]; omega)
  by_cases h2' : n < 303
  · exact goodL_sound W2 203 c2.down n (by omega) (by simp [W2]; omega)
  by_cases h3' : n < 403
  · exact goodL_sound W3 303 c3.down n (by omega) (by simp [W3]; omega)
  by_cases h4' : n < 503
  · exact goodL_sound W4 403 c4.down n (by omega) (by simp [W4]; omega)
  by_cases h5' : n < 603
  · exact goodL_sound W5 503 c5.down n (by omega) (by simp [W5]; omega)
  by_cases h6' : n < 703
  · exact goodL_sound W6 603 c6.down n (by omega) (by simp [W6]; omega)
  by_cases h7' : n < 803
  · exact goodL_sound W7 703 c7.down n (by omega) (by simp [W7]; omega)
  by_cases h8' : n < 903
  · exact goodL_sound W8 803 c8.down n (by omega) (by simp [W8]; omega)
  by_cases h9' : n < 1003
  · exact goodL_sound W9 903 c9.down n (by omega) (by simp [W9]; omega)
  by_cases h10' : n < 1103
  · exact goodL_sound W10 1003 c10.down n (by omega) (by simp [W10]; omega)
  by_cases h11' : n < 1203
  · exact goodL_sound W11 1103 c11.down n (by omega) (by simp [W11]; omega)
  by_cases h12' : n < 1303
  · exact goodL_sound W12 1203 c12.down n (by omega) (by simp [W12]; omega)
  by_cases h13' : n < 1403
  · exact goodL_sound W13 1303 c13.down n (by omega) (by simp [W13]; omega)
  by_cases h14' : n < 1503
  · exact goodL_sound W14 1403 c14.down n (by omega) (by simp [W14]; omega)
  by_cases h15' : n < 1603
  · exact goodL_sound W15 1503 c15.down n (by omega) (by simp [W15]; omega)
  by_cases h16' : n < 1703
  · exact goodL_sound W16 1603 c16.down n (by omega) (by simp [W16]; omega)
  by_cases h17' : n < 1803
  · exact goodL_sound W17 1703 c17.down n (by omega) (by simp [W17]; omega)
  by_cases h18' : n < 1903
  · exact goodL_sound W18 1803 c18.down n (by omega) (by simp [W18]; omega)
  by_cases h19' : n < 2003
  · exact goodL_sound W19 1903 c19.down n (by omega) (by simp [W19]; omega)
  by_cases h20' : n < 2103
  · exact goodL_sound W20 2003 c20.down n (by omega) (by simp [W20]; omega)
  by_cases h21' : n < 2203
  · exact goodL_sound W21 2103 c21.down n (by omega) (by simp [W21]; omega)
  by_cases h22' : n < 2303
  · exact goodL_sound W22 2203 c22.down n (by omega) (by simp [W22]; omega)
  by_cases h23' : n < 2403
  · exact goodL_sound W23 2303 c23.down n (by omega) (by simp [W23]; omega)
  by_cases h24' : n < 2503
  · exact goodL_sound W24 2403 c24.down n (by omega) (by simp [W24]; omega)
  by_cases h25' : n < 2603
  · exact goodL_sound W25 2503 c25.down n (by omega) (by simp [W25]; omega)
  by_cases h26' : n < 2703
  · exact goodL_sound W26 2603 c26.down n (by omega) (by simp [W26]; omega)
  by_cases h27' : n < 2803
  · exact goodL_sound W27 2703 c27.down n (by omega) (by simp [W27]; omega)
  by_cases h28' : n < 2903
  · exact goodL_sound W28 2803 c28.down n (by omega) (by simp [W28]; omega)
  by_cases h29' : n < 3001
  · exact goodL_sound W29 2903 c29.down n (by omega) (by simp [W29]; omega)
  omega

end OMA.A209312H1

theorem OMA.solution : OMA.R_oeis_a209312_R1.H1 := by
  intro n h1 h2
  obtain ⟨p, hp⟩ := OMA.A209312H1.allP n h1 h2
  unfold OMA.S_oeis_a209312.a
  exact (Set.ncard_pos ((Set.finite_Iio n).subset fun t ht => ht.2.1)).mpr ⟨p, hp⟩
