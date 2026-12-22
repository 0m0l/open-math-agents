import OMAReductions.R_oeis_a246780_R2
import Mathlib

/-!
# oeis-a246780.R2.H2: b(n) for n <= 31 and the first 16 record values

The first 32 primes are identified with Nat.nth Nat.Prime (trial-division test, prime counts
chained by the kernel). The floor of p^(1+1/n) is F exactly when F^n <= p^(n+1) < (F+1)^n, which
the kernel checks; this gives b(1..31). The records are then traced step by step: each
`firstPos` and each next index is an infimum identified from the table.
-/

namespace A246780F

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩

def cr (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => cr a d + if ptest (a+d) then 1 else 0

lemma count_eq (a d : ℕ) : Nat.count Nat.Prime (a+d) = Nat.count Nat.Prime a + cr a d := by
  induction d with
  | zero => simp [cr]
  | succ d ih =>
    rw [← add_assoc, Nat.count_succ, ih, cr, add_assoc]
    congr 2
    by_cases h : Nat.Prime (a+d)
    · simp [h, (ptest_iff _).mpr h]
    · have : ptest (a+d) = false := by
        cases e : ptest (a+d)
        · rfl
        · exact absurd ((ptest_iff _).mp e) h
      simp [h, this]

set_option maxRecDepth 100000 in
def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chain : ∀ k, k < 31 → ptest (P.getD k 0) = true ∧ P.getD k 0 < P.getD (k + 1) 0 ∧
    cr (P.getD k 0 + 1) (P.getD (k + 1) 0 - P.getD k 0 - 1) = 0 := by decide +kernel

set_option maxRecDepth 100000 in
lemma last : ptest (P.getD 31 0) = true ∧ P.getD 0 0 = 2 ∧ cr 0 2 = 0 := by decide +kernel

lemma cnt : ∀ k, k < 32 → Nat.count Nat.Prime (P.getD k 0) = k := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [last.2.1]
    have := count_eq 0 2
    rw [zero_add, Nat.count_zero, zero_add, last.2.2] at this
    exact this
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3⟩ := chain k (by omega)
    have hp := (ptest_iff _).mp h1
    have e : P.getD (k + 1) 0 = (P.getD k 0 + 1) + (P.getD (k + 1) 0 - P.getD k 0 - 1) := by omega
    rw [e, count_eq, h3, add_zero, Nat.count_succ, ih (by omega), if_pos hp]

lemma isP (k : ℕ) (hk : k < 32) : (P.getD k 0).Prime := by
  rcases Nat.lt_or_ge k 31 with h | h
  · exact (ptest_iff _).mp (chain k h).1
  · rw [show k = 31 by omega]
    exact (ptest_iff _).mp last.1

lemma nthP (k : ℕ) (hk : k < 32) : Nat.nth Nat.Prime k = P.getD k 0 := by
  have h3 := Nat.nth_count (isP k hk)
  rwa [cnt k hk] at h3



open OMA.S_oeis_a246780

lemma floor_eq (p n F : ℕ) (hn : 0 < n) (hp : 0 < p) (h1 : F ^ n ≤ p ^ (n + 1))
    (h2 : p ^ (n + 1) < (F + 1) ^ n) : ⌊(p : ℝ) ^ (1 + 1 / (n : ℝ))⌋₊ = F := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  set x := (p : ℝ) ^ (1 + 1 / (n : ℝ)) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg hp'.le _
  have hxn : x ^ n = (p : ℝ) ^ (n + 1) := by
    rw [hx, ← Real.rpow_natCast _ n, ← Real.rpow_mul hp'.le]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have : (1 + 1 / (n : ℝ)) * n = ((n + 1 : ℕ) : ℝ) := by
      field_simp
      push_cast
      ring
    rw [this, Real.rpow_natCast]
  have h1' : (F : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := by exact_mod_cast h1
  have h2' : (p : ℝ) ^ (n + 1) < ((F : ℝ) + 1) ^ n := by exact_mod_cast h2
  rw [Nat.floor_eq_iff hx0]
  constructor
  · by_contra h
    push_neg at h
    have := pow_lt_pow_left₀ h hx0 hn.ne'
    rw [hxn] at this
    linarith
  · by_contra h
    push_neg at h
    have := pow_le_pow_left₀ (by positivity) h n
    rw [hxn] at this
    linarith

def B : List ℕ := [0, 2, 2, 3, 4, 6, 6, 8, 8, 9, 11, 11, 12, 13, 13, 13, 14, 15, 15, 16, 16, 16, 17, 17, 18, 19, 19, 19, 19, 19, 19, 21]

lemma chkF : ∀ n, n < 32 → 1 ≤ n → 0 < P.getD (n - 1) 0 ∧
    (B.getD n 0 + P.getD (n - 1) 0) ^ n ≤ P.getD (n - 1) 0 ^ (n + 1) ∧
    P.getD (n - 1) 0 ^ (n + 1) < (B.getD n 0 + P.getD (n - 1) 0 + 1) ^ n := by decide +kernel

lemma hb (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 31) : b n = B.getD n 0 := by
  obtain ⟨c0, c1, c2⟩ := chkF n (by omega) h1
  unfold b
  rw [nthP (n - 1) (by omega), floor_eq _ n _ (by omega) c0 c1 c2]
  omega

lemma sInf_eq_of (Q : ℕ → Prop) (j : ℕ) (hj : Q j) (hlt : ∀ m, m < j → ¬ Q m) :
    sInf {m | Q m} = j :=
  le_antisymm (Nat.sInf_le hj) (le_csInf ⟨j, hj⟩ (fun m hm => by
    by_contra h
    exact hlt m (by omega) hm))

lemma nv (v i j : ℕ) (hi1 : 1 ≤ i) (hj : j ≤ 31) (hij : i < j)
    (c1 : B.getD i 0 = v) (c2 : ∀ m, m < i → 1 ≤ m → B.getD m 0 ≠ v)
    (c3 : v < B.getD j 0) (c4 : ∀ m, m < j → i < m → B.getD m 0 ≤ v) :
    nextVal v = B.getD j 0 := by
  have hfp : firstPos v = i := by
    unfold firstPos
    apply sInf_eq_of (fun m => 1 ≤ m ∧ b m = v) i ⟨hi1, by rw [hb i hi1 (by omega)]; exact c1⟩
    rintro m hm ⟨h1, h2⟩
    rw [hb m h1 (by omega)] at h2
    exact c2 m hm h1 h2
  unfold nextVal
  rw [hfp, sInf_eq_of (fun m => i < m ∧ v < b m) j ⟨hij, by rw [hb j (by omega) hj]; exact c3⟩]
  · exact hb j (by omega) hj
  · rintro m hm ⟨h1, h2⟩
    rw [hb m (by omega) (by omega)] at h2
    have := c4 m hm h1
    omega

end A246780F

open A246780F in
theorem OMA.solution : OMA.R_oeis_a246780_R2.H2 := by
  have s0 : OMA.S_oeis_a246780.seq 0 = 2 := by
    show OMA.S_oeis_a246780.b 1 = _
    rw [hb 1 le_rfl (by norm_num)]; rfl

  have s1 : OMA.S_oeis_a246780.seq 1 = 3 := by
    show OMA.S_oeis_a246780.nextVal (OMA.S_oeis_a246780.seq 0) = _
    rw [s0, nv 2 1 3 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by decide)]
    rfl
  have s2 : OMA.S_oeis_a246780.seq 2 = 4 := by
    show OMA.S_oeis_a246780.nextVal (OMA.S_oeis_a246780.seq 1) = _
    rw [s1, nv 3 3 4 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by decide)]
    rfl
  have s3 : OMA.S_oeis_a246780.seq 3 = 6 := by
    show OMA.S_oeis_a246780.nextVal (OMA.S_oeis_a246780.seq 2) = _
    rw [s2, nv 4 4 5 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by decide)]
    rfl
  have s4 : OMA.S_oeis_a246780.seq 4 = 8 := by
    show OMA.S_oeis_a246780.nextVal (OMA.S_oeis_a246780.seq 3) = _
    rw [s3, nv 6 5 7 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by decide)]
    rfl
  have s5 : OMA.S_oeis_a246780.seq 5 = 9 := by
    show OMA.S_oeis_a246780.nextVal (OMA.S_oeis_a246780.seq 4) = _
    rw [s4, nv 8 7 9 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by decide)]
    rfl
  have s6 : OMA.S_oeis_a246780.seq 6 = 11 := by
    show OMA.S_oeis_a246780.nextVal (OMA.S_oeis_a246780.seq 5) = _
    rw [s5, nv 9 9 10 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by decide)]
    rfl
  have s7 : OMA.S_oeis_a246780.seq 7 = 12 := by
    show OMA.S_oeis_a246780.nextVal (OMA.S_oeis_a246780.seq 6) = _
    rw [s6, nv 11 10 12 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by decide)]
    rfl
  have s8 : OMA.S_oeis_a246780.seq 8 = 13 := by
    show OMA.S_oeis_a246780.nextVal (OMA.S_oeis_a246780.seq 7) = _
    rw [s7, nv 12 12 13 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by decide)]
    rfl
  have s9 : OMA.S_oeis_a246780.seq 9 = 14 := by
    show OMA.S_oeis_a246780.nextVal (OMA.S_oeis_a246780.seq 8) = _
    rw [s8, nv 13 13 16 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by decide)]
    rfl
  have s10 : OMA.S_oeis_a246780.seq 10 = 15 := by
    show OMA.S_oeis_a246780.nextVal (OMA.S_oeis_a246780.seq 9) = _
    rw [s9, nv 14 16 17 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by decide)]
    rfl
  have s11 : OMA.S_oeis_a246780.seq 11 = 16 := by
    show OMA.S_oeis_a246780.nextVal (OMA.S_oeis_a246780.seq 10) = _
    rw [s10, nv 15 17 19 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by decide)]
    rfl
  have s12 : OMA.S_oeis_a246780.seq 12 = 17 := by
    show OMA.S_oeis_a246780.nextVal (OMA.S_oeis_a246780.seq 11) = _
    rw [s11, nv 16 19 22 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by decide)]
    rfl
  have s13 : OMA.S_oeis_a246780.seq 13 = 18 := by
    show OMA.S_oeis_a246780.nextVal (OMA.S_oeis_a246780.seq 12) = _
    rw [s12, nv 17 22 24 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by decide)]
    rfl
  have s14 : OMA.S_oeis_a246780.seq 14 = 19 := by
    show OMA.S_oeis_a246780.nextVal (OMA.S_oeis_a246780.seq 13) = _
    rw [s13, nv 18 24 25 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by decide)]
    rfl
  have s15 : OMA.S_oeis_a246780.seq 15 = 21 := by
    show OMA.S_oeis_a246780.nextVal (OMA.S_oeis_a246780.seq 14) = _
    rw [s14, nv 19 25 31 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by decide)]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · show OMA.S_oeis_a246780.seq (16 - 1) = 21
    exact s15
  · rw [hb 31 (by norm_num) le_rfl]; rfl
  · intro n h1 h2
    rw [hb n h1 (by omega)]
    have : ∀ m, m < 31 → B.getD m 0 ≤ 20 := by decide
    exact this n h2
