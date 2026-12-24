import OMAReductions.R_oeis_a360822_R1_H2_R1

-- Step oeis-a360822.R1.H2.R1.H1
-- Credit: @mradon1337

/-!
Squares with at most two decimal digits below eight, above 940206833.

Michael S. Branicky's search for OEIS A360822 suggests extending a decimal
suffix one digit at a time. Here the leading 9 is fixed. Each extra digit
of the input fixes one more low digit of its square. We charge that digit
against a budget of two, then inspect the unchecked high part at the leaves.
The check uses no table of accepted or rejected suffixes.

Reference: https://oeis.org/A360822/a360822.py.txt
-/

namespace SquareSuffix

open OMA.S_oeis_a360822 (IsTerm HasSmallSquareDigitCount)

private def cost (x : ℕ) : ℕ :=
  if x % 10 < 8 then 1 else 0

private def overflow : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k+1, x, b =>
    if x = 0 then false
    else (b < cost x) || overflow k (x / 10) (b - cost x)

private def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => f k && every f k

private def branch (next : ℕ → ℕ → ℕ → Bool) (p a b i : ℕ) : Bool :=
  let z := a + p * i
  let c := cost (z * z / p)
  (b < c) || next (p * 10) z (b - c)

private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, p, a, b => (a ≤ 940206833) || overflow 10 (a * a / p) b
  | d+1, p, a, b => every (branch (scan d) p a b) 10

private def hits (x : ℕ) : ℕ :=
  ((Nat.digits 10 x).filter fun d => d < 8).length

private lemma hits_step {x : ℕ} (hx : 0 < x) :
    hits x = hits (x / 10) + cost x := by
  unfold hits cost
  rw [Nat.digits_def' (by decide : 1 < 10) hx]
  by_cases h : x % 10 < 8 <;> simp [h]

private lemma overflow_sound {k x b : ℕ} (h : overflow k x b = true) : b < hits x := by
  induction k generalizing x b with
  | zero => simp [overflow] at h
  | succ k ih =>
    by_cases hz : x = 0
    · simp [overflow, hz] at h
    rw [overflow, if_neg hz, Bool.or_eq_true, decide_eq_true_eq] at h
    rw [hits_step (Nat.pos_of_ne_zero hz)]
    rcases h with h | h
    · omega
    · have := ih h
      omega

private lemma every_iff {f : ℕ → Bool} {k : ℕ} :
    every f k = true ↔ ∀ i : ℕ, i < k → f i = true := by
  induction k with
  | zero => simp [every]
  | succ k ih =>
    rw [every, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hl, hr⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact hr i h
      · exact hl
    · intro h
      exact ⟨h k (by omega), fun i hi => h i (by omega)⟩

/-- Adding a multiple of ten times p cannot change the digit at place p. -/
private lemma fixed_cost (z t p : ℕ) (hp : 0 < p) :
    cost ((z + p * 10 * t) * (z + p * 10 * t) / p) = cost (z * z / p) := by
  have he : (z + p * 10 * t) * (z + p * 10 * t) =
      z * z + p * (10 * (2 * z * t + p * 10 * t * t)) := by ring
  rw [he, Nat.add_mul_div_left _ _ hp]
  unfold cost
  rw [Nat.add_mul_mod_self_left]

/-- At each level p is the first place not yet charged. The size premise
ensures that none of the d low places still to be checked is a leading zero. -/
private lemma scan_sound {d p a b n t : ℕ} (ok : scan d p a b = true)
    (hp : 0 < p) (hr : n = a + p * t) (ht : t < 10^d) (lo : 940206833 < n)
    (hlen : p * 10^d ≤ n * n) : b < hits (n * n / p) := by
  induction d generalizing p a b t with
  | zero =>
    have ht0 : t = 0 := by simpa using ht
    have hna : n = a := by simpa [ht0] using hr
    subst a
    rw [scan, Bool.or_eq_true, decide_eq_true_eq] at ok
    exact overflow_sound (ok.resolve_left (by omega))
  | succ d ih =>
    rw [scan, every_iff] at ok
    have hh := ok (t % 10) (Nat.mod_lt _ (by decide))
    let z := a + p * (t % 10)
    have hre : n = z + p * 10 * (t / 10) := by
      unfold z
      rw [hr, Nat.mul_assoc p 10, Nat.add_assoc, ← Nat.mul_add, Nat.mod_add_div]
    have hc : cost (n * n / p) = cost (z * z / p) := by
      rw [hre]
      exact fixed_cost _ _ _ hp
    have hpos : 0 < n * n / p :=
      Nat.div_pos ((Nat.le_mul_of_pos_right _ (by positivity : 0 < (10 : ℕ)^(d+1))).trans hlen) hp
    rw [hits_step hpos, Nat.div_div_eq_div_mul, hc]
    change ((decide (b < cost (z * z / p))) ||
      scan d (p * 10) z (b - cost (z * z / p))) = true at hh
    rw [Bool.or_eq_true, decide_eq_true_eq] at hh
    rcases hh with h | h
    · omega
    · have ht' : t / 10 < 10^d := by
        rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
        exact ht
      rw [pow_succ', ← Nat.mul_assoc] at hlen
      have := ih h (by positivity) hre ht' hlen
      omega

private def fixDigit (f : ℕ → ℕ → ℕ → Bool) (i : Fin 10) (p a b : ℕ) : Bool :=
  branch f p a b i.val

private lemma split_scan (d p a b : ℕ) :
    scan (d + 1) p a b = true ↔ ∀ i : Fin 10, fixDigit (scan d) i p a b = true := by
  rw [scan, every_iff]
  exact ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i, hi⟩⟩

private lemma split_fix {f : ℕ → ℕ → ℕ → Bool} {g : Fin 10 → ℕ → ℕ → ℕ → Bool}
    (lift : ∀ p a b, f p a b = true ↔ ∀ j, g j p a b = true)
    (i : Fin 10) (p a b : ℕ) :
    fixDigit f i p a b = true ↔ ∀ j, fixDigit (g j) i p a b = true := by
  simp only [fixDigit, branch, Bool.or_eq_true, lift]
  constructor
  · intro h j
    exact h.imp_right fun h' => h' j
  · intro h
    apply or_iff_not_imp_left.mpr
    intro hn j
    exact (h j).resolve_left hn

private def piece (i j k : Fin 10) : Bool :=
  fixDigit (fixDigit (fixDigit (scan 5) k) j) i 1 900000000 2

private lemma assemble (all : ∀ i j k, piece i j k = true) :
    scan 8 1 900000000 2 = true := by
  rw [split_scan 7]
  intro i
  rw [split_fix (split_scan 6) i]
  intro j
  rw [split_fix (split_fix (split_scan 5) j) i]
  exact all i j

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
private lemma certificate (i j k : Fin 10) : piece i j k = true := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> as_aux_lemma => decide +kernel

private lemma billion : ¬ IsTerm 1000000000 := by
  intro h
  have hbad : 2 < hits (1000000000^2) := by decide +kernel
  exact Nat.not_lt_of_ge h.2 hbad

private lemma result (cert : scan 8 1 900000000 2 = true) :
    OMA.R_oeis_a360822_R1_H2_R1.H1 := by
  intro n lo hi hn
  by_cases he : n = 1000000000
  · exact billion (he ▸ hn)
  have size : 1 * 10^8 ≤ n * n :=
    le_trans (by decide : 1 * 10^8 ≤ 900000000 * 900000000)
      (Nat.mul_le_mul (by omega) (by omega))
  have h := scan_sound (t := n - 900000000) cert (by decide)
    (by omega : n = 900000000 + 1 * (n - 900000000)) (by omega) lo size
  rw [Nat.div_one, ← sq] at h
  exact Nat.not_lt_of_ge hn.2 h

end SquareSuffix

theorem OMA.solution : OMA.R_oeis_a360822_R1_H2_R1.H1 := by
  exact SquareSuffix.result (SquareSuffix.assemble SquareSuffix.certificate)