import OMAStatements.S_oeis_a083863

/-!
# Reduction `oeis-a083863.R2` for A083863 (approximate squaring `b ↦ b * ⌊b⌋`, from `n/3`)

The conjecture (Lagarias–Sloane): for every `n ≥ 6` the orbit `b n 0 = n/3`,
`b n (k+1) = b n k * ⌊b n k⌋` reaches an integer.

This file splits the target into a finite case and a cofinite tail:

* `H1` : every `6 ≤ n < 3^13` reaches an integer;
* `H2` : every `n ≥ 3^13` reaches an integer;

and `main : H1 → H2 → target` by `Nat.lt_or_ge`.

The point of the split is that `H1` is not merely a hypothesis here: `H1_proved` proves it
outright, by a kernel computation (`chk_13`, `decide`), with no extra assumptions. So what a reader
of this reduction is left with is `H2` alone: the cofinite tail `n ≥ 3^13`. Equivalently, after
this file the open problem is a statement about `n ≥ 3^13`, and the same machinery proves the
finite case below every bound `3^k` for which the check has been run (`hit_of_chk` is stated for a
general window `chk Q L`). The window `Q = 2187`, `L = 40` used here is the largest one whose kernel time
fits a checker run: measured on this machine, one core, warm cache, `chk 729 33` ≈ 71 s and
`chk 2187 40` ≈ 300 s.

## The orbit test

Every term is `b n k = (g^[k] n) / 3` (`b_iter`) for the numerator map `g N = N * (N / 3)`, and
`b n k` is an integer exactly when some `g^[i] n` is divisible by `3` (`reaches_of_dvd`). The
residue of `g^[i] n` modulo `3^(K-i)` depends only on `n` modulo `3^K` (`iterate_mod`), so
`go K r` walks the orbit of the residue, losing one 3-adic digit per step, and finds a hit exactly
when one exists (`go_sound`, `hits_lift`). Whether one of the first six numerators is divisible by
`3` depends only on `n % 729`: `residues_ok` checks by kernel computation that only the 62 classes
listed in `survHi`, together with the two fixed points `4` and `5` of `g`, survive six steps, and
`chk Q L` then walks the orbit of the lift `729 * q + s` of each surviving class `s` and each
`q < Q`. `hit_of_chk` turns the passing check into the statement about `b`.

The two genuine fixed points of `g` are `g 4 = 4` and `g 5 = 5`, so `n = 4` and `n = 5` never
reach an integer; that is why the hypothesis `6 ≤ n` is needed.

## Credits

The machinery, the residue list and the timings are those of the slot-26 draft
`drafts/slot26/small.lean` (namespace `OMA.Slot26Small`, md5 `6128a5dff382cb5a2189641b58b09a6e`),
which closes the same finite case below `3^10`, `3^11` and `3^12` by kernel computation. The lemmas
are restated here because a reduction file may only import its own statement and Mathlib.
-/

namespace OMA.R_oeis_a083863_R2

open OMA.S_oeis_a083863 (b)

/-! ## The numerator map and the 3-adic lifting bridge -/

/-- The numerator map: the term `N/3` goes to `g N / 3`. -/
private def g (N : ℕ) : ℕ := N * (N / 3)

/-- The residue of `g N` modulo `3^K` depends only on `N` modulo `3^(K+1)`. -/
private lemma g_mod (N K : ℕ) : g N % 3 ^ K = g (N % 3 ^ (K + 1)) % 3 ^ K := by
  unfold g
  have h1 : N % 3 ^ K = N % 3 ^ (K + 1) % 3 ^ K := by
    rw [Nat.mod_mod_of_dvd]; exact pow_dvd_pow 3 (Nat.le_succ K)
  have h2 : (N / 3) % 3 ^ K = (N % 3 ^ (K + 1) / 3) % 3 ^ K := by
    rw [pow_succ', Nat.mod_mul_right_div_self, Nat.mod_mod]
  rw [Nat.mul_mod, h1, h2, ← Nat.mul_mod]

/-- The `i`-th numerator modulo `3^(K-i)` depends only on `N` modulo `3^K`. -/
private lemma iterate_mod (N K i : ℕ) (h : i ≤ K) :
    (g^[i] N) % 3 ^ (K - i) = (g^[i] (N % 3 ^ K)) % 3 ^ (K - i) := by
  revert h
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro h
    have hi : i ≤ K := by omega
    have hsub : K - (i + 1) = K - i - 1 := by omega
    have hexp : K - i - 1 + 1 = K - i := by omega
    rw [hsub, Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [g_mod (g^[i] N) (K - i - 1), g_mod (g^[i] (N % 3 ^ K)) (K - i - 1), hexp, ih hi]

/-- A divisibility of a numerator that is visible modulo `3^K` lifts to the true numerator. -/
private lemma hits_lift (N K i : ℕ) (h : i < K) (h3 : 3 ∣ g^[i] (N % 3 ^ K)) :
    3 ∣ g^[i] N := by
  have hle : i ≤ K := Nat.le_of_lt h
  have hmod := iterate_mod N K i hle
  have hpos : 3 ∣ 3 ^ (K - i) := by
    obtain ⟨j, hj⟩ : ∃ j, K - i = j + 1 := ⟨K - i - 1, by omega⟩
    exact ⟨3 ^ j, by rw [hj, pow_succ']⟩
  rw [Nat.dvd_iff_mod_eq_zero] at h3 ⊢
  have key : g^[i] N % 3 = (g^[i] N % 3 ^ (K - i)) % 3 := (Nat.mod_mod_of_dvd _ hpos).symm
  rw [key, hmod, Nat.mod_mod_of_dvd _ hpos]
  exact h3

/-- The floor of `(N : ℚ) / 3` is the natural division `N / 3`. -/
private lemma floor_third (N : ℕ) : ⌊((N : ℚ) / 3)⌋ = ((N / 3 : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff]
  have h := Nat.div_add_mod N 3
  have hr : N % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hq : ((N : ℕ) : ℚ) = 3 * ((N / 3 : ℕ) : ℚ) + ((N % 3 : ℕ) : ℚ) := by exact_mod_cast h.symm
  have hr' : ((N % 3 : ℕ) : ℚ) < 3 := by exact_mod_cast hr
  have hr0 : (0 : ℚ) ≤ ((N % 3 : ℕ) : ℚ) := by positivity
  rw [Int.cast_natCast]
  constructor
  · rw [hq]; linarith
  · rw [hq]; linarith

/-- All terms of the sequence are `(numerator)/3`, the numerator iterating `g`. -/
private lemma b_iter (n k : ℕ) : b n k = ((g^[k] n : ℕ) : ℚ) / 3 := by
  induction k with
  | zero => simp [b]
  | succ k ih =>
    have hN : g^[k + 1] n = g (g^[k] n) := Function.iterate_succ_apply' g k n
    have hfloor : ⌊((g^[k] n : ℕ) : ℚ) / 3⌋ = ((g^[k] n / 3 : ℕ) : ℤ) := floor_third (g^[k] n)
    rw [hN, b, ih, hfloor]
    simp only [Int.cast_natCast, g, Nat.cast_mul]
    ring

/-- A numerator divisible by `3` means the sequence has reached an integer. -/
private lemma reaches_of_dvd (n k : ℕ) (h : 3 ∣ g^[k] n) :
    ∃ k' : ℕ, ∃ m : ℤ, b n k' = (m : ℚ) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨k, (c : ℤ), ?_⟩
  rw [b_iter, hc]
  push_cast
  ring

/-! ## The windowed orbit search and its soundness -/

/-- `go K r` walks the orbit of `r` for at most `K` steps, testing `3 ∣ ·` at each step and keeping
only the residue modulo the largest still-relevant power of `3`. It answers `true` exactly when it
finds a multiple of `3`. -/
private def go : ℕ → ℕ → Bool
  | 0, _ => false
  | K + 1, r => if r % 3 = 0 then true else go K (g r % 3 ^ K)

/-- Soundness of `go`: a `true` answer exhibits a genuine index `i < K` with `3 ∣ g^[i] r`. -/
private lemma go_sound : ∀ (K r : ℕ), go K r = true → ∃ i : ℕ, i < K ∧ 3 ∣ g^[i] r
  | 0, r, h => by simp [go] at h
  | K + 1, r, h => by
    simp only [go] at h
    split at h
    · rename_i h3
      exact ⟨0, by omega, Nat.dvd_of_mod_eq_zero h3⟩
    · rename_i h3
      obtain ⟨i, hi, hd⟩ := go_sound K (g r % 3 ^ K) h
      refine ⟨i + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply g i r]
      exact hits_lift (g r) K i hi hd

/-! ## The 64 classes modulo `729` that survive six steps -/

/-- The residues modulo `729` other than the fixed points `4` and `5` whose first six numerators are
all coprime to `3`. There are 62 of them (`4` and `5` aside); they are the union of the four open
classes `H1`–`H4` of the reduction `R_oeis_a083863_R1`. -/
private def survHi : List ℕ :=
  [17, 35, 40, 43, 61, 70, 85, 89, 113, 115, 116, 142, 148, 151, 170, 205, 212, 229, 239, 247,
   248, 260, 274, 275, 277, 278, 283, 293, 313, 328, 332, 356, 364, 391, 395, 401, 410, 413, 422,
   436, 448, 455, 476, 482, 517, 518, 520, 529, 536, 547, 601, 602, 607, 628, 637, 638, 644, 653,
   665, 679, 715, 719]

set_option maxRecDepth 200000 in
/-- Every residue `s < 729` either is one of the fixed points `4`, `5`, or a class of `survHi` (where
the orbit walk still has to be done), or dies within six steps. This is the kernel check that
completes the residue classes modulo `729`. -/
private theorem residues_ok :
    (List.range 729).all
      (fun s => if s ∈ ([4, 5] ++ survHi) then true else go 6 s) = true := by
  decide

/-! ## The finite check over the surviving classes -/

/-- The finite Boolean check: walk the orbit of every lift `729 * q + s` (`q < Q`) of a class `s` of
`survHi`, and of the two fixed-point classes `s ∈ {4, 5}` at every `q ≥ 1` (the values `4` and `5`
themselves are below `6` and are excluded by the hypothesis). -/
private def chk (Q L : ℕ) : Bool :=
  ((List.range Q).all (fun q => survHi.all (fun s => go L (729 * q + s))) &&
    (List.range (Q - 1)).all (fun q => go L (729 * (q + 1) + 4))) &&
    (List.range (Q - 1)).all (fun q => go L (729 * (q + 1) + 5))

/-- `chk` for the surviving classes `≥ 6`. -/
private lemma chk_hi {Q L : ℕ} (h : chk Q L = true) :
    ∀ q : ℕ, q < Q → ∀ s : ℕ, s ∈ survHi → go L (729 * q + s) = true := by
  have hA : (List.range Q).all (fun q => survHi.all (fun s => go L (729 * q + s))) = true := by
    have h' := h
    rw [chk, Bool.and_eq_true, Bool.and_eq_true] at h'
    exact h'.1.1
  intro q hq s hs
  have h1 := List.all_eq_true.mp hA q (List.mem_range.mpr hq)
  exact List.all_eq_true.mp h1 s hs

/-- `chk` for the two fixed-point classes `4` and `5`, at lifts `≥ 6`. -/
private lemma chk_low {Q L : ℕ} (h : chk Q L = true) :
    ∀ q : ℕ, q < Q - 1 → go L (729 * (q + 1) + 4) = true ∧ go L (729 * (q + 1) + 5) = true := by
  have h' := h
  rw [chk, Bool.and_eq_true, Bool.and_eq_true] at h'
  intro q hq
  exact ⟨List.all_eq_true.mp h'.1.2 q (List.mem_range.mpr hq),
    List.all_eq_true.mp h'.2 q (List.mem_range.mpr hq)⟩

/-! ## From the finite check to the sequence -/

/-- If the finite check `chk Q L` passes, then every `n` with `6 ≤ n < 729 * Q` reaches an
integer. -/
private lemma hit_of_chk {Q L : ℕ} (h : chk Q L = true) :
    ∀ n : ℕ, 6 ≤ n → n < 729 * Q → ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ) := by
  intro n h6 hN
  have hdec : 729 * (n / 729) + n % 729 = n := Nat.div_add_mod n 729
  have hq : n / 729 < Q := by
    have hN' : n < Q * 729 := by rw [mul_comm]; exact hN
    exact (Nat.div_lt_iff_lt_mul (by norm_num)).mpr hN'
  by_cases hmem : n % 729 ∈ ([4, 5] ++ survHi)
  · rcases List.mem_append.mp hmem with h45 | hhi
    · have h45' : n % 729 = 4 ∨ n % 729 = 5 := by simpa using h45
      have hq1 : 0 < n / 729 := by rcases h45' with h' | h' <;> omega
      obtain ⟨hl4, hl5⟩ := chk_low h (n / 729 - 1) (by omega)
      have hsub : n / 729 - 1 + 1 = n / 729 := by omega
      rcases h45' with h' | h'
      · have hval4 : 729 * (n / 729) + 4 = n := by omega
        rw [hsub, hval4] at hl4
        obtain ⟨i, -, hd⟩ := go_sound L n hl4
        exact reaches_of_dvd n i hd
      · have hval5 : 729 * (n / 729) + 5 = n := by omega
        rw [hsub, hval5] at hl5
        obtain ⟨i, -, hd⟩ := go_sound L n hl5
        exact reaches_of_dvd n i hd
    · have hgo : go L (729 * (n / 729) + n % 729) = true := chk_hi h (n / 729) hq (n % 729) hhi
      rw [hdec] at hgo
      obtain ⟨i, -, hd⟩ := go_sound L n hgo
      exact reaches_of_dvd n i hd
  · have hmodlt : n % 729 < 729 := Nat.mod_lt _ (by norm_num)
    have hres : (if n % 729 ∈ ([4, 5] ++ survHi) then true else go 6 (n % 729)) = true :=
      List.all_eq_true.mp residues_ok (n % 729) (List.mem_range.mpr hmodlt)
    rw [if_neg hmem] at hres
    obtain ⟨i, hi, hd⟩ := go_sound 6 (n % 729) hres
    exact reaches_of_dvd n i (hits_lift n 6 i hi hd)

/-! ## The kernel checks -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 30000000 in
/-- Kernel check over the surviving classes modulo `729` lifted below `3^13`: all 1594317 values
`6 ≤ n < 3^13`, the longest orbit segment being 39 steps at `n = 1463921`. -/
private theorem chk_13 : chk 2187 40 = true := by decide

/-- **The finite case, proved.** Every `n` with `6 ≤ n < 3^13` reaches an integer. This is `H1`
proved outright by the kernel check `chk_13`. -/
private theorem hit_bound_13 (n : ℕ) (h6 : 6 ≤ n) (h : n < 3 ^ 13) :
    ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ) := by
  have hN : n < 729 * 2187 := by norm_num at h ⊢; omega
  exact hit_of_chk chk_13 n h6 hN

/-! ## The reduction -/

/-- The finite case: every `n` with `6 ≤ n < 3^13` reaches an integer. Proved in this file
(`H1_proved`, from the kernel check `chk_13`). -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n → n < 3 ^ 13 →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

/-- The cofinite tail: every `n ≥ 3^13` reaches an integer. This is all that is left open. -/
def H2 : Prop := ∀ n : ℕ, 3 ^ 13 ≤ n →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

theorem H1_proved : H1 := by
  intro n h6 h
  exact hit_bound_13 n h6 h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083863.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n (3 ^ 13) with h | h
  · exact h1 n hn h
  · exact h2 n h

end OMA.R_oeis_a083863_R2
