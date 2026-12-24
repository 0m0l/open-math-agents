import OMAReductions.R_oeis_a024451_R1

/-!
The bounded check follows the reciprocal-prefix recurrence. The exact rational-numerator
bridge is adapted from the upstream A024451.R1 proof, which credits @samyycX
for the coprimality argument. The bounded verifier uses modular arithmetic at every step.
-/
namespace OMA.R_oeis_a024451_R1_H3_R1

open OMA.S_oeis_a024451 (a)

private noncomputable def primeAt : ℕ → ℕ := Nat.nth Nat.Prime
private noncomputable def denominator : ℕ → ℕ :=
  fun k => Nat.rec 1 (fun j d => primeAt j * d) k
private noncomputable def numerator : ℕ → ℕ :=
  fun k => Nat.rec 0 (fun j b => primeAt j * b + denominator j) k

private theorem numerator_correct (n : ℕ) : a n = numerator n := by
  have prime_prime (j : ℕ) : (primeAt j).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  have prime_strictMono : StrictMono primeAt :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have denominator_succ (k : ℕ) : denominator (k + 1) = primeAt k * denominator k := rfl
  have numerator_succ (k : ℕ) :
      numerator (k + 1) = primeAt k * numerator k + denominator k := rfl

  have denominator_pos (n : ℕ) : 0 < denominator n := by
    induction n with
    | zero => decide
    | succ n ih => exact mul_pos (prime_prime n).pos ih

  have prime_not_dvd_denominator {i n : ℕ} (hi : n ≤ i) :
      ¬ primeAt i ∣ denominator n := by
    induction n with
    | zero => exact (prime_prime i).not_dvd_one
    | succ n ih =>
      rw [denominator_succ, (prime_prime i).dvd_mul]
      push Not
      refine ⟨?_, ih (by omega)⟩
      rw [Nat.prime_dvd_prime_iff_eq (prime_prime i) (prime_prime n)]
      exact (prime_strictMono (show n < i by omega)).ne'

  have reduced (n : ℕ) : (numerator n).Coprime (denominator n) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [numerator_succ, denominator_succ, Nat.coprime_mul_iff_right]
      have hp : (primeAt n).Coprime (denominator n) :=
        (prime_prime n).coprime_iff_not_dvd.mpr (prime_not_dvd_denominator le_rfl)
      constructor
      · rw [add_comm, mul_comm (primeAt n), Nat.coprime_add_mul_right_left]
        exact hp.symm
      · rw [Nat.coprime_add_self_left, Nat.coprime_mul_iff_left]
        exact ⟨hp, ih⟩

  have reciprocal_sum (n : ℕ) :
      (∑ i ∈ Finset.range n, (1 : ℚ) / (primeAt i : ℚ)) =
        (Nat.cast (numerator n) : ℚ) / (Nat.cast (denominator n) : ℚ) := by
    induction n with
    | zero => simp [numerator, denominator]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, numerator_succ, denominator_succ]
      push_cast
      have hp : (primeAt n : ℚ) ≠ 0 := by exact_mod_cast (prime_prime n).ne_zero
      have hd : (Nat.cast (denominator n) : ℚ) ≠ 0 := by
        exact_mod_cast (denominator_pos n).ne'
      field_simp

  have exact_numerator (n : ℕ) : a n = numerator n := by
    unfold OMA.S_oeis_a024451.a
    change (∑ i ∈ Finset.range n, (1 : ℚ) / (primeAt i : ℚ)).num.natAbs = numerator n
    rw [reciprocal_sum]
    have hcop : Nat.Coprime (Int.ofNat (numerator n)).natAbs (Int.ofNat (denominator n)).natAbs := by
      simpa using reduced n
    have hpos : 0 < Int.ofNat (denominator n) := Int.natCast_pos.mpr (denominator_pos n)
    have hnum := Rat.num_div_eq_of_coprime hpos hcop
    simpa only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.natAbs_natCast] using
      congrArg Int.natAbs hnum

  exact exact_numerator n

private def step (r p : Nat) (s : Nat × Nat) : Nat × Nat :=
  ((p * s.1 + s.2) % (r*r), (p * s.2) % (r*r))

private def partials (r : Nat) : Nat → Nat × Nat
  | 0 => (0, 1 % (r*r))
  | t+1 => if t.Prime then step r t (partials r t) else partials r t

private def scan (r : Nat) : Nat → Nat × Nat × Bool
  | 0 => (0, 1 % (r*r), true)
  | t+1 =>
    let s := scan r t
    if t.Prime then
      ((t * s.1 + s.2.1) % (r*r), (t * s.2.1) % (r*r),
        s.2.2 && (if 2 < t then decide (s.1 ≠ 0) else true))
    else s

private theorem scan_eq (r b : Nat) : ((scan r b).1, (scan r b).2.1) = partials r b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    by_cases hp : b.Prime
    · simp only [scan, partials, if_pos hp]
      rw [← ih]
      rfl
    · simpa [scan, partials, hp] using ih

private theorem fromScan {r b t : Nat} (hb : (scan r b).2.2 = true)
    (h : t < b) (hp : t.Prime) (ht : 2 < t) : (partials r t).1 ≠ 0 := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hbp : b.Prime
    · simp only [scan, if_pos hbp, Bool.and_eq_true] at hb
      by_cases he : t = b
      · subst t
        rw [← scan_eq]
        simpa [ht] using hb.2
      · exact ih hb.1 (by omega)
    · simp only [scan, if_neg hbp] at hb
      exact ih hb (by
        have hne : t ≠ b := fun hb' => hbp (hb' ▸ hp)
        omega)


private def tick (r t : Nat) (s : Nat × Nat × Bool) : Nat × Nat × Bool :=
  ((t*s.1+s.2.1)%(r*r), (t*s.2.1)%(r*r),
    s.2.2 && (if 2 < t then decide (s.1 ≠ 0) else true))

private theorem scan_fold (r t : Nat) :
    ((List.range t).filter fun p => decide p.Prime).foldl (fun s p => tick r p s) (0, 1%(r*r), true)
      = scan r t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.range_succ, List.filter_append, List.foldl_append, ih]
    by_cases hp : t.Prime <;> simp [scan, hp, tick]

private theorem range_clip {m r : Nat} (h : r ≤ m) :
    (List.range m).filter (fun p => decide (p < r)) = List.range r := by
  induction m with
  | zero =>
    have : r = 0 := by omega
    subst r
    rfl
  | succ m ih =>
    by_cases he : r = m+1
    · subst r
      apply List.filter_eq_self.mpr
      intro a ha
      simpa using List.mem_range.mp ha
    · rw [List.range_succ, List.filter_append, ih (by omega)]
      simp [show ¬m < r by omega]

private def primeTable : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193]

set_option maxHeartbeats 2000000 in
private theorem primeTable_correct :
    primeTable = (List.range 1201).filter (fun p => decide p.Prime) := by
  have he : (fun p : Nat => decide p.Prime) =
      (fun p => decide (2 ≤ p ∧ p.minFac = p)) := by
    funext p
    by_cases h : p.Prime
    · have h' := Nat.prime_def_minFac.mp h
      simp [h, h']
    · have h' : ¬ (2 ≤ p ∧ p.minFac = p) := fun hf => h (Nat.prime_def_minFac.mpr hf)
      simp [h, h']
  rw [he]
  decide +kernel

private theorem table_prefix {r : Nat} (hr : r ≤ 1201) :
    primeTable.filter (fun p => decide (p < r)) =
      (List.range r).filter (fun p => decide p.Prime) := by
  rw [primeTable_correct, ← range_clip hr]
  simp [List.filter_filter, Bool.and_comm]

private def finiteCheck : Bool := primeTable.all fun r =>
  if 1000 < r then
    ((primeTable.filter fun p => decide (p < r)).foldl
      (fun s p => tick r p s) (0, 1%(r*r), true)).2.2
  else true

set_option maxHeartbeats 2000000 in
private theorem finiteCheck_ok : finiteCheck = true := by
  decide +kernel

private theorem checked_at {r : Nat} (hr : 1000 < r) (hrb : r ≤ 1200)
    (hp : r.Prime) : (scan r r).2.2 = true := by
  have hm : r ∈ primeTable := by
    rw [primeTable_correct, List.mem_filter, List.mem_range]
    exact ⟨by omega, by simpa using hp⟩
  have hh := finiteCheck_ok
  unfold finiteCheck at hh
  have h := List.all_eq_true.mp hh r hm
  rw [if_pos hr, table_prefix (show r ≤ 1201 by omega), scan_fold] at h
  exact h

private theorem modularState (r t : ℕ) :
    partials r t = (numerator (Nat.count Nat.Prime t) % (r*r),
      denominator (Nat.count Nat.Prime t) % (r*r)) := by
  induction t with
  | zero => simp [partials, numerator, denominator]
  | succ t ih =>
    rw [partials, Nat.count_succ]
    by_cases hp : t.Prime
    · simp only [hp, if_true]
      rw [ih, show numerator (Nat.count Nat.Prime t + 1) =
        primeAt (Nat.count Nat.Prime t) * numerator (Nat.count Nat.Prime t) +
          denominator (Nat.count Nat.Prime t) from rfl,
        show denominator (Nat.count Nat.Prime t + 1) =
          primeAt (Nat.count Nat.Prime t) * denominator (Nat.count Nat.Prime t) from rfl,
        show primeAt (Nat.count Nat.Prime t) = t from Nat.nth_count hp]
      apply Prod.ext
      · exact (((Nat.ModEq.refl t).mul (Nat.mod_modEq _ _)).add
          (Nat.mod_modEq _ _))
      · exact ((Nat.ModEq.refl t).mul (Nat.mod_modEq _ _))
    · simpa [hp] using ih

private theorem bounded (r n : ℕ) (hp : r.Prime) (hr : 1000 < r)
    (hbound : r ≤ 1200) (hn : 1 ≤ n) (hnr : n < Nat.count Nat.Prime r) :
    ¬ r*r ∣ a n := by
  have hs := checked_at hr hbound hp
  let t := Nat.nth Nat.Prime n
  have ht : t < r := Nat.nth_lt_of_lt_count hnr
  have htp : t.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have ht2 : 2 < t := by
    have hh := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 0 < n by omega)
    simpa using hh
  have htn : Nat.count Nat.Prime t = n := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime n
  have hnz := fromScan hs ht htp ht2
  rw [modularState, htn, ← numerator_correct] at hnz
  exact fun hv => hnz (Nat.mod_eq_zero_of_dvd hv)

/-- The middle, finite range still to be checked. -/
def H1 : Prop :=
  ∀ r n : ℕ, r.Prime → 1200 < r → r ≤ 1000000 → 1 ≤ n →
    n < Nat.count Nat.Prime r → ¬ r*r ∣ a n

/-- The remaining prime tail. -/
def H2 : Prop :=
  ∀ r n : ℕ, r.Prime → 1000000 < r → 1 ≤ n →
    n < Nat.count Nat.Prime r → ¬ r*r ∣ a n

theorem main : H1 → H2 → OMA.R_oeis_a024451_R1.H3 := by
  intro h1 h2 r n hp hr hn hnr
  by_cases hl : r ≤ 1200
  · exact bounded r n hp hr hl hn hnr
  · by_cases hu : r ≤ 1000000
    · exact h1 r n hp (by omega) hu hn hnr
    · exact h2 r n hp (by omega) hn hnr

end OMA.R_oeis_a024451_R1_H3_R1





