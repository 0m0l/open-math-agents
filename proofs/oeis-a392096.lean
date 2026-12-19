import OMAStatements.S_oeis_a392096

/-!
# Proof of OEIS A392096 Conjecture

We prove that every `k >= 1` whose `SRS(k)` width pattern has the form
`1, 2, 1, 0, 1, 2, 1, 0, ..., 0, 1, 2, 1` (with `r >= 2` blocks of `1, 2, 1`)
satisfies `2 * k < sigma(k)` and `3 * sigma(k) < 8 * k`.

Structure of the proof:
1. From `srsWidthPattern k = target r`, deduce `(srsPositions k).length = 2 * r >= 4` and the
   exact parity pattern `(srsPositions k)[i] % 2 = 1 ↔ i % 4 < 2`.
2. Write `k = 2^m * q` with `Odd q`, and set `B = 2^(m+1)`. Characterize odd elements of
   `srsPositions k` as odd divisors `d | q` with `d*(d+1) <= B*q`, and even elements as
   `B * e` where `e | q` and `(B*e)*(B*e+1) <= B*q`.
3. Split `srsPositions k` into `oddList` and `evenList` (the `e`'s), show `evenList` is a
   prefix of `oddList`, and assemble `allDivs = oddList ++ (evenList.reverse.map (q / ·))`,
   which is the complete strictly sorted list of all `2*r` divisors of `q`.
4. Prove the gap inequality `B * allDivs[2*i+1] < allDivs[2*i+2]` for all `i < r - 1`,
   along with `allDivs[0] = 1` and `3 <= allDivs[1] < B`.
5. Deduce `B / (B - 1) < sigma(q) / q < 4/3 + 2 / (3 * (B - 1))`, and multiply by
   `sigma(2^m) * q = (B - 1) * q` to get `2 * k < sigma(k) < 8 * k / 3`.
-/

namespace OMA.A392096Proof

open OMA.S_oeis_a392096

/-! ### Part 1: Target width pattern and parity of `srsPositions k` -/

private def patVal (i : ℕ) : ℤ :=
  match i % 4 with
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | _ => 0

private lemma replicate_flatten_len (t : ℕ) :
    ((List.replicate t ([1, 2, 1, 0] : List ℤ)).flatten).length = 4 * t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp [List.replicate_succ, ih]
    omega

private lemma replicate_flatten_getElem (t i : ℕ) (hi : i < 4 * t) :
    ((List.replicate t ([1, 2, 1, 0] : List ℤ)).flatten)[i]'(by rw [replicate_flatten_len]; exact hi) =
      patVal i := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    by_cases h4 : i < 4
    · rw [List.getElem_append_left (by simpa using h4)]
      interval_cases i <;> rfl
    · rw [List.getElem_append_right (by simpa using (show 4 ≤ i by omega))]
      have hlen : ([1, 2, 1, 0] : List ℤ).length = 4 := rfl
      simp only [hlen]
      have hrec := ih (i - 4) (by omega)
      rw [hrec]
      unfold patVal
      have hmod : (i - 4) % 4 = i % 4 := by omega
      rw [hmod]

private lemma target_len (r : ℕ) (hr : 2 ≤ r) :
    ((List.replicate (r - 1) ([1, 2, 1, 0] : List ℤ)).flatten ++ [1, 2, 1]).length = 4 * r - 1 := by
  simp [replicate_flatten_len]
  omega

private lemma target_getElem (r i : ℕ) (hr : 2 ≤ r) (hi : i < 4 * r - 1) :
    ((List.replicate (r - 1) ([1, 2, 1, 0] : List ℤ)).flatten ++ [1, 2, 1])[i]'(by
        rw [target_len r hr]; exact hi) = patVal i := by
  by_cases hlt : i < 4 * (r - 1)
  · rw [List.getElem_append_left (by rw [replicate_flatten_len]; exact hlt)]
    exact replicate_flatten_getElem (r - 1) i hlt
  · rw [List.getElem_append_right (by rw [replicate_flatten_len]; omega)]
    simp only [replicate_flatten_len]
    have hmod : i % 4 = i - 4 * (r - 1) := by omega
    unfold patVal
    rw [hmod]
    have hd : i - 4 * (r - 1) = 0 ∨ i - 4 * (r - 1) = 1 ∨ i - 4 * (r - 1) = 2 := by omega
    rcases hd with h | h | h <;> simp [h]

private lemma scanl_getElem_succ {α β : Type*} (f : β → α → β) (init : β) (l : List α)
    (i : ℕ) (hi : i < l.length) :
    (l.scanl f init)[i + 1]'(by simp [hi]) =
      f ((l.scanl f init)[i]'(by simp; omega)) (l[i]'hi) := by
  induction l generalizing init i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero => simp [List.scanl_cons]
    | succ j =>
      simp only [List.scanl_cons, List.getElem_cons_succ]
      exact ih (f init a) j (by simpa using hi)

private lemma srsPositions_len_and_parity {k r : ℕ} (hr : 2 ≤ r)
    (hpat : srsWidthPattern k = (List.replicate (r - 1) [1, 2, 1, 0]).flatten ++ [1, 2, 1]) :
    (srsPositions k).length = 2 * r ∧
    ∀ (i : ℕ) (hi : i < (srsPositions k).length),
      (srsPositions k)[i] % 2 = 1 ↔ i % 4 < 2 := by
  set P := srsPositions k
  set f : ℤ → ℕ → ℤ := fun acc j => if j % 2 = 1 then acc + 1 else acc - 1
  set sc := P.scanl f 0
  set wL := srsWidthHalf k
  have hsc_len : sc.length = P.length + 1 := List.length_scanl
  have hwL_def : wL = sc.tail := rfl
  have hwL_len : wL.length = P.length := by rw [hwL_def, List.length_tail, hsc_len]; omega
  have hwp_len : (srsWidthPattern k).length = 4 * r - 1 := by
    rw [hpat, target_len r hr]
  have hwp_len2 : (srsWidthPattern k).length = wL.length + (wL.length - 1) := by
    unfold srsWidthPattern
    simp [wL]
  have hPlen : P.length = 2 * r := by omega
  refine ⟨hPlen, ?_⟩
  have hwL_get : ∀ (i : ℕ) (hi : i < 2 * r), wL[i]'(by omega) = patVal i := by
    intro i hi
    have h1 : (srsWidthPattern k)[i]'(by rw [hwp_len]; omega) = wL[i]'(by omega) := by
      unfold srsWidthPattern
      exact List.getElem_append_left (by change i < wL.length; omega)
    have h2 : (srsWidthPattern k)[i]'(by rw [hwp_len]; omega) = patVal i := by
      have h := target_getElem r i hr (by omega)
      simpa [hpat] using h
    rw [← h1, h2]
  have hsc_get : ∀ (i : ℕ) (hi : i < 2 * r), sc[i + 1]'(by omega) = patVal i := by
    intro i hi
    have h := hwL_get i hi
    simpa [hwL_def, List.getElem_tail] using h
  intro i hi
  have hi' : i < 2 * r := by omega
  have hstep := scanl_getElem_succ f 0 P i hi
  have hnext : sc[i + 1]'(by omega) = patVal i := hsc_get i hi'
  have hprev : sc[i]'(by omega) = if i = 0 then 0 else patVal (i - 1) := by
    cases i with
    | zero => simp [sc]
    | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact hsc_get j (by omega)
  rw [hnext, hprev] at hstep
  dsimp only [f] at hstep
  have hmod : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · have hpat_i : patVal i = 1 := by simp [patVal, hm]
    have hpat_p : (if i = 0 then (0 : ℤ) else patVal (i - 1)) = 0 := by
      split_ifs with h0
      · rfl
      · have : (i - 1) % 4 = 3 := by omega
        simp [patVal, this]
    rw [hpat_i, hpat_p] at hstep
    split_ifs at hstep with hodd
    · exact ⟨fun _ => by omega, fun _ => hodd⟩
    · omega
  · have hpat_i : patVal i = 2 := by simp [patVal, hm]
    have hi0 : i ≠ 0 := by omega
    have hpat_p : (if i = 0 then (0 : ℤ) else patVal (i - 1)) = 1 := by
      simp only [hi0, ↓reduceIte]
      have : (i - 1) % 4 = 0 := by omega
      simp [patVal, this]
    rw [hpat_i, hpat_p] at hstep
    split_ifs at hstep with hodd
    · exact ⟨fun _ => by omega, fun _ => hodd⟩
    · omega
  · have hpat_i : patVal i = 1 := by simp [patVal, hm]
    have hi0 : i ≠ 0 := by omega
    have hpat_p : (if i = 0 then (0 : ℤ) else patVal (i - 1)) = 2 := by
      simp only [hi0, ↓reduceIte]
      have : (i - 1) % 4 = 1 := by omega
      simp [patVal, this]
    rw [hpat_i, hpat_p] at hstep
    split_ifs at hstep with hodd
    · omega
    · exact ⟨fun h => absurd h hodd, fun h => by omega⟩
  · have hpat_i : patVal i = 0 := by simp [patVal, hm]
    have hi0 : i ≠ 0 := by omega
    have hpat_p : (if i = 0 then (0 : ℤ) else patVal (i - 1)) = 1 := by
      simp only [hi0, ↓reduceIte]
      have : (i - 1) % 4 = 2 := by omega
      simp [patVal, this]
    rw [hpat_i, hpat_p] at hstep
    split_ifs at hstep with hodd
    · omega
    · exact ⟨fun h => absurd h hodd, fun h => by omega⟩

/-! ### Part 2: 2-adic factorization of `k` and characterization of `srsPositions k` -/

private lemma exists_two_pow_mul_odd (k : ℕ) (hk : 1 ≤ k) :
    ∃ m q : ℕ, Odd q ∧ k = 2 ^ m * q := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hev : k % 2 = 0
    · have hk2 : 1 ≤ k / 2 := by omega
      rcases ih (k / 2) (by omega) hk2 with ⟨m, q, hq, hEq⟩
      refine ⟨m + 1, q, hq, ?_⟩
      rw [pow_succ', mul_assoc, ← hEq]
      omega
    · exact ⟨0, k, ⟨k / 2, by omega⟩, by simp⟩

private lemma two_pow_mul_odd_inj {a b q1 q2 : ℕ} (h1 : Odd q1) (h2 : Odd q2)
    (heq : 2 ^ a * q1 = 2 ^ b * q2) : a = b ∧ q1 = q2 := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using heq
    | succ b' =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      rcases h1 with ⟨t, rfl⟩
      omega
  | succ a' ih =>
    cases b with
    | zero =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      rcases h2 with ⟨t, rfl⟩
      omega
    | succ b' =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at heq
      have h' : 2 ^ a' * q1 = 2 ^ b' * q2 := by omega
      rcases ih h' with ⟨hab, hq⟩
      exact ⟨by omega, hq⟩

private lemma srsPositions_pairwise_lt (k : ℕ) : (srsPositions k).Pairwise (· < ·) := by
  unfold srsPositions
  exact List.Pairwise.filter _ List.pairwise_lt_range

private lemma mem_srsPositions_odd {k m q j : ℕ} (hq : Odd q) (hk : k = 2 ^ m * q)
    (hj_odd : j % 2 = 1) :
    j ∈ srsPositions k ↔ j ∣ q ∧ j * (j + 1) ≤ 2 ^ (m + 1) * q := by
  unfold srsPositions
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, hj_odd, ↓reduceIte]
  have h2k : 2 * k = 2 ^ (m + 1) * q := by rw [hk, pow_succ']; ring
  constructor
  · rintro ⟨_, _, hle, hdvd⟩
    refine ⟨?_, by omega⟩
    rw [hk] at hdvd
    have hcop : Nat.Coprime j (2 ^ m) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_two_right]
      exact ⟨j / 2, by omega⟩
    exact hcop.dvd_of_dvd_mul_left hdvd
  · rintro ⟨hdvd, hle⟩
    have hj1 : 1 ≤ j := by omega
    have hjlt : j < 2 * k + 1 := by nlinarith
    refine ⟨hjlt, hj1, by omega, ?_⟩
    rw [hk]
    exact dvd_mul_of_dvd_right hdvd (2 ^ m)

private lemma mem_srsPositions_even {k m q j : ℕ} (hq : Odd q) (hk : k = 2 ^ m * q)
    (hj_even : j % 2 = 0) :
    j ∈ srsPositions k ↔ ∃ d, d ∣ q ∧ j = 2 ^ (m + 1) * d ∧ j * (j + 1) ≤ 2 ^ (m + 1) * q := by
  unfold srsPositions
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq,
    show ¬ (j % 2 = 1) by omega, ↓reduceIte]
  have h2k : 2 * k = 2 ^ (m + 1) * q := by rw [hk, pow_succ']; ring
  constructor
  · rintro ⟨_, hj1, hle, hdvd⟩
    set r := j / 2
    have hjr : j = 2 * r := by omega
    have hr1 : 1 ≤ r := by omega
    have hrk : r ≤ k := by nlinarith
    rcases hdvd with ⟨u, hu⟩
    have hkeq : k = r * (2 * u + 1) := by
      have hsub : k - r = 2 * r * u := by rw [← hjr]; exact hu
      have hadd : k = r + 2 * r * u := by omega
      rw [hadd]; ring
    rcases exists_two_pow_mul_odd r hr1 with ⟨a, d, hd_odd, hr_eq⟩
    have hprod_odd : Odd (d * (2 * u + 1)) := Odd.mul hd_odd ⟨u, rfl⟩
    have hcomb : 2 ^ m * q = 2 ^ a * (d * (2 * u + 1)) := by
      rw [← hk, hkeq, hr_eq]; ring
    rcases two_pow_mul_odd_inj hq hprod_odd hcomb with ⟨hma, hqeq⟩
    refine ⟨d, ⟨2 * u + 1, hqeq⟩, ?_, by omega⟩
    rw [hjr, hr_eq, ← hma, pow_succ']; ring
  · rintro ⟨d, hdvd, rfl, hle⟩
    have hd_pos : 1 ≤ d := by
      rcases hdvd with ⟨t, ht⟩
      rcases hq with ⟨s, hs⟩
      by_contra h0
      have hd0 : d = 0 := by omega
      rw [hd0, zero_mul] at ht
      omega
    have hB_pos : 2 ≤ 2 ^ (m + 1) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      rw [pow_succ']; omega
    have hj1 : 1 ≤ 2 ^ (m + 1) * d := by nlinarith
    have hjlt : 2 ^ (m + 1) * d < 2 * k + 1 := by nlinarith
    refine ⟨hjlt, hj1, by omega, ?_⟩
    rcases hdvd with ⟨t, ht⟩
    have ht_odd : Odd t := by
      rcases hq with ⟨s, hs⟩
      refine ⟨t / 2, ?_⟩
      by_contra hne
      have hev : t % 2 = 0 := by omega
      have : (d * t) % 2 = 0 := by
        rw [Nat.mul_mod, hev, mul_zero, Nat.zero_mod]
      omega
    rcases ht_odd with ⟨u, rfl⟩
    refine ⟨u, ?_⟩
    have hdiv2 : 2 ^ (m + 1) * d / 2 = 2 ^ m * d := by
      rw [pow_succ', mul_assoc]; omega
    rw [hdiv2, hk, ht]
    have hcalc : 2 ^ m * (d * (2 * u + 1)) = 2 ^ m * d + 2 ^ (m + 1) * d * u := by
      rw [pow_succ']; ring
    omega

/-! ### Part 3: Splitting `srsPositions k` into `oddList` and `evenList`, and assembling `allDivs` -/

private lemma pairwise_lt_getElem_lt {l : List ℕ} (hl : l.Pairwise (· < ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    l[i]'hi < l[j]'hj := by
  exact List.pairwise_iff_getElem.mp hl i j hi hj hij

private lemma filter_parity_blocks (P : List ℕ) (r : ℕ) (hlen : P.length = 2 * r)
    (hpar : ∀ (i : ℕ) (hi : i < P.length), P[i] % 2 = 1 ↔ i % 4 < 2) :
    let oddL := P.filter (fun j => j % 2 = 1)
    let evenRaw := P.filter (fun j => j % 2 = 0)
    oddL.length + evenRaw.length = 2 * r ∧
    evenRaw.length = 2 * (r / 2) ∧
    (∀ (t : ℕ) (ht : 2 * t + 1 < oddL.length),
      ∃ h0 : 4 * t < P.length, ∃ h1 : 4 * t + 1 < P.length,
        oddL[2 * t]'(by omega) = P[4 * t]'h0 ∧
        oddL[2 * t + 1]'ht = P[4 * t + 1]'h1) ∧
    (∀ (t : ℕ) (ht : 2 * t + 1 < evenRaw.length),
      ∃ h2 : 4 * t + 2 < P.length, ∃ h3 : 4 * t + 3 < P.length,
        evenRaw[2 * t]'(by omega) = P[4 * t + 2]'h2 ∧
        evenRaw[2 * t + 1]'ht = P[4 * t + 3]'h3) := by
  -- Induction on r by peeling 4 elements (r -> r + 2) with base cases r = 0, r = 1!
  induction r using Nat.strong_induction_on generalizing P with
  | h r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      cases P with
      | nil => simp
      | cons _ _ => simp at hlen
    · by_cases hr1 : r = 1
      · subst hr1
        match P with
        | [a, b] =>
          have ha : a % 2 = 1 := (hpar 0 (by simp)).mpr (by decide)
          have hb : b % 2 = 1 := (hpar 1 (by simp)).mpr (by decide)
          have ha0 : ¬ (a % 2 = 0) := by omega
          have hb0 : ¬ (b % 2 = 0) := by omega
          simp [ha, hb]
          intro t ht
          have ht0 : t = 0 := by omega
          subst ht0
          exact ⟨by decide, by decide, rfl⟩
        | [] | [_] | _ :: _ :: _ :: _ => simp at hlen
      · -- r >= 2, peel first 4 elements [a, b, c, d] ++ rest
        match P with
        | a :: b :: c :: d :: rest =>
          have hrest_len : rest.length = 2 * (r - 2) := by simp at hlen; omega
          have ha : a % 2 = 1 := (hpar 0 (by simp)).mpr (by decide)
          have hb : b % 2 = 1 := (hpar 1 (by simp)).mpr (by decide)
          have hc : c % 2 = 0 := by
            have hne : c % 2 ≠ 1 := mt (hpar 2 (by simp)).mp (by decide)
            omega
          have hd : d % 2 = 0 := by
            have hne : d % 2 ≠ 1 := mt (hpar 3 (by simp)).mp (by decide)
            omega
          have ha0 : ¬ (a % 2 = 0) := by omega
          have hb0 : ¬ (b % 2 = 0) := by omega
          have hc1 : ¬ (c % 2 = 1) := by omega
          have hd1 : ¬ (d % 2 = 1) := by omega
          have hrest_par : ∀ (i : ℕ) (hi : i < rest.length), rest[i] % 2 = 1 ↔ i % 4 < 2 := by
            intro i hi
            have h := hpar (i + 4) (by simp; omega)
            have heq : (a :: b :: c :: d :: rest)[i + 4]'(by simp; omega) = rest[i]'hi := rfl
            rw [heq] at h
            have hmod : (i + 4) % 4 = i % 4 := by omega
            rwa [hmod] at h
          rcases ih (r - 2) (by omega) rest hrest_len hrest_par with
            ⟨hsum, hevlen, hodd_idx, hev_idx⟩
          dsimp only
          simp only [List.filter_cons, ha, hb, hc, hd, ha0, hb0, hc1, hd1,
            decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine ⟨by simp; omega, by simp [hevlen]; omega, ?_, ?_⟩
          · intro t ht
            cases t with
            | zero =>
              exact ⟨by simp, by simp, rfl, rfl⟩
            | succ t' =>
              have ht' : 2 * t' + 1 < (rest.filter (fun j => decide (j % 2 = 1))).length := by
                simp at ht; omega
              rcases hodd_idx t' ht' with ⟨h0, h1, e0, e1⟩
              refine ⟨by simp; omega, by simp; omega, ?_, ?_⟩
              · simpa [show 2 * (t' + 1) = 2 * t' + 2 by omega,
                  show 4 * (t' + 1) = 4 * t' + 4 by omega] using e0
              · simpa [show 2 * (t' + 1) + 1 = 2 * t' + 1 + 2 by omega,
                  show 4 * (t' + 1) + 1 = 4 * t' + 1 + 4 by omega] using e1
          · intro t ht
            cases t with
            | zero =>
              exact ⟨by simp, by simp, rfl, rfl⟩
            | succ t' =>
              have ht' : 2 * t' + 1 < (rest.filter (fun j => decide (j % 2 = 0))).length := by
                simp at ht; omega
              rcases hev_idx t' ht' with ⟨h2, h3, e2, e3⟩
              refine ⟨by simp; omega, by simp; omega, ?_, ?_⟩
              · simpa [show 2 * (t' + 1) = 2 * t' + 2 by omega,
                  show 4 * (t' + 1) + 2 = 4 * t' + 2 + 4 by omega] using e2
              · simpa [show 2 * (t' + 1) + 1 = 2 * t' + 1 + 2 by omega,
                  show 4 * (t' + 1) + 3 = 4 * t' + 3 + 4 by omega] using e3
        | [] | [_] | [_, _] | [_, _, _] => simp at hlen; omega

private lemma pairwise_lt_prefix_of_downward {a b : List ℕ}
    (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·))
    (hsub : ∀ x ∈ a, x ∈ b)
    (hdown : ∀ x ∈ b, ∀ y ∈ a, x ≤ y → x ∈ a) :
    ∀ (i : ℕ) (hi : i < a.length), ∃ hbi : i < b.length, a[i]'hi = b[i]'hbi := by
  induction a generalizing b with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    cases b with
    | nil =>
      have := hsub x (by simp)
      simp at this
    | cons y ys =>
      have hx_in : x ∈ y :: ys := hsub x (by simp)
      have hy_le_x : y ≤ x := by
        rcases List.mem_cons.mp hx_in with rfl | hx_ys
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hb).1 x hx_ys)
      have hy_in : y ∈ x :: xs := hdown y (by simp) x (by simp) hy_le_x
      have hx_le_y : x ≤ y := by
        rcases List.mem_cons.mp hy_in with rfl | hy_xs
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp ha).1 y hy_xs)
      have hxy : x = y := le_antisymm hx_le_y hy_le_x
      subst hxy
      have hsub' : ∀ z ∈ xs, z ∈ ys := by
        intro z hz
        have hlt : x < z := (List.pairwise_cons.mp ha).1 z hz
        rcases List.mem_cons.mp (hsub z (List.mem_cons_of_mem x hz)) with rfl | hzy
        · omega
        · exact hzy
      have hdown' : ∀ z ∈ ys, ∀ w ∈ xs, z ≤ w → z ∈ xs := by
        intro z hz w hw hzw
        have hlt : x < z := (List.pairwise_cons.mp hb).1 z hz
        rcases List.mem_cons.mp (hdown z (List.mem_cons_of_mem x hz) w (List.mem_cons_of_mem x hw) hzw) with rfl | hzx
        · omega
        · exact hzx
      intro i hi
      cases i with
      | zero => exact ⟨by simp, rfl⟩
      | succ j =>
        rcases ih (List.pairwise_cons.mp ha).2 (List.pairwise_cons.mp hb).2 hsub' hdown' j (by simpa using hi) with
          ⟨hbj, heq⟩
        exact ⟨by simp; omega, heq⟩

/-! ### Part 4: Divisor sum and geometric bound -/

private lemma sigma_two_pow_mul_odd (m q : ℕ) (hq : Odd q) :
    ∑ d ∈ (2 ^ m * q).divisors, d = (2 ^ (m + 1) - 1) * ∑ d ∈ q.divisors, d := by
  have hcop : Nat.Coprime (2 ^ m) q := by
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_two_left]
    exact hq
  have hmult : ∑ d ∈ (2 ^ m * q).divisors, d =
      (∑ d ∈ (2 ^ m).divisors, d) * (∑ d ∈ q.divisors, d) := by
    have h := ArithmeticFunction.isMultiplicative_sigma (k := 1)
    have h1 := h.map_mul_of_coprime hcop
    simpa [ArithmeticFunction.sigma_apply] using h1
  rw [hmult]
  congr 1
  rw [Nat.divisors_prime_pow Nat.prime_two]
  rw [Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hgeom : ∑ i ∈ Finset.range (m + 1), 2 ^ i = 2 ^ (m + 1) - 1 := by
    clear hcop hmult
    induction m with
    | zero => decide
    | succ t ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow (t + 1) 2 (by omega)
      rw [pow_succ']
      omega
  exact hgeom

private lemma sum_divisors_eq_mul_recip (q : ℕ) (hq : 1 ≤ q) :
    (∑ d ∈ q.divisors, (d : ℚ)) = (q : ℚ) * ∑ d ∈ q.divisors, (1 : ℚ) / (d : ℚ) := by
  rw [Finset.mul_sum]
  have hdiv_mem : ∀ d ∈ q.divisors, q / d ∈ q.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), by omega⟩
  have hbij : ∑ d ∈ q.divisors, (d : ℚ) = ∑ d ∈ q.divisors, ((q / d : ℕ) : ℚ) := by
    refine Finset.sum_bij (fun d _ => q / d) ?_ ?_ ?_ ?_
    · exact hdiv_mem
    · intro d1 hd1 d2 hd2 hEq
      have hdvd1 : d1 ∣ q := Nat.dvd_of_mem_divisors hd1
      have hdvd2 : d2 ∣ q := Nat.dvd_of_mem_divisors hd2
      have h1 : d1 * (q / d1) = q := Nat.mul_div_cancel' hdvd1
      have h2 : d2 * (q / d2) = q := Nat.mul_div_cancel' hdvd2
      have hpos : 0 < q / d1 := Nat.pos_of_mem_divisors (hdiv_mem d1 hd1)
      rw [hEq] at h1
      nlinarith
    · intro d hd
      refine ⟨q / d, hdiv_mem d hd, ?_⟩
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (by omega)
    · intro d hd
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (by omega)]
  rw [hbij]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((q / d : ℕ) : ℚ) * (d : ℚ) = (q : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  field_simp [hne]
  linarith

private lemma pairwise_lt_divisor_sym {q : ℕ} {l : List ℕ} (hq : 1 ≤ q)
    (hl : l.Pairwise (· < ·)) (hmem : ∀ x, x ∈ l ↔ x ∣ q)
    (i : ℕ) (hi : i < l.length) :
    l[i]'hi * l[l.length - 1 - i]'(by omega) = q := by
  -- Both l and (l.reverse.map (q / ·)) are strictly sorted lists with the exact same elements!
  set l' := l.reverse.map (fun d => q / d)
  have hl'_len : l'.length = l.length := by simp [l']
  have hl'_pw : l'.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [l', List.getElem_map, List.getElem_reverse]
    have ha_lt : l.length - 1 - b < l.length - 1 - a := by omega
    have hlt := pairwise_lt_getElem_lt hl (by omega) (by omega) ha_lt
    have hd_a : l[l.length - 1 - a]'(by omega) ∣ q := (hmem _).mp (List.getElem_mem _)
    have hd_b : l[l.length - 1 - b]'(by omega) ∣ q := (hmem _).mp (List.getElem_mem _)
    have hmul_a := Nat.mul_div_cancel' hd_a
    have hmul_b := Nat.mul_div_cancel' hd_b
    have hpa : 0 < q / l[l.length - 1 - a]'(by omega) := by
      have : l[l.length - 1 - a]'(by omega) ≤ q := Nat.le_of_dvd (by omega) hd_a
      exact Nat.div_pos this (Nat.pos_of_dvd_of_pos hd_a (by omega))
    nlinarith
  have hl'_mem : ∀ x, x ∈ l' ↔ x ∣ q := by
    intro x
    simp only [l', List.mem_map, List.mem_reverse]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact Nat.div_dvd_of_dvd ((hmem d).mp hd)
    · intro hx
      refine ⟨q / x, (hmem _).mpr (Nat.div_dvd_of_dvd hx), ?_⟩
      exact Nat.div_div_self hx (by omega)
  have heq : l = l' := by
    have h1 := pairwise_lt_prefix_of_downward hl hl'_pw
      (fun x hx => (hl'_mem x).mpr ((hmem x).mp hx))
      (fun x hx _ _ _ => (hmem x).mpr ((hl'_mem x).mp hx))
    refine List.ext_getElem hl'_len.symm ?_
    intro j hj1 hj2
    rcases h1 j hj1 with ⟨_, h⟩
    exact h
  have hget : l[i]'hi = q / l[l.length - 1 - i]'(by omega) := by
    have h := congrArg (fun lst => lst[i]?) heq
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by rw [hl'_len]; exact hi)] at h
    have h2 := Option.some.inj h
    simpa [l', List.getElem_map, List.getElem_reverse] using h2
  rw [hget]
  exact Nat.div_mul_cancel ((hmem _).mp (List.getElem_mem _))

private lemma geom_sum_lt (B : ℚ) (hB : 2 ≤ B) (t : ℕ) :
    ∑ i ∈ Finset.range t, (1 / B) ^ (i + 1) < 1 / (B - 1) := by
  have hB0 : B ≠ 0 := by linarith
  have hBm1 : 0 < B - 1 := by linarith
  have htel : (B - 1) * ∑ i ∈ Finset.range t, (1 / B) ^ (i + 1) = 1 - (1 / B) ^ t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hstep : (B - 1) * (1 / B) ^ (t + 1) = (1 / B) ^ t - (1 / B) ^ (t + 1) := by
        rw [pow_succ']
        field_simp [hB0]
      linarith
  have hpow_pos : (0 : ℚ) < (1 / B) ^ t := by positivity
  rw [lt_div_iff₀ hBm1, mul_comm]
  linarith

private lemma list_map_sum_eq_sum_range (l : List ℕ) (f : ℕ → ℚ) :
    (l.map f).sum = ∑ i ∈ Finset.range l.length, f (l.getD i 0) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
    rw [ih, add_comm]
    rfl

private lemma bounds_from_recip_pairs {k q B r : ℕ} {D : ℕ → ℕ}
    (hr : 2 ≤ r) (hq_pos : 1 ≤ q) (hB_ge4 : 4 ≤ B)
    (hBq_nat : B * q = 2 * k)
    (hD0 : D 0 = 1) (hD1_ge3 : 3 ≤ D 1) (hD1_lt_B : D 1 < B)
    (hD_pos : ∀ idx < 2 * r, 0 < D idx)
    (hD_exp : ∀ i, 1 ≤ i → i < r → 3 * B ^ i < D (2 * i) ∧ 3 * B ^ i < D (2 * i + 1))
    (hsigma_k : (∑ d ∈ k.divisors, (d : ℚ)) =
      ((B : ℚ) - 1) * (q : ℚ) *
        ∑ i ∈ Finset.range r, ((1 : ℚ) / (D (2 * i) : ℚ) + (1 : ℚ) / (D (2 * i + 1) : ℚ))) :
    2 * k < ∑ d ∈ k.divisors, d ∧ 3 * (∑ d ∈ k.divisors, d) < 8 * k := by
  have hBq_eq : (B : ℚ) * (q : ℚ) = 2 * (k : ℚ) := by exact_mod_cast hBq_nat
  have hq_qpos : (0 : ℚ) < (q : ℚ) := by positivity
  have hBm1_pos : (0 : ℚ) < (B : ℚ) - 1 := by
    have : (4 : ℚ) ≤ (B : ℚ) := by exact_mod_cast hB_ge4
    linarith
  have hlower_q : 2 * (k : ℚ) < ∑ d ∈ k.divisors, (d : ℚ) := by
    rw [hsigma_k]
    have hsplit : ∑ i ∈ Finset.range r,
          ((1 : ℚ) / (D (2 * i) : ℚ) + (1 : ℚ) / (D (2 * i + 1) : ℚ)) =
        ((1 : ℚ) / (D 0 : ℚ) + (1 : ℚ) / (D 1 : ℚ)) +
        ((1 : ℚ) / (D 2 : ℚ) + (1 : ℚ) / (D 3 : ℚ)) +
        ∑ i ∈ (Finset.range r).filter (fun i => 2 ≤ i),
          ((1 : ℚ) / (D (2 * i) : ℚ) + (1 : ℚ) / (D (2 * i + 1) : ℚ)) := by
      have h01 : ({0, 1} : Finset ℕ) ⊆ Finset.range r := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]; omega
      rw [← Finset.sum_sdiff h01]
      have hsdiff : Finset.range r \ {0, 1} = (Finset.range r).filter (fun i => 2 ≤ i) := by
        ext x; simp; omega
      rw [hsdiff, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      ring
    have htail_nonneg : 0 ≤ ∑ i ∈ (Finset.range r).filter (fun i => 2 ≤ i),
        ((1 : ℚ) / (D (2 * i) : ℚ) + (1 : ℚ) / (D (2 * i + 1) : ℚ)) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    have hd2_pos : (0 : ℚ) < (1 : ℚ) / (D 2 : ℚ) := by
      have := hD_pos 2 (by omega); positivity
    have hd3_pos : (0 : ℚ) < (1 : ℚ) / (D 3 : ℚ) := by
      have := hD_pos 3 (by omega); positivity
    have hd1_ge : (1 : ℚ) / ((B : ℚ) - 1) ≤ (1 : ℚ) / (D 1 : ℚ) := by
      apply one_div_le_one_div_of_le
      · have : (3 : ℚ) ≤ (D 1 : ℚ) := by exact_mod_cast hD1_ge3
        linarith
      · have hle : D 1 ≤ B - 1 := by omega
        have hq' : (D 1 : ℚ) ≤ ((B - 1 : ℕ) : ℚ) := by exact_mod_cast hle
        rw [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one] at hq'
        exact hq'
    have hgt : (B : ℚ) / ((B : ℚ) - 1) <
        ∑ i ∈ Finset.range r, ((1 : ℚ) / (D (2 * i) : ℚ) + (1 : ℚ) / (D (2 * i + 1) : ℚ)) := by
      rw [hsplit]
      have h0q : (D 0 : ℚ) = 1 := by exact_mod_cast hD0
      have hcomb : (B : ℚ) / ((B : ℚ) - 1) = 1 + 1 / ((B : ℚ) - 1) := by
        field_simp [ne_of_gt hBm1_pos]; ring
      rw [h0q, div_one]
      linarith only [hcomb, hd1_ge, hd2_pos, hd3_pos, htail_nonneg]
    have hmul := mul_lt_mul_of_pos_left hgt (mul_pos hBm1_pos hq_qpos)
    have hsimp : ((B : ℚ) - 1) * (q : ℚ) * ((B : ℚ) / ((B : ℚ) - 1)) = 2 * (k : ℚ) := by
      rw [← hBq_eq]; field_simp [ne_of_gt hBm1_pos]
    linarith only [hmul, hsimp]
  have hupper_q : 3 * ∑ d ∈ k.divisors, (d : ℚ) < 8 * (k : ℚ) := by
    rw [hsigma_k]
    have hsplit : ∑ i ∈ Finset.range r,
          ((1 : ℚ) / (D (2 * i) : ℚ) + (1 : ℚ) / (D (2 * i + 1) : ℚ)) =
        ((1 : ℚ) / (D 0 : ℚ) + (1 : ℚ) / (D 1 : ℚ)) +
        ∑ j ∈ Finset.range (r - 1),
          ((1 : ℚ) / (D (2 * (j + 1)) : ℚ) + (1 : ℚ) / (D (2 * (j + 1) + 1) : ℚ)) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega]
      rw [Finset.sum_range_succ']
      ring
    rw [hsplit]
    have hhead : (1 : ℚ) / (D 0 : ℚ) + (1 : ℚ) / (D 1 : ℚ) ≤ 4 / 3 := by
      have h0q : (D 0 : ℚ) = 1 := by exact_mod_cast hD0
      have h1q : (3 : ℚ) ≤ (D 1 : ℚ) := by exact_mod_cast hD1_ge3
      have hinv : (1 : ℚ) / (D 1 : ℚ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) h1q
      rw [h0q, div_one]; linarith only [hinv]
    have htail_le : ∑ j ∈ Finset.range (r - 1),
          ((1 : ℚ) / (D (2 * (j + 1)) : ℚ) + (1 : ℚ) / (D (2 * (j + 1) + 1) : ℚ)) ≤
        (2 / 3 : ℚ) * ∑ j ∈ Finset.range (r - 1), (1 / (B : ℚ)) ^ (j + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro j hj
      rw [Finset.mem_range] at hj
      rcases hD_exp (j + 1) (by omega) (by omega) with ⟨hlo1, hlo2⟩
      have hpos3B : (0 : ℚ) < 3 * (B : ℚ) ^ (j + 1) := by positivity
      have hb1 : (1 : ℚ) / (D (2 * (j + 1)) : ℚ) ≤ 1 / (3 * (B : ℚ) ^ (j + 1)) :=
        one_div_le_one_div_of_le hpos3B (by exact_mod_cast le_of_lt hlo1)
      have hb2 : (1 : ℚ) / (D (2 * (j + 1) + 1) : ℚ) ≤ 1 / (3 * (B : ℚ) ^ (j + 1)) :=
        one_div_le_one_div_of_le hpos3B (by exact_mod_cast le_of_lt hlo2)
      have heq : (2 / 3 : ℚ) * (1 / (B : ℚ)) ^ (j + 1) =
          1 / (3 * (B : ℚ) ^ (j + 1)) + 1 / (3 * (B : ℚ) ^ (j + 1)) := by
        rw [one_div_pow]; ring
      linarith only [hb1, hb2, heq]
    have hgeom : ∑ j ∈ Finset.range (r - 1), (1 / (B : ℚ)) ^ (j + 1) < 1 / ((B : ℚ) - 1) :=
      geom_sum_lt (B : ℚ) (by exact_mod_cast le_trans (by decide : 2 ≤ 4) hB_ge4) (r - 1)
    have htot_lt : ((1 : ℚ) / (D 0 : ℚ) + (1 : ℚ) / (D 1 : ℚ)) +
        ∑ j ∈ Finset.range (r - 1),
          ((1 : ℚ) / (D (2 * (j + 1)) : ℚ) + (1 : ℚ) / (D (2 * (j + 1) + 1) : ℚ)) <
        4 / 3 + (2 / 3) * (1 / ((B : ℚ) - 1)) := by
      linarith only [hhead, htail_le, hgeom]
    have hmul := mul_lt_mul_of_pos_left htot_lt (by positivity : (0 : ℚ) < 3 * (((B : ℚ) - 1) * (q : ℚ)))
    have hsimp : 3 * (((B : ℚ) - 1) * (q : ℚ)) * (4 / 3 + (2 / 3) * (1 / ((B : ℚ) - 1))) =
        8 * (k : ℚ) - 2 * (q : ℚ) := by
      rw [show 8 * (k : ℚ) = 4 * (2 * (k : ℚ)) by ring, ← hBq_eq]
      field_simp [ne_of_gt hBm1_pos]
      ring
    linarith only [hmul, hsimp, hq_qpos]
  rw [← Nat.cast_sum] at hlower_q hupper_q
  exact ⟨by exact_mod_cast hlower_q, by exact_mod_cast hupper_q⟩

/-! ### Part 5: Main Theorem -/

theorem main_proof :
    ∀ k : ℕ, 1 ≤ k → IsTargetWidthPattern (srsWidthPattern k) →
      2 * k < ∑ d ∈ k.divisors, d ∧ 3 * (∑ d ∈ k.divisors, d) < 8 * k := by
  intro k hk hpat_ex
  rcases hpat_ex with ⟨r, hr, hpat⟩
  rcases srsPositions_len_and_parity hr hpat with ⟨hPlen, hPpar⟩
  rcases exists_two_pow_mul_odd k hk with ⟨m, q, hq_odd, hk_eq⟩
  have hq_pos : 1 ≤ q := by rcases hq_odd with ⟨t, rfl⟩; omega
  set P := srsPositions k
  set B := 2 ^ (m + 1)
  have hPpw : P.Pairwise (· < ·) := srsPositions_pairwise_lt k
  set oddL := P.filter (fun j => decide (j % 2 = 1))
  set evenRaw := P.filter (fun j => decide (j % 2 = 0))
  set evenL := evenRaw.map (fun j => j / B)
  have hB_pos : 2 ≤ B := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    dsimp only [B]; rw [pow_succ']; omega
  -- Extract block structure of oddL and evenRaw
  have hblocks := filter_parity_blocks P r hPlen hPpar
  dsimp only at hblocks
  rcases hblocks with ⟨hsum_len, hev_len, hodd_blk, hev_blk⟩
  have hevenL_len : evenL.length = evenRaw.length := by simp [evenL]
  have hevenL_2r : evenL.length = 2 * (r / 2) := by rw [hevenL_len]; exact hev_len
  have hsum_len' : oddL.length + evenRaw.length = 2 * r := hsum_len
  have hev_len' : evenRaw.length = 2 * (r / 2) := hev_len
  have hoddL_len_even : oddL.length = 2 * (r - r / 2) := by omega
  have hevenL_ge2 : 2 ≤ evenL.length := by omega
  have hoddL_ge2 : 2 ≤ oddL.length := by omega
  -- Membership characterizations for oddL and evenL
  have hoddL_mem : ∀ x, x ∈ oddL ↔ x ∣ q ∧ x * (x + 1) ≤ B * q := by
    intro x
    simp only [oddL, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hxP, hxodd⟩
      exact (mem_srsPositions_odd hq_odd hk_eq hxodd).mp hxP
    · rintro ⟨hdvd, hle⟩
      have hxodd : x % 2 = 1 := by
        rcases hdvd with ⟨t, ht⟩
        rcases hq_odd with ⟨u, hu⟩
        by_contra h
        have h2 : x % 2 = 0 := by omega
        have : (x * t) % 2 = 0 := by rw [Nat.mul_mod, h2, zero_mul, Nat.zero_mod]
        omega
      exact ⟨(mem_srsPositions_odd hq_odd hk_eq hxodd).mpr ⟨hdvd, hle⟩, hxodd⟩
  have hevenRaw_eq : ∀ y ∈ evenRaw, ∃ d, d ∣ q ∧ y = B * d ∧ y * (y + 1) ≤ B * q := by
    intro y hy
    simp only [evenRaw, List.mem_filter, decide_eq_true_eq] at hy
    exact (mem_srsPositions_even hq_odd hk_eq hy.2).mp hy.1
  have hevenL_mem : ∀ d, d ∈ evenL ↔ d ∣ q ∧ (B * d) * (B * d + 1) ≤ B * q := by
    intro d
    simp only [evenL, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases hevenRaw_eq y hy with ⟨d', hd', rfl, hle⟩
      have hdiv : B * d' / B = d' := Nat.mul_div_right d' (by omega)
      rw [hdiv]
      exact ⟨hd', hle⟩
    · rintro ⟨hdvd, hle⟩
      have hBeven : (B * d) % 2 = 0 := by
        have : B % 2 = 0 := by dsimp only [B]; rw [pow_succ']; omega
        rw [Nat.mul_mod, this, zero_mul, Nat.zero_mod]
      refine ⟨B * d, ?_, Nat.mul_div_right d (by omega)⟩
      simp only [evenRaw, List.mem_filter, decide_eq_true_eq]
      exact ⟨(mem_srsPositions_even hq_odd hk_eq hBeven).mpr ⟨d, hdvd, rfl, hle⟩, hBeven⟩
  have hevenRaw_get : ∀ (i : ℕ) (hi : i < evenL.length),
      evenRaw[i]'(by omega) = B * evenL[i]'hi := by
    intro i hi
    have hmem : evenRaw[i]'(by omega) ∈ evenRaw := List.getElem_mem _
    rcases hevenRaw_eq _ hmem with ⟨d, _, hd_eq, _⟩
    have hget : evenL[i]'hi = evenRaw[i]'(by omega) / B := List.getElem_map _
    rw [hget, hd_eq, Nat.mul_div_right d (by omega)]
  -- Pairwise strictly increasing for oddL and evenL
  have hoddL_pw : oddL.Pairwise (· < ·) := List.Pairwise.filter _ hPpw
  have hevenRaw_pw : evenRaw.Pairwise (· < ·) := List.Pairwise.filter _ hPpw
  have hevenL_pw : evenL.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    have hlt := pairwise_lt_getElem_lt hevenRaw_pw (by omega) (by omega) hab
    rw [hevenRaw_get a ha, hevenRaw_get b hb] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  -- evenL is a prefix of oddL
  have heven_prefix : ∀ (i : ℕ) (hi : i < evenL.length),
      ∃ hi' : i < oddL.length, evenL[i]'hi = oddL[i]'hi' := by
    apply pairwise_lt_prefix_of_downward hevenL_pw hoddL_pw
    · intro d hd
      rcases (hevenL_mem d).mp hd with ⟨hdvd, hle⟩
      refine (hoddL_mem d).mpr ⟨hdvd, ?_⟩
      have hBd : d ≤ B * d := Nat.le_mul_of_pos_left d (by omega)
      exact le_trans (Nat.mul_le_mul hBd (by omega)) hle
    · intro x hx y hy hxy
      rcases (hoddL_mem x).mp hx with ⟨hdvd, _⟩
      rcases (hevenL_mem y).mp hy with ⟨_, hle⟩
      refine (hevenL_mem x).mpr ⟨hdvd, ?_⟩
      have h1 : B * x ≤ B * y := Nat.mul_le_mul_left B hxy
      exact le_trans (Nat.mul_le_mul h1 (by omega)) hle
  -- Check oddL[0] = 1, 3 <= oddL[1] < B, and hence 4 <= B
  have h1_mem_odd : 1 ∈ oddL := (hoddL_mem 1).mpr ⟨one_dvd q, by nlinarith only [hB_pos, hq_pos]⟩
  have hoddL_0 : oddL[0]'(by omega) = 1 := by
    by_contra hne
    have hge2 : 1 < oddL[0]'(by omega) := by
      have h0mem : oddL[0]'(by omega) ∈ oddL := List.getElem_mem _
      have hdvd := ((hoddL_mem _).mp h0mem).1
      have hpos : 1 ≤ oddL[0]'(by omega) := Nat.pos_of_dvd_of_pos hdvd (by omega)
      omega
    rcases List.getElem_of_mem h1_mem_odd with ⟨idx, hidx, hval⟩
    cases idx with
    | zero => omega
    | succ j =>
      have hlt := pairwise_lt_getElem_lt hoddL_pw (i := 0) (j := j + 1) (by omega) hidx (by omega)
      omega
  have hevenL_0 : evenL[0]'(by omega) = 1 := by
    rcases heven_prefix 0 (by omega) with ⟨_, h⟩
    rw [h, hoddL_0]
  have hoddL_1_lt_B : oddL[1]'(by omega) < B := by
    rcases hodd_blk 0 (by omega) with ⟨_, h1, _, e1⟩
    rcases hev_blk 0 (by omega) with ⟨h2, _, e2, _⟩
    have hlt := pairwise_lt_getElem_lt hPpw h1 h2 (by omega)
    rw [← e1, ← e2] at hlt
    have hev0 := hevenRaw_get 0 (by omega)
    rw [hevenL_0, mul_one] at hev0
    simpa [oddL, evenRaw, hev0] using hlt
  have hoddL_1_ge3 : 3 ≤ oddL[1]'(by omega) := by
    have hgt := pairwise_lt_getElem_lt hoddL_pw (i := 0) (j := 1) (by omega) (by omega) (by decide)
    rw [hoddL_0] at hgt
    have hmem : oddL[1]'(by omega) ∈ oddL := List.getElem_mem _
    have hodd1 : oddL[1]'(by omega) % 2 = 1 := by
      simp only [oddL, List.mem_filter, decide_eq_true_eq] at hmem; exact hmem.2
    omega
  have hB_ge4 : 4 ≤ B := by omega
  -- Assemble allDivs = oddL ++ (evenL.reverse.map (q / ·))
  set upperL := evenL.reverse.map (fun e => q / e)
  set allDivs := oddL ++ upperL
  have hupper_len : upperL.length = evenL.length := by simp [upperL]
  have hall_len : allDivs.length = 2 * r := by
    simp [allDivs, hupper_len, hevenL_len]; omega
  have hupper_pw : upperL.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    have ha' : a < evenL.length := by omega
    have hb' : b < evenL.length := by omega
    simp only [upperL, List.getElem_map, List.getElem_reverse]
    have hlt := pairwise_lt_getElem_lt hevenL_pw
      (i := evenL.length - 1 - b) (j := evenL.length - 1 - a) (by omega) (by omega) (by omega)
    have hda : evenL[evenL.length - 1 - a]'(by omega) ∣ q :=
      ((hevenL_mem _).mp (List.getElem_mem _)).1
    have hdb : evenL[evenL.length - 1 - b]'(by omega) ∣ q :=
      ((hevenL_mem _).mp (List.getElem_mem _)).1
    have ha_mul := Nat.mul_div_cancel' hda
    have hb_mul := Nat.mul_div_cancel' hdb
    have hpos : 0 < q / evenL[evenL.length - 1 - a]'(by omega) :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hda) (Nat.pos_of_dvd_of_pos hda (by omega))
    nlinarith only [hlt, ha_mul, hb_mul, hpos]
  have hcross_lt : ∀ d ∈ oddL, ∀ u ∈ upperL, d < u := by
    intro d hd u hu
    rcases (hoddL_mem d).mp hd with ⟨hd_dvd, hdle⟩
    simp only [upperL, List.mem_map, List.mem_reverse] at hu
    rcases hu with ⟨e, he, rfl⟩
    rcases (hevenL_mem e).mp he with ⟨he_dvd, hele⟩
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos he_dvd (by omega)
    have hd_sq : d * d < B * q := by nlinarith only [hdle, hd_pos]
    have he_sq : B * (e * e) < q := by nlinarith only [hele, he_pos, hB_pos]
    have hprod_sq : (d * e) * (d * e) < q * q := by
      have h1 : B * ((d * e) * (d * e)) = (d * d) * (B * (e * e)) := by ring
      have h2 : (d * d) * (B * (e * e)) < (B * q) * q :=
        Nat.mul_lt_mul_of_lt_of_lt hd_sq he_sq
      have h3 : B * ((d * e) * (d * e)) < B * (q * q) := by
        calc B * ((d * e) * (d * e)) = (d * d) * (B * (e * e)) := h1
          _ < (B * q) * q := h2
          _ = B * (q * q) := by ring
      exact Nat.lt_of_mul_lt_mul_left h3
    have hde_lt : d * e < q := by nlinarith only [hprod_sq]
    have hmul := Nat.mul_div_cancel' he_dvd
    nlinarith only [hde_lt, hmul, he_pos]
  have hall_pw : allDivs.Pairwise (· < ·) := by
    rw [List.pairwise_append]
    exact ⟨hoddL_pw, hupper_pw, hcross_lt⟩
  have hall_mem : ∀ d, d ∈ allDivs ↔ d ∣ q := by
    intro d
    simp only [allDivs, List.mem_append]
    constructor
    · rintro (hd | hd)
      · exact ((hoddL_mem d).mp hd).1
      · simp only [upperL, List.mem_map, List.mem_reverse] at hd
        rcases hd with ⟨e, he, rfl⟩
        exact Nat.div_dvd_of_dvd ((hevenL_mem e).mp he).1
    · intro hdvd
      set e := q / d
      have hde : d * e = q := Nat.mul_div_cancel' hdvd
      have hd_odd : d % 2 = 1 := by
        rcases hq_odd with ⟨u, hu⟩
        by_contra h
        have h2 : d % 2 = 0 := by omega
        have : (d * e) % 2 = 0 := by rw [Nat.mul_mod, h2, zero_mul, Nat.zero_mod]
        omega
      have hBe_even : (B * e) % 2 = 0 := by
        have : B % 2 = 0 := by dsimp only [B]; rw [pow_succ']; omega
        rw [Nat.mul_mod, this, zero_mul, Nat.zero_mod]
      by_cases hcmp : d < B * e
      · left
        refine (hoddL_mem d).mpr ⟨hdvd, ?_⟩
        have h1 : d + 1 ≤ B * e := by omega
        calc d * (d + 1) ≤ d * (B * e) := Nat.mul_le_mul_left d h1
          _ = B * (d * e) := by ring
          _ = B * q := by rw [hde]
      · right
        have hlt : B * e < d := by omega
        have h1 : B * e + 1 ≤ d := by omega
        have he_dvd : e ∣ q := ⟨d, by rw [mul_comm, hde]⟩
        have he_mem : e ∈ evenL := by
          refine (hevenL_mem e).mpr ⟨he_dvd, ?_⟩
          calc (B * e) * (B * e + 1) ≤ (B * e) * d := Nat.mul_le_mul_left (B * e) h1
            _ = B * (d * e) := by ring
            _ = B * q := by rw [hde]
        simp only [upperL, List.mem_map, List.mem_reverse]
        exact ⟨e, he_mem, Nat.div_div_self hdvd (by omega)⟩
  -- Gap inside oddL: B * oddL[2*t + 1] < oddL[2*t + 2]
  have hodd_gap : ∀ (t : ℕ) (ht : 2 * t + 2 < oddL.length),
      B * oddL[2 * t + 1]'(by omega) < oddL[2 * t + 2]'ht := by
    intro t ht
    have ht_ev : 2 * t + 1 < evenL.length := by omega
    rcases heven_prefix (2 * t + 1) ht_ev with ⟨_, hpref⟩
    rcases hev_blk t (by omega) with ⟨_, h3, _, e3⟩
    rcases hodd_blk (t + 1) (by omega) with ⟨h4, _, e4, _⟩
    have hlt := pairwise_lt_getElem_lt hPpw h3 h4 (by omega)
    have h4eq : P[4 * (t + 1)]'h4 = oddL[2 * t + 2]'ht := by
      simpa [oddL, show 2 * (t + 1) = 2 * t + 2 by omega] using e4.symm
    have h3eq : P[4 * t + 3]'h3 = B * oddL[2 * t + 1]'(by omega) := by
      have he3' : evenRaw[2 * t + 1]'(by omega) = P[4 * t + 3]'h3 := e3
      rw [← he3', hevenRaw_get (2 * t + 1) ht_ev, hpref]
    rw [← h3eq, ← h4eq]
    exact hlt
  -- Full gap in allDivs: B * allDivs[2*i + 1] < allDivs[2*i + 2] for all i < r - 1
  have hall_gap : ∀ (i : ℕ) (hi : i < r - 1),
      B * allDivs[2 * i + 1]'(by omega) < allDivs[2 * i + 2]'(by omega) := by
    intro i hi
    by_cases h1 : 2 * i + 2 < oddL.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
      exact hodd_gap i h1
    · by_cases h2 : 2 * i + 1 < oddL.length
      · -- Boundary case: 2*i + 1 = oddL.length - 1, 2*i + 2 = oddL.length
        rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
        simp only [show 2 * i + 2 - oddL.length = 0 by omega, upperL, List.getElem_map,
          List.getElem_reverse, Nat.sub_zero]
        by_cases hrev : r % 2 = 0
        · -- r = 2*s even: oddL.length = evenL.length = 2*s
          set idx := evenL.length - 1
          have hidx_lt : idx < evenL.length := by omega
          rcases heven_prefix idx hidx_lt with ⟨_, hpref⟩
          have hsame : oddL[2 * i + 1]'h2 = evenL[idx]'hidx_lt := by
            rw [hpref]; congr 1; omega
          rw [hsame]
          have hmem := (hevenL_mem _).mp (List.getElem_mem (h := hidx_lt))
          have hmul := Nat.mul_div_cancel' hmem.1
          have he_pos : 1 ≤ evenL[idx]'hidx_lt := Nat.pos_of_dvd_of_pos hmem.1 (by omega)
          change B * evenL[idx]'hidx_lt < q / evenL[idx]'hidx_lt
          have hBq_f : B * q = (B * evenL[idx]'hidx_lt) * (q / evenL[idx]'hidx_lt) := by
            calc B * q = B * (evenL[idx]'hidx_lt * (q / evenL[idx]'hidx_lt)) := by rw [hmul]
              _ = (B * evenL[idx]'hidx_lt) * (q / evenL[idx]'hidx_lt) := by ring
          have hle_div := Nat.le_of_mul_le_mul_left (hBq_f ▸ hmem.2) (by nlinarith only [he_pos, hB_pos])
          omega
        · -- r = 2*s + 1 odd: oddL.length = 2*s + 2, evenL.length = 2*s
          set s := r / 2
          have hsym := pairwise_lt_divisor_sym hq_pos hall_pw hall_mem (2 * s) (by omega)
          have hsym_idx : allDivs.length - 1 - 2 * s = 2 * s + 1 := by omega
          have hsym' : oddL[2 * s]'(by omega) * oddL[2 * s + 1]'(by omega) = q := by
            have h1' : allDivs[2 * s]'(by omega) = oddL[2 * s]'(by omega) :=
              List.getElem_append_left (by omega)
            have h2' : allDivs[allDivs.length - 1 - 2 * s]'(by omega) = oddL[2 * s + 1]'(by omega) := by
              have h2a : allDivs[2 * s + 1]'(by omega) = oddL[2 * s + 1]'(by omega) :=
                List.getElem_append_left (as := oddL) (bs := upperL) (by omega)
              simpa [hsym_idx] using h2a
            rw [← h1', ← h2']; exact hsym
          have hgap_prev := hodd_gap (s - 1) (by omega)
          have hidx1 : 2 * (s - 1) + 1 = evenL.length - 1 := by omega
          have hidx2 : 2 * (s - 1) + 2 = 2 * s := by omega
          rcases heven_prefix (evenL.length - 1) (by omega) with ⟨_, hpref⟩
          have hgap_prev' : B * evenL[evenL.length - 1]'(by omega) < oddL[2 * s]'(by omega) := by
            rw [hpref]
            simpa [hidx1, hidx2] using hgap_prev
          have hdvd := ((hevenL_mem _).mp (List.getElem_mem (h := (by omega : evenL.length - 1 < evenL.length)))).1
          have hmul := Nat.mul_div_cancel' hdvd
          have hpos_b : 1 ≤ oddL[2 * s + 1]'(by omega) :=
            Nat.pos_of_dvd_of_pos ((hoddL_mem _).mp (List.getElem_mem _)).1 (by omega)
          have hget_eq : oddL[2 * i + 1]'h2 = oddL[2 * s + 1]'(by omega) := by
            congr 1; omega
          rw [hget_eq]
          nlinarith only [hsym', hgap_prev', hmul, hpos_b]
      · -- Both indices in upperL!
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp only [upperL, List.getElem_map, List.getElem_reverse]
        set u := r - 2 - i
        have hu_lt : 2 * u + 2 < evenL.length := by omega
        have hidx_a : evenL.length - 1 - (2 * i + 1 - oddL.length) = 2 * u + 2 := by omega
        have hidx_b : evenL.length - 1 - (2 * i + 2 - oddL.length) = 2 * u + 1 := by omega
        rcases heven_prefix (2 * u + 1) (by omega) with ⟨_, hp1⟩
        rcases heven_prefix (2 * u + 2) hu_lt with ⟨h2_odd, hp2⟩
        have hgap_u := hodd_gap u h2_odd
        rw [← hp1, ← hp2] at hgap_u
        have hda := ((hevenL_mem _).mp (List.getElem_mem (h := (by omega : evenL.length - 1 - (2 * i + 1 - oddL.length) < evenL.length)))).1
        have hdb := ((hevenL_mem _).mp (List.getElem_mem (h := (by omega : evenL.length - 1 - (2 * i + 2 - oddL.length) < evenL.length)))).1
        have hma := Nat.mul_div_cancel' hda
        have hmb := Nat.mul_div_cancel' hdb
        have hgap_u' : B * evenL[evenL.length - 1 - (2 * i + 2 - oddL.length)]'(by omega) <
            evenL[evenL.length - 1 - (2 * i + 1 - oddL.length)]'(by omega) := by
          simpa [hidx_a, hidx_b] using hgap_u
        have hpos_a : 1 ≤ q / evenL[evenL.length - 1 - (2 * i + 1 - oddL.length)]'(by omega) :=
          Nat.div_pos (Nat.le_of_dvd (by omega) hda) (Nat.pos_of_dvd_of_pos hda (by omega))
        nlinarith only [hgap_u', hma, hmb, hpos_a]
  -- Define total accessor D idx := allDivs.getD idx 0
  set D : ℕ → ℕ := fun idx => allDivs.getD idx 0
  have hD_eq : ∀ (idx : ℕ) (hidx : idx < 2 * r), D idx = allDivs[idx]'(by omega) := by
    intro idx hidx
    dsimp only [D]
    exact List.getD_eq_getElem allDivs 0 (by omega)
  have hD0 : D 0 = 1 := by rw [hD_eq 0 (by omega), List.getElem_append_left (by omega)]; exact hoddL_0
  have hD1_ge3 : 3 ≤ D 1 := by rw [hD_eq 1 (by omega), List.getElem_append_left (by omega)]; exact hoddL_1_ge3
  have hD1_lt_B : D 1 < B := by rw [hD_eq 1 (by omega), List.getElem_append_left (by omega)]; exact hoddL_1_lt_B
  have hD_pos : ∀ idx < 2 * r, 0 < D idx := by
    intro idx hidx
    rw [hD_eq idx hidx]
    exact Nat.pos_of_dvd_of_pos ((hall_mem _).mp (List.getElem_mem _)) (by omega)
  have hD_exp : ∀ i, 1 ≤ i → i < r → 3 * B ^ i < D (2 * i) ∧ 3 * B ^ i < D (2 * i + 1) := by
    intro i hi hir
    induction i with
    | zero => omega
    | succ j ih =>
      by_cases hj0 : j = 0
      · subst hj0
        have hg := hall_gap 0 (by omega)
        have hlt2 := pairwise_lt_getElem_lt hall_pw (i := 2) (j := 3) (by omega) (by omega) (by decide)
        rw [← hD_eq 1 (by omega), ← hD_eq 2 (by omega)] at hg
        rw [← hD_eq 2 (by omega), ← hD_eq 3 (by omega)] at hlt2
        have h1 : 3 * B ^ 1 < D 2 := by rw [pow_one]; nlinarith only [hg, hD1_ge3, hB_pos]
        exact ⟨by simpa using h1, by
          have : 3 * B ^ 1 < D 3 := lt_trans h1 hlt2
          simpa using this⟩
      · rcases ih (by omega) (by omega) with ⟨_, hj_odd⟩
        have hg := hall_gap j (by omega)
        have hlt2 := pairwise_lt_getElem_lt hall_pw
          (i := 2 * (j + 1)) (j := 2 * (j + 1) + 1) (by omega) (by omega) (by omega)
        rw [← hD_eq (2 * j + 1) (by omega), ← hD_eq (2 * j + 2) (by omega)] at hg
        rw [← hD_eq (2 * (j + 1)) (by omega), ← hD_eq (2 * (j + 1) + 1) (by omega)] at hlt2
        have h1 : 3 * B ^ (j + 1) < D (2 * (j + 1)) := by
          have hpow : 3 * B ^ (j + 1) = B * (3 * B ^ j) := by rw [pow_succ']; ring
          rw [hpow, show 2 * (j + 1) = 2 * j + 2 by omega]
          exact lt_trans (Nat.mul_lt_mul_of_pos_left hj_odd (by omega)) hg
        exact ⟨h1, by omega⟩
  -- Express sum of reciprocals over q.divisors as sum over i in range r of pairs
  have hall_nodup : allDivs.Nodup := hall_pw.imp (fun h => ne_of_lt h)
  have hfin_eq : allDivs.toFinset = q.divisors := by
    ext d
    simp [hall_mem, Nat.mem_divisors, show q ≠ 0 by omega]
  have hsum_recip : ∑ d ∈ q.divisors, (1 : ℚ) / (d : ℚ) =
      ∑ i ∈ Finset.range r, ((1 : ℚ) / (D (2 * i) : ℚ) + (1 : ℚ) / (D (2 * i + 1) : ℚ)) := by
    rw [← hfin_eq, List.sum_toFinset _ hall_nodup]
    rw [list_map_sum_eq_sum_range, hall_len]
    have hpair : ∀ n,
        ∑ idx ∈ Finset.range (2 * n), (1 : ℚ) / (D idx : ℚ) =
        ∑ i ∈ Finset.range n, ((1 : ℚ) / (D (2 * i) : ℚ) + (1 : ℚ) / (D (2 * i + 1) : ℚ)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]
    exact hpair r
  -- Relation between sigma(k) and sum of reciprocals of q.divisors
  have hsigma_k : (∑ d ∈ k.divisors, (d : ℚ)) =
      ((B : ℚ) - 1) * (q : ℚ) * ∑ d ∈ q.divisors, (1 : ℚ) / (d : ℚ) := by
    have h1 : (∑ d ∈ k.divisors, d) = (B - 1) * ∑ d ∈ q.divisors, d := by
      rw [hk_eq]
      exact sigma_two_pow_mul_odd m q hq_odd
    have hq_nat : (∑ d ∈ k.divisors, (d : ℚ)) = ((B - 1 : ℕ) : ℚ) * ∑ d ∈ q.divisors, (d : ℚ) := by
      rw [← Nat.cast_sum, ← Nat.cast_sum]
      exact_mod_cast h1
    rw [hq_nat, Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one, sum_divisors_eq_mul_recip q hq_pos]
    ring
  have hBq_nat : B * q = 2 * k := by rw [hk_eq]; dsimp only [B]; rw [pow_succ']; ring
  rw [hsum_recip] at hsigma_k
  exact bounds_from_recip_pairs hr hq_pos hB_ge4 hBq_nat hD0 hD1_ge3 hD1_lt_B hD_pos hD_exp hsigma_k

end OMA.A392096Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a392096.main :=
  OMA.A392096Proof.main_proof
