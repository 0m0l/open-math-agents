import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
The last prime power can be handled by interval addition of divisor sums.
The shorter prime-power prefixes are checked by bounds on size and abundancy.
The use of divisor subset-sum intervals and bitsets follows the merged proof
of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1`.
-/

namespace OMA.OddWeirdThreeFiveSeven

open Finset

private abbrev Factors := List (ℕ × ℕ)

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

private def number (fs : Factors) : ℕ := (fs.map fun (p, e) => p ^ e).prod

private def sigma (fs : Factors) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

private def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | k + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeDivisors k xs (y :: ys)
    else y :: mergeDivisors k (x :: xs) ys

private def divisorLayers (p : ℕ) (ds : List ℕ) : ℕ → List ℕ
  | 0 => ds
  | e + 1 =>
    let xs := divisorLayers p ds e
    let ys := ds.map (p ^ (e + 1) * ·)
    mergeDivisors (xs.length + ys.length) xs ys

private def divisorList : Factors → List ℕ
  | [] => [1]
  | (p, e) :: fs => divisorLayers p (divisorList fs) e

private def subsetBits : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let bits := subsetBits ds
    bits ||| (bits <<< d)

private def increasing : List ℕ → Bool
  | a :: (b :: ds) => decide (a < b) && increasing (b :: ds)
  | _ => true

private def extendInterval (a : ℕ) : ℕ → List ℕ → ℕ
  | b, [] => b
  | b, d :: ds => if a + d ≤ b + 1 then extendInterval a (b + d) ds else b

private def centralOk (fs : Factors) (m s : ℕ) : Bool :=
  let ds := (divisorList fs).filter (· < m)
  let seed := ds.takeWhile (· ≤ 75)
  let rest := ds.dropWhile (· ≤ 75)
  let bits := subsetBits seed >>> 18
  let width := (bits ^^^ (bits + 1)).log2
  let mask := (2 ^ width : ℕ) - 1
  let hi := extendInterval 18 (17 + width) rest
  decide (0 < width) && decide ((bits &&& mask) = mask) &&
    decide ((s - m) / 2 ≤ hi) && increasing ds

private abbrev cutoff : ℕ := 10 ^ 21

private def upperNum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => p * upperNum (p + 2) r

private def upperDen (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => (p - 1) * upperDen (p + 2) r

private def possible (m s p r : ℕ) : Bool :=
  decide (m * p ^ r < cutoff) && decide (s < 2 * m) &&
    decide (2 * m * upperDen p r < s * upperNum p r)

private def allPositive (max : ℕ) (f : ℕ → Bool) : Bool := (List.range' 1 max).all f

private def allOdd (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  (List.range' lo ((hi + 2 - lo) / 2) 2).all f

private def mightBePrime (q : ℕ) : Bool := decide (q.minFac = q)

private def smallAtOne (s d lo x : ℕ) : Bool :=
  let q := (s - x) / d
  decide (q < lo) || decide ((s - x) % d ≠ 0) || !mightBePrime q

private def smallAtHigher (m s d lo : ℕ) : Bool :=
  let q := 2 * m / d
  let rem := 2 * m % d
  decide (q < lo) || decide (rem = 0) || decide (cutoff ≤ m * q ^ 2) ||
    decide (d + 14 < rem * (q + 1)) || !mightBePrime q ||
    allPositive (Nat.log q ((cutoff - 1) / m)) (fun e =>
      let x := s * powerSum q e - 2 * (m * q ^ e)
      decide (x ≠ 2 ∧ x ≠ 14))

private def smallExcessOk (m s lo : ℕ) : Bool :=
  let d := 2 * m - s
  decide (s % 3 = 0) || (smallAtOne s d lo 2 && smallAtOne s d lo 14 &&
    smallAtHigher m s d lo)

private def liftOk (m s q : ℕ) : Bool :=
  let t := s - m
  decide (18 * q + 35 ≤ t ∧ m + 36 ≤ t + q * (t - 36) + 1)

private def checkFive (fs : Factors) (c4 : Bool) (m s q e : ℕ) : Bool :=
  let m' := m * q ^ e
  let s' := s * powerSum q e
  if possible m' s' (q + 2) 1 then
    (c4 || centralOk (fs ++ [(q, e)]) m' s') && smallExcessOk m' s' (q + 2)
  else true

private def liftThroughout (m s lo hi : ℕ) : Bool :=
  let t := s - m
  decide (18 * hi + 35 ≤ t ∧ m + 36 ≤ t + lo * (t - 36) + 1)

private def checkFifths (fs : Factors) (m s lo hi : ℕ) (c4 : Bool) : Bool :=
  allOdd lo hi fun q =>
    if possible m s q 2 && mightBePrime q then
      let cap := Nat.log q ((cutoff - 1) / (m * (q + 2)))
      if c4 && liftOk m s q then allPositive cap (checkFive fs true m s q)
      else allPositive cap (checkFive fs false m s q)
    else true

private def centralFourCandidate (a b p : ℕ) : Bool :=
  decide (2 ≤ a ∨ (2 ≤ b ∧ p < 103) ∨ p ≤ 23)

private def checkFour (fs : Factors) (a b m s p : ℕ) : Bool :=
  if possible m s (p + 2) 2 then
    let hi := (4 * m - 1) / (2 * m - s)
    if centralFourCandidate a b p then
      if decide (s % 3 = 0) && liftThroughout m s (p + 2) hi then true
      else checkFifths fs m s (p + 2) hi true
    else checkFifths fs m s (p + 2) hi false
  else true

private def checkThree (a b : ℕ) : Bool :=
  let fs := [(3, 1), (5, a), (7, b)]
  let m := number fs
  let s := sigma fs
  if possible m s 11 3 then
    allOdd 11 103 fun p =>
      if possible m s p 3 && mightBePrime p then
        allPositive (Nat.log p ((cutoff - 1) / (m * (p + 2) ^ 2))) (fun e =>
          checkFour (fs ++ [(p, e)]) a b (m * p ^ e) (s * powerSum p e) p)
      else true
  else true

private def sumDiv (m : ℕ) : ℕ := ∑ d ∈ m.divisors, d

private def properSum (m : ℕ) : ℕ := ∑ d ∈ m.properDivisors, d

private theorem sumDiv_eq (m : ℕ) : sumDiv m = properSum m + m :=
  Nat.sum_divisors_eq_sum_properDivisors_add_self

private theorem number_append (xs ys : Factors) :
    number (xs ++ ys) = number xs * number ys := by
  simp [number]

private theorem sigma_append (xs ys : Factors) :
    sigma (xs ++ ys) = sigma xs * sigma ys := by
  simp [sigma]

private theorem number_cons (p e : ℕ) (fs : Factors) :
    number ((p, e) :: fs) = p ^ e * number fs := rfl

private theorem sigma_cons (p e : ℕ) (fs : Factors) :
    sigma ((p, e) :: fs) = powerSum p e * sigma fs := rfl

private theorem powerSum_succ (p e : ℕ) :
    powerSum p (e + 1) = p * powerSum p e + 1 := by
  induction e with
  | zero => simp [powerSum, Nat.add_comm]
  | succ e ih =>
    calc
      powerSum p (e + 1 + 1) = powerSum p (e + 1) + p ^ (e + 1 + 1) := rfl
      _ = p * powerSum p e + 1 + p ^ (e + 1 + 1) := by rw [ih]
      _ = p * (powerSum p e + p ^ (e + 1)) + 1 := by rw [pow_succ]; ring
      _ = p * powerSum p (e + 1) + 1 := rfl

private theorem powerSum_eq (p e : ℕ) :
    powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

private theorem sumDiv_mul_pow {m q : ℕ} (hq : q.Prime) (hnq : ¬ q ∣ m) (e : ℕ) :
    sumDiv (m * q ^ e) = sumDiv m * powerSum q e := by
  unfold sumDiv
  rw [((hq.coprime_iff_not_dvd.mpr hnq).symm.pow_right e).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hq, powerSum_eq]

private theorem mem_of_mem_merge {fuel d : ℕ} {xs ys : List ℕ}
    (h : d ∈ mergeDivisors fuel xs ys) : d ∈ xs ∨ d ∈ ys := by
  induction fuel generalizing xs ys with
  | zero => simp [mergeDivisors] at h
  | succ k ih =>
    cases xs with
    | nil => exact Or.inr h
    | cons x xs =>
      cases ys with
      | nil => exact Or.inl h
      | cons y ys =>
        simp only [mergeDivisors] at h
        split at h
        · rcases List.mem_cons.mp h with rfl | hd
          · exact Or.inl (by simp)
          · exact (ih hd).imp (List.mem_cons_of_mem _) id
        · rcases List.mem_cons.mp h with rfl | hd
          · exact Or.inr (by simp)
          · exact (ih hd).imp id (List.mem_cons_of_mem _)

private theorem mem_divisorLayers {p e d : ℕ} {ds : List ℕ} (h : d ∈ divisorLayers p ds e) :
    ∃ i ≤ e, ∃ v ∈ ds, d = p ^ i * v := by
  induction e with
  | zero => exact ⟨0, le_rfl, d, h, by simp⟩
  | succ e ih =>
    rcases mem_of_mem_merge h with hl | hr
    · obtain ⟨i, hi, v, hv, heq⟩ := ih hl
      exact ⟨i, hi.trans (Nat.le_succ _), v, hv, heq⟩
    · obtain ⟨v, hv, heq⟩ := List.mem_map.mp hr
      exact ⟨e + 1, le_rfl, v, hv, heq.symm⟩

private theorem dvd_of_mem_divisorList {fs : Factors} {d : ℕ}
    (hd : d ∈ divisorList fs) : d ∣ number fs := by
  induction fs generalizing d with
  | nil => simpa [divisorList, number] using hd
  | cons f fs ih =>
    rcases f with ⟨p, e⟩
    obtain ⟨i, hi, v, hv, rfl⟩ := mem_divisorLayers hd
    exact Nat.mul_dvd_mul (pow_dvd_pow p hi) (ih hv)

private def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

private def Central (m : ℕ) : Prop := Covered m.properDivisors 18 (properSum m - 18)

private theorem covered_mono {D E : Finset ℕ} {a b : ℕ} (h : Covered D a b)
    (hsub : D ⊆ E) : Covered E a b := by
  intro x hx hxb
  obtain ⟨S, hS, hsum⟩ := h x hx hxb
  exact ⟨S, hS.trans hsub, hsum⟩

private theorem covered_insert {D : Finset ℕ} {a b d : ℕ} (hd : d ∉ D)
    (h : Covered D a b) (hgap : a + d ≤ b + 1) : Covered (insert d D) a (b + d) := by
  intro x hx hxb
  by_cases hx' : x ≤ b
  · exact covered_mono h (subset_insert _ _) x hx hx'
  · obtain ⟨S, hS, hsum⟩ := h (x - d) (by omega) (by omega)
    refine ⟨insert d S, insert_subset_insert _ hS, ?_⟩
    rw [sum_insert (fun h => hd (hS h)), hsum]
    omega

private theorem central_of_covered {m h : ℕ} (hcover : Covered m.properDivisors 18 h)
    (hlo : 18 ≤ h) (hmid : properSum m / 2 ≤ h) : Central m := by
  intro x hx hx'
  by_cases he : x ≤ h
  · exact hcover x hx he
  · obtain ⟨S, hS, hsum⟩ := hcover (properSum m - x) (by omega) (by omega)
    refine ⟨m.properDivisors \ S, sdiff_subset, ?_⟩
    have ht := sum_sdiff (f := fun d : ℕ => d) hS
    change (∑ d ∈ m.properDivisors \ S, d) + (∑ d ∈ S, d) = properSum m at ht
    omega

private theorem increasing_pairwise {ds : List ℕ} (h : increasing ds = true) :
    ds.Pairwise (· < ·) := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    cases ds with
    | nil => simp
    | cons b ds =>
      simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
      have hp := ih h.2
      refine List.pairwise_cons.mpr ⟨?_, hp⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hp).1 _ hd)

private theorem subsetBits_sound {ds : List ℕ} (hnd : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) : ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons d ds ih =>
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp hnd
    simp only [subsetBits, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hx, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      refine ⟨insert d t, by simpa using insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hm => hnot (List.mem_toFinset.mp (ht hm))), hs]
      omega

private theorem extendInterval_sound {ds rest : List ℕ} {a b : ℕ}
    (hn : (ds ++ rest).Nodup) (hc : Covered ds.toFinset a b) :
    Covered (ds ++ rest).toFinset a (extendInterval a b rest) := by
  induction rest generalizing ds b with
  | nil => simpa [extendInterval] using hc
  | cons d rest ih =>
    rw [extendInterval]
    split
    · rename_i hgap
      have hnd : (ds ++ [d] ++ rest).Nodup := by simpa using hn
      have hnot : d ∉ ds.toFinset := by
        intro hd
        exact (List.nodup_append.mp hn).2.2 d (List.mem_toFinset.mp hd) d (by simp) rfl
      have hci : Covered (ds ++ [d]).toFinset a (b + d) := by
        simpa [Finset.union_comm] using covered_insert hnot hc hgap
      simpa using ih hnd hci
    · exact covered_mono hc (fun d hd => List.mem_toFinset.mpr
        (List.mem_append_left _ (List.mem_toFinset.mp hd)))

private theorem le_extendInterval (a b : ℕ) (rest : List ℕ) : b ≤ extendInterval a b rest := by
  induction rest generalizing b with
  | nil => rfl
  | cons d rest ih =>
    rw [extendInterval]
    split
    · exact (Nat.le_add_right b d).trans (ih _)
    · rfl

private theorem centralOk_sound {fs : Factors} (h : centralOk fs (number fs) (sigma fs) = true)
    (hs : sigma fs = sumDiv (number fs)) : Central (number fs) := by
  let ds := (divisorList fs).filter (· < number fs)
  let seed := ds.takeWhile (· ≤ 75)
  let rest := ds.dropWhile (· ≤ 75)
  let bits := subsetBits seed >>> 18
  let width := (bits ^^^ (bits + 1)).log2
  let mask : ℕ := 2 ^ width - 1
  let hi := extendInterval 18 (17 + width) rest
  change (decide (0 < width) && decide ((bits &&& mask) = mask) &&
    decide ((sigma fs - number fs) / 2 ≤ hi) && increasing ds) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hw, hbit⟩, hmid⟩, hinc⟩ := h
  have hconcat : seed ++ rest = ds := List.takeWhile_append_dropWhile
  have hnd : (seed ++ rest).Nodup := hconcat ▸ (increasing_pairwise hinc).imp Nat.ne_of_lt
  have hseed : Covered seed.toFinset 18 (17 + width) := by
    intro x hx hx'
    have ht := congrArg (fun b : ℕ => b.testBit (x - 18)) hbit
    have hl : x - 18 < width := by omega
    change ((subsetBits seed >>> 18) &&& (2 ^ width - 1)).testBit (x - 18) =
      (2 ^ width - 1).testBit (x - 18) at ht
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      decide_eq_true hl, Bool.and_true, show 18 + (x - 18) = x by omega] at ht
    exact subsetBits_sound (List.nodup_append.mp hnd).1 ht
  have hsub : (seed ++ rest).toFinset ⊆ (number fs).properDivisors := by
    rw [hconcat]
    intro d hd
    have hmem : d ∈ (divisorList fs).filter (· < number fs) :=
      List.mem_toFinset.mp hd
    obtain ⟨hdiv, hlt⟩ := List.mem_filter.mp hmem
    exact Nat.mem_properDivisors.mpr ⟨dvd_of_mem_divisorList hdiv, of_decide_eq_true hlt⟩
  apply central_of_covered (covered_mono (extendInterval_sound hnd hseed) hsub)
  · exact (by omega : 18 ≤ 17 + width).trans (le_extendInterval _ _ _)
  · simpa only [hs, sumDiv_eq, Nat.add_sub_cancel_right] using hmid

private theorem scaled_subset {D E : Finset ℕ} {a b c d v : ℕ} (hv : 0 < v)
    (hD : Covered D a b) (hE : Covered E c d) (hcd : c ≤ d)
    (hsep : ∀ i ∈ E, v * i ∉ D) (hstep : a + v ≤ b + 1) :
    Covered (D ∪ E.image (v * ·)) (a + v * c) (b + v * d) := by
  intro x hxa hxb
  let j := min d ((x - a) / v)
  have hjc : c ≤ j := le_min hcd ((Nat.le_div_iff_mul_le hv).mpr (by rwa [Nat.mul_comm, Nat.le_sub_iff_add_le (by omega), Nat.add_comm]))
  have hjd : j ≤ d := min_le_left _ _
  have hja : v * j ≤ x - a := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hv).mp (min_le_right _ _)
  have hlow : a ≤ x - v * j := by omega
  have hhigh : x - v * j ≤ b := by
    by_cases h : d ≤ (x - a) / v
    · have he : j = d := min_eq_left h
      rw [he]
      omega
    · have he : j = (x - a) / v := min_eq_right (by omega)
      have hmod := Nat.mod_lt (x - a) hv
      have hdiv := Nat.mod_add_div (x - a) v
      rw [he]
      omega
  obtain ⟨S, hS, hSsum⟩ := hD _ hlow hhigh
  obtain ⟨T, hT, hTsum⟩ := hE j hjc hjd
  have hdj : Disjoint S (T.image (v * ·)) := by
    refine disjoint_left.mpr ?_
    intro i hi hti
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hti
    exact hsep k (hT hk) (hS hi)
  refine ⟨S ∪ T.image (v * ·), union_subset_union hS (image_subset_image hT), ?_⟩
  rw [sum_union hdj, sum_image (mul_right_injective₀ hv.ne').injOn, ← mul_sum, hSsum, hTsum]
  omega

private theorem union_covered {D : Finset ℕ} {a b c d : ℕ}
    (h₁ : Covered D a b) (h₂ : Covered D c d) (hgap : c ≤ b + 1) : Covered D a d := by
  intro x hlo hhi
  by_cases h : x ≤ b
  · exact h₁ x hlo h
  · exact h₂ x (by omega) hhi

private theorem properDivisors_mono {u v : ℕ} (hv : 0 < v) (hd : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hdvd.trans hd, hlt.trans_le (Nat.le_of_dvd hv hd)⟩

private theorem sumProper_step {m q : ℕ} (hq : q.Prime) (hnq : ¬ q ∣ m) (a : ℕ) :
    properSum (m * q ^ (a + 1)) = properSum (m * q ^ a) + m * q ^ a +
      q ^ (a + 1) * properSum m := by
  have h := sumDiv_mul_pow hq hnq (a + 1)
  rw [powerSum, Nat.mul_add, ← sumDiv_mul_pow hq hnq a, sumDiv_eq (m * q ^ (a + 1)),
    sumDiv_eq (m * q ^ a), sumDiv_eq m, Nat.add_mul,
    mul_comm (properSum m) (q ^ (a + 1))] at h
  omega

private theorem sumProper_scale {m q : ℕ} (hq : q.Prime) (hnq : ¬ q ∣ m) (a : ℕ) :
    q ^ a * properSum m ≤ properSum (m * q ^ a) := by
  have h := sumDiv_mul_pow hq hnq a
  rw [sumDiv_eq (m * q ^ a), sumDiv_eq, Nat.add_mul] at h
  have hpow : q ^ a ≤ powerSum q a := by
    cases a with
    | zero => rfl
    | succ a => simp only [powerSum]; omega
  have hh := Nat.mul_le_mul_left (properSum m) hpow
  have hm := Nat.mul_le_mul_left m hpow
  rw [mul_comm (properSum m) (q ^ a)] at hh
  omega

private theorem central_mul_pow {m q : ℕ} (hm : 0 < m) (hq : q.Prime) (hnq : ¬ q ∣ m)
    (hC : Central m) (hwidth : 18 * q + 35 ≤ properSum m)
    (hhalf : m + 36 ≤ properSum m + q * (properSum m - 36) + 1) (a : ℕ) :
    Central (m * q ^ a) := by
  induction a with
  | zero => simpa using hC
  | succ a ih =>
    let v := q ^ (a + 1)
    let u := m * q ^ a
    let n := m * v
    let T := properSum m
    let U := properSum u
    have hpow : 0 < q ^ a := pow_pos hq.pos _
    have hv : 0 < v := pow_pos hq.pos _
    change 18 * q + 35 ≤ T at hwidth
    change m + 36 ≤ T + q * (T - 36) + 1 at hhalf
    have hT : 36 ≤ T := by
      have := hq.two_le
      omega
    have hU : q ^ a * T ≤ U := sumProper_scale hq hnq a
    have hvt : v * 18 + 35 ≤ U := by
      have h := Nat.mul_le_mul_left (q ^ a) hwidth
      rw [Nat.mul_add, show q ^ a * (18 * q) = v * 18 by dsimp [v]; rw [pow_succ]; ac_rfl] at h
      have h35 := Nat.le_mul_of_pos_left 35 hpow
      omega
    have hhalf' : u + 35 ≤ U + v * (T - 36) := by
      have hh : m + 35 ≤ T + q * (T - 36) := by omega
      have h := Nat.mul_le_mul_left (q ^ a) hh
      simp only [Nat.mul_add, ← Nat.mul_assoc, ← pow_succ, mul_comm (q ^ a) m] at h
      have h35 := Nat.le_mul_of_pos_left 35 hpow
      change u + q ^ a * 35 ≤ q ^ a * T + v * (T - 36) at h
      omega
    have hu : 0 < u := Nat.mul_pos hm hpow
    have hn : 0 < n := Nat.mul_pos hm hv
    have huv : u ∣ n := by
      change m * q ^ a ∣ m * q ^ (a + 1)
      exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))
    have hnot : ¬ v ∣ u := by
      intro h
      apply hnq
      apply (Nat.mul_dvd_mul_iff_left hpow).mp
      simpa only [v, u, pow_succ, mul_comm m] using h
    have hsep : ∀ d ∈ m.properDivisors, v * d ∉ u.properDivisors := by
      intro d _ hd
      exact hnot ((dvd_mul_right v d).trans (Nat.mem_properDivisors.mp hd).1)
    have hsub : u.properDivisors ∪ m.properDivisors.image (v * ·) ⊆ n.properDivisors := by
      apply union_subset (properDivisors_mono hn huv)
      intro d hd
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hd
      obtain ⟨hwd, hwl⟩ := Nat.mem_properDivisors.mp hw
      exact Nat.mem_properDivisors.mpr ⟨by simpa [n, mul_comm] using Nat.mul_dvd_mul_left v hwd,
        by simpa [n, mul_comm] using Nat.mul_lt_mul_of_pos_left hwl hv⟩
    have hcover := scaled_subset (b := U - 18) (d := T - 18) hv ih hC
      (by omega : 18 ≤ T - 18) hsep
      (by have := Nat.le_mul_of_pos_right v (show 0 < 18 by decide); omega : 18 + v ≤ U - 18 + 1)
    have hb := union_covered (b := U - 18) (covered_mono ih (subset_union_left)) hcover (by omega)
    apply central_of_covered (covered_mono hb hsub)
    · omega
    · have heq : properSum n = U + u + v * T := sumProper_step hq hnq a
      have hh : v * T = v * (T - 36) + 2 * (v * 18) := by
        rw [← show v * 36 = 2 * (v * 18) by ring, ← Nat.mul_add, Nat.sub_add_cancel hT]
      have hh' : v * (T - 18) = v * (T - 36) + v * 18 := by
        rw [← Nat.mul_add, show T - 36 + 18 = T - 18 by omega]
      rw [heq, hh, hh']
      omega

private theorem pseudoperfect_of_excess {n : ℕ} (hA : n.Abundant) {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) (hDsum : ∑ d ∈ D, d = sumDiv n - 2 * n) :
    n.Pseudoperfect := by
  refine ⟨hA.pos, n.properDivisors \ D, sdiff_subset, ?_⟩
  have hs := sum_sdiff (f := fun d : ℕ => d) hD
  change (∑ d ∈ n.properDivisors \ D, d) + (∑ d ∈ D, d) = properSum n at hs
  have hab : 2 * n < sumDiv n := Nat.abundant_iff_sum_divisors.mp hA
  rw [sumDiv_eq] at hab hDsum
  omega

private theorem deficient_sum {n : ℕ} (h : n.Deficient) : sumDiv n < 2 * n := by
  change properSum n < n at h
  rw [sumDiv_eq]
  omega

private theorem last_excess_identity (m s q k : ℕ) (hs : s ≤ 2 * m) :
    s * powerSum q (k + 1) + ((2 * m - s) * q) * powerSum q k + (2 * m - s) =
      2 * (m * q ^ (k + 1)) + (2 * m) * powerSum q k := by
  have h₁ : s + (2 * m - s) = 2 * m := by omega
  have h₂ : powerSum q k + q ^ (k + 1) = q * powerSum q k + 1 := by
    rw [← powerSum_succ]; rfl
  have h₃ := congrArg (· * q ^ (k + 1)) h₁
  have h₄ := congrArg (· * powerSum q k) h₁
  have h₅ := congrArg ((2 * m - s) * ·) h₂
  rw [show powerSum q (k + 1) = powerSum q k + q ^ (k + 1) from rfl]
  nlinarith only [h₃, h₄, h₅]

private theorem last_prime_bound {m s q k : ℕ} (hdef : s ≤ 2 * m)
    (hab : 2 * (m * q ^ (k + 1)) < s * powerSum q (k + 1)) : (2 * m - s) * q < 2 * m := by
  have h := last_excess_identity m s q k hdef
  by_contra! hle
  have hh := Nat.mul_le_mul_right (powerSum q k) hle
  omega

private theorem last_excess_bound {m q k : ℕ} (hq : q.Prime) (hnq : ¬ q ∣ m)
    (hdef : sumDiv (m * q ^ k) + 2 ≤ 2 * (m * q ^ k))
    (hab : (m * q ^ (k + 1)).Abundant) :
    sumDiv (m * q ^ (k + 1)) - 2 * (m * q ^ (k + 1)) + 2 * q ≤ sumDiv m := by
  have h := Nat.mul_le_mul_left q hdef
  rw [Nat.mul_add, sumDiv_mul_pow hq hnq k] at h
  have hs : sumDiv (m * q ^ (k + 1)) = q * (sumDiv m * powerSum q k) + sumDiv m := by
    rw [sumDiv_mul_pow hq hnq (k + 1), powerSum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hn : 2 * (m * q ^ (k + 1)) = q * (2 * (m * q ^ k)) := by rw [pow_succ]; ac_rfl
  have ha : 2 * (m * q ^ (k + 1)) < sumDiv (m * q ^ (k + 1)) :=
    Nat.abundant_iff_sum_divisors.mp hab
  omega

/-- For a primitive abundant extension, the excess either belongs to an interval
of core sums or lies between its two translates by zero and the core itself. -/
private theorem last_central {m q k : ℕ} (hm : 15015 ≤ m) (hqmin : 17 ≤ q) (hq : q.Prime)
    (hnq : ¬ q ∣ m) (hdef : m.Deficient) (hc : Central m) (hA : (m * q ^ (k + 1)).Abundant)
    (hprev : sumDiv (m * q ^ k) + 2 ≤ 2 * (m * q ^ k))
    (hex : 18 ≤ sumDiv (m * q ^ (k + 1)) - 2 * (m * q ^ (k + 1))) :
    (m * q ^ (k + 1)).Pseudoperfect := by
  let n := m * q ^ (k + 1)
  let x := sumDiv n - 2 * n
  let T := properSum m
  let d := m - T
  have hmlt : m < n := by
    have hpow : q ≤ q ^ (k + 1) := by simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ k + 1 by omega)
    exact (by omega : 1 < q).trans_le hpow |> fun h => by
      simpa [n] using Nat.mul_lt_mul_of_pos_left h (show 0 < m by omega)
  change T < m at hdef
  change 18 ≤ x at hex
  change Covered m.properDivisors 18 (T - 18) at hc
  have hmd : m ∣ n := dvd_mul_right _ _
  have hsub := properDivisors_mono hA.pos hmd
  have hx := last_excess_bound hq hnq hprev hA
  change x + 2 * q ≤ sumDiv m at hx
  rw [sumDiv_eq] at hx
  change x + 2 * q ≤ T + m at hx
  have hdq : d * q < 2 * m := by
    have hab : 2 * n < sumDiv n := Nat.abundant_iff_sum_divisors.mp hA
    change 2 * (m * q ^ (k + 1)) < sumDiv (m * q ^ (k + 1)) at hab
    rw [sumDiv_mul_pow hq hnq] at hab
    have he : 2 * m - sumDiv m = d := by rw [sumDiv_eq]; change 2 * m - (T + m) = m - T; omega
    have h := last_prime_bound (by rw [sumDiv_eq]; change T + m ≤ 2 * m; omega) hab
    rwa [he] at h
  by_cases hlo : x ≤ T - 18
  · obtain ⟨S, hS, hsum⟩ := hc x hex hlo
    exact pseudoperfect_of_excess hA (hS.trans hsub) hsum
  by_cases hhi : m + 18 ≤ x
  · obtain ⟨S, hS, hsum⟩ := hc (x - m) (by omega) (by omega)
    have hmnot : m ∉ S := fun h => Nat.self_notMem_properDivisors (hS h)
    have hsum' : ∑ d ∈ insert m S, d = x := by rw [sum_insert hmnot, hsum]; omega
    exact pseudoperfect_of_excess hA
      (insert_subset (Nat.mem_properDivisors.mpr ⟨hmd, hmlt⟩) (hS.trans hsub)) hsum'
  have h4d : 4 * d < m := by
    have h := Nat.mul_le_mul_left d (show 8 ≤ q by omega)
    rw [mul_comm d 8] at h
    omega
  have hwidth : 18 + q ≤ T - 18 + 1 := by
    dsimp only [d] at h4d
    omega
  have hqproper : q ∣ n ∧ q < n := by
    have hp : q ≤ q ^ (k + 1) := by simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ k + 1 by omega)
    exact ⟨(dvd_pow_self q (by omega)).trans (dvd_mul_left _ _),
      hp.trans_lt (by simpa [n] using Nat.mul_lt_mul_of_pos_right (show 1 < m by omega) (pow_pos hq.pos (k + 1)))⟩
  have hsep : ∀ i ∈ m.properDivisors, q * i ∉ m.properDivisors := by
    intro i _ hi
    exact hnq ((dvd_mul_right q i).trans (Nat.mem_properDivisors.mp hi).1)
  by_cases hshort : 18 * q + 35 ≤ T
  · have hscaled := scaled_subset (b := T - 18) (d := T - 18) hq.pos hc hc (by omega) hsep hwidth
    obtain ⟨S, hS, hsum⟩ := hscaled x (by omega) (by
      have hy : T - 18 ≤ q * (T - 18) := Nat.le_mul_of_pos_left _ hq.pos
      dsimp only [d] at h4d
      omega)
    refine pseudoperfect_of_excess hA (hS.trans (union_subset hsub ?_)) hsum
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    obtain ⟨hid, hilt⟩ := Nat.mem_properDivisors.mp hi
    refine Nat.mem_properDivisors.mpr ⟨(Nat.mul_dvd_mul_left q hid).trans ?_, ?_⟩
    · rw [mul_comm q m]
      exact Nat.mul_dvd_mul_left _ (dvd_pow_self q (by omega))
    · have hp : q ≤ q ^ (k + 1) := by simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ k + 1 by omega)
      exact (Nat.mul_lt_mul_of_pos_left hilt hq.pos).trans_le (by
        rw [mul_comm q m]
        exact Nat.mul_le_mul_left m hp)
  · have hq100 : 100 ≤ q := by dsimp only [d] at h4d; omega
    have hmd' : 2 * m < 49 * q := by dsimp only [d] at h4d; omega
    have hd49 : d < 49 := Nat.lt_of_mul_lt_mul_right (hdq.trans hmd')
    have hqnot : q ∉ m.properDivisors := fun h => hnq (Nat.mem_properDivisors.mp h).1
    have ht := covered_insert hqnot hc hwidth
    obtain ⟨S, hS, hsum⟩ := ht x hex (by dsimp only [d] at hd49; omega)
    exact pseudoperfect_of_excess hA
      (hS.trans (insert_subset (Nat.mem_properDivisors.mpr hqproper) hsub)) hsum

private theorem allPositive_sound {e hi : ℕ} {f : ℕ → Bool} (h : allPositive hi f = true)
    (he : 0 < e) (hhi : e ≤ hi) : f e = true :=
  List.all_eq_true.mp h _ (List.mem_range'_1.mpr ⟨he, by omega⟩)

private theorem allOdd_sound {lo hi p : ℕ} {f : ℕ → Bool} (h : allOdd lo hi f = true)
    (hlo : lo ≤ p) (hhi : p ≤ hi) (ho₁ : Odd lo) (ho₂ : Odd p) : f p = true := by
  apply List.all_eq_true.mp h
  apply List.mem_range'.mpr
  refine ⟨(p - lo) / 2, by omega, ?_⟩
  have h₁ := Nat.odd_iff.mp ho₁
  have h₂ := Nat.odd_iff.mp ho₂
  omega

private theorem mightBePrime_of_prime {q : ℕ} (hq : q.Prime) : mightBePrime q = true :=
  decide_eq_true hq.minFac_eq

private theorem smallAtOne_sound {m s q lo x : ℕ} (h : smallAtOne s (2 * m - s) lo x = true)
    (hs : s < 2 * m) (hq : q.Prime) (hlo : lo ≤ q)
    (hx : x = s * powerSum q 1 - 2 * (m * q)) (hxpos : 0 < x) : False := by
  let d := 2 * m - s
  have hd : 0 < d := by dsimp [d]; omega
  have hs' : s + d = 2 * m := by dsimp [d]; omega
  have hsq := congrArg (· * q) hs'
  rw [Nat.add_mul, Nat.mul_assoc] at hsq
  simp only [powerSum, Nat.zero_add, pow_one] at hx
  rw [Nat.mul_add, Nat.mul_one] at hx
  have hx' : s - x = d * q := by omega
  change smallAtOne s d lo x = true at h
  simp [smallAtOne, hx', Nat.mul_div_cancel_left _ hd, mightBePrime_of_prime hq, not_lt_of_ge hlo] at h

private theorem smallAtHigher_sound {m s q lo e : ℕ}
    (h : smallAtHigher m s (2 * m - s) lo = true) (hm : 0 < m) (hs : s < 2 * m)
    (hq : q.Prime) (hlo : lo ≤ q) (he : 2 ≤ e) (hsize : m * q ^ e < cutoff)
    (hab : 2 * (m * q ^ e) < s * powerSum q e)
    (hdef : s * powerSum q 1 < 2 * (m * q)) :
    s * powerSum q e - 2 * (m * q ^ e) ≠ 2 ∧
      s * powerSum q e - 2 * (m * q ^ e) ≠ 14 := by
  let d := 2 * m - s
  let x := s * powerSum q e - 2 * (m * q ^ e)
  have hd : 0 < d := by dsimp [d]; omega
  have hdq : d * q < 2 * m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
    exact last_prime_bound hs.le hab
  have hdqlo : s < d * q := by
    have hs' : s + d = 2 * m := by dsimp [d]; omega
    have hsq := congrArg (· * q) hs'
    rw [Nat.add_mul, Nat.mul_assoc] at hsq
    simp only [powerSum, Nat.zero_add, pow_one, Nat.mul_add, Nat.mul_one] at hdef
    omega
  have hdiv : 2 * m / d = q := by
    apply Nat.div_eq_of_lt_le (by simpa [mul_comm] using hdq.le)
    rw [Nat.add_mul, Nat.one_mul, mul_comm q d]
    dsimp only [d] at *
    omega
  let r := 2 * m % d
  have hr : r + d * q = 2 * m := by simpa only [r, hdiv] using Nat.mod_add_div (2 * m) d
  have hrpos : 0 < r := by omega
  have hrel : x + d = r * powerSum q (e - 1) := by
    have hk : e - 1 + 1 = e := by omega
    have hid := last_excess_identity m s q (e - 1) hs.le
    rw [hk] at hid
    change s * powerSum q e + (d * q) * powerSum q (e - 1) + d =
      2 * (m * q ^ e) + 2 * m * powerSum q (e - 1) at hid
    conv at hid => rhs; rw [← hr, Nat.add_mul]
    dsimp only [x]
    omega
  have hsum : q + 1 ≤ powerSum q (e - 1) := by
    have he' : e - 1 ≠ 0 := by omega
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero he'
    rw [hj, powerSum_succ]
    have hp : 1 ≤ powerSum q j := by
      have hpos (i : ℕ) : 1 ≤ powerSum q i := by
        induction i with
        | zero => exact le_rfl
        | succ i ih => rw [powerSum]; omega
      exact hpos j
    have hh := Nat.mul_le_mul_left q hp
    rw [Nat.mul_one] at hh
    omega
  have hsq : m * q ^ 2 < cutoff :=
    (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hq.pos he)).trans_lt hsize
  have hev : e ≤ Nat.log q ((cutoff - 1) / m) := by
    apply Nat.le_log_of_pow_le hq.one_lt
    exact (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; omega)
  change (decide (2 * m / d < lo) || decide (r = 0) ||
    decide (cutoff ≤ m * (2 * m / d) ^ 2) || decide (d + 14 < r * (2 * m / d + 1)) ||
    !mightBePrime (2 * m / d) ||
    allPositive (Nat.log (2 * m / d) ((cutoff - 1) / m)) (fun e =>
      let q := 2 * m / d
      let x := s * powerSum q e - 2 * (m * q ^ e)
      decide (x ≠ 2 ∧ x ≠ 14))) = true at h
  simp only [hdiv, not_lt_of_ge hlo, hrpos.ne', not_le_of_gt hsq, decide_false, Bool.false_or,
    mightBePrime_of_prime hq, Bool.not_true, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · have hh := Nat.mul_le_mul_left r hsum
    change x ≠ 2 ∧ x ≠ 14
    omega
  · exact of_decide_eq_true (allPositive_sound (e := e) h (by omega) hev)

private theorem smallExcessOk_sound {m s lo q e : ℕ}
    (h : smallExcessOk m s lo = true) (hm : 0 < m) (h3 : 3 ∣ m) (hs : s < 2 * m)
    (hq : q.Prime) (hlo : lo ≤ q) (he : 0 < e) (hsize : m * q ^ e < cutoff)
    (hab : 2 * (m * q ^ e) < s * powerSum q e)
    (hdef : 2 ≤ e → s * powerSum q 1 < 2 * (m * q)) :
    s * powerSum q e - 2 * (m * q ^ e) ≠ 2 ∧
      s * powerSum q e - 2 * (m * q ^ e) ≠ 14 := by
  simp only [smallExcessOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨h₂, h₁₄⟩, hH⟩
  · have ht := Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) (powerSum q e))
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h3 (q ^ e)) 2)
    constructor <;> intro heq <;> rw [heq] at ht <;> norm_num at ht
  · by_cases hoe : e = 1
    · subst e
      simpa only [pow_one] using And.intro
        (fun hx => smallAtOne_sound h₂ hs hq hlo hx.symm (by decide))
        (fun hx => smallAtOne_sound h₁₄ hs hq hlo hx.symm (by decide))
    · have he' : 2 ≤ e := by omega
      exact smallAtHigher_sound hH hm hs hq hlo he' hsize hab (hdef he')

private theorem powerSum_ceiling {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (e : ℕ) :
    powerSum q e * (p - 1) ≤ q ^ e * p := by
  have hq : 1 ≤ q := by omega
  have hgeom := geom_sum_mul_add (q - 1) (e + 1)
  rw [Nat.sub_add_cancel hq, ← powerSum_eq, pow_succ] at hgeom
  have hx : powerSum q e * (q - 1) ≤ q ^ e * q := by omega
  have hy : q * (p - 1) ≤ p * (q - 1) := by
    rw [Nat.mul_sub, Nat.mul_sub, mul_one, mul_one, mul_comm q p]
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q - 1 by omega)
  calc
    (powerSum q e * (p - 1)) * (q - 1) = powerSum q e * (q - 1) * (p - 1) := by ac_rfl
    _ ≤ (q ^ e * q) * (p - 1) := Nat.mul_le_mul_right _ hx
    _ = q ^ e * (q * (p - 1)) := by ac_rfl
    _ ≤ q ^ e * (p * (q - 1)) := Nat.mul_le_mul_left _ hy
    _ = (q ^ e * p) * (q - 1) := by ac_rfl

private def TailFrom : ℕ → Factors → Prop
  | _, [] => True
  | p, (q, e) :: ys => p ≤ q ∧ 0 < e ∧ TailFrom (q + 2) ys

private theorem tailFrom_mono {p q : ℕ} {ys : Factors} (hpq : p ≤ q) (h : TailFrom q ys) :
    TailFrom p ys := by
  cases ys with
  | nil => trivial
  | cons y ys =>
    rcases y with ⟨r, e⟩
    exact ⟨hpq.trans h.1, h.2⟩

private theorem tailSize {p : ℕ} {ys : Factors} (hp : 2 ≤ p) (h : TailFrom p ys) :
    p ^ ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => rfl
  | cons y ys ih =>
    rcases y with ⟨q, e⟩
    obtain ⟨hpq, he, ht⟩ := h
    have h₁ : p ≤ q ^ e := hpq.trans (by simpa using Nat.pow_le_pow_right (by omega) (show 1 ≤ e by omega))
    have h₂ := ih hp (tailFrom_mono (show p ≤ q + 2 by omega) ht)
    simpa only [List.length_cons, number_cons, pow_succ'] using Nat.mul_le_mul h₁ h₂

private theorem upperDen_pos {p : ℕ} (hp : 2 ≤ p) (r : ℕ) : 0 < upperDen p r := by
  induction r generalizing p with
  | zero => exact Nat.one_pos
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

private theorem tailUpper {p : ℕ} {ys : Factors} (hp : 2 ≤ p) (h : TailFrom p ys) :
    sigma ys * upperDen p ys.length ≤ number ys * upperNum p ys.length := by
  induction ys generalizing p with
  | nil => exact le_rfl
  | cons y ys ih =>
    rcases y with ⟨q, e⟩
    obtain ⟨hpq, _, ht⟩ := h
    have hpow := powerSum_ceiling hp hpq e
    have htail := ih (show 2 ≤ p + 2 by omega) (tailFrom_mono (Nat.add_le_add_right hpq 2) ht)
    simp only [List.length_cons, sigma_cons, number_cons, upperDen, upperNum]
    calc
      (powerSum q e * sigma ys) * ((p - 1) * upperDen (p + 2) ys.length)
          = (powerSum q e * (p - 1)) * (sigma ys * upperDen (p + 2) ys.length) := by ac_rfl
      _ ≤ (q ^ e * p) * (number ys * upperNum (p + 2) ys.length) := Nat.mul_le_mul hpow htail
      _ = (q ^ e * number ys) * (p * upperNum (p + 2) ys.length) := by ac_rfl

private theorem possible_of_tail {m s p : ℕ} {ys : Factors} (hp : 2 ≤ p) (ht : TailFrom p ys)
    (hsize : m * number ys < cutoff) (hdef : s < 2 * m)
    (hab : 2 * (m * number ys) < s * sigma ys) : possible m s p ys.length = true := by
  simp only [possible, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨(Nat.mul_le_mul_left m (tailSize hp ht)).trans_lt hsize, hdef⟩, ?_⟩
  have lhs := Nat.mul_lt_mul_of_pos_right hab (upperDen_pos hp ys.length)
  have rhs := Nat.mul_le_mul_left s (tailUpper hp ht)
  have h := lhs.trans_le (by simpa only [Nat.mul_assoc] using rhs)
  apply Nat.lt_of_mul_lt_mul_right (a := number ys)
  calc
    2 * m * upperDen p ys.length * number ys = 2 * (m * number ys) * upperDen p ys.length := by ac_rfl
    _ < s * (number ys * upperNum p ys.length) := h
    _ = s * upperNum p ys.length * number ys := by ac_rfl

private theorem tailPrime_le_103 {a b p c q d r e : ℕ}
    (ht : TailFrom p [(p, c), (q, d), (r, e)]) (hdef : sigma [(3, 1), (5, a), (7, b)] <
      2 * number [(3, 1), (5, a), (7, b)])
    (hsize : number [(3, 1), (5, a), (7, b)] * number [(p, c), (q, d), (r, e)] < cutoff)
    (hab : 2 * (number [(3, 1), (5, a), (7, b)] * number [(p, c), (q, d), (r, e)]) <
      sigma [(3, 1), (5, a), (7, b)] * sigma [(p, c), (q, d), (r, e)]) (hod : Odd p) (hprime : p.Prime) : p ≤ 103 := by
  let m := number [(3, 1), (5, a), (7, b)]
  let s := sigma [(3, 1), (5, a), (7, b)]
  by_contra! h
  have hne : p ≠ 105 := fun h => (by decide : ¬ (105 : ℕ).Prime) (h ▸ hprime)
  have hp : 107 ≤ p := by have := Nat.odd_iff.mp hod; omega
  have hpos := possible_of_tail (by decide : 2 ≤ 107) (tailFrom_mono hp ht) hsize hdef hab
  have hbound : s * 18 ≤ m * 35 := by
    have h₅ := powerSum_ceiling (by decide : 2 ≤ 5) (show 5 ≤ 5 by rfl) a
    have h₇ := powerSum_ceiling (by decide : 2 ≤ 7) (show 7 ≤ 7 by rfl) b
    norm_num at h₅ h₇
    have hh := Nat.mul_le_mul h₅ h₇
    change (4 * (powerSum 5 a * (powerSum 7 b * 1))) * 18 ≤ (3 * (5 ^ a * (7 ^ b * 1))) * 35
    calc
      _ = 3 * ((powerSum 5 a * 4) * (powerSum 7 b * 6)) := by ring
      _ ≤ 3 * ((5 ^ a * 5) * (7 ^ b * 7)) := Nat.mul_le_mul_left _ hh
      _ = _ := by ring
  change possible m s 107 3 = true at hpos
  simp only [possible, Bool.and_eq_true, decide_eq_true_eq] at hpos
  have hx := hpos.2
  norm_num [upperNum, upperDen] at hx
  omega

private theorem secondTail_bound {m s q : ℕ} (hq : 2 ≤ q) (hdef : s < 2 * m)
    (hab : 2 * m * upperDen q 2 < s * upperNum q 2) : q ≤ (4 * m - 1) / (2 * m - s) := by
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  let d := 2 * m - s
  suffices hh : d * q < 4 * m by rw [mul_comm]; dsimp only [d] at hh; omega
  simp only [upperDen, upperNum, Nat.mul_one] at hab
  rw [show (q + 2 - 1 : ℕ) = q + 1 by omega] at hab
  have hrel : (q - 1) * (q + 1) + 1 = q * q := by
    have h := congrArg (· * (q + 1)) (Nat.sub_add_cancel (show 1 ≤ q by omega))
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add q, Nat.mul_one] at h
    omega
  have hmul := congrArg (2 * m * ·) hrel
  simp only [Nat.mul_add, Nat.mul_one] at hmul
  have hds : d + s = 2 * m := by dsimp [d]; omega
  have hmul' := congrArg (fun x => x * (q * (q + 2))) hds
  rw [Nat.add_mul] at hmul'
  have hineq : d * q * (q + 2) < (4 * m) * (q + 2) := by
    have hm : 0 < m := by omega
    nlinarith only [hab, hmul, hmul', hm]
  exact Nat.lt_of_mul_lt_mul_right hineq

private theorem expBound {m p e : ℕ} (hm : 0 < m) (hp : 1 < p) (h : m * p ^ e < cutoff) :
    e ≤ Nat.log p ((cutoff - 1) / m) := by
  apply Nat.le_log_of_pow_le hp
  apply (Nat.le_div_iff_mul_le hm).mpr
  rw [mul_comm]
  omega

private def PrimeCoordinates (fs : Factors) : Prop :=
  (∀ x ∈ fs, x.1.Prime) ∧ fs.Pairwise (fun x y => x.1 < y.1)

private theorem primeCoordinates_left {fs gs : Factors} (h : PrimeCoordinates (fs ++ gs)) :
    PrimeCoordinates fs :=
  ⟨fun x hx => h.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp h.2).1⟩

private theorem coprime_number {p : ℕ} {fs : Factors} (hp : p.Prime)
    (hpr : ∀ x ∈ fs, x.1.Prime) (hne : ∀ x ∈ fs, p ≠ x.1) : p.Coprime (number fs) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro v hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
  change p.Coprime (x.1 ^ x.2)
  rw [← pow_one p]
  exact Nat.coprime_pow_primes _ _ hp (hpr x hx) (hne x hx)

private theorem number_pos {fs : Factors} (hpr : ∀ x ∈ fs, x.1.Prime) : 0 < number fs := by
  induction fs with
  | nil => exact Nat.one_pos
  | cons x fs ih =>
    rcases x with ⟨p, e⟩
    exact Nat.mul_pos (pow_pos (hpr (p, e) (by simp)).pos _) (ih (fun x hx => hpr x (by simp [hx])))

private theorem sigma_correct {fs : Factors} (h : PrimeCoordinates fs) :
    sigma fs = sumDiv (number fs) := by
  induction fs with
  | nil => exact (by decide : (1 : ℕ) = sumDiv 1)
  | cons x fs ih =>
    rcases x with ⟨p, e⟩
    have hp := h.1 (p, e) (by simp)
    have htail : PrimeCoordinates fs := ⟨fun x hx => h.1 x (by simp [hx]),
      (List.pairwise_cons.mp h.2).2⟩
    have hc := coprime_number hp htail.1 (fun x hx => ((List.pairwise_cons.mp h.2).1 x hx).ne)
    rw [sigma_cons, number_cons, ih htail, mul_comm (p ^ e),
      sumDiv_mul_pow hp (hp.coprime_iff_not_dvd.mp hc), mul_comm]

private theorem primeFactors_start {n : ℕ} (hodd : Odd n) (hc : n.primeFactors.card = 6)
    (hthree : n.factorization 3 = 1) (hfive : 5 ∣ n) (hseven : 7 ∣ n) :
    ∃ p q r : ℕ, n.primeFactors.sort = [3, 5, 7, p, q, r] ∧ 11 ≤ p := by
  have h3 : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hthree]
    decide
  have h5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hfive, hodd.pos.ne'⟩
  have h7 : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hseven, hodd.pos.ne'⟩
  let t := ((n.primeFactors.erase 3).erase 5).erase 7
  have ht (p : ℕ) (hp : p ∈ t) : 11 ≤ p := by
    obtain ⟨h7, hp⟩ := mem_erase.mp hp
    obtain ⟨h5, hp⟩ := mem_erase.mp hp
    obtain ⟨h3, hp⟩ := mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have h2 := hpr.two_le
    have hpOdd := Nat.odd_iff.mp (hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    have h9 : p ≠ 9 := fun h => (by decide : ¬ (9 : ℕ).Prime) (h ▸ hpr)
    omega
  have H := insert_erase (s := (n.primeFactors.erase 3).erase 5) (a := 7)
    (mem_erase.mpr ⟨by decide, mem_erase.mpr ⟨by decide, h7⟩⟩)
  change insert 7 t = _ at H
  have Heq : n.primeFactors = insert 3 (insert 5 (insert 7 t)) := by
    rw [H, insert_erase (mem_erase.mpr ⟨by decide, h5⟩), insert_erase h3]
  have ins (p : ℕ) : p ∈ insert 5 (insert 7 t) → p = 5 ∨ p = 7 ∨ 11 ≤ p := by
    simp only [mem_insert]
    rintro (rfl | rfl | hp)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (ht p hp))
  have hs : n.primeFactors.sort = 3 :: 5 :: 7 :: t.sort := by
    rw [Heq, sort_insert (· ≤ ·) (fun p hp => by rcases ins p hp with h | h | h <;> omega)
      (fun h => by rcases ins 3 h with h | h | h <;> omega)]
    have h5lo : ∀ p ∈ insert 7 t, 5 ≤ p := by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · decide
      · exact (by decide : 5 ≤ 11).trans (ht p hp)
    have h5not : 5 ∉ insert 7 t := by
      intro hp
      rcases mem_insert.mp hp with h | h
      · omega
      · have := ht 5 h
        omega
    rw [sort_insert (· ≤ ·) h5lo h5not]
    rw [sort_insert (· ≤ ·) (fun p hp => (by decide : 7 ≤ 11).trans (ht p hp))
      (fun h => by have := ht 7 h; omega)]
  have hlen : n.primeFactors.sort.length = 6 := by simpa using hc
  rw [hs] at hlen
  obtain ⟨p, q, r, htail⟩ := List.length_eq_three.mp (by simpa using hlen : t.sort.length = 3)
  have hpl := ht p ((mem_sort _).mp (htail ▸ List.mem_cons_self))
  exact ⟨p, q, r, by simpa only [htail] using hs, hpl⟩

private def coordinates (n : ℕ) : Factors :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

private theorem coordinates_valid (n : ℕ) : PrimeCoordinates (coordinates n) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact Nat.prime_of_mem_primeFactors ((mem_sort _).mp hp)
  · exact List.pairwise_map.mpr n.primeFactors.sortedLT_sort.pairwise

private theorem number_coordinates {n : ℕ} (hn : n ≠ 0) : number (coordinates n) = n := by
  unfold number coordinates
  rw [List.map_map, ← List.prod_toFinset _ (sort_nodup _ _), sort_toFinset]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

private theorem coordinates_local {n : ℕ} (hodd : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ coordinates n) : Odd x.1 ∧ 0 < x.2 := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  have hm := (mem_sort _).mp hp
  exact ⟨hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hm), by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hm⟩

private theorem addTwo_le_of_odd {p q : ℕ} (hp : Odd p) (hq : Odd q) (h : p < q) : p + 2 ≤ q := by
  have := Nat.odd_iff.mp hp
  have := Nat.odd_iff.mp hq
  omega

/- Raising an existing prime exponent preserves the central interval under a
cofactor-sum bound, as in the merged proof of
`Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H2`. -/

private def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

private def HasSubsetSum (D : Finset ℕ) (x : ℕ) : Prop := ∃ t ⊆ D, ∑ d ∈ t, d = x

private def DenseLowSums (D : Finset ℕ) (C G : ℕ) : Prop :=
  ∀ j, j + G ≤ C → ∃ x, j ≤ x ∧ x < j + G ∧ HasSubsetSum D x

private theorem DenseLowSums.mono {D E : Finset ℕ} {C G : ℕ} (h : DenseLowSums D C G)
    (hsub : D ⊆ E) : DenseLowSums E C G := by
  intro j hj
  obtain ⟨x, hx, hy, t, ht, hs⟩ := h j hj
  exact ⟨x, hx, hy, t, ht.trans hsub, hs⟩

private theorem gapUpTo_of_central_and_low {n C G : ℕ}
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ n.properDivisors, d)
    (hcovered : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hlow : DenseLowSums n.properDivisors C G) : GapUpTo n G := by
  intro d hd
  let D := n.properDivisors
  let T := ∑ v ∈ D, v
  let S := ∑ v ∈ D.filter (· < d), v
  change d ≤ G + S
  by_contra! hgap
  have hdT : d ≤ T := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
  have hC' : 2 * C ≤ T := hC
  have hgap' : S + G < d := by omega
  obtain ⟨x, hx, hx', t, hsub, hsum⟩ : ∃ x, S < x ∧ x ≤ S + G ∧ HasSubsetSum D x := by
    by_cases hS : S < C
    · by_cases hspace : S + 1 + G ≤ C
      · obtain ⟨x, hx, hx', hp⟩ := hlow (S + 1) hspace
        exact ⟨x, by omega, by omega, hp⟩
      · have hc := hcovered C le_rfl (by omega : C ≤ T - C)
        exact ⟨C, hS, by omega, hc⟩
    · by_cases hS' : S < T - C
      · have hc := hcovered (S + 1) (by omega) (by omega : S + 1 ≤ T - C)
        exact ⟨S + 1, by omega, by omega, hc⟩
      · let j := T - (S + G)
        have hj : j + G ≤ C := by dsimp [j]; omega
        obtain ⟨z, hz, hz', t, ht, hs⟩ := hlow j hj
        have ht' := sum_sdiff (f := fun v : ℕ => v) ht
        change (∑ v ∈ D \ t, v) + (∑ v ∈ t, v) = T at ht'
        refine ⟨T - z, ?_, ?_, D \ t, sdiff_subset, ?_⟩
        · dsimp [j] at hz'
          omega
        · dsimp [j] at hz
          omega
        · omega
  have hsmall : t ⊆ D.filter (· < d) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨hsub hv, ?_⟩
    have hle : v ≤ ∑ k ∈ t, k := single_le_sum (f := fun k : ℕ => k) (fun _ _ => Nat.zero_le _) hv
    omega
  have hle : (∑ v ∈ t, v) ≤ S := sum_le_sum_of_subset hsmall
  omega

private theorem cover_of_fresh_finset_steps {D E : Finset ℕ} {C T : ℕ}
    (hcover : Covered D C (T - C)) (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (T + (∑ x ∈ E, x) - C) := by
  induction E using Finset.induction_on_max with
  | empty => simpa using hcover
  | insert d E hlt ih =>
    have hnd : d ∉ E := fun hd => (lt_irrefl d) (hlt d hd)
    have hfilter (x : ℕ) (hx : x ≤ d) : (insert d E).filter (· < x) = E.filter (· < x) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_ge hx)]
    have hc := ih (hdis.mono_right (Finset.subset_insert _ _)) (fun x hx => by
      have h := hstep x (Finset.mem_insert_of_mem hx)
      rwa [hfilter x (hlt x hx).le] at h)
    have hb := hstep d (Finset.mem_insert_self _ _)
    rw [hfilter d le_rfl, Finset.filter_true_of_mem hlt] at hb
    have hnot : d ∉ D ∪ E := by
      have hdD : d ∉ D := fun hd =>
        (Finset.disjoint_left.mp hdis) hd (Finset.mem_insert_self _ _)
      simp [hdD, hnd]
    have hc' := covered_insert hnot hc (by omega : C + d ≤ T + (∑ x ∈ E, x) - C + 1)
    rw [Finset.sum_insert hnd, Finset.union_insert]
    rw [show T + (d + ∑ x ∈ E, x) - C = T + (∑ x ∈ E, x) - C + d by omega]
    exact hc'

private theorem cover_raise_existing_prime {u q a C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (ha : 0 < a) :
    let n := u * q ^ a
    let T := ∑ d ∈ n.properDivisors, d
    GapUpTo n G → Covered n.properDivisors C (T - C) →
    q * G + 2 * C ≤ (∑ d ∈ u.divisors, d) + 1 →
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  intro n T hgap hcover hbound
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hn : 0 < n := Nat.mul_pos hu (pow_pos hq.pos a)
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors := by
    exact (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hqn : q ∣ n := by
    have hqa : q ∣ q ^ a := by
      simpa only [pow_one] using pow_dvd_pow q ha
    exact dvd_mul_of_dvd_right hqa u
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ a := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha
    have hult : u < n := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (dvd_mul_right u (q ^ a)), (Nat.le_of_dvd hu hdu).trans_lt hult⟩
  have hstep (d : ℕ) (hd : d ∈ E) :
      d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1 := by
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    change _ ≤ q * G + q * (∑ x ∈ D.filter (· < w), x) at hgw
    rw [← hIsum] at hgw
    change _ ≤ T + (∑ x ∈ E.filter (· < q * w), x) at htot
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  change Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) at hf
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf


private theorem cover_mul_existing_prime_factors {u k C G : ℕ} (hu : 0 < u) (hk : 0 < k)
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hcovered : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hlow : DenseLowSums u.properDivisors C G)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ k →
      q ∣ u ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] u).divisors, d) + 1) :
    Covered (u * k).properDivisors C ((∑ d ∈ (u * k).properDivisors, d) - C) := by
  revert hk hprimes
  induction k using induction_on_primes with
  | zero => omega
  | one =>
    intro _ _
    simpa using hcovered
  | prime_mul q k hq ih =>
    intro hkq hprimes
    have hk : 0 < k := Nat.pos_of_mul_pos_left hkq
    have hcov := ih hk (fun p hp hpk => hprimes p hp (dvd_mul_of_dvd_right hpk q))
    let n := u * k
    have hn : 0 < n := Nat.mul_pos hu hk
    have hun : u ∣ n := dvd_mul_right u k
    have hsub := properDivisors_mono hn hun
    have hgap : GapUpTo n G :=
      gapUpTo_of_central_and_low hG (hC.trans (Finset.sum_le_sum_of_subset hsub))
        hcov (hlow.mono hsub)
    obtain ⟨hqu, hbound⟩ := hprimes q hq (dvd_mul_right q k)
    let v := ordCompl[q] n
    have hv : 0 < v := Nat.ordCompl_pos q hn.ne'
    have hqv : ¬ q ∣ v := hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq hn.ne')
    have hqn : q ∣ n := dvd_mul_of_dvd_left hqu k
    have ha : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.ne' hqn
    have hvn : v * q ^ n.factorization q = n :=
      (mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self n q)
    have hsubv : (ordCompl[q] u).divisors ⊆ v.divisors :=
      Nat.divisors_subset_of_dvd hv.ne' (Nat.ordCompl_dvd_ordCompl_of_dvd hun q)
    have hbudget : q * G + 2 * C ≤ (∑ d ∈ v.divisors, d) + 1 :=
      hbound.trans (Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsubv) 1)
    have hlift := cover_raise_existing_prime (C := C) (G := G) hv hq hqv ha
      (by simpa only [hvn] using hgap) (by simpa only [hvn] using hcov) hbudget
    simpa only [hvn, n, Nat.mul_assoc, mul_comm k q] using hlift


private theorem dense105 : DenseLowSums (105 : ℕ).properDivisors 18 2 := by
  let ds := [1, 3, 5, 7, 15, 21, 35]
  have hnd : ds.Nodup := by decide
  have hds : ds.toFinset ⊆ (105 : ℕ).properDivisors := by decide +kernel
  have hc : (List.range 17).all (fun i => (subsetBits ds).testBit i ||
    (subsetBits ds).testBit (i + 1)) = true := by decide +kernel
  intro j hj
  have ht := List.all_eq_true.mp hc j (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true] at ht
  rcases ht with h | h
  · obtain ⟨S, hS, hsum⟩ := subsetBits_sound hnd h
    exact ⟨j, le_rfl, by omega, S, hS.trans hds, hsum⟩
  · obtain ⟨S, hS, hsum⟩ := subsetBits_sound hnd h
    exact ⟨j + 1, by omega, by omega, S, hS.trans hds, hsum⟩

private def centralBase (a b p : ℕ) : Bool :=
  let fs := [(3, 1), (5, a), (7, b), (p, 1)]
  centralOk fs (number fs) (sigma fs) &&
  decide (45 ≤ sigma [(3, 1), (7, b), (p, 1)] ∧
    49 ≤ sigma [(3, 1), (5, a), (p, 1)] ∧
    2 * p + 35 ≤ sigma [(3, 1), (5, a), (7, b)])

private def checkBases (a b : ℕ) : Bool :=
  allOdd 11 103 fun p => !(mightBePrime p && centralFourCandidate a b p) || centralBase a b p

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedBases : checkBases 1 1 = true ∧ checkBases 1 2 = true ∧
    checkBases 2 1 = true := by decide +kernel

private theorem centralFourCandidate_sound {a b p c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : p.Prime) (hpo : Odd p)
    (hpl : 11 ≤ p) (hph : p ≤ 103) (h : centralFourCandidate a b p = true) :
    Central (number [(3, 1), (5, a), (7, b), (p, c)]) := by
  let a₀ := if 2 ≤ a then 2 else 1
  let b₀ := if 2 ≤ a then 1 else if 2 ≤ b then 2 else 1
  have ha₀ : 0 < a₀ ∧ a₀ ≤ a := by dsimp [a₀]; split <;> omega
  have hb₀ : 0 < b₀ ∧ b₀ ≤ b := by dsimp [b₀]; split <;> (try split) <;> omega
  have bases : checkBases a₀ b₀ = true := by
    dsimp [a₀, b₀]
    split
    · exact checkedBases.2.2
    · split
      · exact checkedBases.2.1
      · exact checkedBases.1
  have hcan : centralFourCandidate a₀ b₀ p = true := by
    simp only [centralFourCandidate, decide_eq_true_eq] at h ⊢
    dsimp [a₀, b₀]
    split <;> (try split) <;> omega
  have hbase := allOdd_sound bases hpl hph (by decide : Odd 11) hpo
  simp only [mightBePrime_of_prime hp, hcan, Bool.and_self, Bool.not_true, Bool.false_or] at hbase
  simp only [centralBase, Bool.and_eq_true, decide_eq_true_eq] at hbase
  let fs := [(3, 1), (5, a₀), (7, b₀), (p, 1)]
  let m := number fs
  have hp5 : (5 : ℕ).Prime := by decide
  have hp7 : (7 : ℕ).Prime := by decide
  have hV : PrimeCoordinates fs := by
    simp [fs, PrimeCoordinates, List.pairwise_cons, Nat.prime_three, hp5, hp7, hp]
    omega
  have hm : 0 < m := number_pos hV.1
  have hC : Central m := centralOk_sound hbase.1 (sigma_correct hV)
  have h105 : 105 ∣ m := by
    change 105 ∣ 3 ^ 1 * (5 ^ a₀ * (7 ^ b₀ * (p ^ 1 * 1)))
    simp only [pow_one, mul_one]
    have h5 : 5 ∣ 5 ^ a₀ := dvd_pow_self _ ha₀.1.ne'
    have h7 : 7 ∣ 7 ^ b₀ * p := (dvd_pow_self _ hb₀.1.ne').trans (dvd_mul_right _ _)
    exact Nat.mul_dvd_mul (dvd_refl 3) (Nat.mul_dvd_mul h5 h7)
  have hmT : 36 ≤ properSum m := by
    have hs : properSum 105 = 87 := by decide +kernel
    have hl := sum_le_sum_of_subset (f := fun x : ℕ => x) (properDivisors_mono hm h105)
    change properSum 105 ≤ properSum m at hl
    omega
  let k := 5 ^ (a - a₀) * (7 ^ (b - b₀) * p ^ (c - 1))
  have hk : 0 < k := by dsimp [k]; positivity
  have heq : m * k = number [(3, 1), (5, a), (7, b), (p, c)] := by
    change (3 ^ 1 * (5 ^ a₀ * (7 ^ b₀ * (p ^ 1 * 1)))) * k = _
    change _ = 3 ^ 1 * (5 ^ a * (7 ^ b * (p ^ c * 1)))
    dsimp only [k]
    have h5 : 5 ^ a₀ * 5 ^ (a - a₀) = 5 ^ a := by rw [← pow_add, Nat.add_sub_of_le ha₀.2]
    have h7 : 7 ^ b₀ * 7 ^ (b - b₀) = 7 ^ b := by rw [← pow_add, Nat.add_sub_of_le hb₀.2]
    have hp' : p ^ 1 * p ^ (c - 1) = p ^ c := by rw [← pow_add, Nat.add_sub_of_le (show 1 ≤ c by omega)]
    rw [← h5, ← h7, ← hp']
    ac_rfl
  have budget (q : ℕ) (hq : q.Prime) (ys : Factors) (hy : PrimeCoordinates ys)
      (hne : ∀ x ∈ ys, q ≠ x.1) (hym : number ys ∣ m) (hs : 2 * q + 35 ≤ sigma ys) :
      q * 2 + 36 ≤ sumDiv (ordCompl[q] m) + 1 := by
    have hqny := hq.coprime_iff_not_dvd.mp (coprime_number hq hy.1 hne)
    have hdy := Nat.dvd_ordCompl_of_dvd_not_dvd hym hqny
    have hsub := Nat.divisors_subset_of_dvd (Nat.ordCompl_pos q hm.ne').ne' hdy
    have hsum : sumDiv (number ys) ≤ sumDiv (ordCompl[q] m) := sum_le_sum_of_subset hsub
    rw [sigma_correct hy] at hs
    omega
  have h5bud : 5 * 2 + 36 ≤ sumDiv (ordCompl[5] m) + 1 := by
    have hy : PrimeCoordinates [(3, 1), (7, b₀), (p, 1)] := by
      simp [PrimeCoordinates, List.pairwise_cons, Nat.prime_three, hp7, hp]
      omega
    apply budget 5 hp5 _ hy (by simp; omega) _ hbase.2.1
    exact ⟨5 ^ a₀, by simp only [m, fs, number, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, pow_one, mul_one]; ac_rfl⟩
  have h7bud : 7 * 2 + 36 ≤ sumDiv (ordCompl[7] m) + 1 := by
    have hy : PrimeCoordinates [(3, 1), (5, a₀), (p, 1)] := by
      simp [PrimeCoordinates, List.pairwise_cons, Nat.prime_three, hp5, hp]
      omega
    apply budget 7 hp7 _ hy (by simp; omega) _ hbase.2.2.1
    exact ⟨7 ^ b₀, by simp only [m, fs, number, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, pow_one, mul_one]; ac_rfl⟩
  have hpbud : p * 2 + 36 ≤ sumDiv (ordCompl[p] m) + 1 := by
    have hy : PrimeCoordinates [(3, 1), (5, a₀), (7, b₀)] := by
      simp [PrimeCoordinates, List.pairwise_cons, Nat.prime_three, hp5, hp7]
    apply budget p hp _ hy (by simp; omega) _ hbase.2.2.2
    exact ⟨p, by simp only [m, fs, number, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, pow_one, mul_one]; ac_rfl⟩
  rw [← heq]
  apply cover_mul_existing_prime_factors hm hk (by decide : 0 < 2) hmT hC
    (dense105.mono (properDivisors_mono hm h105))
  intro q hq hqk
  change q ∣ 5 ^ (a - a₀) * (7 ^ (b - b₀) * p ^ (c - 1)) at hqk
  have hqd {x i : ℕ} (hx : x.Prime) (h : q ∣ x ^ i) : q = x :=
    (Nat.prime_dvd_prime_iff_eq hq hx).mp (hq.dvd_of_dvd_pow h)
  rcases hq.dvd_mul.mp hqk with h | h
  · have he := hqd hp5 h
    subst q
    exact ⟨(by decide : 5 ∣ (105 : ℕ)).trans h105, h5bud⟩
  rcases hq.dvd_mul.mp h with h | h
  · have he := hqd hp7 h
    subst q
    exact ⟨(by decide : 7 ∣ (105 : ℕ)).trans h105, h7bud⟩
  · have he := hqd hp h
    subst q
    exact ⟨⟨3 * (5 ^ a₀ * 7 ^ b₀), by simp only [m, fs, number, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, pow_one, mul_one]; ac_rfl⟩, hpbud⟩

private theorem checkThree_sound {a b p c : ℕ} (h : checkThree a b = true)
    (hp : p.Prime) (hpo : Odd p) (hpl : 11 ≤ p) (hph : p ≤ 103) (hc : 0 < c)
    (h₁ : possible (number [(3, 1), (5, a), (7, b)]) (sigma [(3, 1), (5, a), (7, b)]) 11 3 = true)
    (h₂ : possible (number [(3, 1), (5, a), (7, b)]) (sigma [(3, 1), (5, a), (7, b)]) p 3 = true)
    (hsize : (number [(3, 1), (5, a), (7, b)] * (p + 2) ^ 2) * p ^ c < cutoff) :
    checkFour [(3, 1), (5, a), (7, b), (p, c)] a b
      (number [(3, 1), (5, a), (7, b)] * p ^ c) (sigma [(3, 1), (5, a), (7, b)] * powerSum p c) p = true := by
  simp only [checkThree, h₁, if_true] at h
  have ht := allOdd_sound h hpl hph (by decide : Odd 11) hpo
  simp only [h₂, mightBePrime_of_prime hp, Bool.and_self, if_true] at ht
  have hm : 0 < number [(3, 1), (5, a), (7, b)] * (p + 2) ^ 2 := by
    change 0 < (3 ^ 1 * (5 ^ a * (7 ^ b * 1))) * (p + 2) ^ 2
    positivity
  exact allPositive_sound (e := c) ht hc (expBound hm hp.one_lt hsize)

private theorem liftOk_sound {m s q d : ℕ} (h : liftOk m s q = true) (hm : 0 < m) (hq : q.Prime)
    (hnq : ¬ q ∣ m) (hs : s = sumDiv m) (hc : Central m) : Central (m * q ^ d) := by
  simp only [liftOk, decide_eq_true_eq, hs, sumDiv_eq, Nat.add_sub_cancel_right] at h
  exact central_mul_pow hm hq hnq hc h.1 h.2 d

private theorem liftThroughout_sound {m s lo hi q : ℕ} (h : liftThroughout m s lo hi = true)
    (hlo : lo ≤ q) (hhi : q ≤ hi) : liftOk m s q = true := by
  simp only [liftThroughout, liftOk, decide_eq_true_eq] at h ⊢
  exact ⟨(Nat.add_le_add_right (Nat.mul_le_mul_left _ hhi) _).trans h.1,
    h.2.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlo) _) _)⟩

private theorem checkFour_sound {a b p c q d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q)
    (hpl : 11 ≤ p) (hph : p ≤ 103) (hqlo : p + 2 ≤ q) :
    let fs := [(3, 1), (5, a), (7, b), (p, c)]
    let m := number fs
    let s := sigma fs
    let fs' := fs ++ [(q, d)]
    checkFour fs a b m s p = true →
    PrimeCoordinates fs' → ¬ q ∣ m →
    possible m s (p + 2) 2 = true → possible m s q 2 = true →
    possible (m * q ^ d) (s * powerSum q d) (q + 2) 1 = true →
    (m * (q + 2)) * q ^ d < cutoff →
    Central (m * q ^ d) ∧ smallExcessOk (m * q ^ d) (s * powerSum q d) (q + 2) = true := by
  intro fs m s fs' h hV hnq hp₁ hp₂ hp₃ hsize
  have hVm := primeCoordinates_left hV
  have hs : s = sumDiv m := sigma_correct hVm
  have hm : 0 < m := number_pos hVm.1
  let hi := (4 * m - 1) / (2 * m - s)
  have hqhi : q ≤ hi := by
    have hb := hp₂
    simp only [possible, Bool.and_eq_true, decide_eq_true_eq] at hb
    exact secondTail_bound hq.two_le hb.1.2 hb.2
  have he : d ≤ Nat.log q ((cutoff - 1) / (m * (q + 2))) :=
    expBound (Nat.mul_pos hm (by omega)) hq.one_lt hsize
  have hloodd : Odd (p + 2) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hpo; omega)
  have hbs {c4 : Bool} (hr : checkFifths fs m s (p + 2) hi c4 = true)
      (hcent : c4 = true → Central m) :
      Central (m * q ^ d) ∧ smallExcessOk (m * q ^ d) (s * powerSum q d) (q + 2) = true := by
    unfold checkFifths at hr
    have ht := allOdd_sound hr hqlo hqhi hloodd hqo
    simp only [hp₂, mightBePrime_of_prime hq, Bool.and_self, if_true] at ht
    have finish {cv : Bool} (hx : checkFive fs cv m s q d = true) (hcv : cv = true → Central (m * q ^ d)) :
        Central (m * q ^ d) ∧ smallExcessOk (m * q ^ d) (s * powerSum q d) (q + 2) = true := by
      simp only [checkFive, hp₃, if_true, Bool.and_eq_true, Bool.or_eq_true] at hx
      refine ⟨?_, hx.2⟩
      rcases hx.1 with hyes | hdirect
      · exact hcv hyes
      · have hnum : number fs' = m * q ^ d := by
          rw [number_append, show number [(q, d)] = q ^ d by simp [number]]
        have hsig : sigma fs' = s * powerSum q d := by
          rw [sigma_append, show sigma [(q, d)] = powerSum q d by simp [sigma]]
        rw [← hnum, ← hsig] at hdirect
        exact hnum ▸ centralOk_sound hdirect (sigma_correct hV)
    by_cases hLift : (c4 && liftOk m s q) = true
    · have hL := Bool.and_eq_true_iff.mp hLift
      rw [hLift] at ht
      exact finish (allPositive_sound (e := d) ht hd he) (fun _ => liftOk_sound hL.2 hm hq hnq hs (hcent hL.1))
    · have hfalse : (c4 && liftOk m s q) = false := Bool.eq_false_iff.mpr hLift
      rw [hfalse] at ht
      exact finish (allPositive_sound (e := d) ht hd he) (fun heq => Bool.noConfusion heq)
  unfold checkFour at h
  simp only [hp₁, if_true] at h
  by_cases hC : centralFourCandidate a b p = true
  · have hc₀ : Central m := centralFourCandidate_sound ha hb hc hp hpo hpl hph hC
    rw [hC] at h
    by_cases hU : (decide (s % 3 = 0) && liftThroughout m s (p + 2) hi) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hU
      have hdvd : 3 ∣ s * powerSum q d := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hU.1) _
      exact ⟨liftOk_sound (liftThroughout_sound hU.2 hqlo hqhi) hm hq hnq hs hc₀,
        by simp [smallExcessOk, Nat.mod_eq_zero_of_dvd hdvd]⟩
    · have hfalse : (decide (s % 3 = 0) && liftThroughout m s (p + 2) hi) = false := Bool.eq_false_iff.mpr hU
      change (if decide (s % 3 = 0) && liftThroughout m s (p + 2) hi then true
        else checkFifths fs m s (p + 2) hi true) = true at h
      rw [hfalse] at h
      exact hbs h (fun _ => hc₀)
  · have hfalse : centralFourCandidate a b p = false := Bool.eq_false_iff.mpr hC
    rw [hfalse] at h
    exact hbs h (fun heq => Bool.noConfusion heq)

private theorem lt_mul_prime_pow {m q e : ℕ} (hq : 1 < q) (hm : 0 < m) (he : 0 < e) :
    m < m * q ^ e := by
  have hqp : q ≤ q ^ e := by simpa using Nat.pow_le_pow_right (by omega) (show 1 ≤ e by omega)
  simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (hq.trans_le hqp) hm

private theorem finish_last {m s p r e : ℕ} (hm : 15015 ≤ m) (hr : r.Prime) (hrq : p + 2 ≤ r)
    (hrmin : 17 ≤ r) (hre : 0 < e) (hfresh : ¬ r ∣ m) (hsize : m * r ^ e < cutoff)
    (hs : s = sumDiv m) (h4s : 4 ∣ s) (h3m : 3 ∣ m) (h7m : 7 ∣ m)
    (hodd : Odd (m * r ^ e)) (hA : (m * r ^ e).Abundant)
    (hprim : ∀ d ∈ (m * r ^ e).properDivisors, d.Deficient)
    (h6 : sumDiv (m * r ^ e) - 2 * (m * r ^ e) ∉ ({6, 18} : Finset ℕ))
    (hcentral : Central m) (hsmall : smallExcessOk m s (p + 2) = true) :
    (m * r ^ e).Pseudoperfect := by
  let n := m * r ^ e
  let x := sumDiv n - 2 * n
  have hm' : 0 < m := by omega
  have hmn : m ∣ n := dvd_mul_right _ _
  have hmlt : m < n := lt_mul_prime_pow hr.one_lt hm' hre
  have hD := hprim m (Nat.mem_properDivisors.mpr ⟨hmn, hmlt⟩)
  have hdef (j : ℕ) (hj : j < e) : sumDiv (m * r ^ j) < 2 * (m * r ^ j) := by
    apply deficient_sum (hprim _ (Nat.mem_properDivisors.mpr ⟨?_, ?_⟩))
    · exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ hj.le)
    · exact Nat.mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hr.one_lt hj) hm'
  have hsum : sumDiv n = s * powerSum r e := by rw [hs]; exact sumDiv_mul_pow hr hfresh e
  have hab : 2 * n < sumDiv n := Nat.abundant_iff_sum_divisors.mp hA
  have hNotSmall := smallExcessOk_sound hsmall hm' h3m (hs.symm ▸ deficient_sum hD)
    hr hrq hre hsize (hsum ▸ hab) (fun he => by
      have h := hdef 1 (by omega)
      rwa [sumDiv_mul_pow hr hfresh 1, ← hs, pow_one] at h)
  change sumDiv n - 2 * n ∉ ({6, 18} : Finset ℕ) at h6
  have h6ne : x ≠ 6 := fun h => h6 (by simp [← h]; exact Or.inl rfl)
  have hone : x % 4 = 2 := by
    have hp : (sumDiv n) % 4 = 0 := by
      rw [hsum]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h4s _)
    have ht := Nat.odd_iff.mp (show Odd n from hodd)
    change (sumDiv n - 2 * n) % 4 = 2
    omega
  by_cases hLarge : 18 ≤ x
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hre.ne'
    have hdp := hdef k (by omega)
    have hodd' := Nat.odd_iff.mp (hodd.of_dvd_nat (show m * r ^ k ∣ m * r ^ (k + 1) from
      Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))))
    have h4 : sumDiv (m * r ^ k) % 4 = 0 := by
      rw [sumDiv_mul_pow hr hfresh, ← hs]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h4s _)
    exact last_central hm hrmin hr hfresh hD hcentral hA (by omega) hLarge
  · change s * powerSum r e - 2 * n ≠ 2 ∧ s * powerSum r e - 2 * n ≠ 14 at hNotSmall
    rw [← hsum] at hNotSmall
    change x ≠ 2 ∧ x ≠ 14 at hNotSmall
    have hten : x = 10 := by omega
    have hsub : ({3, 7} : Finset ℕ) ⊆ n.properDivisors := by
      intro d hd
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨h3m.trans hmn, by omega⟩
      · exact Nat.mem_properDivisors.mpr ⟨h7m.trans hmn, by omega⟩
    exact pseudoperfect_of_excess hA hsub ((by decide : ∑ d ∈ ({3, 7} : Finset ℕ), d = 10).trans hten.symm)

private def checkRow (a : ℕ) : Bool := allPositive 24 (checkThree a)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow1 : checkRow 1 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow2 : checkRow 2 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow3 : checkRow 3 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow4 : checkRow 4 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow5 : checkRow 5 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow6 : checkRow 6 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow7 : checkRow 7 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow8 : checkRow 8 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow9 : checkRow 9 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow10 : checkRow 10 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow11 : checkRow 11 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow12 : checkRow 12 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow13 : checkRow 13 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow14 : checkRow 14 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow15 : checkRow 15 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow16 : checkRow 16 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow17 : checkRow 17 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow18 : checkRow 18 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow19 : checkRow 19 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow20 : checkRow 20 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow21 : checkRow 21 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow22 : checkRow 22 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow23 : checkRow 23 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow24 : checkRow 24 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow25 : checkRow 25 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow26 : checkRow 26 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow27 : checkRow 27 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow28 : checkRow 28 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow29 : checkRow 29 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkedRow30 : checkRow 30 = true := by decide +kernel

private theorem checkRow_valid {a : ℕ} (ha : 0 < a) (ha' : a ≤ 30) : checkRow a = true := by
  interval_cases a
  · exact checkedRow1
  · exact checkedRow2
  · exact checkedRow3
  · exact checkedRow4
  · exact checkedRow5
  · exact checkedRow6
  · exact checkedRow7
  · exact checkedRow8
  · exact checkedRow9
  · exact checkedRow10
  · exact checkedRow11
  · exact checkedRow12
  · exact checkedRow13
  · exact checkedRow14
  · exact checkedRow15
  · exact checkedRow16
  · exact checkedRow17
  · exact checkedRow18
  · exact checkedRow19
  · exact checkedRow20
  · exact checkedRow21
  · exact checkedRow22
  · exact checkedRow23
  · exact checkedRow24
  · exact checkedRow25
  · exact checkedRow26
  · exact checkedRow27
  · exact checkedRow28
  · exact checkedRow29
  · exact checkedRow30

private theorem checkedThree (a b : ℕ) (ha : 0 < a) (ha' : a ≤ 30) (hb : 0 < b) (hb' : b ≤ 24) :
    checkThree a b = true :=
  allPositive_sound (checkRow_valid ha ha') hb hb'

private theorem solve : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H1_R1.H1 := by
  intro n hn hodd hab hprim hcard hthree hfive hseven hexcess
  obtain ⟨p, q, r, hsort, hpl⟩ := primeFactors_start hodd hcard hthree hfive hseven
  let a := n.factorization 5
  let b := n.factorization 7
  let c := n.factorization p
  let d := n.factorization q
  let e := n.factorization r
  let fs₃ := [(3, 1), (5, a), (7, b)]
  let fs₄ := fs₃ ++ [(p, c)]
  let fs₅ := fs₄ ++ [(q, d)]
  let fs₆ := fs₅ ++ [(r, e)]
  let m₃ := number fs₃
  let m₄ := number fs₄
  let m₅ := number fs₅
  let s₃ := sigma fs₃
  let s₄ := sigma fs₄
  let s₅ := sigma fs₅
  have hcoords : coordinates n = fs₆ := by simp [coordinates, hsort, hthree, fs₆, fs₅, fs₄, fs₃, a, b, c, d, e]
  have hV : PrimeCoordinates fs₆ := hcoords ▸ coordinates_valid n
  have hV₅ : PrimeCoordinates fs₅ := primeCoordinates_left hV
  have hV₄ : PrimeCoordinates fs₄ := primeCoordinates_left hV₅
  have hV₃ : PrimeCoordinates fs₃ := primeCoordinates_left hV₄
  have hnum : number fs₆ = n := by rw [← hcoords]; exact number_coordinates hab.pos.ne'
  have hm₄ : m₄ = m₃ * p ^ c := by
    change number (fs₃ ++ _) = _
    rw [number_append, show number [(p, c)] = p ^ c by simp [number]]
  have hm₅ : m₅ = m₄ * q ^ d := by
    change number (fs₄ ++ _) = _
    rw [number_append, show number [(q, d)] = q ^ d by simp [number]]
  have hm₆ : n = m₅ * r ^ e := by
    rw [← hnum]
    change number (fs₅ ++ _) = _
    rw [number_append, show number [(r, e)] = r ^ e by simp [number]]
  have hs₄ : s₄ = s₃ * powerSum p c := by
    change sigma (fs₃ ++ _) = _
    rw [sigma_append, show sigma [(p, c)] = powerSum p c by simp [sigma]]
  have hs₅ : s₅ = s₄ * powerSum q d := by
    change sigma (fs₄ ++ _) = _
    rw [sigma_append, show sigma [(q, d)] = powerSum q d by simp [sigma]]
  have hloc {x : ℕ × ℕ} (hx : x ∈ fs₆) : Odd x.1 ∧ 0 < x.2 := by
    rw [← hcoords] at hx
    exact coordinates_local hodd hx
  have hp := hV.1 (p, c) (by simp [fs₆, fs₅, fs₄])
  have hq := hV.1 (q, d) (by simp [fs₆, fs₅, fs₄])
  have hr := hV.1 (r, e) (by simp [fs₆, fs₅, fs₄])
  have ⟨hpo, hc⟩ := hloc (x := (p, c)) (by simp [fs₆, fs₅, fs₄])
  have ⟨hqo, hd⟩ := hloc (x := (q, d)) (by simp [fs₆, fs₅, fs₄])
  have ⟨hro, he⟩ := hloc (x := (r, e)) (by simp [fs₆, fs₅, fs₄])
  have ha := (hloc (x := (5, a)) (by simp [fs₆, fs₅, fs₄, fs₃])).2
  have hb := (hloc (x := (7, b)) (by simp [fs₆, fs₅, fs₄, fs₃])).2
  change 0 < a at ha
  change 0 < b at hb
  change 0 < c at hc
  change 0 < d at hd
  change 0 < e at he
  have hqgt : p < q := (List.pairwise_append.mp hV₅.2).2.2 (p, c) (by simp [fs₄]) (q, d) (by simp)
  have hrgt : q < r := (List.pairwise_append.mp hV.2).2.2 (q, d) (by simp [fs₅]) (r, e) (by simp)
  have hpq := addTwo_le_of_odd hpo hqo hqgt
  have hqr := addTwo_le_of_odd hqo hro hrgt
  have hm₃pos : 0 < m₃ := number_pos hV₃.1
  have hm₄pos : 0 < m₄ := number_pos hV₄.1
  have hm₅pos : 0 < m₅ := number_pos hV₅.1
  have hd₃₄ : m₃ ∣ m₄ := hm₄.symm ▸ dvd_mul_right _ _
  have hd₄₅ : m₄ ∣ m₅ := hm₅.symm ▸ dvd_mul_right _ _
  have hd₅₆ : m₅ ∣ n := hm₆.symm ▸ dvd_mul_right _ _
  have hlt₃₄ : m₃ < m₄ := hm₄.symm ▸ lt_mul_prime_pow hp.one_lt hm₃pos hc
  have hlt₄₅ : m₄ < m₅ := hm₅.symm ▸ lt_mul_prime_pow hq.one_lt hm₄pos hd
  have hlt₅₆ : m₅ < n := hm₆.symm ▸ lt_mul_prime_pow hr.one_lt hm₅pos he
  have hD₃ : s₃ < 2 * m₃ := by
    change sigma fs₃ < _
    rw [sigma_correct hV₃]
    exact deficient_sum (hprim _ (Nat.mem_properDivisors.mpr
      ⟨hd₃₄.trans (hd₄₅.trans hd₅₆), hlt₃₄.trans (hlt₄₅.trans hlt₅₆)⟩))
  have hD₄ : s₄ < 2 * m₄ := by
    change sigma fs₄ < _
    rw [sigma_correct hV₄]
    exact deficient_sum (hprim _ (Nat.mem_properDivisors.mpr
      ⟨hd₄₅.trans hd₅₆, hlt₄₅.trans hlt₅₆⟩))
  have hD₅ : s₅ < 2 * m₅ := by
    change sigma fs₅ < _
    rw [sigma_correct hV₅]
    exact deficient_sum (hprim _ (Nat.mem_properDivisors.mpr ⟨hd₅₆, hlt₅₆⟩))
  have hbound₃ : m₃ * number [(p, c), (q, d), (r, e)] < cutoff := by
    change number fs₃ * _ < _
    rw [← number_append, show fs₃ ++ [(p, c), (q, d), (r, e)] = fs₆ from rfl, hnum]
    exact hn
  have hbound₄ : m₄ * number [(q, d), (r, e)] < cutoff := by
    change number fs₄ * _ < _
    rw [← number_append, show fs₄ ++ [(q, d), (r, e)] = fs₆ from rfl, hnum]
    exact hn
  have hbound₅ : m₅ * number [(r, e)] < cutoff := by
    change number fs₅ * _ < _
    rw [← number_append, hnum]
    exact hn
  have hab₃ : 2 * (m₃ * number [(p, c), (q, d), (r, e)]) < s₃ * sigma [(p, c), (q, d), (r, e)] := by
    change 2 * (number fs₃ * _) < sigma fs₃ * _
    rw [← number_append, ← sigma_append, show fs₃ ++ [(p, c), (q, d), (r, e)] = fs₆ from rfl,
      hnum, sigma_correct hV, hnum]
    exact Nat.abundant_iff_sum_divisors.mp hab
  have hab₄ : 2 * (m₄ * number [(q, d), (r, e)]) < s₄ * sigma [(q, d), (r, e)] := by
    change 2 * (number fs₄ * _) < sigma fs₄ * _
    rw [← number_append, ← sigma_append, show fs₄ ++ [(q, d), (r, e)] = fs₆ from rfl,
      hnum, sigma_correct hV, hnum]
    exact Nat.abundant_iff_sum_divisors.mp hab
  have hab₅ : 2 * (m₅ * number [(r, e)]) < s₅ * sigma [(r, e)] := by
    change 2 * (number fs₅ * _) < sigma fs₅ * _
    rw [← number_append, ← sigma_append, hnum, sigma_correct hV, hnum]
    exact Nat.abundant_iff_sum_divisors.mp hab
  have ht₃ : TailFrom p [(p, c), (q, d), (r, e)] := ⟨le_rfl, hc, hpq, hd, hqr, he, trivial⟩
  have ht₄ : TailFrom (p + 2) [(q, d), (r, e)] := ⟨hpq, hd, hqr, he, trivial⟩
  have ht₄' : TailFrom q [(q, d), (r, e)] := ⟨le_rfl, hd, hqr, he, trivial⟩
  have ht₅ : TailFrom (q + 2) [(r, e)] := ⟨hqr, he, trivial⟩
  have hph := tailPrime_le_103 ht₃ hD₃ hbound₃ hab₃ hpo hp
  have hpos₃ := possible_of_tail (by decide : 2 ≤ 11) (tailFrom_mono hpl ht₃) hbound₃ hD₃ hab₃
  have hpos₃' := possible_of_tail (by omega : 2 ≤ p) ht₃ hbound₃ hD₃ hab₃
  have hpos₄ := possible_of_tail (by omega : 2 ≤ p + 2) ht₄ hbound₄ hD₄ hab₄
  have hpos₄' := possible_of_tail hq.two_le ht₄' hbound₄ hD₄ hab₄
  have hpos₅ := possible_of_tail (by omega : 2 ≤ q + 2) ht₅ hbound₅ hD₅ hab₅
  have hsize₄ : (m₃ * (p + 2) ^ 2) * p ^ c < cutoff := by
    rw [show (m₃ * (p + 2) ^ 2) * p ^ c = m₄ * (p + 2) ^ 2 by rw [hm₄]; ac_rfl]
    exact (Nat.mul_le_mul_left m₄ (tailSize (by omega) ht₄)).trans_lt hbound₄
  have hsize₅ : (m₄ * (q + 2)) * q ^ d < cutoff := by
    rw [show (m₄ * (q + 2)) * q ^ d = m₅ * (q + 2) by rw [hm₅]; ac_rfl]
    have hpw := tailSize (by omega : 2 ≤ q + 2) ht₅
    change (q + 2) ^ 1 ≤ number [(r, e)] at hpw
    rw [pow_one] at hpw
    exact (Nat.mul_le_mul_left m₅ hpw).trans_lt hbound₅
  have ha_bound : a ≤ 30 := by
    by_contra! h
    have hdiv : 5 ^ a ∣ n := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hab.pos.ne').mpr le_rfl
    have hlarge := (Nat.pow_le_pow_right (by decide : 0 < (5 : ℕ)) h).trans (Nat.le_of_dvd hab.pos hdiv)
    norm_num at hlarge
    omega
  have hb_bound : b ≤ 24 := by
    by_contra! h
    have hdiv : 7 ^ b ∣ n := ((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization hab.pos.ne').mpr le_rfl
    have hlarge := (Nat.pow_le_pow_right (by decide : 0 < (7 : ℕ)) h).trans (Nat.le_of_dvd hab.pos hdiv)
    norm_num at hlarge
    omega
  have hfreshq : ¬ q ∣ m₄ := hq.coprime_iff_not_dvd.mp (coprime_number hq hV₄.1 (fun x hx =>
    ((List.pairwise_append.mp hV₅.2).2.2 x hx (q, d) (by simp)).ne.symm))
  have hfreshr : ¬ r ∣ m₅ := hr.coprime_iff_not_dvd.mp (coprime_number hr hV₅.1 (fun x hx =>
    ((List.pairwise_append.mp hV.2).2.2 x hx (r, e) (by simp)).ne.symm))
  have h₄ := checkThree_sound (checkedThree a b ha ha_bound hb hb_bound) hp hpo hpl hph hc hpos₃ hpos₃' hsize₄
  rw [← hm₄, ← hs₄] at h₄
  change possible m₄ s₄ (p + 2) 2 = true at hpos₄
  change possible m₄ s₄ q 2 = true at hpos₄'
  change possible m₅ s₅ (q + 2) 1 = true at hpos₅
  have ⟨hCentral, hSmall⟩ := checkFour_sound ha hb hc hd hp hq hpo hqo hpl hph hpq h₄ hV₅ hfreshq
    hpos₄ hpos₄' (hm₅ ▸ hs₅ ▸ hpos₅) hsize₅
  change Central (m₄ * q ^ d) at hCentral
  change smallExcessOk (m₄ * q ^ d) (s₄ * powerSum q d) (q + 2) = true at hSmall
  rw [← hm₅] at hCentral hSmall
  rw [← hs₅] at hSmall
  have h3m₃ : 3 ∣ m₃ := by
    change 3 ∣ 3 ^ 1 * (5 ^ a * (7 ^ b * 1))
    rw [pow_one]
    exact dvd_mul_right _ _
  have h7m₃ : 7 ∣ m₃ := by
    change 7 ∣ 3 ^ 1 * (5 ^ a * (7 ^ b * 1))
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ hb.ne') _) _) _
  have h4s₃ : 4 ∣ s₃ := by
    change 4 ∣ 4 * (powerSum 5 a * (powerSum 7 b * 1))
    exact dvd_mul_right _ _
  have h4s₅ : 4 ∣ s₅ := by
    rw [hs₅, hs₄]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h4s₃ _) _
  have hm₃lo : 105 ≤ m₃ := by
    have ha' : 5 ≤ 5 ^ a := by simpa using Nat.pow_le_pow_right (by decide : 0 < (5 : ℕ)) ha
    have hb' : 7 ≤ 7 ^ b := by simpa using Nat.pow_le_pow_right (by decide : 0 < (7 : ℕ)) hb
    have hh := Nat.mul_le_mul_left 3 (Nat.mul_le_mul ha' hb')
    simpa [m₃, fs₃, number] using hh
  have hp' : 11 ≤ p ^ c := hpl.trans (by simpa using Nat.pow_le_pow_right hp.pos hc)
  have hq' : 13 ≤ q ^ d := (by omega : 13 ≤ q).trans (by simpa using Nat.pow_le_pow_right hq.pos hd)
  have hcore : 15015 ≤ m₅ := by
    rw [hm₅, hm₄]
    exact Nat.mul_le_mul (Nat.mul_le_mul hm₃lo hp') hq'
  have hrmin : 17 ≤ r := by
    have hne : r ≠ 15 := fun hr' => (by decide : ¬ (15 : ℕ).Prime) (hr' ▸ hr)
    have hro' := Nat.odd_iff.mp hro
    change q + 2 ≤ r at hqr
    change p + 2 ≤ q at hpq
    change r % 2 = 1 at hro'
    omega
  have hresult : (m₅ * r ^ e).Pseudoperfect := by
    refine finish_last hcore hr hqr hrmin he hfreshr ?_ (sigma_correct hV₅) h4s₅
      (h3m₃.trans (hd₃₄.trans hd₄₅)) (h7m₃.trans (hd₃₄.trans hd₄₅)) ?_ ?_ ?_ ?_ hCentral hSmall
    · rwa [← hm₆]
    · rwa [← hm₆]
    · rwa [← hm₆]
    · rwa [← hm₆]
    · rwa [← hm₆]
  rwa [← hm₆] at hresult

end OMA.OddWeirdThreeFiveSeven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H1_R1.H1 := by
  exact OMA.OddWeirdThreeFiveSeven.solve
