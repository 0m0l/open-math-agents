import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1

/-!
A segmented version of Hercher's square-divisor sieve
(arXiv:2411.01964, Section 3, Theorem 5). A bit at position `j`
marks an odd value `2 * (base + j) + 1` divisible by an odd
square with base at least 5. A single mask serves the first five shifts, which suffice on the verified interval.
-/

namespace OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1_H2_R1

private def first (base d : Nat) : Nat :=
  (d / 2 + d - base % d) % d

private def progression (base width p : Nat) : List Nat :=
  let d := p * p
  (List.range (width / d + 1)).filterMap fun k =>
    let j := first base d + k * d
    if j < width then some j else none

private theorem first_spec {base d j : Nat} (hd : 0 < d) (odd : d % 2 = 1)
    (divides : d ∣ 2 * (base + j) + 1) : j % d = first base d := by
  have remBound := Nat.mod_lt (base + j) hd
  have baseBound := Nat.mod_lt base hd
  have remDiv : d ∣ 2 * ((base + j) % d) + 1 := by
    have decomp := Nat.mod_add_div (base + j) d
    have h : d ∣ 2 * (d * ((base + j) / d)) := by
      rw [Nat.mul_left_comm]
      exact dvd_mul_right _ _
    have eq : (2 * (base + j) + 1) - 2 * (d * ((base + j) / d)) =
        2 * ((base + j) % d) + 1 := by omega
    rw [← eq]
    exact Nat.dvd_sub divides h
  obtain ⟨q, hq⟩ := remDiv
  have two : 2 * ((base + j) % d) + 1 < 2 * d := by omega
  have qpos : 0 < q := by by_contra! h; simp [show q = 0 by omega] at hq
  have qlt : q < 2 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left d h
    omega
  have rem : (base + j) % d = d / 2 := by
    rw [show q = 1 by omega, Nat.mul_one] at hq
    omega
  have firstRem : (base + first base d) % d = d / 2 := by
    unfold first
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
      show base % d + (d / 2 + d - base % d) = d / 2 + d by omega]
    simp [Nat.mod_eq_of_lt (show d / 2 < d by omega)]
  exact Nat.ModEq.add_left_cancel' base (show (base + j) % d = (base + first base d) % d by
    rw [rem, firstRem]) |>.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ hd))

private theorem mem_progression {base width p j : Nat}
    (odd : Odd p) (ltWidth : j < width) (divides : p ^ 2 ∣ 2 * (base + j) + 1) :
    j ∈ progression base width p := by
  let d := p * p
  have dh : 0 < d := Nat.mul_pos (by obtain ⟨k,h⟩ := odd; omega)
    (by obtain ⟨k,h⟩ := odd; omega)
  have dodd : d % 2 = 1 := by
    change (p * p) % 2 = 1
    rw [Nat.mul_mod, Nat.odd_iff.mp odd]
  have rem := first_spec dh dodd (by simpa only [pow_two] using divides)
  have jval : first base d + j / d * d = j := by
    rw [← rem, Nat.mul_comm (j / d)]
    exact Nat.mod_add_div _ _
  unfold progression
  apply List.mem_filterMap.mpr
  refine ⟨j / d, List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ltWidth.le)), ?_⟩
  change (if first base d + j / d * d < width then some (first base d + j / d * d) else none) = some j
  simp [jval, ltWidth]

private def addBit (mask j : Nat) : Nat := mask ||| (1 <<< j)

private def sieve (base width limit : Nat) : Nat :=
  (List.range limit).foldl
    (fun mask k => (progression base width (2 * k + 5)).foldl addBit mask) 0

private theorem keepOrMem (l : List Nat) (acc j : Nat)
    (covered : acc.testBit j = true ∨ j ∈ l) : (l.foldl addBit acc).testBit j = true := by
  induction l generalizing acc with
  | nil => exact covered.resolve_right (by simp)
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    rcases covered with h | h
    · left; simp [addBit, Nat.testBit_or, h]
    · rcases List.mem_cons.mp h with rfl | h
      · left; simp [addBit, Nat.testBit_or, Nat.testBit_shiftLeft]
      · exact Or.inr h

private theorem sieve_cover {base width limit p j : Nat}
    (hp : Odd p) (pmin : 5 ≤ p) (pmax : p < 2 * limit + 5) (hj : j < width)
    (hdiv : p ^ 2 ∣ 2 * (base + j) + 1) : (sieve base width limit).testBit j = true := by
  let target := (p - 5) / 2
  have pval : 2 * target + 5 = p := by
    obtain ⟨k, hk⟩ := hp
    dsimp [target]
    omega
  have targetBound : target < limit := by omega
  have generalized (l : List Nat) (acc : Nat)
      (condition : acc.testBit j = true ∨ target ∈ l) :
      (l.foldl (fun m k => (progression base width (2*k+5)).foldl addBit m) acc).testBit j = true := by
    induction l generalizing acc with
    | nil => exact condition.resolve_right (by simp)
    | cons x xs ih =>
      simp only [List.foldl_cons]
      apply ih
      rcases condition with prev | member
      · exact Or.inl (keepOrMem _ _ _ (Or.inl prev))
      · rcases List.mem_cons.mp member with rfl | later
        · left
          apply keepOrMem
          right
          rw [pval]
          exact mem_progression hp hj hdiv
        · exact Or.inr later
  exact generalized _ _ (Or.inr (List.mem_range.mpr targetBound))

private def shift (i : Nat) : Nat := 16 - 2 ^ i

private def intersect (width mask : Nat) : Nat :=
  (List.range 5).foldl (fun m i => m &&& (mask >>> shift i)) (2 ^ width - 1)

private theorem intersect_cover {width mask j : Nat} (hj : j < width)
    (hits : ∀ i : Fin 5, mask.testBit (j + shift i.val) = true) :
    (intersect width mask).testBit j = true := by
  have keep (l : List Nat) (acc : Nat) (ok : acc.testBit j = true)
      (bounded : ∀ k ∈ l, k < 5) :
      (l.foldl (fun m k => m &&& (mask >>> shift k)) acc).testBit j = true := by
    induction l generalizing acc with
    | nil => exact ok
    | cons k ks ih =>
      apply ih
      · simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
        exact ⟨ok, by simpa only [Nat.add_comm] using hits ⟨k, bounded k (by simp)⟩⟩
      · exact fun k hk => bounded k (by simp [hk])
  apply keep
  · simp [hj]
  · exact fun k hk => List.mem_range.mp hk

private def width : Nat := 65536
private def start (b : Nat) : Nat := 2 ^ 29 + b * width - 16
private def rejected (b : Nat) : Nat :=
  intersect width (sieve (start b) (width + 16) 16392)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checked (b : Fin 8) : rejected b.val = 0 := by
  fin_cases b <;> decide +kernel

private theorem block {n b : Nat} (odd : Odd n) (lo : 2 ^ 29 + b * width ≤ n / 2)
    (hi : n / 2 < 2 ^ 29 + (b + 1) * width)
    (bound : n < 2 ^ 30 + 2 ^ 20)
    (cert : rejected b = 0) (p : Fin 5 → Nat)
    (hp : ∀ i, (p i).Prime ∧ 3 < p i ∧ p i ^ 2 ∣ n - 2 ^ (i.val + 1)) :
    False := by
  let j := n / 2 - (2 ^ 29 + b * width)
  have hj : j < width := by dsimp [j]; rw [Nat.add_mul, one_mul] at hi; omega
  have nval : n = 2 * (2 ^ 29 + b * width + j) + 1 := by
    obtain ⟨k, hk⟩ := odd
    dsimp [j]
    omega
  have hit (i : Fin 5) :
      (sieve (start b) (width + 16) 16392).testBit (j + shift i.val) = true := by
    obtain ⟨prime, min, divides⟩ := hp i
    have notTwo : p i ≠ 2 := by omega
    have oddp := prime.odd_of_ne_two notTwo
    have lowP : 5 ≤ p i := by obtain ⟨k,h⟩ := oddp; omega
    have iBound : (2 : Nat) ^ i.val ≤ 16 :=
      (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show i.val ≤ 4 from by omega)).trans (by decide)
    have hshift : 2 ^ (i.val + 1) ≤ 32 := by rw [pow_succ]; omega
    have pc : p i < 2 * 16392 + 5 := by
      have sq := Nat.le_of_dvd (show 0 < n - 2 ^ (i.val + 1) by omega) divides
      have sqN := sq.trans (Nat.sub_le _ _)
      by_contra! nh
      have hs := Nat.pow_le_pow_left nh 2
      omega
    have equiv : 2 * (start b + (j + shift i.val)) + 1 = n - 2 ^ (i.val + 1) := by
      unfold start shift
      rw [pow_succ]
      omega
    have fits : j + shift i.val < width + 16 :=
      Nat.add_lt_add_of_lt_of_le hj (Nat.sub_le _ _)
    exact sieve_cover oddp lowP pc fits (equiv.symm ▸ divides)
  have h := intersect_cover hj hit
  change (rejected b).testBit j = true at h
  simp [cert] at h

/-- On the checked prefix every odd multiple of three needs only one of
the powers `2, 4, 8, 16, 32` to leave a squarefree difference. -/
theorem verifiedPrefix {n : Nat} (odd : Odd n) (lo : 2 ^ 30 < n)
    (hi : n < 2 ^ 30 + 2 ^ 20) (three : 3 ∣ n) :
    ∃ i : Fin 5, Squarefree (n - 2 ^ (i.val + 1)) := by
  by_contra! absent
  have divisors (i : Fin 5) :
      ∃ p : Nat, p.Prime ∧ 3 < p ∧ p ^ 2 ∣ n - 2 ^ (i.val + 1) := by
    have h := absent i
    rw [Nat.squarefree_iff_prime_squarefree] at h
    push Not at h
    obtain ⟨p, prime, divides⟩ := h
    have divides : p ^ 2 ∣ n - 2 ^ (i.val + 1) := by simpa only [pow_two] using divides
    have small : (2 : Nat) ^ (i.val + 1) ≤ 32 :=
      (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show i.val + 1 ≤ 5 by omega)).trans (by decide)
    have restore : n - 2 ^ (i.val + 1) + 2 ^ (i.val + 1) = n := Nat.sub_add_cancel (by omega)
    have pd : p ∣ n - 2 ^ (i.val + 1) := (dvd_pow_self p (by decide : 2 ≠ 0)).trans divides
    have above : 3 < p := by
      have two := prime.two_le
      by_contra! below
      rcases (show p = 2 ∨ p = 3 by omega) with rfl | rfl
      · have dn : 2 ∣ n - 2 ^ (i.val + 1) + 2 ^ (i.val + 1) :=
          Nat.dvd_add pd (dvd_pow_self 2 (Nat.succ_ne_zero i.val))
        rw [restore] at dn
        exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr dn)
      · have dt := (Nat.dvd_add_iff_right pd).mpr (restore.symm ▸ three)
        exact (by decide : ¬ (3 : Nat) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow dt)
    exact ⟨p, prime, above, divides⟩
  choose p hp using divisors
  let b := (n / 2 - 2 ^ 29) / width
  have left := Nat.div_mul_le_self (n / 2 - 2 ^ 29) width
  have right := Nat.mod_add_div (n / 2 - 2 ^ 29) width
  have rem := Nat.mod_lt (n / 2 - 2 ^ 29) (show 0 < width by decide)
  have hb : b < 8 := by unfold b width; omega
  have bLeft : 2 ^ 29 + b * width ≤ n / 2 := by unfold b width at *; omega
  have bRight : n / 2 < 2 ^ 29 + (b + 1) * width := by
    rw [Nat.add_mul, one_mul]
    rw [Nat.mul_comm width] at right
    unfold b width at *
    omega
  exact block odd bLeft bRight hi (checked ⟨b, hb⟩) p hp

/-- Remaining odd multiples of three below the midpoint of the original power-of-two range. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 30 + 2 ^ 20 ≤ n → n < 2 ^ 40 → 3 ∣ n →
    ∀ p : Fin 13 → ℕ, Function.Injective p →
      (∀ i, (p i).Prime ∧ 3 < p i ∧ p i < 2 ^ 25 ∧ p i ^ 2 ∣ n - 2 ^ (i.val + 1)) →
      False

/-- Remaining odd multiples of three at and above the intermediate bound. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 40 ≤ n → n < 2 ^ 50 → 3 ∣ n →
    ∀ p : Fin 13 → ℕ, Function.Injective p →
      (∀ i, (p i).Prime ∧ 3 < p i ∧ p i < 2 ^ 25 ∧ p i ^ 2 ∣ n - 2 ^ (i.val + 1)) →
      False

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1.H2 := by
  intro mid high n odd lo hi three p inj hp
  by_cases before : n < 2 ^ 30 + 2 ^ 20
  · obtain ⟨i, hs⟩ := verifiedPrefix odd lo before three
    let j : Fin 13 := ⟨i.val, i.isLt.trans (by decide)⟩
    exact (Nat.squarefree_iff_prime_squarefree.mp hs (p j) (hp j).1)
      (by simpa only [pow_two] using (hp j).2.2.2)
  by_cases h : n < 2 ^ 40
  · exact mid n odd (by omega) h three p inj hp
  · exact high n odd (by omega) hi three p inj hp

end OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1_H2_R1
