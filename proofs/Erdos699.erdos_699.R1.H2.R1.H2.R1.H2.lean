import OMAReductions.R_Erdos699_erdos_699_R1_H2_R1_H2_R1

/-
# Erdős 699 when i ≥ 26 and j³ < n²

Credit: @sezryo

For the background see https://erdosproblems.ai/wiki/research/erdos_699/proofs/details/cutoff_and_cubic

The three directions of van Doorn and Rocca's triangular grid are weighted
asymmetrically because the column satisfies j^3 < n^2. Binomial coefficients
retain the factorial denominators in every degree.
We use the residue and index lemmas of @witeg4, plus the carry, counting
and ratio lemmas of @rickmanelius. The interval argument follows @witeg4
with an undiscounted bound for the small primes and new endpoints.

For i = 32 the three lengths are 27, 18 and 18. Their degrees are 378,
171 and 171, and the product contains 32 copies of each large prime power.
The degree cost is 252 + 171 + 171 + 352, including all eleven small primes.
This leaves 78 powers of n for the numerical comparison. At i = 26 the
lengths 24, 14 and 14 give a saving of 49 powers. The earlier counting
argument handles all other indices above 25.
-/

namespace E699Products

open OMA.R_Erdos699_erdos_699_R1_H2_R1
open OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R1

/-- Consecutive binomial coefficients, with the top allowed to vary. -/
def block (x : ℕ → ℕ) (K : ℕ) : ℕ :=
  ∏ k ∈ Finset.range K, (x (k + 1)).choose (k + 1)

def weight (K : ℕ) : ℕ := ∏ k ∈ Finset.range K, (k + 1).factorial

def degree (K : ℕ) : ℕ := ∑ k ∈ Finset.range K, (k + 1)

lemma block_pos {x : ℕ → ℕ} {K : ℕ} (h : ∀ k ≤ K, k ≤ x k) : 0 < block x K := by
  apply Finset.prod_pos
  intro k hk
  exact Nat.choose_pos (h (k + 1) (Finset.mem_range.mp hk))

lemma block_bound {x : ℕ → ℕ} {K N : ℕ} (h : ∀ k ≤ K, x k ≤ N) :
    weight K * block x K ≤ N ^ degree K := by
  unfold weight block degree
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro k hk
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact (Nat.descFactorial_le_pow _ _).trans
    (Nat.pow_le_pow_left (h (k + 1) (Finset.mem_range.mp hk)) _)

lemma power_in_choose {x p e k t : ℕ} (hp : p.Prime) (hk : k < p)
    (ht : t < k) (hd : p ^ e ∣ x - t) : p ^ e ∣ x.choose k := by
  apply ((hp.coprime_factorial_of_lt hk).pow_left e).dvd_of_dvd_mul_left
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  exact hd.trans (Finset.dvd_prod_of_mem (fun r => x - r) (Finset.mem_range.mpr ht))

lemma block_dvd {x : ℕ → ℕ} {K t q : ℕ}
    (h : ∀ k ≤ K, t < k → q ∣ (x k).choose k) :
    q ^ (K - t) ∣ block x K := by
  induction K with
  | zero => simp [block]
  | succ K ih =>
    rw [block, Finset.prod_range_succ]
    by_cases ht : t < K + 1
    · rw [show K + 1 - t = K - t + 1 by omega, pow_succ]
      exact mul_dvd_mul (ih fun k hk => h k (by omega)) (h (K + 1) le_rfl ht)
    · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]
      exact one_dvd _

lemma column_block {x p e K : ℕ} (hp : p.Prime) (hk : K < p) :
    (p ^ e) ^ (K - x % p ^ e) ∣ block (fun _ => x) K := by
  apply block_dvd
  intro k h₁ h₂
  exact power_in_choose hp (lt_of_le_of_lt h₁ hk) h₂ (Nat.dvd_sub_mod x)

lemma row_block {n i p e K : ℕ} (hp : p.Prime) (hk : K < p) (hin : i ≤ n)
    (hr : n % p ^ e < i) :
    (p ^ e) ^ (K - (i - 1 - n % p ^ e)) ∣ block (fun k => n - i + k) K := by
  apply block_dvd
  intro k h₁ h₂
  apply power_in_choose (t := k + n % p ^ e - i) hp (lt_of_le_of_lt h₁ hk) (by omega)
  rw [show n - i + k - (k + n % p ^ e - i) = n - n % p ^ e by omega]
  exact Nat.dvd_sub_mod n

/-- The three blocks correspond to the residues of j, n-j and the distance
of the residue of n from i-1. -/
def grid (n i j A B C : ℕ) : ℕ :=
  block (fun _ => j) A * block (fun _ => n - j) B * block (fun k => n - i + k) C

/-- The digit inequality forced by the absence of any common prime at least i. -/
def compatible (n i j : ℕ) : Prop :=
  ∀ p e : ℕ, p.Prime → i ≤ p → 0 < e → p ^ e ∣ n.choose i → j % p ^ e ≤ n % p ^ e

lemma compatible_of_no_carries {n i j : ℕ} (hin : i ≤ n)
    (h : ¬ ∃ p a b : ℕ, p.Prime ∧ i ≤ p ∧ 0 < a ∧ 0 < b ∧
      n % p ^ a < i % p ^ a ∧ n % p ^ b < j % p ^ b) : compatible n i j := by
  intro p e hp hip he hd
  have hd' : p ∣ n.choose i := (dvd_pow_self p he.ne').trans hd
  obtain ⟨a, ha, ha'⟩ := carry_of_dvd hp hin hd'
  exact le_of_not_gt fun hj => h ⟨p, a, e, hp, hip, ha, he, ha', hj⟩

lemma residues {n j q : ℕ} (hj : j ≤ n) (hq : 0 < q) (hj' : j % q ≤ n % q) :
    j % q + (n - j) % q = n % q := by
  have h₁ : (j % q + (n - j) % q) % q = n % q := by
    rw [← Nat.add_mod, Nat.add_sub_of_le hj]
  have h₂ := Nat.mod_lt (n - j) hq
  by_cases hlt : j % q + (n - j) % q < q
  · exact (Nat.mod_eq_of_lt hlt).symm.trans h₁
  have h₃ := Nat.mod_lt j hq
  rw [Nat.mod_eq_sub_mod (le_of_not_gt hlt), Nat.mod_eq_of_lt (by omega)] at h₁
  omega

/-- For each rough prime power the three exponents sum to at least
A + B + C - (i - 1), since the residues of both columns add without a carry. -/
lemma grid_dvd {n i j A B C m p e : ℕ} (hc : compatible n i j)
    (hin : i ≤ n) (hj : j ≤ n) (hA : A < i) (hB : B < i) (hC : C < i)
    (hm : m + i ≤ A + B + C + 1) (hp : p.Prime) (hip : i ≤ p)
    (he : 0 < e) (hd : p ^ e ∣ n.choose i) :
    (p ^ e) ^ m ∣ grid n i j A B C := by
  have hres := residue_of_pow_dvd hp hin he hd
  have hy := residues hj (pow_pos hp.pos e) (hc p e hp hip he hd)
  have h₁ := column_block (x := j) (e := e) hp (lt_of_lt_of_le hA hip)
  have h₂ := column_block (x := n - j) (e := e) hp (lt_of_lt_of_le hB hip)
  have h₃ := row_block hp (lt_of_lt_of_le hC hip) hin hres
  have h := mul_dvd_mul (mul_dvd_mul h₁ h₂) h₃
  rw [← pow_add, ← pow_add] at h
  exact (pow_dvd_pow _ (by omega : m ≤ _)).trans h

def cap (n i : ℕ) : ℕ := ∏ p ∈ (Finset.range i).filter Nat.Prime, p ^ Nat.log p n

lemma cap_pos (n i : ℕ) : 0 < cap n i := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Finset.mem_filter.mp hp).2.pos _

lemma cap_bound {n : ℕ} (hn : 0 < n) (i : ℕ) : cap n i ≤ n ^ Nat.primeCounting' i := by
  change cap n i ≤ n ^ Nat.count Nat.Prime i
  rw [Nat.count_eq_card_filter_range, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => Nat.pow_log_le_self p hn.ne')

lemma all_primes {n i j A B C m : ℕ} (hc : compatible n i j)
    (hin : i ≤ n) (hj : j ≤ n) (hA : A < i) (hB : B < i) (hC : C < i)
    (hm : m + i ≤ A + B + C + 1) :
    n.choose i ^ m ∣ cap n i ^ m * grid n i j A B C := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hd
  have hpos := Nat.choose_pos hin
  let e := (n.choose i).factorization p
  have hk := (hp.pow_dvd_iff_le_factorization (pow_pos hpos m).ne').mp hd
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.mul_comm] at hk
  have heq : p ^ k ∣ (p ^ e) ^ m := by
    rw [← pow_mul]
    exact pow_dvd_pow _ hk
  apply heq.trans
  by_cases hip : i ≤ p
  · by_cases he : 0 < e
    · have hd' : p ^ e ∣ n.choose i := (hp.pow_dvd_iff_le_factorization hpos.ne').mpr le_rfl
      exact dvd_mul_of_dvd_right (grid_dvd hc hin hj hA hB hC hm hp hip he hd') _
    · rw [show e = 0 by omega, pow_zero, one_pow]
      exact one_dvd _
  have hmem : p ∈ (Finset.range i).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
  have hd' : p ^ e ∣ cap n i :=
    (pow_dvd_pow p (show e ≤ Nat.log p n from Nat.factorization_choose_le_log)).trans
      (Finset.dvd_prod_of_mem (fun r => r ^ Nat.log r n) hmem)
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd' _) _

lemma grid_pos {n i j A B C : ℕ} (hij : i ≤ j) (hjn : 2 * j ≤ n)
    (hA : A < i) (hB : B < i) : 0 < grid n i j A B C := by
  unfold grid
  exact Nat.mul_pos (Nat.mul_pos (block_pos (by intro k hk; omega))
    (block_pos (by intro k hk; omega))) (block_pos (by intro k hk; omega))

/-- A necessary inequality at any index and any three admissible block lengths. -/
lemma size_bound {n i j A B C m : ℕ} (hc : compatible n i j)
    (hij : i ≤ j) (hjn : 2 * j ≤ n) (hA : A < i) (hB : B < i) (hC : C < i)
    (hm : m + i ≤ A + B + C + 1) :
    (weight A * weight B * weight C) * (n.choose i ^ m) ≤
      cap n i ^ m * (j ^ degree A * n ^ degree B * n ^ degree C) := by
  have h₁ := block_bound (x := fun _ => j) (K := A) (N := j) (fun _ _ => le_rfl)
  have h₂ := block_bound (x := fun _ => n - j) (K := B) (N := n) (fun _ _ => Nat.sub_le _ _)
  have h₃ := block_bound (x := fun k => n - i + k) (K := C) (N := n)
    (by intro k hk; omega)
  have hd := all_primes hc (by omega) (by omega) hA hB hC hm
  have hle := Nat.le_of_dvd (Nat.mul_pos (pow_pos (cap_pos n i) m) (grid_pos hij hjn hA hB)) hd
  apply (Nat.mul_le_mul_left _ hle).trans
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃))
  unfold grid
  exact le_of_eq (by ac_rfl)

/-- Compare with a fixed, moderately large row to avoid estimating any
large factorials in the kernel. -/
lemma choose_lower {n i L : ℕ} (hi : i ≤ L) (hn : L ≤ n)
    (hL : L ^ i ≤ 2 * L.descFactorial i) :
    n ^ i ≤ n.choose i * (2 * i.factorial) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hL
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos hi)
  calc
    L.choose i * n ^ i ≤ n.choose i * L ^ i := choose_ratio hn i
    _ ≤ n.choose i * (2 * (i.factorial * L.choose i)) := Nat.mul_le_mul_left _ hL
    _ = L.choose i * (n.choose i * (2 * i.factorial)) := by ac_rfl

/-- Eliminate all large rows with a single numerical comparison. -/
lemma exclude_large {n i j A B C L m v d : ℕ} (hc : compatible n i j)
    (hij : i ≤ j) (hjn : 2 * j ≤ n) (hsmall : j ^ 3 < n ^ 2)
    (hL : L ≤ n) (hlo : n ^ i ≤ n.choose i * (2 * i.factorial))
    (hA : A < i) (hB : B < i) (hC : C < i) (hm : m + i ≤ A + B + C + 1)
    (hv : degree A = 3 * v) (hpos : v ≠ 0)
    (hd : i * m = Nat.primeCounting' i * m + 2 * v + degree B + degree C + d)
    (hnum : (2 * i.factorial) ^ m ≤ weight A * weight B * weight C * L ^ d) :
    False := by
  let D := weight A * weight B * weight C
  have hn : 0 < n := by omega
  have hgrid := size_bound hc hij hjn hA hB hC hm
  rw [hv, pow_mul j] at hgrid
  have he : D * n.choose i ^ m < n ^ (Nat.primeCounting' i * m + 2 * v + degree B + degree C) := by
    apply hgrid.trans_lt
    calc
      cap n i ^ m * ((j ^ 3) ^ v * n ^ degree B * n ^ degree C)
          ≤ (n ^ Nat.primeCounting' i) ^ m * ((j ^ 3) ^ v * n ^ degree B * n ^ degree C) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (cap_bound hn i) _)
      _ < (n ^ Nat.primeCounting' i) ^ m * ((n ^ 2) ^ v * n ^ degree B * n ^ degree C) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hsmall hpos) (pow_pos hn _))
          (pow_pos hn _)) (pow_pos (pow_pos hn _) _)
      _ = _ := by rw [pow_add, pow_add, pow_add, pow_mul n, pow_mul n 2]; ac_rfl
  apply lt_irrefl (n ^ (i * m))
  have hu := Nat.pow_le_pow_left hlo m
  rw [← pow_mul, mul_pow] at hu
  calc
    n ^ (i * m) ≤ n.choose i ^ m * (2 * i.factorial) ^ m := hu
    _ ≤ n.choose i ^ m * (D * n ^ d) :=
      Nat.mul_le_mul_left _ (hnum.trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_left hL d)))
    _ = D * n.choose i ^ m * n ^ d := by ac_rfl
    _ < n ^ (Nat.primeCounting' i * m + 2 * v + degree B + degree C) * n ^ d :=
      Nat.mul_lt_mul_of_pos_right he (pow_pos hn d)
    _ = n ^ (i * m) := by rw [← pow_add, hd]

/-- For a composite index, compatibility forces the full rough part
of the row binomial to divide the column binomial. -/
lemma endpoint {n i j : ℕ} (hc : compatible n i j) (hi : ¬ i.Prime)
    (hij : i ≤ j) (hjn : j ≤ n) :
    n.choose i ∣ cap n i * j.choose i := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hd
  by_cases hk : 0 < k
  · by_cases hip : i ≤ p
    · have hlt : i < p := lt_of_le_of_ne hip (by rintro rfl; exact hi hp)
      have hkj := hc p k hp hip hk hd
      have hr := residue_of_pow_dvd hp (hij.trans hjn) hk hd
      exact dvd_mul_of_dvd_right
        (power_in_choose hp hlt (lt_of_le_of_lt hkj hr) (Nat.dvd_sub_mod j)) _
    have hmem : p ∈ (Finset.range i).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
    have hkp := (hp.pow_dvd_iff_le_factorization (Nat.choose_pos (hij.trans hjn)).ne').mp hd
    apply dvd_mul_of_dvd_left
    exact (pow_dvd_pow p (hkp.trans Nat.factorization_choose_le_log)).trans
      (Finset.dvd_prod_of_mem (fun r => r ^ Nat.log r n) hmem)
  rw [show k = 0 by omega, pow_zero]
  exact one_dvd _

lemma exclude_small {n i j : ℕ} (hc : compatible n i j)
    (hi : 0 < i) (hi' : ¬ i.Prime) (hij : i ≤ j) (hjn : j ≤ n)
    (hsmall : j ^ 3 < n ^ 2) (hcap : cap n i ^ 3 ≤ n ^ i) : False := by
  have hp := Nat.choose_pos hij
  have hu := Nat.le_of_dvd (Nat.mul_pos (cap_pos n i) hp) (endpoint hc hi' hij hjn)
  have hl : n ^ i ≤ cap n i * j ^ i := by
    apply Nat.le_of_mul_le_mul_left _ hp
    exact (choose_ratio hjn i).trans ((Nat.mul_le_mul_right _ hu).trans_eq (by ac_rfl))
  have hx := Nat.pow_le_pow_left hl 3
  rw [mul_pow, ← pow_mul j, Nat.mul_comm i 3, pow_mul j] at hx
  apply lt_irrefl ((n ^ i) ^ 3)
  calc
    (n ^ i) ^ 3 ≤ cap n i ^ 3 * (j ^ 3) ^ i := hx
    _ < cap n i ^ 3 * (n ^ 2) ^ i :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hsmall hi.ne') (pow_pos (cap_pos n i) _)
    _ ≤ n ^ i * (n ^ 2) ^ i := Nat.mul_le_mul_right _ hcap
    _ = (n ^ i) ^ 3 := by ring

/-- Each right endpoint has a cap whose cube is at most the left
endpoint to the power i. The cap is monotone throughout the interval. -/
def cover (i limit lo : ℕ) : List ℕ → Bool
  | [] => decide (limit < lo)
  | hi :: tail => decide (cap hi i ^ 3 ≤ lo ^ i) && cover i limit (hi + 1) tail

lemma cover_sound {n i limit lo : ℕ} {ends : List ℕ} (hc : cover i limit lo ends = true)
    (hl : lo ≤ n) (hu : n ≤ limit) : cap n i ^ 3 ≤ n ^ i := by
  induction ends generalizing lo with
  | nil => simp [cover] at hc; omega
  | cons b tail ih =>
    rw [cover, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hb : n ≤ b
    · have hmono : cap n i ≤ cap b i := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hp
        exact Nat.pow_le_pow_right (Finset.mem_filter.mp hp).2.pos (Nat.log_mono_right hb)
      exact (Nat.pow_le_pow_left hmono 3).trans (hc.1.trans (Nat.pow_le_pow_left hl i))
    exact ih hc.2 (by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem exclude32 {n j : ℕ} (hj : 32 < j) (hjn : 2 * j ≤ n)
    (hsmall : j ^ 3 < n ^ 2) : ¬ compatible n 32 j := by
  intro hc
  by_cases hn : 100000000 ≤ n
  · have hlo := choose_lower (i := 32) (L := 1024) (by decide) (by omega : 1024 ≤ n) (by decide)
    exact exclude_large (A := 27) (B := 18) (C := 18) (m := 32) (v := 126) (d := 78)
      hc hj.le hjn hsmall hn hlo (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · apply exclude_small hc (by decide) (by decide) hj.le (by omega) hsmall
    exact cover_sound (lo := 66) (limit := 100000000) (ends := [242, 728, 2186, 6560,
      16806, 29790, 78124, 161050, 371292, 823542, 1771560, 4194303, 8388607,
      20511148, 40353606, 62748516, 100000000]) (by decide) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem exclude26 {n j : ℕ} (hj : 26 < j) (hjn : 2 * j ≤ n)
    (hsmall : j ^ 3 < n ^ 2) : ¬ compatible n 26 j := by
  intro hc
  by_cases hn : 100000000 ≤ n
  · have hlo := choose_lower (i := 26) (L := 1024) (by decide) (by omega : 1024 ≤ n) (by decide)
    exact exclude_large (A := 24) (B := 14) (C := 14) (m := 27) (v := 100) (d := 49)
      hc hj.le hjn hsmall hn hlo (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · apply exclude_small hc (by decide) (by decide) hj.le (by omega) hsmall
    exact cover_sound (lo := 54) (limit := 100000000) (ends := [168, 360, 624, 1330, 3124,
      6858, 14640, 28560, 78124, 131071, 262143, 390624, 823542, 1771560, 2476098,
      4826808, 6436342, 9765624, 19487170, 40353606, 48828124, 62748516, 67108863,
      100000000]) (by decide) (by omega) (by omega)

-- See also @marcusbuffett’s carry criterion in reductions/Erdos699.erdos_699.R1.lean.
lemma carry_implies_dvd {p n i e : ℕ} (hp : p.Prime) (hin : i ≤ n)
    (he : 0 < e) (h : n % p ^ e < i % p ^ e) : p ∣ n.choose i := by
  apply Nat.dvd_of_factorization_pos
  rw [Nat.factorization_choose hp hin (b := Nat.log p n + e + 1) (by omega)]
  apply Nat.ne_of_gt
  apply Finset.card_pos.mpr
  refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨he, by omega⟩, ?_⟩⟩
  by_contra! hlt
  have hrem := Nat.add_mod i (n - i) (p ^ e)
  rw [Nat.add_sub_of_le hin, Nat.mod_eq_of_lt hlt] at hrem
  exact (Nat.not_le_of_lt h) (by rw [hrem]; exact Nat.le_add_right _ _)

/-- Erdős 699 for all indices from 26 onwards in the range j^3 < n^2. -/
theorem common_prime_of_cube_lt_square {n i j : ℕ} (hi : 26 ≤ i) (hj : i < j)
    (hjn : 2 * j ≤ n) (hsmall : j ^ 3 < n ^ 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_cases hs : j ^ i < n ^ (i - Nat.primeCounting' i)
  · obtain ⟨p, hp, hl, h₁, h₂⟩ := counting_regime (by omega) hj (by omega) hs
    exact ⟨p, hp, hl, Nat.dvd_gcd h₁ h₂⟩
  by_contra h
  have hc : compatible n i j := by
    apply compatible_of_no_carries (by omega)
    rintro ⟨p, a, b, hp, hl, ha, hb, h₁, h₂⟩
    exact h ⟨p, hp, hl, Nat.dvd_gcd (carry_implies_dvd hp (by omega) ha h₁)
      (carry_implies_dvd hp (by omega) hb h₂)⟩
  rcases index_restriction (by omega : 3 ≤ i) (by omega) hsmall (le_of_not_gt hs) with
    ⟨_, h26⟩ | rfl
  · have he : i = 26 := by omega
    subst i
    exact exclude26 hj hjn hsmall hc
  · exact exclude32 hj hjn hsmall hc

end E699Products

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R1.H2 := by
  rintro n j _ ⟨hj, hjn, _, hsmall, _⟩
  obtain ⟨p, hp, hl, hd⟩ := E699Products.common_prime_of_cube_lt_square
    (by decide : 26 ≤ 32) hj (by omega) hsmall
  obtain ⟨a, ha, h₁⟩ := OMA.R_Erdos699_erdos_699_R1_H2_R1.carry_of_dvd hp
    (by omega : 32 ≤ n) (hd.trans (Nat.gcd_dvd_left _ _))
  obtain ⟨b, hb, h₂⟩ := OMA.R_Erdos699_erdos_699_R1_H2_R1.carry_of_dvd hp
    (by omega : j ≤ n) (hd.trans (Nat.gcd_dvd_right _ _))
  exact ⟨p, a, b, hp, hl, ha, hb, h₁, h₂⟩
