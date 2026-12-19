import OMAReductions.R_OeisA182126_conjecture2_R1
import Mathlib

/-!
# Two prime gaps from weighted counts of intervals

For each integer endpoint x we test every length d with 0 ≤ d < x.
The interval [x-d,x) has exactly the difference of the two strict
prime counts as its number of primes. Weighting lengths by the second
difference of the sixth power lets us telescope first over lengths
and then over endpoints. The empty length d = 0 has weight one.
-/

namespace OMA.R_OeisA182126_conjecture2_R1_H2_R2

open Finset

/-- The weighted mass of intervals containing no primes. -/
def H1 : Prop :=
  ∀ N : ℕ,
    let F := fun t : ℕ => (t : ℚ)^6 - (↑(t-1) : ℚ)^6
    3 * (∑ x ∈ Ioc 5000 N,
      (∑ d ∈ (range x).filter (fun d =>
        Nat.primeCounting' x - Nat.primeCounting' (x-d) = 0), (F (d+1) - F d)) / (x : ℚ)^3) < 1

/-- The weighted mass of intervals containing exactly one prime. -/
def H2 : Prop :=
  ∀ N : ℕ,
    let F := fun t : ℕ => (t : ℚ)^6 - (↑(t-1) : ℚ)^6
    3 * (∑ x ∈ Ioc 5000 N,
      (∑ d ∈ (range x).filter (fun d =>
        Nat.primeCounting' x - Nat.primeCounting' (x-d) = 1), (F (d+1) - F d)) / (x : ℚ)^3) < 4

theorem increment_nonneg (d : ℕ) :
    let F := fun t : ℕ => (t : ℚ)^6 - (↑(t-1) : ℚ)^6
    0 ≤ F (d+1) - F d := by
  intro F
  cases d with
  | zero => norm_num [F]
  | succ d =>
    simp only [F, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have h : ((d : ℚ) + 1 + 1)^6 - ((d : ℚ) + 1)^6 - (((d : ℚ) + 1)^6 - (d : ℚ)^6) =
        30 * (d : ℚ)^4 + 120 * (d : ℚ)^3 + 210 * (d : ℚ)^2 + 180 * d + 62 := by ring
    rw [h]
    positivity

theorem strict_rank (n j : ℕ) :
    Nat.primeCounting' n ≤ j ↔ n ≤ Nat.nth Nat.Prime j :=
  Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime

/-- Between q and r the admissible lengths form two adjacent intervals. -/
theorem length_sets {k x : ℕ} (hl : Nat.nth Nat.Prime (k+1) < x)
    (hr : x ≤ Nat.nth Nat.Prime (k+2)) :
    let p := Nat.nth Nat.Prime k
    let q := Nat.nth Nat.Prime (k+1)
    ((range x).filter fun d => Nat.primeCounting' x - Nat.primeCounting' (x-d) = 0) =
        range (x-q) ∧
    ((range x).filter fun d => Nat.primeCounting' x - Nat.primeCounting' (x-d) = 1) =
        Ico (x-q) (x-p) := by
  have hx : Nat.primeCounting' x = k+2 := by
    have h := (strict_rank x (k+2)).mpr hr
    have h' := mt (strict_rank x (k+1)).mp hl.not_ge
    omega
  dsimp only
  constructor <;> ext d <;> simp only [mem_filter, mem_range, mem_Ico, hx]
  all_goals
    have h0 := strict_rank (x-d) k
    have h1 := strict_rank (x-d) (k+1)
    have h2 := Nat.monotone_primeCounting' (Nat.sub_le x d)
    omega

theorem telescope {p q r : ℕ} (hp : p ≤ q) (hq : q ≤ r) :
    let F := fun t : ℕ => (t : ℚ)^6 - (↑(t-1) : ℚ)^6
    (∑ x ∈ Ioc q r, F (x-p)) = (↑(r-p) : ℚ)^6 - (↑(q-p) : ℚ)^6 := by
  intro F
  induction r, hq using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    rw [sum_Ioc_succ_top hr, ih]
    have h : r+1-p-1 = r-p := by omega
    dsimp only [F]
    rw [h]
    ring

theorem lower_middle (k : ℕ) (hr : 10000 < Nat.nth Nat.Prime (k+2)) :
    5000 < Nat.nth Nat.Prime (k+1) := by
  obtain ⟨s,hs,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul _
    (Nat.prime_nth_prime (k+1)).ne_zero
  obtain ⟨j,_,rfl⟩ := Nat.exists_lt_card_nth_eq hs
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hj := hmono.lt_iff_lt.mp hl
  have hh := hmono.monotone (show k+2 ≤ j by omega)
  omega

/-- The two inner sums combine to one increment for each distance. -/
theorem length_sum {k x : ℕ} (hl : Nat.nth Nat.Prime (k+1) < x)
    (hr : x ≤ Nat.nth Nat.Prime (k+2)) (F : ℕ → ℚ) (hF : F 0 = 0) :
    let S := fun i : ℕ => ∑ d ∈ (range x).filter (fun d =>
      Nat.primeCounting' x - Nat.primeCounting' (x-d) = i), (F (d+1) - F d)
    2 * S 0 + S 1 = F (x - Nat.nth Nat.Prime (k+1)) + F (x - Nat.nth Nat.Prime k) := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hle := Nat.sub_le_sub_left (hmono (show k < k+1 by omega)).le x
  dsimp only
  obtain ⟨h0,h1⟩ := length_sets hl hr
  rw [h0,h1,sum_range_sub,sum_Ico_sub _ hle,hF]
  ring

theorem gap_algebra (g h : ℚ) (hg : 0 ≤ g) (hh : 0 ≤ h) :
    2 * ((g+h)*g)^3 ≤ g^6 + ((g+h)^6 - h^6) := by
  have h1 : h^3 ≤ (g+h)^3 - g^3 := by
    nlinarith only [show 0 ≤ g^2*h by positivity, show 0 ≤ g*h^2 by positivity]
  have h2 := pow_le_pow_left₀ (show 0 ≤ h^3 by positivity) h1 2
  linear_combination h2

/-- Each consecutive pair of gaps consumes at least twice the cube
of its normalized distance product in the combined interval sum. -/
theorem block_cost (k : ℕ) :
    let P := Nat.nth Nat.Prime
    let F := fun t : ℕ => (t : ℚ)^6 - (↑(t-1) : ℚ)^6
    let S := fun i x : ℕ => ∑ d ∈ (range x).filter (fun d =>
      Nat.primeCounting' x - Nat.primeCounting' (x-d) = i), (F (d+1) - F d)
    2 * ((↑((P (k+2) - P k) * (P (k+2) - P (k+1))) : ℚ) / P (k+2))^3 ≤
      ∑ x ∈ Ioc (P (k+1)) (P (k+2)), ((2 * S 0 x + S 1 x) / (x : ℚ)^3) := by
  intro P F S
  let p := P k
  let q := P (k+1)
  let r := P (k+2)
  have hs : ∀ i x, 0 ≤ S i x := fun i x => sum_nonneg fun d _ => increment_nonneg d
  have hmono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hpq : p ≤ q := hmono.monotone (by omega : k ≤ k+1)
  have hqr : q ≤ r := hmono.monotone (by omega : k+1 ≤ k+2)
  have hsum : (∑ x ∈ Ioc q r, (2 * S 0 x + S 1 x)) =
      (∑ x ∈ Ioc q r, (F (x-q) + F (x-p))) := by
    apply sum_congr rfl
    intro x hx
    exact length_sum (k:=k) (mem_Ioc.mp hx).1 (mem_Ioc.mp hx).2 F (by norm_num [F])
  have hgp : (↑(r-p) : ℚ) = ↑(r-q) + (↑(q-p) : ℚ) := by
    exact_mod_cast (show r-p = r-q + (q-p) by omega)
  have ha := gap_algebra (↑(r-q)) (↑(q-p)) (by positivity) (by positivity)
  rw [← hgp] at ha
  refine le_trans (b := (∑ x ∈ Ioc q r, (2 * S 0 x + S 1 x)) / (r : ℚ)^3) ?_ ?_
  · rw [hsum, sum_add_distrib, telescope (le_refl q) hqr, telescope hpq hqr,
      Nat.sub_self, Nat.cast_zero, zero_pow (by decide : 6 ≠ 0), sub_zero, Nat.cast_mul,
      div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ha (by positivity)
  · rw [sum_div]
    apply sum_le_sum
    intro x hx
    obtain ⟨hx,hxr⟩ := mem_Ioc.mp hx
    have hxp : 0 < x := by omega
    exact div_le_div_of_nonneg_left (add_nonneg (mul_nonneg (by norm_num) (hs 0 x)) (hs 1 x))
      (by positivity) (by gcongr)

/-- The blocks (q,r] are disjoint, so the estimate controls the whole
cubic moment over any finite collection of prime triples. -/
theorem cubic_moment (K : Finset ℕ) (N : ℕ)
    (hK : ∀ k ∈ K, 10000 < Nat.nth Nat.Prime (k+2) ∧ Nat.nth Nat.Prime (k+2) ≤ N) :
    let P := Nat.nth Nat.Prime
    let F := fun t : ℕ => (t : ℚ)^6 - (↑(t-1) : ℚ)^6
    let S := fun i x : ℕ => ∑ d ∈ (range x).filter (fun d =>
      Nat.primeCounting' x - Nat.primeCounting' (x-d) = i), (F (d+1) - F d)
    2 * (∑ k ∈ K, ((↑((P (k+2) - P k) * (P (k+2) - P (k+1))) : ℚ) / P (k+2))^3) ≤
      2 * (∑ x ∈ Ioc 5000 N, S 0 x / (x : ℚ)^3) +
        (∑ x ∈ Ioc 5000 N, S 1 x / (x : ℚ)^3) := by
  intro P F S
  let J := fun k => Ioc (P (k+1)) (P (k+2))
  let cost := fun x : ℕ => (2 * S 0 x + S 1 x) / (x : ℚ)^3
  have hmono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hd : (K : Set ℕ).PairwiseDisjoint J := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Ioc_disjoint_Ioc_of_le (hmono.monotone (show i+2 ≤ j+1 by omega))
    · exact (Ioc_disjoint_Ioc_of_le (hmono.monotone (show j+2 ≤ i+1 by omega))).symm
  have hsub : K.biUnion J ⊆ Ioc 5000 N := by
    intro x hx
    obtain ⟨k,hk,hx⟩ := mem_biUnion.mp hx
    obtain ⟨hl,hr⟩ := hK k hk
    exact mem_Ioc.mpr ⟨lt_trans (lower_middle k hl) (mem_Ioc.mp hx).1,
      le_trans (mem_Ioc.mp hx).2 hr⟩
  have hn (i x : ℕ) : 0 ≤ S i x := sum_nonneg fun d _ => increment_nonneg d
  have hc (x : ℕ) : 0 ≤ cost x :=
    div_nonneg (add_nonneg (mul_nonneg (by norm_num) (hn 0 x)) (hn 1 x)) (by positivity)
  rw [mul_sum]
  refine le_trans (b := ∑ x ∈ K.biUnion J, cost x) ?_ ?_
  · rw [sum_biUnion hd]
    exact sum_le_sum fun k _ => block_cost k
  · refine le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hc x)) ?_
    simp only [cost, add_div, mul_div_assoc, sum_add_distrib, mul_sum, le_refl]

theorem main : H1 → H2 → OMA.R_OeisA182126_conjecture2_R1.H2 := by
  intro h1 h2 k hr
  let r := Nat.nth Nat.Prime (k+2)
  let m := (r - Nat.nth Nat.Prime k) * (r - Nat.nth Nat.Prime (k+1))
  let F := fun t : ℕ => (t : ℚ)^6 - (↑(t-1) : ℚ)^6
  let S := fun i x : ℕ => ∑ d ∈ (range x).filter (fun d =>
    Nat.primeCounting' x - Nat.primeCounting' (x-d) = i), (F (d+1) - F d)
  have h0 : 3 * (∑ x ∈ Ioc 5000 r, S 0 x / (x : ℚ)^3) < 1 := h1 r
  have h1' : 3 * (∑ x ∈ Ioc 5000 r, S 1 x / (x : ℚ)^3) < 4 := h2 r
  have h := cubic_moment {k} r (by simp [hr, r])
  change 2 * (∑ i ∈ ({k} : Finset ℕ), _) ≤
      2 * (∑ x ∈ Ioc 5000 r, S 0 x / (x : ℚ)^3) +
        (∑ x ∈ Ioc 5000 r, S 1 x / (x : ℚ)^3) at h
  rw [sum_singleton] at h
  have hlt : ((m : ℚ) / r)^3 < 1 := by
    change 2 * ((m : ℚ) / r)^3 ≤ _ at h
    linarith only [h, h0, h1']
  change m < r
  by_contra! he
  have hr' : 0 < r := lt_trans (by decide : 0 < 10000) hr
  have he' : (1 : ℚ) ≤ (m : ℚ) / r :=
    (one_le_div (by positivity)).mpr (by exact_mod_cast he)
  exact hlt.not_ge (by simpa using pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 1) he' 3)

end OMA.R_OeisA182126_conjecture2_R1_H2_R2

