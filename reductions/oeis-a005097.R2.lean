import OMAStatements.S_oeis_a005097

-- Credit: @teamwong111

/-!
The reflection a ↦ n − a pairs the odd integers 2a + 1 and 2(n − a) + 1.
Subtract the function G, supported on the reduced classes modulo three,
from the scaled prime indicator F. Expansion gives a linear prime count
and the centered correlation H2. The bound in H1 controls the linear
count, and H2 then forces the original pair count to be positive.
H1 is Corollary 1.6 of Bennett et al. specialized to
modulus three. H2 is the outstanding pointwise estimate.
-/
namespace OMA.R_oeis_a005097_R2

open Finset OMA.S_oeis_a005097

/-- Bennett, Martin, O'Bryant and Rechnitzer, Explicit bounds for primes in
arithmetic progressions, Corollary 1.6 at modulus 3 (so 50q² = 450). -/
def H1 : Prop :=
  ∀ (x r : ℕ), 450 ≤ x → (r = 1 ∨ r = 2) →
    (x : ℝ) / (2 * Real.log x) <
      (((Icc 1 x).filter (fun p => p.Prime ∧ p % 3 = r)).card : ℝ)

/-- One-sided bound on the reflected correlation after subtracting a
modulo-three approximation from the scaled indicator of primality. -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n →
  let F := fun a : ℕ => if (2 * a + 1).Prime then ((2 * n + 2).log2 : ℤ) else 0
  let G := fun a : ℕ => if (2 * a + 1) % 3 ≠ 0 then (4 : ℤ) else 0
  0 - 4 * ((n - 1 : ℕ) : ℤ) ≤
    ∑ a ∈ Icc 1 (n - 1), (F a - G a) * (F (n - a) - G (n - a))

lemma linear_le_two_pow (k : ℕ) (hk : 9 ≤ k) :
    32 * k + 4 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

theorem wheel_bound_of_counts {n : ℕ} (hn : 226 ≤ n) {s A B : ℝ}
    (hs : s = 1 ∨ s = 2)
    (hA : s * ((2 * (n : ℝ) - 1) / (2 * Real.log (2 * (n : ℝ) - 1)) - 1) ≤ A)
    (hB : B ≤ s * (((n : ℝ) - 1) / 3 + 1)) :
    (n : ℝ) - 1 + 4 * B < 2 * (Nat.log2 (2 * n + 2) : ℝ) * A := by
  let k := Nat.log2 (2 * n + 2)
  let x := 2 * (n : ℝ) - 1
  let m := (n : ℝ) - 1
  change s * (x / (2 * Real.log x) - 1) ≤ A at hA
  change B ≤ s * (m / 3 + 1) at hB
  change m + 4 * B < 2 * (k : ℝ) * A
  have hpos : 2 * n + 2 ≠ 0 := by omega
  have hk : 8 ≤ k := (Nat.le_log2 hpos).2 (by norm_num; omega)
  have hklow := Nat.log2_self_le hpos
  change 2 ^ k ≤ 2 * n + 2 at hklow
  have hkbound : 16 * k + 1 ≤ n := by
    by_cases hk9 : 9 ≤ k
    · have := linear_le_two_pow k hk9
      omega
    · omega
  have hkr : (8 : ℝ) ≤ k := by exact_mod_cast hk
  have hkb : 16 * (k : ℝ) ≤ m := by
    have h : 16 * (k : ℝ) + 1 ≤ n := by exact_mod_cast hkbound
    dsimp [m]
    linarith
  have hnr : (226 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : 225 ≤ m := by dsimp [m]; linarith
  have hxm : x = 2 * m + 1 := by dsimp [x, m]; ring
  have hx : 1 < x := by linarith
  have hp : 2 * n + 2 < 2 ^ (k + 1) := Nat.lt_log2_self
  have hpr : 2 * (n : ℝ) + 2 < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hp
  have hlog := Real.log_lt_log (lt_trans zero_lt_one hx)
    (show x < (2 : ℝ) ^ (k + 1) by dsimp [x]; linarith)
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
  have hlog2 : Real.log 2 < 7 / 10 := by linarith only [Real.log_two_lt_d9]
  have hlog' := mul_lt_mul_of_pos_left hlog2 (show 0 < (k : ℝ) + 1 by positivity)
  have hlogpos := Real.log_pos hx
  have hratio : (5 : ℝ) / 4 ≤ k / Real.log x := by
    apply (le_div_iff₀ hlogpos).2
    linarith only [hlog, hlog', hkr]
  have hprime := mul_le_mul_of_nonneg_right hratio (show 0 ≤ x by linarith)
  have hscaled : s * ((k : ℝ) / Real.log x * x - 2 * k) ≤ 2 * (k : ℝ) * A := calc
    _ = 2 * (k : ℝ) * (s * (x / (2 * Real.log x) - 1)) := by
      field_simp [ne_of_gt hlogpos]
    _ ≤ _ := mul_le_mul_of_nonneg_left hA (by positivity)
  rcases hs with rfl | rfl <;> linarith only [hscaled, hB, hprime, hkb, hxm, hm]

lemma residue_counts (H : H1) (n : ℕ) (hn : 226 ≤ n) :
    let A := (Icc 1 (n - 1)).filter fun a =>
      (2 * a + 1).Prime ∧ (2 * (n - a) + 1) % 3 ≠ 0
    let B := (Icc 1 (n - 1)).filter fun a =>
      (2 * a + 1) % 3 ≠ 0 ∧ (2 * (n - a) + 1) % 3 ≠ 0
    ∃ s : ℕ, (s = 1 ∨ s = 2) ∧
      s * (((2 * n - 1 : ℕ) : ℝ) / (2 * Real.log ((2 * n - 1 : ℕ) : ℝ)) - 1) ≤ (A.card : ℝ) ∧
      (B.card : ℝ) ≤ s * (((n - 1 : ℕ) : ℝ) / 3 + 1) := by
  let indices (n j : ℕ) : Finset ℕ :=
    (Icc 1 (n - 1)).filter fun a => a % 3 = j

  let primeIndices (n j : ℕ) : Finset ℕ :=
    (indices n j).filter fun a => (2 * a + 1).Prime

  let A (n : ℕ) : Finset ℕ :=
    (Icc 1 (n - 1)).filter fun a =>
      (2 * a + 1).Prime ∧ (2 * (n - a) + 1) % 3 ≠ 0

  let B (n : ℕ) : Finset ℕ :=
    (Icc 1 (n - 1)).filter fun a =>
      (2 * a + 1) % 3 ≠ 0 ∧ (2 * (n - a) + 1) % 3 ≠ 0

  have survives_iff (a : ℕ) : (2 * a + 1) % 3 ≠ 0 ↔ a % 3 ≠ 1 := by
    rw [Nat.add_mod, Nat.mul_mod]
    have h : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases h with h | h | h <;> rw [h] <;> decide

  have residues_sum (n a : ℕ) (ha : a ≤ n) :
      (a % 3 + (n - a) % 3) % 3 = n % 3 := by
    rw [← Nat.add_mod, Nat.add_sub_of_le ha]

  have index_upper (n j : ℕ) :
      ((indices n j).card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / 3 + 1 := by
    have h : (indices n j).card ≤ (range ((n - 1) / 3 + 1)).card := by
      apply card_le_card_of_injOn (· / 3)
      · intro a ha
        simp only [Finset.mem_coe, indices, mem_filter, mem_Icc, mem_range] at * 
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_coe, indices, mem_filter, mem_Icc] at * 
        change a / 3 = b / 3 at hab
        omega
    rw [card_range] at h
    have h' : 3 * (indices n j).card ≤ n - 1 + 3 := by omega
    have hr : (3 : ℝ) * (indices n j).card ≤ ((n - 1 : ℕ) : ℝ) + 3 := by exact_mod_cast h'
    linarith

  have prime_index_lower (H : H1) (n j r : ℕ) (hn : 226 ≤ n)
      (hj : (j = 0 ∧ r = 1) ∨ (j = 2 ∧ r = 2)) :
      ((2 * n - 1 : ℕ) : ℝ) / (2 * Real.log ((2 * n - 1 : ℕ) : ℝ)) - 1 ≤ 
        ((primeIndices n j).card : ℝ) := by
    let S := (Icc 1 (2 * n - 1)).filter (fun p => p.Prime ∧ p % 3 = r)
    let T := primeIndices n j
    have hsub : S ⊆ insert 2 (T.image (fun a => 2 * a + 1)) := by
      intro p hp
      obtain ⟨⟨_, hpx⟩, hpp, hpr⟩ := (show (1 ≤ p ∧ p ≤ 2 * n - 1) ∧ p.Prime ∧ p % 3 = r by
        simpa only [S, mem_filter, mem_Icc] using hp)
      rcases hpp.eq_two_or_odd with rfl | ho
      · exact mem_insert_self _ _
      · have hform : 2 * (p / 2) + 1 = p := by omega
        apply mem_insert_of_mem
        apply mem_image.mpr
        refine ⟨p / 2, ?_, hform⟩
        have hp2 := hpp.two_le
        simp only [T, primeIndices, indices, mem_filter, mem_Icc, hform]
        refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, hpp⟩
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hcard : S.card ≤ T.card + 1 :=
      (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))
    have hcard' : (S.card : ℝ) ≤ (T.card : ℝ) + 1 := by exact_mod_cast hcard
    have hmain : ((2 * n - 1 : ℕ) : ℝ) / (2 * Real.log ((2 * n - 1 : ℕ) : ℝ)) < (S.card : ℝ) :=
      H _ r (by omega) (by rcases hj with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h])
    change _ ≤ (T.card : ℝ)
    linarith

  have prime_subset (n j : ℕ)
      (h : (n % 3 = 0 ∧ j = 0) ∨ (n % 3 = 1 ∧ j = 2) ∨ (n % 3 = 2 ∧ (j = 0 ∨ j = 2))) :
      primeIndices n j ⊆ A n := by
    intro a ha
    simp only [primeIndices, indices, A, mem_filter, mem_Icc] at * 
    refine ⟨ha.1.1, ha.2, ?_⟩
    omega

  have two_subsets (n : ℕ) (h : n % 3 = 2) :
      (primeIndices n 0).card + (primeIndices n 2).card ≤ (A n).card := by
    have hd : Disjoint (primeIndices n 0) (primeIndices n 2) := by
      apply disjoint_left.mpr
      intro a ha hb
      simp only [primeIndices, indices, mem_filter] at * 
      omega
    rw [← card_union_of_disjoint hd]
    exact card_le_card (union_subset (prime_subset n 0 (by omega)) (prime_subset n 2 (by omega)))
  have p0 := prime_index_lower H n 0 1 hn (by decide)
  have p2 := prime_index_lower H n 2 2 hn (by decide)
  have res : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases res with h | h | h
  · refine ⟨1, by decide, ?_, ?_⟩
    · simp only [Nat.cast_one, one_mul]
      exact p0.trans (by exact_mod_cast card_le_card (prime_subset n 0 (by omega)))
    · have hs : B n ⊆ indices n 0 := by
        intro a ha
        simp only [B, indices, mem_filter, mem_Icc] at * 
        have hu := (survives_iff a).mp ha.2.1
        have hv := (survives_iff (n - a)).mp ha.2.2
        have hs := residues_sum n a (by omega)
        exact ⟨ha.1, by omega⟩
      simp only [Nat.cast_one, one_mul]
      exact (by exact_mod_cast card_le_card hs : ((B n).card : ℝ) ≤ (indices n 0).card).trans
        (index_upper n 0)
  · refine ⟨1, by decide, ?_, ?_⟩
    · simp only [Nat.cast_one, one_mul]
      exact p2.trans (by exact_mod_cast card_le_card (prime_subset n 2 (by omega)))
    · have hs : B n ⊆ indices n 2 := by
        intro a ha
        simp only [B, indices, mem_filter, mem_Icc] at * 
        have hu := (survives_iff a).mp ha.2.1
        have hv := (survives_iff (n - a)).mp ha.2.2
        have hs := residues_sum n a (by omega)
        exact ⟨ha.1, by omega⟩
      simp only [Nat.cast_one, one_mul]
      exact (by exact_mod_cast card_le_card hs : ((B n).card : ℝ) ≤ (indices n 2).card).trans
        (index_upper n 2)
  · refine ⟨2, by decide, ?_, ?_⟩
    · have hi : ((primeIndices n 0).card : ℝ) + (primeIndices n 2).card ≤ (A n).card := by
        exact_mod_cast two_subsets n h
      push_cast
      linarith
    · have hs : B n ⊆ indices n 0 ∪ indices n 2 := by
        intro a ha
        simp only [B, indices, mem_filter, mem_union, mem_Icc] at * 
        by_cases hz : a % 3 = 0
        · exact Or.inl ⟨ha.1, hz⟩
        · exact Or.inr ⟨ha.1, by omega⟩
      have hs' : ((B n).card : ℝ) ≤ (indices n 0).card + (indices n 2).card := by
        exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
      push_cast
      linarith [index_upper n 0, index_upper n 2]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
lemma finite_counts (n : ℕ) (hn : 6 ≤ n) (upper : n ≤ 225) :
    let I := Icc 1 (n - 1)
    let U := fun a : ℕ => (2 * a + 1) % 3 ≠ 0
    let A := I.filter fun a => (2 * a + 1).Prime ∧ U (n - a)
    let B := I.filter fun a => U a ∧ U (n - a)
    n - 1 + 4 * B.card < 2 * (2 * n + 2).log2 * A.card := by
  let W := fun k : ℕ =>
    let I := Icc 1 (k - 1)
    let U := fun a : ℕ => (2 * a + 1) % 3 ≠ 0
    let A := I.filter fun a => (2 * a + 1).Prime ∧ U (k - a)
    let B := I.filter fun a => U a ∧ U (k - a)
    k - 1 + 4 * B.card < 2 * (2 * k + 2).log2 * A.card
  have casesChecked : ∀ i : Fin 220, W (i.val + 6) := by
    dsimp only [W]
    decide
  let i : Fin 220 := ⟨n - 6, by omega⟩
  exact (show i.val + 6 = n from by dsimp [i]; omega) ▸ casesChecked i

lemma reflect_cross (n : ℕ) (F G : ℕ → ℤ) :
    ∑ a ∈ Icc 1 (n - 1), G a * F (n - a) =
      ∑ a ∈ Icc 1 (n - 1), F a * G (n - a) := by
  have closed (a : ℕ) (ha : a ∈ Icc 1 (n - 1)) : n - a ∈ Icc 1 (n - 1) := by
    simp only [mem_Icc] at *
    omega
  have inv (a : ℕ) (ha : a ∈ Icc 1 (n - 1)) : n - (n - a) = a := by
    simp only [mem_Icc] at ha
    omega
  exact sum_nbij' (n - ·) (n - ·) closed closed inv inv
    (fun a ha => by rw [inv a ha, mul_comm])

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005097.main := by
  intro linear corr n hn
  by_cases large : 6 ≤ n
  · let I := Icc 1 (n - 1)
    let P := fun a : ℕ => (2 * a + 1).Prime
    let U := fun a : ℕ => (2 * a + 1) % 3 ≠ 0
    let L : ℤ := (2 * n + 2).log2
    let F := fun a : ℕ => if P a then L else 0
    let G := fun a : ℕ => if U a then (4 : ℤ) else 0
    let A := I.filter fun a => P a ∧ U (n - a)
    let B := I.filter fun a => U a ∧ U (n - a)
    have hlin : n - 1 + 4 * B.card < 2 * (2 * n + 2).log2 * A.card := by
      by_cases lower : 226 ≤ n
      · obtain ⟨s, hs, ha, hb⟩ := residue_counts linear n lower
        have hx : 1 ≤ 2 * n := by omega
        have hm : 1 ≤ n := by omega
        push_cast [Nat.cast_sub hx, Nat.cast_sub hm] at ha hb
        have hsr : (s : ℝ) = 1 ∨ (s : ℝ) = 2 := by
          rcases hs with rfl | rfl <;> simp
        have bound := wheel_bound_of_counts lower hsr ha hb
        change (n : ℝ) - 1 + 4 * (B.card : ℝ) <
          2 * ((2 * n + 2).log2 : ℝ) * (A.card : ℝ) at bound
        rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hm] at bound
        exact_mod_cast bound
      · exact finite_counts n large (by omega)
    have hcounts : ((n - 1 : ℕ) : ℤ) + 4 * (B.card : ℤ) <
        2 * L * (A.card : ℤ) := by
      dsimp only [L]
      exact_mod_cast hlin
    have cross : ∑ a ∈ I, F a * G (n - a) = 4 * L * (A.card : ℤ) := by
      rw [show (A.card : ℤ) = ∑ a ∈ I, if P a ∧ U (n - a) then (1 : ℤ) else 0
        from natCast_card_filter _ _, mul_sum]
      apply sum_congr rfl
      intro a _
      by_cases hp : P a <;> by_cases hu : U (n - a) <;> simp [F, G, hp, hu, mul_comm]
    have model : ∑ a ∈ I, G a * G (n - a) = 16 * (B.card : ℤ) := by
      rw [show (B.card : ℤ) = ∑ a ∈ I, if U a ∧ U (n - a) then (1 : ℤ) else 0
        from natCast_card_filter _ _, mul_sum]
      apply sum_congr rfl
      intro a _
      by_cases hu : U a <;> by_cases hv : U (n - a) <;> norm_num [G, hu, hv]
    have hc : -(4 * ((n - 1 : ℕ) : ℤ)) ≤
        ∑ a ∈ I, (F a - G a) * (F (n - a) - G (n - a)) := by simpa only [zero_sub] using corr n large
    simp only [sub_mul, mul_sub, sum_sub_distrib] at hc
    rw [reflect_cross n F G, cross, model] at hc
    have pos : 0 < ∑ a ∈ I, F a * F (n - a) := by linarith
    by_contra none
    have zero : ∑ a ∈ I, F a * F (n - a) = 0 := by
      apply sum_eq_zero
      intro a ha
      obtain ⟨lo, hi⟩ := mem_Icc.mp ha
      by_cases hp : P a
      · have hq : ¬ P (n - a) := fun hq =>
          none ⟨a, n - a, ⟨lo, hp⟩, ⟨by omega, hq⟩, by omega⟩
        simp [F, hq]
      · simp [F, hp]
    omega
  · have small : n ≤ 5 := by omega
    interval_cases n
    · exact ⟨1, 1, by unfold inA005097; decide⟩
    · exact ⟨1, 2, by unfold inA005097; decide⟩
    · exact ⟨2, 2, by unfold inA005097; decide⟩
    · exact ⟨2, 3, by unfold inA005097; decide⟩

end OMA.R_oeis_a005097_R2
