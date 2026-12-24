import OMAReductions.R_oeis_a359795_R1
import Mathlib

-- Reduction oeis-a359795.R1.H2.R3
-- Credit: @kamijyojapan

/-!
For any nonempty exceptional support t, let r be its least index. When t
has no consecutive elements and its largest index is less than 2r,
no ordinary support s produces the same magnitude. There is no bound on
the cardinality of t or s, and the exclusion holds for either parity.

In a collision the low bits of the two weighted sums force all of t
and its one-step shift into s. Taking at most one element of each pair
already contributes at least the exceptional sum. The terms taking
both elements of a pair then make the ordinary sum strictly larger.

The remaining hypotheses concern consecutive indices (H1) and
separated indices whose span reaches at least twice the minimum (H2).
-/

namespace OMA.R_oeis_a359795_R1_H2_R3
open Finset

def H1 : Prop :=
  ∀ s t : Finset ℕ, Odd s.card → Odd t.card →
    (∃ i ∈ t, i+1 ∈ t) →
    (∑ I ∈ s.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) ≠
      ∑ I ∈ t.powerset, (3 : ℕ).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)

def H2 : Prop :=
  ∀ s t : Finset ℕ, Odd s.card → Odd t.card →
    (∀ i ∈ t, i+1 ∉ t) → (∃ i ∈ t, ∃ j ∈ t, 2*i ≤ j) →
    (∑ I ∈ s.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) ≠
      ∑ I ∈ t.powerset, (3 : ℕ).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)

/-- A term of degree at least two cannot alter any of the lowest 2r+2 bits. -/
theorem quadratic_dvd (I : Finset ℕ) (r : ℕ) (hI : 2 ≤ I.card)
    (hr : ∀ i ∈ I, r ≤ i) : 2 ^ (2 * (r+1)) ∣ ∏ i ∈ I, (2 : ℕ)^(i+1) := by
  rw [prod_pow_eq_pow_sum]
  apply pow_dvd_pow
  calc
    2 * (r+1) ≤ I.card * (r+1) := Nat.mul_le_mul_right _ hI
    _ = ∑ _i ∈ I, (r+1) := by simp
    _ ≤ ∑ i ∈ I, (i+1) := sum_le_sum fun i hi => Nat.succ_le_succ (hr i hi)

theorem sum_of_linear_terms {M : Type*} [AddCommMonoid M] (s : Finset ℕ)
    (g : Finset ℕ → M) (h : ∀ I ⊆ s, 2 ≤ I.card → g I = 0) :
    ∑ I ∈ s.powerset, g I = g ∅ + ∑ i ∈ s, g {i} := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have tail : (∑ I ∈ s.powerset, g (insert a I)) = g {a} := by
      rw [Finset.sum_eq_single ∅]
      · simp
      · intro I hI hne
        have hsub := Finset.mem_powerset.mp hI
        have haI : a ∉ I := fun haI => ha (hsub haI)
        have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        apply h _ (Finset.insert_subset_insert a hsub)
        rw [Finset.card_insert_of_notMem haI]
        omega
      · simp
    rw [sum_powerset_insert ha, tail, ih (fun I hI => h I (hI.trans (subset_insert _ _))),
      sum_insert ha]
    ac_rfl

theorem coefficient_bound (k : ℕ) : (3 : ℕ).ascFactorial k ≤ 3^k * k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.ascFactorial_succ, pow_succ, Nat.factorial_succ]
    calc
      _ ≤ (3+k) * (3^k * k.factorial) := Nat.mul_le_mul_left _ ih
      _ ≤ (3*(k+1)) * (3^k * k.factorial) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

theorem low_bits (s : Finset ℕ) (r : ℕ) (hr : ∀ i ∈ s, r ≤ i) (c : ℕ → ℕ) :
    (∑ I ∈ s.powerset, c I.card * ∏ i ∈ I, 2^(i+1)) ≡
      c 0 + ∑ i ∈ s, c 1 * 2^(i+1) [MOD 2^(2*(r+1))] := by
  let M : ℕ := 2^(2*(r+1))
  let g := fun I : Finset ℕ => ((c I.card * ∏ i ∈ I, 2^(i+1) : ℕ) : ZMod M)
  have hz : ∀ I ⊆ s, 2 ≤ I.card → g I = 0 := by
    intro I hI hcard
    exact (ZMod.natCast_eq_zero_iff _ _).mpr
      (dvd_mul_of_dvd_right (quadratic_dvd I r hcard (fun i hi => hr i (hI hi))) _)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa [g, M] using sum_of_linear_terms s g hz


theorem no_collision_in_window (s₀ t₀ : Finset ℕ) (r₀ : ℕ) (hne₀ : t₀.Nonempty)
    (ht₀ : ∀ i ∈ t₀, r₀ ≤ i ∧ i < 2*r₀) (hg₀ : ∀ i ∈ t₀, i+1 ∉ t₀) :
    (∑ I ∈ s₀.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) ≠
      ∑ I ∈ t₀.powerset, (3 : ℕ).ascFactorial I.card * ∏ i ∈ I, 2^(i+1) := by

  let W (c w : ℕ → ℕ) (s : Finset ℕ) : ℕ :=
    ∑ I ∈ s.powerset, c I.card * ∏ i ∈ I, w i

  let pairs (s : Finset ℕ) : Finset ℕ := s ∪ s.image Nat.succ

  have W_insert (c w : ℕ → ℕ) (a : ℕ) (s : Finset ℕ) (ha : a ∉ s) :
      W c w (insert a s) = W c w s + w a * W (fun k => c (k+1)) w s := by
    unfold W
    rw [sum_powerset_insert ha, mul_sum]
    congr 1
    apply sum_congr rfl
    intro I hI
    have hi : a ∉ I := fun h => ha (mem_powerset.mp hI h)
    rw [card_insert_of_notMem hi, prod_insert hi]
    ring

  have constant_le (c w : ℕ → ℕ) (s : Finset ℕ) : c 0 ≤ W c w s := by
    have h := Finset.single_le_sum (f := fun I : Finset ℕ => c I.card * ∏ i ∈ I, w i)
      (fun _ _ => Nat.zero_le _) (show ∅ ∈ s.powerset by simp)
    simpa [W] using h

  have pair_step (c w : ℕ → ℕ) (a : ℕ) (s : Finset ℕ) (ha : a ∉ s)
      (hg : ∀ i ∈ insert a s, i+1 ∉ insert a s) :
      W c w (pairs (insert a s)) =
        W c w (pairs s) +
        (w a + w (a+1)) * W (fun k => c (k+1)) w (pairs s) +
        w a * w (a+1) * W (fun k => c (k+1+1)) w (pairs s) := by
    have he : pairs (insert a s) = insert (a+1) (insert a (pairs s)) := by
      ext i
      simp [pairs, or_left_comm]
    have h₀ : a ∉ pairs s := by
      intro h
      rcases mem_union.mp h with h | h
      · exact ha h
      · obtain ⟨i, hi, hia⟩ := mem_image.mp h
        exact hg i (mem_insert_of_mem hi) (hia.symm ▸ mem_insert_self a s)
    have h₁ : a+1 ∉ pairs s := by
      intro h
      rcases mem_union.mp h with h | h
      · exact hg a (mem_insert_self a s) (mem_insert_of_mem h)
      · obtain ⟨i, hi, hia⟩ := mem_image.mp h
        exact ha (Nat.succ.inj hia ▸ hi)
    have h₂ : a+1 ∉ insert a (pairs s) := by simp [h₁]
    rw [he, W_insert c w (a+1) _ h₂, W_insert c w a _ h₀,
      W_insert (fun k => c (k+1)) w a (pairs s) h₀]
    ring

  have split_gain (c w : ℕ → ℕ) (s : Finset ℕ) (hg : ∀ i ∈ s, i+1 ∉ s) :
      W c (fun i => w i + w (i+1)) s + ∑ i ∈ s, w i * w (i+1) * c 2 ≤
        W c w (pairs s) := by
    induction s using Finset.induction_on generalizing c with
    | empty => simp [pairs, W]
    | @insert a s ha ih =>
      have hs : ∀ i ∈ s, i+1 ∉ s := fun i hi h => hg i (mem_insert_of_mem hi) (mem_insert_of_mem h)
      have h₀ := ih c hs
      have h₁ := ih (fun k => c (k+1)) hs
      have h₁' : W (fun k => c (k+1)) (fun i => w i + w (i+1)) s ≤
          W (fun k => c (k+1)) w (pairs s) := by omega
      have h₁m := Nat.mul_le_mul_left (w a + w (a+1)) h₁'
      have h₂ := constant_le (fun k => c (k+1+1)) w (pairs s)
      have h₂m := Nat.mul_le_mul_left (w a * w (a+1)) h₂
      norm_num only [Nat.reduceAdd] at h₂m
      rw [pair_step _ _ _ _ ha hg, W_insert _ _ _ _ ha, sum_insert ha]
      omega

  let mask (s : Finset ℕ) : ℕ := ∑ i ∈ s, 2^i

  have test_mask (s : Finset ℕ) (i : ℕ) : (mask s).testBit i = true ↔ i ∈ s := by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset]
    simp [mask]

  have members_below {s t : Finset ℕ} {b : ℕ} (h : mask s ≡ mask t [MOD 2^b])
      {i : ℕ} (hi : i < b) : i ∈ s ↔ i ∈ t := by
    have hb := congrArg (fun n : ℕ => n.testBit i) h
    simp only [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and] at hb
    rw [← test_mask, ← test_mask, hb]

  have mask_pairs (s : Finset ℕ) (hg : ∀ i ∈ s, i+1 ∉ s) : mask (pairs s) = 3 * mask s := by
    have hd : Disjoint s (s.image Nat.succ) := by
      apply Finset.disjoint_left.mpr
      intro j hj hm
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
      exact hg i hi hj
    unfold mask pairs
    rw [sum_union hd, sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    simp_rw [pow_succ, ← Finset.sum_mul]
    omega


  let weight (i : ℕ) := 2^(i+1)
  let A : Finset ℕ → ℕ := W Nat.factorial weight
  let B : Finset ℕ → ℕ := W (Nat.ascFactorial 3) weight

  have linear_mask (s : Finset ℕ) (k : ℕ) :
      (∑ i ∈ s, k * 2^(i+1)) = 2 * (k * mask s) := by
    unfold mask
    simp_rw [pow_succ, ← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
    ring

  have prefix_eq {s t : Finset ℕ} {r : ℕ}
      (hs : ∀ i ∈ s, r ≤ i) (ht : ∀ i ∈ t, r ≤ i)
      (hg : ∀ i ∈ t, i+1 ∉ t) (he : A s = B t)
      {i : ℕ} (hi : i < 2*r+1) : i ∈ s ↔ i ∈ pairs t := by
    have h₁ := low_bits s r hs Nat.factorial
    have h₂ := low_bits t r ht (Nat.ascFactorial 3)
    change A s ≡ _ [MOD _] at h₁
    change B t ≡ _ [MOD _] at h₂
    rw [he] at h₁
    have h := h₁.symm.trans h₂
    rw [linear_mask, linear_mask] at h
    change 1 + 2*(1*mask s) ≡ 1 + 2*(3*mask t) [MOD _] at h
    rw [one_mul, ← mask_pairs t hg] at h
    have h' := Nat.ModEq.add_left_cancel' 1 h
    rw [show 2*(r+1) = (2*r+1)+1 by omega, pow_succ'] at h'
    exact members_below (Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) h') hi

  have strict_of_contains {s t : Finset ℕ} (hne : t.Nonempty)
      (hg : ∀ i ∈ t, i+1 ∉ t) (hsub : pairs t ⊆ s) : B t < A s := by
    have hsg := split_gain Nat.factorial weight t hg
    have hscale (i : ℕ) : weight i + weight (i+1) = 3 * weight i := by
      change 2^(i+1) + 2^((i+1)+1) = 3*2^(i+1)
      rw [pow_succ 2 (i+1)]
      omega
    simp_rw [hscale] at hsg
    have hminor : B t ≤ W Nat.factorial (fun i => 3 * weight i) t := by
      apply sum_le_sum
      intro I _
      rw [prod_mul_distrib, prod_const]
      calc
        _ ≤ (3^I.card * I.card.factorial) * ∏ i ∈ I, weight i :=
          Nat.mul_le_mul_right _ (coefficient_bound I.card)
        _ = _ := by ring
    have hpos : 0 < ∑ i ∈ t, weight i * weight (i+1) * Nat.factorial 2 := by
      obtain ⟨i, hi⟩ := hne
      exact lt_of_lt_of_le (by dsimp [weight]; positivity : 0 < weight i * weight (i+1) * Nat.factorial 2)
        (single_le_sum (f := fun j => weight j * weight (j+1) * Nat.factorial 2)
          (fun _ _ => Nat.zero_le _) hi)
    have hmono : W Nat.factorial weight (pairs t) ≤ A s := by
      apply sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.mpr hsub)
      intros; exact Nat.zero_le _
    omega

  /- No ordinary support, of any size, gives the exceptional value of a separated
  support whose indices lie in [r, 2r-1]. -/
  have no_collision (s t : Finset ℕ) (r : ℕ) (hne : t.Nonempty)
      (ht : ∀ i ∈ t, r ≤ i ∧ i < 2*r) (hg : ∀ i ∈ t, i+1 ∉ t) : A s ≠ B t := by
    intro he
    have hs : ∀ i ∈ s, r ≤ i := by
      intro j hj
      by_contra! hjr
      let m := s.min' ⟨j, hj⟩
      have hm : m ∈ s := s.min'_mem _
      have hmj : m ≤ j := s.min'_le j hj
      have hp := (prefix_eq (r := m) (fun i hi => s.min'_le i hi)
        (fun i hi => by have := (ht i hi).1; omega) hg he (i := m) (by omega)).mp hm
      rcases mem_union.mp hp with h | h
      · have := (ht m h).1; omega
      · obtain ⟨a, ha, ham⟩ := mem_image.mp h
        have := (ht a ha).1; omega
    have hsub : pairs t ⊆ s := by
      intro i hi
      apply (prefix_eq hs (fun j hj => (ht j hj).1) hg he (i := i) ?_).mpr hi
      rcases mem_union.mp hi with h | h
      · have := (ht i h).2; omega
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
        have := (ht j hj).2; omega
    exact (strict_of_contains hne hg hsub).ne' he

  exact no_collision s₀ t₀ r₀ hne₀ ht₀ hg₀

theorem main : H1 → H2 → OMA.R_oeis_a359795_R1.H2 := by
  intro h₁ h₂ s t hs ht
  by_cases ha : ∃ i ∈ t, i+1 ∈ t
  · exact h₁ s t hs ht ha
  have hg : ∀ i ∈ t, i+1 ∉ t := fun i hi hi' => ha ⟨i, hi, hi'⟩
  by_cases hw : ∃ i ∈ t, ∃ j ∈ t, 2*i ≤ j
  · exact h₂ s t hs ht hg hw
  have hn : t.Nonempty := by
    by_contra! h
    simp [h] at ht
  let r := t.min' hn
  apply no_collision_in_window s t r hn _ hg
  intro j hj
  exact ⟨t.min'_le j hj, lt_of_not_ge (fun h => hw ⟨r, t.min'_mem hn, j, hj, h⟩)⟩

end OMA.R_oeis_a359795_R1_H2_R3
