import OMAReductions.R_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
One step of the orbit pulls the collision energy on residues `1` modulo `8` back one level.

For `m ≥ 3`, `f x % 2 ^ m` depends only on `x % 2 ^ (m + 1)`. If `f x ≡ 1 [MOD 8]` then
`x % 16` is `0`, `6` or `11`, and inside one of these classes the map `x ↦ f x % 2 ^ m` is
injective on residues modulo `2 ^ (m + 1)`. Since `u 0 = 2` is not `1` modulo `8`, every visit of
the orbit to a class `s` with `s % 8 = 1` modulo `2 ^ m` comes from a visit, one step earlier, to
one of at most three classes modulo `2 ^ (m + 1)`. Cauchy-Schwarz then gives
`2 ^ m * Σ N(m, s)^2 ≤ (3 / 2) * Σ_c 2 ^ (m + 1) * Σ_{r % 16 = c} N(m + 1, r)^2`.

`H1`, `H2`, `H3` : the normalized collision energy of the orbit on the residues `0`, `6`, `11`
modulo `16` is bounded, uniformly in the level for large `K`.

All three steps hold for the invariant law of the map (energies `1/36`, `1/36`, `1/9`) and agree
with the orbit numerically. They concern the single orbit of `2` and remain open here.
-/

namespace OMA.R_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open OMA.S_mse_158293 Filter Topology Finset

/-- Bounded collision energy on residues `0` modulo `16`. -/
def H1 : Prop := ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, ∀ᶠ K : ℕ in atTop,
  ((2 ^ m : ℕ) : ℝ) *
    (∑ r ∈ (range (2 ^ m)).filter (fun r => r % 16 = 0),
      (((range K).filter fun k => u k % 2 ^ m = r).card : ℝ) ^ 2) ≤ C * (K : ℝ) ^ 2

/-- Bounded collision energy on residues `6` modulo `16`. -/
def H2 : Prop := ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, ∀ᶠ K : ℕ in atTop,
  ((2 ^ m : ℕ) : ℝ) *
    (∑ r ∈ (range (2 ^ m)).filter (fun r => r % 16 = 6),
      (((range K).filter fun k => u k % 2 ^ m = r).card : ℝ) ^ 2) ≤ C * (K : ℝ) ^ 2

/-- Bounded collision energy on residues `11` modulo `16`. -/
def H3 : Prop := ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, ∀ᶠ K : ℕ in atTop,
  ((2 ^ m : ℕ) : ℝ) *
    (∑ r ∈ (range (2 ^ m)).filter (fun r => r % 16 = 11),
      (((range K).filter fun k => u k % 2 ^ m = r).card : ℝ) ^ 2) ≤ C * (K : ℝ) ^ 2

lemma f_eq (x : ℕ) : f x = 6 * (x / 4) +
    (if x % 4 = 0 then 1 else if x % 4 = 1 then 2 else if x % 4 = 2 then 3 else 5) := by
  unfold f
  split_ifs <;> omega

lemma f_mod (x n : ℕ) : f x % 2 ^ (n + 3) = f (x % 2 ^ (n + 3 + 1)) % 2 ^ (n + 3) := by
  have e0 := Nat.mod_add_div x (2 ^ (n + 3 + 1))
  have e : x = x % 2 ^ (n + 3 + 1) + 4 * (2 ^ (n + 2) * (x / 2 ^ (n + 3 + 1))) := by
    have : (2 : ℕ) ^ (n + 3 + 1) = 4 * 2 ^ (n + 2) := by ring
    rw [this] at e0 ⊢
    rw [← Nat.mul_assoc]
    exact e0.symm
  conv_lhs => rw [e]
  rw [OMA.R_mse_158293_R1.shift_four]
  rw [show 6 * (2 ^ (n + 2) * (x / 2 ^ (n + 3 + 1))) = 2 ^ (n + 3) * (3 * (x / 2 ^ (n + 3 + 1)))
    by ring]
  exact Nat.add_mul_mod_self_left _ _ _

lemma class_of (r : ℕ) (h : f r % 8 = 1) : r % 16 = 0 ∨ r % 16 = 6 ∨ r % 16 = 11 := by
  rw [f_eq] at h
  split_ifs at h <;> omega

lemma eight_dvd (n : ℕ) : 8 ∣ 2 ^ (n + 3) := ⟨2 ^ n, by ring⟩

lemma inj (n r r' : ℕ) (hr : r < 2 ^ (n + 3 + 1)) (hr' : r' < 2 ^ (n + 3 + 1))
    (h4 : r % 4 = r' % 4) (h : f r % 2 ^ (n + 3) = f r' % 2 ^ (n + 3)) : r = r' := by
  have hq : r / 4 = r' / 4 := by
    have e := f_eq r
    have e' := f_eq r'
    rw [← h4] at e'
    set c := (if r % 4 = 0 then 1 else if r % 4 = 1 then 2 else if r % 4 = 2 then 3 else 5)
    have h1 : 6 * (r / 4) + c ≡ 6 * (r' / 4) + c [MOD 2 ^ (n + 3)] := by
      rw [← e, ← e']
      exact h
    have h2 := Nat.ModEq.add_right_cancel' c h1
    have h3 : 2 * (3 * (r / 4)) ≡ 2 * (3 * (r' / 4)) [MOD 2 * 2 ^ (n + 2)] := by
      have e1 : 2 * 2 ^ (n + 2) = 2 ^ (n + 3) := by ring
      have e2 : ∀ y : ℕ, 2 * (3 * y) = 6 * y := fun y => by ring
      rw [e1, e2, e2]
      exact h2
    have h5 := Nat.ModEq.mul_left_cancel' (by norm_num : (2 : ℕ) ≠ 0) h3
    have h6 := Nat.ModEq.cancel_left_of_coprime
      (Nat.Coprime.pow_left (n + 2) (by norm_num : Nat.Coprime 2 3)) h5
    have p : (2 : ℕ) ^ (n + 3 + 1) = 2 ^ (n + 2) * 4 := by ring
    have a1 : r / 4 < 2 ^ (n + 2) := (Nat.div_lt_iff_lt_mul (by norm_num)).2 (by rw [← p]; exact hr)
    have a2 : r' / 4 < 2 ^ (n + 2) :=
      (Nat.div_lt_iff_lt_mul (by norm_num)).2 (by rw [← p]; exact hr')
    exact Nat.ModEq.eq_of_lt_of_lt h6 a1 a2
  omega

lemma u_succ (j : ℕ) : u (j + 1) = f (u j) := by
  show f^[j + 1] 2 = f (f^[j] 2)
  exact Function.iterate_succ_apply' f j 2

/-- The pulled back classes. -/
private def T (n : ℕ) : Finset ℕ :=
  (range (2 ^ (n + 3 + 1))).filter (fun r => r % 16 = 0 ∨ r % 16 = 6 ∨ r % 16 = 11)

private def cnt (m r K : ℕ) : ℕ := ((range K).filter fun k => u k % 2 ^ m = r).card

lemma count_le (n s K : ℕ) (hs : s % 8 = 1) :
    cnt (n + 3) s K ≤ ∑ r ∈ (T n).filter (fun r => f r % 2 ^ (n + 3) = s), cnt (n + 3 + 1) r K := by
  have h2 : 2 % 2 ^ (n + 3) = 2 := Nat.mod_eq_of_lt (by
    have : (8 : ℕ) ≤ 2 ^ (n + 3) := Nat.le_of_dvd (by positivity) (eight_dvd n)
    omega)
  let B := (range K).filter fun j => f (u j) % 2 ^ (n + 3) = s
  have step1 : cnt (n + 3) s K ≤ B.card := by
    unfold cnt
    apply Finset.card_le_card_of_injOn (fun k => k - 1)
    · intro k hk
      simp only [coe_filter, Set.mem_setOf_eq, mem_range] at hk
      simp only [B, coe_filter, Set.mem_setOf_eq, mem_range]
      obtain ⟨hk1, hk2⟩ := hk
      rcases k with _ | j
      · exfalso
        have : u 0 = 2 := rfl
        rw [this, h2] at hk2
        omega
      · rw [u_succ] at hk2
        exact ⟨by omega, by simpa using hk2⟩
    · intro k hk k' hk' e
      simp only [coe_filter, Set.mem_setOf_eq, mem_range] at hk hk'
      have n0 : k ≠ 0 := by
        rintro rfl
        have : u 0 = 2 := rfl
        rw [this, h2] at hk
        omega
      have n0' : k' ≠ 0 := by
        rintro rfl
        have : u 0 = 2 := rfl
        rw [this, h2] at hk'
        omega
      simp only at e
      omega
  have step2 : B.card = ∑ r ∈ (T n).filter (fun r => f r % 2 ^ (n + 3) = s),
      (B.filter fun j => u j % 2 ^ (n + 3 + 1) = r).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro j hj
    simp only [B, coe_filter, Set.mem_setOf_eq, mem_range] at hj
    have hf : f (u j % 2 ^ (n + 3 + 1)) % 2 ^ (n + 3) = s := by rw [← f_mod]; exact hj.2
    have h8 : f (u j % 2 ^ (n + 3 + 1)) % 8 = 1 := by
      rw [← Nat.mod_mod_of_dvd _ (eight_dvd n), hf, hs]
    simp only [T, coe_filter, Set.mem_setOf_eq, mem_filter, mem_range]
    exact ⟨⟨Nat.mod_lt _ (by positivity), class_of _ h8⟩, hf⟩
  calc cnt (n + 3) s K ≤ B.card := step1
    _ = _ := step2
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro r _
      unfold cnt
      apply card_le_card
      intro j hj
      simp only [B, mem_filter] at hj ⊢
      exact ⟨hj.1.1, hj.2⟩

lemma card_fiber_le (n s : ℕ) : ((T n).filter (fun r => f r % 2 ^ (n + 3) = s)).card ≤ 3 := by
  have : ((T n).filter (fun r => f r % 2 ^ (n + 3) = s)).card ≤ ({0, 6, 11} : Finset ℕ).card := by
    apply Finset.card_le_card_of_injOn (fun r => r % 16)
    · intro r hr
      simp [T] at hr
      simp
      omega
    · intro r hr r' hr' e
      simp [T] at hr hr'
      simp only at e
      exact inj n r r' hr.1.1 hr'.1.1 (by omega) (by rw [hr.2, hr'.2])
  exact this.trans (by decide)

lemma energy (n K : ℕ) :
    ((2 ^ (n + 3) : ℕ) : ℝ) * (∑ s ∈ (range (2 ^ (n + 3))).filter (fun s => s % 8 = 1),
      (cnt (n + 3) s K : ℝ) ^ 2) ≤ (3 / 2) *
      (((2 ^ (n + 3 + 1) : ℕ) : ℝ) * (∑ r ∈ (range (2 ^ (n + 3 + 1))).filter (fun r => r % 16 = 0),
          (cnt (n + 3 + 1) r K : ℝ) ^ 2) +
        ((2 ^ (n + 3 + 1) : ℕ) : ℝ) * (∑ r ∈ (range (2 ^ (n + 3 + 1))).filter (fun r => r % 16 = 6),
          (cnt (n + 3 + 1) r K : ℝ) ^ 2) +
        ((2 ^ (n + 3 + 1) : ℕ) : ℝ) * (∑ r ∈ (range (2 ^ (n + 3 + 1))).filter (fun r => r % 16 = 11),
          (cnt (n + 3 + 1) r K : ℝ) ^ 2)) := by
  set S := (range (2 ^ (n + 3))).filter (fun s => s % 8 = 1) with hS
  have hs : ∀ s ∈ S, (cnt (n + 3) s K : ℝ) ^ 2 ≤
      3 * ∑ r ∈ (T n).filter (fun r => f r % 2 ^ (n + 3) = s), (cnt (n + 3 + 1) r K : ℝ) ^ 2 := by
    intro s hs
    have c1 : (cnt (n + 3) s K : ℝ) ≤
        ∑ r ∈ (T n).filter (fun r => f r % 2 ^ (n + 3) = s), (cnt (n + 3 + 1) r K : ℝ) := by
      exact_mod_cast count_le n s K (mem_filter.1 hs).2
    have c0 : (0 : ℝ) ≤ (cnt (n + 3) s K : ℝ) := Nat.cast_nonneg _
    calc (cnt (n + 3) s K : ℝ) ^ 2
        ≤ (∑ r ∈ (T n).filter (fun r => f r % 2 ^ (n + 3) = s), (cnt (n + 3 + 1) r K : ℝ)) ^ 2 := by
          gcongr
      _ ≤ (((T n).filter (fun r => f r % 2 ^ (n + 3) = s)).card : ℝ) *
            ∑ r ∈ (T n).filter (fun r => f r % 2 ^ (n + 3) = s), (cnt (n + 3 + 1) r K : ℝ) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ 3 * ∑ r ∈ (T n).filter (fun r => f r % 2 ^ (n + 3) = s), (cnt (n + 3 + 1) r K : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
          exact_mod_cast card_fiber_le n s
  have swap : ∑ s ∈ S, ∑ r ∈ (T n).filter (fun r => f r % 2 ^ (n + 3) = s),
      (cnt (n + 3 + 1) r K : ℝ) ^ 2 ≤ ∑ r ∈ T n, (cnt (n + 3 + 1) r K : ℝ) ^ 2 := by
    rw [show ∑ s ∈ S, ∑ r ∈ (T n).filter (fun r => f r % 2 ^ (n + 3) = s),
        (cnt (n + 3 + 1) r K : ℝ) ^ 2 = ∑ s ∈ S, ∑ r ∈ T n,
          (if f r % 2 ^ (n + 3) = s then (cnt (n + 3 + 1) r K : ℝ) ^ 2 else 0) from
      sum_congr rfl fun s _ => sum_filter _ _]
    rw [sum_comm]
    apply sum_le_sum
    intro r _
    rw [Finset.sum_ite_eq]
    split_ifs <;> nlinarith [sq_nonneg (cnt (n + 3 + 1) r K : ℝ)]
  have split3 : ∑ r ∈ T n, (cnt (n + 3 + 1) r K : ℝ) ^ 2 ≤
      (∑ r ∈ (range (2 ^ (n + 3 + 1))).filter (fun r => r % 16 = 0), (cnt (n + 3 + 1) r K : ℝ) ^ 2) +
      (∑ r ∈ (range (2 ^ (n + 3 + 1))).filter (fun r => r % 16 = 6), (cnt (n + 3 + 1) r K : ℝ) ^ 2) +
      (∑ r ∈ (range (2 ^ (n + 3 + 1))).filter (fun r => r % 16 = 11), (cnt (n + 3 + 1) r K : ℝ) ^ 2) := by
    unfold T
    rw [sum_filter, sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro r _
    split_ifs <;> (try omega) <;> nlinarith [sq_nonneg (cnt (n + 3 + 1) r K : ℝ)]
  have hpos : (0 : ℝ) ≤ ((2 ^ (n + 3) : ℕ) : ℝ) := Nat.cast_nonneg _
  have A := sum_le_sum hs
  rw [← mul_sum] at A
  have cast2 : ((2 ^ (n + 3 + 1) : ℕ) : ℝ) = 2 * ((2 ^ (n + 3) : ℕ) : ℝ) := by
    push_cast
    ring
  rw [cast2]
  have B := swap.trans split3
  calc ((2 ^ (n + 3) : ℕ) : ℝ) * (∑ s ∈ S, (cnt (n + 3) s K : ℝ) ^ 2)
      ≤ ((2 ^ (n + 3) : ℕ) : ℝ) * (3 * ∑ s ∈ S, ∑ r ∈ (T n).filter (fun r => f r % 2 ^ (n + 3) = s),
          (cnt (n + 3 + 1) r K : ℝ) ^ 2) := mul_le_mul_of_nonneg_left A hpos
    _ ≤ ((2 ^ (n + 3) : ℕ) : ℝ) * (3 *
        ((∑ r ∈ (range (2 ^ (n + 3 + 1))).filter (fun r => r % 16 = 0), (cnt (n + 3 + 1) r K : ℝ) ^ 2) +
        (∑ r ∈ (range (2 ^ (n + 3 + 1))).filter (fun r => r % 16 = 6), (cnt (n + 3 + 1) r K : ℝ) ^ 2) +
        (∑ r ∈ (range (2 ^ (n + 3 + 1))).filter (fun r => r % 16 = 11), (cnt (n + 3 + 1) r K : ℝ) ^ 2))) := by
          apply mul_le_mul_of_nonneg_left _ hpos
          linarith
    _ = _ := by ring

theorem main : H1 → H2 → H3 → OMA.R_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨C0, h0⟩ ⟨C6, h6⟩ ⟨C11, h11⟩
  refine ⟨(3 / 2) * (C0 + C6 + C11), ?_⟩
  have s0 := (tendsto_add_atTop_nat 1).eventually h0
  have s6 := (tendsto_add_atTop_nat 1).eventually h6
  have s11 := (tendsto_add_atTop_nat 1).eventually h11
  filter_upwards [s0, s6, s11, eventually_ge_atTop 3] with m a0 a6 a11 hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  filter_upwards [a0, a6, a11] with K b0 b6 b11
  have E := energy n K
  change ((2 ^ (n + 3 + 1) : ℕ) : ℝ) * (∑ r ∈ (range (2 ^ (n + 3 + 1))).filter (fun r => r % 16 = 0),
    (cnt (n + 3 + 1) r K : ℝ) ^ 2) ≤ C0 * (K : ℝ) ^ 2 at b0
  change ((2 ^ (n + 3 + 1) : ℕ) : ℝ) * (∑ r ∈ (range (2 ^ (n + 3 + 1))).filter (fun r => r % 16 = 6),
    (cnt (n + 3 + 1) r K : ℝ) ^ 2) ≤ C6 * (K : ℝ) ^ 2 at b6
  change ((2 ^ (n + 3 + 1) : ℕ) : ℝ) * (∑ r ∈ (range (2 ^ (n + 3 + 1))).filter (fun r => r % 16 = 11),
    (cnt (n + 3 + 1) r K : ℝ) ^ 2) ≤ C11 * (K : ℝ) ^ 2 at b11
  change ((2 ^ (n + 3) : ℕ) : ℝ) * (∑ s ∈ (range (2 ^ (n + 3))).filter (fun s => s % 8 = 1),
    (cnt (n + 3) s K : ℝ) ^ 2) ≤ (3 / 2) * (C0 + C6 + C11) * (K : ℝ) ^ 2
  nlinarith [E, b0, b6, b11]

end OMA.R_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
