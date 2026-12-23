import OMAStatements.S_oeis_a026086

/-! After the three compulsory moves, the displacements have multiplicities
1, 3, 3, 1. The remaining moves are counted by trinomial coefficients.
The walk-counting and trinomial lemmas are adapted from mbilenko03's
A026083 proof in this repository. -/

namespace OMA.S_oeis_a026086

def T : ℕ → ℤ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | m+1, k => T m (k-1) + T m k + T m (k+1)

lemma T_symm : ∀ m k, T m (-k) = T m k
  | 0, k => by simp [T]
  | m+1, k => by simp only [T, show -k-1 = -(k+1) by ring, show -k+1 = -(k-1) by ring, T_symm]; ring

lemma R : ∀ m (k : ℤ), (k-1-m) * T m (k-1) + k * T m k + (k+1+m) * T m (k+1) = 0
  | 0, k => by simp [T]; split_ifs <;> omega
  | m+1, k => by
    have h1 := R m (k-1)
    have h2 := R m k
    have h3 := R m (k+1)
    simp only [T]
    rw [show k - 1 - 1 = k - 2 by ring, show k - 1 + 1 = k by ring,
      show k + 1 - 1 = k by ring, show k + 1 + 1 = k + 2 by ring] at *
    push_cast
    linear_combination h1 + h2 + h3

def W (n : ℕ) (P : ℤ → Prop) : Set (Fin (n+1) → ℤ) :=
  {s | s 0 = 0 ∧ P (s (Fin.last _)) ∧ ∀ i : Fin n,
    (i.val < 3 → |s i.succ - s i.castSucc| = 1) ∧ (3 ≤ i.val → |s i.succ - s i.castSucc| ≤ 1)}

lemma step_iff (n : ℕ) (d : ℤ) :
    ((n < 3 → |d| = 1) ∧ (3 ≤ n → |d| ≤ 1)) ↔ (d = 1 ∨ d = -1 ∨ (3 ≤ n ∧ d = 0)) := by
  rw [abs_eq (by norm_num), abs_le]; omega

lemma W_succ (n : ℕ) (y : ℤ) :
    W (n+1) (· = y) = (fun t : Fin (n+1) → ℤ => (Fin.snoc t y : Fin (n+2) → ℤ)) ''
      W n (fun v => y - v = 1 ∨ y - v = -1 ∨ (3 ≤ n ∧ y - v = 0)) := by
  ext s
  simp only [W, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨h0, hl, hs⟩
    refine ⟨Fin.init s, ⟨?_, ?_, ?_⟩, ?_⟩
    · simpa [Fin.init] using h0
    · have := hs (Fin.last n)
      simp only [Fin.succ_last, hl, Fin.val_last] at this
      rw [step_iff] at this
      exact this
    · intro i
      have := hs i.castSucc
      rw [Fin.succ_castSucc, Fin.val_castSucc] at this
      exact this
    · rw [← hl]; exact Fin.snoc_init_self s
  · rintro ⟨t, ⟨h0, hl, hs⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · have : (0 : Fin (n+2)) = Fin.castSucc (0 : Fin (n+1)) := rfl
      rw [this, Fin.snoc_castSucc]; exact h0
    · simp
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last]
        rw [step_iff]; exact hl
      · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.val_castSucc]
        exact hs j

lemma W_zero (y : ℤ) : W 0 (· = y) = if y = 0 then {0} else ∅ := by
  ext s; split_ifs with h <;> simp [W, h, funext_iff, Fin.forall_fin_one, eq_comm]
  omega

def D : ℕ → ℤ → ℕ
  | 0, y => if y = 0 then 1 else 0
  | n+1, y => D n (y-1) + D n (y+1) + (if 3 ≤ n then D n y else 0)

lemma W_count : ∀ n y, (W n (· = y)).Finite ∧ (W n (· = y)).ncard = D n y
  | 0, y => by rw [W_zero]; split_ifs with h <;> simp [D, h]
  | n+1, y => by
    have inj : Function.Injective (fun t : Fin (n+1) → ℤ => (Fin.snoc t y : Fin (n+2) → ℤ)) := by
      intro a b h
      have := congrArg Fin.init h
      simpa using this
    obtain ⟨f1, c1⟩ := W_count n (y-1)
    obtain ⟨f2, c2⟩ := W_count n (y+1)
    obtain ⟨f3, c3⟩ := W_count n y
    let Z := W n (fun v => 3 ≤ n ∧ v = y)
    have hZ : Z = if 3 ≤ n then W n (· = y) else ∅ := by
      by_cases h : 3 ≤ n <;> ext s <;> simp [Z, W, h]
    have e : W n (fun v => y - v = 1 ∨ y - v = -1 ∨ (3 ≤ n ∧ y - v = 0)) =
        (W n (· = y-1) ∪ W n (· = y+1)) ∪ Z := by
      have endpoint (v : ℤ) :
          (y - v = 1 ∨ y - v = -1 ∨ (3 ≤ n ∧ y - v = 0)) ↔
            (v = y-1 ∨ v = y+1) ∨ (3 ≤ n ∧ v = y) := by omega
      ext s
      simp only [Z, W, Set.mem_ofPred_eq, Set.mem_union, endpoint]
      tauto
    obtain ⟨fz, cz⟩ : Z.Finite ∧ Z.ncard = (if 3 ≤ n then D n y else 0) := by
      rw [hZ]
      split_ifs
      · exact ⟨f3, c3⟩
      · simp
    have d12 : Disjoint (W n (· = y-1)) (W n (· = y+1)) := by
      rw [Set.disjoint_left]; rintro s ⟨-, a, -⟩ ⟨-, b, -⟩; omega
    have dz : Disjoint (W n (· = y-1) ∪ W n (· = y+1)) Z := by
      rw [Set.disjoint_left]
      rintro s (⟨-, a, -⟩ | ⟨-, a, -⟩) ⟨-, ⟨-, b⟩, -⟩ <;> omega
    rw [W_succ, Set.ncard_image_of_injective _ inj, e]
    refine ⟨((f1.union f2).union fz).image _, ?_⟩
    rw [Set.ncard_union_eq dz (f1.union f2) fz, Set.ncard_union_eq d12 f1 f2, c1, c2, cz]
    rfl

lemma D_T : ∀ (m : ℕ) (y : ℤ),
    (D (m+3) y : ℤ) = T m (y-3) + 3 * T m (y-1) + 3 * T m (y+1) + T m (y+3)
  | 0, y => by
    simp [D, T, add_eq_zero_iff_eq_neg, sub_eq_iff_eq_add]
    split_ifs <;> omega
  | m+1, y => by
    rw [show m+1+3 = m+3+1 from rfl, D, if_pos (by omega)]; push_cast
    rw [D_T m (y-1), D_T m (y+1), D_T m y]
    simp only [T]
    ring_nf

/-- Rewrite the index conditions in the statement using consecutive indices. -/
lemma walks_eq (n : ℕ) : walks n = W n (· = 3) := by
  ext s
  refine ⟨fun ⟨h0, h1, h2, h3⟩ => ⟨h0 0 rfl, h1 _ rfl, fun i =>
    ⟨fun _ => h2 _ _ rfl (by simp; omega), fun _ => h3 _ _ rfl (by simp; omega)⟩⟩,
    fun ⟨h0, h1, h2⟩ => ⟨fun i hi => ?_, fun i hi => ?_, fun i j hj _ => ?_, fun i j hj _ => ?_⟩⟩
  · obtain rfl : i = 0 := Fin.ext hi; exact h0
  · obtain rfl : i = Fin.last n := Fin.ext hi; exact h1
  all_goals
    obtain ⟨t, rfl, rfl⟩ : ∃ t : Fin n, t.castSucc = i ∧ t.succ = j := ⟨⟨i, by omega⟩, rfl, Fin.ext hj.symm⟩
    simp at hj
  · exact (h2 t).1 (by simp at *; omega)
  · exact (h2 t).2 (by simp at *; omega)

/-- Weight the four possible displacements at time three for a walk ending at 3. -/
def endpointCount (m : ℕ) : ℤ := T m 0 + 3 * T m 2 + 3 * T m 4 + T m 6

lemma count_eq (m : ℕ) : a (m + 3) = endpointCount m := by
  rw [a, walks_eq, (W_count _ _).2, D_T]
  norm_num [endpointCount]

set_option maxHeartbeats 4000000 in
/-- The residual of the time recurrence is the sum of the spatial identities
at displacements 2, 8, and 10, with respective weights 3, 2, and 1. -/
lemma endpoint_recurrence (m : ℕ) :
    ((m : ℤ) + 11) * endpointCount (m + 5) - (5 * (m : ℤ) + 45) * endpointCount (m + 4) +
      (3 * (m : ℤ) + 9) * endpointCount (m + 3) + (11 * (m : ℤ) + 79) * endpointCount (m + 2) +
      (12 - 4 * (m : ℤ)) * endpointCount (m + 1) - (6 * (m : ℤ) + 6) * endpointCount m = 0 := by
  have step (j : ℕ) (k : ℤ) :
      T (m + j + 1) k = T (m + j) (k - 1) + T (m + j) k + T (m + j) (k + 1) := rfl
  have h₂ := R m 2
  have h₈ := R m 8
  have h₁₀ := R m 10
  norm_num at h₂ h₈ h₁₀
  simp only [endpointCount, step 4, step 3, step 2, step 1, step 0, Nat.add_zero]
  norm_num
  simp only [T_symm]
  linear_combination 3 * h₂ + 2 * h₈ + h₁₀

end OMA.S_oeis_a026086

open OMA.S_oeis_a026086 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026086.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  have shift (j : ℕ) (hj : j ≤ 5) : a (m + 8 - j) = endpointCount (m + (5 - j)) := by
    rw [show m + 8 - j = m + (5 - j) + 3 by omega, count_eq]
  rw [show a (m + 8) = endpointCount (m + 5) from count_eq (m + 5)]
  simp (disch := omega) only [shift, Nat.reduceSub, Nat.add_zero]
  push_cast
  linear_combination endpoint_recurrence m
