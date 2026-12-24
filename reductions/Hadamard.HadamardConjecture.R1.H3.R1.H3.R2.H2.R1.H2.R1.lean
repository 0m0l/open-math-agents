import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R2_H2_R1

/-
# Half-period tests for Goethals–Seidel sequences

At lengths 191 and 239 we supply unconditional certificates from published
difference families. All other lengths retain the exclusions of the parent step.

For four binary words the correlation at shift d is 4k minus twice the
combined Hamming distance to their translates. Short shifts suffice by symmetry.
The sum over all shifts is the sum of the squares of the signed row sums,
while the zero shift alone contributes 4k. Thus a row-sum budget of at most
4k and a distance of at most 2k at each short shift force equality everywhere.

If 3 divides k, at shift k/3 we use the number of constant triples instead.
The three edges of each triple contribute 3 if it is constant and −1 otherwise.
-/

-- Reduction Hadamard.HadamardConjecture.R1.H3.R1.H3.R2.H2.R1.H2.R1 of step Hadamard.HadamardConjecture.R1.H3.R1.H3.R2.H2.R1.H2
-- Credit: @oskarssarns

namespace OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R2_H2_R1_H2_R1

/-- Away from multiples of three, only check upper bounds on short-shift distances.
Lengths 191 and 239 are constructed below. -/
def H1 : Prop :=
  ∀ k : ℕ, Odd k → 167 ≤ k → k ≠ 643 →
    ¬ IsPrimePow (4*k-1) → ¬ IsPrimePow (2*k-1) →
    ¬ ((∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4*k=q^t*(q+1)) ∨
      (∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ k=q^2+q+1 ∧ (Nat.Prime k ∨ IsPrimePow (2*k+1))) ∨
      (∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q+2) ∧ q%4=1 ∧ 4*k=(q+1)^2) ∨
      (∃ q u : ℕ, IsPrimePow q ∧ q%8=3 ∧ 4*k=(u+1)*(q+1) ∧
        ∃ rows : Fin 4 → ZMod (u+1) → ℝ,
          (∀ x, ∃ i, (rows i x=1 ∨ rows i x = -1) ∧ ∀ j, j ≠ i → rows j x=0) ∧
          ∀ h, (∑ i, ∑ x, rows i x * rows i (x+h)) =
            if h=0 then ((u+1 : ℕ) : ℝ) else 0) ∨
      (∃ m : ℕ, ¬ 8 ∣ m ∧ 4*k = 2*(5*9^m+1))) →
    (¬ ∃ q r : ℕ, IsPrimePow q ∧ q%4=1 ∧ 4*k = 2*q^r*(q+1)) →
    ¬ 3 ∣ k → k ≠ 191 → k ≠ 239 →
    ∃ b : Fin 4 → Fin k → Bool,
      (∑ i, (∑ x, if b i x then (-1 : ℤ) else 1)^2) ≤ 4 * (k : ℤ) ∧
      ∀ d : Fin k, 0 < d.val → 2 * d.val ≤ k →
        (∑ i, ∑ x, if b i x = b i (x+d) then (0 : ℤ) else 1) ≤ 2 * (k : ℤ)

/-- For multiples of three use a triple count at the order-three shift.
The count ranges over starting positions, so each constant cycle contributes three. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 167 ≤ k → k ≠ 643 →
    ¬ IsPrimePow (4*k-1) → ¬ IsPrimePow (2*k-1) →
    ¬ ((∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4*k=q^t*(q+1)) ∨
      (∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ k=q^2+q+1 ∧ (Nat.Prime k ∨ IsPrimePow (2*k+1))) ∨
      (∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q+2) ∧ q%4=1 ∧ 4*k=(q+1)^2) ∨
      (∃ q u : ℕ, IsPrimePow q ∧ q%8=3 ∧ 4*k=(u+1)*(q+1) ∧
        ∃ rows : Fin 4 → ZMod (u+1) → ℝ,
          (∀ x, ∃ i, (rows i x=1 ∨ rows i x = -1) ∧ ∀ j, j ≠ i → rows j x=0) ∧
          ∀ h, (∑ i, ∑ x, rows i x * rows i (x+h)) =
            if h=0 then ((u+1 : ℕ) : ℝ) else 0) ∨
      (∃ m : ℕ, ¬ 8 ∣ m ∧ 4*k = 2*(5*9^m+1))) →
    (¬ ∃ q r : ℕ, IsPrimePow q ∧ q%4=1 ∧ 4*k = 2*q^r*(q+1)) →
    3 ∣ k →
    ∃ b : Fin 4 → Fin k → Bool,
      (∑ i, (∑ x, if b i x then (-1 : ℤ) else 1)^2) ≤ 4 * (k : ℤ) ∧
      (∀ d : Fin k, 0 < d.val → 2 * d.val ≤ k → 3 * d.val ≠ k →
        (∑ i, ∑ x, if b i x = b i (x+d) then (0 : ℤ) else 1) ≤ 2 * (k : ℤ)) ∧
      ∀ d : Fin k, 3 * d.val = k →
        (k : ℤ) ≤ ∑ i, ∑ x, if b i x = b i (x+d) ∧ b i (x+d) = b i (x+d+d)
          then (1 : ℤ) else 0

open Finset

variable {k : ℕ} [NeZero k]

/-- Reversing the shift merely swaps the two factors after a translation. -/
theorem reverse_shift (f : Fin k → ℤ) (d : Fin k) :
    (∑ x, f x * f (x + -d)) = ∑ x, f x * f (x + d) := by
  refine Fintype.sum_equiv (Equiv.addRight (-d)) _ _ (fun x => ?_)
  simp [mul_comm]

/-- The nonzero shifts occur in opposite pairs. -/
theorem half_period (f : Fin 4 → Fin k → ℤ) (P : ℤ → Prop)
    (h : ∀ d : Fin k, 0 < d.val → 2 * d.val ≤ k →
      P (∑ i, ∑ x, f i x * f i (x + d))) (d : Fin k) (hd : d ≠ 0) :
    P (∑ i, ∑ x, f i x * f i (x + d)) := by
  have pos := Fin.val_ne_zero_iff.mpr hd
  by_cases le : 2 * d.val ≤ k
  · exact h d (by omega) le
  have neg : (-d).val = k - d.val := by rw [Fin.val_neg, if_neg hd]
  have rev := h (-d) (by omega) (by omega)
  simpa only [reverse_shift] using rev

/-- The sum over all shifts is determined by the four row sums. -/
theorem total (f : Fin 4 → Fin k → ℤ) :
    (∑ d, ∑ i, ∑ x, f i x * f i (x + d)) = ∑ i, (∑ x, f i x)^2 := by
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, sq, Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]
  exact congrArg (f i x * ·) (Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl))

theorem at_zero (f : Fin 4 → Fin k → ℤ) (h : ∀ i x, f i x = 1 ∨ f i x = -1) :
    (∑ i, ∑ x, f i x * f i (x + 0)) = 4 * (k : ℤ) := by
  have sq1 : ∀ i x, f i x * f i x = 1 := by
    intro i x
    rcases h i x with hx | hx <;> simp [hx]
  simp [sq1]

/-- A one-sided test suffices. The off-peak sum is nonpositive by the
row-sum budget. Each summand is nonnegative, so they all vanish. -/
theorem squeeze (f : Fin 4 → Fin k → ℤ) (signs : ∀ i x, f i x = 1 ∨ f i x = -1)
    (budget : (∑ i, (∑ x, f i x)^2) ≤ 4 * (k : ℤ))
    (half : ∀ d : Fin k, 0 < d.val → 2 * d.val ≤ k →
      0 ≤ ∑ i, ∑ x, f i x * f i (x + d)) :
    ∀ d : Fin k, d ≠ 0 → (∑ i, ∑ x, f i x * f i (x + d)) = 0 := by
  let C := fun d : Fin k => ∑ i, ∑ x, f i x * f i (x + d)
  have nonneg : ∀ d ∈ univ.erase (0 : Fin k), 0 ≤ C d :=
    fun d hd => half_period f (0 ≤ ·) half d (mem_erase.mp hd).1
  have bound : (∑ d ∈ univ.erase (0 : Fin k), C d) ≤ 0 := by
    have split := sum_erase_add univ C (mem_univ (0 : Fin k))
    have full : (∑ d, C d) ≤ 4 * (k : ℤ) := (total f).trans_le budget
    have zero : C 0 = 4 * (k : ℤ) := at_zero f signs
    omega
  have eq := bound.antisymm (sum_nonneg nonneg)
  exact fun d hd => (sum_eq_zero_iff_of_nonneg nonneg).mp eq d (mem_erase.mpr ⟨hd, mem_univ _⟩)

/-- Cast certified integers only at the end. -/
theorem real_sequences (f : Fin 4 → Fin k → ℤ) (signs : ∀ i x, f i x = 1 ∨ f i x = -1)
    (off : ∀ d : Fin k, d ≠ 0 → (∑ i, ∑ x, f i x * f i (x + d)) = 0) :
    ∃ seq : Fin 4 → Fin k → ℝ,
      (∀ j x, seq j x = 1 ∨ seq j x = -1) ∧
      ∀ d : Fin k, (∑ j : Fin 4, ∑ x : Fin k, seq j x * seq j (x + d)) =
        if (d : ℕ) = 0 then 4 * (k : ℝ) else 0 := by
  refine ⟨fun i x => (f i x : ℝ), ?_, ?_⟩
  · intro i x
    rcases signs i x with h | h <;> simp [h]
  · intro d
    by_cases hd : d = 0
    · subst d
      simpa using congrArg (Int.cast : ℤ → ℝ) (at_zero f signs)
    · rw [if_neg (Fin.val_ne_zero_iff.mpr hd)]
      simpa using congrArg (Int.cast : ℤ → ℝ) (off d hd)

/- Count unequal positions in place of signed products. -/
omit [NeZero k] in
theorem from_distances (b : Fin 4 → Fin k → Bool) (d : Fin k)
    (h : (∑ i, ∑ x, if b i x = b i (x + d) then (0 : ℤ) else 1) ≤ 2 * (k : ℤ)) :
    0 ≤ ∑ i, ∑ x, (if b i x then (-1 : ℤ) else 1) * (if b i (x+d) then -1 else 1) := by
  have pm (x y : Bool) : (if x then (-1 : ℤ) else 1) * (if y then -1 else 1) =
      1 - 2 * (if x = y then 0 else 1) := by cases x <;> cases y <;> decide
  simp only [pm, sum_sub_distrib, ← mul_sum]
  have count : (∑ _i : Fin 4, ∑ _x : Fin k, (1 : ℤ)) = 4 * (k : ℤ) := by simp
  rw [count]
  omega

/-- On a three-cycle, four times the monochromatic indicator is one plus
the three edge products. Translation gives the same sum for each edge. -/
theorem triples (b : Fin 4 → Fin k → Bool) (d : Fin k) (order : 3 * d.val = k)
    (h : (k : ℤ) ≤ ∑ i, ∑ x, if b i x = b i (x+d) ∧ b i (x+d) = b i (x+d+d)
      then (1 : ℤ) else 0) :
    0 ≤ ∑ i, ∑ x, (if b i x then (-1 : ℤ) else 1) * (if b i (x+d) then -1 else 1) := by
  let f := fun (i : Fin 4) (x : Fin k) => if b i x then (-1 : ℤ) else 1
  let edge := fun i x => f i x * f i (x+d)
  let mono := fun i x => if b i x = b i (x+d) ∧ b i (x+d) = b i (x+d+d)
    then (1 : ℤ) else 0
  have cycle : d + d + d = 0 := by
    apply Fin.ext
    have := d.isLt
    rw [Fin.val_add, Fin.val_add, Nat.mod_eq_of_lt (show d.val + d.val < k by omega),
        show d.val + d.val + d.val = k by omega, Nat.mod_self, Fin.val_zero]
  have idn (i : Fin 4) (x : Fin k) :
      4 * mono i x = 1 + edge i x + edge i (x+d) + edge i (x+d+d) := by
    have wrap : x+d+d+d = x := by rw [add_assoc x, add_assoc x, cycle, add_zero]
    simp only [mono, edge, f, wrap]
    cases b i x <;> cases b i (x+d) <;> cases b i (x+d+d) <;> decide
  have once (i : Fin 4) : (∑ x, edge i (x+d)) = ∑ x, edge i x :=
    Fintype.sum_equiv (Equiv.addRight d) _ _ (fun _ => rfl)
  have twice (i : Fin 4) : (∑ x, edge i (x+d+d)) = ∑ x, edge i x :=
    (Fintype.sum_equiv (Equiv.addRight d) _ (fun x => edge i (x+d)) (fun _ => rfl)).trans (once i)
  have eq : 4 * (∑ i, ∑ x, mono i x) = 4 * (k : ℤ) + 3 * (∑ i, ∑ x, edge i x) := by
    simp only [mul_sum, idn, sum_add_distrib, twice, once]
    simp only [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  change (k : ℤ) ≤ ∑ i, ∑ x, mono i x at h
  change 0 ≤ ∑ i, ∑ x, edge i x
  omega

/-- The mask at index i records the negative positions of row i, low bit first. -/
theorem mask_certificate (b : Fin 4 → ℕ)
    (test : ∀ d : Fin k, 0 < d.val → 2 * d.val ≤ k →
      (∑ i, ∑ x : Fin k, if (b i).testBit x.val = (b i).testBit (x+d).val
        then (1:ℤ) else -1) = 0) :
    ∃ seq : Fin 4 → Fin k → ℝ,
      (∀ j x, seq j x = 1 ∨ seq j x = -1) ∧
      ∀ d : Fin k, (∑ j : Fin 4, ∑ x : Fin k, seq j x * seq j (x + d)) =
        if (d : ℕ) = 0 then 4 * (k : ℝ) else 0 := by
  let f := fun (i : Fin 4) (x : Fin k) => if (b i).testBit x.val then (-1 : ℤ) else 1
  refine real_sequences f (fun i x => ?_) (half_period f (· = 0) ?_)
  · simp only [f]
    split <;> simp
  · intro d hd le
    have mulbit (p q : Bool) : (if p then (-1 : ℤ) else 1) * (if q then -1 else 1) =
        if p = q then 1 else -1 := by cases p <;> cases q <;> decide
    simp only [f, mulbit]
    exact test d hd le

-- Source: https://arxiv.org/abs/math/0703312 (D. Ž. Đoković, pp. 1–2).
-- Unions of cosets of the subgroup generated by 39 in the four listed index sets.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem length191 :
    ∃ seq : Fin 4 → Fin 191 → ℝ,
      (∀ j x, seq j x = 1 ∨ seq j x = -1) ∧
      ∀ d : Fin 191, (∑ j : Fin 4, ∑ x : Fin 191, seq j x * seq j (x + d)) =
        if (d : ℕ) = 0 then 4 * (191 : ℝ) else 0 :=
  mask_certificate (k := 191)
    ![1934883986007304142905726537739298881778540605276332500352,
      1934482248948221419364434730566356987500644679921148234376,
      1546014905719405838931240864540941269304597297800338001994,
      2762029252406420067839741807215773002048554397085025528008]
    (by decide +kernel)

-- Source: https://arxiv.org/abs/1511.08734 (D. Ž. Đoković and I. S. Kotsireas, §3).
-- Nonzero squares and the first family of orbits represented by J₁, K₁, L₁.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem length239 :
    ∃ seq : Fin 4 → Fin 239 → ℝ,
      (∀ j x, seq j x = 1 ∨ seq j x = -1) ∧
      ∀ d : Fin 239, (∑ j : Fin 4, ∑ x : Fin 239, seq j x * seq j (x + d)) =
        if (d : ℕ) = 0 then 4 * (239 : ℝ) else 0 :=
  mask_certificate (k := 239)
    ![7065734077645836540429506696338911894775431419613439055992324412120958,
      878115240865183770486515194984012112927296381444286428298424711973084266,
      91773993642698987807083218523587314619506110969640208565948891849004090,
      73081712051521824243793222844659816780995602499226795324452264216964563]
    (by decide +kernel)

theorem conclude (b : Fin 4 → Fin k → Bool)
    (budget : (∑ i, (∑ x, if b i x then (-1 : ℤ) else 1)^2) ≤ 4 * (k : ℤ))
    (ok : ∀ d : Fin k, 0 < d.val → 2 * d.val ≤ k →
      0 ≤ ∑ i, ∑ x, (if b i x then (-1 : ℤ) else 1) * (if b i (x+d) then -1 else 1)) :
    ∃ seq : Fin 4 → Fin k → ℝ,
      (∀ j x, seq j x = 1 ∨ seq j x = -1) ∧
      ∀ d : Fin k, (∑ j : Fin 4, ∑ x : Fin k, seq j x * seq j (x + d)) =
        if (d : ℕ) = 0 then 4 * (k : ℝ) else 0 := by
  let f := fun (i : Fin 4) (x : Fin k) => if b i x then (-1 : ℤ) else 1
  have signs : ∀ i x, f i x = 1 ∨ f i x = -1 := by
    intro i x
    simp only [f]
    split <;> simp
  exact real_sequences f signs (squeeze f signs budget ok)

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R2_H2_R1.H2 := by
  intro h₁ h₂ k odd lo h643 h4 h2 avoid avoidD
  by_cases a : k = 191
  · subst k
    exact length191
  by_cases c : k = 239
  · subst k
    exact length239
  let _ : NeZero k := ⟨by omega⟩
  by_cases div : 3 ∣ k
  · obtain ⟨b, budget, dist, mono⟩ := h₂ k odd lo h643 h4 h2 avoid avoidD div
    refine conclude b budget (fun d pos half => ?_)
    by_cases special : 3 * d.val = k
    · exact triples b d special (mono d special)
    · exact from_distances b d (dist d pos half special)
  · obtain ⟨b, budget, dist⟩ := h₁ k odd lo h643 h4 h2 avoid avoidD div a c
    exact conclude b budget (fun d pos half => from_distances b d (dist d pos half))

end OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R2_H2_R1_H2_R1
