import OMAStatements.S_oeis_a277439

-- Reduction oeis-a277439.R2 of A277439: Numerators of a sequence defined by a modified recurrence for the exponential of the von Mangoldt function.
-- Credit: @dysfunctionalsapien
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a277439_R2
open Finset OMA.S_oeis_a277439
-- The forward evaluation at twin primes is from the first reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a277439.R1.lean
private theorem c_one : c 1 = 1 := by
  rw [c]
  norm_num

private theorem prime_product (n m : ℕ) (hm : m.Prime) :
    (∏ i ∈ Finset.Icc 1 (n - 1),
      if _h : m / (i + 1) < n then (if (i + 1) ∣ m then c (m / (i + 1)) else 1)
      else 1) = 1 := by
  apply Finset.prod_eq_one
  intro i hi
  by_cases h : m / (i + 1) < n
  · rw [dif_pos h]
    by_cases hd : (i + 1) ∣ m
    · rw [if_pos hd]
      obtain ⟨hi₀, _⟩ := Finset.mem_Icc.mp hi
      have heq : i + 1 = m := ((Nat.dvd_prime hm).mp hd).resolve_left (by omega)
      rw [heq, Nat.div_self hm.pos, c_one]
    · simp [hd]
  · simp [h]

private theorem twin_implies_equal (n : ℕ) (h : (n - 1).Prime ∧ (n + 1).Prime) :
    c n = (n : ℚ) := by
  rw [c, prime_product n _ h.2, prime_product n _ h.1]
  simp

private lemma c_ne (n : ℕ) (hn : 0 < n) : c n ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have aux (m : ℕ) (hm : 0 < m) :
        (∏ i ∈ Icc 1 (n-1), if _h : m/(i+1) < n then
          (if i+1 ∣ m then c (m/(i+1)) else 1) else 1) ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro i _
      split
      · rename_i h
        split
        · rename_i hdiv
          exact ih _ h (Nat.div_pos (Nat.le_of_dvd hm hdiv) (by omega))
        · exact one_ne_zero
      · exact one_ne_zero
    by_cases h : n = 1
    · rw [h,c_one]; exact one_ne_zero
    rw [c]
    exact div_ne_zero (div_ne_zero (by positivity) (aux _ (by omega))) (aux _ (by omega))

private lemma val_prod {p : ℕ} [Fact p.Prime] (s : Finset ℕ) (f : ℕ → ℚ)
    (h : ∀ i ∈ s, f i ≠ 0) :
    padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [forall_mem_insert] at h
    rw [prod_insert hi,sum_insert hi,padicValRat.mul h.1 (prod_ne_zero_iff.mpr h.2),ih h.2]

-- Each column of the triangular system is indexed by the child j, not
-- by the divisor used to reach it. This lets both neighbor sums telescope.
private lemma side {p : ℕ} [Fact p.Prime] (n k m : ℕ) (hk : k ≤ n) (hm : 0 < m) :
    let b := ∏ i ∈ Icc 1 (k-1), if _h : m/(i+1) < k then
          (if i+1 ∣ m then c (m/(i+1)) else 1) else 1
    b ≠ 0 ∧ padicValRat p b =
      ∑ j ∈ Icc 2 n, (∑ i ∈ Icc 1 (k-1),
        if j < k ∧ i+1 ∣ m ∧ m/(i+1) = j then (1:ℤ) else 0) * padicValRat p (c j) := by
  let f (i : ℕ) := if _h : m/(i+1) < k then
          (if i+1 ∣ m then c (m/(i+1)) else 1) else 1
  have hf : ∀ i ∈ Icc 1 (k-1), f i ≠ 0 := by
    intro i _
    unfold f
    split
    · split
      · rename_i hdiv
        exact c_ne _ (Nat.div_pos (Nat.le_of_dvd hm hdiv) (by omega))
      · exact one_ne_zero
    · exact one_ne_zero
  refine ⟨prod_ne_zero_iff.mpr hf, ?_⟩
  rw [val_prod _ f hf]
  simp_rw [sum_mul]
  rw [sum_comm (s:=Icc 2 n)]
  apply sum_congr rfl
  intro i _
  unfold f
  by_cases h : m/(i+1) < k
  · rw [dif_pos h]
    by_cases hdiv : i+1 ∣ m
    · rw [if_pos hdiv]
      have hpos := Nat.div_pos (Nat.le_of_dvd hm hdiv) (by omega)
      by_cases h1 : m/(i+1) = 1
      · rw [h1,c_one,padicValRat.one]
        symm
        apply sum_eq_zero
        intro j hj
        have hj' := (mem_Icc.mp hj).1
        rw [if_neg (by omega),zero_mul]
      · rw [sum_eq_single_of_mem (m/(i+1)) (mem_Icc.mpr ⟨by omega,by omega⟩)]
        · rw [if_pos ⟨h,hdiv,rfl⟩,one_mul]
        · intro j _ hj
          rw [if_neg (fun hx => hj hx.2.2.symm),zero_mul]
    · simp [hdiv]
  · rw [dif_neg h,padicValRat.one]
    symm
    apply sum_eq_zero
    intro j _
    rw [if_neg (by omega),zero_mul]

private lemma witness {p n : ℕ} [Fact p.Prime] (hn : 2 < n) (w : ℕ → ℤ)
    (hw : ∀ j ∈ Icc 2 n, w j + (∑ k ∈ Icc 2 n, w k *
      ((∑ i ∈ Icc 1 (k-1), if j < k ∧ i+1 ∣ k+1 ∧ (k+1)/(i+1) = j then (1:ℤ) else 0) +
       (∑ i ∈ Icc 1 (k-1), if j < k ∧ i+1 ∣ k-1 ∧ (k-1)/(i+1) = j then (1:ℤ) else 0))) =
      if j = n then 1 else 0) :
    (∑ k ∈ Icc 2 n, w k * (padicValNat p k : ℤ)) = padicValRat p (c n) := by
  let S := Icc 2 n
  let V := fun j => padicValRat p (c j)
  let A := fun k j : ℕ =>
    (∑ i ∈ Icc 1 (k-1), if j < k ∧ i+1 ∣ k+1 ∧ (k+1)/(i+1) = j then (1:ℤ) else 0) +
    (∑ i ∈ Icc 1 (k-1), if j < k ∧ i+1 ∣ k-1 ∧ (k-1)/(i+1) = j then (1:ℤ) else 0)
  have row (k : ℕ) (h : k ∈ S) : (padicValNat p k : ℤ) =
      V k + ∑ j ∈ S, A k j * V j := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    have h1 := side (p:=p) n k (k+1) hu (by omega)
    have h2 := side (p:=p) n k (k-1) hu (by omega)
    have hk : (k:ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    unfold V A S
    rw [c, padicValRat.div (div_ne_zero hk h1.1) h2.1, padicValRat.div hk h1.1,
      padicValRat.of_nat,h1.2,h2.2]
    simp only [add_mul,sum_add_distrib]
    ring
  calc
    _ = ∑ k ∈ S, w k * (V k + ∑ j ∈ S, A k j * V j) :=
        sum_congr rfl (fun k hk => congrArg (w k * ·) (row k hk))
    _ = ∑ j ∈ S, (w j + ∑ k ∈ S, w k * A k j) * V j := by
      simp only [mul_add,add_mul,sum_add_distrib,mul_sum,sum_mul,mul_assoc]
      congr 1
      exact sum_comm
    _ = ∑ j ∈ S, (if j = n then (1:ℤ) else 0) * V j :=
        sum_congr rfl (fun j hj => congrArg (· * V j) (hw j hj))
    _ = _ := by simp [V,S,show 2 ≤ n by omega]

-- The integer weights are determined by descending substitution from w n = 1.
-- Both finite sums count occurrences of child j in row k. No rational values
-- of the original recursive sequence enter either remaining problem.
def H1 : Prop := ∀ n : ℕ, 2 < n → Even n → ¬ ((n-1).Prime ∧ (n+1).Prime) →
  ∃ (p : ℕ) (w : ℕ → ℤ), p.Prime ∧
    (∀ j ∈ Icc 2 n, w j + (∑ k ∈ Icc 2 n, w k *
      ((∑ i ∈ Icc 1 (k-1), if j < k ∧ i+1 ∣ k+1 ∧ (k+1)/(i+1) = j then (1:ℤ) else 0) +
       (∑ i ∈ Icc 1 (k-1), if j < k ∧ i+1 ∣ k-1 ∧ (k-1)/(i+1) = j then (1:ℤ) else 0))) =
      if j = n then 1 else 0) ∧
    (∑ k ∈ Icc 2 n, w k * (padicValNat p k : ℤ)) ≠ padicValNat p n

def H2 : Prop := ∀ n : ℕ, 2 < n → Odd n →
  ∃ (p : ℕ) (w : ℕ → ℤ), p.Prime ∧
    (∀ j ∈ Icc 2 n, w j + (∑ k ∈ Icc 2 n, w k *
      ((∑ i ∈ Icc 1 (k-1), if j < k ∧ i+1 ∣ k+1 ∧ (k+1)/(i+1) = j then (1:ℤ) else 0) +
       (∑ i ∈ Icc 1 (k-1), if j < k ∧ i+1 ∣ k-1 ∧ (k-1)/(i+1) = j then (1:ℤ) else 0))) =
      if j = n then 1 else 0) ∧
    (∑ k ∈ Icc 2 n, w k * (padicValNat p k : ℤ)) ≠ padicValNat p n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a277439.main := by
  intro h1 h2 n hn
  refine ⟨fun he => ?_,twin_implies_equal n⟩
  by_contra ht
  rcases Nat.even_or_odd n with h|h
  · obtain ⟨p,w,hp,hw,hne⟩ := h1 n hn h ht
    let : Fact p.Prime := ⟨hp⟩
    exact hne (by rw [witness hn w hw,he,padicValRat.of_nat])
  · obtain ⟨p,w,hp,hw,hne⟩ := h2 n hn h
    let : Fact p.Prime := ⟨hp⟩
    exact hne (by rw [witness hn w hw,he,padicValRat.of_nat])

end OMA.R_oeis_a277439_R2

