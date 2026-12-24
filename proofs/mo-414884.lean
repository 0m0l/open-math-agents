import OMAStatements.S_mo_414884

namespace OMA.P_mo_414884
open OMA.S_mo_414884 Polynomial

variable (V : ℕ × ℤ → Type) [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]

def Supp (T : Operator V) (i : ℕ) (j : ℤ) : Prop :=
  ∀ (b : ℕ × ℤ) (x : V b) (c : ℕ × ℤ), c ≠ shift b i j →
    T (DirectSum.lof ℝ _ V b x) c = 0

variable {V}

lemma supp_of_raises {T : Operator V} {i : ℕ} {j : ℤ} (h : Raises V T i j) : Supp V T i j := by
  intro b x c hc
  obtain ⟨y, hy⟩ := h b x
  rw [hy, DirectSum.lof_eq_of]
  exact DirectSum.of_eq_of_ne _ _ _ hc

lemma supp_comp {T1 T2 : Operator V} {i k i' : ℕ} {j l j' : ℤ} (h1 : Raises V T1 i j)
    (h2 : Supp V T2 k l) (hi : i' = i + k) (hj : j' = j + l) : Supp V (T2 * T1) i' j' := by
  intro b x c hc
  obtain ⟨y, hy⟩ := h1 b x
  rw [Module.End.mul_apply, hy]
  apply h2
  intro h
  apply hc
  rw [h, hi, hj]
  simp only [shift, Prod.mk.injEq]
  constructor <;> ring

lemma supp_sum {ι : Type} (s : Finset ι) (T : ι → Operator V) {i : ℕ} {j : ℤ}
    (h : ∀ p ∈ s, Supp V (T p) i j) : Supp V (∑ p ∈ s, T p) i j := by
  intro b x c hc
  rw [LinearMap.sum_apply, DirectSum.sum_apply]
  exact Finset.sum_eq_zero fun p hp => h p hp b x c hc

lemma expand4 (f : ℕ × ℕ → Operator V) (n : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 4), f p =
      f (0, n + 4) + f (n + 4, 0) + (f (1, n + 3) + f (n + 3, 1)) +
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f (p.1 + 2, p.2 + 2) := by
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ',
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  abel

lemma ce_iff (P : Polynomial (Operator V)) :
    ComponentEquations V P ↔ ∀ n, (P * P).coeff n = 0 := by
  have h0 : (P * P).coeff 0 = P.coeff 0 * P.coeff 0 := by
    rw [coeff_mul]; simp
  have h1 : (P * P).coeff 1 = P.coeff 0 * P.coeff 1 + P.coeff 1 * P.coeff 0 := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]; simp
  have h2 : (P * P).coeff 2 = P.coeff 0 * P.coeff 2 + P.coeff 2 * P.coeff 0 +
      P.coeff 1 * P.coeff 1 := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
    simp; abel
  have h3 : (P * P).coeff 3 = P.coeff 0 * P.coeff 3 + P.coeff 3 * P.coeff 0 +
      (P.coeff 1 * P.coeff 2 + P.coeff 2 * P.coeff 1) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ]
    simp; abel
  have h4 : ∀ n, (P * P).coeff (n + 4) = P.coeff 0 * P.coeff (n + 4) +
      P.coeff (n + 4) * P.coeff 0 + (P.coeff 1 * P.coeff (n + 3) + P.coeff (n + 3) * P.coeff 1) +
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, P.coeff (p.1 + 2) * P.coeff (p.2 + 2) := by
    intro n
    rw [coeff_mul, expand4 (fun p => P.coeff p.1 * P.coeff p.2)]
  simp only [ComponentEquations]
  constructor
  · rintro ⟨e0, e1, e2, e3, e4⟩ n
    match n with
    | 0 => rw [h0]; exact e0
    | 1 => rw [h1]; exact e1
    | 2 => rw [h2]; exact e2
    | 3 => rw [h3]; exact e3
    | n + 4 => rw [h4]; exact e4 n
  · intro h
    refine ⟨?_, ?_, ?_, ?_, fun n => ?_⟩
    · rw [← h0]; exact h 0
    · rw [← h1]; exact h 1
    · rw [← h2]; exact h 2
    · rw [← h3]; exact h 3
    · rw [← h4]; exact h (n + 4)

lemma total_sq (P : Polynomial (Operator V)) : total V P * total V P = (P * P).eval 1 := by
  simp only [total, Polynomial.eval]
  rw [Polynomial.eval₂_mul_noncomm]
  intro k
  exact Commute.one_right _

end OMA.P_mo_414884

theorem OMA.solution : type_of% @OMA.S_mo_414884.main := by
  intro V _ _ P hR
  rw [OMA.P_mo_414884.ce_iff, OMA.P_mo_414884.total_sq]
  constructor
  · intro h n
    have hS : ∀ m, OMA.P_mo_414884.Supp V ((P * P).coeff m) m (2 - m) := by
      intro m
      rw [Polynomial.coeff_mul]
      apply OMA.P_mo_414884.supp_sum
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      exact OMA.P_mo_414884.supp_comp (hR p.2) (OMA.P_mo_414884.supp_of_raises (hR p.1))
        (by omega) (by rw [← hp]; push_cast; ring)
    by_cases hn : n ≤ (P * P).natDegree
    swap
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    refine DirectSum.linearMap_ext ℝ fun b => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    refine DFinsupp.ext fun c => ?_
    rw [DirectSum.zero_apply]
    by_cases hc : c = OMA.S_mo_414884.shift b n (2 - n)
    · subst hc
      have h1 := congrArg (fun T : OMA.S_mo_414884.Operator V =>
        T (DirectSum.lof ℝ _ V b x) (OMA.S_mo_414884.shift b n (2 - n))) h
      simp only [Polynomial.eval_eq_sum_range, one_pow, mul_one, LinearMap.sum_apply, DirectSum.sum_apply, LinearMap.zero_apply,
        DirectSum.zero_apply] at h1
      rw [Finset.sum_eq_single n] at h1
      · exact h1
      · intro m _ hmn
        apply hS m
        simp only [OMA.S_mo_414884.shift, ne_eq, Prod.mk.injEq, not_and]
        intro h'
        omega
      · intro hn'
        exact absurd (Finset.mem_range.2 (by omega)) hn'
    · exact hS n b x c hc
  · intro h
    have : P * P = 0 := Polynomial.ext fun n => by simpa using h n
    rw [this, Polynomial.eval_zero]
