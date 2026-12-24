import OMAStatements.S_mo_26339
import Mathlib

open OMA.S_mo_26339

private lemma sl2_weyl {K : Type} [Field K] (n : ℕ) (t : K) (ht : t ≠ 0) :
    (t - t⁻¹) * sl2Char n t = t ^ ((n : ℤ) + 1) - t ^ (-((n : ℤ) + 1)) := by
  unfold sl2Char
  rw [Finset.mul_sum]
  induction n with
  | zero =>
    simp
  | succ m ih =>
    have hsplit : ∀ k : ℕ,
        ∑ j ∈ Finset.range (k + 1), (t - t⁻¹) * t ^ ((k : ℤ) - 2 * (j : ℤ)) =
        t ^ ((k : ℤ) + 1) - t ^ (-((k : ℤ) + 1)) := by
      intro k
      induction k with
      | zero => simp
      | succ r ihr =>
        rw [Finset.sum_range_succ]
        have hsum_eq :
            ∑ j ∈ Finset.range (r + 1), (t - t⁻¹) * t ^ ((↑(r + 1) : ℤ) - 2 * (j : ℤ)) =
            t * ∑ j ∈ Finset.range (r + 1), (t - t⁻¹) * t ^ ((r : ℤ) - 2 * (j : ℤ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hexp : (↑(r + 1) : ℤ) - 2 * (j : ℤ) = 1 + ((r : ℤ) - 2 * (j : ℤ)) := by push_cast; ring
          rw [hexp, zpow_add₀ ht, zpow_one]; ring
        rw [hsum_eq, ihr]
        have hlast : (t - t⁻¹) * t ^ ((↑(r + 1) : ℤ) - 2 * (↑(r + 1) : ℤ)) =
            t ^ (-(r : ℤ)) - t ^ (-((↑(r + 1) : ℤ) + 1)) := by
          have e1 : (↑(r + 1) : ℤ) - 2 * (↑(r + 1) : ℤ) = -((r : ℤ) + 1) := by push_cast; ring
          rw [e1, sub_mul, ← zpow_one_add₀ ht, ← zpow_neg_one, ← zpow_add₀ ht]
          congr 2 <;> push_cast <;> ring
        rw [hlast]
        have h1 : t * t ^ ((r : ℤ) + 1) = t ^ ((↑(r + 1) : ℤ) + 1) := by
          rw [← zpow_one_add₀ ht]; congr 1; push_cast; ring
        have h2 : t * t ^ (-((r : ℤ) + 1)) = t ^ (-(r : ℤ)) := by
          rw [← zpow_one_add₀ ht]; congr 1; ring
        rw [mul_sub, h1, h2]; ring
    exact hsplit (m + 1)

theorem OMA.solution : type_of% @OMA.S_mo_26339.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. SL_2 Weyl character formula
    intro K _ n t ht
    exact sl2_weyl n t ht
  · -- 2. SL_2 Clebsch-Gordan product rule
    intro K _ m n t ht hne hmn
    have hmul : (t - t⁻¹) * (sl2Char m t * sl2Char n t) =
        (t - t⁻¹) * ∑ k ∈ Finset.range (m + 1), sl2Char (n + m - 2 * k) t := by
      calc (t - t⁻¹) * (sl2Char m t * sl2Char n t)
          = sl2Char m t * ((t - t⁻¹) * sl2Char n t) := by ring
        _ = sl2Char m t * (t ^ ((n : ℤ) + 1) - t ^ (-((n : ℤ) + 1))) := by rw [sl2_weyl n t ht]
        _ = ∑ j ∈ Finset.range (m + 1),
              (t ^ (((n + m - 2 * j : ℕ) : ℤ) + 1) -
               t ^ (-(((n + m - 2 * (m - j) : ℕ) : ℤ) + 1))) := by
            unfold sl2Char
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [mul_sub, ← zpow_add₀ ht, ← zpow_add₀ ht]
            congr 1
            · congr 1
              have : 2 * j ≤ n + m := by omega
              omega
            · congr 1
              have : 2 * (m - j) ≤ n + m := by omega
              omega
        _ = (∑ j ∈ Finset.range (m + 1), t ^ (((n + m - 2 * j : ℕ) : ℤ) + 1)) -
            (∑ j ∈ Finset.range (m + 1), t ^ (-(((n + m - 2 * (m - j) : ℕ) : ℤ) + 1))) :=
            Finset.sum_sub_distrib _ _
        _ = (∑ k ∈ Finset.range (m + 1), t ^ (((n + m - 2 * k : ℕ) : ℤ) + 1)) -
            (∑ k ∈ Finset.range (m + 1), t ^ (-(((n + m - 2 * k : ℕ) : ℤ) + 1))) := by
            congr 1
            exact Finset.sum_range_reflect (fun k ↦ t ^ (-(((n + m - 2 * k : ℕ) : ℤ) + 1))) (m + 1)
        _ = ∑ k ∈ Finset.range (m + 1),
              (t ^ (((n + m - 2 * k : ℕ) : ℤ) + 1) - t ^ (-(((n + m - 2 * k : ℕ) : ℤ) + 1))) :=
            (Finset.sum_sub_distrib _ _).symm
        _ = ∑ k ∈ Finset.range (m + 1), (t - t⁻¹) * sl2Char (n + m - 2 * k) t :=
            Finset.sum_congr rfl fun k _ ↦ (sl2_weyl (n + m - 2 * k) t ht).symm
        _ = (t - t⁻¹) * ∑ k ∈ Finset.range (m + 1), sl2Char (n + m - 2 * k) t :=
            (Finset.mul_sum _ _ _).symm
    exact mul_left_cancel₀ hne hmul
  · -- 3. A_2 Weyl dimension integrality
    intro a b
    rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rcases Nat.even_or_odd b with ⟨l, rfl⟩ | ⟨l, rfl⟩
      · exact ⟨(2 * k + 1) * (2 * l + 1) * (k + l + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (l + 1) * (2 * k + 2 * l + 3), by ring⟩
    · exact ⟨(k + 1) * (b + 1) * (2 * k + b + 3), by ring⟩
  · -- 4. Finite A_n quiver Euler form is positive definite
    intro n hn v q
    have h2q : 2 * q = v ⟨0, by omega⟩ ^ 2 +
        (∑ i : Fin (n - 1), (v ⟨i.1, by omega⟩ - v ⟨i.1 + 1, by omega⟩) ^ 2) +
        v ⟨n - 1, by omega⟩ ^ 2 := by
      have hsq : ∑ i : Fin (n - 1), (v ⟨i.1, by omega⟩ - v ⟨i.1 + 1, by omega⟩) ^ 2 =
          (∑ i : Fin (n - 1), v ⟨i.1, by omega⟩ ^ 2) +
          (∑ i : Fin (n - 1), v ⟨i.1 + 1, by omega⟩ ^ 2) -
          2 * ∑ i : Fin (n - 1), v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩ := by
        have h2 : ∑ i : Fin (n - 1), 2 * v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩ = 2 * ∑ i : Fin (n - 1), v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [h2]; ring
      have hleft : (∑ i : Fin (n - 1), v ⟨i.1, by omega⟩ ^ 2) + v ⟨n - 1, by omega⟩ ^ 2 =
          ∑ i : Fin n, v i ^ 2 := by
        cases n with
        | zero => omega
        | succ m =>
          rw [Fin.sum_univ_castSucc]; rfl
      have hright : v ⟨0, by omega⟩ ^ 2 + (∑ i : Fin (n - 1), v ⟨i.1 + 1, by omega⟩ ^ 2) =
          ∑ i : Fin n, v i ^ 2 := by
        cases n with
        | zero => omega
        | succ m =>
          rw [Fin.sum_univ_succ]; rfl
      rw [hsq]
      dsimp only [q]
      linarith
    have hsum_nn : 0 ≤ ∑ i : Fin (n - 1), (v ⟨i.1, by omega⟩ - v ⟨i.1 + 1, by omega⟩) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnn : 0 ≤ q := by nlinarith [sq_nonneg (v ⟨0, by omega⟩), sq_nonneg (v ⟨n - 1, by omega⟩)]
    refine ⟨hnn, ⟨?_, ?_⟩⟩
    · intro hq0
      have hz : v ⟨0, by omega⟩ ^ 2 +
          (∑ i : Fin (n - 1), (v ⟨i.1, by omega⟩ - v ⟨i.1 + 1, by omega⟩) ^ 2) +
          v ⟨n - 1, by omega⟩ ^ 2 = 0 := by linarith
      have hv0 : v ⟨0, by omega⟩ = 0 := by
        nlinarith [sq_nonneg (v ⟨0, by omega⟩), sq_nonneg (v ⟨n - 1, by omega⟩)]
      have hdiffs : ∑ i : Fin (n - 1), (v ⟨i.1, by omega⟩ - v ⟨i.1 + 1, by omega⟩) ^ 2 = 0 := by
        nlinarith [sq_nonneg (v ⟨0, by omega⟩), sq_nonneg (v ⟨n - 1, by omega⟩)]
      have hd0 : ∀ i : Fin (n - 1), v ⟨i.1, by omega⟩ = v ⟨i.1 + 1, by omega⟩ := fun i ↦ by
        have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (v ⟨j.1, by omega⟩ - v ⟨j.1 + 1, by omega⟩))).mp hdiffs i (Finset.mem_univ i)
        linarith [sq_eq_zero_iff.mp h]
      funext ⟨k, hk⟩
      induction k with
      | zero => exact hv0
      | succ m ih =>
        have h1 := hd0 ⟨m, by omega⟩
        dsimp only at h1
        rw [← h1]
        exact ih (by omega)
    · rintro rfl
      simp [q]
  · -- 5. Affine Ã_n quiver Euler form is positive semidefinite with constant radical
    intro n hn v q
    let nxt : Fin n ≃ Fin n :=
      { toFun := fun i ↦ ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
        invFun := fun i ↦ ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩
        left_inv := fun ⟨k, hk⟩ ↦ by
          ext; dsimp only
          by_cases h : k + 1 < n
          · rw [Nat.mod_eq_of_lt h, show k + 1 + n - 1 = k + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hk]
          · have hk' : k + 1 = n := by omega
            rw [hk', Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        right_inv := fun ⟨k, hk⟩ ↦ by
          ext; dsimp only
          by_cases h : k = 0
          · subst h
            rw [zero_add, show (n - 1) % n = n - 1 from Nat.mod_eq_of_lt (by omega),
              show n - 1 + 1 = n by omega, Nat.mod_self]
          · rw [show k + n - 1 = (k - 1) + n by omega, Nat.add_mod_right,
              show (k - 1) % n = k - 1 from Nat.mod_eq_of_lt (by omega),
              show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk] }
    have hshift : ∑ i : Fin n, v (nxt i) ^ 2 = ∑ i : Fin n, v i ^ 2 :=
      Equiv.sum_comp nxt (fun i ↦ v i ^ 2)
    have h2q : 2 * q = ∑ i : Fin n, (v i - v (nxt i)) ^ 2 := by
      have hsq : ∑ i : Fin n, (v i - v (nxt i)) ^ 2 =
          (∑ i : Fin n, v i ^ 2) + (∑ i : Fin n, v (nxt i) ^ 2) -
          2 * ∑ i : Fin n, v i * v (nxt i) := by
        have h2 : ∑ i : Fin n, 2 * v i * v (nxt i) = 2 * ∑ i : Fin n, v i * v (nxt i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [h2]; ring
      have hq_def : q = (∑ i : Fin n, v i ^ 2) - ∑ i : Fin n, v i * v (nxt i) := rfl
      rw [hsq, hshift, hq_def]; ring
    have hsum_nn : 0 ≤ ∑ i : Fin n, (v i - v (nxt i)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine ⟨by linarith, ⟨?_, ?_⟩⟩
    · intro hq0
      have hz : ∑ i : Fin n, (v i - v (nxt i)) ^ 2 = 0 := by linarith
      have hd : ∀ i : Fin n, v i = v (nxt i) := fun i ↦ by
        have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (v j - v (nxt j)))).mp hz i (Finset.mem_univ i)
        linarith [sq_eq_zero_iff.mp h]
      have h0 : ∀ k : ℕ, (hk : k < n) → v ⟨k, hk⟩ = v ⟨0, by omega⟩ := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          have hstep := hd ⟨m, by omega⟩
          have hnxt : nxt ⟨m, by omega⟩ = ⟨m + 1, hm⟩ := by
            ext; dsimp only [nxt]; exact Nat.mod_eq_of_lt hm
          rw [hnxt] at hstep
          rw [← hstep]
          exact ih (by omega)
      intro i j
      rw [h0 i.1 i.2, h0 j.1 j.2]
    · intro hconst
      have hz : ∑ i : Fin n, (v i - v (nxt i)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hconst i (nxt i)]; simp
      linarith
