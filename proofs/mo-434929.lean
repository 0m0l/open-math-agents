import OMAStatements.S_mo_434929
import Mathlib

open Nat Finset Function Set Fin Matrix Polynomial
open Function

theorem OMA.ncard_le_of_val {n : ℕ} (s : Set (Fin n)) (t : Finset ℕ)
    (h : ∀ j ∈ s, (j : ℕ) ∈ t) : s.ncard ≤ t.card := by
  calc s.ncard = (Fin.val '' s).ncard := (ncard_image_of_injective s val_injective).symm
    _ ≤ (t : Set ℕ).ncard :=
        ncard_le_ncard (by rintro _ ⟨j, hj, rfl⟩; exact h j hj) t.finite_toSet
    _ = t.card := ncard_coe_finset t

theorem OMA.no_inj (m n k : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) (hmn : m < n) (hmk : m < 2 * k) :
    ¬ InjOn M.mulVec {x : Fin n → ℝ | (support x).ncard ≤ k} := by
  intro hinj
  let E : (Fin (m+1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi (fun j : Fin n => if h : (j : ℕ) < m + 1 then LinearMap.proj (⟨j, h⟩ : Fin (m+1))
      else 0)
  have hE : ∀ c j, E c j = if h : (j : ℕ) < m + 1 then c ⟨j, h⟩ else 0 := by
    intro c j
    simp only [E, LinearMap.pi_apply]
    split_ifs <;> simp
  let L := M.mulVecLin ∘ₗ E
  have hker : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hker
  rw [LinearMap.mem_ker] at hc
  obtain ⟨z, hzdef⟩ : ∃ z, z = E c := ⟨_, rfl⟩
  have hMz : M.mulVec z = 0 := by rw [hzdef]; exact hc
  have hz0 : z ≠ 0 := by
    intro h
    apply hc0
    funext i
    have := congrFun h ⟨i, by omega⟩
    rw [hzdef, hE] at this
    simp only [is_lt, dif_pos] at this
    simpa using this
  have hzout : ∀ j : Fin n, m + 1 ≤ (j : ℕ) → z j = 0 := by
    intro j hj
    rw [hzdef, hE, dif_neg (by omega)]
  let x : Fin n → ℝ := fun j => if (j : ℕ) < k then z j else 0
  let y : Fin n → ℝ := fun j => if (j : ℕ) < k then 0 else -z j
  have hxy : x - y = z := by
    funext j
    simp only [x, y, Pi.sub_apply]
    split_ifs <;> ring
  have hx : x ∈ {x : Fin n → ℝ | (support x).ncard ≤ k} := by
    show (support x).ncard ≤ k
    have := OMA.ncard_le_of_val (support x) (range k) (by
      intro j hj
      rw [mem_support] at hj
      simp only [x] at hj
      rw [Finset.mem_range]
      by_contra h
      exact hj (if_neg h))
    simpa using this
  have hy : y ∈ {x : Fin n → ℝ | (support x).ncard ≤ k} := by
    show (support y).ncard ≤ k
    have := OMA.ncard_le_of_val (support y) (Ico k (m + 1)) (by
      intro j hj
      rw [mem_support] at hj
      simp only [y] at hj
      rw [Finset.mem_Ico]
      constructor
      · by_contra h
        exact hj (if_pos (by omega))
      · by_contra h
        apply hj
        split_ifs with hk
        · rfl
        · rw [hzout j (by omega), neg_zero])
    simp only [Nat.card_Ico] at this
    omega
  have hMxy : M.mulVec x = M.mulVec y := by
    have : M.mulVec (x - y) = 0 := by rw [hxy]; exact hMz
    rw [mulVec_sub] at this
    exact sub_eq_zero.1 this
  have := hinj hx hy hMxy
  apply hz0
  rw [← hxy, this, sub_self]

theorem OMA.vand_zero (n K : ℕ) (z : Fin n → ℝ)
    (hz : ∀ i < K, ∑ j : Fin n, ((j : ℕ) : ℝ) ^ i * z j = 0)
    (hs : (support z).ncard ≤ K) : z = 0 := by
  by_contra hne
  obtain ⟨j0, hj0⟩ : ∃ j0, z j0 ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne (funext h)
  classical
  set S : Finset (Fin n) := univ.filter (fun j => z j ≠ 0) with hSdef
  have hS : S.card ≤ K := by
    have : (support z).ncard = S.card := by
      rw [← ncard_coe_finset]
      congr 1
      ext j
      simp [S, mem_support]
    omega
  have hj0S : j0 ∈ S := by simp [S, hj0]
  let P : Polynomial ℝ := ∏ j ∈ S.erase j0, (X - C ((j : ℕ) : ℝ))
  have hdeg : P.natDegree < K := by
    have h1 : P.natDegree ≤ (S.erase j0).card := by
      refine (natDegree_prod_le _ _).trans (le_of_eq ?_)
      have hone : ∀ i ∈ S.erase j0,
          (X - C (((i : Fin n) : ℕ) : ℝ)).natDegree = 1 :=
        fun i _ => natDegree_X_sub_C _
      rw [sum_congr rfl hone]
      simp
    have h2 : (S.erase j0).card = S.card - 1 := card_erase_of_mem hj0S
    have h3 : 0 < S.card := card_pos.2 ⟨j0, hj0S⟩
    omega
  have h1 : ∑ j : Fin n, z j * P.eval ((j : ℕ) : ℝ) = 0 := by
    have hev : ∀ j : Fin n, P.eval ((j : ℕ) : ℝ) =
        ∑ i ∈ range K, P.coeff i * ((j : ℕ) : ℝ) ^ i :=
      fun j => eval_eq_sum_range' hdeg _
    simp_rw [hev, mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro i hi
    have := hz i (Finset.mem_range.1 hi)
    calc ∑ j : Fin n, z j * (P.coeff i * ((j : ℕ) : ℝ) ^ i)
        = P.coeff i * ∑ j : Fin n, ((j : ℕ) : ℝ) ^ i * z j := by
          rw [mul_sum]; apply sum_congr rfl; intro j _; ring
      _ = 0 := by rw [this, mul_zero]
  have h2 : ∑ j : Fin n, z j * P.eval ((j : ℕ) : ℝ) = z j0 * P.eval ((j0 : ℕ) : ℝ) := by
    apply sum_eq_single j0
    · intro j _ hj
      by_cases hzj : z j = 0
      · simp [hzj]
      · have hjS : j ∈ S.erase j0 := mem_erase.2 ⟨hj, by simp [S, hzj]⟩
        have : P.eval ((j : ℕ) : ℝ) = 0 := by
          simp only [P, eval_prod, eval_sub, eval_X,
            eval_C]
          exact prod_eq_zero hjS (sub_self _)
        simp [this]
    · intro h; exact absurd (Finset.mem_univ j0) h
  have h3 : P.eval ((j0 : ℕ) : ℝ) ≠ 0 := by
    simp only [P, eval_prod, eval_sub, eval_X, eval_C]
    rw [prod_ne_zero_iff]
    intro j hj
    have hne : j ≠ j0 := ne_of_mem_erase hj
    intro h
    apply hne
    have : ((j0 : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by linarith
    exact (Fin.ext (by exact_mod_cast this)).symm
  rw [h1] at h2
  exact mul_ne_zero hj0 h3 h2.symm

theorem OMA.vand_inj (n k : ℕ) :
    InjOn (mulVec (fun (i : Fin (2 * k)) (j : Fin n) => ((j : ℕ) : ℝ) ^ (i : ℕ)))
      {x : Fin n → ℝ | (support x).ncard ≤ k} := by
  intro x hx y hy hxy
  have hz := OMA.vand_zero n (2 * k) (x - y) ?_ ?_
  · exact sub_eq_zero.1 hz
  · intro i hi
    have := congrFun hxy ⟨i, hi⟩
    simp only [mulVec, dotProduct] at this
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]
    linarith
  · have hsub : support (x - y) ⊆ support x ∪ support y := by
      intro j hj
      simp only [mem_support, Pi.sub_apply] at hj
      by_contra h
      simp only [mem_union, mem_support, not_or, not_not] at h
      exact hj (by rw [h.1, h.2, sub_zero])
    have hx' : (support x).ncard ≤ k := hx
    have hy' : (support y).ncard ≤ k := hy
    calc (support (x - y)).ncard ≤ (support x ∪ support y).ncard :=
          ncard_le_ncard hsub (toFinite _)
      _ ≤ (support x).ncard + (support y).ncard := ncard_union_le _ _
      _ ≤ 2 * k := by omega

theorem OMA.solution : type_of% @OMA.S_mo_434929.main := by
  intro n k
  dsimp only
  split_ifs with h
  · constructor
    · exact ⟨h, _, OMA.vand_inj n k⟩
    · rintro m ⟨hmn, M, hM⟩
      by_contra hlt
      push_neg at hlt
      exact OMA.no_inj m n k M hmn hlt hM
  · ext m
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and, not_exists]
    intro hmn M hM
    exact OMA.no_inj m n k M hmn (by omega) hM
