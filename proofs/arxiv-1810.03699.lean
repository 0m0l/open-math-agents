import OMAStatements.S_arxiv_1810_03699
import Mathlib

open MvPolynomial Finset OMA.S_arxiv_1810_03699

namespace OMA.S_arxiv_1810_03699.Aux

noncomputable def g (W : Finset ℕ) : MvPolynomial (Fin 2) ℤ :=
  X 0 ^ W.card * (1 + X 1) ^ (W.filter fun i => i + 1 ∈ W).card

noncomputable def S (k : ℕ) : MvPolynomial (Fin 2) ℤ := ∑ W ∈ (range k).powerset, g W

noncomputable def T (k : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ W ∈ (range k).powerset, if k - 1 ∈ W then g W else 0

lemma pf_eq (k : ℕ) : partitionFunction k = S k := by
  unfold partitionFunction partitions S
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun W hW => ?_
  have hW' : W ⊆ range k := mem_powerset.mp hW
  have hE : (W.filter fun i => i + 1 ∈ W) ⊆ range (k - 1) := by
    intro i hi
    simp only [mem_filter] at hi
    have := hW' hi.2
    simp only [mem_range] at this ⊢
    omega
  have key : ∑ B ∈ (range (k - 1)).powerset,
      (if (∀ i ∈ B, i ∈ W ∧ i + 1 ∈ W) then weight (W, B) else 0)
      = ∑ B ∈ (W.filter fun i => i + 1 ∈ W).powerset, weight (W, B) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext B
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨_, h⟩ i hi
      exact mem_filter.mpr (h i hi)
    · intro h
      refine ⟨h.trans hE, fun i hi => ?_⟩
      exact mem_filter.mp (h hi)
  simp only [Finset.mem_product] at *
  rw [key]
  unfold weight g
  have : ∀ B ∈ (W.filter fun i => i + 1 ∈ W).powerset,
      (X 0 ^ (W, B).1.card * X 1 ^ (W, B).2.card : MvPolynomial (Fin 2) ℤ)
        = X 0 ^ W.card * (X 1 ^ B.card * 1 ^ ((W.filter fun i => i + 1 ∈ W).card - B.card)) := by
    intro B _; simp
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow, add_comm]

lemma S_zero : S 0 = 1 := by simp [S, g]

lemma T_zero : T 0 = 0 := by simp [T]

lemma adj_insert (k : ℕ) (t : Finset ℕ) (ht : t ⊆ range k) :
    ((insert k t).filter fun i => i + 1 ∈ insert k t).card
      = (t.filter fun i => i + 1 ∈ t).card + (if k - 1 ∈ t then 1 else 0) := by
  have hk : k ∉ t := fun h => by simpa using ht h
  have hk1 : ∀ i ∈ t, i < k := fun i hi => by simpa using ht hi
  have h1 : ((insert k t).filter fun i => i + 1 ∈ insert k t)
      = (t.filter fun i => i + 1 ∈ t) ∪ (t.filter fun i => i + 1 = k) := by
    ext i
    simp only [mem_filter, mem_insert, mem_union]
    constructor
    · rintro ⟨hi, hi1⟩
      rcases hi with rfl | hi
      · rcases hi1 with h | h
        · omega
        · have := hk1 _ h; omega
      · rcases hi1 with h | h
        · right; exact ⟨hi, h⟩
        · left; exact ⟨hi, h⟩
    · rintro (⟨hi, h⟩ | ⟨hi, h⟩)
      · exact ⟨Or.inr hi, Or.inr h⟩
      · exact ⟨Or.inr hi, Or.inl h⟩
  rw [h1, Finset.card_union_of_disjoint]
  · congr 1
    by_cases h : k - 1 ∈ t
    · rw [if_pos h]
      rw [Finset.card_eq_one]
      refine ⟨k - 1, ?_⟩
      ext i
      simp only [mem_filter, mem_singleton]
      have := hk1 _ h
      constructor
      · rintro ⟨_, h2⟩; omega
      · rintro rfl; exact ⟨h, by omega⟩
    · rw [if_neg h]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi h2
      apply h
      have : i = k - 1 := by omega
      rwa [← this]
  · rw [Finset.disjoint_left]
    intro i hi hj
    simp only [mem_filter] at hi hj
    exact hk (by rw [← hj.2]; exact hi.2)

lemma g_insert (k : ℕ) (t : Finset ℕ) (ht : t ⊆ range k) :
    g (insert k t) = X 0 * (g t * (1 + X 1 * if k - 1 ∈ t then 1 else 0)) := by
  have hk : k ∉ t := fun h => by simpa using ht h
  unfold g
  rw [Finset.card_insert_of_notMem hk, adj_insert k t ht]
  by_cases h : k - 1 ∈ t <;> simp [h, pow_succ] <;> ring

lemma sum_g_insert (k : ℕ) :
    ∑ t ∈ (range k).powerset, g (insert k t)
      = X 0 * (S k + X 1 * T k) := by
  have h : ∀ t ∈ (range k).powerset, g (insert k t)
      = X 0 * (g t + X 1 * (if k - 1 ∈ t then g t else 0)) := by
    intro t ht
    rw [g_insert k t (mem_powerset.mp ht)]
    by_cases h : k - 1 ∈ t <;> simp [h] <;> ring
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

lemma S_succ (k : ℕ) : S (k + 1) = (1 + X 0) * S k + X 0 * X 1 * T k := by
  have hr : range (k + 1) = insert k (range k) := Finset.range_add_one
  have h : S (k + 1) = S k + ∑ t ∈ (range k).powerset, g (insert k t) := by
    unfold S
    rw [hr, Finset.sum_powerset_insert (by simp)]
  rw [h, sum_g_insert]
  ring

lemma T_succ (k : ℕ) : T (k + 1) = X 0 * S k + X 0 * X 1 * T k := by
  have hr : range (k + 1) = insert k (range k) := Finset.range_add_one
  have h : T (k + 1) = ∑ t ∈ (range k).powerset, g (insert k t) := by
    unfold T
    rw [hr, Finset.sum_powerset_insert (by simp)]
    have h0 : ∑ t ∈ (range k).powerset, (if k + 1 - 1 ∈ t then g t else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      have : k ∉ t := fun h => by simpa using (mem_powerset.mp ht) h
      simp [this]
    rw [h0, zero_add]
    apply Finset.sum_congr rfl
    intro t ht
    have : k ∉ t := fun h => by simpa using (mem_powerset.mp ht) h
    simp
  rw [h, sum_g_insert]
  ring

noncomputable def E (a b : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  ((1 + X 0) * ((1 + X 0) * a + X 0 * X 1 * b) + X 0 * X 1 * (X 0 * a + X 0 * X 1 * b)) * a
    - ((1 + X 0) * a + X 0 * X 1 * b) ^ 2

lemma E_step (a b : MvPolynomial (Fin 2) ℤ) :
    E ((1 + X 0) * a + X 0 * X 1 * b) (X 0 * a + X 0 * X 1 * b) = X 0 * X 1 * E a b := by
  unfold E; ring

lemma cass_aux (k : ℕ) : E (S k) (T k) = X 0 ^ (k + 2) * X 1 ^ (k + 1) := by
  induction k with
  | zero => rw [S_zero, T_zero]; unfold E; ring
  | succ n ih =>
    rw [S_succ, T_succ, E_step, ih]; ring

lemma cassini (k : ℕ) :
    S (k + 2) * S k - S (k + 1) ^ 2 = X 0 ^ (k + 2) * X 1 ^ (k + 1) := by
  rw [← cass_aux k, S_succ (k + 1), S_succ k, T_succ k]
  unfold E
  ring

theorem pf_cassini (j : ℕ) :
    partitionFunction (j + 2) * partitionFunction j
      = X 0 ^ (j + 2) * X 1 ^ (j + 1) + partitionFunction (j + 1) ^ 2 := by
  rw [pf_eq, pf_eq, pf_eq]
  have := cassini j
  linear_combination this

lemma pf_ne_zero (j : ℕ) : partitionFunction j ≠ 0 := by
  intro h
  have h1 := congrArg (MvPolynomial.eval (fun _ => (1 : ℤ))) h
  rw [map_zero] at h1
  unfold partitionFunction at h1
  rw [map_sum] at h1
  have hmem : ((∅ : Finset ℕ), (∅ : Finset ℕ)) ∈ partitions j := by
    simp [partitions]
  have hnn : ∀ p ∈ partitions j, 0 ≤ MvPolynomial.eval (fun _ => (1 : ℤ)) (weight p) := by
    intro p _
    simp [weight]
  have := Finset.single_le_sum hnn hmem
  have h2 : MvPolynomial.eval (fun _ => (1 : ℤ)) (weight ((∅ : Finset ℕ), (∅ : Finset ℕ))) = 1 := by
    simp [weight]
  omega

end OMA.S_arxiv_1810_03699.Aux

open OMA.S_arxiv_1810_03699.Aux in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_03699.main := by
  refine ⟨?_, ?_⟩
  · intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    simpa using pf_cassini j
  · intro F h0 h1 hrec k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k, ih with
      | 0, _ => rw [h0, pf_eq, S_zero]
      | 1, _ =>
        have h := S_succ 0
        rw [S_zero, T_zero] at h
        rw [h1, pf_eq]
        rw [zero_add] at h
        rw [h]; ring
      | j + 2, ih =>
        have hj := ih j (by omega)
        have hj1 := ih (j + 1) (by omega)
        have e1 := hrec (j + 2) (by omega)
        have e2 := pf_cassini j
        simp only [Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega] at e1
        rw [hj, hj1] at e1
        exact mul_right_cancel₀ (pf_ne_zero j) (by rw [e1, e2])
