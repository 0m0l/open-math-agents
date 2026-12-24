import OMAStatements.S_mo_361395
import Mathlib

open OMA.S_mo_361395 in
theorem OMA.solution : type_of% @OMA.S_mo_361395.main := by
  intro k d c a ha
  classical
  set T : Finset (Fin k → ℕ) := (Fintype.piFinset fun _ : Fin k => Finset.range (c+1)).filter
    (fun x => ∑ i, a i * x i = c) with hTdef
  have hT : ∀ x, x ∈ T ↔ ∑ i, a i * x i = c := by
    intro x
    simp only [hTdef, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨fun i => ?_, h⟩
      have h1 : a i * x i ≤ ∑ j, a j * x j :=
        Finset.single_le_sum (f := fun j => a j * x j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 : x i ≤ a i * x i := Nat.le_mul_of_pos_left _ (ha i)
      omega
  let bad : (Fin k → ℕ) → Finset (Fin k) := fun x => Finset.univ.filter fun i => d + 1 ≤ x i
  have step1 : {x : Fin k → ℕ | (∀ i, x i ≤ d) ∧ ∑ i, a i * x i = c} =
      ↑(T.filter fun x => bad x = ∅) := by
    ext x
    simp only [Set.mem_setOf_eq, Finset.coe_filter, hT, bad, Finset.filter_eq_empty_iff,
      Finset.mem_univ, true_implies, not_le]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, fun i => by have := h1 i; omega⟩
    · rintro ⟨h2, h1⟩; exact ⟨fun i => by have := @h1 i; omega, h2⟩
  have key : ∀ x : Fin k → ℕ, ((if bad x = ∅ then 1 else 0 : ℤ)) =
      ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset, if A ⊆ bad x then (-1 : ℤ) ^ A.card else 0 := by
    intro x
    rw [← Finset.sum_powerset_neg_one_pow_card, ← Finset.sum_filter]
    congr 1
    ext A; simp
  have step2 : ∀ A : Finset (Fin k),
      (((T.filter fun x => A ⊆ bad x).card : ℕ) : ℤ) =
        (f a ((c : ℤ) - (d + 1) * ∑ i ∈ A, (a i : ℤ)) : ℤ) := by
    intro A
    let g : (Fin k → ℕ) → (Fin k → ℕ) := fun y i => y i + if i ∈ A then d + 1 else 0
    have ginj : Function.Injective g := by
      intro y z h; funext i
      have := congrFun h i
      simp only [g] at this; omega
    have hg : ∀ y, ((∑ i, a i * g y i : ℕ) : ℤ) =
        ((∑ i, a i * y i : ℕ) : ℤ) + (d + 1) * ∑ i ∈ A, (a i : ℤ) := by
      intro y
      push_cast
      simp only [g, Nat.cast_add, mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      simp [Finset.sum_ite_mem, mul_comm, mul_ite]
    have heq : (↑(T.filter fun x => A ⊆ bad x) : Set (Fin k → ℕ)) =
        g '' {y : Fin k → ℕ | ((∑ i, a i * y i : ℕ) : ℤ) = (c : ℤ) - (d + 1) * ∑ i ∈ A, (a i : ℤ)} := by
      ext x
      simp only [Finset.coe_filter, hT, Set.mem_setOf_eq, Set.mem_image]
      constructor
      · rintro ⟨hx, hA⟩
        have hb : ∀ i ∈ A, d + 1 ≤ x i := by
          intro i hi; have := hA hi; simpa [bad] using this
        refine ⟨fun i => x i - if i ∈ A then d + 1 else 0, ?_, ?_⟩
        · have hgx : g (fun i => x i - if i ∈ A then d + 1 else 0) = x := by
            funext i
            by_cases hi : i ∈ A
            · have := hb i hi; simp [g, hi]; omega
            · simp [g, hi]
          have := hg (fun i => x i - if i ∈ A then d + 1 else 0)
          rw [hgx, hx] at this
          linarith
        · funext i
          by_cases hi : i ∈ A
          · have := hb i hi; simp [g, hi]; omega
          · simp [g, hi]
      · rintro ⟨y, hy, rfl⟩
        refine ⟨?_, ?_⟩
        · have := hg y
          have h2 : ((∑ i, a i * g y i : ℕ) : ℤ) = (c : ℤ) := by rw [this, hy]; ring
          exact_mod_cast h2
        · intro i hi
          simp [bad, g, hi]; omega
    have hc : (T.filter fun x => A ⊆ bad x).card = Set.ncard
        {y : Fin k → ℕ | ((∑ i, a i * y i : ℕ) : ℤ) = (c : ℤ) - (d + 1) * ∑ i ∈ A, (a i : ℤ)} := by
      rw [← Set.ncard_coe_finset, heq, Set.ncard_image_of_injective _ ginj]
    simp only [f]
    exact_mod_cast hc
  rw [step1, Set.ncard_coe_finset, Finset.card_filter]
  push_cast
  simp_rw [key]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← step2 A]
  push_cast
  ring
