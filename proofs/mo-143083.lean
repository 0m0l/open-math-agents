import OMAStatements.S_mo_143083
import Mathlib

open OMA.S_mo_143083 in
theorem OMA.solution : type_of% @OMA.S_mo_143083.main := by
  intro n A
  have hfwd : (∀ i j, i ≠ j → 2 ∣ A i j + A j i) → ∀ P : Fin n → Fin n → ℤ,
      (∀ i j, P i j = P j i) → (∀ i, 2 ∣ P i i) → 2 ∣ period A P := by
    intro hA P hsym hdiag
    have hA2 : ∀ i j, ((A i j : ZMod 2) + (A j i : ZMod 2)) = 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        exact CharTwo.add_self_eq_zero _
      · have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (A i j + A j i) 2).mpr
          (by exact_mod_cast hA i j hij)
        push_cast at h
        exact h
    have hP2 : ∀ i, (P i i : ZMod 2) = 0 := fun i =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd (P i i) 2).mpr (by exact_mod_cast hdiag i)
    have key : ∑ x : Fin n × Fin n, (A x.1 x.2 : ZMod 2) * (P x.1 x.2 : ZMod 2) = 0 := by
      refine Finset.sum_involution (fun x _ => (x.2, x.1)) ?_ ?_
        (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl)
      · rintro ⟨i, j⟩ -
        show (A i j : ZMod 2) * (P i j : ZMod 2) + (A j i : ZMod 2) * (P j i : ZMod 2) = 0
        rw [hsym j i, ← add_mul, hA2 i j, zero_mul]
      · rintro ⟨i, j⟩ - hne heq
        apply hne
        have hij : j = i := congrArg Prod.fst heq
        subst hij
        show (A j j : ZMod 2) * (P j j : ZMod 2) = 0
        rw [hP2 j, mul_zero]
    rw [Fintype.sum_prod_type] at key
    have hz : ((period A P : ℤ) : ZMod 2) = 0 := by
      unfold period
      push_cast
      exact key
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (period A P) 2).mp hz
  have hsingle : ∀ i j : Fin n,
      period A (fun a b => (if a = i then 1 else 0) * (if b = j then 1 else 0)
        + (if a = j then 1 else 0) * (if b = i then 1 else 0)) = A i j + A j i := by
    intro i j
    unfold period
    simp [mul_add, Finset.sum_add_distrib]
  have hback : (∀ u v : Fin n → ℤ, 2 ∣ period A (fun i j => u i * v j + v i * u j)) →
      ∀ i j, i ≠ j → 2 ∣ A i j + A j i := by
    intro h i j _
    have h2 := h (fun a => if a = i then 1 else 0) (fun b => if b = j then 1 else 0)
    rw [hsingle i j] at h2
    exact h2
  have hmid : (∀ i j, i ≠ j → 2 ∣ A i j + A j i) →
      ∀ u v : Fin n → ℤ, 2 ∣ period A (fun i j => u i * v j + v i * u j) := by
    intro hA u v
    refine hfwd hA _ (fun i j => by ring) (fun i => ⟨u i * v i, by ring⟩)
  refine ⟨⟨fun h => hback (fun u v => h _ (fun i j => by ring)
    (fun i => ⟨u i * v i, by ring⟩)), hfwd⟩, ⟨hback, hmid⟩⟩
