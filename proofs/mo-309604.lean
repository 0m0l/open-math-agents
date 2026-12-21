import OMAStatements.S_mo_309604
import Mathlib

-- Problem: mo-309604
-- Upstream: https://mathoverflow.net/questions/309604
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_309604
namespace OMA.Aux_mo_309604

lemma sums {n : ℕ} (f : Fin n → ℤ) : sumFinInt f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, sumFinInt, ih]
    rfl

variable {r : ℕ → ℕ} (d : ∀ k, Fin (r k) → Fin (r (k+1)) → ℤ)

lemma twice (h : IsChainComplex r d) (k : ℕ) (f : Fin (r k) → ℤ) (j : Fin (r (k+2))) :
    cobd d (k+1) (cobd d k f) j = 0 := by
  simp only [cobd, sums, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  have e := h k i j
  rw [sums] at e
  simp_rw [← mul_assoc, mul_comm (d (k+1) _ j) (d k i _)]
  rw [← Finset.sum_mul, e, zero_mul]

lemma linear (k : ℕ) (f g : Fin (r k) → ℤ) (m : ℤ) (j : Fin (r (k+1))) :
    cobd d k (fun i => f i + m * g i) j = cobd d k f j + m * cobd d k g j := by
  simp only [cobd, sums, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

lemma liftDiff {ι : Type} (f g : ι → ℤ) (m : ℤ) (h : ∀ i, (g i - f i) % m = 0) :
    ∃ q : ι → ℤ, g = fun i => f i + m * q i := by
  refine ⟨fun i => (g i - f i) / m, ?_⟩
  funext i
  rw [Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (h i))]
  ring

end OMA.Aux_mo_309604
open OMA.Aux_mo_309604

theorem OMA.solution : type_of% @OMA.S_mo_309604.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n r d h
    let m : ℤ := ↑(2 ^ n : ℕ)
    have hm : m ≠ 0 := by unfold m; positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k f hf j
      let q := fun i => cobd d k f i / m
      have eq : cobd d k f = fun i => 0 + m * q i := by
        funext i
        rw [zero_add, show m * q i = _ from Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (hf i))]
      have e := twice d h k f j
      rw [eq, linear] at e
      simp only [cobd, sums, mul_zero, Finset.sum_const_zero, zero_add] at e
      have z : cobd d (k+1) q j = 0 := by
        rw [cobd, sums]
        exact (mul_eq_zero.mp e).resolve_left hm
      obtain ⟨w, hw⟩ := liftDiff (bockstein n d k f) q 2 (by
        intro i
        change (q i - q i % 2) % 2 = 0
        omega)
      rw [hw, linear] at z
      omega
    · intro k f g _ hg
      obtain ⟨q, rfl⟩ := liftDiff f g m hg
      refine ⟨q, fun j => ?_⟩
      unfold bockstein
      dsimp only
      rw [linear, Int.add_mul_ediv_left _ _ hm]
      exact (show ∀ x y : ℤ, ((x + y) % 2 - x % 2 - y) % 2 = 0 by omega) _ _
    · rintro k f ⟨g, hg⟩
      obtain ⟨q, rfl⟩ := liftDiff (cobd d k g) f m hg
      refine ⟨q, fun j => ?_⟩
      unfold bockstein
      rw [linear, twice d h, zero_add, Int.mul_ediv_cancel_left _ hm]
      omega
    · intro k f g _ hg j
      have e := linear d k f g 1 j
      simp only [one_mul] at e
      have eg : cobd d k g j = m * (cobd d k g j / m) :=
        (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (hg j))).symm
      unfold bockstein
      rw [e, eg, Int.add_mul_ediv_left _ _ hm, Int.mul_ediv_cancel_left _ hm]
      exact (show ∀ x y : ℤ, ((x + y) % 2 - (x % 2 + y % 2)) % 2 = 0 by omega) _ _
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (_|_|_|_|k) <;> try decide
      intro i j
      exact Fin.elim0 j
    · rintro (_|_|_|_|k) <;> try decide
      intro i j
      exact Fin.elim0 j
    · unfold IsCocycleMod
      decide
    · rintro ⟨f, hf⟩
      have e := hf 0
      change (1 - (0 + 2 * f 0)) % 2 = 0 at e
      omega
    · rintro a ha ⟨f, hf⟩
      have e := hf 0
      change ((0 + 2 * a 0) / 2 % 2 - (0 + 2 * f 0)) % 2 = 0 at e
      omega
    · intro c h
      have e := congrFun h 0
      change 0 + 2 * c 0 = 0 at e
      omega
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro (_|_|_|_|k) <;> try decide
      intro i j
      exact Fin.elim0 j
    · intro c
      funext i
      change 0 + 0 * c 0 = 0
      simp
    · rintro k hk a ⟨i, hi⟩
      interval_cases k
      · change Fin 1 at i
        fin_cases i
        · refine ⟨fun j => decide (j.val = 0), ?_⟩
          simpa [rM, pdPairM] using hi
      · change Fin 2 at i
        fin_cases i
        · refine ⟨fun j => decide (j.val = 0), ?_⟩
          simpa [rM, pdPairM] using hi
        · refine ⟨fun j => decide (j.val = 1), ?_⟩
          simpa [rM, pdPairM] using hi
      · change Fin 3 at i
        fin_cases i
        · refine ⟨fun j => decide (j.val = 0), ?_⟩
          simpa [rM, pdPairM] using hi
        · refine ⟨fun j => decide (j.val = 2), ?_⟩
          simpa [rM, pdPairM] using hi
        · refine ⟨fun j => decide (j.val = 1), ?_⟩
          simpa [rM, pdPairM] using hi
      · change Fin 3 at i
        fin_cases i
        · refine ⟨fun j => decide (j.val = 0), ?_⟩
          simpa [rM, pdPairM] using hi
        · refine ⟨fun j => decide (j.val = 2), ?_⟩
          simpa [rM, pdPairM] using hi
        · refine ⟨fun j => decide (j.val = 1), ?_⟩
          simpa [rM, pdPairM] using hi
      · change Fin 2 at i
        fin_cases i
        · refine ⟨fun j => decide (j.val = 0), ?_⟩
          simpa [rM, pdPairM] using hi
        · refine ⟨fun j => decide (j.val = 1), ?_⟩
          simpa [rM, pdPairM] using hi
      · change Fin 1 at i
        fin_cases i
        · refine ⟨fun j => decide (j.val = 0), ?_⟩
          simpa [rM, pdPairM] using hi
    · intro f _ j
      change (0 + 0 * f 0 + 0 * f 1) / 2 % 2 = 0
      simp
    · refine ⟨fun i => decide (i.val = 0), ⟨0, rfl⟩, ?_, ?_⟩
      · intro x
        simp [pdPairM, sq2Deg3M]
      · intro v hv
        funext i
        change Fin 3 at i
        fin_cases i
        · simpa [rM, pdPairM, sq2Deg3M] using hv (fun j => decide (j.val = 0))
        · simpa [rM, pdPairM, sq2Deg3M] using hv (fun j => decide (j.val = 2))
        · simpa [rM, pdPairM, sq2Deg3M] using hv (fun j => decide (j.val = 1))
  · constructor
    · unfold IsCocycleMod
      decide
    · rintro ⟨f, hf⟩
      have e := hf 1
      change (1 - (0 + 0 * f 0 + 4 * f 1)) % 2 = 0 at e
      omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (_|_|_|_|k) <;> try decide
      intro i j
      exact Fin.elim0 j
    · rintro (_|_|_|_|k) <;> try decide
      intro i j
      exact Fin.elim0 j
    · unfold IsCocycleInt
      decide
    · unfold IsCocycleMod
      decide
    · rintro ⟨f, hf⟩
      have e := hf 0
      change (1 - (0 + 0 * f 0)) % 2 = 0 at e
      omega
    · decide
    · intro j
      rfl
    · funext i
      exact Fin.elim0 i
    · decide
    · rfl
    · intro j
      exact Fin.elim0 j
