import OMAStatements.S_mo_263675
import Mathlib

open OMA.S_mo_263675

theorem OMA.solution : type_of% @OMA.S_mo_263675.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h11 m; exact ⟨by omega, by omega, by push_cast; ring⟩
  · intro K _ n A h2 hskew hdet
    have hEq : A.det = (-1 : K) ^ n * A.det := by
      calc A.det = A.transpose.det := (Matrix.det_transpose A).symm
        _ = (-A).det := by rw [hskew]
        _ = (-1 : K) ^ n * A.det := by rw [Matrix.det_neg, Fintype.card_fin]
    have hpow : (-1 : K) ^ n = 1 :=
      mul_right_cancel₀ hdet (by rw [one_mul]; exact hEq.symm)
    by_contra hodd
    have ho : Odd n := Nat.not_even_iff_odd.mp hodd
    rw [ho.neg_one_pow] at hpow
    have : (2 : K) = 0 := by linear_combination -hpow
    exact h2 this
  · intro m
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u v
      constructor
      · unfold sympForm
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      · unfold sympForm
        exact Finset.sum_eq_zero fun i _ => by ring
    · intro u hu
      funext j
      by_cases hj : j.val < m + 1
      · let e : Fin (2 * (m + 1)) → ℚ := fun k => if k = ⟨m + 1 + j.val, by omega⟩ then 1 else 0
        have h := hu e
        unfold sympForm at h
        rw [Finset.sum_eq_single (⟨j.val, hj⟩ : Fin (m + 1))] at h
        · have hne : j ≠ ⟨m + 1 + j.val, by omega⟩ := by
            intro h'; have := congrArg Fin.val h'; change j.val = m + 1 + j.val at this; omega
          simp [e, hne] at h
          exact h
        · intro i _ hi
          have hne1 : (⟨m + 1 + i.val, by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨m + 1 + j.val, by omega⟩ := by
            intro h'; have := congrArg Fin.val h'; change m + 1 + i.val = m + 1 + j.val at this
            exact hi (Fin.ext (by change i.val = j.val; omega))
          have hne2 : (⟨i.val, by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨m + 1 + j.val, by omega⟩ := by
            intro h'; have := congrArg Fin.val h'; change i.val = m + 1 + j.val at this
            have hi_lt := i.isLt; omega
          simp [e, hne1, hne2]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · let idx : Fin (m + 1) := ⟨j.val - (m + 1), by omega⟩
        let e : Fin (2 * (m + 1)) → ℚ := fun k => if k = ⟨idx.val, by omega⟩ then 1 else 0
        have h := hu e
        unfold sympForm at h
        rw [Finset.sum_eq_single idx] at h
        · have hne : (⟨m + 1 + idx.val, by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨idx.val, by omega⟩ := by
            intro h'; have := congrArg Fin.val h'; change m + 1 + idx.val = idx.val at this; omega
          simp [e, hne] at h
          have heq : (⟨m + 1 + idx.val, by omega⟩ : Fin (2 * (m + 1))) = j :=
            Fin.ext (by change m + 1 + (j.val - (m + 1)) = j.val; omega)
          rwa [heq] at h
        · intro i _ hi
          have hne1 : (⟨m + 1 + i.val, by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨idx.val, by omega⟩ := by
            intro h'; have := congrArg Fin.val h'; change m + 1 + i.val = idx.val at this; omega
          have hne2 : (⟨i.val, by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨idx.val, by omega⟩ := by
            intro h'; have := congrArg Fin.val h'; change i.val = idx.val at this
            exact hi (Fin.ext this)
          simp [e, hne1, hne2]
        · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro u v hu hv
      unfold sympForm
      exact Finset.sum_eq_zero fun i _ => by rw [hu i, hv i]; ring
    · intro u hu i
      let e : Fin (2 * (m + 1)) → ℚ := fun k => if k = ⟨i.val, by omega⟩ then 1 else 0
      have he_mem : e ∈ lagSub m := fun k => by
        change (if (⟨m + 1 + k.val, by omega⟩ : Fin (2 * (m + 1))) = ⟨i.val, by omega⟩ then (1 : ℚ) else 0) = 0
        rw [if_neg]; intro h'; have := congrArg Fin.val h'; change m + 1 + k.val = i.val at this; omega
      have h := hu e he_mem
      unfold sympForm at h
      rw [Finset.sum_eq_single i] at h
      · have hne : (⟨m + 1 + i.val, by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨i.val, by omega⟩ := by
          intro h'; have := congrArg Fin.val h'; change m + 1 + i.val = i.val at this; omega
        simp [e, hne] at h; exact h
      · intro k _ hk
        have hne1 : (⟨m + 1 + k.val, by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨i.val, by omega⟩ := by
          intro h'; have := congrArg Fin.val h'; change m + 1 + k.val = i.val at this; omega
        have hne2 : (⟨k.val, by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨i.val, by omega⟩ := by
          intro h'; have := congrArg Fin.val h'; change k.val = i.val at this
          exact hk (Fin.ext this)
        simp [e, hne1, hne2]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · let iso : lagSub m ≃ₗ[ℚ] (Fin (m + 1) → ℚ) :=
        { toFun := fun u i => u.1 ⟨i.val, by omega⟩
          invFun := fun w => ⟨fun j => if h : j.val < m + 1 then w ⟨j.val, h⟩ else 0,
            fun i => dif_neg (by change ¬ (m + 1 + i.val < m + 1); omega)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun ⟨u, hu⟩ => Subtype.ext (funext fun j => by
            by_cases hj : j.val < m + 1
            · change (if h : j.val < m + 1 then u ⟨j.val, by omega⟩ else 0) = u j
              rw [dif_pos hj]
            · change (if h : j.val < m + 1 then u ⟨j.val, by omega⟩ else 0) = u j
              rw [dif_neg hj]
              have := hu ⟨j.val - (m + 1), by omega⟩
              rw [show (⟨m + 1 + (j.val - (m + 1)), by omega⟩ : Fin (2 * (m + 1))) = j from
                Fin.ext (by change m + 1 + (j.val - (m + 1)) = j.val; omega)] at this
              exact this.symm)
          right_inv := fun w => funext fun i => dif_pos i.isLt }
      rw [iso.finrank_eq]; simp
