import OMAStatements.S_mo_371218
import Mathlib

namespace X371218

theorem ch_sum {p : ℕ} {ι : Type*} [DecidableEq ι] (ψ : AddChar (ZMod p) ℂ) (s : Finset ι)
    (f : ι → ZMod p) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem orth {p m : ℕ} [Fact p.Prime] (v : Fin m → ZMod p) :
    ∑ x : Fin m → ZMod p, (ZMod.stdAddChar : AddChar (ZMod p) ℂ) (∑ j, v j * x j) =
      if v = 0 then (p : ℂ) ^ m else 0 := by
  classical
  have h1 : ∀ x : Fin m → ZMod p, (ZMod.stdAddChar : AddChar (ZMod p) ℂ) (∑ j, v j * x j) =
      ∏ j, (ZMod.stdAddChar : AddChar (ZMod p) ℂ) (x j * v j) := by
    intro x
    rw [ch_sum]
    simp_rw [mul_comm]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun j t => (ZMod.stdAddChar : AddChar (ZMod p) ℂ) (t * v j))]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
  split_ifs with hv
  · subst hv
    simp [ZMod.card]
  · obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra h
      exact hv (funext fun j => by_contra fun hj => h ⟨j, hj⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

end X371218

theorem OMA.solution : type_of% @OMA.S_mo_371218.main := by
  intro p m n k hp a b L hb hcov hrange
  classical
  have := Fact.mk hp
  have key : ∃ S : Finset (Fin k), S.Nonempty ∧ ∀ j, (∑ i ∈ S, a i j) = 0 := by
    by_contra hno
    have hno' : ∀ S : Finset (Fin k), S.Nonempty → ∃ j, (∑ i ∈ S, a i j) ≠ 0 := by
      intro S hS
      by_contra h
      exact hno ⟨S, hS, fun j => by_contra fun hj => h ⟨j, hj⟩⟩
    set ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar with hψ
    let w : Fin k → Fin m → ZMod p := fun i j => (a i j : ZMod p)
    have hzero : ∀ S : Finset (Fin k), S.Nonempty → (fun j => ∑ i ∈ S, w i j) ≠ 0 := by
      intro S hS hv
      obtain ⟨j, hj⟩ := hno' S hS
      apply hj
      have hmod : ((∑ i ∈ S, a i j : ℤ) : ZMod p) = 0 := by
        push_cast
        exact congrFun hv j
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
      have hup : ∑ i ∈ S, a i j < p := by
        refine lt_of_le_of_lt ?_ (hrange j).2
        calc ∑ i ∈ S, a i j ≤ ∑ i ∈ S, max (a i j) 0 :=
              Finset.sum_le_sum (fun i _ => le_max_left _ _)
          _ ≤ ∑ i, max (a i j) 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
                (fun i _ _ => le_max_right _ _)
      have hlo : -(p : ℤ) < ∑ i ∈ S, a i j := by
        refine lt_of_lt_of_le (hrange j).1 ?_
        calc ∑ i, min (a i j) 0 ≤ ∑ i ∈ S, min (a i j) 0 := by
              rw [← Finset.sum_sdiff (Finset.subset_univ S)]
              have : ∑ i ∈ Finset.univ \ S, min (a i j) 0 ≤ 0 :=
                Finset.sum_nonpos (fun i _ => min_le_right _ _)
              linarith
          _ ≤ ∑ i ∈ S, a i j := Finset.sum_le_sum (fun i _ => min_le_left _ _)
      exact Int.eq_zero_of_abs_lt_dvd hmod (abs_lt.mpr ⟨hlo, hup⟩)
    have hA : ∑ x : Fin m → ZMod p, ∏ i, (1 - ψ (∑ j, w i j * x j)) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      obtain ⟨i, hi⟩ := hcov x
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      have : (∑ j, w i j * x j) = 0 := hi
      rw [this, AddChar.map_zero_eq_one, sub_self]
    have hB : ∀ x : Fin m → ZMod p, ∏ i, (1 - ψ (∑ j, w i j * x j)) =
        ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
          (-1 : ℂ) ^ S.card * ψ (∑ j, (∑ i ∈ S, w i j) * x j) := by
      intro x
      simp_rw [sub_eq_neg_add]
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      rw [Finset.prod_const_one, mul_one, Finset.prod_neg, ← X371218.ch_sum]
      congr 2
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    simp_rw [hB] at hA
    rw [Finset.sum_comm] at hA
    simp_rw [← Finset.mul_sum, hψ, X371218.orth] at hA
    rw [Finset.sum_eq_single (∅ : Finset (Fin k))] at hA
    · have he : (fun j => ∑ i ∈ (∅ : Finset (Fin k)), w i j) = 0 := by
        funext j
        simp
      rw [if_pos he] at hA
      simp only [Finset.card_empty, pow_zero, one_mul] at hA
      exact pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero) hA
    · intro S _ hS
      rw [if_neg (hzero S (Finset.nonempty_iff_ne_empty.mpr hS)), mul_zero]
    · intro h
      exact absurd (Finset.empty_mem_powerset _) h
  obtain ⟨S, hS, hz⟩ := key
  refine ⟨S, hS, hz, ?_⟩
  have h0 : (∑ i ∈ S, (fun j => (a i j : ℝ))) = 0 := by
    funext j
    simp only [Finset.sum_apply, Pi.zero_apply]
    exact_mod_cast hz j
  simp_rw [hb]
  rw [← map_sum, h0, map_zero]
