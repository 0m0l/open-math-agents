import OMAStatements.S_mo_58885
import Mathlib

namespace OMA.P_mo_58885

open Set

private theorem polygon_exists (p : ℕ → ℂ) (m : ℕ) :
    ∃ γ : ℝ → ℂ, Continuous γ ∧
      (∀ i < m, EqOn γ (fun t => AffineMap.lineMap (p i) (p (i + 1)) (t - i))
        (Icc (i : ℝ) ((i : ℝ) + 1))) ∧
      γ (m : ℝ) = p m := by
  induction m with
  | zero =>
      exact ⟨fun _ => p 0, continuous_const, fun _ hi => (Nat.not_lt_zero _ hi).elim, rfl⟩
  | succ m ih =>
      obtain ⟨γ, hγ, hsegments, hfinish⟩ := ih
      let edge (t : ℝ) := AffineMap.lineMap (p m) (p (m + 1)) (t - m)
      let δ := (Iic (m : ℝ)).piecewise γ edge
      have hedge : Continuous edge :=
        AffineMap.lineMap_continuous.comp (continuous_id.sub continuous_const)
      have hstart : edge (m : ℝ) = p m := by simp [edge]
      have hnext : edge ((m + 1 : ℕ) : ℝ) = p (m + 1) := by simp [edge, Nat.cast_succ]
      refine ⟨δ, continuous_piecewise ?_ hγ.continuousOn hedge.continuousOn, ?_, ?_⟩
      · intro t ht
        rw [frontier_Iic, mem_singleton_iff] at ht
        rw [ht, hfinish, hstart]
      · intro i hi t ht
        by_cases him : i < m
        · have hright : (i : ℝ) + 1 ≤ (m : ℝ) := by
            exact_mod_cast (show i + 1 ≤ m by omega)
          have hmem : t ∈ Iic (m : ℝ) := mem_Iic.2 (ht.2.trans hright)
          exact (piecewise_eq_of_mem (Iic (m : ℝ)) γ edge hmem).trans (hsegments i him ht)
        · have heq : i = m := by omega
          subst i
          by_cases htm : t ≤ (m : ℝ)
          · have heq : t = (m : ℝ) := htm.antisymm ht.1
            subst t
            have hmem : (m : ℝ) ∈ Iic (m : ℝ) := mem_Iic.2 le_rfl
            exact (piecewise_eq_of_mem (Iic (m : ℝ)) γ edge hmem).trans
              (hfinish.trans hstart.symm)
          · exact piecewise_eq_of_notMem (Iic (m : ℝ)) γ edge
              (fun hmem => htm (mem_Iic.1 hmem))
      · have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
        have hmem : ((m + 1 : ℕ) : ℝ) ∉ Iic (m : ℝ) :=
          fun hmem => (not_le_of_gt hlt) (mem_Iic.1 hmem)
        exact (piecewise_eq_of_notMem (Iic (m : ℝ)) γ edge hmem).trans hnext

private theorem segment_length (a b : ℂ) (k : ℝ) :
    eVariationOn (fun t => AffineMap.lineMap a b (t - k)) (Icc k (k + 1)) = edist b a := by
  let edge (t : ℝ) := AffineMap.lineMap a b (t - k)
  have hLip : LipschitzWith (nndist b a) edge := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    have hsub : (s - k) - (t - k) = s - t := by ring
    simp only [edge, AffineMap.lineMap_apply_module', coe_nndist, dist_eq_norm,
      add_sub_add_right_eq_sub, ← sub_smul, hsub, norm_smul]
    rw [mul_comm]
  have hle := (hLip.lipschitzOnWith (s := (univ : Set ℝ))).comp_eVariationOn_le
    (mapsTo_univ id (Icc k (k + 1)))
  apply le_antisymm
  · rw [edist_nndist]
    have hwidth : k + 1 - k = 1 := by ring
    simpa only [Function.comp_id, eVariationOn_id_Icc, hwidth, ENNReal.ofReal_one, mul_one]
      using hle
  · have hk : k ≤ k + 1 := by linarith
    have hend : k + 1 - k = 1 := by ring
    simpa [edge, hend] using
      (eVariationOn.edist_le edge (right_mem_Icc.2 hk) (left_mem_Icc.2 hk))


open OMA.S_mo_58885

private theorem sort_visits_mono {n : ℕ} {a b : ℝ} {times : Fin n → ℝ}
    (hab : a ≤ b) (htimes : ∀ j, times j ∈ Icc a b) :
    MonotoneOn (orderedValues a b times (Tuple.sort times)) (Iic (n + 1)) := by
  intro i hi j hj hij
  change i ≤ n + 1 at hi
  change j ≤ n + 1 at hj
  by_cases hi₀ : i = 0
  · simp only [orderedValues, if_pos hi₀]
    split_ifs
    · exact le_rfl
    · exact (htimes _).1
    · exact hab
  · have hj₀ : j ≠ 0 := by omega
    simp only [orderedValues, if_neg hi₀, if_neg hj₀]
    split_ifs with hi' hj'
    · exact Tuple.monotone_sort times (by change i - 1 ≤ j - 1; omega)
    · exact (htimes _).2
    · omega
    · exact le_rfl

end OMA.P_mo_58885

open Set OMA.P_mo_58885 OMA.S_mo_58885

theorem OMA.solution : type_of% @OMA.S_mo_58885.main := by
  intro n start finish waypoints
  classical
  let cost (order : Equiv.Perm (Fin n)) :=
    let p := orderedValues start finish waypoints order
    ∑ i ∈ Finset.range (n + 1), edist (p (i + 1)) (p i)
  obtain ⟨order, _, hoptimal⟩ :=
    Finset.exists_min_image Finset.univ cost ⟨Equiv.refl _, Finset.mem_univ _⟩
  let p := orderedValues start finish waypoints order
  obtain ⟨polygon, hcontinuous, hsegments, _⟩ := polygon_exists p (n + 1)
  have hlength : eVariationOn polygon (Icc 0 ((n + 1 : ℕ) : ℝ)) = cost order := by
    have hmono : Monotone (fun i : ℕ => (i : ℝ)) := by
      intro i j hij
      change (i : ℝ) ≤ (j : ℝ)
      exact_mod_cast hij
    have hsum : (∑ i ∈ Finset.range (n + 1),
        eVariationOn polygon (Icc (i : ℝ) ((i : ℝ) + 1))) =
        eVariationOn polygon (Icc 0 ((n + 1 : ℕ) : ℝ)) := by
      simpa only [Nat.cast_zero, Nat.cast_succ] using
        (eVariationOn.sum' polygon hmono (n := n + 1))
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro i hi
    exact (eVariationOn.eq_of_eqOn (hsegments i (Finset.mem_range.1 hi))).trans
      (segment_length (p i) (p (i + 1)) (i : ℝ))
  refine ⟨order, polygon, hcontinuous.continuousOn, hsegments, hlength, ?_⟩
  intro curve a b hab _ hstart hfinish hvisit
  have hex : ∀ j, ∃ t ∈ Icc a b, curve t = waypoints j := hvisit
  choose times htimes hpoints using hex
  let order' := Tuple.sort times
  let visit := orderedValues a b times order'
  have hmem : ∀ i ≤ n + 1, visit i ∈ Icc a b := by
    intro i _
    dsimp only [visit]
    unfold orderedValues
    split_ifs
    · exact left_mem_Icc.2 hab
    · exact htimes _
    · exact right_mem_Icc.2 hab
  have hvisit' (i : ℕ) :
      curve (visit i) = orderedValues start finish waypoints order' i := by
    dsimp only [visit]
    unfold orderedValues
    split_ifs
    · exact hstart
    · exact hpoints _
    · exact hfinish
  calc
    _ = cost order := hlength
    _ ≤ cost order' := hoptimal order' (Finset.mem_univ _)
    _ = ∑ i ∈ Finset.range (n + 1), edist (curve (visit (i + 1))) (curve (visit i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hvisit']
    _ ≤ eVariationOn curve (Icc a b) :=
      eVariationOn.sum_le_of_monotoneOn_Iic (sort_visits_mono hab htimes) hmem
