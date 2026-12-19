import OMAStatements.S_mo_244054
import Mathlib

open OMA.S_mo_244054 in
theorem OMA.solution : type_of% @OMA.S_mo_244054.main := by
  intro ι _ pos tris hdet _ hconn D hD g ℓ
  classical
  have gadd1 : ∀ (t : ι × ι × ι) (u w : ι → ℝ),
      (grad pos t (u + w)).1 = (grad pos t u).1 + (grad pos t w).1 := by
    intro t u w
    simp only [grad, Pi.add_apply]
    ring
  have gadd2 : ∀ (t : ι × ι × ι) (u w : ι → ℝ),
      (grad pos t (u + w)).2 = (grad pos t u).2 + (grad pos t w).2 := by
    intro t u w
    simp only [grad, Pi.add_apply]
    ring
  have gsmul1 : ∀ (t : ι × ι × ι) (c : ℝ) (u : ι → ℝ),
      (grad pos t (c • u)).1 = c * (grad pos t u).1 := by
    intro t c u
    simp only [grad, Pi.smul_apply, smul_eq_mul]
    ring
  have gsmul2 : ∀ (t : ι × ι × ι) (c : ℝ) (u : ι → ℝ),
      (grad pos t (c • u)).2 = c * (grad pos t u).2 := by
    intro t c u
    simp only [grad, Pi.smul_apply, smul_eq_mul]
    ring
  have ssymm : ∀ u v : ι → ℝ, stiff pos tris u v = stiff pos tris v u := by
    intro u v
    unfold stiff
    exact Finset.sum_congr rfl (fun t _ => by ring)
  have sadd_left : ∀ u w v : ι → ℝ,
      stiff pos tris (u + w) v = stiff pos tris u v + stiff pos tris w v := by
    intro u w v
    unfold stiff
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [gadd1, gadd2]
    ring
  have ssmul_left : ∀ (c : ℝ) (u v : ι → ℝ),
      stiff pos tris (c • u) v = c * stiff pos tris u v := by
    intro c u v
    unfold stiff
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [gsmul1, gsmul2]
    ring
  have sadd_right : ∀ u v w : ι → ℝ,
      stiff pos tris u (v + w) = stiff pos tris u v + stiff pos tris u w := by
    intro u v w
    rw [ssymm u (v + w), sadd_left, ssymm v u, ssymm w u]
  have ssmul_right : ∀ (c : ℝ) (u v : ι → ℝ),
      stiff pos tris u (c • v) = c * stiff pos tris u v := by
    intro c u v
    rw [ssymm u (c • v), ssmul_left, ssymm v u]
  have hconst : ∀ u : ι → ℝ, stiff pos tris u u = 0 →
      ∀ t ∈ tris, u t.2.1 = u t.1 ∧ u t.2.2 = u t.1 := by
    intro u hu t ht
    have hu' : ∑ s ∈ tris, (|det3 pos s| / 2) *
        ((grad pos s u).1 * (grad pos s u).1 + (grad pos s u).2 * (grad pos s u).2) = 0 := hu
    have hnn : ∀ s ∈ tris, 0 ≤ (|det3 pos s| / 2) *
        ((grad pos s u).1 * (grad pos s u).1 + (grad pos s u).2 * (grad pos s u).2) := by
      intro s _
      exact mul_nonneg (div_nonneg (abs_nonneg _) (by norm_num))
        (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hu' t ht
    have hd := hdet t ht
    have hpos : 0 < |det3 pos t| / 2 := div_pos (abs_pos.mpr hd) (by norm_num)
    have h1 : (grad pos t u).1 * (grad pos t u).1 + (grad pos t u).2 * (grad pos t u).2 = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hpos.ne'
      · exact h
    have hg1 : (grad pos t u).1 = 0 := by
      have h : (grad pos t u).1 * (grad pos t u).1 = 0 := by
        nlinarith [mul_self_nonneg (grad pos t u).1, mul_self_nonneg (grad pos t u).2]
      exact mul_self_eq_zero.mp h
    have hg2 : (grad pos t u).2 = 0 := by
      have h : (grad pos t u).2 * (grad pos t u).2 = 0 := by
        nlinarith [mul_self_nonneg (grad pos t u).1, mul_self_nonneg (grad pos t u).2]
      exact mul_self_eq_zero.mp h
    have hN1 : (u t.2.1 - u t.1) * ((pos t.2.2).2 - (pos t.1).2)
        - (u t.2.2 - u t.1) * ((pos t.2.1).2 - (pos t.1).2) = 0 := by
      have h : ((u t.2.1 - u t.1) * ((pos t.2.2).2 - (pos t.1).2)
          - (u t.2.2 - u t.1) * ((pos t.2.1).2 - (pos t.1).2)) / det3 pos t = 0 := hg1
      rcases div_eq_zero_iff.mp h with h' | h'
      · exact h'
      · exact absurd h' hd
    have hN2 : ((pos t.2.1).1 - (pos t.1).1) * (u t.2.2 - u t.1)
        - ((pos t.2.2).1 - (pos t.1).1) * (u t.2.1 - u t.1) = 0 := by
      have h : (((pos t.2.1).1 - (pos t.1).1) * (u t.2.2 - u t.1)
          - ((pos t.2.2).1 - (pos t.1).1) * (u t.2.1 - u t.1)) / det3 pos t = 0 := hg2
      rcases div_eq_zero_iff.mp h with h' | h'
      · exact h'
      · exact absurd h' hd
    have hD' : det3 pos t = ((pos t.2.1).1 - (pos t.1).1) * ((pos t.2.2).2 - (pos t.1).2)
        - ((pos t.2.2).1 - (pos t.1).1) * ((pos t.2.1).2 - (pos t.1).2) := rfl
    have hp : (u t.2.1 - u t.1) * det3 pos t = 0 := by
      rw [hD']
      linear_combination ((pos t.2.1).1 - (pos t.1).1) * hN1 + ((pos t.2.1).2 - (pos t.1).2) * hN2
    have hq : (u t.2.2 - u t.1) * det3 pos t = 0 := by
      rw [hD']
      linear_combination ((pos t.2.2).1 - (pos t.1).1) * hN1 + ((pos t.2.2).2 - (pos t.1).2) * hN2
    constructor
    · rcases mul_eq_zero.mp hp with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hd
    · rcases mul_eq_zero.mp hq with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hd
  have hall : ∀ u : ι → ℝ, stiff pos tris u u = 0 → ∀ i j, u i = u j := by
    intro u hu i j
    have hc := hconst u hu
    have hstep : ∀ x y : ι, (∃ t ∈ tris, (x = t.1 ∨ x = t.2.1 ∨ x = t.2.2) ∧
        (y = t.1 ∨ y = t.2.1 ∨ y = t.2.2)) → u x = u y := by
      rintro x y ⟨t, ht, hx, hy⟩
      obtain ⟨h1, h2⟩ := hc t ht
      have hx' : u x = u t.1 := by
        rcases hx with h | h | h
        · rw [h]
        · rw [h]; exact h1
        · rw [h]; exact h2
      have hy' : u y = u t.1 := by
        rcases hy with h | h | h
        · rw [h]
        · rw [h]; exact h1
        · rw [h]; exact h2
      rw [hx', hy']
    have hij := hconn i j
    induction hij with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans (hstep _ _ hbc)
  have hzero : ∀ u : ι → ℝ, (∀ i ∈ D, u i = 0) → stiff pos tris u u = 0 → u = 0 := by
    intro u hu0 hs
    obtain ⟨d, hd⟩ := hD
    funext i
    show u i = 0
    rw [hall u hs i d]
    exact hu0 d hd
  obtain ⟨ei, hei_def⟩ : ∃ ei : ι → ι → ℝ, ∀ i j, ei i j = if i = j then (1 : ℝ) else 0 :=
    ⟨fun i j => if i = j then 1 else 0, fun _ _ => rfl⟩
  have hei : ∀ i, i ∉ D → ∀ j ∈ D, ei i j = 0 := by
    intro i hi j hj
    rw [hei_def, if_neg]
    intro hij
    apply hi
    rw [hij]
    exact hj
  have hexp : ∀ (f : (ι → ℝ) →ₗ[ℝ] ℝ) (v : ι → ℝ), f v = ∑ i, v i * f (ei i) := by
    intro f v
    have hv : v = ∑ i, v i • ei i := by
      funext j
      simp [Finset.sum_apply, hei_def]
    calc f v = f (∑ i, v i • ei i) := congrArg f hv
      _ = ∑ i, v i * f (ei i) := by
          rw [map_sum]
          exact Finset.sum_congr rfl (fun i _ => by rw [map_smul, smul_eq_mul])
  have hexpS : ∀ u v : ι → ℝ, stiff pos tris u v = ∑ i, v i * stiff pos tris u (ei i) := by
    intro u v
    exact hexp { toFun := stiff pos tris u
                 map_add' := sadd_right u
                 map_smul' := by
                   intro c w
                   show stiff pos tris u (c • w) = c * stiff pos tris u w
                   exact ssmul_right c u w } v
  obtain ⟨A, hA1, hA2⟩ : ∃ A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ),
      (∀ (u : ι → ℝ) (i : ι), i ∈ D → A u i = u i) ∧
      (∀ (u : ι → ℝ) (i : ι), i ∉ D → A u i = stiff pos tris u (ei i)) := by
    refine ⟨{ toFun := fun u i => if i ∈ D then u i else stiff pos tris u (ei i)
              map_add' := ?_
              map_smul' := ?_ }, ?_, ?_⟩
    · intro u w
      funext i
      by_cases hi : i ∈ D
      · simp [hi]
      · simp [hi, sadd_left]
    · intro c u
      funext i
      by_cases hi : i ∈ D
      · simp [hi]
      · simp [hi, ssmul_left]
    · intro u i hi
      show (if i ∈ D then u i else stiff pos tris u (ei i)) = u i
      exact if_pos hi
    · intro u i hi
      show (if i ∈ D then u i else stiff pos tris u (ei i)) = stiff pos tris u (ei i)
      exact if_neg hi
  have hinj : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).mpr ?_
    intro u hu
    have hu0 : ∀ i ∈ D, u i = 0 := by
      intro i hi
      have h := congrFun hu i
      rw [hA1 u i hi] at h
      exact h
    have hs0 : ∀ i, i ∉ D → stiff pos tris u (ei i) = 0 := by
      intro i hi
      have h := congrFun hu i
      rw [hA2 u i hi] at h
      exact h
    apply hzero u hu0
    rw [hexpS u u]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ D
    · rw [hu0 i hi, zero_mul]
    · rw [hs0 i hi, mul_zero]
  have hsurj : Function.Surjective A := by
    first
      | exact LinearMap.injective_iff_surjective.mp hinj
      | exact LinearMap.surjective_of_injective hinj
  obtain ⟨u, hu⟩ := hsurj (fun i => if i ∈ D then g i else ℓ (ei i))
  have hub : ∀ i, A u i = if i ∈ D then g i else ℓ (ei i) := fun i => congrFun hu i
  refine ⟨u, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    have h := hub i
    rw [hA1 u i hi, if_pos hi] at h
    exact h
  · intro v hv
    rw [hexpS u v, hexp ℓ v]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : i ∈ D
    · rw [hv i hi, zero_mul, zero_mul]
    · have h := hub i
      rw [hA2 u i hi, if_neg hi] at h
      rw [h]
  · rintro u' ⟨h1', h2'⟩
    apply hinj
    rw [hu]
    funext i
    show A u' i = if i ∈ D then g i else ℓ (ei i)
    by_cases hi : i ∈ D
    · rw [if_pos hi, hA1 u' i hi]
      exact h1' i hi
    · rw [if_neg hi, hA2 u' i hi]
      exact h2' (ei i) (hei i hi)
