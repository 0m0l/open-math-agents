import OMAReductions.R_arxiv_1912_00614_R1
import Mathlib

/-!
Deleting an element `d` from an ideal clutter keeps it ideal (here the deletion keeps the ground set
and drops the members containing `d`). Let `x` be an extreme point of `Q(C \ d)`. Its `d`-coordinate
is unconstrained there, so `x d = 0`. Raise it to the least value `t0` for which the point `z` lies in
`Q(C)`: `t0 = max (0, max over S ∋ d of 1 - x(S - d))`. If `z` is a proper convex combination of
`u, v ∈ Q(C)`, then zeroing their `d`-coordinates writes `x` as the same combination of points of
`Q(C \ d)`, so `u, v` agree with `x` off `d`; then `u d, v d ≥ t0` and their combination equals `t0`,
so `u = v = z`. Thus `z` is an extreme point of `Q(C)`, hence integral, and so is `x`.
-/

open OMA.S_arxiv_1912_00614

/-- Sum over `S` of an update at a point outside `S`. -/
theorem clutter_sum_update_of_not_mem {m : ℕ} (x : Fin m → ℝ) (d : Fin m) (t : ℝ)
    (S : Finset (Fin m)) (hd : d ∉ S) :
    ∑ e ∈ S, Function.update x d t e = ∑ e ∈ S, x e := by
  apply Finset.sum_congr rfl
  intro e he
  have hne : e ≠ d := fun h => hd (h ▸ he)
  simp [hne]

/-- Sum over `S` of an update at a point of `S`. -/
theorem clutter_sum_update_of_mem {m : ℕ} (x : Fin m → ℝ) (d : Fin m) (t : ℝ)
    (S : Finset (Fin m)) (hd : d ∈ S) :
    ∑ e ∈ S, Function.update x d t e = t + ∑ e ∈ S.erase d, x e := by
  rw [← Finset.add_sum_erase S _ hd]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro e he
    have hne : e ≠ d := (Finset.mem_erase.mp he).1
    simp [hne]

/-- Zeroing the `d`-coordinate keeps a point of `Q(C)` in `Q(C \ d)`. -/
theorem clutter_update_mem {m : ℕ} (C : Finset (Finset (Fin m))) (d : Fin m)
    (u : Fin m → ℝ) (hu : u ∈ coveringPolyhedron C) :
    Function.update u d 0 ∈ coveringPolyhedron (C.filter fun S ↦ d ∉ S) := by
  refine ⟨fun e => ?_, fun S hS => ?_⟩
  · by_cases h : e = d
    · simp [h]
    · simp [h, hu.1 e]
  · rw [Finset.mem_filter] at hS
    rw [clutter_sum_update_of_not_mem u d 0 S hS.2]
    exact hu.2 S hS.1

theorem clutter_key {m : ℕ} (C : Finset (Finset (Fin m))) (d : Fin m)
    (hC : ∀ x ∈ (coveringPolyhedron C).extremePoints ℝ, ∀ e : Fin m, ∃ z : ℤ, x e = z)
    (x : Fin m → ℝ)
    (hx : x ∈ (coveringPolyhedron (C.filter fun S ↦ d ∉ S)).extremePoints ℝ) :
    ∀ e : Fin m, ∃ z : ℤ, x e = z := by
  set C' := C.filter fun S ↦ d ∉ S with hC'
  rw [mem_extremePoints] at hx
  obtain ⟨hxP, hxE⟩ := hx
  -- Step 1: x d = 0.
  have hxd : x d = 0 := by
    have hu : Function.update x d (2 * x d) ∈ coveringPolyhedron C' := by
      refine ⟨fun e => ?_, fun S hS => ?_⟩
      · by_cases h : e = d
        · subst h
          simp only [Function.update_self]
          linarith [hxP.1 e]
        · simp [h, hxP.1 e]
      · rw [hC', Finset.mem_filter] at hS
        rw [clutter_sum_update_of_not_mem x d _ S hS.2]
        exact hxP.2 S (by rw [hC', Finset.mem_filter]; exact hS)
    have hv : Function.update x d 0 ∈ coveringPolyhedron C' := by
      refine ⟨fun e => ?_, fun S hS => ?_⟩
      · by_cases h : e = d
        · simp [h]
        · simp [h, hxP.1 e]
      · rw [hC', Finset.mem_filter] at hS
        rw [clutter_sum_update_of_not_mem x d _ S hS.2]
        exact hxP.2 S (by rw [hC', Finset.mem_filter]; exact hS)
    have hseg : x ∈ openSegment ℝ (Function.update x d (2 * x d)) (Function.update x d 0) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      funext e
      by_cases h : e = d
      · subst h
        simp only [Pi.add_apply, Pi.smul_apply, Function.update_self, smul_eq_mul]
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, Function.update_apply, h, if_false, smul_eq_mul]
        ring
    have h1 := (hxE _ hu _ hv hseg).1
    have h2 := congrFun h1 d
    simp only [Function.update_self] at h2
    linarith
  -- Step 2: the smallest feasible value t0 of the d-coordinate.
  let T : Finset ℝ := (C.filter fun S ↦ d ∈ S).image fun S ↦ 1 - ∑ e ∈ S.erase d, x e
  have hne : (insert (0 : ℝ) T).Nonempty := Finset.insert_nonempty _ _
  set t0 := (insert (0 : ℝ) T).max' hne with ht0
  have ht0_nonneg : 0 ≤ t0 := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have ht0_ge : ∀ S ∈ C, d ∈ S → 1 - ∑ e ∈ S.erase d, x e ≤ t0 := by
    intro S hS hdS
    apply Finset.le_max'
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hS, hdS⟩, rfl⟩
  -- Any point of Q(C) agreeing with x off d has d-coordinate at least t0.
  have hlow : ∀ u ∈ coveringPolyhedron C, (∀ e, e ≠ d → u e = x e) → t0 ≤ u d := by
    intro u hu hux
    apply Finset.max'_le
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hu.1 d
    · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_filter] at hS
      have h1 := hu.2 S hS.1
      rw [← Finset.add_sum_erase S _ hS.2] at h1
      have h2 : ∑ e ∈ S.erase d, u e = ∑ e ∈ S.erase d, x e :=
        Finset.sum_congr rfl fun e he => hux e (Finset.mem_erase.mp he).1
      linarith
  set z := Function.update x d t0 with hz
  -- Step 3: z ∈ Q(C).
  have hzP : z ∈ coveringPolyhedron C := by
    refine ⟨fun e => ?_, fun S hS => ?_⟩
    · by_cases h : e = d
      · subst h
        simp [hz, ht0_nonneg]
      · simp [hz, h, hxP.1 e]
    · by_cases hdS : d ∈ S
      · rw [hz, clutter_sum_update_of_mem x d t0 S hdS]
        linarith [ht0_ge S hS hdS]
      · rw [hz, clutter_sum_update_of_not_mem x d t0 S hdS]
        exact hxP.2 S (by rw [hC', Finset.mem_filter]; exact ⟨hS, hdS⟩)
  -- Step 4: z is an extreme point of Q(C).
  have hzE : z ∈ (coveringPolyhedron C).extremePoints ℝ := by
    rw [mem_extremePoints]
    refine ⟨hzP, fun u hu v hv hseg => ?_⟩
    obtain ⟨a, b, ha, hb, hab, hsum⟩ := hseg
    have hu' := clutter_update_mem C d u hu
    have hv' := clutter_update_mem C d v hv
    have hseg' : x ∈ openSegment ℝ (Function.update u d 0) (Function.update v d 0) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      funext e
      by_cases h : e = d
      · subst h
        simp [hxd]
      · have he := congrFun hsum e
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz, Function.update_apply, h,
          if_false] at he ⊢
        exact he
    obtain ⟨hux, hvx⟩ := hxE _ hu' _ hv' hseg'
    have hu_off : ∀ e, e ≠ d → u e = x e := by
      intro e h
      have := congrFun hux e
      simpa [Function.update_apply, h] using this
    have hv_off : ∀ e, e ≠ d → v e = x e := by
      intro e h
      have := congrFun hvx e
      simpa [Function.update_apply, h] using this
    have hud := hlow u hu hu_off
    have hvd := hlow v hv hv_off
    have hzd := congrFun hsum d
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz, Function.update_self] at hzd
    have hu_d : u d = t0 := by nlinarith
    have hv_d : v d = t0 := by nlinarith
    constructor
    · funext e
      by_cases h : e = d
      · subst h
        rw [hu_d, hz, Function.update_self]
      · rw [hu_off e h, hz, Function.update_apply, if_neg h]
    · funext e
      by_cases h : e = d
      · subst h
        rw [hv_d, hz, Function.update_self]
      · rw [hv_off e h, hz, Function.update_apply, if_neg h]
  -- Step 5: integrality transfers from z to x.
  intro e
  by_cases h : e = d
  · exact ⟨0, by rw [h, hxd]; simp⟩
  · obtain ⟨k, hk⟩ := hC z hzE e
    refine ⟨k, ?_⟩
    rw [← hk, hz, Function.update_apply, if_neg h]

theorem OMA.solution : OMA.R_arxiv_1912_00614_R1.H1 := by
  intro m C d ⟨hcl, hext⟩
  refine ⟨?_, clutter_key C d hext⟩
  exact hcl.subset (by
    intro S hS
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hS)).1)
