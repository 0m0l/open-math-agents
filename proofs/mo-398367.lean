import OMAStatements.S_mo_398367
import Mathlib

/-!
The bad set is empty. The span W of the vectors x - x₀ is finite-dimensional, hence spanned by
finitely many vectors s - x₀ with s in X. Take as points x₀ (three times) and these s. If x and y
have the same distances to all of them, then x - y is orthogonal to every generator of W, hence
to W, while x - y lies in W; so x = y. The outer measure of the empty set is zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_398367.main := by
  intro E _ _ X _ x₀ hfd m _
  have hfg : (Submodule.span ℝ (Set.range fun x : X => x.1 - x₀.1)).FG :=
    (Submodule.fg_iff_finiteDimensional _).2 hfd
  obtain ⟨s', hsub, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  have hch : ∀ v : E, ∃ q : X, v ∈ Set.range (fun x : X => x.1 - x₀.1) → q.1 - x₀.1 = v := by
    intro v
    by_cases h : v ∈ Set.range (fun x : X => x.1 - x₀.1)
    · obtain ⟨q, hq⟩ := h
      exact ⟨q, fun _ => hq⟩
    · exact ⟨x₀, fun h' => absurd h' h⟩
  choose g hg using hch
  let l := s'.toList
  let p : Fin (l.length + 3) → X := fun i => if h : i.val < l.length then g l[i.val] else x₀
  have hp : ∀ (i : ℕ) (h : i < l.length), p ⟨i, by omega⟩ = g l[i] := fun i h => dif_pos h
  have hp0 : p ⟨l.length, by omega⟩ = x₀ := dif_neg (lt_irrefl _)
  refine ⟨l.length + 3, by omega, p, ?_⟩
  have hempty : {x | ∃ y : X, y ≠ x ∧ ∀ i, dist x (p i) = dist y (p i)} = (∅ : Set X) := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨y, hne, hd⟩
    have h0 := hd ⟨l.length, by omega⟩
    rw [hp0, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm] at h0
    have horth : ∀ v ∈ (s' : Set E), inner ℝ (x.1 - y.1) v = 0 := by
      intro v hv
      obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hv)
      have h1 := hd ⟨i, Nat.lt_add_right 3 hi⟩
      rw [hp i hi, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm] at h1
      have hq := hg l[i] (by rw [hiv]; exact hsub hv)
      rw [hiv] at hq h1
      have ex : x.1 - (g v).1 = (x.1 - x₀.1) - v := by
        rw [sub_sub, ← sub_eq_iff_eq_add'.1 hq]
      have ey : y.1 - (g v).1 = (y.1 - x₀.1) - v := by
        rw [sub_sub, ← sub_eq_iff_eq_add'.1 hq]
      rw [ex, ey] at h1
      have e1 := norm_sub_sq_real (x.1 - x₀.1) v
      have e2 := norm_sub_sq_real (y.1 - x₀.1) v
      rw [h1, h0] at e1
      have hxy : x.1 - y.1 = (x.1 - x₀.1) - (y.1 - x₀.1) := by abel
      rw [hxy, inner_sub_left]
      linarith
    have hmem : x.1 - y.1 ∈ Submodule.span ℝ (s' : Set E) := by
      rw [← hspan]
      have hxy : x.1 - y.1 = (x.1 - x₀.1) - (y.1 - x₀.1) := by abel
      rw [hxy]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨x, rfl⟩) (Submodule.subset_span ⟨y, rfl⟩)
    have key : ∀ w ∈ Submodule.span ℝ (s' : Set E), inner ℝ (x.1 - y.1) w = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw => exact horth w hw
      | zero => exact inner_zero_right _
      | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
      | smul r a _ ha => rw [inner_smul_right, ha, mul_zero]
    have hz := inner_self_eq_zero.1 (key _ hmem)
    exact hne (Subtype.ext (sub_eq_zero.1 hz)).symm
  rw [hempty]
  exact MeasureTheory.measure_empty
