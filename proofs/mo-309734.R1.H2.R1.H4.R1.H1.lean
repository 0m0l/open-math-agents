import OMAReductions.R_mo_309734_R1_H2_R1_H4_R1
import Mathlib

/-!
Derived subdivisions: for any choice of interior points `p s` of the simplices of a complex, the chains of simplices span
the simplices of a simplicial complex, which is fat if the triangulation is.

Everything about the incidence of the simplices follows from one statement (`chain_combination_unique`): a convex
combination of the points `p s` along a chain determines its weights. Indeed the vertices with a positive barycentric
coordinate form the largest member of the chain with a positive weight, so the weights can be compared from the top down.
The fatness is proved in barycentric coordinates, by induction along a full flag (`flag_ball`), without determinants.
-/

-- Credit: @nlhoahiep

open scoped Manifold ContDiff Topology
open Set Function Metric Geometry
open OMA.R_mo_309734_R1_H2_R1_H4_R1

/-- The vertices with positive total weight form the largest member of the chain that has a positive weight. -/
theorem chain_support {V : Type*} [DecidableEq V] (a : Finset V → V → ℝ) (D : Finset (Finset V))
    (ha : ∀ s ∈ D, ∀ v ∈ s, 0 < a s v) (ha' : ∀ s ∈ D, ∀ v ∉ s, a s v = 0)
    (x : Finset V → ℝ) (hx : ∀ s, 0 ≤ x s)
    (hch : IsChain (· ⊆ ·) ((D.filter fun s => x s ≠ 0 : Finset (Finset V)) : Set (Finset V))) :
    ∃ m : Finset V, ((D.filter fun s => x s ≠ 0) = ∅ ∧ m = ∅ ∨ m ∈ D.filter fun s => x s ≠ 0) ∧
      ∀ v, v ∈ m ↔ 0 < ∑ s ∈ D, x s * a s v := by
  have hnn : ∀ v, ∀ s ∈ D, 0 ≤ x s * a s v := fun v s hs => by
    by_cases h : v ∈ s
    · exact mul_nonneg (hx s) (ha s hs v h).le
    · rw [ha' s hs v h, mul_zero]
  rcases (D.filter fun s => x s ≠ 0).eq_empty_or_nonempty with h0 | hne
  · refine ⟨∅, Or.inl ⟨h0, rfl⟩, fun v => ?_⟩
    have : ∑ s ∈ D, x s * a s v = 0 := Finset.sum_eq_zero fun s hs => by
      have h1 : ¬ x s ≠ 0 := fun h => by
        have : s ∈ D.filter fun s => x s ≠ 0 := Finset.mem_filter.2 ⟨hs, h⟩
        rw [h0] at this
        exact absurd this (Finset.notMem_empty _)
      rw [not_not.1 h1, zero_mul]
    simp [this]
  · obtain ⟨m, hm, hmax⟩ := chain_max _ hne hch
    obtain ⟨hmD, hm0⟩ := Finset.mem_filter.1 hm
    refine ⟨m, Or.inr hm, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
    · refine lt_of_lt_of_le ?_ (Finset.single_le_sum (hnn v) hmD)
      exact mul_pos (lt_of_le_of_ne (hx m) hm0.symm) (ha m hmD v hv)
    · by_contra hvm
      refine hv.ne' (Finset.sum_eq_zero fun s hs => ?_)
      by_cases h : x s = 0
      · rw [h, zero_mul]
      · rw [ha' s hs v fun h1 => hvm (hmax s (Finset.mem_filter.2 ⟨hs, h⟩) h1), mul_zero]

/-- Nonnegative combinations along two chains with the same total weights at all vertices agree. -/
theorem chain_unique {V : Type*} [DecidableEq V] (a : Finset V → V → ℝ) (D : Finset (Finset V))
    (hne : ∀ s ∈ D, s.Nonempty)
    (ha : ∀ s ∈ D, ∀ v ∈ s, 0 < a s v) (ha' : ∀ s ∈ D, ∀ v ∉ s, a s v = 0) :
    ∀ (k : ℕ) (x y : Finset V → ℝ), (∀ s, 0 ≤ x s) → (∀ s, 0 ≤ y s) →
    IsChain (· ⊆ ·) ((D.filter fun s => x s ≠ 0 : Finset (Finset V)) : Set (Finset V)) →
    IsChain (· ⊆ ·) ((D.filter fun s => y s ≠ 0 : Finset (Finset V)) : Set (Finset V)) →
    (D.filter fun s => x s ≠ 0).card + (D.filter fun s => y s ≠ 0).card ≤ k →
    (∀ v, ∑ s ∈ D, x s * a s v = ∑ s ∈ D, y s * a s v) → ∀ s ∈ D, x s = y s := by
  have hzero : ∀ x : Finset V → ℝ, (D.filter fun s => x s ≠ 0) = ∅ → ∀ s ∈ D, x s = 0 := by
    intro x h s hs
    by_contra h1
    have : s ∈ D.filter fun s => x s ≠ 0 := Finset.mem_filter.2 ⟨hs, h1⟩
    rw [h] at this
    exact absurd this (Finset.notMem_empty _)
  intro k
  induction k with
  | zero =>
    intro x y _ _ _ _ hk _ s hs
    rw [hzero x (Finset.card_eq_zero.1 (by omega)) s hs, hzero y (Finset.card_eq_zero.1 (by omega)) s hs]
  | succ k ih =>
    intro x y hx hy hxc hyc hk hxy s hs
    obtain ⟨m, hm, hmv⟩ := chain_support a D ha ha' x hx hxc
    obtain ⟨m', hm', hmv'⟩ := chain_support a D ha ha' y hy hyc
    obtain rfl : m = m' := by
      ext v
      rw [hmv, hmv', hxy]
    rcases hm with ⟨h1, h0⟩ | hm
    · rcases hm' with ⟨h2, -⟩ | hm'
      · rw [hzero x h1 s hs, hzero y h2 s hs]
      · exact absurd h0 (hne m (Finset.mem_filter.1 hm').1).ne_empty
    rcases hm' with ⟨-, h0⟩ | hm'
    · exact absurd h0 (hne m (Finset.mem_filter.1 hm).1).ne_empty
    -- subtract the smaller of the two top weights
    obtain ⟨t, ht⟩ : ∃ t, t = min (x m) (y m) := ⟨_, rfl⟩
    have htx : t ≤ x m := ht ▸ min_le_left _ _
    have hty : t ≤ y m := ht ▸ min_le_right _ _
    have hsub : ∀ z : Finset V → ℝ, m ∈ (D.filter fun s => z s ≠ 0) →
        (D.filter fun s => (z s - if s = m then t else 0) ≠ 0) ⊆ D.filter fun s => z s ≠ 0 := by
      intro z hz s hs
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
      by_cases hsm : s = m
      · rw [hsm]; exact hz
      · rw [if_neg hsm, sub_zero] at h2
        exact Finset.mem_filter.2 ⟨h1, h2⟩
    have hsum : ∀ (z : Finset V → ℝ) v, ∑ s ∈ D, (z s - if s = m then t else 0) * a s v =
        ∑ s ∈ D, z s * a s v - ∑ s ∈ D, (if s = m then t else 0) * a s v := fun z v => by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => sub_mul _ _ _
    have hnn : ∀ z : Finset V → ℝ, (∀ s, 0 ≤ z s) → t ≤ z m →
        ∀ s, 0 ≤ z s - if s = m then t else 0 := by
      intro z hz htz s
      by_cases hsm : s = m
      · rw [if_pos hsm, hsm]; exact sub_nonneg.2 htz
      · rw [if_neg hsm, sub_zero]; exact hz s
    have hcard : (D.filter fun s => (x s - if s = m then t else 0) ≠ 0).card +
        (D.filter fun s => (y s - if s = m then t else 0) ≠ 0).card ≤ k := by
      have c1 := Finset.card_le_card (hsub x hm)
      have c2 := Finset.card_le_card (hsub y hm')
      have hstrict : ∀ z : Finset V → ℝ, m ∈ (D.filter fun s => z s ≠ 0) → t = z m →
          (D.filter fun s => (z s - if s = m then t else 0) ≠ 0).card <
            (D.filter fun s => z s ≠ 0).card := fun z hz htz =>
        Finset.card_lt_card ⟨hsub z hz, fun h => by
          have := (Finset.mem_filter.1 (h hz)).2
          rw [if_pos rfl, htz, sub_self] at this
          exact this rfl⟩
      rcases min_choice (x m) (y m) with h | h
      · have := hstrict x hm (ht.trans h); omega
      · have := hstrict y hm' (ht.trans h); omega
    have h3 := ih _ _ (hnn x hx htx) (hnn y hy hty)
      (hxc.mono (Finset.coe_subset.2 (hsub x hm))) (hyc.mono (Finset.coe_subset.2 (hsub y hm'))) hcard
      (fun v => by rw [hsum, hsum, hxy]) s hs
    exact sub_left_inj.1 h3

/-- Barycentric coordinates with respect to the faces of a simplicial complex are unique. -/
theorem weights_unique {V : Type*} [AddCommGroup V] [Module ℝ V] (L : SimplicialComplex ℝ V)
    {s s' : Finset V} (hs : s ∈ L.faces) (hs' : s' ∈ L.faces) (b b' : V → ℝ)
    (hb : ∀ v, 0 ≤ b v) (hb' : ∀ v, 0 ≤ b' v) (h0 : ∀ v ∉ s, b v = 0) (h0' : ∀ v ∉ s', b' v = 0)
    (h1 : ∑ v ∈ s, b v = 1) (h1' : ∑ v ∈ s', b' v = 1)
    (h : ∑ v ∈ s, b v • v = ∑ v ∈ s', b' v • v) (v : V) : b v = b' v := by
  classical
  have h2 := L.inter_subset_convexHull hs hs' ⟨(mem_hull_iff _ _).2 ⟨b, fun v _ => hb v, h1, rfl⟩,
    (mem_hull_iff _ _).2 ⟨b', fun v _ => hb' v, h1', h.symm⟩⟩
  rw [← Finset.coe_inter] at h2
  obtain ⟨c, -, hc1, hcx⟩ := (mem_hull_iff _ _).1 h2
  have key : ∀ (t : Finset V), t ∈ L.faces → s ∩ s' ⊆ t → ∀ d : V → ℝ, (∀ v ∉ t, d v = 0) →
      ∑ v ∈ t, d v = 1 → ∑ v ∈ t, d v • v = ∑ v ∈ s, b v • v →
      ∀ v, d v = if v ∈ s ∩ s' then c v else 0 := by
    intro t ht hst d hd0 hd1 hdx v
    by_cases hv : v ∈ t
    · have e1 : ∑ v ∈ t, (if v ∈ s ∩ s' then c v else 0) = 1 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hst, hc1]
      have e2 : ∑ v ∈ t, (if v ∈ s ∩ s' then c v else 0) • v = ∑ v ∈ s, b v • v := by
        simp only [ite_smul, zero_smul]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hst, hcx]
      have h3 := affineIndependent_iff.1 (L.indep ht) Finset.univ
        (fun v => d v - if (v : V) ∈ s ∩ s' then c v else 0)
        (by rw [Finset.sum_coe_sort t fun v => d v - if v ∈ s ∩ s' then c v else 0,
              Finset.sum_sub_distrib, hd1, e1, sub_self])
        (by rw [Finset.sum_coe_sort t fun v => (d v - if v ∈ s ∩ s' then c v else 0) • v]
            simp only [sub_smul]
            rw [Finset.sum_sub_distrib, hdx, e2, sub_self])
      exact sub_eq_zero.1 (h3 ⟨v, hv⟩ (Finset.mem_univ _))
    · rw [hd0 v hv, if_neg fun h => hv (hst h)]
  rw [key s hs Finset.inter_subset_left b h0 h1 rfl v,
    key s' hs' Finset.inter_subset_right b' h0' h1' h.symm v]

/-- Convex combinations of interior points along chains of faces are unique. -/
theorem chain_combination_unique {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
    (L : SimplicialComplex ℝ V) (p : Finset V → V)
    (hp : ∀ s ∈ L.faces, ∃ a : V → ℝ, (∀ v ∈ s, 0 < a v) ∧ ∑ v ∈ s, a v = 1 ∧ ∑ v ∈ s, a v • v = p s)
    (C C' : Finset (Finset V)) (hC : ∀ s ∈ C, s ∈ L.faces) (hC' : ∀ s ∈ C', s ∈ L.faces)
    (hch : IsChain (· ⊆ ·) (C : Set (Finset V))) (hch' : IsChain (· ⊆ ·) (C' : Set (Finset V)))
    (x y : Finset V → ℝ) (hx : ∀ s, 0 ≤ x s) (hy : ∀ s, 0 ≤ y s)
    (hx0 : ∀ s ∉ C, x s = 0) (hy0 : ∀ s ∉ C', y s = 0)
    (hx1 : ∑ s ∈ C, x s = 1) (hy1 : ∑ s ∈ C', y s = 1)
    (h : ∑ s ∈ C, x s • p s = ∑ s ∈ C', y s • p s) (s : Finset V) : x s = y s := by
  have hq : ∀ s, ∃ a : V → ℝ, (∀ v ∉ s, a v = 0) ∧ (s ∈ L.faces → (∀ v ∈ s, 0 < a v) ∧
      ∑ v ∈ s, a v = 1 ∧ ∑ v ∈ s, a v • v = p s) := fun s => by
    by_cases hs : s ∈ L.faces
    · obtain ⟨a, h1, h2, h3⟩ := hp s hs
      refine ⟨fun v => if v ∈ s then a v else 0, fun v hv => if_neg hv, fun _ => ⟨fun v hv => ?_, ?_, ?_⟩⟩
      · simp only [hv, if_true]; exact h1 v hv
      · rw [← h2]; exact Finset.sum_congr rfl fun v hv => if_pos hv
      · rw [← h3]; exact Finset.sum_congr rfl fun v hv => congrArg (· • v) (if_pos hv)
    · exact ⟨0, fun _ _ => rfl, fun h => absurd h hs⟩
  choose a ha0 ha using hq
  have hnn : ∀ s ∈ L.faces, ∀ v, 0 ≤ a s v := fun s hs v => by
    by_cases hv : v ∈ s
    · exact ((ha s hs).1 v hv).le
    · rw [ha0 s v hv]
  -- the point in the coordinates of the largest face of the chain
  have key : ∀ (C : Finset (Finset V)) (z : Finset V → ℝ), (∀ s ∈ C, s ∈ L.faces) →
      IsChain (· ⊆ ·) (C : Set (Finset V)) → (∀ s, 0 ≤ z s) → ∑ s ∈ C, z s = 1 →
      ∃ m ∈ L.faces, (∀ v ∉ m, ∑ s ∈ C, z s * a s v = 0) ∧ ∑ v ∈ m, ∑ s ∈ C, z s * a s v = 1 ∧
        ∑ v ∈ m, (∑ s ∈ C, z s * a s v) • v = ∑ s ∈ C, z s • p s := by
    intro C z hC hch hz hz1
    have hCne : C.Nonempty := by
      rcases C.eq_empty_or_nonempty with rfl | h
      · simp at hz1
      · exact h
    obtain ⟨m, hm, hmax⟩ := chain_max C hCne hch
    refine ⟨m, hC m hm, fun v hv => Finset.sum_eq_zero fun s hs => ?_, ?_, ?_⟩
    · rw [ha0 s v fun h => hv (hmax s hs h), mul_zero]
    · rw [Finset.sum_comm, ← hz1]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [← Finset.mul_sum, ← Finset.sum_subset (hmax s hs) fun v _ hv => ha0 s v hv,
        (ha s (hC s hs)).2.1, mul_one]
    · simp only [Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [← Finset.smul_sum, ← (ha s (hC s hs)).2.2]
      congr 1
      exact (Finset.sum_subset (hmax s hs) fun v _ hv => by rw [ha0 s v hv, zero_smul]).symm
  obtain ⟨m, a1, a2, a3, a4⟩ := key C x hC hch hx hx1
  obtain ⟨m', b1, b2, b3, b4⟩ := key C' y hC' hch' hy hy1
  have hB := weights_unique L a1 b1 _ _
    (fun v => Finset.sum_nonneg fun s hs => mul_nonneg (hx s) (hnn s (hC s hs) v))
    (fun v => Finset.sum_nonneg fun s hs => mul_nonneg (hy s) (hnn s (hC' s hs) v)) a2 b2 a3 b3
    (by rw [a4, b4, h])
  have hD : ∀ s ∈ C ∪ C', s ∈ L.faces := fun s hs =>
    (Finset.mem_union.1 hs).elim (hC s) (hC' s)
  have hmem : ∀ (C : Finset (Finset V)) (z : Finset V → ℝ), (∀ s ∉ C, z s = 0) →
      ∀ s ∈ (C ∪ C').filter (fun s => z s ≠ 0), s ∈ C := fun C z hz s hs => by
    by_contra h1
    exact (Finset.mem_filter.1 hs).2 (hz s h1)
  by_cases hs : s ∈ C ∪ C'
  · refine chain_unique a (C ∪ C') (fun s hs => L.nonempty_of_mem_faces (hD s hs))
      (fun s hs => (ha s (hD s hs)).1) (fun s _ => ha0 s) _ x y hx hy
      (hch.mono fun s hs => ?_) (hch'.mono fun s hs => ?_) le_rfl (fun v => ?_) s hs
    · by_contra h1
      exact (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).2 (hx0 s h1)
    · by_contra h1
      exact (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).2 (hy0 s h1)
    · rw [← Finset.sum_subset Finset.subset_union_left fun s _ hs => by rw [hx0 s hs, zero_mul],
        ← Finset.sum_subset Finset.subset_union_right fun s _ hs => by rw [hy0 s hs, zero_mul]]
      exact hB v
  · rw [Finset.mem_union, not_or] at hs
    rw [hx0 s hs.1, hy0 s hs.2]

/-- The points chosen in the members of a chain are affinely independent. -/
theorem chain_independent {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
    (L : SimplicialComplex ℝ V) (p : Finset V → V)
    (hp : ∀ s ∈ L.faces, ∃ a : V → ℝ, (∀ v ∈ s, 0 < a v) ∧ ∑ v ∈ s, a v = 1 ∧ ∑ v ∈ s, a v • v = p s)
    (C : Finset (Finset V)) (hC : ∀ s ∈ C, s ∈ L.faces)
    (hch : IsChain (· ⊆ ·) (C : Set (Finset V))) :
    AffineIndependent ℝ (fun s : C => p s) := by
  -- signed weights
  have hsign : ∀ w : Finset V → ℝ, (∀ s ∉ C, w s = 0) → ∑ s ∈ C, w s = 0 →
      ∑ s ∈ C, w s • p s = 0 → ∀ s, w s = 0 := by
    intro w hw0 hw1 hw2 s
    have hpm : ∀ s, max (w s) 0 - max (-w s) 0 = w s := fun s => by
      rcases le_total (w s) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    obtain ⟨T, hT⟩ : ∃ T, T = ∑ s ∈ C, max (w s) 0 := ⟨_, rfl⟩
    have hT' : ∑ s ∈ C, max (-w s) 0 = T := by
      have h1 : ∑ s ∈ C, (max (w s) 0 - max (-w s) 0) = 0 := by
        exact (Finset.sum_congr rfl fun s _ => hpm s).trans hw1
      rw [Finset.sum_sub_distrib] at h1
      linarith
    have hT0 : 0 ≤ T := hT ▸ Finset.sum_nonneg fun s _ => le_max_right _ _
    rcases hT0.eq_or_lt with h0 | hpos
    · by_cases hs : s ∈ C
      · have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => le_max_right (w s) 0).1
          (hT.symm.trans h0.symm) s hs
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => le_max_right (-w s) 0).1
          (hT'.trans h0.symm) s hs
        rw [← hpm s, h1, h2, sub_zero]
      · exact hw0 s hs
    · have h1 := chain_combination_unique L p hp C C hC hC hch hch
        (fun s => T⁻¹ * max (w s) 0) (fun s => T⁻¹ * max (-w s) 0)
        (fun s => mul_nonneg (inv_nonneg.2 hT0) (le_max_right _ _))
        (fun s => mul_nonneg (inv_nonneg.2 hT0) (le_max_right _ _))
        (fun s hs => by simp [hw0 s hs]) (fun s hs => by simp [hw0 s hs])
        (by rw [← Finset.mul_sum, ← hT, inv_mul_cancel₀ hpos.ne'])
        (by rw [← Finset.mul_sum, hT', inv_mul_cancel₀ hpos.ne'])
        (by
          simp only [mul_smul]
          rw [← Finset.smul_sum, ← Finset.smul_sum]
          congr 1
          rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hw2]
          exact Finset.sum_congr rfl fun s _ => by rw [← sub_smul, hpm]) s
      have h2 := mul_left_cancel₀ (inv_ne_zero hpos.ne') h1
      rw [← hpm s, h2, sub_self]
  rw [affineIndependent_iff]
  intro S w hw1 hw2 s hs
  let W : Finset V → ℝ := fun s => if h : s ∈ C then (if (⟨s, h⟩ : C) ∈ S then w ⟨s, h⟩ else 0) else 0
  have hW : ∀ s : C, W s = if s ∈ S then w s else 0 := fun s => dif_pos s.2
  have h1 := hsign W (fun s hs => dif_neg hs)
    (by
      rw [← Finset.sum_coe_sort C W, ← hw1]
      simp only [hW]
      rw [Finset.sum_ite_mem, Finset.univ_inter])
    (by
      rw [← Finset.sum_coe_sort C fun s => W s • p s, ← hw2]
      simp only [hW, ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]) s
  rw [hW s, if_pos hs] at h1
  exact h1

/-- In a full flag of nonempty subsets of `s`, the largest member is `s` and the others miss a point `w`. -/
theorem flag_top {V : Type*} [DecidableEq V] {k : ℕ} (s : Finset V) (hs : s.card = k + 2)
    (C : Finset (Finset V)) (hch : IsChain (· ⊆ ·) (C : Set (Finset V))) (hC : C.card = k + 2)
    (hCs : ∀ σ ∈ C, σ.Nonempty ∧ σ ⊆ s) :
    s ∈ C ∧ ∃ w ∈ s, ∀ σ ∈ C.erase s, σ ⊆ s.erase w := by
  have hinj : InjOn Finset.card (C : Set (Finset V)) := by
    intro a ha b hb hab
    rcases hch.total ha hb with h | h
    · exact Finset.eq_of_subset_of_card_le h hab.ge
    · exact (Finset.eq_of_subset_of_card_le h hab.le).symm
  have himg : C.image Finset.card = Finset.Icc 1 (k + 2) := by
    refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) ?_
    · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hj
      exact Finset.mem_Icc.2 ⟨Finset.card_pos.2 (hCs σ hσ).1, hs ▸ Finset.card_le_card (hCs σ hσ).2⟩
    · rw [Finset.card_image_of_injOn hinj, hC, Nat.card_Icc]; omega
  have hex : ∀ j, 1 ≤ j → j ≤ k + 2 → ∃ σ ∈ C, σ.card = j := fun j h1 h2 =>
    Finset.mem_image.1 (himg ▸ Finset.mem_Icc.2 ⟨h1, h2⟩)
  obtain ⟨σ, hσ, hσc⟩ := hex (k + 2) (by omega) le_rfl
  obtain rfl : σ = s := Finset.eq_of_subset_of_card_le (hCs σ hσ).2 (by omega)
  obtain ⟨τ, hτ, hτc⟩ := hex (k + 1) (by omega) (by omega)
  obtain ⟨w, hw, hwτ⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := τ) (t := σ) (by omega)
  have hτe : τ = σ.erase w := Finset.eq_of_subset_of_card_le
    (fun v hv => Finset.mem_erase.2 ⟨fun h => hwτ (h ▸ hv), (hCs τ hτ).2 hv⟩)
    (by rw [Finset.card_erase_of_mem hw]; omega)
  refine ⟨hσ, w, hw, fun ρ hρ => ?_⟩
  obtain ⟨hρσ, hρC⟩ := Finset.mem_erase.1 hρ
  have h1 : ρ.card < σ.card := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.2 ⟨(hCs ρ hρC).2, hρσ⟩)
  rw [← hτe]
  rcases hch.total (Finset.mem_coe.2 hρC) (Finset.mem_coe.2 hτ) with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h (by omega)).symm.subset

/-- The simplex spanned by a full flag contains a neighbourhood, of definite size in barycentric coordinates. -/
theorem flag_ball {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V] {e : ℝ} (he : 0 < e) :
    ∀ k : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ (s : Finset V) (C : Finset (Finset V)) (p : Finset V → V),
      s.card = k + 1 → IsChain (· ⊆ ·) (C : Set (Finset V)) → C.card = k + 1 →
      (∀ σ ∈ C, σ.Nonempty ∧ σ ⊆ s) →
      (∀ σ ∈ C, ∃ a : V → ℝ, (∀ v ∈ σ, e ≤ a v) ∧ ∑ v ∈ σ, a v = 1 ∧ ∑ v ∈ σ, a v • v = p σ) →
      ∃ z : V → ℝ, (∀ v ∈ s, 0 ≤ z v) ∧ ∑ v ∈ s, z v = 1 ∧ ∀ β : V → ℝ, ∑ v ∈ s, β v = 1 →
        (∀ v ∈ s, |β v - z v| ≤ r) → ∑ v ∈ s, β v • v ∈ convexHull ℝ (p '' (C : Set (Finset V))) := by
  intro k
  induction k with
  | zero =>
    refine ⟨1, one_pos, fun s C p hs _ hC hCs hp => ?_⟩
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 hs
    obtain ⟨σ, rfl⟩ := Finset.card_eq_one.1 hC
    obtain ⟨h1, h2⟩ := hCs σ (Finset.mem_singleton_self σ)
    obtain rfl : σ = {w} := (Finset.subset_singleton_iff.1 h2).resolve_left h1.ne_empty
    obtain ⟨a, -, ha1, ha2⟩ := hp {w} (Finset.mem_singleton_self _)
    refine ⟨fun _ => 1, fun _ _ => zero_le_one, by simp, fun β hβ _ => ?_⟩
    rw [Finset.sum_singleton] at ha1 ha2 hβ ⊢
    rw [hβ, ← ha1, ha2]
    exact subset_convexHull ℝ _ ⟨{w}, by simp, rfl⟩
  | succ k ih =>
    obtain ⟨r₀, hr₀, ih⟩ := ih
    refine ⟨min (e / 4) (r₀ / (4 * (1 + 2 / e))), by positivity, fun s C p hs hch hC hCs hp => ?_⟩
    obtain ⟨hsC, w, hw, hmiss⟩ := flag_top s hs C hch hC hCs
    have hsc : (s.erase w).card = k + 1 := by rw [Finset.card_erase_of_mem hw, hs]; rfl
    obtain ⟨z₀, hz0, hz1, hz⟩ := ih (s.erase w) (C.erase s) p hsc
      (hch.mono (Finset.coe_subset.2 (Finset.erase_subset _ _)))
      (by rw [Finset.card_erase_of_mem hsC, hC]; rfl)
      (fun σ hσ => ⟨(hCs σ (Finset.mem_of_mem_erase hσ)).1, hmiss σ hσ⟩)
      (fun σ hσ => hp σ (Finset.mem_of_mem_erase hσ))
    obtain ⟨a, ha0, ha1, hap⟩ := hp s hsC
    -- the centre, extended by zero at `w`
    let z' : V → ℝ := fun v => if v = w then 0 else z₀ v
    have hz'w : z' w = 0 := if_pos rfl
    have hz'v : ∀ v ∈ s.erase w, z' v = z₀ v := fun v hv => if_neg (Finset.ne_of_mem_erase hv)
    have hz'0 : ∀ v ∈ s, 0 ≤ z' v := fun v hv => by
      by_cases h : v = w
      · rw [h, hz'w]
      · rw [hz'v v (Finset.mem_erase.2 ⟨h, hv⟩)]; exact hz0 v (Finset.mem_erase.2 ⟨h, hv⟩)
    have hz'1 : ∑ v ∈ s, z' v = 1 := by
      rw [← Finset.add_sum_erase s _ hw, hz'w, zero_add, Finset.sum_congr rfl hz'v, hz1]
    have ha00 : ∀ v ∈ s, 0 ≤ a v := fun v hv => he.le.trans (ha0 v hv)
    refine ⟨fun v => 1 / 2 * a v + 1 / 2 * z' v,
      fun v hv => by have := ha00 v hv; have := hz'0 v hv; positivity, ?_, fun β hβ1 hβ => ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha1, hz'1]; norm_num
    obtain ⟨r, hr⟩ : ∃ r, r = min (e / 4) (r₀ / (4 * (1 + 2 / e))) := ⟨_, rfl⟩
    rw [← hr] at hβ
    have hr1 : r ≤ e / 4 := hr ▸ min_le_left _ _
    have hr2 : 4 * (r + 2 * (r / e)) ≤ r₀ := by
      have h1 : r ≤ r₀ / (4 * (1 + 2 / e)) := hr ▸ min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h1
      calc 4 * (r + 2 * (r / e)) = r * (4 * (1 + 2 / e)) := by ring
        _ ≤ r₀ := h1
    have haw : e ≤ a w := ha0 w hw
    have haw0 : 0 < a w := he.trans_le haw
    obtain ⟨t, ht⟩ : ∃ t, t = β w / a w := ⟨_, rfl⟩
    have htw : t * a w = β w := by rw [ht, div_mul_cancel₀ _ haw0.ne']
    have h1 := hβ w hw
    simp only [hz'w, mul_zero, add_zero] at h1
    have hr0 : 0 ≤ r := (abs_nonneg _).trans h1
    have htd : |t - 1 / 2| ≤ r / e := by
      have h2 : β w - 1 / 2 * a w = (t - 1 / 2) * a w := by rw [← htw]; ring
      rw [h2, abs_mul, abs_of_pos haw0] at h1
      rw [le_div_iff₀ he]
      exact (mul_le_mul_of_nonneg_left haw (abs_nonneg _)).trans h1
    have hre : r / e ≤ 1 / 4 := by rw [div_le_iff₀ he]; linarith
    obtain ⟨ht1, ht2⟩ := abs_le.1 (htd.trans hre)
    have h1t : 0 < 1 - t := by linarith
    let γ : V → ℝ := fun v => (β v - t * a v) / (1 - t)
    have hγw : γ w = 0 := by simp only [γ]; rw [htw, sub_self, zero_div]
    have hγ1 : ∑ v ∈ s.erase w, γ v = 1 := by
      have h2 : ∑ v ∈ s, γ v = 1 := by
        simp only [γ]
        rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hβ1, ha1, mul_one,
          div_self h1t.ne']
      rw [← h2, ← Finset.add_sum_erase s _ hw, hγw, zero_add]
    have hγz : ∀ v ∈ s.erase w, |γ v - z₀ v| ≤ r₀ := by
      intro v hv
      have hvs := Finset.mem_of_mem_erase hv
      have h2 := hβ v hvs
      have a1 : a v ≤ 1 := ha1 ▸ Finset.single_le_sum ha00 hvs
      have a2 : z' v ≤ 1 := hz'1 ▸ Finset.single_le_sum hz'0 hvs
      have a3 : |z' v - a v| ≤ 2 := by
        have := ha00 v hvs
        have := hz'0 v hvs
        rw [abs_le]; constructor <;> linarith
      rw [← hz'v v hv]
      have h3 : γ v - z' v = ((β v - (1 / 2 * a v + 1 / 2 * z' v)) + (t - 1 / 2) * (z' v - a v)) / (1 - t) := by
        simp only [γ]
        field_simp
        ring
      rw [h3, abs_div, abs_of_pos h1t, div_le_iff₀ h1t]
      have h4 : |(t - 1 / 2) * (z' v - a v)| ≤ r / e * 2 := by
        rw [abs_mul]
        exact mul_le_mul htd a3 (abs_nonneg _) (by positivity)
      have h5 := abs_add_le (β v - (1 / 2 * a v + 1 / 2 * z' v)) ((t - 1 / 2) * (z' v - a v))
      have h6 : r₀ * (1 / 4) ≤ r₀ * (1 - t) := mul_le_mul_of_nonneg_left (by linarith) hr₀.le
      linarith
    have h7 := hz γ hγ1 hγz
    have h8 : ∑ v ∈ s, β v • v = t • p s + (1 - t) • ∑ v ∈ s.erase w, γ v • v := by
      have h9 : ∑ v ∈ s.erase w, γ v • v = ∑ v ∈ s, γ v • v := by
        rw [← Finset.add_sum_erase s _ hw, hγw, zero_smul, zero_add]
      rw [h9, ← hap, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1
      simp only [γ]
      field_simp
      ring
    have hps : p s ∈ convexHull ℝ (p '' (C : Set (Finset V))) :=
      subset_convexHull ℝ _ ⟨s, Finset.mem_coe.2 hsC, rfl⟩
    rw [h8]
    exact (convex_convexHull ℝ _) hps
      (convexHull_mono (image_mono (Finset.coe_subset.2 (Finset.erase_subset s C))) h7)
      (by linarith) h1t.le (by ring)

/-- An affine function with values in `[0, 1]` on a ball of radius `ρ` is `1/ρ`-Lipschitz. -/
theorem slope_real {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (ψ : V →ᵃ[ℝ] ℝ)
    (c : V) {ρ : ℝ} (hρ : 0 < ρ) (h : ∀ x ∈ closedBall c ρ, 0 ≤ ψ x ∧ ψ x ≤ 1) (x y : V) :
    ρ * |ψ x - ψ y| ≤ ‖x - y‖ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hu : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  obtain ⟨a, ha⟩ : ∃ a, a = ρ / ‖x - y‖ := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have hau : a * ‖x - y‖ = ρ := by rw [ha]; field_simp
  have h1 := h (c + a • (x - y)) (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha0.le, hau])
  have h2 := h c (mem_closedBall_self hρ.le)
  have h5 : ψ (c + a • (x - y)) - ψ c = a * (ψ x - ψ y) := by
    have e1 := ψ.linearMap_vsub (c + a • (x - y)) c
    have e2 := ψ.linearMap_vsub x y
    simp only [vsub_eq_sub] at e1 e2
    rw [← e1, ← e2, add_sub_cancel_left, map_smul, smul_eq_mul]
  have h6 : |a * (ψ x - ψ y)| ≤ 1 := by
    rw [← h5, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [abs_mul, abs_of_pos ha0] at h6
  calc ρ * |ψ x - ψ y| = a * |ψ x - ψ y| * ‖x - y‖ := by rw [← hau]; ring
    _ ≤ 1 * ‖x - y‖ := by gcongr
    _ = _ := one_mul _

/-- A neighbourhood in barycentric coordinates of a fat simplex contains a ball of proportional size. -/
theorem ball_of_coordinates {N : ℕ} (t : Finset (EuclideanSpace ℝ (Fin N))) (hind : AffineIndependent ℝ ((↑) : t → (EuclideanSpace ℝ (Fin N))))
    (htc : t.card = N + 1) {θ r : ℝ} (hθ : 0 < θ) (hr : 0 < r)
    (hfat : ∃ c, closedBall c (θ * diam (t : Set (EuclideanSpace ℝ (Fin N)))) ⊆ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))))
    (z : (EuclideanSpace ℝ (Fin N)) → ℝ) (hz : ∑ v ∈ t, z v = 1) (A : Set (EuclideanSpace ℝ (Fin N)))
    (hA : ∀ β : (EuclideanSpace ℝ (Fin N)) → ℝ, ∑ v ∈ t, β v = 1 → (∀ v ∈ t, |β v - z v| ≤ r) → ∑ v ∈ t, β v • v ∈ A) :
    closedBall (∑ v ∈ t, z v • v) (r * θ * diam (t : Set (EuclideanSpace ℝ (Fin N)))) ⊆ A := by
  classical
  intro y hy
  rcases eq_or_ne y (∑ v ∈ t, z v • v) with rfl | hne
  · exact hA z hz fun v _ => by rw [sub_self, abs_zero]; exact hr.le
  have hd : 0 < diam (t : Set (EuclideanSpace ℝ (Fin N))) := by
    refine lt_of_le_of_ne diam_nonneg fun h0 => hne ?_
    rw [← h0, mul_zero, mem_closedBall] at hy
    exact dist_le_zero.1 hy
  let b : AffineBasis t ℝ (EuclideanSpace ℝ (Fin N)) :=
    ⟨(↑), hind, hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [htc])⟩
  have hb : ∀ v : t, b v = (v : (EuclideanSpace ℝ (Fin N))) := fun v => rfl
  obtain ⟨c, hc⟩ := hfat
  -- coordinates of a combination
  have hcoord : ∀ β : (EuclideanSpace ℝ (Fin N)) → ℝ, ∑ v ∈ t, β v = 1 → ∀ v : t, b.coord v (∑ v ∈ t, β v • v) = β v := by
    intro β hβ v
    have h1 := affineIndependent_iff.1 hind Finset.univ
      (fun v => b.coord v (∑ v ∈ t, β v • v) - β v)
      (by rw [Finset.sum_sub_distrib, b.sum_coord_apply_eq_one, Finset.sum_coe_sort t β, hβ, sub_self])
      (by
        simp only [sub_smul]
        rw [Finset.sum_sub_distrib, Finset.sum_coe_sort t fun v => β v • v]
        have := b.linear_combination_coord_eq_self (∑ v ∈ t, β v • v)
        simp only [hb] at this
        rw [this, sub_self])
    exact sub_eq_zero.1 (h1 v (Finset.mem_univ _))
  have h01 : ∀ v : t, ∀ x ∈ closedBall c (θ * diam (t : Set (EuclideanSpace ℝ (Fin N)))), 0 ≤ b.coord v x ∧ b.coord v x ≤ 1 := by
    intro v x hx
    obtain ⟨a, ha0, ha1, rfl⟩ := (mem_hull_iff _ _).1 (hc hx)
    rw [hcoord a ha1 v]
    exact ⟨ha0 v v.2, ha1 ▸ Finset.single_le_sum ha0 v.2⟩
  let β : (EuclideanSpace ℝ (Fin N)) → ℝ := fun v => if h : v ∈ t then b.coord ⟨v, h⟩ y else 0
  have hβ : ∀ v : t, β v = b.coord v y := fun v => dif_pos v.2
  have h1 : ∑ v ∈ t, β v = 1 := by
    rw [← Finset.sum_coe_sort t β]
    simp only [hβ]
    exact b.sum_coord_apply_eq_one y
  have h2 : ∑ v ∈ t, β v • v = y := by
    rw [← Finset.sum_coe_sort t fun v => β v • v]
    simp only [hβ]
    exact b.linear_combination_coord_eq_self y
  rw [← h2]
  refine hA β h1 fun v hv => ?_
  have h3 := slope_real (b.coord ⟨v, hv⟩) c (by positivity) (h01 ⟨v, hv⟩) y (∑ v ∈ t, z v • v)
  rw [hcoord z hz ⟨v, hv⟩, ← hβ ⟨v, hv⟩, ← dist_eq_norm] at h3
  have h4 := h3.trans (mem_closedBall.1 hy)
  have h5 : r * θ * diam (t : Set (EuclideanSpace ℝ (Fin N))) = θ * diam (t : Set (EuclideanSpace ℝ (Fin N))) * r := by ring
  rw [h5] at h4
  exact le_of_mul_le_mul_left h4 (by positivity)

theorem OMA.solution : OMA.R_mo_309734_R1_H2_R1_H4_R1.H1 := by
  classical
  intro N θ e hθ he
  obtain ⟨r, hr, hflag⟩ := flag_ball (V := (EuclideanSpace ℝ (Fin N))) he N
  refine ⟨r * θ, by positivity, fun L p hfat hpw => ?_⟩
  have hp : ∀ s ∈ L.faces, ∃ a : (EuclideanSpace ℝ (Fin N)) → ℝ, (∀ v ∈ s, 0 < a v) ∧ ∑ v ∈ s, a v = 1 ∧
      ∑ v ∈ s, a v • v = p s := fun s hs => by
    obtain ⟨a, h1, h2⟩ := hpw s hs
    exact ⟨a, fun v hv => he.trans_le (h1 v hv), h2⟩
  have hpm : ∀ s ∈ L.faces, p s ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) := fun s hs => by
    obtain ⟨a, h1, h2, h3⟩ := hp s hs
    exact (mem_hull_iff _ _).2 ⟨a, fun v hv => (h1 v hv).le, h2, h3⟩
  have hinj : InjOn p L.faces := fun s hs s' hs' h =>
    (face_subset_of_interior L hs hs' (hp s hs) (h ▸ hpm s' hs')).antisymm
      (face_subset_of_interior L hs' hs (hp s' hs') (h ▸ hpm s hs))
  -- weights on a chain
  have hrep : ∀ C : Finset (Finset (EuclideanSpace ℝ (Fin N))), (∀ s ∈ C, s ∈ L.faces) →
      ∀ x ∈ convexHull ℝ (p '' (C : Set (Finset (EuclideanSpace ℝ (Fin N))))), ∃ w : Finset (EuclideanSpace ℝ (Fin N)) → ℝ, (∀ s, 0 ≤ w s) ∧
        (∀ s ∉ C, w s = 0) ∧ ∑ s ∈ C, w s = 1 ∧ ∑ s ∈ C, w s • p s = x := by
    intro C hC x hx
    have hCi : InjOn p (C : Set (Finset (EuclideanSpace ℝ (Fin N)))) := hinj.mono fun s hs => hC s hs
    rw [← Finset.coe_image] at hx
    obtain ⟨a, h1, h2, h3⟩ := (mem_hull_iff _ _).1 hx
    rw [Finset.sum_image hCi] at h2 h3
    refine ⟨fun s => if s ∈ C then a (p s) else 0, fun s => ?_, fun s hs => if_neg hs, ?_, ?_⟩
    · by_cases hs : s ∈ C
      · simp only [hs, if_true]; exact h1 _ (Finset.mem_image_of_mem p hs)
      · simp only [hs, if_false]; exact le_rfl
    · rw [← h2]; exact Finset.sum_congr rfl fun s hs => if_pos hs
    · rw [← h3]; exact Finset.sum_congr rfl fun s hs => congrArg (· • p s) (if_pos hs)
  let K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)) :=
    { faces := {c | ∃ C : Finset (Finset (EuclideanSpace ℝ (Fin N))), C.Nonempty ∧ (∀ s ∈ C, s ∈ L.faces) ∧
        IsChain (· ⊆ ·) (C : Set (Finset (EuclideanSpace ℝ (Fin N)))) ∧ (c : Set (EuclideanSpace ℝ (Fin N))) = p '' C}
      isRelLowerSet_faces := by
        rintro c ⟨C, a1, a2, a3, a4⟩
        refine ⟨Finset.coe_nonempty.1 (a4 ▸ (Finset.coe_nonempty.2 a1).image p), fun v hvu hv => ?_⟩
        have a5 : (v : Set (EuclideanSpace ℝ (Fin N))) = p '' ((C.filter fun s => p s ∈ v : Finset (Finset (EuclideanSpace ℝ (Fin N)))) : Set (Finset (EuclideanSpace ℝ (Fin N)))) := by
          ext x
          constructor
          · intro hx
            obtain ⟨s, hs, rfl⟩ := (a4 ▸ Finset.coe_subset.2 hvu hx : x ∈ p '' (C : Set (Finset (EuclideanSpace ℝ (Fin N)))))
            exact ⟨s, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hs, hx⟩), rfl⟩
          · rintro ⟨s, hs, rfl⟩
            exact (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).2
        refine ⟨C.filter fun s => p s ∈ v, ?_, fun s hs => a2 s (Finset.mem_filter.1 hs).1,
          a3.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)), a5⟩
        obtain ⟨x, hx⟩ := hv
        obtain ⟨s, hs, -⟩ := (a5 ▸ Finset.mem_coe.2 hx : x ∈ p '' _)
        exact ⟨s, hs⟩
      indep := by
        rintro c ⟨C, a1, a2, a3, a4⟩
        have h1 := (chain_independent L p hp C a2 a3).range
        refine h1.mono (t := range fun s : C => p s) fun x hx => ?_
        obtain ⟨s, hs, rfl⟩ := (a4 ▸ hx : x ∈ p '' (C : Set (Finset (EuclideanSpace ℝ (Fin N)))))
        exact ⟨⟨s, hs⟩, rfl⟩
      inter_subset_convexHull := by
        rintro c c' ⟨C, a1, a2, a3, a4⟩ ⟨C', b1, b2, b3, b4⟩ x ⟨hx, hx'⟩
        rw [a4] at hx
        rw [b4] at hx'
        obtain ⟨w, w1, w2, w3, w4⟩ := hrep C a2 x hx
        obtain ⟨w', w1', w2', w3', w4'⟩ := hrep C' b2 x hx'
        have h1 := chain_combination_unique L p hp C C' a2 b2 a3 b3 w w' w1 w1' w2 w2' w3 w3'
          (w4.trans w4'.symm)
        have h2 : ∀ s ∈ C, s ∉ C ∩ C' → w s = 0 := fun s hs hs' => by
          rw [h1 s]
          exact w2' s fun h => hs' (Finset.mem_inter.2 ⟨hs, h⟩)
        rw [← w4, ← Finset.sum_subset Finset.inter_subset_left fun s hs hs' => by
          rw [h2 s hs hs', zero_smul]]
        refine (convex_convexHull ℝ _).sum_mem (fun s _ => w1 s) ?_ fun s hs => ?_
        · rw [Finset.sum_subset Finset.inter_subset_left h2, w3]
        · obtain ⟨hs1, hs2⟩ := Finset.mem_inter.1 hs
          refine subset_convexHull ℝ _ ⟨?_, ?_⟩
          · rw [a4]; exact ⟨s, hs1, rfl⟩
          · rw [b4]; exact ⟨s, hs2, rfl⟩ }
  refine ⟨K, fun c => Iff.rfl, fun C hch hC t ht htc hCt => ?_⟩
  obtain ⟨z, -, hz1, hz⟩ := hflag t C p htc hch hC
    (fun s hs => ⟨L.nonempty_of_mem_faces (hCt s hs).1, (hCt s hs).2⟩)
    (fun s hs => hpw s (hCt s hs).1)
  exact ⟨_, ball_of_coordinates t (L.indep ht) htc hθ hr (hfat t ht htc) z hz1 _ hz⟩
