import OMAReductions.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2

/-! A configuration of `n ≥ d + 1` points in general position in `ℝ^d` extends by one point. -/

open OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio
open MeasureTheory Module

namespace McMullenH3

/-- Any at most `d + 1` points of a configuration in general position are affinely independent:
they extend to `d + 1` of the points since `d + 1 ≤ n`. -/
theorem genPos_small {d n : ℕ} (hn : d + 1 ≤ n) (x : Fin n → (Fin d → ℝ)) (hx : GenPos x)
    (t : Finset (Fin n)) (ht : t.card ≤ d + 1) : AffineIndependent ℝ (fun i : t => x i) := by
  obtain ⟨u, htu, hu⟩ := Finset.exists_superset_card_eq ht (by simpa using hn)
  let f : t ↪ u := ⟨fun i => ⟨i.1, htu i.2⟩, fun a b h => by
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'⟩
  exact (hx u hu).comp_embedding f

/-- At most `d` points of `ℝ^d` span a proper affine subspace. -/
theorem span_ne_top {d n : ℕ} (x : Fin n → (Fin d → ℝ)) (t : Finset (Fin n)) (ht : t.card ≤ d) :
    affineSpan ℝ (x '' (t : Set (Fin n))) ≠ ⊤ := by
  classical
  rcases t.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.coe_empty, Set.image_empty, AffineSubspace.span_empty]
    exact AffineSubspace.bot_ne_top (k := ℝ) (V := Fin d → ℝ) (P := Fin d → ℝ)
  · intro htop
    have hpos := hne.card_pos
    have hcard : t.card = (t.card - 1) + 1 := by omega
    have hle := finrank_vectorSpan_image_finset_le (k := ℝ) x t hcard
    rw [Finset.coe_image, ← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top,
      Module.finrank_fin_fun] at hle
    omega

/-- The old indices `j : Fin n` whose image `castSucc j` lies in `s`. -/
def oldIdx {n : ℕ} (s : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter (fun j => j.castSucc ∈ s)

theorem mem_oldIdx {n : ℕ} {s : Finset (Fin (n + 1))} {j : Fin n} :
    j ∈ oldIdx s ↔ j.castSucc ∈ s := by
  simp [oldIdx]

theorem card_oldIdx_le {n : ℕ} (s : Finset (Fin (n + 1))) :
    (oldIdx s).card ≤ (s.erase (Fin.last n)).card := by
  rw [← Finset.card_map Fin.castSuccEmb]
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_map] at hj
  obtain ⟨a, ha, rfl⟩ := hj
  exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last a, mem_oldIdx.mp ha⟩

/-- Indices of `s` other than the last one, viewed as old indices. -/
def toOld {n : ℕ} (s : Finset (Fin (n + 1))) {ι : Type} (e : ι → s)
    (he : ∀ i, (e i : Fin (n + 1)) ≠ Fin.last n) (hinj : Function.Injective e) : ι ↪ oldIdx s :=
  ⟨fun i => ⟨(e i : Fin (n + 1)).castPred (he i),
      mem_oldIdx.mpr (by rw [Fin.castSucc_castPred]; exact (e i).2)⟩,
    fun a b h => by
      have h' : (e a : Fin (n + 1)).castPred (he a) = (e b : Fin (n + 1)).castPred (he b) :=
        congrArg Subtype.val h
      exact hinj (Subtype.ext (Fin.castPred_inj.mp h'))⟩

theorem snoc_eq {d n : ℕ} (x : Fin n → (Fin d → ℝ)) (y : Fin d → ℝ) (j : Fin (n + 1))
    (h : j ≠ Fin.last n) : Fin.snoc (α := fun _ => Fin d → ℝ) x y j = x (j.castPred h) := by
  conv_lhs => rw [← Fin.castSucc_castPred j h]
  rw [Fin.snoc_castSucc]

end McMullenH3

open McMullenH3 in
/-- The affine spans of at most `d` of the points are finitely many proper affine subspaces, hence
Lebesgue-null; a point `y` outside all of them extends the configuration in general position. -/
theorem OMA.solution :
    OMA.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2.H3 := by
  intro d n hn x hx
  classical
  let B : Set (Fin d → ℝ) := ⋃ t ∈ {t : Finset (Fin n) | t.card ≤ d},
    (affineSpan ℝ (x '' (t : Set (Fin n))) : Set (Fin d → ℝ))
  have hB : volume B = 0 := by
    refine (measure_biUnion_null_iff (Set.to_countable _)).mpr fun t ht => ?_
    exact Measure.addHaar_affineSubspace volume _ (span_ne_top x t ht)
  obtain ⟨y, hy⟩ : ∃ y, y ∉ B := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hU : B = Set.univ := Set.eq_univ_of_forall h
    rw [hU] at hB
    exact isOpen_univ.measure_ne_zero (μ := volume) Set.univ_nonempty hB
  have hyt : ∀ t : Finset (Fin n), t.card ≤ d → y ∉ affineSpan ℝ (x '' (t : Set (Fin n))) :=
    fun t ht hmem => hy (Set.mem_biUnion ht hmem)
  refine ⟨Fin.snoc (α := fun _ => Fin d → ℝ) x y, ?_, fun i => by simp⟩
  intro s hs
  by_cases hlast : Fin.last n ∈ s
  · have htcard : (oldIdx s).card ≤ d := by
      have h1 := card_oldIdx_le s
      rw [Finset.card_erase_of_mem hlast, hs] at h1
      omega
    apply AffineIndependent.affineIndependent_of_notMem_span (i := ⟨Fin.last n, hlast⟩)
    · have hind := genPos_small hn x hx (oldIdx s) (by omega)
      have he : ∀ j : {j : s // j ≠ ⟨Fin.last n, hlast⟩}, (j.1 : Fin (n + 1)) ≠ Fin.last n :=
        fun j h => j.2 (Subtype.ext h)
      have key := hind.comp_embedding (toOld s Subtype.val he Subtype.val_injective)
      have hfun : ((fun i : oldIdx s => x i) ∘ toOld s Subtype.val he Subtype.val_injective) =
          fun j : {j : s // j ≠ ⟨Fin.last n, hlast⟩} =>
            Fin.snoc (α := fun _ => Fin d → ℝ) x y ((j : s) : Fin (n + 1)) := by
        funext j
        simp only [Function.comp_apply, toOld]
        exact (snoc_eq x y ((j : s) : Fin (n + 1)) (he j)).symm
      rw [hfun] at key
      exact key
    · intro hmem
      have hsubset : (fun j : s => Fin.snoc (α := fun _ => Fin d → ℝ) x y (j : Fin (n + 1))) ''
          {j | j ≠ ⟨Fin.last n, hlast⟩} ⊆ x '' ((oldIdx s : Finset (Fin n)) : Set (Fin n)) := by
        rintro z ⟨j, hj, rfl⟩
        have hjl : (j : Fin (n + 1)) ≠ Fin.last n := fun h => hj (Subtype.ext h)
        refine ⟨(j : Fin (n + 1)).castPred hjl, ?_, (snoc_eq x y _ hjl).symm⟩
        rw [Finset.mem_coe, mem_oldIdx, Fin.castSucc_castPred]
        exact j.2
      have h2 := affineSpan_mono (k := ℝ) hsubset hmem
      simp only [Fin.snoc_last] at h2
      exact hyt (oldIdx s) htcard h2
  · have he : ∀ j : s, ((id j : s) : Fin (n + 1)) ≠ Fin.last n := fun j h => hlast (h ▸ j.2)
    have htcard : (oldIdx s).card ≤ d + 1 := by
      have h1 := card_oldIdx_le s
      rw [Finset.erase_eq_of_notMem hlast, hs] at h1
      exact h1
    have hind := genPos_small hn x hx (oldIdx s) htcard
    have key := hind.comp_embedding (toOld s id he Function.injective_id)
    have hfun : ((fun i : oldIdx s => x i) ∘ toOld s id he Function.injective_id) =
        fun j : s => Fin.snoc (α := fun _ => Fin d → ℝ) x y (j : Fin (n + 1)) := by
      funext j
      simp only [Function.comp_apply, toOld]
      exact (snoc_eq x y (j : Fin (n + 1)) (he j)).symm
    rw [hfun] at key
    exact key
