import OMAStatements.S_mo_460627
import Mathlib

/-!
# A manifold with a piecewise-linear atlas has a locally finite triangulation

MathOverflow 460627, Question 2. The fact is classical; this file is a complete formal proof for the
atlas definition of the question.

Outline.
1. Cover the manifold by locally finite compact pieces `Q i` with polyhedral chart images. On each
   piece, finitely many affine functionals `H i` resolve membership in other pieces and transitions
   between their assigned charts (`resolve`, `exists_sys`).
2. Two points are in the same cell when they are in the same pieces and all these functionals have
   the same signs. `Sys.le x y` says that `x` is in the closed cell of `y`. In each of its charts a
   closed cell is a compact convex polyhedron, and chart changes are affine on it
   (`Sys.closed_cell_iff`, `Sys.comb`).
3. Choose a point in every cell. Finite chains of cells are the simplices; they are realized on
   coordinate vectors of `ℕ → ℝ` (`orderComplex`) and mapped affinely into a chart.
4. This map is bijective, by induction on the cell along rays from the chosen point (`Sys.img_inj`,
   `Sys.img_surj`). It is continuous and closed, since the simplices and their images are locally
   finite families of compact sets.

No common subdivision of the given triangulations is needed.
-/

namespace OMA.Mo460627

open OMA.S_mo_460627 Topology

universe u

/-! ### Polyhedra and affine maps -/

/-- A set cut out by finitely many weak affine inequalities. -/
def IsPoly {n : ℕ} (S : Set (Model n)) : Prop :=
  ∃ F : Finset (Model n →ᵃ[ℝ] ℝ), ∀ v, v ∈ S ↔ ∀ g ∈ F, 0 ≤ g v

lemma aff_sum {V W κ : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ᵃ[ℝ] W) (s : Finset κ) (w : κ → ℝ) (p : κ → V) (h1 : ∑ k ∈ s, w k = 1) :
    f (∑ k ∈ s, w k • p k) = ∑ k ∈ s, w k • f (p k) := by
  have hd : ∀ v, f v = f.linear v + f 0 := fun v => by
    have := congrFun f.decomp v
    simpa using this
  rw [hd, map_sum]
  simp_rw [hd (p _), smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, h1, one_smul, map_smul]

lemma isPoly_simplex {n : ℕ} (s : Finset (Model n)) (hs : AffineIndependent ℝ ((↑) : s → Model n)) :
    IsPoly (convexHull ℝ (s : Set (Model n))) := by
  classical
  obtain ⟨t, hst, hti, htop⟩ := exists_subset_affineIndependent_affineSpan_eq_top
    (s := (s : Set (Model n))) hs
  let b : AffineBasis t ℝ (Model n) := ⟨((↑) : t → Model n), hti, by simpa using htop⟩
  have : Finite t := b.finite
  have := Fintype.ofFinite t
  have hb : ∀ i : t, b i = i := fun i => rfl
  refine ⟨Finset.univ.image b.coord ∪
    (Finset.univ.filter (fun i : t => (i : Model n) ∉ s)).image (fun i => -b.coord i), fun v => ?_⟩
  constructor
  · intro hv g hg
    have key : convexHull ℝ (s : Set (Model n)) ⊆ {v | 0 ≤ g v} := by
      refine convexHull_min ?_ ((convex_Ici (0:ℝ)).affine_preimage g)
      intro x hx
      have hxb : x = b ⟨x, hst hx⟩ := rfl
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_filter] at hg
      show 0 ≤ g x
      rcases hg with ⟨i, rfl⟩ | ⟨i, hi, rfl⟩
      · rw [hxb, b.coord_apply]; split_ifs <;> norm_num
      · have hne : i ≠ ⟨x, hst hx⟩ := by
          rintro rfl; exact hi hx
        show 0 ≤ -(b.coord i x)
        rw [hxb, b.coord_apply_ne hne]; norm_num
    exact key hv
  · intro h
    have h0 : ∀ i, 0 ≤ b.coord i v := fun i => h _ (by simp)
    have h1 : ∀ i : t, (i : Model n) ∉ s → b.coord i v = 0 := fun i hi => by
      have := h (-b.coord i) (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, by simp [hi], rfl⟩))
      change 0 ≤ -(b.coord i v) at this
      linarith [h0 i]
    rw [← b.linear_combination_coord_eq_self v]
    have hsub : ∑ i, b.coord i v • b i
        = ∑ i ∈ Finset.univ.filter (fun i : t => (i : Model n) ∈ s), b.coord i v • b i := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      rw [h1 i (by simpa using hi), zero_smul]
    have hsub1 : ∑ i ∈ Finset.univ.filter (fun i : t => (i : Model n) ∈ s), b.coord i v = 1 := by
      rw [← b.sum_coord_apply_eq_one v]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      exact h1 i (by simpa using hi)
    rw [hsub]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) hsub1 fun i hi => ?_
    exact subset_convexHull ℝ _ (by simpa [hb] using hi)

/-! ### Resolving one chart change on a compact piece -/

lemma resolve {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
    (e f : OpenPartialHomeomorph M (Model n))
    (hP : PiecewiseAffineOn (e.symm.trans f) (e.symm.trans f).source)
    (A B : Set M) (hA : IsCompact A) (hB : IsCompact B) (hAe : A ⊆ e.source) (hBf : B ⊆ f.source)
    (pA : IsPoly (e '' A)) (pB : IsPoly (f '' B)) :
    ∃ H : Finset (Model n →ᵃ[ℝ] ℝ), ∀ x ∈ A, x ∈ B → ∃ a : Model n →ᵃ[ℝ] Model n,
      ∀ v, (∀ g ∈ H, 0 ≤ g (e x) → 0 ≤ g v) → ∃ y ∈ A, y ∈ B ∧ e y = v ∧ f y = a v := by
  classical
  obtain ⟨K, hK, hlf, haff⟩ := hP
  obtain ⟨FA, hFA⟩ := pA
  obtain ⟨FB, hFB⟩ := pB
  have hsrc : ∀ v, v ∈ K.space ↔ v ∈ e.target ∧ e.symm v ∈ f.source := by
    intro v; rw [hK, OpenPartialHomeomorph.trans_source]; simp
  have hC : IsCompact (e '' (A ∩ B)) :=
    (hA.inter hB).image_of_continuousOn (e.continuousOn.mono (Set.inter_subset_left.trans hAe))
  have hCK : e '' (A ∩ B) ⊆ K.space := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hsrc, e.left_inv (hAe hx.1)]
    exact ⟨e.map_source (hAe hx.1), hBf hx.2⟩
  have hC' : IsCompact ((↑) ⁻¹' (e '' (A ∩ B)) : Set K.space) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, Set.inter_eq_right.2 hCK]
    exact hC
  have hfin := hlf.finite_nonempty_inter_compact hC'
  choose a ha using fun s : K.faces => haff s.1 s.2
  choose G hG using fun s : K.faces => isPoly_simplex s.1 (K.indep s.2)
  refine ⟨FA ∪ hfin.toFinset.biUnion (fun s => G s ∪ FB.image (fun g => g.comp (a s))),
    fun x hxA hxB => ?_⟩
  have hxK : e x ∈ K.space := hCK ⟨x, ⟨hxA, hxB⟩, rfl⟩
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hxK
  have hsf : (⟨s, hs⟩ : K.faces) ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨⟨e x, hxK⟩, hxs, ⟨x, ⟨hxA, hxB⟩, rfl⟩⟩
  refine ⟨a ⟨s, hs⟩, fun v hv => ?_⟩
  have hvA : v ∈ e '' A := (hFA v).2 fun g hg =>
    hv g (Finset.mem_union_left _ hg) ((hFA _).1 ⟨x, hxA, rfl⟩ g hg)
  have hvs : v ∈ convexHull ℝ (s : Set (Model n)) := (hG ⟨s, hs⟩ v).2 fun g hg =>
    hv g (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, hsf, Finset.mem_union_left _ hg⟩))
      ((hG ⟨s, hs⟩ _).1 hxs g hg)
  have hfx : f x = a ⟨s, hs⟩ (e x) := by
    have := ha ⟨s, hs⟩ hxs
    rw [← this]
    simp [e.left_inv (hAe hxA)]
  have hvB : a ⟨s, hs⟩ v ∈ f '' B := (hFB _).2 fun g hg => by
    refine hv (g.comp (a ⟨s, hs⟩)) (Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨_, hsf, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)⟩)) ?_
    show 0 ≤ g (a ⟨s, hs⟩ (e x))
    rw [← hfx]
    exact (hFB _).1 ⟨x, hxB, rfl⟩ g hg
  obtain ⟨y, hyA, rfl⟩ := hvA
  have hyK := (hsrc _).1 (K.convexHull_subset_space hs hvs)
  rw [e.left_inv (hAe hyA)] at hyK
  have hfy : f y = a ⟨s, hs⟩ (e y) := by
    have := ha ⟨s, hs⟩ hvs
    rw [← this]
    simp [e.left_inv (hAe hyA)]
  obtain ⟨z, hzB, hz⟩ := hvB
  have : z = y := f.injOn (hBf hzB) hyK.2 (hz.trans hfy.symm)
  exact ⟨y, hyA, this ▸ hzB, rfl, hfy⟩

/-! ### Resolved systems of boxes and their cells -/

/-- `a` has the sign of `b`, or is zero. -/
def Wk (a b : ℝ) : Prop := (0 ≤ b → 0 ≤ a) ∧ (b ≤ 0 → a ≤ 0)

lemma Wk.trans {a b c : ℝ} (h : Wk a b) (h' : Wk b c) : Wk a c :=
  ⟨fun hc => h.1 (h'.1 hc), fun hc => h.2 (h'.2 hc)⟩

lemma Wk.sum {κ : Type*} {s : Finset κ} {w a : κ → ℝ} {b : ℝ} (hw : ∀ k ∈ s, 0 ≤ w k)
    (h : ∀ k ∈ s, Wk (a k) b) : Wk (∑ k ∈ s, w k • a k) b :=
  ⟨fun hb => Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) ((h k hk).1 hb),
   fun hb => Finset.sum_nonpos fun k hk => mul_nonpos_of_nonneg_of_nonpos (hw k hk) ((h k hk).2 hb)⟩

lemma Wk.sum_strict {κ : Type*} {s : Finset κ} {w a : κ → ℝ} {b : ℝ} (hw : ∀ k ∈ s, 0 ≤ w k)
    (h : ∀ k ∈ s, Wk (a k) b) {k₀ : κ} (hk : k₀ ∈ s) (hw0 : 0 < w k₀) (h0 : Wk b (a k₀)) :
    Wk b (∑ k ∈ s, w k • a k) := by
  constructor
  · intro hS
    by_contra hb
    push Not at hb
    have hneg : a k₀ < 0 := by
      by_contra hc
      push Not at hc
      exact absurd (h0.1 hc) (not_le.2 hb)
    have : ∑ k ∈ s, w k • a k < 0 := Finset.sum_neg'
      (fun k hk => mul_nonpos_of_nonneg_of_nonpos (hw k hk) ((h k hk).2 hb.le))
      ⟨k₀, hk, mul_neg_of_pos_of_neg hw0 hneg⟩
    linarith
  · intro hS
    by_contra hb
    push Not at hb
    have hpos : 0 < a k₀ := by
      by_contra hc
      push Not at hc
      exact absurd (h0.2 hc) (not_le.2 hb)
    have : 0 < ∑ k ∈ s, w k • a k := Finset.sum_pos'
      (fun k hk => mul_nonneg (hw k hk) ((h k hk).1 hb.le))
      ⟨k₀, hk, mul_pos hw0 hpos⟩
    linarith

/-- A locally finite cover by compact pieces in charts, with finitely many affine functionals
per piece whose signs resolve all overlaps and chart changes. -/
structure Sys (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Model n) M] where
  ι : Type u
  Q : ι → Set M
  φ : ι → OpenPartialHomeomorph M (Model n)
  H : ι → Finset (Model n →ᵃ[ℝ] ℝ)
  atl : ∀ i, φ i ∈ atlas (Model n) M
  ne : ∀ i, (Q i).Nonempty
  sub : ∀ i, Q i ⊆ (φ i).source
  cpt : ∀ i, IsCompact (Q i)
  cov : ∀ x, ∃ i, x ∈ Q i
  lf : LocallyFinite Q
  res : ∀ i j x, x ∈ Q i → x ∈ Q j → ∃ a : Model n →ᵃ[ℝ] Model n,
    ∀ v, (∀ f ∈ H i, Wk (f v) (f (φ i x))) → ∃ y ∈ Q i, y ∈ Q j ∧ φ i y = v ∧ φ j y = a v

namespace Sys

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M] (S : Sys n M)

/-- `x` lies in the closed cell of `y`. -/
def le (x y : M) : Prop :=
  ∀ i, y ∈ S.Q i → x ∈ S.Q i ∧ ∀ f ∈ S.H i, Wk (f (S.φ i x)) (f (S.φ i y))

lemma le_refl (x : M) : S.le x x := fun _ hi => ⟨hi, fun _ _ => ⟨id, id⟩⟩

lemma le_trans {x y z : M} (h : S.le x y) (h' : S.le y z) : S.le x z := fun i hi =>
  ⟨(h i (h' i hi).1).1, fun f hf => ((h i (h' i hi).1).2 f hf).trans ((h' i hi).2 f hf)⟩

lemma inj {i : S.ι} {x y : M} (hx : x ∈ S.Q i) (hy : y ∈ S.Q i) (h : S.φ i x = S.φ i y) : x = y :=
  (S.φ i).injOn (S.sub i hx) (S.sub i hy) h

/-- Signs in one chart already decide which pieces contain a point. -/
lemma mem_of_signs {i j : S.ι} {x z : M} (hx : x ∈ S.Q i) (hz : z ∈ S.Q i) (hzj : z ∈ S.Q j)
    (h : ∀ f ∈ S.H i, Wk (f (S.φ i x)) (f (S.φ i z))) : x ∈ S.Q j := by
  obtain ⟨a, ha⟩ := S.res i j z hz hzj
  obtain ⟨y, hyi, hyj, hy, -⟩ := ha _ h
  exact S.inj hyi hx hy ▸ hyj

/-- Transitions are affine on closed cells. -/
lemma trans_affine {i j : S.ι} {x : M} (hi : x ∈ S.Q i) (hj : x ∈ S.Q j) :
    ∃ a : Model n →ᵃ[ℝ] Model n, ∀ y, S.le y x → S.φ j y = a (S.φ i y) := by
  obtain ⟨a, ha⟩ := S.res i j x hi hj
  refine ⟨a, fun y hy => ?_⟩
  obtain ⟨y', hyi, hyj, h1, h2⟩ := ha _ (hy i hi).2
  rw [← h2, S.inj hyi (hy i hi).1 h1]

/-- In a chart, the closed cell is given by finitely many weak affine conditions. -/
lemma closed_cell_iff {i : S.ι} {x : M} (hi : x ∈ S.Q i) :
    ∃ a : S.ι → Model n →ᵃ[ℝ] Model n,
      (∀ j, x ∈ S.Q j → ∀ y, S.le y x → S.φ j y = a j (S.φ i y)) ∧
      ∀ v, (∃ y, S.le y x ∧ S.φ i y = v) ↔
        (∀ f ∈ S.H i, Wk (f v) (f (S.φ i x))) ∧
        ∀ j, x ∈ S.Q j → ∀ f ∈ S.H j, Wk (f (a j v)) (f (S.φ j x)) := by
  classical
  have : ∀ j, ∃ a : Model n →ᵃ[ℝ] Model n, x ∈ S.Q j →
      ∀ v, (∀ f ∈ S.H i, Wk (f v) (f (S.φ i x))) →
        ∃ y ∈ S.Q i, y ∈ S.Q j ∧ S.φ i y = v ∧ S.φ j y = a v := by
    intro j
    by_cases hj : x ∈ S.Q j
    · obtain ⟨a, ha⟩ := S.res i j x hi hj
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose a ha using this
  refine ⟨a, fun j hj y hy => ?_, fun v => ⟨?_, ?_⟩⟩
  · obtain ⟨y', hyi, hyj, h1, h2⟩ := ha j hj _ (hy i hi).2
    rw [← h2, S.inj hyi (hy i hi).1 h1]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(hy i hi).2, fun j hj f hf => ?_⟩
    obtain ⟨y', hyi, hyj, h1, h2⟩ := ha j hj _ (hy i hi).2
    rw [← h2, S.inj hyi (hy i hi).1 h1]
    exact (hy j hj).2 f hf
  · rintro ⟨h1, h2⟩
    obtain ⟨y, hyi, -, hy, -⟩ := ha i hi v h1
    refine ⟨y, fun j hj => ?_, hy⟩
    obtain ⟨y', hyi', hyj', h3, h4⟩ := ha j hj v h1
    obtain rfl := S.inj hyi' hyi (h3.trans hy.symm)
    exact ⟨hyj', fun f hf => h4 ▸ h2 j hj f hf⟩

/-- Closed cells are convex simultaneously in the assigned charts of all pieces containing the
defining point. -/
lemma comb {κ : Type*} (x : M) (s : Finset κ) (w : κ → ℝ) (y : κ → M) (hw : ∀ k ∈ s, 0 ≤ w k)
    (h1 : ∑ k ∈ s, w k = 1) (hy : ∀ k ∈ s, S.le (y k) x) :
    ∃ z, S.le z x ∧ ∀ i, x ∈ S.Q i → S.φ i z = ∑ k ∈ s, w k • S.φ i (y k) := by
  obtain ⟨i, hi⟩ := S.cov x
  have hv : ∀ f ∈ S.H i, Wk (f (∑ k ∈ s, w k • S.φ i (y k))) (f (S.φ i x)) := fun f hf => by
    rw [aff_sum f s w _ h1]
    exact Wk.sum hw fun k hk => (hy k hk i hi).2 f hf
  obtain ⟨a0, h0⟩ := S.res i i x hi hi
  obtain ⟨z, hz, -, hzv, -⟩ := h0 _ hv
  have key : ∀ j, x ∈ S.Q j → z ∈ S.Q j ∧ S.φ j z = ∑ k ∈ s, w k • S.φ j (y k) := by
    intro j hj
    obtain ⟨a, ha⟩ := S.res i j x hi hj
    obtain ⟨z', hzi, hzj, h2, h3⟩ := ha _ hv
    obtain rfl := S.inj hzi hz (h2.trans hzv.symm)
    refine ⟨hzj, ?_⟩
    rw [h3, aff_sum a s w _ h1]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨y', hyi, hyj, h4, h5⟩ := ha _ (hy k hk i hi).2
    rw [← h5, S.inj hyi (hy k hk i hi).1 h4]
  refine ⟨z, fun j hj => ⟨(key j hj).1, fun f hf => ?_⟩, fun j hj => (key j hj).2⟩
  rw [(key j hj).2, aff_sum f s w _ h1]
  exact Wk.sum hw fun k hk => (hy k hk j hj).2 f hf

/-- A convex combination of points of the closed cell giving positive weight to a point of its open
cell stays in the open cell. -/
lemma comb_strict {κ : Type*} {x z : M} {s : Finset κ} {w : κ → ℝ} {y : κ → M}
    (hw : ∀ k ∈ s, 0 ≤ w k) (h1 : ∑ k ∈ s, w k = 1) (hy : ∀ k ∈ s, S.le (y k) x)
    (hz : S.le z x) (hzv : ∀ i, x ∈ S.Q i → S.φ i z = ∑ k ∈ s, w k • S.φ i (y k))
    {k₀ : κ} (hk : k₀ ∈ s) (hw0 : 0 < w k₀) (h0 : S.le x (y k₀)) : S.le x z := by
  have key : ∀ i, x ∈ S.Q i → ∀ f ∈ S.H i, Wk (f (S.φ i x)) (f (S.φ i z)) := fun i hi f hf => by
    rw [hzv i hi, aff_sum f s w _ h1]
    exact Wk.sum_strict hw (fun k hk => (hy k hk i hi).2 f hf) hk hw0
      ((h0 i (hy k₀ hk i hi).1).2 f hf)
  obtain ⟨i, hi⟩ := S.cov x
  intro j hj
  have := S.mem_of_signs hi (hz i hi).1 hj (key i hi)
  exact ⟨this, key j this⟩

end Sys

/-! ### Existence of a resolved system -/

lemma exists_box {n : ℕ} (c : Model n) (U : Set (Model n)) (hU : U ∈ 𝓝 c) :
    ∃ B : Set (Model n), B ∈ 𝓝 c ∧ B ⊆ U ∧ IsCompact B ∧ IsPoly B := by
  classical
  let L := EuclideanSpace.equiv (Fin n) ℝ
  have h1 : L.symm ⁻¹' U ∈ 𝓝 (L c) := by
    apply L.symm.continuous.continuousAt
    simpa using hU
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  refine ⟨L ⁻¹' Metric.closedBall (L c) r, ?_, ?_, ?_, ?_⟩
  · exact L.continuous.continuousAt (Metric.closedBall_mem_nhds _ hr)
  · intro v hv
    have := hrU hv
    simpa using this
  · exact L.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)
  · let l : Fin n → (Model n →ᵃ[ℝ] ℝ) := fun k =>
      ((LinearMap.proj k : (Fin n → ℝ) →ₗ[ℝ] ℝ) ∘ₗ (L : Model n →ₗ[ℝ] (Fin n → ℝ))).toAffineMap
    have hl : ∀ k v, l k v = L v k := fun _ _ => rfl
    refine ⟨Finset.univ.image (fun k => l k - AffineMap.const ℝ _ (L c k - r)) ∪
      Finset.univ.image (fun k => AffineMap.const ℝ _ (L c k + r) - l k), fun v => ?_⟩
    have e1 : ∀ k, (l k - AffineMap.const ℝ (Model n) (L c k - r)) v = L v k - (L c k - r) :=
      fun _ => rfl
    have e2 : ∀ k, (AffineMap.const ℝ (Model n) (L c k + r) - l k) v = (L c k + r) - L v k :=
      fun _ => rfl
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_pi_le_iff hr.le]
    constructor
    · intro h g hg
      rcases Finset.mem_union.1 hg with hg | hg <;>
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hg
      · rw [e1]; have := abs_le.1 (Real.dist_eq _ _ ▸ h k); linarith
      · rw [e2]; have := abs_le.1 (Real.dist_eq _ _ ▸ h k); linarith
    · intro h k
      have h1 := h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
      have h2 := h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
      rw [e1] at h1
      rw [e2] at h2
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith

lemma exists_sys (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (Model n) M] (hP : PiecewiseLinearAtlas n M) :
    Nonempty (Sys n M) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Model n) M
  have hB : ∀ x : M, (𝓝 x).HasBasis
      (fun s : Set M => s ∈ 𝓝 x ∧ IsCompact s ∧ s ⊆ (chartAt (Model n) x).source ∧
        IsPoly (chartAt (Model n) x '' s)) (fun s => s) := by
    intro x
    refine Filter.hasBasis_iff.2 fun t => ⟨fun ht => ?_, fun ⟨s, hs, hst⟩ =>
      Filter.mem_of_superset hs.1 hst⟩
    set e := chartAt (Model n) x with he
    have hx : x ∈ e.source := mem_chart_source _ x
    have h1 : e.symm ⁻¹' t ∩ e.target ∈ 𝓝 (e x) :=
      Filter.inter_mem (e.tendsto_symm hx ht) (e.open_target.mem_nhds (e.map_source hx))
    obtain ⟨B, hBn, hBU, hBc, hBp⟩ := exists_box (e x) _ h1
    have hBt : B ⊆ e.target := fun v hv => (hBU hv).2
    refine ⟨e.symm '' B, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [e.symm_image_eq_source_inter_preimage hBt]
      exact Filter.inter_mem (e.open_source.mem_nhds hx) (e.continuousAt hx hBn)
    · exact hBc.image_of_continuousOn (e.continuousOn_symm.mono hBt)
    · rintro _ ⟨v, hv, rfl⟩
      exact e.map_target (hBt hv)
    · have : e '' (e.symm '' B) = B := by
        rw [Set.image_image]
        exact (Set.image_congr fun v hv => e.right_inv (hBt hv)).trans (Set.image_id' B)
      rw [this]; exact hBp
    · rintro _ ⟨v, hv, rfl⟩
      exact (hBU hv).1
  obtain ⟨α, c, Q, hQ, hcov, hlf⟩ := refinement_of_locallyCompact_sigmaCompact_of_nhds_basis hB
  have hJ : ∀ i, {j | (Q j ∩ Q i).Nonempty}.Finite := fun i =>
    hlf.finite_nonempty_inter_compact (hQ i).2.1
  choose G hG using fun i j => resolve (chartAt (Model n) (c i)) (chartAt (Model n) (c j))
    (hP _ (chart_mem_atlas _ _) _ (chart_mem_atlas _ _)) (Q i) (Q j) (hQ i).2.1 (hQ j).2.1
    (hQ i).2.2.1 (hQ j).2.2.1 (hQ i).2.2.2 (hQ j).2.2.2
  refine ⟨{ ι := α, Q := Q, φ := fun i => chartAt (Model n) (c i),
            H := fun i => (hJ i).toFinset.biUnion (G i),
            atl := fun i => chart_mem_atlas _ _,
            ne := fun i => ⟨c i, mem_of_mem_nhds (hQ i).1⟩,
            sub := fun i => (hQ i).2.2.1, cpt := fun i => (hQ i).2.1,
            cov := fun x => Set.mem_iUnion.1 (hcov ▸ Set.mem_univ x), lf := hlf,
            res := fun i j x hi hj => ?_ }⟩
  obtain ⟨a, ha⟩ := hG i j x hi hj
  refine ⟨a, fun v hv => ha v fun g hg => (hv g ?_).1⟩
  exact Finset.mem_biUnion.2 ⟨j, (hJ i).mem_toFinset.2 ⟨x, hj, hi⟩, hg⟩

namespace Sys

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M] (S : Sys n M)

/-! ### The poset of cells -/

def setoid : Setoid M where
  r x y := S.le x y ∧ S.le y x
  iseqv := ⟨fun x => ⟨S.le_refl x, S.le_refl x⟩, fun h => ⟨h.2, h.1⟩,
    fun h h' => ⟨S.le_trans h.1 h'.1, S.le_trans h'.2 h.2⟩⟩

/-- Open cells. -/
def Cell : Type u := Quotient S.setoid

/-- The open cell containing a point. -/
def cell (x : M) : S.Cell := Quotient.mk S.setoid x

/-- A chosen point of each cell. -/
noncomputable def p (c : S.Cell) : M := Quotient.out c

lemma cell_p (c : S.Cell) : S.cell (S.p c) = c := Quotient.out_eq c

instance instPO : PartialOrder S.Cell where
  le := Quotient.lift₂ S.le fun _ _ _ _ h h' => propext
    ⟨fun k => S.le_trans (S.le_trans h.2 k) h'.1, fun k => S.le_trans (S.le_trans h.1 k) h'.2⟩
  le_refl := by rintro ⟨x⟩; exact S.le_refl x
  le_trans := by rintro ⟨x⟩ ⟨y⟩ ⟨z⟩ h h'; exact S.le_trans h h'
  le_antisymm := by rintro ⟨x⟩ ⟨y⟩ h h'; exact Quotient.sound ⟨h, h'⟩

lemma cell_le {x y : M} : S.cell x ≤ S.cell y ↔ S.le x y := Iff.rfl

lemma p_le {c d : S.Cell} : S.le (S.p c) (S.p d) ↔ c ≤ d := by
  rw [← S.cell_le, S.cell_p, S.cell_p]

lemma le_p {x : M} {d : S.Cell} : S.le x (S.p d) ↔ S.cell x ≤ d := by
  rw [← S.cell_le, S.cell_p]

lemma p_le' {x : M} {d : S.Cell} : S.le (S.p d) x ↔ d ≤ S.cell x := by
  rw [← S.cell_le, S.cell_p]

lemma finite_cells (i : S.ι) : {c : S.Cell | S.p c ∈ S.Q i}.Finite := by
  classical
  have hJ : {j | (S.Q j ∩ S.Q i).Nonempty}.Finite := S.lf.finite_nonempty_inter_compact (S.cpt i)
  have : Finite {j | (S.Q j ∩ S.Q i).Nonempty} := hJ
  let Φ : S.Cell → ((j : {j | (S.Q j ∩ S.Q i).Nonempty}) → Prop × (S.H j.1 → Prop × Prop)) :=
    fun c j => (S.p c ∈ S.Q j.1, fun f => (0 ≤ f.1 (S.φ j.1 (S.p c)), f.1 (S.φ j.1 (S.p c)) ≤ 0))
  refine Set.Finite.of_finite_image (f := Φ) (Set.toFinite _) ?_
  have key : ∀ c d : S.Cell, S.p c ∈ S.Q i → S.p d ∈ S.Q i → Φ c = Φ d → c ≤ d := by
    intro c d hc hd h
    rw [← S.p_le]
    intro j hj
    have hj' := congrFun h ⟨j, ⟨S.p d, hj, hd⟩⟩
    have h1 : (S.p c ∈ S.Q j) = (S.p d ∈ S.Q j) := congrArg Prod.fst hj'
    refine ⟨h1 ▸ hj, fun f hf => ?_⟩
    have h2 := congrFun (congrArg Prod.snd hj') ⟨f, hf⟩
    have h3 : (0 ≤ f (S.φ j (S.p c))) = (0 ≤ f (S.φ j (S.p d))) := congrArg Prod.fst h2
    have h4 : (f (S.φ j (S.p c)) ≤ 0) = (f (S.φ j (S.p d)) ≤ 0) := congrArg Prod.snd h2
    exact ⟨h3.mpr, h4.mpr⟩
  exact fun c hc d hd h => le_antisymm (key c d hc hd h) (key d c hd hc h.symm)

lemma countable_cell [SigmaCompactSpace M] : Countable S.Cell := by
  have h1 : Countable S.ι := Set.countable_univ_iff.1 (S.lf.countable_univ S.ne)
  rw [← Set.countable_univ_iff]
  refine (Set.countable_iUnion fun i => (S.finite_cells i).countable).mono fun c _ => ?_
  obtain ⟨i, hi⟩ := S.cov (S.p c)
  exact Set.mem_iUnion.2 ⟨i, hi⟩

lemma finite_comparable (c : S.Cell) : {d : S.Cell | c ≤ d ∨ d ≤ c}.Finite := by
  refine ((S.lf.point_finite (S.p c)).biUnion fun i _ => S.finite_cells i).subset ?_
  rintro d (hd | hd)
  · obtain ⟨i, hi⟩ := S.cov (S.p d)
    exact Set.mem_biUnion (x := i) (S.p_le.2 hd i hi).1 hi
  · obtain ⟨i, hi⟩ := S.cov (S.p c)
    exact Set.mem_biUnion (x := i) hi (S.p_le.2 hd i hi).1

lemma wf_cell : WellFounded (fun c d : S.Cell => c < d) := by
  refine Subrelation.wf (r := InvImage (· < ·) fun c : S.Cell => (Set.Iic c).ncard) ?_
    (InvImage.wf _ wellFounded_lt)
  intro c d h
  refine Set.ncard_lt_ncard ⟨Set.Iic_subset_Iic.2 h.le, fun h' => ?_⟩
    ((S.finite_comparable d).subset fun e he => Or.inr he)
  exact lt_irrefl _ (h.trans_le (h' (Set.mem_Iic.2 le_rfl)))

/-! ### Two-point combinations and the exit point of a ray -/

lemma comb2 {x y₁ y₂ : M} {c : ℝ} (h1 : S.le y₁ x) (h2 : S.le y₂ x) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∃ z, S.le z x ∧ ∀ i, x ∈ S.Q i → S.φ i z = c • S.φ i y₁ + (1 - c) • S.φ i y₂ := by
  obtain ⟨z, hz, h⟩ := S.comb x Finset.univ ![c, 1 - c] ![y₁, y₂]
    (by intro k _; fin_cases k <;> simp [hc0, hc1]) (by simp [Fin.sum_univ_two])
    (by intro k _; fin_cases k <;> simp [h1, h2])
  exact ⟨z, hz, fun i hi => by simpa [Fin.sum_univ_two] using h i hi⟩

lemma strict2 {x y₁ y₂ z : M} {c : ℝ} (h1 : S.le y₁ x) (h2 : S.le y₂ x) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (h1' : S.le x y₁) {i : S.ι} (hi : x ∈ S.Q i) (hz : z ∈ S.Q i)
    (h : S.φ i z = c • S.φ i y₁ + (1 - c) • S.φ i y₂) : S.le x z := by
  obtain ⟨z', hz', h'⟩ := S.comb2 h1 h2 hc0.le hc1
  obtain rfl : z' = z := S.inj (hz' i hi).1 hz ((h' i hi).trans h.symm)
  exact S.comb_strict (s := Finset.univ) (w := ![c, 1 - c]) (y := ![y₁, y₂])
    (by intro k _; fin_cases k <;> simp [hc0.le, hc1]) (by simp [Fin.sum_univ_two])
    (by intro k _; fin_cases k <;> simp [h1, h2]) hz'
    (fun i hi => by simpa [Fin.sum_univ_two] using h' i hi) (Finset.mem_univ 0) (by simpa) (by simpa)

lemma isClosed_wk (f : Model n →ᵃ[ℝ] ℝ) (b : ℝ) : IsClosed {v | Wk (f v) b} := by
  have hf : Continuous f := f.continuous_of_finiteDimensional
  have : {v | Wk (f v) b} = {v | 0 ≤ b → 0 ≤ f v} ∩ {v | b ≤ 0 → f v ≤ 0} := rfl
  rw [this]
  refine IsClosed.inter ?_ ?_
  · by_cases h : 0 ≤ b
    · simpa [h] using isClosed_le continuous_const hf
    · simp [h]
  · by_cases h : b ≤ 0
    · simpa [h] using isClosed_le hf continuous_const
    · simp [h]

lemma compact_cell {i : S.ι} {x : M} (hi : x ∈ S.Q i) :
    IsCompact {v | ∃ y, S.le y x ∧ S.φ i y = v} := by
  have hc : IsCompact (S.φ i '' S.Q i) :=
    (S.cpt i).image_of_continuousOn ((S.φ i).continuousOn.mono (S.sub i))
  refine hc.of_isClosed_subset ?_ ?_
  · obtain ⟨a, -, ha⟩ := S.closed_cell_iff hi
    have : {v | ∃ y, S.le y x ∧ S.φ i y = v} =
        (⋂ f ∈ S.H i, {v | Wk (f v) (f (S.φ i x))}) ∩
        ⋂ j, ⋂ (_ : x ∈ S.Q j), ⋂ f ∈ S.H j, {v | Wk ((f.comp (a j)) v) (f (S.φ j x))} := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ha v
    rw [this]
    refine IsClosed.inter (isClosed_biInter fun f _ => isClosed_wk f _) ?_
    exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_biInter fun f _ =>
      isClosed_wk _ _
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, (hy i hi).1, rfl⟩

/-- Along a line that keeps its sign up to time `t > 0`, the sign is kept a little longer. -/
lemma wk_eventually (q₀ q₁ t : ℝ) (ht : 0 < t) (h1 : Wk (q₀ + t * q₁) q₀) (h2 : Wk q₀ (q₀ + t * q₁)) :
    ∀ᶠ s in 𝓝 t, Wk (q₀ + s * q₁) q₀ := by
  have hcont : Continuous fun s : ℝ => q₀ + s * q₁ := by fun_prop
  rcases lt_trichotomy q₀ 0 with h | h | h
  · have : q₀ + t * q₁ < 0 := by
      by_contra hc
      exact absurd (h2.1 (not_lt.1 hc)) (not_le.2 h)
    filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const this] with s hs
    exact ⟨fun hh => absurd hh (not_le.2 h), fun _ => hs.le⟩
  · subst h
    have h3 : t * q₁ = 0 := by
      have a1 := h1.1 le_rfl
      have a2 := h1.2 le_rfl
      linarith
    have : q₁ = 0 := (mul_eq_zero.1 h3).resolve_left ht.ne'
    subst this
    exact Filter.Eventually.of_forall fun s => by simp [Wk]
  · have : 0 < q₀ + t * q₁ := by
      by_contra hc
      exact absurd (h2.2 (not_lt.1 hc)) (not_le.2 h)
    filter_upwards [continuousAt_const.eventually_lt hcont.continuousAt this] with s hs
    exact ⟨fun _ => hs.le, fun hh => absurd hh (not_le.2 h)⟩

lemma aff_line (f : Model n →ᵃ[ℝ] ℝ) (v w : Model n) (s : ℝ) :
    f (v + s • (w - v)) = f v + s * (f w - f v) := by
  have : v + s • (w - v) = AffineMap.lineMap v w s := by
    simp [AffineMap.lineMap_apply, add_comm]
  rw [this, AffineMap.apply_lineMap]
  simp [AffineMap.lineMap_apply, add_comm]

/-- Every point of a closed cell other than `x` is on a segment from `x` to a smaller cell. -/
lemma ray {x y : M} (hy : S.le y x) (hne : y ≠ x) :
    ∃ z, S.le z x ∧ ¬ S.le x z ∧ ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ i, x ∈ S.Q i → S.φ i y = c • S.φ i x + (1 - c) • S.φ i z := by
  classical
  obtain ⟨i, hi⟩ := S.cov x
  set P := {v | ∃ y, S.le y x ∧ S.φ i y = v} with hPdef
  have hP : IsCompact P := S.compact_cell hi
  set X := S.φ i x with hX
  set Y := S.φ i y with hY
  have hu : Y - X ≠ 0 := fun h => hne (S.inj (hy i hi).1 hi (sub_eq_zero.1 h))
  have hgc : Continuous fun t : ℝ => X + t • (Y - X) := by fun_prop
  obtain ⟨R, hR⟩ := hP.isBounded.subset_closedBall X
  have hT : IsCompact {t : ℝ | 1 ≤ t ∧ X + t • (Y - X) ∈ P} := by
    refine (isCompact_Icc (a := (1:ℝ)) (b := R / ‖Y - X‖)).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_id).inter (hP.isClosed.preimage hgc)
    · rintro t ⟨ht, htP⟩
      refine ⟨ht, ?_⟩
      have := hR htP
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by linarith)] at this
      rwa [le_div_iff₀ (norm_pos_iff.2 hu)]
  have hT1 : (1:ℝ) ∈ {t : ℝ | 1 ≤ t ∧ X + t • (Y - X) ∈ P} :=
    ⟨le_rfl, y, hy, by simp [hY]⟩
  obtain ⟨t, ⟨ht1, htP⟩, htmax⟩ := hT.exists_isMaxOn ⟨1, hT1⟩ continuousOn_id
  obtain ⟨z, hz, hzt⟩ := htP
  have ht0 : 0 < t := by linarith
  have hxz : ¬ S.le x z := by
    intro hxz
    obtain ⟨a, ha1, ha2⟩ := S.closed_cell_iff hi
    have hx := S.le_refl x
    have E1 : ∀ᶠ s in 𝓝 t, ∀ f ∈ S.H i, Wk (f (X + s • (Y - X))) (f X) := by
      rw [Filter.eventually_all_finset]
      intro f hf
      simp_rw [aff_line]
      have h1 := (hz i hi).2 f hf
      have h2 := (hxz i (hz i hi).1).2 f hf
      rw [hzt, aff_line] at h1 h2
      exact wk_eventually _ _ t ht0 h1 h2
    have E2 : ∀ᶠ s in 𝓝 t, ∀ j ∈ {j | x ∈ S.Q j}, ∀ f ∈ S.H j,
        Wk (f (a j (X + s • (Y - X)))) (f (S.φ j x)) := by
      rw [Filter.eventually_all_finite (S.lf.point_finite x)]
      intro j hj
      rw [Filter.eventually_all_finset]
      intro f hf
      have h1 := (hz j hj).2 f hf
      have h2 := (hxz j (hz j hj).1).2 f hf
      rw [ha1 j hj z hz, ha1 j hj x hx, hzt] at h1 h2
      rw [ha1 j hj x hx]
      have hl := fun s => aff_line (f.comp (a j)) X Y s
      simp only [AffineMap.comp_apply] at hl
      simp_rw [hl]
      rw [hl] at h1 h2
      exact wk_eventually _ _ t ht0 h1 h2
    obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := (((E1.and E2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi t ∈ 𝓝[>] t)).exists
    have hs' : t < s := hs
    have : s ≤ t := htmax ⟨by linarith, (ha2 _).2 ⟨hs1, hs2⟩⟩
    linarith
  refine ⟨z, hz, hxz, 1 - t⁻¹, ?_, ?_, ?_⟩
  · have := inv_le_one_of_one_le₀ ht1
    linarith
  · have := inv_pos.2 ht0
    linarith
  · obtain ⟨y', hy', h⟩ := S.comb2 (c := 1 - t⁻¹) (S.le_refl x) hz
      (by have := inv_le_one_of_one_le₀ ht1; linarith) (by have := inv_pos.2 ht0; linarith)
    have : y' = y := by
      refine S.inj (hy' i hi).1 (hy i hi).1 ?_
      rw [h i hi, hzt, ← hX, ← hY]
      have e : (1 - (1 - t⁻¹)) = t⁻¹ := by ring
      rw [e, smul_add, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul, sub_smul, one_smul]
      abel
    exact this ▸ h

end Sys

/-! ### The order complex of a countable poset, on coordinate vectors -/

section OrderComplex

variable {C : Type u} (num : C → ℕ)

/-- The vertex of an element. -/
noncomputable def V (c : C) : ℕ → ℝ := Pi.single (num c) 1

variable {num} (hn : Function.Injective num)
include hn

lemma V_apply [DecidableEq C] (c d : C) : V num c (num d) = if d = c then 1 else 0 := by
  unfold V
  by_cases h : d = c
  · subst h; simp
  · rw [if_neg h, Pi.single_eq_of_ne (fun h' => h (hn h'))]

lemma V_inj : Function.Injective (V num) := by
  classical
  intro c d h
  have := congrFun h (num c)
  rw [V_apply hn, V_apply hn, if_pos rfl] at this
  by_contra hne
  rw [if_neg hne] at this
  exact one_ne_zero this

lemma sum_V_apply [DecidableEq C] (T : Finset C) (a : C → ℝ) (d : C) :
    (∑ c ∈ T, a c • V num c) (num d) = if d ∈ T then a d else 0 := by
  simp [Finset.sum_apply, V_apply hn]

lemma mem_hull [DecidableEq (ℕ → ℝ)] (T : Finset C) (x : ℕ → ℝ) :
    x ∈ convexHull ℝ ((T.image (V num) : Finset (ℕ → ℝ)) : Set (ℕ → ℝ)) ↔
      (∀ c ∈ T, 0 ≤ x (num c)) ∧ ∑ c ∈ T, x (num c) = 1 ∧ x = ∑ c ∈ T, x (num c) • V num c := by
  classical
  constructor
  · intro hx
    obtain ⟨w, hw, h1, h2⟩ := Finset.mem_convexHull'.1 hx
    rw [Finset.sum_image fun _ _ _ _ h => V_inj hn h] at h1 h2
    have key : ∀ c ∈ T, x (num c) = w (V num c) := fun c hc => by
      rw [← h2, sum_V_apply hn T (fun c => w (V num c)), if_pos hc]
    refine ⟨fun c hc => ?_, ?_, ?_⟩
    · rw [key c hc]; exact hw _ (Finset.mem_image_of_mem _ hc)
    · rw [Finset.sum_congr rfl key]; exact h1
    · rw [Finset.sum_congr rfl fun c hc => by rw [key c hc]]; exact h2.symm
  · rintro ⟨h0, h1, h2⟩
    rw [h2]
    exact (convex_convexHull ℝ _).sum_mem h0 h1 fun c hc =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hc))

lemma hull_zero [DecidableEq (ℕ → ℝ)] {T : Finset C} {x : ℕ → ℝ}
    (hx : x ∈ convexHull ℝ ((T.image (V num) : Finset (ℕ → ℝ)) : Set (ℕ → ℝ))) {d : C}
    (hd : x (num d) ≠ 0) : d ∈ T := by
  classical
  by_contra h
  apply hd
  rw [((mem_hull hn T x).1 hx).2.2, sum_V_apply hn, if_neg h]

lemma hull_shrink [DecidableEq (ℕ → ℝ)] {T T' : Finset C} {x : ℕ → ℝ} (hT : T' ⊆ T)
    (hx : x ∈ convexHull ℝ ((T.image (V num) : Finset (ℕ → ℝ)) : Set (ℕ → ℝ)))
    (h : ∀ d ∈ T, x (num d) ≠ 0 → d ∈ T') :
    x ∈ convexHull ℝ ((T'.image (V num) : Finset (ℕ → ℝ)) : Set (ℕ → ℝ)) := by
  obtain ⟨h0, h1, h2⟩ := (mem_hull hn T x).1 hx
  have hz : ∀ d ∈ T, d ∉ T' → x (num d) = 0 := fun d hd hd' => by
    by_contra hc; exact hd' (h d hd hc)
  refine (mem_hull hn T' x).2 ⟨fun c hc => h0 c (hT hc), ?_, ?_⟩
  · rw [Finset.sum_subset hT hz]; exact h1
  · rw [Finset.sum_subset hT fun d hd hd' => by rw [hz d hd hd', zero_smul]]; exact h2

/-- Chains of a poset as a simplicial complex. -/
noncomputable def orderComplex [PartialOrder C] : Geometry.SimplicialComplex ℝ (ℕ → ℝ) := by
  classical
  exact
  { faces := {s | ∃ T : Finset C, T.Nonempty ∧ IsChain (· ≤ ·) (T : Set C) ∧ s = T.image (V num)}
    isRelLowerSet_faces := by
      rintro _ ⟨T, hT, hc, rfl⟩
      refine ⟨hT.image _, fun s hs hne => ?_⟩
      obtain ⟨T', hT', rfl⟩ := Finset.subset_image_iff.1 hs
      exact ⟨T', Finset.image_nonempty.1 hne, hc.mono hT', rfl⟩
    indep := by
      rintro _ ⟨T, hT, hc, rfl⟩
      have h1 : LinearIndependent ℝ (V num) :=
        (Pi.linearIndependent_single_one ℕ ℝ).comp num hn
      refine h1.affineIndependent.range.mono ?_
      intro x hx
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact ⟨c, rfl⟩
    inter_subset_convexHull := by
      rintro _ _ ⟨T, hT, hc, rfl⟩ ⟨T', hT', hc', rfl⟩ x ⟨hx, hx'⟩
      have := hull_shrink hn (T' := T ∩ T') Finset.inter_subset_left hx
        fun d hd h => Finset.mem_inter.2 ⟨hd, hull_zero hn hx' h⟩
      refine convexHull_mono ?_ this
      rw [← Finset.coe_inter]
      exact Finset.coe_subset.2 (Finset.image_inter_subset _ _ _) }

lemma mem_faces [DecidableEq (ℕ → ℝ)] [PartialOrder C] {s : Finset (ℕ → ℝ)} :
    s ∈ (orderComplex hn).faces ↔
      ∃ T : Finset C, T.Nonempty ∧ IsChain (· ≤ ·) (T : Set C) ∧ s = T.image (V num) := by
  have : (Classical.decEq _ : DecidableEq (ℕ → ℝ)) = ‹_› := Subsingleton.elim _ _
  subst this
  unfold orderComplex
  constructor
  · rintro ⟨T, h1, h2, h3⟩; exact ⟨T, h1, h2, by convert h3⟩
  · rintro ⟨T, h1, h2, h3⟩; exact ⟨T, h1, h2, by convert h3⟩

lemma mem_space [DecidableEq (ℕ → ℝ)] [PartialOrder C] {x : ℕ → ℝ} :
    x ∈ (orderComplex hn).space ↔ ∃ T : Finset C, T.Nonempty ∧ IsChain (· ≤ ·) (T : Set C) ∧
      x ∈ convexHull ℝ ((T.image (V num) : Finset (ℕ → ℝ)) : Set (ℕ → ℝ)) := by
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨T, h1, h2, rfl⟩ := (mem_faces hn).1 hs
    exact ⟨T, h1, h2, hx⟩
  · rintro ⟨T, h1, h2, hx⟩
    exact ⟨_, (mem_faces hn).2 ⟨T, h1, h2, rfl⟩, hx⟩

end OrderComplex

section Hull

variable {C : Type u} {num : C → ℕ} (hn : Function.Injective num)

variable (num) in
/-- The simplex spanned by finitely many vertices. -/
def Hull (T : Finset C) : Set (ℕ → ℝ) := convexHull ℝ (V num '' (T : Set C))

include hn

lemma Hull_iff (T : Finset C) (x : ℕ → ℝ) : x ∈ Hull num T ↔
    (∀ c ∈ T, 0 ≤ x (num c)) ∧ ∑ c ∈ T, x (num c) = 1 ∧ x = ∑ c ∈ T, x (num c) • V num c := by
  classical
  rw [Hull, ← Finset.coe_image]
  exact mem_hull hn T x

lemma Hull_zero {T : Finset C} {x : ℕ → ℝ} (hx : x ∈ Hull num T) {d : C} (hd : x (num d) ≠ 0) :
    d ∈ T := by
  classical
  rw [Hull, ← Finset.coe_image] at hx
  exact hull_zero hn hx hd

lemma Hull_shrink {T T' : Finset C} {x : ℕ → ℝ} (hT : T' ⊆ T) (hx : x ∈ Hull num T)
    (h : ∀ d ∈ T, x (num d) ≠ 0 → d ∈ T') : x ∈ Hull num T' := by
  classical
  rw [Hull, ← Finset.coe_image] at hx ⊢
  exact hull_shrink hn hT hx h

end Hull

/-- Points of the order complex. -/
def InK {C : Type u} [PartialOrder C] (num : C → ℕ) (x : ℕ → ℝ) : Prop :=
  ∃ T : Finset C, T.Nonempty ∧ IsChain (· ≤ ·) (T : Set C) ∧ x ∈ Hull num T

lemma mem_space_iff_InK {C : Type u} [PartialOrder C] {num : C → ℕ} (hn : Function.Injective num)
    {x : ℕ → ℝ} : x ∈ (orderComplex hn).space ↔ InK num x := by
  classical
  rw [mem_space hn]
  simp only [InK, Hull, Finset.coe_image]

namespace Sys

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M] (S : Sys n M)

/-! ### The map from the order complex of the cells to the manifold -/

/-- The weighted sum of the vertices in one chart. -/
noncomputable def Sm (num : S.Cell → ℕ) (i : S.ι) (x : ℕ → ℝ) : Model n :=
  ∑ᶠ c : S.Cell, x (num c) • S.φ i (S.p c)

lemma Sm_eq {num : S.Cell → ℕ} (i : S.ι) {x : ℕ → ℝ} (T : Finset S.Cell)
    (h : ∀ c, x (num c) ≠ 0 → c ∈ T) : S.Sm num i x = ∑ c ∈ T, x (num c) • S.φ i (S.p c) := by
  refine finsum_eq_sum_of_support_subset _ fun c hc => h c fun h0 => hc ?_
  simp [h0]

/-- `y` is the point with weights `x`. -/
def Img (num : S.Cell → ℕ) (x : ℕ → ℝ) (y : M) : Prop :=
  x (num (S.cell y)) ≠ 0 ∧ (∀ c, x (num c) ≠ 0 → c ≤ S.cell y) ∧
    ∀ i, y ∈ S.Q i → S.φ i y = S.Sm num i x

variable {num : S.Cell → ℕ} (hn : Function.Injective num)
include hn

lemma exists_img {x : ℕ → ℝ} (hx : InK num x) : ∃ y, S.Img num x y := by
  classical
  obtain ⟨T, -, hc, hx⟩ := hx
  set T0 := T.filter (fun c => x (num c) ≠ 0) with hT0
  have hx0 : x ∈ Hull num T0 := Hull_shrink hn (Finset.filter_subset _ _) hx
    fun d hd h => Finset.mem_filter.2 ⟨hd, h⟩
  have hsupp : ∀ c, x (num c) ≠ 0 → c ∈ T0 := fun c h => Hull_zero hn hx0 h
  obtain ⟨h0, h1, h2⟩ := (Hull_iff hn T0 x).1 hx0
  have hne : T0.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at h1
    simp at h1
  obtain ⟨d, hd⟩ := T0.exists_maximal hne
  have hdT : d ∈ T0 := hd.1
  have hle : ∀ c ∈ T0, c ≤ d := fun c hcT => by
    rcases hc.total (Finset.mem_filter.1 hcT).1 (Finset.mem_filter.1 hdT).1 with h | h
    · exact h
    · exact hd.2 hcT h
  obtain ⟨y, hy, hyv⟩ := S.comb (S.p d) T0 (fun c => x (num c)) S.p h0 h1
    fun c hcT => S.p_le.2 (hle c hcT)
  have hs : S.le (S.p d) y := S.comb_strict h0 h1 (fun c hcT => S.p_le.2 (hle c hcT)) hy hyv hdT
    (lt_of_le_of_ne (h0 d hdT) (Finset.mem_filter.1 hdT).2.symm) (S.le_refl _)
  have hcell : S.cell y = d := le_antisymm (S.le_p.1 hy) (S.p_le'.1 hs)
  refine ⟨y, ?_, ?_, fun i hi => ?_⟩
  · rw [hcell]; exact (Finset.mem_filter.1 hdT).2
  · rw [hcell]; exact fun c h => hle c (hsupp c h)
  · rw [hyv i (hs i hi).1, S.Sm_eq i T0 hsupp]

omit hn in
lemma img_unique {x : ℕ → ℝ} {y y' : M} (h : S.Img num x y) (h' : S.Img num x y') : y = y' := by
  have e : S.cell y' ≤ S.cell y := h.2.1 _ h'.1
  obtain ⟨i, hi⟩ := S.cov y
  have hi' := (S.cell_le.1 e i hi).1
  exact S.inj hi hi' ((h.2.2 i hi).trans (h'.2.2 i hi').symm)

lemma Sm_comb (i : S.ι) (T : Finset S.Cell) {D : S.Cell} (hD : D ∈ T) {x₁ : ℕ → ℝ} (c : ℝ)
    (h1 : ∀ e, x₁ (num e) ≠ 0 → e ∈ T) :
    S.Sm num i (c • V num D + (1 - c) • x₁) = c • S.φ i (S.p D) + (1 - c) • S.Sm num i x₁ := by
  classical
  have hv : ∀ e, (c • V num D + (1 - c) • x₁) (num e) =
      (if e = D then c else 0) + (1 - c) * x₁ (num e) := fun e => by
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, V_apply hn]
    split_ifs <;> simp
  rw [S.Sm_eq i T h1, S.Sm_eq i T]
  · simp_rw [hv, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, mul_smul,
      ← Finset.smul_sum]
    rw [Finset.sum_ite_eq' T D, if_pos hD]
  · intro e he
    by_cases h : e = D
    · exact h ▸ hD
    · refine h1 e fun h0 => he ?_
      rw [hv, if_neg h, h0]; simp

/-- Removing the top vertex. -/
lemma dec {x : ℕ → ℝ} {y : M} (hx : InK num x) (h : S.Img num x y) :
    (x = V num (S.cell y) ∧ y = S.p (S.cell y)) ∨
    ∃ (c : ℝ) (y₁ : M) (x₁ : ℕ → ℝ), 0 < c ∧ c < 1 ∧ InK num x₁ ∧ S.Img num x₁ y₁ ∧
      S.cell y₁ < S.cell y ∧ x = c • V num (S.cell y) + (1 - c) • x₁ ∧
      ∀ i, y ∈ S.Q i → S.φ i y = c • S.φ i (S.p (S.cell y)) + (1 - c) • S.φ i y₁ := by
  classical
  obtain ⟨T, -, hc, hx⟩ := hx
  set D := S.cell y with hD
  set T0 := T.filter (fun c => x (num c) ≠ 0) with hT0
  have hx0 : x ∈ Hull num T0 := Hull_shrink hn (Finset.filter_subset _ _) hx
    fun d hd h => Finset.mem_filter.2 ⟨hd, h⟩
  have hsupp : ∀ c, x (num c) ≠ 0 → c ∈ T0 := fun c h => Hull_zero hn hx0 h
  obtain ⟨h0, h1, h2⟩ := (Hull_iff hn T0 x).1 hx0
  have hDT : D ∈ T0 := hsupp D h.1
  have hpos : ∀ c ∈ T0, 0 < x (num c) := fun c hcT =>
    lt_of_le_of_ne (h0 c hcT) (Finset.mem_filter.1 hcT).2.symm
  rw [← Finset.add_sum_erase T0 _ hDT] at h1 h2
  by_cases hT1 : (T0.erase D).Nonempty
  · right
    set s := ∑ c ∈ T0.erase D, x (num c) with hs
    have hs0 : 0 < s := Finset.sum_pos (fun c hcT => hpos c (Finset.mem_of_mem_erase hcT)) hT1
    have hs1 : 1 - x (num D) = s := by linarith
    set x₁ : ℕ → ℝ := ∑ c ∈ T0.erase D, (s⁻¹ * x (num c)) • V num c with hx₁
    have hx₁H : x₁ ∈ Hull num (T0.erase D) := by
      refine (convex_convexHull ℝ _).sum_mem (fun c hcT => ?_) ?_ fun c hcT =>
        subset_convexHull ℝ _ ⟨c, hcT, rfl⟩
      · exact mul_nonneg (inv_nonneg.2 hs0.le) (h0 c (Finset.mem_of_mem_erase hcT))
      · rw [← Finset.mul_sum, ← hs, inv_mul_cancel₀ hs0.ne']
    have hK : InK num x₁ := ⟨_, hT1, hc.mono fun c hcT =>
      (Finset.mem_filter.1 (Finset.mem_of_mem_erase (Finset.mem_coe.1 hcT))).1, hx₁H⟩
    obtain ⟨y₁, hy₁⟩ := S.exists_img hn hK
    have hy₁T := Hull_zero hn hx₁H hy₁.1
    have hlt : S.cell y₁ < D := lt_of_le_of_ne
      (h.2.1 _ (Finset.mem_filter.1 (Finset.mem_of_mem_erase hy₁T)).2) (Finset.ne_of_mem_erase hy₁T)
    have hxe : x = x (num D) • V num D + (1 - x (num D)) • x₁ := by
      conv_lhs => rw [h2]
      rw [hs1, hx₁, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [smul_smul, mul_inv_cancel_left₀ hs0.ne']
    refine ⟨x (num D), y₁, x₁, hpos D hDT, by linarith, hK, hy₁, hlt, hxe, fun i hi => ?_⟩
    rw [h.2.2 i hi, hy₁.2.2 i (S.cell_le.1 hlt.le i hi).1]
    conv_lhs => rw [hxe]
    exact S.Sm_comb hn i T0 hDT _ fun e he => Finset.mem_of_mem_erase (Hull_zero hn hx₁H he)
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at hT1
    rw [hT1, Finset.sum_empty, add_zero] at h1 h2
    rw [h1, one_smul] at h2
    refine ⟨h2, ?_⟩
    obtain ⟨i, hi⟩ := S.cov y
    refine S.inj hi ((S.p_le'.2 le_rfl) i hi).1 ?_
    rw [h.2.2 i hi, S.Sm_eq i {D}, Finset.sum_singleton, h1, one_smul]
    intro c hcx
    rw [Finset.mem_singleton]
    by_contra hcD
    exact (Finset.notMem_empty c) (hT1 ▸ Finset.mem_erase.2 ⟨hcD, hsupp c hcx⟩)

omit hn in
lemma ratio {D : S.Cell} {y y' : M} {c c' : ℝ} (hy : S.cell y < D) (hy' : S.cell y' < D)
    (hc : c < c') (hc' : c' < 1) {i : S.ι} (hi : S.p D ∈ S.Q i)
    (h : c • S.φ i (S.p D) + (1 - c) • S.φ i y = c' • S.φ i (S.p D) + (1 - c') • S.φ i y') :
    False := by
  have h1 : 0 < 1 - c := by linarith
  have h2 : (1 - c) • S.φ i y = (c' - c) • S.φ i (S.p D) + (1 - c') • S.φ i y' := by
    linear_combination (norm := module) h
  have h3 : S.φ i y = ((c' - c) / (1 - c)) • S.φ i (S.p D) +
      (1 - (c' - c) / (1 - c)) • S.φ i y' := by
    have e : 1 - (c' - c) / (1 - c) = (1 - c)⁻¹ * (1 - c') := by field_simp; ring
    rw [e, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, ← h2, smul_smul,
      inv_mul_cancel₀ h1.ne', one_smul]
  have hle := S.le_p.2 hy.le
  have := S.strict2 (S.le_refl _) (S.le_p.2 hy'.le) (div_pos (by linarith) h1)
    ((div_le_one h1).2 (by linarith)) (S.le_refl _) hi (hle i hi).1 h3
  exact lt_irrefl _ (hy.trans_le (S.p_le'.1 this))

lemma img_inj : ∀ (y : M) (x x' : ℕ → ℝ), InK num x → InK num x' → S.Img num x y →
    S.Img num x' y → x = x' := by
  intro y
  induction hD : S.cell y using S.wf_cell.induction generalizing y with
  | _ D ih =>
  subst hD
  intro x x' hx hx' h h'
  obtain ⟨i, hi⟩ := S.cov y
  have hpi : S.p (S.cell y) ∈ S.Q i := (S.p_le'.2 le_rfl i hi).1
  have aux : ∀ (c : ℝ) (y₁ : M), c < 1 → S.cell y₁ < S.cell y → y = S.p (S.cell y) →
      S.φ i y = c • S.φ i (S.p (S.cell y)) + (1 - c) • S.φ i y₁ → False := by
    intro c y₁ hc hlt he hv
    have hc' : 1 - c ≠ 0 := by linarith
    have h1 : (1 - c) • S.φ i y₁ = (1 - c) • S.φ i (S.p (S.cell y)) := by
      rw [← he] at hv ⊢
      linear_combination (norm := module) (-1 : ℝ) • hv
    have h2 := smul_right_injective _ hc' h1
    have h3 := S.inj ((S.cell_le.1 hlt.le i hi).1) hpi h2
    rw [h3, S.cell_p] at hlt
    exact lt_irrefl _ hlt
  rcases S.dec hn hx h with ⟨e, he⟩ | ⟨c, y₁, x₁, hc0, hc1, hK, hI, hlt, hxe, hv⟩ <;>
    rcases S.dec hn hx' h' with ⟨e', he'⟩ | ⟨c', y₁', x₁', hc0', hc1', hK', hI', hlt', hxe', hv'⟩
  · rw [e, e']
  · exact (aux c' y₁' hc1' hlt' he (hv' i hi)).elim
  · exact (aux c y₁ hc1 hlt he' (hv i hi)).elim
  · have hh := (hv i hi).symm.trans (hv' i hi)
    have hcc : c = c' := by
      rcases lt_trichotomy c c' with hl | hl | hl
      · exact (S.ratio hlt hlt' hl hc1' hpi hh).elim
      · exact hl
      · exact (S.ratio hlt' hlt hl hc1 hpi hh.symm).elim
    subst hcc
    have h2 := smul_right_injective _ (by linarith : (1 - c) ≠ 0) (add_left_cancel hh)
    have h3 := S.inj ((S.cell_le.1 hlt.le i hi).1) ((S.cell_le.1 hlt'.le i hi).1) h2
    subst h3
    rw [hxe, hxe', ih _ hlt y₁ rfl x₁ x₁' hK hK' hI hI']

lemma img_surj : ∀ y : M, ∃ x, InK num x ∧ S.Img num x y := by
  classical
  intro y
  induction hD : S.cell y using S.wf_cell.induction generalizing y with
  | _ D ih =>
  subst hD
  have hyp : S.le y (S.p (S.cell y)) := S.le_p.2 le_rfl
  have hpy : S.le (S.p (S.cell y)) y := S.p_le'.2 le_rfl
  by_cases hy : y = S.p (S.cell y)
  · refine ⟨V num (S.cell y), ⟨{S.cell y}, by simp, by simp, ?_⟩, ?_, ?_, ?_⟩
    · exact subset_convexHull ℝ _ ⟨_, by simp, rfl⟩
    · rw [V_apply hn, if_pos rfl]; exact one_ne_zero
    · intro c hc
      rw [V_apply hn] at hc
      by_cases h : c = S.cell y
      · exact h.le
      · rw [if_neg h] at hc; exact absurd rfl hc
    · intro i hi
      rw [S.Sm_eq i {S.cell y}, Finset.sum_singleton, V_apply hn, if_pos rfl, one_smul, ← hy]
      intro c hc
      rw [V_apply hn] at hc
      by_contra h
      rw [Finset.mem_singleton] at h
      rw [if_neg h] at hc; exact absurd rfl hc
  · obtain ⟨z, hz, hzn, c, hc0, hc1, hv⟩ := S.ray hyp hy
    have hlt : S.cell z < S.cell y := lt_of_le_of_ne (S.le_p.1 hz) fun h =>
      hzn (S.p_le'.2 h.ge)
    have hc0' : 0 < c := by
      rcases hc0.lt_or_eq with h | h
      · exact h
      · exfalso
        obtain ⟨i, hi⟩ := S.cov (S.p (S.cell y))
        have := hv i hi
        rw [← h, zero_smul, zero_add, sub_zero, one_smul] at this
        have := S.inj (hyp i hi).1 (hz i hi).1 this
        rw [this] at hlt
        exact lt_irrefl _ hlt
    obtain ⟨x₁, ⟨T, hTne, hTc, hxT⟩, hI⟩ := ih _ hlt z rfl
    set T1 := T.filter (fun c => x₁ (num c) ≠ 0) with hT1
    have hx1 : x₁ ∈ Hull num T1 := Hull_shrink hn (Finset.filter_subset _ _) hxT
      fun d hd h => Finset.mem_filter.2 ⟨hd, h⟩
    have hle : ∀ e ∈ T1, e < S.cell y := fun e he =>
      (hI.2.1 e (Finset.mem_filter.1 he).2).trans_lt hlt
    have hD0 : x₁ (num (S.cell y)) = 0 := by
      by_contra h
      exact lt_irrefl _ (hle _ (Hull_zero hn hx1 h))
    have hval : ∀ e, (c • V num (S.cell y) + (1 - c) • x₁) (num e) =
        (if e = S.cell y then c else 0) + (1 - c) * x₁ (num e) := fun e => by
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, V_apply hn]
      split_ifs <;> simp
    refine ⟨c • V num (S.cell y) + (1 - c) • x₁, ⟨insert (S.cell y) T1, by simp, ?_, ?_⟩,
      ?_, ?_, ?_⟩
    · rw [Finset.coe_insert]
      refine IsChain.insert (hTc.mono fun e he => (Finset.mem_filter.1 (Finset.mem_coe.1 he)).1) ?_
      exact fun e he _ => Or.inr (hle e he).le
    · have m1 : V num (S.cell y) ∈ Hull num (insert (S.cell y) T1) :=
        subset_convexHull ℝ _ ⟨S.cell y, by simp, rfl⟩
      have m2 : x₁ ∈ Hull num (insert (S.cell y) T1) :=
        convexHull_mono (Set.image_mono (Finset.coe_subset.2 (Finset.subset_insert _ _))) hx1
      exact (convex_convexHull ℝ _) m1 m2 hc0 (by linarith) (by ring)
    · rw [hval, if_pos rfl, hD0]; simpa using hc0'.ne'
    · intro e he
      rw [hval] at he
      by_cases h : e = S.cell y
      · exact h.le
      · refine (hle e (Hull_zero hn hx1 fun h0 => he ?_)).le
        rw [if_neg h, h0]; simp
    · intro i hi
      have hpi := (hpy i hi).1
      rw [S.Sm_comb hn i (insert (S.cell y) T1) (Finset.mem_insert_self _ _) c
        fun e he => Finset.mem_insert_of_mem (Hull_zero hn hx1 he), hv i hpi,
        hI.2.2 i (hz i hpi).1]

end Sys

namespace Sys

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M] (S : Sys n M)

variable {num : S.Cell → ℕ} (hn : Function.Injective num)

/-! ### Topology of the map -/

/-- The map from the carrier to the manifold. -/
noncomputable def toM (x : ↥(orderComplex hn).space) : M :=
  Classical.choose (S.exists_img hn ((mem_space_iff_InK hn).1 x.2))

lemma toM_spec (x : ↥(orderComplex hn).space) : S.Img num x (S.toM hn x) :=
  Classical.choose_spec (S.exists_img hn ((mem_space_iff_InK hn).1 x.2))

lemma toM_bij : Function.Bijective (S.toM hn) := by
  constructor
  · intro x x' h
    exact Subtype.ext (S.img_inj hn (S.toM hn x) x x' ((mem_space_iff_InK hn).1 x.2)
      ((mem_space_iff_InK hn).1 x'.2) (S.toM_spec hn x) (h ▸ S.toM_spec hn x'))
  · intro y
    obtain ⟨x, hx, hI⟩ := S.img_surj hn y
    exact ⟨⟨x, (mem_space_iff_InK hn).2 hx⟩, S.img_unique (S.toM_spec hn _) hI⟩

/-- Index type of the simplices: finite nonempty chains of cells. -/
def Ch : Type u := {T : Finset S.Cell // T.Nonempty ∧ IsChain (· ≤ ·) (T : Set S.Cell)}

/-- A simplex as a subset of the carrier. -/
def face (T : S.Ch) : Set ↥(orderComplex hn).space := {x | (x : ℕ → ℝ) ∈ Hull num T.1}

/-- Each simplex lies in one piece `Q i`, and is given there by an affine formula. -/
lemma chart_of_chain (T : S.Ch) : ∃ i, (∀ c ∈ T.1, S.p c ∈ S.Q i) ∧
    ∀ x ∈ S.face hn T, S.toM hn x ∈ S.Q i ∧
      S.φ i (S.toM hn x) = ∑ c ∈ T.1, (x : ℕ → ℝ) (num c) • S.φ i (S.p c) := by
  obtain ⟨T, hT, hc⟩ := T
  obtain ⟨d, hd⟩ := T.exists_maximal hT
  have hle : ∀ c ∈ T, c ≤ d := fun c hcT => by
    rcases hc.total hcT hd.1 with h | h
    · exact h
    · exact hd.2 hcT h
  obtain ⟨i, hi⟩ := S.cov (S.p d)
  refine ⟨i, fun c hcT => (S.p_le.2 (hle c hcT) i hi).1, fun x hx => ?_⟩
  have hs := S.toM_spec hn x
  have hcell : S.cell (S.toM hn x) ≤ d := hle _ (Hull_zero hn hx hs.1)
  have hm := (S.le_p.2 hcell i hi).1
  exact ⟨hm, (hs.2.2 i hm).trans (S.Sm_eq i T fun c h => Hull_zero hn hx h)⟩

lemma finite_chains {F : Set S.Cell} (hF : F.Finite) : {T : S.Ch | (T.1 : Set S.Cell) ⊆ F}.Finite := by
  refine Set.Finite.of_finite_image (f := fun T : S.Ch => T.1) ?_
    (fun _ _ _ _ h => Subtype.ext h)
  refine (hF.toFinset.powerset.finite_toSet).subset ?_
  rintro _ ⟨T, hT, rfl⟩
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro c hc
  exact hF.mem_toFinset.2 (hT hc)

lemma lf_face : LocallyFinite (S.face hn) := by
  intro x
  set c := S.cell (S.toM hn x)
  have hc : (x : ℕ → ℝ) (num c) ≠ 0 := (S.toM_spec hn x).1
  have hcont : Continuous fun x' : ↥(orderComplex hn).space => (x' : ℕ → ℝ) (num c) :=
    (continuous_apply _).comp continuous_subtype_val
  refine ⟨{x' | (x' : ℕ → ℝ) (num c) ≠ 0},
    (isOpen_ne.preimage hcont).mem_nhds hc, ?_⟩
  refine (S.finite_chains (S.finite_comparable c)).subset ?_
  rintro T ⟨x', hx', hne⟩ d hd
  exact T.2.2.total (Finset.mem_coe.2 (Hull_zero hn hx' hne)) hd

lemma lf_image : LocallyFinite fun T => S.toM hn '' S.face hn T := by
  intro y
  obtain ⟨U, hU, hfin⟩ := S.lf y
  refine ⟨U, hU, ?_⟩
  refine (S.finite_chains (hfin.biUnion fun i _ => S.finite_cells i)).subset ?_
  rintro T ⟨_, ⟨x, hx, rfl⟩, hxU⟩ c hc
  obtain ⟨i, h1, h2⟩ := S.chart_of_chain hn T
  exact Set.mem_biUnion (x := i) ⟨_, (h2 x hx).1, hxU⟩ (h1 c hc)

lemma compact_face (T : S.Ch) : IsCompact (S.face hn T) := by
  rw [Subtype.isCompact_iff]
  have : ((↑) '' S.face hn T : Set (ℕ → ℝ)) = Hull num T.1 := by
    ext x
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hx
      exact ⟨⟨x, (mem_space_iff_InK hn).2 ⟨T.1, T.2.1, T.2.2, hx⟩⟩, hx, rfl⟩
  rw [this]
  exact (T.1.finite_toSet.image _).isCompact_convexHull ℝ

lemma cover_face : ⋃ T, S.face hn T = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨T, h1, h2, h3⟩ := (mem_space_iff_InK hn).1 x.2
  exact Set.mem_iUnion.2 ⟨⟨T, h1, h2⟩, h3⟩

lemma contOn_face (T : S.Ch) : ContinuousOn (S.toM hn) (S.face hn T) := by
  obtain ⟨i, -, h⟩ := S.chart_of_chain hn T
  have h1 : Continuous fun x : ↥(orderComplex hn).space =>
      ∑ c ∈ T.1, (x : ℕ → ℝ) (num c) • S.φ i (S.p c) :=
    continuous_finsetSum _ fun c _ =>
      ((continuous_apply _).comp continuous_subtype_val).smul continuous_const
  have h2 : Set.MapsTo (fun x : ↥(orderComplex hn).space =>
      ∑ c ∈ T.1, (x : ℕ → ℝ) (num c) • S.φ i (S.p c)) (S.face hn T) (S.φ i).target := by
    intro x hx
    show ∑ c ∈ T.1, (x : ℕ → ℝ) (num c) • S.φ i (S.p c) ∈ (S.φ i).target
    rw [← (h x hx).2]
    exact (S.φ i).map_source (S.sub i (h x hx).1)
  refine ((S.φ i).continuousOn_symm.comp h1.continuousOn h2).congr fun x hx => ?_
  show S.toM hn x = (S.φ i).symm (∑ c ∈ T.1, (x : ℕ → ℝ) (num c) • S.φ i (S.p c))
  rw [← (h x hx).2, (S.φ i).left_inv (S.sub i (h x hx).1)]

lemma continuous_toM : Continuous (S.toM hn) :=
  (S.lf_face hn).continuous (S.cover_face hn) (fun T => (S.compact_face hn T).isClosed)
    (S.contOn_face hn)

lemma closed_toM [T2Space M] : IsClosedMap (S.toM hn) := by
  intro C hC
  have : S.toM hn '' C = ⋃ T, S.toM hn '' (C ∩ S.face hn T) := by
    rw [← Set.image_iUnion, ← Set.inter_iUnion, S.cover_face hn, Set.inter_univ]
  rw [this]
  refine LocallyFinite.isClosed_iUnion
    ((S.lf_image hn).subset fun T => Set.image_mono Set.inter_subset_right) fun T => ?_
  exact (((S.compact_face hn T).inter_left hC).image_of_continuousOn
    ((S.contOn_face hn T).mono Set.inter_subset_right)).isClosed

end Sys

end OMA.Mo460627

open OMA.S_mo_460627 OMA.Mo460627 in
theorem OMA.solution : type_of% @OMA.S_mo_460627.main := by
  classical
  intro n M _ _ _ _ hP
  obtain ⟨S⟩ := exists_sys n M hP
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Model n) M
  have : Countable S.Cell := S.countable_cell
  obtain ⟨num, hn⟩ := exists_injective_nat S.Cell
  refine ⟨orderComplex hn, (Equiv.ofBijective _ (S.toM_bij hn)).toHomeomorphOfContinuousClosed
    (S.continuous_toM hn) (S.closed_toM hn), ?_, ?_⟩
  · intro x
    obtain ⟨U, hU, hfin⟩ := S.lf_face hn x
    refine ⟨U, hU, ?_⟩
    refine Set.Finite.of_finite_image (f := fun s : (orderComplex hn).faces => s.1) ?_
      (fun _ _ _ _ h => Subtype.ext h)
    refine (hfin.image fun T : S.Ch => T.1.image (V num)).subset ?_
    rintro _ ⟨⟨s, hs⟩, ⟨x', hx', hxU⟩, rfl⟩
    obtain ⟨T, h1, h2, rfl⟩ := (mem_faces hn).1 hs
    refine ⟨⟨T, h1, h2⟩, ⟨x', ?_, hxU⟩, rfl⟩
    have h3 : (x' : ℕ → ℝ) ∈ convexHull ℝ ((T.image (V num) : Finset (ℕ → ℝ)) : Set (ℕ → ℝ)) := hx'
    rw [Finset.coe_image] at h3
    exact h3
  · intro s hs
    obtain ⟨T, h1, h2, rfl⟩ := (mem_faces hn).1 hs
    obtain ⟨i, -, h⟩ := S.chart_of_chain hn ⟨T, h1, h2⟩
    refine ⟨S.φ i, S.atl i, (∑ c ∈ T, (LinearMap.proj (R := ℝ) (φ := fun _ : ℕ => ℝ)
      (num c)).smulRight (S.φ i (S.p c))).toAffineMap, fun x hx => ?_⟩
    rw [Finset.coe_image] at hx
    have h3 := h x hx
    refine ⟨S.sub i h3.1, h3.2.trans ?_⟩
    simp [LinearMap.sum_apply]
