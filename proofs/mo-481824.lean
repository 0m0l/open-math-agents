import OMAStatements.S_mo_481824

open OMA.S_mo_481824 Set Metric Filter Topology
open scoped ContDiff

namespace OMA.S_mo_481824

/-! ### Definitions for the variants with orientations and with tangent spaces

These are used in the private theorem `general`, which contains the variants of `main` for oriented
compact submanifolds of the ball. Here the topologies on compact submanifolds are defined by maps
of `ℝⁿ` which are close to the identity. For submanifolds without orientation `isOpen_iff_close`
below shows that this is the quotient topology used in `main`. -/

namespace OrientedSet

variable {n d : ℕ}

/-- Intersection with a set, keeping tangent spaces and orientations. -/
def restrict (S : OrientedSet n d) (D : Set (E n)) : OrientedSet n d where
  carrier := S.carrier ∩ D
  tangent x := S.tangent ⟨x.1, x.2.1⟩
  orient x := S.orient ⟨x.1, x.2.1⟩

end OrientedSet

/-- Smooth compact oriented `d`-dimensional submanifolds of the closed ball `B` of radius `r`
about the origin which are properly embedded: the boundary is the intersection with `∂B`,
and the intersection with `∂B` is transverse. -/
structure NeatSubmanifold (n d : ℕ) (r : ℝ) extends OrientedSet n d where
  isCompact : IsCompact carrier
  smooth : toOrientedSet.IsSmoothIn (closedBall 0 r)
  transverse : toOrientedSet.TransverseToSphere r

/-- `F` is a smooth self-map of `ℝⁿ` whose derivatives of order at most `k` are uniformly
`ε`-close to those of the identity. -/
def CloseToId {n : ℕ} (k : ℕ) (ε : ℝ) (F : E n → E n) : Prop :=
  ContDiff ℝ ∞ F ∧ ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i (fun y => F y - y) x‖ < ε

/-- `N` is the image of `N₀` under `F`, as oriented submanifolds. -/
def IsImage {n d : ℕ} (F : E n → E n) (N₀ N : OrientedSet n d) : Prop :=
  F '' N₀.carrier = N.carrier ∧
    ∀ (x : N₀.carrier) (y : N.carrier), F x.1 = y.1 →
      MapsOriented (fderiv ℝ F x.1) (N₀.orient x) (N.orient y)

/-- The standard `C^∞` topology on the space of compact properly embedded submanifolds of the
ball, i.e. the quotient of the `C^∞` topology on embeddings by reparametrisation: `V` is open
iff with each `N₀` it contains all `N` which are images of `N₀` under maps that are
sufficiently `C^k`-close to the inclusion of `N₀`, for some finite `k`. (Smooth maps on the
compact `N₀` which are close to the inclusion are the restrictions of smooth maps on `ℝⁿ`
which are close to the identity; such maps are automatically embeddings of `N₀`.) -/
instance (n d : ℕ) (r : ℝ) : TopologicalSpace (NeatSubmanifold n d r) where
  IsOpen V := ∀ N₀ ∈ V, ∃ k : ℕ, ∃ ε > 0, ∀ F : E n → E n, CloseToId k ε F →
    ∀ N : NeatSubmanifold n d r, IsImage F N₀.toOrientedSet N.toOrientedSet → N ∈ V
  isOpen_univ := fun _ _ => ⟨0, 1, one_pos, fun _ _ _ _ => mem_univ _⟩
  isOpen_inter := by
    intro V W hV hW N₀ hN
    obtain ⟨k, ε, hε, h⟩ := hV N₀ hN.1
    obtain ⟨l, δ, hδ, h'⟩ := hW N₀ hN.2
    refine ⟨max k l, min ε δ, lt_min hε hδ, fun F hF N hFN => ⟨h F ⟨hF.1, ?_⟩ N hFN,
      h' F ⟨hF.1, ?_⟩ N hFN⟩⟩
    · exact fun i hi x => (hF.2 i (hi.trans (le_max_left _ _)) x).trans_le (min_le_left _ _)
    · exact fun i hi x => (hF.2 i (hi.trans (le_max_right _ _)) x).trans_le (min_le_right _ _)
  isOpen_sUnion := by
    intro s hs N₀ hN
    obtain ⟨V, hV, hNV⟩ := hN
    obtain ⟨k, ε, hε, h⟩ := hs V hV N₀ hNV
    exact ⟨k, ε, hε, fun F hF N hFN => ⟨V, hV, h F hF N hFN⟩⟩

/-- `M ∩ B` as a properly embedded compact submanifold of the ball `B` of radius `r`, for `M`
transverse to `∂B`. -/
def ProperSubmanifold.cut {n d : ℕ} (M : ProperSubmanifold n d) (r : ℝ)
    (h : M.TransverseToSphere r) : NeatSubmanifold n d r where
  toOrientedSet := M.toOrientedSet.restrict (closedBall 0 r)
  isCompact := (isCompact_closedBall 0 r).inter_left M.isClosed
  smooth := by
    refine ⟨inter_subset_right, fun x hx => ?_⟩
    obtain ⟨Φ, hxΦ, h1, h2, P, oP, hP, hS, ho⟩ := M.smooth.2 x hx.1
    refine ⟨Φ, hxΦ, h1, h2, P, oP, hP, ?_, fun y hy => ho ⟨y.1, y.2.1⟩ hy⟩
    rw [univ_inter] at hS
    rw [← hS]
    ext y
    simp only [OrientedSet.restrict, mem_inter_iff]
    tauto
  transverse := fun x hx => h ⟨x.1, x.2.1⟩ hx

/-- `C(B,V)`, where `B` is the closed ball of radius `r` about the origin: all `M` which
intersect `∂B` transversely and satisfy `M ∩ B ∈ V`. -/
def basicSet {n d : ℕ} (r : ℝ) (V : Set (NeatSubmanifold n d r)) :
    Set (ProperSubmanifold n d) :=
  {M | ∃ h : M.TransverseToSphere r, M.cut r h ∈ V}

/-- The collection of all `C(B,V)` with `B` a closed ball of positive radius about the origin
and `V` open. -/
def basicSets (n d : ℕ) : Set (Set (ProperSubmanifold n d)) :=
  {s | ∃ r : ℝ, 0 < r ∧ ∃ V : Set (NeatSubmanifold n d r), IsOpen V ∧ s = basicSet r V}

/-! ### Submanifolds of the ball with tangent spaces, without orientation

The global space `𝒞ⁿ` is the same as above. Only the local spaces change. They are described in two
ways: by open sets `V` of oriented submanifolds which do not see the orientation, and by open sets
`U` in the space of all submanifolds of the ball without orientation, including the nonorientable ones. -/

/-- A subset of `ℝⁿ` with a linear subspace (the tangent space) attached to each of its points. -/
structure UnorientedSet (n : ℕ) where
  carrier : Set (E n)
  tangent : carrier → Submodule ℝ (E n)

/-- Forget the orientations, keeping the carrier and the tangent spaces. -/
def OrientedSet.forget {n d : ℕ} (S : OrientedSet n d) : UnorientedSet n where
  carrier := S.carrier
  tangent := S.tangent

/-- `A` restricts to a linear isomorphism from `T` onto `T'`. -/
def MapsOnto {n : ℕ} (A : E n →L[ℝ] E n) (T T' : Submodule ℝ (E n)) : Prop :=
  ∃ e : T ≃ₗ[ℝ] T', ∀ v : T, (e v : E n) = A v

namespace UnorientedSet

variable {n : ℕ}

/-- The same as `OrientedSet.IsSmoothIn`, without orientations. -/
def IsSmoothIn (S : UnorientedSet n) (d : ℕ) (D : Set (E n)) : Prop :=
  S.carrier ⊆ D ∧ ∀ x ∈ S.carrier, ∃ Φ : OpenPartialHomeomorph (E n) (E n),
    x ∈ Φ.source ∧ ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
    ∃ P : Submodule ℝ (E n), Module.finrank ℝ P = d ∧
      S.carrier ∩ Φ.source = D ∩ (Φ.source ∩ Φ ⁻¹' P) ∧
      ∀ y : S.carrier, y.1 ∈ Φ.source → MapsOnto (fderiv ℝ Φ y) (S.tangent y) P

/-- The same as `OrientedSet.TransverseToSphere`. -/
def TransverseToSphere (S : UnorientedSet n) (r : ℝ) : Prop :=
  ∀ x : S.carrier, ‖x.1‖ = r → S.tangent x ⊔ (Submodule.span ℝ {x.1})ᗮ = ⊤

end UnorientedSet

/-- Smooth compact `d`-dimensional submanifolds of the closed ball `B` of radius `r` about the
origin which are properly embedded. No orientation is chosen, and none is required to exist. -/
structure TangentNeatSubmanifold (n d : ℕ) (r : ℝ) extends UnorientedSet n where
  isCompact : IsCompact carrier
  smooth : toUnorientedSet.IsSmoothIn d (closedBall 0 r)
  transverse : toUnorientedSet.TransverseToSphere r

/-- `N` is the image of `N₀` under `F`, as submanifolds without orientation. -/
def IsUnorientedImage {n : ℕ} (F : E n → E n) (N₀ N : UnorientedSet n) : Prop :=
  F '' N₀.carrier = N.carrier ∧
    ∀ (x : N₀.carrier) (y : N.carrier), F x.1 = y.1 →
      MapsOnto (fderiv ℝ F x.1) (N₀.tangent x) (N.tangent y)

/-- The standard `C^∞` topology on compact properly embedded submanifolds of the ball without
orientation, defined in the same way as for oriented ones. -/
instance (n d : ℕ) (r : ℝ) : TopologicalSpace (TangentNeatSubmanifold n d r) where
  IsOpen U := ∀ N₀ ∈ U, ∃ k : ℕ, ∃ ε > 0, ∀ F : E n → E n, CloseToId k ε F →
    ∀ N : TangentNeatSubmanifold n d r,
      IsUnorientedImage F N₀.toUnorientedSet N.toUnorientedSet → N ∈ U
  isOpen_univ := fun _ _ => ⟨0, 1, one_pos, fun _ _ _ _ => mem_univ _⟩
  isOpen_inter := by
    intro V W hV hW N₀ hN
    obtain ⟨k, ε, hε, h⟩ := hV N₀ hN.1
    obtain ⟨l, δ, hδ, h'⟩ := hW N₀ hN.2
    refine ⟨max k l, min ε δ, lt_min hε hδ, fun F hF N hFN => ⟨h F ⟨hF.1, ?_⟩ N hFN,
      h' F ⟨hF.1, ?_⟩ N hFN⟩⟩
    · exact fun i hi x => (hF.2 i (hi.trans (le_max_left _ _)) x).trans_le (min_le_left _ _)
    · exact fun i hi x => (hF.2 i (hi.trans (le_max_right _ _)) x).trans_le (min_le_right _ _)
  isOpen_sUnion := by
    intro s hs N₀ hN
    obtain ⟨V, hV, hNV⟩ := hN
    obtain ⟨k, ε, hε, h⟩ := hs V hV N₀ hNV
    exact ⟨k, ε, hε, fun F hF N hFN => ⟨V, hV, h F hF N hFN⟩⟩

/-- Forget the orientation of a compact submanifold of the ball. -/
def NeatSubmanifold.forget {n d : ℕ} {r : ℝ} (N : NeatSubmanifold n d r) :
    TangentNeatSubmanifold n d r where
  toUnorientedSet := N.toOrientedSet.forget
  isCompact := N.isCompact
  smooth := by
    refine ⟨N.smooth.1, fun x hx => ?_⟩
    obtain ⟨Φ, hxΦ, h1, h2, P, oP, hP, hS, ho⟩ := N.smooth.2 x hx
    refine ⟨Φ, hxΦ, h1, h2, P, hP, hS, fun y hy => ?_⟩
    obtain ⟨e, he, -⟩ := ho y hy
    exact ⟨e, he⟩
  transverse := N.transverse

/-- `V` does not see orientations: whether `N` is in `V` depends only on the carrier and the
tangent spaces of `N`. -/
def OrientationBlind {n d : ℕ} {r : ℝ} (V : Set (NeatSubmanifold n d r)) : Prop :=
  ∀ N N' : NeatSubmanifold n d r, N.toOrientedSet.forget = N'.toOrientedSet.forget →
    (N ∈ V ↔ N' ∈ V)

/-- All `C(B,V)` with `V` open and orientation-blind. -/
def blindBasicSets (n d : ℕ) : Set (Set (ProperSubmanifold n d)) :=
  {s | ∃ r : ℝ, 0 < r ∧ ∃ V : Set (NeatSubmanifold n d r),
    IsOpen V ∧ OrientationBlind V ∧ s = basicSet r V}

/-- `C(B,U)` for a set `U` of submanifolds of the ball without orientation: all oriented `M` which
intersect `∂B` transversely and for which `M ∩ B`, without its orientation, is in `U`. -/
def tangentBasicSet {n d : ℕ} (r : ℝ) (U : Set (TangentNeatSubmanifold n d r)) :
    Set (ProperSubmanifold n d) :=
  {M | ∃ h : M.TransverseToSphere r, (M.cut r h).forget ∈ U}

/-- All `C(B,U)` with `U` open in the space of submanifolds of the ball without orientation. -/
def tangentBasicSets (n d : ℕ) : Set (Set (ProperSubmanifold n d)) :=
  {s | ∃ r : ℝ, 0 < r ∧ ∃ U : Set (TangentNeatSubmanifold n d r),
    IsOpen U ∧ s = tangentBasicSet r U}

end OMA.S_mo_481824

namespace OMA.Aux

theorem cutoff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∀ᶠ x in 𝓝ˢ K, χ x = 1 := by
  have : ProperSpace X := FiniteDimensional.proper ℝ X
  obtain ⟨K', hK', h1, h2⟩ := exists_compact_between hK hU hKU
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤)
    (modelWithCornersSelf ℝ X) hK.isClosed h1
  have hs : tsupport f ⊆ K' := by
    refine closure_minimal (fun x hx => ?_) hK'.isClosed
    by_contra h
    exact hx (hf0 x h)
  exact ⟨f, f.contMDiff.contDiff, hK'.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans h2, hf1⟩

theorem small_of_zero {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ × E n → F) (hg : ContDiff ℝ ∞ g) (h0 : ∀ x, g (0, x) = 0) (C : Set (E n))
    (hC : IsCompact C) (hgC : ∀ t, ∀ x ∉ C, g (t, x) = 0) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i (fun y => g (t, y)) x‖ < ε := by
  have key : ∀ i : ℕ, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, ‖iteratedFDeriv ℝ i (fun y => g (t, y)) x‖ < ε := by
    intro i
    have h1 : ∀ t x, iteratedFDeriv ℝ i (fun y => g (t, y)) x =
        (iteratedFDeriv ℝ i g (t, x)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ ℝ (E n)) := by
      intro t x
      have : (fun y => g (t, y)) =
          (fun z => g ((t, 0) + z)) ∘ (ContinuousLinearMap.inr ℝ ℝ (E n)) := by
        ext; simp
      rw [this, ContinuousLinearMap.iteratedFDeriv_comp_right (n := ∞) _ (by fun_prop) _
        (by exact_mod_cast le_top), iteratedFDeriv_comp_add_left]
      simp
    have hc : Continuous fun p : ℝ × E n => iteratedFDeriv ℝ i (fun y => g (p.1, y)) p.2 := by
      simp_rw [h1]
      exact (ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ => ContinuousLinearMap.inr ℝ ℝ (E n))).continuous.comp
        (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ C, ‖iteratedFDeriv ℝ i (fun y => g (t, y)) x‖ < ε := by
      refine hC.eventually_forall_of_forall_eventually fun x hx => ?_
      have h3 := (hc.norm.tendsto (0, x)).eventually_lt_const (u := ε) ?_
      · exact h3
      · have : (fun y => g (0, y)) = 0 := by ext y; simp [h0]
        simp [this, hε]
    filter_upwards [h2] with t ht x
    by_cases hx : x ∈ C
    · exact ht x hx
    have : (fun y => g (t, y)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hx] with y hy using hgC t y hy
    rw [(this.iteratedFDeriv ℝ i).eq_of_nhds]
    simp [hε]
  have := (Finset.range (k + 1)).eventually_all.2 fun i _ => key i
  filter_upwards [this] with t ht i hi using ht i (by simpa [Nat.lt_succ_iff] using hi)

theorem special_curve {n : ℕ} (Bad : (E n → E n) → Prop)
    (h : ∀ k : ℕ, ∀ ε > 0, ∃ F, CloseToId k ε F ∧ Bad F) :
    ∃ Fam : ℝ × E n → E n, ContDiff ℝ ∞ Fam ∧ (∀ x, Fam (0, x) = x) ∧
      ∃ᶠ t in 𝓝 (0 : ℝ), Bad (fun x => Fam (t, x)) := by
  set τ : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ j with hτ
  have τpos : ∀ j, 0 < τ j := fun j => by positivity
  have hb : ∀ j : ℕ, ∃ c : ℝ → ℝ, tsupport c ⊆ Ioo (3 / 4 * τ j) (3 / 2 * τ j) ∧
      HasCompactSupport c ∧ ContDiff ℝ ∞ c ∧ range c ⊆ Icc 0 1 ∧ c (τ j) = 1 := by
    intro j
    exact exists_contDiff_tsupport_subset (n := ⊤)
      (Ioo_mem_nhds (by linarith [τpos j]) (by linarith [τpos j]))
  choose c c1 c2 c3 c4 c5 using hb
  have cz : ∀ j t, t ∉ Ioo (3 / 4 * τ j) (3 / 2 * τ j) → c j t = 0 := fun j t ht =>
    image_eq_zero_of_notMem_tsupport fun h => ht (c1 j h)
  have c0 : ∀ j, c j 0 = 0 := fun j => cz j 0 fun h => by
    have := h.1
    linarith [τpos j]
  have cne : ∀ i j, i ≠ j → c j (τ i) = 0 := by
    intro i j hij
    refine cz j _ fun h => ?_
    rcases lt_or_gt_of_ne hij with hl | hl
    · have : τ j ≤ τ (i + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
      have h2 : τ (i + 1) = τ i / 2 := by simp only [hτ, pow_succ]; ring
      linarith [h.2, τpos i]
    · have : τ i ≤ τ (j + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
      have h2 : τ (j + 1) = τ j / 2 := by simp only [hτ, pow_succ]; ring
      linarith [h.1, τpos j]
  have hB : ∀ j : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ i ≤ j, ∀ t, ‖iteratedFDeriv ℝ i (c j) t‖ ≤ B := by
    intro j
    have : ∀ i : ℕ, ∃ B : ℝ, ∀ t, ‖iteratedFDeriv ℝ i (c j) t‖ ≤ B := fun i =>
      ((c2 j).iteratedFDeriv i).exists_bound_of_continuous
        ((c3 j).continuous_iteratedFDeriv (by exact_mod_cast le_top))
    choose B hB using this
    refine ⟨1 + ∑ i ∈ Finset.range (j + 1), |B i|, by positivity, fun i hi t => ?_⟩
    calc _ ≤ B i := hB i t
      _ ≤ |B i| := le_abs_self _
      _ ≤ ∑ i ∈ Finset.range (j + 1), |B i| :=
        Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _)
          (by simpa [Nat.lt_succ_iff] using hi)
      _ ≤ _ := by linarith
  choose B Bpos hB using hB
  choose F hF hBad using fun j : ℕ => h j ((1 / 2 : ℝ) ^ j / (2 ^ j * B j))
    (by have := Bpos j; positivity)
  set f : ℕ → ℝ × E n → E n := fun j p => c j p.1 • (F j p.2 - p.2) with hf
  have hFs : ∀ j, ContDiff ℝ ∞ fun x => F j x - x := fun j => (hF j).1.sub contDiff_id
  have fs : ∀ j, ContDiff ℝ ∞ (f j) := fun j =>
    ((c3 j).comp contDiff_fst).smul ((hFs j).comp contDiff_snd)
  have fb : ∀ j m : ℕ, m ≤ j → ∀ p, ‖iteratedFDeriv ℝ m (f j) p‖ ≤ (1 / 2 : ℝ) ^ j := by
    intro j m hm p
    have e1 : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun p : ℝ × E n => c j p.1) p‖ ≤ B j := by
      intro i hi
      have : (fun p : ℝ × E n => c j p.1) = c j ∘ (ContinuousLinearMap.fst ℝ ℝ (E n)) := rfl
      rw [this, ContinuousLinearMap.iteratedFDeriv_comp_right (n := ∞) _ (c3 j) _
        (by exact_mod_cast le_top)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hB j i (hi.trans hm) _)
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _)
        fun _ _ => ContinuousLinearMap.norm_fst_le ℝ ℝ (E n)
    have e2 : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun p : ℝ × E n => F j p.2 - p.2) p‖ ≤
        (1 / 2 : ℝ) ^ j / (2 ^ j * B j) := by
      intro i hi
      have : (fun p : ℝ × E n => F j p.2 - p.2) =
        (fun x => F j x - x) ∘ (ContinuousLinearMap.snd ℝ ℝ (E n)) := rfl
      rw [this, ContinuousLinearMap.iteratedFDeriv_comp_right (n := ∞) _ (hFs j) _
        (by exact_mod_cast le_top)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ((hF j).2 i (hi.trans hm) _).le
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _)
        fun _ _ => ContinuousLinearMap.norm_snd_le ℝ ℝ (E n)
    refine (norm_iteratedFDeriv_smul_le (N := ∞) ((c3 j).comp contDiff_fst)
      ((hFs j).comp contDiff_snd) p (by exact_mod_cast le_top)).trans ?_
    calc _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * B j *
          ((1 / 2 : ℝ) ^ j / (2 ^ j * B j)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ m := by simpa [Nat.lt_succ_iff] using hi
          have := Bpos j
          gcongr
          · exact e1 i hi'
          · exact e2 (m - i) (Nat.sub_le _ _)
      _ = 2 ^ m * (B j * ((1 / 2 : ℝ) ^ j / (2 ^ j * B j))) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
          push_cast; ring
      _ ≤ 2 ^ j * (B j * ((1 / 2 : ℝ) ^ j / (2 ^ j * B j))) := by
          have := Bpos j
          gcongr
          norm_num
      _ = _ := by
          have := (Bpos j).ne'
          field_simp
  have Fs : ContDiff ℝ ∞ fun p => ∑' j, f j p := by
    refine contDiff_tsum_of_eventually (N := ⊤) (v := fun _ j => (1 / 2 : ℝ) ^ j) fs
      (fun _ _ => summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun k _ => ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop k] with j hj p using fb j k hj p
  refine ⟨fun p => p.2 + ∑' j, f j p, contDiff_snd.add Fs, fun x => by simp [hf, c0], ?_⟩
  have ht : Tendsto τ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ht.frequently (Eventually.frequently (Eventually.of_forall fun i => ?_))
  convert hBad i using 2 with x
  have hs : ∑' j, f j (τ i, x) = f i (τ i, x) :=
    tsum_eq_single i fun j hj => by simp [hf, cne i j hj.symm]
  simp only [hs]
  simp [hf, c5]


theorem local_ift {n : ℕ} (H : (ℝ × E n) × ℝ → ℝ) (hH : ContDiff ℝ ∞ H)
    (u : (ℝ × E n) × ℝ) (hu : H u = 0) (hd : 0 < fderiv ℝ H u ((0, 0), 1)) :
    ∃ I : ℝ × E n → ℝ, ContDiffAt ℝ ∞ I u.1 ∧ I u.1 = u.2 ∧ ∀ᶠ q in 𝓝 u.1, H (q, I q) = 0 := by
  have inv : (fderiv ℝ H u ∘L .inr ℝ (ℝ × E n) ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd.ne'), ?_⟩
    ext
    simp
    rfl
  have hc : ContDiffAt ℝ ∞ H u := hH.contDiffAt
  have h0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine ⟨hc.implicitFunction h0 inv, hc.contDiffAt_implicitFunction h0 inv,
    hc.implicitFunction_apply_self h0 inv, ?_⟩
  filter_upwards [hc.eventually_apply_implicitFunction h0 inv] with q hq using hq.trans hu

theorem ift_compact {n : ℕ} (H : (ℝ × E n) × ℝ → ℝ) (hH : ContDiff ℝ ∞ H) (K : Set (E n))
    (hK : IsCompact K) (h0 : ∀ x, H ((0, x), 0) = 0)
    (hd : ∀ x ∈ K, 0 < fderiv ℝ H ((0, x), 0) ((0, 0), 1)) :
    ∃ σ : ℝ × E n → ℝ, ContDiff ℝ ∞ σ ∧ (∀ x, σ (0, x) = 0) ∧
      (∃ C : Set (E n), IsCompact C ∧ ∀ t, ∀ x ∉ C, σ (t, x) = 0) ∧
      ∀ᶠ p in 𝓝ˢ (({0} : Set ℝ) ×ˢ K), H (p, σ p) = 0 := by
  classical
  have Dc : Continuous fun u => fderiv ℝ H u ((0, 0), 1) :=
    (hH.continuous_fderiv (by simp)).clm_apply continuous_const
  have Qo : IsOpen {u | 0 < fderiv ℝ H u ((0, 0), 1)} := isOpen_lt continuous_const Dc
  have K0 : IsCompact (({0} : Set ℝ) ×ˢ K) := isCompact_singleton.prod hK
  obtain ⟨U, V, hU, hV, hKU, h0V, hUV⟩ := generalized_tube_lemma K0
    (isCompact_singleton (x := (0 : ℝ))) Qo (by
      rintro ⟨⟨t, x⟩, s⟩ ⟨⟨ht, hx⟩, hs⟩
      simp only [mem_singleton_iff] at ht hs
      subst ht; subst hs
      exact hd x hx)
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
  rw [Real.ball_eq_Ioo] at hεV
  simp only [zero_sub, zero_add] at hεV
  have pos : ∀ p ∈ U, ∀ s ∈ Ioo (-ε) ε, 0 < fderiv ℝ H (p, s) ((0, 0), 1) :=
    fun p hp s hs => hUV (mk_mem_prod hp (hεV hs))
  have uniq : ∀ p ∈ U, ∀ s ∈ Ioo (-ε) ε, ∀ s' ∈ Ioo (-ε) ε, H (p, s) = 0 → H (p, s') = 0 →
      s = s' := by
    intro p hp s hs s' hs' h h'
    have der : ∀ s, HasDerivAt (fun s => H (p, s)) (fderiv ℝ H (p, s) ((0, 0), 1)) s := by
      intro s
      exact ((hH.differentiable (by simp)) (p, s)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s p).prodMk (hasDerivAt_id s))
    have mono : StrictMonoOn (fun s => H (p, s)) (Ioo (-ε) ε) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
        (fun s _ => (der s).continuousAt.continuousWithinAt) fun s hs => ?_
      rw [interior_Ioo] at hs
      rw [(der s).deriv]
      exact pos p hp s hs
    exact mono.injOn hs hs' (h.trans h'.symm)
  set A : Set (ℝ × E n) := {p | p ∈ U ∧ ∃ s ∈ Ioo (-ε) ε, H (p, s) = 0} with hA
  have loc : ∀ p ∈ A, ∃ I : ℝ × E n → ℝ, ContDiffAt ℝ ∞ I p ∧
      ∀ᶠ q in 𝓝 p, q ∈ U ∧ I q ∈ Ioo (-ε) ε ∧ H (q, I q) = 0 := by
    rintro p ⟨hp, s, hs, h⟩
    obtain ⟨I, h1, h2, h3⟩ := local_ift H hH (p, s) h (pos p hp s hs)
    refine ⟨I, h1, ?_⟩
    have h4 : ∀ᶠ q in 𝓝 p, I q ∈ Ioo (-ε) ε :=
      h1.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (by simpa only [h2] using hs))
    filter_upwards [hU.mem_nhds hp, h4, h3] with q a b c using ⟨a, b, c⟩
  have Ao : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    obtain ⟨I, -, h⟩ := loc p hp
    filter_upwards [h] with q hq using ⟨hq.1, I q, hq.2⟩
  have KA : ({0} : Set ℝ) ×ˢ K ⊆ A := by
    rintro ⟨t, x⟩ hp
    refine ⟨hKU hp, 0, by simp [hε], ?_⟩
    have : t = 0 := hp.1
    rw [this]; exact h0 x
  set σ₀ : ℝ × E n → ℝ := fun p => if h : p ∈ A then h.2.choose else 0 with hσ
  have σs : ∀ p ∈ A, σ₀ p ∈ Ioo (-ε) ε ∧ H (p, σ₀ p) = 0 := by
    intro p hp
    simp only [hσ, dif_pos hp]
    exact hp.2.choose_spec
  have σc : ∀ p ∈ A, ContDiffAt ℝ ∞ σ₀ p := by
    intro p hp
    obtain ⟨I, h1, h2⟩ := loc p hp
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [h2, Ao.mem_nhds hp] with q hq hqA
    exact uniq q hq.1 _ (σs q hqA).1 _ hq.2.1 (σs q hqA).2 hq.2.2
  obtain ⟨χ, χ1, χ2, χ3, χ4⟩ := cutoff K0 Ao KA
  refine ⟨fun p => χ p * σ₀ p, ?_, ?_, ⟨Prod.snd '' tsupport χ, χ2.isCompact.image continuous_snd,
    fun t x hx => ?_⟩, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ tsupport χ
    · exact χ1.contDiffAt.mul (σc p (χ3 hp))
    · have : (fun p => χ p * σ₀ p) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hp] with q hq
        simp [image_eq_zero_of_notMem_tsupport hq]
      exact contDiffAt_const.congr_of_eventuallyEq this
  · intro x
    by_cases hp : ((0 : ℝ), x) ∈ A
    · have := uniq _ hp.1 _ (σs _ hp).1 0 (by simp [hε]) (σs _ hp).2 (h0 x)
      simp [this]
    · simp [hσ, hp]
  · have : (t, x) ∉ tsupport χ := fun h => hx ⟨_, h, rfl⟩
    simp [image_eq_zero_of_notMem_tsupport this]
  · filter_upwards [χ4, Ao.mem_nhdsSet.2 KA] with p hp hpA
    rw [hp, one_mul]
    exact (σs p hpA).2

theorem near_id_surj {n : ℕ} (g : E n → E n) (hg : ContDiff ℝ ∞ g)
    (h : ∀ i ≤ 1, ∀ x, ‖iteratedFDeriv ℝ i g x‖ < 1 / 2) (z : E n) : ∃ x, x + g x = z := by
  have L : LipschitzWith (1 / 2) g := by
    refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (hg.differentiable (by simp)) fun x => ?_
    have := (h 1 le_rfl x).le
    rw [norm_iteratedFDeriv_one] at this
    rw [← NNReal.coe_le_coe]
    simpa using this
  have C : ContractingWith (1 / 2) fun x => z - g x := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_sub_left]
    exact L.dist_le_mul x y
  refine ⟨ContractingWith.fixedPoint _ C, ?_⟩
  have := C.fixedPoint_isFixedPt
  unfold Function.IsFixedPt at this
  nth_rewrite 1 [← this]
  simp

theorem deriv_mem {n : ℕ} (P : Submodule ℝ (E n)) (f : ℝ → E n) (f' : E n)
    (hf : HasDerivAt f f' 0) (h : ∀ᶠ u in 𝓝 (0 : ℝ), f u ∈ P) : f' ∈ P := by
  have h1 : HasDerivAt (fun u => Pᗮ.starProjection (f u)) (Pᗮ.starProjection f') 0 :=
    Pᗮ.starProjection.hasFDerivAt.comp_hasDerivAt 0 hf
  have key : ∀ v, Pᗮ.starProjection v = 0 ↔ v ∈ P := by
    intro v
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
  have h2 : (fun u => Pᗮ.starProjection (f u)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [h] with u hu using (key _).2 hu
  have h3 := h1.unique ((hasDerivAt_const (0 : ℝ) (0 : E n)).congr_of_eventuallyEq h2)
  exact (key _).1 h3

theorem omap_trans {d : ℕ} {A B C : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B]
    [Module ℝ B] [AddCommGroup C] [Module ℝ C] (e : A ≃ₗ[ℝ] B) (f : B ≃ₗ[ℝ] C)
    (o : Orientation ℝ A (Fin d)) :
    Orientation.map (Fin d) (e.trans f) o =
      Orientation.map (Fin d) f (Orientation.map (Fin d) e o) := by
  induction o using Module.Ray.ind with
  | h v hv => rfl

variable {n d : ℕ}

theorem mo_comp {A B : E n →L[ℝ] E n} {T T' T'' : Submodule ℝ (E n)}
    {o : Orientation ℝ T (Fin d)}
    {o' : Orientation ℝ T' (Fin d)} {o'' : Orientation ℝ T'' (Fin d)}
    (h : MapsOriented A o o') (h' : MapsOriented B o' o'') : MapsOriented (B ∘L A) o o'' := by
  obtain ⟨e, he, ho⟩ := h
  obtain ⟨e', he', ho'⟩ := h'
  refine ⟨e.trans e', fun v => ?_, ?_⟩
  · simp [he, he']
  · rw [omap_trans, ho, ho']

theorem mo_cancel {A B : E n →L[ℝ] E n} {T T' T'' : Submodule ℝ (E n)}
    {o : Orientation ℝ T (Fin d)}
    {o' : Orientation ℝ T' (Fin d)} {o'' : Orientation ℝ T'' (Fin d)}
    (h : MapsOriented (B ∘L A) o o'') (h' : MapsOriented B o' o'')
    (hB : Function.Injective B) : MapsOriented A o o' := by
  obtain ⟨e, he, ho⟩ := h
  obtain ⟨e', he', ho'⟩ := h'
  refine ⟨e.trans e'.symm, fun v => ?_, ?_⟩
  · apply hB
    rw [← he']
    simp [he]
  · rw [omap_trans, ho, ← ho', ← Orientation.map_symm, Equiv.symm_apply_apply]

/-- Local slice chart without reference to an ambient region. -/
def Loc (S : OrientedSet n d) (x : E n) : Prop :=
  ∃ Φ : OpenPartialHomeomorph (E n) (E n),
    x ∈ Φ.source ∧ ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
    ∃ (P : Submodule ℝ (E n)) (oP : Orientation ℝ P (Fin d)), Module.finrank ℝ P = d ∧
      S.carrier ∩ Φ.source = Φ.source ∩ Φ ⁻¹' P ∧
      ∀ y : S.carrier, y.1 ∈ Φ.source → MapsOriented (fderiv ℝ Φ y) (S.orient y) oP

theorem loc_of_ball {S : OrientedSet n d} {r : ℝ} (h : S.IsSmoothIn (closedBall 0 r)) {x : E n}
    (hx : x ∈ S.carrier) (hr : ‖x‖ < r) : Loc S x := by
  obtain ⟨Φ, h0, h1, h2, P, oP, hP, hS, ho⟩ := h.2 x hx
  have hs : (Φ.restrOpen (ball 0 r) isOpen_ball).source = Φ.source ∩ ball 0 r :=
    Φ.restrOpen_source _ _
  refine ⟨Φ.restrOpen (ball 0 r) isOpen_ball, ?_, ?_, ?_, P, oP, hP, ?_, ?_⟩
  · rw [hs]; exact ⟨h0, by simpa using hr⟩
  · rw [hs]; exact h1.mono inter_subset_left
  · refine h2.mono ?_
    intro y hy
    have := (Φ.restrOpen (ball 0 r) isOpen_ball).map_target hy
    rw [hs] at this
    have h3 := (Φ.restrOpen (ball 0 r) isOpen_ball).right_inv hy
    rw [← h3]
    exact Φ.map_source this.1
  · rw [hs]
    ext y
    have hy := Set.ext_iff.1 hS y
    simp only [mem_inter_iff, mem_closedBall, mem_ball, dist_zero_right, Φ.coe_restrOpen] at hy ⊢
    constructor
    · rintro ⟨a, b, c⟩
      exact ⟨⟨b, c⟩, (hy.1 ⟨a, b⟩).2.2⟩
    · rintro ⟨⟨a, b⟩, c⟩
      exact ⟨(hy.2 ⟨b.le, a, c⟩).1, a, b⟩
  · intro y hy
    rw [hs] at hy
    exact ho y hy.1

theorem loc_of_univ {S : OrientedSet n d} (h : S.IsSmoothIn univ) {x : E n}
    (hx : x ∈ S.carrier) : Loc S x := by
  obtain ⟨Φ, h0, h1, h2, P, oP, hP, hS, ho⟩ := h.2 x hx
  exact ⟨Φ, h0, h1, h2, P, oP, hP, by rw [hS, univ_inter], ho⟩

theorem chart_at (Φ : OpenPartialHomeomorph (E n) (E n)) (h1 : ContDiffOn ℝ ∞ Φ Φ.source)
    {y : E n} (hy : y ∈ Φ.source) : ContDiffAt ℝ ∞ Φ y :=
  h1.contDiffAt (Φ.open_source.mem_nhds hy)

theorem chart_symm_at (Φ : OpenPartialHomeomorph (E n) (E n))
    (h2 : ContDiffOn ℝ ∞ Φ.symm Φ.target) {y : E n} (hy : y ∈ Φ.target) :
    ContDiffAt ℝ ∞ Φ.symm y :=
  h2.contDiffAt (Φ.open_target.mem_nhds hy)

theorem chart_inv (Φ : OpenPartialHomeomorph (E n) (E n)) (h1 : ContDiffOn ℝ ∞ Φ Φ.source)
    (h2 : ContDiffOn ℝ ∞ Φ.symm Φ.target) {y : E n} (hy : y ∈ Φ.source) :
    (∀ v, fderiv ℝ Φ.symm (Φ y) (fderiv ℝ Φ y v) = v) ∧
    (∀ v, fderiv ℝ Φ y (fderiv ℝ Φ.symm (Φ y) v) = v) := by
  have a := ((chart_at Φ h1 hy).differentiableAt (by simp)).hasFDerivAt
  have b := ((chart_symm_at Φ h2 (Φ.map_source hy)).differentiableAt (by simp)).hasFDerivAt
  constructor
  · intro v
    have c := b.comp y a
    have e : Φ.symm ∘ Φ =ᶠ[𝓝 y] id := by
      filter_upwards [Φ.open_source.mem_nhds hy] with z hz using Φ.left_inv hz
    have := c.unique ((hasFDerivAt_id y).congr_of_eventuallyEq e)
    simpa using DFunLike.congr_fun this v
  · intro v
    have a' : HasFDerivAt Φ (fderiv ℝ Φ y) (Φ.symm (Φ y)) := by rwa [Φ.left_inv hy]
    have c := a'.comp (Φ y) b
    have e : Φ ∘ Φ.symm =ᶠ[𝓝 (Φ y)] id := by
      filter_upwards [Φ.open_target.mem_nhds (Φ.map_source hy)] with z hz using Φ.right_inv hz
    have := c.unique ((hasFDerivAt_id (Φ y)).congr_of_eventuallyEq e)
    simpa using DFunLike.congr_fun this v

theorem tangent_mem {S : OrientedSet n d} (y : S.carrier) (h : Loc S y.1) (c : ℝ → E n) (v : E n)
    (hc : HasDerivAt c v 0) (c0 : c 0 = y.1) (hS : ∀ᶠ u in 𝓝 (0 : ℝ), c u ∈ S.carrier) :
    v ∈ S.tangent y := by
  obtain ⟨Φ, h0, h1, h2, P, oP, hP, hSP, ho⟩ := h
  have a := ((chart_at Φ h1 h0).differentiableAt (by simp)).hasFDerivAt
  have b : HasDerivAt (fun u => Φ (c u)) (fderiv ℝ Φ y.1 v) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := Φ) 0 (by rwa [c0]) hc
  have m := deriv_mem P _ _ b (by
    have : ∀ᶠ u in 𝓝 (0 : ℝ), c u ∈ Φ.source :=
      hc.continuousAt.eventually_mem (Φ.open_source.mem_nhds (by rwa [c0]))
    filter_upwards [hS, this] with u hu hu'
    exact (hSP.subset ⟨hu, hu'⟩).2)
  obtain ⟨e, he, -⟩ := ho y h0
  obtain ⟨w, hw⟩ := e.surjective ⟨_, m⟩
  have h3 : fderiv ℝ Φ y.1 w = fderiv ℝ Φ y.1 v := by rw [← he, hw]
  have h4 := congrArg (fderiv ℝ Φ.symm (Φ y.1)) h3
  rw [(chart_inv Φ h1 h2 h0).1, (chart_inv Φ h1 h2 h0).1] at h4
  rw [← h4]
  exact w.2

theorem partial_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : ℝ × E n → F}
    (h : ContDiff ℝ ∞ ψ) (s : ℝ) (z : E n) :
    HasDerivAt (fun s => ψ (s, z)) (fderiv ℝ ψ (s, z) (1, 0)) s :=
  HasFDerivAt.comp_hasDerivAt (l := ψ) s ((h.differentiable (by simp)) (s, z)).hasFDerivAt
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s z))

theorem push_local {S : OrientedSet n d} (x₀ : S.carrier) (h : Loc S x₀.1) (v₀ : E n)
    (hv : v₀ ∈ S.tangent x₀) (hp : 0 < inner ℝ x₀.1 v₀) :
    ∃ ψ : ℝ × E n → E n, ContDiff ℝ ∞ ψ ∧ (∀ x, ψ (0, x) = x) ∧
      (∀ s z, ψ (s, z) ∈ S.carrier ↔ z ∈ S.carrier) ∧
      (∀ z, 0 ≤ inner ℝ z (fderiv ℝ ψ (0, z) (1, 0))) ∧
      0 < inner ℝ x₀.1 (fderiv ℝ ψ (0, x₀.1) (1, 0)) := by
  classical
  obtain ⟨Φ, h0, h1, h2, P, oP, hP, hSP, ho⟩ := h
  set p := fderiv ℝ Φ x₀.1 v₀ with hpdef
  have pP : p ∈ P := by
    obtain ⟨e, he, -⟩ := ho x₀ h0
    rw [hpdef, ← he ⟨v₀, hv⟩]
    exact (e _).2
  set W : E n → E n := fun z => fderiv ℝ Φ.symm (Φ z) p with hW
  have Wx : W x₀.1 = v₀ := (chart_inv Φ h1 h2 h0).1 v₀
  have Wc : ContinuousAt W x₀.1 := by
    have a : ContinuousAt (fun z => fderiv ℝ Φ.symm (Φ z)) x₀.1 :=
      ContinuousAt.comp (g := fderiv ℝ Φ.symm)
        ((chart_symm_at Φ h2 (Φ.map_source h0)).fderiv_right (m := 0) (by simp)).continuousAt
        (chart_at Φ h1 h0).continuousAt
    exact a.clm_apply continuousAt_const
  have N1 : ∀ᶠ q : ℝ × E n in 𝓝 (0, x₀.1), 0 < inner ℝ q.2 (W q.2) := by
    have : ContinuousAt (fun q : ℝ × E n => inner ℝ q.2 (W q.2)) (0, x₀.1) :=
      continuousAt_snd.inner (ContinuousAt.comp_of_eq (g := W) Wc continuousAt_snd rfl)
    exact this.eventually_const_lt (by simpa [Wx] using hp)
  have N2 : ∀ᶠ q : ℝ × E n in 𝓝 (0, x₀.1), q.2 ∈ Φ.source :=
    continuousAt_snd.eventually_mem (Φ.open_source.mem_nhds h0)
  have N3 : ∀ᶠ q : ℝ × E n in 𝓝 (0, x₀.1), Φ q.2 + q.1 • p ∈ Φ.target := by
    have : ContinuousAt (fun q : ℝ × E n => Φ q.2 + q.1 • p) (0, x₀.1) :=
      (ContinuousAt.comp_of_eq (g := Φ) (chart_at Φ h1 h0).continuousAt continuousAt_snd rfl).add
        (continuousAt_fst.smul continuousAt_const)
    exact this.eventually_mem (Φ.open_target.mem_nhds (by simpa using Φ.map_source h0))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (N1.and (N2.and N3))
  obtain ⟨χ, χ3, -, χ1, χ4, χ5⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (ball_mem_nhds ((0 : ℝ), x₀.1) hδ)
  have hball' : ∀ s z, (s, z) ∈ tsupport χ → (0 < inner ℝ z (W z)) ∧ z ∈ Φ.source ∧
      ∀ c ∈ Icc (0 : ℝ) 1, Φ z + (c * s) • p ∈ Φ.target := by
    intro s z hs
    have h3 := χ3 hs
    refine ⟨(hball _ h3).1, (hball _ h3).2.1, fun c hc => ?_⟩
    refine (hball (c * s, z) ?_).2.2
    rw [mem_ball, Prod.dist_eq] at h3 ⊢
    refine lt_of_le_of_lt (max_le_max ?_ le_rfl) h3
    simp only [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hc.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hc.2
  have χI : ∀ q, χ q ∈ Icc (0 : ℝ) 1 := fun q => χ4 ⟨q, rfl⟩
  have χz : ∀ q ∉ tsupport χ, χ q = 0 := fun q => image_eq_zero_of_notMem_tsupport
  have tgt : ∀ s z, z ∈ Φ.source → Φ z + (χ (s, z) * s) • p ∈ Φ.target := by
    intro s z hz
    by_cases hs : (s, z) ∈ tsupport χ
    · exact (hball' s z hs).2.2 _ (χI _)
    · simpa [χz _ hs] using Φ.map_source hz
  set ψ : ℝ × E n → E n := fun q =>
    if q.2 ∈ Φ.source then Φ.symm (Φ q.2 + (χ q * q.1) • p) else q.2 with hψ
  have ψout : ∀ q ∉ tsupport χ, ψ q = q.2 := by
    intro q hq
    by_cases hz : q.2 ∈ Φ.source
    · simp [hψ, hz, χz q hq]
    · simp [hψ, hz]
  have ψev : ∀ q ∉ tsupport χ, ψ =ᶠ[𝓝 q] Prod.snd := by
    intro q hq
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hq] with q' hq' using ψout q' hq'
  have ψ0 : ∀ x, ψ (0, x) = x := by
    intro x
    by_cases hz : x ∈ Φ.source
    · simp [hψ, hz]
    · simp [hψ, hz]
  have ψs : ContDiff ℝ ∞ ψ := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q ∈ tsupport χ
    · have hz := (hball' q.1 q.2 hq).2.1
      have a : ContDiffAt ℝ ∞ (fun q : ℝ × E n => Φ.symm (Φ q.2 + (χ q * q.1) • p)) q := by
        refine ContDiffAt.comp (g := Φ.symm) q (chart_symm_at Φ h2 (tgt q.1 q.2 hz)) ?_
        exact (ContDiffAt.comp (g := Φ) q (chart_at Φ h1 hz) contDiffAt_snd).add
          ((χ1.contDiffAt.mul contDiffAt_fst).smul contDiffAt_const)
      refine a.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually_mem (Φ.open_source.mem_nhds hz)] with q' hq'
      simp only [hψ, if_pos hq']
    · exact contDiffAt_snd.congr_of_eventuallyEq (ψev q hq)
  have ψd : ∀ z, inner ℝ z (fderiv ℝ ψ (0, z) (1, 0)) = χ (0, z) * inner ℝ z (W z) := by
    intro z
    have a := partial_deriv ψs 0 z
    by_cases hq : ((0 : ℝ), z) ∈ tsupport χ
    · have hz := (hball' 0 z hq).2.1
      have b1 : HasDerivAt (fun s : ℝ => χ (s, z) * s) (χ (0, z)) 0 := by
        exact ((partial_deriv χ1 0 z).mul (hasDerivAt_id (0 : ℝ))).congr_deriv (by simp)
      have b2 : HasDerivAt (fun s : ℝ => Φ z + (χ (s, z) * s) • p) (χ (0, z) • p) 0 :=
        (b1.smul_const p).const_add _
      have b3 := ((chart_symm_at Φ h2 (Φ.map_source hz)).differentiableAt (by simp)).hasFDerivAt
      have b4 : HasDerivAt (fun s : ℝ => Φ.symm (Φ z + (χ (s, z) * s) • p))
          (fderiv ℝ Φ.symm (Φ z) (χ (0, z) • p)) 0 :=
        HasFDerivAt.comp_hasDerivAt (l := Φ.symm) 0 (by simpa using b3) b2
      have b5 : (fun s : ℝ => ψ (s, z)) = fun s : ℝ => Φ.symm (Φ z + (χ (s, z) * s) • p) := by
        ext1 s
        simp only [hψ, if_pos hz]
      rw [b5] at a
      rw [a.unique b4, map_smul, inner_smul_right]
    · have b : (fun s : ℝ => ψ (s, z)) =ᶠ[𝓝 0] fun _ => z :=
        (Continuous.tendsto' (by fun_prop : Continuous fun s : ℝ => (s, z)) 0 (0, z) rfl).eventually
          (ψev _ hq)
      rw [a.unique ((hasDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq b), χz _ hq]
      simp
  refine ⟨ψ, ψs, ψ0, ?_, ?_, ?_⟩
  · intro s z
    by_cases hz : z ∈ Φ.source
    · have t := tgt s z hz
      have e : ψ (s, z) = Φ.symm (Φ z + (χ (s, z) * s) • p) := by simp only [hψ, if_pos hz]
      have m1 : ψ (s, z) ∈ Φ.source := by rw [e]; exact Φ.map_target t
      have m2 : Φ (ψ (s, z)) = Φ z + (χ (s, z) * s) • p := by rw [e]; exact Φ.right_inv t
      have m3 : ∀ y ∈ Φ.source, y ∈ S.carrier ↔ Φ y ∈ P := by
        intro y hy
        constructor
        · intro h; exact (hSP.subset ⟨h, hy⟩).2
        · intro h; exact (hSP.superset ⟨hy, h⟩).1
      rw [m3 _ m1, m3 _ hz, m2]
      exact Submodule.add_mem_iff_left _ (P.smul_mem _ pP)
    · simp [hψ, hz]
  · intro z
    rw [ψd]
    by_cases hq : ((0 : ℝ), z) ∈ tsupport χ
    · exact mul_nonneg (χI _).1 (hball' 0 z hq).1.le
    · simp [χz _ hq]
  · rw [ψd, χ5, one_mul, Wx]
    exact hp

theorem push_compact {S : OrientedSet n d} (K : Set (E n)) (hK : IsCompact K)
    (hKS : K ⊆ S.carrier) (hloc : ∀ x ∈ K, Loc S x)
    (hv : ∀ x : S.carrier, x.1 ∈ K → ∃ v ∈ S.tangent x, 0 < inner ℝ x.1 v) :
    ∃ ψ : ℝ × E n → E n, ContDiff ℝ ∞ ψ ∧ (∀ x, ψ (0, x) = x) ∧
      (∀ s z, ψ (s, z) ∈ S.carrier ↔ z ∈ S.carrier) ∧
      (∀ z, 0 ≤ inner ℝ z (fderiv ℝ ψ (0, z) (1, 0))) ∧
      ∀ z ∈ K, 0 < inner ℝ z (fderiv ℝ ψ (0, z) (1, 0)) := by
  refine hK.induction_on (p := fun K => ∃ ψ : ℝ × E n → E n, ContDiff ℝ ∞ ψ ∧
      (∀ x, ψ (0, x) = x) ∧ (∀ s z, ψ (s, z) ∈ S.carrier ↔ z ∈ S.carrier) ∧
      (∀ z, 0 ≤ inner ℝ z (fderiv ℝ ψ (0, z) (1, 0))) ∧
      ∀ z ∈ K, 0 < inner ℝ z (fderiv ℝ ψ (0, z) (1, 0))) ?_ ?_ ?_ ?_
  · refine ⟨Prod.snd, contDiff_snd, fun _ => rfl, fun _ _ => Iff.rfl, fun z => ?_, by simp⟩
    rw [fderiv_snd]; simp
  · rintro s t hst ⟨ψ, a, b, c, d, e⟩
    exact ⟨ψ, a, b, c, d, fun z hz => e z (hst hz)⟩
  · rintro s t ⟨ψ, a, b, c, d, e⟩ ⟨ψ', a', b', c', d', e'⟩
    have hs : ContDiff ℝ ∞ fun q : ℝ × E n => ψ (q.1, ψ' q) := a.comp (contDiff_fst.prodMk a')
    have key : ∀ z, fderiv ℝ (fun q : ℝ × E n => ψ (q.1, ψ' q)) (0, z) (1, 0) =
        fderiv ℝ ψ (0, z) (1, 0) + fderiv ℝ ψ' (0, z) (1, 0) := by
      intro z
      have h1 := partial_deriv hs 0 z
      have h2 : HasDerivAt (fun s : ℝ => ψ (s, ψ' (s, z)))
          (fderiv ℝ ψ (0, ψ' (0, z)) (1, fderiv ℝ ψ' (0, z) (1, 0))) 0 :=
        HasFDerivAt.comp_hasDerivAt (l := ψ) (0 : ℝ)
          ((a.differentiable (by simp)) (0, ψ' (0, z))).hasFDerivAt
          ((hasDerivAt_id (0 : ℝ)).prodMk (partial_deriv a' 0 z))
      have h3 : ∀ v, fderiv ℝ ψ (0, z) (0, v) = v := by
        intro v
        have h4 : HasFDerivAt (fun x : E n => ψ (0, x))
            (fderiv ℝ ψ (0, z) ∘L ContinuousLinearMap.inr ℝ ℝ (E n)) z :=
          HasFDerivAt.comp (g := ψ) z ((a.differentiable (by simp)) (0, z)).hasFDerivAt
            (hasFDerivAt_prodMk_right (0 : ℝ) z)
        have h5 : (fun x : E n => ψ (0, x)) = id := by ext1 x; exact b x
        rw [h5] at h4
        simpa using (DFunLike.congr_fun (h4.unique (hasFDerivAt_id z)) v)
      rw [h1.unique h2, b' z]
      conv_rhs => rw [← h3 (fderiv ℝ ψ' (0, z) (1, 0)), ← map_add]
      simp
    refine ⟨fun q => ψ (q.1, ψ' q), hs, fun x => by simp [b, b'], fun s z => ?_, fun z => ?_, ?_⟩
    · exact (c _ _).trans (c' _ _)
    · rw [key, inner_add_right]
      exact add_nonneg (d z) (d' z)
    · rintro z (hz | hz)
      · rw [key, inner_add_right]
        exact add_pos_of_pos_of_nonneg (e z hz) (d' z)
      · rw [key, inner_add_right]
        exact add_pos_of_nonneg_of_pos (d z) (e' z hz)
  · intro x hx
    obtain ⟨v, hv1, hv2⟩ := hv ⟨x, hKS hx⟩ hx
    obtain ⟨ψ, a, b, c, d, e⟩ := push_local ⟨x, hKS hx⟩ (hloc x hx) v hv1 hv2
    refine ⟨{z | 0 < inner ℝ z (fderiv ℝ ψ (0, z) (1, 0))}, mem_nhdsWithin_of_mem_nhds ?_,
      ψ, a, b, c, d, fun z hz => hz⟩
    refine IsOpen.mem_nhds (isOpen_lt continuous_const ?_) e
    have h1 : Continuous fun z : E n => fderiv ℝ ψ (0, z) (1, 0) :=
      ((a.continuous_fderiv (by simp)).comp
        (by fun_prop : Continuous fun z : E n => ((0 : ℝ), z))).clm_apply continuous_const
    exact continuous_id.inner h1

theorem slice_deriv {φ : ℝ × E n → E n} (hφ : ContDiff ℝ ∞ φ) (t : ℝ) (x : E n) :
    HasFDerivAt (fun y => φ (t, y)) (fderiv ℝ φ (t, x) ∘L ContinuousLinearMap.inr ℝ ℝ (E n)) x :=
  HasFDerivAt.comp (g := φ) x ((hφ.differentiable (by simp)) (t, x)).hasFDerivAt
    (hasFDerivAt_prodMk_right t x)

theorem slice_deriv_zero {φ : ℝ × E n → E n} (hφ : ContDiff ℝ ∞ φ) (φ0 : ∀ x, φ (0, x) = x)
    (x : E n) : fderiv ℝ φ (0, x) ∘L ContinuousLinearMap.inr ℝ ℝ (E n) =
      ContinuousLinearMap.id ℝ (E n) := by
  have h := slice_deriv hφ 0 x
  have h5 : (fun x : E n => φ (0, x)) = id := by ext1 x; exact φ0 x
  rw [h5] at h
  exact h.unique (hasFDerivAt_id x)

theorem orient_ev (S : OrientedSet n d) (φ : ℝ × E n → E n) (hφ : ContDiff ℝ ∞ φ)
    (φ0 : ∀ x, φ (0, x) = x) (hS : ∀ t, ∀ x ∈ S.carrier, φ (t, x) ∈ S.carrier)
    (C : Set (E n)) (hC : IsCompact C) (hloc : ∀ x ∈ C, Loc S x) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ C, ∀ (hx : x ∈ S.carrier) (hy : φ (t, x) ∈ S.carrier),
      MapsOriented (fderiv ℝ (fun y => φ (t, y)) x) (S.orient ⟨x, hx⟩)
        (S.orient ⟨φ (t, x), hy⟩) := by
  refine hC.eventually_forall_of_forall_eventually fun x₀ hx₀ => ?_
  obtain ⟨Φ, h0, h1, h2, P, oP, hP, hSP, ho⟩ := hloc x₀ hx₀
  set A : ℝ × E n → (E n →L[ℝ] E n) := fun q =>
    (fderiv ℝ Φ (φ q)) ∘L ((fderiv ℝ φ q ∘L ContinuousLinearMap.inr ℝ ℝ (E n)) ∘L
      fderiv ℝ Φ.symm (Φ q.2)) with hA
  have c1 : ContinuousAt (fun q => fderiv ℝ Φ (φ q)) (0, x₀) :=
    ContinuousAt.comp_of_eq (g := fderiv ℝ Φ)
      ((chart_at Φ h1 h0).fderiv_right (m := 0) (by simp)).continuousAt
      hφ.continuous.continuousAt (φ0 x₀)
  have c2' : ContinuousAt (fun z => fderiv ℝ Φ.symm (Φ z)) x₀ :=
    ContinuousAt.comp (g := fderiv ℝ Φ.symm)
      ((chart_symm_at Φ h2 (Φ.map_source h0)).fderiv_right (m := 0) (by simp)).continuousAt
      (chart_at Φ h1 h0).continuousAt
  have c2 : ContinuousAt (fun q : ℝ × E n => fderiv ℝ Φ.symm (Φ q.2)) (0, x₀) :=
    ContinuousAt.comp_of_eq (g := fun z => fderiv ℝ Φ.symm (Φ z)) c2' continuousAt_snd rfl
  have c3 : Continuous fun q => fderiv ℝ φ q := hφ.continuous_fderiv (by simp)
  have Ac : ContinuousAt A (0, x₀) :=
    c1.clm_comp ((c3.continuousAt.clm_comp continuousAt_const).clm_comp c2)
  have A0 : ∀ v, A (0, x₀) v = v := by
    intro v
    simp only [hA, slice_deriv_zero hφ φ0, φ0]
    simpa using (chart_inv Φ h1 h2 h0).2 v
  set a : ℝ × E n → (P →L[ℝ] P) := fun q =>
    P.orthogonalProjectionOnto ∘L (A q ∘L P.subtypeL) with ha
  have ac : ContinuousAt a (0, x₀) :=
    continuousAt_const.clm_comp (Ac.clm_comp continuousAt_const)
  have a0 : a (0, x₀) = ContinuousLinearMap.id ℝ P := by
    ext1 p
    simp only [ha, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, A0]
    simp
  have e1 : ∀ᶠ q in 𝓝 ((0 : ℝ), x₀), 0 < (a q).det := by
    have : ContinuousAt (fun q => (a q).det) (0, x₀) :=
      ContinuousAt.comp (g := fun f : P →L[ℝ] P => f.det)
        ContinuousLinearMap.continuous_det.continuousAt ac
    refine this.eventually_const_lt ?_
    change 0 < (a (0, x₀)).det
    rw [a0]
    simp [ContinuousLinearMap.det]
  have e2 : ∀ᶠ q : ℝ × E n in 𝓝 (0, x₀), q.2 ∈ Φ.source :=
    continuousAt_snd.eventually_mem (Φ.open_source.mem_nhds h0)
  have e3 : ∀ᶠ q in 𝓝 ((0 : ℝ), x₀), φ q ∈ Φ.source :=
    hφ.continuous.continuousAt.eventually_mem (Φ.open_source.mem_nhds (by rwa [φ0]))
  filter_upwards [e1, e2, e3] with q q1 q2 q3
  obtain ⟨t, x⟩ := q
  intro hx hy
  simp only at q2
  have AP : ∀ p ∈ P, A (t, x) p ∈ P := by
    intro p hp
    have b1 : HasDerivAt (fun u : ℝ => Φ x + u • p) p 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add (Φ x)
    have b2 : HasDerivAt (fun u : ℝ => Φ.symm (Φ x + u • p)) (fderiv ℝ Φ.symm (Φ x) p) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := Φ.symm) 0 (by
        simpa using ((chart_symm_at Φ h2 (Φ.map_source q2)).differentiableAt
          (by simp)).hasFDerivAt) b1
    have b3 : HasDerivAt (fun u : ℝ => φ (t, Φ.symm (Φ x + u • p)))
        ((fderiv ℝ φ (t, x) ∘L ContinuousLinearMap.inr ℝ ℝ (E n)) (fderiv ℝ Φ.symm (Φ x) p)) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := fun y => φ (t, y)) 0 (by
        simpa [Φ.left_inv q2] using slice_deriv hφ t x) b2
    have b4 : HasDerivAt (fun u : ℝ => Φ (φ (t, Φ.symm (Φ x + u • p)))) (A (t, x) p) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := Φ) (l' := fderiv ℝ Φ (φ (t, x))) 0 (by
        simpa [Φ.left_inv q2] using ((chart_at Φ h1 q3).differentiableAt
          (by simp)).hasFDerivAt) b3
    refine deriv_mem P _ _ b4 ?_
    have m1 : ∀ᶠ u : ℝ in 𝓝 0, Φ x + u • p ∈ Φ.target :=
      b1.continuousAt.eventually_mem (Φ.open_target.mem_nhds (by simpa using Φ.map_source q2))
    have m2 : ∀ᶠ u : ℝ in 𝓝 0, φ (t, Φ.symm (Φ x + u • p)) ∈ Φ.source :=
      b3.continuousAt.eventually_mem (Φ.open_source.mem_nhds (by simpa [Φ.left_inv q2] using q3))
    have xP : Φ x ∈ P := (hSP.subset ⟨hx, q2⟩).2
    filter_upwards [m1, m2] with u u1 u2
    have s1 : Φ.symm (Φ x + u • p) ∈ S.carrier := by
      refine (hSP.superset ⟨Φ.map_target u1, ?_⟩).1
      change Φ (Φ.symm (Φ x + u • p)) ∈ P
      rw [Φ.right_inv u1]
      exact P.add_mem xP (P.smul_mem _ hp)
    exact (hSP.subset ⟨hS t _ s1, u2⟩).2
  have aeq : ∀ p : P, (a (t, x) p : E n) = A (t, x) p := by
    intro p
    simp only [ha, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    have := P.orthogonalProjectionOnto_mem_subspace_eq_self ⟨A (t, x) p, AP p p.2⟩
    exact congrArg Subtype.val this
  have M1 : MapsOriented (A (t, x)) oP oP := by
    refine ⟨LinearMap.equivOfDetNeZero (a (t, x) : P →ₗ[ℝ] P) (ne_of_gt q1), fun v => aeq v, ?_⟩
    refine (Orientation.map_eq_iff_det_pos oP _ (by simp [hP])).2 ?_
    exact q1
  have M2 := mo_comp (ho ⟨x, hx⟩ q2) M1
  refine mo_cancel (B := fderiv ℝ Φ (φ (t, x))) (o'' := oP) ?_ (ho ⟨φ (t, x), hy⟩ q3) ?_
  · convert M2 using 1
    ext1 v
    simp only [hA, ContinuousLinearMap.comp_apply, (chart_inv Φ h1 h2 q2).1,
      (slice_deriv hφ t x).fderiv]
  · intro v w hvw
    have := congrArg (fderiv ℝ Φ.symm (Φ (φ (t, x)))) hvw
    rwa [(chart_inv Φ h1 h2 q3).1, (chart_inv Φ h1 h2 q3).1] at this

theorem transverse_of {T : Submodule ℝ (E n)} {x u : E n} (hu : u ∈ T) (h : inner ℝ x u ≠ 0) :
    T ⊔ (Submodule.span ℝ {x})ᗮ = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have : z = (inner ℝ x z / inner ℝ x u) • u + (z - (inner ℝ x z / inner ℝ x u) • u) := by abel
  rw [this]
  refine Submodule.add_mem_sup (T.smul_mem _ hu) ?_
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right]
  field_simp
  simp

theorem of_transverse {T : Submodule ℝ (E n)} {x : E n} (hx : x ≠ 0)
    (h : T ⊔ (Submodule.span ℝ {x})ᗮ = ⊤) : ∃ v ∈ T, 0 < inner ℝ x v := by
  by_contra hc
  push Not at hc
  have h1 : T ≤ (Submodule.span ℝ {x})ᗮ := by
    intro v hv
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    have a := hc v hv
    have b := hc (-v) (T.neg_mem hv)
    rw [inner_neg_right] at b
    linarith
  rw [sup_eq_right.2 h1] at h
  have : x ∈ (Submodule.span ℝ {x})ᗮ := by rw [h]; trivial
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
  exact hx (inner_self_eq_zero.1 this)

theorem cover (M : ProperSubmanifold n d) : ∃ r : ℝ, 0 < r ∧ M.TransverseToSphere r := by
  by_cases h : (0 : E n) ∈ M.carrier
  · obtain ⟨Φ, h0, h1, h2, P, oP, hP, hSP, ho⟩ := loc_of_univ M.smooth h
    set w : E n → E n := fun x => fderiv ℝ Φ.symm (Φ x) (Φ x - Φ 0) with hw
    have a1 : HasFDerivAt (fun x => Φ x - Φ 0) (fderiv ℝ Φ 0) 0 :=
      (((chart_at Φ h1 h0).differentiableAt (by simp)).hasFDerivAt).sub_const _
    have a2 : DifferentiableAt ℝ (fun x => fderiv ℝ Φ.symm (Φ x)) 0 :=
      DifferentiableAt.comp (g := fderiv ℝ Φ.symm) 0
        (((chart_symm_at Φ h2 (Φ.map_source h0)).fderiv_right (m := ∞)
          (by simp)).differentiableAt (by simp))
        ((chart_at Φ h1 h0).differentiableAt (by simp))
    have a3 : HasFDerivAt w (ContinuousLinearMap.id ℝ (E n)) 0 := by
      have := a2.hasFDerivAt.clm_apply a1
      refine this.congr_fderiv ?_
      ext1 v
      simp [(chart_inv Φ h1 h2 h0).1]
    have a4 := a3.isLittleO.def (c := 1 / 2) (by norm_num)
    have a5 : ∀ᶠ x in 𝓝 (0 : E n), x ∈ Φ.source := Φ.open_source.mem_nhds h0
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (a4.and a5)
    refine ⟨ε / 2, by positivity, fun x hx => ?_⟩
    obtain ⟨b1, b2⟩ := hb x.1 (by rw [mem_ball_zero_iff, hx]; linarith)
    have w0 : w 0 = 0 := by simp [hw]
    simp only [w0, sub_zero, ContinuousLinearMap.id_apply] at b1
    have hwT : w x.1 ∈ M.tangent x := by
      obtain ⟨e, he, -⟩ := ho x b2
      have m : Φ x.1 - Φ 0 ∈ P :=
        P.sub_mem (hSP.subset ⟨x.2, b2⟩).2 (hSP.subset ⟨h, h0⟩).2
      obtain ⟨v, hv⟩ := e.surjective ⟨_, m⟩
      have h3 : fderiv ℝ Φ x.1 v = Φ x.1 - Φ 0 := by rw [← he, hv]
      have h4 : w x.1 = v := by simp only [hw]; rw [← h3, (chart_inv Φ h1 h2 b2).1]
      rw [h4]; exact v.2
    refine transverse_of hwT (ne_of_gt ?_)
    have c1 : inner ℝ x.1 (w x.1) = ‖x.1‖ ^ 2 + inner ℝ x.1 (w x.1 - x.1) := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
    have c2 := abs_real_inner_le_norm x.1 (w x.1 - x.1)
    have c3 := neg_abs_le (inner ℝ x.1 (w x.1 - x.1))
    have c4 : 0 < ‖x.1‖ := by rw [hx]; positivity
    have c5 : ‖x.1‖ * ‖w x.1 - x.1‖ ≤ ‖x.1‖ * (1 / 2 * ‖x.1‖) := by gcongr
    rw [c1]
    nlinarith
  · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 M.isClosed.isOpen_compl 0 h
    refine ⟨ε / 2, by positivity, fun x hx => ?_⟩
    exact absurd x.2 (hb (by rw [mem_ball_zero_iff, hx]; linarith))


theorem restriction {r r' : ℝ} (hr : 0 < r) (hrr : r < r') (N₀ : NeatSubmanifold n d r')
    (hT : N₀.TransverseToSphere r) (Fam : ℝ × E n → E n) (hF : ContDiff ℝ ∞ Fam)
    (F0 : ∀ x, Fam (0, x) = x) :
    ∃ G : ℝ × E n → E n, ContDiff ℝ ∞ G ∧ (∀ x, G (0, x) = x) ∧
      (∃ C : Set (E n), IsCompact C ∧ ∀ t, ∀ x ∉ C, G (t, x) = x) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ N : NeatSubmanifold n d r',
        IsImage (fun x => Fam (t, x)) N₀.toOrientedSet N.toOrientedSet →
        N.TransverseToSphere r ∧
        IsImage (fun x => G (t, x)) (N₀.toOrientedSet.restrict (closedBall 0 r))
          (N.toOrientedSet.restrict (closedBall 0 r)) := by
  set S := N₀.toOrientedSet with hS
  have Sc : IsCompact S.carrier := N₀.isCompact
  have hloc : ∀ x ∈ S.carrier, ‖x‖ < r' → Loc S x := fun x hx h => loc_of_ball N₀.smooth hx h
  set K : Set (E n) := S.carrier ∩ {x | ‖x‖ = r} with hK
  have Kc : IsCompact K := Sc.inter_right (isClosed_eq continuous_norm continuous_const)
  obtain ⟨ψ, ψs, ψ0, ψS, -, ψK⟩ := push_compact (S := S) K Kc inter_subset_left
    (fun x hx => hloc x hx.1 (by have := hx.2; simp only [mem_ofPred_eq] at this; linarith))
    (fun x hx => of_transverse (by
      intro h
      have := hx.2
      simp only [mem_ofPred_eq, h, norm_zero] at this
      linarith) (hT x hx.2))
  set w : E n → E n := fun z => fderiv ℝ ψ (0, z) (1, 0) with hw
  have wc : Continuous w :=
    ((ψs.continuous_fderiv (by simp)).comp
        (by fun_prop : Continuous fun z : E n => ((0 : ℝ), z))).clm_apply continuous_const
  have wT : ∀ z : S.carrier, ‖z.1‖ < r' → w z.1 ∈ S.tangent z := by
    intro z hz
    exact tangent_mem z (hloc z z.2 hz) (fun s => ψ (s, z)) _ (partial_deriv ψs 0 z.1) (ψ0 _)
      (Eventually.of_forall fun s => (ψS s z).2 z.2)
  -- solve for the correction
  set H : (ℝ × E n) × ℝ → ℝ := fun u => ‖Fam (u.1.1, ψ (u.2, u.1.2))‖ ^ 2 - ‖u.1.2‖ ^ 2 with hH
  have Hs : ContDiff ℝ ∞ H := by
    refine ContDiff.sub (ContDiff.norm_sq ℝ ?_) (ContDiff.norm_sq ℝ (by fun_prop))
    exact hF.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (ψs.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))))
  have H0 : ∀ x, H ((0, x), 0) = 0 := by intro x; simp [hH, F0, ψ0]
  have Hd : ∀ x ∈ K, 0 < fderiv ℝ H ((0, x), 0) ((0, 0), 1) := by
    intro x hx
    have a1 : HasDerivAt (fun s => H ((0, x), s)) (fderiv ℝ H ((0, x), 0) ((0, 0), 1)) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := H) (0 : ℝ)
        ((Hs.differentiable (by simp)) ((0, x), 0)).hasFDerivAt
        ((hasDerivAt_const (0 : ℝ) ((0 : ℝ), x)).prodMk (hasDerivAt_id (0 : ℝ)))
    have a2 : HasDerivAt (fun s => H ((0, x), s)) (2 * inner ℝ (ψ (0, x)) (w x)) 0 := by
      have := ((partial_deriv ψs 0 x).norm_sq).sub_const (‖x‖ ^ 2)
      simpa only [hH, F0] using this
    rw [a1.unique a2, ψ0]
    exact mul_pos two_pos (ψK x hx)
  obtain ⟨σ, σs, σ0, ⟨Cσ, Cσc, σC⟩, σH⟩ := ift_compact H Hs K Kc H0 Hd
  set φ : ℝ × E n → E n := fun q => ψ (σ q, q.2) with hφ
  have φs : ContDiff ℝ ∞ φ := ψs.comp (σs.prodMk contDiff_snd)
  have φ0 : ∀ x, φ (0, x) = x := by intro x; simp [hφ, σ0, ψ0]
  have φC : ∀ t, ∀ x ∉ Cσ, φ (t, x) = x := by intro t x hx; simp [hφ, σC t x hx, ψ0]
  have φS : ∀ t x, φ (t, x) ∈ S.carrier ↔ x ∈ S.carrier := fun t x => ψS _ _
  set G₀ : ℝ × E n → E n := fun q => Fam (q.1, φ q) with hG₀
  have G₀s : ContDiff ℝ ∞ G₀ := hF.comp (contDiff_fst.prodMk φs)
  have G₀0 : ∀ x, G₀ (0, x) = x := by intro x; simp [hG₀, φ0, F0]
  have G₀c : ∀ x, Tendsto (fun q => ‖G₀ q‖) (𝓝 ((0 : ℝ), x)) (𝓝 ‖x‖) := by
    intro x
    have := G₀s.continuous.norm.tendsto ((0 : ℝ), x)
    rwa [G₀0] at this
  -- a uniform neighbourhood on which norms are preserved
  obtain ⟨O, hO, hO1, hO2⟩ := eventually_nhdsSet_iff_exists.1 σH
  obtain ⟨U, W, hU, hW, h0U, hKW, hUW⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) Kc hO hO1
  have evW : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ W, ‖G₀ (t, x)‖ = ‖x‖ := by
    filter_upwards [hU.mem_nhds (h0U rfl)] with t ht x hx
    have := hO2 (t, x) (hUW ⟨ht, hx⟩)
    have h2 : ‖G₀ (t, x)‖ ^ 2 = ‖x‖ ^ 2 := sub_eq_zero.1 this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  have evD : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ (S.carrier ∩ {x | ‖x‖ ≤ r}) ∩ Wᶜ, ‖G₀ (t, x)‖ < r := by
    have c : IsCompact ((S.carrier ∩ {x | ‖x‖ ≤ r}) ∩ Wᶜ) :=
      (Sc.inter_right (isClosed_le continuous_norm continuous_const)).inter_right
        hW.isClosed_compl
    refine c.eventually_forall_of_forall_eventually fun x hx => ?_
    refine (G₀c x).eventually_lt_const (lt_of_le_of_ne hx.1.2 fun h => hx.2 (hKW ⟨hx.1.1, h⟩))
  have evE : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ (S.carrier ∩ {x | r ≤ ‖x‖}) ∩ Wᶜ, r < ‖G₀ (t, x)‖ := by
    have c : IsCompact ((S.carrier ∩ {x | r ≤ ‖x‖}) ∩ Wᶜ) :=
      (Sc.inter_right (isClosed_le continuous_const continuous_norm)).inter_right
        hW.isClosed_compl
    refine c.eventually_forall_of_forall_eventually fun x hx => ?_
    refine (G₀c x).eventually_const_lt
      (lt_of_le_of_ne hx.1.2 fun h => hx.2 (hKW ⟨hx.1.1, h.symm⟩))
  have evS : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z, ∃ x, φ (t, x) = z := by
    have := small_of_zero (fun q : ℝ × E n => φ q - q.2) (φs.sub contDiff_snd)
      (fun x => by simp [φ0]) Cσ Cσc (fun t x hx => by simp [φC t x hx]) 1
      (ε := 1 / 2) (by norm_num)
    filter_upwards [this] with t ht z
    obtain ⟨x, hx⟩ := near_id_surj (fun x => φ (t, x) - x)
      ((φs.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_id) ht z
    exact ⟨x, by simpa using hx⟩
  have evO := orient_ev S φ φs φ0 (fun t x hx => (φS t x).2 hx) (S.carrier ∩ {x | ‖x‖ ≤ r})
    (Sc.inter_right (isClosed_le continuous_norm continuous_const))
    (fun x hx => hloc x hx.1 (lt_of_le_of_lt hx.2 hrr))
  have evN : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, ‖φ (t, x)‖ < r' := by
    refine Kc.eventually_forall_of_forall_eventually fun x hx => ?_
    have := φs.continuous.norm.tendsto ((0 : ℝ), x)
    rw [φ0] at this
    have hx2 : ‖x‖ = r := hx.2
    exact this.eventually_lt_const (by rw [hx2]; exact hrr)
  set L : ℝ × E n → (E n →L[ℝ] E n) := fun q =>
    fderiv ℝ Fam (q.1, φ q) ∘L ContinuousLinearMap.inr ℝ ℝ (E n) with hL
  have evT : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, 0 < inner ℝ (G₀ (t, x)) (L (t, x) (w (φ (t, x)))) := by
    have Lc : Continuous L :=
      ((hF.continuous_fderiv (by simp)).comp
        (continuous_fst.prodMk φs.continuous)).clm_comp continuous_const
    have c : Continuous fun q => inner ℝ (G₀ q) (L q (w (φ q))) :=
      G₀s.continuous.inner (Lc.clm_apply (wc.comp φs.continuous))
    refine Kc.eventually_forall_of_forall_eventually fun x hx => ?_
    refine (c.tendsto ((0 : ℝ), x)).eventually_const_lt ?_
    simp only [G₀0, φ0, hL, slice_deriv_zero hF F0, ContinuousLinearMap.id_apply]
    exact ψK x hx
  -- cut off away from the big ball
  obtain ⟨χ, χ1, χ2, -, χ4⟩ := cutoff (isCompact_closedBall (0 : E n) r') isOpen_univ
    (subset_univ _)
  set G : ℝ × E n → E n := fun q => q.2 + χ q.2 • (G₀ q - q.2) with hG
  have Gs : ContDiff ℝ ∞ G :=
    contDiff_snd.add ((χ1.comp contDiff_snd).smul (G₀s.sub contDiff_snd))
  have GG : ∀ t, ∀ x ∈ S.carrier, (fun y => G (t, y)) =ᶠ[𝓝 x] fun y => G₀ (t, y) := by
    intro t x hx
    have := (eventually_nhdsSet_iff_forall.1 χ4) x (N₀.smooth.1 hx)
    filter_upwards [this] with y hy
    simp [hG, hy]
  refine ⟨G, Gs, fun x => by simp [hG, G₀0], ⟨tsupport χ, χ2.isCompact, fun t x hx => ?_⟩, ?_⟩
  · simp [hG, image_eq_zero_of_notMem_tsupport hx]
  filter_upwards [evW, evD, evE, evS, evO, evN, evT] with t tW tD tE tS tO tN tT N hN
  have Gt : ∀ x ∈ S.carrier, G (t, x) = Fam (t, φ (t, x)) := fun x hx => (GG t x hx).eq_of_nhds
  -- every point of `N` in the sphere comes from a point of `K`
  have pre : ∀ y ∈ N.carrier, ∃ x ∈ S.carrier, Fam (t, φ (t, x)) = y := by
    intro y hy
    rw [← hN.1] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨x, rfl⟩ := tS z
    exact ⟨x, (φS t x).1 hz, rfl⟩
  have le1 : ∀ x ∈ S.carrier, ‖x‖ ≤ r → ‖G₀ (t, x)‖ ≤ r := by
    intro x hx h
    by_cases hxW : x ∈ W
    · rwa [tW x hxW]
    · exact (tD x ⟨⟨hx, h⟩, hxW⟩).le
  have le2 : ∀ x ∈ S.carrier, ‖G₀ (t, x)‖ ≤ r → ‖x‖ ≤ r := by
    intro x hx h
    by_contra hc
    push Not at hc
    by_cases hxW : x ∈ W
    · rw [tW x hxW] at h; linarith
    · linarith [tE x ⟨⟨hx, hc.le⟩, hxW⟩]
  have le3 : ∀ x ∈ S.carrier, ‖G₀ (t, x)‖ = r → ‖x‖ = r := by
    intro x hx h
    have hle := le2 x hx h.le
    by_cases hxW : x ∈ W
    · rwa [tW x hxW] at h
    · linarith [tD x ⟨⟨hx, hle⟩, hxW⟩]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩ hyr
    obtain ⟨x, hx, rfl⟩ := pre y hy
    have hxK : x ∈ K := ⟨hx, le3 x hx hyr⟩
    have hz : φ (t, x) ∈ S.carrier := (φS t x).2 hx
    obtain ⟨e, he, -⟩ := hN.2 ⟨φ (t, x), hz⟩ ⟨_, hy⟩ rfl
    have hw1 := wT ⟨φ (t, x), hz⟩ (tN x hxK)
    refine transverse_of (u := L (t, x) (w (φ (t, x)))) ?_ (ne_of_gt (tT x hxK))
    have := he ⟨w (φ (t, x)), hw1⟩
    rw [(slice_deriv hF t _).fderiv] at this
    simp only [hL]
    rw [← this]
    exact (e _).2
  · ext y
    simp only [OrientedSet.restrict, mem_image, mem_inter_iff, mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨x, ⟨hx, hxr⟩, rfl⟩
      rw [Gt x hx]
      refine ⟨?_, le1 x hx hxr⟩
      rw [← hN.1]
      exact ⟨_, (φS t x).2 hx, rfl⟩
    · rintro ⟨hy, hyr⟩
      obtain ⟨x, hx, rfl⟩ := pre y hy
      exact ⟨x, ⟨hx, le2 x hx hyr⟩, Gt x hx⟩
  · rintro ⟨x, hx, hxr⟩ ⟨y, hy, hyr⟩ hxy
    have hxr' : ‖x‖ ≤ r := by simpa using hxr
    have hz : φ (t, x) ∈ S.carrier := (φS t x).2 hx
    have hxy' : Fam (t, φ (t, x)) = y := by rw [← Gt x hx]; exact hxy
    have m := mo_comp (tO x ⟨hx, hxr'⟩ hx hz) (hN.2 ⟨φ (t, x), hz⟩ ⟨y, hy⟩ hxy')
    have hder : fderiv ℝ (fun y => G (t, y)) x =
        fderiv ℝ (fun y => Fam (t, y)) (φ (t, x)) ∘L fderiv ℝ (fun y => φ (t, y)) x := by
      rw [(GG t x hx).fderiv_eq]
      exact (HasFDerivAt.comp (g := fun y => Fam (t, y)) x
        (slice_deriv hF t (φ (t, x))).differentiableAt.hasFDerivAt
        (slice_deriv φs t x).differentiableAt.hasFDerivAt).fderiv
    change MapsOriented (fderiv ℝ (fun y => G (t, y)) x) (S.orient ⟨x, hx⟩) (N.orient ⟨y, hy⟩)
    rw [hder]
    exact m

/-- Intersection of a submanifold of the ball of radius `r'` with a smaller ball. -/
def cutN {r r' : ℝ} (hrr : r ≤ r') (N : NeatSubmanifold n d r')
    (h : N.TransverseToSphere r) : NeatSubmanifold n d r where
  toOrientedSet := N.toOrientedSet.restrict (closedBall 0 r)
  isCompact := N.isCompact.inter_right isClosed_closedBall
  smooth := by
    refine ⟨inter_subset_right, fun x hx => ?_⟩
    obtain ⟨Φ, hxΦ, h1, h2, P, oP, hP, hS, ho⟩ := N.smooth.2 x hx.1
    refine ⟨Φ, hxΦ, h1, h2, P, oP, hP, ?_, fun y hy => ho ⟨y.1, y.2.1⟩ hy⟩
    ext y
    have h3 := Set.ext_iff.1 hS y
    have h4 : y ∈ closedBall (0 : E n) r → y ∈ closedBall (0 : E n) r' :=
      fun h => closedBall_subset_closedBall hrr h
    simp only [OrientedSet.restrict, mem_inter_iff] at h3 ⊢
    tauto
  transverse := fun x hx => h ⟨x.1, x.2.1⟩ hx

theorem open_cut {r r' : ℝ} (hr : 0 < r) (hrr : r < r') (V : Set (NeatSubmanifold n d r))
    (V' : Set (NeatSubmanifold n d r')) (hV : IsOpen V) (hV' : IsOpen V') :
    IsOpen {N | N ∈ V' ∧ ∃ h : N.TransverseToSphere r, cutN hrr.le N h ∈ V} := by
  rintro N₀ ⟨h1, hT, h2⟩
  obtain ⟨k', ε', hε', h'⟩ := hV' N₀ h1
  obtain ⟨k, ε, hε, h⟩ := hV _ h2
  by_contra hc
  push Not at hc
  obtain ⟨Fam, Fs, F0, hfr⟩ := special_curve
    (fun F => CloseToId k' ε' F ∧ ∃ N : NeatSubmanifold n d r',
      IsImage F N₀.toOrientedSet N.toOrientedSet ∧
      N ∉ {N | N ∈ V' ∧ ∃ h : N.TransverseToSphere r, cutN hrr.le N h ∈ V}) (by
    intro l δ hδ
    obtain ⟨F, hF, N, hN, hNV⟩ := hc (max l k') (min δ ε') (lt_min hδ hε')
    refine ⟨F, ⟨hF.1, fun i hi x => ?_⟩, ⟨hF.1, fun i hi x => ?_⟩, N, hN, hNV⟩
    · exact (hF.2 i (hi.trans (le_max_left _ _)) x).trans_le (min_le_left _ _)
    · exact (hF.2 i (hi.trans (le_max_right _ _)) x).trans_le (min_le_right _ _))
  obtain ⟨G, Gs, G0, ⟨C, hC, GC⟩, hG⟩ := restriction hr hrr N₀ hT Fam Fs F0
  have hsm := small_of_zero (fun q : ℝ × E n => G q - q.2) (Gs.sub contDiff_snd)
    (fun x => by simp [G0]) C hC (fun t x hx => by simp [GC t x hx]) k hε
  obtain ⟨t, ⟨hcl, N, hN, hNV⟩, hG, hsm⟩ := (hfr.and_eventually (hG.and hsm)).exists
  obtain ⟨g1, g2⟩ := hG N hN
  exact hNV ⟨h' _ hcl N hN, g1, h (fun x => G (t, x))
    ⟨Gs.comp (contDiff_const.prodMk contDiff_id), hsm⟩ _ g2⟩

/-- The part of an oriented set lying over a subset of its carrier. -/
def partOver (S : OrientedSet n d) (c : Set (E n)) (hc : c ⊆ S.carrier) : OrientedSet n d where
  carrier := c
  tangent x := S.tangent ⟨x.1, hc x.2⟩
  orient x := S.orient ⟨x.1, hc x.2⟩

theorem partOver_congr (S : OrientedSet n d) (c c' : Set (E n)) (hc : c ⊆ S.carrier)
    (hc' : c' ⊆ S.carrier) (h : c = c') : partOver S c hc = partOver S c' hc' := by
  subst h; rfl

theorem neat_ext {r : ℝ} (N N' : NeatSubmanifold n d r) (h : N.toOrientedSet = N'.toOrientedSet) :
    N = N' := by
  cases N; cases N'
  simp only at h
  subst h
  rfl

theorem cut_cut {r r' : ℝ} (hrr : r ≤ r') (M : ProperSubmanifold n d)
    (h : M.TransverseToSphere r) (h' : M.TransverseToSphere r')
    (h'' : (M.cut r' h').TransverseToSphere r) :
    cutN hrr (M.cut r' h') h'' = M.cut r h := by
  apply neat_ext
  refine partOver_congr M.toOrientedSet ((M.carrier ∩ closedBall 0 r') ∩ closedBall 0 r)
    (M.carrier ∩ closedBall 0 r) (fun x hx => hx.1.1) (fun x hx => hx.1) ?_
  rw [inter_assoc, inter_eq_self_of_subset_right (closedBall_subset_closedBall hrr)]

theorem mo_unique {A : E n →L[ℝ] E n} {T T' : Submodule ℝ (E n)} {o : Orientation ℝ T (Fin d)}
    {o' o'' : Orientation ℝ T' (Fin d)} (h : MapsOriented A o o') (h' : MapsOriented A o o'') :
    o' = o'' := by
  obtain ⟨e, he, ho⟩ := h
  obtain ⟨e', he', ho'⟩ := h'
  have : e = e' := by
    refine LinearEquiv.ext fun v => Subtype.ext ?_
    rw [he, he']
  rw [← ho, ← ho', this]

/-- A continuous family of isomorphisms from `Q` onto `P` has locally constant effect on
orientations. -/
theorem orient_const {P Q : Submodule ℝ (E n)} (hQ : Module.finrank ℝ Q = d)
    (oQ : Orientation ℝ Q (Fin d)) (R : E n → (E n →L[ℝ] E n)) (x₀ : E n)
    (hR : ContinuousAt R x₀) (s : Set (E n)) (hx₀ : x₀ ∈ s)
    (hs : ∀ᶠ x in 𝓝 x₀, x ∈ s → MapsOnto (R x) Q P) :
    ∃ oP : Orientation ℝ P (Fin d), ∀ᶠ x in 𝓝 x₀, x ∈ s → MapsOriented (R x) oQ oP := by
  obtain ⟨l, hl⟩ := hs.self_of_nhds hx₀
  refine ⟨Orientation.map (Fin d) l oQ, ?_⟩
  set a : E n → (Q →L[ℝ] Q) := fun x =>
    (LinearMap.toContinuousLinearMap (l.symm : P →ₗ[ℝ] Q)) ∘L
      (P.orthogonalProjectionOnto ∘L (R x ∘L Q.subtypeL)) with ha
  have aeq : ∀ x (m : Q ≃ₗ[ℝ] P), (∀ v : Q, (m v : E n) = R x v) → ∀ q, a x q = l.symm (m q) := by
    intro x m hm q
    simp only [ha, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, ← hm]
    rw [P.orthogonalProjectionOnto_mem_subspace_eq_self (m q)]
    rfl
  have ac : ContinuousAt a x₀ :=
    continuousAt_const.clm_comp (continuousAt_const.clm_comp (hR.clm_comp continuousAt_const))
  have a0 : a x₀ = ContinuousLinearMap.id ℝ Q := by
    ext1 q
    rw [aeq x₀ l hl]
    simp
  have e1 : ∀ᶠ x in 𝓝 x₀, 0 < (a x).det := by
    have : ContinuousAt (fun x => (a x).det) x₀ :=
      ContinuousAt.comp (g := fun f : Q →L[ℝ] Q => f.det)
        ContinuousLinearMap.continuous_det.continuousAt ac
    refine this.eventually_const_lt ?_
    change 0 < (a x₀).det
    rw [a0]
    simp [ContinuousLinearMap.det]
  filter_upwards [e1, hs] with x x1 x2 hx
  obtain ⟨m, hm⟩ := x2 hx
  refine ⟨m, hm, ?_⟩
  have h1 : Orientation.map (Fin d) (m.trans l.symm) oQ = oQ := by
    refine (Orientation.map_eq_iff_det_pos oQ _ (by simp [hQ])).2 ?_
    have : ((m.trans l.symm : Q ≃ₗ[ℝ] Q) : Q →ₗ[ℝ] Q) = (a x : Q →ₗ[ℝ] Q) :=
      LinearMap.ext fun q => (aeq x m hm q).symm
    rw [this]
    exact x1
  rw [omap_trans] at h1
  have h2 := congrArg (Orientation.map (Fin d) l) h1
  rwa [← Orientation.map_symm, Equiv.apply_symm_apply] at h2

theorem close_expand {F : E n → E n} (hF : CloseToId 1 (1 / 2) F) (x y : E n) :
    dist x y ≤ 2 * dist (F x) (F y) := by
  have L : LipschitzWith (1 / 2) fun x => F x - x := by
    refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
      ((hF.1.sub contDiff_id).differentiable (by simp)) fun x => ?_
    have := (hF.2 1 le_rfl x).le
    rw [norm_iteratedFDeriv_one] at this
    rw [← NNReal.coe_le_coe]
    simpa using this
  have h1 := L.dist_le_mul x y
  have h2 : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
  rw [h2, dist_eq_norm, dist_eq_norm] at h1
  rw [dist_eq_norm, dist_eq_norm]
  have h3 : ‖x - y‖ ≤ ‖F x - F y‖ + ‖F x - x - (F y - y)‖ := by
    have : x - y = (F x - F y) - (F x - x - (F y - y)) := by abel
    calc ‖x - y‖ = ‖(F x - F y) - (F x - x - (F y - y))‖ := by rw [← this]
      _ ≤ _ := norm_sub_le _ _
  linarith

/-- Attach orientations to the tangent spaces of a set without orientation. -/
def withOrient (M : UnorientedSet n) (o : ∀ y, Orientation ℝ (M.tangent y) (Fin d)) :
    OrientedSet n d where
  carrier := M.carrier
  tangent := M.tangent
  orient := o

/-- If `M` is the image without orientation of an oriented `N₀` under a map close to the identity,
then the orientation of `N₀` can be pushed forward to `M`. In particular `M` is orientable. -/
theorem exists_lift {r : ℝ} (N₀ : NeatSubmanifold n d r) (M : TangentNeatSubmanifold n d r)
    (F : E n → E n) (hF : CloseToId 1 (1 / 2) F)
    (h : IsUnorientedImage F N₀.forget.toUnorientedSet M.toUnorientedSet) :
    ∃ N : NeatSubmanifold n d r, N.forget = M ∧ IsImage F N₀.toOrientedSet N.toOrientedSet := by
  have inj : Function.Injective F := by
    intro x y hxy
    have := close_expand hF x y
    rw [hxy, dist_self, mul_zero] at this
    exact dist_le_zero.1 this
  have h1 : ∀ y : M.carrier, ∃ x : N₀.carrier, F x.1 = y.1 := by
    intro y
    obtain ⟨x, hx, hxy⟩ := h.1.superset y.2
    exact ⟨⟨x, hx⟩, hxy⟩
  choose p hp using h1
  choose e he using fun y => h.2 (p y) y (hp y)
  set S : OrientedSet n d := withOrient M.toUnorientedSet
    (fun y => Orientation.map (Fin d) (e y) (N₀.orient (p y))) with hSdef
  have hSM : ∀ (x : N₀.carrier) (y : S.carrier), F x.1 = y.1 →
      MapsOriented (fderiv ℝ F x.1) (N₀.orient x) (S.orient y) := by
    intro x y hxy
    have : x = p y := Subtype.ext (inj (hxy.trans (hp y).symm))
    subst this
    exact ⟨e y, he y, rfl⟩
  have smooth : S.IsSmoothIn (closedBall 0 r) := by
    refine ⟨M.smooth.1, fun y₀ hy₀ => ?_⟩
    obtain ⟨Φ, g0, g1, g2, P, hP, hS, hT⟩ := M.smooth.2 y₀ hy₀
    obtain ⟨x₀, hx₀, hxy₀⟩ := h.1.superset hy₀
    obtain ⟨Ψ, k0, k1, k2, Q, oQ, hQ, -, ho⟩ := N₀.smooth.2 x₀ hx₀
    set R : E n → (E n →L[ℝ] E n) := fun x =>
      fderiv ℝ Φ (F x) ∘L (fderiv ℝ F x ∘L fderiv ℝ Ψ.symm (Ψ x)) with hR
    have c1 : ContinuousAt (fun x => fderiv ℝ Φ (F x)) x₀ :=
      ContinuousAt.comp_of_eq (g := fderiv ℝ Φ)
        ((chart_at Φ g1 g0).fderiv_right (m := 0) (by simp)).continuousAt
        hF.1.continuous.continuousAt hxy₀
    have c2 : ContinuousAt (fun x => fderiv ℝ Ψ.symm (Ψ x)) x₀ :=
      ContinuousAt.comp (g := fderiv ℝ Ψ.symm)
        ((chart_symm_at Ψ k2 (Ψ.map_source k0)).fderiv_right (m := 0) (by simp)).continuousAt
        (chart_at Ψ k1 k0).continuousAt
    have Rc : ContinuousAt R x₀ :=
      c1.clm_comp ((hF.1.continuous_fderiv (by simp)).continuousAt.clm_comp c2)
    have key : ∀ x ∈ N₀.carrier, x ∈ Ψ.source → F x ∈ Φ.source → MapsOnto (R x) Q P := by
      intro x hx hxΨ hxΦ
      have hy : F x ∈ M.carrier := h.1.subset ⟨x, hx, rfl⟩
      obtain ⟨e1, he1, -⟩ := ho ⟨x, hx⟩ hxΨ
      have hm : MapsOnto (fderiv ℝ F x) (N₀.tangent ⟨x, hx⟩) (M.tangent ⟨F x, hy⟩) :=
        h.2 ⟨x, hx⟩ ⟨F x, hy⟩ rfl
      obtain ⟨e2, he2⟩ := hm
      obtain ⟨e3, he3⟩ := hT ⟨F x, hy⟩ hxΦ
      refine ⟨e1.symm.trans (e2.trans e3), fun q => ?_⟩
      have h4 : fderiv ℝ Ψ.symm (Ψ x) q = (e1.symm q : E n) := by
        have := he1 (e1.symm q)
        rw [e1.apply_symm_apply] at this
        rw [this, (chart_inv Ψ k1 k2 hxΨ).1]
      simp only [hR, ContinuousLinearMap.comp_apply, h4]
      exact (he3 (e2 (e1.symm q))).trans (congrArg (fderiv ℝ Φ (F x)) (he2 (e1.symm q)))
    have s1 : ∀ᶠ x in 𝓝 x₀, x ∈ Ψ.source := Ψ.open_source.mem_nhds k0
    have s2 : ∀ᶠ x in 𝓝 x₀, F x ∈ Φ.source :=
      hF.1.continuous.continuousAt.eventually_mem (Φ.open_source.mem_nhds (by rwa [hxy₀]))
    obtain ⟨oP, hoP⟩ := orient_const hQ oQ R x₀ Rc N₀.carrier hx₀ (by
      filter_upwards [s1, s2] with x a b hx using key x hx a b)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hoP.and s1)
    have hs : (Φ.restrOpen (ball y₀ (δ / 2)) isOpen_ball).source = Φ.source ∩ ball y₀ (δ / 2) :=
      Φ.restrOpen_source _ _
    refine ⟨Φ.restrOpen (ball y₀ (δ / 2)) isOpen_ball, ?_, ?_, ?_, P, oP, hP, ?_, ?_⟩
    · rw [hs]; exact ⟨g0, mem_ball_self (by positivity)⟩
    · rw [hs]; exact g1.mono inter_subset_left
    · refine g2.mono ?_
      intro y hy
      have := (Φ.restrOpen (ball y₀ (δ / 2)) isOpen_ball).map_target hy
      rw [hs] at this
      have h3 := (Φ.restrOpen (ball y₀ (δ / 2)) isOpen_ball).right_inv hy
      rw [← h3]
      exact Φ.map_source this.1
    · rw [hs]
      ext y
      have hy := Set.ext_iff.1 hS y
      have hc : y ∈ S.carrier ↔ y ∈ M.carrier := Iff.rfl
      simp only [mem_inter_iff, Φ.coe_restrOpen] at hy ⊢
      rw [hc]
      tauto
    · intro y hy
      rw [hs] at hy
      have hxy := hp y
      have hd : dist (p y).1 x₀ < δ := by
        have := close_expand hF (p y).1 x₀
        rw [hxy, hxy₀] at this
        have h5 : dist y.1 y₀ < δ / 2 := hy.2
        linarith
      obtain ⟨b1, b2⟩ := hball hd
      have m1 := mo_comp (ho (p y) b2) (b1 (p y).2)
      obtain ⟨e3, he3⟩ := hT y hy.1
      have m2 : MapsOriented (fderiv ℝ Φ y.1) (S.orient y)
        (Orientation.map (Fin d) e3 (S.orient y)) := ⟨e3, he3, rfl⟩
      have m3 := mo_comp (hSM (p y) y hxy) m2
      have hA : R (p y).1 ∘L fderiv ℝ Ψ (p y).1 = fderiv ℝ Φ y.1 ∘L fderiv ℝ F (p y).1 := by
        ext1 v
        simp only [hR, ContinuousLinearMap.comp_apply, (chart_inv Ψ k1 k2 b2).1, hxy]
      rw [hA] at m1
      rw [mo_unique m1 m3]
      exact m2
  exact ⟨⟨S, M.isCompact, smooth, M.transverse⟩, rfl, h.1, hSM⟩

theorem open_image_forget {r : ℝ} (V : Set (NeatSubmanifold n d r)) (hV : IsOpen V) :
    IsOpen (NeatSubmanifold.forget '' V) := by
  rintro _ ⟨N₀, hN₀, rfl⟩
  obtain ⟨k, ε, hε, h⟩ := hV N₀ hN₀
  refine ⟨max k 1, min ε (1 / 2), lt_min hε (by norm_num), fun F hF M hM => ?_⟩
  obtain ⟨N, hN, hi⟩ := exists_lift N₀ M F ⟨hF.1, fun i hi x =>
    (hF.2 i (hi.trans (le_max_right _ _)) x).trans_le (min_le_right _ _)⟩ hM
  exact ⟨N, h F ⟨hF.1, fun i hi x =>
    (hF.2 i (hi.trans (le_max_left _ _)) x).trans_le (min_le_left _ _)⟩ N hi, hN⟩

theorem open_preimage_forget {r : ℝ} (U : Set (TangentNeatSubmanifold n d r))
    (hU : IsOpen U) : IsOpen (NeatSubmanifold.forget ⁻¹' U) := by
  intro N₀ hN₀
  obtain ⟨k, ε, hε, h⟩ := hU _ hN₀
  refine ⟨k, ε, hε, fun F hF N hN => h F hF N.forget ⟨hN.1, fun x y hxy => ?_⟩⟩
  obtain ⟨e, he, -⟩ := hN.2 x y hxy
  exact ⟨e, he⟩

theorem deriv_mem_right (P : Submodule ℝ (E n)) (f : ℝ → E n) (f' : E n)
    (hf : HasDerivAt f f' 0) (h0 : f 0 ∈ P) (h : ∀ᶠ u in 𝓝[>] (0 : ℝ), f u ∈ P) : f' ∈ P := by
  have h1 : HasDerivWithinAt (fun u => Pᗮ.starProjection (f u)) (Pᗮ.starProjection f') (Ioi 0) 0 :=
    (Pᗮ.starProjection.hasFDerivAt.comp_hasDerivAt 0 hf).hasDerivWithinAt
  have key : ∀ v, Pᗮ.starProjection v = 0 ↔ v ∈ P := by
    intro v
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
  have h2 : (fun u => Pᗮ.starProjection (f u)) =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [h] with u hu using (key _).2 hu
  have h3 : HasDerivWithinAt (fun u => Pᗮ.starProjection (f u)) 0 (Ioi 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ioi 0) (0 : E n)).congr_of_eventuallyEq h2 ((key _).2 h0)
  exact (key _).1 ((uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ h1 h3)

/-- A tangent vector of `N` which points into the ball is a tangent vector of every submanifold
with the same carrier. -/
theorem tangent_inward {r : ℝ} (N N' : TangentNeatSubmanifold n d r)
    (h : N.carrier = N'.carrier) (x : E n) (hx : x ∈ N.carrier) (hx' : x ∈ N'.carrier) (v : E n)
    (hv : v ∈ N.tangent ⟨x, hx⟩) (hin : ‖x‖ < r ∨ inner ℝ x v < 0) : v ∈ N'.tangent ⟨x, hx'⟩ := by
  obtain ⟨Φ, h0, h1, h2, P, hP, hS, hT⟩ := N.smooth.2 x hx
  obtain ⟨Φ', h0', h1', h2', P', hP', hS', hT'⟩ := N'.smooth.2 x hx'
  have hxr : ‖x‖ ≤ r := by simpa using N.smooth.1 hx
  obtain ⟨e, he⟩ := hT ⟨x, hx⟩ h0
  have hvP : fderiv ℝ Φ x v ∈ P := by
    have := (e ⟨v, hv⟩).2
    rwa [he] at this
  set c : ℝ → E n := fun u => Φ.symm (Φ x + u • fderiv ℝ Φ x v) with hc
  have b1 : HasDerivAt (fun u : ℝ => Φ x + u • fderiv ℝ Φ x v) (fderiv ℝ Φ x v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ Φ x v)).const_add (Φ x)
  have b2 : HasDerivAt c v 0 := by
    have := HasFDerivAt.comp_hasDerivAt (l := Φ.symm) (l' := fderiv ℝ Φ.symm (Φ x)) 0 (by
        simpa using ((chart_symm_at Φ h2 (Φ.map_source h0)).differentiableAt
          (by simp)).hasFDerivAt) b1
    rwa [(chart_inv Φ h1 h2 h0).1] at this
  have c0 : c 0 = x := by simp [hc, Φ.left_inv h0]
  have hball : ∀ᶠ u in 𝓝[>] (0 : ℝ), ‖c u‖ ≤ r := by
    rcases hin with hin | hin
    · have : ∀ᶠ u in 𝓝 (0 : ℝ), ‖c u‖ < r :=
        b2.continuousAt.norm.eventually_lt_const (by simpa only [c0] using hin)
      filter_upwards [this.filter_mono nhdsWithin_le_nhds] with u hu using hu.le
    · have b3 : HasDerivAt (fun u => ‖c u‖ ^ 2) (2 * inner ℝ x v) 0 := by
        have := b2.norm_sq
        rwa [c0] at this
      have b4 := b3.tendsto_slope_zero_right.eventually_lt_const (u := 0) (by linarith)
      filter_upwards [b4, self_mem_nhdsWithin] with u hu hu0
      have hu0' : 0 < u := hu0
      rw [zero_add, c0, smul_eq_mul] at hu
      have h5 : ‖c u‖ ^ 2 - ‖x‖ ^ 2 < 0 := by
        by_contra hcon
        push Not at hcon
        have := mul_nonneg (inv_nonneg.2 hu0'.le) hcon
        linarith
      have h6 : ‖c u‖ < ‖x‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
      linarith
  have xP : Φ x ∈ P := (hS.subset ⟨hx, h0⟩).2.2
  have m1 : ∀ᶠ u : ℝ in 𝓝 0, Φ x + u • fderiv ℝ Φ x v ∈ Φ.target :=
    b1.continuousAt.eventually_mem (Φ.open_target.mem_nhds (by simpa using Φ.map_source h0))
  have m2 : ∀ᶠ u : ℝ in 𝓝 0, c u ∈ Φ'.source :=
    b2.continuousAt.eventually_mem (Φ'.open_source.mem_nhds (by rwa [c0]))
  have b5 : HasDerivAt (fun u => Φ' (c u)) (fderiv ℝ Φ' x v) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := Φ') 0 (by
      rw [c0]; exact ((chart_at Φ' h1' h0').differentiableAt (by simp)).hasFDerivAt) b2
  have m := deriv_mem_right P' _ _ b5 (by
      rw [c0]; exact (hS'.subset ⟨hx', h0'⟩).2.2) (by
    filter_upwards [hball, m1.filter_mono nhdsWithin_le_nhds,
      m2.filter_mono nhdsWithin_le_nhds] with u u0 u1 u2
    have s1 : c u ∈ N.carrier := by
      refine (hS.superset ⟨by simpa using u0, Φ.map_target u1, ?_⟩).1
      change Φ (Φ.symm (Φ x + u • fderiv ℝ Φ x v)) ∈ P
      rw [Φ.right_inv u1]
      exact P.add_mem xP (P.smul_mem _ hvP)
    rw [h] at s1
    exact (hS'.subset ⟨s1, u2⟩).2.2)
  obtain ⟨e', he'⟩ := hT' ⟨x, hx'⟩ h0'
  obtain ⟨w, hw⟩ := e'.surjective ⟨_, m⟩
  have h3 : fderiv ℝ Φ' x w = fderiv ℝ Φ' x v := by rw [← he', hw]
  have h4 := congrArg (fderiv ℝ Φ'.symm (Φ' x)) h3
  rw [(chart_inv Φ' h1' h2' h0').1, (chart_inv Φ' h1' h2' h0').1] at h4
  rw [← h4]
  exact w.2

theorem tangent_le {r : ℝ} (hr : 0 < r) (N N' : TangentNeatSubmanifold n d r)
    (h : N.carrier = N'.carrier) (x : E n) (hx : x ∈ N.carrier) (hx' : x ∈ N'.carrier) :
    N.tangent ⟨x, hx⟩ ≤ N'.tangent ⟨x, hx'⟩ := by
  intro v hv
  have hxr : ‖x‖ ≤ r := by simpa using N.smooth.1 hx
  rcases hxr.lt_or_eq with hlt | heq
  · exact tangent_inward N N' h x hx hx' v hv (Or.inl hlt)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [norm_zero] at heq
    exact hr.ne heq
  obtain ⟨w, hw, hpos⟩ := of_transverse hx0 (N.transverse ⟨x, hx⟩ heq)
  set s : ℝ := (|inner ℝ x v| + 1) / inner ℝ x w with hs
  have hsw : s * inner ℝ x w = |inner ℝ x v| + 1 := div_mul_cancel₀ _ hpos.ne'
  have a1 : v - s • w ∈ N'.tangent ⟨x, hx'⟩ := by
    refine tangent_inward N N' h x hx hx' _ (Submodule.sub_mem _ hv (Submodule.smul_mem _ _ hw))
      (Or.inr ?_)
    rw [inner_sub_right, inner_smul_right, hsw]
    linarith [le_abs_self (inner ℝ x v)]
  have a2 : -w ∈ N'.tangent ⟨x, hx'⟩ := by
    refine tangent_inward N N' h x hx hx' _ (Submodule.neg_mem _ hw) (Or.inr ?_)
    rw [inner_neg_right]
    linarith
  have := Submodule.sub_mem _ a1 (Submodule.smul_mem _ s a2)
  simpa using this

theorem unoriented_ext {r : ℝ} (hr : 0 < r) (N N' : TangentNeatSubmanifold n d r)
    (h : N.carrier = N'.carrier) : N = N' := by
  have h1 := tangent_le hr N N' h
  have h2 := tangent_le hr N' N h.symm
  obtain ⟨⟨c, t⟩, a1, a2, a3⟩ := N
  obtain ⟨⟨c', t'⟩, b1, b2, b3⟩ := N'
  simp only at h
  subst h
  have : t = t' := funext fun x => le_antisymm (h1 x.1 x.2 x.2) (h2 x.1 x.2 x.2)
  subst this
  rfl

/-- Intersection with a set, without orientations. -/
def restrictU (S : UnorientedSet n) (D : Set (E n)) : UnorientedSet n where
  carrier := S.carrier ∩ D
  tangent x := S.tangent ⟨x.1, x.2.1⟩

theorem transverse_congr {S S' : OrientedSet n d} (h : S.forget = S'.forget) {r : ℝ}
    (hS : S.TransverseToSphere r) : S'.TransverseToSphere r := by
  have h1 : S.forget.TransverseToSphere r := hS
  rw [h] at h1
  exact h1

/-- The open set for the larger ball does not see orientations if `V` and `V'` do not. -/
theorem blind_cut {r r' : ℝ} (hrr : r ≤ r') (V : Set (NeatSubmanifold n d r))
    (V' : Set (NeatSubmanifold n d r')) (hV : OrientationBlind V) (hV' : OrientationBlind V') :
    OrientationBlind {N | N ∈ V' ∧ ∃ h : N.TransverseToSphere r, cutN hrr N h ∈ V} := by
  have key : ∀ N N' : NeatSubmanifold n d r', N.toOrientedSet.forget = N'.toOrientedSet.forget →
      (N ∈ V' ∧ ∃ h : N.TransverseToSphere r, cutN hrr N h ∈ V) →
      (N' ∈ V' ∧ ∃ h : N'.TransverseToSphere r, cutN hrr N' h ∈ V) := by
    rintro N N' h ⟨h1, hT, h2⟩
    refine ⟨(hV' N N' h).1 h1, transverse_congr h hT, (hV _ _ ?_).1 h2⟩
    exact congrArg (fun S => restrictU S (closedBall 0 r)) h
  exact fun N N' h => ⟨key N N' h, key N' N h.symm⟩

theorem refine_lt {r r' : ℝ} (hr : 0 < r) (hrr : r < r') (V : Set (NeatSubmanifold n d r))
    (V' : Set (NeatSubmanifold n d r')) (hV : IsOpen V) (hV' : IsOpen V') :
    ∃ V'' : Set (NeatSubmanifold n d r'), IsOpen V'' ∧
      (OrientationBlind V → OrientationBlind V' → OrientationBlind V'') ∧
      basicSet r' V'' = basicSet r V ∩ basicSet r' V' := by
  refine ⟨_, open_cut hr hrr V V' hV hV', blind_cut hrr.le V V', ?_⟩
  ext M
  constructor
  · rintro ⟨h', h1, h'', h2⟩
    have h : M.TransverseToSphere r := by
      intro x hx
      have hxr : x.1 ∈ closedBall (0 : E n) r' := by
        rw [mem_closedBall_zero_iff, hx]; exact hrr.le
      exact h'' ⟨x.1, x.2, hxr⟩ hx
    refine ⟨⟨h, ?_⟩, h', h1⟩
    rwa [cut_cut hrr.le M h h' h''] at h2
  · rintro ⟨⟨h, h1⟩, h', h2⟩
    have h'' : (M.cut r' h').TransverseToSphere r := fun x hx => h ⟨x.1, x.2.1⟩ hx
    refine ⟨h', h2, h'', ?_⟩
    rwa [cut_cut hrr.le M h h' h'']

theorem inter_basic {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (V : Set (NeatSubmanifold n d r))
    (V' : Set (NeatSubmanifold n d r')) (hV : IsOpen V) (hV' : IsOpen V') :
    ∃ r'' : ℝ, 0 < r'' ∧ ∃ V'' : Set (NeatSubmanifold n d r''), IsOpen V'' ∧
      (OrientationBlind V → OrientationBlind V' → OrientationBlind V'') ∧
      basicSet r'' V'' = basicSet r V ∩ basicSet r' V' := by
  rcases lt_trichotomy r r' with h | h | h
  · exact ⟨r', hr', refine_lt hr h V V' hV hV'⟩
  · subst h
    refine ⟨r, hr, V ∩ V', hV.inter hV',
      fun b b' N N' hN => and_congr (b N N' hN) (b' N N' hN), ?_⟩
    ext M
    constructor
    · rintro ⟨h, h1, h2⟩
      exact ⟨⟨h, h1⟩, h, h2⟩
    · rintro ⟨⟨h, h1⟩, _, h2⟩
      exact ⟨h, h1, h2⟩
  · obtain ⟨V'', h1, hb, h2⟩ := refine_lt hr' h V' V hV' hV
    exact ⟨r, hr, V'', h1, fun b b' => hb b' b, by rw [h2, inter_comm]⟩

theorem blind_preimage {r : ℝ} (U : Set (TangentNeatSubmanifold n d r)) :
    OrientationBlind (NeatSubmanifold.forget ⁻¹' U : Set (NeatSubmanifold n d r)) := by
  have key : ∀ N N' : TangentNeatSubmanifold n d r,
      N.toUnorientedSet = N'.toUnorientedSet → N = N' := by
    intro N N' h
    cases N; cases N'
    simp only at h
    subst h
    rfl
  intro N N' h
  change N.forget ∈ U ↔ N'.forget ∈ U
  rw [key N.forget N'.forget h]

/-- An orientation-blind `V` and its image without orientations define the same `C(B,V)`. -/
theorem basic_image {r : ℝ} (V : Set (NeatSubmanifold n d r)) (hV : OrientationBlind V) :
    tangentBasicSet r (NeatSubmanifold.forget '' V) = basicSet r V := by
  ext M
  constructor
  · rintro ⟨h, N, hN, hNM⟩
    exact ⟨h, (hV N _ (congrArg TangentNeatSubmanifold.toUnorientedSet hNM)).1 hN⟩
  · rintro ⟨h, hM⟩
    exact ⟨h, _, hM, rfl⟩

theorem blind_eq_unoriented (n d : ℕ) : blindBasicSets n d = tangentBasicSets n d := by
  ext s
  constructor
  · rintro ⟨r, hr, V, hV, hb, rfl⟩
    exact ⟨r, hr, _, open_image_forget V hV, (basic_image V hb).symm⟩
  · rintro ⟨r, hr, U, hU, rfl⟩
    exact ⟨r, hr, _, open_preimage_forget U hU, blind_preimage U, rfl⟩

/-- Cover and intersection property give a basis of the generated topology. -/
theorem basis_of {X : Type*} (B : Set (Set X)) (hcov : ⋃₀ B = univ)
    (hint : ∀ s ∈ B, ∀ t ∈ B, ∀ x ∈ s ∩ t, ∃ u ∈ B, x ∈ u ∧ u ⊆ s ∩ t) :
    @TopologicalSpace.IsTopologicalBasis _ (TopologicalSpace.generateFrom B) B := by
  let _ : TopologicalSpace X := TopologicalSpace.generateFrom B
  exact ⟨hint, hcov, rfl⟩

/-- The sets `C(B,V)` cover `𝒞ⁿ`, they satisfy the intersection property of a basis, and hence
they are a basis of the topology which they generate. This is stated

1. for all open sets `V` of oriented compact submanifolds of `B`,
2. for the orientation-blind ones among them,
3. for all open sets `U` of compact submanifolds of `B` without orientation, orientable or not.

By the fourth part, 2. and 3. are about the same family of subsets of `𝒞ⁿ`. By the last part, a
submanifold of `B` without orientation is just a subset of `B`: its tangent spaces are determined
by its carrier. Part 3. gives `main`, see `tangent_eq_unoriented`. Part 1. is the variant with
orientations, which is not contained in `main`. -/
private theorem general : ∀ n d : ℕ,
    (⋃₀ basicSets n d = univ ∧
    (∀ r r' : ℝ, 0 < r → 0 < r' →
      ∀ (V : Set (NeatSubmanifold n d r)) (V' : Set (NeatSubmanifold n d r')),
      IsOpen V → IsOpen V' → ∀ M ∈ basicSet r V ∩ basicSet r' V',
      ∃ r'' : ℝ, 0 < r'' ∧ ∃ V'' : Set (NeatSubmanifold n d r''), IsOpen V'' ∧
        M ∈ basicSet r'' V'' ∧ basicSet r'' V'' ⊆ basicSet r V ∩ basicSet r' V') ∧
    @TopologicalSpace.IsTopologicalBasis _
      (TopologicalSpace.generateFrom (basicSets n d)) (basicSets n d)) ∧
    (⋃₀ blindBasicSets n d = univ ∧
    (∀ r r' : ℝ, 0 < r → 0 < r' →
      ∀ (V : Set (NeatSubmanifold n d r)) (V' : Set (NeatSubmanifold n d r')),
      IsOpen V → OrientationBlind V → IsOpen V' → OrientationBlind V' →
      ∀ M ∈ basicSet r V ∩ basicSet r' V',
      ∃ r'' : ℝ, 0 < r'' ∧ ∃ V'' : Set (NeatSubmanifold n d r''),
        IsOpen V'' ∧ OrientationBlind V'' ∧
        M ∈ basicSet r'' V'' ∧ basicSet r'' V'' ⊆ basicSet r V ∩ basicSet r' V') ∧
    @TopologicalSpace.IsTopologicalBasis _
      (TopologicalSpace.generateFrom (blindBasicSets n d)) (blindBasicSets n d)) ∧
    (⋃₀ tangentBasicSets n d = univ ∧
    (∀ r r' : ℝ, 0 < r → 0 < r' →
      ∀ (U : Set (TangentNeatSubmanifold n d r)) (U' : Set (TangentNeatSubmanifold n d r')),
      IsOpen U → IsOpen U' → ∀ M ∈ tangentBasicSet r U ∩ tangentBasicSet r' U',
      ∃ r'' : ℝ, 0 < r'' ∧ ∃ U'' : Set (TangentNeatSubmanifold n d r''), IsOpen U'' ∧
        M ∈ tangentBasicSet r'' U'' ∧
        tangentBasicSet r'' U'' ⊆ tangentBasicSet r U ∩ tangentBasicSet r' U') ∧
    @TopologicalSpace.IsTopologicalBasis _
      (TopologicalSpace.generateFrom (tangentBasicSets n d)) (tangentBasicSets n d)) ∧
    blindBasicSets n d = tangentBasicSets n d ∧
    (∀ r : ℝ, 0 < r → ∀ N N' : TangentNeatSubmanifold n d r,
      N.carrier = N'.carrier → N = N') := by
  intro n d
  have hcov : ⋃₀ basicSets n d = univ := by
    refine eq_univ_of_forall fun M => ?_
    obtain ⟨r, hr, h⟩ := OMA.Aux.cover M
    exact ⟨basicSet r univ, ⟨r, hr, univ, isOpen_univ, rfl⟩, h, mem_univ _⟩
  have hint : ∀ r r' : ℝ, 0 < r → 0 < r' →
      ∀ (V : Set (NeatSubmanifold n d r)) (V' : Set (NeatSubmanifold n d r')),
      IsOpen V → IsOpen V' → ∀ M ∈ basicSet r V ∩ basicSet r' V',
      ∃ r'' : ℝ, 0 < r'' ∧ ∃ V'' : Set (NeatSubmanifold n d r''), IsOpen V'' ∧
        M ∈ basicSet r'' V'' ∧ basicSet r'' V'' ⊆ basicSet r V ∩ basicSet r' V' := by
    intro r r' hr hr' V V' hV hV' M hM
    obtain ⟨r'', h1, V'', h2, -, h3⟩ := OMA.Aux.inter_basic hr hr' V V' hV hV'
    exact ⟨r'', h1, V'', h2, h3 ▸ hM, h3.subset⟩
  have hcovB : ⋃₀ blindBasicSets n d = univ := by
    refine eq_univ_of_forall fun M => ?_
    obtain ⟨r, hr, h⟩ := OMA.Aux.cover M
    exact ⟨basicSet r univ, ⟨r, hr, univ, isOpen_univ, fun _ _ _ => Iff.rfl, rfl⟩, h, mem_univ _⟩
  have hintB : ∀ r r' : ℝ, 0 < r → 0 < r' →
      ∀ (V : Set (NeatSubmanifold n d r)) (V' : Set (NeatSubmanifold n d r')),
      IsOpen V → OrientationBlind V → IsOpen V' → OrientationBlind V' →
      ∀ M ∈ basicSet r V ∩ basicSet r' V',
      ∃ r'' : ℝ, 0 < r'' ∧ ∃ V'' : Set (NeatSubmanifold n d r''),
        IsOpen V'' ∧ OrientationBlind V'' ∧
        M ∈ basicSet r'' V'' ∧ basicSet r'' V'' ⊆ basicSet r V ∩ basicSet r' V' := by
    intro r r' hr hr' V V' hV hb hV' hb' M hM
    obtain ⟨r'', h1, V'', h2, hb'', h3⟩ := OMA.Aux.inter_basic hr hr' V V' hV hV'
    exact ⟨r'', h1, V'', h2, hb'' hb hb', h3 ▸ hM, h3.subset⟩
  have heq := OMA.Aux.blind_eq_unoriented n d
  have hintU : ∀ r r' : ℝ, 0 < r → 0 < r' →
      ∀ (U : Set (TangentNeatSubmanifold n d r)) (U' : Set (TangentNeatSubmanifold n d r')),
      IsOpen U → IsOpen U' → ∀ M ∈ tangentBasicSet r U ∩ tangentBasicSet r' U',
      ∃ r'' : ℝ, 0 < r'' ∧ ∃ U'' : Set (TangentNeatSubmanifold n d r''), IsOpen U'' ∧
        M ∈ tangentBasicSet r'' U'' ∧
        tangentBasicSet r'' U'' ⊆ tangentBasicSet r U ∩ tangentBasicSet r' U' := by
    intro r r' hr hr' U U' hU hU' M hM
    obtain ⟨r'', h1, V'', h2, hb, h3, h4⟩ := hintB r r' hr hr' _ _
      (OMA.Aux.open_preimage_forget U hU) (OMA.Aux.blind_preimage U)
      (OMA.Aux.open_preimage_forget U' hU') (OMA.Aux.blind_preimage U') M hM
    refine ⟨r'', h1, _, OMA.Aux.open_image_forget V'' h2, ?_⟩
    rw [OMA.Aux.basic_image V'' hb]
    exact ⟨h3, h4⟩
  have basisB : @TopologicalSpace.IsTopologicalBasis _
      (TopologicalSpace.generateFrom (blindBasicSets n d)) (blindBasicSets n d) := by
    refine OMA.Aux.basis_of _ hcovB ?_
    rintro s ⟨r, hr, V, hV, hb, rfl⟩ t ⟨r', hr', V', hV', hb', rfl⟩ M hM
    obtain ⟨r'', h1, V'', h2, hb'', h3, h4⟩ := hintB r r' hr hr' V V' hV hb hV' hb' M hM
    exact ⟨_, ⟨r'', h1, V'', h2, hb'', rfl⟩, h3, h4⟩
  refine ⟨⟨hcov, hint, OMA.Aux.basis_of _ hcov ?_⟩, ⟨hcovB, hintB, basisB⟩,
    ⟨heq ▸ hcovB, hintU, heq ▸ basisB⟩, heq, fun r hr => OMA.Aux.unoriented_ext hr⟩
  rintro s ⟨r, hr, V, hV, rfl⟩ t ⟨r', hr', V', hV', rfl⟩ M hM
  obtain ⟨r'', h1, V'', h2, h3, h4⟩ := hint r r' hr hr' V V' hV hV' M hM
  exact ⟨_, ⟨r'', h1, V'', h2, rfl⟩, h3, h4⟩

/-! ### The quotient topology and maps close to the identity -/

theorem close_lipschitz {F : E n → E n} (hF : CloseToId 1 (1 / 2) F) :
    LipschitzWith (1 / 2) fun x => F x - x := by
  refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    ((hF.1.sub contDiff_id).differentiable (by simp)) fun x => ?_
  have := (hF.2 1 le_rfl x).le
  rw [norm_iteratedFDeriv_one] at this
  rw [← NNReal.coe_le_coe]
  simpa using this

theorem close_deriv_inj {F : E n → E n} (hF : CloseToId 1 (1 / 2) F) (x v : E n)
    (h : fderiv ℝ F x v = 0) : v = 0 := by
  have h1 := (hF.2 1 le_rfl x).le
  rw [norm_iteratedFDeriv_one] at h1
  have h2 : fderiv ℝ (fun y => F y - y) x = fderiv ℝ F x - ContinuousLinearMap.id ℝ (E n) :=
    (((hF.1.differentiable (by simp)) x).hasFDerivAt.sub (hasFDerivAt_id x)).fderiv
  have h3 := (fderiv ℝ (fun y => F y - y) x).le_of_opNorm_le h1 v
  rw [h2, _root_.sub_apply, h, zero_sub, norm_neg, ContinuousLinearMap.id_apply] at h3
  have h4 := norm_nonneg v
  exact norm_eq_zero.1 (by linarith)

/-- A smooth map close to the identity has a smooth inverse. -/
theorem close_diffeo {F : E n → E n} (hF : CloseToId 1 (1 / 2) F) :
    ∃ G : E n → E n, ContDiff ℝ ∞ G ∧ ∀ x, G (F x) = x := by
  have hA : ApproximatesLinearOn F
      ((ContinuousLinearEquiv.refl ℝ (E n) : E n ≃L[ℝ] E n) : E n →L[ℝ] E n) univ (1 / 2) := by
    rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith, lipschitzOnWith_univ]
    exact close_lipschitz hF
  have hc : Subsingleton (E n) ∨ (1 / 2 : NNReal) <
      ‖((ContinuousLinearEquiv.refl ℝ (E n)).symm : E n →L[ℝ] E n)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial (E n) with h | h
    · exact Or.inl h
    · right
      have : ‖((ContinuousLinearEquiv.refl ℝ (E n)).symm : E n →L[ℝ] E n)‖₊ = 1 :=
        ContinuousLinearMap.nnnorm_id
      rw [this, inv_one]
      exact NNReal.half_lt_self one_ne_zero
  have hd : ∀ a, HasFDerivAt (hA.toHomeomorph F hc)
      (((LinearEquiv.ofInjectiveEndo (fderiv ℝ F a : E n →ₗ[ℝ] E n)
        (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2
          (close_deriv_inj hF a)))).toContinuousLinearEquiv : E n ≃L[ℝ] E n) : E n →L[ℝ] E n) a := by
    intro a
    exact ((hF.1.differentiable (by simp)) a).hasFDerivAt
  exact ⟨(hA.toHomeomorph F hc).symm, (hA.toHomeomorph F hc).contDiff_symm hd hF.1,
    (hA.toHomeomorph F hc).symm_apply_apply⟩

/-- If `H` is `C^k`-small, so is `H ∘ K` after multiplication with a cutoff function. -/
theorem comp_small (K : E n → E n) (hK : ContDiff ℝ ∞ K) (χ : E n → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ H : E n → E n, ContDiff ℝ ∞ H → (∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i H x‖ < δ) →
      ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i (fun y => χ y • H (K y)) x‖ < ε := by
  have h1 : ∀ i : ℕ, ∃ A : ℝ, ∀ x ∈ tsupport χ, ‖iteratedFDeriv ℝ i χ x‖ ≤ A := fun i =>
    IsCompact.exists_bound_of_continuousOn hc
      (hχ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  have h2 : ∀ i : ℕ, ∃ D : ℝ, ∀ x ∈ tsupport χ, ‖iteratedFDeriv ℝ i K x‖ ≤ D := fun i =>
    IsCompact.exists_bound_of_continuousOn hc
      (hK.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose A hA using h1
  choose D hD using h2
  set a : ℝ := 1 + ∑ j ∈ Finset.range (k + 1), |A j| with ha
  set b : ℝ := 1 + ∑ j ∈ Finset.range (k + 1), |D j| with hb
  have ha1 : 1 ≤ a := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hb1 : 1 ≤ b := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hAa : ∀ j ≤ k, A j ≤ a := fun j hj => by
    have := Finset.single_le_sum (f := fun j => |A j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    have h3 := le_abs_self (A j)
    linarith
  have hDb : ∀ j ≤ k, D j ≤ b := fun j hj => by
    have := Finset.single_le_sum (f := fun j => |D j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    have h3 := le_abs_self (D j)
    linarith
  set c : ℝ := 2 ^ k * (a * (k.factorial * b ^ k)) with hcdef
  have hfac : (1 : ℝ) ≤ k.factorial := by exact_mod_cast k.factorial_pos
  have hc0 : 0 < c := by positivity
  refine ⟨ε / (2 * c), by positivity, fun H hH hHb i hi x => ?_⟩
  set δ : ℝ := ε / (2 * c) with hδ
  have hδ0 : 0 < δ := by positivity
  by_cases hx : x ∈ tsupport χ
  · have h3 : ∀ j ≤ k, ‖iteratedFDeriv ℝ j (H ∘ K) x‖ ≤ k.factorial * b ^ k * δ := by
      intro j hj
      have h4 := norm_iteratedFDeriv_comp_le (n := j) (N := ∞) hH hK (by exact_mod_cast le_top) x
        (C := δ) (D := b) (fun l hl => (hHb l (hl.trans hj) _).le) (fun l hl hl' =>
          ((hD l x hx).trans (hDb l (hl'.trans hj))).trans
            (le_self_pow₀ hb1 (Nat.one_le_iff_ne_zero.1 hl)))
      refine h4.trans ?_
      have h5 : (j.factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hj
      have h6 : b ^ j ≤ b ^ k := pow_le_pow_right₀ hb1 hj
      calc (j.factorial : ℝ) * δ * b ^ j ≤ k.factorial * δ * b ^ k := by gcongr
        _ = _ := by ring
    have h7 := norm_iteratedFDeriv_smul_le (N := ∞) hχ (hH.comp hK) x (n := i)
      (by exact_mod_cast le_top)
    have h8 : ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j χ x‖ *
        ‖iteratedFDeriv ℝ (i - j) (H ∘ K) x‖ ≤
        ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (a * (k.factorial * b ^ k * δ)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [mul_assoc]
      have h9 := (hA j x hx).trans (hAa j (hj'.trans hi))
      have h10 := h3 (i - j) ((Nat.sub_le _ _).trans hi)
      gcongr
    have h11 : ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) = 2 ^ i := by
      exact_mod_cast Nat.sum_range_choose i
    rw [← Finset.sum_mul, h11] at h8
    have h12 : (2 : ℝ) ^ i ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hi
    have h13 : (2 : ℝ) ^ i * (a * (k.factorial * b ^ k * δ)) ≤ c * δ := by
      calc (2 : ℝ) ^ i * (a * (k.factorial * b ^ k * δ)) ≤
          2 ^ k * (a * (k.factorial * b ^ k * δ)) := by gcongr
        _ = c * δ := by rw [hcdef]; ring
    have h14 : c * δ = ε / 2 := by
      rw [hδ]; field_simp
    have h15 := (h7.trans h8).trans h13
    rw [h14] at h15
    exact h15.trans_lt (by linarith)
  · have h3 : x ∉ Function.support (iteratedFDeriv ℝ i (fun y => χ y • H (K y))) := fun h4 =>
      hx (tsupport_smul_subset_left χ (fun y => H (K y)) (support_iteratedFDeriv_subset i h4))
    rw [Function.notMem_support.1 h3, norm_zero]
    exact hε

theorem subset_ext {r : ℝ} {N N' : UnorientedNeatSubmanifold n d r}
    (h : N.carrier = N'.carrier) : N = N' := by
  cases N; cases N'
  simp only at h
  subst h
  rfl

/-- The quotient of the `C^∞` topology on embeddings, described by maps close to the identity: `U`
is open iff with each `N₀` it contains the submanifolds `F(N₀)` for all smooth maps `F` on `ℝⁿ` which
are sufficiently close to the identity. -/
theorem isOpen_iff_close {r : ℝ} (U : Set (UnorientedNeatSubmanifold n d r)) :
    IsOpen U ↔ ∀ N₀ ∈ U, ∃ k : ℕ, ∃ ε > 0, ∀ F : E n → E n, CloseToId k ε F →
      ∀ N : UnorientedNeatSubmanifold n d r, F '' N₀.carrier = N.carrier → N ∈ U := by
  constructor
  · intro hU N₀ hN₀
    have h1 : IsOpen {f : NeatEmbedding N₀ | f.image ∈ U} :=
      isOpen_sigma_iff.1 (isOpen_coinduced.1 hU) N₀
    let j : NeatEmbedding N₀ := ⟨Subtype.val, ⟨id, contDiff_id, fun _ => rfl⟩,
      ⟨id, contDiff_id, fun _ => rfl⟩, by rw [Subtype.range_coe]; exact N₀.isNeat⟩
    have hj : j.image = N₀ := subset_ext Subtype.range_coe
    obtain ⟨k, ε, hε, h⟩ := h1 j (by change j.image ∈ U; rwa [hj])
    refine ⟨max k 1, min ε (1 / 2), lt_min hε (by norm_num), fun F hF N hN => ?_⟩
    obtain ⟨G, hG, hGF⟩ := close_diffeo (F := F) ⟨hF.1, fun i hi x =>
      (hF.2 i (hi.trans (le_max_right _ _)) x).trans_le (min_le_right _ _)⟩
    have hr : range (fun x : N₀.carrier => F x) = N.carrier := by rw [← hN, image_eq_range]
    let g : NeatEmbedding N₀ := ⟨fun x => F x, ⟨F, hF.1, fun _ => rfl⟩, ⟨G, hG, fun x => hGF x⟩,
      by rw [hr]; exact N.isNeat⟩
    have h2 : g.image ∈ U := h g (fun y => F y - y) (hF.1.sub contDiff_id)
      (fun i hi x => (hF.2 i (hi.trans (le_max_left _ _)) x).trans_le (min_le_left _ _))
      (fun x => (add_sub_cancel _ _).symm)
    have h3 : g.image = N := subset_ext hr
    rwa [h3] at h2
  · intro h
    refine isOpen_coinduced.2 (isOpen_sigma_iff.2 fun N₀ f hf => ?_)
    obtain ⟨k, ε, hε, h⟩ := h f.image hf
    obtain ⟨K, hK, hKf⟩ := f.smooth_inverse
    obtain ⟨χ, χs, χc, -, χ1⟩ := cutoff f.isNeat.1 isOpen_univ (subset_univ _)
    obtain ⟨δ, hδ, hb⟩ := comp_small K hK χ χs χc k hε
    refine ⟨k, δ, hδ, fun g H hH hHb hg => h (fun y => y + χ y • H (K y))
      ⟨contDiff_id.add (χs.smul (hH.comp hK)), ?_⟩ g.image ?_⟩
    · simp only [add_sub_cancel_left]
      exact hb H hH hHb
    · change (fun y => y + χ y • H (K y)) '' range f.toFun = range g.toFun
      rw [← range_comp]
      congr 1
      funext x
      have h1 : χ (f.toFun x) = 1 := χ1.self_of_nhdsSet _ (mem_range_self x)
      simp only [Function.comp_apply, h1, one_smul, hKf, hg]

/-! ### Submanifolds of the ball as subsets and with tangent spaces -/

theorem mapsOnto_of {A : E n →L[ℝ] E n} (hA : ∀ v, A v = 0 → v = 0) {T T' : Submodule ℝ (E n)}
    (h : ∀ v ∈ T, A v ∈ T') (hd : Module.finrank ℝ T = Module.finrank ℝ T') : MapsOnto A T T' := by
  let f : T →ₗ[ℝ] T' := (A : E n →ₗ[ℝ] E n).restrict h
  have hf : Function.Injective f := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun v hv => Subtype.ext (hA v ?_))
    exact congrArg Subtype.val hv
  exact ⟨LinearMap.linearEquivOfInjective f hf hd, fun v => rfl⟩

theorem chart_deriv_inj (Φ : OpenPartialHomeomorph (E n) (E n)) (h1 : ContDiffOn ℝ ∞ Φ Φ.source)
    (h2 : ContDiffOn ℝ ∞ Φ.symm Φ.target) {x : E n} (hx : x ∈ Φ.source) (v : E n)
    (hv : fderiv ℝ Φ x v = 0) : v = 0 := by
  rw [← (chart_inv Φ h1 h2 hx).1 v, hv, map_zero]

theorem finrank_comap (Φ : OpenPartialHomeomorph (E n) (E n)) (h1 : ContDiffOn ℝ ∞ Φ Φ.source)
    (h2 : ContDiffOn ℝ ∞ Φ.symm Φ.target) {x : E n} (hx : x ∈ Φ.source) (P : Submodule ℝ (E n)) :
    Module.finrank ℝ (P.comap (fderiv ℝ Φ x : E n →ₗ[ℝ] E n)) = Module.finrank ℝ P := by
  let A : E n ≃ₗ[ℝ] E n := LinearEquiv.ofInjectiveEndo (fderiv ℝ Φ x : E n →ₗ[ℝ] E n)
    (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 (chart_deriv_inj Φ h1 h2 hx)))
  have h3 : P.comap (fderiv ℝ Φ x : E n →ₗ[ℝ] E n) = P.map (A.symm : E n →ₗ[ℝ] E n) := by
    rw [← Submodule.comap_equiv_eq_map_symm]
    rfl
  rw [h3]
  exact LinearEquiv.finrank_map_eq A.symm P

theorem eq_comap {A : E n →L[ℝ] E n} (hA : ∀ v, A v = 0 → v = 0) {T P : Submodule ℝ (E n)}
    (h : MapsOnto A T P) : T = P.comap (A : E n →ₗ[ℝ] E n) := by
  obtain ⟨e, he⟩ := h
  refine le_antisymm (fun v hv => ?_) (fun v hv => ?_)
  · have := (e ⟨v, hv⟩).2
    rwa [he] at this
  · obtain ⟨w, hw⟩ := e.surjective ⟨_, hv⟩
    have h1 : A w = A v := by rw [← he, hw]; rfl
    have h2 : (w : E n) - v = 0 := hA _ (by rw [map_sub, h1, sub_self])
    rw [← sub_eq_zero.1 h2]
    exact w.2

/-- `Φ` straightens the subset `N` of the ball of radius `r` to `P`. -/
def Slice (d : ℕ) (r : ℝ) (N : Set (E n)) (Φ : OpenPartialHomeomorph (E n) (E n))
    (P : Submodule ℝ (E n)) : Prop :=
  ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧ Module.finrank ℝ P = d ∧
    N ∩ Φ.source = closedBall 0 r ∩ (Φ.source ∩ Φ ⁻¹' P)

/-- If `F` maps `N` into `N'`, its derivative maps tangent vectors of `N` which point into the ball
to tangent vectors of `N'`. -/
theorem slice_inward {d' : ℕ} {r r' : ℝ} {N N' : Set (E n)} {Φ Φ' : OpenPartialHomeomorph (E n) (E n)}
    {P P' : Submodule ℝ (E n)} (h : Slice d r N Φ P) (h' : Slice d' r' N' Φ' P') {F : E n → E n}
    (hF : ContDiff ℝ ∞ F) (hm : MapsTo F N N') {x : E n} (hx : x ∈ N) (h0 : x ∈ Φ.source)
    (h0' : F x ∈ Φ'.source) {v : E n} (hvP : fderiv ℝ Φ x v ∈ P)
    (hin : ‖x‖ < r ∨ inner ℝ x v < 0) : fderiv ℝ Φ' (F x) (fderiv ℝ F x v) ∈ P' := by
  obtain ⟨h1, h2, hP, hS⟩ := h
  obtain ⟨h1', h2', hP', hS'⟩ := h'
  have hxr : ‖x‖ ≤ r := by simpa using (hS.subset ⟨hx, h0⟩).1
  set c : ℝ → E n := fun u => Φ.symm (Φ x + u • fderiv ℝ Φ x v) with hc
  have b1 : HasDerivAt (fun u : ℝ => Φ x + u • fderiv ℝ Φ x v) (fderiv ℝ Φ x v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ Φ x v)).const_add (Φ x)
  have b2 : HasDerivAt c v 0 := by
    have := HasFDerivAt.comp_hasDerivAt (l := Φ.symm) (l' := fderiv ℝ Φ.symm (Φ x)) 0 (by
        simpa using ((chart_symm_at Φ h2 (Φ.map_source h0)).differentiableAt
          (by simp)).hasFDerivAt) b1
    rwa [(chart_inv Φ h1 h2 h0).1] at this
  have c0 : c 0 = x := by simp [hc, Φ.left_inv h0]
  have hball : ∀ᶠ u in 𝓝[>] (0 : ℝ), ‖c u‖ ≤ r := by
    rcases hin with hin | hin
    · have : ∀ᶠ u in 𝓝 (0 : ℝ), ‖c u‖ < r :=
        b2.continuousAt.norm.eventually_lt_const (by simpa only [c0] using hin)
      filter_upwards [this.filter_mono nhdsWithin_le_nhds] with u hu using hu.le
    · have b3 : HasDerivAt (fun u => ‖c u‖ ^ 2) (2 * inner ℝ x v) 0 := by
        have := b2.norm_sq
        rwa [c0] at this
      have b4 := b3.tendsto_slope_zero_right.eventually_lt_const (u := 0) (by linarith)
      filter_upwards [b4, self_mem_nhdsWithin] with u hu hu0
      have hu0' : 0 < u := hu0
      rw [zero_add, c0, smul_eq_mul] at hu
      have h5 : ‖c u‖ ^ 2 - ‖x‖ ^ 2 < 0 := by
        by_contra hcon
        push Not at hcon
        have := mul_nonneg (inv_nonneg.2 hu0'.le) hcon
        linarith
      have h6 : ‖c u‖ < ‖x‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
      linarith
  have xP : Φ x ∈ P := (hS.subset ⟨hx, h0⟩).2.2
  have m1 : ∀ᶠ u : ℝ in 𝓝 0, Φ x + u • fderiv ℝ Φ x v ∈ Φ.target :=
    b1.continuousAt.eventually_mem (Φ.open_target.mem_nhds (by simpa using Φ.map_source h0))
  have b6 : HasDerivAt (fun u => F (c u)) (fderiv ℝ F x v) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := F) 0 (by
      rw [c0]; exact ((hF.differentiable (by simp)) x).hasFDerivAt) b2
  have m2 : ∀ᶠ u : ℝ in 𝓝 0, F (c u) ∈ Φ'.source :=
    b6.continuousAt.eventually_mem (Φ'.open_source.mem_nhds (by rwa [c0]))
  have b5 : HasDerivAt (fun u => Φ' (F (c u))) (fderiv ℝ Φ' (F x) (fderiv ℝ F x v)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := Φ') 0 (by
      rw [c0]; exact ((chart_at Φ' h1' h0').differentiableAt (by simp)).hasFDerivAt) b6
  refine deriv_mem_right P' _ _ b5 (by rw [c0]; exact (hS'.subset ⟨hm hx, h0'⟩).2.2) ?_
  filter_upwards [hball, m1.filter_mono nhdsWithin_le_nhds,
    m2.filter_mono nhdsWithin_le_nhds] with u u0 u1 u2
  have s1 : c u ∈ N := by
    refine (hS.superset ⟨by simpa using u0, Φ.map_target u1, ?_⟩).1
    change Φ (Φ.symm (Φ x + u • fderiv ℝ Φ x v)) ∈ P
    rw [Φ.right_inv u1]
    exact P.add_mem xP (P.smul_mem _ hvP)
  exact (hS'.subset ⟨hm s1, u2⟩).2.2

/-- If `F` maps `N` into `N'`, its derivative maps tangent vectors of `N` to tangent vectors
of `N'`. -/
theorem slice_le {d' : ℕ} {r r' : ℝ} (hr : 0 < r) {N N' : Set (E n)}
    {Φ Φ' : OpenPartialHomeomorph (E n) (E n)}
    {P P' : Submodule ℝ (E n)} (h : Slice d r N Φ P) (h' : Slice d' r' N' Φ' P') {F : E n → E n}
    (hF : ContDiff ℝ ∞ F) (hm : MapsTo F N N') {x : E n} (hx : x ∈ N) (h0 : x ∈ Φ.source)
    (h0' : F x ∈ Φ'.source)
    (hT : ‖x‖ = r → P.comap (fderiv ℝ Φ x : E n →ₗ[ℝ] E n) ⊔ (Submodule.span ℝ {x})ᗮ = ⊤)
    {v : E n} (hv : fderiv ℝ Φ x v ∈ P) : fderiv ℝ Φ' (F x) (fderiv ℝ F x v) ∈ P' := by
  have hxr : ‖x‖ ≤ r := by simpa using (h.2.2.2.subset ⟨hx, h0⟩).1
  rcases hxr.lt_or_eq with hlt | heq
  · exact slice_inward h h' hF hm hx h0 h0' hv (Or.inl hlt)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [norm_zero] at heq
    exact hr.ne heq
  obtain ⟨w, hw, hpos⟩ := of_transverse hx0 (hT heq)
  have hw' : fderiv ℝ Φ x w ∈ P := hw
  set s : ℝ := (|inner ℝ x v| + 1) / inner ℝ x w with hs
  have hsw : s * inner ℝ x w = |inner ℝ x v| + 1 := div_mul_cancel₀ _ hpos.ne'
  have a1 := slice_inward (v := v - s • w) h h' hF hm hx h0 h0'
    (by rw [map_sub, map_smul]; exact P.sub_mem hv (P.smul_mem _ hw')) (Or.inr (by
      rw [inner_sub_right, inner_smul_right, hsw]
      linarith [le_abs_self (inner ℝ x v)]))
  have a2 := slice_inward (v := -w) h h' hF hm hx h0 h0'
    (by rw [map_neg]; exact P.neg_mem hw') (Or.inr (by
      rw [inner_neg_right]
      linarith))
  have a3 := P'.sub_mem a1 (P'.smul_mem s a2)
  simpa using a3

/-- Forget the tangent spaces. -/
def toSubset {r : ℝ} (N : TangentNeatSubmanifold n d r) : UnorientedNeatSubmanifold n d r where
  carrier := N.carrier
  isNeat := by
    refine ⟨N.isCompact, N.smooth.1, fun x hx => ?_⟩
    obtain ⟨Φ, h0, h1, h2, P, hP, hS, hT⟩ := N.smooth.2 x hx
    refine ⟨Φ, h0, h1, h2, P, hP, hS, fun hxr => ?_⟩
    rw [← eq_comap (chart_deriv_inj Φ h1 h2 h0) (hT ⟨x, hx⟩ h0)]
    exact N.transverse ⟨x, hx⟩ hxr

/-- Every compact properly embedded submanifold of the ball has tangent spaces. -/
theorem exists_tangent {r : ℝ} (hr : 0 < r) (N : UnorientedNeatSubmanifold n d r) :
    ∃ N' : TangentNeatSubmanifold n d r, toSubset N' = N := by
  choose Φ h0 h1 h2 P hP hS hT using fun x : N.carrier => N.isNeat.2.2 x.1 x.2
  let S : UnorientedSet n := ⟨N.carrier, fun x => (P x).comap (fderiv ℝ (Φ x) x : E n →ₗ[ℝ] E n)⟩
  have hsm : S.IsSmoothIn d (closedBall 0 r) := by
    refine ⟨N.isNeat.2.1, fun x hx => ?_⟩
    refine ⟨Φ ⟨x, hx⟩, h0 ⟨x, hx⟩, h1 _, h2 _, P ⟨x, hx⟩, hP _, hS _, fun y hy => ?_⟩
    refine mapsOnto_of (chart_deriv_inj _ (h1 _) (h2 _) hy) (fun v hv => ?_) ?_
    · have := slice_le hr (N := N.carrier) (N' := N.carrier) (F := id) ⟨h1 y, h2 y, hP y, hS y⟩
        ⟨h1 ⟨x, hx⟩, h2 _, hP _, hS _⟩ contDiff_id (mapsTo_id _) y.2 (h0 y) hy (hT y) hv
      simpa using this
    · exact (finrank_comap _ (h1 y) (h2 y) (h0 y) (P y)).trans ((hP y).trans (hP _).symm)
  exact ⟨⟨S, N.isNeat.1, hsm, fun x hx => hT x hx⟩, rfl⟩

/-- For `F` close to the identity, the derivative of `F` maps the tangent spaces of `N` onto those
of `F(N)`. -/
theorem image_tangent {r : ℝ} (hr : 0 < r) (N N' : TangentNeatSubmanifold n d r) {F : E n → E n}
    (hF : ContDiff ℝ ∞ F) (hi : ∀ x v, fderiv ℝ F x v = 0 → v = 0)
    (h : F '' N.carrier = N'.carrier) :
    IsUnorientedImage F N.toUnorientedSet N'.toUnorientedSet := by
  refine ⟨h, fun x y hxy => ?_⟩
  obtain ⟨y, hy⟩ := y
  simp only at hxy
  subst hxy
  obtain ⟨Φ, h0, h1, h2, P, hP, hS, hT⟩ := N.smooth.2 x.1 x.2
  obtain ⟨Φ', h0', h1', h2', P', hP', hS', hT'⟩ := N'.smooth.2 _ hy
  have e1 := eq_comap (chart_deriv_inj Φ h1 h2 h0) (hT x h0)
  have e2 := eq_comap (chart_deriv_inj Φ' h1' h2' h0') (hT' ⟨F x, hy⟩ h0')
  refine mapsOnto_of (hi x) (fun v hv => ?_) ?_
  · rw [e1] at hv
    rw [e2]
    exact slice_le hr ⟨h1, h2, hP, hS⟩ ⟨h1', h2', hP', hS'⟩ hF
      (fun z hz => h.subset (mem_image_of_mem F hz)) x.2 h0 h0'
      (fun hxr => by rw [← e1]; exact N.transverse x hxr) hv
  · rw [e1, e2]
    exact (finrank_comap Φ h1 h2 h0 P).trans (hP.trans (hP'.symm.trans
      (finrank_comap Φ' h1' h2' h0' P').symm))

theorem toSubset_injective {r : ℝ} (hr : 0 < r) :
    Function.Injective (toSubset : TangentNeatSubmanifold n d r → _) := fun N N' h =>
  unoriented_ext hr N N' (congrArg UnorientedNeatSubmanifold.carrier h)

/-! ### Embeddings are the injective immersions -/

/-- A map which is an immersion along a linear subspace has a smooth left inverse near a point. -/
theorem local_left_inverse (P : Submodule ℝ (E n)) (G : E n → E n) (z₀ : E n) (hz : z₀ ∈ P)
    (hG : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ G z) (hi : ∀ v ∈ P, fderiv ℝ G z₀ v = 0 → v = 0) :
    ∃ L : E n → E n, (∀ᶠ y in 𝓝 (G z₀), ContDiffAt ℝ ∞ L y) ∧
      ∀ᶠ z in 𝓝 z₀, z ∈ P → L (G z) = z := by
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective
    ((fderiv ℝ G z₀ : E n →ₗ[ℝ] E n) ∘ₗ P.subtype)
    (LinearMap.ker_eq_bot'.2 fun v hv => Subtype.ext (hi v v.2 hv))
  let lc : E n →L[ℝ] P := LinearMap.toContinuousLinearMap l
  let p₀ : P := ⟨z₀, hz⟩
  let g : P → P := fun p => lc (G p)
  have hval : Tendsto (Subtype.val : P → E n) (𝓝 p₀) (𝓝 z₀) := continuous_subtype_val.continuousAt
  have g1 : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ g p := by
    filter_upwards [hval.eventually hG] with p hp
    exact lc.contDiff.contDiffAt.comp p (ContDiffAt.comp p hp P.subtypeL.contDiff.contDiffAt)
  have g0 : ContDiffAt ℝ ∞ g p₀ := g1.self_of_nhds
  have g2 : HasFDerivAt g ((ContinuousLinearEquiv.refl ℝ P : P ≃L[ℝ] P) : P →L[ℝ] P) p₀ := by
    have h1 : HasFDerivAt G (fderiv ℝ G z₀) (P.subtypeL p₀) :=
      (hG.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h2 := lc.hasFDerivAt.comp p₀ (h1.comp p₀ P.subtypeL.hasFDerivAt)
    have h3 : lc ∘L (fderiv ℝ G z₀ ∘L P.subtypeL) =
        ((ContinuousLinearEquiv.refl ℝ P : P ≃L[ℝ] P) : P →L[ℝ] P) := by
      ext1 v
      exact LinearMap.congr_fun hl v
    rw [h3] at h2
    exact h2
  let e := g0.toOpenPartialHomeomorph g g2 (by simp)
  have he : ∀ p, e p = g p := fun p => rfl
  have e0 : p₀ ∈ e.source := g0.mem_toOpenPartialHomeomorph_source g2 (by simp)
  have g3 : ∀ᶠ p in 𝓝 p₀, ∃ A : P ≃L[ℝ] P, (A : P →L[ℝ] P) = fderiv ℝ g p := by
    have h1 : ContinuousAt (fderiv ℝ g) p₀ := (g0.fderiv_right (m := 0) (by simp)).continuousAt
    refine h1.eventually_mem (s := range ((↑) : (P ≃L[ℝ] P) → P →L[ℝ] P)) ?_
    rw [g2.fderiv]
    exact ContinuousLinearEquiv.nhds _
  have t0 : e.symm (g p₀) = p₀ := e.left_inv e0
  have e1 : ∀ᶠ q in 𝓝 (g p₀), ContDiffAt ℝ ∞ e.symm q := by
    have h1 : Tendsto e.symm (𝓝 (g p₀)) (𝓝 p₀) := by
      have := e.continuousAt_symm (e.map_source e0)
      rw [ContinuousAt, he, t0] at this
      exact this
    filter_upwards [h1.eventually (g1.and g3), e.open_target.mem_nhds (e.map_source e0)]
      with q ⟨h2, A, hA⟩ hq
    refine e.contDiffAt_symm (f₀' := A) hq ?_ h2
    rw [hA]
    exact (h2.differentiableAt (by simp)).hasFDerivAt
  refine ⟨fun y => (e.symm (lc y) : E n), ?_, ?_⟩
  · filter_upwards [(lc.continuous.continuousAt (x := G z₀)).eventually e1] with y hy
    exact P.subtypeL.contDiff.contDiffAt.comp y (hy.comp y lc.contDiff.contDiffAt)
  · have h1 : ∀ᶠ p in 𝓝 p₀, e.symm (g p) = p := by
      filter_upwards [e.open_source.mem_nhds e0] with p hp using e.left_inv hp
    rw [nhds_subtype_eq_comap, eventually_comap] at h1
    filter_upwards [h1] with z hz' hzP
    exact congrArg Subtype.val (hz' ⟨z, hzP⟩ rfl)

/-- A smooth injective immersion of a compact submanifold of the ball has a smooth inverse. -/
theorem inverse_of_immersion {r : ℝ} (N : TangentNeatSubmanifold n d r) (F : E n → E n)
    (hF : ContDiff ℝ ∞ F) (hinj : InjOn F N.carrier)
    (himm : ∀ x : N.carrier, ∀ v ∈ N.tangent x, fderiv ℝ F x v = 0 → v = 0) :
    ∃ G : E n → E n, ContDiff ℝ ∞ G ∧ ∀ x ∈ N.carrier, G (F x) = x := by
  let t : E n → Set (E n) := fun y => {z | ∀ x ∈ N.carrier, F x = y → z = x}
  have ht : ∀ y, Convex ℝ (t y) := by
    intro y z hz w hw a b _ _ hab x hx hxy
    rw [hz x hx hxy, hw x hx hxy]
    exact Convex.combo_self hab x
  have hloc : ∀ y₀ : E n, ∃ g : E n → E n,
      (∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ g y) ∧ ∀ᶠ y in 𝓝 y₀, g y ∈ t y := by
    intro y₀
    by_cases hy₀ : y₀ ∈ F '' N.carrier
    · obtain ⟨x₀, hx₀, rfl⟩ := hy₀
      obtain ⟨Φ, h0, h1, h2, P, hP, hS, hT⟩ := N.smooth.2 x₀ hx₀
      have z0 : Φ.symm (Φ x₀) = x₀ := Φ.left_inv h0
      have hG : ∀ᶠ z in 𝓝 (Φ x₀), ContDiffAt ℝ ∞ (fun z => F (Φ.symm z)) z := by
        filter_upwards [Φ.open_target.mem_nhds (Φ.map_source h0)] with z hz
        exact hF.contDiffAt.comp z (chart_symm_at Φ h2 hz)
      have hd : ∀ v, fderiv ℝ (fun z => F (Φ.symm z)) (Φ x₀) v =
          fderiv ℝ F x₀ (fderiv ℝ Φ.symm (Φ x₀) v) := by
        intro v
        have a1 : HasFDerivAt F (fderiv ℝ F x₀) (Φ.symm (Φ x₀)) := by
          rw [z0]; exact ((hF.differentiable (by simp)) x₀).hasFDerivAt
        have a2 := ((chart_symm_at Φ h2 (Φ.map_source h0)).differentiableAt
          (by simp)).hasFDerivAt
        have a3 := (a1.comp (Φ x₀) a2).fderiv
        exact congrArg (fun A : E n →L[ℝ] E n => A v) a3
      have e1 := eq_comap (chart_deriv_inj Φ h1 h2 h0) (hT ⟨x₀, hx₀⟩ h0)
      obtain ⟨L, L1, L2⟩ := local_left_inverse P (fun z => F (Φ.symm z)) (Φ x₀)
        (hS.subset ⟨hx₀, h0⟩).2.2 hG (by
          intro v hv hv0
          rw [hd] at hv0
          have a4 := (chart_inv Φ h1 h2 h0).2 v
          have a5 : fderiv ℝ Φ.symm (Φ x₀) v ∈ N.tangent ⟨x₀, hx₀⟩ := by
            rw [e1]
            change fderiv ℝ Φ x₀ (fderiv ℝ Φ.symm (Φ x₀) v) ∈ P
            rwa [a4]
          rw [← a4, himm ⟨x₀, hx₀⟩ _ a5 hv0, map_zero])
      simp only [z0] at L1
      have L0 : L (F x₀) = Φ x₀ := by
        have := L2.self_of_nhds (hS.subset ⟨hx₀, h0⟩).2.2
        simpa only [z0] using this
      refine ⟨fun y => Φ.symm (L y), ?_, ?_⟩
      · have hLt : ∀ᶠ y in 𝓝 (F x₀), L y ∈ Φ.target :=
          L1.self_of_nhds.continuousAt.eventually_mem
            (Φ.open_target.mem_nhds (by rw [L0]; exact Φ.map_source h0))
        filter_upwards [L1, hLt] with y hy hy'
        exact (chart_symm_at Φ h2 hy').comp y hy
      · have hO : ∀ᶠ x in 𝓝 x₀, x ∈ Φ.source ∧ (Φ x ∈ P → L (F (Φ.symm (Φ x))) = Φ x) :=
          Filter.Eventually.and (Φ.open_source.mem_nhds h0)
            ((chart_at Φ h1 h0).continuousAt.eventually L2)
        obtain ⟨O, hO1, hO2, hO3⟩ := _root_.eventually_nhds_iff.1 hO
        have hK : IsClosed (F '' (N.carrier \ O)) :=
          ((N.isCompact.diff hO2).image hF.continuous).isClosed
        have hK0 : F x₀ ∉ F '' (N.carrier \ O) := by
          rintro ⟨x, hx, hxx⟩
          rw [hinj hx.1 hx₀ hxx] at hx
          exact hx.2 hO3
        filter_upwards [hK.isOpen_compl.mem_nhds hK0] with y hy x hx hxy
        have hxO : x ∈ O := by
          by_contra hcon
          exact hy ⟨x, ⟨hx, hcon⟩, hxy⟩
        obtain ⟨b1, b2⟩ := hO1 x hxO
        have b3 := b2 (hS.subset ⟨hx, b1⟩).2.2
        rw [Φ.left_inv b1, hxy] at b3
        change Φ.symm (L y) = x
        rw [b3, Φ.left_inv b1]
    · have hK : IsClosed (F '' N.carrier) := (N.isCompact.image hF.continuous).isClosed
      refine ⟨fun _ => 0, Eventually.of_forall fun _ => contDiffAt_const, ?_⟩
      filter_upwards [hK.isOpen_compl.mem_nhds hy₀] with y hy x hx hxy
      exact absurd ⟨x, hx, hxy⟩ hy
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤)
    (modelWithCornersSelf ℝ (E n)) (t := t) ht (by
      intro y₀
      obtain ⟨g, hg1, hg2⟩ := hloc y₀
      refine ⟨_, hg1.and hg2, g, ?_, fun y hy => hy.2⟩
      rw [contMDiffOn_iff_contDiffOn]
      exact fun y hy => hy.1.contDiffWithinAt)
  exact ⟨g, g.contMDiff.contDiff, fun x hx => hg (F x) x hx rfl⟩

/-- The members of `NeatEmbedding` are exactly the smooth injective immersions whose image is a
properly embedded submanifold of the ball. -/
theorem neatEmbedding_iff {r : ℝ} (hr : 0 < r) (N : TangentNeatSubmanifold n d r)
    (f : N.carrier → E n) (hf : IsNeat d r (range f)) :
    (∃ e : NeatEmbedding (toSubset N), e.toFun = f) ↔
      Function.Injective f ∧ ∃ F : E n → E n, ContDiff ℝ ∞ F ∧ (∀ x : N.carrier, F x = f x) ∧
        ∀ x : N.carrier, ∀ v ∈ N.tangent x, fderiv ℝ F x v = 0 → v = 0 := by
  constructor
  · rintro ⟨e, rfl⟩
    obtain ⟨F, hF, hFe⟩ := e.smooth
    obtain ⟨G, hG, hGe⟩ := e.smooth_inverse
    refine ⟨fun x y hxy => Subtype.ext ?_, F, hF, hFe, fun x v hv h0 => ?_⟩
    · have h1 := hGe x
      have h2 := hGe y
      rw [hxy, h2] at h1
      exact h1.symm
    · obtain ⟨Φ, k0, k1, k2, P, hP, hS, hT⟩ := N.smooth.2 x.1 x.2
      have e1 := eq_comap (chart_deriv_inj Φ k1 k2 k0) (hT x k0)
      have hH : ContDiff ℝ ∞ fun y => G (F y) - y := (hG.comp hF).sub contDiff_id
      have hslice : Slice 0 0 ({0} : Set (E n)) (OpenPartialHomeomorph.refl (E n)) ⊥ := by
        refine ⟨contDiff_id.contDiffOn, contDiff_id.contDiffOn, finrank_bot ℝ (E n), ?_⟩
        ext y
        simp
      have h3 := slice_le hr ⟨k1, k2, hP, hS⟩ hslice hH
        (fun y hy => by
          change G (F y) - y = 0
          rw [hFe ⟨y, hy⟩]
          exact sub_eq_zero.2 (hGe ⟨y, hy⟩)) x.2 k0 (mem_univ _)
        (fun hxr => by rw [← e1]; exact N.transverse x hxr) (v := v) (by rw [e1] at hv; exact hv)
      have h4 : fderiv ℝ (OpenPartialHomeomorph.refl (E n)) (G (F x) - x.1) =
          ContinuousLinearMap.id ℝ (E n) := fderiv_id
      have h5 : fderiv ℝ (fun y => G (F y) - y) x.1 =
          fderiv ℝ G (F x) ∘L fderiv ℝ F x - ContinuousLinearMap.id ℝ (E n) :=
        ((((hG.differentiable (by simp)) (F x)).hasFDerivAt.comp x.1
          ((hF.differentiable (by simp)) x.1).hasFDerivAt).sub (hasFDerivAt_id x.1)).fderiv
      rw [h4, h5, Submodule.mem_bot] at h3
      have h6 : fderiv ℝ G (F x) (fderiv ℝ F x v) - v = 0 := h3
      rw [h0, map_zero, zero_sub, neg_eq_zero] at h6
      exact h6
  · rintro ⟨hinj, F, hF, hFf, himm⟩
    obtain ⟨G, hG, hGF⟩ := inverse_of_immersion N F hF (fun x hx y hy hxy =>
      congrArg Subtype.val (@hinj ⟨x, hx⟩ ⟨y, hy⟩ (by rw [← hFf, ← hFf]; exact hxy))) himm
    exact ⟨⟨f, ⟨F, hF, hFf⟩, ⟨G, hG, fun x =>
      (congrArg G (hFf x)).symm.trans (hGF x x.2)⟩, hf⟩, rfl⟩

/-- Two embeddings have the same image iff they differ by a diffeomorphism of their domains. So the
fibres of the map `f ↦ f(N₀)` are the classes under reparametrization. -/
theorem image_eq_iff {r : ℝ} {N₀ N₁ : UnorientedNeatSubmanifold n d r} (f : NeatEmbedding N₀)
    (g : NeatEmbedding N₁) : f.image = g.image ↔ ∃ φ : N₀.carrier ≃ N₁.carrier,
      (∃ A : E n → E n, ContDiff ℝ ∞ A ∧ ∀ x : N₀.carrier, A x = φ x) ∧
      (∃ B : E n → E n, ContDiff ℝ ∞ B ∧ ∀ y : N₁.carrier, B y = φ.symm y) ∧
      ∀ x, g.toFun (φ x) = f.toFun x := by
  constructor
  · intro h
    have hr : range f.toFun = range g.toFun := congrArg UnorientedNeatSubmanifold.carrier h
    obtain ⟨F, hF, hFf⟩ := f.smooth
    obtain ⟨F', hF', hFf'⟩ := f.smooth_inverse
    obtain ⟨G, hG, hGg⟩ := g.smooth
    obtain ⟨G', hG', hGg'⟩ := g.smooth_inverse
    have hx : ∀ x, ∃ y, g.toFun y = f.toFun x := fun x => hr.subset (mem_range_self x)
    have hy : ∀ y, ∃ x, f.toFun x = g.toFun y := fun y => hr.superset (mem_range_self y)
    choose a ha using hx
    choose b hb using hy
    have h1 : ∀ x, b (a x) = x := fun x => Subtype.ext (by
      rw [← hFf' (b (a x)), hb, ha, hFf'])
    have h2 : ∀ y, a (b y) = y := fun y => Subtype.ext (by
      rw [← hGg' (a (b y)), ha, hb, hGg'])
    refine ⟨⟨a, b, h1, h2⟩, ⟨fun x => G' (F x), hG'.comp hF, fun x => ?_⟩,
      ⟨fun y => F' (G y), hF'.comp hG, fun y => ?_⟩, ha⟩
    · change G' (F x) = a x
      rw [hFf, ← ha, hGg']
    · change F' (G y) = b y
      rw [hGg, ← hb, hFf']
  · rintro ⟨φ, -, -, h⟩
    refine subset_ext ?_
    change range f.toFun = range g.toFun
    rw [← funext h]
    exact φ.surjective.range_comp g.toFun

/-- Open sets of subsets give open sets of submanifolds with tangent spaces. -/
theorem open_preimage_toSubset {r : ℝ} (U : Set (UnorientedNeatSubmanifold n d r))
    (hU : IsOpen U) : IsOpen (toSubset ⁻¹' U : Set (TangentNeatSubmanifold n d r)) := by
  intro N₀ hN₀
  obtain ⟨k, ε, hε, h⟩ := (isOpen_iff_close U).1 hU _ hN₀
  exact ⟨k, ε, hε, fun F hF N hN => h F hF (toSubset N) hN.1⟩

/-- Open sets of submanifolds with tangent spaces give open sets of subsets. -/
theorem open_image_toSubset {r : ℝ} (hr : 0 < r) (V : Set (TangentNeatSubmanifold n d r))
    (hV : IsOpen V) : IsOpen (toSubset '' V) := by
  rw [isOpen_iff_close]
  rintro _ ⟨N₀, hN₀, rfl⟩
  obtain ⟨k, ε, hε, h⟩ := hV N₀ hN₀
  refine ⟨max k 1, min ε (1 / 2), lt_min hε (by norm_num), fun F hF N hN => ?_⟩
  obtain ⟨N', rfl⟩ := exists_tangent hr N
  have h1 : CloseToId 1 (1 / 2) F := ⟨hF.1, fun i hi x =>
    (hF.2 i (hi.trans (le_max_right _ _)) x).trans_le (min_le_right _ _)⟩
  exact ⟨N', h F ⟨hF.1, fun i hi x =>
    (hF.2 i (hi.trans (le_max_left _ _)) x).trans_le (min_le_left _ _)⟩ N'
      (image_tangent hr N₀ N' hF.1 (close_deriv_inj h1) hN), rfl⟩

theorem basic_preimage_toSubset {r : ℝ} (U : Set (UnorientedNeatSubmanifold n d r)) :
    tangentBasicSet r (toSubset ⁻¹' U) = unorientedBasicSet r U := rfl

theorem basic_image_toSubset {r : ℝ} (hr : 0 < r) (V : Set (TangentNeatSubmanifold n d r)) :
    unorientedBasicSet r (toSubset '' V) = tangentBasicSet r V := by
  rw [← basic_preimage_toSubset, preimage_image_eq _ (toSubset_injective hr)]

/-- Both descriptions of the submanifolds of the ball give the same sets `C(B,U)`. -/
theorem tangent_eq_unoriented (n d : ℕ) : tangentBasicSets n d = unorientedBasicSets n d := by
  ext s
  constructor
  · rintro ⟨r, hr, V, hV, rfl⟩
    exact ⟨r, hr, _, open_image_toSubset hr V hV, (basic_image_toSubset hr V).symm⟩
  · rintro ⟨r, hr, U, hU, rfl⟩
    exact ⟨r, hr, _, open_preimage_toSubset U hU, rfl⟩

end OMA.Aux

/-- Cover and intersection property for open sets of compact submanifolds of the ball without
orientation. This is the third part of `OMA.Aux.general`, whose first part is the variant for open
sets of oriented compact submanifolds. -/
theorem OMA.solution : type_of% @OMA.S_mo_481824.main := by
  intro n d
  obtain ⟨-, -, ⟨hcov, hint, -⟩, -, -⟩ := OMA.Aux.general n d
  refine ⟨OMA.Aux.tangent_eq_unoriented n d ▸ hcov, fun r r' hr hr' U U' hU hU' M hM => ?_⟩
  obtain ⟨r'', h1, V, hV, h2, h3⟩ := hint r r' hr hr' _ _
    (OMA.Aux.open_preimage_toSubset U hU) (OMA.Aux.open_preimage_toSubset U' hU') M hM
  refine ⟨r'', h1, _, OMA.Aux.open_image_toSubset h1 V hV, ?_⟩
  rw [OMA.Aux.basic_image_toSubset h1 V]
  exact ⟨h2, h3⟩
