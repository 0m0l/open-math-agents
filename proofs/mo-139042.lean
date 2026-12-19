import OMAStatements.S_mo_139042
import Mathlib

open scoped Manifold ContDiff

lemma subs (s : Finset ℝ) (hs : s ⊆ {-1, 1}) : s = ∅ ∨ s = {-1} ∨ s = {1} ∨ s = {-1, 1} := by
  rw [Finset.subset_insert_iff, Finset.subset_singleton_iff] at hs
  by_cases h : (-1:ℝ) ∈ s
  · rcases hs with hs | hs
    · right; left
      rw [← Finset.insert_erase h, hs]; rfl
    · right; right; right
      rw [← Finset.insert_erase h, hs]
  · rw [Finset.erase_eq_of_notMem h] at hs
    tauto

lemma ai2 (s : Finset ℝ) (hs : s ⊆ {-1, 1}) : AffineIndependent ℝ ((↑) : s → ℝ) := by
  have h1 : AffineIndependent ℝ ![(-1:ℝ), 1] := affineIndependent_of_ne ℝ (by norm_num)
  have h2 := h1.range
  have h3 : Set.range ![(-1:ℝ), 1] = (({-1, 1} : Finset ℝ) : Set ℝ) := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty]; ext; simp; tauto
  rw [h3] at h2
  exact h2.mono (by exact_mod_cast hs)

lemma inter_h (s t : Finset ℝ) (hs : s ⊆ {-1, 1}) (ht : t ⊆ {-1, 1}) :
    convexHull ℝ (s : Set ℝ) ∩ convexHull ℝ (t : Set ℝ) ⊆ convexHull ℝ ((s ∩ t : Finset ℝ) : Set ℝ) := by
  by_cases hst : s ⊆ t
  · rw [Finset.inter_eq_left.mpr hst]; exact Set.inter_subset_left
  by_cases hts : t ⊆ s
  · rw [Finset.inter_eq_right.mpr hts]; exact Set.inter_subset_right
  rcases subs s hs with rfl | rfl | rfl | rfl <;> rcases subs t ht with rfl | rfl | rfl | rfl <;>
    simp_all

noncomputable def KK : Geometry.SimplicialComplex ℝ ℝ :=
  Geometry.SimplicialComplex.ofErase (({-1, 1} : Finset ℝ).powerset : Set (Finset ℝ))
    (fun s hs => ai2 s (Finset.mem_powerset.mp (Finset.mem_coe.mp hs)))
    (by
      intro s t hst hs
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
        Finset.coe_subset] at hs ⊢
      exact hst.trans hs)
    (fun s hs t ht => by
      rw [← Finset.coe_inter]
      exact inter_h s t (Finset.mem_powerset.mp (Finset.mem_coe.mp hs))
        (Finset.mem_powerset.mp (Finset.mem_coe.mp ht)))

lemma KK_faces {s : Finset ℝ} (hs : s ∈ KK.faces) : s ⊆ {-1, 1} := by
  exact Finset.mem_powerset.mp (Finset.mem_coe.mp hs.1)

lemma KK_space : KK.space = Set.Icc (-1 : ℝ) 1 := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [Geometry.SimplicialComplex.mem_space_iff] at hx
    obtain ⟨s, hs, hx⟩ := hx
    have h1 := convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.mpr (KK_faces hs)) hx
    rw [Finset.coe_pair, convexHull_pair, segment_eq_Icc (by norm_num)] at h1
    exact h1
  · intro x hx
    rw [Geometry.SimplicialComplex.mem_space_iff]
    refine ⟨{-1, 1}, ?_, ?_⟩
    · simp [KK]
    · rw [Finset.coe_pair, convexHull_pair, segment_eq_Icc (by norm_num)]; exact hx

lemma KK_fin : KK.faces.Finite := by
  exact (Finset.finite_toSet _).sdiff

lemma mem_cube {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : x ^ 3 ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := hx
  constructor <;> nlinarith [sq_nonneg x, mul_self_nonneg (x + 1), mul_self_nonneg (x - 1)]

lemma mem_K {x : ℝ} (hx : x ∈ KK.space) : x ∈ Set.Icc (-1 : ℝ) 1 := KK_space ▸ hx

noncomputable def cubeMap : KK.space → Set.Icc (-1 : ℝ) 1 :=
  fun x => ⟨(x : ℝ) ^ 3, mem_cube (mem_K x.2)⟩

lemma cubeMap_cont : Continuous cubeMap := by
  unfold cubeMap; fun_prop

lemma cubeMap_bij : Function.Bijective cubeMap := by
  constructor
  · intro a b hab
    have h : (a : ℝ) ^ 3 = (b : ℝ) ^ 3 := congrArg Subtype.val hab
    exact Subtype.ext ((Odd.strictMono_pow (by decide : Odd 3)).injective h)
  · rintro ⟨y, hy⟩
    have hc : ContinuousOn (fun x : ℝ => x ^ 3) (Set.Icc (-1) 1) := by fun_prop
    obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hc
      (by norm_num at hy ⊢; exact hy)
    exact ⟨⟨x, KK_space ▸ hx⟩, Subtype.ext hxy⟩

instance : CompactSpace KK.space :=
  isCompact_iff_compactSpace.mp (KK_space ▸ isCompact_Icc)

noncomputable def tau : KK.space ≃ₜ Set.Icc (-1 : ℝ) 1 :=
  (show Continuous (Equiv.ofBijective cubeMap cubeMap_bij) from cubeMap_cont).homeoOfEquivCompactToT2

lemma tau_val (x : KK.space) : ((tau x : Set.Icc (-1:ℝ) 1) : ℝ) = (x : ℝ) ^ 3 := rfl

instance factM11 : Fact ((-1:ℝ) < 1) := ⟨by norm_num⟩

noncomputable def ee : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_139042.main) := by
  intro h
  have hτ : OMA.S_mo_139042.SimplexwiseSmooth (𝓡∂ 1) KK tau := by
    intro s hs
    refine ⟨fun x => Set.projIcc (-1) 1 (by norm_num) (x ^ 3), ?_, ?_⟩
    · have hsub : convexHull ℝ (s : Set ℝ) ⊆ Set.Icc (-1) 1 := by
        rw [← KK_space]; exact Geometry.SimplicialComplex.convexHull_subset_space hs
      have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => x ^ 3) (Set.Icc (-1) 1) :=
        (contDiff_id.pow 3).contMDiff.contMDiffOn
      exact ((contMDiffOn_projIcc (x := (-1:ℝ)) (y := 1)).comp h1
        (fun x hx => mem_cube hx)).mono hsub
    · intro x _ hxK
      apply Subtype.ext
      rw [tau_val]
      simp only [Set.projIcc_of_mem _ (mem_cube (mem_K hxK))]
  let f : Set.Icc (-1:ℝ) 1 → EuclideanSpace ℝ (Fin 1) := fun m => ((tau.symm m : KK.space) : ℝ) • ee
  have hfP : OMA.S_mo_139042.SimplexwiseSmooth 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) KK
      (fun x => f (tau x)) := by
    intro s hs
    refine ⟨fun x => x • ee, (contDiff_id.smul contDiff_const).contMDiff.contMDiffOn, ?_⟩
    intro x _ hxK
    simp [f]
  have hfS : ContMDiffOn (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ f
      (tau '' {x : KK.space | (x : ℝ) ∈ (⊥ : Geometry.SimplicialComplex ℝ ℝ).space}) := by
    simp [Geometry.SimplicialComplex.space_bot]
  obtain ⟨g, hg, -, hlip, -⟩ := h 1 ℝ KK ⊥ bot_le KK_fin (EuclideanSpace ℝ (Fin 1))
    (EuclideanHalfSpace 1) (𝓡∂ 1) (Set.Icc (-1:ℝ) 1) tau hτ f hfP hfS (1/2) (by norm_num)
  let G : ℝ → EuclideanSpace ℝ (Fin 1) := fun t => g (Set.projIcc (-1) 1 (by norm_num) t)
  have hG : ContDiffOn ℝ ∞ G (Set.Icc (-1) 1) :=
    contMDiffOn_iff_contDiffOn.mp (hg.comp_contMDiffOn contMDiffOn_projIcc)
  have hnhds : Set.Icc (-1:ℝ) 1 ∈ nhds (0:ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hGd : DifferentiableAt ℝ G 0 :=
    (hG.differentiableOn (by simp)).differentiableAt hnhds
  let D : ℝ → EuclideanSpace ℝ (Fin 1) := fun t => G (t ^ 3) - t • ee
  have hD : LipschitzOnWith (Real.toNNReal (1/2)) D (Set.Icc (-1) 1) := by
    intro a ha b hb
    have key : ∀ (c : ℝ) (hc : c ∈ Set.Icc (-1:ℝ) 1),
        D c = g (tau ⟨c, KK_space ▸ hc⟩) - f (tau ⟨c, KK_space ▸ hc⟩) := by
      intro c hc
      have ht : tau ⟨c, KK_space ▸ hc⟩ = Set.projIcc (-1) 1 (by norm_num) (c ^ 3) := by
        apply Subtype.ext
        rw [tau_val, Set.projIcc_of_mem _ (mem_cube hc)]
      simp only [D, G, f]
      rw [ht]
      congr 1
      rw [← ht, Homeomorph.symm_apply_apply]
    rw [key a ha, key b hb]
    exact hlip _ _
  have hG0 : HasDerivAt G (deriv G 0) ((fun x : ℝ => x ^ 3) 0) := by
    rw [show (fun x : ℝ => x ^ 3) 0 = 0 by norm_num]; exact hGd.hasDerivAt
  have hc := (HasDerivAt.scomp (h := fun x : ℝ => x ^ 3) (0:ℝ) hG0 (hasDerivAt_pow 3 (0:ℝ))).sub ((hasDerivAt_id (0:ℝ)).smul_const ee)
  have hderiv : deriv D 0 = -ee := by
    have := hc.deriv
    rw [show D = ((G ∘ fun x : ℝ => x ^ 3) - fun y => id y • ee) from rfl, this]
    simp
  have hle := norm_deriv_le_of_lipschitzOn hnhds hD
  rw [hderiv, norm_neg] at hle
  simp [ee] at hle
  norm_num at hle
