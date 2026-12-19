import OMAStatements.S_mo_434432

/- ArcSamples.lean -/
section

open Set Filter
open scoped Topology

namespace CG

private theorem exists_interval_of_nhds {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {V : Set ℝ} (hV : V ∈ 𝓝 t) :
    ∃ a b, 0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧ Ioo a b ⊆ V := by
  obtain ⟨l, u, hmem, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  let a := (max 0 l + t) / 2
  let b := (min 1 u + t) / 2
  have ha : max 0 l < t := max_lt ht.1 hmem.1
  have hb : t < min 1 u := lt_min ht.2 hmem.2
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [a]
    linarith [le_max_left (0 : ℝ) l, ht.1]
  · dsimp [a]
    linarith
  · dsimp [b]
    linarith
  · dsimp [b]
    linarith [min_le_left (1 : ℝ) u, ht.2]
  · intro s hs
    apply hsub
    have hla : l ≤ a := by
      dsimp [a]
      linarith [le_max_right (0 : ℝ) l]
    have hbu : b ≤ u := by
      dsimp [b]
      linarith [min_le_right (1 : ℝ) u]
    exact ⟨hla.trans_lt hs.1, hs.2.trans_le hbu⟩

private theorem separate_at {E : Type*} [TopologicalSpace E] [T2Space E]
    (f : Fin 3 → ℝ → E) {t : ℝ} (hc : ∀ i, ContinuousAt (f i) t) :
    ∃ V ∈ 𝓝 t, ∀ i j, f i t ≠ f j t → Disjoint (f i '' V) (f j '' V) := by
  classical
  have hpair (p : Fin 3 × Fin 3) :
      ∃ V ∈ 𝓝 t, f p.1 t ≠ f p.2 t → Disjoint (f p.1 '' V) (f p.2 '' V) := by
    by_cases h : f p.1 t = f p.2 t
    · exact ⟨univ, univ_mem, fun h' => (h' h).elim⟩
    · obtain ⟨U, W, hU, hW, hUW⟩ := t2_separation_nhds h
      refine ⟨f p.1 ⁻¹' U ∩ f p.2 ⁻¹' W, inter_mem ((hc p.1).preimage_mem_nhds hU)
        ((hc p.2).preimage_mem_nhds hW), fun _ => hUW.mono ?_ ?_⟩
      · rintro _ ⟨s, hs, rfl⟩
        exact hs.1
      · rintro _ ⟨s, hs, rfl⟩
        exact hs.2
  choose V hV hD using hpair
  refine ⟨⋂ p, V p, Filter.iInter_mem.mpr hV, ?_⟩
  intro i j hij
  exact (hD (i,j) hij).mono (image_mono (iInter_subset V (i,j)))
    (image_mono (iInter_subset V (i,j)))

private theorem pairwise_fin_three {E : Type*} (x : Fin 3 → E)
    (h01 : x 0 ≠ x 1) (h02 : x 0 ≠ x 2) (h12 : x 1 ≠ x 2) :
    Pairwise fun i j => x i ≠ x j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | exact h01 | exact h02 | exact h12 |
      exact h01.symm | exact h02.symm | exact h12.symm

/-- A smaller interval either separates three arcs, or separates one arc from
two parametrizations that agree there. -/
theorem exists_separated_interval {E : Type*} [TopologicalSpace E] [T2Space E]
    (f : Fin 3 → ℝ → E) (hf : ∀ i, ContinuousOn (f i) (Icc 0 1))
    (hne : Function.Injective fun i => f i '' Icc (0 : ℝ) 1) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
      ((Pairwise fun i j => Disjoint (f i '' Ioo a b) (f j '' Ioo a b)) ∨
        ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ EqOn (f i) (f j) (Ioo a b) ∧
          Disjoint (f i '' Ioo a b) (f k '' Ioo a b)) := by
  classical
  have hsep (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ∃ a b : ℝ, 0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧
        ∀ i j, f i t ≠ f j t → Disjoint (f i '' Ioo a b) (f j '' Ioo a b) := by
    have hct i : ContinuousAt (f i) t :=
      (hf i t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2)
    obtain ⟨V, hV, hD⟩ := separate_at f hct
    obtain ⟨a, b, ha, hat, htb, hb, hsub⟩ := exists_interval_of_nhds ht hV
    exact ⟨a, b, ha, hat, htb, hb, fun i j h =>
      (hD i j h).mono (image_mono hsub) (image_mono hsub)⟩
  by_cases hall : ∃ t ∈ Ioo (0 : ℝ) 1, Pairwise fun i j => f i t ≠ f j t
  · obtain ⟨t, ht, hdist⟩ := hall
    obtain ⟨a, b, ha, hat, htb, hb, hD⟩ := hsep t ht
    exact ⟨a, b, ha, hat.trans htb, hb, .inl fun i j hij => hD i j (hdist hij)⟩
  have hex : ∃ t ∈ Ioo (0 : ℝ) 1, f 0 t ≠ f 1 t := by
    by_contra! heq
    have he : EqOn (f 0) (f 1) (Ioo (0 : ℝ) 1) := heq
    have hcl : Icc (0 : ℝ) 1 ⊆ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
    exact (by decide : (0 : Fin 3) ≠ 1)
      (hne ((he.of_subset_closure (hf 0) (hf 1) Ioo_subset_Icc_self hcl).image_eq))
  obtain ⟨t, ht, h01⟩ := hex
  obtain ⟨a, b, ha, hat, htb, hb, hD⟩ := hsep t ht
  have hI : Ioo a b ⊆ Ioo (0 : ℝ) 1 := fun _ h => ⟨ha.trans h.1, h.2.trans hb⟩
  have hp (s : ℝ) (hs : s ∈ Ioo a b) : f 0 s = f 2 s ∨ f 1 s = f 2 s := by
    have hne01 : f 0 s ≠ f 1 s := fun h =>
      (Set.disjoint_left.mp (hD 0 1 h01) (mem_image_of_mem _ hs)) (h ▸ mem_image_of_mem _ hs)
    by_contra! h
    exact hall ⟨s, hI hs, pairwise_fin_three (fun i => f i s) hne01 h.1 h.2⟩
  refine ⟨a, b, ha, hat.trans htb, hb, .inr ?_⟩
  rcases hp t ⟨hat, htb⟩ with h02 | h12
  · have h12 : f 1 t ≠ f 2 t := fun h => h01 (h02.trans h.symm)
    refine ⟨0, 2, 1, by decide, by decide, by decide, ?_, hD 0 1 h01⟩
    intro s hs
    rcases hp s hs with h | h
    · exact h
    · exact ((Set.disjoint_left.mp (hD 1 2 h12) (mem_image_of_mem _ hs))
        (h ▸ mem_image_of_mem _ hs)).elim
  · have h02 : f 0 t ≠ f 2 t := fun h => h01 (h.trans h12.symm)
    refine ⟨1, 2, 0, by decide, by decide, by decide, ?_, (hD 0 1 h01).symm⟩
    intro s hs
    rcases hp s hs with h | h
    · exact ((Set.disjoint_left.mp (hD 0 2 h02) (mem_image_of_mem _ hs))
        (h ▸ mem_image_of_mem _ hs)).elim
    · exact h

/-- An interval on which a continuous real coordinate varies supplies arbitrarily
many points with pairwise distinct rational values of that coordinate. -/
theorem exists_rational_samples (f : ℝ → ℝ) (a b : ℝ) (hf : ContinuousOn f (Ioo a b))
    (hne : ∃ x ∈ Ioo a b, ∃ y ∈ Ioo a b, f x ≠ f y) (n : ℕ) :
    ∃ t : Fin n → ℝ, (∀ i, t i ∈ Ioo a b) ∧ Function.Injective t ∧
      Function.Injective (f ∘ t) ∧ ∀ i, ∃ q : ℚ, f (t i) = q := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := hne
  obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ Ioo a b, ∃ y ∈ Ioo a b, f x < f y := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, hx, y, hy, h⟩
    · exact ⟨y, hy, x, hx, h⟩
  have hsub : uIcc x y ⊆ Ioo a b := by
    intro z hz
    exact ⟨(lt_min hx.1 hy.1).trans_le hz.1, hz.2.trans_lt (max_lt hx.2 hy.2)⟩
  have him : Icc (f x) (f y) ⊆ f '' Ioo a b := by
    simpa only [uIcc_of_le hxy.le] using
      (intermediate_value_uIcc (hf.mono hsub)).trans (image_mono hsub)
  obtain ⟨p, hxp, hpy⟩ := exists_rat_btwn hxy
  obtain ⟨q, hpq, hqy⟩ := exists_rat_btwn hpy
  have hpq' : p < q := by exact_mod_cast hpq
  let e := (Ioo_infinite hpq').natEmbedding (Ioo p q)
  let r (i : Fin n) : ℚ := (e i.val).val
  have hr : Function.Injective r := fun _ _ h =>
    Fin.ext (e.injective (Subtype.ext h))
  have hall (i : Fin n) : ∃ t ∈ Ioo a b, f t = (r i : ℝ) := by
    have hl : p < r i := (e i.val).property.1
    have hu : r i < q := (e i.val).property.2
    have hl' : (p : ℝ) < r i := by exact_mod_cast hl
    have hu' : (r i : ℝ) < q := by exact_mod_cast hu
    exact him ⟨hxp.le.trans hl'.le, hu'.le.trans hqy.le⟩
  choose t ht hft using hall
  have hin : Function.Injective (f ∘ t) := by
    intro i j h
    change f (t i) = f (t j) at h
    rw [hft i, hft j] at h
    exact hr (by exact_mod_cast h)
  exact ⟨t, ht, fun i j h => hin (congrArg f h), hin, fun i => ⟨r i, hft i⟩⟩

/-- A common set of parameter samples gives a distinct point for each arc and
parameter when the arcs have disjoint images. -/
theorem injective_arc_samples {ι E : Type*} {n : ℕ} {J : Set ℝ}
    (f : ι → ℝ → E) (t : Fin n → ℝ)
    (ht : ∀ i, t i ∈ J) (htinj : Function.Injective t) (hf : ∀ i, InjOn (f i) J)
    (hD : Pairwise fun i j => Disjoint (f i '' J) (f j '' J)) :
    Function.Injective (fun p : ι × Fin n => f p.1 (t p.2)) := by
  intro p q hpq
  change f p.1 (t p.2) = f q.1 (t q.2) at hpq
  have hi : p.1 = q.1 := by
    by_contra h
    exact (Set.disjoint_left.mp (hD h) (mem_image_of_mem _ (ht p.2)))
      (hpq ▸ mem_image_of_mem _ (ht q.2))
  apply Prod.ext hi
  apply htinj
  apply hf p.1 (ht p.2) (ht q.2)
  simpa only [hi] using hpq

end CG

end

/- ArcFrames.lean -/
section

namespace CG
open Set
noncomputable section
abbrev ArcSpace := EuclideanSpace ℝ (Fin 3)
abbrev Ax := Fin 3
structure Frame where
  origin : Ax → ℝ
  mat : Ax → Ax → ℝ

def Frame.coord (F : Frame) (x : ArcSpace) (i : Ax) : ℝ :=
  F.origin i + ∑ j, F.mat i j * x j

def isomFrame (g : ArcSpace ≃ᵢ ArcSpace) : Frame where
  origin i := g 0 i
  mat i j := (g.toRealAffineIsometryEquiv.linearIsometryEquiv
    ((EuclideanSpace.basisFun Ax ℝ) j)) i

theorem frame_formula (g : ArcSpace ≃ᵢ ArcSpace) (x : ArcSpace) (i : Ax) :
    (g x) i = (isomFrame g).coord x i := by
  let L := g.toRealAffineIsometryEquiv.linearIsometryEquiv
  have h1 : L x + g 0 = g x := by
    have he := g.toRealAffineIsometryEquiv.map_vadd (0 : ArcSpace) x
    simpa [L, vadd_eq_add] using he.symm
  have h2 : (∑ j, x j • (EuclideanSpace.basisFun Ax ℝ) j) = x := by
    simpa [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun Ax ℝ).toBasis.sum_repr x
  have h3 : L x = ∑ j, x j • L ((EuclideanSpace.basisFun Ax ℝ) j) := by
    calc
      _ = L (∑ j, x j • (EuclideanSpace.basisFun Ax ℝ) j) := congrArg L h2.symm
      _ = _ := by simp
  calc
    _ = (L x + g 0) i := congrArg (fun z : ArcSpace => z i) h1.symm
    _ = _ := by
      rw [h3]
      change (EuclideanSpace.proj i) ((∑ j, x j • L ((EuclideanSpace.basisFun Ax ℝ) j)) + g 0) = _
      rw [map_add, map_sum]
      simp [Frame.coord, isomFrame, L, add_comm, mul_comm]

def Frame.data (F : Frame) : Finset ℝ :=
  (Finset.univ.image F.origin) ∪
    (Finset.univ.image fun ij : Ax × Ax => F.mat ij.1 ij.2)

theorem Frame.data_card (F : Frame) : F.data.card ≤ 12 := by
  refine (Finset.card_union_le _ _).trans ?_
  have h := Finset.card_image_le (s := (Finset.univ : Finset Ax)) (f := F.origin)
  have h' := Finset.card_image_le (s := (Finset.univ : Finset (Ax × Ax))) (f := fun ij => F.mat ij.1 ij.2)
  simp at h h'; omega

def Known (K : IntermediateField ℚ ℝ) (F : Frame) : Prop :=
  (∀ i, F.origin i ∈ K) ∧ ∀ i j, F.mat i j ∈ K

theorem Frame.known_of_data {F : Frame} {K : IntermediateField ℚ ℝ}
    (h : (F.data : Set ℝ) ⊆ K) : Known K F := by
  refine ⟨fun i => h (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)),
    fun i j => h (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩))⟩

def idFrame : Frame := ⟨fun _ => 0, fun i j => if i = j then 1 else 0⟩
theorem idFrame_formula (x : ArcSpace) (i : Ax) : idFrame.coord x i = x i := by
  simp [idFrame, Frame.coord, ite_mul]
theorem idFrame_known (K : IntermediateField ℚ ℝ) : Known K idFrame := by
  refine ⟨fun _ => K.zero_mem, fun i j => ?_⟩
  by_cases h : i = j <;> simp [idFrame,h]

theorem Frame.coord_mem {F : Frame} {K : IntermediateField ℚ ℝ}
    (hF : Known K F) {x : ArcSpace} (hx : ∀ j, x j ∈ K) (i : Ax) : F.coord x i ∈ K :=
  K.add_mem (hF.1 i) (K.sum_mem fun j _ => K.mul_mem (hF.2 i j) (hx j))

theorem norm_alg {K : IntermediateField ℚ ℝ} {x : ArcSpace} (h : ∀ j, x j ∈ K) :
    IsAlgebraic K ‖x‖ := by
  have h2 : ‖x‖ ^ 2 ∈ K := by
    rw [EuclideanSpace.real_norm_sq_eq]; exact K.sum_mem fun j _ => K.pow_mem (h j) 2
  have h3 : IsIntegral K (‖x‖ ^ 2) := isIntegral_algebraMap (x := (⟨_, h2⟩ : K))
  exact (h3.of_pow (by decide : 0 < 2)).isAlgebraic

theorem dir_alg {K : IntermediateField ℚ ℝ} {x : ArcSpace} (h : ∀ j, x j ∈ K) (i : Ax) :
    IsAlgebraic K ((‖x‖⁻¹ • x) i) := by
  have hx : IsAlgebraic K (x i) := isAlgebraic_algebraMap (x := (⟨_, h i⟩ : K))
  change IsAlgebraic K (‖x‖⁻¹ * x i)
  exact mem_algebraicClosure_iff.mp ((algebraicClosure K ℝ).mul_mem
    ((algebraicClosure K ℝ).inv_mem (mem_algebraicClosure_iff.mpr (norm_alg h)))
    (mem_algebraicClosure_iff.mpr hx))

end
end CG

end

/- ArcPlane.lean -/
section

open scoped BigOperators

namespace CG

theorem Frame.exists_unequal_entry_of_agree {F H : Frame} (hne : F ≠ H)
    {x : ArcSpace} (hx : ∀ b, F.coord x b = H.coord x b) :
    ∃ b j, F.mat b j ≠ H.mat b j := by
  by_contra hn
  push Not at hn
  have hmat : F.mat = H.mat := funext (fun b => funext (hn b))
  have horigin : F.origin = H.origin := by
    funext b
    have h := hx b
    unfold Frame.coord at h
    rw [hmat] at h
    exact add_right_cancel h
  apply hne
  cases F
  cases H
  cases hmat
  cases horigin
  rfl

theorem isomFrame_injective : Function.Injective isomFrame := by
  intro g h he
  ext x i
  rw [frame_formula g x i, he, ← frame_formula h x i]

theorem Frame.pivot_formula {F H : Frame} {b j : Ax} {x : ArcSpace}
    (hp : F.mat b j ≠ H.mat b j) (hx : F.coord x b = H.coord x b) :
    x j = ((H.origin b + ∑ k ∈ Finset.univ.erase j, H.mat b k * x k) -
        (F.origin b + ∑ k ∈ Finset.univ.erase j, F.mat b k * x k)) /
      (F.mat b j - H.mat b j) := by
  have hf := Finset.sum_erase_add (s := Finset.univ) (fun k => F.mat b k * x k)
    (Finset.mem_univ j)
  have hh := Finset.sum_erase_add (s := Finset.univ) (fun k => H.mat b k * x k)
    (Finset.mem_univ j)
  unfold Frame.coord at hx
  rw [← hf, ← hh] at hx
  apply (eq_div_iff (sub_ne_zero.mpr hp)).mpr
  rw [mul_sub, mul_comm (x j) (F.mat b j), mul_comm (x j) (H.mat b j)]
  linarith

theorem Frame.pivot_mem {F H : Frame} {K : IntermediateField ℚ ℝ} {b j : Ax} {x : ArcSpace}
    (hF : Known K F) (hH : Known K H) (hp : F.mat b j ≠ H.mat b j)
    (hx : F.coord x b = H.coord x b) (hcoords : ∀ k, k ≠ j → x k ∈ K) :
    x j ∈ K := by
  rw [Frame.pivot_formula hp hx]
  apply K.div_mem _ (K.sub_mem (hF.2 b j) (hH.2 b j))
  apply K.sub_mem
  · exact K.add_mem (hH.1 b) (K.sum_mem fun k hk =>
      K.mul_mem (hH.2 b k) (hcoords k (Finset.ne_of_mem_erase hk)))
  · exact K.add_mem (hF.1 b) (K.sum_mem fun k hk =>
      K.mul_mem (hF.2 b k) (hcoords k (Finset.ne_of_mem_erase hk)))

theorem Frame.common_point_eq {F H : Frame} {b j : Ax} {x y : ArcSpace}
    (hp : F.mat b j ≠ H.mat b j) (hx : F.coord x b = H.coord x b)
    (hy : F.coord y b = H.coord y b) (hcoords : ∀ k, k ≠ j → x k = y k) :
    x = y := by
  ext k
  by_cases hk : k = j
  · subst k
    change x j = y j
    rw [Frame.pivot_formula hp hx, Frame.pivot_formula hp hy]
    have hsum (G : Frame) :
        (∑ k ∈ Finset.univ.erase j, G.mat b k * x k) =
          ∑ k ∈ Finset.univ.erase j, G.mat b k * y k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hcoords k (Finset.ne_of_mem_erase hk)]
    rw [hsum F, hsum H]
  · exact hcoords k hk

end CG

end

/- ArcTripleCore.lean -/
section

open Set

namespace CG

private theorem distinct_on_open_interval (x : ℝ → ArcSpace) {a b : ℝ}
    (hab : a < b) (hx : InjOn x (Ioo a b)) :
    ∃ u ∈ Ioo a b, ∃ v ∈ Ioo a b, x u ≠ x v := by
  let u := (2 * a + b) / 3
  let v := (a + 2 * b) / 3
  have hu : u ∈ Ioo a b := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  have hv : v ∈ Ioo a b := ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
  have huv : u < v := by dsimp [u, v]; linarith
  exact ⟨u, hu, v, hv, fun h => huv.ne (hx hu hv h)⟩

private theorem unequal_coordinate {u v : ArcSpace} (h : u ≠ v) :
    ∃ k : Ax, u k ≠ v k := by
  by_contra! hk
  apply h
  ext k
  exact hk k

/-- The two possible local configurations yield either 75 distinct points,
or 50 distinct points for which the input points lie in an affine plane. -/
theorem no_arc_triple_of_sample_tests (T : Fin 3 → ArcSpace ≃ᵢ ArcSpace)
    (x : ℝ → ArcSpace) (hc : ContinuousOn x (Icc 0 1)) (hinj : InjOn x (Icc 0 1))
    (himages : Function.Injective (fun i => (fun t => T i (x t)) '' Icc (0 : ℝ) 1))
    {S : Set ArcSpace}
    (hrange : ∀ i : Fin 3, MapsTo (fun t => T i (x t)) (Icc (0 : ℝ) 1) S)
    (testThree : ∀ (v : Fin 25 → ArcSpace) (k : Ax),
      (∀ t, ∃ q : ℚ, v t k = q) →
      Function.Injective (fun z : Fin 3 × Fin 25 => T z.1 (v z.2)) →
      (∀ z : Fin 3 × Fin 25, T z.1 (v z.2) ∈ S) → False)
    (testTwo : ∀ (v : Fin 25 → ArcSpace) (i j row pivot k : Ax),
      (isomFrame (T i)).mat row pivot ≠ (isomFrame (T j)).mat row pivot →
      (∀ t, (T i (v t)) row = (T j (v t)) row) → k ≠ pivot →
      (∀ t, ∃ q : ℚ, v t k = q) → ∀ pick : Fin 2 → Fin 3,
      Function.Injective (fun z : Fin 2 × Fin 25 => T (pick z.1) (v z.2)) →
      (∀ z : Fin 2 × Fin 25, T (pick z.1) (v z.2) ∈ S) → False) : False := by
  let f (i : Fin 3) (t : ℝ) := T i (x t)
  have hf (i : Fin 3) : ContinuousOn (f i) (Icc (0 : ℝ) 1) :=
    (T i).isometry.continuous.comp_continuousOn hc
  obtain ⟨a, b, ha, hab, hb, hcases⟩ := exists_separated_interval f hf himages
  have hI : Ioo a b ⊆ Icc (0 : ℝ) 1 := fun _ h => ⟨ha.le.trans h.1.le, h.2.le.trans hb.le⟩
  have hxi : InjOn x (Ioo a b) := hinj.mono hI
  have hfi (i : Fin 3) : InjOn (f i) (Ioo a b) := fun p hp q hq h =>
    hxi hp hq ((T i).injective h)
  have hxc (k : Ax) : ContinuousOn (fun t => x t k) (Ioo a b) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn (hc.mono hI)
  obtain ⟨u, hu, v, hv, huv⟩ := distinct_on_open_interval x hab hxi
  rcases hcases with hD | ⟨i, j, l, hij, _, _, hEq, hD⟩
  · obtain ⟨k, hk⟩ := unequal_coordinate huv
    obtain ⟨t, ht, htinj, _, hrat⟩ := exists_rational_samples (fun t => x t k) a b
      (hxc k) ⟨u, hu, v, hv, hk⟩ 25
    apply testThree (x ∘ t) k hrat (injective_arc_samples f t ht htinj hfi hD)
    exact fun z => hrange z.1 (hI (ht z.2))
  · have hTij : T i ≠ T j := by
      intro h
      apply hij
      apply himages
      change f i '' Icc (0 : ℝ) 1 = f j '' Icc (0 : ℝ) 1
      simp only [f, h]
    have hfij : isomFrame (T i) ≠ isomFrame (T j) :=
      fun h => hTij (isomFrame_injective h)
    have hrow (t : ℝ) (ht : t ∈ Ioo a b) (row : Ax) :
        (isomFrame (T i)).coord (x t) row = (isomFrame (T j)).coord (x t) row := by
      rw [← frame_formula, ← frame_formula]
      exact congrArg (fun p : ArcSpace => p row) (hEq ht)
    obtain ⟨row, pivot, hmat⟩ := Frame.exists_unequal_entry_of_agree hfij (hrow u hu)
    have hex : ∃ k : Ax, k ≠ pivot ∧ x u k ≠ x v k := by
      by_contra! hn
      exact huv (Frame.common_point_eq hmat (hrow u hu row) (hrow v hv row) hn)
    obtain ⟨k, hk, huv⟩ := hex
    obtain ⟨t, ht, htinj, _, hrat⟩ := exists_rational_samples (fun t => x t k) a b
      (hxc k) ⟨u, hu, v, hv, huv⟩ 25
    let pick (p : Fin 2) : Fin 3 := if p = 0 then i else l
    have hrows (m : Fin 25) : (T i (x (t m))) row = (T j (x (t m))) row :=
      congrArg (fun p : ArcSpace => p row) (hEq (ht m))
    refine testTwo (x ∘ t) i j row pivot k hmat hrows hk hrat pick ?_ ?_
    · apply injective_arc_samples (f ∘ pick) t ht htinj (fun p => hfi (pick p))
      intro p q hpq
      fin_cases p <;> fin_cases q
      · exact (hpq rfl).elim
      · simpa [pick] using hD
      · simpa [pick] using hD.symm
      · exact (hpq rfl).elim
    · exact fun z => hrange (pick z.1) (hI (ht z.2))

end CG

end

/- ArcPolynomialDefs.lean -/
section

open BigOperators

namespace CG

abbrev ArcIndex := Fin 11251 × Fin 75

def arcDirection (t : Fin 11251) (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  u 0 + (t.val : ℝ) * u 1 + (t.val : ℝ) ^ 2 * u 2

def arcPolynomial (a : ArcIndex → ℝ) (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ j : ArcIndex, a j * arcDirection j.1 u ^ j.2.val

def arcRadius (a : ArcIndex → ℝ) (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 + arcPolynomial a u

end CG

end

/- ArcField.lean -/
section

open Cardinal
open scoped IntermediateField.algebraAdjoinAdjoin

namespace CG

theorem finite_generators_card_le
    {ι σ : Type} [Fintype ι] [Fintype σ]
    (values : ι → ℝ) (hvalues : AlgebraicIndependent ℚ values)
    (generators : σ → ℝ)
    (h : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range generators)) (values i)) :
    Fintype.card ι ≤ Fintype.card σ := by
  let K := IntermediateField.adjoin ℚ (Set.range generators)
  let F := algebraicClosure K ℝ
  let A := Algebra.adjoin ℚ (Set.range generators)
  have hA : Algebra.trdeg ℚ A ≤ #σ := by
    let e : MvPolynomial σ ℚ →ₐ[ℚ] ℝ := MvPolynomial.aeval generators
    have he : e.range = A := MvPolynomial.aeval_range generators
    have h := trdeg_le_of_surjective e.rangeRestrict e.rangeRestrict_surjective
    rw [he, MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id] at h
    exact h
  have hAK : Algebra.trdeg ℚ A = Algebra.trdeg ℚ K := by
    have hzero : Algebra.trdeg A K = 0 := trdeg_eq_zero
    simpa only [hzero, add_zero] using (trdeg_add_eq ℚ A (A := K))
  let : FaithfulSMul K F := (faithfulSMul_iff_algebraMap_injective K F).mpr
    (algebraMap K F).injective
  have hF : Algebra.trdeg ℚ K = Algebra.trdeg ℚ F := by
    have hzero : Algebra.trdeg K F = 0 := trdeg_eq_zero
    simpa only [hzero, add_zero] using (trdeg_add_eq ℚ K (A := F))
  let v : ι → F := fun i => ⟨values i, mem_algebraicClosure_iff.mpr (h i)⟩
  have hv : AlgebraicIndependent ℚ v := by
    apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ F ℝ)
    exact hvalues
  have hcard : #ι ≤ #σ := hv.cardinalMk_le_trdeg.trans
    ((hAK.trans hF) ▸ hA)
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype] at hcard
  exact_mod_cast hcard

end CG

end

/- ArcSeparation.lean -/
section

open BigOperators

namespace CG

open Polynomial

private noncomputable def differencePolynomial
    (u v : EuclideanSpace ℝ (Fin 3)) : ℝ[X] :=
  C (u 0 - v 0) + monomial 1 (u 1 - v 1) + monomial 2 (u 2 - v 2)

private theorem differencePolynomial_ne_zero
    {u v : EuclideanSpace ℝ (Fin 3)} (h : u ≠ v) :
    differencePolynomial u v ≠ 0 := by
  intro he
  apply h
  ext i
  fin_cases i
  · have hc := congrArg (fun p : ℝ[X] => p.coeff 0) he
    simpa [differencePolynomial, coeff_add, coeff_monomial, sub_eq_zero] using hc
  · have hc := congrArg (fun p : ℝ[X] => p.coeff 1) he
    simpa [differencePolynomial, coeff_add, coeff_monomial, coeff_C, sub_eq_zero] using hc
  · have hc := congrArg (fun p : ℝ[X] => p.coeff 2) he
    simpa [differencePolynomial, coeff_add, coeff_monomial, coeff_C, sub_eq_zero] using hc

private theorem differencePolynomial_degree
    (u v : EuclideanSpace ℝ (Fin 3)) : (differencePolynomial u v).natDegree ≤ 2 := by
  unfold differencePolynomial
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    exact max_le (by simp) ((natDegree_monomial_le _).trans (by decide))
  · exact natDegree_monomial_le _

private theorem card_bad_directions
    {u v : EuclideanSpace ℝ (Fin 3)} (h : u ≠ v) :
    (Finset.univ.filter (fun t : Fin 11251 => arcDirection t u = arcDirection t v)).card ≤ 2 := by
  classical
  let bad := Finset.univ.filter (fun t : Fin 11251 => arcDirection t u = arcDirection t v)
  change bad.card ≤ 2
  let castDir : Fin 11251 ↪ ℝ :=
    ⟨fun t => (t.val : ℝ), fun i j he => Fin.ext (Nat.cast_injective he)⟩
  rw [← Finset.card_map castDir]
  apply (Polynomial.card_le_degree_of_subset_roots (p := differencePolynomial u v) ?_).trans
    (differencePolynomial_degree u v)
  intro x hx
  have hx' : x ∈ bad.map castDir := hx
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hx'
  have he := (Finset.mem_filter.mp ht).2
  apply (Polynomial.mem_roots (differencePolynomial_ne_zero h)).2
  simp only [differencePolynomial, IsRoot, eval_add, eval_C, eval_monomial, castDir]
  unfold arcDirection at he
  linear_combination he

theorem exists_arcDirection_injective {n : ℕ} (hn : n ≤ 75)
    {u : Fin n → EuclideanSpace ℝ (Fin 3)} (hu : Function.Injective u) :
    ∃ t : Fin 11251, Function.Injective (fun i => arcDirection t (u i)) := by
  classical
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)
  let bad := fun p : Fin n × Fin n =>
    Finset.univ.filter (fun t : Fin 11251 => arcDirection t (u p.1) = arcDirection t (u p.2))
  have hb : (pairs.biUnion bad).card ≤ n * n * 2 := by
    calc
      _ ≤ ∑ p ∈ pairs, (bad p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ pairs, 2 := by
        apply Finset.sum_le_sum
        intro p hp
        exact card_bad_directions (fun he => (Finset.mem_filter.mp hp).2 (hu he))
      _ = pairs.card * 2 := by simp
      _ ≤ n * n * 2 := by
        apply Nat.mul_le_mul_right
        exact (Finset.card_filter_le _ _).trans (by simp)
  have hb' : (pairs.biUnion bad).card < (Finset.univ : Finset (Fin 11251)).card := by
    have hnn := Nat.mul_le_mul hn hn
    have : n * n * 2 ≤ 11250 := by omega
    simpa using hb.trans_lt (show n * n * 2 < 11251 by omega)
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hb'
  refine ⟨t, fun i j hij => ?_⟩
  by_contra hne
  apply ht
  exact Finset.mem_biUnion.mpr ⟨(i,j), by simp [pairs, hne], by simp [bad, hij]⟩

end CG

end

/- ArcVandermonde.lean -/
section

open BigOperators

namespace CG

def arcSelected {n : ℕ} (hn : n ≤ 75) (t : Fin 11251) : Fin n ↪ ArcIndex :=
  ⟨fun j => (t, Fin.castLE hn j), fun _ _ e => Fin.ext (by
    exact congrArg (fun x : ArcIndex => x.2.val) e)⟩

noncomputable def arcSplit {n : ℕ} (hn : n ≤ 75) (t : Fin 11251) :
    (Fin n ⊕ {j : ArcIndex // j ∉ Set.range (arcSelected hn t)}) ≃ ArcIndex := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective _ (arcSelected hn t).injective)
    (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range (arcSelected hn t)))

@[simp] theorem arcSplit_left {n : ℕ} (hn : n ≤ 75) (t : Fin 11251) (j : Fin n) :
    arcSplit hn t (.inl j) = arcSelected hn t j := by
  classical
  simp [arcSplit]

@[simp] theorem arcSplit_right {n : ℕ} (hn : n ≤ 75) (t : Fin 11251)
    (j : {k : ArcIndex // k ∉ Set.range (arcSelected hn t)}) :
    arcSplit hn t (.inr j) = j.val := by
  classical
  simp [arcSplit]

set_option maxRecDepth 1800 in
theorem arc_recover {K : Type} [Field K] [Algebra K ℝ]
    (F : IntermediateField K ℝ) {n : ℕ} (hn : n ≤ 75)
    (t : Fin 11251) (a : ArcIndex → ℝ) (u : Fin n → EuclideanSpace ℝ (Fin 3))
    (hu : Function.Injective (fun i => arcDirection t (u i)))
    (hcoords : ∀ i j, u i j ∈ F)
    (hval : ∀ i, arcRadius a (u i) ∈ F)
    (hout : ∀ j ∉ Set.range (arcSelected hn t), a j ∈ F) :
    ∀ j, a j ∈ F := by
  classical
  have hdir (s : Fin 11251) (i : Fin n) : arcDirection s (u i) ∈ F := by
    unfold arcDirection
    exact F.add_mem (F.add_mem (hcoords i 0) (F.mul_mem (F.natCast_mem s.val) (hcoords i 1)))
      (F.mul_mem (F.pow_mem (F.natCast_mem s.val) 2) (hcoords i 2))
  let z : Fin n → F := fun i => ⟨arcDirection t (u i), hdir t i⟩
  let J := {j : ArcIndex // j ∉ Set.range (arcSelected hn t)}
  let rest (i : Fin n) : ℝ :=
    ∑ j : J, a j.val * arcDirection j.val.1 (u i) ^ j.val.2.val
  have hrest (i : Fin n) : rest i ∈ F := by
    exact F.sum_mem fun j _ => F.mul_mem (hout j.val j.property)
      (F.pow_mem (hdir j.val.1 i) j.val.2.val)
  let f : F →+* ℝ := F.subtype
  let b : Fin n → F := fun i =>
    ⟨arcRadius a (u i) - 1 - rest i, F.sub_mem (F.sub_mem (hval i) F.one_mem) (hrest i)⟩
  have hz : Function.Injective z := fun _ _ h => hu (congrArg Subtype.val h)
  have hsurj : Function.Surjective (Matrix.vandermonde z).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hz)))
  obtain ⟨v, hv⟩ := hsurj b
  have heq :
      (Matrix.vandermonde (fun i => arcDirection t (u i))).mulVec
        (fun j => (v j : ℝ)) =
      (Matrix.vandermonde (fun i => arcDirection t (u i))).mulVec
        (fun j => a (arcSelected hn t j)) := by
    funext i
    have hsum :
        (∑ j : ArcIndex, a j * arcDirection j.1 (u i) ^ j.2.val) =
        (∑ j : Fin n, arcDirection t (u i) ^ j.val * a (arcSelected hn t j)) +
          ∑ j : J, a j.val * arcDirection j.val.1 (u i) ^ j.val.2.val := by
      rw [← Equiv.sum_comp (arcSplit hn t), Fintype.sum_sum_type]
      simp only [arcSplit_left, arcSplit_right]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _
    have hb_i : f (b i) =
        arcRadius a (u i) - 1 - ∑ j : J, a j.val * arcDirection j.val.1 (u i) ^ j.val.2.val := rfl
    have hv_i :
        f ((Matrix.vandermonde z).mulVec v i) =
          ∑ j : Fin n, arcDirection t (u i) ^ j.val * (v j : ℝ) := by
      simp only [Matrix.mulVec, Matrix.vandermonde_apply, dotProduct, map_sum, map_mul, map_pow]
      rfl
    have hh := hv_i.symm.trans ((congrArg f (congrFun hv i)).trans hb_i)
    rw [arcRadius, arcPolynomial, hsum] at hh
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
    linarith only [hh]
  have hv_eq := Matrix.mulVec_injective_of_det_ne_zero
    (Matrix.det_vandermonde_ne_zero_iff.mpr hu) heq
  intro j
  by_cases hj : j ∈ Set.range (arcSelected hn t)
  · obtain ⟨i, rfl⟩ := hj
    rw [← congrFun hv_eq i]
    exact (v i).property
  · exact hout j hj

end CG

end

/- ArcPolynomial.lean -/
section

namespace CG

theorem arc_values_not_algebraic
    (a : ArcIndex → ℝ) (ha : AlgebraicIndependent ℚ a)
    {n q : ℕ} (hn : n ≤ 75) (hqn : q < n)
    (u : Fin n → EuclideanSpace ℝ (Fin 3)) (hu : Function.Injective u)
    (params : Fin q → ℝ)
    (hcoord : ∀ i j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range params)) (u i j))
    (hval : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range params))
      (arcRadius a (u i))) : False := by
  classical
  obtain ⟨t, ht⟩ := exists_arcDirection_injective hn hu
  let J := {j : ArcIndex // j ∉ Set.range (arcSelected hn t)}
  let gens : Fin q ⊕ J → ℝ := Sum.elim params (fun j => a j.val)
  let G := IntermediateField.adjoin ℚ (Set.range params)
  let K := IntermediateField.adjoin ℚ (Set.range gens)
  have hGK : G ≤ K := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin ℚ _ ⟨.inl i, rfl⟩)
  let : Algebra G K := (IntermediateField.inclusion hGK).toRingHom.toAlgebra
  let : IsScalarTower G K ℝ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have halg : ∀ j, IsAlgebraic K (a j) := by
    intro j
    apply mem_algebraicClosure_iff.mp
    exact arc_recover (algebraicClosure K ℝ) hn t a u ht
      (fun i k => mem_algebraicClosure_iff.mpr (IsAlgebraic.tower_top K (hcoord i k)))
      (fun i => mem_algebraicClosure_iff.mpr (IsAlgebraic.tower_top K (hval i)))
      (fun k hk => by
        have hg : a k ∈ K := IntermediateField.subset_adjoin ℚ _ ⟨.inr ⟨k, hk⟩, rfl⟩
        exact mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (A := ℝ) (⟨a k, hg⟩ : K)))
      j
  have hle : Fintype.card ArcIndex ≤ q + Fintype.card J := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using finite_generators_card_le a ha gens halg
  have heq : n + Fintype.card J = Fintype.card ArcIndex := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr (arcSplit hn t)
  omega

end CG

end

/- ArcSurfaceBase.lean -/
section

open Set Metric Manifold
open scoped ContDiff

namespace CG

abbrev Ambient := EuclideanSpace ℝ (Fin 3)
abbrev SurfaceModel := EuclideanSpace ℝ (Fin 2)

abbrev Sphere := Metric.sphere (0 : Ambient) 1

local instance : Fact (Module.finrank ℝ Ambient = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

noncomputable abbrev surfaceModel : ModelWithCorners ℝ SurfaceModel SurfaceModel := 𝓘(ℝ, SurfaceModel)

noncomputable def direction (x : Ambient) : Ambient :=
  ‖x‖⁻¹ • x

noncomputable def radial (r : Ambient → ℝ) (u : Sphere) : Ambient :=
  r (u : Ambient) • (u : Ambient)

@[simp] theorem sphere_norm (u : Sphere) : ‖(u : Ambient)‖ = 1 :=
  norm_eq_of_mem_sphere u

theorem norm_direction {x : Ambient} (hx : x ≠ 0) : ‖direction x‖ = 1 := by
  rw [direction, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

theorem smul_direction (x : Ambient) : ‖x‖ • direction x = x := by
  by_cases hx : x = 0
  · simp [direction, hx]
  · rw [direction, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

theorem direction_smul_unit {u : Ambient} (hu : ‖u‖ = 1) {s : ℝ} (hs : 0 < s) :
    direction (s • u) = u := by
  rw [direction, norm_smul, Real.norm_eq_abs, abs_of_pos hs, hu, mul_one,
    smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

theorem radial_norm {r : Ambient → ℝ} {u : Sphere} (hr : 0 < r (u : Ambient)) :
    ‖radial r u‖ = r (u : Ambient) := by
  rw [radial, norm_smul, Real.norm_eq_abs, abs_of_pos hr, sphere_norm, mul_one]

theorem direction_radial {r : Ambient → ℝ} {u : Sphere} (hr : 0 < r (u : Ambient)) :
    direction (radial r u) = (u : Ambient) :=
  direction_smul_unit (sphere_norm u) hr

theorem radial_ne_zero {r : Ambient → ℝ} {u : Sphere} (hr : 0 < r (u : Ambient)) :
    radial r u ≠ 0 := by
  exact norm_ne_zero_iff.mp (by rw [radial_norm hr]; exact hr.ne')

theorem radial_mem_range {r : Ambient → ℝ} (hr : ∀ u : Sphere, 0 < r (u : Ambient))
    {x : Ambient} (hx : x ∈ range (radial r)) :
    x ≠ 0 ∧ ‖x‖ = r (direction x) := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨radial_ne_zero (hr u), by rw [radial_norm (hr u), direction_radial (hr u)]⟩

theorem direction_injOn_radial_range {r : Ambient → ℝ}
    (hr : ∀ u : Sphere, 0 < r (u : Ambient)) : InjOn direction (range (radial r)) := by
  intro x hx y hy he
  have hx' := (radial_mem_range hr hx).2
  have hy' := (radial_mem_range hr hy).2
  calc
    x = ‖x‖ • direction x := (smul_direction x).symm
    _ = ‖y‖ • direction y := by rw [hx', hy', he]
    _ = y := smul_direction y

theorem radial_injective {r : Ambient → ℝ} (hr : ∀ u : Sphere, 0 < r (u : Ambient)) :
    Function.Injective (radial r) := by
  intro x y h
  apply Subtype.ext
  simpa only [direction_radial (hr x), direction_radial (hr y)] using congrArg direction h

theorem continuous_radial {r : Ambient → ℝ} (hr : Continuous r) : Continuous (radial r) :=
  (hr.comp continuous_subtype_val).smul continuous_subtype_val

theorem radial_isEmbedding {r : Ambient → ℝ} (hcont : Continuous r)
    (hpos : ∀ u : Sphere, 0 < r (u : Ambient)) :
    Topology.IsEmbedding (radial r) :=
  ((continuous_radial hcont).isClosedEmbedding (radial_injective hpos)).isEmbedding

theorem radial_smooth {r : Ambient → ℝ} (hcont : ContDiff ℝ ∞ r) :
    ContMDiff surfaceModel 𝓘(ℝ, Ambient) ∞ (radial r) := by
  have hcoe : ContMDiff surfaceModel 𝓘(ℝ, Ambient) ∞
      ((↑) : Sphere → Ambient) := contMDiff_coe_sphere
  exact (hcont.contMDiff.comp hcoe).smul hcoe

theorem contDiffOn_direction {m : ℕ∞ω} :
    ContDiffOn ℝ m direction ({0}ᶜ : Set Ambient) := by
  have hn : ContDiffOn ℝ m (fun x : Ambient => ‖x‖) ({0}ᶜ : Set Ambient) :=
    fun x hx => (contDiffAt_norm ℝ (show x ≠ 0 from hx)).contDiffWithinAt
  exact (hn.inv (fun x hx => norm_ne_zero_iff.mpr (show x ≠ 0 from hx))).smul
    contDiff_id.contDiffOn

instance sphereConnectedSpace : ConnectedSpace Sphere :=
  isConnected_iff_connectedSpace.mp <|
    isConnected_sphere (by simp [← Module.finrank_eq_rank]) (0 : Ambient) zero_le_one

end CG

end

/- ArcRankSamples.lean -/
section

namespace CG

theorem radial_card_impossible {J : Type} [Fintype J]
    (a : ArcIndex → ℝ) (ha : AlgebraicIndependent ℚ a)
    (hr : ∀ u : Sphere, 0 < arcRadius a (u : Ambient))
    (D : Finset ℝ) (hN : Fintype.card J ≤ 75) (hD : D.card < Fintype.card J)
    (z : J → ArcSpace) (hi : Function.Injective z)
    (hrg : ∀ t, z t ∈ Set.range (radial (arcRadius a)))
    (hC : ∀ t j, z t j ∈ IntermediateField.adjoin ℚ (D : Set ℝ)) : False := by
  classical
  let e := Fintype.equivFin J
  let params : Fin D.card → ℝ := fun i => (D.equivFin.symm i : ℝ)
  have hparams : Set.range params = (D : Set ℝ) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (D.equivFin.symm i).property
    · intro hx
      let y : D := ⟨x, hx⟩
      exact ⟨D.equivFin y, congrArg Subtype.val (D.equivFin.symm_apply_apply y)⟩
  let u : Fin (Fintype.card J) → Ambient := fun i => direction (z (e.symm i))
  have hu : Function.Injective u := fun i j he =>
    e.symm.injective (hi (direction_injOn_radial_range hr (hrg _) (hrg _) he))
  apply arc_values_not_algebraic a ha hN hD u hu params
  · intro i j
    rw [hparams]
    exact dir_alg (hC (e.symm i)) j
  · intro i
    rw [hparams]
    have hnorm : ‖z (e.symm i)‖ = arcRadius a (u i) :=
      (radial_mem_range hr (hrg (e.symm i))).2
    rw [← hnorm]
    exact norm_alg (hC (e.symm i))

end CG

end

/- ArcSampleBounds.lean -/
section

open Set
namespace CG
noncomputable section

private theorem refl_known (K : IntermediateField ℚ ℝ) :
    Known K (isomFrame (IsometryEquiv.refl ArcSpace)) := by
  constructor
  · intro i; exact K.zero_mem
  · intro i j
    have he : (IsometryEquiv.refl ArcSpace).toRealAffineIsometryEquiv =
        AffineIsometryEquiv.refl ℝ ArcSpace := by ext z; rfl
    change (((IsometryEquiv.refl ArcSpace).toRealAffineIsometryEquiv.linearIsometryEquiv
      ((EuclideanSpace.basisFun Ax ℝ) j)) i) ∈ K
    rw [he]
    change ((EuclideanSpace.basisFun Ax ℝ) j) i ∈ K
    rw [EuclideanSpace.basisFun_apply, PiLp.single_apply]
    split <;> simp_all

private def sharedData (T : Ax → ArcSpace ≃ᵢ ArcSpace) : Finset ℝ := by
  classical exact (isomFrame (T 1)).data ∪ (isomFrame (T 2)).data

private theorem shared_card (T : Ax → ArcSpace ≃ᵢ ArcSpace) : (sharedData T).card ≤ 24 := by
  have := (Finset.card_union_le (isomFrame (T 1)).data (isomFrame (T 2)).data).trans
    (Nat.add_le_add (Frame.data_card _) (Frame.data_card _))
  exact this

private theorem shared_known {K : IntermediateField ℚ ℝ} (T : Ax → ArcSpace ≃ᵢ ArcSpace)
    (hT : T 0 = IsometryEquiv.refl _) (hs : (sharedData T : Set ℝ) ⊆ K)
    (i : Ax) : Known K (isomFrame (T i)) := by
  classical
  fin_cases i
  · change Known K (isomFrame (T 0)); rw [hT]; exact refl_known K
  · apply Frame.known_of_data; intro x hx; exact hs (Finset.mem_union_left _ hx)
  · apply Frame.known_of_data; intro x hx; exact hs (Finset.mem_union_right _ hx)

private def dataSet (T : Ax → ArcSpace ≃ᵢ ArcSpace) (v : Fin 25 → ArcSpace)
    (keep : Finset Ax) : Finset ℝ := by
  classical
  exact sharedData T ∪ ((Finset.univ : Finset (Fin 25)) ×ˢ keep).image
    (fun z : Fin 25 × Ax => v z.1 z.2)

private theorem data_card (T : Ax → ArcSpace ≃ᵢ ArcSpace) (v : Fin 25 → ArcSpace)
    (keep : Finset Ax) : (dataSet T v keep).card ≤ 24 + 25 * keep.card := by
  classical
  unfold dataSet
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add (shared_card T)
  exact Finset.card_image_le.trans (by simp)

private abbrev paramField (T : Ax → ArcSpace ≃ᵢ ArcSpace) (v : Fin 25 → ArcSpace)
    (keep : Finset Ax) := IntermediateField.adjoin ℚ (dataSet T v keep : Set ℝ)

private theorem known_data (T : Ax → ArcSpace ≃ᵢ ArcSpace) (hT : T 0 = IsometryEquiv.refl _)
    (v : Fin 25 → ArcSpace) (keep : Finset Ax) (i : Ax) :
    Known (paramField T v keep) (isomFrame (T i)) := by
  classical
  apply shared_known T hT _ i; intro x hx
  exact IntermediateField.subset_adjoin ℚ _ (Finset.mem_union_left _ hx)

private theorem sample_mem_data (T : Ax → ArcSpace ≃ᵢ ArcSpace) (v : Fin 25 → ArcSpace)
    (keep : Finset Ax) (t : Fin 25) {j : Ax} (hj : j ∈ keep) :
    v t j ∈ paramField T v keep := by
  classical
  apply IntermediateField.subset_adjoin ℚ _
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  exact ⟨(t,j), Finset.mem_product.mpr ⟨Finset.mem_univ t,hj⟩, rfl⟩

theorem no_full_samples (a : ArcIndex → ℝ) (ha : AlgebraicIndependent ℚ a)
    (hr : ∀ u : Sphere, 0 < arcRadius a (u : Ambient))
    (T : Fin 3 → ArcSpace ≃ᵢ ArcSpace) (hT : T 0 = IsometryEquiv.refl _)
    (v : Fin 25 → ArcSpace) (k : Ax) (hrat : ∀ t, ∃ q : ℚ, v t k = q)
    (hinj : Function.Injective (fun z : Fin 3 × Fin 25 => T z.1 (v z.2)))
    (hin : ∀ z : Fin 3 × Fin 25, T z.1 (v z.2) ∈ range (radial (arcRadius a))) : False := by
  classical
  let H := Finset.univ.erase k
  have hc : H.card = 2 := by simp [H]
  have hval (t : Fin 25) (j : Ax) : v t j ∈ paramField T v H := by
    by_cases hj : j = k
    · obtain ⟨q, hq⟩ := hrat t
      rw [hj, hq]; exact (paramField T v H).algebraMap_mem q
    · exact sample_mem_data T v H t (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
  refine radial_card_impossible a ha hr (dataSet T v H) (by decide) ?_ _ hinj hin ?_
  · have h := data_card T v H; rw [hc] at h; simpa using (lt_of_le_of_lt h (by decide : 24+25*2<75))
  · intro z j
    rw [frame_formula]
    exact Frame.coord_mem (known_data T hT v H z.1) (hval z.2) j

theorem no_pair_samples (a : ArcIndex → ℝ) (ha : AlgebraicIndependent ℚ a)
    (hr : ∀ u : Sphere, 0 < arcRadius a (u : Ambient))
    (T : Fin 3 → ArcSpace ≃ᵢ ArcSpace) (hT : T 0 = IsometryEquiv.refl _)
    (v : Fin 25 → ArcSpace) (i j row pivot k : Ax)
    (hmat : (isomFrame (T i)).mat row pivot ≠ (isomFrame (T j)).mat row pivot)
    (hrow : ∀ t, (T i (v t)) row = (T j (v t)) row)
    (hkp : k ≠ pivot) (hrat : ∀ t, ∃ q : ℚ, v t k = q) (pick : Fin 2 → Fin 3)
    (hinj : Function.Injective (fun z : Fin 2 × Fin 25 => T (pick z.1) (v z.2)))
    (hin : ∀ z : Fin 2 × Fin 25, T (pick z.1) (v z.2) ∈ range (radial (arcRadius a))) : False := by
  classical
  let H := (Finset.univ.erase pivot).erase k
  have hc : H.card = 1 := by
    have hk : k ∈ Finset.univ.erase pivot := Finset.mem_erase.mpr ⟨hkp, Finset.mem_univ _⟩
    simp [H, Finset.card_erase_of_mem hk]
  have hother (t : Fin 25) (l : Ax) (hp : l ≠ pivot) : v t l ∈ paramField T v H := by
    by_cases hl : l = k
    · obtain ⟨q, hq⟩ := hrat t
      rw [hl, hq]; exact (paramField T v H).algebraMap_mem q
    · exact sample_mem_data T v H t (Finset.mem_erase.mpr
        ⟨hl, Finset.mem_erase.mpr ⟨hp, Finset.mem_univ _⟩⟩)
  have hval (t : Fin 25) (l : Ax) : v t l ∈ paramField T v H := by
    by_cases hp : l = pivot
    · subst l
      apply Frame.pivot_mem (known_data T hT v H i) (known_data T hT v H j) hmat _ (hother t)
      simpa only [← frame_formula] using hrow t
    · exact hother t l hp
  refine radial_card_impossible a ha hr (dataSet T v H) (by decide) ?_ _ hinj hin ?_
  · have h := data_card T v H; rw [hc] at h; simpa using (lt_of_le_of_lt h (by decide : 24+25*1<50))
  · intro z l
    rw [frame_formula]
    exact Frame.coord_mem (known_data T hT v H (pick z.1)) (hval z.2) l
end
end CG

end

/- ArcTriple.lean -/
section

open Set

namespace CG

theorem no_arc_triple (a : ArcIndex → ℝ) (ha : AlgebraicIndependent ℚ a)
    (hr : ∀ u : Sphere, 0 < arcRadius a (u : Ambient))
    (T : Fin 3 → ArcSpace ≃ᵢ ArcSpace) (hT : T 0 = IsometryEquiv.refl _)
    (x : ℝ → ArcSpace) (hc : ContinuousOn x (Icc 0 1)) (hinj : InjOn x (Icc 0 1))
    (himages : Function.Injective (fun i => (fun t => T i (x t)) '' Icc (0 : ℝ) 1))
    (hrange : ∀ i : Fin 3, MapsTo (fun t => T i (x t)) (Icc (0 : ℝ) 1)
      (range (radial (arcRadius a)))) : False :=
  no_arc_triple_of_sample_tests T x hc hinj himages hrange
    (no_full_samples a ha hr T hT) (no_pair_samples a ha hr T hT)

end CG

end

/- ArcPositive.lean -/
section

open Set
open Cardinal
open scoped ContDiff

namespace CG

private theorem exists_small_transcendental (R : Type*) [CommRing R] [IsDomain R]
    [Algebra R ℝ] [Module.IsTorsionFree R ℝ] [Countable R]
    {ε : ℝ} (hε : 0 < ε) : ∃ x : ℝ, Transcendental R x ∧ |x| < ε := by
  by_contra! hall
  let c : ℝ := ε / (Real.pi / 2)
  have hc : 0 < c := div_pos hε (by positivity)
  have hc' : c * (Real.pi / 2) = ε := by
    dsimp [c]
    field_simp
  have hsmall (y : ℝ) : |c * Real.arctan y| < ε := by
    have hangle : |Real.arctan y| < Real.pi / 2 :=
      abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan y, Real.arctan_lt_pi_div_two y⟩
    rw [abs_mul, abs_of_pos hc, ← hc']
    exact mul_lt_mul_of_pos_left hangle hc
  let f (y : ℝ) : {x : ℝ // IsAlgebraic R x} :=
    ⟨c * Real.arctan y, by
      simpa only [Transcendental, not_not] using mt (hall (c * Real.arctan y)) (not_le.mpr (hsmall y))⟩
  have : Countable {x : ℝ // IsAlgebraic R x} := (Algebraic.countable R ℝ).to_subtype
  have hf : Function.Injective f := fun _ _ h =>
    Real.arctan_injective (mul_left_cancel₀ hc.ne' (congrArg Subtype.val h))
  exact not_countable hf.countable

private theorem exists_small_independent_fin {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ a : Fin n → ℝ, AlgebraicIndependent ℚ a ∧ ∀ i, |a i| < ε := by
  induction n with
  | zero =>
      exact ⟨Fin.elim0, algebraicIndependent_empty_type, fun i => Fin.elim0 i⟩
  | succ n ih =>
      obtain ⟨a, ha, haε⟩ := ih
      let R := Algebra.adjoin ℚ (range a)
      have : Countable (MvPolynomial (Fin n) ℚ) := by
        apply mk_le_aleph0_iff.mp
        exact MvPolynomial.cardinalMk_le_max.trans
          (sup_le (sup_le (mk_le_aleph0_iff.mpr inferInstance)
            (mk_le_aleph0_iff.mpr inferInstance)) le_rfl)
      have : Countable R := ha.aevalEquiv.symm.injective.countable
      obtain ⟨d, hd, hdε⟩ := exists_small_transcendental R hε
      have hi : AlgebraicIndependent ℚ (fun o : Option (Fin n) => o.elim d a) :=
        (ha.option_iff_transcendental d).mpr hd
      refine ⟨(fun o : Option (Fin n) => o.elim d a) ∘ finSuccEquiv n,
        hi.comp (finSuccEquiv n) (finSuccEquiv n).injective, fun i => ?_⟩
      rcases h : finSuccEquiv n i with _ | j
      · simpa only [Function.comp_apply, h, Option.elim_none] using hdε
      · simpa only [Function.comp_apply, h, Option.elim_some] using haε j

/-- Finitely many algebraically independent real coefficients may be chosen
arbitrarily close to zero. -/
theorem exists_small_independent {ι : Type*} [Fintype ι] {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ι → ℝ, AlgebraicIndependent ℚ a ∧ ∀ i, |a i| < ε := by
  obtain ⟨a, ha, hsmall⟩ := exists_small_independent_fin hε (Fintype.card ι)
  let e := Fintype.equivFin ι
  exact ⟨a ∘ e, ha.comp e e.injective, fun i => hsmall (e i)⟩

theorem contDiff_arcDirection (t : Fin 11251) :
    ContDiff ℝ ∞ (arcDirection t) := by
  have h (i : Fin 3) : ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin 3) => u i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact ((h 0).add (contDiff_const.mul (h 1))).add (contDiff_const.mul (h 2))

theorem contDiff_arcRadius (a : ArcIndex → ℝ) : ContDiff ℝ ∞ (arcRadius a) := by
  unfold arcRadius arcPolynomial
  apply contDiff_const.add
  exact ContDiff.sum (fun j _ =>
    contDiff_const.mul ((contDiff_arcDirection j.1).pow j.2.val))

private theorem arcDirection_abs_le (t : Fin 11251) (u : EuclideanSpace ℝ (Fin 3))
    (hu : ‖u‖ = 1) : |arcDirection t u| ≤ 1 + 11251 + 11251 ^ 2 := by
  have h (i : Fin 3) : |u i| ≤ 1 := by
    simpa only [Real.norm_eq_abs, hu] using (PiLp.norm_apply_le u i)
  have ht : (t.val : ℝ) ≤ 11251 := by exact_mod_cast t.isLt.le
  have htn : 0 ≤ (t.val : ℝ) := by positivity
  have h1 : |(t.val : ℝ) * u 1| ≤ 11251 := by
    rw [abs_mul, abs_of_nonneg htn]
    simpa only [mul_one] using mul_le_mul ht (h 1) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 11251)
  have h2 : |(t.val : ℝ) ^ 2 * u 2| ≤ 11251 ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    simpa only [mul_one] using mul_le_mul (pow_le_pow_left₀ htn ht 2) (h 2)
      (abs_nonneg _) (by positivity : (0 : ℝ) ≤ 11251 ^ 2)
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (h 0) h1)) h2)

/-- An algebraically independent coefficient family can keep the radial
polynomial positive on the whole unit sphere. -/
theorem exists_positive_arcRadius : ∃ a : ArcIndex → ℝ,
    AlgebraicIndependent ℚ a ∧ (∀ u, ‖u‖ = 1 → 0 < arcRadius a u) := by
  classical
  let N : ℝ := Fintype.card ArcIndex
  let C : ℝ := 1 + 11251 + 11251 ^ 2
  have hN : 0 ≤ N := by positivity
  have hC : 1 ≤ C := by dsimp [C]; norm_num
  have hCp : 0 < C ^ 75 := pow_pos (zero_lt_one.trans_le hC) _
  let ε : ℝ := (2 * (N + 1) * C ^ 75)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨a, ha, hsmall⟩ := exists_small_independent hε (ι := ArcIndex)
  refine ⟨a, ha, fun u hu => ?_⟩
  have hvalue (j : ArcIndex) : |a j * arcDirection j.1 u ^ j.2.val| ≤ ε * C ^ 75 := by
    rw [abs_mul, abs_pow]
    have hd : |arcDirection j.1 u| ≤ C := arcDirection_abs_le j.1 u hu
    have hp := (pow_le_pow_left₀ (abs_nonneg _) hd j.2.val).trans
      (pow_le_pow_right₀ hC j.2.isLt.le)
    exact mul_le_mul (hsmall j).le hp (by positivity) hε.le
  have hscale : (N + 1) * (ε * C ^ 75) = 1 / 2 := by
    dsimp [ε]
    field_simp
  have hpoly : |arcPolynomial a u| ≤ 1 / 2 := calc
    |arcPolynomial a u| ≤ ∑ j : ArcIndex, |a j * arcDirection j.1 u ^ j.2.val| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : ArcIndex, ε * C ^ 75 := Finset.sum_le_sum (fun j _ => hvalue j)
    _ = N * (ε * C ^ 75) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      rfl
    _ ≤ (N + 1) * (ε * C ^ 75) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 1 / 2 := hscale
  unfold arcRadius
  linarith [(abs_le.mp hpoly).1]

end CG

end

/- ArcSurfacePolar.lean -/
section

open Set Metric Manifold
open scoped ContDiff InnerProductSpace

namespace CG

local instance : Fact (Module.finrank ℝ Ambient = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

noncomputable abbrev sphereChart (p : Sphere) := stereographic' 2 p

noncomputable def project (p : Sphere) (x : Ambient) : SurfaceModel :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton 2
    (ne_zero_of_mem_unit_sphere p)).repr (stereoToFun (p : Ambient) x)

theorem project_coe (p u : Sphere) : project p (u : Ambient) = sphereChart p u := rfl

noncomputable def unproject (p : Sphere) (x : SurfaceModel) : Ambient :=
  ((sphereChart p).symm x : Ambient)

@[simp] theorem norm_unproject (p : Sphere) (x : SurfaceModel) :
    ‖unproject p x‖ = 1 :=
  sphere_norm ((sphereChart p).symm x)

theorem contDiff_unproject (p : Sphere) : ContDiff ℝ ∞ (unproject p) := by
  have hcoe : ContMDiff surfaceModel 𝓘(ℝ, Ambient) ∞
      ((↑) : Sphere → Ambient) := contMDiff_coe_sphere
  have hchart : (chartAt SurfaceModel (-p)) = sphereChart p := by
    change stereographic' 2 (-(-p)) = sphereChart p
    rw [neg_neg]
  have hs := contMDiffOn_chart_symm (I := surfaceModel) (n := ∞) (x := -p)
  rw [hchart, stereographic'_target] at hs
  exact (hcoe.comp (contMDiffOn_univ.mp hs)).contDiff

def directionSource (p : Sphere) : Set Ambient :=
  {x | x ≠ 0 ∧ innerSL ℝ (p : Ambient) (direction x) ≠ 1}

theorem directionSource_open (p : Sphere) : IsOpen (directionSource p) := by
  exact ((innerSL ℝ (p : Ambient)).continuous.comp_continuousOn
    (contDiffOn_direction (m := ∞)).continuousOn).isOpen_inter_preimage
      isOpen_compl_singleton isOpen_compl_singleton

theorem direction_mem_unit {x : Ambient} (hx : x ≠ 0) :
    direction x ∈ Metric.sphere (0 : Ambient) 1 := by
  simpa using norm_direction hx

theorem directionChart_mem_source {p : Sphere} {x : Ambient} (hx : x ∈ directionSource p) :
    (⟨direction x, direction_mem_unit hx.1⟩ : Sphere) ∈ (sphereChart p).source := by
  rw [stereographic'_source]
  intro he
  apply hx.2
  have h' : (⟨direction x, direction_mem_unit hx.1⟩ : Sphere) = p :=
    Set.mem_singleton_iff.mp he
  simpa [real_inner_comm] using (sphere_ext_iff _ _).mp h'

theorem unproject_project {p : Sphere} {x : Ambient} (hx : x ∈ directionSource p) :
    unproject p (project p (direction x)) = direction x := by
  have ht := directionChart_mem_source hx
  let u : Sphere := ⟨direction x, direction_mem_unit hx.1⟩
  change unproject p (project p (u : Ambient)) = (u : Ambient)
  rw [project_coe, unproject, (sphereChart p).left_inv ht]

theorem project_unproject (p : Sphere) (a : SurfaceModel) :
    project p (unproject p a) = a := by
  rw [unproject, project_coe, (sphereChart p).right_inv (by simp)]

theorem inner_unproject_ne_one (p : Sphere) (a : SurfaceModel) :
    innerSL ℝ (p : Ambient) (unproject p a) ≠ 1 := by
  intro h
  have he : (sphereChart p).symm a = p := (sphere_ext_iff _ _).mpr
    (by simpa [unproject, real_inner_comm] using h)
  have hs : (sphereChart p).symm a ∈ (sphereChart p).source :=
    (sphereChart p).map_target (by simp)
  simp [he] at hs

theorem contDiffOn_project_direction (p : Sphere) :
    ContDiffOn ℝ ∞ (fun x => project p (direction x)) (directionSource p) := by
  have hd : ContDiffOn ℝ ∞ direction (directionSource p) :=
    contDiffOn_direction.mono (fun x hx => hx.1)
  exact ((OrthonormalBasis.fromOrthogonalSpanSingleton 2
    (ne_zero_of_mem_unit_sphere p)).repr.contDiff.comp_contDiffOn
      ((contDiffOn_stereoToFun (v := (p : Ambient))).comp hd (fun x hx => hx.2)))

noncomputable def polarForward (r : Ambient → ℝ) (p : Sphere) (x : Ambient) :
    SurfaceModel × ℝ :=
  (project p (direction x), Real.log ‖x‖ - Real.log (r (direction x)))

noncomputable def polarBackward (r : Ambient → ℝ) (p : Sphere) (z : SurfaceModel × ℝ) :
    Ambient :=
  (Real.exp z.2 * r (unproject p z.1)) • unproject p z.1

variable {r : Ambient → ℝ}

theorem polarBackward_scale_pos (hr : ∀ u : Sphere, 0 < r (u : Ambient))
    (p : Sphere) (z : SurfaceModel × ℝ) :
    0 < Real.exp z.2 * r (unproject p z.1) :=
  mul_pos (Real.exp_pos _) (hr ((sphereChart p).symm z.1))

theorem polarBackward_norm (hr : ∀ u : Sphere, 0 < r (u : Ambient))
    (p : Sphere) (z : SurfaceModel × ℝ) :
    ‖polarBackward r p z‖ = Real.exp z.2 * r (unproject p z.1) := by
  rw [polarBackward, norm_smul, Real.norm_eq_abs, abs_of_pos (polarBackward_scale_pos hr p z),
    norm_unproject, mul_one]

theorem polarBackward_direction (hr : ∀ u : Sphere, 0 < r (u : Ambient))
    (p : Sphere) (z : SurfaceModel × ℝ) :
    direction (polarBackward r p z) = unproject p z.1 :=
  direction_smul_unit (norm_unproject p z.1) (polarBackward_scale_pos hr p z)

theorem polarBackward_mem_source (hr : ∀ u : Sphere, 0 < r (u : Ambient))
    (p : Sphere) (z : SurfaceModel × ℝ) : polarBackward r p z ∈ directionSource p := by
  refine ⟨norm_ne_zero_iff.mp ?_, ?_⟩
  · rw [polarBackward_norm hr]
    exact (polarBackward_scale_pos hr p z).ne'
  · rw [polarBackward_direction hr]
    exact inner_unproject_ne_one p z.1

theorem polar_left_inv (hr : ∀ u : Sphere, 0 < r (u : Ambient))
    {p : Sphere} {x : Ambient} (hx : x ∈ directionSource p) :
    polarBackward r p (polarForward r p x) = x := by
  have hpos : 0 < r (direction x) := hr ⟨direction x, direction_mem_unit hx.1⟩
  simp only [polarForward, polarBackward, unproject_project hx]
  rw [Real.exp_sub, Real.exp_log (norm_pos_iff.mpr hx.1), Real.exp_log hpos,
    div_mul_cancel₀ _ hpos.ne', smul_direction]

theorem polar_right_inv (hr : ∀ u : Sphere, 0 < r (u : Ambient))
    (p : Sphere) (z : SurfaceModel × ℝ) :
    polarForward r p (polarBackward r p z) = z := by
  have hr' : 0 < r (unproject p z.1) := hr ((sphereChart p).symm z.1)
  rw [polarForward, polarBackward_norm hr, polarBackward_direction hr, project_unproject,
    Real.log_mul (Real.exp_ne_zero _) hr'.ne', Real.log_exp, add_sub_cancel_right]

theorem contDiffOn_polarForward (hs : ContDiff ℝ ∞ r)
    (hr : ∀ u : Sphere, 0 < r (u : Ambient)) (p : Sphere) :
    ContDiffOn ℝ ∞ (polarForward r p) (directionSource p) := by
  have hn : ContDiffOn ℝ ∞ (fun x : Ambient => ‖x‖) (directionSource p) :=
    fun x hx => (contDiffAt_norm ℝ (show x ≠ 0 from hx.1)).contDiffWithinAt
  have hd : ContDiffOn ℝ ∞ direction (directionSource p) :=
    contDiffOn_direction.mono (fun x hx => hx.1)
  have hr' : ∀ x ∈ directionSource p, r (direction x) ≠ 0 :=
    fun x hx => (hr ⟨direction x, direction_mem_unit hx.1⟩).ne'
  exact (contDiffOn_project_direction p).prodMk
    ((hn.log (fun _ hx => norm_ne_zero_iff.mpr hx.1)).sub
      ((hs.comp_contDiffOn hd).log hr'))

theorem contDiff_polarBackward (hs : ContDiff ℝ ∞ r) (p : Sphere) :
    ContDiff ℝ ∞ (polarBackward r p) := by
  have hfst : ContDiff ℝ ∞ (Prod.fst : SurfaceModel × ℝ → SurfaceModel) := contDiff_fst
  have hsnd : ContDiff ℝ ∞ (Prod.snd : SurfaceModel × ℝ → ℝ) := contDiff_snd
  have hu := (contDiff_unproject p).comp hfst
  exact (hsnd.exp.mul (hs.comp hu)).smul hu

noncomputable def polarHomeomorph (hs : ContDiff ℝ ∞ r)
    (hr : ∀ u : Sphere, 0 < r (u : Ambient)) (p : Sphere) :
    OpenPartialHomeomorph Ambient (SurfaceModel × ℝ) where
  toFun := polarForward r p
  invFun := polarBackward r p
  source := directionSource p
  target := univ
  map_source' := by simp
  map_target' := by
    intro z _
    exact polarBackward_mem_source hr p z
  left_inv' := fun _ => polar_left_inv hr
  right_inv' := fun x _ => polar_right_inv hr p x
  open_source := directionSource_open p
  open_target := isOpen_univ
  continuousOn_toFun := (contDiffOn_polarForward hs hr p).continuousOn
  continuousOn_invFun := (contDiff_polarBackward hs p).continuous.continuousOn

end CG

end

/- ArcSurfaceImmersion.lean -/
section

open Set Metric Manifold
open scoped ContDiff InnerProductSpace

namespace CG

local instance : Fact (Module.finrank ℝ Ambient = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

noncomputable def polarLinear : (SurfaceModel × ℝ) ≃L[ℝ] Ambient :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])

variable {r : Ambient → ℝ}

noncomputable def radialChart (hs : ContDiff ℝ ∞ r)
    (hr : ∀ u : Sphere, 0 < r (u : Ambient)) (p : Sphere) :
    OpenPartialHomeomorph Ambient Ambient :=
  polarHomeomorph hs hr p ≫ₕ polarLinear.toHomeomorph.toOpenPartialHomeomorph

@[simp] theorem radialChart_source (hs : ContDiff ℝ ∞ r)
    (hr : ∀ u : Sphere, 0 < r (u : Ambient)) (p : Sphere) :
    (radialChart hs hr p).source = directionSource p := by
  simp [radialChart, polarHomeomorph, OpenPartialHomeomorph.trans_source]

@[simp] theorem radialChart_target (hs : ContDiff ℝ ∞ r)
    (hr : ∀ u : Sphere, 0 < r (u : Ambient)) (p : Sphere) :
    (radialChart hs hr p).target = Set.univ := by
  simp [radialChart, polarHomeomorph, OpenPartialHomeomorph.trans_target]

theorem radialChart_contDiffOn (hs : ContDiff ℝ ∞ r)
    (hr : ∀ u : Sphere, 0 < r (u : Ambient)) (p : Sphere) :
    ContDiffOn ℝ ∞ (radialChart hs hr p) (radialChart hs hr p).source := by
  rw [radialChart_source]
  exact polarLinear.contDiff.comp_contDiffOn (contDiffOn_polarForward hs hr p)

theorem radialChart_symm_contDiff (hs : ContDiff ℝ ∞ r)
    (hr : ∀ u : Sphere, 0 < r (u : Ambient)) (p : Sphere) :
    ContDiff ℝ ∞ (radialChart hs hr p).symm :=
  (contDiff_polarBackward hs p).comp polarLinear.symm.contDiff

theorem radialChart_mem_atlas (hs : ContDiff ℝ ∞ r)
    (hr : ∀ u : Sphere, 0 < r (u : Ambient)) (p : Sphere) :
    radialChart hs hr p ∈ IsManifold.maximalAtlas 𝓘(ℝ, Ambient) ∞ Ambient :=
  (radialChart hs hr p).mem_maximalAtlas_of_contMDiffOn
    (radialChart_contDiffOn hs hr p).contMDiffOn
    (radialChart_symm_contDiff hs hr p).contDiffOn.contMDiffOn

theorem radialChart_apply_radial (hs : ContDiff ℝ ∞ r)
    (hr : ∀ u : Sphere, 0 < r (u : Ambient)) (p u : Sphere) :
    radialChart hs hr p (radial r u) = polarLinear (sphereChart p u, 0) := by
  change polarLinear (polarForward r p (radial r u)) = _
  rw [polarForward, radial_norm (hr u), direction_radial (hr u), project_coe, sub_self]

theorem radial_mem_radialChart_source (hs : ContDiff ℝ ∞ r)
    (hr : ∀ u : Sphere, 0 < r (u : Ambient)) {p u : Sphere}
    (hu : u ∈ (sphereChart p).source) :
    radial r u ∈ (radialChart hs hr p).source := by
  rw [radialChart_source]
  refine ⟨radial_ne_zero (hr u), ?_⟩
  rw [direction_radial (hr u)]
  simpa [unproject, (sphereChart p).left_inv hu] using
    (inner_unproject_ne_one p (sphereChart p u))

theorem radial_isImmersion (hs : ContDiff ℝ ∞ r)
    (hr : ∀ u : Sphere, 0 < r (u : Ambient)) :
    IsImmersion surfaceModel 𝓘(ℝ, Ambient) ∞ (radial r) := by
  refine ⟨ℝ, inferInstance, inferInstance, ?_⟩
  intro u
  let p : Sphere := -u
  have hchart : chartAt SurfaceModel u = sphereChart p := rfl
  have hu : u ∈ (sphereChart p).source := by
    rw [← hchart]
    exact mem_chart_source SurfaceModel u
  apply IsImmersionAtOfComplement.mk_of_charts
    polarLinear (sphereChart p) (radialChart hs hr p) hu (radial_mem_radialChart_source hs hr hu)
  · rw [← hchart]
    exact IsManifold.chart_mem_maximalAtlas u
  · exact radialChart_mem_atlas hs hr p
  · exact fun _ hv => radial_mem_radialChart_source hs hr hv
  · intro a ha
    change radialChart hs hr p (radial r ((sphereChart p).symm a)) = polarLinear (a, 0)
    rw [radialChart_apply_radial, (sphereChart p).right_inv (by simp)]

end CG

end

/- ArcFinal.lean -/
section

open Set

namespace CG

theorem surface_counterexample : ¬ (type_of% @OMA.S_mo_434432.main) := by
  classical
  intro hall
  obtain ⟨a, ha, hpos⟩ := exists_positive_arcRadius
  have hr : ∀ u : Sphere, 0 < arcRadius a (u : Ambient) :=
    fun u => hpos u (sphere_norm u)
  have hs := contDiff_arcRadius a
  obtain ⟨c, hc, hdistinct, hcong⟩ := hall Sphere (radial (arcRadius a))
    (radial_isEmbedding hs.continuous hr) (radial_isImmersion hs hr)
  choose T hT using hcong 0
  let W : Fin 3 → ArcSpace ≃ᵢ ArcSpace :=
    fun i => if i = 0 then IsometryEquiv.refl _ else T i
  have hW (i : Fin 3) :
      W i '' (c 0 '' Icc (0 : ℝ) 1) = c i '' Icc (0 : ℝ) 1 := by
    by_cases hi : i = 0
    · subst i
      have he : W 0 = IsometryEquiv.refl ArcSpace := by simp [W]
      rw [he]
      exact Set.image_id _
    · simpa [W, hi, OMA.S_mo_434432.parameterInterval] using hT i
  have himage (i : Fin 3) :
      (fun t => W i (c 0 t)) '' Icc (0 : ℝ) 1 = c i '' Icc (0 : ℝ) 1 := by
    rw [← Set.image_image]
    exact hW i
  refine no_arc_triple a ha hr W (by simp [W]) (c 0) (hc 0).1.1.continuousOn
    (hc 0).1.2.1 ?_ ?_
  · intro i j hij
    apply hdistinct
    exact (himage i).symm.trans (hij.trans (himage j))
  · intro i t ht
    apply (hc i).2
    rw [OMA.S_mo_434432.parameterInterval, ← himage i]
    exact mem_image_of_mem _ ht

end CG

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_434432.main) :=
  _root_.CG.surface_counterexample
