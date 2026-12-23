import OMAReductions.R_mo_307165_R1
import Mathlib

/-
MathOverflow 307165, hypersimplices. Reduction by @bigdegenenergy.
Proof by Astra 6.3 Medium. A coordinate exchange at an exposed pair
preserves the sum vector, so both exchanged points still maximize the
supporting functional. Extremality forces one exchange to suffice.
-/
noncomputable section
open OMA.S_mo_307165
open Finset
namespace Hypersimplex
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n k d : ℕ}

def total (n : ℕ) : E n →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' x y := by simp [sum_add_distrib]
  map_smul' a x := by simp [mul_sum]

def binary (x : E n) := ∀ i, x i = 0 ∨ x i = 1
def layer (n k : ℕ) := {x : E n | binary x ∧ total n x = k}
def vec (s : Finset (Fin n)) : E n := WithLp.toLp 2 (fun i => if i ∈ s then 1 else 0)
def supp (x : E n) := univ.filter fun i => x i = 1

@[simp] lemma vec_apply (s : Finset (Fin n)) (i : Fin n) :
    vec s i = if i ∈ s then 1 else 0 := rfl
@[simp] lemma supp_mem (x : E n) (i : Fin n) : i ∈ supp x ↔ x i = 1 := by simp [supp]
@[simp] lemma supp_vec (s : Finset (Fin n)) : supp (vec s) = s := by ext;simp
lemma vec_supp {x : E n} (hx : binary x) : vec (supp x) = x := by
  ext i
  rcases hx i with h|h <;> simp [h]

lemma vec_total (s : Finset (Fin n)) : total n (vec s) = (s.card : ℝ) := by
  change ∑ i, vec s i = _
  simp
lemma vec_mem (s : Finset (Fin n)) : vec s ∈ layer n s.card := by
  exact ⟨by intro i;rw [vec_apply];split <;> simp,vec_total s⟩
lemma supp_card {x : E n} (hx : x ∈ layer n k) : (supp x).card = k := by
  have e := vec_total (supp x)
  rw [vec_supp hx.1,hx.2] at e
  exact_mod_cast e.symm

def sets (n k : ℕ) := powersetCard k (univ : Finset (Fin n))
lemma all_vec : layer n k = vec '' ((sets n k) : Set (Finset (Fin n))) := by
  ext x
  constructor
  · intro hx
    exact ⟨supp x,by simp [sets,supp_card hx],vec_supp hx.1⟩
  · rintro ⟨s,hs,rfl⟩
    have h : s.card = k := (mem_powersetCard.mp hs).2
    rw [← h]
    exact vec_mem _
lemma layer_count (n k : ℕ) : (layer n k).ncard = n.choose k := by
  rw [all_vec,Set.ncard_image_of_injective,Set.ncard_coe_finset]
  · simp [sets]
  · exact Function.LeftInverse.injective supp_vec

def perm (p : Equiv.Perm (Fin n)) : E n ≃ₗᵢ[ℝ] E n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p
@[simp] lemma perm_apply (p : Equiv.Perm (Fin n)) (x : E n) (i : Fin n) :
    perm p x i = x (p.symm i) := rfl
lemma perm_total (p : Equiv.Perm (Fin n)) (x : E n) :
    total n (perm p x) = total n x := Equiv.sum_comp p.symm x
lemma perm_mem (p : Equiv.Perm (Fin n)) {x : E n} (hx : x ∈ layer n k) :
    perm p x ∈ layer n k := ⟨fun i => hx.1 (p.symm i),(perm_total p x).trans hx.2⟩

lemma chart (d k : ℕ) : ∃ a : E d →ᵃ[ℝ] E (d+1), Isometry a ∧
    ∀ y, (∃ x, a x = y) ↔ total (d+1) y = (k : ℝ) := by
  let f := total (d+1)
  let w := vec ({0} : Finset (Fin (d+1)))
  have hw : f w = 1 := by simp [f,w,vec_total]
  have hs : Function.Surjective f := fun x => ⟨x • w,by simp [hw]⟩
  have hd : Module.finrank ℝ (LinearMap.ker f) = d := by
    have h := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs] at h
    simp at h
    omega
  let e := ((stdOrthonormalBasis ℝ (LinearMap.ker f)).reindex (finCongr hd)).repr.symm
  let L := (LinearMap.ker f).subtype.comp e.toLinearEquiv.toLinearMap
  let b := (k : ℝ) • w
  have hb : f b = (k : ℝ) := by simp [b,hw]
  let a : E d →ᵃ[ℝ] E (d+1) := AffineMap.mk' (fun x => L x + b) L 0 (by intro x;simp)
  refine ⟨a,?_,?_⟩
  · apply Isometry.of_dist_eq
    intro x y
    change dist (L x + b) (L y + b) = _
    rw [dist_add_right]
    exact e.isometry.dist_eq _ _
  · intro y
    constructor
    · rintro ⟨x,rfl⟩
      change f (L x + b) = _
      have h : f (L x) = 0 := (e x).property
      rw [map_add,h,hb,zero_add]
    · intro hy
      have h : y - b ∈ LinearMap.ker f := by
        rw [LinearMap.mem_ker,map_sub,hb]
        exact sub_eq_zero.mpr hy
      obtain ⟨x,hx⟩ := e.surjective ⟨y - b,h⟩
      exact ⟨x,show L x + b = y by rw [show L x = y - b from congrArg Subtype.val hx,sub_add_cancel]⟩


lemma insert_vec (s : Finset (Fin n)) {i} (hi : i ∉ s) :
    vec (insert i s) = vec ({i} : Finset (Fin n)) + vec s := by
  ext j
  by_cases e : j = i
  · subst j;simp [hi]
  · simp [e]

lemma spans {D : Submodule ℝ (E n)} (hk : 1 ≤ k) (hn : k < n)
    (hd : ∀ x ∈ layer n k, ∀ y ∈ layer n k, x - y ∈ D)
    (w : E n) (hw : total n w = 0) : w ∈ D := by
  have ex (i j : Fin n) : vec {i} - vec {j} ∈ D := by
    by_cases h : i = j
    · subst i;simp
    have hc : k - 1 ≤ (univ \ ({i,j} : Finset (Fin n))).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair h]
      omega
    obtain ⟨s,hs,hs'⟩ := exists_subset_card_eq hc
    have hi : i ∉ s := fun hi => (mem_sdiff.mp (hs hi)).2 (by simp)
    have hj : j ∉ s := fun hj => (mem_sdiff.mp (hs hj)).2 (by simp)
    have hu := vec_mem (insert i s)
    have hv := vec_mem (insert j s)
    rw [card_insert_of_notMem hi,hs',Nat.sub_add_cancel hk,insert_vec _ hi] at hu
    rw [card_insert_of_notMem hj,hs',Nat.sub_add_cancel hk,insert_vec _ hj] at hv
    simpa using hd _ hu _ hv
  let j : Fin n := ⟨0,by omega⟩
  have he : ∑ i, w i • vec {i} = w := by
    ext r
    change EuclideanSpace.projₗ r (∑ i, w i • vec {i}) = w r
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
    change ∑ i, w i * vec {i} r = w r
    simp
  have eq : ∑ i, w i • (vec {i} - vec {j}) = w := by
    change ∑ i, w i = 0 at hw
    simp_rw [smul_sub]
    rw [sum_sub_distrib,he,← Finset.sum_smul,hw,zero_smul,sub_zero]
  exact eq ▸ D.sum_mem (fun i _ => D.smul_mem _ (ex i j))

variable {a : E d →ᵃ[ℝ] E n} {V : Finset (E d)}

lemma full (hk : 1 ≤ k) (hn : k < n) (ha : Isometry a)
    (ht : ∀ x, total n (a x) = (k : ℝ)) (hv : a '' (V : Set (E d)) = layer n k) :
    IsFullDim V := by
  let A := affineSpan ℝ (V : Set (E d))
  have ex : (V : Set (E d)).Nonempty := by
    obtain ⟨s,_,hs⟩ := exists_subset_card_eq (show k ≤ (univ : Finset (Fin n)).card by
      rw [card_univ,Fintype.card_fin];omega)
    have h := vec_mem s
    rw [hs,← hv] at h
    exact ⟨_,h.choose_spec.1⟩
  obtain ⟨x,hx⟩ := ex
  have hx' : x ∈ A := subset_affineSpan ℝ _ hx
  let D := A.direction.map a.linear
  have hm (x y : E d) : a.linear (x - y) = a x - a y := by
    exact (a.linearMap_vsub x y)
  have hD : ∀ u ∈ layer n k, ∀ v ∈ layer n k, u - v ∈ D := by
    rw [← hv]
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv',rfl⟩
    exact ⟨u-v,AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ _ hu) (subset_affineSpan ℝ _ hv'),hm u v⟩
  apply top_unique
  intro y _
  obtain ⟨w,hw,he⟩ := spans hk hn hD (a y - a x) (by rw [map_sub,ht,ht,sub_self])
  have eq := (a.linear_injective_iff.mpr ha.injective) (he.trans (hm y x).symm)
  rw [eq] at hw
  simpa using AffineSubspace.vadd_mem_of_mem_direction hw hx'

lemma vertices_all (hk : 1 ≤ k) (ha : Isometry a)
    (hv : a '' (V : Set (E d)) = layer n k) : vertices V = (V : Set (E d)) := by
  have hs : layer n k ⊆ Metric.sphere 0 (Real.sqrt k) := by
    intro x hx
    rw [Metric.mem_sphere,dist_zero_right,← Real.sqrt_sq (norm_nonneg x),EuclideanSpace.real_norm_sq_eq]
    congr 1
    refine Eq.trans ?_ hx.2
    apply Finset.sum_congr rfl
    intro i _
    rcases hx.1 i with h|h <;> simp [h]
  have hb : a '' polytope V ⊆ Metric.closedBall 0 (Real.sqrt k) := by
    unfold polytope
    rw [AffineMap.image_convexHull,hv]
    exact convexHull_min (hs.trans Metric.sphere_subset_closedBall) (convex_closedBall _ _)
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  intro x hx
  have hx' := hs (hv ▸ Set.mem_image_of_mem a hx)
  have hpos : 0 < (k : ℝ) := by exact_mod_cast hk
  have he := StrictConvexSpace.sphere_subset_extremePoints_closedBall 0
    (Real.sqrt_pos.mpr hpos).ne' hx'
  refine mem_extremePoints_iff_forall_segment.mpr ⟨subset_convexHull _ _ hx,?_⟩
  intro u hu v hv' hseg
  have hm : a x ∈ segment ℝ (a u) (a v) := by
    rw [← image_segment]
    exact Set.mem_image_of_mem a hseg
  exact (mem_extremePoints_iff_forall_segment.mp he).2 _ (hb (Set.mem_image_of_mem a hu))
    _ (hb (Set.mem_image_of_mem a hv')) hm |>.imp (fun h => ha.injective h) (fun h => ha.injective h)

lemma realization (ha : Isometry a) (ht : ∀ y, (∃ x, a x = y) ↔ total n y = (k : ℝ))
    (hv : a '' (V : Set (E d)) = layer n k) (p : Equiv.Perm (Fin n)) :
    ∃ g : E d ≃ᵢ E d, g '' polytope V = polytope V ∧ ∀ x, a (g x) = perm p (a x) := by
  have h (p : Equiv.Perm (Fin n)) (x : E d) : ∃ y, a y = perm p (a x) :=
    (ht _).mpr ((perm_total _ _).trans ((ht _).mp ⟨x,rfl⟩))
  choose f hf using h
  have hi : Isometry (f p) := by
    apply Isometry.of_dist_eq
    intro u v
    rw [← ha.dist_eq (f p u) (f p v),hf,hf,(perm p).isometry.dist_eq,ha.dist_eq]
  have hinv (x : E d) : f p (f p.symm x) = x := by
    apply ha.injective
    rw [hf,hf]
    ext i;simp
  let g : E d ≃ᵢ E d := ⟨Equiv.ofBijective (f p) ⟨hi.injective,fun x => ⟨_,hinv x⟩⟩,hi⟩
  have hm (p : Equiv.Perm (Fin n)) {x : E d} (hx : x ∈ (V : Set (E d))) : f p x ∈ (V : Set (E d)) := by
    have h' : a (f p x) ∈ layer n k := by
      rw [hf]
      exact perm_mem _ (hv ▸ Set.mem_image_of_mem a hx)
    rw [← hv] at h'
    obtain ⟨u,hu,he⟩ := h'
    exact ha.injective he ▸ hu
  have hgv : g '' (V : Set (E d)) = V := by
    exact Set.Subset.antisymm (Set.image_subset_iff.mpr (fun _ hx => hm p hx))
      (fun x hx => ⟨_,hm p.symm hx,hinv x⟩)
  refine ⟨g,?_,hf p⟩
  change g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap '' convexHull ℝ (V : Set (E d)) =
    convexHull ℝ (V : Set (E d))
  rw [AffineMap.image_convexHull]
  exact congrArg (convexHull ℝ) hgv

lemma perm_eq {x y : E n} (hx : x ∈ layer n k) (hy : y ∈ layer n k)
    (p : Equiv.Perm (Fin n)) (h : ∀ r, r ∈ supp x ↔ p r ∈ supp y) : perm p x = y := by
  ext r
  rw [perm_apply]
  have hr := h (p.symm r)
  rw [p.apply_symm_apply,supp_mem,supp_mem] at hr
  rcases hx.1 (p.symm r) with h1|h1
  · rcases hy.1 r with h2|h2
    · exact h1.trans h2.symm
    · exact (zero_ne_one (h1.symm.trans (hr.mpr h2))).elim
  · exact h1.trans (hr.mp h1).symm

lemma match_support {x y : E n} (hx : x ∈ layer n k) (hy : y ∈ layer n k) :
    Nonempty ({r // r ∈ supp x} ≃ {r // r ∈ supp y}) :=
  ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_coe,supp_card hx,supp_card hy])⟩

lemma align {x y : E n} (hx : x ∈ layer n k) (hy : y ∈ layer n k)
    {i j u v : Fin n} (hi : i ∈ supp x) (hj : j ∉ supp x)
    (hu : u ∈ supp y) (hv : v ∉ supp y) :
    ∃ p : Equiv.Perm (Fin n), perm p x = y ∧ p i = u ∧ p j = v := by
  classical
  obtain ⟨e⟩ := match_support hx hy
  let g := e.trans (Equiv.swap (e ⟨i,hi⟩) ⟨u,hu⟩)
  let h := e.toCompl.trans (Equiv.swap (e.toCompl ⟨j,hj⟩) ⟨v,hv⟩)
  let p := Equiv.subtypeCongr g h
  have hp (r : Fin n) (hr : r ∈ supp x) : p r = g ⟨r,hr⟩ := by
    simp [p,Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_pos hr]
  have hq (r : Fin n) (hr : r ∉ supp x) : p r = h ⟨r,hr⟩ := by
    simp [p,Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_neg hr]
  refine ⟨p,perm_eq hx hy p ?_,?_,?_⟩
  · intro r
    by_cases hr : r ∈ supp x
    · rw [hp _ hr];exact iff_of_true hr (g ⟨r,hr⟩).property
    · rw [hq _ hr];exact iff_of_false hr (h ⟨r,hr⟩).property
  · rw [hp i hi];simp [g]
  · rw [hq j hj];simp [h]

lemma find_coord {x y : E n} (hx : x ∈ layer n k) (hy : y ∈ layer n k) (hne : x ≠ y) :
    ∃ i, i ∈ supp x ∧ i ∉ supp y := by
  by_contra! h
  have he : supp x = supp y := eq_of_subset_of_card_le (fun i hi => h i hi)
    (by rw [supp_card hx,supp_card hy])
  exact hne ((vec_supp hx.1).symm.trans ((congrArg vec he).trans (vec_supp hy.1)))

lemma exchange (ha : Isometry a) (hv : a '' (V : Set (E d)) = layer n k)
    (hext : vertices V = (V : Set (E d))) {x y : E d} (e : IsEdge V x y) :
    ∃ i j, i ∈ supp (a x) ∧ j ∉ supp (a x) ∧ perm (Equiv.swap i j) (a x) = a y := by
  obtain ⟨hne,hx,hy,ℓ,c,hb,hs⟩ := e
  rw [hext] at hx hy
  have hu : a x ∈ layer n k := hv ▸ Set.mem_image_of_mem a hx
  have hw : a y ∈ layer n k := hv ▸ Set.mem_image_of_mem a hy
  obtain ⟨i,hi,hi'⟩ := find_coord hu hw (ha.injective.ne hne)
  obtain ⟨j,hj,hj'⟩ := find_coord hw hu (ha.injective.ne (Ne.symm hne))
  refine ⟨i,j,hi,hj',?_⟩
  let p := Equiv.swap i j
  have h₁ := perm_mem p hu
  have h₂ := perm_mem p hw
  rw [← hv] at h₁ h₂
  obtain ⟨u,hu',eu⟩ := h₁
  obtain ⟨v,hv',ev⟩ := h₂
  have he : a u + a v = a x + a y := by
    rw [eu,ev,← map_add]
    have hij : (a x + a y) i = (a x + a y) j := by
      have hxi := (supp_mem _ _).mp hi
      have hyj := (supp_mem _ _).mp hj
      have hxj := (hu.1 j).resolve_right (mt (supp_mem _ _).mpr hj')
      have hyi := (hw.1 i).resolve_right (mt (supp_mem _ _).mpr hi')
      simp [hxi,hxj,hyi,hyj]
    ext r
    simp only [perm_apply,p,Equiv.symm_swap]
    exact Equiv.apply_swap_eq_self hij _
  have hd : u - x = y - v := by
    apply a.linear_injective_iff.mpr ha.injective
    change a.linear (u -ᵥ x) = a.linear (y -ᵥ v)
    rw [a.linearMap_vsub,a.linearMap_vsub,vsub_eq_sub,vsub_eq_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm _ _))
  have eq := congrArg ℓ hd
  rw [map_sub,map_sub] at eq
  have hxx : x ∈ {t ∈ polytope V | ℓ t = c} := by rw [hs];exact left_mem_segment _ _ _
  have hyy : y ∈ {t ∈ polytope V | ℓ t = c} := by rw [hs];exact right_mem_segment _ _ _
  have hU : u ∈ polytope V := subset_convexHull _ _ hu'
  have hV : v ∈ polytope V := subset_convexHull _ _ hv'
  have eU : ℓ u = c := by linarith [hb u hU,hb v hV,hxx.2,hyy.2]
  have hseg : u ∈ segment ℝ x y := by rw [← hs];exact ⟨hU,eU⟩
  rw [← hext] at hu'
  rcases (mem_extremePoints_iff_forall_segment.mp hu').2 _ hxx.1 _ hyy.1 hseg with ex|ey
  · subst u
    have h := congrArg (fun w : E n => w i) eu
    change a x i = a x (p.symm i) at h
    simp [p] at h
    exact (hj' ((supp_mem _ _).mpr (h.symm.trans ((supp_mem _ _).mp hi)))).elim
  · exact eu.symm.trans (congrArg a ey.symm)

lemma transport (p : Equiv.Perm (Fin n)) (i j : Fin n) (x : E n) :
    perm p (perm (Equiv.swap i j) x) = perm (Equiv.swap (p i) (p j)) (perm p x) := by
  ext r
  obtain ⟨r,rfl⟩ := p.surjective r
  simp only [perm_apply,Equiv.symm_swap,Equiv.swap_apply_def,p.symm_apply_apply,p.apply_eq_iff_eq]
  split_ifs <;> simp

lemma transitive (ha : Isometry a)
    (ht : ∀ y, (∃ x, a x = y) ↔ total n y = (k : ℝ))
    (hv : a '' (V : Set (E d)) = layer n k) (hext : vertices V = (V : Set (E d))) :
    IsVertexTransitive V ∧ IsEdgeTransitive V := by
  have ht' (x) (hx : x ∈ vertices V) : a x ∈ layer n k := by
    rw [hext] at hx
    exact hv ▸ Set.mem_image_of_mem a hx
  constructor
  · intro x hx y hy
    have hu := ht' x hx
    have hw := ht' y hy
    obtain ⟨e⟩ := match_support hu hw
    have he := perm_eq hu hw e.extendSubtype
      (fun r => ⟨e.extendSubtype_mem r,not_imp_not.mp (e.extendSubtype_not_mem r)⟩)
    obtain ⟨g,hg,happ⟩ := realization ha ht hv e.extendSubtype
    exact ⟨g,hg,ha.injective ((happ x).trans he)⟩
  · intro x y z w e f
    obtain ⟨i,j,hi,hj,he⟩ := exchange ha hv hext e
    obtain ⟨u,v,hu,hv',hf⟩ := exchange ha hv hext f
    obtain ⟨p,hp,pi,pj⟩ := align (ht' x e.2.1) (ht' z f.2.1) hi hj hu hv'
    obtain ⟨g,hg,happ⟩ := realization ha ht hv p
    have h1 : g x = z := ha.injective ((happ x).trans hp)
    have h2 : g y = w := by
      apply ha.injective
      rw [happ,← he,transport,pi,pj,hp,hf]
    exact ⟨g,hg,by rw [h1,h2]⟩

end Hypersimplex
open Hypersimplex

theorem OMA.solution : OMA.R_mo_307165_R1.H1 := by
  classical
  intro d k hk hd
  obtain ⟨a,ha,ht⟩ := chart d k
  have hfin : (layer (d+1) k).Finite := by
    rw [all_vec]
    exact Set.Finite.image _ (Finset.finite_toSet _)
  let V := (hfin.preimage ha.injective.injOn).toFinset
  have hV : (V : Set (E d)) = a ⁻¹' layer (d+1) k := Set.Finite.coe_toFinset _
  have hv : a '' (V : Set (E d)) = layer (d+1) k := by
    rw [hV]
    exact Set.image_preimage_eq_of_subset (fun y hy => (ht y).mpr hy.2)
  have he := vertices_all hk ha hv
  obtain ⟨hvt,het⟩ := transitive ha ht hv he
  refine ⟨V,a,ha,by rw [he];exact hv,full hk (by omega) ha
    (fun x => (ht _).mp ⟨x,rfl⟩) hv,hvt,het,?_⟩
  rw [he,← Set.ncard_image_of_injective _ ha.injective,hv,layer_count]
end
