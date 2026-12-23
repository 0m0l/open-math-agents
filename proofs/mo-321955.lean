import OMAStatements.S_mo_321955
import Mathlib

/-! Fold the sphere along the equator. The reflection preserves area and the
equator is null. For points in the dome, going to a reflected copy can only
increase the angle. Thus all angular neighborhoods commute with doubling.
The cone and isometry arguments adapt our spherical-cap calculation for MO-267347. -/
open OMA.S_mo_321955 Set MeasureTheory Real Metric
open scoped RealInnerProductSpace ENNReal Pointwise
namespace HemisphereExpansion
noncomputable section
theorem equator_null {n : ℕ} (y : Sphere n) :
    (volume : Measure (Space n)).toSphere {z : Sphere n | inner ℝ (y : Space n) (z : Space n) = 0} = 0 := by
  let L := (innerSL ℝ (y : Space n)).toLinearMap
  have hy : ‖(y : Space n)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hker : L.ker ≠ ⊤ := by
    intro h
    have hmem : (y : Space n) ∈ L.ker := h ▸ Submodule.mem_top
    change inner ℝ (y : Space n) (y : Space n) = 0 at hmem
    rw [real_inner_self_eq_norm_sq, hy] at hmem
    norm_num at hmem
  rw [Measure.toSphere_apply']
  · suffices (volume : Measure (Space n)) (Ioo (0 : ℝ) 1 •
        (Subtype.val '' {z : Sphere n | inner ℝ (y : Space n) (z : Space n) = 0})) = 0 by
      rw [this, mul_zero]
    apply measure_mono_null _ (Measure.addHaar_submodule volume L.ker hker)
    rintro _ ⟨r, _, _, ⟨z, hz, rfl⟩, rfl⟩
    exact L.ker.smul_mem r hz
  · exact isClosed_eq (by fun_prop) continuous_const |>.measurableSet

noncomputable def sphereMap {n : ℕ} (T : Space n ≃ₗᵢ[ℝ] Space n) (z : Sphere n) : Sphere n :=
  ⟨T z, mem_sphere_zero_iff_norm.mpr (T.norm_map _ |>.trans (mem_sphere_zero_iff_norm.mp z.property))⟩

theorem sphereMap_preserving {n : ℕ} (T : Space n ≃ₗᵢ[ℝ] Space n) :
    MeasurePreserving (sphereMap T) (volume : Measure (Space n)).toSphere
      (volume : Measure (Space n)).toSphere := by
  have hm : Measurable (sphereMap T) := by
    apply Continuous.measurable
    exact (T.continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs]
  congr 1
  have hcone : Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereMap T ⁻¹' s)) =
      T ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext v
    constructor
    · rintro ⟨r,hr,_,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨r,hr,_,⟨sphereMap T u,hu,rfl⟩,(T.map_smul r u).symm⟩
    · rintro ⟨r,hr,_,⟨u,hu,rfl⟩,he⟩
      refine ⟨r,hr,_,⟨sphereMap T.symm u,?_,rfl⟩,T.injective ?_⟩
      · change sphereMap T (sphereMap T.symm u) ∈ s
        convert hu using 1
        apply Subtype.ext
        exact T.apply_symm_apply _
      · simpa [sphereMap] using he
  rw [hcone]
  exact T.measurePreserving.measure_preimage_emb T.toHomeomorph.measurableEmbedding _

variable {d : ℕ}
def T (p : Sphere d) : Space d ≃ₗᵢ[ℝ] Space d :=
  (ℝ ∙ (p : Space d)).reflection.trans (LinearIsometryEquiv.neg ℝ)
def flip (p : Sphere d) := sphereMap (T p)

lemma invol (p x : Sphere d) : flip p (flip p x) = x := by
  apply Subtype.ext
  change -((ℝ ∙ (p : Space d)).reflection (-((ℝ ∙ (p : Space d)).reflection x))) = _
  simp

def dot (x y : Sphere d) := inner ℝ (x : Space d) (y : Space d)
lemma dot_flip (p x y : Sphere d) :
    dot (flip p x) y = dot x y - 2 * dot p x * dot p y := by
  change inner ℝ (-((ℝ ∙ (p : Space d)).reflection x)) (y : Space d) = _
  rw [inner_neg_left, Submodule.reflection_singleton_apply,mem_sphere_zero_iff_norm.mp p.property]
  simp [dot,real_inner_smul_left,two_smul,inner_sub_left,inner_add_left]; ring

lemma dot_f (p x : Sphere d) : dot p (flip p x) = -dot p x := by
  rw [show dot p (flip p x) = dot (flip p x) p from real_inner_comm ..,dot_flip]
  have h : dot p p = 1 := by simp [dot,mem_sphere_zero_iff_norm.mp p.property]
  rw [h, show dot x p = dot p x from real_inner_comm ..]
  ring

lemma dmeas (p : Sphere d) : MeasurableSet (dome p) := by
  exact isClosed_le continuous_const (by fun_prop) |>.measurableSet

def double (p : Sphere d) (S : Set (Sphere d)) := S ∪ flip p ⁻¹' S

lemma double_area (p : Sphere d) {S : Set (Sphere d)} (hs : MeasurableSet S)
    (sub : S ⊆ dome p) : area (double p S) = 2 * area S := by
  let μ := (volume : Measure (Space d)).toSphere
  have mp := sphereMap_preserving (T p)
  have hf : MeasurableSet (flip p ⁻¹' S) := mp.measurable hs
  have he : μ (S ∩ (flip p ⁻¹' S)) = 0 := by
    apply measure_mono_null _ (equator_null p)
    intro x hx
    have h₁ : 0 ≤ dot p x := sub hx.1
    have h₂ : 0 ≤ dot p (flip p x) := sub hx.2
    rw [dot_f] at h₂
    exact le_antisymm (neg_nonneg.mp h₂) h₁
  have ha := measureReal_union_add_inter (μ := μ) (s := S) hf
  have hpre : μ.real (flip p ⁻¹' S) = μ.real S :=
    congrArg ENNReal.toReal (mp.measure_preimage hs.nullMeasurableSet)
  change μ.real (S ∪ flip p ⁻¹' S) = 2 * μ.real S
  rw [show μ.real (S ∩ flip p ⁻¹' S) = 0 by simp [Measure.real,he],hpre] at ha
  linarith

lemma double_dome (p : Sphere d) : double p (dome p) = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases h : 0 ≤ dot p x
  · exact Or.inl h
  · right
    change 0 ≤ dot p (flip p x)
    rw [dot_f]
    linarith

lemma expand_meas (S : Set (Sphere d)) (ε : ℝ) : MeasurableSet (expand S ε) := by
  apply MeasurableSet.iInter
  intro m
  apply IsOpen.measurableSet
  exact isOpen_iUnion fun y => isOpen_iUnion fun _ => isOpen_lt
    (continuous_arccos.comp (by fun_prop)) continuous_const

lemma mem_expand {z : Sphere d} {S : Set (Sphere d)} {ε : ℝ} :
    z ∈ expand S ε ↔ ∀ m : ℕ, ∃ y ∈ S, arccos (dot z y) < ε + 1/((m:ℝ)+1) := by
  simp [expand,dot]

lemma nearer (p z y : Sphere d) (hz : z ∈ dome p) (hy : y ∈ dome p) :
    arccos (dot z y) ≤ arccos (dot z (flip p y)) := by
  apply arccos_le_arccos
  rw [show dot z (flip p y) = dot (flip p y) z from real_inner_comm ..,dot_flip,
      show dot y z = dot z y from real_inner_comm ..]
  have h := mul_nonneg (show 0 ≤ dot p y from hy) (show 0 ≤ dot p z from hz)
  linarith

lemma reflect_expand (p : Sphere d) (S : Set (Sphere d)) (ε : ℝ) (z : Sphere d) :
    z ∈ expand (double p S) ε → flip p z ∈ expand (double p S) ε := by
  intro h
  apply mem_expand.mpr
  intro m
  obtain ⟨y,hy,ha⟩ := mem_expand.mp h m
  refine ⟨flip p y,?_,?_⟩
  · rcases hy with h|h
    · right
      simpa [invol] using (show flip p (flip p y) ∈ S by rwa [invol])
    · exact Or.inl h
  · have e : dot (flip p z) (flip p y) = dot z y := (T p).inner_map_map _ _
    rwa [e]

lemma inside (p : Sphere d) {S : Set (Sphere d)} (sub : S ⊆ dome p) (ε : ℝ)
    {z : Sphere d} (hz : z ∈ dome p) :
    z ∈ expand (double p S) ε ↔ z ∈ expand S ε := by
  rw [mem_expand,mem_expand]
  constructor
  · intro h m
    obtain ⟨y,hy,ha⟩ := h m
    rcases hy with h | h
    · exact ⟨y,h,ha⟩
    · refine ⟨flip p y,h,lt_of_le_of_lt ?_ ha⟩
      simpa only [invol] using nearer p z (flip p y) hz (sub h)
  · intro h m
    obtain ⟨y,hy,ha⟩ := h m
    exact ⟨y,Or.inl hy,ha⟩

lemma double_expand (p : Sphere d) {S : Set (Sphere d)} (sub : S ⊆ dome p) (ε : ℝ) :
    expand (double p S) ε = double p (dome p ∩ expand S ε) := by
  ext z
  constructor
  · intro h
    rcases (show z ∈ double p (dome p) by simp [double_dome]) with hz|hz
    · exact Or.inl ⟨hz,(inside p sub ε hz).mp h⟩
    · exact Or.inr ⟨hz,(inside p sub ε hz).mp (reflect_expand p S ε z h)⟩
  · rintro (⟨hz,hs⟩ | ⟨hz,hs⟩)
    · exact (inside p sub ε hz).mpr hs
    · simpa only [invol] using reflect_expand p S ε (flip p z) ((inside p sub ε hz).mpr hs)

end
end HemisphereExpansion

open HemisphereExpansion in
theorem OMA.solution : type_of% @OMA.S_mo_321955.main := by
  intro d _ p S hs sub
  have total : area (univ : Set (Sphere d)) = 2 * area (dome p) := by
    simpa only [double_dome] using double_area p (dmeas p) (Subset.rfl)
  have hs' : MeasurableSet (double p S) := hs.union ((sphereMap_preserving (T p)).measurable hs)
  have ratio (a b : ℝ) : (2*a)/(2*b) = a/b := by ring
  have mass : area (double p S) / area (d := d) univ = area S / area (dome p) := by
    rw [double_area p hs sub,total,ratio]
  have expanded (ε : ℝ) : area (expand (double p S) ε) / area (d := d) univ =
      area (dome p ∩ expand S ε) / area (dome p) := by
    rw [double_expand p sub,double_area p ((dmeas p).inter (expand_meas S ε))
      (inter_subset_left),total,ratio]
  refine ⟨⟨double p S,hs',mass,fun ε _ => expanded ε⟩,?_⟩
  intro isoperimetry hemisphereBound half ε hε
  rw [← expanded]
  exact (hemisphereBound ε hε).trans (div_le_div_of_nonneg_right
    (isoperimetry _ hs' (mass.trans half) ε hε) ENNReal.toReal_nonneg)
