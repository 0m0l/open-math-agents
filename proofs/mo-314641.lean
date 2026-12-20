import OMAStatements.S_mo_314641
import Mathlib

-- Problem: mo-314641
-- Upstream: https://mathoverflow.net/questions/314641
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_314641
open OMA.S_mo_314641 Topology Filter
local instance (d : ℕ) : MeasurableSpace (Torus d) := borel (Torus d)
local instance (d : ℕ) : BorelSpace (Torus d) := ⟨rfl⟩

abbrev M (n r : ℕ) := Matrix (Fin n) (Fin r) ℂ
variable {n r d : ℕ}

def Has (r : ℕ) (p : M n n) := ∃ a : M n r, ∃ b : M r n, a * b = p ∧ b * a = 1

lemma start (p : M n n) (hp : p * p = p) : ∃ r, Has r p := by
  let f := Matrix.toLin' p
  let e := (Module.finBasis ℂ (LinearMap.range f)).equivFun
  have hf (v) : f (f v) = f v := by
    change (Matrix.toLin' p ∘ₗ Matrix.toLin' p) v = _
    rw [← Matrix.toLin'_mul, hp]
  refine ⟨_, LinearMap.toMatrix' ((LinearMap.range f).subtype ∘ₗ e.symm.toLinearMap),
    LinearMap.toMatrix' (e.toLinearMap ∘ₗ f.rangeRestrict), ?_, ?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro v
    change ↑(e.symm (e (f.rangeRestrict v))) = f v
    rw [e.symm_apply_apply]
    rfl
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    apply LinearMap.ext
    intro v
    change e (f.rangeRestrict ↑(e.symm v)) = v
    suffices h : f.rangeRestrict ↑(e.symm v) = e.symm v by rw [h, e.apply_symm_apply]
    generalize e.symm v = w
    obtain ⟨w, u, rfl⟩ := w
    exact Subtype.ext (hf u)

lemma move {p q u v : M n n} (h : u * p = q * u) (hu : u * v = 1) (hv : v * u = 1)
    {a : M n r} {b : M r n} (ha : a * b = p) (hb : b * a = 1) :
    u * a * (b * v) = q ∧ b * v * (u * a) = 1 := by
  constructor
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc u a, ha, h, Matrix.mul_assoc, hu, Matrix.mul_one]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc b v, hv, Matrix.mul_one, hb]

def link (p q : M n n) := q * p + (1 - q) * (1 - p)

lemma intertwine {p q : M n n} (hp : p * p = p) (hq : q * q = q) :
    link p q * p = q * link p q := by
  unfold link
  rw [add_mul, mul_add, mul_assoc, hp, mul_assoc, sub_mul 1 p p, one_mul, hp,
    sub_self, mul_zero, add_zero, ← mul_assoc, hq, ← mul_assoc, mul_sub q 1 q, mul_one, hq,
    sub_self, zero_mul, add_zero]

variable (P : Torus d → M n n) (hc : Continuous P) (hi : ∀ x, P x * P x = P x)
include hc hi in
lemma near (x : Torus d) : ∀ᶠ y in 𝓝 x, (link (P x) (P y)).det ≠ 0 := by
  have h : Continuous (fun y => link (P x) (P y)) := by unfold link; fun_prop
  apply h.matrix_det.continuousAt.eventually_ne
  simp [link, sub_mul, mul_sub, hi]

include hc hi in
lemma globalRank : ∃ r, ∀ x, Has r (P x) := by
  obtain ⟨r, hr⟩ := start _ (hi 0)
  let s := {x | Has r (P x)}
  have he (x) : ∀ᶠ y in 𝓝 x, Has r (P x) ↔ Has r (P y) := by
    filter_upwards [near P hc hi x] with y hy
    have hu := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy)
    have hv := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy)
    have h := intertwine (hi x) (hi y)
    constructor
    · rintro ⟨a,b,ha,hb⟩
      exact ⟨_, _, move h hu hv ha hb⟩
    · rintro ⟨a,b,ha,hb⟩
      have hh : (link (P x) (P y))⁻¹ * P y = P x * (link (P x) (P y))⁻¹ := by
        calc
          _ = (link (P x) (P y))⁻¹ * (P y * link (P x) (P y)) * (link (P x) (P y))⁻¹ := by
            rw [mul_assoc, mul_assoc, hu, mul_one]
          _ = _ := by rw [← h, ← mul_assoc, hv, one_mul]
      exact ⟨_, _, move hh hv hu ha hb⟩
  have hs : IsClopen s := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun x hx => (he x).mono fun _ h => mt h.mpr hx
    · exact isOpen_iff_mem_nhds.mpr fun x hx => (he x).mono fun _ h => h.mp hx
  exact ⟨r, fun x => show x ∈ s from hs.eq_univ ⟨0, hr⟩ ▸ Set.mem_univ x⟩

lemma entry (c : Prop) [Decidable c] (a b : M n r) (i : Fin n) (j : Fin r) :
    (if c then a else b) i j = if c then a i j else b i j := by split <;> rfl

lemma cut {t : Set (Torus d)} [DecidablePred (· ∈ t)] (ht : IsClosed t)
    {f : Torus d → ℂ} (hf : ContinuousOn f t) :
    BoundedBorel (fun x => if x ∈ t then f x else 0) := by
  obtain ⟨C,hC⟩ := ht.isCompact.bddAbove_image hf.norm
  refine ⟨hf.measurable_piecewise continuousOn_const ht.measurableSet, max C 0, fun x => ?_⟩
  dsimp only
  split
  · exact le_max_of_le_left (hC (Set.mem_image_of_mem _ ‹x ∈ t›))
  · simp

lemma glue {t : Set (Torus d)} [DecidablePred (· ∈ t)] (ht : IsClosed t)
    {f g : Torus d → ℂ} (hf : BoundedBorel f) (hg : BoundedBorel g) :
    BoundedBorel (fun x => if x ∈ t then f x else g x) := by
  obtain ⟨a,C,ha⟩ := hf
  obtain ⟨b,D,hb⟩ := hg
  refine ⟨Measurable.ite ht.measurableSet a b, max C D, fun x => ?_⟩
  dsimp only
  split
  · exact le_max_of_le_left (ha x)
  · exact le_max_of_le_right (hb x)

def Good (r : ℕ) (s : Set (Torus d)) :=
  ∃ t : Set (Torus d), s ⊆ t ∧ IsClosed t ∧
    ∃ (A : Torus d → M n r) (B : Torus d → M r n),
      (∀ i j, BoundedBorel fun x => A x i j) ∧
      (∀ i j, BoundedBorel fun x => B x i j) ∧
      ∀ x ∈ t, A x * B x = P x ∧ B x * A x = 1

include hc hi in
lemma localGood (hr : ∀ x, Has r (P x)) (x : Torus d) :
    ∃ t ∈ 𝓝 x, Good P r t := by
  classical
  obtain ⟨a,b,ha,hb⟩ := hr x
  let u := fun y => link (P x) (P y)
  have hu : Continuous u := by unfold u link; fun_prop
  obtain ⟨t,ht,htc,hs⟩ := exists_mem_nhds_isClosed_subset
    (show {y | (u y).det ≠ 0} ∈ 𝓝 x from near P hc hi x)
  refine ⟨t, ht, t, Set.Subset.rfl, htc,
    fun y => if y ∈ t then u y * a else 0,
    fun y => if y ∈ t then b * (u y)⁻¹ else 0, ?_, ?_, ?_⟩
  · intro i j
    simp only [entry, Matrix.zero_apply]
    exact cut htc (((hu.matrix_mul (continuous_const (y := a))).matrix_elem i j).continuousOn)
  · intro i j
    simp only [entry, Matrix.zero_apply]
    apply cut htc
    intro y hy
    have hinv : ContinuousAt Inv.inv (u y) := continuousAt_matrix_inv _
      (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (hs hy))
    have h : Continuous (fun z : M n n => (b * z) i j) :=
      (continuous_const.matrix_mul continuous_id).matrix_elem i j
    exact (h.continuousAt.comp (hinv.comp hu.continuousAt)).continuousWithinAt
  · intro y hy
    simp only [if_pos hy]
    exact move (intertwine (hi x) (hi y)) (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hs hy)))
      (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hs hy))) ha hb

lemma combine {s t : Set (Torus d)} (hs : Good P r s) (ht : Good P r t) :
    Good P r (s ∪ t) := by
  classical
  obtain ⟨u,hu,cu,A,B,hA,hB,huv⟩ := hs
  obtain ⟨v,hv,cv,C,D,hC,hD,hvw⟩ := ht
  refine ⟨u ∪ v, Set.union_subset_union hu hv, cu.union cv,
    fun y => if y ∈ u then A y else C y, fun y => if y ∈ u then B y else D y, ?_, ?_, ?_⟩
  · intro i j
    simp only [entry]
    exact glue cu (hA i j) (hC i j)
  · intro i j
    simp only [entry]
    exact glue cu (hB i j) (hD i j)
  · intro y hy
    dsimp only
    split
    · exact huv y ‹_›
    · exact hvw y (hy.resolve_left ‹_›)

include hc hi in
lemma finish : ∃ r, Good P r Set.univ := by
  obtain ⟨r, hr⟩ := globalRank P hc hi
  refine ⟨r, isCompact_univ.induction_on (p := Good P r) ?_ ?_ (fun _ _ => combine P) ?_⟩
  · obtain ⟨_,_,u,_,h⟩ := localGood P hc hi hr 0
    exact ⟨u, Set.empty_subset _, h⟩
  · rintro s t hst ⟨u,hu,h⟩
    exact ⟨u,hst.trans hu,h⟩
  · intro x _
    rw [nhdsWithin_univ]
    exact localGood P hc hi hr x

end OMA.Aux_mo_314641

theorem OMA.solution : type_of% @OMA.S_mo_314641.main := by
  intro d n P hc hi
  obtain ⟨r,t,ht,_,A,B,hA,hB,h⟩ := OMA.Aux_mo_314641.finish P hc hi
  exact ⟨r,A,B,hA,hB,fun x => h x (ht (Set.mem_univ x))⟩
