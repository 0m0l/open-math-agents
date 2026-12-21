import OMAStatements.S_mo_301748
import Mathlib

-- Problem: mo-301748
-- Upstream: https://mathoverflow.net/questions/301748
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Set OMA.S_mo_301748
namespace OMA.Aux_mo_301748
noncomputable section

def nb (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : VectorBornology E where
  bounded := NormBounded
  singleton v := ⟨‖v‖, by simp⟩
  mono h := fun ⟨r, hr⟩ => ⟨r, fun x hx => hr x (h hx)⟩
  union := fun ⟨r, hr⟩ ⟨s, hs⟩ => ⟨max r s, fun x hx =>
    hx.elim (fun h => le_max_of_le_left (hr x h)) (fun h => le_max_of_le_right (hs x h))⟩
  smul a := by
    rintro t ⟨r, hr⟩
    refine ⟨‖a‖ * r, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hr x hx) (norm_nonneg _)
  disk := by
    rintro t ⟨r, hr⟩
    refine ⟨Metric.closedBall 0 r, ?_, ⟨r, ?_⟩, convex_closedBall _ _, balanced_closedBall_zero⟩
    · simpa [subset_def, Metric.mem_closedBall] using hr
    · simp [Metric.mem_closedBall]

lemma present {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    (h : (nb E).bounded s) : DiskPresentation (nb E) E s := by
  refine ⟨LinearMap.id, fun _ _ e => e, ?_, s, h, ?_⟩
  · intro t ht
    change NormBounded _
    simpa using ht
  · simp

abbrev Y := BoundedContinuousFunction ℕ ℝ
def V : Submodule ℝ Y where
  carrier := {f | ∃ n : ℕ, ∀ k ≥ n, f k = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨n,h⟩ ⟨m,l⟩
    exact ⟨max n m, fun k hk => by simp [h k (le_of_max_le_left hk), l k (le_of_max_le_right hk)]⟩
  smul_mem' := by
    rintro a f ⟨n,h⟩
    exact ⟨n, fun k hk => by simp [h k hk]⟩

def d (n : ℕ) : V :=
  ⟨BoundedContinuousFunction.mkOfBound
    ⟨fun k => if k = n then 1 else 0, continuous_of_discreteTopology⟩ 1
    (by intro x y; simp [Real.dist_eq]; split_ifs <;> norm_num),
   n+1, fun k hk => if_neg (by omega)⟩

lemma dn (n : ℕ) : ‖d n‖ ≤ 1 := by
  change ‖(d n).val‖ ≤ 1
  apply (BoundedContinuousFunction.norm_le zero_le_one).2
  intro k
  change ‖if k = n then (1 : ℝ) else 0‖ ≤ 1
  split <;> simp

def coord (k : ℕ) : Y →ₗ[ℝ] ℝ where
  toFun f := f k
  map_add' := by simp
  map_smul' := by simp

lemma indep : LinearIndependent ℝ (fun n => (d n).val) := by
  rw [linearIndependent_iff']
  intro s g h i hi
  have e := congrArg (coord i) h
  have hd (n : ℕ) : coord i (d n).val = if i = n then 1 else 0 := rfl
  simpa [map_sum, hd, hi] using e

lemma small {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (j : E →ₗ[ℝ] V) (hj : Function.Injective j) : FiniteDimensional ℝ E := by
  let P (n : ℕ) : Submodule ℝ E :=
    { carrier := {x | ∀ k ≥ n, (j x).val k = 0}
      zero_mem' := by simp
      add_mem' := fun {x y} h l k hk => by simp [h k hk, l k hk]
      smul_mem' := fun a x h k hk => by simp [h k hk] }
  have fin (n : ℕ) : FiniteDimensional ℝ (P n) := by
    let L : P n →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun x k => (j x.val).val k.val
        map_add' := by intros; ext; simp
        map_smul' := by intros; ext; simp }
    apply FiniteDimensional.of_injective L
    intro x y e
    apply Subtype.ext
    apply hj
    apply Subtype.ext
    ext k
    by_cases hk : k < n
    · exact congrFun e ⟨k,hk⟩
    · exact (x.property k (le_of_not_gt hk)).trans (y.property k (le_of_not_gt hk)).symm
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n => (P n).closed_of_finiteDimensional) (by
      apply eq_univ_of_forall
      intro x
      exact mem_iUnion.mpr (j x).property)
  have he := (P n).eq_top_of_nonempty_interior' hn
  exact FiniteDimensional.of_injective
    (LinearMap.id.codRestrict (P n) (by simp [he])) (fun _ _ h => congrArg Subtype.val h)

abbrev U := (univ : Set (Fin 0 → ℝ))
abbrev S := ↥(ScalarSmooth U)
abbrev Z := ↥(VectorSmooth U (nb V))
def p : U := ⟨0, mem_univ _⟩
def ev : S →ₗ[ℝ] ℝ where
  toFun f := f.val p
  map_add' := by simp
  map_smul' := by simp
def one : S :=
  ⟨fun _ => 1, (contDiffOn_const (c := (1 : ℝ))).congr fun x hx => by simp [zeroExtend, hx]⟩

lemma scalar (f : S) : f = ev f • one := by
  apply Subtype.ext
  funext x
  change f.val x = f.val p * 1
  rw [Subsingleton.elim x p, mul_one]

def val : Z →ₗ[ℝ] V where
  toFun f := f.val p
  map_add' := by simp
  map_smul' := by simp

lemma inj : Function.Injective val := by
  intro f g h
  apply Subtype.ext
  funext x
  rw [Subsingleton.elim x p]
  exact h

lemma nz : ∃ z : Z, z ≠ 0 := by
  have hc : LocallySmooth (nb V) (fun _ : U => d 0) := by
    intro x
    refine ⟨univ, isOpen_univ, mem_univ _, V, inferInstance, inferInstance,
      LinearMap.id, fun _ => d 0, ?_, contDiffOn_const, fun _ _ => rfl⟩
    intro t ht
    change NormBounded _
    simpa using ht
  refine ⟨⟨_, Submodule.subset_span hc⟩, ?_⟩
  intro e
  apply indep.ne_zero 0
  exact congrArg (V.subtype.comp val) e |>.trans (map_zero _)

abbrev zGroup {W : Type} [AddCommGroup W] [Module ℝ W] (B : VectorBornology W) : AddCommGroup ↥(VectorSmooth U B) := inferInstance
local instance : AddCommGroup Z := zGroup (nb V)
lemma bounds (C : VectorBornology Z) (hc : Complete C) (z : Z) (hz : z ≠ 0)
    (s : Set S) (hs : C.bounded ((fun f => ev f • z) '' s)) :
    ∃ r : ℝ, ∀ f ∈ s, ‖ev f‖ ≤ r := by
  obtain ⟨E, _, _, _, j, hj, _, t, ⟨r, hr⟩, ht⟩ := hc _ (C.union (C.singleton z) hs)
  obtain ⟨x, _, hx⟩ := ht (Or.inl (mem_singleton z))
  have nx : 0 < ‖x‖ := norm_pos_iff.mpr (by
    intro e
    exact hz (hx.symm.trans (by rw [e, map_zero])))
  refine ⟨r / ‖x‖, fun f hf => (le_div_iff₀ nx).mpr ?_⟩
  obtain ⟨y, hy, ey⟩ := ht (Or.inr ⟨f,hf,rfl⟩)
  rw [← norm_smul, show ev f • x = y from hj (by rw [map_smul, hx, ey])]
  exact hr y hy

lemma nonzero_i (C : VectorBornology Z)
    (i : S →ₗ[ℝ] V →ₗ[ℝ] Z)
    (hu : ∃! g : Z →ₗ[ℝ] Z, BoundedLinear C C g ∧ ∀ v w, g (i v w) = 0) :
    ∃ w, i one w ≠ 0 := by
  by_contra! h
  have e : (LinearMap.id : Z →ₗ[ℝ] Z) = 0 := by
    apply hu.unique
    · refine ⟨fun s hs => by simpa using hs, fun v w => ?_⟩
      rw [scalar v, map_smul, LinearMap.smul_apply, h, smul_zero, map_zero]
    · refine ⟨fun s _ => C.mono ?_ (C.singleton 0), fun _ _ => rfl⟩
      rintro _ ⟨x, _, rfl⟩
      rfl
  obtain ⟨z,hz⟩ := nz
  exact hz (DFunLike.congr_fun e z)

lemma impossible (A : VectorBornology S) (C : VectorBornology Z)
    (h : IsCompletedTensor A (nb V) C) : False := by
  obtain ⟨hc, i, hi, hu⟩ := h
  obtain ⟨w, hw⟩ := nonzero_i C i (hu Z C hc 0 (by
    intro s t _ _
    apply C.mono _ (C.singleton 0)
    rintro _ ⟨x, _, y, _, rfl⟩
    rfl))
  have ha (s : Set S) (hs : A.bounded s) : ∃ r : ℝ, ∀ f ∈ s, ‖ev f‖ ≤ r := by
    apply bounds C hc _ hw
    apply C.mono _ (hi s {w} hs ((nb V).singleton w))
    rintro _ ⟨f,hf,rfl⟩
    refine ⟨f,hf,w,rfl,?_⟩
    simpa only [map_smul, LinearMap.smul_apply] using congrArg (fun u => i u w) (scalar f)
  let b := ev.smulRight V.subtype
  have hb : BoundedBilinear A (nb V) (nb Y) b := by
    intro s t hs ht
    obtain ⟨r, hr⟩ := ha s hs
    obtain ⟨q, hq⟩ := ht
    refine ⟨r * max q 0, ?_⟩
    rintro _ ⟨f,hf,x,hx,rfl⟩
    change ‖ev f • x.val‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul (hr f hf) (le_max_of_le_left (hq x hx)) (norm_nonneg _)
      ((norm_nonneg _).trans (hr f hf))
  obtain ⟨g, ⟨_,hg⟩, _⟩ := hu Y (nb Y)
    (fun _ hs => ⟨Y, inferInstance, inferInstance, inferInstance, present hs⟩) b hb
  have hd : (nb V).bounded (range d) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact dn n
  obtain ⟨E, _, _, _, j, hj, _, t, _, ht⟩ := hc _ (hi _ _ (A.singleton one) hd)
  have he (n : ℕ) : ∃ x : E, j x = i one (d n) := by
    obtain ⟨x,_,e⟩ := ht ⟨one,rfl,d n,mem_range_self n,rfl⟩
    exact ⟨x,e⟩
  choose x hx using he
  have := small (val.comp j) (inj.comp hj)
  have li : LinearIndependent ℝ x := by
    apply LinearIndependent.of_comp (g.comp j)
    have eq : (g.comp j) ∘ x = fun n => (d n).val := by
      funext n
      simp only [Function.comp_apply, LinearMap.comp_apply, hx, hg]
      change (1 : ℝ) • (d n).val = _
      rw [one_smul]
    rw [eq]
    exact indep
  have := li.finite
  exact _root_.not_finite ℕ

end
end OMA.Aux_mo_301748

open OMA.Aux_mo_301748

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301748.main) := by
  intro h
  obtain ⟨A,C,hc⟩ := h 0 U isOpen_univ V (nb V)
    (fun _ hs => ⟨V, inferInstance, inferInstance, present hs⟩)
  exact impossible A C hc
