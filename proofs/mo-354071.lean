import OMAStatements.S_mo_354071
import Mathlib
noncomputable section
open scoped Manifold ContDiff
open OMA.S_mo_354071 Set
namespace Counter
variable (p : ℕ) [Fact p.Prime]
abbrev D := Equiv.Perm (Fin 3)
local instance : TopologicalSpace D := ⊥
local instance : DiscreteTopology D := ⟨rfl⟩
abbrev G := Multiplicative ℤ_[p] × D
private def coord (x : G p) : ℚ_[p] := x.1.toAdd
private def clip (z : ℚ_[p]) : ℤ_[p] := if h : ‖z‖ ≤ 1 then ⟨z,h⟩ else 0
private lemma clip_eq (z : ℚ_[p]) (h : ‖z‖ ≤ 1) : clip p z = ⟨z,h⟩ := dif_pos h
private lemma opn : IsOpen {z : ℚ_[p] | ‖z‖ ≤ 1} := by
  simpa [Metric.closedBall, dist_zero_right] using (IsUltrametricDist.isOpen_closedBall (x := (0 : ℚ_[p])) (r := (1 : ℝ)) (by norm_num))
private def ch (d : D) : OpenPartialHomeomorph (G p) ℚ_[p] where
  toFun := coord p
  invFun := fun z => (Multiplicative.ofAdd (clip p z),d)
  source := {x | x.2 = d}
  target := {z | ‖z‖ ≤ 1}
  map_source' := fun x _ => x.1.toAdd.property
  map_target' := fun _ _ => rfl
  left_inv' := by
    rintro ⟨x,y⟩ hy
    change y = d at hy
    subst y
    apply Prod.ext
    · change Multiplicative.ofAdd (clip p (x.toAdd : ℚ_[p])) = x
      rw [clip_eq p _ x.toAdd.property]; rfl
    · rfl
  right_inv' := by
    intro z hz
    change coord p (Multiplicative.ofAdd (clip p z),d) = z
    rw [clip_eq p _ hz]; rfl
  open_source := (isOpen_discrete ({d} : Set D)).preimage continuous_snd
  open_target := opn p
  continuousOn_toFun := continuous_subtype_val.comp continuous_fst |>.continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_restrict]
    apply Continuous.prodMk _ continuous_const
    change Continuous (fun z : {z : ℚ_[p] | ‖z‖ ≤ 1} => clip p z.val)
    have he : (fun z : {z : ℚ_[p] | ‖z‖ ≤ 1} => clip p z.val) = (fun z => (⟨z.val,z.property⟩ : ℤ_[p])) := funext fun z => clip_eq p _ z.property
    rw [he]
    exact continuous_id
local instance : ChartedSpace ℚ_[p] (G p) where
  atlas := range (ch p)
  chartAt x := ch p x.2
  mem_chart_source _ := rfl
  chart_mem_atlas x := ⟨x.2,rfl⟩
private lemma transreg (d e : D) : (ch p d).symm.trans (ch p e) ∈ contDiffGroupoid ω 𝓘(ℚ_[p], ℚ_[p]) := by
  constructor <;> apply contDiffOn_id.congr <;> intro x hx <;> exact (ch p _).right_inv hx.1.1
local instance : IsManifold 𝓘(ℚ_[p], ℚ_[p]) ω (G p) where
  compatible := by rintro _ _ ⟨d,rfl⟩ ⟨e,rfl⟩; exact transreg p d e
local instance : IsTopologicalGroup D := { continuous_mul := continuous_of_discreteTopology, continuous_inv := continuous_of_discreteTopology }
local instance : LieGroup 𝓘(ℚ_[p], ℚ_[p]) ω (G p) where
  contMDiff_mul := by
    apply contMDiff_iff.mpr; refine ⟨continuous_mul,fun x y => ?_⟩
    apply (contDiff_fst.add contDiff_snd).contDiffOn.congr
    intro z hz
    change coord p ((ch p x.1.2).symm z.1) + coord p ((ch p x.2.2).symm z.2) = _
    exact congrArg₂ (· + ·) ((ch p x.1.2).right_inv hz.1.2.1) ((ch p x.2.2).right_inv hz.1.2.2)
  contMDiff_inv := by
    apply contMDiff_iff.mpr; refine ⟨continuous_inv,fun x y => ?_⟩
    apply contDiff_id.neg.contDiffOn.congr
    intro z hz
    change -coord p ((ch p x.2).symm z) = -z
    exact congrArg Neg.neg ((ch p x.2).right_inv hz.1.2)
private lemma failOne : ¬ EmbeddingClaim ℚ_[p] 1 := by
  intro h
  have hh := h ℚ_[p] (by simp) (G p)
  have nc : ¬ ∀ a b : D, a*b=b*a := by decide
  apply nc
  intro a b
  rcases hh with ⟨f,hf,_⟩ | ⟨f,hf⟩
  · have e := hf.injective (show f ((1,a) * (1,b)) = f ((1,b) * (1,a)) by rw [map_mul,map_mul,mul_comm])
    exact congrArg Prod.snd e
  · have e := hf.injective (show f ((1,a) * (1,b)) = f ((1,b) * (1,a)) by
      rw [map_mul,map_mul]; apply Units.ext; ext i j; simp [Matrix.mul_apply, Finset.univ_unique, Subsingleton.elim i 0, Subsingleton.elim j 0, mul_comm])
    exact congrArg Prod.snd e
end Counter

theorem OMA.solution : type_of% @OMA.S_mo_354071.main := by
  refine ⟨?_,Counter.failOne⟩
  intro h
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact Counter.failOne 2 (h ℚ_[2] 1)
