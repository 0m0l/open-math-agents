import OMAStatements.S_mo_458407
import Mathlib
open OMA.S_mo_458407 CliffordAlgebra
open scoped Pointwise
noncomputable section
namespace OMA_Helpers
abbrev V := Fin 3 → ℝ
abbrev Q := euclideanForm 3
abbrev C := CliffordAlgebra Q
abbrev G := (spinGroup Q).units
def e (i : Fin 3) : V := Pi.single i 1
def E (i : Fin 3) : C := ι Q (e i)
lemma qv (v : V) : Q v = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by
  simp [Q, euclideanForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_succ, add_assoc]
lemma qe (i : Fin 3) : Q (e i) = 1 := by
  fin_cases i <;> simp [qv, e]
lemma es (i : Fin 3) : E i * E i = 1 := by
  rw [E, ι_sq_scalar, qe, map_one]
lemma sw (i j : Fin 3) (h : i ≠ j) : E i * E j = -(E j * E i) := by
  apply eq_neg_of_add_eq_zero_left
  unfold E
  rw [ι_mul_ι_add_swap]
  fin_cases i <;> fin_cases j <;> simp_all [QuadraticMap.polar, qv, e]
lemma expandV (v : V) : ι Q v = v 0 • E 0 + v 1 • E 1 + v 2 • E 2 := by
  unfold E
  rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  funext i
  fin_cases i <;> simp [e]
def vol := E 0 * (E 1 * E 2)
def P : Submodule ℝ C := LinearMap.range (ι Q) ⊔ Submodule.span ℝ {vol}
lemma vp (v : V) : ι Q v ∈ P :=
  (show LinearMap.range (ι Q) ≤ P from le_sup_left) (LinearMap.mem_range_self _ v)
lemma ep (i : Fin 3) : E i ∈ P := vp _
lemma wp : E 0 * (E 1 * E 2) ∈ P :=
  (show Submodule.span ℝ {vol} ≤ P from le_sup_right) (Submodule.subset_span (by simp [vol]))
lemma es' (i : Fin 3) (x : C) : E i * (E i * x) = x := by rw [← mul_assoc, es, one_mul]
lemma sw' (i j : Fin 3) (h : i ≠ j) (x : C) : E i * (E j * x) = -(E j * (E i * x)) := by
  rw [← mul_assoc, sw i j h, neg_mul, mul_assoc]
lemma triple (a b c : V) : ι Q a * ι Q b * ι Q c ∈ P := by
  simp only [expandV, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
  simp only [es', es, sw' 2 1 (by decide), sw' 2 0 (by decide), sw' 1 0 (by decide),
    sw 2 1 (by decide), sw 2 0 (by decide), sw 1 0 (by decide), mul_neg, neg_neg, mul_one]
  repeat' first | apply P.add_mem | apply P.smul_mem | apply P.neg_mem | exact ep _ | exact wp
lemma oddP (x : C) (hx : x ∈ evenOdd Q 1) : x ∈ P := by
  induction x, hx using odd_induction Q with
  | ι v => exact vp v
  | add x y _ _ hx hy => exact P.add_mem hx hy
  | ι_mul_ι_mul a b x _ hx =>
    obtain ⟨_, ⟨c, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [mul_add, mul_smul_comm]
    refine P.add_mem (triple a b c) (P.smul_mem s ?_)
    rw [mul_assoc, expandV b, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
    simp only [vol, es', es, sw' 2 1 (by decide), sw' 2 0 (by decide), sw' 1 0 (by decide),
      mul_neg, neg_neg, mul_one, mul_add, mul_smul_comm]
    repeat' first | apply P.add_mem | apply P.smul_mem | apply P.neg_mem |
      rw [← mul_assoc]; exact triple _ _ _
lemma splitV (x : C) (hx : x ∈ evenOdd Q 0) (i : Fin 3) :
    ∃ (v : V) (s : ℝ), E i * x = ι Q v + s • vol := by
  have h : E i * x ∈ evenOdd Q 1 := by
    simpa [E] using SetLike.mul_mem_graded (ι_mem_evenOdd_one Q (e i)) hx
  obtain ⟨_, ⟨v, rfl⟩, z, hz, he⟩ := Submodule.mem_sup.mp (oddP _ h)
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨v, s, he.symm⟩
lemma pos (v : V) (hv : v ≠ 0) : 0 < Q v := by
  rw [qv]
  by_contra! h
  apply hv
  funext i
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
lemma factor (x : C) (hx : x ∈ spinGroup Q) :
    ∃ a b : V, Q a = 1 ∧ Q b = 1 ∧ ι Q a * ι Q b = x := by
  obtain ⟨hp, he⟩ := spinGroup.mem_iff.mp hx
  obtain ⟨u,s,hu⟩ := splitV x he 0
  obtain ⟨v,t,hv⟩ := splitV x he 1
  obtain ⟨a,b,ha,hab⟩ : ∃ a b : V, Q a = 1 ∧ ι Q a * x = ι Q b := by
    by_cases h : s = 0
    · exact ⟨e 0,u,qe _, by simpa [h,E] using hu⟩
    let w := t • e 0 - s • e 1
    have hw : w ≠ 0 := by
      intro hw
      have := congrFun hw 1
      simp [w,e,h] at this
    have hw' : ι Q w * x = ι Q (t • u - s • v) := by
      unfold E at hu hv
      simp only [w,map_sub,map_smul,sub_mul,smul_mul_assoc,hu,hv,smul_add,smul_smul]
      rw [mul_comm t s]
      abel
    let r := (Real.sqrt (Q w))⁻¹
    refine ⟨r • w,r • (t • u - s • v),?_,by rw [map_smul,smul_mul_assoc,hw',map_smul]⟩
    rw [QuadraticMap.map_smul, smul_eq_mul]
    have hq := pos w hw
    simp [r, ← sq, Real.sq_sqrt hq.le, hq.ne']
  have hs : ι Q a * ι Q a = 1 := by rw [ι_sq_scalar,ha,map_one]
  refine ⟨a,b,ha,?_,by rw [← hab,← mul_assoc,hs,one_mul]⟩
  have hxx : x * star x = 1 := (pinGroup.mem_iff.mp hp).2.2
  apply FaithfulSMul.algebraMap_injective ℝ C
  rw [map_one, ← ι_sq_scalar]
  have hb : star (ι Q b) = -ι Q b := star_ι _
  rw [← hab, star_mul, star_ι, mul_neg, neg_inj] at hb
  rw [← hab]
  nth_rw 2 [← hb]
  rw [mul_assoc, ← mul_assoc x, hxx, one_mul, hs]
def unitV (v : V) (h : Q v = 1) : Cˣ :=
  ⟨ι Q v, ι Q v, by rw [ι_sq_scalar,h,map_one], by rw [ι_sq_scalar,h,map_one]⟩
lemma prodmem (a b : V) (ha : Q a = 1) (hb : Q b = 1) :
    ι Q a * ι Q b ∈ spinGroup Q := by
  refine spinGroup.mem_iff.mpr ⟨pinGroup.mem_iff.mpr ⟨?_,?_⟩,ι_mul_ι_mem_evenOdd_zero Q a b⟩
  · exact ⟨unitV a ha * unitV b hb, (lipschitzGroup Q).mul_mem
      (Subgroup.subset_closure (show unitV a ha ∈ ((↑) ⁻¹' Set.range (ι Q) : Set Cˣ) from ⟨a,rfl⟩))
      (Subgroup.subset_closure (show unitV b hb ∈ ((↑) ⁻¹' Set.range (ι Q) : Set Cˣ) from ⟨b,rfl⟩)), rfl⟩
  · constructor <;> simp only [star_mul,star_ι,neg_mul_neg] <;>
      (first | rw [mul_assoc, ← mul_assoc (ι Q a) (ι Q a),ι_sq_scalar,ha,map_one,one_mul,ι_sq_scalar,hb,map_one] | rw [mul_assoc, ← mul_assoc (ι Q b) (ι Q b),ι_sq_scalar,hb,map_one,one_mul,ι_sq_scalar,ha,map_one]) 
def g (a b : V) (ha : Q a = 1) (hb : Q b = 1) : G :=
  ⟨unitV a ha * unitV b hb, prodmem a b ha hb, prodmem b a hb ha⟩
lemma unip (x : G) (hx : IsNilpotent (x.val.val - 1)) : x = 1 := by
  obtain ⟨a,b,ha,hb,hx'⟩ := factor x.val.val x.property.1
  by_cases h : a = b
  · subst b
    apply Subtype.ext
    apply Units.ext
    rw [← hx', ι_sq_scalar,ha,map_one]
    rfl
  exfalso
  apply hx.not_isUnit
  have hp := pos (b - a) (sub_ne_zero.mpr (Ne.symm h))
  have hi : IsUnit (ι Q (b - a)) := by
    have hu : IsUnit (ι Q (b - a) * ι Q (b - a)) := by
      rw [ι_sq_scalar]
      exact (isUnit_iff_ne_zero.mpr hp.ne').map _
    exact (Commute.refl _).isUnit_mul_iff.mp hu |>.1
  convert (unitV a ha).isUnit.mul hi using 1
  change _ = ι Q a * _
  rw [map_sub,mul_sub,ι_sq_scalar,ha,map_one,hx']
def sphereV := {a : V | Q a = 1}
lemma cpt : IsCompact sphereV := by
  have hc : Continuous (fun v : V => Q v) := by simp only [qv]; fun_prop
  refine (isCompact_Icc (a := fun _ : Fin 3 => (-1:ℝ)) (b := fun _ => 1)).of_isClosed_subset
    (isClosed_eq hc continuous_const) ?_
  intro v hv
  change Q v = 1 at hv
  rw [qv] at hv
  constructor <;> intro i <;> fin_cases i <;> simp <;>
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
abbrev valG (x : G) : C := x.val.val
section
local instance tc : TopologicalSpace C := moduleTopology ℝ C
local instance tg : TopologicalSpace G := TopologicalSpace.induced valG tc
local instance im : IsModuleTopology ℝ C := ⟨rfl⟩
local instance ca : ContinuousAdd C := IsModuleTopology.toContinuousAdd ℝ C
local instance cs : ContinuousSMul ℝ C := IsModuleTopology.toContinuousSMul ℝ C
lemma compactG : CompactSpace G := by
  constructor
  have hi : Topology.IsInducing valG := ⟨rfl⟩
  rw [hi.isCompact_iff]
  let f : V × V → C := fun p => ι Q p.1 * ι Q p.2
  have hf : Continuous f := by
    unfold f
    simp only [expandV,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
    fun_prop
  have heq : valG '' Set.univ = f '' (sphereV ×ˢ sphereV) := by
    ext x
    constructor
    · rintro ⟨y,_,rfl⟩
      obtain ⟨a,b,ha,hb,h⟩ := factor _ y.property.1
      exact ⟨(a,b),⟨ha,hb⟩,h⟩
    · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
      exact ⟨g a b ha hb,Set.mem_univ _,rfl⟩
  rw [heq]
  exact (cpt.prod cpt).image hf
lemma closedG : IsClosed ((⊥ : Subgroup G) : Set G) := by
  have he : ((⊥ : Subgroup G) : Set G) =
      ⋂ l : Module.Dual ℝ C, {x : G | l (valG x) = l 1} := by
    ext x
    simp only [SetLike.mem_coe, Subgroup.mem_bot, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro rfl l; rfl
    intro h
    apply Subtype.ext
    apply Units.ext
    change valG x = 1
    by_contra hn
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero ℝ (sub_ne_zero.mpr hn)
    exact hl (by rw [map_sub,h,sub_self])
  rw [he]
  exact isClosed_iInter fun l => isClosed_eq
    ((IsModuleTopology.continuous_of_linearMap l).comp
      (show Continuous valG from continuous_induced_dom)) continuous_const
lemma fails : ¬ orbitClosureProperty (spinGroup Q) := by
  intro h
  let B : Subgroup G := ⊥
  have : CompactSpace G := compactG
  have hc : CompactSpace (G ⧸ B) :=
    QuotientGroup.mk_surjective.compactSpace continuous_quot_mk
  have hm : Maximal (abelianUnipotent (spinGroup Q)) B := by
    constructor
    · constructor
      · intro x hx
        rw [show x = 1 from Subgroup.mem_bot.mp hx]
        change IsNilpotent ((1 : C) - 1)
        simp
      · intro x hx y _
        rw [show x = 1 from Subgroup.mem_bot.mp hx]
        exact Commute.one_left _
    · intro U hU _
      exact fun x hx => Subgroup.mem_bot.mpr (unip x (hU.1 x hx))
  have he : closure ((B : Set G) * (B : Set G)) = (B : Set G) * (B : Set G) := by
    have hh : (B : Set G) * (B : Set G) = (B : Set G) := by
      change ({1} : Set G) * {1} = {1}
      simp
    rw [hh]
    exact closedG.closure_eq
  have ht : B = ⊤ := h B B B inferInstance hc hm closedG he
  let y := g (e 0) (-e 0) (qe _) (by rw [QuadraticMap.map_neg,qe])
  have hy : y ∈ B := ht.symm ▸ (Subgroup.mem_top y)
  have hy' := congrArg valG (Subgroup.mem_bot.mp hy)
  change ι Q (e 0) * ι Q (-e 0) = 1 at hy'
  rw [map_neg,mul_neg,ι_sq_scalar,qe,map_one] at hy'
  have hn : algebraMap ℝ C (-1) = algebraMap ℝ C 1 := by rw [map_neg,map_one,hy']
  exact (by norm_num : (-1:ℝ) ≠ 1) (FaithfulSMul.algebraMap_injective ℝ C hn)
end
end OMA_Helpers
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458407.main) := by
  intro h
  exact OMA_Helpers.fails ((h 3).2.2 le_rfl)
