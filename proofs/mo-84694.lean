import OMAStatements.S_mo_84694
import Mathlib

/-!
The relations force the second generator to vanish. Two circle maps are
based homotopic precisely when their ratio has a continuous based argument.
Lifting along the real line splits off an integral winding number.
-/

open OMA.S_mo_84694 Real in
theorem OMA.solution : type_of% @OMA.S_mo_84694.main := by
  intro q hq hq'
  have collapse (B : Type) [NormedCommRing B] [StarRing B] [CStarRing B] [NormedAlgebra ℂ B]
      [StarModule ℂ B] [CompleteSpace B] (a b : B) (h : OqSU2Rel q a b) :
      b = 0 ∧ star a * a = 1 := by
    obtain ⟨e,f,g,_⟩ := h
    rw [mul_comm a, g] at f
    have hn : (q : ℂ)^2 - 1 ≠ 0 := sub_ne_zero.mpr (by
      exact_mod_cast (show q^2 ≠ 1 by nlinarith))
    have hz : ((q : ℂ)^2 - 1) • (star b * b) = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact add_left_cancel (f.trans e.symm)
    have hb := (CStarRing.star_mul_self_eq_zero_iff b).mp ((smul_eq_zero.mp hz).resolve_left hn)
    exact ⟨hb, by simpa [hb] using e⟩
  refine ⟨collapse, ?_⟩
  have circ {X : Type} [TopologicalSpace X] [CompactSpace X] (a b : C(X, ℂ))
      (h : OqSU2Rel q a b) : ∀ x, a x ∈ Metric.sphere (0 : ℂ) 1 := by
    intro x
    have he := DFunLike.congr_fun (collapse _ a b h).2 x
    change star (a x) * a x = 1 at he
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at he
    have hn : ‖a x‖ ^ 2 = 1 := by exact_mod_cast he
    rw [Metric.mem_sphere, dist_zero_right]
    nlinarith [norm_nonneg (a x)]
  let F (x : BasedLoop q) : C(Circle,Circle) :=
    ⟨fun z => ⟨x.val.1 z, circ _ _ x.property.1 z⟩, x.val.1.continuous.subtype_mk _⟩
  have base (x : BasedLoop q) : F x 1 = 1 := Subtype.ext x.property.2.1
  have vanish (x : BasedLoop q) (z : Circle) : x.val.2 z = 0 :=
    DFunLike.congr_fun (collapse _ _ _ x.property.1).1 z
  have cov := Circle.isCoveringMap_exp
  have char (x y : BasedLoop q) : BasedHomotopic q x y ↔
      ∃ f : C(Circle,ℝ), f 1 = 0 ∧ ∀ z, Circle.exp (f z) * F x z = F y z := by
    constructor
    · rintro ⟨⟨a,b⟩,h,hb,h0,h1⟩
      let G : C(unitInterval × Circle,Circle) :=
        ⟨fun p => ⟨a p,circ a b h p⟩, a.continuous.subtype_mk _⟩
      let H : C(unitInterval × Circle,Circle) :=
        ⟨fun p => G p / F x p.2, by fun_prop⟩
      have zero (z : Circle) : H (0,z) = Circle.exp ((0 : C(Circle,ℝ)) z) := by
        change G (0,z) / F x z = Circle.exp 0
        rw [show G (0,z) = F x z from Subtype.ext (h0 z).1, div_self', Circle.exp_zero]
      let L := cov.liftHomotopy H 0 zero
      have lift (z : Circle) : Circle.exp (L (1,z)) = F y z / F x z := by
        have hh := congrFun (cov.liftHomotopy_lifts H 0 zero) (1,z)
        change Circle.exp (L (1,z)) = G (1,z) / F x z at hh
        rwa [show G (1,z) = F y z from Subtype.ext (h1 z).1] at hh
      refine ⟨⟨fun z => L (1,z) - L (1,1), by fun_prop⟩, sub_self _, fun z => ?_⟩
      change Circle.exp (L (1,z) - L (1,1)) * F x z = _
      rw [Circle.exp_sub,lift,lift,base,base,div_one,div_one,div_mul_cancel]
    · rintro ⟨f,hf,he⟩
      let G : C(unitInterval × Circle,Circle) :=
        ⟨fun p => Circle.exp (p.1.val * f p.2) * F x p.2, by fun_prop⟩
      let a : C(unitInterval × Circle,ℂ) := ⟨fun p => (G p : ℂ), by fun_prop⟩
      have ha : star a * a = 1 := by
        ext p
        change star (G p : ℂ) * (G p : ℂ) = 1
        rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Circle.norm_coe]
        norm_num
      refine ⟨(a,0), by
        have hz (c : ℂ) : c • (0 : C(unitInterval × Circle,ℂ)) = 0 := by
          ext p
          change c * (0 : ℂ) = 0
          exact mul_zero c
        simp [OqSU2Rel,ha,mul_comm a (star a),hz], ?_, ?_, ?_⟩
      · intro t
        exact ⟨congrArg (fun z : Circle => (z : ℂ))
          (show G (t,1) = 1 by simp [G,hf,base]), rfl⟩
      · intro z
        exact ⟨congrArg (fun w : Circle => (w : ℂ))
          (show G (0,z) = F x z by simp [G]), (vanish x z).symm⟩
      · intro z
        exact ⟨congrArg (fun w : Circle => (w : ℂ))
          (show G (1,z) = F y z by simpa [G] using he z), (vanish y z).symm⟩
  refine ⟨⟨?_,?_,?_⟩, ?_, ?_⟩
  · intro x
    exact (char x x).mpr ⟨0,rfl,by simp⟩
  · intro x y h
    obtain ⟨f,hf,e⟩ := (char x y).mp h
    refine (char y x).mpr ⟨-f,by simp [hf],fun z => ?_⟩
    rw [← e z]
    simp
  · intro x y z h i
    obtain ⟨f,hf,e⟩ := (char x y).mp h
    obtain ⟨g,hg,j⟩ := (char y z).mp i
    refine (char x z).mpr ⟨g+f,by simp [hf,hg],fun w => ?_⟩
    change Circle.exp (g w + f w) * F x w = _
    rw [Circle.exp_add,mul_assoc,e,j]
  · intro n m h
    obtain ⟨f,hf,e⟩ := (char _ _).mp h
    have hh : (fun t : ℝ => f (Circle.exp t) + n * t) = fun t : ℝ => (m : ℝ) * t := by
      refine cov.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ (0 : ℝ) (by simp [hf])
      funext t
      simp only [Function.comp_apply,Circle.exp_add,Circle.exp_intCast_mul]
      exact e (Circle.exp t)
    have h' := congrFun hh (2 * π)
    simp only [Circle.exp_two_pi,hf,zero_add] at h'
    exact_mod_cast mul_right_cancel₀ (by positivity : 2 * π ≠ 0) h'
  · intro x
    obtain ⟨L,⟨h0,hL⟩,_⟩ := cov.existsUnique_continuousMap_lifts ((F x).comp Circle.exp)
      0 0 (by simp [base])
    have lift (t : ℝ) : Circle.exp (L t) = F x (Circle.exp t) := congrFun hL t
    obtain ⟨n,hn⟩ := Circle.exp_eq_one.mp (show Circle.exp (L (2*π)) = 1 by
      rw [lift,Circle.exp_two_pi,base])
    have shift : (fun t : ℝ => L (t+2*π)) = fun t : ℝ => L t + L (2*π) := by
      refine cov.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ (0 : ℝ) (by simp [h0])
      funext t
      simp only [Function.comp_apply,Circle.exp_add,lift,Circle.exp_two_pi,base,mul_one]
    let g (t : ℝ) := n * t - L t
    have per : Function.Periodic g (2*π) := by
      intro t
      unfold g
      rw [congrFun shift t, hn]
      ring
    let f (z : Circle) := g (Complex.arg z)
    have desc (t : ℝ) : f (Circle.exp t) = g t := by
      obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp (Circle.exp_arg (Circle.exp t))
      unfold f
      rw [hm, ← zsmul_eq_mul]
      exact per.zsmul m t
    have cf : Continuous f := by
      rw [(cov.isQuotientMap Circle.exp_surjective).continuous_iff, show f ∘ Circle.exp = g from funext desc]
      unfold g
      fun_prop
    refine ⟨n,(char _ _).mpr ⟨⟨f,cf⟩, ?_, ?_⟩⟩
    · change f 1 = 0
      rw [← Circle.exp_zero,desc]
      simp [g,h0]
    · intro z
      obtain ⟨t,rfl⟩ := Circle.exp_surjective z
      change Circle.exp (f (Circle.exp t)) * F x (Circle.exp t) = Circle.exp t ^ n
      rw [desc]
      unfold g
      rw [Circle.exp_sub,Circle.exp_intCast_mul,lift,div_mul_cancel]
