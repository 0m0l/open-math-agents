import OMAStatements.S_mo_151774

namespace ThreeReflections

open OMA.S_mo_151774

universe u v

abbrev Two := Multiplicative (ZMod 2)
abbrev Three := Multiplicative (ZMod 3)
abbrev Words := FreeGroup Bool

def flipLetters : Words →* Words :=
  FreeGroup.lift fun i => (FreeGroup.of i)⁻¹

theorem flip_twice (x : Words) : flipLetters (flipLetters x) = x := by
  have h : flipLetters.comp flipLetters = MonoidHom.id Words := by
    ext i
    simp [flipLetters]
  exact DFunLike.congr_fun h x

def reflection : MulAut Words where
  toFun := flipLetters
  invFun := flipLetters
  left_inv := flip_twice
  right_inv := flip_twice
  map_mul' := map_mul flipLetters

def action {D : Type} [Group D] (f : MulAut D) (hf : ∀ x, f (f x) = x) :
    Two →* MulAut D where
  toFun t := if t = 1 then 1 else f
  map_one' := if_pos rfl
  map_mul' a b := by
    have h : f * f = 1 := DFunLike.ext _ _ fun x => hf x
    have hh : ∀ a b : Two, a ≠ 1 → b ≠ 1 → a * b = 1 := by decide
    by_cases ha : a = 1
    · simp [ha]
    by_cases hb : b = 1
    · simp [hb]
    simp [ha, hb, hh a b ha hb, h]

abbrev Reflections := SemidirectProduct Words Two (action reflection flip_twice)
abbrev Base := Reflections × Multiplicative ℤ

def sign : Base →* Two :=
  SemidirectProduct.rightHom.comp (MonoidHom.fst Reflections (Multiplicative ℤ))

def onThree : Two →* MulAut Three :=
  action (MulEquiv.inv Three) inv_inv

abbrev Extension := SemidirectProduct Three Base (onThree.comp sign)

theorem base_countable : Countable Base := by
  have : Countable Words :=
    Function.Surjective.countable (f := @FreeGroup.mk Bool) (by rintro ⟨l⟩; exact ⟨l, rfl⟩)
  have : Countable Reflections :=
    Countable.of_equiv (Words × Two) SemidirectProduct.equivProd.symm
  have : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  infer_instance

theorem extension_countable : Countable Extension := by
  have := base_countable
  exact Countable.of_equiv (Three × Base) SemidirectProduct.equivProd.symm

def projection : ULift.{u} Extension →* ULift.{v} Base :=
  MulEquiv.ulift.symm.toMonoidHom.comp
    (SemidirectProduct.rightHom.comp MulEquiv.ulift.toMonoidHom)

theorem onto : Function.Surjective projection.{u,v} :=
  fun y => ⟨⟨SemidirectProduct.inr y.down⟩, rfl⟩

def kerEquiv : (projection.{u,v}).ker ≃ Three where
  toFun x := x.val.down.left
  invFun a := ⟨⟨SemidirectProduct.inl a⟩, rfl⟩
  left_inv x := by
    have h : x.val.down.right = 1 := congrArg ULift.down
      (show projection.{u,v} x.val = 1 from x.property)
    exact Subtype.ext (ULift.ext _ _ (SemidirectProduct.ext rfl h.symm))
  right_inv _ := rfl

theorem reduction (hQ : HasStableRankOne (ULift.{v} Base))
    (hG : ¬ HasStableRankOne (ULift.{u} Extension)) :
    ¬ (type_of% @OMA.S_mo_151774.main.{u,v}) := by
  have := base_countable
  have := extension_countable
  exact fun h => hG (h _ _ projection.{u,v} onto (Finite.of_equiv Three kerEquiv.symm) hQ)


open scoped unitInterval

theorem endpoint_obstruction {A B : Type*} [Monoid A] [TopologicalSpace A]
    [Monoid B] [TopologicalSpace B] [LocallyPathConnectedSpace B]
    (ho : IsOpen {b : B | IsUnit b})
    (e : I → A →* B) (he : ∀ t, Continuous (e t))
    (ht : ∀ a, Continuous fun t => e t a) (x : A)
    (h₀ : IsUnit (e 0 x)) (h₁ : IsUnit (e 1 x))
    (hn : ¬ JoinedIn {b : B | IsUnit b} (e 0 x) (e 1 x)) :
    ¬ Dense {a : A | IsUnit a} := by
  intro hd
  obtain ⟨a, ha, ha₀, ha₁⟩ := hd.exists_mem_open
    (((ho.pathComponentIn (e 0 x)).preimage (he 0)).inter
      ((ho.pathComponentIn (e 1 x)).preimage (he 1)))
    ⟨x, mem_pathComponentIn_self h₀, mem_pathComponentIn_self h₁⟩
  have h : JoinedIn {b : B | IsUnit b} (e 0 a) (e 1 a) :=
    ⟨⟨⟨fun t => e t a, ht a⟩, rfl, rfl⟩, fun t => IsUnit.map (e t) ha⟩
  have hleft : JoinedIn {b : B | IsUnit b} (e 0 x) (e 0 a) := ha₀
  have hright : JoinedIn {b : B | IsUnit b} (e 1 x) (e 1 a) := ha₁
  exact hn (hleft.trans (h.trans hright.symm))

end ThreeReflections

namespace ThreeReflections

open Topology

theorem compress {A : Type*} [Ring A] {p a : A} (ha : p * a = a)
    (hu : IsUnit (1 + a)) : IsUnit (1 + a * p) := by
  have hzero : (1 - p) * a = 0 := by rw [sub_mul, one_mul, ha, sub_self]
  have hn : IsNilpotent (a * (1 - p)) := by
    refine ⟨2, ?_⟩
    rw [sq, ← mul_assoc, mul_assoc a (1 - p) a, hzero, mul_zero, zero_mul]
  have h := hn.isUnit_one_sub.mul hu
  rwa [sub_mul, one_mul, mul_add, mul_one, mul_assoc a (1 - p) a, hzero, mul_zero,
    add_zero, mul_sub, mul_one, ← sub_add, add_sub_cancel_right] at h

theorem corner_approximation {A : Type*} [NormedRing A] [HasSummableGeomSeries A]
    (hd : Dense {a : A | IsUnit a}) {p x : A} (hp : p * p = p)
    (hl : p * x = x) (hr : x * p = x) :
    x ∈ closure {a : A | p * a = a ∧ a * p = a ∧ IsUnit (1 + a)} := by
  let f : A → A := fun y => x * Ring.inverse (y - x) * p
  have hz : 1 + x - x = 1 := add_sub_cancel_right 1 x
  have hc : ContinuousAt f (1 + x) := by
    have hi : ContinuousAt Ring.inverse (1 + x - x) := by
      rw [hz]
      exact NormedRing.inverse_continuousAt (1 : Aˣ)
    exact (continuousAt_const.mul (hi.comp (f := fun y : A => y - x) (x := 1 + x)
      (continuousAt_id.sub continuousAt_const))).mul
      continuousAt_const
  have hf : f (1 + x) = x := by simp [f, hr]
  rw [mem_closure_iff_nhds]
  intro s hs
  have hs' : f ⁻¹' s ∈ 𝓝 (1 + x) := hc.preimage_mem_nhds (by rw [hf]; exact hs)
  have hG : {y : A | IsUnit (y - x)} ∈ 𝓝 (1 + x) :=
    (Units.isOpen.preimage (continuous_id.sub continuous_const)).mem_nhds
      (show IsUnit (1 + x - x) by rw [hz]; exact isUnit_one)
  obtain ⟨y, hu, hy, hy'⟩ := hd.inter_nhds_nonempty (Filter.inter_mem hs' hG)
  change IsUnit (y - x) at hy'
  change IsUnit y at hu
  have hi := hy'.ringInverse
  refine ⟨f y, hy, ?_, ?_, ?_⟩
  · dsimp [f]
    rw [← mul_assoc, ← mul_assoc, hl]
  · dsimp [f]
    rw [mul_assoc, hp]
  · change IsUnit (1 + x * Ring.inverse (y - x) * p)
    refine compress ?_ ?_
    · rw [← mul_assoc, hl]
    rw [← Ring.mul_inverse_cancel (y - x) hy', ← add_mul, sub_add_cancel]
    exact hu.mul hi

open scoped unitInterval

theorem corner_path_obstruction {A B : Type*} [NormedRing A] [HasSummableGeomSeries A]
    [Monoid B] [TopologicalSpace B] [LocallyPathConnectedSpace B]
    {p x : A} (hp : p * p = p) (hl : p * x = x) (hr : x * p = x)
    (ho : IsOpen {b : B | IsUnit b})
    (e : I → A → B) (he : ∀ t, Continuous (e t))
    (ht : ∀ a, Continuous fun t => e t a)
    (hu : ∀ t a, p * a = a → a * p = a → IsUnit (1 + a) → IsUnit (e t a))
    (h₀ : IsUnit (e 0 x)) (h₁ : IsUnit (e 1 x))
    (hn : ¬ JoinedIn {b : B | IsUnit b} (e 0 x) (e 1 x)) :
    ¬ Dense {a : A | IsUnit a} := by
  intro hd
  have h := corner_approximation hd hp hl hr
  have hU := ((ho.pathComponentIn (e 0 x)).preimage (he 0)).inter
    ((ho.pathComponentIn (e 1 x)).preimage (he 1))
  obtain ⟨a, ⟨ha₀, ha₁⟩, ha, hb, hc⟩ := mem_closure_iff_nhds.mp h _
    (hU.mem_nhds ⟨mem_pathComponentIn_self h₀, mem_pathComponentIn_self h₁⟩)
  have hm : JoinedIn {b : B | IsUnit b} (e 0 a) (e 1 a) :=
    ⟨⟨⟨fun t => e t a, ht a⟩, rfl, rfl⟩, fun t => hu t a ha hb hc⟩
  have hleft : JoinedIn {b : B | IsUnit b} (e 0 x) (e 0 a) := ha₀
  have hright : JoinedIn {b : B | IsUnit b} (e 1 x) (e 1 a) := ha₁
  exact hn (hleft.trans (hm.trans hright.symm))

end ThreeReflections

/-! Left translations and the coefficient trace for the reduced algebra of MO 151774. -/

namespace ThreeReflections
open OMA.S_mo_151774
open scoped ENNReal
noncomputable section

variable {G : Type*} [Group G]

abbrev Op (G : Type*) := Hilbert G →L[ℂ] Hilbert G
abbrev Red (G : Type*) [Group G] := ↥(reducedGroupAlgebra G)

theorem two_pos_real : 0 < (2 : ℝ≥0∞).toReal := by norm_num

def permute (e : G ≃ G) : Op G :=
  LinearMap.mkContinuous
    (show Hilbert G →ₗ[ℂ] Hilbert G from
      { toFun := fun f => ⟨fun x => f (e x), memℓp_gen
          (e.summable_iff.mpr ((lp.memℓp f).summable two_pos_real))⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }) 1 (by
    intro f
    rw [one_mul, lp.norm_eq_tsum_rpow two_pos_real, lp.norm_eq_tsum_rpow two_pos_real f]
    exact le_of_eq (congrArg (fun t : ℝ => t ^ (1 / (2 : ℝ≥0∞).toReal))
      (e.tsum_eq (fun x => ‖f x‖ ^ (2 : ℝ≥0∞).toReal))))

omit [Group G] in
theorem permute_apply (e : G ≃ G) (f : Hilbert G) (x : G) : permute e f x = f (e x) := rfl

def shift : G →* Op G where
  toFun g := permute (Equiv.mulLeft g⁻¹)
  map_one' := by
    refine ContinuousLinearMap.ext fun f => lp.ext (funext fun x => ?_)
    change f ((1 : G)⁻¹ * x) = f x
    simp
  map_mul' g h := by
    refine ContinuousLinearMap.ext fun f => lp.ext (funext fun x => ?_)
    change f ((g * h)⁻¹ * x) = f (h⁻¹ * (g⁻¹ * x))
    rw [mul_inv_rev, mul_assoc]

theorem shift_apply (g : G) (f : Hilbert G) (x : G) : shift g f x = f (g⁻¹ * x) := rfl

theorem red_eq (G : Type*) [Group G] :
    (reducedGroupAlgebra G : Set (Op G)) =
      closure (Submodule.span ℂ (Set.range (shift (G := G))) : Set (Op G)) := by
  have hs : {T : Op G | ∃ g : G, ∀ (f : Hilbert G) (x : G), (T f) x = f (g⁻¹ * x)} =
      Set.range (shift (G := G)) := by
    ext T
    exact ⟨fun ⟨g, h⟩ => ⟨g, ContinuousLinearMap.ext fun f => lp.ext (funext (h f)).symm⟩,
      by rintro ⟨g, rfl⟩; exact ⟨g, shift_apply g⟩⟩
  unfold reducedGroupAlgebra
  rw [hs]
  change closure ((Algebra.adjoin ℂ (Set.range (shift (G := G)))).toSubmodule : Set (Op G)) = _
  rw [Algebra.adjoin_eq_span, show Set.range (shift (G := G)) =
    (MonoidHom.mrange (shift (G := G)) : Set (Op G)) from rfl, Submonoid.closure_eq]

def reg : G →* Red G where
  toFun g := ⟨shift g, by
    change shift g ∈ (reducedGroupAlgebra G : Set (Op G))
    rw [red_eq]
    exact subset_closure (Submodule.subset_span (Set.mem_range_self g))⟩
  map_one' := Subtype.ext (map_one shift)
  map_mul' g h := Subtype.ext (map_mul shift g h)

theorem reg_apply (g : G) (f : Hilbert G) (x : G) : (reg g).val f x = f (g⁻¹ * x) := rfl

theorem red_induction {P : Red G → Prop} (a : Red G)
    (closed : IsClosed {b | P b}) (zero : P 0) (gen : ∀ g, P (reg g))
    (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (c : ℂ) x, P x → P (c • x)) : P a := by
  have hs := a.property
  change a.val ∈ (reducedGroupAlgebra G : Set (Op G)) at hs
  rw [red_eq] at hs
  rw [← show a ∈ {b | P b} ↔ P a from Iff.rfl, ← closed.closure_eq,
    closure_subtype]
  refine closure_mono ?_ hs
  intro x hx
  change x ∈ Submodule.span ℂ (Set.range (shift (G := G))) at hx
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨g, rfl⟩ := hy; exact ⟨reg g, gen g, rfl⟩
  | zero => exact ⟨0, zero, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    exact ⟨u + v, add _ _ hu hv, rfl⟩
  | smul c x _ hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    exact ⟨c • u, smul c _ hu, rfl⟩

instance red_complete (G : Type*) [Group G] : CompleteSpace (Red G) :=
  completeSpace_coe_iff_isComplete.mpr (IsClosed.isComplete (by rw [red_eq]; exact isClosed_closure))

end
end ThreeReflections

/-! The identity coefficient is a continuous cyclic trace. -/

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

variable {G : Type*} [Group G]

def deltaOne (G : Type*) [Group G] : Hilbert G := by
  classical
  exact lp.single 2 (1 : G) (1 : ℂ)

theorem deltaOne_norm : ‖deltaOne G‖ = 1 := by
  classical
  rw [deltaOne, lp.norm_single (by norm_num), norm_one]

theorem deltaOne_apply (g : G) [Decidable (g = 1)] :
    deltaOne G g = if g = 1 then 1 else 0 := by
  classical
  split
  · subst g; exact lp.single_apply_self _ _ _
  · exact lp.single_apply_ne _ _ _ ‹_›

def tau (G : Type*) [Group G] : Red G →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : G => ℂ) 2 1).comp
    ((ContinuousLinearMap.apply ℂ (Hilbert G) (deltaOne G)).comp
      (reducedGroupAlgebra G).toSubmodule.subtypeL)

theorem tau_reg (g : G) [Decidable (g = 1)] :
    tau G (reg g) = if g = 1 then 1 else 0 := by
  classical
  change deltaOne G (g⁻¹ * 1) = _
  rw [deltaOne_apply]
  simp

theorem tau_one : tau G 1 = 1 := by
  classical
  simpa using tau_reg (1 : G)

theorem tau_comm (a b : Red G) : tau G (a * b) = tau G (b * a) := by
  classical
  induction a using red_induction with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | zero => simp
  | add x y hx hy => rw [add_mul, mul_add, map_add, map_add, hx, hy]
  | smul c x hx => rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, hx]
  | gen g =>
    induction b using red_induction with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | zero => simp
    | add x y hx hy => rw [add_mul, mul_add, map_add, map_add, hx, hy]
    | smul c x hx => rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, hx]
    | gen h => rw [← map_mul, ← map_mul, tau_reg, tau_reg, mul_eq_one_comm]

end
end ThreeReflections

/-! The trace logarithmic derivative of an orbit, evaluated at zero. -/

namespace ThreeReflections
noncomputable section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [HasSummableGeomSeries A]

structure TraceAction (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] where
  act : ℝ → A →+* A
  at_zero : ∀ a, act 0 a = a
  tr : A →L[ℝ] ℂ
  cyclic : ∀ a b, tr (a * b) = tr (b * a)
  fixed : ∀ t a, tr (act t a) = tr a

namespace TraceAction
variable (F : TraceAction A) {a b : A}

def Smooth (a : A) : Prop := DifferentiableAt ℝ (fun t => F.act t a) 0

def D (a : A) : A := deriv (fun t => F.act t a) 0

def index (a : A) : ℂ := F.tr (Ring.inverse a * F.D a)

omit [HasSummableGeomSeries A] in
theorem trace_power (ha : F.Smooth a) (n : ℕ) : F.tr (a ^ n * F.D a) = 0 := by
  have hd : HasDerivAt (fun t => F.act t a) (F.D a) 0 :=
    DifferentiableAt.hasDerivAt ha
  have h := F.tr.hasFDerivAt.comp_hasDerivAt 0 (hd.fun_pow' (n + 1))
  have he : (F.tr ∘ fun t => F.act t a ^ (n + 1)) = fun _ => F.tr (a ^ (n + 1)) := by
    funext t
    simp only [Function.comp_apply, ← map_pow, F.fixed]
  rw [he] at h
  have hz := h.unique (hasDerivAt_const 0 (F.tr (a ^ (n + 1))))
  rw [F.at_zero, map_sum] at hz
  have heq : ∀ i ∈ Finset.range (n + 1),
      F.tr (a ^ ((n + 1).pred - i) * F.D a * a ^ i) = F.tr (a ^ n * F.D a) := by
    intro i hi
    rw [F.cyclic, ← mul_assoc, ← pow_add, Nat.pred_succ,
      Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

theorem index_small (ha : F.Smooth a) (h : ‖1 - a‖ < 1) : F.index a = 0 := by
  have hd : HasDerivAt (fun t => F.act t (1 - a)) (-F.D a) 0 := by
    simp only [map_sub, map_one]
    exact (show HasDerivAt (fun t => F.act t a) (F.D a) 0 from
      DifferentiableAt.hasDerivAt ha).const_sub 1
  have hs := F.tr.hasSum ((hasSum_geom_series_inverse _ h).mul_right (F.D a))
  rw [sub_sub_cancel] at hs
  refine hs.unique ?_
  have hz (i : ℕ) : F.tr ((1 - a) ^ i * F.D a) = 0 := by
    have ht := F.trace_power (a := 1 - a) hd.differentiableAt i
    have hD : F.D (1 - a) = -F.D a := hd.deriv
    simpa only [hD, mul_neg, map_neg, neg_eq_zero] using ht
  simp only [hz]
  exact hasSum_zero

omit [HasSummableGeomSeries A] in
theorem index_mul (ha : F.Smooth a) (hb : F.Smooth b) (ua : IsUnit a) (ub : IsUnit b) :
    F.index (a * b) = F.index a + F.index b := by
  have hD : F.D (a * b) = F.D a * b + a * F.D b := by
    unfold D
    simp only [map_mul, deriv_fun_mul (show DifferentiableAt ℝ (fun t => F.act t a) 0 from ha)
      (show DifferentiableAt ℝ (fun t => F.act t b) 0 from hb), F.at_zero]
  unfold index
  rw [hD, Ring.inverse_mul (Or.inl ua), mul_add, map_add, mul_assoc,
    F.cyclic (Ring.inverse b), mul_assoc (Ring.inverse a), mul_assoc (F.D a),
    Ring.mul_inverse_cancel _ ub, mul_one, mul_assoc, Ring.inverse_mul_cancel_left _ _ ua]

omit [HasSummableGeomSeries A] in
theorem smooth_mul (ha : F.Smooth a) (hb : F.Smooth b) : F.Smooth (a * b) := by
  unfold Smooth at *
  simp only [map_mul]
  exact ha.mul hb

theorem smooth_inv (ha : F.Smooth a) (ua : IsUnit a) : F.Smooth (Ring.inverse a) := by
  have he (t : ℝ) : F.act t (Ring.inverse a) = Ring.inverse (F.act t a) := by
    apply (ua.map (F.act t)).mul_right_inj.mp
    rw [← map_mul, Ring.mul_inverse_cancel _ ua, map_one, Ring.mul_inverse_cancel _ (ua.map _)]
  unfold Smooth
  simp only [he]
  exact (differentiableAt_inverse (𝕜 := ℝ) (x := F.act 0 a) (by rwa [F.at_zero])).comp 0 ha

end TraceAction
end
end ThreeReflections

/-! Local constancy on a dense differentiable subalgebra obstructs paths of units. -/

namespace ThreeReflections.TraceAction
open Topology Filter
noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [HasSummableGeomSeries A]
variable (F : TraceAction A) {a b : A}

theorem index_near (ha : F.Smooth a) (hb : F.Smooth b) (ua : IsUnit a) (ub : IsUnit b)
    (h : ‖1 - Ring.inverse a * b‖ < 1) : F.index a = F.index b := by
  have hs := F.smooth_mul (F.smooth_inv ha ua) hb
  have he := F.index_mul ha hs ua (ua.ringInverse.mul ub)
  rw [← mul_assoc, Ring.mul_inverse_cancel _ ua, one_mul, F.index_small hs h, add_zero] at he
  exact he.symm

theorem index_local (ua : IsUnit a) :
    ∃ U ∈ 𝓝 a, ∀ x ∈ U, ∀ y ∈ U, F.Smooth x → F.Smooth y → F.index x = F.index y := by
  have hi : ContinuousAt Ring.inverse a := NormedRing.inverse_continuousAt ua.unit
  have hc : ContinuousAt (fun p : A × A => ‖1 - Ring.inverse p.1 * p.2‖) (a,a) :=
    (continuousAt_const.sub ((hi.comp (f := Prod.fst) (x := (a,a)) continuousAt_fst).mul continuousAt_snd)).norm
  have ht : {p : A × A | ‖1 - Ring.inverse p.1 * p.2‖ < 1} ∈ 𝓝 (a,a) :=
    hc (gt_mem_nhds (by simp [Ring.inverse_mul_cancel _ ua]))
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp ht
  refine ⟨(u ∩ v) ∩ {x : A | IsUnit x}, inter_mem (inter_mem hu hv)
    (Units.isOpen.mem_nhds ua), ?_⟩
  rintro x ⟨⟨hx, _⟩, ux⟩ y ⟨⟨_, hy⟩, uy⟩ sx sy
  exact F.index_near sx sy ux uy (huv (show (x,y) ∈ u ×ˢ v from ⟨hx, hy⟩))

theorem index_path (hd : Dense {x | F.Smooth x}) (ha : F.Smooth a) (hb : F.Smooth b)
    (h : JoinedIn {x : A | IsUnit x} a b) : F.index a = F.index b := by
  let U := interior {x | F.Smooth x → F.index a = F.index x}
  let V := interior {x | F.Smooth x → F.index a ≠ F.index x}
  have hdj : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, sy, hu, hv⟩ := hd.inter_nhds_nonempty
      (inter_mem (mem_interior_iff_mem_nhds.mp hx) (mem_interior_iff_mem_nhds.mp hy))
    exact hv sy (hu sy)
  have hcov : {x : A | IsUnit x} ⊆ U ∪ V := by
    intro x hx
    obtain ⟨s, hs, hloc⟩ := F.index_local (a := x) hx
    obtain ⟨y, sy, hy⟩ := hd.inter_nhds_nonempty hs
    by_cases he : F.index a = F.index y
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr (mem_of_superset hs
        fun z hz sz => he.trans (hloc y hy z hz sy sz)))
    · exact Or.inr (mem_interior_iff_mem_nhds.mpr (mem_of_superset hs
        fun z hz sz eq => he (eq.trans (hloc z hz y hy sz sy))))
  have hu : a ∈ U := (hcov h.source_mem).resolve_right fun hv =>
    (interior_subset hv) ha rfl
  have hc := (isPathConnected_pathComponentIn h.source_mem).isConnected.isPreconnected
  have hs := hc.subset_left_of_subset_union (u := U) (v := V) isOpen_interior
    isOpen_interior hdj (pathComponentIn_subset.trans hcov)
    ⟨a, mem_pathComponentIn_self h.source_mem, hu⟩
  exact (interior_subset (hs h)) hb

end
end ThreeReflections.TraceAction

/-! Diagonal implementation of the action given by an additive real character. -/

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
variable {G : Type*} [Group G] (d : G →* Multiplicative ℝ)

def phase (t : ℝ) (x : G) : ℂ := Complex.exp (↑(t * (d x).toAdd) * Complex.I)

theorem phase_norm (t : ℝ) (x : G) : ‖phase d t x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_mul (t : ℝ) (x y : G) : phase d t (x * y) = phase d t x * phase d t y := by
  simp only [phase, map_mul, toAdd_mul, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phase_cancel (t : ℝ) (x : G) : phase d t x * phase d (-t) x = 1 := by
  simp [phase, ← Complex.exp_add]

def gaugeDiag (t : ℝ) : Op G :=
  LinearMap.mkContinuous
    (show Hilbert G →ₗ[ℂ] Hilbert G from
      { toFun := fun f => ⟨fun x => phase d t x * f x, (lp.memℓp f).mono' (by
          intro x; simp [phase_norm])⟩
        map_add' := fun f g => lp.ext (funext fun x => mul_add _ _ _)
        map_smul' := fun c f => lp.ext (funext fun x => mul_left_comm _ _ _) }) 1 (by
    intro f
    rw [one_mul, lp.norm_eq_tsum_rpow two_pos_real, lp.norm_eq_tsum_rpow two_pos_real f]
    apply le_of_eq
    congr 1
    apply tsum_congr
    intro x
    change ‖phase d t x * f x‖ ^ _ = _
    rw [norm_mul, phase_norm, one_mul])

theorem gauge_cancel (t : ℝ) : gaugeDiag d t * gaugeDiag d (-t) = 1 := by
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun x => ?_)
  change phase d t x * (phase d (-t) x * f x) = f x
  rw [← mul_assoc, phase_cancel, one_mul]

theorem gauge_shift (t : ℝ) (g : G) :
    gaugeDiag d t * shift g * gaugeDiag d (-t) = phase d t g • shift g := by
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun x => ?_)
  change phase d t x * (phase d (-t) (g⁻¹ * x) * f (g⁻¹ * x)) =
    phase d t g * f (g⁻¹ * x)
  have h : phase d t x = phase d t g * phase d t (g⁻¹ * x) := by
    rw [← phase_mul, mul_inv_cancel_left]
  rw [h, mul_assoc, ← mul_assoc (phase d t (g⁻¹ * x)), phase_cancel, one_mul]

theorem gauge_mem (t : ℝ) (a : Red G) :
    gaugeDiag d t * a.val * gaugeDiag d (-t) ∈ reducedGroupAlgebra G := by
  induction a using red_induction with
  | closed =>
    have hc : IsClosed (reducedGroupAlgebra G : Set (Op G)) := by
      rw [red_eq]; exact isClosed_closure
    exact hc.preimage (show Continuous (fun a : Red G =>
      gaugeDiag d t * a.val * gaugeDiag d (-t)) by fun_prop)
  | zero =>
    change gaugeDiag d t * 0 * gaugeDiag d (-t) ∈ _
    simp
  | gen g =>
    change gaugeDiag d t * shift g * gaugeDiag d (-t) ∈ _
    rw [gauge_shift]
    exact (reducedGroupAlgebra G).smul_mem (reg g).property _
  | add x y hx hy =>
    change gaugeDiag d t * (x.val + y.val) * gaugeDiag d (-t) ∈ _
    rw [mul_add, add_mul]
    exact (reducedGroupAlgebra G).add_mem hx hy
  | smul c x hx =>
    change gaugeDiag d t * (c • x.val) * gaugeDiag d (-t) ∈ _
    rw [mul_smul_comm, smul_mul_assoc]
    exact (reducedGroupAlgebra G).smul_mem hx _

def gauge (t : ℝ) : Red G →+* Red G where
  toFun a := ⟨_, gauge_mem d t a⟩
  map_one' := Subtype.ext (show gaugeDiag d t * 1 * gaugeDiag d (-t) = 1 by
    rw [mul_one, gauge_cancel])
  map_zero' := Subtype.ext (show gaugeDiag d t * 0 * gaugeDiag d (-t) = 0 by simp)
  map_add' a b := Subtype.ext (show gaugeDiag d t * (a.val + b.val) * gaugeDiag d (-t) =
    gaugeDiag d t * a.val * gaugeDiag d (-t) + gaugeDiag d t * b.val * gaugeDiag d (-t) by
    rw [mul_add, add_mul])
  map_mul' a b := by
    have h : gaugeDiag d (-t) * gaugeDiag d t = 1 := by simpa using gauge_cancel d (-t)
    apply Subtype.ext
    change gaugeDiag d t * (a.val * b.val) * gaugeDiag d (-t) =
      gaugeDiag d t * a.val * gaugeDiag d (-t) * (gaugeDiag d t * b.val * gaugeDiag d (-t))
    simp only [mul_assoc, ← mul_assoc (gaugeDiag d (-t)) (gaugeDiag d t), h, one_mul]

theorem gauge_reg (t : ℝ) (g : G) : gauge d t (reg g) = phase d t g • reg g :=
  Subtype.ext (gauge_shift d t g)

theorem gauge_smul (t : ℝ) (c : ℂ) (a : Red G) :
    gauge d t (c • a) = c • gauge d t a := by
  apply Subtype.ext
  change gaugeDiag d t * (c • a.val) * gaugeDiag d (-t) =
    c • (gaugeDiag d t * a.val * gaugeDiag d (-t))
  rw [mul_smul_comm, smul_mul_assoc]

end
end ThreeReflections

/-! A nonzero real exponent separates a translation from the identity in the unit group. -/

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
variable {G : Type*} [Group G] (d : G →* Multiplicative ℝ)

theorem phase_one (t : ℝ) : phase d t 1 = 1 := by simp [phase]

theorem gauge_delta (t : ℝ) : gaugeDiag d t (deltaOne G) = deltaOne G := by
  classical
  refine lp.ext (funext fun x => ?_)
  change phase d t x * deltaOne G x = deltaOne G x
  by_cases h : x = 1
  · simp [h, phase_one]
  · simp [deltaOne_apply, h]

def gaugeAction : TraceAction (Red G) where
  act := gauge d
  at_zero a := by
    have he : gaugeDiag d 0 = 1 := by
      refine ContinuousLinearMap.ext fun f => lp.ext (funext fun x => ?_)
      change phase d 0 x * f x = f x
      simp [phase]
    apply Subtype.ext
    change gaugeDiag d 0 * a.val * gaugeDiag d (-0) = a.val
    rw [neg_zero, he, one_mul, mul_one]
  tr := (tau G).restrictScalars ℝ
  cyclic := tau_comm
  fixed t a := by
    change phase d t 1 * (a.val (gaugeDiag d (-t) (deltaOne G))) 1 = (a.val (deltaOne G)) 1
    rw [gauge_delta, phase_one, one_mul]

theorem gauge_deriv (g : G) :
    HasDerivAt (fun t => (gaugeAction d).act t (reg g))
      ((↑(d g).toAdd * Complex.I) • reg g) 0 := by
  change HasDerivAt (fun t => gauge d t (reg g)) _ _
  simp only [gauge_reg]
  have h := (((hasDerivAt_id' (0 : ℝ)).mul_const (d g).toAdd).ofReal_comp.mul_const
    Complex.I).cexp
  simpa [phase] using h.smul_const (reg g)

def smoothSpace : Submodule ℂ (Red G) where
  carrier := {a | (gaugeAction d).Smooth a}
  zero_mem' := by
    change DifferentiableAt ℝ (fun t => gauge d t 0) 0
    simp
  add_mem' {x y} hx hy := by
    change DifferentiableAt ℝ (fun t => gauge d t (x + y)) 0
    simp only [map_add]
    exact DifferentiableAt.add (f := fun t => gauge d t x) (g := fun t => gauge d t y) hx hy
  smul_mem' c x hx := by
    change DifferentiableAt ℝ (fun t => gauge d t (c • x)) 0
    simp only [gauge_smul]
    exact DifferentiableAt.const_smul (f := fun t => gauge d t x) hx c

theorem gauge_dense : Dense {x | (gaugeAction d).Smooth x} := by
  intro a
  let S := (smoothSpace d).topologicalClosure
  change a ∈ S
  induction a using red_induction with
  | closed => exact (smoothSpace d).isClosed_topologicalClosure
  | zero => exact S.zero_mem
  | gen g => exact subset_closure (show reg g ∈ smoothSpace d from
      (gauge_deriv d g).differentiableAt)
  | add x y hx hy => exact S.add_mem hx hy
  | smul c x hx => exact S.smul_mem c hx

theorem reg_unit (g : G) : IsUnit (reg g) := (Group.isUnit g).map reg

theorem gauge_index (g : G) :
    (gaugeAction d).index (reg g) = ↑(d g).toAdd * Complex.I := by
  have he : (gaugeAction d).D (reg g) = (↑(d g).toAdd * Complex.I) • reg g :=
    (gauge_deriv d g).deriv
  rw [TraceAction.index, he, mul_smul_comm, Ring.inverse_mul_cancel _ (reg_unit g)]
  change tau G (_ • (1 : Red G)) = _
  rw [map_smul, tau_one, smul_eq_mul, mul_one]

theorem no_generator_path (g : G) (h : (d g).toAdd ≠ 0) :
    ¬ JoinedIn {x : Red G | IsUnit x} 1 (reg g) := by
  intro hp
  rw [← map_one reg] at hp
  have he := (gaugeAction d).index_path (gauge_dense d)
    (gauge_deriv d 1).differentiableAt (gauge_deriv d g).differentiableAt hp
  rw [gauge_index, gauge_index] at he
  simp [h] at he

def exponentX : Words →* Multiplicative ℝ :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (if i then 1 else 0)

theorem free_obstruction :
    ¬ JoinedIn {x : Red Words | IsUnit x} 1 (reg (FreeGroup.of true)) :=
  no_generator_path exponentX _ (by simp [exponentX])

end
end ThreeReflections

/-! The nontrivial order-three character and its idempotent. -/

namespace ThreeReflections
noncomputable section

def chi : Three →* ℂ where
  toFun a := ZMod.stdAddChar a.toAdd
  map_one' := AddChar.map_zero_eq_one _
  map_mul' _ _ := AddChar.map_add_eq_mul _ _ _

theorem chi_ne_inv : ∃ t : Three, chi t ≠ chi t⁻¹ := by
  refine ⟨Multiplicative.ofAdd (1 : ZMod 3), ?_⟩
  intro h
  have he : (1 : ZMod 3) = -1 := ZMod.injective_stdAddChar h
  exact (by decide : (1 : ZMod 3) ≠ -1) he

theorem chi_norm (f : Three) : ‖chi f‖ = 1 := Circle.norm_coe _

variable {A : Type*} [Ring A] [Algebra ℂ A] (ρ : Three →* A)

def charProj : A := (3 : ℂ)⁻¹ • ∑ f : Three, chi f⁻¹ • ρ f

theorem charProj_mul (f : Three) : charProj ρ * ρ f = chi f • charProj ρ := by
  unfold charProj
  rw [smul_mul_assoc, Finset.sum_mul, smul_comm (chi f)]
  apply congrArg ((3 : ℂ)⁻¹ • ·)
  rw [Finset.smul_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight f)
    (fun a => chi f • chi a⁻¹ • ρ a))
  apply Finset.sum_congr rfl
  intro a _
  change (chi a⁻¹ • ρ a) * ρ f = chi f • chi (a * f)⁻¹ • ρ (a * f)
  rw [smul_mul_assoc, ← map_mul, smul_smul, ← map_mul, mul_inv_rev, mul_inv_cancel_left]

theorem charProj_comm {b : A} (hb : ∀ f, b * ρ f = ρ f * b) :
    b * charProj ρ = charProj ρ * b := by
  unfold charProj
  rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  simp only [mul_smul_comm, smul_mul_assoc, hb]

theorem mul_charProj (f : Three) : ρ f * charProj ρ = chi f • charProj ρ := by
  rw [charProj_comm ρ (b := ρ f) (by intro g; rw [← map_mul, ← map_mul, mul_comm]), charProj_mul]

theorem charProj_sq : charProj ρ * charProj ρ = charProj ρ := by
  conv_lhs => rhs; unfold charProj
  rw [mul_smul_comm, Finset.mul_sum]
  have h (f : Three) : charProj ρ * (chi f⁻¹ • ρ f) = charProj ρ := by
    rw [mul_smul_comm, charProj_mul, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  simp only [h, Finset.sum_const, Finset.card_univ, show Fintype.card Three = 3 from by decide]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

theorem charProj_odd {b : A} (hb : ∀ f, b * ρ f = ρ f⁻¹ * b) :
    charProj ρ * b * charProj ρ = 0 := by
  obtain ⟨t, ht⟩ := chi_ne_inv
  have he : (chi t - chi t⁻¹) • (charProj ρ * b * charProj ρ) = 0 := by
    rw [sub_smul, sub_eq_zero]
    calc
      _ = charProj ρ * (b * ρ t) * charProj ρ := by
        rw [mul_assoc, mul_assoc (charProj ρ) (b * ρ t), mul_assoc b, mul_charProj,
          mul_smul_comm, mul_smul_comm]
      _ = _ := by
        rw [hb, ← mul_assoc, charProj_mul, smul_mul_assoc, smul_mul_assoc]
  exact (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr ht)

end
end ThreeReflections

/-! Compressed translations for the order-three extension. -/

namespace ThreeReflections
open SemidirectProduct
noncomputable section
abbrev EvenPart := Words × Multiplicative ℤ

def evenBase : EvenPart →* Base :=
  MonoidHom.prodMap inl (MonoidHom.id _)

def evenLift : EvenPart →* Extension := inr.comp evenBase

theorem sign_even (k : EvenPart) : sign (evenBase k) = 1 := rfl

theorem even_preimage (k : Base) (h : sign k = 1) : ∃ b, evenBase b = k :=
  ⟨(k.1.left, k.2), Prod.ext (SemidirectProduct.ext rfl h.symm) rfl⟩

variable {A : Type*} [Ring A] [Algebra ℂ A] (R : Extension →* A)

def kernelRep : Three →* A := R.comp inl
def block : A := charProj (kernelRep R)
def blockWord (k : EvenPart) : A := block R * R (evenLift k)

theorem block_sq : block R * block R = block R := charProj_sq _

omit [Algebra ℂ A] in
theorem right_kernel (k : Base) (f : Three) :
    R (inr k) * kernelRep R f = kernelRep R (onThree (sign k) f) * R (inr k) := by
  change R (inr k) * R (inl f) = R (inl ((onThree.comp sign) k f)) * R (inr k)
  rw [← map_mul, ← map_mul, inl_aut, map_inv, mul_assoc (_ * _), inv_mul_cancel, mul_one]

theorem odd_block (k : Base) (h : sign k ≠ 1) :
    block R * R (inr k) * block R = 0 := by
  apply charProj_odd
  intro f
  rw [right_kernel]
  have e : onThree (sign k) f = f⁻¹ := by
    change (if sign k = 1 then (1 : MulAut Three) else MulEquiv.inv Three) f = _
    rw [if_neg h]; rfl
  rw [e]

theorem even_comm (k : EvenPart) :
    R (evenLift k) * block R = block R * R (evenLift k) := by
  apply charProj_comm
  intro f
  change R (inr (evenBase k)) * kernelRep R f = kernelRep R f * R (inr (evenBase k))
  rw [right_kernel, sign_even, map_one]
  rfl

theorem blockWord_one : blockWord R 1 = block R := by simp [blockWord]

theorem blockWord_left (k : EvenPart) : block R * blockWord R k = blockWord R k := by
  rw [blockWord, ← mul_assoc, block_sq]

theorem blockWord_right (k : EvenPart) : blockWord R k * block R = blockWord R k := by
  rw [blockWord, mul_assoc, even_comm, ← mul_assoc, block_sq]

theorem blockWord_mul (x y : EvenPart) :
    blockWord R x * blockWord R y = blockWord R (x * y) := by
  change blockWord R x * (block R * R (evenLift y)) = _
  rw [← mul_assoc, blockWord_right]
  simp only [blockWord, map_mul, mul_assoc]

theorem compression (g : Extension) :
    ∃ (c : ℂ) (k : EvenPart), block R * R g * block R = c • blockWord R k := by
  have e : block R * R g * block R =
      chi g.left • (block R * R (inr g.right) * block R) := by
    have hh : R g = kernelRep R g.left * R (inr g.right) := by
      change _ = R (inl g.left) * R (inr g.right)
      rw [← map_mul, inl_left_mul_inr_right]
    rw [hh, ← mul_assoc, block, charProj_mul, smul_mul_assoc, smul_mul_assoc]
  rw [e]
  by_cases h : sign g.right = 1
  · obtain ⟨k, hk⟩ := even_preimage _ h
    refine ⟨chi g.left, k, ?_⟩
    rw [← hk]
    exact congrArg (chi g.left • ·) (blockWord_right R k)
  · exact ⟨0, 1, by rw [odd_block R _ h, smul_zero, zero_smul]⟩

universe u
abbrev BigGroup := ULift.{u} Extension
def bigRep : Extension →* Red BigGroup.{u} := reg.comp MulEquiv.ulift.symm.toMonoidHom

end
end ThreeReflections

/-! Extension of a bounded evaluation from the linear span of compressed group elements. -/

namespace ThreeReflections
noncomputable section

variable {A B M : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [NormedRing B] [NormedAlgebra ℂ B] [Monoid M]

def graphSpan (v : M → A) (w : M →* B) : Submodule ℂ (A × B) :=
  Submodule.span ℂ (Set.range fun m => (v m, w m))

theorem graph_mem (v : M → A) (w : M →* B) (m : M) : (v m, w m) ∈ graphSpan v w :=
  Submodule.subset_span ⟨m, rfl⟩

theorem graph_mul {v : M → A} {w : M →* B} (hm : ∀ k l, v k * v l = v (k * l))
    {x y : A × B} (hx : x ∈ graphSpan v w) (hy : y ∈ graphSpan v w) :
    x * y ∈ graphSpan v w := by
  unfold graphSpan at hx hy
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
  | mem a ha =>
    obtain ⟨k, rfl⟩ := ha
    induction hy using Submodule.span_induction with
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
    | mem b hb =>
      obtain ⟨l, rfl⟩ := hb
      change (v k * v l, w k * w l) ∈ _
      rw [hm, ← map_mul]
      exact graph_mem _ _ _

def fullGraph (p : A) (v : M → A) (w : M →* B) : Submodule ℂ (A × B) where
  carrier := {x | (p * x.1 * p, x.2) ∈ graphSpan v w}
  zero_mem' := by
    change (p * 0 * p, (0 : B)) ∈ graphSpan v w
    rw [mul_zero, zero_mul]
    exact (graphSpan v w).zero_mem
  add_mem' {x y} hx hy := by
    change (p * (x.1 + y.1) * p, x.2 + y.2) ∈ graphSpan v w
    rw [mul_add, add_mul]
    exact (graphSpan v w).add_mem hx hy
  smul_mem' c x hx := by
    change (p * (c • x.1) * p, c • x.2) ∈ graphSpan v w
    rw [mul_smul_comm, smul_mul_assoc]
    exact (graphSpan v w).smul_mem c hx

variable [CompleteSpace B]

theorem extendGraph {p : A} {v : M → A} {w : M →* B} (hp : p * p = p)
    (hm : ∀ k l, v k * v l = v (k * l))
    (hd : Dense {a | ∃ b, (p * a * p, b) ∈ graphSpan v w})
    (hn : ∀ x ∈ graphSpan v w, ‖x.2‖ ≤ ‖x.1‖) :
    ∃ E : A →L[ℂ] B, (∀ a b, (p * a * p, b) ∈ graphSpan v w → E a = b) ∧
      ∀ a b, E (a * p * b) = E a * E b := by
  let S := fullGraph p v w
  let e : S →ₗ[ℂ] A := (LinearMap.fst ℂ A B).comp S.subtype
  let f : S →ₗ[ℂ] B := (LinearMap.snd ℂ A B).comp S.subtype
  have de : DenseRange e := by
    refine hd.mono ?_
    rintro a ⟨b, hab⟩
    exact ⟨⟨(a, b), hab⟩, rfl⟩
  have bn : ∃ C, ∀ x, ‖f x‖ ≤ C * ‖e x‖ := by
    refine ⟨‖p‖ * ‖p‖, fun x => ?_⟩
    calc
      ‖f x‖ ≤ ‖p * e x * p‖ := hn (p * e x * p, f x) x.property
      _ ≤ ‖p * e x‖ * ‖p‖ := norm_mul_le _ _
      _ ≤ ‖p‖ * ‖e x‖ * ‖p‖ := by gcongr; exact norm_mul_le _ _
      _ = _ := by ring
  let E := f.extendOfNorm e
  have he (a b) (hab : (p * a * p, b) ∈ graphSpan v w) : E a = b :=
    LinearMap.extendOfNorm_eq de bn (⟨(a,b), hab⟩ : S)
  refine ⟨E, he, ?_⟩
  intro a b
  revert a
  refine de.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop))
  rintro _ ⟨x, rfl⟩
  revert b
  refine de.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop))
  rintro _ ⟨y, rfl⟩
  rw [he (e x) (f x) x.property, he (e y) (f y) y.property]
  apply he
  rw [show p * (e x * p * e y) * p = p * e x * p * (p * e y * p) by
    simp only [mul_assoc, ← mul_assoc p p, hp]]
  exact graph_mul hm (x := (p * e x * p, f x)) (y := (p * e y * p, f y))
    x.property y.property

end
end ThreeReflections

/-! A criterion for the domain of the compression graph to be dense. -/

namespace ThreeReflections
noncomputable section

theorem dense_graph_of_generators {G M B : Type*} [Group G] [Monoid M] [NormedRing B]
    [NormedAlgebra ℂ B] (p : Red G) (v : M → Red G) (w : M →* B)
    (h : ∀ g : G, ∃ (c : ℂ) (k : M), p * reg g * p = c • v k) :
    Dense {a | ∃ b, (p * a * p, b) ∈ graphSpan v w} := by
  let S := fullGraph p v w
  let L : S →ₗ[ℂ] Red G := (LinearMap.fst ℂ _ _).comp S.subtype
  let T := LinearMap.range L
  have hd : Dense (T : Set (Red G)) := by
    intro a
    change a ∈ T.topologicalClosure
    induction a using red_induction with
    | closed => exact T.isClosed_topologicalClosure
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | smul c x hx => exact Submodule.smul_mem _ c hx
    | gen g =>
      obtain ⟨c, k, hk⟩ := h g
      apply subset_closure
      refine ⟨⟨(reg g, c • w k), ?_⟩, rfl⟩
      change (p * reg g * p, c • w k) ∈ graphSpan v w
      rw [hk]
      exact (graphSpan v w).smul_mem c (graph_mem v w k)
  refine hd.mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨x.val.2, x.property⟩

end
end ThreeReflections

/-! Extension of the evaluation of block words. -/

namespace ThreeReflections
noncomputable section
universe u

theorem compressed_generator (g : BigGroup.{u}) :
    ∃ (c : ℂ) (k : EvenPart),
      block bigRep * reg g * block bigRep = c • blockWord bigRep k := by
  have he : reg g = bigRep.{u} g.down := rfl
  rw [he]
  exact compression bigRep g.down

theorem block_extend {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (w : EvenPart →* B)
    (hn : ∀ x ∈ graphSpan (blockWord bigRep.{u}) w, ‖x.2‖ ≤ ‖x.1‖) :
    ∃ E : Red BigGroup.{u} →L[ℂ] B, (∀ k, E (blockWord bigRep k) = w k) ∧
      E (block bigRep) = 1 ∧ E 1 = 1 ∧ ∀ a b, E (a * block bigRep * b) = E a * E b := by
  have hd := dense_graph_of_generators (G := BigGroup.{u}) (block bigRep.{u})
    (blockWord bigRep.{u}) w compressed_generator
  obtain ⟨E, he, hm⟩ := extendGraph (block_sq bigRep.{u}) (blockWord_mul bigRep.{u}) hd hn
  have hw (k : EvenPart) : E (blockWord bigRep k) = w k := by
    apply he
    rw [blockWord_left, blockWord_right]
    exact graph_mem _ _ _
  have hp : E (block bigRep) = 1 := by simpa only [blockWord_one, map_one] using hw 1
  refine ⟨E, hw, hp, ?_, hm⟩
  apply he
  rw [mul_one, block_sq]
  simpa only [blockWord_one, map_one] using! graph_mem (blockWord bigRep.{u}) w 1

end
end ThreeReflections

/-! A semicircle separating two unit components through a compressed evaluation. -/

namespace ThreeReflections
open scoped unitInterval
noncomputable section

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [NormedRing B] [NormedAlgebra ℂ B]

theorem compressed_unit (p : A) (E : A →L[ℂ] B)
    (hp : E p = 1) (hm : ∀ a b, E (a * p * b) = E a * E b)
    (a : A) (hl : p * a = a) (hr : a * p = a)
    (hu : IsUnit (1 + a)) : IsUnit (E (1 + a)) := by
  obtain ⟨b, h, k⟩ := isUnit_iff_exists.mp hu
  have hc : (1 + a) * p = p * (1 + a) := by rw [add_mul, mul_add, one_mul, mul_one, hl, hr]
  refine isUnit_iff_exists.mpr ⟨E b, ?_, ?_⟩
  · rw [← hm, hc, mul_assoc, h, mul_one, hp]
  · rw [← hm, mul_assoc, ← hc, ← mul_assoc, k, one_mul, hp]

variable [HasSummableGeomSeries A] [HasSummableGeomSeries B]

theorem arc_obstruction {p u z : A} (hp : p * p = p)
    (hu' : u * p = u) (hz : p * z = z)
    (E : I → A →L[ℂ] B) (hc : ∀ a, Continuous fun t => E t a)
    (he : ∀ t, E t p = 1) (ho : ∀ t, E t 1 = 1)
    (hm : ∀ t a b, E t (a * p * b) = E t a * E t b)
    (h₀ : E 0 z = 1) (h₁ : E 1 z = -1)
    (hi : IsUnit (E 1 u)) (hn : ¬ JoinedIn {x : B | IsUnit x} 1 (E 1 u)) :
    ¬ Dense {x : A | IsUnit x} := by
  let x := (2 : ℂ)⁻¹ • ((p - z) * p * (u - p))
  have hl : p * x = x := by
    dsimp [x]
    rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, mul_sub p p z, hp, hz]
  have hr : x * p = x := by
    dsimp [x]
    rw [smul_mul_assoc, mul_assoc, sub_mul u p p, hu', hp]
  have hzero : E 0 (1 + x) = 1 := by
    dsimp [x]
    rw [map_add, ho, map_smul, hm, map_sub, he, h₀, sub_self, zero_mul, smul_zero, add_zero]
  have hone : E 1 (1 + x) = E 1 u := by
    dsimp [x]
    rw [map_add, ho, map_smul, hm, map_sub, map_sub, he, h₁, sub_neg_eq_add, add_mul,
      one_mul, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),
      one_smul, add_sub_cancel]
  apply corner_path_obstruction hp hl hr Units.isOpen (fun t a => E t (1 + a))
    (fun t => (E t).continuous.comp (continuous_const.add continuous_id))
    (fun a => hc (1 + a)) (fun t => compressed_unit p (E t) (he t) (hm t))
  · rw [hzero]; exact isUnit_one
  · rwa [hone]
  · rwa [hzero, hone]

end
end ThreeReflections

/-! Truncated Fourier vectors on the even coset of the extension. -/

namespace ThreeReflections
open OMA.S_mo_151774
open scoped ENNReal
noncomputable section
universe u

def site (f : Three) (i : ℤ) (x : Words) : ULift.{u} Extension :=
  ⟨⟨f, (⟨x, 1⟩, Multiplicative.ofAdd i)⟩⟩

def indices (n : ℕ) := Finset.Icc (-(n : ℤ)) n

def siteMap (n : ℕ) : (Three × ↥(indices n)) × Words → ULift.{u} Extension :=
  fun x => site x.1.1 x.1.2 x.2

theorem site_inj (n : ℕ) : Function.Injective (siteMap.{u} n) := by
  rintro ⟨⟨a, i⟩, x⟩ ⟨⟨b, j⟩, y⟩ h
  exact Prod.ext (Prod.ext (congrArg (fun g => g.down.left) h)
    (Subtype.ext (congrArg (fun g => g.down.right.2.toAdd) h)))
    (congrArg (fun g => g.down.right.1.left) h)

variable (z : Multiplicative ℤ →* ℂ) (hz : ∀ i, ‖z i‖ = 1)

def wave (n : ℕ) (v : Hilbert Words) (g : ULift.{u} Extension) : ℂ :=
  if g.down.right.1.right = 1 ∧ g.down.right.2.toAdd ∈ indices n then
    chi g.down.left⁻¹ * z g.down.right.2⁻¹ * v g.down.right.1.left
  else 0

theorem wave_site (n : ℕ) (v : Hilbert Words) (f : Three) (i : ℤ) (x : Words)
    (hi : i ∈ indices n) :
    wave z n v (site.{u} f i x) = chi f⁻¹ * z (Multiplicative.ofAdd i)⁻¹ * v x :=
  if_pos ⟨rfl, hi⟩

theorem wave_support (n : ℕ) (v : Hilbert Words) (g : ULift.{u} Extension)
    (h : g ∉ Set.range (siteMap n)) : wave z n v g = 0 := by
  apply if_neg
  rintro ⟨ha, hi⟩
  exact h ⟨((g.down.left, ⟨g.down.right.2.toAdd, hi⟩), g.down.right.1.left),
    ULift.ext _ _ (SemidirectProduct.ext rfl
      (Prod.ext (SemidirectProduct.ext rfl ha.symm) rfl))⟩

include hz in
theorem wave_sum (n : ℕ) (v : Hilbert Words) :
    HasSum (fun g : ULift.{u} Extension => ‖wave z n v g‖ ^ (2 : ℕ))
      (3 * (2 * (n : ℝ) + 1) * ‖v‖ ^ 2) := by
  refine ((site_inj n).hasSum_iff (f := fun g => ‖wave z n v g‖ ^ (2 : ℕ))
    (fun g hg => by rw [wave_support _ _ _ _ hg]; simp)).mp ?_
  have hv : HasSum (fun x => ‖v x‖ ^ (2 : ℕ)) (‖v‖ ^ 2) := by
    simpa using lp.hasSum_norm two_pos_real v
  let F : (Three × ↥(indices n)) × Words → ℝ := fun x => ‖v x.2‖ ^ 2
  have he : (fun g => ‖wave z n v g‖ ^ (2 : ℕ)) ∘ siteMap.{u} n = F := by
    funext x
    dsimp only [Function.comp_apply, siteMap, F]
    rw [wave_site _ _ _ _ _ _ x.1.2.property, norm_mul, norm_mul, chi_norm, hz, one_mul, one_mul]
  rw [he]
  have hs : Summable F := (summable_prod_of_nonneg
    (show 0 ≤ F from fun _ => sq_nonneg _)).mpr
      ⟨fun _ => hv.summable, (hasSum_fintype _).summable⟩
  convert hs.hasSum using 1
  rw [hs.tsum_prod]
  have hn : (indices n).card = 2 * n + 1 := by
    rw [indices, Int.card_Icc]; omega
  simp [F, hv.tsum_eq, show Fintype.card Three = 3 from by decide, hn]

def window (hz : ∀ i, ‖z i‖ = 1) (n : ℕ) (v : Hilbert Words) :
    Hilbert (ULift.{u} Extension) :=
  ⟨wave z n v, memℓp_gen (by simpa using (wave_sum.{u} z hz n v).summable)⟩

theorem window_norm (n : ℕ) (v : Hilbert Words) :
    ‖window.{u} z hz n v‖ ^ 2 = 3 * (2 * (n : ℝ) + 1) * ‖v‖ ^ 2 := by
  have h : HasSum (fun g => ‖wave z n v g‖ ^ (2 : ℕ)) (‖window.{u} z hz n v‖ ^ 2) := by
    simpa using! lp.hasSum_norm two_pos_real (window.{u} z hz n v)
  exact h.unique (wave_sum z hz n v)

end
end ThreeReflections

/-! The character projection fixes the truncated Fourier vector on the even sites. -/

namespace ThreeReflections
open OMA.S_mo_151774 SemidirectProduct
noncomputable section
universe u

def sampleAt (v : Hilbert BigGroup.{u}) (g : BigGroup.{u}) : Red BigGroup.{u} →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : BigGroup.{u} => ℂ) 2 g).comp
    ((ContinuousLinearMap.apply ℂ (Hilbert BigGroup.{u}) v).comp
      (reducedGroupAlgebra BigGroup.{u}).toSubmodule.subtypeL)

theorem site_kernel (a f : Three) (i : ℤ) (x : Words) :
    (ULift.up (inl a : Extension) : BigGroup.{u})⁻¹ * site f i x =
      site (a⁻¹ * f) i x := by
  apply ULift.ext
  change (inl a : Extension)⁻¹ * (site.{u} f i x).down = _
  rw [← map_inv]
  apply SemidirectProduct.ext
  · rw [mul_left, right_inl, map_one]; rfl
  · rw [mul_right, right_inl, one_mul]; rfl

theorem site_even (k : EvenPart) (f : Three) (i : ℤ) (x : Words) :
    (ULift.up (evenLift k) : BigGroup.{u})⁻¹ * site f i x =
      site f (i - k.2.toAdd) (k.1⁻¹ * x) := by
  apply ULift.ext
  change (evenLift k)⁻¹ * (site.{u} f i x).down = _
  rw [← map_inv]
  apply SemidirectProduct.ext
  · change (inr (evenBase k⁻¹) * (site.{u} f i x).down).left = f
    rw [mul_left, left_inr, one_mul, right_inr, MonoidHom.comp_apply, sign_even, map_one]
    rfl
  · change evenBase k⁻¹ * (evenBase (x, Multiplicative.ofAdd i)) =
      evenBase (k.1⁻¹ * x, Multiplicative.ofAdd (i - k.2.toAdd))
    rw [← map_mul]
    apply congrArg evenBase
    refine Prod.ext rfl ?_
    change Multiplicative.ofAdd (-k.2.toAdd + i) = _
    rw [sub_eq_add_neg, add_comm]

variable (z : Multiplicative ℤ →* ℂ) (hz : ∀ i, ‖z i‖ = 1)

theorem project_window (n : ℕ) (v : Hilbert Words) (f : Three) (i : ℤ) (hi : i ∈ indices n)
    (x : Words) : (block bigRep.{u}).val (window z hz n v) (site f i x) =
      chi f⁻¹ * z (Multiplicative.ofAdd i)⁻¹ * v x := by
  let L := sampleAt (window.{u} z hz n v) (site f i x)
  have he (a : Three) : L (chi a⁻¹ • kernelRep bigRep a) =
      chi f⁻¹ * z (Multiplicative.ofAdd i)⁻¹ * v x := by
    rw [map_smul, smul_eq_mul]
    change chi a⁻¹ * wave z n v ((ULift.up (inl a : Extension) : BigGroup.{u})⁻¹ *
      site f i x) = _
    rw [site_kernel, wave_site _ _ _ _ _ _ hi, mul_inv_rev, inv_inv, map_mul]
    have h : chi a⁻¹ * chi a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    calc
      _ = chi a⁻¹ * chi a * (chi f⁻¹ * z (Multiplicative.ofAdd i)⁻¹ * v x) := by ring
      _ = _ := by rw [h, one_mul]
  change L (block bigRep) = _
  rw [block, charProj, map_smul, map_sum]
  simp only [he, Finset.sum_const, Finset.card_univ, show Fintype.card Three = 3 from by decide]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

end
end ThreeReflections

/-! Interior agreement on intervals with a fixed boundary loss implies norm domination. -/

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
universe u

theorem large_windows {a b : ℝ} (r : ℕ)
    (h : ∀ n : ℕ, 3 * (2 * (n : ℝ) + 1) * a ≤ 3 * (2 * (↑(n + r) : ℝ) + 1) * b) :
    a ≤ b := by
  by_contra! hab
  obtain ⟨n, hn⟩ := exists_nat_gt (r * b / (a - b))
  have hk := (div_lt_iff₀ (sub_pos.mpr hab)).mp hn
  have hh := h n
  push_cast at hh
  linarith

variable (z : Multiplicative ℤ →* ℂ) (hz : ∀ i, ‖z i‖ = 1)

def InteriorAgreement (a : Red (ULift.{u} Extension)) (b : Red Words) : Prop :=
  ∃ r : ℕ, ∀ (n m : ℕ), n + r ≤ m → ∀ (v : Hilbert Words) (f : Three)
    (i : ℤ), i ∈ indices n → ∀ x : Words,
      a.val (window z hz m v) (site f i x) =
        chi f⁻¹ * z (Multiplicative.ofAdd i)⁻¹ * b.val v x

theorem interior_bound {a : Red (ULift.{u} Extension)} {b : Red Words}
    (h : InteriorAgreement z hz a b) : ‖b‖ ≤ ‖a‖ := by
  obtain ⟨r, h⟩ := h
  change ‖b.val‖ ≤ ‖a.val‖
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have hn (n : ℕ) : ‖window.{u} z hz n (b.val v)‖ ≤ ‖a.val‖ * ‖window.{u} z hz (n+r) v‖ := by
    refine le_trans ?_ (a.val.le_opNorm _)
    apply lp.norm_mono (by norm_num)
    intro g
    by_cases hg : g ∈ Set.range (siteMap n)
    · obtain ⟨⟨⟨f, i⟩, x⟩, rfl⟩ := hg
      change ‖wave z n (b.val v) (site.{u} f i x)‖ ≤
        ‖a.val (window z hz (n+r) v) (site f i x)‖
      rw [wave_site _ _ _ _ _ _ i.property, h n (n+r) le_rfl v f i i.property x]
    · change ‖wave z n (b.val v) g‖ ≤ _
      rw [wave_support _ _ _ _ hg, norm_zero]
      exact norm_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  apply large_windows r
  intro n
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hn n) 2
  rw [mul_pow, window_norm, window_norm] at hsq
  rw [mul_pow]
  refine hsq.trans_eq ?_
  push_cast
  ring

end
end ThreeReflections

/-! Exact action on the interior of a truncated Fourier vector. -/

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
universe u
variable (z : Multiplicative ℤ →* ℂ) (hz : ∀ i, ‖z i‖ = 1)

theorem agree_word (k : EvenPart) : InteriorAgreement z hz (blockWord bigRep.{u} k)
    (z k.2 • reg k.1) := by
  refine ⟨k.2.toAdd.natAbs, ?_⟩
  intro n m hnm v f i hi x
  have hi' : i - k.2.toAdd ∈ indices m := by
    rw [indices, Finset.mem_Icc] at hi ⊢
    omega
  rw [blockWord, ← even_comm]
  change (block bigRep.{u}).val (window z hz m v)
    ((ULift.up (evenLift k) : BigGroup.{u})⁻¹ * site f i x) =
    chi f⁻¹ * z (Multiplicative.ofAdd i)⁻¹ * (z k.2 * v (k.1⁻¹ * x))
  rw [site_even, project_window z hz m v f _ hi']
  have he : (Multiplicative.ofAdd (i - k.2.toAdd))⁻¹ = (Multiplicative.ofAdd i)⁻¹ * k.2 := by
    change Multiplicative.ofAdd (-(i - k.2.toAdd)) = Multiplicative.ofAdd (-i + k.2.toAdd)
    congr 1
    abel
  rw [he, map_mul]
  ring

theorem agree_zero : InteriorAgreement z hz (0 : Red BigGroup.{u}) 0 := by
  refine ⟨0, ?_⟩
  intro n m _ v f i _ x
  change (0 : ℂ) = _ * 0
  rw [mul_zero]

theorem agree_add {a c : Red BigGroup.{u}} {b d : Red Words}
    (h : InteriorAgreement z hz a b) (k : InteriorAgreement z hz c d) :
    InteriorAgreement z hz (a + c) (b + d) := by
  obtain ⟨r, h⟩ := h
  obtain ⟨s, k⟩ := k
  refine ⟨max r s, ?_⟩
  intro n m hnm v f i hi x
  change a.val _ _ + c.val _ _ = _ * (b.val v x + d.val v x)
  rw [h n m (by omega) v f i hi x, k n m (by omega) v f i hi x, mul_add]

theorem agree_smul {a : Red BigGroup.{u}} {b : Red Words}
    (h : InteriorAgreement z hz a b) (c : ℂ) :
    InteriorAgreement z hz (c • a) (c • b) := by
  obtain ⟨r, h⟩ := h
  refine ⟨r, ?_⟩
  intro n m hnm v f i hi x
  change c * (a.val _ _) = _ * (c * b.val v x)
  rw [h n m hnm v f i hi x, mul_left_comm]

end
end ThreeReflections

/-! Reduction of failure on the extension to a finite-sum norm estimate. -/

namespace ThreeReflections
open OMA.S_mo_151774
open scoped unitInterval
noncomputable section
universe u

def centralPhase (m : Multiplicative ℤ) (t : I) : ℂ :=
  Complex.exp (↑((t : ℝ) * Real.pi * m.toAdd) * Complex.I)

def arcWord : EvenPart →* C(I, Red Words) where
  toFun k := ⟨fun t => centralPhase k.2 t • reg k.1, by unfold centralPhase; fun_prop⟩
  map_one' := by
    ext t : 1
    change centralPhase 1 t • reg (1 : Words) = 1
    simp [centralPhase]
  map_mul' a b := by
    ext t : 1
    change centralPhase (a.2 * b.2) t • reg (a.1 * b.1) =
      (centralPhase a.2 t • reg a.1) * (centralPhase b.2 t • reg b.1)
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, map_mul]
    simp only [centralPhase, toAdd_mul, Int.cast_add, mul_add, Complex.ofReal_add, add_mul,
      Complex.exp_add]

set_option maxHeartbeats 700000 in
theorem failure_of_bound
    (hn : ∀ x ∈ graphSpan (B := C(I, Red Words)) (blockWord bigRep.{u}) arcWord, ‖x.2‖ ≤ ‖x.1‖) :
    ¬ HasStableRankOne BigGroup.{u} := by
  obtain ⟨E, hw, hp, ho, hm⟩ := block_extend.{u,0} (B := C(I, Red Words)) arcWord (by exact hn)
  let X : EvenPart := (FreeGroup.of true, 1)
  let Z : EvenPart := (1, Multiplicative.ofAdd 1)
  let e : I → Red BigGroup.{u} →L[ℂ] Red Words := fun t =>
    (ContinuousMap.evalCLM ℂ t).comp E
  have ew (t : I) (k : EvenPart) : e t (blockWord bigRep k) = centralPhase k.2 t • reg k.1 :=
    congrArg (fun f : C(I, Red Words) => f t) (hw k)
  have ex : e 1 (blockWord bigRep X) = reg (FreeGroup.of true) := by
    simp [ew, X, centralPhase]
  refine arc_obstruction (block_sq bigRep.{u}) (blockWord_right bigRep X)
    (blockWord_left bigRep Z) e (fun a => (E a).continuous)
    (fun t => congrArg (fun f : C(I, Red Words) => f t) hp)
    (fun t => congrArg (fun f : C(I, Red Words) => f t) ho)
    (fun t a b => congrArg (fun f : C(I, Red Words) => f t) (hm a b)) ?_ ?_ ?_ ?_
  · simp [ew, Z, centralPhase]
  · simp [ew, Z, centralPhase, Complex.exp_pi_mul_I]
  · rw [ex]; exact reg_unit _
  · rw [ex]; exact free_obstruction

end
end ThreeReflections

/-! The order-three extension fails stable rank one, in every universe. -/

namespace ThreeReflections
open OMA.S_mo_151774
open scoped unitInterval
noncomputable section
universe u v

def phaseHom (t : I) : Multiplicative ℤ →* ℂ where
  toFun m := centralPhase m t
  map_one' := by simp [centralPhase]
  map_mul' a b := by
    simp only [centralPhase, toAdd_mul, Int.cast_add, mul_add, Complex.ofReal_add, add_mul,
      Complex.exp_add]

theorem phaseHom_norm (t : I) (m : Multiplicative ℤ) : ‖phaseHom t m‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

set_option maxHeartbeats 600000 in
theorem arc_bound (x : Red BigGroup.{u} × C(I, Red Words))
    (hx : x ∈ graphSpan (B := C(I, Red Words)) (blockWord bigRep) arcWord) :
    ‖x.2‖ ≤ ‖x.1‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  apply interior_bound (phaseHom t) (phaseHom_norm t)
  unfold graphSpan at hx
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨k, rfl⟩ := ha
    exact agree_word _ _ k
  | zero => exact agree_zero _ _
  | add a b _ _ ha hb => exact agree_add _ _ ha hb
  | smul c a _ ha => exact agree_smul _ _ ha c

theorem failureG : ¬ HasStableRankOne (ULift.{u} Extension) := failure_of_bound.{u} arc_bound.{u}

theorem reduce_to_quotient (hQ : HasStableRankOne (ULift.{v} Base)) :
    ¬ (type_of% @OMA.S_mo_151774.main.{u,v}) := reduction hQ failureG

end
end ThreeReflections

/-! Simultaneous continuous evaluations of the corner on the whole unit circle. -/

namespace ThreeReflections
noncomputable section
universe u

def atCircle (z : Circle) : Multiplicative ℤ →* ℂ where
  toFun m := (z ^ m.toAdd : Circle)
  map_one' := by simp
  map_mul' a b := by rw [toAdd_mul, zpow_add, Circle.coe_mul]

theorem atCircle_norm (z : Circle) (m : Multiplicative ℤ) : ‖atCircle z m‖ = 1 :=
  Circle.norm_coe _

def circleWord : EvenPart →* C(Circle, Red Words) where
  toFun k := ⟨fun z => atCircle z k.2 • reg k.1, by
    change Continuous (fun z : Circle => (↑(z ^ k.2.toAdd : Circle) : ℂ) • reg k.1)
    have h : Continuous (fun z : Circle => z ^ k.2.toAdd) := continuous_id.zpow _
    exact (continuous_subtype_val.comp h).smul continuous_const⟩
  map_one' := by
    ext z : 1
    change atCircle z 1 • reg (1 : Words) = 1
    simp
  map_mul' k l := by
    ext z : 1
    change atCircle z (k.2 * l.2) • reg (k.1 * l.1) =
      (atCircle z k.2 • reg k.1) * (atCircle z l.2 • reg l.1)
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, map_mul, map_mul]

set_option maxHeartbeats 600000 in
theorem circle_bound (x : Red BigGroup.{u} × C(Circle, Red Words))
    (hx : x ∈ graphSpan (B := C(Circle, Red Words)) (blockWord bigRep) circleWord) :
    ‖x.2‖ ≤ ‖x.1‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro z
  apply interior_bound (atCircle z) (atCircle_norm z)
  unfold graphSpan at hx
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨k, rfl⟩ := ha
    exact agree_word _ _ k
  | zero => exact agree_zero _ _
  | add a b _ _ ha hb => exact agree_add _ _ ha hb
  | smul c a _ ha => exact agree_smul _ _ ha c

set_option maxHeartbeats 1800000 in
theorem circle_evaluation :
    ∃ E : Red BigGroup.{u} →L[ℂ] C(Circle, Red Words),
      (∀ k, E (blockWord bigRep k) = circleWord k) ∧
      E (block bigRep) = 1 ∧ E 1 = 1 ∧
      ∀ a b, E (a * block bigRep * b) = E a * E b := by
  obtain ⟨E, hw, hp, ho, hm⟩ := block_extend.{u,0} (B := C(Circle, Red Words))
    circleWord (by intro x hx; exact circle_bound.{u} x hx)
  exact ⟨E, hw, hp, ho, hm⟩

end
end ThreeReflections

/-! Normalization of the trace logarithmic derivative by integration along the gauge action. -/

namespace ThreeReflections
noncomputable section
variable {G : Type*} [Group G] (d : G →* Multiplicative ℝ)

def gaugeLinear (t : ℝ) : Red G →L[ℂ] Red G where
  toFun := gauge d t
  map_add' := map_add _
  map_smul' := gauge_smul d t
  cont := by
    exact Continuous.subtype_mk (f := fun a : Red G =>
      gaugeDiag d t * a.val * gaugeDiag d (-t)) (by fun_prop) (gauge_mem d t)

theorem gauge_add (t s : ℝ) (a : Red G) :
    gauge d (t+s) a = gauge d t (gauge d s a) := by
  induction a using red_induction with
  | closed =>
    exact isClosed_eq (gaugeLinear d (t+s)).continuous
      ((gaugeLinear d t).continuous.comp (gaugeLinear d s).continuous)
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul c x hx => rw [gauge_smul, gauge_smul, gauge_smul, hx]
  | gen g =>
    rw [gauge_reg, gauge_reg, gauge_smul, gauge_reg, smul_smul, mul_comm (phase d s g)]
    simp only [phase, add_mul, Complex.ofReal_add, Complex.exp_add]

theorem gauge_derivative_at (a : Red G) (ha : (gaugeAction d).Smooth a) (t : ℝ) :
    deriv (fun s => gauge d s a) t = gauge d t ((gaugeAction d).D a) := by
  have h : HasDerivAt (fun s => gauge d s a) ((gaugeAction d).D a) 0 :=
    DifferentiableAt.hasDerivAt ha
  have hh := ((gaugeLinear d t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  have he : (fun s => gauge d (t+s) a) = (gaugeLinear d t).restrictScalars ℝ ∘
      (fun s => gauge d s a) := funext fun s => gauge_add d t s a
  rw [← he] at hh
  have hd := hh.deriv
  rw [deriv_comp_const_add (fun s => gauge d s a), add_zero] at hd
  exact hd

def windingNumber (a : Red G) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi,
    tau G (Ring.inverse (gauge d t a) * deriv (fun s => gauge d s a) t)

theorem winding_eq {a : Red G} (ha : (gaugeAction d).Smooth a) (ua : IsUnit a) :
    windingNumber d a = (gaugeAction d).index a / Complex.I := by
  have ht (t : ℝ) : tau G (Ring.inverse (gauge d t a) * deriv (fun s => gauge d s a) t) =
      (gaugeAction d).index a := by
    have hi : Ring.inverse (gauge d t a) = gauge d t (Ring.inverse a) := by
      apply (ua.map (gauge d t)).mul_right_inj.mp
      rw [Ring.mul_inverse_cancel _ (ua.map _), ← map_mul, Ring.mul_inverse_cancel _ ua, map_one]
    rw [hi, gauge_derivative_at d a ha, ← map_mul]
    exact (gaugeAction d).fixed t _
  unfold windingNumber
  simp only [ht, intervalIntegral.integral_const, sub_zero, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem winding_mul {a b : Red G} (ha : (gaugeAction d).Smooth a)
    (hb : (gaugeAction d).Smooth b) (ua : IsUnit a) (ub : IsUnit b) :
    windingNumber d (a * b) = windingNumber d a + windingNumber d b := by
  rw [winding_eq d ((gaugeAction d).smooth_mul ha hb) (ua.mul ub),
    (gaugeAction d).index_mul ha hb ua ub, add_div, winding_eq d ha ua, winding_eq d hb ub]

theorem winding_zero {a : Red G} (ha : (gaugeAction d).Smooth a) (h : ‖a - 1‖ < 1) :
    windingNumber d a = 0 := by
  have hs : ‖1 - a‖ < 1 := (norm_sub_rev (1 : Red G) a).trans_lt h
  have hu := isUnit_one_sub_of_norm_lt_one hs
  rw [sub_sub_cancel] at hu
  rw [winding_eq d ha hu, (gaugeAction d).index_small ha hs, zero_div]

theorem winding_reg (g : G) :
    windingNumber d (reg g) = (↑(d g).toAdd : ℂ) := by
  have hs : (gaugeAction d).Smooth (reg g) := (gauge_deriv d g).differentiableAt
  rw [winding_eq d hs (reg_unit g), gauge_index, mul_div_cancel_right₀ _ Complex.I_ne_zero]

theorem winding_generator : windingNumber exponentX (reg (FreeGroup.of true)) = 1 := by
  rw [winding_reg]
  simp [exponentX]

end
end ThreeReflections

/-! Adjoint stability and the character projection on the regular representation. -/

namespace ThreeReflections
open OMA.S_mo_151774
open scoped ComplexConjugate
noncomputable section
variable {G : Type*} [Group G]

theorem shift_star (g : G) : star (shift g) = shift g⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp only [shift_apply, inv_inv]
  rw [← (Equiv.mulLeft g).tsum_eq (fun i => inner ℂ (x i) (y (g⁻¹ * i)))]
  simp

theorem red_adjoint (a : Red G) : star a.val ∈ reducedGroupAlgebra G := by
  induction a using red_induction with
  | closed =>
    have hc : IsClosed (reducedGroupAlgebra G : Set (Op G)) := by
      rw [red_eq]; exact isClosed_closure
    exact hc.preimage (continuous_star.comp continuous_subtype_val)
  | zero =>
    change star (0 : Op G) ∈ reducedGroupAlgebra G
    simp
  | gen g =>
    change star (shift g) ∈ reducedGroupAlgebra G
    rw [shift_star]
    exact (reg g⁻¹).property
  | add a b ha hb =>
    change star (a.val + b.val) ∈ reducedGroupAlgebra G
    rw [star_add]
    exact (reducedGroupAlgebra G).add_mem ha hb
  | smul c a ha =>
    change star (c • a.val) ∈ reducedGroupAlgebra G
    rw [star_smul]
    exact (reducedGroupAlgebra G).smul_mem ha _

def reducedStar (G : Type*) [Group G] : StarSubalgebra ℂ (Op G) where
  toSubalgebra := reducedGroupAlgebra G
  star_mem' := fun {a} ha => red_adjoint (G := G) ⟨a, ha⟩

theorem chi_star (f : Three) : star (chi f) = chi f⁻¹ := by
  apply ((Group.isUnit f).map chi).mul_right_inj.mp
  rw [← map_mul, mul_inv_cancel, map_one, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, chi_norm]
  simp

universe u

theorem block_star : star (block bigRep.{u}).val = (block bigRep.{u}).val := by
  let F : Three → Op BigGroup.{u} := fun f =>
    chi f⁻¹ • shift (ULift.up (SemidirectProduct.inl f : Extension))
  have he : (block bigRep.{u}).val = (3 : ℂ)⁻¹ • ∑ f : Three, F f := by
    change (reducedGroupAlgebra BigGroup.{u}).val (charProj (kernelRep bigRep)) = _
    rw [charProj, map_smul, map_sum]
    congr 1
  have hs (f : Three) : star (F f) = F f⁻¹ := by
    dsimp [F]
    rw [star_smul, chi_star, shift_star, map_inv (SemidirectProduct.inl : Three →* Extension)]
    rfl
  rw [he, star_smul, star_sum]
  simp only [hs, star_inv₀, star_ofNat]
  exact congrArg ((3 : ℂ)⁻¹ • ·) (Equiv.sum_comp (Equiv.inv Three) F)

end
end ThreeReflections

/-! Faithfulness of the identity coefficient trace on the reduced group algebra. -/

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
variable {G : Type*} [Group G]

def traceNorm (a : Red G) : ℝ := ‖a.val (deltaOne G)‖

theorem traceNorm_bound (a : Red G) : traceNorm a ≤ ‖a‖ := by
  have h := a.val.le_opNorm (deltaOne G)
  rw [deltaOne_norm, mul_one] at h
  exact h

theorem tau_inner (a : Red G) :
    tau G a = inner ℂ (deltaOne G) (a.val (deltaOne G)) := by
  classical
  change a.val (deltaOne G) 1 = _
  conv_rhs => lhs; unfold deltaOne
  rw [lp.inner_single_left]
  simp

theorem right_comm (a : Red G) (g : G) :
    a.val * permute (Equiv.mulRight g) = permute (Equiv.mulRight g) * a.val := by
  induction a using red_induction with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | zero =>
    change (0 : Op G) * _ = _ * 0
    simp
  | gen x =>
    refine ContinuousLinearMap.ext fun f => lp.ext (funext fun y => ?_)
    change f (x⁻¹ * y * g) = f (x⁻¹ * (y * g))
    rw [mul_assoc]
  | add x y hx hy =>
    change (x.val + y.val) * _ = _ * (x.val + y.val)
    rw [add_mul, mul_add, hx, hy]
  | smul c x hx =>
    change (c • x.val) * _ = _ * (c • x.val)
    rw [smul_mul_assoc, mul_smul_comm, hx]

theorem traceNorm_zero_iff (a : Red G) : traceNorm a = 0 ↔ a = 0 := by
  classical
  unfold traceNorm
  rw [norm_eq_zero]
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  apply Subtype.ext
  change a.val = (0 : Op G)
  apply lp.ext_continuousLinearMap (by norm_num)
  intro g
  have hd : (lp.single 2 g (1 : ℂ) : Hilbert G) =
      permute (Equiv.mulRight g⁻¹) (deltaOne G) := by
    refine lp.ext (funext fun x => ?_)
    change (lp.single 2 g (1 : ℂ) : Hilbert G) x = deltaOne G (x * g⁻¹)
    rw [deltaOne_apply, lp.single_apply]
    by_cases hx : x = g
    · simp [hx]
    · rw [Pi.single_eq_of_ne hx, if_neg (mt eq_of_mul_inv_eq_one hx)]
  have hz : a.val (lp.single 2 g (1 : ℂ)) = 0 := by
    rw [hd]
    change (a.val * permute (Equiv.mulRight g⁻¹)) (deltaOne G) = 0
    rw [right_comm]
    change permute (Equiv.mulRight g⁻¹) (a.val (deltaOne G)) = 0
    rw [h, map_zero]
  refine ContinuousLinearMap.ext fun c => ?_
  change a.val (lp.single 2 g c) = 0
  rw [show c = c • (1 : ℂ) from (mul_one c).symm]
  simp only [lp.single_smul, map_smul, hz, smul_zero]

end
end ThreeReflections

/-! Triangular inversion inside a closed subalgebra, for the word-cone argument. -/

namespace ThreeReflections
open OMA.S_mo_151774
open scoped unitInterval
open Topology Filter
noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

omit [CompleteSpace A] in
theorem swap_unit (x y : A) : IsUnit (1 - x * y) ↔ IsUnit (1 - y * x) := by
  simpa only [spectrum.mem_iff, Units.val_one, map_one, not_iff_not] using
    (spectrum.unit_mem_mul_comm (a := x) (b := y) (r := (1 : ℂˣ)))

theorem triangular_unit {p x : A} (h : (1 - p) * x * p = 0)
    (hp : ‖x * p‖ < 1) (hq : ‖(1 - p) * x‖ < 1) : IsUnit (1 - x) := by
  have hu := ((swap_unit x (1 - p)).mpr (isUnit_one_sub_of_norm_lt_one hq)).mul
    (isUnit_one_sub_of_norm_lt_one hp)
  have he : (1 - x * (1 - p)) * (1 - x * p) = 1 - x := by
    rw [mul_sub, mul_one, sub_mul, one_mul, mul_assoc x (1 - p),
      ← mul_assoc (1 - p), h, mul_zero, sub_zero, sub_sub, ← mul_add, sub_add_cancel, mul_one]
  rwa [he] at hu

theorem subalgebra_unit_path (S : Subalgebra ℂ A) [IsClosed (S : Set A)]
    (f : I → S) (hf : Continuous f) (hi : IsUnit (f 0))
    (hu : ∀ t, IsUnit (f t).val) : IsUnit (f 1) := by
  have hS : CompleteSpace S := IsClosed.completeSpace_coe (s := (S : Set A))
  have hc : closure {x : S | IsUnit x} ∩ Set.range f ⊆ {x : S | IsUnit x} := by
    rintro _ ⟨hx, t, rfl⟩
    exact Subalgebra.isUnit_of_isUnit_val_of_eventually (𝕜 := ℂ) S (hu t)
      nhdsWithin_le_nhds self_mem_nhdsWithin (mem_closure_iff_nhdsWithin_neBot.mp hx)
  exact (isPreconnected_range hf).subset_of_closure_inter_subset Units.isOpen
    ⟨f 0, Set.mem_range_self _, hi⟩ hc (Set.mem_range_self 1)

theorem triangular_subalgebra (S : Subalgebra ℂ A) [IsClosed (S : Set A)]
    (x : S) (p : A) (h : (1 - p) * x.val * p = 0)
    (hp : ‖x.val * p‖ < 1) (hq : ‖(1 - p) * x.val‖ < 1) : IsUnit (1 - x) := by
  let f : I → S := fun t => 1 - ((t : ℝ) : ℂ) • x
  have h₁ : f 1 = 1 - x := by simp [f]
  rw [← h₁]
  apply subalgebra_unit_path S f (by unfold f; fun_prop) (by simp [f])
  intro t
  have hb (y : A) (hy : ‖y‖ < 1) : ‖((t : ℝ) : ℂ) • y‖ < 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.property.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t.property.2) hy
  change IsUnit (1 - ((t : ℝ) : ℂ) • x.val)
  apply triangular_unit (p := p)
  · rw [mul_smul_comm, smul_mul_assoc, h, smul_zero]
  · rw [smul_mul_assoc]; exact hb _ hp
  · rw [mul_smul_comm]; exact hb _ hq

variable {G : Type*} [Group G]

theorem shift_norm_le (g : G) : ‖shift g‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul, lp.norm_eq_tsum_rpow two_pos_real, lp.norm_eq_tsum_rpow two_pos_real f]
  exact le_of_eq (congrArg (fun t : ℝ => t ^ (1 / (2 : ENNReal).toReal))
    ((Equiv.mulLeft g⁻¹).tsum_eq (fun x => ‖f x‖ ^ (2 : ENNReal).toReal)))

theorem cone_perturbation (b : Red G) (w : G) (p r : Op G)
    (hq : ‖1 - p‖ ≤ 1) (hw : (1 - p) * shift w = (1 - p) * shift w * r)
    (hz : r * b.val * p = 0) (hl : ‖b.val * p‖ < 1) (hr : ‖r * b.val‖ < 1) :
    IsUnit (b + reg w⁻¹) := by
  have hc : IsClosed (reducedGroupAlgebra G : Set (Op G)) := by
    rw [red_eq]; exact isClosed_closure
  have hx : (1 - p) * (shift w * b.val) = ((1 - p) * shift w) * (r * b.val) := by
    rw [← mul_assoc, ← mul_assoc, ← hw]
  have hu : IsUnit (1 - -(reg w * b)) := by
    apply triangular_subalgebra (reducedGroupAlgebra G) _ p
    · change (1 - p) * -(shift w * b.val) * p = 0
      rw [mul_neg, neg_mul, hx, mul_assoc, hz, mul_zero, neg_zero]
    · change ‖-(shift w * b.val) * p‖ < 1
      rw [neg_mul, norm_neg, mul_assoc]
      exact lt_of_le_of_lt ((norm_mul_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (shift_norm_le w))) hl
    · change ‖(1 - p) * -(shift w * b.val)‖ < 1
      rw [mul_neg, norm_neg, hx]
      have hq' : ‖(1 - p) * shift w‖ ≤ 1 := (norm_mul_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (shift_norm_le w)).trans hq)
      exact lt_of_le_of_lt ((norm_mul_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hq')) hr
  have hy := ((Group.isUnit w⁻¹).map reg).mul hu
  rwa [sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one,
    one_mul, add_comm] at hy

end
end ThreeReflections

/-! Passing from cone estimates for finite sums to the open trace-norm ball. -/

namespace ThreeReflections
noncomputable section
variable {G : Type*} [Group G]

def polynomials (G : Type*) [Group G] : Submodule ℂ (Red G) :=
  Submodule.span ℂ (Set.range reg)

theorem dense_polynomials : Dense (polynomials G : Set (Red G)) := by
  intro a
  change a ∈ (polynomials G).topologicalClosure
  induction a using red_induction with
  | closed => exact (polynomials G).isClosed_topologicalClosure
  | zero => exact Submodule.zero_mem _
  | gen g => exact subset_closure (Submodule.subset_span (Set.mem_range_self g))
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | smul c x hx => exact Submodule.smul_mem _ c hx

theorem traceNorm_continuous : Continuous (traceNorm (G := G)) := by
  unfold traceNorm
  fun_prop

theorem traceNorm_smul (c : ℂ) (a : Red G) : traceNorm (c • a) = ‖c‖ * traceNorm a :=
  norm_smul c (a.val (deltaOne G))

theorem approximation_of_cones
    (cones : ∀ a ∈ polynomials G, ∃ (w : G) (p r : Op G),
      ‖1 - p‖ ≤ 1 ∧ (1 - p) * shift w = (1 - p) * shift w * r ∧
      r * a.val * p = 0 ∧ ‖a.val * p‖ ≤ traceNorm a ∧ ‖r * a.val‖ ≤ traceNorm a)
    (b : Red G) (hb : traceNorm b < 1) :
    ∃ y : Red G, IsUnit y ∧ ‖y - b‖ < 1 := by
  obtain ⟨ρ, hρ, h₁⟩ := exists_between hb
  have hpos : 0 < ρ := (norm_nonneg _ : 0 ≤ traceNorm b).trans_lt hρ
  let c : ℂ := ρ
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hn : ‖c‖ = ρ := by rw [show c = (ρ : ℂ) from rfl, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hpos]
  have hu : IsOpen {a : Red G | traceNorm a < 1 ∧ ‖c • a - b‖ < 1 - ρ} :=
    (isOpen_lt traceNorm_continuous continuous_const).inter
      (isOpen_lt (show Continuous (fun a : Red G => ‖c • a - b‖) by fun_prop) continuous_const)
  have hm : c⁻¹ • b ∈ {a : Red G | traceNorm a < 1 ∧ ‖c • a - b‖ < 1 - ρ} := by
    constructor
    · rw [traceNorm_smul, norm_inv, hn, inv_mul_lt_iff₀ hpos, mul_one]
      exact hρ
    · rw [smul_inv_smul₀ hc, sub_self]
      change ‖(0 : Op G)‖ < 1 - ρ
      rw [norm_zero]
      exact sub_pos.mpr h₁
  obtain ⟨a, ha, ha₁, ha₂⟩ := dense_polynomials.exists_mem_open hu ⟨_, hm⟩
  obtain ⟨w, p, r, hq, hw, hz, hl, hr⟩ := cones a ha
  have hv := cone_perturbation a w p r hq hw hz (hl.trans_lt ha₁) (hr.trans_lt ha₁)
  refine ⟨c • (a + reg w⁻¹), ?_, ?_⟩
  · rw [Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr hc).map (algebraMap ℂ (Red G))).mul hv
  rw [smul_add, add_sub_right_comm]
  have hw' : ‖reg w⁻¹‖ ≤ 1 := shift_norm_le _
  have ht : ‖c • reg w⁻¹‖ ≤ ρ := by
    change ‖c • shift w⁻¹‖ ≤ ρ
    rw [norm_smul, hn]
    exact mul_le_of_le_one_right hpos.le hw'
  have hsum := add_lt_add_of_lt_of_le ha₂ ht
  rw [sub_add_cancel] at hsum
  exact (norm_add_le (c • a - b) (c • reg w⁻¹)).trans_lt hsum

end
end ThreeReflections

namespace ThreeReflections
open FreeGroup

abbrev Letters := List (Bool × Bool)

theorem marker_protected (l : Letters) (b : Bool) (t : Letters) (n : ℕ)
    (hn : l.length < n) (ht : reduce (List.replicate n (true, b) ++ t) =
      List.replicate n (true, b) ++ t) :
    ∃ u : Letters, u.length ≤ 2 * l.length ∧
      reduce (l ++ (List.replicate n (true, b) ++ t)) =
        u ++ (List.replicate (n - l.length) (true, b) ++ t) := by
  induction l with
  | nil => exact ⟨[], by simp, ht⟩
  | cons a l ih =>
    simp only [List.length_cons] at hn ⊢
    obtain ⟨u, hu, he⟩ := ih (by omega)
    rw [List.cons_append, reduce.cons, he, show n - l.length = n - (l.length + 1) + 1 by omega,
      List.replicate_succ, List.cons_append]
    cases u with
    | nil =>
      simp only [List.nil_append]
      split
      · exact ⟨[], by simp, rfl⟩
      · exact ⟨[a, (true, b)], by simp, rfl⟩
    | cons x xs =>
      simp only [List.cons_append]
      simp only [List.length_cons] at hu
      split
      · refine ⟨xs ++ [(true, b)], ?_, by simp⟩
        simp; omega
      · refine ⟨a :: x :: (xs ++ [(true, b)]), ?_, by simp⟩
        simp; omega

theorem marker_unique {n m : ℕ} {b c d e : Bool} {l r : Letters}
    (h : List.replicate n (true,b) ++ (false,d) :: l =
      List.replicate m (true,c) ++ (false,e) :: r) : d = e ∧ l = r := by
  induction n generalizing m with
  | zero => cases m <;> simp [List.replicate_succ] at h; exact h
  | succ n ih =>
    cases m with
    | zero => simp [List.replicate_succ] at h
    | succ m =>
      rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append,
        List.cons.injEq] at h
      exact ih h.2

theorem marker_match {l t r : Letters} {n : ℕ} {b c : Bool}
    (hn : 2 * l.length < n)
    (ht : IsReduced (List.replicate n (true,b) ++ (false,b) :: t))
    (he : reduce (l ++ (List.replicate n (true,b) ++ (false,b) :: t)) =
      List.replicate n (true,c) ++ (false,c) :: r) : b = c ∧ t = r := by
  obtain ⟨u, hu, h⟩ := marker_protected l b ((false,b) :: t) n (by omega) ht.reduce_eq
  rw [h, show n = u.length + (n - u.length) by omega, List.replicate_add u.length,
    List.append_assoc] at he
  exact marker_unique (List.append_inj he (by simp)).2

end ThreeReflections

namespace ThreeReflections
open FreeGroup

def invertLetter (a : Bool × Bool) : Bool × Bool := (a.1, !a.2)

theorem flip_word (x : Words) :
    (flipLetters x).toWord = x.toWord.map invertLetter := by
  have hm (l : Letters) : flipLetters (mk l) = mk (l.map invertLetter) := by
    induction l with
    | nil => exact _root_.map_one flipLetters
    | cons a l ih =>
      have hs : flipLetters (mk [a]) = mk [invertLetter a] := by
        rcases a with ⟨i, _ | _⟩
        · change flipLetters (of i)⁻¹ = of i
          simp [flipLetters]
        · change flipLetters (of i) = (of i)⁻¹
          simp [flipLetters]
      exact (show flipLetters (mk [a] * mk l) = mk [invertLetter a] * mk (l.map invertLetter)
        by rw [_root_.map_mul, hs, ih])
  have hr (l : Letters) (h : IsReduced l) : IsReduced (l.map invertLetter) := by
    induction l with
    | nil => exact IsReduced.nil
    | cons a l ih =>
      cases l with
      | nil => exact IsReduced.singleton
      | cons b l =>
        rw [isReduced_cons_cons] at h
        rw [List.map_cons, List.map_cons, isReduced_cons_cons]
        exact ⟨fun hab => congrArg Bool.not (h.1 hab), ih h.2⟩
  conv_lhs => rw [← mk_toWord (x := x), hm, toWord_mk]
  exact (hr _ isReduced_toWord).reduce_eq

def marked (n : ℕ) (g : Reflections) : Prop :=
  ∃ l : Letters, g.left.toWord = List.replicate n (true,true) ++ (false,true) :: l

theorem marked_separated {n : ℕ} {g x : Reflections}
    (hn : 2 * g.left.toWord.length < n) (hx : marked n x) (hg : marked n (g * x)) : g = 1 := by
  obtain ⟨l, hl⟩ := hx
  obtain ⟨r, hr⟩ := hg
  rw [SemidirectProduct.mul_left] at hr
  by_cases he : g.right = 1
  · rw [he, _root_.map_one, MulAut.one_apply] at hr
    have ht := isReduced_toWord (x := x.left)
    rw [hl] at ht
    have hm := hr
    rw [toWord_mul, hl] at hm
    have heq := (marker_match hn ht hm).2
    rw [← heq, ← hl, toWord_inj] at hr
    exact SemidirectProduct.ext (mul_right_cancel (hr.trans (one_mul x.left).symm)) he
  · have hf : action reflection flip_twice g.right = reflection := if_neg he
    rw [hf] at hr
    change (g.left * flipLetters x.left).toWord = _ at hr
    have ht := isReduced_toWord (x := flipLetters x.left)
    rw [toWord_mul] at hr
    simp only [flip_word, hl, List.map_append, List.map_replicate, List.map_cons,
      invertLetter, Bool.not_true] at ht hr
    exact absurd (marker_match hn ht hr).1 (by decide)

def begins (b : Bool) (x : Words) : Prop := ∃ l, x.toWord = (true,b) :: l

def marker (n : ℕ) : Reflections :=
  SemidirectProduct.inl (of true ^ n * of false)

def cone (n : ℕ) (b : Bool) : Set Reflections :=
  {x | begins b ((marker n)⁻¹ * x).left}

theorem cone_marked {n : ℕ} {b : Bool} {x : Reflections} (hx : x ∈ cone n b) : marked n x := by
  let y := ((marker n)⁻¹ * x).left
  obtain ⟨l, hl⟩ : begins b y := hx
  have hy : x.left = of true ^ n * (of false * y) := by
    have h : x = marker n * ((marker n)⁻¹ * x) := (mul_inv_cancel_left _ _).symm
    exact (congrArg SemidirectProduct.left h).trans (by
      rw [SemidirectProduct.mul_left, marker, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, _root_.map_one, MulAut.one_apply, mul_assoc]; rfl)
  refine ⟨(true,b) :: l, ?_⟩
  have hz : (of false * y).toWord = (false,true) :: (true,b) :: l := by
    rw [toWord_mul, toWord_of, List.singleton_append, reduce.cons, reduce_toWord, hl]
    rfl
  rw [hy, toWord_mul, toWord_of_pow, hz]
  apply IsReduced.reduce_eq
  have ht := isReduced_toWord (x := of false * y)
  rw [hz] at ht
  clear hy
  generalize n = k
  induction k with
  | zero => exact ht
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    cases k with
    | zero => exact isReduced_cons_cons.mpr ⟨by simp, ih⟩
    | succ k =>
      rw [List.replicate_succ, List.cons_append] at ih ⊢
      exact isReduced_cons_cons.mpr ⟨by simp, ih⟩

end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
variable {G : Type*} [Group G]

open scoped Classical
def mask (s : Set G) : Op G :=
  LinearMap.mkContinuous
    (show Hilbert G →ₗ[ℂ] Hilbert G from
      { toFun := fun f => ⟨fun x => if x ∈ s then f x else 0, (lp.memℓp f).mono' (by
          intro x; split <;> simp)⟩
        map_add' := fun f g => lp.ext (funext fun x => by
          change (if x ∈ s then f x + g x else 0) =
            (if x ∈ s then f x else 0) + (if x ∈ s then g x else 0)
          split <;> simp)
        map_smul' := fun c f => lp.ext (funext fun x => by
          change (if x ∈ s then c * f x else 0) = c * (if x ∈ s then f x else 0)
          split <;> simp) }) 1 (by
    intro f
    rw [one_mul]
    apply lp.norm_mono (by norm_num)
    intro x
    change ‖if x ∈ s then f x else 0‖ ≤ ‖f x‖
    split <;> simp)

omit [Group G] in
theorem mask_apply (s : Set G) (f : Hilbert G) (x : G) :
    mask s f x = if x ∈ s then f x else 0 := rfl

omit [Group G] in
theorem mask_norm (s : Set G) : ‖mask s‖ ≤ 1 := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply lp.norm_mono (by norm_num)
  intro x
  rw [mask_apply]
  split <;> simp

omit [Group G] in
theorem mask_compl (s : Set G) : 1 - mask s = mask sᶜ := by
  classical
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun x => ?_)
  change f x - mask s f x = mask sᶜ f x
  by_cases h : x ∈ s <;> simp [mask_apply, h]

omit [Group G] in
theorem mask_star (s : Set G) : star (mask s) = mask s := by
  classical
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro x
  by_cases h : x ∈ s <;> simp [mask_apply, h]

omit [Group G] in
theorem mask_sq (s : Set G) : mask s * mask s = mask s := by
  classical
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun x => ?_)
  change mask s (mask s f) x = mask s f x
  by_cases h : x ∈ s <;> simp [mask_apply, h]

theorem mask_zero (s t : Set G) (g : G) (h : ∀ x ∈ t, g * x ∉ s) :
    mask s * shift g * mask t = 0 := by
  classical
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun x => ?_)
  change mask s (shift g (mask t f)) x = 0
  rw [mask_apply, shift_apply, mask_apply]
  split
  · split
    · exact (h _ ‹g⁻¹ * x ∈ t› (by rwa [mul_inv_cancel_left])).elim
    · rfl
  · rfl

theorem mask_move (s t : Set G) (g : G) (h : ∀ x ∉ s, g⁻¹ * x ∈ t) :
    (1 - mask s) * shift g = (1 - mask s) * shift g * mask t := by
  classical
  rw [mask_compl]
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun x => ?_)
  change mask sᶜ (shift g f) x = mask sᶜ (shift g (mask t f)) x
  by_cases hx : x ∈ s
  · simp [mask_apply, hx]
  · simp [mask_apply, shift_apply, hx, h x hx]

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
variable {G : Type*} [Group G]

def dagger (a : Red G) : Red G := ⟨star a.val, red_adjoint a⟩

theorem dagger_val (a : Red G) : (dagger a).val = star a.val := rfl

theorem trace_square (a : Red G) : tau G (dagger a * a) = (traceNorm a : ℂ) ^ 2 := by
  rw [tau_inner]
  change inner ℂ (deltaOne G) (star a.val (a.val (deltaOne G))) = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  rfl

omit [Group G] in
theorem norm_compressed {a : Op G} {s : Set G} {c : ℝ} (hc : 0 ≤ c)
    (h : mask s * (star a * a) * mask s = (c : ℂ) ^ 2 • mask s) :
    ‖a * mask s‖ ≤ c := by
  have he : ‖a * mask s‖ * ‖a * mask s‖ ≤ c ^ 2 := by
    rw [← CStarRing.norm_star_mul_self, star_mul, mask_star, ← mul_assoc,
      mul_assoc (mask s) (star a) a, h, norm_smul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_of_le_one_right (sq_nonneg _) (mask_norm s)
  nlinarith

theorem poly_dagger (a : Red G) (h : a ∈ polynomials G) : dagger a ∈ polynomials G := by
  unfold polynomials at *
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    rw [show dagger (reg g) = reg g⁻¹ from Subtype.ext (shift_star g)]
    exact Submodule.subset_span (Set.mem_range_self _)
  | zero =>
    rw [show dagger (0 : Red G) = 0 from Subtype.ext (star_zero _)]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [show dagger (x + y) = dagger x + dagger y from Subtype.ext (star_add x.val y.val)]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [show dagger (c • x) = star c • dagger x from Subtype.ext (star_smul c x.val)]
    exact Submodule.smul_mem _ _ hx

theorem poly_mul (a b : Red G) (ha : a ∈ polynomials G) (hb : b ∈ polynomials G) :
    a * b ∈ polynomials G := by
  unfold polynomials at *
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      rw [← map_mul]
      exact Submodule.subset_span (Set.mem_range_self _)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

end
end ThreeReflections

namespace ThreeReflections
open FreeGroup

theorem begins_mul {y : Words} (hy : ¬ begins false y) : begins true (of true * y) := by
  refine ⟨y.toWord, ?_⟩
  rw [toWord_mul, toWord_of, List.singleton_append, reduce.cons, reduce_toWord]
  cases h : y.toWord with
  | nil => rfl
  | cons a l =>
    rcases a with ⟨_ | _, _ | _⟩
    · rfl
    · rfl
    · exact (hy ⟨_, h⟩).elim
    · rfl

def mover (n : ℕ) : Reflections :=
  marker n * SemidirectProduct.inl (of true) * (marker n)⁻¹

theorem mover_cone {n : ℕ} {x : Reflections} (hx : x ∉ cone n false) :
    mover n * x ∈ cone n true := by
  change begins true ((marker n)⁻¹ * (mover n * x)).left
  rw [mover, mul_assoc, mul_assoc, inv_mul_cancel_left, SemidirectProduct.mul_left,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl, _root_.map_one, MulAut.one_apply]
  exact begins_mul hx

theorem cone_disjoint {n : ℕ} {x : Reflections} (h : x ∈ cone n true) :
    x ∉ cone n false := by
  obtain ⟨l, hl⟩ := h
  rintro ⟨r, hr⟩
  rw [hl] at hr
  simp at hr

theorem mover_shift {n : ℕ} {x : Reflections} (hx : x ∉ cone n true) :
    (mover n)⁻¹ * x ∈ cone n false := by
  by_contra hy
  have h := mover_cone hy
  rw [mul_inv_cancel_left] at h
  exact hx h

end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774 Filter
noncomputable section

def compresses (a : Red Reflections) (n : ℕ) : Prop :=
  ∀ b c, mask (cone n b) * a.val * mask (cone n c) =
    tau Reflections a • (mask (cone n b) * mask (cone n c))

theorem compresses_eventually (a : Red Reflections) (ha : a ∈ polynomials Reflections) :
    ∀ᶠ n in atTop, compresses a n := by
  classical
  unfold polynomials at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    filter_upwards [eventually_gt_atTop (2 * g.left.toWord.length)] with n hn
    intro b c
    rw [tau_reg]
    change mask _ * shift g * mask _ = _
    by_cases hg : g = 1
    · simp [hg]
    rw [if_neg hg, zero_smul]
    exact mask_zero _ _ _ fun y hy hz => hg (marked_separated hn (cone_marked hy)
      (cone_marked hz))
  | zero =>
    apply Eventually.of_forall
    intro n b c
    change _ * (0 : Op Reflections) * _ = _
    rw [map_zero, zero_smul, mul_zero, zero_mul]
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy] with n hn hm
    intro b c
    change _ * (x.val + y.val) * _ = _
    rw [map_add, add_smul, mul_add, add_mul, hn b c, hm b c]
  | smul z x _ hx =>
    filter_upwards [hx] with n hn
    intro b c
    change _ * (z • x.val) * _ = _
    rw [map_smul, mul_smul_comm, smul_mul_assoc, hn b c, smul_smul, smul_eq_mul]

theorem cone_estimates (a : Red Reflections) (ha : a ∈ polynomials Reflections) :
    ∃ (w : Reflections) (p r : Op Reflections),
      ‖1 - p‖ ≤ 1 ∧ (1 - p) * shift w = (1 - p) * shift w * r ∧
      r * a.val * p = 0 ∧ ‖a.val * p‖ ≤ traceNorm a ∧ ‖r * a.val‖ ≤ traceNorm a := by
  have hd := poly_dagger a ha
  obtain ⟨n, h, hl, hr⟩ := ((compresses_eventually a ha).and
    ((compresses_eventually _ (poly_mul _ _ hd ha)).and
      (compresses_eventually _ (poly_mul _ _ ha hd)))).exists
  refine ⟨mover n, mask (cone n true), mask (cone n false), ?_, ?_, ?_, ?_, ?_⟩
  · rw [mask_compl]; exact mask_norm _
  · exact mask_move _ _ _ fun _ hx => mover_shift hx
  · have hz : mask (cone n false) * mask (cone n true) = 0 := by
      simpa using mask_zero (cone n false) (cone n true) 1
        (fun x hx => by rw [one_mul]; exact cone_disjoint hx)
    rw [h, hz, smul_zero]
  · apply norm_compressed (norm_nonneg _)
    have he := hl true true
    rw [mask_sq, trace_square] at he
    exact he
  · rw [← norm_star, star_mul, mask_star]
    apply norm_compressed (norm_nonneg _)
    rw [star_star]
    have he := hr false false
    rw [mask_sq, tau_comm, trace_square] at he
    exact he

theorem trace_ball (a : Red Reflections) (ha : traceNorm a < 1) :
    ∃ y : Red Reflections, IsUnit y ∧ ‖y - a‖ < 1 :=
  approximation_of_cones cone_estimates a ha

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
variable {G : Type*} [Group G]

theorem contraction_trace_one (a : Red G) (ha : ‖a‖ ≤ 1) (ht : tau G a = 1) :
    a = 1 := by
  have h := traceNorm_bound a |>.trans ha
  unfold traceNorm at h
  rw [tau_inner] at ht
  have h₁ : ‖deltaOne G - a.val (deltaOne G)‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), ht, RCLike.one_re, deltaOne_norm]
    have hn := norm_nonneg (a.val (deltaOne G))
    have hz := sq_nonneg ‖deltaOne G - a.val (deltaOne G)‖
    rw [norm_sub_sq (𝕜 := ℂ), ht, RCLike.one_re, deltaOne_norm] at hz
    nlinarith
  have hz : 1 - a = 0 := (traceNorm_zero_iff _).mp (sq_eq_zero_iff.mp h₁)
  exact (sub_eq_zero.mp hz).symm

set_option maxHeartbeats 500000 in
theorem strict_trace (a : Red G) (ha : ‖a‖ ≤ 1) (hu : ¬ IsUnit a) :
    traceNorm a < 1 := by
  apply lt_of_le_of_ne ((traceNorm_bound a).trans ha)
  intro h
  have hd : ‖dagger a‖ ≤ 1 := by
    change ‖star a.val‖ ≤ 1
    exact (ContinuousLinearMap.adjoint.norm_map a.val).trans_le ha
  have ht : tau G (dagger a * a) = 1 := by rw [trace_square, h]; simp
  have hl := contraction_trace_one (dagger a * a) ((norm_mul_le (dagger a) a).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ha).trans hd)) ht
  have hr := contraction_trace_one (a * dagger a) ((norm_mul_le a (dagger a)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hd).trans ha)) ((tau_comm _ _).trans ht)
  exact hu ⟨⟨a, dagger a, hr, hl⟩, rfl⟩

theorem trace_correction
    (ball : ∀ a : Red G, traceNorm a < 1 → ∃ y : Red G, IsUnit y ∧ ‖y - a‖ < 1)
    (b : Red G) (hb : ‖b‖ ≤ 1) (k : Red G) (hk : dagger b * b * k = k) :
    ∃ v : Red G, IsUnit v ∧ v * k = b * k := by
  by_cases h : IsUnit b
  · exact ⟨b, h, rfl⟩
  obtain ⟨y, hy, he⟩ := ball b (strict_trace b hb h)
  have hd : ‖dagger b‖ ≤ 1 := by
    change ‖star b.val‖ ≤ 1
    exact (ContinuousLinearMap.adjoint.norm_map b.val).trans_le hb
  have hz : IsUnit (1 - (b - y) * dagger b) := by
    apply isUnit_one_sub_of_norm_lt_one
    apply lt_of_le_of_lt ((norm_mul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hd))
    rwa [norm_sub_rev]
  refine ⟨↑(hz.unit⁻¹) * y, hz.unit⁻¹.isUnit.mul hy, ?_⟩
  apply hz.mul_right_inj.mp
  rw [← mul_assoc, ← mul_assoc, IsUnit.mul_val_inv, one_mul, ← mul_assoc, sub_mul,
    one_mul, mul_assoc (b - y), sub_mul, mul_assoc (b - y), hk, sub_mul, sub_sub_cancel]

end
end ThreeReflections

namespace ThreeReflections
open Filter Topology
noncomputable section
variable {A : Type*} [CStarAlgebra A]

theorem cut_inequality (x t : ℝ) (hx : 0 ≤ x) (ht : 0 < t) :
    ‖(max t (Real.sqrt x))⁻¹ * x * (max t (Real.sqrt x))⁻¹‖ ≤ 1 := by
  have hp : 0 < max t (Real.sqrt x) := ht.trans_le (le_max_left _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_eq_div,
    ← div_eq_mul_inv, div_le_iff₀ hp, div_le_iff₀ hp, one_mul]
  nlinarith [Real.sq_sqrt hx, le_max_right t (Real.sqrt x), Real.sqrt_nonneg x]

theorem cut_identity (x t : ℝ) (ht : 0 < t) :
    (max t (Real.sqrt x))⁻¹ * x * (max t (Real.sqrt x))⁻¹ * (max t (Real.sqrt x) - t) =
    max t (Real.sqrt x) - t := by
  rcases le_total (Real.sqrt x) t with h|h
  · simp [max_eq_left h]
  rw [max_eq_right h]
  have hp := ht.trans_le h
  have hx := Real.sqrt_pos.mp hp
  have he : (Real.sqrt x)⁻¹ * x * (Real.sqrt x)⁻¹ = 1 := by
    field_simp
    nlinarith [Real.sq_sqrt hx.le]
  rw [he, one_mul]

set_option maxHeartbeats 800000 in
theorem spectral_cut (a : A) {t : ℝ} (ht : 0 < t) :
    ∃ b k : A, ‖b‖ ≤ 1 ∧ star b * b * k = k ∧ ‖a - b * k‖ ≤ t ∧
      k ∈ closure {x : A | IsUnit x} := by
  let d := star a * a
  have hd : IsSelfAdjoint d := IsSelfAdjoint.star_mul_self a
  let f := fun x : ℝ => max t (Real.sqrt x)
  let g := fun x => (f x)⁻¹
  have hp (x : ℝ) : 0 < f x := ht.trans_le (le_max_left _ _)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := hf.inv₀ (fun x => (hp x).ne')
  have hq : Continuous (fun x => g x * x * g x) := (hg.mul continuous_id).mul hg
  have hkf : Continuous (fun x => f x - t) := hf.sub continuous_const
  let b := a * cfc g d
  let k := cfc (fun x => f x - t) d
  have he : star b * b = cfc (fun x => g x * x * g x) d := by
    have hs : IsSelfAdjoint (cfc g d) := cfc_predicate _ _
    rw [cfc_mul (fun x => g x * x) g d (hg.mul continuous_id).continuousOn hg.continuousOn,
      cfc_mul g (fun x => x) d hg.continuousOn continuousOn_id, cfc_id' ℝ d hd]
    unfold b
    rw [star_mul, hs.star_eq]
    simp only [d, mul_assoc]
  have hb : ‖b‖ ≤ 1 := by
    have hl : ‖star b * b‖ ≤ 1 := by
      rw [he]
      exact norm_cfc_le zero_le_one fun x hx =>
        cut_inequality x t (spectrum_star_mul_self_nonneg x hx) ht
    rw [CStarRing.norm_star_mul_self] at hl
    nlinarith
  refine ⟨b, k, hb, ?_, ?_, ?_⟩
  · rw [he]
    unfold k
    rw [← cfc_mul (fun x => g x * x * g x) (fun x => f x - t) d hq.continuousOn hkf.continuousOn]
    exact cfc_congr fun x _ => cut_identity x t ht
  · have hi : cfc g d * cfc f d = 1 := by
      rw [← cfc_mul g f d hg.continuousOn hf.continuousOn, ← cfc_const_one ℝ d hd]
      exact cfc_congr fun x _ => inv_mul_cancel₀ (hp x).ne'
    have ha : b * cfc f d = a := by unfold b; rw [mul_assoc, hi, mul_one]
    have hk : k = cfc f d - cfc (fun _ : ℝ => t) d := cfc_sub f (fun _ => t) d hf.continuousOn continuousOn_const
    rw [hk, mul_sub, ha, sub_sub_cancel]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hb).trans
      (norm_cfc_le (a := d) (f := fun _ : ℝ => t) ht.le (fun _ _ => by simp [abs_of_pos ht])))
  · let p : ℝ → A := fun s => k + algebraMap ℝ A s
    have hc : Continuous p := by unfold p; fun_prop
    have hm : Set.MapsTo p (Set.Ioi 0) {x : A | IsUnit x} := by
      intro s hs
      change IsUnit (k + algebraMap ℝ A s)
      unfold k
      rw [← cfc_const s d hd, ← cfc_add d (fun x => f x - t) (fun _ => s)
        hkf.continuousOn continuousOn_const, isUnit_cfc_iff (fun x => f x - t + s) d
        (hkf.add continuous_const).continuousOn hd]
      intro x _
      exact (add_pos_of_nonneg_of_pos (sub_nonneg.mpr (le_max_left _ _)) hs).ne'
    have h := hm.closure hc (show (0 : ℝ) ∈ closure (Set.Ioi 0) by simp)
    simpa [p] using h

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

instance reducedStar_closed (G : Type*) [Group G] : IsClosed (reducedStar G : Set (Op G)) := by
  change IsClosed (reducedGroupAlgebra G : Set (Op G))
  rw [red_eq]
  exact isClosed_closure

set_option maxHeartbeats 800000 in
theorem rank_of_ball {G : Type*} [Group G]
    (ball : ∀ a : Red G, traceNorm a < 1 → ∃ y : Red G, IsUnit y ∧ ‖y - a‖ < 1) :
    HasStableRankOne G := by
  intro a
  rw [← closure_closure, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨t, ht, htε⟩ := exists_between hε
  have hs : ∃ b k : Red G, ‖b‖ ≤ 1 ∧ dagger b * b * k = k ∧ ‖a - b * k‖ ≤ t ∧
      k ∈ closure {x : Red G | IsUnit x} :=
    spectral_cut (A := ↥(reducedStar G)) a ht
  obtain ⟨b, k, hb, hk, he, hc⟩ := hs
  obtain ⟨v, hv, hvk⟩ := trace_correction ball b hb k hk
  have hm : Set.MapsTo (fun x : Red G => v * x) {x | IsUnit x} {x | IsUnit x} :=
    fun _ hx => hv.mul hx
  refine ⟨v * k, hm.closure (continuous_const.mul continuous_id) hc, ?_⟩
  rw [dist_eq_norm, hvk]
  exact lt_of_le_of_lt he htε

theorem reflections_density : HasStableRankOne Reflections := rank_of_ball trace_ball

end
end ThreeReflections


namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
variable {G H : Type*} [Group G] [Group H]

def renameHilbert (e : G ≃ H) : Hilbert G ≃ₗᵢ[ℂ] Hilbert H where
  toFun f := ⟨fun y => f (e.symm y), memℓp_gen
    (e.symm.summable_iff.mpr ((lp.memℓp f).summable two_pos_real))⟩
  invFun f := ⟨fun x => f (e x), memℓp_gen
    (e.summable_iff.mpr ((lp.memℓp f).summable two_pos_real))⟩
  left_inv f := lp.ext (funext fun x =>
    show f (e.symm (e x)) = f x by rw [e.symm_apply_apply])
  right_inv f := lp.ext (funext fun y =>
    show f (e (e.symm y)) = f y by rw [e.apply_symm_apply])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow two_pos_real, lp.norm_eq_tsum_rpow two_pos_real f]
    exact congrArg (fun t : ℝ => t ^ (1 / (2 : ENNReal).toReal))
      (e.symm.tsum_eq (fun x => ‖f x‖ ^ (2 : ENNReal).toReal))

def renameOp (e : G ≃* H) : Op G ≃A[ℂ] Op H :=
  (renameHilbert e.toEquiv).toContinuousLinearEquiv.conjContinuousAlgEquiv

theorem rename_shift (e : G ≃* H) (g : G) : renameOp e (shift g) = shift (e g) := by
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun y => ?_)
  change f (e (g⁻¹ * e.symm y)) = f ((e g)⁻¹ * y)
  rw [map_mul, map_inv, e.apply_symm_apply]

theorem rename_mem (e : G ≃* H) (a : Red G) : renameOp e a.val ∈ reducedGroupAlgebra H := by
  induction a using red_induction with
  | closed =>
    have hc : IsClosed (reducedGroupAlgebra H : Set (Op H)) := by
      rw [red_eq]; exact isClosed_closure
    exact hc.preimage ((renameOp e).continuous.comp continuous_subtype_val)
  | zero =>
    change renameOp e 0 ∈ _
    simp
  | gen g =>
    change renameOp e (shift g) ∈ _
    rw [rename_shift]
    exact (reg (e g)).property
  | add a b ha hb =>
    change renameOp e (a.val + b.val) ∈ _
    rw [map_add]
    exact (reducedGroupAlgebra H).add_mem ha hb
  | smul c a ha =>
    change renameOp e (c • a.val) ∈ _
    rw [map_smul]
    exact (reducedGroupAlgebra H).smul_mem ha _

def renameRed (e : G ≃* H) : Red G →* Red H where
  toFun a := ⟨_, rename_mem e a⟩
  map_one' := Subtype.ext (map_one (renameOp e))
  map_mul' a b := Subtype.ext (map_mul (renameOp e) a.val b.val)

theorem rank_equiv (e : G ≃* H) (h : HasStableRankOne G) : HasStableRankOne H := by
  have hc : Continuous (renameRed e) :=
    ((renameOp e).continuous.comp continuous_subtype_val).subtype_mk (rename_mem e)
  have hm : Set.MapsTo (renameRed e) {a | IsUnit a} {a | IsUnit a} :=
    fun _ ha => IsUnit.map _ ha
  intro a
  have he : renameRed e (renameRed e.symm a) = a :=
    Subtype.ext ((renameOp e).apply_symm_apply a.val)
  exact he ▸ hm.closure hc (h (renameRed e.symm a))

theorem rank_ulift (h : HasStableRankOne G) : HasStableRankOne (ULift G) :=
  rank_equiv MulEquiv.ulift.symm h

end
end ThreeReflections

namespace ThreeReflections

def toggle : Two := Multiplicative.ofAdd 1

theorem toggle_ne : toggle ≠ 1 := by decide

theorem two_cases (a : Two) : a = 1 ∨ a = toggle := by
  revert a
  decide

def mirror : Option Bool → Reflections
  | none => SemidirectProduct.inr toggle
  | some i => SemidirectProduct.inl (FreeGroup.of i) * SemidirectProduct.inr toggle

theorem mirror_sq (i : Option Bool) : mirror i * mirror i = 1 := by
  have ht : toggle * toggle = 1 := by decide
  cases i with
  | none => rw [mirror, ← map_mul, ht, map_one]
  | some i =>
    apply SemidirectProduct.ext
    · simp only [mirror, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, SemidirectProduct.left_inr,
        map_one, mul_one, SemidirectProduct.one_left]
      change FreeGroup.of i * flipLetters (FreeGroup.of i) = 1
      simp [flipLetters]
    · simp [mirror, ht]

theorem mirror_ne (i : Option Bool) : mirror i ≠ 1 := by
  intro h
  have he := congrArg SemidirectProduct.right h
  cases i <;> simp [mirror, toggle_ne] at he

variable {H : Type*} [Group H]

def pairRepresentation (r : H) (hr : r * r = 1) : Two →* H where
  toFun a := if a = 1 then 1 else r
  map_one' := if_pos rfl
  map_mul' a b := by
    have ht : toggle * toggle = 1 := by decide
    rcases two_cases a with rfl | rfl <;> rcases two_cases b with rfl | rfl <;>
      simp [ht, toggle_ne, hr]

def mirrorLift (s : Option Bool → H) (hs : ∀ i, s i * s i = 1) : Reflections →* H :=
  SemidirectProduct.lift (FreeGroup.lift fun i => s (some i) * s none)
    (pairRepresentation (s none) (hs none)) (by
      intro g
      ext i
      rcases two_cases g with rfl | rfl
      · simp
      have hf : action reflection flip_twice toggle = reflection := by simp [action, toggle_ne]
      have hi (j) : (s j)⁻¹ = s j := inv_eq_of_mul_eq_one_right (hs j)
      have he : reflection (FreeGroup.of i) = (FreeGroup.of i)⁻¹ := by
        change flipLetters (FreeGroup.of i) = (FreeGroup.of i)⁻¹
        simp [flipLetters]
      simp [hf, he, pairRepresentation, toggle_ne, hi, mul_assoc, hs])

theorem mirrorLift_apply (s : Option Bool → H) (hs : ∀ i, s i * s i = 1) (i : Option Bool) :
    mirrorLift s hs (mirror i) = s i := by
  cases i <;> simp [mirror, mirrorLift, pairRepresentation, toggle_ne, mul_assoc, hs]

theorem mirror_ext {f g : Reflections →* H} (h : ∀ i, f (mirror i) = g (mirror i)) :
    f = g := by
  have ht : f (SemidirectProduct.inr toggle) = g (SemidirectProduct.inr toggle) := h none
  apply SemidirectProduct.hom_ext
  · ext i
    have he := h (some i)
    rw [mirror, map_mul, map_mul, ht] at he
    exact mul_right_cancel he
  · apply MonoidHom.ext
    intro i
    rcases two_cases i with rfl | rfl
    · simp
    · exact ht

theorem mirror_induction {P : Reflections → Prop} (x : Reflections)
    (one : P 1) (gen : ∀ i, P (mirror i)) (mul : ∀ a b, P a → P b → P (a * b)) : P x := by
  have hi (i) : (mirror i)⁻¹ = mirror i := inv_eq_of_mul_eq_one_right (mirror_sq i)
  have hl (i : Bool) : SemidirectProduct.inl (FreeGroup.of i) = mirror (some i) * mirror none := by
    rw [show mirror (some i) = SemidirectProduct.inl (FreeGroup.of i) * mirror none from rfl,
      mul_assoc, mirror_sq, mul_one]
  have hw (w : Words) : P (SemidirectProduct.inl w) := by
    induction w using FreeGroup.induction_on with
    | C1 => rwa [map_one]
    | of i => rw [hl]; exact mul _ _ (gen _) (gen _)
    | inv_of i _ => rw [map_inv, hl, mul_inv_rev, hi, hi]; exact mul _ _ (gen _) (gen _)
    | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb
  have hr (r : Two) : P (SemidirectProduct.inr r) := by
    rcases two_cases r with rfl | rfl
    · rwa [map_one]
    · exact gen none
  exact (SemidirectProduct.inl_left_mul_inr_right x) ▸ mul _ _ (hw x.left) (hr x.right)

end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
variable {G : Type*} [Group G]

def treeRotate (s : G) (t : ℝ) : Op G :=
  shift s + ((Real.cos t : ℂ) - 1) • ((mask {1} + mask {s}) * shift s) +
    (Real.sin t : ℂ) • (mask {1} - mask {s})

theorem treeRotate_continuous (s : G) : Continuous (treeRotate s) := by
  unfold treeRotate
  fun_prop

theorem treeRotate_zero (s : G) : treeRotate s 0 = shift s := by
  simp [treeRotate]

theorem treeRotate_apply (s : G) (t : ℝ) (f : Hilbert G) (x : G) :
    treeRotate s t f x = shift s f x +
      ((Real.cos t : ℂ) - 1) * (mask {1} (shift s f) x + mask {s} (shift s f) x) +
      (Real.sin t : ℂ) * (mask {1} f x - mask {s} f x) := rfl

variable {s : G} (hs : s * s = 1) (hn : s ≠ 1)

include hs hn in
theorem treeRotate_root (t : ℝ) (f : Hilbert G) :
    treeRotate s t f 1 = (Real.sin t : ℂ) * f 1 + Real.cos t * f s := by
  classical
  have hi : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
  simp [treeRotate_apply, mask_apply, shift_apply, hi, Ne.symm hn]
  ring

include hn in
theorem treeRotate_neighbor (t : ℝ) (f : Hilbert G) :
    treeRotate s t f s = (Real.cos t : ℂ) * f 1 - Real.sin t * f s := by
  classical
  simp [treeRotate_apply, mask_apply, shift_apply, hn]
  ring

include hs in
theorem treeRotate_other (t : ℝ) (f : Hilbert G) {x : G} (hx : x ≠ 1) (hy : x ≠ s) :
    treeRotate s t f x = f (s * x) := by
  classical
  have hi : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
  simp [treeRotate_apply, mask_apply, shift_apply, hi, hx, hy]

include hs hn in
theorem treeRotate_sq (t : ℝ) : treeRotate s t * treeRotate s t = 1 := by
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun x => ?_)
  change treeRotate s t (treeRotate s t f) x = f x
  have ht : (Real.sin t : ℂ) ^ 2 + (Real.cos t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq t
  by_cases hx : x = 1
  · rw [hx, treeRotate_root hs hn, treeRotate_root hs hn, treeRotate_neighbor hn]
    linear_combination f 1 * ht
  by_cases hy : x = s
  · rw [hy, treeRotate_neighbor hn, treeRotate_root hs hn, treeRotate_neighbor hn]
    linear_combination f s * ht
  have hx' : s * x ≠ 1 := fun he => hy (mul_left_cancel (he.trans hs.symm))
  have hy' : s * x ≠ s := fun he => hx (mul_left_cancel (he.trans (mul_one s).symm))
  rw [treeRotate_other hs _ _ hx hy, treeRotate_other hs _ _ hx' hy', ← mul_assoc, hs, one_mul]

include hs in
theorem treeRotate_star (t : ℝ) : star (treeRotate s t) = treeRotate s t := by
  classical
  have hi : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
  have hc : shift s * (mask {1} + mask {s}) = (mask {1} + mask {s}) * shift s := by
    refine ContinuousLinearMap.ext fun f => lp.ext (funext fun x => ?_)
    have h₁ : s⁻¹ * x = 1 ↔ x = s := inv_mul_eq_one.trans eq_comm
    have h₂ : s⁻¹ * x = s ↔ x = 1 := by rw [inv_mul_eq_iff_eq_mul, hs]
    change mask {1} f (s⁻¹ * x) + mask {s} f (s⁻¹ * x) =
      mask {1} (shift s f) x + mask {s} (shift s f) x
    simp only [shift_apply, mask_apply, Set.mem_singleton_iff, h₁, h₂, add_comm]
  simp only [treeRotate, star_add, star_sub, star_smul, star_mul, mask_star, shift_star,
    hi, star_one, Complex.star_def, Complex.conj_ofReal, hc]

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

def treeGenerator (t : ℝ) (i : Option Bool) : unitary (Op Reflections) :=
  ⟨treeRotate (mirror i) t, by
    rw [Unitary.mem_iff, treeRotate_star (mirror_sq i), treeRotate_sq (mirror_sq i) (mirror_ne i)]
    exact ⟨rfl, rfl⟩⟩

theorem treeGenerator_sq (t : ℝ) (i : Option Bool) :
    treeGenerator t i * treeGenerator t i = 1 :=
  Subtype.ext (treeRotate_sq (mirror_sq i) (mirror_ne i) t)

def treeRep (t : ℝ) : Reflections →* Op Reflections :=
  (unitary (Op Reflections)).subtype.comp (mirrorLift (treeGenerator t) (treeGenerator_sq t))

theorem treeRep_mirror (t : ℝ) (i : Option Bool) :
    treeRep t (mirror i) = treeRotate (mirror i) t := by
  rw [treeRep, MonoidHom.comp_apply, mirrorLift_apply]
  rfl

theorem treeRep_zero (g : Reflections) : treeRep 0 g = shift g := by
  induction g using mirror_induction with
  | one => rw [map_one, map_one]
  | gen i => rw [treeRep_mirror, treeRotate_zero]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]

theorem treeRep_continuous (g : Reflections) : Continuous fun t => treeRep t g := by
  induction g using mirror_induction with
  | one => simp only [map_one]; exact continuous_const
  | gen i => simp only [treeRep_mirror]; exact treeRotate_continuous _
  | mul a b ha hb => simp only [map_mul]; exact ha.mul hb

theorem treeRep_unitary (t : ℝ) (g : Reflections) :
    treeRep t g ∈ unitary (Op Reflections) :=
  (mirrorLift (treeGenerator t) (treeGenerator_sq t) g).property

theorem treeRep_end_root (g : Reflections) (f : Hilbert Reflections) :
    treeRep (Real.pi / 2) g f 1 = f 1 := by
  induction g using mirror_induction generalizing f with
  | one => rw [map_one]; rfl
  | gen i =>
    rw [treeRep_mirror, treeRotate_root (mirror_sq i) (mirror_ne i)]
    simp
  | mul a b ha hb =>
    rw [map_mul]
    exact (ha _).trans (hb _)

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
variable {J G : Type*}

theorem hilbert_summable (f : Hilbert G) : Summable fun i => ‖f i‖ ^ 2 := by
  simpa using (lp.memℓp f).summable two_pos_real

theorem hilbert_square (f : Hilbert G) : ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum two_pos_real f

def fiber (f : Hilbert (J × G)) (j : J) : Hilbert G :=
  ⟨fun x => f (j,x), memℓp_gen (by
    simpa using ((summable_prod_of_nonneg (f := fun p : J × G => ‖f p‖ ^ 2)
      (fun _ => sq_nonneg _)).mp (hilbert_summable f)).1 j)⟩

theorem fiber_summable (f : Hilbert (J × G)) : Summable fun j => ‖fiber f j‖ ^ 2 := by
  simp_rw [hilbert_square]
  exact ((summable_prod_of_nonneg (f := fun p : J × G => ‖f p‖ ^ 2)
    (fun _ => sq_nonneg _)).mp (hilbert_summable f)).2

theorem fiber_square (f : Hilbert (J × G)) : ‖f‖ ^ 2 = ∑' j, ‖fiber f j‖ ^ 2 := by
  rw [hilbert_square, (hilbert_summable f).tsum_prod]
  simp_rw [hilbert_square]
  rfl

theorem fiber_bound {T : J → Op G} {c : ℝ} (h : ∀ j, ‖T j‖ ≤ c)
    (f : Hilbert (J × G)) (j : J) :
    ‖T j (fiber f j)‖ ^ 2 ≤ c ^ 2 * ‖fiber f j‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (((T j).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (h _) (norm_nonneg _))) _

def fiberOp (T : J → Op G) (c : ℝ) (hc : 0 ≤ c) (h : ∀ j, ‖T j‖ ≤ c) : Op (J × G) :=
  LinearMap.mkContinuous
    (show Hilbert (J × G) →ₗ[ℂ] Hilbert (J × G) from
      { toFun := fun f => ⟨fun p => T p.1 (fiber f p.1) p.2, memℓp_gen (by
          have hm : Summable (fun p : J × G => ‖T p.1 (fiber f p.1) p.2‖ ^ 2) := by
            refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
              ⟨fun j => hilbert_summable (T j (fiber f j)), ?_⟩
            simp only [← hilbert_square]
            exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fiber_bound h f)
              ((fiber_summable f).mul_left _)
          simpa using hm)⟩
        map_add' := fun f g => lp.ext (funext fun p => by
          exact congrFun (congrArg Subtype.val
            (map_add (T p.1) (fiber f p.1) (fiber g p.1))) p.2)
        map_smul' := fun z f => lp.ext (funext fun p => by
          exact congrFun (congrArg Subtype.val (map_smul (T p.1) z (fiber f p.1))) p.2) }) c (by
    intro f
    apply le_of_sq_le_sq _ (mul_nonneg hc (norm_nonneg _))
    rw [fiber_square, mul_pow, fiber_square f, ← tsum_mul_left]
    apply Summable.tsum_le_tsum (fiber_bound h f)
    · exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fiber_bound h f)
        ((fiber_summable f).mul_left _)
    · exact (fiber_summable f).mul_left _)

theorem fiberOp_apply (T : J → Op G) (c : ℝ) (hc : 0 ≤ c) (h : ∀ j, ‖T j‖ ≤ c)
    (f : Hilbert (J × G)) (j : J) : fiber (fiberOp T c hc h f) j = T j (fiber f j) := rfl

theorem fiberOp_norm (T : J → Op G) (c : ℝ) (hc : 0 ≤ c) (h : ∀ j, ‖T j‖ ≤ c) :
    ‖fiberOp T c hc h‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro f
  apply le_of_sq_le_sq _ (mul_nonneg hc (norm_nonneg _))
  rw [fiber_square, mul_pow, fiber_square f, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (fiber_bound h f) (fiber_summable (fiberOp T c hc h f))
    ((fiber_summable f).mul_left _)

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
variable {J G : Type*}

def amplify (J : Type*) : Op G →ₐ[ℂ] Op (J × G) where
  toFun a := fiberOp (fun _ => a) ‖a‖ (norm_nonneg _) (fun _ => le_rfl)
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem amplify_apply (a : Op G) (f : Hilbert (J × G)) (j : J) :
    fiber (amplify J a f) j = a (fiber f j) := rfl

theorem amplify_norm (a : Op G) : ‖amplify J a‖ ≤ ‖a‖ :=
  fiberOp_norm _ _ _ _

theorem amplify_continuous : Continuous (amplify J (G := G)) :=
  (LinearMap.mkContinuous (amplify J (G := G)).toLinearMap 1
    (fun a => by rw [one_mul]; exact amplify_norm _)).continuous

variable [Group G]

def transposeOp (G : Type*) [Group G] : Op (G × G) := permute (Equiv.prodComm G G)

theorem transpose_apply (f : Hilbert (G × G)) (i j : G) :
    transposeOp G f (i,j) = f (j,i) := rfl

theorem transpose_sq : transposeOp G * transposeOp G = 1 := rfl

def twistMap (G : Type*) [Group G] : (G × G) ≃ (G × G) where
  toFun p := (p.1, p.1 * p.2)
  invFun p := (p.1, p.1⁻¹ * p.2)
  left_inv p := by simp
  right_inv p := by simp

def twist (G : Type*) [Group G] : (Op (G × G))ˣ where
  val := permute (twistMap G)
  inv := permute (twistMap G).symm
  val_inv := by
    refine ContinuousLinearMap.ext fun f => lp.ext (funext fun x => ?_)
    change f ((twistMap G).symm (twistMap G x)) = f x
    rw [Equiv.symm_apply_apply]
  inv_val := by
    refine ContinuousLinearMap.ext fun f => lp.ext (funext fun x => ?_)
    change f (twistMap G ((twistMap G).symm x)) = f x
    rw [Equiv.apply_symm_apply]

omit [Group G] in
theorem permute_bound (e : G ≃ G) : ‖permute e‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul, lp.norm_eq_tsum_rpow two_pos_real, lp.norm_eq_tsum_rpow two_pos_real f]
  exact le_of_eq (congrArg (fun t : ℝ => t ^ (1 / (2 : ENNReal).toReal))
    (e.tsum_eq (fun x => ‖f x‖ ^ (2 : ENNReal).toReal)))

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
variable {G : Type*} [Group G]

def across (f : Hilbert (G × G)) (l : G) : Hilbert G := fiber (transposeOp G f) l

def along (T : G → Op G) (h : ∀ g, ‖T g‖ ≤ 1) : Op (G × G) :=
  transposeOp G * fiberOp T 1 zero_le_one h * transposeOp G

theorem across_along (T : G → Op G) (h : ∀ g, ‖T g‖ ≤ 1) (f : Hilbert (G × G)) (l : G) :
    across (along T h f) l = T l (across f l) := rfl

theorem along_apply (T : G → Op G) (h : ∀ g, ‖T g‖ ≤ 1) (f : Hilbert (G × G)) (k l : G) :
    along T h f (k,l) = T l (across f l) k := rfl

theorem product_bound {A : Type*} [NormedRing A] {x y : A} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x * y‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans hx)

theorem along_bound (T : G → Op G) (h : ∀ g, ‖T g‖ ≤ 1) : ‖along T h‖ ≤ 1 := by
  have ht : ‖transposeOp G‖ ≤ 1 := permute_bound _
  exact product_bound (product_bound ht (fiberOp_norm _ _ _ _)) ht

variable (ρ : G →* Op G) (hρ : ∀ g, ‖ρ g‖ ≤ 1)

def absorber (ρ : G →* Op G) (hρ : ∀ g, ‖ρ g‖ ≤ 1) : (Op (G × G))ˣ where
  val := along ρ hρ
  inv := along (fun g => ρ g⁻¹) (fun g => hρ g⁻¹)
  val_inv := by
    refine ContinuousLinearMap.ext fun f => lp.ext (funext fun ⟨k,l⟩ => ?_)
    change (ρ l * ρ l⁻¹) (across f l) k = f (k,l)
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  inv_val := by
    refine ContinuousLinearMap.ext fun f => lp.ext (funext fun ⟨k,l⟩ => ?_)
    change (ρ l⁻¹ * ρ l) (across f l) k = f (k,l)
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl

def innerAction {A : Type*} [Ring A] [Algebra ℂ A] (u : Aˣ) : A →ₐ[ℂ] A where
  toFun a := u.val * a * u.inv
  map_zero' := by simp
  map_one' := by simp
  map_add' _ _ := by rw [mul_add, add_mul]
  map_mul' a b := by
    simp only [mul_assoc, ← mul_assoc u.inv u.val, u.inv_val, one_mul]
  commutes' c := by
    rw [← Algebra.commutes, mul_assoc, u.val_inv, mul_one]

def absorbed (ρ : G →* Op G) (hρ : ∀ g, ‖ρ g‖ ≤ 1) : Op G →ₐ[ℂ] Op (G × G) :=
  (innerAction (twist G * absorber ρ hρ)).comp (amplify G)

theorem absorbed_formula (a : Op G) : absorbed ρ hρ a =
    (twist G).val * (absorber ρ hρ).val * amplify G a *
      ((absorber ρ hρ).inv * (twist G).inv) := rfl

theorem absorbed_bound (a : Op G) : ‖absorbed ρ hρ a‖ ≤ ‖a‖ := by
  have hu : ‖(twist G).val * (absorber ρ hρ).val‖ ≤ 1 :=
    product_bound (permute_bound _) (along_bound _ _)
  have hv : ‖(absorber ρ hρ).inv * (twist G).inv‖ ≤ 1 :=
    product_bound (along_bound _ _) (permute_bound _)
  rw [absorbed_formula]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hu).trans
      (amplify_norm a))))

theorem absorbed_shift (g : G) (f : Hilbert (G × G)) (k l : G) :
    absorbed ρ hρ (shift g) f (k,l) =
      ρ g (across ((twist G).inv f) (g⁻¹ * (k * l))) k := by
  change (ρ (k * l) * ρ (g⁻¹ * (k * l))⁻¹)
    (across ((twist G).inv f) (g⁻¹ * (k * l))) k = _
  rw [← map_mul, mul_inv_rev, inv_inv, mul_inv_cancel_left]

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774 Filter Topology
noncomputable section
variable {G : Type*} [Group G]

theorem absorbed_shift_op (ρ : G →* Op G) (hρ : ∀ g, ‖ρ g‖ ≤ 1) (g : G) :
    absorbed ρ hρ (shift g) = (twist G).val *
      (transposeOp G * amplify G (ρ g) * transposeOp G) * amplify G (shift g) *
      (twist G).inv := by
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun ⟨k,l⟩ => ?_)
  rw [absorbed_shift]
  rfl

theorem absorbed_continuous {X : Type*} [TopologicalSpace X]
    (ρ : X → G →* Op G) (hρ : ∀ t g, ‖ρ t g‖ ≤ 1)
    (hc : ∀ g, Continuous fun t => ρ t g) (a : Red G) :
    Continuous fun t => absorbed (ρ t) (hρ t) a.val := by
  have hp (b : Red G) (hb : b ∈ polynomials G) :
      Continuous fun t => absorbed (ρ t) (hρ t) b.val := by
    unfold polynomials at hb
    induction hb using Submodule.span_induction with
    | mem b h =>
      obtain ⟨g, rfl⟩ := h
      change Continuous fun t => absorbed (ρ t) (hρ t) (shift g)
      simp only [absorbed_shift_op]
      have hu : Continuous fun t => amplify G (ρ t g) := amplify_continuous.comp (hc g)
      exact ((continuous_const.mul ((continuous_const.mul hu).mul continuous_const)).mul
        continuous_const).mul continuous_const
    | zero =>
      change Continuous fun t => absorbed (ρ t) (hρ t) 0
      simp only [map_zero]
      exact continuous_const
    | add b c _ _ hb hc =>
      change Continuous fun t => absorbed (ρ t) (hρ t) (b.val + c.val)
      simp only [map_add]
      exact hb.add hc
    | smul z b _ hb =>
      change Continuous fun t => absorbed (ρ t) (hρ t) (z • b.val)
      simp only [map_smul]
      exact hb.const_smul z
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (dense_polynomials a)
  have hs : TendstoUniformly (fun n t => absorbed (ρ t) (hρ t) (u n).val)
      (fun t => absorbed (ρ t) (hρ t) a.val) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn
    intro t
    rw [dist_eq_norm, ← map_sub]
    rw [dist_comm, dist_eq_norm] at hn
    exact lt_of_le_of_lt (absorbed_bound _ _ _) hn
  exact hs.continuous (Eventually.frequently (Eventually.of_forall fun n => hp _ (hu n)))

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

theorem treeRep_bound (t : ℝ) (g : Reflections) : ‖treeRep t g‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial (Op Reflections) with h | h
  · rw [Subsingleton.elim (treeRep t g) 0, norm_zero]
    exact zero_le_one
  exact (CStarRing.norm_of_mem_unitary (treeRep_unitary t g)).le

abbrev DoubleOp := Op (Reflections × Reflections)
abbrev DoubleSpace := Hilbert (Reflections × Reflections)

def treeImage (t : ℝ) : Red Reflections →ₐ[ℂ] DoubleOp :=
  (absorbed (treeRep t) (treeRep_bound t)).comp (reducedGroupAlgebra Reflections).val

theorem treeImage_continuous (a : Red Reflections) : Continuous fun t => treeImage t a :=
  absorbed_continuous treeRep treeRep_bound treeRep_continuous a

theorem treeImage_bounded (t : ℝ) : Continuous (treeImage t) :=
  ((treeImage t).toLinearMap.mkContinuous 1 (fun a => by
    rw [one_mul]
    exact absorbed_bound (treeRep t) (treeRep_bound t) a.val)).continuous

theorem treeImage_unit (t : ℝ) {a : Red Reflections} (ha : IsUnit a) :
    IsUnit (treeImage t a) := ha.map (treeImage t)

theorem treeImage_shift (t : ℝ) (g : Reflections) (f : DoubleSpace) (k l : Reflections) :
    treeImage t (reg g) f (k,l) =
      treeRep t g (across ((twist Reflections).inv f) (g⁻¹ * (k * l))) k :=
  absorbed_shift _ _ _ _ _ _

def scalarCopy (a : Op Reflections) : DoubleOp :=
  transposeOp Reflections * amplify Reflections a * transposeOp Reflections

theorem treeImage_initial (a : Red Reflections) :
    treeImage 0 a = scalarCopy a.val := by
  induction a using red_induction with
  | closed =>
    exact isClosed_eq (treeImage_bounded 0)
      ((continuous_const.mul (amplify_continuous.comp continuous_subtype_val)).mul continuous_const)
  | zero =>
    change treeImage 0 0 = scalarCopy 0
    simp [scalarCopy]
  | gen g =>
    refine ContinuousLinearMap.ext fun f => lp.ext (funext fun ⟨k,l⟩ => ?_)
    rw [treeImage_shift, treeRep_zero, shift_apply]
    change f (g⁻¹ * k, (g⁻¹ * k)⁻¹ * (g⁻¹ * (k * l))) = f (g⁻¹ * k,l)
    rw [← mul_assoc g⁻¹, inv_mul_cancel_left]
  | add a b ha hb =>
    change treeImage 0 (a + b) = scalarCopy (a.val + b.val)
    rw [map_add, ha, hb]
    simp only [scalarCopy, map_add, mul_add, add_mul]
  | smul z a ha =>
    change treeImage 0 (z • a) = scalarCopy (z • a.val)
    rw [map_smul, ha]
    simp only [scalarCopy, map_smul, mul_smul_comm, smul_mul_assoc]

theorem across_twist (f : DoubleSpace) (l k : Reflections) :
    across ((twist Reflections).inv f) l k = f (k,k⁻¹ * l) := rfl

theorem treeImage_final (a : Red Reflections) (f : DoubleSpace) (l : Reflections) :
    treeImage (Real.pi / 2) a f (1,l) = a.val (fiber f 1) l := by
  induction a using red_induction with
  | closed =>
    let ev := lp.evalCLM ℂ (fun _ : Reflections × Reflections => ℂ) 2 (1,l)
    let ev' := lp.evalCLM ℂ (fun _ : Reflections => ℂ) 2 l
    exact isClosed_eq (ev.continuous.comp
      ((treeImage_bounded _).clm_apply continuous_const))
      (ev'.continuous.comp (continuous_subtype_val.clm_apply continuous_const))
  | zero => rw [map_zero]; rfl
  | gen g =>
    rw [treeImage_shift, treeRep_end_root]
    rw [across_twist, reg_apply, inv_one, one_mul, one_mul]
    rfl
  | add a b ha hb =>
    rw [map_add]
    exact congrArg₂ (· + ·) ha hb
  | smul z a ha =>
    rw [map_smul]
    exact congrArg (z * ·) ha

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

def entry (i j : Reflections) (a : Red Reflections) : DoubleOp :=
  mask {p | p.1 = i} * scalarCopy (shift (i * j⁻¹)) * amplify Reflections a.val

theorem entry_apply (i j : Reflections) (a : Red Reflections) (f : DoubleSpace)
    (k l : Reflections) :
    entry i j a f (k,l) = if k = i then a.val (fiber f j) l else 0 := by
  classical
  change mask {p : Reflections × Reflections | p.1 = i}
    (scalarCopy (shift (i * j⁻¹)) (amplify Reflections a.val f)) (k,l) = _
  simp only [mask_apply, Set.mem_ofPred_eq]
  change (if k = i then a.val (fiber f ((i * j⁻¹)⁻¹ * k)) l else 0) = _
  split
  · subst k; rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  · rfl

theorem entry_fiber (i j : Reflections) (a : Red Reflections) (f : DoubleSpace)
    (k : Reflections) :
    fiber (entry i j a f) k = if k = i then a.val (fiber f j) else 0 := by
  refine lp.ext (funext fun l => ?_)
  change entry i j a f (k,l) = _
  rw [entry_apply]
  split <;> rfl

theorem entry_mul (i j k l : Reflections) (a b : Red Reflections) :
    entry i j a * entry k l b = if j = k then entry i l (a * b) else 0 := by
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun ⟨x,y⟩ => ?_)
  change entry i j a (entry k l b f) (x,y) = _
  rw [entry_apply, entry_fiber]
  by_cases h : j = k
  · rw [if_pos h, if_pos h, entry_apply]
    rfl
  · rw [if_neg h, if_neg h, map_zero]
    split <;> rfl

theorem shift_entry (g i j : Reflections) (a : Red Reflections) :
    scalarCopy (shift g) * entry i j a = entry (g * i) j a := by
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun ⟨x,y⟩ => ?_)
  change entry i j a f (g⁻¹ * x,y) = _
  simp only [entry_apply, inv_mul_eq_iff_eq_mul]

theorem entry_shift (g i j : Reflections) (a : Red Reflections) :
    entry i j a * scalarCopy (shift g) = entry i (g⁻¹ * j) a := by
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun ⟨x,y⟩ => ?_)
  change entry i j a (scalarCopy (shift g) f) (x,y) = _
  rw [entry_apply, entry_apply]
  rfl

def finiteEntries : Submodule ℂ DoubleOp :=
  Submodule.span ℂ {x | ∃ i j a, x = entry i j a}

theorem entry_mem (i j : Reflections) (a : Red Reflections) :
    entry i j a ∈ finiteEntries := Submodule.subset_span ⟨i,j,a,rfl⟩

theorem finiteEntries_mul {x y : DoubleOp} (hx : x ∈ finiteEntries) (hy : y ∈ finiteEntries) :
    x * y ∈ finiteEntries := by
  unfold finiteEntries at hx hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,j,a,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k,l,b,rfl⟩ := hy
      rw [entry_mul]
      split
      · exact entry_mem _ _ _
      · exact finiteEntries.zero_mem
    | zero => rw [mul_zero]; exact finiteEntries.zero_mem
    | add u v _ _ hu hv => rw [mul_add]; exact finiteEntries.add_mem hu hv
    | smul c u _ hu => rw [mul_smul_comm]; exact finiteEntries.smul_mem c hu
  | zero => rw [zero_mul]; exact finiteEntries.zero_mem
  | add u v _ _ hu hv => rw [add_mul]; exact finiteEntries.add_mem hu hv
  | smul c u _ hu => rw [smul_mul_assoc]; exact finiteEntries.smul_mem c hu

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

theorem treeImage_mirror_delta (t : ℝ) (i : Option Bool) :
    let s := mirror i
    treeImage t (reg s) - scalarCopy (shift s) =
      (Real.sin t : ℂ) • (entry 1 1 (reg s) - entry s s (reg s)) +
      ((Real.cos t : ℂ) - 1) • (entry 1 s 1 + entry s 1 1) := by
  let s := mirror i
  have hs : s * s = 1 := mirror_sq i
  have hn : s ≠ 1 := mirror_ne i
  have hi : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
  have he : treeRep t s = treeRotate s t := treeRep_mirror _ _
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun ⟨k,l⟩ => ?_)
  change treeImage t (reg s) f (k,l) - f (s⁻¹ * k,l) =
    (Real.sin t : ℂ) * (entry 1 1 (reg s) f (k,l) - entry s s (reg s) f (k,l)) +
      ((Real.cos t : ℂ) - 1) * (entry 1 s 1 f (k,l) + entry s 1 1 f (k,l))
  rw [treeImage_shift, he, hi, entry_apply, entry_apply, entry_apply, entry_apply]
  by_cases hk : k = 1
  · subst k
    rw [treeRotate_root hs hn, one_mul, mul_one, if_pos rfl, if_neg (Ne.symm hn),
      if_pos rfl, if_neg (Ne.symm hn), across_twist, across_twist, reg_apply]
    change (Real.sin t : ℂ) * f (1, (1 : Reflections)⁻¹ * (s * l)) +
      (Real.cos t : ℂ) * f (s,s⁻¹ * (s * l)) - f (s,l) =
      (Real.sin t : ℂ) * (f (1,s⁻¹ * l) - 0) + ((Real.cos t : ℂ) - 1) * (f (s,l) + 0)
    rw [inv_one, one_mul, inv_mul_cancel_left, hi]
    ring
  by_cases hy : k = s
  · subst k
    rw [treeRotate_neighbor hn, ← mul_assoc, hs, one_mul, if_neg hn, if_pos rfl,
      if_neg hn, if_pos rfl, across_twist, across_twist, reg_apply]
    change (Real.cos t : ℂ) * f (1,(1 : Reflections)⁻¹ * l) -
      (Real.sin t : ℂ) * f (s,s⁻¹ * l) - f (1,l) =
      (Real.sin t : ℂ) * (0 - f (s,s⁻¹ * l)) + ((Real.cos t : ℂ) - 1) * (0 + f (1,l))
    rw [inv_one, one_mul]
    ring
  rw [treeRotate_other hs _ _ hk hy, if_neg hk, if_neg hy, if_neg hk, if_neg hy, across_twist]
  change f (s * k,(s * k)⁻¹ * (s * (k * l))) - f (s * k,l) = _
  rw [← mul_assoc s, inv_mul_cancel_left]
  simp

theorem finite_entries_translate (g : Reflections) {x : DoubleOp} (h : x ∈ finiteEntries) :
    scalarCopy (shift g) * x ∈ finiteEntries ∧ x * scalarCopy (shift g) ∈ finiteEntries := by
  unfold finiteEntries at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,j,a,rfl⟩ := hx
    rw [shift_entry, entry_shift]
    exact ⟨entry_mem _ _ _, entry_mem _ _ _⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]
    exact ⟨finiteEntries.add_mem hx.1 hy.1, finiteEntries.add_mem hx.2 hy.2⟩
  | smul z x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact ⟨finiteEntries.smul_mem _ hx.1, finiteEntries.smul_mem _ hx.2⟩

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

theorem treeImage_word_delta (t : ℝ) (g : Reflections) :
    treeImage t (reg g) - treeImage 0 (reg g) ∈ finiteEntries := by
  induction g using mirror_induction with
  | one => simp
  | gen i =>
    rw [treeImage_initial]
    change treeImage t (reg (mirror i)) - scalarCopy (shift (mirror i)) ∈ _
    rw [treeImage_mirror_delta]
    exact finiteEntries.add_mem
      (finiteEntries.smul_mem _ (finiteEntries.sub_mem (entry_mem _ _ _) (entry_mem _ _ _)))
      (finiteEntries.smul_mem _ (finiteEntries.add_mem (entry_mem _ _ _) (entry_mem _ _ _)))
  | mul g h hg hh =>
    let x := treeImage t (reg g) - treeImage 0 (reg g)
    let y := treeImage t (reg h) - treeImage 0 (reg h)
    have he : treeImage t (reg (g*h)) - treeImage 0 (reg (g*h)) =
        (x * y + treeImage 0 (reg g) * y) + x * treeImage 0 (reg h) := by
      rw [map_mul, map_mul, map_mul, ← add_mul]
      unfold x y
      rw [sub_add_cancel, mul_sub, sub_mul, sub_add_sub_cancel]
    rw [he, treeImage_initial, treeImage_initial]
    exact finiteEntries.add_mem
      (finiteEntries.add_mem (finiteEntries_mul hg hh) (finite_entries_translate g hh).1)
      (finite_entries_translate h hg).2

theorem treeImage_delta (t : ℝ) (a : Red Reflections) :
    treeImage t a - treeImage 0 a ∈ finiteEntries.topologicalClosure := by
  induction a using red_induction with
  | closed =>
    exact finiteEntries.isClosed_topologicalClosure.preimage
      ((treeImage_bounded t).sub (treeImage_bounded 0))
  | zero => simp
  | gen g => exact subset_closure (treeImage_word_delta t g)
  | add a b ha hb =>
    rw [map_add, map_add, add_sub_add_comm]
    exact Submodule.add_mem _ ha hb
  | smul z a ha =>
    rw [map_smul, map_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ ha

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

theorem compact_right_scalar {x : DoubleOp} (hx : x ∈ finiteEntries.topologicalClosure)
    (a : Red Reflections) : x * treeImage 0 a ∈ finiteEntries.topologicalClosure := by
  induction a using red_induction with
  | closed =>
    exact finiteEntries.isClosed_topologicalClosure.preimage
      (continuous_const.mul (treeImage_bounded 0))
  | zero => simp
  | gen g =>
    rw [treeImage_initial]
    have hm : Set.MapsTo (fun y : DoubleOp => y * scalarCopy (shift g))
        (finiteEntries : Set DoubleOp) (finiteEntries : Set DoubleOp) :=
      fun _ hy => (finite_entries_translate g hy).2
    exact hm.closure (continuous_id.mul continuous_const) hx
  | add a b ha hb =>
    rw [map_add, mul_add]
    exact Submodule.add_mem _ ha hb
  | smul z a ha =>
    rw [map_smul, mul_smul_comm]
    exact Submodule.smul_mem _ _ ha

theorem compact_ratio_path (a : (Red Reflections)ˣ) :
    JoinedIn {x : DoubleOp | IsUnit x ∧ x - 1 ∈ finiteEntries.topologicalClosure} 1
      (treeImage (Real.pi / 2) a.val * treeImage 0 a.inv) := by
  let p : unitInterval → DoubleOp := fun t =>
    treeImage (t.val * (Real.pi / 2)) a.val * treeImage 0 a.inv
  have hc : Continuous p :=
    ((treeImage_continuous a.val).comp
      (continuous_subtype_val.mul continuous_const)).mul continuous_const
  have hi : treeImage 0 a.val * treeImage 0 a.inv = 1 := by
    rw [← map_mul, a.val_inv, map_one]
  refine ⟨⟨⟨p, hc⟩, ?_, ?_⟩, ?_⟩
  · change p 0 = 1
    simpa [p] using hi
  · change p 1 = _
    simp [p]
  intro t
  change IsUnit (p t) ∧ p t - 1 ∈ finiteEntries.topologicalClosure
  refine ⟨(treeImage_unit _ a.isUnit).mul (treeImage_unit _ a⁻¹.isUnit), ?_⟩
  unfold p
  rw [← hi, ← sub_mul]
  exact compact_right_scalar (treeImage_delta _ _) _

end
end ThreeReflections

namespace ThreeReflections

abbrev Branch := Option Bool
abbrev Tagged := Reflections × Option Branch

def tagStep (i : Branch) (p : Tagged) : Tagged :=
  (mirror i * p.1, if p.1 = 1 ∨ p.1 = mirror i then
    Equiv.swap none (some i) p.2 else p.2)

theorem tagStep_twice (i : Branch) (p : Tagged) : tagStep i (tagStep i p) = p := by
  have ha : mirror i * p.1 = 1 ↔ p.1 = mirror i :=
    ⟨fun h => mul_left_cancel (h.trans (mirror_sq i).symm), fun h => by rw [h, mirror_sq]⟩
  have hb : mirror i * p.1 = mirror i ↔ p.1 = 1 := mul_eq_left
  have hc : (mirror i * p.1 = 1 ∨ mirror i * p.1 = mirror i) ↔
      (p.1 = 1 ∨ p.1 = mirror i) := (or_congr ha hb).trans or_comm
  simp only [tagStep, ← mul_assoc, mirror_sq, one_mul, hc]
  split <;> simp

def tagPerm (i : Branch) : Equiv.Perm Tagged :=
  ⟨tagStep i, tagStep i, tagStep_twice i, tagStep_twice i⟩

def tagAction : Reflections →* Equiv.Perm Tagged :=
  mirrorLift tagPerm (fun i => Equiv.ext (tagStep_twice i))

theorem tagAction_fst (x : Reflections) (p : Tagged) : (tagAction x p).1 = x * p.1 := by
  induction x using mirror_induction generalizing p with
  | one => rw [map_one, one_mul]; rfl
  | gen i => rw [tagAction, mirrorLift_apply]; rfl
  | mul x y hx hy =>
    rw [map_mul, Equiv.Perm.mul_apply, hx, hy, mul_assoc]

def branchOf (x : Reflections) : Option Branch := (tagAction x (1,none)).2

theorem branch_one : branchOf 1 = none := by
  rw [branchOf, map_one]
  rfl

theorem branch_mirror (i : Branch) : branchOf (mirror i) = some i := by
  rw [branchOf, tagAction, mirrorLift_apply]
  change (tagStep i (1,none)).2 = _
  simp [tagStep]

theorem branch_preserved (i : Branch) {x : Reflections} (hx : x ≠ 1)
    (hy : mirror i * x ≠ 1) : branchOf (mirror i * x) = branchOf x := by
  have he : x ≠ mirror i := fun h => hy (by rw [h, mirror_sq])
  have hm : tagAction (mirror i) = tagPerm i := mirrorLift_apply _ _ _
  rw [branchOf, map_mul, Equiv.Perm.mul_apply, hm]
  change (tagStep i (tagAction x (1,none))).2 = _
  simp [tagStep, tagAction_fst, hx, he, branchOf]

theorem mirror_left_induction {P : Reflections → Prop} (x : Reflections)
    (one : P 1) (step : ∀ i y, P y → P (mirror i * y)) : P x := by
  have h : ∀ y, P y → P (x * y) := by
    induction x using mirror_induction with
    | one => intro y h; rwa [one_mul]
    | gen i => exact step i
    | mul a b ha hb => intro y h; rw [mul_assoc]; exact ha _ (hb _ h)
  simpa using h 1 one

theorem branch_none (x : Reflections) : branchOf x = none ↔ x = 1 := by
  induction x using mirror_left_induction with
  | one => simp [branch_one]
  | step i x h =>
    by_cases hx : x = 1
    · simp [hx, branch_mirror, mirror_ne]
    by_cases hy : mirror i * x = 1
    · simp [hy, branch_one]
    rw [branch_preserved i hx hy, h]
    exact iff_of_false hx hy

theorem branch_pair (x : Reflections) (i : Branch) :
    branchOf (x * mirror i) = some i ↔ branchOf x ≠ some i := by
  induction x using mirror_left_induction with
  | one => simp [branch_one, branch_mirror]
  | step j x h =>
    rw [mul_assoc]
    by_cases hx : x = 1
    · subst x
      rw [one_mul, mul_one, branch_mirror]
      by_cases he : j = i
      · subst j; simp [mirror_sq, branch_one]
      have hn : mirror j * mirror i ≠ 1 := by
        intro e
        have hh : mirror j = mirror i := mul_right_cancel (e.trans (mirror_sq i).symm)
        exact he (Option.some.inj ((branch_mirror j).symm.trans
          ((congrArg branchOf hh).trans (branch_mirror i))))
      rw [branch_preserved j (mirror_ne i) hn, branch_mirror]
      simp [he]
    by_cases hy : x * mirror i = 1
    · have he : x = mirror i := mul_right_cancel (hy.trans (mirror_sq i).symm)
      rw [hy, mul_one, he, branch_mirror]
      by_cases hij : j = i
      · subst j; simp [mirror_sq, branch_one]
      have hn : mirror j * mirror i ≠ 1 := by
        intro e
        have hh : mirror j = mirror i := mul_right_cancel (e.trans (mirror_sq i).symm)
        exact hij (Option.some.inj ((branch_mirror j).symm.trans
          ((congrArg branchOf hh).trans (branch_mirror i))))
      rw [branch_preserved j (mirror_ne i) hn, branch_mirror]
      simp [hij]
    by_cases hu : mirror j * x = 1
    · rw [← mul_assoc, hu, one_mul, branch_mirror, branch_one]; simp
    by_cases hv : mirror j * (x * mirror i) = 1
    · have he : mirror j * x = mirror i :=
        mul_right_cancel ((mul_assoc _ _ _).trans (hv.trans (mirror_sq i).symm))
      rw [hv, he, branch_mirror, branch_one]; simp
    rw [branch_preserved j hy hv, branch_preserved j hx hu]
    exact h

end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

abbrev TreeAlg := Red Reflections

def limb (i : Branch) : DoubleOp := mask {p | branchOf p.1 = some i}

theorem limb_apply (i : Branch) (f : DoubleSpace) (k l : Reflections) :
    limb i f (k,l) = if branchOf k = some i then f (k,l) else 0 := by
  classical
  simp only [limb, mask_apply, Set.mem_ofPred_eq]

theorem limb_sq (i : Branch) : limb i * limb i = limb i := mask_sq _

theorem limb_disjoint {i j : Branch} (h : i ≠ j) : limb i * limb j = 0 := by
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun ⟨k,l⟩ => ?_)
  change limb i (limb j f) (k,l) = 0
  rw [limb_apply, limb_apply]
  split
  · simp [‹branchOf k = some i›, h]
  · rfl

def mate (i : Branch) : DoubleOp :=
  scalarCopy (permute (Equiv.mulRight (mirror i)))

def paired (i : Branch) (c : TreeAlg) : DoubleOp := mate i * amplify Reflections c.val

theorem paired_fiber (i : Branch) (c : TreeAlg) (f : DoubleSpace) (k : Reflections) :
    fiber (paired i c f) k = c.val (fiber f (k * mirror i)) := rfl

theorem limb_fiber (i : Branch) (f : DoubleSpace) (k : Reflections) :
    fiber (limb i f) k = if branchOf k = some i then fiber f k else 0 := by
  refine lp.ext (funext fun l => ?_)
  change limb i f (k,l) = _
  rw [limb_apply]
  split <;> rfl

theorem paired_swap (i : Branch) (c : TreeAlg) :
    paired i c * limb i = (1 - limb i) * paired i c := by
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun ⟨k,l⟩ => ?_)
  change c.val (fiber (limb i f) (k * mirror i)) l =
    paired i c f (k,l) - limb i (paired i c f) (k,l)
  rw [limb_fiber, limb_apply]
  by_cases h : branchOf k = some i
  · rw [if_neg (fun h' => (branch_pair k i).mp h' h), map_zero, if_pos h, sub_self]
    rfl
  · rw [if_pos ((branch_pair k i).mpr h), if_neg h, sub_zero]
    rfl

theorem paired_sq (i : Branch) {c : TreeAlg} (hc : c * c = 1) :
    paired i c * paired i c = 1 := by
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun ⟨k,l⟩ => ?_)
  change c.val (fiber (paired i c f) (k * mirror i)) l = f (k,l)
  rw [paired_fiber, mul_assoc, mirror_sq, mul_one]
  change (c * c).val (fiber f k) l = _
  rw [hc]
  rfl

theorem paired_comm (i : Branch) (c a : TreeAlg) :
    paired i c * treeImage 0 a = treeImage 0 a * paired i c := by
  induction a using red_induction with
  | closed =>
    exact isClosed_eq (continuous_const.mul (treeImage_bounded 0))
      ((treeImage_bounded 0).mul continuous_const)
  | zero => simp
  | add x y hx hy => rw [map_add, mul_add, add_mul, hx, hy]
  | smul z x hx => rw [map_smul, mul_smul_comm, smul_mul_assoc, hx]
  | gen g =>
    rw [treeImage_initial]
    refine ContinuousLinearMap.ext fun f => lp.ext (funext fun ⟨k,l⟩ => ?_)
    change c.val (fiber f (g⁻¹ * (k * mirror i))) l =
      c.val (fiber f (g⁻¹ * k * mirror i)) l
    rw [mul_assoc]

def folded (i : Branch) (c a : TreeAlg) : DoubleOp :=
  limb i * treeImage 0 a * (1 + paired i c) * limb i

theorem folded_one (i : Branch) (c : TreeAlg) : folded i c 1 = limb i := by
  rw [folded, map_one, mul_one, mul_add, mul_one, add_mul, limb_sq, mul_assoc,
    paired_swap, ← mul_assoc, mul_sub, mul_one, limb_sq, sub_self, zero_mul, add_zero]

theorem folded_mul (i : Branch) {c : TreeAlg} (hc : c * c = 1) (a b : TreeAlg) :
    folded i c a * folded i c b = folded i c (a * b) := by
  have he : (1 + paired i c) * limb i * (1 + paired i c) = 1 + paired i c := by
    rw [add_mul, one_mul, paired_swap, mul_add, mul_one, add_mul, mul_assoc,
      paired_sq i hc, mul_one, sub_mul, one_mul]
    abel
  have hm : (1 + paired i c) * treeImage 0 b = treeImage 0 b * (1 + paired i c) := by
    rw [add_mul, one_mul, paired_comm, mul_add, mul_one]
  unfold folded
  rw [map_mul]
  simp only [← mul_assoc, limb_sq, mul_assoc _ (limb i) (limb i)]
  rw [mul_assoc _ (treeImage 0 b) _, ← hm, ← mul_assoc, mul_assoc _ (limb i) _,
    mul_assoc _ (1 + paired i c) _, ← mul_assoc (1 + paired i c), he,
    mul_assoc _ (1 + paired i c) _, hm, ← mul_assoc]

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

theorem limb_entry (i : Branch) (j k : Reflections) (a : TreeAlg) :
    limb i * entry j k a = if branchOf j = some i then entry j k a else 0 := by
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun ⟨x,y⟩ => ?_)
  change limb i (entry j k a f) (x,y) = _
  rw [limb_apply]
  by_cases h : branchOf j = some i
  · rw [if_pos h, entry_apply]
    split
    · rfl
    · rw [if_neg (by rintro rfl; contradiction)]
  · rw [if_neg h, entry_apply]
    split
    · rw [if_neg (by rintro rfl; contradiction)]; rfl
    · rfl

theorem entry_limb (i : Branch) (j k : Reflections) (a : TreeAlg) :
    entry j k a * limb i = if branchOf k = some i then entry j k a else 0 := by
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun ⟨x,y⟩ => ?_)
  change entry j k a (limb i f) (x,y) = _
  rw [entry_apply, limb_fiber]
  by_cases h : branchOf k = some i
  · rw [if_pos h, if_pos h, entry_apply]
  · rw [if_neg h, if_neg h, map_zero]
    split <;> rfl

theorem folded_left (i : Branch) (c a : TreeAlg) :
    limb i * folded i c a = folded i c a := by
  simp only [folded, ← mul_assoc, limb_sq]

theorem folded_right (i : Branch) (c a : TreeAlg) :
    folded i c a * limb i = folded i c a := by
  rw [folded, mul_assoc, limb_sq]

theorem folded_mirror (i j : Branch) (c : TreeAlg) :
    folded i c (reg (mirror j)) = treeImage 0 (reg (mirror j)) * limb i +
      if j = i then entry (mirror j) (mirror j) c - entry 1 (mirror j) 1 else 0 := by
  let s := mirror j
  have hs : s * s = 1 := mirror_sq j
  have hn : s ≠ 1 := mirror_ne j
  have hi : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
  have hb : branchOf s = some j := branch_mirror j
  rw [folded, treeImage_initial, mul_assoc _ (1 + paired i c), add_mul, one_mul, paired_swap]
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun ⟨k,l⟩ => ?_)
  change limb i (scalarCopy (shift s) ((limb i + (1 - limb i) * paired i c) f)) (k,l) =
    limb i f (s⁻¹ * k,l) +
    (if j = i then entry s s c - entry 1 s 1 else (0 : DoubleOp)) f (k,l)
  rw [limb_apply]
  change (if branchOf k = some i then limb i f (s⁻¹ * k,l) +
    (paired i c f (s⁻¹ * k,l) - limb i (paired i c f) (s⁻¹ * k,l)) else 0) = _
  rw [hi, limb_apply, limb_apply]
  by_cases hk : k = 1
  · subst k
    by_cases h : j = i
    · subst i
      rw [if_pos rfl, branch_one, mul_one, hb]
      change _ = _ + (entry (mirror j) (mirror j) c f (1,l) - entry 1 (mirror j) 1 f (1,l))
      simp [entry_apply, Ne.symm (mirror_ne j)]
      exact (add_neg_cancel (f (s,l))).symm
    · simp [branch_one, hb, h]
  by_cases hy : k = s
  · subst k
    by_cases h : j = i
    · subst i
      rw [if_pos rfl, hs, hb, branch_one]
      change _ = _ + (entry (mirror j) (mirror j) c f (mirror j,l) -
        entry 1 (mirror j) 1 f (mirror j,l))
      simp [entry_apply, mirror_ne]
      change c.val (fiber f (1 * mirror j)) l = _
      rw [one_mul]
    · simp [hs, hb, branch_one, h]
  have hp : branchOf (s*k) = branchOf k :=
    branch_preserved j hk (fun e => hy (mul_left_cancel (e.trans hs.symm)))
  have hz : (if j = i then entry s s c - entry 1 s 1 else (0 : DoubleOp)) f (k,l) = 0 := by
    split
    · change entry s s c f (k,l) - entry 1 s 1 f (k,l) = 0
      simp [entry_apply, hk, hy]
    · rfl
  rw [hp, hz, add_zero]
  split <;> simp

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

def boundary (i : Branch) : TreeAlg := -reg (mirror i)

theorem boundary_sq (i : Branch) : boundary i * boundary i = 1 := by
  exact (neg_mul_neg (reg (mirror i)) (reg (mirror i))).trans
    ((map_mul reg _ _).symm.trans (by rw [mirror_sq, map_one]))

theorem entry_neg (i j : Reflections) (a : TreeAlg) : entry i j (-a) = -entry i j a := by
  change _ * amplify Reflections (-a.val) = _
  rw [map_neg, mul_neg]
  rfl

theorem treeImage_edge (j : Branch) :
    treeImage (Real.pi / 2) (reg (mirror j)) = treeImage 0 (reg (mirror j)) +
      ((entry 1 1 (reg (mirror j)) - entry (mirror j) (mirror j) (reg (mirror j))) -
        (entry 1 (mirror j) 1 + entry (mirror j) 1 1)) := by
  have h := treeImage_mirror_delta (Real.pi / 2) j
  simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, Complex.ofReal_one,
    Complex.ofReal_zero, one_smul, zero_sub, neg_smul, ← sub_eq_add_neg] at h
  rw [treeImage_initial, add_comm]
  exact sub_eq_iff_eq_add.mp h

theorem folded_cont (i : Branch) (c : TreeAlg) : Continuous (folded i c) :=
  ((continuous_const.mul (treeImage_bounded 0)).mul continuous_const).mul continuous_const

theorem treeImage_limb (i : Branch) (a : TreeAlg) :
    treeImage (Real.pi / 2) a * limb i = folded i (boundary i) a := by
  induction a using red_induction with
  | closed =>
    exact isClosed_eq ((treeImage_bounded _).mul continuous_const) (folded_cont _ _)
  | zero => simp [folded]
  | add a b ha hb =>
    rw [map_add, add_mul, ha, hb]
    simp only [folded, map_add, mul_add, add_mul]
    abel
  | smul z a ha =>
    rw [map_smul, smul_mul_assoc, ha]
    simp only [folded, map_smul, mul_smul_comm, smul_mul_assoc]
  | gen g =>
    induction g using mirror_induction with
    | one => rw [map_one, map_one, one_mul, folded_one]
    | gen j =>
      rw [treeImage_edge, folded_mirror, add_mul]
      congr 1
      by_cases h : j = i
      · subst j
        simp only [sub_mul, add_mul, entry_limb, branch_one, branch_mirror,
          if_pos, reduceCtorEq, if_false, boundary, entry_neg]
        abel
      · simp [sub_mul, add_mul, entry_limb, branch_one, branch_mirror, h]
    | mul a b ha hb =>
      rw [map_mul, map_mul, mul_assoc, hb, ← folded_left i (boundary i) (reg b),
        ← mul_assoc, ha, folded_mul i (boundary_sq i)]

theorem treeImage_root (a : TreeAlg) :
    treeImage (Real.pi / 2) a * entry 1 1 1 = entry 1 1 a := by
  induction a using red_induction with
  | closed =>
    exact isClosed_eq ((treeImage_bounded _).mul continuous_const)
      (continuous_const.mul (amplify_continuous.comp continuous_subtype_val))
  | zero => simp [entry]
  | add a b ha hb =>
    rw [map_add, add_mul, ha, hb]
    simp [entry, mul_add]
  | smul z a ha =>
    rw [map_smul, smul_mul_assoc, ha]
    simp [entry]
  | gen g =>
    induction g using mirror_induction with
    | one => rw [map_one, map_one, one_mul]
    | gen j =>
      rw [treeImage_edge, treeImage_initial]
      change (scalarCopy (shift (mirror j)) + _) * _ = _
      simp [add_mul, sub_mul, shift_entry, entry_mul, mirror_ne]
    | mul a b ha hb =>
      have he : entry 1 1 1 * entry 1 1 (reg b) = entry 1 1 (reg b) := by simp [entry_mul]
      rw [map_mul, map_mul, mul_assoc, hb, ← he, ← mul_assoc, ha]
      simp [entry_mul]

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

open Metric
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

omit [CompleteSpace A] in
theorem integral_bad_finite (y : A) (hy : IsIntegral ℂ y) :
    {z : ℂ | ¬ IsUnit (1 - z • y)}.Finite := by
  classical
  obtain ⟨p, hp, he⟩ := hy
  have hf : (spectrum ℂ y).Finite := by
    refine p.roots.toFinset.finite_toSet.subset ?_
    intro z hz
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp.ne_zero]
    have h := spectrum.subset_polynomial_aeval y p ⟨z, hz, rfl⟩
    change Polynomial.aeval y p = 0 at he
    rw [he, spectrum.mem_iff, sub_zero] at h
    by_contra hn
    exact h ((isUnit_iff_ne_zero.mpr (show p.eval z ≠ 0 from hn)).map (algebraMap ℂ A))
  refine (hf.image (fun z => z⁻¹)).subset ?_
  intro z hz
  have hn : z ≠ 0 := by
    rintro rfl
    exact hz (by simp)
  refine ⟨z⁻¹, ?_, inv_inv z⟩
  rw [spectrum.mem_iff]
  intro hu
  have hm := ((isUnit_iff_ne_zero.mpr hn).map (algebraMap ℂ A)).mul hu
  rw [mul_sub, ← map_mul, mul_inv_cancel₀ hn, map_one, ← Algebra.smul_def] at hm
  exact hz hm

omit [CompleteSpace A] in
theorem integral_join (V : Submodule ℂ A) {y : A} (hy : IsIntegral ℂ y)
    (hv : y ∈ V) (hu : IsUnit (1 - y)) :
    JoinedIn {x : A | IsUnit x ∧ x - 1 ∈ V} 1 (1 - y) := by
  let s := {z : ℂ | ¬ IsUnit (1 - z • y)}
  have hs : IsPathConnected sᶜ :=
    (integral_bad_finite y hy).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
  have h := hs.joinedIn 0 (show (0 : ℂ) ∈ sᶜ by simp [s])
    1 (show (1 : ℂ) ∈ sᶜ by simp [s, hu])
  have hc : Continuous (fun z : ℂ => (1 : A) - z • y) := by fun_prop
  have hm := h.map hc
  simp only [zero_smul, sub_zero, one_smul] at hm
  apply hm.mono
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨not_not.mp hz, ?_⟩
  rw [sub_right_comm, sub_self, zero_sub]
  exact V.neg_mem (V.smul_mem _ hv)

theorem close_join (V : Submodule ℂ A) {x : A} (hu : IsUnit x) (hv : x - 1 ∈ V) :
    ∃ ε > 0, ∀ y ∈ ball x ε, y - 1 ∈ V →
      JoinedIn {z : A | IsUnit z ∧ z - 1 ∈ V} x y := by
  obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp (show IsOpen {a : A | IsUnit a} from Units.isOpen) x hu
  refine ⟨ε, hε, fun y hy hy' => ?_⟩
  have hcv : Convex ℝ {z : A | z - 1 ∈ V} := by
    intro a ha b hb u v _ _ huv
    change u • a + v • b - 1 ∈ V
    rw [show u • a + v • b - 1 = u • (a - 1) + v • (b - 1) by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, huv, one_smul]]
    exact V.add_mem (V.smul_of_tower_mem _ ha) (V.smul_of_tower_mem _ hb)
  have hx : x ∈ ball x ε ∩ {z : A | z - 1 ∈ V} := ⟨mem_ball_self hε,hv⟩
  exact ((((convex_ball x ε).inter hcv).isPathConnected ⟨x, hx⟩).joinedIn x hx y
    ⟨hy,hy'⟩).mono fun z hz => ⟨he hz.1,hz.2⟩

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

def thin (p : TreeAlg) : Submodule ℂ DoubleOp :=
  Submodule.span ℂ {x | ∃ i j, x = entry i j p}

theorem thin_mem (p : TreeAlg) (i j : Reflections) : entry i j p ∈ thin p :=
  Submodule.subset_span ⟨i,j,rfl⟩

theorem thin_le (p : TreeAlg) : thin p ≤ finiteEntries := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,rfl⟩
  exact entry_mem _ _ _

def slab (p : TreeAlg) (s : Set Reflections) : Set DoubleOp :=
  insert 1 ((fun q : Reflections × Reflections => entry q.1 q.2 p) '' (s ×ˢ s))

theorem thin_supported {p : TreeAlg} {x : DoubleOp} (hx : x ∈ thin p) :
    ∃ s : Set Reflections, s.Finite ∧ x ∈ Submodule.span ℂ (slab p s) := by
  have hm {s t : Set Reflections} (h : s ⊆ t) :
      Submodule.span ℂ (slab p s) ≤ Submodule.span ℂ (slab p t) :=
    Submodule.span_mono (Set.insert_subset_insert (Set.image_mono (Set.prod_mono h h)))
  unfold thin at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,j,rfl⟩ := hx
    exact ⟨{i,j}, by simp, Submodule.subset_span
      (Or.inr ⟨(i,j), ⟨by simp, by simp⟩, rfl⟩)⟩
  | zero => exact ⟨∅, Set.finite_empty, Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨s,hs,hx⟩ := hx
    obtain ⟨t,ht,hy⟩ := hy
    exact ⟨s ∪ t, hs.union ht, Submodule.add_mem _
      (hm Set.subset_union_left hx) (hm Set.subset_union_right hy)⟩
  | smul z x _ hx =>
    obtain ⟨s,hs,hx⟩ := hx
    exact ⟨s,hs,Submodule.smul_mem _ _ hx⟩

theorem thin_integral {p : TreeAlg} (hp : p * p = p) {x : DoubleOp} (hx : x ∈ thin p) :
    IsIntegral ℂ x := by
  obtain ⟨s,hs,hx⟩ := thin_supported hx
  let V := Submodule.span ℂ (slab p s)
  have hi : (1 : DoubleOp) ∈ V := Submodule.subset_span (Or.inl rfl)
  have hm : ∀ a ∈ V, ∀ b ∈ V, a * b ∈ V := by
    intro a ha b hb
    unfold V at ha hb
    induction ha using Submodule.span_induction with
    | zero => rw [zero_mul]; exact V.zero_mem
    | add x y _ _ h k => rw [add_mul]; exact V.add_mem h k
    | smul z x _ h => rw [smul_mul_assoc]; exact V.smul_mem _ h
    | mem a ha =>
      induction hb using Submodule.span_induction with
      | zero => rw [mul_zero]; exact V.zero_mem
      | add x y _ _ h k => rw [mul_add]; exact V.add_mem h k
      | smul z x _ h => rw [mul_smul_comm]; exact V.smul_mem _ h
      | mem b hb =>
        rcases ha with rfl | ⟨⟨i,j⟩, hij, rfl⟩
        · rw [one_mul]; exact Submodule.subset_span hb
        rcases hb with rfl | ⟨⟨k,l⟩, hkl, rfl⟩
        · rw [mul_one]; exact Submodule.subset_span (Or.inr ⟨(i,j),hij,rfl⟩)
        rw [entry_mul, hp]
        split
        · exact Submodule.subset_span (Or.inr ⟨(i,l),⟨hij.1,hkl.2⟩,rfl⟩)
        · exact V.zero_mem
  let S : Subalgebra ℂ DoubleOp :=
    { V with
      mul_mem' := fun ha hb => hm _ ha _ hb
      algebraMap_mem' := fun z => by rw [Algebra.algebraMap_eq_smul_one]; exact V.smul_mem z hi }
  exact IsIntegral.of_mem_of_fg S
    (Submodule.fg_span (((hs.prod hs).image _).insert 1)) x hx

def compactGL := {x : DoubleOp | IsUnit x ∧ x - 1 ∈ finiteEntries.topologicalClosure}

theorem thin_compact {p : TreeAlg} {x : DoubleOp} (hx : x ∈ (thin p).topologicalClosure) :
    x ∈ finiteEntries.topologicalClosure := closure_mono (thin_le p) hx

theorem compact_connect {p : TreeAlg} (hp : p * p = p) {x : DoubleOp}
    (hu : IsUnit x) (hx : x - 1 ∈ (thin p).topologicalClosure) :
    JoinedIn compactGL 1 x := by
  obtain ⟨ε,hε,h⟩ := close_join _ hu (thin_compact hx)
  have hn : 1 - x ∈ (thin p).topologicalClosure := by
    rw [← neg_sub]; exact Submodule.neg_mem _ hx
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hn ε hε
  have hb : 1 - y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, sub_right_comm]
    rw [dist_eq_norm] at hd
    exact hd
  have hv : y ∈ finiteEntries.topologicalClosure := subset_closure (thin_le p hy)
  have hj := h (1-y) hb (by rw [sub_right_comm, sub_self, zero_sub]; exact Submodule.neg_mem _ hv)
  exact (integral_join _ (thin_integral hp hy) hv hj.target_mem.1).trans hj.symm

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

def keeps (p : TreeAlg) (u : DoubleOp) : Prop :=
  ∀ ⦃x⦄, x ∈ thin p → u * x ∈ thin p ∧ x * u ∈ thin p

variable {p : TreeAlg} {u v : DoubleOp}

theorem keeps_entries (h : ∀ j k, u * entry j k p ∈ thin p ∧ entry j k p * u ∈ thin p) :
    keeps p u := by
  intro x hx
  unfold thin at hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨j,k,rfl⟩ := hx; exact h j k
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]
    exact ⟨Submodule.add_mem _ hx.1 hy.1, Submodule.add_mem _ hx.2 hy.2⟩
  | smul z x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact ⟨Submodule.smul_mem _ _ hx.1, Submodule.smul_mem _ _ hx.2⟩

theorem keeps.sub (hu : keeps p u) (hv : keeps p v) : keeps p (u-v) := by
  intro x hx
  rw [sub_mul, mul_sub]
  exact ⟨Submodule.sub_mem _ (hu hx).1 (hv hx).1, Submodule.sub_mem _ (hu hx).2 (hv hx).2⟩

theorem keeps.add (hu : keeps p u) (hv : keeps p v) : keeps p (u+v) := by
  intro x hx
  rw [add_mul, mul_add]
  exact ⟨Submodule.add_mem _ (hu hx).1 (hv hx).1, Submodule.add_mem _ (hu hx).2 (hv hx).2⟩

theorem keeps.mul (hu : keeps p u) (hv : keeps p v) : keeps p (u*v) := by
  intro x hx
  rw [mul_assoc, ← mul_assoc x]
  exact ⟨(hu (hv hx).1).1, (hv (hu hx).2).2⟩

theorem keeps_shift (g : Reflections) : keeps p (treeImage 0 (reg g)) := by
  rw [treeImage_initial]
  change keeps p (scalarCopy (shift g))
  apply keeps_entries
  intro j k
  rw [shift_entry, entry_shift]
  exact ⟨thin_mem _ _ _, thin_mem _ _ _⟩

theorem keeps_limb (i : Branch) : keeps p (limb i) := by
  apply keeps_entries
  intro j k
  rw [limb_entry, entry_limb]
  constructor <;> split
  · exact thin_mem _ _ _
  · exact Submodule.zero_mem _
  · exact thin_mem _ _ _
  · exact Submodule.zero_mem _

theorem keeps_entry (i j : Reflections) {c : TreeAlg} (h : c*p = p ∨ c*p = -p)
    (h' : p*c = p ∨ p*c = -p) : keeps p (entry i j c) := by
  apply keeps_entries
  intro k l
  rw [entry_mul, entry_mul]
  constructor
  · split
    · rcases h with he|he
      · rw [he]; exact thin_mem _ _ _
      · rw [he, entry_neg]; exact Submodule.neg_mem _ (thin_mem _ _ _)
    · exact Submodule.zero_mem _
  · split
    · rcases h' with he|he
      · rw [he]; exact thin_mem _ _ _
      · rw [he, entry_neg]; exact Submodule.neg_mem _ (thin_mem _ _ _)
    · exact Submodule.zero_mem _

theorem keeps_scalar (i j : Reflections) : keeps p (entry i j 1) :=
  keeps_entry _ _ (.inl (one_mul _)) (.inl (mul_one _))

theorem keeps_folded (i : Branch) {c : TreeAlg} (hc : c*c = 1)
    (h : c*p = p ∨ c*p = -p) (h' : p*c = p ∨ p*c = -p) (g : Reflections) :
    keeps p (folded i c (reg g)) := by
  induction g using mirror_induction with
  | one => rw [map_one, folded_one]; exact keeps_limb _
  | gen j =>
    rw [folded_mirror]
    split
    · exact ((keeps_shift _).mul (keeps_limb _)).add
        ((keeps_entry _ _ h h').sub (keeps_scalar _ _))
    · rw [add_zero]; exact (keeps_shift _).mul (keeps_limb _)
  | mul a b ha hb => rw [map_mul, ← folded_mul i hc]; exact ha.mul hb

theorem keeps_plus (i : Branch) (g : Reflections) : keeps p (folded i 1 (reg g)) :=
  keeps_folded _ (one_mul _) (.inl (one_mul _)) (.inl (mul_one _)) _

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

def signProjection (i : Branch) : TreeAlg := (2 : ℂ)⁻¹ • (1 - boundary i)

theorem sign_left (i : Branch) : boundary i * signProjection i = -signProjection i := by
  rw [signProjection, mul_smul_comm, mul_sub, mul_one, boundary_sq, ← smul_neg, neg_sub]

theorem sign_right (i : Branch) : signProjection i * boundary i = -signProjection i := by
  rw [signProjection, smul_mul_assoc, sub_mul, one_mul, boundary_sq, ← smul_neg, neg_sub]

theorem sign_sq (i : Branch) : signProjection i * signProjection i = signProjection i := by
  conv_lhs => lhs; rw [signProjection]
  rw [smul_mul_assoc, sub_mul, one_mul, sign_left, sub_neg_eq_add, ← two_smul ℂ,
    inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

theorem sign_entry (i : Branch) (x y : Reflections) :
    entry x y (boundary i) - entry x y 1 ∈ thin (signProjection i) := by
  have he : entry x y (boundary i) - entry x y 1 =
      -(2 : ℂ) • entry x y (signProjection i) := by
    simp only [signProjection, entry, Subalgebra.coe_smul, Subalgebra.coe_sub,
      map_smul, map_sub, mul_smul_comm, mul_sub, neg_smul, smul_inv_smul₀
        (by norm_num : (2 : ℂ) ≠ 0), neg_sub]
  rw [he]
  exact Submodule.smul_mem _ _ (thin_mem _ _ _)

theorem branch_scalar_word (i : Branch) (g : Reflections) :
    folded i 1 (reg g) - treeImage 0 (reg g) * limb i ∈ thin 1 := by
  induction g using mirror_induction with
  | one => simp [folded_one]
  | gen j =>
    rw [folded_mirror, add_sub_cancel_left]
    split
    · exact Submodule.sub_mem _ (thin_mem _ _ _) (thin_mem _ _ _)
    · exact Submodule.zero_mem _
  | mul a b ha hb =>
    have h := (keeps_plus (p := 1) i b ha).2
    have k := (keeps_shift (p := 1) a hb).1
    have m := (thin 1).add_mem h k
    rw [sub_mul, mul_assoc (treeImage 0 _) (limb i), folded_left,
      mul_sub, sub_add_sub_cancel, folded_mul i (one_mul _), ← mul_assoc, ← map_mul,
      ← map_mul, ← map_mul] at m
    exact m

theorem branch_sign_word (i : Branch) (g : Reflections) :
    folded i (boundary i) (reg g) - folded i 1 (reg g) ∈ thin (signProjection i) := by
  induction g using mirror_induction with
  | one => simp [folded_one]
  | gen j =>
    rw [folded_mirror, folded_mirror, add_sub_add_left_eq_sub]
    split
    · rw [sub_sub_sub_cancel_right]; exact sign_entry _ _ _
    · simp
  | mul a b ha hb =>
    have h := (keeps_plus (p := signProjection i) i b ha).2
    have k := (keeps_folded i (boundary_sq i) (.inr (sign_left i))
      (.inr (sign_right i)) a hb).1
    have m := (thin _).add_mem k h
    rw [mul_sub, sub_mul, sub_add_sub_cancel, folded_mul i (boundary_sq i),
      folded_mul i (one_mul _), ← map_mul] at m
    exact m

theorem folded_add (i : Branch) (c a b : TreeAlg) :
    folded i c (a+b) = folded i c a + folded i c b := by
  rw [folded, map_add, mul_add (limb i), add_mul, add_mul]
  rfl

theorem folded_smul (i : Branch) (c a : TreeAlg) (z : ℂ) :
    folded i c (z • a) = z • folded i c a := by
  rw [folded, map_smul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
  rfl

theorem branch_scalar (i : Branch) (a : TreeAlg) :
    folded i 1 a - treeImage 0 a * limb i ∈ (thin 1).topologicalClosure := by
  induction a using red_induction with
  | closed =>
    exact (thin 1).isClosed_topologicalClosure.preimage
      ((folded_cont _ _).sub ((treeImage_bounded _).mul continuous_const))
  | zero => simp [folded]
  | gen g => exact subset_closure (branch_scalar_word i g)
  | add x y hx hy =>
    rw [folded_add, map_add, add_mul, add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  | smul z x hx =>
    rw [folded_smul, map_smul, smul_mul_assoc, ← smul_sub]
    exact Submodule.smul_mem _ _ hx

theorem branch_sign (i : Branch) (a : TreeAlg) :
    folded i (boundary i) a - folded i 1 a ∈ (thin (signProjection i)).topologicalClosure := by
  induction a using red_induction with
  | closed =>
    exact (thin _).isClosed_topologicalClosure.preimage
      ((folded_cont _ _).sub (folded_cont _ _))
  | zero => simp [folded]
  | gen g => exact subset_closure (branch_sign_word i g)
  | add x y hx hy =>
    rw [folded_add, folded_add, add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  | smul z x hx =>
    rw [folded_smul, folded_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ hx

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

def cells := finiteEntries.topologicalClosure

theorem cells_mul {x y : DoubleOp} (hx : x ∈ cells) (hy : y ∈ cells) : x*y ∈ cells := by
  have hm : Set.MapsTo (fun z => z*y) (finiteEntries : Set DoubleOp) (cells : Set DoubleOp) := by
    intro z hz
    have hh : Set.MapsTo (fun w => z*w) (finiteEntries : Set DoubleOp)
        (finiteEntries : Set DoubleOp) := fun _ hw => finiteEntries_mul hz hw
    exact hh.closure (continuous_const.mul continuous_id) hy
  have he := hm.closure (continuous_id.mul continuous_const) hx
  rwa [show closure (cells : Set DoubleOp) = cells from
    finiteEntries.isClosed_topologicalClosure.closure_eq] at he

theorem compactGL_mul {x y : DoubleOp} (hx : x ∈ compactGL) (hy : y ∈ compactGL) :
    x*y ∈ compactGL := by
  refine ⟨hx.1.mul hy.1, ?_⟩
  have he : x*y - 1 = (x-1)*(y-1) + (x-1) + (y-1) := by
    rw [sub_mul, one_mul, mul_sub, mul_one]
    abel
  rw [he]
  exact cells.add_mem (cells.add_mem (cells_mul hx.2 hy.2) hx.2) hy.2

theorem compact_join_mul {x y z w : DoubleOp} (hx : JoinedIn compactGL x y)
    (hz : JoinedIn compactGL z w) : JoinedIn compactGL (x*z) (y*w) := by
  apply (hx.mul hz).mono
  rintro _ ⟨a,ha,b,hb,rfl⟩
  exact compactGL_mul ha hb

theorem compact_join_one {x y : DoubleOp} (hx : JoinedIn compactGL 1 x)
    (hy : JoinedIn compactGL 1 y) : JoinedIn compactGL 1 (x*y) := by
  simpa only [one_mul] using compact_join_mul hx hy

theorem compact_join_sum {J : Type*} (d : J → DoubleOp)
    (hd : ∀ i, JoinedIn compactGL 1 (1 + d i))
    (hz : ∀ i j, i ≠ j → d i * d j = 0) (s : Finset J) :
    JoinedIn compactGL 1 (1 + ∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, add_zero]
    exact JoinedIn.refl ⟨isUnit_one, by simp⟩
  | @insert i t hi ih =>
    have he : d i * (∑ j ∈ t, d j) = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => hz _ _ (by rintro rfl; contradiction)
    have h := compact_join_one (hd i) ih
    rw [add_mul, one_mul, mul_add, mul_one, he, add_zero, add_assoc, add_comm _ (d i)] at h
    rw [Finset.sum_insert hi]
    exact h

theorem thin_right {p : TreeAlg} {x : DoubleOp} (hx : x ∈ (thin p).topologicalClosure)
    (f : TreeAlg → DoubleOp) (hc : Continuous f) (hz : f 0 = 0)
    (ha : ∀ a b, f (a+b) = f a + f b) (hs : ∀ z : ℂ, ∀ a, f (z • a) = z • f a)
    (hg : ∀ g, keeps p (f (reg g))) (a : TreeAlg) :
    x * f a ∈ (thin p).topologicalClosure := by
  induction a using red_induction with
  | closed =>
    exact (thin p).isClosed_topologicalClosure.preimage (continuous_const.mul hc)
  | zero => simp [hz]
  | gen g =>
    have hm : Set.MapsTo (fun y => y * f (reg g)) (thin p : Set DoubleOp)
        (thin p : Set DoubleOp) := fun _ hy => (hg g hy).2
    exact hm.closure (continuous_id.mul continuous_const) hx
  | add a b hu hv =>
    rw [ha, mul_add]
    exact Submodule.add_mem _ hu hv
  | smul z a hu =>
    rw [hs, mul_smul_comm]
    exact Submodule.smul_mem _ _ hu

theorem thin_right_plus {p : TreeAlg} {x : DoubleOp} (hx : x ∈ (thin p).topologicalClosure)
    (i : Branch) (a : TreeAlg) : x * folded i 1 a ∈ (thin p).topologicalClosure :=
  thin_right hx _ (folded_cont i 1) (by simp [folded]) (folded_add _ _)
    (fun z b => folded_smul _ _ b z) (keeps_plus i) a

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

def rootCell : DoubleOp := entry 1 1 1

theorem root_sq : rootCell * rootCell = rootCell := by simp [rootCell, entry_mul]

theorem root_limb (i : Branch) : rootCell * limb i = 0 := by
  simp [rootCell, entry_limb, branch_one]

theorem limb_root (i : Branch) : limb i * rootCell = 0 := by
  simp [rootCell, limb_entry, branch_one]

theorem limb_total : rootCell + ∑ i : Branch, limb i = 1 := by
  have he : ∑ i : Branch, limb i = limb none + (limb (some false) + limb (some true)) := by
    rw [Fintype.sum_option, Fintype.sum_bool, add_comm (limb (some true))]
  rw [he]
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun ⟨k,l⟩ => ?_)
  change entry 1 1 1 f (k,l) + (limb none f (k,l) +
    (limb (some false) f (k,l) + limb (some true) f (k,l))) = f (k,l)
  rw [entry_apply, limb_apply, limb_apply, limb_apply]
  by_cases hk : k = 1
  · subst k; simp [branch_one]; rfl
  have hn := mt (branch_none k).mp hk
  rcases hb : branchOf k with _ | (_ | (_ | _)) <;> simp_all

theorem split_blocks (x : DoubleOp) : x = x * rootCell + ∑ i : Branch, x * limb i := by
  rw [← Finset.mul_sum, ← mul_add, limb_total, mul_one]

def compareTree (a : TreeAlg) : DoubleOp := rootCell + ∑ i : Branch, folded i 1 a

theorem compareTree_root (a : TreeAlg) : compareTree a * rootCell = rootCell := by
  rw [compareTree, add_mul, root_sq, Finset.sum_mul]
  simp [folded, mul_assoc, limb_root]

theorem compareTree_limb (a : TreeAlg) (i : Branch) :
    compareTree a * limb i = folded i 1 a := by
  rw [compareTree, add_mul, root_limb, zero_add, Finset.sum_mul,
    Finset.sum_eq_single i, folded_right]
  · intro j _ h
    rw [folded, mul_assoc, limb_disjoint h, mul_zero]
  · simp

theorem compareTree_mul (a b : TreeAlg) : compareTree a * compareTree b = compareTree (a*b) := by
  conv_lhs => rhs; unfold compareTree
  rw [mul_add, compareTree_root, Finset.mul_sum]
  conv_rhs => unfold compareTree
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← folded_left i 1 b, ← mul_assoc, compareTree_limb, folded_mul i (one_mul _)]

def compareUnit (a : TreeAlgˣ) : DoubleOpˣ where
  val := compareTree a.val
  inv := compareTree a.inv
  val_inv := by rw [compareTree_mul, a.val_inv]; simpa [compareTree, folded_one] using limb_total
  inv_val := by rw [compareTree_mul, a.inv_val]; simpa [compareTree, folded_one] using limb_total

theorem scalar_root (a : TreeAlg) : treeImage 0 a * rootCell ∈ (thin 1).topologicalClosure := by
  induction a using red_induction with
  | closed =>
    exact (thin 1).isClosed_topologicalClosure.preimage
      ((treeImage_bounded 0).mul continuous_const)
  | zero => simp
  | gen g => exact subset_closure ((keeps_shift g (thin_mem 1 1 1)).1)
  | add a b ha hb =>
    rw [map_add, add_mul]; exact Submodule.add_mem _ ha hb
  | smul z a ha =>
    rw [map_smul, smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

theorem compare_delta (a : TreeAlg) :
    compareTree a - treeImage 0 a ∈ (thin 1).topologicalClosure := by
  rw [compareTree, split_blocks (treeImage 0 a), add_sub_add_comm, ← Finset.sum_sub_distrib]
  exact Submodule.add_mem _ (Submodule.sub_mem _ (subset_closure (thin_mem 1 1 1))
    (scalar_root a)) (Submodule.sum_mem _ fun i _ => branch_scalar i a)

theorem compare_join (a : TreeAlgˣ) :
    JoinedIn compactGL 1 (treeImage (Real.pi / 2) a.val * compareTree a.inv) := by
  have h' : JoinedIn compactGL 1 (treeImage 0 a.val * compareTree a.inv) := by
    have hu : IsUnit (treeImage 0 a.val * compareTree a.inv) := (treeImage_unit 0 a.isUnit).mul (compareUnit a⁻¹).isUnit
    apply compact_connect (one_mul (1 : TreeAlg)) hu
    have he : compareTree a.val * compareTree a.inv = 1 := (compareUnit a).val_inv
    rw [← he, ← sub_mul, ← neg_sub (compareTree a.val), neg_mul,
      show compareTree a.inv = rootCell + ∑ i : Branch, folded i 1 a.inv from rfl, mul_add, Finset.mul_sum]
    apply Submodule.neg_mem
    apply Submodule.add_mem
    · have hm : Set.MapsTo (fun z => z * rootCell) (thin 1 : Set DoubleOp)
          (thin 1 : Set DoubleOp) := fun _ hz => (keeps_scalar 1 1 hz).2
      exact hm.closure (continuous_id.mul continuous_const) (compare_delta _)
    · exact Submodule.sum_mem _ fun i _ => thin_right_plus (compare_delta _) _ _
  have hj := compact_join_one (compact_ratio_path a) h'
  rwa [mul_assoc, ← mul_assoc (treeImage 0 a.inv), ← map_mul, a.inv_val, map_one,
    one_mul] at hj

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

theorem corner_join_mul {x y e : DoubleOp} (he : e*e = e) (hx : x*e = x) (hy : e*y = y) :
    (1 + (x-e)) * (1 + (y-e)) = 1 + (x*y-e) := by
  rw [add_mul, one_mul, mul_add, mul_one, sub_mul, mul_sub, mul_sub, hx, hy, he]
  abel

theorem folded_unit (i : Branch) {c : TreeAlg} (hc : c*c = 1) (a : TreeAlgˣ) :
    IsUnit (1 + (folded i c a.val - limb i)) := by
  refine ⟨⟨_, 1 + (folded i c a.inv - limb i), ?_, ?_⟩, rfl⟩
  · rw [corner_join_mul (limb_sq _) (folded_right _ _ _) (folded_left _ _ _),
      folded_mul i hc, a.val_inv, folded_one, sub_self, add_zero]
  · rw [corner_join_mul (limb_sq _) (folded_right _ _ _) (folded_left _ _ _),
      folded_mul i hc, a.inv_val, folded_one, sub_self, add_zero]

def limbDelta (a : TreeAlgˣ) (i : Branch) :=
  folded i (boundary i) a.val * folded i 1 a.inv - limb i

theorem limbDelta_join (a : TreeAlgˣ) (i : Branch) :
    JoinedIn compactGL 1 (1 + limbDelta a i) := by
  apply compact_connect (sign_sq i)
  · unfold limbDelta
    rw [← corner_join_mul (limb_sq _) (folded_right _ _ _) (folded_left _ _ _)]
    exact (folded_unit _ (boundary_sq _) a).mul (folded_unit _ (one_mul _) a⁻¹)
  · have h := thin_right_plus (branch_sign i a.val) i a.inv
    rw [sub_mul, folded_mul i (one_mul _), a.val_inv, folded_one] at h
    rw [add_sub_cancel_left]
    exact h

theorem limbDelta_left (a : TreeAlgˣ) (i : Branch) :
    limb i * limbDelta a i = limbDelta a i := by
  rw [limbDelta, mul_sub, ← mul_assoc, folded_left, limb_sq]

theorem limbDelta_right (a : TreeAlgˣ) (i : Branch) :
    limbDelta a i * limb i = limbDelta a i := by
  rw [limbDelta, sub_mul, mul_assoc, folded_right, limb_sq]

theorem limbDelta_total (a : TreeAlgˣ) :
    JoinedIn compactGL 1 (1 + ∑ i : Branch, limbDelta a i) := by
  apply compact_join_sum _ (limbDelta_join a)
  intro i j h
  rw [← limbDelta_right a i, ← limbDelta_left a j, mul_assoc,
    ← mul_assoc (limb i), limb_disjoint h, zero_mul, mul_zero]

def rootDiag (a : TreeAlg) : DoubleOp := 1 + (entry 1 1 a - rootCell)

theorem rootDiag_mul (a b : TreeAlg) : rootDiag a * rootDiag b = rootDiag (a*b) := by
  have hx : entry 1 1 a * rootCell = entry 1 1 a := by simp [rootCell, entry_mul]
  have hy : rootCell * entry 1 1 b = entry 1 1 b := by simp [rootCell, entry_mul]
  rw [rootDiag, rootDiag, corner_join_mul root_sq hx hy, entry_mul, if_pos rfl]
  rfl

theorem rootDiag_mem (a : TreeAlgˣ) : rootDiag a.val ∈ compactGL := by
  constructor
  · refine ⟨⟨rootDiag a.val, rootDiag a.inv, ?_, ?_⟩,rfl⟩
    · rw [rootDiag_mul, a.val_inv, rootDiag, ← show rootCell = entry 1 1 1 from rfl,
        sub_self, add_zero]
    · rw [rootDiag_mul, a.inv_val, rootDiag, ← show rootCell = entry 1 1 1 from rfl,
        sub_self, add_zero]
  · rw [rootDiag, add_sub_cancel_left]
    exact subset_closure (finiteEntries.sub_mem (entry_mem _ _ _) (entry_mem _ _ _))

theorem rootDiag_limb (a : TreeAlg) (i : Branch) : rootDiag a * limb i = limb i := by
  simp [rootDiag, add_mul, sub_mul, entry_limb, branch_one, root_limb]

theorem root_factor (a : TreeAlgˣ) :
    rootDiag a.val * (1 + ∑ i : Branch, limbDelta a i) =
      treeImage (Real.pi / 2) a.val * compareTree a.inv := by
  have he (i : Branch) : rootDiag a.val * limbDelta a i = limbDelta a i := by
    rw [← limbDelta_left a i, ← mul_assoc, rootDiag_limb]
  have hm (i : Branch) : treeImage (Real.pi / 2) a.val * folded i 1 a.inv =
      folded i (boundary i) a.val * folded i 1 a.inv := by
    rw [← folded_left i 1 a.inv, ← mul_assoc, treeImage_limb, folded_left]
  have hr : treeImage (Real.pi / 2) a.val * rootCell = entry 1 1 a.val := treeImage_root _
  rw [mul_add, mul_one, Finset.mul_sum, compareTree, mul_add, hr, Finset.mul_sum]
  simp only [he, hm]
  simp only [limbDelta, Finset.sum_sub_distrib, rootDiag]
  rw [← limb_total]
  abel

theorem root_join (a : TreeAlgˣ) : JoinedIn compactGL 1 (rootDiag a.val) := by
  have h := compact_join_mul (JoinedIn.refl (rootDiag_mem a)) (limbDelta_total a)
  rw [mul_one, root_factor] at h
  exact (compare_join a).trans h.symm

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

open Filter Topology

abbrev TreeSet := Finset Reflections

def cut (s : TreeSet) : DoubleOp := mask {p | p.1 ∈ s}

theorem cut_apply (s : TreeSet) (f : DoubleSpace) (k l : Reflections) :
    cut s f (k,l) = if k ∈ s then f (k,l) else 0 := by
  classical
  simp only [cut, mask_apply, Set.mem_ofPred_eq]

theorem cut_sq (s : TreeSet) : cut s * cut s = cut s := mask_sq _

theorem cut_norm (s : TreeSet) : ‖cut s‖ ≤ 1 := mask_norm _

theorem cut_sum (s : TreeSet) : cut s = ∑ i ∈ s, entry i i 1 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine ContinuousLinearMap.ext fun f => lp.ext (funext fun ⟨k,l⟩ => ?_)
    rw [cut_apply, if_neg (Finset.notMem_empty k)]
    rfl
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, ← ih]
    refine ContinuousLinearMap.ext fun f => lp.ext (funext fun ⟨k,l⟩ => ?_)
    change cut _ f (k,l) = entry i i 1 f (k,l) + cut t f (k,l)
    rw [cut_apply, entry_apply, cut_apply]
    by_cases h : k = i
    · subst k; simp [hi]; rfl
    · simp [h]

theorem cut_entry (s : TreeSet) (i j : Reflections) (a : TreeAlg) :
    cut s * entry i j a = if i ∈ s then entry i j a else 0 := by
  rw [cut_sum, Finset.sum_mul]
  simp [entry_mul, Finset.sum_ite_eq']

theorem entry_cut (s : TreeSet) (i j : Reflections) (a : TreeAlg) :
    entry i j a * cut s = if j ∈ s then entry i j a else 0 := by
  rw [cut_sum, Finset.mul_sum]
  simp [entry_mul, Finset.sum_ite_eq]

theorem cut_eventual {x : DoubleOp} (hx : x ∈ finiteEntries) :
    ∀ᶠ s : TreeSet in atTop, cut s * x * cut s = x := by
  unfold finiteEntries at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,j,a,rfl⟩ := hx
    filter_upwards [eventually_ge_atTop ({i,j} : TreeSet)] with s hs
    rw [cut_entry, if_pos (hs (by simp : i ∈ ({i,j} : TreeSet))), entry_cut,
      if_pos (hs (by simp : j ∈ ({i,j} : TreeSet)))]
  | zero => simp
  | add x y _ _ hx hy =>
    filter_upwards [hx,hy] with s h k
    rw [mul_add, add_mul, h, k]
  | smul z x _ hx =>
    filter_upwards [hx] with s h
    rw [mul_smul_comm, smul_mul_assoc, h]

theorem cut_dist (s : TreeSet) (x y : DoubleOp) :
    dist (cut s * x * cut s) (cut s * y * cut s) ≤ dist x y := by
  rw [dist_eq_norm, ← sub_mul, ← mul_sub, dist_eq_norm]
  exact (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (cut_norm s)).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (cut_norm s))))

theorem cut_limit {x : DoubleOp} (hx : x ∈ finiteEntries.topologicalClosure) :
    Tendsto (fun s => cut s * x * cut s) atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx (ε/2) (half_pos hε)
  filter_upwards [cut_eventual hy] with s hs
  have h := cut_dist s x y
  rw [hs] at h
  exact (dist_triangle _ y _).trans_lt (by linarith [dist_comm x y])

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

open Filter Topology

def squeeze (s : TreeSet) (x : DoubleOp) : DoubleOp := 1 + cut s * (x-1) * cut s

theorem squeeze_dist (s : TreeSet) (x y : DoubleOp) :
    dist (squeeze s x) (squeeze s y) ≤ dist x y := by
  rw [squeeze, squeeze, dist_add_left]
  simpa only [dist_sub_right] using cut_dist s (x-1) (y-1)

theorem squeeze_limit {x : DoubleOp} (hx : x-1 ∈ finiteEntries.topologicalClosure) :
    Tendsto (fun q : TreeSet × DoubleOp => squeeze q.1 q.2) (atTop ×ˢ 𝓝 x) (𝓝 x) := by
  have h : Tendsto (fun s => squeeze s x) atTop (𝓝 x) := by
    have h' := (cut_limit hx).const_add (1 : DoubleOp)
    rw [add_sub_cancel] at h'
    exact h'
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h₁ : Tendsto (fun q : TreeSet × DoubleOp => squeeze q.1 x)
      (atTop ×ˢ 𝓝 x) (𝓝 x) := h.comp tendsto_fst
  have h₂ : Tendsto (fun q : TreeSet × DoubleOp => q.2) (atTop ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
  filter_upwards [Metric.tendsto_nhds.mp h₁ (ε/2) (half_pos hε),
    Metric.tendsto_nhds.mp h₂ (ε/2) (half_pos hε)] with q hq hk
  exact (dist_triangle _ (squeeze q.1 x) _).trans_lt
    (by linarith [squeeze_dist q.1 q.2 x])

theorem squeeze_uniform {K : Set DoubleOp} (hK : IsCompact K)
    (h : ∀ x ∈ K, IsUnit x ∧ x - 1 ∈ finiteEntries.topologicalClosure) :
    ∀ᶠ s : TreeSet in atTop, ∀ x ∈ K, IsUnit (squeeze s x) := by
  have he : ∀ᶠ q : TreeSet × DoubleOp in atTop ×ˢ 𝓝ˢ K, IsUnit (squeeze q.1 q.2) := by
    rw [hK.prod_nhdsSet_eq_biSup]
    apply eventually_iSup.mpr
    intro x
    apply eventually_iSup.mpr
    intro hx
    exact (squeeze_limit (h x hx).2).eventually
      (Units.isOpen.eventually_mem (h x hx).1)
  exact he.curry.mono fun _ hx => hx.self_of_nhdsSet

theorem squeeze_cont (s : TreeSet) : Continuous (squeeze s) := by unfold squeeze; fun_prop

theorem squeeze_comm (s : TreeSet) (x : DoubleOp) :
    squeeze s x * cut s = cut s * squeeze s x := by
  rw [squeeze, add_mul, one_mul, mul_assoc _ (cut s), cut_sq, mul_add, mul_one,
    ← mul_assoc, ← mul_assoc, cut_sq]

theorem squeeze_one (s : TreeSet) : squeeze s 1 = 1 := by simp [squeeze]

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

def rootLift (x : Hilbert Reflections) : DoubleSpace :=
  ⟨fun p => if p.1 = 1 then x p.2 else 0, memℓp_gen (by
    have h : Summable (fun p : Reflections × Reflections =>
        ‖if p.1 = 1 then x p.2 else (0 : ℂ)‖ ^ 2) := by
      rw [summable_prod_of_nonneg (fun _ => sq_nonneg _)]
      constructor
      · intro i
        by_cases hi : i = 1
        · simpa [hi] using hilbert_summable x
        · simp [hi]
      · have he (i : Reflections) : (∑' j, ‖if i = 1 then x j else (0 : ℂ)‖ ^ 2) =
            if i = 1 then ‖x‖ ^ 2 else 0 := by
          split <;> simp_all [hilbert_square]
        simp_rw [he]
        exact (hasSum_ite_eq (1 : Reflections) (‖x‖ ^ 2)).summable
    simpa using h)⟩

theorem rootLift_fiber (x : Hilbert Reflections) (k : Reflections) :
    fiber (rootLift x) k = if k = 1 then x else 0 := by
  refine lp.ext (funext fun j => ?_)
  change (if k = 1 then x j else 0) = _
  split <;> rfl

theorem rootLift_norm (x : Hilbert Reflections) : ‖rootLift x‖ = ‖x‖ := by
  have he : ‖rootLift x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [fiber_square]
    have h (k : Reflections) : ‖fiber (rootLift x) k‖ ^ 2 =
        if k = 1 then ‖x‖ ^ 2 else 0 := by
      rw [rootLift_fiber]; split <;> simp
    simp_rw [h]
    rw [tsum_ite_eq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem entry_norm (a : TreeAlg) : ‖entry 1 1 a‖ = ‖a‖ := by
  apply le_antisymm
  · have he : entry 1 1 a = mask {p : Reflections × Reflections | p.1 = 1} *
        amplify Reflections a.val := by
      rw [entry, inv_one, mul_one, map_one, scalarCopy, map_one, mul_one, transpose_sq, mul_one]
    rw [he]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (mask_norm _)).trans
      (amplify_norm _))
  change ‖a.val‖ ≤ _
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have he : entry 1 1 a (rootLift x) = rootLift (a.val x) := by
    refine lp.ext (funext fun ⟨k,l⟩ => ?_)
    rw [entry_apply, rootLift_fiber, if_pos rfl]
    rfl
  simpa only [he, rootLift_norm] using (entry 1 1 a).le_opNorm (rootLift x)

def coreEntry : TreeAlg →ₗ[ℂ] DoubleOp where
  toFun := entry 1 1
  map_add' a b := by simp [entry, mul_add]
  map_smul' c a := by simp [entry]

theorem core_isometry : Isometry coreEntry := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact entry_norm _

def coord (i j : Reflections) (x : DoubleOp) := entry 1 i 1 * x * entry j 1 1

theorem coord_cont (i j : Reflections) : Continuous (coord i j) := by unfold coord; fun_prop

theorem coord_entry (i j k l : Reflections) (a : TreeAlg) :
    coord i j (entry k l a) = if i = k ∧ l = j then coreEntry a else 0 := by
  unfold coord
  by_cases h : i = k <;> simp [entry_mul, h, coreEntry]

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

theorem core_mul (a b : TreeAlg) : coreEntry (a*b) = coreEntry a * coreEntry b := by
  change entry 1 1 (a*b) = entry 1 1 a * entry 1 1 b
  rw [entry_mul, if_pos rfl]

theorem coord_one (i j : Reflections) :
    coord i j 1 = if i = j then coreEntry 1 else 0 := by
  rw [coord, mul_one, entry_mul, one_mul]
  rfl

theorem coord_cells {x : DoubleOp} (hx : x ∈ finiteEntries.topologicalClosure)
    (i j : Reflections) : coord i j x ∈ coreEntry.range := by
  have hc : IsClosed (coreEntry.range : Set DoubleOp) :=
    core_isometry.isClosedEmbedding.isClosed_range
  refine closure_minimal ?_ (hc.preimage (coord_cont i j)) hx
  intro y hy
  change coord i j y ∈ coreEntry.range
  change y ∈ Submodule.span ℂ {x | ∃ i j a, x = entry i j a} at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k,l,a,rfl⟩ := hy
    rw [coord_entry]
    split
    · exact LinearMap.mem_range_self _ _
    · exact Submodule.zero_mem _
  | zero => simp [coord]
  | add a b _ _ ha hb =>
    rw [coord, mul_add, add_mul]
    exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [coord, mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ _ ha

theorem coord_mul {s : TreeSet} {x : DoubleOp} (hx : x * cut s = cut s * x)
    (y : DoubleOp) (i j : s) :
    coord i j (x*y) = ∑ k : s, coord i k x * coord k j y := by
  have h : entry 1 i 1 * x * cut s = entry 1 i 1 * x := by
    rw [mul_assoc, hx, ← mul_assoc, entry_cut, if_pos i.property]
  have he : cut s = ∑ k : s, entry k 1 1 * entry 1 k 1 := by
    simp only [entry_mul, if_pos, one_mul, cut_sum]
    exact (Finset.sum_coe_sort s (fun k => entry k k 1)).symm
  unfold coord
  conv_lhs => rw [← mul_assoc, ← h, he, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  simp only [mul_assoc]

def cutAlg (s : TreeSet) : Subalgebra ℂ DoubleOp where
  carrier := {x | x * cut s = cut s * x ∧ ∀ i j : s, coord i j x ∈ coreEntry.range}
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    constructor
    · rw [add_mul, mul_add, hx, hy]
    intro i j
    rw [coord, mul_add, add_mul]
    exact Submodule.add_mem _ (hx' i j) (hy' i j)
  mul_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    constructor
    · rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
    intro i j
    rw [coord_mul hx y i j]
    apply Submodule.sum_mem
    intro k _
    obtain ⟨a,ha⟩ := hx' i k
    obtain ⟨b,hb⟩ := hy' k j
    exact ⟨a*b, by rw [core_mul, ha, hb]⟩
  algebraMap_mem' := by
    intro z
    refine ⟨Algebra.commutes z _, ?_⟩
    intro i j
    rw [Algebra.algebraMap_eq_smul_one, coord, mul_smul_comm, smul_mul_assoc]
    apply Submodule.smul_mem
    change coord i j 1 ∈ _
    rw [coord_one]
    split
    · exact LinearMap.mem_range_self _ _
    · exact Submodule.zero_mem _

instance cutAlg_closed (s : TreeSet) : IsClosed (cutAlg s : Set DoubleOp) := by
  apply IsClosed.inter (isClosed_eq (continuous_id.mul continuous_const)
    (continuous_const.mul continuous_id))
  change IsClosed {x | ∀ i j : s, coord i j x ∈ coreEntry.range}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i : s => isClosed_iInter fun j : s =>
    core_isometry.isClosedEmbedding.isClosed_range.preimage (coord_cont i j)

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

theorem coord_squeeze (s : TreeSet) (x : DoubleOp) (i j : s) :
    coord i j (squeeze s x) = coord i j x := by
  rw [coord, squeeze, mul_add, ← mul_assoc _ _ (cut s), ← mul_assoc, entry_cut,
    if_pos i.property, add_mul, mul_assoc _ (cut s), cut_entry, if_pos j.property,
    ← add_mul, ← mul_add, add_sub_cancel, coord]

theorem squeeze_mem (s : TreeSet) {x : DoubleOp} (hx : x - 1 ∈ finiteEntries.topologicalClosure) :
    squeeze s x ∈ cutAlg s := by
  refine ⟨squeeze_comm _ _, fun i j => ?_⟩
  rw [coord_squeeze]
  have h := coord_cells hx i j
  have he : coord i j (x-1) = coord i j x - coord i j 1 := by rw [coord, mul_sub, sub_mul]; rfl
  rw [he] at h
  have hi : coord i j 1 ∈ coreEntry.range := by
    rw [coord_one]; split
    · exact LinearMap.mem_range_self _ _
    · exact Submodule.zero_mem _
  simpa only [sub_add_cancel] using coreEntry.range.add_mem h hi

def cutMatrix {s : TreeSet} (x : cutAlg s) : Matrix s s TreeAlg :=
  Matrix.of fun i j => (x.property.2 i j).choose

theorem cutMatrix_eq {s : TreeSet} (x : cutAlg s) (i j : s) :
    coreEntry (cutMatrix x i j) = coord i j x.val := (x.property.2 i j).choose_spec

theorem cutMatrix_cont (s : TreeSet) : Continuous (cutMatrix (s := s)) := by
  apply continuous_matrix
  intro i j
  apply core_isometry.isEmbedding.continuous_iff.mpr
  simp only [Function.comp_def, cutMatrix_eq]
  exact (coord_cont i j).comp continuous_subtype_val

theorem cutMatrix_one (s : TreeSet) : cutMatrix (1 : cutAlg s) = 1 := by
  apply Matrix.ext
  intro i j
  apply core_isometry.injective
  rw [cutMatrix_eq, Subalgebra.coe_one, coord_one, Matrix.one_apply]
  simp only [Subtype.ext_iff, apply_ite coreEntry, map_zero]

theorem cutMatrix_mul {s : TreeSet} (x y : cutAlg s) :
    cutMatrix (x*y) = cutMatrix x * cutMatrix y := by
  apply Matrix.ext
  intro i j
  apply core_isometry.injective
  rw [cutMatrix_eq, Subalgebra.coe_mul, coord_mul x.property.1 y.val i j, Matrix.mul_apply, map_sum]
  simp only [core_mul, cutMatrix_eq]

def cutHom (s : TreeSet) : cutAlg s →* Matrix s s TreeAlg where
  toFun := cutMatrix
  map_one' := cutMatrix_one s
  map_mul' := cutMatrix_mul

theorem cutMatrix_diag {s : TreeSet} (h : (1 : Reflections) ∈ s) (a : TreeAlg)
    (x : cutAlg s) (hx : x.val = squeeze s (rootDiag a)) :
    cutMatrix x = 1 + Matrix.single (⟨1,h⟩ : s) ⟨1,h⟩ (a-1) := by
  apply Matrix.ext
  intro i j
  apply core_isometry.injective
  have he : rootDiag a = 1 + entry 1 1 (a-1) := by
    change 1 + (coreEntry a - coreEntry 1) = 1 + coreEntry (a-1)
    rw [map_sub]
  rw [cutMatrix_eq, hx, coord_squeeze, he, Matrix.add_apply, map_add]
  have hadd (u v : DoubleOp) : coord i j (u+v) = coord i j u + coord i j v := by
    rw [coord, mul_add, add_mul]; rfl
  rw [hadd, coord_one, coord_entry, Matrix.one_apply, Matrix.single_apply]
  simp only [Subtype.ext_iff, show (1 : Reflections) = i.val ↔ i.val = 1 from eq_comm, apply_ite coreEntry, map_zero]

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

open Filter
open scoped unitInterval

theorem invertible_path_in_cut (s : TreeSet) (f : I → cutAlg s) (hc : Continuous f)
    (hi : f 0 = 1) (hu : ∀ t, IsUnit (f t).val) (t : I) : IsUnit (f t) := by
  have h := subalgebra_unit_path (cutAlg s) (fun u : I => f (t*u))
    (hc.comp (continuous_const.mul continuous_id)) (by simpa only [mul_zero, hi] using
      (isUnit_one : IsUnit (1 : cutAlg s))) (fun u => hu _)
  rwa [mul_one] at h

theorem matrix_path (a : TreeAlgˣ) :
    ∃ (s : TreeSet) (i : s), JoinedIn {m : Matrix s s TreeAlg | IsUnit m}
      1 (1 + Matrix.single i i (a.val-1)) := by
  obtain ⟨p,hp⟩ := root_join a
  have hk := squeeze_uniform (isCompact_range p.continuous)
    (by rintro _ ⟨t,rfl⟩; exact hp t)
  obtain ⟨s,hs,hu⟩ := ((eventually_ge_atTop ({1} : TreeSet)).and hk).exists
  have h : (1 : Reflections) ∈ s := hs (by simp)
  let f : I → cutAlg s := fun t => ⟨squeeze s (p t), squeeze_mem s (hp t).2⟩
  have hc : Continuous f := ((squeeze_cont s).comp p.continuous).subtype_mk _
  have hi : f 0 = 1 := Subtype.ext (by
    change squeeze s (p 0) = 1
    rw [p.source, squeeze_one])
  have hend : (f 1).val = squeeze s (rootDiag a.val) := by
    change squeeze s (p 1) = _
    rw [p.target]
  refine ⟨s, ⟨1,h⟩, ⟨⟨fun t => cutMatrix (f t), (cutMatrix_cont s).comp hc⟩, ?_, ?_⟩, ?_⟩
  · change cutMatrix (f 0) = 1
    rw [hi, cutMatrix_one]
  · exact cutMatrix_diag h _ _ hend
  intro t
  exact (invertible_path_in_cut s f hc hi (fun u => hu (p u) (Set.mem_range_self _)) t).map
    (cutHom s)

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

def sandwich (h : A) : Submodule ℂ A where
  carrier := {b | ∃ x, b = h * x * h}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y, by rw [mul_add, add_mul]⟩
  smul_mem' := by
    rintro z _ ⟨x,rfl⟩
    exact ⟨z • x, by rw [mul_smul_comm, smul_mul_assoc]⟩

def hereditary (h : A) := (sandwich h).topologicalClosure

theorem sandwich_mem (h x : A) : h*x*h ∈ hereditary h :=
  subset_closure (show h*x*h ∈ sandwich h from ⟨x,rfl⟩)

theorem hereditary_closed (h : A) : IsClosed (hereditary h : Set A) :=
  (sandwich h).isClosed_topologicalClosure

theorem hereditary_mul {h x y : A} (hx : x ∈ hereditary h) (hy : y ∈ hereditary h)
    (a : A) : x*a*y ∈ hereditary h := by
  have h₁ : ∀ b ∈ sandwich h, b*a*y ∈ hereditary h := by
    rintro _ ⟨b,rfl⟩
    have hm : Set.MapsTo (fun z => h*b*h*a*z) (sandwich h : Set A) (sandwich h : Set A) := by
      rintro _ ⟨c,rfl⟩
      exact ⟨b*h*a*h*c, by simp only [mul_assoc]⟩
    exact hm.closure (continuous_const.mul continuous_id) hy
  have hm : Set.MapsTo (fun z => z*a*y) (sandwich h : Set A) (hereditary h : Set A) :=
    fun b hb => h₁ b hb
  have he := hm.closure ((continuous_id.mul continuous_const).mul continuous_const) hx
  rwa [(hereditary_closed h).closure_eq] at he

theorem hereditary_prod {h x y : A} (hx : x ∈ hereditary h) (hy : y ∈ hereditary h) :
    x*y ∈ hereditary h := by simpa using hereditary_mul hx hy 1

def localAlg (h : A) : Subalgebra ℂ A where
  carrier := {x | ∃ z : ℂ, x - z • (1 : A) ∈ hereditary h}
  algebraMap_mem' := fun z => ⟨z, by rw [Algebra.algebraMap_eq_smul_one, sub_self]; simp⟩
  add_mem' := by
    rintro x y ⟨z,hz⟩ ⟨w,hw⟩
    exact ⟨z+w, by rw [add_smul, add_sub_add_comm]; exact Submodule.add_mem _ hz hw⟩
  mul_mem' := by
    rintro x y ⟨z,hz⟩ ⟨w,hw⟩
    refine ⟨z*w, ?_⟩
    have he : x*y - (z*w) • (1 : A) =
        (x-z • 1)*(y-w • 1) + z • (y-w • 1) + w • (x-z • 1) := by
      rw [sub_mul, smul_mul_assoc, one_mul, sub_add_cancel, mul_sub, mul_smul_comm,
        mul_one, smul_sub, smul_smul, mul_comm w z]
      abel
    rw [he]
    exact Submodule.add_mem _ (Submodule.add_mem _ (hereditary_prod hz hw)
      (Submodule.smul_mem _ _ hw)) (Submodule.smul_mem _ _ hz)

theorem hereditary_inv {h x : A} (hx : x - 1 ∈ hereditary h) (hu : IsUnit x) :
    Ring.inverse x - 1 ∈ hereditary h := by
  have he : Ring.inverse x - 1 = (x-1)*Ring.inverse x*(x-1) - (x-1) := by
    rw [sub_mul, Ring.mul_inverse_cancel _ hu, one_mul, sub_mul, one_mul, mul_sub,
      Ring.inverse_mul_cancel _ hu, mul_one]
    abel
  rw [he]
  exact Submodule.sub_mem _ (hereditary_mul hx hx _) hx

theorem local_unit {h : A} (x : localAlg h) (hx : x.val-1 ∈ hereditary h)
    (hu : IsUnit x.val) : IsUnit x := by
  let y : localAlg h := ⟨Ring.inverse x.val, 1, by rw [one_smul]; exact hereditary_inv hx hu⟩
  exact ⟨⟨x,y,Subtype.ext (Ring.mul_inverse_cancel _ hu),
    Subtype.ext (Ring.inverse_mul_cancel _ hu)⟩,rfl⟩

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

open Topology Filter
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

def localUnits (h : A) := Subtype.val '' {x : localAlg h | IsUnit x}

theorem swapped_unit (r s u : A) (hu : IsUnit u) (he : IsUnit (u + r*s)) :
    IsUnit (1 + s * Ring.inverse u * r) := by
  have hm := hu.ringInverse.mul he
  rw [mul_add, Ring.inverse_mul_cancel _ hu, ← mul_assoc, ← sub_neg_eq_add, ← neg_mul] at hm
  have hh := (swap_unit (-(Ring.inverse u * r)) s).mp hm
  rwa [mul_neg, sub_neg_eq_add, ← mul_assoc] at hh

variable [CompleteSpace A]

theorem sandwich_approx (hd : Dense {x : A | IsUnit x}) (h a : A) :
    1 + h*a*h ∈ closure (localUnits h) := by
  let s := h*a
  let y := 1 + h*s
  let u : A → A := fun e => e - h*s
  let f : A → A := fun e => 1 + s * Ring.inverse (u e) * h
  have hy : u y = 1 := add_sub_cancel_right _ _
  have hi : ContinuousAt u y := continuousAt_id.sub continuousAt_const
  have ht : ContinuousAt Ring.inverse (u y) := by
    rw [hy]; exact NormedRing.inverse_continuousAt (1 : Aˣ)
  have hc : ContinuousAt f y := continuousAt_const.add
    ((continuousAt_const.mul (ht.comp hi)).mul continuousAt_const)
  have hf : f y = 1 + h*a*h := by simp [f, hy, s]
  rw [← hf, mem_closure_iff]
  intro o ho hyo
  have hu : {e | IsUnit (u e)} ∈ 𝓝 y :=
    hi (Units.isOpen.mem_nhds (by rw [hy]; exact isUnit_one))
  obtain ⟨e,he,hu',hfo⟩ := hd.inter_nhds_nonempty (inter_mem hu (hc (ho.mem_nhds hyo)))
  have h₁ : f e - 1 ∈ hereditary h := by
    rw [show f e = 1 + h * a * Ring.inverse (u e) * h from rfl, add_sub_cancel_left,
      mul_assoc h a]
    exact sandwich_mem _ _
  have h₂ : IsUnit (f e) := swapped_unit h s (u e) hu' (by
    unfold u; rw [sub_add_cancel]; exact he)
  let x : localAlg h := ⟨f e, 1, by rw [one_smul]; exact h₁⟩
  exact ⟨f e,hfo,x,local_unit x h₁ h₂,rfl⟩

theorem hereditary_approx (hd : Dense {x : A | IsUnit x}) (h : A)
    {b : A} (hb : b ∈ hereditary h) : 1 + b ∈ closure (localUnits h) := by
  have hm : Set.MapsTo (fun y => 1+y) (sandwich h : Set A) (closure (localUnits h)) := by
    rintro _ ⟨a,rfl⟩
    exact sandwich_approx hd h a
  have he := hm.closure (continuous_const.add continuous_id) hb
  rwa [closure_closure] at he

theorem local_density (hd : Dense {x : A | IsUnit x}) (h : A) :
    Dense {x : localAlg h | IsUnit x} := by
  intro x
  rw [closure_subtype]
  obtain ⟨z,hz⟩ := x.property
  let b := x.val - z • (1 : A)
  let f : ℂ → A := fun w => w • (1 : A) + b
  have hm : Set.MapsTo f ({0}ᶜ : Set ℂ) (closure (localUnits h)) := by
    intro w hw
    have hn : w ≠ 0 := hw
    have hs : Set.MapsTo (fun y : A => w • y) (localUnits h) (localUnits h) := by
      rintro _ ⟨y,hy,rfl⟩
      exact ⟨w • y, IsUnit.smul (Units.mk0 w hn) hy, rfl⟩
    have he := hs.closure (continuous_const.smul continuous_id)
      (hereditary_approx hd h ((hereditary h).smul_mem w⁻¹ hz))
    dsimp only at he
    rw [smul_add, smul_inv_smul₀ hn] at he
    exact he
  have he := hm.closure (by unfold f; fun_prop) (dense_compl_singleton (0 : ℂ) z)
  rw [closure_closure] at he
  simpa only [f, b, add_sub_cancel, localUnits] using he

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

theorem marked_index {i j : ℕ} {g : Reflections} (hi : marked i g) (hj : marked j g) :
    i = j := by
  obtain ⟨l,hl⟩ := hi
  obtain ⟨r,hr⟩ := hj
  have h := hl.symm.trans hr
  have he := (marker_unique h).2
  have hh := congrArg List.length h
  simp [he] at hh
  exact hh

def sendCone (n j : ℕ) : Reflections := marker j * (marker n)⁻¹ * mover n

theorem sendCone_mem (n j : ℕ) {x : Reflections} (hx : x ∉ cone n false) :
    sendCone n j * x ∈ cone j true := by
  change begins true ((marker j)⁻¹ * (sendCone n j * x)).left
  rw [sendCone, mul_assoc, mul_assoc, inv_mul_cancel_left]
  exact mover_cone hx

def outside (n i : ℕ) : Op Reflections := shift (sendCone n i) * (1 - mask (cone n false))

theorem outside_norm (n i : ℕ) : ‖outside n i‖ ≤ 1 := by
  rw [outside, mask_compl]
  exact product_bound (shift_norm_le _) (mask_norm _)

theorem outside_on (n i : ℕ) : mask (cone i true) * outside n i = outside n i := by
  have he := mask_move (cone i true) (cone n false) (sendCone n i) (by
    intro x hx
    by_contra hn
    have h := sendCone_mem n i hn
    rw [mul_inv_cancel_left] at h
    exact hx h)
  have hz : (1 - mask (cone i true)) * outside n i = 0 := by
    rw [outside, ← mul_assoc, mul_sub, mul_one, sub_eq_zero]
    exact he
  rw [sub_mul, one_mul, sub_eq_zero] at hz
  exact hz.symm

theorem outside_orthogonal (n : ℕ) {i j : ℕ} (h : i ≠ j) :
    star (outside n i) * outside n j = 0 := by
  have he : mask (cone i true) * mask (cone j true) = 0 := by
    have hm := mask_zero (cone i true) (cone j true) 1 (by
      intro x hx hy
      rw [one_mul] at hy
      exact h (marked_index (cone_marked hy) (cone_marked hx)))
    rwa [map_one, mul_one] at hm
  rw [← outside_on n i, ← outside_on n j, star_mul, mask_star, mul_assoc,
    ← mul_assoc (mask _), he, zero_mul, mul_zero]

theorem orthogonal_sum_bound {m : ℕ} (x : Fin m → Op Reflections)
    (ho : ∀ i j, i ≠ j → star (x i) * x j = 0)
    {c : ℝ} (hc : 0 ≤ c) (hx : ∀ i, ‖x i‖ ≤ c) :
    ‖∑ i, x i‖ ≤ Real.sqrt m * c := by
  have h : star (∑ i, x i) * (∑ i, x i) = ∑ i, star (x i) * x i := by
    rw [star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact fun j _ hj => ho i j hj.symm
    · simp
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq, ← CStarRing.norm_star_mul_self, h, mul_pow, Real.sq_sqrt (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  have hle : ∀ i : Fin m, ‖star (x i) * x i‖ ≤ c^2 := by
    intro i
    calc
      _ = ‖x i‖ * ‖x i‖ := CStarRing.norm_star_mul_self
      _ ≤ c*c := mul_self_le_mul_self (norm_nonneg _) (hx i)
      _ = c^2 := (sq c).symm
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i)

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

abbrev TreeOp := Op Reflections

theorem sandwich_bound {u v : TreeOp} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (x : TreeOp) :
    ‖u * x * v‖ ≤ ‖x‖ :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)))

def translated (g : Reflections) (x : TreeOp) : TreeOp := shift g * x * shift g⁻¹

theorem outside_sum (m n : ℕ) (x : TreeOp) :
    ‖∑ i : Fin m, translated (sendCone n i) ((1-mask (cone n false))*x)‖ ≤
      Real.sqrt m * ‖x‖ := by
  let y (i : Fin m) := outside n i * x * shift (sendCone n i)⁻¹
  have h : ∀ i j, i ≠ j → star (y i)*y j = 0 := by
    intro i j hij
    have he := outside_orthogonal n (show i.val ≠ j.val from mt Fin.ext hij)
    unfold y
    rw [star_mul, star_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (star (outside n i)) (outside n j), he, zero_mul, mul_zero, mul_zero]
  have hy := orthogonal_sum_bound y h (norm_nonneg x)
    (fun i => sandwich_bound (outside_norm _ _) (shift_norm_le _) _)
  simpa only [y, outside, translated, mul_assoc] using hy

theorem outside_sum_right (m n : ℕ) (x : TreeOp) :
    ‖∑ i : Fin m, translated (sendCone n i) (x*(1-mask (cone n false)))‖ ≤
      Real.sqrt m * ‖x‖ := by
  rw [← norm_star, star_sum]
  have he (g : Reflections) : star (translated g (x*(1-mask (cone n false)))) =
      translated g ((1-mask (cone n false))*star x) := by
    simp [translated, star_mul, star_sub, mask_star, shift_star, mul_assoc]
  simp only [he]
  exact (outside_sum m n (star x)).trans_eq (congrArg (Real.sqrt m * ·) (norm_star x))

theorem translate_sum_bound (m n : ℕ) (x : TreeOp)
    (hx : mask (cone n false) * x * mask (cone n false) = 0) :
    ‖∑ i : Fin m, translated (sendCone n i) x‖ ≤ 2 * Real.sqrt m * ‖x‖ := by
  let P := mask (cone n false)
  have he (g : Reflections) : translated g x = translated g ((1-P)*x) +
      translated g (P*x*(1-P)) := by
    unfold translated
    rw [← add_mul, ← mul_add, sub_mul, one_mul, mul_sub, mul_one,
      show P*x*P = 0 from hx, sub_zero, sub_add_cancel]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  have h := outside_sum_right m n (P*x)
  have hp : ‖P*x‖ ≤ ‖x‖ := (norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (mask_norm _))
  refine (norm_add_le _ _).trans ((add_le_add (outside_sum m n x) h).trans ?_)
  rw [mul_assoc, two_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _))

def orbitMean (m n : ℕ) (a : TreeAlg) : TreeAlg :=
  (m : ℂ)⁻¹ • ∑ i : Fin m, reg (sendCone n i) * a * reg (sendCone n i)⁻¹

theorem orbitMean_op (m n : ℕ) (a : TreeAlg) : (orbitMean m n a).val =
    (m : ℂ)⁻¹ • ∑ i : Fin m, translated (sendCone n i) a.val := by
  change (reducedGroupAlgebra Reflections).val (orbitMean m n a) = _
  rw [orbitMean, map_smul, map_sum]
  rfl

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

def centered (a : TreeAlg) := a - tau Reflections a • (1 : TreeAlg)

theorem centered_cont : Continuous centered := by unfold centered; fun_prop

theorem centered_compression (a : TreeAlg) {n : ℕ} (h : compresses a n) :
    mask (cone n false) * (centered a).val * mask (cone n false) = 0 := by
  change mask _ * (a.val - tau Reflections a • (1 : TreeOp)) * mask _ = 0
  rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, h false false, sub_self]

theorem orbitMean_sub (m n : ℕ) (a b : TreeAlg) :
    orbitMean m n (a-b) = orbitMean m n a - orbitMean m n b := by
  simp only [orbitMean, mul_sub, sub_mul, Finset.sum_sub_distrib, smul_sub]

theorem orbitMean_centered {m : ℕ} (hm : 0 < m) (n : ℕ) (a : TreeAlg) :
    orbitMean m n (centered a) = orbitMean m n a - tau Reflections a • (1 : TreeAlg) := by
  rw [centered, orbitMean_sub]
  congr 1
  have he (g : Reflections) : reg g * (tau Reflections a • (1 : TreeAlg)) * reg g⁻¹ =
      tau Reflections a • (1 : TreeAlg) := by
    rw [mul_smul_comm, mul_one, smul_mul_assoc, ← map_mul, mul_inv_cancel, map_one]
  rw [orbitMean]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)]

theorem orbitMean_bound {m : ℕ} (hm : 0 < m) (n : ℕ) (a : TreeAlg) :
    ‖orbitMean m n a‖ ≤ ‖a‖ := by
  change ‖(orbitMean m n a).val‖ ≤ ‖a.val‖
  rw [orbitMean_op, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀
    (by positivity : 0 < (m : ℝ))]
  apply (norm_sum_le _ _).trans
  have h (i : Fin m) : ‖translated (sendCone n i) a.val‖ ≤ ‖a.val‖ :=
    sandwich_bound (shift_norm_le _) (shift_norm_le _) _
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem orbitMean_small (a : TreeAlg) {n : ℕ} (h : compresses a n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, 0 < m ∧ ‖orbitMean m n (centered a)‖ < δ := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2 * ‖(centered a).val‖ / δ)
  have hk' : 0 < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
  have hk₀ : 0 < k := by exact_mod_cast hk'
  refine ⟨k^2, by positivity, ?_⟩
  change ‖(orbitMean _ _ _).val‖ < δ
  rw [orbitMean_op, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_lt_iff₀
    (by positivity : 0 < ((k^2 : ℕ) : ℝ))]
  refine (translate_sum_bound _ _ _ (centered_compression a h)).trans_lt ?_
  rw [Nat.cast_pow, Real.sqrt_sq hk'.le]
  have hb := mul_lt_mul_of_pos_left ((div_lt_iff₀ hδ).mp hk) hk'
  linarith

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

open Metric

set_option maxHeartbeats 750000 in
theorem orbitMean_approx (a : TreeAlg) {ε : ℝ} (hε : 0 < ε) :
    ∃ m n : ℕ, 0 < m ∧ dist (orbitMean m n a) (tau Reflections a • (1 : TreeAlg)) < ε := by
  have ho : IsOpen {x : TreeAlg | dist (centered x) (centered a) < ε/2} :=
    isOpen_lt (centered_cont.dist continuous_const) continuous_const
  obtain ⟨b,hb,hc⟩ := (dense_polynomials (G := Reflections)).exists_mem_open ho
    ⟨a, by change dist (centered a) (centered a) < ε/2; rw [dist_self]; exact half_pos hε⟩
  obtain ⟨n,hn⟩ := (compresses_eventually b hb).exists
  obtain ⟨m,hm,hk⟩ := orbitMean_small b hn (half_pos hε)
  refine ⟨m,n,hm,?_⟩
  have hd : dist (centered b) (centered a) < ε/2 := hc
  rw [dist_comm, dist_eq_norm] at hd
  rw [dist_eq_norm, ← orbitMean_centered hm]
  have hl := (orbitMean_bound hm n (centered a - centered b)).trans_lt hd
  rw [orbitMean_sub] at hl
  exact (norm_le_norm_sub_add _ (orbitMean m n (centered b))).trans_lt (by linarith)

theorem orbitMean_unit (a : TreeAlg) (ha : tau Reflections a ≠ 0) :
    ∃ m n : ℕ, 0 < m ∧ IsUnit (orbitMean m n a) := by
  have hu : IsUnit (tau Reflections a • (1 : TreeAlg)) := by
    rw [Algebra.smul_def, mul_one]
    exact (isUnit_iff_ne_zero.mpr ha).map (algebraMap ℂ TreeAlg)
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp (show IsOpen {x : TreeAlg | IsUnit x}
    from Units.isOpen) _ hu
  obtain ⟨m,n,hm,hn⟩ := orbitMean_approx a hε
  exact ⟨m,n,hm,he hn⟩

theorem gram_unit (h : TreeAlg) (hh : h ≠ 0) :
    ∃ (m : ℕ) (x : Fin m → TreeAlg),
      IsUnit (∑ i, dagger (h * x i) * (h * x i)) := by
  have ht : tau Reflections (dagger h * h) ≠ 0 := by
    rw [trace_square]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (mt (traceNorm_zero_iff h).mp hh))
  obtain ⟨m,n,hm,hu⟩ := orbitMean_unit _ ht
  refine ⟨m,fun i => reg (sendCone n i)⁻¹, ?_⟩
  have he (g : Reflections) : dagger (h * reg g⁻¹) * (h * reg g⁻¹) =
      reg g * (dagger h * h) * reg g⁻¹ := by
    have hx : dagger (h * reg g⁻¹) = reg g * dagger h := by
      apply Subtype.ext
      change star (h.val * shift g⁻¹) = shift g * star h.val
      rw [star_mul, shift_star, inv_inv]
    rw [hx]; simp only [mul_assoc]
  have hn : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hy := ((isUnit_iff_ne_zero.mpr hn).map (algebraMap ℂ TreeAlg)).mul hu
  rw [← Algebra.smul_def, orbitMean, smul_inv_smul₀ hn] at hy
  simp only [he]
  exact hy

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

open scoped CStarAlgebra

theorem gram_normalize {A : Type*} [CStarAlgebra A] {m : ℕ} (x : Fin m → A)
    (hu : IsUnit (∑ i, star (x i) * x i)) :
    ∃ c : A, ∑ i, star (x i * c) * (x i * c) = 1 := by
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  let g := ∑ i, star (x i) * x i
  have hg : 0 ≤ g := Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _
  have hs : IsUnit (CFC.sqrt g) := (CFC.isUnit_sqrt_iff g hg).mpr hu
  let c := Ring.inverse (CFC.sqrt g)
  have hc : IsSelfAdjoint c := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg g)).ringInverse
  have he : c * g * c = 1 := by
    calc
      _ = c * (CFC.sqrt g * CFC.sqrt g) * c := by rw [CFC.sqrt_mul_sqrt_self g hg]
      _ = 1 := by
        unfold c
        rw [← mul_assoc, Ring.inverse_mul_cancel _ hs, one_mul, Ring.mul_inverse_cancel _ hs]
  refine ⟨c, ?_⟩
  rw [← he]
  unfold g
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_mul, hc.star_eq]
  simp only [mul_assoc]

theorem full_column (h : TreeAlg) (hh : h ≠ 0) :
    ∃ (m : ℕ) (x : Fin m → TreeAlg), ∑ i, dagger (h*x i) * (h*x i) = 1 := by
  obtain ⟨m,x,hx⟩ := gram_unit h hh
  obtain ⟨c,hc⟩ := gram_normalize (A := ↥(reducedStar Reflections)) (fun i => h*x i) hx
  let d : TreeAlg := c
  refine ⟨m,fun i => x i * d, ?_⟩
  simp only [← mul_assoc]
  exact hc

theorem full_column_pair (h : TreeAlg) (hh : h ≠ 0) (hs : dagger h = h) :
    ∃ (m : ℕ) (x y : Fin m → TreeAlg), ∑ i, (y i*h) * (h*x i) = 1 := by
  obtain ⟨m,x,hx⟩ := full_column h hh
  refine ⟨m,x,fun i => dagger (x i), ?_⟩
  have he (i : Fin m) : dagger (h*x i) = dagger (x i)*h := by
    conv_rhs => rhs; rw [← hs]
    exact Subtype.ext (star_mul h.val (x i).val)
  simp only [he] at hx
  exact hx

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

variable {A J K : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

def localMatrixGL (h : A) (K : Type*) [Fintype K] [DecidableEq K] :=
  {M : Matrix K K A | IsUnit M ∧ ∀ i j, (M-1) i j ∈ hereditary h}

def pushMatrix (X : Matrix K J A) (Y : Matrix J K A) (M : Matrix J J A) :=
  1 + X * (M-1) * Y

omit [NormedAlgebra ℂ A] [Fintype K] in
theorem pushMatrix_one (X : Matrix K J A) (Y : Matrix J K A) :
    pushMatrix X Y 1 = 1 := by simp [pushMatrix]

omit [NormedAlgebra ℂ A] in
theorem pushMatrix_mul {X : Matrix K J A} {Y : Matrix J K A} (h : Y*X = 1)
    (M N : Matrix J J A) : pushMatrix X Y M * pushMatrix X Y N = pushMatrix X Y (M*N) := by
  have he : X * (M-1) * Y * (X * (N-1) * Y) = X * ((M-1)*(N-1)) * Y := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Y X, h, Matrix.one_mul]
  unfold pushMatrix
  rw [add_mul, one_mul, mul_add, mul_one, he]
  rw [sub_mul, one_mul, mul_sub, mul_one]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  abel

omit [NormedAlgebra ℂ A] in
theorem pushMatrix_unit {X : Matrix K J A} {Y : Matrix J K A} (h : Y*X = 1)
    {M : Matrix J J A} (hm : IsUnit M) : IsUnit (pushMatrix X Y M) :=
  hm.map (show Matrix J J A →* Matrix K K A from
    ⟨⟨pushMatrix X Y, pushMatrix_one X Y⟩, fun a b => (pushMatrix_mul h a b).symm⟩)

omit [NormedAlgebra ℂ A] [Fintype K] in
theorem pushMatrix_cont (X : Matrix K J A) (Y : Matrix J K A) :
    Continuous (pushMatrix X Y) := by
  unfold pushMatrix
  fun_prop

theorem pushMatrix_local (h : A) (X : Matrix K J A) (Y : Matrix J K A)
    (hx : ∀ i j, ∃ a, X i j = h*a) (hy : ∀ i j, ∃ b, Y i j = b*h)
    (hm : Y*X = 1) {M : Matrix J J A} (hu : IsUnit M) :
    pushMatrix X Y M ∈ localMatrixGL h K := by
  refine ⟨pushMatrix_unit hm hu, fun i j => ?_⟩
  rw [pushMatrix, add_sub_cancel_left, Matrix.mul_apply]
  apply Submodule.sum_mem
  intro k _
  rw [Matrix.mul_apply, Finset.sum_mul]
  apply Submodule.sum_mem
  intro l _
  obtain ⟨a,ha⟩ := hx i l
  obtain ⟨b,hb⟩ := hy k j
  rw [ha,hb,← mul_assoc _ b, mul_assoc h a, mul_assoc h]
  exact sandwich_mem _ _

omit [NormedAlgebra ℂ A] [Fintype K] in
theorem pushMatrix_single (X : Matrix K J A) (Y : Matrix J K A) (i : J) (a : A)
    (k l : K) :
    (pushMatrix X Y (1 + Matrix.single i i a) - 1) k l = X k i * a * Y i l := by
  simp [pushMatrix, Matrix.mul_apply, Matrix.single_apply, ite_and, mul_ite, ite_mul]

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

variable {A J L : Type*} [NormedRing A] [DecidableEq J]
abbrev Slots (J L : Type*) := Option (J × L)

def placeX (J : Type*) [DecidableEq J] (x : L → A) : Matrix (Slots J L) J A :=
  Matrix.of fun k i => match k with
    | none => 0
    | some (j,l) => if j = i then x l else 0

def placeY (J : Type*) [DecidableEq J] (y : L → A) : Matrix J (Slots J L) A :=
  Matrix.of fun i k => match k with
    | none => 0
    | some (j,l) => if j = i then y l else 0

theorem placeX_range (h : A) (x : L → A) (k : Slots J L) (i : J) :
    ∃ a, placeX J (fun l => h*x l) k i = h*a := by
  rcases k with _|⟨j,l⟩
  · exact ⟨0, by simp [placeX]⟩
  by_cases he : j = i
  · exact ⟨x l, by simp [placeX, he]⟩
  · exact ⟨0, by simp [placeX, he]⟩

theorem placeY_range (h : A) (y : L → A) (i : J) (k : Slots J L) :
    ∃ b, placeY J (fun l => y l*h) i k = b*h := by
  rcases k with _|⟨j,l⟩
  · exact ⟨0, by simp [placeY]⟩
  by_cases he : j = i
  · exact ⟨y l, by simp [placeY, he]⟩
  · exact ⟨0, by simp [placeY, he]⟩

variable [Fintype J] [Fintype L]

theorem place_mul (J : Type*) [DecidableEq J] [Fintype J]
    (x y : L → A) (h : ∑ l, y l*x l = 1) : placeY J y * placeX J x = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Fintype.sum_option, Fintype.sum_prod_type, Matrix.one_apply]
  simp only [placeY, placeX, Matrix.of_apply, zero_mul, zero_add]
  rw [Finset.sum_eq_single i]
  · by_cases he : i = j
    · simpa [he] using h
    · simp [he]
  · intro k _ hk; simp [hk]
  · simp

theorem place_total (i : J) (x y : L → A) (h : ∑ l, y l*x l = 1) :
    ∑ k : J × L, placeY J y i (some k) * placeX J x (some k) i = 1 := by
  have he := congrArg (fun M : Matrix J J A => M i i) (place_mul J x y h)
  change (placeY J y * placeX J x) i i = (1 : Matrix J J A) i i at he
  rw [Matrix.mul_apply, Fintype.sum_option, Matrix.one_apply, if_pos rfl] at he
  change 0 * (0 : A) + _ = 1 at he
  rwa [zero_mul, zero_add] at he

variable [NormedAlgebra ℂ A] [DecidableEq L]

theorem place_join (h : A) (x y : L → A) (hx : ∑ l, (y l*h)*(h*x l) = 1)
    {M : Matrix J J A} (hm : JoinedIn {N : Matrix J J A | IsUnit N} 1 M) :
    JoinedIn (localMatrixGL h (Slots J L)) 1
      (pushMatrix (placeX J (fun l => h*x l)) (placeY J (fun l => y l*h)) M) := by
  let X := placeX J (fun l => h*x l)
  let Y := placeY J (fun l => y l*h)
  have hj := hm.map (pushMatrix_cont X Y)
  rw [pushMatrix_one] at hj
  apply hj.mono
  rintro _ ⟨N,hN,rfl⟩
  exact pushMatrix_local h X Y (placeX_range _ _) (placeY_range _ _) (place_mul J _ _ hx) hN

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

variable {A K : Type*} [NormedRing A] [Fintype K] [DecidableEq K]

def columnBlock (x y : K → A) (a : A) : Matrix K K A :=
  1 + Matrix.of fun i j => x i * (a-1) * y j

theorem columnBlock_mul {x y : K → A} (h : ∑ i, y i*x i = 1) (a b : A) :
    columnBlock x y a * columnBlock x y b = columnBlock x y (a*b) := by
  unfold columnBlock
  rw [add_mul, one_mul, mul_add, mul_one]
  apply Matrix.ext
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  have he : (∑ k, x i * (a-1) * y k * (x k * (b-1) * y j)) =
      x i * (a-1) * (∑ k, y k*x k) * ((b-1)*y j) := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [he, h, mul_one]
  simp only [sub_mul, mul_sub, mul_one, one_mul, mul_assoc]
  abel

theorem columnBlock_unit {x y : K → A} (h : ∑ i, y i*x i = 1) {a : A} (ha : IsUnit a) :
    IsUnit (columnBlock x y a) := by
  have he : columnBlock x y 1 = 1 := by
    apply Matrix.ext
    intro i j
    simp [columnBlock]
  refine ⟨⟨columnBlock x y a,columnBlock x y (Ring.inverse a),?_,?_⟩,rfl⟩
  · rw [columnBlock_mul h, Ring.mul_inverse_cancel _ ha, he]
  · rw [columnBlock_mul h, Ring.inverse_mul_cancel _ ha, he]

variable [NormedAlgebra ℂ A]

theorem hereditary_left {h b : A} (hb : b ∈ hereditary h) (a : A) :
    h*a*b ∈ hereditary h := by
  have hm : Set.MapsTo (fun z => h*a*z) (sandwich h : Set A) (sandwich h : Set A) := by
    rintro _ ⟨c,rfl⟩
    exact ⟨a*h*c, by simp only [mul_assoc]⟩
  exact hm.closure (continuous_const.mul continuous_id) hb

theorem hereditary_right {h b : A} (hb : b ∈ hereditary h) (a : A) :
    b*(a*h) ∈ hereditary h := by
  have hm : Set.MapsTo (fun z => z*(a*h)) (sandwich h : Set A) (sandwich h : Set A) := by
    rintro _ ⟨c,rfl⟩
    exact ⟨c*h*a, by simp only [mul_assoc]⟩
  exact hm.closure (continuous_id.mul continuous_const) hb

theorem columnBlock_local {x y : K → A} (h : A)
    (hx : ∀ i, (∃ a, x i = h*a) ∨ ∃ z : ℂ, x i = z • (1 : A))
    (hy : ∀ i, (∃ b, y i = b*h) ∨ ∃ z : ℂ, y i = z • (1 : A))
    (he : ∑ i, y i*x i = 1) {a : A} (ha : IsUnit a) (hb : a-1 ∈ hereditary h) :
    columnBlock x y a ∈ localMatrixGL h K := by
  refine ⟨columnBlock_unit he ha, fun i j => ?_⟩
  rw [columnBlock, add_sub_cancel_left, Matrix.of_apply]
  have hm : x i * (a - 1) ∈ hereditary h := by
    rcases hx i with ⟨b,hb'⟩|⟨z,hz⟩
    · rw [hb']; exact hereditary_left hb _
    · rw [hz, smul_mul_assoc, one_mul]; exact Submodule.smul_mem _ _ hb
  rcases hy j with ⟨b,hb'⟩|⟨z,hz⟩
  · rw [hb']; exact hereditary_right hm _
  · rw [hz, mul_smul_comm, mul_one]; exact Submodule.smul_mem _ _ hm

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

variable {A K : Type*} [NormedRing A] [NormedAlgebra ℂ A]

def swing (x : K → A) (t : ℝ) : Option K → A
  | none => (Real.cos t : ℂ) • (1 : A)
  | some k => (Real.sin t : ℂ) • x k

theorem swing_cont (x : K → A) (i : Option K) : Continuous (fun t => swing x t i) := by
  cases i <;> simp only [swing] <;> fun_prop

variable [Fintype K]

theorem swing_total {x y : K → A} (h : ∑ k, y k * x k = 1) (t : ℝ) :
    ∑ k, swing y t k * swing x t k = 1 := by
  rw [Fintype.sum_option]
  simp only [swing, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul]
  rw [← Finset.smul_sum, h, ← add_smul]
  have he : (Real.cos t : ℂ) * Real.cos t + (Real.sin t : ℂ) * Real.sin t = 1 := by
    exact_mod_cast (show Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 by
      rw [← sq, ← sq, Real.cos_sq_add_sin_sq])
  rw [he, one_smul]

variable [DecidableEq K]

omit [Fintype K] in
theorem swing_zero (x y : K → A) (a : A) : columnBlock (swing x 0) (swing y 0) a =
    1 + Matrix.single none none (a-1) := by
  unfold columnBlock
  congr 1
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> simp [swing]

omit [Fintype K] [DecidableEq K] in
theorem swing_end (x : K → A) (i : Option K) :
    swing x (Real.pi/2) i = i.elim 0 x := by
  cases i <;> simp [swing]

theorem swing_join {h a : A} (ha : IsUnit a) (hb : a-1 ∈ hereditary h)
    (x y : K → A) (hx : ∀ k, ∃ c, x k = h*c) (hy : ∀ k, ∃ c, y k = c*h)
    (he : ∑ k, y k*x k = 1) :
    JoinedIn (localMatrixGL h (Option K)) (1 + Matrix.single none none (a-1))
      (columnBlock (swing x (Real.pi/2)) (swing y (Real.pi/2)) a) := by
  let p := fun t => columnBlock (swing x t) (swing y t) a
  have hc : Continuous p := by
    apply continuous_matrix
    intro i j
    simp only [p, columnBlock, Matrix.add_apply, Matrix.of_apply]
    exact continuous_const.add (((swing_cont _ _).mul continuous_const).mul (swing_cont _ _))
  have hm (t : ℝ) : p t ∈ localMatrixGL h (Option K) := by
    apply columnBlock_local h _ _ (swing_total he _) ha hb
    · rintro (_|k)
      · exact Or.inr ⟨_, rfl⟩
      obtain ⟨c,hc'⟩ := hx k
      exact Or.inl ⟨(Real.sin t : ℂ) • c, by rw [swing,hc',mul_smul_comm]⟩
    · rintro (_|k)
      · exact Or.inr ⟨_, rfl⟩
      obtain ⟨c,hc'⟩ := hy k
      exact Or.inl ⟨(Real.sin t : ℂ) • c, by rw [swing,hc',smul_mul_assoc]⟩
  refine JoinedIn.ofLine (f := fun t => p (t*(Real.pi/2)))
    (hc.comp (continuous_id.mul continuous_const)).continuousOn ?_ ?_ (by rintro _ ⟨t,_,rfl⟩; exact hm _)
  · rw [zero_mul]; exact swing_zero _ _ _
  · rw [one_mul]

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

theorem placed_endpoint {A J L : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [Fintype J] [DecidableEq J] [DecidableEq L] (x y : L → A) (i : J) (a : A) :
    columnBlock
      (swing (fun k : J × L => placeX J x (some k) i) (Real.pi/2))
      (swing (fun k : J × L => placeY J y i (some k)) (Real.pi/2)) a =
    pushMatrix (placeX J x) (placeY J y) (1 + Matrix.single i i (a-1)) := by
  apply sub_left_inj (a := 1) |>.mp
  apply Matrix.ext
  intro k l
  rw [pushMatrix_single, columnBlock, add_sub_cancel_left, Matrix.of_apply, swing_end, swing_end]
  cases k <;> cases l <;> rfl

theorem local_stabilize {A J L : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    {h a : A} (ha : IsUnit a) (hb : a-1 ∈ hereditary h)
    (i : J) (hp : JoinedIn {M : Matrix J J A | IsUnit M} 1 (1 + Matrix.single i i (a-1)))
    (x y : L → A) (hx : ∑ l, (y l*h)*(h*x l) = 1) :
    JoinedIn (localMatrixGL h (Slots J L)) 1 (1 + Matrix.single none none (a-1)) := by
  have hj := place_join h x y hx hp
  have hk := swing_join ha hb
    (fun k : J × L => placeX J (fun l => h*x l) (some k) i)
    (fun k : J × L => placeY J (fun l => y l*h) i (some k))
    (fun k => placeX_range h x (some k) i) (fun k => placeY_range h y i (some k))
    (place_total i _ _ hx)
  rw [placed_endpoint] at hk
  exact hj.trans hk.symm

theorem hereditary_zero {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {b : A} (hb : b ∈ hereditary 0) : b = 0 := by
  have he : (sandwich (0 : A) : Set A) ⊆ {0} := by
    rintro _ ⟨x,rfl⟩
    simp
  exact closure_minimal he isClosed_singleton hb

theorem stable_local_path {h a : TreeAlg} (hs : dagger h = h)
    (ha : IsUnit a) (hb : a-1 ∈ hereditary h) :
    ∃ (s : TreeSet) (m : ℕ), JoinedIn (localMatrixGL h (Slots s (Fin m)))
      1 (1 + Matrix.single none none (a-1)) := by
  by_cases hh : h = 0
  · subst h
    have he := hereditary_zero hb
    refine ⟨∅,0,?_⟩
    rw [he, Matrix.single_zero, add_zero]
    exact JoinedIn.refl ⟨isUnit_one, by simp⟩
  obtain ⟨m,x,y,hx⟩ := full_column_pair h hh hs
  obtain ⟨s,i,hi⟩ := matrix_path ha.unit
  exact ⟨s,m,local_stabilize ha hb i hi x y hx⟩

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

open scoped unitInterval
variable {A K : Type*} [NormedRing A] [NormedAlgebra ℂ A] [Fintype K] [DecidableEq K]

def includeLocal (h : A) (K : Type*) [Fintype K] [DecidableEq K] :
    Matrix K K (localAlg h) →+* Matrix K K A :=
  (localAlg h).val.toRingHom.mapMatrix

theorem includeLocal_inj (h : A) :
    Function.Injective (includeLocal h K) := Matrix.map_injective Subtype.val_injective

theorem localMatrix_inv {h : A} {M : Matrix K K A} (hm : M ∈ localMatrixGL h K) :
    Ring.inverse M ∈ localMatrixGL h K := by
  refine ⟨hm.1.ringInverse, fun i j => ?_⟩
  have he : Ring.inverse M - 1 = (M-1)*Ring.inverse M*(M-1) - (M-1) := by
    rw [sub_mul, Ring.mul_inverse_cancel _ hm.1, one_mul, sub_mul, one_mul, mul_sub,
      Ring.inverse_mul_cancel _ hm.1, mul_one]
    abel
  rw [he, Matrix.sub_apply, Matrix.mul_apply]
  apply Submodule.sub_mem _ _ (hm.2 i j)
  apply Submodule.sum_mem
  intro k _
  rw [Matrix.mul_apply, Finset.sum_mul]
  exact Submodule.sum_mem _ fun l _ => hereditary_mul (hm.2 i l) (hm.2 k j) _

theorem localMatrix_entry {h : A} {M : Matrix K K A} (hm : M ∈ localMatrixGL h K) (i j : K) :
    M i j ∈ localAlg h := by
  have h₁ := hm.2 i j
  rw [Matrix.sub_apply, Matrix.one_apply] at h₁
  by_cases he : i = j
  · exact ⟨1, by rw [one_smul]; rwa [if_pos he] at h₁⟩
  · exact ⟨0, by rw [zero_smul]; rwa [if_neg he] at h₁⟩

def asLocal {h : A} {M : Matrix K K A} (hm : M ∈ localMatrixGL h K) :
    Matrix K K (localAlg h) :=
  Matrix.of fun i j => ⟨M i j, localMatrix_entry hm i j⟩

theorem includeLocal_asLocal {h : A} {M : Matrix K K A} (hm : M ∈ localMatrixGL h K) :
    includeLocal h K (asLocal hm) = M := rfl

theorem asLocal_unit {h : A} {M : Matrix K K A} (hm : M ∈ localMatrixGL h K) :
    IsUnit (asLocal hm) := by
  refine ⟨⟨asLocal hm,asLocal (localMatrix_inv hm),?_,?_⟩,rfl⟩
  · apply includeLocal_inj h
    rw [map_mul, map_one, includeLocal_asLocal, includeLocal_asLocal, Ring.mul_inverse_cancel _ hm.1]
  · apply includeLocal_inj h
    rw [map_mul, map_one, includeLocal_asLocal, includeLocal_asLocal, Ring.inverse_mul_cancel _ hm.1]

theorem asLocal_path {h : A} {x y : Matrix K K (localAlg h)}
    (hp : JoinedIn (localMatrixGL h K) (includeLocal h K x) (includeLocal h K y)) :
    JoinedIn {m : Matrix K K (localAlg h) | IsUnit m} x y := by
  obtain ⟨p,hp⟩ := hp
  let f := fun t => asLocal (hp t)
  have hc : Continuous f := continuous_matrix fun i j =>
    (p.continuous.matrix_elem i j).subtype_mk _
  refine ⟨⟨⟨f,hc⟩, ?_, ?_⟩, fun t => asLocal_unit (hp t)⟩
  · exact includeLocal_inj h (show includeLocal h K (f 0) = _ from p.source)
  · exact includeLocal_inj h (show includeLocal h K (f 1) = _ from p.target)

theorem asLocal_diag {h : A} (a : localAlg h) (i : K)
    (hp : JoinedIn (localMatrixGL h K) 1 (1 + Matrix.single i i (a.val-1))) :
    JoinedIn {m : Matrix K K (localAlg h) | IsUnit m} 1 (1 + Matrix.single i i (a-1)) := by
  apply asLocal_path
  rw [map_one, map_add, map_one]
  have he : includeLocal h K (Matrix.single i i (a-1)) = Matrix.single i i (a.val-1) :=
    Matrix.map_single i i (a-1) (localAlg h).val
  rwa [he]

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

theorem localAlg_closed (h : A) : IsClosed (localAlg h : Set A) := by
  have he : (localAlg h : Set A) =
      ((hereditary h ⊔ Submodule.span ℂ {(1 : A)} : Submodule ℂ A) : Set A) := by
    ext x
    rw [SetLike.mem_coe, SetLike.mem_coe, Submodule.mem_sup]
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨_,hz,_,Submodule.mem_span_singleton.mpr ⟨z,rfl⟩, sub_add_cancel _ _⟩
    · rintro ⟨b,hb,c,hc,rfl⟩
      obtain ⟨z,rfl⟩ := Submodule.mem_span_singleton.mp hc
      exact ⟨z,by rw [add_sub_cancel_right]; exact hb⟩
  rw [he]
  exact Submodule.isClosed_sup_finiteDimensional _ _ (hereditary_closed _)

instance localAlg_complete [CompleteSpace A] (h : A) : CompleteSpace (localAlg h) :=
  completeSpace_coe_iff_isComplete.mpr (localAlg_closed h).isComplete

def scalarPart {h : A} (x : localAlg h) : ℂ := x.property.choose

theorem scalarPart_spec {h : A} (x : localAlg h) :
    x.val - scalarPart x • (1 : A) ∈ hereditary h := x.property.choose_spec

variable {h : A} (hn : (1 : A) ∉ hereditary h)
include hn

theorem scalarPart_eq (x : localAlg h) {z : ℂ} (hz : x.val - z • (1 : A) ∈ hereditary h) :
    scalarPart x = z := by
  have he := (hereditary h).sub_mem hz (scalarPart_spec x)
  rw [sub_sub_sub_cancel_left, ← sub_smul] at he
  by_contra hne
  exact hn (((hereditary h).smul_mem_iff (sub_ne_zero.mpr hne)).mp he)

def localChar (hn : (1 : A) ∉ hereditary h) : localAlg h →ₐ[ℂ] ℂ where
  toFun := scalarPart
  map_one' := scalarPart_eq hn _ (by simp)
  map_zero' := scalarPart_eq hn _ (by simp)
  commutes' z := scalarPart_eq hn _ (by
    change algebraMap ℂ A z - z • (1 : A) ∈ hereditary h
    rw [Algebra.algebraMap_eq_smul_one, sub_self]; simp)
  map_add' x y := scalarPart_eq hn _ (by
    rw [Subalgebra.coe_add, add_smul, add_sub_add_comm]
    exact Submodule.add_mem _ (scalarPart_spec x) (scalarPart_spec y))
  map_mul' x y := scalarPart_eq hn _ (by
    have hx := scalarPart_spec x
    have hy := scalarPart_spec y
    have he : (x*y).val - (scalarPart x * scalarPart y) • (1 : A) =
        (x.val-scalarPart x • 1)*(y.val-scalarPart y • 1) +
        scalarPart x • (y.val-scalarPart y • 1) + scalarPart y • (x.val-scalarPart x • 1) := by
      rw [Subalgebra.coe_mul, sub_mul, smul_mul_assoc, one_mul, sub_add_cancel, mul_sub,
        mul_smul_comm, mul_one, smul_sub, smul_smul, mul_comm (scalarPart y)]
      abel
    rw [he]
    exact Submodule.add_mem _ (Submodule.add_mem _ (hereditary_prod hx hy)
      (Submodule.smul_mem _ _ hy)) (Submodule.smul_mem _ _ hx))

theorem localChar_cont [CompleteSpace A] : Continuous (localChar hn) :=
  ((localChar hn).toLinearMap.mkContinuous 1 fun x => by
    rw [one_mul]
    change ‖localChar hn x‖ ≤ ‖x‖
    by_contra! hx
    have hp : 0 < ‖localChar hn x‖ := (norm_nonneg _).trans_lt hx
    have he : ‖(localChar hn x)⁻¹ • x‖ < 1 := by
      rw [norm_smul, norm_inv, inv_mul_lt_iff₀ hp, mul_one]
      exact hx
    have hu := (isUnit_one_sub_of_norm_lt_one he).map (localChar hn)
    rw [map_sub, map_one, map_smul, smul_eq_mul, inv_mul_cancel₀ (norm_pos_iff.mp hp),
      sub_self] at hu
    exact hu.ne_zero rfl).continuous

theorem local_normalize (x : localAlg h) (hx : IsUnit x) :
    IsUnit ((localChar hn x)⁻¹ • x.val) ∧ (localChar hn x)⁻¹ • x.val - 1 ∈ hereditary h := by
  have he := hx.map (localChar hn)
  constructor
  · rw [Algebra.smul_def]
    exact (he.inv.map (algebraMap ℂ A)).mul (hx.map (localAlg h).val)
  have ht : x.val - localChar hn x • (1 : A) ∈ hereditary h := scalarPart_spec x
  have hs := (hereditary h).smul_mem (localChar hn x)⁻¹ ht
  rwa [smul_sub, inv_smul_smul₀ he.ne_zero] at hs

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

def hereditaryGL (h : A) := {x : A | IsUnit x ∧ x-1 ∈ hereditary h}

theorem local_path_normalize {h : A} (a : localAlg h) (ha : a.val-1 ∈ hereditary h)
    (hp : JoinedIn {x : localAlg h | IsUnit x} 1 a) :
    JoinedIn (hereditaryGL h) 1 a.val := by
  by_cases hn : (1 : A) ∈ hereditary h
  · have hj := hp.map continuous_subtype_val
    apply hj.mono
    rintro _ ⟨x,hx,rfl⟩
    have hu : IsUnit x := hx
    refine ⟨hu.map (localAlg h).val, ?_⟩
    simpa using hereditary_mul hn hn (x.val - 1)
  let f : localAlg h → A := fun x => (localChar hn x)⁻¹ • x.val
  have hc : ContinuousOn f {x | IsUnit x} := by
    apply ContinuousOn.smul _ continuous_subtype_val.continuousOn
    apply (localChar_cont hn).continuousOn.inv₀
    intro x hx
    exact ((show IsUnit x from hx).map (localChar hn)).ne_zero
  have hj := hp.map_continuousOn hc
  have he : localChar hn a = 1 := scalarPart_eq hn _ (by rw [one_smul]; exact ha)
  have h₀ : f 1 = 1 := by simp [f]
  have h₁ : f a = a.val := by simp [f, he]
  rw [h₀,h₁] at hj
  apply hj.mono
  rintro _ ⟨x,hx,rfl⟩
  exact local_normalize hn x hx

def CanDestabilize (D : Type*) [NormedRing D] : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] (i : K) (a : D),
    IsUnit a → JoinedIn {M : Matrix K K D | IsUnit M} 1 (1 + Matrix.single i i (a-1)) →
    JoinedIn {x : D | IsUnit x} 1 a

theorem stable_local_algebra {h : TreeAlg} (hs : dagger h = h)
    (a : localAlg h) (ha : IsUnit a) (hb : a.val-1 ∈ hereditary h) :
    ∃ (s : TreeSet) (m : ℕ),
      JoinedIn {M : Matrix (Slots s (Fin m)) (Slots s (Fin m)) (localAlg h) | IsUnit M}
        1 (1 + Matrix.single none none (a-1)) := by
  obtain ⟨s,m,hp⟩ := stable_local_path hs (ha.map (localAlg h).val) hb
  exact ⟨s,m,asLocal_diag a none hp⟩

theorem hereditary_join_of_destabilize {h a : TreeAlg} (hs : dagger h = h)
    (hd : CanDestabilize (localAlg h)) (ha : IsUnit a) (hb : a-1 ∈ hereditary h) :
    JoinedIn (hereditaryGL h) 1 a := by
  let b : localAlg h := ⟨a,1,by rw [one_smul]; exact hb⟩
  have hu : IsUnit b := local_unit b hb ha
  obtain ⟨s,m,hp⟩ := stable_local_algebra hs b hu hb
  exact local_path_normalize b hb (hd _ none b hu hp)

theorem local_reflections_density (h : TreeAlg) :
    Dense {x : localAlg h | IsUnit x} := local_density reflections_density h

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

open Topology
open scoped unitInterval

variable {A K : Type*} [NormedRing A] [Fintype K]

def rowValue (r c : K → A) : A := ∑ i, r i * c i

theorem rowValue_cont (r : K → A) : Continuous (rowValue r) := by
  unfold rowValue
  fun_prop

def goodColumn (c : K → A) : Prop := ∃ r, rowValue r c = 1

theorem goodColumn_of_unit {r c : K → A} (hu : IsUnit (rowValue r c)) : goodColumn c := by
  refine ⟨fun i => Ring.inverse (rowValue r c) * r i, ?_⟩
  simp only [rowValue, mul_assoc, ← Finset.mul_sum]
  exact Ring.inverse_mul_cancel _ hu

theorem goodColumn_entry {c : K → A} (i : K) (hi : IsUnit (c i)) : goodColumn c := by
  classical
  apply goodColumn_of_unit (r := fun j => if j=i then 1 else 0)
  simpa [rowValue, ite_mul] using hi

variable [CompleteSpace A]

theorem goodColumn_open : IsOpen {c : K → A | goodColumn c} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro c ⟨r,hr⟩
  have h : {d | IsUnit (rowValue r d)} ∈ 𝓝 c :=
    (rowValue_cont r).continuousAt (Units.isOpen.mem_nhds (by rw [hr]; exact isUnit_one))
  exact Filter.mem_of_superset h fun _ hd => goodColumn_of_unit hd

theorem continuous_row [NormedAlgebra ℂ A] :
    ∃ r : {c : K → A // goodColumn c} → K → A, Continuous r ∧ ∀ c, rowValue (r c) c.val = 1 := by
  let _ := NormedAlgebra.restrictScalars ℝ ℂ A
  let T := fun c : {c : K → A // goodColumn c} => {r | rowValue r c.val = 1}
  have ht (c) : Convex ℝ (T c) := by
    intro x hx y hy u v _ _ huv
    change rowValue x c.val = 1 at hx
    change rowValue y c.val = 1 at hy
    change rowValue (u • x + v • y) c.val = 1
    simp only [rowValue, Pi.add_apply, Pi.smul_apply, add_mul, smul_mul_assoc,
      Finset.sum_add_distrib, ← Finset.smul_sum]
    change u • rowValue x c.val + v • rowValue y c.val = 1
    rw [hx, hy, ← add_smul, huv, one_smul]
  suffices ∃ r : C({c : K → A // goodColumn c}, K → A), ∀ c, r c ∈ T c by
    obtain ⟨r,hr⟩ := this
    exact ⟨r,r.continuous,hr⟩
  apply exists_continuous_forall_mem_convex_of_local ht
  intro c
  obtain ⟨r,hr⟩ := c.property
  let f := fun z : {c : K → A // goodColumn c} => rowValue r z.val
  have hf : Continuous f := (rowValue_cont r).comp continuous_subtype_val
  refine ⟨{z | IsUnit (f z)}, hf.continuousAt (Units.isOpen.mem_nhds
    (show IsUnit (f c) by unfold f; rw [hr]; exact isUnit_one)), fun z i => Ring.inverse (f z) * r i, ?_, ?_⟩
  · apply continuousOn_pi.mpr
    intro i
    apply ContinuousOn.mul _ continuousOn_const
    intro z hz
    have hi : ContinuousAt Ring.inverse (f z) :=
      NormedRing.inverse_continuousAt (show IsUnit (f z) from hz).unit
    exact hi.comp_continuousWithinAt (f := f) (x := z) hf.continuousWithinAt
  intro z hz
  change ∑ i, Ring.inverse (f z) * r i * z.val i = 1
  simp only [mul_assoc, ← Finset.mul_sum]
  exact Ring.inverse_mul_cancel (f z) hz

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

open Filter Topology
open scoped unitInterval

variable {A K : Type*} [NormedRing A] [Fintype K] [DecidableEq K]

def moveColumn (c d r : K → A) : Matrix K K A :=
  1 + Matrix.of fun i j => (d i - c i) * r j

omit [Fintype K] in
theorem moveColumn_same (c r : K → A) : moveColumn c c r = 1 := by
  apply Matrix.ext
  intro i j
  simp [moveColumn]

theorem moveColumn_correct {c r : K → A} (hr : rowValue r c = 1) (d : K → A)
    (M : Matrix K K A) (j : K) (hc : M.col j = c) :
    (moveColumn c d r * M).col j = d := by
  funext i
  have h (k : K) : M k j = c k := congrFun hc k
  rw [moveColumn, add_mul, one_mul, Matrix.col_apply, Matrix.add_apply, Matrix.mul_apply]
  simp only [Matrix.of_apply, h, mul_assoc, ← Finset.mul_sum]
  unfold rowValue at hr
  rw [hr, mul_one, add_sub_cancel]

def HasColumnLift (j : K) (N : Matrix K K A) (c : I → K → A) : Prop :=
  ∃ p : I → Matrix K K A, Continuous p ∧ p 0 = 1 ∧ p 1 = N ∧
    ∀ t, IsUnit (p t) ∧ (p t).col j = c t

theorem change_lift {j : K} {N : Matrix K K A} {c : I → K → A}
    (hp : HasColumnLift j N c) (hc : Continuous c) {d r : I → K → A}
    (hd : Continuous d) (hr : Continuous r) (hrow : ∀ t, rowValue (r t) (c t) = 1)
    (h₀ : c 0 = d 0) (h₁ : c 1 = d 1)
    (hu : ∀ t, IsUnit (moveColumn (c t) (d t) (r t))) : HasColumnLift j N d := by
  obtain ⟨p,hp,p₀,p₁,h⟩ := hp
  refine ⟨fun t => moveColumn (c t) (d t) (r t) * p t, Continuous.mul ?_ hp, ?_, ?_, ?_⟩
  · apply continuous_matrix
    intro i k
    simp only [moveColumn, Matrix.add_apply, Matrix.of_apply]
    fun_prop
  · dsimp only
    rw [h₀, moveColumn_same, p₀, one_mul]
  · dsimp only
    rw [h₁, moveColumn_same, p₁, one_mul]
  intro t
  exact ⟨(hu t).mul (h t).1, moveColumn_correct (hrow t) (d t) (p t) j (h t).2⟩

def outerMap (u r : K → A) (a : A) : Matrix K K A :=
  Matrix.of fun i j => u i * a * r j

omit [DecidableEq K] in
theorem outer_mul (u r : K → A) (a b : A) :
    outerMap u r a * outerMap u r b = outerMap u r (a * rowValue r u * b) := by
  apply Matrix.ext
  intro i j
  simp only [outerMap, Matrix.mul_apply, Matrix.of_apply, rowValue, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]

theorem move_unit (c d r : K → A) (hu : IsUnit (1 + rowValue r (d-c))) :
    IsUnit (moveColumn c d r) := by
  let x := rowValue r (d-c)
  let y := Ring.inverse (1+x)
  let F := outerMap (d-c) r
  have he : moveColumn c d r = 1 + F 1 := by
    apply Matrix.ext
    intro i j
    simp [F, moveColumn, outerMap]
  have ha (a b : A) : F (a+b) = F a + F b := by
    apply Matrix.ext
    intro i j
    simp [F, outerMap, mul_add, add_mul]
  have hm (a b : A) : F a * F b = F (a*x*b) := outer_mul _ _ _ _
  rw [he]
  refine ⟨⟨1+F 1, 1-F y, ?_, ?_⟩, rfl⟩
  · have hy : y + x*y = 1 := by
      rw [← one_add_mul]; exact Ring.mul_inverse_cancel _ hu
    rw [mul_sub, mul_one, add_mul, one_mul, hm, one_mul, ← ha, hy, add_sub_cancel_right]
  · have hy : y + y*x = 1 := by
      rw [← mul_one_add]; exact Ring.inverse_mul_cancel _ hu
    rw [sub_mul, one_mul, mul_add, mul_one, hm, mul_one, ← ha, hy, add_sub_cancel_right]

variable [CompleteSpace A]

theorem moveColumn_near {H R : I × I → K → A} (hc : Continuous H) (hr : Continuous R) (s : I) :
    ∀ᶠ u in 𝓝 s, ∀ t : I, IsUnit (moveColumn (H (s,t)) (H (u,t)) (R (s,t))) ∧
      IsUnit (moveColumn (H (u,t)) (H (s,t)) (R (u,t))) := by
  let F := fun z : I × I => 1 + rowValue (R (s,z.2)) (H z - H (s,z.2))
  let G := fun z : I × I => 1 + rowValue (R z) (H (s,z.2) - H z)
  have hf : Continuous F := by
    unfold F rowValue
    fun_prop
  have hg : Continuous G := by
    unfold G rowValue
    fun_prop
  have he := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := s)
    (P := fun u t => IsUnit (F (u,t)) ∧ IsUnit (G (u,t))) (by
      intro t _
      exact ((Units.isOpen.preimage hf).inter (Units.isOpen.preimage hg)).eventually_mem
        ⟨by change IsUnit (F (s,t)); simp [F, rowValue],
         by change IsUnit (G (s,t)); simp [G, rowValue]⟩)
  exact he.mono fun _ hu t => ⟨move_unit _ _ _ (hu t (Set.mem_univ _)).1,
    move_unit _ _ _ (hu t (Set.mem_univ _)).2⟩

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

open Filter Topology
open scoped unitInterval

def ColumnFill (A : Type*) [NormedRing A] : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] [Nontrivial K] (j : K) (c : I → K → A),
    Continuous c → (∀ t, goodColumn (c t)) →
    c 0 = (1 : Matrix K K A).col j → c 1 = (1 : Matrix K K A).col j →
    ∃ H : I × I → K → A, Continuous H ∧ (∀ z, goodColumn (H z)) ∧
      (∀ t, H (0,t) = c t) ∧ (∀ t, H (1,t) = c 0) ∧
      (∀ s, H (s,0) = c 0) ∧ (∀ s, H (s,1) = c 0)

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  {K : Type} [Fintype K] [DecidableEq K]

theorem propagate_lift {j : K} {N : Matrix K K A} {H : I × I → K → A}
    (hc : Continuous H) (hg : ∀ z, goodColumn (H z))
    (h₀ : ∀ s u, H (s,0) = H (u,0)) (h₁ : ∀ s u, H (s,1) = H (u,1))
    (hi : HasColumnLift j N (fun t => H (0,t))) :
    HasColumnLift j N (fun t => H (1,t)) := by
  obtain ⟨r,hr,he⟩ := continuous_row (K := K) (A := A)
  let R := fun z => r ⟨H z,hg z⟩
  have hR : Continuous R := hr.comp (hc.subtype_mk _)
  let U := {s : I | HasColumnLift j N (fun t => H (s,t))}
  have hl (s : I) : ∀ᶠ u in 𝓝 s, s ∈ U ↔ u ∈ U := by
    filter_upwards [moveColumn_near hc hR s] with u hu
    have h (s : I) : Continuous (fun t => H (s,t)) := hc.comp (continuous_const.prodMk continuous_id)
    have k (s : I) : Continuous (fun t => R (s,t)) := hR.comp (continuous_const.prodMk continuous_id)
    have l (s t : I) : rowValue (R (s,t)) (H (s,t)) = 1 := he _
    exact ⟨fun hp => change_lift hp (h s) (h u) (k s) (l s) (h₀ s u) (h₁ s u) (fun t => (hu t).1),
      fun hp => change_lift hp (h u) (h s) (k u) (l u) (h₀ u s) (h₁ u s) (fun t => (hu t).2)⟩
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun s hs =>
    (hl s).mono fun _ he' => he'.mp hs
  have hk : IsOpen Uᶜ := isOpen_iff_mem_nhds.mpr fun s hs =>
    (hl s).mono fun _ he' => mt he'.mpr hs
  have hu : U = Set.univ := (show IsClopen U from ⟨isOpen_compl_iff.mp hk,ho⟩).eq_univ ⟨0,hi⟩
  exact show (1 : I) ∈ U from hu.symm ▸ Set.mem_univ _

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
theorem unit_column_good {M : Matrix K K A} (hm : IsUnit M) (j : K) : goodColumn (M.col j) := by
  refine ⟨fun i => Ring.inverse M j i, ?_⟩
  change (∑ i, Ring.inverse M j i * M i j) = 1
  rw [← Matrix.mul_apply, Ring.inverse_mul_cancel _ hm, Matrix.one_apply, if_pos rfl]

theorem straighten_column [Nontrivial K] (hf : ColumnFill A) {N : Matrix K K A} (j : K)
    (hj : N.col j = (1 : Matrix K K A).col j)
    (hp : JoinedIn {M : Matrix K K A | IsUnit M} 1 N) :
    HasColumnLift j N (fun _ => (1 : Matrix K K A).col j) := by
  obtain ⟨p,hp⟩ := hp
  let c := fun t => (p t).col j
  have hc : Continuous c := continuous_pi fun i => p.continuous.matrix_elem i j
  have h₀ : c 0 = (1 : Matrix K K A).col j := by unfold c; rw [p.source]
  have h₁ : c 1 = (1 : Matrix K K A).col j := by unfold c; rw [p.target,hj]
  obtain ⟨H,hH,hg,hi,he,hl,hr⟩ := hf K j c hc (fun t => unit_column_good (hp t) j) h₀ h₁
  have hs : HasColumnLift j N (fun t => H (0,t)) :=
    ⟨p,p.continuous,p.source,p.target,fun t => ⟨hp t,(hi t).symm⟩⟩
  have hk := propagate_lift hH hg (fun s u => (hl s).trans (hl u).symm)
    (fun s u => (hr s).trans (hr u).symm) hs
  simpa only [he, h₀] using hk

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

variable {A K : Type*} [NormedRing A] [Fintype K] [DecidableEq K]

abbrev OmitIndex (j : K) := {i : K // i ≠ j}

def dropColumn (j : K) (M : Matrix K K A) : Matrix (OmitIndex j) (OmitIndex j) A :=
  M.submatrix Subtype.val Subtype.val

omit [Fintype K] in
theorem dropColumn_one (j : K) : dropColumn j (1 : Matrix K K A) = 1 :=
  Matrix.submatrix_one _ Subtype.val_injective

omit [Fintype K] [DecidableEq K] in
theorem dropColumn_cont (j : K) : Continuous (dropColumn (A := A) j) :=
  continuous_matrix fun i k => continuous_id.matrix_elem i.val k.val

theorem col_mul_fixed (j : K) (M N : Matrix K K A) (hn : N.col j = (1 : Matrix K K A).col j) :
    (M*N).col j = M.col j := by
  funext i
  have he (k : K) : N k j = (1 : Matrix K K A) k j := congrFun hn k
  rw [Matrix.col_apply, Matrix.mul_apply]
  simp only [he, ← Matrix.mul_apply, mul_one, Matrix.col_apply]

theorem dropColumn_mul {j : K} (M N : Matrix K K A) (hm : M.col j = (1 : Matrix K K A).col j) :
    dropColumn j (M*N) = dropColumn j M * dropColumn j N := by
  apply Matrix.ext
  intro i k
  change (M*N) i.val k.val = _
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hz : M i.val j = 0 := by
    have he : M i.val j = (1 : Matrix K K A) i.val j := congrFun hm i.val
    rwa [Matrix.one_apply, if_neg i.property] at he
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), hz, zero_mul, add_zero]
  exact Finset.sum_subtype (p := fun i => i ≠ j) _ (fun x => by simp) _

theorem dropColumn_unit {j : K} {M : Matrix K K A} (hu : IsUnit M)
    (hm : M.col j = (1 : Matrix K K A).col j) : IsUnit (dropColumn j M) := by
  have hi := col_mul_fixed j (Ring.inverse M) M hm
  rw [Ring.inverse_mul_cancel _ hu] at hi
  refine ⟨⟨dropColumn j M, dropColumn j (Ring.inverse M), ?_, ?_⟩,rfl⟩
  · rw [← dropColumn_mul _ _ hm, Ring.mul_inverse_cancel _ hu, dropColumn_one]
  · rw [← dropColumn_mul _ _ hi.symm, Ring.inverse_mul_cancel _ hu, dropColumn_one]

omit [Fintype K] in
theorem dropColumn_diag {i j : K} (h : i ≠ j) (a : A) :
    dropColumn j (1 + Matrix.single i i a) =
      1 + Matrix.single (⟨i,h⟩ : OmitIndex j) ⟨i,h⟩ a := by
  apply Matrix.ext
  intro k l
  change (1 + Matrix.single i i a : Matrix K K A) k.val l.val = _
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Subtype.ext_iff]

omit [Fintype K] in
theorem diag_fixed {i j : K} (h : i ≠ j) (a : A) :
    (1 + Matrix.single i i a : Matrix K K A).col j = (1 : Matrix K K A).col j := by
  funext k
  simp [Matrix.col_apply, h]

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section

variable {A : Type*} [NormedRing A]

theorem one_coordinate {K : Type*} [Fintype K] [DecidableEq K] [Subsingleton K]
    (i : K) {a : A} (hp : JoinedIn {M : Matrix K K A | IsUnit M} 1
      (1 + Matrix.single i i (a-1))) : JoinedIn {x : A | IsUnit x} 1 a := by
  let _ : Unique K := ⟨⟨i⟩,fun _ => Subsingleton.elim _ _⟩
  let f : Matrix K K A →* A :=
    { toFun := fun M => M i i
      map_one' := by simp
      map_mul' := by
        intro M N
        rw [Matrix.mul_apply, Fintype.sum_unique]
        rfl }
  have hc : Continuous f := continuous_id.matrix_elem i i
  have he : f (1 + Matrix.single i i (a-1)) = a := by
    change (1 + Matrix.single i i (a-1) : Matrix K K A) i i = a
    simp
  have h := hp.map hc
  rw [map_one, he] at h
  apply h.mono
  rintro _ ⟨M,hM,rfl⟩
  exact (show IsUnit M from hM).map f

variable [NormedAlgebra ℂ A] [CompleteSpace A]

theorem drop_diag_path (hf : ColumnFill A) {K : Type} [Fintype K] [DecidableEq K]
    [Nontrivial K] {i j : K} (hij : i ≠ j) {a : A}
    (hp : JoinedIn {M : Matrix K K A | IsUnit M} 1 (1 + Matrix.single i i (a-1))) :
    JoinedIn {M : Matrix (OmitIndex j) (OmitIndex j) A | IsUnit M} 1
      (1 + Matrix.single ⟨i,hij⟩ ⟨i,hij⟩ (a-1)) := by
  obtain ⟨p,hc,h₀,h₁,h⟩ := straighten_column hf j (diag_fixed hij _) hp
  refine ⟨⟨⟨fun t => dropColumn j (p t), (dropColumn_cont j).comp hc⟩, ?_, ?_⟩, ?_⟩
  · change dropColumn j (p 0) = 1
    rw [h₀, dropColumn_one]
  · change dropColumn j (p 1) = _
    rw [h₁, dropColumn_diag hij]
  intro t
  exact dropColumn_unit (h t).1 (h t).2

theorem destabilize (hf : ColumnFill A) : CanDestabilize A := by
  intro K inst dec i a _ hp
  suffices ∀ n : ℕ, ∀ (J : Type) [Fintype J] [DecidableEq J], Fintype.card J ≤ n →
      ∀ j : J, JoinedIn {M : Matrix J J A | IsUnit M} 1 (1 + Matrix.single j j (a-1)) →
        JoinedIn {x : A | IsUnit x} 1 a from this _ K le_rfl i hp
  intro n
  induction n with
  | zero =>
    intro J _ _ hn j _
    exact (Nat.not_lt_of_ge hn (Fintype.card_pos_iff.mpr ⟨j⟩)).elim
  | succ n ih =>
    intro J _ _ hn j hj
    rcases subsingleton_or_nontrivial J with h|h
    · exact one_coordinate j hj
    obtain ⟨k,hk⟩ := exists_ne j
    have hl : Fintype.card (OmitIndex k) < Fintype.card J :=
      Fintype.card_subtype_lt (x := k) (by simp)
    exact ih (OmitIndex k) (Nat.le_of_lt_succ (hl.trans_le hn)) ⟨j,hk.symm⟩
      (drop_diag_path hf hk.symm hj)

theorem local_join_of_fill {h a : TreeAlg} (hs : dagger h = h)
    (hf : ColumnFill (localAlg h)) (ha : IsUnit a) (hb : a-1 ∈ hereditary h) :
    JoinedIn (hereditaryGL h) 1 a :=
  hereditary_join_of_destabilize hs (destabilize hf) ha hb

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U V : Set E}
  {x y z : U}

def insideRegion (V : Set E) (p : Path x y) := ∀ t, (p t).val ∈ V

omit [NormedSpace ℝ E] in
theorem inside_trans {p : Path x y} {q : Path y z}
    (hp : insideRegion V p) (hq : insideRegion V q) : insideRegion V (p.trans q) := by
  intro t
  rw [Path.trans_apply]
  split
  · exact hp _
  · exact hq _

def directRoute (hv : Convex ℝ V) (hu : V ⊆ U) (hx : x.val ∈ V) (hy : y.val ∈ V) :
    Path x y where
  toFun t := ⟨(1-(t : ℝ)) • x.val + (t : ℝ) • y.val,
    hu (hv hx hy (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _))⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

theorem direct_inside (hv : Convex ℝ V) (hu : V ⊆ U) (hx : x.val ∈ V) (hy : y.val ∈ V) :
    insideRegion V (directRoute hv hu hx hy) :=
  fun t => hv hx hy (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

theorem convex_routes (hv : Convex ℝ V) (hu : V ⊆ U) {p q : Path x y}
    (hp : insideRegion V p) (hq : insideRegion V q) : mk p = mk q := by
  apply Path.Homotopic.Quotient.eq.mpr
  refine ⟨{
    toFun := fun r => ⟨(1-(r.1 : ℝ)) • (p r.2).val + (r.1 : ℝ) • (q r.2).val,
      hu (hv (hp _) (hq _) (sub_nonneg.mpr r.1.property.2) r.1.property.1 (sub_add_cancel _ _))⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun t => Subtype.ext (by simp)
    map_one_left := fun t => Subtype.ext (by simp)
    prop' := ?_ }⟩
  rintro t s (rfl|h)
  · apply Subtype.ext
    change (1-(t : ℝ)) • (p 0).val + (t : ℝ) • (q 0).val = (p 0).val
    rw [p.source,q.source,← add_smul,sub_add_cancel,one_smul]
  · have hs : s = 1 := h
    subst s
    apply Subtype.ext
    change (1-(t : ℝ)) • (p 1).val + (t : ℝ) • (q 1).val = (p 1).val
    rw [p.target,q.target,← add_smul,sub_add_cancel,one_smul]

theorem route_triangle (hv : Convex ℝ V) (hu : V ⊆ U)
    {p : Path x y} {q : Path y z} {r : Path x z}
    (hp : insideRegion V p) (hq : insideRegion V q) (hr : insideRegion V r) :
    (mk p).trans (mk q) = mk r := by
  rw [← mk_trans]
  exact convex_routes hv hu (inside_trans hp hq) hr

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U V : Set E}
  {x y z : U}

open Metric

abbrev Routes {X : Type*} [TopologicalSpace X] (a b : X) := Path.Homotopic.Quotient a b

def coherentRoutes (P : Set E) (o : U) (q : ∀ x : U, x.val ∈ P → Routes x o) : Prop :=
  ∀ (a : E) (r : ℝ), ball a r ⊆ U → ∀ (x y : U) (hx : x.val ∈ P) (hy : y.val ∈ P)
    (p : Path x y), insideRegion (ball a r) p → (mk p).trans (q y hy) = q x hx

variable {P : Set E} {o : U} {q : ∀ x : U, x.val ∈ P → Routes x o}

theorem route_overlap (hd : Dense P) (hq : coherentRoutes P o q)
    {a b : E} {r s : ℝ} (ha : ball a r ⊆ U) (hb : ball b s ⊆ U)
    (hy : y.val ∈ P) (hz : z.val ∈ P) {p : Path x y} {l : Path x z}
    (hp : insideRegion (ball a r) p) (hl : insideRegion (ball b s) l) :
    (mk p).trans (q y hy) = (mk l).trans (q z hz) := by
  have hx := hp 0
  have hx' := hl 0
  rw [p.source] at hx
  rw [l.source] at hx'
  obtain ⟨w,hw,hw₁,hw₂⟩ := hd.exists_mem_open (isOpen_ball.inter isOpen_ball)
    ⟨x.val,hx,hx'⟩
  let u : U := ⟨w,ha hw₁⟩
  let k : Path x u := directRoute ((convex_ball a r).inter (convex_ball b s))
    (Set.inter_subset_left.trans ha) ⟨hx,hx'⟩ ⟨hw₁,hw₂⟩
  have hk : insideRegion (ball a r ∩ ball b s) k := direct_inside _ _ _ _
  have step {c : E} {d : ℝ} (hc : ball c d ⊆ U) {v : U} (hv : v.val ∈ P)
      {f : Path x v} (hf : insideRegion (ball c d) f) (hg : insideRegion (ball c d) k) :
      (mk f).trans (q v hv) = (mk k).trans (q u hw) := by
    have ht := hf 1
    have ht' := hg 1
    rw [f.target] at ht
    rw [k.target] at ht'
    have hi := direct_inside (convex_ball c d) hc ht ht'
    rw [← hq c d hc v u hv hw _ hi, ← trans_assoc,
      route_triangle (convex_ball c d) hc hf hi hg]
  exact (step ha hy hp (fun t => (hk t).1)).trans (step hb hz hl (fun t => (hk t).2)).symm

theorem extend_routes (hd : Dense P) (ho : IsOpen U) (hq : coherentRoutes P o q) :
    ∃ g : ∀ x : U, Routes x o, ∀ (a : E) (r : ℝ), ball a r ⊆ U →
      ∀ (x y : U) (p : Path x y), insideRegion (ball a r) p → (mk p).trans (g y) = g x := by
  have hloc (x : U) : ∃ g : Routes x o, ∀ (a : E) (r : ℝ), ball a r ⊆ U →
      ∀ (y : U) (hy : y.val ∈ P) (p : Path x y), insideRegion (ball a r) p →
        (mk p).trans (q y hy) = g := by
    obtain ⟨r,hr,hb⟩ := isOpen_iff.mp ho x.val x.property
    obtain ⟨z,hz,hm⟩ := hd.exists_mem_open isOpen_ball ⟨_,mem_ball_self hr⟩
    let u : U := ⟨z,hb hm⟩
    have hi := direct_inside (x := x) (y := u) (convex_ball x.val r) hb (mem_ball_self hr) hm
    exact ⟨(mk _).trans (q u hz),fun _ _ ha _ hy _ hp => route_overlap hd hq ha hb hy hz hp hi⟩
  choose g hg using hloc
  refine ⟨g,?_⟩
  intro a r ha x y p hp
  have hy := hp 1
  rw [p.target] at hy
  obtain ⟨z,hz,hm⟩ := hd.exists_mem_open isOpen_ball ⟨_,hy⟩
  let u : U := ⟨z,ha hm⟩
  have hi := direct_inside (x := y) (y := u) (convex_ball a r) ha hy hm
  rw [← hg y a r ha u hz _ hi, ← trans_assoc, ← mk_trans]
  exact hg x a r ha u hz _ (inside_trans hp hi)

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U V : Set E}
  {x y z : U}

open Metric Filter Topology

omit [NormedSpace ℝ E] in
theorem route_small (p : Path x y) (t : I) (ho : IsOpen U) :
    ∃ (a : E) (r : ℝ), ball a r ⊆ U ∧
      ∀ᶠ s in 𝓝 t, insideRegion (ball a r) (p.subpath t s) := by
  obtain ⟨r,hr,hb⟩ := isOpen_iff.mp ho _ (p t).property
  refine ⟨_,_,hb,?_⟩
  have hc : Continuous (fun z : I × I => (p.subpath t z.1 z.2).val) :=
    continuous_subtype_val.comp (p.subpath_continuous_family.comp
      (continuous_const.prodMk continuous_id))
  have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := t)
    (P := fun s u => (p.subpath t s u).val ∈ ball (p t).val r) (by
      intro u _
      apply (isOpen_ball.preimage hc).eventually_mem
      change (p.subpath t t u).val ∈ ball (p t).val r
      rw [p.subpath_self]
      exact mem_ball_self hr)
  exact h.mono fun _ hs u => hs u (Set.mem_univ _)

omit [NormedSpace ℝ E] in
theorem route_transport {o : U} (g : ∀ a : U, Routes a o)
    (hg : ∀ (a : E) (r : ℝ), ball a r ⊆ U →
      ∀ (x y : U) (p : Path x y), insideRegion (ball a r) p → (mk p).trans (g y) = g x)
    (ho : IsOpen U) (p : Path x y) : (mk p).trans (g y) = g x := by
  let f := fun t => (mk (p.subpath 0 t)).trans (g (p t))
  have hf : IsLocallyConstant f := by
    intro s
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨a,r,hb,h⟩ := route_small p t ho
    filter_upwards [h] with u hu
    have he : mk ((p.subpath 0 t).trans (p.subpath t u)) = mk (p.subpath 0 u) :=
      Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.subpathTransSubpath p 0 t u⟩
    change (mk (p.subpath 0 u)).trans (g (p u)) ∈ s
    rw [← he,mk_trans,trans_assoc,hg a r hb _ _ _ hu]
    exact ht
  have h := hf.apply_eq_of_preconnectedSpace 1 0
  unfold f at h
  rw [p.subpath_self,mk_refl,refl_trans,p.subpath_zero_one,mk_cast] at h
  have aux {u v : U} (hx : u = x) (hy : v = y)
      (e : ((mk p).cast hx hy).trans (g v) = g u) : (mk p).trans (g y) = g x := by
    subst u v
    exact e
  exact aux _ _ h

theorem routes_contract {P : Set E} {o : U} {q : ∀ a : U, a.val ∈ P → Routes a o}
    (hd : Dense P) (ho : IsOpen U) (hq : coherentRoutes P o q) (p : Path x x) :
    p.Homotopic (Path.refl x) := by
  obtain ⟨g,hg⟩ := extend_routes hd ho hq
  have he := congrArg (fun a : Routes x o => a.trans (g x).symm) (route_transport g hg ho p)
  rw [trans_assoc, trans_symm, trans_refl] at he
  exact Path.Homotopic.Quotient.eq.mp he

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

variable {A : Type*} [NormedRing A] {K : Type} [Fintype K]

def columnSpace (K A : Type*) [Fintype K] [NormedRing A] : Set (K → A) :=
  {x | goodColumn x}

def fixedEntry (j : K) (a : A) := {x : K → A | x j = a}

theorem fixed_good {a : A} (ha : IsUnit a) (j : K) : fixedEntry j a ⊆ columnSpace K A :=
  fun _ he => goodColumn_entry j ((show _ = a from he).symm ▸ ha)

variable {x y o : columnSpace K A} {j k : K}

def columnTurn (j k : K) (q : Routes x o) : Prop :=
  ∃ (w : columnSpace K A) (p : Path x w) (l : Path w o),
    insideRegion (fixedEntry j (x.val j)) p ∧ insideRegion (fixedEntry k (o.val k)) l ∧
    (mk p).trans (mk l) = q

theorem turn_prefix {q : Routes y o} (h : columnTurn j k q) {p : Path x y}
    (hp : insideRegion (fixedEntry j (x.val j)) p) :
    columnTurn j k ((mk p).trans q) := by
  obtain ⟨w,l,r,hl,hr,rfl⟩ := h
  have he := hp 1
  rw [p.target] at he
  rw [show y.val j = x.val j from he] at hl
  exact ⟨w,p.trans l,r,inside_trans hp hl,hr,by rw [mk_trans,trans_assoc]⟩

variable [NormedSpace ℝ A]

omit [Fintype K] in
theorem fixed_convex (j : K) (a : A) : Convex ℝ (fixedEntry j a) := by
  intro x hx y hy r s _ _ h
  change r • x j + s • y j = a
  rw [show x j = a from hx,show y j = a from hy,← add_smul,h,one_smul]

theorem turn_unique (hx : IsUnit (x.val j)) (ho : IsUnit (o.val k)) {q r : Routes x o}
    (hq : columnTurn j k q) (hr : columnTurn j k r) : q = r := by
  obtain ⟨u,p,l,hp,hl,rfl⟩ := hq
  obtain ⟨v,f,g,hf,hg,rfl⟩ := hr
  have h₁ := hp 1
  have h₂ := hl 0
  have h₃ := hf 1
  have h₄ := hg 0
  rw [p.target] at h₁
  rw [l.source] at h₂
  rw [f.target] at h₃
  rw [g.source] at h₄
  have ht := direct_inside (x := u) (y := v)
    ((fixed_convex j (x.val j)).inter (fixed_convex k (o.val k)))
    (Set.inter_subset_left.trans (fixed_good hx j)) ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
  have ht₁ : ∀ {b : Path u v},
      insideRegion (fixedEntry j (x.val j) ∩ fixedEntry k (o.val k)) b →
      (mk p).trans (mk l) = (mk f).trans (mk g) := by
    intro b hb
    have he := route_triangle (fixed_convex j _) (fixed_good hx j) hp
      (show insideRegion _ b from fun t => (hb t).1) hf
    have he' := route_triangle (fixed_convex k _) (fixed_good ho k)
      (show insideRegion _ b from fun t => (hb t).2) hg hl
    rw [← he,trans_assoc,he']
  exact ht₁ ht

theorem turn_exists (h : j ≠ k) (hx : IsUnit (x.val j)) (ho : IsUnit (o.val k)) :
    ∃ q : Routes x o, columnTurn j k q := by
  classical
  let w : columnSpace K A := ⟨Function.update o.val j (x.val j),
    fixed_good hx j (by simp [fixedEntry])⟩
  have hw : w.val ∈ fixedEntry j (x.val j) := by simp [w,fixedEntry]
  have hv : w.val ∈ fixedEntry k (o.val k) := by simp [w,fixedEntry,h.symm]
  have hp := direct_inside (x := x) (y := w) (fixed_convex j _) (fixed_good hx j) rfl hw
  have hl := direct_inside (x := w) (y := o) (fixed_convex k _) (fixed_good ho k) hv rfl
  exact ⟨_,w,_,_,hp,hl,rfl⟩

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

variable {A : Type*} [NormedRing A] {K : Type} [Fintype K]

def rectanglePaths (A : Type*) [NormedRing A] : Prop :=
  ∀ a b : A, IsUnit a → IsUnit b →
    ∃ (p : Path a 1) (q : Path b 1), ∀ s t, ∃ u v : A, IsUnit (u * p s + v * q t)

theorem pair_good [DecidableEq K] {j k : K} {x : K → A}
    {u v : A} (hu : IsUnit (u * x j + v * x k)) : goodColumn x := by
  apply goodColumn_of_unit (r := fun i => (if i = j then u else 0) + (if i = k then v else 0))
  simpa [rowValue,add_mul,Finset.sum_add_distrib,ite_mul] using hu

theorem square_turn {j k : K} (F : C(I × I, columnSpace K A))
    (hj : ∀ s t, (F (s,t)).val j = (F (s,0)).val j)
    (hk : ∀ s t, (F (s,t)).val k = (F (0,t)).val k) :
    ∃ r : Routes (F (0,0)) (F (1,1)), columnTurn j k r ∧ columnTurn k j r := by
  let d := Path.id
  let a := Path.refl (0 : I)
  let b := Path.refl (1 : I)
  have he : ((a.prod d).trans (d.prod b)).Homotopic ((d.prod a).trans (b.prod d)) := by
    rw [Path.trans_prod_eq_prod_trans,Path.trans_prod_eq_prod_trans]
    obtain ⟨h⟩ := (Path.Homotopic.refl_trans d).trans (Path.Homotopic.trans_refl d).symm
    exact ⟨Path.Homotopic.prodHomotopy h h.symm⟩
  have h := Path.Homotopic.Quotient.eq.mpr (he.map F)
  rw [Path.map_trans,Path.map_trans,mk_trans,mk_trans] at h
  refine ⟨_,⟨_,(a.prod d).map F.continuous,(d.prod b).map F.continuous,?_,?_,rfl⟩,
    ⟨_,(d.prod a).map F.continuous,(b.prod d).map F.continuous,?_,?_,h.symm⟩⟩
  · exact fun t => hj 0 t
  · exact fun t => (hk t 1).trans (hk 1 1).symm
  · exact fun t => hk t 0
  · exact fun t => (hj 1 t).trans (hj 1 1).symm

variable [NormedSpace ℝ A]

theorem both_turns (hr : rectanglePaths A) {j k : K} (h : j ≠ k)
    (x o : columnSpace K A) (hx : IsUnit (x.val j)) (hy : IsUnit (x.val k))
    (ho : o.val = 1) :
    ∃ r : Routes x o, columnTurn j k r ∧ columnTurn k j r := by
  classical
  obtain ⟨p,q,hpq⟩ := hr _ _ hx hy
  let f := fun z : I × I => fun i : K =>
    if i = j then p z.1 else if i = k then q z.2 else Path.segment (x.val i) 1 z.1
  have hj (s t) : f (s,t) j = p s := by simp [f]
  have hk (s t) : f (s,t) k = q t := by simp [f,h.symm]
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    unfold f
    split_ifs <;> fun_prop
  have hu (z : I × I) : f z ∈ columnSpace K A := by
    obtain ⟨u,v,hu⟩ := hpq z.1 z.2
    apply pair_good (j := j) (k := k) (u := u) (v := v)
    rwa [hj,hk]
  let F : C(I × I, columnSpace K A) := ⟨fun z => ⟨_,hu z⟩,hf.subtype_mk _⟩
  have h₀ : F (0,0) = x := by
    apply Subtype.ext
    change f (0,0) = x.val
    funext i
    by_cases a : i = j
    · subst i; exact (hj _ _).trans p.source
    by_cases b : i = k
    · subst i; exact (hk _ _).trans q.source
    simp [f,a,b]
  have h₁ : F (1,1) = o := by
    apply Subtype.ext
    change f (1,1) = o.val
    rw [ho]
    funext i
    simp [f]
  have he := square_turn (j := j) (k := k) F
    (fun s t => (hj s t).trans (hj s 0).symm) (fun s t => (hk s t).trans (hk 0 t).symm)
  rwa [h₀,h₁] at he

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

variable {A : Type*} [NormedRing A] {K : Type} [Fintype K]

open Metric
variable [NormedSpace ℝ A]

theorem turn_coherence (hr : rectanglePaths A) {j k : K} (h : j ≠ k)
    (o : columnSpace K A) (ho : o.val = 1) :
    ∃ q : ∀ x : columnSpace K A, (∀ i, IsUnit (x.val i)) → Routes x o,
      coherentRoutes {a : K → A | ∀ i, IsUnit (a i)} o q := by
  classical
  have he (x : columnSpace K A) (hx : ∀ i, IsUnit (x.val i)) :=
    both_turns hr h x o (hx j) (hx k) ho
  choose q hq using he
  refine ⟨q,?_⟩
  intro a r hb x y hx hy p hp
  have h₀ := hp 0
  have h₁ := hp 1
  rw [p.source] at h₀
  rw [p.target] at h₁
  have hr' := (dist_nonneg (x := x.val) (y := a)).trans_lt (show dist x.val a < r from h₀)
  let w := Function.update y.val j (x.val j)
  have hw (i) : IsUnit (w i) := by
    by_cases hi : i = j
    · subst i; simpa [w] using hx j
    simpa [w,hi] using hy i
  have hm : w ∈ ball a r := by
    apply (dist_pi_lt_iff hr').mpr
    intro i
    by_cases hi : i = j
    · subst i; simpa [w] using (dist_pi_lt_iff hr').mp h₀ j
    simpa [w,hi] using (dist_pi_lt_iff hr').mp h₁ i
  let u : columnSpace K A := ⟨w,hb hm⟩
  have uj : u.val j = x.val j := by simp [u,w]
  have uk : u.val k = y.val k := by simp [u,w,h.symm]
  have hi := direct_inside (x := x) (y := u)
    ((convex_ball a r).inter (fixed_convex j (x.val j))) (Set.inter_subset_left.trans hb)
    ⟨h₀,rfl⟩ ⟨hm,uj⟩
  have hl := direct_inside (x := u) (y := y)
    ((convex_ball a r).inter (fixed_convex k (u.val k))) (Set.inter_subset_left.trans hb)
    ⟨hm,rfl⟩ ⟨h₁,uk.symm⟩
  have aux {f : Path x u} {g : Path u y}
      (hf : insideRegion (ball a r ∩ fixedEntry j (x.val j)) f)
      (hg : insideRegion (ball a r ∩ fixedEntry k (u.val k)) g) :
      (mk p).trans (q y hy) = q x hx := by
    have hu (i) : IsUnit (o.val i) := by rw [ho]; exact isUnit_one
    have hq₁ := turn_unique (hx j) (hu k)
      (turn_prefix (hq u hw).1 (p := f) (fun t => (hf t).2)) (hq x hx).1
    have hq₂ := turn_unique (hw k) (hu j)
      (turn_prefix (hq y hy).2 (p := g) (fun t => (hg t).2)) (hq u hw).2
    have ht := route_triangle (convex_ball a r) hb (p := f) (q := g)
      (fun t => (hf t).1) (fun t => (hg t).1) hp
    rw [← ht,trans_assoc,hq₂,hq₁]
  exact aux hi hl

theorem column_fill_rectangles [CompleteSpace A] (hd : Dense {a : A | IsUnit a})
    (hr : rectanglePaths A) : ColumnFill A := by
  intro K _ _ _ j c hc hg h₀ h₁
  obtain ⟨k,hk⟩ := exists_ne j
  let o : columnSpace K A := ⟨1,goodColumn_entry j isUnit_one⟩
  obtain ⟨q,hq⟩ := turn_coherence hr hk o rfl
  have hD : Dense {a : K → A | ∀ i, IsUnit (a i)} :=
    (dense_pi (α := fun _ : K => A) (s := fun _ : K => {a : A | IsUnit a}) Set.univ (fun _ _ => hd)).mono
      (by intro a hx i; exact hx i (Set.mem_univ _))
  let x : columnSpace K A := ⟨c 0,hg 0⟩
  let p : Path x x := ⟨⟨fun t => ⟨c t,hg t⟩,hc.subtype_mk _⟩,rfl,Subtype.ext (h₁.trans h₀.symm)⟩
  obtain ⟨H⟩ := routes_contract hD goodColumn_open hq p
  exact ⟨fun z => (H z).val,continuous_subtype_val.comp H.toHomotopy.continuous,
    fun z => (H z).property,fun t => congrArg Subtype.val (H.toHomotopy.map_zero_left t),
    fun t => congrArg Subtype.val (H.toHomotopy.map_one_left t),
    fun s => congrArg Subtype.val (Path.Homotopy.source H s),
    fun s => congrArg Subtype.val (Path.Homotopy.target H s)⟩

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

open Filter Topology

def coneLimit : Filter (ℕ × ℕ) := atTop.curry atTop
instance coneLimit_ne : NeBot coneLimit := by
  rw [← Filter.frequently_true_iff_neBot]
  intro h
  obtain ⟨_,h'⟩ := (eventually_curry_iff.mp h).exists
  obtain ⟨_,h''⟩ := h'.exists
  exact h'' trivial

theorem cone_center_limit (a : TreeAlg) (b : Bool) :
    Tendsto (fun n => mask (cone n b) * (centered a).val * mask (cone n b))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ho : IsOpen {x : TreeAlg | dist (centered x) (centered a) < ε} :=
    isOpen_lt (centered_cont.dist continuous_const) continuous_const
  obtain ⟨x,hx,he⟩ := (dense_polynomials (G := Reflections)).exists_mem_open ho
    ⟨a,by change dist (centered a) (centered a) < ε; rwa [dist_self]⟩
  filter_upwards [compresses_eventually x hx] with n hn
  let P := mask (cone n b)
  have hz : P * (centered x).val * P = 0 := by
    change P * (x.val - tau Reflections x • (1 : TreeOp)) * P = 0
    rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, hn b b, sub_self]
  rw [dist_zero_right, ← sub_zero (P * (centered a).val * P), ← hz, ← sub_mul, ← mul_sub]
  apply (sandwich_bound (mask_norm _) (mask_norm _) _).trans_lt
  have hd : dist (centered x) (centered a) < ε := he
  rw [dist_comm,dist_eq_norm] at hd
  exact hd

theorem cone_second {X : Type*} [TopologicalSpace X] {f : ℕ → X} {x : X}
    (h : Tendsto f atTop (𝓝 x)) : Tendsto (fun i => f i.2) coneLimit (𝓝 x) := by
  intro s hs
  exact mem_curry_iff.mpr (Eventually.of_forall fun _ => h hs)

theorem cone_small (a : ℕ → TreeAlg) (ha : Tendsto (fun n => traceNorm (a n)) atTop (𝓝 0))
    (b : Bool) : Tendsto (fun i => mask (cone i.2 b) * (a i.1).val) coneLimit (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  apply eventually_curry_iff.mpr
  filter_upwards [ha.eventually (gt_mem_nhds (half_pos hε))] with n hn
  let d := a n * dagger (a n)
  have ht : tau Reflections d = (traceNorm (a n) : ℂ)^2 :=
    (tau_comm _ _).trans (trace_square _)
  filter_upwards [(cone_center_limit d b).eventually
    (Metric.ball_mem_nhds _ (show 0 < ε^2/2 by positivity))] with m hm
  let P := mask (cone m b)
  have he : P * (centered d).val * P =
      P * d.val * P - (traceNorm (a n) : ℂ)^2 • P := by
    change P * (d.val - tau Reflections d • (1 : TreeOp)) * P = _
    rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, ht, mask_sq]
  have h₁ : ‖P * d.val * P - (traceNorm (a n) : ℂ)^2 • P‖ < ε^2/2 := by
    rw [← he, ← dist_zero_right]; exact hm
  have h₂ : ‖(traceNorm (a n) : ℂ)^2 • P‖ ≤ traceNorm (a n)^2 := by
    rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (mask_norm _)
  have h₃ : ‖P * (a n).val‖ ^ 2 = ‖P * d.val * P‖ := by
    rw [sq, ← CStarRing.norm_self_mul_star, star_mul, mask_star]
    change ‖P * (a n).val * (star (a n).val * P)‖ = ‖P * ((a n).val * star (a n).val) * P‖
    simp only [mul_assoc]
  rw [dist_zero_right]
  have h₄ := norm_le_norm_sub_add (P * d.val * P) ((traceNorm (a n) : ℂ)^2 • P)
  change traceNorm (a n) < ε/2 at hn
  change ‖P * (a n).val‖ < ε
  nlinarith [show 0 ≤ traceNorm (a n) from norm_nonneg _]

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

open Filter Topology

def smallTrace (a : ℕ → TreeAlg) : Prop :=
  Tendsto (fun n => traceNorm (a n)) atTop (𝓝 0) ∧ ∃ C : ℝ, ∀ n, ‖a n‖ ≤ C

theorem small_trace_mul {a : ℕ → TreeAlg} (h : smallTrace a) (b : TreeAlg) :
    smallTrace (fun n => b * a n) := by
  obtain ⟨ht,C,hc⟩ := h
  refine ⟨squeeze_zero (fun _ => norm_nonneg _) (fun n => b.val.le_opNorm ((a n).val
    (deltaOne Reflections))) ?_, ‖b‖ * C, fun n => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hc n) (norm_nonneg _))⟩
  have he := ht.const_mul ‖b.val‖
  rw [mul_zero] at he
  exact he

abbrev coneSeq := ℕ × ℕ → TreeOp

def seqBound (f : coneSeq) := ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C
def seqZero (f : coneSeq) := Tendsto f coneLimit (𝓝 0)

theorem seqBound.mul {f g : coneSeq} (hf : seqBound f) (hg : seqBound g) :
    seqBound (fun i => f i * g i) := by
  obtain ⟨C,hc⟩ := hf
  obtain ⟨D,hd⟩ := hg
  exact ⟨C*D,fun i => (norm_mul_le _ _).trans
    (mul_le_mul (hc i) (hd i) (norm_nonneg _) ((norm_nonneg _).trans (hc i)))⟩

theorem seqBound.adj {f : coneSeq} (hf : seqBound f) : seqBound (fun i => star (f i)) := by
  obtain ⟨C,hc⟩ := hf
  exact ⟨C,fun i => (norm_star _).trans_le (hc i)⟩

theorem seqZero.right {f g : coneSeq} (hf : seqZero f) (hg : seqBound g) :
    seqZero (fun i => f i * g i) := by
  obtain ⟨C,hc⟩ := hg
  exact Tendsto.zero_mul_isBoundedUnder_le hf
    (isBoundedUnder_of_eventually_le (a := C) (Eventually.of_forall hc))

theorem seqZero.left {f g : coneSeq} (hf : seqZero f) (hg : seqBound g) :
    seqZero (fun i => g i * f i) := by
  obtain ⟨C,hc⟩ := hg
  exact isBoundedUnder_le_mul_tendsto_zero
    (isBoundedUnder_of_eventually_le (a := C) (Eventually.of_forall hc)) hf

theorem seqZero.adj {f : coneSeq} (hf : seqZero f) : seqZero (fun i => star (f i)) := by
  unfold seqZero at *
  simpa only [star_zero] using hf.star

def movedSeq (a : ℕ → TreeAlg) : coneSeq := fun i => shift (mover i.2) * (a i.1).val
def coneP : coneSeq := fun i => mask (cone i.2 true)

theorem coneP_bound : seqBound coneP := ⟨1,fun _ => mask_norm _⟩

theorem moved_bound {a : ℕ → TreeAlg} (ha : smallTrace a) : seqBound (movedSeq a) := by
  obtain ⟨C,hc⟩ := ha.2
  exact seqBound.mul (f := fun i => shift (mover i.2)) (g := fun i => (a i.1).val)
    ⟨1,fun _ => shift_norm_le _⟩ ⟨C,fun i => hc i.1⟩

theorem moved_error {a : ℕ → TreeAlg} (ha : smallTrace a) :
    seqZero (fun i => movedSeq a i - coneP i * movedSeq a i) := by
  have hr : seqZero (fun i => mask (cone i.2 false) * (a i.1).val) := cone_small a ha.1 false
  have hb : seqBound (fun i => (1-coneP i) * shift (mover i.2)) :=
    seqBound.mul (f := fun i => 1-coneP i) (g := fun i => shift (mover i.2))
      ⟨1,fun i => by dsimp only [coneP]; rw [mask_compl]; exact mask_norm _⟩ ⟨1,fun _ => shift_norm_le _⟩
  have he := hr.left hb
  unfold seqZero at he ⊢
  refine he.congr ?_
  intro i
  dsimp only [movedSeq,coneP]
  rw [← mul_assoc, ← mask_move _ _ _ (fun _ hx => mover_shift hx), mul_assoc, sub_mul, one_mul]

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

open Filter Topology

theorem seqZero.sum {f g : coneSeq} (hf : seqZero f) (hg : seqZero g) :
    seqZero (fun i => f i + g i) := by
  unfold seqZero at *
  simpa only [add_zero] using hf.add hg

theorem cone_split {a : ℕ → TreeAlg} (ha : smallTrace a) {f : coneSeq}
    (hb : seqBound f) (hz : seqZero (fun i => f i * coneP i)) :
    seqZero (fun i => f i * movedSeq a i) := by
  have he := ((moved_error ha).left hb).sum (hz.right (moved_bound ha))
  unfold seqZero at *
  refine he.congr ?_
  intro i
  rw [mul_sub,mul_assoc,sub_add_cancel]

theorem moved_cross {a : ℕ → TreeAlg} (ha : smallTrace a) (b : TreeAlg) :
    seqZero (fun i => star (movedSeq a i) * (b * a i.1).val) := by
  have h := small_trace_mul ha b
  obtain ⟨C,hc⟩ := h.2
  have hb : seqBound (fun i => (b * a i.1).val) := ⟨C,fun i => hc i.1⟩
  have hz : seqZero (fun i => coneP i * (b * a i.1).val) := cone_small _ h.1 true
  have he : seqZero (fun i => star (b * a i.1).val * movedSeq a i) := by
    apply cone_split ha hb.adj
    simpa only [coneP,star_mul,mask_star] using hz.adj
  simpa only [star_mul,star_star] using he.adj

theorem moved_center {a : ℕ → TreeAlg} (ha : smallTrace a) (b : TreeAlg) :
    seqZero (fun i => star (movedSeq a i) * (centered b).val * movedSeq a i) := by
  have hb : seqBound (fun _ => (centered b).val) := ⟨_,fun _ => le_rfl⟩
  have hz : seqZero (fun i => coneP i * (centered b).val * coneP i) :=
    cone_second (cone_center_limit b true)
  apply cone_split ha ((moved_bound ha).adj.mul hb)
  have he := cone_split ha (coneP_bound.mul hb.adj) (by
    simpa only [coneP,star_mul,mask_star,mul_assoc] using hz.adj)
  simpa only [coneP,star_mul,mask_star,star_star,mul_assoc] using he.adj

def bridgeOp (z : TreeAlg) (a : ℕ → TreeAlg) (i : ℕ × ℕ) : TreeAlg :=
  z * (reg (mover i.2) * a i.1)

theorem bridge_cross {a : ℕ → TreeAlg} (ha : smallTrace a) (z d : TreeAlg) :
    seqZero (fun i => (dagger (bridgeOp z a i) * d * a i.1).val) := by
  have he := moved_cross ha (dagger z * d)
  change seqZero (fun i => star (z.val * movedSeq a i) * d.val * (a i.1).val)
  simp only [star_mul,mul_assoc]
  exact he

theorem bridge_square {a : ℕ → TreeAlg} (ha : smallTrace a) (z : TreeAlg) :
    seqZero (fun i => (dagger (bridgeOp z a i) * bridgeOp z a i -
      tau Reflections (dagger z * z) • (dagger (a i.1) * a i.1)).val) := by
  have he := moved_center ha (dagger z * z)
  unfold seqZero at *
  refine he.congr ?_
  intro i
  let c := tau Reflections (dagger z * z)
  let w := mover i.2
  let x := (a i.1).val
  have hw : star (shift w) * shift w = 1 := by rw [shift_star,← map_mul,inv_mul_cancel,map_one]
  change star (shift w * x) * (star z.val * z.val - c • (1 : TreeOp)) * (shift w * x) =
    star (z.val * (shift w * x)) * (z.val * (shift w * x)) - c • (star x * x)
  rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, star_mul,star_mul z.val]
  simp only [star_mul,mul_assoc,← mul_assoc (star (shift w)) (shift w),hw,one_mul]

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

variable {A : Type*} [CStarAlgebra A]

def fixesAt (x p : A) := ∃ r : A, 1 - p = r * x

theorem fixesAt.mul {x p q : A} (hp : fixesAt x p) (hq : fixesAt x q) :
    fixesAt x (p*q) := by
  obtain ⟨r,hr⟩ := hp
  obtain ⟨s,hs⟩ := hq
  refine ⟨r+p*s,?_⟩
  rw [add_mul, mul_assoc, ← hr, ← hs, mul_sub, mul_one]
  abel

theorem fixesAt.square {v p : A} (hp : fixesAt (1-v*v) p) : fixesAt (1-v) p := by
  obtain ⟨r,hr⟩ := hp
  refine ⟨r*(1+v),?_⟩
  rw [hr,mul_assoc,add_mul,one_mul,mul_sub v,mul_one,sub_add_sub_cancel]

theorem phase_isometry {u : A} (hu : star u * u = 1) {c : ℂ} (hc : ‖c‖ = 1) :
    star (c • u) * (c • u) = 1 := by
  rw [star_smul, smul_mul_assoc, mul_smul_comm, hu, smul_smul, Complex.star_def,
    Complex.conj_mul', hc]
  simp

def halfPeak (v : A) := (2 : ℂ)⁻¹ • (1+v)

theorem half_fix (v : A) : fixesAt (1-v) (halfPeak v) := by
  refine ⟨(2 : ℂ)⁻¹ • 1,?_⟩
  rw [smul_mul_assoc,one_mul,halfPeak,sub_eq_iff_eq_add, ← smul_add]
  rw [sub_add_add_cancel, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

theorem half_star_fix {v : A} (hv : star v * v = 1) :
    fixesAt (1-v) (star (halfPeak v)) := by
  obtain ⟨r,hr⟩ := half_fix (star v)
  refine ⟨r * (-star v),?_⟩
  have he : star (halfPeak v) = halfPeak (star v) := by
    rw [halfPeak,star_smul,star_inv₀,star_ofNat,star_add,star_one]; rfl
  rw [he,hr,mul_assoc,neg_mul,mul_sub (star v),mul_one,hv,neg_sub]

variable [Nontrivial A]

theorem iso_norm {v : A} (hv : star v * v = 1) : ‖v‖ = 1 := by
  have he := congrArg norm hv
  rw [CStarRing.norm_star_mul_self,CStarRing.norm_one] at he
  nlinarith [norm_nonneg v]

theorem peak_norm {v : A} (hv : star v * v = 1) : ‖halfPeak v‖ ≤ 1 := by
  rw [halfPeak,norm_smul,norm_inv,Complex.norm_ofNat,inv_mul_le_iff₀ (by norm_num)]
  apply (norm_add_le _ _).trans
  rw [CStarRing.norm_one, iso_norm hv]
  norm_num

theorem signed_root (c : ℂ) (hc : ‖c‖ = 1) :
    ∃ d : ℂ, ‖d‖ = 1 ∧ d*d = c := by
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
  rw [sq] at hd
  refine ⟨d,?_,hd⟩
  rw [← hd,norm_mul] at hc
  nlinarith [norm_nonneg d]

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

variable {A : Type*} [CStarAlgebra A]

variable [Nontrivial A] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (F : A →ₗ[ℂ] H) (hf : ∀ a p, ‖F (a * p)‖ ≤ ‖a‖ * ‖F p‖)
include hf

theorem half_choice (p v : A) (hv : star v * v = 1) :
    ‖F (halfPeak v * p)‖^2 ≤ ‖F p‖^2/2 ∨
    ‖F (halfPeak (-v) * p)‖^2 ≤ ‖F p‖^2/2 := by
  have h := hf v p
  rw [iso_norm hv,one_mul] at h
  have hp := parallelogram_law_with_norm ℂ (F p) (F (v*p))
  simp only [halfPeak,smul_mul_assoc, add_mul, one_mul, sub_mul, map_smul,
    map_add, map_sub, norm_smul, norm_inv, Complex.norm_ofNat, ← sub_eq_add_neg]
  by_contra! hn
  nlinarith [norm_nonneg (F (v*p))]

theorem trace_peak (n : ℕ) (u : A) (hu : star u * u = 1) :
    ∃ (c : ℂ) (p : A), ‖c‖ = 1 ∧ fixesAt (1-c • u) p ∧ fixesAt (1-c • u) (star p) ∧
      ‖p‖ ≤ 1 ∧ ‖F p‖^2 ≤ (1/2 : ℝ)^n * ‖F 1‖^2 := by
  induction n generalizing u with
  | zero =>
    refine ⟨1,1,norm_one,⟨0,by simp⟩,⟨0,by simp⟩,CStarRing.norm_one.le,by simp⟩
  | succ n ih =>
    have hsq : star (u*u) * (u*u) = 1 := by
      rw [star_mul,mul_assoc,← mul_assoc (star u) u,hu,one_mul,hu]
    obtain ⟨c,p,hc,hp,hs,hb,ht⟩ := ih (u*u) hsq
    obtain ⟨d,hd,he⟩ := signed_root c hc
    have hl : ∃ e : ℂ, ‖e‖ = 1 ∧ e*e = c ∧
        ‖F (halfPeak (e • u) * p)‖^2 ≤ ‖F p‖^2/2 := by
      rcases half_choice F hf p _ (phase_isometry hu hd) with h|h
      · exact ⟨d,hd,he,h⟩
      · exact ⟨-d,by rwa [norm_neg],by rwa [neg_mul_neg],by rwa [neg_smul]⟩
    obtain ⟨e,hen,hee,he'⟩ := hl
    have hv := phase_isometry hu hen
    have hw : c • (u*u) = (e • u)*(e • u) := by
      rw [smul_mul_assoc,mul_smul_comm,smul_smul,hee]
    rw [hw] at hp hs
    refine ⟨e,halfPeak (e • u)*p,hen,(half_fix _).mul hp.square,?_,?_,?_⟩
    · rw [star_mul]
      exact hs.square.mul (half_star_fix hv)
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hb).trans
        (peak_norm hv))
    · rw [pow_succ _ n]
      linarith

theorem peak_sequence (u : A) (hu : star u * u = 1) (z : ℂ) (n : ℕ) :
    ∃ (c : ℂ) (p : A), ‖c‖ = 1 ∧ 1 ≤ ‖1-c*z‖ ∧ fixesAt (1-c • u) p ∧
      fixesAt (1-c • u) (star p) ∧ ‖p‖ ≤ 1 ∧ ‖F p‖^2 ≤ (1/2 : ℝ)^n * ‖F 1‖^2 := by
  have hs : star (u*u) * (u*u) = 1 := by
    rw [star_mul,mul_assoc,← mul_assoc (star u) u,hu,one_mul,hu]
  obtain ⟨b,p,hb,hp,hq,hl,ht⟩ := trace_peak F hf n _ hs
  obtain ⟨d,hd,he⟩ := signed_root b hb
  have hc : ∃ c : ℂ, ‖c‖ = 1 ∧ c*c = b ∧ 1 ≤ ‖1-c*z‖ := by
    by_cases h : 1 ≤ ‖1-d*z‖
    · exact ⟨d,hd,he,h⟩
    refine ⟨-d,by rwa [norm_neg],by rwa [neg_mul_neg],?_⟩
    rw [neg_mul,sub_neg_eq_add]
    have hw := norm_add_le (1-d*z) (1+d*z)
    rw [sub_add_add_cancel,one_add_one_eq_two,Complex.norm_ofNat] at hw
    linarith
  obtain ⟨c,hn,he',hc⟩ := hc
  have hw : b • (u*u) = (c • u)*(c • u) := by
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,he']
  rw [hw] at hp hq
  exact ⟨c,p,hn,hc,hp.square,hq.square,hl,ht⟩

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

theorem hereditary_star {h a : TreeAlg} (hs : dagger h = h) (ha : a ∈ hereditary h) :
    dagger a ∈ hereditary h := by
  have hc : Continuous (dagger (G := Reflections)) :=
    (continuous_star.comp continuous_subtype_val).subtype_mk _
  have hm : Set.MapsTo dagger (sandwich h : Set TreeAlg) (sandwich h : Set TreeAlg) := by
    rintro _ ⟨x,rfl⟩
    refine ⟨dagger x,?_⟩
    apply Subtype.ext
    have hh : star h.val = h.val := congrArg Subtype.val hs
    change star (h.val*x.val*h.val) = h.val*star x.val*h.val
    rw [star_mul,star_mul,hh,mul_assoc]
  exact hm.closure hc ha

theorem local_star_mem {h : TreeAlg} (hs : dagger h = h) (x : localAlg h) :
    dagger x.val ∈ localAlg h := by
  obtain ⟨c,hc⟩ := x.property
  refine ⟨star c,?_⟩
  have he : dagger (x.val - c • (1 : TreeAlg)) = dagger x.val - star c • (1 : TreeAlg) := by
    apply Subtype.ext
    change star (x.val.val - c • (1 : TreeOp)) = star x.val.val - star c • (1 : TreeOp)
    rw [star_sub,star_smul,star_one]
  rw [← he]
  exact hereditary_star hs hc

abbrev TreeStar := ↥(reducedStar Reflections)

def localStar {h : TreeAlg} (hs : dagger h = h) : StarSubalgebra ℂ TreeStar where
  toSubalgebra := localAlg h
  star_mem' := fun {x} hx => local_star_mem hs ⟨x,hx⟩

variable {h : TreeAlg} (hs : dagger h = h)

instance localStar_closed : IsClosed (localStar hs : Set TreeStar) := localAlg_closed h

abbrev LocalStar (hs : dagger h = h) := ↥(localStar hs)

def localVector : LocalStar hs →ₗ[ℂ] Hilbert Reflections where
  toFun x := x.val.val (deltaOne Reflections)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem local_vector_bound (a p : LocalStar hs) :
    ‖localVector hs (a*p)‖ ≤ ‖a‖ * ‖localVector hs p‖ :=
  a.val.val.le_opNorm _

theorem hereditary_local_right {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {b x y : A}
    (hx : x ∈ hereditary b) (hy : y ∈ localAlg b) : x*y ∈ hereditary b := by
  obtain ⟨z,hz⟩ := hy
  have he := hereditary_prod hx hz
  rw [mul_sub,mul_smul_comm,mul_one] at he
  have hh := (hereditary b).add_mem he ((hereditary b).smul_mem z hx)
  rwa [sub_add_cancel] at hh

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

variable {A : Type*} [CStarAlgebra A]

def trimPeak (v : A) (d : ℂ) := 1 - (1-d)⁻¹ • (1-v)

theorem trim_fix {v : A} (hv : star v * v = 1) (d : ℂ) :
    fixesAt (1-v) (trimPeak v d) ∧ fixesAt (1-v) (star (trimPeak v d)) := by
  constructor
  · exact ⟨(1-d)⁻¹ • 1,by rw [trimPeak,sub_sub_cancel,smul_mul_assoc,one_mul]⟩
  refine ⟨star ((1-d)⁻¹) • (-star v),?_⟩
  rw [trimPeak,star_sub,star_one,sub_sub_cancel,star_smul,star_sub,star_one,smul_mul_assoc,
    neg_mul,mul_sub,mul_one,hv,neg_sub]

theorem trim_norm [Nontrivial A] {v : A} (hv : star v * v = 1) {d : ℂ} (hd : 1 ≤ ‖1-d‖) :
    ‖trimPeak v d‖ ≤ 3 := by
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_inv,CStarRing.norm_one]
  have he := norm_sub_le (1 : A) v
  rw [CStarRing.norm_one,iso_norm hv] at he
  have hi : ‖1-d‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd
  linarith [mul_le_of_le_one_left (norm_nonneg (1-v)) hi]

theorem trim_formula (u : A) (c z : ℂ) (hd : 1 ≤ ‖1-c*z‖) :
    trimPeak (c • u) (c*z) = (1-c*z)⁻¹ • (c • (u - z • (1 : A))) := by
  have he : 1-c*z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hd)
  rw [trimPeak,sub_eq_iff_eq_add,← smul_add,smul_sub,smul_smul,
    show c • u - (c*z) • (1 : A) + (1-c • u) = 1 - (c*z) • (1 : A) by abel,
    show 1 - (c*z) • (1 : A) = (1-c*z) • (1 : A) by rw [sub_smul,one_smul],
    inv_smul_smul₀ he]

theorem peak_trimmed [Nontrivial A] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (F : A →ₗ[ℂ] H) (hf : ∀ a p, ‖F (a * p)‖ ≤ ‖a‖ * ‖F p‖)
    (u : A) (hu : star u * u = 1) (z : ℂ) (n : ℕ) :
    ∃ (c : ℂ) (p : A), ‖c‖ = 1 ∧ fixesAt (1-c • u) p ∧ fixesAt (1-c • u) (star p) ∧
      ‖p‖ ≤ 3 ∧ ‖F p‖^2 ≤ 9 * ((1/2 : ℝ)^n * ‖F 1‖^2) ∧
      ∃ (b : ℂ) (q : A), p = (b • (u-z • (1 : A))) * q := by
  obtain ⟨c,p,hc,hd,hp,hs,hb,ht⟩ := peak_sequence F hf u hu z n
  let r := trimPeak (c • u) (c*z)
  have hr : ‖r‖ ≤ 3 := trim_norm (phase_isometry hu hc) hd
  obtain ⟨hl,hk⟩ := trim_fix (phase_isometry hu hc) (c*z)
  refine ⟨c,r*p,hc,hl.mul hp,by rw [star_mul]; exact hs.mul hk,?_,?_,?_⟩
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hb).trans hr)
  · have h := (hf r p).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
    nlinarith [sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr h]
  · exact ⟨(1-c*z)⁻¹*c,p,by unfold r; rw [trim_formula u c z hd,smul_smul]⟩

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

variable {A : Type*} [CStarAlgebra A]

open Filter Topology

def goodPair (x y : A) := ∃ r s : A, IsUnit (r*x+s*y)

def bridgeLine (a b : A) : Path a b where
  toFun t := (1-((t : ℝ) : ℂ)) • a + ((t : ℝ) : ℂ) • b
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem goodPair_left {x y : A} (hx : IsUnit x) : goodPair x y :=
  ⟨1,0,by simpa using hx⟩

theorem goodPair_right {x y : A} (hy : IsUnit y) : goodPair x y :=
  ⟨0,1,by simpa using hy⟩

theorem bridge_row {x y p d : A} {c t : ℂ} (hp : fixesAt x p) (hs : fixesAt x (star p))
    (hu : IsUnit ((t*c) • (1 : A) +
      ((1-t) • (star y*d*p) + t • (star y*y-c • (star p*p))))) :
    goodPair x ((1-t) • d + t • y) := by
  obtain ⟨s,he⟩ := hs.mul hp
  obtain ⟨r,hr⟩ := hp
  refine ⟨(t*c) • s - (1-t) • (star y*d*r),star y,?_⟩
  rw [sub_mul,smul_mul_assoc,smul_mul_assoc,mul_assoc _ r,← he,← hr,
    mul_add (star y),mul_smul_comm,mul_smul_comm,smul_sub,mul_sub,mul_one,smul_sub]
  convert hu using 1
  rw [smul_sub t,smul_smul]
  abel

variable {J : Type*} {L : Filter J} {y : J → A}

theorem bridge_near_zero (hy : ∃ C : ℝ, ∀ i, ‖y i‖ ≤ C) {d : A} (hd : IsUnit d) :
    ∀ᶠ z : J × I in L ×ˢ 𝓝 (0 : I), IsUnit (bridgeLine d (y z.1) z.2) := by
  obtain ⟨C,hc⟩ := hy
  have ht : Tendsto (fun z : J × I => ((z.2 : ℝ) : ℂ)) (L ×ˢ 𝓝 (0 : I)) (𝓝 0) := by
    have h : Continuous (fun t : I => ((t : ℝ) : ℂ)) := by fun_prop
    have ht' := (h.tendsto 0).comp (tendsto_snd (f := L))
    simp only [show ((0 : I) : ℝ) = 0 from rfl,Complex.ofReal_zero] at ht'
    exact ht'
  have he := ht.zero_smul_isBoundedUnder_le (g := fun z : J × I => y z.1)
    (isBoundedUnder_of_eventually_le (a := C) (Eventually.of_forall (fun z => hc z.1)))
  have hh := ((tendsto_const_nhds (x := (1 : ℂ)) |>.sub ht).smul_const d).add he
  rw [sub_zero,one_smul,add_zero] at hh
  exact hh.eventually (Units.isOpen.eventually_mem hd)

theorem bridge_all (x p : J → A) (hy : ∃ C : ℝ, ∀ i, ‖y i‖ ≤ C) {d : A} (hd : IsUnit d)
    {c : ℂ} (hc : c ≠ 0) (hp : ∀ i, fixesAt (x i) (p i)) (hs : ∀ i, fixesAt (x i) (star (p i)))
    (h₁ : Tendsto (fun i => star (y i) * d * p i) L (𝓝 0))
    (h₂ : Tendsto (fun i => star (y i) * y i - c • (star (p i) * p i)) L (𝓝 0)) :
    ∀ᶠ i in L, ∀ t, goodPair (x i) (bridgeLine d (y i) t) := by
  let P := fun z : J × I => goodPair (x z.1) (bridgeLine d (y z.1) z.2)
  suffices ∀ᶠ z in L ×ˢ 𝓝ˢ (Set.univ : Set I), P z from
    this.curry.mono fun _ h t => h.self_of_nhdsSet t (Set.mem_univ _)
  apply isCompact_univ.mem_prod_nhdsSet_of_forall
  intro t _
  by_cases ht : t = 0
  · subst t
    exact (bridge_near_zero (L := L) hy hd).mono fun _ hu => goodPair_right hu
  let b : ℂ := (t : ℝ)
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr fun he => ht (Subtype.ext he)
  have hu : IsUnit ((b*c) • (1 : A)) := IsUnit.smul (Units.mk0 _ (mul_ne_zero hb hc)) isUnit_one
  have hv : Tendsto (fun z : J × I => ((z.2 : ℝ) : ℂ)) (L ×ˢ 𝓝 t) (𝓝 b) :=
    (show Continuous (fun s : I => ((s : ℝ) : ℂ)) by fun_prop).continuousAt.tendsto.comp tendsto_snd
  have he := ((hv.mul_const c).smul_const (1 : A)).add
    (((tendsto_const_nhds (x := (1 : ℂ)) |>.sub hv).smul (h₁.comp tendsto_fst)).add
      (hv.smul (h₂.comp tendsto_fst)))
  rw [smul_zero,smul_zero,add_zero,add_zero] at he
  exact (he.eventually (Units.isOpen.eventually_mem hu)).mono
    fun z hz => bridge_row (hp z.1) (hs z.1) hz

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

open Filter Topology
open scoped CStarAlgebra
variable {h : TreeAlg} (hs : dagger h = h)

theorem local_not_trivial : Nontrivial (LocalStar hs) := by
  refine ⟨1,0,fun he => ?_⟩
  have hn := congrArg (fun a : LocalStar hs => ‖localVector hs a‖) he
  change ‖deltaOne Reflections‖ = ‖(0 : Hilbert Reflections)‖ at hn
  rw [deltaOne_norm,norm_zero] at hn
  exact one_ne_zero hn

theorem peak_decay (f : ℕ → ℝ) (C : ℝ)
    (hf : ∀ n, f n ^ 2 ≤ 9 * ((1/2 : ℝ)^n * C^2)) : Tendsto f atTop (𝓝 0) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have he := (ht.mul_const (C^2)).const_mul 9
  rw [zero_mul,mul_zero] at he
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds (pow_pos hε 2))] with n hn
  rw [Real.dist_eq,sub_zero]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rw [sq_abs]; exact (hf n).trans_lt hn)

def toTree (p : LocalStar hs) : TreeAlg := p.val

set_option maxHeartbeats 600000 in
theorem local_peaks (u : LocalStar hs) (hu : star u * u = 1) :
    ∃ (c : ℕ → ℂ) (p : ℕ → LocalStar hs),
      (∀ n, ‖c n‖ = 1) ∧ (∀ n, fixesAt (1-c n • u) (p n)) ∧
      (∀ n, fixesAt (1-c n • u) (star (p n))) ∧
      (∀ n, toTree hs (p n) ∈ hereditary h) ∧ smallTrace (fun n => toTree hs (p n)) := by
  have := local_not_trivial hs
  obtain ⟨z,hz⟩ := (show toTree hs u ∈ localAlg h from u.property)
  choose c p hc hp hs' hb ht he using
    peak_trimmed (localVector hs) (local_vector_bound hs) u hu z
  refine ⟨c,p,hc,hp,hs',?_,peak_decay _ ‖localVector hs 1‖ ht,3,hb⟩
  intro n
  obtain ⟨b,q,hq⟩ := he n
  rw [hq]
  exact hereditary_local_right (A := TreeAlg) ((hereditary h).smul_mem b hz)
    (show toTree hs q ∈ localAlg h from q.property)

theorem hereditary_square : h*h ∈ hereditary h := by
  simpa using sandwich_mem h 1

include hs in
theorem square_nonzero (hn : h ≠ 0) : h*h ≠ 0 := by
  have he := trace_square h
  rw [hs] at he
  intro hz
  rw [hz,map_zero] at he
  exact (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (mt (traceNorm_zero_iff h).mp hn))) he.symm

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

open Filter Topology
open scoped CStarAlgebra
variable {h : TreeAlg} (hs : dagger h = h)

set_option maxHeartbeats 900000 in
theorem local_bridge (hn : h ≠ 0) (u : LocalStar hs) (hu : star u * u = 1)
    (d : LocalStar hs) (hd : IsUnit d) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ JoinedIn {b | goodPair (1-c • u) b} d 1 := by
  obtain ⟨c,p,hc,hp,hq,hm,ht⟩ := local_peaks hs u hu
  let a := fun n => toTree hs (p n)
  let z := h*h
  let b := bridgeOp z a
  have hz : z ∈ hereditary h := hereditary_square
  have hy (i : ℕ × ℕ) : b i ∈ localAlg h := by
    refine ⟨0,?_⟩
    rw [zero_smul,sub_zero]
    change z * (reg (mover i.2) * a i.1) ∈ hereditary h
    exact (mul_assoc z (reg (mover i.2)) (a i.1)) ▸ hereditary_mul hz (hm i.1) (reg (mover i.2))
  let y : ℕ × ℕ → LocalStar hs := fun i => ⟨b i,hy i⟩
  have hb : ∃ C : ℝ, ∀ i, ‖y i‖ ≤ C := by
    obtain ⟨C,hC⟩ := moved_bound ht
    exact ⟨‖z.val‖*C,fun i => (norm_mul_le z.val (movedSeq a i)).trans
      (mul_le_mul_of_nonneg_left (hC i) (norm_nonneg _))⟩
  let r := tau Reflections (dagger z * z)
  have hr : r ≠ 0 := by
    unfold r
    rw [trace_square]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
      (mt (traceNorm_zero_iff z).mp (square_nonzero hs hn)))
  let x := fun i : ℕ × ℕ => 1-c i.1 • u
  have h₂ : Tendsto (fun i => star (y i) * y i - r • (star (p i.1) * p i.1)) coneLimit (𝓝 0) :=
    by
      have hv := bridge_square ht z
      unfold seqZero at hv
      rw [tendsto_zero_iff_norm_tendsto_zero] at hv ⊢
      exact hv
  have ok (e : LocalStar hs) (he : IsUnit e) :
      ∀ᶠ i in coneLimit, ∀ t, goodPair (x i) (bridgeLine e (y i) t) := by
    have h₁ : Tendsto (fun i => star (y i) * e * p i.1) coneLimit (𝓝 0) :=
      by
        have hv := bridge_cross ht z (toTree hs e)
        unfold seqZero at hv
        rw [tendsto_zero_iff_norm_tendsto_zero] at hv ⊢
        exact hv
    exact bridge_all x (fun i => p i.1) hb he hr (fun i => hp i.1) (fun i => hq i.1) h₁ h₂
  obtain ⟨i,hi,hj⟩ := ((ok d hd).and (ok 1 isUnit_one)).exists
  exact ⟨c i.1,hc i.1,JoinedIn.trans ⟨bridgeLine d (y i),hi⟩
    (JoinedIn.symm ⟨bridgeLine 1 (y i),hj⟩)⟩

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

variable {A : Type*} [CStarAlgebra A]

open scoped CStarAlgebra

def polarUnit (a : A) : A :=
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  a * Ring.inverse (CFC.sqrt (star a * a))

theorem polar_properties {a : A} (ha : IsUnit a) :
    star (polarUnit a) * polarUnit a = 1 ∧ IsUnit (polarUnit a) ∧
    JoinedIn {b : A | IsUnit b} a (polarUnit a) := by
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  let k := CFC.sqrt (star a * a)
  have hk : IsUnit k := (CFC.isUnit_sqrt_iff _ (star_mul_self_nonneg a)).mpr (ha.star.mul ha)
  have hn : 0 ≤ k := CFC.sqrt_nonneg _
  have hs : IsSelfAdjoint k := IsSelfAdjoint.of_nonneg hn
  have he : k*k = star a * a := CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg a)
  have h₁ : polarUnit a * k = a := by
    change a * Ring.inverse k * k = a
    rw [mul_assoc,Ring.inverse_mul_cancel _ hk,mul_one]
  have hu : IsUnit (polarUnit a) := ha.mul hk.ringInverse
  refine ⟨?_,hu,?_⟩
  · change star (a * Ring.inverse k) * (a * Ring.inverse k) = 1
    rw [star_mul,hs.ringInverse.star_eq,mul_assoc,← mul_assoc (star a),← he,← mul_assoc,
      ← mul_assoc,Ring.inverse_mul_cancel _ hk,one_mul,Ring.mul_inverse_cancel _ hk]
  have hj : JoinedIn {x : A | IsUnit x} k 1 := by
    refine ⟨Path.segment k 1,?_⟩
    intro t
    rw [Path.segment_apply,AffineMap.lineMap_apply_module]
    rcases lt_or_eq_of_le t.property.1 with ht|ht
    · exact (IsStrictlyPositive.nonneg_add (smul_nonneg (sub_nonneg.mpr t.property.2) hn)
        (IsStrictlyPositive.smul ht isStrictlyPositive_one)).isUnit
    · simpa [← ht] using hk
  have hm := hj.map (show Continuous (fun x => polarUnit a * x) by fun_prop)
  rw [h₁,mul_one] at hm
  apply hm.mono
  rintro _ ⟨x,hx,rfl⟩
  exact hu.mul hx

theorem phase_join {a : A} (ha : IsUnit a) {c : ℂ} (hc : c ≠ 0) :
    JoinedIn {b : A | IsUnit b} a (c • a) := by
  have hs : IsPathConnected ({0}ᶜ : Set ℂ) :=
    (Set.countable_singleton _).isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
  have hp := hs.joinedIn 1 (by simp) c hc
  have hj := hp.map (show Continuous (fun z : ℂ => z • a) by fun_prop)
  rw [one_smul] at hj
  apply hj.mono
  rintro _ ⟨z,hz,rfl⟩
  exact IsUnit.smul (Units.mk0 z hz) ha

theorem radial_join {a : A} (ha : ‖a‖ = 1) :
    JoinedIn {b : A | IsUnit b ∨ b = 1-a} 1 (1-a) := by
  let f := fun t : I => 1 - ((t : ℝ) : ℂ) • a
  refine ⟨⟨⟨f,by unfold f; fun_prop⟩,by simp [f],by simp [f]⟩,?_⟩
  intro t
  change IsUnit (f t) ∨ f t = 1-a
  rcases lt_or_eq_of_le t.property.2 with ht|ht
  · left
    apply isUnit_one_sub_of_norm_lt_one
    rw [norm_smul,ha,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    exact ht
  · right
    simp [f,ht]

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

variable {A : Type*} [CStarAlgebra A]

open scoped CStarAlgebra

theorem singular_join [Nontrivial A] {v : A} (hv : star v * v = 1) (hu : IsUnit v) :
    JoinedIn {a : A | IsUnit a ∨ a = 1-v} (-v) 1 := by
  have hr : v * star v = 1 := by
    apply hu.mul_left_inj.mp
    rw [mul_assoc, hv, mul_one, one_mul]
  have hp := (radial_join (a := star v) (by rw [norm_star,iso_norm hv])).map
    (show Continuous (fun x => (-v)*x) by fun_prop)
  have he : (-v)*(1-star v) = 1-v := by rw [neg_mul,mul_sub,mul_one,hr,neg_sub]
  rw [mul_one, he] at hp
  refine JoinedIn.trans ?_ (radial_join (iso_norm hv)).symm
  apply hp.mono
  rintro _ ⟨x,hx,rfl⟩
  rcases hx with hx|hx
  · exact Or.inl (hu.neg.mul hx)
  · exact Or.inr (by rw [hx]; exact he)

theorem pair_rectangle [Nontrivial A] {a d u : A} {c : ℂ} (hc : ‖c‖ = 1)
    (hu : star u * u = 1) (hi : IsUnit u)
    (ha : JoinedIn {x : A | IsUnit x} a u)
    (hb : JoinedIn {b | goodPair (1-c • u) b} d 1) :
    ∃ (p : Path a 1) (q : Path d 1), ∀ s t, goodPair (p s) (q t) := by
  have hn : c ≠ 0 := norm_pos_iff.mp (hc.symm ▸ zero_lt_one)
  have hj := ha.trans (phase_join hi (neg_ne_zero.mpr hn))
  rw [neg_smul] at hj
  have hk := singular_join (phase_isometry hu hc) (IsUnit.smul (Units.mk0 c hn) hi)
  obtain ⟨p,hp⟩ := (hj.mono (fun _ hx => Or.inl hx)).trans hk
  obtain ⟨q,hq⟩ := hb
  refine ⟨p,q,?_⟩
  intro s t
  rcases hp s with h|h
  · exact goodPair_left h
  · rw [h]; exact hq t

theorem scalar_rectangle (hs : dagger (0 : TreeAlg) = 0) : rectanglePaths (LocalStar hs) := by
  have := local_not_trivial hs
  intro a b ha _
  obtain ⟨z,hz⟩ := (show toTree hs a ∈ localAlg 0 from a.property)
  have he : a = z • (1 : LocalStar hs) :=
    Subtype.ext (sub_eq_zero.mp (hereditary_zero hz))
  have hn : z ≠ 0 := by
    rintro rfl
    rw [zero_smul] at he
    exact ha.ne_zero he
  have hp : JoinedIn {x : LocalStar hs | IsUnit x} a 1 := by
    rw [he]
    exact (phase_join isUnit_one hn).symm
  obtain ⟨p,hp⟩ := hp
  exact ⟨p,bridgeLine b 1,fun s _ => goodPair_left (hp s)⟩

theorem local_rectangles (h : TreeAlg) (hs : dagger h = h) : rectanglePaths (LocalStar hs) := by
  by_cases hn : h = 0
  · subst h; exact scalar_rectangle hs
  have := local_not_trivial hs
  intro a d ha hd
  obtain ⟨hu,hi,hp⟩ := polar_properties ha
  obtain ⟨c,hc,hb⟩ := local_bridge hs hn _ hu d hd
  exact pair_rectangle hc hu hi hp hb

theorem local_column_fill (h : TreeAlg) (hs : dagger h = h) : ColumnFill (localAlg h) := by
  exact column_fill_rectangles (A := LocalStar hs) (local_reflections_density h)
    (local_rectangles h hs)

theorem local_join {h a : TreeAlg} (hs : dagger h = h) (ha : IsUnit a)
    (hb : a-1 ∈ hereditary h) : JoinedIn (hereditaryGL h) 1 a :=
  local_join_of_fill hs (local_column_fill h hs) ha hb

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

variable {A : Type*} [CStarAlgebra A]

open scoped CStarAlgebra

theorem polar_continuous : ContinuousOn (polarUnit (A := A)) {x | IsUnit x} := by
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  intro a ha
  have hu : IsUnit a := ha
  have hk : IsUnit (CFC.abs a) :=
    (CFC.isUnit_sqrt_iff _ (star_mul_self_nonneg a)).mpr (hu.star.mul hu)
  have hi : ContinuousAt Ring.inverse (CFC.abs a) := NormedRing.inverse_continuousAt hk.unit
  exact (continuousAt_id.mul (hi.comp (CFC.continuous_abs.continuousAt))).continuousWithinAt

theorem polar_fixed {a : A} (h : star a * a = 1) : polarUnit a = a := by
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  change a * Ring.inverse (CFC.sqrt (star a * a)) = _
  rw [h,CFC.sqrt_one,Ring.inverse_one,mul_one]

theorem polar_unitary {a : A} (ha : IsUnit a) : polarUnit a ∈ unitary A := by
  obtain ⟨he,hu,_⟩ := polar_properties ha
  refine ⟨he,hu.mul_left_inj.mp ?_⟩
  rw [mul_assoc,he,mul_one,one_mul]

theorem polar_ideal (P : A → Prop) (add : ∀ x y, P x → P y → P (x+y))
    (right : ∀ x y, P x → P (x*y)) (adj : ∀ x, P x → P (star x))
    {a : A} (ha : IsUnit a) (hp : P (a-1)) : P (polarUnit a-1) := by
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  let k := CFC.abs a
  have hu : IsUnit k := (CFC.isUnit_sqrt_iff _ (star_mul_self_nonneg a)).mpr (ha.star.mul ha)
  have hk : IsUnit (k+1) :=
    (IsStrictlyPositive.nonneg_add (CFC.sqrt_nonneg _) isStrictlyPositive_one).isUnit
  have h₁ := add _ _ (right _ a (adj _ hp)) hp
  rw [star_sub,star_one,sub_mul,one_mul,sub_add_sub_cancel,← CFC.abs_mul_abs] at h₁
  have h₂ := right _ (Ring.inverse (k+1)) h₁
  have he : k*k-1 = (k-1)*(k+1) := by noncomm_ring
  change P ((k*k-1)*Ring.inverse (k+1)) at h₂
  rw [he,mul_assoc,Ring.mul_inverse_cancel _ hk,mul_one] at h₂
  have h₃ := right _ (-Ring.inverse k) h₂
  rw [mul_neg,sub_mul,Ring.mul_inverse_cancel _ hu,one_mul,neg_sub] at h₃
  have h₄ := add _ _ (right _ (Ring.inverse k) hp) h₃
  rw [sub_mul,one_mul,sub_add_sub_cancel] at h₄
  exact h₄

theorem polar_join (P : A → Prop) (add : ∀ x y, P x → P y → P (x+y))
    (right : ∀ x y, P x → P (x*y)) (adj : ∀ x, P x → P (star x))
    {a : A} (ha : star a * a = 1)
    (hj : JoinedIn {x : A | IsUnit x ∧ P (x-1)} 1 a) :
    JoinedIn {x : A | x ∈ unitary A ∧ P (x-1)} 1 a := by
  have hm := hj.map_continuousOn (polar_continuous.mono (fun _ h => h.1))
  rw [polar_fixed (by simp : star (1 : A) * 1 = 1),polar_fixed ha] at hm
  apply hm.mono
  rintro _ ⟨x,⟨hu,hp⟩,rfl⟩
  exact ⟨polar_unitary hu,polar_ideal P add right adj hu hp⟩

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

open Filter Topology
open scoped CStarAlgebra
variable {h : TreeAlg} (hs : dagger h = h)

def inLocalIdeal (x : LocalStar hs) := toTree hs x ∈ hereditary h

theorem local_star_join (a : LocalStar hs) (hu : IsUnit (toTree hs a))
    (hb : toTree hs a - 1 ∈ hereditary h) :
    JoinedIn {x : LocalStar hs | IsUnit x ∧ inLocalIdeal hs (x-1)} 1 a := by
  obtain ⟨p,hp⟩ := local_join hs hu hb
  have hm (t : I) : p t ∈ localAlg h :=
    ⟨1,by rw [one_smul]; exact (hp t).2⟩
  let q : I → LocalStar hs := fun t => ⟨p t,hm t⟩
  have hc : Continuous q := p.continuous.subtype_mk hm
  refine ⟨⟨⟨q,hc⟩,Subtype.ext p.source,Subtype.ext p.target⟩,?_⟩
  intro t
  exact ⟨local_unit ⟨p t,hm t⟩ (hp t).2 (hp t).1,(hp t).2⟩

theorem local_star_unitary (a : LocalStar hs) (hu : star a * a = 1)
    (hi : IsUnit (toTree hs a)) (hb : toTree hs a - 1 ∈ hereditary h) :
    JoinedIn {x : LocalStar hs | x ∈ unitary (LocalStar hs) ∧ inLocalIdeal hs (x-1)} 1 a := by
  apply polar_join (inLocalIdeal hs) _ _ _ hu (local_star_join hs a hi hb)
  · exact fun _ _ hx hy => (hereditary h).add_mem hx hy
  · exact fun x y hx => hereditary_local_right (A := TreeAlg) (x := toTree hs x)
      (y := toTree hs y) hx y.property
  · exact fun x hx => hereditary_star (a := toTree hs x) hs hx

def hereditaryU (h : TreeStar) :=
  {x : TreeStar | x ∈ unitary TreeStar ∧ (x-1 : TreeStar) ∈ hereditary (h : TreeAlg)}

include hs in
theorem local_unitary_join {a : TreeStar} (ha : a ∈ unitary TreeStar)
    (hb : (a-1 : TreeStar) ∈ hereditary h) : JoinedIn (hereditaryU h) 1 a := by
  let b : LocalStar hs := ⟨a,show (a : TreeAlg) ∈ localAlg h from
    ⟨1,by rw [one_smul]; exact hb⟩⟩
  have hu : star b * b = 1 := Subtype.ext ha.1
  have hi : IsUnit (toTree hs b) :=
    ⟨⟨a,dagger a,ha.2,ha.1⟩,rfl⟩
  have hj := local_star_unitary hs b hu hi hb
  have hm := hj.map (show Continuous (fun x : LocalStar hs => x.val) from continuous_subtype_val)
  apply hm.mono
  rintro _ ⟨x,⟨hx,hp⟩,rfl⟩
  exact ⟨⟨congrArg Subtype.val hx.1,congrArg Subtype.val hx.2⟩,hp⟩

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

variable {A : Type*} [CStarAlgebra A]

open scoped CStarAlgebra

def modulusC (a : A) : A :=
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  CFC.abs a

theorem modulus_cont : Continuous (modulusC (A := A)) := by
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  exact CFC.continuous_abs

theorem modulus_unit {a : A} (ha : IsUnit a) : IsUnit (modulusC a) := by
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  exact (CFC.isUnit_sqrt_iff _ (star_mul_self_nonneg a)).mpr (ha.star.mul ha)

theorem polar_mul_modulus {a : A} (ha : IsUnit a) : polarUnit a * modulusC a = a := by
  change a * Ring.inverse (modulusC a) * modulusC a = _
  rw [mul_assoc,Ring.inverse_mul_cancel _ (modulus_unit ha),mul_one]

theorem positive_segment {a b : A} (ha : IsUnit a) (hb : IsUnit b) (t : I) :
    IsUnit (Path.segment (modulusC a) (modulusC b) t) := by
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  have hn : 0 ≤ modulusC a := CFC.sqrt_nonneg _
  have hp : 0 ≤ modulusC b := CFC.sqrt_nonneg _
  rw [Path.segment_apply,AffineMap.lineMap_apply_module]
  rcases lt_or_eq_of_le t.property.1 with ht|ht
  · exact (IsStrictlyPositive.nonneg_add (smul_nonneg (sub_nonneg.mpr t.property.2) hn)
      (IsStrictlyPositive.smul ht ((modulus_unit hb).isStrictlyPositive hp))).isUnit
  · simpa [← ht] using modulus_unit ha

theorem segment_left (x a b : A) (t : I) :
    x * Path.segment a b t = Path.segment (x*a) (x*b) t := by
  rw [Path.segment_apply,Path.segment_apply,AffineMap.lineMap_apply_module,
    AffineMap.lineMap_apply_module,mul_add,mul_smul_comm,mul_smul_comm]

theorem segment_right (x a b : A) (t : I) :
    Path.segment a b t * x = Path.segment (a*x) (b*x) t := by
  rw [Path.segment_apply,Path.segment_apply,AffineMap.lineMap_apply_module,
    AffineMap.lineMap_apply_module,add_mul,smul_mul_assoc,smul_mul_assoc]

theorem polar_segment {a : A} (ha : IsUnit a) (t : I) :
    IsUnit (Path.segment a (polarUnit a) t) := by
  have he := (polar_properties ha).2.1.mul (positive_segment ha isUnit_one t)
  have ho : modulusC (1 : A) = 1 := by
    let _ := CStarAlgebra.spectralOrder A
    have := CStarAlgebra.spectralOrderedRing A
    change CFC.sqrt (star (1 : A) * 1) = 1
    rw [star_one,one_mul,CFC.sqrt_one]
  rwa [segment_left,polar_mul_modulus ha,ho,mul_one] at he

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

variable {A : Type*} [CStarAlgebra A]

open scoped CStarAlgebra

theorem segment_convex_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    (hs : Convex ℝ s) {a b : E} (ha : a ∈ s) (hb : b ∈ s) (t : I) :
    Path.segment a b t ∈ s := by
  rw [Path.segment_apply,AffineMap.lineMap_apply_module]
  exact hs ha hb (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

theorem polar_bounded [Nontrivial A] (P : A → Prop) (add : ∀ x y, P x → P y → P (x+y))
    (right : ∀ x y, P x → P (x*y)) (adj : ∀ x, P x → P (star x))
    {a : A} (hj : JoinedIn {x : A | IsUnit x ∧ P (x-1)} 1 a) :
    JoinedIn {x : A | IsUnit x ∧ ‖x‖ ≤ 2 ∧ P (x-1)} 1 (polarUnit a) := by
  have hm := hj.map_continuousOn (polar_continuous.mono (fun _ h => h.1))
  rw [polar_fixed (by simp : star (1 : A) * 1 = 1)] at hm
  apply hm.mono
  rintro _ ⟨x,⟨hu,hp⟩,rfl⟩
  exact ⟨(polar_properties hu).2.1, (iso_norm (polar_properties hu).1).trans_le (by norm_num),
    polar_ideal P add right adj hu hp⟩

def boundedLocalGL (h : TreeAlg) := {x : TreeAlg | IsUnit x ∧ ‖x‖ ≤ 2 ∧ x-1 ∈ hereditary h}

theorem bounded_local_join {h a : TreeAlg} (hs : dagger h = h) (hu : IsUnit a)
    (hb : a-1 ∈ hereditary h) (ha : ‖a‖ ≤ 2) : JoinedIn (boundedLocalGL h) 1 a := by
  have := local_not_trivial hs
  let b : LocalStar hs := ⟨a,show a ∈ localAlg h from ⟨1,by rw [one_smul]; exact hb⟩⟩
  have hj := local_star_join hs b hu hb
  have hm := polar_bounded (inLocalIdeal hs)
    (fun _ _ hx hy => (hereditary h).add_mem hx hy)
    (fun x y hx => hereditary_local_right (A := TreeAlg) (x := toTree hs x)
      (y := toTree hs y) hx y.property)
    (fun x hx => hereditary_star (a := toTree hs x) hs hx) hj
  let V := {x : LocalStar hs | ‖x‖ ≤ 2 ∧ inLocalIdeal hs (x-1)}
  have hv : Convex ℝ V := by
    intro x hx y hy r s hr hs' he
    constructor
    · have hc := convex_closedBall (0 : LocalStar hs) 2
      have hx' : x ∈ Metric.closedBall (0 : LocalStar hs) 2 := by
        rw [Metric.mem_closedBall,dist_zero_right]; exact hx.1
      have hy' : y ∈ Metric.closedBall (0 : LocalStar hs) 2 := by
        rw [Metric.mem_closedBall,dist_zero_right]; exact hy.1
      simpa only [Metric.mem_closedBall,dist_zero_right] using hc hx' hy' hr hs' he
    rw [show r • x + s • y - 1 = r • (x-1) + s • (y-1) by
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul]]
    exact (hereditary h).add_mem ((hereditary h).smul_of_tower_mem r hx.2)
      ((hereditary h).smul_of_tower_mem s hy.2)
  have ht : JoinedIn {x : LocalStar hs | IsUnit x ∧ ‖x‖ ≤ 2 ∧ inLocalIdeal hs (x-1)}
      b (polarUnit b) :=
    ⟨Path.segment b (polarUnit b), fun t => ⟨polar_segment hj.target_mem.1 t,
      segment_convex_mem hv (a := b) (b := polarUnit b) ⟨ha,hb⟩ hm.target_mem.2 t⟩⟩
  have hp := (hm.trans ht.symm).map
    (show Continuous (toTree hs) from continuous_subtype_val)
  apply hp.mono
  rintro _ ⟨x,⟨hx,hn,he⟩,rfl⟩
  exact ⟨hx.map (localAlg h).val,hn,he⟩

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

variable {A : Type*} [CStarAlgebra A]

open scoped CStarAlgebra

set_option maxHeartbeats 600000 in
theorem patch_cut (a : A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r d l : A, star r = r ∧ ‖r‖ ≤ 1 ∧ ‖l‖ ≤ δ ∧ r * modulusC a = r*l ∧
      1-r = modulusC a * d ∧ 1-r = d * modulusC a := by
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  let k := modulusC a
  have hk : 0 ≤ k := CFC.sqrt_nonneg _
  have hs := IsSelfAdjoint.of_nonneg hk
  let g := fun x : ℝ => (max δ x)⁻¹
  let f := fun x : ℝ => 1 - x * g x
  let m := fun x : ℝ => min δ x
  have ht (x : ℝ) : 0 < max δ x := hδ.trans_le (le_max_left _ _)
  have hg : Continuous g := (continuous_const.max continuous_id).inv₀ fun x => (ht x).ne'
  have hf : Continuous f := continuous_const.sub (continuous_id.mul hg)
  have hm : Continuous m := continuous_const.min continuous_id
  have he : 1 - cfc f k = cfc (fun x => x*g x) k := by
    unfold f
    rw [cfc_sub (fun _ => (1 : ℝ)) (fun x => x * g x) k continuousOn_const
      (continuous_id.mul hg).continuousOn,cfc_const_one ℝ k hs,sub_sub_cancel]
  refine ⟨cfc f k,cfc g k,cfc m k,(show IsSelfAdjoint (cfc f k) from cfc_predicate _ _).star_eq,
    ?_,?_,?_,?_,?_⟩
  · apply norm_cfc_le zero_le_one
    intro x hx
    have hx' := spectrum_nonneg_of_nonneg hk hx
    have h1 : x * g x ≤ 1 := by
      rw [show g x = (max δ x)⁻¹ from rfl, ← div_eq_mul_inv, div_le_iff₀ (ht x),one_mul]
      exact le_max_right _ _
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h1)]
    exact sub_le_self _ (mul_nonneg hx' (inv_nonneg.mpr (ht x).le))
  · apply norm_cfc_le hδ.le
    intro x hx
    have hx' := spectrum_nonneg_of_nonneg hk hx
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min hδ.le hx')]
    exact min_le_left _ _
  · change cfc f k * k = _
    conv_lhs => rhs; rw [← cfc_id' ℝ k hs]
    rw [← cfc_mul f (fun x => x) k hf.continuousOn continuousOn_id,
      ← cfc_mul f m k hf.continuousOn hm.continuousOn]
    apply cfc_congr
    intro x _
    rcases le_total x δ with h|h
    · simp [m,min_eq_right h]
    simp [f,g,max_eq_right h,mul_inv_cancel₀ (hδ.trans_le h).ne']
  · rw [he,cfc_mul (fun x => x) g k continuousOn_id hg.continuousOn,cfc_id' ℝ k hs]
  · rw [he,show (fun x => x * g x) = (fun x => g x * x) from funext fun _ => mul_comm _ _,
      cfc_mul g (fun x => x) k hg.continuousOn continuousOn_id,cfc_id' ℝ k hs]

theorem hereditary_action {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {r k l b : A}
    (hr : r*k = r*l) (hb : b ∈ hereditary r) : b*k = b*l := by
  have hs : IsClosed {x : A | x*k = x*l} := isClosed_eq
    (continuous_id.mul continuous_const) (continuous_id.mul continuous_const)
  have h : (sandwich r : Set A) ⊆ {x : A | x*k = x*l} := by
    rintro _ ⟨x,rfl⟩
    change r*x*r*k = r*x*r*l
    rw [mul_assoc,hr,← mul_assoc]
  exact closure_minimal h hs hb

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

variable {A : Type*} [CStarAlgebra A]

open scoped CStarAlgebra
variable [Nontrivial A]

theorem small_left {u : A} (hu : u ∈ unitary A) (a : A) : ‖u*a‖ ≤ ‖a‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (CStarRing.norm_of_mem_unitary hu).le)

theorem patch_ratio {U V k a : A} (hu : U ∈ unitary A) {ρ : ℝ}
    (hb : ‖U*k-a‖ < ρ) (hc : ‖V*k-a‖ < ρ) :
    ‖(star U*V-1)*k‖ ≤ 2*ρ := by
  have he : (star U*V-1)*k = star U * ((V*k-a)-(U*k-a)) := by
    rw [sub_sub_sub_cancel_right,mul_sub,← mul_assoc,← mul_assoc,hu.1,one_mul,sub_mul,one_mul]
  rw [he]
  apply (small_left (show star U ∈ unitary A from by
    exact ⟨by rw [star_star];exact hu.2,by rw [star_star];exact hu.1⟩) _).trans
  exact (norm_sub_le _ _).trans (by linarith)

theorem patch_ratio_both {U V k a : A} (hu : U ∈ unitary A) (hv : V ∈ unitary A)
    (hk : star k = k) {ρ : ℝ} (hb : ‖U*k-a‖ < ρ) (hc : ‖V*k-a‖ < ρ) :
    ‖(star U*V-1)*k‖ ≤ 2*ρ ∧ ‖k*(star U*V-1)‖ ≤ 2*ρ := by
  refine ⟨patch_ratio hu hb hc,?_⟩
  rw [← norm_star,star_mul,star_sub,star_mul,star_star,star_one,hk]
  exact patch_ratio hv hc hb

omit [Nontrivial A] in
theorem ratio_cut {W k r d : A} (hr : ‖r‖ ≤ 1)
    (hl : 1-r = k*d) (hm : 1-r = d*k) {ρ : ℝ}
    (hb : ‖(W-1)*k‖ ≤ 2*ρ) (hc : ‖k*(W-1)‖ ≤ 2*ρ) :
    ‖1+r*(W-1)*r-W‖ ≤ 4*ρ*‖d‖ := by
  have he : W-(1+r*(W-1)*r) = d*(k*(W-1)) + r*((W-1)*k*d) := by
    rw [← mul_assoc d,← hm,mul_assoc (W-1),← hl]
    noncomm_ring
  rw [norm_sub_rev,he]
  have h₁ := (norm_mul_le d (k*(W-1))).trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
  have h₂ := (norm_mul_le ((W-1)*k) d).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have h₃ := (norm_mul_le r ((W-1)*k*d)).trans (mul_le_of_le_one_left (norm_nonneg _) hr)
  exact (norm_add_le _ _).trans (by linarith)

theorem unit_close_segment {W Y : A} (hw : W ∈ unitary A) (hy : ‖Y-W‖ < 1) (t : I) :
    IsUnit (Path.segment Y W t) := by
  have hu : IsUnit W := ⟨⟨W,star W,hw.2,hw.1⟩,rfl⟩
  let x := Path.segment Y W t
  have hx : ‖x-W‖ < 1 := by
    have he := segment_convex_mem (convex_ball W 1)
      (a := Y) (b := W) (by rwa [Metric.mem_ball,dist_eq_norm]) (Metric.mem_ball_self zero_lt_one) t
    rwa [Metric.mem_ball,dist_eq_norm] at he
  have hb : ‖star W * (W-x)‖ < 1 := by
    rw [← norm_sub_rev] at hx
    exact (small_left (show star W ∈ unitary A from
      ⟨by rw [star_star];exact hw.2,by rw [star_star];exact hw.1⟩) _).trans_lt hx
  have hz := hu.mul (isUnit_one_sub_of_norm_lt_one hb)
  rwa [mul_sub,mul_one,← mul_assoc,hw.2,one_mul,sub_sub_cancel] at hz

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

variable {A : Type*} [CStarAlgebra A]

open scoped CStarAlgebra
variable [Nontrivial A]

def patchArea (a : A) (ε : ℝ) := {x | IsUnit x ∧ ‖x-a‖ < ε}

theorem patch_bound {a U Z k l L : A} (hu : U ∈ unitary A) (hz : ‖Z‖ ≤ 2)
    (he : (Z-1)*k = (Z-1)*l) {δ : ℝ} (hl : ‖l‖ ≤ δ) (ha : ‖U*k-a‖ < δ)
    (hk : ‖L-k‖ < δ) : ‖U*Z*L-a‖ < 6*δ := by
  have hδ := (norm_nonneg _).trans_lt ha
  have h₁ := (norm_mul_le Z (L-k)).trans
    (mul_le_mul hz hk.le (norm_nonneg _) (by norm_num))
  have h₂ : ‖(Z-1)*k‖ ≤ 3*δ := by
    rw [he]
    apply (norm_mul_le _ _).trans
    exact mul_le_mul ((norm_sub_le _ _).trans (by rw [CStarRing.norm_one]; linarith))
      hl (norm_nonneg _) (by norm_num)
  have h₃ : ‖Z*(L-k)+(Z-1)*k‖ ≤ 5*δ := (norm_add_le _ _).trans (by linarith)
  rw [show U*Z*L-a = U*(Z*(L-k)+(Z-1)*k)+(U*k-a) by noncomm_ring]
  apply (norm_add_le _ _).trans_lt
  linarith [(small_left hu _).trans h₃]

omit [Nontrivial A] in
theorem patch_segment {a b c : A} {ε : ℝ} (hb : ‖b-a‖ < ε) (hc : ‖c-a‖ < ε)
    (hi : ∀ t, IsUnit (Path.segment b c t)) : JoinedIn (patchArea a ε) b c := by
  refine ⟨Path.segment b c,fun t => ⟨hi t,?_⟩⟩
  have he := segment_convex_mem (convex_ball a ε) (a := b) (b := c)
    (by rwa [Metric.mem_ball,dist_eq_norm]) (by rwa [Metric.mem_ball,dist_eq_norm]) t
  rwa [Metric.mem_ball,dist_eq_norm] at he

theorem patch_middle {a U V k l L Y : A} {δ : ℝ}
    (hu : U ∈ unitary A) (hv : V ∈ unitary A) (hi : IsUnit L)
    (hl : ‖l‖ ≤ δ) (ha : ‖U*k-a‖ < δ) (hk : ‖L-k‖ < δ)
    (hc : ‖V*L-a‖ < 6*δ) (hy : ‖Y-star U*V‖ < 1)
    (hj : JoinedIn {Z : A | IsUnit Z ∧ ‖Z‖ ≤ 2 ∧ (Z-1)*k = (Z-1)*l} 1 Y) :
    JoinedIn (patchArea a (6*δ)) (U*L) (V*L) := by
  have hui : IsUnit U := ⟨⟨U,star U,hu.2,hu.1⟩,rfl⟩
  have hw : star U * V ∈ unitary A := by
    exact (unitary A).mul_mem (show star U ∈ unitary A from
      ⟨by rw [star_star];exact hu.2,by rw [star_star];exact hu.1⟩) hv
  have hm := hj.map (show Continuous (fun z => U*z*L) by fun_prop)
  have hp : JoinedIn (patchArea a (6*δ)) (U*L) (U*Y*L) := by
    rw [mul_one] at hm
    apply hm.mono
    rintro _ ⟨z,⟨hz,hn,he⟩,rfl⟩
    exact ⟨(hui.mul hz).mul hi,patch_bound hu hn he hl ha hk⟩
  refine hp.trans (patch_segment hp.target_mem.2 hc ?_)
  intro t
  have ht := (hui.mul (unit_close_segment hw hy t)).mul hi
  rwa [segment_left,segment_right,← mul_assoc U (star U),hu.2,one_mul] at ht

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

variable {A : Type*} [CStarAlgebra A]

open scoped CStarAlgebra
variable [Nontrivial A]

def CutControl (A : Type*) [CStarAlgebra A] : Prop :=
  ∀ r : A, star r = r → ∀ (k l : A), r*k = r*l → ∀ Y : A,
    IsUnit (1+r*Y*r) → ‖1+r*Y*r‖ ≤ 2 →
      JoinedIn {Z : A | IsUnit Z ∧ ‖Z‖ ≤ 2 ∧ (Z-1)*k = (Z-1)*l} 1 (1+r*Y*r)

theorem tree_control : CutControl TreeStar := by
  intro r hs k l he Y hu hn
  have hb : 1+(r : TreeAlg)*Y*r-1 ∈ hereditary (r : TreeAlg) := by
    rw [add_sub_cancel_left]
    exact sandwich_mem _ _
  have hj := bounded_local_join (h := r) (a := (1+r*Y*r : TreeStar)) hs hu hb hn
  apply hj.mono
  rintro z ⟨hz,hz',hm⟩
  exact ⟨hz,hz',hereditary_action (A := TreeAlg) (k := k) (l := l) he hm⟩

omit [Nontrivial A] in
theorem modulus_star (a : A) : star (modulusC a) = modulusC a := by
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  exact (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (star a * a))).star_eq

theorem patch_ready (ht : CutControl A) (a : A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > 0, ρ ≤ δ ∧ ∀ U V L : A, U ∈ unitary A → V ∈ unitary A → IsUnit L →
      ‖U*modulusC a-a‖ < ρ → ‖V*modulusC a-a‖ < ρ → ‖L-modulusC a‖ < δ →
      ‖V*L-a‖ < 6*δ → JoinedIn (patchArea a (6*δ)) (U*L) (V*L) := by
  obtain ⟨r,d,l,hs,hr,hl,he,hd,hk⟩ := patch_cut a hδ
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between (show 0 < min δ (1/(4*(‖d‖+1))) from
    lt_min hδ (by positivity))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hρ'
  refine ⟨ρ,hρ,h₁.le,?_⟩
  intro U V L hu hv hi hb hc hm hn
  let W := star U*V
  let Y := 1+r*(W-1)*r
  have hw : W ∈ unitary A := (unitary A).mul_mem (show star U ∈ unitary A from
    ⟨by rw [star_star];exact hu.2,by rw [star_star];exact hu.1⟩) hv
  have hy : ‖Y-W‖ < 1 := by
    obtain ⟨h₃,h₄⟩ := patch_ratio_both hu hv (modulus_star _) hb hc
    apply (ratio_cut hr hd hk h₃ h₄).trans_lt
    rw [lt_div_iff₀ (by positivity)] at h₂
    linarith
  have hy₁ := unit_close_segment hw hy 0
  rw [Path.source] at hy₁
  have hy₂ : ‖Y‖ ≤ 2 := (norm_le_norm_sub_add Y W).trans
    (by rw [CStarRing.norm_of_mem_unitary hw]; linarith)
  exact patch_middle hu hv hi hl (hb.trans h₁) hm hn hy (ht r hs _ _ he _ hy₁ hy₂)

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

variable {A : Type*} [CStarAlgebra A]

open scoped CStarAlgebra
open Metric

def CanPatch {X : Type*} [MetricSpace X] (S : Set X) : Prop :=
  ∀ a : X, ∀ ε > 0, ∃ η > 0, ∀ b ∈ S, ∀ c ∈ S, dist b a < η → dist c a < η →
    JoinedIn (S ∩ ball a ε) b c

variable [Nontrivial A]

theorem polar_near {a b : A} (hb : IsUnit b) {ρ : ℝ} (hd : ‖b-a‖ < ρ/2)
    (hm : ‖modulusC b-modulusC a‖ < ρ/2) : ‖polarUnit b*modulusC a-a‖ < ρ := by
  have he := small_left (polar_unitary hb) (modulusC a-modulusC b)
  rw [mul_sub,polar_mul_modulus hb,norm_sub_rev (modulusC a)] at he
  have hk := norm_sub_le_norm_sub_add_norm_sub (polarUnit b * modulusC a) b a
  linarith

theorem can_patch (ht : CutControl A) : CanPatch {x : A | IsUnit x} := by
  intro a ε hε
  let δ := ε / 6
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨ρ,hρ,hδ,h⟩ := patch_ready ht a hd
  obtain ⟨η,hη,he⟩ := Metric.continuousAt_iff.mp
    (modulus_cont.continuousAt (x := a)) (ρ/2) (half_pos hρ)
  refine ⟨min η (ρ/2),lt_min hη (half_pos hρ),?_⟩
  intro b hb c hc hba hca
  have ib : IsUnit b := hb
  have ic : IsUnit c := hc
  obtain ⟨hb',hb''⟩ := lt_min_iff.mp hba
  obtain ⟨hc',hc''⟩ := lt_min_iff.mp hca
  have h₁ := he hb'
  have h₂ := he hc'
  rw [dist_eq_norm] at h₁ h₂ hb'' hc''
  have hb₁ := polar_near ib hb'' h₁
  have hc₁ := polar_near ic hc'' h₂
  have hh := h _ _ _ (polar_unitary ib) (polar_unitary ic) (modulus_unit ic) hb₁ hc₁
    (by linarith) (by rw [polar_mul_modulus ic]; linarith)
  rw [polar_mul_modulus ic] at hh
  have hp : JoinedIn (patchArea a (6*δ)) b c := by
    refine JoinedIn.trans (patch_segment (by linarith) hh.source_mem.2 ?_) hh
    intro t
    have hi := (polar_properties ib).2.1.mul (positive_segment ib ic t)
    rwa [segment_left,polar_mul_modulus ib] at hi
  rw [show 6*δ = ε by unfold δ; ring] at hp
  exact hp.mono (fun x hx => ⟨hx.1,by rw [mem_ball,dist_eq_norm]; exact hx.2⟩)

theorem local_patch : CanPatch {x : TreeAlg | IsUnit x} := by
  have ht : Nontrivial TreeStar := by
    refine ⟨1,0,fun he => ?_⟩
    have hn := congrArg (fun a : TreeStar => ‖a.val (deltaOne Reflections)‖) he
    change ‖deltaOne Reflections‖ = ‖(0 : Hilbert Reflections)‖ at hn
    rw [deltaOne_norm,norm_zero] at hn
    exact one_ne_zero hn
  exact can_patch tree_control

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

open Filter Metric Topology Set
variable {X : Type*} [MetricSpace X] {S : Set X} {f : ℝ → X}

def arcRegion (S : Set X) (f : ℝ → X) (ε s t : ℝ) :=
  {x : X | x ∈ S ∧ ∀ u ∈ Icc s t, dist x (f u) < ε}

def fitsArc (S : Set X) (f : ℝ → X) (ε δ s : ℝ) :=
  ∀ t ∈ Icc s (s+δ), ∀ b ∈ S, ∀ c ∈ S, dist b (f s) < δ → dist c (f t) < δ →
    JoinedIn (arcRegion S f ε s t) b c

theorem patch_scale (hp : CanPatch S) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, fitsArc S f ε δ s := by
  suffices ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, fitsArc S f ε δ s by
    exact (this.filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists.imp fun _ h => h.symm
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro a _
  obtain ⟨η,hη,he⟩ := hp (f a) (ε/2) (half_pos hε)
  obtain ⟨r,hr,hf'⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := a))
    (min (ε/2) (η/2)) (lt_min (half_pos hε) (half_pos hη))
  have hh : Continuous (fun z : ℝ × ℝ => z.1 + dist z.2 a) :=
    continuous_fst.add (continuous_snd.dist continuous_const)
  filter_upwards [(isOpen_lt hh (continuous_const (y := r))).eventually_mem
    (show (0,a) ∈ {z : ℝ × ℝ | z.1+dist z.2 a < r} by simpa using hr),
    (isOpen_lt continuous_fst (continuous_const (y := η/2))).eventually_mem
      (show (0,a) ∈ {z : ℝ × ℝ | z.1 < η/2} from half_pos hη)] with z hz hη'
  intro t ht b hb c hc h₁ h₂
  have near (u : ℝ) (hu : u ∈ Icc z.2 t) :
      dist (f u) (f a) < ε/2 ∧ dist (f u) (f a) < η/2 := by
    apply lt_min_iff.mp
    apply hf'
    apply (dist_triangle u z.2 a).trans_lt
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu.1)]
    exact lt_of_le_of_lt (add_le_add_left (by linarith [hu.2,ht.2] : u-z.2 ≤ z.1) _) hz
  change z.1 < η/2 at hη'
  have h₃ : dist b (f a) < η := (dist_triangle _ (f z.2) _).trans_lt
    (by linarith [(near z.2 (left_mem_Icc.mpr ht.1)).2])
  have h₄ : dist c (f a) < η := (dist_triangle _ (f t) _).trans_lt
    (by linarith [(near t (right_mem_Icc.mpr ht.1)).2])
  apply (he b hb c hc h₃ h₄).mono
  rintro x ⟨hx,hx'⟩
  refine ⟨hx,fun u hu => (dist_triangle x (f a) (f u)).trans_lt ?_⟩
  rw [dist_comm (f a)]
  exact (add_lt_add (show dist x (f a) < ε/2 from hx') (near u hu).1).trans_eq (add_halves ε)

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

open Filter Metric Topology Set
variable {X : Type*} [MetricSpace X] {S : Set X} {f : ℝ → X}

def arcApprox (S : Set X) (f : ℝ → X) (ε t : ℝ) (a b : X) :=
  ∃ g : ℝ → X, Continuous g ∧ g 0 = a ∧ g t = b ∧
    ∀ u ∈ Icc 0 t, g u ∈ S ∧ dist (g u) (f u) < ε

variable {a b c : X} {ε s t : ℝ}

theorem arc_extend (h : arcApprox S f ε s a b) (hs : 0 ≤ s) (ht : s < t)
    (hj : JoinedIn (arcRegion S f ε s t) b c) : arcApprox S f ε t a c := by
  obtain ⟨g,hg,h₀,h₁,he⟩ := h
  obtain ⟨p,hp⟩ := hj
  let l := fun x => p.extend ((x-s)/(t-s))
  have hl : Continuous l := by unfold l; fun_prop
  have hb : l s = b := by simp [l]
  have hc : l t = c := by simp [l,sub_ne_zero.mpr ht.ne']
  refine ⟨fun x => if x ≤ s then g x else l x,
    Continuous.if_le hg hl continuous_id continuous_const (fun x hx => by
      change x = s at hx; rw [hx,h₁,hb]),by simp [hs,h₀],by simp [ht.not_ge,hc],?_⟩
  intro u hu
  dsimp only
  split
  · exact he u ⟨hu.1,by assumption⟩
  have hm : l u ∈ range p := by rw [← p.extend_range]; exact mem_range_self _
  obtain ⟨v,hv⟩ := hm
  rw [← hv]
  exact ⟨(hp v).1,(hp v).2 u ⟨le_of_not_ge (by assumption),hu.2⟩⟩

theorem arc_loop (hp : CanPatch S) (hd : Dense S) (hf : Continuous f) (h : f 0 = f 1)
    (hε : 0 < ε) : ∃ a : X, arcApprox S f ε 1 a a := by
  obtain ⟨δ,hδ,hp'⟩ := patch_scale hp hf hε
  obtain ⟨a,ha,h₀⟩ := hd.exists_mem_open isOpen_ball
    ⟨f 0,mem_ball_self (half_pos (lt_min hδ hε))⟩
  have hb : dist a (f 0) < min δ ε := (show dist a (f 0) < _ from h₀).trans
    (half_lt_self (lt_min hδ hε))
  have hzero : arcApprox S f ε 0 a a := by
    refine ⟨fun _ => a,continuous_const,rfl,rfl,?_⟩
    intro u hu
    rw [le_antisymm hu.2 hu.1]
    exact ⟨ha,(lt_min_iff.mp hb).2⟩
  have step (n : ℕ) : ∀ t : ℝ, 0 < t → t ≤ 1 → t ≤ n*δ →
      ∀ b ∈ S, dist b (f t) < δ → arcApprox S f ε t a b := by
    induction n with
    | zero => intro t ht _ h; simp at h; exact (ht.not_ge h).elim
    | succ n ih =>
      intro t ht hu hn b hb' he
      by_cases hl : t ≤ δ
      · exact arc_extend hzero le_rfl ht
          (hp' 0 ⟨le_rfl,zero_le_one⟩ t ⟨ht.le,by simpa⟩ a ha b hb' (lt_min_iff.mp hb).1 he)
      obtain ⟨c,hc,hc'⟩ := hd.exists_mem_open isOpen_ball ⟨f (t-δ),mem_ball_self hδ⟩
      have hs : 0 < t-δ := sub_pos.mpr (not_le.mp hl)
      have hk : t-δ ≤ 1 := by linarith
      have hh := ih (t-δ) hs hk (by push_cast at hn; linarith) c hc hc'
      exact arc_extend hh hs.le (by linarith)
        (hp' _ ⟨hs.le,hk⟩ t ⟨by linarith,by simp⟩ c hc b hb' hc' he)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  exact ⟨a,step n 1 zero_lt_one le_rfl ((div_lt_iff₀ hδ).mp hn).le a ha
    (by rw [← h];exact (lt_min_iff.mp hb).1)⟩

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

open Filter Metric Topology Set
variable {X : Type*} [MetricSpace X] {S : Set X} {f : ℝ → X}

theorem circle_patch (hp : CanPatch S) (hd : Dense S) (f : C(Circle,X))
    {ε : ℝ} (hε : 0 < ε) : ∃ g : C(Circle,X), (∀ z, g z ∈ S) ∧ dist f g < ε := by
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  let F := fun t : ℝ => f (e (t : AddCircle (1 : ℝ)))
  have hF : Continuous F := by unfold F; fun_prop
  have h : F 0 = F 1 := by
    have he := AddCircle.coe_add_period (1 : ℝ) 0
    rw [zero_add] at he
    unfold F
    rw [he]
  obtain ⟨a,g,hg,h₀,h₁,he⟩ := arc_loop hp hd hF h hε
  have hh : g 0 = g (0+1) := by rw [zero_add,h₀,h₁]
  let G : C(Circle,X) := ⟨fun z => AddCircle.liftIco 1 0 g (e.symm z),
    (AddCircle.liftIco_continuous hh hg.continuousOn).comp e.symm.continuous⟩
  have hv (z : Circle) : G z ∈ S ∧ dist (f z) (G z) < ε := by
    let t := AddCircle.equivIco 1 0 (e.symm z)
    have ht : (t.val : AddCircle (1 : ℝ)) = e.symm z := AddCircle.coe_equivIco
    have hz := he t.val ⟨t.property.1,by simpa using t.property.2.le⟩
    unfold F at hz
    rw [ht,e.apply_symm_apply,dist_comm] at hz
    exact hz
  exact ⟨G,fun z => (hv z).1,(ContinuousMap.dist_lt_iff hε).mpr (fun z => (hv z).2)⟩

theorem map_unit_of_pointwise {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (g : C(Circle,A)) (hg : ∀ z, IsUnit (g z)) : IsUnit g := by
  have hc : Continuous (fun z => Ring.inverse (g z)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have h : ContinuousAt Ring.inverse (g z) := NormedRing.inverse_continuousAt (hg z).unit
    exact h.comp g.continuous.continuousAt
  let k : C(Circle,A) := ⟨_,hc⟩
  exact ⟨⟨g,k,ContinuousMap.ext fun z => Ring.mul_inverse_cancel _ (hg z),
    ContinuousMap.ext fun z => Ring.inverse_mul_cancel _ (hg z)⟩,rfl⟩

theorem patch_density {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (hp : CanPatch {x : A | IsUnit x}) (hd : Dense {x : A | IsUnit x}) :
    Dense {g : C(Circle,A) | IsUnit g} := by
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g,hg,he⟩ := circle_patch hp hd f hε
  exact ⟨g,map_unit_of_pointwise g hg,he⟩

theorem tree_circle_density : Dense {g : C(Circle,TreeAlg) | IsUnit g} :=
  patch_density local_patch reflections_density

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

open scoped CStarAlgebra
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {M : Type*} [Group M]

def starGraph (v : M →* A) (w : M →* B) (hv : ∀ m, star (v m) = v m⁻¹)
    (hw : ∀ m, star (w m) = w m⁻¹) : StarSubalgebra ℂ (A × B) where
  carrier := (graphSpan v w : Set (A × B))
  add_mem' := fun hx hy => (graphSpan v w).add_mem hx hy
  mul_mem' := fun hx hy => graph_mul (fun k l => (map_mul v k l).symm) hx hy
  algebraMap_mem' c := by
    have h := (graphSpan v w).smul_mem c (graph_mem v w 1)
    rw [map_one,map_one] at h
    rw [Algebra.algebraMap_eq_smul_one]
    exact h
  star_mem' := by
    intro x hx
    change x ∈ graphSpan v w at hx
    change star x ∈ graphSpan v w
    unfold graphSpan at hx
    induction hx using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨m,rfl⟩ := ha
      change (star (v m),star (w m)) ∈ _
      rw [hv,hw]
      exact graph_mem _ _ _
    | zero => rw [star_zero]; exact (graphSpan v w).zero_mem
    | add a b _ _ ha hb =>
      rw [star_add]; exact (graphSpan v w).add_mem ha hb
    | smul c a _ ha =>
      rw [star_smul]; exact (graphSpan v w).smul_mem _ ha

theorem dense_graph_projection (S : StarSubalgebra ℂ (A × B)) [IsClosed (S : Set (A × B))]
    (h : ∀ x : S, x.val.1 = 0 ↔ x.val.2 = 0)
    (ha : DenseRange (fun x : S => x.val.1))
    (hb : DenseRange (fun x : S => x.val.2))
    (hd : Dense {x : B | IsUnit x}) : Dense {x : A | IsUnit x} := by
  let f := (StarAlgHom.fst ℂ A B).comp S.subtype
  let g := (StarAlgHom.snd ℂ A B).comp S.subtype
  have hi : Function.Injective g := by
    intro x y he
    have hz : g (x-y) = 0 := by rw [map_sub,he,sub_self]
    exact Subtype.ext (Prod.ext (sub_eq_zero.mp ((h (x-y)).mpr hz)) he)
  have hg := NonUnitalStarAlgHom.isometry g hi
  have hs : Function.Surjective g :=
    by
      intro x
      change x ∈ Set.range g
      rw [← hg.isClosedEmbedding.isClosed_range.closure_eq]
      exact hb x
  let e : S ≃⋆ₐ[ℂ] B := StarAlgEquiv.ofBijective g ⟨hi,hs⟩
  have hm : Set.MapsTo (fun b => f (e.symm b)) {x : B | IsUnit x} {x : A | IsUnit x} :=
    fun _ hx => (IsUnit.map e.symm hx).map f
  have hc : Continuous (fun b => f (e.symm b)) :=
    continuous_fst.comp (continuous_subtype_val.comp
      (NonUnitalStarAlgHom.isometry e.symm e.symm.injective).continuous)
  intro a
  apply closure_minimal _ isClosed_closure (ha a)
  rintro _ ⟨x,rfl⟩
  have he := hm.closure hc (hd (e x))
  dsimp only at he
  rw [e.symm_apply_apply] at he
  exact he

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

open scoped CStarAlgebra
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {M : Type*} [Group M]

def spansDensely {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (f : M →* A) :=
  Dense (Submodule.span ℂ (Set.range f) : Set A)

theorem zero_graph (S : StarSubalgebra ℂ (A × B)) (p : A →L[ℂ] ℂ) (q : B →L[ℂ] ℂ)
    (hp : ∀ x, p (star x*x) = 0 ↔ x = 0) (hq : ∀ y, q (star y*y) = 0 ↔ y = 0)
    (he : ∀ x ∈ S, p x.1 = q x.2) (x : S) : x.val.1 = 0 ↔ x.val.2 = 0 := by
  rw [← hp,← hq]
  have h := he _ (S.mul_mem (S.star_mem' x.property) x.property)
  change p (star x.val.1*x.val.1) = q (star x.val.2*x.val.2) at h
  rw [h]

theorem graph_density (v : M →* A) (w : M →* B) (hv : ∀ m, star (v m) = v m⁻¹)
    (hw : ∀ m, star (w m) = w m⁻¹) (dv : spansDensely v) (dw : spansDensely w)
    (p : A →L[ℂ] ℂ) (q : B →L[ℂ] ℂ)
    (hp : ∀ x, p (star x*x) = 0 ↔ x = 0) (hq : ∀ y, q (star y*y) = 0 ↔ y = 0)
    (he : ∀ m, p (v m) = q (w m)) (hd : Dense {x : B | IsUnit x}) :
    Dense {x : A | IsUnit x} := by
  let R := starGraph v w hv hw
  let S := R.topologicalClosure
  have : IsClosed (S : Set (A × B)) := R.isClosed_topologicalClosure
  have h : ∀ x ∈ S, p x.1 = q x.2 := by
    have h₁ : (R : Set (A × B)) ⊆ {x | p x.1 = q x.2} := by
      intro x hx
      change x ∈ Submodule.span ℂ (Set.range fun m => (v m,w m)) at hx
      change p x.1 = q x.2
      induction hx using Submodule.span_induction with
      | mem a ha => obtain ⟨m,rfl⟩ := ha; exact he m
      | zero => simp
      | add x y _ _ hx hy => simp only [Prod.fst_add,Prod.snd_add,map_add,hx,hy]
      | smul c x _ hx => simp only [Prod.smul_fst,Prod.smul_snd,map_smul,hx]
    exact fun _ hx => closure_minimal h₁
      (isClosed_eq (p.continuous.comp continuous_fst) (q.continuous.comp continuous_snd)) hx
  have hm (m : M) : (v m,w m) ∈ S := subset_closure (graph_mem v w m)
  apply dense_graph_projection S (zero_graph S p q hp hq h) _ _ hd
  · let f : S →ₗ[ℂ] A := (LinearMap.fst ℂ A B).comp S.toSubalgebra.toSubmodule.subtype
    have h₁ : Submodule.span ℂ (Set.range v) ≤ LinearMap.range f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨m,rfl⟩
      exact ⟨⟨_,hm m⟩,rfl⟩
    change Dense (LinearMap.range f : Set A)
    exact Dense.mono h₁ dv
  · let g : S →ₗ[ℂ] B := (LinearMap.snd ℂ A B).comp S.toSubalgebra.toSubmodule.subtype
    have h₂ : Submodule.span ℂ (Set.range w) ≤ LinearMap.range g := by
      apply Submodule.span_le.mpr
      rintro _ ⟨m,rfl⟩
      exact ⟨⟨_,hm m⟩,rfl⟩
    change Dense (LinearMap.range g : Set B)
    exact Dense.mono h₂ dw

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

open scoped CStarAlgebra
open AddCircle MeasureTheory
variable {A : Type*} [CStarAlgebra A]

abbrev PeriodOne := AddCircle (1 : ℝ)

def pureLoop (f : C(PeriodOne,ℂ)) (x : A) : C(PeriodOne,A) :=
  ⟨fun z => f z • x, f.continuous.smul continuous_const⟩

def loopWords {M : Type*} [Group M] (v : M →* A) :
    (M × Multiplicative ℤ) →* C(PeriodOne,A) where
  toFun m := pureLoop (fourier m.2.toAdd) (v m.1)
  map_one' := by
    refine ContinuousMap.ext fun z => ?_
    change fourier (Multiplicative.toAdd (1 : Multiplicative ℤ)) z • v 1 = (1 : A)
    rw [toAdd_one,fourier_zero,map_one,one_smul]
  map_mul' x y := by
    refine ContinuousMap.ext fun z => ?_
    change fourier (x.2*y.2).toAdd z • v (x.1*y.1) =
      (fourier x.2.toAdd z • v x.1) * (fourier y.2.toAdd z • v y.1)
    rw [toAdd_mul,fourier_add,map_mul,smul_mul_assoc,mul_smul_comm,smul_smul]

variable {M : Type*} [Group M] (v : M →* A)

theorem loop_star (hv : ∀ m, star (v m) = v m⁻¹) (m : M × Multiplicative ℤ) :
    star (loopWords v m) = loopWords v m⁻¹ := by
  refine ContinuousMap.ext fun z => ?_
  change star (fourier m.2.toAdd z • v m.1) =
    fourier (m.2⁻¹).toAdd z • v m.1⁻¹
  rw [toAdd_inv,fourier_neg,star_smul,Complex.star_def,hv]

theorem pure_scalar_mem (N : Submodule ℂ C(PeriodOne,A)) (hN : IsClosed (N : Set C(PeriodOne,A)))
    (x : A) (h : ∀ n, pureLoop (fourier n) x ∈ N) (f : C(PeriodOne,ℂ)) :
    pureLoop f x ∈ N := by
  let L : C(PeriodOne,ℂ) →ₗ[ℂ] C(PeriodOne,A) :=
    { toFun := fun g => pureLoop g x
      map_add' := fun g k => ContinuousMap.ext (fun z => add_smul (g z) (k z) x)
      map_smul' := fun c g => ContinuousMap.ext (fun z => mul_smul c (g z) x) }
  have hc : Continuous L := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : C(PeriodOne,ℂ) × PeriodOne => z.1 z.2 • x)
    fun_prop
  have hl : Submodule.span ℂ (Set.range (@fourier 1)) ≤ N.comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact h n
  have hf : f ∈ (Submodule.span ℂ (Set.range (@fourier 1))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; exact Submodule.mem_top
  exact closure_minimal (show (Submodule.span ℂ (Set.range (@fourier 1)) : Set C(PeriodOne,ℂ)) ⊆ L ⁻¹' (N : Set C(PeriodOne,A)) from hl)
    (hN.preimage hc) hf

theorem pure_mem (hd : spansDensely v) (f : C(PeriodOne,ℂ)) (x : A) :
    pureLoop f x ∈ (Submodule.span ℂ (Set.range (loopWords v))).topologicalClosure := by
  let N := (Submodule.span ℂ (Set.range (loopWords v))).topologicalClosure
  have hn : IsClosed (N : Set C(PeriodOne,A)) := Submodule.isClosed_topologicalClosure _
  let L : A →ₗ[ℂ] C(PeriodOne,A) :=
    { toFun := pureLoop f
      map_add' := fun a b => ContinuousMap.ext (fun z => smul_add (f z) a b)
      map_smul' := fun c a => ContinuousMap.ext (fun z => smul_comm (f z) c a) }
  have hc : Continuous L := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : A × PeriodOne => f z.2 • z.1)
    fun_prop
  have hl : Submodule.span ℂ (Set.range v) ≤ N.comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m,rfl⟩
    apply pure_scalar_mem N hn (v m) _ f
    intro n
    exact subset_closure (Submodule.subset_span (Set.mem_range_self (f := loopWords v)
      (m,Multiplicative.ofAdd n)))
  exact closure_minimal (show (Submodule.span ℂ (Set.range v) : Set A) ⊆ L ⁻¹' (N : Set C(PeriodOne,A)) from hl) (hn.preimage hc) (hd x)

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

open scoped CStarAlgebra
open AddCircle MeasureTheory
variable {A : Type*} [CStarAlgebra A]

open Metric Set

theorem pure_dense (N : Submodule ℂ C(PeriodOne,A)) (hN : IsClosed (N : Set C(PeriodOne,A)))
    (hp : ∀ f x, pureLoop f x ∈ N) (g : C(PeriodOne,A)) : g ∈ N := by
  classical
  rw [← SetLike.mem_coe,← hN.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  let U := fun z => {w | dist (g z) (g w) < ε}
  have ho (z) : IsOpen (U z) :=
    isOpen_lt (continuous_const.dist g.continuous) continuous_const
  have hc : (univ : Set PeriodOne) ⊆ ⋃ i, U i :=
    fun z _ => mem_iUnion.mpr ⟨z,by change dist (g z) (g z) < ε; rwa [dist_self]⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  have hcov : (univ : Set PeriodOne) ⊆ ⋃ i : s, U i := by
    intro z hz
    obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp (hs hz)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,he⟩
  obtain ⟨p,hp'⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : s => U i) (fun _ => ho _) hcov
  let f := fun i : s => (⟨fun z => (p i z : ℂ),by fun_prop⟩ : C(PeriodOne,ℂ))
  let k := fun i : s => pureLoop (f i) (g i)
  refine ⟨∑ i, k i,N.sum_mem (fun i _ => hp _ _), (ContinuousMap.dist_lt_iff hε).mpr ?_⟩
  intro z
  have hm := p.finsum_smul_mem_convex (g := fun i _ => g i) (mem_univ z)
    (t := ball (g z) ε) (fun i hi => hp' i (subset_closure hi)) (convex_ball _ _)
  rw [finsum_eq_sum_of_fintype,mem_ball] at hm
  rw [dist_comm,ContinuousMap.sum_apply]
  have hk (i : s) : k i z = p i z • g i := by
    change (p i z : ℂ) • g i = _
    rw [Complex.coe_smul]
  simp only [hk]
  exact hm

theorem loop_span {M : Type*} [Group M] (v : M →* A) (hd : spansDensely v) :
    spansDensely (loopWords v) := by
  intro f
  exact pure_dense _ (Submodule.isClosed_topologicalClosure _) (pure_mem v hd) f

theorem pull_circle_density (hd : Dense {f : C(Circle,A) | IsUnit f}) :
    Dense {f : C(PeriodOne,A) | IsUnit f} := by
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  let L : C(Circle,A) →* C(PeriodOne,A) :=
    { toFun := fun f => f.comp ⟨e,e.continuous⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hc : Continuous L := ContinuousMap.continuous_precomp ⟨e,e.continuous⟩
  have hm : Set.MapsTo L {f | IsUnit f} {g | IsUnit g} := fun _ h => IsUnit.map _ h
  intro g
  have he : L (g.comp ⟨e.symm,e.symm.continuous⟩) = g :=
    ContinuousMap.ext fun t => congrArg g (e.symm_apply_apply t)
  exact he ▸ hm.closure hc (hd (g.comp ⟨e.symm,e.symm.continuous⟩))

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

open scoped CStarAlgebra
open AddCircle MeasureTheory
variable {A : Type*} [CStarAlgebra A]

def loopTrace (p : A →L[ℂ] ℂ) : C(PeriodOne,A) →L[ℂ] ℂ := by
  have hi (x : C(PeriodOne,A)) : Integrable (fun t => p (x t)) haarAddCircle :=
    (p.continuous.comp x.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let L : C(PeriodOne,A) →ₗ[ℂ] ℂ :=
    { toFun := fun x => ∫ t, p (x t) ∂haarAddCircle
      map_add' := fun x y => by
        simp only [ContinuousMap.add_apply,map_add,integral_add (hi x) (hi y)]
      map_smul' := fun c x => by
        simp only [ContinuousMap.smul_apply,map_smul,integral_smul, RingHom.id_apply] }
  apply L.mkContinuous ‖p‖
  intro x
  have h (t : PeriodOne) : ‖p (x t)‖ ≤ ‖p‖ * ‖x‖ :=
    (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm t) (norm_nonneg _))
  have he := norm_integral_le_of_norm_le_const (μ := haarAddCircle)
    (f := fun t => p (x t)) (C := ‖p‖*‖x‖) (Filter.Eventually.of_forall h)
  simp only [probReal_univ,mul_one] at he
  exact he

theorem loop_trace_faithful (p : A →L[ℂ] ℂ) (r : A → ℝ) (hr : Continuous r)
    (he : ∀ a, p (star a * a) = (r a : ℂ)^2) (hz : ∀ a, r a = 0 ↔ a = 0)
    (x : C(PeriodOne,A)) : loopTrace p (star x * x) = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_,by rintro rfl; simp⟩
  change (∫ t, p (star (x t) * x t) ∂haarAddCircle) = 0 at h
  let f := fun t => (r (x t))^2
  have hc : Continuous f := (hr.comp x.continuous).pow 2
  have hi : Integrable f haarAddCircle :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [he,← Complex.ofReal_pow,integral_complex_ofReal,Complex.ofReal_eq_zero] at h
  have hf := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg (r (x t))) hi).mp h
  have hg := (hc.ae_eq_iff_eq haarAddCircle (continuous_const (y := (0 : ℝ)))).mp hf
  exact ContinuousMap.ext fun t => (hz _).mp (sq_eq_zero_iff.mp (congrFun hg t))

theorem loop_trace_pure (p : A →L[ℂ] ℂ) (a : A) (n : ℤ) :
    loopTrace p (pureLoop (fourier n) a) = if n = 0 then p a else 0 := by
  change (∫ t : PeriodOne, p (fourier n t • a) ∂haarAddCircle) = _
  have hf := congrFun (fourierCoeff_fourier (T := 1) n) 0
  simp only [fourierCoeff,neg_zero,fourier_zero,one_smul] at hf
  simp only [map_smul,smul_eq_mul,integral_mul_const,hf]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn]

end
end ThreeReflections

namespace ThreeReflections
open OMA.S_mo_151774
noncomputable section
open scoped unitInterval
open Path.Homotopic.Quotient

open scoped CStarAlgebra
variable {G : Type} [Group G]

abbrev StarRed (G : Type) [Group G] := ↥(reducedStar G)

def starReg (G : Type) [Group G] : G →* StarRed G := reg

def starTau (G : Type) [Group G] : StarRed G →L[ℂ] ℂ := tau G

def starSize (G : Type) [Group G] : StarRed G → ℝ := traceNorm

theorem star_reg_inv (g : G) : star (starReg G g) = starReg G g⁻¹ :=
  Subtype.ext (shift_star g)

theorem star_reg_span (G : Type) [Group G] : spansDensely (starReg G) :=
  dense_polynomials

theorem star_tau_square (x : StarRed G) :
    starTau G (star x*x) = (starSize G x : ℂ)^2 := trace_square x

theorem star_size_zero (x : StarRed G) : starSize G x = 0 ↔ x = 0 := traceNorm_zero_iff x

theorem star_tau_zero (x : StarRed G) : starTau G (star x*x) = 0 ↔ x = 0 := by
  rw [star_tau_square,sq_eq_zero_iff,Complex.ofReal_eq_zero,star_size_zero]

theorem star_tau_agree (m : G × Multiplicative ℤ) :
    starTau (G × Multiplicative ℤ) (starReg _ m) =
      loopTrace (starTau G) (loopWords (starReg G) m) := by
  classical
  change tau _ (reg m) = loopTrace (starTau G)
    (pureLoop (fourier m.2.toAdd) (starReg G m.1))
  rw [tau_reg,loop_trace_pure]
  change _ = if m.2.toAdd = 0 then tau G (reg m.1) else 0
  rw [tau_reg]
  have h : m = 1 ↔ m.1 = 1 ∧ m.2.toAdd = 0 :=
    ⟨by rintro rfl;exact ⟨rfl,rfl⟩,fun h => Prod.ext h.1 h.2⟩
  split_ifs <;> tauto

set_option maxHeartbeats 800000 in
theorem rank_of_circle (G : Type) [Group G]
    (hd : Dense {f : C(Circle,StarRed G) | IsUnit f}) :
    HasStableRankOne (G × Multiplicative ℤ) := by
  have hr : Continuous (starSize G) := traceNorm_continuous
  exact graph_density (starReg (G × Multiplicative ℤ)) (loopWords (starReg G))
    star_reg_inv (loop_star _ star_reg_inv) (star_reg_span _)
    (loop_span _ (star_reg_span G)) (starTau _) (loopTrace (starTau G))
    star_tau_zero (loop_trace_faithful _ _ hr star_tau_square star_size_zero)
    star_tau_agree (pull_circle_density hd)

universe v

theorem quotient_density : HasStableRankOne (ULift.{v} Base) :=
  rank_ulift (rank_of_circle Reflections tree_circle_density)

end
end ThreeReflections

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_151774.main) :=
  ThreeReflections.reduce_to_quotient ThreeReflections.quotient_density
