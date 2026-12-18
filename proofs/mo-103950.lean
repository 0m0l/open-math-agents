import OMAStatements.S_mo_103950
/- References:
Allan Yashinski, Linear ODEs in a locally convex vector space, 2012, https://mathoverflow.net/questions/103950
-/

-- Problem: Linear ODEs in a locally convex vector space
-- Upstream: formal-conjectures statements/mo-103950.lean:0 (declaration OMA.S_mo_103950.main)

noncomputable section

namespace Mo103950

open Filter Set Topology
open OMA.S_mo_103950

universe u

abbrev Idx := ℕ × ℕ
abbrev BC (α : Type) [TopologicalSpace α] := BoundedContinuousFunction α ℂ
abbrev Sample := ULift.{u} (ℕ → Idx)
/-- Observe individual entries, full columns, and weighted samples of an array. -/
abbrev Ambient := (Idx → ℂ) × ((ℕ → BC ℕ) × (Sample.{u} → BC ℕ))

def weight (k : ℕ) : ℂ := ((k : ℂ) + 1)⁻¹

lemma weight_norm (k : ℕ) : ‖weight k‖ = ((k : ℝ) + 1)⁻¹ := by
  rw [weight, norm_inv]
  norm_cast

lemma weight_le (k : ℕ) : ‖weight k‖ ≤ 1 := by
  rw [weight_norm]
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- Compatibility of these observations is a closed condition in the product. -/
def Obs : Submodule ℂ Ambient.{u} where
  carrier := {x | (∀ m n : ℕ, m < n → x.1 (m, n) = 0) ∧
    (∀ m n : ℕ, x.2.1 n m = x.1 (m, n)) ∧
    ∀ (f : Sample.{u}) k, x.2.2 f k = weight k * x.1 (f.down k)}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx₀, hx₁, hx₂⟩ ⟨hy₀, hy₁, hy₂⟩
    exact ⟨fun m n h => by change x.1 (m,n) + y.1 (m,n) = 0; rw [hx₀ m n h, hy₀ m n h, add_zero],
      fun m n => by change x.2.1 n m + y.2.1 n m = x.1 (m,n) + y.1 (m,n); rw [hx₁, hy₁],
      fun f k => by
        change x.2.2 f k + y.2.2 f k = weight k * (x.1 (f.down k) + y.1 (f.down k))
        rw [hx₂, hy₂, mul_add]⟩
  smul_mem' := by
    rintro a x ⟨hx₀, hx₁, hx₂⟩
    exact ⟨fun m n h => by change a * x.1 (m,n) = 0; rw [hx₀ m n h, mul_zero],
      fun m n => by change a * x.2.1 n m = a * x.1 (m,n); rw [hx₁],
      fun f k => by
        change a * x.2.2 f k = weight k * (a * x.1 (f.down k))
        rw [hx₂, mul_left_comm]⟩

abbrev X := Obs.{u}

def coord (x : X.{u}) (p : Idx) : ℂ := x.val.1 p

lemma coord_ext {x y : X.{u}} (h : ∀ p, coord x p = coord y p) : x = y := by
  apply Subtype.ext
  apply Prod.ext
  · exact funext h
  apply Prod.ext
  · funext n
    apply BoundedContinuousFunction.ext
    intro m
    rw [x.property.2.1, y.property.2.1]
    exact h (m,n)
  · funext f
    apply BoundedContinuousFunction.ext
    intro k
    rw [x.property.2.2, y.property.2.2]
    exact congrArg (weight k * ·) (h (f.down k))

lemma obsClosed : IsClosed (Obs : Set Ambient.{u}) := by
  let c (p : Idx) : Ambient.{u} → ℂ := fun x => x.1 p
  have hc p : Continuous (c p) := (continuous_apply p).comp continuous_fst
  have hcol (m n : ℕ) : Continuous (fun x : Ambient.{u} => x.2.1 n m) :=
    (BoundedContinuousFunction.evalCLM ℂ m).continuous.comp
      ((continuous_apply n).comp (continuous_fst.comp continuous_snd))
  have hsamp (f : Sample.{u}) (k : ℕ) : Continuous (fun x : Ambient.{u} => x.2.2 f k) :=
    (BoundedContinuousFunction.evalCLM ℂ k).continuous.comp
      ((continuous_apply f).comp (continuous_snd.comp continuous_snd))
  convert (isClosed_iInter (fun p : {p : Idx // p.1 < p.2} =>
      isClosed_eq (hc p.val) continuous_const)).inter
    ((isClosed_iInter (fun m : ℕ => isClosed_iInter (fun n : ℕ =>
      isClosed_eq (hcol m n) (hc (m,n))))).inter
    (isClosed_iInter (fun f : Sample.{u} => isClosed_iInter (fun k : ℕ =>
      isClosed_eq (hsamp f k) (continuous_const.mul (hc (f.down k))))))) using 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  constructor
  · rintro ⟨h₀, h₁, h₂⟩
    exact ⟨fun p => h₀ p.val.1 p.val.2 p.property, h₁, h₂⟩
  · rintro ⟨h₀, h₁, h₂⟩
    exact ⟨fun m n h => h₀ ⟨(m,n), h⟩, h₁, h₂⟩

instance : IsUniformAddGroup X.{u} :=
  IsUniformInducing.isUniformAddGroup Obs.{u}.subtype ⟨rfl⟩

instance : ContinuousSMul ℝ X.{u} :=
  inferInstanceAs (ContinuousSMul ℝ (Obs.{u}.restrictScalars ℝ))

instance : CompleteSpace X.{u} := by
  let : IsClosed (Obs : Set Ambient.{u}) := obsClosed
  exact IsClosed.completeSpace_coe

instance : LocallyConvexSpace ℝ X.{u} :=
  inferInstanceAs (LocallyConvexSpace ℝ (Obs.{u}.restrictScalars ℝ))

def ofBound {α : Type} [TopologicalSpace α] [DiscreteTopology α]
    (f : α → ℂ) (C : ℝ) (h : ∀ i, ‖f i‖ ≤ C) : BC α :=
  BoundedContinuousFunction.mkOfBound ⟨f, continuous_of_discreteTopology⟩ (C + C) fun i j =>
    (dist_le_norm_add_norm _ _).trans (add_le_add (h i) (h j))

def FiniteRows : Submodule ℂ (BC Idx) where
  carrier := {x | ∀ m n : ℕ, m < n → x (m,n) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy m n h
    change x (m,n) + y (m,n) = 0
    rw [hx m n h, hy m n h, add_zero]
  smul_mem' := by
    intro a x hx m n h
    change a * x (m,n) = 0
    rw [hx m n h, mul_zero]

abbrev B := FiniteRows

instance : CompleteSpace B := by
  let : IsClosed (FiniteRows : Set (BC Idx)) := by
    have hc (p : Idx) : Continuous (fun f : BC Idx => f p) :=
      (BoundedContinuousFunction.evalCLM ℂ p).continuous
    convert isClosed_iInter (fun p : {p : Idx // p.1 < p.2} =>
      isClosed_eq (hc p.val) continuous_const) using 1
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    change (∀ (m n : ℕ), m < n → _) ↔ ∀ p : {p : Idx // p.1 < p.2}, _
    exact ⟨fun h p => h p.val.1 p.val.2 p.property, fun h m n hmn => h ⟨(m,n), hmn⟩⟩
  exact IsClosed.completeSpace_coe

def coordB (x : B) (p : Idx) : ℂ := x.val p

lemma coordB_norm (x : B) (p : Idx) : ‖coordB x p‖ ≤ ‖x‖ :=
  BoundedContinuousFunction.norm_coe_le_norm x.val p

lemma weighted_norm (x : B) (f : ℕ → Idx) (k : ℕ) : ‖weight k * coordB x (f k)‖ ≤ ‖x‖ := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (weight_le k) (norm_nonneg _)).trans
    (by rw [one_mul]; exact coordB_norm x (f k))

def columnLin (n : ℕ) : B →ₗ[ℂ] BC ℕ where
  toFun x := ofBound (fun m => coordB x (m,n)) ‖x‖ (fun m => coordB_norm x (m,n))
  map_add' _ _ := BoundedContinuousFunction.ext (fun _ => rfl)
  map_smul' _ _ := BoundedContinuousFunction.ext (fun _ => rfl)

def sampleLin (f : ℕ → Idx) : B →ₗ[ℂ] BC ℕ where
  toFun x := ofBound (fun k => weight k * coordB x (f k)) ‖x‖ (weighted_norm x f)
  map_add' x y := BoundedContinuousFunction.ext (fun k => by
    change weight k * (coordB x (f k) + coordB y (f k)) =
      weight k * coordB x (f k) + weight k * coordB y (f k)
    rw [mul_add])
  map_smul' a x := BoundedContinuousFunction.ext (fun k => by
    change weight k * (a * coordB x (f k)) = a * (weight k * coordB x (f k))
    rw [mul_left_comm])

lemma column_cont (n : ℕ) : Continuous (columnLin n) := by
  apply (LinearMap.mkContinuous (columnLin n) 1 _).continuous
  intro x
  rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg _)]
  exact fun m => coordB_norm x (m,n)

lemma sample_cont (f : ℕ → Idx) : Continuous (sampleLin f) := by
  apply (LinearMap.mkContinuous (sampleLin f) 1 _).continuous
  intro x
  rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg _)]
  exact weighted_norm x f

def incl : B →L[ℂ] X.{u} where
  toFun x := ⟨⟨coordB x, (fun n => columnLin n x), (fun f => sampleLin f.down x)⟩,
    x.property, fun _ _ => rfl, fun _ _ => rfl⟩
  map_add' _ _ := coord_ext (fun _ => rfl)
  map_smul' _ _ := coord_ext (fun _ => rfl)
  cont := by
    apply Continuous.subtype_mk
    exact (continuous_pi (fun p => ((BoundedContinuousFunction.evalCLM ℂ p).continuous.comp
      continuous_subtype_val))).prodMk
      ((continuous_pi column_cont).prodMk (continuous_pi fun f => sample_cont f.down))

def coordLin (p : Idx) : X.{u} →L[ℂ] ℂ where
  toFun x := coord x p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply p).comp (continuous_fst.comp continuous_subtype_val)

/-- An unbounded array would give a sample growing faster than its weights decay. -/
lemma coord_bounded (x : X.{u}) : ∃ C : ℝ, ∀ p, ‖coord x p‖ ≤ C := by
  by_contra! h
  choose f hf using fun k : ℕ => h (((k : ℝ) + 1)^2)
  let C := ‖x.val.2.2 (ULift.up f)‖
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have hb : ‖x.val.2.2 (ULift.up f) k‖ ≤ C := BoundedContinuousFunction.norm_coe_le_norm _ _
  rw [x.property.2.2, norm_mul, weight_norm, ← div_eq_inv_mul,
    div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)] at hb
  have hprod := mul_le_mul_of_nonneg_right hk.le (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
  change ‖coord x (f k)‖ ≤ _ at hb
  linarith [hf k, mul_self_nonneg (k : ℝ)]

def liftB (x : X.{u}) : B :=
  ⟨ofBound (coord x) (coord_bounded x).choose (coord_bounded x).choose_spec, x.property.1⟩

lemma incl_liftB (x : X.{u}) : incl (liftB x) = x := coord_ext (fun _ => rfl)

def next (p : Idx) : Idx := (p.1, p.2 + 1)

def shift : X.{u} →L[ℂ] X.{u} where
  toFun x := ⟨⟨coord x ∘ next, (fun n => x.val.2.1 (n + 1)), (fun f => x.val.2.2 (ULift.up (next ∘ f.down)))⟩,
    fun m n h => x.property.1 m (n+1) (by omega),
    fun m n => x.property.2.1 m (n+1), fun f k => x.property.2.2 (ULift.up (next ∘ f.down)) k⟩
  map_add' _ _ := coord_ext (fun _ => rfl)
  map_smul' _ _ := coord_ext (fun _ => rfl)
  cont := by
    apply Continuous.subtype_mk
    exact (continuous_pi fun p => (coordLin (next p)).continuous).prodMk
      ((continuous_pi fun n => (continuous_apply (n+1)).comp
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
      (continuous_pi fun f => (continuous_apply (ULift.up (next ∘ f.down))).comp
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))

def shiftLinB : B →ₗ[ℂ] B where
  toFun x := ⟨ofBound (coordB x ∘ next) ‖x‖ (fun p => coordB_norm x (next p)),
    fun m n h => x.property m (n+1) (by omega)⟩
  map_add' _ _ := Subtype.ext (BoundedContinuousFunction.ext (fun _ => rfl))
  map_smul' _ _ := Subtype.ext (BoundedContinuousFunction.ext (fun _ => rfl))

def shiftB : B →L[ℂ] B := shiftLinB.mkContinuous 1 (by
  intro x
  change ‖(shiftLinB x).val‖ ≤ 1 * ‖x‖
  rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg _)]
  exact fun p => coordB_norm x (next p))

@[simp] lemma shift_comm (x : B) : incl.{u} (shiftB x) = shift (incl x) :=
  coord_ext (fun _ => rfl)

lemma rsmul_csmul {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Module ℂ Y]
    [IsScalarTower ℝ ℂ Y] (r : ℝ) (a : ℂ) (x : Y) :
    r • (a • x) = a • (r • x) := by
  rw [← smul_assoc, ← one_smul ℂ x, ← smul_assoc r (1 : ℂ) x, ← smul_assoc]
  simp only [Complex.real_smul, mul_one, smul_eq_mul]
  rw [mul_comm, mul_smul]

section Calculus

variable {Y Z : Type*} [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
  [AddCommGroup Z] [TopologicalSpace Z] [Module ℝ Z]

lemma hd_map (L : Y →L[ℝ] Z) {f : ℝ → Y} {v : Y} {t : ℝ}
    (h : HasCurveDerivative f v t) : HasCurveDerivative (L ∘ f) (L v) t := by
  unfold HasCurveDerivative at *
  have ht : Tendsto (fun h => L (h⁻¹ • (f (t+h) - f t))) (𝓝[≠] 0) (𝓝 (L v)) :=
    (L.continuous.tendsto v).comp h
  simpa only [Function.comp_apply, map_smul, map_sub] using ht

variable [Module ℂ Y] [IsScalarTower ℝ ℂ Y] [ContinuousSMul ℂ Y]

lemma hd_scale (a : ℂ) {f : ℝ → Y} {v : Y} {t : ℝ}
    (hf : HasCurveDerivative f v t) :
    HasCurveDerivative (fun s => a • f s) (a • v) t := by
  unfold HasCurveDerivative at *
  simpa only [← smul_sub a, rsmul_csmul] using hf.const_smul a

variable [IsTopologicalAddGroup Y]

lemma hd_add {f g : ℝ → Y} {v w : Y} {t : ℝ}
    (hf : HasCurveDerivative f v t) (hg : HasCurveDerivative g w t) :
    HasCurveDerivative (fun s => f s + g s) (v + w) t := by
  unfold HasCurveDerivative at *
  convert hf.add hg using 1
  ext h
  rw [← smul_add, add_sub_add_comm]

lemma hd_sub {f g : ℝ → Y} {v w : Y} {t : ℝ}
    (hf : HasCurveDerivative f v t) (hg : HasCurveDerivative g w t) :
    HasCurveDerivative (fun s => f s - g s) (v - w) t := by
  unfold HasCurveDerivative at *
  convert hf.sub hg using 1
  ext h
  rw [← smul_sub, sub_sub_sub_comm]

lemma hd_smul {a : ℝ → ℂ} {a' : ℂ} {f : ℝ → Y} {v : Y} {t : ℝ}
    (ha : HasCurveDerivative a a' t) (hf : HasCurveDerivative f v t)
    (hc : Continuous f) : HasCurveDerivative (fun s => a s • f s) (a' • f t + a t • v) t := by
  have ht : Tendsto (fun h : ℝ => f (t+h)) (𝓝[≠] 0) (𝓝 (f t)) := by
    have hh : Continuous (fun h : ℝ => f (t+h)) := hc.comp (by fun_prop)
    have h : Tendsto (fun h : ℝ => f (t+h)) (𝓝 0) (𝓝 (f t)) := by
      simpa only [ContinuousAt, add_zero] using hh.continuousAt (x := (0 : ℝ))
    exact h.mono_left nhdsWithin_le_nhds
  unfold HasCurveDerivative at *
  convert (ha.smul ht).add (hf.const_smul (a t)) using 1
  ext h
  have e : a (t+h) • f (t+h) - a t • f t =
      (a (t+h) - a t) • f (t+h) + a t • (f (t+h) - f t) := by
    rw [sub_smul, smul_sub]
    abel
  rw [e, smul_add, ← smul_assoc, rsmul_csmul h⁻¹ (a t)]

end Calculus

abbrev U : Set ℝ := Set.univ

section Smooth

variable {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]

def asTime (s : ℝ) : U := ⟨s, Set.mem_univ _⟩

lemma continuous_asTime : Continuous asTime :=
  continuous_id.subtype_mk _

lemma jet_cont (m : Curves U Y) (n : ℕ) : Continuous (jet U n m.val) :=
  (m.property.2 n).1.comp continuous_asTime

lemma continuous_curve (m : Curves U Y) : Continuous m.val :=
  jet_cont m 0

lemma eval_curve_cont (t : ℝ) : Continuous (fun m : Curves U Y => m.val t) := by
  have h : Continuous (jetMap U (X := Y)) := continuous_induced_dom
  exact (continuous_eval_const (asTime t)).comp ((continuous_apply 0).comp h)

variable [T2Space Y]

lemma hd_value {f : ℝ → Y} {v : Y} {t : ℝ}
    (h : HasCurveDerivative f v t) : curveDerivative U f t = v := by
  classical
  unfold curveDerivative
  rw [if_pos (Set.mem_univ t), dif_pos ⟨v, h⟩]
  exact tendsto_nhds_unique (Exists.choose_spec (⟨v, h⟩ : ∃ w, HasCurveDerivative f w t)) h

lemma hd_curve (m : Curves U Y) (n : ℕ) (t : ℝ) :
    HasCurveDerivative (jet U n m.val) (jet U (n+1) m.val t) t := by
  obtain ⟨v, hv⟩ := (m.property.2 n).2 t (Set.mem_univ t)
  have e : jet U (n+1) m.val t = v := by
    unfold jet
    rw [Function.iterate_succ_apply']
    exact hd_value hv
  rwa [e]

lemma explicit_jet (F : ℕ → ℝ → Y)
    (hd : ∀ n t, HasCurveDerivative (F n) (F (n+1) t) t) (n : ℕ) :
    jet U n (F 0) = F n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (curveDerivative U)^[n.succ] (F 0) = F n.succ
    rw [Function.iterate_succ_apply', show (curveDerivative U)^[n] (F 0) = F n from ih]
    exact funext (fun t => hd_value (hd n t))

def fromJets (F : ℕ → ℝ → Y)
    (hc : ∀ n, Continuous (F n))
    (hd : ∀ n t, HasCurveDerivative (F n) (F (n+1) t) t) : Curves U Y := by
  refine ⟨F 0, fun t ht => (ht (Set.mem_univ t)).elim, fun n => ?_⟩
  rw [explicit_jet F hd n]
  exact ⟨(hc n).comp continuous_subtype_val, fun t _ => ⟨F (n+1) t, hd n t⟩⟩

end Smooth

def A (m : Curves U X.{u}) : Curves U X.{u} :=
  fromJets (fun n t => jet U (n+1) m.val t - shift (jet U n m.val t))
    (fun n => (jet_cont m (n+1)).sub (shift.continuous.comp (jet_cont m n)))
    (fun n t => hd_sub (hd_curve m (n+1) t) (hd_map (shift.restrictScalars ℝ) (hd_curve m n t)))

lemma A_val (m : Curves U X.{u}) (t : ℝ) :
    (A m).val t = curveDerivative U m.val t - shift (m.val t) := rfl

lemma continuous_A : Continuous A.{u} := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro n
  let post : C(U, X.{u}) → C(U, X.{u}) := (⟨shift, shift.continuous⟩ : C(X.{u}, X.{u})).comp
  have hpost : Continuous post := ContinuousMap.continuous_postcomp _
  have h : Continuous (jetMap U (X := X.{u})) := continuous_induced_dom
  have hsub := ((continuous_apply (n+1)).comp h).sub
    (hpost.comp ((continuous_apply n).comp h))
  have e : (fun m : Curves U X.{u} => jetMap U (A m) n) =
      fun m => jetMap U m (n+1) - post (jetMap U m n) := by
    funext m
    apply ContinuousMap.ext
    intro t
    change jet U n (A m).val t = jet U (n+1) m.val t - shift (jet U n m.val t)
    exact congrFun (explicit_jet (Y := X.{u})
      (fun n t => jet U (n+1) m.val t - shift (jet U n m.val t))
      (fun n t => hd_sub (hd_curve m (n+1) t) (hd_map (shift.restrictScalars ℝ) (hd_curve m n t))) n) t
  change Continuous (fun m => jetMap U (A m) n)
  rw [e]
  exact hsub

lemma isConnection_A : IsConnection U A.{u} := by
  refine ⟨continuous_A, ?_, ?_⟩
  · intro a b m n p hp t _
    have e : p.val = fun s => a • m.val s + b • n.val s :=
      funext (fun s => hp s (Set.mem_univ s))
    have hv := hd_add (hd_scale a (hd_curve m 0 t)) (hd_scale b (hd_curve n 0 t))
    have hd : curveDerivative U p.val t =
        a • curveDerivative U m.val t + b • curveDerivative U n.val t :=
      hd_value (e ▸ hv)
    rw [A_val, A_val, A_val, hd, hp t (Set.mem_univ t)]
    simp only [map_add, map_smul, smul_sub]
    abel
  · intro f m p hp t _
    have e : p.val = fun s => f.val s • m.val s :=
      funext (fun s => hp s (Set.mem_univ s))
    have hv := hd_smul (hd_curve f 0 t) (hd_curve m 0 t) (continuous_curve m)
    have hd : curveDerivative U p.val t =
        curveDerivative U f.val t • m.val t + f.val t • curveDerivative U m.val t :=
      hd_value (e ▸ hv)
    rw [A_val, A_val, hd, hp t (Set.mem_univ t)]
    simp only [map_smul, smul_sub]
    abel


section OperatorExponential

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def operatorFlow (T : E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  NormedSpace.exp (t • T)

lemma operatorFlow_deriv [CompleteSpace E] (T : E →L[ℝ] E) (t s : ℝ) (x : E) :
    HasDerivAt (fun u => operatorFlow T (u-t) x) (operatorFlow T (s-t) (T x)) s := by
  let ev := ContinuousLinearMap.apply ℝ E x
  have h := (hasDerivAt_exp_smul_const T (s-t)).comp_sub_const s t
  exact ev.hasFDerivAt.comp_hasDerivAt s h

lemma operatorFlow_curve_deriv [CompleteSpace E] (T : E →L[ℝ] E) (t s : ℝ) (x : E) :
    HasCurveDerivative (fun u => operatorFlow T (u-t) x) (operatorFlow T (s-t) (T x)) s :=
  hasDerivAt_iff_tendsto_slope_zero.mp (operatorFlow_deriv T t s x)

lemma operatorFlow_comm (T : E →L[ℝ] E) (s : ℝ) (x : E) :
    operatorFlow T s (T x) = T (operatorFlow T s x) :=
  congrArg (fun f : E →L[ℝ] E => f x) ((Commute.refl T).smul_left s).exp_left.eq

lemma operatorFlow_zero (T : E →L[ℝ] E) (x : E) : operatorFlow T 0 x = x := by
  rw [operatorFlow, zero_smul, NormedSpace.exp_zero]
  rfl

lemma operatorFlow_one [CompleteSpace E] (T : E →L[ℝ] E) (ev : (E →L[ℝ] E) →L[ℝ] ℂ) :
    ev (operatorFlow T 1) = ∑' k : ℕ, ev ((k.factorial : ℝ)⁻¹ • T ^ k) := by
  have hs : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • T ^ k) := by
    simpa only [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℝ) T
  rw [operatorFlow, one_smul, congrFun (NormedSpace.exp_eq_tsum ℝ) T, ev.map_tsum hs]

end OperatorExponential

abbrev shiftR : B →L[ℝ] B := shiftB.restrictScalars ℝ

abbrev flow := operatorFlow shiftR

def solJets (t : ℝ) (x : B) (n : ℕ) (s : ℝ) : X.{u} :=
  incl (flow (s-t) ((shiftR ^ n) x))

lemma solJets_deriv (t : ℝ) (x : B) (n : ℕ) (s : ℝ) :
    HasCurveDerivative (solJets.{u} t x n) (solJets t x (n+1) s) s := by
  have h := operatorFlow_curve_deriv shiftR t s ((shiftR ^ n) x)
  have h' := hd_map (incl.{u}.restrictScalars ℝ) h
  unfold solJets
  rw [pow_succ', mul_apply_eq_comp]
  exact h'

def sol (t : ℝ) (x : B) : Curves U X.{u} :=
  fromJets (solJets t x)
    (fun n => incl.continuous.comp (continuous_iff_continuousAt.mpr
      (fun s => (operatorFlow_deriv shiftR t s ((shiftR ^ n) x)).continuousAt)))
    (solJets_deriv t x)

lemma sol_val (t : ℝ) (x : B) (s : ℝ) :
    (sol.{u} t x).val s = incl (flow (s-t) x) := by
  change incl (flow (s-t) ((shiftR ^ 0) x)) = _
  rw [pow_zero]
  rfl

lemma horizontal_sol (t : ℝ) (x : B) : Horizontal U A (sol.{u} t x) := by
  intro s _
  have hd := hd_value (solJets_deriv.{u} t x 0 s)
  change curveDerivative U (sol t x).val s = solJets t x 1 s at hd
  rw [A_val, hd, sol_val, solJets, pow_one, operatorFlow_comm]
  exact sub_eq_zero.mpr (shift_comm _)

lemma sol_at (t : ℝ) (x : B) : (sol.{u} t x).val t = incl x := by
  rw [sol_val, sub_self, operatorFlow_zero]

lemma horiz_deriv (m : Curves U X.{u}) (hm : Horizontal U A m) (p : Idx) (t : ℝ) :
    HasDerivAt (fun s => coord (m.val s) p) (coord (m.val t) (next p)) t := by
  have hz := hm t (Set.mem_univ t)
  rw [A_val, sub_eq_zero] at hz
  have hd := hd_curve m 0 t
  change HasCurveDerivative m.val (curveDerivative U m.val t) t at hd
  rw [hz] at hd
  exact hasDerivAt_iff_tendsto_slope_zero.mpr (hd_map ((coordLin p).restrictScalars ℝ) hd)

lemma horizontal_unique (f g : Curves U X.{u}) (hf : Horizontal U A f) (hg : Horizontal U A g)
    (t : ℝ) (he : f.val t = g.val t) : f = g := by
  have zeros (x : X.{u}) (m n : ℕ) (h : m < n) : coord x (m,n) = 0 := x.property.1 m n h
  have hrow (m d n : ℕ) (hr : n + d = m+1) (s : ℝ) :
      coord (f.val s) (m,n) = coord (g.val s) (m,n) := by
    induction d generalizing n s with
    | zero => rw [zeros _ m n (by omega), zeros _ m n (by omega)]
    | succ d ih =>
      have hd (v : ℝ) :
          HasDerivAt (fun u => coord (f.val u) (m,n) - coord (g.val u) (m,n)) 0 v := by
        have h := (horiz_deriv f hf (m,n) v).sub (horiz_deriv g hg (m,n) v)
        change HasDerivAt _ (coord (f.val v) (m,n+1) - coord (g.val v) (m,n+1)) v at h
        rwa [ih (n+1) (by omega) v, sub_self] at h
      have h := is_const_of_deriv_eq_zero (fun v => (hd v).differentiableAt)
        (fun v => (hd v).deriv) s t
      exact sub_eq_zero.mp (h.trans (by rw [he, sub_self]))
  apply Subtype.ext
  funext s
  apply coord_ext
  rintro ⟨m,n⟩
  by_cases h : m < n
  · rw [zeros _ _ _ h, zeros _ _ _ h]
  · exact hrow m (m+1-n) n (by omega) s

lemma integrable_A : IsIntegrable U A.{u} := by
  intro t _ x
  refine ⟨sol t (liftB x), ⟨horizontal_sol _ _, (sol_at _ _).trans (incl_liftB x)⟩, ?_⟩
  intro m hm
  exact horizontal_unique m _ hm.1 (horizontal_sol _ _) (t := t)
    (hm.2.trans ((sol_at _ _).trans (incl_liftB x)).symm)

def spikeB (N m : ℕ) : B := by
  let f (p : Idx) : ℂ := if p = (m+N,N) then (N.factorial : ℂ) else 0
  refine ⟨ofBound f N.factorial (fun p => ?_), fun i j h => ?_⟩
  · dsimp only [f]
    split_ifs <;> simp
  · change f (i,j) = 0
    dsimp only [f]
    split_ifs with e
    · have h₁ := congrArg Prod.fst e
      have h₂ := congrArg Prod.snd e
      change i = m+N at h₁
      change j = N at h₂
      omega
    · rfl

lemma spikeB_apply (N m : ℕ) (p : Idx) :
    coordB (spikeB N m) p = if p = (m+N,N) then (N.factorial : ℂ) else 0 := rfl

def col (n : ℕ) (x : X.{u}) : BC ℕ := x.val.2.1 n

lemma col_cont (n : ℕ) : Continuous (col n) :=
  (continuous_apply n).comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))

lemma sample_spike (N : ℕ) (f : ℕ → Idx) :
    Tendsto (fun m => sampleLin f (spikeB N m)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt ((N.factorial : ℝ) / ε)
  let M := (Finset.range K).sup (fun k => (f k).1)
  filter_upwards [eventually_gt_atTop M] with m hm
  rw [dist_zero_right]
  have hbound : ‖sampleLin f (spikeB N m)‖ ≤ (N.factorial : ℝ) / ((K:ℝ)+1) := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro k
    change ‖weight k * coordB (spikeB N m) (f k)‖ ≤ _
    rw [spikeB_apply]
    split_ifs with hk
    · have e : (f k).1 = m+N := congrArg Prod.fst hk
      have hle : K ≤ k := by
        by_contra! hn
        have hb : (f k).1 ≤ M := Finset.le_sup
          (f := fun k => (f k).1) (Finset.mem_range.mpr hn)
        omega
      rw [norm_mul, weight_norm, Complex.norm_natCast, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hle)
    · rw [mul_zero, norm_zero]
      positivity
  refine hbound.trans_lt ((div_lt_iff₀ (by positivity)).mpr ?_)
  have h := (div_lt_iff₀ hε).mp hK
  nlinarith

/-- Let the column tend to infinity, with the row cutoff allowed to depend on the column. -/
def twoLimits : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry (atTop : Filter ℕ)

lemma coord_spike_tendsto (i : Idx) :
    Tendsto (fun p : ℕ × ℕ => coordB (spikeB p.1 p.2) i) twoLimits (𝓝 0) := by
  apply Tendsto.curry (f := fun N m => coordB (spikeB N m) i)
  apply Eventually.of_forall
  intro N
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i.1] with m hm
  rw [spikeB_apply, if_neg]
  intro e
  have e' : i.1 = m+N := congrArg Prod.fst e
  omega

lemma column_spike_tendsto (n : ℕ) :
    Tendsto (fun p : ℕ × ℕ => columnLin n (spikeB p.1 p.2)) twoLimits (𝓝 0) := by
  apply Tendsto.curry (f := fun N m => columnLin n (spikeB N m))
  filter_upwards [eventually_gt_atTop n] with N hN
  suffices hzero : ∀ m, columnLin n (spikeB N m) = 0 by
    simpa only [hzero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : BC ℕ)) atTop (𝓝 0))
  intro m
  apply BoundedContinuousFunction.ext
  intro i
  change coordB (spikeB N m) (i,n) = 0
  rw [spikeB_apply, if_neg]
  intro e
  have e' : n = N := congrArg Prod.snd e
  omega

lemma spike_tendsto :
    Tendsto (fun p : ℕ × ℕ => incl.{u} (spikeB p.1 p.2)) twoLimits (𝓝 0) := by
  have hs (f : Sample.{u}) :
      Tendsto (fun p : ℕ × ℕ => sampleLin f.down (spikeB p.1 p.2)) twoLimits (𝓝 0) :=
    Tendsto.curry (f := fun N m => sampleLin f.down (spikeB N m))
      (Eventually.of_forall fun N => sample_spike N f.down)
  apply tendsto_subtype_rng.mpr
  exact (tendsto_pi_nhds.mpr coord_spike_tendsto).prodMk_nhds
    ((tendsto_pi_nhds.mpr column_spike_tendsto).prodMk_nhds (tendsto_pi_nhds.mpr hs))

lemma shiftPow (x : B) (m n k : ℕ) :
    coordB ((shiftR ^ k) x) (m,n) = coordB x (m,n+k) := by
  induction k generalizing n with
  | zero => rw [pow_zero, Nat.add_zero]; rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change coordB ((shiftR ^ k) x) (m,n+1) = _
    rw [ih, show n+1+k = n+(k+1) by omega]

def evalB (p : Idx) : B →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x => coordB x p, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    1 (fun x => by rw [one_mul]; exact coordB_norm x p)

/-- At time one the factorial spike contributes exactly one to column zero. -/
lemma flow_spike (N m : ℕ) :
    coordB (flow 1 (spikeB N m)) (m+N,0) = 1 := by
  let ev := ((evalB (m+N,0)).restrictScalars ℝ).comp (ContinuousLinearMap.apply ℝ B (spikeB N m))
  change ev (flow 1) = 1
  rw [operatorFlow_one, tsum_eq_single N]
  · rw [map_smul]
    change (N.factorial : ℝ)⁻¹ • coordB ((shiftR^N) (spikeB N m)) (m+N,0) = 1
    rw [shiftPow, Nat.zero_add, spikeB_apply, if_pos rfl, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  · intro k hk
    rw [map_smul]
    change (k.factorial : ℝ)⁻¹ • coordB ((shiftR^k) (spikeB N m)) (m+N,0) = 0
    rw [shiftPow, Nat.zero_add, spikeB_apply, if_neg, smul_zero]
    exact fun e => hk (congrArg Prod.snd e)

lemma no_solution_operator : ¬ ∃ ι, IsSolutionOperator U A.{u} 0 ι := by
  rintro ⟨ι, hι⟩
  have agree (x : B) : ι (incl x) = sol 0 x :=
    horizontal_unique _ _ (hι.2.1 (incl x)).1 (horizontal_sol 0 x) 0
      ((hι.2.1 (incl x)).2.trans (sol_at 0 x).symm)
  have hz : ι 0 = sol 0 (0 : B) := by simpa only [map_zero] using agree (0 : B)
  have hcont := (col_cont 0).comp ((eval_curve_cont (Y := X.{u}) 1).comp hι.1)
  have ht := (hcont.tendsto 0).comp spike_tendsto
  have he : col 0 ((ι 0).val 1) = 0 := by rw [hz, sol_val, map_zero, map_zero]; rfl
  change Tendsto (fun p : ℕ × ℕ => col 0 ((ι (incl (spikeB p.1 p.2))).val 1))
    twoLimits (𝓝 (col 0 ((ι 0).val 1))) at ht
  rw [he, Metric.tendsto_nhds] at ht
  have hsmall := ht 1 zero_lt_one
  have hfalse : ∀ᶠ p : ℕ × ℕ in twoLimits, False := by
    filter_upwards [hsmall] with p hp
    rw [dist_zero_right, agree, sol_val, sub_zero] at hp
    have h := BoundedContinuousFunction.norm_coe_le_norm
      (col 0 (incl.{u} (flow 1 (spikeB p.1 p.2)))) (p.2+p.1)
    change ‖coordB (flow 1 (spikeB p.1 p.2)) (p.2+p.1,0)‖ ≤ _ at h
    rw [flow_spike, norm_one] at h
    exact (not_lt_of_ge h) hp
  have hfalse' := eventually_curry_iff.mp hfalse
  obtain ⟨N, hN⟩ := hfalse'.exists
  obtain ⟨_, he⟩ := hN.exists
  exact he

end Mo103950

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103950.main) := by
  intro h
  open Mo103950 in
    exact no_solution_operator
      ((h (↥X) U isOpen_univ Set.ordConnected_univ A isConnection_A).1 integrable_A |>.2 0
        (Set.mem_univ 0))

end
