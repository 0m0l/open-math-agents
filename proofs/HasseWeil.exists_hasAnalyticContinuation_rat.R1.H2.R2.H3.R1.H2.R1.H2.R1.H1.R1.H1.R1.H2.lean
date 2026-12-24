import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib


/-!
# Elimination of abstract arc groups

A chart at the origin of the Néron model supplies a formal logarithm with
integral derivative and a special-fibre parametrisation. The graph of the
two expansions constructs the additive group of arcs. Stability under
q ↦ qᵖ, the kernel of reduction and the linearity hypotheses follow.
The Hecke condition is used only in the final application of fromParam.
-/

namespace CuspArc
noncomputable section
open PowerSeries
variable {p : ℕ} [Fact p.Prime]
abbrev up (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* ℚ_[p] := algebraMap _ _

/-- An integral parametrisation at the cusp. The derivative is taken with
respect to q, after multiplying by q. The scale can depend on the prime. -/
structure Param {Y : Type} [AddCommGroup Y] (F : Y →+ Y) (p : ℕ) [hp : Fact p.Prime]
    (a : ℕ → ℤ) where
  G : Type
  [group : AddCommGroup G]
  red : G →+ Y
  sigma : G →+ G
  X : G → PowerSeries ℤ_[p]
  origin : ∀ x, constantCoeff (X x) = 0
  sigma_param : ∀ x, X (sigma x) = expand p hp.out.ne_zero (X x)
  frob : ∀ x, red (sigma x) = F (red x)
  kernel : ∀ x, red x = 0 ↔ ∃ b : PowerSeries ℤ_[p], X x = (p : PowerSeries ℤ_[p]) * b
  log : PowerSeries ℚ_[p]
  constant : coeff 0 log = 0
  linear : coeff 1 log = 1
  integral : ∀ n : ℕ, ‖(n : ℚ_[p]) * coeff n log‖ ≤ 1
  lambda : G →+ PowerSeries ℚ_[p]
  law : ∀ x, lambda x = subst (PowerSeries.map (up p) (X x)) log
  arc : G
  d : ℤ
  ne : d ≠ 0
  pull : ∀ n : ℕ, 0 < n → (n : ℚ_[p]) * coeff n (lambda arc) = (d : ℚ_[p]) * a n

instance {Y : Type} [AddCommGroup Y] {F : Y →+ Y} {a : ℕ → ℤ}
    (P : Param F p a) : AddCommGroup P.G := P.group


end
noncomputable section
open PowerSeries
variable {p : ℕ} [hp : Fact p.Prime]

abbrev reduce (p : ℕ) [Fact p.Prime] : PowerSeries ℤ_[p] →+* PowerSeries (ZMod p) :=
  PowerSeries.map PadicInt.toZMod

lemma reduce_zero (x : PowerSeries ℤ_[p]) :
    reduce p x = 0 ↔ ∃ b : PowerSeries ℤ_[p], x = (p : PowerSeries ℤ_[p]) * b := by
  constructor
  · intro h
    have hh (n : ℕ) : (p : ℤ_[p]) ∣ coeff n x := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
        ← PadicInt.ker_toZMod, RingHom.mem_ker, ← coeff_map]
      change coeff n (reduce p x) = 0
      rw [h, map_zero]
    choose a ha using hh
    refine ⟨PowerSeries.mk a, ?_⟩
    ext n
    rw [← map_natCast (C (R := ℤ_[p])), coeff_C_mul, coeff_mk, ha]
  · rintro ⟨b,rfl⟩
    rw [map_mul, map_natCast]
    have h : (p : PowerSeries (ZMod p)) = 0 := by
      rw [← map_natCast (C (R := ZMod p)), ZMod.natCast_self, map_zero]
    rw [h, zero_mul]

/-- The substitution q ↦ qᵖ is Frobenius after reducing the coefficients. -/
lemma reduce_expand (u : PowerSeries ℤ_[p]) :
    reduce p (expand p hp.out.ne_zero u) = (reduce p u)^p := by
  unfold reduce
  rw [map_expand]
  have h : frobenius (ZMod p) p = RingHom.id (ZMod p) := by
    exact RingHom.ext fun x => ZMod.pow_card x
  change MvPowerSeries.expand p hp.out.ne_zero (σ := Unit) _ = _
  rw [← MvPowerSeries.map_frobenius_expand p hp.out.ne_zero, h, MvPowerSeries.map_id]
  rfl

def evalLog (l : PowerSeries ℚ_[p]) (u : PowerSeries ℤ_[p]) :=
  subst (PowerSeries.map (up p) u) l

lemma evalLog_inj (l : PowerSeries ℚ_[p]) (h0 : coeff 0 l = 0) (h1 : coeff 1 l = 1)
    {u v : PowerSeries ℤ_[p]} (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (he : evalLog l u = evalLog l v) : u = v := by
  have unit : IsUnit (coeff 1 l) := h1.symm ▸ isUnit_one
  have c : constantCoeff l = 0 := by rw [← coeff_zero_eq_constantCoeff_apply, h0]
  have undo (x : PowerSeries ℤ_[p]) (hx : constantCoeff x = 0) :
      subst (evalLog l x) (substInvOfIsUnit l unit) = PowerSeries.map (up p) x := by
    have ok : HasSubst (PowerSeries.map (up p) x) :=
      HasSubst.of_constantCoeff_zero' (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hx, map_zero])
    unfold evalLog
    rw [← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' c) ok,
      subst_substInvOfIsUnit_left l c unit, subst_X ok]
  have eq : PowerSeries.map (up p) u = PowerSeries.map (up p) v := by
    rw [← undo u hu, ← undo v hv, he]
  ext n
  apply Subtype.ext
  change up p (coeff n u) = up p (coeff n v)
  rw [← coeff_map, ← coeff_map, eq]

/-- A single chart and its normalised logarithm. The difference clause
is the compatibility of the addition law with logarithm and reduction. -/
structure Chart {Y : Type} [AddCommGroup Y] (F : Y →+ Y) (p : ℕ) [Fact p.Prime] where
  rho : PowerSeries (ZMod p) → Y
  zero : ∀ x, constantCoeff x = 0 → (rho x = 0 ↔ x = 0)
  action : ∀ x, constantCoeff x = 0 → rho (x^p) = F (rho x)
  log : PowerSeries ℚ_[p]
  constant : coeff 0 log = 0
  linear : coeff 1 log = 1
  integral : ∀ n : ℕ, ‖(n : ℚ_[p]) * coeff n log‖ ≤ 1
  diff : ∀ u v : PowerSeries ℤ_[p], constantCoeff u = 0 → constantCoeff v = 0 →
    ∃ w : PowerSeries ℤ_[p], constantCoeff w = 0 ∧
      rho (reduce p w) = rho (reduce p u) - rho (reduce p v) ∧
      evalLog log w = evalLog log u - evalLog log v

namespace Chart
variable {Y : Type} [AddCommGroup Y] {F : Y →+ Y} (C : Chart F p)

def pair (u : PowerSeries ℤ_[p]) : Y × PowerSeries ℚ_[p] :=
  (C.rho (reduce p u), evalLog C.log u)

def S : Set (Y × PowerSeries ℚ_[p]) :=
  {x | ∃ u, constantCoeff u = 0 ∧ x = C.pair u}

lemma sub {x y} (hx : x ∈ C.S) (hy : y ∈ C.S) : x - y ∈ C.S := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  obtain ⟨w,hw,hρ,hL⟩ := C.diff u v hu hv
  exact ⟨w, hw, Prod.ext hρ.symm hL.symm⟩

lemma mem_zero : 0 ∈ C.S := by
  have h : C.pair 0 ∈ C.S := ⟨0, map_zero _, rfl⟩
  simpa only [sub_self] using C.sub h h

lemma neg {x} (hx : x ∈ C.S) : -x ∈ C.S := by
  simpa only [zero_sub] using C.sub C.mem_zero hx

def group : AddSubgroup (Y × PowerSeries ℚ_[p]) where
  carrier := C.S
  zero_mem' := C.mem_zero
  neg_mem' := C.neg
  add_mem' hx hy := by simpa only [sub_neg_eq_add] using C.sub hx (C.neg hy)

def parameter (g : C.group) : PowerSeries ℤ_[p] :=
  (show g.val ∈ C.S from g.property).choose

lemma spec (g : C.group) : constantCoeff (C.parameter g) = 0 ∧ g.val = C.pair (C.parameter g) :=
  (show g.val ∈ C.S from g.property).choose_spec

lemma unique (g : C.group) (u : PowerSeries ℤ_[p]) (hu : constantCoeff u = 0)
    (he : g.val = C.pair u) : C.parameter g = u := by
  apply evalLog_inj C.log C.constant C.linear (C.spec g).1 hu
  exact congrArg Prod.snd ((C.spec g).2.symm.trans he)

lemma pair_expand (u : PowerSeries ℤ_[p]) (hu : constantCoeff u = 0) :
    (F (C.pair u).1, expand p hp.out.ne_zero (C.pair u).2) =
      C.pair (expand p hp.out.ne_zero u) := by
  apply Prod.ext
  · change F (C.rho (reduce p u)) = C.rho (reduce p (expand p hp.out.ne_zero u))
    rw [reduce_expand, C.action]
    rw [reduce, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hu, map_zero]
  · change expand p hp.out.ne_zero (evalLog C.log u) = evalLog C.log (expand p hp.out.ne_zero u)
    unfold evalLog
    rw [map_expand]
    have ok : HasSubst (PowerSeries.map (up p) u) :=
      HasSubst.of_constantCoeff_zero' (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hu, map_zero])
    exact PowerSeries.expand_subst p hp.out.ne_zero ok C.log

def sigma : C.group →+ C.group where
  toFun g := ⟨(F g.val.1, expand p hp.out.ne_zero g.val.2), by
    refine ⟨expand p hp.out.ne_zero (C.parameter g), ?_, ?_⟩
    · rw [constantCoeff_expand, (C.spec g).1]
    · rw [(C.spec g).2]
      exact C.pair_expand _ (C.spec g).1⟩
  map_zero' := Subtype.ext (Prod.ext (map_zero _) (map_zero _))
  map_add' _ _ := Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))

def param (a : ℕ → ℤ) (u : PowerSeries ℤ_[p]) (hu : constantCoeff u = 0)
    (d : ℤ) (hd : d ≠ 0)
    (pull : ∀ n : ℕ, 0 < n → (n : ℚ_[p]) * coeff n (evalLog C.log u) = (d : ℚ_[p]) * a n) :
    Param F p a where
  G := C.group
  red := { toFun := fun g => g.val.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  sigma := C.sigma
  X := C.parameter
  origin g := (C.spec g).1
  sigma_param g := by
    apply C.unique
    · rw [constantCoeff_expand, (C.spec g).1]
    · change (F g.val.1, expand p hp.out.ne_zero g.val.2) = _
      rw [(C.spec g).2]
      exact C.pair_expand _ (C.spec g).1
  frob _ := rfl
  kernel g := by
    change g.val.1 = 0 ↔ _
    rw [(C.spec g).2]
    change C.rho (reduce p (C.parameter g)) = 0 ↔ _
    rw [C.zero, reduce_zero]
    rw [reduce, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, (C.spec g).1, map_zero]
  log := C.log
  constant := C.constant
  linear := C.linear
  integral := C.integral
  lambda := { toFun := fun g => g.val.2, map_zero' := rfl, map_add' := fun _ _ => rfl }
  law g := congrArg Prod.snd (C.spec g).2
  arc := ⟨C.pair u, u, hu, rfl⟩
  d := d
  ne := hd
  pull := pull

end Chart
end
end CuspArc



/-
# A criterion using only the integral invariant differential

This formulation asks for a differential, its integral pullback and
its compatibility with subtraction. No arc logarithm is supplied.
-/

namespace CuspArc
open PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def pull (w x : PowerSeries ℤ_[p]) : PowerSeries ℤ_[p] :=
  subst x w * derivative ℤ_[p] x

def primitive (w : PowerSeries ℤ_[p]) : PowerSeries ℚ_[p] :=
  PowerSeries.mk fun n => match n with
    | 0 => 0
    | m+1 => up p (coeff m w) / ((m : ℚ_[p]) + 1)

@[simp] lemma primitive_zero (w : PowerSeries ℤ_[p]) : coeff 0 (primitive w) = 0 := by
  simp [primitive]

lemma primitive_diff (w : PowerSeries ℤ_[p]) :
    derivative ℚ_[p] (primitive w) = PowerSeries.map (up p) w := by
  ext n
  rw [coeff_derivative, coeff_map, primitive, coeff_mk]
  exact div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)

lemma primitive_integral (w : PowerSeries ℤ_[p]) (n : ℕ) :
    ‖(n : ℚ_[p]) * coeff n (primitive w)‖ ≤ 1 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.cast_succ, mul_comm, ← coeff_derivative, primitive_diff, coeff_map]
    exact (coeff n w).property

lemma primitive_linear (w : PowerSeries ℤ_[p]) (h : constantCoeff w = 1) :
    coeff 1 (primitive w) = 1 := by
  have e := congrArg (coeff 0) (primitive_diff w)
  simpa [coeff_derivative, coeff_map, h, coeff_zero_eq_constantCoeff] using e

lemma diff_map (x : PowerSeries ℤ_[p]) :
    derivative ℚ_[p] (PowerSeries.map (up p) x) =
      PowerSeries.map (up p) (derivative ℤ_[p] x) := by
  ext n
  rw [coeff_derivative, coeff_map, coeff_map, coeff_derivative, map_mul, map_add, map_natCast, map_one]

lemma differential (w x : PowerSeries ℤ_[p]) (hx : constantCoeff x = 0) :
    derivative ℚ_[p] (evalLog (primitive w) x) = PowerSeries.map (up p) (pull w x) := by
  have ok : HasSubst (PowerSeries.map (up p) x) :=
    HasSubst.of_constantCoeff_zero' (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hx, map_zero])
  rw [evalLog, derivative_subst ok, primitive_diff, diff_map, pull, map_mul]
  congr 1
  exact (PowerSeries.map_subst (HasSubst.of_constantCoeff_zero' hx) w).symm

lemma origin_log (w x : PowerSeries ℤ_[p]) (hx : constantCoeff x = 0) :
    constantCoeff (evalLog (primitive w) x) = 0 :=
  constantCoeff_subst_eq_zero (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hx, map_zero] :
    constantCoeff (PowerSeries.map (up p) x) = 0) _ (by rw [← coeff_zero_eq_constantCoeff_apply, primitive_zero])

structure Differential {Y : Type} [AddCommGroup Y] (F : Y →+ Y) (p : ℕ) [Fact p.Prime] where
  rho : PowerSeries (ZMod p) → Y
  zero : ∀ x, constantCoeff x = 0 → (rho x = 0 ↔ x = 0)
  action : ∀ x, constantCoeff x = 0 → rho (x^p) = F (rho x)
  w : PowerSeries ℤ_[p]
  normal : constantCoeff w = 1
  difference : ∀ u v : PowerSeries ℤ_[p], constantCoeff u = 0 → constantCoeff v = 0 →
    ∃ t : PowerSeries ℤ_[p], constantCoeff t = 0 ∧
      rho (reduce p t) = rho (reduce p u) - rho (reduce p v) ∧
      pull w t = pull w u - pull w v

namespace Differential
variable {Y : Type} [AddCommGroup Y] {F : Y →+ Y} (D : Differential F p)

def chart : Chart F p where
  rho := D.rho
  zero := D.zero
  action := D.action
  log := primitive D.w
  constant := primitive_zero _
  linear := primitive_linear _ D.normal
  integral := primitive_integral _
  diff u v hu hv := by
    obtain ⟨t, ht, he, hd⟩ := D.difference u v hu hv
    refine ⟨t, ht, he, derivative.ext ?_ ?_⟩
    · rw [map_sub, differential _ _ ht, differential _ _ hu, differential _ _ hv, hd, map_sub]
    · rw [map_sub, origin_log _ _ ht, origin_log _ _ hu, origin_log _ _ hv, sub_zero]

def parameterise (a : ℕ → ℤ) (u : PowerSeries ℤ_[p]) (hu : constantCoeff u = 0)
    (d : ℤ) (hd : d ≠ 0)
    (e : ∀ n : ℕ, coeff n (pull D.w u) = (d : ℤ_[p]) * a (n+1)) :
    Param F p a := by
  apply D.chart.param a u hu d hd
  intro n hn
  obtain _|n := n
  · omega
  change (↑(n+1 : ℕ) : ℚ_[p]) * coeff (n+1) (evalLog (primitive D.w) u) = _
  rw [Nat.cast_succ, mul_comm, ← coeff_derivative, differential _ _ hu,
    coeff_map, e, map_mul, map_intCast, map_intCast]

end Differential
end
end CuspArc

open CuspArc PowerSeries

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro p N hp a Y grp F input
  obtain ⟨r,w,u,d,hw,hu,hd,hr,act,diff,pullback⟩ := input
  let D : Differential F p :=
    { rho := r
      zero := fun x hx => (act x hx).1
      action := fun x hx => (act x hx).2
      w := w
      normal := hw
      difference := diff }
  let A := D.parameterise a u hu d hd pullback
  refine ⟨A.G, A.group, A.red, A.sigma, A.X, A.log, A.lambda, A.arc, A.d,
    ?_, A.ne, A.constant, A.linear, A.integral, fun x =>
      ⟨A.origin x, A.sigma_param x, A.frob x, A.kernel x, A.law x⟩, A.pull⟩
  intro h
  change r (reduce p u) ≠ 0
  have hzero : constantCoeff (reduce p u) = 0 := by
    rw [reduce, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hu, map_zero]
  exact fun h0 => hr h ((act (reduce p u) hzero).1.mp h0)
