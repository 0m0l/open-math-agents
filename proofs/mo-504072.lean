import OMAStatements.S_mo_504072
import Mathlib.NumberTheory.Padics.ProperSpace

/-
Crux. For each q in {-1, 3}, let G_q be the semidirect product
Z_2 ⋊ Z_2 with the second factor's generator t acting on the first by q.
Write s for the first factor's generator. For every n : ℕ, put R = Z/2^n.
For all homogeneous invariant degree-one R-valued cocycles x and y on
G_q, write (v₁,v₂) and (w₁,w₂) for their degree-one coordinates. These are
the values at the identity of the differences of a degree-zero primitive
under diagonal translation by s⁻¹ and t, respectively. For every
homogeneous invariant degree-two cocycle z with z = x ∪ y, the degree-two
coordinate of [z] in R/(2R) equals the class of
v₂ * w₁ - v₁ * (w₁ + w₂).

The resolution uses the surjectivity of S-1 on locally constant cochains
and of T-1 on ker(S-1), where S and T translate by s⁻¹ and t. The operator
U = TN-1, with N = -S⁻¹ for q = -1 and N = 1+S+S² for q = 3, satisfies
(S-1)(T-1) = U(S-1). All these operators commute with the differential.
-/

namespace OMA.Mo504072

section Resolution

variable (R : Type*) [CommRing R] (C : ℕ → Type*)
variable [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]

private structure Resolution where
  d : ∀ i, C i →ₗ[R] C (i + 1)
  h : ∀ i, C (i + 1) →ₗ[R] C i
  s : ∀ i, C i →ₗ[R] C i
  t : ∀ i, C i →ₗ[R] C i
  u : ∀ i, C i →ₗ[R] C i
  c : R →ₗ[R] C 0
  ev : C 0 →ₗ[R] R
  k : R
  dd : ∀ i (x : C i), d (i + 1) (d i x) = 0
  dh : ∀ i (x : C (i + 1)), d (i + 1) x = 0 → d i (h i x) = x
  c_ev : ∀ x, d 0 x = 0 → c (ev x) = x
  ev_c : ∀ r, ev (c r) = r
  d_c : ∀ r, d 0 (c r) = 0
  s_c : ∀ r, s 0 (c r) = 0
  t_c : ∀ r, t 0 (c r) = 0
  u_c : ∀ r, u 0 (c r) = c (k * r)
  ds : ∀ i (x : C i), d i (s i x) = s (i + 1) (d i x)
  dt : ∀ i (x : C i), d i (t i x) = t (i + 1) (d i x)
  du : ∀ i (x : C i), d i (u i x) = u (i + 1) (d i x)
  st : ∀ i (x : C i), s i (t i x) = u i (s i x)
  s_surj : ∀ i, Function.Surjective (s i)
  inv_zero : ∀ x, s 0 x = 0 → t 0 x = 0 → d 0 x = 0
  t_surj : ∀ i (x : C i), s i x = 0 → ∃ y, s i y = 0 ∧ t i y = x

variable {R C} (P : Resolution R C)

private theorem Resolution.horizontal {i : ℕ} {b c : C i}
    (eq : P.s i c = P.u i b) :
    ∃ a : C i, P.s i a = b ∧ P.t i a = c := by
  obtain ⟨a, ha⟩ := P.s_surj i b
  have hz : P.s i (c - P.t i a) = 0 := by
    rw [map_sub, P.st, ha, eq, sub_self]
  obtain ⟨a', hs, ht⟩ := P.t_surj i _ hz
  exact ⟨a' + a, by rw [map_add, hs, ha, zero_add],
    by rw [map_add, ht, sub_add_cancel]⟩

private theorem Resolution.high {i : ℕ} (z : C (i + 3))
    (dz : P.d (i + 3) z = 0) (sz : P.s (i + 3) z = 0)
    (tz : P.t (i + 3) z = 0) :
    ∃ a : C (i + 2), P.s (i + 2) a = 0 ∧ P.t (i + 2) a = 0 ∧
      P.d (i + 2) a = z := by
  let a := P.h (i + 2) z
  have ha : P.d (i + 2) a = z := P.dh _ _ dz
  let b := P.h (i + 1) (P.s (i + 2) a)
  let c := P.h (i + 1) (P.t (i + 2) a)
  have hb : P.d (i + 1) b = P.s (i + 2) a := P.dh _ _ (by rw [P.ds, ha, sz])
  have hc : P.d (i + 1) c = P.t (i + 2) a := P.dh _ _ (by rw [P.dt, ha, tz])
  have hw : P.d (i + 1) (P.s (i + 1) c - P.u (i + 1) b) = 0 := by
    rw [map_sub, P.ds, P.du, hc, hb, P.st, sub_self]
  obtain ⟨e, he⟩ := P.s_surj i (P.h i (P.s (i + 1) c - P.u (i + 1) b))
  have he' : P.s (i + 1) (P.d i e) = P.s (i + 1) c - P.u (i + 1) b := by
    rw [← P.ds, he, P.dh _ _ hw]
  obtain ⟨f, hs, ht⟩ := P.horizontal (b := b) (c := c - P.d i e) (by
    rw [map_sub, he', sub_sub_cancel])
  refine ⟨a - P.d (i + 1) f, ?_, ?_, ?_⟩
  · rw [map_sub, ← P.ds, hs, hb, sub_self]
  · rw [map_sub, ← P.dt, ht, map_sub, P.dd, sub_zero, hc, sub_self]
  · rw [map_sub, ha, P.dd, sub_zero]

private def Resolution.coordOne : C 1 →ₗ[R] R × R :=
  (P.ev.comp ((P.s 0).comp (P.h 0))).prod
    (P.ev.comp ((P.t 0).comp (P.h 0)))

private theorem Resolution.coordOne_primitive {z : C 1} {a : C 0}
    (dz : P.d 0 a = z) (zz : P.d 1 z = 0) :
    P.coordOne z = (P.ev (P.s 0 a), P.ev (P.t 0 a)) := by
  have hd : P.d 0 (P.h 0 z - a) = 0 := by
    rw [map_sub, P.dh _ _ zz, dz, sub_self]
  have he := P.c_ev _ hd
  have hs := congrArg (P.s 0) he
  have ht := congrArg (P.t 0) he
  rw [P.s_c, map_sub, eq_comm, sub_eq_zero] at hs
  rw [P.t_c, map_sub, eq_comm, sub_eq_zero] at ht
  change (P.ev (P.s 0 (P.h 0 z)), P.ev (P.t 0 (P.h 0 z))) = _
  rw [hs, ht]

private theorem Resolution.coordOne_condition {z : C 1}
    (zz : P.d 1 z = 0) (zs : P.s 1 z = 0) (zt : P.t 1 z = 0) :
    P.k * (P.coordOne z).1 = 0 := by
  let a := P.h 0 z
  have ha : P.d 0 a = z := P.dh _ _ zz
  have hb := P.c_ev (P.s 0 a) (by rw [P.ds, ha, zs])
  have hc := P.c_ev (P.t 0 a) (by rw [P.dt, ha, zt])
  have he := congrArg (P.ev ∘ P.u 0) hb
  change P.ev (P.u 0 (P.c _)) = P.ev (P.u 0 (P.s 0 a)) at he
  rw [P.u_c, P.ev_c, ← P.st, ← hc, P.s_c, map_zero] at he
  exact he

private theorem Resolution.coordOne_injective {z : C 1}
    (zz : P.d 1 z = 0) (zs : P.s 1 z = 0) (zt : P.t 1 z = 0)
    (hz : P.coordOne z = 0) : z = 0 := by
  let a := P.h 0 z
  have ha : P.d 0 a = z := P.dh _ _ zz
  have hb := P.c_ev (P.s 0 a) (by rw [P.ds, ha, zs])
  have hc := P.c_ev (P.t 0 a) (by rw [P.dt, ha, zt])
  have hs := congrArg Prod.fst hz
  have ht := congrArg Prod.snd hz
  change P.ev (P.s 0 a) = 0 at hs
  change P.ev (P.t 0 a) = 0 at ht
  rw [hs, map_zero] at hb
  rw [ht, map_zero] at hc
  exact ha.symm.trans (P.inv_zero a hb.symm hc.symm)

private theorem Resolution.coordOne_surjective (b c : R) (hb : P.k * b = 0) :
    ∃ z : C 1, P.d 1 z = 0 ∧ P.s 1 z = 0 ∧ P.t 1 z = 0 ∧
      P.coordOne z = (b, c) := by
  obtain ⟨a, hs, ht⟩ := P.horizontal (b := P.c b) (c := P.c c) (by
    rw [P.s_c, P.u_c, hb, map_zero])
  refine ⟨P.d 0 a, P.dd _ _, ?_, ?_, ?_⟩
  · rw [← P.ds, hs, P.d_c]
  · rw [← P.dt, ht, P.d_c]
  · rw [P.coordOne_primitive rfl (P.dd _ _), hs, ht, P.ev_c, P.ev_c]

private def Resolution.targetTwo : Submodule R R :=
  LinearMap.range (P.k • (LinearMap.id : R →ₗ[R] R))

private def Resolution.coordTwo : C 2 →ₗ[R] R ⧸ P.targetTwo :=
  P.targetTwo.mkQ.comp (P.ev.comp
    ((((P.s 0).comp (P.h 0)).comp (P.t 1) -
       ((P.u 0).comp (P.h 0)).comp (P.s 1)).comp (P.h 1)))

private theorem Resolution.coordTwo_primitive {z : C 2} {a : C 1} {b c : C 0}
    (ha : P.d 1 a = z) (hb : P.d 0 b = P.s 1 a) (hc : P.d 0 c = P.t 1 a)
    (zz : P.d 2 z = 0) (zs : P.s 2 z = 0) (zt : P.t 2 z = 0) :
    P.coordTwo z = P.targetTwo.mkQ (P.ev (P.s 0 c - P.u 0 b)) := by
  let A := P.h 1 z
  let B := P.h 0 (P.s 1 A)
  let D := P.h 0 (P.t 1 A)
  have hA : P.d 1 A = z := P.dh _ _ zz
  have hB : P.d 0 B = P.s 1 A := P.dh _ _ (by rw [P.ds, hA, zs])
  have hD : P.d 0 D = P.t 1 A := P.dh _ _ (by rw [P.dt, hA, zt])
  let e := P.h 0 (A - a)
  have he : P.d 0 e = A - a := P.dh _ _ (by rw [map_sub, hA, ha, sub_self])
  let r := P.ev (B - b - P.s 0 e)
  let v := P.ev (D - c - P.t 0 e)
  have hr : P.c r = B - b - P.s 0 e := P.c_ev _ (by
    rw [map_sub, map_sub, hB, hb, P.ds, he, map_sub, sub_self])
  have hv : P.c v = D - c - P.t 0 e := P.c_ev _ (by
    rw [map_sub, map_sub, hD, hc, P.dt, he, map_sub, sub_self])
  have hB' : B = b + P.s 0 e + P.c r := by rw [hr]; abel
  have hD' : D = c + P.t 0 e + P.c v := by rw [hv]; abel
  have hdiff : P.s 0 D - P.u 0 B = P.s 0 c - P.u 0 b - P.c (P.k * r) := by
    rw [hD', hB', map_add, map_add, map_add, map_add, P.s_c, P.u_c, P.st]
    abel
  change P.targetTwo.mkQ (P.ev (P.s 0 D - P.u 0 B)) = _
  rw [hdiff, map_sub, P.ev_c, map_sub, sub_eq_self]
  exact (Submodule.Quotient.mk_eq_zero P.targetTwo).mpr ⟨r, rfl⟩

private theorem Resolution.coordTwo_eq_zero {z : C 2}
    (zz : P.d 2 z = 0) (zs : P.s 2 z = 0) (zt : P.t 2 z = 0) :
    P.coordTwo z = 0 ↔
      ∃ a : C 1, P.s 1 a = 0 ∧ P.t 1 a = 0 ∧ P.d 1 a = z := by
  constructor
  · intro hz
    let a := P.h 1 z
    let b := P.h 0 (P.s 1 a)
    let c := P.h 0 (P.t 1 a)
    have ha : P.d 1 a = z := P.dh _ _ zz
    have hb : P.d 0 b = P.s 1 a := P.dh _ _ (by rw [P.ds, ha, zs])
    have hc : P.d 0 c = P.t 1 a := P.dh _ _ (by rw [P.dt, ha, zt])
    let w := P.s 0 c - P.u 0 b
    have hw : P.d 0 w = 0 := by rw [map_sub, P.ds, P.du, hb, hc, P.st, sub_self]
    change P.targetTwo.mkQ (P.ev w) = 0 at hz
    obtain ⟨r, hr⟩ := (Submodule.Quotient.mk_eq_zero P.targetTwo).mp hz
    change P.k * r = P.ev w at hr
    have hw' : w = P.c (P.k * r) := (P.c_ev _ hw).symm.trans (congrArg P.c hr.symm)
    obtain ⟨e, heS, heT⟩ := P.horizontal (b := b + P.c r) (c := c) (by
      rw [map_add, P.u_c, ← hw']
      dsimp [w]
      abel)
    refine ⟨a - P.d 0 e, ?_, ?_, ?_⟩
    · rw [map_sub, ← P.ds, heS, map_add, hb, P.d_c, add_zero, sub_self]
    · rw [map_sub, ← P.dt, heT, hc, sub_self]
    · rw [map_sub, ha, P.dd, sub_zero]
  · rintro ⟨a, hs, ht, ha⟩
    rw [P.coordTwo_primitive ha (by rw [map_zero, hs]) (by rw [map_zero, ht]) zz zs zt]
    simp

private theorem Resolution.coordTwo_surjective (value : R ⧸ P.targetTwo) :
    ∃ z : C 2, P.d 2 z = 0 ∧ P.s 2 z = 0 ∧ P.t 2 z = 0 ∧ P.coordTwo z = value := by
  obtain ⟨r, rfl⟩ := P.targetTwo.mkQ_surjective value
  obtain ⟨c, hc⟩ := P.s_surj 0 (P.c r)
  obtain ⟨a, as', at'⟩ := P.t_surj 1 (P.d 0 c) (by rw [← P.ds, hc, P.d_c])
  let z := P.d 1 a
  have zz : P.d 2 z = 0 := P.dd _ _
  have zs : P.s 2 z = 0 := by rw [← P.ds, as', map_zero]
  have zt : P.t 2 z = 0 := by rw [← P.dt, at', P.dd]
  refine ⟨z, zz, zs, zt, ?_⟩
  rw [P.coordTwo_primitive rfl (by rw [map_zero, as']) at'.symm zz zs zt]
  simp only [map_zero, sub_zero, hc, P.ev_c]

end Resolution

end OMA.Mo504072

open OMA.S_mo_504072

namespace OMA.Mo504072

section Bridge

variable {R : Type*} [CommRing R] {G : ProfiniteGrp}

private structure GroupResolution (R : Type*) [CommRing R] (G : ProfiniteGrp) where
  ops : Resolution R (Cochains R G)
  diff : ∀ i, ops.d i = differential R G i
  inv : ∀ i (x : Cochains R G i), x ∈ invariantCochains R G i ↔
    ops.s i x = 0 ∧ ops.t i x = 0

variable (P : GroupResolution R G)

private theorem GroupResolution.cycle_iff {i : ℕ} {x : Cochains R G i} :
    x ∈ cocycles R G i ↔ P.ops.d i x = 0 ∧ P.ops.s i x = 0 ∧ P.ops.t i x = 0 := by
  change (x ∈ invariantCochains R G i ∧ x ∈ (differential R G i).ker) ↔ _
  rw [LinearMap.mem_ker, ← P.diff, P.inv, and_comm]

private theorem GroupResolution.boundary_iff {i : ℕ} {x : cocycles R G (i+1)} :
    x ∈ coboundaries R G (i+1) ↔
      ∃ a : Cochains R G i, P.ops.s i a = 0 ∧ P.ops.t i a = 0 ∧ P.ops.d i a = x.1 := by
  change (∃ a, a ∈ invariantCochains R G i ∧ differential R G i a = x.1) ↔ _
  simp only [← P.diff, P.inv, and_assoc]

private def Resolution.targetOne {R : Type*} [CommRing R] {C : ℕ → Type*}
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] (P : Resolution R C) :
    Submodule R (R × R) :=
  (LinearMap.ker (P.k • (LinearMap.id : R →ₗ[R] R))).prod ⊤

private theorem Resolution.mem_targetOne {R : Type*} [CommRing R] {C : ℕ → Type*}
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] (P : Resolution R C) (x : R × R) :
    x ∈ P.targetOne ↔ P.k * x.1 = 0 := by
  simp [Resolution.targetOne, LinearMap.mem_ker, smul_eq_mul]

private noncomputable def quotientCoordinates {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (B : Submodule R V) (f : V →ₗ[R] W)
    (h : B = f.ker) (hf : Function.Surjective f) : (V ⧸ B) ≃ₗ[R] W :=
  (B.quotEquivOfEq f.ker h).trans (f.quotKerEquivOfSurjective hf)

private theorem quotientCoordinates_mk {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (B : Submodule R V) (f : V →ₗ[R] W)
    (h : B = f.ker) (hf : Function.Surjective f) (x : V) :
    quotientCoordinates B f h hf (B.mkQ x) = f x := by
  exact f.quotKerEquivOfSurjective_apply_mk hf x

private def GroupResolution.zeroMap : cocycles R G 0 →ₗ[R] R :=
  P.ops.ev.comp (cocycles R G 0).subtype

private theorem GroupResolution.zeroMap_ker : coboundaries R G 0 = P.zeroMap.ker := by
  ext x
  rw [LinearMap.mem_ker]
  change x ∈ (⊥ : Submodule R _) ↔ P.ops.ev x.1 = 0
  rw [Submodule.mem_bot]
  constructor
  · rintro rfl
    exact map_zero _
  · intro hx
    have hc := P.ops.c_ev x.1 (P.cycle_iff.mp x.2).1
    rw [hx, map_zero] at hc
    exact Subtype.ext hc.symm

private theorem GroupResolution.zeroMap_surj : Function.Surjective P.zeroMap := by
  intro r
  refine ⟨⟨P.ops.c r, P.cycle_iff.mpr ⟨P.ops.d_c r, P.ops.s_c r, P.ops.t_c r⟩⟩, ?_⟩
  exact P.ops.ev_c r

private noncomputable def GroupResolution.zeroEquiv : Cohomology R G 0 ≃ₗ[R] R :=
  quotientCoordinates _ P.zeroMap P.zeroMap_ker P.zeroMap_surj

private theorem GroupResolution.zeroEquiv_mk (x : cocycles R G 0) :
    P.zeroEquiv ((coboundaries R G 0).mkQ x) = P.ops.ev x.1 :=
  quotientCoordinates_mk _ _ _ _ x

private def GroupResolution.oneMap : cocycles R G 1 →ₗ[R] P.ops.targetOne :=
  (P.ops.coordOne.comp (cocycles R G 1).subtype).codRestrict _ fun z =>
    (P.ops.mem_targetOne _).mpr (let ⟨hd, hs, ht⟩ := P.cycle_iff.mp z.2
      P.ops.coordOne_condition hd hs ht)

private theorem GroupResolution.oneMap_ker : coboundaries R G 1 = P.oneMap.ker := by
  ext z
  rw [LinearMap.mem_ker, P.boundary_iff]
  obtain ⟨hd, hs, ht⟩ := P.cycle_iff.mp z.2
  constructor
  · rintro ⟨a, ha, ha', haz⟩
    have hz : z.1 = 0 := haz.symm.trans (P.ops.inv_zero a ha ha')
    apply Subtype.ext
    change P.ops.coordOne z.1 = 0
    rw [hz, map_zero]
  · intro hz
    have hx : P.ops.coordOne z.1 = 0 := congrArg Subtype.val hz
    have hz' := P.ops.coordOne_injective hd hs ht hx
    exact ⟨0, map_zero _, map_zero _, (map_zero _).trans hz'.symm⟩

private theorem GroupResolution.oneMap_surj : Function.Surjective P.oneMap := by
  rintro ⟨⟨b, c⟩, h⟩
  obtain ⟨z, hz, hsz, htz, hc⟩ :=
    P.ops.coordOne_surjective b c ((P.ops.mem_targetOne (b,c)).mp h)
  exact ⟨⟨z, P.cycle_iff.mpr ⟨hz, hsz, htz⟩⟩, Subtype.ext hc⟩

private noncomputable def GroupResolution.oneEquiv : Cohomology R G 1 ≃ₗ[R] P.ops.targetOne :=
  quotientCoordinates _ P.oneMap P.oneMap_ker P.oneMap_surj

private theorem GroupResolution.oneEquiv_mk (x : cocycles R G 1) :
    (P.oneEquiv ((coboundaries R G 1).mkQ x)).1 = P.ops.coordOne x.1 :=
  congrArg Subtype.val (quotientCoordinates_mk _ _ _ _ x)

private def GroupResolution.twoMap : cocycles R G 2 →ₗ[R] R ⧸ P.ops.targetTwo :=
  P.ops.coordTwo.comp (cocycles R G 2).subtype

private theorem GroupResolution.twoMap_ker : coboundaries R G 2 = P.twoMap.ker := by
  ext z
  rw [LinearMap.mem_ker, P.boundary_iff]
  obtain ⟨hd, hs, ht⟩ := P.cycle_iff.mp z.2
  exact (P.ops.coordTwo_eq_zero hd hs ht).symm

private theorem GroupResolution.twoMap_surj : Function.Surjective P.twoMap := by
  intro r
  obtain ⟨z, hz, hsz, htz, hc⟩ := P.ops.coordTwo_surjective r
  exact ⟨⟨z, P.cycle_iff.mpr ⟨hz, hsz, htz⟩⟩, hc⟩

private noncomputable def GroupResolution.twoEquiv :
    Cohomology R G 2 ≃ₗ[R] R ⧸ P.ops.targetTwo :=
  quotientCoordinates _ P.twoMap P.twoMap_ker P.twoMap_surj

private theorem GroupResolution.twoEquiv_mk (x : cocycles R G 2) :
    P.twoEquiv ((coboundaries R G 2).mkQ x) = P.ops.coordTwo x.1 :=
  quotientCoordinates_mk _ _ _ _ x

include P in
private theorem GroupResolution.highSubsingleton (i : ℕ) :
    Subsingleton (Cohomology R G (i + 3)) := by
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨z, rfl⟩ := (coboundaries R G (i+3)).mkQ_surjective x
  obtain ⟨hd, hs, ht⟩ := (P.cycle_iff (x := z.1)).mp z.2
  have hb := P.boundary_iff.mpr (P.ops.high z.1 hd hs ht)
  exact (Submodule.Quotient.mk_eq_zero _).mpr hb

end Bridge

end OMA.Mo504072

open scoped BigOperators
open OMA.S_mo_504072

namespace OMA.Mo504072

section Cochain

variable (R : Type*) [CommRing R] (G : ProfiniteGrp)

private theorem differential_apply (d : ℕ) (f : Cochains R G d) (x : Fin (d + 2) → G) :
    differential R G d f x =
      ∑ i : Fin (d + 2), (-1 : R) ^ (i : ℕ) * f (fun j => x (i.succAbove j)) := by
  change LocallyConstant.evalₗ R x (differential R G d f) = _
  rw [differential, LinearMap.sum_apply, map_sum]
  rfl

private def insert (a : G) (d : ℕ) : Cochains R G (d + 1) →ₗ[R] Cochains R G d :=
  LocallyConstant.comapₗ R
    ⟨fun x => @Fin.cons (d + 1) (fun _ => G) a x, continuous_pi fun j =>
      Fin.cases (by simpa using (continuous_const : Continuous fun _ : Fin (d + 1) → G => a))
        (fun i => by simpa using (continuous_apply i : Continuous fun x : Fin (d + 1) → G => x i))
        j⟩

private theorem insert_apply (a : G) (d : ℕ) (f : Cochains R G (d + 1))
    (x : Fin (d + 1) → G) : insert R G a d f x = f (Fin.cons a x) := rfl

private theorem differential_zero_apply (f : Cochains R G 0) (x : Fin 2 → G) :
    differential R G 0 f x = f (fun _ => x 1) - f (fun _ => x 0) := by
  rw [differential_apply, Fin.sum_univ_two]
  have h₀ : (fun j : Fin 1 => x ((0 : Fin 2).succAbove j)) = fun _ => x 1 := by
    funext j
    fin_cases j
    rfl
  have h₁ : (fun j : Fin 1 => x ((1 : Fin 2).succAbove j)) = fun _ => x 0 := by
    funext j
    fin_cases j
    rfl
  rw [h₀, h₁]
  simp [sub_eq_add_neg]

private theorem insert_differential (a : G) (d : ℕ) (f : Cochains R G (d + 1)) :
    insert R G a (d + 1) (differential R G (d + 1) f) =
      f - differential R G d (insert R G a d f) := by
  ext x
  rw [insert_apply, differential_apply, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, LocallyConstant.sub_apply, differential_apply]
  have htail : (fun j : Fin (d + 2) => (@Fin.cons (d + 2) (fun _ => G) a x) ((0 : Fin (d + 3)).succAbove j)) = x := by
    funext j
    simp
  rw [htail, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [insert_apply, Fin.val_succ, pow_succ, mul_neg_one, neg_mul]
  congr 3
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [Fin.succ_succAbove_zero, Fin.cons_zero, Fin.cons_zero]
  · simp

private theorem differential_sq (d : ℕ) (f : Cochains R G d) :
    differential R G (d + 1) (differential R G d f) = 0 := by
  induction d with
  | zero =>
    ext x
    rw [differential_apply, Fin.sum_univ_three]
    have h₀ : (fun j : Fin 2 => x ((0 : Fin 3).succAbove j)) = ![x 1, x 2] := by
      funext j
      fin_cases j <;> rfl
    have h₁ : (fun j : Fin 2 => x ((1 : Fin 3).succAbove j)) = ![x 0, x 2] := by
      funext j
      fin_cases j <;> rfl
    have h₂ : (fun j : Fin 2 => x ((2 : Fin 3).succAbove j)) = ![x 0, x 1] := by
      funext j
      fin_cases j <;> rfl
    simp only [h₀, h₁, h₂, differential_zero_apply, LocallyConstant.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
      Fin.val_two, pow_zero, one_mul, pow_one, even_two.neg_pow]
    ring
  | succ d ih =>
    ext x
    let a := x 0
    let y : Fin (d + 3) → G := fun i => x i.succ
    have hxy : Fin.cons a y = x := Fin.cons_self_tail x
    rw [← hxy, ← insert_apply, insert_differential, insert_differential, map_sub, ih, sub_zero,
      sub_self, LocallyConstant.zero_apply, LocallyConstant.zero_apply]

private theorem exact_positive (d : ℕ) (f : Cochains R G (d + 1))
    (hf : differential R G (d + 1) f = 0) :
    differential R G d (insert R G 1 d f) = f := by
  have h := insert_differential R G 1 d f
  rw [hf, map_zero, eq_comm, sub_eq_zero] at h
  exact h.symm

private def constZero : R →ₗ[R] Cochains R G 0 :=
  { toFun := LocallyConstant.const _
    map_add' := by intros; ext; rfl
    map_smul' := by intros; ext; rfl }

private def evalZero : Cochains R G 0 →ₗ[R] R :=
  { toFun := fun f => f (fun _ => 1)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

private theorem evalZero_const (r : R) : evalZero R G (constZero R G r) = r := rfl

private theorem constant_of_closed (f : Cochains R G 0) (hf : differential R G 0 f = 0) :
    constZero R G (evalZero R G f) = f := by
  ext x
  have hx := LocallyConstant.congr_fun hf ![x 0, 1]
  rw [differential_zero_apply] at hx
  have he : (fun _ : Fin 1 => x 0) = x := by
    funext i
    fin_cases i
    rfl
  change f (fun _ => 1) = f x
  simpa [he, sub_eq_zero] using hx

end Cochain

end OMA.Mo504072

namespace OMA.Mo504072

open scoped BigOperators
open Set Filter Topology

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev Z₂ := ℤ_[2]

private theorem residue_eq_iff (m : ℕ) (x y : Z₂) :
    PadicInt.toZModPow m x = PadicInt.toZModPow m y ↔
      ‖x - y‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
  change _ ↔ ‖x - y‖ ≤ ((2 : ℕ) : ℝ) ^ (-(m : ℤ))
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, sub_eq_zero]

private theorem residue_lc (m : ℕ) :
    IsLocallyConstant (PadicInt.toZModPow m : Z₂ → ZMod (2 ^ m)) := by
  rw [IsLocallyConstant.iff_isOpen_fiber_apply]
  intro x
  change IsOpen {y | PadicInt.toZModPow m y = PadicInt.toZModPow m x}
  have h :
      {y : Z₂ | PadicInt.toZModPow m y = PadicInt.toZModPow m x} =
        {y : Z₂ | ‖y - x‖ < (2 : ℝ) ^ (-(m : ℤ) + 1)} := by
    ext y
    exact (residue_eq_iff m y x).trans (PadicInt.norm_le_pow_iff_norm_lt_pow_add_one _ _)
  rw [h]
  exact isOpen_lt (continuous_id.sub continuous_const).norm continuous_const

private theorem residue_neighborhood {V : Set Z₂} (hV : IsOpen V) (h₀ : 0 ∈ V) :
    ∃ m, ∀ x : Z₂, PadicInt.toZModPow m x = 0 → x ∈ V := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hV 0 h₀
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt 2 hε
  refine ⟨m, fun x hx => hb ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hh : PadicInt.toZModPow m x = PadicInt.toZModPow m 0 := by simpa using hx
  exact ((residue_eq_iff m x 0).mp hh).trans_lt (by norm_num at hm ⊢; exact hm)

private theorem lc_factor_residue {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : LocallyConstant (Z₂ × X) Y) :
    ∃ m, ∀ x y z, PadicInt.toZModPow m x = PadicInt.toZModPow m y → f (x,z) = f (y,z) := by
  letI : TopologicalSpace Y := ⊥
  letI : DiscreteTopology Y := ⟨rfl⟩
  let U : Set (Z₂ × (Z₂ × X)) :=
    {u | f (u.1 + u.2.1, u.2.2) = f u.2}
  have hU : IsOpen U :=
    (isOpen_discrete {v : Y × Y | v.1 = v.2}).preimage
      ((f.isLocallyConstant.continuous.comp
        ((continuous_fst.add (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))).prodMk
        (f.isLocallyConstant.continuous.comp continuous_snd))
  have hprod : ({0} : Set Z₂) ×ˢ (univ : Set (Z₂ × X)) ⊆ U := by
    rintro ⟨w, x, z⟩ ⟨hw, _⟩
    simp only [mem_singleton_iff] at hw
    simp [U, hw]
  obtain ⟨V, W, hV, _, h₀, hW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hU hprod
  obtain ⟨m, hm⟩ := residue_neighborhood hV (h₀ rfl)
  refine ⟨m, fun x y z hxy => ?_⟩
  have h := hVW (show (x - y, y, z) ∈ V ×ˢ W from
    ⟨hm _ (by rw [map_sub, hxy, sub_self]), hW trivial⟩)
  simpa [U, sub_add_cancel] using h

private theorem shift_antiderivative {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (n : ℕ) (f : LocallyConstant (Z₂ × X) (ZMod (2 ^ n))) :
    ∃ F : LocallyConstant (Z₂ × X) (ZMod (2 ^ n)),
      ∀ x z, F (x + 1,z) - F (x,z) = f (x,z) := by
  obtain ⟨m, hm⟩ := lc_factor_residue f
  let A : ℕ → LocallyConstant X (ZMod (2 ^ n)) := fun k =>
    ∑ i ∈ Finset.range k, f.comap ⟨fun z => ((i : Z₂), z), continuous_const.prodMk continuous_id⟩
  have A_succ (k : ℕ) (z : X) : A (k + 1) z = A k z + f ((k : ℕ),z) := by
    rw [show A (k + 1) = A k +
      f.comap ⟨fun z => ((k : Z₂), z), continuous_const.prodMk continuous_id⟩ from
        Finset.sum_range_succ _ _]
    rfl
  have hperiod (i k : ℕ) (z : X) :
      f (((2 ^ m * k + i : ℕ) : Z₂),z) = f ((i : ℕ),z) := by
    apply hm
    rw [map_natCast, map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
      zero_mul, zero_add]
  have A_sum (k : ℕ) (z : X) : A k z = ∑ i ∈ Finset.range k, f ((i : ℕ),z) := by
    change LocallyConstant.evalₗ (ZMod (2 ^ n)) z (A k) = _
    dsimp only [A]
    rw [map_sum]
    rfl
  have hsum (k : ℕ) (z : X) : A (2 ^ m * k) z = k • A (2 ^ m) z := by
    induction k with
    | zero => simp [A]
    | succ k ih =>
      rw [Nat.mul_succ, succ_nsmul, ← ih]
      simp only [A_sum, Finset.sum_range_add]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact hperiod i k z
  have hsum₀ (z : X) : A (2 ^ (m + n)) z = 0 := by
    rw [pow_add, hsum, ← Nat.cast_smul_eq_nsmul (R := ZMod (2 ^ n)),
      ZMod.natCast_self, zero_smul]
  let ρ := PadicInt.toZModPow (p := 2) (m + n)
  let F : LocallyConstant (Z₂ × X) (ZMod (2 ^ n)) :=
    ⟨fun u => A (ρ u.1).val u.2, (IsLocallyConstant.iff_eventually_eq _).mpr fun u => by
      have h₁ := ((residue_lc (m + n)).comp_continuous
        (continuous_fst : Continuous (Prod.fst : Z₂ × X → Z₂))).eventually_eq u
      have h₂ := ((A (ρ u.1).val).isLocallyConstant.comp_continuous
        (continuous_snd : Continuous (Prod.snd : Z₂ × X → X))).eventually_eq u
      filter_upwards [h₁, h₂] with v hv h
      change ρ v.1 = ρ u.1 at hv
      change A (ρ v.1).val v.2 = A (ρ u.1).val u.2
      rw [hv]
      exact h⟩
  refine ⟨F, fun x z => ?_⟩
  let j := (ρ x).val
  have hj : j < 2 ^ (m + n) := ZMod.val_lt _
  have hρ : (j : ZMod (2 ^ (m + n))) = ρ x := ZMod.natCast_zmod_val _
  have hq : ρ (x + 1) = ((j + 1 : ℕ) : ZMod (2 ^ (m + n))) := by
    simp [hρ]
  have hf : f (x,z) = f ((j : ℕ),z) := by
    apply hm
    have heq : ρ x = ρ (j : Z₂) := by simpa [ρ] using hρ.symm
    have hle : m ≤ m + n := Nat.le_add_right _ _
    simpa only [ρ, PadicInt.cast_toZModPow _ _ hle] using
      congrArg (ZMod.cast : ZMod (2 ^ (m + n)) → ZMod (2 ^ m)) heq
  change A (ρ (x + 1)).val z - A j z = f (x,z)
  rw [hf, hq]
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hl | he
  · rw [ZMod.val_natCast_of_lt hl, A_succ, add_sub_cancel_left]
  · change A (((j.succ : ℕ) : ZMod (2 ^ (m + n))).val) z - A j z = _
    rw [he, ZMod.natCast_self, ZMod.val_zero]
    have hh := A_succ j z
    change A j.succ z = _ at hh
    rw [he, hsum₀] at hh
    have h0 : A 0 z = 0 := by simp [A]
    rw [h0, zero_sub, neg_eq_iff_add_eq_zero]
    exact hh.symm

private def qVal (b : Bool) : ℤ := if b then 3 else -1

private theorem qVal_odd (b : Bool) : Odd (qVal b) := by cases b <;> decide

private theorem int_pow_period (b : Bool) (m : ℕ) :
    (2 : ℤ) ^ m ∣ qVal b ^ (2 ^ m) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ho : Odd (qVal b ^ (2 ^ m)) := Int.odd_pow.mpr (Or.inl (qVal_odd b))
    obtain ⟨k, hk⟩ := ho
    obtain ⟨l, hl⟩ := ih
    rw [pow_succ (2 : ℕ), pow_mul, pow_succ (2 : ℤ)]
    refine ⟨l * (k + 1), ?_⟩
    calc
      (qVal b ^ (2 ^ m)) ^ 2 - 1 =
          (qVal b ^ (2 ^ m) - 1) * (qVal b ^ (2 ^ m) + 1) := by ring
      _ = (2 ^ m * l) * (2 * (k + 1)) := by congr 1 <;> omega
      _ = 2 ^ m * 2 * (l * (k + 1)) := by ring

private theorem pow_period (b : Bool) (m : ℕ) :
    (qVal b : ZMod (2 ^ m)) ^ (2 ^ m) = 1 := by
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (qVal b ^ (2 ^ m) - 1) (2 ^ m)).mpr
    (by exact_mod_cast int_pow_period b m)
  push_cast at h
  exact sub_eq_zero.mp h

private theorem pow_mod_period (b : Bool) (m k : ℕ) :
    (qVal b : ZMod (2 ^ m)) ^ (k % (2 ^ m)) =
      (qVal b : ZMod (2 ^ m)) ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k (2 ^ m)]
  rw [pow_add, pow_mul, pow_period, one_pow, mul_one]

private def powerMod (b : Bool) (m : ℕ) (x : ZMod (2 ^ m)) : ZMod (2 ^ m) :=
  (qVal b : ZMod (2 ^ m)) ^ x.val

private theorem powerMod_natCast (b : Bool) (m k : ℕ) :
    powerMod b m k = (qVal b : ZMod (2 ^ m)) ^ k := by
  rw [powerMod, ZMod.val_natCast, pow_mod_period]

private theorem powerMod_add (b : Bool) (m : ℕ) (x y : ZMod (2 ^ m)) :
    powerMod b m (x + y) = powerMod b m x * powerMod b m y := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, ← Nat.cast_add]
  rw [powerMod_natCast, pow_add, powerMod, powerMod]

private theorem powerMod_cast (b : Bool) (m n : ℕ) (h : m ≤ n) (x : ZMod (2 ^ n)) :
    (ZMod.cast (powerMod b n x) : ZMod (2 ^ m)) = powerMod b m (ZMod.cast x) := by
  let ρ := ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m))
  change ρ ((qVal b : ZMod (2 ^ n)) ^ x.val) = powerMod b m (ρ x)
  rw [map_pow, map_intCast]
  conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast, powerMod_natCast]

private def powerSeq (b : Bool) (x : Z₂) (m : ℕ) : ℤ :=
  (powerMod b m (PadicInt.toZModPow m x)).val

private theorem powerSeq_compatible (b : Bool) (x : Z₂) (m : ℕ) :
    (2 : ℤ) ^ m ∣ powerSeq b x (m + 1) - powerSeq b x m := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ m)).mp
  have h : m ≤ m + 1 := Nat.le_succ m
  have hm := powerMod_cast b m (m + 1) h (PadicInt.toZModPow (m + 1) x)
  rw [PadicInt.cast_toZModPow _ _ h] at hm
  conv_lhs at hm => rw [← ZMod.natCast_zmod_val (powerMod b (m + 1) _),
    ZMod.cast_natCast (pow_dvd_pow 2 h)]
  simp only [powerSeq, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact sub_eq_zero.mpr hm

private noncomputable def qPower (b : Bool) (x : Z₂) : Z₂ :=
  PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ 2 (powerSeq_compatible b x))

private theorem qPower_mod (b : Bool) (m : ℕ) (x : Z₂) :
    PadicInt.toZModPow m (qPower b x) = powerMod b m (PadicInt.toZModPow m x) := by
  rw [qPower, PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub, powerSeq, Int.cast_natCast,
    ZMod.natCast_zmod_val]
  exact powerSeq_compatible b x

private theorem qPower_nat (b : Bool) (k : ℕ) : qPower b k = (qVal b : Z₂) ^ k := by
  apply PadicInt.ext_of_toZModPow.mp
  intro m
  rw [qPower_mod, map_natCast, powerMod_natCast, map_pow, map_intCast]

private theorem qPower_zero (b : Bool) : qPower b 0 = 1 := by simpa using qPower_nat b 0

private theorem qPower_one (b : Bool) : qPower b 1 = qVal b := by simpa using qPower_nat b 1

private theorem qPower_add (b : Bool) (x y : Z₂) :
    qPower b (x+y) = qPower b x * qPower b y := by
  apply PadicInt.ext_of_toZModPow.mp
  intro m
  simp only [qPower_mod, map_add, map_mul, powerMod_add]

private theorem qPower_continuous
    (residue_lc : ∀ m, IsLocallyConstant (PadicInt.toZModPow m : Z₂ → ZMod (2 ^ m)))
    (b : Bool) : Continuous (qPower b) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨m, hεm⟩ := PadicInt.exists_pow_neg_lt 2 hε
  obtain ⟨V, hV, hx, heq⟩ := (residue_lc m).exists_open x
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hV x hx
  refine ⟨δ, hδ, fun y hy => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ hεm
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, qPower_mod, qPower_mod, heq _ (hsub hy), sub_self]

private noncomputable def scale {R : Type*} [CommRing R] (u : Rˣ) :
    MulAut (Multiplicative R) where
  toFun x := Multiplicative.ofAdd ((u : R) * x.toAdd)
  invFun x := Multiplicative.ofAdd (((u⁻¹ : Rˣ) : R) * x.toAdd)
  left_inv x := by change Multiplicative.ofAdd (_ * (_ * x.toAdd)) = x; rw [← mul_assoc]; simp
  right_inv x := by change Multiplicative.ofAdd (_ * (_ * x.toAdd)) = x; rw [← mul_assoc]; simp
  map_mul' x y := congrArg Multiplicative.ofAdd (mul_add (u : R) x.toAdd y.toAdd)

private noncomputable def action (b : Bool) : Multiplicative Z₂ →* MulAut (Multiplicative Z₂) where
  toFun x := scale
    ⟨qPower b x.toAdd, qPower b (-x.toAdd), by rw [← qPower_add, add_neg_cancel, qPower_zero],
      by rw [← qPower_add, neg_add_cancel, qPower_zero]⟩
  map_one' := by ext x; change Multiplicative.ofAdd (qPower b 0 * x.toAdd) = x; rw [qPower_zero, one_mul]; rfl
  map_mul' x y := by
    ext z
    change Multiplicative.ofAdd (qPower b (x.toAdd+y.toAdd) * z.toAdd) =
      Multiplicative.ofAdd (qPower b x.toAdd * (qPower b y.toAdd * z.toAdd))
    rw [qPower_add, mul_assoc]

private abbrev Affine (b : Bool) := SemidirectProduct _ _ (action b)

private def coords (b : Bool) : Affine b ≃ Z₂ × Z₂ where
  toFun x := (x.left.toAdd, x.right.toAdd)
  invFun x := ⟨Multiplicative.ofAdd x.1, Multiplicative.ofAdd x.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

local instance (b : Bool) : TopologicalSpace (Affine b) := TopologicalSpace.induced (coords b) inferInstance

private def coordsHomeo (b : Bool) : Affine b ≃ₜ Z₂ × Z₂ where
  toEquiv := coords b
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr (by
    change Continuous ((coords b) ∘ (coords b).symm)
    rw [(coords b).self_comp_symm]
    exact continuous_id)

local instance (b : Bool) : CompactSpace (Affine b) :=
  (coordsHomeo b).symm.compactSpace

local instance (b : Bool) : TotallyDisconnectedSpace (Affine b) :=
  ⟨(coordsHomeo b).isEmbedding.isTotallyDisconnected
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

private theorem coords_mul (b : Bool) (g h : Affine b) :
    coords b (g*h) = ((coords b g).1 + qPower b (coords b g).2 * (coords b h).1,
      (coords b g).2 + (coords b h).2) := rfl

private theorem coords_inv (b : Bool) (g : Affine b) :
    coords b g⁻¹ = (qPower b (-(coords b g).2) * (-(coords b g).1), -(coords b g).2) := rfl

private theorem affine_topGroup
    (residue_lc : ∀ m, IsLocallyConstant (PadicInt.toZModPow m : Z₂ → ZMod (2 ^ m)))
    (b : Bool) : IsTopologicalGroup (Affine b) where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    simp only [Function.comp_def, coords_mul]
    exact ((((coordsHomeo b).continuous.fst.comp continuous_fst).add
      (((qPower_continuous residue_lc b).comp ((coordsHomeo b).continuous.snd.comp continuous_fst)).mul
        ((coordsHomeo b).continuous.fst.comp continuous_snd)))).prodMk
      (((coordsHomeo b).continuous.snd.comp continuous_fst).add
        ((coordsHomeo b).continuous.snd.comp continuous_snd))
  continuous_inv := by
    apply continuous_induced_rng.mpr
    simp only [Function.comp_def, coords_inv]
    exact (((qPower_continuous residue_lc b).comp (coordsHomeo b).continuous.snd.neg).mul
        (coordsHomeo b).continuous.fst.neg).prodMk (coordsHomeo b).continuous.snd.neg


local instance (b : Bool) : T2Space (Affine b) := (coordsHomeo b).isEmbedding.t2Space
local instance (b : Bool) : IsTopologicalGroup (Affine b) := affine_topGroup residue_lc b

universe w w'

private abbrev AffineUp (b : Bool) := ULift.{w} (Affine b)

private def coord (b : Bool) : AffineUp.{w} b ≃ Z₂ × Z₂ :=
  Equiv.ulift.trans (coords b)

private def coordHomeo (b : Bool) : AffineUp.{w} b ≃ₜ Z₂ × Z₂ :=
  Homeomorph.ulift.trans (coordsHomeo b)

local instance (b : Bool) : TotallyDisconnectedSpace (AffineUp.{w} b) :=
  ⟨(coordHomeo b).isEmbedding.isTotallyDisconnected
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

private abbrev grp (b : Bool) : ProfiniteGrp.{w} := ProfiniteGrp.of (AffineUp.{w} b)

private theorem coord_mul (b : Bool) (g h : AffineUp.{w} b) :
    coord b (g*h) = ((coord b g).1 + qPower b (coord b g).2 * (coord b h).1,
      (coord b g).2 + (coord b h).2) := rfl

private theorem coord_inv (b : Bool) (g : AffineUp.{w} b) :
    coord b g⁻¹ = (qPower b (-(coord b g).2) * (-(coord b g).1), -(coord b g).2) := rfl

private def gA (b : Bool) (a : Z₂) : AffineUp.{w} b := (coord b).symm (a,0)
private def gB (b : Bool) (a : Z₂) : AffineUp.{w} b := (coord b).symm (0,a)

@[simp] private theorem coord_gA (b : Bool) (a : Z₂) : coord b (gA b a) = (a,0) := rfl
@[simp] private theorem coord_gB (b : Bool) (a : Z₂) : coord b (gB b a) = (0,a) := rfl
@[simp] private theorem coord_one (b : Bool) : coord b 1 = (0,0) := rfl

private theorem qPower_modTwo (b : Bool) (x : Z₂) :
    PadicInt.toZModPow 1 (qPower b x) = 1 := by
  rw [qPower_mod]
  have h : (qVal b : ZMod (2 ^ 1)) = 1 := by cases b <;> decide
  simp [powerMod, h]

private theorem affine_pow_mem (b : Bool) (g : AffineUp.{w} b) (m : ℕ) :
    (2 : Z₂) ^ m ∣ (coord b (g ^ (2 ^ m))).1 ∧
    (2 : Z₂) ^ m ∣ (coord b (g ^ (2 ^ m))).2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (2 : ℕ), pow_mul, pow_two, coord_mul, pow_succ (2 : Z₂)]
    let x := coord b (g ^ (2 ^ m))
    have h : (2 : Z₂) ∣ 1 + qPower b x.2 := by
      have h' : 1 + qPower b x.2 ∈ RingHom.ker (PadicInt.toZModPow 1 (p := 2)) := by
        rw [RingHom.mem_ker, map_add, map_one, qPower_modTwo]
        decide
      rwa [PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_one] at h'
    change (2 : Z₂) ^ m * 2 ∣ x.1 + qPower b x.2 * x.1 ∧
      (2 : Z₂) ^ m * 2 ∣ x.2 + x.2
    rw [← one_add_mul, mul_comm (1 + qPower b x.2), ← two_mul, mul_comm 2]
    exact ⟨mul_dvd_mul ih.1 h, mul_dvd_mul ih.2 (dvd_refl _)⟩

private theorem grp_isProP (b : Bool) : IsProP 2 (grp.{w} b) := by
  intro N hN
  have hO := N.isOpen.preimage (coordHomeo b).symm.continuous
  have h0 : ((0,0) : Z₂ × Z₂) ∈ (coordHomeo b).symm ⁻¹' (N : Set (AffineUp.{w} b)) :=
    N.one_mem
  obtain ⟨U, V, hu, hv, hu₀, hv₀, hsub⟩ := isOpen_prod_iff.mp hO 0 0 h0
  obtain ⟨m, hm⟩ := residue_neighborhood hu hu₀
  obtain ⟨n, hn⟩ := residue_neighborhood hv hv₀
  have hpow (g : AffineUp.{w} b) : g ^ (2 ^ max m n) ∈ N := by
    have hmem (j : ℕ) (hj : j ≤ max m n) (x : Z₂)
        (hx : (2 : Z₂) ^ max m n ∣ x) : PadicInt.toZModPow j x = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
      exact (pow_dvd_pow _ hj).trans hx
    have hg := affine_pow_mem b g (max m n)
    have hx := hsub (show coord b (g ^ (2 ^ max m n)) ∈ U ×ˢ V from
      ⟨hm _ (hmem _ (le_max_left _ _) _ hg.1), hn _ (hmem _ (le_max_right _ _) _ hg.2)⟩)
    exact hx
  apply IsPGroup.exists_card_eq
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N.toSubgroup x
  refine ⟨max m n, ?_⟩
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (hpow g)

private theorem minus_sq (x : Z₂) : qPower false x ^ 2 = 1 := by
  apply PadicInt.ext_of_toZModPow.mp
  intro m
  rw [map_pow, qPower_mod, map_one]
  simp only [powerMod, qVal, Bool.false_eq_true, if_false, Int.cast_neg, Int.cast_one]
  rw [pow_right_comm]
  simp

private def commWord {G : Type*} [Group G] (y z : G) : G := y * z * y⁻¹ * z⁻¹

private theorem commWord_second (b : Bool) (y z : AffineUp.{w} b) :
    (coord b (commWord y z)).2 = 0 := by
  simp only [commWord, coord_mul, coord_inv]
  abel

private theorem minus_comm (x y z : AffineUp.{w} false) :
    x ^ 2 * commWord y z = commWord y z * x ^ 2 := by
  apply (coord false).injective
  rw [coord_mul, coord_mul, commWord_second, qPower_zero, one_mul,
    show (coord false (x ^ 2)).2 = (coord false x).2 + (coord false x).2 by
      rw [pow_two, coord_mul], qPower_add, ← pow_two, minus_sq, one_mul]
  simp [add_comm]

private theorem three_noncomm :
    gB true 1 ^ 2 * commWord (gB true 1) (gA true 1) ≠
      commWord (gB true 1) (gA true 1) * gB true 1 ^ 2 := by
  have hc : coord true (commWord (gB true 1) (gA true 1)) = (2,0) := by
    simp [commWord, coord_mul, coord_inv, qPower_one, qPower_zero, qVal]
    norm_num
  have ht : coord true (gB true 1 ^ 2) = (0,2) := by
    simp [pow_two, coord_mul]
    norm_num
  intro he
  have hh := congrArg (coord true) he
  rw [coord_mul, coord_mul, ht, hc] at hh
  have hq : qPower true 2 = 9 := by
    have h := qPower_nat true (2 : ℕ)
    norm_num [qVal] at h
    exact h
  have h := congrArg Prod.fst hh
  norm_num [hq, qPower_zero] at h

private theorem grp_noniso : ¬ Nonempty (grp.{w} false ≃ₜ* grp.{w'} true) := by
  rintro ⟨e⟩
  let x := e.symm (gB true 1)
  let z := e.symm (gA true 1)
  have h := congrArg e (minus_comm x x z)
  apply three_noncomm
  simpa only [map_mul, map_inv, map_pow, commWord, x, z, e.apply_symm_apply] using h


section Shift

variable {R : Type*} [CommRing R] {G : ProfiniteGrp}

private def translate (g : G) (d : ℕ) : Cochains R G d →ₗ[R] Cochains R G d :=
  LocallyConstant.comapₗ R ⟨fun x i => g * x i, continuous_pi fun i =>
    continuous_const.mul (continuous_apply i)⟩

private theorem translate_apply (g : G) (d : ℕ) (f : Cochains R G d) (x : Fin (d+1) → G) :
    translate g d f x = f (fun i => g * x i) := rfl

private theorem differential_translate (g : G) (d : ℕ) (f : Cochains R G d) :
    differential R G d (translate g d f) = translate g (d+1) (differential R G d f) := by
  ext x
  simp only [translate_apply, differential_apply]

private theorem shift_fixed (g : G) {d : ℕ} {f : Cochains R G d} :
    translate g d f - f = 0 ↔ ∀ x, f (fun i => g * x i) = f x := by
  rw [sub_eq_zero]
  constructor
  · intro h x
    exact LocallyConstant.congr_fun h x
  · intro h
    ext x
    exact h x

private theorem fixed_dense {d : ℕ} (f : Cochains R G d) (E : Z₂ → G)
    (he : Continuous E) (h0 : E 0 = 1) (hadd : ∀ a b, E (a+b) = E a * E b)
    (h1 : ∀ x, f (fun i => E 1 * x i) = f x) (a : Z₂) (x : Fin (d+1) → G) :
    f (fun i => E a * x i) = f x := by
  letI : TopologicalSpace R := ⊥
  letI : DiscreteTopology R := ⟨rfl⟩
  refine PadicInt.denseRange_natCast.induction_on
    (p := fun a => f (fun i => E a * x i) = f x) a ?_ ?_
  · exact isClosed_eq (f.isLocallyConstant.continuous.comp
      (continuous_pi fun i => he.mul continuous_const)) continuous_const
  · intro k
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      have hk : E ((Nat.succ k : ℕ) : Z₂) = E 1 * E (k : Z₂) := by
        rw [Nat.cast_succ, add_comm, hadd]
      simpa only [hk, mul_assoc, h1] using ih

end Shift

private abbrev K (n : ℕ) := ZMod (2 ^ n)

private abbrev point (b : Bool) (a c : Z₂) : grp.{w} b := (coord b).symm (a,c)

private theorem continuous_gA (b : Bool) : Continuous (gA b) :=
  (coordHomeo b).symm.continuous.comp (continuous_id.prodMk continuous_const)

private theorem continuous_gB (b : Bool) : Continuous (gB b) :=
  (coordHomeo b).symm.continuous.comp (continuous_const.prodMk continuous_id)

private theorem gA_add (b : Bool) (a c : Z₂) : gA b (a+c) = gA b a * gA b c := by
  apply (coord b).injective
  simp [coord_mul, qPower_zero]

private theorem gB_add (b : Bool) (a c : Z₂) : gB b (a+c) = gB b a * gB b c := by
  apply (coord b).injective
  simp [coord_mul]

private theorem a_inv (b : Bool) (a : Z₂) : (gA b a)⁻¹ = gA b (-a) := by
  apply (coord b).injective
  simp [coord_inv, qPower_zero]

private theorem a_left (b : Bool) (z : Z₂) (x : grp.{w} b) :
    coord b (gA b z * x) = (z + (coord b x).1, (coord b x).2) := by
  simp [coord_mul, qPower_zero]

private theorem b_left (b : Bool) (z : Z₂) (x : grp.{w} b) :
    coord b (gB b z * x) =
      (qPower b z * (coord b x).1, z + (coord b x).2) := by
  simp [coord_mul]

private abbrev Rest (b : Bool) (d : ℕ) := Fin d → grp.{w} b

private def tailCoords (b : Bool) (d : ℕ) : C(Fin (d+1) → grp.{w} b, Rest.{w} b d) :=
  ⟨fun x i => (x 0)⁻¹ * x i.succ,
    continuous_pi fun i => (continuous_apply (0 : Fin (d+1))).inv.mul (continuous_apply i.succ)⟩

private theorem tail_translate (b : Bool) (d : ℕ) (g : grp.{w} b) (x : Fin (d+1) → grp.{w} b) :
    tailCoords b d (fun i => g * x i) = tailCoords b d x := by
  funext i
  change (g * x 0)⁻¹ * (g * x i.succ) = (x 0)⁻¹ * x i.succ
  group

private def tupleCoords (b : Bool) (d : ℕ) : C(Fin (d+1) → grp.{w} b, Z₂ × (Z₂ × Rest.{w} b d)) :=
  ⟨fun x => ((coord b (x 0)).1, (coord b (x 0)).2, tailCoords b d x),
    ((coordHomeo b).continuous.fst.comp (continuous_apply (0 : Fin (d+1)))).prodMk
      (((coordHomeo b).continuous.snd.comp (continuous_apply (0 : Fin (d+1)))).prodMk
        (tailCoords b d).continuous)⟩

private def expandTuple (b : Bool) (d : ℕ) : C(Z₂ × (Z₂ × Rest.{w} b d), Fin (d+1) → grp.{w} b) :=
  ⟨fun x => Fin.cons (point.{w} b x.1 x.2.1) (fun i => point.{w} b x.1 x.2.1 * x.2.2 i), by
    have hp : Continuous (fun x : Z₂ × (Z₂ × Rest.{w} b d) => point.{w} b x.1 x.2.1) :=
      (coordHomeo b).symm.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [Fin.cons_zero] using hp
    · have hz : Continuous (fun x : Z₂ × (Z₂ × Rest.{w} b d) => x.2.2 i) :=
        (continuous_apply i).comp (continuous_snd.comp continuous_snd)
      change Continuous (fun x : Z₂ × (Z₂ × Rest.{w} b d) =>
        point.{w} b x.1 x.2.1 * x.2.2 i)
      exact hp.mul hz⟩

private theorem expand_pivot (b : Bool) (d : ℕ) (a c : Z₂) (z : Rest.{w} b d) :
    expandTuple b d (a,c,z) 0 = point.{w} b a c := rfl

private theorem expand_eq (b : Bool) (d : ℕ) (x : Fin (d+1) → grp.{w} b) :
    expandTuple b d (tupleCoords b d x) = x := by
  have hp : point.{w} b (coord b (x 0)).1 (coord b (x 0)).2 = x 0 :=
    (coord b).symm_apply_apply _
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact hp
  · change point.{w} b (coord b (x 0)).1 (coord b (x 0)).2 * ((x 0)⁻¹ * x i.succ) = _
    rw [hp, mul_inv_cancel_left]

private def shiftS {R : Type*} [CommRing R] (b : Bool) (d : ℕ) :
    Cochains R (grp.{w} b) d →ₗ[R] Cochains R (grp.{w} b) d :=
  translate (gA b 1)⁻¹ d - LinearMap.id

private def shiftT {R : Type*} [CommRing R] (b : Bool) (d : ℕ) :
    Cochains R (grp.{w} b) d →ₗ[R] Cochains R (grp.{w} b) d :=
  translate (gB b 1) d - LinearMap.id

private theorem shift_s_surj (b : Bool) (n d : ℕ) :
    Function.Surjective (shiftS b d : Cochains (K n) (grp.{w} b) d →ₗ[K n] _) := by
  intro f
  obtain ⟨F, hF⟩ := shift_antiderivative n (f.comap (expandTuple b d))
  let Q : C(Fin (d+1) → grp.{w} b, Z₂ × (Z₂ × Rest.{w} b d)) :=
    ⟨fun x => ((coord b (x 0)).1 + 1, (coord b (x 0)).2, tailCoords b d x),
      (((tupleCoords b d).continuous.fst).add continuous_const).prodMk
        (tupleCoords b d).continuous.snd⟩
  let W : Cochains (K n) (grp.{w} b) d := LocallyConstant.comap Q (-F)
  refine ⟨W, ?_⟩
  ext x
  change -F (Q (fun i => (gA b 1)⁻¹ * x i)) - -F (Q x) = f x
  have hw : Q (fun i => (gA b 1)⁻¹ * x i) = tupleCoords b d x := by
    change (((coord b ((gA b 1)⁻¹ * x 0)).1 + 1), _, _) = _
    rw [a_inv, a_left, tail_translate]
    change (-1 + (coord b (x 0)).1 + 1, (coord b (x 0)).2, tailCoords b d x) =
      ((coord b (x 0)).1, (coord b (x 0)).2, tailCoords b d x)
    rw [add_comm (-1), add_assoc, neg_add_cancel, add_zero]
  rw [hw, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  change F ((coord b (x 0)).1 + 1, (tupleCoords b d x).2) -
    F ((coord b (x 0)).1, (tupleCoords b d x).2) = _
  rw [hF]
  exact congrArg f (expand_eq b d x)

private theorem fixedS_all {R : Type*} [CommRing R] (b : Bool) {d : ℕ}
    {f : Cochains R (grp.{w} b) d} (h : shiftS b d f = 0) (z : Z₂) (x : Fin (d+1) → grp.{w} b) :
    f (fun i => gA b z * x i) = f x := by
  refine fixed_dense f (gA b) (continuous_gA b) rfl (gA_add b) (fun y => ?_) z x
  have hy := (shift_fixed (R := R) (G := grp.{w} b) (f := f) _).mp h (fun i => gA b 1 * y i)
  simpa only [inv_mul_cancel_left] using hy.symm

private theorem shift_t_surj (b : Bool) (n d : ℕ) (f : Cochains (K n) (grp.{w} b) d)
    (hf : shiftS b d f = 0) :
    ∃ F : Cochains (K n) (grp.{w} b) d, shiftS b d F = 0 ∧ shiftT b d F = f := by
  let M : C(Z₂ × Rest.{w} b d, Z₂ × (Z₂ × Rest.{w} b d)) :=
    ⟨fun u => (0,u), continuous_const.prodMk continuous_id⟩
  obtain ⟨F, hF⟩ := shift_antiderivative n (f.comap ((expandTuple b d).comp M))
  let Q : C(Fin (d+1) → grp.{w} b, Z₂ × Rest.{w} b d) :=
    ⟨fun x => (coord b (x 0) |>.2, tailCoords b d x), (tupleCoords b d).continuous.snd⟩
  let W : Cochains (K n) (grp.{w} b) d := LocallyConstant.comap Q F
  refine ⟨W, (shift_fixed (G := grp.{w} b) (f := W) _).mpr (fun x => ?_), ?_⟩
  · change F (Q (fun i => (gA b 1)⁻¹ * x i)) = F (Q x)
    congr 1
    change ((coord b ((gA b 1)⁻¹ * x 0)).2, tailCoords b d (fun i => (gA b 1)⁻¹ * x i)) = Q x
    rw [a_inv, a_left, tail_translate]
    rfl
  · ext x
    change F (Q (fun i => gB b 1 * x i)) - F (Q x) = f x
    have hQ : Q (fun i => gB b 1 * x i) = ((Q x).1 + 1,(Q x).2) := by
      change ((coord b (gB b 1 * x 0)).2, tailCoords b d (fun i => gB b 1 * x i)) = _
      rw [b_left, tail_translate]
      exact Prod.ext (add_comm _ _) rfl
    rw [hQ, hF]
    have hp : point.{w} b 0 (coord b (x 0)).2 = gA b (-(coord b (x 0)).1) * x 0 := by
      apply (coord b).injective
      rw [a_left, neg_add_cancel]
      exact (coord b).apply_symm_apply _
    have hx : expandTuple b d (M (Q x)) = fun i => gA b (-(coord b (x 0)).1) * x i := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hp
      · change point.{w} b 0 (coord b (x 0)).2 * ((x 0)⁻¹ * x j.succ) = _
        rw [hp, mul_assoc, mul_inv_cancel_left]
    exact (congrArg f hx).trans (fixedS_all b hf _ x)

private theorem shifts_invariant {R : Type*} [CommRing R] (b : Bool) (d : ℕ)
    (f : Cochains R (grp.{w} b) d) :
    f ∈ invariantCochains R (grp.{w} b) d ↔ shiftS b d f = 0 ∧ shiftT b d f = 0 := by
  change (∀ g x, f (fun i => g * x i) = f x) ↔ _
  change _ ↔ (translate (gA b 1)⁻¹ d f - f = 0) ∧ (translate (gB b 1) d f - f = 0)
  rw [shift_fixed, shift_fixed]
  constructor
  · intro h
    exact ⟨h _, h _⟩
  · rintro ⟨hs, ht⟩ g x
    have ha := fixedS_all b ((shift_fixed (G := grp.{w} b) (f := f) _).mpr hs) (coord b g).1
      (fun i => gB b (coord b g).2 * x i)
    have hb := fixed_dense f (gB b) (continuous_gB b) rfl (gB_add b) ht (coord b g).2 x
    have hg : gA b (coord b g).1 * gB b (coord b g).2 = g := by
      apply (coord b).injective
      rw [a_left, coord_gB, add_zero]
    rw [← hg]
    simpa only [mul_assoc] using ha.trans hb


private def normMap {R : Type*} [CommRing R] (b : Bool) (d : ℕ) :
    Cochains R (grp.{w} b) d →ₗ[R] Cochains R (grp.{w} b) d :=
  if b then LinearMap.id + translate (gA b (-1)) d + translate (gA b (-2)) d
  else -translate (gA b 1) d

private def shiftU {R : Type*} [CommRing R] (b : Bool) (d : ℕ) :
    Cochains R (grp.{w} b) d →ₗ[R] Cochains R (grp.{w} b) d :=
  (translate (gB b 1) d).comp (normMap b d) - LinearMap.id

private theorem differential_norm {R : Type*} [CommRing R] (b : Bool) (d : ℕ)
    (f : Cochains R (grp.{w} b) d) :
    differential R (grp.{w} b) d (normMap b d f) = normMap b (d+1) (differential R (grp.{w} b) d f) := by
  cases b <;> simp [normMap, differential_translate]

private theorem deltaShiftS {R : Type*} [CommRing R] (b : Bool) (d : ℕ)
    (f : Cochains R (grp.{w} b) d) :
    differential R (grp.{w} b) d (shiftS b d f) = shiftS b (d+1) (differential R (grp.{w} b) d f) := by
  simp [shiftS, differential_translate]

private theorem deltaShiftT {R : Type*} [CommRing R] (b : Bool) (d : ℕ)
    (f : Cochains R (grp.{w} b) d) :
    differential R (grp.{w} b) d (shiftT b d f) = shiftT b (d+1) (differential R (grp.{w} b) d f) := by
  simp [shiftT, differential_translate]

private theorem deltaShiftU {R : Type*} [CommRing R] (b : Bool) (d : ℕ)
    (f : Cochains R (grp.{w} b) d) :
    differential R (grp.{w} b) d (shiftU b d f) = shiftU b (d+1) (differential R (grp.{w} b) d f) := by
  simp [shiftU, differential_translate, differential_norm]

private theorem norm_telescope {R : Type*} [CommRing R] (b : Bool) (d : ℕ)
    (f : Cochains R (grp.{w} b) d) :
    normMap b d (shiftS b d f) = translate (gA b (-(qVal b : Z₂))) d f - f := by
  have hc (a c : Z₂) (x : Fin (d+1) → grp.{w} b) :
      (fun i => gA b a * (gA b c * x i)) = (fun i => gA b (a+c) * x i) := by
    simp only [gA_add, mul_assoc]
  cases b with
  | false =>
    ext x
    simp only [normMap, if_false, Bool.false_eq_true, shiftS, LinearMap.neg_apply,
      LinearMap.sub_apply, LinearMap.id_apply, LocallyConstant.sub_apply,
      LocallyConstant.neg_apply, translate_apply, a_inv, hc]
    simp [qVal, show gA false 0 = (1 : grp.{w} false) by rfl, neg_sub]
  | true =>
    ext x
    simp only [normMap, if_true, shiftS, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.id_apply, LocallyConstant.sub_apply,
      LocallyConstant.add_apply, translate_apply, a_inv, hc]
    rw [show (-1 : Z₂) + -1 = -2 by norm_num, show (-1 : Z₂) + -2 = -3 by norm_num]
    simp only [qVal, if_true, Int.cast_ofNat]
    abel

private theorem shift_square {R : Type*} [CommRing R] (b : Bool) (d : ℕ)
    (f : Cochains R (grp.{w} b) d) :
    shiftS b d (shiftT b d f) = shiftU b d (shiftS b d f) := by
  have hmul : gA b (-(qVal b : Z₂)) * gB b 1 =
      gB b 1 * (gA b 1)⁻¹ := by
    apply (coord b).injective
    rw [a_inv, a_left, b_left]
    simp [qPower_one, mul_neg]
  ext x
  change shiftS b d (shiftT b d f) x =
    translate (gB b 1) d (normMap b d (shiftS b d f)) x - shiftS b d f x
  rw [norm_telescope]
  simp only [map_sub, LocallyConstant.sub_apply, shiftS, shiftT, LinearMap.sub_apply,
    LinearMap.id_apply, translate_apply, ← mul_assoc]
  rw [hmul]

private def groupResolution (b : Bool) (n : ℕ) : GroupResolution (K n) (grp.{w} b) where
  ops :=
    { d := differential (K n) (grp.{w} b)
      h := insert (K n) (grp.{w} b) 1
      s := shiftS b
      t := shiftT b
      u := shiftU b
      c := constZero (K n) (grp.{w} b)
      ev := evalZero (K n) (grp.{w} b)
      k := if b then 2 else -2
      dd := differential_sq (K n) (grp.{w} b)
      dh := exact_positive (K n) (grp.{w} b)
      c_ev := constant_of_closed (K n) (grp.{w} b)
      ev_c := evalZero_const (K n) (grp.{w} b)
      d_c := by
        intro r
        ext x
        simp only [differential_zero_apply]
        exact sub_self r
      s_c := fun r => (shift_fixed (f := constZero (K n) (grp.{w} b) r) _).mpr fun _ => rfl
      t_c := fun r => (shift_fixed (f := constZero (K n) (grp.{w} b) r) _).mpr fun _ => rfl
      u_c := by
        intro r
        ext x
        cases b
        · change -r - r = (-2 : K n) * r
          ring
        · change r + r + r - r = (2 : K n) * r
          ring
      ds := deltaShiftS b
      dt := deltaShiftT b
      du := deltaShiftU b
      st := shift_square b
      s_surj := shift_s_surj b n
      inv_zero := by
        intro x hs ht
        have hi := (shifts_invariant b 0 x).mpr ⟨hs,ht⟩
        ext y
        rw [differential_zero_apply]
        change (∀ g z, x (fun i => g * z i) = x z) at hi
        have he := hi (y 1 * (y 0)⁻¹) (fun _ => y 0)
        change x (fun _ => y 1) - x (fun _ => y 0) = (0 : K n)
        rw [sub_eq_zero]
        simpa [mul_assoc] using he
      t_surj := shift_t_surj b n }
  diff := fun _ => rfl
  inv := shifts_invariant b

section CupBasic

variable {R : Type*} [CommRing R] {G : ProfiniteGrp}

private theorem cup_apply {r s : ℕ} (f : Cochains R G r) (h : Cochains R G s)
    (x : Fin (r+s+1) → G) :
    cup R G f h x = f (fun i => x ⟨i, by omega⟩) *
      h (fun i => x ⟨r + i, by omega⟩) := rfl

private theorem cup_invariant {r s : ℕ} {f : Cochains R G r} {h : Cochains R G s}
    (hf : f ∈ invariantCochains R G r) (hh : h ∈ invariantCochains R G s) :
    cup R G f h ∈ invariantCochains R G (r+s) := by
  intro g x
  rw [cup_apply, cup_apply, hf, hh]

private theorem cup_zero_right {r : ℕ} (a : R) (f : Cochains R G r) :
    cup R G f (constZero R G a) = a • f := by
  ext x
  change f x * a = a * f x
  exact mul_comm _ _

private theorem cup_zero_left0 (a : R) (f : Cochains R G 0) :
    cup R G (constZero R G a) f = a • f := by
  ext x
  rw [cup_apply]
  change a * f (fun i => x ⟨0 + i, _⟩) = a * f x
  apply congrArg (fun y => a * f y)
  funext i
  exact congrArg x (Fin.ext (Nat.zero_add _))

private theorem cup_scalar_left0 (P : GroupResolution R G) (ev_eq : P.ops.ev = evalZero R G)
    (a : Cohomology R G 0) (b c : Cohomology R G 0) :
    CupProduct R G a b c ↔ c = P.zeroEquiv a • b := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,hcup⟩
    have hc : constZero R G (P.zeroEquiv a) = x.1 := by
      rw [← hx, P.zeroEquiv_mk, ev_eq]
      exact constant_of_closed R G x.1 x.2.2
    have hz' : z = P.zeroEquiv a • y := by
      apply Subtype.ext
      rw [hcup, ← hc, cup_zero_left0]
      rfl
    rw [← hz, hz', map_smul, hy]
  · intro hc
    obtain ⟨x,rfl⟩ := (coboundaries R G 0).mkQ_surjective a
    obtain ⟨y,rfl⟩ := (coboundaries R G 0).mkQ_surjective b
    let r := P.zeroEquiv ((coboundaries R G 0).mkQ x)
    refine ⟨x,y,r • y,rfl,rfl,?_,?_⟩
    · rw [map_smul]
      exact hc.symm
    · change r • y.1 = _
      dsimp only [r]
      rw [P.zeroEquiv_mk, ev_eq, ← cup_zero_left0, constant_of_closed R G x.1 x.2.2]

private theorem cup_zero_left1 (a : R) (f : Cochains R G 1) :
    cup R G (constZero R G a) f = a • f := by
  ext x
  rw [cup_apply]
  change a * f (fun i => x ⟨0 + i, _⟩) = a * f x
  apply congrArg (fun y => a * f y)
  funext i
  exact congrArg x (Fin.ext (Nat.zero_add _))

private theorem cup_scalar_left1 (P : GroupResolution R G) (ev_eq : P.ops.ev = evalZero R G)
    (a : Cohomology R G 0) (b c : Cohomology R G 1) :
    CupProduct R G a b c ↔ c = P.zeroEquiv a • b := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,hcup⟩
    have hc : constZero R G (P.zeroEquiv a) = x.1 := by
      rw [← hx, P.zeroEquiv_mk, ev_eq]
      exact constant_of_closed R G x.1 x.2.2
    have hz' : z = P.zeroEquiv a • y := by
      apply Subtype.ext
      rw [hcup, ← hc, cup_zero_left1]
      rfl
    rw [← hz, hz', map_smul, hy]
  · intro hc
    obtain ⟨x,rfl⟩ := (coboundaries R G 0).mkQ_surjective a
    obtain ⟨y,rfl⟩ := (coboundaries R G 1).mkQ_surjective b
    let r := P.zeroEquiv ((coboundaries R G 0).mkQ x)
    refine ⟨x,y,r • y,rfl,rfl,?_,?_⟩
    · rw [map_smul]
      exact hc.symm
    · change r • y.1 = _
      dsimp only [r]
      rw [P.zeroEquiv_mk, ev_eq, ← cup_zero_left1, constant_of_closed R G x.1 x.2.2]

private theorem cup_zero_left2 (a : R) (f : Cochains R G 2) :
    cup R G (constZero R G a) f = a • f := by
  ext x
  rw [cup_apply]
  change a * f (fun i => x ⟨0 + i, _⟩) = a * f x
  apply congrArg (fun y => a * f y)
  funext i
  exact congrArg x (Fin.ext (Nat.zero_add _))

private theorem cup_scalar_left2 (P : GroupResolution R G) (ev_eq : P.ops.ev = evalZero R G)
    (a : Cohomology R G 0) (b c : Cohomology R G 2) :
    CupProduct R G a b c ↔ c = P.zeroEquiv a • b := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,hcup⟩
    have hc : constZero R G (P.zeroEquiv a) = x.1 := by
      rw [← hx, P.zeroEquiv_mk, ev_eq]
      exact constant_of_closed R G x.1 x.2.2
    have hz' : z = P.zeroEquiv a • y := by
      apply Subtype.ext
      rw [hcup, ← hc, cup_zero_left2]
      rfl
    rw [← hz, hz', map_smul, hy]
  · intro hc
    obtain ⟨x,rfl⟩ := (coboundaries R G 0).mkQ_surjective a
    obtain ⟨y,rfl⟩ := (coboundaries R G 2).mkQ_surjective b
    let r := P.zeroEquiv ((coboundaries R G 0).mkQ x)
    refine ⟨x,y,r • y,rfl,rfl,?_,?_⟩
    · rw [map_smul]
      exact hc.symm
    · change r • y.1 = _
      dsimp only [r]
      rw [P.zeroEquiv_mk, ev_eq, ← cup_zero_left2, constant_of_closed R G x.1 x.2.2]

private theorem cup_scalar_right (P : GroupResolution R G) (ev_eq : P.ops.ev = evalZero R G) {s : ℕ}
    (a c : Cohomology R G s) (b : Cohomology R G 0) :
    CupProduct R G a b c ↔ c = P.zeroEquiv b • a := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,hcup⟩
    have hc : constZero R G (P.zeroEquiv b) = y.1 := by
      rw [← hy, P.zeroEquiv_mk, ev_eq]
      exact constant_of_closed R G y.1 y.2.2
    have hz' : z = P.zeroEquiv b • x := by
      apply Subtype.ext
      rw [hcup, ← hc, cup_zero_right]
      rfl
    rw [← hz, hz', map_smul]
    exact congrArg (P.zeroEquiv b • ·) hx
  · intro hc
    obtain ⟨x,rfl⟩ := (coboundaries R G s).mkQ_surjective a
    obtain ⟨y,rfl⟩ := (coboundaries R G 0).mkQ_surjective b
    let r := P.zeroEquiv ((coboundaries R G 0).mkQ y)
    refine ⟨x,y,r • x,rfl,rfl,?_,?_⟩
    · rw [map_smul]
      exact hc.symm
    · change r • x.1 = _
      dsimp only [r]
      rw [P.zeroEquiv_mk, ev_eq, ← cup_zero_right, constant_of_closed R G y.1 y.2.2]


private theorem cupLeibniz01 (f : Cochains R G 0) (h : Cochains R G 1) :
    differential R G 1 (cup R G f h) =
      cup R G (differential R G 0 f) h +
        (-1 : R) ^ 0 • cup R G f (differential R G 1 h) := by
  ext x
  let F : G → R := fun g0 =>
    f ![g0]
  let H : G → G → R := fun g0 g1 =>
    h ![g0, g1]
  have hf (v : Fin 1 → G) : f v = F (v 0) := by
    congr 1
    funext i
    fin_cases i <;> rfl
  have hh (v : Fin 2 → G) : h v = H (v 0) (v 1) := by
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [LocallyConstant.add_apply, LocallyConstant.smul_apply, smul_eq_mul,
    differential_apply, cup_apply, Fin.sum_univ_succ, Fin.sum_univ_one, hf, hh]
  norm_num [Fin.succAbove, Fin.castSucc, Fin.lt_def, Fin.succ, Fin.castAdd, Fin.castLE]
  ring

private theorem cupLeibniz11 (f : Cochains R G 1) (h : Cochains R G 1) :
    differential R G 2 (cup R G f h) =
      cup R G (differential R G 1 f) h +
        (-1 : R) ^ 1 • cup R G f (differential R G 1 h) := by
  ext x
  let F : G → G → R := fun g0 g1 =>
    f ![g0, g1]
  let H : G → G → R := fun g0 g1 =>
    h ![g0, g1]
  have hf (v : Fin 2 → G) : f v = F (v 0) (v 1) := by
    congr 1
    funext i
    fin_cases i <;> rfl
  have hh (v : Fin 2 → G) : h v = H (v 0) (v 1) := by
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [LocallyConstant.add_apply, LocallyConstant.smul_apply, smul_eq_mul,
    differential_apply, cup_apply, Fin.sum_univ_succ, Fin.sum_univ_one, hf, hh]
  norm_num [Fin.succAbove, Fin.castSucc, Fin.lt_def, Fin.succ, Fin.castAdd, Fin.castLE]
  ring

private theorem cupLeibniz12 (f : Cochains R G 1) (h : Cochains R G 2) :
    differential R G 3 (cup R G f h) =
      cup R G (differential R G 1 f) h +
        (-1 : R) ^ 1 • cup R G f (differential R G 2 h) := by
  ext x
  let F : G → G → R := fun g0 g1 =>
    f ![g0, g1]
  let H : G → G → G → R := fun g0 g1 g2 =>
    h ![g0, g1, g2]
  have hf (v : Fin 2 → G) : f v = F (v 0) (v 1) := by
    congr 1
    funext i
    fin_cases i <;> rfl
  have hh (v : Fin 3 → G) : h v = H (v 0) (v 1) (v 2) := by
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [LocallyConstant.add_apply, LocallyConstant.smul_apply, smul_eq_mul,
    differential_apply, cup_apply, Fin.sum_univ_succ, Fin.sum_univ_one, hf, hh]
  norm_num [Fin.succAbove, Fin.castSucc, Fin.lt_def, Fin.succ, Fin.castAdd, Fin.castLE]
  ring

private theorem cupLeibniz21 (f : Cochains R G 2) (h : Cochains R G 1) :
    differential R G 3 (cup R G f h) =
      cup R G (differential R G 2 f) h +
        (-1 : R) ^ 2 • cup R G f (differential R G 1 h) := by
  ext x
  let F : G → G → G → R := fun g0 g1 g2 =>
    f ![g0, g1, g2]
  let H : G → G → R := fun g0 g1 =>
    h ![g0, g1]
  have hf (v : Fin 3 → G) : f v = F (v 0) (v 1) (v 2) := by
    congr 1
    funext i
    fin_cases i <;> rfl
  have hh (v : Fin 2 → G) : h v = H (v 0) (v 1) := by
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [LocallyConstant.add_apply, LocallyConstant.smul_apply, smul_eq_mul,
    differential_apply, cup_apply, Fin.sum_univ_succ, Fin.sum_univ_one, hf, hh]
  norm_num [Fin.succAbove, Fin.castSucc, Fin.lt_def, Fin.succ, Fin.castAdd, Fin.castLE]
  ring

private theorem cupLeibniz22 (f : Cochains R G 2) (h : Cochains R G 2) :
    differential R G 4 (cup R G f h) =
      cup R G (differential R G 2 f) h +
        (-1 : R) ^ 2 • cup R G f (differential R G 2 h) := by
  ext x
  let F : G → G → G → R := fun g0 g1 g2 =>
    f ![g0, g1, g2]
  let H : G → G → G → R := fun g0 g1 g2 =>
    h ![g0, g1, g2]
  have hf (v : Fin 3 → G) : f v = F (v 0) (v 1) (v 2) := by
    congr 1
    funext i
    fin_cases i <;> rfl
  have hh (v : Fin 3 → G) : h v = H (v 0) (v 1) (v 2) := by
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [LocallyConstant.add_apply, LocallyConstant.smul_apply, smul_eq_mul,
    differential_apply, cup_apply, Fin.sum_univ_succ, Fin.sum_univ_one, hf, hh]
  norm_num [Fin.succAbove, Fin.castSucc, Fin.lt_def, Fin.succ, Fin.castAdd, Fin.castLE]
  ring

end CupBasic

private def twice (R : Type*) [CommRing R] : R →ₗ[R] R :=
  (2 : R) • LinearMap.id

private theorem commonTargetOne (n : ℕ) (b : Bool) :
    (groupResolution.{w} b n).ops.targetOne = (twice (K n)).ker.prod ⊤ := by
  ext ⟨x,y⟩
  rw [(groupResolution b n).ops.mem_targetOne]
  cases b <;> simp [twice, groupResolution, LinearMap.mem_ker, smul_eq_mul, neg_mul]

private theorem commonTargetTwo (n : ℕ) (b : Bool) :
    (groupResolution.{w} b n).ops.targetTwo = (twice (K n)).range := by
  cases b
  · ext x
    change (∃ r : K n, (-2 : K n) * r = x) ↔ (∃ r : K n, 2 * r = x)
    constructor <;> rintro ⟨r, hr⟩ <;> exact ⟨-r, by simpa [mul_neg, neg_mul] using hr⟩
  · rfl

private noncomputable def oneCommon (b : Bool) (n : ℕ) :
    Cohomology (K n) (grp.{w} b) 1 ≃ₗ[K n] ((twice (K n)).ker.prod (⊤ : Submodule (K n) (K n))) :=
  (groupResolution.{w} b n).oneEquiv.trans (LinearEquiv.ofEq _ _ (commonTargetOne n b))

private noncomputable def twoCommon (b : Bool) (n : ℕ) :
    Cohomology (K n) (grp.{w} b) 2 ≃ₗ[K n] (K n ⧸ (twice (K n)).range) :=
  (groupResolution.{w} b n).twoEquiv.trans
    (Submodule.quotEquivOfEq _ _ (commonTargetTwo n b))

private theorem shiftU_at_identity {R : Type*} [CommRing R] (b : Bool)
    (f : Cochains R (grp.{w} b) 0) (B C : R)
    (hs : shiftS b 0 f = constZero R (grp.{w} b) B)
    (ht : shiftT b 0 f = constZero R (grp.{w} b) C) :
    evalZero R (grp.{w} b) (shiftU b 0 f) =
      if b then (B+C) + 2 * (f (fun _ => 1) + B + C)
      else (B+C) + 2 * (-f (fun _ => 1) - C) := by
  have hs' (x : grp.{w} b) :
      f (fun _ => (gA b 1)⁻¹ * x) = f (fun _ => x) + B := by
    have hf := LocallyConstant.congr_fun hs (fun _ => x)
    change f (fun _ => (gA b 1)⁻¹ * x) - f (fun _ => x) = B at hf
    exact sub_eq_iff_eq_add'.mp hf
  have ht' : f (fun _ => gB b 1) = f (fun _ => 1) + C := by
    have hf := LocallyConstant.congr_fun ht (fun _ => 1)
    change f (fun _ => gB b 1 * 1) - f (fun _ => 1) = C at hf
    exact sub_eq_iff_eq_add'.mp (by simpa only [mul_one] using hf)
  cases b
  · have hh := hs' (gA false 1 * gB false 1)
    rw [inv_mul_cancel_left] at hh
    change -f (fun _ => gA false 1 * (gB false 1 * 1)) - f (fun _ => 1) = _
    rw [mul_one, eq_sub_of_add_eq hh.symm, ht']
    simp only [Bool.false_eq_true, if_false]
    ring
  · have ha : gA true (-2) = (gA true 1)⁻¹ * (gA true 1)⁻¹ := by
      rw [a_inv, ← gA_add]
      norm_num
    change f (fun _ => gB true 1 * 1) +
      f (fun _ => gA true (-1) * (gB true 1 * 1)) +
      f (fun _ => gA true (-2) * (gB true 1 * 1)) - f (fun _ => 1) = _
    rw [mul_one, ha, ← a_inv, mul_assoc]
    have h₁ := hs' (gB true 1)
    have h₂ := hs' ((gA true 1)⁻¹ * gB true 1)
    rw [h₂, h₁, ht']
    simp only [if_true]
    ring

private theorem translate_cup_primitive {R : Type*} [CommRing R] {G : ProfiniteGrp}
    (g : G) (a : Cochains R G 0) (h : Cochains R G 1) (B : R)
    (hInv : h ∈ invariantCochains R G 1) (hshift : translate g 0 a - a = constZero R G B) :
    translate g 1 (cup R G a h) - cup R G a h = B • h := by
  ext x
  simp only [LocallyConstant.sub_apply, translate_apply, cup_apply]
  have hh : h (fun i => g * x ⟨0 + i, by omega⟩) = h x := by
    have hx : (fun i : Fin 2 => x ⟨0 + i, by omega⟩) = x := by
      funext i
      congr 1
      exact Fin.ext (Nat.zero_add _)
    exact (hInv g _).trans (congrArg h hx)
  have h₀ : h (fun i => x ⟨0+i, by omega⟩) = h x := by
    congr 1
    funext i
    congr 1
    exact Fin.ext (Nat.zero_add _)
  rw [hh, h₀, ← sub_mul]
  have he := LocallyConstant.congr_fun hshift (fun i : Fin 1 => x ⟨i, by omega⟩)
  change a (fun i : Fin 1 => g * x ⟨i, by omega⟩) -
    a (fun i : Fin 1 => x ⟨i, by omega⟩) = B at he
  rw [he]
  rfl


private theorem cup_cochain_zero_left {R : Type*} [CommRing R] {G : ProfiniteGrp}
    {r s : ℕ} (b : Cochains R G s) :
    cup R G (0 : Cochains R G r) b = 0 := by
  ext x
  simp [cup_apply]

private theorem cup_cochain_zero_right {R : Type*} [CommRing R] {G : ProfiniteGrp}
    {r s : ℕ} (a : Cochains R G r) :
    cup R G a (0 : Cochains R G s) = 0 := by
  ext x
  simp [cup_apply]

private theorem cup_coordinate (b : Bool) (n : ℕ)
    (x y : cocycles (K n) (grp.{w} b) 1)
    (z : cocycles (K n) (grp.{w} b) 2)
    (hz : z.1 = cup (K n) (grp.{w} b) x.1 y.1) :
    let P := groupResolution.{w} b n
    let v := P.ops.coordOne x.1
    let w := P.ops.coordOne y.1
    twoCommon b n ((coboundaries (K n) (grp.{w} b) 2).mkQ z) =
      (twice (K n)).range.mkQ (v.2 * w.1 - v.1 * (w.1 + w.2)) := by
  let P := groupResolution.{w} b n
  let L := P.ops
  let a := L.h 0 x.1
  let c := L.h 0 y.1
  let v := L.coordOne x.1
  let u := L.coordOne y.1
  obtain ⟨dx, sx, tx⟩ := P.cycle_iff.mp x.2
  obtain ⟨dy, sy, ty⟩ := P.cycle_iff.mp y.2
  obtain ⟨dz, sz, tz⟩ := P.cycle_iff.mp z.2
  have ha : L.d 0 a = x.1 := L.dh _ _ dx
  have hc : L.d 0 c = y.1 := L.dh _ _ dy
  have av : v = (L.ev (L.s 0 a), L.ev (L.t 0 a)) := L.coordOne_primitive ha dx
  have cu : u = (L.ev (L.s 0 c), L.ev (L.t 0 c)) := L.coordOne_primitive hc dy
  have as' : L.s 0 a = L.c v.1 := by
    rw [av]
    exact (L.c_ev _ (by rw [L.ds, ha, sx])).symm
  have at' : L.t 0 a = L.c v.2 := by
    rw [av]
    exact (L.c_ev _ (by rw [L.dt, ha, tx])).symm
  have cs : L.s 0 c = L.c u.1 := by
    rw [cu]
    exact (L.c_ev _ (by rw [L.ds, hc, sy])).symm
  have ct : L.t 0 c = L.c u.2 := by
    rw [cu]
    exact (L.c_ev _ (by rw [L.dt, hc, ty])).symm
  let A := cup (K n) (grp.{w} b) a y.1
  have hA : L.d 1 A = z.1 := by
    change differential (K n) (grp.{w} b) 1 A = z.1
    dsimp only [A]
    rw [cupLeibniz01, hz]
    change cup _ _ (L.d 0 a) _ + _ • cup _ _ a (L.d 1 y.1) = _
    rw [ha, dy, cup_cochain_zero_right, smul_zero, add_zero]
  have hAs : L.d 0 (v.1 • c) = L.s 1 A := by
    rw [map_smul, hc]
    exact (translate_cup_primitive _ a y.1 v.1 y.2.1 as').symm
  have hAt : L.d 0 (v.2 • c) = L.t 1 A := by
    rw [map_smul, hc]
    exact (translate_cup_primitive _ a y.1 v.2 y.2.1 at').symm
  change twoCommon b n ((coboundaries (K n) (grp.{w} b) 2).mkQ z) =
      (twice (K n)).range.mkQ (v.2 * u.1 - v.1 * (u.1 + u.2))
  unfold twoCommon
  rw [LinearEquiv.trans_apply, P.twoEquiv_mk, L.coordTwo_primitive hA hAs hAt dz sz tz]
  change (Submodule.quotEquivOfEq _ _ (commonTargetTwo n b))
    (Submodule.Quotient.mk (L.ev (L.s 0 (v.2 • c) - L.u 0 (v.1 • c)))) = _
  rw [Submodule.quotEquivOfEq_mk]
  change (twice (K n)).range.mkQ _ = _
  simp only [map_sub, map_smul, cs, L.ev_c]
  have hu := shiftU_at_identity b c u.1 u.2 cs ct
  change L.ev (L.u 0 c) = _ at hu
  have hU : (twice (K n)).range.mkQ (L.ev (L.u 0 c)) =
      (twice (K n)).range.mkQ (u.1 + u.2) := by
    simp only [hu]
    cases b <;> simp only [if_true, if_false, Bool.false_eq_true, map_add] <;>
      rw [add_eq_left] <;>
      apply (Submodule.Quotient.mk_eq_zero _).mpr <;>
      exact ⟨_, rfl⟩
  rw [hU, ← smul_eq_mul v.2 u.1, ← smul_eq_mul v.1 (u.1 + u.2), map_smul, map_smul]


private abbrev Common (n : ℕ) : ℕ → Type
  | 0 => K n
  | 1 => (twice (K n)).ker.prod (⊤ : Submodule (K n) (K n))
  | 2 => K n ⧸ (twice (K n)).range
  | _+3 => (⊥ : Submodule (K n) (K n))

local instance (n d : ℕ) : AddCommGroup (Common n d) := by
  rcases d with _ | _ | _ | d <;> unfold Common <;> infer_instance

local instance (n d : ℕ) : Module (K n) (Common n d) := by
  rcases d with _ | _ | _ | d <;> unfold Common <;> infer_instance

private noncomputable def commonEquiv (b : Bool) (n : ℕ) :
    (d : ℕ) → Cohomology (K n) (grp.{w} b) d ≃ₗ[K n] Common n d
  | 0 => (groupResolution.{w} b n).zeroEquiv
  | 1 => oneCommon b n
  | 2 => twoCommon b n
  | d+3 =>
    letI := (groupResolution.{w} b n).highSubsingleton d
    letI : Subsingleton (Common n (d+3)) :=
      inferInstanceAs (Subsingleton (⊥ : Submodule (K n) (K n)))
    LinearEquiv.ofSubsingleton _ _

private theorem oneCommon_mk (b : Bool) (n : ℕ) (x : cocycles (K n) (grp.{w} b) 1) :
    (oneCommon b n ((coboundaries (K n) (grp.{w} b) 1).mkQ x)).1 =
      (groupResolution.{w} b n).ops.coordOne x.1 := by
  simpa only [oneCommon, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply] using
    (groupResolution.{w} b n).oneEquiv_mk x

private theorem cup_graph11 (b : Bool) (n : ℕ)
    (x y : Cohomology (K n) (grp.{w} b) 1) (z : Cohomology (K n) (grp.{w} b) 2) :
    CupProduct (K n) (grp.{w} b) x y z ↔
    let v := (oneCommon b n x).1
    let u := (oneCommon b n y).1
    twoCommon b n z = (twice (K n)).range.mkQ (v.2 * u.1 - v.1 * (u.1 + u.2)) := by
  constructor
  · rintro ⟨a,c,k,rfl,rfl,rfl,hk⟩
    simpa only [oneCommon_mk] using cup_coordinate b n a c k hk
  · intro h
    obtain ⟨a,rfl⟩ := (coboundaries (K n) (grp.{w} b) 1).mkQ_surjective x
    obtain ⟨c,rfl⟩ := (coboundaries (K n) (grp.{w} b) 1).mkQ_surjective y
    let k : cocycles (K n) (grp.{w} b) 2 :=
      ⟨cup (K n) (grp.{w} b) a.1 c.1, cup_invariant a.2.1 c.2.1, by
        change differential _ _ _ _ = 0
        rw [cupLeibniz11, (show differential _ _ _ a.1 = 0 from a.2.2),
          (show differential _ _ _ c.1 = 0 from c.2.2)]
        simp [cup_cochain_zero_left, cup_cochain_zero_right]⟩
    refine ⟨a,c,k,rfl,rfl, (twoCommon b n).injective ?_,rfl⟩
    rw [cup_coordinate b n a c k rfl]
    simpa only [oneCommon_mk] using h.symm

private theorem cup_zero_in_left {R : Type*} [CommRing R] {G : ProfiniteGrp}
    (r s : ℕ) (y : Cohomology R G s) :
    CupProduct R G (0 : Cohomology R G r) y (0 : Cohomology R G (r+s)) := by
  obtain ⟨v,rfl⟩ := (coboundaries R G s).mkQ_surjective y
  exact ⟨0,v,0,map_zero _,rfl,map_zero _,by simp [cup_cochain_zero_left, cup_cochain_zero_right]⟩

private theorem cup_zero_in_right {R : Type*} [CommRing R] {G : ProfiniteGrp}
    (r s : ℕ) (x : Cohomology R G r) :
    CupProduct R G x (0 : Cohomology R G s) (0 : Cohomology R G (r+s)) := by
  obtain ⟨v,rfl⟩ := (coboundaries R G r).mkQ_surjective x
  exact ⟨v,0,0,rfl,map_zero _,map_zero _,by simp [cup_cochain_zero_left, cup_cochain_zero_right]⟩

private theorem highSub {R : Type*} [CommRing R] {G : ProfiniteGrp}
    (P : GroupResolution R G) (d : ℕ) (hd : 3 ≤ d) :
    Subsingleton (Cohomology R G d) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm]
  exact P.highSubsingleton j

private theorem cup_high_left {R : Type*} [CommRing R] {G : ProfiniteGrp}
    (P : GroupResolution R G) (r s : ℕ) (hr : 3 ≤ r)
    (x : Cohomology R G r) (y : Cohomology R G s) (z : Cohomology R G (r+s)) :
    CupProduct R G x y z := by
  letI := highSub P r hr
  letI := highSub P (r+s) (by omega)
  rw [Subsingleton.elim x 0, Subsingleton.elim z 0]
  exact cup_zero_in_left r s y

private theorem cup_high_right {R : Type*} [CommRing R] {G : ProfiniteGrp}
    (P : GroupResolution R G) (r s : ℕ) (hs : 3 ≤ s)
    (x : Cohomology R G r) (y : Cohomology R G s) (z : Cohomology R G (r+s)) :
    CupProduct R G x y z := by
  letI := highSub P s hs
  letI := highSub P (r+s) (by omega)
  rw [Subsingleton.elim y 0, Subsingleton.elim z 0]
  exact cup_zero_in_right r s x

private theorem cup_high_target {R : Type*} [CommRing R] {G : ProfiniteGrp}
    (P : GroupResolution R G) (r s : ℕ) (h : 3 ≤ r+s)
    (x : Cohomology R G r) (y : Cohomology R G s) (z : Cohomology R G (r+s))
    (closed : ∀ (a : cocycles R G r) (b : cocycles R G s),
      differential R G (r+s) (cup R G a.1 b.1) = 0) :
    CupProduct R G x y z := by
  letI := highSub P (r+s) h
  obtain ⟨a,rfl⟩ := (coboundaries R G r).mkQ_surjective x
  obtain ⟨b,rfl⟩ := (coboundaries R G s).mkQ_surjective y
  exact ⟨a,b,⟨_,cup_invariant a.2.1 b.2.1,closed a b⟩,rfl,rfl,Subsingleton.elim _ _,rfl⟩

private theorem grp_cohomology (n : ℕ) :
    IsomorphicCohomology (K n) (grp.{w} false) (grp.{w'} true) := by
  let P := groupResolution.{w} false n
  let Q := groupResolution.{w'} true n
  let e : ∀ d, Cohomology (K n) (grp.{w} false) d ≃ₗ[K n] Cohomology (K n) (grp.{w'} true) d :=
    fun d => (commonEquiv false n d).trans (commonEquiv true n d).symm
  have he (d : ℕ) (x : Cohomology (K n) (grp.{w} false) d) :
      commonEquiv true n d (e d x) = commonEquiv false n d x :=
    (commonEquiv true n d).apply_symm_apply _
  refine ⟨e, ?_⟩
  intro r s x y z
  by_cases hr : 3 ≤ r
  · exact iff_of_true (cup_high_left P r s hr x y z) (cup_high_left Q r s hr _ _ _)
  by_cases hs : 3 ≤ s
  · exact iff_of_true (cup_high_right P r s hs x y z) (cup_high_right Q r s hs _ _ _)
  interval_cases r <;> interval_cases s
  · rw [cup_scalar_left0 P rfl, cup_scalar_left0 Q rfl]
    have h0 := he 0 x
    change Q.zeroEquiv (e 0 x) = P.zeroEquiv x at h0
    rw [h0, ← map_smul (e 0), (e 0).injective.eq_iff]
  · rw [cup_scalar_left1 P rfl, cup_scalar_left1 Q rfl]
    have h0 := he 0 x
    change Q.zeroEquiv (e 0 x) = P.zeroEquiv x at h0
    rw [h0, ← map_smul (e 1), (e 1).injective.eq_iff]
  · rw [cup_scalar_left2 P rfl, cup_scalar_left2 Q rfl]
    have h0 := he 0 x
    change Q.zeroEquiv (e 0 x) = P.zeroEquiv x at h0
    rw [h0, ← map_smul (e 2), (e 2).injective.eq_iff]
  · rw [cup_scalar_right P rfl, cup_scalar_right Q rfl]
    have h0 := he 0 y
    change Q.zeroEquiv (e 0 y) = P.zeroEquiv y at h0
    rw [h0, ← map_smul (e 1), (e 1).injective.eq_iff]
  · rw [cup_graph11, cup_graph11]
    have hx := he 1 x
    have hy := he 1 y
    have hz := he 2 z
    change oneCommon true n (e 1 x) = oneCommon false n x at hx
    change oneCommon true n (e 1 y) = oneCommon false n y at hy
    change twoCommon true n (e 2 z) = twoCommon false n z at hz
    simp only [hx, hy, hz]
  · refine iff_of_true (cup_high_target P 1 2 (by decide) _ _ _ ?_)
      (cup_high_target Q 1 2 (by decide) _ _ _ ?_)
    all_goals
      intro a b
      rw [cupLeibniz12, (show differential _ _ _ a.1 = 0 from a.2.2),
        (show differential _ _ _ b.1 = 0 from b.2.2)]
      simp [cup_cochain_zero_left, cup_cochain_zero_right]
  · rw [cup_scalar_right P rfl, cup_scalar_right Q rfl]
    have h0 := he 0 y
    change Q.zeroEquiv (e 0 y) = P.zeroEquiv y at h0
    rw [h0, ← map_smul (e 2), (e 2).injective.eq_iff]
  · refine iff_of_true (cup_high_target P 2 1 (by decide) _ _ _ ?_)
      (cup_high_target Q 2 1 (by decide) _ _ _ ?_)
    all_goals
      intro a b
      rw [cupLeibniz21, (show differential _ _ _ a.1 = 0 from a.2.2),
        (show differential _ _ _ b.1 = 0 from b.2.2)]
      simp [cup_cochain_zero_left, cup_cochain_zero_right]
  · refine iff_of_true (cup_high_target P 2 2 (by decide) _ _ _ ?_)
      (cup_high_target Q 2 2 (by decide) _ _ _ ?_)
    all_goals
      intro a b
      rw [cupLeibniz22, (show differential _ _ _ a.1 = 0 from a.2.2),
        (show differential _ _ _ b.1 = 0 from b.2.2)]
      simp [cup_cochain_zero_left, cup_cochain_zero_right]

end

end OMA.Mo504072

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504072.main) := by
  intro h
  exact OMA.Mo504072.grp_noniso
    (h 2 Nat.prime_two _ _ (OMA.Mo504072.grp_isProP false) (OMA.Mo504072.grp_isProP true)
      (fun n _ => OMA.Mo504072.grp_cohomology n))
