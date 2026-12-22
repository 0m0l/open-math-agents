import OMAStatements.S_mo_451766
import Mathlib.Algebra.DirectSum.Module
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.IntUnitsPower
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.CWComplex.Classical.Subcomplex
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.LocallyContractible

-- Problem: Homology functors and weak cofibers
-- Upstream: formal-conjectures statements/mo-451766.lean:0 (declaration OMA.S_mo_451766.main)
-- Credit: @bigfish170 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_451766_Proof

open OMA.S_mo_451766
open Topology Metric Set Function
open scoped unitInterval

/-! ## Section A: The functor h(Z) = H₁(Z; 𝔽₂) and ZMod 2 linear algebra -/

noncomputable section SectionA

local instance zmod2_prime_fact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

abbrev Pi1 (Z : Space) := FundamentalGroup Z.carrier Z.pt

def sqSubgroup (Z : Space) : Subgroup (Pi1 Z) :=
  Subgroup.closure { x | ∃ g : Pi1 Z, g * g = x }

instance sqSubgroup_normal (Z : Space) : (sqSubgroup Z).Normal where
  conj_mem n hn g := by
    induction hn using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨h, rfl⟩
      have heq : g * (h * h) * g⁻¹ = (g * h * g⁻¹) * (g * h * g⁻¹) := by group
      rw [heq]
      exact Subgroup.subset_closure ⟨g * h * g⁻¹, rfl⟩
    | one =>
      simpa using Subgroup.one_mem (sqSubgroup Z)
    | mul x y _ _ hx hy =>
      have heq : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
      rw [heq]
      exact Subgroup.mul_mem _ hx hy
    | inv x _ hx =>
      have heq : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
      rw [heq]
      exact Subgroup.inv_mem _ hx

abbrev H1Quot (Z : Space) := Pi1 Z ⧸ sqSubgroup Z

lemma h1Quot_mul_self (Z : Space) (x : H1Quot Z) : x * x = 1 := by
  refine QuotientGroup.induction_on x fun g => ?_
  rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
  exact Subgroup.subset_closure ⟨g, rfl⟩

lemma h1Quot_inv_eq_self (Z : Space) (x : H1Quot Z) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_right (h1Quot_mul_self Z x)

lemma h1Quot_mul_comm (Z : Space) (a b : H1Quot Z) : a * b = b * a := by
  rw [← h1Quot_inv_eq_self Z (a * b), mul_inv_rev, h1Quot_inv_eq_self, h1Quot_inv_eq_self]

def H1Obj (Z : Space) : Type := Additive (H1Quot Z)

noncomputable instance (Z : Space) : AddCommGroup (H1Obj Z) :=
  letI : CommGroup (H1Quot Z) :=
    { (inferInstance : Group (H1Quot Z)) with
      mul_comm := h1Quot_mul_comm Z }
  inferInstanceAs (AddCommGroup (Additive (H1Quot Z)))

def h1Mk {Z : Space} (g : Pi1 Z) : H1Obj Z := Additive.ofMul (QuotientGroup.mk g)

lemma h1Mk_surjective (Z : Space) : Function.Surjective (@h1Mk Z) := fun x =>
  let ⟨g, hg⟩ := QuotientGroup.mk_surjective x.toMul
  ⟨g, by rw [h1Mk, hg]; rfl⟩

lemma h1Mk_mul {Z : Space} (g₁ g₂ : Pi1 Z) : h1Mk (g₁ * g₂) = h1Mk g₁ + h1Mk g₂ := rfl

lemma h1Mk_one (Z : Space) : h1Mk (1 : Pi1 Z) = 0 := rfl

lemma h1Obj_add_self (Z : Space) (x : H1Obj Z) : x + x = 0 :=
  Additive.toMul.injective (h1Quot_mul_self Z x.toMul)

noncomputable instance (Z : Space) : Module (ZMod 2) (H1Obj Z) where
  smul a x := if a = 0 then 0 else x
  one_smul x := if_neg one_ne_zero
  mul_smul a b x := by
    change (if a * b = 0 then (0 : H1Obj Z) else x) =
      if a = 0 then 0 else if b = 0 then 0 else x
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      simp [one_ne_zero]
  smul_zero a := by
    change (if a = 0 then (0 : H1Obj Z) else 0) = 0
    split_ifs <;> rfl
  smul_add a x y := by
    change (if a = 0 then (0 : H1Obj Z) else x + y) =
      (if a = 0 then 0 else x) + (if a = 0 then 0 else y)
    split_ifs <;> simp
  add_smul a b x := by
    change (if a + b = 0 then (0 : H1Obj Z) else x) =
      (if a = 0 then 0 else x) + (if b = 0 then 0 else x)
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
    · simp
    · simp [one_ne_zero]
    · simp [one_ne_zero]
    · rw [if_pos (by decide), if_neg one_ne_zero, h1Obj_add_self]
  zero_smul x := if_pos rfl

def pi1Map {U V : Space} (f : Based U V) : Pi1 U →* Pi1 V :=
  FundamentalGroup.mapOfEq f.toMap f.fixed

lemma pi1Map_id (U : Space) : pi1Map (identity U) = MonoidHom.id (Pi1 U) := by
  ext p
  simp only [pi1Map, identity, FundamentalGroup.mapOfEq_apply, MonoidHom.id_apply]
  have hmap : Path.Homotopic.Quotient.map p (ContinuousMap.id U.carrier) = p := by
    induction p using Path.Homotopic.Quotient.ind with
    | _ γ =>
      rw [← Path.Homotopic.Quotient.mk_map]
      rfl
  rw [hmap]
  exact Path.Homotopic.Quotient.cast_rfl_rfl p

lemma pi1Map_comp {U V W : Space} (f : Based U V) (g : Based V W) :
    pi1Map (thenMap f g) = (pi1Map g).comp (pi1Map f) := by
  ext p
  simp only [pi1Map, thenMap, FundamentalGroup.mapOfEq_apply, MonoidHom.comp_apply]
  rw [Path.Homotopic.Quotient.map_cast, Path.Homotopic.Quotient.cast_cast,
    ← Path.Homotopic.Quotient.map_comp]

lemma pi1Map_congr {U V : Space} (f g : Based U V) (h : same f g) : pi1Map f = pi1Map g := by
  ext p
  rcases h with ⟨H⟩
  simp only [pi1Map, FundamentalGroup.mapOfEq_apply]
  induction p using Path.Homotopic.Quotient.ind with
  | _ γ =>
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_cast,
      Path.Homotopic.Quotient.eq]
    refine ⟨{
      toFun := fun ts => H (ts.1, γ ts.2)
      continuous_toFun := H.continuous.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd))
      map_zero_left := fun s => H.apply_zero (γ s)
      map_one_left := fun s => H.apply_one (γ s)
      prop' := fun t s hs => by
        rcases hs with rfl | rfl
        · simpa [γ.source, f.fixed] using H.prop t U.pt rfl
        · simpa [γ.target, f.fixed] using H.prop t U.pt rfl
    }⟩

noncomputable def h1QuotMap {U V : Space} (f : Based U V) : H1Quot U →* H1Quot V :=
  QuotientGroup.map (sqSubgroup U) (sqSubgroup V) (pi1Map f)
    ((Subgroup.closure_le _).2 fun _ ⟨g, hg⟩ => by
      subst hg
      change pi1Map f (g * g) ∈ sqSubgroup V
      rw [map_mul]
      exact Subgroup.subset_closure ⟨pi1Map f g, rfl⟩)

noncomputable def H1Map {U V : Space} (f : Based U V) : H1Obj U →+ H1Obj V where
  toFun x := Additive.ofMul (h1QuotMap f x.toMul)
  map_zero' := by
    change Additive.ofMul (h1QuotMap f 1) = 0
    rw [map_one]
    rfl
  map_add' x y := by
    change Additive.ofMul (h1QuotMap f (x.toMul * y.toMul)) =
      Additive.ofMul (h1QuotMap f x.toMul) + Additive.ofMul (h1QuotMap f y.toMul)
    rw [map_mul]
    rfl

@[simp]
lemma H1Map_h1Mk {U V : Space} (f : Based U V) (g : Pi1 U) :
    H1Map f (h1Mk g) = h1Mk (pi1Map f g) := rfl

noncomputable def H1LinearMap {U V : Space} (f : Based U V) : H1Obj U →ₗ[ZMod 2] H1Obj V where
  toFun := H1Map f
  map_add' := (H1Map f).map_add'
  map_smul' a x := by
    change H1Map f (if a = 0 then 0 else x) = if a = 0 then 0 else H1Map f x
    rcases zmod2_cases a with rfl | rfl <;> simp

lemma H1Map_id (U : Space) : H1Map (identity U) = AddMonoidHom.id (H1Obj U) := by
  ext x
  rcases h1Mk_surjective U x with ⟨g, rfl⟩
  change Additive.ofMul (h1QuotMap (identity U) (QuotientGroup.mk g)) = h1Mk g
  simp only [h1QuotMap, QuotientGroup.map_mk, pi1Map_id, MonoidHom.id_apply]
  rfl

lemma H1Map_comp {U V W : Space} (f : Based U V) (g : Based V W) :
    H1Map (thenMap f g) = (H1Map g).comp (H1Map f) := by
  ext x
  rcases h1Mk_surjective U x with ⟨p, rfl⟩
  simp only [H1Map_h1Mk, pi1Map_comp, MonoidHom.comp_apply, AddMonoidHom.comp_apply]

lemma H1Map_congr {U V : Space} (f g : Based U V) (h : same f g) : H1Map f = H1Map g := by
  ext x
  rcases h1Mk_surjective U x with ⟨p, rfl⟩
  simp only [H1Map_h1Mk, pi1Map_congr f g h]

def zmod2ToIntUnits : ZMod 2 → ℤˣ := fun a => if a = 0 then 1 else -1

lemma zmod2ToIntUnits_add (a b : ZMod 2) :
    zmod2ToIntUnits (a + b) = zmod2ToIntUnits a * zmod2ToIntUnits b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide

lemma zmod2ToIntUnits_bijective : Function.Bijective zmod2ToIntUnits := by
  refine ⟨fun a b h => ?_, fun u => ?_⟩
  · rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      simp_all [zmod2ToIntUnits]
  · rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

noncomputable def homEquivPi1 (Z : Space) : (H1Obj Z →ₗ[ZMod 2] ZMod 2) ≃ (Pi1 Z →* ℤˣ) where
  toFun φ :=
    { toFun := fun g => zmod2ToIntUnits (φ (h1Mk g))
      map_one' := by rw [h1Mk_one, LinearMap.map_zero, zmod2ToIntUnits, if_pos rfl]
      map_mul' := fun g₁ g₂ => by
        rw [h1Mk_mul, LinearMap.map_add, zmod2ToIntUnits_add] }
  invFun χ :=
    let qhom : H1Quot Z →* ℤˣ :=
      QuotientGroup.lift (sqSubgroup Z) χ (by
        intro x hx
        induction hx using Subgroup.closure_induction with
        | mem y hy =>
          rcases hy with ⟨g, rfl⟩
          rw [MonoidHom.mem_ker, map_mul]
          rcases Int.units_eq_one_or (χ g) with h | h <;> simp [h]
        | one => exact MonoidHom.mem_ker.mpr (map_one χ)
        | mul a b _ _ ha hb =>
          rw [MonoidHom.mem_ker, map_mul, MonoidHom.mem_ker.mp ha, MonoidHom.mem_ker.mp hb, mul_one]
        | inv a _ ha =>
          rw [MonoidHom.mem_ker, map_inv, MonoidHom.mem_ker.mp ha, inv_one])
    { toFun := fun x => if qhom x.toMul = 1 then 0 else 1
      map_add' := fun x y => by
        have hxy : (x + y).toMul = x.toMul * y.toMul := rfl
        rw [hxy, map_mul]
        rcases Int.units_eq_one_or (qhom x.toMul) with hx | hx <;>
          rcases Int.units_eq_one_or (qhom y.toMul) with hy | hy <;>
          simp [hx, hy] <;> decide
      map_smul' := fun a x => by
        rcases zmod2_cases a with rfl | rfl
        · change (if qhom (0 : H1Obj Z).toMul = 1 then (0 : ZMod 2) else 1) = (0 : ZMod 2) • _
          have h0 : (0 : H1Obj Z).toMul = 1 := rfl
          rw [h0, map_one, if_pos rfl, zero_smul]
        · simp }
  left_inv φ := by
    ext x
    rcases h1Mk_surjective Z x with ⟨g, rfl⟩
    change (if zmod2ToIntUnits (φ (h1Mk g)) = 1 then (0 : ZMod 2) else 1) = φ (h1Mk g)
    rcases zmod2_cases (φ (h1Mk g)) with h | h <;> simp [h, zmod2ToIntUnits]
  right_inv χ := by
    refine MonoidHom.ext fun g => ?_
    dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
    simp only [h1Mk]
    change zmod2ToIntUnits (if χ g = 1 then 0 else 1) = χ g
    rcases Int.units_eq_one_or (χ g) with h | h <;> simp [h, zmod2ToIntUnits]

lemma homEquivPi1_comp {U V : Space} (f : Based U V) (φ : H1Obj V →ₗ[ZMod 2] ZMod 2) :
    homEquivPi1 U (φ.comp (H1LinearMap f)) = (homEquivPi1 V φ).comp (pi1Map f) := by
  ext g
  rfl

lemma h1_imageSplits {X B : Space} (g : Based X B) :
    ∃ r : H1Obj B →+ (H1Map g).range, ∀ y : (H1Map g).range, r y.val = y := by
  let S : Submodule (ZMod 2) (H1Obj B) := LinearMap.range (H1LinearMap g)
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl S
  let p := LinearMap.linearProjOfIsCompl Q S.subtype Subtype.val_injective (by simpa using hQ)
  refine ⟨{
    toFun := fun b => ⟨(p b).1, (p b).2⟩
    map_zero' := Subtype.ext (by simp)
    map_add' := fun a b => Subtype.ext (by simp)
  }, fun y => ?_⟩
  apply Subtype.ext
  have := LinearMap.linearProjOfIsCompl_apply_left Q S.subtype Subtype.val_injective
    (by simpa using hQ) ⟨y.1, y.2⟩
  simpa using congrArg Subtype.val this

lemma exists_linearFunctional_sep {M : Type} [AddCommGroup M] [Module (ZMod 2) M]
    (S : Submodule (ZMod 2) M) {x : M} (hx : x ∉ S) :
    ∃ φ : M →ₗ[ZMod 2] ZMod 2, (∀ s ∈ S, φ s = 0) ∧ φ x = 1 := by
  have h := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S x).not.mpr hx
  push_neg at h
  obtain ⟨φ, hφ_mem, hφ_ne⟩ := h
  simp only [Submodule.mem_dualAnnihilator] at hφ_mem
  refine ⟨φ, hφ_mem, ?_⟩
  rcases zmod2_cases (φ x) with h0 | h1
  · exact absurd h0 hφ_ne
  · exact h1

end SectionA

/-! ## Section B: Explicit SInf and RPInfSpace : Space -/

noncomputable section SectionB

abbrev FinSphere (n : ℕ) : Type := { x : Fin (n + 1) → ℝ // ‖x‖ = 1 }

def SInf : Type :=
  { x : ℕ → ℝ // (∃ N, ∀ k > N, x k = 0) ∧ (∀ k, |x k| ≤ 1) ∧ (∃ k, |x k| = 1) }

lemma SInf.ext {x y : SInf} (h : ∀ k, x.1 k = y.1 k) : x = y :=
  Subtype.ext (funext h)

lemma pi_norm_eq_one {m : ℕ} (v : Fin m → ℝ) (hle : ∀ i, |v i| ≤ 1)
    (hex : ∃ i, |v i| = 1) : ‖v‖ = 1 := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    simpa [Real.norm_eq_abs] using hle i
  · obtain ⟨i, hi⟩ := hex
    have h1 := norm_le_pi_norm v i
    simpa [Real.norm_eq_abs, hi] using h1

lemma finSphere_coord_abs_le {n : ℕ} (x : FinSphere n) (i : Fin (n + 1)) : |x.1 i| ≤ 1 := by
  have h := norm_le_pi_norm x.1 i
  rw [x.2, Real.norm_eq_abs] at h
  exact h

lemma finSphere_exists_coord_abs_eq {n : ℕ} (x : FinSphere n) : ∃ i : Fin (n + 1), |x.1 i| = 1 := by
  obtain ⟨i, hi⟩ := (IsGreatest.pi_norm x.1).1
  refine ⟨i, ?_⟩
  simpa [x.2, Real.norm_eq_abs] using hi

def embedFin (n : ℕ) (x : FinSphere n) : SInf where
  val k := if hk : k < n + 1 then x.1 ⟨k, hk⟩ else 0
  property := by
    refine ⟨⟨n, fun k hk => dif_neg (by omega)⟩, fun k => ?_, ?_⟩
    · dsimp only
      split_ifs with hk
      · exact finSphere_coord_abs_le x ⟨k, hk⟩
      · simp
    · obtain ⟨i, hi⟩ := finSphere_exists_coord_abs_eq x
      exact ⟨i.1, by simp [i.2, hi]⟩

lemma embedFin_injective (n : ℕ) : Function.Injective (embedFin n) := by
  intro x y h
  ext i
  have := congrArg (fun z : SInf => z.1 i.1) h
  dsimp only [embedFin] at this
  simpa [i.2] using this

instance : TopologicalSpace SInf :=
  ⨆ n : ℕ, TopologicalSpace.coinduced (embedFin n) inferInstance

lemma continuous_SInf_iff {Y : Type*} [TopologicalSpace Y] (g : SInf → Y) :
    Continuous g ↔ ∀ n, Continuous (g ∘ embedFin n) := by
  rw [continuous_iSup_dom]
  refine forall_congr' fun n => ?_
  rw [continuous_coinduced_dom]

lemma continuous_embedFin (n : ℕ) : Continuous (embedFin n) :=
  (continuous_SInf_iff id).mp continuous_id n

lemma isClosed_SInf_iff (A : Set SInf) :
    IsClosed A ↔ ∀ n, IsClosed (embedFin n ⁻¹' A) := by
  rw [isClosed_iSup_iff]
  refine forall_congr' fun n => ?_
  exact isClosed_coinduced

def SInf.e (n : ℕ) : SInf where
  val k := if k = n then 1 else 0
  property :=
    ⟨⟨n, fun k hk => if_neg (by omega)⟩,
     fun k => by dsimp only; split_ifs <;> simp,
     ⟨n, by simp⟩⟩

def e0 : SInf := SInf.e 0

lemma SInf.continuous_coord (k : ℕ) : Continuous (fun x : SInf => x.1 k) := by
  rw [continuous_SInf_iff]
  intro n
  by_cases hk : k < n + 1
  · have hfun : (fun x : FinSphere n => (embedFin n x).1 k) = fun x => x.1 ⟨k, hk⟩ := by
      ext x
      dsimp only [embedFin]
      rw [dif_pos hk]
    change Continuous (fun x : FinSphere n => (embedFin n x).1 k)
    rw [hfun]
    exact (continuous_apply ⟨k, hk⟩).comp (continuous_subtype_val : Continuous fun x : FinSphere n => x.1)
  · have hfun : (fun x : FinSphere n => (embedFin n x).1 k) = fun _ => 0 := by
      ext x
      dsimp only [embedFin]
      rw [dif_neg hk]
    change Continuous (fun x : FinSphere n => (embedFin n x).1 k)
    rw [hfun]
    exact continuous_const

instance : T2Space SInf :=
  T2Space.of_injective_continuous
    (fun _ _ h => SInf.ext fun k => congr_fun h k)
    (continuous_pi SInf.continuous_coord)

instance (n : ℕ) : CompactSpace (FinSphere n) :=
  isCompact_iff_compactSpace.mp <| by
    have hset : (fun x : Fin (n + 1) → ℝ => ‖x‖ = 1) = sphere (0 : Fin (n + 1) → ℝ) 1 :=
      funext fun _ => propext mem_sphere_zero_iff_norm.symm
    exact hset.symm ▸ isCompact_sphere (0 : Fin (n + 1) → ℝ) 1

lemma isEmbedding_embedFin (n : ℕ) : IsEmbedding (embedFin n) :=
  (continuous_embedFin n).isClosedEmbedding (embedFin_injective n) |>.isEmbedding

lemma intUnit_abs (u : ℤˣ) : |(u : ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

lemma intUnit_ne_zero (u : ℤˣ) : (u : ℝ) ≠ 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

lemma intUnit_sq (u : ℤˣ) : (u : ℝ) * (u : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

instance : SMul ℤˣ SInf where
  smul u x :=
    ⟨fun k => (u : ℝ) * x.1 k, by
      rcases x.2 with ⟨⟨N, hN⟩, hle, ⟨k₀, hk₀⟩⟩
      refine ⟨⟨N, fun k hk => by simp [hN k hk]⟩, fun k => ?_, ⟨k₀, ?_⟩⟩
      · rw [abs_mul, intUnit_abs, one_mul]
        exact hle k
      · rw [abs_mul, intUnit_abs, one_mul, hk₀]⟩

@[simp]
lemma SInf.smul_apply (u : ℤˣ) (x : SInf) (k : ℕ) : (u • x).1 k = (u : ℝ) * x.1 k := rfl

instance : MulAction ℤˣ SInf where
  one_smul x := by apply SInf.ext; intro k; simp
  mul_smul u v x := by apply SInf.ext; intro k; simp [mul_assoc]

instance : ContinuousConstSMul ℤˣ SInf where
  continuous_const_smul u := by
    rw [continuous_SInf_iff]
    intro n
    let g : FinSphere n → FinSphere n := fun x =>
      ⟨(u : ℝ) • x.1, by simp [norm_smul, intUnit_abs, x.2]⟩
    have hg : Continuous g :=
      Continuous.subtype_mk (f := fun x : FinSphere n => (u : ℝ) • x.1)
        ((continuous_const (y := (u : ℝ))).smul (continuous_subtype_val : Continuous fun x : FinSphere n => x.1)) _
    have heq : ((fun x : SInf => u • x) ∘ embedFin n) = embedFin n ∘ g := by
      funext x
      apply SInf.ext
      intro k
      change (u • embedFin n x).1 k = (embedFin n (g x)).1 k
      rw [SInf.smul_apply]
      dsimp only [embedFin, g]
      by_cases hk : k < n + 1
      · simp [hk]
      · simp [hk]
    rw [heq]
    exact (continuous_embedFin n).comp hg

lemma SInf.exists_embedFin (x : SInf) : ∃ n, ∃ y : FinSphere n, embedFin n y = x := by
  rcases x.2 with ⟨⟨N, hN⟩, hle, ⟨k₀, hk₀⟩⟩
  have hk₀_le : k₀ ≤ N := by
    by_contra hlt
    have : k₀ > N := Nat.lt_of_not_le hlt
    have := hN k₀ this
    simp [this] at hk₀
  refine ⟨N, ⟨fun i => x.1 i.1, pi_norm_eq_one _ (fun i => hle i.1) ⟨⟨k₀, by omega⟩, hk₀⟩⟩, ?_⟩
  apply SInf.ext
  intro k
  dsimp only [embedFin]
  by_cases hk : k < N + 1
  · rw [dif_pos hk]
  · rw [dif_neg hk, hN k (by omega)]

lemma SInf.coord_abs_le (x : SInf) (k : ℕ) : |x.1 k| ≤ 1 := by
  obtain ⟨n, y, rfl⟩ := SInf.exists_embedFin x
  dsimp only [embedFin]
  split_ifs with hk
  · exact finSphere_coord_abs_le y ⟨k, hk⟩
  · simp

private lemma SInf.joined_embed_to_e (n : ℕ) (x : FinSphere n) :
    Joined (embedFin n x) (SInf.e (n + 1)) := by
  have hmax_pos : ∀ t : I, 0 < max (1 - (t : ℝ)) (t : ℝ) := fun t => by
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    linarith [le_max_left (1 - (t : ℝ)) (t : ℝ), le_max_right (1 - (t : ℝ)) (t : ℝ)]
  let v : I → FinSphere (n + 1) := fun t =>
    ⟨fun k =>
      let m := max (1 - (t : ℝ)) (t : ℝ)
      if hk : k.1 < n + 1 then ((1 - (t : ℝ)) * x.1 ⟨k.1, hk⟩) / m else (t : ℝ) / m, by
      dsimp only
      set m := max (1 - (t : ℝ)) (t : ℝ)
      have hm : 0 < m := hmax_pos t
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
      refine pi_norm_eq_one _ (fun k => ?_) ?_
      · split_ifs with hk
        · rw [abs_div, abs_of_pos hm, div_le_one hm, abs_mul, abs_of_nonneg ht1]
          exact (mul_le_of_le_one_right ht1 (finSphere_coord_abs_le x ⟨k.1, hk⟩)).trans
            (le_max_left _ _)
        · rw [abs_div, abs_of_pos hm, div_le_one hm, abs_of_nonneg ht0]
          exact le_max_right _ _
      · rcases le_total (1 - (t : ℝ)) (t : ℝ) with hle | hle
        · have hm_eq : m = (t : ℝ) := max_eq_right hle
          have hpos_t : 0 < (t : ℝ) := hm_eq ▸ hm
          refine ⟨⟨n + 1, Nat.lt_succ_self _⟩, ?_⟩
          simp [lt_self_iff_false, hm_eq, div_self hpos_t.ne']
        · have hm_eq : m = 1 - (t : ℝ) := max_eq_left hle
          have hpos_1t : 0 < 1 - (t : ℝ) := hm_eq ▸ hm
          obtain ⟨i, hi⟩ := finSphere_exists_coord_abs_eq x
          refine ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, ?_⟩
          simp [i.2, hm_eq, abs_div, abs_mul, abs_of_pos hpos_1t, hi, div_self hpos_1t.ne']⟩
  have hv_cont : Continuous v := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    have hm_cont : Continuous (fun t : I => max (1 - (t : ℝ)) (t : ℝ)) :=
      (continuous_const.sub continuous_subtype_val).max continuous_subtype_val
    dsimp only
    split_ifs with hk
    · exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).div
        hm_cont (fun t => (hmax_pos t).ne')
    · exact continuous_subtype_val.div hm_cont (fun t => (hmax_pos t).ne')
  refine ⟨{
    toFun := fun t => embedFin (n + 1) (v t)
    continuous_toFun := (continuous_embedFin (n + 1)).comp hv_cont
    source' := by
      apply SInf.ext
      intro k
      simp only [embedFin, v, Set.Icc.coe_zero, sub_zero, max_eq_left zero_le_one, div_one,
        one_mul, zero_div]
      by_cases hk1 : k < n + 1
      · have hk2 : k < n + 2 := by omega
        simp [hk1, hk2]
      · by_cases hk2 : k < n + 2
        · simp [hk1, hk2]
        · simp [hk1, hk2]
    target' := by
      apply SInf.ext
      intro k
      simp only [embedFin, v, Set.Icc.coe_one, sub_self, zero_mul, zero_div,
        max_eq_right zero_le_one, div_one, SInf.e]
      by_cases hk1 : k < n + 1
      · have hk2 : k < n + 2 := by omega
        have hne : k ≠ n + 1 := by omega
        simp [hk1, hk2, hne]
      · by_cases hk2 : k < n + 2
        · have heq : k = n + 1 := by omega
          simp [hk1, hk2, heq]
        · have hne : k ≠ n + 1 := by omega
          simp [hk1, hk2, hne]
  }⟩

instance : PathConnectedSpace SInf := by
  refine ⟨⟨e0⟩, fun x y => ?_⟩
  suffices h : ∀ z : SInf, Joined e0 z from (h x).symm.trans (h y)
  intro z
  obtain ⟨n, zn, rfl⟩ := SInf.exists_embedFin z
  have he0_mem : e0 = embedFin 0 ⟨fun _ => 1, by simp⟩ := by
    apply SInf.ext
    intro k
    simp only [e0, SInf.e, embedFin]
    split_ifs with h1 h2 <;> simp_all <;> omega
  have h0_to_1 : Joined e0 (SInf.e 1) := by
    rw [he0_mem]
    exact SInf.joined_embed_to_e 0 _
  have he_n_to_np1 : ∀ m : ℕ, Joined (SInf.e m) (SInf.e (m + 1)) := fun m => by
    have hm_mem : SInf.e m = embedFin m ⟨fun i => if i.1 = m then 1 else 0, by
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i; split_ifs <;> simp
      · have h := norm_le_pi_norm (fun i : Fin (m + 1) => if i.1 = m then (1 : ℝ) else 0)
          ⟨m, Nat.lt_succ_self m⟩
        simpa using h⟩ := by
      apply SInf.ext
      intro k
      simp only [SInf.e, embedFin]
      split_ifs <;> simp_all <;> omega
    rw [hm_mem]
    exact SInf.joined_embed_to_e m _
  have h1_to_np1 : ∀ m : ℕ, Joined e0 (SInf.e (m + 1)) := by
    intro m
    induction m with
    | zero => exact h0_to_1
    | succ m ih => exact ih.trans (he_n_to_np1 (m + 1))
  exact (h1_to_np1 n).trans (SInf.joined_embed_to_e n zn).symm

lemma SInf.isCompact_subset_finSphere {C : Set SInf} (hC : IsCompact C) :
    ∃ M : ℕ, C ⊆ Set.range (embedFin M) := by
  by_contra hnot
  push_neg at hnot
  have hstep : ∀ M : ℕ, ∃ y ∈ C, ∃ m > M, y.1 m ≠ 0 := by
    intro M
    have hnotM := hnot M
    rw [Set.not_subset] at hnotM
    obtain ⟨y, hyC, hy_not⟩ := hnotM
    refine ⟨y, hyC, ?_⟩
    by_contra hvan
    push_neg at hvan
    apply hy_not
    rcases y.2 with ⟨_, hle, ⟨k₀, hk₀⟩⟩
    have hk₀_le : k₀ ≤ M := by
      by_contra hlt
      have := hvan k₀ (by omega)
      simp [this] at hk₀
    refine ⟨⟨fun i => y.1 i.1, pi_norm_eq_one _ (fun i => hle i.1) ⟨⟨k₀, by omega⟩, hk₀⟩⟩, ?_⟩
    apply SInf.ext
    intro k
    dsimp only [embedFin]
    by_cases hk : k < M + 1
    · rw [dif_pos hk]
    · rw [dif_neg hk, hvan k (by omega)]
  choose next_y next_y_mem next_m next_m_gt next_m_ne using hstep
  let suppBound (z : SInf) : ℕ := z.2.1.choose
  have suppBound_spec (z : SInf) : ∀ k > suppBound z, z.1 k = 0 := z.2.1.choose_spec
  let y : ℕ → SInf := Nat.rec (next_y 0) (fun _ prev => next_y (suppBound prev))
  have hyC : ∀ j, y j ∈ C := by
    intro j
    induction j with
    | zero => exact next_y_mem 0
    | succ j _ => exact next_y_mem (suppBound (y j))
  have hstrict : ∀ j : ℕ, ∃ m > suppBound (y j), (y (j + 1)).1 m ≠ 0 := fun j =>
    ⟨next_m (suppBound (y j)), next_m_gt _, next_m_ne _⟩
  have hsupp_lt : ∀ j : ℕ, suppBound (y j) < suppBound (y (j + 1)) := by
    intro j
    obtain ⟨m, hm_gt, hm_ne⟩ := hstrict j
    have hm_le : m ≤ suppBound (y (j + 1)) := by
      by_contra hlt
      exact hm_ne (suppBound_spec (y (j + 1)) m (by omega))
    omega
  have hsupp_mono : StrictMono (fun j => suppBound (y j)) := strictMono_nat_of_lt_succ hsupp_lt
  have hle_supp : ∀ j : ℕ, j ≤ suppBound (y j) := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => have := hsupp_lt j; omega
  have hsubset_closed : ∀ S : Set SInf, S ⊆ Set.range y → IsClosed S := by
    intro S hS
    rw [isClosed_SInf_iff]
    intro n
    have hfin : (embedFin n ⁻¹' S).Finite := by
      refine Set.Finite.subset (s := embedFin n ⁻¹' (y '' Set.Iio (n + 2))) ?_ ?_
      · exact ((Set.finite_Iio (n + 2)).image y).preimage (embedFin_injective n).injOn
      · intro z hz
        obtain ⟨j, hj⟩ := hS hz
        rw [Set.mem_preimage, Set.mem_image]
        refine ⟨j, ?_, hj⟩
        by_contra hj_ge
        have hj_ge' : n + 2 ≤ j := Nat.le_of_not_lt hj_ge
        obtain ⟨m, hm_gt, hm_ne⟩ := hstrict (j - 1)
        have h1 : n ≤ j - 1 := by omega
        have h2 : j - 1 ≤ suppBound (y (j - 1)) := hle_supp (j - 1)
        have hm_gt_n : n < m := by omega
        have hyj : y j = next_y (suppBound (y (j - 1))) := by
          cases j with
          | zero => omega
          | succ k => rfl
        have hzero : (y j).1 m = 0 := by
          rw [hj]
          dsimp only [embedFin]
          rw [dif_neg (by omega)]
        rw [hyj] at hzero
        have hm_ne' : (next_y (suppBound (y (j - 1)))).1 m ≠ 0 := by
          change (y ((j - 1) + 1)).1 m ≠ 0 at hm_ne
          exact hm_ne
        exact hm_ne' hzero
    exact hfin.isClosed
  let A (k : ℕ) : Set SInf := y '' Set.Ici k
  have hA_closed (k : ℕ) : IsClosed (A k) :=
    hsubset_closed (A k) (Set.image_subset_range _ _)
  have hcov : C ⊆ ⋃ k : ℕ, (A k)ᶜ := by
    intro c hc
    rcases em (∃ j, y j = c) with ⟨j, hjc⟩ | hc_mem
    · refine Set.mem_iUnion.mpr ⟨j + 1, ?_⟩
      rintro ⟨m, hm, hm_eq⟩
      have hm_gt_j : j < m := by
        have : j + 1 ≤ m := hm
        omega
      obtain ⟨r, hr_gt, hr_ne⟩ := hstrict (m - 1)
      have hjm : j ≤ m - 1 := by omega
      have hmono := hsupp_mono.monotone hjm
      have hr_gt_j : r > suppBound (y j) := by omega
      have h1 : (y j).1 r = 0 := suppBound_spec (y j) r hr_gt_j
      have hm_eq_succ : m = (m - 1) + 1 :=
        (Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hm_gt_j))).symm
      have hmy : y m = y ((m - 1) + 1) := congrArg y hm_eq_succ
      rw [hmy, ← hjc] at hm_eq
      rw [hm_eq, h1] at hr_ne
      exact hr_ne rfl
    · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      rintro ⟨m, _, hm_eq⟩
      exact hc_mem ⟨m, hm_eq⟩
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun k => (A k)ᶜ) (fun k => (hA_closed k).isOpen_compl) hcov
  let k₀ := s.sup id + 1
  have hyk₀ : y k₀ ∈ ⋃ i ∈ s, (A i)ᶜ := hs (hyC k₀)
  simp only [Set.mem_iUnion, Set.mem_compl_iff, exists_prop] at hyk₀
  obtain ⟨i, his, hi_not⟩ := hyk₀
  apply hi_not
  have h_le : i ≤ s.sup id := Finset.le_sup (f := id) his
  exact ⟨k₀, by change i ≤ s.sup id + 1; omega, rfl⟩

lemma SInf.exists_continuousOn_closedBall_extension {n : ℕ} (hn : 0 < n)
    (α : C(sphere (0 : Fin n → ℝ) 1, SInf)) :
    ∃ β : C(closedBall (0 : Fin n → ℝ) 1, SInf),
      ∀ (x : Fin n → ℝ) (hx : x ∈ sphere (0 : Fin n → ℝ) 1),
        β ⟨x, Metric.sphere_subset_closedBall hx⟩ = α ⟨x, hx⟩ := by
  haveI : CompactSpace (sphere (0 : Fin n → ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Fin n → ℝ) 1)
  obtain ⟨M, hM⟩ := SInf.isCompact_subset_finSphere (isCompact_range α.continuous)
  have hM' : ∀ u : sphere (0 : Fin n → ℝ) 1, ∃ y : FinSphere M, embedFin M y = α u := fun u =>
    hM ⟨u, rfl⟩
  choose α_fin hα_fin using hM'
  have hα_cont : Continuous α_fin := by
    rw [(isEmbedding_embedFin M).continuous_iff]
    have hcomp : embedFin M ∘ α_fin = α := funext hα_fin
    rw [hcomp]
    exact α.continuous
  have hmax_pos : ∀ r : ℝ, r ≤ 1 → 0 < max r (1 - r) := fun r hr => by
    linarith [le_max_left r (1 - r), le_max_right r (1 - r)]
  let unitVec : ∀ x : closedBall (0 : Fin n → ℝ) 1, x.1 ≠ 0 → sphere (0 : Fin n → ℝ) 1 :=
    fun x hx => ⟨‖x.1‖⁻¹ • x.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  let β_fin : closedBall (0 : Fin n → ℝ) 1 → FinSphere (M + 1) := fun x =>
    if hx : x.1 = 0 then
      ⟨fun k => if k.1 = M + 1 then 1 else 0,
        pi_norm_eq_one _ (fun k => by split_ifs <;> simp) ⟨⟨M + 1, Nat.lt_succ_self _⟩, by simp⟩⟩
    else
      ⟨fun k =>
        let r := ‖x.1‖
        let s := max r (1 - r)
        if hk : k.1 < M + 1 then (r * (α_fin (unitVec x hx)).1 ⟨k.1, hk⟩) / s
        else (1 - r) / s, by
        dsimp only
        set r := ‖x.1‖
        set s := max r (1 - r)
        have hr0 : 0 ≤ r := norm_nonneg _
        have hr1 : r ≤ 1 := mem_closedBall_zero_iff.mp x.2
        have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
        have hs : 0 < s := hmax_pos r hr1
        refine pi_norm_eq_one _ (fun k => ?_) ?_
        · split_ifs with hk
          · rw [abs_div, abs_of_pos hs, div_le_one hs, abs_mul, abs_of_nonneg hr0]
            exact (mul_le_of_le_one_right hr0 (finSphere_coord_abs_le _ ⟨k.1, hk⟩)).trans
              (le_max_left _ _)
          · rw [abs_div, abs_of_pos hs, div_le_one hs, abs_of_nonneg h1r]
            exact le_max_right _ _
        · rcases le_total r (1 - r) with hle | hle
          · have hs_eq : s = 1 - r := max_eq_right hle
            have hpos : 0 < 1 - r := hs_eq ▸ hs
            refine ⟨⟨M + 1, Nat.lt_succ_self _⟩, ?_⟩
            simp [lt_self_iff_false, hs_eq, div_self hpos.ne']
          · have hs_eq : s = r := max_eq_left hle
            have hpos : 0 < r := norm_pos_iff.mpr hx
            obtain ⟨i, hi⟩ := finSphere_exists_coord_abs_eq (α_fin (unitVec x hx))
            refine ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, ?_⟩
            simp [i.2, hs_eq, abs_div, abs_mul, abs_of_pos hpos, hi, div_self hpos.ne']⟩
  have hβ_cont : Continuous β_fin := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x.1 = 0
    · have hx_eq : x = ⟨0, Metric.mem_closedBall_self zero_le_one⟩ := Subtype.ext hx
      subst hx_eq
      rw [ContinuousAt, tendsto_subtype_rng, tendsto_pi_nhds]
      intro k
      change Filter.Tendsto (fun y : closedBall (0 : Fin n → ℝ) 1 => (β_fin y).1 k) (𝓝 _) (𝓝 ((β_fin _).1 k))
      rw [tendsto_iff_norm_sub_tendsto_zero]
      by_cases hk : k.1 < M + 1
      · have hval0 : (β_fin ⟨0, Metric.mem_closedBall_self zero_le_one⟩).1 k = 0 := by
          simp [β_fin, show k.1 ≠ M + 1 by omega]
        rw [hval0]
        have ht : Filter.Tendsto (fun y : closedBall (0 : Fin n → ℝ) 1 => 2 * ‖y.1‖)
            (𝓝 ⟨0, Metric.mem_closedBall_self zero_le_one⟩) (𝓝 0) := by
          have hc : Continuous (fun y : closedBall (0 : Fin n → ℝ) 1 => 2 * ‖y.1‖) :=
            continuous_const.mul continuous_subtype_val.norm
          have ht' := hc.continuousAt (x := ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
          rw [ContinuousAt] at ht'
          simpa [norm_zero] using ht'
        refine squeeze_zero (fun y => norm_nonneg _) (fun y => ?_) ht
        · by_cases hy : y.1 = 0
          · simp [β_fin, hy, show k.1 ≠ M + 1 by omega]
          · dsimp only [β_fin]
            rw [dif_neg hy]
            dsimp only
            rw [dif_pos hk, sub_zero, Real.norm_eq_abs]
            have hr1 : ‖y.1‖ ≤ 1 := mem_closedBall_zero_iff.mp y.2
            have hs_ge : (1 / 2 : ℝ) ≤ max ‖y.1‖ (1 - ‖y.1‖) := by
              linarith [le_max_left ‖y.1‖ (1 - ‖y.1‖), le_max_right ‖y.1‖ (1 - ‖y.1‖)]
            have hs_pos : 0 < max ‖y.1‖ (1 - ‖y.1‖) := by linarith
            rw [abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos, abs_mul, abs_norm]
            calc ‖y.1‖ * |(α_fin (unitVec y hy)).1 ⟨k.1, hk⟩|
                ≤ ‖y.1‖ * 1 := mul_le_mul_of_nonneg_left (finSphere_coord_abs_le _ _) (norm_nonneg _)
              _ = 2 * ‖y.1‖ * (1 / 2) := by ring
              _ ≤ (2 * ‖y.1‖) * max ‖y.1‖ (1 - ‖y.1‖) :=
                mul_le_mul_of_nonneg_left hs_ge (by positivity)
      · have hk_eq : k.1 = M + 1 := by omega
        have hval0 : (β_fin ⟨0, Metric.mem_closedBall_self zero_le_one⟩).1 k = 1 := by
          simp [β_fin, hk_eq]
        rw [hval0]
        have hfun : (fun y : closedBall (0 : Fin n → ℝ) 1 => ‖(β_fin y).1 k - 1‖) =
            fun y => ‖(1 - ‖y.1‖) / max ‖y.1‖ (1 - ‖y.1‖) - 1‖ := by
          ext y
          by_cases hy : y.1 = 0
          · simp [β_fin, hy, hk_eq]
          · dsimp only [β_fin]; rw [dif_neg hy]; dsimp only; rw [dif_neg hk]
        rw [hfun]
        have ht : Filter.Tendsto (fun y : closedBall (0 : Fin n → ℝ) 1 =>
            ‖(1 - ‖y.1‖) / max ‖y.1‖ (1 - ‖y.1‖) - 1‖) (𝓝 ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
            (𝓝 0) := by
          have ht' : Filter.Tendsto (fun y : closedBall (0 : Fin n → ℝ) 1 =>
              ‖(1 - ‖y.1‖) / max ‖y.1‖ (1 - ‖y.1‖) - 1‖) (𝓝 ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
              (𝓝 ‖(1 - ‖(0 : Fin n → ℝ)‖) / max ‖(0 : Fin n → ℝ)‖ (1 - ‖(0 : Fin n → ℝ)‖) - 1‖) :=
            (((continuous_const.sub continuous_subtype_val.norm).div
              (continuous_subtype_val.norm.max (continuous_const.sub continuous_subtype_val.norm))
              fun y => (hmax_pos ‖y.1‖ (mem_closedBall_zero_iff.mp y.2)).ne').sub
              continuous_const).norm.continuousAt
          simpa using ht'
        exact ht
    · have hopen : IsOpen { y : closedBall (0 : Fin n → ℝ) 1 | y.1 ≠ 0 } :=
        isOpen_ne.preimage continuous_subtype_val
      let U := { y : closedBall (0 : Fin n → ℝ) 1 | y.1 ≠ 0 }
      have hU_cont : ContinuousOn β_fin U := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
        have hunit : Continuous (fun y : U => unitVec y.1 y.2) := by
          refine Continuous.subtype_mk ?_ _
          exact (continuous_subtype_val.comp continuous_subtype_val |>.norm.inv₀
            (fun y => norm_ne_zero_iff.mpr y.2)).smul
            (continuous_subtype_val.comp continuous_subtype_val)
        have hr_cont : Continuous (fun y : U => ‖y.1.1‖) :=
          (continuous_subtype_val.comp continuous_subtype_val).norm
        have hs_cont : Continuous (fun y : U => max ‖y.1.1‖ (1 - ‖y.1.1‖)) :=
          hr_cont.max (continuous_const.sub hr_cont)
        have h_cont_k : Continuous (fun y : U =>
            if hk : k.1 < M + 1 then
              (‖y.1.1‖ * (α_fin (unitVec y.1 y.2)).1 ⟨k.1, hk⟩) / max ‖y.1.1‖ (1 - ‖y.1.1‖)
            else (1 - ‖y.1.1‖) / max ‖y.1.1‖ (1 - ‖y.1.1‖)) := by
          split_ifs with hk
          · exact (hr_cont.mul ((continuous_apply ⟨k.1, hk⟩).comp
              (continuous_subtype_val : Continuous fun z : FinSphere M => z.1) |>.comp
              (hα_cont.comp hunit))).div hs_cont (fun y =>
                (hmax_pos ‖y.1.1‖ (mem_closedBall_zero_iff.mp y.1.2)).ne')
          · exact (continuous_const.sub hr_cont).div hs_cont (fun y =>
              (hmax_pos ‖y.1.1‖ (mem_closedBall_zero_iff.mp y.1.2)).ne')
        exact h_cont_k.congr fun y => by
          change _ = (β_fin y.1).1 k
          dsimp only [β_fin]
          rw [dif_neg y.2]
      exact hU_cont.continuousAt (hopen.mem_nhds hx)
  refine ⟨⟨fun x => embedFin (M + 1) (β_fin x), (continuous_embedFin (M + 1)).comp hβ_cont⟩, ?_⟩
  intro x hx
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hx
    norm_num at hx
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hunit_eq : unitVec ⟨x, Metric.sphere_subset_closedBall hx⟩ hx_ne = ⟨x, hx⟩ := by
    ext i
    simp [unitVec, hx_norm]
  apply SInf.ext
  intro k
  change (embedFin (M + 1) (β_fin ⟨x, Metric.sphere_subset_closedBall hx⟩)).1 k = (α ⟨x, hx⟩).1 k
  dsimp only [embedFin, β_fin]
  rw [dif_neg hx_ne]
  have hα_k := congrArg (fun z : SInf => z.1 k) (hα_fin ⟨x, hx⟩)
  dsimp only [embedFin] at hα_k
  by_cases hk1 : k < M + 1
  · have hk2 : k < M + 2 := by omega
    rw [dif_pos hk2]
    dsimp only
    rw [dif_pos hk1, hx_norm, sub_self, max_eq_left zero_le_one, div_one, one_mul,
      hunit_eq, ← hα_k, dif_pos hk1]
  · by_cases hk2 : k < M + 2
    · rw [dif_pos hk2]
      dsimp only
      rw [dif_neg hk1, hx_norm, sub_self, zero_div, ← hα_k, dif_neg hk1]
    · rw [dif_neg hk2, ← hα_k, dif_neg hk1]

def RPInf : Type := Quotient (MulAction.orbitRel ℤˣ SInf)

instance : TopologicalSpace RPInf := inferInstanceAs (TopologicalSpace (Quotient _))

def pRP : SInf → RPInf := Quotient.mk (MulAction.orbitRel ℤˣ SInf)

lemma pRP_isQuotientCoveringMap : IsQuotientCoveringMap pRP ℤˣ := by
  refine {
    toIsQuotientMap := isQuotientMap_quotient_mk'
    toContinuousConstSMul := inferInstance
    apply_eq_iff_mem_orbit := Quotient.eq''
    disjoint := fun e => ?_ }
  obtain ⟨k, hk⟩ := e.2.2.2
  let U : Set SInf := { y : SInf | 0 < e.1 k * y.1 k }
  have hU_open : IsOpen U :=
    (continuous_const.mul (SInf.continuous_coord k)).isOpen_preimage _ isOpen_Ioi
  have heU : e ∈ U := by
    change 0 < e.1 k * e.1 k
    rw [← sq, ← sq_abs, hk]
    norm_num
  refine ⟨U, hU_open.mem_nhds heU, fun g hg => ?_⟩
  rcases hg with ⟨_, ⟨y, hyU, rfl⟩, hgyU⟩
  change 0 < e.1 k * ((g : ℝ) * y.1 k) at hgyU
  change 0 < e.1 k * y.1 k at hyU
  have hmul : 0 < (g : ℝ) * (e.1 k * y.1 k) := by linarith
  have hg_pos : 0 < (g : ℝ) := pos_of_mul_pos_left hmul hyU.le
  rcases Int.units_eq_one_or g with rfl | rfl
  · rfl
  · norm_num at hg_pos

instance : T2Space RPInf := by
  let qFun : SInf → (ℕ × ℕ → ℝ) := fun x p => x.1 p.1 * x.1 p.2
  have hq_inv : ∀ x y : SInf, MulAction.orbitRel ℤˣ SInf x y → qFun x = qFun y := by
    rintro x y ⟨u, rfl⟩
    ext p
    simp only [qFun, SInf.smul_apply]
    calc ((u : ℝ) * y.1 p.1) * ((u : ℝ) * y.1 p.2)
        = ((u : ℝ) * (u : ℝ)) * (y.1 p.1 * y.1 p.2) := by ring
      _ = y.1 p.1 * y.1 p.2 := by rw [intUnit_sq u, one_mul]
  let q : RPInf → (ℕ × ℕ → ℝ) := Quotient.lift qFun hq_inv
  have hq_cont : Continuous q :=
    (continuous_pi fun p : ℕ × ℕ => (SInf.continuous_coord p.1).mul (SInf.continuous_coord p.2)).quotient_lift
      hq_inv
  have hq_inj : Function.Injective q := by
    intro a b hab
    induction a using Quotient.inductionOn with | _ x =>
    induction b using Quotient.inductionOn with | _ y =>
    apply Quotient.sound
    obtain ⟨k, hk⟩ := x.2.2.2
    have hkk := congr_fun hab (k, k)
    change x.1 k * x.1 k = y.1 k * y.1 k at hkk
    have hyk_sq : y.1 k * y.1 k = 1 := by
      rw [← hkk, ← sq, ← sq_abs, hk]; norm_num
    let u : ℤˣ := if x.1 k = y.1 k then 1 else -1
    have hux : (u : ℝ) * x.1 k = y.1 k := by
      have hsq : (x.1 k)^2 = (y.1 k)^2 := by linarith [sq (x.1 k), sq (y.1 k)]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · simp [u, h]
      · by_cases heq : x.1 k = y.1 k
        · simp [u, heq]
        · simp only [u, if_neg heq, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
          linarith
    refine ⟨u, ?_⟩
    apply SInf.ext
    intro j
    have hjk := congr_fun hab (j, k)
    change x.1 j * x.1 k = y.1 j * y.1 k at hjk
    have hmul : (u : ℝ) * x.1 j * y.1 k = y.1 j * y.1 k := by
      calc (u : ℝ) * x.1 j * y.1 k
          = (u : ℝ) * x.1 j * ((u : ℝ) * x.1 k) := by rw [hux]
        _ = ((u : ℝ) * (u : ℝ)) * (x.1 j * x.1 k) := by ring
        _ = x.1 j * x.1 k := by rw [intUnit_sq u, one_mul]
        _ = y.1 j * y.1 k := hjk
    have hyk_ne : y.1 k ≠ 0 := by intro h0; simp [h0] at hyk_sq
    have hxj : (u : ℝ) * x.1 j = y.1 j := mul_right_cancel₀ hyk_ne hmul
    calc (u • y).1 j = (u : ℝ) * y.1 j := rfl
      _ = (u : ℝ) * ((u : ℝ) * x.1 j) := by rw [hxj]
      _ = ((u : ℝ) * (u : ℝ)) * x.1 j := by ring
      _ = x.1 j := by rw [intUnit_sq u, one_mul]
  exact T2Space.of_injective_continuous hq_inj hq_cont

instance : PathConnectedSpace RPInf := by
  refine ⟨⟨pRP e0⟩, fun a b => ?_⟩
  induction a using Quotient.inductionOn with | _ x =>
  induction b using Quotient.inductionOn with | _ y =>
  exact (PathConnectedSpace.joined x y).map continuous_quotient_mk'

instance : ConnectedSpace RPInf := inferInstance

private def phiFin (n : ℕ) (x : Fin n → ℝ) (hx : ‖x‖ ≤ 1) : FinSphere n :=
  ⟨fun k =>
    let r := ‖x‖
    let s := max r (1 - r)
    if hk : k.1 < n then x ⟨k.1, hk⟩ / s else (1 - r) / s, by
    dsimp only
    set r := ‖x‖
    set s := max r (1 - r)
    have hr0 : 0 ≤ r := norm_nonneg _
    have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hx
    have hs : 0 < s := by linarith [le_max_left r (1 - r), le_max_right r (1 - r)]
    refine pi_norm_eq_one _ (fun k => ?_) ?_
    · split_ifs with hk
      · rw [abs_div, abs_of_pos hs, div_le_one hs]
        have hkx : |x ⟨k.1, hk⟩| ≤ r := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x ⟨k.1, hk⟩
        exact hkx.trans (le_max_left _ _)
      · rw [abs_div, abs_of_pos hs, div_le_one hs, abs_of_nonneg h1r]
        exact le_max_right _ _
    · rcases le_total r (1 - r) with hle | hle
      · have hs_eq : s = 1 - r := max_eq_right hle
        have hpos : 0 < 1 - r := hs_eq ▸ hs
        refine ⟨⟨n, Nat.lt_succ_self _⟩, ?_⟩
        simp [lt_self_iff_false, hs_eq, div_self hpos.ne']
      · have hs_eq : s = r := max_eq_left hle
        have hn_pos : 0 < n := by
          by_contra hn0
          have : n = 0 := by omega
          subst this
          have hr_zero : r = 0 := norm_eq_zero.mpr (Subsingleton.elim x 0)
          linarith [hs_eq ▸ hs]
        haveI : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
        obtain ⟨i, hi⟩ := (IsGreatest.pi_norm x).1
        have hxi : |x i| = r := by simpa [Real.norm_eq_abs] using hi
        have hpos : 0 < r := hs_eq ▸ hs
        refine ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, ?_⟩
        simp [i.2, hs_eq, abs_div, hxi, abs_of_pos hpos, div_self hpos.ne']⟩

private def phiSInf (n : ℕ) (x : Fin n → ℝ) : SInf :=
  if hx : ‖x‖ ≤ 1 then embedFin n (phiFin n x hx) else SInf.e n

private lemma phiSInf_apply {n : ℕ} {x : Fin n → ℝ} (hx : ‖x‖ ≤ 1) (k : ℕ) :
    (phiSInf n x).1 k =
      if hk : k < n then x ⟨k, hk⟩ / max ‖x‖ (1 - ‖x‖)
      else if k = n then (1 - ‖x‖) / max ‖x‖ (1 - ‖x‖)
      else 0 := by
  rw [phiSInf, dif_pos hx]
  dsimp only [embedFin, phiFin]
  split_ifs <;> first | rfl | omega

private def psiSInf (n : ℕ) (y : SInf) : Fin n → ℝ :=
  if y.1 n = 0 then 0 else
  fun k => (if 0 ≤ y.1 n then (1 : ℝ) else -1) * y.1 k.1 /
    (‖fun j : Fin n => y.1 j.1‖ + |y.1 n|)

private lemma psiSInf_smul (n : ℕ) (u : ℤˣ) (y : SInf) :
    psiSInf n (u • y) = psiSInf n y := by
  by_cases hyn : y.1 n = 0
  · have huyn : (u • y).1 n = 0 := by simp [hyn]
    simp [psiSInf, hyn, huyn]
  · have huyn : (u • y).1 n ≠ 0 := by
      simp [SInf.smul_apply, intUnit_ne_zero u, hyn]
    have hdenom_eq : ‖fun j : Fin n => (u • y).1 j.1‖ + |(u • y).1 n| =
        ‖fun j : Fin n => y.1 j.1‖ + |y.1 n| := by
      congr 1
      · have : (fun j : Fin n => (u • y).1 j.1) = (u : ℝ) • (fun j : Fin n => y.1 j.1) := by
          ext j; simp
        rw [this, norm_smul, Real.norm_eq_abs, intUnit_abs, one_mul]
      · simp [abs_mul, intUnit_abs]
    ext k
    have hL : psiSInf n (u • y) k =
        (if 0 ≤ (u • y).1 n then (1 : ℝ) else -1) * (u • y).1 k.1 /
          (‖fun j : Fin n => (u • y).1 j.1‖ + |(u • y).1 n|) := by
      rw [psiSInf, if_neg huyn]
    have hR : psiSInf n y k =
        (if 0 ≤ y.1 n then (1 : ℝ) else -1) * y.1 k.1 /
          (‖fun j : Fin n => y.1 j.1‖ + |y.1 n|) := by
      rw [psiSInf, if_neg hyn]
    rw [hL, hR, hdenom_eq]
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · simp only [SInf.smul_apply, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_mul, one_mul, Left.nonneg_neg_iff]
      rcases lt_or_gt_of_ne hyn with hlt | hgt
      · rw [if_neg hlt.not_ge, if_pos hlt.le]
        ring
      · rw [if_pos hgt.le, if_neg hgt.not_ge]
        ring

private def psiRP (n : ℕ) : RPInf → (Fin n → ℝ) :=
  Quotient.lift (psiSInf n) (by rintro x y ⟨u, rfl⟩; exact psiSInf_smul n u y)

private lemma phiSInf_eq_max_norm {n : ℕ} (x : Fin n → ℝ) (hx : ‖x‖ ≤ 1) :
    (‖fun j : Fin n => (phiSInf n x).1 j.1‖ + |(phiSInf n x).1 n|) =
      1 / max ‖x‖ (1 - ‖x‖) := by
  set r := ‖x‖
  set s := max r (1 - r)
  have hs : 0 < s := by linarith [le_max_left r (1 - r), le_max_right r (1 - r)]
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hx
  have hinit : (fun j : Fin n => (phiSInf n x).1 j.1) = s⁻¹ • x := by
    ext j
    rw [phiSInf_apply hx j.1, dif_pos j.2, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, mul_comm]
  have hnorm_init : ‖fun j : Fin n => (phiSInf n x).1 j.1‖ = r / s := by
    rw [hinit, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs, inv_mul_eq_div]
  have hlast : |(phiSInf n x).1 n| = (1 - r) / s := by
    rw [phiSInf_apply hx n, dif_neg (lt_irrefl n), if_pos rfl, abs_div, abs_of_nonneg h1r, abs_of_pos hs]
  rw [hnorm_init, hlast]
  ring

private lemma psiSInf_phiSInf {n : ℕ} (x : Fin n → ℝ) (hx : ‖x‖ < 1) :
    psiSInf n (phiSInf n x) = x := by
  ext k
  have hx_le : ‖x‖ ≤ 1 := hx.le
  have hs : 0 < max ‖x‖ (1 - ‖x‖) := by linarith [le_max_right ‖x‖ (1 - ‖x‖)]
  have h1r : 0 < 1 - ‖x‖ := sub_pos.mpr hx
  have hn_pos : 0 < (phiSInf n x).1 n := by
    rw [phiSInf_apply hx_le n, dif_neg (lt_irrefl n), if_pos rfl]
    exact div_pos h1r hs
  have hk_val : (phiSInf n x).1 k.1 = x k / max ‖x‖ (1 - ‖x‖) := by
    rw [phiSInf_apply hx_le k.1, dif_pos k.2]
  rw [psiSInf, if_neg hn_pos.ne', if_pos hn_pos.le, one_mul, hk_val, phiSInf_eq_max_norm x hx_le]
  field_simp [hs.ne']

private lemma phiSInf_psiSInf {n : ℕ} (z : SInf) (hzn : 0 < z.1 n)
    (hz_max : ∃ k ≤ n, |z.1 k| = 1) (hz_tail : ∀ k > n, z.1 k = 0) :
    phiSInf n (psiSInf n z) = z := by
  set m := ‖fun j : Fin n => z.1 j.1‖
  have hm0 : 0 ≤ m := norm_nonneg _
  have hm_le : m ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    simpa [Real.norm_eq_abs] using z.2.2.1 j.1
  have hzn_le : z.1 n ≤ 1 := by
    have := z.2.2.1 n
    rwa [abs_of_nonneg hzn.le] at this
  have hmax_eq : max m (z.1 n) = 1 := by
    apply le_antisymm (max_le hm_le hzn_le)
    obtain ⟨k, hkn, hk1⟩ := hz_max
    rcases lt_or_eq_of_le hkn with hlt | rfl
    · have hk_le_m : |z.1 k| ≤ m := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun j : Fin n => z.1 j.1) ⟨k, hlt⟩
      rw [hk1] at hk_le_m
      exact hk_le_m.trans (le_max_left _ _)
    · rw [abs_of_nonneg hzn.le] at hk1
      rw [hk1]
      exact le_max_right _ _
  have hpos_mzn : 0 < m + z.1 n := by linarith
  have hpsi_eq : psiSInf n z = (m + z.1 n)⁻¹ • (fun j : Fin n => z.1 j.1) := by
    ext j
    simp only [psiSInf, if_neg hzn.ne', if_pos hzn.le, one_mul, abs_of_nonneg hzn.le,
      Pi.smul_apply, smul_eq_mul]
    rw [div_eq_inv_mul, mul_comm]
  have hpsi_norm : ‖psiSInf n z‖ = m / (m + z.1 n) := by
    rw [hpsi_eq, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos_mzn, inv_mul_eq_div]
  have hpsi_le : ‖psiSInf n z‖ ≤ 1 := by
    rw [hpsi_norm, div_le_one hpos_mzn]
    linarith
  have h1m_psi : 1 - ‖psiSInf n z‖ = z.1 n / (m + z.1 n) := by
    rw [hpsi_norm]
    field_simp [hpos_mzn.ne']
    ring
  have hs_eq : max ‖psiSInf n z‖ (1 - ‖psiSInf n z‖) = 1 / (m + z.1 n) := by
    rw [h1m_psi, hpsi_norm]
    have : max (m / (m + z.1 n)) (z.1 n / (m + z.1 n)) = max m (z.1 n) / (m + z.1 n) := by
      rcases le_total m (z.1 n) with h | h
      · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hpos_mzn.le)]
      · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hpos_mzn.le)]
    rw [this, hmax_eq]
  apply SInf.ext
  intro k
  rw [phiSInf_apply hpsi_le k]
  by_cases hkn : k < n
  · rw [dif_pos hkn, hs_eq, hpsi_eq]
    dsimp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hpos_mzn.ne']
  · by_cases hkeq : k = n
    · subst hkeq
      rw [dif_neg hkn, if_pos rfl, hs_eq, h1m_psi]
      field_simp [hpos_mzn.ne']
    · have hk_gt : k > n := by omega
      rw [dif_neg hkn, if_neg hkeq, hz_tail k hk_gt]

private def cellMapRP (n : ℕ) : PartialEquiv (Fin n → ℝ) RPInf where
  toFun x := pRP (phiSInf n x)
  invFun := psiRP n
  source := ball 0 1
  target := pRP '' { y : SInf | 0 < y.1 n ∧ ∀ k > n, y.1 k = 0 }
  map_source' := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    refine ⟨phiSInf n x, ⟨?_, ?_⟩, rfl⟩
    · rw [phiSInf_apply hx.le n, dif_neg (lt_irrefl n), if_pos rfl]
      have hs : 0 < max ‖x‖ (1 - ‖x‖) := by linarith [le_max_right ‖x‖ (1 - ‖x‖)]
      exact div_pos (sub_pos.mpr hx) hs
    · intro k hk
      rw [phiSInf_apply hx.le k, dif_neg (by omega), if_neg (by omega)]
  map_target' := by
    rintro y ⟨z, ⟨hzn, hz_tail⟩, rfl⟩
    rw [mem_ball_zero_iff]
    have hpsi : psiRP n (pRP z) = psiSInf n z := rfl
    rw [hpsi]
    set m := ‖fun j : Fin n => z.1 j.1‖
    have hm0 : 0 ≤ m := norm_nonneg _
    have hpos : 0 < m + z.1 n := by linarith
    have hpsi_eq : psiSInf n z = (m + z.1 n)⁻¹ • (fun j : Fin n => z.1 j.1) := by
      ext j
      simp only [psiSInf, if_neg hzn.ne', if_pos hzn.le, one_mul, abs_of_nonneg hzn.le,
        Pi.smul_apply, smul_eq_mul]
      rw [div_eq_inv_mul, mul_comm]
    rw [hpsi_eq, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos, inv_mul_eq_div,
      div_lt_one hpos]
    linarith
  left_inv' := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    change psiRP n (pRP (phiSInf n x)) = x
    exact psiSInf_phiSInf x hx
  right_inv' := by
    rintro y ⟨z, ⟨hzn, hz_tail⟩, rfl⟩
    change pRP (phiSInf n (psiRP n (pRP z))) = pRP z
    have hpsi : psiRP n (pRP z) = psiSInf n z := rfl
    rw [hpsi]
    obtain ⟨k, hk⟩ := z.2.2.2
    have hkn : k ≤ n := by
      by_contra hgt
      have := hz_tail k (by omega)
      simp [this] at hk
    rw [phiSInf_psiSInf z hzn ⟨k, hkn, hk⟩ hz_tail]

private lemma cellMapRP_closedImage (n : ℕ) :
    cellMapRP n '' closedBall 0 1 = pRP '' Set.range (embedFin n) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff] at hx
    exact ⟨phiSInf n x, ⟨phiFin n x hx, by simp [phiSInf, hx]⟩, rfl⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    have hz_tail : ∀ k > n, (embedFin n z).1 k = 0 := fun k hk => by
      dsimp only [embedFin]; rw [dif_neg (by omega)]
    obtain ⟨k, hk⟩ := (embedFin n z).2.2.2
    have hkn : k ≤ n := by
      by_contra hgt
      have := hz_tail k (by omega)
      simp [this] at hk
    by_cases hzn0 : (embedFin n z).1 n = 0
    · have hk_lt : k < n := lt_of_le_of_ne hkn (fun h => by subst h; simp [hzn0] at hk)
      have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hk_lt
      let x : Fin n → ℝ := fun j => (embedFin n z).1 j.1
      have hx_norm : ‖x‖ = 1 := by
        refine pi_norm_eq_one x (fun j => SInf.coord_abs_le (embedFin n z) j.1) ?_
        exact ⟨⟨k, hk_lt⟩, hk⟩
      refine ⟨x, by rw [mem_closedBall_zero_iff, hx_norm], ?_⟩
      change pRP (phiSInf n x) = pRP (embedFin n z)
      congr 1
      apply SInf.ext
      intro j
      rw [phiSInf_apply (hx_norm.le) j, hx_norm]
      norm_num
      split_ifs with hjn
      · rfl
      · rcases eq_or_lt_of_le (not_lt.mp hjn) with rfl | hjgt
        · exact hzn0.symm
        · exact (hz_tail j hjgt).symm
    · by_cases hzn : 0 < (embedFin n z).1 n
      · refine ⟨psiSInf n (embedFin n z), ?_, ?_⟩
        · rw [mem_closedBall_zero_iff]
          set m := ‖fun j : Fin n => (embedFin n z).1 j.1‖
          have hm0 : 0 ≤ m := norm_nonneg _
          have hpos : 0 < m + (embedFin n z).1 n := by linarith
          have hpsi_eq : psiSInf n (embedFin n z) =
              (m + (embedFin n z).1 n)⁻¹ • (fun j : Fin n => (embedFin n z).1 j.1) := by
            ext j
            simp only [psiSInf, if_neg hzn0, if_pos hzn.le, one_mul, abs_of_pos hzn, Pi.smul_apply,
              smul_eq_mul]
            rw [div_eq_inv_mul, mul_comm]
          rw [hpsi_eq, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos, inv_mul_eq_div,
            div_le_one hpos]
          linarith
        · change pRP (phiSInf n (psiSInf n (embedFin n z))) = pRP (embedFin n z)
          rw [phiSInf_psiSInf (embedFin n z) hzn ⟨k, hkn, hk⟩ hz_tail]
      · have hzn_neg : (embedFin n z).1 n < 0 := lt_of_le_of_ne (not_lt.mp hzn) hzn0
        have hzn' : 0 ≤ ((-1 : ℤˣ) • embedFin n z).1 n := by
          simp only [SInf.smul_apply, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
            neg_mul, one_mul, Left.nonneg_neg_iff]
          exact hzn_neg.le
        have htail' : ∀ j > n, ((-1 : ℤˣ) • embedFin n z).1 j = 0 := fun j hj => by
          simp [hz_tail j hj]
        have hk' : |((-1 : ℤˣ) • embedFin n z).1 k| = 1 := by simp [hk]
        refine ⟨psiSInf n ((-1 : ℤˣ) • embedFin n z), ?_, ?_⟩
        · rw [mem_closedBall_zero_iff]
          set z' := (-1 : ℤˣ) • embedFin n z
          set m := ‖fun j : Fin n => z'.1 j.1‖
          have hm0 : 0 ≤ m := norm_nonneg _
          have hpos : 0 < m + z'.1 n := by
            rcases lt_or_eq_of_le hkn with hlt | rfl
            · have : 1 ≤ m := by
                have := norm_le_pi_norm (fun j : Fin n => z'.1 j.1) ⟨k, hlt⟩
                simpa [Real.norm_eq_abs, hk'] using this
              linarith
            · rw [abs_of_nonneg hzn'] at hk'; linarith
          have hpsi_eq : psiSInf n z' = (m + z'.1 n)⁻¹ • (fun j : Fin n => z'.1 j.1) := by
            ext j
            have hzn'_pos : 0 < z'.1 n := by
              simp only [z', SInf.smul_apply, Units.val_neg, Units.val_one, Int.cast_neg,
                Int.cast_one, neg_mul, one_mul]
              linarith
            simp only [psiSInf, if_neg hzn'_pos.ne', if_pos hzn', one_mul, abs_of_nonneg hzn',
              Pi.smul_apply, smul_eq_mul]
            rw [div_eq_inv_mul, mul_comm]
          rw [hpsi_eq, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos, inv_mul_eq_div,
            div_le_one hpos]
          linarith
        · change pRP (phiSInf n (psiSInf n ((-1 : ℤˣ) • embedFin n z))) = pRP (embedFin n z)
          have hzn'_pos : 0 < ((-1 : ℤˣ) • embedFin n z).1 n := by
            simp only [SInf.smul_apply, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
              neg_mul, one_mul]
            linarith
          rw [phiSInf_psiSInf _ hzn'_pos ⟨k, hkn, hk'⟩ htail']
          exact Quotient.sound ⟨-1, rfl⟩

instance : CWComplex (Set.univ : Set RPInf) where
  cell _ := PUnit
  map n _ := cellMapRP n
  source_eq n _ := rfl
  continuousOn n _ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hphi_cont : Continuous (fun x : closedBall (0 : Fin n → ℝ) 1 =>
        phiFin n x.1 (mem_closedBall_zero_iff.mp x.2)) := by
      refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
      have hr : Continuous (fun x : closedBall (0 : Fin n → ℝ) 1 => ‖x.1‖) :=
        continuous_subtype_val.norm
      have hs : Continuous (fun x : closedBall (0 : Fin n → ℝ) 1 => max ‖x.1‖ (1 - ‖x.1‖)) :=
        hr.max (continuous_const.sub hr)
      have hs_ne : ∀ x : closedBall (0 : Fin n → ℝ) 1, max ‖x.1‖ (1 - ‖x.1‖) ≠ 0 := fun x => by
        have hx1 : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
        linarith [le_max_left ‖x.1‖ (1 - ‖x.1‖), le_max_right ‖x.1‖ (1 - ‖x.1‖)]
      dsimp only [phiFin]
      split_ifs with hk
      · exact ((continuous_apply ⟨k.1, hk⟩).comp continuous_subtype_val).div hs hs_ne
      · exact (continuous_const.sub hr).div hs hs_ne
    exact (pRP_isQuotientCoveringMap.toIsQuotientMap.continuous.comp
      ((continuous_embedFin n).comp hphi_cont)).congr fun x => by
        have hx1 : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
        change pRP (embedFin n (phiFin n x.1 hx1)) = Set.domRestrict (closedBall 0 1) (⇑(cellMapRP n)) x
        dsimp only [Set.domRestrict_apply, cellMapRP, phiSInf]
        rw [dif_pos hx1]
  continuousOn_symm n _ := by
    intro y hy
    rcases hy with ⟨z, ⟨hzn, _⟩, rfl⟩
    have hopen : IsOpen { w : SInf | w.1 n ≠ 0 } :=
      (SInf.continuous_coord n).isOpen_preimage _ isOpen_ne
    have hpsi_cont : ContinuousAt (psiSInf n) z := by
      let U : Set SInf := { w : SInf | w.1 n ≠ 0 }
      have hU_cont : ContinuousOn (psiSInf n) U := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine continuous_pi fun k => ?_
        have hsgn_cont : Continuous (fun w : U => if 0 ≤ w.1.1 n then (1 : ℝ) else -1) := by
          rw [continuous_def]
          intro s _
          have hpos_open : IsOpen { w : U | 0 < w.1.1 n } :=
            isOpen_Ioi.preimage ((SInf.continuous_coord n).comp continuous_subtype_val)
          have hneg_open : IsOpen { w : U | w.1.1 n < 0 } :=
            isOpen_Iio.preimage ((SInf.continuous_coord n).comp continuous_subtype_val)
          have hclopen_pos : IsClopen { w : U | 0 ≤ w.1.1 n } := by
            have heq : { w : U | 0 ≤ w.1.1 n } = { w : U | 0 < w.1.1 n } := by
              ext w
              simp only [Set.mem_setOf_eq]
              exact ⟨fun hw => lt_of_le_of_ne hw (Ne.symm w.2), fun hw => hw.le⟩
            have hcompl : ({ w : U | 0 ≤ w.1.1 n })ᶜ = { w : U | w.1.1 n < 0 } := by
              ext w; simp
            exact ⟨by rw [← isOpen_compl_iff, hcompl]; exact hneg_open, heq ▸ hpos_open⟩
          rw [Set.preimage]
          by_cases h1 : (1 : ℝ) ∈ s <;> by_cases hm1 : (-1 : ℝ) ∈ s
          · have hset : { w : U | (if 0 ≤ w.1.1 n then (1 : ℝ) else -1) ∈ s } = Set.univ := by
              ext w
              by_cases hw : 0 ≤ w.1.1 n <;> simp [h1, hm1, hw]
            rw [hset]
            exact isOpen_univ
          · have hset : { w : U | (if 0 ≤ w.1.1 n then (1 : ℝ) else -1) ∈ s } =
                { w : U | 0 ≤ w.1.1 n } := by
              ext w
              by_cases hw : 0 ≤ w.1.1 n <;> simp [h1, hm1, hw]
            rw [hset]
            exact hclopen_pos.isOpen
          · have hset : { w : U | (if 0 ≤ w.1.1 n then (1 : ℝ) else -1) ∈ s } =
                { w : U | 0 ≤ w.1.1 n }ᶜ := by
              ext w
              by_cases hw : 0 ≤ w.1.1 n <;> simp [h1, hm1, hw]
            rw [hset]
            exact hclopen_pos.compl.isOpen
          · have hset : { w : U | (if 0 ≤ w.1.1 n then (1 : ℝ) else -1) ∈ s } = ∅ := by
              ext w
              by_cases hw : 0 ≤ w.1.1 n <;> simp [h1, hm1, hw]
            rw [hset]
            exact isOpen_empty
        have hdenom_cont : Continuous (fun w : U => ‖fun j : Fin n => w.1.1 j.1‖ + |w.1.1 n|) :=
          ((continuous_pi fun j : Fin n => (SInf.continuous_coord j.1).comp continuous_subtype_val).norm).add
            ((SInf.continuous_coord n).comp continuous_subtype_val).abs
        have hdenom_ne : ∀ w : U, ‖fun j : Fin n => w.1.1 j.1‖ + |w.1.1 n| ≠ 0 := fun w => by
          have : 0 < |w.1.1 n| := abs_pos.mpr w.2
          linarith [norm_nonneg (fun j : Fin n => w.1.1 j.1)]
        exact ((hsgn_cont.mul ((SInf.continuous_coord k.1).comp continuous_subtype_val)).div
          hdenom_cont hdenom_ne).congr fun w => by
            change _ = psiSInf n w.1 k
            dsimp only [psiSInf]
            rw [if_neg (show w.1.1 n ≠ 0 from w.2)]
            rfl
      exact hU_cont.continuousAt (hopen.mem_nhds hzn.ne')
    have hcomp_at : ContinuousAt (psiRP n ∘ pRP) z := by
      have : (psiRP n ∘ pRP) = psiSInf n := funext fun _ => rfl
      rw [this]
      exact hpsi_cont
    have hcont_at : ContinuousAt (psiRP n) (pRP z) := by
      rw [ContinuousAt, Filter.tendsto_def] at hcomp_at ⊢
      intro s hs
      have hpre : (psiRP n ∘ pRP) ⁻¹' s ∈ 𝓝 z := hcomp_at s hs
      have him_open : IsOpen (pRP '' interior ((psiRP n ∘ pRP) ⁻¹' s)) :=
        pRP_isQuotientCoveringMap.isOpenQuotientMap.isOpenMap _ isOpen_interior
      have hsub : pRP '' interior ((psiRP n ∘ pRP) ⁻¹' s) ⊆ (psiRP n) ⁻¹' s := by
        rintro _ ⟨w, hw, rfl⟩
        have hw' : w ∈ (psiRP n ∘ pRP) ⁻¹' s :=
          interior_subset (s := (psiRP n ∘ pRP) ⁻¹' s) hw
        exact hw'
      exact Filter.mem_of_superset
        (him_open.mem_nhds ⟨z, mem_interior_iff_mem_nhds.mpr hpre, rfl⟩) hsub
    exact hcont_at.continuousWithinAt
  pairwiseDisjoint' := by
    rintro ⟨n, ⟨⟩⟩ _ ⟨m, ⟨⟩⟩ _ hne
    rw [Function.onFun, Set.disjoint_iff]
    rintro y ⟨⟨x₁, hx₁, hy₁⟩, ⟨x₂, hx₂, hy₂⟩⟩
    apply hne
    rw [mem_ball_zero_iff] at hx₁ hx₂
    have hq : pRP (phiSInf n x₁) = pRP (phiSInf m x₂) := hy₁.trans hy₂.symm
    obtain ⟨u, hu⟩ := Quotient.exact hq
    have h1n : (phiSInf n x₁).1 n ≠ 0 := by
      rw [phiSInf_apply hx₁.le n, dif_neg (lt_irrefl n), if_pos rfl]
      have hs : 0 < max ‖x₁‖ (1 - ‖x₁‖) := by linarith [le_max_right ‖x₁‖ (1 - ‖x₁‖)]
      exact (div_pos (sub_pos.mpr hx₁) hs).ne'
    have h2m : (phiSInf m x₂).1 m ≠ 0 := by
      rw [phiSInf_apply hx₂.le m, dif_neg (lt_irrefl m), if_pos rfl]
      have hs : 0 < max ‖x₂‖ (1 - ‖x₂‖) := by linarith [le_max_right ‖x₂‖ (1 - ‖x₂‖)]
      exact (div_pos (sub_pos.mpr hx₂) hs).ne'
    have hn_le_m : n ≤ m := by
      by_contra hgt
      have hgt' : m < n := Nat.lt_of_not_le hgt
      have hzero : (phiSInf m x₂).1 n = 0 := by
        rw [phiSInf_apply hx₂.le n, dif_neg (not_lt.mpr hgt'.le), if_neg hgt'.ne']
      have hcoord := congrArg (fun z : SInf => z.1 n) hu
      dsimp only [SInf.smul_apply] at hcoord
      rw [hzero, mul_zero] at hcoord
      exact h1n hcoord.symm
    have hm_le_n : m ≤ n := by
      by_contra hgt
      have hgt' : n < m := Nat.lt_of_not_le hgt
      have hzero : (phiSInf n x₁).1 m = 0 := by
        rw [phiSInf_apply hx₁.le m, dif_neg (not_lt.mpr hgt'.le), if_neg hgt'.ne']
      have hcoord := congrArg (fun z : SInf => z.1 m) hu
      dsimp only [SInf.smul_apply] at hcoord
      rw [hzero] at hcoord
      exact h2m ((mul_eq_zero.mp hcoord).resolve_left (intUnit_ne_zero u))
    have : n = m := le_antisymm hn_le_m hm_le_n
    subst this
    rfl
  mapsTo' n _ := by
    by_cases hn : n = 0
    · subst hn
      refine ⟨fun _ => ∅, fun x hx => ?_⟩
      rw [mem_sphere_zero_iff_norm] at hx
      have : ‖x‖ = 0 := norm_eq_zero.mpr (Subsingleton.elim x 0)
      linarith
    · refine ⟨fun m => if m + 1 = n then Finset.univ else ∅, fun x hx => ?_⟩
      rw [mem_sphere_zero_iff_norm] at hx
      simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop]
      refine ⟨n - 1, by omega, (), ?_, ?_⟩
      · simp [show n - 1 + 1 = n by omega]
      · have hm_eq : cellMapRP (n - 1) '' closedBall 0 1 = pRP '' Set.range (embedFin (n - 1)) :=
          cellMapRP_closedImage (n - 1)
        change cellMapRP n x ∈ cellMapRP (n - 1) '' closedBall 0 1
        rw [hm_eq]
        have hsub : ∃ z : FinSphere (n - 1), embedFin (n - 1) z = phiSInf n x := by
          refine ⟨⟨fun i => (phiSInf n x).1 i.1, ?_⟩, ?_⟩
          · refine pi_norm_eq_one _ (fun i => (phiSInf n x).2.2.1 i.1) ?_
            obtain ⟨k, hk⟩ := (phiSInf n x).2.2.2
            have hkn : k < n := by
              by_contra hge
              have hzero : (phiSInf n x).1 k = 0 := by
                rw [phiSInf_apply hx.le k, dif_neg (by omega)]
                split_ifs with hkeq
                · subst hkeq; simp [hx]
                · rfl
              simp [hzero] at hk
            exact ⟨⟨k, by omega⟩, hk⟩
          · apply SInf.ext
            intro k
            by_cases hk : k < n
            · have hkn1 : k < n - 1 + 1 := by omega
              dsimp only [embedFin]; rw [dif_pos hkn1]
            · have hkn1 : ¬(k < n - 1 + 1) := by omega
              dsimp only [embedFin]
              rw [dif_neg hkn1, phiSInf_apply hx.le k, dif_neg hk]
              split_ifs with hkeq
              · subst hkeq; simp [hx]
              · rfl
        obtain ⟨z, hz⟩ := hsub
        exact ⟨embedFin (n - 1) z, ⟨z, rfl⟩, congrArg pRP hz⟩
  closed' A _ hA := by
    rw [← pRP_isQuotientCoveringMap.toIsQuotientMap.isClosed_preimage, isClosed_SInf_iff]
    intro n
    have heq : embedFin n ⁻¹' (pRP ⁻¹' A) =
        embedFin n ⁻¹' (pRP ⁻¹' (A ∩ cellMapRP n '' closedBall 0 1)) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_inter_iff]
      rw [iff_self_and]
      intro _
      rw [cellMapRP_closedImage n]
      exact ⟨embedFin n z, ⟨z, rfl⟩, rfl⟩
    rw [heq]
    exact (hA n ()).preimage (pRP_isQuotientCoveringMap.toIsQuotientMap.continuous.comp
      (continuous_embedFin n))
  union' := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    induction y using Quotient.inductionOn with | _ x =>
    obtain ⟨n, z, rfl⟩ := SInf.exists_embedFin x
    refine ⟨n, (), ?_⟩
    change pRP (embedFin n z) ∈ cellMapRP n '' closedBall 0 1
    rw [cellMapRP_closedImage n]
    exact ⟨embedFin n z, ⟨z, rfl⟩, rfl⟩

def RPInfSpace : Space where
  carrier := RPInf
  pt := pRP e0
  isVertex := ⟨(), by
    change pRP (phiSInf 0 0) = pRP e0
    congr 1
    apply SInf.ext
    intro k
    simp only [phiSInf, norm_zero, zero_le_one, ↓reduceDIte, embedFin, phiFin, e0, SInf.e]
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : ¬(k < 0 + 1) := by omega
      simp [hk1, hk]⟩

noncomputable def psi (Z : Space) (f : Based Z RPInfSpace) : Pi1 Z →* ℤˣ :=
  let iso : (ℤˣ)ᵐᵒᵖ ≃* ℤˣ :=
    { toFun := MulOpposite.unop
      invFun := MulOpposite.op
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => mul_comm _ _ }
  iso.toMonoidHom.comp
    ((pRP_isQuotientCoveringMap.fundamentalGroupToMulOpposite ⟨e0, rfl⟩).comp (pi1Map f))

def constBased (U V : Space) : Based U V := ⟨ContinuousMap.const _ V.pt, rfl⟩

lemma psi_congr {Z : Space} (f g : Based Z RPInfSpace) (h : same f g) :
    psi Z f = psi Z g := by
  simp only [psi, pi1Map_congr f g h]

lemma psi_comp {A X : Space} (f : Based A X) (g : Based X RPInfSpace) :
    psi A (thenMap f g) = (psi X g).comp (pi1Map f) := by
  simp only [psi, pi1Map_comp]
  rfl

lemma psi_const (Z : Space) : psi Z (constBased Z RPInfSpace) = 1 := by
  refine MonoidHom.ext fun p => ?_
  have hconst : pi1Map (constBased Z RPInfSpace) p = 1 := by
    simp only [pi1Map, constBased, FundamentalGroup.mapOfEq_apply]
    induction p using Path.Homotopic.Quotient.ind with
    | _ γ =>
      rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
      change Path.Homotopic.Quotient.mk _ = (1 : Pi1 RPInfSpace)
      rw [FundamentalGroup.one_def, ← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq]
      exact ⟨{
        toFun := fun _ => RPInfSpace.pt
        continuous_toFun := continuous_const
        map_zero_left := fun _ => rfl
        map_one_left := fun _ => rfl
        prop' := fun _ _ _ => rfl
      }⟩
  change MulOpposite.unop
    (pRP_isQuotientCoveringMap.fundamentalGroupToMulOpposite ⟨e0, rfl⟩
      (pi1Map (constBased Z RPInfSpace) p)) = 1
  rw [hconst]
  erw [MonoidHom.map_one]
  rfl

lemma h1_RPInf_nontrivial : Nontrivial (H1Obj RPInfSpace) := by
  have ⟨g, hg⟩ : ∃ g : Pi1 RPInfSpace,
      pRP_isQuotientCoveringMap.fundamentalGroupToMulOpposite ⟨e0, rfl⟩ g = MulOpposite.op (-1 : ℤˣ) :=
    pRP_isQuotientCoveringMap.fundamentalGroupToMulOpposite_surjective
      (e := ⟨e0, rfl⟩) (MulOpposite.op (-1 : ℤˣ))
  refine ⟨⟨h1Mk g, 0, fun h => ?_⟩⟩
  have h1 : h1Mk g = h1Mk (1 : Pi1 RPInfSpace) := h
  have hmem : g ∈ sqSubgroup RPInfSpace := by
    haveI : (sqSubgroup RPInfSpace).Normal := sqSubgroup_normal RPInfSpace
    have h := Additive.ofMul.injective h1
    exact (QuotientGroup.eq_one_iff (N := sqSubgroup RPInfSpace) g).mp h
  let χ : Pi1 RPInfSpace →* ℤˣ := psi RPInfSpace (identity RPInfSpace)
  have hχ_mem : ∀ z ∈ Subgroup.closure { x : Pi1 RPInfSpace | ∃ a, a * a = x }, χ z = 1 := by
    intro z hz
    induction hz using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨a, rfl⟩
      rw [MonoidHom.map_mul]
      rcases Int.units_eq_one_or (χ a) with ha | ha <;> simp [ha]
    | one => exact MonoidHom.map_one χ
    | mul a b _ _ ha hb => rw [MonoidHom.map_mul, ha, hb, mul_one]
    | inv a _ ha => rw [MonoidHom.map_inv, ha, inv_one]
  have hχ1 : χ g = 1 := hχ_mem g hmem
  have hχm1 : χ g = -1 := by
    simp only [χ, psi, pi1Map_id, MonoidHom.comp_id, MonoidHom.coe_comp, Function.comp_apply,
      MonoidHom.coe_mk, OneHom.coe_mk]
    change MulOpposite.unop (pRP_isQuotientCoveringMap.fundamentalGroupToMulOpposite ⟨e0, rfl⟩ g) = -1
    rw [hg, MulOpposite.unop_op]
  rw [hχ1] at hχm1
  exact absurd hχm1 (by decide)

end SectionB

/-! ## Section C: General CW complex topology lemmas and local contractibility -/

noncomputable section SectionC

lemma cw_isClosed_in_open {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    {U : Set X} (hU : IsOpen U) {B : Set X} (_ : B ⊆ U)
    (hB : ∀ n (i : RelCWComplex.cell (Set.univ : Set X) n),
      IsClosed (((Subtype.val : U → X) ⁻¹' B) ∩
        ((Subtype.val : U → X) ⁻¹' RelCWComplex.closedCell (C := (Set.univ : Set X)) n i))) :
    IsClosed ((Subtype.val : U → X) ⁻¹' B) := by
  let F : Set X := B ∪ Uᶜ
  have hF_closed : IsClosed F := by
    refine (CWComplex.closed (Set.univ : Set X) F (Set.subset_univ _)).mpr fun n i => ?_
    let K_U : Set U := ((Subtype.val : U → X) ⁻¹' B) ∩
      ((Subtype.val : U → X) ⁻¹' RelCWComplex.closedCell (C := (Set.univ : Set X)) n i)
    let W_X : Set X := (Subtype.val : U → X) '' K_Uᶜ
    have hW_open : IsOpen W_X :=
      hU.isOpenEmbedding_subtypeVal.isOpenMap _ (hB n i).isOpen_compl
    have h_eq : F ∩ RelCWComplex.closedCell (C := (Set.univ : Set X)) n i =
        W_Xᶜ ∩ RelCWComplex.closedCell (C := (Set.univ : Set X)) n i := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff, F, W_X, K_U,
        Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨hxF, hxC⟩
        refine ⟨fun ⟨u, huK, hu_eq⟩ => ?_, hxC⟩
        apply huK
        rw [hu_eq]
        rcases hxF with hxB | hxUc
        · exact ⟨hxB, hxC⟩
        · exact absurd (hu_eq ▸ u.2) hxUc
      · rintro ⟨hxW, hxC⟩
        refine ⟨?_, hxC⟩
        by_cases hxU : x ∈ U
        · left
          by_contra hxB
          exact hxW ⟨⟨x, hxU⟩, fun ⟨h1, _⟩ => hxB h1, rfl⟩
        · right
          exact hxU
    rw [h_eq]
    exact hW_open.isClosed_compl.inter RelCWComplex.isClosed_closedCell
  have hpre : (Subtype.val : U → X) ⁻¹' F = (Subtype.val : U → X) ⁻¹' B := by
    ext u
    simp [F, u.2]
  rw [← hpre]
  exact hF_closed.preimage continuous_subtype_val

lemma cw_continuous_of_closedCell {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] {U : Set X} (hU : IsOpen U)
    {Y : Type*} [TopologicalSpace Y] (f : U → Y)
    (hf : ∀ n (i : RelCWComplex.cell (Set.univ : Set X) n),
      Continuous (fun p : (Subtype.val : U → X) ⁻¹'
        RelCWComplex.closedCell (C := (Set.univ : Set X)) n i => f p.1)) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro F hF
  let B : Set X := (Subtype.val : U → X) '' (f ⁻¹' F)
  have hB_sub : B ⊆ U := Subtype.coe_image_subset U _
  have hpre : (Subtype.val : U → X) ⁻¹' B = f ⁻¹' F := by
    ext u
    simp [B]
  rw [← hpre]
  refine cw_isClosed_in_open hU hB_sub fun n i => ?_
  let K : Set U := (Subtype.val : U → X) ⁻¹'
    RelCWComplex.closedCell (C := (Set.univ : Set X)) n i
  have hK_closed : IsClosed K :=
    RelCWComplex.isClosed_closedCell.preimage continuous_subtype_val
  let S_K : Set K := (fun p : K => f p.1) ⁻¹' F
  have hSK_closed : IsClosed S_K := hF.preimage (hf n i)
  have him_closed : IsClosed ((Subtype.val : K → U) '' S_K) :=
    hK_closed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hSK_closed
  have him_eq : (Subtype.val : K → U) '' S_K =
      ((Subtype.val : U → X) ⁻¹' B) ∩
        ((Subtype.val : U → X) ⁻¹' RelCWComplex.closedCell (C := (Set.univ : Set X)) n i) := by
    ext u
    simp only [Set.mem_image, Set.mem_preimage, S_K, K, B, Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨u', hu'C⟩, hu'F, rfl⟩
      exact ⟨⟨u', hu'F, rfl⟩, hu'C⟩
    · rintro ⟨⟨u', hu'F, hu'_eq⟩, huC⟩
      have hu_eq : u' = u := Subtype.ext hu'_eq
      subst hu_eq
      exact ⟨⟨u', huC⟩, hu'F, rfl⟩
  rw [← him_eq]
  exact him_closed

lemma cw_continuous_prod_I {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] {U : Set X} (hU : IsOpen U)
    {Y : Type*} [TopologicalSpace Y] (H : I × U → Y)
    (hH : ∀ n (i : RelCWComplex.cell (Set.univ : Set X) n),
      Continuous (fun p : I × ((Subtype.val : U → X) ⁻¹'
        RelCWComplex.closedCell (C := (Set.univ : Set X)) n i) => H (p.1, p.2.1))) :
    Continuous H := by
  have ht_cont : ∀ u : U, Continuous (fun t : I => H (t, u)) := by
    intro u
    have hu_mem : u.1 ∈ (Set.univ : Set X) := trivial
    rw [← CWComplex.union (C := (Set.univ : Set X))] at hu_mem
    simp only [Set.mem_iUnion] at hu_mem
    obtain ⟨n, i, hni⟩ := hu_mem
    exact (hH n i).comp (continuous_id.prodMk continuous_const :
      Continuous fun t : I => (t, (⟨u, hni⟩ :
        (Subtype.val : U → X) ⁻¹' RelCWComplex.closedCell (C := (Set.univ : Set X)) n i)))
  let g : U → C(I, Y) := fun u => ⟨fun t => H (t, u), ht_cont u⟩
  have hg_cont : Continuous g := by
    refine cw_continuous_of_closedCell hU g fun n i => ?_
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hswap : (Function.uncurry fun (p : (Subtype.val : U → X) ⁻¹'
        RelCWComplex.closedCell (C := (Set.univ : Set X)) n i) (t : I) => g p.1 t) =
        (fun q : ((Subtype.val : U → X) ⁻¹'
          RelCWComplex.closedCell (C := (Set.univ : Set X)) n i) × I => H (q.2, q.1.1)) := rfl
    rw [hswap]
    exact (hH n i).comp (continuous_snd.prodMk continuous_fst)
  have hH' : H = (fun p : I × U => g p.2 p.1) := by
    ext ⟨t, u⟩; rfl
  rw [hH']
  exact continuous_eval.comp (hg_cont.comp continuous_snd |>.prodMk continuous_fst)

lemma cw_covering_continuous_of_closedCell {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] {E : Type*} [TopologicalSpace E] {q : E → X}
    (hq : IsCoveringMap q) {Y : Type*} [TopologicalSpace Y] (g : E → Y)
    (hg : ∀ n (i : RelCWComplex.cell (Set.univ : Set X) n),
      Continuous (fun p : q ⁻¹' RelCWComplex.closedCell (C := (Set.univ : Set X)) n i => g p.1)) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  intro e₀
  obtain ⟨φ, he₀, hφ_eq⟩ := hq.isLocalHomeomorph e₀
  let h : φ.target → Y := fun u => g (φ.symm u.1)
  have hh_cont : Continuous h := by
    refine cw_continuous_of_closedCell φ.open_target h fun n i => ?_
    let K_U := (Subtype.val : φ.target → X) ⁻¹'
      RelCWComplex.closedCell (C := (Set.univ : Set X)) n i
    have hs_cont : Continuous (fun p : K_U => φ.symm p.1.1) :=
      φ.continuousOn_symm.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        fun p => p.1.2
    have hs_mem : ∀ p : K_U, φ.symm p.1.1 ∈
        q ⁻¹' RelCWComplex.closedCell (C := (Set.univ : Set X)) n i := fun p => by
      rw [Set.mem_preimage, hφ_eq]
      change φ (φ.symm p.1.1) ∈ RelCWComplex.closedCell (C := (Set.univ : Set X)) n i
      rw [φ.right_inv p.1.2]
      exact p.2
    let lift : K_U → q ⁻¹' RelCWComplex.closedCell (C := (Set.univ : Set X)) n i :=
      fun p => ⟨φ.symm p.1.1, hs_mem p⟩
    have hlift_cont : Continuous lift := Continuous.subtype_mk hs_cont _
    exact (hg n i).comp hlift_cont
  have hcomp : ContinuousAt (fun e : φ.source => h ⟨φ e.1, φ.map_source e.2⟩)
      ⟨e₀, he₀⟩ :=
    (hh_cont.comp (Continuous.subtype_mk
      (φ.continuousOn.comp_continuous continuous_subtype_val fun e => e.2) _)).continuousAt
  have h_eq : ∀ e : φ.source, h ⟨φ e.1, φ.map_source e.2⟩ = g e.1 := fun e => by
    simp only [h]
    rw [φ.left_inv e.2]
  have hg_src : ContinuousOn g φ.source := by
    rw [continuousOn_iff_continuous_restrict]
    exact (hh_cont.comp (Continuous.subtype_mk
      (φ.continuousOn.comp_continuous continuous_subtype_val fun e => e.2) _)).congr h_eq
  exact hg_src.continuousAt (φ.open_source.mem_nhds he₀)

private def cwCollar {X : Type} [TopologicalSpace X] [CWComplex (Set.univ : Set X)]
    (S W : Set X) (m : ℕ) (e : RelCWComplex.cell (Set.univ : Set X) m) :
    Set (Fin m → ℝ) :=
  { y | 1 / 2 < ‖y‖ ∧ ‖y‖ ≤ 1 ∧
    RelCWComplex.map (C := (Set.univ : Set X)) m e (‖y‖⁻¹ • y) ∈ S ∧
    ∀ s : I, RelCWComplex.map (C := (Set.univ : Set X)) m e
      (((1 - (s : ℝ)) + (s : ℝ) / ‖y‖) • y) ∈ W }

private lemma cwCollar_ray_coeff_mem {r : ℝ} (hr0 : 1 / 2 < r) (hr1 : r ≤ 1) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    1 / 2 < ((1 - s) + s / r) * r ∧ ((1 - s) + s / r) * r ≤ 1 := by
  have hrpos : 0 < r := by linarith
  have hmul : ((1 - s) + s / r) * r = (1 - s) * r + s := by
    field_simp [hrpos.ne']
  rw [hmul]
  constructor
  · nlinarith
  · nlinarith

private lemma cwCollar_ray_in_collar {X : Type} [TopologicalSpace X] [CWComplex (Set.univ : Set X)]
    {S W : Set X} {m : ℕ} {e : RelCWComplex.cell (Set.univ : Set X) m}
    {y : Fin m → ℝ} (hy : y ∈ cwCollar S W m e) (s : I) :
    (((1 - (s : ℝ)) + (s : ℝ) / ‖y‖) • y) ∈ cwCollar S W m e := by
  rcases hy with ⟨hr0, hr1, hyS, hyW⟩
  have hrpos : 0 < ‖y‖ := by linarith
  have hc_pos : 0 < (1 - (s : ℝ)) + (s : ℝ) / ‖y‖ := by
    have h1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
    have h2 : 0 ≤ (s : ℝ) / ‖y‖ := div_nonneg s.2.1 hrpos.le
    by_cases hs0 : (s : ℝ) = 0
    · simp [hs0]
    · have hspos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
      have hdiv : 0 < (s : ℝ) / ‖y‖ := div_pos hspos hrpos
      linarith
  have hnorm : ‖((1 - (s : ℝ)) + (s : ℝ) / ‖y‖) • y‖ =
      ((1 - (s : ℝ)) + (s : ℝ) / ‖y‖) * ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
  obtain ⟨hlow, hhigh⟩ := cwCollar_ray_coeff_mem hr0 hr1 s.2.1 s.2.2
  refine ⟨hnorm ▸ hlow, hnorm ▸ hhigh, ?_, ?_⟩
  · have hunit : ‖((1 - (s : ℝ)) + (s : ℝ) / ‖y‖) • y‖⁻¹ •
        (((1 - (s : ℝ)) + (s : ℝ) / ‖y‖) • y) = ‖y‖⁻¹ • y := by
      rw [hnorm, smul_smul, show (((1 - (s : ℝ)) + (s : ℝ) / ‖y‖) * ‖y‖)⁻¹ *
        ((1 - (s : ℝ)) + (s : ℝ) / ‖y‖) = ‖y‖⁻¹ by
          rw [mul_inv, mul_comm (((1 - (s : ℝ)) + (s : ℝ) / ‖y‖)⁻¹), mul_assoc,
            inv_mul_cancel₀ hc_pos.ne', mul_one]]
    rw [hunit]
    exact hyS
  · intro s'
    let s''val : ℝ := 1 - (1 - (s' : ℝ)) * (1 - (s : ℝ))
    have hs''_mem : s''val ∈ I := by
      have hs0 := s.2.1
      have hs'0 := s'.2.1
      have h1 : 0 ≤ 1 - (s' : ℝ) := sub_nonneg.mpr s'.2.2
      have h2 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
      have h1' : 1 - (s' : ℝ) ≤ 1 := by linarith
      have h2' : 1 - (s : ℝ) ≤ 1 := by linarith
      constructor
      · dsimp [s''val]; nlinarith
      · dsimp [s''val]; nlinarith
    let s'' : I := ⟨s''val, hs''_mem⟩
    have hpt : ((1 - (s' : ℝ)) + (s' : ℝ) / ‖((1 - (s : ℝ)) + (s : ℝ) / ‖y‖) • y‖) •
        (((1 - (s : ℝ)) + (s : ℝ) / ‖y‖) • y) =
        ((1 - (s'' : ℝ)) + (s'' : ℝ) / ‖y‖) • y := by
      rw [hnorm, smul_smul]
      refine congrArg (fun c : ℝ => c • y) ?_
      have hs0' : (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := s.2
      have hs'0' : (s' : ℝ) ∈ Set.Icc (0 : ℝ) 1 := s'.2
      have hterm1 : ((1 - (s' : ℝ)) * ((1 - (s : ℝ)) + (s : ℝ) / ‖y‖)) =
          (1 - (s' : ℝ)) * (1 - (s : ℝ)) + ((1 - (s' : ℝ)) * (s : ℝ)) / ‖y‖ := by
        ring
      have hterm2 : ((s' : ℝ) / (((1 - (s : ℝ)) + (s : ℝ) / ‖y‖) * ‖y‖)) *
          ((1 - (s : ℝ)) + (s : ℝ) / ‖y‖) = (s' : ℝ) / ‖y‖ := by
        rw [div_eq_mul_inv, mul_inv, mul_comm (((1 - (s : ℝ)) + (s : ℝ) / ‖y‖)⁻¹) ‖y‖⁻¹,
          mul_assoc, mul_assoc, inv_mul_cancel₀ hc_pos.ne', mul_one, ← div_eq_mul_inv]
      calc ((1 - (s' : ℝ)) + (s' : ℝ) / (((1 - (s : ℝ)) + (s : ℝ) / ‖y‖) * ‖y‖)) *
            ((1 - (s : ℝ)) + (s : ℝ) / ‖y‖)
          = (1 - (s' : ℝ)) * ((1 - (s : ℝ)) + (s : ℝ) / ‖y‖) +
            ((s' : ℝ) / (((1 - (s : ℝ)) + (s : ℝ) / ‖y‖) * ‖y‖)) *
              ((1 - (s : ℝ)) + (s : ℝ) / ‖y‖) := by ring
        _ = ((1 - (s' : ℝ)) * (1 - (s : ℝ)) + ((1 - (s' : ℝ)) * (s : ℝ)) / ‖y‖) +
            (s' : ℝ) / ‖y‖ := by rw [hterm1, hterm2]
        _ = (1 - (s'' : ℝ)) + (s'' : ℝ) / ‖y‖ := by
            change ((1 - (s' : ℝ)) * (1 - (s : ℝ)) + ((1 - (s' : ℝ)) * (s : ℝ)) / ‖y‖) +
              (s' : ℝ) / ‖y‖ = (1 - s''val) + s''val / ‖y‖
            dsimp only [s''val]
            rw [add_assoc, ← add_div]
            congr 1 <;> ring
    rw [hpt]
    exact hyW s''

private lemma continuousOn_biUnion_finset_of_isClosed {α β ι : Type*}
    [TopologicalSpace α] [TopologicalSpace β] {f : α → β} (s : Finset ι)
    {p : ι → Set α} (hc : ∀ i ∈ s, IsClosed (p i)) (hf : ∀ i ∈ s, ContinuousOn f (p i)) :
    ContinuousOn f (⋃ i ∈ s, p i) := by
  classical
  have hbiUnion_insert : ∀ (i : ι) (t : Finset ι),
      (⋃ j ∈ insert i t, p j) = p i ∪ ⋃ j ∈ t, p j := by
    intro i t; ext x; simp
  have hisClosed : ∀ t : Finset ι, (∀ i ∈ t, IsClosed (p i)) → IsClosed (⋃ i ∈ t, p i) := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t _ ih =>
      rw [hbiUnion_insert]
      exact (ht i (Finset.mem_insert_self _ _)).union
        (ih fun j hj => ht j (Finset.mem_insert_of_mem hj))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [hbiUnion_insert]
    exact (hf i (Finset.mem_insert_self _ _)).union_of_isClosed
      (ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
          (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
      (hc i (Finset.mem_insert_self _ _))
      (hisClosed s fun j hj => hc j (Finset.mem_insert_of_mem hj))

private lemma continuous_of_comp_isClosedMap_preimage {A B S : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace S]
    {s : Set B} {f : A → B} (hf_closed : IsClosedMap f) (hf_surj : Function.Surjective f)
    (g : s → S)
    (hg : Continuous (fun a : f ⁻¹' s => g ⟨f a.1, a.2⟩)) :
    Continuous g := by
  rw [continuous_iff_isClosed]
  intro K hK
  let K_A : Set (f ⁻¹' s) := (fun a : f ⁻¹' s => g ⟨f a.1, a.2⟩) ⁻¹' K
  have hKA_closed : IsClosed K_A := hK.preimage hg
  rw [isClosed_induced_iff] at hKA_closed ⊢
  obtain ⟨C, hC_closed, hC_eq⟩ := hKA_closed
  refine ⟨f '' C, hf_closed C hC_closed, ?_⟩
  ext ⟨b, hbs⟩
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨a, haC, ha_eq⟩
    have ha_pre : a ∈ f ⁻¹' s := by rw [Set.mem_preimage, ha_eq]; exact hbs
    have hmem : (⟨a, ha_pre⟩ : f ⁻¹' s) ∈ (Subtype.val : f ⁻¹' s → A) ⁻¹' C := haC
    rw [hC_eq] at hmem
    change g ⟨f a, ha_pre⟩ ∈ K at hmem
    simpa only [ha_eq] using hmem
  · intro hbK
    obtain ⟨a, rfl⟩ := hf_surj b
    have hmem : (⟨a, hbs⟩ : f ⁻¹' s) ∈ K_A := hbK
    rw [← hC_eq] at hmem
    exact ⟨a, hmem, rfl⟩

lemma cw_locally_contractible {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] (x₀ : X) {W : Set X} (hW : IsOpen W) (hxW : x₀ ∈ W) :
    ∃ (U : Set X) (_ : IsOpen U) (hxU : x₀ ∈ U), U ⊆ W ∧
      ∃ H : C(I × U, U), (∀ y : U, H (0, y) = y) ∧ (∀ y : U, H (1, y) = ⟨x₀, hxU⟩) := by
  have hx_mem : x₀ ∈ (Set.univ : Set X) := trivial
  rw [← CWComplex.iUnion_openCell_eq_complex (C := (Set.univ : Set X))] at hx_mem
  simp only [Set.mem_iUnion] at hx_mem
  obtain ⟨n₀, i₀, hi₀⟩ := hx_mem
  let φ₀ := RelCWComplex.map (C := (Set.univ : Set X)) n₀ i₀
  obtain ⟨y₀, hy₀_ball, hy₀_eq⟩ := hi₀
  have hφ₀_cont : Continuous (fun y : closedBall (0 : Fin n₀ → ℝ) 1 => φ₀ y.1) :=
    continuousOn_iff_continuous_restrict.mp (RelCWComplex.continuousOn n₀ i₀)
  have hball_open : IsOpen { y : Fin n₀ → ℝ | y ∈ ball (0 : Fin n₀ → ℝ) 1 ∧ φ₀ y ∈ W } := by
    have hcont_ball : ContinuousOn φ₀ (ball (0 : Fin n₀ → ℝ) 1) :=
      (RelCWComplex.continuousOn n₀ i₀).mono Metric.ball_subset_closedBall
    exact hcont_ball.isOpen_inter_preimage Metric.isOpen_ball hW
  have hy₀_mem : y₀ ∈ { y : Fin n₀ → ℝ | y ∈ ball (0 : Fin n₀ → ℝ) 1 ∧ φ₀ y ∈ W } :=
    ⟨hy₀_ball, hy₀_eq ▸ hxW⟩
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hball_open y₀ hy₀_mem
  let B₀ : Set (Fin n₀ → ℝ) := Metric.ball y₀ ε
  have hB₀_ball : B₀ ⊆ ball (0 : Fin n₀ → ℝ) 1 := fun y hy => (hε_sub hy).1
  have hB₀_W : φ₀ '' B₀ ⊆ W := by rintro _ ⟨y, hy, rfl⟩; exact (hε_sub hy).2
  have hB₀_conv : ∀ t : I, ∀ y ∈ B₀, (1 - (t : ℝ)) • y + (t : ℝ) • y₀ ∈ B₀ := by
    intro t y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have hdiff : ((1 - (t : ℝ)) • y + (t : ℝ) • y₀) - y₀ = (1 - (t : ℝ)) • (y - y₀) := by
      ext j; simp; ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.2.2)]
    calc (1 - (t : ℝ)) * ‖y - y₀‖ ≤ 1 * ‖y - y₀‖ :=
          mul_le_mul_of_nonneg_right (sub_le_self 1 t.2.1) (norm_nonneg _)
      _ = ‖y - y₀‖ := one_mul _
      _ < ε := hy
  let U₀ : Set X := φ₀ '' B₀
  have hU₀_sub_open : U₀ ⊆ RelCWComplex.openCell (C := (Set.univ : Set X)) n₀ i₀ := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hB₀_ball hy, rfl⟩
  let U_stage : ℕ → Set X := Nat.rec U₀ (fun d S =>
    S ∪ ⋃ e : RelCWComplex.cell (Set.univ : Set X) (n₀ + d + 1),
      RelCWComplex.map (C := (Set.univ : Set X)) (n₀ + d + 1) e ''
        cwCollar S W (n₀ + d + 1) e)
  have hU_mono : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → U_stage d₁ ⊆ U_stage d₂ := by
    intro d₁ d₂ hle
    induction hle with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans Set.subset_union_left
  have hU_W : ∀ d, U_stage d ⊆ W := by
    intro d
    induction d with
    | zero => exact hB₀_W
    | succ d ih =>
      apply Set.union_subset ih
      simp only [Set.iUnion_subset_iff, Set.image_subset_iff]
      intro e y hy
      have h0 := hy.2.2.2 0
      simpa using h0
  have hU_skel : ∀ d, U_stage d ⊆
      (RelCWComplex.skeleton (Set.univ : Set X) (n₀ + d) : Set X) := by
    intro d
    induction d with
    | zero =>
      refine hU₀_sub_open.trans ?_
      exact RelCWComplex.openCell_subset_skeleton n₀ i₀
    | succ d ih =>
      refine Set.union_subset (ih.trans (RelCWComplex.skeleton_mono (by exact_mod_cast Nat.le_succ _))) ?_
      simp only [Set.iUnion_subset_iff, Set.image_subset_iff]
      intro e y hy
      have hycb : y ∈ closedBall (0 : Fin (n₀ + d + 1) → ℝ) 1 := mem_closedBall_zero_iff.mpr hy.2.1
      have hcell : RelCWComplex.map (C := (Set.univ : Set X)) (n₀ + d + 1) e y ∈
          RelCWComplex.closedCell (C := (Set.univ : Set X)) (n₀ + d + 1) e :=
        ⟨y, hycb, rfl⟩
      exact RelCWComplex.closedCell_subset_skeleton (n₀ + d + 1) e hcell
  have hU_open_cell : ∀ d k, k ≤ n₀ + d →
      ∀ j : RelCWComplex.cell (Set.univ : Set X) k,
        IsOpen ((Subtype.val : closedBall (0 : Fin k → ℝ) 1 → Fin k → ℝ) ⁻¹'
          (RelCWComplex.map (C := (Set.univ : Set X)) k j ⁻¹' U_stage d)) := by
    intro d
    induction d with
    | zero =>
      intro k hk j
      by_cases hki : k = n₀
      · subst hki
        by_cases hji : j = i₀
        · subst hji
          have heq : (Subtype.val : closedBall (0 : Fin k → ℝ) 1 → Fin k → ℝ) ⁻¹'
              (RelCWComplex.map (C := (Set.univ : Set X)) k j ⁻¹' U_stage 0) =
              (Subtype.val : closedBall (0 : Fin k → ℝ) 1 → Fin k → ℝ) ⁻¹' B₀ := by
            ext y
            simp only [Set.mem_preimage, U_stage, U₀]
            constructor
            · rintro ⟨y', hy', hy'_eq⟩
              have hy_ball : y.1 ∈ ball (0 : Fin k → ℝ) 1 := by
                rw [mem_ball_zero_iff]
                by_contra hlt
                have hy1 : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) (not_lt.mp hlt)
                have hyF : RelCWComplex.map (C := (Set.univ : Set X)) k j y.1 ∈
                    RelCWComplex.cellFrontier (C := (Set.univ : Set X)) k j :=
                  ⟨y.1, mem_sphere_zero_iff_norm.mpr hy1, rfl⟩
                have hS := RelCWComplex.cellFrontier_subset_skeletonLT k j hyF
                have hO : RelCWComplex.map (C := (Set.univ : Set X)) k j y' ∈
                    RelCWComplex.openCell (C := (Set.univ : Set X)) k j :=
                  ⟨y', hB₀_ball hy', rfl⟩
                rw [hy'_eq] at hO
                have hdisj := RelCWComplex.disjoint_skeletonLT_openCell (C := (Set.univ : Set X))
                  (n := k) (m := k) (j := j) le_rfl
                exact Set.disjoint_left.mp hdisj hS hO
              have hinj := (RelCWComplex.map (C := (Set.univ : Set X)) k j).injOn
              have hy'_cb : y' ∈ (RelCWComplex.map (C := (Set.univ : Set X)) k j).source := by
                rw [RelCWComplex.source_eq]; exact hB₀_ball hy'
              have hy_cb : y.1 ∈ (RelCWComplex.map (C := (Set.univ : Set X)) k j).source := by
                rw [RelCWComplex.source_eq]; exact hy_ball
              have h_eq : y' = y.1 := hinj hy'_cb hy_cb hy'_eq
              exact h_eq ▸ hy'
            · intro hyB
              exact ⟨y.1, hyB, rfl⟩
          rw [heq]
          exact Metric.isOpen_ball.preimage continuous_subtype_val
        · have hd : Disjoint (RelCWComplex.closedCell (C := (Set.univ : Set X)) k j) U₀ := by
            rw [Set.disjoint_left]
            intro x hxC hxU
            have hxO := hU₀_sub_open hxU
            rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at hxC
            rcases hxC with hxF | hxOj
            · have h1 : x ∈ (RelCWComplex.skeletonLT (Set.univ : Set X) k : Set X) :=
                RelCWComplex.cellFrontier_subset_skeletonLT k j hxF
              have h2 := RelCWComplex.disjoint_skeletonLT_openCell (C := (Set.univ : Set X))
                (n := k) (m := k) (j := i₀) le_rfl
              exact Set.disjoint_left.mp h2 h1 hxO
            · have h2 := RelCWComplex.disjoint_openCell_of_ne (C := (Set.univ : Set X))
                (fun h => hji (eq_of_heq (Sigma.ext_iff.mp h).2))
              exact Set.disjoint_left.mp h2 hxOj hxO
          have heq : (Subtype.val : closedBall (0 : Fin k → ℝ) 1 → Fin k → ℝ) ⁻¹'
              (RelCWComplex.map (C := (Set.univ : Set X)) k j ⁻¹' U_stage 0) = ∅ := by
            ext y
            simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            intro hy
            exact Set.disjoint_left.mp hd ⟨y.1, y.2, rfl⟩ hy
          rw [heq]
          exact isOpen_empty
      · have hklt : k < n₀ := lt_of_le_of_ne hk hki
        have hd : Disjoint (RelCWComplex.closedCell (C := (Set.univ : Set X)) k j) U₀ := by
          rw [Set.disjoint_left]
          intro x hxC hxU
          have hxO := hU₀_sub_open hxU
          have h1 := RelCWComplex.closedCell_subset_skeleton k j hxC
          have h2 := RelCWComplex.disjoint_skeleton_openCell (C := (Set.univ : Set X))
            (n := k) (m := n₀) (j := i₀) (Nat.cast_lt.mpr hklt)
          exact Set.disjoint_left.mp h2 h1 hxO
        have heq : (Subtype.val : closedBall (0 : Fin k → ℝ) 1 → Fin k → ℝ) ⁻¹'
            (RelCWComplex.map (C := (Set.univ : Set X)) k j ⁻¹' U_stage 0) = ∅ := by
          ext y
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          intro hy
          exact Set.disjoint_left.mp hd ⟨y.1, y.2, rfl⟩ hy
        rw [heq]
        exact isOpen_empty
    | succ d ih =>
      have h_prev_eq : ∀ k ≤ n₀ + d, ∀ j : RelCWComplex.cell (Set.univ : Set X) k,
          RelCWComplex.closedCell (C := (Set.univ : Set X)) k j ∩ U_stage (d + 1) =
          RelCWComplex.closedCell (C := (Set.univ : Set X)) k j ∩ U_stage d := by
        intro k hk j
        ext x
        simp only [Set.mem_inter_iff]
        constructor
        · rintro ⟨hxC, hxU⟩
          refine ⟨hxC, ?_⟩
          rcases hxU with hxUd | hxExt
          · exact hxUd
          · simp only [Set.mem_iUnion, Set.mem_image] at hxExt
            obtain ⟨e, y, hy, rfl⟩ := hxExt
            by_cases hy1 : ‖y‖ = 1
            · have hyunit : ‖y‖⁻¹ • y = y := by rw [hy1, inv_one, one_smul]
              rw [← hyunit]
              exact hy.2.2.1
            · have hy_lt : ‖y‖ < 1 := lt_of_le_of_ne hy.2.1 hy1
              have hxO : RelCWComplex.map (C := (Set.univ : Set X)) (n₀ + d + 1) e y ∈
                  RelCWComplex.openCell (C := (Set.univ : Set X)) (n₀ + d + 1) e :=
                ⟨y, mem_ball_zero_iff.mpr hy_lt, rfl⟩
              have hxS : RelCWComplex.map (C := (Set.univ : Set X)) (n₀ + d + 1) e y ∈
                  (RelCWComplex.skeleton (Set.univ : Set X) (n₀ + d) : Set X) :=
                RelCWComplex.skeleton_mono (by exact_mod_cast hk)
                  (RelCWComplex.closedCell_subset_skeleton k j hxC)
              have hdisj := RelCWComplex.disjoint_skeleton_openCell (C := (Set.univ : Set X))
                (n := n₀ + d) (m := n₀ + d + 1) (j := e) (Nat.cast_lt.mpr (Nat.lt_succ_self _))
              exact absurd hxO (Set.disjoint_left.mp hdisj hxS)
        · rintro ⟨hxC, hxUd⟩
          exact ⟨hxC, Set.subset_union_left hxUd⟩
      intro k hk j
      rcases lt_or_eq_of_le hk with hklt | rfl
      · have hle : k ≤ n₀ + d := Nat.lt_succ_iff.mp hklt
        have heq : (Subtype.val : closedBall (0 : Fin k → ℝ) 1 → Fin k → ℝ) ⁻¹'
            (RelCWComplex.map (C := (Set.univ : Set X)) k j ⁻¹' U_stage (d + 1)) =
            (Subtype.val : closedBall (0 : Fin k → ℝ) 1 → Fin k → ℝ) ⁻¹'
              (RelCWComplex.map (C := (Set.univ : Set X)) k j ⁻¹' U_stage d) := by
          ext y
          simp only [Set.mem_preimage]
          have hmemC : RelCWComplex.map (C := (Set.univ : Set X)) k j y.1 ∈
              RelCWComplex.closedCell (C := (Set.univ : Set X)) k j := ⟨y.1, y.2, rfl⟩
          have heq' := h_prev_eq k hle j
          have h1 : RelCWComplex.map (C := (Set.univ : Set X)) k j y.1 ∈
              RelCWComplex.closedCell (C := (Set.univ : Set X)) k j ∩ U_stage (d + 1) ↔
              RelCWComplex.map (C := (Set.univ : Set X)) k j y.1 ∈ U_stage (d + 1) :=
            ⟨And.right, fun h => ⟨hmemC, h⟩⟩
          have h2 : RelCWComplex.map (C := (Set.univ : Set X)) k j y.1 ∈
              RelCWComplex.closedCell (C := (Set.univ : Set X)) k j ∩ U_stage d ↔
              RelCWComplex.map (C := (Set.univ : Set X)) k j y.1 ∈ U_stage d :=
            ⟨And.right, fun h => ⟨hmemC, h⟩⟩
          rw [← h1, ← h2, heq']
        rw [heq]
        exact ih k hle j
      · have heq : (Subtype.val : closedBall (0 : Fin (n₀ + (d + 1)) → ℝ) 1 → Fin (n₀ + (d + 1)) → ℝ) ⁻¹'
            (RelCWComplex.map (C := (Set.univ : Set X)) (n₀ + (d + 1)) j ⁻¹' U_stage (d + 1)) =
            (Subtype.val : closedBall (0 : Fin (n₀ + (d + 1)) → ℝ) 1 → Fin (n₀ + (d + 1)) → ℝ) ⁻¹'
              cwCollar (U_stage d) W (n₀ + (d + 1)) j := by
          ext y
          simp only [Set.mem_preimage]
          constructor
          · intro hyU
            by_cases hy1 : ‖y.1‖ = 1
            · have hxS : RelCWComplex.map (C := (Set.univ : Set X)) (n₀ + (d + 1)) j y.1 ∈
                  (RelCWComplex.skeleton (Set.univ : Set X) (n₀ + d) : Set X) :=
                RelCWComplex.cellFrontier_subset_skeleton (n₀ + d) j
                  ⟨y.1, mem_sphere_zero_iff_norm.mpr hy1, rfl⟩
              have hyUd : RelCWComplex.map (C := (Set.univ : Set X)) (n₀ + (d + 1)) j y.1 ∈
                  U_stage d := by
                rcases hyU with hxUd | hxExt
                · exact hxUd
                · simp only [Set.mem_iUnion, Set.mem_image] at hxExt
                  obtain ⟨e, y', hy', hy'_eq⟩ := hxExt
                  by_cases hy'1 : ‖y'‖ = 1
                  · rw [← hy'_eq, show y' = ‖y'‖⁻¹ • y' by rw [hy'1, inv_one, one_smul]]
                    exact hy'.2.2.1
                  · exfalso
                    have hlt : ‖y'‖ < 1 := lt_of_le_of_ne hy'.2.1 hy'1
                    have hxO : RelCWComplex.map (C := (Set.univ : Set X)) (n₀ + d + 1) e y' ∈
                        RelCWComplex.openCell (C := (Set.univ : Set X)) (n₀ + d + 1) e :=
                      ⟨y', mem_ball_zero_iff.mpr hlt, rfl⟩
                    have hdisj := RelCWComplex.disjoint_skeleton_openCell (C := (Set.univ : Set X))
                      (n := n₀ + d) (m := n₀ + d + 1) (j := e)
                      (Nat.cast_lt.mpr (Nat.lt_succ_self _))
                    exact Set.disjoint_left.mp hdisj (hy'_eq.symm ▸ hxS) hxO
              refine ⟨by rw [hy1]; norm_num, mem_closedBall_zero_iff.mp y.2, ?_, ?_⟩
              · rw [hy1, inv_one, one_smul]; exact hyUd
              · intro s
                have hpt : ((1 - (s : ℝ)) + (s : ℝ) / ‖y.1‖) • y.1 = y.1 := by
                  rw [hy1, div_one]; simp
                rw [hpt]
                exact hU_W d hyUd
            · have hy_lt : ‖y.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp y.2) hy1
              have hy_ball : y.1 ∈ ball (0 : Fin (n₀ + (d + 1)) → ℝ) 1 := mem_ball_zero_iff.mpr hy_lt
              have hO : RelCWComplex.map (C := (Set.univ : Set X)) (n₀ + (d + 1)) j y.1 ∈
                  RelCWComplex.openCell (C := (Set.univ : Set X)) (n₀ + (d + 1)) j :=
                ⟨y.1, hy_ball, rfl⟩
              rcases hyU with hyUd | hyExt
              · have hdisj := RelCWComplex.disjoint_skeleton_openCell (C := (Set.univ : Set X))
                  (n := n₀ + d) (m := n₀ + (d + 1)) (j := j)
                  (Nat.cast_lt.mpr (Nat.lt_succ_self _))
                exact absurd hO (Set.disjoint_left.mp hdisj (hU_skel d hyUd))
              · simp only [Set.mem_iUnion, Set.mem_image] at hyExt
                obtain ⟨e, y', hy', hy'_eq⟩ := hyExt
                have he : e = j := by
                  by_contra hne
                  by_cases hy'1 : ‖y'‖ = 1
                  · have hyUd : RelCWComplex.map (C := (Set.univ : Set X)) (n₀ + d + 1) e y' ∈
                        U_stage d := by
                      rw [show y' = ‖y'‖⁻¹ • y' by rw [hy'1, inv_one, one_smul]]
                      exact hy'.2.2.1
                    have hdisj := RelCWComplex.disjoint_skeleton_openCell
                      (C := (Set.univ : Set X)) (n := n₀ + d) (m := n₀ + (d + 1)) (j := j)
                      (Nat.cast_lt.mpr (Nat.lt_succ_self _))
                    exact Set.disjoint_left.mp hdisj (hy'_eq ▸ hU_skel d hyUd) hO
                  · have hy'_lt : ‖y'‖ < 1 := lt_of_le_of_ne hy'.2.1 hy'1
                    have hxO' : RelCWComplex.map (C := (Set.univ : Set X)) (n₀ + d + 1) e y' ∈
                        RelCWComplex.openCell (C := (Set.univ : Set X)) (n₀ + d + 1) e :=
                      ⟨y', mem_ball_zero_iff.mpr hy'_lt, rfl⟩
                    have hdisj := RelCWComplex.disjoint_openCell_of_ne (C := (Set.univ : Set X))
                      (fun h => hne (eq_of_heq (Sigma.ext_iff.mp h).2))
                    exact Set.disjoint_left.mp hdisj hxO' (hy'_eq.symm ▸ hO)
                subst he
                have hy'_lt : ‖y'‖ < 1 := by
                  by_contra hlt
                  have hy'1 : ‖y'‖ = 1 := le_antisymm hy'.2.1 (not_lt.mp hlt)
                  have hyUd : RelCWComplex.map (C := (Set.univ : Set X)) (n₀ + d + 1) e y' ∈
                      U_stage d := by
                    rw [show y' = ‖y'‖⁻¹ • y' by rw [hy'1, inv_one, one_smul]]
                    exact hy'.2.2.1
                  have hdisj := RelCWComplex.disjoint_skeleton_openCell (C := (Set.univ : Set X))
                    (n := n₀ + d) (m := n₀ + (d + 1)) (j := e)
                    (Nat.cast_lt.mpr (Nat.lt_succ_self _))
                  exact Set.disjoint_left.mp hdisj (hy'_eq ▸ hU_skel d hyUd) hO
                have hinj := (RelCWComplex.map (C := (Set.univ : Set X)) (n₀ + (d + 1)) e).injOn
                have hy'_src : y' ∈
                    (RelCWComplex.map (C := (Set.univ : Set X)) (n₀ + (d + 1)) e).source := by
                  rw [RelCWComplex.source_eq]; exact mem_ball_zero_iff.mpr hy'_lt
                have hy_src : y.1 ∈
                    (RelCWComplex.map (C := (Set.univ : Set X)) (n₀ + (d + 1)) e).source := by
                  rw [RelCWComplex.source_eq]; exact hy_ball
                have := hinj hy'_src hy_src hy'_eq
                exact this ▸ hy'
          · intro hyc
            right
            exact Set.mem_iUnion.mpr ⟨j, y.1, hyc, rfl⟩
        rw [heq]
        -- Show cwCollar is open in closedBall 0 1
        let m := n₀ + d + 1
        let φ := RelCWComplex.map (C := (Set.univ : Set X)) m j
        have hφ_cont : Continuous (fun y : closedBall (0 : Fin m → ℝ) 1 => φ y.1) :=
          continuousOn_iff_continuous_restrict.mp (RelCWComplex.continuousOn m j)
        -- 1. Frontier \ U_stage d is closed
        have hF_closed : IsClosed (RelCWComplex.cellFrontier (C := (Set.univ : Set X)) m j \ U_stage d) := by
          obtain ⟨I_cell, hI⟩ := CWComplex.cellFrontier_subset_finite_closedCell
            (C := (Set.univ : Set X)) m j
          have heq_F : RelCWComplex.cellFrontier (C := (Set.univ : Set X)) m j \ U_stage d =
              RelCWComplex.cellFrontier (C := (Set.univ : Set X)) m j ∩
                ⋃ k < m, ⋃ i ∈ I_cell k,
                  (RelCWComplex.closedCell (C := (Set.univ : Set X)) k i \ U_stage d) := by
            ext x
            simp only [Set.mem_diff, Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
            constructor
            · rintro ⟨hxF, hxU⟩
              refine ⟨hxF, ?_⟩
              have hxI := hI hxF
              simp only [Set.mem_iUnion, exists_prop] at hxI
              obtain ⟨k, hkm, i, hi, hxC⟩ := hxI
              exact ⟨k, hkm, i, hi, hxC, hxU⟩
            · rintro ⟨hxF, _, _, _, _, _, hxU⟩
              exact ⟨hxF, hxU⟩
          rw [heq_F]
          refine RelCWComplex.isClosed_cellFrontier.inter ?_
          rw [← Set.iUnion_subtype (fun k : ℕ => k < m)
            (fun k => ⋃ i ∈ I_cell k.1,
              RelCWComplex.closedCell (C := (Set.univ : Set X)) k.1 i \ U_stage d)]
          refine isClosed_iUnion_of_finite fun ⟨k, hklt⟩ => ?_
          rw [← Set.iUnion_subtype (fun i : RelCWComplex.cell (Set.univ : Set X) k => i ∈ I_cell k)
            (fun i => RelCWComplex.closedCell (C := (Set.univ : Set X)) k i.1 \ U_stage d)]
          refine isClosed_iUnion_of_finite fun ⟨i, _⟩ => ?_
          have hkle : k ≤ n₀ + d := Nat.lt_succ_iff.mp hklt
          have hO := ih k hkle i
          have hcomp : IsCompact (RelCWComplex.closedCell (C := (Set.univ : Set X)) k i \ U_stage d) := by
            let C_pre : Set (closedBall (0 : Fin k → ℝ) 1) :=
              ((Subtype.val : closedBall (0 : Fin k → ℝ) 1 → Fin k → ℝ) ⁻¹'
                (RelCWComplex.map (C := (Set.univ : Set X)) k i ⁻¹' U_stage d))ᶜ
            have hC_comp : IsCompact C_pre := hO.isClosed_compl.isCompact
            have him : (fun y : closedBall (0 : Fin k → ℝ) 1 =>
                RelCWComplex.map (C := (Set.univ : Set X)) k i y.1) '' C_pre =
                RelCWComplex.closedCell (C := (Set.univ : Set X)) k i \ U_stage d := by
              ext x
              simp only [Set.mem_image, C_pre, Set.mem_compl_iff, Set.mem_preimage, Set.mem_diff,
                RelCWComplex.closedCell]
              constructor
              · rintro ⟨y, hy, rfl⟩
                exact ⟨⟨y.1, y.2, rfl⟩, hy⟩
              · rintro ⟨⟨y, hycb, rfl⟩, hyU⟩
                exact ⟨⟨y, hycb⟩, hyU, rfl⟩
            rw [← him]
            exact hC_comp.image (continuousOn_iff_continuous_restrict.mp
              (RelCWComplex.continuousOn k i))
          exact hcomp.isClosed
        -- 2. Half-annulus A = { y : closedBall 0 1 | 1/2 < ‖y.1‖ }
        let A : Set (closedBall (0 : Fin m → ℝ) 1) := { y | 1 / 2 < ‖y.1‖ }
        have hA_open : IsOpen A := isOpen_Ioi.preimage continuous_subtype_val.norm
        let r_fn : A → closedBall (0 : Fin m → ℝ) 1 := fun y =>
          ⟨‖y.1.1‖⁻¹ • y.1.1, by
            rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm]
            have hy2 : 1 / 2 < ‖y.1.1‖ := y.2
            have hpos : (0 : ℝ) < ‖y.1.1‖ := by linarith
            rw [inv_mul_cancel₀ hpos.ne']⟩
        have hr_cont : Continuous r_fn := by
          refine Continuous.subtype_mk ?_ _
          have hy_val : Continuous (fun y : A => y.1.1) :=
            continuous_subtype_val.comp continuous_subtype_val
          exact (hy_val.norm.inv₀ (fun y =>
            (lt_trans (by norm_num) (show 1 / 2 < ‖y.1.1‖ from y.2)).ne')).smul hy_val
        let ray : I × A → closedBall (0 : Fin m → ℝ) 1 := fun p =>
          ⟨((1 - (p.1 : ℝ)) + (p.1 : ℝ) / ‖p.2.1.1‖) • p.2.1.1, by
            have hr0 : 1 / 2 < ‖p.2.1.1‖ := p.2.2
            have hr1 : ‖p.2.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.1.2
            have hpos : (0 : ℝ) < ‖p.2.1.1‖ := by linarith
            have hc_pos : 0 < (1 - (p.1 : ℝ)) + (p.1 : ℝ) / ‖p.2.1.1‖ := by
              have := p.1.2.1; have := p.1.2.2
              by_cases hs0 : (p.1 : ℝ) = 0
              · simp [hs0]
              · have hspos : 0 < (p.1 : ℝ) := lt_of_le_of_ne p.1.2.1 (Ne.symm hs0)
                linarith [div_pos hspos hpos]
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
            exact (cwCollar_ray_coeff_mem hr0 hr1 p.1.2.1 p.1.2.2).2⟩
        have hray_cont : Continuous ray := by
          refine Continuous.subtype_mk ?_ _
          have ht : Continuous (fun p : I × A => (p.1 : ℝ)) :=
            continuous_subtype_val.comp continuous_fst
          have hnorm : Continuous (fun p : I × A => ‖p.2.1.1‖) :=
            (continuous_subtype_val.comp continuous_subtype_val |>.comp continuous_snd).norm
          have hpos : ∀ p : I × A, ‖p.2.1.1‖ ≠ 0 := fun p => by
            have hp2 : 1 / 2 < ‖p.2.1.1‖ := p.2.2
            have : (0 : ℝ) < ‖p.2.1.1‖ := by linarith
            exact this.ne'
          exact ((continuous_const.sub ht).add (ht.div hnorm hpos)).smul
            (continuous_subtype_val.comp continuous_subtype_val |>.comp continuous_snd)
        have h_pre_S : IsOpen { y : A | φ (r_fn y).1 ∈ U_stage d } := by
          have heq_S : { y : A | φ (r_fn y).1 ∈ U_stage d } =
              ((fun y : A => φ (r_fn y).1) ⁻¹'
                (RelCWComplex.cellFrontier (C := (Set.univ : Set X)) m j \ U_stage d))ᶜ := by
            ext y
            have hr_mem : (r_fn y).1 ∈ sphere (0 : Fin m → ℝ) 1 := by
              rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
              have hy2 : 1 / 2 < ‖y.1.1‖ := y.2
              have hpos : (0 : ℝ) < ‖y.1.1‖ := by linarith
              exact inv_mul_cancel₀ hpos.ne'
            have hF_mem : φ (r_fn y).1 ∈ RelCWComplex.cellFrontier (C := (Set.univ : Set X)) m j :=
              ⟨(r_fn y).1, hr_mem, rfl⟩
            simp [hF_mem]
          rw [heq_S]
          exact (hF_closed.preimage (hφ_cont.comp hr_cont)).isOpen_compl
        have h_pre_W : IsOpen { y : A | ∀ s : I, φ (ray (s, y)).1 ∈ W } := by
          have hclosed_prod : IsClosed { p : I × A | φ (ray p).1 ∉ W } :=
            (hW.preimage (hφ_cont.comp hray_cont)).isClosed_compl
          have hclosed_snd : IsClosed (Prod.snd '' { p : I × A | φ (ray p).1 ∉ W }) :=
            isClosedMap_snd_of_compactSpace _ hclosed_prod
          have heq_W : { y : A | ∀ s : I, φ (ray (s, y)).1 ∈ W } =
              (Prod.snd '' { p : I × A | φ (ray p).1 ∉ W })ᶜ := by
            ext y
            simp
          rw [heq_W]
          exact hclosed_snd.isOpen_compl
        have heq_collar : (Subtype.val : closedBall (0 : Fin m → ℝ) 1 → Fin m → ℝ) ⁻¹'
            cwCollar (U_stage d) W m j =
            (Subtype.val : A → closedBall (0 : Fin m → ℝ) 1) ''
              ({ y : A | φ (r_fn y).1 ∈ U_stage d } ∩
                { y : A | ∀ s : I, φ (ray (s, y)).1 ∈ W }) := by
          ext y
          simp only [Set.mem_preimage, cwCollar, Set.mem_setOf_eq, Set.mem_image,
            Set.mem_inter_iff]
          constructor
          · rintro ⟨hy12, _, hyS, hyW⟩
            exact ⟨⟨y, hy12⟩, ⟨hyS, hyW⟩, rfl⟩
          · rintro ⟨⟨y', hy12⟩, ⟨hyS, hyW⟩, rfl⟩
            exact ⟨hy12, mem_closedBall_zero_iff.mp y'.2, hyS, hyW⟩
        change IsOpen ((Subtype.val : closedBall (0 : Fin m → ℝ) 1 → Fin m → ℝ) ⁻¹'
          cwCollar (U_stage d) W m j)
        rw [heq_collar]
        exact hA_open.isOpenEmbedding_subtypeVal.isOpenMap _ (h_pre_S.inter h_pre_W)
  -- Helper: any x ∈ U_stage d' ∩ closedCell k j lies in U_stage (k - n₀)
  have h_stage_step_down : ∀ {k : ℕ} {j : RelCWComplex.cell (Set.univ : Set X) k}
      {m : ℕ} {x : X}, k ≤ n₀ + m → x ∈ U_stage (m + 1) →
      x ∈ RelCWComplex.closedCell (C := (Set.univ : Set X)) k j → x ∈ U_stage m := by
    intro k j m x hkm hxm hxC
    rcases hxm with hm | hm
    · exact hm
    · simp only [Set.mem_iUnion, Set.mem_image] at hm
      obtain ⟨e, y, hy, rfl⟩ := hm
      by_cases hy1 : ‖y‖ = 1
      · rw [show y = ‖y‖⁻¹ • y by rw [hy1, inv_one, one_smul]]
        exact hy.2.2.1
      · exfalso
        have hlt_y : ‖y‖ < 1 := lt_of_le_of_ne hy.2.1 hy1
        have hxO : RelCWComplex.map (C := (Set.univ : Set X)) (n₀ + m + 1) e y ∈
            RelCWComplex.openCell (C := (Set.univ : Set X)) (n₀ + m + 1) e :=
          ⟨y, mem_ball_zero_iff.mpr hlt_y, rfl⟩
        have hxS : RelCWComplex.map (C := (Set.univ : Set X)) (n₀ + m + 1) e y ∈
            (RelCWComplex.skeleton (Set.univ : Set X) (n₀ + m) : Set X) :=
          RelCWComplex.skeleton_mono (Nat.cast_le.mpr hkm)
            (RelCWComplex.closedCell_subset_skeleton k j hxC)
        have hdisj := RelCWComplex.disjoint_skeleton_openCell (C := (Set.univ : Set X))
          (n := n₀ + m) (m := n₀ + m + 1) (j := e) (Nat.cast_lt.mpr (Nat.lt_succ_self _))
        exact Set.disjoint_left.mp hdisj hxS hxO
  have h_stage_down : ∀ {k : ℕ} {j : RelCWComplex.cell (Set.univ : Set X) k}
      {d d' : ℕ} {x : X}, k ≤ n₀ + d → d ≤ d' → x ∈ U_stage d' →
      x ∈ RelCWComplex.closedCell (C := (Set.univ : Set X)) k j → x ∈ U_stage d := by
    intro k j d d' x hkd hle hxd' hxC
    revert hxd'
    induction hle with
    | refl => exact id
    | @step m hm ih =>
      intro hxm
      exact ih (h_stage_step_down (Nat.le_trans hkd (Nat.add_le_add_left hm n₀)) hxm hxC)
  -- Now let U = ⋃ d, U_stage d
  let U : Set X := ⋃ d, U_stage d
  have hU_open : IsOpen U := by
    rw [← isClosed_compl_iff]
    refine (CWComplex.closed (Set.univ : Set X) Uᶜ (Set.subset_univ _)).mpr fun k j => ?_
    let d := k - n₀
    have hkd : k ≤ n₀ + d := by omega
    have h_inter : U ∩ RelCWComplex.closedCell (C := (Set.univ : Set X)) k j =
        U_stage d ∩ RelCWComplex.closedCell (C := (Set.univ : Set X)) k j := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iUnion, U]
      constructor
      · rintro ⟨⟨d', hd'⟩, hxC⟩
        refine ⟨?_, hxC⟩
        by_cases hle : d' ≤ d
        · exact hU_mono hle hd'
        · exact h_stage_down hkd (le_of_not_ge hle) hd' hxC
      · rintro ⟨hd_mem, hxC⟩
        exact ⟨⟨d, hd_mem⟩, hxC⟩
    have hdiff_eq : Uᶜ ∩ RelCWComplex.closedCell (C := (Set.univ : Set X)) k j =
        RelCWComplex.closedCell (C := (Set.univ : Set X)) k j \ U_stage d := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_diff]
      constructor
      · rintro ⟨hxU, hxC⟩
        exact ⟨hxC, fun hd_mem => hxU (Set.mem_iUnion.mpr ⟨d, hd_mem⟩)⟩
      · rintro ⟨hxC, hxUd⟩
        refine ⟨fun hxU => hxUd ?_, hxC⟩
        have := Set.mem_inter hxU hxC
        rw [h_inter] at this
        exact this.1
    rw [hdiff_eq]
    have hO := hU_open_cell d k hkd j
    have him : (fun y : closedBall (0 : Fin k → ℝ) 1 =>
        RelCWComplex.map (C := (Set.univ : Set X)) k j y.1) ''
        ((Subtype.val : closedBall (0 : Fin k → ℝ) 1 → Fin k → ℝ) ⁻¹'
          (RelCWComplex.map (C := (Set.univ : Set X)) k j ⁻¹' U_stage d))ᶜ =
        RelCWComplex.closedCell (C := (Set.univ : Set X)) k j \ U_stage d := by
      ext x
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_preimage, Set.mem_diff,
        RelCWComplex.closedCell]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y.1, y.2, rfl⟩, hy⟩
      · rintro ⟨⟨y, hycb, rfl⟩, hyU⟩
        exact ⟨⟨y, hycb⟩, hyU, rfl⟩
    rw [← him]
    exact (hO.isClosed_compl.isCompact.image
      (continuousOn_iff_continuous_restrict.mp (RelCWComplex.continuousOn k j))).isClosed
  have hx₀U : x₀ ∈ U := by
    refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    exact ⟨y₀, Metric.mem_ball_self hε_pos, hy₀_eq⟩
  have hU_W_all : U ⊆ W := Set.iUnion_subset hU_W
  -- Now construct H_raw : ℕ → I × X → X
  let τ0 : I → I := fun t => ⟨max 0 (2 * (t : ℝ) - 1),
    le_max_left _ _, max_le zero_le_one (by linarith [t.2.2])⟩
  have hτ0_cont : Continuous τ0 :=
    Continuous.subtype_mk
      (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)) _
  classical
  let H_raw : ℕ → I × X → X := @Nat.rec (fun _ => I × X → X)
    (fun p : I × X =>
      if p.2 ∈ U₀ then φ₀ ((1 - (τ0 p.1 : ℝ)) • φ₀.symm p.2 + (τ0 p.1 : ℝ) • y₀) else p.2)
    (fun (d : ℕ) (prev : I × X → X) (p : I × X) =>
      @ite X (p.2 ∈ U_stage d) (Classical.propDecidable _) (prev p)
        (if h : ∃ e : RelCWComplex.cell (Set.univ : Set X) (n₀ + d + 1),
            p.2 ∈ RelCWComplex.map (C := (Set.univ : Set X)) (n₀ + d + 1) e ''
              cwCollar (U_stage d) W (n₀ + d + 1) e then
          let e := Classical.choose h
          let φ_e := RelCWComplex.map (C := (Set.univ : Set X)) (n₀ + d + 1) e
          let y := φ_e.symm p.2
          let a : ℝ := (1 / 2 : ℝ) ^ (d + 2)
          let b : ℝ := (1 / 2 : ℝ) ^ (d + 1)
          if (p.1 : ℝ) ≤ b then
            let s : ℝ := max 0 (min 1 (((p.1 : ℝ) - a) / a))
            φ_e (((1 - s) + s / ‖y‖) • y)
          else
            prev (p.1, φ_e (‖y‖⁻¹ • y))
        else p.2))
  have hH_raw_ext : ∀ d (t : I) {x : X}, x ∈ U_stage d → H_raw (d + 1) (t, x) = H_raw d (t, x) := by
    intro d t x hx
    change @ite X (x ∈ U_stage d) (Classical.propDecidable _) _ _ = _
    rw [if_pos hx]
  have hH_raw_ext_neg : ∀ d (t : I) {x : X} (hxd : x ∉ U_stage d)
      (hex : ∃ e : RelCWComplex.cell (Set.univ : Set X) (n₀ + d + 1),
        x ∈ RelCWComplex.map (C := (Set.univ : Set X)) (n₀ + d + 1) e ''
          cwCollar (U_stage d) W (n₀ + d + 1) e),
      H_raw (d + 1) (t, x) =
        let e := Classical.choose hex
        let φ_e := RelCWComplex.map (C := (Set.univ : Set X)) (n₀ + d + 1) e
        let y := φ_e.symm x
        let a : ℝ := (1 / 2 : ℝ) ^ (d + 2)
        let b : ℝ := (1 / 2 : ℝ) ^ (d + 1)
        if (t : ℝ) ≤ b then
          let s : ℝ := max 0 (min 1 (((t : ℝ) - a) / a))
          φ_e (((1 - s) + s / ‖y‖) • y)
        else H_raw d (t, φ_e (‖y‖⁻¹ • y)) := by
    intro d t x hxd hex
    change @ite X (x ∈ U_stage d) (Classical.propDecidable _) _ _ = _
    rw [if_neg hxd, dif_pos hex]
  have hH_raw_mem_and_end : ∀ d (t : I) {x : X}, x ∈ U_stage d →
      H_raw d (t, x) ∈ U_stage d ∧
      ((t : ℝ) ≤ (1 / 2 : ℝ) ^ (d + 1) → H_raw d (t, x) = x) ∧
      H_raw d (1, x) = x₀ := by
    intro d
    induction d with
    | zero =>
      intro t x hx
      rcases hx with ⟨y, hyB₀, rfl⟩
      have hy_src : y ∈ φ₀.source := by
        rw [RelCWComplex.source_eq]; exact hB₀_ball hyB₀
      have hsymm : φ₀.symm (φ₀ y) = y := φ₀.left_inv hy_src
      have h0 : ∀ s : I, H_raw 0 (s, φ₀ y) =
          φ₀ ((1 - (τ0 s : ℝ)) • y + (τ0 s : ℝ) • y₀) := by
        intro s
        have hyU₀ : φ₀ y ∈ U₀ := ⟨y, hyB₀, rfl⟩
        change (if φ₀ y ∈ U₀ then
          φ₀ ((1 - (τ0 s : ℝ)) • φ₀.symm (φ₀ y) + (τ0 s : ℝ) • y₀) else φ₀ y) = _
        rw [if_pos hyU₀, hsymm]
      refine ⟨?_, ?_, ?_⟩
      · rw [h0 t]; exact ⟨_, hB₀_conv (τ0 t) y hyB₀, rfl⟩
      · intro ht
        rw [h0 t]
        have hτ : (τ0 t : ℝ) = 0 := by
          change max 0 (2 * (t : ℝ) - 1) = 0
          rw [max_eq_left_iff]; linarith
        rw [hτ]; simp
      · rw [h0 1]
        have hτ1 : (τ0 1 : ℝ) = 1 := by simp [τ0]; norm_num
        rw [hτ1, sub_self, zero_smul, zero_add, one_smul]
        exact hy₀_eq
    | succ d ih =>
      intro t x hx
      rcases em (x ∈ U_stage d) with hxd | hxd_neg
      · rw [hH_raw_ext d t hxd]
        obtain ⟨hm, hstart, hend⟩ := ih t hxd
        refine ⟨Set.subset_union_left hm, fun ht => hstart ?_, ?_⟩
        · have : (1 / 2 : ℝ) ^ (d + 2) ≤ (1 / 2 : ℝ) ^ (d + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
          linarith
        · rw [hH_raw_ext d 1 hxd]
          exact hend
      · have hex : ∃ e : RelCWComplex.cell (Set.univ : Set X) (n₀ + d + 1),
            x ∈ RelCWComplex.map (C := (Set.univ : Set X)) (n₀ + d + 1) e ''
              cwCollar (U_stage d) W (n₀ + d + 1) e := by
          rcases hx with h1 | h2
          · exact absurd (show x ∈ U_stage d from h1) hxd_neg
          · simpa only [Set.mem_iUnion] using h2
        let e := Classical.choose hex
        have he_mem := Classical.choose_spec hex
        let φ_e := RelCWComplex.map (C := (Set.univ : Set X)) (n₀ + d + 1) e
        obtain ⟨y', hy'_collar, hy'_eq⟩ := he_mem
        have hy'_lt : ‖y'‖ < 1 := by
          by_contra hlt
          have hy'1 : ‖y'‖ = 1 := le_antisymm hy'_collar.2.1 (not_lt.mp hlt)
          apply hxd_neg
          rw [← hy'_eq, show y' = ‖y'‖⁻¹ • y' by rw [hy'1, inv_one, one_smul]]
          exact hy'_collar.2.2.1
        have hy'_src : y' ∈ φ_e.source := by
          rw [RelCWComplex.source_eq]; exact mem_ball_zero_iff.mpr hy'_lt
        have hsymm : φ_e.symm x = y' := by rw [← hy'_eq]; exact φ_e.left_inv hy'_src
        have hyunit_mem : φ_e (‖y'‖⁻¹ • y') ∈ U_stage d := hy'_collar.2.2.1
        have hmem : H_raw (d + 1) (t, x) ∈ U_stage (d + 1) := by
          rw [hH_raw_ext_neg d t hxd_neg hex]
          dsimp only
          rw [hsymm]
          split_ifs with htb
          · right
            refine Set.mem_iUnion.mpr ⟨e, ⟨_, cwCollar_ray_in_collar hy'_collar
              ⟨max 0 (min 1 (((t : ℝ) - (1 / 2 : ℝ) ^ (d + 2)) / (1 / 2 : ℝ) ^ (d + 2))),
                le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, rfl⟩⟩
          · exact Set.subset_union_left (ih t hyunit_mem).1
        refine ⟨hmem, ?_, ?_⟩
        · intro ht
          rw [hH_raw_ext_neg d t hxd_neg hex]
          dsimp only
          rw [hsymm]
          have htb : (t : ℝ) ≤ (1 / 2 : ℝ) ^ (d + 1) := by
            have : (1 / 2 : ℝ) ^ (d + 2) ≤ (1 / 2 : ℝ) ^ (d + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
            linarith
          rw [if_pos htb]
          have hs0 : max 0 (min 1 (((t : ℝ) - (1 / 2 : ℝ) ^ (d + 2)) /
              (1 / 2 : ℝ) ^ (d + 2))) = 0 := by
            rw [max_eq_left_iff]
            refine (min_le_right _ _).trans ?_
            exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by positivity)
          simp only [hs0, sub_zero, zero_div, add_zero, one_smul]
          exact hy'_eq
        · rw [hH_raw_ext_neg d 1 hxd_neg hex]
          dsimp only
          rw [hsymm]
          have hb_lt : ¬(((1 : I) : ℝ) ≤ (1 / 2 : ℝ) ^ (d + 1)) := by
            have : (1 / 2 : ℝ) ^ (d + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos _)
            simp only [Set.Icc.coe_one]
            linarith
          rw [if_neg hb_lt]
          exact (ih 1 hyunit_mem).2.2
  -- Continuity of H_raw d on I × (U_stage d ∩ closedCell k j)
  have hH_raw_cont : ∀ d k, k ≤ n₀ + d → ∀ j : RelCWComplex.cell (Set.univ : Set X) k,
      Continuous (fun p : I × ((Subtype.val : U → X) ⁻¹'
        (U_stage d ∩ RelCWComplex.closedCell (C := (Set.univ : Set X)) k j)) =>
          H_raw d (p.1, p.2.1.1)) := by
    intro d
    induction d with
    | zero =>
      intro k hk j
      let D_sub := (Subtype.val : U → X) ⁻¹'
        (U_stage 0 ∩ RelCWComplex.closedCell (C := (Set.univ : Set X)) k j)
      have heq_f : (fun p : I × D_sub => H_raw 0 (p.1, p.2.1.1)) =
          (fun p : I × D_sub =>
            φ₀ ((1 - (τ0 p.1 : ℝ)) • φ₀.symm p.2.1.1 + (τ0 p.1 : ℝ) • y₀)) := by
        ext p
        change (if p.2.1.1 ∈ U₀ then
          φ₀ ((1 - (τ0 p.1 : ℝ)) • φ₀.symm p.2.1.1 + (τ0 p.1 : ℝ) • y₀) else p.2.1.1) = _
        rw [if_pos (show p.2.1.1 ∈ U₀ from p.2.2.1)]
      rw [heq_f]
      have hsymm_cont : Continuous (fun q : D_sub => φ₀.symm q.1.1) := by
        have hsub_tgt : ∀ q : D_sub, q.1.1 ∈ φ₀.target := by
          intro q
          obtain ⟨y, hyB₀, hy_eq⟩ := q.2.1
          rw [← hy_eq]
          exact φ₀.map_source (by rw [RelCWComplex.source_eq]; exact hB₀_ball hyB₀)
        exact (RelCWComplex.continuousOn_symm (C := (Set.univ : Set X)) n₀ i₀).comp_continuous
          (continuous_subtype_val.comp continuous_subtype_val) hsub_tgt
      refine hφ₀_cont.comp (Continuous.subtype_mk ?_ ?_)
      · have h1 : Continuous (fun p : I × D_sub =>
            (1 - (τ0 p.1 : ℝ)) • φ₀.symm p.2.1.1 + (τ0 p.1 : ℝ) • y₀) :=
          ((continuous_const.sub (continuous_subtype_val.comp (hτ0_cont.comp continuous_fst))).smul
            (hsymm_cont.comp continuous_snd)).add
            ((continuous_subtype_val.comp (hτ0_cont.comp continuous_fst)).smul continuous_const)
        exact h1
      · intro p
        obtain ⟨y, hyB₀, hy_eq⟩ := p.2.2.1
        have hsymm : φ₀.symm p.2.1.1 = y := by
          rw [← hy_eq]
          exact φ₀.left_inv (by rw [RelCWComplex.source_eq]; exact hB₀_ball hyB₀)
        rw [hsymm]
        exact Metric.ball_subset_closedBall (hB₀_ball (hB₀_conv (τ0 p.1) y hyB₀))
    | succ d ih =>
      intro k hk j
      rcases lt_or_eq_of_le hk with hklt | rfl
      · have hle : k ≤ n₀ + d := Nat.lt_succ_iff.mp hklt
        have hsub_d : ∀ q : (Subtype.val : U → X) ⁻¹'
            (U_stage (d + 1) ∩ RelCWComplex.closedCell (C := (Set.univ : Set X)) k j),
            q.1.1 ∈ U_stage d := by
          intro q
          rcases q.2.1 with hd | hext
          · exact hd
          · simp only [Set.mem_iUnion, Set.mem_image] at hext
            obtain ⟨e, y, hy, hy_eq⟩ := hext
            by_cases hy1 : ‖y‖ = 1
            · rw [← hy_eq, show y = ‖y‖⁻¹ • y by rw [hy1, inv_one, one_smul]]
              exact hy.2.2.1
            · exfalso
              have hlt : ‖y‖ < 1 := lt_of_le_of_ne hy.2.1 hy1
              have hxO : q.1.1 ∈ RelCWComplex.openCell (C := (Set.univ : Set X)) (n₀ + d + 1) e := by
                rw [← hy_eq]; exact ⟨y, mem_ball_zero_iff.mpr hlt, rfl⟩
              have hxS := RelCWComplex.skeleton_mono (Nat.cast_le.mpr hle)
                (RelCWComplex.closedCell_subset_skeleton k j q.2.2)
              have hdisj := RelCWComplex.disjoint_skeleton_openCell (C := (Set.univ : Set X))
                (n := n₀ + d) (m := n₀ + d + 1) (j := e) (Nat.cast_lt.mpr (Nat.lt_succ_self _))
              exact Set.disjoint_left.mp hdisj hxS hxO
        let inc : (Subtype.val : U → X) ⁻¹'
            (U_stage (d + 1) ∩ RelCWComplex.closedCell (C := (Set.univ : Set X)) k j) →
            (Subtype.val : U → X) ⁻¹'
              (U_stage d ∩ RelCWComplex.closedCell (C := (Set.univ : Set X)) k j) :=
          fun q => ⟨q.1, hsub_d q, q.2.2⟩
        have hinc_cont : Continuous inc :=
          Continuous.subtype_mk continuous_subtype_val _
        have heq_f : (fun p : I × (Subtype.val : U → X) ⁻¹'
            (U_stage (d + 1) ∩ RelCWComplex.closedCell (C := (Set.univ : Set X)) k j) =>
              H_raw (d + 1) (p.1, p.2.1.1)) =
            (fun p => H_raw d (p.1, (inc p.2).1.1)) := by
          ext p
          exact hH_raw_ext d p.1 (hsub_d p.2)
        rw [heq_f]
        exact (ih k hle j).comp (continuous_fst.prodMk (hinc_cont.comp continuous_snd))
      · -- k = n₀ + d + 1
        let m := n₀ + d + 1
        let φ_j := RelCWComplex.map (C := (Set.univ : Set X)) m j
        have hφj_cont : Continuous (fun y : closedBall (0 : Fin m → ℝ) 1 => φ_j y.1) :=
          continuousOn_iff_continuous_restrict.mp (RelCWComplex.continuousOn m j)
        let D_sub := (Subtype.val : U → X) ⁻¹'
          (U_stage (d + 1) ∩ RelCWComplex.closedCell (C := (Set.univ : Set X)) m j)
        let C_j := RelCWComplex.closedCell (C := (Set.univ : Set X)) m j
        let π : I × closedBall (0 : Fin m → ℝ) 1 → I × C_j :=
          fun p => (p.1, ⟨φ_j p.2.1, ⟨p.2.1, p.2.2, rfl⟩⟩)
        have hπ_cont : Continuous π :=
          continuous_fst.prodMk (Continuous.subtype_mk (hφj_cont.comp continuous_snd) _)
        haveI : CompactSpace (closedBall (0 : Fin m → ℝ) 1) := isCompact_iff_compactSpace.mp
          (isCompact_closedBall 0 1)
        have hπ_closed : IsClosedMap π := hπ_cont.isClosedMap
        have hπ_surj : Function.Surjective π := by
          rintro ⟨t, ⟨x, y, hycb, rfl⟩⟩
          exact ⟨(t, ⟨y, hycb⟩), rfl⟩
        let S_j : Set (I × C_j) := { q | q.2.1 ∈ U_stage (d + 1) }
        -- Any (t, y) ∈ π ⁻¹' S_j satisfies y.1 ∈ cwCollar (U_stage d) W m j
        have hy_collar : ∀ a : π ⁻¹' S_j, a.1.2.1 ∈ cwCollar (U_stage d) W m j := by
          intro ⟨⟨t, y⟩, hyS⟩
          change φ_j y.1 ∈ U_stage (d + 1) at hyS
          by_cases hy1 : ‖y.1‖ = 1
          · have hxS : φ_j y.1 ∈ (RelCWComplex.skeleton (Set.univ : Set X) (n₀ + d) : Set X) :=
              RelCWComplex.cellFrontier_subset_skeleton (n₀ + d) j
                ⟨y.1, mem_sphere_zero_iff_norm.mpr hy1, rfl⟩
            have hyUd : φ_j y.1 ∈ U_stage d := by
              rcases hyS with hxUd | hxExt
              · exact hxUd
              · simp only [Set.mem_iUnion, Set.mem_image] at hxExt
                obtain ⟨e, y', hy', hy'_eq⟩ := hxExt
                by_cases hy'1 : ‖y'‖ = 1
                · rw [← hy'_eq, show y' = ‖y'‖⁻¹ • y' by rw [hy'1, inv_one, one_smul]]
                  exact hy'.2.2.1
                · exfalso
                  have hlt : ‖y'‖ < 1 := lt_of_le_of_ne hy'.2.1 hy'1
                  have hxO : RelCWComplex.map (C := (Set.univ : Set X)) m e y' ∈
                      RelCWComplex.openCell (C := (Set.univ : Set X)) m e :=
                    ⟨y', mem_ball_zero_iff.mpr hlt, rfl⟩
                  have hdisj := RelCWComplex.disjoint_skeleton_openCell (C := (Set.univ : Set X))
                    (n := n₀ + d) (m := m) (j := e) (Nat.cast_lt.mpr (Nat.lt_succ_self _))
                  exact Set.disjoint_left.mp hdisj (hy'_eq.symm ▸ hxS) hxO
            refine ⟨by rw [hy1]; norm_num, mem_closedBall_zero_iff.mp y.2, ?_, ?_⟩
            · rw [hy1, inv_one, one_smul]; exact hyUd
            · intro s
              have hpt : ((1 - (s : ℝ)) + (s : ℝ) / ‖y.1‖) • y.1 = y.1 := by
                rw [hy1, div_one]; simp
              rw [hpt]
              exact hU_W d hyUd
          · have hy_lt : ‖y.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp y.2) hy1
            have hy_ball : y.1 ∈ ball (0 : Fin m → ℝ) 1 := mem_ball_zero_iff.mpr hy_lt
            have hO : φ_j y.1 ∈ RelCWComplex.openCell (C := (Set.univ : Set X)) m j :=
              ⟨y.1, hy_ball, rfl⟩
            rcases hyS with hyUd | hyExt
            · have hdisj := RelCWComplex.disjoint_skeleton_openCell (C := (Set.univ : Set X))
                (n := n₀ + d) (m := m) (j := j) (Nat.cast_lt.mpr (Nat.lt_succ_self _))
              exact absurd hO (Set.disjoint_left.mp hdisj (hU_skel d hyUd))
            · simp only [Set.mem_iUnion, Set.mem_image] at hyExt
              obtain ⟨e, y', hy', hy'_eq⟩ := hyExt
              have he : e = j := by
                by_contra hne
                by_cases hy'1 : ‖y'‖ = 1
                · have hyUd : RelCWComplex.map (C := (Set.univ : Set X)) m e y' ∈ U_stage d := by
                    rw [show y' = ‖y'‖⁻¹ • y' by rw [hy'1, inv_one, one_smul]]
                    exact hy'.2.2.1
                  have hdisj := RelCWComplex.disjoint_skeleton_openCell (C := (Set.univ : Set X))
                    (n := n₀ + d) (m := m) (j := j) (Nat.cast_lt.mpr (Nat.lt_succ_self _))
                  exact Set.disjoint_left.mp hdisj (hy'_eq ▸ hU_skel d hyUd) hO
                · have hy'_lt : ‖y'‖ < 1 := lt_of_le_of_ne hy'.2.1 hy'1
                  have hxO' : RelCWComplex.map (C := (Set.univ : Set X)) m e y' ∈
                      RelCWComplex.openCell (C := (Set.univ : Set X)) m e :=
                    ⟨y', mem_ball_zero_iff.mpr hy'_lt, rfl⟩
                  have hdisj := RelCWComplex.disjoint_openCell_of_ne (C := (Set.univ : Set X))
                    (fun h => hne (eq_of_heq (Sigma.ext_iff.mp h).2))
                  exact Set.disjoint_left.mp hdisj hxO' (hy'_eq.symm ▸ hO)
              subst he
              have hy'_lt : ‖y'‖ < 1 := by
                by_contra hlt
                have hy'1 : ‖y'‖ = 1 := le_antisymm hy'.2.1 (not_lt.mp hlt)
                have hyUd : RelCWComplex.map (C := (Set.univ : Set X)) m e y' ∈ U_stage d := by
                  rw [show y' = ‖y'‖⁻¹ • y' by rw [hy'1, inv_one, one_smul]]
                  exact hy'.2.2.1
                have hdisj := RelCWComplex.disjoint_skeleton_openCell (C := (Set.univ : Set X))
                  (n := n₀ + d) (m := m) (j := e) (Nat.cast_lt.mpr (Nat.lt_succ_self _))
                exact Set.disjoint_left.mp hdisj (hy'_eq ▸ hU_skel d hyUd) hO
              have hinj := φ_j.injOn
              have hy'_src : y' ∈ φ_j.source := by
                rw [RelCWComplex.source_eq]; exact mem_ball_zero_iff.mpr hy'_lt
              have hy_src : y.1 ∈ φ_j.source := by
                rw [RelCWComplex.source_eq]; exact hy_ball
              have := hinj hy'_src hy_src hy'_eq
              exact this ▸ hy'
        let a : ℝ := (1 / 2 : ℝ) ^ (d + 2)
        let b : ℝ := (1 / 2 : ℝ) ^ (d + 1)
        let F1 : π ⁻¹' S_j → X := fun p =>
          let y := p.1.2.1
          let s : ℝ := max 0 (min 1 (((p.1.1 : ℝ) - a) / a))
          φ_j (((1 - s) + s / ‖y‖) • y)
        let F2 : π ⁻¹' S_j → X := fun p =>
          H_raw d (p.1.1, φ_j (‖p.1.2.1‖⁻¹ • p.1.2.1))
        have hF1_cont : Continuous F1 := by
          refine hφj_cont.comp (Continuous.subtype_mk ?_ ?_)
          · have hs_cont : Continuous (fun p : π ⁻¹' S_j =>
                max 0 (min 1 (((p.1.1 : ℝ) - a) / a))) :=
              continuous_const.max (continuous_const.min
                (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).sub
                  continuous_const).div_const a))
            have hy_cont : Continuous (fun p : π ⁻¹' S_j => p.1.2.1) :=
              continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
            have hnorm_ne : ∀ p : π ⁻¹' S_j, ‖p.1.2.1‖ ≠ 0 := fun p => by
              have : 1 / 2 < ‖p.1.2.1‖ := (hy_collar p).1
              linarith
            exact ((continuous_const.sub hs_cont).add (hs_cont.div hy_cont.norm hnorm_ne)).smul
              hy_cont
          · intro p
            rw [mem_closedBall_zero_iff]
            have hc := hy_collar p
            have hpos : 0 < ‖p.1.2.1‖ := by linarith [hc.1]
            let s : ℝ := max 0 (min 1 (((p.1.1 : ℝ) - a) / a))
            have hs0 : 0 ≤ s := le_max_left _ _
            have hs1 : s ≤ 1 := max_le zero_le_one (min_le_left _ _)
            have hc_pos : 0 < (1 - s) + s / ‖p.1.2.1‖ := by
              by_cases hs0' : s = 0
              · simp [hs0']
              · have := div_pos (lt_of_le_of_ne hs0 (Ne.symm hs0')) hpos; linarith
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
            exact (cwCollar_ray_coeff_mem hc.1 hc.2.1 hs0 hs1).2
        have hF2_cont : Continuous F2 := by
          let u_fn : π ⁻¹' S_j → X := fun p => φ_j (‖p.1.2.1‖⁻¹ • p.1.2.1)
          have hu_cont : Continuous u_fn := by
            refine hφj_cont.comp (Continuous.subtype_mk ?_ ?_)
            · have hy_cont : Continuous (fun p : π ⁻¹' S_j => p.1.2.1) :=
                continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
              have hnorm_ne : ∀ p : π ⁻¹' S_j, ‖p.1.2.1‖ ≠ 0 := fun p => by
                have : 1 / 2 < ‖p.1.2.1‖ := (hy_collar p).1; linarith
              exact (hy_cont.norm.inv₀ hnorm_ne).smul hy_cont
            · intro p
              rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm]
              have hpos : 0 < ‖p.1.2.1‖ := by linarith [(hy_collar p).1]
              rw [inv_mul_cancel₀ hpos.ne']
          have hu_F : ∀ p : π ⁻¹' S_j, u_fn p ∈
              RelCWComplex.cellFrontier (C := (Set.univ : Set X)) m j ∩ U_stage d := by
            intro p
            refine ⟨⟨‖p.1.2.1‖⁻¹ • p.1.2.1, ?_, rfl⟩, (hy_collar p).2.2.1⟩
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
            have hpos : 0 < ‖p.1.2.1‖ := by linarith [(hy_collar p).1]
            exact inv_mul_cancel₀ hpos.ne'
          obtain ⟨I_cell, hI⟩ := CWComplex.cellFrontier_subset_finite_closedCell
            (C := (Set.univ : Set X)) m j
          have hcov : (Set.univ : Set (π ⁻¹' S_j)) = ⋃ k ∈ (Finset.univ : Finset (Fin m)),
              ⋃ i ∈ I_cell k.1, { p : π ⁻¹' S_j | u_fn p ∈
                RelCWComplex.closedCell (C := (Set.univ : Set X)) k.1 i } := by
            ext p
            simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_univ,
              true_and, exists_prop, true_iff]
            have hxI := hI (hu_F p).1
            simp only [Set.mem_iUnion, exists_prop] at hxI
            obtain ⟨k, hkm, i, hi, hxC⟩ := hxI
            exact ⟨⟨k, hkm⟩, i, hi, hxC⟩
          have hpieces : ∀ (k : Fin m) (i : RelCWComplex.cell (Set.univ : Set X) k.1),
              ContinuousOn F2 { p : π ⁻¹' S_j | u_fn p ∈
                RelCWComplex.closedCell (C := (Set.univ : Set X)) k.1 i } := by
            intro k i
            let S_ki := { p : π ⁻¹' S_j | u_fn p ∈
              RelCWComplex.closedCell (C := (Set.univ : Set X)) k.1 i }
            rw [continuousOn_iff_continuous_restrict]
            have hkle : k.1 ≤ n₀ + d := Nat.lt_succ_iff.mp k.2
            let map_p : S_ki → I × (Subtype.val : U → X) ⁻¹'
                (U_stage d ∩ RelCWComplex.closedCell (C := (Set.univ : Set X)) k.1 i) :=
              fun p => (p.1.1.1, ⟨⟨u_fn p.1, Set.mem_iUnion.mpr ⟨d, (hu_F p.1).2⟩⟩,
                (hu_F p.1).2, p.2⟩)
            have hmap_cont : Continuous map_p :=
              (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
                (Continuous.subtype_mk (Continuous.subtype_mk (hu_cont.comp continuous_subtype_val) _) _)
            exact (ih k.1 hkle i).comp hmap_cont
          rw [← continuousOn_univ, hcov]
          refine continuousOn_biUnion_finset_of_isClosed Finset.univ ?_ ?_
          · intro k _
            have hclosed_k : ∀ (t : Finset (RelCWComplex.cell (Set.univ : Set X) k.1)),
                IsClosed (⋃ i ∈ t, { p : π ⁻¹' S_j | u_fn p ∈
                  RelCWComplex.closedCell (C := (Set.univ : Set X)) k.1 i }) := by
              intro t
              induction t using Finset.induction_on with
              | empty => simp
              | @insert i t _ iht =>
                have hbi : (⋃ i' ∈ insert i t, { p : π ⁻¹' S_j | u_fn p ∈
                    RelCWComplex.closedCell (C := (Set.univ : Set X)) k.1 i' }) =
                    { p : π ⁻¹' S_j | u_fn p ∈
                      RelCWComplex.closedCell (C := (Set.univ : Set X)) k.1 i } ∪
                    ⋃ i' ∈ t, { p : π ⁻¹' S_j | u_fn p ∈
                      RelCWComplex.closedCell (C := (Set.univ : Set X)) k.1 i' } := by
                  ext p; simp
                rw [hbi]
                exact (RelCWComplex.isClosed_closedCell.preimage hu_cont).union iht
            exact hclosed_k (I_cell k.1)
          · intro k _
            exact continuousOn_biUnion_finset_of_isClosed (I_cell k.1)
              (fun i _ => RelCWComplex.isClosed_closedCell.preimage hu_cont)
              (fun i _ => hpieces k i)
        let S1 : Set (π ⁻¹' S_j) := { p | (p.1.1 : ℝ) ≤ b }
        let S2 : Set (π ⁻¹' S_j) := { p | b ≤ (p.1.1 : ℝ) }
        have hS1_closed : IsClosed S1 := isClosed_Iic.preimage
          (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
        have hS2_closed : IsClosed S2 := isClosed_Ici.preimage
          (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
        have h_agree : Set.EqOn (fun p => if (p.1.1 : ℝ) ≤ b then F1 p else F2 p) F1 S1 :=
          fun _ hp => if_pos hp
        have h_agree2 : Set.EqOn (fun p => if (p.1.1 : ℝ) ≤ b then F1 p else F2 p) F2 S2 := by
          intro p hp
          dsimp only
          by_cases hpb : (p.1.1 : ℝ) ≤ b
          · rw [if_pos hpb]
            have hpb_eq : (p.1.1 : ℝ) = b := le_antisymm hpb hp
            have hs1 : max 0 (min 1 (((p.1.1 : ℝ) - a) / a)) = 1 := by
              rw [hpb_eq]
              have hba : (b - a) / a = 1 := by
                dsimp [a, b]
                have ha0 : (1 / 2 : ℝ) ^ (d + 2) ≠ 0 := by positivity
                rw [show d + 2 = (d + 1) + 1 by ring, pow_succ]
                field_simp
                ring
              rw [hba]; norm_num
            dsimp only [F1, F2]
            rw [hs1, sub_self, zero_add, one_div]
            have hyunit_mem : φ_j (‖p.1.2.1‖⁻¹ • p.1.2.1) ∈ U_stage d :=
              (hy_collar p).2.2.1
            exact ((hH_raw_mem_and_end d p.1.1 hyunit_mem).2.1 hpb).symm
          · rw [if_neg hpb]
        have hpaste : Continuous (fun p : π ⁻¹' S_j =>
            if (p.1.1 : ℝ) ≤ b then F1 p else F2 p) := by
          rw [← continuousOn_univ, show (Set.univ : Set (π ⁻¹' S_j)) = S1 ∪ S2 from by
            ext p; simp [S1, S2, le_total]]
          exact (hF1_cont.continuousOn.congr fun _ hp => h_agree hp).union_of_isClosed
            (hF2_cont.continuousOn.congr fun _ hp => h_agree2 hp) hS1_closed hS2_closed
        let G : S_j → X := fun q => H_raw (d + 1) (q.1.1, q.1.2.1)
        have hG_comp : (fun a : π ⁻¹' S_j => G ⟨π a.1, a.2⟩) =
            (fun p : π ⁻¹' S_j => if (p.1.1 : ℝ) ≤ b then F1 p else F2 p) := by
          ext p
          change H_raw (d + 1) (p.1.1, φ_j p.1.2.1) = _
          rcases em (φ_j p.1.2.1 ∈ U_stage d) with hxd | hxd_neg
          · rw [hH_raw_ext d p.1.1 hxd]
            have hy1 : ‖p.1.2.1‖ = 1 := by
              by_contra hne
              have hlt : ‖p.1.2.1‖ < 1 := lt_of_le_of_ne (hy_collar p).2.1 hne
              have hO : φ_j p.1.2.1 ∈ RelCWComplex.openCell (C := (Set.univ : Set X)) m j :=
                ⟨p.1.2.1, mem_ball_zero_iff.mpr hlt, rfl⟩
              have hdisj := RelCWComplex.disjoint_skeleton_openCell (C := (Set.univ : Set X))
                (n := n₀ + d) (m := m) (j := j) (Nat.cast_lt.mpr (Nat.lt_succ_self _))
              exact Set.disjoint_left.mp hdisj (hU_skel d hxd) hO
            by_cases hpb : (p.1.1 : ℝ) ≤ b
            · rw [if_pos hpb]
              dsimp only [F1]
              have hpt : (((1 - max 0 (min 1 (((p.1.1 : ℝ) - a) / a))) +
                  max 0 (min 1 (((p.1.1 : ℝ) - a) / a)) / ‖p.1.2.1‖) • p.1.2.1) =
                  p.1.2.1 := by
                rw [hy1, div_one]; simp
              rw [hpt]
              exact (hH_raw_mem_and_end d p.1.1 hxd).2.1 hpb
            · rw [if_neg hpb]
              dsimp only [F2]
              have hpt : ‖p.1.2.1‖⁻¹ • p.1.2.1 = p.1.2.1 := by
                rw [hy1, inv_one, one_smul]
              rw [hpt]
          · have hy_lt : ‖p.1.2.1‖ < 1 := by
              by_contra hlt
              have hy1 : ‖p.1.2.1‖ = 1 := le_antisymm (hy_collar p).2.1 (not_lt.mp hlt)
              apply hxd_neg
              rw [show p.1.2.1 = ‖p.1.2.1‖⁻¹ • p.1.2.1 by rw [hy1, inv_one, one_smul]]
              exact (hy_collar p).2.2.1
            have hy_ball : p.1.2.1 ∈ ball (0 : Fin m → ℝ) 1 := mem_ball_zero_iff.mpr hy_lt
            have hex : ∃ e : RelCWComplex.cell (Set.univ : Set X) (n₀ + d + 1),
                φ_j p.1.2.1 ∈ RelCWComplex.map (C := (Set.univ : Set X)) (n₀ + d + 1) e ''
                  cwCollar (U_stage d) W (n₀ + d + 1) e :=
              ⟨j, p.1.2.1, hy_collar p, rfl⟩
            have hO : φ_j p.1.2.1 ∈ RelCWComplex.openCell (C := (Set.univ : Set X)) m j :=
              ⟨p.1.2.1, hy_ball, rfl⟩
            have he_eq : Classical.choose hex = j := by
              let e := Classical.choose hex
              obtain ⟨y', hy', hy'_eq⟩ := Classical.choose_spec hex
              by_contra he_ne
              by_cases hy'1 : ‖y'‖ = 1
              · have hyUd : RelCWComplex.map (C := (Set.univ : Set X)) m e y' ∈ U_stage d := by
                  rw [show y' = ‖y'‖⁻¹ • y' by rw [hy'1, inv_one, one_smul]]
                  exact hy'.2.2.1
                have hdisj := RelCWComplex.disjoint_skeleton_openCell (C := (Set.univ : Set X))
                  (n := n₀ + d) (m := m) (j := j) (Nat.cast_lt.mpr (Nat.lt_succ_self _))
                exact Set.disjoint_left.mp hdisj (hy'_eq ▸ hU_skel d hyUd) hO
              · have hy'_lt : ‖y'‖ < 1 := lt_of_le_of_ne hy'.2.1 hy'1
                have hxO' : RelCWComplex.map (C := (Set.univ : Set X)) m e y' ∈
                    RelCWComplex.openCell (C := (Set.univ : Set X)) m e :=
                  ⟨y', mem_ball_zero_iff.mpr hy'_lt, rfl⟩
                have hdisj := RelCWComplex.disjoint_openCell_of_ne (C := (Set.univ : Set X))
                  (fun h => he_ne (eq_of_heq (Sigma.ext_iff.mp h).2))
                exact Set.disjoint_left.mp hdisj hxO' (hy'_eq.symm ▸ hO)
            have hsymm : φ_j.symm (φ_j p.1.2.1) = p.1.2.1 :=
              φ_j.left_inv (by rw [RelCWComplex.source_eq]; exact hy_ball)
            rw [hH_raw_ext_neg d p.1.1 hxd_neg hex]
            dsimp only
            rw [he_eq]
            change (if (p.1.1 : ℝ) ≤ b then φ_j _ else _) = _
            rw [hsymm]
        have hG_cont : Continuous G :=
          continuous_of_comp_isClosedMap_preimage hπ_closed hπ_surj G (hG_comp ▸ hpaste)
        let lift_D : I × D_sub → S_j := fun p => ⟨(p.1, ⟨p.2.1.1, p.2.2.2⟩), p.2.2.1⟩
        have hlift_D_cont : Continuous lift_D :=
          Continuous.subtype_mk (continuous_fst.prodMk (Continuous.subtype_mk
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)) _)) _
        exact hG_cont.comp hlift_D_cont
  -- Now assemble H : C(I × U, U)
  let stageOf : U → ℕ := fun u => Classical.choose (Set.mem_iUnion.mp u.2)
  have hstageOf_mem : ∀ u : U, u.1 ∈ U_stage (stageOf u) :=
    fun u => Classical.choose_spec (Set.mem_iUnion.mp u.2)
  let H_val : I × U → X := fun p => H_raw (stageOf p.2) (p.1, p.2.1)
  have hH_val_eq : ∀ {d : ℕ} (t : I) {u : U}, u.1 ∈ U_stage d →
      H_val (t, u) = H_raw d (t, u.1) := by
    intro d t u hud
    have hstep : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → ∀ hu : u.1 ∈ U_stage d₁,
        H_raw d₂ (t, u.1) = H_raw d₁ (t, u.1) := by
      intro d₁ d₂ h12 hu
      induction h12 with
      | refl => rfl
      | step h ih => rw [hH_raw_ext _ t (hU_mono h hu), ih]
    let m := max (stageOf u) d
    exact (hstep (le_max_left (stageOf u) d) (hstageOf_mem u)).symm.trans
      (hstep (le_max_right (stageOf u) d) hud)
  have hH_mem : ∀ p : I × U, H_val p ∈ U := fun p =>
    Set.mem_iUnion.mpr ⟨stageOf p.2, (hH_raw_mem_and_end (stageOf p.2) p.1 (hstageOf_mem p.2)).1⟩
  have hH_cont : Continuous (fun p : I × U => (⟨H_val p, hH_mem p⟩ : U)) := by
    refine Continuous.subtype_mk ?_ _
    refine cw_continuous_prod_I hU_open (fun p => H_val p) fun k j => ?_
    let d := k - n₀
    have hkd : k ≤ n₀ + d := by omega
    have hsub_d : ∀ q : (Subtype.val : U → X) ⁻¹'
        RelCWComplex.closedCell (C := (Set.univ : Set X)) k j,
        q.1.1 ∈ U_stage d := by
      intro q
      obtain ⟨d', hd'⟩ := Set.mem_iUnion.mp q.1.2
      by_cases hle : d' ≤ d
      · exact hU_mono hle hd'
      · exact h_stage_down hkd (le_of_not_ge hle) hd' q.2
    let lift_q : (Subtype.val : U → X) ⁻¹'
        RelCWComplex.closedCell (C := (Set.univ : Set X)) k j →
        (Subtype.val : U → X) ⁻¹'
          (U_stage d ∩ RelCWComplex.closedCell (C := (Set.univ : Set X)) k j) :=
      fun q => ⟨q.1, hsub_d q, q.2⟩
    have hlift_cont : Continuous lift_q := Continuous.subtype_mk continuous_subtype_val _
    have heq_p : (fun p : I × (Subtype.val : U → X) ⁻¹'
        RelCWComplex.closedCell (C := (Set.univ : Set X)) k j => H_val (p.1, p.2.1)) =
        (fun p => H_raw d (p.1, (lift_q p.2).1.1)) := by
      ext p
      exact hH_val_eq p.1 (hsub_d p.2)
    rw [heq_p]
    exact (hH_raw_cont d k hkd j).comp (continuous_fst.prodMk (hlift_cont.comp continuous_snd))
  refine ⟨U, hU_open, hx₀U, hU_W_all, ⟨_, hH_cont⟩, ?_, ?_⟩
  · intro u
    apply Subtype.ext
    change H_val (0, u) = u.1
    exact (hH_raw_mem_and_end (stageOf u) 0 (hstageOf_mem u)).2.1 (by positivity)
  · intro u
    apply Subtype.ext
    change H_val (1, u) = x₀
    exact (hH_raw_mem_and_end (stageOf u) 1 (hstageOf_mem u)).2.2

lemma cw_stronglyLocallyContractible {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] : StronglyLocallyContractibleSpace X := by
  refine ⟨fun x => ?_⟩
  rw [Filter.hasBasis_self]
  intro W hW
  obtain ⟨W₀, hW₀W, hW₀_open, hxW₀⟩ := mem_nhds_iff.mp hW
  obtain ⟨U, hU_open, hxU, hUW₀, H, hH0, hH1⟩ := cw_locally_contractible x hW₀_open hxW₀
  have hU_nhds : U ∈ 𝓝 x := hU_open.mem_nhds hxU
  have hU_contr : ContractibleSpace U := by
    rw [contractible_iff_id_nullhomotopic]
    refine ⟨⟨x, hxU⟩, ⟨⟨H, ?_, ?_⟩⟩⟩
    · intro u; exact hH0 u
    · intro u; exact hH1 u
  exact ⟨U, hU_nhds, hU_contr, hUW₀.trans hW₀W⟩

lemma cw_locallyPathConnected {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] : LocallyPathConnectedSpace X := by
  have : StronglyLocallyContractibleSpace X := cw_stronglyLocallyContractible
  infer_instance

lemma cw_pathConnected {X : Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [CWComplex (Set.univ : Set X)] : PathConnectedSpace X := by
  have : LocallyPathConnectedSpace X := cw_locallyPathConnected
  exact PathConnectedSpace.of_locallyPathConnectedSpace

end SectionC

/-! ## Section D: Injectivity and surjectivity of ψ_Z -/

noncomputable section SectionD

open Filter

private instance spaceT2 (Z : Space) : T2Space Z.carrier := Z.haus
private instance spaceConnected (Z : Space) : ConnectedSpace Z.carrier := Z.connected
private instance spaceCW (Z : Space) : CWComplex (Set.univ : Set Z.carrier) := Z.cw

private lemma unit_mul_self (u : ℤˣ) : u * u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private noncomputable def pRPCov : IsCoveringMap pRP :=
  IsQuotientCoveringMap.isCoveringMap pRP ℤˣ pRP_isQuotientCoveringMap

private lemma SInf.smul_injOn_unit (x : SInf) : Function.Injective (fun u : ℤˣ => u • x) := by
  intro u v huv
  obtain ⟨k, hk⟩ := x.2.2.2
  have hcoord : (u : ℝ) * x.1 k = (v : ℝ) * x.1 k := congrArg (fun z : SInf => z.1 k) huv
  have hxk_ne : x.1 k ≠ 0 := by intro h0; simp [h0] at hk
  have huv_real : (u : ℝ) = (v : ℝ) := mul_right_cancel₀ hxk_ne hcoord
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;>
    first | rfl | (exfalso; norm_num at huv_real)

private lemma SInf.monodromy_smul (γ : C(I, RPInf)) (e : SInf) (he : γ 0 = pRP e) (u : ℤˣ) :
    pRPCov.liftPath γ (u • e)
      (by
        rw [he]
        exact (Quotient.sound ⟨u, rfl⟩ : pRP (u • e) = pRP e).symm) =
      ⟨fun t => u • pRPCov.liftPath γ e he t,
        (continuous_const_smul u).comp (pRPCov.liftPath γ e he).continuous⟩ := by
  symm
  refine (pRPCov.eq_liftPath_iff' _).mpr ⟨?_, ?_⟩
  · ext t
    change pRP (u • pRPCov.liftPath γ e he t) = γ t
    rw [show pRP (u • pRPCov.liftPath γ e he t) =
      pRP (pRPCov.liftPath γ e he t) from Quotient.sound ⟨u, rfl⟩]
    exact congr_fun (pRPCov.liftPath_lifts γ e he) t
  · change u • pRPCov.liftPath γ e he 0 = u • e
    rw [pRPCov.liftPath_zero]

private lemma liftPath_pointwise_congr {γ γ' : C(I, RPInf)} (h : ∀ t, γ t = γ' t)
    (e : SInf) (he : γ 0 = pRP e) (he' : γ' 0 = pRP e) :
    pRPCov.liftPath γ e he = pRPCov.liftPath γ' e he' := by
  refine (pRPCov.eq_liftPath_iff' _).mpr ⟨?_, pRPCov.liftPath_zero γ e he⟩
  ext t
  change pRP (pRPCov.liftPath γ e he t) = γ' t
  rw [show pRP (pRPCov.liftPath γ e he t) = γ t from
    congr_fun (pRPCov.liftPath_lifts γ e he) t]
  exact h t

private lemma liftPath_start_congr {γ : C(I, RPInf)} {e₁ e₂ : SInf}
    (h : e₁ = e₂) (he₁ : γ 0 = pRP e₁) (he₂ : γ 0 = pRP e₂) :
    pRPCov.liftPath γ e₁ he₁ = pRPCov.liftPath γ e₂ he₂ := by
  refine (pRPCov.eq_liftPath_iff' _).mpr ⟨pRPCov.liftPath_lifts γ e₁ he₁, ?_⟩
  rw [pRPCov.liftPath_zero]
  exact h

private lemma SInf.smul_neg_ne_smul (r : ℤˣ) (x : SInf) : r • x ≠ (-r) • x := by
  intro h
  obtain ⟨k, hk⟩ := x.2.2.2
  have hcoord := congrArg (fun y : SInf => y.1 k) h
  simp only [SInf.smul_apply] at hcoord
  have hval : ((-r : ℤˣ) : ℝ) = -(r : ℝ) := by
    rcases Int.units_eq_one_or r with rfl | rfl <;> norm_num
  rw [hval] at hcoord
  have hzero : (r : ℝ) * x.1 k = 0 := by linarith
  have hxne : x.1 k ≠ 0 := by intro h0; simp [h0] at hk
  exact mul_ne_zero (intUnit_ne_zero r) hxne hzero

private lemma liftPath_trans_endpoint {x y w : RPInf} (pa : Path x y) (pb : Path y w)
    (e : SInf)
    (ha : pa.toContinuousMap 0 = pRP e)
    (hb : pb.toContinuousMap 0 = pRP ((pRPCov.liftPath pa.toContinuousMap e ha) 1))
    (hs : (pa.trans pb).toContinuousMap 0 = pRP e) :
    (pRPCov.liftPath (pa.trans pb).toContinuousMap e hs) 1 =
      (pRPCov.liftPath pb.toContinuousMap
        ((pRPCov.liftPath pa.toContinuousMap e ha) 1) hb) 1 := by
  have hpe : x = pRP e := pa.source.symm.trans ha
  have htrans := pRPCov.liftPath_trans (p := pRP) (e := e) (γ := pa) (γ' := pb) hpe
  have htrans1 := congrArg (fun f : C(I, SInf) => f 1) htrans
  have h1 : ¬(((1 : I) : ℝ) ≤ 1 / 2) := by norm_num
  have hpt : (⟨2 * ((1 : I) : ℝ) - 1, by constructor <;> norm_num⟩ : I) = (1 : I) := by
    ext; norm_num
  simp only [Path.trans_apply, Path.coe_toContinuousMap, ContinuousMap.coe_mk,
    h1, ↓reduceDIte, hpt] at htrans1
  change (pRPCov.liftPath (↑(pa.trans pb)) e hs) 1 =
    (pRPCov.liftPath (↑pb) ((pRPCov.liftPath (↑pa) e ha) 1) hb) 1
  exact htrans1

private lemma liftPath_map_congr {Z : Space} (hη : C(Z.carrier, RPInf))
    {a b : Z.carrier} (δ : Path a b) (e : SInf)
    (he1 : (hη.comp δ.toContinuousMap) 0 = pRP e)
    (he2 : (δ.map hη.continuous).toContinuousMap 0 = pRP e) :
    pRPCov.liftPath (hη.comp δ.toContinuousMap) e he1 =
      pRPCov.liftPath (δ.map hη.continuous).toContinuousMap e he2 :=
  liftPath_pointwise_congr (fun t => rfl) e he1 he2

private lemma liftPath_concat_endpoint {Z : Space} (hη : C(Z.carrier, RPInf))
    {w z : Z.carrier} (δa : Path Z.pt w) (δb : Path w z)
    (e : SInf)
    (hs : (hη.comp (δa.trans δb).toContinuousMap) 0 = pRP e)
    (ha : (hη.comp δa.toContinuousMap) 0 = pRP e)
    (hb : (hη.comp δb.toContinuousMap) 0 = pRP
      ((pRPCov.liftPath (hη.comp δa.toContinuousMap) e ha) 1)) :
    (pRPCov.liftPath (hη.comp (δa.trans δb).toContinuousMap) e hs) 1 =
      (pRPCov.liftPath (hη.comp δb.toContinuousMap)
        ((pRPCov.liftPath (hη.comp δa.toContinuousMap) e ha) 1) hb) 1 := by
  let pa : Path (hη Z.pt) (hη w) := δa.map hη.continuous
  let pb : Path (hη w) (hη z) := δb.map hη.continuous
  have hmap : (δa.trans δb).map hη.continuous = pa.trans pb := by
    simpa only [pa, pb] using Path.map_trans δa δb hη.continuous
  have hpa : pa.toContinuousMap 0 = pRP e := by
    change (hη.comp δa.toContinuousMap) 0 = pRP e
    exact ha
  have ha_eq : pRPCov.liftPath pa.toContinuousMap e hpa =
      pRPCov.liftPath (hη.comp δa.toContinuousMap) e ha :=
    (liftPath_map_congr hη δa e ha hpa).symm
  have hb' : pb.toContinuousMap 0 = pRP
      ((pRPCov.liftPath pa.toContinuousMap e hpa) 1) := by
    have h0 : pb.toContinuousMap 0 = (hη.comp δb.toContinuousMap) 0 := by rfl
    rw [h0, hb]
    exact congrArg (fun g : C(I, SInf) => pRP (g 1)) ha_eq
  have hps : (pa.trans pb).toContinuousMap 0 = pRP e := by
    rw [← hmap]
    exact hs
  have htrans_end := liftPath_trans_endpoint pa pb e hpa hb' hps
  have hleft : (pRPCov.liftPath (hη.comp (δa.trans δb).toContinuousMap) e hs) 1 =
      (pRPCov.liftPath (pa.trans pb).toContinuousMap e hps) 1 := by
    have hpath := liftPath_map_congr hη (δa.trans δb) e hs (by simpa [hmap] using hs)
    -- the mapped path toContinuousMap is pa.trans pb
    have hpath' : pRPCov.liftPath (hη.comp (δa.trans δb).toContinuousMap) e hs =
        pRPCov.liftPath ((δa.trans δb).map hη.continuous).toContinuousMap e
          (by simpa [hmap] using hs) := hpath
    have hpath'' : pRPCov.liftPath ((δa.trans δb).map hη.continuous).toContinuousMap e
          (by simpa [hmap] using hs) =
        pRPCov.liftPath (pa.trans pb).toContinuousMap e hps := by
      exact liftPath_pointwise_congr (γ := ((δa.trans δb).map hη.continuous).toContinuousMap)
        (γ' := (pa.trans pb).toContinuousMap) (fun t => by rw [hmap]) e
        (by simpa [hmap] using hs) hps
    exact congrArg (fun g : C(I, SInf) => g 1) (hpath'.trans hpath'')
  have hright : (pRPCov.liftPath pb.toContinuousMap
        ((pRPCov.liftPath pa.toContinuousMap e hpa) 1) hb') 1 =
      (pRPCov.liftPath (hη.comp δb.toContinuousMap)
        ((pRPCov.liftPath (hη.comp δa.toContinuousMap) e ha) 1) hb) 1 := by
    have hstart : (pRPCov.liftPath pa.toContinuousMap e hpa) 1 =
        (pRPCov.liftPath (hη.comp δa.toContinuousMap) e ha) 1 :=
      congrArg (fun g : C(I, SInf) => g 1) ha_eq
    have hb'' : pb.toContinuousMap 0 = pRP
        ((pRPCov.liftPath (hη.comp δa.toContinuousMap) e ha) 1) := by
      rw [← hstart]; exact hb'
    have hcomp := liftPath_pointwise_congr (γ := pb.toContinuousMap)
      (γ' := hη.comp δb.toContinuousMap) (fun t => rfl) _ hb' hb''
    have hcomp1 := congrArg (fun g : C(I, SInf) => g 1) hcomp
    have hswitch := congrArg (fun g : C(I, SInf) => g 1)
      (liftPath_start_congr (γ := hη.comp δb.toContinuousMap) (e₁ :=
        (pRPCov.liftPath pa.toContinuousMap e hpa) 1) hstart hb'' hb)
    exact hcomp1.trans hswitch
  calc
    (pRPCov.liftPath (hη.comp (δa.trans δb).toContinuousMap) e hs) 1
        = (pRPCov.liftPath (pa.trans pb).toContinuousMap e hps) 1 := hleft
    _ = (pRPCov.liftPath pb.toContinuousMap
          ((pRPCov.liftPath pa.toContinuousMap e hpa) 1) hb') 1 := htrans_end
    _ = (pRPCov.liftPath (hη.comp δb.toContinuousMap)
          ((pRPCov.liftPath (hη.comp δa.toContinuousMap) e ha) 1) hb) 1 := hright

private lemma liftPath_endpoint_of_continuous_family {Z : Space}
    (hη : C(Z.carrier, RPInf)) {a b : Z.carrier} (δ : Path a b)
    (S : I → SInf) (hS_cont : Continuous S)
    (hS_lift : ∀ t : I, pRP (S t) = hη (δ t))
    (he : (hη.comp δ.toContinuousMap) 0 = pRP (S 0)) :
    (pRPCov.liftPath (hη.comp δ.toContinuousMap) (S 0) he) 1 = S 1 := by
  have hΓ : (⟨S, hS_cont⟩ : C(I, SInf)) =
      pRPCov.liftPath (hη.comp δ.toContinuousMap) (S 0) he := by
    refine (pRPCov.eq_liftPath_iff' _).mpr ⟨?_, ?_⟩
    · ext t
      exact hS_lift t
    · rfl
  have h1 := congrArg (fun g : C(I, SInf) => g 1) hΓ
  exact h1.symm

private lemma unit_ratio_eq_on_I {u v : C(I, SInf)}
    (h : ∀ t : I, ∃ r : ℤˣ, r • u t = v t) (r0 : ℤˣ) (h0 : r0 • u 0 = v 0) :
    ∀ t : I, r0 • u t = v t := by
  let A : Set I := {t | r0 • u t = v t}
  let B : Set I := {t | (-r0) • u t = v t}
  have hA_closed : IsClosed A :=
    isClosed_eq ((continuous_const_smul r0).comp u.continuous) v.continuous
  have hB_closed : IsClosed B :=
    isClosed_eq ((continuous_const_smul (-r0)).comp u.continuous) v.continuous
  have hcover : (Set.univ : Set I) ⊆ A ∪ B := by
    intro t _
    obtain ⟨r, hr⟩ := h t
    rcases Int.units_eq_one_or r0 with rfl | rfl <;>
      rcases Int.units_eq_one_or r with rfl | rfl <;>
      simp_all [A, B]
  have hΑB : A ∩ B = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro t ht
    exact SInf.smul_neg_ne_smul r0 (u t) (ht.1.trans ht.2.symm)
  have hpre : IsPreconnected (Set.univ : Set I) := isPreconnected_univ
  intro t
  by_cases hBne : (Set.univ ∩ B).Nonempty
  · exfalso
    obtain ⟨x, -, hxAB⟩ := isPreconnected_closed_iff.mp hpre A B hA_closed hB_closed hcover
      ⟨0, trivial, h0⟩ hBne
    exact Set.notMem_empty x (hΑB ▸ ⟨hxAB.1, hxAB.2⟩)
  · have hBempty : B = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hxB
      exact hBne ⟨x, trivial, hxB⟩
    have ht : t ∈ A := by
      rcases hcover (Set.mem_univ t) with htA | htB
      · exact htA
      · rw [hBempty] at htB
        exact htB.elim
    exact ht

private def toRP {Z : Space} (f : Based Z RPInfSpace) : C(Z.carrier, RPInf) :=
  ⟨f.toMap, f.toMap.continuous⟩

private lemma toRP_apply {Z : Space} (f : Based Z RPInfSpace) (z : Z.carrier) :
    toRP f z = f.toMap z := rfl

private lemma psi_path_start (Z : Space) (f : Based Z RPInfSpace) {z : Z.carrier}
    (γ : Path Z.pt z) : ((toRP f).comp γ.toContinuousMap) 0 = pRP e0 := by
  change f.toMap (γ 0) = pRP e0
  rw [γ.source]
  simpa [RPInfSpace] using f.fixed

private lemma psi_loop_smul (Z : Space) (f : Based Z RPInfSpace) (γ : Path Z.pt Z.pt) :
    psi Z f (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) • e0 =
      (pRPCov.liftPath ((toRP f).comp γ.toContinuousMap) e0 (psi_path_start Z f γ)) 1 := by
  let α := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  have hpsi : psi Z f α =
      (pRP_isQuotientCoveringMap.fundamentalGroupToMulOpposite ⟨e0, rfl⟩
        (pi1Map f α)).unop := rfl
  rw [hpsi]
  have hmul := pRP_isQuotientCoveringMap.unop_fundamentalGroupToMulOpposite_smul
    (e := (⟨e0, by simp⟩ : pRP ⁻¹' {pRP e0})) (γ := pi1Map f α)
  rw [hmul]
  let η : Path (pRP e0) (pRP e0) :=
    { toFun := fun t => (toRP f) (γ t)
      continuous_toFun := (toRP f).continuous.comp γ.continuous
      source' := psi_path_start Z f γ
      target' := by
        change (toRP f) (γ 1) = pRP e0
        rw [γ.target, toRP_apply]
        simpa [RPInfSpace] using f.fixed }
  have hpi : pi1Map f α = Path.Homotopic.Quotient.mk η := by
    simp only [pi1Map, α, FundamentalGroup.fromPath, FundamentalGroup.mapOfEq_apply]
    rw [← Path.Homotopic.Quotient.mk_map]
    rfl
  rw [hpi]
  dsimp only [IsCoveringMap.monodromy]
  rfl

private abbrev PullbackCov {Z : Space} (f : Based Z RPInfSpace) : Type :=
  { p : Z.carrier × SInf // f.toMap p.1 = pRP p.2 }

private instance {Z : Space} (f : Based Z RPInfSpace) : T2Space (PullbackCov f) :=
  inferInstanceAs (T2Space { p : Z.carrier × SInf // f.toMap p.1 = pRP p.2 })

private instance {Z : Space} (f : Based Z RPInfSpace) : MulAction ℤˣ (PullbackCov f) where
  smul u p := ⟨(p.1.1, u • p.1.2), by
    rw [p.2]
    exact (Quotient.sound ⟨u, rfl⟩ : pRP (u • p.1.2) = pRP p.1.2).symm⟩
  one_smul p := Subtype.ext (Prod.ext rfl (one_smul _ _))
  mul_smul u v p := Subtype.ext (Prod.ext rfl (mul_smul _ _ _))

private lemma PullbackCov.smul_def {Z : Space} {f : Based Z RPInfSpace} (u : ℤˣ) (p : PullbackCov f) :
    (u • p).1 = (p.1.1, u • p.1.2) := rfl

private instance {Z : Space} (f : Based Z RPInfSpace) : ContinuousConstSMul ℤˣ (PullbackCov f) where
  continuous_const_smul u := Continuous.subtype_mk
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_const_smul u).comp (continuous_snd.comp continuous_subtype_val))) _

private def pullbackProj {Z : Space} (f : Based Z RPInfSpace) : PullbackCov f → Z.carrier :=
  fun p => p.1.1

private lemma pullbackProj_continuous {Z : Space} (f : Based Z RPInfSpace) :
    Continuous (pullbackProj f) :=
  continuous_fst.comp continuous_subtype_val

private lemma pullbackProj_surjective {Z : Space} (f : Based Z RPInfSpace) :
    Function.Surjective (pullbackProj f) := by
  intro z
  obtain ⟨x, hx⟩ := Quotient.exists_rep (f.toMap z)
  exact ⟨⟨(z, x), hx.symm⟩, rfl⟩

private lemma pullbackProj_isCoveringMap {Z : Space} (f : Based Z RPInfSpace) :
    IsCoveringMap (pullbackProj f) := by
  intro z
  have hcov := pRPCov (f.toMap z)
  rcases hcov with ⟨hdisc, U₀, hzU₀, hU₀_open, hpU₀_open, H₀, hH₀⟩
  let U : Set Z.carrier := f.toMap ⁻¹' U₀
  have hU_open : IsOpen U := hU₀_open.preimage f.toMap.continuous
  have hqU_open : IsOpen (pullbackProj f ⁻¹' U) := hU_open.preimage (pullbackProj_continuous f)
  have hF : IsEvenlyCovered (pullbackProj f) z (pRP ⁻¹' {f.toMap z}) := by
    refine ⟨hdisc, U, hzU₀, hU_open, hqU_open, ?_, ?_⟩
    · refine
        { toFun := fun p => (⟨p.1.1.1, by exact p.2⟩,
            (H₀ ⟨p.1.1.2, by
              have hpU : f.toMap p.1.1.1 ∈ U₀ := p.2
              have h := hpU
              rw [p.1.2] at h
              exact h⟩).2)
          invFun := fun xi =>
            let s : pRP ⁻¹' U₀ := H₀.symm (⟨f.toMap xi.1.1, xi.1.2⟩, xi.2)
            ⟨⟨(xi.1.1, s.1), by
              rw [← hH₀ s, H₀.apply_symm_apply]⟩, xi.1.2⟩
          left_inv := ?_
          right_inv := ?_
          continuous_toFun := ?_
          continuous_invFun := ?_ }
      · intro p
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · let hpU : f.toMap p.1.1.1 ∈ U₀ := p.2
          let hpRP : pRP p.1.1.2 ∈ U₀ := by
            have h := hpU
            rw [p.1.2] at h
            exact h
          let x : pRP ⁻¹' U₀ := ⟨p.1.1.2, hpRP⟩
          have hpair : H₀ x = (⟨f.toMap p.1.1.1, hpU⟩, (H₀ x).2) := by
            apply Prod.ext
            · apply Subtype.ext
              rw [hH₀ x]
              exact p.1.2.symm
            · rfl
          change (H₀.symm (⟨f.toMap p.1.1.1, hpU⟩, (H₀ x).2)).1 = p.1.1.2
          rw [← hpair, H₀.symm_apply_apply]
      · intro xi
        apply Prod.ext
        · apply Subtype.ext; rfl
        · change (H₀ (H₀.symm (⟨f.toMap xi.1.1, xi.1.2⟩, xi.2))).2 = xi.2
          rw [H₀.apply_symm_apply]
      · refine Continuous.prodMk (Continuous.subtype_mk
          ((pullbackProj_continuous f).comp continuous_subtype_val) _) ?_
        letI : TopologicalSpace {x : PullbackCov f // x ∈ (pullbackProj f) ⁻¹' U} := inferInstance
        have h1 : Continuous (fun p : {x : PullbackCov f // x ∈ (pullbackProj f) ⁻¹' U} =>
            (⟨p.1.1.2, by
              have hpU : f.toMap p.1.1.1 ∈ U₀ := p.2
              have h := hpU
              rw [p.1.2] at h
              exact h⟩ : pRP ⁻¹' U₀)) :=
          Continuous.subtype_mk
            (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) _
        exact continuous_snd.comp (H₀.continuous.comp h1)
      · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        have h1 : Continuous (fun xi : U × (pRP ⁻¹' {f.toMap z}) =>
            ((⟨f.toMap xi.1.1, xi.1.2⟩ : U₀), xi.2)) :=
          (Continuous.subtype_mk (f.toMap.continuous.comp (continuous_subtype_val.comp continuous_fst)) _).prodMk
            continuous_snd
        have hs_cont : Continuous (fun xi : U × (pRP ⁻¹' {f.toMap z}) =>
            (H₀.symm (⟨f.toMap xi.1.1, xi.1.2⟩, xi.2)).1) :=
          continuous_subtype_val.comp (H₀.continuous_symm.comp h1)
        exact ((continuous_subtype_val.comp continuous_fst).prodMk hs_cont)
    · intro p; rfl
  exact hF.to_isEvenlyCovered_preimage

private lemma pullback_finite_fiber {Z : Space} (f : Based Z RPInfSpace) (z : Z.carrier) :
    Set.Finite ((pullbackProj f) ⁻¹' {z}) := by
  obtain ⟨p0, hp0⟩ := pullbackProj_surjective f z
  refine (Set.toFinite ({p0, (-1 : ℤˣ) • p0} : Set (PullbackCov f))).subset ?_
  intro p hp
  have hzp : p.1.1 = z := hp
  have hz0 : p0.1.1 = z := hp0
  have hsamebase : pRP p.1.2 = pRP p0.1.2 := by rw [← p.2, ← p0.2, hzp, hz0]
  obtain ⟨u, hu⟩ := Quotient.exact hsamebase
  have hp_eq : p = u • p0 := by
    apply Subtype.ext
    apply Prod.ext
    · exact hzp.trans hz0.symm
    · exact hu.symm
  rcases Int.units_eq_one_or u with rfl | rfl
  · left; simpa using hp_eq
  · right; simpa using hp_eq

private lemma covering_isCompact_preimage_of_finite_fiber {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [T2Space E]
    {q : E → X} (hq : IsCoveringMap q) (hsurj : Function.Surjective q)
    (hfin : ∀ x, Set.Finite (q ⁻¹' {x})) {K : Set X} (hK : IsCompact K) :
    IsCompact (q ⁻¹' K) := by
  classical
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro U hU
  rw [isCompact_iff_ultrafilter_le_nhds] at hK
  have hUmapK : (U.map q : Filter X) ≤ Filter.principal K := by
    rw [Filter.le_principal_iff]
    exact (Ultrafilter.mem_map (m := q) (f := U) (s := K)).mpr (Filter.le_principal_iff.mp hU)
  obtain ⟨x, hxK, hxlim⟩ := hK (U.map q) hUmapK
  let F := q ⁻¹' {x}
  have hFinite : Finite F := (hfin x).to_subtype
  have hNonempty : Nonempty F := ⟨⟨Classical.choose (hsurj x), by
    rw [Set.mem_preimage, Set.mem_singleton_iff]
    exact Classical.choose_spec (hsurj x)⟩⟩
  haveI : Finite F := hFinite
  haveI : Nonempty F := hNonempty
  rcases hq x with ⟨hdisc, U₀, hxU₀, hU₀_open, hpreU₀_open, H, hH⟩
  have hU₀mem : U₀ ∈ (U.map q : Filter X) := hxlim (hU₀_open.mem_nhds hxU₀)
  have hpreU₀ : q ⁻¹' U₀ ∈ (U : Filter E) := by
    have : U₀ ∈ (U.map q : Ultrafilter X) := hU₀mem
    exact Ultrafilter.mem_map.mp this
  let G : E → U₀ × F := fun e =>
    if he : q e ∈ U₀ then H ⟨e, he⟩ else (⟨x, hxU₀⟩, Classical.arbitrary F)
  have hG1 : Tendsto (fun e => (G e).1) (U : Filter E) (𝓝 (⟨x, hxU₀⟩ : U₀)) := by
    rw [tendsto_subtype_rng]
    have hev : (fun e => (G e).1.1) =ᶠ[U] q := by
      filter_upwards [hpreU₀] with e he
      have he' : q e ∈ U₀ := he
      simp [G, he', hH]
    exact (show Tendsto q (U : Filter E) (𝓝 x) from hxlim).congr' hev.symm
  have hFu : ((U.map fun e => (G e).2 : Ultrafilter F) ≤ Filter.principal (Set.univ : Set F)) := by
    rw [Filter.le_principal_iff]
    exact Filter.univ_mem
  obtain ⟨f0, -, hf0lim⟩ := (isCompact_univ : IsCompact (Set.univ : Set F)).ultrafilter_le_nhds
    (U.map fun e => (G e).2) hFu
  have hG2 : Tendsto (fun e => (G e).2) (U : Filter E) (𝓝 f0) := by
    change (U : Filter E).map (fun e => (G e).2) ≤ 𝓝 f0
    simpa using hf0lim
  have hGlim : Tendsto G (U : Filter E) (𝓝 ((⟨x, hxU₀⟩ : U₀), f0)) := by
    rw [nhds_prod_eq, tendsto_prod_iff']
    exact ⟨hG1, hG2⟩
  let e0sub : q ⁻¹' U₀ := H.symm ((⟨x, hxU₀⟩ : U₀), f0)
  let e0 : E := e0sub.1
  have hsymm_tendsto : Tendsto (fun e => (H.symm (G e)).1) (U : Filter E) (𝓝 e0) :=
    (continuous_subtype_val.tendsto e0sub).comp ((H.continuous_symm.tendsto _).comp hGlim)
  have he_eq : (fun e => (H.symm (G e)).1) =ᶠ[U] id := by
    filter_upwards [hpreU₀] with e he
    have he' : q e ∈ U₀ := he
    simp [G, he']
  have hid_tendsto : Tendsto id (U : Filter E) (𝓝 e0) :=
    hsymm_tendsto.congr' he_eq
  refine ⟨e0, ?_, ?_⟩
  · rw [Set.mem_preimage]
    have hq_e0 : q e0 = x := by
      have h1 := hH e0sub
      have h2 : H e0sub = ((⟨x, hxU₀⟩ : U₀), f0) := H.apply_symm_apply _
      rw [h2] at h1
      exact h1.symm
    rw [hq_e0]
    exact hxK
  · have h' : map (id : E → E) (U : Filter E) ≤ 𝓝 e0 := hid_tendsto
    simpa using h'

private lemma pullbackProj_isCompact_preimage {Z : Space} (f : Based Z RPInfSpace)
    {K : Set Z.carrier} (hK : IsCompact K) :
    IsCompact ((pullbackProj f) ⁻¹' K) :=
  covering_isCompact_preimage_of_finite_fiber (pullbackProj_isCoveringMap f)
    (pullbackProj_surjective f) (pullback_finite_fiber f) hK

private lemma SInf.exists_largest_nz (x : SInf) :
    ∃ M : ℕ, x.1 M ≠ 0 ∧ ∀ k > M, x.1 k = 0 := by
  obtain ⟨N, hN⟩ := x.2.1
  let s : Finset ℕ := (Finset.range (N + 1)).filter (fun k => x.1 k ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨k, hk⟩ := x.2.2.2
    have hkne : x.1 k ≠ 0 := by intro h0; simp [h0] at hk
    have hkle : k ≤ N := by
      by_contra hgt
      exact hkne (hN k (Nat.lt_of_not_ge hgt))
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkle), hkne⟩⟩
  refine ⟨s.max' hs, (Finset.mem_filter.mp (s.max'_mem hs)).2, fun k hk => ?_⟩
  by_contra hkne
  have hkle : k ≤ N := by
    by_contra hgt
    exact hkne (hN k (Nat.lt_of_not_ge hgt))
  have hkmem : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkle), hkne⟩
  exact absurd (Finset.le_max' s k hkmem) (not_le.mpr hk)

private lemma SInf.exists_coord_ne_zero (x : SInf) : ∃ k, x.1 k ≠ 0 := by
  obtain ⟨k, hk⟩ := x.2.2.2
  exact ⟨k, by intro h0; simp [h0] at hk⟩

private def supNormSeq (w : ℕ → ℝ) (hw : ∃ N, ∀ k > N, w k = 0) : ℝ :=
  ‖fun k : Fin (Classical.choose hw + 1) => w k.1‖

private lemma supNormSeq_nonneg (w : ℕ → ℝ) (hw : ∃ N, ∀ k > N, w k = 0) :
    0 ≤ supNormSeq w hw := norm_nonneg _

private lemma abs_le_supNormSeq (w : ℕ → ℝ) (hw : ∃ N, ∀ k > N, w k = 0) (k : ℕ) :
    |w k| ≤ supNormSeq w hw := by
  let N := Classical.choose hw
  by_cases hk : k < N + 1
  · simpa [supNormSeq, Real.norm_eq_abs] using
      norm_le_pi_norm (fun j : Fin (N + 1) => w j.1) ⟨k, hk⟩
  · have hkgt : N < k := by omega
    rw [Classical.choose_spec hw k hkgt, abs_zero]
    exact supNormSeq_nonneg w hw

private lemma supNormSeq_eq_norm_fin (w : ℕ → ℝ) (hw : ∃ N, ∀ k > N, w k = 0)
    {M : ℕ} (hM : ∀ k > M, w k = 0) :
    supNormSeq w hw = ‖fun k : Fin (M + 1) => w k.1‖ := by
  apply le_antisymm
  · rw [supNormSeq, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro k
    by_cases hkM : k.1 < M + 1
    · exact norm_le_pi_norm (fun j : Fin (M + 1) => w j.1) ⟨k.1, hkM⟩
    · rw [Real.norm_eq_abs, hM k.1 (by omega), abs_zero]
      exact norm_nonneg _
  · rw [pi_norm_le_iff_of_nonneg (supNormSeq_nonneg w hw)]
    intro k
    simpa [Real.norm_eq_abs] using abs_le_supNormSeq w hw k.1

private lemma supNormSeq_pos (w : ℕ → ℝ) (hw : ∃ N, ∀ k > N, w k = 0) (hnz : ∃ k, w k ≠ 0) :
    0 < supNormSeq w hw := by
  obtain ⟨k, hk⟩ := hnz
  exact lt_of_lt_of_le (abs_pos.mpr hk) (abs_le_supNormSeq w hw k)

private lemma exists_abs_eq_supNormSeq (w : ℕ → ℝ) (hw : ∃ N, ∀ k > N, w k = 0) :
    ∃ k, |w k| = supNormSeq w hw := by
  let N := Classical.choose hw
  obtain ⟨j, hj⟩ := (IsGreatest.pi_norm (fun k : Fin (N + 1) => w k.1)).1
  refine ⟨j.1, ?_⟩
  change |w j.1| = ‖fun k : Fin (N + 1) => w k.1‖
  simpa [Real.norm_eq_abs] using hj

private def normalizeSeq (w : ℕ → ℝ) (hw : ∃ N, ∀ k > N, w k = 0) (hnz : ∃ k, w k ≠ 0) : SInf :=
  ⟨fun k => w k / supNormSeq w hw, by
    have hpos : 0 < supNormSeq w hw := supNormSeq_pos w hw hnz
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨Classical.choose hw, fun k hk => ?_⟩
      change w k / supNormSeq w hw = 0
      rw [Classical.choose_spec hw k hk, zero_div]
    · intro k
      rw [abs_div, abs_of_pos hpos, div_le_one hpos]
      exact abs_le_supNormSeq w hw k
    · obtain ⟨k, hk⟩ := exists_abs_eq_supNormSeq w hw
      exact ⟨k, by rw [abs_div, abs_of_pos hpos, hk, div_self hpos.ne']⟩⟩

private lemma normalizeSeq_smul (u : ℤˣ) (w : ℕ → ℝ) (hw : ∃ N, ∀ k > N, w k = 0)
    (hnz : ∃ k, w k ≠ 0)
    (hwu : ∃ N, ∀ k > N, (u : ℝ) * w k = 0) (hnzu : ∃ k, (u : ℝ) * w k ≠ 0) :
    normalizeSeq (fun k => (u : ℝ) * w k) hwu hnzu = u • normalizeSeq w hw hnz := by
  have hnorm_eq : supNormSeq (fun k => (u : ℝ) * w k) hwu = supNormSeq w hw := by
    let N := Classical.choose hw
    have hM : ∀ k > N, (u : ℝ) * w k = 0 := fun k hk => by
      rw [Classical.choose_spec hw k hk, mul_zero]
    rw [supNormSeq_eq_norm_fin (fun k => (u : ℝ) * w k) hwu hM]
    have heq : (fun k : Fin (N + 1) => (u : ℝ) * w k.1) =
        (u : ℝ) • (fun k : Fin (N + 1) => w k.1) := by ext k; simp
    rw [heq, norm_smul, Real.norm_eq_abs, intUnit_abs, one_mul]
    rfl
  apply SInf.ext
  intro k
  change (u : ℝ) * w k / supNormSeq (fun k => (u : ℝ) * w k) hwu =
    (u : ℝ) * (w k / supNormSeq w hw)
  rw [hnorm_eq, mul_div_assoc]

private def evenVec (x : ℕ → ℝ) (k : ℕ) : ℝ := if k % 2 = 0 then x (k / 2) else 0
private def oddVec (y : ℕ → ℝ) (k : ℕ) : ℝ := if k % 2 = 1 then y (k / 2) else 0
private def odd0Vec (y : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then y 0 else if k = 1 then 0 else oddVec y k

private def rot2 (s : ℝ) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then (1 - s) * v 0 + s * v 1
  else if k = 1 then -s * v 0 + (1 - s) * v 1
  else v k

private lemma rot2_zero (v : ℕ → ℝ) : rot2 0 v = v := by
  ext k
  by_cases h0 : k = 0
  · subst h0; simp [rot2]
  · by_cases h1 : k = 1
    · subst h1; simp [rot2, h0]
    · simp [rot2, h0, h1]

private lemma rot2_one_oddVec (y : ℕ → ℝ) : rot2 1 (oddVec y) = odd0Vec y := by
  ext k
  by_cases h0 : k = 0
  · subst h0; simp [rot2, odd0Vec, oddVec]
  · by_cases h1 : k = 1
    · subst h1; simp [rot2, odd0Vec, oddVec, h0]
    · simp [rot2, odd0Vec, oddVec, h0, h1]

private lemma swindle_w1_nz (x : SInf) (s : I) :
    ∃ k, ((1 - (s : ℝ)) * x.1 k + (s : ℝ) * evenVec x.1 k) ≠ 0 := by
  by_cases hs0 : (s : ℝ) = 0
  · obtain ⟨k, hk⟩ := x.2.2.2
    have hkne : x.1 k ≠ 0 := by intro h0; simp [h0] at hk
    refine ⟨k, ?_⟩
    simpa [hs0] using hkne
  · obtain ⟨M, hM_nz, hM_gt⟩ := SInf.exists_largest_nz x
    by_cases hM0 : M = 0
    · refine ⟨0, ?_⟩
      subst hM0
      simp only [evenVec, Nat.zero_mod, ↓reduceIte, Nat.zero_div]
      have hsum : (1 - (s : ℝ)) * x.1 0 + (s : ℝ) * x.1 0 = x.1 0 := by ring
      rw [hsum]
      exact hM_nz
    · refine ⟨2 * M, ?_⟩
      have hx2M : x.1 (2 * M) = 0 := hM_gt (2 * M) (by omega)
      have heven : evenVec x.1 (2 * M) = x.1 M := by
        simp [evenVec, Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2)]
      rw [hx2M, heven, mul_zero, zero_add]
      exact mul_ne_zero hs0 hM_nz

private lemma swindle_w2_nz (x y : SInf) (s : I) :
    ∃ k, rot2 (s : ℝ) (fun j => (1 - (s : ℝ)) * evenVec x.1 j + (s : ℝ) * oddVec y.1 j) k ≠ 0 := by
  let v : ℕ → ℝ := fun j => (1 - (s : ℝ)) * evenVec x.1 j + (s : ℝ) * oddVec y.1 j
  have hv_nz : ∃ j, v j ≠ 0 := by
    by_cases hs1 : (s : ℝ) = 1
    · obtain ⟨k, hk⟩ := y.2.2.2
      have hkne : y.1 k ≠ 0 := by intro h0; simp [h0] at hk
      refine ⟨2 * k + 1, ?_⟩
      have hev : evenVec x.1 (2 * k + 1) = 0 := by
        simp [evenVec, show (2 * k + 1) % 2 ≠ 0 by omega]
      have hod : oddVec y.1 (2 * k + 1) = y.1 k := by
        simp [oddVec, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
      simp [v, hs1, hev, hod, hkne]
    · obtain ⟨k, hk⟩ := x.2.2.2
      have hkne : x.1 k ≠ 0 := by intro h0; simp [h0] at hk
      refine ⟨2 * k, ?_⟩
      have hev : evenVec x.1 (2 * k) = x.1 k := by
        simp [evenVec, Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2)]
      have hod : oddVec y.1 (2 * k) = 0 := by
        simp [oddVec, Nat.mul_mod_right]
      have hvval : v (2 * k) = (1 - (s : ℝ)) * x.1 k := by
        dsimp only [v]
        rw [hev, hod, mul_zero, add_zero]
      rw [hvval]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hs1)) hkne
  obtain ⟨j, hj⟩ := hv_nz
  by_cases hj2 : 2 ≤ j
  · refine ⟨j, ?_⟩
    dsimp only [rot2]
    rw [if_neg (by omega), if_neg (by omega)]
    exact hj
  · by_contra hrot
    push_neg at hrot
    have h0 := hrot 0
    have h1 := hrot 1
    dsimp only [rot2] at h0 h1
    simp only [↓reduceIte, one_ne_zero] at h0 h1
    have hdet : 0 < (1 - (s : ℝ)) ^ 2 + (s : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((s : ℝ) - 1 / 2)]
    have hv0 : v 0 = 0 := by
      have hcomb : ((1 - (s : ℝ)) ^ 2 + (s : ℝ) ^ 2) * v 0 = 0 := by
        nlinarith [h0, h1]
      exact (mul_eq_zero.mp hcomb).resolve_left hdet.ne'
    have hv1 : v 1 = 0 := by
      have hcomb : ((1 - (s : ℝ)) ^ 2 + (s : ℝ) ^ 2) * v 1 = 0 := by
        nlinarith [h0, h1]
      exact (mul_eq_zero.mp hcomb).resolve_left hdet.ne'
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl
    · exact hj hv0
    · exact hj hv1

private lemma swindle_w3_nz (y : SInf) (s : I) :
    ∃ k, ((1 - (s : ℝ)) * odd0Vec y.1 k + (s : ℝ) * y.1 k) ≠ 0 := by
  by_cases hs1 : (s : ℝ) = 1
  · obtain ⟨k, hk⟩ := y.2.2.2
    have hkne : y.1 k ≠ 0 := by intro h0; simp [h0] at hk
    refine ⟨k, ?_⟩
    simpa [hs1] using hkne
  · obtain ⟨M, hM_nz, hM_gt⟩ := SInf.exists_largest_nz y
    by_cases hM0 : M = 0
    · refine ⟨0, ?_⟩
      subst hM0
      simp only [odd0Vec, ↓reduceIte]
      have hsum : (1 - (s : ℝ)) * y.1 0 + (s : ℝ) * y.1 0 = y.1 0 := by ring
      rw [hsum]
      exact hM_nz
    · refine ⟨2 * M + 1, ?_⟩
      have hy_gt : y.1 (2 * M + 1) = 0 := hM_gt (2 * M + 1) (by omega)
      have hodd : odd0Vec y.1 (2 * M + 1) = y.1 M := by
        dsimp only [odd0Vec]
        rw [if_neg (show 2 * M + 1 ≠ 0 by omega), if_neg (show 2 * M + 1 ≠ 1 by omega)]
        dsimp only [oddVec]
        rw [if_pos (show (2 * M + 1) % 2 = 1 by omega),
          show (2 * M + 1) / 2 = M by omega]
      rw [hy_gt, hodd, mul_zero, add_zero]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hs1)) hM_nz

private def swindleStep1 (s : I) (x : SInf) : SInf :=
  normalizeSeq (fun k => (1 - (s : ℝ)) * x.1 k + (s : ℝ) * evenVec x.1 k)
    ⟨2 * Classical.choose x.2.1 + 1, fun k hk => by
      have hx1 : x.1 k = 0 := Classical.choose_spec x.2.1 k (by omega)
      have hx2 : evenVec x.1 k = 0 := by
        dsimp only [evenVec]
        split_ifs
        · exact Classical.choose_spec x.2.1 (k / 2) (by omega)
        · rfl
      rw [hx1, hx2, mul_zero, mul_zero, add_zero]⟩
    (swindle_w1_nz x s)

private def swindleStep2 (s : I) (x y : SInf) : SInf :=
  normalizeSeq
    (rot2 (s : ℝ) (fun k => (1 - (s : ℝ)) * evenVec x.1 k + (s : ℝ) * oddVec y.1 k))
    ⟨2 * max (Classical.choose x.2.1) (Classical.choose y.2.1) + 2, fun k hk => by
      dsimp only [rot2]
      rw [if_neg (by omega), if_neg (by omega)]
      have hev : evenVec x.1 k = 0 := by
        dsimp only [evenVec]
        split_ifs
        · exact Classical.choose_spec x.2.1 (k / 2) (by omega)
        · rfl
      have hod : oddVec y.1 k = 0 := by
        dsimp only [oddVec]
        split_ifs
        · exact Classical.choose_spec y.2.1 (k / 2) (by omega)
        · rfl
      rw [hev, hod, mul_zero, mul_zero, add_zero]⟩
    (swindle_w2_nz x y s)

private def swindleStep3 (s : I) (y : SInf) : SInf :=
  normalizeSeq (fun k => (1 - (s : ℝ)) * odd0Vec y.1 k + (s : ℝ) * y.1 k)
    ⟨2 * Classical.choose y.2.1 + 2, fun k hk => by
      have hy1 : y.1 k = 0 := Classical.choose_spec y.2.1 k (by omega)
      have hy2 : odd0Vec y.1 k = 0 := by
        dsimp only [odd0Vec, oddVec]
        rw [if_neg (by omega), if_neg (by omega)]
        split_ifs
        · exact Classical.choose_spec y.2.1 (k / 2) (by omega)
        · rfl
      rw [hy1, hy2, mul_zero, mul_zero, add_zero]⟩
    (swindle_w3_nz y s)

private lemma normalizeSeq_congr (w w' : ℕ → ℝ)
    (hw : ∃ N, ∀ k > N, w k = 0) (hnz : ∃ k, w k ≠ 0)
    (hw' : ∃ N, ∀ k > N, w' k = 0) (hnz' : ∃ k, w' k ≠ 0)
    (hww : ∀ k, w k = w' k) :
    normalizeSeq w hw hnz = normalizeSeq w' hw' hnz' := by
  have hsup : supNormSeq w hw = supNormSeq w' hw' := by
    let N := Classical.choose hw'
    have hM : ∀ k > N, w k = 0 := fun k hk => by
      rw [hww k]
      exact Classical.choose_spec hw' k hk
    rw [supNormSeq_eq_norm_fin w hw hM, supNormSeq_eq_norm_fin w' hw' (Classical.choose_spec hw')]
    congr 1
    ext k
    exact hww k.1
  apply SInf.ext
  intro k
  change w k / supNormSeq w hw = w' k / supNormSeq w' hw'
  rw [hsup, hww k]

private lemma normalizeSeq_self (x : SInf) (hx : ∃ N, ∀ k > N, x.1 k = 0)
    (hnz : ∃ k, x.1 k ≠ 0) :
    normalizeSeq x.1 hx hnz = x := by
  obtain ⟨M, hM⟩ := x.2.1
  have hsup1 : supNormSeq x.1 hx = 1 := by
    obtain ⟨k0, hk0⟩ := x.2.2.2
    apply le_antisymm
    · rw [supNormSeq_eq_norm_fin x.1 hx hM, pi_norm_le_iff_of_nonneg zero_le_one]
      intro k
      simpa [Real.norm_eq_abs] using x.2.2.1 k.1
    · calc (1 : ℝ) = |x.1 k0| := hk0.symm
        _ ≤ supNormSeq x.1 hx := abs_le_supNormSeq x.1 hx k0
  apply SInf.ext
  intro k
  change x.1 k / supNormSeq x.1 hx = x.1 k
  rw [hsup1, div_one]

private lemma swindleStep1_zero (x : SInf) : swindleStep1 0 x = x := by
  dsimp only [swindleStep1]
  have hww : ∀ k, (1 - ((0 : I) : ℝ)) * x.1 k + ((0 : I) : ℝ) * evenVec x.1 k = x.1 k := by
    intro k
    simp only [Set.Icc.coe_zero, sub_zero, zero_mul, zero_add, add_zero, one_mul]
  have hw : ∃ N, ∀ k > N,
      (1 - ((0 : I) : ℝ)) * x.1 k + ((0 : I) : ℝ) * evenVec x.1 k = 0 := by
    refine ⟨Classical.choose x.2.1, fun k hk => ?_⟩
    rw [hww k]
    exact Classical.choose_spec x.2.1 k hk
  have h := normalizeSeq_congr
    (fun k => (1 - ((0 : I) : ℝ)) * x.1 k + ((0 : I) : ℝ) * evenVec x.1 k)
    x.1 hw
    (swindle_w1_nz x 0) x.2.1 (SInf.exists_coord_ne_zero x) hww
  rw [h]
  exact normalizeSeq_self x x.2.1 (SInf.exists_coord_ne_zero x)

private lemma swindleStep1_one_eq_step2_zero (x y : SInf) :
    swindleStep1 1 x = swindleStep2 0 x y := by
  dsimp only [swindleStep1, swindleStep2]
  refine normalizeSeq_congr _ _ _ _ _ _ ?_
  intro k
  simp [rot2_zero]

private lemma swindleStep2_one_eq_step3_zero (x y : SInf) :
    swindleStep2 1 x y = swindleStep3 0 y := by
  dsimp only [swindleStep2, swindleStep3]
  refine normalizeSeq_congr _ _ _ _ _ _ ?_
  intro k
  simp [rot2_one_oddVec]

private lemma swindleStep3_one (y : SInf) : swindleStep3 1 y = y := by
  dsimp only [swindleStep3]
  have hww : ∀ k, (1 - ((1 : I) : ℝ)) * odd0Vec y.1 k + ((1 : I) : ℝ) * y.1 k = y.1 k := by
    intro k
    simp only [Set.Icc.coe_one, sub_self, zero_mul, zero_add, add_zero, one_mul]
  have hw : ∃ N, ∀ k > N,
      (1 - ((1 : I) : ℝ)) * odd0Vec y.1 k + ((1 : I) : ℝ) * y.1 k = 0 := by
    refine ⟨Classical.choose y.2.1, fun k hk => ?_⟩
    rw [hww k]
    exact Classical.choose_spec y.2.1 k hk
  have h := normalizeSeq_congr
    (fun k => (1 - ((1 : I) : ℝ)) * odd0Vec y.1 k + ((1 : I) : ℝ) * y.1 k)
    y.1 hw
    (swindle_w3_nz y 1) y.2.1 (SInf.exists_coord_ne_zero y) hww
  rw [h]
  exact normalizeSeq_self y y.2.1 (SInf.exists_coord_ne_zero y)

private lemma swindleStep1_e0 (s : I) : swindleStep1 s e0 = e0 := by
  have heq : ∀ k, (1 - (s : ℝ)) * e0.1 k + (s : ℝ) * evenVec e0.1 k = e0.1 k := by
    intro k
    have he0 : evenVec e0.1 k = e0.1 k := by
      rcases k with _ | k
      · simp [evenVec, e0, SInf.e]
      · dsimp only [evenVec]
        split_ifs with hmod
        · have hkdiv : (k + 1) / 2 ≠ 0 := by omega
          simp [e0, SInf.e, hkdiv]
        · simp [e0, SInf.e]
    rw [he0]; ring
  dsimp only [swindleStep1]
  have hw : ∃ N, ∀ k > N,
      (1 - (s : ℝ)) * e0.1 k + (s : ℝ) * evenVec e0.1 k = 0 := by
    refine ⟨Classical.choose e0.2.1, fun k hk => ?_⟩
    rw [heq k]
    exact Classical.choose_spec e0.2.1 k hk
  have h := normalizeSeq_congr
    (fun k => (1 - (s : ℝ)) * e0.1 k + (s : ℝ) * evenVec e0.1 k)
    e0.1 hw (swindle_w1_nz e0 s) e0.2.1 (SInf.exists_coord_ne_zero e0) heq
  rw [h]
  exact normalizeSeq_self e0 e0.2.1 (SInf.exists_coord_ne_zero e0)

private lemma swindleStep3_e0 (s : I) : swindleStep3 s e0 = e0 := by
  have heq : ∀ k, (1 - (s : ℝ)) * odd0Vec e0.1 k + (s : ℝ) * e0.1 k = e0.1 k := by
    intro k
    have ho : odd0Vec e0.1 k = e0.1 k := by
      rcases k with _ | _ | k
      · simp [odd0Vec, e0, SInf.e]
      · simp [odd0Vec, e0, SInf.e]
      · dsimp only [odd0Vec, oddVec]
        rw [if_neg (by omega), if_neg (by omega)]
        split_ifs
        · have hkdiv : (k + 2) / 2 ≠ 0 := by omega
          simp [e0, SInf.e, hkdiv]
        · simp [e0, SInf.e]
    rw [ho]; ring
  dsimp only [swindleStep3]
  have hw : ∃ N, ∀ k > N,
      (1 - (s : ℝ)) * odd0Vec e0.1 k + (s : ℝ) * e0.1 k = 0 := by
    refine ⟨Classical.choose e0.2.1, fun k hk => ?_⟩
    rw [heq k]
    exact Classical.choose_spec e0.2.1 k hk
  have h := normalizeSeq_congr
    (fun k => (1 - (s : ℝ)) * odd0Vec e0.1 k + (s : ℝ) * e0.1 k)
    e0.1 hw (swindle_w3_nz e0 s) e0.2.1 (SInf.exists_coord_ne_zero e0) heq
  rw [h]
  exact normalizeSeq_self e0 e0.2.1 (SInf.exists_coord_ne_zero e0)

private lemma swindleStep2_e0 (s : I) : swindleStep2 s e0 e0 = e0 := by
  set d := (1 - (s : ℝ)) ^ 2 + (s : ℝ) ^ 2
  have hdpos : 0 < d := by nlinarith [sq_nonneg ((s : ℝ) - 1 / 2)]
  have hv0 : (1 - (s : ℝ)) * evenVec e0.1 0 + (s : ℝ) * oddVec e0.1 0 = 1 - (s : ℝ) := by
    simp [evenVec, oddVec, e0, SInf.e]
  have hv1 : (1 - (s : ℝ)) * evenVec e0.1 1 + (s : ℝ) * oddVec e0.1 1 = (s : ℝ) := by
    simp [evenVec, oddVec, e0, SInf.e]
  have hv_gt : ∀ k, 2 ≤ k →
      (1 - (s : ℝ)) * evenVec e0.1 k + (s : ℝ) * oddVec e0.1 k = 0 := by
    intro k hk
    have hev : evenVec e0.1 k = 0 := by
      dsimp only [evenVec]
      split_ifs with hmod
      · have hkdiv : k / 2 ≠ 0 := by omega
        simp [e0, SInf.e, hkdiv]
      · rfl
    have hod : oddVec e0.1 k = 0 := by
      dsimp only [oddVec]
      split_ifs with hmod
      · have hkdiv : k / 2 ≠ 0 := by omega
        simp [e0, SInf.e, hkdiv]
      · rfl
    rw [hev, hod, mul_zero, mul_zero, add_zero]
  have heq : ∀ k, rot2 (s : ℝ)
      (fun j => (1 - (s : ℝ)) * evenVec e0.1 j + (s : ℝ) * oddVec e0.1 j) k =
      if k = 0 then d else 0 := by
    intro k
    by_cases h0 : k = 0
    · subst h0
      simp only [rot2, ↓reduceIte]
      rw [hv0, hv1]
      dsimp only [d]
      ring
    · by_cases h1 : k = 1
      · subst h1
        simp only [rot2, h0, ↓reduceIte, if_neg one_ne_zero]
        rw [hv0, hv1]
        ring
      · have hk2 : 2 ≤ k := by omega
        simp only [rot2, h0, h1, if_neg h0, if_neg h1]
        rw [hv_gt k hk2]
        simp
  have hM : ∀ k > 0, rot2 (s : ℝ)
      (fun j => (1 - (s : ℝ)) * evenVec e0.1 j + (s : ℝ) * oddVec e0.1 j) k = 0 :=
    fun k hk => by rw [heq k, if_neg (Nat.ne_of_gt hk)]
  have hnorm_d : supNormSeq (rot2 (s : ℝ)
      (fun j => (1 - (s : ℝ)) * evenVec e0.1 j + (s : ℝ) * oddVec e0.1 j)) ⟨0, hM⟩ = d := by
    rw [supNormSeq_eq_norm_fin _ ⟨0, hM⟩ hM]
    have hfin : (fun j : Fin 1 => rot2 (s : ℝ)
        (fun j => (1 - (s : ℝ)) * evenVec e0.1 j + (s : ℝ) * oddVec e0.1 j) j.1) =
        fun _ => d := by
      ext j; fin_cases j; rw [heq 0]; simp
    rw [hfin]
    simp [Real.norm_eq_abs, abs_of_pos hdpos]
  dsimp only [swindleStep2]
  refine SInf.ext fun k => ?_
  change rot2 (s : ℝ) (fun j => (1 - (s : ℝ)) * evenVec e0.1 j + (s : ℝ) * oddVec e0.1 j) k /
      supNormSeq _ _ = e0.1 k
  rw [show supNormSeq (rot2 (s : ℝ)
      (fun j => (1 - (s : ℝ)) * evenVec e0.1 j + (s : ℝ) * oddVec e0.1 j)) _ = d from
        hnorm_d, heq k]
  rcases k with _ | k
  · simp [div_self hdpos.ne', e0, SInf.e]
  · simp [zero_div, e0, SInf.e]

private lemma swindleStep1_smul (s : I) (u : ℤˣ) (x : SInf) :
    swindleStep1 s (u • x) = u • swindleStep1 s x := by
  let w : ℕ → ℝ := fun k => (1 - (s : ℝ)) * x.1 k + (s : ℝ) * evenVec x.1 k
  have hw : ∃ N, ∀ k > N, w k = 0 := by
    refine ⟨2 * Classical.choose x.2.1 + 1, fun k hk => ?_⟩
    have hx1 : x.1 k = 0 := Classical.choose_spec x.2.1 k (by omega)
    have hx2 : evenVec x.1 k = 0 := by
      dsimp only [evenVec]
      split_ifs
      · exact Classical.choose_spec x.2.1 (k / 2) (by omega)
      · rfl
    simp [w, hx1, hx2]
  have hnz : ∃ k, w k ≠ 0 := swindle_w1_nz x s
  have hwu : ∃ N, ∀ k > N, (u : ℝ) * w k = 0 :=
    ⟨Classical.choose hw, fun k hk => by
      rw [Classical.choose_spec hw k hk, mul_zero]⟩
  have hnzu : ∃ k, (u : ℝ) * w k ≠ 0 := by
    obtain ⟨k, hk⟩ := hnz
    exact ⟨k, mul_ne_zero (intUnit_ne_zero u) hk⟩
  have hfun : (fun k => (1 - (s : ℝ)) * (u • x).1 k + (s : ℝ) * evenVec (u • x).1 k) =
      fun k => (u : ℝ) * w k := by
    ext k
    have hev : evenVec (u • x).1 k = (u : ℝ) * evenVec x.1 k := by
      dsimp only [evenVec]; split_ifs <;> simp
    simp only [SInf.smul_apply, hev, w]
    ring
  have hleft : swindleStep1 s (u • x) =
      normalizeSeq (fun k => (u : ℝ) * w k) hwu hnzu := by
    dsimp only [swindleStep1]
    exact normalizeSeq_congr _ _ _ _ _ _ (fun k => congr_fun hfun k)
  have hright : swindleStep1 s x = normalizeSeq w hw hnz := rfl
  rw [hleft, hright]
  exact normalizeSeq_smul u w hw hnz hwu hnzu

private lemma swindleStep2_smul (s : I) (u : ℤˣ) (x y : SInf) :
    swindleStep2 s (u • x) (u • y) = u • swindleStep2 s x y := by
  let w : ℕ → ℝ := rot2 (s : ℝ)
    (fun k => (1 - (s : ℝ)) * evenVec x.1 k + (s : ℝ) * oddVec y.1 k)
  have hw : ∃ N, ∀ k > N, w k = 0 := by
    refine ⟨2 * max (Classical.choose x.2.1) (Classical.choose y.2.1) + 2, fun k hk => ?_⟩
    dsimp only [w, rot2]
    rw [if_neg (by omega), if_neg (by omega)]
    have hev : evenVec x.1 k = 0 := by
      dsimp only [evenVec]
      split_ifs
      · exact Classical.choose_spec x.2.1 (k / 2) (by omega)
      · rfl
    have hod : oddVec y.1 k = 0 := by
      dsimp only [oddVec]
      split_ifs
      · exact Classical.choose_spec y.2.1 (k / 2) (by omega)
      · rfl
    rw [hev, hod, mul_zero, mul_zero, add_zero]
  have hnz : ∃ k, w k ≠ 0 := swindle_w2_nz x y s
  have hwu : ∃ N, ∀ k > N, (u : ℝ) * w k = 0 :=
    ⟨Classical.choose hw, fun k hk => by
      rw [Classical.choose_spec hw k hk, mul_zero]⟩
  have hnzu : ∃ k, (u : ℝ) * w k ≠ 0 := by
    obtain ⟨k, hk⟩ := hnz
    exact ⟨k, mul_ne_zero (intUnit_ne_zero u) hk⟩
  have hfun : rot2 (s : ℝ)
      (fun k => (1 - (s : ℝ)) * evenVec (u • x).1 k + (s : ℝ) * oddVec (u • y).1 k) =
      fun k => (u : ℝ) * w k := by
    ext k
    have hev : ∀ j, evenVec (u • x).1 j = (u : ℝ) * evenVec x.1 j := fun j => by
      dsimp only [evenVec]; split_ifs <;> simp
    have hod : ∀ j, oddVec (u • y).1 j = (u : ℝ) * oddVec y.1 j := fun j => by
      dsimp only [oddVec]; split_ifs <;> simp
    dsimp only [w, rot2]
    split_ifs <;> simp only [hev, hod] <;> ring
  have hleft : swindleStep2 s (u • x) (u • y) =
      normalizeSeq (fun k => (u : ℝ) * w k) hwu hnzu := by
    dsimp only [swindleStep2]
    exact normalizeSeq_congr _ _ _ _ _ _ (fun k => congr_fun hfun k)
  have hright : swindleStep2 s x y = normalizeSeq w hw hnz := rfl
  rw [hleft, hright]
  exact normalizeSeq_smul u w hw hnz hwu hnzu

private lemma swindleStep3_smul (s : I) (u : ℤˣ) (y : SInf) :
    swindleStep3 s (u • y) = u • swindleStep3 s y := by
  let w : ℕ → ℝ := fun k => (1 - (s : ℝ)) * odd0Vec y.1 k + (s : ℝ) * y.1 k
  have hw : ∃ N, ∀ k > N, w k = 0 := by
    refine ⟨2 * Classical.choose y.2.1 + 2, fun k hk => ?_⟩
    have hy1 : y.1 k = 0 := Classical.choose_spec y.2.1 k (by omega)
    have hy2 : odd0Vec y.1 k = 0 := by
      dsimp only [odd0Vec, oddVec]
      rw [if_neg (by omega), if_neg (by omega)]
      split_ifs
      · exact Classical.choose_spec y.2.1 (k / 2) (by omega)
      · rfl
    simp [w, hy1, hy2]
  have hnz : ∃ k, w k ≠ 0 := swindle_w3_nz y s
  have hwu : ∃ N, ∀ k > N, (u : ℝ) * w k = 0 :=
    ⟨Classical.choose hw, fun k hk => by
      rw [Classical.choose_spec hw k hk, mul_zero]⟩
  have hnzu : ∃ k, (u : ℝ) * w k ≠ 0 := by
    obtain ⟨k, hk⟩ := hnz
    exact ⟨k, mul_ne_zero (intUnit_ne_zero u) hk⟩
  have hfun : (fun k => (1 - (s : ℝ)) * odd0Vec (u • y).1 k + (s : ℝ) * (u • y).1 k) =
      fun k => (u : ℝ) * w k := by
    ext k
    have ho : odd0Vec (u • y).1 k = (u : ℝ) * odd0Vec y.1 k := by
      dsimp only [odd0Vec, oddVec]; split_ifs <;> simp
    simp only [SInf.smul_apply, ho, w]
    ring
  have hleft : swindleStep3 s (u • y) =
      normalizeSeq (fun k => (u : ℝ) * w k) hwu hnzu := by
    dsimp only [swindleStep3]
    exact normalizeSeq_congr _ _ _ _ _ _ (fun k => congr_fun hfun k)
  have hright : swindleStep3 s y = normalizeSeq w hw hnz := rfl
  rw [hleft, hright]
  exact normalizeSeq_smul u w hw hnz hwu hnzu

-- Continuity of the swindle steps on bounded spherical pieces.

private lemma normalize_fin_norm {N : ℕ} (v : Fin (N + 1) → ℝ) (hv : ‖v‖ ≠ 0) :
    ‖(fun k => v k / ‖v‖)‖ = 1 := by
  have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
  have hfun : (fun k => v k / ‖v‖) = (‖v‖)⁻¹ • v := by
    ext k
    simp [div_eq_inv_mul]
  rw [hfun, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne']

private lemma continuous_normalize_embedFin {A : Type*} [TopologicalSpace A] {N : ℕ}
    (v : A → Fin (N + 1) → ℝ) (hv : Continuous v) (hne : ∀ a, ‖v a‖ ≠ 0) :
    Continuous (fun a => embedFin N
      ⟨fun k => v a k / ‖v a‖, normalize_fin_norm (v a) (hne a)⟩) := by
  have hcoord : Continuous (fun a : A => fun k : Fin (N + 1) => v a k / ‖v a‖) := by
    refine continuous_pi fun k => ?_
    have h1 : Continuous (fun a : A => v a k) := (continuous_apply k).comp hv
    have h2 : Continuous (fun a : A => ‖v a‖) := hv.norm
    exact h1.div h2 hne
  exact (continuous_embedFin N).comp (Continuous.subtype_mk hcoord _)

private lemma swindleStep1_continuous_on_bound {A : Type*} [TopologicalSpace A]
    (M : ℕ) (f : A → FinSphere M) (hf : Continuous f) :
    Continuous (fun p : I × A => swindleStep1 p.1 (embedFin M (f p.2))) := by
  let N := 2 * M + 1
  have hbound : ∀ (s : I) (a : A) (k : ℕ), k > N →
      (1 - (s : ℝ)) * (embedFin M (f a)).1 k +
        (s : ℝ) * evenVec (embedFin M (f a)).1 k = 0 := by
    intro s a k hk
    have h1 : (embedFin M (f a)).1 k = 0 := by
      dsimp only [embedFin]
      rw [dif_neg (show ¬ k < M + 1 by omega)]
    have h2 : evenVec (embedFin M (f a)).1 k = 0 := by
      dsimp only [evenVec]
      split_ifs
      · dsimp only [embedFin]
        rw [dif_neg (show ¬ k / 2 < M + 1 by omega)]
      · rfl
    rw [h1, h2, mul_zero, mul_zero, add_zero]
  let w : I × A → ℕ → ℝ := fun p k =>
    (1 - (p.1 : ℝ)) * (embedFin M (f p.2)).1 k +
      (p.1 : ℝ) * evenVec (embedFin M (f p.2)).1 k
  let v : I × A → Fin (N + 1) → ℝ := fun p k => w p k.1
  have hw_coord : ∀ j : ℕ, Continuous (fun p : I × A => w p j) := by
    intro j
    have hf_coord : Continuous (fun p : I × A => (embedFin M (f p.2)).1 j) :=
      (SInf.continuous_coord j).comp ((continuous_embedFin M).comp (hf.comp continuous_snd))
    have ht : Continuous (fun p : I × A => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have hev : Continuous (fun p : I × A => evenVec (embedFin M (f p.2)).1 j) := by
      dsimp only [evenVec]
      split_ifs
      · exact (SInf.continuous_coord (j / 2)).comp
          ((continuous_embedFin M).comp (hf.comp continuous_snd))
      · exact continuous_const
    exact ((continuous_const.sub ht).mul hf_coord).add (ht.mul hev)
  have hv_cont : Continuous v := continuous_pi fun k => hw_coord k.1
  have hv_ne : ∀ p : I × A, ‖v p‖ ≠ 0 := by
    intro p
    have hpos := supNormSeq_pos (w p) ⟨N, hbound p.1 p.2⟩ (swindle_w1_nz (embedFin M (f p.2)) p.1)
    rw [supNormSeq_eq_norm_fin (w p) ⟨N, hbound p.1 p.2⟩ (hbound p.1 p.2)] at hpos
    exact hpos.ne'
  have hcont : Continuous (fun p : I × A => embedFin N
      ⟨fun k => v p k / ‖v p‖, normalize_fin_norm (v p) (hv_ne p)⟩) :=
    continuous_normalize_embedFin v hv_cont hv_ne
  have heq : (fun p : I × A => swindleStep1 p.1 (embedFin M (f p.2))) =
      fun p : I × A => embedFin N
        ⟨fun k => v p k / ‖v p‖, normalize_fin_norm (v p) (hv_ne p)⟩ := by
    funext p
    apply SInf.ext
    intro k
    dsimp only [swindleStep1, normalizeSeq, v, w]
    rw [supNormSeq_eq_norm_fin
      (fun k => (1 - (p.1 : ℝ)) * (embedFin M (f p.2)).1 k +
        (p.1 : ℝ) * evenVec (embedFin M (f p.2)).1 k) ⟨N, hbound p.1 p.2⟩
      (hbound p.1 p.2)]
    by_cases hk : k < N + 1
    · have hR : (embedFin N (⟨fun k => v p k / ‖v p‖, normalize_fin_norm (v p) (hv_ne p)⟩ : FinSphere N)).1 k =
          v p ⟨k, hk⟩ / ‖v p‖ := by
        dsimp only [embedFin]; rw [dif_pos hk]
      rw [hR]
    · have hR : (embedFin N (⟨fun k => v p k / ‖v p‖, normalize_fin_norm (v p) (hv_ne p)⟩ : FinSphere N)).1 k = 0 := by
        dsimp only [embedFin]; rw [dif_neg hk]
      rw [hR, hbound p.1 p.2 k (by omega), zero_div]
  rw [heq]
  exact hcont

private lemma swindleStep2_continuous_on_bound {A : Type*} [TopologicalSpace A]
    (M : ℕ) (f g : A → FinSphere M) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p : I × A => swindleStep2 p.1 (embedFin M (f p.2)) (embedFin M (g p.2))) := by
  let N := 2 * M + 2
  have hbound : ∀ p : I × A, ∀ k > N, rot2 (p.1 : ℝ) (fun j =>
      (1 - (p.1 : ℝ)) * evenVec (embedFin M (f p.2)).1 j +
        (p.1 : ℝ) * oddVec (embedFin M (g p.2)).1 j) k = 0 := by
    intro p k hk
    dsimp only [rot2]; rw [if_neg (by omega), if_neg (by omega)]
    have h1 : evenVec (embedFin M (f p.2)).1 k = 0 := by
      dsimp only [evenVec]
      split_ifs
      · dsimp only [embedFin]
        rw [dif_neg (show ¬ k / 2 < M + 1 by omega)]
      · rfl
    have h2 : oddVec (embedFin M (g p.2)).1 k = 0 := by
      dsimp only [oddVec]
      split_ifs
      · dsimp only [embedFin]
        rw [dif_neg (show ¬ k / 2 < M + 1 by omega)]
      · rfl
    rw [h1, h2, mul_zero, mul_zero, add_zero]
  let w : I × A → ℕ → ℝ := fun p k =>
    rot2 (p.1 : ℝ) (fun j => (1 - (p.1 : ℝ)) * evenVec (embedFin M (f p.2)).1 j +
      (p.1 : ℝ) * oddVec (embedFin M (g p.2)).1 j) k
  let v : I × A → Fin (N + 1) → ℝ := fun p k => w p k.1
  have hf_coord : ∀ j : ℕ, Continuous (fun p : I × A => (embedFin M (f p.2)).1 j) := fun j =>
    (SInf.continuous_coord j).comp ((continuous_embedFin M).comp (hf.comp continuous_snd))
  have hg_coord : ∀ j : ℕ, Continuous (fun p : I × A => (embedFin M (g p.2)).1 j) := fun j =>
    (SInf.continuous_coord j).comp ((continuous_embedFin M).comp (hg.comp continuous_snd))
  have hv_inner : ∀ j : ℕ, Continuous (fun p : I × A =>
      (1 - (p.1 : ℝ)) * evenVec (embedFin M (f p.2)).1 j +
        (p.1 : ℝ) * oddVec (embedFin M (g p.2)).1 j) := by
    intro j
    have ht : Continuous (fun p : I × A => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have hev : Continuous (fun p : I × A => evenVec (embedFin M (f p.2)).1 j) := by
      dsimp only [evenVec]
      split_ifs
      · exact hf_coord (j / 2)
      · exact continuous_const
    have hod : Continuous (fun p : I × A => oddVec (embedFin M (g p.2)).1 j) := by
      dsimp only [oddVec]
      split_ifs
      · exact hg_coord (j / 2)
      · exact continuous_const
    exact ((continuous_const.sub ht).mul hev).add (ht.mul hod)
  have hw_coord : ∀ j : ℕ, Continuous (fun p : I × A => w p j) := by
    intro j
    have ht : Continuous (fun p : I × A => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have hc : Continuous (fun p : I × A => 1 - (p.1 : ℝ)) := continuous_const.sub ht
    dsimp only [w, rot2]
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceIte]
      exact (hc.mul (hv_inner 0)).add (ht.mul (hv_inner 1))
    · by_cases hj1 : j = 1
      · simp only [hj1, hj0, ↓reduceIte]
        exact ((ht.neg).mul (hv_inner 0)).add (hc.mul (hv_inner 1))
      · simp only [hj0, hj1, ↓reduceIte]
        exact hv_inner j
  have hv_cont : Continuous v := continuous_pi fun k => hw_coord k.1
  have hv_ne : ∀ p : I × A, ‖v p‖ ≠ 0 := by
    intro p
    have hpos := supNormSeq_pos (w p) ⟨N, hbound p⟩
      (swindle_w2_nz (embedFin M (f p.2)) (embedFin M (g p.2)) p.1)
    rw [supNormSeq_eq_norm_fin (w p) ⟨N, hbound p⟩ (hbound p)] at hpos
    exact hpos.ne'
  have hcont : Continuous (fun p : I × A => embedFin N
      ⟨fun k => v p k / ‖v p‖, normalize_fin_norm (v p) (hv_ne p)⟩) :=
    continuous_normalize_embedFin v hv_cont hv_ne
  have heq : (fun p : I × A => swindleStep2 p.1 (embedFin M (f p.2)) (embedFin M (g p.2))) =
      fun p : I × A => embedFin N
        ⟨fun k => v p k / ‖v p‖, normalize_fin_norm (v p) (hv_ne p)⟩ := by
    funext p
    apply SInf.ext
    intro k
    dsimp only [swindleStep2, normalizeSeq, v, w]
    rw [supNormSeq_eq_norm_fin
      (rot2 (p.1 : ℝ) (fun j => (1 - (p.1 : ℝ)) * evenVec (embedFin M (f p.2)).1 j +
        (p.1 : ℝ) * oddVec (embedFin M (g p.2)).1 j)) ⟨N, hbound p⟩ (hbound p)]
    by_cases hk : k < N + 1
    · have hR : (embedFin N (⟨fun k => v p k / ‖v p‖, normalize_fin_norm (v p) (hv_ne p)⟩ : FinSphere N)).1 k =
          v p ⟨k, hk⟩ / ‖v p‖ := by
        dsimp only [embedFin]; rw [dif_pos hk]
      rw [hR]
    · have hR : (embedFin N (⟨fun k => v p k / ‖v p‖, normalize_fin_norm (v p) (hv_ne p)⟩ : FinSphere N)).1 k = 0 := by
        dsimp only [embedFin]; rw [dif_neg hk]
      rw [hR, hbound p k (by omega), zero_div]
  rw [heq]
  exact hcont

private lemma swindleStep3_continuous_on_bound {A : Type*} [TopologicalSpace A]
    (M : ℕ) (g : A → FinSphere M) (hg : Continuous g) :
    Continuous (fun p : I × A => swindleStep3 p.1 (embedFin M (g p.2))) := by
  let N := 2 * M + 2
  have hbound : ∀ p : I × A, ∀ k > N,
      (1 - (p.1 : ℝ)) * odd0Vec (embedFin M (g p.2)).1 k + (p.1 : ℝ) * (embedFin M (g p.2)).1 k = 0 := by
    intro p k hk
    have h1 : (embedFin M (g p.2)).1 k = 0 := by
      dsimp only [embedFin]; rw [dif_neg (show ¬ k < M + 1 by omega)]
    have h2 : odd0Vec (embedFin M (g p.2)).1 k = 0 := by
      dsimp only [odd0Vec]
      rw [if_neg (by omega), if_neg (by omega)]
      dsimp only [oddVec]
      split_ifs
      · dsimp only [embedFin]
        rw [dif_neg (show ¬ k / 2 < M + 1 by omega)]
      · rfl
    rw [h1, h2, mul_zero, mul_zero, add_zero]
  let w : I × A → ℕ → ℝ := fun p k =>
    (1 - (p.1 : ℝ)) * odd0Vec (embedFin M (g p.2)).1 k + (p.1 : ℝ) * (embedFin M (g p.2)).1 k
  let v : I × A → Fin (N + 1) → ℝ := fun p k => w p k.1
  have hw_coord : ∀ j : ℕ, Continuous (fun p : I × A => w p j) := by
    intro j
    have hg_coord : Continuous (fun p : I × A => (embedFin M (g p.2)).1 j) :=
      (SInf.continuous_coord j).comp ((continuous_embedFin M).comp (hg.comp continuous_snd))
    have ht : Continuous (fun p : I × A => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have ho : Continuous (fun p : I × A => odd0Vec (embedFin M (g p.2)).1 j) := by
      dsimp only [odd0Vec, oddVec]
      split_ifs
      · exact (SInf.continuous_coord 0).comp
          ((continuous_embedFin M).comp (hg.comp continuous_snd))
      · exact continuous_const
      · exact (SInf.continuous_coord (j / 2)).comp
          ((continuous_embedFin M).comp (hg.comp continuous_snd))
      · exact continuous_const
    exact ((continuous_const.sub ht).mul ho).add (ht.mul hg_coord)
  have hv_cont : Continuous v := continuous_pi fun k => hw_coord k.1
  have hv_ne : ∀ p : I × A, ‖v p‖ ≠ 0 := by
    intro p
    have hpos := supNormSeq_pos (w p) ⟨N, hbound p⟩ (swindle_w3_nz (embedFin M (g p.2)) p.1)
    rw [supNormSeq_eq_norm_fin (w p) ⟨N, hbound p⟩ (hbound p)] at hpos
    exact hpos.ne'
  have hcont : Continuous (fun p : I × A => embedFin N
      ⟨fun k => v p k / ‖v p‖, normalize_fin_norm (v p) (hv_ne p)⟩) :=
    continuous_normalize_embedFin v hv_cont hv_ne
  have heq : (fun p : I × A => swindleStep3 p.1 (embedFin M (g p.2))) =
      fun p : I × A => embedFin N
        ⟨fun k => v p k / ‖v p‖, normalize_fin_norm (v p) (hv_ne p)⟩ := by
    funext p
    apply SInf.ext
    intro k
    dsimp only [swindleStep3, normalizeSeq, v, w]
    rw [supNormSeq_eq_norm_fin
      (fun k => (1 - (p.1 : ℝ)) * odd0Vec (embedFin M (g p.2)).1 k +
        (p.1 : ℝ) * (embedFin M (g p.2)).1 k) ⟨N, hbound p⟩ (hbound p)]
    by_cases hk : k < N + 1
    · have hR : (embedFin N (⟨fun k => v p k / ‖v p‖, normalize_fin_norm (v p) (hv_ne p)⟩ : FinSphere N)).1 k =
          v p ⟨k, hk⟩ / ‖v p‖ := by
        dsimp only [embedFin]; rw [dif_pos hk]
      rw [hR]
    · have hR : (embedFin N (⟨fun k => v p k / ‖v p‖, normalize_fin_norm (v p) (hv_ne p)⟩ : FinSphere N)).1 k = 0 := by
        dsimp only [embedFin]; rw [dif_neg hk]
      rw [hR, hbound p k (by omega), zero_div]
  rw [heq]
  exact hcont

private def clip01 (x : ℝ) : I :=
  ⟨min 1 (max 0 x), by
    constructor
    · exact le_min zero_le_one (le_max_left _ _)
    · exact min_le_left _ _⟩

private lemma continuous_clip01 : Continuous clip01 :=
  Continuous.subtype_mk
    (continuous_min.comp (continuous_const.prodMk (continuous_max.comp
      (continuous_const.prodMk continuous_id)))) _

private def revI (t : I) : I :=
  ⟨1 - (t : ℝ), by
    constructor <;> linarith [t.2.1, t.2.2]⟩

private lemma continuous_revI : Continuous revI :=
  Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _

private lemma cw_covering_continuous_prod_I {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] {E : Type} [TopologicalSpace E] {q : E → X}
    (hq : IsCoveringMap q) {Y : Type*} [TopologicalSpace Y] (g : I × E → Y)
    (hg : ∀ n (i : RelCWComplex.cell (Set.univ : Set X) n),
      Continuous (fun p : I × (q ⁻¹' RelCWComplex.closedCell (C := (Set.univ : Set X)) n i) =>
        g (p.1, p.2.1))) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, e₀⟩
  obtain ⟨φ, he₀, hφ_eq⟩ := hq.isLocalHomeomorph e₀
  let h : I × φ.target → Y := fun p => g (p.1, φ.symm p.2.1)
  have hh_cont : Continuous h := by
    refine cw_continuous_prod_I (X := X) (U := φ.target) φ.open_target h fun n i => ?_
    let K_U := (Subtype.val : φ.target → X) ⁻¹'
      RelCWComplex.closedCell (C := (Set.univ : Set X)) n i
    have hs_cont : Continuous (fun p : K_U => φ.symm p.1.1) :=
      φ.continuousOn_symm.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        fun p => p.1.2
    have hs_mem : ∀ p : K_U, φ.symm p.1.1 ∈
        q ⁻¹' RelCWComplex.closedCell (C := (Set.univ : Set X)) n i := fun p => by
      rw [Set.mem_preimage, hφ_eq]
      change φ (φ.symm p.1.1) ∈ RelCWComplex.closedCell (C := (Set.univ : Set X)) n i
      rw [φ.right_inv p.1.2]
      exact p.2
    let lift : K_U → q ⁻¹' RelCWComplex.closedCell (C := (Set.univ : Set X)) n i :=
      fun p => ⟨φ.symm p.1.1, hs_mem p⟩
    have hlift_cont : Continuous lift := Continuous.subtype_mk hs_cont _
    exact (hg n i).comp (continuous_fst.prodMk (hlift_cont.comp continuous_snd))
  let ψ : I × φ.source → I × φ.target :=
    fun p => (p.1, ⟨φ p.2.1, φ.map_source p.2.2⟩)
  have hψ_cont : Continuous ψ := by
    refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
    exact φ.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_snd)
      fun p => p.2.2
  have hg_src : Continuous (fun p : I × φ.source => g (p.1, p.2.1)) := by
    have hcomp := hh_cont.comp hψ_cont
    have heq : (fun p : I × φ.source => g (p.1, p.2.1)) = h ∘ ψ := by
      ext p
      simp only [Function.comp_apply, h, ψ]
      congr 2
      exact (φ.left_inv p.2.2).symm
    rw [heq]
    exact hcomp
  let S : Set (I × E) := Set.univ ×ˢ φ.source
  have hS_open : IsOpen S := isOpen_univ.prod φ.open_source
  have hcont_S : Continuous (fun p : S => g p.1) := by
    let toProd : S → I × φ.source := fun p => (p.1.1, ⟨p.1.2, p.2.2⟩)
    have hto : Continuous toProd :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)
    have heq : (fun p : S => g p.1) = (fun q : I × φ.source => g (q.1, q.2.1)) ∘ toProd := rfl
    rw [heq]
    exact hg_src.comp hto
  have hg_on : ContinuousOn g S := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hcont_S
  exact hg_on.continuousAt (hS_open.mem_nhds ⟨trivial, he₀⟩)

private def swindleFamily (t : I) (x y : SInf) : SInf :=
  if (t : ℝ) ≤ 1 / 3 then
    swindleStep1 (clip01 (3 * (t : ℝ))) x
  else if (t : ℝ) ≤ 2 / 3 then
    swindleStep2 (clip01 (3 * (t : ℝ) - 1)) x y
  else
    swindleStep3 (clip01 (3 * (t : ℝ) - 2)) y

private lemma swindleFamily_zero (x y : SInf) : swindleFamily 0 x y = x := by
  dsimp only [swindleFamily]
  have hle : ((0 : I) : ℝ) ≤ 1 / 3 := by norm_num
  rw [if_pos hle]
  have hc : clip01 (3 * ((0 : I) : ℝ)) = (0 : I) := by
    apply Subtype.ext
    norm_num [clip01]
  rw [hc, swindleStep1_zero]

private lemma swindleFamily_one (x y : SInf) : swindleFamily 1 x y = y := by
  dsimp only [swindleFamily]
  have h1 : ¬(((1 : I) : ℝ) ≤ 1 / 3) := by norm_num
  have h2 : ¬(((1 : I) : ℝ) ≤ 2 / 3) := by norm_num
  rw [if_neg h1, if_neg h2]
  have hc : clip01 (3 * ((1 : I) : ℝ) - 2) = (1 : I) := by
    apply Subtype.ext
    norm_num [clip01]
  rw [hc, swindleStep3_one]

private lemma swindleFamily_smul (t : I) (u : ℤˣ) (x y : SInf) :
    swindleFamily t (u • x) (u • y) = u • swindleFamily t x y := by
  dsimp only [swindleFamily]
  split_ifs with h1 h2
  · rw [swindleStep1_smul]
  · rw [swindleStep2_smul]
  · rw [swindleStep3_smul]

private lemma pullback_eq_smul_of_proj {Z : Space} {f : Based Z RPInfSpace}
    {p q : PullbackCov f} (h : pullbackProj f p = pullbackProj f q) :
    ∃ u : ℤˣ, p = u • q := by
  have hbase : pRP p.1.2 = pRP q.1.2 := by
    rw [← p.2, ← q.2]
    exact congrArg f.toMap h
  obtain ⟨u, hu⟩ := Quotient.exact hbase
  refine ⟨u, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · exact h
  · exact hu.symm

private lemma swindleFamily_e0 (t : I) : swindleFamily t e0 e0 = e0 := by
  dsimp only [swindleFamily]
  split_ifs with h1 h2
  · exact swindleStep1_e0 _
  · exact swindleStep2_e0 _
  · exact swindleStep3_e0 _

private lemma lift_endpoint_ratio (Z : Space) (f : Based Z RPInfSpace) {z : Z.carrier}
    (δ₁ δ₂ : Path Z.pt z) (ε : ℤˣ)
    (hε : psi Z f (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (δ₁.trans δ₂.symm))) = ε) :
    (pRPCov.liftPath ((toRP f).comp δ₁.toContinuousMap) e0 (psi_path_start Z f δ₁)) 1 =
      ε • (pRPCov.liftPath ((toRP f).comp δ₂.toContinuousMap) e0
        (psi_path_start Z f δ₂)) 1 := by
  let ω : Path Z.pt Z.pt := δ₁.trans δ₂.symm
  have hε' : psi Z f (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ω)) = ε := hε
  have hrel : δ₁.Homotopic (ω.trans δ₂) := by
    dsimp only [ω]
    have h1 : ((δ₁.trans δ₂.symm).trans δ₂).Homotopic (δ₁.trans (δ₂.symm.trans δ₂)) :=
      Path.Homotopic.trans_assoc δ₁ δ₂.symm δ₂
    have h2 : (δ₁.trans (δ₂.symm.trans δ₂)).Homotopic (δ₁.trans (Path.refl z)) :=
      Path.Homotopic.hcomp (Path.Homotopic.refl δ₁) (Path.Homotopic.symm_trans δ₂)
    have h3 : (δ₁.trans (Path.refl z)).Homotopic δ₁ := Path.Homotopic.trans_refl δ₁
    exact ((h1.trans h2).trans h3).symm
  let δ1f : C(I, RPInf) := (toRP f).comp δ₁.toContinuousMap
  let transC : C(I, RPInf) := (toRP f).comp (ω.trans δ₂).toContinuousMap
  have hhom : δ1f.HomotopicRel transC {0, 1} := by
    rcases hrel with ⟨F⟩
    exact ⟨F.compContinuousMap (toRP f)⟩
  have hend1 : (pRPCov.liftPath δ1f e0 (psi_path_start Z f δ₁)) 1 =
      (pRPCov.liftPath transC e0 (psi_path_start Z f (ω.trans δ₂))) 1 :=
    pRPCov.liftPath_apply_one_eq_of_homotopicRel hhom e0 _ _
  let ωf : Path ((toRP f) Z.pt) ((toRP f) Z.pt) := ω.map (toRP f).continuous
  let δ2fP : Path ((toRP f) Z.pt) ((toRP f) z) := δ₂.map (toRP f).continuous
  have hωfC : ωf.toContinuousMap = ((toRP f).comp ω.toContinuousMap) := by
    ext t; rfl
  have hδ2fC : δ2fP.toContinuousMap = ((toRP f).comp δ₂.toContinuousMap) := by
    ext t; rfl
  have hωδ := Path.map_trans ω δ₂ (toRP f).continuous
  have htransC : (ωf.trans δ2fP).toContinuousMap =
      ((toRP f).comp (ω.trans δ₂).toContinuousMap) := by
    rw [show ωf.trans δ2fP = (ω.trans δ₂).map (toRP f).continuous by
      simpa only [ωf, δ2fP] using hωδ.symm]
    ext t; rfl
  have hωstart0 : ((toRP f).comp ω.toContinuousMap) 0 = pRP e0 := psi_path_start Z f ω
  have hωstart : ωf.toContinuousMap 0 = pRP e0 := by
    rw [hωfC]; exact hωstart0
  have hωbase : (toRP f) Z.pt = pRP e0 := by
    rw [toRP_apply]
    simpa [RPInfSpace] using f.fixed
  have htrans := pRPCov.liftPath_trans (p := pRP) (e := e0) (γ := ωf) (γ' := δ2fP)
    hωbase
  have htrans1 := congrArg (fun f : C(I, SInf) => f 1) htrans
  let yω : SInf := pRPCov.liftPath ωf.toContinuousMap e0 hωstart 1
  have hyω_lift : pRP yω = (toRP f) Z.pt := by
    have h := congr_fun (pRPCov.liftPath_lifts ωf.toContinuousMap e0 hωstart) 1
    -- h : pRP (...) = ωf.toContinuousMap 1
    have hωt : ωf.toContinuousMap 1 = (toRP f) Z.pt := by
      change (toRP f) (ω 1) = (toRP f) Z.pt
      rw [ω.target]
    exact h.trans hωt
  have hδ2start0 : δ2fP.toContinuousMap 0 = pRP e0 := by
    change (toRP f) (δ₂ 0) = pRP e0
    rw [δ₂.source]
    rw [toRP_apply]
    simpa [RPInfSpace] using f.fixed
  have hδ2start_y : δ2fP.toContinuousMap 0 = pRP yω := by
    have h0 : δ2fP.toContinuousMap 0 = (toRP f) Z.pt := by
      change (toRP f) (δ₂ 0) = (toRP f) Z.pt
      rw [δ₂.source]
    rw [h0, ← hyω_lift]
  have hstart_trans : (ωf.trans δ2fP).toContinuousMap 0 = pRP e0 := by
    have h0 : (ωf.trans δ2fP).toContinuousMap 0 = ωf.toContinuousMap 0 := by
      change (ωf.trans δ2fP) 0 = ωf 0
      rw [Path.trans_apply]
      simp
    rw [h0]; exact hωstart
  have htrans_end : (pRPCov.liftPath (ωf.trans δ2fP).toContinuousMap e0 hstart_trans) 1 =
      (pRPCov.liftPath δ2fP.toContinuousMap yω hδ2start_y) 1 := by
    have h' := htrans1
    have h1 : ¬(((1 : I) : ℝ) ≤ 1 / 2) := by norm_num
    have hpt : (⟨2 * ((1 : I) : ℝ) - 1, by constructor <;> norm_num⟩ : I) = (1 : I) := by
      ext
      norm_num
    simp only [Path.trans_apply, Path.coe_toContinuousMap, ContinuousMap.coe_mk,
      h1, ↓reduceDIte, hpt] at h'
    change (pRPCov.liftPath (↑(ωf.trans δ2fP)) e0 hstart_trans) 1 =
      (pRPCov.liftPath (↑δ2fP) yω hδ2start_y) 1
    exact h'
  have hloop : yω = ε • e0 := by
    have h1 := psi_loop_smul Z f ω
    rw [hε'] at h1
    have h2 : (pRPCov.liftPath ((toRP f).comp ω.toContinuousMap) e0 hωstart0) 1 =
        yω := by
      dsimp only [yω]
      have hpath := liftPath_pointwise_congr (γ := (toRP f).comp ω.toContinuousMap)
        (γ' := ωf.toContinuousMap) (fun t => by rw [hωfC]) e0 hωstart0 hωstart
      exact congrArg (fun g : C(I, SInf) => g 1) hpath
    exact h2.symm.trans h1.symm
  have hδ2start_eps : δ2fP.toContinuousMap 0 = pRP (ε • e0) := by
    rw [show pRP (ε • e0) = pRP e0 from Quotient.sound ⟨ε, rfl⟩]
    exact hδ2start0
  have hscale := SInf.monodromy_smul δ2fP.toContinuousMap e0 hδ2start0 ε
  have hscale1 : (pRPCov.liftPath δ2fP.toContinuousMap yω hδ2start_y) 1 =
      ε • (pRPCov.liftPath δ2fP.toContinuousMap e0 hδ2start0) 1 := by
    have hpath := congrArg (fun g : C(I, SInf) => g 1)
      (liftPath_start_congr (γ := δ2fP.toContinuousMap) hloop hδ2start_y hδ2start_eps)
    have hscale_e := congrArg (fun g : C(I, SInf) => g 1) hscale
    change (pRPCov.liftPath δ2fP.toContinuousMap yω hδ2start_y) 1 = _
    rw [hpath]
    simpa using hscale_e
  have hfinal : (pRPCov.liftPath δ2fP.toContinuousMap e0 hδ2start0) 1 =
      (pRPCov.liftPath ((toRP f).comp δ₂.toContinuousMap) e0
        (psi_path_start Z f δ₂)) 1 := by
    have hpath := liftPath_pointwise_congr (γ := δ2fP.toContinuousMap)
      (γ' := (toRP f).comp δ₂.toContinuousMap) (fun t => by rw [hδ2fC])
      e0 hδ2start0 (psi_path_start Z f δ₂)
    exact congrArg (fun g : C(I, SInf) => g 1) hpath
  calc
    (pRPCov.liftPath ((toRP f).comp δ₁.toContinuousMap) e0 (psi_path_start Z f δ₁)) 1
        = (pRPCov.liftPath transC e0 (psi_path_start Z f (ω.trans δ₂))) 1 := hend1
    _ = (pRPCov.liftPath (ωf.trans δ2fP).toContinuousMap e0 hstart_trans) 1 := by
          have hpath := liftPath_pointwise_congr (γ := transC)
            (γ' := (ωf.trans δ2fP).toContinuousMap)
            (fun t => by rw [htransC]) e0 (psi_path_start Z f (ω.trans δ₂)) hstart_trans
          exact congrArg (fun g : C(I, SInf) => g 1) hpath
    _ = (pRPCov.liftPath δ2fP.toContinuousMap yω hδ2start_y) 1 := htrans_end
    _ = ε • (pRPCov.liftPath δ2fP.toContinuousMap e0 hδ2start0) 1 := hscale1
    _ = ε • (pRPCov.liftPath ((toRP f).comp δ₂.toContinuousMap) e0
          (psi_path_start Z f δ₂)) 1 := by rw [hfinal]

lemma psi_injective (Z : Space) (f g : Based Z RPInfSpace) (h : psi Z f = psi Z g) :
    same f g := by
  haveI : PathConnectedSpace Z.carrier := cw_pathConnected
  haveI : LocallyPathConnectedSpace Z.carrier := cw_locallyPathConnected
  let q_f := pullbackProj f
  have hq_cov : IsCoveringMap q_f := pullbackProj_isCoveringMap f
  have hq_surj : Function.Surjective q_f := pullbackProj_surjective f
  let fxEndpoint : ∀ (z : Z.carrier) (δ : Path Z.pt z), SInf := fun z δ =>
    (pRPCov.liftPath ((toRP f).comp δ.toContinuousMap) e0 (psi_path_start Z f δ)) 1
  let gyEndpoint : ∀ (z : Z.carrier) (δ : Path Z.pt z), SInf := fun z δ =>
    (pRPCov.liftPath ((toRP g).comp δ.toContinuousMap) e0 (psi_path_start Z g δ)) 1
  have hfx_pRP : ∀ (z : Z.carrier) (δ : Path Z.pt z), pRP (fxEndpoint z δ) = f.toMap z := by
    intro z δ
    have hlift := congr_fun (pRPCov.liftPath_lifts ((toRP f).comp δ.toContinuousMap) e0
      (psi_path_start Z f δ)) 1
    have ht : ((toRP f).comp δ.toContinuousMap) 1 = f.toMap z := by
      change (toRP f) (δ 1) = f.toMap z
      rw [δ.target, toRP_apply]
    exact hlift.trans ht
  have hgy_pRP : ∀ (z : Z.carrier) (δ : Path Z.pt z), pRP (gyEndpoint z δ) = g.toMap z := by
    intro z δ
    have hlift := congr_fun (pRPCov.liftPath_lifts ((toRP g).comp δ.toContinuousMap) e0
      (psi_path_start Z g δ)) 1
    have ht : ((toRP g).comp δ.toContinuousMap) 1 = g.toMap z := by
      change (toRP g) (δ 1) = g.toMap z
      rw [δ.target, toRP_apply]
    exact hlift.trans ht
  let ratio : ∀ (p : PullbackCov f), Path Z.pt p.1.1 → ℤˣ :=
    fun p δ => Classical.choose (Quotient.exact ((hfx_pRP p.1.1 δ).trans p.2))
  have ratio_spec : ∀ (p : PullbackCov f) (δ : Path Z.pt p.1.1),
      ratio p δ • p.1.2 = fxEndpoint p.1.1 δ := by
    intro p δ
    dsimp only [ratio]
    exact Classical.choose_spec (Quotient.exact ((hfx_pRP p.1.1 δ).trans p.2))
  let gtildeAtPath : ∀ (p : PullbackCov f), Path Z.pt p.1.1 → SInf :=
    fun p δ => ratio p δ • gyEndpoint p.1.1 δ
  have hgtilde_indep : ∀ (p : PullbackCov f) (δ₁ δ₂ : Path Z.pt p.1.1),
      gtildeAtPath p δ₁ = gtildeAtPath p δ₂ := by
    intro p δ₁ δ₂
    let ω : Path Z.pt Z.pt := δ₁.trans δ₂.symm
    let α : Pi1 Z := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ω)
    let ε : ℤˣ := psi Z f α
    have hεf : psi Z f (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (δ₁.trans δ₂.symm))) = ε := rfl
    have hεg : psi Z g (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (δ₁.trans δ₂.symm))) = ε := by
      have hconj := congrArg (fun φ : Pi1 Z →* ℤˣ =>
        φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (δ₁.trans δ₂.symm)))) h.symm
      simpa only [ε, α, ω] using hconj
    have hfx : fxEndpoint p.1.1 δ₁ = ε • fxEndpoint p.1.1 δ₂ :=
      lift_endpoint_ratio Z f δ₁ δ₂ ε hεf
    have hgy : gyEndpoint p.1.1 δ₁ = ε • gyEndpoint p.1.1 δ₂ :=
      lift_endpoint_ratio Z g δ₁ δ₂ ε hεg
    have hratio_eq : ratio p δ₁ = ε * ratio p δ₂ := by
      apply SInf.smul_injOn_unit p.1.2
      calc ratio p δ₁ • p.1.2 = fxEndpoint p.1.1 δ₁ := ratio_spec p δ₁
        _ = ε • fxEndpoint p.1.1 δ₂ := hfx
        _ = ε • (ratio p δ₂ • p.1.2) := by rw [ratio_spec p δ₂]
        _ = (ε * ratio p δ₂) • p.1.2 := (mul_smul ε (ratio p δ₂) p.1.2).symm
    dsimp only [gtildeAtPath]
    calc ratio p δ₁ • gyEndpoint p.1.1 δ₁
        = (ε * ratio p δ₂) • (ε • gyEndpoint p.1.1 δ₂) := by rw [hratio_eq, hgy]
      _ = ratio p δ₂ • gyEndpoint p.1.1 δ₂ := by
          rw [mul_comm ε (ratio p δ₂), mul_smul]
          have hε2 : ε • (ε • gyEndpoint p.1.1 δ₂) = gyEndpoint p.1.1 δ₂ := by
            rw [← mul_smul, unit_mul_self, one_smul]
          rw [hε2]
  let δ₀ : ∀ z : Z.carrier, Path Z.pt z := fun z => PathConnectedSpace.somePath Z.pt z
  let gtilde : PullbackCov f → SInf := fun p => gtildeAtPath p (δ₀ p.1.1)
  have hgtilde_lifts : ∀ p : PullbackCov f, pRP (gtilde p) = g.toMap p.1.1 := by
    intro p
    dsimp only [gtilde, gtildeAtPath]
    rw [show pRP (ratio p (δ₀ p.1.1) • gyEndpoint p.1.1 (δ₀ p.1.1)) =
      pRP (gyEndpoint p.1.1 (δ₀ p.1.1)) from
      Quotient.sound ⟨ratio p (δ₀ p.1.1), rfl⟩]
    exact hgy_pRP p.1.1 (δ₀ p.1.1)
  have hgtilde_smul : ∀ (u : ℤˣ) (p : PullbackCov f),
      gtilde (u • p) = u • gtilde p := by
    intro u p
    let z := p.1.1
    let δ : Path Z.pt z := δ₀ z
    have hfx_same : fxEndpoint ((u • p).1.1) δ = fxEndpoint z δ := rfl
    have hratio' : ratio (u • p) δ = ratio p δ * u := by
      have hmul : ratio (u • p) δ * u = ratio p δ := by
        apply SInf.smul_injOn_unit p.1.2
        calc (ratio (u • p) δ * u) • p.1.2
            = ratio (u • p) δ • (u • p.1.2) := by rw [mul_smul]
          _ = ratio (u • p) δ • (u • p).1.2 := rfl
          _ = fxEndpoint ((u • p).1.1) δ := ratio_spec (u • p) δ
          _ = fxEndpoint z δ := hfx_same
          _ = ratio p δ • p.1.2 := (ratio_spec p δ).symm
      have := congrArg (fun x : ℤˣ => x * u) hmul
      simpa [mul_assoc, unit_mul_self, mul_one] using this
    calc gtilde (u • p)
        = ratio (u • p) δ • gyEndpoint z δ := by
            dsimp only [gtilde, gtildeAtPath, δ]
            rfl
      _ = (ratio p δ * u) • gyEndpoint z δ := by rw [hratio']
      _ = u • (ratio p δ • gyEndpoint z δ) := by
            rw [mul_comm (ratio p δ) u, mul_smul]
      _ = u • gtilde p := by
            dsimp only [gtilde, gtildeAtPath, δ]
  have hgtilde_cont : Continuous gtilde := by
    rw [continuous_iff_continuousAt]
    intro p
    obtain ⟨φ, hpφ, hφ_eq⟩ := hq_cov.isLocalHomeomorph p
    let z0 : Z.carrier := p.1.1
    have hφp : φ p = z0 := (congr_fun hφ_eq p).symm
    have hpull : pullbackProj f = φ := hφ_eq
    have hz0t : z0 ∈ φ.target := hφp ▸ φ.map_source hpφ
    obtain ⟨U, hU_open, hz0U, hU_sub, H, hH0, hH1⟩ :=
      cw_locally_contractible z0 φ.open_target hz0t
    have hU_contr : ContractibleSpace U := by
      rw [contractible_iff_id_nullhomotopic U]
      refine ⟨⟨z0, hz0U⟩, ⟨⟨H, ?_, ?_⟩⟩⟩
      · intro u
        exact hH0 u
      · intro u
        exact hH1 u
    haveI : SimplyConnectedSpace U := SimplyConnectedSpace.ofContractible U
    haveI : LocallyPathConnectedSpace U := hU_open.locallyPathConnectedSpace
    let z0sub : U := ⟨z0, hz0U⟩
    let q0 : U → PullbackCov f := fun z => φ.symm z.1
    have hq0_proj : ∀ z : U, pullbackProj f (q0 z) = z.1 := by
      intro z
      have h1 : pullbackProj f (q0 z) = φ (q0 z) := congr_fun hpull (q0 z)
      have h2 : φ (q0 z) = z.1 := by
        dsimp only [q0]
        exact φ.right_inv (hU_sub z.2)
      exact h1.trans h2
    have hq0_cont : Continuous q0 := by
      refine φ.continuousOn_symm.comp_continuous continuous_subtype_val ?_
      intro z
      exact hU_sub z.2
    have hq0_z0 : q0 z0sub = p := by
      dsimp only [q0, z0sub]
      change φ.symm z0 = p
      rw [← hφp]
      exact φ.left_inv hpφ
    let qOf : U → PullbackCov f := fun z =>
      ⟨(z.1, (q0 z).1.2), by
        have hq0z := (q0 z).2
        change f.toMap (pullbackProj f (q0 z)) = pRP (q0 z).1.2 at hq0z
        rw [hq0_proj z] at hq0z
        exact hq0z⟩
    have hqOf_eq : ∀ z : U, qOf z = q0 z := by
      intro z
      apply Subtype.ext
      apply Prod.ext
      · exact (hq0_proj z).symm
      · rfl
    have hqOf_cont : Continuous qOf :=
      hq0_cont.congr (fun z => (hqOf_eq z).symm)
    have hqOf_proj : ∀ z : U, pullbackProj f (qOf z) = z.1 := fun z => rfl
    have hqOf_z0 : qOf z0sub = p := by
      rw [hqOf_eq]
      exact hq0_z0
    let Xfun : U → SInf := fun z => (qOf z).1.2
    have hX_cont : Continuous Xfun :=
      continuous_snd.comp (continuous_subtype_val.comp hqOf_cont)
    have hX_lifts : ∀ z : U, pRP (Xfun z) = f.toMap z.1 := by
      intro z
      have hprop := (qOf z).2
      dsimp only [qOf, Xfun] at hprop
      exact hprop.symm
    have hX0 : Xfun z0sub = p.1.2 := by
      dsimp only [Xfun]
      rw [hqOf_z0]
    let gU : C(U, RPInf) := ⟨fun z => (toRP g) z.1, (toRP g).continuous.comp continuous_subtype_val⟩
    have hy0_lift : pRP (gtilde p) = gU z0sub := by
      change pRP (gtilde p) = (toRP g) z0
      rw [toRP_apply]
      exact hgtilde_lifts p
    obtain ⟨Ylift, hYprop, -⟩ := pRPCov.existsUnique_continuousMap_lifts gU z0sub (gtilde p)
      hy0_lift
    have hY0 : Ylift z0sub = gtilde p := hYprop.1
    have hYlifts : ∀ z : U, pRP (Ylift z) = g.toMap z.1 := by
      intro z
      have hcomp := congr_fun hYprop.2 z
      change pRP (Ylift z) = (toRP g) z.1 at hcomp
      rw [toRP_apply] at hcomp
      exact hcomp
    let pathU : ∀ z : U, Path z0sub z := fun z =>
      { toFun := fun t => H (revI t, z)
        continuous_toFun := H.continuous.comp (continuous_revI.prodMk continuous_const)
        source' := by
          apply Subtype.ext
          have h0 : revI 0 = (1 : I) := by ext; norm_num [revI]
          rw [h0, hH1 z]
        target' := by
          apply Subtype.ext
          have h1 : revI 1 = (0 : I) := by ext; norm_num [revI]
          rw [h1, hH0 z] }
    let pathZ : ∀ z : U, Path z0 z.1 := fun z =>
      { toFun := fun t => (pathU z t).1
        continuous_toFun := continuous_subtype_val.comp (pathU z).continuous
        source' := by
          simp [pathU, z0sub]
        target' := by
          simp [pathU] }
    have hf_pathZ0 : ∀ z : U, ((toRP f).comp (pathZ z).toContinuousMap) 0 = f.toMap z0 := by
      intro z
      change (toRP f) ((pathZ z) 0) = f.toMap z0
      rw [(pathZ z).source, toRP_apply]
    have hg_pathZ0 : ∀ z : U, ((toRP g).comp (pathZ z).toContinuousMap) 0 = g.toMap z0 := by
      intro z
      change (toRP g) ((pathZ z) 0) = g.toMap z0
      rw [(pathZ z).source, toRP_apply]
    have hlocal_eq : ∀ z : U, gtilde (qOf z) = Ylift z := by
      intro z
      let δp : Path Z.pt z0 := δ₀ z0
      let r_p : ℤˣ := ratio p δp
      have hfx0 : fxEndpoint z0 δp = r_p • p.1.2 := (ratio_spec p δp).symm
      have hgy0 : gyEndpoint z0 δp = r_p • gtilde p := by
        have hy : gtilde p = gtildeAtPath p δp := by
          dsimp only [gtilde, δp]
        dsimp only [gtildeAtPath] at hy
        calc gyEndpoint z0 δp
            = r_p • (r_p • gyEndpoint z0 δp) := by
                rw [← mul_smul, unit_mul_self, one_smul]
          _ = r_p • gtilde p := by rw [← hy]
      let fullPath : Path Z.pt z.1 := δp.trans (pathZ z)
      have hgt_at : gtilde (qOf z) = gtildeAtPath (qOf z) fullPath := by
        dsimp only [gtilde]
        exact hgtilde_indep (qOf z) (δ₀ (qOf z).1.1) fullPath
      -- comput fxEndpoint along fullPath
      have hstart_f_full : ((toRP f).comp fullPath.toContinuousMap) 0 = pRP e0 :=
        psi_path_start Z f fullPath
      have hstart_f_a : ((toRP f).comp δp.toContinuousMap) 0 = pRP e0 :=
        psi_path_start Z f δp
      have hstart_f_b : ((toRP f).comp (pathZ z).toContinuousMap) 0 =
          pRP (fxEndpoint z0 δp) := by
        rw [hf_pathZ0 z]
        exact (hfx_pRP z0 δp).symm
      have hfx_full : fxEndpoint z.1 fullPath =
          (pRPCov.liftPath ((toRP f).comp (pathZ z).toContinuousMap)
            (fxEndpoint z0 δp) (by
              rw [hf_pathZ0 z]
              exact (hfx_pRP z0 δp).symm)) 1 := by
        have hconcat := liftPath_concat_endpoint (toRP f) δp (pathZ z) e0
          hstart_f_full hstart_f_a hstart_f_b
        dsimp only [fxEndpoint]
        exact hconcat
      -- lift f along pathZ starting from fxEndpoint z0 δp = r_p * p.1.2
      let Sf : I → SInf := fun t => r_p • Xfun (pathU z t)
      have hSf_cont : Continuous Sf :=
        (continuous_const_smul r_p).comp (hX_cont.comp (pathU z).continuous)
      have hSf_lift : ∀ t : I, pRP (Sf t) = (toRP f) ((pathZ z) t) := by
        intro t
        dsimp only [Sf, pathZ]
        rw [show pRP (r_p • Xfun (pathU z t)) = pRP (Xfun (pathU z t)) from
          Quotient.sound ⟨r_p, rfl⟩]
        exact hX_lifts (pathU z t)
      have hSf0 : Sf 0 = fxEndpoint z0 δp := by
        dsimp only [Sf]
        rw [show pathU z 0 = z0sub from (pathU z).source, hX0, hfx0]
      have hSf_start : ((toRP f).comp (pathZ z).toContinuousMap) 0 =
          pRP (Sf 0) := by
        rw [hf_pathZ0 z, hSf0]
        exact (hfx_pRP z0 δp).symm
      have hend_f_z : (pRPCov.liftPath ((toRP f).comp (pathZ z).toContinuousMap)
            (Sf 0) hSf_start) 1 = Sf 1 :=
        liftPath_endpoint_of_continuous_family (toRP f) (pathZ z) Sf hSf_cont hSf_lift hSf_start
      have hfx_full_eq : fxEndpoint z.1 fullPath = r_p • Xfun z := by
        rw [hfx_full]
        have hlip_eq : (pRPCov.liftPath ((toRP f).comp (pathZ z).toContinuousMap)
              (fxEndpoint z0 δp) hstart_f_b) 1 =
            (pRPCov.liftPath ((toRP f).comp (pathZ z).toContinuousMap)
              (Sf 0) hSf_start) 1 := by
          exact congrArg (fun g : C(I, SInf) => g 1)
            (liftPath_start_congr (γ := (toRP f).comp (pathZ z).toContinuousMap)
              hSf0.symm hstart_f_b hSf_start)
        rw [hlip_eq, hend_f_z]
        dsimp only [Sf]
        rw [show pathU z 1 = z from (pathU z).target]
      -- now ratio along fullPath equals r_p
      have hratio_full : ratio (qOf z) fullPath = r_p := by
        apply SInf.smul_injOn_unit (qOf z).1.2
        calc ratio (qOf z) fullPath • (qOf z).1.2
            = fxEndpoint z.1 fullPath := ratio_spec (qOf z) fullPath
          _ = r_p • Xfun z := hfx_full_eq
          _ = r_p • (qOf z).1.2 := rfl
      -- gy endpoint along fullPath
      have hstart_g_full : ((toRP g).comp fullPath.toContinuousMap) 0 = pRP e0 :=
        psi_path_start Z g fullPath
      have hstart_g_a : ((toRP g).comp δp.toContinuousMap) 0 = pRP e0 :=
        psi_path_start Z g δp
      have hstart_g_b : ((toRP g).comp (pathZ z).toContinuousMap) 0 =
          pRP (gyEndpoint z0 δp) := by
        rw [hg_pathZ0 z]
        exact (hgy_pRP z0 δp).symm
      have hgy_full : gyEndpoint z.1 fullPath =
          (pRPCov.liftPath ((toRP g).comp (pathZ z).toContinuousMap)
            (gyEndpoint z0 δp) (by
              rw [hg_pathZ0 z]
              exact (hgy_pRP z0 δp).symm)) 1 := by
        have hconcat := liftPath_concat_endpoint (toRP g) δp (pathZ z) e0
          hstart_g_full hstart_g_a hstart_g_b
        dsimp only [gyEndpoint]
        exact hconcat
      let Sg : I → SInf := fun t => r_p • Ylift (pathU z t)
      have hSg_cont : Continuous Sg :=
        (continuous_const_smul r_p).comp (Ylift.continuous.comp (pathU z).continuous)
      have hSg_lift : ∀ t : I, pRP (Sg t) = (toRP g) ((pathZ z) t) := by
        intro t
        dsimp only [Sg, pathZ]
        rw [show pRP (r_p • Ylift (pathU z t)) = pRP (Ylift (pathU z t)) from
          Quotient.sound ⟨r_p, rfl⟩]
        exact hYlifts (pathU z t)
      have hSg0 : Sg 0 = gyEndpoint z0 δp := by
        dsimp only [Sg]
        rw [show pathU z 0 = z0sub from (pathU z).source, hY0, hgy0]
      have hSg_start : ((toRP g).comp (pathZ z).toContinuousMap) 0 = pRP (Sg 0) := by
        rw [hg_pathZ0 z, hSg0]
        exact (hgy_pRP z0 δp).symm
      have hend_g_z : (pRPCov.liftPath ((toRP g).comp (pathZ z).toContinuousMap)
            (Sg 0) hSg_start) 1 = Sg 1 :=
        liftPath_endpoint_of_continuous_family (toRP g) (pathZ z) Sg hSg_cont hSg_lift hSg_start
      have hgy_full_eq : gyEndpoint z.1 fullPath = r_p • Ylift z := by
        rw [hgy_full]
        have hlip_eq : (pRPCov.liftPath ((toRP g).comp (pathZ z).toContinuousMap)
              (gyEndpoint z0 δp) hstart_g_b) 1 =
            (pRPCov.liftPath ((toRP g).comp (pathZ z).toContinuousMap)
              (Sg 0) hSg_start) 1 := by
          exact congrArg (fun g : C(I, SInf) => g 1)
            (liftPath_start_congr (γ := (toRP g).comp (pathZ z).toContinuousMap)
              hSg0.symm hstart_g_b hSg_start)
        rw [hlip_eq, hend_g_z]
        dsimp only [Sg]
        rw [show pathU z 1 = z from (pathU z).target]
      -- combine
      have h1 := hgt_at
      dsimp only [gtildeAtPath] at h1
      -- h1 : gtilde(qOf z) = ratio(qOf z, fullPath) • gyEndpoint z.1 fullPath
      rw [h1, hratio_full, hgy_full_eq]
      rw [← mul_smul, unit_mul_self, one_smul]
    -- continuity on open neighborhood O
    let O : Set (PullbackCov f) := φ.source ∩ pullbackProj f ⁻¹' U
    have hO_open : IsOpen O := φ.open_source.inter (hU_open.preimage (pullbackProj_continuous f))
    have hpO : p ∈ O := ⟨hpφ, hz0U⟩
    let toU : O → U := fun q => ⟨pullbackProj f q.1, q.2.2⟩
    have htoU_cont : Continuous toU :=
      Continuous.subtype_mk ((pullbackProj_continuous f).comp continuous_subtype_val) _
    have hlocalO : ∀ q : O, gtilde q.1 = Ylift (toU q) := by
      intro q
      have hqsrc : q.1 ∈ φ.source := q.2.1
      have hqU : pullbackProj f q.1 ∈ U := q.2.2
      have hq0_left : q0 (toU q) = q.1 := by
        dsimp only [q0, toU]
        have hpullq : pullbackProj f q.1 = φ q.1 := congr_fun hpull q.1
        rw [hpullq]
        exact φ.left_inv hqsrc
      have hqeq : qOf (toU q) = q.1 := (hqOf_eq (toU q)).trans hq0_left
      rw [← hqeq]
      exact hlocal_eq (toU q)
    have hF_cont : Continuous (fun q : O => Ylift (toU q)) :=
      Ylift.continuous.comp htoU_cont
    have hrest_cont : Continuous (fun q : O => gtilde q.1) :=
      hF_cont.congr (fun q => (hlocalO q).symm)
    have hcontOn : ContinuousOn gtilde O := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hrest_cont
    exact hcontOn.continuousAt (hO_open.mem_nhds hpO)
  let H_Ef : I × PullbackCov f → SInf := fun p => swindleFamily p.1 p.2.1.2 (gtilde p.2)
  have hHEf_cont : Continuous H_Ef := by
    let branch1 : I × PullbackCov f → SInf := fun p =>
      swindleStep1 (clip01 (3 * (p.1 : ℝ))) p.2.1.2
    let branch2 : I × PullbackCov f → SInf := fun p =>
      swindleStep2 (clip01 (3 * (p.1 : ℝ) - 1)) p.2.1.2 (gtilde p.2)
    let branch3 : I × PullbackCov f → SInf := fun p =>
      swindleStep3 (clip01 (3 * (p.1 : ℝ) - 2)) (gtilde p.2)
    have htbranch1 : Continuous branch1 := by
      refine cw_covering_continuous_prod_I hq_cov branch1 ?_
      intro n i
      let A := q_f ⁻¹' RelCWComplex.closedCell (C := (Set.univ : Set Z.carrier)) n i
      have hK : IsCompact (RelCWComplex.closedCell (C := (Set.univ : Set Z.carrier)) n i) :=
        RelCWComplex.isCompact_closedCell
      have hAcomp : IsCompact A := pullbackProj_isCompact_preimage f hK
      haveI : CompactSpace A := isCompact_iff_compactSpace.mp hAcomp
      let xA : A → SInf := fun a => a.1.1.2
      have hxA_cont : Continuous xA :=
        continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
      obtain ⟨M, hMsub⟩ := SInf.isCompact_subset_finSphere
        (isCompact_range hxA_cont)
      have hx_choice : ∀ a : A, ∃ q : FinSphere M, embedFin M q = xA a := fun a =>
        hMsub (Set.mem_range.mpr ⟨a, rfl⟩)
      choose fM hfM using hx_choice
      have hfM_cont : Continuous fM := by
        rw [(isEmbedding_embedFin M).continuous_iff]
        have hcomp : embedFin M ∘ fM = xA := funext fun a => hfM a
        rw [hcomp]
        exact hxA_cont
      have hsw := swindleStep1_continuous_on_bound M fM hfM_cont
      have hmap : Continuous (fun p : I × A => (clip01 (3 * (p.1 : ℝ)), p.2)) :=
        (continuous_clip01.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prodMk
          continuous_snd
      have hcomp := hsw.comp hmap
      have heq : (fun p : I × A => branch1 (p.1, p.2.1)) =
          (fun q : I × A => swindleStep1 q.1 (embedFin M (fM q.2))) ∘
            (fun p : I × A => (clip01 (3 * (p.1 : ℝ)), p.2)) := by
        funext p
        change swindleStep1 (clip01 (3 * (p.1 : ℝ))) (xA p.2) =
          swindleStep1 (clip01 (3 * (p.1 : ℝ))) (embedFin M (fM p.2))
        rw [← hfM p.2]
      rw [heq]
      exact hcomp
    have htbranch2 : Continuous branch2 := by
      refine cw_covering_continuous_prod_I hq_cov branch2 ?_
      intro n i
      let A := q_f ⁻¹' RelCWComplex.closedCell (C := (Set.univ : Set Z.carrier)) n i
      have hK : IsCompact (RelCWComplex.closedCell (C := (Set.univ : Set Z.carrier)) n i) :=
        RelCWComplex.isCompact_closedCell
      have hAcomp : IsCompact A := pullbackProj_isCompact_preimage f hK
      haveI : CompactSpace A := isCompact_iff_compactSpace.mp hAcomp
      let xA : A → SInf := fun a => a.1.1.2
      let yA : A → SInf := fun a => gtilde a.1
      have hxA_cont : Continuous xA :=
        continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
      have hyA_cont : Continuous yA := hgtilde_cont.comp continuous_subtype_val
      obtain ⟨M, hMsub⟩ := SInf.isCompact_subset_finSphere
        (isCompact_range hxA_cont |>.union (isCompact_range hyA_cont))
      have hx_choice : ∀ a : A, ∃ q : FinSphere M, embedFin M q = xA a := fun a =>
        hMsub (Set.mem_union_left _ (Set.mem_range.mpr ⟨a, rfl⟩))
      have hy_choice : ∀ a : A, ∃ q : FinSphere M, embedFin M q = yA a := fun a =>
        hMsub (Set.mem_union_right _ (Set.mem_range.mpr ⟨a, rfl⟩))
      choose fM hfM using hx_choice
      choose gM hgM using hy_choice
      have hfM_cont : Continuous fM := by
        rw [(isEmbedding_embedFin M).continuous_iff]
        have hcomp : embedFin M ∘ fM = xA := funext fun a => hfM a
        rw [hcomp]
        exact hxA_cont
      have hgM_cont : Continuous gM := by
        rw [(isEmbedding_embedFin M).continuous_iff]
        have hcomp : embedFin M ∘ gM = yA := funext fun a => hgM a
        rw [hcomp]
        exact hyA_cont
      have hsw := swindleStep2_continuous_on_bound M fM gM hfM_cont hgM_cont
      have hmap : Continuous (fun p : I × A =>
          (clip01 (3 * (p.1 : ℝ) - 1), p.2)) :=
        (continuous_clip01.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
          continuous_const)).prodMk continuous_snd
      have hcomp := hsw.comp hmap
      have heq : (fun p : I × A => branch2 (p.1, p.2.1)) =
          (fun q : I × A => swindleStep2 q.1 (embedFin M (fM q.2)) (embedFin M (gM q.2))) ∘
            (fun p : I × A => (clip01 (3 * (p.1 : ℝ) - 1), p.2)) := by
        funext p
        change swindleStep2 (clip01 (3 * (p.1 : ℝ) - 1)) (xA p.2) (yA p.2) =
          swindleStep2 (clip01 (3 * (p.1 : ℝ) - 1)) (embedFin M (fM p.2)) (embedFin M (gM p.2))
        rw [← hfM p.2, ← hgM p.2]
      rw [heq]
      exact hcomp
    have htbranch3 : Continuous branch3 := by
      refine cw_covering_continuous_prod_I hq_cov branch3 ?_
      intro n i
      let A := q_f ⁻¹' RelCWComplex.closedCell (C := (Set.univ : Set Z.carrier)) n i
      have hK : IsCompact (RelCWComplex.closedCell (C := (Set.univ : Set Z.carrier)) n i) :=
        RelCWComplex.isCompact_closedCell
      have hAcomp : IsCompact A := pullbackProj_isCompact_preimage f hK
      haveI : CompactSpace A := isCompact_iff_compactSpace.mp hAcomp
      let yA : A → SInf := fun a => gtilde a.1
      have hyA_cont : Continuous yA := hgtilde_cont.comp continuous_subtype_val
      obtain ⟨M, hMsub⟩ := SInf.isCompact_subset_finSphere (isCompact_range hyA_cont)
      have hy_choice : ∀ a : A, ∃ q : FinSphere M, embedFin M q = yA a := fun a =>
        hMsub (Set.mem_range.mpr ⟨a, rfl⟩)
      choose gM hgM using hy_choice
      have hgM_cont : Continuous gM := by
        rw [(isEmbedding_embedFin M).continuous_iff]
        have hcomp : embedFin M ∘ gM = yA := funext fun a => hgM a
        rw [hcomp]
        exact hyA_cont
      have hsw := swindleStep3_continuous_on_bound M gM hgM_cont
      have hmap : Continuous (fun p : I × A =>
          (clip01 (3 * (p.1 : ℝ) - 2), p.2)) :=
        (continuous_clip01.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
          continuous_const)).prodMk continuous_snd
      have hcomp := hsw.comp hmap
      have heq : (fun p : I × A => branch3 (p.1, p.2.1)) =
          (fun q : I × A => swindleStep3 q.1 (embedFin M (gM q.2))) ∘
            (fun p : I × A => (clip01 (3 * (p.1 : ℝ) - 2), p.2)) := by
        funext p
        change swindleStep3 (clip01 (3 * (p.1 : ℝ) - 2)) (yA p.2) =
          swindleStep3 (clip01 (3 * (p.1 : ℝ) - 2)) (embedFin M (gM p.2))
        rw [← hgM p.2]
      rw [heq]
      exact hcomp
    have ht : Continuous (fun p : I × PullbackCov f => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hinner : Continuous (fun p : I × PullbackCov f =>
        if (p.1 : ℝ) ≤ 2 / 3 then branch2 p else branch3 p) := by
      refine Continuous.if_le htbranch2 htbranch3 ht continuous_const ?_
      intro p hp
      have hp1 : (p.1 : ℝ) = 2 / 3 := hp
      dsimp only [branch2, branch3]
      rw [hp1]
      have hc1 : clip01 (3 * (2 / 3 : ℝ) - 1) = (1 : I) := by
        apply Subtype.ext; norm_num [clip01]
      have hc2 : clip01 (3 * (2 / 3 : ℝ) - 2) = (0 : I) := by
        apply Subtype.ext; norm_num [clip01]
      rw [hc1, hc2]
      exact swindleStep2_one_eq_step3_zero p.2.1.2 (gtilde p.2)
    have houter : Continuous (fun p : I × PullbackCov f =>
        if (p.1 : ℝ) ≤ 1 / 3 then branch1 p
        else if (p.1 : ℝ) ≤ 2 / 3 then branch2 p else branch3 p) := by
      refine Continuous.if_le htbranch1 hinner ht continuous_const ?_
      intro p hp
      have hp1 : (p.1 : ℝ) = 1 / 3 := hp
      dsimp only [branch1, branch2]
      rw [hp1]
      have hc1 : clip01 (3 * (1 / 3 : ℝ)) = (1 : I) := by
        apply Subtype.ext; norm_num [clip01]
      have hc2 : clip01 (3 * (1 / 3 : ℝ) - 1) = (0 : I) := by
        apply Subtype.ext; norm_num [clip01]
      have hle : (1 / 3 : ℝ) ≤ 2 / 3 := by norm_num
      rw [if_pos hle, hc1, hc2]
      exact swindleStep1_one_eq_step2_zero p.2.1.2 (gtilde p.2)
    have hEq : H_Ef = fun p : I × PullbackCov f =>
        if (p.1 : ℝ) ≤ 1 / 3 then branch1 p
        else if (p.1 : ℝ) ≤ 2 / 3 then branch2 p else branch3 p := by
      ext p
      dsimp only [H_Ef, swindleFamily, branch1, branch2, branch3]
    rw [hEq]
    exact houter
  have hHEf_zero : ∀ p : PullbackCov f, H_Ef (0, p) = p.1.2 := by
    intro p
    dsimp only [H_Ef]
    exact swindleFamily_zero p.1.2 (gtilde p)
  have hHEf_one : ∀ p : PullbackCov f, H_Ef (1, p) = gtilde p := by
    intro p
    dsimp only [H_Ef]
    exact swindleFamily_one p.1.2 (gtilde p)
  have hHEf_smul : ∀ (t : I) (p : PullbackCov f) (u : ℤˣ),
      H_Ef (t, u • p) = u • H_Ef (t, p) := by
    intro t p u
    dsimp only [H_Ef]
    have hgt : gtilde (u • p) = u • gtilde p := hgtilde_smul u p
    change swindleFamily t (u • p).1.2 (gtilde (u • p)) =
      u • swindleFamily t p.1.2 (gtilde p)
    rw [show (u • p).1.2 = u • p.1.2 from rfl, hgt]
    exact swindleFamily_smul t u p.1.2 (gtilde p)
  let sec : Z.carrier → PullbackCov f := fun z => Classical.choose (hq_surj z)
  have hsec : ∀ z, q_f (sec z) = z := fun z => Classical.choose_spec (hq_surj z)
  have hsec_coord : ∀ z, (sec z).1.1 = z := fun z => hsec z
  let Hfun : I × Z.carrier → RPInf := fun p => pRP (H_Ef (p.1, sec p.2))
  have hdesc : ∀ (t : I) (p : PullbackCov f),
      Hfun (t, q_f p) = pRP (H_Ef (t, p)) := by
    intro t p
    obtain ⟨u, hp_eq⟩ := pullback_eq_smul_of_proj (p := p) (q := sec (q_f p)) (by
      simpa using (hsec (q_f p)).symm)
    have hsec_eq : sec (q_f p) = u • p := by
      have h1 : u • p = sec (q_f p) := by
        calc u • p = u • (u • sec (q_f p)) := congrArg (fun x => u • x) hp_eq
          _ = (u * u) • sec (q_f p) := (mul_smul u u (sec (q_f p))).symm
          _ = sec (q_f p) := by rw [unit_mul_self, one_smul]
      exact h1.symm
    dsimp only [Hfun]
    rw [hsec_eq, hHEf_smul]
    exact (Quotient.sound ⟨u, rfl⟩ : pRP (u • H_Ef (t, p)) = pRP (H_Ef (t, p)))
  have hH_cont : Continuous Hfun := by
    let g : Z.carrier × I → RPInf := fun zt => Hfun (zt.2, zt.1)
    have hcomp : Continuous (fun p : PullbackCov f × I => g (q_f p.1, p.2)) := by
      have hc : Continuous (fun p : PullbackCov f × I => pRP (H_Ef (p.2, p.1))) :=
        pRPCov.continuous.comp (hHEf_cont.comp (continuous_snd.prodMk continuous_fst))
      exact hc.congr (fun p => (hdesc p.2 p.1).symm)
    have hquot : IsQuotientMap q_f := hq_cov.isQuotientMap hq_surj
    have hg_cont : Continuous g := hquot.continuous_lift_prod_left hcomp
    have hswap : Continuous (fun p : I × Z.carrier => (p.2, p.1)) :=
      continuous_snd.prodMk continuous_fst
    exact hg_cont.comp hswap
  have hH0 : ∀ z : Z.carrier, Hfun (0, z) = f.toMap z := by
    intro z
    dsimp only [Hfun]
    rw [hHEf_zero (sec z)]
    exact (sec z).2.symm.trans (congrArg f.toMap (hsec_coord z))
  have hH1 : ∀ z : Z.carrier, Hfun (1, z) = g.toMap z := by
    intro z
    dsimp only [Hfun]
    rw [hHEf_one (sec z)]
    exact (hgtilde_lifts (sec z)).trans (congrArg g.toMap (hsec_coord z))
  let p0 : PullbackCov f := ⟨(Z.pt, e0), by simpa [RPInfSpace] using f.fixed⟩
  have hgtilde_p0 : gtilde p0 = e0 := by
    let δ : Path Z.pt Z.pt := δ₀ Z.pt
    let α : Pi1 Z := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)
    let ε : ℤˣ := psi Z f α
    have hεf : psi Z f (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) = ε := rfl
    have hεg : psi Z g (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) = ε := by
      have hconj := congrArg (fun φ : Pi1 Z →* ℤˣ =>
        φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))) h.symm
      simpa only [ε, α] using hconj
    have hfx_loop : fxEndpoint Z.pt δ = ε • e0 := by
      dsimp only [fxEndpoint]
      have hs := psi_loop_smul Z f δ
      rw [hεf] at hs
      exact hs.symm
    have hgy_loop : gyEndpoint Z.pt δ = ε • e0 := by
      dsimp only [gyEndpoint]
      have hs := psi_loop_smul Z g δ
      rw [hεg] at hs
      exact hs.symm
    have hratio_p0 : ratio p0 δ = ε := by
      apply SInf.smul_injOn_unit p0.1.2
      calc ratio p0 δ • p0.1.2 = fxEndpoint p0.1.1 δ := ratio_spec p0 δ
        _ = fxEndpoint Z.pt δ := rfl
        _ = ε • e0 := hfx_loop
        _ = ε • p0.1.2 := rfl
    have hgt_eq : gtilde p0 = gtildeAtPath p0 δ := by
      dsimp only [gtilde, δ]
    rw [hgt_eq]
    dsimp only [gtildeAtPath]
    rw [hratio_p0, hgy_loop]
    rw [← mul_smul, unit_mul_self, one_smul]
  have hHEf_p0 : ∀ t : I, H_Ef (t, p0) = e0 := by
    intro t
    dsimp only [H_Ef]
    change swindleFamily t p0.1.2 (gtilde p0) = e0
    rw [show p0.1.2 = e0 from rfl, hgtilde_p0]
    exact swindleFamily_e0 t
  have hHbase : ∀ t : I, Hfun (t, Z.pt) = RPInfSpace.pt := by
    intro t
    have hd := hdesc t p0
    change Hfun (t, pullbackProj f p0) = pRP (H_Ef (t, p0)) at hd
    have hcoord : pullbackProj f p0 = Z.pt := rfl
    rw [hcoord] at hd
    rw [hd, hHEf_p0 t]
    rfl
  exact ⟨{
    toFun := fun p : I × Z.carrier => (Hfun p : RPInfSpace.carrier)
    continuous_toFun := hH_cont
    map_zero_left := fun z => hH0 z
    map_one_left := fun z => hH1 z
    prop' := fun t x hx => by
      rw [Set.mem_singleton_iff] at hx
      subst hx
      change Hfun (t, Z.pt) = f.toMap Z.pt
      rw [hHbase t]
      exact f.fixed.symm }⟩

/-! ### Construction for ψ surjectivity -/

private instance spacePathConnected (Z : Space) : PathConnectedSpace Z.carrier := cw_pathConnected
private instance spaceLocallyPathConnected (Z : Space) : LocallyPathConnectedSpace Z.carrier :=
  cw_locallyPathConnected

private lemma revI_zero : revI (0 : I) = 1 := by
  apply Subtype.ext
  simp [revI]

private lemma revI_one : revI (1 : I) = 0 := by
  apply Subtype.ext
  simp [revI]

private noncomputable def refPath (Z : Space) (z : Z.carrier) : Path Z.pt z := by
  classical
  exact if h : z = Z.pt then (Path.refl Z.pt).cast rfl h
  else PathConnectedSpace.somePath Z.pt z

private lemma refPath_pt (Z : Space) : refPath Z Z.pt = Path.refl Z.pt := by
  simp [refPath]

private noncomputable def loopClass (Z : Space) {x y : Z.carrier} (p : Path x y) :
    Path.Homotopic.Quotient Z.pt Z.pt :=
  (Path.Homotopic.Quotient.mk (refPath Z x)).trans
    ((Path.Homotopic.Quotient.mk p).trans
      (Path.Homotopic.Quotient.mk (refPath Z y).symm))

private lemma loopClass_congr (Z : Space) {x y : Z.carrier} {p q : Path x y}
    (h : Path.Homotopic p q) : loopClass Z p = loopClass Z q := by
  have hpq : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q :=
    Path.Homotopic.Quotient.eq.mpr h
  simp only [loopClass, hpq]


private lemma q_symm_trans {Z : Space} {x y z : Z.carrier}
    (P : Path.Homotopic.Quotient x y) (Q : Path.Homotopic.Quotient y z) :
    (P.trans Q).symm = Q.symm.trans P.symm := by
  induction P using Path.Homotopic.Quotient.ind with | mk p =>
  induction Q using Path.Homotopic.Quotient.ind with | mk q =>
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm]
    rw [Path.trans_symm]

private lemma q_symm_symm {Z : Space} {x y : Z.carrier}
    (P : Path.Homotopic.Quotient x y) : P.symm.symm = P := by
  induction P using Path.Homotopic.Quotient.ind with | mk p =>
    simp [← Path.Homotopic.Quotient.mk_symm]

private noncomputable def pathChar (Z : Space) (χ : Pi1 Z →* ℤˣ) {x y : Z.carrier}
    (p : Path x y) : ℤˣ :=
  χ (FundamentalGroup.fromPath (loopClass Z p))

private lemma pathChar_congr (Z : Space) (χ : Pi1 Z →* ℤˣ) {x y : Z.carrier}
    {p q : Path x y} (h : Path.Homotopic p q) : pathChar Z χ p = pathChar Z χ q := by
  simp only [pathChar, loopClass_congr Z h]

private lemma pathChar_trans (Z : Space) (χ : Pi1 Z →* ℤˣ) {x y w : Z.carrier}
    (p : Path x y) (q : Path y w) :
    pathChar Z χ (p.trans q) = pathChar Z χ p * pathChar Z χ q := by
  have hloop : loopClass Z (p.trans q) =
      (loopClass Z p).trans (loopClass Z q) := by
    simp only [loopClass, Path.Homotopic.Quotient.mk_symm]
    rw [Path.Homotopic.Quotient.mk_trans p q]
    rw [Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk p)
      (Path.Homotopic.Quotient.mk q) (Path.Homotopic.Quotient.mk (refPath Z w)).symm]
    rw [Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (refPath Z x))
      ((Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk (refPath Z y)).symm)
      ((Path.Homotopic.Quotient.mk (refPath Z y)).trans
        ((Path.Homotopic.Quotient.mk q).trans (Path.Homotopic.Quotient.mk (refPath Z w)).symm))]
    rw [Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk p)
      (Path.Homotopic.Quotient.mk (refPath Z y)).symm
      ((Path.Homotopic.Quotient.mk (refPath Z y)).trans
        ((Path.Homotopic.Quotient.mk q).trans (Path.Homotopic.Quotient.mk (refPath Z w)).symm))]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (refPath Z y)).symm
      (Path.Homotopic.Quotient.mk (refPath Z y))
      ((Path.Homotopic.Quotient.mk q).trans (Path.Homotopic.Quotient.mk (refPath Z w)).symm)]
    rw [Path.Homotopic.Quotient.symm_trans]
    rw [Path.Homotopic.Quotient.refl_trans]
  have hχ : χ (FundamentalGroup.fromPath (loopClass Z (p.trans q))) =
      χ (FundamentalGroup.fromPath (loopClass Z p)) *
        χ (FundamentalGroup.fromPath (loopClass Z q)) := by
    rw [hloop]
    have hrev : FundamentalGroup.fromPath ((loopClass Z p).trans (loopClass Z q)) =
        FundamentalGroup.fromPath (loopClass Z q) * FundamentalGroup.fromPath (loopClass Z p) := rfl
    rw [hrev, map_mul, mul_comm]
  exact hχ

private lemma pathChar_loop_pt (Z : Space) (χ : Pi1 Z →* ℤˣ) (γ : Path Z.pt Z.pt) :
    pathChar Z χ γ = χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
  simp only [pathChar, loopClass, refPath_pt]
  simp

private lemma pathChar_symm (Z : Space) (χ : Pi1 Z →* ℤˣ) {x y : Z.carrier}
    (p : Path x y) : pathChar Z χ p.symm = (pathChar Z χ p)⁻¹ := by
  have hloop : loopClass Z p.symm = (loopClass Z p).symm := by
    simp only [loopClass, Path.Homotopic.Quotient.mk_symm]
    rw [q_symm_trans (Path.Homotopic.Quotient.mk (refPath Z x))
      ((Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk (refPath Z y)).symm)]
    rw [q_symm_trans (Path.Homotopic.Quotient.mk p) (Path.Homotopic.Quotient.mk (refPath Z y)).symm]
    rw [q_symm_symm]
    simp [Path.Homotopic.Quotient.trans_assoc]
  unfold pathChar
  rw [hloop]
  change χ (FundamentalGroup.fromPath ((loopClass Z p).symm)) =
    (χ (FundamentalGroup.fromPath (loopClass Z p)))⁻¹
  have hinv : FundamentalGroup.fromPath ((loopClass Z p).symm) =
      (FundamentalGroup.fromPath (loopClass Z p))⁻¹ := rfl
  rw [hinv, map_inv]

private structure ContrOpen (Z : Space) where
  U : Set Z.carrier
  isOpen : IsOpen U
  z0 : Z.carrier
  mem : z0 ∈ U
  H : C(I × U, U)
  H0 : ∀ y : U, H (0, y) = y
  H1 : ∀ y : U, H (1, y) = ⟨z0, mem⟩

private lemma exists_contrOpen (Z : Space) {W : Set Z.carrier} (hW : IsOpen W)
    {z : Z.carrier} (hz : z ∈ W) :
    ∃ C : ContrOpen Z, z ∈ C.U ∧ C.U ⊆ W := by
  obtain ⟨U, hUo, hzU, hUW, H, hH0, hH1⟩ := cw_locally_contractible z hW hz
  exact ⟨⟨U, hUo, z, hzU, H, hH0, hH1⟩, hzU, hUW⟩

private noncomputable def contrPathU {Z : Space} (C : ContrOpen Z) (z : Z.carrier)
    (hz : z ∈ C.U) : Path (⟨C.z0, C.mem⟩ : C.U) ⟨z, hz⟩ where
  toFun t := C.H (revI t, ⟨z, hz⟩)
  continuous_toFun := C.H.continuous.comp (continuous_revI.prodMk continuous_const)
  source' := by
    rw [revI_zero]
    exact C.H1 ⟨z, hz⟩
  target' := by
    rw [revI_one]
    exact C.H0 ⟨z, hz⟩

private noncomputable def contrPath {Z : Space} (C : ContrOpen Z) (z : Z.carrier)
    (hz : z ∈ C.U) : Path C.z0 z :=
  (contrPathU C z hz).map continuous_subtype_val

private noncomputable def contrTrans {Z : Space} (C : ContrOpen Z)
    (χ : Pi1 Z →* ℤˣ) (z : Z.carrier) (hz : z ∈ C.U) : ℤˣ :=
  pathChar Z χ (contrPath C z hz)

private lemma contrTrans_congr_path {Z : Space} (C : ContrOpen Z)
    (χ : Pi1 Z →* ℤˣ) {z : Z.carrier} {hz hz' : z ∈ C.U} :
    contrTrans C χ z hz = contrTrans C χ z hz' := rfl

private lemma ContrOpen.contractible {Z : Space} (C : ContrOpen Z) :
    ContractibleSpace C.U := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨C.z0, C.mem⟩, ⟨⟨C.H, ?_, ?_⟩⟩⟩
  · intro u; exact C.H0 u
  · intro u; exact C.H1 u

private noncomputable def liftPathU {Z : Space} (C : ContrOpen Z) {z w : Z.carrier}
    (α : Path z w) (hα : ∀ t, α t ∈ C.U) :
    Path (⟨z, by rw [← α.source]; exact hα 0⟩ : C.U)
      ⟨w, by rw [← α.target]; exact hα 1⟩ where
  toFun t := ⟨α t, hα t⟩
  continuous_toFun := Continuous.subtype_mk α.continuous hα
  source' := Subtype.ext α.source
  target' := Subtype.ext α.target

private lemma contrTrans_step {Z : Space} (C : ContrOpen Z)
    (χ : Pi1 Z →* ℤˣ) {z w : Z.carrier} (hz : z ∈ C.U) (hw : w ∈ C.U)
    (α : Path z w) (hα : ∀ t, α t ∈ C.U) :
    contrTrans C χ w hw = contrTrans C χ z hz * pathChar Z χ α := by
  haveI : ContractibleSpace C.U := C.contractible
  haveI : SimplyConnectedSpace C.U := SimplyConnectedSpace.ofContractible C.U
  let αU : Path (⟨z, by rw [← α.source]; exact hα 0⟩ : C.U)
      ⟨w, by rw [← α.target]; exact hα 1⟩ := liftPathU C α hα
  have hsub : Path.Homotopic (contrPathU C w hw) ((contrPathU C z hz).trans αU) :=
    SimplyConnectedSpace.paths_homotopic _ _
  let f : C(C.U, Z.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  have hmap := hsub.map f
  have h1 : (contrPathU C w hw).map f.continuous = contrPath C w hw := rfl
  have h2 : ((contrPathU C z hz).trans αU).map f.continuous =
      (contrPath C z hz).trans α := by
    rw [Path.map_trans]
    rfl
  have hhom : Path.Homotopic (contrPath C w hw) ((contrPath C z hz).trans α) := by
    rw [← h1, ← h2]
    exact hmap
  change pathChar Z χ (contrPath C w hw) =
    pathChar Z χ (contrPath C z hz) * pathChar Z χ α
  rw [pathChar_congr Z χ hhom, pathChar_trans]

private lemma contrPath_mem {Z : Space} (C : ContrOpen Z) (z : Z.carrier)
    (hz : z ∈ C.U) (t : I) : contrPath C z hz t ∈ C.U :=
  ((contrPathU C z hz t) : C.U).2

private noncomputable def pathInContr {Z : Space} (C : ContrOpen Z) {z w : Z.carrier}
    (hz : z ∈ C.U) (hw : w ∈ C.U) : Path z w :=
  ((contrPathU C z hz).symm.trans (contrPathU C w hw)).map continuous_subtype_val

private lemma pathInContr_mem {Z : Space} (C : ContrOpen Z) {z w : Z.carrier}
    (hz : z ∈ C.U) (hw : w ∈ C.U) (t : I) : pathInContr C hz hw t ∈ C.U :=
  (((contrPathU C z hz).symm.trans (contrPathU C w hw)) t).2

private lemma contrTrans_ratio_eq {Z : Space} (C D : ContrOpen Z)
    (χ : Pi1 Z →* ℤˣ) {z w : Z.carrier}
    (hzC : z ∈ C.U) (hzD : z ∈ D.U) (hwC : w ∈ C.U) (hwD : w ∈ D.U)
    (α : Path z w) (hαC : ∀ t, α t ∈ C.U) (hαD : ∀ t, α t ∈ D.U) :
    contrTrans C χ w hwC * (contrTrans D χ w hwD)⁻¹ =
      contrTrans C χ z hzC * (contrTrans D χ z hzD)⁻¹ := by
  rw [contrTrans_step C χ hzC hwC α hαC,
    contrTrans_step D χ hzD hwD α hαD]
  group

private structure TwistedPt (Z : Space) (χ : Pi1 Z →* ℤˣ) where
  z : Z.carrier
  u : ℤˣ

private lemma TwistedPt.ext {Z : Space} {χ : Pi1 Z →* ℤˣ} {p q : TwistedPt Z χ}
    (hz : p.z = q.z) (hu : p.u = q.u) : p = q := by
  cases p; cases q; simp_all

private instance twMulAction (Z : Space) (χ : Pi1 Z →* ℤˣ) :
    MulAction ℤˣ (TwistedPt Z χ) where
  smul u p := ⟨p.z, u * p.u⟩
  one_smul p := TwistedPt.ext rfl (one_mul p.u)
  mul_smul u v p := TwistedPt.ext rfl (mul_assoc u v p.u)

@[simp]
private lemma TwistedPt.smul_z {Z : Space} {χ : Pi1 Z →* ℤˣ} (u : ℤˣ)
    (p : TwistedPt Z χ) : (u • p).z = p.z := rfl

@[simp]
private lemma TwistedPt.smul_u {Z : Space} {χ : Pi1 Z →* ℤˣ} (u : ℤˣ)
    (p : TwistedPt Z χ) : (u • p).u = u * p.u := rfl

private def twProj {Z : Space} {χ : Pi1 Z →* ℤˣ} (p : TwistedPt Z χ) : Z.carrier := p.z

private def Sheet (Z : Space) (χ : Pi1 Z →* ℤˣ) (C : ContrOpen Z) (ε : ℤˣ) :
    Set (TwistedPt Z χ) :=
  { p | ∃ hz : p.z ∈ C.U, p.u = contrTrans C χ p.z hz * ε }

private def twistedTopology (Z : Space) (χ : Pi1 Z →* ℤˣ) :
    TopologicalSpace (TwistedPt Z χ) :=
  TopologicalSpace.generateFrom
    { S | ∃ (C : ContrOpen Z) (ε : ℤˣ), S = Sheet Z χ C ε }

private instance twistedTopologyInst (Z : Space) (χ : Pi1 Z →* ℤˣ) :
    TopologicalSpace (TwistedPt Z χ) := twistedTopology Z χ

private lemma sheet_mem_iff {Z : Space} {χ : Pi1 Z →* ℤˣ} {C : ContrOpen Z}
    {ε : ℤˣ} {p : TwistedPt Z χ} :
    p ∈ Sheet Z χ C ε ↔ ∃ hz : p.z ∈ C.U, p.u = contrTrans C χ p.z hz * ε := Iff.rfl


private lemma intUnit_sheet_ratio (A C A₀ C₀ ε ε₃ : ℤˣ)
    (hratio : A * C⁻¹ = A₀ * C₀⁻¹) (hpeq : A₀ * ε = C₀ * ε₃) :
    C * ε₃ = A * ε := by
  calc C * ε₃ = (C₀⁻¹ * C₀) * (C * ε₃) := by rw [inv_mul_cancel, one_mul]
    _ = C₀⁻¹ * C * (C₀ * ε₃) := by ac_rfl
    _ = C₀⁻¹ * C * (A₀ * ε) := by rw [hpeq]
    _ = (A₀ * C₀⁻¹) * (C * ε) := by ac_rfl
    _ = (A * C⁻¹) * (C * ε) := by rw [hratio]
    _ = (A * (C⁻¹ * C)) * ε := by ac_rfl
    _ = A * ε := by rw [inv_mul_cancel, mul_one]

private lemma sheet_basis (Z : Space) (χ : Pi1 Z →* ℤˣ) :
    TopologicalSpace.IsTopologicalBasis (t := twistedTopologyInst Z χ)
      { S : Set (TwistedPt Z χ) | ∃ (C : ContrOpen Z) (ε : ℤˣ), S = Sheet Z χ C ε } := by
  classical
  refine ⟨?_, ?_, rfl⟩
  · rintro t₁ ⟨C₁, ε₁, rfl⟩ t₂ ⟨C₂, ε₂, rfl⟩ p ⟨hp₁, hp₂⟩
    rw [sheet_mem_iff] at hp₁ hp₂
    rcases hp₁ with ⟨hz1, hpu1⟩
    rcases hp₂ with ⟨hz2, hpu2⟩
    have hWopen : IsOpen (C₁.U ∩ C₂.U) := C₁.isOpen.inter C₂.isOpen
    obtain ⟨C₃, hz3, hsub3⟩ := exists_contrOpen Z hWopen ⟨hz1, hz2⟩
    let ε₃ : ℤˣ := (contrTrans C₃ χ p.z hz3)⁻¹ * p.u
    refine ⟨Sheet Z χ C₃ ε₃, ⟨C₃, ε₃, rfl⟩, ?_, ?_⟩
    · rw [sheet_mem_iff]
      refine ⟨hz3, ?_⟩
      dsimp only [ε₃]
      group
    · intro q hq
      rw [sheet_mem_iff] at hq
      rcases hq with ⟨hqz3, hqu⟩
      have hq1 : q.z ∈ C₁.U := (hsub3 hqz3).1
      have hq2 : q.z ∈ C₂.U := (hsub3 hqz3).2
      have hα1 : ∀ t, pathInContr C₃ hz3 hqz3 t ∈ C₁.U := fun t =>
        (hsub3 (pathInContr_mem C₃ hz3 hqz3 t)).1
      have hα2 : ∀ t, pathInContr C₃ hz3 hqz3 t ∈ C₂.U := fun t =>
        (hsub3 (pathInContr_mem C₃ hz3 hqz3 t)).2
      have hpeq : contrTrans C₁ χ p.z hz1 * ε₁ =
          contrTrans C₃ χ p.z hz3 * ε₃ := by
        rw [← hpu1]
        dsimp only [ε₃]
        group
      have hratio1 := contrTrans_ratio_eq C₁ C₃ χ hz1 hz3 hq1 hqz3
        (pathInContr C₃ hz3 hqz3) hα1 (fun t => pathInContr_mem C₃ hz3 hqz3 t)
      have hratio2 := contrTrans_ratio_eq C₂ C₃ χ hz2 hz3 hq2 hqz3
        (pathInContr C₃ hz3 hqz3) hα2 (fun t => pathInContr_mem C₃ hz3 hqz3 t)
      refine ⟨?_, ?_⟩
      · rw [sheet_mem_iff]
        refine ⟨hq1, ?_⟩
        have hq_eq : contrTrans C₃ χ q.z hqz3 * ε₃ = contrTrans C₁ χ q.z hq1 * ε₁ :=
          intUnit_sheet_ratio (contrTrans C₁ χ q.z hq1) (contrTrans C₃ χ q.z hqz3)
            (contrTrans C₁ χ p.z hz1) (contrTrans C₃ χ p.z hz3) ε₁ ε₃ hratio1 hpeq
        rw [hqu, hq_eq]
      · rw [sheet_mem_iff]
        refine ⟨hq2, ?_⟩
        have hpeq2 : contrTrans C₂ χ p.z hz2 * ε₂ =
            contrTrans C₃ χ p.z hz3 * ε₃ := by
          calc contrTrans C₂ χ p.z hz2 * ε₂ = p.u := hpu2.symm
            _ = contrTrans C₁ χ p.z hz1 * ε₁ := hpu1
            _ = contrTrans C₃ χ p.z hz3 * ε₃ := hpeq
        have hq_eq : contrTrans C₃ χ q.z hqz3 * ε₃ = contrTrans C₂ χ q.z hq2 * ε₂ :=
          intUnit_sheet_ratio (contrTrans C₂ χ q.z hq2) (contrTrans C₃ χ q.z hqz3)
            (contrTrans C₂ χ p.z hz2) (contrTrans C₃ χ p.z hz3) ε₂ ε₃ hratio2 hpeq2
        rw [hqu, hq_eq]
  · ext p
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    obtain ⟨C, hz, -⟩ := exists_contrOpen Z isOpen_univ (z := p.z) (Set.mem_univ p.z)
    refine ⟨Sheet Z χ C ((contrTrans C χ p.z hz)⁻¹ * p.u), ⟨C, _, rfl⟩, ?_⟩
    rw [sheet_mem_iff]
    refine ⟨hz, ?_⟩
    group

private noncomputable def sheetSection (Z : Space) (χ : Pi1 Z →* ℤˣ)
    (C : ContrOpen Z) (ε : ℤˣ) : C.U → TwistedPt Z χ :=
  fun z => ⟨z.1, contrTrans C χ z.1 z.2 * ε⟩

private lemma sheetSection_mem {Z : Space} {χ : Pi1 Z →* ℤˣ}
    {C : ContrOpen Z} {ε : ℤˣ} (z : C.U) :
    sheetSection Z χ C ε z ∈ Sheet Z χ C ε := by
  rw [sheet_mem_iff]
  exact ⟨z.2, rfl⟩

private lemma sheetSection_preimage_isOpen (Z : Space) (χ : Pi1 Z →* ℤˣ)
    (C D : ContrOpen Z) (ε δ : ℤˣ) :
    IsOpen ((sheetSection Z χ C ε) ⁻¹' Sheet Z χ D δ) := by
  classical
  have hloc : ∀ (x : Z.carrier) (u : Set Z.carrier), IsOpen u →
      IsOpen (pathComponentIn u x) :=
    (locallyPathConnectedSpace_iff_isOpen_pathComponentIn.mp inferInstance)
  let W : Set Z.carrier := C.U ∩ D.U
  have hWopen : IsOpen W := C.isOpen.inter D.isOpen
  let Cond : Z.carrier → Prop := fun y =>
    ∃ (hyC : y ∈ C.U) (hyD : y ∈ D.U),
      contrTrans C χ y hyC * ε = contrTrans D χ y hyD * δ
  let X : Set Z.carrier := { x | x ∈ W ∧ Cond x }
  have hS_eq : (⋃ x : X, pathComponentIn W x.1) =
      { y : Z.carrier | ∃ (hyC : y ∈ C.U) (hyD : y ∈ D.U),
        contrTrans C χ y hyC * ε = contrTrans D χ y hyD * δ } := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, hycomp⟩
      rcases x.2 with ⟨hxW, hxcond⟩
      rcases hxcond with ⟨hxC, hxD, hxeq⟩
      rcases hycomp with ⟨α, hα⟩
      have hyC : y ∈ C.U := by
        rw [← α.target]; exact (hα 1).1
      have hyD : y ∈ D.U := by
        rw [← α.target]; exact (hα 1).2
      refine ⟨hyC, hyD, ?_⟩
      have hαC : ∀ t, α t ∈ C.U := fun t => (hα t).1
      have hαD : ∀ t, α t ∈ D.U := fun t => (hα t).2
      have hratio := contrTrans_ratio_eq C D χ hxC hxD hyC hyD α hαC hαD
      exact (intUnit_sheet_ratio (contrTrans C χ y hyC) (contrTrans D χ y hyD)
        (contrTrans C χ x.1 hxC) (contrTrans D χ x.1 hxD) ε δ hratio hxeq).symm
    · rintro ⟨hyC, hyD, hycond⟩
      let x : X := ⟨y, ⟨⟨hyC, hyD⟩, hyC, hyD, hycond⟩⟩
      refine ⟨x, ?_⟩
      exact mem_pathComponentIn_self ⟨hyC, hyD⟩
  have hSopen : IsOpen (⋃ x : X, pathComponentIn W x.1) :=
    isOpen_iUnion fun x => hloc x.1 W hWopen
  have hpre_eq : (sheetSection Z χ C ε) ⁻¹' Sheet Z χ D δ =
      Subtype.val ⁻¹' (⋃ x : X, pathComponentIn W x.1) := by
    ext z
    rw [hS_eq]
    simp only [Set.mem_preimage, Set.mem_setOf_eq, sheet_mem_iff, sheetSection]
    constructor
    · rintro ⟨hzD, hz⟩
      exact ⟨z.2, hzD, hz⟩
    · rintro ⟨hzC', hzD, hz⟩
      exact ⟨hzD, by simpa using hz⟩
  rw [hpre_eq]
  exact hSopen.preimage continuous_subtype_val

private lemma sheetSection_continuous (Z : Space) (χ : Pi1 Z →* ℤˣ)
    (C : ContrOpen Z) (ε : ℤˣ) :
    Continuous (sheetSection Z χ C ε) := by
  rw [(sheet_basis Z χ).continuous_iff]
  rintro S ⟨D, δ, rfl⟩
  exact sheetSection_preimage_isOpen Z χ C D ε δ

private lemma sheetSection_joint_continuous (Z : Space) (χ : Pi1 Z →* ℤˣ)
    (C : ContrOpen Z) :
    Continuous (fun xi : C.U × ℤˣ =>
      (sheetSection Z χ C xi.2 xi.1 : TwistedPt Z χ)) := by
  classical
  haveI : DiscreteTopology ℤˣ := by
    infer_instance
  rw [(sheet_basis Z χ).continuous_iff]
  rintro S ⟨D, δ, rfl⟩
  have hpre : (fun xi : C.U × ℤˣ =>
      (sheetSection Z χ C xi.2 xi.1 : TwistedPt Z χ)) ⁻¹' Sheet Z χ D δ =
      ⋃ ε : ℤˣ, ((fun xi : C.U × ℤˣ => xi.1) ⁻¹'
        ((sheetSection Z χ C ε) ⁻¹' Sheet Z χ D δ)) ∩
        ((fun xi : C.U × ℤˣ => xi.2) ⁻¹' ({ε} : Set ℤˣ)) := by
    ext xi
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨xi.2, h, rfl⟩
    · rintro ⟨ε, h, rfl⟩
      exact h
  rw [hpre]
  refine isOpen_iUnion fun ε => ?_
  exact ((sheetSection_preimage_isOpen Z χ C D ε δ).preimage continuous_fst).inter
    (isOpen_discrete _ |>.preimage continuous_snd)

private def twProjMap (Z : Space) (χ : Pi1 Z →* ℤˣ) : TwistedPt Z χ → Z.carrier :=
  fun p => p.z

private lemma twProj_continuous (Z : Space) (χ : Pi1 Z →* ℤˣ) :
    Continuous (twProjMap Z χ) := by
  classical
  rw [continuous_def]
  intro O hO
  rw [(sheet_basis Z χ).isOpen_iff]
  intro p hp
  have hzO : p.z ∈ O := hp
  obtain ⟨C, hzC, hCO⟩ := exists_contrOpen Z hO hzO
  let ε : ℤˣ := (contrTrans C χ p.z hzC)⁻¹ * p.u
  refine ⟨Sheet Z χ C ε, ⟨C, ε, rfl⟩, ?_, ?_⟩
  · rw [sheet_mem_iff]
    refine ⟨hzC, ?_⟩
    dsimp only [ε]
    group
  · intro q hq
    rw [sheet_mem_iff] at hq
    rcases hq with ⟨hqz, -⟩
    exact hCO hqz

private lemma sheetCoord_continuous (Z : Space) (χ : Pi1 Z →* ℤˣ)
    (C : ContrOpen Z) :
    Continuous (fun p : (twProjMap Z χ) ⁻¹' C.U =>
      (contrTrans C χ p.1.z p.2)⁻¹ * p.1.u) := by
  classical
  rw [continuous_def]
  intro S hS
  have hpre : (fun p : (twProjMap Z χ) ⁻¹' C.U =>
      (contrTrans C χ p.1.z p.2)⁻¹ * p.1.u) ⁻¹' S =
      Subtype.val ⁻¹' (⋃ ε : {ε : ℤˣ // ε ∈ S}, Sheet Z χ C ε.1) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro hp
      refine ⟨⟨(contrTrans C χ p.1.z p.2)⁻¹ * p.1.u, hp⟩, ?_⟩
      rw [sheet_mem_iff]
      refine ⟨p.2, ?_⟩
      group
    · rintro ⟨ε, hε⟩
      rw [sheet_mem_iff] at hε
      rcases hε with ⟨hz, hu⟩
      rw [hu, contrTrans_congr_path C χ]
      change (contrTrans C χ p.1.z p.2)⁻¹ *
        (contrTrans C χ p.1.z p.2 * ε.1) ∈ S
      have hval : (contrTrans C χ p.1.z p.2)⁻¹ *
          (contrTrans C χ p.1.z p.2 * ε.1) = ε.1 := by group
      rw [hval]
      exact ε.2
  rw [hpre]
  have hUnionOpen : IsOpen (⋃ ε : {ε : ℤˣ // ε ∈ S}, Sheet Z χ C ε.1) :=
    isOpen_iUnion fun ε => (sheet_basis Z χ).isOpen ⟨C, ε.1, rfl⟩
  exact hUnionOpen.preimage continuous_subtype_val

private lemma twProj_surjective (Z : Space) (χ : Pi1 Z →* ℤˣ) :
    Function.Surjective (twProjMap Z χ) := fun z => ⟨⟨z, 1⟩, rfl⟩

private lemma twProj_isCoveringMap (Z : Space) (χ : Pi1 Z →* ℤˣ) :
    IsCoveringMap (twProjMap Z χ) := by
  classical
  intro z0
  obtain ⟨C, hz0, -⟩ := exists_contrOpen Z isOpen_univ (z := z0) (Set.mem_univ z0)
  have hUopen : IsOpen ((twProjMap Z χ) ⁻¹' C.U) :=
    C.isOpen.preimage (twProj_continuous Z χ)
  let toFun : (twProjMap Z χ) ⁻¹' C.U → C.U × ℤˣ := fun p =>
    (⟨p.1.z, p.2⟩, (contrTrans C χ p.1.z p.2)⁻¹ * p.1.u)
  let invFun : C.U × ℤˣ → (twProjMap Z χ) ⁻¹' C.U := fun xi =>
    ⟨sheetSection Z χ C xi.2 xi.1, by
      change (sheetSection Z χ C xi.2 xi.1).z ∈ C.U
      exact xi.1.2⟩
  have hto_cont : Continuous toFun := by
    refine Continuous.prodMk
      (Continuous.subtype_mk ((twProj_continuous Z χ).comp continuous_subtype_val) _) ?_
    exact sheetCoord_continuous Z χ C
  have hinv_cont : Continuous invFun :=
    Continuous.subtype_mk (sheetSection_joint_continuous Z χ C) (fun xi => xi.1.2)
  let H : (twProjMap Z χ) ⁻¹' C.U ≃ₜ C.U × ℤˣ :=
  { toFun := toFun
    invFun := invFun
    left_inv := by
      intro p
      apply Subtype.ext
      apply TwistedPt.ext
      · rfl
      · change contrTrans C χ p.1.z p.2 *
          ((contrTrans C χ p.1.z p.2)⁻¹ * p.1.u) = p.1.u
        group
    right_inv := by
      intro xi
      apply Prod.ext
      · apply Subtype.ext
        rfl
      · change (contrTrans C χ xi.1.1 xi.1.2)⁻¹ *
          (contrTrans C χ xi.1.1 xi.1.2 * xi.2) = xi.2
        group
    continuous_toFun := hto_cont
    continuous_invFun := hinv_cont }
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage
    ⟨inferInstance, C.U, hz0, C.isOpen, hUopen, H, fun p => rfl⟩

private lemma twSmul_preimage_sheet (Z : Space) (χ : Pi1 Z →* ℤˣ) (u : ℤˣ)
    (C : ContrOpen Z) (ε : ℤˣ) :
    (fun p : TwistedPt Z χ => u • p) ⁻¹' Sheet Z χ C ε =
      Sheet Z χ C (u⁻¹ * ε) := by
  ext p
  rw [Set.mem_preimage, sheet_mem_iff, sheet_mem_iff]
  constructor
  · rintro ⟨hz, hp⟩
    refine ⟨hz, ?_⟩
    change u * p.u = contrTrans C χ p.z hz * ε at hp
    calc p.u = u⁻¹ * (u * p.u) := by group
      _ = u⁻¹ * (contrTrans C χ p.z hz * ε) := by rw [hp]
      _ = contrTrans C χ p.z hz * (u⁻¹ * ε) := by ac_rfl
  · rintro ⟨hz, hp⟩
    refine ⟨hz, ?_⟩
    change u * p.u = contrTrans C χ p.z hz * ε
    calc u * p.u = u * (contrTrans C χ p.z hz * (u⁻¹ * ε)) := by rw [hp]
      _ = (u * u⁻¹) * (contrTrans C χ p.z hz * ε) := by ac_rfl
      _ = contrTrans C χ p.z hz * ε := by rw [mul_inv_cancel, one_mul]

private lemma twSmul_continuous (Z : Space) (χ : Pi1 Z →* ℤˣ) (u : ℤˣ) :
    Continuous (fun p : TwistedPt Z χ => u • p) := by
  rw [(sheet_basis Z χ).continuous_iff]
  rintro S ⟨C, ε, rfl⟩
  rw [twSmul_preimage_sheet]
  exact (sheet_basis Z χ).isOpen ⟨C, u⁻¹ * ε, rfl⟩

private instance twContinuousConstSMul (Z : Space) (χ : Pi1 Z →* ℤˣ) :
    ContinuousConstSMul ℤˣ (TwistedPt Z χ) where
  continuous_const_smul u := twSmul_continuous Z χ u

private lemma sheets_disjoint {Z : Space} {χ : Pi1 Z →* ℤˣ} {C : ContrOpen Z}
    {ε δ : ℤˣ} (hεδ : ε ≠ δ) :
    Disjoint (Sheet Z χ C ε) (Sheet Z χ C δ) := by
  rw [Set.disjoint_left]
  intro p hpε hpδ
  rw [sheet_mem_iff] at hpε hpδ
  rcases hpε with ⟨hz1, h1⟩
  rcases hpδ with ⟨hz2, h2⟩
  have htrans : contrTrans C χ p.z hz1 = contrTrans C χ p.z hz2 :=
    contrTrans_congr_path C χ
  have heq : contrTrans C χ p.z hz1 * ε = contrTrans C χ p.z hz2 * δ :=
    h1.symm.trans h2
  rw [htrans] at heq
  exact hεδ (mul_left_cancel heq)

private lemma twistedPt_t2 (Z : Space) (χ : Pi1 Z →* ℤˣ) :
    T2Space (TwistedPt Z χ) := by
  rw [t2Space_iff]
  intro p q hpq
  rcases p with ⟨pz, pu⟩
  rcases q with ⟨qz, qu⟩
  by_cases hz : pz = qz
  · subst qz
    have hu : pu ≠ qu := by
      intro huu
      exact hpq (TwistedPt.ext rfl huu)
    obtain ⟨C, hzC, -⟩ := exists_contrOpen Z isOpen_univ (z := pz) (Set.mem_univ pz)
    let εp : ℤˣ := (contrTrans C χ pz hzC)⁻¹ * pu
    let εq : ℤˣ := (contrTrans C χ pz hzC)⁻¹ * qu
    have hεne : εp ≠ εq := by
      intro heq
      apply hu
      dsimp only [εp, εq] at heq
      calc pu = contrTrans C χ pz hzC * ((contrTrans C χ pz hzC)⁻¹ * pu) := by group
        _ = contrTrans C χ pz hzC * ((contrTrans C χ pz hzC)⁻¹ * qu) := by rw [heq]
        _ = qu := by group
    refine ⟨Sheet Z χ C εp, Sheet Z χ C εq, ?_, ?_, ?_, ?_, sheets_disjoint hεne⟩
    · exact (sheet_basis Z χ).isOpen ⟨C, εp, rfl⟩
    · exact (sheet_basis Z χ).isOpen ⟨C, εq, rfl⟩
    · rw [sheet_mem_iff]
      refine ⟨hzC, ?_⟩
      dsimp only [εp]
      group
    · rw [sheet_mem_iff]
      refine ⟨hzC, ?_⟩
      dsimp only [εq]
      group
  · obtain ⟨U, V, hUo, hVo, hpU, hqV, hdisj⟩ :=
      t2_separation (x := pz) (y := qz) hz
    refine ⟨twProjMap Z χ ⁻¹' U, twProjMap Z χ ⁻¹' V,
      hUo.preimage (twProj_continuous Z χ), hVo.preimage (twProj_continuous Z χ),
      hpU, hqV, ?_⟩
    rw [Set.disjoint_left]
    intro x hxU hxV
    exact Set.disjoint_left.mp hdisj hxU hxV

private noncomputable def interpI (u v : I) : C(I, I) where
  toFun s := ⟨(1 - (s : ℝ)) * (u : ℝ) + (s : ℝ) * (v : ℝ), by
    have hmem : (1 - (s : ℝ)) * (u : ℝ) + (s : ℝ) * (v : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      have h := (convex_iff_add_mem.mp (convex_Icc (0 : ℝ) 1)) u.2 v.2
        (a := (1 - (s : ℝ))) (b := (s : ℝ)) (by linarith [s.2.2]) s.2.1 (by ring)
      simpa [smul_eq_mul] using h
    exact hmem⟩
  continuous_toFun := Continuous.subtype_mk
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)) _

private lemma interpI_zero (u v : I) : interpI u v 0 = u := by
  apply Subtype.ext
  change (1 - ((0 : I) : ℝ)) * (u : ℝ) + ((0 : I) : ℝ) * (v : ℝ) = (u : ℝ)
  norm_num

private lemma interpI_one (u v : I) : interpI u v 1 = v := by
  apply Subtype.ext
  change (1 - ((1 : I) : ℝ)) * (u : ℝ) + ((1 : I) : ℝ) * (v : ℝ) = (v : ℝ)
  norm_num

private lemma interpI_mem_Icc {u v : I} (huv : u ≤ v) (s : I) :
    interpI u v s ∈ Set.Icc u v := by
  have huvR : (u : ℝ) ≤ (v : ℝ) := huv
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have hs1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
  constructor
  · change (u : ℝ) ≤ (1 - (s : ℝ)) * (u : ℝ) + (s : ℝ) * (v : ℝ)
    nlinarith [mul_nonneg hs1 (sub_nonneg.mpr huvR), mul_nonneg hs0 (sub_nonneg.mpr huvR)]
  · change (1 - (s : ℝ)) * (u : ℝ) + (s : ℝ) * (v : ℝ) ≤ (v : ℝ)
    nlinarith [mul_nonneg hs1 (sub_nonneg.mpr huvR), mul_nonneg hs0 (sub_nonneg.mpr huvR)]

private noncomputable def subPath {X : Type} [TopologicalSpace X] {a b : X}
    (γ : Path a b) (u v : I) : Path (γ u) (γ v) where
  toFun s := γ (interpI u v s)
  continuous_toFun := γ.continuous.comp (interpI u v).continuous
  source' := by
    change γ (interpI u v 0) = γ u
    rw [interpI_zero]
  target' := by
    change γ (interpI u v 1) = γ v
    rw [interpI_one]

private lemma contrTrans_eq_of_eq {Z : Space} (C : ContrOpen Z) (χ : Pi1 Z →* ℤˣ)
    {z z' : Z.carrier} (h : z' = z) (hz' : z' ∈ C.U) (hz : z ∈ C.U) :
    contrTrans C χ z' hz' = contrTrans C χ z hz := by
  subst h
  exact contrTrans_congr_path C χ

private lemma tw_liftPath_step (Z : Space) (χ : Pi1 Z →* ℤˣ) (C : ContrOpen Z)
    {z w : Z.carrier} (hz : z ∈ C.U) (hw : w ∈ C.U)
    (α : Path z w) (hα : ∀ t, α t ∈ C.U) (a : ℤˣ) :
    (twProj_isCoveringMap Z χ).liftPath α.toContinuousMap ⟨z, a⟩
      (by change α 0 = z; rw [α.source]) 1 =
      ⟨w, contrTrans C χ w hw * ((contrTrans C χ z hz)⁻¹ * a)⟩ := by
  classical
  let cov := twProj_isCoveringMap Z χ
  let ε : ℤˣ := (contrTrans C χ z hz)⁻¹ * a
  let Γ : C(I, TwistedPt Z χ) :=
    { toFun := fun t => sheetSection Z χ C ε ⟨α t, hα t⟩
      continuous_toFun := (sheetSection_continuous Z χ C ε).comp
        (Continuous.subtype_mk α.continuous hα) }
  have hΓ_lifts : (twProjMap Z χ) ∘ Γ = α.toContinuousMap := by
    ext t
    rfl
  have hΓ_zero : Γ 0 = (⟨z, a⟩ : TwistedPt Z χ) := by
    apply TwistedPt.ext
    · change α 0 = z
      exact α.source
    · change contrTrans C χ (α 0) (hα 0) * ε = a
      rw [contrTrans_eq_of_eq C χ α.source (hα 0) hz]
      dsimp only [ε]
      group
  have hΓ_eq : Γ = cov.liftPath α.toContinuousMap ⟨z, a⟩
      (by change α 0 = z; rw [α.source]) := by
    refine (cov.eq_liftPath_iff' _).mpr ⟨hΓ_lifts, hΓ_zero⟩
  have h1 := congrArg (fun g : C(I, TwistedPt Z χ) => g 1) hΓ_eq
  rw [← h1]
  apply TwistedPt.ext
  · change α 1 = w
    exact α.target
  · change contrTrans C χ (α 1) (hα 1) * ε =
      contrTrans C χ w hw * ((contrTrans C χ z hz)⁻¹ * a)
    have hcongr1 : contrTrans C χ (α 1) (hα 1) = contrTrans C χ w hw :=
      contrTrans_eq_of_eq C χ α.target (hα 1) hw
    rw [hcongr1]

private noncomputable def idPathI : Path (0 : I) 1 where
  toFun := fun t : I => t
  continuous_toFun := continuous_id
  source' := rfl
  target' := rfl

private noncomputable def interpPath (u v : I) : Path u v where
  toFun := interpI u v
  continuous_toFun := (interpI u v).continuous
  source' := interpI_zero u v
  target' := interpI_one u v

private noncomputable def reparamChain (τ : ℕ → I) (h0 : τ 0 = 0) :
    ∀ k : ℕ, Path (0 : I) (τ k)
| 0 => (Path.refl (0 : I)).cast rfl h0
| k + 1 => (reparamChain τ h0 k).trans (interpPath (τ k) (τ (k + 1)))

private noncomputable def concatSegs {X : Type} [TopologicalSpace X] {a b : X}
    (γ : Path a b) (τ : ℕ → I) :
    ∀ k : ℕ, Path (γ (τ 0)) (γ (τ k))
| 0 => Path.refl (γ (τ 0))
| k + 1 => (concatSegs γ τ k).trans (subPath γ (τ k) (τ (k + 1)))

private lemma reparamChain_apply {τ : ℕ → I} {h0 : τ 0 = 0} (k : ℕ) (t : I) :
    reparamChain τ h0 k t = reparamChain τ h0 k t := rfl

private lemma concatSegs_apply {X : Type} [TopologicalSpace X] {a b : X}
    (γ : Path a b) (τ : ℕ → I) (h0 : τ 0 = 0) :
    ∀ (k : ℕ) (t : I), concatSegs γ τ k t = γ (reparamChain τ h0 k t) := by
  intro k
  induction k with
  | zero =>
    intro t
    have hbase : concatSegs γ τ 0 t = γ (τ 0) := rfl
    have hrhs : reparamChain τ h0 0 t = (0 : I) := by
      simp [reparamChain]
    rw [hbase, hrhs]
    exact congrArg γ h0
  | succ k ih =>
    intro t
    simp only [concatSegs, reparamChain, Path.trans_apply, subPath, interpPath]
    split_ifs with h
    · exact ih _
    · rfl

private lemma pathChar_refl (Z : Space) (χ : Pi1 Z →* ℤˣ) (x : Z.carrier) :
    pathChar Z χ (Path.refl x) = 1 := by
  unfold pathChar loopClass
  have hloop : (Path.Homotopic.Quotient.mk (refPath Z x)).trans
      ((Path.Homotopic.Quotient.mk (Path.refl x)).trans
        (Path.Homotopic.Quotient.mk (refPath Z x).symm)) =
      Path.Homotopic.Quotient.refl Z.pt := by
    rw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.mk_symm]
    rw [Path.Homotopic.Quotient.refl_trans]
    rw [Path.Homotopic.Quotient.trans_symm]
  rw [hloop]
  change χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.refl Z.pt)) = 1
  rw [show FundamentalGroup.fromPath (Path.Homotopic.Quotient.refl Z.pt) = 1 from rfl]
  exact map_one χ

private lemma q_refl_symm {Z : Space} {x : Z.carrier} :
    (Path.Homotopic.Quotient.refl x).symm = Path.Homotopic.Quotient.refl x := by
  rw [← Path.Homotopic.Quotient.mk_refl]
  simp only [← Path.Homotopic.Quotient.mk_symm]
  rw [Path.refl_symm]

private lemma q_refl_cast_loop {Z : Space} {x y : Z.carrier} (hx : x = Z.pt) (hy : y = Z.pt)
    (Q : Path.Homotopic.Quotient Z.pt Z.pt) :
    ((Path.Homotopic.Quotient.refl Z.pt).cast rfl hx).trans
      ((Q.cast hx hy).trans
        (((Path.Homotopic.Quotient.refl Z.pt).cast rfl hy).symm)) = Q := by
  subst hx
  subst hy
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
  rw [Path.Homotopic.Quotient.refl_trans]
  rw [q_refl_symm]
  exact Path.Homotopic.Quotient.trans_refl Q

private lemma loopClass_eq_of_cast {Z : Space} {x y : Z.carrier} (p : Path x y)
    (Q : Path.Homotopic.Quotient Z.pt Z.pt) (hx : x = Z.pt) (hy : y = Z.pt)
    (hcast : Path.Homotopic.Quotient.mk p = Q.cast hx hy) :
    loopClass Z p = Q := by
  classical
  have hrefx : Path.Homotopic.Quotient.mk (refPath Z x) =
      (Path.Homotopic.Quotient.refl Z.pt).cast rfl hx := by
    simp only [refPath, dif_pos hx, Path.Homotopic.Quotient.mk_cast,
      Path.Homotopic.Quotient.mk_refl]
  have hrefy : Path.Homotopic.Quotient.mk (refPath Z y) =
      (Path.Homotopic.Quotient.refl Z.pt).cast rfl hy := by
    simp only [refPath, dif_pos hy, Path.Homotopic.Quotient.mk_cast,
      Path.Homotopic.Quotient.mk_refl]
  unfold loopClass
  rw [Path.Homotopic.Quotient.mk_symm]
  rw [hrefx, hrefy, hcast]
  exact q_refl_cast_loop hx hy Q

private lemma pathChar_concatSegs {Z : Space} (χ : Pi1 Z →* ℤˣ) (N : ℕ)
    (γ : Path Z.pt Z.pt) (τ : ℕ → I) (h0 : τ 0 = 0) (h1 : τ N = 1) :
    pathChar Z χ (concatSegs γ τ N) = pathChar Z χ γ := by
  have hF1 : reparamChain τ h0 N 1 = (1 : I) :=
    ((reparamChain τ h0 N).target).trans h1
  let rp : Path Z.pt Z.pt :=
    γ.reparam (fun t => reparamChain τ h0 N t) (reparamChain τ h0 N).continuous
      (reparamChain τ h0 N).source hF1
  have hhom : Path.Homotopic γ rp := ⟨Path.Homotopy.reparam γ _ _ _ _⟩
  have hmk_rp : Path.Homotopic.Quotient.mk rp = Path.Homotopic.Quotient.mk γ := by
    exact (Path.Homotopic.Quotient.eq.mpr hhom).symm
  let hx : γ (τ 0) = Z.pt := (congrArg γ h0).trans γ.source
  let hy : γ (τ N) = Z.pt := (congrArg γ h1).trans γ.target
  have hp_cast : Path.Homotopic.Quotient.mk (concatSegs γ τ N) =
      (Path.Homotopic.Quotient.mk γ).cast hx hy := by
    have hpath : concatSegs γ τ N = Path.cast rp hx hy := by
      ext t
      change concatSegs γ τ N t = γ (reparamChain τ h0 N t)
      exact concatSegs_apply γ τ h0 N t
    rw [hpath, Path.Homotopic.Quotient.mk_cast, hmk_rp]
  have hloop := loopClass_eq_of_cast (concatSegs γ τ N)
    (Path.Homotopic.Quotient.mk γ) hx hy hp_cast
  change χ (FundamentalGroup.fromPath (loopClass Z (concatSegs γ τ N))) =
    pathChar Z χ γ
  rw [hloop]
  exact (pathChar_loop_pt Z χ γ).symm

private lemma twMonodromy (Z : Space) (χ : Pi1 Z →* ℤˣ) (γ : Path Z.pt Z.pt) :
    (twProj_isCoveringMap Z χ).liftPath γ.toContinuousMap ⟨Z.pt, 1⟩
      (by change γ 0 = Z.pt; exact γ.source) 1 =
      ⟨Z.pt, χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))⟩ := by
  classical
  let cov := twProj_isCoveringMap Z χ
  let h0lift : γ.toContinuousMap 0 = twProjMap Z χ ⟨Z.pt, 1⟩ := by
    change γ 0 = Z.pt
    exact γ.source
  let Φ : C(I, TwistedPt Z χ) := cov.liftPath γ.toContinuousMap ⟨Z.pt, 1⟩ h0lift
  have hΦ_lifts : (twProjMap Z χ) ∘ Φ = γ.toContinuousMap :=
    cov.liftPath_lifts γ.toContinuousMap ⟨Z.pt, 1⟩ h0lift
  have hΦ_zero : Φ 0 = ⟨Z.pt, 1⟩ :=
    cov.liftPath_zero γ.toContinuousMap ⟨Z.pt, 1⟩ h0lift
  let Cfun : I → ContrOpen Z := fun t =>
    Classical.choose (exists_contrOpen Z isOpen_univ (z := γ t) (Set.mem_univ (γ t)))
  have hCfun_mem : ∀ t : I, γ t ∈ (Cfun t).U := fun t =>
    (Classical.choose_spec (exists_contrOpen Z isOpen_univ (z := γ t)
      (Set.mem_univ (γ t)))).1
  let covSet : I → Set I := fun t => γ ⁻¹' (Cfun t).U
  have hcov_open : ∀ t, IsOpen (covSet t) := fun t =>
    (Cfun t).isOpen.preimage γ.continuous
  have hcov_cover : (Set.univ : Set I) ⊆ ⋃ t : I, covSet t := by
    intro s _
    exact Set.mem_iUnion.mpr ⟨s, hCfun_mem s⟩
  obtain ⟨τ, hτ0, hτmono, ⟨N, hN⟩, hτsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hcov_open hcov_cover
  let idx : ℕ → I := fun n => Classical.choose (hτsub n)
  have hidx : ∀ n, Set.Icc (τ n) (τ (n + 1)) ⊆ covSet (idx n) :=
    fun n => Classical.choose_spec (hτsub n)
  have hτle : ∀ n, τ n ≤ τ (n + 1) := fun n => hτmono (Nat.le_succ n)
  let segC : ℕ → ContrOpen Z := fun n => Cfun (idx n)
  have hτn_mem : ∀ n, γ (τ n) ∈ (segC n).U := by
    intro n
    exact hidx n ⟨le_rfl, hτle n⟩
  have hτn1_mem : ∀ n, γ (τ (n + 1)) ∈ (segC n).U := by
    intro n
    exact hidx n ⟨hτle n, le_rfl⟩
  have hseg_mem : ∀ n, ∀ t : I, subPath γ (τ n) (τ (n + 1)) t ∈ (segC n).U := by
    intro n t
    exact hidx n (interpI_mem_Icc (hτle n) t)
  let liftU : ℕ → ℤˣ := fun k => Nat.rec (1 : ℤˣ)
    (fun n prev =>
      contrTrans (segC n) χ (γ (τ (n + 1))) (hτn1_mem n) *
        ((contrTrans (segC n) χ (γ (τ n)) (hτn_mem n))⁻¹ * prev)) k
  have hliftU_zero : liftU 0 = 1 := rfl
  have hliftU_succ : ∀ n, liftU (n + 1) =
      contrTrans (segC n) χ (γ (τ (n + 1))) (hτn1_mem n) *
        ((contrTrans (segC n) χ (γ (τ n)) (hτn_mem n))⁻¹ * liftU n) := fun n => rfl
  have hbase : Φ (τ 0) = ⟨γ (τ 0), liftU 0⟩ := by
    rw [hτ0]
    rw [hΦ_zero, hliftU_zero]
    apply TwistedPt.ext
    · exact γ.source.symm
    · rfl
  have hstep : ∀ k, Φ (τ k) = ⟨γ (τ k), liftU k⟩ →
      Φ (τ (k + 1)) = ⟨γ (τ (k + 1)), liftU (k + 1)⟩ := by
    intro k ih
    let C := segC k
    let u := τ k
    let v := τ (k + 1)
    let α := subPath γ u v
    have hα : ∀ t, α t ∈ C.U := hseg_mem k
    let R : C(I, TwistedPt Z χ) :=
      { toFun := fun s => Φ (interpI u v s)
        continuous_toFun := Φ.continuous.comp (interpI u v).continuous }
    have hR_lifts : (twProjMap Z χ) ∘ R = α.toContinuousMap := by
      ext s
      change twProjMap Z χ (Φ (interpI u v s)) = α s
      rw [show α s = γ (interpI u v s) from rfl]
      exact congr_fun hΦ_lifts (interpI u v s)
    have hR_zero : R 0 = (⟨γ (τ k), liftU k⟩ : TwistedPt Z χ) := by
      change Φ (interpI u v 0) = _
      rw [interpI_zero]
      exact ih
    have hα_start : α.toContinuousMap 0 = twProjMap Z χ ⟨γ (τ k), liftU k⟩ := by
      change α 0 = γ (τ k)
      exact α.source
    have hR_eq : R = cov.liftPath α.toContinuousMap ⟨γ (τ k), liftU k⟩ hα_start := by
      refine (cov.eq_liftPath_iff' _).mpr ⟨hR_lifts, hR_zero⟩
    have hR1 : R 1 = (cov.liftPath α.toContinuousMap ⟨γ (τ k), liftU k⟩ hα_start) 1 :=
      congrArg (fun g : C(I, TwistedPt Z χ) => g 1) hR_eq
    have hstep_lift' :
        (cov.liftPath α.toContinuousMap ⟨γ (τ k), liftU k⟩ hα_start) 1 =
        ⟨γ (τ (k + 1)), liftU (k + 1)⟩ := by
      have hraw := tw_liftPath_step (Z := Z) (χ := χ) (C := segC k)
        (z := γ (τ k)) (w := γ (τ (k + 1))) (hτn_mem k) (hτn1_mem k)
        α hα (liftU k)
      change (cov.liftPath α.toContinuousMap ⟨γ (τ k), liftU k⟩ hα_start) 1 =
        ⟨γ (τ (k + 1)), liftU (k + 1)⟩
      rw [hraw]
    calc Φ (τ (k + 1)) = R 1 := by
          change Φ (τ (k + 1)) = Φ (interpI u v 1)
          rw [interpI_one]
      _ = (cov.liftPath α.toContinuousMap ⟨γ (τ k), liftU k⟩ hα_start) 1 := hR1
      _ = ⟨γ (τ (k + 1)), liftU (k + 1)⟩ := hstep_lift'
  have hΦ_ind : ∀ k, Φ (τ k) = ⟨γ (τ k), liftU k⟩ := by
    intro k
    induction k with
    | zero => exact hbase
    | succ k ih => exact hstep k ih
  have hliftU_concat : ∀ k, liftU k = pathChar Z χ (concatSegs γ τ k) := by
    intro k
    induction k with
    | zero =>
      rw [hliftU_zero]
      exact (pathChar_refl Z χ (γ (τ 0))).symm
    | succ k ih =>
      rw [hliftU_succ k]
      have hstep_char : contrTrans (segC k) χ (γ (τ (k + 1))) (hτn1_mem k) =
          contrTrans (segC k) χ (γ (τ k)) (hτn_mem k) *
            pathChar Z χ (subPath γ (τ k) (τ (k + 1))) :=
        contrTrans_step (segC k) χ (hτn_mem k) (hτn1_mem k)
          (subPath γ (τ k) (τ (k + 1))) (hseg_mem k)
      rw [hstep_char]
      let T := contrTrans (segC k) χ (γ (τ k)) (hτn_mem k)
      let c := pathChar Z χ (subPath γ (τ k) (τ (k + 1)))
      calc (T * c) * (T⁻¹ * liftU k) = (T * T⁻¹) * (c * liftU k) := by ac_rfl
        _ = c * liftU k := by rw [mul_inv_cancel, one_mul]
        _ = c * pathChar Z χ (concatSegs γ τ k) := by rw [ih]
        _ = pathChar Z χ (concatSegs γ τ k) * c := mul_comm _ _
        _ = pathChar Z χ ((concatSegs γ τ k).trans
              (subPath γ (τ k) (τ (k + 1)))) := (pathChar_trans Z χ _ _).symm
        _ = pathChar Z χ (concatSegs γ τ (k + 1)) := rfl
  have hτN1 : τ N = 1 := hN N le_rfl
  have hconcat_eq : pathChar Z χ (concatSegs γ τ N) = pathChar Z χ γ :=
    pathChar_concatSegs χ N γ τ hτ0 hτN1
  have hliftN : liftU N = χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
    rw [hliftU_concat N, hconcat_eq, pathChar_loop_pt Z χ γ]
  have hΦ1 : Φ 1 = ⟨Z.pt, liftU N⟩ := by
    have hNφ := hΦ_ind N
    rw [hτN1] at hNφ
    rw [γ.target] at hNφ
    exact hNφ
  change Φ 1 = ⟨Z.pt, χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))⟩
  rw [hΦ1, hliftN]

private noncomputable def cb0 (n : ℕ) : closedBall (0 : Fin n → ℝ) 1 :=
  ⟨0, by rw [mem_closedBall_zero_iff]; simp⟩

private lemma closedBall_convex_combo_norm {n : ℕ} {u v : Fin n → ℝ}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (t : I) :
    ‖(1 - (t : ℝ)) • u + (t : ℝ) • v‖ ≤ 1 := by
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  calc ‖(1 - (t : ℝ)) • u + (t : ℝ) • v‖
      ≤ ‖(1 - (t : ℝ)) • u‖ + ‖(t : ℝ) • v‖ := norm_add_le _ _
    _ = (1 - (t : ℝ)) * ‖u‖ + (t : ℝ) * ‖v‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ht1, abs_of_nonneg ht0]
    _ ≤ (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 := by
          exact add_le_add (mul_le_mul_of_nonneg_left hu ht1)
            (mul_le_mul_of_nonneg_left hv ht0)
    _ = 1 := by ring

private lemma combo_dist_le {n : ℕ} (x y z : Fin n → ℝ) (t : I) :
    dist ((1 - (t : ℝ)) • y + (t : ℝ) • z) x ≤
      (1 - (t : ℝ)) * dist y x + (t : ℝ) * dist z x := by
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have hsub : (1 - (t : ℝ)) • y + (t : ℝ) • z - x =
      (1 - (t : ℝ)) • (y - x) + (t : ℝ) • (z - x) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [hsub]
  calc ‖(1 - (t : ℝ)) • (y - x) + (t : ℝ) • (z - x)‖
      ≤ ‖(1 - (t : ℝ)) • (y - x)‖ + ‖(t : ℝ) • (z - x)‖ := norm_add_le _ _
    _ = (1 - (t : ℝ)) * ‖y - x‖ + (t : ℝ) * ‖z - x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ht1, abs_of_nonneg ht0]

private lemma closedBall_contractible (n : ℕ) :
    ContractibleSpace (closedBall (0 : Fin n → ℝ) 1) := by
  rw [contractible_iff_id_nullhomotopic]
  let H : C(I × closedBall (0 : Fin n → ℝ) 1, closedBall (0 : Fin n → ℝ) 1) :=
    { toFun := fun p => ⟨(1 - (p.1 : ℝ)) • p.2.1, by
        rw [mem_closedBall_zero_iff]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr p.1.2.2)]
        have hx := mem_closedBall_zero_iff.mp p.2.2
        nlinarith [p.1.2.1, p.1.2.2, norm_nonneg p.2.1, hx]⟩
      continuous_toFun := Continuous.subtype_mk
        (f := fun p : I × closedBall (0 : Fin n → ℝ) 1 =>
          (1 - (p.1 : ℝ)) • p.2.1)
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp continuous_snd))
        (fun p => by
          rw [mem_closedBall_zero_iff]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr p.1.2.2)]
          have hx := mem_closedBall_zero_iff.mp p.2.2
          nlinarith [p.1.2.1, p.1.2.2, norm_nonneg p.2.1, hx]) }
  refine ⟨cb0 n, ⟨H, ?_, ?_⟩⟩
  · intro x
    apply Subtype.ext
    change (1 - ((0 : I) : ℝ)) • x.1 = x.1
    simp
  · intro x
    apply Subtype.ext
    change (1 - ((1 : I) : ℝ)) • x.1 = (0 : Fin n → ℝ)
    simp

private lemma closedBall_locallyPathConnected (n : ℕ) :
    LocallyPathConnectedSpace (closedBall (0 : Fin n → ℝ) 1) := by
  refine LocallyPathConnectedSpace.of_bases
    (p := fun (_x : closedBall (0 : Fin n → ℝ) 1) (ε : ℝ) => 0 < ε)
    (s := fun x ε => Metric.ball x ε) ?_ ?_
  · intro x
    exact Metric.nhds_basis_ball
  · intro x ε hε
    rw [isPathConnected_iff]
    refine ⟨⟨x, Metric.mem_ball_self hε⟩, ?_⟩
    intro y hy z hz
    have hy' : dist y.1 x.1 < ε := Metric.mem_ball.mp hy
    have hz' : dist z.1 x.1 < ε := Metric.mem_ball.mp hz
    let γ : Path y z :=
      { toFun := fun t : I =>
          ⟨(1 - (t : ℝ)) • y.1 + (t : ℝ) • z.1, by
            rw [mem_closedBall_zero_iff]
            exact closedBall_convex_combo_norm (mem_closedBall_zero_iff.mp y.2)
              (mem_closedBall_zero_iff.mp z.2) t⟩
        continuous_toFun := Continuous.subtype_mk
          (f := fun t : I =>
            (1 - (t : ℝ)) • y.1 + (t : ℝ) • z.1)
          (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
            (continuous_subtype_val.smul continuous_const))
          (fun t => by
            rw [mem_closedBall_zero_iff]
            exact closedBall_convex_combo_norm (mem_closedBall_zero_iff.mp y.2)
              (mem_closedBall_zero_iff.mp z.2) t)
        source' := by
          apply Subtype.ext
          change (1 - ((0 : I) : ℝ)) • y.1 + ((0 : I) : ℝ) • z.1 = y.1
          simp
        target' := by
          apply Subtype.ext
          change (1 - ((1 : I) : ℝ)) • y.1 + ((1 : I) : ℝ) • z.1 = z.1
          simp }
    refine ⟨γ, fun t => ?_⟩
    rw [Metric.mem_ball]
    have hdist : dist (γ t) x =
        dist ((1 - (t : ℝ)) • y.1 + (t : ℝ) • z.1) x.1 := rfl
    rw [hdist]
    have hle := combo_dist_le x.1 y.1 z.1 t
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have hlt : (1 - (t : ℝ)) * dist y.1 x.1 + (t : ℝ) * dist z.1 x.1 < ε := by
      by_cases h1 : (1 - (t : ℝ)) = 0
      · have ht : (t : ℝ) = 1 := by linarith
        rw [h1, zero_mul, ht, one_mul, zero_add]
        exact hz'
      · have h1pos : 0 < 1 - (t : ℝ) := lt_of_le_of_ne ht1 (Ne.symm h1)
        have hleft : (1 - (t : ℝ)) * dist y.1 x.1 < (1 - (t : ℝ)) * ε :=
          mul_lt_mul_of_pos_left hy' h1pos
        have hright : (t : ℝ) * dist z.1 x.1 ≤ (t : ℝ) * ε :=
          mul_le_mul_of_nonneg_left hz'.le ht0
        nlinarith
    exact hle.trans_lt hlt

private instance twistedPtT2Inst (Z : Space) (χ : Pi1 Z →* ℤˣ) :
    T2Space (TwistedPt Z χ) := twistedPt_t2 Z χ

private noncomputable def cellMapC (Z : Space) (n : ℕ)
    (i : RelCWComplex.cell (Set.univ : Set Z.carrier) n) :
    C(closedBall (0 : Fin n → ℝ) 1, Z.carrier) :=
  ⟨fun y => (RelCWComplex.map (C := (Set.univ : Set Z.carrier)) n i) y.1,
    continuousOn_iff_continuous_domRestrict.mp (RelCWComplex.continuousOn n i)⟩

private noncomputable def cellLiftData (Z : Space) (χ : Pi1 Z →* ℤˣ) (n : ℕ)
    (i : RelCWComplex.cell (Set.univ : Set Z.carrier) n) :
    { L : C(closedBall (0 : Fin n → ℝ) 1, TwistedPt Z χ) //
      L (cb0 n) = (⟨cellMapC Z n i (cb0 n), 1⟩ : TwistedPt Z χ) ∧
      (twProjMap Z χ) ∘ L = cellMapC Z n i } := by
  classical
  let cov := twProj_isCoveringMap Z χ
  haveI : ContractibleSpace (closedBall (0 : Fin n → ℝ) 1) := closedBall_contractible n
  haveI : SimplyConnectedSpace (closedBall (0 : Fin n → ℝ) 1) :=
    SimplyConnectedSpace.ofContractible _
  haveI : LocallyPathConnectedSpace (closedBall (0 : Fin n → ℝ) 1) :=
    closedBall_locallyPathConnected n
  have hex := cov.existsUnique_continuousMap_lifts (cellMapC Z n i) (cb0 n)
    (⟨cellMapC Z n i (cb0 n), 1⟩ : TwistedPt Z χ) rfl
  refine ⟨Classical.choose hex, ?_⟩
  exact (Classical.choose_spec hex).1

private noncomputable def cellLift (Z : Space) (χ : Pi1 Z →* ℤˣ) (n : ℕ)
    (i : RelCWComplex.cell (Set.univ : Set Z.carrier) n) :
    C(closedBall (0 : Fin n → ℝ) 1, TwistedPt Z χ) :=
  (cellLiftData Z χ n i).1

private lemma cellLift_zero (Z : Space) (χ : Pi1 Z →* ℤˣ) (n : ℕ)
    (i : RelCWComplex.cell (Set.univ : Set Z.carrier) n) :
    cellLift Z χ n i (cb0 n) = (⟨cellMapC Z n i (cb0 n), 1⟩ : TwistedPt Z χ) :=
  (cellLiftData Z χ n i).2.1

private lemma cellLift_q (Z : Space) (χ : Pi1 Z →* ℤˣ) (n : ℕ)
    (i : RelCWComplex.cell (Set.univ : Set Z.carrier) n) :
    (twProjMap Z χ) ∘ cellLift Z χ n i = cellMapC Z n i :=
  (cellLiftData Z χ n i).2.2

private lemma continuous_joint_smul_orbit {A : Type*} [TopologicalSpace A]
    {f : A → SInf} (hf : Continuous f) :
    Continuous (fun p : A × ℤˣ => p.2 • f p.1) := by
  classical
  haveI : DiscreteTopology ℤˣ := by infer_instance
  rw [continuous_def]
  intro O hO
  have hpre : (fun p : A × ℤˣ => p.2 • f p.1) ⁻¹' O =
      ⋃ u : ℤˣ, ((fun p : A × ℤˣ => p.1) ⁻¹'
        (f ⁻¹' ((fun x : SInf => u • x) ⁻¹' O))) ∩
        ((fun p : A × ℤˣ => p.2) ⁻¹' ({u} : Set ℤˣ)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · intro hp
      exact ⟨p.2, hp, rfl⟩
    · rintro ⟨u, hp, rfl⟩
      exact hp
  rw [hpre]
  refine isOpen_iUnion fun u => ?_
  have hOpenA : IsOpen (f ⁻¹' ((fun x : SInf => u • x) ⁻¹' O)) :=
    ((continuous_const_smul (u : ℤˣ)).isOpen_preimage O hO).preimage hf
  exact (hOpenA.preimage continuous_fst).inter
    ((isOpen_discrete ({u} : Set ℤˣ)).preimage continuous_snd)

private lemma continuous_on_cell_formula (Z : Space) (χ : Pi1 Z →* ℤˣ) (n : ℕ)
    (i : RelCWComplex.cell (Set.univ : Set Z.carrier) n)
    (β : C(closedBall (0 : Fin n → ℝ) 1, SInf))
    (g : {p : TwistedPt Z χ // twProjMap Z χ p ∈
      (RelCWComplex.closedCell (C := (Set.univ : Set Z.carrier)) n i :
        Set Z.carrier)} → SInf)
    (hg : ∀ (y : closedBall (0 : Fin n → ℝ) 1) (u : ℤˣ),
      g ⟨u • cellLift Z χ n i y, by
        change twProjMap Z χ (u • cellLift Z χ n i y) ∈
          (RelCWComplex.closedCell (C := (Set.univ : Set Z.carrier)) n i : Set Z.carrier)
        rw [show twProjMap Z χ (u • cellLift Z χ n i y) =
          twProjMap Z χ (cellLift Z χ n i y) from rfl]
        rw [show twProjMap Z χ (cellLift Z χ n i y) = cellMapC Z n i y from
          congr_fun (cellLift_q Z χ n i) y]
        exact ⟨y.1, y.2, rfl⟩⟩ = u • β y) :
    Continuous g := by
  classical
  haveI : CompactSpace (closedBall (0 : Fin n → ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Fin n → ℝ) 1)
  haveI : CompactSpace ℤˣ := by infer_instance
  haveI : DiscreteTopology ℤˣ := by infer_instance
  have hact : Continuous (fun yu : closedBall (0 : Fin n → ℝ) 1 × ℤˣ =>
      (yu.2 • cellLift Z χ n i yu.1 : TwistedPt Z χ)) := by
    rw [(sheet_basis Z χ).continuous_iff]
    rintro S ⟨C, ε, rfl⟩
    have hpre : (fun yu : closedBall (0 : Fin n → ℝ) 1 × ℤˣ =>
        (yu.2 • cellLift Z χ n i yu.1 : TwistedPt Z χ)) ⁻¹' Sheet Z χ C ε =
        ⋃ u : ℤˣ, ((fun yu : closedBall (0 : Fin n → ℝ) 1 × ℤˣ => yu.1) ⁻¹'
          ((cellLift Z χ n i) ⁻¹' ((fun p : TwistedPt Z χ => u • p) ⁻¹'
            Sheet Z χ C ε))) ∩
          ((fun yu : closedBall (0 : Fin n → ℝ) 1 × ℤˣ => yu.2) ⁻¹' ({u} : Set ℤˣ)) := by
      ext yu
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · intro hy
        exact ⟨yu.2, hy, rfl⟩
      · rintro ⟨u, hy, rfl⟩
        exact hy
    rw [hpre]
    refine isOpen_iUnion fun u => ?_
    have hOpenL : IsOpen ((cellLift Z χ n i) ⁻¹'
        ((fun p : TwistedPt Z χ => u • p) ⁻¹' Sheet Z χ C ε)) := by
      rw [twSmul_preimage_sheet]
      exact (sheet_basis Z χ).isOpen ⟨C, u⁻¹ * ε, rfl⟩ |>.preimage (cellLift Z χ n i).continuous
    exact (hOpenL.preimage continuous_fst).inter
      ((isOpen_discrete ({u} : Set ℤˣ)).preimage continuous_snd)
  let Φ : closedBall (0 : Fin n → ℝ) 1 × ℤˣ →
      {p : TwistedPt Z χ // twProjMap Z χ p ∈
        (RelCWComplex.closedCell (C := (Set.univ : Set Z.carrier)) n i :
          Set Z.carrier)} := fun yu =>
    ⟨yu.2 • cellLift Z χ n i yu.1, by
      change twProjMap Z χ (yu.2 • cellLift Z χ n i yu.1) ∈
        (RelCWComplex.closedCell (C := (Set.univ : Set Z.carrier)) n i : Set Z.carrier)
      rw [show twProjMap Z χ (yu.2 • cellLift Z χ n i yu.1) =
        twProjMap Z χ (cellLift Z χ n i yu.1) from rfl]
      rw [show twProjMap Z χ (cellLift Z χ n i yu.1) = cellMapC Z n i yu.1 from
        congr_fun (cellLift_q Z χ n i) yu.1]
      exact ⟨yu.1.1, yu.1.2, rfl⟩⟩
  have hΦ_cont : Continuous Φ := Continuous.subtype_mk hact _
  have hΦ_surj : Function.Surjective Φ := by
    intro p
    rcases p.2 with ⟨y, hy, hmap⟩
    let yb : closedBall (0 : Fin n → ℝ) 1 := ⟨y, hy⟩
    let u : ℤˣ := p.1.u * (cellLift Z χ n i yb).u⁻¹
    refine ⟨(yb, u), ?_⟩
    apply Subtype.ext
    apply TwistedPt.ext
    · change (cellLift Z χ n i yb).z = p.1.z
      have hq : twProjMap Z χ (cellLift Z χ n i yb) = cellMapC Z n i yb :=
        congr_fun (cellLift_q Z χ n i) yb
      change cellMapC Z n i yb = p.1.z at hmap
      exact hq.trans hmap
    · change u * (cellLift Z χ n i yb).u = p.1.u
      dsimp only [u]
      group
  have hquot : Topology.IsQuotientMap Φ :=
    Topology.IsQuotientMap.of_surjective_continuous hΦ_surj hΦ_cont
  rw [hquot.continuous_iff]
  have hcomp_eq : (g ∘ Φ) = fun yu : closedBall (0 : Fin n → ℝ) 1 × ℤˣ =>
      yu.2 • β yu.1 := by
    funext yu
    change g (Φ yu) = yu.2 • β yu.1
    exact hg yu.1 yu.2
  rw [hcomp_eq]
  exact continuous_joint_smul_orbit β.continuous

private lemma closedCell_subset_skel (Z : Space) (m n : ℕ) (hm : m ≤ n)
    (i : RelCWComplex.cell (Set.univ : Set Z.carrier) m) :
    (RelCWComplex.closedCell (C := (Set.univ : Set Z.carrier)) m i : Set Z.carrier) ⊆
      (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier) := by
  refine (RelCWComplex.closedCell_subset_skeleton (C := (Set.univ : Set Z.carrier)) m i).trans ?_
  exact RelCWComplex.skeleton_mono (C := (Set.univ : Set Z.carrier))
    (by exact_mod_cast hm)

private structure StageData (Z : Space) (χ : Pi1 Z →* ℤˣ) (n : ℕ) where
  val : (p : TwistedPt Z χ) →
    twProjMap Z χ p ∈ (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier) →
      SInf
  smul_val : ∀ (u : ℤˣ) (p : TwistedPt Z χ)
      (hp : twProjMap Z χ p ∈
        (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier)),
      val (u • p) (by
        change p.z ∈ (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier)
        exact hp) = u • val p hp
  cont_cell : ∀ (m : ℕ) (hm : m ≤ n)
      (i : RelCWComplex.cell (Set.univ : Set Z.carrier) m),
      Continuous (fun p : {p : TwistedPt Z χ // twProjMap Z χ p ∈
          (RelCWComplex.closedCell (C := (Set.univ : Set Z.carrier)) m i : Set Z.carrier)} =>
        val p.1 ((closedCell_subset_skel Z m n hm i) p.2))

private noncomputable def stageZero (Z : Space) (χ : Pi1 Z →* ℤˣ) :
    StageData Z χ 0 where
  val := fun p _ => p.u • e0
  smul_val := by
    intro u p hp
    have hp' : twProjMap Z χ (u • p) ∈
        (RelCWComplex.skeleton (Set.univ : Set Z.carrier) 0 : Set Z.carrier) := by
      change p.z ∈ (RelCWComplex.skeleton (Set.univ : Set Z.carrier) 0 : Set Z.carrier)
      exact hp
    change (u * p.u) • e0 = u • (p.u • e0)
    rw [mul_smul]
  cont_cell := by
    intro m hm i
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst m
    let β : C(closedBall (0 : Fin 0 → ℝ) 1, SInf) := ContinuousMap.const _ e0
    change Continuous (fun p : {p : TwistedPt Z χ // twProjMap Z χ p ∈
      (RelCWComplex.closedCell (C := (Set.univ : Set Z.carrier)) 0 i : Set Z.carrier)} =>
        p.1.u • e0)
    refine continuous_on_cell_formula Z χ 0 i β (fun p => p.1.u • e0) ?_
    intro y u
    change (u • cellLift Z χ 0 i y).u • e0 = u • e0
    have hy : y = cb0 0 := by
      apply Subtype.ext
      funext k
      exact Fin.elim0 k
    subst y
    rw [TwistedPt.smul_u, cellLift_zero Z χ 0 i]
    change (u * 1) • e0 = u • e0
    rw [mul_one]

private noncomputable def sphereToClosedBall (m : ℕ) :
    C(sphere (0 : Fin m → ℝ) 1, closedBall (0 : Fin m → ℝ) 1) :=
  ⟨fun y => ⟨y.1, Metric.sphere_subset_closedBall y.2⟩,
    Continuous.subtype_mk (f := fun y : sphere (0 : Fin m → ℝ) 1 => y.1)
      continuous_subtype_val (fun y => Metric.sphere_subset_closedBall y.2)⟩

private lemma sphere_cellLift_mem_skel (Z : Space) (χ : Pi1 Z →* ℤˣ) (n : ℕ)
    (i : RelCWComplex.cell (Set.univ : Set Z.carrier) (n + 1))
    (y : sphere (0 : Fin (n + 1) → ℝ) 1) :
    twProjMap Z χ (cellLift Z χ (n + 1) i (sphereToClosedBall (n + 1) y)) ∈
      (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier) := by
  have hq := congr_fun (cellLift_q Z χ (n + 1) i) (sphereToClosedBall (n + 1) y)
  change twProjMap Z χ (cellLift Z χ (n + 1) i (sphereToClosedBall (n + 1) y)) =
    cellMapC Z (n + 1) i (sphereToClosedBall (n + 1) y) at hq
  rw [hq]
  have hfront : cellMapC Z (n + 1) i (sphereToClosedBall (n + 1) y) ∈
      (RelCWComplex.cellFrontier (C := (Set.univ : Set Z.carrier)) (n + 1) i :
        Set Z.carrier) :=
    ⟨y.1, y.2, rfl⟩
  exact RelCWComplex.cellFrontier_subset_skeleton (C := (Set.univ : Set Z.carrier)) n i hfront

private noncomputable def boundaryFun (Z : Space) (χ : Pi1 Z →* ℤˣ) (n : ℕ)
    (S : StageData Z χ n) (i : RelCWComplex.cell (Set.univ : Set Z.carrier) (n + 1))
    (y : sphere (0 : Fin (n + 1) → ℝ) 1) : SInf :=
  S.val (cellLift Z χ (n + 1) i (sphereToClosedBall (n + 1) y))
    (sphere_cellLift_mem_skel Z χ n i y)

private lemma boundaryFun_continuous (Z : Space) (χ : Pi1 Z →* ℤˣ) (n : ℕ)
    (S : StageData Z χ n) (i : RelCWComplex.cell (Set.univ : Set Z.carrier) (n + 1)) :
    Continuous (boundaryFun Z χ n S i) := by
  classical
  let φ : C(sphere (0 : Fin (n + 1) → ℝ) 1, Z.carrier) :=
    (cellMapC Z (n + 1) i).comp (sphereToClosedBall (n + 1))
  obtain ⟨J, hJ⟩ := CWComplex.cellFrontier_subset_finite_closedCell (C :=
    (Set.univ : Set Z.carrier)) (n + 1) i
  let P : ∀ m : ℕ, RelCWComplex.cell (Set.univ : Set Z.carrier) m →
      Set (sphere (0 : Fin (n + 1) → ℝ) 1) :=
    fun m j => φ ⁻¹' (RelCWComplex.closedCell (C := (Set.univ : Set Z.carrier)) m j :
      Set Z.carrier)
  have hP_closed : ∀ m j, IsClosed (P m j) := fun m j =>
    (RelCWComplex.isClosed_closedCell (C := (Set.univ : Set Z.carrier)) (n := m) (i := j)).preimage
      φ.continuous
  have hP_contOn : ∀ m (hm : m < n + 1) (j : RelCWComplex.cell (Set.univ : Set Z.carrier) m),
      ContinuousOn (boundaryFun Z χ n S i) (P m j) := by
    intro m hm j
    have hmle : m ≤ n := Nat.lt_succ_iff.mp hm
    let liftP : P m j → {p : TwistedPt Z χ // twProjMap Z χ p ∈
        (RelCWComplex.closedCell (C := (Set.univ : Set Z.carrier)) m j : Set Z.carrier)} :=
      fun y => ⟨cellLift Z χ (n + 1) i (sphereToClosedBall (n + 1) y.1), by
        have hq := congr_fun (cellLift_q Z χ (n + 1) i) (sphereToClosedBall (n + 1) y.1)
        change twProjMap Z χ (cellLift Z χ (n + 1) i (sphereToClosedBall (n + 1) y.1)) =
          cellMapC Z (n + 1) i (sphereToClosedBall (n + 1) y.1) at hq
        rw [hq]
        change cellMapC Z (n + 1) i (sphereToClosedBall (n + 1) y.1) ∈
          (RelCWComplex.closedCell (C := (Set.univ : Set Z.carrier)) m j : Set Z.carrier)
        exact y.2⟩
    have hlift_cont : Continuous liftP :=
      Continuous.subtype_mk
        ((cellLift Z χ (n + 1) i).continuous.comp
          ((sphereToClosedBall (n + 1)).continuous.comp continuous_subtype_val))
        (fun y => by
          change twProjMap Z χ (cellLift Z χ (n + 1) i (sphereToClosedBall (n + 1) y.1)) ∈
            (RelCWComplex.closedCell (C := (Set.univ : Set Z.carrier)) m j : Set Z.carrier)
          have hq := congr_fun (cellLift_q Z χ (n + 1) i) (sphereToClosedBall (n + 1) y.1)
          change twProjMap Z χ (cellLift Z χ (n + 1) i (sphereToClosedBall (n + 1) y.1)) =
            cellMapC Z (n + 1) i (sphereToClosedBall (n + 1) y.1) at hq
          rw [hq]
          exact y.2)
    have hcomp : Continuous (fun y : P m j => boundaryFun Z χ n S i y.1) := by
      have h := (S.cont_cell m hmle j).comp hlift_cont
      refine h.congr (fun y => ?_)
      rfl
    rw [continuousOn_iff_continuous_restrict]
    exact hcomp
  let Q : ℕ → Set (sphere (0 : Fin (n + 1) → ℝ) 1) :=
    fun m => ⋃ j ∈ J m, P m j
  have hQ_closed : ∀ m, IsClosed (Q m) := fun m =>
    isClosed_biUnion_finset (fun j _ => hP_closed m j)
  have hQ_contOn : ∀ m (hm : m < n + 1), ContinuousOn (boundaryFun Z χ n S i) (Q m) := by
    intro m hm
    refine continuousOn_biUnion_finset_of_isClosed (J m) ?_ ?_
    · intro j _
      exact hP_closed m j
    · intro j _
      exact hP_contOn m hm j
  have hrange_contOn : ContinuousOn (boundaryFun Z χ n S i)
      (⋃ m ∈ Finset.range (n + 1), Q m) := by
    refine continuousOn_biUnion_finset_of_isClosed (Finset.range (n + 1)) ?_ ?_
    · intro m hm
      exact hQ_closed m
    · intro m hm
      have hmlt : m < n + 1 := Finset.mem_range.mp hm
      exact hQ_contOn m hmlt
  have hcover : (Set.univ : Set (sphere (0 : Fin (n + 1) → ℝ) 1)) ⊆
      ⋃ m ∈ Finset.range (n + 1), Q m := by
    intro y _
    have hmem : φ y ∈ (⋃ m, ⋃ (_ : m < n + 1), ⋃ j ∈ J m,
        (RelCWComplex.closedCell (C := (Set.univ : Set Z.carrier)) m j : Set Z.carrier)) := by
      have hyfront : φ y ∈ (RelCWComplex.cellFrontier (C := (Set.univ : Set Z.carrier))
          (n + 1) i : Set Z.carrier) := ⟨y.1, y.2, rfl⟩
      exact hJ hyfront
    simp only [Set.mem_iUnion, exists_prop] at hmem
    rcases hmem with ⟨m, hm, j, hj, hmemj⟩
    rw [Set.mem_iUnion]
    refine ⟨m, ?_⟩
    rw [Set.mem_iUnion]
    refine ⟨Finset.mem_range.mpr hm, ?_⟩
    rw [Set.mem_iUnion]
    refine ⟨j, ?_⟩
    rw [Set.mem_iUnion]
    exact ⟨hj, hmemj⟩
  have hunion_eq : (⋃ m ∈ Finset.range (n + 1), Q m) = Set.univ :=
    Set.Subset.antisymm (Set.subset_univ _) hcover
  have hOn_univ : ContinuousOn (boundaryFun Z χ n S i) (Set.univ : Set _) := by
    rw [← hunion_eq]
    exact hrange_contOn
  exact continuousOn_univ.mp hOn_univ

private noncomputable def boundaryMap (Z : Space) (χ : Pi1 Z →* ℤˣ) (n : ℕ)
    (S : StageData Z χ n) (i : RelCWComplex.cell (Set.univ : Set Z.carrier) (n + 1)) :
    C(sphere (0 : Fin (n + 1) → ℝ) 1, SInf) :=
  ⟨boundaryFun Z χ n S i, boundaryFun_continuous Z χ n S i⟩

private noncomputable def cellExtensionData (Z : Space) (χ : Pi1 Z →* ℤˣ) (n : ℕ)
    (S : StageData Z χ n) (i : RelCWComplex.cell (Set.univ : Set Z.carrier) (n + 1)) :
    { β : C(closedBall (0 : Fin (n + 1) → ℝ) 1, SInf) //
      ∀ (x : Fin (n + 1) → ℝ) (hx : x ∈ sphere (0 : Fin (n + 1) → ℝ) 1),
        β ⟨x, Metric.sphere_subset_closedBall hx⟩ = boundaryMap Z χ n S i ⟨x, hx⟩ } := by
  have hpos : 0 < n + 1 := Nat.succ_pos n
  exact let hex := SInf.exists_continuousOn_closedBall_extension hpos (boundaryMap Z χ n S i)
    ⟨Classical.choose hex, Classical.choose_spec hex⟩

private noncomputable def cellBeta (Z : Space) (χ : Pi1 Z →* ℤˣ) (n : ℕ)
    (S : StageData Z χ n) (i : RelCWComplex.cell (Set.univ : Set Z.carrier) (n + 1)) :
    C(closedBall (0 : Fin (n + 1) → ℝ) 1, SInf) :=
  (cellExtensionData Z χ n S i).1

private lemma cellBeta_sphere (Z : Space) (χ : Pi1 Z →* ℤˣ) (n : ℕ)
    (S : StageData Z χ n) (i : RelCWComplex.cell (Set.univ : Set Z.carrier) (n + 1))
    (x : Fin (n + 1) → ℝ) (hx : x ∈ sphere (0 : Fin (n + 1) → ℝ) 1) :
    cellBeta Z χ n S i ⟨x, Metric.sphere_subset_closedBall hx⟩ =
      boundaryMap Z χ n S i ⟨x, hx⟩ :=
  (cellExtensionData Z χ n S i).2 x hx

private lemma closedBall_ball_or_sphere {m : ℕ} (y : closedBall (0 : Fin m → ℝ) 1) :
    y.1 ∈ ball (0 : Fin m → ℝ) 1 ∨ y.1 ∈ sphere (0 : Fin m → ℝ) 1 := by
  have hle : ‖y.1‖ ≤ 1 := mem_closedBall_zero_iff.mp y.2
  by_cases hlt : ‖y.1‖ < 1
  · left
    rw [mem_ball_zero_iff]
    exact hlt
  · right
    rw [mem_sphere_zero_iff_norm]
    exact le_antisymm hle (le_of_not_gt hlt)

private lemma exists_cell_of_mem_skel_succ (Z : Space) (n : ℕ) {z : Z.carrier}
    (hz : z ∈ (RelCWComplex.skeleton (Set.univ : Set Z.carrier) (n + 1) : Set Z.carrier))
    (hnot : z ∉ (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier)) :
    ∃ i : RelCWComplex.cell (Set.univ : Set Z.carrier) (n + 1),
      z ∈ (RelCWComplex.closedCell (C := (Set.univ : Set Z.carrier)) (n + 1) i :
        Set Z.carrier) := by
  have hunion := RelCWComplex.skeleton_union_iUnion_closedCell_eq_skeleton_succ
    (C := (Set.univ : Set Z.carrier)) n
  have hz' : z ∈ (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier) ∪
      ⋃ j, (RelCWComplex.closedCell (C := (Set.univ : Set Z.carrier)) (n + 1) j :
        Set Z.carrier) := by
    rw [hunion]
    simpa using hz
  rcases hz' with hprev | hcell
  · exact absurd hprev hnot
  · simpa only [Set.mem_iUnion] using hcell

private lemma exists_openCell_of_closedCell_not_skel (Z : Space) (n : ℕ)
    (i : RelCWComplex.cell (Set.univ : Set Z.carrier) (n + 1)) {z : Z.carrier}
    (hcell : z ∈ (RelCWComplex.closedCell (C := (Set.univ : Set Z.carrier)) (n + 1) i :
      Set Z.carrier))
    (hnot : z ∉ (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier)) :
    z ∈ (RelCWComplex.openCell (C := (Set.univ : Set Z.carrier)) (n + 1) i :
      Set Z.carrier) := by
  have hunion := RelCWComplex.cellFrontier_union_openCell_eq_closedCell
    (C := (Set.univ : Set Z.carrier)) (n + 1) i
  have hz : z ∈ (RelCWComplex.cellFrontier (C := (Set.univ : Set Z.carrier)) (n + 1) i :
      Set Z.carrier) ∪
      (RelCWComplex.openCell (C := (Set.univ : Set Z.carrier)) (n + 1) i : Set Z.carrier) := by
    rw [hunion]
    exact hcell
  rcases hz with hf | ho
  · exact absurd (RelCWComplex.cellFrontier_subset_skeleton (C := (Set.univ : Set Z.carrier))
      n i hf) hnot
  · exact ho

private structure ExtCellData (Z : Space) (n : ℕ) (z : Z.carrier) where
  i : RelCWComplex.cell (Set.univ : Set Z.carrier) (n + 1)
  y : closedBall (0 : Fin (n + 1) → ℝ) 1
  hy_ball : y.1 ∈ ball (0 : Fin (n + 1) → ℝ) 1
  hmap : cellMapC Z (n + 1) i y = z

private noncomputable def extCellData (Z : Space) (n : ℕ) (z : Z.carrier)
    (hz : z ∈ (RelCWComplex.skeleton (Set.univ : Set Z.carrier) (n + 1) : Set Z.carrier))
    (hnot : z ∉ (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier)) :
    ExtCellData Z n z := by
  classical
  let hex := exists_cell_of_mem_skel_succ Z n hz hnot
  let i := Classical.choose hex
  have hcell : z ∈ (RelCWComplex.closedCell (C := (Set.univ : Set Z.carrier)) (n + 1) i :
      Set Z.carrier) := Classical.choose_spec hex
  have hopen := exists_openCell_of_closedCell_not_skel Z n i hcell hnot
  have hyball : (Classical.choose hopen : Fin (n + 1) → ℝ) ∈
      ball (0 : Fin (n + 1) → ℝ) 1 := (Classical.choose_spec hopen).1
  have hmap : RelCWComplex.map (C := (Set.univ : Set Z.carrier)) (n + 1) i
      (Classical.choose hopen) = z := (Classical.choose_spec hopen).2
  refine ⟨i, ⟨Classical.choose hopen, Metric.ball_subset_closedBall hyball⟩, hyball, ?_⟩
  exact hmap

private lemma extCellData_smul_eq (Z : Space) (χ : Pi1 Z →* ℤˣ) (n : ℕ)
    (p : TwistedPt Z χ) {hz hnot} :
    let D := extCellData Z n p.z hz hnot
    let u := p.u * (cellLift Z χ (n + 1) D.i D.y).u⁻¹
    p = u • cellLift Z χ (n + 1) D.i D.y := by
  intro D u
  apply TwistedPt.ext
  · have hq := congr_fun (cellLift_q Z χ (n + 1) D.i) D.y
    change twProjMap Z χ (cellLift Z χ (n + 1) D.i D.y) =
      cellMapC Z (n + 1) D.i D.y at hq
    change p.z = (cellLift Z χ (n + 1) D.i D.y).z
    exact D.hmap.symm.trans hq.symm
  · change p.u = u * (cellLift Z χ (n + 1) D.i D.y).u
    dsimp only [u]
    group

private noncomputable def stageStepVal (Z : Space) (χ : Pi1 Z →* ℤˣ) (n : ℕ)
    (S : StageData Z χ n) (p : TwistedPt Z χ)
    (hp : twProjMap Z χ p ∈
      (RelCWComplex.skeleton (Set.univ : Set Z.carrier) (n + 1) : Set Z.carrier)) : SInf := by
  classical
  by_cases hprev : twProjMap Z χ p ∈
      (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier)
  · exact S.val p hprev
  · let D := extCellData Z n p.z hp hprev
    let u := p.u * (cellLift Z χ (n + 1) D.i D.y).u⁻¹
    exact u • cellBeta Z χ n S D.i D.y

private lemma stageStepVal_of_mem (Z : Space) (χ : Pi1 Z →* ℤˣ) (n : ℕ)
    (S : StageData Z χ n) (p : TwistedPt Z χ)
    (hp : twProjMap Z χ p ∈
      (RelCWComplex.skeleton (Set.univ : Set Z.carrier) (n + 1) : Set Z.carrier))
    (hprev : twProjMap Z χ p ∈
      (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier)) :
    stageStepVal Z χ n S p hp = S.val p hprev := by
  classical
  unfold stageStepVal
  rw [dif_pos hprev]

private lemma stageStepVal_on_cell (Z : Space) (χ : Pi1 Z →* ℤˣ) (n : ℕ)
    (S : StageData Z χ n) (i : RelCWComplex.cell (Set.univ : Set Z.carrier) (n + 1))
    (y : closedBall (0 : Fin (n + 1) → ℝ) 1) (u : ℤˣ)
    (hp : twProjMap Z χ (u • cellLift Z χ (n + 1) i y) ∈
      (RelCWComplex.skeleton (Set.univ : Set Z.carrier) (n + 1) : Set Z.carrier)) :
    stageStepVal Z χ n S (u • cellLift Z χ (n + 1) i y) hp =
      u • cellBeta Z χ n S i y := by
  classical
  let L := cellLift Z χ (n + 1) i y
  have hqL : twProjMap Z χ L = cellMapC Z (n + 1) i y :=
    congr_fun (cellLift_q Z χ (n + 1) i) y
  have hq : twProjMap Z χ (u • L) = cellMapC Z (n + 1) i y := hqL
  by_cases hm : cellMapC Z (n + 1) i y ∈
      (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier)
  · have hprevp : twProjMap Z χ (u • L) ∈
        (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier) := by
      rwa [hq]
    rw [stageStepVal_of_mem Z χ n S (u • L) hp hprevp]
    have hpL : twProjMap Z χ L ∈
        (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier) := by
      rwa [hqL]
    have hsm : S.val (u • L) hprevp = u • S.val L hpL := S.smul_val u L hpL
    rw [hsm]
    congr 1
    have hy_mem : y.1 ∈ sphere (0 : Fin (n + 1) → ℝ) 1 := by
      rcases closedBall_ball_or_sphere y with hyb | hys
      · exfalso
        have hopen : cellMapC Z (n + 1) i y ∈
            (RelCWComplex.openCell (C := (Set.univ : Set Z.carrier)) (n + 1) i :
              Set Z.carrier) := ⟨y.1, hyb, rfl⟩
        have hdisj := RelCWComplex.disjoint_skeleton_openCell
          (C := (Set.univ : Set Z.carrier)) (j := i) (n := (n : ℕ∞)) (m := n + 1)
          (by exact_mod_cast Nat.lt_succ_self n)
        exact Set.disjoint_left.mp hdisj hm hopen
      · exact hys
    have hbeta : cellBeta Z χ n S i y = S.val L hpL := by
      have hyeq : y = (⟨y.1, Metric.sphere_subset_closedBall hy_mem⟩ :
          closedBall (0 : Fin (n + 1) → ℝ) 1) := Subtype.ext rfl
      rw [hyeq, cellBeta_sphere Z χ n S i y.1 hy_mem]
      change S.val (cellLift Z χ (n + 1) i
          (sphereToClosedBall (n + 1) ⟨y.1, hy_mem⟩))
          (sphere_cellLift_mem_skel Z χ n i ⟨y.1, hy_mem⟩) =
        S.val L hpL
      rfl
    exact hbeta.symm
  · have hnotp : twProjMap Z χ (u • L) ∉
        (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier) := by
      rwa [hq]
    let D := extCellData Z n (u • L).z hp hnotp
    have hD_i : D.i = i := by
      by_contra hne
      have hneSigma : (⟨n + 1, D.i⟩ : Σ m,
          RelCWComplex.cell (Set.univ : Set Z.carrier) m) ≠ ⟨n + 1, i⟩ := by
        intro h
        exact hne (eq_of_heq (Sigma.mk.inj h).2)
      have hdisj := RelCWComplex.disjoint_openCell_of_ne
        (C := (Set.univ : Set Z.carrier)) hneSigma
      have hy_ball : y.1 ∈ ball (0 : Fin (n + 1) → ℝ) 1 := by
        rcases closedBall_ball_or_sphere y with hyb | hys
        · exact hyb
        · exfalso
          apply hm
          have hfront : cellMapC Z (n + 1) i y ∈
              (RelCWComplex.cellFrontier (C := (Set.univ : Set Z.carrier)) (n + 1) i :
                Set Z.carrier) := ⟨y.1, hys, rfl⟩
          exact RelCWComplex.cellFrontier_subset_skeleton (C :=
            (Set.univ : Set Z.carrier)) n i hfront
      have hDopen : (u • L).z ∈
          (RelCWComplex.openCell (C := (Set.univ : Set Z.carrier)) (n + 1) D.i :
            Set Z.carrier) := ⟨D.y.1, D.hy_ball, D.hmap⟩
      have hiopen : (u • L).z ∈
          (RelCWComplex.openCell (C := (Set.univ : Set Z.carrier)) (n + 1) i :
            Set Z.carrier) := by
        refine ⟨y.1, hy_ball, ?_⟩
        change (RelCWComplex.map (C := (Set.univ : Set Z.carrier)) (n + 1) i) y.1 =
          (u • L).z
        exact hqL.symm
      exact Set.disjoint_left.mp hdisj hDopen hiopen
    have hDy : D.y = y := by
      have hmapEq : (RelCWComplex.map (C := (Set.univ : Set Z.carrier)) (n + 1) i) D.y.1 =
          (RelCWComplex.map (C := (Set.univ : Set Z.carrier)) (n + 1) i) y.1 := by
        have h1 : (RelCWComplex.map (C := (Set.univ : Set Z.carrier)) (n + 1) i) D.y.1 =
            (u • L).z := by
          rw [← hD_i]
          exact D.hmap
        have h2 : (RelCWComplex.map (C := (Set.univ : Set Z.carrier)) (n + 1) i) y.1 =
            (u • L).z := hqL.symm
        exact h1.trans h2.symm
      have hsourceD : D.y.1 ∈ (RelCWComplex.map (C := (Set.univ : Set Z.carrier))
          (n + 1) i).source := by
        rw [RelCWComplex.source_eq]
        exact D.hy_ball
      have hsourceY : y.1 ∈ (RelCWComplex.map (C := (Set.univ : Set Z.carrier))
          (n + 1) i).source := by
        rw [RelCWComplex.source_eq]
        have hy_ball : y.1 ∈ ball (0 : Fin (n + 1) → ℝ) 1 := by
          rcases closedBall_ball_or_sphere y with hyb | hys
          · exact hyb
          · exfalso
            apply hm
            have hfront : cellMapC Z (n + 1) i y ∈
                (RelCWComplex.cellFrontier (C := (Set.univ : Set Z.carrier)) (n + 1) i :
                  Set Z.carrier) := ⟨y.1, hys, rfl⟩
            exact RelCWComplex.cellFrontier_subset_skeleton (C :=
              (Set.univ : Set Z.carrier)) n i hfront
        exact hy_ball
      exact Subtype.ext ((RelCWComplex.map (C := (Set.univ : Set Z.carrier))
        (n + 1) i).injOn hsourceD hsourceY hmapEq)
    have hu_eq : (u • L).u * (cellLift Z χ (n + 1) i y).u⁻¹ = u := by
      change (u * (cellLift Z χ (n + 1) i y).u) *
        (cellLift Z χ (n + 1) i y).u⁻¹ = u
      group
    unfold stageStepVal
    rw [dif_neg hnotp]
    dsimp only
    change ((u • L).u * (cellLift Z χ (n + 1) D.i D.y).u⁻¹) •
      cellBeta Z χ n S D.i D.y = u • cellBeta Z χ n S i y
    rw [hD_i, hDy]
    change ((u • L).u * (cellLift Z χ (n + 1) i y).u⁻¹) •
      cellBeta Z χ n S i y = u • cellBeta Z χ n S i y
    rw [hu_eq]

private lemma stageStepVal_smul (Z : Space) (χ : Pi1 Z →* ℤˣ) (n : ℕ)
    (S : StageData Z χ n) (u : ℤˣ) (p : TwistedPt Z χ)
    (hp : twProjMap Z χ p ∈
      (RelCWComplex.skeleton (Set.univ : Set Z.carrier) (n + 1) : Set Z.carrier)) :
    stageStepVal Z χ n S (u • p)
      (by change p.z ∈
          (RelCWComplex.skeleton (Set.univ : Set Z.carrier) (n + 1) : Set Z.carrier); exact hp) =
        u • stageStepVal Z χ n S p hp := by
  classical
  by_cases hprev : twProjMap Z χ p ∈
      (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier)
  · have hprev' : twProjMap Z χ (u • p) ∈
        (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier) := by
      change p.z ∈ (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier)
      exact hprev
    have hp' : twProjMap Z χ (u • p) ∈
        (RelCWComplex.skeleton (Set.univ : Set Z.carrier) (n + 1) : Set Z.carrier) := by
      change p.z ∈
        (RelCWComplex.skeleton (Set.univ : Set Z.carrier) (n + 1) : Set Z.carrier)
      exact hp
    rw [stageStepVal_of_mem Z χ n S (u • p) hp' hprev',
      stageStepVal_of_mem Z χ n S p hp hprev]
    exact S.smul_val u p hprev
  · have hnot' : twProjMap Z χ (u • p) ∉
        (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier) := by
      change p.z ∉ (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier)
      exact hprev
    let D := extCellData Z n p.z hp hprev
    have hp' : twProjMap Z χ (u • p) ∈
        (RelCWComplex.skeleton (Set.univ : Set Z.carrier) (n + 1) : Set Z.carrier) := by
      change p.z ∈
        (RelCWComplex.skeleton (Set.univ : Set Z.carrier) (n + 1) : Set Z.carrier)
      exact hp
    unfold stageStepVal
    rw [dif_neg hprev, dif_neg hnot']
    dsimp only
    change ((u • p).u * (cellLift Z χ (n + 1) D.i D.y).u⁻¹) •
        cellBeta Z χ n S D.i D.y =
      u • ((p.u * (cellLift Z χ (n + 1) D.i D.y).u⁻¹) •
        cellBeta Z χ n S D.i D.y)
    rw [← mul_smul]
    congr 1
    change (u * p.u) * (cellLift Z χ (n + 1) D.i D.y).u⁻¹ =
      u * (p.u * (cellLift Z χ (n + 1) D.i D.y).u⁻¹)
    rw [mul_assoc]

private noncomputable def stageStep (Z : Space) (χ : Pi1 Z →* ℤˣ) (n : ℕ)
    (S : StageData Z χ n) : StageData Z χ (n + 1) where
  val := fun p hp => stageStepVal Z χ n S p hp
  smul_val := by
    intro u p hp
    exact stageStepVal_smul Z χ n S u p hp
  cont_cell := by
    intro m hm i
    by_cases hmn : m = n + 1
    · subst m
      let β := cellBeta Z χ n S i
      let g : {p : TwistedPt Z χ // twProjMap Z χ p ∈
          (RelCWComplex.closedCell (C := (Set.univ : Set Z.carrier)) (n + 1) i :
            Set Z.carrier)} → SInf :=
        fun p => stageStepVal Z χ n S p.1
          ((closedCell_subset_skel Z (n + 1) (n + 1) le_rfl i) p.2)
      change Continuous g
      refine continuous_on_cell_formula Z χ (n + 1) i β g ?_
      intro y u
      have hp : twProjMap Z χ (u • cellLift Z χ (n + 1) i y) ∈
          (RelCWComplex.skeleton (Set.univ : Set Z.carrier) (n + 1) : Set Z.carrier) := by
        have hqL := congr_fun (cellLift_q Z χ (n + 1) i) y
        change twProjMap Z χ (cellLift Z χ (n + 1) i y) = cellMapC Z (n + 1) i y at hqL
        rw [show twProjMap Z χ (u • cellLift Z χ (n + 1) i y) =
          cellMapC Z (n + 1) i y from hqL]
        exact (closedCell_subset_skel Z (n + 1) (n + 1) le_rfl i)
          ⟨y.1, y.2, rfl⟩
      exact stageStepVal_on_cell Z χ n S i y u hp
    · have hmle : m ≤ n := by omega
      refine Continuous.congr (S.cont_cell m hmle i) (fun p => ?_)
      exact (stageStepVal_of_mem Z χ n S p.1
        ((closedCell_subset_skel Z m (n + 1) hm i) p.2)
        ((closedCell_subset_skel Z m n hmle i) p.2)).symm

private noncomputable def stage (Z : Space) (χ : Pi1 Z →* ℤˣ) :
    (n : ℕ) → StageData Z χ n
| 0 => stageZero Z χ
| n + 1 => stageStep Z χ n (stage Z χ n)

private lemma skel_mem_mono (Z : Space) {m n : ℕ} (hmn : m ≤ n) {z : Z.carrier}
    (hz : z ∈ (RelCWComplex.skeleton (Set.univ : Set Z.carrier) m : Set Z.carrier)) :
    z ∈ (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier) :=
  RelCWComplex.skeleton_mono (C := (Set.univ : Set Z.carrier))
    (by exact_mod_cast hmn) hz

private lemma stage_agrees (Z : Space) (χ : Pi1 Z →* ℤˣ) (m : ℕ) :
    ∀ n : ℕ, m ≤ n → ∀ (p : TwistedPt Z χ)
      (hm : twProjMap Z χ p ∈
        (RelCWComplex.skeleton (Set.univ : Set Z.carrier) m : Set Z.carrier))
      (hn : twProjMap Z χ p ∈
        (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier)),
      (stage Z χ n).val p hn = (stage Z χ m).val p hm := by
  intro n hmn
  induction n, hmn using Nat.le_induction with
  | base =>
    intro p hm hn
    rfl
  | succ n hmn ih =>
    intro p hm hnsucc
    have hprev : twProjMap Z χ p ∈
        (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier) :=
      skel_mem_mono Z hmn hm
    change stageStepVal Z χ n (stage Z χ n) p hnsucc = (stage Z χ m).val p hm
    rw [stageStepVal_of_mem Z χ n (stage Z χ n) p hnsucc hprev]
    exact ih p hm hprev

private lemma exists_skel_mem (Z : Space) (χ : Pi1 Z →* ℤˣ) (p : TwistedPt Z χ) :
    ∃ n : ℕ, twProjMap Z χ p ∈
      (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier) := by
  have h : twProjMap Z χ p ∈ ⋃ n : ℕ,
      (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier) := by
    rw [RelCWComplex.iUnion_skeleton_eq_complex]
    trivial
  simpa only [Set.mem_iUnion] using h

private noncomputable def finalF (Z : Space) (χ : Pi1 Z →* ℤˣ)
    (p : TwistedPt Z χ) : SInf :=
  let n := Classical.choose (exists_skel_mem Z χ p)
  (stage Z χ n).val p (Classical.choose_spec (exists_skel_mem Z χ p))

private lemma finalF_eq_stage (Z : Space) (χ : Pi1 Z →* ℤˣ) (n : ℕ)
    (p : TwistedPt Z χ)
    (hp : twProjMap Z χ p ∈
      (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier)) :
    finalF Z χ p = (stage Z χ n).val p hp := by
  let n0 := Classical.choose (exists_skel_mem Z χ p)
  have hn0 : twProjMap Z χ p ∈
      (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n0 : Set Z.carrier) :=
    Classical.choose_spec (exists_skel_mem Z χ p)
  change (stage Z χ n0).val p hn0 = (stage Z χ n).val p hp
  by_cases hle : n0 ≤ n
  · exact (stage_agrees Z χ n0 n hle p hn0 hp).symm
  · have hle' : n ≤ n0 := le_of_not_ge hle
    exact stage_agrees Z χ n n0 hle' p hp hn0

private lemma finalF_smul (Z : Space) (χ : Pi1 Z →* ℤˣ) (u : ℤˣ)
    (p : TwistedPt Z χ) :
    finalF Z χ (u • p) = u • finalF Z χ p := by
  obtain ⟨n, hn⟩ := exists_skel_mem Z χ p
  have hnu : twProjMap Z χ (u • p) ∈
      (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier) := by
    change p.z ∈ (RelCWComplex.skeleton (Set.univ : Set Z.carrier) n : Set Z.carrier)
    exact hn
  rw [finalF_eq_stage Z χ n (u • p) hnu, finalF_eq_stage Z χ n p hn]
  exact (stage Z χ n).smul_val u p hn

private lemma finalF_continuous (Z : Space) (χ : Pi1 Z →* ℤˣ) :
    Continuous (finalF Z χ) := by
  refine cw_covering_continuous_of_closedCell (twProj_isCoveringMap Z χ)
    (finalF Z χ) ?_
  intro n i
  have hstage := (stage Z χ n).cont_cell n le_rfl i
  refine hstage.congr (fun p => ?_)
  exact (finalF_eq_stage Z χ n p.1
    ((closedCell_subset_skel Z n n le_rfl i) p.2)).symm

private def swapSignFun (M : ℕ) (k : Fin (M + 1)) (a : ℝ) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun j => if j = 0 then a * x k.1 else if j = k.1 then x 0 else x j

private def alignTFun (M : ℕ) (k : Fin (M + 1)) (a : ℝ) (w : ℕ → ℝ)
    (x : ℕ → ℝ) : ℕ → ℝ :=
  fun j => if j = 0 then swapSignFun M k a x 0
    else if j ≤ M then swapSignFun M k a x j - w j * swapSignFun M k a x 0
    else x j

private lemma swapSignFun_smul (M : ℕ) (k : Fin (M + 1)) (a : ℝ) (u : ℤˣ)
    (x : ℕ → ℝ) :
    swapSignFun M k a (fun j => (u : ℝ) * x j) =
      fun j => (u : ℝ) * swapSignFun M k a x j := by
  funext j
  dsimp only [swapSignFun]
  split_ifs <;> ring

private lemma alignTFun_smul (M : ℕ) (k : Fin (M + 1)) (a : ℝ) (w : ℕ → ℝ)
    (u : ℤˣ) (x : ℕ → ℝ) :
    alignTFun M k a w (fun j => (u : ℝ) * x j) =
      fun j => (u : ℝ) * alignTFun M k a w x j := by
  funext j
  dsimp only [alignTFun]
  rw [swapSignFun_smul]
  split_ifs <;> ring

private lemma alignTFun_support (M : ℕ) (k : Fin (M + 1)) (a : ℝ) (w : ℕ → ℝ)
    (x : ℕ → ℝ) {N : ℕ} (hx : ∀ j > N, x j = 0) :
    ∀ j > max M N, alignTFun M k a w x j = 0 := by
  intro j hj
  have hj0 : j ≠ 0 := by omega
  have hjM : ¬ j ≤ M := by omega
  have hjN : j > N := by omega
  dsimp only [alignTFun]
  rw [if_neg hj0, if_neg hjM]
  exact hx j hjN

private lemma swapSignFun_zero_imp (M : ℕ) (k : Fin (M + 1)) (a : ℝ) (ha : a ≠ 0)
    (x : ℕ → ℝ) (h : ∀ j, swapSignFun M k a x j = 0) : ∀ j, x j = 0 := by
  intro j
  by_cases hk0 : k.1 = 0
  · by_cases hj0 : j = 0
    · subst j
      have h0 := h 0
      dsimp only [swapSignFun] at h0
      rw [if_pos rfl, hk0] at h0
      exact (mul_eq_zero.mp h0).resolve_left ha
    · have h1 := h j
      dsimp only [swapSignFun] at h1
      rw [if_neg hj0, if_neg (by omega)] at h1
      exact h1
  · by_cases hj0 : j = 0
    · subst j
      have hk := h k.1
      dsimp only [swapSignFun] at hk
      rw [if_neg hk0, if_pos rfl] at hk
      exact hk
    · by_cases hjk : j = k.1
      · subst j
        have h0 := h 0
        dsimp only [swapSignFun] at h0
        rw [if_pos rfl] at h0
        exact (mul_eq_zero.mp h0).resolve_left ha
      · have h1 := h j
        dsimp only [swapSignFun] at h1
        rw [if_neg hj0, if_neg hjk] at h1
        exact h1

private lemma alignTFun_zero_imp (M : ℕ) (k : Fin (M + 1)) (a : ℝ)
    (w : ℕ → ℝ) (ha : a ≠ 0)
    (x : ℕ → ℝ) (h : ∀ j, alignTFun M k a w x j = 0) : ∀ j, x j = 0 := by
  have hswapM : ∀ j ≤ M, swapSignFun M k a x j = 0 := by
    intro j hj
    by_cases hj0 : j = 0
    · subst j
      have h0 := h 0
      dsimp only [alignTFun] at h0
      rwa [if_pos rfl] at h0
    · have hj1 : 1 ≤ j := by omega
      have h1 := h j
      dsimp only [alignTFun] at h1
      rw [if_neg hj0, if_pos hj] at h1
      have h0 := h 0
      dsimp only [alignTFun] at h0
      rw [if_pos rfl] at h0
      rw [h0, mul_zero, sub_zero] at h1
      exact h1
  have hswap_all : ∀ j, swapSignFun M k a x j = 0 := by
    intro j
    by_cases hjM : j ≤ M
    · exact hswapM j hjM
    · have hj0 : j ≠ 0 := by omega
      have h1 := h j
      dsimp only [alignTFun] at h1
      rw [if_neg hj0, if_neg hjM] at h1
      -- h1 : x j = 0
      dsimp only [swapSignFun]
      rw [if_neg hj0, if_neg (by omega)]
      exact h1
  exact swapSignFun_zero_imp M k a ha x hswap_all

private lemma normalizeSeq_eq_embedFin {P : ℕ} (w : ℕ → ℝ)
    (hw : ∃ N, ∀ k > N, w k = 0) (hnz : ∃ k, w k ≠ 0)
    (hP : ∀ k > P, w k = 0) :
    let vfin : Fin (P + 1) → ℝ := fun j => w j.1
    let hvne : ‖vfin‖ ≠ 0 := by
      intro hzero
      have heq : ‖vfin‖ = supNormSeq w hw := (supNormSeq_eq_norm_fin w hw hP).symm
      exact (supNormSeq_pos w hw hnz).ne' (heq.symm.trans hzero)
    normalizeSeq w hw hnz =
      embedFin P ⟨fun j => vfin j / ‖vfin‖, normalize_fin_norm vfin hvne⟩ := by
  intro vfin hvne
  have hnorm : ‖vfin‖ = supNormSeq w hw := (supNormSeq_eq_norm_fin w hw hP).symm
  apply SInf.ext
  intro k
  dsimp only [normalizeSeq, embedFin]
  by_cases hk : k < P + 1
  · rw [dif_pos hk]
    change w k / supNormSeq w hw = vfin ⟨k, hk⟩ / ‖vfin‖
    dsimp only [vfin]
    rw [hnorm]
  · rw [dif_neg hk]
    change w k / supNormSeq w hw = 0
    rw [hP k (by omega), zero_div]

private structure AlignData (v : SInf) where
  M : ℕ
  vfin : FinSphere M
  hv : embedFin M vfin = v
  k : Fin (M + 1)
  hk : |vfin.1 k| = 1

private noncomputable def alignData (v : SInf) : AlignData v := by
  classical
  let hex := SInf.exists_embedFin v
  let M := Classical.choose hex
  have hM : ∃ y : FinSphere M, embedFin M y = v := Classical.choose_spec hex
  let vfin := Classical.choose hM
  have hv : embedFin M vfin = v := Classical.choose_spec hM
  let hkex := finSphere_exists_coord_abs_eq vfin
  let k := Classical.choose hkex
  have hk : |vfin.1 k| = 1 := Classical.choose_spec hkex
  exact { M := M, vfin := vfin, hv := hv, k := k, hk := hk }

private lemma alignData_a_sq (v : SInf) :
    let D := alignData v
    let a : ℝ := D.vfin.1 D.k
    a * a = 1 := by
  intro D a
  have hk : |a| = 1 := D.hk
  have hsq : |a| ^ 2 = 1 := by rw [hk]; norm_num
  have h2 : a ^ 2 = |a| ^ 2 := by rw [sq_abs]
  calc a * a = a ^ 2 := by ring
    _ = |a| ^ 2 := h2
    _ = 1 := hsq

private lemma alignData_a_ne_zero (v : SInf) :
    let D := alignData v
    D.vfin.1 D.k ≠ 0 := by
  intro D hzero
  have hsq := alignData_a_sq v
  dsimp only at hsq
  rw [hzero, mul_zero] at hsq
  exact zero_ne_one hsq

private lemma alignData_v_k (v : SInf) :
    let D := alignData v
    v.1 D.k.1 = D.vfin.1 D.k := by
  intro D
  have h := congrArg (fun z : SInf => z.1 D.k.1) D.hv
  dsimp only [embedFin] at h
  rw [dif_pos D.k.2] at h
  exact h.symm

private lemma alignData_swapsign_zero (v : SInf) :
    let D := alignData v
    let a : ℝ := D.vfin.1 D.k
    swapSignFun D.M D.k a v.1 0 = 1 := by
  intro D a
  dsimp only [swapSignFun]
  rw [if_pos rfl, alignData_v_k v]
  exact alignData_a_sq v

private noncomputable def alignToE0 (v : SInf) (x : SInf) : SInf := by
  classical
  let D := alignData v
  let a : ℝ := D.vfin.1 D.k
  let w := swapSignFun D.M D.k a v.1
  have hx_supp : ∀ j > Classical.choose x.2.1, x.1 j = 0 :=
    Classical.choose_spec x.2.1
  have hw : ∃ N, ∀ j > N, alignTFun D.M D.k a w x.1 j = 0 :=
    ⟨max D.M (Classical.choose x.2.1), fun j hj =>
      alignTFun_support D.M D.k a w x.1 hx_supp j hj⟩
  have hnz : ∃ j, alignTFun D.M D.k a w x.1 j ≠ 0 := by
    by_contra hzero
    push_neg at hzero
    have hx0 := alignTFun_zero_imp D.M D.k a w (alignData_a_ne_zero v) x.1 hzero
    obtain ⟨j0, hj0⟩ := x.2.2.2
    have hzeroj := hx0 j0
    rw [hzeroj] at hj0
    simp at hj0
  exact normalizeSeq (alignTFun D.M D.k a w x.1) hw hnz

private lemma alignToE0_self (v : SInf) : alignToE0 v v = e0 := by
  classical
  let D := alignData v
  let a : ℝ := D.vfin.1 D.k
  let w := swapSignFun D.M D.k a v.1
  have hw0 : w 0 = 1 := alignData_swapsign_zero v
  have hv_supp : ∀ j > D.M, v.1 j = 0 := by
    intro j hj
    have h := congrArg (fun z : SInf => z.1 j) D.hv
    dsimp only [embedFin] at h
    rw [dif_neg (by omega)] at h
    exact h.symm
  have hTv : ∀ j, alignTFun D.M D.k a w v.1 j = e0.1 j := by
    intro j
    by_cases hj0 : j = 0
    · subst j
      dsimp only [alignTFun]
      rw [if_pos rfl]
      show swapSignFun D.M D.k a v.1 0 = e0.1 0
      rw [alignData_swapsign_zero v]
      rfl
    · have he0j : e0.1 j = 0 := by simp [e0, SInf.e, hj0]
      rw [he0j]
      by_cases hjM : j ≤ D.M
      · dsimp only [alignTFun]
        rw [if_neg hj0, if_pos hjM]
        show w j - w j * w 0 = 0
        rw [hw0, mul_one, sub_self]
      · dsimp only [alignTFun]
        rw [if_neg hj0, if_neg hjM]
        rw [hv_supp j (by omega)]
  unfold alignToE0
  dsimp only
  refine (normalizeSeq_congr _ e0.1 _ _ e0.2.1
    (show ∃ k : ℕ, e0.1 k ≠ 0 from ⟨0, by simp [e0, SInf.e]⟩)
    (fun j => ?_)).trans ?_
  · simpa only [D, a, w] using hTv j
  · exact normalizeSeq_self e0 e0.2.1
      (show ∃ k : ℕ, e0.1 k ≠ 0 from ⟨0, by simp [e0, SInf.e]⟩)

private lemma alignToE0_smul (v : SInf) (u : ℤˣ) (x : SInf) :
    alignToE0 v (u • x) = u • alignToE0 v x := by
  classical
  unfold alignToE0
  dsimp only
  set D := alignData v
  set a : ℝ := D.vfin.1 D.k
  set w := swapSignFun D.M D.k a v.1
  have hfun : (u • x).1 = fun j => (u : ℝ) * x.1 j := by
    funext j
    rfl
  have hseq : alignTFun D.M D.k a w (u • x).1 =
      fun j => (u : ℝ) * alignTFun D.M D.k a w x.1 j := by
    funext j
    rw [hfun]
    exact congr_fun (alignTFun_smul D.M D.k a w u x.1) j
  have hw_supp : ∃ N, ∀ j > N, alignTFun D.M D.k a w x.1 j = 0 :=
    ⟨max D.M (Classical.choose x.2.1), fun j hj =>
      alignTFun_support D.M D.k a w x.1 (Classical.choose_spec x.2.1) j hj⟩
  have hnz : ∃ j, alignTFun D.M D.k a w x.1 j ≠ 0 := by
    by_contra hzero
    push_neg at hzero
    have hx0 := alignTFun_zero_imp D.M D.k a w (alignData_a_ne_zero v) x.1 hzero
    obtain ⟨j0, hj0⟩ := x.2.2.2
    rw [hx0 j0] at hj0
    simp at hj0
  have hwu : ∃ N, ∀ j > N, (u : ℝ) * alignTFun D.M D.k a w x.1 j = 0 := by
    obtain ⟨N, hN⟩ := hw_supp
    refine ⟨N, fun j hj => ?_⟩
    rw [hN j hj, mul_zero]
  have hnzu : ∃ j, (u : ℝ) * alignTFun D.M D.k a w x.1 j ≠ 0 := by
    obtain ⟨j, hj⟩ := hnz
    refine ⟨j, fun h0 => hj ?_⟩
    exact (mul_eq_zero.mp h0).resolve_left (intUnit_ne_zero u)
  -- Need alignToE0 internals have same support/nz but congr handles
  rw [normalizeSeq_congr _ _ _ _ _ _ (fun j => congr_fun hseq j)]
  exact normalizeSeq_smul u (alignTFun D.M D.k a w x.1) hw_supp hnz hwu hnzu

private lemma alignToE0_continuous (v : SInf) : Continuous (alignToE0 v) := by
  classical
  rw [continuous_SInf_iff]
  intro N
  change Continuous (fun y : FinSphere N => alignToE0 v (embedFin N y))
  let D := alignData v
  let a : ℝ := D.vfin.1 D.k
  let w := swapSignFun D.M D.k a v.1
  let P := max D.M N
  let vec : FinSphere N → Fin (P + 1) → ℝ :=
    fun y j => alignTFun D.M D.k a w (embedFin N y).1 j.1
  have hcoord : ∀ idx : ℕ, Continuous (fun y : FinSphere N => (embedFin N y).1 idx) :=
    fun idx => (SInf.continuous_coord idx).comp (continuous_embedFin N)
  have hswap : ∀ idx : ℕ, Continuous (fun y : FinSphere N =>
      swapSignFun D.M D.k a (embedFin N y).1 idx) := by
    intro idx
    dsimp only [swapSignFun]
    split_ifs with h0 hk
    · exact continuous_const.mul (hcoord D.k.1)
    · exact hcoord 0
    · exact hcoord idx
  have hvec_cont : Continuous vec := by
    refine continuous_pi fun j => ?_
    dsimp only [vec, alignTFun]
    split_ifs with h0 hjM
    · exact hswap 0
    · exact (hswap j.1).sub (continuous_const.mul (hswap 0))
    · exact hcoord j.1
  have embed_supp : ∀ (y : FinSphere N) (k : ℕ), k > N → (embedFin N y).1 k = 0 := by
    intro y k hk
    dsimp only [embedFin]
    rw [dif_neg (by omega)]
  have embed_nz : ∀ y : FinSphere N, ∃ k, (embedFin N y).1 k ≠ 0 := by
    intro y
    obtain ⟨i, hi⟩ := finSphere_exists_coord_abs_eq y
    refine ⟨i.1, ?_⟩
    have hval : (embedFin N y).1 i.1 = y.1 i := by
      dsimp only [embedFin]
      rw [dif_pos i.2]
    rw [hval]
    intro hzero
    rw [hzero, abs_zero] at hi
    norm_num at hi
  have hvec_ne : ∀ y : FinSphere N, ‖vec y‖ ≠ 0 := by
    intro y hnorm
    have hzero_vec : vec y = 0 := norm_eq_zero.mp hnorm
    have hseq_zero : ∀ k : ℕ,
        alignTFun D.M D.k a w (embedFin N y).1 k = 0 := by
      intro k
      by_cases hkP : k < P + 1
      · have hk := congr_fun hzero_vec ⟨k, hkP⟩
        dsimp only [vec] at hk
        exact hk
      · have hkgt : k > P := by omega
        have hkM : k > D.M := by omega
        have hkN : k > N := by omega
        exact alignTFun_support D.M D.k a w (embedFin N y).1
          (fun j hj => embed_supp y j hj) k (by omega)
    have hxzero := alignTFun_zero_imp D.M D.k a w (alignData_a_ne_zero v)
      (embedFin N y).1 hseq_zero
    obtain ⟨k, hk⟩ := embed_nz y
    exact hk (hxzero k)
  have hcont := continuous_normalize_embedFin vec hvec_cont hvec_ne
  unfold alignToE0
  dsimp only
  refine hcont.congr (fun y => ?_)
  have hsup_supp : ∀ k > P, alignTFun D.M D.k a w (embedFin N y).1 k = 0 := by
    intro k hk
    exact alignTFun_support D.M D.k a w (embedFin N y).1
      (fun j hj => embed_supp y j hj) k (by omega)
  have hnz_y : ∃ k, alignTFun D.M D.k a w (embedFin N y).1 k ≠ 0 := by
    by_contra hzero
    push_neg at hzero
    have hxzero := alignTFun_zero_imp D.M D.k a w (alignData_a_ne_zero v)
      (embedFin N y).1 hzero
    obtain ⟨k, hk⟩ := embed_nz y
    exact hk (hxzero k)
  let hw_y : ∃ K, ∀ k > K, alignTFun D.M D.k a w (embedFin N y).1 k = 0 :=
    ⟨P, hsup_supp⟩
  apply Eq.symm
  refine Eq.trans (normalizeSeq_congr
    (alignTFun D.M D.k a w (embedFin N y).1)
    (alignTFun D.M D.k a w (embedFin N y).1)
    hw_y hnz_y hw_y hnz_y (fun j => rfl)) ?_
  exact normalizeSeq_eq_embedFin (alignTFun D.M D.k a w (embedFin N y).1) hw_y hnz_y hsup_supp

lemma psi_surjective (Z : Space) (χ : Pi1 Z →* ℤˣ) :
    ∃ f : Based Z RPInfSpace, psi Z f = χ := by
  classical
  let v0 : SInf := finalF Z χ ⟨Z.pt, 1⟩
  let F' : TwistedPt Z χ → SInf := fun p => alignToE0 v0 (finalF Z χ p)
  have hF'_cont : Continuous F' :=
    (alignToE0_continuous v0).comp (finalF_continuous Z χ)
  have hF'_smul : ∀ (u : ℤˣ) (p : TwistedPt Z χ),
      F' (u • p) = u • F' p := by
    intro u p
    dsimp only [F']
    rw [finalF_smul, alignToE0_smul]
  have hF'_base : F' ⟨Z.pt, 1⟩ = e0 := by
    dsimp only [F', v0]
    exact alignToE0_self _
  have hq_surj := twProj_surjective Z χ
  let desc : Z.carrier → RPInf := fun z =>
    pRP (F' (Classical.choose (hq_surj z)))
  have hdesc : ∀ p : TwistedPt Z χ, desc (twProjMap Z χ p) = pRP (F' p) := by
    intro p
    let p0 : TwistedPt Z χ := Classical.choose (hq_surj (twProjMap Z χ p))
    have hp0 : twProjMap Z χ p0 = twProjMap Z χ p :=
      Classical.choose_spec (hq_surj (twProjMap Z χ p))
    have hdesc_def : desc (twProjMap Z χ p) = pRP (F' p0) := rfl
    refine hdesc_def.trans ?_
    let u : ℤˣ := p.u * p0.u⁻¹
    have hpu : p = u • p0 := by
      apply TwistedPt.ext
      · change p.z = p0.z
        exact hp0.symm
      · change p.u = u * p0.u
        dsimp only [u]
        group
    rw [hpu, hF'_smul]
    exact Quotient.sound ⟨u, by
      change u • (u • F' p0) = F' p0
      rw [← mul_smul, unit_mul_self, one_smul]⟩
  have hdesc_cont : Continuous desc := by
    have hcomp : Continuous (desc ∘ twProjMap Z χ) := by
      have heq : desc ∘ twProjMap Z χ = fun p => pRP (F' p) := by
        funext p
        exact hdesc p
      rw [heq]
      exact pRP_isQuotientCoveringMap.toIsQuotientMap.continuous.comp hF'_cont
    have hquot : Topology.IsQuotientMap (twProjMap Z χ) :=
      (twProj_isCoveringMap Z χ).isQuotientMap (twProj_surjective Z χ)
    exact hquot.continuous_iff.mpr hcomp
  have hbase : desc Z.pt = RPInfSpace.pt := by
    have hp : twProjMap Z χ ⟨Z.pt, 1⟩ = Z.pt := rfl
    rw [← hp, hdesc]
    change pRP (F' ⟨Z.pt, 1⟩) = pRP e0
    rw [hF'_base]
  let f : Based Z RPInfSpace := ⟨⟨desc, hdesc_cont⟩, hbase⟩
  refine ⟨f, ?_⟩
  refine MonoidHom.ext fun α => ?_
  induction α using Path.Homotopic.Quotient.ind with
  | _ γ =>
    let α0 : Pi1 Z := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
    change psi Z f α0 = χ α0
    let twCov := twProj_isCoveringMap Z χ
    let hlift0 : γ.toContinuousMap 0 = twProjMap Z χ ⟨Z.pt, 1⟩ := by
      change γ 0 = Z.pt
      exact γ.source
    let twLift : C(I, TwistedPt Z χ) :=
      twCov.liftPath γ.toContinuousMap ⟨Z.pt, 1⟩ hlift0
    let Λ : C(I, SInf) :=
      { toFun := fun t => F' (twLift t)
        continuous_toFun := hF'_cont.comp twLift.continuous }
    have hΛ_lifts : pRP ∘ Λ = (toRP f).comp γ.toContinuousMap := by
      ext t
      change pRP (F' (twLift t)) = desc (γ t)
      rw [← hdesc (twLift t)]
      congr 1
      have hlift : twProjMap Z χ (twLift t) = γ t :=
        congr_fun (twCov.liftPath_lifts γ.toContinuousMap ⟨Z.pt, 1⟩ hlift0) t
      exact hlift
    have hΛ_zero : Λ 0 = e0 := by
      change F' (twLift 0) = e0
      rw [show twLift 0 = (⟨Z.pt, 1⟩ : TwistedPt Z χ) from
        twCov.liftPath_zero γ.toContinuousMap ⟨Z.pt, 1⟩ hlift0]
      exact hF'_base
    have hΛ_eq : Λ = pRPCov.liftPath ((toRP f).comp γ.toContinuousMap) e0
        (psi_path_start Z f γ) := by
      refine (pRPCov.eq_liftPath_iff' (psi_path_start Z f γ) (Γ := Λ)).mpr
        ⟨hΛ_lifts, hΛ_zero⟩
    have hχ_smul : F' ⟨Z.pt, χ α0⟩ = (χ α0) • e0 := by
      have hpt_eq : (⟨Z.pt, χ α0⟩ : TwistedPt Z χ) =
          (χ α0) • (⟨Z.pt, 1⟩ : TwistedPt Z χ) := by
        apply TwistedPt.ext
        · rfl
        · change χ α0 = χ α0 * 1
          rw [mul_one]
      rw [hpt_eq, hF'_smul, hF'_base]
    have hlift_end : (pRPCov.liftPath ((toRP f).comp γ.toContinuousMap) e0
        (psi_path_start Z f γ)) 1 = F' ⟨Z.pt, χ α0⟩ := by
      have h1 := congrArg (fun g : C(I, SInf) => g 1) hΛ_eq
      rw [← h1]
      change F' (twLift 1) = F' ⟨Z.pt, χ α0⟩
      rw [show twLift 1 = ⟨Z.pt, χ α0⟩ from twMonodromy Z χ γ]
    have hpsi_e : psi Z f α0 • e0 = (χ α0) • e0 := by
      rw [psi_loop_smul Z f γ, hlift_end, hχ_smul]
    exact SInf.smul_injOn_unit e0 hpsi_e

end SectionD

/-! ## Section E: Exactness, coproducts, and final assembly -/

noncomputable section SectionE

open scoped DirectSum

lemma same_of_toMap_eq {X Y : Space} {f g : Based X Y}
    (h : f.toMap = g.toMap) : same f g := by
  unfold same
  rw [← h]
  exact ContinuousMap.HomotopicRel.refl f.toMap

lemma same_thenMap_const (f : Based A X) :
    same (thenMap f (constBased X Y)) (constBased A Y) := by
  apply same_of_toMap_eq
  ext a
  rfl

lemma pi1Map_constBased (A B : Space) : pi1Map (constBased A B) = 1 := by
  ext p
  simp only [pi1Map, constBased, FundamentalGroup.mapOfEq_apply]
  induction p using Path.Homotopic.Quotient.ind with
  | _ γ =>
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    change Path.Homotopic.Quotient.mk _ = (1 : Pi1 B)
    rw [FundamentalGroup.one_def, ← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq]
    exact ⟨{
      toFun := fun _ => B.pt
      continuous_toFun := continuous_const
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl
      prop' := fun _ _ _ => rfl
    }⟩

lemma H1Map_constBased (A B : Space) : H1Map (constBased A B) = 0 := by
  ext x
  rcases h1Mk_surjective A x with ⟨p, rfl⟩
  rw [H1Map_h1Mk]
  change h1Mk (pi1Map (constBased A B) p) = 0
  rw [pi1Map_constBased]
  exact h1Mk_one B

lemma homEquivPi1_zero (Z : Space) :
    homEquivPi1 Z (0 : H1Obj Z →ₗ[ZMod 2] ZMod 2) = 1 := by
  ext g
  simp [homEquivPi1, zmod2ToIntUnits]

lemma cone_then_homotopic_const {U V W : Space} (f : Based U V)
    (q : C(Cone f, W.carrier)) (hq : q (inclusion f V.pt) = W.pt) :
    let g' : Based V W := ⟨q.comp (inclusion f), hq⟩
    same (thenMap f g') (constBased U W) := by
  intro g'
  refine ⟨{
    toFun := fun p : I × U.carrier => q (Quot.mk (Glue f) (Sum.inr p))
    continuous_toFun := q.continuous.comp (continuous_quot_mk.comp continuous_inr)
    map_zero_left := fun a => ?_
    map_one_left := fun a => ?_
    prop' := fun t a ha => ?_
  }⟩
  · have h := congrArg q (Quot.sound (Glue.bottom a))
    exact h
  · have h := congrArg q (Quot.sound (Glue.top a))
    exact h.trans hq
  · rw [Set.mem_singleton_iff] at ha
    subst a
    have h := congrArg q (Quot.sound (Glue.segment t))
    refine h.trans ?_
    have hrhs : (thenMap f g').toMap U.pt = W.pt := by
      simp [thenMap, g', f.fixed, hq]
    rw [hrhs]
    exact hq

lemma same_thenMap_right {X Y Z : Space} {f1 f2 : Based X Y} (h : same f1 f2)
    (g : Based Y Z) : same (thenMap f1 g) (thenMap f2 g) := by
  rcases h with ⟨H⟩
  exact ⟨H.compContinuousMap g.toMap⟩

lemma same_thenMap_left {X Y Z : Space} (f : Based X Y) {g1 g2 : Based Y Z}
    (h : same g1 g2) : same (thenMap f g1) (thenMap f g2) := by
  rcases h with ⟨H⟩
  refine ⟨{
    toFun := fun p : I × X.carrier => H (p.1, f.toMap p.2)
    continuous_toFun := H.continuous.comp
      (continuous_fst.prodMk (f.toMap.continuous.comp continuous_snd))
    map_zero_left := fun x => H.apply_zero (f.toMap x)
    map_one_left := fun x => H.apply_one (f.toMap x)
    prop' := fun t x hx => ?_
  }⟩
  rw [Set.mem_singleton_iff] at hx
  subst x
  exact H.prop t (f.toMap X.pt) (by rw [f.fixed]; exact Set.mem_singleton Y.pt)

lemma same_const_of_isWedge {J : Type} {F : J → Space} {W : Space}
    {ι : ∀ j, Based (F j) W} (hw : IsWedge F W ι)
    (m : Based W RPInfSpace)
    (hm : ∀ j, same (thenMap (ι j) m) (constBased (F j) RPInfSpace)) :
    same m (constBased W RPInfSpace) := by
  have hc : ∀ j, same (thenMap (ι j) (constBased W RPInfSpace))
      (constBased (F j) RPInfSpace) := fun j => same_thenMap_const (ι j)
  obtain ⟨t, ht, huniq⟩ := hw RPInfSpace (fun j => constBased (F j) RPInfSpace)
  have hct : same (constBased W RPInfSpace) t := huniq _ hc
  have hmt : same m t := huniq m hm
  exact hmt.trans hct.symm

lemma h1_exactness {U V W : Space} (f : Based U V) (g : Based V W) (hcof : Cofiber f g) :
    (H1Map f).range = (H1Map g).ker := by
  rcases hcof with ⟨u, v, hu0, hv0, hvu, huv, hg⟩
  apply le_antisymm
  · intro x hx
    rcases hx with ⟨y, hy⟩
    rw [← hy]
    rw [AddMonoidHom.mem_ker]
    let g' : Based V W := ⟨u.comp (inclusion f), hu0⟩
    have hmap_g : H1Map g = H1Map g' := (H1Map_congr g' g hg).symm
    have hsame_const : same (thenMap f g') (constBased U W) := by
      dsimp [g']
      exact cone_then_homotopic_const f u hu0
    have hzero : H1Map (thenMap f g') = 0 := by
      rw [H1Map_congr (thenMap f g') (constBased U W) hsame_const, H1Map_constBased]
    calc H1Map g (H1Map f y) = H1Map g' (H1Map f y) := by rw [hmap_g]
      _ = H1Map (thenMap f g') y := by rw [H1Map_comp]; rfl
      _ = 0 := by rw [hzero]; rfl
  · intro x hx
    rw [AddMonoidHom.mem_ker] at hx
    by_contra hxr
    have hxS : x ∉ LinearMap.range (H1LinearMap f) := by
      intro h
      apply hxr
      rcases h with ⟨y, hy⟩
      exact ⟨y, hy⟩
    obtain ⟨φ, hφ_range, hφx⟩ :=
      exists_linearFunctional_sep (LinearMap.range (H1LinearMap f)) hxS
    let χ : Pi1 V →* ℤˣ := homEquivPi1 V φ
    obtain ⟨k, hk⟩ := psi_surjective V χ
    have hcomp_zero : φ.comp (H1LinearMap f) = 0 := by
      ext y
      exact hφ_range (H1LinearMap f y) ⟨y, rfl⟩
    have hpsi_then : psi U (thenMap f k) = 1 := by
      calc psi U (thenMap f k) = (psi V k).comp (pi1Map f) := psi_comp f k
        _ = (homEquivPi1 V φ).comp (pi1Map f) := by rw [hk]
        _ = homEquivPi1 U (φ.comp (H1LinearMap f)) := (homEquivPi1_comp f φ).symm
        _ = homEquivPi1 U 0 := by rw [hcomp_zero]
        _ = 1 := homEquivPi1_zero U
    have hhom : same (thenMap f k) (constBased U RPInfSpace) := by
      apply psi_injective U
      rw [hpsi_then, psi_const U]
    rcases hhom with ⟨H⟩
    let Fsum : V.carrier ⊕ (I × U.carrier) → RPInfSpace.carrier :=
      Sum.elim k.toMap (fun p : I × U.carrier => H p)
    have hcont_sum : Continuous Fsum := by
      dsimp [Fsum]
      exact continuous_sumElim.mpr ⟨k.toMap.continuous, H.continuous⟩
    have hrespect : ∀ a b : V.carrier ⊕ (I × U.carrier),
        Glue f a b → Fsum a = Fsum b := by
      intro a b hr
      induction hr with
      | bottom a =>
          change H (0, a) = k.toMap (f.toMap a)
          rw [H.apply_zero a]
          rfl
      | top a =>
          change H (1, a) = k.toMap V.pt
          rw [H.apply_one a]
          exact k.fixed.symm
      | segment t =>
          change H (t, U.pt) = k.toMap V.pt
          have hp : H (t, U.pt) = (thenMap f k).toMap U.pt :=
            H.eq_fst t (Set.mem_singleton U.pt)
          rw [hp]
          change k.toMap (f.toMap U.pt) = k.toMap V.pt
          rw [f.fixed]
    let q0 : Cone f → RPInfSpace.carrier := Quot.lift Fsum hrespect
    have hq0_cont : Continuous q0 := continuous_quot_lift hrespect hcont_sum
    let q : C(Cone f, RPInfSpace.carrier) := ⟨q0, hq0_cont⟩
    have hq_inl : ∀ z : V.carrier, q (Quot.mk (Glue f) (Sum.inl z)) = k.toMap z := by
      intro z
      rfl
    have hq_base : q (inclusion f V.pt) = RPInfSpace.pt := by
      change q (Quot.mk (Glue f) (Sum.inl V.pt)) = RPInfSpace.pt
      rw [hq_inl]
      exact k.fixed
    let k' : Based W RPInfSpace := ⟨q.comp v, by
      change q (v W.pt) = RPInfSpace.pt
      rw [hv0]
      exact hq_base⟩
    let gcone : Based V W := ⟨u.comp (inclusion f), hu0⟩
    let kcone : Based V RPInfSpace := ⟨q.comp (inclusion f), hq_base⟩
    have hstep1 : same (thenMap g k') (thenMap gcone k') := by
      have hgg : same g gcone := hg.symm
      exact same_thenMap_right hgg k'
    have hstep2 : same (thenMap gcone k') kcone := by
      rcases hvu with ⟨F⟩
      have hFix : ∀ x ∈ ({V.pt} : Set V.carrier),
          inclusion f x ∈ ({inclusion f V.pt} : Set (Cone f)) := by
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst x
        exact Set.mem_singleton _
      let Hpre : ContinuousMap.HomotopyRel
          ((v.comp u).comp (inclusion f)) ((ContinuousMap.id _).comp (inclusion f)) {V.pt} := {
        toFun := fun p : I × V.carrier => F (p.1, inclusion f p.2)
        continuous_toFun := F.continuous.comp
          (continuous_fst.prodMk ((inclusion f).continuous.comp continuous_snd))
        map_zero_left := fun x => F.apply_zero (inclusion f x)
        map_one_left := fun x => F.apply_one (inclusion f x)
        prop' := fun t x hx => F.prop t (inclusion f x) (hFix x hx)
      }
      have hpost := Hpre.compContinuousMap q
      have hA : (q.comp ((v.comp u).comp (inclusion f))) =
          (thenMap gcone k').toMap := rfl
      have hB : (q.comp ((ContinuousMap.id _).comp (inclusion f))) = kcone.toMap := rfl
      exact ⟨ContinuousMap.HomotopyRel.cast hpost hA hB⟩
    have hstep_total : same (thenMap g k') kcone := hstep1.trans hstep2
    have hkcone_k : same kcone k := by
      apply same_of_toMap_eq
      ext z
      change q (Quot.mk (Glue f) (Sum.inl z)) = k.toMap z
      rfl
    have hfinal : same (thenMap g k') k := hstep_total.trans hkcone_k
    let φ' : H1Obj W →ₗ[ZMod 2] ZMod 2 := (homEquivPi1 W).symm (psi W k')
    have hcomp_eq : φ'.comp (H1LinearMap g) = φ := by
      apply (homEquivPi1 V).injective
      rw [homEquivPi1_comp g φ']
      rw [show homEquivPi1 W φ' = psi W k' from
        Equiv.apply_symm_apply (homEquivPi1 W) (psi W k')]
      rw [← psi_comp g k']
      rw [psi_congr (thenMap g k') k hfinal]
      exact hk
    have hxzero : φ x = 0 := by
      calc φ x = (φ'.comp (H1LinearMap g)) x := by rw [hcomp_eq]
        _ = φ' (H1Map g x) := rfl
        _ = φ' 0 := by rw [hx]
        _ = 0 := map_zero φ'
    rw [hφx] at hxzero
    exact one_ne_zero hxzero

lemma h1_coproduct {J : Type} (F : J → Space) (W : Space) (ι : ∀ j, Based (F j) W)
    (hw : IsWedge F W ι) (G : Type) [AddCommGroup G] (k : ∀ j, H1Obj (F j) →+ G) :
    ∃! t : H1Obj W →+ G, ∀ j, t.comp (H1Map (ι j)) = k j := by
  classical
  let β : J → Type := fun j => H1Obj (F j)
  let Φ : (⨁ j, β j) →ₗ[ZMod 2] H1Obj W :=
    DirectSum.toModule (ZMod 2) J (H1Obj W) (fun j => H1LinearMap (ι j))
  have hΦ_lof : ∀ (j : J) (x : H1Obj (F j)),
      Φ (DirectSum.lof (ZMod 2) J β j x) = H1Map (ι j) x := by
    intro j x
    have h1 : Φ (DirectSum.lof (ZMod 2) J β j x) = H1LinearMap (ι j) x := by
      simp [Φ]
    rw [h1]
    rfl
  have hsurj : Function.Surjective Φ := by
    intro y
    by_contra hy
    have hyr : y ∉ LinearMap.range Φ := by
      intro h
      rcases h with ⟨z, hz⟩
      exact hy ⟨z, hz⟩
    obtain ⟨φ, hφ_range, hφy⟩ := exists_linearFunctional_sep (LinearMap.range Φ) hyr
    let χ : Pi1 W →* ℤˣ := homEquivPi1 W φ
    obtain ⟨m, hm⟩ := psi_surjective W χ
    have hconst : ∀ j, same (thenMap (ι j) m) (constBased (F j) RPInfSpace) := by
      intro j
      apply psi_injective (F j)
      rw [psi_const (F j)]
      calc psi (F j) (thenMap (ι j) m)
          = (psi W m).comp (pi1Map (ι j)) := psi_comp (ι j) m
        _ = (homEquivPi1 W φ).comp (pi1Map (ι j)) := by rw [hm]
        _ = homEquivPi1 (F j) (φ.comp (H1LinearMap (ι j))) :=
              (homEquivPi1_comp (ι j) φ).symm
        _ = 1 := by
          have hz : φ.comp (H1LinearMap (ι j)) = 0 := by
            ext x
            apply hφ_range
            exact ⟨DirectSum.lof (ZMod 2) J β j x, hΦ_lof j x⟩
          rw [hz, homEquivPi1_zero (F j)]
    have hsame_const := same_const_of_isWedge hw m hconst
    have hχ1 : χ = 1 := by
      calc χ = psi W m := hm.symm
        _ = psi W (constBased W RPInfSpace) := psi_congr m _ hsame_const
        _ = 1 := psi_const W
    have hφ0 : φ = 0 := by
      apply (homEquivPi1 W).injective
      exact hχ1.trans (homEquivPi1_zero W).symm
    have hy0 : φ y = 0 := by rw [hφ0]; rfl
    rw [hφy] at hy0
    exact one_ne_zero hy0
  have hinj : Function.Injective Φ := by
    intro z1 z2 hΦ
    let w : (⨁ j, β j) := z1 - z2
    have hwΦ : Φ w = 0 := by
      dsimp [w]
      rw [map_sub, hΦ, sub_self]
    have hw0 : w = 0 := by
      by_contra hne
      have hex : ∃ j, w j ≠ 0 := by
        by_contra hno
        apply hne
        apply DirectSum.ext
        intro j
        by_contra hj
        exact hno ⟨j, hj⟩
      obtain ⟨j0, hwj0⟩ := hex
      have hwj0_mem : w j0 ∉ (⊥ : Submodule (ZMod 2) (H1Obj (F j0))) := by
        simpa using hwj0
      obtain ⟨φ0, hφ0_range, hφ0_val⟩ :=
        exists_linearFunctional_sep (⊥ : Submodule (ZMod 2) (H1Obj (F j0))) hwj0_mem
      let χ0 : Pi1 (F j0) →* ℤˣ := homEquivPi1 (F j0) φ0
      obtain ⟨m0, hm0⟩ := psi_surjective (F j0) χ0
      let kf : ∀ j, Based (F j) RPInfSpace := fun j =>
        if h : j = j0 then h.symm ▸ m0 else constBased (F j) RPInfSpace
      obtain ⟨t, ht, -⟩ := hw RPInfSpace kf
      let φW : H1Obj W →ₗ[ZMod 2] ZMod 2 :=
        (homEquivPi1 W).symm (psi W t)
      have hcomp_j : ∀ j, φW.comp (H1LinearMap (ι j)) =
          (homEquivPi1 (F j)).symm (psi (F j) (kf j)) := by
        intro j
        apply (homEquivPi1 (F j)).injective
        rw [homEquivPi1_comp (ι j) φW]
        rw [show homEquivPi1 W φW = psi W t from
          Equiv.apply_symm_apply (homEquivPi1 W) (psi W t)]
        rw [← psi_comp (ι j) t]
        rw [psi_congr (thenMap (ι j) t) (kf j) (ht j)]
        rw [Equiv.apply_symm_apply]
      let ψDS : (⨁ j, β j) →ₗ[ZMod 2] ZMod 2 :=
        DirectSum.toModule (ZMod 2) J (ZMod 2)
          (fun j => (homEquivPi1 (F j)).symm (psi (F j) (kf j)))
      have hψDS_lof : ∀ (j : J) (x : H1Obj (F j)),
          ψDS (DirectSum.lof (ZMod 2) J β j x) =
            (homEquivPi1 (F j)).symm (psi (F j) (kf j)) x := by
        intro j x
        simp [ψDS]
      have hφΦ : φW.comp Φ = ψDS := by
        apply DirectSum.linearMap_ext
        intro j
        ext x
        change φW (Φ (DirectSum.lof (ZMod 2) J β j x)) =
          ψDS (DirectSum.lof (ZMod 2) J β j x)
        rw [hΦ_lof j x, hψDS_lof j x]
        exact congrArg (fun L : H1Obj (F j) →ₗ[ZMod 2] ZMod 2 => L x) (hcomp_j j)
      have hψDS_of : ∀ (j : J) (x : H1Obj (F j)),
          ψDS (DirectSum.of β j x) =
            (homEquivPi1 (F j)).symm (psi (F j) (kf j)) x := by
        intro j x
        change (DirectSum.toAddMonoid
          (fun j => ((homEquivPi1 (F j)).symm (psi (F j) (kf j))).toAddMonoidHom)
          (DirectSum.of β j x)) = _
        rw [DirectSum.toAddMonoid_of]
        rfl
      have hphi_j0 : (homEquivPi1 (F j0)).symm (psi (F j0) (kf j0)) = φ0 := by
        have hkfj0 : kf j0 = m0 := by simp [kf]
        rw [hkfj0, hm0]
        exact Equiv.symm_apply_apply (homEquivPi1 (F j0)) φ0
      have hphi_ne : ∀ j, j ≠ j0 →
          (homEquivPi1 (F j)).symm (psi (F j) (kf j)) = 0 := by
        intro j hj
        have hkfj : kf j = constBased (F j) RPInfSpace := by simp [kf, hj]
        rw [hkfj, psi_const]
        rw [← homEquivPi1_zero (F j)]
        exact Equiv.symm_apply_apply (homEquivPi1 (F j)) 0
      have hval : ψDS w = φ0 (w j0) := by
        induction w using DirectSum.induction_on with
        | zero => simp [ψDS]
        | of i x =>
            by_cases hij : i = j0
            · subst i
              rw [hψDS_of]
              rw [hphi_j0]
              have hof : (DirectSum.of β j0 x) j0 = x := by
                rw [DirectSum.of_apply]
                simp
              rw [hof]
            · rw [hψDS_of, hphi_ne i hij]
              rw [LinearMap.zero_apply]
              have hof0 : (DirectSum.of β i x) j0 = 0 := by
                rw [DirectSum.of_apply]
                simp [hij]
              rw [hof0, map_zero]
        | add x y hx hy =>
            rw [map_add]
            rw [DirectSum.add_apply, map_add, hx, hy]
      have hψDS_eq : ψDS w = 1 := by
        rw [hval, hφ0_val]
      have hφzero : φW (Φ w) = 0 := by rw [hwΦ, map_zero φW]
      have hφone : φW (Φ w) = 1 := by
        calc φW (Φ w) = (φW.comp Φ) w := rfl
          _ = ψDS w := by rw [hφΦ]
          _ = 1 := hψDS_eq
      rw [hφzero] at hφone
      exact zero_ne_one hφone
    exact sub_eq_zero.mp hw0
  let e : (⨁ j, β j) ≃ₗ[ZMod 2] H1Obj W :=
    LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  let K : (⨁ j, β j) →+ G := DirectSum.toAddMonoid k
  let t : H1Obj W →+ G := K.comp (e.symm.toLinearMap).toAddMonoidHom
  refine ⟨t, ?_, ?_⟩
  · intro j
    ext x
    have he_lof : e (DirectSum.lof (ZMod 2) J β j x) = H1Map (ι j) x := by
      change Φ (DirectSum.lof (ZMod 2) J β j x) = H1Map (ι j) x
      exact hΦ_lof j x
    have hsymm : e.symm (H1Map (ι j) x) =
        DirectSum.lof (ZMod 2) J β j x := by
      rw [← he_lof]
      exact e.symm_apply_apply _
    dsimp [t]
    change K (e.symm (H1Map (ι j) x)) = k j x
    rw [hsymm]
    change DirectSum.toAddMonoid k (DirectSum.lof (ZMod 2) J β j x) = k j x
    rw [DirectSum.lof_eq_of]
    rw [DirectSum.toAddMonoid_of]
  · intro t' ht'
    let K : (⨁ j, β j) →+ G := DirectSum.toAddMonoid k
    have hcomp : t'.comp Φ.toAddMonoidHom = K := by
      apply DirectSum.addHom_ext
      intro j x
      have hΦ_of : Φ (DirectSum.of β j x) = H1Map (ι j) x := by
        have hlof : DirectSum.of β j x =
            DirectSum.lof (ZMod 2) J β j x := by
          rw [DirectSum.lof_eq_of]
        rw [hlof, hΦ_lof]
      have hK_of : K (DirectSum.of β j x) = k j x := by
        change DirectSum.toAddMonoid k (DirectSum.of β j x) = k j x
        rw [DirectSum.toAddMonoid_of]
      rw [hK_of]
      simp only [AddMonoidHom.comp_apply]
      rw [show Φ.toAddMonoidHom (DirectSum.of β j x) = H1Map (ι j) x from hΦ_of]
      have hcond := congrArg (fun f : H1Obj (F j) →+ G => f x) (ht' j)
      change (t'.comp (H1Map (ι j))) x = k j x at hcond
      exact hcond
    ext y
    have he : e (e.symm y) = y := e.apply_symm_apply y
    calc t' y = t' (Φ (e.symm y)) := by
          rw [show Φ (e.symm y) = y from by
            change e (e.symm y) = y
            exact he]
      _ = (t'.comp Φ.toAddMonoidHom) (e.symm y) := rfl
      _ = K (e.symm y) := by rw [hcomp]
      _ = t y := rfl


noncomputable def H1Homology : Homology where
  obj := H1Obj
  map f := H1Map f
  congr := H1Map_congr
  map_id := H1Map_id
  map_comp := H1Map_comp
  exactness := h1_exactness
  coproduct := h1_coproduct

end SectionE

end OMA.S_mo_451766_Proof

theorem OMA.solution : type_of% @OMA.S_mo_451766.main :=
  ⟨OMA.S_mo_451766_Proof.H1Homology,
    ⟨OMA.S_mo_451766_Proof.RPInfSpace, OMA.S_mo_451766_Proof.h1_RPInf_nontrivial⟩,
    fun _ g _ => OMA.S_mo_451766_Proof.h1_imageSplits g⟩
