import OMAStatements.S_mo_417425
import Mathlib

-- Problem: mo-417425
-- Upstream: https://mathoverflow.net/questions/417425
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open NumberField OMA.S_mo_417425
open scoped MatrixGroups NumberField

namespace OMA.Aux_mo_417425
open Matrix.GeneralLinearGroup
variable {K : Type} [Field K] {d : ℕ}

lemma inj (w : RealPlace K) : Function.Injective (realInt w) :=
  (InfinitePlace.embedding_of_isReal w.2).injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)

lemma uinj (w : RealPlace K) : Function.Injective (realUnit w) := by
  intro a b h
  exact Units.ext (inj w (congrArg Units.val h))

lemma root (d : ℕ) (u : ℝˣ) (hu : 0 < (u : ℝ)) : ∃ t : ℝˣ, t ^ (d+1) = u := by
  refine ⟨Units.mk0 ((u : ℝ) ^ (((d+1 : ℕ) : ℝ)⁻¹)) (Real.rpow_pos_of_pos hu _).ne', ?_⟩
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact Real.rpow_inv_natCast_pow hu.le (Nat.succ_ne_zero d)

lemma emul (g h : GL (Fin (d+1)) (𝓞 K)) : embed (g*h) = embed g * embed h := by
  funext w
  exact Matrix.GeneralLinearGroup.map_mul _ _ _

lemma comm (t : RealPlace K → ℝˣ) (x : Arch K d) :
    OMA.S_mo_417425.scalar t * x = x * OMA.S_mo_417425.scalar t := by
  funext w
  exact scalar_commute _ _

lemma diag (g : GL (Fin (d+1)) (𝓞 K)) (t : RealPlace K → ℝˣ)
    (h : embed g = OMA.S_mo_417425.scalar t) (w : RealPlace K) :
    realInt w (g.val 0 0) = (t w).val := by
  have e := congrArg (fun a : GL (Fin (d+1)) ℝ => a.val 0 0) (congrFun h w)
  simpa [embed, OMA.S_mo_417425.scalar, Matrix.GeneralLinearGroup.map, Matrix.scalar] using e

lemma descend (w : RealPlace K) (g : GL (Fin (d+1)) (𝓞 K)) (t : RealPlace K → ℝˣ)
    (h : embed g = OMA.S_mo_417425.scalar t) :
    ∃ v : (𝓞 K)ˣ, t = fun z => realUnit z v := by
  have hi : embed g⁻¹ = OMA.S_mo_417425.scalar t⁻¹ := by
    funext z
    simp only [embed, OMA.S_mo_417425.scalar,
      Pi.inv_apply, map_inv]
    exact congrArg Inv.inv (congrFun h z)
  have e : g.val 0 0 * g⁻¹.val 0 0 = 1 := by
    apply inj w
    rw [map_mul, diag g t h, diag _ _ hi, map_one, Pi.inv_apply, Units.mul_inv]
  refine ⟨⟨_, _, e, (mul_comm _ _).trans e⟩, ?_⟩
  funext z
  exact Units.ext (diag g t h z).symm

lemma obstruction [NumberField K] (hr : Nontrivial (RealPlace K)) (hd : 2 < d+1) :
    ∃ u : (𝓞 K)ˣ, positive u ∧ ∀ v : (𝓞 K)ˣ, v ^ (d+1) ≠ u := by
  classical
  have : Nontrivial (InfinitePlace K) := Subtype.val_injective.nontrivial
    (α := RealPlace K)
  let i : Fin (Units.rank K) := ⟨0, by
    unfold Units.rank
    have := Fintype.one_lt_card (α := InfinitePlace K)
    omega⟩
  let a := Units.fundSystem K i
  refine ⟨a^2, fun w => ?_, fun v hv => ?_⟩
  · rw [map_pow, Units.val_pow_eq_pow_val]
    exact sq_pos_of_ne_zero (Units.ne_zero _)
  let : Module ℤ (Additive ((𝓞 K)ˣ ⧸ Units.torsion K)) := AddCommGroup.toIntModule (Additive ((𝓞 K)ˣ ⧸ Units.torsion K))
  let q := QuotientGroup.mk' (Units.torsion K)
  have e : (d+1) • Additive.ofMul (q v) = 2 • Units.basisModTorsion K i := by
    rw [← Units.fundSystem_mk, ← ofMul_pow, ← ofMul_pow, ← map_pow, hv]
    exact congrArg Additive.ofMul (map_pow q a 2)
  have f := congrArg (fun x => (Units.basisModTorsion K).repr x i) e
  simp at f
  have hdiv : ((d+1 : ℕ) : ℤ) ∣ 2 := by
    refine ⟨(Units.basisModTorsion K).repr (Additive.ofMul (q v)) i, ?_⟩
    push_cast
    exact f.symm
  have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hdiv
  omega
end OMA.Aux_mo_417425

open OMA.Aux_mo_417425
open Matrix.GeneralLinearGroup (det)

theorem OMA.solution : type_of% @OMA.S_mo_417425.main := by
  classical
  intro K _ _ d
  have lift (u : (𝓞 K)ˣ) : det (detLift d u) = u :=
    (Matrix.GeneralLinearGroup.det_surjective u).choose_spec
  have calcDet (t : RealPlace K → ℝˣ) (g : GL (Fin (d+1)) (𝓞 K))
      (x : Arch K d) (w : RealPlace K) :
      det ((scalar t * embed g * x : Arch K d) w) =
        t w ^ (d+1) * realUnit w (det g) * det (x w) := by
    simp only [Pi.mul_apply, map_mul, scalar, embed, Matrix.GeneralLinearGroup.det_scalar,
      Fintype.card_fin, Matrix.GeneralLinearGroup.map_det, realUnit]
  let P := ∀ x y : Arch K d, special x → special y → sameGL x y → sameSL x y
  have criterion (w : RealPlace K) : P ↔
      ∀ (u : (𝓞 K)ˣ) (t : RealPlace K → ℝˣ), positive u → Roots d u t →
        ∃ v : (𝓞 K)ˣ, t = fun z => realUnit z v := by
    constructor
    · intro hp u t hu ht
      have hs : special (scalar t⁻¹ * embed (detLift d u) * (1 : Arch K d)) := by
        intro z
        rw [calcDet, lift, Pi.inv_apply, inv_pow, ht z, inv_mul_cancel, Pi.one_apply,
          map_one, one_mul]
      obtain ⟨g, -, hg⟩ := hp 1 _ (fun z => map_one det) hs
        ⟨detLift d u, t⁻¹, by rwa [lift], rfl⟩
      simp only [mul_one] at hg
      apply descend w (detLift d u * g⁻¹) t
      rw [emul]
      have hi : embed g⁻¹ = (embed g)⁻¹ := by
        funext z
        exact Matrix.GeneralLinearGroup.map_inv _ _
      have si : scalar t⁻¹ = (scalar t : Arch K d)⁻¹ := by
        funext z
        exact map_inv _ _
      rw [hi, ← hg, si, mul_inv_rev, inv_inv, mul_inv_cancel_left]
    · rintro hp x _ hx hy ⟨g,t,hg,rfl⟩
      have e (z : RealPlace K) := hy z
      unfold special at hx
      simp only [calcDet, hx, mul_one] at e
      obtain ⟨v,hv⟩ := hp _ t⁻¹ hg (fun z => by
        rw [Pi.inv_apply, inv_pow]
        exact (inv_eq_of_mul_eq_one_right (e z)))
      refine ⟨Matrix.GeneralLinearGroup.scalar _ v⁻¹ * g, ?_, ?_⟩
      · apply uinj w
        rw [map_mul, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, map_mul,
          map_pow, map_inv, ← show (t w)⁻¹ = realUnit w v from congrFun hv w, inv_inv]
        rw [map_one]
        exact e w
      · rw [emul]
        congr 2
        funext z
        simp only [embed, Matrix.GeneralLinearGroup.map_scalar, scalar]
        change _ = Matrix.GeneralLinearGroup.scalar _ (realUnit z v⁻¹)
        rw [map_inv, ← show (t z)⁻¹ = realUnit z v from congrFun hv z, inv_inv]
  refine ⟨?_, ?_, fun ⟨w⟩ => criterion w, ?_, ?_⟩
  · intro y hy
    choose t ht using fun w => root d (det (y w)) (hy w)
    refine ⟨scalar t⁻¹ * embed 1 * y, ?_, 1, t⁻¹, ?_, rfl⟩
    · intro w
      rw [calcDet, map_one, map_one, mul_one, Pi.inv_apply, inv_pow, ht, inv_mul_cancel]
    · intro w
      rw [map_one, map_one]
      exact zero_lt_one
  · intro x y hx hy
    constructor
    · rintro ⟨g,t,hg,rfl⟩
      refine ⟨det g, t⁻¹, hg, ?_, g * (detLift d (det g))⁻¹, ?_, ?_⟩
      · intro w
        have e := hy w
        rw [calcDet, hx, mul_one] at e
        rw [Pi.inv_apply, inv_pow]
        exact inv_eq_of_mul_eq_one_right e
      · rw [map_mul, map_inv, lift, mul_inv_cancel]
      · rw [inv_inv, ← mul_assoc, ← mul_assoc, ← comm t, mul_assoc (scalar t) (embed (g * _)),
          ← emul, inv_mul_cancel_right]
    · rintro ⟨u,t,hu,-,g,hg,rfl⟩
      refine ⟨g * detLift d u, t⁻¹, ?_, ?_⟩
      · rwa [map_mul, hg, one_mul, lift]
      · rw [emul, ← mul_assoc, ← mul_assoc, ← comm t⁻¹, mul_assoc (scalar t⁻¹)]
  · intro hr he
    obtain ⟨a,b,hab⟩ := exists_pair_ne (RealPlace K)
    by_contra! h
    have hp : P := fun x y hx hy hg => h x y hx hy hg
    let t : RealPlace K → ℝˣ := fun z => if z = a then -1 else 1
    obtain ⟨v,hv⟩ := (criterion a).mp hp 1 t (fun z => by rw [map_one]; exact zero_lt_one)
      (fun z => by simp [t, apply_ite (· ^ (d+1)), he.neg_one_pow])
    have ev : v = 1 := uinj b (by simpa [t, hab.symm] using (congrFun hv b).symm)
    have ea := congrArg Units.val (congrFun hv a)
    norm_num [t, ev] at ea
  · intro hr hd
    have ho := obstruction (K := K) hr hd
    refine ⟨ho, ?_⟩
    obtain ⟨u,hu,hn⟩ := ho
    choose t ht using fun z => root d (realUnit z u) (hu z)
    obtain ⟨w⟩ := (inferInstance : Nonempty (RealPlace K))
    by_contra! h
    have hp : P := fun x y hx hy hg => h x y hx hy hg
    obtain ⟨v,hv⟩ := (criterion w).mp hp u t hu ht
    apply hn v
    apply uinj w
    rw [map_pow, ← congrFun hv w, ht]
