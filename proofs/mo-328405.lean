import OMAStatements.S_mo_328405
import Mathlib

-- Problem: mo-328405
-- Upstream: https://mathoverflow.net/questions/328405
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_328405
open scoped TensorProduct
open UniversalEnvelopingAlgebra Algebra.TensorProduct

namespace OMA.Aux_mo_328405

variable {R : Type} [CommRing R] {L : Type} [LieRing L] [LieAlgebra R L]
abbrev U := UniversalEnvelopingAlgebra

lemma extend {A : Type} [Ring A] [Algebra R A] (g : U R L →ₐ[R] A) (z : A)
    (hz : ∀ x : L, g (ι R x) * z = z * g (ι R x)) (u : U R L) :
    g u * z = z * g u := by
  let S := Subalgebra.centralizer R ({z} : Set A)
  let _ : LieRing S := LieRing.ofAssociativeRing
  let f : L →ₗ⁅R⁆ S :=
    { toFun := fun x => ⟨g (ι R x), (Subalgebra.mem_centralizer_iff R).2 (by
        rintro _ rfl
        exact (hz x).symm)⟩
      map_add' := by intros; apply Subtype.ext; simp
      map_smul' := by intros; apply Subtype.ext; simp
      map_lie' := by
        intros
        apply Subtype.ext
        simp [LieHom.map_lie, LieRing.of_associative_ring_bracket] }
  have eq : S.val.comp (lift R f) = g := by
    let _ : LieRing A := LieRing.ofAssociativeRing
    apply hom_ext
    apply LieHom.ext
    intro x
    change S.val (lift R f (ι R x)) = g (ι R x)
    rw [lift_ι_apply]
    rfl
  rw [← eq]
  exact ((Subalgebra.mem_centralizer_iff R).1 (lift R f u).property z rfl).symm

lemma gen {z : U R L ⊗[R] U R L} :
    z ∈ diagCentralizer R L ↔ ∀ x : L,
      diagCoproduct R L (ι R x) * z = z * diagCoproduct R L (ι R x) := by
  unfold diagCentralizer
  rw [Subalgebra.mem_centralizer_iff]
  constructor
  · exact fun h x => h _ ⟨ι R x, rfl⟩
  · rintro h _ ⟨u, rfl⟩
    exact extend _ z h u

lemma delta (R : Type) [CommRing R] (x : L) [LieAlgebra R L] :
    diagCoproduct R L (ι R x) = ι R x ⊗ₜ[R] (1 : U R L) + (1 : U R L) ⊗ₜ[R] ι R x := by
  unfold diagCoproduct
  rw [lift_ι_apply]
  rfl

lemma flip (R : Type) [CommRing R] (L : Type) [LieRing L] [LieAlgebra R L] :
    (Algebra.TensorProduct.comm R (U R L) (U R L)).toAlgHom.comp (diagCoproduct R L) =
      diagCoproduct R L := by
  let _ : LieRing (U R L ⊗[R] U R L) := LieRing.ofAssociativeRing
  apply hom_ext
  apply LieHom.ext
  intro x
  change Algebra.TensorProduct.comm R _ _ (diagCoproduct R L (ι R x)) = _
  rw [delta, map_add, comm_tmul, comm_tmul, add_comm]
  exact (delta R x).symm

lemma actionT (R : Type) [CommRing R] (x y z : L) [LieAlgebra R L] :
    diagCoproduct R L (ι R x) * (ι R y ⊗ₜ[R] ι R z) -
    (ι R y ⊗ₜ[R] ι R z) * diagCoproduct R L (ι R x) =
    ι R ⁅x,y⁆ ⊗ₜ[R] ι R z + ι R y ⊗ₜ[R] ι R ⁅x,z⁆ := by
  simp only [delta, LieHom.map_lie, LieRing.of_associative_ring_bracket,
    add_mul, mul_add, tmul_mul_tmul, mul_one, one_mul, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub]
  abel

lemma actionU (R : Type) [CommRing R] (x y z : L) [LieAlgebra R L] :
    ι R x * (ι R y * ι R z) - (ι R y * ι R z) * ι R x =
    ι R ⁅x,y⁆ * ι R z + ι R y * ι R ⁅x,z⁆ := by
  simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, sub_mul, mul_sub, mul_assoc]
  abel

lemma polar (R : Type) [CommRing R] (y z : L) [LieAlgebra R L] :
    diagCoproduct R L (ι R y * ι R z) =
    includeLeft (S := R) (ι R y * ι R z) + includeRight (ι R y * ι R z) +
    ι R y ⊗ₜ[R] ι R z + ι R z ⊗ₜ[R] ι R y := by
  rw [map_mul, delta, delta]
  simp only [includeLeft_apply, includeRight_apply, add_mul, mul_add, tmul_mul_tmul,
    one_mul, mul_one]
  abel

lemma centers (c : U R L) (hc : c ∈ Subalgebra.center R (U R L)) :
    includeLeft (S := R) c ∈ Subalgebra.center R (U R L ⊗[R] U R L) ∧
    includeRight c ∈ Subalgebra.center R (U R L ⊗[R] U R L) := by
  rw [Subalgebra.mem_center_iff] at hc
  constructor <;> rw [Subalgebra.mem_center_iff] <;> intro t <;>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp only [includeLeft_apply, includeRight_apply, tmul_mul_tmul,
        hc, mul_one, one_mul]
    | add a b ha hb => rw [add_mul, mul_add, ha, hb]

lemma eps (R : Type) [CommRing R] (x : L) [LieAlgebra R L] :
    counit R L (ι R x) = 0 := by
  unfold counit
  rw [lift_ι_apply]
  rfl

lemma spanComm {A : Type} [Ring A] [Algebra R A] (g : U R L →ₐ[R] A) (z : A)
    {h e f : L} (hs : ∀ x : L, ∃ a b c : R, x = a • h + b • e + c • f)
    (H : ∀ x ∈ ({h,e,f} : Set L), g (ι R x) * z - z * g (ι R x) = 0)
    (x : L) : g (ι R x) * z = z * g (ι R x) := by
  obtain ⟨a,b,c,rfl⟩ := hs x
  simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    sub_eq_zero.mp (H h (by simp)), sub_eq_zero.mp (H e (by simp)), sub_eq_zero.mp (H f (by simp))]

lemma distrib {A : Type} [Ring A] (x y z : A) :
    x * (y + z) - (y + z) * x = (x*y-y*x) + (x*z-z*x) := by
  rw [mul_add, add_mul]
  abel

end OMA.Aux_mo_328405

open OMA.Aux_mo_328405

theorem OMA.solution : type_of% @OMA.S_mo_328405.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ L _ _
    ext z
    rw [gen, Subalgebra.mem_centralizer_iff]
    exact Set.forall_mem_range
  · intro R _ L _ _
    let _ : LieRing (U R L) := LieRing.ofAssociativeRing
    refine ⟨flip R L, ?_, ?_, ?_⟩
    · apply hom_ext
      apply LieHom.ext
      intro x
      change Algebra.TensorProduct.lid R _ (Algebra.TensorProduct.map (counit R L) (AlgHom.id R (U R L))
        (diagCoproduct R L (ι R x))) = ι R x
      simp only [delta, map_add, map_tmul, eps, map_one, AlgHom.id_apply, lid_tmul,
        zero_smul, one_smul, zero_add]
    · apply hom_ext
      apply LieHom.ext
      intro x
      change Algebra.TensorProduct.rid R R _ (Algebra.TensorProduct.map (AlgHom.id R (U R L)) (counit R L)
        (diagCoproduct R L (ι R x))) = ι R x
      simp only [delta, map_add, map_tmul, eps, map_one, AlgHom.id_apply, rid_tmul,
        zero_smul, one_smul, add_zero]
    · intro z
      rw [gen, gen]
      apply forall_congr'
      intro x
      let t := Algebra.TensorProduct.comm R (U R L) (U R L)
      have ht : t (diagCoproduct R L (ι R x)) = diagCoproduct R L (ι R x) :=
        DFunLike.congr_fun (flip R L) (ι R x)
      rw [← t.injective.eq_iff (a := diagCoproduct R L (ι R x) * z), map_mul, map_mul, ht]
  · intro R _ L _ _ c hc
    obtain ⟨hl, hr⟩ := centers c hc
    refine ⟨hl, hr, gen.mpr fun _ => Subalgebra.mem_center_iff.mp hl _,
      gen.mpr fun _ => Subalgebra.mem_center_iff.mp hr _, gen.mpr fun x => ?_⟩
    rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp hc]
  · intro R _ L _ _ n e f H
    constructor
    · apply gen.mpr
      intro x
      apply sub_eq_zero.mp
      unfold splitCasimir
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      simp only [actionT]
      exact H x
    · unfold quadraticCasimir splitCasimir
      simp only [map_sum, polar, Finset.sum_add_distrib]
  · intro R _ L _ _ h e f he hf ef hs
    have eh : ⁅e,h⁆ = -((2 : R) • e) := by rw [← lie_skew e h, he]
    have fh : ⁅f,h⁆ = (2 : R) • f := by rw [← lie_skew f h, hf, neg_neg]
    have fe : ⁅f,e⁆ = -h := by rw [← lie_skew f e, ef]
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply gen.mpr
      apply spanComm _ _ hs
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx | hx
      all_goals
        subst x
        simp only [sl2SplitCasimir, two_smul, distrib, actionT, lie_self, he, hf, ef,
          eh, fh, fe, map_add, map_neg, map_zero, TensorProduct.add_tmul,
          TensorProduct.tmul_add, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
          TensorProduct.zero_tmul, TensorProduct.tmul_zero]
        abel
    · simp only [sl2SplitCasimir, map_add, map_smul, comm_tmul]
      abel
    · rw [Subalgebra.mem_center_iff]
      apply extend (AlgHom.id R (U R L))
      apply spanComm _ _ hs
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx | hx
      all_goals
        subst x
        simp only [AlgHom.id_apply, sl2QuadraticCasimir, two_smul, distrib, actionU]
        simp only [two_smul,
          lie_self, he, hf, ef, eh, fh, fe, map_add, map_neg, map_zero, add_mul,
          mul_add, neg_mul, mul_neg, zero_mul, mul_zero]
        abel
    · simp only [sl2QuadraticCasimir, sl2SplitCasimir, two_smul, map_add, polar]
      abel
  · intro R _ L _ _ H
    have central (x : L) : ι R x ∈ Subalgebra.center R (U R L) := by
      rw [Subalgebra.mem_center_iff]
      apply extend (AlgHom.id R (U R L))
      intro y
      apply sub_eq_zero.mp
      simpa only [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_zero,
        AlgHom.id_apply] using congrArg (ι R) (H y x)
    apply top_unique
    intro z _
    apply gen.mpr
    intro x
    obtain ⟨hl,hr⟩ := centers _ (central x)
    have h1 := Subalgebra.mem_center_iff.mp hl z
    have h2 := Subalgebra.mem_center_iff.mp hr z
    rw [delta, add_mul, mul_add]
    exact congrArg₂ (· + ·) h1.symm h2.symm
