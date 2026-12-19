import OMAStatements.S_mo_486207
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms

open OMA.S_mo_486207

namespace Cohomology486207

variable {A : Type} [CommRing A] {r s : ℕ} (D : Matrix (Fin s) (Fin r) A)
  {M : Type} [AddCommGroup M] [Module A M]

noncomputable section

abbrev rel := LinearMap.range (Matrix.mulVecLin D.transpose)

def gen (j : Fin r) : repMod D := (rel D).mkQ (Pi.single j 1)

lemma expand (v : Fin r → A) :
    ∑ j, v j • gen D j = (rel D).mkQ v := by
  unfold gen
  simp only [← map_smul, ← map_sum]
  congr 1
  funext i
  simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]

def evaluate (M : Type) [AddCommGroup M] [Module A M] :
    (repMod D →ₗ[A] M) →ₗ[A] H0 D M where
  toFun f := ⟨fun j => f (gen D j), by
    rw [LinearMap.mem_ker]
    funext i
    change ∑ j, D i j • f (gen D j) = 0
    simp only [← map_smul, ← map_sum, expand]
    have h : (rel D).mkQ (D i) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨Pi.single i 1, by simp; rfl⟩
    rw [h, map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma eval_inj : Function.Injective (evaluate D M) := by
  intro f g h
  have he (j : Fin r) : f (gen D j) = g (gen D j) :=
    congr_fun (congrArg Subtype.val h) j
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := (rel D).mkQ_surjective x
  rw [← expand]
  simp only [map_sum, map_smul, he]

def fromVec (v : H0 D M) : repMod D →ₗ[A] M :=
  (rel D).liftQ
    { toFun := fun w => ∑ j, w j • v.val j
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, mul_smul] }
    (by
      rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      change ∑ j, Matrix.mulVecLin D.transpose y j • v.val j = 0
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hv : ∑ j, D i j • v.val j = 0 := congr_fun (LinearMap.mem_ker.mp v.property) i
      simp_rw [mul_comm _ (y i), mul_smul, ← Finset.smul_sum, hv, smul_zero])

lemma eval_bij : Function.Bijective (evaluate D M) := by
  refine ⟨eval_inj D, fun v => ⟨fromVec D v, ?_⟩⟩
  apply Subtype.ext
  funext j
  change fromVec D v (gen D j) = v.val j
  simp [fromVec, gen, Submodule.liftQ_apply, Pi.single_apply, ite_smul]

lemma dual_gen (u : H0 D A) (j : Fin r) : dualUnit D u (gen D j) = u.val j := by
  simp [dualUnit, gen, Submodule.liftQ_apply, Pi.single_apply]

lemma pull_iff (u : H0 D A) :
    Function.Bijective (pullbackMap D u M) ↔
      Function.Bijective (fun m : M => (dualUnit D u).smulRight m) := by
  have he : ⇑(pullbackMap D u M) =
      evaluate D M ∘ (fun m : M => (dualUnit D u).smulRight m) := by
    funext m
    apply Subtype.ext
    funext j
    change u.val j • m = dualUnit D u (gen D j) • m
    rw [dual_gen]
  rw [he]
  exact Function.Bijective.of_comp_iff' (eval_bij D) _

variable {Q : Type} [AddCommGroup Q] [Module A Q]

lemma fiber_test [Module.Finite A Q] (φ : Q →ₗ[A] A)
    (h : ∀ (I : Ideal A) [I.IsMaximal],
      Function.Bijective (fun m : A ⧸ I => φ.smulRight m)) :
    ∃ q : Q, φ q = 1 ∧ ∀ x, φ x • q = x := by
  have ht : LinearMap.range φ = ⊤ := by
    by_contra hn
    obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal (LinearMap.range φ) hn
    have hz : I.mkQ 1 = 0 := by
      apply (h I).1
      apply LinearMap.ext
      intro x
      change φ x • I.mkQ 1 = φ x • (0 : A ⧸ I)
      rw [smul_zero, ← map_smul, smul_eq_mul, mul_one, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hle ⟨x, rfl⟩
    exact hI.ne_top (I.eq_top_iff_one.mpr ((Submodule.Quotient.mk_eq_zero I).mp hz))
  obtain ⟨q, hq⟩ := LinearMap.range_eq_top.mp ht 1
  refine ⟨q, hq, ?_⟩
  have hs : Submodule.span A {q} = ⊤ := by
    rcases eq_top_or_exists_le_coatom (Submodule.span A {q}) with he | ⟨P, hP, hp⟩
    · exact he
    have hsimple : IsSimpleModule A (Q ⧸ P) := isSimpleModule_iff_isCoatom.mpr hP
    obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hsimple
    obtain ⟨m, hm⟩ := (h I).2 (e.toLinearMap.comp P.mkQ)
    have he (x : Q) : φ x • m = e (P.mkQ x) := DFunLike.congr_fun hm x
    have hzero : P.mkQ q = 0 :=
      (Submodule.Quotient.mk_eq_zero P).mpr (hp (Submodule.mem_span_singleton_self q))
    have hm0 := he q
    rw [hq, one_smul, hzero, map_zero] at hm0
    exfalso
    apply hP.1
    apply top_unique
    intro x _
    apply (Submodule.Quotient.mk_eq_zero P).mp
    apply e.injective
    change e (P.mkQ x) = e 0
    rw [← he, hm0, smul_zero, map_zero]
  intro x
  have hx : x ∈ Submodule.span A {q} := by rw [hs]; trivial
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [map_smul, hq, smul_eq_mul, mul_one]

lemma all_modules (φ : Q →ₗ[A] A) (q : Q) (hq : φ q = 1)
    (he : ∀ x, φ x • q = x) :
    Function.Bijective (fun m : M => φ.smulRight m) := by
  constructor
  · intro m n h
    have hh : φ q • m = φ q • n := DFunLike.congr_fun h q
    simpa [hq] using hh
  · intro f
    refine ⟨f q, LinearMap.ext fun x => ?_⟩
    change φ x • f q = f x
    rw [← map_smul, he]

abbrev twoMatrix : Matrix (Fin 1) (Fin 1) (ZMod 4) := Matrix.of fun _ _ => 2

lemma twoFiber (I : Ideal (ZMod 4)) [hI : I.IsMaximal] :
    Nonempty (H0 twoMatrix (ZMod 4 ⧸ I) ≃ₗ[ZMod 4] (ZMod 4 ⧸ I)) := by
  have ht : (2 : ZMod 4) ∈ I :=
    or_self_iff.mp (hI.isPrime.mem_or_mem_of_mul_eq_zero (by decide))
  have hz (x : ZMod 4 ⧸ I) : (2 : ZMod 4) • x = 0 := by
    obtain ⟨a, rfl⟩ := I.mkQ_surjective x
    rw [← map_smul, smul_eq_mul, mul_comm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact I.mul_mem_left a ht
  exact ⟨{
    toFun := fun v => v.val 0
    invFun := fun x => ⟨fun _ => x, by
      rw [LinearMap.mem_ker]
      funext i
      simp [dM, twoMatrix, hz]⟩
    left_inv := fun v => Subtype.ext (funext fun j => congrArg v.val (Subsingleton.elim 0 j))
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }⟩

lemma twoFailure (u : H0 twoMatrix (ZMod 4)) :
    ¬ Function.Bijective (pullbackMap twoMatrix u (ZMod 4)) := by
  intro h
  have he : (2 : ZMod 4) = 0 := by
    apply h.1
    apply Subtype.ext
    funext j
    change u.val j * 2 = u.val j * 0
    rw [mul_zero, mul_comm]
    have hu := congr_fun (LinearMap.mem_ker.mp u.property) j
    simpa [dM, twoMatrix, smul_eq_mul, Subsingleton.elim j (0 : Fin 1)] using hu
  exact (by decide : (2 : ZMod 4) ≠ 0) he

variable {k : ℕ} [NeZero k]

open Fin.NatCast in
lemma cycle_const {X : Type} (f : Fin k → X) (h : ∀ i, f i = f (i + 1)) (i : Fin k) :
    f i = f 0 := by
  have hn (n : ℕ) : f (n : Fin k) = f 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.cast_succ, ← h, ih]
  simpa using hn i.val

lemma diff_apply (v : Fin k → M) (i : Fin k) :
    dM (neronGonDiff A k) M v i = v i - v (i + 1) := by
  simp [dM, neronGonDiff, sub_smul, Finset.sum_sub_distrib, ite_smul]

lemma gon_bij : Function.Bijective (pullbackMap (neronGonDiff A k) (neronGonUnit A k) M) := by
  constructor
  · intro x y he
    have hh := congr_fun (congrArg Subtype.val he) 0
    simpa [pullbackMap, neronGonUnit] using hh
  · intro v
    refine ⟨v.val 0, Subtype.ext (funext fun i => ?_)⟩
    have hv (j : Fin k) : v.val j = v.val (j + 1) := by
      apply sub_eq_zero.mp
      rw [← diff_apply (A := A)]
      exact congr_fun (LinearMap.mem_ker.mp v.property) j
    change (1 : A) • v.val 0 = v.val i
    rw [one_smul, cycle_const v.val hv i]

lemma gon_quotient :
    Nonempty (((Fin k → M) ⧸ LinearMap.range (dM (neronGonDiff A k) M)) ≃ₗ[A] M) := by
  let P := LinearMap.range (dM (neronGonDiff A k) M)
  let total : (Fin k → M) →ₗ[A] M :=
    { toFun := fun v => ∑ i, v i
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum] }
  have ht : P ≤ LinearMap.ker total := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    change ∑ i, dM (neronGonDiff A k) M v i = 0
    simp only [diff_apply, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : Fin k)) v).symm
  let place (i : Fin k) : M →ₗ[A] (Fin k → M) :=
    LinearMap.single (R := A) (φ := fun _ : Fin k => M) i
  have adj (x : M) (i : Fin k) : P.mkQ (place i x) = P.mkQ (place (i + 1) x) := by
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨-place (i + 1) x, ?_⟩
    funext j
    rw [diff_apply]
    simp [place, Pi.single_apply, sub_eq_add_neg, add_comm]
  have same (x : M) (i : Fin k) : P.mkQ (place i x) = P.mkQ (place 0 x) :=
    cycle_const (fun l => P.mkQ (place l x)) (adj x) i
  refine ⟨{ P.liftQ total ht with
    invFun := fun x => P.mkQ (place 0 x)
    left_inv := ?_
    right_inv := ?_ }⟩
  · intro y
    obtain ⟨v, rfl⟩ := P.mkQ_surjective y
    change P.mkQ (place 0 (∑ i, v i)) = P.mkQ v
    rw [map_sum, map_sum]
    calc
      _ = ∑ i, P.mkQ (place i (v i)) :=
        Finset.sum_congr rfl fun i _ => (same _ i).symm
      _ = P.mkQ v := by
        rw [← map_sum]
        congr 1
        funext j
        simp [place, Finset.sum_apply, Pi.single_apply]
  · intro x
    change ∑ i, place 0 x i = x
    simp [place, Pi.single_apply]

end

end Cohomology486207

open Cohomology486207

theorem OMA.solution : type_of% @OMA.S_mo_486207.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro A _ r s D M _ _
    exact ⟨⟨(LinearEquiv.ofBijective (evaluate D M) (eval_bij D)).symm⟩, inferInstance⟩
  · intro A _ r s D u h
    obtain ⟨q, hq, he⟩ := fiber_test (dualUnit D u)
      (fun I _ => (pull_iff D u).mp (h I))
    have hall (M : Type) [AddCommGroup M] [Module A M] :
        Function.Bijective (pullbackMap D u M) :=
      (pull_iff D u).mpr (all_modules _ q hq he)
    refine ⟨⟨?_, ?_⟩, hall, fun B _ _ => hall B⟩
    · intro x y hxy
      exact (he x).symm.trans ((congrArg (fun a : A => a • q) hxy).trans (he y))
    · intro a
      exact ⟨a • q, by rw [map_smul, hq, smul_eq_mul, mul_one]⟩
  · intro A _ r s D u h I _
    exact h (A ⧸ I)
  · exact ⟨twoFiber, twoFailure⟩
  · intro A _ k _ M _ _
    exact ⟨gon_bij, gon_quotient⟩
