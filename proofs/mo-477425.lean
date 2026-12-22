import OMAStatements.S_mo_477425
import Mathlib

universe u v

namespace OMA.P477425

section Triv

variable (k : Type u) (A : Type v) [CommSemiring k] [Semiring A] [Algebra k A]

def trivG : ℤ → Submodule k A := fun i => if i = 0 then ⊤ else ⊥

lemma trivG_zero : trivG k A 0 = ⊤ := if_pos rfl

lemma trivG_ne {i : ℤ} (hi : i ≠ 0) : trivG k A i = ⊥ := if_neg hi

lemma mem_trivG_zero (a : A) : a ∈ trivG k A 0 := by
  rw [trivG_zero]; exact Submodule.mem_top

lemma eq_zero_of_mem_trivG {i : ℤ} (hi : i ≠ 0) {a : A} (ha : a ∈ trivG k A i) : a = 0 := by
  rw [trivG_ne k A hi] at ha
  exact (Submodule.mem_bot k).1 ha

instance trivG_gradedMonoid : SetLike.GradedMonoid (trivG k A) where
  one_mem := mem_trivG_zero k A 1
  mul_mem := by
    intro i j gi gj hi hj
    by_cases h0 : i = 0
    · by_cases h1 : j = 0
      · subst h0; subst h1
        exact mem_trivG_zero k A _
      · rw [eq_zero_of_mem_trivG k A h1 hj, mul_zero]; exact zero_mem _
    · rw [eq_zero_of_mem_trivG k A h0 hi, zero_mul]; exact zero_mem _

def toZero : A →+ trivG k A 0 where
  toFun a := ⟨a, mem_trivG_zero k A a⟩
  map_zero' := rfl
  map_add' _ _ := rfl

instance trivG_decomposition : DirectSum.Decomposition (trivG k A) :=
  DirectSum.Decomposition.ofAddHom (trivG k A)
    ((DirectSum.of (fun i => trivG k A i) 0).comp (toZero k A))
    (by
      ext a
      simp [toZero])
    (by
      apply DirectSum.addHom_ext
      intro i y
      rcases eq_or_ne i 0 with rfl | hi
      · simp [toZero]
      · have hy : y = 0 := Subtype.ext (eq_zero_of_mem_trivG k A hi y.2)
        subst hy
        simp)

instance trivG_graded : GradedAlgebra (trivG k A) where
  toGradedMonoid := trivG_gradedMonoid k A
  toDecomposition := trivG_decomposition k A

lemma all_homog (I : Ideal A) : Ideal.IsHomogeneous (trivG k A) I := by
  intro i r hr
  by_cases hi : i = 0
  · subst hi
    rw [DirectSum.decompose_of_mem_same (trivG k A) (mem_trivG_zero k A r)]
    exact hr
  · rw [eq_zero_of_mem_trivG k A hi (DirectSum.decompose (trivG k A) r i).2]
    exact I.zero_mem

end Triv


section Core

variable (k : Type u) (A : Type v) [Field k] [CommRing A] [Algebra k A]

lemma nil_mem_rad {n : A} (hn : n * n = 0) :
    n ∈ OMA.S_mo_477425.gradedJacobsonRadical (trivG k A) := by
  unfold OMA.S_mo_477425.gradedJacobsonRadical
  rw [Submodule.mem_sInf]
  rintro I ⟨-, hne, hmax⟩
  have hI : Ideal.IsMaximal I :=
    Ideal.isMaximal_def.2 ⟨hne, fun L hL => hmax L (all_homog k A L) hL⟩
  have hmem : n * n ∈ I := by rw [hn]; exact I.zero_mem
  rcases hI.isPrime.mem_or_mem hmem with h | h <;> exact h

theorem core [Module.Finite k A] (t : k) (x : A)
    (hnil : (x * x - algebraMap k A t) * (x * x - algebraMap k A t) = 0)
    (hno : ∀ s : A, s * s ≠ algebraMap k A t)
    (hmain : type_of% @OMA.S_mo_477425.main.{u, v}) : False := by
  obtain ⟨S, hS⟩ := hmain k A (trivG k A) (fun i => inferInstance)
  have hx : x ∈ S.toSubmodule ⊔
      ((OMA.S_mo_477425.gradedJacobsonRadical (trivG k A) : Submodule A A).restrictScalars k) := by
    rw [hS.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨s, hs, j, hj, hsj⟩ := Submodule.mem_sup.1 hx
  have hjJ : j ∈ OMA.S_mo_477425.gradedJacobsonRadical (trivG k A) := hj
  have hsS : s ∈ S := hs
  have hnJ := nil_mem_rad k A hnil
  have h1 : s * s - algebraMap k A t ∈ S :=
    S.sub_mem (S.mul_mem hsS hsS) (S.algebraMap_mem t)
  have h2 : s * s - algebraMap k A t ∈ OMA.S_mo_477425.gradedJacobsonRadical (trivG k A) := by
    have e : s * s - algebraMap k A t = (x * x - algebraMap k A t) - (x + s) * j := by
      rw [← hsj]; ring
    rw [e]
    exact Ideal.sub_mem _ hnJ (Ideal.mul_mem_left _ _ hjJ)
  have h3 : s * s - algebraMap k A t = 0 :=
    Submodule.disjoint_def.1 hS.disjoint _ h1 h2
  exact hno s (sub_eq_zero.1 h3)

end Core

section Concrete

abbrev A0 (k : Type u) [Field k] (t : k) : Type u :=
  QuadraticAlgebra (QuadraticAlgebra k (t * t) 0) ⟨0, 1⟩ 0

lemma A0_no_sqrt {k : Type u} [Field k] (h2 : (2 : k) = 0) (t : k) (ht : ¬ IsSquare t)
    (s : A0 k t) : s * s ≠ algebraMap k (A0 k t) t := by
  intro h
  have h' := congrArg (fun z : A0 k t => z.re.re) h
  have e : ((algebraMap k (A0 k t)) t).re.re = t := rfl
  simp at h'
  rw [e] at h'
  apply ht
  refine ⟨s.re.re + t * s.re.im, ?_⟩
  linear_combination (-1 : k) * h' + (t ^ 2 * s.im.re * s.im.im - s.re.re * t * s.re.im) * h2

lemma A0_nil {k : Type u} [Field k] (h2 : (2 : k) = 0) (t : k) :
    ((⟨0, 1⟩ : A0 k t) * ⟨0, 1⟩ - algebraMap k (A0 k t) t) *
      ((⟨0, 1⟩ : A0 k t) * ⟨0, 1⟩ - algebraMap k (A0 k t) t) = 0 := by
  have e1 : ((algebraMap k (A0 k t)) t).re = algebraMap k (QuadraticAlgebra k (t * t) 0) t := rfl
  have e2 : ((algebraMap k (A0 k t)) t).im = 0 := rfl
  ext <;> simp [e1, e2]
  · linear_combination (t * t) * h2
  · linear_combination (-t) * h2

lemma X_not_sq : ¬ IsSquare (RatFunc.X : RatFunc (ZMod 2)) := by
  rintro ⟨f, hf⟩
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hf
    exact RatFunc.X_ne_zero hf
  have h := congrArg RatFunc.intDegree hf
  rw [RatFunc.intDegree_X, RatFunc.intDegree_mul hf0 hf0] at h
  omega

lemma two_eq_zero_K : (2 : RatFunc (ZMod 2)) = 0 := by
  exact CharTwo.two_eq_zero

abbrev K0 : Type := RatFunc (ZMod 2)

abbrev AX : Type := A0 K0 RatFunc.X

instance AX_finite : Module.Finite K0 AX :=
  Module.Finite.trans (QuadraticAlgebra K0 (RatFunc.X * RatFunc.X) 0) AX

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_477425.main.{u, v}) := by
  intro h
  let _alg : Algebra (ULift.{u} K0) (ULift.{v} AX) := ULift.algebra' K0 (ULift.{v} AX)
  have _fin : Module.Finite (ULift.{u} K0) (ULift.{v} AX) :=
    Module.Finite.of_equiv_equiv (ULift.ringEquiv.symm : K0 ≃+* ULift.{u} K0)
      (ULift.ringEquiv.symm : AX ≃+* ULift.{v} AX) (RingHom.ext fun _ => rfl)
  refine core (ULift.{u} K0) (ULift.{v} AX) (ULift.up RatFunc.X) (ULift.up ⟨0, 1⟩) ?_ ?_ h
  · exact congrArg ULift.up (A0_nil two_eq_zero_K RatFunc.X)
  · intro s hs
    exact A0_no_sqrt two_eq_zero_K RatFunc.X X_not_sq s.down (congrArg ULift.down hs)

end Concrete

end OMA.P477425

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477425.main) := by
  exact OMA.P477425.disproof_aux
