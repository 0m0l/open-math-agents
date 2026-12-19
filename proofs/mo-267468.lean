import OMAStatements.S_mo_267468
import Mathlib

open OMA.S_mo_267468

namespace OMA.Aux267468

abbrev M := Matrix (Fin 2) (Fin 2) ℤ

def emb : GaussianInt →+* M where
  toFun z := !![z.re, -z.im; z.im, z.re]
  map_zero' := by decide
  map_one' := by decide
  map_add' z w := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_mul' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring

abbrev S := emb.range

def iso : GaussianInt ≃+* S :=
  RingEquiv.ofLeftInverse (g := fun m : M => (⟨m 0 0,m 1 0⟩ : GaussianInt))
    (show Function.LeftInverse _ emb by intro z; rfl)

theorem iso_coe (z : GaussianInt) : ((iso z : S) : M) = emb z := rfl
theorem rr_coe (z : GaussianInt) : ((emb.rangeRestrict z : S) : M) = emb z := rfl

def basisL (j : Fin 2) : M := Matrix.single 0 j 1
def basisR (j : Fin 2) : M := Matrix.single j 0 1
def coeffL (m : M) (j : Fin 2) : S := iso ⟨m 0 j,m 1 j⟩
def coeffR (m : M) (j : Fin 2) : S := iso ⟨m j 0,-m j 1⟩

theorem freeL : FreeLeft S := by
  refine ⟨2,basisL,fun m => ⟨coeffL m,?_,?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coeffL,basisL,iso_coe,RingHom.rangeRestrict,RingHom.codRestrict,Matrix.vecMul,dotProduct,emb,Fin.sum_univ_two,Matrix.mul_apply,Matrix.single_apply]
  · intro c hc
    obtain ⟨z,hz⟩ := emb.rangeRestrict_surjective (c 0)
    obtain ⟨w,hw⟩ := emb.rangeRestrict_surjective (c 1)
    subst m
    funext j
    apply Subtype.ext
    rw [Fin.sum_univ_two,←hz,←hw]
    ext i l
    fin_cases j <;> fin_cases i <;> fin_cases l <;>
      simp [coeffL,basisL,iso_coe,RingHom.rangeRestrict,RingHom.codRestrict,Matrix.vecMul,dotProduct,emb,Fin.sum_univ_two,Matrix.mul_apply,Matrix.single_apply,←hz,←hw] <;> first | rfl | exact (neg_neg _).symm

theorem freeR : FreeRight S := by
  refine ⟨2,basisR,fun m => ⟨coeffR m,?_,?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coeffR,basisR,iso_coe,RingHom.rangeRestrict,RingHom.codRestrict,Matrix.vecMul,dotProduct,emb,Fin.sum_univ_two,Matrix.mul_apply,Matrix.single_apply]
  · intro c hc
    obtain ⟨z,hz⟩ := emb.rangeRestrict_surjective (c 0)
    obtain ⟨w,hw⟩ := emb.rangeRestrict_surjective (c 1)
    subst m
    funext j
    apply Subtype.ext
    rw [Fin.sum_univ_two,←hz,←hw]
    ext i l
    fin_cases j <;> fin_cases i <;> fin_cases l <;>
      simp [coeffR,basisR,iso_coe,RingHom.rangeRestrict,RingHom.codRestrict,Matrix.vecMul,dotProduct,emb,Fin.sum_univ_two,Matrix.mul_apply,Matrix.single_apply,←hz,←hw] <;> first | rfl | exact (neg_neg _).symm

theorem filt : ∃ F : ℕ → AddSubgroup M, IsAlmostCommFiltration F := by
  let F := fun i : ℕ => if i=0 then (Subring.center M).toAddSubgroup else ⊤
  refine ⟨F,?_,?_,?_,?_,?_⟩
  · intro i j hij
    by_cases h : j=0
    · have hi : i=0 := by omega
      simp [F,h,hi]
    · simp [F,h]
  · exact (Subring.center M).one_mem
  · intro i j a b ha hb
    by_cases h : i+j=0
    · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
      exact (Subring.center M).mul_mem ha hb
    · simp only [F,if_neg h,AddSubgroup.mem_top]
  · intro r
    exact ⟨1,by simp [F]⟩
  · intro i j a b ha hb
    by_cases hi : i=0
    · subst i
      have c := Subring.mem_center_iff.mp (show a ∈ Subring.center M from ha) b
      rw [c,sub_self]
      exact AddSubgroup.zero_mem _
    by_cases hj : j=0
    · subst j
      have c := Subring.mem_center_iff.mp (show b ∈ Subring.center M from hb) a
      rw [c,sub_self]
      exact AddSubgroup.zero_mem _
    · simp [F,hi,hj,show i+j-1 ≠ 0 by omega]

theorem botM : IsPrimeTS (⊥ : TwoSidedIdeal M) := by
  refine ⟨bot_ne_top,?_⟩
  intro a b h
  simp only [TwoSidedIdeal.mem_bot] at h ⊢
  by_cases za : a=0
  · exact .inl za
  right
  obtain ⟨i,j,ne⟩ : ∃ i j, a i j ≠ 0 := by
    by_contra! zero
    exact za (Matrix.ext zero)
  ext k l
  have eq := congrArg (fun m : M => m i l) (h (Matrix.single j k 1))
  fin_cases j <;> fin_cases k <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.single_apply] at eq <;>
    simpa using eq.resolve_left ne

def psi : S →+* ZMod 5 :=
  (Zsqrtd.lift (d := -1) (⟨2,by decide⟩ : {r : ZMod 5 // r*r = ((-1:ℤ):ZMod 5)})).comp iso.symm.toRingHom

theorem ker_prime {A B : Type} [Ring A] [Ring B] [IsDomain B] (f : A →+* B) :
    IsPrimeTS (TwoSidedIdeal.ker f) := by
  constructor
  · intro top
    have one : (1:A) ∈ TwoSidedIdeal.ker f := by rw [top]; trivial
    have ff : f 1 = 0 := (TwoSidedIdeal.mem_ker f).mp one
    simpa using ff
  · intro a b h
    simpa [TwoSidedIdeal.mem_ker] using h 1

theorem not_going : ¬ GoingUp S := by
  intro gu
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let p := TwoSidedIdeal.ker iso.symm.toRingHom
  let q := TwoSidedIdeal.ker psi
  have hOver : LiesOver S (⊥ : TwoSidedIdeal M) p := by
    intro s
    change (s.val ∈ (⊥ : TwoSidedIdeal M)) ↔ s ∈ TwoSidedIdeal.ker iso.symm.toRingHom
    rw [TwoSidedIdeal.mem_bot,TwoSidedIdeal.mem_ker]
    change _ ↔ iso.symm s = 0
    simp
  have le : p ≤ q := by
    intro s hs
    have hs' : iso.symm s = 0 := (TwoSidedIdeal.mem_ker _).1 hs
    change s ∈ TwoSidedIdeal.ker psi
    rw [TwoSidedIdeal.mem_ker]
    simp [psi,hs']
  obtain ⟨Q,_,_,hQ⟩ := gu p q (ker_prime _) (ker_prime _) le ⊥ botM hOver
  let u : GaussianInt := ⟨-2,1⟩
  let v : GaussianInt := ⟨-2,-1⟩
  have uin : iso u ∈ q := by
    change iso u ∈ TwoSidedIdeal.ker psi
    rw [TwoSidedIdeal.mem_ker]
    norm_num [psi,u,Zsqrtd.lift_apply_apply]
  have ev := (hQ (iso u)).2 uin
  let d : M := !![1,0;0,-1]
  have conj : d * (iso u : M) * d = (iso v : M) := by decide
  have vQ := Q.mul_mem_right _ d (Q.mul_mem_left d _ ev)
  rw [conj] at vQ
  have vm := (hQ (iso v)).1 vQ
  change iso v ∈ TwoSidedIdeal.ker psi at vm
  rw [TwoSidedIdeal.mem_ker] at vm
  norm_num [psi,v,Zsqrtd.lift_apply_apply] at vm
  exact (by decide : (4:ZMod 5) ≠ 0) vm

end OMA.Aux267468

open OMA.Aux267468

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267468.main) := by
  intro h
  apply not_going (h M S inferInstance (isNoetherianRing_of_ringEquiv M (Matrix.transposeRingEquiv _ _))
    (isNoetherianRing_of_ringEquiv GaussianInt iso) _ freeL freeR filt)
  exact isNoetherianRing_of_surjective GaussianInt Sᵐᵒᵖ
    (iso.toRingHom.toOpposite (fun x y => (Commute.all x y).map _))
    (MulOpposite.op_surjective.comp iso.surjective)


