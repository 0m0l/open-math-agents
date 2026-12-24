import OMAStatements.S_mo_176907
import Mathlib

open OMA.S_mo_176907

namespace OMA.P_mo_176907

instance (G : AbGrp) : AddCommGroup G.car where
  add := G.add
  zero := G.zero
  neg := G.neg
  nsmul := G.nsmul
  zsmul := G.zsmul
  add_assoc := G.add_assoc
  zero_add := G.zero_add
  add_zero := G.add_zero
  add_comm := G.add_comm
  neg_add_cancel x := (G.add_comm _ _).trans (G.add_neg_cancel x)

lemma ga (G : AbGrp) (a b : G.car) : G.add a b = a + b := rfl
lemma gz (G : AbGrp) : G.zero = (0 : G.car) := rfl
lemma gs (G : AbGrp) (k : Int) (a : G.car) : G.zsmul k a = k • a := rfl
lemma gd (G : AbGrp) (a b : G.car) : G.sub a b = a - b := rfl

lemma hh0 (G H : AbGrp) (f : G.car → H.car) (hf : IsAddHom G H f) :
    ∃ F : G.car →+ H.car, ∀ x, F x = f x := by
  change ∀ x y, f (x + y) = f x + f y at hf
  have hz : f 0 = 0 := by
    have h := hf 0 0
    rw [zero_add] at h
    exact add_left_cancel (show f 0 + f 0 = f 0 + 0 by simpa using h.symm)
  exact ⟨{ toFun := f, map_zero' := hz, map_add' := hf }, fun _ => rfl⟩

lemma p1 : part1_complex_and_hh0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro A M d
    induction d with
    | nil => rfl
    | cons t ts ih =>
      obtain ⟨k,m,a,b⟩ := t
      simp only [b2,b1,ih,ga,gz,gs,gd, M.rsmul_mul,M.lsmul_mul, M.bimod_assoc]
      simp only [neg_smul, smul_sub]
      abel
  · intro A M e N f
    induction e with
    | nil => rfl
    | cons t ts ih =>
      obtain ⟨k,m,a,b,c⟩ := t
      simp only [b3,b2,eval1,ga,gz,gs,ih,neg_neg,neg_smul,
        M.rsmul_mul,M.lsmul_mul,M.bimod_assoc,A.mul_assoc]
      abel
  · intro A M N phi hp
    obtain ⟨F,hF⟩ := hh0 M.ab N phi hp
    constructor
    · intro h
      refine ⟨hp, fun m a => ?_⟩
      have q := h [(1,m,a)]
      simp only [b1,ga,gz,gs,gd,one_zsmul,add_zero,← hF,map_sub,sub_eq_zero] at q
      simpa only [hF] using q
    · rintro ⟨_,h⟩ c
      induction c with
      | nil => simpa only [b1,gz,← hF] using F.map_zero
      | cons t ts ih =>
        obtain ⟨k,m,a⟩ := t
        have hh : F (M.rsmul m a) = F (M.lsmul a m) := by simpa only [hF] using h m a
        simp only [b1,ga,gz,gs,gd,← hF,map_add,map_zsmul,map_sub,hh,sub_self,smul_zero,zero_add]
        simpa only [← hF,gz] using ih

lemma p2 : part2_hh1_hh2_hkr := by
  intro A M hc hs
  unfold Bimodule.IsSym at hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    induction c with
    | nil => rfl
    | cons t ts ih =>
      obtain ⟨k,m,a⟩ := t
      simp only [b1,hs,ga,gz,gs,gd,sub_self,smul_zero,zero_add,ih]
  · intro N f hf
    constructor
    · intro h
      refine ⟨hf, fun m a b => ?_⟩
      have q := h [(1,m,a,b)]
      simp only [b2,eval1,hs,ga,gz,gs,one_zsmul,neg_smul,add_zero] at q
      simp only [ga]
      apply sub_eq_zero.mp
      calc
        _ = -(f (M.rsmul m a) b + (-f m (A.mul a b) + f (M.rsmul m b) a)) := by abel
        _ = 0 := by rw [q, neg_zero]
    · rintro ⟨_,h⟩ d
      induction d with
      | nil => rfl
      | cons t ts ih =>
        obtain ⟨k,m,a,b⟩ := t
        simp only [b2,eval1,hs,h,ga,gz,gs,ih,neg_smul,smul_add]
        abel
  · intro N f hf e
    obtain ⟨_,_,h1,h2⟩ := hf
    induction e with
    | nil => rfl
    | cons t ts ih =>
      obtain ⟨k,m,a,b,c⟩ := t
      simp only [b3,eval2,hs,h1,h2,ga,gz,gs,ih,neg_smul,smul_add]
      abel
  · intro m a b
    constructor
    · intro N f hf
      simp only [sh2,b2,eval1,hs,ga,gz,gs,one_zsmul,neg_smul,neg_neg]
      rw [hc b a]
      abel
    · intro N f hf
      obtain ⟨⟨_,h1,h2⟩,ha,_,_⟩ := hf
      have q := ha m (A.ab.add a b)
      rw [h1,h2,h2,ha,ha] at q
      simp only [ga,gz,zero_add,add_zero] at q
      simp only [sh2,eval2,ga,gz,gs,one_zsmul,neg_smul,add_zero]
      have hneg := eq_neg_of_add_eq_zero_right q
      rw [hneg]
      abel

lemma pc : poly2Alg.IsComm := by
  intro a b
  cases a; cases b
  simp only [poly2Alg, Poly2.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

lemma ps : (regularBimod poly2Alg).IsSym := fun a m => pc a m

lemma iadd (a b : Int) : Int.add a b = a + b := rfl
lemma px : IsKahler1Form (A := poly2Alg) (M := regularBimod poly2Alg) intAbGrp omegaX := by
  refine ⟨⟨?_,?_⟩,?_⟩ <;> intros <;>
    simp only [omegaX,regularBimod,poly2Alg,intAbGrp,iadd] <;> ring

lemma py : IsKahler2Form (A := poly2Alg) (M := regularBimod poly2Alg) intAbGrp etaXY := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩ <;> intros <;>
    simp only [etaXY,regularBimod,poly2Alg,intAbGrp,iadd] <;> ring

lemma mt : IsTrace (A := mat2Alg) (M := regularBimod mat2Alg) intAbGrp matTrace := by
  refine ⟨?_,?_⟩
  · unfold IsAddHom
    intro x y
    simp only [matTrace,regularBimod,mat2Alg,intAbGrp,iadd]
    ring
  · intro m a
    simp only [matTrace,regularBimod,mat2Alg,intAbGrp,iadd]
    ring

lemma p3 : part3_witnesses := by
  have h := p2 poly2Alg (regularBimod poly2Alg) pc ps
  refine ⟨pc,ps,px,h.1 _,?_,py,(h.2.2.2 _ _ _).1,by rfl,?_,?_,?_,mt,?_⟩
  · rintro ⟨d,hd⟩
    have q := hd intAbGrp omegaX px.1
    rw [(h.2.1 _ _ px.1).2 px d] at q
    change (1 : Int) = 0 at q
    contradiction
  · rintro ⟨d,hd⟩
    have q := hd intAbGrp etaXY py.1
    rw [h.2.2.1 _ _ py d] at q
    change (2 : Int) = 0 at q
    contradiction
  · intro h
    have q := h matE12 matE21
    change Mat2.mk 1 0 0 0 = Mat2.mk 0 0 0 1 at q
    contradiction
  · change Mat2.mk 1 0 0 (-1) ≠ Mat2.mk 0 0 0 0
    decide
  · intro c hc
    have q := (p1.2.2 mat2Alg (regularBimod mat2Alg) intAbGrp matTrace mt.1).2 mt c
    rw [hc] at q
    change (2 : Int) = 0 at q
    contradiction

end OMA.P_mo_176907

theorem OMA.solution : type_of% @OMA.S_mo_176907.main := ⟨OMA.P_mo_176907.p1, OMA.P_mo_176907.p2, OMA.P_mo_176907.p3⟩
