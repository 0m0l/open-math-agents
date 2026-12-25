import OMAStatements.S_mo_176907
import Mathlib

open OMA.S_mo_176907
namespace OMA_Helpers

instance (G : AbGrp) : Zero G.car := ⟨G.zero⟩
instance (G : AbGrp) : Add G.car := ⟨G.add⟩
instance (G : AbGrp) : Neg G.car := ⟨G.neg⟩
instance (G : AbGrp) : AddCommGroup G.car where
  add := G.add
  zero := G.zero
  neg := G.neg
  add_assoc := G.add_assoc
  zero_add := G.zero_add
  add_zero := G.add_zero
  neg_add_cancel x := (G.add_comm _ _).trans (G.add_neg_cancel x)
  add_comm := G.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem zn (G : AbGrp) (k : ℤ) (x : G.car) : G.zsmul k x = k • x := by
  have hn (n : ℕ) : G.nsmul n x = n • x := by
    induction n with
    | zero => rw [AbGrp.nsmul, zero_smul]; rfl
    | succ n ih => rw [AbGrp.nsmul, ih, succ_nsmul]; rfl
  cases k with
  | ofNat n => exact (hn n).trans (natCast_zsmul x n).symm
  | negSucc n => rw [AbGrp.zsmul, hn, Int.negSucc_eq, neg_smul, ← Nat.cast_succ, natCast_zsmul]; rfl

theorem plus (G : AbGrp) (x y : G.car) : G.add x y = x + y := rfl
theorem minus (G : AbGrp) (x y : G.car) : G.sub x y = x - y := rfl
theorem nilG (G : AbGrp) : G.zero = 0 := rfl

theorem first : part1_complex_and_hh0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro A M d
    induction d with
    | nil => rfl
    | cons t d ih =>
      obtain ⟨k,m,a,b⟩ := t
      simp only [b2, b1, ih, zn, minus, plus, nilG, M.rsmul_mul, M.lsmul_mul,
        M.bimod_assoc, smul_sub, neg_smul]
      abel
  · intro A M e N f
    induction e with
    | nil => rfl
    | cons t e ih =>
      obtain ⟨k,m,a,b,c⟩ := t
      simp only [b3, b2, eval1, ih, zn, plus, nilG, M.rsmul_mul, M.lsmul_mul,
        M.bimod_assoc, A.mul_assoc, neg_smul]
      abel
  · intro A M N φ h
    let F : M.ab.car →+ N.car := AddMonoidHom.mk' φ h
    change (∀ c : C1 A M, F (b1 c) = N.zero) ↔ _
    constructor
    · intro H
      refine ⟨h, fun m a => ?_⟩
      have E := H [(1,m,a)]
      simp only [b1, zn, minus, plus, nilG, one_smul, add_zero, map_sub, sub_eq_zero] at E
      exact E
    · rintro ⟨_,H⟩ c
      have eq : ∀ m a, F (M.rsmul m a) = F (M.lsmul a m) := H
      induction c with
      | nil => exact map_zero F
      | cons t c ih =>
        obtain ⟨k,m,a⟩ := t
        simp only [b1, zn, minus, plus, map_add, ih, map_zsmul, map_sub, eq,
          sub_self, smul_zero, zero_add]

theorem second : part2_hh1_hh2_hkr := by
  intro A M hc hs
  unfold Bimodule.IsSym at hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    induction c with
    | nil => rfl
    | cons t c ih =>
      obtain ⟨k,m,a⟩ := t
      simp only [b1, ih, hs, minus, sub_self, zn, smul_zero, plus, zero_add]
  · intro N f h
    constructor
    · intro H
      refine ⟨h, fun m a b => ?_⟩
      have E := H [(1,m,a,b)]
      simp only [b2, eval1, hs, zn, plus, nilG, neg_smul, one_smul, add_zero] at E
      rw [plus, eq_comm, ← sub_eq_zero]
      convert E using 1
      abel
    · rintro ⟨_,L⟩ d
      induction d with
      | nil => rfl
      | cons t d ih =>
        obtain ⟨k,m,a,b⟩ := t
        simp only [b2, eval1, ih, hs, L, plus, nilG, zn, neg_smul, smul_add]
        abel
  · rintro N f ⟨_,_,L,R⟩ e
    induction e with
    | nil => rfl
    | cons t e ih =>
      obtain ⟨k,m,a,b,c⟩ := t
      simp only [b3, eval2, ih, hs, L, R, plus, nilG, zn, neg_smul, smul_add]
      abel
  · intro m a b
    constructor
    · intro N f _
      simp only [sh2, b2, eval1, hs, hc a b, zn, plus, nilG, neg_smul, one_smul]
      abel
    · rintro N f ⟨⟨_,L,R⟩,alt,_⟩
      have E := alt m (A.ab.add a b)
      rw [L, R, R] at E
      simp only [alt, plus, nilG, zero_add, add_zero] at E
      simp only [sh2, eval2, zn, plus, nilG, neg_smul, one_smul, add_zero,
        ← eq_neg_of_add_eq_zero_left E]

theorem third : part3_witnesses := by
  have hc : poly2Alg.IsComm := by
    intro x y
    simp only [poly2Alg, Poly2.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  have hs : (regularBimod poly2Alg).IsSym := hc
  have ia : Int.add = fun x y : ℤ => x + y := rfl
  have h1 : IsKahler1Form (M := regularBimod poly2Alg) intAbGrp omegaX := by
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intros <;>
      simp only [omegaX, regularBimod, poly2Alg, intAbGrp, ia] <;> ring
  have h2 : IsKahler2Form (M := regularBimod poly2Alg) intAbGrp etaXY := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [etaXY, regularBimod, poly2Alg, intAbGrp, ia] <;> ring
  have ht : IsTrace (M := regularBimod mat2Alg) intAbGrp matTrace := by
    constructor <;> intro x y <;>
      simp only [matTrace, regularBimod, mat2Alg, intAbGrp, ia] <;> ring
  obtain ⟨z, w, v, s⟩ := second poly2Alg (regularBimod poly2Alg) hc hs
  refine ⟨hc, hs, h1, z _, ?_, h2, (s _ _ _).1, rfl, ?_, ?_, ?_, ht, ?_⟩
  · rintro ⟨d,H⟩
    have E := (H _ _ h1.1).trans ((w _ _ h1.1).mpr h1 d)
    exact (by decide : (1 : ℤ) ≠ 0) E
  · rintro ⟨e,H⟩
    have E := (H _ _ h2.1).trans (v _ _ h2 e)
    exact (by decide : (2 : ℤ) ≠ 0) E
  · intro h
    exact (by decide : (1 : ℤ) ≠ 0) (congrArg Mat2.m11 (h matE12 matE21))
  · intro h
    exact (by decide : (1 : ℤ) ≠ 0) (congrArg Mat2.m11 h)
  · intro c h
    have E := (first.2.2 mat2Alg (regularBimod mat2Alg) _ _ ht.1).mpr ht c
    rw [h] at E
    exact (by decide : (2 : ℤ) ≠ 0) E

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_176907.main := by
  exact ⟨OMA_Helpers.first, OMA_Helpers.second, OMA_Helpers.third⟩
