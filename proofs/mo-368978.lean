import OMAStatements.S_mo_368978
import Mathlib

open Matrix OMA.S_mo_368978
namespace Aux368
noncomputable section
abbrev M (F : Type*) := Matrix (Fin 2) (Fin 2) F
abbrev G (F : Type*) [Field F] := GeneralLinearGroup (Fin 2) F
variable {F : Type*} [Field F]
abbrev S (a : Fˣ) : G F := GeneralLinearGroup.scalar _ a
def C (t : F) (d : Fˣ) : G F :=
  GeneralLinearGroup.mkOfDetNeZero !![0, -d.val; 1, t] (by
    simp [det_fin_two, d.ne_zero])

lemma sc (a : Fˣ) (A : G F) : (S a * A).val = a.val • A.val := by
  rw [Units.val_mul, S, GeneralLinearGroup.coe_scalar, scalar_apply, smul_eq_diagonal_mul]

lemma cent (a : Fˣ) (P : G F) : P * S a * P⁻¹ = S a := by
  rw [← GeneralLinearGroup.scalar_commute, mul_assoc, mul_inv_cancel, mul_one]

lemma inter {A B P : G F} (h : P.val * A.val = B.val * P.val) : IsConj A B :=
  isConj_iff.mpr ⟨P, mul_inv_eq_of_eq_mul (Units.ext h)⟩

lemma invariants {A B : G F} (h : IsConj A B) :
    A.val.trace = B.val.trace ∧ GeneralLinearGroup.det A = GeneralLinearGroup.det B := by
  obtain ⟨P,rfl⟩ := isConj_iff.mp h
  constructor
  · rw [Units.val_mul, Units.val_mul, trace_mul_cycle, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mul]
  · simp

lemma cs (a : Fˣ) (t : F) (d : Fˣ) : ¬IsConj (S a) (C t d) := by
  rintro h
  obtain ⟨P,hP⟩ := isConj_iff.mp h
  rw [cent] at hP
  have e := congrArg (fun A : G F => A.val 1 0) hP
  change Matrix.scalar (Fin 2) a.val 1 0 = (1 : F) at e
  simp at e

abbrev I (F : Type*) [Field F] := Fˣ ⊕ (F × Fˣ)
def rep : I F → G F
  | .inl a => S a
  | .inr (t,d) => C t d

lemma uniqueRep {i j : I F} (h : IsConj (rep i) (rep j)) : i = j := by
  rcases i with a|⟨t,d⟩ <;> rcases j with b|⟨u,e⟩
  · obtain ⟨P,hP⟩ := isConj_iff.mp h
    change P * S a * P⁻¹ = S b at hP
    rw [cent] at hP
    apply congrArg Sum.inl
    apply Units.ext
    have H := congrArg (fun A : G F => A.val 0 0) hP
    simpa [S] using H
  · exact (cs a u e h).elim
  · exact (cs b t d h.symm).elim
  · obtain ⟨ht,hd⟩ := invariants h
    have he := congrArg Units.val hd
    change (!![0,-d.val;1,t] : M F).det = (!![0,-e.val;1,u] : M F).det at he
    change (!![0,-d.val;1,t] : M F).trace = (!![0,-e.val;1,u] : M F).trace at ht
    simp [det_fin_two] at he
    simp [trace, Fin.sum_univ_two] at ht
    rw [ht, Units.ext he]

def basisMat (A : M F) (x y : F) : M F :=
  !![x, A 0 0*x + A 0 1*y; y, A 1 0*x + A 1 1*y]

lemma cover (A : G F) : ∃ i : I F, IsConj (rep i) A := by
  by_cases h : ∃ x y : F, (basisMat A.val x y).det ≠ 0
  · obtain ⟨x,y,hxy⟩ := h
    let P := GeneralLinearGroup.mkOfDetNeZero _ hxy
    refine ⟨.inr (A.val.trace, GeneralLinearGroup.det A), inter (P := P) ?_⟩
    change basisMat A.val x y * !![0, -A.val.det; 1, A.val.trace] =
      A.val * basisMat A.val x y
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [basisMat, mul_apply, Fin.sum_univ_two, det_fin_two, trace] <;> ring
  push Not at h
  have b := h 0 1
  have c := h 1 0
  have e := h 1 1
  simp [basisMat, det_fin_two] at b c
  simp [basisMat, det_fin_two, b, c, sub_eq_zero] at e
  have ha : A.val 0 0 ≠ 0 := by
    have hn : A.val.det ≠ 0 := (GeneralLinearGroup.det A).ne_zero
    intro hz
    exact hn (by simp [det_fin_two, hz, b])
  let a := Units.mk0 _ ha
  have eq : S a = A := by
    apply Units.ext
    rw [S, GeneralLinearGroup.coe_scalar]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, c, e]
  exact ⟨.inl a, eq ▸ IsConj.refl (S a)⟩

lemma bij : Nonempty (I F ≃ ConjClasses (G F)) := by
  refine ⟨Equiv.ofBijective (fun i => ConjClasses.mk (rep i)) ⟨?_, ?_⟩⟩
  · exact fun _ _ h => uniqueRep (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  · intro y
    obtain ⟨A,rfl⟩ := ConjClasses.mk_surjective y
    obtain ⟨i,h⟩ := cover A
    exact ⟨i, ConjClasses.mk_eq_mk_iff_isConj.mpr h⟩

def act (a : Fˣ) : I F → I F
  | .inl b => .inl (a*b)
  | .inr (t,d) => .inr (a.val*t,a^2*d)

lemma scaleRep (a : Fˣ) (i : I F) : IsConj (S a * rep i) (rep (act a i)) := by
  rcases i with b|⟨t,d⟩
  · change IsConj (S a * S b) (S (a*b))
    rw [S, S, S, map_mul]
  · let P : G F := GeneralLinearGroup.mkOfDetNeZero !![a.val,0;0,1]
      (by simp [det_fin_two, a.ne_zero])
    apply inter (P := P)
    rw [sc]
    change (!![a.val,0;0,1] : M F) * (a.val • !![0,-d.val;1,t]) =
      !![0,-(a^2*d).val;1,a.val*t] * !![a.val,0;0,1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
    ring

lemma proj (A B : G F) : IsProjConj A B ↔ ∃ a : Fˣ, IsConj (S a * A) B := by
  simp only [IsProjConj, isConj_iff]
  apply exists_congr
  intro a
  apply exists_congr
  intro P
  rw [← sc, ← mul_assoc P, ← GeneralLinearGroup.scalar_commute, mul_assoc (S a),
    mul_assoc (S a), Units.ext_iff]
  exact eq_comm

lemma scaleConj (a : Fˣ) {A B : G F} (h : IsConj A B) :
    IsConj (S a * A) (S a * B) := by
  obtain ⟨P,rfl⟩ := isConj_iff.mp h
  refine isConj_iff.mpr ⟨P, ?_⟩
  rw [← mul_assoc P, ← GeneralLinearGroup.scalar_commute]
  simp only [mul_assoc]

abbrev J (F : Type*) [Field F] := Unit ⊕ Fˣ ⊕ Bool
def pick (n : Fˣ) : Bool → Fˣ
  | false => 1
  | true => n
def idx (n : Fˣ) : J F → I F
  | .inl _ => .inl 1
  | .inr (.inl d) => .inr (1,d)
  | .inr (.inr b) => .inr (0,pick n b)

lemma separate (n : Fˣ) (hn : ¬IsSquare n.val) (a : Fˣ) (x y : J F)
    (h : act a (idx n x) = idx n y) : x = y := by
  rcases x with _|d|b <;> rcases y with _|e|c <;>
    simp [idx, act, a.ne_zero] at h ⊢
  · have ha : a = 1 := h.1
    simpa [ha] using h.2
  · cases b <;> cases c <;> simp [pick] at h ⊢
    · exact hn ⟨a.val, by rw [← h, sq, Units.val_mul]⟩
    · have he : n = (a⁻¹)^2 := by
        rw [inv_pow, ← eq_inv_iff_mul_eq_one.mpr (show n * a^2 = 1 by rw [mul_comm, h])]
      exact hn ⟨(a⁻¹).val, by rw [he, sq, Units.val_mul]⟩

variable [Fintype F] [DecidableEq F]

lemma ratio (d e : Fˣ) (h : quadraticChar F e.val = quadraticChar F d.val) :
    ∃ a : Fˣ, a^2*d = e := by
  have hc : quadraticChar F (e/d).val = 1 := by
    apply mul_right_cancel₀ (show quadraticChar F d.val ≠ 0 by simp [quadraticCharFun_eq_zero_iff, d.ne_zero])
    rw [← map_mul, ← Units.val_mul, div_mul_cancel, one_mul, h]
  obtain ⟨x,hx⟩ := (quadraticChar_one_iff_isSquare (e/d).ne_zero).mp hc
  have hx0 : x ≠ 0 := by
    intro hz
    exact (e/d).ne_zero (by simp [hx,hz])
  refine ⟨Units.mk0 x hx0, ?_⟩
  rw [← div_mul_cancel e d]
  apply congrArg (· * d)
  apply Units.ext
  rw [sq, Units.val_mul, hx]
  rfl

lemma normalize (n : Fˣ) (hn : ¬IsSquare n.val) (i : I F) :
    ∃ (x : J F) (a : Fˣ), act a i = idx n x := by
  rcases i with b|⟨t,d⟩
  · exact ⟨.inl (), b⁻¹, by simp [act,idx]⟩
  by_cases ht : t = 0
  · subst t
    by_cases hd : IsSquare d.val
    · obtain ⟨a,ha⟩ := ratio d 1 (by simp [(quadraticChar_one_iff_isSquare d.ne_zero).mpr hd])
      exact ⟨.inr (.inr false), a, by simp [act, idx, pick, ha]⟩
    · obtain ⟨a,ha⟩ := ratio d n (by rw [quadraticChar_neg_one_iff_not_isSquare.mpr hn,
        quadraticChar_neg_one_iff_not_isSquare.mpr hd])
      exact ⟨.inr (.inr true), a, by simp [act, idx, pick, ha]⟩
  let a := (Units.mk0 t ht)⁻¹
  exact ⟨.inr (.inl (a^2*d)), a, by simp [act, idx, a, ht]⟩

lemma projective (h2 : (2 : F) ≠ 0) :
    ∃ ψ : J F → G F, (∀ A, ∃ x, IsProjConj A (ψ x)) ∧
      (∀ x y, IsProjConj (ψ x) (ψ y) ↔ x = y) := by
  have hc : ringChar F ≠ 2 := by
    intro he
    exact h2 (by simpa using (ringChar.spec F 2).mpr (by rw [he]))
  obtain ⟨z,hz⟩ := FiniteField.exists_nonsquare hc
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hz ⟨0, by simp⟩
  let n := Units.mk0 z hz0
  refine ⟨fun x => rep (idx n x), ?_, ?_⟩
  · intro A
    obtain ⟨i,hi⟩ := cover A
    obtain ⟨x,a,ha⟩ := normalize n hz i
    exact ⟨x, (proj _ _).mpr ⟨a, (scaleConj a hi.symm).trans (by simpa only [ha] using scaleRep a i)⟩⟩
  · intro x y
    constructor
    · intro h
      obtain ⟨a,ha⟩ := (proj _ _).mp h
      exact separate n hz a x y (uniqueRep ((scaleRep a _).symm.trans ha))
    · rintro rfl
      exact ⟨1, 1, by simp⟩

end

def splitMat (R T : Type*) [CommRing R] [CommRing T] :
    M (R × T) ≃* M R × M T where
  toFun A := (A.map Prod.fst, A.map Prod.snd)
  invFun B := Matrix.of fun i j => (B.1 i j, B.2 i j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' A B := by
    ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma center {F : Type*} [Field F] (A : G F) :
    (∀ B : G F, A * B = B * A) ↔ ∃ a : Fˣ, A.val = a.val • (1 : M F) := by
  have h : (∀ B : G F, A * B = B * A) ↔ A ∈ Subgroup.center (G F) :=
    ⟨fun e => Subgroup.mem_center_iff.mpr fun b => (e b).symm,
     fun e b => (Subgroup.mem_center_iff.mp e b).symm⟩
  rw [h, GeneralLinearGroup.center_eq_range_scalar]
  change (∃ a : Fˣ, S a = A) ↔ _
  apply exists_congr
  intro a
  have hs := sc a 1
  rw [mul_one, Units.val_one] at hs
  rw [Units.ext_iff, hs, eq_comm]

lemma order {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (G F) = Fintype.card F * (Fintype.card F - 1)^2 * (Fintype.card F + 1) := by
  rw [← Nat.card_eq_fintype_card, Matrix.card_GL_field, Fin.prod_univ_two]
  have h := Fintype.one_lt_card (α := F)
  generalize Fintype.card F = q at *
  obtain ⟨k,hk⟩ : ∃ k, q = k+1 := ⟨q-1, by omega⟩
  subst q
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, Nat.add_sub_cancel]
  rw [show (k+1)^2 = k^2 + k + (k+1) by ring, Nat.add_sub_cancel,
    ← Nat.add_assoc, Nat.add_sub_cancel]
  ring

lemma count {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (I F) = Fintype.card F ^ 2 - 1 := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_units]
  have h := Fintype.one_lt_card (α := F)
  generalize Fintype.card F = q at *
  obtain ⟨k,hk⟩ : ∃ k, q = k+1 := ⟨q-1, by omega⟩
  subst q
  rw [show (k+1)^2 = k^2 + 2*k + 1 by ring]
  simp
  ring

end Aux368
open Aux368

theorem OMA.solution : type_of% @OMA.S_mo_368978.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro m n h
    exact ⟨(Units.mapEquiv ((ZMod.chineseRemainder h).mapMatrix.toMulEquiv.trans
      (splitMat _ _))).trans MulEquiv.prodUnits⟩
  · intros
    exact order
  · intros
    exact bij
  · intros
    exact count
  · intro F _ A
    exact Aux368.center A
  · intro F _ _ _ h
    refine ⟨projective h, ?_⟩
    simp [Fintype.card_units]
    have := Fintype.one_lt_card (α := F)
    omega
  · intro q h
    obtain ⟨k,rfl|rfl⟩ : ∃ k, q = 2*k+2 ∨ q = 2*k+3 := ⟨(q-2)/2, by omega⟩
    · rw [show 2*k+2-1 = 2*k+1 by omega, Nat.add_sub_cancel,
        show (2*k+1)*(2*k) = 2*((2*k+1)*k) by ring,
        show (2*k+2)*(2*k+1) = 2*((k+1)*(2*k+1)) by ring,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2),
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      constructor
      · rw [show (2*k+2)^2 = 4*k^2+8*k+3+1 by ring, Nat.add_sub_cancel]
        ring
      · ring
    · rw [show 2*k+3-1 = 2*k+2 by omega, show 2*k+3-2 = 2*k+1 by omega,
        show (2*k+2)*(2*k+1) = 2*((k+1)*(2*k+1)) by ring,
        show (2*k+3)*(2*k+2) = 2*((2*k+3)*(k+1)) by ring,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2),
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      constructor
      · rw [show (2*k+3)^2 = 4*k^2+12*k+8+1 by ring, Nat.add_sub_cancel]
        ring
      · ring
  · intro q h ho
    obtain ⟨k,rfl⟩ : ∃ k, q = 2*k+3 := ⟨(q-3)/2, by omega⟩
    rw [show (2*k+3-3)/2 = k by omega, show (2*k+3-1)/2 = k+1 by omega,
      show 2*k+3-1 = 2*k+2 by omega]
    constructor <;> ring
