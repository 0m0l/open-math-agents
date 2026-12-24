import OMAStatements.S_mo_422316
import Mathlib

open OMA.S_mo_422316

namespace PairingProof

variable {V U : Type} [AddCommGroup V] [CommGroup U]
  {B : V → V → U} {Λ : V → Prop} {q : V → U}

lemma zeros (h : IsBimult B) (x : V) : B 0 x = 1 ∧ B x 0 = 1 := by
  constructor
  · exact mul_left_cancel ((h.1 0 0 x).symm.trans (by simp : B (0 + 0) x = B 0 x * 1))
  · exact mul_left_cancel ((h.2 x 0 0).symm.trans (by simp : B x (0 + 0) = B x 0 * 1))

lemma negL (h : IsBimult B) (x y : V) : B (-x) y = (B x y)⁻¹ := by
  apply Eq.symm
  apply inv_eq_of_mul_eq_one_right
  rw [← h.1, add_neg_cancel, (zeros h y).1]

lemma negR (h : IsBimult B) (x y : V) : B x (-y) = (B x y)⁻¹ := by
  apply Eq.symm
  apply inv_eq_of_mul_eq_one_right
  rw [← h.2, add_neg_cancel, (zeros h x).2]

lemma symmetric
    (hq : ∀ a b, Λ a → Λ b → q (a + b) = q a * q b * B b a)
    {a b : V} (ha : Λ a) (hb : Λ b) : B a b = B b a := by
  apply mul_left_cancel (a := q b * q a)
  rw [← hq b a hb ha, add_comm, hq a b ha hb, mul_comm (q b)]

omit [AddCommGroup V] in
lemma symK {x l : V} (hx : inKernelLattice Λ B x) (hl : Λ l) :
    B x l = B l x := mul_inv_eq_one.mp (hx l hl)

lemma comm (h : IsBimult B) (c e : U) (x y : V) :
    thetaComm B (c, x) (e, y) = (altForm B x y, 0) := by
  simp only [thetaComm, thetaMul, thetaInv, altForm, Prod.mk.injEq, h.1, h.2, negL h, negR h]
  constructor
  · apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · abel

lemma descent (h : IsBimult B) (c : U) (x y v : V) :
    cartierDescent B (fun w => c * B w y) x y v = altForm B x y := by
  simp only [cartierDescent, altForm, h.1]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

lemma desc (h : IsBimult B) (x y v : V) :
    cartierDescent B (fun w => B w y) x y v = altForm B x y := by
  simpa only [one_mul] using descent h 1 x y v

lemma standard (d : ℕ) : IsBimult (stdB d) := by
  constructor <;> intro a b c <;>
    simp [stdB, add_mul, mul_add, ofAdd_add]

lemma determinant (d : ℕ) (x y : ℤ × ℤ) :
    (altForm (stdB d) x y).toAdd =
      (x.1 : ZMod d) * y.2 - (y.1 : ZMod d) * x.2 := by
  change ((↑(x.1 * y.2) : ZMod d) + -↑(y.1 * x.2)) = _
  simp [sub_eq_add_neg]

lemma radical (d : ℕ) (x : ℤ × ℤ) :
    (∀ y, altForm (stdB d) x y = 1) ↔ (d : ℤ) ∣ x.1 ∧ (d : ℤ) ∣ x.2 := by
  have he (y : ℤ × ℤ) : altForm (stdB d) x y = 1 ↔ (altForm (stdB d) x y).toAdd = 0 :=
    Multiplicative.toAdd.injective.eq_iff.symm
  simp only [he, determinant, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro h
    exact ⟨by simpa using h (0, 1), by simpa using h (1, 0)⟩
  · rintro ⟨ha, hb⟩ y
    simp [ha, hb]

lemma represent (d : ℕ) (χ : ℤ × ℤ → Multiplicative (ZMod d))
    (h : ∀ v w, χ (v + w) = χ v * χ w) :
    ∃ x, ∀ y, altForm (stdB d) x y = χ y := by
  let f : ℤ × ℤ →+ ZMod d :=
    { toFun := fun v => (χ v).toAdd
      map_zero' := by
        have hz : χ 0 = 1 := mul_left_cancel ((h 0 0).symm.trans (by simp : χ (0 + 0) = χ 0 * 1))
        rw [hz, toAdd_one]
      map_add' := by intro v w; rw [h, toAdd_mul] }
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (f (0, 1))
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective (-f (1, 0))
  refine ⟨(a, b), fun y => ?_⟩
  apply Multiplicative.toAdd.injective
  rw [determinant]
  change (a : ZMod d) * y.2 - (y.1 : ZMod d) * b = f y
  have hy : y = y.1 • ((1, 0) : ℤ × ℤ) + y.2 • ((0, 1) : ℤ × ℤ) := by
    ext <;> simp
  rw [ha, hb, congrArg f hy, map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
  ring

end PairingProof

open PairingProof

theorem OMA.solution : type_of% @OMA.S_mo_422316.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ U _ Λ B q h hq
    refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro a b v ha hb
      simp only [ahFactor, hq a b ha hb, h.1, h.2]
      ac_rfl
    · intro a b ha hb
      exact mul_inv_eq_one.mpr (symmetric hq ha hb)
    · intro l _
      exact mul_inv_eq_one.mpr ((zeros h l).1.trans (zeros h l).2.symm)
    · intro x y hx hy l hl
      apply mul_inv_eq_one.mpr
      rw [h.1, h.2, symK hx hl, symK hy hl]
    · intro x hx l hl
      apply mul_inv_eq_one.mpr
      rw [negL h, negR h, symK hx hl]
    · intro x
      constructor
      · intro hi l hl
        have e := hi l 0 hl
        simp only [translateFactor, ahFactor, zero_add, (zeros h l).1,
          (zeros h x).1, mul_one] at e
        rw [mul_comm] at e
        exact mul_inv_eq_one.mpr (mul_left_cancel e.symm)
      · intro hx l v hl
        simp only [translateFactor, ahFactor, h.1, symK hx hl]
        ac_rfl
  · intro V _ U _ Λ B q h hq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, comm h, ?_, ?_, ?_, ?_⟩
    · intro a b x y v
      simp only [thetaMul, h.1, h.2]
      ac_rfl
    · intro a b c
      simp only [thetaMul, h.1, h.2, add_assoc, Prod.mk.injEq, and_true]
      ac_rfl
    · intro g
      simp [thetaMul, (zeros h g.2).1, (zeros h g.2).2]
    · intro g
      simp only [thetaMul, thetaInv, negL h, negR h, add_neg_cancel, neg_add_cancel,
        Prod.mk.injEq, and_true]
      constructor <;> apply Additive.ofMul.injective <;>
        simp only [ofMul_mul, ofMul_inv, ofMul_one] <;> abel
    · intro a b ha hb
      simp only [thetaMul, hq a b ha hb, symmetric hq ha hb]
    · intro l c x hl hx
      simp only [thetaMul, symK hx hl, mul_comm c, add_comm x]
    · intro x y a b hx hy ha hb
      simp only [altForm, h.1, h.2, symK hx hb, symK hy ha, symmetric hq ha hb]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
    · intro x y
      simp [altForm]
    · intro x y z
      simp only [altForm, h.1, h.2, mul_inv_rev]
      ac_rfl
    · intro x y z
      simp only [altForm, h.1, h.2, mul_inv_rev]
      ac_rfl
  · intro V _ U _ Λ B h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y hy
      constructor
      · intro l v hl
        simp only [h.1, symK hy hl, mul_one, mul_comm]
      · intro c x v
        rw [comm h, descent h]
        exact ⟨rfl, rfl⟩
    · intro x z
      simp only [desc h, comm h]
    · intro x
      constructor
      · intro hx g hg
        obtain ⟨c, y⟩ := g
        rw [comm h, ← desc h x y 0, hx y hg]
      · intro hx y hy
        have e := hx (1, y) hy
        rw [comm h] at e
        rw [desc h]
        exact congrArg Prod.fst e
    · intro n
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro a b c
        simp only [h.1, mul_pow]
      · intro a b c
        simp only [h.2, mul_pow]
      · intro a b
        simp only [altForm, mul_pow, inv_pow]
  · intro d
    dsimp only
    have h := standard d
    refine ⟨⟨?_, ?_, ?_⟩, h, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨dvd_zero _, dvd_zero _⟩
    · intro x y hx hy
      exact ⟨dvd_add hx.1 hy.1, dvd_add hx.2 hy.2⟩
    · intro x hx
      exact ⟨dvd_neg.mpr hx.1, dvd_neg.mpr hx.2⟩
    · intro a b ha hb
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd b.1 d).mpr hb.1
      simp [stdB, hz]
    · intro x l hl
      exact mul_inv_eq_one.mpr (mul_inv_eq_one.mp ((radical d l).mpr hl x)).symm
    · intro x
      simp only [desc h, radical]
    · intro x
      simp only [comm h, radical]
    · intro χ hχ
      obtain ⟨x, hx⟩ := represent d χ hχ
      exact ⟨x, fun y => by simp only [desc h, comm h, hx, and_self]⟩
