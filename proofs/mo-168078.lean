import OMAStatements.S_mo_168078
import Mathlib
-- Credit: @pankajarm

namespace OMA.X210w6_168078

open OMA.S_mo_168078

/-- The additive commutative group structure carried by a `ZModData`. -/
def toACG (M : ZModData) : AddCommGroup M.Carrier :=
  { add := M.add
    zero := M.zero
    neg := M.neg
    sub := fun a b => M.add a (M.neg b)
    add_assoc := M.add_assoc
    zero_add := M.zero_add
    add_zero := fun x => (M.add_comm x M.zero).trans (M.zero_add x)
    neg_add_cancel := fun x => (M.add_comm (M.neg x) x).trans (M.add_neg x)
    add_comm := M.add_comm
    nsmul := @nsmulRec _ ⟨M.zero⟩ ⟨M.add⟩
    zsmul := @zsmulRec _ ⟨M.zero⟩ ⟨M.add⟩ ⟨M.neg⟩ (@nsmulRec _ ⟨M.zero⟩ ⟨M.add⟩)
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl
    sub_eq_add_neg := fun _ _ => rfl }

theorem ks_comm (p q : Nat) : koszulSign p q = koszulSign q p := by
  unfold koszulSign; split_ifs <;> simp_all

theorem ks_sq (p q : Nat) : koszulSign p q * koszulSign p q = 1 := by
  unfold koszulSign; split_ifs <;> simp

theorem ks_add (p q r : Nat) : koszulSign p (q + r) * koszulSign p q = koszulSign r p := by
  unfold koszulSign; split_ifs <;> simp_all <;> omega

theorem part1 (A : ShiftedAlg) (M : ZModData) (f : A.Carrier → A.Carrier → A.Carrier → M.Carrier)
      (p q r : Nat) (a b c : A.Carrier) :
      sh21Eval (A := A) (M := M) f q r p b c a =
        M.smul (koszulSign p (q + r)) (sh12Eval (A := A) (M := M) f p q r a b c) := by
  unfold sh21Eval sh12Eval
  rw [M.smul_add, M.smul_add, ← M.mul_smul, ← M.mul_smul, ks_sq, M.one_smul, ks_add,
    ks_comm p (q + r)]
  let _ := toACG M
  have hadd : ∀ x y : M.Carrier, M.add x y = x + y := fun _ _ => rfl
  simp only [hadd]
  abel

theorem b1_zero {A : ShiftedAlg} (M : AInftyMod3 A) : M.b1 M.zero = M.zero := by
  let _ := toACG M.toZModData
  have hadd : ∀ x y : M.Carrier, M.add x y = x + y := fun _ _ => rfl
  have hz : M.zero = (0 : M.Carrier) := rfl
  have := M.b1_add M.zero M.zero
  rw [hadd, hadd, hz, add_zero] at this
  rw [hz]
  linear_combination (norm := abel) -this

theorem part2 (A : ShiftedAlg) (hA : IsCInftyAlg2 A) (M : AInftyMod3 A) :
      (∀ {r p q : Nat} {x : M.Carrier} {a b : A.Carrier},
        M.IsHomog r x → A.IsHomog p a → A.IsHomog q b →
        M.add (M.add (M.b2 (M.b2 x a) b) (M.smul (koszulSign p q) (M.b2 (M.b2 x b) a)))
              (M.add (M.b1 (sh11Mod M p q x a b)) (sh11Mod M p q (M.b1 x) a b)) = M.zero) ∧
      (IsCInftyMod3 M →
        ∀ {r p q : Nat} {x : M.Carrier} {a b : A.Carrier},
          M.IsHomog r x → A.IsHomog p a → A.IsHomog q b →
          M.add (M.b2 (M.b2 x a) b) (M.smul (koszulSign p q) (M.b2 (M.b2 x b) a)) = M.zero) ∧
      ((∀ x a b, M.b3 x a b = M.zero) → IsCInftyMod3 M) := by
  have partA : ∀ {r p q : Nat} {x : M.Carrier} {a b : A.Carrier},
        M.IsHomog r x → A.IsHomog p a → A.IsHomog q b →
        M.add (M.add (M.b2 (M.b2 x a) b) (M.smul (koszulSign p q) (M.b2 (M.b2 x b) a)))
              (M.add (M.b1 (sh11Mod M p q x a b)) (sh11Mod M p q (M.b1 x) a b)) = M.zero := by
    intro r p q x a b hx ha hb
    have E1 := M.stasheff3 hx a b
    have E2 := congrArg (M.smul (koszulSign p q)) (M.stasheff3 hx b a)
    have G := congrArg (M.smul (koszulSign r 1)) (congrArg (M.b2 x) (hA ha hb))
    rw [M.b2_add_right, M.b2_smul_right, M.b2_zero_right, M.smul_add, M.smul_zero,
      ← M.mul_smul, mul_comm, M.mul_smul] at G
    simp only [M.smul_zero, M.smul_add] at E2
    unfold sh11Mod
    rw [M.b1_add, M.b1_smul]
    let _ := toACG M.toZModData
    have hadd : ∀ x y : M.Carrier, M.add x y = x + y := fun _ _ => rfl
    have hz : M.zero = (0 : M.Carrier) := rfl
    simp only [hadd, hz] at E1 E2 G ⊢
    linear_combination (norm := abel) E1 + E2 - G
  refine ⟨partA, ?_, ?_⟩
  · intro hC r p q x a b hx ha hb
    have h := partA hx ha hb
    rw [hC ha hb x, hC ha hb (M.b1 x), b1_zero] at h
    let _ := toACG M.toZModData
    have hadd : ∀ x y : M.Carrier, M.add x y = x + y := fun _ _ => rfl
    have hz : M.zero = (0 : M.Carrier) := rfl
    simp only [hadd, hz, add_zero] at h ⊢
    exact h
  · intro h0 p q a b _ _ x
    unfold sh11Mod
    rw [h0, h0, M.smul_zero]
    let _ := toACG M.toZModData
    exact add_zero (0 : M.Carrier)

/-- The `ZModData` of an additive commutative group. -/
def zmd (X : Type) [AddCommGroup X] : ZModData where
  Carrier := X
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul := fun k x => k • x
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_neg := add_neg_cancel
  one_smul := one_smul ℤ
  neg_one_smul := neg_one_smul ℤ
  smul_zero := smul_zero
  smul_add := smul_add
  mul_smul := mul_smul

/-- The exterior algebra `Λ_ℤ(e₁, e₂)` as a shifted algebra. -/
def extA : ShiftedAlg where
  toGradedZMod := { toZModData := zmd Ext2Carrier, IsHomog := ext2IsHomog }
  b2 := ext2BarMul
  b2_add_left := by
    show ∀ a b c : Ext2Carrier, ext2BarMul (a + b) c = ext2BarMul a c + ext2BarMul b c
    intro a b c
    simp only [ext2BarMul, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp <;> ring
  b2_add_right := by
    show ∀ a b c : Ext2Carrier, ext2BarMul a (b + c) = ext2BarMul a b + ext2BarMul a c
    intro a b c
    simp only [ext2BarMul, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp <;> ring
  b2_smul_left := by
    show ∀ (k : ℤ) (a b : Ext2Carrier), ext2BarMul (k • a) b = k • ext2BarMul a b
    intro k a b
    simp only [ext2BarMul, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp <;> ring
  b2_smul_right := by
    show ∀ (k : ℤ) (a b : Ext2Carrier), ext2BarMul a (k • b) = k • ext2BarMul a b
    intro k a b
    simp only [ext2BarMul, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp <;> ring

theorem hom_fst {p : Nat} {a : Ext2Carrier} (h : ext2IsHomog p a) (hp : p ≠ 1) : a.1 = 0 := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  rcases p with _ | _ | _ | _ | p <;> simp_all [ext2IsHomog]

theorem extA_C : IsCInftyAlg2 extA := by
  intro p q a b ha hb
  show ext2BarMul a b + koszulSign p q • ext2BarMul b a = 0
  change ext2IsHomog p a at ha
  change ext2IsHomog q b at hb
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  rcases p with _ | _ | _ | _ | p <;> rcases q with _ | _ | _ | _ | q <;>
    simp only [ext2IsHomog] at ha hb <;>
    simp_all [ext2BarMul, koszulSign, Prod.ext_iff] <;> ring_nf <;> simp

/-- A non-strict `C_∞`-module over `extA`. -/
def modM1 : AInftyMod3 extA where
  toGradedZMod := { toZModData := zmd ℤ, IsHomog := fun _ _ => True }
  b1 := fun _ => (0 : ℤ)
  b2 := fun _ _ => (0 : ℤ)
  b3 := fun (x : ℤ) (a b : Ext2Carrier) => x * a.1 * b.1
  b1_add := fun _ _ => (add_zero (0 : ℤ)).symm
  b1_smul := fun k _ => (smul_zero (A := ℤ) k).symm
  b2_add_right := fun _ _ _ => (add_zero (0 : ℤ)).symm
  b2_smul_right := fun _ k _ => (smul_zero (A := ℤ) k).symm
  b2_zero_right := fun _ => rfl
  stasheff1 := fun _ => rfl
  stasheff2 := fun _ _ => (add_zero (0 : ℤ))
  stasheff3 := by
    intro r x _ a b
    show (0 : ℤ) + 0 * a.1 * b.1 + (0 + koszulSign r 1 • (0 : ℤ)) = 0
    simp

/-- An `A_∞`-module over `extA` which is not a `C_∞`-module. -/
def modM2 : AInftyMod3 extA where
  toGradedZMod := { toZModData := zmd ℤ, IsHomog := fun _ _ => True }
  b1 := fun _ => (0 : ℤ)
  b2 := fun _ _ => (0 : ℤ)
  b3 := fun (x : ℤ) (a b : Ext2Carrier) => x * a.1 * b.2.1
  b1_add := fun _ _ => (add_zero (0 : ℤ)).symm
  b1_smul := fun k _ => (smul_zero (A := ℤ) k).symm
  b2_add_right := fun _ _ _ => (add_zero (0 : ℤ)).symm
  b2_smul_right := fun _ k _ => (smul_zero (A := ℤ) k).symm
  b2_zero_right := fun _ => rfl
  stasheff1 := fun _ => rfl
  stasheff2 := fun _ _ => (add_zero (0 : ℤ))
  stasheff3 := by
    intro r x _ a b
    show (0 : ℤ) + 0 * a.1 * b.2.1 + (0 + koszulSign r 1 • (0 : ℤ)) = 0
    simp

theorem part3 : ∃ (A : ShiftedAlg) (hC : A.Carrier = Ext2Carrier),
      (∀ d x, A.IsHomog d x ↔ ext2IsHomog d (cast hC x)) ∧
      (∀ x y, cast hC (A.b2 x y) = ext2BarMul (cast hC x) (cast hC y)) ∧
      IsCInftyAlg2 A ∧
      (∃ M₁ : AInftyMod3 A, IsCInftyMod3 M₁ ∧ ∃ x a b, M₁.b3 x a b ≠ M₁.zero) ∧
      (∃ M₂ : AInftyMod3 A, ¬ IsCInftyMod3 M₂) := by
  refine ⟨extA, rfl, fun _ _ => Iff.rfl, fun _ _ => rfl, extA_C, ⟨modM1, ?_, ?_⟩, modM2, ?_⟩
  · show ∀ {p q : Nat} {a b : Ext2Carrier}, ext2IsHomog p a → ext2IsHomog q b →
      ∀ x : ℤ, x * a.1 * b.1 + koszulSign p q • (x * b.1 * a.1) = 0
    intro p q a b ha hb x
    by_cases hp : p = 1
    · by_cases hq : q = 1
      · subst hp hq
        simp [koszulSign]; ring
      · rw [hom_fst hb hq]; simp
    · rw [hom_fst ha hp]; simp
  · refine ⟨(1 : ℤ), ((1, 0, 0, 0) : Ext2Carrier), ((1, 0, 0, 0) : Ext2Carrier), ?_⟩
    show (1 : ℤ) * 1 * 1 ≠ 0
    norm_num
  · intro h
    have := h (p := 1) (q := 2) (a := ((1, 0, 0, 0) : Ext2Carrier))
      (b := ((0, 1, 0, 0) : Ext2Carrier)) (by simp [ext2IsHomog] : ext2IsHomog 1 ((1, 0, 0, 0) : Ext2Carrier))
      (by simp [ext2IsHomog] : ext2IsHomog 2 ((0, 1, 0, 0) : Ext2Carrier)) (1 : ℤ)
    change (1 : ℤ) * 1 * 1 + koszulSign 1 2 • ((1 : ℤ) * 0 * 0) = 0 at this
    norm_num at this

end OMA.X210w6_168078

open OMA.X210w6_168078 in
theorem OMA.solution : type_of% @OMA.S_mo_168078.main :=
  ⟨part1, part2, part3⟩
