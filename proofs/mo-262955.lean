import OMAStatements.S_mo_262955
import Mathlib.Tactic

open OMA.S_mo_262955

instance W20i_add (G : IntMod) : Add G.carrier := ⟨G.add⟩
instance W20i_zero (G : IntMod) : Zero G.carrier := ⟨G.zero⟩
instance W20i_neg (G : IntMod) : Neg G.carrier := ⟨G.neg⟩

instance W20i_acg (G : IntMod) : AddCommGroup G.carrier where
  add := G.add
  zero := G.zero
  neg := G.neg
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := G.add_assoc
  zero_add := G.zero_add
  add_zero := fun a => by
    show G.add a G.zero = a
    rw [G.add_comm]; exact G.zero_add a
  neg_add_cancel := fun a => by
    show G.add (G.neg a) a = G.zero
    rw [G.add_comm]; exact G.add_neg_cancel a
  add_comm := G.add_comm

section W20sec
variable (G : IntMod) (L : HTypeLieAlg)

theorem W20_add (a b : G.carrier) : G.add a b = a + b := rfl
theorem W20_neg (a : G.carrier) : G.neg a = -a := rfl
theorem W20_zero : G.zero = (0 : G.carrier) := rfl
theorem W20_smul_add (a : ℤ) (x y : G.carrier) : G.smul a (x + y) = G.smul a x + G.smul a y :=
  G.smul_add a x y
theorem W20_smul_zero (a : ℤ) : G.smul a 0 = 0 :=
  map_zero (AddMonoidHom.mk' (G.smul a) (G.smul_add a))
theorem W20_smul_neg (a : ℤ) (x : G.carrier) : G.smul a (-x) = -G.smul a x :=
  map_neg (AddMonoidHom.mk' (G.smul a) (G.smul_add a)) x
theorem W20_add_smul (a b : ℤ) (x : G.carrier) : G.smul (a + b) x = G.smul a x + G.smul b x :=
  G.add_smul a b x
theorem W20_zero_smul (x : G.carrier) : G.smul 0 x = 0 :=
  map_zero (AddMonoidHom.mk' (fun a : ℤ => G.smul a x) (fun a b => G.add_smul a b x))
theorem W20_neg_smul (a : ℤ) (x : G.carrier) : G.smul (-a) x = -G.smul a x :=
  map_neg (AddMonoidHom.mk' (fun a : ℤ => G.smul a x) (fun a b => G.add_smul a b x)) a
theorem W20_mul_smul (a b : ℤ) (x : G.carrier) : G.smul (a * b) x = G.smul a (G.smul b x) :=
  G.mul_smul a b x
theorem W20_one_smul (x : G.carrier) : G.smul 1 x = x := G.one_smul x
theorem W20_two_smul (x : G.carrier) : G.smul 2 x = x + x := by
  rw [show (2 : ℤ) = 1 + 1 from rfl, W20_add_smul, W20_one_smul]

theorem W20_ipV_addl (x₁ x₂ y : L.V.carrier) : L.ipV (x₁ + x₂) y = L.ipV x₁ y + L.ipV x₂ y :=
  L.ipV_add_left x₁ x₂ y
theorem W20_ipV_addr (x y₁ y₂ : L.V.carrier) : L.ipV x (y₁ + y₂) = L.ipV x y₁ + L.ipV x y₂ := by
  rw [L.ipV_symm, W20_ipV_addl, L.ipV_symm y₁, L.ipV_symm y₂]
theorem W20_ipV_negl (x y : L.V.carrier) : L.ipV (-x) y = -L.ipV x y :=
  map_neg (AddMonoidHom.mk' (fun x => L.ipV x y) (fun a b => L.ipV_add_left a b y)) x
theorem W20_ipV_negr (x y : L.V.carrier) : L.ipV x (-y) = -L.ipV x y := by
  rw [L.ipV_symm, W20_ipV_negl, L.ipV_symm]
theorem W20_ipV_zerol (y : L.V.carrier) : L.ipV 0 y = 0 :=
  map_zero (AddMonoidHom.mk' (fun x => L.ipV x y) (fun a b => L.ipV_add_left a b y))
theorem W20_ipV_zeror (x : L.V.carrier) : L.ipV x 0 = 0 := by
  rw [L.ipV_symm, W20_ipV_zerol]
theorem W20_ipV_smull (a : ℤ) (x y : L.V.carrier) : L.ipV (L.V.smul a x) y = a * L.ipV x y :=
  L.ipV_smul_left a x y
theorem W20_ipV_smulr (a : ℤ) (x y : L.V.carrier) : L.ipV x (L.V.smul a y) = a * L.ipV x y := by
  rw [L.ipV_symm, W20_ipV_smull, L.ipV_symm]

theorem W20_ipZ_addl (x₁ x₂ y : L.Z.carrier) : L.ipZ (x₁ + x₂) y = L.ipZ x₁ y + L.ipZ x₂ y :=
  L.ipZ_add_left x₁ x₂ y
theorem W20_ipZ_addr (x y₁ y₂ : L.Z.carrier) : L.ipZ x (y₁ + y₂) = L.ipZ x y₁ + L.ipZ x y₂ := by
  rw [L.ipZ_symm, W20_ipZ_addl, L.ipZ_symm y₁, L.ipZ_symm y₂]
theorem W20_ipZ_negl (x y : L.Z.carrier) : L.ipZ (-x) y = -L.ipZ x y :=
  map_neg (AddMonoidHom.mk' (fun x => L.ipZ x y) (fun a b => L.ipZ_add_left a b y)) x
theorem W20_ipZ_negr (x y : L.Z.carrier) : L.ipZ x (-y) = -L.ipZ x y := by
  rw [L.ipZ_symm, W20_ipZ_negl, L.ipZ_symm]
theorem W20_ipZ_zerol (y : L.Z.carrier) : L.ipZ 0 y = 0 :=
  map_zero (AddMonoidHom.mk' (fun x => L.ipZ x y) (fun a b => L.ipZ_add_left a b y))
theorem W20_ipZ_zeror (x : L.Z.carrier) : L.ipZ x 0 = 0 := by
  rw [L.ipZ_symm, W20_ipZ_zerol]
theorem W20_ipZ_smull (a : ℤ) (x y : L.Z.carrier) : L.ipZ (L.Z.smul a x) y = a * L.ipZ x y :=
  L.ipZ_smul_left a x y
theorem W20_ipZ_smulr (a : ℤ) (x y : L.Z.carrier) : L.ipZ x (L.Z.smul a y) = a * L.ipZ x y := by
  rw [L.ipZ_symm, W20_ipZ_smull, L.ipZ_symm]

theorem W20_br_addl (x₁ x₂ y : L.V.carrier) :
    L.bracket (x₁ + x₂) y = L.bracket x₁ y + L.bracket x₂ y := L.bracket_add_left x₁ x₂ y
theorem W20_br_addr (x y₁ y₂ : L.V.carrier) :
    L.bracket x (y₁ + y₂) = L.bracket x y₁ + L.bracket x y₂ := L.bracket_add_right x y₁ y₂
theorem W20_br_negl (x y : L.V.carrier) : L.bracket (-x) y = -L.bracket x y :=
  map_neg (AddMonoidHom.mk' (fun x => L.bracket x y) (fun a b => L.bracket_add_left a b y)) x
theorem W20_br_negr (x y : L.V.carrier) : L.bracket x (-y) = -L.bracket x y :=
  map_neg (AddMonoidHom.mk' (fun y => L.bracket x y) (fun a b => L.bracket_add_right x a b)) y
theorem W20_br_zerol (y : L.V.carrier) : L.bracket 0 y = 0 :=
  map_zero (AddMonoidHom.mk' (fun x => L.bracket x y) (fun a b => L.bracket_add_left a b y))
theorem W20_br_zeror (x : L.V.carrier) : L.bracket x 0 = 0 :=
  map_zero (AddMonoidHom.mk' (fun y => L.bracket x y) (fun a b => L.bracket_add_right x a b))
theorem W20_br_self (x : L.V.carrier) : L.bracket x x = 0 := L.bracket_self x
theorem W20_br_anti (x y : L.V.carrier) : L.bracket y x = -L.bracket x y := by
  have h := L.bracket_self (x + y)
  rw [W20_zero, W20_br_addl, W20_br_addr, W20_br_addr, W20_br_self, W20_br_self] at h
  rw [eq_neg_iff_add_eq_zero, add_comm]
  rw [← h]; abel
theorem W20_br_smull (a : ℤ) (x y : L.V.carrier) :
    L.bracket (L.V.smul a x) y = L.Z.smul a (L.bracket x y) := L.bracket_smul_left a x y
theorem W20_br_smulr (a : ℤ) (x y : L.V.carrier) :
    L.bracket x (L.V.smul a y) = L.Z.smul a (L.bracket x y) := by
  rw [W20_br_anti L (L.V.smul a y) x, W20_br_smull, W20_br_anti L x y, W20_smul_neg, neg_neg]

theorem W20_J_addl (z w : L.Z.carrier) (x : L.V.carrier) : L.J (z + w) x = L.J z x + L.J w x :=
  L.J_add_left z w x
theorem W20_J_addr (z : L.Z.carrier) (x y : L.V.carrier) : L.J z (x + y) = L.J z x + L.J z y :=
  L.J_add_right z x y
theorem W20_J_negl (z : L.Z.carrier) (x : L.V.carrier) : L.J (-z) x = -L.J z x :=
  map_neg (AddMonoidHom.mk' (fun z => L.J z x) (fun a b => L.J_add_left a b x)) z
theorem W20_J_negr (z : L.Z.carrier) (x : L.V.carrier) : L.J z (-x) = -L.J z x :=
  map_neg (AddMonoidHom.mk' (fun x => L.J z x) (fun a b => L.J_add_right z a b)) x
theorem W20_J_zerol (x : L.V.carrier) : L.J 0 x = 0 :=
  map_zero (AddMonoidHom.mk' (fun z => L.J z x) (fun a b => L.J_add_left a b x))
theorem W20_J_zeror (z : L.Z.carrier) : L.J z 0 = 0 :=
  map_zero (AddMonoidHom.mk' (fun x => L.J z x) (fun a b => L.J_add_right z a b))
theorem W20_J_smulr (z : L.Z.carrier) (a : ℤ) (x : L.V.carrier) :
    L.J z (L.V.smul a x) = L.V.smul a (L.J z x) := L.J_smul_right z a x

theorem W20_1a (z : L.Z.carrier) (x y : L.V.carrier) :
    L.ipV (L.J z x) y = -(L.ipV x (L.J z y)) := by
  rw [L.J_adj, L.ipV_symm x, L.J_adj, W20_br_anti L x y, W20_ipZ_negr, neg_neg]

theorem W20_1b (z w : L.Z.carrier) (x : L.V.carrier) :
    L.V.add (L.J z (L.J w x)) (L.J w (L.J z x)) = L.V.smul (-(2 * L.ipZ z w)) x := by
  have h := L.J_sq (L.Z.add z w) x
  have hz := L.J_sq z x
  have hw := L.J_sq w x
  simp only [W20_add, W20_neg, W20_zero, W20_smul_add, W20_smul_zero, W20_smul_neg, W20_add_smul, W20_zero_smul, W20_neg_smul, W20_mul_smul, W20_one_smul, W20_two_smul, W20_ipV_addl, W20_ipV_addr, W20_ipV_negl, W20_ipV_negr, W20_ipV_zerol, W20_ipV_zeror, W20_ipV_smull, W20_ipV_smulr, W20_ipZ_addl, W20_ipZ_addr, W20_ipZ_negl, W20_ipZ_negr, W20_ipZ_zerol, W20_ipZ_zeror, W20_ipZ_smull, W20_ipZ_smulr, W20_br_addl, W20_br_addr, W20_br_negl, W20_br_negr, W20_br_zerol, W20_br_zeror, W20_br_smull, W20_br_smulr, W20_br_self, W20_J_addl, W20_J_addr, W20_J_negl, W20_J_negr, W20_J_zerol, W20_J_zeror, W20_J_smulr, neg_neg, neg_zero, add_zero, zero_add] at h hz hw ⊢
  rw [L.ipZ_symm w z, hz, hw] at h
  rw [← sub_eq_zero, ← sub_eq_zero.mpr h]
  abel

theorem W20_1c (z : L.Z.carrier) (x y : L.V.carrier) :
    L.ipV (L.J z x) (L.J z y) = L.ipZ z z * L.ipV x y := by
  rw [W20_1a, L.J_sq, W20_ipV_smulr]; ring

theorem W20_1d (z : L.Z.carrier) (x : L.V.carrier) :
    L.ipZ (L.bracket x (L.J z x)) z = L.ipZ z z * L.ipV x x := by
  rw [L.ipZ_symm, ← L.J_adj, W20_1c]

theorem W20_Jvv (z : L.Z.carrier) (v : L.V.carrier) : L.ipV (L.J z v) v = 0 := by
  have h := W20_1a L z v v
  rw [L.ipV_symm v] at h
  linarith

theorem W20_comm (p q : HTypeElem L) :
    hComm L p q = (L.V.zero, L.Z.smul 2 (L.bracket p.1 q.1)) := by
  simp only [hComm, hMul, hInv]
  refine Prod.ext ?_ ?_ <;> simp only [W20_add, W20_neg, W20_zero, W20_smul_add, W20_smul_zero, W20_smul_neg, W20_add_smul, W20_zero_smul, W20_neg_smul, W20_mul_smul, W20_one_smul, W20_two_smul, W20_ipV_addl, W20_ipV_addr, W20_ipV_negl, W20_ipV_negr, W20_ipV_zerol, W20_ipV_zeror, W20_ipV_smull, W20_ipV_smulr, W20_ipZ_addl, W20_ipZ_addr, W20_ipZ_negl, W20_ipZ_negr, W20_ipZ_zerol, W20_ipZ_zeror, W20_ipZ_smull, W20_ipZ_smulr, W20_br_addl, W20_br_addr, W20_br_negl, W20_br_negr, W20_br_zerol, W20_br_zeror, W20_br_smull, W20_br_smulr, W20_br_self, W20_J_addl, W20_J_addr, W20_J_negl, W20_J_negr, W20_J_zerol, W20_J_zeror, W20_J_smulr, neg_neg, neg_zero, add_zero, zero_add]
  · abel
  · rw [W20_br_anti L p.1 q.1]; abel

end W20sec

theorem W20_p1 (L : HTypeLieAlg) :
      (∀ (z : L.Z.carrier) (x y : L.V.carrier),
        L.ipV (L.J z x) y = -(L.ipV x (L.J z y))) ∧
      (∀ (z w : L.Z.carrier) (x : L.V.carrier),
        L.V.add (L.J z (L.J w x)) (L.J w (L.J z x)) =
          L.V.smul (-(2 * L.ipZ z w)) x) ∧
      (∀ (z : L.Z.carrier) (x y : L.V.carrier),
        L.ipV (L.J z x) (L.J z y) = L.ipZ z z * L.ipV x y) ∧
      (∀ (z : L.Z.carrier) (x : L.V.carrier),
        L.ipZ (L.bracket x (L.J z x)) z = L.ipZ z z * L.ipV x x) :=
  ⟨W20_1a L, W20_1b L, W20_1c L, W20_1d L⟩

theorem W20_p2 (L : HTypeLieAlg) :
      (∀ p q r : HTypeElem L,
        hMul L (hMul L p q) r = hMul L p (hMul L q r)) ∧
      (∀ p : HTypeElem L,
        hMul L (hOne L) p = p ∧ hMul L p (hOne L) = p ∧
        hMul L p (hInv L p) = hOne L ∧ hMul L (hInv L p) p = hOne L) ∧
      (∀ p q : HTypeElem L,
        hComm L p q = (L.V.zero, L.Z.smul 2 (L.bracket p.1 q.1))) ∧
      (∀ p q r : HTypeElem L,
        hComm L (hComm L p q) r = hOne L) ∧
      (IsPosDef L → (∃ z₀ : L.Z.carrier, z₀ ≠ L.Z.zero) →
        ∀ p : HTypeElem L,
          (∀ q : HTypeElem L, hMul L p q = hMul L q p) ↔ p.1 = L.V.zero) := by
  refine ⟨fun p q r => ?_, fun p => ?_, W20_comm L, fun p q r => ?_, ?_⟩
  · simp only [hMul]
    refine Prod.ext ?_ ?_ <;> simp only [W20_add, W20_neg, W20_zero, W20_smul_add, W20_smul_zero, W20_smul_neg, W20_add_smul, W20_zero_smul, W20_neg_smul, W20_mul_smul, W20_one_smul, W20_two_smul, W20_ipV_addl, W20_ipV_addr, W20_ipV_negl, W20_ipV_negr, W20_ipV_zerol, W20_ipV_zeror, W20_ipV_smull, W20_ipV_smulr, W20_ipZ_addl, W20_ipZ_addr, W20_ipZ_negl, W20_ipZ_negr, W20_ipZ_zerol, W20_ipZ_zeror, W20_ipZ_smull, W20_ipZ_smulr, W20_br_addl, W20_br_addr, W20_br_negl, W20_br_negr, W20_br_zerol, W20_br_zeror, W20_br_smull, W20_br_smulr, W20_br_self, W20_J_addl, W20_J_addr, W20_J_negl, W20_J_negr, W20_J_zerol, W20_J_zeror, W20_J_smulr, neg_neg, neg_zero, add_zero, zero_add] <;> abel
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hMul, hOne, hInv] <;> refine Prod.ext ?_ ?_ <;>
      simp only [W20_add, W20_neg, W20_zero, W20_smul_add, W20_smul_zero, W20_smul_neg, W20_add_smul, W20_zero_smul, W20_neg_smul, W20_mul_smul, W20_one_smul, W20_two_smul, W20_ipV_addl, W20_ipV_addr, W20_ipV_negl, W20_ipV_negr, W20_ipV_zerol, W20_ipV_zeror, W20_ipV_smull, W20_ipV_smulr, W20_ipZ_addl, W20_ipZ_addr, W20_ipZ_negl, W20_ipZ_negr, W20_ipZ_zerol, W20_ipZ_zeror, W20_ipZ_smull, W20_ipZ_smulr, W20_br_addl, W20_br_addr, W20_br_negl, W20_br_negr, W20_br_zerol, W20_br_zeror, W20_br_smull, W20_br_smulr, W20_br_self, W20_J_addl, W20_J_addr, W20_J_negl, W20_J_negr, W20_J_zerol, W20_J_zeror, W20_J_smulr, neg_neg, neg_zero, add_zero, zero_add] <;> abel
  · rw [W20_comm, W20_comm]
    simp only [hOne, W20_add, W20_neg, W20_zero, W20_smul_add, W20_smul_zero, W20_smul_neg, W20_add_smul, W20_zero_smul, W20_neg_smul, W20_mul_smul, W20_one_smul, W20_two_smul, W20_ipV_addl, W20_ipV_addr, W20_ipV_negl, W20_ipV_negr, W20_ipV_zerol, W20_ipV_zeror, W20_ipV_smull, W20_ipV_smulr, W20_ipZ_addl, W20_ipZ_addr, W20_ipZ_negl, W20_ipZ_negr, W20_ipZ_zerol, W20_ipZ_zeror, W20_ipZ_smull, W20_ipZ_smulr, W20_br_addl, W20_br_addr, W20_br_negl, W20_br_negr, W20_br_zerol, W20_br_zeror, W20_br_smull, W20_br_smulr, W20_br_self, W20_J_addl, W20_J_addr, W20_J_negl, W20_J_negr, W20_J_zerol, W20_J_zeror, W20_J_smulr, neg_neg, neg_zero, add_zero, zero_add]
  · rintro ⟨hV, hZ⟩ ⟨z₀, hz₀⟩ p
    constructor
    · intro hc
      have hq := hc (L.J z₀ p.1, L.Z.zero)
      have h2 := congrArg Prod.snd hq
      simp only [hMul, W20_add, W20_neg, W20_zero, W20_smul_add, W20_smul_zero, W20_smul_neg, W20_add_smul, W20_zero_smul, W20_neg_smul, W20_mul_smul, W20_one_smul, W20_two_smul, W20_ipV_addl, W20_ipV_addr, W20_ipV_negl, W20_ipV_negr, W20_ipV_zerol, W20_ipV_zeror, W20_ipV_smull, W20_ipV_smulr, W20_ipZ_addl, W20_ipZ_addr, W20_ipZ_negl, W20_ipZ_negr, W20_ipZ_zerol, W20_ipZ_zeror, W20_ipZ_smull, W20_ipZ_smulr, W20_br_addl, W20_br_addr, W20_br_negl, W20_br_negr, W20_br_zerol, W20_br_zeror, W20_br_smull, W20_br_smulr, W20_br_self, W20_J_addl, W20_J_addr, W20_J_negl, W20_J_negr, W20_J_zerol, W20_J_zeror, W20_J_smulr, neg_neg, neg_zero, add_zero, zero_add] at h2
      rw [W20_br_anti L p.1 (L.J z₀ p.1)] at h2
      have h3 : L.bracket p.1 (L.J z₀ p.1) + L.bracket p.1 (L.J z₀ p.1) = 0 := by
        rw [← sub_eq_zero.mpr h2]; abel
      have h4 := congrArg (fun t => L.ipZ t z₀) h3
      simp only [W20_add, W20_neg, W20_zero, W20_smul_add, W20_smul_zero, W20_smul_neg, W20_add_smul, W20_zero_smul, W20_neg_smul, W20_mul_smul, W20_one_smul, W20_two_smul, W20_ipV_addl, W20_ipV_addr, W20_ipV_negl, W20_ipV_negr, W20_ipV_zerol, W20_ipV_zeror, W20_ipV_smull, W20_ipV_smulr, W20_ipZ_addl, W20_ipZ_addr, W20_ipZ_negl, W20_ipZ_negr, W20_ipZ_zerol, W20_ipZ_zeror, W20_ipZ_smull, W20_ipZ_smulr, W20_br_addl, W20_br_addr, W20_br_negl, W20_br_negr, W20_br_zerol, W20_br_zeror, W20_br_smull, W20_br_smulr, W20_br_self, W20_J_addl, W20_J_addr, W20_J_negl, W20_J_negr, W20_J_zerol, W20_J_zeror, W20_J_smulr, neg_neg, neg_zero, add_zero, zero_add, W20_1d] at h4
      have h5 : L.ipZ z₀ z₀ * L.ipV p.1 p.1 = 0 := by linarith
      rcases mul_eq_zero.mp h5 with h6 | h6
      · exact absurd (hZ z₀ h6) hz₀
      · exact hV p.1 h6
    · intro h q
      obtain ⟨v, z⟩ := p
      simp only at h
      subst h
      simp only [hMul]
      refine Prod.ext ?_ ?_ <;> simp only [W20_add, W20_neg, W20_zero, W20_smul_add, W20_smul_zero, W20_smul_neg, W20_add_smul, W20_zero_smul, W20_neg_smul, W20_mul_smul, W20_one_smul, W20_two_smul, W20_ipV_addl, W20_ipV_addr, W20_ipV_negl, W20_ipV_negr, W20_ipV_zerol, W20_ipV_zeror, W20_ipV_smull, W20_ipV_smulr, W20_ipZ_addl, W20_ipZ_addr, W20_ipZ_negl, W20_ipZ_negr, W20_ipZ_zerol, W20_ipZ_zeror, W20_ipZ_smull, W20_ipZ_smulr, W20_br_addl, W20_br_addr, W20_br_negl, W20_br_negr, W20_br_zerol, W20_br_zeror, W20_br_smull, W20_br_smulr, W20_br_self, W20_J_addl, W20_J_addr, W20_J_negl, W20_J_negr, W20_J_zerol, W20_J_zeror, W20_J_smulr, neg_neg, neg_zero, add_zero, zero_add] <;> abel

theorem W20_p3 (L : HTypeLieAlg) (t : Int) (p q : HTypeElem L) :
      hDilate L t (hMul L p q) = hMul L (hDilate L t p) (hDilate L t q) ∧
      koranyi4 L (hDilate L t p) = (t * t) * (t * t) * koranyi4 L p ∧
      L.ipV (kaplanGrad L p) (kaplanGrad L p) = L.ipV p.1 p.1 * koranyi4 L p := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [hDilate, hMul]
    refine Prod.ext ?_ ?_ <;> simp only [W20_add, W20_neg, W20_zero, W20_smul_add, W20_smul_zero, W20_smul_neg, W20_add_smul, W20_zero_smul, W20_neg_smul, W20_mul_smul, W20_one_smul, W20_two_smul, W20_ipV_addl, W20_ipV_addr, W20_ipV_negl, W20_ipV_negr, W20_ipV_zerol, W20_ipV_zeror, W20_ipV_smull, W20_ipV_smulr, W20_ipZ_addl, W20_ipZ_addr, W20_ipZ_negl, W20_ipZ_negr, W20_ipZ_zerol, W20_ipZ_zeror, W20_ipZ_smull, W20_ipZ_smulr, W20_br_addl, W20_br_addr, W20_br_negl, W20_br_negr, W20_br_zerol, W20_br_zeror, W20_br_smull, W20_br_smulr, W20_br_self, W20_J_addl, W20_J_addr, W20_J_negl, W20_J_negr, W20_J_zerol, W20_J_zeror, W20_J_smulr, neg_neg, neg_zero, add_zero, zero_add]
  · simp only [koranyi4, hDilate, W20_add, W20_neg, W20_zero, W20_smul_add, W20_smul_zero, W20_smul_neg, W20_add_smul, W20_zero_smul, W20_neg_smul, W20_mul_smul, W20_one_smul, W20_two_smul, W20_ipV_addl, W20_ipV_addr, W20_ipV_negl, W20_ipV_negr, W20_ipV_zerol, W20_ipV_zeror, W20_ipV_smull, W20_ipV_smulr, W20_ipZ_addl, W20_ipZ_addr, W20_ipZ_negl, W20_ipZ_negr, W20_ipZ_zerol, W20_ipZ_zeror, W20_ipZ_smull, W20_ipZ_smulr, W20_br_addl, W20_br_addr, W20_br_negl, W20_br_negr, W20_br_zerol, W20_br_zeror, W20_br_smull, W20_br_smulr, W20_br_self, W20_J_addl, W20_J_addr, W20_J_negl, W20_J_negr, W20_J_zerol, W20_J_zeror, W20_J_smulr, neg_neg, neg_zero, add_zero, zero_add]
    ring
  · obtain ⟨v, z⟩ := p
    simp only [kaplanGrad, koranyi4, W20_add, W20_neg, W20_zero, W20_smul_add, W20_smul_zero, W20_smul_neg, W20_add_smul, W20_zero_smul, W20_neg_smul, W20_mul_smul, W20_one_smul, W20_two_smul, W20_ipV_addl, W20_ipV_addr, W20_ipV_negl, W20_ipV_negr, W20_ipV_zerol, W20_ipV_zeror, W20_ipV_smull, W20_ipV_smulr, W20_ipZ_addl, W20_ipZ_addr, W20_ipZ_negl, W20_ipZ_negr, W20_ipZ_zerol, W20_ipZ_zeror, W20_ipZ_smull, W20_ipZ_smulr, W20_br_addl, W20_br_addr, W20_br_negl, W20_br_negr, W20_br_zerol, W20_br_zeror, W20_br_smull, W20_br_smulr, W20_br_self, W20_J_addl, W20_J_addr, W20_J_negl, W20_J_negr, W20_J_zerol, W20_J_zeror, W20_J_smulr, neg_neg, neg_zero, add_zero, zero_add]
    rw [W20_Jvv, L.ipV_symm v (L.J z v), W20_Jvv, W20_1c]
    ring

def W20_IM (α : Type) [AddCommGroup α] : IntMod where
  carrier := α
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := fun a x => a • x
  add_comm := add_comm
  add_assoc := add_assoc
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel
  smul_add := fun a x y => smul_add a x y
  add_smul := fun a b x => add_smul a b x
  mul_smul := fun a b x => mul_smul a b x
  one_smul := fun x => one_smul ℤ x

def W20_H : HTypeLieAlg where
  V := W20_IM (ℤ × ℤ)
  Z := W20_IM ℤ
  ipV := fun x y => (show ℤ × ℤ from x).1 * (show ℤ × ℤ from y).1 +
    (show ℤ × ℤ from x).2 * (show ℤ × ℤ from y).2
  ipZ := fun z w => (show ℤ from z) * (show ℤ from w)
  ipV_symm := fun x y => by
    change ℤ × ℤ at x y; obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
    simp only; ring
  ipV_add_left := fun x₁ x₂ y => by
    change ℤ × ℤ at x₁ x₂ y; obtain ⟨a1, a2⟩ := x₁; obtain ⟨b1, b2⟩ := x₂; obtain ⟨y1, y2⟩ := y
    simp only [W20_IM, Prod.mk_add_mk]; ring
  ipV_smul_left := fun a x y => by
    change ℤ × ℤ at x y; obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
    simp only [W20_IM, Prod.smul_mk, smul_eq_mul]; ring
  ipZ_symm := fun z w => by
    change ℤ at z w; simp only; ring
  ipZ_add_left := fun z₁ z₂ w => by
    change ℤ at z₁ z₂ w; simp only [W20_IM]; ring
  ipZ_smul_left := fun a z w => by
    change ℤ at z w; simp only [W20_IM, smul_eq_mul]; ring
  bracket := fun x y => (show ℤ × ℤ from x).1 * (show ℤ × ℤ from y).2 -
    (show ℤ × ℤ from x).2 * (show ℤ × ℤ from y).1
  bracket_self := fun x => by
    change ℤ × ℤ at x; obtain ⟨x1, x2⟩ := x
    simp only [W20_IM]; ring
  bracket_add_left := fun x₁ x₂ y => by
    change ℤ × ℤ at x₁ x₂ y; obtain ⟨a1, a2⟩ := x₁; obtain ⟨b1, b2⟩ := x₂; obtain ⟨y1, y2⟩ := y
    simp only [W20_IM, Prod.mk_add_mk]; ring
  bracket_add_right := fun x y₁ y₂ => by
    change ℤ × ℤ at x y₁ y₂; obtain ⟨a1, a2⟩ := y₁; obtain ⟨b1, b2⟩ := y₂; obtain ⟨x1, x2⟩ := x
    simp only [W20_IM, Prod.mk_add_mk]; ring
  bracket_smul_left := fun a x y => by
    change ℤ × ℤ at x y; obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
    simp only [W20_IM, Prod.smul_mk, smul_eq_mul]; ring
  J := fun z x => ((-((show ℤ from z) * (show ℤ × ℤ from x).2)),
    (show ℤ from z) * (show ℤ × ℤ from x).1)
  J_add_left := fun z w x => by
    change ℤ at z w; change ℤ × ℤ at x; obtain ⟨x1, x2⟩ := x
    simp only [W20_IM, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨by ring, by ring⟩
  J_add_right := fun z x y => by
    change ℤ at z; change ℤ × ℤ at x y; obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
    simp only [W20_IM, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨by ring, by ring⟩
  J_smul_right := fun z a x => by
    change ℤ at z; change ℤ × ℤ at x; obtain ⟨x1, x2⟩ := x
    simp only [W20_IM, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    exact ⟨by ring, by ring⟩
  J_adj := fun z x y => by
    change ℤ at z; change ℤ × ℤ at x y; obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
    simp only [W20_IM]; ring
  J_sq := fun z x => by
    change ℤ at z; change ℤ × ℤ at x; obtain ⟨x1, x2⟩ := x
    simp only [W20_IM, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    exact ⟨by ring, by ring⟩

abbrev W20_Z4 := ℤ × ℤ × ℤ × ℤ
abbrev W20_Z3 := ℤ × ℤ × ℤ

def W20_Q : HTypeLieAlg where
  V := W20_IM W20_Z4
  Z := W20_IM W20_Z3
  ipV := fun x y =>
    (show W20_Z4 from x).1 * (show W20_Z4 from y).1 +
    (show W20_Z4 from x).2.1 * (show W20_Z4 from y).2.1 +
    (show W20_Z4 from x).2.2.1 * (show W20_Z4 from y).2.2.1 +
    (show W20_Z4 from x).2.2.2 * (show W20_Z4 from y).2.2.2
  ipZ := fun z w =>
    (show W20_Z3 from z).1 * (show W20_Z3 from w).1 +
    (show W20_Z3 from z).2.1 * (show W20_Z3 from w).2.1 +
    (show W20_Z3 from z).2.2 * (show W20_Z3 from w).2.2
  ipV_symm := fun x y => by
    change W20_Z4 at x y; obtain ⟨x0, x1, x2, x3⟩ := x; obtain ⟨y0, y1, y2, y3⟩ := y
    simp only; ring
  ipV_add_left := fun x y w => by
    change W20_Z4 at x y w
    obtain ⟨x0, x1, x2, x3⟩ := x; obtain ⟨y0, y1, y2, y3⟩ := y; obtain ⟨w0, w1, w2, w3⟩ := w
    simp only [W20_IM, Prod.mk_add_mk]; ring
  ipV_smul_left := fun a x y => by
    change W20_Z4 at x y; obtain ⟨x0, x1, x2, x3⟩ := x; obtain ⟨y0, y1, y2, y3⟩ := y
    simp only [W20_IM, Prod.smul_mk, smul_eq_mul]; ring
  ipZ_symm := fun z w => by
    change W20_Z3 at z w; obtain ⟨z0, z1, z2⟩ := z; obtain ⟨w0, w1, w2⟩ := w
    simp only; ring
  ipZ_add_left := fun z y w => by
    change W20_Z3 at z y w
    obtain ⟨z0, z1, z2⟩ := z; obtain ⟨y0, y1, y2⟩ := y; obtain ⟨w0, w1, w2⟩ := w
    simp only [W20_IM, Prod.mk_add_mk]; ring
  ipZ_smul_left := fun a z w => by
    change W20_Z3 at z w; obtain ⟨z0, z1, z2⟩ := z; obtain ⟨w0, w1, w2⟩ := w
    simp only [W20_IM, Prod.smul_mk, smul_eq_mul]; ring
  bracket := fun x y =>
    ((-(show W20_Z4 from x).2.1 * (show W20_Z4 from y).1 +
        (show W20_Z4 from x).1 * (show W20_Z4 from y).2.1 -
        (show W20_Z4 from x).2.2.2 * (show W20_Z4 from y).2.2.1 +
        (show W20_Z4 from x).2.2.1 * (show W20_Z4 from y).2.2.2,
      -(show W20_Z4 from x).2.2.1 * (show W20_Z4 from y).1 +
        (show W20_Z4 from x).2.2.2 * (show W20_Z4 from y).2.1 +
        (show W20_Z4 from x).1 * (show W20_Z4 from y).2.2.1 -
        (show W20_Z4 from x).2.1 * (show W20_Z4 from y).2.2.2,
      -(show W20_Z4 from x).2.2.2 * (show W20_Z4 from y).1 -
        (show W20_Z4 from x).2.2.1 * (show W20_Z4 from y).2.1 +
        (show W20_Z4 from x).2.1 * (show W20_Z4 from y).2.2.1 +
        (show W20_Z4 from x).1 * (show W20_Z4 from y).2.2.2) : W20_Z3)
  bracket_self := fun x => by
    change W20_Z4 at x; obtain ⟨x0, x1, x2, x3⟩ := x
    simp only [W20_IM, Prod.mk.injEq, Prod.mk_zero_zero, Prod.mk_eq_zero]
    exact ⟨by ring, by ring, by ring⟩
  bracket_add_left := fun x y w => by
    change W20_Z4 at x y w
    obtain ⟨x0, x1, x2, x3⟩ := x; obtain ⟨y0, y1, y2, y3⟩ := y; obtain ⟨w0, w1, w2, w3⟩ := w
    simp only [W20_IM, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  bracket_add_right := fun w x y => by
    change W20_Z4 at x y w
    obtain ⟨x0, x1, x2, x3⟩ := x; obtain ⟨y0, y1, y2, y3⟩ := y; obtain ⟨w0, w1, w2, w3⟩ := w
    simp only [W20_IM, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  bracket_smul_left := fun a x y => by
    change W20_Z4 at x y; obtain ⟨x0, x1, x2, x3⟩ := x; obtain ⟨y0, y1, y2, y3⟩ := y
    simp only [W20_IM, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  J := fun z x =>
    ((-((show W20_Z3 from z).1 * (show W20_Z4 from x).2.1) -
        (show W20_Z3 from z).2.1 * (show W20_Z4 from x).2.2.1 -
        (show W20_Z3 from z).2.2 * (show W20_Z4 from x).2.2.2,
      (show W20_Z3 from z).1 * (show W20_Z4 from x).1 +
        (show W20_Z3 from z).2.1 * (show W20_Z4 from x).2.2.2 -
        (show W20_Z3 from z).2.2 * (show W20_Z4 from x).2.2.1,
      -((show W20_Z3 from z).1 * (show W20_Z4 from x).2.2.2) +
        (show W20_Z3 from z).2.1 * (show W20_Z4 from x).1 +
        (show W20_Z3 from z).2.2 * (show W20_Z4 from x).2.1,
      (show W20_Z3 from z).1 * (show W20_Z4 from x).2.2.1 -
        (show W20_Z3 from z).2.1 * (show W20_Z4 from x).2.1 +
        (show W20_Z3 from z).2.2 * (show W20_Z4 from x).1) : W20_Z4)
  J_add_left := fun z y x => by
    change W20_Z3 at z y; change W20_Z4 at x
    obtain ⟨z0, z1, z2⟩ := z; obtain ⟨y0, y1, y2⟩ := y; obtain ⟨x0, x1, x2, x3⟩ := x
    simp only [W20_IM, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  J_add_right := fun z x y => by
    change W20_Z3 at z; change W20_Z4 at x y
    obtain ⟨z0, z1, z2⟩ := z; obtain ⟨x0, x1, x2, x3⟩ := x; obtain ⟨y0, y1, y2, y3⟩ := y
    simp only [W20_IM, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  J_smul_right := fun z a x => by
    change W20_Z3 at z; change W20_Z4 at x
    obtain ⟨z0, z1, z2⟩ := z; obtain ⟨x0, x1, x2, x3⟩ := x
    simp only [W20_IM, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  J_adj := fun z x y => by
    change W20_Z3 at z; change W20_Z4 at x y
    obtain ⟨z0, z1, z2⟩ := z; obtain ⟨x0, x1, x2, x3⟩ := x; obtain ⟨y0, y1, y2, y3⟩ := y
    simp only [W20_IM]; ring
  J_sq := fun z x => by
    change W20_Z3 at z; change W20_Z4 at x
    obtain ⟨z0, z1, z2⟩ := z; obtain ⟨x0, x1, x2, x3⟩ := x
    simp only [W20_IM, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩

theorem W20_sq0 (a b : ℤ) (h : a * a + b * b = 0) : a = 0 := by
  nlinarith [sq_nonneg a, sq_nonneg b]

theorem W20_p4 : ∃ (H Q : HTypeLieAlg),
      IsPosDef H ∧
      (∃ (e : H.Z.carrier), e ≠ H.Z.zero ∧ ∀ z : H.Z.carrier, ∃ c : Int, z = H.Z.smul c e) ∧
      IsPosDef Q ∧
      (∃ (e₁ e₂ e₃ : Q.Z.carrier),
        Q.ipZ e₁ e₁ = 1 ∧ Q.ipZ e₂ e₂ = 1 ∧ Q.ipZ e₃ e₃ = 1 ∧
        Q.ipZ e₁ e₂ = 0 ∧ Q.ipZ e₁ e₃ = 0 ∧ Q.ipZ e₂ e₃ = 0 ∧
        ∀ (c₁ c₂ c₃ : Int),
          Q.Z.add (Q.Z.add (Q.Z.smul c₁ e₁) (Q.Z.smul c₂ e₂)) (Q.Z.smul c₃ e₃) = Q.Z.zero →
          c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0) := by
  refine ⟨W20_H, W20_Q, ⟨?_, ?_⟩, ⟨(1 : ℤ), ?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨((1 : ℤ), (0 : ℤ), (0 : ℤ)), ((0 : ℤ), (1 : ℤ), (0 : ℤ)), ((0 : ℤ), (0 : ℤ), (1 : ℤ)),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨a, b⟩ h
    change a * a + b * b = 0 at h
    have ha : a = 0 := W20_sq0 a b h
    have hb : b = 0 := W20_sq0 b a (by linarith)
    subst ha hb; rfl
  · intro z h
    change ℤ at z
    change z * z = 0 at h
    exact W20_sq0 z 0 (by simpa using h)
  · show (1 : ℤ) ≠ 0
    norm_num
  · intro z
    change ℤ at z
    exact ⟨z, by show z = z • (1 : ℤ); simp⟩
  · rintro ⟨a, b, c, d⟩ h
    change a * a + b * b + c * c + d * d = 0 at h
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    subst ha hb hc hd; rfl
  · rintro ⟨a, b, c⟩ h
    change a * a + b * b + c * c = 0 at h
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    subst ha hb hc; rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · intro c₁ c₂ c₃ h
    change ((c₁ • ((1 : ℤ), (0 : ℤ), (0 : ℤ)) + c₂ • ((0 : ℤ), (1 : ℤ), (0 : ℤ))) +
      c₃ • ((0 : ℤ), (0 : ℤ), (1 : ℤ)) : ℤ × ℤ × ℤ) = 0 at h
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_262955.main :=
  ⟨W20_p1, W20_p2, W20_p3, W20_p4⟩
