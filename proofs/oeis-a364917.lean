import OMAStatements.S_oeis_a364917
import Mathlib


namespace Oeisa364917M1

open CategoryTheory OMA.S_oeis_a364917

/-- `tower` invariant under `MulEquiv` at any starting stage. -/
noncomputable def tower_congr {n m s1 s2 : ℕ} (e : tower n s1 ≃* tower m s2) :
    ∀ k : ℕ, tower n (s1 + k) ≃* tower m (s2 + k)
  | 0 => e
  | k + 1 => MulAut.congr (tower_congr e k)

/-- Establish `Stabilized` from an isomorphism at `stage`. -/
theorem stabilized_of_equiv {n stage order : ℕ} {G : Type} [Group G]
    (e : tower n stage ≃* G) (hcard : Nat.card G = order)
    (hiso : Nonempty (G ≃* MulAut G)) :
    Stabilized n stage order := by
  refine ⟨?_, ?_⟩
  · rw [Nat.card_congr e.toEquiv, hcard]
  · obtain ⟨h⟩ := hiso
    exact ⟨(e.trans h).trans (MulAut.congr e).symm⟩

/-- Transfer `Stabilized` from `tower n s1` to `tower m s2`. -/
theorem stabilized_of_tower_equiv {n m s1 s2 order : ℕ}
    (e : tower n s1 ≃* tower m s2) (hs : Stabilized m s2 order) :
    Stabilized n s1 order := by
  refine ⟨?_, ?_⟩
  · rw [Nat.card_congr e.toEquiv]; exact hs.1
  · obtain ⟨h⟩ := hs.2
    exact ⟨(e.trans h).trans (MulAut.congr e).symm⟩

/-- Stage 1 of `tower n` is isomorphic to `(ZMod n)ˣ`. -/
noncomputable def towerOneEquivUnits (n : ℕ) : tower n 1 ≃* (ZMod n)ˣ :=
  (MulAutMultiplicative (ZMod n)).trans (ZMod.AddAutEquivUnits n).toMultiplicative

/-- CRT decomposition for `(ZMod (m * n))ˣ`. -/
def unitsZModProd {m n : ℕ} (h : Nat.Coprime m n) :
    (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

/-- Product equivalence for `Multiplicative (A × B)`. -/
def mulProdEquiv (A B : Type*) [AddMonoid A] [AddMonoid B] :
    Multiplicative (A × B) ≃* Multiplicative A × Multiplicative B where
  toFun x := (Multiplicative.ofAdd x.toAdd.1, Multiplicative.ofAdd x.toAdd.2)
  invFun p := Multiplicative.ofAdd (p.1.toAdd, p.2.toAdd)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- CRT decomposition for `Multiplicative (ZMod (m * n))`. -/
def multZModProd {m n : ℕ} (h : Nat.Coprime m n) :
    Multiplicative (ZMod (m * n)) ≃* Multiplicative (ZMod m) × Multiplicative (ZMod n) :=
  ((ZMod.chineseRemainder h).toAddEquiv.toMultiplicative).trans (mulProdEquiv (ZMod m) (ZMod n))

/-- Any finite cyclic group of cardinality `m` is `≃* Multiplicative (ZMod m)`. -/
noncomputable def mulEquivZModOfCyclic {G : Type*} [Group G] [Finite G]
    (hc : IsCyclic G) {m : ℕ} (hcard : Nat.card G = m) :
    G ≃* Multiplicative (ZMod m) := by
  subst hcard
  exact (zmodCyclicMulEquiv hc).symm

/-- `(ZMod 3)ˣ ≃* Multiplicative (ZMod 2)`. -/
def unitsThreeEquiv : (ZMod 3)ˣ ≃* Multiplicative (ZMod 2) where
  toFun x := Multiplicative.ofAdd (if (x : ZMod 3) = 1 then (0 : ZMod 2) else 1)
  invFun y := if y.toAdd = 0 then 1 else ZMod.unitOfCoprime 2 (by decide)
  left_inv x := by fin_cases x <;> decide
  right_inv y := by fin_cases y <;> decide
  map_mul' x y := by fin_cases x <;> fin_cases y <;> decide

/-- `(ZMod 4)ˣ ≃* Multiplicative (ZMod 2)`. -/
def unitsFourEquiv : (ZMod 4)ˣ ≃* Multiplicative (ZMod 2) where
  toFun x := Multiplicative.ofAdd (if (x : ZMod 4) = 1 then (0 : ZMod 2) else 1)
  invFun y := if y.toAdd = 0 then 1 else ZMod.unitOfCoprime 3 (by decide)
  left_inv x := by fin_cases x <;> decide
  right_inv y := by fin_cases y <;> decide
  map_mul' x y := by fin_cases x <;> fin_cases y <;> decide

/-- `(ZMod 8)ˣ ≃* Multiplicative (Fin 2 → ZMod 2)`. -/
def unitsEightEquiv : (ZMod 8)ˣ ≃* Multiplicative (Fin 2 → ZMod 2) where
  toFun x := Multiplicative.ofAdd (fun i =>
    if i = 0 then (if (x : ZMod 8) = 3 ∨ (x : ZMod 8) = 7 then 1 else 0)
    else (if (x : ZMod 8) = 5 ∨ (x : ZMod 8) = 7 then 1 else 0))
  invFun v :=
    (ZMod.unitOfCoprime 3 (by decide)) ^ (v.toAdd 0).val *
      (ZMod.unitOfCoprime 5 (by decide)) ^ (v.toAdd 1).val
  left_inv x := by fin_cases x <;> decide
  right_inv v := by
    have h01 : ∀ a b : ZMod 2,
        (fun i : Fin 2 =>
          if i = 0 then
            (if (((ZMod.unitOfCoprime 3 (by decide) ^ a.val *
              ZMod.unitOfCoprime 5 (by decide) ^ b.val : (ZMod 8)ˣ) : ZMod 8) = 3 ∨
              ((ZMod.unitOfCoprime 3 (by decide) ^ a.val *
              ZMod.unitOfCoprime 5 (by decide) ^ b.val : (ZMod 8)ˣ) : ZMod 8) = 7)
            then (1 : ZMod 2) else 0)
          else
            (if (((ZMod.unitOfCoprime 3 (by decide) ^ a.val *
              ZMod.unitOfCoprime 5 (by decide) ^ b.val : (ZMod 8)ˣ) : ZMod 8) = 5 ∨
              ((ZMod.unitOfCoprime 3 (by decide) ^ a.val *
              ZMod.unitOfCoprime 5 (by decide) ^ b.val : (ZMod 8)ˣ) : ZMod 8) = 7)
            then (1 : ZMod 2) else 0)) =
        (fun i : Fin 2 => if i = 0 then a else b) := by decide
    apply Multiplicative.toAdd.injective
    ext i
    have hv := congrFun (h01 (v.toAdd 0) (v.toAdd 1)) i
    fin_cases i <;> exact hv
  map_mul' x y := by
    fin_cases x <;> fin_cases y <;>
      (apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> decide)

noncomputable def units43Equiv : (ZMod 43)ˣ ≃* Multiplicative (ZMod 42) :=
  mulEquivZModOfCyclic (ZMod.isCyclic_units_prime (by decide : Nat.Prime 43))
    (by rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide)

noncomputable def units49Equiv : (ZMod 49)ˣ ≃* Multiplicative (ZMod 42) :=
  mulEquivZModOfCyclic
    (by
      simpa [show (49 : ℕ) = 7 ^ 2 by norm_num] using
        ZMod.isCyclic_units_of_prime_pow 7 (by decide) (by decide) 2)
    (by rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide)

noncomputable def units1033Equiv : (ZMod 1033)ˣ ≃* Multiplicative (ZMod 1032) :=
  mulEquivZModOfCyclic (ZMod.isCyclic_units_prime (by norm_num : Nat.Prime 1033))
    (by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime (by norm_num : Nat.Prime 1033)])

def mult42Equiv :
    Multiplicative (ZMod 42) ≃*
      Multiplicative (ZMod 2) × (Multiplicative (ZMod 3) × Multiplicative (ZMod 7)) :=
  (multZModProd (m := 2) (n := 21) (by decide)).trans
    (MulEquiv.prodCongr (MulEquiv.refl _) (multZModProd (m := 3) (n := 7) (by decide)))

/-- Collapse `Multiplicative (ZMod 2) × Multiplicative (Fin r → ZMod 2)` into `Fin (r + 1) → ZMod 2`. -/
def multZMod2ConsEquiv (r : ℕ) :
    Multiplicative (ZMod 2) × Multiplicative (Fin r → ZMod 2) ≃*
      Multiplicative (Fin (r + 1) → ZMod 2) where
  toFun p := Multiplicative.ofAdd (Fin.cons p.1.toAdd p.2.toAdd)
  invFun v := (Multiplicative.ofAdd (v.toAdd 0), Multiplicative.ofAdd (fun i => v.toAdd i.succ))
  left_inv p := by ext <;> simp [Fin.cons]
  right_inv v := by
    apply Multiplicative.toAdd.injective
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  map_mul' p q := by
    apply Multiplicative.toAdd.injective
    ext i
    refine Fin.cases ?_ ?_ i <;> simp [Fin.cons]

/-- `Multiplicative (ZMod 2) ≃* Multiplicative (Fin 1 → ZMod 2)`. -/
def multZMod2Fin1Equiv : Multiplicative (ZMod 2) ≃* Multiplicative (Fin 1 → ZMod 2) where
  toFun x := Multiplicative.ofAdd (fun _ => x.toAdd)
  invFun v := Multiplicative.ofAdd (v.toAdd 0)
  left_inv _ := rfl
  right_inv v := by apply Multiplicative.toAdd.injective; ext i; fin_cases i; rfl
  map_mul' _ _ := rfl

/-- Collapse `Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)` into `C2Pow 3`. -/
def multZMod2TripleEquiv :
    Multiplicative (ZMod 2) × (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ≃*
      Multiplicative (Fin 3 → ZMod 2) where
  toFun p := Multiplicative.ofAdd ![p.1.toAdd, p.2.1.toAdd, p.2.2.toAdd]
  invFun v := (Multiplicative.ofAdd (v.toAdd 0),
    (Multiplicative.ofAdd (v.toAdd 1), Multiplicative.ofAdd (v.toAdd 2)))
  left_inv p := by ext <;> simp
  right_inv v := by
    apply Multiplicative.toAdd.injective
    ext i; fin_cases i <;> rfl
  map_mul' p q := by
    apply Multiplicative.toAdd.injective
    ext i; fin_cases i <;> simp

/-- Collapse `Multiplicative (Fin 2 → ZMod 2) × Multiplicative (Fin 2 → ZMod 2)` into `Fin 4 → ZMod 2`. -/
def multZMod2Prod22Equiv :
    Multiplicative (Fin 2 → ZMod 2) × Multiplicative (Fin 2 → ZMod 2) ≃*
      Multiplicative (Fin 4 → ZMod 2) where
  toFun p := Multiplicative.ofAdd ![p.1.toAdd 0, p.1.toAdd 1, p.2.toAdd 0, p.2.toAdd 1]
  invFun v := (Multiplicative.ofAdd ![v.toAdd 0, v.toAdd 1],
    Multiplicative.ofAdd ![v.toAdd 2, v.toAdd 3])
  left_inv p := by
    ext i <;> fin_cases i <;> rfl
  right_inv v := by
    apply Multiplicative.toAdd.injective
    ext i; fin_cases i <;> rfl
  map_mul' p q := by
    apply Multiplicative.toAdd.injective
    ext i; fin_cases i <;> simp

abbrev C2Pow (r : ℕ) := Multiplicative (Fin r → ZMod 2)
abbrev C3C7 := Multiplicative (ZMod 3) × Multiplicative (ZMod 7)

noncomputable def tower1Equiv_344 : tower 344 1 ≃* C2Pow 3 × C3C7 := by
  have e0 : tower 344 1 ≃* (ZMod (8 * 43))ˣ := towerOneEquivUnits 344
  have e1 := e0.trans (unitsZModProd (m := 8) (n := 43) (by decide))
  have e2 := e1.trans (MulEquiv.prodCongr unitsEightEquiv (units43Equiv.trans mult42Equiv))
  have e3 : C2Pow 2 × (Multiplicative (ZMod 2) × C3C7) ≃* C2Pow 3 × C3C7 :=
    MulEquiv.prodAssoc.symm.trans
      (MulEquiv.prodCongr (MulEquiv.prodComm.trans (multZMod2ConsEquiv 2)) (MulEquiv.refl _))
  exact e2.trans e3

noncomputable def tower1Equiv_392 : tower 392 1 ≃* C2Pow 3 × C3C7 := by
  have e0 : tower 392 1 ≃* (ZMod (8 * 49))ˣ := towerOneEquivUnits 392
  have e1 := e0.trans (unitsZModProd (m := 8) (n := 49) (by decide))
  have e2 := e1.trans (MulEquiv.prodCongr unitsEightEquiv (units49Equiv.trans mult42Equiv))
  have e3 : C2Pow 2 × (Multiplicative (ZMod 2) × C3C7) ≃* C2Pow 3 × C3C7 :=
    MulEquiv.prodAssoc.symm.trans
      (MulEquiv.prodCongr (MulEquiv.prodComm.trans (multZMod2ConsEquiv 2)) (MulEquiv.refl _))
  exact e2.trans e3

noncomputable def tower1Equiv_516 : tower 516 1 ≃* C2Pow 3 × C3C7 := by
  have e0 : tower 516 1 ≃* (ZMod (4 * (3 * 43)))ˣ := towerOneEquivUnits 516
  have e1 := e0.trans (unitsZModProd (m := 4) (n := 3 * 43) (by decide))
  have e2 := e1.trans (MulEquiv.prodCongr unitsFourEquiv
    ((unitsZModProd (m := 3) (n := 43) (by decide)).trans
      (MulEquiv.prodCongr unitsThreeEquiv (units43Equiv.trans mult42Equiv))))
  have e3 : Multiplicative (ZMod 2) × (Multiplicative (ZMod 2) × (Multiplicative (ZMod 2) × C3C7)) ≃*
      C2Pow 3 × C3C7 :=
    (MulEquiv.prodCongr (MulEquiv.refl _) MulEquiv.prodAssoc.symm).trans
      (MulEquiv.prodAssoc.symm.trans
        (MulEquiv.prodCongr multZMod2TripleEquiv (MulEquiv.refl _)))
  exact e2.trans e3

noncomputable def tower1Equiv_588 : tower 588 1 ≃* C2Pow 3 × C3C7 := by
  have e0 : tower 588 1 ≃* (ZMod (4 * (3 * 49)))ˣ := towerOneEquivUnits 588
  have e1 := e0.trans (unitsZModProd (m := 4) (n := 3 * 49) (by decide))
  have e2 := e1.trans (MulEquiv.prodCongr unitsFourEquiv
    ((unitsZModProd (m := 3) (n := 49) (by decide)).trans
      (MulEquiv.prodCongr unitsThreeEquiv (units49Equiv.trans mult42Equiv))))
  have e3 : Multiplicative (ZMod 2) × (Multiplicative (ZMod 2) × (Multiplicative (ZMod 2) × C3C7)) ≃*
      C2Pow 3 × C3C7 :=
    (MulEquiv.prodCongr (MulEquiv.refl _) MulEquiv.prodAssoc.symm).trans
      (MulEquiv.prodAssoc.symm.trans
        (MulEquiv.prodCongr multZMod2TripleEquiv (MulEquiv.refl _)))
  exact e2.trans e3

noncomputable def tower1Equiv_1032 : tower 1032 1 ≃* C2Pow 4 × C3C7 := by
  have e0 : tower 1032 1 ≃* (ZMod (8 * (3 * 43)))ˣ := towerOneEquivUnits 1032
  have e1 := e0.trans (unitsZModProd (m := 8) (n := 3 * 43) (by decide))
  have e2 := e1.trans (MulEquiv.prodCongr unitsEightEquiv
    ((unitsZModProd (m := 3) (n := 43) (by decide)).trans
      (MulEquiv.prodCongr unitsThreeEquiv (units43Equiv.trans mult42Equiv))))
  have e3 : C2Pow 2 × (Multiplicative (ZMod 2) × (Multiplicative (ZMod 2) × C3C7)) ≃*
      C2Pow 4 × C3C7 :=
    (MulEquiv.prodCongr (MulEquiv.refl _) MulEquiv.prodAssoc.symm).trans
      (MulEquiv.prodAssoc.symm.trans
        (MulEquiv.prodCongr
          ((MulEquiv.prodCongr (MulEquiv.refl _)
            ((MulEquiv.prodCongr (MulEquiv.refl _) multZMod2Fin1Equiv).trans (multZMod2ConsEquiv 1))).trans
            multZMod2Prod22Equiv)
          (MulEquiv.refl _)))
  exact e2.trans e3

noncomputable def tower1Equiv_1176 : tower 1176 1 ≃* C2Pow 4 × C3C7 := by
  have e0 : tower 1176 1 ≃* (ZMod (8 * (3 * 49)))ˣ := towerOneEquivUnits 1176
  have e1 := e0.trans (unitsZModProd (m := 8) (n := 3 * 49) (by decide))
  have e2 := e1.trans (MulEquiv.prodCongr unitsEightEquiv
    ((unitsZModProd (m := 3) (n := 49) (by decide)).trans
      (MulEquiv.prodCongr unitsThreeEquiv (units49Equiv.trans mult42Equiv))))
  have e3 : C2Pow 2 × (Multiplicative (ZMod 2) × (Multiplicative (ZMod 2) × C3C7)) ≃*
      C2Pow 4 × C3C7 :=
    (MulEquiv.prodCongr (MulEquiv.refl _) MulEquiv.prodAssoc.symm).trans
      (MulEquiv.prodAssoc.symm.trans
        (MulEquiv.prodCongr
          ((MulEquiv.prodCongr (MulEquiv.refl _)
            ((MulEquiv.prodCongr (MulEquiv.refl _) multZMod2Fin1Equiv).trans (multZMod2ConsEquiv 1))).trans
            multZMod2Prod22Equiv)
          (MulEquiv.refl _)))
  exact e2.trans e3

noncomputable def tower1Equiv_1033 : tower 1033 1 ≃* tower 1032 0 :=
  (towerOneEquivUnits 1033).trans units1033Equiv

noncomputable def tower1Equiv_2066 : tower 2066 1 ≃* tower 1032 0 := by
  have e0 : tower 2066 1 ≃* (ZMod (2 * 1033))ˣ := towerOneEquivUnits 2066
  have e1 := e0.trans (unitsZModProd (m := 2) (n := 1033) (by decide))
  have e2 : (ZMod 2)ˣ × (ZMod 1033)ˣ ≃* (ZMod 1033)ˣ :=
    { toFun := fun p => p.2
      invFun := fun y => (1, y)
      left_inv := fun ⟨a, b⟩ => by fin_cases a; rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  exact (e1.trans e2).trans units1033Equiv

/-- Coprime finite direct product splits `MulAut`. -/
noncomputable def mulAutProdOfCoprime {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card B)) :
    MulAut (A × B) ≃* MulAut A × MulAut B := by
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  have h1 : ∀ (φ : MulAut (A × B)) (a : A), (φ (a, 1)).2 = 1 := by
    intro φ a
    have hpowA : a ^ Nat.card A = 1 := by rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
    have hpow : (φ (a, 1)).2 ^ Nat.card A = 1 := by
      calc (φ (a, 1)).2 ^ Nat.card A = (φ ((a, 1) ^ Nat.card A)).2 := by rw [map_pow]; rfl
      _ = (φ (a ^ Nat.card A, 1 ^ Nat.card A)).2 := rfl
      _ = (φ (1, 1)).2 := by rw [hpowA, one_pow]
      _ = 1 := by change (φ 1).2 = 1; rw [map_one]; rfl
    have hd1 : orderOf (φ (a, 1)).2 ∣ Nat.card A := orderOf_dvd_of_pow_eq_one hpow
    have hd2 : orderOf (φ (a, 1)).2 ∣ Nat.card B := by rw [Nat.card_eq_fintype_card]; exact orderOf_dvd_card
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2))
  have h2 : ∀ (φ : MulAut (A × B)) (b : B), (φ (1, b)).1 = 1 := by
    intro φ b
    have hpowB : b ^ Nat.card B = 1 := by rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
    have hpow : (φ (1, b)).1 ^ Nat.card B = 1 := by
      calc (φ (1, b)).1 ^ Nat.card B = (φ ((1, b) ^ Nat.card B)).1 := by rw [map_pow]; rfl
      _ = (φ (1 ^ Nat.card B, b ^ Nat.card B)).1 := rfl
      _ = (φ (1, 1)).1 := by rw [hpowB, one_pow]
      _ = 1 := by change (φ 1).1 = 1; rw [map_one]; rfl
    have hd1 : orderOf (φ (1, b)).1 ∣ Nat.card A := by rw [Nat.card_eq_fintype_card]; exact orderOf_dvd_card
    have hd2 : orderOf (φ (1, b)).1 ∣ Nat.card B := orderOf_dvd_of_pow_eq_one hpow
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2))
  refine
    { toFun := fun φ =>
        ( { toFun := fun a => (φ (a, 1)).1
            invFun := fun a => (φ.symm (a, 1)).1
            left_inv := fun a => by
              have hs := congrArg Prod.fst (φ.symm_apply_apply (a, 1))
              have heq : φ (a, 1) = ((φ (a, 1)).1, 1) := Prod.ext rfl (h1 φ a)
              rw [heq] at hs; exact hs
            right_inv := fun a => by
              have hs := congrArg Prod.fst (φ.apply_symm_apply (a, 1))
              have heq : φ.symm (a, 1) = ((φ.symm (a, 1)).1, 1) := Prod.ext rfl (h1 φ.symm a)
              rw [heq] at hs; exact hs
            map_mul' := fun x y => by
              have : ((x * y : A), (1 : B)) = (x, 1) * (y, 1) := by ext <;> simp
              rw [this, map_mul]; rfl },
          { toFun := fun b => (φ (1, b)).2
            invFun := fun b => (φ.symm (1, b)).2
            left_inv := fun b => by
              have hs := congrArg Prod.snd (φ.symm_apply_apply (1, b))
              have heq : φ (1, b) = (1, (φ (1, b)).2) := Prod.ext (h2 φ b) rfl
              rw [heq] at hs; exact hs
            right_inv := fun b => by
              have hs := congrArg Prod.snd (φ.apply_symm_apply (1, b))
              have heq : φ.symm (1, b) = (1, (φ.symm (1, b)).2) := Prod.ext (h2 φ.symm b) rfl
              rw [heq] at hs; exact hs
            map_mul' := fun x y => by
              have : ((1 : A), x * y) = (1, x) * (1, y) := by ext <;> simp
              rw [this, map_mul]; rfl } )
      invFun := fun p =>
        { toFun := fun x => (p.1 x.1, p.2 x.2)
          invFun := fun x => (p.1.symm x.1, p.2.symm x.2)
          left_inv := fun x => Prod.ext (p.1.symm_apply_apply x.1) (p.2.symm_apply_apply x.2)
          right_inv := fun x => Prod.ext (p.1.apply_symm_apply x.1) (p.2.apply_symm_apply x.2)
          map_mul' := fun x y => Prod.ext (map_mul p.1 x.1 y.1) (map_mul p.2 x.2 y.2) }
      left_inv := fun φ => by
        ext ⟨a, b⟩
        · dsimp only [MulEquiv.coe_mk, Equiv.coe_fn_mk]
          have hm : (a, b) = (a, 1) * (1, b) := by ext <;> simp
          rw [hm, map_mul, Prod.fst_mul, h2 φ b, mul_one]
        · dsimp only [MulEquiv.coe_mk, Equiv.coe_fn_mk]
          have hm : (a, b) = (a, 1) * (1, b) := by ext <;> simp
          rw [hm, map_mul, Prod.snd_mul, h1 φ a, one_mul]
      right_inv := fun ⟨α, β⟩ => by ext x <;> rfl
      map_mul' := fun φ ψ => by
        ext x
        · dsimp
          have heq : ψ (x, 1) = ((ψ (x, 1)).1, 1) := Prod.ext rfl (h1 ψ x)
          exact congrArg Prod.fst (congrArg φ heq)
        · dsimp
          have heq : ψ (1, x) = (1, (ψ (1, x)).2) := Prod.ext (h2 ψ x) rfl
          exact congrArg Prod.snd (congrArg φ heq) }

/-- `MulAut (C2Pow r) ≃* GL (Fin r) (ZMod 2)`. -/
def mulAutC2PowEquivGL (r : ℕ) :
    MulAut (C2Pow r) ≃* Matrix.GeneralLinearGroup (Fin r) (ZMod 2) := by
  have e1 : MulAut (C2Pow r) ≃* Multiplicative (AddAut (Fin r → ZMod 2)) :=
    MulAutMultiplicative (Fin r → ZMod 2)
  have e2 : Multiplicative (AddAut (Fin r → ZMod 2)) ≃*
      ((Fin r → ZMod 2) ≃ₗ[ZMod 2] (Fin r → ZMod 2)) :=
    { toFun := fun φ =>
        { toAddEquiv := φ.toAdd
          map_smul' := fun c v => by
            fin_cases c
            · change (Multiplicative.toAdd φ) ((0 : ZMod 2) • v) = (0 : ZMod 2) • (Multiplicative.toAdd φ) v
              simp
            · change (Multiplicative.toAdd φ) ((1 : ZMod 2) • v) = (1 : ZMod 2) • (Multiplicative.toAdd φ) v
              simp }
      invFun := fun L => Multiplicative.ofAdd L.toAddEquiv
      left_inv := fun _ => rfl
      right_inv := fun _ => by ext; rfl
      map_mul' := fun _ _ => by ext; rfl }
  have e3 : ((Fin r → ZMod 2) ≃ₗ[ZMod 2] (Fin r → ZMod 2)) ≃*
      Matrix.GeneralLinearGroup (Fin r) (ZMod 2) :=
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Fin r → ZMod 2)).symm).trans
      (Units.mapEquiv (Matrix.toLinAlgEquiv' (n := Fin r) (R := ZMod 2)).toMulEquiv).symm
  exact (e1.trans e2).trans e3

/-- Stage 2 abelian factor: `A2 := C2Pow 2 × Multiplicative (ZMod 3)`, order 12. -/
abbrev A2 := C2Pow 2 × Multiplicative (ZMod 3)

/-- `MulAut C3C7 ≃* A2`. -/
noncomputable def mulAutC3C7Equiv : MulAut C3C7 ≃* A2 := by
  have hcop : Nat.Coprime (Nat.card (Multiplicative (ZMod 3))) (Nat.card (Multiplicative (ZMod 7))) := by
    simp [Nat.card_eq_fintype_card]; decide
  have e1 := mulAutProdOfCoprime hcop
  have e3 : MulAut (Multiplicative (ZMod 3)) ≃* Multiplicative (ZMod 2) :=
    ((MulAutMultiplicative (ZMod 3)).trans (ZMod.AddAutEquivUnits 3).toMultiplicative).trans
      unitsThreeEquiv
  have e7 : MulAut (Multiplicative (ZMod 7)) ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod 3) := by
    have ha := (MulAutMultiplicative (ZMod 7)).trans (ZMod.AddAutEquivUnits 7).toMultiplicative
    have hc := mulEquivZModOfCyclic (ZMod.isCyclic_units_prime (by decide : Nat.Prime 7))
      (by rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient])
    exact (ha.trans hc).trans (multZModProd (m := 2) (n := 3) (by decide))
  have e2 := e1.trans (MulEquiv.prodCongr e3 e7)
  have e4 : Multiplicative (ZMod 2) × (Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) ≃* A2 :=
    MulEquiv.prodAssoc.symm.trans
      (MulEquiv.prodCongr
        ((MulEquiv.prodCongr (MulEquiv.refl _) multZMod2Fin1Equiv).trans (multZMod2ConsEquiv 1))
        (MulEquiv.refl _))
  exact e2.trans e4

/-- Stage 2 equivalence: `MulAut (C2Pow r × C3C7) ≃* A2 × GL (Fin r) (ZMod 2)`. -/
noncomputable def mulAutStage1Equiv (r : ℕ) :
    MulAut (C2Pow r × C3C7) ≃* A2 × Matrix.GeneralLinearGroup (Fin r) (ZMod 2) := by
  have hcop : Nat.Coprime (Nat.card (C2Pow r)) (Nat.card C3C7) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_multiplicative,
      Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_fin]
    exact Nat.Coprime.pow_left r (by decide : Nat.Coprime 2 (3 * 7))
  exact ((mulAutProdOfCoprime hcop).trans
    (MulEquiv.prodCongr (mulAutC2PowEquivGL r) mulAutC3C7Equiv)).trans MulEquiv.prodComm

end Oeisa364917M1


namespace Oeisa364917M2

/-- Order-7 generator product splitting (`Stage 2 → 3`). -/
noncomputable def mulAutProdOfOrder7Top
    {A P : Type*} [Group A] [Group P] [Finite A]
    (hA : Nat.Coprime (Nat.card A) 7)
    (hP_gen : Subgroup.closure {p : P | orderOf p = 7} = ⊤)
    (hP_center : Subgroup.center P = ⊥) :
    MulAut (A × P) ≃* MulAut A × MulAut P := by
  letI := Fintype.ofFinite A
  have hord7 : ∀ x : A × P, orderOf x = 7 → x.1 = 1 := by
    intro x hx
    have hpow : x ^ 7 = 1 := hx ▸ pow_orderOf_eq_one x
    have ha7 : x.1 ^ 7 = 1 := congrArg Prod.fst hpow
    have hd1 : orderOf x.1 ∣ 7 := orderOf_dvd_of_pow_eq_one ha7
    have hd2 : orderOf x.1 ∣ Nat.card A := by rw [Nat.card_eq_fintype_card]; exact orderOf_dvd_card
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hA.gcd_eq_one ▸ Nat.dvd_gcd hd2 hd1))
  let K : Subgroup (A × P) := Subgroup.closure {x : A × P | orderOf x = 7}
  have hK_eq : K = (MonoidHom.fst A P).ker := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro x hx
      exact hord7 x hx
    · intro x hx
      rcases x with ⟨a, p⟩
      change a = 1 at hx
      subst hx
      have hp : p ∈ Subgroup.closure {q : P | orderOf q = 7} := hP_gen ▸ Subgroup.mem_top p
      have him : (1, p) ∈ Subgroup.map (MonoidHom.inr A P) (Subgroup.closure {q : P | orderOf q = 7}) :=
        ⟨p, hp, rfl⟩
      rw [MonoidHom.map_closure] at him
      refine Subgroup.closure_mono ?_ him
      rintro _ ⟨q, hq, rfl⟩
      exact (orderOf_injective (MonoidHom.inr A P) (fun _ _ h => congrArg Prod.snd h) q).trans hq
  have hK_char : ∀ (φ : MulAut (A × P)) (p : P), (φ (1, p)).1 = 1 := by
    intro φ p
    have hpK : ((1 : A), p) ∈ K := by rw [hK_eq]; rfl
    have hgen : φ.toMonoidHom '' {x : A × P | orderOf x = 7} ⊆ {x : A × P | orderOf x = 7} := by
      rintro _ ⟨x, hx, rfl⟩
      simpa [MulEquiv.orderOf_eq] using hx
    have hmem : φ (1, p) ∈ K := by
      have h1 : φ.toMonoidHom (1, p) ∈ Subgroup.map φ.toMonoidHom K := ⟨(1, p), hpK, rfl⟩
      dsimp only [K] at h1 ⊢
      rw [MonoidHom.map_closure] at h1
      exact Subgroup.closure_mono hgen h1
    rw [hK_eq] at hmem
    exact hmem
  have hA_char : ∀ (φ : MulAut (A × P)) (a : A), (φ (a, 1)).2 = 1 := by
    intro φ a
    have hmem : (φ (a, 1)).2 ∈ Subgroup.center P := by
      rw [Subgroup.mem_center_iff]
      intro q
      obtain ⟨p, hp⟩ : ∃ p : P, (φ (1, p)).2 = q := by
        refine ⟨(φ.symm (1, q)).2, ?_⟩
        have hsym : φ.symm (1, q) = (1, (φ.symm (1, q)).2) := Prod.ext (hK_char φ.symm q) rfl
        have h2 : φ (1, (φ.symm (1, q)).2) = (1, q) := by
          calc φ (1, (φ.symm (1, q)).2) = φ (φ.symm (1, q)) := by rw [← hsym]
          _ = (1, q) := φ.apply_symm_apply (1, q)
        exact congrArg Prod.snd h2
      have hcomm : (a, 1) * (1, p) = (1, p) * (a, 1) := by ext <;> simp
      have hcomm' := congrArg φ hcomm
      rw [map_mul, map_mul] at hcomm'
      have hsnd := congrArg Prod.snd hcomm'
      simpa [hp] using hsnd.symm
    rw [hP_center] at hmem
    exact hmem
  refine
    { toFun := fun φ =>
        ( { toFun := fun a => (φ (a, 1)).1
            invFun := fun a => (φ.symm (a, 1)).1
            left_inv := fun a => by
              have hs := congrArg Prod.fst (φ.symm_apply_apply (a, 1))
              have heq : φ (a, 1) = ((φ (a, 1)).1, 1) := Prod.ext rfl (hA_char φ a)
              rw [heq] at hs; exact hs
            right_inv := fun a => by
              have hs := congrArg Prod.fst (φ.apply_symm_apply (a, 1))
              have heq : φ.symm (a, 1) = ((φ.symm (a, 1)).1, 1) := Prod.ext rfl (hA_char φ.symm a)
              rw [heq] at hs; exact hs
            map_mul' := fun x y => by
              have : (x * y, (1 : P)) = (x, 1) * (y, 1) := by ext <;> simp
              rw [this, map_mul]; rfl },
          { toFun := fun p => (φ (1, p)).2
            invFun := fun p => (φ.symm (1, p)).2
            left_inv := fun p => by
              have hs := congrArg Prod.snd (φ.symm_apply_apply (1, p))
              have heq : φ (1, p) = (1, (φ (1, p)).2) := Prod.ext (hK_char φ p) rfl
              rw [heq] at hs; exact hs
            right_inv := fun p => by
              have hs := congrArg Prod.snd (φ.apply_symm_apply (1, p))
              have heq : φ.symm (1, p) = (1, (φ.symm (1, p)).2) := Prod.ext (hK_char φ.symm p) rfl
              rw [heq] at hs; exact hs
            map_mul' := fun x y => by
              have : ((1 : A), x * y) = (1, x) * (1, y) := by ext <;> simp
              rw [this, map_mul]; rfl } )
      invFun := fun p =>
        { toFun := fun x => (p.1 x.1, p.2 x.2)
          invFun := fun x => (p.1.symm x.1, p.2.symm x.2)
          left_inv := fun x => Prod.ext (p.1.symm_apply_apply x.1) (p.2.symm_apply_apply x.2)
          right_inv := fun x => Prod.ext (p.1.apply_symm_apply x.1) (p.2.apply_symm_apply x.2)
          map_mul' := fun x y => Prod.ext (map_mul p.1 x.1 y.1) (map_mul p.2 x.2 y.2) }
      left_inv := fun φ => by
        ext ⟨a, p⟩
        · dsimp only [MulEquiv.coe_mk, Equiv.coe_fn_mk]
          have hm : (a, p) = (a, 1) * (1, p) := by ext <;> simp
          rw [hm, map_mul, Prod.fst_mul, hK_char φ p, mul_one]
        · dsimp only [MulEquiv.coe_mk, Equiv.coe_fn_mk]
          have hm : (a, p) = (a, 1) * (1, p) := by ext <;> simp
          rw [hm, map_mul, Prod.snd_mul, hA_char φ a, one_mul]
      right_inv := fun ⟨α, β⟩ => by ext x <;> rfl
      map_mul' := fun φ ψ => by
        ext x
        · dsimp
          have heq : ψ (x, 1) = ((ψ (x, 1)).1, 1) := Prod.ext rfl (hA_char ψ x)
          exact congrArg Prod.fst (congrArg φ heq)
        · dsimp
          have heq : ψ (1, x) = (1, (ψ (1, x)).2) := Prod.ext (hK_char ψ x) rfl
          exact congrArg Prod.snd (congrArg φ heq) }

/-- 2-torsion subgroup of the center of `A`. -/
def centerTwo (A : Type*) [Group A] : Subgroup A where
  carrier := {z : A | z ∈ Subgroup.center A ∧ z ^ 2 = 1}
  mul_mem' := by
    rintro x y ⟨hx, hx2⟩ ⟨hy, hy2⟩
    refine ⟨Subgroup.mul_mem _ hx hy, ?_⟩
    have hc : x * y = y * x := (Subgroup.mem_center_iff.mp hx y).symm
    calc (x * y) ^ 2 = x * y * (x * y) := sq (x * y)
      _ = x * (y * x) * y := by group
      _ = x * (x * y) * y := by rw [hc]
      _ = x ^ 2 * y ^ 2 := by rw [sq, sq]; group
      _ = 1 := by rw [hx2, hy2, mul_one]
  one_mem' := ⟨Subgroup.one_mem _, one_pow 2⟩
  inv_mem' := by
    rintro x ⟨hx, hx2⟩
    refine ⟨Subgroup.inv_mem _ hx, ?_⟩
    rw [inv_pow, hx2, inv_one]

/-- Natural action of `MulAut A` on `centerTwo A`. -/
def centerTwoAct (A : Type*) [Group A] : MulAut A →* MulAut (centerTwo A) where
  toFun φ :=
    { toFun := fun z => ⟨φ z.1, by
        rcases z.2 with ⟨hz, hz2⟩
        refine ⟨?_, ?_⟩
        · rw [Subgroup.mem_center_iff]
          intro a
          have hc := congrArg φ (Subgroup.mem_center_iff.mp hz (φ.symm a))
          simpa [map_mul] using hc
        · rw [← map_pow, hz2, map_one]⟩
      invFun := fun z => ⟨φ.symm z.1, by
        rcases z.2 with ⟨hz, hz2⟩
        refine ⟨?_, ?_⟩
        · rw [Subgroup.mem_center_iff]
          intro a
          have hc := congrArg φ.symm (Subgroup.mem_center_iff.mp hz (φ a))
          simpa [map_mul] using hc
        · rw [← map_pow, hz2, map_one]⟩
      left_inv := fun z => Subtype.ext (φ.symm_apply_apply z.1)
      right_inv := fun z => Subtype.ext (φ.apply_symm_apply z.1)
      map_mul' := fun x y => Subtype.ext (map_mul φ x.1 y.1) }
  map_one' := by ext z; rfl
  map_mul' _ _ := by ext z; rfl

/-- Stage ≥ 3 splitting theorem for `A × MulAut G` when `[MulAut G : Inn G] = 2`. -/
noncomputable def mulAutProdIndexTwo
    {A G : Type*} [Group A] [Group G] [Finite A] [Finite G]
    (hA : Nat.Coprime (Nat.card A) 7)
    (hG_gen : Subgroup.closure {g : G | orderOf g = 7} = ⊤)
    (hG_center : Subgroup.center G = ⊥)
    (hIdx : (MulAut.conj : G →* MulAut G).range.index = 2) :
    MulAut (A × MulAut G) ≃* (centerTwo A ⋊[centerTwoAct A] MulAut A) × MulAut G := by
  letI := Fintype.ofFinite A
  letI : Finite (MulAut G) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  letI := Fintype.ofFinite (MulAut G)
  let S : Subgroup (MulAut G) := (MulAut.conj : G →* MulAut G).range
  letI := Classical.decPred (· ∈ S)
  letI := Fintype.ofFinite (MulAut G ⧸ S)
  have hS_norm : S.Normal := Subgroup.normal_of_index_eq_two hIdx
  have hconj_iff : ∀ u p : MulAut G, u * p * u⁻¹ ∈ S ↔ p ∈ S := fun u p =>
    ⟨fun h => by simpa [mul_assoc] using hS_norm.conj_mem _ h u⁻¹, fun h => hS_norm.conj_mem _ h u⟩
  have hconj_inj : Function.Injective (MulAut.conj : G →* MulAut G) := by
    intro x y hxy
    have h1 : x * y⁻¹ ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro z
      have h0 : MulAut.conj (x * y⁻¹) = 1 := by
        rw [map_mul, map_inv, hxy, mul_inv_cancel]
      have hz0 : x * y⁻¹ * z * (x * y⁻¹)⁻¹ = z := by
        have h1 := congrArg (fun f : MulAut G => f z) h0
        simpa [MulAut.conj_apply, mul_assoc] using h1
      rw [mul_inv_eq_iff_eq_mul] at hz0
      exact hz0.symm
    rw [hG_center] at h1
    exact eq_of_mul_inv_eq_one h1
  let eGS : G ≃* S := MulEquiv.ofBijective
    ((MulAut.conj : G →* MulAut G).codRestrict S (fun g => ⟨g, rfl⟩))
    ⟨fun _ _ h => hconj_inj (congrArg Subtype.val h), fun ⟨_, g, rfl⟩ => ⟨g, rfl⟩⟩
  have hS_sq : ∀ p : MulAut G, p ^ 2 ∈ S := by
    intro p
    rw [← QuotientGroup.eq_one_iff]
    have hcard : Fintype.card (MulAut G ⧸ S) = 2 := by
      rw [← Nat.card_eq_fintype_card]; exact hIdx
    have hp := pow_card_eq_one (x := (p : MulAut G ⧸ S))
    rw [hcard] at hp
    simpa [← map_pow] using hp
  have hS_gen : Subgroup.closure {p : MulAut G | orderOf p = 7} = S := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro p hp
      have hp7 : p ^ 7 = 1 := hp ▸ pow_orderOf_eq_one p
      have hq7 : (p : MulAut G ⧸ S) ^ 7 = 1 := by
        change QuotientGroup.mk' S p ^ 7 = 1
        rw [← map_pow, hp7, map_one]
      have hq2 : (p : MulAut G ⧸ S) ^ 2 = 1 := by
        change QuotientGroup.mk' S p ^ 2 = 1
        rw [← map_pow]
        change QuotientGroup.mk (p ^ 2) = 1
        rw [QuotientGroup.eq_one_iff]
        exact hS_sq p
      have hq1 : (p : MulAut G ⧸ S) = 1 := by
        have : (p : MulAut G ⧸ S) = (p : MulAut G ⧸ S) ^ 7 * ((p : MulAut G ⧸ S) ^ 2)⁻¹ ^ 3 := by
          group
        rw [hq7, hq2, inv_one, one_pow, mul_one] at this
        exact this
      exact (QuotientGroup.eq_one_iff p).mp hq1
    · rintro _ ⟨g, rfl⟩
      have hg : g ∈ Subgroup.closure {x : G | orderOf x = 7} := hG_gen ▸ Subgroup.mem_top g
      have him : MulAut.conj g ∈ Subgroup.map (MulAut.conj : G →* MulAut G)
          (Subgroup.closure {x : G | orderOf x = 7}) := ⟨g, hg, rfl⟩
      rw [MonoidHom.map_closure] at him
      refine Subgroup.closure_mono ?_ him
      rintro _ ⟨x, hx, rfl⟩
      change orderOf (MulAut.conj x) = 7
      have ho : orderOf (MulAut.conj x) = orderOf (eGS x) := by
        change orderOf (S.subtype (eGS x)) = orderOf (eGS x)
        exact orderOf_injective S.subtype Subtype.val_injective (eGS x)
      rw [ho, eGS.orderOf_eq]
      exact hx
  have hS_cent : Subgroup.centralizer (S : Set (MulAut G)) = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    rw [Subgroup.mem_centralizer_iff] at hq
    ext g
    have hcg := hq (MulAut.conj g) ⟨g, rfl⟩
    have hconj : MulAut.conj (q g) = MulAut.conj g := by
      have hmul : MulAut.conj (q g) = q * MulAut.conj g * q⁻¹ := by
        ext x; simp [MulAut.conj_apply]
      rw [hmul, ← hcg, mul_inv_cancel_right]
    exact hconj_inj hconj
  -- Now study Θ : MulAut (A × MulAut G)
  let P := MulAut G
  have hord7 : ∀ x : A × P, orderOf x = 7 → x.1 = 1 ∧ x.2 ∈ S := by
    intro x hx
    have hpow : x ^ 7 = 1 := hx ▸ pow_orderOf_eq_one x
    have ha7 : x.1 ^ 7 = 1 := congrArg Prod.fst hpow
    have hd1 : orderOf x.1 ∣ 7 := orderOf_dvd_of_pow_eq_one ha7
    have hd2 : orderOf x.1 ∣ Nat.card A := by rw [Nat.card_eq_fintype_card]; exact orderOf_dvd_card
    have ha1 : x.1 = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hA.gcd_eq_one ▸ Nat.dvd_gcd hd2 hd1))
    have hp7 : orderOf x.2 = 7 := by
      have hxp : ((1 : A), x.2) = x := Prod.ext ha1.symm rfl
      have hx' : orderOf ((1 : A), x.2) = 7 := by rw [hxp]; exact hx
      exact (orderOf_injective (MonoidHom.inr A P) (fun _ _ h => congrArg Prod.snd h) x.2).symm.trans hx'
    refine ⟨ha1, ?_⟩
    rw [← hS_gen]
    exact Subgroup.subset_closure hp7
  let K : Subgroup (A × P) := Subgroup.closure {x : A × P | orderOf x = 7}
  have hK_eq : K = S.comap (MonoidHom.snd A P) ⊓ (MonoidHom.fst A P).ker := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro x hx
      exact ⟨(hord7 x hx).2, (hord7 x hx).1⟩
    · rintro ⟨a, p⟩ ⟨hpS, ha1⟩
      change a = 1 at ha1
      subst ha1
      have hp : p ∈ Subgroup.closure {q : P | orderOf q = 7} := hS_gen ▸ hpS
      have him : (1, p) ∈ Subgroup.map (MonoidHom.inr A P)
          (Subgroup.closure {q : P | orderOf q = 7}) := ⟨p, hp, rfl⟩
      rw [MonoidHom.map_closure] at him
      refine Subgroup.closure_mono ?_ him
      rintro _ ⟨q, hq, rfl⟩
      exact (orderOf_injective (MonoidHom.inr A P) (fun _ _ h => congrArg Prod.snd h) q).trans hq
  have hK_pres : ∀ (Θ : MulAut (A × P)) (s : S),
      (Θ (1, s.1)).1 = 1 ∧ (Θ (1, s.1)).2 ∈ S := by
    intro Θ s
    have hsK : ((1 : A), s.1) ∈ K := by rw [hK_eq]; exact ⟨s.2, rfl⟩
    have hgen : Θ.toMonoidHom '' {x : A × P | orderOf x = 7} ⊆ {x : A × P | orderOf x = 7} := by
      rintro _ ⟨x, hx, rfl⟩
      simpa [MulEquiv.orderOf_eq] using hx
    have hmem : Θ (1, s.1) ∈ K := by
      have h1 : Θ.toMonoidHom (1, s.1) ∈ Subgroup.map Θ.toMonoidHom K := ⟨(1, s.1), hsK, rfl⟩
      dsimp only [K] at h1 ⊢
      rw [MonoidHom.map_closure] at h1
      exact Subgroup.closure_mono hgen h1
    rw [hK_eq] at hmem
    exact ⟨hmem.2, hmem.1⟩
  have hA_pres : ∀ (Θ : MulAut (A × P)) (a : A), (Θ (a, 1)).2 = 1 := by
    intro Θ a
    have hmem : (Θ (a, 1)).2 ∈ Subgroup.centralizer (S : Set P) := by
      rw [Subgroup.mem_centralizer_iff]
      intro s hs
      have hinv : ∃ s0 : S, (Θ (1, s0.1)).2 = s := by
        have h1 := hK_pres Θ.symm ⟨s, hs⟩
        refine ⟨⟨(Θ.symm (1, s)).2, h1.2⟩, ?_⟩
        have heq : Θ.symm (1, s) = (1, (Θ.symm (1, s)).2) := Prod.ext h1.1 rfl
        have h2 : Θ (1, (Θ.symm (1, s)).2) = (1, s) := by
          calc Θ (1, (Θ.symm (1, s)).2) = Θ (Θ.symm (1, s)) := by rw [← heq]
          _ = (1, s) := Θ.apply_symm_apply (1, s)
        exact congrArg Prod.snd h2
      rcases hinv with ⟨s0, rfl⟩
      have hcomm : (a, 1) * (1, s0.1) = (1, s0.1) * (a, 1) := by ext <;> simp
      have hc' := congrArg (fun z => (Θ z).2) hcomm
      simp only [map_mul, Prod.snd_mul] at hc'
      exact hc'.symm
    rw [hS_cent] at hmem
    exact hmem
  have hP_center : ∀ (Θ : MulAut (A × P)) (p : P), (Θ (1, p)).1 ∈ Subgroup.center A := by
    intro Θ p
    rw [Subgroup.mem_center_iff]
    intro a
    obtain ⟨a0, ha0⟩ : ∃ a0 : A, (Θ (a0, 1)).1 = a := by
      refine ⟨(Θ.symm (a, 1)).1, ?_⟩
      have heq : Θ.symm (a, 1) = ((Θ.symm (a, 1)).1, 1) := Prod.ext rfl (hA_pres Θ.symm a)
      have h2 : Θ ((Θ.symm (a, 1)).1, 1) = (a, 1) := by
        calc Θ ((Θ.symm (a, 1)).1, 1) = Θ (Θ.symm (a, 1)) := by rw [← heq]
        _ = (a, 1) := Θ.apply_symm_apply (a, 1)
      exact congrArg Prod.fst h2
    have hcomm : (a0, 1) * (1, p) = (1, p) * (a0, 1) := by ext <;> simp
    have hc' := congrArg (fun z => (Θ z).1) hcomm
    simp only [map_mul, Prod.fst_mul, ha0] at hc'
    exact hc'
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    have h1 : S.index = 1 := Subgroup.index_eq_one.mpr htop
    dsimp only [S] at h1
    rw [hIdx] at h1
    contradiction
  have hex_t0 : ∃ t0 : P, t0 ∉ S := by
    by_contra hall
    push Not at hall
    exact hS_ne_top (eq_top_iff.mpr fun p _ => hall p)
  let t0 : P := Classical.choose hex_t0
  have ht0 : t0 ∉ S := Classical.choose_spec hex_t0
  have ht0_coset : ∀ p : P, p ∉ S → ∃ s : S, p = t0 * s.1 := by
    intro p hp
    have hq : QuotientGroup.mk p = (QuotientGroup.mk t0 : P ⧸ S) := by
      have hne1 : (QuotientGroup.mk p : P ⧸ S) ≠ 1 := by rwa [ne_eq, QuotientGroup.eq_one_iff]
      have hne2 : (QuotientGroup.mk t0 : P ⧸ S) ≠ 1 := by rwa [ne_eq, QuotientGroup.eq_one_iff]
      have hcard : Fintype.card (P ⧸ S) = 2 := by rw [← Nat.card_eq_fintype_card]; exact hIdx
      have hsub : ∀ x y : P ⧸ S, x ≠ 1 → y ≠ 1 → x = y := by
        intro x y hx hy
        let e := Fintype.equivFinOfCardEq hcard
        have hx' : e x ≠ e 1 := e.injective.ne hx
        have hy' : e y ≠ e 1 := e.injective.ne hy
        exact e.injective (by omega)
      exact hsub _ _ hne1 hne2
    have hmem : t0⁻¹ * p ∈ S := by
      rw [← QuotientGroup.eq_one_iff]
      simp [hq]
    exact ⟨⟨t0⁻¹ * p, hmem⟩, by simp⟩
  -- Define explicit MulEquiv!
  have hγ_sq : ∀ (Θ : MulAut (A × P)) (p : P), (Θ (1, p)).1 ^ 2 = 1 := by
    intro Θ p
    have h1 : (Θ (1, p)).1 ^ 2 = (Θ (1, p ^ 2)).1 := by
      have : ((1 : A), p ^ 2) = (1, p) ^ 2 := by ext <;> simp [sq]
      rw [this, map_pow]; rfl
    rw [h1, (hK_pres Θ ⟨p ^ 2, hS_sq p⟩).1]
  let φ_of : MulAut (A × P) → (centerTwo A ⋊[centerTwoAct A] MulAut A) × P := fun Θ =>
    let α : MulAut A :=
      { toFun := fun a => (Θ (a, 1)).1
        invFun := fun a => (Θ.symm (a, 1)).1
        left_inv := fun a => by
          have hs := congrArg Prod.fst (Θ.symm_apply_apply (a, 1))
          have heq : Θ (a, 1) = ((Θ (a, 1)).1, 1) := Prod.ext rfl (hA_pres Θ a)
          rw [heq] at hs; exact hs
        right_inv := fun a => by
          have hs := congrArg Prod.fst (Θ.apply_symm_apply (a, 1))
          have heq : Θ.symm (a, 1) = ((Θ.symm (a, 1)).1, 1) := Prod.ext rfl (hA_pres Θ.symm a)
          rw [heq] at hs; exact hs
        map_mul' := fun x y => by
          have : (x * y, (1 : P)) = (x, 1) * (y, 1) := by ext <;> simp
          rw [this, map_mul]; rfl }
    let z : centerTwo A := ⟨(Θ (1, t0)).1, ⟨hP_center Θ t0, hγ_sq Θ t0⟩⟩
    let ψS : MulAut S :=
      { toFun := fun s => ⟨(Θ (1, s.1)).2, (hK_pres Θ s).2⟩
        invFun := fun s => ⟨(Θ.symm (1, s.1)).2, (hK_pres Θ.symm s).2⟩
        left_inv := fun s => Subtype.ext (by
          have heq : Θ (1, s.1) = (1, (Θ (1, s.1)).2) := Prod.ext (hK_pres Θ s).1 rfl
          have hs := congrArg Prod.snd (Θ.symm_apply_apply (1, s.1))
          rw [heq] at hs; exact hs)
        right_inv := fun s => Subtype.ext (by
          have heq : Θ.symm (1, s.1) = (1, (Θ.symm (1, s.1)).2) := Prod.ext (hK_pres Θ.symm s).1 rfl
          have hs := congrArg Prod.snd (Θ.apply_symm_apply (1, s.1))
          rw [heq] at hs; exact hs)
        map_mul' := fun s1 s2 => Subtype.ext (by
          have hm : ((1 : A), (s1 * s2).1) = (1, s1.1) * (1, s2.1) := by ext <;> simp
          calc (Θ (1, (s1 * s2).1)).2 = (Θ ((1, s1.1) * (1, s2.1))).2 := by rw [hm]
            _ = (Θ (1, s1.1)).2 * (Θ (1, s2.1)).2 := by rw [map_mul]; rfl) }
    let q : P := (MulAut.congr eGS).symm ψS
    (⟨z, α⟩, q)
  have mulAut_conj_conj : ∀ (q : MulAut G) (g : G), q * MulAut.conj g * q⁻¹ = MulAut.conj (q g) := by
    intro q g
    ext x
    change q (MulAut.conj g (q.symm x)) = MulAut.conj (q g) x
    simp only [MulAut.conj_apply, map_mul, map_inv, MulEquiv.apply_symm_apply]
  have hψ_conj : ∀ (Θ : MulAut (A × P)) (p : P),
      (Θ (1, p)).2 = (φ_of Θ).2 * p * ((φ_of Θ).2)⁻¹ := by
    intro Θ p
    let q := (φ_of Θ).2
    have hqS : ∀ g : G, (Θ (1, (MulAut.conj g : P))).2 = q * (MulAut.conj g : P) * q⁻¹ := by
      intro g
      have h2 : (MulAut.congr eGS) q ⟨MulAut.conj g, ⟨g, rfl⟩⟩ =
          ⟨(Θ (1, MulAut.conj g)).2, (hK_pres Θ ⟨MulAut.conj g, ⟨g, rfl⟩⟩).2⟩ := by
        dsimp only [q, φ_of]
        rw [MulEquiv.apply_symm_apply]
        rfl
      have h3 : ((MulAut.congr eGS) q ⟨MulAut.conj g, ⟨g, rfl⟩⟩).1 = MulAut.conj (q g) := by
        have hsym : eGS.symm ⟨MulAut.conj g, ⟨g, rfl⟩⟩ = g := eGS.symm_apply_apply g
        simp [MulAut.congr_apply, hsym]
        rfl
      have h5 := congrArg Subtype.val h2
      rw [h3, ← mulAut_conj_conj q g] at h5
      exact h5.symm
    have hcomm : (q * p * q⁻¹)⁻¹ * (Θ (1, p)).2 ∈ Subgroup.centralizer (S : Set P) := by
      rw [Subgroup.mem_centralizer_iff]
      intro s hs
      rcases hs with ⟨g, rfl⟩
      let g' : G := q⁻¹ g
      have hg' : (MulAut.conj g : P) = q * MulAut.conj g' * q⁻¹ := by
        rw [mulAut_conj_conj q g']
        change MulAut.conj g = MulAut.conj (q (q.symm g))
        rw [q.apply_symm_apply]
      have hconj_pg : ((1 : A), p * MulAut.conj g' * p⁻¹) =
          (1, p) * (1, MulAut.conj g') * (1, p)⁻¹ := by ext <;> simp [mul_assoc]
      have hconj_pg2 : p * MulAut.conj g' * p⁻¹ = MulAut.conj (p g') :=
        mulAut_conj_conj p g'
      have hL := congrArg (fun z => (Θ z).2) hconj_pg
      simp only [map_mul, Prod.snd_mul] at hL
      rw [hqS g', hconj_pg2, hqS (p g')] at hL
      have hinvq : (q * p * q⁻¹)⁻¹ = q * p⁻¹ * q⁻¹ := by
        calc (q * p * q⁻¹)⁻¹ = (q⁻¹)⁻¹ * (q * p)⁻¹ := mul_inv_rev (q * p) q⁻¹
          _ = q * (p⁻¹ * q⁻¹) := by rw [inv_inv, mul_inv_rev q p]
          _ = q * p⁻¹ * q⁻¹ := (mul_assoc _ _ _).symm
      have hR : q * MulAut.conj (p g') * q⁻¹ =
          (q * p * q⁻¹) * (q * MulAut.conj g' * q⁻¹) * (q * p * q⁻¹)⁻¹ := by
        rw [← hconj_pg2, hinvq]
        calc q * (p * MulAut.conj g' * p⁻¹) * q⁻¹
            = (q * p) * MulAut.conj g' * (p⁻¹ * q⁻¹) := by simp only [mul_assoc]
          _ = (q * p * (q⁻¹ * q)) * MulAut.conj g' * (p⁻¹ * q⁻¹) := by rw [inv_mul_cancel, mul_one]
          _ = (q * p * q⁻¹) * (q * MulAut.conj g' * q⁻¹) * (q * p⁻¹ * q⁻¹) := by
                simp only [mul_assoc, inv_mul_cancel_left]
      rw [hR] at hL
      let A1 := q * p * q⁻¹
      let B1 := (Θ (1, p)).2
      let C1 := q * MulAut.conj g' * q⁻¹
      have hL' : B1 * C1 = (A1 * C1 * A1⁻¹) * B1 := by
        calc B1 * C1
            = B1 * C1 * ((Θ (1, p)⁻¹).2 * B1) := by
                have hi : (Θ (1, p)⁻¹).2 * B1 = 1 := by
                  rw [← Prod.snd_mul, ← map_mul, inv_mul_cancel, map_one]; rfl
                rw [hi, mul_one]
          _ = (B1 * C1 * (Θ (1, p)⁻¹).2) * B1 := by simp only [mul_assoc]
          _ = (A1 * C1 * A1⁻¹) * B1 := by rw [← hL]
      have hfin : (A1⁻¹ * B1) * C1 = C1 * (A1⁻¹ * B1) := by
        calc (A1⁻¹ * B1) * C1 = A1⁻¹ * (B1 * C1) := mul_assoc _ _ _
          _ = A1⁻¹ * ((A1 * C1 * A1⁻¹) * B1) := by rw [hL']
          _ = (A1⁻¹ * A1) * C1 * (A1⁻¹ * B1) := by simp only [mul_assoc]
          _ = C1 * (A1⁻¹ * B1) := by rw [inv_mul_cancel, one_mul]
      rw [hg']
      exact hfin.symm
    rw [hS_cent] at hcomm
    exact (inv_mul_eq_one.mp hcomm).symm
  have hγ_eq : ∀ (Θ : MulAut (A × P)) (p : P),
      (Θ (1, p)).1 = if p ∈ S then 1 else (φ_of Θ).1.1.1 := by
    intro Θ p
    by_cases hp : p ∈ S
    · rw [if_pos hp]; exact (hK_pres Θ ⟨p, hp⟩).1
    · rw [if_neg hp]
      obtain ⟨s, rfl⟩ := ht0_coset p hp
      have hm : ((1 : A), t0 * s.1) = (1, t0) * (1, s.1) := by ext <;> simp
      rw [hm, map_mul, Prod.fst_mul, (hK_pres Θ s).1, mul_one]
  let inv_of : (centerTwo A ⋊[centerTwoAct A] MulAut A) × P → MulAut (A × P) := fun ⟨⟨z, α⟩, q⟩ =>
    { toFun := fun ⟨a, p⟩ => (α a * (if p ∈ S then 1 else z.1), q * p * q⁻¹)
      invFun := fun ⟨a, p⟩ => (α.symm (a * (if p ∈ S then 1 else z.1)⁻¹), q⁻¹ * p * q)
      left_inv := fun ⟨a, p⟩ => by
        have hmem : q * p * q⁻¹ ∈ S ↔ p ∈ S := hconj_iff q p
        simp only [hmem]
        split_ifs
        · ext
          · simp
          · group
        · ext
          · rw [mul_assoc, mul_inv_cancel, mul_one, α.symm_apply_apply]
          · group
      right_inv := fun ⟨a, p⟩ => by
        have hmem : q⁻¹ * p * q ∈ S ↔ p ∈ S := by
          simpa [mul_assoc] using hconj_iff q⁻¹ p
        simp only [hmem]
        split_ifs
        · ext
          · simp
          · group
        · ext
          · rw [α.apply_symm_apply, mul_assoc, inv_mul_cancel, mul_one]
          · group
      map_mul' := fun ⟨a1, p1⟩ ⟨a2, p2⟩ => by
        have hp12 : p1 * p2 ∈ S ↔ (p1 ∈ S ↔ p2 ∈ S) := by
          rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.eq_one_iff (x := p1),
            ← QuotientGroup.eq_one_iff (x := p2)]
          have hmul_q : QuotientGroup.mk (p1 * p2) = (QuotientGroup.mk p1 : P ⧸ S) * QuotientGroup.mk p2 := rfl
          rw [hmul_q]
          have hcard : Fintype.card (P ⧸ S) = 2 := by rw [← Nat.card_eq_fintype_card]; exact hIdx
          have hpow2 : ∀ u : P ⧸ S, u ^ 2 = 1 := fun u => by
            have hp := pow_card_eq_one (x := u)
            rwa [hcard] at hp
          by_cases h1 : (p1 : P ⧸ S) = 1 <;> by_cases h2 : (p2 : P ⧸ S) = 1
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
          · have hsub : (p1 : P ⧸ S) = (p2 : P ⧸ S) := by
              let e := Fintype.equivFinOfCardEq hcard
              have hx' : e (p1 : P ⧸ S) ≠ e 1 := e.injective.ne h1
              have hy' : e (p2 : P ⧸ S) ≠ e 1 := e.injective.ne h2
              exact e.injective (by omega)
            have hmul : (p1 : P ⧸ S) * (p2 : P ⧸ S) = 1 := by
              rw [← hsub, ← sq, hpow2]
            simp [h1, h2, hmul]
        have hz2 : z.1 * z.1 = 1 := by simpa [sq] using z.2.2
        have hzc : ∀ x : A, x * z.1 = z.1 * x := fun x => Subgroup.mem_center_iff.mp z.2.1 x
        ext
        · dsimp only [Prod.fst_mul]
          rw [map_mul]
          by_cases h1 : p1 ∈ S <;> by_cases h2 : p2 ∈ S
          · have h12 : p1 * p2 ∈ S := hp12.mpr (iff_of_true h1 h2)
            simp [h1, h2, h12]
          · have h12 : p1 * p2 ∉ S := fun h => h2 ((hp12.mp h).mp h1)
            simp [h1, h2, h12, mul_assoc]
          · have h12 : p1 * p2 ∉ S := fun h => h1 ((hp12.mp h).mpr h2)
            simp only [h1, h2, h12, ↓reduceIte, mul_one]
            calc α a1 * α a2 * z.1 = α a1 * (α a2 * z.1) := by group
              _ = α a1 * (z.1 * α a2) := by rw [← hzc]
              _ = α a1 * z.1 * α a2 := by group
          · have h12 : p1 * p2 ∈ S := hp12.mpr (iff_of_false h1 h2)
            simp only [h1, h2, h12, ↓reduceIte, mul_one]
            calc α a1 * α a2 = α a1 * α a2 * (z.1 * z.1) := by rw [hz2, mul_one]
              _ = α a1 * (α a2 * z.1) * z.1 := by group
              _ = α a1 * (z.1 * α a2) * z.1 := by rw [← hzc]
              _ = (α a1 * z.1) * (α a2 * z.1) := by group
        · dsimp only [Prod.snd_mul]; group }
  refine
    { toFun := φ_of
      invFun := inv_of
      left_inv := fun Θ => by
        refine MulEquiv.ext (fun ⟨a, p⟩ => Prod.ext ?_ ?_)
        · dsimp only [MulEquiv.coe_mk, Equiv.coe_fn_mk, inv_of, φ_of]
          have hm : (a, p) = (a, 1) * (1, p) := by ext <;> simp
          change (Θ (a, 1)).1 * (if p ∈ S then 1 else (Θ (1, t0)).1) = (Θ (a, p)).1
          rw [← hγ_eq Θ p, ← Prod.fst_mul, ← map_mul, ← hm]
        · dsimp only [MulEquiv.coe_mk, Equiv.coe_fn_mk, inv_of]
          have hm : (a, p) = (a, 1) * (1, p) := by ext <;> simp
          change (φ_of Θ).2 * p * ((φ_of Θ).2)⁻¹ = (Θ (a, p)).2
          rw [← hψ_conj Θ p, ← one_mul (Θ (1, p)).2, ← hA_pres Θ a, ← Prod.snd_mul, ← map_mul, ← hm]
      right_inv := fun ⟨⟨z, α⟩, q⟩ => by
        have heq_a : ∀ a, (inv_of (⟨z, α⟩, q) (a, 1)).1 = α a := fun a => by
          simp [inv_of]
        have heq_t0 : (inv_of (⟨z, α⟩, q) (1, t0)).1 = z.1 := by
          simp [inv_of, ht0]
        have hq_eq : (φ_of (inv_of (⟨z, α⟩, q))).2 = q := by
          apply (MulAut.congr eGS).injective
          apply MulEquiv.ext
          rintro ⟨_, ⟨g, rfl⟩⟩
          apply Subtype.ext
          have h1 : (MulAut.congr eGS) ((φ_of (inv_of (⟨z, α⟩, q))).2) ⟨MulAut.conj g, ⟨g, rfl⟩⟩ =
              ⟨(inv_of (⟨z, α⟩, q) (1, MulAut.conj g)).2,
                (hK_pres (inv_of (⟨z, α⟩, q)) ⟨MulAut.conj g, ⟨g, rfl⟩⟩).2⟩ := by
            dsimp only [φ_of]
            rw [MulEquiv.apply_symm_apply]
            rfl
          have hL : ((MulAut.congr eGS) (φ_of (inv_of (⟨z, α⟩, q))).2 ⟨MulAut.conj g, ⟨g, rfl⟩⟩).1 =
              q * (MulAut.conj g : P) * q⁻¹ := by
            exact congrArg Subtype.val h1
          have hR : ((MulAut.congr eGS) q ⟨MulAut.conj g, ⟨g, rfl⟩⟩).1 =
              q * (MulAut.conj g : P) * q⁻¹ := by
            have hsym : eGS.symm ⟨MulAut.conj g, ⟨g, rfl⟩⟩ = g := eGS.symm_apply_apply g
            have h2 : ((MulAut.congr eGS) q ⟨MulAut.conj g, ⟨g, rfl⟩⟩).1 = MulAut.conj (q g) := by
              simp [MulAut.congr_apply, hsym]; rfl
            rw [h2, mulAut_conj_conj q g]
          exact hL.trans hR.symm
        exact Prod.ext (SemidirectProduct.ext (Subtype.ext heq_t0) (MulEquiv.ext heq_a)) hq_eq
      map_mul' := fun Θ1 Θ2 => by
        have heq_a : ∀ a, (φ_of (Θ1 * Θ2)).1.2 a = ((φ_of Θ1).1.2 * (φ_of Θ2).1.2) a := fun a => by
          dsimp [φ_of]
          have h1 : Θ2 (a, 1) = ((Θ2 (a, 1)).1, 1) := Prod.ext rfl (hA_pres Θ2 a)
          exact congrArg Prod.fst (congrArg Θ1 h1)
        have hmem_q : (φ_of Θ2).2 * t0 * ((φ_of Θ2).2)⁻¹ ∉ S := by
          rw [hconj_iff]
          exact ht0
        have heq_z : (φ_of (Θ1 * Θ2)).1.1 = (φ_of Θ1).1.1 * (centerTwoAct A (φ_of Θ1).1.2) (φ_of Θ2).1.1 := by
          apply Subtype.ext
          have h1 : Θ2 (1, t0) = ((Θ2 (1, t0)).1, (φ_of Θ2).2 * t0 * ((φ_of Θ2).2)⁻¹) :=
            Prod.ext rfl (hψ_conj Θ2 t0)
          have hm : Θ2 (1, t0) = ((Θ2 (1, t0)).1, 1) * (1, (φ_of Θ2).2 * t0 * ((φ_of Θ2).2)⁻¹) := by
            rw [h1]; ext <;> simp
          have hc_t0 := Subgroup.mem_center_iff.mp (hP_center Θ1 t0) (Θ1 ((Θ2 (1, t0)).1, 1)).1
          have hsplit : (Θ1 (Θ2 (1, t0))).1 =
              (Θ1 ((Θ2 (1, t0)).1, 1)).1 * (Θ1 (1, (φ_of Θ2).2 * t0 * ((φ_of Θ2).2)⁻¹)).1 := by
            conv_lhs => rw [hm]
            rw [map_mul, Prod.fst_mul]
          calc ((Θ1 * Θ2) (1, t0)).1 = (Θ1 (Θ2 (1, t0))).1 := rfl
            _ = (Θ1 ((Θ2 (1, t0)).1, 1)).1 * (Θ1 (1, (φ_of Θ2).2 * t0 * ((φ_of Θ2).2)⁻¹)).1 := hsplit
            _ = (Θ1 ((Θ2 (1, t0)).1, 1)).1 * (Θ1 (1, t0)).1 := by
                rw [hγ_eq Θ1 ((φ_of Θ2).2 * t0 * ((φ_of Θ2).2)⁻¹), if_neg hmem_q]
            _ = (Θ1 (1, t0)).1 * (Θ1 ((Θ2 (1, t0)).1, 1)).1 := hc_t0
        have heq_q : (φ_of (Θ1 * Θ2)).2 = (φ_of Θ1).2 * (φ_of Θ2).2 := by
          apply (MulAut.congr eGS).injective
          apply MulEquiv.ext
          rintro ⟨_, ⟨g, rfl⟩⟩
          apply Subtype.ext
          have h1 : (MulAut.congr eGS) (φ_of (Θ1 * Θ2)).2 ⟨MulAut.conj g, ⟨g, rfl⟩⟩ =
              ⟨((Θ1 * Θ2) (1, MulAut.conj g)).2,
                (hK_pres (Θ1 * Θ2) ⟨MulAut.conj g, ⟨g, rfl⟩⟩).2⟩ := by
            dsimp only [φ_of]; rw [MulEquiv.apply_symm_apply]; rfl
          have h2 : ((MulAut.congr eGS) (φ_of (Θ1 * Θ2)).2 ⟨MulAut.conj g, ⟨g, rfl⟩⟩).1 =
              ((Θ1 * Θ2) (1, MulAut.conj g)).2 := congrArg Subtype.val h1
          have hinv12 : ((φ_of Θ1).2 * (φ_of Θ2).2)⁻¹ = ((φ_of Θ2).2)⁻¹ * ((φ_of Θ1).2)⁻¹ :=
            mul_inv_rev _ _
          have hc : ((Θ1 * Θ2) (1, MulAut.conj g)).2 =
              ((φ_of Θ1).2 * (φ_of Θ2).2) * (MulAut.conj g : P) * ((φ_of Θ1).2 * (φ_of Θ2).2)⁻¹ := by
            have hinner : Θ2 (1, MulAut.conj g) = (1, (Θ2 (1, MulAut.conj g)).2) :=
              Prod.ext (hK_pres Θ2 ⟨MulAut.conj g, ⟨g, rfl⟩⟩).1 rfl
            change (Θ1 (Θ2 (1, MulAut.conj g))).2 = _
            rw [hinner, hψ_conj Θ1, hψ_conj Θ2, hinv12]
            simp only [mul_assoc]
          have h3 : ((MulAut.congr eGS) ((φ_of Θ1).2 * (φ_of Θ2).2) ⟨MulAut.conj g, ⟨g, rfl⟩⟩).1 =
              ((φ_of Θ1).2 * (φ_of Θ2).2) * (MulAut.conj g : P) * ((φ_of Θ1).2 * (φ_of Θ2).2)⁻¹ := by
            have hsym : eGS.symm ⟨MulAut.conj g, ⟨g, rfl⟩⟩ = g := eGS.symm_apply_apply g
            have hm3 : ((MulAut.congr eGS) ((φ_of Θ1).2 * (φ_of Θ2).2) ⟨MulAut.conj g, ⟨g, rfl⟩⟩).1 =
                MulAut.conj (((φ_of Θ1).2 * (φ_of Θ2).2) g) := by
              simp [MulAut.congr_apply, hsym]; rfl
            rw [hm3, mulAut_conj_conj]
          exact (h2.trans hc).trans h3.symm
        exact Prod.ext (SemidirectProduct.ext heq_z (MulEquiv.ext heq_a)) heq_q }

end Oeisa364917M2


namespace Oeisa364917M3

abbrev GL3 := Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)

lemma zmod2_isUnit_iff (x : ZMod 2) : IsUnit x ↔ x = 1 := by
  fin_cases x
  · exact ⟨fun h => absurd h not_isUnit_zero, fun h => by cases h⟩
  · exact ⟨fun _ => rfl, fun _ => isUnit_one⟩

lemma zmod2_ne_one {x : ZMod 2} (hx : x ≠ 1) : x = 0 := by
  fin_cases x
  · rfl
  · exact absurd rfl hx

noncomputable def gl3EquivDetOne : GL3 ≃ { M : Matrix (Fin 3) (Fin 3) (ZMod 2) // M.det = 1 } where
  toFun g := ⟨g.1, by
    have hu : IsUnit g.1.det := (Matrix.GeneralLinearGroup.det g).isUnit
    exact (zmod2_isUnit_iff _).mp hu⟩
  invFun M := Matrix.nonsingInvUnit M.1 (by rw [M.2]; exact isUnit_one)
  left_inv g := by ext i j; rfl
  right_inv M := by ext i j; rfl

abbrev B3 := Bool × Bool × Bool

def b3ToVec (b : B3) : Fin 3 → ZMod 2 :=
  ![if b.1 then 1 else 0, if b.2.1 then 1 else 0, if b.2.2 then 1 else 0]

def vecToB3 (v : Fin 3 → ZMod 2) : B3 :=
  (v 0 == 1, v 1 == 1, v 2 == 1)

def vecEquivB3 : (Fin 3 → ZMod 2) ≃ B3 where
  toFun := vecToB3
  invFun := b3ToVec
  left_inv v := by
    have hz : ∀ x : ZMod 2, (if x = 1 then (1 : ZMod 2) else 0) = x := by decide
    ext i
    fin_cases i <;> simp [b3ToVec, vecToB3, hz]
  right_inv b := by
    rcases b with ⟨a, b1, c⟩
    cases a <;> cases b1 <;> cases c <;> rfl

def det3 (a b c : B3) : ZMod 2 :=
  (b3ToVec a 0) * ((b3ToVec b 1) * (b3ToVec c 2) + (b3ToVec b 2) * (b3ToVec c 1)) +
  (b3ToVec a 1) * ((b3ToVec b 2) * (b3ToVec c 0) + (b3ToVec b 0) * (b3ToVec c 2)) +
  (b3ToVec a 2) * ((b3ToVec b 0) * (b3ToVec c 1) + (b3ToVec b 1) * (b3ToVec c 0))

lemma det_eq_det3 (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    M.det = det3 (vecToB3 (M 0)) (vecToB3 (M 1)) (vecToB3 (M 2)) := by
  have hv : ∀ v : Fin 3 → ZMod 2, ∀ i : Fin 3, b3ToVec (vecToB3 v) i = v i :=
    fun v i => congrFun (vecEquivB3.left_inv v) i
  have hrow : ∀ r : Fin 3,
      b3ToVec (vecToB3 (M r)) 0 = M r 0 ∧
      b3ToVec (vecToB3 (M r)) 1 = M r 1 ∧
      b3ToVec (vecToB3 (M r)) 2 = M r 2 := by
    intro r
    exact ⟨hv (M r) 0, hv (M r) 1, hv (M r) 2⟩
  rcases hrow 0 with ⟨r00, r01, r02⟩
  rcases hrow 1 with ⟨r10, r11, r12⟩
  rcases hrow 2 with ⟨r20, r21, r22⟩
  rw [Matrix.det_fin_three]
  dsimp only [det3]
  rw [r00, r01, r02, r10, r11, r12, r20, r21, r22]
  have hz : ∀ x y : ZMod 2, x - y = x + y := fun x y => by fin_cases x <;> fin_cases y <;> decide
  simp only [hz]
  generalize M 0 0 = a00
  generalize M 0 1 = a01
  generalize M 0 2 = a02
  generalize M 1 0 = a10
  generalize M 1 1 = a11
  generalize M 1 2 = a12
  generalize M 2 0 = a20
  generalize M 2 1 = a21
  generalize M 2 2 = a22
  ring

def mat3EquivB3 : Matrix (Fin 3) (Fin 3) (ZMod 2) ≃ B3 × B3 × B3 where
  toFun M := (vecToB3 (M 0), vecToB3 (M 1), vecToB3 (M 2))
  invFun t := Matrix.of ![b3ToVec t.1, b3ToVec t.2.1, b3ToVec t.2.2]
  left_inv M := by
    ext i j
    fin_cases i <;> exact congrFun (vecEquivB3.left_inv (M _)) j
  right_inv t := by
    rcases t with ⟨a, b, c⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact vecEquivB3.right_inv a
    · exact vecEquivB3.right_inv b
    · exact vecEquivB3.right_inv c

lemma card_GL3 : Nat.card GL3 = 168 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_congr gl3EquivDetOne]
  have e : { M : Matrix (Fin 3) (Fin 3) (ZMod 2) // M.det = 1 } ≃
      { t : B3 × B3 × B3 // det3 t.1 t.2.1 t.2.2 = 1 } :=
    Equiv.subtypeEquiv mat3EquivB3 (fun M => by
      simp only [mat3EquivB3, Equiv.coe_fn_mk]
      rw [det_eq_det3 M])
  rw [Fintype.card_congr e, Fintype.card_subtype, Finset.card_filter]
  rw [Fintype.sum_prod_type]
  conv_lhs =>
    arg 2
    ext x
    rw [Fintype.sum_prod_type]
  have hsum : (∑ x : B3, ∑ y : B3, ∑ z : B3, if det3 x y z = 1 then (1 : ℕ) else 0) =
      ∑ x : B3, ∑ y : B3, (Finset.univ.filter (fun z : B3 => det3 x y z = 1)).card := by
    simp only [Finset.card_filter]
  have hcnt : (∑ x : B3, ∑ y : B3, (Finset.univ.filter (fun z : B3 => det3 x y z = 1)).card) = 168 := by
    decide
  rw [hsum, hcnt]

lemma center_GL3 : Subgroup.center GL3 = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_center_iff] at hg
  have hsingle_sq : ∀ i j : Fin 3, i ≠ j →
      (1 + Matrix.single i j (1 : ZMod 2)) * (1 + Matrix.single i j (1 : ZMod 2)) = 1 := by
    intro i j hij
    ext r c
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases r <;> fin_cases c <;> fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | simp <;> decide
  have hcomm : ∀ i j : Fin 3, i ≠ j →
      Matrix.single i j (1 : ZMod 2) * g.1 = g.1 * Matrix.single i j (1 : ZMod 2) := by
    intro i j hij
    let e : GL3 := ⟨1 + Matrix.single i j 1, 1 + Matrix.single i j 1,
      hsingle_sq i j hij, hsingle_sq i j hij⟩
    have hge := congrArg Units.val (hg e)
    have h1 : (e * g).1 = g.1 + Matrix.single i j 1 * g.1 := by
      change (1 + Matrix.single i j 1) * g.1 = _
      rw [Matrix.add_mul, Matrix.one_mul]
    have h2 : (g * e).1 = g.1 + g.1 * Matrix.single i j 1 := by
      change g.1 * (1 + Matrix.single i j 1) = _
      rw [Matrix.mul_add, Matrix.mul_one]
    rw [h1, h2] at hge
    exact add_left_cancel hge
  have hoff : ∀ a b : Fin 3, a ≠ b → g.1 a b = 0 := by
    intro a b hab
    obtain ⟨i, hia, hib⟩ : ∃ i : Fin 3, i ≠ a ∧ i ≠ b := by
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
    have hc := congrFun (congrFun (hcomm i a hia) i) b
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three] at hc
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hab
      | exact absurd rfl hia
      | exact absurd rfl hib
      | (simp only [Matrix.single_apply] at hc; simpa using hc)
  have hdiag : ∀ i j : Fin 3, g.1 i i = g.1 j j := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · have hc := congrFun (congrFun (hcomm i j hij) i) j
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three] at hc
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | (simp only [Matrix.single_apply] at hc; simpa using hc.symm)
  have hd : g.1.det = 1 := (gl3EquivDetOne g).2
  have h00 : g.1 0 0 = 1 := by
    have h10 : g.1 1 0 = 0 := hoff 1 0 (by decide)
    have h20 : g.1 2 0 = 0 := hoff 2 0 (by decide)
    have h01 : g.1 0 1 = 0 := hoff 0 1 (by decide)
    have h21 : g.1 2 1 = 0 := hoff 2 1 (by decide)
    have h02 : g.1 0 2 = 0 := hoff 0 2 (by decide)
    have h12 : g.1 1 2 = 0 := hoff 1 2 (by decide)
    have d1 : g.1 1 1 = g.1 0 0 := hdiag 1 0
    have d2 : g.1 2 2 = g.1 0 0 := hdiag 2 0
    rw [Matrix.det_fin_three] at hd
    rw [h10, h20, h01, h21, h02, h12, d1, d2] at hd
    simp only [mul_zero, zero_mul, sub_zero, add_zero] at hd
    by_contra hne
    have h0 : g.1 0 0 = 0 := zmod2_ne_one hne
    rw [h0] at hd
    revert hd
    decide
  rw [Subgroup.mem_bot]
  ext i j
  change g.1 i j = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, hdiag i 0, h00]
  · rw [Matrix.one_apply_ne hij, hoff i j hij]

def X_mat : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 0, 1; 1, 0, 1; 0, 1, 0]
def T0_mat : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 0, 1; 0, 1, 0; 1, 0, 0]
def X_inv_mat : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 0, 1; 1, 0, 0; 0, 1, 1]

def X : GL3 := ⟨X_mat, X_mat ^ 6, by decide, by decide⟩
def T0 : GL3 := ⟨T0_mat, T0_mat, by decide, by decide⟩
def X_inv : GL3 := ⟨X_inv_mat, X_inv_mat ^ 6, by decide, by decide⟩

lemma orderOf_X : orderOf X = 7 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by apply Units.ext; change X_mat ^ 7 = 1; decide, ?_⟩
  intro m hm0 hm7
  interval_cases m <;> intro h <;> have h0 := congrArg Units.val h <;> revert h0 <;> decide

lemma orderOf_T0 : orderOf T0 = 2 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by apply Units.ext; change T0_mat ^ 2 = 1; decide, ?_⟩
  intro m hm0 hm2
  interval_cases m
  intro h
  have h0 := congrArg Units.val h
  revert h0
  decide

lemma orderOf_XT0 : orderOf (X * T0) = 4 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by apply Units.ext; change (X_mat * T0_mat) ^ 4 = 1; decide, ?_⟩
  intro m hm0 hm4
  interval_cases m <;> intro h <;> have h0 := congrArg Units.val h <;> revert h0 <;> decide

lemma orderOf_X2T0 : orderOf (X ^ 2 * T0) = 3 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by apply Units.ext; change (X_mat ^ 2 * T0_mat) ^ 3 = 1; decide, ?_⟩
  intro m hm0 hm3
  interval_cases m <;> intro h <;> have h0 := congrArg Units.val h <;> revert h0 <;> decide

lemma orderOf_X3T0 : orderOf (X ^ 3 * T0) = 7 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by apply Units.ext; change (X_mat ^ 3 * T0_mat) ^ 7 = 1; decide, ?_⟩
  intro m hm0 hm7
  interval_cases m <;> intro h <;> have h0 := congrArg Units.val h <;> revert h0 <;> decide

def transv (i j : Fin 3) (hij : i ≠ j) : GL3 :=
  ⟨1 + Matrix.single i j 1, 1 + Matrix.single i j 1,
    by
      ext r c
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases r <;> fin_cases c <;> fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | simp <;> decide,
    by
      ext r c
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases r <;> fin_cases c <;> fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | simp <;> decide⟩

lemma transv_mul_apply (i j : Fin 3) (hij : i ≠ j) (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) (r c : Fin 3) :
    ((transv i j hij).1 * M) r c = if r = i then M i c + M j c else M r c := by
  change ((1 + Matrix.single i j (1 : ZMod 2)) * M) r c = _
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
  by_cases hri : r = i
  · subst hri
    rw [Fin.sum_univ_three, if_pos rfl]
    fin_cases r <;> fin_cases j <;> first | exact absurd rfl hij | simp
  · have hrow : (∑ x : Fin 3, Matrix.single i j (1 : ZMod 2) r x * M x c) = 0 := by
      refine Finset.sum_eq_zero (fun x _ => ?_)
      simp [Ne.symm hri]
    rw [hrow, if_neg hri, add_zero]

lemma comm_transv (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) :
    transv i k hik * transv k j hkj * (transv i k hik)⁻¹ * (transv k j hkj)⁻¹ =
      transv i j hij := by
  apply Units.ext
  change (1 + Matrix.single i k 1) * (1 + Matrix.single k j 1) *
      (1 + Matrix.single i k 1) * (1 + Matrix.single k j 1) = 1 + Matrix.single i j 1
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | exact absurd rfl hij
    | exact absurd rfl hik
    | exact absurd rfl hkj
    | decide

lemma closure_transv_eq_top :
    Subgroup.closure { g : GL3 | ∃ (i j : Fin 3) (hij : i ≠ j), g = transv i j hij } = ⊤ := by
  let S := Subgroup.closure { g : GL3 | ∃ (i j : Fin 3) (hij : i ≠ j), g = transv i j hij }
  have hmem : ∀ i j (hij : i ≠ j), transv i j hij ∈ S :=
    fun i j hij => Subgroup.subset_closure ⟨i, j, hij, rfl⟩
  have hclear : ∀ (r i c : Fin 3) (hri : r ≠ i) (M : GL3), M.1 i c = 1 →
      ∃ t ∈ S, (t * M).1 r c = 0 ∧
        (∀ r' ≠ r, ∀ c', (t * M).1 r' c' = M.1 r' c') ∧
        (∀ c', M.1 i c' = 0 → (t * M).1 r c' = M.1 r c') := by
    intro r i c hri M hi
    by_cases hrc : M.1 r c = 1
    · refine ⟨transv r i hri, hmem r i hri, ?_, ?_, ?_⟩
      · change ((transv r i hri).1 * M.1) r c = 0
        rw [transv_mul_apply, if_pos rfl, hrc, hi]; decide
      · intro r' hr' c'
        change ((transv r i hri).1 * M.1) r' c' = M.1 r' c'
        rw [transv_mul_apply, if_neg hr']
      · intro c' hic'
        change ((transv r i hri).1 * M.1) r c' = M.1 r c'
        rw [transv_mul_apply, if_pos rfl, hic', add_zero]
    · exact ⟨1, S.one_mem, by simpa using zmod2_ne_one hrc,
        fun _ _ _ => by rw [one_mul], fun _ _ => by rw [one_mul]⟩
  rw [eq_top_iff]
  intro g _
  have step1 : ∃ p1 ∈ S, (p1 * g).1 0 0 = 1 := by
    by_cases h00 : g.1 0 0 = 1
    · exact ⟨1, S.one_mem, by simpa using h00⟩
    · have h00_0 : g.1 0 0 = 0 := zmod2_ne_one h00
      by_cases h10 : g.1 1 0 = 1
      · refine ⟨transv 0 1 (by decide), hmem 0 1 (by decide), ?_⟩
        change ((transv 0 1 (by decide)).1 * g.1) 0 0 = 1
        rw [transv_mul_apply, if_pos rfl, h00_0, h10]; decide
      · have h10_0 : g.1 1 0 = 0 := zmod2_ne_one h10
        by_cases h20 : g.1 2 0 = 1
        · refine ⟨transv 0 2 (by decide), hmem 0 2 (by decide), ?_⟩
          change ((transv 0 2 (by decide)).1 * g.1) 0 0 = 1
          rw [transv_mul_apply, if_pos rfl, h00_0, h20]; decide
        · have h20_0 : g.1 2 0 = 0 := zmod2_ne_one h20
          have hd : g.1.det = 1 := (gl3EquivDetOne g).2
          rw [Matrix.det_fin_three, h00_0, h10_0, h20_0] at hd
          simp at hd
  rcases step1 with ⟨p1, hp1, hg1_00⟩
  let g1 := p1 * g
  obtain ⟨c10, hc10, h10_z, h10_o, _⟩ := hclear 1 0 0 (by decide) g1 hg1_00
  let g1a := c10 * g1
  have hg1a_00 : g1a.1 0 0 = 1 := (h10_o 0 (by decide) 0).trans hg1_00
  obtain ⟨c20, hc20, h20_z, h20_o, _⟩ := hclear 2 0 0 (by decide) g1a hg1a_00
  let g2 := c20 * g1a
  have hg2_00 : g2.1 0 0 = 1 := (h20_o 0 (by decide) 0).trans hg1a_00
  have hg2_10 : g2.1 1 0 = 0 := (h20_o 1 (by decide) 0).trans h10_z
  have hg2_20 : g2.1 2 0 = 0 := h20_z
  have step3 : ∃ p3 ∈ S, (p3 * g2).1 0 0 = 1 ∧ (p3 * g2).1 1 0 = 0 ∧ (p3 * g2).1 2 0 = 0 ∧
      (p3 * g2).1 1 1 = 1 := by
    by_cases h11 : g2.1 1 1 = 1
    · exact ⟨1, S.one_mem, by simpa using hg2_00, by simpa using hg2_10, by simpa using hg2_20, by simpa using h11⟩
    · have h11_0 : g2.1 1 1 = 0 := zmod2_ne_one h11
      have h21 : g2.1 2 1 = 1 := by
        by_contra hne
        have h21_0 : g2.1 2 1 = 0 := zmod2_ne_one hne
        have hd : g2.1.det = 1 := (gl3EquivDetOne g2).2
        rw [Matrix.det_fin_three, hg2_00, hg2_10, hg2_20, h11_0, h21_0] at hd
        simp at hd
      refine ⟨transv 1 2 (by decide), hmem 1 2 (by decide), ?_, ?_, ?_, ?_⟩
      · change ((transv 1 2 (by decide)).1 * g2.1) 0 0 = 1
        rw [transv_mul_apply, if_neg (by decide), hg2_00]
      · change ((transv 1 2 (by decide)).1 * g2.1) 1 0 = 0
        rw [transv_mul_apply, if_pos rfl, hg2_10, hg2_20]; decide
      · change ((transv 1 2 (by decide)).1 * g2.1) 2 0 = 0
        rw [transv_mul_apply, if_neg (by decide), hg2_20]
      · change ((transv 1 2 (by decide)).1 * g2.1) 1 1 = 1
        rw [transv_mul_apply, if_pos rfl, h11_0, h21]; decide
  rcases step3 with ⟨p3, hp3, hg3_00, hg3_10, hg3_20, hg3_11⟩
  let g3 := p3 * g2
  obtain ⟨c01, hc01, h01_z, h01_o, h01_p⟩ := hclear 0 1 1 (by decide) g3 hg3_11
  let g3a := c01 * g3
  have hg3a_00 : g3a.1 0 0 = 1 := (h01_p 0 hg3_10).trans hg3_00
  have hg3a_10 : g3a.1 1 0 = 0 := (h01_o 1 (by decide) 0).trans hg3_10
  have hg3a_20 : g3a.1 2 0 = 0 := (h01_o 2 (by decide) 0).trans hg3_20
  have hg3a_11 : g3a.1 1 1 = 1 := (h01_o 1 (by decide) 1).trans hg3_11
  obtain ⟨c21, hc21, h21_z, h21_o, h21_p⟩ := hclear 2 1 1 (by decide) g3a hg3a_11
  let g4 := c21 * g3a
  have hg4_00 : g4.1 0 0 = 1 := (h21_o 0 (by decide) 0).trans hg3a_00
  have hg4_10 : g4.1 1 0 = 0 := (h21_o 1 (by decide) 0).trans hg3a_10
  have hg4_20 : g4.1 2 0 = 0 := (h21_p 0 hg3a_10).trans hg3a_20
  have hg4_01 : g4.1 0 1 = 0 := (h21_o 0 (by decide) 1).trans h01_z
  have hg4_11 : g4.1 1 1 = 1 := (h21_o 1 (by decide) 1).trans hg3a_11
  have hg4_21 : g4.1 2 1 = 0 := h21_z
  have hg4_22 : g4.1 2 2 = 1 := by
    have hd : g4.1.det = 1 := (gl3EquivDetOne g4).2
    rw [Matrix.det_fin_three, hg4_00, hg4_10, hg4_20, hg4_01, hg4_11, hg4_21] at hd
    simpa using hd
  obtain ⟨c02, hc02, h02_z, h02_o, h02_p⟩ := hclear 0 2 2 (by decide) g4 hg4_22
  let g4a := c02 * g4
  have hg4a_00 : g4a.1 0 0 = 1 := (h02_p 0 hg4_20).trans hg4_00
  have hg4a_01 : g4a.1 0 1 = 0 := (h02_p 1 hg4_21).trans hg4_01
  have hg4a_10 : g4a.1 1 0 = 0 := (h02_o 1 (by decide) 0).trans hg4_10
  have hg4a_11 : g4a.1 1 1 = 1 := (h02_o 1 (by decide) 1).trans hg4_11
  have hg4a_20 : g4a.1 2 0 = 0 := (h02_o 2 (by decide) 0).trans hg4_20
  have hg4a_21 : g4a.1 2 1 = 0 := (h02_o 2 (by decide) 1).trans hg4_21
  have hg4a_22 : g4a.1 2 2 = 1 := (h02_o 2 (by decide) 2).trans hg4_22
  obtain ⟨c12, hc12, h12_z, h12_o, h12_p⟩ := hclear 1 2 2 (by decide) g4a hg4a_22
  let g5 := c12 * g4a
  have hg5_one : g5 = 1 := by
    ext r c
    fin_cases r <;> fin_cases c
    · exact (h12_o 0 (by decide) 0).trans hg4a_00
    · exact (h12_o 0 (by decide) 1).trans hg4a_01
    · exact (h12_o 0 (by decide) 2).trans h02_z
    · exact (h12_p 0 hg4a_20).trans hg4a_10
    · exact (h12_p 1 hg4a_21).trans hg4a_11
    · exact h12_z
    · exact (h12_o 2 (by decide) 0).trans hg4a_20
    · exact (h12_o 2 (by decide) 1).trans hg4a_21
    · exact (h12_o 2 (by decide) 2).trans hg4a_22
  let p := c12 * c02 * c21 * c01 * p3 * c20 * c10 * p1
  have hp : p ∈ S := S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem hc12 hc02) hc21) hc01) hp3) hc20) hc10) hp1
  have hpg : p * g = 1 := by
    have : p * g = g5 := by simp [p, g5, g4a, g4, g3a, g3, g2, g1a, g1, mul_assoc]
    rw [this, hg5_one]
  rw [eq_inv_of_mul_eq_one_right hpg]
  exact S.inv_mem hp

lemma closure_X_T0_eq_top : Subgroup.closure ({X, T0} : Set GL3) = ⊤ := by
  let H := Subgroup.closure ({X, T0} : Set GL3)
  have hX : X ∈ H := Subgroup.subset_closure (by simp)
  have hT0 : T0 ∈ H := Subgroup.subset_closure (by simp)
  have hdvdH : ∀ {g : GL3}, g ∈ H → orderOf g ∣ Nat.card H := by
    intro g hg
    let _ := Fintype.ofFinite H
    have hco : orderOf g = orderOf (⟨g, hg⟩ : H) :=
      orderOf_injective H.subtype Subtype.val_injective ⟨g, hg⟩
    rw [Nat.card_eq_fintype_card, hco]
    exact orderOf_dvd_card
  have h7 : 7 ∣ Nat.card H := by
    calc 7 = orderOf X := orderOf_X.symm
      _ ∣ Nat.card H := hdvdH hX
  have h4 : 4 ∣ Nat.card H := by
    calc 4 = orderOf (X * T0) := orderOf_XT0.symm
      _ ∣ Nat.card H := hdvdH (H.mul_mem hX hT0)
  have h3 : 3 ∣ Nat.card H := by
    calc 3 = orderOf (X ^ 2 * T0) := orderOf_X2T0.symm
      _ ∣ Nat.card H := hdvdH (H.mul_mem (H.pow_mem hX 2) hT0)
  have h84 : 84 ∣ Nat.card H := by
    have hl := Nat.lcm_dvd h7 (Nat.lcm_dvd h4 h3)
    simpa [show Nat.lcm 7 (Nat.lcm 4 3) = 84 by decide] using hl
  have hidx_dvd : H.index ∣ 2 := by
    have hmul : Nat.card H * H.index = 168 := by
      rw [← card_GL3]
      exact Subgroup.card_mul_index H
    rcases h84 with ⟨k, hk⟩
    rw [hk, mul_assoc] at hmul
    have hk2 : k * H.index = 2 := mul_left_cancel₀ (by norm_num) hmul
    exact ⟨k, hk2.symm.trans (mul_comm _ _)⟩
  rcases (Nat.dvd_prime Nat.prime_two).mp hidx_dvd with h1 | h2
  · exact Subgroup.index_eq_one.mp h1
  · exfalso
    have hnorm : H.Normal := Subgroup.normal_of_index_eq_two h2
    have hcomm_in : ∀ a b : GL3, a * b * a⁻¹ * b⁻¹ ∈ H := by
      intro a b
      rw [← QuotientGroup.eq_one_iff]
      have hcard2 : Nat.card (GL3 ⧸ H) = 2 := h2
      have habel : ∀ x y : GL3 ⧸ H, x * y = y * x := by
        have hcyc : IsCyclic (GL3 ⧸ H) := isCyclic_of_prime_card hcard2
        exact IsCyclic.commGroup.mul_comm
      have hm : ((a : GL3 ⧸ H) * (b : GL3 ⧸ H)) * (a : GL3 ⧸ H)⁻¹ * (b : GL3 ⧸ H)⁻¹ = 1 := by
        rw [habel (a : GL3 ⧸ H) (b : GL3 ⧸ H)]
        group
      simpa using hm
    have htr : ∀ i j (hij : i ≠ j), transv i j hij ∈ H := by
      intro i j hij
      obtain ⟨k, hik, hkj⟩ : ∃ k : Fin 3, i ≠ k ∧ k ≠ j := by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
      rw [← comm_transv i j k hij hik hkj]
      exact hcomm_in (transv i k hik) (transv k j hkj)
    have htop : (⊤ : Subgroup GL3) ≤ H := by
      rw [← closure_transv_eq_top, Subgroup.closure_le]
      rintro _ ⟨i, j, hij, rfl⟩
      exact htr i j hij
    have h1 : H.index = 1 := Subgroup.index_eq_one.mpr (top_le_iff.mp htop)
    omega

lemma closure_ord7_GL3 : Subgroup.closure { g : GL3 | orderOf g = 7 } = ⊤ := by
  rw [eq_top_iff, ← closure_X_T0_eq_top, Subgroup.closure_le]
  intro g hg
  rcases hg with rfl | rfl
  · exact Subgroup.subset_closure orderOf_X
  · have hT : T0 = (X ^ 3)⁻¹ * (X ^ 3 * T0) := by group
    rw [hT]
    have hX3 : orderOf (X ^ 3) = 7 := by
      rw [orderOf_pow, orderOf_X]
      decide
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure hX3))
      (Subgroup.subset_closure orderOf_X3T0)

def transpUnit (g : GL3) : GL3 :=
  ⟨Matrix.transpose g.1, Matrix.transpose (g⁻¹).1,
    by
      rw [← Matrix.transpose_mul]
      change Matrix.transpose ((g⁻¹).1 * g.1) = 1
      rw [← Units.val_mul, inv_mul_cancel]
      simp,
    by
      rw [← Matrix.transpose_mul]
      change Matrix.transpose (g.1 * (g⁻¹).1) = 1
      rw [← Units.val_mul, mul_inv_cancel]
      simp⟩

lemma transpUnit_transpUnit (g : GL3) : transpUnit (transpUnit g) = g := by
  ext i j; rfl

lemma transpUnit_mul (g h : GL3) : transpUnit (g * h) = transpUnit h * transpUnit g := by
  ext i j
  change Matrix.transpose (g.1 * h.1) i j = (Matrix.transpose h.1 * Matrix.transpose g.1) i j
  rw [Matrix.transpose_mul]

lemma transpUnit_inv (g : GL3) : transpUnit g⁻¹ = (transpUnit g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← transpUnit_mul, mul_inv_cancel]
  ext i j; simp [transpUnit]

def invTransp : MulAut GL3 where
  toFun g := (transpUnit g)⁻¹
  invFun g := (transpUnit g)⁻¹
  left_inv g := by
    change (transpUnit (transpUnit g)⁻¹)⁻¹ = g
    rw [transpUnit_inv, inv_inv, transpUnit_transpUnit]
  right_inv g := by
    change (transpUnit (transpUnit g)⁻¹)⁻¹ = g
    rw [transpUnit_inv, inv_inv, transpUnit_transpUnit]
  map_mul' g h := by
    rw [transpUnit_mul, mul_inv_rev]

def det3B (a b c : B3) : Bool :=
  xor (xor (a.1 && (xor (b.2.1 && c.2.2) (b.2.2 && c.2.1)))
           (a.2.1 && (xor (b.2.2 && c.1) (b.1 && c.2.2))))
      (a.2.2 && (xor (b.1 && c.2.1) (b.2.1 && c.1)))

lemma det3_eq_zero_iff (a b c : B3) : det3 a b c = 0 → det3B a b c = false := by
  have hba : ∀ x y : Bool, (if x then (1 : ZMod 2) else 0) + (if y then 1 else 0) =
      if xor x y then 1 else 0 := by decide
  have hbm : ∀ x y : Bool, (if x then (1 : ZMod 2) else 0) * (if y then 1 else 0) =
      if x && y then 1 else 0 := by decide
  have h0 : ∀ t : B3, b3ToVec t 0 = if t.1 then 1 else 0 := fun _ => rfl
  have h1 : ∀ t : B3, b3ToVec t 1 = if t.2.1 then 1 else 0 := fun _ => rfl
  have h2 : ∀ t : B3, b3ToVec t 2 = if t.2.2 then 1 else 0 := fun _ => rfl
  have hval : det3 a b c = if det3B a b c then 1 else 0 := by
    simp only [det3, det3B, h0, h1, h2, hba, hbm]
    exact if_congr Iff.rfl rfl rfl
  rw [hval]
  cases det3B a b c <;> decide

lemma det_cols_eq_det3 (M : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (x0 x1 x2 : Fin 3 → ZMod 2)
    (h0 : (Matrix.transpose M) 0 = x0) (h1 : (Matrix.transpose M) 1 = x1) (h2 : (Matrix.transpose M) 2 = x2) :
    M.det = det3 (vecToB3 x0) (vecToB3 x1) (vecToB3 x2) := by
  rw [← Matrix.det_transpose M, det_eq_det3, h0, h1, h2]

lemma b3_det_zero_lin : ∀ b0 b1 b2 : B3, det3B b0 b1 b2 = false →
    ∃ a b c : Bool, ¬(a = false ∧ b = false ∧ c = false) ∧
      (xor (xor (a && b0.1) (b && b1.1)) (c && b2.1)) = false ∧
      (xor (xor (a && b0.2.1) (b && b1.2.1)) (c && b2.2.1)) = false ∧
      (xor (xor (a && b0.2.2) (b && b1.2.2)) (c && b2.2.2)) = false := by
  decide

lemma companion_pow7 : ∀ a0 a1 a2 : Fin 2,
    (!![0, 0, if a0 = 1 then (1 : ZMod 2) else 0;
        1, 0, if a1 = 1 then (1 : ZMod 2) else 0;
        0, 1, if a2 = 1 then (1 : ZMod 2) else 0] : Matrix (Fin 3) (Fin 3) (ZMod 2)) ^ 7 = 1 →
    (!![0, 0, if a0 = 1 then (1 : ZMod 2) else 0;
        1, 0, if a1 = 1 then (1 : ZMod 2) else 0;
        0, 1, if a2 = 1 then (1 : ZMod 2) else 0] : Matrix (Fin 3) (Fin 3) (ZMod 2)) ≠ 1 →
    (a0 = 1 ∧ a1 = 1 ∧ a2 = 0) ∨ (a0 = 1 ∧ a1 = 0 ∧ a2 = 1) := by
  decide

lemma ord7_no_nonzero_fixed (Y : GL3) (hY : orderOf Y = 7) :
    ∀ w : Fin 3 → ZMod 2, w ≠ 0 → Matrix.mulVec Y.1 w ≠ w := by
  intro w hw0 hw
  let T := { u : Fin 3 → ZMod 2 // u ≠ 0 ∧ u ≠ w }
  have hYinv_w : Matrix.mulVec (Y⁻¹).1 w = w := by
    calc Matrix.mulVec (Y⁻¹).1 w = Matrix.mulVec (Y⁻¹).1 (Matrix.mulVec Y.1 w) := by rw [hw]
      _ = Matrix.mulVec ((Y⁻¹ * Y).1) w := by rw [Units.val_mul, Matrix.mulVec_mulVec]
      _ = w := by rw [inv_mul_cancel]; simp
  let σ : Equiv.Perm T :=
    { toFun := fun u => ⟨Matrix.mulVec Y.1 u.1, by
        refine ⟨fun h0 => u.2.1 ?_, fun h1 => u.2.2 ?_⟩
        · calc u.1 = Matrix.mulVec ((Y⁻¹ * Y).1) u.1 := by rw [inv_mul_cancel]; simp
            _ = Matrix.mulVec (Y⁻¹).1 (Matrix.mulVec Y.1 u.1) := by rw [Units.val_mul, Matrix.mulVec_mulVec]
            _ = 0 := by rw [h0, Matrix.mulVec_zero]
        · calc u.1 = Matrix.mulVec ((Y⁻¹ * Y).1) u.1 := by rw [inv_mul_cancel]; simp
            _ = Matrix.mulVec (Y⁻¹).1 (Matrix.mulVec Y.1 u.1) := by rw [Units.val_mul, Matrix.mulVec_mulVec]
            _ = w := by rw [h1, hYinv_w]⟩
      invFun := fun u => ⟨Matrix.mulVec (Y⁻¹).1 u.1, by
        refine ⟨fun h0 => u.2.1 ?_, fun h1 => u.2.2 ?_⟩
        · calc u.1 = Matrix.mulVec ((Y * Y⁻¹).1) u.1 := by rw [mul_inv_cancel]; simp
            _ = Matrix.mulVec Y.1 (Matrix.mulVec (Y⁻¹).1 u.1) := by rw [Units.val_mul, Matrix.mulVec_mulVec]
            _ = 0 := by rw [h0, Matrix.mulVec_zero]
        · calc u.1 = Matrix.mulVec ((Y * Y⁻¹).1) u.1 := by rw [mul_inv_cancel]; simp
            _ = Matrix.mulVec Y.1 (Matrix.mulVec (Y⁻¹).1 u.1) := by rw [Units.val_mul, Matrix.mulVec_mulVec]
            _ = w := by rw [h1, hw]⟩
      left_inv := fun u => Subtype.ext (by
        calc Matrix.mulVec (Y⁻¹).1 (Matrix.mulVec Y.1 u.1) = Matrix.mulVec ((Y⁻¹ * Y).1) u.1 := by
              rw [Units.val_mul, Matrix.mulVec_mulVec]
          _ = u.1 := by rw [inv_mul_cancel]; simp)
      right_inv := fun u => Subtype.ext (by
        calc Matrix.mulVec Y.1 (Matrix.mulVec (Y⁻¹).1 u.1) = Matrix.mulVec ((Y * Y⁻¹).1) u.1 := by
              rw [Units.val_mul, Matrix.mulVec_mulVec]
          _ = u.1 := by rw [mul_inv_cancel]; simp) }
  have hcardT : Fintype.card T = 6 := by
    have e : T ≃ { u : B3 // b3ToVec u ≠ 0 ∧ b3ToVec u ≠ w } :=
      Equiv.subtypeEquiv vecEquivB3 (fun u => by
        have hl : b3ToVec (vecToB3 u) = u := vecEquivB3.left_inv u
        simp only [vecEquivB3, Equiv.coe_fn_mk]
        rw [hl])
    rw [Fintype.card_congr e]
    have hsub : Finset.univ.filter (fun u : B3 => b3ToVec u ≠ 0 ∧ b3ToVec u ≠ w) =
        Finset.univ \ {vecToB3 0, vecToB3 w} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => h1 (by rw [h]; exact vecEquivB3.left_inv 0),
          fun h => h2 (by rw [h]; exact vecEquivB3.left_inv w)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => h1 (by rw [← h]; exact (vecEquivB3.right_inv u).symm),
          fun h => h2 (by rw [← h]; exact (vecEquivB3.right_inv u).symm)⟩
    rw [Fintype.card_subtype, hsub, Finset.card_sdiff, Finset.inter_univ]
    have hcard8 : (Finset.univ : Finset B3).card = 8 := by decide
    have hne0w : vecToB3 0 ≠ vecToB3 w := fun h => hw0 (vecEquivB3.injective h).symm
    rw [hcard8, Finset.card_pair hne0w]
  have hpowσ : σ ^ 720 = 1 := by
    have hc : Fintype.card (Equiv.Perm T) = 720 := by
      rw [Fintype.card_perm, hcardT]; decide
    rw [← hc]
    exact pow_card_eq_one
  have hσ_pow : ∀ (k : ℕ) (u : T), ((σ ^ k) u).1 = Matrix.mulVec (Y ^ k).1 u.1 := by
    intro k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [pow_succ', Equiv.Perm.mul_apply]
      change Matrix.mulVec Y.1 ((σ ^ k) u).1 = _
      rw [ih u, pow_succ', Units.val_mul, Matrix.mulVec_mulVec]
  have hYw : ∀ k : ℕ, Matrix.mulVec (Y ^ k).1 w = w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Units.val_mul, ← Matrix.mulVec_mulVec, ih, hw]
  have hY720_vec : ∀ u : Fin 3 → ZMod 2, Matrix.mulVec (Y ^ 720).1 u = u := by
    intro u
    by_cases hu0 : u = 0
    · subst hu0; simp
    · by_cases huw : u = w
      · subst huw; exact hYw 720
      · have hs := hσ_pow 720 ⟨u, hu0, huw⟩
        rw [hpowσ] at hs
        simpa using hs.symm
  have hY720 : Y ^ 720 = 1 := by
    ext i j
    have h := congrFun (hY720_vec (Pi.single j 1)) i
    rw [Matrix.mulVec_single] at h
    by_cases hij : i = j
    · subst hij; simpa [Matrix.one_apply] using h
    · simpa [Matrix.one_apply, hij, Ne.symm hij] using h
  have hdvd : 7 ∣ 720 := hY ▸ orderOf_dvd_of_pow_eq_one hY720
  norm_num at hdvd

lemma ord7_conj_X_or_Xinv (Y : GL3) (hY : orderOf Y = 7) :
    (∃ c : GL3, Y = c * X * c⁻¹) ∨ (∃ c : GL3, Y = c * X_inv * c⁻¹) := by
  let v0 : Fin 3 → ZMod 2 := ![1, 0, 0]
  have hY7 : Y ^ 7 = 1 := by (conv_lhs => rhs; rw [← hY]); exact pow_orderOf_eq_one Y
  have hfix : ∀ w : Fin 3 → ZMod 2, w ≠ 0 → Matrix.mulVec Y.1 w ≠ w :=
    ord7_no_nonzero_fixed Y hY
  let c0 : Fin 3 → ZMod 2 := v0
  let c1 : Fin 3 → ZMod 2 := Matrix.mulVec Y.1 v0
  let c2 : Fin 3 → ZMod 2 := Matrix.mulVec (Y ^ 2).1 v0
  let B_mat : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
    Matrix.of (fun i j => if j = 0 then c0 i else if j = 1 then c1 i else c2 i)
  have hB_det : B_mat.det = 1 := by
    by_contra hne
    have hd0 : B_mat.det = 0 := zmod2_ne_one hne
    have hB_det3 : det3 (vecToB3 c0) (vecToB3 c1) (vecToB3 c2) = 0 := by
      have hr0 : (Matrix.transpose B_mat) 0 = c0 := by ext j; rfl
      have hr1 : (Matrix.transpose B_mat) 1 = c1 := by ext j; rfl
      have hr2 : (Matrix.transpose B_mat) 2 = c2 := by ext j; rfl
      rw [← det_cols_eq_det3 B_mat c0 c1 c2 hr0 hr1 hr2]
      exact hd0
    obtain ⟨a, b, c, hnz, hx0, hx1, hx2⟩ :=
      b3_det_zero_lin _ _ _ (det3_eq_zero_iff _ _ _ hB_det3)
    have hxorb : ∀ (a1 b1 c1 x y z : Bool),
        xor (xor (a1 && x) (b1 && y)) (c1 && z) = false →
        (if a1 then (if x then (1 : ZMod 2) else 0) else 0) +
        (if b1 then (if y then (1 : ZMod 2) else 0) else 0) +
        (if c1 then (if z then (1 : ZMod 2) else 0) else 0) = 0 := by decide
    have hc_eq : ∀ (v : Fin 3 → ZMod 2),
        (if (vecToB3 v).1 then (1 : ZMod 2) else 0) = v 0 ∧
        (if (vecToB3 v).2.1 then (1 : ZMod 2) else 0) = v 1 ∧
        (if (vecToB3 v).2.2 then (1 : ZMod 2) else 0) = v 2 := fun v =>
      ⟨congrFun (vecEquivB3.left_inv v) 0,
       congrFun (vecEquivB3.left_inv v) 1,
       congrFun (vecEquivB3.left_inv v) 2⟩
    have hite_app : ∀ (f : Bool) (u : Fin 3 → ZMod 2) (k : Fin 3),
        (if f then u else 0) k = if f then u k else 0 := fun f u k => by cases f <;> rfl
    have hcomb : (if a then c0 else 0) + (if b then c1 else 0) + (if c then c2 else 0) = 0 := by
      ext i
      rcases hc_eq c0 with ⟨h00, h01, h02⟩
      rcases hc_eq c1 with ⟨h10, h11, h12⟩
      rcases hc_eq c2 with ⟨h20, h21, h22⟩
      simp only [Pi.add_apply, Pi.zero_apply, hite_app]
      fin_cases i
      · simpa [h00, h10, h20] using hxorb a b c _ _ _ hx0
      · simpa [h01, h11, h21] using hxorb a b c _ _ _ hx1
      · simpa [h02, h12, h22] using hxorb a b c _ _ _ hx2
    have hv0_ne : v0 ≠ 0 := by decide
    have hc1_ne : c1 ≠ 0 := fun h0 => hv0_ne (by
      calc v0 = Matrix.mulVec ((Y⁻¹ * Y).1) v0 := by rw [inv_mul_cancel]; simp
        _ = Matrix.mulVec (Y⁻¹).1 c1 := by rw [Units.val_mul, Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero])
    cases a <;> cases b <;> cases c
    · exact hnz ⟨rfl, rfl, rfl⟩
    · have hc2 : c2 = 0 := by simpa using hcomb
      have hv00 : v0 = 0 := by
        calc v0 = Matrix.mulVec (((Y ^ 2)⁻¹ * Y ^ 2).1) v0 := by rw [inv_mul_cancel]; simp
          _ = Matrix.mulVec ((Y ^ 2)⁻¹).1 c2 := by rw [Units.val_mul, Matrix.mulVec_mulVec]
          _ = 0 := by rw [hc2, Matrix.mulVec_zero]
      exact hv0_ne hv00
    · have hc1 : c1 = 0 := by simpa using hcomb
      exact hc1_ne hc1
    · have hfix1 : Matrix.mulVec Y.1 c1 = c1 := by
        have hsum : c1 + c2 = 0 := by simpa using hcomb
        have hzadd : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
        have hc2_eq : c2 = c1 := by
          ext i; exact (hzadd (c1 i) (c2 i) (congrFun hsum i)).symm
        change Matrix.mulVec (Y ^ 2).1 v0 = Matrix.mulVec Y.1 v0 at hc2_eq
        simpa [c1, sq, Units.val_mul, Matrix.mulVec_mulVec] using hc2_eq
      exact hfix c1 hc1_ne hfix1
    · have hv : v0 = 0 := by simpa using hcomb
      exact hv0_ne hv
    · have hsum : v0 + c2 = 0 := by simpa using hcomb
      have hzadd : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
      have hc2_eq : c2 = v0 := by
        ext i; exact (hzadd (v0 i) (c2 i) (congrFun hsum i)).symm
      have hY8 : Matrix.mulVec (Y ^ 8).1 v0 = v0 := by
        have hp : ∀ k : ℕ, Matrix.mulVec ((Y ^ 2) ^ k).1 v0 = v0 := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', Units.val_mul, ← Matrix.mulVec_mulVec, ih]
            exact hc2_eq
        simpa [show (Y ^ 2) ^ 4 = Y ^ 8 by group] using hp 4
      have hY1 : Matrix.mulVec Y.1 v0 = v0 := by
        calc Matrix.mulVec Y.1 v0 = Matrix.mulVec (Y ^ 7 * Y).1 v0 := by rw [hY7, one_mul]
          _ = Matrix.mulVec (Y ^ 8).1 v0 := by rw [show Y ^ 7 * Y = Y ^ 8 by group]
          _ = v0 := hY8
      exact hfix v0 hv0_ne hY1
    · have hsum : v0 + c1 = 0 := by simpa using hcomb
      have hzadd : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
      have hc1_eq : c1 = v0 := by
        ext i; exact (hzadd (v0 i) (c1 i) (congrFun hsum i)).symm
      exact hfix v0 hv0_ne hc1_eq
    · have hsum : v0 + c1 + c2 = 0 := by simpa using hcomb
      have hc3_eq : Matrix.mulVec (Y ^ 3).1 v0 = v0 := by
        have hYsum := congrArg (Matrix.mulVec Y.1) hsum
        rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_zero] at hYsum
        have h1 : Matrix.mulVec Y.1 v0 = c1 := rfl
        have h2 : Matrix.mulVec Y.1 c1 = c2 := by simp [c1, c2, sq, Units.val_mul, Matrix.mulVec_mulVec]
        have h3 : Matrix.mulVec Y.1 c2 = Matrix.mulVec (Y ^ 3).1 v0 := by
          simp [c2, pow_succ', Units.val_mul, Matrix.mulVec_mulVec]
        rw [h1, h2, h3] at hYsum
        have hcomb2 : (v0 + c1 + c2) + (c1 + c2 + Matrix.mulVec (Y ^ 3).1 v0) = 0 := by
          rw [hsum, hYsum, zero_add]
        have hcancel : ∀ x0 x1 x2 x3 : ZMod 2, (x0 + x1 + x2) + (x1 + x2 + x3) = 0 → x3 = x0 := by decide
        ext i
        exact hcancel _ _ _ _ (congrFun hcomb2 i)
      have hY6 : Matrix.mulVec (Y ^ 6).1 v0 = v0 := by
        calc Matrix.mulVec (Y ^ 6).1 v0 = Matrix.mulVec (Y ^ 3 * Y ^ 3).1 v0 := by rw [show Y ^ 3 * Y ^ 3 = Y ^ 6 by group]
          _ = Matrix.mulVec (Y ^ 3).1 (Matrix.mulVec (Y ^ 3).1 v0) := by rw [Units.val_mul, Matrix.mulVec_mulVec]
          _ = v0 := by rw [hc3_eq, hc3_eq]
      have hY1 : Matrix.mulVec Y.1 v0 = v0 := by
        calc Matrix.mulVec Y.1 v0 = Matrix.mulVec (Y ^ 1).1 (Matrix.mulVec (Y ^ 6).1 v0) := by rw [hY6, pow_one]
          _ = Matrix.mulVec (Y * Y ^ 6).1 v0 := by rw [pow_one, Units.val_mul, Matrix.mulVec_mulVec]
          _ = Matrix.mulVec (Y ^ 7).1 v0 := by rw [show Y * Y ^ 6 = Y ^ 7 by group]
          _ = v0 := by rw [hY7]; simp
      exact hfix v0 hv0_ne hY1
  obtain ⟨B, hB_val⟩ : ∃ B : GL3, B.1 = B_mat :=
    ⟨Matrix.nonsingInvUnit B_mat (by rw [hB_det]; exact isUnit_one), rfl⟩
  let C : GL3 := B⁻¹ * Y * B
  have hcol0 : Matrix.mulVec C.1 (Pi.single 0 1) = Pi.single 1 1 := by
    have hB0 : Matrix.mulVec B.1 (Pi.single 0 1) = c0 := by
      rw [hB_val]; ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; simp [B_mat]
    have hB1 : Matrix.mulVec B.1 (Pi.single 1 1) = c1 := by
      rw [hB_val]; ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; simp [B_mat]
    calc Matrix.mulVec C.1 (Pi.single 0 1) = Matrix.mulVec (B⁻¹).1 (Matrix.mulVec Y.1 (Matrix.mulVec B.1 (Pi.single 0 1))) := by
          simp only [C, mul_assoc, Units.val_mul, ← Matrix.mulVec_mulVec]
      _ = Matrix.mulVec (B⁻¹).1 c1 := by rw [hB0]
      _ = Matrix.mulVec (B⁻¹).1 (Matrix.mulVec B.1 (Pi.single 1 1)) := by rw [hB1]
      _ = Matrix.mulVec ((B⁻¹ * B).1) (Pi.single 1 1) := by rw [Units.val_mul, Matrix.mulVec_mulVec]
      _ = Pi.single 1 1 := by rw [inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  have hcol1 : Matrix.mulVec C.1 (Pi.single 1 1) = Pi.single 2 1 := by
    have hB1 : Matrix.mulVec B.1 (Pi.single 1 1) = c1 := by
      rw [hB_val]; ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; simp [B_mat]
    have hB2 : Matrix.mulVec B.1 (Pi.single 2 1) = c2 := by
      rw [hB_val]; ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; simp [B_mat]
    calc Matrix.mulVec C.1 (Pi.single 1 1) = Matrix.mulVec (B⁻¹).1 (Matrix.mulVec Y.1 (Matrix.mulVec B.1 (Pi.single 1 1))) := by
          simp only [C, mul_assoc, Units.val_mul, ← Matrix.mulVec_mulVec]
      _ = Matrix.mulVec (B⁻¹).1 c2 := by
          rw [hB1]
          change Matrix.mulVec (B⁻¹).1 (Matrix.mulVec Y.1 (Matrix.mulVec Y.1 v0)) = _
          simp only [c2, sq, Units.val_mul, Matrix.mulVec_mulVec]
      _ = Matrix.mulVec (B⁻¹).1 (Matrix.mulVec B.1 (Pi.single 2 1)) := by rw [hB2]
      _ = Matrix.mulVec ((B⁻¹ * B).1) (Pi.single 2 1) := by rw [Units.val_mul, Matrix.mulVec_mulVec]
      _ = Pi.single 2 1 := by rw [inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  have hC_shape : C.1 = !![0, 0, C.1 0 2; 1, 0, C.1 1 2; 0, 1, C.1 2 2] := by
    ext i j
    fin_cases j
    · have := congrFun hcol0 i
      rw [Matrix.mulVec_single] at this
      fin_cases i <;> simpa using this
    · have := congrFun hcol1 i
      rw [Matrix.mulVec_single] at this
      fin_cases i <;> simpa using this
    · fin_cases i <;> rfl
  have hconj_pow : ∀ k : ℕ, (B⁻¹ * Y * B) ^ k = B⁻¹ * Y ^ k * B := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc (B⁻¹ * Y * B) ^ (k + 1) = (B⁻¹ * Y * B) ^ k * (B⁻¹ * Y * B) := pow_succ _ k
        _ = (B⁻¹ * Y ^ k * B) * (B⁻¹ * Y * B) := by rw [ih]
        _ = B⁻¹ * (Y ^ k * Y) * B := by simp only [mul_assoc, mul_inv_cancel_left]
        _ = B⁻¹ * Y ^ (k + 1) * B := by rw [pow_succ]
  have hC7 : C.1 ^ 7 = 1 := by
    have h : C ^ 7 = 1 := by
      calc C ^ 7 = B⁻¹ * Y ^ 7 * B := hconj_pow 7
        _ = 1 := by rw [hY7, mul_one, inv_mul_cancel]
    exact congrArg Units.val h
  have hC1 : C.1 ≠ 1 := by
    intro h1
    have hC_one : C = 1 := Units.ext h1
    have hY_one : Y = 1 := by
      calc Y = B * C * B⁻¹ := by simp [C, mul_assoc]
        _ = 1 := by rw [hC_one, mul_one, mul_inv_cancel]
    rw [hY_one, orderOf_one] at hY
    norm_num at hY
  let f0 : Fin 2 := ⟨(C.1 0 2).val, (C.1 0 2).val_lt⟩
  let f1 : Fin 2 := ⟨(C.1 1 2).val, (C.1 1 2).val_lt⟩
  let f2 : Fin 2 := ⟨(C.1 2 2).val, (C.1 2 2).val_lt⟩
  have hite_z2 : ∀ z : ZMod 2, (if (⟨z.val, z.val_lt⟩ : Fin 2) = 1 then (1 : ZMod 2) else 0) = z := by
    decide
  have hf0 := hite_z2 (C.1 0 2)
  have hf1 := hite_z2 (C.1 1 2)
  have hf2 := hite_z2 (C.1 2 2)
  have hC_ite : C.1 = !![0, 0, if f0 = 1 then (1 : ZMod 2) else 0;
      1, 0, if f1 = 1 then (1 : ZMod 2) else 0;
      0, 1, if f2 = 1 then (1 : ZMod 2) else 0] := by
    rw [hC_shape, hf0, hf1, hf2]
  rw [hC_ite] at hC7 hC1
  rcases companion_pow7 f0 f1 f2 hC7 hC1 with ⟨ha0, ha1, ha2⟩ | ⟨ha0, ha1, ha2⟩
  · left
    refine ⟨B, ?_⟩
    have hCX : C = X := Units.ext (by rw [hC_ite, ha0, ha1, ha2]; decide)
    calc Y = B * C * B⁻¹ := by simp [C, mul_assoc]
      _ = B * X * B⁻¹ := by rw [hCX]
  · right
    refine ⟨B, ?_⟩
    have hCX : C = X_inv := Units.ext (by rw [hC_ite, ha0, ha1, ha2]; decide)
    calc Y = B * C * B⁻¹ := by simp [C, mul_assoc]
      _ = B * X_inv * B⁻¹ := by rw [hCX]

lemma ord7_conj_X_or_invTranspX (Y : GL3) (hY : orderOf Y = 7) :
    (∃ c : GL3, Y = c * X * c⁻¹) ∨ (∃ c : GL3, Y = c * invTransp X * c⁻¹) := by
  have hinvT : orderOf (invTransp X) = 7 := by
    rw [invTransp.orderOf_eq, orderOf_X]
  rcases ord7_conj_X_or_Xinv (invTransp X) hinvT with ⟨c0, hc0⟩ | ⟨c0, hc0⟩
  · exfalso
    have htr : Matrix.trace (invTransp X).1 = Matrix.trace X.1 := by
      rw [hc0, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm]
      have : (c0⁻¹).1 * (c0.1 * X.1) = X.1 := by
        rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      rw [this]
    have hne : Matrix.trace (invTransp X).1 ≠ Matrix.trace X.1 := by
      change Matrix.trace (Matrix.transpose (X_mat ^ 6)) ≠ Matrix.trace X_mat
      decide
    exact hne htr
  · rcases ord7_conj_X_or_Xinv Y hY with h1 | ⟨c, hc⟩
    · left; exact h1
    · right
      refine ⟨c * c0⁻¹, ?_⟩
      have hXinv : X_inv = c0⁻¹ * invTransp X * c0 := by
        rw [hc0]; group
      rw [hc, hXinv]
      group

lemma involution_eq_one_add_vecMulVec (T : GL3) (hT : orderOf T = 2) :
    ∃ u v : Fin 3 → ZMod 2, u ≠ 0 ∧ v ≠ 0 ∧
      T.1 = 1 + Matrix.of (fun i k => u i * v k) := by
  let N : Matrix (Fin 3) (Fin 3) (ZMod 2) := T.1 + 1
  have hzadd : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  have hN_ne : N ≠ 0 := by
    intro h0
    have hT1 : T = 1 := Units.ext (by
      ext i j
      exact hzadd _ _ (congrFun (congrFun h0 i) j))
    rw [hT1, orderOf_one] at hT
    norm_num at hT
  have hN_sq : N * N = 0 := by
    have hT2u : T ^ 2 = 1 := by (conv_lhs => rhs; rw [← hT]); exact pow_orderOf_eq_one T
    have hT2 : T.1 * T.1 = 1 := by
      rw [← Units.val_mul, ← sq, hT2u]; rfl
    ext i j
    have hcalc : N * N = T.1 * T.1 + (T.1 + T.1) + 1 := by
      dsimp [N]; noncomm_ring
    rw [hcalc, hT2]
    have hadd0 : ∀ x : ZMod 2, x + x = 0 := by decide
    have h2 : T.1 + T.1 = 0 := by
      ext r c; exact hadd0 _
    rw [h2, add_zero]
    have h12 : (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) + 1 = 0 := by decide
    exact congrFun (congrFun h12 i) j
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, (fun i => N i j) ≠ 0 := by
    by_contra h
    push Not at h
    exact hN_ne (Matrix.ext fun i j => congrFun (h j) i)
  let u : Fin 3 → ZMod 2 := fun i => N i j
  have hcol_eq : ∀ k : Fin 3, (fun i => N i k) = 0 ∨ (fun i => N i k) = u := by
    intro k
    by_contra hk
    push Not at hk
    let w : Fin 3 → ZMod 2 := fun i => N i k
    have hu0 : u ≠ 0 := hj
    have hw0 : w ≠ 0 := hk.1
    have hwu : w ≠ u := hk.2
    have hNu : Matrix.mulVec N u = 0 := by
      have hu_s : u = Matrix.mulVec N (Pi.single j 1) := by
        ext i; simp [u, Matrix.mulVec_single]
      rw [hu_s, Matrix.mulVec_mulVec, hN_sq, Matrix.zero_mulVec]
    have hNw : Matrix.mulVec N w = 0 := by
      have hw_s : w = Matrix.mulVec N (Pi.single k 1) := by
        ext i; simp [w, Matrix.mulVec_single]
      rw [hw_s, Matrix.mulVec_mulVec, hN_sq, Matrix.zero_mulVec]
    let K : Finset (Fin 3 → ZMod 2) := {0, u, w, u + w}
    have huw_ne0 : u + w ≠ 0 := by
      intro h0
      apply hwu
      ext i
      exact (hzadd (u i) (w i) (congrFun h0 i)).symm
    have hz_add_eq : ∀ a b : ZMod 2, a + b = a → b = 0 := by decide
    have hz_add_eq2 : ∀ a b : ZMod 2, a + b = b → a = 0 := by decide
    have huw_neu : u + w ≠ u := by
      intro h0; apply hw0; ext i; exact hz_add_eq _ _ (congrFun h0 i)
    have huw_new : u + w ≠ w := by
      intro h0; apply hu0; ext i; exact hz_add_eq2 _ _ (congrFun h0 i)
    have hK_card : K.card = 4 := by
      dsimp [K]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [huw_new.symm]
      · simp [hwu.symm, huw_neu.symm]
      · simp [hu0.symm, hw0.symm, huw_ne0.symm]
    have hadd_self : ∀ z : Fin 3 → ZMod 2, z + z = 0 := by
      have h0 : ∀ t : ZMod 2, t + t = 0 := by decide
      intro z; ext i; exact h0 _
    have hz2 : ∀ x y : ZMod 2,
        x + (x + y) = y ∧ (x + y) + x = y ∧ (x + y) + y = x ∧ y + (x + y) = x := by decide
    have h1 : u + (u + w) = w := funext fun i => (hz2 _ _).1
    have h2 : (u + w) + u = w := funext fun i => (hz2 _ _).2.1
    have h3 : (u + w) + w = u := funext fun i => (hz2 _ _).2.2.1
    have h4 : w + (u + w) = u := funext fun i => (hz2 _ _).2.2.2
    have hK_add : ∀ a ∈ K, ∀ b ∈ K, a + b ∈ K := by
      intro a ha b hb
      simp only [K, Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
      rcases ha with rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl | rfl <;>
        simp [hadd_self, h1, h2, h3, h4, add_comm w u]
    have hK_lt : K ≠ Finset.univ := by
      intro hu
      have hc := congrArg Finset.card hu
      rw [hK_card, Finset.card_univ] at hc
      have hc8 : Fintype.card (Fin 3 → ZMod 2) = 8 := by simp
      omega
    obtain ⟨x, hx⟩ : ∃ x : Fin 3 → ZMod 2, x ∉ K := by
      by_contra h
      push Not at h
      exact hK_lt (Finset.eq_univ_iff_forall.mpr h)
    let xK := K.image (x + ·)
    have hxK_card : xK.card = 4 := by
      rw [Finset.card_image_of_injective _ (add_right_injective x), hK_card]
    have hdisj : Disjoint K xK := by
      rw [Finset.disjoint_left]
      intro y hyK hyxK
      rcases Finset.mem_image.mp hyxK with ⟨b, hbK, rfl⟩
      have hx_in : x ∈ K := by
        have := hK_add (x + b) hyK b hbK
        simpa [add_assoc, hadd_self b] using this
      exact hx hx_in
    have hunion : K ∪ xK = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint hdisj, hK_card, hxK_card]
      simp
    have hN_K : ∀ a ∈ K, Matrix.mulVec N a = 0 := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · simp
      · rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hNu
        · rcases Finset.mem_insert.mp ha with rfl | ha
          · exact hNw
          · rw [Finset.mem_singleton.mp ha, Matrix.mulVec_add, hNu, hNw, add_zero]
    have hN_const : ∀ y : Fin 3 → ZMod 2, y ∉ K → Matrix.mulVec N y = Matrix.mulVec N x := by
      intro y hy
      have hyu : y ∈ K ∪ xK := hunion ▸ Finset.mem_univ y
      rcases Finset.mem_union.mp hyu with h1 | h2
      · exact absurd h1 hy
      · rcases Finset.mem_image.mp h2 with ⟨b, hbK, rfl⟩
        rw [Matrix.mulVec_add, hN_K b hbK, add_zero]
    have hcol_j : Matrix.mulVec N (Pi.single j (1 : ZMod 2)) = u := by
      ext i; simp [u, Matrix.mulVec_single]
    have hcol_k : Matrix.mulVec N (Pi.single k (1 : ZMod 2)) = w := by
      ext i; simp [w, Matrix.mulVec_single]
    have huj : Pi.single j (1 : ZMod 2) ∉ K := by
      intro hmem
      have h0 := hN_K _ hmem
      rw [hcol_j] at h0
      exact hu0 h0
    have huk : Pi.single k (1 : ZMod 2) ∉ K := by
      intro hmem
      have h0 := hN_K _ hmem
      rw [hcol_k] at h0
      exact hw0 h0
    have hu_eq : u = Matrix.mulVec N x := by
      rw [← hcol_j]; exact hN_const (Pi.single j 1) huj
    have hw_eq : w = Matrix.mulVec N x := by
      rw [← hcol_k]; exact hN_const (Pi.single k 1) huk
    exact hwu (hw_eq.trans hu_eq.symm)
  let v : Fin 3 → ZMod 2 := fun k => if (fun i => N i k) = 0 then 0 else 1
  have hv0 : v ≠ 0 := by
    intro h0
    have hjk := congrFun h0 j
    simp [v, hj] at hjk
  refine ⟨u, v, hj, hv0, ?_⟩
  have hN_eq : N = Matrix.of (fun i k => u i * v k) := by
    ext i k
    rcases hcol_eq k with hk | hk
    · simp [v, hk, congrFun hk i]
    · have hk_ne : (fun i => N i k) ≠ 0 := hk ▸ hj
      simp [v, hk_ne, congrFun hk i]
  have hsub_add : ∀ x y : ZMod 2, x = y + (x + y) := by decide
  have hT_eq : T.1 = 1 + N := by
    ext i j
    exact hsub_add _ _
  rw [hT_eq, hN_eq]

def mkRank1 (bu bv : B3) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  1 + Matrix.of (fun i k => b3ToVec bu i * b3ToVec bv k)

lemma involution_class_of_X_sigs (T : GL3) (hT : orderOf T = 2)
    (h1 : orderOf (X * T) = 4) (h2 : orderOf (X ^ 2 * T) = 3) (h3 : orderOf (X ^ 3 * T) = 7) :
    ∃ k : Fin 7, T = X ^ k.val * T0 * (X ^ k.val)⁻¹ := by
  obtain ⟨u, v, hu, hv, hT_eq⟩ := involution_eq_one_add_vecMulVec T hT
  have hT2u : T ^ 2 = 1 := by (conv_lhs => rhs; rw [← hT]); exact pow_orderOf_eq_one T
  have hT2 : T.1 ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, hT2u]; rfl
  have hXT4u : (X * T) ^ 4 = 1 := by (conv_lhs => rhs; rw [← h1]); exact pow_orderOf_eq_one (X * T)
  have hXT4 : (X.1 * T.1) ^ 4 = 1 := by rw [← Units.val_mul, ← Units.val_pow_eq_pow_val, hXT4u]; rfl
  have hXT2 : (X.1 * T.1) ^ 2 ≠ 1 := by
    intro heq
    have hu2 : (X * T) ^ 2 = 1 := Units.ext (by simpa [Units.val_mul] using heq)
    have hd := orderOf_dvd_of_pow_eq_one hu2
    rw [h1] at hd
    norm_num at hd
  have hX2T3u : (X ^ 2 * T) ^ 3 = 1 := by (conv_lhs => rhs; rw [← h2]); exact pow_orderOf_eq_one (X ^ 2 * T)
  have hX2T3 : ((X ^ 2).1 * T.1) ^ 3 = 1 := by rw [← Units.val_mul, ← Units.val_pow_eq_pow_val, hX2T3u]; rfl
  have hX2T1 : ((X ^ 2).1 * T.1) ≠ 1 := by
    intro heq
    have hu1 : X ^ 2 * T = 1 := Units.ext (by simpa [Units.val_mul] using heq)
    rw [hu1, orderOf_one] at h2
    norm_num at h2
  have hX3T7u : (X ^ 3 * T) ^ 7 = 1 := by (conv_lhs => rhs; rw [← h3]); exact pow_orderOf_eq_one (X ^ 3 * T)
  have hX3T7 : ((X ^ 3).1 * T.1) ^ 7 = 1 := by rw [← Units.val_mul, ← Units.val_pow_eq_pow_val, hX3T7u]; rfl
  have hX3T1 : ((X ^ 3).1 * T.1) ≠ 1 := by
    intro heq
    have hu1 : X ^ 3 * T = 1 := Units.ext (by simpa [Units.val_mul] using heq)
    rw [hu1, orderOf_one] at h3
    norm_num at h3
  let _ : DecidableEq (Matrix (Fin 3) (Fin 3) (ZMod 2)) :=
    fun A B => decidable_of_iff
      (A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 0 2 = B 0 2 ∧
       A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 ∧ A 1 2 = B 1 2 ∧
       A 2 0 = B 2 0 ∧ A 2 1 = B 2 1 ∧ A 2 2 = B 2 2)
      ⟨fun h => Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [h],
       fun h => by subst h; simp⟩
  have hcheck : ∀ bu bv : B3,
      bu ≠ (false, false, false) → bv ≠ (false, false, false) →
      (mkRank1 bu bv) ^ 2 = 1 →
      (X_mat * mkRank1 bu bv) ^ 4 = 1 → (X_mat * mkRank1 bu bv) ^ 2 ≠ 1 →
      (X_mat ^ 2 * mkRank1 bu bv) ^ 3 = 1 → X_mat ^ 2 * mkRank1 bu bv ≠ 1 →
      (X_mat ^ 3 * mkRank1 bu bv) ^ 7 = 1 → X_mat ^ 3 * mkRank1 bu bv ≠ 1 →
      ∃ k : Fin 7, mkRank1 bu bv = X_mat ^ k.val * T0_mat * X_mat ^ (7 - k.val) := by
    decide
  let bu := vecToB3 u
  let bv := vecToB3 v
  have hbu : b3ToVec bu = u := vecEquivB3.left_inv u
  have hbv : b3ToVec bv = v := vecEquivB3.left_inv v
  have hT_mk : T.1 = mkRank1 bu bv := by rw [hT_eq, mkRank1, hbu, hbv]
  have hX_val : X.1 = X_mat := rfl
  have hX2_val : (X ^ 2).1 = X_mat ^ 2 := by simp [sq, X, X_mat]
  have hX3_val : (X ^ 3).1 = X_mat ^ 3 := by simp [pow_succ, X, X_mat]
  rw [hT_mk] at hT2 hXT4 hXT2 hX2T3 hX2T1 hX3T7 hX3T1
  rw [hX_val] at hXT4 hXT2
  rw [hX2_val] at hX2T3 hX2T1
  rw [hX3_val] at hX3T7 hX3T1
  have hu' : bu ≠ (false, false, false) := fun h => hu (by rw [← hbu, h]; decide)
  have hv' : bv ≠ (false, false, false) := fun h => hv (by rw [← hbv, h]; decide)
  obtain ⟨k, hk⟩ := hcheck bu bv hu' hv' hT2 hXT4 hXT2 hX2T3 hX2T1 hX3T7 hX3T1
  refine ⟨k, Units.ext ?_⟩
  have hinv_u : (X ^ k.val)⁻¹ = ⟨X_mat ^ (7 - k.val), X_mat ^ k.val,
      by rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt k.2)]; decide,
      by rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt k.2)]; decide⟩ := by
    apply inv_eq_of_mul_eq_one_right
    apply Units.ext
    change (X ^ k.val).1 * X_mat ^ (7 - k.val) = 1
    rw [Units.val_pow_eq_pow_val, hX_val, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt k.2)]
    decide
  have hT0_val : T0.1 = T0_mat := rfl
  rw [hT_mk, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, hX_val, hT0_val, hinv_u]
  exact hk

lemma mulAut_GL3_index_two : (MulAut.conj : GL3 →* MulAut GL3).range.index = 2 := by
  let S : Subgroup (MulAut GL3) := (MulAut.conj : GL3 →* MulAut GL3).range
  have hnot : invTransp ∉ S := by
    rintro ⟨c, hc⟩
    have hcX : invTransp X = c * X * c⁻¹ := by
      have h := congrArg (fun f : MulAut GL3 => f X) hc
      simpa [MulAut.conj_apply] using h.symm
    have htr : Matrix.trace (invTransp X).1 = Matrix.trace X.1 := by
      rw [hcX, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm]
      have : (c⁻¹).1 * (c.1 * X.1) = X.1 := by
        rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      rw [this]
    have hne : Matrix.trace (invTransp X).1 ≠ Matrix.trace X.1 := by
      change Matrix.trace (Matrix.transpose (X_mat ^ 6)) ≠ Matrix.trace X_mat
      decide
    exact hne htr
  have hcov : ∀ φ : MulAut GL3, φ ∈ S ∨ invTransp * φ ∈ S := by
    intro φ
    have hordφX : orderOf (φ X) = 7 := by rw [φ.orderOf_eq, orderOf_X]
    rcases ord7_conj_X_or_invTranspX (φ X) hordφX with ⟨c, hc⟩ | ⟨c, hc⟩
    · left
      let ψ : MulAut GL3 := MulAut.conj c⁻¹ * φ
      have hψX : ψ X = X := by
        change (MulAut.conj c⁻¹) (φ X) = X
        rw [hc, MulAut.conj_apply]
        group
      have hψT0 := involution_class_of_X_sigs (ψ T0)
        (by rw [ψ.orderOf_eq, orderOf_T0])
        (by rw [← hψX, ← map_mul, ψ.orderOf_eq, orderOf_XT0])
        (by rw [← hψX, ← map_pow, ← map_mul, ψ.orderOf_eq, orderOf_X2T0])
        (by rw [← hψX, ← map_pow, ← map_mul, ψ.orderOf_eq, orderOf_X3T0])
      rcases hψT0 with ⟨k, hk⟩
      have hfix_all : MulAut.conj (X ^ k.val)⁻¹ * ψ = 1 := by
        apply MulEquiv.ext
        intro g
        have hg : g ∈ Subgroup.closure ({X, T0} : Set GL3) :=
          closure_X_T0_eq_top ▸ Subgroup.mem_top g
        induction hg using Subgroup.closure_induction with
        | mem y hy =>
          rcases hy with rfl | rfl
          · change (MulAut.conj (X ^ k.val)⁻¹) (ψ X) = X
            rw [hψX, MulAut.conj_apply, inv_inv]
            have hcm : X * X ^ k.val = X ^ k.val * X := Commute.pow_right rfl k.val
            rw [mul_assoc, hcm, ← mul_assoc, inv_mul_cancel, one_mul]
          · change (MulAut.conj (X ^ k.val)⁻¹) (ψ T0) = T0
            rw [hk, MulAut.conj_apply]
            group
        | one => simp
        | mul a b _ _ ha hb => rw [map_mul, ha, hb]; simp
        | inv a _ ha => rw [map_inv, ha]; simp
      have hφ_eq : φ = MulAut.conj (c * X ^ k.val) := by
        have hψ_eq : ψ = MulAut.conj (X ^ k.val) := by
          have := congrArg (MulAut.conj (X ^ k.val) * ·) hfix_all
          simpa [← mul_assoc] using this
        have h2 : φ = MulAut.conj c * ψ := by
          dsimp [ψ]
          simp [← mul_assoc]
        rw [h2, hψ_eq, ← map_mul]
      exact ⟨c * X ^ k.val, hφ_eq.symm⟩
    · right
      let ψ : MulAut GL3 := MulAut.conj (invTransp c⁻¹) * (invTransp * φ)
      have hψX : ψ X = X := by
        have hinv2 : invTransp (invTransp X) = X := invTransp.symm_apply_apply X
        have h1 : invTransp (c * invTransp X * c⁻¹) = invTransp c * X * (invTransp c)⁻¹ := by
          rw [map_mul, map_mul, map_inv, hinv2]
        change (MulAut.conj (invTransp c⁻¹)) (invTransp (φ X)) = X
        rw [hc, h1, MulAut.conj_apply, map_inv]
        group
      have hψT0 := involution_class_of_X_sigs (ψ T0)
        (by rw [ψ.orderOf_eq, orderOf_T0])
        (by rw [← hψX, ← map_mul, ψ.orderOf_eq, orderOf_XT0])
        (by rw [← hψX, ← map_pow, ← map_mul, ψ.orderOf_eq, orderOf_X2T0])
        (by rw [← hψX, ← map_pow, ← map_mul, ψ.orderOf_eq, orderOf_X3T0])
      rcases hψT0 with ⟨k, hk⟩
      have hfix_all : MulAut.conj (X ^ k.val)⁻¹ * ψ = 1 := by
        apply MulEquiv.ext
        intro g
        have hg : g ∈ Subgroup.closure ({X, T0} : Set GL3) :=
          closure_X_T0_eq_top ▸ Subgroup.mem_top g
        induction hg using Subgroup.closure_induction with
        | mem y hy =>
          rcases hy with rfl | rfl
          · change (MulAut.conj (X ^ k.val)⁻¹) (ψ X) = X
            rw [hψX, MulAut.conj_apply, inv_inv]
            have hcm : X * X ^ k.val = X ^ k.val * X := Commute.pow_right rfl k.val
            rw [mul_assoc, hcm, ← mul_assoc, inv_mul_cancel, one_mul]
          · change (MulAut.conj (X ^ k.val)⁻¹) (ψ T0) = T0
            rw [hk, MulAut.conj_apply]
            group
        | one => simp
        | mul a b _ _ ha hb => rw [map_mul, ha, hb]; simp
        | inv a _ ha => rw [map_inv, ha]; simp
      have hφ_eq : invTransp * φ = MulAut.conj (invTransp c * X ^ k.val) := by
        have hψ_eq : ψ = MulAut.conj (X ^ k.val) := by
          have := congrArg (MulAut.conj (X ^ k.val) * ·) hfix_all
          simpa [← mul_assoc] using this
        have h2 : invTransp * φ = MulAut.conj (invTransp c) * ψ := by
          dsimp [ψ]
          simp [← mul_assoc]
        rw [h2, hψ_eq, ← map_mul]
      exact ⟨invTransp c * X ^ k.val, hφ_eq.symm⟩
  have : S.Normal := ⟨fun _ ⟨g, hg⟩ φ => ⟨φ g, by
    apply MulEquiv.ext
    intro x
    rw [← hg]
    simp [MulAut.conj_apply]⟩⟩
  have : Finite (MulAut GL3) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype (MulAut GL3) := Fintype.ofFinite (MulAut GL3)
  let _ : Fintype (MulAut GL3 ⧸ S) := Fintype.ofFinite (MulAut GL3 ⧸ S)
  let _ : DecidableEq (MulAut GL3 ⧸ S) := Classical.decEq (MulAut GL3 ⧸ S)
  have hcard : Fintype.card (MulAut GL3 ⧸ S) = 2 := by
    have hinv2 : invTransp * invTransp = 1 := by
      apply MulEquiv.ext
      intro g
      change invTransp (invTransp g) = g
      exact invTransp.symm_apply_apply g
    have hne : (1 : MulAut GL3 ⧸ S) ≠ QuotientGroup.mk invTransp := by
      intro h
      apply hnot
      rw [← QuotientGroup.eq_one_iff]
      exact h.symm
    have h2 : ({1, QuotientGroup.mk invTransp} : Finset (MulAut GL3 ⧸ S)) = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro q
      obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective q
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hcov φ with h | h
      · left; rw [QuotientGroup.eq_one_iff]; exact h
      · right
        have hq1 : (QuotientGroup.mk invTransp : MulAut GL3 ⧸ S)⁻¹ * QuotientGroup.mk φ = 1 := by
          change QuotientGroup.mk (invTransp⁻¹ * φ) = 1
          rw [QuotientGroup.eq_one_iff, inv_eq_of_mul_eq_one_right hinv2]
          exact h
        exact (eq_of_inv_mul_eq_one hq1).symm
    rw [← Finset.card_univ, ← h2, Finset.card_pair hne]
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  exact hcard

end Oeisa364917M3


namespace Oeisa364917M4

abbrev GL4 := Matrix.GeneralLinearGroup (Fin 4) (ZMod 2)
abbrev A8 := alternatingGroup (Fin 8)

lemma zmod2_ne_one {x : ZMod 2} (hx : x ≠ 1) : x = 0 := by
  fin_cases x
  · rfl
  · exact absurd rfl hx

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

lemma zmod2_add_eq_sub (x y : ZMod 2) : x + y = x - y := by
  fin_cases x <;> fin_cases y <;> decide

def pairIdx : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

def wedgeMat (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of fun i j =>
    let p := pairIdx i
    let q := pairIdx j
    M p.1 q.1 * M p.2 q.2 + M p.1 q.2 * M p.2 q.1

lemma wedgeMat_one : wedgeMat 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

lemma cauchy_binet_4 (A B : Matrix (Fin 4) (Fin 4) (ZMod 2)) (a b c d : Fin 4) :
    (A * B) a c * (A * B) b d - (A * B) a d * (A * B) b c =
      ∑ k : Fin 6,
        (A a (pairIdx k).1 * A b (pairIdx k).2 - A a (pairIdx k).2 * A b (pairIdx k).1) *
        (B (pairIdx k).1 c * B (pairIdx k).2 d - B (pairIdx k).1 d * B (pairIdx k).2 c) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_six, pairIdx]
  ring

lemma wedgeMat_mul (A B : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    wedgeMat (A * B) = wedgeMat A * wedgeMat B := by
  ext i j
  simp only [wedgeMat, Matrix.of_apply, Matrix.mul_apply, zmod2_add_eq_sub]
  exact cauchy_binet_4 A B (pairIdx i).1 (pairIdx i).2 (pairIdx j).1 (pairIdx j).2

lemma wedgeMat_inv_left (g : GL4) : wedgeMat (g⁻¹).1 * wedgeMat g.1 = 1 := by
  rw [← wedgeMat_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, wedgeMat_one]

lemma wedgeMat_inv_right (g : GL4) : wedgeMat g.1 * wedgeMat (g⁻¹).1 = 1 := by
  rw [← wedgeMat_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, wedgeMat_one]

def wedge2 : GL4 →* Matrix.GeneralLinearGroup (Fin 6) (ZMod 2) where
  toFun g := ⟨wedgeMat g.1, wedgeMat (g⁻¹).1, wedgeMat_inv_right g, wedgeMat_inv_left g⟩
  map_one' := Units.ext wedgeMat_one
  map_mul' a b := Units.ext (wedgeMat_mul a.1 b.1)

def maskBit (m : Fin 64) (i : Fin 6) : Bool :=
  ((m.val >>> i.val) &&& 1) == 1

def maskToVec (m : Fin 64) : Fin 6 → ZMod 2 :=
  fun i => if maskBit m i then 1 else 0

def vecToMask (v : Fin 6 → ZMod 2) : Fin 64 :=
  ⟨(if v 0 = 1 then 1 else 0) + (if v 1 = 1 then 2 else 0) + (if v 2 = 1 then 4 else 0) +
   (if v 3 = 1 then 8 else 0) + (if v 4 = 1 then 16 else 0) + (if v 5 = 1 then 32 else 0), by
    have h0 : (if v 0 = 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have h1 : (if v 1 = 1 then 2 else 0) ≤ 2 := by split_ifs <;> omega
    have h2 : (if v 2 = 1 then 4 else 0) ≤ 4 := by split_ifs <;> omega
    have h3 : (if v 3 = 1 then 8 else 0) ≤ 8 := by split_ifs <;> omega
    have h4 : (if v 4 = 1 then 16 else 0) ≤ 16 := by split_ifs <;> omega
    have h5 : (if v 5 = 1 then 32 else 0) ≤ 32 := by split_ifs <;> omega
    omega⟩

lemma vecToMask_maskToVec (m : Fin 64) : vecToMask (maskToVec m) = m := by
  revert m
  decide

lemma maskToVec_vecToMask (v : Fin 6 → ZMod 2) : maskToVec (vecToMask v) = v := by
  have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hz (v 0) with h0 | h0 <;> rcases hz (v 1) with h1 | h1 <;>
  rcases hz (v 2) with h2 | h2 <;> rcases hz (v 3) with h3 | h3 <;>
  rcases hz (v 4) with h4 | h4 <;> rcases hz (v 5) with h5 | h5 <;>
  · ext i
    fin_cases i <;> simp [vecToMask, maskToVec, maskBit, h0, h1, h2, h3, h4, h5]

def mulMask (W : Matrix (Fin 6) (Fin 6) (ZMod 2)) (m : Fin 64) : Fin 64 :=
  vecToMask (W.mulVec (maskToVec m))

lemma mulMask_one (m : Fin 64) : mulMask 1 m = m := by
  simp only [mulMask, Matrix.one_mulVec, vecToMask_maskToVec]

lemma mulMask_mul (W1 W2 : Matrix (Fin 6) (Fin 6) (ZMod 2)) (m : Fin 64) :
    mulMask (W1 * W2) m = mulMask W1 (mulMask W2 m) := by
  simp only [mulMask, maskToVec_vecToMask, Matrix.mulVec_mulVec]

def starMasks : Fin 8 → Finset (Fin 64)
  | 0 => {12, 26, 54, 57, 37, 43, 23}
  | 1 => {12, 58, 22, 41, 53, 27, 39}
  | 2 => {44, 26, 22, 49, 13, 35, 63}
  | 3 => {44, 58, 54, 33, 29, 19, 15}
  | 4 => {28, 18, 46, 57, 53, 35, 15}
  | 5 => {28, 50, 14, 41, 37, 19, 63}
  | 6 => {60, 18, 14, 49, 29, 43, 39}
  | 7 => {60, 50, 46, 33, 13, 27, 23}

lemma starMasks_injective : Function.Injective starMasks := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

def transv4Mat (i j : Fin 4) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  1 + Matrix.single i j 1

lemma transv4Mat_sq (i j : Fin 4) (hij : i ≠ j) : transv4Mat i j * transv4Mat i j = 1 := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | (dsimp [transv4Mat]; decide)

def transv4 (i j : Fin 4) (hij : i ≠ j) : GL4 :=
  ⟨transv4Mat i j, transv4Mat i j, transv4Mat_sq i j hij, transv4Mat_sq i j hij⟩

lemma transv4_mul_apply (i j : Fin 4) (hij : i ≠ j) (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) (r c : Fin 4) :
    ((transv4 i j hij).1 * M) r c = if r = i then M i c + M j c else M r c := by
  change ((1 + Matrix.single i j (1 : ZMod 2)) * M) r c = _
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
  by_cases hri : r = i
  · subst hri
    rw [Fin.sum_univ_four, if_pos rfl]
    fin_cases r <;> fin_cases j <;> first | exact absurd rfl hij | simp
  · have hrow : (∑ x : Fin 4, Matrix.single i j (1 : ZMod 2) r x * M x c) = 0 := by
      refine Finset.sum_eq_zero (fun x _ => ?_)
      simp [Ne.symm hri]
    rw [hrow, if_neg hri, add_zero]

lemma gl4_pivot_exists (M : GL4) (c : Fin 4)
    (hcol : ∀ i j : Fin 4, j < c → M.1 i j = if i = j then 1 else 0) :
    ∃ r : Fin 4, c ≤ r ∧ M.1 r c = 1 := by
  by_contra h
  push Not at h
  have hr0 : ∀ r : Fin 4, c ≤ r → M.1 r c = 0 := fun r hr => zmod2_ne_one (h r hr)
  let v : Fin 4 → ZMod 2 := fun j => if j < c then M.1 j c else if j = c then 1 else 0
  have hv_zero : M.1.mulVec v = 0 := by
    ext r
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hsum : (∑ j : Fin 4, M.1 r j * v j) =
        (∑ j : Fin 4, if j < c then M.1 r j * M.1 j c else 0) + M.1 r c := by
      have hterm : ∀ j : Fin 4, M.1 r j * v j =
          (if j < c then M.1 r j * M.1 j c else 0) + (if j = c then M.1 r c else 0) := by
        intro j
        dsimp [v]
        by_cases hj1 : j < c
        · by_cases hj2 : j = c
          · subst hj2; exact absurd hj1 (lt_irrefl _)
          · simp [hj1, hj2]
        · by_cases hj2 : j = c
          · subst hj2; simp
          · simp [hj1, hj2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hsum]
    have hpre : (∑ j : Fin 4, if j < c then M.1 r j * M.1 j c else 0) =
        if r < c then M.1 r c else 0 := by
      have hsub : ∀ j : Fin 4, (if j < c then M.1 r j * M.1 j c else 0) =
          if r = j ∧ j < c then M.1 r c else 0 := by
        intro j
        by_cases hj : j < c
        · rw [if_pos hj, hcol r j hj]
          by_cases hrj : r = j
          · subst hrj; simp [hj]
          · simp [hrj]
        · rw [if_neg hj, if_neg (fun h => hj h.2)]
      simp_rw [hsub]
      by_cases hrc : r < c
      · rw [if_pos hrc, Finset.sum_eq_single r]
        · simp [hrc]
        · intro j _ hjr; simp [Ne.symm hjr]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · rw [if_neg hrc, Finset.sum_eq_zero]
        intro j _
        split_ifs with h1
        · exact absurd (h1.1 ▸ h1.2) hrc
        · rfl
    rw [hpre]
    by_cases hrc : r < c
    · rw [if_pos hrc]; exact zmod2_add_self _
    · rw [if_neg hrc, zero_add]; exact hr0 r (Nat.le_of_not_lt hrc)
  have hv0 : v = 0 := by
    calc v = ((M⁻¹ * M).1).mulVec v := by rw [inv_mul_cancel]; simp
      _ = (M⁻¹).1.mulVec (M.1.mulVec v) := by rw [Units.val_mul, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hv_zero, Matrix.mulVec_zero]
  have hvc : v c = 1 := by simp [v]
  rw [hv0, Pi.zero_apply] at hvc
  revert hvc
  decide

lemma closure_transv4_eq_top :
    Subgroup.closure { g : GL4 | ∃ (i j : Fin 4) (hij : i ≠ j), g = transv4 i j hij } = ⊤ := by
  let S := Subgroup.closure { g : GL4 | ∃ (i j : Fin 4) (hij : i ≠ j), g = transv4 i j hij }
  have hmem : ∀ i j (hij : i ≠ j), transv4 i j hij ∈ S :=
    fun i j hij => Subgroup.subset_closure ⟨i, j, hij, rfl⟩
  have hclear : ∀ (r i c : Fin 4) (hri : r ≠ i) (M : GL4), M.1 i c = 1 →
      ∃ t ∈ S, (t * M).1 r c = 0 ∧
        (∀ r' ≠ r, ∀ c', (t * M).1 r' c' = M.1 r' c') ∧
        (∀ c', M.1 i c' = 0 → (t * M).1 r c' = M.1 r c') := by
    intro r i c hri M hi
    by_cases hrc : M.1 r c = 1
    · refine ⟨transv4 r i hri, hmem r i hri, ?_, ?_, ?_⟩
      · change ((transv4 r i hri).1 * M.1) r c = 0
        rw [transv4_mul_apply, if_pos rfl, hrc, hi]; decide
      · intro r' hr' c'
        change ((transv4 r i hri).1 * M.1) r' c' = M.1 r' c'
        rw [transv4_mul_apply, if_neg hr']
      · intro c' hic'
        change ((transv4 r i hri).1 * M.1) r c' = M.1 r c'
        rw [transv4_mul_apply, if_pos rfl, hic', add_zero]
    · exact ⟨1, S.one_mem, by simpa using zmod2_ne_one hrc,
        fun _ _ _ => by rw [one_mul], fun _ _ => by rw [one_mul]⟩
  have hcol_step : ∀ (c : Fin 4) (M : GL4),
      (∀ i j : Fin 4, j < c → M.1 i j = if i = j then 1 else 0) →
      ∃ p ∈ S, ∀ i j : Fin 4, j ≤ c → (p * M).1 i j = if i = j then 1 else 0 := by
    intro c M hpre
    obtain ⟨p0, hp0, hp0_diag⟩ : ∃ p0 ∈ S, (p0 * M).1 c c = 1 ∧
        ∀ i j : Fin 4, j < c → (p0 * M).1 i j = if i = j then 1 else 0 := by
      by_cases hcc : M.1 c c = 1
      · exact ⟨1, S.one_mem, by simpa using hcc, fun i j hj => by simpa using hpre i j hj⟩
      · have hcc0 : M.1 c c = 0 := zmod2_ne_one hcc
        obtain ⟨r, hcr, hrc1⟩ := gl4_pivot_exists M c hpre
        have hcr_ne : c ≠ r := fun h => hcc (h ▸ hrc1)
        refine ⟨transv4 c r hcr_ne, hmem c r hcr_ne, ?_, ?_⟩
        · change ((transv4 c r hcr_ne).1 * M.1) c c = 1
          rw [transv4_mul_apply, if_pos rfl, hcc0, hrc1]; decide
        · intro i j hj
          change ((transv4 c r hcr_ne).1 * M.1) i j = if i = j then 1 else 0
          rw [transv4_mul_apply]
          by_cases hic : i = c
          · subst hic
            rw [if_pos rfl, hpre i j hj, hpre r j hj, if_neg (Fin.ne_of_gt hj)]
            have hrj : r ≠ j := fun h => absurd hcr (by subst h; exact not_le_of_gt hj)
            rw [if_neg hrj]; decide
          · rw [if_neg hic, hpre i j hj]
    let M1 := p0 * M
    have hM1_cc : M1.1 c c = 1 := hp0_diag.1
    have hM1_pre : ∀ i j : Fin 4, j < c → M1.1 i j = if i = j then 1 else 0 := hp0_diag.2
    have hclear_fin : ∀ (s : Finset (Fin 4)), c ∉ s →
        ∃ q ∈ S, (q * M1).1 c c = 1 ∧
          (∀ i ∈ s, (q * M1).1 i c = 0) ∧
          (∀ i j : Fin 4, j < c → (q * M1).1 i j = if i = j then 1 else 0) := by
      intro s
      induction s using Finset.induction with
      | empty => intro _; exact ⟨1, S.one_mem, by simpa using hM1_cc, by simp, fun i j hj => by simpa using hM1_pre i j hj⟩
      | insert a s ha ih =>
        intro hca
        have hac : a ≠ c := fun h => hca (h ▸ Finset.mem_insert_self a s)
        have hcs : c ∉ s := fun h => hca (Finset.mem_insert_of_mem h)
        obtain ⟨q, hq, hqcc, hqs, hqpre⟩ := ih hcs
        obtain ⟨t, ht, htac, hto, htpre⟩ := hclear a c c hac (q * M1) hqcc
        refine ⟨t * q, S.mul_mem ht hq, ?_, ?_, ?_⟩
        · rw [mul_assoc, hto c hac.symm c]; exact hqcc
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | his
          · rw [mul_assoc]; exact htac
          · rw [mul_assoc, hto i (fun h => ha (h ▸ his)) c]; exact hqs i his
        · intro i j hj
          rw [mul_assoc]
          by_cases hia : i = a
          · subst hia
            rw [htpre j (by rw [hqpre c j hj, if_neg (Fin.ne_of_gt hj)])]
            exact hqpre i j hj
          · rw [hto i hia j]; exact hqpre i j hj
    obtain ⟨q, hq, hqcc, hqclear, hqpre⟩ := hclear_fin (Finset.univ.erase c) (Finset.notMem_erase c _)
    refine ⟨q * p0, S.mul_mem hq hp0, ?_⟩
    intro i j hj
    rw [mul_assoc]
    change (q * M1).1 i j = if i = j then 1 else 0
    rcases lt_or_eq_of_le hj with hlt | rfl
    · exact hqpre i j hlt
    · by_cases hic : i = j
      · subst hic; rw [if_pos rfl]; exact hqcc
      · rw [if_neg hic]; exact hqclear i (Finset.mem_erase.mpr ⟨hic, Finset.mem_univ i⟩)
  rw [eq_top_iff]
  intro g _
  obtain ⟨p0, hp0, h0⟩ := hcol_step 0 g (fun _ j hj => absurd hj (Nat.not_lt_zero _))
  obtain ⟨p1, hp1, h1⟩ := hcol_step 1 (p0 * g) (fun i j hj => h0 i j (Nat.le_of_lt_succ hj))
  obtain ⟨p2, hp2, h2⟩ := hcol_step 2 (p1 * (p0 * g)) (fun i j hj => h1 i j (Nat.le_of_lt_succ hj))
  obtain ⟨p3, hp3, h3⟩ := hcol_step 3 (p2 * (p1 * (p0 * g))) (fun i j hj => h2 i j (Nat.le_of_lt_succ hj))
  have hid : p3 * (p2 * (p1 * (p0 * g))) = 1 := by
    ext i j
    exact h3 i j (Fin.is_le j)
  have hprod : p3 * p2 * p1 * p0 ∈ S := S.mul_mem (S.mul_mem (S.mul_mem hp3 hp2) hp1) hp0
  have hg_eq : g = (p3 * p2 * p1 * p0)⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_right
    calc (p3 * p2 * p1 * p0) * g = p3 * (p2 * (p1 * (p0 * g))) := by simp only [mul_assoc]
      _ = 1 := hid
  rw [hg_eq]
  exact S.inv_mem hprod

def H4 : Subgroup GL4 where
  carrier := { g : GL4 | ∃ σ : A8, ∀ a : Fin 8,
    Finset.image (mulMask (wedgeMat g.1)) (starMasks a) = starMasks (σ.1 a) }
  one_mem' := ⟨1, fun a => by
    have hid : ∀ m ∈ starMasks a, mulMask (wedgeMat (1 : GL4).1) m = m := fun m _ => by
      rw [Units.val_one, wedgeMat_one, mulMask_one]
    rw [Finset.image_congr hid, Finset.image_id']
    rfl⟩
  mul_mem' := by
    rintro g1 g2 ⟨σ1, h1⟩ ⟨σ2, h2⟩
    refine ⟨σ1 * σ2, fun a => ?_⟩
    rw [Units.val_mul, wedgeMat_mul]
    have him : Finset.image (mulMask (wedgeMat g1.1 * wedgeMat g2.1)) (starMasks a) =
        Finset.image (mulMask (wedgeMat g1.1)) (Finset.image (mulMask (wedgeMat g2.1)) (starMasks a)) := by
      rw [Finset.image_image]
      refine Finset.image_congr fun m _ => mulMask_mul _ _ m
    rw [him, h2 a, h1 (σ2.1 a)]
    rfl
  inv_mem' := by
    rintro g ⟨σ, h⟩
    refine ⟨σ⁻¹, fun a => ?_⟩
    have hinv := h (σ⁻¹.1 a)
    have hmul := congrArg (Finset.image (mulMask (wedgeMat (g⁻¹).1))) hinv
    rw [Finset.image_image] at hmul
    have hfix : Finset.image (mulMask (wedgeMat (g⁻¹).1) ∘ mulMask (wedgeMat g.1)) (starMasks (σ⁻¹.1 a)) =
        starMasks (σ⁻¹.1 a) := by
      have hid : ∀ m ∈ starMasks (σ⁻¹.1 a),
          (mulMask (wedgeMat (g⁻¹).1) ∘ mulMask (wedgeMat g.1)) m = m := by
        intro m _
        change mulMask (wedgeMat (g⁻¹).1) (mulMask (wedgeMat g.1) m) = m
        rw [← mulMask_mul, wedgeMat_inv_left, mulMask_one]
      rw [Finset.image_congr hid, Finset.image_id']
    rw [hfix] at hmul
    have hsig : σ.1 (σ⁻¹.1 a) = a := by
      rw [← Equiv.Perm.mul_apply, ← Subgroup.coe_mul, mul_inv_cancel]; rfl
    rw [hsig] at hmul
    exact hmul.symm

def sw4 (a b c d e f g h : Fin 8) : Equiv.Perm (Fin 8) :=
  Equiv.swap a b * Equiv.swap c d * Equiv.swap e f * Equiv.swap g h

def transvPerm : Fin 4 → Fin 4 → Equiv.Perm (Fin 8)
  | 0, 1 => sw4 0 5 1 6 2 4 3 7
  | 0, 2 => sw4 0 7 1 2 3 5 4 6
  | 0, 3 => sw4 0 1 2 7 3 4 5 6
  | 1, 0 => sw4 0 4 1 5 2 6 3 7
  | 1, 2 => sw4 0 1 2 7 3 6 4 5
  | 1, 3 => sw4 0 2 1 7 3 5 4 6
  | 2, 0 => sw4 0 2 1 3 4 6 5 7
  | 2, 1 => sw4 0 1 2 3 4 7 5 6
  | 2, 3 => sw4 0 6 1 5 2 4 3 7
  | 3, 0 => sw4 0 1 2 3 4 5 6 7
  | 3, 1 => sw4 0 3 1 2 4 6 5 7
  | 3, 2 => sw4 0 5 1 4 2 6 3 7
  | _, _ => 1

lemma transv4_mem_H4 (i j : Fin 4) (hij : i ≠ j) : transv4 i j hij ∈ H4 := by
  have hc : ∀ (i j : Fin 4), i ≠ j →
      Equiv.Perm.sign (transvPerm i j) = 1 ∧
        ∀ a : Fin 8, Finset.image (mulMask (wedgeMat (transv4Mat i j))) (starMasks a) =
          starMasks (transvPerm i j a) := by
    decide
  obtain ⟨hsign, hact⟩ := hc i j hij
  exact ⟨⟨transvPerm i j, Equiv.Perm.mem_alternatingGroup.mpr hsign⟩, hact⟩

lemma H4_eq_top : H4 = ⊤ := by
  rw [eq_top_iff, ← closure_transv4_eq_top, Subgroup.closure_le]
  rintro g ⟨i, j, hij, rfl⟩
  exact transv4_mem_H4 i j hij

noncomputable def Φ_fun (g : GL4) : A8 :=
  Classical.choose (H4_eq_top ▸ Subgroup.mem_top g : g ∈ H4)

lemma Φ_spec (g : GL4) (a : Fin 8) :
    Finset.image (mulMask (wedgeMat g.1)) (starMasks a) = starMasks ((Φ_fun g).1 a) :=
  Classical.choose_spec (H4_eq_top ▸ Subgroup.mem_top g : g ∈ H4) a

lemma Φ_unique (g : GL4) (σ : A8)
    (hσ : ∀ a : Fin 8, Finset.image (mulMask (wedgeMat g.1)) (starMasks a) = starMasks (σ.1 a)) :
    Φ_fun g = σ := by
  apply Subtype.ext
  apply Equiv.ext
  intro a
  exact starMasks_injective ((Φ_spec g a).symm.trans (hσ a))

noncomputable def Φ : GL4 →* A8 where
  toFun := Φ_fun
  map_one' := Φ_unique 1 1 (fun a => by
    have hid : ∀ m ∈ starMasks a, mulMask (wedgeMat (1 : GL4).1) m = m := fun m _ => by
      rw [Units.val_one, wedgeMat_one, mulMask_one]
    rw [Finset.image_congr hid, Finset.image_id']
    rfl)
  map_mul' g1 g2 := Φ_unique (g1 * g2) (Φ_fun g1 * Φ_fun g2) (fun a => by
    rw [Units.val_mul, wedgeMat_mul]
    have him : Finset.image (mulMask (wedgeMat g1.1 * wedgeMat g2.1)) (starMasks a) =
        Finset.image (mulMask (wedgeMat g1.1)) (Finset.image (mulMask (wedgeMat g2.1)) (starMasks a)) := by
      rw [Finset.image_image]
      refine Finset.image_congr fun m _ => mulMask_mul _ _ m
    rw [him, Φ_spec g2 a, Φ_spec g1 ((Φ_fun g2).1 a)]
    rfl)

lemma det2_zero_kernel : ∀ a b c d x y : ZMod 2,
    a * d + b * c = 1 → x * b + y * a = 0 → x * d + y * c = 0 → x = 0 ∧ y = 0 := by
  decide

def pairOf : Fin 4 → Fin 4 → Fin 6
  | 0, 1 => 0 | 1, 0 => 0
  | 0, 2 => 1 | 2, 0 => 1
  | 0, 3 => 2 | 3, 0 => 2
  | 1, 2 => 3 | 2, 1 => 3
  | 1, 3 => 4 | 3, 1 => 4
  | 2, 3 => 5 | 3, 2 => 5
  | _, _ => 0

lemma pairIdx_pairOf (i j : Fin 4) (hij : i ≠ j) :
    pairIdx (pairOf i j) = (i, j) ∨ pairIdx (pairOf i j) = (j, i) := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | (dsimp [pairIdx, pairOf]; decide)

lemma pairOf_eq_iff (i j k l : Fin 4) (hij : i ≠ j) (hkl : k ≠ l) :
    pairOf i j = pairOf k l ↔ (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  revert i j k l hij hkl
  decide

lemma wedgeMat_eq_one_imp (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) (hW : wedgeMat M = 1) : M = 1 := by
  have hent : ∀ i j k l : Fin 4, i ≠ j → k ≠ l →
      M i k * M j l + M i l * M j k =
        if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then 1 else 0 := by
    intro i j k l hij hkl
    have hrow : M i k * M j l + M i l * M j k = (wedgeMat M) (pairOf i j) (pairOf k l) := by
      rcases pairIdx_pairOf i j hij with hr | hr <;> rcases pairIdx_pairOf k l hkl with hc | hc <;>
      · dsimp [wedgeMat]
        rw [hr, hc]
        try simp only [mul_comm, add_comm]
    rw [hrow, hW, Matrix.one_apply]
    simp only [pairOf_eq_iff i j k l hij hkl]
  have hd2_ex : ∀ c r : Fin 4, ∃ d2 : Fin 4, d2 ≠ c ∧ d2 ≠ r := by decide
  have hoff : ∀ r c : Fin 4, r ≠ c → M r c = 0 := by
    intro r c hrc
    obtain ⟨d2, hd2c, hd2r⟩ := hd2_ex c r
    have h1 := hent r d2 r d2 hd2r.symm hd2r.symm
    have h2 := hent r d2 c r hd2r.symm hrc.symm
    have h3 := hent r d2 c d2 hd2r.symm hd2c.symm
    have h1' : M r r * M d2 d2 + M d2 r * M r d2 = 1 := by
      simpa [hd2r, hd2r.symm, mul_comm] using h1
    have h2' : M r c * M d2 r + M d2 c * M r r = 0 := by
      have hc1 : ¬((r = c ∧ d2 = r) ∨ (r = r ∧ d2 = c)) := by
        rintro (⟨h, _⟩ | ⟨_, h⟩) <;> [exact hrc h; exact hd2c h]
      rw [if_neg hc1] at h2
      simpa [mul_comm] using h2
    have h3' : M r c * M d2 d2 + M d2 c * M r d2 = 0 := by
      have hc2 : ¬((r = c ∧ d2 = d2) ∨ (r = d2 ∧ d2 = c)) := by
        rintro (⟨h, _⟩ | ⟨_, h⟩) <;> [exact hrc h; exact hd2c h]
      rw [if_neg hc2] at h3
      simpa [mul_comm] using h3
    exact (det2_zero_kernel (M r r) (M d2 r) (M r d2) (M d2 d2) (M r c) (M d2 c) h1' h2' h3').1
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq]
    have hd_ex : ∀ c : Fin 4, ∃ d : Fin 4, d ≠ c := by decide
    obtain ⟨d, hdc⟩ := hd_ex i
    have h1 := hent i d i d hdc.symm hdc.symm
    have h1' : M i i * M d d + M i d * M d i = 1 := by simpa using h1
    rw [hoff i d hdc.symm, hoff d i hdc, mul_zero, add_zero] at h1'
    by_contra hne
    have h0 := zmod2_ne_one hne
    rw [h0, zero_mul] at h1'
    revert h1'; decide
  · rw [Matrix.one_apply_ne hij, hoff i j hij]

lemma basis_span_starMasks : ∀ k : Fin 6, ∃ b0 b1 b2 b3 b4 b5 : Bool,
    (Pi.single k (1 : ZMod 2) : Fin 6 → ZMod 2) =
      (if b0 then maskToVec 12 else 0) + (if b1 then maskToVec 26 else 0) +
      (if b2 then maskToVec 54 else 0) + (if b3 then maskToVec 57 else 0) +
      (if b4 then maskToVec 37 else 0) + (if b5 then maskToVec 43 else 0) := by
  decide

lemma Φ_injective : Function.Injective Φ := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have hfix_pair : ∀ a b : Fin 8, ∀ m : Fin 64,
      starMasks a ∩ starMasks b = {m} → mulMask (wedgeMat g.1) m = m := by
    intro a b m hab
    have ha : mulMask (wedgeMat g.1) m ∈ starMasks a := by
      have hspec := Φ_spec g a
      change Finset.image (mulMask (wedgeMat g.1)) (starMasks a) = starMasks (((Φ g).1) a) at hspec
      rw [hg] at hspec
      change Finset.image (mulMask (wedgeMat g.1)) (starMasks a) = starMasks a at hspec
      rw [← hspec]
      exact Finset.mem_image_of_mem _ (Finset.mem_of_mem_inter_left (hab ▸ Finset.mem_singleton_self m))
    have hb : mulMask (wedgeMat g.1) m ∈ starMasks b := by
      have hspec := Φ_spec g b
      change Finset.image (mulMask (wedgeMat g.1)) (starMasks b) = starMasks (((Φ g).1) b) at hspec
      rw [hg] at hspec
      change Finset.image (mulMask (wedgeMat g.1)) (starMasks b) = starMasks b at hspec
      rw [← hspec]
      exact Finset.mem_image_of_mem _ (Finset.mem_of_mem_inter_right (hab ▸ Finset.mem_singleton_self m))
    have hin : mulMask (wedgeMat g.1) m ∈ starMasks a ∩ starMasks b := Finset.mem_inter.mpr ⟨ha, hb⟩
    rw [hab, Finset.mem_singleton] at hin
    exact hin
  have hfix_vec : ∀ m ∈ ({12, 26, 54, 57, 37, 43} : Finset (Fin 64)),
      (wedgeMat g.1).mulVec (maskToVec m) = maskToVec m := by
    have hm12 : mulMask (wedgeMat g.1) 12 = 12 := hfix_pair 0 1 12 (by decide)
    have hm26 : mulMask (wedgeMat g.1) 26 = 26 := hfix_pair 0 2 26 (by decide)
    have hm54 : mulMask (wedgeMat g.1) 54 = 54 := hfix_pair 0 3 54 (by decide)
    have hm57 : mulMask (wedgeMat g.1) 57 = 57 := hfix_pair 0 4 57 (by decide)
    have hm37 : mulMask (wedgeMat g.1) 37 = 37 := hfix_pair 0 5 37 (by decide)
    have hm43 : mulMask (wedgeMat g.1) 43 = 43 := hfix_pair 0 6 43 (by decide)
    have toVec : ∀ m : Fin 64, mulMask (wedgeMat g.1) m = m →
        (wedgeMat g.1).mulVec (maskToVec m) = maskToVec m := by
      intro m hm
      calc (wedgeMat g.1).mulVec (maskToVec m)
          = maskToVec (vecToMask ((wedgeMat g.1).mulVec (maskToVec m))) := (maskToVec_vecToMask _).symm
        _ = maskToVec (mulMask (wedgeMat g.1) m) := rfl
        _ = maskToVec m := by rw [hm]
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact toVec 12 hm12
    · exact toVec 26 hm26
    · exact toVec 54 hm54
    · exact toVec 57 hm57
    · exact toVec 37 hm37
    · exact toVec 43 hm43
  have hW1 : wedgeMat g.1 = 1 := by
    ext i j
    obtain ⟨b0, b1, b2, b3, b4, b5, hj⟩ := basis_span_starMasks j
    have hmul_ite : ∀ (b : Bool) (v : Fin 6 → ZMod 2),
        (wedgeMat g.1).mulVec (if b then v else 0) = if b then (wedgeMat g.1).mulVec v else 0 := by
      intro b v; cases b <;> simp [Matrix.mulVec_zero]
    have hmv : (wedgeMat g.1).mulVec (Pi.single j 1) = Pi.single j 1 := by
      conv_lhs => rw [hj]
      simp only [Matrix.mulVec_add, hmul_ite]
      rw [hfix_vec 12 (by simp), hfix_vec 26 (by simp), hfix_vec 54 (by simp),
          hfix_vec 57 (by simp), hfix_vec 37 (by simp), hfix_vec 43 (by simp)]
      exact hj.symm
    have hi := congrFun hmv i
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at hi
    rw [hi, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  exact Units.ext (wedgeMat_eq_one_imp g.1 hW1)

def c3 (a b c : Fin 8) : Equiv.Perm (Fin 8) := Equiv.swap a b * Equiv.swap b c

lemma c3_eq_swap_left (a b c : Fin 8) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    c3 a b c = Equiv.swap a c * Equiv.swap a b := by
  ext x
  revert a b c x hab hac hbc
  decide

def c3A8 (a b c : Fin 8) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : A8 :=
  ⟨c3 a b c, by
    rw [c3_eq_swap_left a b c hab hac hbc]
    exact (Equiv.Perm.isThreeCycle_swap_mul_swap_same hac hab hbc.symm).mem_alternatingGroup⟩

def G2_mat : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![0, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, 1; 0, 0, 1, 0]
def G2_inv : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![1, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 1]
def G3_mat : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![1, 1, 0, 0; 1, 0, 0, 0; 1, 0, 0, 1; 0, 1, 1, 1]
def G3_inv : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![0, 1, 0, 0; 1, 1, 0, 0; 1, 0, 1, 1; 0, 1, 1, 0]
def G4_mat : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![0, 0, 1, 0; 1, 1, 0, 1; 1, 0, 1, 0; 0, 1, 1, 0]
def G4_inv : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![1, 0, 1, 0; 1, 0, 0, 1; 1, 0, 0, 0; 0, 1, 1, 1]
def G5_mat : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![1, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 1]
def G5_inv : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![0, 0, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0; 0, 1, 0, 0]
def G6_mat : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![0, 1, 1, 0; 0, 1, 0, 1; 1, 0, 1, 1; 0, 1, 0, 0]
def G6_inv : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![1, 1, 1, 0; 0, 0, 0, 1; 1, 0, 0, 1; 0, 1, 0, 1]
def G7_mat : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![1, 1, 1, 0; 1, 0, 0, 1; 0, 0, 0, 1; 0, 0, 1, 1]
def G7_inv : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![0, 1, 1, 0; 1, 1, 0, 1; 0, 0, 1, 1; 0, 0, 1, 0]

def G2 : GL4 := ⟨G2_mat, G2_inv, by decide, by decide⟩
def G3 : GL4 := ⟨G3_mat, G3_inv, by decide, by decide⟩
def G4 : GL4 := ⟨G4_mat, G4_inv, by decide, by decide⟩
def G5 : GL4 := ⟨G5_mat, G5_inv, by decide, by decide⟩
def G6 : GL4 := ⟨G6_mat, G6_inv, by decide, by decide⟩
def G7 : GL4 := ⟨G7_mat, G7_inv, by decide, by decide⟩

lemma Φ_G2 : Φ G2 = c3A8 0 1 2 (by decide) (by decide) (by decide) :=
  Φ_unique G2 _ (by decide)
lemma Φ_G3 : Φ G3 = c3A8 0 1 3 (by decide) (by decide) (by decide) :=
  Φ_unique G3 _ (by decide)
lemma Φ_G4 : Φ G4 = c3A8 0 1 4 (by decide) (by decide) (by decide) :=
  Φ_unique G4 _ (by decide)
lemma Φ_G5 : Φ G5 = c3A8 0 1 5 (by decide) (by decide) (by decide) :=
  Φ_unique G5 _ (by decide)
lemma Φ_G6 : Φ G6 = c3A8 0 1 6 (by decide) (by decide) (by decide) :=
  Φ_unique G6 _ (by decide)
lemma Φ_G7 : Φ G7 = c3A8 0 1 7 (by decide) (by decide) (by decide) :=
  Φ_unique G7 _ (by decide)

lemma c3_inv (a b c : Fin 8) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (c3 a b c)⁻¹ = c3 a c b := by
  apply Equiv.ext
  intro x
  rw [Equiv.Perm.inv_eq_iff_eq]
  change x = c3 a b c (c3 a c b x)
  revert a b c x hab hac hbc
  decide

lemma c3_rot (a b c : Fin 8) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    c3 a b c = c3 b c a := by
  ext x
  revert a b c x hab hac hbc
  decide

lemma perm_conj_swap (p : Equiv.Perm (Fin 8)) (u v : Fin 8) :
    p * Equiv.swap u v * p⁻¹ = Equiv.swap (p u) (p v) := by
  ext x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  have hpp : ∀ y : Fin 8, p (p⁻¹ y) = y := fun y => by
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl
  have hpp' : ∀ y : Fin 8, p⁻¹ (p y) = y := fun y => by
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl
  by_cases hx1 : p⁻¹ x = u
  · have hxu : x = p u := by rw [← hx1, hpp x]
    subst hxu
    rw [hx1, Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases hx2 : p⁻¹ x = v
    · have hxv : x = p v := by rw [← hx2, hpp x]
      subst hxv
      rw [hx2, Equiv.swap_apply_right, Equiv.swap_apply_right]
    · have hx1' : x ≠ p u := fun h => hx1 (by rw [h, hpp' u])
      have hx2' : x ≠ p v := fun h => hx2 (by rw [h, hpp' v])
      rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hx1' hx2', hpp x]

lemma c3_conj_by_c3 (a b c x y z : Fin 8) :
    (c3 x y z) * (c3 a b c) * (c3 x y z)⁻¹ =
      c3 (c3 x y z a) (c3 x y z b) (c3 x y z c) := by
  dsimp [c3]
  have h1 : ∀ u v : Fin 8, c3 x y z * Equiv.swap u v * (c3 x y z)⁻¹ =
      Equiv.swap (c3 x y z u) (c3 x y z v) := fun u v => perm_conj_swap _ u v
  calc c3 x y z * (Equiv.swap a b * Equiv.swap b c) * (c3 x y z)⁻¹
      = (c3 x y z * Equiv.swap a b * (c3 x y z)⁻¹) *
        (c3 x y z * Equiv.swap b c * (c3 x y z)⁻¹) := by group
    _ = Equiv.swap (c3 x y z a) (c3 x y z b) * Equiv.swap (c3 x y z b) (c3 x y z c) := by
        rw [h1 a b, h1 b c]

lemma isThreeCycle_eq_c3 (t : Equiv.Perm (Fin 8)) (ht : t.IsThreeCycle) :
    ∃ a b c : Fin 8, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ t = c3 a b c := by
  have hcard : t.support.card = 3 := ht.card_support
  have hne : t.support.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hne
  let b := t a
  let c := t b
  have hta : t a ≠ a := Equiv.Perm.mem_support.mp ha
  have hba : b ≠ a := hta
  have hcb : c ≠ b := fun h => hta (t.injective h)
  have ht3 : t ^ 3 = 1 := by
    have ho : orderOf t = 3 := ht.orderOf
    (conv_lhs => rhs; rw [← ho]); exact pow_orderOf_eq_one t
  have hca : c ≠ a := by
    intro h
    have h2 : t (t a) = a := h
    have h3 : (t ^ 3) a = a := by rw [ht3]; rfl
    have h3' : (t ^ 3) a = t a := by
      change t (t (t a)) = t a
      rw [h2]
    rw [h3'] at h3
    exact hta h3
  have hsub : ({a, b, c} : Finset (Fin 8)) ⊆ t.support := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact Equiv.Perm.mem_support.mpr hcb
    · rw [Equiv.Perm.mem_support]
      intro htc
      have h3 : (t ^ 3) a = a := by rw [ht3]; rfl
      change t (t (t a)) = a at h3
      change t (t (t a)) = t (t a) at htc
      rw [htc] at h3
      exact hca h3
  have hcard3 : ({a, b, c} : Finset (Fin 8)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hcb.symm]
    · simp [hba.symm, hca.symm]
  have hsupp : ({a, b, c} : Finset (Fin 8)) = t.support :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hc3a : c3 a b c a = b := by
    dsimp [c3]; rw [Equiv.swap_apply_of_ne_of_ne hba.symm hca.symm, Equiv.swap_apply_left]
  have hc3b : c3 a b c b = c := by
    dsimp [c3]; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hca hcb]
  have hc3c : c3 a b c c = a := by
    dsimp [c3]; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
  refine ⟨a, b, c, hba.symm, hca.symm, hcb.symm, ?_⟩
  ext x
  by_cases hxa : x = a
  · rw [hxa, hc3a]
  · by_cases hxb : x = b
    · rw [hxb, hc3b]
    · by_cases hxc : x = c
      · have htc : t c = a := by
          have h3 : (t ^ 3) a = a := by rw [ht3]; rfl
          exact h3
        rw [hxc, htc, hc3c]
      · have hxnot : x ∉ t.support := by
          rw [← hsupp]; simp [hxa, hxb, hxc]
        rw [Equiv.Perm.notMem_support.mp hxnot]
        dsimp [c3]
        rw [Equiv.swap_apply_of_ne_of_ne hxb hxc,
          Equiv.swap_apply_of_ne_of_ne hxa hxb]

lemma closure_c3_01k_eq_top :
    Subgroup.closure { g : A8 | ∃ (k : Fin 8) (hk0 : 0 ≠ k) (hk1 : 1 ≠ k),
      g = c3A8 0 1 k (by decide) hk0 hk1 } = ⊤ := by
  let S := Subgroup.closure { g : A8 | ∃ (k : Fin 8) (hk0 : 0 ≠ k) (hk1 : 1 ≠ k),
    g = c3A8 0 1 k (by decide) hk0 hk1 }
  have h01k : ∀ (k : Fin 8) (hk0 : 0 ≠ k) (hk1 : 1 ≠ k),
      c3A8 0 1 k (by decide) hk0 hk1 ∈ S :=
    fun k hk0 hk1 => Subgroup.subset_closure ⟨k, hk0, hk1, rfl⟩
  have h1ab : ∀ (a b : Fin 8) (ha0 : 0 ≠ a) (hb0 : 0 ≠ b) (ha1 : 1 ≠ a) (hb1 : 1 ≠ b) (hab : a ≠ b),
      c3A8 1 a b ha1 hb1 hab ∈ S := by
    intro a b ha0 hb0 ha1 hb1 hab
    have hfin : c3A8 1 a b ha1 hb1 hab =
        c3A8 0 1 b (by decide) hb0 hb1 * (c3A8 0 1 a (by decide) ha0 ha1)⁻¹ *
          (c3A8 0 1 b (by decide) hb0 hb1)⁻¹ := by
      apply Subtype.ext
      change c3 1 a b = c3 0 1 b * (c3 0 1 a)⁻¹ * (c3 0 1 b)⁻¹
      rw [c3_inv 0 1 a (by decide) ha0 ha1, c3_conj_by_c3]
      have hall : ∀ (a b : Fin 8), 0 ≠ a → 0 ≠ b → 1 ≠ a → 1 ≠ b → a ≠ b →
          c3 0 1 b 0 = 1 ∧ c3 0 1 b a = a ∧ c3 0 1 b 1 = b := by decide
      obtain ⟨e0, ea, eb1⟩ := hall a b ha0 hb0 ha1 hb1 hab
      rw [e0, ea, eb1]
    rw [hfin]
    exact S.mul_mem (S.mul_mem (h01k b hb0 hb1) (S.inv_mem (h01k a ha0 ha1)))
      (S.inv_mem (h01k b hb0 hb1))
  have h0ab : ∀ (a b : Fin 8) (ha0 : 0 ≠ a) (hb0 : 0 ≠ b) (ha1 : 1 ≠ a) (hb1 : 1 ≠ b) (hab : a ≠ b),
      c3A8 0 a b ha0 hb0 hab ∈ S := by
    intro a b ha0 hb0 ha1 hb1 hab
    have hc : c3A8 0 a b ha0 hb0 hab =
        ((c3A8 0 1 a (by decide) ha0 ha1) * (c3A8 1 a b ha1 hb1 hab) *
          (c3A8 0 1 a (by decide) ha0 ha1)⁻¹)⁻¹ := by
      apply Subtype.ext
      change c3 0 a b = (c3 0 1 a * c3 1 a b * (c3 0 1 a)⁻¹)⁻¹
      rw [c3_conj_by_c3]
      have hall : ∀ (a b : Fin 8), 0 ≠ a → 0 ≠ b → 1 ≠ a → 1 ≠ b → a ≠ b →
          c3 0 1 a 1 = a ∧ c3 0 1 a a = 0 ∧ c3 0 1 a b = b := by decide
      obtain ⟨e1, ea, eb⟩ := hall a b ha0 hb0 ha1 hb1 hab
      rw [e1, ea, eb, c3_inv a 0 b ha0.symm hab hb0, (c3_rot 0 a b ha0 hb0 hab).symm]
    rw [hc]
    exact S.inv_mem (S.mul_mem (S.mul_mem (h01k a ha0 ha1) (h1ab a b ha0 hb0 ha1 hb1 hab))
      (S.inv_mem (h01k a ha0 ha1)))
  have habc : ∀ (a b c : Fin 8) (ha0 : 0 ≠ a) (hb0 : 0 ≠ b) (hc0 : 0 ≠ c)
      (ha1 : 1 ≠ a) (hb1 : 1 ≠ b) (hc1 : 1 ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      c3A8 a b c hab hac hbc ∈ S := by
    intro a b c ha0 hb0 hc0 ha1 hb1 hc1 hab hac hbc
    have hc : c3A8 a b c hab hac hbc =
        c3A8 0 1 a (by decide) ha0 ha1 * c3A8 1 b c hb1 hc1 hbc *
          (c3A8 0 1 a (by decide) ha0 ha1)⁻¹ := by
      apply Subtype.ext
      change c3 a b c = c3 0 1 a * c3 1 b c * (c3 0 1 a)⁻¹
      rw [c3_conj_by_c3]
      have hall : ∀ (a b c : Fin 8), 0 ≠ a → 0 ≠ b → 0 ≠ c → 1 ≠ a → 1 ≠ b → 1 ≠ c →
          a ≠ b → a ≠ c → c3 0 1 a 1 = a ∧ c3 0 1 a b = b ∧ c3 0 1 a c = c := by decide
      obtain ⟨e1, eb, ec⟩ := hall a b c ha0 hb0 hc0 ha1 hb1 hc1 hab hac
      rw [e1, eb, ec]
    rw [hc]
    exact S.mul_mem (S.mul_mem (h01k a ha0 ha1) (h1ab b c hb0 hc0 hb1 hc1 hbc))
      (S.inv_mem (h01k a ha0 ha1))
  rw [eq_top_iff, ← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
  intro g hg
  obtain ⟨x, y, z, hxy, hxz, hyz, hgx⟩ := isThreeCycle_eq_c3 g.1 hg
  have hmem : ∀ u v w : Fin 8, ∀ (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w),
      c3A8 u v w huv huw hvw ∈ S := by
    intro u v w huv huw hvw
    have rot_mem : ∀ {p q r : Fin 8} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r),
        c3A8 p q r hpq hpr hqr ∈ S → c3A8 q r p hqr hpq.symm hpr.symm ∈ S := by
      intro p q r hpq hpr hqr h
      have heq : c3A8 q r p hqr hpq.symm hpr.symm = c3A8 p q r hpq hpr hqr :=
        Subtype.ext (c3_rot p q r hpq hpr hqr).symm
      rw [heq]; exact h
    have rot_mem2 : ∀ {p q r : Fin 8} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r),
        c3A8 p q r hpq hpr hqr ∈ S → c3A8 r p q hpr.symm hqr.symm hpq ∈ S := by
      intro p q r hpq hpr hqr h
      exact rot_mem hqr hpq.symm hpr.symm (rot_mem hpq hpr hqr h)
    by_cases hu0 : u = 0
    · subst hu0
      by_cases hv1 : v = 1
      · subst hv1; exact h01k w huw hvw
      · by_cases hw1 : w = 1
        · subst hw1
          have heq : c3A8 0 v 1 huv huw hvw = (c3A8 0 1 v huw huv hvw.symm)⁻¹ :=
            Subtype.ext (by change c3 0 v 1 = (c3 0 1 v)⁻¹; rw [c3_inv 0 1 v huw huv hvw.symm])
          rw [heq]; exact S.inv_mem (h01k v huv hvw.symm)
        · exact h0ab v w huv huw (Ne.symm hv1) (Ne.symm hw1) hvw
    · by_cases hv0 : v = 0
      · subst hv0
        apply rot_mem2 hvw huv.symm huw.symm
        by_cases hw1 : w = 1
        · subst hw1; exact h01k u huv.symm huw.symm
        · by_cases hu1 : u = 1
          · subst hu1
            rw [show ∀ h1 h2 h3, c3A8 0 w 1 h1 h2 h3 = (c3A8 0 1 w (by decide) hvw huw)⁻¹ from
              fun _ _ _ => Subtype.ext (by change c3 0 w 1 = (c3 0 1 w)⁻¹; rw [c3_inv 0 1 w (by decide) hvw huw])]
            exact S.inv_mem (h01k w hvw huw)
          · exact h0ab w u hvw huv.symm (Ne.symm hw1) (Ne.symm hu1) huw.symm
      · by_cases hw0 : w = 0
        · subst hw0
          apply rot_mem huw.symm hvw.symm huv
          by_cases hu1 : u = 1
          · subst hu1; exact h01k v hvw.symm huv
          · by_cases hv1 : v = 1
            · subst hv1
              rw [show ∀ h1 h2 h3, c3A8 0 u 1 h1 h2 h3 = (c3A8 0 1 u (by decide) huw.symm huv.symm)⁻¹ from
                fun _ _ _ => Subtype.ext (by change c3 0 u 1 = (c3 0 1 u)⁻¹; rw [c3_inv 0 1 u (by decide) huw.symm huv.symm])]
              exact S.inv_mem (h01k u huw.symm huv.symm)
            · exact h0ab u v huw.symm hvw.symm (Ne.symm hu1) (Ne.symm hv1) huv
        · by_cases hu1 : u = 1
          · subst hu1; exact h1ab v w (Ne.symm hv0) (Ne.symm hw0) huv huw hvw
          · by_cases hv1 : v = 1
            · subst hv1
              exact rot_mem2 hvw huv.symm huw.symm (h1ab w u (Ne.symm hw0) (Ne.symm hu0) hvw huv.symm huw.symm)
            · by_cases hw1 : w = 1
              · subst hw1
                exact rot_mem huw.symm hvw.symm huv (h1ab u v (Ne.symm hu0) (Ne.symm hv0) huw.symm hvw.symm huv)
              · exact habc u v w (Ne.symm hu0) (Ne.symm hv0) (Ne.symm hw0)
                  (Ne.symm hu1) (Ne.symm hv1) (Ne.symm hw1) huv huw hvw
  have hgeq : g = c3A8 x y z hxy hxz hyz := Subtype.ext hgx
  rw [hgeq]
  exact hmem x y z hxy hxz hyz

lemma Φ_surjective : Function.Surjective Φ := by
  rw [← MonoidHom.range_eq_top]
  rw [eq_top_iff, ← closure_c3_01k_eq_top, Subgroup.closure_le]
  rintro g ⟨k, hk0, hk1, rfl⟩
  fin_cases k
  · exact absurd rfl hk0
  · exact absurd rfl hk1
  · exact ⟨G2, Φ_G2⟩
  · exact ⟨G3, Φ_G3⟩
  · exact ⟨G4, Φ_G4⟩
  · exact ⟨G5, Φ_G5⟩
  · exact ⟨G6, Φ_G6⟩
  · exact ⟨G7, Φ_G7⟩

noncomputable def gl4EquivA8 : GL4 ≃* A8 :=
  MulEquiv.ofBijective Φ ⟨Φ_injective, Φ_surjective⟩

lemma card_GL4 : Nat.card GL4 = 20160 := by
  rw [Nat.card_congr gl4EquivA8.toEquiv, nat_card_alternatingGroup]
  norm_num

lemma center_A8 : Subgroup.center A8 = ⊥ :=
  alternatingGroup.center_eq_bot (by simp)

lemma closure_ord7_A8 : Subgroup.closure { g : A8 | orderOf g = 7 } = ⊤ := by
  let S := Subgroup.closure { g : A8 | orderOf g = 7 }
  let p1 : Equiv.Perm (Fin 8) := Equiv.ofBijective (fun i : Fin 8 => ![2, 1, 3, 4, 5, 6, 7, 0] i) (by decide)
  let p2 : Equiv.Perm (Fin 8) := Equiv.ofBijective (fun i : Fin 8 => ![0, 7, 1, 2, 3, 4, 5, 6] i) (by decide)
  have hp1_even : p1 ∈ A8 := by
    rw [Equiv.Perm.mem_alternatingGroup]; decide
  have hp2_even : p2 ∈ A8 := by
    rw [Equiv.Perm.mem_alternatingGroup]; decide
  let a1 : A8 := ⟨p1, hp1_even⟩
  let a2 : A8 := ⟨p2, hp2_even⟩
  have hp1_ord : orderOf p1 = 7 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by ext i; fin_cases i <;> rfl, ?_⟩
    intro m hm0 hm7
    interval_cases m <;> intro h <;> have h0 := congrArg (fun x : Equiv.Perm (Fin 8) => x 0) h <;>
      revert h0 <;> decide
  have hp2_ord : orderOf p2 = 7 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by ext i; fin_cases i <;> rfl, ?_⟩
    intro m hm0 hm7
    interval_cases m <;> intro h <;> have h0 := congrArg (fun x : Equiv.Perm (Fin 8) => x 1) h <;>
      revert h0 <;> decide
  have ho1 : orderOf a1 = 7 :=
    (orderOf_injective (alternatingGroup (Fin 8)).subtype Subtype.val_injective a1).symm.trans hp1_ord
  have ho2 : orderOf a2 = 7 :=
    (orderOf_injective (alternatingGroup (Fin 8)).subtype Subtype.val_injective a2).symm.trans hp2_ord
  have hp12 : p1 * p2 = (c3 0 1 2)⁻¹ := by
    ext i; fin_cases i <;> decide
  have hprod : a1 * a2 = (c3A8 0 1 2 (by decide) (by decide) (by decide))⁻¹ :=
    Subtype.ext hp12
  rw [eq_top_iff, ← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
  intro g hg
  have hconj := alternatingGroup.isThreeCycle_isConj (by simp : 5 ≤ Nat.card (Fin 8))
    (show (c3A8 0 1 2 (by decide) (by decide) (by decide) : Equiv.Perm (Fin 8)).IsThreeCycle by
      change (c3 0 1 2).IsThreeCycle
      rw [c3_eq_swap_left 0 1 2 (by decide) (by decide) (by decide)]
      exact Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)) hg
  obtain ⟨c, hc⟩ := hconj
  rw [SemiconjBy] at hc
  have hg_eq : g = (c : A8) * c3A8 0 1 2 (by decide) (by decide) (by decide) * (c : A8)⁻¹ :=
    eq_mul_inv_iff_mul_eq.mpr hc.symm
  have hc_ord : orderOf ((c : A8) * a1 * (c : A8)⁻¹) = 7 := by
    rw [← MulAut.conj_apply (c : A8), (MulAut.conj (c : A8)).orderOf_eq, ho1]
  have hc_ord2 : orderOf ((c : A8) * a2 * (c : A8)⁻¹) = 7 := by
    rw [← MulAut.conj_apply (c : A8), (MulAut.conj (c : A8)).orderOf_eq, ho2]
  have hmem_inv : ((c : A8) * c3A8 0 1 2 (by decide) (by decide) (by decide) * (c : A8)⁻¹)⁻¹ ∈ S := by
    have hmul : ((c : A8) * a1 * (c : A8)⁻¹) * ((c : A8) * a2 * (c : A8)⁻¹) =
        (c : A8) * (a1 * a2) * (c : A8)⁻¹ := by group
    rw [hprod] at hmul
    have hmul2 : (c : A8) * (c3A8 0 1 2 (by decide) (by decide) (by decide))⁻¹ * (c : A8)⁻¹ =
        ((c : A8) * c3A8 0 1 2 (by decide) (by decide) (by decide) * (c : A8)⁻¹)⁻¹ := by group
    rw [← hmul2, ← hmul]
    exact S.mul_mem (Subgroup.subset_closure hc_ord) (Subgroup.subset_closure hc_ord2)
  rw [hg_eq]
  simpa using S.inv_mem hmem_inv

lemma order15_pow10_isThreeCycle (σ : Equiv.Perm (Fin 8)) (hσ : orderOf σ = 15) :
    (σ ^ 10).IsThreeCycle := by
  let ρ := σ ^ 3
  let g := σ ^ 10
  have hρ_ord : orderOf ρ = 5 := by
    rw [orderOf_pow, hσ]; decide
  have hg_ord : orderOf g = 3 := by
    rw [orderOf_pow, hσ]; decide
  have hρ5 : ρ ^ 5 = 1 := by (conv_lhs => rhs; rw [← hρ_ord]); exact pow_orderOf_eq_one ρ
  have hg3 : g ^ 3 = 1 := by (conv_lhs => rhs; rw [← hg_ord]); exact pow_orderOf_eq_one g
  have hρ_ne : ρ ≠ 1 := by
    intro h; rw [h, orderOf_one] at hρ_ord; norm_num at hρ_ord
  have hg_ne : g ≠ 1 := by
    intro h; rw [h, orderOf_one] at hg_ord; norm_num at hg_ord
  have hsupp_ρ : ρ.support.card = 5 := by
    have hpr : (orderOf ρ).Prime := by rw [hρ_ord]; decide
    obtain ⟨n, hct⟩ := Equiv.Perm.cycleType_prime_order hpr
    have hsum : ρ.support.card = (n + 1) * 5 := by
      rw [← Equiv.Perm.sum_cycleType, hct, Multiset.sum_replicate, smul_eq_mul, hρ_ord]
    have hle : ρ.support.card ≤ 8 := by
      rw [← Equiv.Perm.sum_cycleType]
      exact Equiv.Perm.sum_cycleType_le ρ
    have hn0 : n = 0 := by omega
    rw [hsum, hn0]
  have hcomm : Commute g ρ := Commute.pow_pow rfl 10 3
  have hfix_ρ : ∀ y ∈ ρ.support, g y = y := by
    intro y hy
    have hyρ : ρ y ≠ y := Equiv.Perm.mem_support.mp hy
    let orb : Finset (Fin 8) := Finset.image (fun k : Fin 5 => (ρ ^ k.val) y) Finset.univ
    have hdiff_aux : ∀ a b : Fin 5, a < b → (ρ ^ a.val) y = (ρ ^ b.val) y → False := by
      intro a b hlt hij
      have hdiff : (ρ ^ (b.val - a.val)) y = y := by
        have h1 : (ρ ^ b.val) y = (ρ ^ (a.val + (b.val - a.val))) y := by
          rw [Nat.add_sub_of_le (le_of_lt hlt)]
        rw [h1, pow_add, Equiv.Perm.mul_apply] at hij
        have hinv := congrArg (fun z => ((ρ ^ a.val)⁻¹) z) hij
        simp only [← Equiv.Perm.mul_apply, ← mul_assoc, inv_mul_cancel, one_mul,
          Equiv.Perm.one_apply] at hinv
        exact hinv.symm
      have hpos : 0 < b.val - a.val := Nat.sub_pos_of_lt hlt
      have hlt5 : b.val - a.val < 5 := by omega
      have hex : ∃ u v : ℕ, u * (b.val - a.val) = 1 + 5 * v := by
        have hcop_vals : ∀ d : ℕ, 0 < d → d < 5 → ∃ u v : ℕ, u * d = 1 + 5 * v := by
          intro d hd1 hd5
          interval_cases d
          · exact ⟨1, 0, by norm_num⟩
          · exact ⟨3, 1, by norm_num⟩
          · exact ⟨2, 1, by norm_num⟩
          · exact ⟨4, 3, by norm_num⟩
        exact hcop_vals (b.val - a.val) hpos hlt5
      obtain ⟨u, v, huv⟩ := hex
      have hpow_fix : ∀ m : ℕ, ((ρ ^ (b.val - a.val)) ^ m) y = y := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hdiff]
      have ha_fix := hpow_fix u
      rw [← pow_mul, mul_comm, huv, pow_add, pow_mul, hρ5, one_pow, mul_one, pow_one] at ha_fix
      exact hyρ ha_fix
    have hinj : Function.Injective (fun k : Fin 5 => (ρ ^ k.val) y) := by
      intro i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact False.elim (hdiff_aux i j hlt hij)
      · rfl
      · exact False.elim (hdiff_aux j i hgt hij.symm)
    have horb_sub : orb ⊆ ρ.support := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨k, _, rfl⟩ := hz
      rw [Equiv.Perm.mem_support]
      intro hfix
      have h1 : (ρ ^ k.val) (ρ y) = (ρ ^ k.val) y := by
        calc (ρ ^ k.val) (ρ y) = ((ρ ^ k.val) * ρ) y := rfl
          _ = (ρ * (ρ ^ k.val)) y := by rw [(Commute.pow_self ρ k.val).eq]
          _ = ρ ((ρ ^ k.val) y) := rfl
          _ = (ρ ^ k.val) y := hfix
      exact hyρ ((ρ ^ k.val).injective h1)
    have horb_card : orb.card = 5 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have horb_eq : orb = ρ.support :=
      Finset.eq_of_subset_of_card_le horb_sub (by omega)
    have hgy_mem : g y ∈ ρ.support := by
      rw [Equiv.Perm.mem_support]
      intro hfix
      have h1 : g (ρ y) = g y := by
        calc g (ρ y) = ρ (g y) := by rw [← Equiv.Perm.mul_apply, hcomm.eq, Equiv.Perm.mul_apply]
          _ = g y := hfix
      exact hyρ (g.injective h1)
    rw [← horb_eq, Finset.mem_image] at hgy_mem
    obtain ⟨k, _, hk⟩ := hgy_mem
    have hpow_g : ∀ m : ℕ, (g ^ m) y = (ρ ^ (m * k.val)) y := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        have hcm : Commute g (ρ ^ (m * k.val)) := hcomm.pow_right _
        rw [← Equiv.Perm.mul_apply, hcm.eq, Equiv.Perm.mul_apply, ← hk]
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.succ_mul]
    have h3k : (ρ ^ (3 * k.val)) y = y := by
      rw [← hpow_g 3, hg3]; rfl
    have hk0 : k.val = 0 := by
      by_contra hkn0
      have hpos : 0 < k.val := Nat.pos_of_ne_zero hkn0
      have hlt5 : k.val < 5 := k.2
      have h1 : ∀ kv : ℕ, 0 < kv → kv < 5 → ∃ a b : ℕ, a * (3 * kv) = 1 + 5 * b := by
        intro kv h1 h5
        interval_cases kv
        · exact ⟨2, 1, by norm_num⟩
        · exact ⟨1, 1, by norm_num⟩
        · exact ⟨4, 7, by norm_num⟩
        · exact ⟨3, 7, by norm_num⟩
      obtain ⟨a, b, hab⟩ := h1 k.val hpos hlt5
      have hpow3k : ∀ m : ℕ, ((ρ ^ (3 * k.val)) ^ m) y = y := by
        intro m; induction m with | zero => rfl | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, h3k]
      have ha := hpow3k a
      rw [← pow_mul, mul_comm, hab, pow_add, pow_mul, hρ5, one_pow, mul_one, pow_one] at ha
      exact hyρ ha
    rw [← hk, hk0, pow_zero]; rfl
  have hsub_comp : g.support ⊆ ρ.supportᶜ := by
    intro y hy
    rw [Finset.mem_compl]
    intro hyr
    exact Equiv.Perm.mem_support.mp hy (hfix_ρ y hyr)
  have hle3 : g.support.card ≤ 3 := by
    have h := Finset.card_le_card hsub_comp
    rw [Finset.card_compl, Fintype.card_fin, hsupp_ρ] at h
    exact h
  have hge3 : 3 ≤ g.support.card := by
    have hne0 : g.support.card ≠ 0 := by
      intro h0
      exact hg_ne (Equiv.Perm.support_eq_empty_iff.mp (Finset.card_eq_zero.mp h0))
    have hne1 : g.support.card ≠ 1 := Equiv.Perm.card_support_ne_one g
    have hne2 : g.support.card ≠ 2 := by
      intro h2
      have hsw : g.IsSwap := Equiv.Perm.card_support_eq_two.mp h2
      have ho2 : orderOf g = 2 := hsw.orderOf
      rw [hg_ord] at ho2
      norm_num at ho2
    omega
  exact card_support_eq_three_iff.mp (le_antisymm hle3 hge3)

def permConj (π : Equiv.Perm (Fin 8)) : MulAut A8 where
  toFun g := ⟨π * g.1 * π⁻¹, by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv,
      Equiv.Perm.mem_alternatingGroup.mp g.2, mul_one, mul_inv_cancel]⟩
  invFun g := ⟨π⁻¹ * g.1 * π, by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv,
      Equiv.Perm.mem_alternatingGroup.mp g.2, mul_one, inv_mul_cancel]⟩
  left_inv g := Subtype.ext (by group)
  right_inv g := Subtype.ext (by group)
  map_mul' a b := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    group

lemma permConj_mul (π1 π2 : Equiv.Perm (Fin 8)) :
    permConj (π1 * π2) = permConj π1 * permConj π2 := by
  apply MulEquiv.ext; intro g; apply Subtype.ext
  change (π1 * π2) * g.1 * (π1 * π2)⁻¹ = π1 * (π2 * g.1 * π2⁻¹) * π1⁻¹
  group

lemma permConj_one : permConj 1 = 1 := by
  apply MulEquiv.ext; intro g; apply Subtype.ext
  change 1 * g.1 * 1⁻¹ = g.1
  group

def c5Perm (a b c d e : Fin 8) : Equiv.Perm (Fin 8) :=
  Equiv.swap a b * Equiv.swap b c * Equiv.swap c d * Equiv.swap d e

lemma hstep3_perm : ∀ x y z : Fin 8, x ≠ y → x ≠ z → y ≠ z →
    (c3 0 1 2 * c3 x y z) ^ 2 = 1 → c3 0 1 2 * c3 x y z ≠ 1 →
    ∃ (m : Fin 3) (d : Fin 8), d ≠ 0 ∧ d ≠ 1 ∧ d ≠ 2 ∧
      (c3 0 1 2 ^ m.val) * c3 x y z * (c3 0 1 2 ^ m.val)⁻¹ = c3 0 1 d := by
  let _ : DecidableEq (Equiv.Perm (Fin 8)) :=
    fun p q => decidable_of_iff (∀ i : Fin 8, p i = q i) Equiv.ext_iff.symm
  decide

lemma hstep4_perm : ∀ x y z : Fin 8, x ≠ y → x ≠ z → y ≠ z →
    (c3 0 1 2 * c3 x y z) ^ 2 = 1 → c3 0 1 2 * c3 x y z ≠ 1 →
    (c3 0 1 3 * c3 x y z) ^ 2 = 1 → c3 0 1 3 * c3 x y z ≠ 1 →
    ∃ d : Fin 8, d ≠ 0 ∧ d ≠ 1 ∧ d ≠ 2 ∧ d ≠ 3 ∧ c3 x y z = c3 0 1 d := by
  let _ : DecidableEq (Equiv.Perm (Fin 8)) :=
    fun p q => decidable_of_iff (∀ i : Fin 8, p i = q i) Equiv.ext_iff.symm
  decide

lemma hc5_ex (k : Fin 8) (hk0 : 0 ≠ k) (hk1 : 1 ≠ k) :
    ∃ p : A8, orderOf p = 5 ∧ Commute (c3A8 0 1 k (by decide) hk0 hk1) p := by
  let mk5 : ∀ (a b c d e : Fin 8), [a, b, c, d, e].Nodup →
      c5Perm a b c d e ^ 5 = 1 →
      (∀ m : ℕ, 0 < m → m < 5 → (c5Perm a b c d e ^ m) a ≠ a) →
      Commute (c5Perm a b c d e) (c3 0 1 k) →
      ∃ p : A8, orderOf p = 5 ∧ Commute (c3A8 0 1 k (by decide) hk0 hk1) p := by
    intro a b c d e hnd hp5 hpm hcm
    have heven : c5Perm a b c d e ∈ A8 := by
      rw [Equiv.Perm.mem_alternatingGroup]
      dsimp [c5Perm]
      have ha_b : a ≠ b := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.1
      have hb_c : b ≠ c := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.1.1
      have hc_d : c ≠ d := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.2.1.1
      have hd_e : d ≠ e := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.2.2.1.1
      simp [map_mul, Equiv.Perm.sign_swap ha_b, Equiv.Perm.sign_swap hb_c,
        Equiv.Perm.sign_swap hc_d, Equiv.Perm.sign_swap hd_e]
    let p : A8 := ⟨c5Perm a b c d e, heven⟩
    refine ⟨p, ?_, Subtype.ext hcm.symm⟩
    have ho : orderOf (c5Perm a b c d e) = 5 := by
      rw [orderOf_eq_iff (by norm_num)]
      refine ⟨hp5, fun m hm5 hm0 h => hpm m hm0 hm5 (by rw [h]; rfl)⟩
    exact (orderOf_injective (alternatingGroup (Fin 8)).subtype Subtype.val_injective p).symm.trans ho
  fin_cases k
  · exact absurd rfl hk0
  · exact absurd rfl hk1
  · exact mk5 3 4 5 6 7 (by decide) (by ext i; fin_cases i <;> decide)
      (by intro m hm0 hm5; interval_cases m <;> decide)
      (by rw [Commute, SemiconjBy]; ext i; fin_cases i <;> decide)
  · exact mk5 2 4 5 6 7 (by decide) (by ext i; fin_cases i <;> decide)
      (by intro m hm0 hm5; interval_cases m <;> decide)
      (by rw [Commute, SemiconjBy]; ext i; fin_cases i <;> decide)
  · exact mk5 2 3 5 6 7 (by decide) (by ext i; fin_cases i <;> decide)
      (by intro m hm0 hm5; interval_cases m <;> decide)
      (by rw [Commute, SemiconjBy]; ext i; fin_cases i <;> decide)
  · exact mk5 2 3 4 6 7 (by decide) (by ext i; fin_cases i <;> decide)
      (by intro m hm0 hm5; interval_cases m <;> decide)
      (by rw [Commute, SemiconjBy]; ext i; fin_cases i <;> decide)
  · exact mk5 2 3 4 5 7 (by decide) (by ext i; fin_cases i <;> decide)
      (by intro m hm0 hm5; interval_cases m <;> decide)
      (by rw [Commute, SemiconjBy]; ext i; fin_cases i <;> decide)
  · exact mk5 2 3 4 5 6 (by decide) (by ext i; fin_cases i <;> decide)
      (by intro m hm0 hm5; interval_cases m <;> decide)
      (by rw [Commute, SemiconjBy]; ext i; fin_cases i <;> decide)

lemma autA8_maps_3c (φ : MulAut A8) (k : Fin 8) (hk0 : 0 ≠ k) (hk1 : 1 ≠ k) :
    (φ (c3A8 0 1 k (by decide) hk0 hk1)).1.IsThreeCycle := by
  let c := c3A8 0 1 k (by decide) hk0 hk1
  obtain ⟨p, hp_ord, hcomm⟩ := hc5_ex k hk0 hk1
  have hfc_ord : orderOf (φ c) = 3 := by
    rw [φ.orderOf_eq]
    have hc3_is : (c.1).IsThreeCycle := by
      change (c3 0 1 k).IsThreeCycle
      rw [c3_eq_swap_left 0 1 k (by decide) hk0 hk1]
      exact Equiv.Perm.isThreeCycle_swap_mul_swap_same hk0 (by decide) hk1.symm
    exact (orderOf_injective (alternatingGroup (Fin 8)).subtype Subtype.val_injective c).symm.trans
      hc3_is.orderOf
  have hfp_ord : orderOf (φ p) = 5 := by rw [φ.orderOf_eq, hp_ord]
  have hfc_comm : Commute (φ c) (φ p) := hcomm.map φ
  have hord15 : orderOf ((φ c * φ p).1) = 15 := by
    have ho : orderOf (φ c * φ p) = 15 :=
      (hfc_comm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hfc_ord, hfp_ord]; decide)).trans
        (by rw [hfc_ord, hfp_ord])
    exact (orderOf_injective (alternatingGroup (Fin 8)).subtype Subtype.val_injective (φ c * φ p)).trans ho
  have h3c := order15_pow10_isThreeCycle (φ c * φ p).1 hord15
  have hpow10 : ((φ c * φ p).1) ^ 10 = (φ c).1 := by
    have h1 : (φ c * φ p) ^ 10 = φ c := by
      rw [hfc_comm.mul_pow]
      have hfp10 : (φ p) ^ 10 = 1 := by
        have hp5 : (φ p) ^ 5 = 1 := by have h := pow_orderOf_eq_one (φ p); rwa [hfp_ord] at h
        calc (φ p) ^ 10 = (φ p) ^ (5 * 2) := rfl
          _ = ((φ p) ^ 5) ^ 2 := pow_mul _ 5 2
          _ = 1 := by rw [hp5, one_pow]
      have hfc3 : (φ c) ^ 3 = 1 := by have h := pow_orderOf_eq_one (φ c); rwa [hfc_ord] at h
      have hfc10 : (φ c) ^ 10 = φ c := by
        calc (φ c) ^ 10 = (φ c) ^ (3 * 3 + 1) := rfl
          _ = ((φ c) ^ 3) ^ 3 * φ c := by rw [pow_add, pow_mul, pow_one]
          _ = φ c := by rw [hfc3, one_pow, one_mul]
      rw [hfp10, hfc10, mul_one]
    exact congrArg Subtype.val h1
  rwa [hpow10] at h3c

lemma c012_mul_c01k_ord2 (k : Fin 8) (hk0 : 0 ≠ k) (hk1 : 1 ≠ k) (hk2 : 2 ≠ k) :
    orderOf (c3A8 0 1 2 (by decide) (by decide) (by decide) *
      c3A8 0 1 k (by decide) hk0 hk1) = 2 := by
  have hraw : ∀ j : Fin 8, 0 ≠ j → 1 ≠ j → 2 ≠ j →
      (c3 0 1 2 * c3 0 1 j) ^ 2 = 1 ∧ (c3 0 1 2 * c3 0 1 j) 0 ≠ 0 := by
    let _ : DecidableEq (Equiv.Perm (Fin 8)) :=
      fun p q => decidable_of_iff (∀ i : Fin 8, p i = q i) Equiv.ext_iff.symm
    decide
  obtain ⟨hsq, h0⟩ := hraw k hk0 hk1 hk2
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨Subtype.ext hsq, ?_⟩
  intro r hr2 hr0 h
  interval_cases r
  rw [pow_one] at h
  exact h0 (congrArg (fun x : A8 => x.1 0) h)

lemma c013_mul_c01k_ord2 (k : Fin 8) (hk0 : 0 ≠ k) (hk1 : 1 ≠ k) (hk3 : 3 ≠ k) :
    orderOf (c3A8 0 1 3 (by decide) (by decide) (by decide) *
      c3A8 0 1 k (by decide) hk0 hk1) = 2 := by
  have hraw : ∀ j : Fin 8, 0 ≠ j → 1 ≠ j → 3 ≠ j →
      (c3 0 1 3 * c3 0 1 j) ^ 2 = 1 ∧ (c3 0 1 3 * c3 0 1 j) 0 ≠ 0 := by
    let _ : DecidableEq (Equiv.Perm (Fin 8)) :=
      fun p q => decidable_of_iff (∀ i : Fin 8, p i = q i) Equiv.ext_iff.symm
    decide
  obtain ⟨hsq, h0⟩ := hraw k hk0 hk1 hk3
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨Subtype.ext hsq, ?_⟩
  intro r hr2 hr0 h
  interval_cases r
  rw [pow_one] at h
  exact h0 (congrArg (fun x : A8 => x.1 0) h)

lemma fin8_lookup_inj (d4 d5 d6 d7 : Fin 8)
    (h40 : d4 ≠ 0) (h41 : d4 ≠ 1) (h42 : d4 ≠ 2) (h43 : d4 ≠ 3)
    (h50 : d5 ≠ 0) (h51 : d5 ≠ 1) (h52 : d5 ≠ 2) (h53 : d5 ≠ 3)
    (h60 : d6 ≠ 0) (h61 : d6 ≠ 1) (h62 : d6 ≠ 2) (h63 : d6 ≠ 3)
    (h70 : d7 ≠ 0) (h71 : d7 ≠ 1) (h72 : d7 ≠ 2) (h73 : d7 ≠ 3)
    (h45 : d4 ≠ d5) (h46 : d4 ≠ d6) (h47 : d4 ≠ d7)
    (h56 : d5 ≠ d6) (h57 : d5 ≠ d7) (h67 : d6 ≠ d7) :
    Function.Injective (fun i : Fin 8 =>
      match i with
      | 0 => (0 : Fin 8) | 1 => 1 | 2 => 2 | 3 => 3
      | 4 => d4 | 5 => d5 | 6 => d6 | 7 => d7) := by
  let f : Fin 8 → Fin 8
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3
    | 4 => d4 | 5 => d5 | 6 => d6 | 7 => d7
  let s : Finset (Fin 8) := {0, 1, 2, 3, d4, d5, d6, d7}
  have hs : s.card = 8 := by
    dsimp [s]
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨by decide, by decide, by decide, h40.symm, h50.symm, h60.symm, h70.symm⟩)]
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨by decide, by decide, h41.symm, h51.symm, h61.symm, h71.symm⟩)]
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨by decide, h42.symm, h52.symm, h62.symm, h72.symm⟩)]
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h43.symm, h53.symm, h63.symm, h73.symm⟩)]
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h45, h46, h47⟩)]
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h56, h57⟩)]
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_singleton]
      exact h67)]
    rw [Finset.card_singleton]
  have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s (by rw [hs, Fintype.card_fin])
  have hsurj : Function.Surjective f := by
    intro y
    have hy : y ∈ s := hs_univ ▸ Finset.mem_univ y
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
  exact Finite.injective_iff_surjective.mpr hsurj

lemma autA8_in_permConj_range (φ : MulAut A8) : ∃ π : Equiv.Perm (Fin 8), φ = permConj π := by
  have ht2 := autA8_maps_3c φ 2 (by decide) (by decide)
  have hconj2 := alternatingGroup.isThreeCycle_isConj (by simp : 5 ≤ Nat.card (Fin 8)) ht2
    (by
      change ((c3A8 0 1 2 (by decide) (by decide) (by decide)).1).IsThreeCycle
      change (c3 0 1 2).IsThreeCycle
      rw [c3_eq_swap_left 0 1 2 (by decide) (by decide) (by decide)]
      exact Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide))
  obtain ⟨c1, hc1⟩ := hconj2
  rw [SemiconjBy] at hc1
  have hψ1_2' : (c1 : A8) * φ (c3A8 0 1 2 (by decide) (by decide) (by decide)) * (c1 : A8)⁻¹ =
      c3A8 0 1 2 (by decide) (by decide) (by decide) := by
    calc (c1 : A8) * φ (c3A8 0 1 2 (by decide) (by decide) (by decide)) * (c1 : A8)⁻¹
        = (c3A8 0 1 2 (by decide) (by decide) (by decide) * (c1 : A8)) * (c1 : A8)⁻¹ := by
            rw [← hc1]
      _ = c3A8 0 1 2 (by decide) (by decide) (by decide) := by
            rw [mul_assoc, mul_inv_cancel, mul_one]
  let ψ1 : MulAut A8 := MulAut.conj (c1 : A8) * φ
  have hψ1_2 : ψ1 (c3A8 0 1 2 (by decide) (by decide) (by decide)) =
      c3A8 0 1 2 (by decide) (by decide) (by decide) := hψ1_2'
  have ht3 := autA8_maps_3c ψ1 3 (by decide) (by decide)
  obtain ⟨a3, b3, c3v, ha3b, ha3c, hb3c, ht3_eq⟩ := isThreeCycle_eq_c3 _ ht3
  have hord23 : (c3 0 1 2 * c3 a3 b3 c3v) ^ 2 = 1 ∧ c3 0 1 2 * c3 a3 b3 c3v ≠ 1 := by
    have ho : orderOf (c3A8 0 1 2 (by decide) (by decide) (by decide) *
        c3A8 0 1 3 (by decide) (by decide) (by decide)) = 2 :=
      c012_mul_c01k_ord2 3 (by decide) (by decide) (by decide)
    have ho' : orderOf (c3A8 0 1 2 (by decide) (by decide) (by decide) *
        ψ1 (c3A8 0 1 3 (by decide) (by decide) (by decide))) = 2 := by
      rw [← hψ1_2, ← map_mul, ψ1.orderOf_eq, ho]
    have hsq : (c3A8 0 1 2 (by decide) (by decide) (by decide) *
        ψ1 (c3A8 0 1 3 (by decide) (by decide) (by decide))) ^ 2 = 1 := by
      have h := pow_orderOf_eq_one (c3A8 0 1 2 (by decide) (by decide) (by decide) *
        ψ1 (c3A8 0 1 3 (by decide) (by decide) (by decide)))
      rwa [ho'] at h
    have hne : c3A8 0 1 2 (by decide) (by decide) (by decide) *
        ψ1 (c3A8 0 1 3 (by decide) (by decide) (by decide)) ≠ 1 := by
      intro h1; rw [h1, orderOf_one] at ho'; norm_num at ho'
    refine ⟨?_, ?_⟩
    · have h1 : (c3 0 1 2 * (ψ1 (c3A8 0 1 3 (by decide) (by decide) (by decide))).1) ^ 2 = 1 :=
        congrArg Subtype.val hsq
      rwa [ht3_eq] at h1
    · intro h1
      apply hne; apply Subtype.ext
      change c3 0 1 2 * (ψ1 (c3A8 0 1 3 (by decide) (by decide) (by decide))).1 = 1
      rwa [ht3_eq]
  obtain ⟨m, d3, hd0, hd1, hd2, hm_eq⟩ := hstep3_perm a3 b3 c3v ha3b ha3c hb3c hord23.1 hord23.2
  let c012 := c3A8 0 1 2 (by decide) (by decide) (by decide)
  let c013 := c3A8 0 1 3 (by decide) (by decide) (by decide)
  let ψ2 : MulAut A8 := permConj (Equiv.swap 3 d3) * MulAut.conj (c012 ^ m.val) * ψ1
  have hswap_c3 : ∀ (u v a b c : Fin 8),
      Equiv.swap u v * c3 a b c * (Equiv.swap u v)⁻¹ =
        c3 (Equiv.swap u v a) (Equiv.swap u v b) (Equiv.swap u v c) := by
    intro u v a b c
    dsimp [c3]
    calc Equiv.swap u v * (Equiv.swap a b * Equiv.swap b c) * (Equiv.swap u v)⁻¹
        = (Equiv.swap u v * Equiv.swap a b * (Equiv.swap u v)⁻¹) *
          (Equiv.swap u v * Equiv.swap b c * (Equiv.swap u v)⁻¹) := by group
      _ = Equiv.swap (Equiv.swap u v a) (Equiv.swap u v b) *
          Equiv.swap (Equiv.swap u v b) (Equiv.swap u v c) := by
            rw [perm_conj_swap, perm_conj_swap]
  have hψ2_2 : ψ2 c012 = c012 := by
    change (permConj (Equiv.swap 3 d3)) (c012 ^ m.val * ψ1 c012 * (c012 ^ m.val)⁻¹) = c012
    rw [hψ1_2]
    have hcomm0 : c012 ^ m.val * c012 * (c012 ^ m.val)⁻¹ = c012 := by
      rw [Commute.pow_self c012 m.val, mul_assoc, mul_inv_cancel, mul_one]
    rw [hcomm0]
    apply Subtype.ext
    change Equiv.swap 3 d3 * c3 0 1 2 * (Equiv.swap 3 d3)⁻¹ = c3 0 1 2
    rw [hswap_c3]
    have hs0 : Equiv.swap 3 d3 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hd0.symm
    have hs1 : Equiv.swap 3 d3 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) hd1.symm
    have hs2 : Equiv.swap 3 d3 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) hd2.symm
    rw [hs0, hs1, hs2]
  have hψ2_3 : ψ2 c013 = c013 := by
    change (permConj (Equiv.swap 3 d3)) (c012 ^ m.val * ψ1 c013 * (c012 ^ m.val)⁻¹) = c013
    apply Subtype.ext
    have hm1 : (c012 ^ m.val * ψ1 c013 * (c012 ^ m.val)⁻¹).1 = c3 0 1 d3 := by
      change (c3 0 1 2 ^ m.val) * (ψ1 c013).1 * (c3 0 1 2 ^ m.val)⁻¹ = c3 0 1 d3
      rw [ht3_eq]; exact hm_eq
    change Equiv.swap 3 d3 * (c012 ^ m.val * ψ1 c013 * (c012 ^ m.val)⁻¹).1 * (Equiv.swap 3 d3)⁻¹ = c3 0 1 3
    rw [hm1, hswap_c3]
    have hs0 : Equiv.swap 3 d3 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hd0.symm
    have hs1 : Equiv.swap 3 d3 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) hd1.symm
    have hsd : Equiv.swap 3 d3 d3 = 3 := Equiv.swap_apply_right 3 d3
    rw [hs0, hs1, hsd]
  have hψ2_k : ∀ (k : Fin 8) (hk0 : 0 ≠ k) (hk1 : 1 ≠ k) (hk2 : 2 ≠ k) (hk3 : 3 ≠ k),
      ∃ (d : Fin 8) (hd0' : d ≠ 0) (hd1' : d ≠ 1), d ≠ 2 ∧ d ≠ 3 ∧
        ψ2 (c3A8 0 1 k (by decide) hk0 hk1) = c3A8 0 1 d (by decide) hd0'.symm hd1'.symm := by
    intro k hk0 hk1 hk2 hk3
    have hk_3c := autA8_maps_3c ψ2 k hk0 hk1
    obtain ⟨ak, bk, ck, habk, hack, hbck, htk⟩ := isThreeCycle_eq_c3 _ hk_3c
    have ho2 : orderOf (c012 * ψ2 (c3A8 0 1 k (by decide) hk0 hk1)) = 2 := by
      rw [← hψ2_2, ← map_mul, ψ2.orderOf_eq, c012_mul_c01k_ord2 k hk0 hk1 hk2]
    have ho3 : orderOf (c013 * ψ2 (c3A8 0 1 k (by decide) hk0 hk1)) = 2 := by
      rw [← hψ2_3, ← map_mul, ψ2.orderOf_eq, c013_mul_c01k_ord2 k hk0 hk1 hk3]
    have hsq2 : (c3 0 1 2 * c3 ak bk ck) ^ 2 = 1 := by
      have hp := pow_orderOf_eq_one (c012 * ψ2 (c3A8 0 1 k (by decide) hk0 hk1))
      rw [ho2] at hp
      have h : (c3 0 1 2 * (ψ2 (c3A8 0 1 k (by decide) hk0 hk1)).1) ^ 2 = 1 :=
        congrArg Subtype.val hp
      rwa [htk] at h
    have hne2 : c3 0 1 2 * c3 ak bk ck ≠ 1 := by
      intro h
      apply (show c012 * ψ2 (c3A8 0 1 k (by decide) hk0 hk1) ≠ 1 from fun h1 => by
        rw [h1, orderOf_one] at ho2; norm_num at ho2)
      apply Subtype.ext
      change c3 0 1 2 * (ψ2 (c3A8 0 1 k (by decide) hk0 hk1)).1 = 1
      rwa [htk]
    have hsq3 : (c3 0 1 3 * c3 ak bk ck) ^ 2 = 1 := by
      have hp := pow_orderOf_eq_one (c013 * ψ2 (c3A8 0 1 k (by decide) hk0 hk1))
      rw [ho3] at hp
      have h : (c3 0 1 3 * (ψ2 (c3A8 0 1 k (by decide) hk0 hk1)).1) ^ 2 = 1 :=
        congrArg Subtype.val hp
      rwa [htk] at h
    have hne3 : c3 0 1 3 * c3 ak bk ck ≠ 1 := by
      intro h
      apply (show c013 * ψ2 (c3A8 0 1 k (by decide) hk0 hk1) ≠ 1 from fun h1 => by
        rw [h1, orderOf_one] at ho3; norm_num at ho3)
      apply Subtype.ext
      change c3 0 1 3 * (ψ2 (c3A8 0 1 k (by decide) hk0 hk1)).1 = 1
      rwa [htk]
    obtain ⟨d, hd0', hd1', hd2', hd3', hdk⟩ := hstep4_perm ak bk ck habk hack hbck hsq2 hne2 hsq3 hne3
    refine ⟨d, hd0', hd1', hd2', hd3', Subtype.ext ?_⟩
    change (ψ2 (c3A8 0 1 k (by decide) hk0 hk1)).1 = c3 0 1 d
    rw [htk, hdk]
  obtain ⟨d4, hd40, hd41, hd42, hd43, hψ4⟩ := hψ2_k 4 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨d5, hd50, hd51, hd52, hd53, hψ5⟩ := hψ2_k 5 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨d6, hd60, hd61, hd62, hd63, hψ6⟩ := hψ2_k 6 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨d7, hd70, hd71, hd72, hd73, hψ7⟩ := hψ2_k 7 (by decide) (by decide) (by decide) (by decide)
  have hc3_inj : ∀ {x y : Fin 8}, 0 ≠ x → 1 ≠ x → 0 ≠ y → 1 ≠ y →
      c3 0 1 x = c3 0 1 y → x = y := by
    intro x y hx0 hx1 hy0 hy1 h
    have h1 := congrArg (fun p : Equiv.Perm (Fin 8) => p 1) h
    have e1 : c3 0 1 x 1 = x := by
      dsimp [c3]; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hx0.symm hx1.symm]
    have e2 : c3 0 1 y 1 = y := by
      dsimp [c3]; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hy0.symm hy1.symm]
    rwa [e1, e2] at h1
  have hd_ne : ∀ (i j : Fin 8) (hi0 : 0 ≠ i) (hi1 : 1 ≠ i) (hj0 : 0 ≠ j) (hj1 : 1 ≠ j)
      (di dj : Fin 8) (hdi0 : 0 ≠ di) (hdi1 : 1 ≠ di) (hdj0 : 0 ≠ dj) (hdj1 : 1 ≠ dj),
      i ≠ j →
      ψ2 (c3A8 0 1 i (by decide) hi0 hi1) = c3A8 0 1 di (by decide) hdi0 hdi1 →
      ψ2 (c3A8 0 1 j (by decide) hj0 hj1) = c3A8 0 1 dj (by decide) hdj0 hdj1 →
      di ≠ dj := by
    intro i j hi0 hi1 hj0 hj1 di dj hdi0 hdi1 hdj0 hdj1 hij hpi hpj hdeq
    apply hij
    apply hc3_inj hi0 hi1 hj0 hj1
    have hval : c3A8 0 1 i (by decide) hi0 hi1 = c3A8 0 1 j (by decide) hj0 hj1 := by
      apply ψ2.injective
      rw [hpi, hpj]
      apply Subtype.ext
      change c3 0 1 di = c3 0 1 dj
      rw [hdeq]
    exact congrArg Subtype.val hval
  have h45 : d4 ≠ d5 := hd_ne 4 5 (by decide) (by decide) (by decide) (by decide) d4 d5 hd40.symm hd41.symm hd50.symm hd51.symm (by decide) hψ4 hψ5
  have h46 : d4 ≠ d6 := hd_ne 4 6 (by decide) (by decide) (by decide) (by decide) d4 d6 hd40.symm hd41.symm hd60.symm hd61.symm (by decide) hψ4 hψ6
  have h47 : d4 ≠ d7 := hd_ne 4 7 (by decide) (by decide) (by decide) (by decide) d4 d7 hd40.symm hd41.symm hd70.symm hd71.symm (by decide) hψ4 hψ7
  have h56 : d5 ≠ d6 := hd_ne 5 6 (by decide) (by decide) (by decide) (by decide) d5 d6 hd50.symm hd51.symm hd60.symm hd61.symm (by decide) hψ5 hψ6
  have h57 : d5 ≠ d7 := hd_ne 5 7 (by decide) (by decide) (by decide) (by decide) d5 d7 hd50.symm hd51.symm hd70.symm hd71.symm (by decide) hψ5 hψ7
  have h67 : d6 ≠ d7 := hd_ne 6 7 (by decide) (by decide) (by decide) (by decide) d6 d7 hd60.symm hd61.symm hd70.symm hd71.symm (by decide) hψ6 hψ7
  let f : Fin 8 → Fin 8
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3
    | 4 => d4 | 5 => d5 | 6 => d6 | 7 => d7
  have hf_inj : Function.Injective f :=
    fin8_lookup_inj d4 d5 d6 d7 hd40 hd41 hd42 hd43 hd50 hd51 hd52 hd53
      hd60 hd61 hd62 hd63 hd70 hd71 hd72 hd73 h45 h46 h47 h56 h57 h67
  let τ : Equiv.Perm (Fin 8) := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  have hτ_val : ∀ x : Fin 8, τ x = f x := fun _ => rfl
  have hψ2_eq : ψ2 = permConj τ := by
    apply MulEquiv.ext
    intro g
    have hg : g ∈ Subgroup.closure { g : A8 | ∃ (k : Fin 8) (hk0 : 0 ≠ k) (hk1 : 1 ≠ k),
        g = c3A8 0 1 k (by decide) hk0 hk1 } :=
      closure_c3_01k_eq_top ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨k, hk0, hk1, rfl⟩ := hy
      have hτ0 : 0 ≠ τ k := by
        rw [hτ_val]; fin_cases k
        · exact absurd (by decide) hk0
        · exact absurd (by decide) hk1
        · simp [f]
        · simp [f]
        · exact hd40.symm
        · exact hd50.symm
        · exact hd60.symm
        · exact hd70.symm
      have hτ1 : 1 ≠ τ k := by
        rw [hτ_val]; fin_cases k
        · exact absurd (by decide) hk0
        · exact absurd (by decide) hk1
        · simp [f]
        · simp [f]
        · exact hd41.symm
        · exact hd51.symm
        · exact hd61.symm
        · exact hd71.symm
      have hperm_c3 : permConj τ (c3A8 0 1 k (by decide) hk0 hk1) =
          c3A8 0 1 (τ k) (by decide) hτ0 hτ1 := by
        apply Subtype.ext
        change τ * c3 0 1 k * τ⁻¹ = c3 0 1 (τ k)
        dsimp [c3]
        have h1 : ∀ u v : Fin 8, τ * Equiv.swap u v * τ⁻¹ = Equiv.swap (τ u) (τ v) := fun _ _ => perm_conj_swap _ _ _
        calc τ * (Equiv.swap 0 1 * Equiv.swap 1 k) * τ⁻¹
            = (τ * Equiv.swap 0 1 * τ⁻¹) * (τ * Equiv.swap 1 k * τ⁻¹) := by group
          _ = Equiv.swap (τ 0) (τ 1) * Equiv.swap (τ 1) (τ k) := by rw [h1, h1]
          _ = Equiv.swap 0 1 * Equiv.swap 1 (τ k) := by rw [hτ_val 0, hτ_val 1]
      rw [hperm_c3]
      fin_cases k
      · exact absurd (by decide) hk0
      · exact absurd (by decide) hk1
      · exact hψ2_2
      · exact hψ2_3
      · exact hψ4
      · exact hψ5
      · exact hψ6
      · exact hψ7
    | one => rw [map_one, map_one]
    | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]
    | inv a _ ha => rw [map_inv, map_inv, ha]
  have hconj_eq : ∀ u : A8, MulAut.conj u = permConj u.1 := fun u => by
    apply MulEquiv.ext; intro g; apply Subtype.ext; rfl
  let π0 : Equiv.Perm (Fin 8) := Equiv.swap 3 d3 * (c012 ^ m.val).1 * c1.1
  have hψ2_def : permConj π0 * φ = permConj τ := by
    have h1 : permConj (Equiv.swap 3 d3) * MulAut.conj (c012 ^ m.val) * MulAut.conj (c1 : A8) * φ = permConj τ :=
      hψ2_eq
    rw [hconj_eq, hconj_eq, ← permConj_mul, ← permConj_mul] at h1
    exact h1
  refine ⟨π0⁻¹ * τ, ?_⟩
  have hinv : (permConj π0)⁻¹ = permConj (π0⁻¹) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← permConj_mul, mul_inv_cancel, permConj_one]
  rw [permConj_mul, ← hinv, ← hψ2_def, ← mul_assoc, inv_mul_cancel, one_mul]

lemma mulAutConjRangeNormal (G : Type*) [Group G] : (MulAut.conj : G →* MulAut G).range.Normal :=
  ⟨fun _ ⟨g, hg⟩ φ => ⟨φ g, by
    apply MulEquiv.ext; intro x; rw [← hg]; simp [MulAut.conj_apply]⟩⟩

lemma mulAut_A8_index_two : (MulAut.conj : A8 →* MulAut A8).range.index = 2 := by
  let S : Subgroup (MulAut A8) := (MulAut.conj : A8 →* MulAut A8).range
  let σ0 : MulAut A8 := permConj (Equiv.swap 0 1)
  have hnot : σ0 ∉ S := by
    rintro ⟨c, hc⟩
    let z : Equiv.Perm (Fin 8) := c.1⁻¹ * Equiv.swap 0 1
    have hz_comm : ∀ g : A8, z * g.1 = g.1 * z := by
      intro g
      have hg := congrArg (fun f : MulAut A8 => (f g).1) hc
      change c.1 * g.1 * c.1⁻¹ = Equiv.swap 0 1 * g.1 * (Equiv.swap 0 1)⁻¹ at hg
      calc z * g.1 = c.1⁻¹ * (Equiv.swap 0 1 * g.1) := mul_assoc _ _ _
        _ = c.1⁻¹ * ((Equiv.swap 0 1 * g.1 * (Equiv.swap 0 1)⁻¹) * Equiv.swap 0 1) := by
            rw [mul_assoc (Equiv.swap 0 1 * g.1), inv_mul_cancel, mul_one]
        _ = c.1⁻¹ * ((c.1 * g.1 * c.1⁻¹) * Equiv.swap 0 1) := by rw [← hg]
        _ = g.1 * z := by
            rw [← mul_assoc (c.1⁻¹) (c.1 * g.1 * c.1⁻¹), ← mul_assoc (c.1⁻¹) (c.1 * g.1),
              ← mul_assoc (c.1⁻¹) c.1, inv_mul_cancel, one_mul, mul_assoc g.1 c.1⁻¹]
    have hz1 : z = 1 := by
      rw [Equiv.Perm.ext_iff]
      intro a
      by_contra ha
      have ha' : z a ≠ a := ha
      have hcard_rem : (Finset.univ \ {a, z a} : Finset (Fin 8)).card ≥ 6 := by
        have hc2 : ({a, z a} : Finset (Fin 8)).card ≤ 2 := Finset.card_le_two
        have hu : (Finset.univ : Finset (Fin 8)).card = 8 := by decide
        have hsd : (Finset.univ \ {a, z a} : Finset (Fin 8)).card = 8 - ({a, z a} : Finset (Fin 8)).card := by
          rw [Finset.card_sdiff, Finset.inter_univ, hu]
        omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ {a, z a} : Finset (Fin 8)).card)
      have hcard_rem3 : (Finset.univ \ {a, z a, b} : Finset (Fin 8)).card ≥ 5 := by
        have hc3 : ({a, z a, b} : Finset (Fin 8)).card ≤ 3 :=
          le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (Finset.card_insert_le _ _))
        have hu : (Finset.univ : Finset (Fin 8)).card = 8 := by decide
        have hsd : (Finset.univ \ {a, z a, b} : Finset (Fin 8)).card = 8 - ({a, z a, b} : Finset (Fin 8)).card := by
          rw [Finset.card_sdiff, Finset.inter_univ, hu]
        omega
      obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ {a, z a, b} : Finset (Fin 8)).card)
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hb hd
      let g : A8 := c3A8 a b d (Ne.symm hb.1) (Ne.symm hd.1) (Ne.symm hd.2.2)
      have hg_comm := congrArg (fun p : Equiv.Perm (Fin 8) => p a) (hz_comm g)
      have hga : g.1 a = b := by
        dsimp [g, c3A8, c3]
        rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hb.1) (Ne.symm hd.1), Equiv.swap_apply_left]
      have hgza : g.1 (z a) = z a := by
        dsimp [g, c3A8, c3]
        rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hb.2) (Ne.symm hd.2.1),
          Equiv.swap_apply_of_ne_of_ne ha' (Ne.symm hb.2)]
      change z (g.1 a) = g.1 (z a) at hg_comm
      rw [hga, hgza] at hg_comm
      exact hb.1 (z.injective hg_comm)
    have hmem : Equiv.swap (0 : Fin 8) 1 ∈ A8 := by
      have heq : Equiv.swap (0 : Fin 8) 1 = c.1 := by
        have := congrArg (c.1 * ·) hz1
        simpa [z, ← mul_assoc] using this
      rw [heq]; exact c.2
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap (by decide)] at hmem
    norm_num at hmem
  have hcov : ∀ φ : MulAut A8, φ ∈ S ∨ σ0 * φ ∈ S := by
    intro φ
    obtain ⟨π, rfl⟩ := autA8_in_permConj_range φ
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hsign | hsign
    · left
      refine ⟨⟨π, Equiv.Perm.mem_alternatingGroup.mpr hsign⟩, ?_⟩
      apply MulEquiv.ext; intro g; apply Subtype.ext; rfl
    · right
      have hsign2 : Equiv.Perm.sign (Equiv.swap (0 : Fin 8) 1 * π) = 1 := by
        rw [map_mul, Equiv.Perm.sign_swap (by decide), hsign]; decide
      refine ⟨⟨Equiv.swap 0 1 * π, Equiv.Perm.mem_alternatingGroup.mpr hsign2⟩, ?_⟩
      apply MulEquiv.ext; intro g; apply Subtype.ext
      change (Equiv.swap 0 1 * π) * g.1 * (Equiv.swap 0 1 * π)⁻¹ =
        Equiv.swap 0 1 * (π * g.1 * π⁻¹) * (Equiv.swap 0 1)⁻¹
      group
  have : S.Normal := mulAutConjRangeNormal A8
  have : Finite (MulAut A8) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype (MulAut A8) := Fintype.ofFinite (MulAut A8)
  let _ : Fintype (MulAut A8 ⧸ S) := Fintype.ofFinite (MulAut A8 ⧸ S)
  let _ : DecidableEq (MulAut A8 ⧸ S) := Classical.decEq (MulAut A8 ⧸ S)
  have hcard : Fintype.card (MulAut A8 ⧸ S) = 2 := by
    have hinv2 : σ0 * σ0 = 1 := by
      dsimp [σ0]
      rw [← permConj_mul, Equiv.swap_mul_self, permConj_one]
    have hne : (1 : MulAut A8 ⧸ S) ≠ QuotientGroup.mk σ0 := by
      intro h; apply hnot; rw [← QuotientGroup.eq_one_iff]; exact h.symm
    have h2 : ({1, QuotientGroup.mk σ0} : Finset (MulAut A8 ⧸ S)) = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro q
      obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective q
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hcov φ with h | h
      · left; rw [QuotientGroup.eq_one_iff]; exact h
      · right
        have hq1 : (QuotientGroup.mk σ0 : MulAut A8 ⧸ S)⁻¹ * QuotientGroup.mk φ = 1 := by
          change QuotientGroup.mk (σ0⁻¹ * φ) = 1
          rw [QuotientGroup.eq_one_iff, inv_eq_of_mul_eq_one_right hinv2]
          exact h
        exact (eq_of_inv_mul_eq_one hq1).symm
    rw [← Finset.card_univ, ← h2, Finset.card_pair hne]
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  exact hcard

lemma center_GL4 : Subgroup.center GL4 = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  have hg' : gl4EquivA8 g ∈ Subgroup.center A8 := by
    rw [Subgroup.mem_center_iff] at hg ⊢
    intro y
    obtain ⟨x, rfl⟩ := gl4EquivA8.surjective y
    rw [← map_mul, ← map_mul, hg x]
  rw [center_A8, Subgroup.mem_bot] at hg'
  rw [Subgroup.mem_bot]
  exact gl4EquivA8.injective (by simpa using hg')

lemma closure_ord7_GL4 : Subgroup.closure { g : GL4 | orderOf g = 7 } = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hmem : gl4EquivA8 g ∈ Subgroup.closure { x : A8 | orderOf x = 7 } :=
    closure_ord7_A8 ▸ Subgroup.mem_top _
  have him : Subgroup.map gl4EquivA8.symm.toMonoidHom (Subgroup.closure { x : A8 | orderOf x = 7 }) ≤
      Subgroup.closure { g : GL4 | orderOf g = 7 } := by
    rw [MonoidHom.map_closure, Subgroup.closure_le]
    rintro y ⟨x, hx, rfl⟩
    apply Subgroup.subset_closure
    change orderOf (gl4EquivA8.symm x) = 7
    rwa [gl4EquivA8.symm.orderOf_eq]
  have hg2 : gl4EquivA8.symm (gl4EquivA8 g) ∈
      Subgroup.map gl4EquivA8.symm.toMonoidHom (Subgroup.closure { x : A8 | orderOf x = 7 }) :=
    ⟨gl4EquivA8 g, hmem, rfl⟩
  rw [gl4EquivA8.symm_apply_apply] at hg2
  exact him hg2

lemma mulAut_conj_index_of_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (MulAut.conj : G →* MulAut G).range.index = (MulAut.conj : H →* MulAut H).range.index := by
  let S4 : Subgroup (MulAut G) := (MulAut.conj : G →* MulAut G).range
  let S8 : Subgroup (MulAut H) := (MulAut.conj : H →* MulAut H).range
  let ΦAut : MulAut G ≃* MulAut H := MulAut.congr e
  have hS : Subgroup.map ΦAut.toMonoidHom S4 = S8 := by
    ext ψ
    simp only [Subgroup.mem_map, S4, S8, MonoidHom.mem_range]
    constructor
    · rintro ⟨φ, ⟨g, rfl⟩, rfl⟩
      refine ⟨e g, ?_⟩
      apply MulEquiv.ext; intro x
      calc (MulAut.conj (e g)) x = e g * x * (e g)⁻¹ := rfl
        _ = e (g * e.symm x * g⁻¹) := by rw [map_mul, map_mul, map_inv, e.apply_symm_apply]
        _ = (ΦAut.toMonoidHom (MulAut.conj g)) x := rfl
    · rintro ⟨a, ha⟩
      refine ⟨ΦAut.symm ψ, ⟨e.symm a, ?_⟩, ΦAut.apply_symm_apply ψ⟩
      apply MulEquiv.ext; intro g
      calc (MulAut.conj (e.symm a)) g
          = e.symm a * g * (e.symm a)⁻¹ := rfl
        _ = e.symm (a * e g * a⁻¹) := by
            rw [map_mul, map_mul, map_inv, e.symm_apply_apply]
        _ = e.symm ((MulAut.conj a) (e g)) := rfl
        _ = e.symm (ψ (e g)) := by rw [ha]
        _ = (ΦAut.symm ψ) g := rfl
  have : S4.Normal := mulAutConjRangeNormal G
  have : S8.Normal := mulAutConjRangeNormal H
  let f1 : MulAut G ⧸ S4 →* MulAut H ⧸ S8 :=
    QuotientGroup.lift S4 ((QuotientGroup.mk' S8).comp ΦAut.toMonoidHom) (fun φ hφ => by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      rw [← hS]; exact ⟨φ, hφ, rfl⟩)
  let f2 : MulAut H ⧸ S8 →* MulAut G ⧸ S4 :=
    QuotientGroup.lift S8 ((QuotientGroup.mk' S4).comp ΦAut.symm.toMonoidHom) (fun ψ hψ => by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      rw [← hS] at hψ
      obtain ⟨φ, hφ, rfl⟩ := hψ
      change ΦAut.symm (ΦAut φ) ∈ S4
      rwa [ΦAut.symm_apply_apply])
  have eQ : (MulAut G ⧸ S4) ≃ (MulAut H ⧸ S8) :=
    ⟨f1, f2,
      fun q => by
        obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective q
        change QuotientGroup.mk (ΦAut.symm (ΦAut φ)) = QuotientGroup.mk φ
        rw [ΦAut.symm_apply_apply],
      fun q => by
        obtain ⟨ψ, rfl⟩ := QuotientGroup.mk_surjective q
        change QuotientGroup.mk (ΦAut (ΦAut.symm ψ)) = QuotientGroup.mk ψ
        rw [ΦAut.apply_symm_apply]⟩
  rw [Subgroup.index_eq_card, Nat.card_congr eQ, ← Subgroup.index_eq_card]

lemma mulAut_GL4_index_two : (MulAut.conj : GL4 →* MulAut GL4).range.index = 2 :=
  (mulAut_conj_index_of_equiv gl4EquivA8).trans mulAut_A8_index_two

end Oeisa364917M4



namespace Oeisa364917M5

abbrev GL2 := Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)
abbrev C2 := Multiplicative (ZMod 2)
abbrev C2Pow (r : ℕ) := Multiplicative (Fin r → ZMod 2)
abbrev M2 := Multiplicative (Matrix (Fin 2) (Fin 2) (ZMod 2))

lemma zmod2_ne_one {x : ZMod 2} (hx : x ≠ 1) : x = 0 := by
  fin_cases x
  · rfl
  · exact absurd rfl hx

def gI_mat : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; 0, 1]
def gW_mat : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 1]
def gW2_mat : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 1; 1, 0]
def gJ_mat : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 0]
def gB1_mat : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 1; 0, 1]
def gB2_mat : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; 1, 1]

def gI : GL2 := ⟨gI_mat, gI_mat, by decide, by decide⟩
def gW : GL2 := ⟨gW_mat, gW2_mat, by decide, by decide⟩
def gW2 : GL2 := ⟨gW2_mat, gW_mat, by decide, by decide⟩
def gJ : GL2 := ⟨gJ_mat, gJ_mat, by decide, by decide⟩
def gB1 : GL2 := ⟨gB1_mat, gB1_mat, by decide, by decide⟩
def gB2 : GL2 := ⟨gB2_mat, gB2_mat, by decide, by decide⟩

lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

lemma gl2_cases (g : GL2) :
    g = 1 ∨ g = gW ∨ g = gW2 ∨ g = gJ ∨ g = gB1 ∨ g = gB2 := by
  have hdet : g.1 0 0 * g.1 1 1 + g.1 0 1 * g.1 1 0 = 1 := by
    have hu : IsUnit g.1.det := (Matrix.GeneralLinearGroup.det g).isUnit
    have hd : g.1.det = 1 := by
      rcases zmod2_cases g.1.det with hd0 | hd0
      · rw [hd0] at hu; exact absurd hu not_isUnit_zero
      · exact hd0
    have hz : ∀ a b : ZMod 2, a - b = a + b := by decide
    rw [Matrix.det_fin_two, hz] at hd
    exact hd
  have hm : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), M 0 0 * M 1 1 + M 0 1 * M 1 0 = 1 →
      M = gI_mat ∨ M = gW_mat ∨ M = gW2_mat ∨ M = gJ_mat ∨ M = gB1_mat ∨ M = gB2_mat := by
    let _ : DecidableEq (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
      fun A B => decidable_of_iff (A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 1 0 = B 1 0 ∧ A 1 1 = B 1 1)
        ⟨fun h => Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [h],
         fun h => by subst h; simp⟩
    decide
  have hgI : (1 : GL2) = gI := Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  rcases hm g.1 hdet with h | h | h | h | h | h
  · left; rw [hgI]; exact Units.ext h
  · right; left; exact Units.ext h
  · right; right; left; exact Units.ext h
  · right; right; right; left; exact Units.ext h
  · right; right; right; right; left; exact Units.ext h
  · right; right; right; right; right; exact Units.ext h

lemma card_GL2 : Nat.card GL2 = 6 := by
  let _ : DecidableEq GL2 := fun a b => decidable_of_iff (a.1 = b.1)
    ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩
  let _ : DecidableEq (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    fun A B => decidable_of_iff (A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 1 0 = B 1 0 ∧ A 1 1 = B 1 1)
      ⟨fun h => Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [h],
       fun h => by subst h; simp⟩
  have hgI : (1 : GL2) = gI := Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  have h1 : ({gI, gW, gW2, gJ, gB1, gB2} : Finset GL2) = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro g
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases gl2_cases g with rfl | rfl | rfl | rfl | rfl | rfl
    · left; exact hgI
    · right; left; rfl
    · right; right; left; rfl
    · right; right; right; left; rfl
    · right; right; right; right; left; rfl
    · right; right; right; right; right; rfl
  have hc : ({gI, gW, gW2, gJ, gB1, gB2} : Finset GL2).card = 6 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals
      simp only [Finset.mem_insert, Finset.mem_singleton, Units.ext_iff, not_or]
      decide
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← h1, hc]

lemma center_GL2 : Subgroup.center GL2 = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_center_iff] at hg
  rw [Subgroup.mem_bot]
  rcases gl2_cases g with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exfalso; have h := congrArg Units.val (hg gJ); revert h; decide
  · exfalso; have h := congrArg Units.val (hg gJ); revert h; decide
  · exfalso; have h := congrArg Units.val (hg gW); revert h; decide
  · exfalso; have h := congrArg Units.val (hg gW); revert h; decide
  · exfalso; have h := congrArg Units.val (hg gW); revert h; decide

lemma closure_GL2_WJ : Subgroup.closure ({gW, gJ} : Set GL2) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hw : gW ∈ Subgroup.closure ({gW, gJ} : Set GL2) := Subgroup.subset_closure (by simp)
  have hj : gJ ∈ Subgroup.closure ({gW, gJ} : Set GL2) := Subgroup.subset_closure (by simp)
  rcases gl2_cases g with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Subgroup.one_mem _
  · exact hw
  · have h : gW2 = gW * gW := Units.ext (by decide)
    rw [h]; exact Subgroup.mul_mem _ hw hw
  · exact hj
  · have h : gB1 = gW * gW * gJ := Units.ext (by decide)
    rw [h]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hw hw) hj
  · have h : gB2 = gW * gJ := Units.ext (by decide)
    rw [h]; exact Subgroup.mul_mem _ hw hj

lemma orderOf_gW : orderOf gW = 3 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨Units.ext (by decide), ?_⟩
  intro m hm0 hm3; interval_cases m <;> intro h <;> have h0 := congrArg Units.val h <;> revert h0 <;> decide

lemma orderOf_gW2 : orderOf gW2 = 3 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨Units.ext (by decide), ?_⟩
  intro m hm0 hm3; interval_cases m <;> intro h <;> have h0 := congrArg Units.val h <;> revert h0 <;> decide

lemma orderOf_gJ : orderOf gJ = 2 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨Units.ext (by decide), ?_⟩
  intro m hm0 hm2; interval_cases m; intro h; have h0 := congrArg Units.val h; revert h0; decide

lemma orderOf_gB1 : orderOf gB1 = 2 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨Units.ext (by decide), ?_⟩
  intro m hm0 hm2; interval_cases m; intro h; have h0 := congrArg Units.val h; revert h0; decide

lemma orderOf_gB2 : orderOf gB2 = 2 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨Units.ext (by decide), ?_⟩
  intro m hm0 hm2; interval_cases m; intro h; have h0 := congrArg Units.val h; revert h0; decide

lemma gl2_ord3_cases (g : GL2) (hg : orderOf g = 3) : g = gW ∨ g = gW2 := by
  rcases gl2_cases g with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [orderOf_one] at hg; norm_num at hg
  · left; rfl
  · right; rfl
  · rw [orderOf_gJ] at hg; norm_num at hg
  · rw [orderOf_gB1] at hg; norm_num at hg
  · rw [orderOf_gB2] at hg; norm_num at hg

lemma gl2_ord2_cases (g : GL2) (hg : orderOf g = 2) : g = gJ ∨ g = gB1 ∨ g = gB2 := by
  rcases gl2_cases g with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [orderOf_one] at hg; norm_num at hg
  · rw [orderOf_gW] at hg; norm_num at hg
  · rw [orderOf_gW2] at hg; norm_num at hg
  · left; rfl
  · right; left; rfl
  · right; right; rfl

lemma mulAut_GL2_surjective (φ : MulAut GL2) : ∃ c : GL2, φ = MulAut.conj c := by
  have hw3 : orderOf (φ gW) = 3 := by rw [φ.orderOf_eq, orderOf_gW]
  have hj2 : orderOf (φ gJ) = 2 := by rw [φ.orderOf_eq, orderOf_gJ]
  have hw := gl2_ord3_cases (φ gW) hw3
  have hj := gl2_ord2_cases (φ gJ) hj2
  have eq_of_WJ : ∀ c : GL2, MulAut.conj c gW = φ gW → MulAut.conj c gJ = φ gJ →
      φ = MulAut.conj c := by
    intro c h1 h2
    apply MulEquiv.ext; intro g
    have hg : g ∈ Subgroup.closure ({gW, gJ} : Set GL2) := closure_GL2_WJ ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem y hy => rcases hy with rfl | rfl; exact h1.symm; exact h2.symm
    | one => simp
    | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]
    | inv a _ ha => rw [map_inv, map_inv, ha]
  have hgI : (1 : GL2) = gI := Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  rcases hw with hw | hw <;> rcases hj with hj | hj | hj
  · exact ⟨1, eq_of_WJ 1 (by rw [hw]; apply Units.ext; decide) (by rw [hj]; apply Units.ext; decide)⟩
  · exact ⟨gW, eq_of_WJ gW (by rw [hw]; apply Units.ext; decide) (by rw [hj]; apply Units.ext; decide)⟩
  · exact ⟨gW2, eq_of_WJ gW2 (by rw [hw]; apply Units.ext; decide) (by rw [hj]; apply Units.ext; decide)⟩
  · exact ⟨gJ, eq_of_WJ gJ (by rw [hw]; apply Units.ext; decide) (by rw [hj]; apply Units.ext; decide)⟩
  · exact ⟨gB2, eq_of_WJ gB2 (by rw [hw]; apply Units.ext; decide) (by rw [hj]; apply Units.ext; decide)⟩
  · exact ⟨gB1, eq_of_WJ gB1 (by rw [hw]; apply Units.ext; decide) (by rw [hj]; apply Units.ext; decide)⟩

noncomputable def mulAutGL2Equiv : MulAut GL2 ≃* GL2 :=
  (MulEquiv.ofBijective (MulAut.conj : GL2 →* MulAut GL2)
    ⟨fun x y hxy => by
      have hc : x * y⁻¹ ∈ Subgroup.center GL2 := by
        rw [Subgroup.mem_center_iff]
        intro z
        have hmul : MulAut.conj (x * y⁻¹) = 1 := by
          rw [map_mul, map_inv, hxy, mul_inv_cancel]
        have h0 : (x * y⁻¹) * z * (x * y⁻¹)⁻¹ = z := congrArg (fun f : MulAut GL2 => f z) hmul
        calc z * (x * y⁻¹) = ((x * y⁻¹) * z * (x * y⁻¹)⁻¹) * (x * y⁻¹) := by rw [h0]
          _ = (x * y⁻¹) * z := by rw [mul_assoc, inv_mul_cancel, mul_one]
      rw [center_GL2] at hc
      exact eq_of_mul_inv_eq_one hc,
     fun φ => by obtain ⟨c, rfl⟩ := mulAut_GL2_surjective φ; exact ⟨c, rfl⟩⟩).symm

/-- `sgn` homomorphism `GL2 →* C2`. -/
def sgnGL2Hom : GL2 →* C2 where
  toFun g :=
    if (g.1 0 0 == 1 && g.1 0 1 == 0 && g.1 1 0 == 0 && g.1 1 1 == 1) ||
       (g.1 0 0 == 0 && g.1 0 1 == 1 && g.1 1 0 == 1 && g.1 1 1 == 1) ||
       (g.1 0 0 == 1 && g.1 0 1 == 1 && g.1 1 0 == 1 && g.1 1 1 == 0)
    then 1 else Multiplicative.ofAdd 1
  map_one' := by decide
  map_mul' g1 g2 := by
    rcases gl2_cases g1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases gl2_cases g2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

lemma sgnGL2Hom_gW : sgnGL2Hom gW = 1 := by decide
lemma sgnGL2Hom_gW2 : sgnGL2Hom gW2 = 1 := by decide
lemma sgnGL2Hom_gJ : sgnGL2Hom gJ = Multiplicative.ofAdd 1 := by decide
lemma sgnGL2Hom_gB1 : sgnGL2Hom gB1 = Multiplicative.ofAdd 1 := by decide
lemma sgnGL2Hom_gB2 : sgnGL2Hom gB2 = Multiplicative.ofAdd 1 := by decide

lemma sgnGL2Hom_conj (c g : GL2) : sgnGL2Hom (c * g * c⁻¹) = sgnGL2Hom g := by
  rw [map_mul, map_mul, map_inv]
  rcases zmod2_cases (Multiplicative.toAdd (sgnGL2Hom c)) with h1 | h1 <;>
  rcases zmod2_cases (Multiplicative.toAdd (sgnGL2Hom g)) with h2 | h2
  all_goals
    have hc : sgnGL2Hom c = Multiplicative.ofAdd (Multiplicative.toAdd (sgnGL2Hom c)) := rfl
    have hg : sgnGL2Hom g = Multiplicative.ofAdd (Multiplicative.toAdd (sgnGL2Hom g)) := rfl
    rw [hc, hg, h1, h2]
    decide

lemma hom_GL2_to_C2 (h : GL2 →* C2) (g : GL2) :
    h g = if sgnGL2Hom g = 1 then 1 else h gJ := by
  have hw2 : h gW ^ 2 = 1 := by
    rcases zmod2_cases (Multiplicative.toAdd (h gW)) with hz | hz
    · change Multiplicative.ofAdd (Multiplicative.toAdd (h gW)) ^ 2 = 1; rw [hz]; decide
    · change Multiplicative.ofAdd (Multiplicative.toAdd (h gW)) ^ 2 = 1; rw [hz]; decide
  have hw3 : h gW ^ 3 = 1 := by
    rw [← map_pow]
    have hg : gW ^ 3 = 1 := Units.ext (by decide)
    rw [hg, map_one]
  have hw1 : h gW = 1 := by
    calc h gW = h gW ^ 3 * (h gW ^ 2)⁻¹ := by group
      _ = 1 := by rw [hw3, hw2, inv_one, mul_one]
  rcases gl2_cases g with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [if_pos (sgnGL2Hom.map_one), map_one]
  · rw [if_pos sgnGL2Hom_gW, hw1]
  · have h2 : gW2 = gW * gW := Units.ext (by decide)
    rw [if_pos sgnGL2Hom_gW2, h2, map_mul, hw1, mul_one]
  · rw [if_neg (by rw [sgnGL2Hom_gJ]; decide)]
  · have h2 : gB1 = gW * gW * gJ := Units.ext (by decide)
    rw [if_neg (by rw [sgnGL2Hom_gB1]; decide), h2, map_mul, map_mul, hw1, mul_one, one_mul]
  · have h2 : gB2 = gW * gJ := Units.ext (by decide)
    rw [if_neg (by rw [sgnGL2Hom_gB2]; decide), h2, map_mul, hw1, one_mul]

lemma c2Pow_sq_eq_one {r : ℕ} (v : C2Pow r) : v ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  ext i
  rw [toAdd_pow, toAdd_one]
  have hz : ∀ x : ZMod 2, 2 • x = 0 := by decide
  exact hz _

lemma hom_GL2_to_C2Pow (r : ℕ) (h : GL2 →* C2Pow r) (g : GL2) :
    h g = if sgnGL2Hom g = 1 then 1 else h gJ := by
  have hw2 : h gW ^ 2 = 1 := c2Pow_sq_eq_one (h gW)
  have hw3 : h gW ^ 3 = 1 := by
    rw [← map_pow]
    have hg : gW ^ 3 = 1 := Units.ext (by decide)
    rw [hg, map_one]
  have hw1 : h gW = 1 := by
    calc h gW = h gW ^ 3 * (h gW ^ 2)⁻¹ := by group
      _ = 1 := by rw [hw3, hw2, inv_one, mul_one]
  rcases gl2_cases g with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [if_pos (sgnGL2Hom.map_one), map_one]
  · rw [if_pos sgnGL2Hom_gW, hw1]
  · have h2 : gW2 = gW * gW := Units.ext (by decide)
    rw [if_pos sgnGL2Hom_gW2, h2, map_mul, hw1, mul_one]
  · rw [if_neg (by rw [sgnGL2Hom_gJ]; decide)]
  · have h2 : gB1 = gW * gW * gJ := Units.ext (by decide)
    rw [if_neg (by rw [sgnGL2Hom_gB1]; decide), h2, map_mul, map_mul, hw1, mul_one, one_mul]
  · have h2 : gB2 = gW * gJ := Units.ext (by decide)
    rw [if_neg (by rw [sgnGL2Hom_gB2]; decide), h2, map_mul, hw1, one_mul]

def centerTwo (A : Type*) [Group A] : Subgroup A where
  carrier := {z : A | z ∈ Subgroup.center A ∧ z ^ 2 = 1}
  mul_mem' := by
    rintro x y ⟨hx, hx2⟩ ⟨hy, hy2⟩
    refine ⟨Subgroup.mul_mem _ hx hy, ?_⟩
    have hc : x * y = y * x := (Subgroup.mem_center_iff.mp hx y).symm
    calc (x * y) ^ 2 = x * y * (x * y) := sq (x * y)
      _ = x * (y * x) * y := by group
      _ = x * (x * y) * y := by rw [hc]
      _ = x ^ 2 * y ^ 2 := by rw [sq, sq]; group
      _ = 1 := by rw [hx2, hy2, mul_one]
  one_mem' := ⟨Subgroup.one_mem _, one_pow 2⟩
  inv_mem' := by
    rintro x ⟨hx, hx2⟩
    refine ⟨Subgroup.inv_mem _ hx, ?_⟩
    rw [inv_pow, hx2, inv_one]

def centerTwoAct (A : Type*) [Group A] : MulAut A →* MulAut (centerTwo A) where
  toFun φ :=
    { toFun := fun z => ⟨φ z.1, by
        rcases z.2 with ⟨hz, hz2⟩
        refine ⟨?_, ?_⟩
        · rw [Subgroup.mem_center_iff]
          intro a
          have hc := congrArg φ (Subgroup.mem_center_iff.mp hz (φ.symm a))
          simpa [map_mul] using hc
        · rw [← map_pow, hz2, map_one]⟩
      invFun := fun z => ⟨φ.symm z.1, by
        rcases z.2 with ⟨hz, hz2⟩
        refine ⟨?_, ?_⟩
        · rw [Subgroup.mem_center_iff]
          intro a
          have hc := congrArg φ.symm (Subgroup.mem_center_iff.mp hz (φ a))
          simpa [map_mul] using hc
        · rw [← map_pow, hz2, map_one]⟩
      left_inv := fun z => Subtype.ext (φ.symm_apply_apply z.1)
      right_inv := fun z => Subtype.ext (φ.apply_symm_apply z.1)
      map_mul' := fun x y => Subtype.ext (map_mul φ x.1 y.1) }
  map_one' := by ext z; rfl
  map_mul' _ _ := by ext z; rfl

noncomputable def centerTwoSemidirectOfEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (centerTwo G ⋊[centerTwoAct G] MulAut G) ≃*
      (centerTwo H ⋊[centerTwoAct H] MulAut H) :=
  let eZ : centerTwo G ≃* centerTwo H :=
    { toFun := fun z => ⟨e z.1, by
        rcases z.2 with ⟨hz, hz2⟩
        refine ⟨Subgroup.mem_center_iff.mpr fun y => ?_, ?_⟩
        · have hc := congrArg e (Subgroup.mem_center_iff.mp hz (e.symm y))
          simpa [map_mul] using hc
        · rw [← map_pow, hz2, map_one]⟩
      invFun := fun z => ⟨e.symm z.1, by
        rcases z.2 with ⟨hz, hz2⟩
        refine ⟨Subgroup.mem_center_iff.mpr fun x => ?_, ?_⟩
        · have hc := congrArg e.symm (Subgroup.mem_center_iff.mp hz (e x))
          simpa [map_mul] using hc
        · rw [← map_pow, hz2, map_one]⟩
      left_inv := fun z => Subtype.ext (e.symm_apply_apply z.1)
      right_inv := fun z => Subtype.ext (e.apply_symm_apply z.1)
      map_mul' := fun x y => Subtype.ext (map_mul e x.1 y.1) }
  let eAut : MulAut G ≃* MulAut H := MulAut.congr e
  { toFun := fun ⟨z, φ⟩ => ⟨eZ z, eAut φ⟩
    invFun := fun ⟨z, ψ⟩ => ⟨eZ.symm z, eAut.symm ψ⟩
    left_inv := fun ⟨z, φ⟩ => SemidirectProduct.ext (eZ.symm_apply_apply z) (eAut.symm_apply_apply φ)
    right_inv := fun ⟨z, ψ⟩ => SemidirectProduct.ext (eZ.apply_symm_apply z) (eAut.apply_symm_apply ψ)
    map_mul' := fun ⟨z1, φ1⟩ ⟨z2, φ2⟩ => by
      apply SemidirectProduct.ext
      · change eZ (z1 * centerTwoAct G φ1 z2) = eZ z1 * centerTwoAct H (eAut φ1) (eZ z2)
        apply Subtype.ext
        change e (z1.1 * φ1 z2.1) = e z1.1 * e (φ1 (e.symm (e z2.1)))
        rw [map_mul, e.symm_apply_apply]
      · exact map_mul eAut φ1 φ2 }

abbrev A2 := C2Pow 2 × Multiplicative (ZMod 3)
abbrev A3 := GL2 × C2
abbrev A4 := C2Pow 2 × GL2

def actC2Pow2 : GL2 →* MulAut (C2Pow 2) where
  toFun g :=
    { toFun := fun v => Multiplicative.ofAdd (Matrix.mulVec g.1 (Multiplicative.toAdd v))
      invFun := fun v => Multiplicative.ofAdd (Matrix.mulVec g⁻¹.1 (Multiplicative.toAdd v))
      left_inv := fun v => by
        apply Multiplicative.toAdd.injective
        change Matrix.mulVec g⁻¹.1 (Matrix.mulVec g.1 (Multiplicative.toAdd v)) = Multiplicative.toAdd v
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
      right_inv := fun v => by
        apply Multiplicative.toAdd.injective
        change Matrix.mulVec g.1 (Matrix.mulVec g⁻¹.1 (Multiplicative.toAdd v)) = Multiplicative.toAdd v
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
      map_mul' := fun u v => by
        apply Multiplicative.toAdd.injective
        change Matrix.mulVec g.1 (Multiplicative.toAdd u + Multiplicative.toAdd v) =
          Matrix.mulVec g.1 (Multiplicative.toAdd u) + Matrix.mulVec g.1 (Multiplicative.toAdd v)
        exact Matrix.mulVec_add _ _ _ }
  map_one' := by
    apply MulEquiv.ext; intro v; apply Multiplicative.toAdd.injective
    change Matrix.mulVec (1 : GL2).1 (Multiplicative.toAdd v) = Multiplicative.toAdd v
    rw [Units.val_one, Matrix.one_mulVec]
  map_mul' g1 g2 := by
    apply MulEquiv.ext; intro v; apply Multiplicative.toAdd.injective
    change Matrix.mulVec (g1 * g2).1 (Multiplicative.toAdd v) =
      Matrix.mulVec g1.1 (Matrix.mulVec g2.1 (Multiplicative.toAdd v))
    rw [Units.val_mul, Matrix.mulVec_mulVec]

lemma actC2Pow2_bijective : Function.Bijective actC2Pow2 := by
  have h1 : Function.Injective actC2Pow2 := by
    intro g1 g2 h
    apply Units.ext; ext i j
    have hv := congrArg (fun f : MulAut (C2Pow 2) => Multiplicative.toAdd (f (Multiplicative.ofAdd (Pi.single j 1))) i) h
    change Matrix.mulVec g1.1 (Pi.single j 1) i = Matrix.mulVec g2.1 (Pi.single j 1) i at hv
    simpa [Matrix.mulVec_single] using hv
  have hcard : Nat.card (MulAut (C2Pow 2)) = 6 := by
    have e : MulAut (C2Pow 2) ≃* GL2 :=
      ((MulAutMultiplicative (Fin 2 → ZMod 2)).trans
        { toFun := fun φ =>
            { toAddEquiv := φ.toAdd
              map_smul' := fun c v => by
                rcases zmod2_cases c with rfl | rfl
                · change (Multiplicative.toAdd φ) ((0 : ZMod 2) • v) = (0 : ZMod 2) • (Multiplicative.toAdd φ) v
                  simp
                · change (Multiplicative.toAdd φ) ((1 : ZMod 2) • v) = (1 : ZMod 2) • (Multiplicative.toAdd φ) v
                  simp }
          invFun := fun L => Multiplicative.ofAdd L.toAddEquiv
          left_inv := fun _ => rfl
          right_inv := fun _ => LinearEquiv.ext fun _ => rfl
          map_mul' := fun _ _ => LinearEquiv.ext fun _ => rfl }).trans
        (((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Fin 2 → ZMod 2)).symm).trans
          (Units.mapEquiv (Matrix.toLinAlgEquiv' (n := Fin 2) (R := ZMod 2)).toMulEquiv).symm)
    rw [Nat.card_congr e.toEquiv, card_GL2]
  let _ : Finite (MulAut (C2Pow 2)) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ := Fintype.ofFinite GL2
  let _ := Fintype.ofFinite (MulAut (C2Pow 2))
  exact (Fintype.bijective_iff_injective_and_card actC2Pow2).mpr ⟨h1, by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_GL2, hcard]⟩

noncomputable def gl2EquivMulAutC2Pow2 : GL2 ≃* MulAut (C2Pow 2) :=
  MulEquiv.ofBijective actC2Pow2 actC2Pow2_bijective

lemma center_A3_mem (z : A3) : z ∈ Subgroup.center A3 ↔ z.1 = 1 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hz
    have hc : z.1 ∈ Subgroup.center GL2 := by
      rw [Subgroup.mem_center_iff]
      intro g
      exact congrArg Prod.fst (hz (g, 1))
    rwa [center_GL2, Subgroup.mem_bot] at hc
  · intro hz ⟨g, c⟩
    apply Prod.ext
    · change g * z.1 = z.1 * g; rw [hz, one_mul, mul_one]
    · change c * z.2 = z.2 * c; exact mul_comm c z.2

noncomputable def mulAut_A3_equiv : MulAut A3 ≃* GL2 × C2 := by
  have hfix : ∀ (φ : MulAut A3) (z : C2), φ (1, z) = (1, z) := by
    intro φ z
    rcases zmod2_cases (Multiplicative.toAdd z) with hz | hz
    · have hz1 : z = 1 := Multiplicative.toAdd.injective hz
      rw [hz1]; exact map_one φ
    · have h1 : (1, z) ∈ Subgroup.center A3 := (center_A3_mem (1, z)).mpr rfl
      have hne : ((1 : GL2), z) ≠ 1 := by
        intro h; have := congrArg (fun x : A3 => Multiplicative.toAdd x.2) h
        rw [hz] at this; exact absurd this (by decide)
      have hc : φ (1, z) ∈ Subgroup.center A3 := by
        rw [Subgroup.mem_center_iff]
        intro y
        have := congrArg φ (Subgroup.mem_center_iff.mp h1 (φ.symm y))
        simpa [map_mul] using this
      have hfst : (φ (1, z)).1 = 1 := (center_A3_mem (φ (1, z))).mp hc
      have hne' : (φ (1, z)).2 ≠ 1 := by
        intro h2; apply hne; apply φ.injective
        rw [map_one]; exact Prod.ext hfst h2
      have hz' : (φ (1, z)).2 = z := by
        have hcz : (φ (1, z)).2 = Multiplicative.ofAdd (Multiplicative.toAdd (φ (1, z)).2) := rfl
        have hz_eq : z = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective hz
        rcases zmod2_cases (Multiplicative.toAdd (φ (1, z)).2) with hb | hb
        · exfalso; apply hne'; rw [hcz, hb]; rfl
        · rw [hcz, hb, hz_eq]
      exact Prod.ext hfst hz'
  let α_of : MulAut A3 →* MulAut GL2 :=
    { toFun := fun φ =>
        have hinj : Function.Injective (fun g : GL2 => (φ (g, 1)).1) := by
          intro g1 g2 h
          dsimp only at h
          have h12 : (φ (g1 * g2⁻¹, 1)).1 = 1 := by
            have hm : (g1 * g2⁻¹, (1 : C2)) = (g1, 1) * (g2, 1)⁻¹ := Prod.ext rfl (by simp)
            rw [hm, map_mul, map_inv, Prod.fst_mul, Prod.fst_inv, h, mul_inv_cancel]
          have hc : φ (g1 * g2⁻¹, 1) ∈ Subgroup.center A3 := (center_A3_mem _).mpr h12
          have hc0 : (g1 * g2⁻¹, (1 : C2)) ∈ Subgroup.center A3 := by
            rw [Subgroup.mem_center_iff]
            intro y
            apply φ.injective
            rw [map_mul, map_mul]
            exact Subgroup.mem_center_iff.mp hc (φ y)
          have hg1 : g1 * g2⁻¹ = 1 := (center_A3_mem _).mp hc0
          exact eq_of_mul_inv_eq_one hg1
        let _ := Fintype.ofFinite GL2
        let hom : GL2 →* GL2 :=
          { toFun := fun g => (φ (g, 1)).1
            map_one' := by change (φ 1).1 = 1; rw [map_one]; rfl
            map_mul' := fun x y => by
              have hm : (x * y, (1 : C2)) = (x, 1) * (y, 1) := Prod.ext rfl (mul_one 1).symm
              rw [hm, map_mul]; rfl }
        MulEquiv.ofBijective hom ((Fintype.bijective_iff_injective_and_card hom).mpr ⟨hinj, rfl⟩)
      map_one' := by ext g; rfl
      map_mul' φ1 φ2 := by
        apply MulEquiv.ext; intro g
        change (φ1 (φ2 (g, 1))).1 = (φ1 ((φ2 (g, 1)).1, 1)).1
        have hp : φ2 (g, 1) = ((φ2 (g, 1)).1, 1) * (1, (φ2 (g, 1)).2) := by ext <;> simp
        conv_lhs => rw [hp, map_mul, Prod.fst_mul, hfix φ1 (φ2 (g, 1)).2, mul_one] }
  let toFun : MulAut A3 →* GL2 × C2 :=
    { toFun := fun φ => (mulAutGL2Equiv (α_of φ), (φ (gJ, 1)).2)
      map_one' := by
        apply Prod.ext
        · change mulAutGL2Equiv (α_of 1) = 1; rw [map_one, map_one]
        · change ((1 : MulAut A3) (gJ, 1)).2 = 1; rfl
      map_mul' φ1 φ2 := by
        apply Prod.ext
        · change mulAutGL2Equiv (α_of (φ1 * φ2)) = mulAutGL2Equiv (α_of φ1) * mulAutGL2Equiv (α_of φ2)
          rw [map_mul, map_mul]
        · change (φ1 (φ2 (gJ, 1))).2 = (φ1 (gJ, 1)).2 * (φ2 (gJ, 1)).2
          have hp : φ2 (gJ, 1) = ((φ2 (gJ, 1)).1, 1) * (1, (φ2 (gJ, 1)).2) := Prod.ext (mul_one _).symm (one_mul _).symm
          conv_lhs => rw [hp, map_mul, Prod.snd_mul, hfix φ1 (φ2 (gJ, 1)).2]
          let s1 : GL2 →* C2 :=
            { toFun := fun g => (φ1 (g, 1)).2
              map_one' := by change (φ1 1).2 = 1; rw [map_one]; rfl
              map_mul' := fun x y => by
                have hm : (x * y, (1 : C2)) = (x, 1) * (y, 1) := Prod.ext rfl (mul_one 1).symm
                rw [hm, map_mul]; rfl }
          have hs1 : s1 ((φ2 (gJ, 1)).1) = s1 gJ := by
            rw [hom_GL2_to_C2 s1, hom_GL2_to_C2 s1]
            have hconj : ∃ c : GL2, (φ2 (gJ, 1)).1 = c * gJ * c⁻¹ := by
              obtain ⟨c, hc⟩ := mulAut_GL2_surjective (α_of φ2)
              refine ⟨c, ?_⟩
              exact congrArg (fun f : MulAut GL2 => f gJ) hc
            obtain ⟨c, hc⟩ := hconj
            rw [hc, sgnGL2Hom_conj, if_neg (by rw [sgnGL2Hom_gJ]; decide)]
          exact congrArg (· * (φ2 (gJ, 1)).2) hs1 }
  let invFun : GL2 × C2 → MulAut A3 := fun ⟨c, t⟩ =>
    { toFun := fun ⟨g, z⟩ => (c * g * c⁻¹, z * (if t = 1 then 1 else sgnGL2Hom g))
      invFun := fun ⟨g, z⟩ => (c⁻¹ * g * c, z * (if t = 1 then 1 else sgnGL2Hom g))
      left_inv := fun ⟨g, z⟩ => by
        dsimp only
        apply Prod.ext
        · group
        · rw [sgnGL2Hom_conj]
          split_ifs
          · simp
          · calc z * sgnGL2Hom g * sgnGL2Hom g = z * (sgnGL2Hom g ^ 2) := by rw [sq, mul_assoc]
              _ = z := by
                have hs2 : sgnGL2Hom g ^ 2 = 1 := by
                  rcases zmod2_cases (Multiplicative.toAdd (sgnGL2Hom g)) with h | h
                  · change Multiplicative.ofAdd (Multiplicative.toAdd (sgnGL2Hom g)) ^ 2 = 1; rw [h]; decide
                  · change Multiplicative.ofAdd (Multiplicative.toAdd (sgnGL2Hom g)) ^ 2 = 1; rw [h]; decide
                rw [hs2, mul_one]
      right_inv := fun ⟨g, z⟩ => by
        dsimp only
        have hsconj : sgnGL2Hom (c⁻¹ * g * c) = sgnGL2Hom g := by
          have h := sgnGL2Hom_conj c⁻¹ g
          rwa [inv_inv] at h
        apply Prod.ext
        · group
        · rw [hsconj]
          split_ifs
          · simp
          · calc z * sgnGL2Hom g * sgnGL2Hom g = z * (sgnGL2Hom g ^ 2) := by rw [sq, mul_assoc]
              _ = z := by
                have hs2 : sgnGL2Hom g ^ 2 = 1 := by
                  rcases zmod2_cases (Multiplicative.toAdd (sgnGL2Hom g)) with h | h
                  · change Multiplicative.ofAdd (Multiplicative.toAdd (sgnGL2Hom g)) ^ 2 = 1; rw [h]; decide
                  · change Multiplicative.ofAdd (Multiplicative.toAdd (sgnGL2Hom g)) ^ 2 = 1; rw [h]; decide
                rw [hs2, mul_one]
      map_mul' := fun ⟨g1, z1⟩ ⟨g2, z2⟩ => by
        apply Prod.ext
        · simp only [Prod.fst_mul]; group
        · simp only [Prod.snd_mul, map_mul]
          split_ifs
          · simp
          · exact mul_mul_mul_comm z1 z2 (sgnGL2Hom g1) (sgnGL2Hom g2) }
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun φ => by
        apply MulEquiv.ext
        rintro ⟨g, z⟩
        have hm : (g, z) = (g, 1) * (1, z) := Prod.ext (mul_one g).symm (one_mul z).symm
        have h1 : ((invFun (toFun φ)) (g, 1)).1 = (φ (g, 1)).1 := by
          have hconj : MulAut.conj (mulAutGL2Equiv (α_of φ)) = α_of φ :=
            mulAutGL2Equiv.symm_apply_apply (α_of φ)
          exact congrArg (fun f : MulAut GL2 => f g) hconj
        have h2 : ((invFun (toFun φ)) (g, 1)).2 = (φ (g, 1)).2 := by
          let s : GL2 →* C2 :=
            { toFun := fun x => (φ (x, 1)).2
              map_one' := by change (φ 1).2 = 1; rw [map_one]; rfl
              map_mul' := fun x y => by
                have hxy : (x * y, (1 : C2)) = (x, 1) * (y, 1) := Prod.ext rfl (mul_one 1).symm
                rw [hxy, map_mul]; rfl }
          have hs := hom_GL2_to_C2 s g
          change 1 * (if (φ (gJ, 1)).2 = 1 then 1 else sgnGL2Hom g) = s g
          rw [one_mul, hs]
          by_cases h1' : (φ (gJ, 1)).2 = 1
          · rw [if_pos h1']; split_ifs <;> [rfl; exact h1'.symm]
          · rw [if_neg h1']
            have hc2_eq : ∀ u v : C2, u ≠ 1 → v ≠ 1 → u = v := by
              intro u v hu hv
              have hu1 : Multiplicative.toAdd u = 1 := by
                rcases zmod2_cases (Multiplicative.toAdd u) with ha | ha
                · exfalso; apply hu; exact Multiplicative.toAdd.injective ha
                · exact ha
              have hv1 : Multiplicative.toAdd v = 1 := by
                rcases zmod2_cases (Multiplicative.toAdd v) with hb | hb
                · exfalso; apply hv; exact Multiplicative.toAdd.injective hb
                · exact hb
              exact Multiplicative.toAdd.injective (hu1.trans hv1.symm)
            by_cases h2' : sgnGL2Hom g = 1
            · rw [if_pos h2', h2']
            · rw [if_neg h2']; exact hc2_eq (sgnGL2Hom g) (s gJ) h2' h1'
        have hinv_z : (invFun (toFun φ)) (g, z) =
            ((invFun (toFun φ) (g, 1)).1, z * (invFun (toFun φ) (g, 1)).2) := by
          dsimp [invFun, toFun]
          apply Prod.ext <;> simp
        rw [hinv_z, h1, h2]
        conv_rhs => rw [hm, map_mul, hfix φ z]
        change ((φ (g, 1)).1, z * (φ (g, 1)).2) = (φ (g, 1) * (1, z))
        apply Prod.ext <;> simp [mul_comm]
      right_inv := fun ⟨c, t⟩ => by
        apply Prod.ext
        · change mulAutGL2Equiv (α_of (invFun (c, t))) = c
          have hconj : α_of (invFun (c, t)) = MulAut.conj c := by
            apply MulEquiv.ext; intro g; rfl
          rw [hconj]
          have hback : mulAutGL2Equiv (MulAut.conj c) = c := by
            change (MulEquiv.ofBijective MulAut.conj _).symm (MulAut.conj c) = c
            exact MulEquiv.symm_apply_apply _ c
          exact hback
        · change 1 * (if t = 1 then 1 else sgnGL2Hom gJ) = t
          rw [one_mul, sgnGL2Hom_gJ]
          by_cases ht : t = 1
          · rw [if_pos ht, ht]
          · rw [if_neg ht]
            rcases zmod2_cases (Multiplicative.toAdd t) with ha | ha
            · exfalso; apply ht; exact Multiplicative.toAdd.injective ha
            · exact Multiplicative.toAdd.injective ha.symm
      map_mul' := toFun.map_mul' }

noncomputable def step3_4 :
    (centerTwo A3 ⋊[centerTwoAct A3] MulAut A3) ≃* A4 := by
  have hZ : centerTwo A3 ≃* Multiplicative (ZMod 2) :=
    { toFun := fun z => z.1.2
      invFun := fun t => ⟨(1, t), ⟨(center_A3_mem _).mpr rfl, by
        apply Prod.ext
        · simp
        · rcases zmod2_cases (Multiplicative.toAdd t) with ha | ha
          · have h1 : t = 1 := Multiplicative.toAdd.injective ha; rw [h1]; decide
          · have h1 : t = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective ha; rw [h1]; decide⟩⟩
      left_inv := fun z => Subtype.ext (Prod.ext ((center_A3_mem z.1).mp z.2.1).symm rfl)
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  have htriv : ∀ (φ : MulAut A3) (z : centerTwo A3), centerTwoAct A3 φ z = z := by
    intro φ z
    apply Subtype.ext
    have hz1 : z.1.1 = 1 := (center_A3_mem z.1).mp z.2.1
    have hzp : z.1 = (1, z.1.2) := Prod.ext hz1 rfl
    change φ z.1 = z.1
    rw [hzp]
    have hfix_center : ∀ (z0 : C2), φ (1, z0) = (1, z0) := by
      intro z0
      rcases zmod2_cases (Multiplicative.toAdd z0) with ha | ha
      · have h1 : z0 = 1 := Multiplicative.toAdd.injective ha; rw [h1]; exact map_one φ
      · have hc : φ (1, z0) ∈ Subgroup.center A3 := by
          rw [Subgroup.mem_center_iff]; intro y
          have h1 := congrArg φ (Subgroup.mem_center_iff.mp ((center_A3_mem (1, z0)).mpr rfl) (φ.symm y))
          simpa [map_mul] using h1
        have hfst := (center_A3_mem (φ (1, z0))).mp hc
        have hne : (φ (1, z0)).2 ≠ 1 := by
          intro h2
          have h10 : ((1 : GL2), z0) = 1 := φ.injective (by rw [map_one]; exact Prod.ext hfst h2)
          have := congrArg (fun x : A3 => Multiplicative.toAdd x.2) h10
          rw [ha] at this; exact absurd this (by decide)
        have h0 : Multiplicative.toAdd (φ (1, z0)).2 = 1 := by
          rcases zmod2_cases (Multiplicative.toAdd (φ (1, z0)).2) with hb | hb
          · exfalso; apply hne; exact Multiplicative.toAdd.injective hb
          · exact hb
        exact Prod.ext hfst (Multiplicative.toAdd.injective (h0.trans ha.symm))
    exact hfix_center z.1.2
  have eProd : (centerTwo A3 ⋊[centerTwoAct A3] MulAut A3) ≃* centerTwo A3 × MulAut A3 :=
    { toFun := fun x => (x.left, x.right)
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_mul' := fun ⟨z1, φ1⟩ ⟨z2, φ2⟩ => by
        apply Prod.ext
        · change z1 * centerTwoAct A3 φ1 z2 = z1 * z2; rw [htriv]
        · rfl }
  have ePair : C2 × C2 ≃* C2Pow 2 :=
    { toFun := fun ⟨a, b⟩ => Multiplicative.ofAdd (fun i => if i = 0 then Multiplicative.toAdd a else Multiplicative.toAdd b)
      invFun := fun v => (Multiplicative.ofAdd (Multiplicative.toAdd v 0), Multiplicative.ofAdd (Multiplicative.toAdd v 1))
      left_inv := fun ⟨a, b⟩ => by ext <;> rfl
      right_inv := fun v => by
        apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> rfl
      map_mul' := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
        apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> rfl }
  have e1 := eProd.trans (MulEquiv.prodCongr hZ mulAut_A3_equiv)
  have e2 : C2 × (GL2 × C2) ≃* (C2 × C2) × GL2 :=
    { toFun := fun ⟨a, g, b⟩ => ((a, b), g)
      invFun := fun ⟨⟨a, b⟩, g⟩ => (a, g, b)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      map_mul' := fun _ _ => rfl }
  exact (e1.trans e2).trans (MulEquiv.prodCongr ePair (MulEquiv.refl GL2))

/-- Left multiplication action of `GL2` on `M2`. -/
def act5 : GL2 →* MulAut M2 where
  toFun L :=
    { toFun := fun M => Multiplicative.ofAdd (L.1 * Multiplicative.toAdd M)
      invFun := fun M => Multiplicative.ofAdd (L⁻¹.1 * Multiplicative.toAdd M)
      left_inv := fun M => by
        apply Multiplicative.toAdd.injective
        change L⁻¹.1 * (L.1 * Multiplicative.toAdd M) = Multiplicative.toAdd M
        rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      right_inv := fun M => by
        apply Multiplicative.toAdd.injective
        change L.1 * (L⁻¹.1 * Multiplicative.toAdd M) = Multiplicative.toAdd M
        rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
      map_mul' := fun M1 M2 => by
        apply Multiplicative.toAdd.injective
        change L.1 * (Multiplicative.toAdd M1 + Multiplicative.toAdd M2) =
          L.1 * Multiplicative.toAdd M1 + L.1 * Multiplicative.toAdd M2
        exact Matrix.mul_add _ _ _ }
  map_one' := by
    apply MulEquiv.ext; intro M; apply Multiplicative.toAdd.injective
    change (1 : GL2).1 * Multiplicative.toAdd M = Multiplicative.toAdd M
    rw [Units.val_one, Matrix.one_mul]
  map_mul' L1 L2 := by
    apply MulEquiv.ext; intro M; apply Multiplicative.toAdd.injective
    change (L1 * L2).1 * Multiplicative.toAdd M = L1.1 * (L2.1 * Multiplicative.toAdd M)
    rw [Units.val_mul, Matrix.mul_assoc]

abbrev H5 := M2 ⋊[act5] GL2
abbrev A5 := H5 × GL2

def colMat (z v : C2Pow 2) : M2 :=
  Multiplicative.ofAdd (fun i j => if j = 0 then Multiplicative.toAdd z i else Multiplicative.toAdd v i)

lemma colMat_act5 (L : GL2) (z v : C2Pow 2) :
    act5 L (colMat z v) = colMat (actC2Pow2 L z) (actC2Pow2 L v) := by
  apply Multiplicative.toAdd.injective
  ext i j
  revert j
  rw [Fin.forall_fin_two]
  constructor
  · change (L.1 * Multiplicative.toAdd (colMat z v)) i 0 = Matrix.mulVec L.1 (Multiplicative.toAdd z) i
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
    rfl
  · change (L.1 * Multiplicative.toAdd (colMat z v)) i 1 = Matrix.mulVec L.1 (Multiplicative.toAdd v) i
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
    rfl

lemma center_A4_mem (x : A4) : x ∈ Subgroup.center A4 ↔ x.2 = 1 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hx
    have hc : x.2 ∈ Subgroup.center GL2 := by
      rw [Subgroup.mem_center_iff]; intro g
      exact congrArg Prod.snd (hx (1, g))
    rwa [center_GL2, Subgroup.mem_bot] at hc
  · intro hx ⟨v, g⟩
    apply Prod.ext
    · change v * x.1 = x.1 * v; exact mul_comm v x.1
    · change g * x.2 = x.2 * g; rw [hx, one_mul, mul_one]

noncomputable def step4_5 :
    (centerTwo A4 ⋊[centerTwoAct A4] MulAut A4) ≃* A5 := by
  let hZ : centerTwo A4 ≃* C2Pow 2 :=
    { toFun := fun z => z.1.1
      invFun := fun v => ⟨(v, 1), ⟨(center_A4_mem _).mpr rfl, by
        apply Prod.ext
        · exact c2Pow_sq_eq_one v
        · simp⟩⟩
      left_inv := fun z => Subtype.ext (Prod.ext rfl ((center_A4_mem z.1).mp z.2.1).symm)
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  have hpresZ : ∀ (φ : MulAut A4) (v : C2Pow 2), (φ (v, 1)).2 = 1 := by
    intro φ v
    have hc : φ (v, 1) ∈ Subgroup.center A4 := by
      rw [Subgroup.mem_center_iff]; intro y
      have h := congrArg φ (Subgroup.mem_center_iff.mp ((center_A4_mem (v, 1)).mpr rfl) (φ.symm y))
      simpa [map_mul] using h
    exact (center_A4_mem _).mp hc
  let α_of : MulAut A4 →* GL2 :=
    { toFun := fun φ =>
        have hinj : Function.Injective (fun v : C2Pow 2 => (φ (v, 1)).1) := by
          intro v1 v2 h
          have h12 : φ (v1, 1) = φ (v2, 1) := Prod.ext h ((hpresZ φ v1).trans (hpresZ φ v2).symm)
          exact congrArg Prod.fst (φ.injective h12)
        let _ := Fintype.ofFinite (C2Pow 2)
        let hom : C2Pow 2 →* C2Pow 2 :=
          { toFun := fun v => (φ (v, 1)).1
            map_one' := by change (φ 1).1 = 1; rw [map_one]; rfl
            map_mul' := fun x y => by
              have hm : (x * y, (1 : GL2)) = (x, 1) * (y, 1) := Prod.ext rfl (mul_one 1).symm
              rw [hm, map_mul]; rfl }
        gl2EquivMulAutC2Pow2.symm
          (MulEquiv.ofBijective hom ((Fintype.bijective_iff_injective_and_card hom).mpr ⟨hinj, rfl⟩))
      map_one' := by
        apply gl2EquivMulAutC2Pow2.injective
        rw [gl2EquivMulAutC2Pow2.apply_symm_apply, map_one gl2EquivMulAutC2Pow2]
        apply MulEquiv.ext; intro v; rfl
      map_mul' φ1 φ2 := by
        apply gl2EquivMulAutC2Pow2.injective
        rw [gl2EquivMulAutC2Pow2.apply_symm_apply, map_mul,
          gl2EquivMulAutC2Pow2.apply_symm_apply, gl2EquivMulAutC2Pow2.apply_symm_apply]
        apply MulEquiv.ext; intro v
        have hm : φ2 (v, 1) = ((φ2 (v, 1)).1, 1) := Prod.ext rfl (hpresZ φ2 v)
        change (φ1 (φ2 (v, 1))).1 = (φ1 ((φ2 (v, 1)).1, 1)).1
        rw [hm] }
  let β_of : MulAut A4 →* GL2 :=
    { toFun := fun φ =>
        have hinj : Function.Injective (fun g : GL2 => (φ (1, g)).2) := by
          intro g1 g2 h
          dsimp only at h
          have h12 : (φ (1, g1 * g2⁻¹)).2 = 1 := by
            have hm : ((1 : C2Pow 2), g1 * g2⁻¹) = (1, g1) * (1, g2)⁻¹ := Prod.ext (by simp) rfl
            rw [hm, map_mul, map_inv, Prod.snd_mul, Prod.snd_inv, h, mul_inv_cancel]
          have hc : φ (1, g1 * g2⁻¹) ∈ Subgroup.center A4 := (center_A4_mem _).mpr h12
          have hc0 : ((1 : C2Pow 2), g1 * g2⁻¹) ∈ Subgroup.center A4 := by
            rw [Subgroup.mem_center_iff]; intro y
            apply φ.injective; rw [map_mul, map_mul]
            exact Subgroup.mem_center_iff.mp hc (φ y)
          exact eq_of_mul_inv_eq_one ((center_A4_mem _).mp hc0)
        let _ := Fintype.ofFinite GL2
        let hom : GL2 →* GL2 :=
          { toFun := fun g => (φ (1, g)).2
            map_one' := by change (φ 1).2 = 1; rw [map_one]; rfl
            map_mul' := fun x y => by
              have hm : ((1 : C2Pow 2), x * y) = (1, x) * (1, y) := Prod.ext (mul_one 1).symm rfl
              rw [hm, map_mul]; rfl }
        mulAutGL2Equiv (MulEquiv.ofBijective hom ((Fintype.bijective_iff_injective_and_card hom).mpr ⟨hinj, rfl⟩))
      map_one' := by
        apply mulAutGL2Equiv.symm.injective
        rw [mulAutGL2Equiv.symm_apply_apply, map_one mulAutGL2Equiv.symm]
        apply MulEquiv.ext; intro g; rfl
      map_mul' φ1 φ2 := by
        apply mulAutGL2Equiv.symm.injective
        rw [mulAutGL2Equiv.symm_apply_apply, map_mul,
          mulAutGL2Equiv.symm_apply_apply, mulAutGL2Equiv.symm_apply_apply]
        apply MulEquiv.ext; intro g
        have hm : φ2 (1, g) = ((φ2 (1, g)).1, 1) * (1, (φ2 (1, g)).2) := Prod.ext (mul_one _).symm (one_mul _).symm
        change (φ1 (φ2 (1, g))).2 = (φ1 (1, (φ2 (1, g)).2)).2
        conv_lhs => rw [hm, map_mul, Prod.snd_mul, hpresZ φ1 (φ2 (1, g)).1, one_mul] }
  have hα_apply : ∀ (φ : MulAut A4) (v : C2Pow 2), actC2Pow2 (α_of φ) v = (φ (v, 1)).1 := by
    intro φ v
    have h1 : gl2EquivMulAutC2Pow2 (α_of φ) = _ := gl2EquivMulAutC2Pow2.apply_symm_apply _
    exact congrArg (fun f : MulAut (C2Pow 2) => f v) h1
  have hβ_apply : ∀ (φ : MulAut A4) (g : GL2), β_of φ * g * (β_of φ)⁻¹ = (φ (1, g)).2 := by
    intro φ g
    have h1 : mulAutGL2Equiv.symm (β_of φ) = _ := mulAutGL2Equiv.symm_apply_apply _
    exact congrArg (fun f : MulAut GL2 => f g) h1
  let toFun : (centerTwo A4 ⋊[centerTwoAct A4] MulAut A4) →* A5 :=
    { toFun := fun ⟨z, φ⟩ => (⟨colMat (hZ z) (φ (1, gJ)).1, α_of φ⟩, β_of φ)
      map_one' := by
        apply Prod.ext
        · apply SemidirectProduct.ext
          · apply Multiplicative.toAdd.injective; ext i j; revert j; rw [Fin.forall_fin_two]
            exact ⟨rfl, rfl⟩
          · exact map_one α_of
        · exact map_one β_of
      map_mul' := fun ⟨z1, φ1⟩ ⟨z2, φ2⟩ => by
        have hv12 : (⟨z1, φ1⟩ * ⟨z2, φ2⟩ : centerTwo A4 ⋊[centerTwoAct A4] MulAut A4) =
            ⟨z1 * centerTwoAct A4 φ1 z2, φ1 * φ2⟩ := rfl
        rw [hv12]
        have hz_eq : hZ (z1 * centerTwoAct A4 φ1 z2) = hZ z1 * actC2Pow2 (α_of φ1) (hZ z2) := by
          have hz2p : z2.1 = (z2.1.1, 1) := Prod.ext rfl ((center_A4_mem z2.1).mp z2.2.1)
          change z1.1.1 * (φ1 z2.1).1 = z1.1.1 * actC2Pow2 (α_of φ1) z2.1.1
          rw [hz2p, hα_apply φ1 z2.1.1]
        have hv_eq : ((φ1 * φ2) (1, gJ)).1 = (φ1 (1, gJ)).1 * actC2Pow2 (α_of φ1) (φ2 (1, gJ)).1 := by
          change (φ1 (φ2 (1, gJ))).1 = _
          have hm : φ2 (1, gJ) = ((φ2 (1, gJ)).1, 1) * (1, (φ2 (1, gJ)).2) := Prod.ext (mul_one _).symm (one_mul _).symm
          conv_lhs => rw [hm, map_mul, Prod.fst_mul, ← hα_apply φ1 (φ2 (1, gJ)).1]
          let s1 : GL2 →* C2Pow 2 :=
            { toFun := fun g => (φ1 (1, g)).1
              map_one' := by change (φ1 1).1 = 1; rw [map_one]; rfl
              map_mul' := fun x y => by
                have hxy : ((1 : C2Pow 2), x * y) = (1, x) * (1, y) := Prod.ext (mul_one 1).symm rfl
                rw [hxy, map_mul]; rfl }
          have hs1 : s1 ((φ2 (1, gJ)).2) = s1 gJ := by
            rw [hom_GL2_to_C2Pow 2 s1, hom_GL2_to_C2Pow 2 s1, ← hβ_apply φ2 gJ, sgnGL2Hom_conj,
              if_neg (by rw [sgnGL2Hom_gJ]; decide)]
          change (actC2Pow2 (α_of φ1) (φ2 (1, gJ)).1) * s1 ((φ2 (1, gJ)).2) = _
          rw [hs1]; exact mul_comm _ _
        have hcol : colMat (hZ (z1 * centerTwoAct A4 φ1 z2)) ((φ1 * φ2) (1, gJ)).1 =
            colMat (hZ z1) (φ1 (1, gJ)).1 * act5 (α_of φ1) (colMat (hZ z2) (φ2 (1, gJ)).1) := by
          rw [hz_eq, hv_eq, colMat_act5]
          apply Multiplicative.toAdd.injective
          ext i j; revert j; rw [Fin.forall_fin_two]
          exact ⟨rfl, rfl⟩
        apply Prod.ext
        · exact SemidirectProduct.ext hcol (map_mul α_of φ1 φ2)
        · exact map_mul β_of φ1 φ2 }
  let invFun : A5 → (centerTwo A4 ⋊[centerTwoAct A4] MulAut A4) := fun ⟨⟨M, A⟩, B⟩ =>
    let z0 : C2Pow 2 := Multiplicative.ofAdd (fun i => Multiplicative.toAdd M i 0)
    let v0 : C2Pow 2 := Multiplicative.ofAdd (fun i => Multiplicative.toAdd M i 1)
    let φ : MulAut A4 :=
      { toFun := fun ⟨v, g⟩ => (actC2Pow2 A v * (if sgnGL2Hom g = 1 then 1 else v0), B * g * B⁻¹)
        invFun := fun ⟨v, g⟩ => (actC2Pow2 A⁻¹ (v * (if sgnGL2Hom g = 1 then 1 else v0)), B⁻¹ * g * B)
        left_inv := fun ⟨v, g⟩ => by
          have hcancel : ∀ x : C2Pow 2, actC2Pow2 A⁻¹ (actC2Pow2 A x) = x := fun x => by
            rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
          apply Prod.ext
          · dsimp only
            rw [sgnGL2Hom_conj]
            by_cases hg : sgnGL2Hom g = 1
            · rw [if_pos hg, mul_one, mul_one, hcancel]
            · rw [if_neg hg, mul_assoc (actC2Pow2 A v), ← sq v0, c2Pow_sq_eq_one v0, mul_one, hcancel]
          · dsimp only; group
        right_inv := fun ⟨v, g⟩ => by
          have hcancel : ∀ x : C2Pow 2, actC2Pow2 A (actC2Pow2 A⁻¹ x) = x := fun x => by
            rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
          have hs : sgnGL2Hom (B⁻¹ * g * B) = sgnGL2Hom g := by
            have h := sgnGL2Hom_conj B⁻¹ g
            rwa [inv_inv] at h
          apply Prod.ext
          · dsimp only
            rw [hs]
            by_cases hg : sgnGL2Hom g = 1
            · rw [if_pos hg, mul_one, mul_one, hcancel]
            · rw [if_neg hg, hcancel, mul_assoc, ← sq v0, c2Pow_sq_eq_one v0, mul_one]
          · dsimp only; group
        map_mul' := fun ⟨x1, g1⟩ ⟨x2, g2⟩ => by
          apply Prod.ext
          · rw [Prod.fst_mul]; dsimp only
            rw [map_mul]
            rcases zmod2_cases (Multiplicative.toAdd (sgnGL2Hom g1)) with h1 | h1 <;>
            rcases zmod2_cases (Multiplicative.toAdd (sgnGL2Hom g2)) with h2 | h2
            · have s1 : sgnGL2Hom g1 = 1 := Multiplicative.toAdd.injective h1
              have s2 : sgnGL2Hom g2 = 1 := Multiplicative.toAdd.injective h2
              rw [if_pos s1, if_pos s2, if_pos (by rw [map_mul, s1, s2, mul_one]),
                mul_one, mul_one, mul_one]
            · have s1 : sgnGL2Hom g1 = 1 := Multiplicative.toAdd.injective h1
              have s2 : sgnGL2Hom g2 = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h2
              have s2' : sgnGL2Hom g2 ≠ 1 := by rw [s2]; decide
              have s12' : sgnGL2Hom (g1 * g2) ≠ 1 := by rw [map_mul, s1, one_mul]; exact s2'
              rw [if_pos s1, if_neg s2', if_neg s12', mul_one, mul_assoc]
            · have s1 : sgnGL2Hom g1 = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h1
              have s2 : sgnGL2Hom g2 = 1 := Multiplicative.toAdd.injective h2
              have s1' : sgnGL2Hom g1 ≠ 1 := by rw [s1]; decide
              have s12' : sgnGL2Hom (g1 * g2) ≠ 1 := by rw [map_mul, s2, mul_one]; exact s1'
              rw [if_neg s1', if_pos s2, if_neg s12', mul_one]
              ac_rfl
            · have s1 : sgnGL2Hom g1 = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h1
              have s2 : sgnGL2Hom g2 = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h2
              have s12 : sgnGL2Hom (g1 * g2) = 1 := by rw [map_mul, s1, s2]; decide
              have s1' : sgnGL2Hom g1 ≠ 1 := by rw [s1]; decide
              have s2' : sgnGL2Hom g2 ≠ 1 := by rw [s2]; decide
              rw [if_neg s1', if_neg s2', if_pos s12, mul_one,
                mul_mul_mul_comm (actC2Pow2 A x1) v0 (actC2Pow2 A x2) v0,
                ← sq v0, c2Pow_sq_eq_one v0, mul_one]
          · rw [Prod.snd_mul]; dsimp only; group }
    ⟨hZ.symm z0, φ⟩
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun ⟨z, φ⟩ => by
        apply SemidirectProduct.ext
        · apply Subtype.ext; apply Prod.ext
          · change (Multiplicative.ofAdd (fun i => Multiplicative.toAdd (colMat (hZ z) (φ (1, gJ)).1) i 0)) = z.1.1
            rfl
          · exact ((center_A4_mem z.1).mp z.2.1).symm
        · apply MulEquiv.ext
          rintro ⟨v, g⟩
          have hm : (v, g) = (v, 1) * (1, g) := Prod.ext (mul_one v).symm (one_mul g).symm
          rw [hm, map_mul, map_mul]
          congr 1
          · apply Prod.ext
            · change actC2Pow2 (α_of φ) v * 1 = (φ (v, 1)).1
              rw [mul_one, hα_apply φ v]
            · change β_of φ * 1 * (β_of φ)⁻¹ = (φ (v, 1)).2
              rw [mul_one, mul_inv_cancel]; exact (hpresZ φ v).symm
          · have h1 : (φ (1, g)).1 = if sgnGL2Hom g = 1 then 1 else (φ (1, gJ)).1 := by
              let s : GL2 →* C2Pow 2 :=
                { toFun := fun x => (φ (1, x)).1
                  map_one' := by change (φ 1).1 = 1; rw [map_one]; rfl
                  map_mul' := fun x y => by
                    have hxy : ((1 : C2Pow 2), x * y) = (1, x) * (1, y) := Prod.ext (mul_one 1).symm rfl
                    rw [hxy, map_mul]; rfl }
              exact hom_GL2_to_C2Pow 2 s g
            apply Prod.ext
            · dsimp [invFun, toFun, colMat]
              rw [map_one, one_mul]
              exact h1.symm
            · exact hβ_apply φ g
      right_inv := fun ⟨⟨M, A⟩, B⟩ => by
        apply Prod.ext
        · apply SemidirectProduct.ext
          · apply Multiplicative.toAdd.injective
            ext i j
            revert j
            rw [Fin.forall_fin_two]
            have hfg : ((invFun (⟨M, A⟩, B)).2 (1, gJ)).1 =
                Multiplicative.ofAdd (fun i => Multiplicative.toAdd M i 1) := by
              change actC2Pow2 A 1 * (if sgnGL2Hom gJ = 1 then 1 else _) = _
              rw [map_one, one_mul, if_neg (by rw [sgnGL2Hom_gJ]; decide)]
            refine ⟨rfl, ?_⟩
            change Multiplicative.toAdd (colMat (hZ (hZ.symm (Multiplicative.ofAdd fun i => Multiplicative.toAdd M i 0)))
                ((invFun (⟨M, A⟩, B)).2 (1, gJ)).1) i 1 = Multiplicative.toAdd M i 1
            rw [hfg]; rfl
          · apply gl2EquivMulAutC2Pow2.injective
            change gl2EquivMulAutC2Pow2 (α_of (invFun (⟨M, A⟩, B)).2) = gl2EquivMulAutC2Pow2 A
            dsimp [α_of]
            rw [gl2EquivMulAutC2Pow2.apply_symm_apply]
            apply MulEquiv.ext; intro v
            change (actC2Pow2 A v * 1) = actC2Pow2 A v; rw [mul_one]
        · apply mulAutGL2Equiv.symm.injective
          change mulAutGL2Equiv.symm (β_of (invFun (⟨M, A⟩, B)).2) = mulAutGL2Equiv.symm B
          dsimp [β_of]
          rw [mulAutGL2Equiv.symm_apply_apply]
          apply MulEquiv.ext; intro g; rfl
      map_mul' := toFun.map_mul' }



-- Part 2 of Oeisa364917M5 (to be appended to m5_tail.lean)

lemma m2_sq_eq_one (m : M2) : m ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  ext i j
  rw [toAdd_pow, toAdd_one]
  have hz : ∀ x : ZMod 2, 2 • x = 0 := by decide
  exact hz _

lemma m2_inv_eq (m : M2) : m⁻¹ = m := by
  apply inv_eq_of_mul_eq_one_right
  simpa [sq] using m2_sq_eq_one m

lemma gl2_conj_not_comm (g : GL2) (hg : g ≠ 1) :
    g ^ 2 ≠ 1 ∨ ∃ c : GL2, ¬ Commute g (c * g * c⁻¹) := by
  rcases gl2_cases g with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hg
  · left; exact Units.ext_iff.ne.mpr (by decide)
  · left; exact Units.ext_iff.ne.mpr (by decide)
  · right; exact ⟨gW, fun h => by have := congrArg Units.val h.eq; revert this; decide⟩
  · right; exact ⟨gW, fun h => by have := congrArg Units.val h.eq; revert this; decide⟩
  · right; exact ⟨gW, fun h => by have := congrArg Units.val h.eq; revert this; decide⟩

lemma gW_add_id_surj : ∀ B : Matrix (Fin 2) (Fin 2) (ZMod 2), ∃ M, gW_mat * M + M = B := by
  decide

lemma gW2_add_id_surj : ∀ B : Matrix (Fin 2) (Fin 2) (ZMod 2), ∃ M, gW2_mat * M + M = B := by
  decide

lemma gW_fix_zero : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), gW_mat * M = M → M = 0 := by
  decide

lemma gW2_fix_zero : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), gW2_mat * M = M → M = 0 := by
  decide

lemma gW_right_fix_zero : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), M * gW2_mat = M → M = 0 := by
  decide

lemma gW2_right_fix_zero : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), M * gW_mat = M → M = 0 := by
  decide

lemma gl2_inv_eq_gJ_transpose (X : GL2) : X⁻¹.1 = gJ_mat * Matrix.transpose X.1 * gJ_mat := by
  rcases gl2_cases X with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma mat2_assoc4 (A B C D E : Matrix (Fin 2) (Fin 2) (ZMod 2))
    (hAB : A * B = 1) (hDE : D * E = 1) : A * (B * (C * D)) * E = C := by
  calc A * (B * (C * D)) * E = (A * B) * C * (D * E) := by simp only [Matrix.mul_assoc]
    _ = C := by rw [hAB, hDE, Matrix.one_mul, Matrix.mul_one]

private lemma mat2_conj3 (J A B C : Matrix (Fin 2) (Fin 2) (ZMod 2)) (hJ : J * J = 1) :
    J * (A * (B * C)) * J = (J * A * J) * (J * B * J) * (J * C * J) := by
  calc J * (A * (B * C)) * J
      = J * (A * ((1 * B) * (1 * C))) * J := by rw [Matrix.one_mul, Matrix.one_mul]
    _ = J * (A * (((J * J) * B) * ((J * J) * C))) * J := by rw [hJ]
    _ = (J * A * J) * (J * B * J) * (J * C * J) := by simp only [Matrix.mul_assoc]

def sigmaM2_mat (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  gJ_mat * Matrix.transpose M * gJ_mat

lemma sigmaM2_mat_invol (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    sigmaM2_mat (sigmaM2_mat M) = M := by
  dsimp [sigmaM2_mat]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hjT : Matrix.transpose gJ_mat = gJ_mat := by decide
  have hj2 : gJ_mat * gJ_mat = 1 := by decide
  rw [hjT]
  exact mat2_assoc4 gJ_mat gJ_mat M gJ_mat gJ_mat hj2 hj2

def sigmaM2 : MulAut M2 where
  toFun M := Multiplicative.ofAdd (sigmaM2_mat (Multiplicative.toAdd M))
  invFun M := Multiplicative.ofAdd (sigmaM2_mat (Multiplicative.toAdd M))
  left_inv M := Multiplicative.toAdd.injective (sigmaM2_mat_invol _)
  right_inv M := Multiplicative.toAdd.injective (sigmaM2_mat_invol _)
  map_mul' M1 M2 := by
    apply Multiplicative.toAdd.injective
    change sigmaM2_mat (Multiplicative.toAdd M1 + Multiplicative.toAdd M2) =
      sigmaM2_mat (Multiplicative.toAdd M1) + sigmaM2_mat (Multiplicative.toAdd M2)
    dsimp [sigmaM2_mat]
    rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]

def act6 : (GL2 × GL2) →* MulAut M2 where
  toFun p :=
    { toFun := fun M => Multiplicative.ofAdd (p.1.1 * Multiplicative.toAdd M * p.2⁻¹.1)
      invFun := fun M => Multiplicative.ofAdd (p.1⁻¹.1 * Multiplicative.toAdd M * p.2.1)
      left_inv := fun M => by
        apply Multiplicative.toAdd.injective
        change p.1⁻¹.1 * (p.1.1 * Multiplicative.toAdd M * p.2⁻¹.1) * p.2.1 = Multiplicative.toAdd M
        calc p.1⁻¹.1 * (p.1.1 * Multiplicative.toAdd M * p.2⁻¹.1) * p.2.1
            = (p.1⁻¹ * p.1).1 * Multiplicative.toAdd M * (p.2⁻¹ * p.2).1 := by
                simp only [Units.val_mul, Matrix.mul_assoc]
          _ = Multiplicative.toAdd M := by
                rw [inv_mul_cancel, inv_mul_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun M => by
        apply Multiplicative.toAdd.injective
        change p.1.1 * (p.1⁻¹.1 * Multiplicative.toAdd M * p.2.1) * p.2⁻¹.1 = Multiplicative.toAdd M
        calc p.1.1 * (p.1⁻¹.1 * Multiplicative.toAdd M * p.2.1) * p.2⁻¹.1
            = (p.1 * p.1⁻¹).1 * Multiplicative.toAdd M * (p.2 * p.2⁻¹).1 := by
                simp only [Units.val_mul, Matrix.mul_assoc]
          _ = Multiplicative.toAdd M := by
                rw [mul_inv_cancel, mul_inv_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_one]
      map_mul' := fun M1 M2 => by
        apply Multiplicative.toAdd.injective
        change p.1.1 * (Multiplicative.toAdd M1 + Multiplicative.toAdd M2) * p.2⁻¹.1 =
          p.1.1 * Multiplicative.toAdd M1 * p.2⁻¹.1 + p.1.1 * Multiplicative.toAdd M2 * p.2⁻¹.1
        rw [Matrix.mul_add, Matrix.add_mul] }
  map_one' := by
    apply MulEquiv.ext; intro M; apply Multiplicative.toAdd.injective
    change (1 : GL2).1 * Multiplicative.toAdd M * (1 : GL2)⁻¹.1 = Multiplicative.toAdd M
    rw [inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
  map_mul' p1 p2 := by
    apply MulEquiv.ext; intro M; apply Multiplicative.toAdd.injective
    change (p1.1 * p2.1).1 * Multiplicative.toAdd M * (p1.2 * p2.2)⁻¹.1 =
      p1.1.1 * (p2.1.1 * Multiplicative.toAdd M * p2.2⁻¹.1) * p1.2⁻¹.1
    rw [mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [Matrix.mul_assoc]

lemma sigmaM2_act6 (L R : GL2) (m : M2) :
    sigmaM2 (act6 (L, R) m) = act6 (R, L) (sigmaM2 m) := by
  apply Multiplicative.toAdd.injective
  change sigmaM2_mat (L.1 * Multiplicative.toAdd m * R⁻¹.1) =
    R.1 * sigmaM2_mat (Multiplicative.toAdd m) * L⁻¹.1
  dsimp [sigmaM2_mat]
  have hj2 : gJ_mat * gJ_mat = 1 := by decide
  have h1 : gJ_mat * Matrix.transpose (R⁻¹.1) * gJ_mat = R.1 := by
    have h := gl2_inv_eq_gJ_transpose R⁻¹
    rw [inv_inv] at h
    exact h.symm
  have h2 : gJ_mat * Matrix.transpose L.1 * gJ_mat = L⁻¹.1 := (gl2_inv_eq_gJ_transpose L).symm
  rw [Matrix.transpose_mul, Matrix.transpose_mul,
    mat2_conj3 gJ_mat (Matrix.transpose (R⁻¹.1)) (Matrix.transpose (Multiplicative.toAdd m)) (Matrix.transpose L.1) hj2,
    h1, h2]

def swapGL2 : C2 →* MulAut (GL2 × GL2) where
  toFun t := if t = 1 then 1 else
    { toFun := fun p => (p.2, p.1)
      invFun := fun p => (p.2, p.1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ => rfl }
  map_one' := if_pos rfl
  map_mul' t1 t2 := by
    rcases zmod2_cases (Multiplicative.toAdd t1) with h1 | h1 <;>
    rcases zmod2_cases (Multiplicative.toAdd t2) with h2 | h2
    · have ht1 : t1 = 1 := Multiplicative.toAdd.injective h1
      have ht2 : t2 = 1 := Multiplicative.toAdd.injective h2
      simp [ht1, ht2]
    · have ht1 : t1 = 1 := Multiplicative.toAdd.injective h1
      have ht2 : t2 = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h2
      have hne : t2 ≠ 1 := by rw [ht2]; decide
      simp [ht1, hne]
    · have ht1 : t1 = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h1
      have ht2 : t2 = 1 := Multiplicative.toAdd.injective h2
      have hne : t1 ≠ 1 := by rw [ht1]; decide
      simp [ht2, hne]
    · have ht1 : t1 = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h1
      have ht2 : t2 = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h2
      have h12 : t1 * t2 = 1 := by rw [ht1, ht2]; decide
      have hne1 : t1 ≠ 1 := by rw [ht1]; decide
      have hne2 : t2 ≠ 1 := by rw [ht2]; decide
      simp only [h12, ↓reduceIte, hne1, hne2]
      apply MulEquiv.ext; rintro ⟨_, _⟩; rfl

abbrev K7 := (GL2 × GL2) ⋊[swapGL2] C2

def act7 : K7 →* MulAut M2 where
  toFun k := act6 k.left * (if k.right = 1 then 1 else sigmaM2)
  map_one' := by
    change act6 1 * (if (1 : C2) = 1 then 1 else sigmaM2) = 1
    rw [if_pos rfl, map_one, mul_one]
  map_mul' k1 k2 := by
    change act6 (k1.left * swapGL2 k1.right k2.left) *
      (if k1.right * k2.right = 1 then 1 else sigmaM2) =
      (act6 k1.left * (if k1.right = 1 then 1 else sigmaM2)) *
      (act6 k2.left * (if k2.right = 1 then 1 else sigmaM2))
    rw [map_mul]
    rcases zmod2_cases (Multiplicative.toAdd k1.right) with h1 | h1 <;>
    rcases zmod2_cases (Multiplicative.toAdd k2.right) with h2 | h2
    · have ht1 : k1.right = 1 := Multiplicative.toAdd.injective h1
      have ht2 : k2.right = 1 := Multiplicative.toAdd.injective h2
      rw [ht1, ht2, mul_one, if_pos rfl, map_one, MulAut.one_apply, mul_one, mul_one, mul_one]
    · have ht1 : k1.right = 1 := Multiplicative.toAdd.injective h1
      have ht2 : k2.right = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h2
      have hne2 : k2.right ≠ 1 := by rw [ht2]; decide
      rw [ht1, one_mul, if_pos rfl, if_neg hne2, map_one, MulAut.one_apply, mul_one, mul_assoc]
    · have ht1 : k1.right = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h1
      have ht2 : k2.right = 1 := Multiplicative.toAdd.injective h2
      have hne1 : k1.right ≠ 1 := by rw [ht1]; decide
      rw [ht2, mul_one, if_neg hne1, if_pos rfl, mul_one]
      apply MulEquiv.ext; intro m
      dsimp only [MulAut.mul_apply]
      have hsw : swapGL2 k1.right k2.left = (k2.left.2, k2.left.1) := by
        dsimp [swapGL2]; rw [if_neg hne1]; rfl
      rw [hsw]
      exact congrArg (act6 k1.left) (sigmaM2_act6 k2.left.1 k2.left.2 m).symm
    · have ht1 : k1.right = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h1
      have ht2 : k2.right = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h2
      have h12 : k1.right * k2.right = 1 := by rw [ht1, ht2]; decide
      have hne1 : k1.right ≠ 1 := by rw [ht1]; decide
      have hne2 : k2.right ≠ 1 := by rw [ht2]; decide
      rw [h12, if_pos rfl, if_neg hne1, if_neg hne2, mul_one]
      apply MulEquiv.ext; intro m
      dsimp only [MulAut.mul_apply]
      have hsw : swapGL2 k1.right k2.left = (k2.left.2, k2.left.1) := by
        dsimp [swapGL2]; rw [if_neg hne1]; rfl
      rw [hsw, sigmaM2_act6 k2.left.1 k2.left.2 (sigmaM2 m)]
      have hinvol : sigmaM2 (sigmaM2 m) = m := Multiplicative.toAdd.injective (sigmaM2_mat_invol _)
      rw [hinvol]

abbrev H6 := M2 ⋊[act6] (GL2 × GL2)
abbrev A6 := H6 × GL2
abbrev H7 := M2 ⋊[act7] K7
abbrev A7 := H7 × GL2

lemma act5_faith (L : GL2) (h : ∀ m : M2, act5 L m = m) : L = 1 := by
  have h1 := congrArg Multiplicative.toAdd (h (Multiplicative.ofAdd 1))
  change L.1 * 1 = 1 at h1
  rw [Matrix.mul_one] at h1
  exact Units.ext h1

lemma act5_no_fix : ∃ L : GL2, ∀ m : M2, act5 L m = m → m = 1 := by
  refine ⟨gW, fun m hm => ?_⟩
  apply Multiplicative.toAdd.injective
  exact gW_fix_zero _ (congrArg Multiplicative.toAdd hm)

lemma act6_faith (k : GL2 × GL2) (h : ∀ m : M2, act6 k m = m) : k = 1 := by
  have h1 := congrArg Multiplicative.toAdd (h (Multiplicative.ofAdd 1))
  change k.1.1 * 1 * k.2⁻¹.1 = 1 at h1
  rw [Matrix.mul_one] at h1
  have heq : k.1 = k.2 := by
    have hk := congrArg (· * k.2.1) h1
    rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one, Matrix.one_mul] at hk
    exact Units.ext hk
  have hk1 : k.1 = 1 := by
    rcases gl2_cases k.1 with h1' | h1' | h1' | h1' | h1' | h1'
    · exact h1'
    · exfalso
      have hbad : ¬ ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), gW_mat * M * gW2_mat = M := by decide
      apply hbad; intro M
      have hm := congrArg Multiplicative.toAdd (h (Multiplicative.ofAdd M))
      change k.1.1 * M * k.2⁻¹.1 = M at hm
      rw [← heq, h1'] at hm; exact hm
    · exfalso
      have hbad : ¬ ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), gW2_mat * M * gW_mat = M := by decide
      apply hbad; intro M
      have hm := congrArg Multiplicative.toAdd (h (Multiplicative.ofAdd M))
      change k.1.1 * M * k.2⁻¹.1 = M at hm
      rw [← heq, h1'] at hm; exact hm
    · exfalso
      have hbad : ¬ ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), gJ_mat * M * gJ_mat = M := by decide
      apply hbad; intro M
      have hm := congrArg Multiplicative.toAdd (h (Multiplicative.ofAdd M))
      change k.1.1 * M * k.2⁻¹.1 = M at hm
      rw [← heq, h1'] at hm; exact hm
    · exfalso
      have hbad : ¬ ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), gB1_mat * M * gB1_mat = M := by decide
      apply hbad; intro M
      have hm := congrArg Multiplicative.toAdd (h (Multiplicative.ofAdd M))
      change k.1.1 * M * k.2⁻¹.1 = M at hm
      rw [← heq, h1'] at hm; exact hm
    · exfalso
      have hbad : ¬ ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), gB2_mat * M * gB2_mat = M := by decide
      apply hbad; intro M
      have hm := congrArg Multiplicative.toAdd (h (Multiplicative.ofAdd M))
      change k.1.1 * M * k.2⁻¹.1 = M at hm
      rw [← heq, h1'] at hm; exact hm
  exact Prod.ext hk1 (heq.symm.trans hk1)

lemma act6_no_fix : ∃ k : GL2 × GL2, ∀ m : M2, act6 k m = m → m = 1 := by
  refine ⟨(gW, 1), fun m hm => ?_⟩
  apply Multiplicative.toAdd.injective
  have hm' := congrArg Multiplicative.toAdd hm
  change gW_mat * Multiplicative.toAdd m * (1 : GL2)⁻¹.1 = Multiplicative.toAdd m at hm'
  rw [inv_one, Units.val_one, Matrix.mul_one] at hm'
  exact gW_fix_zero _ hm'

lemma k6_conj_not_comm (k : GL2 × GL2) (hk : k ≠ 1) :
    k ^ 2 ≠ 1 ∨ ∃ c : GL2 × GL2, ¬ Commute k (c * k * c⁻¹) := by
  by_cases h1 : k.1 ≠ 1
  · rcases gl2_conj_not_comm k.1 h1 with hsq | ⟨c1, hc1⟩
    · left; intro h; apply hsq; exact congrArg Prod.fst h
    · right; refine ⟨(c1, 1), fun h => hc1 ?_⟩
      exact congrArg Prod.fst h.eq
  · have hk1 : k.1 = 1 := not_not.mp h1
    have h2 : k.2 ≠ 1 := fun h2 => hk (Prod.ext hk1 h2)
    rcases gl2_conj_not_comm k.2 h2 with hsq | ⟨c2, hc2⟩
    · left; intro h; apply hsq; exact congrArg Prod.snd h
    · right; refine ⟨(1, c2), fun h => hc2 ?_⟩
      exact congrArg Prod.snd h.eq

lemma act7_faith (k : K7) (h : ∀ m : M2, act7 k m = m) : k = 1 := by
  rcases zmod2_cases (Multiplicative.toAdd k.right) with ht | ht
  · have htr : k.right = 1 := Multiplicative.toAdd.injective ht
    have hleft : k.left = 1 := act6_faith k.left fun m => by
      have hm := h m
      dsimp [act7] at hm
      rw [htr, if_pos rfl, MulAut.one_apply] at hm
      exact hm
    exact SemidirectProduct.ext hleft htr
  · exfalso
    have htr : k.right = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective ht
    have hne : k.right ≠ 1 := by rw [htr]; decide
    have h1 := congrArg Multiplicative.toAdd (h (Multiplicative.ofAdd 1))
    dsimp [act7] at h1
    rw [if_neg hne] at h1
    have hs1 : sigmaM2_mat 1 = 1 := by decide
    change k.left.1.1 * sigmaM2_mat 1 * k.left.2⁻¹.1 = 1 at h1
    rw [hs1, Matrix.mul_one] at h1
    have heq : k.left.1 = k.left.2 := by
      have hk := congrArg (· * k.left.2.1) h1
      rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one, Matrix.one_mul] at hk
      exact Units.ext hk
    have hm_all : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2),
        k.left.1.1 * sigmaM2_mat M * k.left.1⁻¹.1 = M := fun M => by
      have hm := congrArg Multiplicative.toAdd (h (Multiplicative.ofAdd M))
      dsimp [act7] at hm; rw [if_neg hne] at hm
      change k.left.1.1 * sigmaM2_mat M * k.left.2⁻¹.1 = M at hm
      rwa [← heq] at hm
    rcases gl2_cases k.left.1 with hL | hL | hL | hL | hL | hL
    · have hb : ¬ ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), 1 * sigmaM2_mat M * 1 = M := by decide
      apply hb; intro M; have h := hm_all M; rwa [hL, inv_one, Units.val_one] at h
    · have hb : ¬ ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), gW_mat * sigmaM2_mat M * gW2_mat = M := by decide
      apply hb; intro M; have h := hm_all M; rw [hL] at h; exact h
    · have hb : ¬ ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), gW2_mat * sigmaM2_mat M * gW_mat = M := by decide
      apply hb; intro M; have h := hm_all M; rw [hL] at h; exact h
    · have hb : ¬ ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), gJ_mat * sigmaM2_mat M * gJ_mat = M := by decide
      apply hb; intro M; have h := hm_all M; rw [hL] at h; exact h
    · have hb : ¬ ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), gB1_mat * sigmaM2_mat M * gB1_mat = M := by decide
      apply hb; intro M; have h := hm_all M; rw [hL] at h; exact h
    · have hb : ¬ ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), gB2_mat * sigmaM2_mat M * gB2_mat = M := by decide
      apply hb; intro M; have h := hm_all M; rw [hL] at h; exact h

lemma act7_no_fix : ∃ k : K7, ∀ m : M2, act7 k m = m → m = 1 := by
  obtain ⟨k6, hk6⟩ := act6_no_fix
  refine ⟨⟨k6, 1⟩, fun m hm => ?_⟩
  apply hk6 m
  change (act6 k6 * (if (1 : C2) = 1 then 1 else sigmaM2)) m = m at hm
  rwa [if_pos rfl, mul_one] at hm

lemma k7_conj_not_comm (k : K7) (hk : k ≠ 1) :
    k ^ 2 ≠ 1 ∨ ∃ c : K7, ¬ Commute k (c * k * c⁻¹) := by
  rcases zmod2_cases (Multiplicative.toAdd k.right) with ht | ht
  · have htr : k.right = 1 := Multiplicative.toAdd.injective ht
    have hleft_ne : k.left ≠ 1 := fun hl => hk (SemidirectProduct.ext hl htr)
    rcases k6_conj_not_comm k.left hleft_ne with hsq | ⟨c6, hc6⟩
    · left; intro h; apply hsq
      have hl := congrArg SemidirectProduct.left h
      rw [sq] at hl
      change k.left * swapGL2 k.right k.left = 1 at hl
      rw [htr, map_one, MulAut.one_apply, ← sq] at hl
      exact hl
    · right; refine ⟨⟨c6, 1⟩, fun h => hc6 ?_⟩
      have hconj : (⟨c6, (1 : C2)⟩ : K7) * k * (⟨c6, 1⟩ : K7)⁻¹ = ⟨c6 * k.left * swapGL2 k.right c6⁻¹, k.right⟩ := by
        have hc_inv : (⟨c6, (1 : C2)⟩ : K7)⁻¹ = ⟨c6⁻¹, 1⟩ := by
          apply inv_eq_of_mul_eq_one_right
          apply SemidirectProduct.ext
          · change c6 * swapGL2 1 c6⁻¹ = 1; rw [map_one, MulAut.one_apply, mul_inv_cancel]
          · exact mul_one 1
        rw [hc_inv]
        apply SemidirectProduct.ext
        · change (c6 * swapGL2 1 k.left) * swapGL2 (1 * k.right) c6⁻¹ = c6 * k.left * swapGL2 k.right c6⁻¹
          rw [map_one, MulAut.one_apply, one_mul]
        · change 1 * k.right * 1 = k.right; simp
      have hl := congrArg SemidirectProduct.left h.eq
      rw [hconj] at hl
      change k.left * swapGL2 k.right (c6 * k.left * swapGL2 k.right c6⁻¹) =
        (c6 * k.left * swapGL2 k.right c6⁻¹) * swapGL2 k.right k.left at hl
      rw [htr, map_one, MulAut.one_apply] at hl
      exact hl
  · have htr : k.right = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective ht
    have hne : k.right ≠ 1 := by rw [htr]; decide
    by_cases hLR : k.left.1 * k.left.2 = 1
    · right
      refine ⟨⟨(gW, 1), 1⟩, fun h => ?_⟩
      have h1 := congrArg (fun x : K7 => x.left.1) h.eq
      have hswap : ∀ p : GL2 × GL2, swapGL2 k.right p = (p.2, p.1) := fun p => by
        dsimp [swapGL2]; rw [if_neg hne]; rfl
      have hc_inv : (⟨(gW, 1), (1 : C2)⟩ : K7)⁻¹ = ⟨(gW⁻¹, 1), 1⟩ := by
        apply inv_eq_of_mul_eq_one_right
        apply SemidirectProduct.ext
        · change (gW, (1 : GL2)) * swapGL2 1 (gW⁻¹, 1) = 1
          rw [map_one, MulAut.one_apply]
          apply Prod.ext <;> simp
        · exact mul_one 1
      have hckc : (⟨(gW, 1), 1⟩ * k * (⟨(gW, 1), 1⟩ : K7)⁻¹).left =
          (gW * k.left.1, k.left.2 * gW⁻¹) := by
        rw [hc_inv]
        change ((gW, 1) * swapGL2 1 k.left) * swapGL2 (1 * k.right) (gW⁻¹, 1) = _
        rw [map_one, MulAut.one_apply, one_mul, hswap]
        apply Prod.ext
        · change (gW * k.left.1) * 1 = _; rw [mul_one]
        · change (1 * k.left.2) * gW⁻¹ = _; rw [one_mul]
      have hLHS : (k * (⟨(gW, 1), 1⟩ * k * (⟨(gW, 1), 1⟩ : K7)⁻¹)).left.1 = gW⁻¹ := by
        change k.left.1 * (swapGL2 k.right (⟨(gW, 1), 1⟩ * k * (⟨(gW, 1), 1⟩ : K7)⁻¹).left).1 = gW⁻¹
        rw [hckc, hswap]
        dsimp only
        rw [← mul_assoc, hLR, one_mul]
      have hRHS : ((⟨(gW, 1), 1⟩ * k * (⟨(gW, 1), 1⟩ : K7)⁻¹) * k).left.1 = gW := by
        change (⟨(gW, 1), 1⟩ * k * (⟨(gW, 1), 1⟩ : K7)⁻¹).left.1 *
          (swapGL2 (⟨(gW, 1), 1⟩ * k * (⟨(gW, 1), 1⟩ : K7)⁻¹).right k.left).1 = gW
        have hr : (⟨(gW, 1), 1⟩ * k * (⟨(gW, 1), 1⟩ : K7)⁻¹).right = k.right := by
          rw [hc_inv]; simp
        rw [hckc, hr, hswap]
        dsimp only
        rw [mul_assoc, hLR, mul_one]
      rw [hLHS, hRHS] at h1
      have hbad : gW⁻¹ ≠ gW := Units.ext_iff.ne.mpr (by decide)
      exact hbad h1
    · left
      intro hsq
      have hl := congrArg (fun x : K7 => x.left.1) hsq
      rw [sq] at hl
      have hswap : ∀ p : GL2 × GL2, swapGL2 k.right p = (p.2, p.1) := fun p => by
        dsimp [swapGL2]; rw [if_neg hne]; rfl
      have hl' : k.left.1 * k.left.2 = 1 := by
        change k.left.1 * (swapGL2 k.right k.left).1 = 1 at hl
        rwa [hswap] at hl
      exact hLR hl'

-- Part 3 of Oeisa364917M5 (generic splitting + H5 -> H6 -> H7)

section GenericSemidirect

variable {K : Type} [Group K] (act : K →* MulAut M2)

lemma semi_conj_inl (m0 m : M2) :
    (SemidirectProduct.inl m0 : M2 ⋊[act] K) * SemidirectProduct.inl m *
      (SemidirectProduct.inl m0)⁻¹ = SemidirectProduct.inl m := by
  apply SemidirectProduct.ext
  · change (m0 * act 1 m) * act (1 * 1) (act 1⁻¹ m0⁻¹) = m
    simp only [mul_one, map_one, MulAut.one_apply, inv_one]
    rw [mul_comm m0 m, mul_assoc, mul_inv_cancel, mul_one]
  · simp

lemma semi_conj_inl_inr (m0 : M2) (k : K) :
    (SemidirectProduct.inl m0 : M2 ⋊[act] K) * SemidirectProduct.inr k *
      (SemidirectProduct.inl m0)⁻¹ = ⟨m0 * act k m0, k⟩ := by
  apply SemidirectProduct.ext
  · change (m0 * act 1 1) * act (1 * k) (act 1⁻¹ m0⁻¹) = m0 * act k m0
    simp only [map_one, MulAut.one_apply, mul_one, one_mul, inv_one, m2_inv_eq]
  · simp

lemma semi_conj_inr_inl (k0 : K) (m : M2) :
    (SemidirectProduct.inr k0 : M2 ⋊[act] K) * SemidirectProduct.inl m *
      (SemidirectProduct.inr k0)⁻¹ = SemidirectProduct.inl (act k0 m) := by
  apply SemidirectProduct.ext
  · change (1 * act k0 m) * act (k0 * 1) (act k0⁻¹ 1⁻¹) = act k0 m
    rw [inv_one, map_one, map_one, mul_one, one_mul]
  · simp

lemma semi_conj_inr (k0 k : K) :
    (SemidirectProduct.inr k0 : M2 ⋊[act] K) * SemidirectProduct.inr k *
      (SemidirectProduct.inr k0)⁻¹ = SemidirectProduct.inr (k0 * k * k0⁻¹) := by
  apply SemidirectProduct.ext
  · change (1 * act k0 1) * act (k0 * k) (act k0⁻¹ 1⁻¹) = 1
    simp [map_one]
  · simp [mul_assoc]

lemma charM2_of_H
    (hK_conj : ∀ k : K, k ≠ 1 → k ^ 2 ≠ 1 ∨ ∃ c : K, ¬ Commute k (c * k * c⁻¹))
    (ψ : MulAut (M2 ⋊[act] K)) (m : M2) :
    ∃ m' : M2, ψ (SemidirectProduct.inl m) = SemidirectProduct.inl m' := by
  have hx2 : (SemidirectProduct.inl m : M2 ⋊[act] K) ^ 2 = 1 := by
    rw [← map_pow, m2_sq_eq_one, map_one]
  have hcomm : ∀ c : M2 ⋊[act] K,
      Commute (SemidirectProduct.inl m : M2 ⋊[act] K) (c * SemidirectProduct.inl m * c⁻¹) := by
    intro c
    have hc_m : ∃ m1 : M2, c * SemidirectProduct.inl m * c⁻¹ = SemidirectProduct.inl m1 := by
      refine ⟨act c.right m, ?_⟩
      apply SemidirectProduct.ext
      · change (c.left * act c.right m) * act (c.right * 1) (act c.right⁻¹ c.left⁻¹) = act c.right m
        rw [mul_one, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply,
          mul_comm c.left (act c.right m), mul_assoc, mul_inv_cancel, mul_one]
      · simp
    obtain ⟨m1, hm1⟩ := hc_m
    rw [hm1, Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm m m1]
  let y := ψ (SemidirectProduct.inl m)
  have hy2 : y ^ 2 = 1 := by rw [← map_pow, hx2, map_one]
  have hycomm : ∀ d : M2 ⋊[act] K, Commute y (d * y * d⁻¹) := fun d => by
    have h := (hcomm (ψ.symm d)).map ψ
    simpa [y, map_mul, map_inv] using h
  have hyk : y.right = 1 := by
    by_contra hk
    rcases hK_conj y.right hk with hsq | ⟨c, hc⟩
    · apply hsq
      have h := congrArg SemidirectProduct.right hy2
      simpa [sq] using h
    · apply hc
      have h := congrArg SemidirectProduct.right (hycomm (SemidirectProduct.inr c)).eq
      simpa [Commute, SemiconjBy, mul_assoc] using h
  exact ⟨y.left, SemidirectProduct.ext rfl hyk⟩

lemma charM2_prod
    (hK_conj : ∀ k : K, k ≠ 1 → k ^ 2 ≠ 1 ∨ ∃ c : K, ¬ Commute k (c * k * c⁻¹))
    (Θ : MulAut ((M2 ⋊[act] K) × GL2)) (m : M2) :
    ∃ m' : M2, Θ (SemidirectProduct.inl m, 1) = (SemidirectProduct.inl m', 1) := by
  have hx2 : ((SemidirectProduct.inl m : M2 ⋊[act] K), (1 : GL2)) ^ 2 = 1 := by
    apply Prod.ext
    · change (SemidirectProduct.inl m : M2 ⋊[act] K) ^ 2 = 1
      rw [← map_pow, m2_sq_eq_one, map_one]
    · simp
  have hcomm : ∀ c : (M2 ⋊[act] K) × GL2,
      Commute ((SemidirectProduct.inl m : M2 ⋊[act] K), (1 : GL2))
        (c * (SemidirectProduct.inl m, 1) * c⁻¹) := by
    intro c
    have hc_m : ∃ m1 : M2, c.1 * SemidirectProduct.inl m * c.1⁻¹ = SemidirectProduct.inl m1 := by
      refine ⟨act c.1.right m, ?_⟩
      apply SemidirectProduct.ext
      · change (c.1.left * act c.1.right m) * act (c.1.right * 1) (act c.1.right⁻¹ c.1.left⁻¹) = act c.1.right m
        rw [mul_one, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply,
          mul_comm c.1.left (act c.1.right m), mul_assoc, mul_inv_cancel, mul_one]
      · simp
    obtain ⟨m1, hm1⟩ := hc_m
    have hcm : c * (SemidirectProduct.inl m, (1 : GL2)) * c⁻¹ = (SemidirectProduct.inl m1, 1) := by
      apply Prod.ext
      · exact hm1
      · simp
    rw [hcm, Commute, SemiconjBy]
    apply Prod.ext
    · change SemidirectProduct.inl m * SemidirectProduct.inl m1 =
        SemidirectProduct.inl m1 * SemidirectProduct.inl m
      rw [← map_mul, ← map_mul, mul_comm m m1]
    · simp
  let y := Θ (SemidirectProduct.inl m, 1)
  have hy2 : y ^ 2 = 1 := by rw [← map_pow, hx2, map_one]
  have hycomm : ∀ d : (M2 ⋊[act] K) × GL2, Commute y (d * y * d⁻¹) := fun d => by
    have h := (hcomm (Θ.symm d)).map Θ
    simpa [y, map_mul, map_inv] using h
  have hyk : y.1.right = 1 := by
    by_contra hk
    rcases hK_conj y.1.right hk with hsq | ⟨c, hc⟩
    · apply hsq
      have h := congrArg (fun x : (M2 ⋊[act] K) × GL2 => x.1.right) hy2
      simpa [sq] using h
    · apply hc
      have h := congrArg (fun x : (M2 ⋊[act] K) × GL2 => x.1.right) (hycomm (SemidirectProduct.inr c, 1)).eq
      simpa [Commute, SemiconjBy, mul_assoc] using h
  have hyg : y.2 = 1 := by
    by_contra hg
    rcases gl2_conj_not_comm y.2 hg with hsq | ⟨c, hc⟩
    · apply hsq
      exact congrArg Prod.snd hy2
    · apply hc
      have h := congrArg Prod.snd (hycomm (1, c)).eq
      simpa [Commute, SemiconjBy, mul_assoc] using h
  exact ⟨y.1.left, Prod.ext (SemidirectProduct.ext rfl hyk) hyg⟩

lemma center_H_eq_bot
    (hK_faith : ∀ k : K, (∀ m : M2, act k m = m) → k = 1)
    (hK_no_fix : ∃ k : K, ∀ m : M2, act k m = m → m = 1) :
    Subgroup.center (M2 ⋊[act] K) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_center_iff] at hx
  have hxk : x.right = 1 := by
    apply hK_faith
    intro m
    have h1 := congrArg SemidirectProduct.left (hx (SemidirectProduct.inl m))
    have hx_p : x = ⟨x.left, x.right⟩ := SemidirectProduct.ext rfl rfl
    change m * act 1 x.left = x.left * act x.right m at h1
    rw [map_one, MulAut.one_apply, mul_comm m x.left] at h1
    exact (mul_left_cancel h1).symm
  have hxm : x.left = 1 := by
    obtain ⟨k0, hk0⟩ := hK_no_fix
    apply hk0
    have h1 := congrArg SemidirectProduct.left (hx (SemidirectProduct.inr k0))
    change 1 * act k0 x.left = x.left * act x.right 1 at h1
    rw [one_mul, map_one, mul_one] at h1
    exact h1
  rw [Subgroup.mem_bot]
  exact SemidirectProduct.ext hxm hxk

lemma centerTwo_prod_eq_bot {G1 G2 : Type*} [Group G1] [Group G2]
    (h1 : Subgroup.center G1 = ⊥) (h2 : Subgroup.center G2 = ⊥) :
    centerTwo (G1 × G2) = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨x, y⟩ ⟨hxy, _⟩
  rw [Subgroup.mem_center_iff] at hxy
  have hx : x ∈ Subgroup.center G1 := Subgroup.mem_center_iff.mpr fun a => congrArg Prod.fst (hxy (a, 1))
  have hy : y ∈ Subgroup.center G2 := Subgroup.mem_center_iff.mpr fun b => congrArg Prod.snd (hxy (1, b))
  rw [h1, Subgroup.mem_bot] at hx
  rw [h2, Subgroup.mem_bot] at hy
  rw [Subgroup.mem_bot]; exact Prod.ext hx hy

noncomputable def mulAut_H_prod_GL2
    (hK_faith : ∀ k : K, (∀ m : M2, act k m = m) → k = 1)
    (hK_no_fix : ∃ k : K, ∀ m : M2, act k m = m → m = 1)
    (hK_conj : ∀ k : K, k ≠ 1 → k ^ 2 ≠ 1 ∨ ∃ c : K, ¬ Commute k (c * k * c⁻¹)) :
    MulAut ((M2 ⋊[act] K) × GL2) ≃* MulAut (M2 ⋊[act] K) × GL2 := by
  have hcent_in : ∀ (Θ : MulAut ((M2 ⋊[act] K) × GL2)) (g : GL2),
      (Θ (1, g)).1.right = 1 := by
    intro Θ g
    apply hK_faith
    intro m
    obtain ⟨m', hm'⟩ := charM2_prod act hK_conj Θ.symm m
    have hcomm : Commute (Θ.symm (SemidirectProduct.inl m, 1)) (1, g) := by
      rw [hm', Commute, SemiconjBy]
      apply Prod.ext <;> simp
    have hΘ := hcomm.map Θ
    rw [Θ.apply_symm_apply] at hΘ
    have h1 := congrArg (fun x : (M2 ⋊[act] K) × GL2 => x.1.left) hΘ.eq
    change m * act 1 (Θ (1, g)).1.left = (Θ (1, g)).1.left * act (Θ (1, g)).1.right m at h1
    rw [map_one, MulAut.one_apply, mul_comm m _] at h1
    exact (mul_left_cancel h1).symm
  have hGL2_pres : ∀ (Θ : MulAut ((M2 ⋊[act] K) × GL2)) (g : GL2),
      ∃ g' : GL2, Θ (1, g) = (1, g') := by
    intro Θ g
    have hJ : ∃ g' : GL2, Θ (1, gJ) = (1, g') := by
      refine ⟨(Θ (1, gJ)).2, Prod.ext (SemidirectProduct.ext ?_ (hcent_in Θ gJ)) rfl⟩
      obtain ⟨k0, hk0⟩ := hK_no_fix
      apply hk0
      obtain ⟨⟨h1, g1⟩, hhit⟩ := Θ.surjective (SemidirectProduct.inr k0, 1)
      have hsplit : (h1, g1) = (h1, 1) * (1, g1) := Prod.ext (mul_one h1).symm (one_mul g1).symm
      have hk1 : (Θ (h1, 1)).1.right = k0 := by
        have h2 := congrArg (fun x : (M2 ⋊[act] K) × GL2 => x.1.right) hhit
        rw [hsplit, map_mul, Prod.fst_mul, SemidirectProduct.mul_right, hcent_in Θ g1, mul_one] at h2
        exact h2
      have hcomm : Commute (h1, (1 : GL2)) (1, gJ) := by
        rw [Commute, SemiconjBy]; apply Prod.ext <;> simp
      have hΘ := hcomm.map Θ
      have h3 := congrArg (fun x : (M2 ⋊[act] K) × GL2 => x.1.left) hΘ.eq
      change (Θ (h1, 1)).1.left * act (Θ (h1, 1)).1.right (Θ (1, gJ)).1.left =
        (Θ (1, gJ)).1.left * act (Θ (1, gJ)).1.right (Θ (h1, 1)).1.left at h3
      rw [hk1, hcent_in Θ gJ, map_one, MulAut.one_apply, mul_comm (Θ (1, gJ)).1.left _] at h3
      exact mul_left_cancel h3
    have hW : ∃ g' : GL2, Θ (1, gW) = (1, g') := by
      refine ⟨(Θ (1, gW)).2, Prod.ext (SemidirectProduct.ext ?_ (hcent_in Θ gW)) rfl⟩
      have hpow : (Θ (1, gW)) ^ 3 = 1 := by
        rw [← map_pow]
        have hg3 : ((1 : M2 ⋊[act] K), gW) ^ 3 = 1 := by
          apply Prod.ext
          · simp
          · change gW ^ 3 = 1; exact Units.ext (by decide)
        rw [hg3, map_one]
      have hm3 : (Θ (1, gW)).1 ^ 3 = 1 := congrArg Prod.fst hpow
      have hsq : (Θ (1, gW)).1.left ^ 2 = 1 := m2_sq_eq_one _
      have hm1 : (Θ (1, gW)).1 = SemidirectProduct.inl (Θ (1, gW)).1.left :=
        SemidirectProduct.ext rfl (hcent_in Θ gW)
      have hpow_m : (Θ (1, gW)).1.left ^ 3 = 1 := by
        have h := congrArg SemidirectProduct.left hm3
        rw [hm1, ← map_pow] at h
        exact h
      calc (Θ (1, gW)).1.left = (Θ (1, gW)).1.left ^ 3 * ((Θ (1, gW)).1.left ^ 2)⁻¹ := by group
        _ = 1 := by rw [hpow_m, hsq, inv_one, mul_one]
    have hgS : g ∈ Subgroup.closure ({gW, gJ} : Set GL2) := closure_GL2_WJ ▸ Subgroup.mem_top g
    induction hgS using Subgroup.closure_induction with
    | mem y hy => rcases hy with rfl | rfl; exact hW; exact hJ
    | one => refine ⟨1, ?_⟩; change Θ 1 = 1; exact map_one Θ
    | mul a b _ _ ha hb =>
      obtain ⟨a', ha'⟩ := ha
      obtain ⟨b', hb'⟩ := hb
      refine ⟨a' * b', ?_⟩
      have hm : ((1 : M2 ⋊[act] K), a * b) = (1, a) * (1, b) := Prod.ext (mul_one 1).symm rfl
      rw [hm, map_mul, ha', hb']
      exact Prod.ext (mul_one 1) rfl
    | inv a _ ha =>
      obtain ⟨a', ha'⟩ := ha
      refine ⟨a'⁻¹, ?_⟩
      have hm : ((1 : M2 ⋊[act] K), a⁻¹) = (1, a)⁻¹ := Prod.ext (inv_one).symm rfl
      rw [hm, map_inv, ha']
      exact Prod.ext inv_one rfl
  have hH_pres : ∀ (Θ : MulAut ((M2 ⋊[act] K) × GL2)) (h : M2 ⋊[act] K),
      (Θ (h, 1)).2 = 1 := by
    intro Θ h
    rw [← Subgroup.mem_bot, ← center_GL2, Subgroup.mem_center_iff]
    intro g'
    obtain ⟨g, hg⟩ := hGL2_pres Θ.symm g'
    have hcomm : Commute (h, (1 : GL2)) (Θ.symm (1, g')) := by
      rw [hg, Commute, SemiconjBy]; apply Prod.ext <;> simp
    have hΘ := hcomm.map Θ
    rw [Θ.apply_symm_apply] at hΘ
    exact (congrArg Prod.snd hΘ.eq).symm
  let e1 : MulAut ((M2 ⋊[act] K) × GL2) ≃* MulAut (M2 ⋊[act] K) × MulAut GL2 :=
    { toFun := fun Θ =>
        ( { toFun := fun h => (Θ (h, 1)).1
            invFun := fun h => (Θ.symm (h, 1)).1
            left_inv := fun h => by
              dsimp only
              have h1 := congrArg Prod.fst (Θ.symm_apply_apply (h, 1))
              have hp : Θ (h, 1) = ((Θ (h, 1)).1, 1) := Prod.ext rfl (hH_pres Θ h)
              rwa [hp] at h1
            right_inv := fun h => by
              dsimp only
              have h1 := congrArg Prod.fst (Θ.apply_symm_apply (h, 1))
              have hp : Θ.symm (h, 1) = ((Θ.symm (h, 1)).1, 1) := Prod.ext rfl (hH_pres Θ.symm h)
              rwa [hp] at h1
            map_mul' := fun h1 h2 => by
              have hm : (h1 * h2, (1 : GL2)) = (h1, 1) * (h2, 1) := Prod.ext rfl (mul_one 1).symm
              rw [hm, map_mul]; rfl },
          { toFun := fun g => (Θ (1, g)).2
            invFun := fun g => (Θ.symm (1, g)).2
            left_inv := fun g => by
              dsimp only
              obtain ⟨g', hg'⟩ := hGL2_pres Θ g
              have h1 : (1, (Θ (1, g)).2) = Θ (1, g) := by rw [hg']
              rw [h1]
              exact congrArg Prod.snd (Θ.symm_apply_apply (1, g))
            right_inv := fun g => by
              dsimp only
              obtain ⟨g', hg'⟩ := hGL2_pres Θ.symm g
              have h1 : (1, (Θ.symm (1, g)).2) = Θ.symm (1, g) := by rw [hg']
              rw [h1]
              exact congrArg Prod.snd (Θ.apply_symm_apply (1, g))
            map_mul' := fun g1 g2 => by
              have hm : ((1 : M2 ⋊[act] K), g1 * g2) = (1, g1) * (1, g2) := Prod.ext (mul_one 1).symm rfl
              rw [hm, map_mul]; rfl } )
      invFun := fun ⟨α, β⟩ =>
        { toFun := fun ⟨h, g⟩ => (α h, β g)
          invFun := fun ⟨h, g⟩ => (α.symm h, β.symm g)
          left_inv := fun ⟨h, g⟩ => Prod.ext (α.symm_apply_apply h) (β.symm_apply_apply g)
          right_inv := fun ⟨h, g⟩ => Prod.ext (α.apply_symm_apply h) (β.apply_symm_apply g)
          map_mul' := fun ⟨h1, g1⟩ ⟨h2, g2⟩ => Prod.ext (map_mul α h1 h2) (map_mul β g1 g2) }
      left_inv := fun Θ => by
        apply MulEquiv.ext; rintro ⟨h, g⟩
        have hm : (h, g) = (h, 1) * (1, g) := Prod.ext (mul_one h).symm (one_mul g).symm
        obtain ⟨g', hg'⟩ := hGL2_pres Θ g
        have hp : Θ (h, 1) = ((Θ (h, 1)).1, 1) := Prod.ext rfl (hH_pres Θ h)
        conv_rhs => rw [hm, map_mul, hp, hg']
        apply Prod.ext
        · change (Θ (h, 1)).1 = (Θ (h, 1)).1 * 1; rw [mul_one]
        · change (Θ (1, g)).2 = 1 * g'; rw [hg', one_mul]
      right_inv := fun ⟨α, β⟩ => by
        apply Prod.ext <;> apply MulEquiv.ext <;> intro x <;> rfl
      map_mul' := fun Θ1 Θ2 => by
        apply Prod.ext <;> apply MulEquiv.ext <;> intro x
        · have hp : Θ2 (x, 1) = ((Θ2 (x, 1)).1, 1) := Prod.ext rfl (hH_pres Θ2 x)
          change (Θ1 (Θ2 (x, 1))).1 = (Θ1 ((Θ2 (x, 1)).1, 1)).1
          rw [hp]
        · obtain ⟨g', hg'⟩ := hGL2_pres Θ2 x
          change (Θ1 (Θ2 (1, x))).2 = (Θ1 (1, (Θ2 (1, x)).2)).2
          rw [hg'] }
  exact e1.trans (MulEquiv.prodCongr (MulEquiv.refl _) mulAutGL2Equiv)

end GenericSemidirect


-- Part 4 of Oeisa364917M5 (m2_equiv_of_act5_comm, H5->H6, H6->H7, H7->H7, cardinalities)

lemma gl2_cases_mat (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) (hdet : M.det = 1) :
    ∃ g : GL2, g.1 = M := by
  have hm : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2), A 0 0 * A 1 1 + A 0 1 * A 1 0 = 1 →
      A = gI_mat ∨ A = gW_mat ∨ A = gW2_mat ∨ A = gJ_mat ∨ A = gB1_mat ∨ A = gB2_mat := by
    let _ : DecidableEq (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
      fun A B => decidable_of_iff (A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 1 0 = B 1 0 ∧ A 1 1 = B 1 1)
        ⟨fun h => Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [h],
         fun h => by subst h; simp⟩
    decide
  have hz : ∀ a b : ZMod 2, a - b = a + b := by decide
  rw [Matrix.det_fin_two, hz] at hdet
  rcases hm M hdet with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨gI, rfl⟩
  · exact ⟨gW, rfl⟩
  · exact ⟨gW2, rfl⟩
  · exact ⟨gJ, rfl⟩
  · exact ⟨gB1, rfl⟩
  · exact ⟨gB2, rfl⟩

lemma m2_equiv_of_act5_comm (α : MulAut M2)
    (hL : ∀ (L : GL2) (m : M2), α (act5 L m) = act5 L (α m)) :
    ∃ R : GL2, ∀ m : M2, α m = act6 (1, R) m := by
  let α_add : Matrix (Fin 2) (Fin 2) (ZMod 2) → Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    fun M => Multiplicative.toAdd (α (Multiplicative.ofAdd M))
  have hadd : ∀ A B, α_add (A + B) = α_add A + α_add B := fun A B => by
    dsimp [α_add]
    rw [map_mul]; rfl
  have hzero : α_add 0 = 0 := by
    dsimp [α_add]; change Multiplicative.toAdd (α 1) = 0; rw [map_one]; rfl
  let R_mat : Matrix (Fin 2) (Fin 2) (ZMod 2) := α_add 1
  have hL_mat : ∀ L : GL2, α_add L.1 = L.1 * R_mat := fun L => by
    have h := congrArg Multiplicative.toAdd (hL L (Multiplicative.ofAdd 1))
    change α_add (L.1 * 1) = L.1 * R_mat at h
    rwa [Matrix.mul_one] at h
  let E01 : Matrix (Fin 2) (Fin 2) (ZMod 2) := gI_mat + gB1_mat
  let E10 : Matrix (Fin 2) (Fin 2) (ZMod 2) := gI_mat + gB2_mat
  let E11 : Matrix (Fin 2) (Fin 2) (ZMod 2) := gW_mat + gJ_mat
  let E00 : Matrix (Fin 2) (Fin 2) (ZMod 2) := gI_mat + E11
  have hI1 : (1 : GL2).1 = gI_mat := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hW1 : gW.1 = gW_mat := rfl
  have hJ1 : gJ.1 = gJ_mat := rfl
  have hB11 : gB1.1 = gB1_mat := rfl
  have hB21 : gB2.1 = gB2_mat := rfl
  have hE01 : α_add E01 = E01 * R_mat := by
    dsimp [E01]; rw [← hI1, ← hB11, hadd, hL_mat 1, hL_mat gB1, Matrix.add_mul]
  have hE10 : α_add E10 = E10 * R_mat := by
    dsimp [E10]; rw [← hI1, ← hB21, hadd, hL_mat 1, hL_mat gB2, Matrix.add_mul]
  have hE11 : α_add E11 = E11 * R_mat := by
    dsimp [E11]; rw [← hW1, ← hJ1, hadd, hL_mat gW, hL_mat gJ, Matrix.add_mul]
  have hE00 : α_add E00 = E00 * R_mat := by
    dsimp [E00]; rw [← hI1, hadd, hL_mat 1, hE11, ← Matrix.add_mul]
  have hdecomp : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2),
      M = (if M 0 0 = 1 then E00 else 0) + (if M 0 1 = 1 then E01 else 0) +
          (if M 1 0 = 1 then E10 else 0) + (if M 1 1 = 1 then E11 else 0) := by
    decide
  have hall : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), α_add M = M * R_mat := by
    intro M
    conv_lhs => rw [hdecomp M]
    rw [hadd, hadd, hadd]
    have ht : ∀ (p : Prop) [Decidable p] (E : Matrix (Fin 2) (Fin 2) (ZMod 2)),
        α_add E = E * R_mat →
        α_add (if p then E else 0) = (if p then E else 0) * R_mat := fun p _ E hE => by
      by_cases hp : p
      · simp [hp, hE]
      · simp [hp, hzero]
    rw [ht _ _ hE00, ht _ _ hE01, ht _ _ hE10, ht _ _ hE11]
    rw [← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.add_mul, ← hdecomp M]
  obtain ⟨m0, hm0⟩ := α.surjective (Multiplicative.ofAdd 1)
  have hmul1 : Multiplicative.toAdd m0 * R_mat = 1 := by
    have h := congrArg Multiplicative.toAdd hm0
    change α_add (Multiplicative.toAdd m0) = 1 at h
    rwa [hall] at h
  have hdet : R_mat.det = 1 := by
    have hd := congrArg Matrix.det hmul1
    rw [Matrix.det_mul, Matrix.det_one] at hd
    rcases zmod2_cases R_mat.det with hr | hr
    · rw [hr, mul_zero] at hd; exact absurd hd (by decide)
    · exact hr
  obtain ⟨Rinv, hRinv⟩ := gl2_cases_mat R_mat hdet
  refine ⟨Rinv⁻¹, fun m => ?_⟩
  apply Multiplicative.toAdd.injective
  have h := hall (Multiplicative.toAdd m)
  change Multiplicative.toAdd (α m) = Multiplicative.toAdd m * R_mat at h
  rw [h]
  change Multiplicative.toAdd m * R_mat = (1 : GL2).1 * Multiplicative.toAdd m * (Rinv⁻¹)⁻¹.1
  rw [inv_inv, Units.val_one, Matrix.one_mul, hRinv]

def rightConjH5 : GL2 × GL2 →* MulAut H5 where
  toFun p :=
    { toFun := fun ⟨M, L⟩ => ⟨act6 p M, p.1 * L * p.1⁻¹⟩
      invFun := fun ⟨M, L⟩ => ⟨act6 p⁻¹ M, p.1⁻¹ * L * p.1⟩
      left_inv := fun ⟨M, L⟩ => by
        apply SemidirectProduct.ext
        · change act6 p⁻¹ (act6 p M) = M
          rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
        · change p.1⁻¹ * (p.1 * L * p.1⁻¹) * p.1 = L; group
      right_inv := fun ⟨M, L⟩ => by
        apply SemidirectProduct.ext
        · change act6 p (act6 p⁻¹ M) = M
          rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
        · change p.1 * (p.1⁻¹ * L * p.1) * p.1⁻¹ = L; group
      map_mul' := fun ⟨M1, L1⟩ ⟨M2, L2⟩ => by
        apply SemidirectProduct.ext
        · change act6 p (M1 * act5 L1 M2) = act6 p M1 * act5 (p.1 * L1 * p.1⁻¹) (act6 p M2)
          apply Multiplicative.toAdd.injective
          change p.1.1 * (Multiplicative.toAdd M1 + L1.1 * Multiplicative.toAdd M2) * p.2⁻¹.1 =
            p.1.1 * Multiplicative.toAdd M1 * p.2⁻¹.1 +
              (p.1 * L1 * p.1⁻¹).1 * (p.1.1 * Multiplicative.toAdd M2 * p.2⁻¹.1)
          rw [Matrix.mul_add, Matrix.add_mul]
          congr 1
          simp only [Units.val_mul]
          calc p.1.1 * (L1.1 * Multiplicative.toAdd M2) * p.2⁻¹.1
              = (p.1.1 * L1.1) * Multiplicative.toAdd M2 * p.2⁻¹.1 := by simp only [Matrix.mul_assoc]
            _ = (p.1.1 * L1.1 * (p.1⁻¹.1 * p.1.1)) * Multiplicative.toAdd M2 * p.2⁻¹.1 := by
                rw [← Units.val_mul p.1⁻¹ p.1, inv_mul_cancel, Units.val_one, Matrix.mul_one]
            _ = (p.1.1 * L1.1 * p.1⁻¹.1) * (p.1.1 * Multiplicative.toAdd M2 * p.2⁻¹.1) := by
                simp only [Matrix.mul_assoc]
        · change p.1 * (L1 * L2) * p.1⁻¹ = (p.1 * L1 * p.1⁻¹) * (p.1 * L2 * p.1⁻¹); group }
  map_one' := by
    apply MulEquiv.ext; rintro ⟨M, L⟩; apply SemidirectProduct.ext
    · change act6 1 M = M; rw [map_one, MulAut.one_apply]
    · change (1 : GL2) * L * (1 : GL2)⁻¹ = L; group
  map_mul' p1 p2 := by
    apply MulEquiv.ext; rintro ⟨M, L⟩; apply SemidirectProduct.ext
    · change act6 (p1 * p2) M = act6 p1 (act6 p2 M); rw [map_mul]; rfl
    · change (p1.1 * p2.1) * L * (p1.1 * p2.1)⁻¹ = p1.1 * (p2.1 * L * p2.1⁻¹) * p1.1⁻¹; group

private lemma phiH5_conj_comm (p : GL2 × GL2) (m : M2) :
    rightConjH5 p * MulAut.conj (SemidirectProduct.inl m) =
      MulAut.conj (SemidirectProduct.inl (act6 p m)) * rightConjH5 p := by
  apply MulEquiv.ext; rintro ⟨M', L'⟩
  dsimp only [MulAut.mul_apply, rightConjH5, MonoidHom.coe_mk, OneHom.coe_mk,
    MulEquiv.coe_mk, Equiv.coe_fn_mk, MulAut.conj_apply]
  have h1 : ∀ (z : M2) (a : M2) (b : GL2),
      (SemidirectProduct.inl z : H5) * ⟨a, b⟩ * (SemidirectProduct.inl z)⁻¹ =
        ⟨z * a * act5 b z, b⟩ := fun z a b => by
    apply SemidirectProduct.ext
    · change (z * act5 1 a) * act5 (1 * b) (act5 1⁻¹ z⁻¹) = z * a * act5 b z
      rw [map_one, MulAut.one_apply, one_mul, inv_one, map_one, MulAut.one_apply, m2_inv_eq]
    · simp
  rw [h1 m M' L', h1 (act6 p m) (act6 p M') (p.1 * L' * p.1⁻¹)]
  apply SemidirectProduct.ext
  · change act6 p (m * M' * act5 L' m) = act6 p m * act6 p M' * act5 (p.1 * L' * p.1⁻¹) (act6 p m)
    rw [map_mul, map_mul]
    congr 1
    apply Multiplicative.toAdd.injective
    change p.1.1 * (L'.1 * Multiplicative.toAdd m) * p.2⁻¹.1 =
      (p.1 * L' * p.1⁻¹).1 * (p.1.1 * Multiplicative.toAdd m * p.2⁻¹.1)
    simp only [Units.val_mul]
    calc p.1.1 * (L'.1 * Multiplicative.toAdd m) * p.2⁻¹.1
        = (p.1.1 * L'.1) * Multiplicative.toAdd m * p.2⁻¹.1 := by simp only [Matrix.mul_assoc]
      _ = (p.1.1 * L'.1 * (p.1⁻¹.1 * p.1.1)) * Multiplicative.toAdd m * p.2⁻¹.1 := by
          rw [← Units.val_mul p.1⁻¹ p.1, inv_mul_cancel, Units.val_one, Matrix.mul_one]
      _ = (p.1.1 * L'.1 * p.1⁻¹.1) * (p.1.1 * Multiplicative.toAdd m * p.2⁻¹.1) := by
          simp only [Matrix.mul_assoc]
  · rfl

def phiH5 : H6 →* MulAut H5 where
  toFun x := MulAut.conj (SemidirectProduct.inl x.left) * rightConjH5 x.right
  map_one' := by
    change MulAut.conj (SemidirectProduct.inl 1) * rightConjH5 1 = 1
    rw [map_one, map_one, map_one, mul_one]
  map_mul' x y := by
    rcases x with ⟨xL, xR⟩; rcases y with ⟨yL, yR⟩
    have hmL : (⟨xL, xR⟩ * ⟨yL, yR⟩ : H6).left = xL * act6 xR yL := rfl
    have hmR : (⟨xL, xR⟩ * ⟨yL, yR⟩ : H6).right = xR * yR := rfl
    show MulAut.conj (SemidirectProduct.inl (⟨xL, xR⟩ * ⟨yL, yR⟩ : H6).left) *
        rightConjH5 (⟨xL, xR⟩ * ⟨yL, yR⟩ : H6).right =
      (MulAut.conj (SemidirectProduct.inl xL) * rightConjH5 xR) *
        (MulAut.conj (SemidirectProduct.inl yL) * rightConjH5 yR)
    rw [hmL, hmR, map_mul, map_mul, map_mul]
    calc MulAut.conj (SemidirectProduct.inl xL) *
            MulAut.conj (SemidirectProduct.inl (act6 xR yL)) *
            (rightConjH5 xR * rightConjH5 yR)
        = MulAut.conj (SemidirectProduct.inl xL) *
            (MulAut.conj (SemidirectProduct.inl (act6 xR yL)) * rightConjH5 xR) *
            rightConjH5 yR := by group
      _ = MulAut.conj (SemidirectProduct.inl xL) *
            (rightConjH5 xR * MulAut.conj (SemidirectProduct.inl yL)) *
            rightConjH5 yR := by rw [phiH5_conj_comm xR yL]
      _ = (MulAut.conj (SemidirectProduct.inl xL) * rightConjH5 xR) *
            (MulAut.conj (SemidirectProduct.inl yL) * rightConjH5 yR) := by group

lemma phiH5_inj : Function.Injective phiH5 := by
  intro x y hxy
  have hk : x * y⁻¹ ∈ MonoidHom.ker phiH5 := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, mul_inv_cancel]
  have hker : ∀ z : H6, phiH5 z = 1 → z = 1 := by
    intro ⟨M0, p0⟩ hz
    have hp0 : p0 = 1 := by
      apply act6_faith
      intro m
      have hfm : phiH5 ⟨M0, p0⟩ (SemidirectProduct.inl m) =
          SemidirectProduct.inl (M0 * act6 p0 m * act5 (p0.1 * 1 * p0.1⁻¹) M0⁻¹) := by
        change (MulAut.conj (SemidirectProduct.inl M0)) (rightConjH5 p0 (SemidirectProduct.inl m)) = _
        have hr : rightConjH5 p0 (SemidirectProduct.inl m) =
            (⟨act6 p0 m, p0.1 * 1 * p0.1⁻¹⟩ : H5) := rfl
        rw [hr, MulAut.conj_apply]
        apply SemidirectProduct.ext
        · change (M0 * act5 1 (act6 p0 m)) * act5 (1 * (p0.1 * 1 * p0.1⁻¹)) (act5 1⁻¹ M0⁻¹) = _
          rw [map_one, MulAut.one_apply, one_mul, inv_one, map_one, MulAut.one_apply]
          rfl
        · simp
      have hm := congrArg (fun f : MulAut H5 => (f (SemidirectProduct.inl m)).left) hz
      rw [hfm] at hm
      change M0 * act6 p0 m * act5 (p0.1 * 1 * p0.1⁻¹) M0⁻¹ = m at hm
      rw [mul_one, mul_inv_cancel, map_one, MulAut.one_apply, m2_inv_eq,
        mul_comm M0 (act6 p0 m), mul_assoc, mul_comm M0 M0, ← sq M0, m2_sq_eq_one M0, mul_one] at hm
      exact hm
    have hM0 : M0 = 1 := by
      have hz' : MulAut.conj (SemidirectProduct.inl M0 : H5) = 1 := by
        have hz2 : MulAut.conj (SemidirectProduct.inl M0) * rightConjH5 p0 = 1 := hz
        rwa [hp0, map_one, mul_one] at hz2
      have hc : (SemidirectProduct.inl M0 : H5) ∈ Subgroup.center H5 := by
        rw [Subgroup.mem_center_iff]; intro a
        have h := congrArg (fun f : MulAut H5 => f a) hz'
        change (SemidirectProduct.inl M0 : H5) * a * (SemidirectProduct.inl M0)⁻¹ = a at h
        calc a * SemidirectProduct.inl M0
            = ((SemidirectProduct.inl M0 : H5) * a * (SemidirectProduct.inl M0)⁻¹) *
                SemidirectProduct.inl M0 := by rw [h]
          _ = SemidirectProduct.inl M0 * a := by rw [mul_assoc, inv_mul_cancel, mul_one]
      rw [center_H_eq_bot act5 act5_faith act5_no_fix, Subgroup.mem_bot] at hc
      exact congrArg SemidirectProduct.left hc
    exact SemidirectProduct.ext hM0 hp0
  exact eq_of_mul_inv_eq_one (hker _ (MonoidHom.mem_ker.mp hk))

private def aut_semidirect_M2 {K : Type} [Group K] {act : K →* MulAut M2}
    (φ : MulAut (M2 ⋊[act] K))
    (hpres : ∀ (θ : MulAut (M2 ⋊[act] K)) (m : M2), ∃ m' : M2, θ (SemidirectProduct.inl m) = SemidirectProduct.inl m') :
    MulAut M2 where
  toFun m := (φ (SemidirectProduct.inl m)).left
  invFun m := (φ.symm (SemidirectProduct.inl m)).left
  left_inv m := by
    obtain ⟨m', hm'⟩ := hpres φ m
    have h1 := congrArg SemidirectProduct.left (φ.symm_apply_apply (SemidirectProduct.inl m))
    have h2 : SemidirectProduct.inl (φ (SemidirectProduct.inl m)).left = φ (SemidirectProduct.inl m) := by
      rw [hm']; rfl
    dsimp only; rw [h2]; exact h1
  right_inv m := by
    obtain ⟨m', hm'⟩ := hpres φ.symm m
    have h1 := congrArg SemidirectProduct.left (φ.apply_symm_apply (SemidirectProduct.inl m))
    have h2 : SemidirectProduct.inl (φ.symm (SemidirectProduct.inl m)).left = φ.symm (SemidirectProduct.inl m) := by
      rw [hm']; rfl
    dsimp only; rw [h2]; exact h1
  map_mul' m1 m2 := by
    obtain ⟨m1', hm1'⟩ := hpres φ m1
    obtain ⟨m2', hm2'⟩ := hpres φ m2
    rw [map_mul, map_mul, hm1', hm2', ← map_mul (SemidirectProduct.inl : M2 →* M2 ⋊[act] K)]
    rfl

private lemma aut_semidirect_M2_apply {K : Type} [Group K] {act : K →* MulAut M2}
    (φ : MulAut (M2 ⋊[act] K))
    (hpres : ∀ (θ : MulAut (M2 ⋊[act] K)) (m : M2), ∃ m' : M2, θ (SemidirectProduct.inl m) = SemidirectProduct.inl m')
    (m : M2) : φ (SemidirectProduct.inl m) = SemidirectProduct.inl (aut_semidirect_M2 φ hpres m) := by
  obtain ⟨m', hm'⟩ := hpres φ m
  have h : aut_semidirect_M2 φ hpres m = m' := by
    change (φ (SemidirectProduct.inl m)).left = m'; rw [hm']; rfl
  rw [hm', h]

lemma phiH5_surj : Function.Surjective phiH5 := by
  intro ψ
  have hpresM2 : ∀ (φ : MulAut H5) (m : M2), ∃ m' : M2, φ (SemidirectProduct.inl m) = SemidirectProduct.inl m' :=
    fun φ m => charM2_of_H act5 gl2_conj_not_comm φ m
  let β_of : MulAut H5 → MulAut GL2 := fun φ =>
    have hβ_inj : Function.Injective (fun L : GL2 => (φ (SemidirectProduct.inr L)).right) := by
      intro L1 L2 h
      dsimp only at h
      have hm : SemidirectProduct.inr (L1 * L2⁻¹) = (SemidirectProduct.inr L1 : H5) * (SemidirectProduct.inr L2)⁻¹ := by
        rw [map_mul, map_inv]
      have hr : (φ (SemidirectProduct.inr (L1 * L2⁻¹))).right = 1 := by
        rw [hm, map_mul, map_inv, SemidirectProduct.mul_right, SemidirectProduct.inv_right, h, mul_inv_cancel]
      obtain ⟨m0, hm0⟩ := hpresM2 φ.symm (φ (SemidirectProduct.inr (L1 * L2⁻¹))).left
      have h1 : SemidirectProduct.inl (φ (SemidirectProduct.inr (L1 * L2⁻¹))).left =
          φ (SemidirectProduct.inr (L1 * L2⁻¹)) := SemidirectProduct.ext rfl hr.symm
      have h2 := congrArg φ hm0
      rw [φ.apply_symm_apply, h1] at h2
      have h3 := congrArg SemidirectProduct.right (φ.injective h2)
      change L1 * L2⁻¹ = 1 at h3
      exact eq_of_mul_inv_eq_one h3
    let _ := Fintype.ofFinite GL2
    let hom : GL2 →* GL2 :=
      { toFun := fun L => (φ (SemidirectProduct.inr L)).right
        map_one' := by change (φ 1).right = 1; rw [map_one]; rfl
        map_mul' := fun x y => by rw [map_mul, map_mul]; rfl }
    MulEquiv.ofBijective hom ((Fintype.bijective_iff_injective_and_card hom).mpr ⟨hβ_inj, rfl⟩)
  have hphi_inr : ∀ p : GL2 × GL2, ∀ x : H5, phiH5 (SemidirectProduct.inr p) x = rightConjH5 p x := by
    intro p x
    have h1 : (SemidirectProduct.inl (1 : M2) : H5) = 1 := SemidirectProduct.ext rfl rfl
    change (MulAut.conj (SemidirectProduct.inl (1 : M2) : H5) * rightConjH5 p) x = _
    rw [h1, map_one, one_mul]
  let L0 := mulAutGL2Equiv (β_of ψ)
  let ψ1 : MulAut H5 := (phiH5 (SemidirectProduct.inr (L0, 1)))⁻¹ * ψ
  have hψ1_R : ∀ L : GL2, (ψ1 (SemidirectProduct.inr L)).right = L := fun L => by
    have hΦ_inv : ((phiH5 (SemidirectProduct.inr (L0, 1)))⁻¹ (ψ (SemidirectProduct.inr L))).right =
        L0⁻¹ * (ψ (SemidirectProduct.inr L)).right * L0 := by
      have hinv : (phiH5 (SemidirectProduct.inr (L0, 1)))⁻¹ = phiH5 (SemidirectProduct.inr (L0⁻¹, 1)) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← map_mul, ← map_mul]
        have hmul1 : ((L0, (1 : GL2)) * (L0⁻¹, 1)) = 1 := by apply Prod.ext <;> simp
        rw [hmul1, map_one, map_one]
      rw [hinv, hphi_inr]
      rfl
    have hβ_eq : (ψ (SemidirectProduct.inr L)).right = L0 * L * L0⁻¹ := by
      have hc : MulAut.conj L0 = β_of ψ := mulAutGL2Equiv.symm_apply_apply (β_of ψ)
      exact (congrArg (fun f : MulAut GL2 => f L) hc).symm
    change ((phiH5 (SemidirectProduct.inr (L0, 1)))⁻¹ (ψ (SemidirectProduct.inr L))).right = L
    rw [hΦ_inv, hβ_eq]
    group
  obtain ⟨m0_mat, hm0_mat⟩ := gW_add_id_surj (Multiplicative.toAdd (ψ1 (SemidirectProduct.inr gW)).left)
  let m0 : M2 := Multiplicative.ofAdd m0_mat
  let ψ2 : MulAut H5 := MulAut.conj (SemidirectProduct.inl m0) * ψ1
  have hψ2_R : ∀ L : GL2, (ψ2 (SemidirectProduct.inr L)).right = L := fun L => by
    change ((SemidirectProduct.inl m0 : H5) * ψ1 (SemidirectProduct.inr L) *
      (SemidirectProduct.inl m0)⁻¹).right = L
    simp [hψ1_R L]
  have hψ2_W : (ψ2 (SemidirectProduct.inr gW)).left = 1 := by
    change ((SemidirectProduct.inl m0 : H5) * ψ1 (SemidirectProduct.inr gW) *
      (SemidirectProduct.inl m0)⁻¹).left = 1
    have hsub : ψ1 (SemidirectProduct.inr gW) = ⟨(ψ1 (SemidirectProduct.inr gW)).left, gW⟩ :=
      SemidirectProduct.ext rfl (hψ1_R gW)
    have hcalc : (SemidirectProduct.inl m0 : H5) * ⟨(ψ1 (SemidirectProduct.inr gW)).left, gW⟩ *
        (SemidirectProduct.inl m0)⁻¹ =
        ⟨m0 * (ψ1 (SemidirectProduct.inr gW)).left * act5 gW m0, gW⟩ := by
      apply SemidirectProduct.ext
      · change (m0 * act5 1 _) * act5 (1 * gW) (act5 1⁻¹ m0⁻¹) = _
        rw [map_one, MulAut.one_apply, one_mul, inv_one, map_one, MulAut.one_apply, m2_inv_eq]
      · simp
    rw [hsub, hcalc]
    apply Multiplicative.toAdd.injective
    change m0_mat + Multiplicative.toAdd (ψ1 (SemidirectProduct.inr gW)).left + gW_mat * m0_mat = 0
    have hhm : gW_mat * m0_mat + m0_mat = Multiplicative.toAdd (ψ1 (SemidirectProduct.inr gW)).left := hm0_mat
    rw [← hhm]
    ext i j
    simp only [Matrix.add_apply, Matrix.zero_apply]
    have hadd_self : ∀ x : ZMod 2, x + x = 0 := by decide
    calc m0_mat i j + ((gW_mat * m0_mat) i j + m0_mat i j) + (gW_mat * m0_mat) i j
        = (m0_mat i j + m0_mat i j) + ((gW_mat * m0_mat) i j + (gW_mat * m0_mat) i j) := by ring
      _ = 0 := by rw [hadd_self, hadd_self, add_zero]
  have hcocyc : ∀ L1 L2 : GL2,
      (ψ2 (SemidirectProduct.inr (L1 * L2))).left =
        (ψ2 (SemidirectProduct.inr L1)).left * act5 L1 (ψ2 (SemidirectProduct.inr L2)).left := by
    intro L1 L2
    have h1 : ψ2 (SemidirectProduct.inr L1) = ⟨(ψ2 (SemidirectProduct.inr L1)).left, L1⟩ :=
      SemidirectProduct.ext rfl (hψ2_R L1)
    have h2 : ψ2 (SemidirectProduct.inr L2) = ⟨(ψ2 (SemidirectProduct.inr L2)).left, L2⟩ :=
      SemidirectProduct.ext rfl (hψ2_R L2)
    rw [map_mul, map_mul, h1, h2]
    rfl
  have hψ2_J : (ψ2 (SemidirectProduct.inr gJ)).left = 1 := by
    have hgWJW : gW * gJ * gW = gJ := Units.ext (by decide)
    have h := congrArg (fun L => (ψ2 (SemidirectProduct.inr L)).left) hgWJW
    rw [hcocyc (gW * gJ) gW, hcocyc gW gJ, hψ2_W, one_mul, map_one, mul_one] at h
    have hact := congrArg Multiplicative.toAdd h
    change gW_mat * Multiplicative.toAdd (ψ2 (SemidirectProduct.inr gJ)).left =
        Multiplicative.toAdd (ψ2 (SemidirectProduct.inr gJ)).left at hact
    exact Multiplicative.toAdd.injective (gW_fix_zero _ hact)
  have hψ2_K : ∀ L : GL2, ψ2 (SemidirectProduct.inr L) = SemidirectProduct.inr L := by
    intro L
    apply SemidirectProduct.ext _ (hψ2_R L)
    change (ψ2 (SemidirectProduct.inr L)).left = 1
    have hL : L ∈ Subgroup.closure ({gW, gJ} : Set GL2) := closure_GL2_WJ ▸ Subgroup.mem_top L
    induction hL using Subgroup.closure_induction with
    | mem y hy => rcases hy with rfl | rfl; exact hψ2_W; exact hψ2_J
    | one => change (ψ2 1).left = 1; rw [map_one]; rfl
    | mul a b _ _ ha hb => rw [hcocyc a b, ha, hb, map_one, mul_one]
    | inv a _ ha =>
      have h1 : a * a⁻¹ = 1 := mul_inv_cancel a
      have h2 := congrArg (fun x => (ψ2 (SemidirectProduct.inr x)).left) h1
      rw [hcocyc a a⁻¹, ha, one_mul, map_one] at h2
      have h3 : (ψ2 1 : H5).left = 1 := by rw [map_one]; rfl
      rw [h3] at h2
      exact (act5 a).injective (by rw [map_one]; exact h2)
  let α2 : MulAut M2 := aut_semidirect_M2 ψ2 hpresM2
  have hα2_comm : ∀ (L : GL2) (m : M2), α2 (act5 L m) = act5 L (α2 m) := by
    intro L m
    have hc : (SemidirectProduct.inl (act5 L m) : H5) =
        SemidirectProduct.inr L * SemidirectProduct.inl m * (SemidirectProduct.inr L)⁻¹ :=
      (semi_conj_inr_inl act5 L m).symm
    have h1 := congrArg (fun x : H5 => (ψ2 x).left) hc
    rw [map_mul, map_mul, map_inv, hψ2_K L] at h1
    rw [aut_semidirect_M2_apply ψ2 hpresM2 m, semi_conj_inr_inl] at h1
    exact h1
  obtain ⟨R0, hR0⟩ := m2_equiv_of_act5_comm α2 hα2_comm
  have hψ2_eq : ψ2 = phiH5 (SemidirectProduct.inr (1, R0)) := by
    apply MulEquiv.ext; rintro ⟨m, L⟩
    have hm : (⟨m, L⟩ : H5) = SemidirectProduct.inl m * SemidirectProduct.inr L := by
      apply SemidirectProduct.ext <;> simp
    rw [hm, map_mul, map_mul, hψ2_K L]
    have hinl : ψ2 (SemidirectProduct.inl m) = SemidirectProduct.inl (act6 (1, R0) m) := by
      rw [aut_semidirect_M2_apply ψ2 hpresM2 m, hR0 m]
    have hinr : phiH5 (SemidirectProduct.inr (1, R0)) (SemidirectProduct.inr L) = SemidirectProduct.inr L := by
      rw [hphi_inr]
      apply SemidirectProduct.ext
      · change act6 (1, R0) 1 = 1; exact map_one _
      · change 1 * L * 1⁻¹ = L; group
    have hΦ_inl : phiH5 (SemidirectProduct.inr (1, R0)) (SemidirectProduct.inl m) =
        SemidirectProduct.inl (act6 (1, R0) m) := by
      rw [hphi_inr]
      apply SemidirectProduct.ext <;> simp [rightConjH5]
    rw [hinl, hΦ_inl, hinr]
  refine ⟨SemidirectProduct.inr (L0, 1) * (SemidirectProduct.inl m0)⁻¹ * SemidirectProduct.inr (1, R0), ?_⟩
  rw [map_mul, map_mul, map_inv, ← hψ2_eq]
  have hΦ_m0 : phiH5 (SemidirectProduct.inl m0) = MulAut.conj (SemidirectProduct.inl m0) := by
    change MulAut.conj (SemidirectProduct.inl m0) * rightConjH5 1 = _
    rw [map_one, mul_one]
  rw [hΦ_m0]
  dsimp only [ψ2, ψ1]
  group

noncomputable def mulAut_H5_equiv_H6 : MulAut H5 ≃* H6 :=
  (MulEquiv.ofBijective phiH5 ⟨phiH5_inj, phiH5_surj⟩).symm
-- Part 5 of Oeisa364917M5 (H6->H7, H7->H7, A2->A3, steps 5->6..7->8, cardinalities)

lemma gl2_ord3_comm_ord2_false (a q : GL2) (ha : a = gW ∨ a = gW2)
    (hq2 : q ^ 2 = 1) (hcomm : Commute q a) : q = 1 := by
  rcases gl2_cases q with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exfalso; have h := congrArg Units.val hq2; revert h; decide
  · exfalso; have h := congrArg Units.val hq2; revert h; decide
  · exfalso; rcases ha with rfl | rfl <;> (have h := congrArg Units.val hcomm.eq; revert h; decide)
  · exfalso; rcases ha with rfl | rfl <;> (have h := congrArg Units.val hcomm.eq; revert h; decide)
  · exfalso; rcases ha with rfl | rfl <;> (have h := congrArg Units.val hcomm.eq; revert h; decide)

lemma gl2_prod_ord3_inv_cases (p : GL2 × GL2) (ho : orderOf p = 3)
    (hinv : ∃ q : GL2 × GL2, q ^ 2 = 1 ∧ q ≠ 1 ∧ Commute q p) :
    p = (gW, 1) ∨ p = (gW2, 1) ∨ p = (1, gW) ∨ p = (1, gW2) := by
  have hp3 : p ^ 3 = 1 := by have h := pow_orderOf_eq_one p; rwa [ho] at h
  have hne : p ≠ 1 := fun h => by rw [h, orderOf_one] at ho; norm_num at ho
  have h1 : p.1 = 1 ∨ p.1 = gW ∨ p.1 = gW2 := by
    have hp13 : p.1.1 ^ 3 = 1 := by
      have h0 := congrArg (fun x : GL2 × GL2 => x.1.1) hp3
      simpa [Units.val_pow_eq_pow_val] using h0
    rcases gl2_cases p.1 with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exfalso; rw [h] at hp13; revert hp13; decide
    · exfalso; rw [h] at hp13; revert hp13; decide
    · exfalso; rw [h] at hp13; revert hp13; decide
  have h2 : p.2 = 1 ∨ p.2 = gW ∨ p.2 = gW2 := by
    have hp23 : p.2.1 ^ 3 = 1 := by
      have h0 := congrArg (fun x : GL2 × GL2 => x.2.1) hp3
      simpa [Units.val_pow_eq_pow_val] using h0
    rcases gl2_cases p.2 with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exfalso; rw [h] at hp23; revert hp23; decide
    · exfalso; rw [h] at hp23; revert hp23; decide
    · exfalso; rw [h] at hp23; revert hp23; decide
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  · exfalso; exact hne (Prod.ext h1 h2)
  · right; right; left; exact Prod.ext h1 h2
  · right; right; right; exact Prod.ext h1 h2
  · left; exact Prod.ext h1 h2
  · exfalso; obtain ⟨q, hq2, hqn, hc⟩ := hinv
    exact hqn (Prod.ext (gl2_ord3_comm_ord2_false p.1 q.1 (Or.inl h1) (congrArg Prod.fst hq2) (congrArg Prod.fst hc.eq))
      (gl2_ord3_comm_ord2_false p.2 q.2 (Or.inl h2) (congrArg Prod.snd hq2) (congrArg Prod.snd hc.eq)))
  · exfalso; obtain ⟨q, hq2, hqn, hc⟩ := hinv
    exact hqn (Prod.ext (gl2_ord3_comm_ord2_false p.1 q.1 (Or.inl h1) (congrArg Prod.fst hq2) (congrArg Prod.fst hc.eq))
      (gl2_ord3_comm_ord2_false p.2 q.2 (Or.inr h2) (congrArg Prod.snd hq2) (congrArg Prod.snd hc.eq)))
  · right; left; exact Prod.ext h1 h2
  · exfalso; obtain ⟨q, hq2, hqn, hc⟩ := hinv
    exact hqn (Prod.ext (gl2_ord3_comm_ord2_false p.1 q.1 (Or.inr h1) (congrArg Prod.fst hq2) (congrArg Prod.fst hc.eq))
      (gl2_ord3_comm_ord2_false p.2 q.2 (Or.inl h2) (congrArg Prod.snd hq2) (congrArg Prod.snd hc.eq)))
  · exfalso; obtain ⟨q, hq2, hqn, hc⟩ := hinv
    exact hqn (Prod.ext (gl2_ord3_comm_ord2_false p.1 q.1 (Or.inr h1) (congrArg Prod.fst hq2) (congrArg Prod.fst hc.eq))
      (gl2_ord3_comm_ord2_false p.2 q.2 (Or.inr h2) (congrArg Prod.snd hq2) (congrArg Prod.snd hc.eq)))

def σH6 : MulAut H6 where
  toFun x := ⟨sigmaM2 x.left, (x.right.2, x.right.1)⟩
  invFun x := ⟨sigmaM2 x.left, (x.right.2, x.right.1)⟩
  left_inv x := SemidirectProduct.ext (Multiplicative.toAdd.injective (sigmaM2_mat_invol _)) (Prod.ext rfl rfl)
  right_inv x := SemidirectProduct.ext (Multiplicative.toAdd.injective (sigmaM2_mat_invol _)) (Prod.ext rfl rfl)
  map_mul' x y := by
    apply SemidirectProduct.ext
    · change sigmaM2 (x.left * act6 x.right y.left) = sigmaM2 x.left * act6 (x.right.2, x.right.1) (sigmaM2 y.left)
      rw [map_mul, sigmaM2_act6]
    · rfl

lemma σH6_mul_σH6 : σH6 * σH6 = 1 := by
  apply MulEquiv.ext; intro x
  exact σH6.left_inv x

private lemma phiH6_conj_σ (z : H6) : σH6 * MulAut.conj z = MulAut.conj (σH6 z) * σH6 := by
  apply MulEquiv.ext; intro w
  change σH6 (z * w * z⁻¹) = σH6 z * σH6 w * (σH6 z)⁻¹
  rw [map_mul, map_mul, map_inv]

private lemma swapGL2_one (p : GL2 × GL2) : swapGL2 1 p = p := by
  rw [map_one, MulAut.one_apply]

private lemma swapGL2_ofAdd1 (p : GL2 × GL2) : swapGL2 (Multiplicative.ofAdd 1) p = (p.2, p.1) := rfl

private lemma act7_right1 (p : GL2 × GL2) : act7 ⟨p, 1⟩ = act6 p := by
  apply MulEquiv.ext; intro m; dsimp [act7]

private lemma act7_right_neg (p : GL2 × GL2) {t : C2} (ht : t ≠ 1) :
    act7 ⟨p, t⟩ = act6 p * sigmaM2 := by
  apply MulEquiv.ext; intro m; dsimp [act7]; rw [if_neg ht]

private def phiH6Fun (x : H7) : MulAut H6 :=
  MulAut.conj ⟨x.left, x.right.left⟩ * (if x.right.right = 1 then 1 else σH6)

private lemma phiH6_map_mul (x y : H7) :
    phiH6Fun (x * y) = phiH6Fun x * phiH6Fun y := by
  dsimp only [phiH6Fun]
  rcases zmod2_cases (Multiplicative.toAdd x.right.right) with h1 | h1 <;>
  rcases zmod2_cases (Multiplicative.toAdd y.right.right) with h2 | h2
  · have hx1 : x.right.right = 1 := Multiplicative.toAdd.injective h1
    have hy1 : y.right.right = 1 := Multiplicative.toAdd.injective h2
    have hxy1 : (x * y).right.right = 1 := by
      change x.right.right * y.right.right = 1; rw [hx1, hy1, mul_one]
    have hrx : x.right = ⟨x.right.left, 1⟩ := SemidirectProduct.ext rfl hx1
    have hleft : (⟨(x * y).left, (x * y).right.left⟩ : H6) =
        ⟨x.left, x.right.left⟩ * ⟨y.left, y.right.left⟩ := by
      apply SemidirectProduct.ext
      · change x.left * act7 x.right y.left = x.left * act6 x.right.left y.left
        rw [hrx, act7_right1]
      · change x.right.left * swapGL2 x.right.right y.right.left = x.right.left * y.right.left
        rw [hx1, swapGL2_one]
    rw [if_pos hxy1, if_pos hx1, if_pos hy1, mul_one, mul_one, mul_one, hleft, map_mul]
  · have hx1 : x.right.right = 1 := Multiplicative.toAdd.injective h1
    have hy1 : y.right.right = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h2
    have hyn : y.right.right ≠ 1 := by rw [hy1]; decide
    have hxyn : (x * y).right.right ≠ 1 := by
      change x.right.right * y.right.right ≠ 1; rw [hx1, one_mul]; exact hyn
    have hrx : x.right = ⟨x.right.left, 1⟩ := SemidirectProduct.ext rfl hx1
    have hleft : (⟨(x * y).left, (x * y).right.left⟩ : H6) =
        ⟨x.left, x.right.left⟩ * ⟨y.left, y.right.left⟩ := by
      apply SemidirectProduct.ext
      · change x.left * act7 x.right y.left = x.left * act6 x.right.left y.left
        rw [hrx, act7_right1]
      · change x.right.left * swapGL2 x.right.right y.right.left = x.right.left * y.right.left
        rw [hx1, swapGL2_one]
    rw [if_neg hxyn, if_pos hx1, if_neg hyn, mul_one, hleft, map_mul, mul_assoc]
  · have hx1 : x.right.right = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h1
    have hy1 : y.right.right = 1 := Multiplicative.toAdd.injective h2
    have hxn : x.right.right ≠ 1 := by rw [hx1]; decide
    have hxyn : (x * y).right.right ≠ 1 := by
      change x.right.right * y.right.right ≠ 1; rw [hy1, mul_one]; exact hxn
    have hrx : x.right = ⟨x.right.left, x.right.right⟩ := rfl
    have hleft : (⟨(x * y).left, (x * y).right.left⟩ : H6) =
        ⟨x.left, x.right.left⟩ * σH6 ⟨y.left, y.right.left⟩ := by
      apply SemidirectProduct.ext
      · change x.left * act7 x.right y.left = x.left * act6 x.right.left (sigmaM2 y.left)
        rw [hrx, act7_right_neg x.right.left hxn]; rfl
      · change x.right.left * swapGL2 x.right.right y.right.left = x.right.left * (y.right.left.2, y.right.left.1)
        rw [hx1, swapGL2_ofAdd1]
    let lx : H6 := ⟨x.left, x.right.left⟩
    let ly : H6 := ⟨y.left, y.right.left⟩
    change (⟨(x * y).left, (x * y).right.left⟩ : H6) = lx * σH6 ly at hleft
    rw [if_neg hxyn, if_neg hxn, if_pos hy1, mul_one]
    change MulAut.conj (⟨(x * y).left, (x * y).right.left⟩ : H6) * σH6 = (MulAut.conj lx * σH6) * MulAut.conj ly
    rw [hleft, map_mul, mul_assoc, ← phiH6_conj_σ ly, ← mul_assoc]
  · have hx1 : x.right.right = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h1
    have hy1 : y.right.right = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h2
    have hxn : x.right.right ≠ 1 := by rw [hx1]; decide
    have hyn : y.right.right ≠ 1 := by rw [hy1]; decide
    have hxy1 : (x * y).right.right = 1 := by
      change x.right.right * y.right.right = 1; rw [hx1, hy1]; decide
    have hrx : x.right = ⟨x.right.left, x.right.right⟩ := rfl
    have hleft : (⟨(x * y).left, (x * y).right.left⟩ : H6) =
        ⟨x.left, x.right.left⟩ * σH6 ⟨y.left, y.right.left⟩ := by
      apply SemidirectProduct.ext
      · change x.left * act7 x.right y.left = x.left * act6 x.right.left (sigmaM2 y.left)
        rw [hrx, act7_right_neg x.right.left hxn]; rfl
      · change x.right.left * swapGL2 x.right.right y.right.left = x.right.left * (y.right.left.2, y.right.left.1)
        rw [hx1, swapGL2_ofAdd1]
    let lx : H6 := ⟨x.left, x.right.left⟩
    let ly : H6 := ⟨y.left, y.right.left⟩
    change (⟨(x * y).left, (x * y).right.left⟩ : H6) = lx * σH6 ly at hleft
    rw [if_pos hxy1, if_neg hxn, if_neg hyn, mul_one]
    change MulAut.conj (⟨(x * y).left, (x * y).right.left⟩ : H6) = (MulAut.conj lx * σH6) * (MulAut.conj ly * σH6)
    rw [hleft, map_mul]
    calc MulAut.conj lx * MulAut.conj (σH6 ly)
        = MulAut.conj lx * (MulAut.conj (σH6 ly) * (σH6 * σH6)) := by
            rw [σH6_mul_σH6, mul_one]
      _ = (MulAut.conj lx * σH6) * (MulAut.conj ly * σH6) := by
            rw [← mul_assoc (MulAut.conj (σH6 ly)) σH6 σH6, ← phiH6_conj_σ ly]; group

def phiH6 : H7 →* MulAut H6 where
  toFun := phiH6Fun
  map_one' := by
    have h1 : (⟨(1 : M2), (1 : GL2 × GL2)⟩ : H6) = 1 := rfl
    change MulAut.conj (⟨(1 : M2), (1 : GL2 × GL2)⟩ : H6) * (if (1 : C2) = 1 then 1 else σH6) = 1
    rw [if_pos rfl, mul_one, h1, map_one]
  map_mul' := phiH6_map_mul

lemma phiH6_inj : Function.Injective phiH6 := by
  intro x y hxy
  have hk : x * y⁻¹ ∈ MonoidHom.ker phiH6 := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, mul_inv_cancel]
  have hker : ∀ z : H7, phiH6 z = 1 → z = 1 := by
    intro ⟨M0, ⟨p0, t0⟩⟩ hz
    have ht0 : t0 = 1 := by
      by_contra htn
      have hval : phiH6 ⟨M0, ⟨p0, t0⟩⟩ (SemidirectProduct.inr (gW, 1)) =
          MulAut.conj ⟨M0, p0⟩ (SemidirectProduct.inr (1, gW)) := by
        change (MulAut.conj (⟨M0, p0⟩ : H6) * (if t0 = 1 then 1 else σH6)) (SemidirectProduct.inr (gW, 1)) = _
        rw [if_neg htn]; rfl
      have hw := congrArg (fun f : MulAut H6 => (f (SemidirectProduct.inr (gW, 1))).right.1) hz
      rw [hval] at hw
      change (p0.1 * 1 * p0.1⁻¹) = gW at hw
      rw [mul_one, mul_inv_cancel] at hw
      have hbad : (1 : GL2) ≠ gW := Units.ext_iff.ne.mpr (by decide)
      exact hbad hw
    have hconj : MulAut.conj (⟨M0, p0⟩ : H6) = 1 := by
      change MulAut.conj ⟨M0, p0⟩ * (if t0 = 1 then 1 else σH6) = 1 at hz
      rwa [if_pos ht0, mul_one] at hz
    have hc : (⟨M0, p0⟩ : H6) ∈ Subgroup.center H6 := by
      rw [Subgroup.mem_center_iff]; intro a
      have h := congrArg (fun f : MulAut H6 => f a) hconj
      change (⟨M0, p0⟩ : H6) * a * (⟨M0, p0⟩ : H6)⁻¹ = a at h
      calc a * ⟨M0, p0⟩ = (⟨M0, p0⟩ * a * (⟨M0, p0⟩ : H6)⁻¹) * ⟨M0, p0⟩ := by rw [h]
        _ = ⟨M0, p0⟩ * a := by rw [mul_assoc, inv_mul_cancel, mul_one]
    rw [center_H_eq_bot act6 act6_faith act6_no_fix, Subgroup.mem_bot] at hc
    have hM0 := congrArg SemidirectProduct.left hc
    have hp0 := congrArg SemidirectProduct.right hc
    exact SemidirectProduct.ext hM0 (SemidirectProduct.ext hp0 ht0)
  exact eq_of_mul_inv_eq_one (hker _ (MonoidHom.mem_ker.mp hk))

private lemma m2_mul_gW_fix_zero (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) (h : M * gW_mat = M) : M = 0 := by
  have ht : gW_mat * Matrix.transpose M = Matrix.transpose M := by
    have h1 := congrArg Matrix.transpose h
    rw [Matrix.transpose_mul] at h1
    have hgwT : Matrix.transpose gW_mat = gW_mat := by decide
    rwa [hgwT] at h1
  have hz := gW_fix_zero _ ht
  rw [← Matrix.transpose_transpose M, hz, Matrix.transpose_zero]

private lemma gl2_ord2_conj_gJ (b : GL2) (hb2 : b ^ 2 = 1) (hb1 : b ≠ 1) :
    ∃ R : GL2, R * b * R⁻¹ = gJ := by
  rcases gl2_cases b with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hb1
  · exfalso; have h := congrArg Units.val hb2; revert h; decide
  · exfalso; have h := congrArg Units.val hb2; revert h; decide
  · exact ⟨1, by group⟩
  · exact ⟨gW2, Units.ext (by decide)⟩
  · exact ⟨gW, Units.ext (by decide)⟩

private lemma gl2_conj_gJ_comm_gW (b : GL2) (hb2 : b ^ 2 = 1) (hb1 : b ≠ 1) :
    ∃ L : GL2, (L = 1 ∨ L = gW ∨ L = gW2) ∧ L * b * L⁻¹ = gJ := by
  rcases gl2_cases b with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hb1
  · exfalso; have h := congrArg Units.val hb2; revert h; decide
  · exfalso; have h := congrArg Units.val hb2; revert h; decide
  · exact ⟨1, Or.inl rfl, by group⟩
  · exact ⟨gW2, Or.inr (Or.inr rfl), Units.ext (by decide)⟩
  · exact ⟨gW, Or.inr (Or.inl rfl), Units.ext (by decide)⟩

private lemma closure_GL2_prod_WJ (p : GL2 × GL2) :
    p ∈ Subgroup.closure ({(gW, (1 : GL2)), (gJ, 1), (1, gW), (1, gJ)} : Set (GL2 × GL2)) := by
  have hfst : ∀ x : GL2, (x, (1 : GL2)) ∈ Subgroup.closure ({(gW, (1 : GL2)), (gJ, 1), (1, gW), (1, gJ)} : Set (GL2 × GL2)) := by
    intro x
    have hx : x ∈ Subgroup.closure ({gW, gJ} : Set GL2) := closure_GL2_WJ ▸ Subgroup.mem_top x
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    | one => exact Subgroup.one_mem _
    | mul a b _ _ ha hb =>
      convert Subgroup.mul_mem _ ha hb using 1
      apply Prod.ext <;> simp
    | inv a _ ha =>
      convert Subgroup.inv_mem _ ha using 1
      apply Prod.ext <;> simp
  have hsnd : ∀ y : GL2, ((1 : GL2), y) ∈ Subgroup.closure ({(gW, (1 : GL2)), (gJ, 1), (1, gW), (1, gJ)} : Set (GL2 × GL2)) := by
    intro y
    have hy : y ∈ Subgroup.closure ({gW, gJ} : Set GL2) := closure_GL2_WJ ▸ Subgroup.mem_top y
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    | one => exact Subgroup.one_mem _
    | mul a b _ _ ha hb =>
      convert Subgroup.mul_mem _ ha hb using 1
      apply Prod.ext <;> simp
    | inv a _ ha =>
      convert Subgroup.inv_mem _ ha using 1
      apply Prod.ext <;> simp
  convert Subgroup.mul_mem _ (hfst p.1) (hsnd p.2) using 1
  apply Prod.ext <;> simp

private lemma mulAut_apply_inv {G : Type*} [Group G] (f : MulAut G) (x : G) :
    f (f⁻¹ x) = x :=
  f.apply_symm_apply x

lemma phiH6_surj : Function.Surjective phiH6 := by
  intro ψ
  have hpresM2 : ∀ (φ : MulAut H6) (m : M2), ∃ m' : M2, φ (SemidirectProduct.inl m) = SemidirectProduct.inl m' :=
    fun φ m => charM2_of_H act6 k6_conj_not_comm φ m
  let β_of : MulAut H6 → MulAut (GL2 × GL2) := fun φ =>
    have hβ_inj : Function.Injective (fun p : GL2 × GL2 => (φ (SemidirectProduct.inr p)).right) := by
      intro p1 p2 h
      dsimp only at h
      have hm : SemidirectProduct.inr (p1 * p2⁻¹) = (SemidirectProduct.inr p1 : H6) * (SemidirectProduct.inr p2)⁻¹ := by
        rw [map_mul, map_inv]
      have hr : (φ (SemidirectProduct.inr (p1 * p2⁻¹))).right = 1 := by
        rw [hm, map_mul, map_inv, SemidirectProduct.mul_right, SemidirectProduct.inv_right, h, mul_inv_cancel]
      obtain ⟨m0, hm0⟩ := hpresM2 φ.symm (φ (SemidirectProduct.inr (p1 * p2⁻¹))).left
      have h1 : SemidirectProduct.inl (φ (SemidirectProduct.inr (p1 * p2⁻¹))).left =
          φ (SemidirectProduct.inr (p1 * p2⁻¹)) := SemidirectProduct.ext rfl hr.symm
      have h2 := congrArg φ hm0
      rw [φ.apply_symm_apply, h1] at h2
      have h3 := congrArg SemidirectProduct.right (φ.injective h2)
      change p1 * p2⁻¹ = 1 at h3
      exact eq_of_mul_inv_eq_one h3
    let _ := Fintype.ofFinite (GL2 × GL2)
    let hom : GL2 × GL2 →* GL2 × GL2 :=
      { toFun := fun p => (φ (SemidirectProduct.inr p)).right
        map_one' := by change (φ 1).right = 1; rw [map_one]; rfl
        map_mul' := fun x y => by rw [map_mul, map_mul]; rfl }
    MulEquiv.ofBijective hom ((Fintype.bijective_iff_injective_and_card hom).mpr ⟨hβ_inj, rfl⟩)
  have hord_inr : ∀ (φ : MulAut H6) (p : GL2 × GL2), orderOf (β_of φ p) = orderOf p :=
    fun φ p => (β_of φ).orderOf_eq p
  have hright : ∀ (v : K7) (q : GL2 × GL2),
      (β_of (phiH6 (SemidirectProduct.inr v))) q =
        (v.left * (if v.right = 1 then q else (q.2, q.1)) * v.left⁻¹) := fun v q => by
    change (MulAut.conj ⟨1, v.left⟩ ((if v.right = 1 then 1 else σH6) (SemidirectProduct.inr q))).right = _
    by_cases hv : v.right = 1
    · rw [if_pos hv, MulAut.one_apply]
      change v.left * q * v.left⁻¹ = _; simp [hv]
    · rw [if_neg hv]
      change v.left * (q.2, q.1) * v.left⁻¹ = _; simp [hv]
  have hcomp : ∀ (u : K7) (φ : MulAut H6) (p : GL2 × GL2),
      (β_of ((phiH6 (SemidirectProduct.inr u))⁻¹ * φ)) p =
        (β_of (phiH6 (SemidirectProduct.inr u)))⁻¹ (β_of φ p) := by
    intro u φ p
    have heq : (phiH6 (SemidirectProduct.inr u))⁻¹ = phiH6 (SemidirectProduct.inr u⁻¹) := by
      rw [map_inv, map_inv]
    change (((phiH6 (SemidirectProduct.inr u))⁻¹ (φ (SemidirectProduct.inr p))).right) = _
    have hp : φ (SemidirectProduct.inr p) =
        ⟨(φ (SemidirectProduct.inr p)).left, 1⟩ * SemidirectProduct.inr (β_of φ p) := by
      apply SemidirectProduct.ext <;> simp [β_of]
    rw [hp, map_mul]
    have hm2 : ∀ (θ : MulAut H6) (m : M2), (θ (SemidirectProduct.inl m)).right = 1 := fun θ m => by
      obtain ⟨m', hm'⟩ := hpresM2 θ m; rw [hm']; rfl
    have hm2' : ((phiH6 (SemidirectProduct.inr u))⁻¹ ⟨(φ (SemidirectProduct.inr p)).left, 1⟩).right = 1 := hm2 _ _
    change (((phiH6 (SemidirectProduct.inr u))⁻¹ ⟨(φ (SemidirectProduct.inr p)).left, 1⟩).right *
        ((phiH6 (SemidirectProduct.inr u))⁻¹ (SemidirectProduct.inr (β_of φ p))).right) = _
    rw [hm2', one_mul]
    apply (β_of (phiH6 (SemidirectProduct.inr u))).injective
    rw [mulAut_apply_inv, heq]
    change β_of (phiH6 (SemidirectProduct.inr u)) (β_of (phiH6 (SemidirectProduct.inr u⁻¹)) (β_of φ p)) = β_of φ p
    rw [hright u⁻¹ (β_of φ p), hright u _]
    rcases zmod2_cases (Multiplicative.toAdd u.right) with hr | hr
    · have hu1 : u.right = 1 := Multiplicative.toAdd.injective hr
      have huinv : u⁻¹ = ⟨u.left⁻¹, 1⟩ := by
        apply inv_eq_of_mul_eq_one_right; apply SemidirectProduct.ext
        · change u.left * swapGL2 u.right u.left⁻¹ = 1; rw [hu1, map_one, MulAut.one_apply, mul_inv_cancel]
        · change u.right * 1 = 1; rw [hu1, mul_one]
      rw [huinv, if_pos hu1]; dsimp only; rw [if_pos rfl]; group
    · have hu1 : u.right = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective hr
      have hun : u.right ≠ 1 := by rw [hu1]; decide
      have huinv : u⁻¹ = ⟨(u.left.2⁻¹, u.left.1⁻¹), u.right⟩ := by
        apply inv_eq_of_mul_eq_one_right; apply SemidirectProduct.ext
        · change u.left * swapGL2 u.right (u.left.2⁻¹, u.left.1⁻¹) = 1
          dsimp [swapGL2]; rw [if_neg hun]
          apply Prod.ext <;> simp
        · change u.right * u.right = 1; rw [hu1]; decide
      rw [huinv, if_neg hun]; dsimp only; rw [if_neg hun]
      apply Prod.ext <;> simp [mul_assoc]
  have hw_ord : orderOf (gW, (1 : GL2)) = 3 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨Prod.ext (Units.ext (by decide)) (one_pow 3), fun m hm3 hm0 h => ?_⟩
    interval_cases m
    · rw [pow_one] at h; exact (Units.ext_iff.ne.mpr (by decide) : gW ≠ 1) (congrArg Prod.fst h)
    · have h2 := congrArg (fun x : GL2 × GL2 => x.1.1) h; revert h2; decide
  have hj_ord : orderOf ((1 : GL2), gJ) = 2 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨Prod.ext (one_pow 2) (Units.ext (by decide)), fun m hm2 hm0 h => ?_⟩
    interval_cases m
    rw [pow_one] at h
    exact (Units.ext_iff.ne.mpr (by decide) : gJ ≠ 1) (congrArg Prod.snd h)
  have hinv_comm : ∃ q : GL2 × GL2, q ^ 2 = 1 ∧ q ≠ 1 ∧ Commute q (gW, (1 : GL2)) := by
    refine ⟨(1, gJ), Prod.ext (one_pow 2) (Units.ext (by decide)), ?_, ?_⟩
    · intro h; exact (Units.ext_iff.ne.mpr (by decide) : gJ ≠ 1) (congrArg Prod.snd h)
    · rw [Commute, SemiconjBy]; apply Prod.ext <;> simp
  have hbw_cases : β_of ψ (gW, 1) = (gW, 1) ∨ β_of ψ (gW, 1) = (gW2, 1) ∨
      β_of ψ (gW, 1) = (1, gW) ∨ β_of ψ (gW, 1) = (1, gW2) := by
    apply gl2_prod_ord3_inv_cases _ ((hord_inr ψ (gW, 1)).trans hw_ord)
    obtain ⟨q, hq2, hqn, hc⟩ := hinv_comm
    exact ⟨β_of ψ q, by rw [← map_pow, hq2, map_one], fun h => hqn ((β_of ψ).injective (h.trans (map_one _).symm)),
      hc.map (β_of ψ)⟩
  obtain ⟨u1, hu1⟩ : ∃ u1 : K7, (β_of ((phiH6 (SemidirectProduct.inr u1))⁻¹ * ψ)) (gW, 1) = (gW, 1) := by
    rcases hbw_cases with h | h | h | h
    · refine ⟨1, ?_⟩
      have hβ1 : β_of (phiH6 (SemidirectProduct.inr (1 : K7))) = 1 := by
        apply MulEquiv.ext; intro q; change ((phiH6 1) (SemidirectProduct.inr q)).right = q
        rw [map_one, MulAut.one_apply]; rfl
      rw [hcomp, h, hβ1, inv_one, MulAut.one_apply]
    · refine ⟨⟨(gJ, 1), 1⟩, ?_⟩
      rw [hcomp, h]
      apply (β_of (phiH6 (SemidirectProduct.inr ⟨(gJ, 1), 1⟩))).injective
      rw [mulAut_apply_inv, hright, if_pos rfl]
      apply Prod.ext <;> [exact Units.ext (by decide); simp]
    · refine ⟨⟨1, Multiplicative.ofAdd 1⟩, ?_⟩
      rw [hcomp, h]
      apply (β_of (phiH6 (SemidirectProduct.inr ⟨1, Multiplicative.ofAdd 1⟩))).injective
      rw [mulAut_apply_inv, hright, if_neg (by decide)]
      apply Prod.ext <;> simp
    · refine ⟨⟨(1, gJ), Multiplicative.ofAdd 1⟩, ?_⟩
      rw [hcomp, h]
      apply (β_of (phiH6 (SemidirectProduct.inr ⟨(1, gJ), Multiplicative.ofAdd 1⟩))).injective
      rw [mulAut_apply_inv, hright, if_neg (by decide)]
      apply Eq.symm; apply Prod.ext
      · change (1 : GL2) * 1 * 1⁻¹ = 1; simp
      · change gJ * gW * gJ⁻¹ = gW2; exact Units.ext (by decide)
  let ψ1 : MulAut H6 := (phiH6 (SemidirectProduct.inr u1))⁻¹ * ψ
  have hcomm_gw_cases : ∀ a : GL2, Commute a gW → a = 1 ∨ a = gW ∨ a = gW2 := by
    intro a ha
    rcases gl2_cases a with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exfalso; have h := congrArg Units.val ha.eq; revert h; decide
    · exfalso; have h := congrArg Units.val ha.eq; revert h; decide
    · exfalso; have h := congrArg Units.val ha.eq; revert h; decide
  have h1j_shape : (β_of ψ1 (1, gJ)).1 = 1 ∧ (β_of ψ1 (1, gJ)).2 ^ 2 = 1 ∧ (β_of ψ1 (1, gJ)).2 ≠ 1 := by
    have hsq : β_of ψ1 (1, gJ) ^ 2 = 1 := by
      rw [← map_pow]; convert map_one (β_of ψ1); apply Prod.ext; simp; exact Units.ext (by decide)
    have hne : β_of ψ1 (1, gJ) ≠ 1 := fun h => by
      have h0 := (β_of ψ1).injective (h.trans (map_one _).symm)
      exact (Units.ext_iff.ne.mpr (by decide) : gJ ≠ 1) (congrArg Prod.snd h0)
    have hcomm : Commute (β_of ψ1 (1, gJ)) (gW, (1 : GL2)) := by
      rw [← hu1]
      have hc : Commute ((1 : GL2), gJ) (gW, 1) := by rw [Commute, SemiconjBy]; apply Prod.ext <;> simp
      exact hc.map (β_of ψ1)
    have hfst : (β_of ψ1 (1, gJ)).1 = 1 := by
      have ha2 : (β_of ψ1 (1, gJ)).1 ^ 2 = 1 := congrArg Prod.fst hsq
      rcases hcomm_gw_cases _ (congrArg Prod.fst hcomm.eq) with h | h | h
      · exact h
      · exfalso; have h0 := congrArg Units.val ha2; rw [h] at h0; revert h0; decide
      · exfalso; have h0 := congrArg Units.val ha2; rw [h] at h0; revert h0; decide
    have hsnd_ne : (β_of ψ1 (1, gJ)).2 ≠ 1 := fun h => hne (Prod.ext hfst h)
    exact ⟨hfst, congrArg Prod.snd hsq, hsnd_ne⟩
  obtain ⟨R1, hR1⟩ := gl2_ord2_conj_gJ (β_of ψ1 (1, gJ)).2 h1j_shape.2.1 h1j_shape.2.2
  let u2 : K7 := ⟨(1, R1⁻¹), 1⟩
  let ψ2 : MulAut H6 := (phiH6 (SemidirectProduct.inr u2))⁻¹ * ψ1
  have hψ2_w1 : β_of ψ2 (gW, 1) = (gW, 1) := by
    rw [hcomp, hu1]
    apply (β_of (phiH6 (SemidirectProduct.inr u2))).injective
    rw [mulAut_apply_inv, hright, if_pos rfl]
    dsimp only [u2]; apply Prod.ext <;> simp
  have hψ2_1j : β_of ψ2 (1, gJ) = (1, gJ) := by
    rw [hcomp]
    apply (β_of (phiH6 (SemidirectProduct.inr u2))).injective
    rw [mulAut_apply_inv, hright, if_pos rfl]
    dsimp only [u2]; apply Eq.symm; apply Prod.ext
    · change (1 : GL2) * 1 * 1⁻¹ = (β_of ψ1 (1, gJ)).1
      rw [h1j_shape.1]; simp
    · change R1⁻¹ * gJ * (R1⁻¹)⁻¹ = (β_of ψ1 (1, gJ)).2
      calc R1⁻¹ * gJ * (R1⁻¹)⁻¹
          = R1⁻¹ * (R1 * (β_of ψ1 (1, gJ)).2 * R1⁻¹) * (R1⁻¹)⁻¹ := by rw [hR1]
        _ = (β_of ψ1 (1, gJ)).2 := by group
  have h1w_shape : (β_of ψ2 (1, gW)).1 = 1 ∧ ((β_of ψ2 (1, gW)).2 = gW ∨ (β_of ψ2 (1, gW)).2 = gW2) := by
    have h3 : β_of ψ2 (1, gW) ^ 3 = 1 := by
      rw [← map_pow]; convert map_one (β_of ψ2); apply Prod.ext; simp; exact Units.ext (by decide)
    have hne : β_of ψ2 (1, gW) ≠ 1 := fun h => by
      have h0 := (β_of ψ2).injective (h.trans (map_one _).symm)
      exact (Units.ext_iff.ne.mpr (by decide) : gW ≠ 1) (congrArg Prod.snd h0)
    have hcommW : Commute (β_of ψ2 (1, gW)) (gW, (1 : GL2)) := by
      rw [← hψ2_w1]
      exact (show Commute ((1 : GL2), gW) (gW, 1) from by rw [Commute, SemiconjBy]; apply Prod.ext <;> simp).map (β_of ψ2)
    have hj1_sq : β_of ψ2 (gJ, 1) ^ 2 = 1 := by
      rw [← map_pow]; convert map_one (β_of ψ2); apply Prod.ext; exact Units.ext (by decide); simp
    have hj1_ncW : ¬ Commute (β_of ψ2 (gJ, 1)) (gW, (1 : GL2)) := by
      rw [← hψ2_w1]
      intro h
      have h0 : (gJ, (1 : GL2)) * (gW, 1) = (gW, 1) * (gJ, 1) := by
        apply (β_of ψ2).injective; rw [map_mul, map_mul]; exact h.eq
      have hg0 := congrArg (fun x : GL2 × GL2 => x.1.1) h0
      revert hg0; decide
    have hj1_fst : (β_of ψ2 (gJ, 1)).1 = gJ ∨ (β_of ψ2 (gJ, 1)).1 = gB1 ∨ (β_of ψ2 (gJ, 1)).1 = gB2 := by
      have ha2 : (β_of ψ2 (gJ, 1)).1 ^ 2 = 1 := congrArg Prod.fst hj1_sq
      rcases gl2_cases (β_of ψ2 (gJ, 1)).1 with h | h | h | h | h | h
      · exfalso; apply hj1_ncW; rw [Commute, SemiconjBy]; apply Prod.ext <;> simp [h]
      · exfalso; have h0 := congrArg Units.val ha2; rw [h] at h0; revert h0; decide
      · exfalso; have h0 := congrArg Units.val ha2; rw [h] at h0; revert h0; decide
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hcomm_1w_j1 : Commute (β_of ψ2 (1, gW)) (β_of ψ2 (gJ, 1)) := by
      exact (show Commute ((1 : GL2), gW) (gJ, 1) from by rw [Commute, SemiconjBy]; apply Prod.ext <;> simp).map (β_of ψ2)
    have hfst : (β_of ψ2 (1, gW)).1 = 1 := by
      rcases hcomm_gw_cases _ (congrArg Prod.fst hcommW.eq) with h | h | h
      · exact h
      · exfalso
        have hc := congrArg Prod.fst hcomm_1w_j1.eq
        rw [Prod.fst_mul, Prod.fst_mul, h] at hc
        rcases hj1_fst with hb | hb | hb <;> (rw [hb] at hc; have hv := congrArg Units.val hc; revert hv; decide)
      · exfalso
        have hc := congrArg Prod.fst hcomm_1w_j1.eq
        rw [Prod.fst_mul, Prod.fst_mul, h] at hc
        rcases hj1_fst with hb | hb | hb <;> (rw [hb] at hc; have hv := congrArg Units.val hc; revert hv; decide)
    have hsnd : (β_of ψ2 (1, gW)).2 = gW ∨ (β_of ψ2 (1, gW)).2 = gW2 := by
      have hb3 : (β_of ψ2 (1, gW)).2 ^ 3 = 1 := congrArg Prod.snd h3
      rcases gl2_cases (β_of ψ2 (1, gW)).2 with h | h | h | h | h | h
      · exfalso; exact hne (Prod.ext hfst h)
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; have h0 := congrArg Units.val hb3; rw [h] at h0; revert h0; decide
      · exfalso; have h0 := congrArg Units.val hb3; rw [h] at h0; revert h0; decide
      · exfalso; have h0 := congrArg Units.val hb3; rw [h] at h0; revert h0; decide
    exact ⟨hfst, hsnd⟩
  have hj1_shape : ((β_of ψ2 (gJ, 1)).1 ^ 2 = 1 ∧ (β_of ψ2 (gJ, 1)).1 ≠ 1) ∧ (β_of ψ2 (gJ, 1)).2 = 1 := by
    have hj1_sq : β_of ψ2 (gJ, 1) ^ 2 = 1 := by
      rw [← map_pow]; convert map_one (β_of ψ2); apply Prod.ext; exact Units.ext (by decide); simp
    have hj1_ncW : ¬ Commute (β_of ψ2 (gJ, 1)) (gW, (1 : GL2)) := by
      rw [← hψ2_w1]
      intro h
      have h0 : (gJ, (1 : GL2)) * (gW, 1) = (gW, 1) * (gJ, 1) := by
        apply (β_of ψ2).injective; rw [map_mul, map_mul]; exact h.eq
      have hg0 := congrArg (fun x : GL2 × GL2 => x.1.1) h0
      revert hg0; decide
    have hfst_ne : (β_of ψ2 (gJ, 1)).1 ≠ 1 := fun h => by
      apply hj1_ncW; rw [Commute, SemiconjBy]; apply Prod.ext <;> simp [h]
    have hcomm_j1_1w : Commute (β_of ψ2 (gJ, 1)) (β_of ψ2 (1, gW)) := by
      exact (show Commute (gJ, (1 : GL2)) (1, gW) from by rw [Commute, SemiconjBy]; apply Prod.ext <;> simp).map (β_of ψ2)
    have hsnd : (β_of ψ2 (gJ, 1)).2 = 1 := by
      have hb2 : (β_of ψ2 (gJ, 1)).2 ^ 2 = 1 := congrArg Prod.snd hj1_sq
      have hc := congrArg Prod.snd hcomm_j1_1w.eq
      rw [Prod.snd_mul, Prod.snd_mul] at hc
      rcases h1w_shape.2 with hw | hw
      · rw [hw] at hc
        exact gl2_ord3_comm_ord2_false gW _ (Or.inl rfl) hb2 hc
      · rw [hw] at hc
        exact gl2_ord3_comm_ord2_false gW2 _ (Or.inr rfl) hb2 hc
    exact ⟨⟨congrArg Prod.fst hj1_sq, hfst_ne⟩, hsnd⟩
  obtain ⟨L1, hL1_comm, hL1⟩ := gl2_conj_gJ_comm_gW (β_of ψ2 (gJ, 1)).1 hj1_shape.1.1 hj1_shape.1.2
  have hL1_w : L1⁻¹ * gW * L1 = gW := by
    rcases hL1_comm with rfl | rfl | rfl
    · group
    · exact Units.ext (by decide)
    · exact Units.ext (by decide)
  let u3 : K7 := ⟨(L1⁻¹, 1), 1⟩
  let ψ3 : MulAut H6 := (phiH6 (SemidirectProduct.inr u3))⁻¹ * ψ2
  have hψ3_w1 : β_of ψ3 (gW, 1) = (gW, 1) := by
    rw [hcomp, hψ2_w1]
    apply (β_of (phiH6 (SemidirectProduct.inr u3))).injective
    rw [mulAut_apply_inv, hright, if_pos rfl]
    dsimp only [u3]; apply Prod.ext <;> [exact hL1_w.symm; simp]
  have hψ3_1j : β_of ψ3 (1, gJ) = (1, gJ) := by
    rw [hcomp, hψ2_1j]
    apply (β_of (phiH6 (SemidirectProduct.inr u3))).injective
    rw [mulAut_apply_inv, hright, if_pos rfl]
    dsimp only [u3]; apply Prod.ext <;> simp
  have hψ3_j1 : β_of ψ3 (gJ, 1) = (gJ, 1) := by
    rw [hcomp]
    apply (β_of (phiH6 (SemidirectProduct.inr u3))).injective
    rw [mulAut_apply_inv, hright, if_pos rfl]
    dsimp only [u3]; apply Eq.symm; apply Prod.ext
    · change L1⁻¹ * gJ * (L1⁻¹)⁻¹ = (β_of ψ2 (gJ, 1)).1
      calc L1⁻¹ * gJ * (L1⁻¹)⁻¹
          = L1⁻¹ * (L1 * (β_of ψ2 (gJ, 1)).1 * L1⁻¹) * (L1⁻¹)⁻¹ := by rw [hL1]
        _ = (β_of ψ2 (gJ, 1)).1 := by group
    · change (1 : GL2) * 1 * 1⁻¹ = (β_of ψ2 (gJ, 1)).2
      rw [hj1_shape.2]; simp
  have hψ3_1w : β_of ψ3 (1, gW) = (1, gW) ∨ β_of ψ3 (1, gW) = (1, gW2) := by
    have hbw := hcomp u3 ψ2 (1, gW)
    have hinv : (β_of (phiH6 (SemidirectProduct.inr u3))) (β_of ψ2 (1, gW)) = β_of ψ2 (1, gW) := by
      rw [hright, if_pos rfl]
      apply Prod.ext
      · change L1⁻¹ * (β_of ψ2 (1, gW)).1 * (L1⁻¹)⁻¹ = (β_of ψ2 (1, gW)).1
        rw [h1w_shape.1]; simp
      · change (1 : GL2) * (β_of ψ2 (1, gW)).2 * 1⁻¹ = (β_of ψ2 (1, gW)).2; simp
    have h3 : β_of ψ3 (1, gW) = β_of ψ2 (1, gW) := by
      rw [hbw]
      apply (β_of (phiH6 (SemidirectProduct.inr u3))).injective
      rw [mulAut_apply_inv, hinv]
    rw [h3]
    rcases h1w_shape.2 with h | h
    · left; exact Prod.ext h1w_shape.1 h
    · right; exact Prod.ext h1w_shape.1 h
  obtain ⟨u4, hu4_1w, hu4_w1, hu4_1j, hu4_j1⟩ :
      ∃ u4 : K7,
        β_of ((phiH6 (SemidirectProduct.inr u4))⁻¹ * ψ3) (1, gW) = (1, gW) ∧
        β_of ((phiH6 (SemidirectProduct.inr u4))⁻¹ * ψ3) (gW, 1) = (gW, 1) ∧
        β_of ((phiH6 (SemidirectProduct.inr u4))⁻¹ * ψ3) (1, gJ) = (1, gJ) ∧
        β_of ((phiH6 (SemidirectProduct.inr u4))⁻¹ * ψ3) (gJ, 1) = (gJ, 1) := by
    rcases hψ3_1w with h | h
    · refine ⟨1, ?_, ?_, ?_, ?_⟩
      all_goals
        have hβ1 : β_of (phiH6 (SemidirectProduct.inr (1 : K7))) = 1 := by
          apply MulEquiv.ext; intro q; change ((phiH6 1) (SemidirectProduct.inr q)).right = q
          rw [map_one, MulAut.one_apply]; rfl
      · rw [hcomp, h, hβ1, inv_one, MulAut.one_apply]
      · rw [hcomp, hψ3_w1, hβ1, inv_one, MulAut.one_apply]
      · rw [hcomp, hψ3_1j, hβ1, inv_one, MulAut.one_apply]
      · rw [hcomp, hψ3_j1, hβ1, inv_one, MulAut.one_apply]
    · refine ⟨⟨(1, gJ), 1⟩, ?_, ?_, ?_, ?_⟩
      · rw [hcomp, h]
        apply (β_of (phiH6 (SemidirectProduct.inr ⟨(1, gJ), 1⟩))).injective
        rw [mulAut_apply_inv, hright, if_pos rfl]
        apply Prod.ext <;> [simp; exact Units.ext (by decide)]
      · rw [hcomp, hψ3_w1]
        apply (β_of (phiH6 (SemidirectProduct.inr ⟨(1, gJ), 1⟩))).injective
        rw [mulAut_apply_inv, hright, if_pos rfl]; apply Prod.ext <;> simp
      · rw [hcomp, hψ3_1j]
        apply (β_of (phiH6 (SemidirectProduct.inr ⟨(1, gJ), 1⟩))).injective
        rw [mulAut_apply_inv, hright, if_pos rfl]; apply Prod.ext <;> [simp; exact Units.ext (by decide)]
      · rw [hcomp, hψ3_j1]
        apply (β_of (phiH6 (SemidirectProduct.inr ⟨(1, gJ), 1⟩))).injective
        rw [mulAut_apply_inv, hright, if_pos rfl]; apply Prod.ext <;> simp
  let ψ4 : MulAut H6 := (phiH6 (SemidirectProduct.inr u4))⁻¹ * ψ3
  have hψ4_R : ∀ p : GL2 × GL2, (ψ4 (SemidirectProduct.inr p)).right = p := fun p => by
    change β_of ψ4 p = p
    have hp : p ∈ Subgroup.closure ({(gW, (1 : GL2)), (gJ, 1), (1, gW), (1, gJ)} : Set (GL2 × GL2)) :=
      closure_GL2_prod_WJ p
    induction hp using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl | rfl | rfl
      · exact hu4_w1
      · exact hu4_j1
      · exact hu4_1w
      · exact hu4_1j
    | one => exact map_one (β_of ψ4)
    | mul a b _ _ ha hb => rw [map_mul, ha, hb]
    | inv a _ ha => rw [map_inv, ha]
  obtain ⟨m0_mat, hm0_mat⟩ := gW_add_id_surj (Multiplicative.toAdd (ψ4 (SemidirectProduct.inr (gW, 1))).left)
  let m0 : M2 := Multiplicative.ofAdd m0_mat
  let ψ5 : MulAut H6 := MulAut.conj (SemidirectProduct.inl m0) * ψ4
  have hψ5_R : ∀ p : GL2 × GL2, (ψ5 (SemidirectProduct.inr p)).right = p := fun p => by
    change ((SemidirectProduct.inl m0 : H6) * ψ4 (SemidirectProduct.inr p) * (SemidirectProduct.inl m0)⁻¹).right = p
    simp [hψ4_R p]
  have hψ5_w1 : (ψ5 (SemidirectProduct.inr (gW, 1))).left = 1 := by
    change ((SemidirectProduct.inl m0 : H6) * ψ4 (SemidirectProduct.inr (gW, 1)) * (SemidirectProduct.inl m0)⁻¹).left = 1
    have hsub : ψ4 (SemidirectProduct.inr (gW, 1)) = ⟨(ψ4 (SemidirectProduct.inr (gW, 1))).left, (gW, 1)⟩ :=
      SemidirectProduct.ext rfl (hψ4_R (gW, 1))
    have hcalc : (SemidirectProduct.inl m0 : H6) * ⟨(ψ4 (SemidirectProduct.inr (gW, 1))).left, (gW, 1)⟩ *
        (SemidirectProduct.inl m0)⁻¹ =
        ⟨m0 * (ψ4 (SemidirectProduct.inr (gW, 1))).left * act6 (gW, 1) m0, (gW, 1)⟩ := by
      apply SemidirectProduct.ext
      · change (m0 * act6 1 _) * act6 (1 * (gW, 1)) (act6 1⁻¹ m0⁻¹) = _
        simp only [map_one, MulAut.one_apply, one_mul, inv_one, m2_inv_eq]
      · simp
    rw [hsub, hcalc]
    apply Multiplicative.toAdd.injective
    have hact6 : Multiplicative.toAdd (act6 (gW, (1 : GL2)) m0) = gW_mat * m0_mat := by
      change gW_mat * m0_mat * (1 : GL2)⁻¹.1 = gW_mat * m0_mat
      rw [inv_one, Units.val_one, Matrix.mul_one]
    change m0_mat + Multiplicative.toAdd (ψ4 (SemidirectProduct.inr (gW, 1))).left +
      Multiplicative.toAdd (act6 (gW, (1 : GL2)) m0) = 0
    rw [hact6, ← hm0_mat]
    ext i j
    simp only [Matrix.add_apply, Matrix.zero_apply]
    have hadd_self : ∀ x : ZMod 2, x + x = 0 := by decide
    calc m0_mat i j + ((gW_mat * m0_mat) i j + m0_mat i j) + (gW_mat * m0_mat) i j
        = (m0_mat i j + m0_mat i j) + ((gW_mat * m0_mat) i j + (gW_mat * m0_mat) i j) := by ring
      _ = 0 := by rw [hadd_self, hadd_self, add_zero]
  have hcocyc : ∀ p1 p2 : GL2 × GL2,
      (ψ5 (SemidirectProduct.inr (p1 * p2))).left =
        (ψ5 (SemidirectProduct.inr p1)).left * act6 p1 (ψ5 (SemidirectProduct.inr p2)).left := by
    intro p1 p2
    have h1 : ψ5 (SemidirectProduct.inr p1) = ⟨(ψ5 (SemidirectProduct.inr p1)).left, p1⟩ :=
      SemidirectProduct.ext rfl (hψ5_R p1)
    have h2 : ψ5 (SemidirectProduct.inr p2) = ⟨(ψ5 (SemidirectProduct.inr p2)).left, p2⟩ :=
      SemidirectProduct.ext rfl (hψ5_R p2)
    rw [map_mul, map_mul, h1, h2]; exact SemidirectProduct.mul_left _ _
  have hψ5_j1 : (ψ5 (SemidirectProduct.inr (gJ, 1))).left = 1 := by
    have hJW : (gW, (1 : GL2)) * (gJ, 1) * (gW, 1) = (gJ, 1) := by
      apply Prod.ext <;> [exact Units.ext (by decide); simp]
    have h := congrArg (fun p => (ψ5 (SemidirectProduct.inr p)).left) hJW
    rw [hcocyc ((gW, 1) * (gJ, 1)) (gW, 1), hcocyc (gW, 1) (gJ, 1), hψ5_w1, one_mul, map_one, mul_one] at h
    have hact := congrArg Multiplicative.toAdd h
    change gW_mat * Multiplicative.toAdd (ψ5 (SemidirectProduct.inr (gJ, 1))).left * (1 : GL2)⁻¹.1 =
      Multiplicative.toAdd (ψ5 (SemidirectProduct.inr (gJ, 1))).left at hact
    rw [inv_one, Units.val_one, Matrix.mul_one] at hact
    exact Multiplicative.toAdd.injective (gW_fix_zero _ hact)
  have hψ5_L1 : ∀ L : GL2, (ψ5 (SemidirectProduct.inr (L, 1))).left = 1 := by
    intro L
    have hL : L ∈ Subgroup.closure ({gW, gJ} : Set GL2) := closure_GL2_WJ ▸ Subgroup.mem_top L
    induction hL using Subgroup.closure_induction with
    | mem y hy => rcases hy with rfl | rfl; exact hψ5_w1; exact hψ5_j1
    | one =>
      have h1 : ((1 : GL2), (1 : GL2)) = 1 := rfl
      change (ψ5 (SemidirectProduct.inr 1)).left = 1
      rw [map_one, map_one]; rfl
    | mul a b _ _ ha hb =>
      have hm : (a * b, (1 : GL2)) = (a, 1) * (b, 1) := Prod.ext rfl (mul_one 1).symm
      rw [hm, hcocyc, ha, hb, map_one, mul_one]
    | inv a _ ha =>
      have h1 : (a, (1 : GL2)) * (a⁻¹, 1) = 1 := by apply Prod.ext <;> simp
      have h2 := congrArg (fun p => (ψ5 (SemidirectProduct.inr p)).left) h1
      rw [hcocyc, ha, one_mul, map_one, map_one] at h2
      exact (act6 (a, 1)).injective (by rw [map_one]; exact h2)
  have hψ5_1R : ∀ R : GL2, (ψ5 (SemidirectProduct.inr (1, R))).left = 1 := by
    intro R
    have hcomm : (gW, (1 : GL2)) * (1, R) = (1, R) * (gW, 1) := by apply Prod.ext <;> simp
    have h := congrArg (fun p => (ψ5 (SemidirectProduct.inr p)).left) hcomm
    rw [hcocyc, hcocyc, hψ5_w1, one_mul, map_one, mul_one] at h
    have hact := congrArg Multiplicative.toAdd h
    change gW_mat * Multiplicative.toAdd (ψ5 (SemidirectProduct.inr (1, R))).left * (1 : GL2)⁻¹.1 =
      Multiplicative.toAdd (ψ5 (SemidirectProduct.inr (1, R))).left at hact
    rw [inv_one, Units.val_one, Matrix.mul_one] at hact
    exact Multiplicative.toAdd.injective (gW_fix_zero _ hact)
  have hψ5_K : ∀ p : GL2 × GL2, ψ5 (SemidirectProduct.inr p) = SemidirectProduct.inr p := by
    intro p
    apply SemidirectProduct.ext _ (hψ5_R p)
    have hp : p = (p.1, 1) * (1, p.2) := Prod.ext (mul_one _).symm (one_mul _).symm
    change (ψ5 (SemidirectProduct.inr p)).left = 1
    conv_lhs => rw [hp, hcocyc, hψ5_L1 p.1, hψ5_1R p.2, map_one, mul_one]
  let α5 : MulAut M2 := aut_semidirect_M2 ψ5 hpresM2
  have hα5_comm : ∀ (p : GL2 × GL2) (m : M2), α5 (act6 p m) = act6 p (α5 m) := by
    intro p m
    have hc : (SemidirectProduct.inl (act6 p m) : H6) =
        SemidirectProduct.inr p * SemidirectProduct.inl m * (SemidirectProduct.inr p)⁻¹ :=
      (semi_conj_inr_inl act6 p m).symm
    have h1 := congrArg (fun x : H6 => (ψ5 x).left) hc
    rw [map_mul, map_mul, map_inv, hψ5_K p] at h1
    rw [aut_semidirect_M2_apply ψ5 hpresM2 m, semi_conj_inr_inl] at h1
    exact h1
  obtain ⟨R0, hR0⟩ := m2_equiv_of_act5_comm α5 (fun L m => by
    have h := hα5_comm (L, 1) m
    have ha : ∀ x : M2, act6 (L, (1 : GL2)) x = act5 L x := fun x => by
      apply Multiplicative.toAdd.injective
      change L.1 * Multiplicative.toAdd x * (1 : GL2)⁻¹.1 = L.1 * Multiplicative.toAdd x
      rw [inv_one, Units.val_one, Matrix.mul_one]
    rwa [ha, ha] at h)
  have hR0_one : R0 = 1 := by
    rw [← Subgroup.mem_bot, ← center_GL2, Subgroup.mem_center_iff]
    intro R
    have hc := (hα5_comm (1, R) (Multiplicative.ofAdd 1)).symm
    rw [hR0, hR0] at hc
    have h := congrArg Multiplicative.toAdd hc
    change (1 : GL2).1 * ((1 : GL2).1 * 1 * R0⁻¹.1) * R⁻¹.1 =
      (1 : GL2).1 * ((1 : GL2).1 * 1 * R⁻¹.1) * R0⁻¹.1 at h
    simp only [Units.val_one, Matrix.one_mul] at h
    have h1 : (R * R0)⁻¹ = (R0 * R)⁻¹ := by rw [mul_inv_rev, mul_inv_rev]; exact Units.ext h
    exact inv_inj.mp h1
  have hψ5_eq1 : ψ5 = 1 := by
    apply MulEquiv.ext; rintro ⟨m, p⟩
    have hm : (⟨m, p⟩ : H6) = SemidirectProduct.inl m * SemidirectProduct.inr p := by
      apply SemidirectProduct.ext <;> simp
    rw [hm, map_mul, hψ5_K p]
    have hinl : ψ5 (SemidirectProduct.inl m) = SemidirectProduct.inl m := by
      rw [aut_semidirect_M2_apply ψ5 hpresM2 m, hR0 m, hR0_one]
      have h11 : ((1 : GL2), (1 : GL2)) = 1 := rfl
      rw [h11, map_one, MulAut.one_apply]
    rw [hinl, MulAut.one_apply, ← hm]
  have hphi_u : ∀ u : K7, (phiH6 (SemidirectProduct.inr u) : MulAut H6) =
      MulAut.conj ⟨1, u.left⟩ * (if u.right = 1 then 1 else σH6) := fun _ => rfl
  refine ⟨SemidirectProduct.inr u1 * SemidirectProduct.inr u2 * SemidirectProduct.inr u3 *
      SemidirectProduct.inr u4 * (SemidirectProduct.inl m0)⁻¹, ?_⟩
  rw [map_mul, map_mul, map_mul, map_mul, map_inv]
  have hΦ_m0 : phiH6 (SemidirectProduct.inl m0) = MulAut.conj (⟨m0, (1 : GL2 × GL2)⟩ : H6) := by
    change MulAut.conj ⟨m0, 1⟩ * (if (1 : C2) = 1 then 1 else σH6) = _
    rw [if_pos rfl, mul_one]
  have hm0_inl : (SemidirectProduct.inl m0 : H6) = ⟨m0, 1⟩ := rfl
  rw [hΦ_m0, ← hm0_inl]
  have hstep : ψ5 = 1 := hψ5_eq1
  dsimp only [ψ5, ψ4, ψ3, ψ2, ψ1] at hstep
  have hres := eq_inv_of_mul_eq_one_right hstep
  calc phiH6 (SemidirectProduct.inr u1) * phiH6 (SemidirectProduct.inr u2) *
          phiH6 (SemidirectProduct.inr u3) * phiH6 (SemidirectProduct.inr u4) *
          (MulAut.conj (SemidirectProduct.inl m0 : H6))⁻¹
      = ψ := by rw [← hres]; group

noncomputable def mulAut_H6_equiv_H7 : MulAut H6 ≃* H7 :=
  (MulEquiv.ofBijective phiH6 ⟨phiH6_inj, phiH6_surj⟩).symm

def semidirectEquivProd {N G : Type*} [Group N] [Group G] {act : G →* MulAut N} :
    (N ⋊[act] G) ≃ N × G where
  toFun x := (x.left, x.right)
  invFun x := ⟨x.1, x.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

private lemma k7_mul_one_right (p q : GL2 × GL2) :
    (⟨p, (1 : C2)⟩ : K7) * ⟨q, 1⟩ = ⟨p * q, 1⟩ := by
  apply SemidirectProduct.ext <;> [exact congrArg (p * ·) (swapGL2_one q); exact mul_one 1]

private lemma k7_pow_right1 (n : ℕ) (p : GL2 × GL2) :
    (⟨p, (1 : C2)⟩ : K7) ^ n = ⟨p ^ n, 1⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, k7_mul_one_right, pow_succ]

private lemma k7_inv_right1 (p : GL2 × GL2) : (⟨p, (1 : C2)⟩ : K7)⁻¹ = ⟨p⁻¹, 1⟩ :=
  inv_eq_of_mul_eq_one_right (by rw [k7_mul_one_right, mul_inv_cancel]; rfl)

private lemma k7_inv_ofAdd1 (p : GL2 × GL2) :
    (⟨p, Multiplicative.ofAdd 1⟩ : K7)⁻¹ = ⟨(p.2⁻¹, p.1⁻¹), Multiplicative.ofAdd 1⟩ := by
  apply inv_eq_of_mul_eq_one_right
  apply SemidirectProduct.ext
  · change p * swapGL2 (Multiplicative.ofAdd 1) (p.2⁻¹, p.1⁻¹) = 1
    rw [swapGL2_ofAdd1]; apply Prod.ext <;> simp
  · change Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 = (1 : C2); decide

private lemma k7_conj_right1 (u p : GL2 × GL2) :
    (⟨u, (1 : C2)⟩ : K7) * ⟨p, 1⟩ * (⟨u, 1⟩ : K7)⁻¹ = ⟨u * p * u⁻¹, 1⟩ := by
  rw [k7_inv_right1, k7_mul_one_right, k7_mul_one_right]

private lemma k7_conj_ofAdd1 (u p : GL2 × GL2) :
    (⟨u, Multiplicative.ofAdd 1⟩ : K7) * ⟨p, 1⟩ * (⟨u, Multiplicative.ofAdd 1⟩ : K7)⁻¹ =
      ⟨u * (p.2, p.1) * u⁻¹, 1⟩ := by
  rw [k7_inv_ofAdd1]
  apply SemidirectProduct.ext
  · change (u * swapGL2 (Multiplicative.ofAdd 1) p) *
        swapGL2 (Multiplicative.ofAdd 1 * 1) (u.2⁻¹, u.1⁻¹) = u * (p.2, p.1) * u⁻¹
    rw [mul_one, swapGL2_ofAdd1, swapGL2_ofAdd1]; apply Prod.ext <;> simp [mul_assoc]
  · change (Multiplicative.ofAdd 1 * 1) * Multiplicative.ofAdd 1 = (1 : C2); decide

private lemma k7_conj_inv_right1 (u p : GL2 × GL2) :
    (⟨u, (1 : C2)⟩ : K7)⁻¹ * ⟨p, 1⟩ * ⟨u, 1⟩ = ⟨u⁻¹ * p * u, 1⟩ := by
  rw [k7_inv_right1, k7_mul_one_right, k7_mul_one_right]

private lemma k7_conj_inv_ofAdd1 (u p : GL2 × GL2) :
    (⟨u, Multiplicative.ofAdd 1⟩ : K7)⁻¹ * ⟨p, 1⟩ * ⟨u, Multiplicative.ofAdd 1⟩ =
      ⟨(u.2⁻¹ * p.2 * u.2, u.1⁻¹ * p.1 * u.1), 1⟩ := by
  rw [k7_inv_ofAdd1]
  apply SemidirectProduct.ext
  · change ((u.2⁻¹, u.1⁻¹) * swapGL2 (Multiplicative.ofAdd 1) p) * swapGL2 (Multiplicative.ofAdd 1 * 1) u =
        (u.2⁻¹ * p.2 * u.2, u.1⁻¹ * p.1 * u.1)
    rw [mul_one, swapGL2_ofAdd1, swapGL2_ofAdd1]; apply Prod.ext <;> simp [mul_assoc]
  · change (Multiplicative.ofAdd 1 * 1) * Multiplicative.ofAdd 1 = (1 : C2); decide

private lemma k7_comm_of_comm (p q : GL2 × GL2) (h : Commute p q) :
    Commute (⟨p, (1 : C2)⟩ : K7) ⟨q, 1⟩ := by
  rw [Commute, SemiconjBy, k7_mul_one_right, k7_mul_one_right, h.eq]

private lemma gl2_w_j_w : gW * gJ * gW = gJ := Units.ext (by decide)

private lemma h7_conj_inl_mul_left (m0 v0 : M2) (k : K7) :
    ((SemidirectProduct.inl m0 : H7) * (⟨v0, k⟩ : H7) * (SemidirectProduct.inl m0)⁻¹).left =
      m0 * v0 * act7 k m0 := by
  have h1l : (SemidirectProduct.inl m0 : H7).left = m0 := rfl
  have h1r : (SemidirectProduct.inl m0 : H7).right = 1 := rfl
  have h1 : (SemidirectProduct.inl m0 : H7) * (⟨v0, k⟩ : H7) = ⟨m0 * v0, k⟩ := by
    apply SemidirectProduct.ext
    · rw [SemidirectProduct.mul_left, h1l, h1r, map_one, MulAut.one_apply]
    · rw [SemidirectProduct.mul_right, h1r, one_mul]
  have h2 : (SemidirectProduct.inl m0 : H7)⁻¹ = SemidirectProduct.inl m0 := by
    rw [← map_inv, m2_inv_eq]
  rw [h1, h2, SemidirectProduct.mul_left, h1l]

-- Automorphisms of H7
private lemma k7_ord3_fix1_cases (k : K7) (hk3 : k ^ 3 = 1) (hk1 : k ≠ 1)
    (hfix : ∀ m : M2, act7 k m = m → m = 1) :
    k = ⟨(gW, 1), 1⟩ ∨ k = ⟨(gW2, 1), 1⟩ ∨ k = ⟨(1, gW), 1⟩ ∨ k = ⟨(1, gW2), 1⟩ := by
  have ht : k.right = 1 := by
    rcases zmod2_cases (Multiplicative.toAdd k.right) with hr | hr
    · exact Multiplicative.toAdd.injective hr
    · exfalso
      have hr1 : k.right = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective hr
      have hk3_r : (k ^ 3).right = 1 := congrArg SemidirectProduct.right hk3
      have hk3_r' : (k ^ 3).right = k.right ^ 3 := by
        rw [pow_succ, pow_succ, pow_one, SemidirectProduct.mul_right, SemidirectProduct.mul_right]
        rw [pow_succ, pow_succ, pow_one]
      rw [hk3_r', hr1] at hk3_r
      revert hk3_r; decide
  have hk_pow : k ^ 3 = ⟨k.left ^ 3, 1⟩ := by
    have hp : ∀ n : ℕ, ∀ x : GL2 × GL2, (⟨x, (1 : C2)⟩ : K7) ^ n = ⟨x ^ n, 1⟩ := by
      intro n x; induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ, pow_succ, ih]
        apply SemidirectProduct.ext
        · change x ^ n * swapGL2 1 x = x ^ n * x; rw [map_one, MulAut.one_apply]
        · exact mul_one 1
    have hkeq : k = ⟨k.left, 1⟩ := SemidirectProduct.ext rfl ht
    rw [hkeq, hp 3 k.left]
  have hl3 : k.left ^ 3 = 1 := by
    have := congrArg SemidirectProduct.left (hk_pow.symm.trans hk3)
    exact this
  have ha3 : k.left.1 ^ 3 = 1 := congrArg Prod.fst hl3
  have hb3 : k.left.2 ^ 3 = 1 := congrArg Prod.snd hl3
  have ha : k.left.1 = 1 ∨ k.left.1 = gW ∨ k.left.1 = gW2 := by
    rcases gl2_cases k.left.1 with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exfalso; have h0 := congrArg Units.val ha3; rw [h] at h0; revert h0; decide
    · exfalso; have h0 := congrArg Units.val ha3; rw [h] at h0; revert h0; decide
    · exfalso; have h0 := congrArg Units.val ha3; rw [h] at h0; revert h0; decide
  have hb : k.left.2 = 1 ∨ k.left.2 = gW ∨ k.left.2 = gW2 := by
    rcases gl2_cases k.left.2 with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exfalso; have h0 := congrArg Units.val hb3; rw [h] at h0; revert h0; decide
    · exfalso; have h0 := congrArg Units.val hb3; rw [h] at h0; revert h0; decide
    · exfalso; have h0 := congrArg Units.val hb3; rw [h] at h0; revert h0; decide
  have hnot_fix_I : ∀ (a b : GL2), a.1 * 1 * b⁻¹.1 = 1 →
      (a = k.left.1 ∧ b = k.left.2) → False := by
    intro a b hab ⟨ha_eq, hb_eq⟩
    have hm : act7 k (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 := by
      apply Multiplicative.toAdd.injective
      dsimp [act7]; rw [ht, if_pos rfl, MulAut.one_apply]
      change k.left.1.1 * 1 * k.left.2⁻¹.1 = 1
      rw [← ha_eq, ← hb_eq]
      exact hab
    have h1 := congrArg Multiplicative.toAdd (hfix _ hm)
    revert h1; decide
  have hnot_fix_J : ∀ (a b : GL2), a.1 * gJ_mat * b⁻¹.1 = gJ_mat →
      (a = k.left.1 ∧ b = k.left.2) → False := by
    intro a b hab ⟨ha_eq, hb_eq⟩
    have hm : act7 k (Multiplicative.ofAdd gJ_mat) = Multiplicative.ofAdd gJ_mat := by
      apply Multiplicative.toAdd.injective
      dsimp [act7]; rw [ht, if_pos rfl, MulAut.one_apply]
      change k.left.1.1 * gJ_mat * k.left.2⁻¹.1 = gJ_mat
      rw [← ha_eq, ← hb_eq]
      exact hab
    have h1 := congrArg Multiplicative.toAdd (hfix _ hm)
    revert h1; decide
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
  · exfalso; exact hk1 (SemidirectProduct.ext (Prod.ext ha hb) ht)
  · right; right; left; exact SemidirectProduct.ext (Prod.ext ha hb) ht
  · right; right; right; exact SemidirectProduct.ext (Prod.ext ha hb) ht
  · left; exact SemidirectProduct.ext (Prod.ext ha hb) ht
  · exfalso; apply hnot_fix_I gW gW _ ⟨ha.symm, hb.symm⟩
    rw [Matrix.mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  · exfalso; apply hnot_fix_J gW gW2 _ ⟨ha.symm, hb.symm⟩
    have h := congrArg Units.val (show gW * gJ * gW2⁻¹ = gJ from Units.ext (by decide))
    rw [Units.val_mul, Units.val_mul] at h; exact h
  · right; left; exact SemidirectProduct.ext (Prod.ext ha hb) ht
  · exfalso; apply hnot_fix_J gW2 gW _ ⟨ha.symm, hb.symm⟩
    have h := congrArg Units.val (show gW2 * gJ * gW⁻¹ = gJ from Units.ext (by decide))
    rw [Units.val_mul, Units.val_mul] at h; exact h
  · exfalso; apply hnot_fix_I gW2 gW2 _ ⟨ha.symm, hb.symm⟩
    rw [Matrix.mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]

lemma mulAut_H7_inj : Function.Injective (MulAut.conj : H7 →* MulAut H7) := by
  intro x y hxy
  have h1 : x * y⁻¹ ∈ Subgroup.center H7 := by
    rw [Subgroup.mem_center_iff]; intro a
    have h := congrArg (fun f : MulAut H7 => f a) (by rw [map_mul, map_inv, hxy, mul_inv_cancel] :
      MulAut.conj (x * y⁻¹) = 1)
    change (x * y⁻¹) * a * (x * y⁻¹)⁻¹ = a at h
    calc a * (x * y⁻¹) = ((x * y⁻¹) * a * (x * y⁻¹)⁻¹) * (x * y⁻¹) := by rw [h]
      _ = (x * y⁻¹) * a := by rw [mul_assoc, inv_mul_cancel, mul_one]
  rw [center_H_eq_bot act7 act7_faith act7_no_fix, Subgroup.mem_bot] at h1
  exact eq_of_mul_inv_eq_one h1

private lemma closure_K7_gens (k : K7) :
    k ∈ Subgroup.closure
      ({⟨(gW, (1 : GL2)), (1 : C2)⟩, ⟨(gJ, 1), 1⟩, ⟨(1, gW), 1⟩, ⟨(1, gJ), 1⟩,
        ⟨(1, 1), Multiplicative.ofAdd 1⟩} : Set K7) := by
  let S : Set K7 := {⟨(gW, (1 : GL2)), (1 : C2)⟩, ⟨(gJ, 1), 1⟩, ⟨(1, gW), 1⟩, ⟨(1, gJ), 1⟩,
    ⟨(1, 1), Multiplicative.ofAdd 1⟩}
  have hleft : ∀ p : GL2 × GL2, (⟨p, (1 : C2)⟩ : K7) ∈ Subgroup.closure S := by
    intro p
    have hp := closure_GL2_prod_WJ p
    induction hp using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl | rfl | rfl <;> exact Subgroup.subset_closure (by simp [S])
    | one => exact Subgroup.one_mem _
    | mul a b _ _ ha hb =>
      convert Subgroup.mul_mem _ ha hb using 1
      apply SemidirectProduct.ext
      · change a * b = a * swapGL2 1 b; rw [map_one, MulAut.one_apply]
      · exact (mul_one 1).symm
    | inv a _ ha =>
      convert Subgroup.inv_mem _ ha using 1
      refine (inv_eq_of_mul_eq_one_right ?_).symm
      apply SemidirectProduct.ext
      · change a * swapGL2 1 a⁻¹ = 1; rw [map_one, MulAut.one_apply, mul_inv_cancel]
      · exact mul_one 1
  rcases zmod2_cases (Multiplicative.toAdd k.right) with hr | hr
  · have htr : k.right = 1 := Multiplicative.toAdd.injective hr
    have hkeq : k = ⟨k.left, 1⟩ := SemidirectProduct.ext rfl htr
    rw [hkeq]; exact hleft k.left
  · have htr : k.right = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective hr
    have hkeq : k = ⟨k.left, 1⟩ * ⟨1, Multiplicative.ofAdd 1⟩ := by
      apply SemidirectProduct.ext
      · change k.left = k.left * swapGL2 1 1; rw [map_one, mul_one]
      · change k.right = 1 * Multiplicative.ofAdd 1; rw [one_mul, htr]
    rw [hkeq]
    have hmem_t : (⟨(1 : GL2 × GL2), Multiplicative.ofAdd 1⟩ : K7) ∈ Subgroup.closure S :=
      Subgroup.subset_closure (by
        right; right; right; right; exact SemidirectProduct.ext (Prod.ext rfl rfl) rfl)
    exact Subgroup.mul_mem _ (hleft k.left) hmem_t

private lemma mulAut_H7_norm_K (ψ : MulAut H7) :
    ∃ k0 : K7, ∀ k : K7, (((MulAut.conj (SemidirectProduct.inr k0 : H7))⁻¹ * ψ) (SemidirectProduct.inr k)).right = k := by
  have hpresM2 : ∀ (φ : MulAut H7) (m : M2), ∃ m' : M2, φ (SemidirectProduct.inl m) = SemidirectProduct.inl m' :=
    fun φ m => charM2_of_H act7 k7_conj_not_comm φ m
  let α_of : MulAut H7 → MulAut M2 := fun φ => aut_semidirect_M2 φ hpresM2
  let β_of : MulAut H7 → MulAut K7 := fun φ =>
    have hβ_inj : Function.Injective (fun k : K7 => (φ (SemidirectProduct.inr k)).right) := by
      intro k1 k2 h
      dsimp only at h
      have hm : SemidirectProduct.inr (k1 * k2⁻¹) = (SemidirectProduct.inr k1 : H7) * (SemidirectProduct.inr k2)⁻¹ := by
        rw [map_mul, map_inv]
      have hr : (φ (SemidirectProduct.inr (k1 * k2⁻¹))).right = 1 := by
        rw [hm, map_mul, map_inv, SemidirectProduct.mul_right, SemidirectProduct.inv_right, h, mul_inv_cancel]
      obtain ⟨m0, hm0⟩ := hpresM2 φ.symm (φ (SemidirectProduct.inr (k1 * k2⁻¹))).left
      have h1 : SemidirectProduct.inl (φ (SemidirectProduct.inr (k1 * k2⁻¹))).left =
          φ (SemidirectProduct.inr (k1 * k2⁻¹)) := SemidirectProduct.ext rfl hr.symm
      have h2 := congrArg φ hm0
      rw [φ.apply_symm_apply, h1] at h2
      have h3 := congrArg SemidirectProduct.right (φ.injective h2)
      change k1 * k2⁻¹ = 1 at h3
      exact eq_of_mul_inv_eq_one h3
    let _ : Finite K7 := Finite.of_equiv _ semidirectEquivProd.symm
    let _ := Fintype.ofFinite K7
    let hom : K7 →* K7 :=
      { toFun := fun k => (φ (SemidirectProduct.inr k)).right
        map_one' := by change (φ 1).right = 1; rw [map_one]; rfl
        map_mul' := fun x y => by rw [map_mul, map_mul]; rfl }
    MulEquiv.ofBijective hom ((Fintype.bijective_iff_injective_and_card hom).mpr ⟨hβ_inj, rfl⟩)
  have hact_equiv : ∀ (φ : MulAut H7) (k : K7) (m : M2),
      α_of φ (act7 k m) = act7 (β_of φ k) (α_of φ m) := by
    intro φ k m
    have hc : (SemidirectProduct.inl (act7 k m) : H7) =
        SemidirectProduct.inr k * SemidirectProduct.inl m * (SemidirectProduct.inr k)⁻¹ :=
      (semi_conj_inr_inl act7 k m).symm
    let fk := (φ (SemidirectProduct.inr k)).left
    have hfk : φ (SemidirectProduct.inr k) = SemidirectProduct.inl fk *
        SemidirectProduct.inr (β_of φ k) := by
      apply SemidirectProduct.ext <;> simp [fk, β_of]
    have hconj : φ (SemidirectProduct.inl (act7 k m)) = SemidirectProduct.inl (act7 (β_of φ k) (α_of φ m)) := by
      calc φ (SemidirectProduct.inl (act7 k m))
          = φ (SemidirectProduct.inr k * SemidirectProduct.inl m * (SemidirectProduct.inr k)⁻¹) := by rw [hc]
        _ = φ (SemidirectProduct.inr k) * φ (SemidirectProduct.inl m) * (φ (SemidirectProduct.inr k))⁻¹ := by
            rw [map_mul, map_mul, map_inv]
        _ = SemidirectProduct.inl fk *
              (SemidirectProduct.inr (β_of φ k) * SemidirectProduct.inl (α_of φ m) *
                (SemidirectProduct.inr (β_of φ k))⁻¹) *
              (SemidirectProduct.inl fk)⁻¹ := by
            rw [hfk, aut_semidirect_M2_apply φ hpresM2 m, mul_inv_rev]; dsimp only [α_of]; group
        _ = SemidirectProduct.inl fk *
              SemidirectProduct.inl (act7 (β_of φ k) (α_of φ m)) *
              (SemidirectProduct.inl fk)⁻¹ := by
            rw [semi_conj_inr_inl]
        _ = SemidirectProduct.inl (act7 (β_of φ k) (α_of φ m)) := semi_conj_inl _ _ _
    have h1 := congrArg SemidirectProduct.left hconj
    rw [aut_semidirect_M2_apply φ hpresM2 (act7 k m)] at h1
    exact h1
  have hfix_pres : ∀ (φ : MulAut H7) (k : K7),
      (∀ m : M2, act7 k m = m → m = 1) →
      ∀ m : M2, act7 (β_of φ k) m = m → m = 1 := by
    intro φ k hk m hm
    obtain ⟨m0, rfl⟩ := (α_of φ).surjective m
    have h0 : act7 k m0 = m0 := (α_of φ).injective (by rw [hact_equiv, hm])
    rw [hk m0 h0, map_one]
  have hconj_beta : ∀ (u : K7) (φ : MulAut H7) (k : K7),
      β_of ((MulAut.conj (SemidirectProduct.inr u))⁻¹ * φ) k = u⁻¹ * β_of φ k * u := by
    intro u φ k
    have hinv : (MulAut.conj (SemidirectProduct.inr u : H7))⁻¹ = MulAut.conj (SemidirectProduct.inr u⁻¹) := by
      rw [← map_inv, ← map_inv]
    change (((MulAut.conj (SemidirectProduct.inr u : H7))⁻¹ (φ (SemidirectProduct.inr k))).right) = _
    rw [hinv, MulAut.conj_apply]
    simp [β_of]
  have hw1_fix : ∀ m : M2, act7 ⟨(gW, 1), 1⟩ m = m → m = 1 := fun m hm => by
    apply Multiplicative.toAdd.injective
    have h := congrArg Multiplicative.toAdd hm
    change gW_mat * Multiplicative.toAdd m * (1 : GL2)⁻¹.1 = Multiplicative.toAdd m at h
    rw [inv_one, Units.val_one, Matrix.mul_one] at h
    exact gW_fix_zero _ h
  have hw1_ord3 : (⟨(gW, (1 : GL2)), (1 : C2)⟩ : K7) ^ 3 = 1 := by
    rw [k7_pow_right1]; apply SemidirectProduct.ext
    · apply Prod.ext <;> [exact Units.ext (by decide); simp]
    · rfl
  have hbw_cases := k7_ord3_fix1_cases (β_of ψ ⟨(gW, 1), 1⟩)
    (by rw [← map_pow, hw1_ord3, map_one])
    (fun h => by
      have h0 := (β_of ψ).injective (h.trans (map_one _).symm)
      exact (Units.ext_iff.ne.mpr (by decide) : gW ≠ 1) (congrArg (fun x : K7 => x.left.1) h0))
    (hfix_pres ψ _ hw1_fix)
  obtain ⟨u1, hu1⟩ : ∃ u1 : K7, β_of ((MulAut.conj (SemidirectProduct.inr u1))⁻¹ * ψ) ⟨(gW, 1), 1⟩ = ⟨(gW, 1), 1⟩ := by
    rcases hbw_cases with h | h | h | h
    · refine ⟨1, ?_⟩; rw [hconj_beta, h]; group
    · refine ⟨⟨(gJ, 1), 1⟩, ?_⟩
      rw [hconj_beta, h, k7_conj_inv_right1]
      apply SemidirectProduct.ext <;> [apply Prod.ext <;> [exact Units.ext (by decide); simp]; rfl]
    · refine ⟨⟨1, Multiplicative.ofAdd 1⟩, ?_⟩
      rw [hconj_beta, h, k7_conj_inv_ofAdd1]
      apply SemidirectProduct.ext <;> [apply Prod.ext <;> simp; rfl]
    · refine ⟨⟨(1, gJ), Multiplicative.ofAdd 1⟩, ?_⟩
      rw [hconj_beta, h, k7_conj_inv_ofAdd1]
      apply SemidirectProduct.ext <;> [apply Prod.ext <;> [exact Units.ext (by decide); simp]; rfl]
  let ψ1 : MulAut H7 := (MulAut.conj (SemidirectProduct.inr u1))⁻¹ * ψ
  have hk7_ord2_t1 : ∀ k : K7, k ^ 2 = 1 → Commute k ⟨(gW, 1), 1⟩ → k.right = 1 := by
    intro k _ hcomm
    rcases zmod2_cases (Multiplicative.toAdd k.right) with hr | hr
    · exact Multiplicative.toAdd.injective hr
    · exfalso
      have htr1 : k.right = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective hr
      have hl := congrArg SemidirectProduct.left hcomm.eq
      change k.left * swapGL2 k.right (gW, 1) = (gW, 1) * swapGL2 1 k.left at hl
      rw [htr1, swapGL2_ofAdd1, swapGL2_one] at hl
      have h2 := congrArg (fun p : GL2 × GL2 => p.2.1) hl
      change k.left.2.1 * gW_mat = 1 * k.left.2.1 at h2
      rw [Matrix.one_mul] at h2
      rcases gl2_cases k.left.2 with h | h | h | h | h | h <;> (rw [h] at h2; revert h2; decide)
  have hcomm_gw_cases : ∀ a : GL2, Commute a gW → a = 1 ∨ a = gW ∨ a = gW2 := by
    intro a ha
    rcases gl2_cases a with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exfalso; have h := congrArg Units.val ha.eq; revert h; decide
    · exfalso; have h := congrArg Units.val ha.eq; revert h; decide
    · exfalso; have h := congrArg Units.val ha.eq; revert h; decide
  have h1j_shape : (β_of ψ1 ⟨(1, gJ), 1⟩).right = 1 ∧
      (β_of ψ1 ⟨(1, gJ), 1⟩).left.1 = 1 ∧
      (β_of ψ1 ⟨(1, gJ), 1⟩).left.2 ^ 2 = 1 ∧
      (β_of ψ1 ⟨(1, gJ), 1⟩).left.2 ≠ 1 := by
    have hsq : β_of ψ1 ⟨(1, gJ), 1⟩ ^ 2 = 1 := by
      rw [← map_pow]; convert map_one (β_of ψ1)
      rw [k7_pow_right1]; apply SemidirectProduct.ext <;> [apply Prod.ext <;> [simp; exact Units.ext (by decide)]; rfl]
    have hcomm : Commute (β_of ψ1 ⟨(1, gJ), 1⟩) ⟨(gW, 1), 1⟩ := by
      rw [← hu1]
      exact (k7_comm_of_comm (1, gJ) (gW, 1) (by rw [Commute, SemiconjBy]; apply Prod.ext <;> simp)).map (β_of ψ1)
    have htr := hk7_ord2_t1 _ hsq hcomm
    have hcl := congrArg SemidirectProduct.left hcomm.eq
    change (β_of ψ1 ⟨(1, gJ), 1⟩).left * swapGL2 (β_of ψ1 ⟨(1, gJ), 1⟩).right (gW, 1) =
      (gW, 1) * swapGL2 1 (β_of ψ1 ⟨(1, gJ), 1⟩).left at hcl
    rw [htr, swapGL2_one, swapGL2_one] at hcl
    have hsql : (β_of ψ1 ⟨(1, gJ), 1⟩).left ^ 2 = 1 := by
      have h := congrArg SemidirectProduct.left hsq
      rw [sq] at h ⊢
      change (β_of ψ1 ⟨(1, gJ), 1⟩).left * swapGL2 (β_of ψ1 ⟨(1, gJ), 1⟩).right (β_of ψ1 ⟨(1, gJ), 1⟩).left = 1 at h
      rwa [htr, swapGL2_one] at h
    have ha2 : (β_of ψ1 ⟨(1, gJ), 1⟩).left.1 ^ 2 = 1 := congrArg Prod.fst hsql
    have hfst : (β_of ψ1 ⟨(1, gJ), 1⟩).left.1 = 1 := by
      rcases hcomm_gw_cases _ (congrArg Prod.fst hcl) with h | h | h
      · exact h
      · exfalso; have h0 := congrArg Units.val ha2; rw [h] at h0; revert h0; decide
      · exfalso; have h0 := congrArg Units.val ha2; rw [h] at h0; revert h0; decide
    have hne : (β_of ψ1 ⟨(1, gJ), 1⟩).left.2 ≠ 1 := fun h => by
      have h0 : β_of ψ1 ⟨(1, gJ), 1⟩ = 1 := SemidirectProduct.ext (Prod.ext hfst h) htr
      have h1 := (β_of ψ1).injective (h0.trans (map_one _).symm)
      exact (Units.ext_iff.ne.mpr (by decide) : gJ ≠ 1) (congrArg (fun x : K7 => x.left.2) h1)
    exact ⟨htr, hfst, congrArg Prod.snd hsql, hne⟩
  obtain ⟨R1, hR1⟩ := gl2_ord2_conj_gJ (β_of ψ1 ⟨(1, gJ), 1⟩).left.2 h1j_shape.2.2.1 h1j_shape.2.2.2
  let u2 : K7 := ⟨(1, R1⁻¹), 1⟩
  let ψ2 : MulAut H7 := (MulAut.conj (SemidirectProduct.inr u2))⁻¹ * ψ1
  have hu2_conj : ∀ (p : GL2 × GL2), u2⁻¹ * ⟨p, (1 : C2)⟩ * u2 = ⟨(p.1, R1 * p.2 * R1⁻¹), 1⟩ := fun p => by
    have h : u2⁻¹ * ⟨p, (1 : C2)⟩ * (u2⁻¹)⁻¹ = ⟨(1, R1) * p * (1, R1)⁻¹, 1⟩ := by
      rw [show u2⁻¹ = ⟨(1, R1), 1⟩ by rw [k7_inv_right1]; apply SemidirectProduct.ext <;> [apply Prod.ext <;> simp; rfl]]
      exact k7_conj_right1 (1, R1) p
    rw [inv_inv] at h
    rw [h]; apply SemidirectProduct.ext <;> [apply Prod.ext <;> simp [mul_assoc]; rfl]
  have hψ2_w1 : β_of ψ2 ⟨(gW, 1), 1⟩ = ⟨(gW, 1), 1⟩ := by
    rw [hconj_beta, hu1, hu2_conj]; apply SemidirectProduct.ext <;> simp
  have hψ2_1j : β_of ψ2 ⟨(1, gJ), 1⟩ = ⟨(1, gJ), 1⟩ := by
    rw [hconj_beta]
    have hpeq : β_of ψ1 ⟨(1, gJ), 1⟩ = ⟨(β_of ψ1 ⟨(1, gJ), 1⟩).left, 1⟩ :=
      SemidirectProduct.ext rfl h1j_shape.1
    rw [hpeq, hu2_conj, h1j_shape.2.1, hR1]
  have hj1_t1 : (β_of ψ2 ⟨(gJ, 1), 1⟩).right = 1 := by
    have hsq : β_of ψ2 ⟨(gJ, 1), 1⟩ ^ 2 = 1 := by
      rw [← map_pow]; convert map_one (β_of ψ2)
      rw [k7_pow_right1]; apply SemidirectProduct.ext <;> [apply Prod.ext <;> [exact Units.ext (by decide); simp]; rfl]
    have hcomm : Commute (β_of ψ2 ⟨(gJ, 1), 1⟩) ⟨(1, gJ), 1⟩ := by
      rw [← hψ2_1j]
      exact (k7_comm_of_comm (gJ, 1) (1, gJ) (by rw [Commute, SemiconjBy]; apply Prod.ext <;> simp)).map (β_of ψ2)
    rcases zmod2_cases (Multiplicative.toAdd (β_of ψ2 ⟨(gJ, 1), 1⟩).right) with hr | hr
    · exact Multiplicative.toAdd.injective hr
    · exfalso
      have htr1 : (β_of ψ2 ⟨(gJ, 1), 1⟩).right = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective hr
      have hl := congrArg SemidirectProduct.left hcomm.eq
      change (β_of ψ2 ⟨(gJ, 1), 1⟩).left * swapGL2 (β_of ψ2 ⟨(gJ, 1), 1⟩).right (1, gJ) =
        (1, gJ) * swapGL2 1 (β_of ψ2 ⟨(gJ, 1), 1⟩).left at hl
      rw [htr1, swapGL2_ofAdd1, swapGL2_one] at hl
      have h1 := congrArg (fun p : GL2 × GL2 => p.1.1) hl
      change (β_of ψ2 ⟨(gJ, 1), 1⟩).left.1.1 * gJ_mat = 1 * (β_of ψ2 ⟨(gJ, 1), 1⟩).left.1.1 at h1
      rw [Matrix.one_mul] at h1
      have h1' : (β_of ψ2 ⟨(gJ, 1), 1⟩).left.1 * gJ = (β_of ψ2 ⟨(gJ, 1), 1⟩).left.1 := Units.ext h1
      exact (Units.ext_iff.ne.mpr (by decide) : gJ ≠ 1) (mul_left_cancel (h1'.trans (mul_one _).symm))
  have h1w_t1 : (β_of ψ2 ⟨(1, gW), 1⟩).right = 1 := by
    have h3 : β_of ψ2 ⟨(1, gW), 1⟩ ^ 3 = 1 := by
      rw [← map_pow]; convert map_one (β_of ψ2)
      rw [k7_pow_right1]; apply SemidirectProduct.ext <;> [apply Prod.ext <;> [simp; exact Units.ext (by decide)]; rfl]
    rcases zmod2_cases (Multiplicative.toAdd (β_of ψ2 ⟨(1, gW), 1⟩).right) with hr | hr
    · exact Multiplicative.toAdd.injective hr
    · exfalso
      have hr1 := Multiplicative.toAdd.injective hr
      have hk3_r : (β_of ψ2 ⟨(1, gW), 1⟩ ^ 3).right = 1 := by rw [h3]; rfl
      have hk3_r' : (β_of ψ2 ⟨(1, gW), 1⟩ ^ 3).right = (β_of ψ2 ⟨(1, gW), 1⟩).right ^ 3 := by
        rw [pow_succ, pow_succ, pow_one, SemidirectProduct.mul_right, SemidirectProduct.mul_right]
        rw [pow_succ, pow_succ, pow_one]
      rw [hk3_r', hr1] at hk3_r; revert hk3_r; decide
  have hj1_fst : (β_of ψ2 ⟨(gJ, 1), 1⟩).left.1 = gJ ∨
      (β_of ψ2 ⟨(gJ, 1), 1⟩).left.1 = gB1 ∨
      (β_of ψ2 ⟨(gJ, 1), 1⟩).left.1 = gB2 := by
    have hsq : β_of ψ2 ⟨(gJ, 1), 1⟩ ^ 2 = 1 := by
      rw [← map_pow]; convert map_one (β_of ψ2)
      rw [k7_pow_right1]; apply SemidirectProduct.ext <;> [apply Prod.ext <;> [exact Units.ext (by decide); simp]; rfl]
    have hsql : (β_of ψ2 ⟨(gJ, 1), 1⟩).left ^ 2 = 1 := by
      have h := congrArg SemidirectProduct.left hsq
      rw [sq] at h ⊢
      change (β_of ψ2 ⟨(gJ, 1), 1⟩).left * swapGL2 (β_of ψ2 ⟨(gJ, 1), 1⟩).right (β_of ψ2 ⟨(gJ, 1), 1⟩).left = 1 at h
      rwa [hj1_t1, swapGL2_one] at h
    have ha2 : (β_of ψ2 ⟨(gJ, 1), 1⟩).left.1 ^ 2 = 1 := congrArg Prod.fst hsql
    have hj1_ncW : ¬ Commute (β_of ψ2 ⟨(gJ, 1), 1⟩) ⟨(gW, 1), 1⟩ := by
      rw [← hψ2_w1]
      intro h
      have h0 : (⟨(gJ, 1), (1 : C2)⟩ : K7) * ⟨(gW, 1), 1⟩ = ⟨(gW, 1), 1⟩ * ⟨(gJ, 1), 1⟩ := by
        apply (β_of ψ2).injective; rw [map_mul, map_mul]; exact h.eq
      have hg0 := congrArg (fun x : K7 => x.left.1.1) h0
      rw [k7_mul_one_right, k7_mul_one_right] at hg0
      change gJ_mat * gW_mat = gW_mat * gJ_mat at hg0
      revert hg0; decide
    rcases gl2_cases (β_of ψ2 ⟨(gJ, 1), 1⟩).left.1 with h | h | h | h | h | h
    · exfalso; apply hj1_ncW; rw [Commute, SemiconjBy]; apply SemidirectProduct.ext
      · have hrt : β_of ψ2 ⟨(gJ, 1), 1⟩ = ⟨(β_of ψ2 ⟨(gJ, 1), 1⟩).left, 1⟩ := SemidirectProduct.ext rfl hj1_t1
        have hp : (β_of ψ2 ⟨(gJ, 1), 1⟩).left = (1, (β_of ψ2 ⟨(gJ, 1), 1⟩).left.2) := Prod.ext h rfl
        rw [hrt, k7_mul_one_right, k7_mul_one_right, hp]; apply Prod.ext <;> simp
      · change (β_of ψ2 ⟨(gJ, 1), 1⟩).right * 1 = 1 * (β_of ψ2 ⟨(gJ, 1), 1⟩).right
        rw [hj1_t1, mul_one]
    · exfalso; have h0 := congrArg Units.val ha2; rw [h] at h0; revert h0; decide
    · exfalso; have h0 := congrArg Units.val ha2; rw [h] at h0; revert h0; decide
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have h1w_shape : (β_of ψ2 ⟨(1, gW), 1⟩).left.1 = 1 ∧
      ((β_of ψ2 ⟨(1, gW), 1⟩).left.2 = gW ∨ (β_of ψ2 ⟨(1, gW), 1⟩).left.2 = gW2) := by
    have hcommW : Commute (β_of ψ2 ⟨(1, gW), 1⟩) ⟨(gW, 1), 1⟩ := by
      rw [← hψ2_w1]
      exact (k7_comm_of_comm (1, gW) (gW, 1) (by rw [Commute, SemiconjBy]; apply Prod.ext <;> simp)).map (β_of ψ2)
    have hcl := congrArg SemidirectProduct.left hcommW.eq
    change (β_of ψ2 ⟨(1, gW), 1⟩).left * swapGL2 (β_of ψ2 ⟨(1, gW), 1⟩).right (gW, 1) =
      (gW, 1) * swapGL2 1 (β_of ψ2 ⟨(1, gW), 1⟩).left at hcl
    rw [h1w_t1, swapGL2_one, swapGL2_one] at hcl
    have hcomm_1w_j1 : Commute (β_of ψ2 ⟨(1, gW), 1⟩) (β_of ψ2 ⟨(gJ, 1), 1⟩) :=
      (k7_comm_of_comm (1, gW) (gJ, 1) (by rw [Commute, SemiconjBy]; apply Prod.ext <;> simp)).map (β_of ψ2)
    have hcl2 := congrArg SemidirectProduct.left hcomm_1w_j1.eq
    change (β_of ψ2 ⟨(1, gW), 1⟩).left * swapGL2 (β_of ψ2 ⟨(1, gW), 1⟩).right (β_of ψ2 ⟨(gJ, 1), 1⟩).left =
      (β_of ψ2 ⟨(gJ, 1), 1⟩).left * swapGL2 (β_of ψ2 ⟨(gJ, 1), 1⟩).right (β_of ψ2 ⟨(1, gW), 1⟩).left at hcl2
    rw [h1w_t1, hj1_t1, swapGL2_one, swapGL2_one] at hcl2
    have hfst : (β_of ψ2 ⟨(1, gW), 1⟩).left.1 = 1 := by
      rcases hcomm_gw_cases _ (congrArg Prod.fst hcl) with h | h | h
      · exact h
      · exfalso; have hc := congrArg Prod.fst hcl2; rw [Prod.fst_mul, Prod.fst_mul, h] at hc
        rcases hj1_fst with hb | hb | hb <;> (rw [hb] at hc; have hv := congrArg Units.val hc; revert hv; decide)
      · exfalso; have hc := congrArg Prod.fst hcl2; rw [Prod.fst_mul, Prod.fst_mul, h] at hc
        rcases hj1_fst with hb | hb | hb <;> (rw [hb] at hc; have hv := congrArg Units.val hc; revert hv; decide)
    have h3 : β_of ψ2 ⟨(1, gW), 1⟩ ^ 3 = 1 := by
      rw [← map_pow]; convert map_one (β_of ψ2)
      rw [k7_pow_right1]; apply SemidirectProduct.ext <;> [apply Prod.ext <;> [simp; exact Units.ext (by decide)]; rfl]
    have hb3 : (β_of ψ2 ⟨(1, gW), 1⟩).left.2 ^ 3 = 1 := by
      have heq : β_of ψ2 ⟨(1, gW), 1⟩ = ⟨(β_of ψ2 ⟨(1, gW), 1⟩).left, 1⟩ := SemidirectProduct.ext rfl h1w_t1
      rw [heq, k7_pow_right1] at h3
      exact congrArg (fun x : K7 => x.left.2) h3
    have hne : (β_of ψ2 ⟨(1, gW), 1⟩).left.2 ≠ 1 := fun h => by
      have h0 : β_of ψ2 ⟨(1, gW), 1⟩ = 1 := SemidirectProduct.ext (Prod.ext hfst h) h1w_t1
      have h1 := (β_of ψ2).injective (h0.trans (map_one _).symm)
      exact (Units.ext_iff.ne.mpr (by decide) : gW ≠ 1) (congrArg (fun x : K7 => x.left.2) h1)
    have hsnd : (β_of ψ2 ⟨(1, gW), 1⟩).left.2 = gW ∨ (β_of ψ2 ⟨(1, gW), 1⟩).left.2 = gW2 := by
      rcases gl2_cases (β_of ψ2 ⟨(1, gW), 1⟩).left.2 with h | h | h | h | h | h
      · exfalso; exact hne h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; have h0 := congrArg Units.val hb3; rw [h] at h0; revert h0; decide
      · exfalso; have h0 := congrArg Units.val hb3; rw [h] at h0; revert h0; decide
      · exfalso; have h0 := congrArg Units.val hb3; rw [h] at h0; revert h0; decide
    exact ⟨hfst, hsnd⟩
  have hj1_shape : ((β_of ψ2 ⟨(gJ, 1), 1⟩).left.1 ^ 2 = 1 ∧ (β_of ψ2 ⟨(gJ, 1), 1⟩).left.1 ≠ 1) ∧
      (β_of ψ2 ⟨(gJ, 1), 1⟩).left.2 = 1 := by
    have hsq : β_of ψ2 ⟨(gJ, 1), 1⟩ ^ 2 = 1 := by
      rw [← map_pow]; convert map_one (β_of ψ2)
      rw [k7_pow_right1]; apply SemidirectProduct.ext <;> [apply Prod.ext <;> [exact Units.ext (by decide); simp]; rfl]
    have hsql : (β_of ψ2 ⟨(gJ, 1), 1⟩).left ^ 2 = 1 := by
      have h := congrArg SemidirectProduct.left hsq
      rw [sq] at h ⊢
      change (β_of ψ2 ⟨(gJ, 1), 1⟩).left * swapGL2 (β_of ψ2 ⟨(gJ, 1), 1⟩).right (β_of ψ2 ⟨(gJ, 1), 1⟩).left = 1 at h
      rwa [hj1_t1, swapGL2_one] at h
    have hfst_ne : (β_of ψ2 ⟨(gJ, 1), 1⟩).left.1 ≠ 1 := by
      rcases hj1_fst with h | h | h <;> (rw [h]; exact Units.ext_iff.ne.mpr (by decide))
    have hcomm := (k7_comm_of_comm (gJ, 1) (1, gW) (by rw [Commute, SemiconjBy]; apply Prod.ext <;> simp)).map (β_of ψ2)
    have hcl := congrArg SemidirectProduct.left hcomm.eq
    change (β_of ψ2 ⟨(gJ, 1), 1⟩).left * swapGL2 (β_of ψ2 ⟨(gJ, 1), 1⟩).right (β_of ψ2 ⟨(1, gW), 1⟩).left =
      (β_of ψ2 ⟨(1, gW), 1⟩).left * swapGL2 (β_of ψ2 ⟨(1, gW), 1⟩).right (β_of ψ2 ⟨(gJ, 1), 1⟩).left at hcl
    rw [hj1_t1, h1w_t1, swapGL2_one, swapGL2_one] at hcl
    have hc2 := congrArg Prod.snd hcl
    rw [Prod.snd_mul, Prod.snd_mul] at hc2
    have hb2 := congrArg Prod.snd hsql
    have hsnd : (β_of ψ2 ⟨(gJ, 1), 1⟩).left.2 = 1 := by
      rcases h1w_shape.2 with hw | hw
      · rw [hw] at hc2; exact gl2_ord3_comm_ord2_false gW _ (Or.inl rfl) hb2 hc2
      · rw [hw] at hc2; exact gl2_ord3_comm_ord2_false gW2 _ (Or.inr rfl) hb2 hc2
    exact ⟨⟨congrArg Prod.fst hsql, hfst_ne⟩, hsnd⟩
  obtain ⟨L1, hL1_comm, hL1⟩ := gl2_conj_gJ_comm_gW (β_of ψ2 ⟨(gJ, 1), 1⟩).left.1 hj1_shape.1.1 hj1_shape.1.2
  let u3 : K7 := ⟨(L1⁻¹, 1), 1⟩
  let ψ3 : MulAut H7 := (MulAut.conj (SemidirectProduct.inr u3))⁻¹ * ψ2
  have hu3_conj : ∀ (p : GL2 × GL2), u3⁻¹ * ⟨p, (1 : C2)⟩ * u3 = ⟨(L1 * p.1 * L1⁻¹, p.2), 1⟩ := fun p => by
    have h : u3⁻¹ * ⟨p, (1 : C2)⟩ * (u3⁻¹)⁻¹ = ⟨(L1, 1) * p * (L1, 1)⁻¹, 1⟩ := by
      rw [show u3⁻¹ = ⟨(L1, 1), 1⟩ by rw [k7_inv_right1]; apply SemidirectProduct.ext <;> [apply Prod.ext <;> simp; rfl]]
      exact k7_conj_right1 (L1, 1) p
    rw [inv_inv] at h
    rw [h]; apply SemidirectProduct.ext <;> [apply Prod.ext <;> simp [mul_assoc]; rfl]
  have hψ3_w1 : β_of ψ3 ⟨(gW, 1), 1⟩ = ⟨(gW, 1), 1⟩ := by
    rw [hconj_beta, hψ2_w1]
    have hL1_w' : L1 * gW * L1⁻¹ = gW := by
      rcases hL1_comm with rfl | rfl | rfl <;> [group; exact Units.ext (by decide); exact Units.ext (by decide)]
    rw [hu3_conj, hL1_w']
  have hψ3_1j : β_of ψ3 ⟨(1, gJ), 1⟩ = ⟨(1, gJ), 1⟩ := by
    rw [hconj_beta, hψ2_1j, hu3_conj]; apply SemidirectProduct.ext <;> simp
  have hψ3_j1 : β_of ψ3 ⟨(gJ, 1), 1⟩ = ⟨(gJ, 1), 1⟩ := by
    rw [hconj_beta]
    have hpeq : β_of ψ2 ⟨(gJ, 1), 1⟩ = ⟨(β_of ψ2 ⟨(gJ, 1), 1⟩).left, 1⟩ := SemidirectProduct.ext rfl hj1_t1
    rw [hpeq, hu3_conj, hj1_shape.2, hL1]
  have hψ3_1w : β_of ψ3 ⟨(1, gW), 1⟩ = ⟨(1, gW), 1⟩ ∨ β_of ψ3 ⟨(1, gW), 1⟩ = ⟨(1, gW2), 1⟩ := by
    rw [hconj_beta]
    have hpeq : β_of ψ2 ⟨(1, gW), 1⟩ = ⟨(β_of ψ2 ⟨(1, gW), 1⟩).left, 1⟩ := SemidirectProduct.ext rfl h1w_t1
    rw [hpeq, hu3_conj, h1w_shape.1]
    simp only [mul_one, mul_inv_cancel]
    rcases h1w_shape.2 with h | h <;> rw [h] <;> [left; right] <;> rfl
  obtain ⟨u4, hu4_1w, hu4_w1, hu4_1j, hu4_j1⟩ :
      ∃ u4 : K7,
        β_of ((MulAut.conj (SemidirectProduct.inr u4))⁻¹ * ψ3) ⟨(1, gW), 1⟩ = ⟨(1, gW), 1⟩ ∧
        β_of ((MulAut.conj (SemidirectProduct.inr u4))⁻¹ * ψ3) ⟨(gW, 1), 1⟩ = ⟨(gW, 1), 1⟩ ∧
        β_of ((MulAut.conj (SemidirectProduct.inr u4))⁻¹ * ψ3) ⟨(1, gJ), 1⟩ = ⟨(1, gJ), 1⟩ ∧
        β_of ((MulAut.conj (SemidirectProduct.inr u4))⁻¹ * ψ3) ⟨(gJ, 1), 1⟩ = ⟨(gJ, 1), 1⟩ := by
    rcases hψ3_1w with h | h
    · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> [rw [hconj_beta, h]; rw [hconj_beta, hψ3_w1]; rw [hconj_beta, hψ3_1j]; rw [hconj_beta, hψ3_j1]] <;> group
    · refine ⟨⟨(1, gJ), 1⟩, ?_, ?_, ?_, ?_⟩
      all_goals
        rw [hconj_beta]
      · rw [h, k7_conj_inv_right1]; apply SemidirectProduct.ext <;> [apply Prod.ext <;> [simp; exact Units.ext (by decide)]; rfl]
      · rw [hψ3_w1, k7_conj_inv_right1]; apply SemidirectProduct.ext <;> [apply Prod.ext <;> simp; rfl]
      · rw [hψ3_1j, k7_conj_inv_right1]; apply SemidirectProduct.ext <;> [apply Prod.ext <;> simp; rfl]
      · rw [hψ3_j1, k7_conj_inv_right1]; apply SemidirectProduct.ext <;> [apply Prod.ext <;> simp; rfl]
  let ψ4 : MulAut H7 := (MulAut.conj (SemidirectProduct.inr u4))⁻¹ * ψ3
  have hψ4_p1 : ∀ p : GL2 × GL2, β_of ψ4 ⟨p, 1⟩ = ⟨p, 1⟩ := fun p => by
    let S4 : Subgroup K7 := Subgroup.closure
      ({⟨(gW, (1 : GL2)), (1 : C2)⟩, ⟨(gJ, 1), 1⟩, ⟨(1, gW), 1⟩, ⟨(1, gJ), 1⟩} : Set K7)
    have hp_mem : ∀ q : GL2 × GL2, (⟨q, (1 : C2)⟩ : K7) ∈ S4 := fun q => by
      have hq := closure_GL2_prod_WJ q
      induction hq using Subgroup.closure_induction with
      | mem y hy => rcases hy with rfl | rfl | rfl | rfl <;> exact Subgroup.subset_closure (by simp)
      | one => exact Subgroup.one_mem _
      | mul a b _ _ ha hb => convert Subgroup.mul_mem _ ha hb using 1; rw [k7_mul_one_right]
      | inv a _ ha => convert Subgroup.inv_mem _ ha using 1; rw [k7_inv_right1]
    have hS4 : ∀ k ∈ S4, β_of ψ4 k = k := fun k hk => by
      induction hk using Subgroup.closure_induction with
      | mem y hy => rcases hy with rfl | rfl | rfl | rfl <;> [exact hu4_w1; exact hu4_j1; exact hu4_1w; exact hu4_1j]
      | one => exact map_one (β_of ψ4)
      | mul a b _ _ ha hb => rw [map_mul, ha, hb]
      | inv a _ ha => rw [map_inv, ha]
    exact hS4 ⟨p, 1⟩ (hp_mem p)
  let τ : K7 := ⟨1, Multiplicative.ofAdd 1⟩
  have hτ_conj : ∀ p : GL2 × GL2, τ * ⟨p, 1⟩ * τ⁻¹ = ⟨(p.2, p.1), 1⟩ := fun p => by
    dsimp [τ]
    have h := k7_conj_ofAdd1 (1 : GL2 × GL2) p
    simpa using h
  have hβ4_τ : β_of ψ4 τ = τ := by
    have hconj_p : ∀ p : GL2 × GL2, β_of ψ4 τ * ⟨p, 1⟩ * (β_of ψ4 τ)⁻¹ = ⟨(p.2, p.1), 1⟩ := fun p => by
      have h := congrArg (β_of ψ4) (hτ_conj p)
      rw [map_mul, map_mul, map_inv, hψ4_p1 p, hψ4_p1 (p.2, p.1)] at h
      exact h
    have htr : (β_of ψ4 τ).right = Multiplicative.ofAdd 1 := by
      rcases zmod2_cases (Multiplicative.toAdd (β_of ψ4 τ).right) with hr | hr
      · exfalso
        have ht1 := Multiplicative.toAdd.injective hr
        have hpeq : β_of ψ4 τ = ⟨(β_of ψ4 τ).left, 1⟩ := SemidirectProduct.ext rfl ht1
        have h := congrArg SemidirectProduct.left (hconj_p (gW, 1))
        rw [hpeq, k7_conj_right1] at h
        have hf := congrArg Prod.fst h
        rw [Prod.fst_mul, Prod.fst_mul, Prod.fst_inv] at hf
        have hbad : gW = 1 := by
          calc gW = (β_of ψ4 τ).left.1⁻¹ * ((β_of ψ4 τ).left.1 * gW * (β_of ψ4 τ).left.1⁻¹) * (β_of ψ4 τ).left.1 := by group
            _ = (β_of ψ4 τ).left.1⁻¹ * 1 * (β_of ψ4 τ).left.1 := by rw [hf]
            _ = 1 := by group
        exact (Units.ext_iff.ne.mpr (by decide) : gW ≠ 1) hbad
      · exact Multiplicative.toAdd.injective hr
    have hpeq : β_of ψ4 τ = ⟨(β_of ψ4 τ).left, Multiplicative.ofAdd 1⟩ := SemidirectProduct.ext rfl htr
    have hL_conj : ∀ a : GL2, (β_of ψ4 τ).left.1 * a * (β_of ψ4 τ).left.1⁻¹ = a := fun a => by
      have h := congrArg (fun x : K7 => x.left.1) (hconj_p (1, a))
      rw [hpeq, k7_conj_ofAdd1] at h
      exact h
    have hR_conj : ∀ a : GL2, (β_of ψ4 τ).left.2 * a * (β_of ψ4 τ).left.2⁻¹ = a := fun a => by
      have h := congrArg (fun x : K7 => x.left.2) (hconj_p (a, 1))
      rw [hpeq, k7_conj_ofAdd1] at h
      exact h
    have hL1 : (β_of ψ4 τ).left.1 = 1 := by
      rw [← Subgroup.mem_bot, ← center_GL2, Subgroup.mem_center_iff]
      intro a; exact mul_eq_of_eq_mul_inv (hL_conj a).symm
    have hR1 : (β_of ψ4 τ).left.2 = 1 := by
      rw [← Subgroup.mem_bot, ← center_GL2, Subgroup.mem_center_iff]
      intro a; exact mul_eq_of_eq_mul_inv (hR_conj a).symm
    exact SemidirectProduct.ext (Prod.ext hL1 hR1) htr
  have hψ4_R : ∀ k : K7, (ψ4 (SemidirectProduct.inr k)).right = k := fun k => by
    change β_of ψ4 k = k
    have hk := closure_K7_gens k
    induction hk using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact hψ4_p1 (gW, 1)
      · exact hψ4_p1 (gJ, 1)
      · exact hψ4_p1 (1, gW)
      · exact hψ4_p1 (1, gJ)
      · exact hβ4_τ
    | one => exact map_one (β_of ψ4)
    | mul a b _ _ ha hb => rw [map_mul, ha, hb]
    | inv a _ ha => rw [map_inv, ha]
  refine ⟨u1 * u2 * u3 * u4, fun k => ?_⟩
  have hconj : (MulAut.conj (SemidirectProduct.inr (u1 * u2 * u3 * u4) : H7) : MulAut H7)⁻¹ * ψ = ψ4 := by
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, mul_inv_rev, mul_inv_rev, mul_inv_rev,
      mul_assoc, mul_assoc, mul_assoc]
  rw [hconj]
  exact hψ4_R k

lemma mulAut_H7_surj : Function.Surjective (MulAut.conj : H7 →* MulAut H7) := by
  intro ψ
  have hpresM2 : ∀ (φ : MulAut H7) (m : M2), ∃ m' : M2, φ (SemidirectProduct.inl m) = SemidirectProduct.inl m' :=
    fun φ m => charM2_of_H act7 k7_conj_not_comm φ m
  let α_of : MulAut H7 → MulAut M2 := fun φ => aut_semidirect_M2 φ hpresM2
  let β_of : MulAut H7 → MulAut K7 := fun φ =>
    have hβ_inj : Function.Injective (fun k : K7 => (φ (SemidirectProduct.inr k)).right) := by
      intro k1 k2 h
      dsimp only at h
      have hm : SemidirectProduct.inr (k1 * k2⁻¹) = (SemidirectProduct.inr k1 : H7) * (SemidirectProduct.inr k2)⁻¹ := by
        rw [map_mul, map_inv]
      have hr : (φ (SemidirectProduct.inr (k1 * k2⁻¹))).right = 1 := by
        rw [hm, map_mul, map_inv, SemidirectProduct.mul_right, SemidirectProduct.inv_right, h, mul_inv_cancel]
      obtain ⟨m0, hm0⟩ := hpresM2 φ.symm (φ (SemidirectProduct.inr (k1 * k2⁻¹))).left
      have h1 : SemidirectProduct.inl (φ (SemidirectProduct.inr (k1 * k2⁻¹))).left =
          φ (SemidirectProduct.inr (k1 * k2⁻¹)) := SemidirectProduct.ext rfl hr.symm
      have h2 := congrArg φ hm0
      rw [φ.apply_symm_apply, h1] at h2
      have h3 := congrArg SemidirectProduct.right (φ.injective h2)
      change k1 * k2⁻¹ = 1 at h3
      exact eq_of_mul_inv_eq_one h3
    let _ : Finite K7 := Finite.of_equiv _ semidirectEquivProd.symm
    let _ := Fintype.ofFinite K7
    let hom : K7 →* K7 :=
      { toFun := fun k => (φ (SemidirectProduct.inr k)).right
        map_one' := by change (φ 1).right = 1; rw [map_one]; rfl
        map_mul' := fun x y => by rw [map_mul, map_mul]; rfl }
    MulEquiv.ofBijective hom ((Fintype.bijective_iff_injective_and_card hom).mpr ⟨hβ_inj, rfl⟩)
  have hact_equiv : ∀ (φ : MulAut H7) (k : K7) (m : M2),
      α_of φ (act7 k m) = act7 (β_of φ k) (α_of φ m) := by
    intro φ k m
    have hc : (SemidirectProduct.inl (act7 k m) : H7) =
        SemidirectProduct.inr k * SemidirectProduct.inl m * (SemidirectProduct.inr k)⁻¹ :=
      (semi_conj_inr_inl act7 k m).symm
    let fk := (φ (SemidirectProduct.inr k)).left
    have hfk : φ (SemidirectProduct.inr k) = SemidirectProduct.inl fk *
        SemidirectProduct.inr (β_of φ k) := by
      apply SemidirectProduct.ext <;> simp [fk, β_of]
    have hconj : φ (SemidirectProduct.inl (act7 k m)) = SemidirectProduct.inl (act7 (β_of φ k) (α_of φ m)) := by
      calc φ (SemidirectProduct.inl (act7 k m))
          = φ (SemidirectProduct.inr k * SemidirectProduct.inl m * (SemidirectProduct.inr k)⁻¹) := by rw [hc]
        _ = φ (SemidirectProduct.inr k) * φ (SemidirectProduct.inl m) * (φ (SemidirectProduct.inr k))⁻¹ := by
            rw [map_mul, map_mul, map_inv]
        _ = SemidirectProduct.inl fk *
              (SemidirectProduct.inr (β_of φ k) * SemidirectProduct.inl (α_of φ m) *
                (SemidirectProduct.inr (β_of φ k))⁻¹) *
              (SemidirectProduct.inl fk)⁻¹ := by
            rw [hfk, aut_semidirect_M2_apply φ hpresM2 m, mul_inv_rev]; dsimp only [α_of]; group
        _ = SemidirectProduct.inl fk *
              SemidirectProduct.inl (act7 (β_of φ k) (α_of φ m)) *
              (SemidirectProduct.inl fk)⁻¹ := by
            rw [semi_conj_inr_inl]
        _ = SemidirectProduct.inl (act7 (β_of φ k) (α_of φ m)) := semi_conj_inl _ _ _
    have h1 := congrArg SemidirectProduct.left hconj
    rw [aut_semidirect_M2_apply φ hpresM2 (act7 k m)] at h1
    exact h1
  have hw1_fix : ∀ m : M2, act7 ⟨(gW, 1), 1⟩ m = m → m = 1 := fun m hm => by
    apply Multiplicative.toAdd.injective
    have h := congrArg Multiplicative.toAdd hm
    change gW_mat * Multiplicative.toAdd m * (1 : GL2)⁻¹.1 = Multiplicative.toAdd m at h
    rw [inv_one, Units.val_one, Matrix.mul_one] at h
    exact gW_fix_zero _ h
  let τ : K7 := ⟨1, Multiplicative.ofAdd 1⟩
  obtain ⟨k0, hk0⟩ := mulAut_H7_norm_K ψ
  let ψ4 : MulAut H7 := (MulAut.conj (SemidirectProduct.inr k0))⁻¹ * ψ
  have hψ4_R : ∀ k : K7, (ψ4 (SemidirectProduct.inr k)).right = k := hk0
  obtain ⟨m0_mat, hm0_mat⟩ := gW_add_id_surj (Multiplicative.toAdd (ψ4 (SemidirectProduct.inr ⟨(gW, 1), 1⟩)).left)
  let m0 : M2 := Multiplicative.ofAdd m0_mat
  let ψ5 : MulAut H7 := MulAut.conj (SemidirectProduct.inl m0) * ψ4
  have hψ5_R : ∀ k : K7, (ψ5 (SemidirectProduct.inr k)).right = k := fun k => by
    change ((SemidirectProduct.inl m0 : H7) * ψ4 (SemidirectProduct.inr k) * (SemidirectProduct.inl m0)⁻¹).right = k
    simp [hψ4_R k]
  have hcocyc : ∀ k1 k2 : K7,
      (ψ5 (SemidirectProduct.inr (k1 * k2))).left =
        (ψ5 (SemidirectProduct.inr k1)).left * act7 k1 (ψ5 (SemidirectProduct.inr k2)).left := by
    intro k1 k2
    have h1 : ψ5 (SemidirectProduct.inr k1) = ⟨(ψ5 (SemidirectProduct.inr k1)).left, k1⟩ :=
      SemidirectProduct.ext rfl (hψ5_R k1)
    have h2 : ψ5 (SemidirectProduct.inr k2) = ⟨(ψ5 (SemidirectProduct.inr k2)).left, k2⟩ :=
      SemidirectProduct.ext rfl (hψ5_R k2)
    rw [map_mul, map_mul, h1, h2]; exact SemidirectProduct.mul_left _ _
  have hψ5_w1 : (ψ5 (SemidirectProduct.inr ⟨(gW, 1), 1⟩)).left = 1 := by
    have hsub : ψ4 (SemidirectProduct.inr ⟨(gW, 1), 1⟩) =
        ⟨(ψ4 (SemidirectProduct.inr ⟨(gW, 1), 1⟩)).left, ⟨(gW, 1), 1⟩⟩ :=
      SemidirectProduct.ext rfl (hψ4_R _)
    have hl : (ψ5 (SemidirectProduct.inr ⟨(gW, 1), 1⟩)).left =
        m0 * (ψ4 (SemidirectProduct.inr ⟨(gW, 1), 1⟩)).left * act7 ⟨(gW, 1), 1⟩ m0 := by
      have hmul : ψ5 (SemidirectProduct.inr ⟨(gW, 1), 1⟩) =
          (SemidirectProduct.inl m0 : H7) * ψ4 (SemidirectProduct.inr ⟨(gW, 1), 1⟩) *
            (SemidirectProduct.inl m0)⁻¹ := by
        dsimp only [ψ5]
        rw [MulAut.mul_apply, MulAut.conj_apply]
      rw [hmul, hsub]
      exact h7_conj_inl_mul_left m0 _ ⟨(gW, 1), 1⟩
    rw [hl]
    have hact7 : Multiplicative.toAdd (act7 ⟨(gW, (1 : GL2)), (1 : C2)⟩ m0) = gW_mat * m0_mat := by
      change gW_mat * (if (1 : C2) = 1 then m0_mat else sigmaM2_mat m0_mat) * (1 : GL2)⁻¹.1 = gW_mat * m0_mat
      rw [if_pos rfl, inv_one, Units.val_one, Matrix.mul_one]
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_mul, hact7, ← hm0_mat]
    change (m0_mat + (gW_mat * m0_mat + m0_mat)) + gW_mat * m0_mat = 0
    ext i j
    simp only [Matrix.add_apply, Matrix.zero_apply]
    have hadd_self : ∀ x : ZMod 2, x + x = 0 := by decide
    calc m0_mat i j + ((gW_mat * m0_mat) i j + m0_mat i j) + (gW_mat * m0_mat) i j
        = (m0_mat i j + m0_mat i j) + ((gW_mat * m0_mat) i j + (gW_mat * m0_mat) i j) := by ring
      _ = 0 := by rw [hadd_self, hadd_self, add_zero]
  have hψ5_j1 : (ψ5 (SemidirectProduct.inr ⟨(gJ, 1), 1⟩)).left = 1 := by
    let kW : K7 := ⟨(gW, 1), 1⟩
    let kJ : K7 := ⟨(gJ, 1), 1⟩
    have hJW : kW * kJ * kW = kJ := by
      dsimp only [kW, kJ]
      rw [k7_mul_one_right, k7_mul_one_right]
      refine SemidirectProduct.ext ?_ rfl
      apply Prod.ext
      · change gW * gJ * gW = gJ; exact gl2_w_j_w
      · change (1 : GL2) * 1 * 1 = 1; rw [mul_one, mul_one]
    have hkw : (ψ5 (SemidirectProduct.inr kW)).left = 1 := hψ5_w1
    have h := congrArg (fun k => (ψ5 (SemidirectProduct.inr k)).left) hJW
    rw [hcocyc (kW * kJ) kW, hcocyc kW kJ, hkw, one_mul, map_one, mul_one] at h
    dsimp only [kW, kJ] at h
    exact hw1_fix _ h
  have hψ5_L1 : ∀ L : GL2, (ψ5 (SemidirectProduct.inr ⟨(L, 1), 1⟩)).left = 1 := by
    intro L
    have hL : L ∈ Subgroup.closure ({gW, gJ} : Set GL2) := closure_GL2_WJ ▸ Subgroup.mem_top L
    induction hL using Subgroup.closure_induction with
    | mem y hy => rcases hy with rfl | rfl; exact hψ5_w1; exact hψ5_j1
    | one =>
      change (ψ5 (SemidirectProduct.inr 1)).left = 1; rw [map_one, map_one]; rfl
    | mul a b _ _ ha hb =>
      have hm : (⟨(a * b, (1 : GL2)), (1 : C2)⟩ : K7) = ⟨(a, 1), 1⟩ * ⟨(b, 1), 1⟩ := by
        rw [k7_mul_one_right]; apply SemidirectProduct.ext <;> [apply Prod.ext <;> simp; rfl]
      rw [hm, hcocyc, ha, hb, map_one, mul_one]
    | inv a _ ha =>
      have h1 : (⟨(a, (1 : GL2)), (1 : C2)⟩ : K7) * ⟨(a⁻¹, 1), 1⟩ = 1 := by
        rw [k7_mul_one_right]; apply SemidirectProduct.ext <;> [apply Prod.ext <;> simp; rfl]
      have h2 := congrArg (fun k => (ψ5 (SemidirectProduct.inr k)).left) h1
      rw [hcocyc, ha, one_mul, map_one, map_one] at h2
      exact (act7 ⟨(a, 1), 1⟩).injective (by rw [map_one]; exact h2)
  have hψ5_1R : ∀ R : GL2, (ψ5 (SemidirectProduct.inr ⟨(1, R), 1⟩)).left = 1 := by
    intro R
    have hcomm : (⟨(gW, (1 : GL2)), (1 : C2)⟩ : K7) * ⟨(1, R), 1⟩ = ⟨(1, R), 1⟩ * ⟨(gW, 1), 1⟩ :=
      (k7_comm_of_comm (gW, 1) (1, R) (by rw [Commute, SemiconjBy]; apply Prod.ext <;> simp)).eq
    have h := congrArg (fun k => (ψ5 (SemidirectProduct.inr k)).left) hcomm
    rw [hcocyc, hcocyc, hψ5_w1, one_mul, map_one, mul_one] at h
    exact hw1_fix _ h
  have hψ5_τ : (ψ5 (SemidirectProduct.inr τ)).left = 1 := by
    have hcomm : τ * ⟨(gW, 1), 1⟩ = ⟨(1, gW), 1⟩ * τ := by
      apply SemidirectProduct.ext
      · change (1 : GL2 × GL2) * swapGL2 (Multiplicative.ofAdd 1) (gW, 1) =
            (1, gW) * swapGL2 1 1
        rw [swapGL2_ofAdd1, swapGL2_one, one_mul, mul_one]
      · change Multiplicative.ofAdd 1 * 1 = 1 * Multiplicative.ofAdd 1; simp
    have h := congrArg (fun k => (ψ5 (SemidirectProduct.inr k)).left) hcomm
    rw [hcocyc, hcocyc, hψ5_w1, hψ5_1R gW, map_one, mul_one, one_mul, act7_right1] at h
    have hact := congrArg Multiplicative.toAdd h.symm
    change (1 : GL2).1 * Multiplicative.toAdd (ψ5 (SemidirectProduct.inr τ)).left * gW⁻¹.1 =
      Multiplicative.toAdd (ψ5 (SemidirectProduct.inr τ)).left at hact
    rw [Units.val_one, Matrix.one_mul] at hact
    have hmul : Multiplicative.toAdd (ψ5 (SemidirectProduct.inr τ)).left * gW_mat =
        Multiplicative.toAdd (ψ5 (SemidirectProduct.inr τ)).left := by
      have h' := congrArg (· * gW.1) hact
      rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one] at h'
      exact h'.symm
    exact Multiplicative.toAdd.injective (m2_mul_gW_fix_zero _ hmul)
  have hψ5_K : ∀ k : K7, ψ5 (SemidirectProduct.inr k) = SemidirectProduct.inr k := by
    intro k
    apply SemidirectProduct.ext _ (hψ5_R k)
    change (ψ5 (SemidirectProduct.inr k)).left = 1
    have hk := closure_K7_gens k
    induction hk using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact hψ5_w1
      · exact hψ5_j1
      · exact hψ5_1R gW
      · exact hψ5_1R gJ
      · exact hψ5_τ
    | one => change (ψ5 (SemidirectProduct.inr 1)).left = 1; rw [map_one, map_one]; rfl
    | mul a b _ _ ha hb => rw [hcocyc, ha, hb, map_one, mul_one]
    | inv a _ ha =>
      have h1 : a * a⁻¹ = 1 := mul_inv_cancel a
      have h2 := congrArg (fun x => (ψ5 (SemidirectProduct.inr x)).left) h1
      rw [hcocyc, ha, one_mul, map_one, map_one] at h2
      exact (act7 a).injective (by rw [map_one]; exact h2)
  have hα5_comm : ∀ (k : K7) (m : M2), α_of ψ5 (act7 k m) = act7 k (α_of ψ5 m) := by
    intro k m
    have h := hact_equiv ψ5 k m
    rwa [show β_of ψ5 k = k from congrArg SemidirectProduct.right (hψ5_K k)] at h
  obtain ⟨R0, hR0⟩ := m2_equiv_of_act5_comm (α_of ψ5) (fun L m => by
    have h := hα5_comm ⟨(L, 1), 1⟩ m
    have ha : ∀ x : M2, act7 ⟨(L, (1 : GL2)), (1 : C2)⟩ x = act5 L x := fun x => by
      rw [act7_right1]
      apply Multiplicative.toAdd.injective
      change L.1 * Multiplicative.toAdd x * (1 : GL2)⁻¹.1 = L.1 * Multiplicative.toAdd x
      rw [inv_one, Units.val_one, Matrix.mul_one]
    rwa [ha, ha] at h)
  have hR0_one : R0 = 1 := by
    rw [← Subgroup.mem_bot, ← center_GL2, Subgroup.mem_center_iff]
    intro R
    have hc := (hα5_comm ⟨(1, R), 1⟩ (Multiplicative.ofAdd 1)).symm
    rw [act7_right1, hR0, hR0] at hc
    have h := congrArg Multiplicative.toAdd hc
    change (1 : GL2).1 * ((1 : GL2).1 * 1 * R0⁻¹.1) * R⁻¹.1 =
      (1 : GL2).1 * ((1 : GL2).1 * 1 * R⁻¹.1) * R0⁻¹.1 at h
    simp only [Units.val_one, Matrix.one_mul] at h
    have h1 : (R * R0)⁻¹ = (R0 * R)⁻¹ := by rw [mul_inv_rev, mul_inv_rev]; exact Units.ext h
    exact inv_inj.mp h1
  have hψ5_eq1 : ψ5 = 1 := by
    apply MulEquiv.ext; rintro ⟨m, k⟩
    have hm : (⟨m, k⟩ : H7) = SemidirectProduct.inl m * SemidirectProduct.inr k := by
      apply SemidirectProduct.ext <;> simp
    rw [hm, map_mul, hψ5_K k]
    have hinl : ψ5 (SemidirectProduct.inl m) = SemidirectProduct.inl m := by
      rw [aut_semidirect_M2_apply ψ5 hpresM2 m, hR0 m, hR0_one]
      have h11 : ((1 : GL2), (1 : GL2)) = 1 := rfl
      rw [h11, map_one, MulAut.one_apply]
    rw [hinl, MulAut.one_apply, ← hm]
  refine ⟨SemidirectProduct.inr k0 * (SemidirectProduct.inl m0)⁻¹, ?_⟩
  rw [map_mul, map_inv]
  have hstep : ψ5 = 1 := hψ5_eq1
  dsimp only [ψ5, ψ4] at hstep
  have hres := eq_inv_of_mul_eq_one_right hstep
  calc (MulAut.conj (SemidirectProduct.inr k0) : MulAut H7) *
          (MulAut.conj (SemidirectProduct.inl m0 : H7))⁻¹
      = ψ := by rw [← hres]; group

noncomputable def mulAut_H7_equiv_H7 : MulAut H7 ≃* H7 :=
  (MulEquiv.ofBijective MulAut.conj ⟨mulAut_H7_inj, mulAut_H7_surj⟩).symm

-- Automorphisms of A2 -> A3, steps 5->6, 6->7, 7->8, and cardinalities
noncomputable def mulAut_A2_equiv_A3 : MulAut A2 ≃* A3 := by
  have hpres2 : ∀ (φ : MulAut A2) (v : C2Pow 2), (φ (v, 1)).2 = 1 := by
    intro φ v
    have hsq : (φ (v, 1)) ^ 2 = 1 := by
      rw [← map_pow]; convert map_one φ
      apply Prod.ext; exact c2Pow_sq_eq_one v; simp
    have h2 : (φ (v, 1)).2 ^ 2 = 1 := congrArg Prod.snd hsq
    change Multiplicative.toAdd ((φ (v, 1)).2 ^ 2) = 0 at h2
    have h2' : (2 : ZMod 3) * Multiplicative.toAdd (φ (v, 1)).2 = 0 := by
      rw [sq] at h2; change Multiplicative.toAdd (φ (v, 1)).2 + Multiplicative.toAdd (φ (v, 1)).2 = 0 at h2
      rw [two_mul]; exact h2
    have h3 : Multiplicative.toAdd (φ (v, 1)).2 = 0 := by
      have hc : (2 : ZMod 3) ≠ 0 := by decide
      exact mul_left_cancel₀ hc (h2'.trans (mul_zero _).symm)
    exact Multiplicative.toAdd.injective h3
  have hpres3 : ∀ (φ : MulAut A2) (z : Multiplicative (ZMod 3)), (φ (1, z)).1 = 1 := by
    intro φ z
    have h3 : (φ (1, z)) ^ 3 = 1 := by
      rw [← map_pow]; convert map_one φ; apply Prod.ext
      · simp
      · apply Multiplicative.toAdd.injective
        change (3 : ℕ) • Multiplicative.toAdd z = 0
        have h3z : ((3 : ℕ) : ZMod 3) = 0 := by decide
        rw [nsmul_eq_mul, h3z, zero_mul]
    have h13 : (φ (1, z)).1 ^ 3 = 1 := congrArg Prod.fst h3
    have h12 : (φ (1, z)).1 ^ 2 = 1 := c2Pow_sq_eq_one _
    calc (φ (1, z)).1 = (φ (1, z)).1 ^ 3 * ((φ (1, z)).1 ^ 2)⁻¹ := by group
      _ = 1 := by rw [h13, h12, inv_one, mul_one]
  let e1 : MulAut A2 ≃* MulAut (C2Pow 2) × MulAut (Multiplicative (ZMod 3)) :=
    { toFun := fun φ =>
        ( { toFun := fun v => (φ (v, 1)).1
            invFun := fun v => (φ.symm (v, 1)).1
            left_inv := fun v => by
              dsimp only
              have h1 : (φ (v, 1)) = ((φ (v, 1)).1, 1) := Prod.ext rfl (hpres2 φ v)
              have h2 := congrArg Prod.fst (φ.symm_apply_apply (v, 1))
              rwa [h1] at h2
            right_inv := fun v => by
              dsimp only
              have h1 : (φ.symm (v, 1)) = ((φ.symm (v, 1)).1, 1) := Prod.ext rfl (hpres2 φ.symm v)
              have h2 := congrArg Prod.fst (φ.apply_symm_apply (v, 1))
              rwa [h1] at h2
            map_mul' := fun x y => by
              have hm : (x * y, (1 : Multiplicative (ZMod 3))) = (x, 1) * (y, 1) := Prod.ext rfl (mul_one 1).symm
              rw [hm, map_mul]; rfl },
          { toFun := fun z => (φ (1, z)).2
            invFun := fun z => (φ.symm (1, z)).2
            left_inv := fun z => by
              dsimp only
              have h1 : (φ (1, z)) = (1, (φ (1, z)).2) := Prod.ext (hpres3 φ z) rfl
              have h2 := congrArg Prod.snd (φ.symm_apply_apply (1, z))
              rwa [h1] at h2
            right_inv := fun z => by
              dsimp only
              have h1 : (φ.symm (1, z)) = (1, (φ.symm (1, z)).2) := Prod.ext (hpres3 φ.symm z) rfl
              have h2 := congrArg Prod.snd (φ.apply_symm_apply (1, z))
              rwa [h1] at h2
            map_mul' := fun x y => by
              have hm : ((1 : C2Pow 2), x * y) = (1, x) * (1, y) := Prod.ext (mul_one 1).symm rfl
              rw [hm, map_mul]; rfl } )
      invFun := fun ⟨α, β⟩ =>
        { toFun := fun ⟨v, z⟩ => (α v, β z)
          invFun := fun ⟨v, z⟩ => (α.symm v, β.symm z)
          left_inv := fun ⟨v, z⟩ => Prod.ext (α.symm_apply_apply v) (β.symm_apply_apply z)
          right_inv := fun ⟨v, z⟩ => Prod.ext (α.apply_symm_apply v) (β.apply_symm_apply z)
          map_mul' := fun ⟨v1, z1⟩ ⟨v2, z2⟩ => Prod.ext (map_mul α v1 v2) (map_mul β z1 z2) }
      left_inv := fun φ => by
        apply MulEquiv.ext; rintro ⟨v, z⟩
        have hm : (v, z) = (v, 1) * (1, z) := Prod.ext (mul_one v).symm (one_mul z).symm
        have hp2 : φ (v, 1) = ((φ (v, 1)).1, 1) := Prod.ext rfl (hpres2 φ v)
        have hp3 : φ (1, z) = (1, (φ (1, z)).2) := Prod.ext (hpres3 φ z) rfl
        conv_rhs => rw [hm, map_mul, hp2, hp3]
        apply Prod.ext <;> [change (φ (v, 1)).1 = (φ (v, 1)).1 * 1; change (φ (1, z)).2 = 1 * (φ (1, z)).2] <;> simp
      right_inv := fun ⟨α, β⟩ => by apply Prod.ext <;> apply MulEquiv.ext <;> intro x <;> rfl
      map_mul' := fun φ1 φ2 => by
        apply Prod.ext <;> apply MulEquiv.ext <;> intro x
        · have hp : φ2 (x, 1) = ((φ2 (x, 1)).1, 1) := Prod.ext rfl (hpres2 φ2 x)
          change (φ1 (φ2 (x, 1))).1 = (φ1 ((φ2 (x, 1)).1, 1)).1
          rw [hp]
        · have hp : φ2 (1, x) = (1, (φ2 (1, x)).2) := Prod.ext (hpres3 φ2 x) rfl
          change (φ1 (φ2 (1, x))).2 = (φ1 (1, (φ2 (1, x)).2)).2
          rw [hp] }
  let z3inv : MulAut (Multiplicative (ZMod 3)) :=
    { toFun := fun z => z⁻¹
      invFun := fun z => z⁻¹
      left_inv := inv_inv
      right_inv := inv_inv
      map_mul' := fun a b => by rw [mul_inv_rev, mul_comm] }
  have hz3_cases : ∀ β : MulAut (Multiplicative (ZMod 3)), β = 1 ∨ β = z3inv := by
    intro β
    have hne : β (Multiplicative.ofAdd 1) ≠ 1 := fun h => by
      have h0 : Multiplicative.ofAdd (1 : ZMod 3) = 1 := β.injective (h.trans (map_one β).symm)
      have h0' := congrArg Multiplicative.toAdd h0
      revert h0'; decide
    have hz3 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
    have hm : ∀ (φ : MulAut (Multiplicative (ZMod 3))),
        (∀ x, φ x = Multiplicative.ofAdd (Multiplicative.toAdd (φ (Multiplicative.ofAdd 1)) * Multiplicative.toAdd x)) := by
      intro φ x
      rcases hz3 (Multiplicative.toAdd x) with hx | hx | hx
      · have hx0 : x = 1 := Multiplicative.toAdd.injective hx
        rw [hx0, map_one]; apply Multiplicative.toAdd.injective
        change (0 : ZMod 3) = Multiplicative.toAdd (φ (Multiplicative.ofAdd 1)) * Multiplicative.toAdd (1 : Multiplicative (ZMod 3))
        have h0' : Multiplicative.toAdd (1 : Multiplicative (ZMod 3)) = 0 := rfl
        rw [h0', mul_zero]
      · have hx1 : x = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective hx
        rw [hx1]; apply Multiplicative.toAdd.injective
        change Multiplicative.toAdd (φ (Multiplicative.ofAdd 1)) =
          Multiplicative.toAdd (φ (Multiplicative.ofAdd 1)) * Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 3))
        have h1' : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 3)) = 1 := rfl
        rw [h1', mul_one]
      · have hx2 : x = Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective (by
          change Multiplicative.toAdd x = 1 + 1; rw [hx]; decide)
        rw [hx2, map_mul]; apply Multiplicative.toAdd.injective
        rw [← hx2, hx, toAdd_mul, ← mul_two]; rfl
    rcases hz3 (Multiplicative.toAdd (β (Multiplicative.ofAdd 1))) with h | h | h
    · exfalso; exact hne (Multiplicative.toAdd.injective h)
    · left; apply MulEquiv.ext; intro x; rw [hm β x, h, one_mul]; rfl
    · right; apply MulEquiv.ext; intro x; rw [hm β x, h]
      apply Multiplicative.toAdd.injective
      change 2 * Multiplicative.toAdd x = - Multiplicative.toAdd x
      have hc : ∀ a : ZMod 3, (2 : ZMod 3) * a = -a := by decide
      exact hc _
  let eZ3 : MulAut (Multiplicative (ZMod 3)) ≃* C2 :=
    { toFun := fun β => if β (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 then 1 else Multiplicative.ofAdd 1
      invFun := fun t => if t = 1 then 1 else z3inv
      left_inv := fun β => by
        change (if (if β (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 then (1 : C2) else Multiplicative.ofAdd 1) = 1 then (1 : MulAut (Multiplicative (ZMod 3))) else z3inv) = β
        rcases hz3_cases β with rfl | rfl
        · rw [MulAut.one_apply, if_pos rfl, if_pos rfl]
        · have hne : z3inv (Multiplicative.ofAdd 1) ≠ Multiplicative.ofAdd 1 := by
            intro h; have h0 := congrArg Multiplicative.toAdd h; revert h0; decide
          rw [if_neg hne, if_neg (by decide)]
      right_inv := fun t => by
        change (if (if t = (1 : C2) then (1 : MulAut (Multiplicative (ZMod 3))) else z3inv) (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 then (1 : C2) else Multiplicative.ofAdd 1) = t
        rcases zmod2_cases (Multiplicative.toAdd t) with ht | ht
        · have ht1 : t = 1 := Multiplicative.toAdd.injective ht
          rw [ht1, if_pos rfl, MulAut.one_apply, if_pos rfl]
        · have ht1 : t = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective ht
          have hne : t ≠ 1 := by rw [ht1]; decide
          rw [if_neg hne]
          have hne2 : z3inv (Multiplicative.ofAdd 1) ≠ Multiplicative.ofAdd 1 := by
            intro h; have h0 := congrArg Multiplicative.toAdd h; revert h0; decide
          rw [if_neg hne2, ht1]
      map_mul' := fun β1 β2 => by
        have hne : z3inv (Multiplicative.ofAdd 1) ≠ Multiplicative.ofAdd 1 := by
          intro h; have h0 := congrArg Multiplicative.toAdd h; revert h0; decide
        change (if (β1 * β2) (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 then (1 : C2) else Multiplicative.ofAdd 1) =
          (if β1 (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 then (1 : C2) else Multiplicative.ofAdd 1) *
          (if β2 (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 then (1 : C2) else Multiplicative.ofAdd 1)
        rcases hz3_cases β1 with rfl | rfl <;> rcases hz3_cases β2 with rfl | rfl
        · rw [mul_one, MulAut.one_apply, if_pos rfl, mul_one]
        · rw [one_mul, MulAut.one_apply, if_pos rfl, if_neg hne, one_mul]
        · rw [mul_one, MulAut.one_apply, if_pos rfl, if_neg hne, mul_one]
        · have hsq : z3inv * z3inv = 1 := by
            apply MulEquiv.ext; intro x; exact inv_inv x
          rw [hsq, MulAut.one_apply, if_pos rfl, if_neg hne]
          decide }
  exact e1.trans (MulEquiv.prodCongr gl2EquivMulAutC2Pow2.symm eZ3)

noncomputable def centerTwoSemidirect_of_bot {G : Type*} [Group G] (h : centerTwo G = ⊥) :
    (centerTwo G ⋊[centerTwoAct G] MulAut G) ≃* MulAut G where
  toFun x := x.right
  invFun φ := ⟨1, φ⟩
  left_inv x := by
    apply SemidirectProduct.ext
    · have hx : x.left.1 = 1 := Subgroup.mem_bot.mp (h ▸ x.left.2)
      exact (Subtype.ext hx).symm
    · rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

noncomputable def step5_6 : (centerTwo A5 ⋊[centerTwoAct A5] MulAut A5) ≃* A6 :=
  (centerTwoSemidirect_of_bot (centerTwo_prod_eq_bot (center_H_eq_bot act5 act5_faith act5_no_fix) center_GL2)).trans
    ((mulAut_H_prod_GL2 act5 act5_faith act5_no_fix gl2_conj_not_comm).trans
      (MulEquiv.prodCongr mulAut_H5_equiv_H6 (MulEquiv.refl GL2)))

noncomputable def step6_7 : (centerTwo A6 ⋊[centerTwoAct A6] MulAut A6) ≃* A7 :=
  (centerTwoSemidirect_of_bot (centerTwo_prod_eq_bot (center_H_eq_bot act6 act6_faith act6_no_fix) center_GL2)).trans
    ((mulAut_H_prod_GL2 act6 act6_faith act6_no_fix k6_conj_not_comm).trans
      (MulEquiv.prodCongr mulAut_H6_equiv_H7 (MulEquiv.refl GL2)))

noncomputable def step7_8 : (centerTwo A7 ⋊[centerTwoAct A7] MulAut A7) ≃* A7 :=
  (centerTwoSemidirect_of_bot (centerTwo_prod_eq_bot (center_H_eq_bot act7 act7_faith act7_no_fix) center_GL2)).trans
    ((mulAut_H_prod_GL2 act7 act7_faith act7_no_fix k7_conj_not_comm).trans
      (MulEquiv.prodCongr mulAut_H7_equiv_H7 (MulEquiv.refl GL2)))

noncomputable def A7_equiv_mulAut_A7 : A7 ≃* MulAut A7 :=
  ((mulAut_H_prod_GL2 act7 act7_faith act7_no_fix k7_conj_not_comm).trans
    (MulEquiv.prodCongr mulAut_H7_equiv_H7 (MulEquiv.refl GL2))).symm

lemma card_C2 : Nat.card C2 = 2 := by
  rw [Nat.card_congr (Multiplicative.toAdd : C2 ≃ ZMod 2), Nat.card_eq_fintype_card, ZMod.card]

lemma card_C2Pow (r : ℕ) : Nat.card (C2Pow r) = 2 ^ r := by
  have e : C2Pow r ≃ (Fin r → ZMod 2) := Multiplicative.toAdd
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card, Fintype.card_fin]

lemma card_M2 : Nat.card M2 = 16 := by
  have e : M2 ≃ (Fin 2 → Fin 2 → ZMod 2) := Multiplicative.toAdd.trans (Equiv.refl _)
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

lemma card_A2 : Nat.card A2 = 12 := by
  rw [Nat.card_prod, card_C2Pow 2, Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod 3) ≃ ZMod 3),
    Nat.card_eq_fintype_card, ZMod.card]
  norm_num

lemma card_A3 : Nat.card A3 = 12 := by
  rw [Nat.card_prod, card_GL2, card_C2]

lemma card_A4 : Nat.card A4 = 24 := by
  rw [Nat.card_prod, card_C2Pow 2, card_GL2]
  norm_num

lemma card_A5 : Nat.card A5 = 576 := by
  rw [Nat.card_prod, Nat.card_congr (semidirectEquivProd (act := act5)), Nat.card_prod, card_M2, card_GL2]

lemma card_A6 : Nat.card A6 = 3456 := by
  rw [Nat.card_prod, Nat.card_congr (semidirectEquivProd (act := act6)), Nat.card_prod, card_M2,
    Nat.card_prod, card_GL2]

lemma card_K7 : Nat.card K7 = 72 := by
  rw [Nat.card_congr (semidirectEquivProd (act := swapGL2)), Nat.card_prod, Nat.card_prod, card_GL2, card_C2]

lemma card_A7 : Nat.card A7 = 6912 := by
  rw [Nat.card_prod, Nat.card_congr (semidirectEquivProd (act := act7)), Nat.card_prod, card_M2, card_K7, card_GL2]

lemma coprime_A2_7 : Nat.Coprime (Nat.card A2) 7 := by rw [card_A2]; decide
lemma coprime_A3_7 : Nat.Coprime (Nat.card A3) 7 := by rw [card_A3]; decide
lemma coprime_A4_7 : Nat.Coprime (Nat.card A4) 7 := by rw [card_A4]; decide
lemma coprime_A5_7 : Nat.Coprime (Nat.card A5) 7 := by rw [card_A5]; decide
lemma coprime_A6_7 : Nat.Coprime (Nat.card A6) 7 := by rw [card_A6]; decide
lemma coprime_A7_7 : Nat.Coprime (Nat.card A7) 7 := by rw [card_A7]; decide

end Oeisa364917M5



namespace Oeisa364917Main

open CategoryTheory OMA.S_oeis_a364917

noncomputable def centerTwoSemidirectM2ToM5 (G : Type*) [Group G] :
    (Oeisa364917M2.centerTwo G ⋊[Oeisa364917M2.centerTwoAct G] MulAut G) ≃*
      (Oeisa364917M5.centerTwo G ⋊[Oeisa364917M5.centerTwoAct G] MulAut G) :=
  let eZ : Oeisa364917M2.centerTwo G ≃* Oeisa364917M5.centerTwo G :=
    { toFun := fun z => ⟨z.1, z.2⟩
      invFun := fun z => ⟨z.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  { toFun := fun ⟨z, φ⟩ => ⟨eZ z, φ⟩
    invFun := fun ⟨z, φ⟩ => ⟨eZ.symm z, φ⟩
    left_inv := fun ⟨_, _⟩ => rfl
    right_inv := fun ⟨_, _⟩ => rfl
    map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ => by
      apply SemidirectProduct.ext
      · apply Subtype.ext; rfl
      · rfl }

lemma card_mulAut_of_index_two {G : Type*} [Group G] [Finite G]
    (hC : Subgroup.center G = ⊥)
    (hI : (MulAut.conj : G →* MulAut G).range.index = 2) :
    Nat.card (MulAut G) = Nat.card G * 2 := by
  let S := (MulAut.conj : G →* MulAut G).range
  have hinj : Function.Injective (MulAut.conj : G →* MulAut G) := by
    intro x y hxy
    have h1 : x * y⁻¹ ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]; intro z
      have h0 : MulAut.conj (x * y⁻¹) = 1 := by rw [map_mul, map_inv, hxy, mul_inv_cancel]
      have hz0 := congrArg (fun f : MulAut G => f z) h0
      change (x * y⁻¹) * z * (x * y⁻¹)⁻¹ = z at hz0
      calc z * (x * y⁻¹) = ((x * y⁻¹) * z * (x * y⁻¹)⁻¹) * (x * y⁻¹) := by rw [hz0]
        _ = (x * y⁻¹) * z := by rw [mul_assoc, inv_mul_cancel, mul_one]
    rw [hC, Subgroup.mem_bot] at h1
    exact eq_of_mul_inv_eq_one h1
  have eGS : G ≃ S := Equiv.ofBijective (fun g => ⟨MulAut.conj g, ⟨g, rfl⟩⟩)
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun ⟨_, g, rfl⟩ => ⟨g, rfl⟩⟩
  have hcardS : Nat.card S = Nat.card G := (Nat.card_congr eGS).symm
  have hlag := Subgroup.card_mul_index S
  rw [hcardS, hI] at hlag
  exact hlag.symm

theorem stabilized_stage7_of_branch {n r : ℕ} {P : Type} [Group P] [Finite P]
    (e1 : tower n 1 ≃* Oeisa364917M1.C2Pow r × Oeisa364917M1.C3C7)
    (eP : Matrix.GeneralLinearGroup (Fin r) (ZMod 2) ≃* P)
    (hP_gen : Subgroup.closure {p : P | orderOf p = 7} = ⊤)
    (hP_center : Subgroup.center P = ⊥)
    (hP_idx : (MulAut.conj : P →* MulAut P).range.index = 2)
    (order : ℕ) (horder : 6912 * (Nat.card P * 2) = order) :
    Stabilized n 7 order := by
  let : Finite (Oeisa364917M5.A2) := Fintype.finite inferInstance
  let : Finite (Oeisa364917M5.A3) := Fintype.finite inferInstance
  let : Finite (Oeisa364917M5.A4) := Fintype.finite inferInstance
  let : Finite (Oeisa364917M5.A5) :=
    Finite.of_equiv _ (Equiv.prodCongr Oeisa364917M5.semidirectEquivProd (Equiv.refl _)).symm
  let : Finite (Oeisa364917M5.A6) :=
    Finite.of_equiv _ (Equiv.prodCongr Oeisa364917M5.semidirectEquivProd (Equiv.refl _)).symm
  let : Finite (Oeisa364917M5.K7) :=
    Finite.of_equiv _ Oeisa364917M5.semidirectEquivProd.symm
  let : Finite (Oeisa364917M5.A7) :=
    Finite.of_equiv _ (Equiv.prodCongr Oeisa364917M5.semidirectEquivProd (Equiv.refl _)).symm
  let e2 : tower n 2 ≃* Oeisa364917M5.A2 × P :=
    ((MulAut.congr e1).trans (Oeisa364917M1.mulAutStage1Equiv r)).trans
      (MulEquiv.prodCongr (MulEquiv.refl _) eP)
  let e3 : tower n 3 ≃* Oeisa364917M5.A3 × MulAut P :=
    (MulAut.congr e2).trans
      ((Oeisa364917M2.mulAutProdOfOrder7Top Oeisa364917M5.coprime_A2_7 hP_gen hP_center).trans
        (MulEquiv.prodCongr Oeisa364917M5.mulAut_A2_equiv_A3 (MulEquiv.refl _)))
  let stepAut : ∀ {A B : Type} [Group A] [Group B] [Finite A],
      Nat.Coprime (Nat.card A) 7 →
      ((Oeisa364917M5.centerTwo A ⋊[Oeisa364917M5.centerTwoAct A] MulAut A) ≃* B) →
      MulAut (A × MulAut P) ≃* B × MulAut P := fun {A B} _ _ _ hA hstep =>
    (Oeisa364917M2.mulAutProdIndexTwo hA hP_gen hP_center hP_idx).trans
      (MulEquiv.prodCongr ((centerTwoSemidirectM2ToM5 A).trans hstep) (MulEquiv.refl _))
  let e4 : tower n 4 ≃* Oeisa364917M5.A4 × MulAut P :=
    (MulAut.congr e3).trans (stepAut Oeisa364917M5.coprime_A3_7 Oeisa364917M5.step3_4)
  let e5 : tower n 5 ≃* Oeisa364917M5.A5 × MulAut P :=
    (MulAut.congr e4).trans (stepAut Oeisa364917M5.coprime_A4_7 Oeisa364917M5.step4_5)
  let e6 : tower n 6 ≃* Oeisa364917M5.A6 × MulAut P :=
    (MulAut.congr e5).trans (stepAut Oeisa364917M5.coprime_A5_7 Oeisa364917M5.step5_6)
  let e7 : tower n 7 ≃* Oeisa364917M5.A7 × MulAut P :=
    (MulAut.congr e6).trans (stepAut Oeisa364917M5.coprime_A6_7 Oeisa364917M5.step6_7)
  let eSelf : (Oeisa364917M5.A7 × MulAut P) ≃* MulAut (Oeisa364917M5.A7 × MulAut P) :=
    (stepAut Oeisa364917M5.coprime_A7_7 Oeisa364917M5.step7_8).symm
  have hcard : Nat.card (Oeisa364917M5.A7 × MulAut P) = order := by
    rw [Nat.card_prod, Oeisa364917M5.card_A7, card_mulAut_of_index_two hP_center hP_idx, horder]
  exact Oeisa364917M1.stabilized_of_equiv e7 hcard ⟨eSelf⟩

theorem main_solution :
    (∀ n ∈ ({344, 392, 516, 588} : Finset ℕ), Stabilized n 7 2322432) ∧
    (∀ n ∈ ({1033, 2066} : Finset ℕ), Stabilized n 8 278691840) ∧
    (∀ n ∈ ({1032, 1176} : Finset ℕ), Stabilized n 7 278691840) := by
  have h1032 : Stabilized 1032 7 278691840 :=
    stabilized_stage7_of_branch Oeisa364917M1.tower1Equiv_1032 (MulEquiv.refl _)
      Oeisa364917M4.closure_ord7_GL4 Oeisa364917M4.center_GL4 Oeisa364917M4.mulAut_GL4_index_two
      278691840 (by rw [Oeisa364917M4.card_GL4])
  have h1176 : Stabilized 1176 7 278691840 :=
    stabilized_stage7_of_branch Oeisa364917M1.tower1Equiv_1176 (MulEquiv.refl _)
      Oeisa364917M4.closure_ord7_GL4 Oeisa364917M4.center_GL4 Oeisa364917M4.mulAut_GL4_index_two
      278691840 (by rw [Oeisa364917M4.card_GL4])
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact stabilized_stage7_of_branch Oeisa364917M1.tower1Equiv_344 (MulEquiv.refl _)
        Oeisa364917M3.closure_ord7_GL3 Oeisa364917M3.center_GL3 Oeisa364917M3.mulAut_GL3_index_two
        2322432 (by rw [Oeisa364917M3.card_GL3])
    · exact stabilized_stage7_of_branch Oeisa364917M1.tower1Equiv_392 (MulEquiv.refl _)
        Oeisa364917M3.closure_ord7_GL3 Oeisa364917M3.center_GL3 Oeisa364917M3.mulAut_GL3_index_two
        2322432 (by rw [Oeisa364917M3.card_GL3])
    · exact stabilized_stage7_of_branch Oeisa364917M1.tower1Equiv_516 (MulEquiv.refl _)
        Oeisa364917M3.closure_ord7_GL3 Oeisa364917M3.center_GL3 Oeisa364917M3.mulAut_GL3_index_two
        2322432 (by rw [Oeisa364917M3.card_GL3])
    · exact stabilized_stage7_of_branch Oeisa364917M1.tower1Equiv_588 (MulEquiv.refl _)
        Oeisa364917M3.closure_ord7_GL3 Oeisa364917M3.center_GL3 Oeisa364917M3.mulAut_GL3_index_two
        2322432 (by rw [Oeisa364917M3.card_GL3])
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl
    · exact Oeisa364917M1.stabilized_of_tower_equiv
        (Oeisa364917M1.tower_congr Oeisa364917M1.tower1Equiv_1033 7) h1032
    · exact Oeisa364917M1.stabilized_of_tower_equiv
        (Oeisa364917M1.tower_congr Oeisa364917M1.tower1Equiv_2066 7) h1032
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl
    · exact h1032
    · exact h1176

end Oeisa364917Main

theorem OMA.solution : type_of% @OMA.S_oeis_a364917.main :=
  Oeisa364917Main.main_solution