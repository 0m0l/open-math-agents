import OMAStatements.S_mo_164203
import Mathlib

open OMA.S_mo_164203

section TreeWreath

private theorem eq_of_apply {f g : TreeAut} (h : ∀ x : ℕ → Bool, f.1 x = g.1 x) : f = g :=
  Subtype.ext (Equiv.ext h)

private theorem consBit_tailBit (x : ℕ → Bool) : consBit (x 0) (tailBit x) = x := by
  funext n; cases n <;> rfl

private theorem tailBit_consBit (b : Bool) (x : ℕ → Bool) : tailBit (consBit b x) = x := rfl

private theorem liftPair_apply_cons (f g : TreeAut) (b : Bool) (x : ℕ → Bool) :
    (liftPair (f, g)).1 (consBit b x) = consBit b (if b then g.1 x else f.1 x) := rfl

private theorem genA_apply_cons (b : Bool) (x : ℕ → Bool) :
    genA.1 (consBit b x) = consBit (!b) x := by
  funext n; cases n <;> rfl

private theorem genB_eq : genB = liftPair (genA, genC) := by
  apply eq_of_apply; intro x; funext n; cases n with
  | zero => rfl
  | succ m =>
    cases hx : x 0 <;>
      simp [genB, genA, genC, mkGenBCD, rawBCD, liftPair, pairPerm, consBit, hx]

private theorem genC_eq : genC = liftPair (genA, genD) := by
  apply eq_of_apply; intro x; funext n; cases n with
  | zero => rfl
  | succ m =>
    cases hx : x 0 <;>
      simp [genC, genA, genD, mkGenBCD, rawBCD, liftPair, pairPerm, consBit, hx]

private theorem genD_eq : genD = liftPair (1, genB) := by
  apply eq_of_apply; intro x; funext n; cases n with
  | zero => rfl
  | succ m =>
    cases hx : x 0 <;>
      simp [genD, genB, mkGenBCD, rawBCD, liftPair, pairPerm, consBit, tailBit, hx]

private theorem genA_sq : genA * genA = 1 := by
  apply eq_of_apply; intro x
  rw [← consBit_tailBit x]
  change genA.1 (genA.1 (consBit (x 0) (tailBit x))) = consBit (x 0) (tailBit x)
  rw [genA_apply_cons, genA_apply_cons, Bool.not_not]

private theorem genA_inv : genA⁻¹ = genA := inv_eq_of_mul_eq_one_right genA_sq
private theorem genB_sq : genB * genB = 1 := eq_of_apply fun x => genB.1.left_inv x
private theorem genC_sq : genC * genC = 1 := eq_of_apply fun x => genC.1.left_inv x
private theorem genD_sq : genD * genD = 1 := eq_of_apply fun x => genD.1.left_inv x
private theorem genB_inv : genB⁻¹ = genB := inv_eq_of_mul_eq_one_right genB_sq
private theorem genC_inv : genC⁻¹ = genC := inv_eq_of_mul_eq_one_right genC_sq
private theorem genD_inv : genD⁻¹ = genD := inv_eq_of_mul_eq_one_right genD_sq

private theorem liftPair_mul (f₁ g₁ f₂ g₂ : TreeAut) :
    liftPair (f₁, g₁) * liftPair (f₂, g₂) = liftPair (f₁ * f₂, g₁ * g₂) :=
  (liftPair.map_mul (f₁, g₁) (f₂, g₂)).symm

private theorem liftPair_one : liftPair (1, 1) = 1 := liftPair.map_one

private theorem liftPair_inv (f g : TreeAut) :
    (liftPair (f, g))⁻¹ = liftPair (f⁻¹, g⁻¹) :=
  (liftPair.map_inv (f, g)).symm

private theorem liftPair_injective : Function.Injective liftPair := by
  intro ⟨f₁, g₁⟩ ⟨f₂, g₂⟩ h
  apply Prod.ext
  · apply eq_of_apply; intro x
    have := congrArg (fun k : TreeAut => tailBit (k.1 (consBit false x))) h
    simpa [liftPair_apply_cons, tailBit_consBit] using this
  · apply eq_of_apply; intro x
    have := congrArg (fun k : TreeAut => tailBit (k.1 (consBit true x))) h
    simpa [liftPair_apply_cons, tailBit_consBit] using this

private theorem genA_mul_liftPair (f g : TreeAut) :
    genA * liftPair (f, g) = liftPair (g, f) * genA := by
  apply eq_of_apply; intro x
  rw [← consBit_tailBit x]
  change genA.1 ((liftPair (f, g)).1 (consBit (x 0) (tailBit x))) =
    (liftPair (g, f)).1 (genA.1 (consBit (x 0) (tailBit x)))
  cases x 0 <;> simp [liftPair_apply_cons, genA_apply_cons]

private theorem genA_conj_liftPair (f g : TreeAut) :
    genA * liftPair (f, g) * genA = liftPair (g, f) := by
  rw [genA_mul_liftPair, mul_assoc, genA_sq, mul_one]

private theorem bcd_rels :
    genB * genC = genD ∧ genC * genD = genB ∧ genD * genB = genC ∧
    genC * genB = genD ∧ genD * genC = genB ∧ genB * genD = genC := by
  have hcoord : ∀ (n : ℕ) (x : ℕ → Bool),
      (genB * genC).1 x n = genD.1 x n ∧
      (genC * genD).1 x n = genB.1 x n ∧
      (genD * genB).1 x n = genC.1 x n := by
    intro n
    induction n with
    | zero => intro x; exact ⟨rfl, rfl, rfl⟩
    | succ m ih =>
      intro x
      refine ⟨?_, ?_, ?_⟩
      · rw [genB_eq, genC_eq, genD_eq, liftPair_mul, genA_sq, ← consBit_tailBit x]
        cases x 0
        · simp [liftPair_apply_cons, consBit]
        · simpa [liftPair_apply_cons, consBit, genC_eq, genD_eq] using (ih (tailBit x)).2.1
      · rw [genC_eq, genD_eq, genB_eq, liftPair_mul, mul_one, ← consBit_tailBit x]
        cases x 0
        · simp [liftPair_apply_cons, consBit]
        · simpa [liftPair_apply_cons, consBit, genD_eq, genB_eq] using (ih (tailBit x)).2.2
      · rw [genD_eq, genB_eq, genC_eq, liftPair_mul, one_mul, ← consBit_tailBit x]
        cases x 0
        · simp [liftPair_apply_cons, consBit]
        · simpa [liftPair_apply_cons, consBit, genB_eq, genC_eq] using (ih (tailBit x)).1
  have hbc : genB * genC = genD := eq_of_apply fun x => funext fun n => (hcoord n x).1
  have hcd : genC * genD = genB := eq_of_apply fun x => funext fun n => (hcoord n x).2.1
  have hdb : genD * genB = genC := eq_of_apply fun x => funext fun n => (hcoord n x).2.2
  have hcb : genC * genB = genD := by
    have := congrArg Inv.inv hbc; simpa [genB_inv, genC_inv, genD_inv] using this
  have hdc : genD * genC = genB := by
    have := congrArg Inv.inv hcd; simpa [genB_inv, genC_inv, genD_inv] using this
  have hbd : genB * genD = genC := by
    have := congrArg Inv.inv hdb; simpa [genB_inv, genC_inv, genD_inv] using this
  exact ⟨hbc, hcd, hdb, hcb, hdc, hbd⟩

private theorem genT_eq : genT = liftPair (genC * genA, genA * genC) := by
  calc genT = genA * liftPair (genA, genC) * genA * liftPair (genA, genC) := by
          rw [genT, sq, genB_eq]; simp only [mul_assoc]
    _ = liftPair (genC, genA) * liftPair (genA, genC) := by rw [genA_conj_liftPair]
    _ = liftPair (genC * genA, genA * genC) := by rw [liftPair_mul]

private theorem genT_inv_word : genT⁻¹ = genB * genA * genB * genA := by
  symm; apply eq_inv_of_mul_eq_one_left
  calc (genB * genA * genB * genA) * ((genA * genB) * (genA * genB))
      = genB * genA * genB * (genA * genA) * genB * genA * genB := by simp only [mul_assoc]
    _ = genB * genA * (genB * genB) * genA * genB := by
          rw [genA_sq, mul_one]; simp only [mul_assoc]
    _ = genB * (genA * genA) * genB := by rw [genB_sq, mul_one]; simp only [mul_assoc]
    _ = 1 := by rw [genA_sq, mul_one, genB_sq]

private theorem genT_eq' : genT = liftPair (genC * genA, genA * genC) := genT_eq

private theorem genT_inv_eq : genT⁻¹ = liftPair (genA * genC, genC * genA) := by
  rw [genT_eq', liftPair_inv, mul_inv_rev, mul_inv_rev, genA_inv, genC_inv]

private theorem genU_eq : genU = liftPair (1, genT) := by
  have h1 : genA * genB * genA * genD = liftPair (genC, genA * genB) := by
    calc genA * genB * genA * genD
        = genA * liftPair (genA, genC) * genA * liftPair (1, genB) := by
            rw [genD_eq]; congr 3
            exact genB_eq
      _ = liftPair (genC, genA) * liftPair (1, genB) := by rw [genA_conj_liftPair]
      _ = liftPair (genC, genA * genB) := by rw [liftPair_mul, mul_one]
  rw [genU, sq, h1, liftPair_mul, genC_sq, ← sq, ← genT]

private theorem genV_eq : genV = liftPair (genT, 1) := by
  have h1 : genA * genU * genA = genV := by
    calc genA * genU * genA
        = (genA * genA) * (genB * genA * genD * genA) * (genB * genA * genD * genA) := by
            rw [genU, sq]; simp only [mul_assoc]
      _ = genV := by rw [genA_sq, one_mul, ← sq, ← genV]
  rw [← h1, genU_eq, genA_conj_liftPair]

private theorem genU_inv_eq : genU⁻¹ = liftPair (1, genT⁻¹) := by
  rw [genU_eq, liftPair_inv, inv_one]

private theorem genV_inv_eq : genV⁻¹ = liftPair (genT⁻¹, 1) := by
  rw [genV_eq, liftPair_inv, inv_one]

private theorem conj_idents :
    genA * genT * genA = genT⁻¹ ∧
    genA * genU * genA = genV ∧
    genA * genV * genA = genU ∧
    genB * genT * genB = genT⁻¹ ∧
    genB * genU * genB = genT⁻¹ * genU⁻¹ * genT ∧
    genB * genV * genB = genV⁻¹ ∧
    genC * genT * genC = genT⁻¹ * genU ∧
    genC * genU * genC = genT⁻¹ * genU * genT ∧
    genC * genV * genC = genV⁻¹ ∧
    genD * genT * genD = genU⁻¹ * genT ∧
    genD * genU * genD = genU⁻¹ ∧
    genD * genV * genD = genV := by
  obtain ⟨hbc, hcd, hdb, hcb, hdc, hbd⟩ := bcd_rels
  have hata : genA * genT * genA = genT⁻¹ := by
    rw [genT_inv_word, genT, sq]
    calc genA * (genA * genB * (genA * genB)) * genA
        = (genA * genA) * genB * genA * genB * genA := by simp only [mul_assoc]
      _ = genB * genA * genB * genA := by rw [genA_sq, one_mul]
  have aua : genA * genU * genA = genV := by rw [genU_eq, genV_eq, genA_conj_liftPair]
  have ava : genA * genV * genA = genU := by rw [genV_eq, genU_eq, genA_conj_liftPair]
  have btb : genB * genT * genB = genT⁻¹ := by
    rw [genT_inv_word, genT, sq]
    calc genB * (genA * genB * (genA * genB)) * genB
        = genB * genA * genB * genA * (genB * genB) := by simp only [mul_assoc]
      _ = genB * genA * genB * genA := by rw [genB_sq, mul_one]
  have dtd : genD * genT * genD = genU⁻¹ * genT := by
    calc genD * genT * genD
        = liftPair (1, genB) * liftPair (genC * genA, genA * genC) * liftPair (1, genB) := by
            rw [genT_eq']; congr 2; exact genD_eq; exact genD_eq
      _ = liftPair (1 * (genC * genA) * 1, genB * (genA * genC) * genB) := by
            rw [liftPair_mul, liftPair_mul]
      _ = liftPair (1 * (genC * genA), genT⁻¹ * (genA * genC)) := by
            congr 1; apply Prod.ext (by rw [mul_one])
            calc genB * (genA * genC) * genB
                = genB * genA * (genC * genB) := by simp only [mul_assoc]
              _ = genB * genA * genD := by rw [hcb]
              _ = genB * genA * (genB * genC) := by rw [hbc]
              _ = (genB * genA * genB * genA) * (genA * genC) := by
                    simp only [mul_assoc]; rw [← mul_assoc genA genA, genA_sq, one_mul]
              _ = genT⁻¹ * (genA * genC) := by rw [genT_inv_word]
      _ = genU⁻¹ * genT := by rw [genU_inv_eq, genT_eq', liftPair_mul]
  have ctc : genC * genT * genC = genT⁻¹ * genU := by
    calc genC * genT * genC
        = liftPair (genA, genD) * liftPair (genC * genA, genA * genC) * liftPair (genA, genD) := by
            rw [genT_eq']; congr 2; exact genC_eq; exact genC_eq
      _ = liftPair (genA * (genC * genA) * genA, genD * (genA * genC) * genD) := by
            rw [liftPair_mul, liftPair_mul]
      _ = liftPair (genA * genC * 1, genC * genA * genT) := by
            congr 1; apply Prod.ext
            · rw [mul_one]; calc genA * (genC * genA) * genA
                  = genA * genC * (genA * genA) := by simp only [mul_assoc]
                _ = genA * genC := by rw [genA_sq, mul_one]
            · calc genD * (genA * genC) * genD
                  = genD * genA * (genC * genD) := by simp only [mul_assoc]
                _ = genD * genA * genB := by rw [hcd]
                _ = (genC * genB) * genA * genB := by rw [hcb]
                _ = genC * (genA * genA) * genB * genA * genB := by rw [genA_sq, mul_one]
                _ = genC * genA * (genA * genB * genA * genB) := by simp only [mul_assoc]
                _ = genC * genA * genT := by rw [genT, sq]; simp only [mul_assoc]
      _ = genT⁻¹ * genU := by rw [genT_inv_eq, genU_eq, liftPair_mul]
  have bub : genB * genU * genB = genT⁻¹ * genU⁻¹ * genT := by
    calc genB * genU * genB
        = liftPair (genA, genC) * liftPair (1, genT) * liftPair (genA, genC) := by
            rw [genU_eq]; congr 2; exact genB_eq; exact genB_eq
      _ = liftPair (genA * 1 * genA, genC * genT * genC) := by rw [liftPair_mul, liftPair_mul]
      _ = liftPair (genA * genC * 1 * (genC * genA), genC * genA * genT⁻¹ * (genA * genC)) := by
            congr 1; apply Prod.ext
            · rw [mul_one, genA_sq, mul_one]; simp only [mul_assoc]
              rw [← mul_assoc genC genC, genC_sq, one_mul, genA_sq]
            · calc genC * genT * genC
                  = genC * (genA * genB * (genA * genB)) * genC := by rw [genT, sq]
                _ = genC * genA * (genB * genA * genB * genA) * (genA * genC) := by
                      simp only [mul_assoc]; rw [← mul_assoc genA genA, genA_sq, one_mul]
                _ = genC * genA * genT⁻¹ * (genA * genC) := by rw [genT_inv_word]
      _ = genT⁻¹ * genU⁻¹ * genT := by
            symm
            calc genT⁻¹ * genU⁻¹ * genT
                = liftPair (genA * genC, genC * genA) * liftPair (1, genT⁻¹) *
                    liftPair (genC * genA, genA * genC) := by
                    congr 1
                    · congr 1
                      · exact genT_inv_eq
                      · exact genU_inv_eq
                    · exact genT_eq'
              _ = liftPair (genA * genC * 1 * (genC * genA),
                    genC * genA * genT⁻¹ * (genA * genC)) := by
                    rw [liftPair_mul, liftPair_mul]
  have bvb : genB * genV * genB = genV⁻¹ := by
    calc genB * genV * genB
        = liftPair (genA, genC) * liftPair (genT, 1) * liftPair (genA, genC) := by
            rw [genV_eq]; congr 2; exact genB_eq; exact genB_eq
      _ = liftPair (genA * genT * genA, genC * 1 * genC) := by rw [liftPair_mul, liftPair_mul]
      _ = liftPair (genT⁻¹, 1) := by rw [hata, mul_one, genC_sq]
      _ = genV⁻¹ := genV_inv_eq.symm
  have cuc : genC * genU * genC = genT⁻¹ * genU * genT := by
    calc genC * genU * genC
        = liftPair (genA, genD) * liftPair (1, genT) * liftPair (genA, genD) := by
            rw [genU_eq]; congr 2; exact genC_eq; exact genC_eq
      _ = liftPair (genA * 1 * genA, genD * genT * genD) := by rw [liftPair_mul, liftPair_mul]
      _ = liftPair (genA * genC * 1 * (genC * genA), genC * genA * genT * (genA * genC)) := by
            congr 1; apply Prod.ext
            · rw [mul_one, genA_sq, mul_one]; simp only [mul_assoc]
              rw [← mul_assoc genC genC, genC_sq, one_mul, genA_sq]
            · calc genD * genT * genD
                  = genU⁻¹ * genT := dtd
                _ = genC * genT⁻¹ * genC := by
                      have hinv := congrArg Inv.inv ctc
                      simp only [mul_inv_rev, genC_inv, inv_inv] at hinv; exact hinv.symm
                _ = genC * (genA * genT * genA) * genC := by rw [hata]
                _ = genC * genA * genT * (genA * genC) := by simp only [mul_assoc]
      _ = genT⁻¹ * genU * genT := by
            rw [genT_inv_eq, genU_eq, genT_eq', liftPair_mul, liftPair_mul]
  have cvc : genC * genV * genC = genV⁻¹ := by
    calc genC * genV * genC
        = liftPair (genA, genD) * liftPair (genT, 1) * liftPair (genA, genD) := by
            rw [genV_eq]; congr 2; exact genC_eq; exact genC_eq
      _ = liftPair (genA * genT * genA, genD * 1 * genD) := by rw [liftPair_mul, liftPair_mul]
      _ = liftPair (genT⁻¹, 1) := by rw [hata, mul_one, genD_sq]
      _ = genV⁻¹ := genV_inv_eq.symm
  have dud : genD * genU * genD = genU⁻¹ := by
    calc genD * genU * genD
        = liftPair (1, genB) * liftPair (1, genT) * liftPair (1, genB) := by
            rw [genU_eq]; congr 2; exact genD_eq; exact genD_eq
      _ = liftPair (1 * 1 * 1, genB * genT * genB) := by rw [liftPair_mul, liftPair_mul]
      _ = liftPair (1, genT⁻¹) := by rw [mul_one, mul_one, btb]
      _ = genU⁻¹ := genU_inv_eq.symm
  have dvd : genD * genV * genD = genV := by
    calc genD * genV * genD
        = liftPair (1, genB) * liftPair (genT, 1) * liftPair (1, genB) := by
            rw [genV_eq]; congr 2; exact genD_eq; exact genD_eq
      _ = liftPair (1 * genT * 1, genB * 1 * genB) := by rw [liftPair_mul, liftPair_mul]
      _ = liftPair (genT, 1) := by rw [one_mul, mul_one, mul_one, genB_sq]
      _ = genV := genV_eq.symm
  exact ⟨hata, aua, ava, btb, bub, bvb, ctc, cuc, cvc, dtd, dud, dvd⟩

private theorem K_le_G : K ≤ G := by
  refine (Subgroup.closure_le G).mpr ?_
  intro x hx
  have hA : genA ∈ G := Subgroup.subset_closure (by simp)
  have hB : genB ∈ G := Subgroup.subset_closure (by simp)
  have hD : genD ∈ G := Subgroup.subset_closure (by simp)
  rcases hx with rfl | rfl | rfl
  · exact pow_mem (mul_mem hA hB) 2
  · exact pow_mem (mul_mem (mul_mem (mul_mem hA hB) hA) hD) 2
  · exact pow_mem (mul_mem (mul_mem (mul_mem hB hA) hD) hA) 2

private theorem conj_K_mem (g : TreeAut)
    (hT : g * genT * g⁻¹ ∈ K) (hU : g * genU * g⁻¹ ∈ K) (hV : g * genV * g⁻¹ ∈ K) :
    ∀ k ∈ K, g * k * g⁻¹ ∈ K := by
  intro k hk
  induction hk using Subgroup.closure_induction with
  | mem x hx => rcases hx with rfl | rfl | rfl <;> assumption
  | one => simp
  | mul x y _ _ ihx ihy =>
    have : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
    rw [this]; exact mul_mem ihx ihy
  | inv x _ ihx =>
    have : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
    rw [this]; exact inv_mem ihx

private theorem G_normalizes_K : ∀ g ∈ G, ∀ k ∈ K, g * k * g⁻¹ ∈ K := by
  obtain ⟨hata, aua, ava, btb, bub, bvb, ctc, cuc, cvc, dtd, dud, dvd⟩ := conj_idents
  have mT : genT ∈ K := Subgroup.subset_closure (by simp)
  have mU : genU ∈ K := Subgroup.subset_closure (by simp)
  have mV : genV ∈ K := Subgroup.subset_closure (by simp)
  have hboth : ∀ g ∈ G, (∀ k ∈ K, g * k * g⁻¹ ∈ K) ∧ (∀ k ∈ K, g⁻¹ * k * g ∈ K) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      have hpos : ∀ k ∈ K, x * k * x⁻¹ ∈ K := by
        rcases hx with rfl | rfl | rfl | rfl
        · exact conj_K_mem genA (by rw [genA_inv, hata]; exact inv_mem mT)
            (by rw [genA_inv, aua]; exact mV) (by rw [genA_inv, ava]; exact mU)
        · exact conj_K_mem genB (by rw [genB_inv, btb]; exact inv_mem mT)
            (by rw [genB_inv, bub]; exact mul_mem (mul_mem (inv_mem mT) (inv_mem mU)) mT)
            (by rw [genB_inv, bvb]; exact inv_mem mV)
        · exact conj_K_mem genC (by rw [genC_inv, ctc]; exact mul_mem (inv_mem mT) mU)
            (by rw [genC_inv, cuc]; exact mul_mem (mul_mem (inv_mem mT) mU) mT)
            (by rw [genC_inv, cvc]; exact inv_mem mV)
        · exact conj_K_mem genD (by rw [genD_inv, dtd]; exact mul_mem (inv_mem mU) mT)
            (by rw [genD_inv, dud]; exact inv_mem mU)
            (by rw [genD_inv, dvd]; exact mV)
      have hinv : x⁻¹ = x := by
        rcases hx with rfl | rfl | rfl | rfl
        · exact genA_inv
        · exact genB_inv
        · exact genC_inv
        · exact genD_inv
      exact ⟨hpos, fun k hk => by simpa [hinv] using hpos k hk⟩
    | one => exact ⟨fun k hk => by simpa using hk, fun k hk => by simpa using hk⟩
    | mul x y _ _ ihx ihy =>
      exact ⟨fun k hk => by
        rw [show x * y * k * (x * y)⁻¹ = x * (y * k * y⁻¹) * x⁻¹ by group]
        exact ihx.1 _ (ihy.1 _ hk),
       fun k hk => by
        rw [show (x * y)⁻¹ * k * (x * y) = y⁻¹ * (x⁻¹ * k * x) * y by group]
        exact ihy.2 _ (ihx.2 _ hk)⟩
    | inv x _ ihx => exact ⟨fun k hk => by simpa using ihx.2 k hk,
        fun k hk => by simpa using ihx.1 k hk⟩
  exact fun g hg => (hboth g hg).1

private theorem K1_le_K : K1 ≤ K := by
  obtain ⟨hata, aua, ava, btb, bub, bvb, ctc, cuc, cvc, dtd, dud, dvd⟩ := conj_idents
  have mT : genT ∈ K := Subgroup.subset_closure (by simp)
  have mU : genU ∈ K := Subgroup.subset_closure (by simp)
  have mV : genV ∈ K := Subgroup.subset_closure (by simp)
  have h1T : liftPair (1, genT) = genU := genU_eq.symm
  have h1U : liftPair (1, genU) = genU * genT⁻¹ * genU⁻¹ * genT := by
    symm
    calc genU * genT⁻¹ * genU⁻¹ * genT
        = liftPair (1, genT) * liftPair (genA * genC, genC * genA) *
            liftPair (1, genT⁻¹) * liftPair (genC * genA, genA * genC) := by
            congr 1
            · congr 1
              · congr 1
                · exact genU_eq
                · exact genT_inv_eq
              · exact genU_inv_eq
            · exact genT_eq'
      _ = liftPair (1 * (genA * genC) * 1 * (genC * genA),
            genT * (genC * genA) * genT⁻¹ * (genA * genC)) := by
            rw [liftPair_mul, liftPair_mul, liftPair_mul]
      _ = liftPair (1, genU) := by
            congr 1; apply Prod.ext
            · rw [one_mul, mul_one]; simp only [mul_assoc]
              rw [← mul_assoc genC genC, genC_sq, one_mul, genA_sq]
            · calc genT * (genC * genA) * genT⁻¹ * (genA * genC)
                  = genT * genC * (genA * genT⁻¹ * genA) * genC := by simp only [mul_assoc]
                _ = genT * (genC * genT * genC) := by
                      have hT : genA * genT⁻¹ * genA = genT := by
                        have := congrArg Inv.inv hata
                        rw [mul_assoc]
                        simpa [mul_inv_rev, genA_inv] using this
                      rw [hT]; simp only [mul_assoc]
                _ = genT * (genT⁻¹ * genU) := by rw [ctc]
                _ = genU := by rw [← mul_assoc, mul_inv_cancel, one_mul]
  have h1V : liftPair (1, genV) = genU⁻¹ * genT * genU * genT⁻¹ := by
    symm
    calc genU⁻¹ * genT * genU * genT⁻¹
        = liftPair (1, genT⁻¹) * liftPair (genC * genA, genA * genC) *
            liftPair (1, genT) * liftPair (genA * genC, genC * genA) := by
            congr 1
            · congr 1
              · congr 1
                · exact genU_inv_eq
                · exact genT_eq'
              · exact genU_eq
            · exact genT_inv_eq
      _ = liftPair (1 * (genC * genA) * 1 * (genA * genC),
            genT⁻¹ * (genA * genC) * genT * (genC * genA)) := by
            rw [liftPair_mul, liftPair_mul, liftPair_mul]
      _ = liftPair (1, genV) := by
            congr 1; apply Prod.ext
            · rw [one_mul, mul_one]; simp only [mul_assoc]
              rw [← mul_assoc genA genA, genA_sq, one_mul, genC_sq]
            · calc genT⁻¹ * (genA * genC) * genT * (genC * genA)
                  = genT⁻¹ * (genA * (genC * genT * genC) * genA) := by simp only [mul_assoc]
                _ = genT⁻¹ * (genA * (genT⁻¹ * genU) * genA) := by rw [ctc]
                _ = genT⁻¹ * ((genA * genT⁻¹ * genA) * (genA * genU * genA)) := by
                      simp only [mul_assoc]; rw [← mul_assoc genA genA, genA_sq, one_mul]
                _ = genT⁻¹ * (genT * genV) := by
                      have hT : genA * genT⁻¹ * genA = genT := by
                        have := congrArg Inv.inv hata
                        rw [mul_assoc]
                        simpa [mul_inv_rev, genA_inv] using this
                      rw [hT, aua]
                _ = genV := by rw [← mul_assoc, inv_mul_cancel, one_mul]
  have hright : ∀ k ∈ K, liftPair (1, k) ∈ K := by
    intro k hk
    induction hk using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · rw [h1T]; exact mU
      · rw [h1U]; exact mul_mem (mul_mem (mul_mem mU (inv_mem mT)) (inv_mem mU)) mT
      · rw [h1V]; exact mul_mem (mul_mem (mul_mem (inv_mem mU) mT) mU) (inv_mem mT)
    | one => rw [liftPair_one]; exact one_mem K
    | mul x y _ _ ihx ihy =>
      rw [show liftPair (1, x * y) = liftPair (1, x) * liftPair (1, y) by
        rw [liftPair_mul, one_mul]]
      exact mul_mem ihx ihy
    | inv x _ ihx =>
      rw [show liftPair (1, x⁻¹) = (liftPair (1, x))⁻¹ by rw [liftPair_inv, inv_one]]
      exact inv_mem ihx
  have hleft : ∀ k ∈ K, liftPair (k, 1) ∈ K := by
    intro k hk
    have hconj := G_normalizes_K genA (Subgroup.subset_closure (by simp)) _ (hright k hk)
    rwa [genA_inv, genA_conj_liftPair] at hconj
  rintro x ⟨⟨k₁, k₂⟩, ⟨hk₁, hk₂⟩, rfl⟩
  rw [show liftPair (k₁, k₂) = liftPair (k₁, 1) * liftPair (1, k₂) by
    rw [liftPair_mul, mul_one, one_mul]]
  exact mul_mem (hleft k₁ hk₁) (hright k₂ hk₂)

private theorem G_normalizes_K1 : ∀ g ∈ G, ∀ x ∈ K1, g * x * g⁻¹ ∈ K1 := by
  have hstep : ∀ (s : TreeAut), s ∈ ({genA, genB, genC, genD} : Set TreeAut) →
      ∀ x ∈ K1, s * x * s⁻¹ ∈ K1 := by
    intro s hs x hx
    obtain ⟨⟨k₁, k₂⟩, ⟨hk₁, hk₂⟩, rfl⟩ := hx
    have hA : genA ∈ G := Subgroup.subset_closure (by simp)
    have hB : genB ∈ G := Subgroup.subset_closure (by simp)
    have hC : genC ∈ G := Subgroup.subset_closure (by simp)
    have hD : genD ∈ G := Subgroup.subset_closure (by simp)
    rcases hs with rfl | rfl | rfl | rfl
    · rw [genA_inv, genA_conj_liftPair]
      exact ⟨(k₂, k₁), ⟨hk₂, hk₁⟩, rfl⟩
    · rw [genB_inv, genB_eq, liftPair_mul, liftPair_mul]
      refine ⟨(genA * k₁ * genA, genC * k₂ * genC), ⟨?_, ?_⟩, rfl⟩
      · simpa [genA_inv] using G_normalizes_K genA hA k₁ hk₁
      · simpa [genC_inv] using G_normalizes_K genC hC k₂ hk₂
    · rw [genC_inv, genC_eq, liftPair_mul, liftPair_mul]
      refine ⟨(genA * k₁ * genA, genD * k₂ * genD), ⟨?_, ?_⟩, rfl⟩
      · simpa [genA_inv] using G_normalizes_K genA hA k₁ hk₁
      · simpa [genD_inv] using G_normalizes_K genD hD k₂ hk₂
    · rw [genD_inv, genD_eq, liftPair_mul, liftPair_mul, one_mul, mul_one]
      refine ⟨(k₁, genB * k₂ * genB), ⟨hk₁, ?_⟩, rfl⟩
      simpa [genB_inv] using G_normalizes_K genB hB k₂ hk₂
  have hboth : ∀ g ∈ G, (∀ x ∈ K1, g * x * g⁻¹ ∈ K1) ∧ (∀ x ∈ K1, g⁻¹ * x * g ∈ K1) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem s hs =>
      have hsinv : s⁻¹ = s := by
        rcases hs with rfl | rfl | rfl | rfl
        · exact genA_inv
        · exact genB_inv
        · exact genC_inv
        · exact genD_inv
      exact ⟨hstep s hs, fun x hx => by simpa [hsinv] using hstep s hs x hx⟩
    | one => exact ⟨fun x hx => by simpa using hx, fun x hx => by simpa using hx⟩
    | mul a b _ _ iha ihb =>
      exact ⟨fun x hx => by
        rw [show a * b * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹ by group]
        exact iha.1 _ (ihb.1 _ hx),
       fun x hx => by
        rw [show (a * b)⁻¹ * x * (a * b) = b⁻¹ * (a⁻¹ * x * a) * b by group]
        exact ihb.2 _ (iha.2 _ hx)⟩
    | inv a _ iha => exact ⟨fun x hx => by simpa using iha.2 x hx,
        fun x hx => by simpa using iha.1 x hx⟩
  exact fun g hg => (hboth g hg).1

private theorem G_normalizes_K2 : ∀ g ∈ G, ∀ x ∈ K2, g * x * g⁻¹ ∈ K2 := by
  have hstep : ∀ (s : TreeAut), s ∈ ({genA, genB, genC, genD} : Set TreeAut) →
      ∀ x ∈ K2, s * x * s⁻¹ ∈ K2 := by
    intro s hs x hx
    obtain ⟨⟨k₁, k₂⟩, ⟨hk₁, hk₂⟩, rfl⟩ := hx
    have hA : genA ∈ G := Subgroup.subset_closure (by simp)
    have hB : genB ∈ G := Subgroup.subset_closure (by simp)
    have hC : genC ∈ G := Subgroup.subset_closure (by simp)
    have hD : genD ∈ G := Subgroup.subset_closure (by simp)
    rcases hs with rfl | rfl | rfl | rfl
    · rw [genA_inv, genA_conj_liftPair]
      exact ⟨(k₂, k₁), ⟨hk₂, hk₁⟩, rfl⟩
    · rw [genB_inv, genB_eq, liftPair_mul, liftPair_mul]
      refine ⟨(genA * k₁ * genA, genC * k₂ * genC), ⟨?_, ?_⟩, rfl⟩
      · simpa [genA_inv] using G_normalizes_K1 genA hA k₁ hk₁
      · simpa [genC_inv] using G_normalizes_K1 genC hC k₂ hk₂
    · rw [genC_inv, genC_eq, liftPair_mul, liftPair_mul]
      refine ⟨(genA * k₁ * genA, genD * k₂ * genD), ⟨?_, ?_⟩, rfl⟩
      · simpa [genA_inv] using G_normalizes_K1 genA hA k₁ hk₁
      · simpa [genD_inv] using G_normalizes_K1 genD hD k₂ hk₂
    · rw [genD_inv, genD_eq, liftPair_mul, liftPair_mul, one_mul, mul_one]
      refine ⟨(k₁, genB * k₂ * genB), ⟨hk₁, ?_⟩, rfl⟩
      simpa [genB_inv] using G_normalizes_K1 genB hB k₂ hk₂
  have hboth : ∀ g ∈ G, (∀ x ∈ K2, g * x * g⁻¹ ∈ K2) ∧ (∀ x ∈ K2, g⁻¹ * x * g ∈ K2) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem s hs =>
      have hsinv : s⁻¹ = s := by
        rcases hs with rfl | rfl | rfl | rfl
        · exact genA_inv
        · exact genB_inv
        · exact genC_inv
        · exact genD_inv
      exact ⟨hstep s hs, fun x hx => by simpa [hsinv] using hstep s hs x hx⟩
    | one => exact ⟨fun x hx => by simpa using hx, fun x hx => by simpa using hx⟩
    | mul a b _ _ iha ihb =>
      exact ⟨fun x hx => by
        rw [show a * b * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹ by group]
        exact iha.1 _ (ihb.1 _ hx),
       fun x hx => by
        rw [show (a * b)⁻¹ * x * (a * b) = b⁻¹ * (a⁻¹ * x * a) * b by group]
        exact ihb.2 _ (iha.2 _ hx)⟩
    | inv a _ iha => exact ⟨fun x hx => by simpa using iha.2 x hx,
        fun x hx => by simpa using iha.1 x hx⟩
  exact fun g hg => (hboth g hg).1

private theorem genT_pow_four_mem_K1 : genT ^ 4 ∈ K1 := by
  obtain ⟨hbc, hcd, hdb, hcb, hdc, hbd⟩ := bcd_rels
  have h1 : genA * genC * (genA * genC) = liftPair (genD * genA, genA * genD) := by
    calc (genA * genC) * (genA * genC)
        = (genA * liftPair (genA, genD) * genA) * liftPair (genA, genD) := by
            rw [genC_eq]; simp only [mul_assoc]
      _ = liftPair (genD, genA) * liftPair (genA, genD) := by rw [genA_conj_liftPair]
      _ = liftPair (genD * genA, genA * genD) := liftPair_mul _ _ _ _
  have h2 : genC * genA * (genC * genA) = liftPair (genA * genD, genD * genA) := by
    calc (genC * genA) * (genC * genA)
        = genA * ((genA * genC) * (genA * genC)) * genA := by
            simp only [mul_assoc]
            rw [← mul_assoc genA genA, genA_sq, one_mul]
      _ = liftPair (genA * genD, genD * genA) := by rw [h1, genA_conj_liftPair]
  have h3 : (genA * genD) * (genA * genD) = liftPair (genB, genB) := by
    calc (genA * genD) * (genA * genD)
        = (genA * liftPair (1, genB) * genA) * liftPair (1, genB) := by
            rw [genD_eq]; simp only [mul_assoc]
      _ = liftPair (genB, 1) * liftPair (1, genB) := by rw [genA_conj_liftPair]
      _ = liftPair (genB, genB) := by rw [liftPair_mul, mul_one, one_mul]
  have h4 : (genD * genA) * (genD * genA) = liftPair (genB, genB) := by
    calc (genD * genA) * (genD * genA)
        = genA * ((genA * genD) * (genA * genD)) * genA := by
            simp only [mul_assoc]
            rw [← mul_assoc genA genA, genA_sq, one_mul]
      _ = liftPair (genB, genB) := by rw [h3, genA_conj_liftPair]
  have hleft_w : genC * genA * genT * (genC * genA) = liftPair (genB, genB) := by
    calc genC * genA * genT * (genC * genA)
        = genC * (genA * genT * genA) * (genA * genC * genA) := by
            simp only [mul_assoc]; rw [← mul_assoc genA genA, genA_sq, one_mul]
      _ = liftPair (genA, genD) * liftPair (genA * genC, genC * genA) *
            liftPair (genD, genA) := by
            rw [conj_idents.1, genT_inv_eq, genC_eq, genA_conj_liftPair]
      _ = liftPair (genA * (genA * genC) * genD, genD * (genC * genA) * genA) := by
            rw [liftPair_mul, liftPair_mul]
      _ = liftPair (genB, genB) := by
            congr 1; apply Prod.ext
            · simp only [← mul_assoc, genA_sq, one_mul, hcd]
            · simp only [mul_assoc, genA_sq, mul_one, hdc]
  have hw : genT * genV * genU⁻¹ * genT = liftPair (liftPair (genB, genB), liftPair (genB, genB)) := by
    calc genT * genV * genU⁻¹ * genT
        = liftPair (genC * genA, genA * genC) * liftPair (genT, 1) *
            liftPair (1, genT⁻¹) * liftPair (genC * genA, genA * genC) := by
            rw [genV_eq, genU_inv_eq, genT_eq']
      _ = liftPair (genC * genA * genT * 1 * (genC * genA),
            genA * genC * 1 * genT⁻¹ * (genA * genC)) := by
            rw [liftPair_mul, liftPair_mul, liftPair_mul]
      _ = liftPair (genC * genA * genT * (genC * genA),
            genA * genC * genT⁻¹ * (genA * genC)) := by rw [mul_one, mul_one]
      _ = liftPair (liftPair (genB, genB), liftPair (genB, genB)) := by
            congr 1; apply Prod.ext
            · exact hleft_w
            · calc genA * genC * genT⁻¹ * (genA * genC)
                  = genA * (genC * genA * (genA * genT⁻¹ * genA) * (genC * genA)) * genA := by
                      symm
                      calc genA * (genC * genA * (genA * genT⁻¹ * genA) * (genC * genA)) * genA
                          = genA * (genC * ((genA * genA) * genT⁻¹ * (genA * (genC * (genA * genA))))) := by
                              simp only [mul_assoc]
                        _ = genA * (genC * (1 * genT⁻¹ * (genA * (genC * 1)))) := by
                              rw [genA_sq]
                        _ = genA * genC * genT⁻¹ * (genA * genC) := by
                              rw [one_mul, mul_one]; simp only [mul_assoc]
                _ = genA * (genC * genA * genT * (genC * genA)) * genA := by
                      have hT : genA * genT⁻¹ * genA = genT := by
                        have := congrArg Inv.inv conj_idents.1
                        rw [mul_assoc]
                        simpa [mul_inv_rev, genA_inv] using this
                      rw [hT]
                _ = genA * liftPair (genB, genB) * genA := by rw [hleft_w]
                _ = liftPair (genB, genB) := genA_conj_liftPair genB genB
  have ht4 : genT ^ 4 = liftPair (genT * genV * genU⁻¹ * genT, genT * genV * genU⁻¹ * genT) := by
    have hpow : genT ^ 4 = (genT * genT) * (genT * genT) := by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]
    rw [hpow, hw]
    calc (genT * genT) * (genT * genT)
        = (liftPair (genC * genA, genA * genC) * liftPair (genC * genA, genA * genC)) *
          (liftPair (genC * genA, genA * genC) * liftPair (genC * genA, genA * genC)) := by
            rw [genT_eq']
      _ = liftPair (((genC * genA) * (genC * genA)) * ((genC * genA) * (genC * genA)),
            ((genA * genC) * (genA * genC)) * ((genA * genC) * (genA * genC))) := by
            rw [liftPair_mul, liftPair_mul]
      _ = liftPair (liftPair ((genA * genD) * (genA * genD), (genD * genA) * (genD * genA)),
            liftPair ((genD * genA) * (genD * genA), (genA * genD) * (genA * genD))) := by
            rw [h2, h1, liftPair_mul, liftPair_mul]
      _ = liftPair (liftPair (liftPair (genB, genB), liftPair (genB, genB)),
            liftPair (liftPair (genB, genB), liftPair (genB, genB))) := by rw [h4, h3]
  have hw_mem : genT * genV * genU⁻¹ * genT ∈ K :=
    mul_mem (mul_mem (mul_mem (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp)))
      (inv_mem (Subgroup.subset_closure (by simp))))
      (Subgroup.subset_closure (by simp))
  rw [ht4]
  exact ⟨(genT * genV * genU⁻¹ * genT, genT * genV * genU⁻¹ * genT), ⟨hw_mem, hw_mem⟩, rfl⟩

end TreeWreath

-- Wait: finish portrait homomorphisms σ₁, σ₂, σ₃, ψ, κ in clean section!
section PortraitHoms

private def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem b2z_xor (b c : Bool) : b2z (xor b c) = b2z b + b2z c := by
  cases b <;> cases c <;> decide

private def seq0 : ℕ → Bool := fun _ => false
private def seqP (b0 b1 : Bool) : ℕ → Bool
  | 0 => b0
  | 1 => b1
  | _ + 2 => false

private theorem treeAut_bit0_xor (f : TreeAut) (x : ℕ → Bool) :
    f.1 x 0 = xor (f.1 seq0 0) (x 0) := by
  have hpref : ∀ (b : Bool) (y : ℕ → Bool), y 0 = b → f.1 y 0 = f.1 (consBit b seq0) 0 := by
    intro b y hy
    exact (f.2 1 y (consBit b seq0) (fun i hi => by
      have hi0 : i = 0 := by omega
      rw [hi0]; exact hy)).1 0 (by omega)
  have hne : f.1 (consBit false seq0) 0 ≠ f.1 (consBit true seq0) 0 := by
    intro heq
    have hsym := (f.2 1 (f.1 (consBit false seq0)) (f.1 (consBit true seq0)) (fun i hi => by
      have hi0 : i = 0 := by omega
      rw [hi0]; exact heq)).2 0 (by omega)
    simp [consBit] at hsym
  have hf0 : f.1 seq0 0 = f.1 (consBit false seq0) 0 := hpref false seq0 rfl
  rw [hpref (x 0) x rfl, hf0]
  cases hx : x 0 <;> cases h0 : f.1 (consBit false seq0) 0 <;>
    cases h1 : f.1 (consBit true seq0) 0 <;> simp_all

private theorem treeAut_bit_xor (f : TreeAut) (n : ℕ) (p : ℕ → Bool) (x : ℕ → Bool)
    (h : ∀ i < n, x i = p i) :
    f.1 x n = xor (f.1 (fun i => if i < n then p i else false) n) (x n) := by
  let p0 : ℕ → Bool := fun i => if i < n then p i else false
  let p1 : ℕ → Bool := fun i => if i < n then p i else if i = n then true else false
  have hpref : ∀ (b : Bool) (y : ℕ → Bool), (∀ i < n, y i = p i) → y n = b →
      f.1 y n = f.1 (if b then p1 else p0) n := by
    intro b y hy hyn
    refine (f.2 (n + 1) y (if b then p1 else p0) fun i hi => ?_).1 n (by omega)
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, p0]
      by_cases hlt : i < n
      · simp [hlt, hy i hlt]
      · have hin : i = n := by omega
        rw [hin]; simp [hyn]
    · simp only [↓reduceIte, p1]
      by_cases hlt : i < n
      · simp [hlt, hy i hlt]
      · have hin : i = n := by omega
        rw [hin]; simp [hyn]
  have hne : f.1 p0 n ≠ f.1 p1 n := by
    intro heq
    have hsym := (f.2 (n + 1) (f.1 p0) (f.1 p1) (fun i hi => by
      by_cases hlt : i < n
      · refine (f.2 n p0 p1 ?_).1 i hlt
        intro j hj; simp [p0, p1, hj]
      · have hin : i = n := by omega
        rw [hin]; exact heq)).2 n (by omega)
    have hp0 : p0 n = false := by simp [p0]
    have hp1 : p1 n = true := by simp [p1]
    simp [hp0, hp1] at hsym
  rw [hpref (x n) x h rfl]
  cases hx : x n <;> cases h0 : f.1 p0 n <;> cases h1 : f.1 p1 n <;> simp_all [p0]

private def σ1 : TreeAut →* Multiplicative (ZMod 2) where
  toFun f := Multiplicative.ofAdd (b2z (f.1 seq0 0))
  map_one' := rfl
  map_mul' f g := by
    apply Multiplicative.toAdd.injective
    change b2z (f.1 (g.1 seq0) 0) = b2z (f.1 seq0 0) + b2z (g.1 seq0 0)
    rw [treeAut_bit0_xor f (g.1 seq0), b2z_xor]

private def prefixEq (n : ℕ) (p q : ℕ → Bool) : Prop := ∀ i < n, p i = q i

private def σ2 : TreeAut →* Multiplicative (ZMod 2) where
  toFun f := Multiplicative.ofAdd (b2z (f.1 (consBit false seq0) 1) + b2z (f.1 (consBit true seq0) 1))
  map_one' := rfl
  map_mul' f g := by
    apply Multiplicative.toAdd.injective
    change b2z (f.1 (g.1 (consBit false seq0)) 1) + b2z (f.1 (g.1 (consBit true seq0)) 1) =
      (b2z (f.1 (consBit false seq0) 1) + b2z (f.1 (consBit true seq0) 1)) +
      (b2z (g.1 (consBit false seq0) 1) + b2z (g.1 (consBit true seq0) 1))
    rw [treeAut_bit_xor f 1 (g.1 (consBit false seq0)) (g.1 (consBit false seq0)) (fun _ _ => rfl),
        treeAut_bit_xor f 1 (g.1 (consBit true seq0)) (g.1 (consBit true seq0)) (fun _ _ => rfl),
        b2z_xor, b2z_xor]
    have hnorm : ∀ y : ℕ → Bool,
        (fun i => if i < 1 then y i else false) = consBit (y 0) seq0 := fun y => by
      funext i; cases i <;> rfl
    rw [hnorm, hnorm]
    have hswap : g.1 (consBit true seq0) 0 = !(g.1 (consBit false seq0) 0) := by
      have h1 := treeAut_bit0_xor g (consBit false seq0)
      have h2 := treeAut_bit0_xor g (consBit true seq0)
      rw [h1, h2]; cases g.1 seq0 0 <;> rfl
    rw [hswap]
    cases g.1 (consBit false seq0) 0 <;> simp <;> ring

private def σ3 : TreeAut →* Multiplicative (ZMod 2) where
  toFun f := Multiplicative.ofAdd
    (b2z (f.1 (seqP false false) 2) + b2z (f.1 (seqP false true) 2) +
     b2z (f.1 (seqP true false) 2) + b2z (f.1 (seqP true true) 2))
  map_one' := rfl
  map_mul' f g := by
    apply Multiplicative.toAdd.injective
    let s : Fin 4 → (ℕ → Bool)
      | 0 => seqP false false
      | 1 => seqP false true
      | 2 => seqP true false
      | 3 => seqP true true
    let enc : (ℕ → Bool) → Fin 4 := fun y =>
      ⟨(if y 0 then 2 else 0) + (if y 1 then 1 else 0), by cases y 0 <;> cases y 1 <;> decide⟩
    have hs_eq : ∀ y : ℕ → Bool, (fun i => if i < 2 then y i else false) = s (enc y) := fun y => by
      funext i; cases i with
      | zero => cases h0 : y 0 <;> cases h1 : y 1 <;> simp [s, enc, seqP, h0, h1]
      | succ j => cases j with
        | zero => cases h0 : y 0 <;> cases h1 : y 1 <;> simp [s, enc, seqP, h0, h1]
        | succ k => cases h0 : y 0 <;> cases h1 : y 1 <;> simp [s, enc, seqP, h0, h1]
    have henc_inj : Function.Injective (fun k : Fin 4 => enc (g.1 (s k))) := by
      intro i j hij
      have hval := congrArg Fin.val hij
      dsimp only [enc] at hval
      have h0 : g.1 (s i) 0 = g.1 (s j) 0 := by
        cases h1 : g.1 (s i) 0 <;> cases h2 : g.1 (s i) 1 <;>
          cases h3 : g.1 (s j) 0 <;> cases h4 : g.1 (s j) 1 <;> simp_all
      have h1 : g.1 (s i) 1 = g.1 (s j) 1 := by
        cases ha : g.1 (s i) 0 <;> cases hb : g.1 (s i) 1 <;>
          cases hc : g.1 (s j) 0 <;> cases hd : g.1 (s j) 1 <;> simp_all
      have hpre := (g.2 2 (g.1 (s i)) (g.1 (s j)) fun r hr => by
        interval_cases r; exact h0; exact h1).2
      have hb0 : s i 0 = s j 0 := by simpa using hpre 0 (by omega)
      have hb1 : s i 1 = s j 1 := by simpa using hpre 1 (by omega)
      fin_cases i <;> fin_cases j <;> simp_all [s, seqP]
    let π : Fin 4 ≃ Fin 4 := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp henc_inj)
    have hsum_f : ∑ k : Fin 4, b2z (f.1 (s (π k)) 2) = ∑ k : Fin 4, b2z (f.1 (s k) 2) :=
      Equiv.sum_comp π (fun k => b2z (f.1 (s k) 2))
    have hstep : ∀ k : Fin 4,
        b2z (f.1 (g.1 (s k)) 2) = b2z (f.1 (s (π k)) 2) + b2z (g.1 (s k) 2) := fun k => by
      rw [treeAut_bit_xor f 2 (g.1 (s k)) (g.1 (s k)) (fun _ _ => rfl), hs_eq, b2z_xor]
      rfl
    have hlhs : ∑ k : Fin 4, b2z (f.1 (g.1 (s k)) 2) =
        ∑ k : Fin 4, b2z (f.1 (s k) 2) + ∑ k : Fin 4, b2z (g.1 (s k) 2) := by
      simp_rw [hstep, Finset.sum_add_distrib, hsum_f]
    simpa [Fin.sum_univ_four, s, add_assoc] using hlhs

private def τ (f : TreeAut) : ZMod 2 :=
  Multiplicative.toAdd (σ1 f) + Multiplicative.toAdd (σ2 f)

private theorem τ_mul (f g : TreeAut) : τ (f * g) = τ f + τ g := by
  simp only [τ, map_mul, toAdd_mul]; ring

private theorem τ_one : τ 1 = 0 := by simp [τ]

private def stab (f : TreeAut) : TreeAut :=
  if f.1 seq0 0 then f * genA else f

private theorem stab_fixes_zero (f : TreeAut) (x : ℕ → Bool) :
    (stab f).1 x 0 = x 0 := by
  rw [treeAut_bit0_xor]
  suffices (stab f).1 seq0 0 = false by simp [this]
  unfold stab
  split_ifs with h
  · change f.1 (genA.1 seq0) 0 = false
    rw [treeAut_bit0_xor f (genA.1 seq0)]
    change xor (f.1 seq0 0) true = false
    simp [h]
  · simp [h]

private def sec0 (f : TreeAut) : TreeAut :=
  ⟨{ toFun := fun x => tailBit ((stab f).1 (consBit false x))
     invFun := fun x => tailBit ((stab f).1.symm (consBit false x))
     left_inv := fun x => by
       have h0 : (stab f).1 (consBit false x) 0 = false := stab_fixes_zero f (consBit false x)
       have heq : consBit false (tailBit ((stab f).1 (consBit false x))) =
           (stab f).1 (consBit false x) := by
         calc consBit false (tailBit ((stab f).1 (consBit false x)))
             = consBit ((stab f).1 (consBit false x) 0) (tailBit ((stab f).1 (consBit false x))) := by rw [h0]
           _ = (stab f).1 (consBit false x) := consBit_tailBit _
       dsimp only; rw [heq]; simp [tailBit_consBit]
     right_inv := fun x => by
       have h0 : (stab f).1.symm (consBit false x) 0 = false := by
         have := stab_fixes_zero f ((stab f).1.symm (consBit false x))
         rw [Equiv.apply_symm_apply] at this; exact this.symm
       have heq : consBit false (tailBit ((stab f).1.symm (consBit false x))) =
           (stab f).1.symm (consBit false x) := by
         calc consBit false (tailBit ((stab f).1.symm (consBit false x)))
             = consBit ((stab f).1.symm (consBit false x) 0) (tailBit ((stab f).1.symm (consBit false x))) := by rw [h0]
           _ = (stab f).1.symm (consBit false x) := consBit_tailBit _
       dsimp only; rw [heq]; simp [tailBit_consBit] },
   fun n x y h => by
     have hc : ∀ i < n + 1, consBit false x i = consBit false y i := fun i hi => by
       cases i with
       | zero => rfl
       | succ m => exact h m (by omega)
     exact ⟨fun i hi => ((stab f).2 (n + 1) _ _ hc).1 (i + 1) (by omega),
            fun i hi => ((stab f).2 (n + 1) _ _ hc).2 (i + 1) (by omega)⟩⟩

private def sec1 (f : TreeAut) : TreeAut :=
  ⟨{ toFun := fun x => tailBit ((stab f).1 (consBit true x))
     invFun := fun x => tailBit ((stab f).1.symm (consBit true x))
     left_inv := fun x => by
       have h0 : (stab f).1 (consBit true x) 0 = true := stab_fixes_zero f (consBit true x)
       have heq : consBit true (tailBit ((stab f).1 (consBit true x))) =
           (stab f).1 (consBit true x) := by
         calc consBit true (tailBit ((stab f).1 (consBit true x)))
             = consBit ((stab f).1 (consBit true x) 0) (tailBit ((stab f).1 (consBit true x))) := by rw [h0]
           _ = (stab f).1 (consBit true x) := consBit_tailBit _
       dsimp only; rw [heq]; simp [tailBit_consBit]
     right_inv := fun x => by
       have h0 : (stab f).1.symm (consBit true x) 0 = true := by
         have := stab_fixes_zero f ((stab f).1.symm (consBit true x))
         rw [Equiv.apply_symm_apply] at this; exact this.symm
       have heq : consBit true (tailBit ((stab f).1.symm (consBit true x))) =
           (stab f).1.symm (consBit true x) := by
         calc consBit true (tailBit ((stab f).1.symm (consBit true x)))
             = consBit ((stab f).1.symm (consBit true x) 0) (tailBit ((stab f).1.symm (consBit true x))) := by rw [h0]
           _ = (stab f).1.symm (consBit true x) := consBit_tailBit _
       dsimp only; rw [heq]; simp [tailBit_consBit] },
   fun n x y h => by
     have hc : ∀ i < n + 1, consBit true x i = consBit true y i := fun i hi => by
       cases i with
       | zero => rfl
       | succ m => exact h m (by omega)
     exact ⟨fun i hi => ((stab f).2 (n + 1) _ _ hc).1 (i + 1) (by omega),
            fun i hi => ((stab f).2 (n + 1) _ _ hc).2 (i + 1) (by omega)⟩⟩

private theorem stab_eq_liftPair (f : TreeAut) : stab f = liftPair (sec0 f, sec1 f) := by
  apply eq_of_apply; intro x
  rw [← consBit_tailBit x]
  cases hx : x 0
  · rw [liftPair_apply_cons]; simp only [Bool.false_eq_true, ↓reduceIte]
    have h0 := stab_fixes_zero f (consBit false (tailBit x))
    have heq := consBit_tailBit ((stab f).1 (consBit false (tailBit x)))
    rw [h0] at heq; exact heq.symm
  · rw [liftPair_apply_cons]; simp only [↓reduceIte]
    have h0 := stab_fixes_zero f (consBit true (tailBit x))
    have heq := consBit_tailBit ((stab f).1 (consBit true (tailBit x)))
    rw [h0] at heq; exact heq.symm

private theorem decomp_eq (f : TreeAut) :
    f = liftPair (sec0 f, sec1 f) * (if f.1 seq0 0 then genA else 1) := by
  rw [← stab_eq_liftPair]
  unfold stab
  split_ifs with h
  · rw [mul_assoc, genA_sq, mul_one]
  · simp

private theorem stab_mul_decomp (f g : TreeAut) (bf bg : Bool)
    (hf : f.1 seq0 0 = bf) (hg : g.1 seq0 0 = bg) :
    sec0 (f * g) = (if bf then sec0 f * sec1 g else sec0 f * sec0 g) ∧
    sec1 (f * g) = (if bf then sec1 f * sec0 g else sec1 f * sec1 g) := by
  have hbit : (f * g).1 seq0 0 = xor (f.1 seq0 0) (g.1 seq0 0) :=
    treeAut_bit0_xor f (g.1 seq0)
  have hf' := decomp_eq f; rw [hf] at hf'
  have hg' := decomp_eq g; rw [hg] at hg'
  have hst : stab (f * g) = liftPair (if bf then sec0 f * sec1 g else sec0 f * sec0 g,
      if bf then sec1 f * sec0 g else sec1 f * sec1 g) := by
    unfold stab
    rw [hbit, hf, hg]
    cases bf <;> cases bg
    · simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte, mul_one] at hf' hg' ⊢
      conv_lhs => rw [hf', hg']
      rw [liftPair_mul]
    · simp only [Bool.false_xor, ↓reduceIte] at hf' hg' ⊢
      conv_lhs => rw [hf', hg']
      calc liftPair (sec0 f, sec1 f) * (liftPair (sec0 g, sec1 g) * genA) * genA
          = liftPair (sec0 f, sec1 f) * liftPair (sec0 g, sec1 g) * (genA * genA) := by
              simp only [mul_assoc]
        _ = liftPair (sec0 f * sec0 g, sec1 f * sec1 g) := by
              rw [genA_sq, mul_one, liftPair_mul]
    · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte, mul_one] at hf' hg' ⊢
      conv_lhs => rw [hf', hg']
      calc liftPair (sec0 f, sec1 f) * genA * liftPair (sec0 g, sec1 g) * genA
          = liftPair (sec0 f, sec1 f) * (genA * liftPair (sec0 g, sec1 g) * genA) := by simp only [mul_assoc]
        _ = liftPair (sec0 f, sec1 f) * liftPair (sec1 g, sec0 g) := by rw [genA_conj_liftPair]
        _ = liftPair (sec0 f * sec1 g, sec1 f * sec0 g) := liftPair_mul _ _ _ _
    · simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte] at hf' hg' ⊢
      conv_lhs => rw [hf', hg']
      calc liftPair (sec0 f, sec1 f) * genA * (liftPair (sec0 g, sec1 g) * genA)
          = liftPair (sec0 f, sec1 f) * (genA * liftPair (sec0 g, sec1 g) * genA) := by
              simp only [mul_assoc]
        _ = liftPair (sec0 f, sec1 f) * liftPair (sec1 g, sec0 g) := by rw [genA_conj_liftPair]
        _ = liftPair (sec0 f * sec1 g, sec1 f * sec0 g) := liftPair_mul _ _ _ _
  have h1 := stab_eq_liftPair (f * g)
  rw [hst] at h1
  exact Prod.mk.inj (liftPair_injective h1.symm)

private def toD8 : ZMod 2 × ZMod 2 × ZMod 2 → DihedralGroup 4
  | (0, 0, 0) => DihedralGroup.r 0
  | (0, 1, 1) => DihedralGroup.r 1
  | (1, 1, 0) => DihedralGroup.r 2
  | (1, 0, 1) => DihedralGroup.r 3
  | (0, 0, 1) => DihedralGroup.sr 0
  | (1, 0, 0) => DihedralGroup.sr 1
  | (1, 1, 1) => DihedralGroup.sr 2
  | (0, 1, 0) => DihedralGroup.sr 3

private theorem toD8_mul (a₁ b₁ s₁ a₂ b₂ s₂ : ZMod 2) :
    toD8 (a₁ + (if s₁ = 1 then b₂ else a₂),
          b₁ + (if s₁ = 1 then a₂ else b₂),
          s₁ + s₂) =
      toD8 (a₁, b₁, s₁) * toD8 (a₂, b₂, s₂) := by
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases s₁ <;>
    fin_cases a₂ <;> fin_cases b₂ <;> fin_cases s₂ <;> decide

private def ψ : TreeAut →* DihedralGroup 4 where
  toFun f := toD8 (τ (sec0 f), τ (sec1 f), b2z (f.1 seq0 0))
  map_one' := by
    have h0 : sec0 1 = 1 ∧ sec1 1 = 1 :=
      Prod.mk.inj (liftPair_injective (by rw [← stab_eq_liftPair]; exact liftPair_one.symm))
    simp [h0.1, h0.2, τ_one, b2z, seq0, toD8]
  map_mul' f g := by
    have hbit : (f * g).1 seq0 0 = xor (f.1 seq0 0) (g.1 seq0 0) :=
      treeAut_bit0_xor f (g.1 seq0)
    rw [hbit, b2z_xor]
    cases hf : f.1 seq0 0 <;> cases hg : g.1 seq0 0
    · obtain ⟨h0, h1⟩ := stab_mul_decomp f g false false hf hg
      simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
      rw [h0, h1, τ_mul, τ_mul]
      simpa [b2z] using toD8_mul (τ (sec0 f)) (τ (sec1 f)) 0 (τ (sec0 g)) (τ (sec1 g)) 0
    · obtain ⟨h0, h1⟩ := stab_mul_decomp f g false true hf hg
      simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
      rw [h0, h1, τ_mul, τ_mul]
      simpa [b2z] using toD8_mul (τ (sec0 f)) (τ (sec1 f)) 0 (τ (sec0 g)) (τ (sec1 g)) 1
    · obtain ⟨h0, h1⟩ := stab_mul_decomp f g true false hf hg
      simp only [↓reduceIte] at h0 h1
      rw [h0, h1, τ_mul, τ_mul]
      simpa [b2z] using toD8_mul (τ (sec0 f)) (τ (sec1 f)) 1 (τ (sec0 g)) (τ (sec1 g)) 0
    · obtain ⟨h0, h1⟩ := stab_mul_decomp f g true true hf hg
      simp only [↓reduceIte] at h0 h1
      rw [h0, h1, τ_mul, τ_mul]
      simpa [b2z] using toD8_mul (τ (sec0 f)) (τ (sec1 f)) 1 (τ (sec0 g)) (τ (sec1 g)) 1

private theorem sec_liftPair (f g : TreeAut) :
    (liftPair (f, g)).1 seq0 0 = false ∧ sec0 (liftPair (f, g)) = f ∧ sec1 (liftPair (f, g)) = g := by
  have hb : (liftPair (f, g)).1 seq0 0 = false := rfl
  have hst : stab (liftPair (f, g)) = liftPair (f, g) := by unfold stab; simp [hb]
  have hp := Prod.mk.inj (liftPair_injective (by rw [← stab_eq_liftPair, hst]))
  exact ⟨hb, hp.1, hp.2⟩

private theorem sec_genA : genA.1 seq0 0 = true ∧ sec0 genA = 1 ∧ sec1 genA = 1 := by
  have hb : genA.1 seq0 0 = true := rfl
  have hst : stab genA = 1 := by unfold stab; simp [hb, genA_sq]
  have hp := Prod.mk.inj (liftPair_injective (by
    rw [← stab_eq_liftPair, hst]))
  exact ⟨hb, hp.1, hp.2⟩

private theorem vals_on_gens :
    τ genA = 1 ∧ τ genB = 1 ∧ τ genC = 1 ∧ τ genD = 0 ∧
    ψ genA = DihedralGroup.sr 0 ∧ ψ genB = DihedralGroup.r 2 ∧
    ψ genC = DihedralGroup.sr 1 ∧ ψ genD = DihedralGroup.sr 3 ∧
    σ3 genA = Multiplicative.ofAdd 0 ∧ σ3 genB = Multiplicative.ofAdd 1 ∧
    σ3 genC = Multiplicative.ofAdd 0 ∧ σ3 genD = Multiplicative.ofAdd 1 := by
  have hτA : τ genA = 1 := by
    simp [τ, σ1, σ2, b2z, genA, rawA, seq0, consBit]
  have hτB : τ genB = 1 := by
    simp [τ, σ1, σ2, b2z, genB, mkGenBCD, rawBCD, rawA, seq0, consBit, tailBit]
  have hτC : τ genC = 1 := by
    simp [τ, σ1, σ2, b2z, genC, mkGenBCD, rawBCD, rawA, seq0, consBit, tailBit]
  have hτD : τ genD = 0 := by
    simp [τ, σ1, σ2, b2z, genD, mkGenBCD, rawBCD, seq0, consBit, tailBit]
  have hψA : ψ genA = DihedralGroup.sr 0 := by
    simp [ψ, sec_genA.1, sec_genA.2.1, sec_genA.2.2, τ_one, b2z, toD8]
  have hψB : ψ genB = DihedralGroup.r 2 := by
    have h := sec_liftPair genA genC
    rw [genB_eq]; simp [ψ, h.1, h.2.1, h.2.2, hτA, hτC, b2z, toD8]
  have hψC : ψ genC = DihedralGroup.sr 1 := by
    have h := sec_liftPair genA genD
    rw [genC_eq]; simp [ψ, h.1, h.2.1, h.2.2, hτA, hτD, b2z, toD8]
  have hψD : ψ genD = DihedralGroup.sr 3 := by
    have h := sec_liftPair 1 genB
    rw [genD_eq]; simp [ψ, h.1, h.2.1, h.2.2, τ_one, hτB, b2z, toD8]
  have h3A : σ3 genA = Multiplicative.ofAdd 0 := by
    simp [σ3, b2z, genA, rawA, seqP]
  have h3B : σ3 genB = Multiplicative.ofAdd 1 := by
    simp [σ3, b2z, genB, mkGenBCD, rawBCD, rawA, seqP, tailBit]
  have h3C : σ3 genC = Multiplicative.ofAdd 0 := by
    simp [σ3, b2z, genC, mkGenBCD, rawBCD, rawA, seqP, tailBit]
  have h3D : σ3 genD = Multiplicative.ofAdd 1 := by
    simp [σ3, b2z, genD, mkGenBCD, rawBCD, rawA, seqP, tailBit]
  exact ⟨hτA, hτB, hτC, hτD, hψA, hψB, hψC, hψD, h3A, h3B, h3C, h3D⟩

private def πQ : G →* (DihedralGroup 4 × Multiplicative (ZMod 2)) :=
  (MonoidHom.prod ψ σ3).comp G.subtype

private theorem K_le_ker_πQ : KInG ≤ πQ.ker := by
  obtain ⟨_, _, _, _, hψA, hψB, hψC, hψD, h3A, h3B, h3C, h3D⟩ := vals_on_gens
  intro ⟨g, hg⟩ hkg
  rw [MonoidHom.mem_ker]
  have hall : ∀ x ∈ K, ψ x = 1 ∧ σ3 x = 1 := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl | rfl
      · constructor
        · simp [genT, map_pow, map_mul, hψA, hψB]; decide
        · simp [genT, map_pow, map_mul, h3A, h3B]; decide
      · constructor
        · simp [genU, map_pow, map_mul, hψA, hψB, hψD]; decide
        · simp [genU, map_pow, map_mul, h3A, h3B, h3D]; decide
      · constructor
        · simp [genV, map_pow, map_mul, hψA, hψB, hψD]; decide
        · simp [genV, map_pow, map_mul, h3A, h3B, h3D]; decide
    | one => exact ⟨map_one ψ, map_one σ3⟩
    | mul a b _ _ iha ihb => exact ⟨by rw [map_mul, iha.1, ihb.1, mul_one],
        by rw [map_mul, iha.2, ihb.2, mul_one]⟩
    | inv a _ iha => exact ⟨by rw [map_inv, iha.1, inv_one],
        by rw [map_inv, iha.2, inv_one]⟩
  exact Prod.ext (hall g hkg).1 (hall g hkg).2

private theorem πQ_surjective : Function.Surjective πQ := by
  obtain ⟨_, _, _, _, hψA, hψB, hψC, hψD, h3A, h3B, h3C, h3D⟩ := vals_on_gens
  have hA : genA ∈ G := Subgroup.subset_closure (by simp)
  have hB : genB ∈ G := Subgroup.subset_closure (by simp)
  have hC : genC ∈ G := Subgroup.subset_closure (by simp)
  let a' : G := ⟨genA, hA⟩
  let b' : G := ⟨genB, hB⟩
  let c' : G := ⟨genC, hC⟩
  have hπA : πQ a' = (DihedralGroup.sr 0, 1) := Prod.ext hψA h3A
  have hπB : πQ b' = (DihedralGroup.r 2, Multiplicative.ofAdd 1) := Prod.ext hψB h3B
  have hπC : πQ c' = (DihedralGroup.sr 1, 1) := Prod.ext hψC h3C
  have hAC : πQ (a' * c') = (DihedralGroup.r 1, 1) := by
    rw [map_mul, hπA, hπC]; apply Prod.ext <;> decide
  have hε : πQ (b' * (a' * c') ^ 2) = (1, Multiplicative.ofAdd 1) := by
    rw [map_mul, map_pow, hπB, hAC]; apply Prod.ext <;> decide
  intro ⟨x, e⟩
  have hx : ∃ g : G, πQ g = (x, 1) := by
    cases x with
    | r i =>
      refine ⟨(a' * c') ^ i.val, ?_⟩
      rw [map_pow, hAC]
      fin_cases i <;> apply Prod.ext <;> decide
    | sr i =>
      refine ⟨a' * (a' * c') ^ i.val, ?_⟩
      rw [map_mul, map_pow, hπA, hAC]
      fin_cases i <;> apply Prod.ext <;> decide
  obtain ⟨g, hg⟩ := hx
  fin_cases e
  · exact ⟨g, hg⟩
  · refine ⟨g * (b' * (a' * c') ^ 2), ?_⟩
    rw [map_mul, hg, hε]
    exact Prod.ext (mul_one x) (one_mul _)

private theorem KInG_normal : KInG.Normal :=
  ⟨fun n hn g => G_normalizes_K g.1 g.2 n.1 hn⟩

private theorem K1_subgroupOf_K_normal : (K1.subgroupOf K).Normal :=
  ⟨fun ⟨n, _⟩ hnk ⟨k, hk⟩ => G_normalizes_K1 k (K_le_G hk) n hnk⟩

private theorem G_quot_K_iso [KInG.Normal] :
    KInG.index = 16 ∧
    Nonempty ((G ⧸ KInG) ≃* (DihedralGroup 4 × Multiplicative (ZMod 2))) := by
  let mkQ : G →* (G ⧸ KInG) := QuotientGroup.mk' KInG
  let aQ : G ⧸ KInG := mkQ ⟨genA, Subgroup.subset_closure (by simp)⟩
  let bQ : G ⧸ KInG := mkQ ⟨genB, Subgroup.subset_closure (by simp)⟩
  let cQ : G ⧸ KInG := mkQ ⟨genC, Subgroup.subset_closure (by simp)⟩
  let dQ : G ⧸ KInG := mkQ ⟨genD, Subgroup.subset_closure (by simp)⟩
  have ha2 : aQ * aQ = 1 := by
    rw [← map_mul]; exact (QuotientGroup.eq_one_iff _).mpr (by change genA * genA ∈ K; rw [genA_sq]; exact one_mem K)
  have hb2 : bQ * bQ = 1 := by
    rw [← map_mul]; exact (QuotientGroup.eq_one_iff _).mpr (by change genB * genB ∈ K; rw [genB_sq]; exact one_mem K)
  have hc2 : cQ * cQ = 1 := by
    rw [← map_mul]; exact (QuotientGroup.eq_one_iff _).mpr (by change genC * genC ∈ K; rw [genC_sq]; exact one_mem K)
  have hd_eq : dQ = bQ * cQ := by
    rw [← map_mul]; exact congrArg mkQ (Subtype.ext bcd_rels.1.symm)
  have hbc : bQ * cQ = cQ * bQ := by
    rw [← map_mul, ← map_mul]; congr 1; exact Subtype.ext (bcd_rels.1.trans bcd_rels.2.2.2.1.symm)
  have hab : aQ * bQ = bQ * aQ := by
    have ht : aQ * bQ * aQ * bQ = 1 := by
      rw [← map_mul, ← map_mul, ← map_mul]
      exact (QuotientGroup.eq_one_iff _).mpr (by
        change genA * genB * genA * genB ∈ K
        have : genA * genB * genA * genB = genT := by rw [genT, sq]; simp only [mul_assoc]
        rw [this]; exact Subgroup.subset_closure (by simp))
    calc aQ * bQ = (aQ * bQ * aQ * bQ) * (bQ * aQ) := by
          simp only [mul_assoc]
          rw [← mul_assoc bQ bQ, hb2, one_mul, ha2, mul_one]
      _ = bQ * aQ := by rw [ht, one_mul]
  have hac4 : (aQ * cQ) ^ 4 = 1 := by
    have h4 : (genA * genC) ^ 4 ∈ K := by
      have heq : (genA * genC) ^ 4 = genT * genV * genU⁻¹ * genT := by
        obtain ⟨hbc', hcd', hdb', hcb', hdc', hbd'⟩ := bcd_rels
        have h1 : (genA * genC) * (genA * genC) = liftPair (genD * genA, genA * genD) := by
          calc (genA * genC) * (genA * genC)
              = (genA * liftPair (genA, genD) * genA) * liftPair (genA, genD) := by
                  rw [genC_eq]; simp only [mul_assoc]
            _ = liftPair (genD, genA) * liftPair (genA, genD) := by rw [genA_conj_liftPair]
            _ = liftPair (genD * genA, genA * genD) := liftPair_mul _ _ _ _
        have h3 : (genA * genD) * (genA * genD) = liftPair (genB, genB) := by
          calc (genA * genD) * (genA * genD)
              = (genA * liftPair (1, genB) * genA) * liftPair (1, genB) := by
                  rw [genD_eq]; simp only [mul_assoc]
            _ = liftPair (genB, 1) * liftPair (1, genB) := by rw [genA_conj_liftPair]
            _ = liftPair (genB, genB) := by rw [liftPair_mul, mul_one, one_mul]
        have h4' : (genD * genA) * (genD * genA) = liftPair (genB, genB) := by
          calc (genD * genA) * (genD * genA)
              = genA * ((genA * genD) * (genA * genD)) * genA := by
                  simp only [mul_assoc]; rw [← mul_assoc genA genA, genA_sq, one_mul]
            _ = liftPair (genB, genB) := by rw [h3, genA_conj_liftPair]
        have hleft_w : genC * genA * genT * (genC * genA) = liftPair (genB, genB) := by
          calc genC * genA * genT * (genC * genA)
              = genC * (genA * genT * genA) * (genA * genC * genA) := by
                  simp only [mul_assoc]; rw [← mul_assoc genA genA, genA_sq, one_mul]
            _ = liftPair (genA, genD) * liftPair (genA * genC, genC * genA) *
                  liftPair (genD, genA) := by
                  rw [conj_idents.1, genT_inv_eq, genC_eq, genA_conj_liftPair]
            _ = liftPair (genA * (genA * genC) * genD, genD * (genC * genA) * genA) := by
                  rw [liftPair_mul, liftPair_mul]
            _ = liftPair (genB, genB) := by
                  congr 1; apply Prod.ext
                  · simp only [← mul_assoc, genA_sq, one_mul, hcd']
                  · simp only [mul_assoc, genA_sq, mul_one, hdc']
        have hw : genT * genV * genU⁻¹ * genT = liftPair (liftPair (genB, genB), liftPair (genB, genB)) := by
          calc genT * genV * genU⁻¹ * genT
              = liftPair (genC * genA, genA * genC) * liftPair (genT, 1) *
                  liftPair (1, genT⁻¹) * liftPair (genC * genA, genA * genC) := by
                  rw [genV_eq, genU_inv_eq, genT_eq']
            _ = liftPair (genC * genA * genT * 1 * (genC * genA),
                  genA * genC * 1 * genT⁻¹ * (genA * genC)) := by
                  rw [liftPair_mul, liftPair_mul, liftPair_mul]
            _ = liftPair (genC * genA * genT * (genC * genA),
                  genA * genC * genT⁻¹ * (genA * genC)) := by rw [mul_one, mul_one]
            _ = liftPair (liftPair (genB, genB), liftPair (genB, genB)) := by
                  congr 1; apply Prod.ext
                  · exact hleft_w
                  · calc genA * genC * genT⁻¹ * (genA * genC)
                        = genA * (genC * genA * (genA * genT⁻¹ * genA) * (genC * genA)) * genA := by
                            symm
                            calc genA * (genC * genA * (genA * genT⁻¹ * genA) * (genC * genA)) * genA
                                = genA * (genC * ((genA * genA) * genT⁻¹ * (genA * (genC * (genA * genA))))) := by
                                    simp only [mul_assoc]
                              _ = genA * (genC * (1 * genT⁻¹ * (genA * (genC * 1)))) := by
                                    rw [genA_sq]
                              _ = genA * genC * genT⁻¹ * (genA * genC) := by
                                    rw [one_mul, mul_one]; simp only [mul_assoc]
                      _ = genA * (genC * genA * genT * (genC * genA)) * genA := by
                            have hT : genA * genT⁻¹ * genA = genT := by
                              have := congrArg Inv.inv conj_idents.1
                              rw [mul_assoc]
                              simpa [mul_inv_rev, genA_inv] using this
                            rw [hT]
                      _ = genA * liftPair (genB, genB) * genA := by rw [hleft_w]
                      _ = liftPair (genB, genB) := genA_conj_liftPair genB genB
        calc (genA * genC) ^ 4
            = ((genA * genC) * (genA * genC)) * ((genA * genC) * (genA * genC)) := by
                rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]
          _ = liftPair ((genD * genA) * (genD * genA), (genA * genD) * (genA * genD)) := by
                rw [h1, liftPair_mul]
          _ = liftPair (liftPair (genB, genB), liftPair (genB, genB)) := by rw [h4', h3]
          _ = genT * genV * genU⁻¹ * genT := hw.symm
      rw [heq]
      exact mul_mem (mul_mem (mul_mem (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp)))
        (inv_mem (Subgroup.subset_closure (by simp))))
        (Subgroup.subset_closure (by simp))
    rw [← map_mul, ← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr h4
  -- Every element of G / KInG has the form bQ^e * (aQ * cQ)^i * aQ^s (at most 2*4*2 = 16 elements)!
  let rep : Fin 2 × Fin 4 × Fin 2 → G ⧸ KInG :=
    fun ⟨e, i, s⟩ => bQ ^ e.val * (aQ * cQ) ^ i.val * aQ ^ s.val
  have hmem_rep : ∀ q : G ⧸ KInG, q ∈ Set.range rep := by
    have hmul_a : ∀ p, rep p * aQ ∈ Set.range rep := by
      rintro ⟨e, i, s⟩; fin_cases s
      · exact ⟨(e, i, 1), by simp [rep, mul_assoc]⟩
      · exact ⟨(e, i, 0), by simp [rep, mul_assoc, ha2]⟩
    have hmul_b : ∀ p, rep p * bQ ∈ Set.range rep := by
      rintro ⟨e, i, s⟩
      have hb_comm : ∀ x : Fin 4, (aQ * cQ) ^ x.val * bQ = bQ * (aQ * cQ) ^ x.val := fun x => by
        have h1 : (aQ * cQ) * bQ = bQ * (aQ * cQ) := by
          calc aQ * cQ * bQ = aQ * (bQ * cQ) := by rw [mul_assoc, ← hbc]
            _ = bQ * (aQ * cQ) := by rw [← mul_assoc, hab, mul_assoc]
        exact Commute.pow_left h1 x.val
      have hb_a : aQ ^ s.val * bQ = bQ * aQ ^ s.val := Commute.pow_left hab s.val
      refine ⟨(⟨(e.val + 1) % 2, Nat.mod_lt _ (by omega)⟩, i, s), ?_⟩
      dsimp only [rep]
      symm
      calc bQ ^ e.val * (aQ * cQ) ^ i.val * aQ ^ s.val * bQ
          = bQ ^ e.val * (aQ * cQ) ^ i.val * (aQ ^ s.val * bQ) := by rw [mul_assoc]
        _ = bQ ^ e.val * ((aQ * cQ) ^ i.val * bQ) * aQ ^ s.val := by
              rw [hb_a]; simp only [mul_assoc]
        _ = (bQ ^ e.val * bQ) * (aQ * cQ) ^ i.val * aQ ^ s.val := by
              rw [hb_comm]; simp only [mul_assoc]
        _ = bQ ^ ((e.val + 1) % 2) * (aQ * cQ) ^ i.val * aQ ^ s.val := by
              congr 1; congr 1
              fin_cases e
              · simp
              · simp [hb2]
    have hmul_c : ∀ p, rep p * cQ ∈ Set.range rep := by
      rintro ⟨e, i, s⟩
      have hc_eq : cQ = aQ * (aQ * cQ) := by rw [← mul_assoc, ha2, one_mul]
      have hconj : aQ * (aQ * cQ) * aQ = (aQ * cQ)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        calc aQ * (aQ * cQ) * aQ * (aQ * cQ)
            = (aQ * aQ) * cQ * (aQ * aQ) * cQ := by simp only [mul_assoc]
          _ = cQ * cQ := by rw [ha2, one_mul, mul_one]
          _ = 1 := hc2
      have hconj_pow : ∀ k : ℕ, (aQ * cQ) ^ k * aQ * (aQ * cQ) =
          (aQ * cQ) ^ ((k + 3) % 4) * aQ := fun k => by
        have hstep : (aQ * cQ) ^ k * (aQ * (aQ * cQ) * aQ) * aQ =
            (aQ * cQ) ^ k * (aQ * cQ)⁻¹ * aQ := by rw [hconj]
        have : (aQ * cQ) ^ k * aQ * (aQ * cQ) = (aQ * cQ) ^ k * (aQ * (aQ * cQ) * aQ) * aQ := by
          calc (aQ * cQ) ^ k * aQ * (aQ * cQ)
              = (aQ * cQ) ^ k * aQ * (aQ * cQ) * (aQ * aQ) := by rw [ha2, mul_one]
            _ = (aQ * cQ) ^ k * (aQ * (aQ * cQ) * aQ) * aQ := by simp only [mul_assoc]
        rw [this, hstep]
        have hinv : (aQ * cQ)⁻¹ = (aQ * cQ) ^ 3 := by
          apply inv_eq_of_mul_eq_one_right
          rw [show (aQ * cQ) * (aQ * cQ) ^ 3 = (aQ * cQ) ^ 4 by group, hac4]
        rw [hinv, ← pow_add]
        have hmod : ∀ m : ℕ, (aQ * cQ) ^ m = (aQ * cQ) ^ (m % 4) := fun m => by
          conv_lhs => rw [← Nat.div_add_mod m 4]
          rw [pow_add, pow_mul, hac4, one_pow, one_mul]
        rw [hmod]
      fin_cases s
      · refine ⟨(e, ⟨(i.val + 3) % 4, Nat.mod_lt _ (by omega)⟩, 1), ?_⟩
        dsimp only [rep]
        simp only [pow_zero, mul_one]
        symm
        calc bQ ^ e.val * (aQ * cQ) ^ i.val * cQ
            = bQ ^ e.val * ((aQ * cQ) ^ i.val * aQ * (aQ * cQ)) := by
                have hstep : bQ ^ e.val * (aQ * cQ) ^ i.val * cQ =
                    bQ ^ e.val * (aQ * cQ) ^ i.val * (aQ * (aQ * cQ)) :=
                  congrArg (bQ ^ e.val * (aQ * cQ) ^ i.val * ·) hc_eq
                rw [hstep]; simp only [mul_assoc]
          _ = bQ ^ e.val * (aQ * cQ) ^ ((i.val + 3) % 4) * aQ ^ (1 : Fin 2).val := by
                rw [hconj_pow i.val, mul_assoc]; simp only [Fin.val_one, pow_one]
      · refine ⟨(e, ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩, 0), ?_⟩
        dsimp only [rep]; simp only [pow_one]
        symm
        calc bQ ^ e.val * (aQ * cQ) ^ i.val * aQ * cQ
            = bQ ^ e.val * ((aQ * cQ) ^ i.val * (aQ * cQ)) := by simp only [mul_assoc]
          _ = bQ ^ e.val * (aQ * cQ) ^ (i.val + 1) := by rw [← pow_succ]
          _ = bQ ^ e.val * (aQ * cQ) ^ ((i.val + 1) % 4) * aQ ^ (0 : Fin 2).val := by
                simp only [Fin.val_zero, pow_zero, mul_one]
                congr 1
                conv_lhs => rw [← Nat.div_add_mod (i.val + 1) 4, pow_add, pow_mul, hac4, one_pow, one_mul]
    have hmul_d : ∀ p, rep p * dQ ∈ Set.range rep := by
      intro p; rw [hd_eq, ← mul_assoc]
      obtain ⟨p1, hp1⟩ := hmul_b p
      rw [← hp1]; exact hmul_c p1
    have hmul_gen : ∀ (x : G ⧸ KInG), x ∈ ({aQ, bQ, cQ, dQ} : Set (G ⧸ KInG)) →
        ∀ q ∈ Set.range rep, q * x ∈ Set.range rep := by
      rintro x hx _ ⟨p, rfl⟩
      rcases hx with rfl | rfl | rfl | rfl
      · exact hmul_a p
      · exact hmul_b p
      · exact hmul_c p
      · exact hmul_d p
    have hd2 : dQ * dQ = 1 := by
      rw [← map_mul]; exact (QuotientGroup.eq_one_iff _).mpr (by
        change genD * genD ∈ K; rw [genD_sq]; exact one_mem K)
    have hmul_clos : ∀ y ∈ Subgroup.closure ({aQ, bQ, cQ, dQ} : Set (G ⧸ KInG)),
        (∀ q ∈ Set.range rep, q * y ∈ Set.range rep) ∧
        (∀ q ∈ Set.range rep, q * y⁻¹ ∈ Set.range rep) := by
      intro y hy
      induction hy using Subgroup.closure_induction with
      | mem x hx =>
        have hsinv : x⁻¹ = x := by
          rcases hx with rfl | rfl | rfl | rfl
          · exact inv_eq_of_mul_eq_one_right ha2
          · exact inv_eq_of_mul_eq_one_right hb2
          · exact inv_eq_of_mul_eq_one_right hc2
          · exact inv_eq_of_mul_eq_one_right hd2
        exact ⟨hmul_gen x hx, fun q hq => by simpa [hsinv] using hmul_gen x hx q hq⟩
      | one => exact ⟨fun q hq => by simpa using hq, fun q hq => by simpa using hq⟩
      | mul x y _ _ ihx ihy =>
        exact ⟨fun q hq => by rw [← mul_assoc]; exact ihy.1 _ (ihx.1 _ hq),
               fun q hq => by rw [mul_inv_rev, ← mul_assoc]; exact ihx.2 _ (ihy.2 _ hq)⟩
      | inv x _ ihx =>
        exact ⟨fun q hq => by simpa using ihx.2 q hq,
               fun q hq => by simpa using ihx.1 q hq⟩
    intro q
    obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk_surjective q
    have hmem : mkQ ⟨g, hg⟩ ∈
        Subgroup.closure ({aQ, bQ, cQ, dQ} : Set (G ⧸ KInG)) := by
      induction hg using Subgroup.closure_induction with
      | mem s hs =>
        rcases hs with rfl | rfl | rfl | rfl
        · exact Subgroup.subset_closure (by simp [aQ])
        · exact Subgroup.subset_closure (by simp [bQ])
        · exact Subgroup.subset_closure (by simp [cQ])
        · exact Subgroup.subset_closure (by simp [dQ])
      | one => exact one_mem _
      | mul x y hx hy ihx ihy =>
        change mkQ (⟨x, hx⟩ * ⟨y, hy⟩) ∈ _
        rw [map_mul]; exact mul_mem ihx ihy
      | inv x hx ihx =>
        change mkQ (⟨x, hx⟩⁻¹) ∈ _
        rw [map_inv]; exact inv_mem ihx
    simpa [mkQ] using (hmul_clos _ hmem).1 1 ⟨(0, 0, 0), by simp [rep]⟩
  let φ : (G ⧸ KInG) →* (DihedralGroup 4 × Multiplicative (ZMod 2)) :=
    QuotientGroup.lift KInG πQ K_le_ker_πQ
  have hφ_surj : Function.Surjective φ := fun y =>
    let ⟨g, hg⟩ := πQ_surjective y; ⟨QuotientGroup.mk g, hg⟩
  have hrep_surj : Function.Surjective rep := hmem_rep
  have : Finite (G ⧸ KInG) := Finite.of_surjective rep hrep_surj
  let : Fintype (G ⧸ KInG) := Fintype.ofFinite _
  have hle : Fintype.card (G ⧸ KInG) ≤ 16 := by
    calc Fintype.card (G ⧸ KInG) ≤ Fintype.card (Fin 2 × Fin 4 × Fin 2) :=
          Fintype.card_le_of_surjective rep hrep_surj
      _ = 16 := by decide
  have hge : 16 ≤ Fintype.card (G ⧸ KInG) := by
    calc 16 = Fintype.card (DihedralGroup 4 × Multiplicative (ZMod 2)) := by decide
      _ ≤ Fintype.card (G ⧸ KInG) := Fintype.card_le_of_surjective φ hφ_surj
  have hcard : Fintype.card (G ⧸ KInG) = 16 := le_antisymm hle hge
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hφ_surj, by rw [hcard]; decide⟩
  exact ⟨by rw [Subgroup.index, Nat.card_eq_fintype_card, hcard],
    ⟨MulEquiv.ofBijective φ hbij⟩⟩

private theorem K_quot_K1_iso [(K1.subgroupOf K).Normal] :
    Nonempty ((K ⧸ K1.subgroupOf K) ≃* Multiplicative (ZMod 4)) := by
  -- Map κ : K →* DihedralGroup 4 given by k ↦ ψ (sec0 k), mapping t ↦ r 1, u ↦ 1, v ↦ 1!
  have hK_fix0 : ∀ k ∈ K, k.1 seq0 0 = false := by
    intro k hk
    induction hk using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · rw [genT_eq']; exact (sec_liftPair _ _).1
      · rw [genU_eq]; exact (sec_liftPair _ _).1
      · rw [genV_eq]; exact (sec_liftPair _ _).1
    | one => rfl
    | mul x y _ _ ihx ihy =>
      change (x * y).1 seq0 0 = false
      rw [show (x * y).1 seq0 0 = xor (x.1 seq0 0) (y.1 seq0 0) from treeAut_bit0_xor x (y.1 seq0),
        ihx, ihy]; rfl
    | inv x hx ihx =>
      have := treeAut_bit0_xor x⁻¹ (x.1 seq0)
      have h1 : (x⁻¹ * x).1 seq0 0 = false := by simp [seq0]
      change x⁻¹.1 (x.1 seq0) 0 = false at h1
      rw [this, ihx] at h1
      simpa using h1
  let κ : K →* DihedralGroup 4 :=
    { toFun := fun k => ψ (sec0 k.1)
      map_one' := by
        have h0 : sec0 1 = 1 :=
          (Prod.mk.inj (liftPair_injective (by rw [← stab_eq_liftPair]; exact liftPair_one.symm))).1
        change ψ (sec0 1) = 1
        rw [h0, map_one]
      map_mul' := fun ⟨x, hx⟩ ⟨y, hy⟩ => by
        have h0 := (stab_mul_decomp x y false false (hK_fix0 x hx) (hK_fix0 y hy)).1
        simp only [Bool.false_eq_true, ↓reduceIte] at h0
        change ψ (sec0 (x * y)) = ψ (sec0 x) * ψ (sec0 y)
        rw [h0, map_mul] }
  obtain ⟨hτA, hτB, hτC, hτD, hψA, hψB, hψC, hψD, _, _, _, _⟩ := vals_on_gens
  have hκT : κ ⟨genT, Subgroup.subset_closure (by simp)⟩ = DihedralGroup.r 3 := by
    change ψ (sec0 genT) = _
    rw [genT_eq', (sec_liftPair _ _).2.1, map_mul, hψC, hψA]; decide
  have hκU : κ ⟨genU, Subgroup.subset_closure (by simp)⟩ = 1 := by
    change ψ (sec0 genU) = _
    rw [genU_eq, (sec_liftPair _ _).2.1, map_one]
  have hκV : κ ⟨genV, Subgroup.subset_closure (by simp)⟩ = 1 := by
    change ψ (sec0 genV) = _
    rw [genV_eq, (sec_liftPair _ _).2.1]
    simp [genT, map_pow, map_mul, hψA, hψB]; decide
  have hK1_ker : K1.subgroupOf K ≤ κ.ker := by
    rintro ⟨x, hx⟩ ⟨⟨k₁, k₂⟩, ⟨hk₁, hk₂⟩, rfl⟩
    rw [MonoidHom.mem_ker]
    change ψ (sec0 (liftPair (k₁, k₂))) = 1
    rw [(sec_liftPair k₁ k₂).2.1]
    have hψK : ∀ k ∈ K, ψ k = 1 := by
      intro k hk
      induction hk using Subgroup.closure_induction with
      | mem y hy =>
        rcases hy with rfl | rfl | rfl
        · simp [genT, map_pow, map_mul, hψA, hψB]; decide
        · simp [genU, map_pow, map_mul, hψA, hψB, hψD]; decide
        · simp [genV, map_pow, map_mul, hψA, hψB, hψD]; decide
      | one => exact map_one ψ
      | mul a b _ _ iha ihb => rw [map_mul, iha, ihb, mul_one]
      | inv a _ iha => rw [map_inv, iha, inv_one]
    exact hψK k₁ hk₁
  -- Build explicit bijection Multiplicative (ZMod 4) ≃* K ⧸ K1.subgroupOf K sending n ↦ t^n!
  let mkKQ : K →* (K ⧸ K1.subgroupOf K) := QuotientGroup.mk' (K1.subgroupOf K)
  let tQ : K ⧸ K1.subgroupOf K := mkKQ ⟨genT, Subgroup.subset_closure (by simp)⟩
  have ht4 : tQ ^ 4 = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr genT_pow_four_mem_K1
  let hto : Multiplicative (ZMod 4) →* (K ⧸ K1.subgroupOf K) :=
    { toFun := fun z => tQ ^ (Multiplicative.toAdd z).val
      map_one' := by simp
      map_mul' := fun x y => by
        change tQ ^ ((Multiplicative.toAdd x + Multiplicative.toAdd y).val) =
          tQ ^ (Multiplicative.toAdd x).val * tQ ^ (Multiplicative.toAdd y).val
        rw [← pow_add, ZMod.val_add]
        conv_rhs => rw [← Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) 4,
          pow_add, pow_mul, ht4, one_pow, one_mul] }
  have hto_surj : Function.Surjective hto := by
    intro q
    obtain ⟨⟨k, hk⟩, rfl⟩ := QuotientGroup.mk_surjective q
    have hmem : ∀ x (hx : x ∈ K), mkKQ ⟨x, hx⟩ ∈ Set.range hto := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem y hy =>
        rcases hy with rfl | rfl | rfl
        · exact ⟨Multiplicative.ofAdd 1, by simp [hto, tQ, show (1 : ZMod 4).val = 1 by decide]⟩
        · refine ⟨1, ?_⟩
          rw [map_one]
          exact ((QuotientGroup.eq_one_iff (⟨genU, Subgroup.subset_closure (by simp)⟩ : K)).mpr
            (show genU ∈ K1 from ⟨(1, genT), ⟨one_mem K, Subgroup.subset_closure (by simp)⟩, genU_eq.symm⟩)).symm
        · refine ⟨1, ?_⟩
          rw [map_one]
          exact ((QuotientGroup.eq_one_iff (⟨genV, Subgroup.subset_closure (by simp)⟩ : K)).mpr
            (show genV ∈ K1 from ⟨(genT, 1), ⟨Subgroup.subset_closure (by simp), one_mem K⟩, genV_eq.symm⟩)).symm
      | one => exact ⟨1, map_one hto⟩
      | mul a b ha hb iha ihb =>
        obtain ⟨za, hza⟩ := iha
        obtain ⟨zb, hzb⟩ := ihb
        refine ⟨za * zb, ?_⟩
        rw [map_mul, hza, hzb]; rfl
      | inv a ha iha =>
        obtain ⟨za, hza⟩ := iha
        refine ⟨za⁻¹, ?_⟩
        rw [map_inv, hza]; rfl
    exact hmem k hk
  have hto_inj : Function.Injective hto := by
    let κQ : (K ⧸ K1.subgroupOf K) →* DihedralGroup 4 :=
      QuotientGroup.lift (K1.subgroupOf K) κ hK1_ker
    intro x y hxy
    have h := congrArg κQ hxy
    have hval : ∀ z : Multiplicative (ZMod 4),
        κQ (hto z) = (DihedralGroup.r 3) ^ (Multiplicative.toAdd z).val := fun z => by
      dsimp only [hto, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [map_pow]
      change (κ ⟨genT, Subgroup.subset_closure (by simp)⟩) ^ _ = _
      rw [hκT]
    rw [hval, hval] at h
    apply Multiplicative.toAdd.injective
    generalize Multiplicative.toAdd x = ax at h ⊢
    generalize Multiplicative.toAdd y = ay at h ⊢
    fin_cases ax <;> fin_cases ay <;> first | rfl | exact absurd h (by decide)
  exact ⟨(MulEquiv.ofBijective hto ⟨hto_inj, hto_surj⟩).symm⟩

end PortraitHoms

theorem OMA.solution : type_of% @OMA.S_mo_164203.main := by
  have hK1_le := K1_le_K
  have hKnorm : KInG.Normal := KInG_normal
  obtain ⟨hidx, hGK⟩ := @G_quot_K_iso hKnorm
  have hK1norm : (K1.subgroupOf K).Normal := K1_subgroupOf_K_normal
  have hKK1 := @K_quot_K1_iso hK1norm
  have hK1_iso : Nonempty (K1 ≃* (K × K)) := by
    let f : (K × K) →* K1 :=
      { toFun := fun p => ⟨liftPair (p.1.1, p.2.1), ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩, rfl⟩⟩
        map_one' := Subtype.ext liftPair_one
        map_mul' := fun _ _ => Subtype.ext (liftPair_mul _ _ _ _).symm }
    have hbij : Function.Bijective f := by
      constructor
      · intro ⟨x1, y1⟩ ⟨x2, y2⟩ h
        have hp := Prod.mk.inj (liftPair_injective (congrArg Subtype.val h))
        exact Prod.ext (Subtype.ext hp.1) (Subtype.ext hp.2)
      · rintro ⟨z, ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩⟩
        exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
    exact ⟨(MulEquiv.ofBijective f hbij).symm⟩
  have hK2_le : K2 ≤ K1 := by
    rintro z ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨(x, y), ⟨hK1_le hx, hK1_le hy⟩, rfl⟩
  have hK2_norm : (K2.subgroupOf K).Normal :=
    ⟨fun n hn k => by simpa [Subgroup.mem_subgroupOf] using G_normalizes_K2 k.1 (K_le_G k.2) n.1 hn⟩
  have hK2_iso : Nonempty (K2 ≃* ((K × K) × (K × K))) := by
    obtain ⟨e1⟩ := hK1_iso
    let f : (K1 × K1) →* K2 :=
      { toFun := fun p => ⟨liftPair (p.1.1, p.2.1), ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩, rfl⟩⟩
        map_one' := Subtype.ext liftPair_one
        map_mul' := fun _ _ => Subtype.ext (liftPair_mul _ _ _ _).symm }
    have hbij : Function.Bijective f := by
      constructor
      · intro ⟨x1, y1⟩ ⟨x2, y2⟩ h
        have hp := Prod.mk.inj (liftPair_injective (congrArg Subtype.val h))
        exact Prod.ext (Subtype.ext hp.1) (Subtype.ext hp.2)
      · rintro ⟨z, ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩⟩
        exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
    exact ⟨(MulEquiv.ofBijective f hbij).symm.trans (e1.prodCongr e1)⟩
  exact ⟨K_le_G, hidx, ⟨hKnorm, hGK⟩, hK1_le, ⟨hK1norm, hKK1⟩, hK1_iso, hK2_le, hK2_norm, hK2_iso⟩

