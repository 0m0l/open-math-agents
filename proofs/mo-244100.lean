import OMAStatements.S_mo_244100
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open OMA.S_mo_244100

namespace OMA.P_mo_244100

private lemma orderEmbOfFin_univ_two (k : Fin 2) :
    (Finset.univ : Finset (Fin 2)).orderEmbOfFin (by decide : (Finset.univ : Finset (Fin 2)).card = 2) k = k := by
  let e := (Finset.univ : Finset (Fin 2)).orderEmbOfFin (by decide : (Finset.univ : Finset (Fin 2)).card = 2)
  have hlt : (e 0).val < (e 1).val := e.strictMono (by decide : (0 : Fin 2) < 1)
  have h0lt : (e 0).val < 2 := (e 0).isLt
  have h1lt : (e 1).val < 2 := (e 1).isLt
  have h0 : (e 0).val = 0 := by omega
  have h1 : (e 1).val = 1 := by omega
  change e k = k
  fin_cases k <;> ext <;> assumption

private lemma orderEmbOfFin_singleton {n : ℕ} (a : Fin n) :
    ({a} : Finset (Fin n)).orderEmbOfFin (Finset.card_singleton a) 0 = a :=
  Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({a} : Finset (Fin n)) (Finset.card_singleton a) 0)

private lemma quantumMinorFree_univ_two :
    quantumMinorFree 1 (Finset.univ : Finset (Fin 2)) Finset.univ rfl =
      FreeAlgebra.ι ℂ (0, 0) * FreeAlgebra.ι ℂ (1, 1) -
        FreeAlgebra.ι ℂ (1, 0) * FreeAlgebra.ι ℂ (0, 1) := by
  unfold quantumMinorFree
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hlen1 : permLength (1 : Equiv.Perm (Fin 2)) = 0 := by decide
  have hlen2 : permLength (Equiv.swap (0 : Fin 2) 1) = 1 := by decide
  change (∑ π : Equiv.Perm (Fin 2), ((-(1 : ℝ) : ℂ) ^ permLength π) •
    (List.ofFn fun k : Fin 2 => FreeAlgebra.ι ℂ
      ((Finset.univ : Finset (Fin 2)).orderEmbOfFin
        (by decide : (Finset.univ : Finset (Fin 2)).card = 2) (π k),
       (Finset.univ : Finset (Fin 2)).orderEmbOfFin
        (by decide : (Finset.univ : Finset (Fin 2)).card = 2) k)).prod) = _
  rw [hperm, Finset.sum_pair hne, hlen1, hlen2]
  simp [orderEmbOfFin_univ_two, sub_eq_add_neg]

private lemma quantumMinorFree_singleton (a b : Fin 2) :
    quantumMinorFree 1 ({a} : Finset (Fin 2)) {b} rfl = FreeAlgebra.ι ℂ (b, a) := by
  unfold quantumMinorFree
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by decide
  have hlen : permLength (1 : Equiv.Perm (Fin 1)) = 0 := by decide
  change (∑ π : Equiv.Perm (Fin 1), ((-(1 : ℝ) : ℂ) ^ permLength π) •
    (List.ofFn fun k : Fin 1 => FreeAlgebra.ι ℂ
      (({b} : Finset (Fin 2)).orderEmbOfFin (Finset.card_singleton b) (π k),
       ({a} : Finset (Fin 2)).orderEmbOfFin (Finset.card_singleton a) k)).prod) = _
  rw [hperm, Finset.sum_singleton, hlen]
  simp

end OMA.P_mo_244100

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_244100.main) := by
  intro hmain
  let x00 : Oq 2 1 := gen 2 1 0 0
  let x01 : Oq 2 1 := gen 2 1 0 1
  let x10 : Oq 2 1 := gen 2 1 1 0
  let x11 : Oq 2 1 := gen 2 1 1 1
  have hnm : ∀ a b : Oq 2 1, -a * b = -(a * b) := fun a b => neg_mul a b
  have hmn : ∀ a b : Oq 2 1, a * -b = -(a * b) := fun a b => mul_neg a b
  have hnmn : ∀ a b : Oq 2 1, -a * -b = a * b := fun a b => neg_mul_neg a b
  have hab : x00 * x01 = x01 * x00 := by
    simpa [x00, x01, gen] using RingQuot.mkAlgHom_rel ℂ
      (FRTRel.row (n := 2) (q := 1) (i := 0) (by decide : (0 : Fin 2) < 1))
  have hcd : x10 * x11 = x11 * x10 := by
    simpa [x10, x11, gen] using RingQuot.mkAlgHom_rel ℂ
      (FRTRel.row (n := 2) (q := 1) (i := 1) (by decide : (0 : Fin 2) < 1))
  have hac : x00 * x10 = x10 * x00 := by
    simpa [x00, x10, gen] using RingQuot.mkAlgHom_rel ℂ
      (FRTRel.col (n := 2) (q := 1) (j := 0) (by decide : (0 : Fin 2) < 1))
  have hbd : x01 * x11 = x11 * x01 := by
    simpa [x01, x11, gen] using RingQuot.mkAlgHom_rel ℂ
      (FRTRel.col (n := 2) (q := 1) (j := 1) (by decide : (0 : Fin 2) < 1))
  have hbc : x01 * x10 = x10 * x01 := by
    simpa [x01, x10, gen] using RingQuot.mkAlgHom_rel ℂ
      (FRTRel.antidiag (n := 2) (q := 1) (by decide : (0 : Fin 2) < 1) (by decide : (0 : Fin 2) < 1))
  have had : x00 * x11 = x11 * x00 := by
    have h := RingQuot.mkAlgHom_rel ℂ
      (FRTRel.diag (n := 2) (q := 1) (by decide : (0 : Fin 2) < 1) (by decide : (0 : Fin 2) < 1))
    simp only [map_sub, map_mul, Complex.ofReal_one, inv_one, sub_self, zero_smul] at h
    exact sub_eq_zero.mp (by simpa [x00, x11, gen] using h)
  have hdet : x00 * x11 - x10 * x01 = 1 := by
    have h := RingQuot.mkAlgHom_rel ℂ (FRTRel.det_one (n := 2) (q := 1))
    rw [OMA.P_mo_244100.quantumMinorFree_univ_two, map_sub, map_mul, map_mul, map_one] at h
    exact h
  let Sgen : Fin 2 × Fin 2 → (Oq 2 1)ᵐᵒᵖ := fun p => match p with
    | (0, 0) => MulOpposite.op x11
    | (0, 1) => MulOpposite.op (-x01)
    | (1, 0) => MulOpposite.op (-x10)
    | (1, 1) => MulOpposite.op x00
  let Sfree : FreeAlgebra ℂ (Fin 2 × Fin 2) →ₐ[ℂ] (Oq 2 1)ᵐᵒᵖ := FreeAlgebra.lift ℂ Sgen
  have hSrel : ∀ ⦃u v⦄, FRTRel 2 1 u v → Sfree u = Sfree v := by
    intro u v hrel
    apply MulOpposite.unop_inj.mp
    cases hrel with
    | @row i j l hjl =>
      fin_cases i <;> fin_cases j <;> fin_cases l <;> (try contradiction) <;>
        · simp [Sfree, Sgen]
          first | rw [hnm, hmn, hbd] | rw [hmn, hnm, hac]
    | @col i k j hik =>
      fin_cases i <;> fin_cases k <;> fin_cases j <;> (try contradiction) <;>
        · simp [Sfree, Sgen]
          first | rw [hnm, hmn, hcd] | rw [hmn, hnm, hab]
    | @antidiag i k j l hik hjl =>
      fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;> (try contradiction) <;>
        · simp [Sfree, Sgen]
          rw [hnmn, hnmn, hbc]
    | @diag i k j l hik hjl =>
      fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;> (try contradiction) <;>
        · simp [Sfree, Sgen]
          try rw [had]
          rw [sub_self]
    | det_one =>
      rw [OMA.P_mo_244100.quantumMinorFree_univ_two]
      simp [Sfree, Sgen]
      rw [hnmn, hbc, hdet]
  let Salg : Oq 2 1 →ₐ[ℂ] (Oq 2 1)ᵐᵒᵖ := RingQuot.liftAlgHom ℂ ⟨Sfree, hSrel⟩
  let S : Oq 2 1 →ₗ[ℂ] Oq 2 1 :=
    { toFun := fun a => (Salg a).unop
      map_add' := fun a b => by simp [map_add]
      map_smul' := fun c a => by simp [map_smul] }
  have hSgen : ∀ i j : Fin 2, S (gen 2 1 i j) = (Sgen (i, j)).unop := fun i j => by
    change (Salg (RingQuot.mkAlgHom ℂ (FRTRel 2 1) (FreeAlgebra.ι ℂ (i, j)))).unop = _
    dsimp only [Salg]
    erw [RingQuot.liftAlgHom_mkAlgHom_apply]
    simp [Sfree]
  have hS_one : S 1 = 1 := by simp [S]
  have hS_mul : ∀ a b, S (a * b) = S b * S a := fun a b => by simp [S, map_mul]
  have hS_left : ∀ i j : Fin 2, ∑ k : Fin 2, S (gen 2 1 i k) * gen 2 1 k j = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.sum_univ_two, hSgen, Sgen, MulOpposite.unop_op]
    · change x11 * x00 + -x01 * x10 = 1
      rw [← had, hnm, ← sub_eq_add_neg, hbc, hdet]
    · change x11 * x01 + -x01 * x11 = 0
      rw [← hbd, hnm, add_neg_cancel]
    · change -x10 * x00 + x00 * x10 = 0
      rw [hac, hnm, neg_add_cancel]
    · change -x10 * x01 + x00 * x11 = 1
      rw [hnm, add_comm, ← sub_eq_add_neg, hdet]
  have hS_right : ∀ i j : Fin 2, ∑ k : Fin 2, gen 2 1 i k * S (gen 2 1 k j) = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.sum_univ_two, hSgen, Sgen, MulOpposite.unop_op]
    · change x00 * x11 + x01 * -x10 = 1
      rw [hmn, ← sub_eq_add_neg, hbc, hdet]
    · change x00 * -x01 + x01 * x00 = 0
      rw [hmn, hab, neg_add_cancel]
    · change x10 * x11 + x11 * -x10 = 0
      rw [hmn, hcd, add_neg_cancel]
    · change x10 * -x01 + x11 * x00 = 1
      rw [hmn, add_comm, ← sub_eq_add_neg, ← had, hdet]
  have hclaim := hmain 2 le_rfl 1 one_pos S hS_one hS_mul hS_left hS_right {0} {1} rfl
  have hminor : quantumMinor 2 1 {0} {1} rfl = x10 := by
    unfold quantumMinor
    rw [OMA.P_mo_244100.quantumMinorFree_singleton]
    rfl
  have hminor_c : quantumMinor 2 1 ({1} : Finset (Fin 2))ᶜ ({0} : Finset (Fin 2))ᶜ (by decide) = x10 := by
    have hq : quantumMinor 2 1 ({1} : Finset (Fin 2))ᶜ ({0} : Finset (Fin 2))ᶜ (by decide) =
        quantumMinor 2 1 {0} {1} rfl := by
      unfold quantumMinor
      congr 2 <;> decide
    exact hq.trans hminor
  rw [hminor, hminor_c, hSgen 1 0] at hclaim
  change -x10 = x10 at hclaim
  let evGen : Fin 2 × Fin 2 → ℂ := fun p => match p with
    | (0, 0) => 0
    | (0, 1) => -1
    | (1, 0) => 1
    | (1, 1) => 0
  let evFree : FreeAlgebra ℂ (Fin 2 × Fin 2) →ₐ[ℂ] ℂ := FreeAlgebra.lift ℂ evGen
  have hevRel : ∀ ⦃u v⦄, FRTRel 2 1 u v → evFree u = evFree v := by
    intro u v hrel
    cases hrel with
    | @row i j l hjl =>
      fin_cases i <;> fin_cases j <;> fin_cases l <;> (try contradiction) <;> simp [evFree, evGen]
    | @col i k j hik =>
      fin_cases i <;> fin_cases k <;> fin_cases j <;> (try contradiction) <;> simp [evFree, evGen]
    | @antidiag i k j l hik hjl =>
      fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;> (try contradiction) <;> simp [evFree, evGen]
    | @diag i k j l hik hjl =>
      fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;> (try contradiction) <;> simp [evFree, evGen]
    | det_one =>
      rw [OMA.P_mo_244100.quantumMinorFree_univ_two]
      simp [evFree, evGen]
  let ev : Oq 2 1 →ₐ[ℂ] ℂ := RingQuot.liftAlgHom ℂ ⟨evFree, hevRel⟩
  have hev_x10 : ev x10 = 1 := by
    change ev (RingQuot.mkAlgHom ℂ (FRTRel 2 1) (FreeAlgebra.ι ℂ (1, 0))) = 1
    dsimp only [ev]
    erw [RingQuot.liftAlgHom_mkAlgHom_apply]
    simp [evFree, evGen]
  have hcontra := congrArg ev hclaim
  erw [map_neg, hev_x10] at hcontra
  norm_num at hcontra
