import OMAStatements.S_mo_464562
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open OMA.S_mo_464562

theorem OMA.solution : type_of% @OMA.S_mo_464562.main := by
  intro k _ a b
  let eval {m : ℕ} (pts : Fin m → (k × k) × (k × k)) :
      (Fin (a + 1) × Fin (b + 1) → k) →ₗ[k] (Fin m → k) :=
    { toFun := fun c r =>
        ∑ p : Fin (a + 1) × Fin (b + 1),
          c p * (pts r).1.1 ^ (a - p.1.val) * (pts r).1.2 ^ p.1.val *
            (pts r).2.1 ^ (b - p.2.val) * (pts r).2.2 ^ p.2.val
      map_add' := by
        intro c d
        funext r
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro s c
        funext r
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }
  refine ⟨?_, ?_, ?_⟩
  · intro pts
    change Function.Surjective (eval pts) ↔ ∀ c, eval pts c = 0 → c = 0
    have hdim : Module.finrank k (Fin (a + 1) × Fin (b + 1) → k) =
        Module.finrank k (Fin ((a + 1) * (b + 1)) → k) := by
      simp [Module.finrank_fintype_fun_eq_card]
    rw [← LinearMap.ker_eq_bot', LinearMap.ker_eq_bot]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).symm
  · intro m hm pts
    change ∃ c, c ≠ 0 ∧ eval pts c = 0
    by_contra h
    have hinj : Function.Injective (eval pts) := LinearMap.ker_eq_bot.mp
      (LinearMap.ker_eq_bot'.mpr fun c hc => by
        by_contra hne
        exact h ⟨c, hne, hc⟩)
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at hle
    exact (Nat.not_le_of_gt hm) hle
  · rintro rfl rfl pts
    change (∀ c : Fin 2 × Fin 1 → k,
      (fun r : Fin 2 => ∑ p : Fin 2 × Fin 1,
        c p * (pts r).1.1 ^ (1 - p.1.val) * (pts r).1.2 ^ p.1.val *
          (pts r).2.1 ^ (0 - p.2.val) * (pts r).2.2 ^ p.2.val) = 0 → c = 0) ↔ _
    have heval (c : Fin 2 × Fin 1 → k) (r : Fin 2) :
        (∑ p : Fin 2 × Fin 1,
          c p * (pts r).1.1 ^ (1 - p.1.val) * (pts r).1.2 ^ p.1.val *
            (pts r).2.1 ^ (0 - p.2.val) * (pts r).2.2 ^ p.2.val) =
          c (0, 0) * (pts r).1.1 + c (1, 0) * (pts r).1.2 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      norm_num [Fin.sum_univ_one]
    simp only [funext_iff, Pi.zero_apply, heval]
    let A := (pts 0).1.1
    let B := (pts 0).1.2
    let C := (pts 1).1.1
    let D := (pts 1).1.2
    change (∀ c : Fin 2 × Fin 1 → k,
      (∀ r, c (0, 0) * (pts r).1.1 + c (1, 0) * (pts r).1.2 = 0) →
        ∀ p, c p = 0) ↔ A * D - B * C ≠ 0
    constructor
    · intro h hd
      have hz (u v : k) (h₀ : u * A + v * B = 0) (h₁ : u * C + v * D = 0) :
          u = 0 ∧ v = 0 := by
        let c : Fin 2 × Fin 1 → k := fun p => if p.1 = 0 then u else v
        have h0 : c (0, 0) = u := by simp [c]
        have h1 : c (1, 0) = v := by simp [c]
        have hc := h c (by
          intro r
          rw [h0, h1]
          fin_cases r
          · exact h₀
          · exact h₁)
        exact ⟨h0 ▸ hc (0, 0), h1 ▸ hc (1, 0)⟩
      have hab := hz B (-A) (by ring) (by linear_combination -hd)
      have ha : A = 0 := neg_eq_zero.mp hab.2
      have hcd := hz D (-C) (by simp [ha, hab.1]) (by ring)
      have hc : C = 0 := neg_eq_zero.mp hcd.2
      have hone := hz 1 0 (by simp [ha]) (by simp [hc])
      exact one_ne_zero hone.1
    · intro hd c h p
      have h₀ : c (0, 0) * A + c (1, 0) * B = 0 := h 0
      have h₁ : c (0, 0) * C + c (1, 0) * D = 0 := h 1
      have hu : c (0, 0) * (A * D - B * C) = 0 := by
        linear_combination D * h₀ - B * h₁
      have hv : c (1, 0) * (A * D - B * C) = 0 := by
        linear_combination A * h₁ - C * h₀
      obtain ⟨i, j⟩ := p
      fin_cases j
      fin_cases i
      · exact (mul_eq_zero.mp hu).resolve_right hd
      · exact (mul_eq_zero.mp hv).resolve_right hd
