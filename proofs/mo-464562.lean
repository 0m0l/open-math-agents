import OMAStatements.S_mo_464562
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

private def evalBihomLM (k : Type) [Field k] (a b m : ℕ)
    (pts : Fin m → (k × k) × (k × k)) :
    (Fin (a + 1) × Fin (b + 1) → k) →ₗ[k] (Fin m → k) where
  toFun c r :=
    ∑ p : Fin (a + 1) × Fin (b + 1),
      c p * (pts r).1.1 ^ (a - p.1.val) * (pts r).1.2 ^ p.1.val *
        (pts r).2.1 ^ (b - p.2.val) * (pts r).2.2 ^ p.2.val
  map_add' c₁ c₂ := by
    funext r
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' s c := by
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    ring

theorem OMA.solution : type_of% @OMA.S_mo_464562.main := by
  intro k _ a b
  dsimp only
  have hfin_dom : Module.finrank k (Fin (a + 1) × Fin (b + 1) → k) = (a + 1) * (b + 1) := by
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  refine ⟨?_, ?_, ?_⟩
  · intro pts
    let L := evalBihomLM k a b ((a + 1) * (b + 1)) pts
    have hfin_eq : Module.finrank k (Fin (a + 1) × Fin (b + 1) → k) =
        Module.finrank k (Fin ((a + 1) * (b + 1)) → k) := by
      rw [hfin_dom, Module.finrank_pi, Fintype.card_fin]
    have hiff : Function.Injective L ↔ Function.Surjective L :=
      LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq
    change Function.Surjective L ↔ ∀ c, L c = 0 → c = 0
    rw [← hiff, injective_iff_map_eq_zero]
  · intro m hm pts
    let L := evalBihomLM k a b m pts
    have hlt : Module.finrank k (Fin m → k) < Module.finrank k (Fin (a + 1) × Fin (b + 1) → k) := by
      rw [hfin_dom, Module.finrank_pi, Fintype.card_fin]
      exact hm
    have hnotinj : ¬ Function.Injective L := fun hinj => by
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      omega
    rw [injective_iff_map_eq_zero] at hnotinj
    push Not at hnotinj
    obtain ⟨c, hc0, hcne⟩ := hnotinj
    exact ⟨c, hcne, hc0⟩
  · rintro rfl rfl pts
    have heval : ∀ (c : Fin 2 × Fin 1 → k) (r : Fin 2),
        (∑ p : Fin 2 × Fin 1,
          c p * (pts r).1.1 ^ (1 - p.1.val) * (pts r).1.2 ^ p.1.val *
            (pts r).2.1 ^ (0 - p.2.val) * (pts r).2.2 ^ p.2.val) =
        c (0, 0) * (pts r).1.1 + c (1, 0) * (pts r).1.2 := by
      intro c r
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      simp [Fin.sum_univ_one]
    constructor
    · intro htriv hdet
      by_cases h0 : (pts 0).1.1 = 0 ∧ (pts 0).1.2 = 0
      · by_cases h1 : (pts 1).1.1 = 0 ∧ (pts 1).1.2 = 0
        · let c : Fin 2 × Fin 1 → k := fun p => if p = (0, 0) then 1 else 0
          have hc0 : (fun r => ∑ p : Fin 2 × Fin 1,
              c p * (pts r).1.1 ^ (1 - p.1.val) * (pts r).1.2 ^ p.1.val *
                (pts r).2.1 ^ (0 - p.2.val) * (pts r).2.2 ^ p.2.val) = 0 := by
            funext r
            rw [heval]
            fin_cases r <;> simp [h0.1, h0.2, h1.1, h1.2]
          have := congrFun (htriv c hc0) (0, 0)
          simp [c] at this
        · let c : Fin 2 × Fin 1 → k :=
            fun p => if p = (0, 0) then (pts 1).1.2 else -(pts 1).1.1
          have hc0 : (fun r => ∑ p : Fin 2 × Fin 1,
              c p * (pts r).1.1 ^ (1 - p.1.val) * (pts r).1.2 ^ p.1.val *
                (pts r).2.1 ^ (0 - p.2.val) * (pts r).2.2 ^ p.2.val) = 0 := by
            funext r
            rw [heval]
            fin_cases r
            · simp [h0.1, h0.2]
            · simp [c]; ring
          have hc := htriv c hc0
          have h1a := congrFun hc (0, 0)
          have h1b := congrFun hc (1, 0)
          simp [c] at h1a h1b
          exact h1 ⟨h1b, h1a⟩
      · let c : Fin 2 × Fin 1 → k :=
          fun p => if p = (0, 0) then (pts 0).1.2 else -(pts 0).1.1
        have hc0 : (fun r => ∑ p : Fin 2 × Fin 1,
            c p * (pts r).1.1 ^ (1 - p.1.val) * (pts r).1.2 ^ p.1.val *
              (pts r).2.1 ^ (0 - p.2.val) * (pts r).2.2 ^ p.2.val) = 0 := by
          funext r
          rw [heval]
          fin_cases r
          · simp [c]; ring
          · simp only [c]
            change (pts 0).1.2 * (pts 1).1.1 + -(pts 0).1.1 * (pts 1).1.2 = 0
            have : (pts 0).1.2 * (pts 1).1.1 + -(pts 0).1.1 * (pts 1).1.2 =
                -((pts 0).1.1 * (pts 1).1.2 - (pts 0).1.2 * (pts 1).1.1) := by ring
            rw [this, hdet, neg_zero]
        have hc := htriv c hc0
        have h0a := congrFun hc (0, 0)
        have h0b := congrFun hc (1, 0)
        simp [c] at h0a h0b
        exact h0 ⟨h0b, h0a⟩
    · intro hdet c hc
      have h0 : c (0, 0) * (pts 0).1.1 + c (1, 0) * (pts 0).1.2 = 0 := by
        have := congrFun hc 0
        rwa [heval] at this
      have h1 : c (0, 0) * (pts 1).1.1 + c (1, 0) * (pts 1).1.2 = 0 := by
        have := congrFun hc 1
        rwa [heval] at this
      have hc00 : c (0, 0) * ((pts 0).1.1 * (pts 1).1.2 - (pts 0).1.2 * (pts 1).1.1) = 0 := by
        calc
          c (0, 0) * ((pts 0).1.1 * (pts 1).1.2 - (pts 0).1.2 * (pts 1).1.1)
              = (c (0, 0) * (pts 0).1.1 + c (1, 0) * (pts 0).1.2) * (pts 1).1.2 -
                (c (0, 0) * (pts 1).1.1 + c (1, 0) * (pts 1).1.2) * (pts 0).1.2 := by ring
          _ = 0 * (pts 1).1.2 - 0 * (pts 0).1.2 := by rw [h0, h1]
          _ = 0 := by ring
      have hc10 : c (1, 0) * ((pts 0).1.1 * (pts 1).1.2 - (pts 0).1.2 * (pts 1).1.1) = 0 := by
        calc
          c (1, 0) * ((pts 0).1.1 * (pts 1).1.2 - (pts 0).1.2 * (pts 1).1.1)
              = (c (0, 0) * (pts 1).1.1 + c (1, 0) * (pts 1).1.2) * (pts 0).1.1 -
                (c (0, 0) * (pts 0).1.1 + c (1, 0) * (pts 0).1.2) * (pts 1).1.1 := by ring
          _ = 0 * (pts 0).1.1 - 0 * (pts 1).1.1 := by rw [h0, h1]
          _ = 0 := by ring
      have h00 : c (0, 0) = 0 := (mul_eq_zero.mp hc00).resolve_right hdet
      have h10 : c (1, 0) = 0 := (mul_eq_zero.mp hc10).resolve_right hdet
      funext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> assumption
