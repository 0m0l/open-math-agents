import OMAReductions.R_arxiv_2110_02175_R1

-- Step arxiv-2110.02175.R1.H1: Attainment of (2t-1)!! (2k-2t-1)!! for set-wise t-intersecting matchings
-- Credit: @PhantasticUniverse

namespace Arxiv211002175R1H1

open OMA.S_arxiv_2110_02175

private noncomputable def PM (α : Type*) [Fintype α] [DecidableEq α] : Finset (Equiv.Perm α) := by
  classical
  exact Finset.univ.filter fun σ : Equiv.Perm α => σ * σ = 1 ∧ ∀ x, σ x ≠ x

private lemma mem_PM {α : Type*} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α} :
    σ ∈ PM α ↔ σ * σ = 1 ∧ ∀ x, σ x ≠ x := by
  classical
  simp [PM]

private lemma doubleFactorial_two_mul_succ (m : ℕ) :
    Nat.doubleFactorial (2 * (m + 1) - 1) = (2 * m + 1) * Nat.doubleFactorial (2 * m - 1) := by
  cases m with
  | zero => rfl
  | succ m' =>
    change Nat.doubleFactorial (2 * m' + 1 + 2) = (2 * (m' + 1) + 1) * Nat.doubleFactorial (2 * m' + 1)
    rw [Nat.doubleFactorial_add_two]
    ring

private lemma card_PM : ∀ (m : ℕ) (α : Type*) [Fintype α] [DecidableEq α],
    Fintype.card α = 2 * m → (PM α).card = Nat.doubleFactorial (2 * m - 1) := by
  intro m
  induction m with
  | zero =>
    intro α _ _ hcard
    classical
    haveI : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
    have heq : PM α = {1} := by
      ext σ
      simp only [PM, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; ext x; exact isEmptyElim x
      · rintro rfl; exact ⟨mul_one 1, fun x => isEmptyElim x⟩
    rw [heq, Finset.card_singleton]; rfl
  | succ m ih =>
    intro α _ _ hcard
    classical
    have hpos : 0 < Fintype.card α := by omega
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp hpos
    have hfiber : (PM α).card =
        ∑ b ∈ (Finset.univ : Finset α).erase a, ((PM α).filter fun σ => σ a = b).card := by
      refine Finset.card_eq_sum_card_fiberwise fun σ hσ => ?_
      exact Finset.mem_erase.mpr ⟨(mem_PM.mp hσ).2 a, Finset.mem_univ _⟩
    have hfiber_card : ∀ b ∈ (Finset.univ : Finset α).erase a,
        ((PM α).filter fun σ => σ a = b).card = Nat.doubleFactorial (2 * m - 1) := by
      intro b hb
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      let β := {x : α // x ≠ a ∧ x ≠ b}
      have hβ_card : Fintype.card β = 2 * m := by
        have h1 : Fintype.card β = ((Finset.univ : Finset α).erase a |>.erase b).card := by
          rw [Fintype.card_subtype]
          congr 1; ext x; simp [and_comm]
        rw [h1, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, hcard]
        omega
      rw [← ih β hβ_card]
      refine Finset.card_bij
        (fun σ hσ =>
          have hσ' : σ * σ = 1 ∧ ∀ x, σ x ≠ x := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
          have hσa : σ a = b := (Finset.mem_filter.mp hσ).2
          have hσb : σ b = a := by
            have := congrArg (fun p : Equiv.Perm α => p a) hσ'.1
            simpa [Equiv.Perm.mul_apply, hσa] using this
          have hmaps : ∀ x : β, σ x.1 ≠ a ∧ σ x.1 ≠ b := by
            intro x
            refine ⟨fun h => x.2.2 (σ.injective (h.trans hσb.symm)),
              fun h => x.2.1 (σ.injective (h.trans hσa.symm))⟩
          have hinv : ∀ x : β, σ (σ x.1) = x.1 := fun x => by
            have := congrArg (fun p : Equiv.Perm α => p x.1) hσ'.1
            simpa [Equiv.Perm.mul_apply] using this
          { toFun := fun x => ⟨σ x.1, hmaps x⟩
            invFun := fun x => ⟨σ x.1, hmaps x⟩
            left_inv := fun x => Subtype.ext (hinv x)
            right_inv := fun x => Subtype.ext (hinv x) })
        ?_ ?_ ?_
      · intro σ hσ
        have hσ' : σ * σ = 1 ∧ ∀ x, σ x ≠ x := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
        simp only [PM, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, fun x h => hσ'.2 x.1 (congrArg Subtype.val h)⟩
        ext x
        have := congrArg (fun p : Equiv.Perm α => p x.1) hσ'.1
        simpa [Equiv.Perm.mul_apply] using this
      · intro σ₁ hσ₁ σ₂ hσ₂ heq
        have h1a : σ₁ a = b := (Finset.mem_filter.mp hσ₁).2
        have h2a : σ₂ a = b := (Finset.mem_filter.mp hσ₂).2
        have h1' := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ₁).1).2.1
        have h2' := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ₂).1).2.1
        have h1b : σ₁ b = a := by
          have := congrArg (fun p : Equiv.Perm α => p a) h1'; simpa [Equiv.Perm.mul_apply, h1a] using this
        have h2b : σ₂ b = a := by
          have := congrArg (fun p : Equiv.Perm α => p a) h2'; simpa [Equiv.Perm.mul_apply, h2a] using this
        ext x
        by_cases hxa : x = a
        · rw [hxa, h1a, h2a]
        · by_cases hxb : x = b
          · rw [hxb, h1b, h2b]
          · have h := congrArg (fun p : Equiv.Perm β => (p ⟨x, hxa, hxb⟩).1) heq
            exact h
      · intro τ hτ
        simp only [PM, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
        have hτinv : ∀ x : β, τ (τ x) = x := fun x => by
          have := congrArg (fun p : Equiv.Perm β => p x) hτ.1
          simpa [Equiv.Perm.mul_apply] using this
        let f : α → α := fun x =>
          if hxa : x = a then b
          else if hxb : x = b then a
          else (τ ⟨x, hxa, hxb⟩).1
        have hf_inv : ∀ x : α, f (f x) = x := by
          intro x
          by_cases hxa : x = a
          · subst hxa; simp [f, hba]
          · by_cases hxb : x = b
            · subst hxb; simp [f, hba]
            · have hmem := (τ ⟨x, hxa, hxb⟩).2
              simp only [f, hxa, hxb, ↓reduceDIte, hmem.1, hmem.2]
              exact congrArg Subtype.val (hτinv ⟨x, hxa, hxb⟩)
        let σ : Equiv.Perm α := ⟨f, f, hf_inv, hf_inv⟩
        refine ⟨σ, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨mem_PM.mpr ⟨?_, fun x => ?_⟩, ?_⟩
          · ext x; exact hf_inv x
          · dsimp only [σ, Equiv.coe_fn_mk, f]
            by_cases hxa : x = a
            · subst hxa; simp [hba]
            · by_cases hxb : x = b
              · subst hxb; simp only [hxa, ↓reduceDIte]; exact fun h => hxa h.symm
              · simp only [hxa, hxb, ↓reduceDIte]
                intro h
                exact hτ.2 ⟨x, hxa, hxb⟩ (Subtype.ext h)
          · simp [σ, f]
        · ext ⟨x, hxa, hxb⟩
          simp [σ, f, hxa, hxb]
    rw [hfiber, Finset.sum_congr rfl hfiber_card, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard, smul_eq_mul,
      doubleFactorial_two_mul_succ, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]

private theorem solve_H1 : OMA.R_arxiv_2110_02175_R1.H1 := by
  classical
  intro t k ht hk
  let S : Finset (Fin (2 * k)) := Finset.univ.filter fun x : Fin (2 * k) => x.1 < 2 * t
  have hS_card : S.card = 2 * t := by
    have hbij : S.card = (Finset.range (2 * t)).card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      · intro x₁ _ x₂ _ h; exact Fin.ext h
      · intro a ha; rw [Finset.mem_range] at ha
        exact ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hSc_card : Sᶜ.card = 2 * (k - t) := by
    rw [Finset.card_compl, Fintype.card_fin, hS_card]; omega
  let F : Finset (Equiv.Perm (Fin (2 * k))) :=
    (PM (Fin (2 * k))).filter fun σ => ∀ x ∈ S, σ x ∈ S
  refine ⟨F, ?_, ?_, ?_⟩
  · intro σ hσ
    exact mem_PM.mp (Finset.mem_filter.mp hσ).1
  · intro σ hσ τ hτ
    exact ⟨S, hS_card, (Finset.mem_filter.mp hσ).2, (Finset.mem_filter.mp hτ).2⟩
  · have hbij : F.card = (PM (↥S) ×ˢ PM (↥(Sᶜ : Finset (Fin (2 * k))))).card := by
      refine Finset.card_bij
        (fun σ hσ =>
          have hσ' : σ * σ = 1 ∧ ∀ x, σ x ≠ x := mem_PM.mp (Finset.mem_filter.mp hσ).1
          have hσS : ∀ x ∈ S, σ x ∈ S := (Finset.mem_filter.mp hσ).2
          have hinv : ∀ x, σ (σ x) = x := fun x => by
            have := congrArg (fun p : Equiv.Perm _ => p x) hσ'.1
            simpa [Equiv.Perm.mul_apply] using this
          have hσSc : ∀ x ∈ Sᶜ, σ x ∈ Sᶜ := fun x hx => by
            rw [Finset.mem_compl] at hx ⊢
            intro hmem
            have := hσS (σ x) hmem
            rw [hinv] at this
            exact hx this
          (⟨fun x => ⟨σ x.1, hσS x.1 x.2⟩, fun x => ⟨σ x.1, hσS x.1 x.2⟩,
              fun x => Subtype.ext (hinv x.1), fun x => Subtype.ext (hinv x.1)⟩,
           ⟨fun x => ⟨σ x.1, hσSc x.1 x.2⟩, fun x => ⟨σ x.1, hσSc x.1 x.2⟩,
              fun x => Subtype.ext (hinv x.1), fun x => Subtype.ext (hinv x.1)⟩))
        ?_ ?_ ?_
      · intro σ hσ
        have hσ' : σ * σ = 1 ∧ ∀ x, σ x ≠ x := mem_PM.mp (Finset.mem_filter.mp hσ).1
        have hinv : ∀ x, σ (σ x) = x := fun x => by
          have := congrArg (fun p : Equiv.Perm _ => p x) hσ'.1
          simpa [Equiv.Perm.mul_apply] using this
        rw [Finset.mem_product]
        constructor <;>
        · rw [mem_PM]
          exact ⟨Equiv.ext fun x => Subtype.ext (hinv x.1), fun x h => hσ'.2 x.1 (congrArg Subtype.val h)⟩
      · intro σ₁ hσ₁ σ₂ hσ₂ heq
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        apply Equiv.ext
        intro x
        by_cases hx : x ∈ S
        · exact congrArg (fun p : Equiv.Perm (↥S) => (p ⟨x, hx⟩).1) h1
        · exact congrArg (fun p : Equiv.Perm (↥(Sᶜ : Finset (Fin (2 * k)))) =>
            (p ⟨x, Finset.mem_compl.mpr hx⟩).1) h2
      · intro ⟨τ₁, τ₂⟩ hτ
        rw [Finset.mem_product] at hτ
        have hτ1 := mem_PM.mp hτ.1
        have hτ2 := mem_PM.mp hτ.2
        have hinv1 : ∀ x : ↥S, τ₁ (τ₁ x) = x := fun x => by
          have := congrArg (fun p : Equiv.Perm _ => p x) hτ1.1
          simpa [Equiv.Perm.mul_apply] using this
        have hinv2 : ∀ x : ↥(Sᶜ : Finset (Fin (2 * k))), τ₂ (τ₂ x) = x := fun x => by
          have := congrArg (fun p : Equiv.Perm _ => p x) hτ2.1
          simpa [Equiv.Perm.mul_apply] using this
        let f : Fin (2 * k) → Fin (2 * k) := fun x =>
          if hx : x ∈ S then (τ₁ ⟨x, hx⟩).1 else (τ₂ ⟨x, Finset.mem_compl.mpr hx⟩).1
        have hf_inv : ∀ x, f (f x) = x := by
          intro x
          by_cases hx : x ∈ S
          · have hmem : (τ₁ ⟨x, hx⟩).1 ∈ S := (τ₁ ⟨x, hx⟩).2
            simp only [f, hx, hmem, ↓reduceDIte]
            exact congrArg Subtype.val (hinv1 ⟨x, hx⟩)
          · have hmem : (τ₂ ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ S :=
              Finset.mem_compl.mp (τ₂ ⟨x, Finset.mem_compl.mpr hx⟩).2
            simp only [f, hx, hmem, ↓reduceDIte]
            exact congrArg Subtype.val (hinv2 ⟨x, Finset.mem_compl.mpr hx⟩)
        let σ : Equiv.Perm (Fin (2 * k)) := ⟨f, f, hf_inv, hf_inv⟩
        refine ⟨σ, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨mem_PM.mpr ⟨Equiv.ext fun x => hf_inv x, fun x h => ?_⟩, fun x hx => ?_⟩
          · dsimp only [σ, Equiv.coe_fn_mk, f] at h
            by_cases hx : x ∈ S
            · simp only [hx, ↓reduceDIte] at h
              exact hτ1.2 ⟨x, hx⟩ (Subtype.ext h)
            · simp only [hx, ↓reduceDIte] at h
              exact hτ2.2 ⟨x, Finset.mem_compl.mpr hx⟩ (Subtype.ext h)
          · simp only [σ, Equiv.coe_fn_mk, f, hx, ↓reduceDIte]
            exact (τ₁ ⟨x, hx⟩).2
        · apply Prod.ext
          · apply Equiv.ext; intro ⟨x, hx⟩; apply Subtype.ext; simp [σ, f, hx]
          · apply Equiv.ext; intro ⟨x, hx⟩; apply Subtype.ext
            have hx' : x ∉ S := Finset.mem_compl.mp hx
            simp [σ, f, hx']
    rw [hbij, Finset.card_product,
      card_PM t (↥S) (by rw [Fintype.card_coe, hS_card]),
      card_PM (k - t) (↥(Sᶜ : Finset (Fin (2 * k)))) (by rw [Fintype.card_coe, hSc_card]),
      show 2 * (k - t) - 1 = 2 * k - 2 * t - 1 by omega]

end Arxiv211002175R1H1

theorem OMA.solution : OMA.R_arxiv_2110_02175_R1.H1 :=
  Arxiv211002175R1H1.solve_H1
