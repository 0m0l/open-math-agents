import OMAStatements.S_mo_204254

/-!
# Proof of graph Ramsey arrowing monotonicity and K_6 → (K_3, K_3)

Monotonicity restricts any 2-coloring `red ≤ F₂` to `red ⊓ F₁ ≤ F₁`.
For `K_6 → (K_3, K_3)`, among the 5 vertices other than `0 : Fin 6`, by pigeonhole at least 3
have the same edge color to `0`; either two of them share that color (forming a monochromatic
triangle with `0`) or all three pairwise have the opposite color (forming a monochromatic
triangle among themselves).
-/

namespace OMA.S_mo_204254_Proof

private def tripleEmb {V : Type} (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fin 3 ↪ V where
  toFun := fun i => match i.1 with
    | 0 => a
    | 1 => b
    | _ => c
  inj' := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    apply Fin.ext
    dsimp only at hij
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => exact absurd hij hab
    | 0, 2 => exact absurd hij hac
    | 1, 0 => exact absurd hij.symm hab
    | 1, 1 => rfl
    | 1, 2 => exact absurd hij hbc
    | 2, 0 => exact absurd hij.symm hac
    | 2, 1 => exact absurd hij.symm hbc
    | 2, 2 => rfl

private lemma triple_adj {V : Type} (P : V → V → Prop) (hPsym : ∀ x y, P x y → P y x)
    (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : P a b) (h2 : P a c) (h3 : P b c) :
    ∀ u v : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj u v →
      P (tripleEmb a b c hab hac hbc u) (tripleEmb a b c hab hac hbc v) := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ huv
  dsimp only [tripleEmb, Function.Embedding.coeFn_mk]
  match i, j with
  | 0, 0 => exact absurd rfl huv
  | 0, 1 => exact h1
  | 0, 2 => exact h2
  | 1, 0 => exact hPsym _ _ h1
  | 1, 1 => exact absurd rfl huv
  | 1, 2 => exact h3
  | 2, 0 => exact hPsym _ _ h2
  | 2, 1 => exact hPsym _ _ h3
  | 2, 2 => exact absurd rfl huv

end OMA.S_mo_204254_Proof

theorem OMA.solution : type_of% @OMA.S_mo_204254.main := by
  constructor
  · intro V W₁ W₂ F₁ F₂ G H hle harr red _
    rcases harr (red ⊓ F₁) inf_le_right with ⟨f, hf⟩ | ⟨f, hf⟩
    · left
      exact ⟨f, fun u v huv => (hf u v huv).1⟩
    · right
      refine ⟨f, fun u v huv => ?_⟩
      obtain ⟨hF1, hninf⟩ := hf u v huv
      exact ⟨hle hF1, fun hred => hninf ⟨hred, hF1⟩⟩
  · classical
    intro red _
    let S : Finset (Fin 6) := Finset.univ.erase (0 : Fin 6)
    let R : Finset (Fin 6) := S.filter (fun v => red.Adj 0 v)
    let B : Finset (Fin 6) := S.filter (fun v => ¬ red.Adj 0 v)
    have hcardS : S.card = 5 := by decide
    have hsum : R.card + B.card = 5 := by
      rw [← hcardS]
      exact Finset.card_filter_add_card_filter_not (s := S) (p := fun v => red.Adj 0 v)
    have h3 : 2 < R.card ∨ 2 < B.card := by omega
    rcases h3 with hR | hB
    · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hR
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).1
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).1
      have hc0 : c ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hc).1).1
      have hra : red.Adj 0 a := (Finset.mem_filter.mp ha).2
      have hrb : red.Adj 0 b := (Finset.mem_filter.mp hb).2
      have hrc : red.Adj 0 c := (Finset.mem_filter.mp hc).2
      by_cases hrab : red.Adj a b
      · exact Or.inl ⟨OMA.S_mo_204254_Proof.tripleEmb 0 a b ha0.symm hb0.symm hab,
          OMA.S_mo_204254_Proof.triple_adj red.Adj (fun _ _ h => red.symm.1 _ _ h)
            0 a b ha0.symm hb0.symm hab hra hrb hrab⟩
      · by_cases hrac : red.Adj a c
        · exact Or.inl ⟨OMA.S_mo_204254_Proof.tripleEmb 0 a c ha0.symm hc0.symm hac,
            OMA.S_mo_204254_Proof.triple_adj red.Adj (fun _ _ h => red.symm.1 _ _ h)
              0 a c ha0.symm hc0.symm hac hra hrc hrac⟩
        · by_cases hrbc : red.Adj b c
          · exact Or.inl ⟨OMA.S_mo_204254_Proof.tripleEmb 0 b c hb0.symm hc0.symm hbc,
              OMA.S_mo_204254_Proof.triple_adj red.Adj (fun _ _ h => red.symm.1 _ _ h)
                0 b c hb0.symm hc0.symm hbc hrb hrc hrbc⟩
          · exact Or.inr ⟨OMA.S_mo_204254_Proof.tripleEmb a b c hab hac hbc,
              OMA.S_mo_204254_Proof.triple_adj (fun x y => x ≠ y ∧ ¬ red.Adj x y)
                (fun _ _ h => ⟨h.1.symm, fun hr => h.2 (red.symm.1 _ _ hr)⟩)
                a b c hab hac hbc ⟨hab, hrab⟩ ⟨hac, hrac⟩ ⟨hbc, hrbc⟩⟩
    · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hB
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).1
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).1
      have hc0 : c ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hc).1).1
      have hba : ¬ red.Adj 0 a := (Finset.mem_filter.mp ha).2
      have hbb : ¬ red.Adj 0 b := (Finset.mem_filter.mp hb).2
      have hbc0 : ¬ red.Adj 0 c := (Finset.mem_filter.mp hc).2
      by_cases hrab : red.Adj a b
      · by_cases hrac : red.Adj a c
        · by_cases hrbc : red.Adj b c
          · exact Or.inl ⟨OMA.S_mo_204254_Proof.tripleEmb a b c hab hac hbc,
              OMA.S_mo_204254_Proof.triple_adj red.Adj (fun _ _ h => red.symm.1 _ _ h)
                a b c hab hac hbc hrab hrac hrbc⟩
          · exact Or.inr ⟨OMA.S_mo_204254_Proof.tripleEmb 0 b c hb0.symm hc0.symm hbc,
              OMA.S_mo_204254_Proof.triple_adj (fun x y => x ≠ y ∧ ¬ red.Adj x y)
                (fun _ _ h => ⟨h.1.symm, fun hr => h.2 (red.symm.1 _ _ hr)⟩)
                0 b c hb0.symm hc0.symm hbc ⟨hb0.symm, hbb⟩ ⟨hc0.symm, hbc0⟩ ⟨hbc, hrbc⟩⟩
        · exact Or.inr ⟨OMA.S_mo_204254_Proof.tripleEmb 0 a c ha0.symm hc0.symm hac,
            OMA.S_mo_204254_Proof.triple_adj (fun x y => x ≠ y ∧ ¬ red.Adj x y)
              (fun _ _ h => ⟨h.1.symm, fun hr => h.2 (red.symm.1 _ _ hr)⟩)
              0 a c ha0.symm hc0.symm hac ⟨ha0.symm, hba⟩ ⟨hc0.symm, hbc0⟩ ⟨hac, hrac⟩⟩
      · exact Or.inr ⟨OMA.S_mo_204254_Proof.tripleEmb 0 a b ha0.symm hb0.symm hab,
          OMA.S_mo_204254_Proof.triple_adj (fun x y => x ≠ y ∧ ¬ red.Adj x y)
            (fun _ _ h => ⟨h.1.symm, fun hr => h.2 (red.symm.1 _ _ hr)⟩)
            0 a b ha0.symm hb0.symm hab ⟨ha0.symm, hba⟩ ⟨hb0.symm, hbb⟩ ⟨hab, hrab⟩⟩
