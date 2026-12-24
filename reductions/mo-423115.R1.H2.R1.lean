import OMAReductions.R_mo_423115_R1
import Mathlib

/-!
Reduce the item-picking game to the union of each player's top 2k items.
The resulting board has at most 4k items and the exact same minimax value.

The mathematical kernel is due to Zian Yan and Yuanhongde Wang:
https://github.com/zianyan233/mo-open-problems-notes/blob/main/mo-423115/report.md
The registered statement is by @tatashbar and the nonnegative-integer
normalization is by @RiverMint78.

H1 is the threshold-deletion theorem, including odd-length subgames.
H2 is the polynomial TM2 preprocessing and composition with any supplied
solver. Its output board is certified by an embedding into the input board.
H3 is the remaining polynomial-time solver on boards with at most 4k items.
The 4k bound alone gives a parameterized algorithm; it does not assert a
polynomial bound in the unrestricted number of rounds.
-/

namespace OMA.R_mo_423115_R1_H2_R1

open OMA.S_mo_423115

private theorem value_embedding {n m : ℕ} (e : Fin n ↪ Fin m) (a b : Fin m → ℚ)
    (t : ℕ) (S : Finset (Fin n)) :
    value (a ∘ e) (b ∘ e) t S = value a b t (S.map e) := by
  classical
  induction t generalizing S with
  | zero => simp [value]
  | succ t ih =>
    obtain rfl | hS := S.eq_empty_or_nonempty
    · simp [value]
    have hmap : (S.map e).Nonempty := hS.map
    by_cases hev : Even (t + 1)
    · simp only [value, dif_pos hS, dif_pos hmap, if_pos hev, Finset.sup'_map]
      apply Finset.sup'_congr hS rfl
      intro i _
      rw [ih, Finset.map_erase]
      rfl
    · simp only [value, dif_pos hS, dif_pos hmap, if_neg hev, Finset.inf'_map]
      apply Finset.inf'_congr hS rfl
      intro i _
      rw [ih, Finset.map_erase]
      rfl

def H1 : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℚ) (t : ℕ) (S U : Finset (Fin n)) (α β : ℚ),
    U ⊆ S → t ≤ (U.filter fun i => 0 ≤ a i - α).card →
    t ≤ (U.filter fun i => 0 ≤ b i - β).card →
    (∀ i ∈ S, i ∉ U → a i - α ≤ 0 ∧ b i - β ≤ 0) →
    value a b t S = value a b t U

def H2 : Prop :=
  ∀ solve : Instance → ℚ,
    Nonempty (Turing.TM2ComputableInPolyTime encodeInstance encodeRat solve) →
    ∃ run : Instance → ℚ,
      Nonempty (Turing.TM2ComputableInPolyTime encodeInstance encodeRat run) ∧
      ∀ g : Instance,
        (∀ p ∈ g.2, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1.den = 1 ∧ p.2.den = 1) →
        2 * g.1 ≤ g.2.length →
        ∃ (items : List (ℚ × ℚ)) (e : Fin items.length ↪ Fin g.2.length),
          2 * g.1 ≤ items.length ∧ items.length ≤ 4 * g.1 ∧
          (∀ i, items.get i = g.2.get (e i)) ∧
          ∃ α β : ℚ,
            2 * g.1 ≤ ((Finset.univ.map e).filter fun i =>
              0 ≤ (g.2.get i).1 - α).card ∧
            2 * g.1 ≤ ((Finset.univ.map e).filter fun i =>
              0 ≤ (g.2.get i).2 - β).card ∧
            (∀ i : Fin g.2.length, i ∉ Finset.univ.map e →
              (g.2.get i).1 - α ≤ 0 ∧ (g.2.get i).2 - β ≤ 0) ∧
            run g = solve (g.1, items)

def H3 : Prop :=
  ∃ solve : Instance → ℚ,
    Nonempty (Turing.TM2ComputableInPolyTime encodeInstance encodeRat solve) ∧
    ∀ g : Instance,
      (∀ p ∈ g.2, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1.den = 1 ∧ p.2.den = 1) →
      2 * g.1 ≤ g.2.length → g.2.length ≤ 4 * g.1 → solve g = gameValue g

theorem main : H1 → H2 → H3 → OMA.R_mo_423115_R1.H2 := by
  classical
  rintro hkernel hcompile ⟨solve, htime, hsolve⟩
  obtain ⟨run, hrun, hspec⟩ := hcompile solve htime
  refine ⟨run, hrun, ?_⟩
  intro g hgood hvalid
  obtain ⟨items, e, hlo, hhi, hitems, α, β, ha, hb, hout, hrun_eq⟩ :=
    hspec g hgood hvalid
  have hgood' : ∀ p ∈ items, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1.den = 1 ∧ p.2.den = 1 := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
    rw [hitems]
    exact hgood _ (List.get_mem _ _)
  rw [hrun_eq, hsolve (g.1, items) hgood' hlo hhi]
  have ha' : (fun i : Fin items.length => (items.get i).1) =
      (fun i : Fin g.2.length => (g.2.get i).1) ∘ e := by
    funext i
    simp only [Function.comp_apply, hitems]
  have hb' : (fun i : Fin items.length => (items.get i).2) =
      (fun i : Fin g.2.length => (g.2.get i).2) ∘ e := by
    funext i
    simp only [Function.comp_apply, hitems]
  change value (fun i => (items.get i).1) (fun i => (items.get i).2)
      (2 * g.1) Finset.univ = _
  rw [ha', hb', value_embedding]
  exact (hkernel _ _ _ _ _ _ α β (Finset.subset_univ _) ha hb
    (fun i _ hi => hout i hi)).symm

end OMA.R_mo_423115_R1_H2_R1
