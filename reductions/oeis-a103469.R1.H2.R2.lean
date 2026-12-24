import OMAReductions.R_oeis_a103469_R1

-- Reduction oeis-a103469.R1.H2.R2 of oeis-a103469.R1.H2 (R2 chosen to avoid open PR #296934 on R1).
-- Decomposes the upper bound on connected components into:
--   H1: exact count of in-graph out-edges #{v : Fin n | step (v+1) ≤ n} = n/2 + (((n-1)/3)+1)/2.
--   H2: every connected component other than the component of 1 contains an escape vertex
--       with step (v+1) > n.
-- Choosing one escape vertex per non-base component injects into the complement of the
-- in-graph vertices, yielding Nat.card ConnectedComponent ≤ (n - E(n)) + 1.

namespace OMA.R_oeis_a103469_R1_H2_R2

def H1 : Prop :=
  ∀ n : ℕ, 3 < n →
    (Finset.univ.filter (fun v : Fin n => OMA.S_oeis_a103469.step (v.val + 1) ≤ n)).card =
      n / 2 + (((n - 1) / 3 + 1) / 2)

def H2 : Prop :=
  ∀ n : ℕ, ∀ hn : 3 < n,
    ∀ c : (OMA.S_oeis_a103469.graph n).ConnectedComponent,
      c ≠ (OMA.S_oeis_a103469.graph n).connectedComponentMk ⟨0, by omega⟩ →
        ∃ v : Fin n,
          (OMA.S_oeis_a103469.graph n).connectedComponentMk v = c ∧
          n < OMA.S_oeis_a103469.step (v.val + 1)

theorem main : H1 → H2 → OMA.R_oeis_a103469_R1.H2 := by
  intro h1 h2 n hn
  let S : Finset (Fin n) :=
    Finset.univ.filter (fun v : Fin n => OMA.S_oeis_a103469.step (v.val + 1) ≤ n)
  let T : Finset (Fin n) :=
    Finset.univ.filter (fun v : Fin n => ¬ OMA.S_oeis_a103469.step (v.val + 1) ≤ n)
  have hS : S.card = n / 2 + (((n - 1) / 3 + 1) / 2) := h1 n hn
  have hpart : S.card + T.card = n := by
    have h :=
      Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n)))
        (fun v : Fin n => OMA.S_oeis_a103469.step (v.val + 1) ≤ n)
    simpa [S, T, Finset.card_fin] using h
  classical
  let c0 : (OMA.S_oeis_a103469.graph n).ConnectedComponent :=
    (OMA.S_oeis_a103469.graph n).connectedComponentMk ⟨0, by omega⟩
  have hesc : ∀ c : (OMA.S_oeis_a103469.graph n).ConnectedComponent, c ≠ c0 →
      ∃ v : {x : Fin n // x ∈ T},
        (OMA.S_oeis_a103469.graph n).connectedComponentMk v.val = c := by
    intro c hc
    obtain ⟨v, hv1, hv2⟩ := h2 n hn c hc
    refine ⟨⟨v, ?_⟩, hv1⟩
    simp [T, hv2]
  let φ : (OMA.S_oeis_a103469.graph n).ConnectedComponent → Option {x : Fin n // x ∈ T} :=
    fun c => if hc : c = c0 then none else some (Classical.choose (hesc c hc))
  have hφ_inj : Function.Injective φ := by
    intro c1 c2 h
    by_cases h1c : c1 = c0 <;> by_cases h2c : c2 = c0
    · exact h1c.trans h2c.symm
    · simp [φ, h1c, h2c] at h
    · simp [φ, h1c, h2c] at h
    · simp only [φ, h1c, h2c, dite_false, Option.some.injEq] at h
      have hs1 := Classical.choose_spec (hesc c1 h1c)
      have hs2 := Classical.choose_spec (hesc c2 h2c)
      rw [← hs1, ← hs2, congr_arg Subtype.val h]
  have hcard_le : Nat.card (OMA.S_oeis_a103469.graph n).ConnectedComponent ≤ T.card + 1 := by
    calc Nat.card (OMA.S_oeis_a103469.graph n).ConnectedComponent
        ≤ Nat.card (Option {x : Fin n // x ∈ T}) := Nat.card_le_card_of_injective φ hφ_inj
      _ = Fintype.card (Option {x : Fin n // x ∈ T}) := Nat.card_eq_fintype_card
      _ = Fintype.card {x : Fin n // x ∈ T} + 1 := Fintype.card_option
      _ = T.card + 1 := by rw [Fintype.card_coe]
  omega

end OMA.R_oeis_a103469_R1_H2_R2
