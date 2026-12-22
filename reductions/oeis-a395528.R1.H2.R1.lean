import OMAReductions.R_oeis_a395528_R1

-- Credit: @manolosake

namespace OMA.R_oeis_a395528_R1_H2_R1

open OMA.S_oeis_a395528

/-- Counting all burning-number fibres up to any cutoff counts exactly the isomorphism
classes represented by trees that burn within that cutoff. -/
def H1 : Prop := ∀ n B : ℕ, 0 < n →
    ∑ k ∈ Finset.Icc 1 B, T n k = Nat.card {c : UnlabeledTree n //
      ∃ G : Tree n, Quot.mk _ G = c ∧ burningNumber G.1 ≤ B}

/-- Trees not covered by the first two fireballs remain to be burned in K rounds. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → ∀ G : Tree n,
    let K := Nat.sqrt (n - 1) + 1
    (∀ u v : Fin n, ∃ w : Fin n, K ≤ G.1.dist u w ∧ K ≤ G.1.dist v w + 1) →
      ∃ x : Fin K → Fin n, IsBurningSequence G.1 x

private theorem two_fires {n K : ℕ} (G : Tree n) (hK : 0 < K) (u v : Fin n)
    (cover : ∀ w, G.1.dist u w < K ∨ G.1.dist v w + 1 < K) :
    ∃ x : Fin K → Fin n, IsBurningSequence G.1 x := by
  let x (i : Fin K) := if i.val = 0 then u else v
  refine ⟨x, ?_⟩
  intro w
  rcases cover w with hu | hv
  · refine ⟨⟨0, hK⟩, G.2.connected _ _, ?_⟩
    simpa [x] using hu
  · have h1 : 1 < K := by omega
    refine ⟨⟨1, h1⟩, G.2.connected _ _, ?_⟩
    simpa [x] using hv

theorem main : H1 → H2 → OMA.R_oeis_a395528_R1.H2 := by
  intro hcount hres n hn
  classical
  let K := Nat.sqrt (n - 1) + 1
  have bound (G : Tree n) : burningNumber G.1 ≤ K := by
    apply Nat.sInf_le
    by_cases cover : ∃ u v : Fin n, ∀ w, G.1.dist u w < K ∨ G.1.dist v w + 1 < K
    · obtain ⟨u, v, huv⟩ := cover
      exact two_fires G (Nat.succ_pos _) u v huv
    · push Not at cover
      exact hres n hn G cover
  rw [hcount n K hn]
  have allTrees (c : UnlabeledTree n) : ∃ G : Tree n, Quot.mk _ G = c ∧ burningNumber G.1 ≤ K := by
    induction c using Quot.inductionOn with
    | h G => exact ⟨G, rfl, bound G⟩
  exact Nat.card_congr { toFun := Subtype.val, invFun := fun c => ⟨c, allTrees c⟩,
                         left_inv := fun _ => rfl, right_inv := fun _ => rfl }

end OMA.R_oeis_a395528_R1_H2_R1
