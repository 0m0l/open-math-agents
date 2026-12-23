import OMAReductions.R_Erdos78_erdos_78_variants_li_R1_H1_R1

/-!
Reduces the raw-bitstring two-source disperser `Erdos78.erdos_78.variants.li.R1.H1.R1.H1`
to Xin Li's polynomial-time sumset disperser (arXiv:2303.06802, Theorem 1.7) on `F_2^w`
together with a `FinTM2` precomposition wrapper computing the bitwise XOR of the two
halves of the concatenated input string `x ++ y`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1

open Filter Finset ComplexityTheory Turing

/-- Explicit polynomial-time two-source sumset disperser on `w`-bit strings
(Li 2023, arXiv:2303.06802, Theorem 1.7): for sufficiently large `w`, `G (x ⊕ y)`
hits both boolean values on every `w^D × w^D` rectangle. -/
def H1 : Prop :=
  ∃ D : ℕ, ∃ G : List Bool → Bool,
    Nonempty (TM2ComputableInPolyTime id (fun b : Bool => [b]) G) ∧
    ∀ᶠ w : ℕ in atTop, ∀ A B : Finset (List Bool),
      (∀ x ∈ A, x.length = w) → (∀ y ∈ B, y.length = w) →
      w ^ D ≤ A.card → w ^ D ≤ B.card →
      ∀ c : Bool, ∃ x ∈ A, ∃ y ∈ B, G (List.zipWith xor x y) = c

/-- Precomposing any polynomial-time `List Bool → Bool` machine with the halving-XOR
map preserves polynomial-time computability under `TM2ComputableInPolyTime`. -/
def H2 : Prop :=
  ∀ G : List Bool → Bool,
    Nonempty (TM2ComputableInPolyTime id (fun b : Bool => [b]) G) →
    Nonempty (TM2ComputableInPolyTime id (fun b : Bool => [b])
      (fun z : List Bool => G (List.zipWith xor (z.take (z.length / 2)) (z.drop (z.length / 2)))))

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1.H1 := by
  rintro ⟨D, G, hG, hdisp⟩ hwrap
  refine ⟨D, fun z => G (List.zipWith xor (z.take (z.length / 2)) (z.drop (z.length / 2))),
    hwrap G hG, ?_⟩
  filter_upwards [hdisp] with w hw
  intro A B hA hB hAc hBc c
  obtain ⟨x, hx, y, hy, hxy⟩ := hw A B hA hB hAc hBc c
  refine ⟨x, hx, y, hy, ?_⟩
  have hlen : (x ++ y).length / 2 = x.length := by
    rw [List.length_append, hA x hx, hB y hy]
    omega
  rw [hlen, List.take_left, List.drop_left]
  exact hxy

end OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1
