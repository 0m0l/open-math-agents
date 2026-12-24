import OMAReductions.R_Erdos78_erdos_78_variants_li_R1

/-!
Separates the explicit two-source disperser on fixed-width w-bit strings
from the BitstringEncoding and unary-length padding wrapper.
H1 asks for a polynomial-time Turing machine on raw concatenated bitstrings
(x ++ y of length 2 * w) hitting both colours on every w^D x w^D rectangle.
H2 adapts any such raw bitstring Turing machine to the unary-plus-binary
BitstringEncoding interface of Erdos78.erdos_78.variants.li.R1.H1.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1

open Filter Finset ComplexityTheory Turing

private lemma paddedBits_injOn (w : ℕ) :
    Set.InjOn (fun n : ℕ => (List.range w).map n.testBit) {n : ℕ | n < 2 ^ w} := by
  intro u hu v hv h
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · have hget := congrArg (fun l : List Bool => l[i]?) h
    simpa [hi] using hget
  · have hwi : 2 ^ w ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hu hwi),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hv hwi)]

/-- Explicit two-source disperser on concatenated w-bit strings with raw
List Bool input encoding. -/
def H1 : Prop :=
  ∃ D : ℕ, ∃ F : List Bool → Bool,
    Nonempty (TM2ComputableInPolyTime id (fun b : Bool => [b]) F) ∧
    ∀ᶠ w : ℕ in atTop, ∀ A B : Finset (List Bool),
      (∀ x ∈ A, x.length = w) → (∀ y ∈ B, y.length = w) →
      w ^ D ≤ A.card → w ^ D ≤ B.card →
      ∀ c : Bool, ∃ x ∈ A, ∃ y ∈ B, F (x ++ y) = c

/-- Adapting a raw List Bool polynomial-time machine to read w = s.length
and the w-bit truncations of u and v under BitstringEncoding. -/
def H2 : Prop :=
  ∀ F : List Bool → Bool,
    Nonempty (TM2ComputableInPolyTime id (fun b : Bool => [b]) F) →
    IsPolyTime (fun p : List Bool × ℕ × ℕ =>
      F ((List.range p.1.length).map p.2.1.testBit ++
         (List.range p.1.length).map p.2.2.testBit))

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_variants_li_R1.H1 := by
  classical
  rintro ⟨D, F, hF, hdisp⟩ hadapt
  refine ⟨D, fun p => F ((List.range p.1.length).map p.2.1.testBit ++
      (List.range p.1.length).map p.2.2.testBit),
    hadapt F hF, ?_⟩
  filter_upwards [hdisp] with w hw
  intro A B hA hB hAc hBc c
  let enc (n : ℕ) : List Bool := (List.range w).map n.testBit
  let A' := A.image enc
  let B' := B.image enc
  have hA'len : ∀ x ∈ A', x.length = w := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    simp [enc]
  have hB'len : ∀ y ∈ B', y.length = w := by
    intro y hy
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy
    simp [enc]
  have hA'c : w ^ D ≤ A'.card := by
    rw [card_image_of_injOn (fun a ha b hb =>
      paddedBits_injOn w (hA a ha) (hA b hb))]
    exact hAc
  have hB'c : w ^ D ≤ B'.card := by
    rw [card_image_of_injOn (fun a ha b hb =>
      paddedBits_injOn w (hB a ha) (hB b hb))]
    exact hBc
  obtain ⟨x, hx, y, hy, hxy⟩ := hw A' B' hA'len hB'len hA'c hB'c c
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
  refine ⟨u, hu, v, hv, ?_⟩
  simpa [enc, List.length_replicate] using hxy

end OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1
