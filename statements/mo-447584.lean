import Mathlib

/-!
# Write an Artin group as an HNN-extension

Source: https://mathoverflow.net/questions/447584
Credit: @bufoproover

Let the finite vertex set of Γ be the disjoint union of Γ₁ and Γ₂, with
A_{Γ₁} and A_{Γ₂} free abelian on their respective vertex sets. The vertices
generate A_Γ. Two vertices in the same part commute. A cross-edge of label 2k,
with k > 1, imposes (ab)^k = (ba)^k, where a is in Γ₁ and b is in Γ₂.
A missing cross-edge imposes no relation. The label data store `some k` for an
edge of label 2k and `none` for a missing edge. Let χ be a homomorphism to the
additive integers taking the values 1 on Γ₁ and −1 on Γ₂.

For a chosen vertex v in Γ₁, write A_Γ as an HNN extension with stable letter
v, base H and associated subgroup L, both lying in ker χ, and give explicit
presentations for H and L. The other associated subgroup is the image of L
under conjugation g ↦ v g v⁻¹. The isomorphism to A_Γ must extend the actual
inclusion of H and send the stable letter to the chosen vertex generator.

The presentation convention uses w₀ = v⁻¹w for w in Γ₁ other than v and
w₀ = vw for w in Γ₂. For a positive window width d, the generators for H are
v^i w₀ v⁻ⁱ for 0 ≤ i ≤ d, and those for L use 0 ≤ i < d. An explicit,
recursively enumerable relator list counts as a presentation: enumerate words
on the indicated generators together with finite lists of conjugates of the
original Artin relators or their inverses. Retain a word when its substitution
equals the product of the list in the free group on Γ. Neither a finite
relator list nor a decision procedure for membership in the list is required.
The resulting presentations must identify the generators with the indicated
elements of the actual subgroups of A_Γ.
-/

namespace OMA.S_mo_447584

def braidRelator {S : Type*} (a b : S) (k : ℕ) : FreeGroup S :=
  (FreeGroup.of a * FreeGroup.of b) ^ k *
    ((FreeGroup.of b * FreeGroup.of a) ^ k)⁻¹

def artinRelators {U V : Type*} (m : U → V → Option ℕ) :
    Set (FreeGroup (U ⊕ V)) :=
  {r |
    (∃ a b : U,
      r = braidRelator (Sum.inl a : U ⊕ V) (Sum.inl b) 1) ∨
    (∃ a b : V,
      r = braidRelator (Sum.inr a : U ⊕ V) (Sum.inr b) 1) ∨
    (∃ (a : U) (b : V) (k : ℕ),
      m a b = some k ∧ r = braidRelator (Sum.inl a : U ⊕ V) (Sum.inr b) k)}

abbrev Artin {U V : Type*} (m : U → V → Option ℕ) :=
  PresentedGroup (artinRelators m)

def vertex {U V : Type*} (m : U → V → Option ℕ) (s : U ⊕ V) : Artin m :=
  PresentedGroup.of (rels := artinRelators m) s

abbrev Window {U : Type*} (V : Type*) (v : U) (n : ℕ) :=
  Fin n × ({w : U // w ≠ v} ⊕ V)

def windowWord {U V : Type*} {n : ℕ} (v : U) (s : Window V v n) :
    FreeGroup (U ⊕ V) :=
  let t : FreeGroup (U ⊕ V) := FreeGroup.of (Sum.inl v)
  let w₀ :=
    match s.2 with
    | Sum.inl w => t⁻¹ * FreeGroup.of (Sum.inl w.val)
    | Sum.inr w => t * FreeGroup.of (Sum.inr w)
  let p := t ^ s.1.val
  p * w₀ * p⁻¹

def windowRelators {U V : Type*} (m : U → V → Option ℕ) (v : U) (n : ℕ) :
    Set (FreeGroup (Window V v n)) :=
  {r |
    ∃ c : List (FreeGroup (U ⊕ V) ×
        {q : FreeGroup (U ⊕ V) // q ∈ artinRelators m} × Bool),
      FreeGroup.lift (fun s : Window V v n => windowWord v s) r =
        (c.map (fun x =>
          x.1 * (if x.2.2 = true then x.2.1.val else x.2.1.val⁻¹) * x.1⁻¹)).prod}

def PresentsWindow {U V : Type*} (m : U → V → Option ℕ) (v : U) (n : ℕ)
    {G : Type*} [Group G] (ι : G →* Artin m) : Prop :=
  ∃ e : PresentedGroup (windowRelators m v n) ≃* G,
    ∀ s : Window V v n,
      ι (e (PresentedGroup.of (rels := windowRelators m v n) s)) =
        PresentedGroup.mk (artinRelators m) (windowWord v s)

theorem main :
    ∀ (U V : Type*) [Finite U] [Finite V] (m : U → V → Option ℕ),
      (∀ (a : U) (b : V) (k : ℕ), m a b = some k → 1 < k) →
      ∀ (χ : Artin m →* Multiplicative ℤ),
        (∀ a : U, χ (vertex m (Sum.inl a)) = Multiplicative.ofAdd (1 : ℤ)) →
        (∀ b : V, χ (vertex m (Sum.inr b)) = Multiplicative.ofAdd (-1 : ℤ)) →
        ∀ v : U,
          ∃ (d : ℕ) (H : Subgroup (Artin m)) (L R : Subgroup H)
            (φ : L ≃* R) (e : HNNExtension H L R φ ≃* Artin m),
            0 < d ∧
            H ≤ χ.ker ∧
            e (HNNExtension.t (φ := φ)) = vertex m (Sum.inl v) ∧
            (∀ h : H, e (HNNExtension.of (φ := φ) h) = (h : Artin m)) ∧
            PresentsWindow m v (d + 1) H.subtype ∧
            PresentsWindow m v d (H.subtype.comp L.subtype) := by
  sorry

end OMA.S_mo_447584
