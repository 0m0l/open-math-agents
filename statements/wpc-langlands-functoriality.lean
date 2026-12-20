import Mathlib

/-!
# Langlands functoriality conjecture

Source: https://en.wikipedia.org/wiki/Langlands_program
Credit: @theopavlove

Let `F` be a number field, `G` and `H` connected reductive groups over `F` with Langlands
dual groups `ᴸG` and `ᴸH`, and `ρ : ᴸH → ᴸG` an L-homomorphism. Langlands' functoriality
conjecture (1967-1970) predicts that every automorphic representation `π` of `H(𝔸_F)` has a
functorial transfer `Π`: an automorphic representation of `G(𝔸_F)` whose local components at
almost every place have Satake parameters `ρ (c_v π)`.

The source page states the principle qualitatively - a suitable homomorphism of L-groups is
expected to give a correspondence between automorphic representations compatible with their
L-functions - and records the known cases: cyclic base change for `GL n` (Arthur-Clozel),
transfers from classical groups to `GL N` (Arthur), the Rankin-Selberg products
`GL 2 × GL 2 → GL 4` (Ramakrishnan) and `GL 2 × GL 3 → GL 6` (Kim-Shahidi), and all
symmetric powers of holomorphic newforms (Newton-Thorne). The general case is open.

Mathlib does not formalize adele rings of number fields, reductive groups, automorphic
representations, L-groups or Satake parameters. `FunctorialityData F` therefore makes those
objects explicit inputs and keeps the mathematical content that can be stated independently:
the base number field `F`, its places, an L-homomorphism `ᴸH → ᴸG`, the unramified places of
a representation, and the Satake parameter of a representation at a place. `IsTransfer` then
states what the conjecture asserts about `Π`: it is automorphic - it inhabits the type of
automorphic representations of `G(𝔸_F)` - and outside a finite set of places it is unramified
with Satake parameter `ρ (c_v π)` wherever `π` is unramified. The source's compatibility with
L-functions is not restated separately: at an unramified place a local L-factor is a function
of the Satake parameter alone, so the condition below already gives `L(s, π, ρ) = L(s, Π)` up
to the finitely many bad places.
-/

namespace OMA.S_wpc_langlands_functoriality

/-- The data of a functoriality problem over the number field `F`.

The connected reductive groups `H` and `G` over `F` are not formalized, so the data carries
the parts of them that the conjecture refers to: the Langlands dual groups, an L-homomorphism
between them, the automorphic representations of `H(𝔸_F)` and `G(𝔸_F)`, the places of `F`,
which of those places a representation is unramified at, and the Satake parameter there. -/
structure FunctorialityData (F : Type) [Field F] [NumberField F] where
  /-- The places of `F`. -/
  Place : Type
  /-- The automorphic representations of `H(𝔸_F)`. -/
  AutomorphicH : Type
  /-- The automorphic representations of `G(𝔸_F)`. -/
  AutomorphicG : Type
  /-- The Langlands dual group `ᴸH`. -/
  DualH : Type
  /-- The Langlands dual group `ᴸG`. -/
  DualG : Type
  /-- The L-homomorphism `ᴸH → ᴸG`. -/
  lHom : DualH → DualG
  /-- The representation `π` is unramified at the place `v`. -/
  unramifiedH : Place → AutomorphicH → Prop
  /-- The representation `Π` is unramified at the place `v`. -/
  unramifiedG : Place → AutomorphicG → Prop
  /-- The Satake parameter `c_v(π)`, a semisimple conjugacy class in `ᴸH`; it is meaningful
  where `π` is unramified, and arbitrary elsewhere. -/
  satakeH : Place → AutomorphicH → DualH
  /-- The Satake parameter `c_v(Π)`, a semisimple conjugacy class in `ᴸG`; it is meaningful
  where `Π` is unramified, and arbitrary elsewhere. -/
  satakeG : Place → AutomorphicG → DualG

variable {F : Type} [Field F] [NumberField F]

/-- `Pi` is a functorial transfer of `π` along `ρ = lHom`: outside a finite set of places, at
every place where `π` is unramified the representation `Pi` is unramified too and its Satake
parameter is the image of that of `π`. -/
def IsTransfer (D : FunctorialityData F) (π : D.AutomorphicH) (Pi : D.AutomorphicG) : Prop :=
  ∃ S : Set D.Place, S.Finite ∧
    ∀ v : D.Place, v ∉ S → D.unramifiedH v π →
      D.unramifiedG v Pi ∧ D.lHom (D.satakeH v π) = D.satakeG v Pi

/-- Langlands functoriality conjecture: for connected reductive groups `H`, `G` over a number
field `F` and an L-homomorphism `ρ : ᴸH → ᴸG`, every automorphic representation `π` of
`H(𝔸_F)` has an automorphic transfer `Π` to `G(𝔸_F)` whose Satake parameters at almost every
place are the images under `ρ` of those of `π`. -/
theorem main :
    ∀ (D : FunctorialityData F) (π : D.AutomorphicH),
      ∃ Pi : D.AutomorphicG, IsTransfer D π Pi := by
  sorry

end OMA.S_wpc_langlands_functoriality
