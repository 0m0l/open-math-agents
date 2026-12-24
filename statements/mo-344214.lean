import Mathlib

/-!
# Motivation for classifying p-divisible groups (Breuil–Kisin modules): the Frobenius of Λ = W(k)[[u]]

Source: https://mathoverflow.net/questions/344214
Question (quoted): "What is the motivation of classifying $p$-divisible groups? Does it have some
applications on p-adic Hodge theory?" — in the setting where $\Lambda := W[[u]]$, $W = W(k)$ for a perfect
field $k$ of characteristic $p$, and $BT^\phi_{/\Lambda}$ is the category of finite free $\Lambda$-modules
with an injective semi-linear map $\phi$.
Proved here: for a perfect field `k` of characteristic `p`, let `φ : W(k)[[u]] → W(k)[[u]]` be the ring
endomorphism acting by the Witt-vector Frobenius on coefficients and by `u ↦ u^p` (`phi` below). Then
(1) `φ` is injective, and (2) `φ` is a Frobenius lift: `f ^ p - φ f ∈ p · W(k)[[u]]` for every `f`.
Relation to the question: a structural fact about the post's objects: it is the Frobenius `φ` on `Λ`
with respect to which the semi-linear maps of `BT^φ_{/Λ}` are taken; (1) and (2) are the standard
properties of `Λ` (injectivity, reduction to the absolute Frobenius of `k[[u]]` mod `p`) used in
Breuil–Kisin theory. It does not answer the motivational question itself.
Not settled here: the motivation/applications question (which is not a precise mathematical
statement); the Breuil–Kisin classification itself is not formalized.
Modelling choices: `W(k)` is Mathlib's `WittVector p k`; `Λ` is `PowerSeries (WittVector p k)`; `phi` is
`PowerSeries.expand p` (u ↦ u^p) composed with `PowerSeries.map WittVector.frobenius`, the usual
Frobenius of `Λ` in Kisin's setup. "Perfect field" is `[Field k] [CharP k p] [PerfectRing k p]`.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_344214

/-- The Frobenius `φ` of `Λ = W(k)[[u]]`: Witt-vector Frobenius on coefficients, and `u ↦ u ^ p`. -/
noncomputable def phi (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] :
    PowerSeries (WittVector p k) →+* PowerSeries (WittVector p k) :=
  (PowerSeries.expand p (Fact.out : p.Prime).ne_zero).toRingHom.comp
    (PowerSeries.map WittVector.frobenius)

theorem main : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p],
    Function.Injective (phi p k) ∧
      ∀ f : PowerSeries (WittVector p k),
        f ^ p - phi p k f ∈ Ideal.span {(p : PowerSeries (WittVector p k))} := by
  sorry

end OMA.S_mo_344214
