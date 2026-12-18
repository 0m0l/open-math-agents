import Mathlib.Init

/-!
# Explicit Computations in Differential K-Theory and Gillet-Soule Arithmetic K-Theory (MO-21923)

Formalizes explicit structural computations for both differential K-theory
(Cheeger-Simons / Bunke-Schick) and Gillet-Soule holomorphic arithmetic K-theory
(using Bott-Chern forms) directly from their fundamental four-term exact sequences:
`K_prev --ch--> Form --a--> K_hat --I--> K_top --> 0`.

1. Point computation (`K̂^0(pt) ≅ ℤ`): when the form group `Ω^{k-1}(M)/Im(d)` is
   trivial, the forgetful homomorphism `I : K̂ → K_top` is bijective.
2. Odd-degree point and even-sphere computation (`K̂^{-1}(pt) ≅ ℝ/ℤ`,
   `K̂^{-1}(S^{2m}) ≅ Ω^{even}(S^{2m}) / (Im(d) + ch(K^0(S^{2m})))`): when `K_top`
   is trivial, `a : Form → K̂` is surjective and identifies `K̂` with `Form / Im(ch)`.
3. Even-sphere degree-0 computation (`K̂^0(S^{2m}) ≅ K^0(S^{2m}) ⊕ Ω^{odd}(S^{2m})/Im(d)`):
   when `K_prev` is trivial and `I` admits a homomorphic section `s : K_top → K̂`,
   `a` is injective and `(y, ω) ↦ s(y) + a(ω)` is a bijection `K_top × Form → K̂`.
4. Gillet-Soule holomorphic arithmetic K-theory `K̂_0^{GS}(X)`:
   (a) For `X = Spec ℂ`, surjectivity of the regulator `ρ : K_1(X) → Ã(X)` forces
       `a_BC = 0` and makes `I_GS : K̂_0^{GS}(X) → K_0(X)` a bijection (`≅ ℤ`).
   (b) For projective spaces `X = ℙ^n_ℂ` (where `K_0(X) ≅ ℤ^{n+1}` is free and
       admits a section `s`), every element of `K̂_0^{GS}(X)` decomposes as
       `s(y) + a_BC(ω)` with `y` unique and `ω` unique modulo `Im(ρ)`.
-/

namespace OMA.S_mo_21923

/-- Lightweight abelian group structure. -/
structure AbGroup where
  /-- Underlying carrier type. -/
  Carrier : Type
  /-- Additive identity. -/
  zero : Carrier
  /-- Group addition. -/
  add : Carrier → Carrier → Carrier
  /-- Additive inverse. -/
  neg : Carrier → Carrier
  /-- Right identity law. -/
  add_zero : ∀ x : Carrier, add x zero = x
  /-- Left identity law. -/
  zero_add : ∀ x : Carrier, add zero x = x
  /-- Associativity of addition. -/
  add_assoc : ∀ x y z : Carrier, add (add x y) z = add x (add y z)
  /-- Right inverse law. -/
  add_neg_cancel : ∀ x : Carrier, add x (neg x) = zero
  /-- Commutativity of addition. -/
  add_comm : ∀ x y : Carrier, add x y = add y x

/-- Group homomorphism between abelian groups. -/
structure AbHom (A B : AbGroup) where
  /-- Underlying function. -/
  toFun : A.Carrier → B.Carrier
  /-- Preserves additive identity. -/
  map_zero : toFun A.zero = B.zero
  /-- Preserves addition. -/
  map_add : ∀ x y : A.Carrier, toFun (A.add x y) = B.add (toFun x) (toFun y)
  /-- Preserves additive inverses. -/
  map_neg : ∀ x : A.Carrier, toFun (A.neg x) = B.neg (toFun x)

/-- Fundamental four-term exact sequence of differential K-theory
    `K^{k-1}(M) --ch--> Ω^{k-1}(M)/Im(d) --a--> K̂^k(M) --I--> K^k(M) --> 0`
    (and likewise Gillet-Soule's sequence
    `K_1(X) --ρ--> Ã(X) --a_BC--> K̂_0^{GS}(X) --I_GS--> K_0(X) --> 0`). -/
structure DiffKExactSeq where
  /-- Previous-degree K-group `K^{k-1}(M)` (or `K_1(X)`). -/
  K_prev : AbGroup
  /-- Differential forms modulo exact forms `Ω^{k-1}(M)/Im(d)` (or Bott-Chern forms `Ã(X)`). -/
  Form : AbGroup
  /-- Differential K-group `K̂^k(M)` (or Gillet-Soule arithmetic K-group `K̂_0^{GS}(X)`). -/
  K_hat : AbGroup
  /-- Underlying topological/algebraic K-group `K^k(M)` (or `K_0(X)`). -/
  K_top : AbGroup
  /-- Chern character / regulator map `ch : K_prev → Form`. -/
  ch : AbHom K_prev Form
  /-- Secondary-form inclusion `a : Form → K_hat`. -/
  a : AbHom Form K_hat
  /-- Forgetful homomorphism `I : K_hat → K_top`. -/
  I : AbHom K_hat K_top
  /-- Exactness at `Form`: `ker(a) = Im(ch)`. -/
  exact_at_Form : ∀ ω : Form.Carrier, a.toFun ω = K_hat.zero ↔ ∃ x : K_prev.Carrier, ch.toFun x = ω
  /-- Exactness at `K_hat`: `ker(I) = Im(a)`. -/
  exact_at_Khat : ∀ u : K_hat.Carrier, I.toFun u = K_top.zero ↔ ∃ ω : Form.Carrier, a.toFun ω = u
  /-- Surjectivity of `I : K_hat → K_top`. -/
  I_surj : ∀ y : K_top.Carrier, ∃ u : K_hat.Carrier, I.toFun u = y

/-- Complete structural computation theorem for MO-21923:
    (1) Trivial forms (`K̂^0(pt) ≅ ℤ`): `I` is injective and surjective.
    (2) Trivial `K_top` (`K̂^{-1}(pt) ≅ ℝ/ℤ`, `K̂^{-1}(S^{2m})`): `a` is surjective
        and `a ω₁ = a ω₂ ↔ ∃ x, ch x = ω₁ - ω₂`.
    (3) Trivial `K_prev` with a section `s` (`K̂^0(S^{2m}) ≅ K^0(S^{2m}) ⊕ Ω^{odd}/Im(d)`):
        `a` is injective and `(y, ω) ↦ s(y) + a(ω)` is a bijection `K_top × Form → K_hat`.
    (4) Gillet-Soule holomorphic arithmetic K-theory:
        (a) Surjective regulator `ρ` (`X = Spec ℂ`): `a = 0` and `I` is bijective.
        (b) Section `s` (`X = ℙ^n_ℂ`): every `u ∈ K_hat` writes as `s(y) + a(ω)`, and
            `s(y₁) + a(ω₁) = s(y₂) + a(ω₂) ↔ y₁ = y₂ ∧ ∃ x, ch(x) = ω₁ - ω₂`. -/
theorem main :
    (∀ E : DiffKExactSeq, (∀ ω : E.Form.Carrier, ω = E.Form.zero) →
      (∀ u v : E.K_hat.Carrier, E.I.toFun u = E.I.toFun v → u = v) ∧
      (∀ y : E.K_top.Carrier, ∃ u : E.K_hat.Carrier, E.I.toFun u = y)) ∧
    (∀ E : DiffKExactSeq, (∀ y : E.K_top.Carrier, y = E.K_top.zero) →
      (∀ u : E.K_hat.Carrier, ∃ ω : E.Form.Carrier, E.a.toFun ω = u) ∧
      (∀ ω₁ ω₂ : E.Form.Carrier,
        E.a.toFun ω₁ = E.a.toFun ω₂ ↔
          ∃ x : E.K_prev.Carrier, E.ch.toFun x = E.Form.add ω₁ (E.Form.neg ω₂))) ∧
    (∀ E : DiffKExactSeq,
      (∀ x : E.K_prev.Carrier, x = E.K_prev.zero) →
      ∀ s : AbHom E.K_top E.K_hat, (∀ y : E.K_top.Carrier, E.I.toFun (s.toFun y) = y) →
      (∀ ω₁ ω₂ : E.Form.Carrier, E.a.toFun ω₁ = E.a.toFun ω₂ → ω₁ = ω₂) ∧
      (∀ y₁ y₂ : E.K_top.Carrier, ∀ ω₁ ω₂ : E.Form.Carrier,
        E.K_hat.add (s.toFun y₁) (E.a.toFun ω₁) = E.K_hat.add (s.toFun y₂) (E.a.toFun ω₂) →
        y₁ = y₂ ∧ ω₁ = ω₂) ∧
      (∀ u : E.K_hat.Carrier, ∃ (y : E.K_top.Carrier) (ω : E.Form.Carrier),
        E.K_hat.add (s.toFun y) (E.a.toFun ω) = u)) ∧
    (∀ E : DiffKExactSeq,
      ((∀ ω : E.Form.Carrier, ∃ x : E.K_prev.Carrier, E.ch.toFun x = ω) →
        (∀ ω : E.Form.Carrier, E.a.toFun ω = E.K_hat.zero) ∧
        (∀ u v : E.K_hat.Carrier, E.I.toFun u = E.I.toFun v → u = v) ∧
        (∀ y : E.K_top.Carrier, ∃ u : E.K_hat.Carrier, E.I.toFun u = y)) ∧
      (∀ s : AbHom E.K_top E.K_hat, (∀ y : E.K_top.Carrier, E.I.toFun (s.toFun y) = y) →
        (∀ u : E.K_hat.Carrier, ∃ (y : E.K_top.Carrier) (ω : E.Form.Carrier),
          E.K_hat.add (s.toFun y) (E.a.toFun ω) = u) ∧
        (∀ y₁ y₂ : E.K_top.Carrier, ∀ ω₁ ω₂ : E.Form.Carrier,
          E.K_hat.add (s.toFun y₁) (E.a.toFun ω₁) = E.K_hat.add (s.toFun y₂) (E.a.toFun ω₂) ↔
          y₁ = y₂ ∧ ∃ x : E.K_prev.Carrier, E.ch.toFun x = E.Form.add ω₁ (E.Form.neg ω₂)))) := by
  sorry

end OMA.S_mo_21923
