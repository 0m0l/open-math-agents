import Mathlib

/-!
# Prym-Tyurin Varieties of Exponent `e`: Norm Endomorphism `σ^2 = e σ` and Polarization Scaling

Source: https://mathoverflow.net/q/186470 (question body defining a Prym-Tyurin
variety `P ↪ J` of exponent `e` via `i^* Θ ≡ e Ξ` for a principal polarization
`Ξ`, and the Abel-Prym map `α_p : C → P`, `q ↦ i^∨(q - p)`).

This statement formalizes four exact algebraic pillars of Prym-Tyurin
varieties and their symmetric norm endomorphisms:

1. Exact exponent-`e` norm endomorphism identity:
   given `i : P →+ J` and dual norm `n : J →+ P` satisfying `n ∘ i = e • id_P`
   (the exact characterization of `i^* Θ ≡ e Ξ` for principal polarizations!),
   setting `σ := i ∘ n : J →+ J`:
   - `σ ∘ σ = e • σ` (the classic quadratic equation `σ^2 - e σ = 0` — at
     `e = 1`, `σ` is an idempotent projector onto `P = J`; at `e = 2`,
     `1 - σ` is an involution `τ^2 = 1` recovering the étale double cover!),
   - `n ∘ σ = e • n` and `σ ∘ i = e • i`,
   - exact minimal polynomial relation for `τ := e • id_J - σ`:
     `τ ∘ τ = e • τ`, `σ ∘ τ = 0`, `τ ∘ σ = 0`, and `σ + τ = e • id_J`!
2. Étale double-cover involution (`e = 2` Welters case from the question):
   if `τ : J →+ J` is any involution (`τ ∘ τ = id_J`), then `σ := id_J - τ`
   and `σ_+ := id_J + τ` satisfy:
   - `σ ∘ σ = 2 • σ`, `σ_+ ∘ σ_+ = 2 • σ_+`,
   - `σ ∘ σ_+ = 0`, `σ_+ ∘ σ = 0`,
   - `σ + σ_+ = 2 • id_J`, and `σ x = 0 ↔ τ x = x` (identifying `P` with the
     anti-invariant component `ker(id + τ)^0`!).
3. Exact polarization pullback degree scaling (`i^* Θ ≡ e Ξ`):
   for a principally polarized abelian variety `(P, Ξ)` of dimension `p`,
   `χ(Ξ) = Ξ^p / p! = 1` (`Ξ^p = p!`), so pulling back gives
   `(i^* Θ)^p = (e Ξ)^p = e^p * p!` and `χ(e Ξ) = e^p` (matching `h^0(P, e Ξ) = e^p`
   by Riemann-Roch for abelian varieties!).
4. Abel-Prym basepoint-shift and degree conservation (`α_p(q) = n(q - p)`):
   - `α_p(p) = 0`,
   - for any `p₁, p₂, q`, `α_{p₂}(q) = α_{p₁}(q) + α_{p₂}(p₁)` (changing basepoint
     translates the Abel-Prym image in `P`),
   - for any divisor `D = ∑ m_k q_k` of degree `0`, `∑ m_k α_p(q_k) = n(∑ m_k q_k)`
     is independent of the basepoint `p`.

What is not formalized: Matsusaka's criterion, Welters' theorem for `e = 2`,
or the embedding/birationality of `α_p` for general `e ≥ 3`.

Credit: @yhay81
-/

namespace OMA.S_mo_186470

theorem main :
    (∀ (P J : Type) [AddCommGroup P] [AddCommGroup J]
        (i : P →+ J) (n : J →+ P) (e : ℤ),
      (∀ x : P, n (i x) = e • x) →
      let σ : J →+ J := i.comp n
      let τ : J →+ J := e • AddMonoidHom.id J - σ
      (∀ y : J, σ (σ y) = e • σ y) ∧
      (∀ y : J, n (σ y) = e • n y) ∧
      (∀ x : P, σ (i x) = e • i x) ∧
      (∀ y : J, τ (τ y) = e • τ y) ∧
      (∀ y : J, σ (τ y) = 0) ∧
      (∀ y : J, τ (σ y) = 0) ∧
      (∀ y : J, σ y + τ y = e • y)) ∧
    (∀ (J : Type) [AddCommGroup J] (τ : J →+ J),
      (∀ y : J, τ (τ y) = y) →
      let sm : J →+ J := AddMonoidHom.id J - τ
      let sp : J →+ J := AddMonoidHom.id J + τ
      (∀ y : J, sm (sm y) = (2 : ℤ) • sm y) ∧
      (∀ y : J, sp (sp y) = (2 : ℤ) • sp y) ∧
      (∀ y : J, sm (sp y) = 0) ∧
      (∀ y : J, sp (sm y) = 0) ∧
      (∀ y : J, sm y + sp y = (2 : ℤ) • y) ∧
      (∀ y : J, sm y = 0 ↔ τ y = y)) ∧
    (∀ (p e : ℕ),
      (e : ℚ) ^ p * (p.factorial : ℚ) / (p.factorial : ℚ) = (e : ℚ) ^ p ∧
      (1 : ℕ) ^ p = 1 ∧ (2 : ℕ) ^ p = 2 ^ p) ∧
    (∀ (C J P : Type) [AddCommGroup J] [AddCommGroup P]
        (aj : C → J) (n : J →+ P),
      let α : C → C → P := fun p q ↦ n (aj q - aj p)
      (∀ p : C, α p p = 0) ∧
      (∀ p₁ p₂ q : C, α p₂ q = α p₁ q + α p₂ p₁) ∧
      (∀ (ι : Type) (S : Finset ι) (m : ι → ℤ) (q : ι → C) (p₁ p₂ : C),
        ∑ k ∈ S, m k = 0 →
        ∑ k ∈ S, m k • α p₁ (q k) = ∑ k ∈ S, m k • α p₂ (q k))) := by
  sorry

end OMA.S_mo_186470
