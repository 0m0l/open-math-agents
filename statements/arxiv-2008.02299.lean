import Mathlib

/-!
# Secondary Fan, Theta Functions, and Moduli of Calabi-Yau Pairs: Hodge-Index, Integrality, and Stabilizer Lemmas

Source: https://arxiv.org/abs/2008.02299
(Paul Hacking, Sean Keel, and Tony Yue Yu, "Secondary fan, theta functions and moduli of
Calabi-Yau pairs", January 10, 2022: Proposition `prop:dimcount` (emptiness of `Q_n` for
`n ≥ 7` via the Hodge index theorem, plus sharpness at `n = 6`), Proposition `prop:normalize`
(integrality of split boundary theta functions and ideal closure), Remark `rem:stabilizer`
(non-trivial quotient torsion correcting Fulton's toric fiber bundle claim), and Lemma
`lem:boundary_E` (ideal property of positive tropical degree terms).)

Conventions mapped to Mathlib:
- A cycle of `n` `(-1)`-curves is encoded by its symmetric intersection pairing
  `cyclePair n : Fin n → Fin n → ℤ` with `-1` on the diagonal, `1` for cyclic neighbors, and
  `0` otherwise.
- The Lorentzian signature `(1, ρ)` Hodge-index bilinear form on `ℝ × (Fin ρ → ℝ)` is
  `minkowski u v = u.1 * v.1 - ∑ i, u.2 i * v.2 i`.
- For `rem:stabilizer`, we give both the general disjointness/torsion-quotient isomorphism
  and the concrete counterexample `N = ℤ × ℤ`, `N₁ = ℤ (1, 0)`, `N₂ = ℤ (1, 2)` where
  `N₁ ∩ N₂ = 0` yet `N / (N₁ ⊔ N₂)` has a non-trivial 2-torsion element.
- For `prop:normalize`, integrality over a subring `A ≤ A'` is Mathlib's `IsIntegral A x`.

Not stated:
- Moduli stacks of stable pairs, secondary/Mori fans, non-archimedean skeletons, Frobenius
  pairings, gluing of toric varieties, the dimension bounds `dim Q_n ≤ 10 - n` and
  `dim Q_n^dV ≤ 9 - n`, the localization isomorphism in `prop:normalize`, and the
  `Tor₁(N / (N₁ ⊕ N₂), ℂˣ)` isomorphism in `rem:stabilizer`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2008_02299

def cyclePair (n : ℕ) (i j : Fin n) : ℤ :=
  if i = j then -1
  else if (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val then 1
  else 0

def pairVec {n : ℕ} (x y : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, x i * y j * cyclePair n i j

def minkowski {ρ : ℕ} (u v : ℝ × (Fin ρ → ℝ)) : ℝ :=
  u.1 * v.1 - ∑ i : Fin ρ, u.2 i * v.2 i

def MainClaim : Prop :=
  (∀ (ρ : ℕ) (a b : ℝ × (Fin ρ → ℝ)),
    0 < minkowski a a →
    minkowski a b = 0 →
    minkowski b b ≤ 0 ∧ (minkowski b b = 0 → b = 0)) ∧
  (∀ (n : ℕ) (hn : 7 ≤ n),
    let e : Fin n → Fin n → ℤ := fun k i => if i = k then 1 else 0
    let a : Fin n → ℤ := fun i =>
      e ⟨0, by omega⟩ i + e ⟨1, by omega⟩ i + e ⟨2, by omega⟩ i
    let b : Fin n → ℤ := fun i =>
      e ⟨4, by omega⟩ i + e ⟨5, by omega⟩ i
    pairVec a a = 1 ∧ pairVec b b = 0 ∧ pairVec a b = 0) ∧
  (let a : Fin 6 → ℤ := fun i => if i.val = 0 ∨ i.val = 1 ∨ i.val = 2 then 1 else 0
   let b : Fin 6 → ℤ := fun i => if i.val = 4 ∨ i.val = 5 then 1 else 0
   pairVec a a = 1 ∧ pairVec b b = 0 ∧ pairVec a b = 1) ∧
  (∀ (A' : Type) [CommRing A'] (A : Subring A') (x y : A'),
    x + y ∈ A → x * y ∈ A →
    IsIntegral A x ∧ IsIntegral A y) ∧
  (∀ (R : Type) [CommRing R] (Γ : Type) (δ : Γ → ℤ)
    (mul : (Γ →₀ R) →ₗ[R] (Γ →₀ R) →ₗ[R] (Γ →₀ R)),
    (∀ P Q r, mul (Finsupp.single P 1) (Finsupp.single Q 1) r ≠ 0 →
      (0 < δ P → 0 < δ r) ∧ (0 < δ Q → 0 < δ r)) →
    let I : Submodule R (Γ →₀ R) :=
      { carrier := {f | ∀ P, f P ≠ 0 → 0 < δ P}
        zero_mem' := fun _ h => absurd rfl h
        add_mem' := fun {a b} ha hb P h => by
          by_cases h1 : a P = 0
          · exact hb P (by simpa [h1] using h)
          · exact ha P h1
        smul_mem' := fun c _ ha P h =>
          ha P (fun h0 => h (by simp [h0])) }
    (∀ f ∈ I, ∀ g : Γ →₀ R, mul f g ∈ I) ∧
    (∀ f : Γ →₀ R, ∀ g ∈ I, mul f g ∈ I)) ∧
  (∀ (N : Type) [AddCommGroup N] (N₁ N₂ : AddSubgroup N),
    N₁ ⊓ N₂ = ⊥ →
    Function.Injective (fun p : N₁ × N₂ => (p.1 : N) + (p.2 : N))) ∧
  (let N₁ : AddSubgroup (ℤ × ℤ) := AddSubgroup.zmultiples (1, 0)
   let N₂ : AddSubgroup (ℤ × ℤ) := AddSubgroup.zmultiples (1, 2)
   N₁ ⊓ N₂ = ⊥ ∧
   ∃ q : (ℤ × ℤ) ⧸ (N₁ ⊔ N₂), q ≠ 0 ∧ q + q = 0)

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2008_02299
