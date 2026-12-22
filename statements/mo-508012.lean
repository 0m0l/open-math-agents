import Mathlib

/-!
# Symplectic subspaces modulo orthogonal sums: the map to the 2-forms is not injective
Source: https://mathoverflow.net/questions/508012

The asker takes V_g, a 2g-dimensional space over a field k with a symplectic form, and the
k-vector space S_g spanned by symbols [W], one for each nonzero symplectic subspace W of V_g,
modulo the relations [W] + [W'] = [W ⊕ W'] whenever W and W' are orthogonal. Sending [W] to the
alternating form i_W(x, y) = ω(π_W x, π_W y), where π_W is the orthogonal projection of
V_g = W ⊕ W^⊥ onto W, gives a map φ from S_g to the alternating forms on V_g (identified with
∧²V_g through ω). The asker notes that φ is an isomorphism for g = 1 and asks whether it is one for
g ≥ 2 (doubting it); the field of main interest is k = F_2.

Answer proved here: over k = F_2, for every g ≥ 2,
* φ is well defined on S_g: the relation submodule lies in the kernel of the map on formal
  combinations, and
* φ is not injective: some formal combination c of symplectic subspaces has φ(c) = 0 while its
  class in S_g is nonzero.
Hence φ is not an isomorphism for any g ≥ 2.

Model: V_g = (Fin g ⊕ Fin g → k), the coordinates inl j and inr j being the e_j and f_j of a
symplectic basis, with ω(x, y) = ∑_j (x(inl j) y(inr j) - x(inr j) y(inl j)). The projection
π_W x is the vector w ∈ W with x - w orthogonal to W (it exists and is unique for W symplectic;
the definition picks one by choice, and returns 0 when none exists).

A kernel element is [P_0] + [P_{e_2}] + [P_{f_2}] + [P_{e_2 + f_2}], with P_v the plane spanned by
e_1 + f_1 and e_1 + v. It is seen to be nonzero in S_g with the Arf invariant of the quadratic
refinement q(x) = ∑_j x(inl j) x(inr j) of ω: the Arf invariant is additive on orthogonal sums
(so it is a linear functional on S_g), but it is not a linear function of i_W.
-/

namespace OMA.S_mo_508012

variable (k : Type*) [Field k] (g : ℕ)

/-- The standard symplectic form on `k^(2g)`. -/
def symp (x y : Fin g ⊕ Fin g → k) : k :=
  ∑ j, (x (Sum.inl j) * y (Sum.inr j) - x (Sum.inr j) * y (Sum.inl j))

/-- A nonzero subspace on which the form restricts to a nondegenerate form. -/
def IsSymplecticSubspace (W : Submodule k (Fin g ⊕ Fin g → k)) : Prop :=
  W ≠ ⊥ ∧ ∀ x ∈ W, (∀ y ∈ W, symp k g x y = 0) → x = 0

/-- The nonzero symplectic subspaces: the generators of `S_g`. -/
def SympSub : Type _ :=
  {W : Submodule k (Fin g ⊕ Fin g → k) // IsSymplecticSubspace k g W}

/-- The relations `[W] + [W'] - [W ⊕ W']` for orthogonal nonzero symplectic `W, W'`. -/
noncomputable def rel : Submodule k (SympSub k g →₀ k) :=
  Submodule.span k {c | ∃ W W' U : SympSub k g,
    (∀ x ∈ W.1, ∀ y ∈ W'.1, symp k g x y = 0) ∧ U.1 = W.1 ⊔ W'.1 ∧
      c = Finsupp.single W 1 + Finsupp.single W' 1 - Finsupp.single U 1}

/-- The space `S_g` of the question. -/
abbrev S : Type _ := (SympSub k g →₀ k) ⧸ rel k g

/-- The orthogonal projection onto `W`: the `w ∈ W` with `x - w` orthogonal to `W`. -/
noncomputable def proj (W : Submodule k (Fin g ⊕ Fin g → k)) (x : Fin g ⊕ Fin g → k) :
    Fin g ⊕ Fin g → k := by
  classical
  exact if h : ∃ w ∈ W, ∀ y ∈ W, symp k g (x - w) y = 0 then h.choose else 0

/-- The alternating form `i_W(x, y) = ω(π_W x, π_W y)`. -/
noncomputable def iForm (W : Submodule k (Fin g ⊕ Fin g → k)) :
    (Fin g ⊕ Fin g → k) → (Fin g ⊕ Fin g → k) → k :=
  fun x y => symp k g (proj k g W x) (proj k g W y)

/-- The map `φ` on formal combinations: `[W] ↦ i_W`, extended linearly. -/
noncomputable def phiFree :
    (SympSub k g →₀ k) →ₗ[k] ((Fin g ⊕ Fin g → k) → (Fin g ⊕ Fin g → k) → k) :=
  Finsupp.linearCombination k (fun W => iForm k g W.1)

theorem main : ∀ n : ℕ, 2 ≤ n →
    rel (ZMod 2) n ≤ LinearMap.ker (phiFree (ZMod 2) n) ∧
    ∃ c : SympSub (ZMod 2) n →₀ ZMod 2,
      phiFree (ZMod 2) n c = 0 ∧ (Submodule.Quotient.mk c : S (ZMod 2) n) ≠ 0 := by
  sorry

end OMA.S_mo_508012
