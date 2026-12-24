import Mathlib

/-!
# Questions related to compact complex curves, symmetric products and linear independence

Source: https://mathoverflow.net/questions/364817
Credit: @pankajarm

What is stated: Question 2 of the post, in both of its forms, with the answer yes. Let `X` be a
compact complex curve, `L` a very ample line bundle on `X` and `V = H^0(X, L)`. For distinct points
`z_1, ..., z_n` of `X` let `e i : V -> C` be evaluation of sections at `z_i` (in a trivialisation of
the fibre of `L`). The question asks whether the images in the projective space of
`H^0(Sym^{n-1} X, Sym^{n-1}(L))^*` of
(a) the points `p_i = [(z_1, ..., z_{i-1}, z_{i+1}, ..., z_n)]` of `Sym^{n-1} X`, and
(b) the points `p_i = [(z_i, ..., z_i)]` of `Sym^{n-1} X`
are linearly independent. `main` says: for every finite-dimensional complex vector space `V` and all
nonzero, pairwise non-proportional linear forms `e 1, ..., e n` on `V`,
(a) the `n` functions `v |-> prod_{j != i} e j v` on `V` are linearly independent over `C`, and
(b) the `n` functions `v |-> (e i v)^(n-1)` on `V` are linearly independent over `C`.
Reading choices: sections of `Sym^{n-1}(L)` on `Sym^{n-1} X` are the symmetric sections of the
exterior tensor power of `L` on `X^{n-1}`, that is the symmetric tensors in the `(n-1)`-st tensor
power of `V` (Kuenneth). The point `[(w_1, ..., w_{n-1})]` is sent to the class of the linear form
on symmetric tensors obtained by restricting the tensor product of the evaluations at the `w_k`.
Symmetric tensors are spanned by the powers of vectors `v` of `V`, on which this form takes the
value `prod_k (evaluation at w_k) v`. So a linear form on symmetric tensors is the same thing as
the function on `V` giving its values on the powers of `v`, this passage is linear and injective,
and the images of the points are linearly independent exactly when the functions in (a), resp. (b),
are. Since `L` is very ample, the evaluations at distinct points are nonzero (no base points) and
pairwise non-proportional (distinct points have distinct images in the projective space of `V^*`);
these are the only properties of the curve and of `L` that are used, so the hypotheses of `main` are
these two. The evaluations are defined up to nonzero scalars, which does not affect linear
independence. For `n = 1` the product in (a) is empty and the function is the constant `1`.
Asks left out: Question 1 (whether `Sym^{n-1}(L)` is very ample); the translation of Question 2
into the functions above (the reading choices) is not formalised.
-/

namespace OMA.S_mo_364817

theorem main :
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (n : ℕ)
      (e : Fin n → Module.Dual ℂ V),
      (∀ i, e i ≠ 0) → (∀ i j, i ≠ j → ∀ c : ℂ, e i ≠ c • e j) →
      LinearIndependent ℂ
          (fun (i : Fin n) (v : V) => ∏ j ∈ Finset.univ.erase i, e j v) ∧
        LinearIndependent ℂ (fun (i : Fin n) (v : V) => (e i v) ^ (n - 1)) := by sorry

end OMA.S_mo_364817
