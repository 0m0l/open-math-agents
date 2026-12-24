import Mathlib

/-!
# Bezout theorem for germs of holomorphic functions

Source: https://mathoverflow.net/questions/304954
Author: Dmitri Zaitsev

Let `f_1, ..., f_p, g_1, ..., g_q` be germs of holomorphic functions at `0` in `ℂ^{p+q}`. Assume
that the multiplicity `mult(f_1, ..., f_p)` is finite, let `V = {f_1 = ... = f_p = 0}` be the germ
of the zero variety of `f_1, ..., f_p`, and denote by `mult_V(g_1, ..., g_q)` the maximum number
of points in the fibers of the restriction `g|_V` near `0`, where `g = (g_1, ..., g_q)`. The
updated question asks whether

`mult(f_1, ..., f_p, g_1, ..., g_q) ≤ mult(f_1, ..., f_p) * mult_V(g_1, ..., g_q)`.

We formalize the local ring `HolomorphicGerm n` of holomorphic function germs at `0 ∈ ℂ^n`; the
local multiplicity `germMult h` of an `m`-tuple `h` in `HolomorphicGerm n` (`m ≤ n`) as the
infimum over `(n - m)`-tuples of `ℂ`-linear forms `l_j` of the `ℂ`-vector space length of
`HolomorphicGerm n ⧸ (h, l)` (which equals the local algebra codimension `dim_ℂ 𝒪_{p+q,0} / (f, g)`
when `m = n = p + q`, and equals the Hilbert-Samuel complete-intersection multiplicity of
`(f_1, ..., f_p)` at `0`, attained on generic transverse `q`-planes, when `m = p` and `n = p + q`);
and `restrictedFiberMult f g` as the germ-theoretic supremum of the fiber cardinalities
`encard {z ∈ W | F z = 0 ∧ G z = w}` as `W` shrinks over open neighborhoods of `0` for
representatives `F, G` of `f, g`.
-/

namespace OMA.S_mo_304954

/-- The local ring `𝒪_{ℂ^n, 0}` of germs of holomorphic functions at `0 ∈ ℂ^n`. -/
def HolomorphicGerm (n : ℕ) : Subring (Filter.Germ (nhds (0 : Fin n → ℂ)) ℂ) where
  carrier := {φ | ∃ (f : (Fin n → ℂ) → ℂ) (U : Set (Fin n → ℂ)),
    IsOpen U ∧ (0 : Fin n → ℂ) ∈ U ∧ DifferentiableOn ℂ f U ∧
    (↑f : Filter.Germ (nhds (0 : Fin n → ℂ)) ℂ) = φ}
  mul_mem' := fun ⟨f, U, hUo, hU0, hf, hfeq⟩ ⟨g, V, hVo, hV0, hg, hgeq⟩ =>
    ⟨f * g, U ∩ V, hUo.inter hVo, ⟨hU0, hV0⟩,
      (hf.mono Set.inter_subset_left).mul (hg.mono Set.inter_subset_right),
      hfeq ▸ hgeq ▸ rfl⟩
  one_mem' := ⟨1, Set.univ, isOpen_univ, Set.mem_univ _, differentiableOn_const 1, rfl⟩
  add_mem' := fun ⟨f, U, hUo, hU0, hf, hfeq⟩ ⟨g, V, hVo, hV0, hg, hgeq⟩ =>
    ⟨f + g, U ∩ V, hUo.inter hVo, ⟨hU0, hV0⟩,
      (hf.mono Set.inter_subset_left).add (hg.mono Set.inter_subset_right),
      hfeq ▸ hgeq ▸ rfl⟩
  zero_mem' := ⟨0, Set.univ, isOpen_univ, Set.mem_univ _, differentiableOn_const 0, rfl⟩
  neg_mem' := fun ⟨f, U, hUo, hU0, hf, hfeq⟩ =>
    ⟨-f, U, hUo, hU0, hf.neg, hfeq ▸ rfl⟩

/-- Embedding of constant holomorphic germs `ℂ →+* HolomorphicGerm n`. -/
noncomputable def constGermRingHom (n : ℕ) : ℂ →+* HolomorphicGerm n where
  toFun c := ⟨Filter.Germ.const c,
    fun _ => c, Set.univ, isOpen_univ, Set.mem_univ _, differentiableOn_const c, rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Canonical `ℂ`-algebra structure on `HolomorphicGerm n`. -/
noncomputable instance instAlgebraHolomorphicGerm (n : ℕ) :
    Algebra ℂ (HolomorphicGerm n) :=
  RingHom.toAlgebra (constGermRingHom n)

/-- The holomorphic germ at `0 ∈ ℂ^n` defined by a `ℂ`-linear form `l : (Fin n → ℂ) →ₗ[ℂ] ℂ`. -/
noncomputable def linearGerm {n : ℕ} (l : (Fin n → ℂ) →ₗ[ℂ] ℂ) : HolomorphicGerm n :=
  ⟨(↑(fun z : Fin n → ℂ => l z) : Filter.Germ (nhds (0 : Fin n → ℂ)) ℂ),
    fun z => l z, Set.univ, isOpen_univ, Set.mem_univ _,
    l.toContinuousLinearMap.differentiable.differentiableOn, rfl⟩

/-- Local multiplicity at `0 ∈ ℂ^n` of an `m`-tuple of holomorphic germs `h`, obtained by slicing
with `n - m` linear forms through `0`. -/
noncomputable def germMult {n m : ℕ} (h : Fin m → HolomorphicGerm n) : ℕ∞ :=
  ⨅ l : Fin (n - m) → ((Fin n → ℂ) →ₗ[ℂ] ℂ),
    Module.length ℂ
      (HolomorphicGerm n ⧸
        Ideal.span (Set.range h ∪ Set.range fun j => linearGerm (l j)))

/-- Maximum number of points near `0` in a fiber of the restriction `g|_V` of `g = (g_1, ..., g_q)`
to the zero-variety germ `V = {f_1 = ... = f_p = 0}`. -/
noncomputable def restrictedFiberMult {p q : ℕ}
    (f : Fin p → HolomorphicGerm (p + q)) (g : Fin q → HolomorphicGerm (p + q)) : ℕ∞ :=
  ⨅ F : {F : (Fin (p + q) → ℂ) → (Fin p → ℂ) //
          ∀ i, (↑(fun z => F z i) : Filter.Germ (nhds (0 : Fin (p + q) → ℂ)) ℂ) = (f i).1},
  ⨅ G : {G : (Fin (p + q) → ℂ) → (Fin q → ℂ) //
          ∀ j, (↑(fun z => G z j) : Filter.Germ (nhds (0 : Fin (p + q) → ℂ)) ℂ) = (g j).1},
  ⨅ W : {W : Set (Fin (p + q) → ℂ) // IsOpen W ∧ (0 : Fin (p + q) → ℂ) ∈ W},
  ⨆ w : Fin q → ℂ,
    Set.encard {z ∈ W.1 | F.1 z = 0 ∧ G.1 z = w}

theorem main :
    ∀ (p q : ℕ) (f : Fin p → HolomorphicGerm (p + q)) (g : Fin q → HolomorphicGerm (p + q)),
      germMult f ≠ ⊤ →
      germMult (Fin.addCases f g) ≤ germMult f * restrictedFiberMult f g := by
  sorry

end OMA.S_mo_304954
