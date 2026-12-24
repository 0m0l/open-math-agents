import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Metaplectic groups over non-archimedean local fields of characteristic > 2

Source: https://mathoverflow.net/questions/227440

Let `K` be a non-archimedean local field of characteristic `> 2`, and let
`p : Mp_{2n}(K) → Sp_{2n}(K)` be the double cover metaplectic extension of the symplectic group
`Sp_{2n}(K)` (`n ≥ 1`).

* **Q1**: With `H_{2n+1}(K)` the `(2n + 1)`-dimensional Heisenberg group (with standard symplectic
  action of `Sp_{2n}(K)`, pulled back to `Mp_{2n}(K)` via `p`), are `Mp_{2n}(K)` and
  `H_{2n+1}(K) ⋊ Mp_{2n}(K)` always non-linear groups (admitting no faithful finite-dimensional
  linear representation over any field)?
* **Q2**: Considering the Jacobi group `H_{2(n-1)+1}(K) ⋊ Sp_{2(n-1)}(K)` embedded in the standard
  way as a subgroup of `Sp_{2n}(K)` (for `n ≥ 2`, the stabilizer of a nonzero isotropic basis vector
  in `K^{2n}`), is `p⁻¹(H_{2(n-1)+1}(K) ⋊ Sp_{2(n-1)}(K))` isomorphic (as a topological group over
  the Jacobi group) to `H_{2(n-1)+1}(K) ⋊ Mp_{2(n-1)}(K)`?

Both Q1 and Q2 have an affirmative answer (together with existence of the metaplectic double cover
`p : Mp_{2n}(K) → Sp_{2n}(K)` for every `n ≥ 1`, ensuring non-vacuity).
-/

namespace OMA.S_mo_227440

universe u v

/-- A group homomorphism `p : Mp →* Sp_{2n}(K)` is a metaplectic double cover if `Mp` is a
Hausdorff topological group and `p` is a surjective two-sheeted central topological covering map
that does not split continuously. -/
def IsMetaplecticCover (K : Type u) [Field K] [TopologicalSpace K] (n : ℕ)
    (Mp : Type u) [Group Mp] [TopologicalSpace Mp]
    (p : Mp →* Matrix.symplecticGroup (Fin n) K) : Prop :=
  IsTopologicalGroup Mp ∧
    T2Space Mp ∧
    IsCoveringMap p ∧
    Function.Surjective p ∧
    p.ker ≤ Subgroup.center Mp ∧
    Nat.card p.ker = 2 ∧
    ¬ ∃ s : Matrix.symplecticGroup (Fin n) K →* Mp,
        Continuous s ∧ p.comp s = MonoidHom.id (Matrix.symplecticGroup (Fin n) K)

/-- A group `G` is linear (in universe `v`) if it admits an injective group homomorphism into
`GL_d(L)` for some field `L : Type v` and some `d : ℕ`. -/
def IsLinearGroup (G : Type u) [Group G] : Prop :=
  ∃ (L : Type v) (_ : Field L) (d : ℕ)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin d) L), Function.Injective ρ

/-- Coordinate embedding `(Fin m ⊕ Fin m) → (Fin (m + 1) ⊕ Fin (m + 1))` onto the orthogonal
complement of the first hyperbolic plane `span(e₀, f₀)`. -/
def innerIdx {m : ℕ} : Fin m ⊕ Fin m → Fin (m + 1) ⊕ Fin (m + 1)
  | Sum.inl i => Sum.inl i.succ
  | Sum.inr i => Sum.inr i.succ

/-- The standard Jacobi subgroup `J_m(K) = H_{2m+1}(K) ⋊ Sp_{2m}(K)` inside `Sp_{2(m+1)}(K)`,
realized as the stabilizer of the first isotropic basis vector `e₀ = inl 0`. -/
def jacobiSubgroup (K : Type u) [CommRing K] (m : ℕ) :
    Subgroup (Matrix.symplecticGroup (Fin (m + 1)) K) where
  carrier := { g | g.1.mulVec (Pi.single (Sum.inl 0) 1) = Pi.single (Sum.inl 0) 1 }
  one_mem' := Matrix.one_mulVec (Pi.single (Sum.inl 0) 1)
  mul_mem' {a b} ha hb :=
    (Matrix.mulVec_mulVec (Pi.single (Sum.inl 0) 1) a.1 b.1).symm.trans
      ((congrArg a.1.mulVec hb).trans ha)
  inv_mem' {a} ha :=
    (congrArg (a⁻¹).1.mulVec ha.symm).trans
      ((Matrix.mulVec_mulVec (Pi.single (Sum.inl 0) 1) (a⁻¹).1 a.1).trans
        ((congrArg (fun M : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) K =>
            M.mulVec (Pi.single (Sum.inl 0) 1))
          (congrArg Subtype.val (inv_mul_cancel a))).trans
          (Matrix.one_mulVec (Pi.single (Sum.inl 0) 1))))

/-- The `(2m + 1)`-dimensional Heisenberg normal subgroup `H_{2m+1}(K)` inside
`J_m(K) ≤ Sp_{2(m+1)}(K)`, consisting of elements fixing `e₀` and acting trivially on
`e₀⊥ / K e₀`. -/
def heisenbergSubgroup (K : Type u) [CommRing K] (m : ℕ) :
    Subgroup (Matrix.symplecticGroup (Fin (m + 1)) K) where
  carrier := { g | g ∈ jacobiSubgroup K m ∧
    ∀ s : Fin m ⊕ Fin m,
      g.1.mulVec (Pi.single (innerIdx s) 1) - Pi.single (innerIdx s) 1 ∈
        Set.range (fun c : K => Pi.single (Sum.inl (0 : Fin (m + 1))) c) }
  one_mem' := ⟨(jacobiSubgroup K m).one_mem, fun s =>
    ⟨0,
      have h1 : (1 : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) K).mulVec
          (Pi.single (innerIdx s) 1) - Pi.single (innerIdx s) 1 = 0 :=
        (congrArg (fun x : Fin (m + 1) ⊕ Fin (m + 1) → K => x - Pi.single (innerIdx s) 1)
          (Matrix.one_mulVec (Pi.single (innerIdx s) 1))).trans (sub_self _)
      (Pi.single_zero (Sum.inl (0 : Fin (m + 1)))).trans h1.symm⟩⟩
  mul_mem' {a b} ha hb := ⟨(jacobiSubgroup K m).mul_mem ha.1 hb.1, fun s =>
    let ⟨c, hc⟩ := hb.2 s
    let ⟨d, hd⟩ := ha.2 s
    ⟨c + d,
      have hbv : b.1.mulVec (Pi.single (innerIdx s) 1) =
          Pi.single (Sum.inl 0) c + Pi.single (innerIdx s) 1 := eq_add_of_sub_eq hc.symm
      have hav : a.1.mulVec (Pi.single (innerIdx s) 1) =
          Pi.single (Sum.inl 0) d + Pi.single (innerIdx s) 1 := eq_add_of_sub_eq hd.symm
      have ha0 : a.1.mulVec (Pi.single (Sum.inl 0) c) = Pi.single (Sum.inl 0) c :=
        have hs : c • Pi.single (Sum.inl (0 : Fin (m + 1))) (1 : K) = Pi.single (Sum.inl 0) c :=
          (Pi.single_smul' (Sum.inl (0 : Fin (m + 1))) c (1 : K)).symm.trans
            (congrArg (Pi.single (Sum.inl 0)) ((smul_eq_mul c 1).trans (mul_one c)))
        (congrArg a.1.mulVec hs.symm).trans
          ((Matrix.mulVec_smul a.1 c (Pi.single (Sum.inl 0) 1)).trans
            ((congrArg (c • ·) ha.1).trans hs))
      (Pi.single_add (f := fun _ : Fin (m + 1) ⊕ Fin (m + 1) => K)
        (Sum.inl (0 : Fin (m + 1))) c d).trans
        (eq_sub_of_add_eq
          ((Matrix.mulVec_mulVec (Pi.single (innerIdx s) 1) a.1 b.1).symm.trans
            ((congrArg a.1.mulVec hbv).trans
              ((Matrix.mulVec_add a.1 _ _).trans
                ((congrArg₂ (· + ·) ha0 hav).trans (add_assoc _ _ _).symm)))).symm)⟩⟩
  inv_mem' {a} ha := ⟨(jacobiSubgroup K m).inv_mem ha.1, fun s =>
    let ⟨c, hc⟩ := ha.2 s
    ⟨-c,
      have hav : a.1.mulVec (Pi.single (innerIdx s) 1) =
          Pi.single (Sum.inl 0) c + Pi.single (innerIdx s) 1 := eq_add_of_sub_eq hc.symm
      have hs : c • Pi.single (Sum.inl (0 : Fin (m + 1))) (1 : K) = Pi.single (Sum.inl 0) c :=
        (Pi.single_smul' (Sum.inl (0 : Fin (m + 1))) c (1 : K)).symm.trans
          (congrArg (Pi.single (Sum.inl 0)) ((smul_eq_mul c 1).trans (mul_one c)))
      have hai0 : (a⁻¹).1.mulVec (Pi.single (Sum.inl 0) c) = Pi.single (Sum.inl 0) c :=
        (congrArg (a⁻¹).1.mulVec hs.symm).trans
          ((Matrix.mulVec_smul (a⁻¹).1 c (Pi.single (Sum.inl 0) 1)).trans
            ((congrArg (c • ·) ((jacobiSubgroup K m).inv_mem ha.1)).trans hs))
      have hinv : (a⁻¹).1.mulVec (a.1.mulVec (Pi.single (innerIdx s) 1)) =
          Pi.single (innerIdx s) 1 :=
        (Matrix.mulVec_mulVec (Pi.single (innerIdx s) 1) (a⁻¹).1 a.1).trans
          ((congrArg (fun M : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) K =>
              M.mulVec (Pi.single (innerIdx s) 1))
            (congrArg Subtype.val (inv_mul_cancel a))).trans
            (Matrix.one_mulVec _))
      have hsum : Pi.single (Sum.inl 0) c + (a⁻¹).1.mulVec (Pi.single (innerIdx s) 1) =
          Pi.single (innerIdx s) 1 :=
        (congrArg₂ (· + ·) hai0.symm rfl).trans
          ((Matrix.mulVec_add (a⁻¹).1 _ _).symm.trans
            ((congrArg (a⁻¹).1.mulVec hav.symm).trans hinv))
      have hneg : (a⁻¹).1.mulVec (Pi.single (innerIdx s) 1) - Pi.single (innerIdx s) 1 =
          -Pi.single (Sum.inl 0) c :=
        sub_eq_of_eq_add (eq_neg_add_of_add_eq hsum)
      have hpn : Pi.single (M := fun _ => K) (Sum.inl (0 : Fin (m + 1))) (-c) =
          -Pi.single (M := fun _ => K) (Sum.inl (0 : Fin (m + 1))) c :=
        funext fun idx => (Pi.single_apply (Sum.inl 0) (-c) idx).trans
          (dite (idx = Sum.inl 0)
            (fun h => (if_pos h).trans (congrArg Neg.neg
              ((Pi.single_apply (Sum.inl 0) c idx).trans (if_pos h)).symm))
            (fun h => (if_neg h).trans (neg_zero.symm.trans (congrArg Neg.neg
              ((Pi.single_apply (Sum.inl 0) c idx).trans (if_neg h)).symm))))
      hpn.trans hneg.symm⟩⟩

/-- Block-diagonal embedding `Sp_{2m}(K) ↪ Sp_{2(m+1)}(K)` fixing `e₀` and `f₀` and acting in the
standard way on `e₀⊥ ∩ f₀⊥ ≅ K^{2m}`. -/
def spEmbedMatrix {K : Type u} [CommRing K] {m : ℕ}
    (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) :
    Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) K :=
  Matrix.of fun r c =>
    match r, c with
    | Sum.inl ⟨0, _⟩, Sum.inl ⟨0, _⟩ => 1
    | Sum.inr ⟨0, _⟩, Sum.inr ⟨0, _⟩ => 1
    | Sum.inl ⟨i + 1, hi⟩, Sum.inl ⟨j + 1, hj⟩ =>
        g (Sum.inl ⟨i, Nat.lt_of_succ_lt_succ hi⟩) (Sum.inl ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
    | Sum.inl ⟨i + 1, hi⟩, Sum.inr ⟨j + 1, hj⟩ =>
        g (Sum.inl ⟨i, Nat.lt_of_succ_lt_succ hi⟩) (Sum.inr ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
    | Sum.inr ⟨i + 1, hi⟩, Sum.inl ⟨j + 1, hj⟩ =>
        g (Sum.inr ⟨i, Nat.lt_of_succ_lt_succ hi⟩) (Sum.inl ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
    | Sum.inr ⟨i + 1, hi⟩, Sum.inr ⟨j + 1, hj⟩ =>
        g (Sum.inr ⟨i, Nat.lt_of_succ_lt_succ hi⟩) (Sum.inr ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
    | _, _ => 0

/-- The conjugation action of `Sp_{2m}(K)` on `H_{2m+1}(K)` inside
`J_m(K) = H_{2m+1}(K) ⋊ Sp_{2m}(K)`: `g` acts on `H_{2m+1}(K)` as conjugation by
`spEmbedMatrix g.1`. -/
def IsHeisenbergAction {K : Type u} [CommRing K] {m : ℕ}
    (φ : Matrix.symplecticGroup (Fin m) K →* MulAut (heisenbergSubgroup K m)) : Prop :=
  ∀ (g : Matrix.symplecticGroup (Fin m) K) (h : heisenbergSubgroup K m),
    ((φ g h).1 : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) K) =
      spEmbedMatrix g.1 * (h.1 : Matrix _ _ K) * spEmbedMatrix (g⁻¹).1

/-- Both Q1 and Q2 hold for every non-archimedean local field `K` of characteristic `> 2`:
(0) a metaplectic double cover `p : Mp_{2n}(K) → Sp_{2n}(K)` exists for every `n ≥ 1` (and the
    standard symplectic action `φ_n` of `Sp_{2n}(K)` on `H_{2n+1}(K)` exists);
(1) for every `n ≥ 1` and every metaplectic double cover `p : Mp_{2n}(K) → Sp_{2n}(K)`, neither
    `Mp_{2n}(K)` nor `H_{2n+1}(K) ⋊ Mp_{2n}(K)` is a linear group over any field;
(2) for every `m ≥ 1` (i.e. `n = m + 1 ≥ 2`) and every metaplectic double cover
    `p : Mp_{2(m+1)}(K) → Sp_{2(m+1)}(K)`, the preimage `p⁻¹(H_{2m+1}(K) ⋊ Sp_{2m}(K))` of the
    Jacobi subgroup is isomorphic as a topological group (compatibly with the covering maps) to
    `H_{2m+1}(K) ⋊ Mp_{2m}(K)` for a metaplectic double cover `p' : Mp_{2m}(K) → Sp_{2m}(K)`. -/
theorem main :
    ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
      [IsNonarchimedeanLocalField K],
      2 < ringChar K →
      (∀ n : ℕ, 1 ≤ n →
        (∃ (Mp : Type u) (_ : Group Mp) (_ : TopologicalSpace Mp)
          (p : Mp →* Matrix.symplecticGroup (Fin n) K),
          IsMetaplecticCover K n Mp p) ∧
        (∃ φ : Matrix.symplecticGroup (Fin n) K →* MulAut (heisenbergSubgroup K n),
          IsHeisenbergAction φ) ∧
        ∀ (Mp : Type u) [Group Mp] [TopologicalSpace Mp]
          (p : Mp →* Matrix.symplecticGroup (Fin n) K),
          IsMetaplecticCover K n Mp p →
          ¬ IsLinearGroup.{u, v} Mp ∧
          ∀ (φ : Matrix.symplecticGroup (Fin n) K →* MulAut (heisenbergSubgroup K n)),
            IsHeisenbergAction φ →
            ¬ IsLinearGroup.{u, v} (heisenbergSubgroup K n ⋊[φ.comp p] Mp)) ∧
      (∀ m : ℕ, 1 ≤ m →
        ∀ (Mp : Type u) [Group Mp] [TopologicalSpace Mp]
          (p : Mp →* Matrix.symplecticGroup (Fin (m + 1)) K),
          IsMetaplecticCover K (m + 1) Mp p →
          ∀ (φ : Matrix.symplecticGroup (Fin m) K →* MulAut (heisenbergSubgroup K m)),
            IsHeisenbergAction φ →
            ∃ (Mp' : Type u) (_ : Group Mp') (_ : TopologicalSpace Mp')
              (p' : Mp' →* Matrix.symplecticGroup (Fin m) K)
              (_ : IsMetaplecticCover K m Mp' p')
              (e : (heisenbergSubgroup K m ⋊[φ.comp p'] Mp') ≃*
                (jacobiSubgroup K m).comap p),
              Continuous (fun q : heisenbergSubgroup K m × Mp' =>
                e (SemidirectProduct.inl q.1 * SemidirectProduct.inr q.2)) ∧
              Continuous (fun y : (jacobiSubgroup K m).comap p =>
                ((e.symm y).left, (e.symm y).right)) ∧
              ∀ (h : heisenbergSubgroup K m) (x : Mp'),
                ((p (e (SemidirectProduct.inl h * SemidirectProduct.inr x)).1 :
                    Matrix.symplecticGroup (Fin (m + 1)) K) :
                  Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) K) =
                (h.1 : Matrix _ _ K) * spEmbedMatrix (p' x).1) := by
  sorry

end OMA.S_mo_227440
