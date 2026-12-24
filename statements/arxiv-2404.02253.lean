import Mathlib

/-!
# Tensor product decomposition of shifted quantum affine algebras for disconnected subdiagrams

Source: https://arxiv.org/abs/2404.02253 (Section 1.1, Definition `def:Uqmu` and
unnumbered Lemma `lem:UqJnonconnected` in `inflationv3.tex`).

Statement: For a symmetrizable generalized Cartan matrix `C` on `Fin n` with positive
symmetrizer `d`, a parameter `q ∈ ℂˣ` that is not a root of unity, a coweight shift
`μ : Fin n → ℤ`, a subset `J ⊆ Fin n`, and a subset `J' ⊆ J` such that `C j j' = 0`
for all `j ∈ J \ J'` and `j' ∈ J'`, multiplication induces a `ℂ`-algebra isomorphism
`U_q^{res_{J'}(μ)}(g_{J'}) ⊗[ℂ] U_q^{res_{J \ J'}(μ)}(g_{J \ J'}) ≃ₐ[ℂ] U_q^{res_J(μ)}(g_J)`.

Conventions mapped to Mathlib:
- Each shifted quantum affine algebra `UqMu C d q μ` is defined as a `RingQuot` of
  `FreeAlgebra ℂ (Gen K)` by the exact Drinfeld defining relations `(eq:CommPhi)`--`(eq:RelhPhi)`
  together with the vanishing conditions `φ_{i,r}^+ = 0` (`r < 0`), `φ_{i,r}^- = 0`
  (`r > μ i`), and explicit two-sided inverses for `φ_{i,0}^+` and `φ_{i,μ i}^-`.
- The formal exponential in `(eq:RelhPhi)` is encoded coefficientwise via `seqPow` and
  `expCoeff`, which agrees with `coeff n (exp (∑_{m ≥ 1} g m * z^m))` in any (possibly
  noncommutative) `ℂ`-algebra.
- The tensor product isomorphism is stated via the existence of a `ℂ`-algebra equivalence
  `e : UqMu (res J') ⊗[ℂ] UqMu (res (J \ J')) ≃ₐ[ℂ] UqMu (res J)` mapping every generator
  `g ⊗ₜ 1` (resp. `1 ⊗ₜ g`) to the corresponding generator of `UqMu (res J)` (so by
  multiplicativity `e (a ⊗ₜ b)` is the product of the images of `a` and `b`).
- Not stated: the triangular decomposition, the injectivity proposition for `ι_J^μ`,
  and the assumption that `C` is indecomposable of finite type (only the Cartan matrix
  axioms `C i i = 2`, `C i j ≤ 0` for `i ≠ j`, and symmetrizability `d_i C_{i,j} = d_j C_{j,i}`
  with `d_i > 0` are used).

Credit: @yhay81
-/

namespace OMA.S_arxiv_2404_02253

/-- `q`-integer `[k]_x = (x^k - x^{-k}) / (x - x^{-1})` in `ℂ`. -/
noncomputable def qInt (x : ℂˣ) (k : ℤ) : ℂ :=
  ((x : ℂ) ^ k - (x : ℂ) ^ (-k)) / ((x : ℂ) - (x : ℂ)⁻¹)

/-- `q`-factorial `[m]_x! = ∏_{r=1}^m [r]_x`. -/
noncomputable def qFact (x : ℂˣ) (m : ℕ) : ℂ :=
  ∏ r ∈ Finset.Icc 1 m, qInt x (r : ℤ)

/-- `q`-binomial coefficient `[p choose l]_x = [p]_x! / ([l]_x! [p - l]_x!)`. -/
noncomputable def qBinom (x : ℂˣ) (p l : ℕ) : ℂ :=
  qFact x p / (qFact x l * qFact x (p - l))

/-- Coefficient of `z^n` in `(∑_{m ≥ 0} g m * z^m)^k` in any (possibly noncommutative) ring. -/
def seqPow {A : Type} [Ring A] (g : ℕ → A) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, n => ∑ i ∈ Finset.range (n + 1), g i * seqPow g k (n - i)

/-- Coefficient of `z^n` in `exp(∑_{m ≥ 1} g m * z^m)` (when `g 0 = 0`). -/
noncomputable def expCoeff {A : Type} [Ring A] [Algebra ℂ A] (g : ℕ → A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℂ)⁻¹) • seqPow g k n

/-- Generators of the shifted quantum affine algebra associated to index type `K`. -/
inductive Gen (K : Type) : Type
  | xPos (i : K) (r : ℤ)
  | xNeg (i : K) (r : ℤ)
  | phiPos (i : K) (r : ℤ)
  | phiNeg (i : K) (r : ℤ)
  | invPhiPos (i : K)
  | invPhiNeg (i : K)
  | h (i : K) (m : {m : ℤ // m ≠ 0})

/-- The free `ℂ`-algebra on `Gen K`. -/
abbrev FreeUq (K : Type) := FreeAlgebra ℂ (Gen K)

/-- Helper for embedding a generator into `FreeUq K`. -/
def freeGen {K : Type} (g : Gen K) : FreeUq K :=
  FreeAlgebra.ι ℂ g

/-- Auxiliary positive `h`-sequence for `(eq:RelhPhi)`. -/
noncomputable def hSeqPos {K : Type} (d : K → ℕ) (q : ℂˣ) (i : K) (m : ℕ) : FreeUq K :=
  if hm : m = 0 then 0
  else (((q ^ d i : ℂˣ) : ℂ) - ((q ^ d i : ℂˣ) : ℂ)⁻¹) • freeGen (.h i ⟨(m : ℤ), by omega⟩)

/-- Auxiliary negative `h`-sequence for `(eq:RelhPhi)`. -/
noncomputable def hSeqNeg {K : Type} (d : K → ℕ) (q : ℂˣ) (i : K) (m : ℕ) : FreeUq K :=
  if hm : m = 0 then 0
  else -((((q ^ d i : ℂˣ) : ℂ) - ((q ^ d i : ℂˣ) : ℂ)⁻¹) • freeGen (.h i ⟨-(m : ℤ), by omega⟩))

/-- The `q`-Serre relation element `(eq:qSerre)` for a pair `i, j` and sign `sgn`. -/
noncomputable def qSerreElem {K : Type} (C : K → K → ℤ) (d : K → ℕ) (q : ℂˣ)
    (sgn : Bool) (i j : K) (r' : ℤ) (r : Fin (1 - C i j).toNat → ℤ) : FreeUq K :=
  let p := (1 - C i j).toNat
  let xGen : K → ℤ → FreeUq K := fun k s =>
    if sgn then freeGen (.xPos k s) else freeGen (.xNeg k s)
  ∑ π : Equiv.Perm (Fin p), ∑ ℓ : Fin (p + 1),
    ((-1 : ℂ) ^ ℓ.val * qBinom (q ^ d i) p ℓ.val) •
      ((List.ofFn (fun k : Fin ℓ.val => xGen i (r (π ⟨k.val, by omega⟩)))).prod *
        xGen j r' *
        (List.ofFn (fun k : Fin (p - ℓ.val) => xGen i (r (π ⟨ℓ.val + k.val, by omega⟩)))).prod)

/-- Defining relations `(eq:CommPhi)`--`(eq:RelhPhi)` of the shifted quantum affine algebra. -/
inductive UqRel {K : Type} [DecidableEq K] (C : K → K → ℤ) (d : K → ℕ) (q : ℂˣ) (μ : K → ℤ) :
    FreeUq K → FreeUq K → Prop
  | invPhiPos_left (i : K) :
      UqRel C d q μ (freeGen (.invPhiPos i) * freeGen (.phiPos i 0)) 1
  | invPhiPos_right (i : K) :
      UqRel C d q μ (freeGen (.phiPos i 0) * freeGen (.invPhiPos i)) 1
  | invPhiNeg_left (i : K) :
      UqRel C d q μ (freeGen (.invPhiNeg i) * freeGen (.phiNeg i (μ i))) 1
  | invPhiNeg_right (i : K) :
      UqRel C d q μ (freeGen (.phiNeg i (μ i)) * freeGen (.invPhiNeg i)) 1
  | phiPos_neg_zero (i : K) (r : ℤ) (hr : r < 0) :
      UqRel C d q μ (freeGen (.phiPos i r)) 0
  | phiNeg_gt_zero (i : K) (r : ℤ) (hr : μ i < r) :
      UqRel C d q μ (freeGen (.phiNeg i r)) 0
  | comm_phiPos_phiPos (i j : K) (r s : ℤ) :
      UqRel C d q μ (freeGen (.phiPos i r) * freeGen (.phiPos j s))
        (freeGen (.phiPos j s) * freeGen (.phiPos i r))
  | comm_phiNeg_phiNeg (i j : K) (r s : ℤ) :
      UqRel C d q μ (freeGen (.phiNeg i r) * freeGen (.phiNeg j s))
        (freeGen (.phiNeg j s) * freeGen (.phiNeg i r))
  | comm_phiPos_phiNeg (i j : K) (r s : ℤ) :
      UqRel C d q μ (freeGen (.phiPos i r) * freeGen (.phiNeg j s))
        (freeGen (.phiNeg j s) * freeGen (.phiPos i r))
  | phiPos_xPos (i j : K) (r : ℤ) :
      UqRel C d q μ (freeGen (.phiPos i 0) * freeGen (.xPos j r))
        (((q ^ d i : ℂˣ) : ℂ) ^ C i j • (freeGen (.xPos j r) * freeGen (.phiPos i 0)))
  | phiPos_xNeg (i j : K) (r : ℤ) :
      UqRel C d q μ (freeGen (.phiPos i 0) * freeGen (.xNeg j r))
        (((q ^ d i : ℂˣ) : ℂ) ^ (-C i j) • (freeGen (.xNeg j r) * freeGen (.phiPos i 0)))
  | phiNeg_xPos (i j : K) (r : ℤ) :
      UqRel C d q μ (freeGen (.phiNeg i (μ i)) * freeGen (.xPos j r))
        (((q ^ d i : ℂˣ) : ℂ) ^ (-C i j) • (freeGen (.xPos j r) * freeGen (.phiNeg i (μ i))))
  | phiNeg_xNeg (i j : K) (r : ℤ) :
      UqRel C d q μ (freeGen (.phiNeg i (μ i)) * freeGen (.xNeg j r))
        (((q ^ d i : ℂˣ) : ℂ) ^ C i j • (freeGen (.xNeg j r) * freeGen (.phiNeg i (μ i))))
  | h_xPos (i j : K) (m : {m : ℤ // m ≠ 0}) (r : ℤ) :
      UqRel C d q μ
        (freeGen (.h i m) * freeGen (.xPos j r) - freeGen (.xPos j r) * freeGen (.h i m))
        (((m.val : ℂ)⁻¹ * qInt (q ^ d i) (m.val * C i j)) • freeGen (.xPos j (m.val + r)))
  | h_xNeg (i j : K) (m : {m : ℤ // m ≠ 0}) (r : ℤ) :
      UqRel C d q μ
        (freeGen (.h i m) * freeGen (.xNeg j r) - freeGen (.xNeg j r) * freeGen (.h i m))
        ((-((m.val : ℂ)⁻¹ * qInt (q ^ d i) (m.val * C i j))) • freeGen (.xNeg j (m.val + r)))
  | xPos_xNeg (i j : K) (r s : ℤ) :
      UqRel C d q μ
        ((((q ^ d i : ℂˣ) : ℂ) - ((q ^ d i : ℂˣ) : ℂ)⁻¹) •
          (freeGen (.xPos i r) * freeGen (.xNeg j s) - freeGen (.xNeg j s) * freeGen (.xPos i r)))
        (if i = j then freeGen (.phiPos i (r + s)) - freeGen (.phiNeg j (r + s)) else 0)
  | xPos_supp (i j : K) (r s : ℤ) :
      UqRel C d q μ
        (freeGen (.xPos i (r + 1)) * freeGen (.xPos j s) -
          ((q ^ d i : ℂˣ) : ℂ) ^ C i j • (freeGen (.xPos j s) * freeGen (.xPos i (r + 1))))
        (((q ^ d i : ℂˣ) : ℂ) ^ C i j • (freeGen (.xPos i r) * freeGen (.xPos j (s + 1))) -
          freeGen (.xPos j (s + 1)) * freeGen (.xPos i r))
  | xNeg_supp (i j : K) (r s : ℤ) :
      UqRel C d q μ
        (freeGen (.xNeg i (r + 1)) * freeGen (.xNeg j s) -
          ((q ^ d i : ℂˣ) : ℂ) ^ (-C i j) • (freeGen (.xNeg j s) * freeGen (.xNeg i (r + 1))))
        (((q ^ d i : ℂˣ) : ℂ) ^ (-C i j) • (freeGen (.xNeg i r) * freeGen (.xNeg j (s + 1))) -
          freeGen (.xNeg j (s + 1)) * freeGen (.xNeg i r))
  | qSerre (sgn : Bool) (i j : K) (hij : i ≠ j) (r' : ℤ) (r : Fin (1 - C i j).toNat → ℤ) :
      UqRel C d q μ (qSerreElem C d q sgn i j r' r) 0
  | relPhiPos (i : K) (k : ℕ) :
      UqRel C d q μ (freeGen (.phiPos i (k : ℤ)))
        (freeGen (.phiPos i 0) * expCoeff (hSeqPos d q i) k)
  | relPhiNeg (i : K) (k : ℕ) :
      UqRel C d q μ (freeGen (.phiNeg i (μ i - (k : ℤ))))
        (freeGen (.phiNeg i (μ i)) * expCoeff (hSeqNeg d q i) k)

/-- The shifted quantum affine algebra `U_q^μ(g_K)`. -/
abbrev UqMu {K : Type} [DecidableEq K] (C : K → K → ℤ) (d : K → ℕ) (q : ℂˣ) (μ : K → ℤ) :=
  RingQuot (UqRel C d q μ)

/-- Image of a generator in `UqMu`. -/
def uqGen {K : Type} [DecidableEq K] (C : K → K → ℤ) (d : K → ℕ) (q : ℂˣ) (μ : K → ℤ)
    (g : Gen K) : UqMu C d q μ :=
  RingQuot.mkAlgHom ℂ (UqRel C d q μ) (freeGen g)

/-- Reindex a generator along an embedding `f : K₁ → K₂`. -/
def mapGen {K₁ K₂ : Type} (f : K₁ → K₂) : Gen K₁ → Gen K₂
  | .xPos i r => .xPos (f i) r
  | .xNeg i r => .xNeg (f i) r
  | .phiPos i r => .phiPos (f i) r
  | .phiNeg i r => .phiNeg (f i) r
  | .invPhiPos i => .invPhiPos (f i)
  | .invPhiNeg i => .invPhiNeg (f i)
  | .h i m => .h (f i) m

/-- For a symmetrizable generalized Cartan matrix `C` on `Fin n`, a non-root-of-unity
parameter `q ∈ ℂˣ`, a coweight shift `μ`, and a subset `J = J' ⊔ (J \ J')` with
`C j j' = 0` for all `j ∈ J \ J'` and `j' ∈ J'`, multiplication induces a `ℂ`-algebra
isomorphism `UqMu(J') ⊗[ℂ] UqMu(J \ J') ≃ₐ[ℂ] UqMu(J)`. -/
theorem main :
    ∀ (n : ℕ) (C : Fin n → Fin n → ℤ) (d : Fin n → ℕ) (q : ℂˣ) (μ : Fin n → ℤ)
      (J J' : Finset (Fin n)),
      (∀ i, 0 < d i) →
      (∀ i j, (d i : ℤ) * C i j = (d j : ℤ) * C j i) →
      (∀ i, C i i = 2) →
      (∀ i j, i ≠ j → C i j ≤ 0) →
      (∀ m : ℕ, 0 < m → (q : ℂ) ^ m ≠ 1) →
      (hsub : J' ⊆ J) →
      (∀ j ∈ J \ J', ∀ j' ∈ J', C j j' = 0) →
      let CJ : {i : Fin n // i ∈ J} → {i : Fin n // i ∈ J} → ℤ := fun i j => C i.val j.val
      let dJ : {i : Fin n // i ∈ J} → ℕ := fun i => d i.val
      let μJ : {i : Fin n // i ∈ J} → ℤ := fun i => μ i.val
      let C1 : {i : Fin n // i ∈ J'} → {i : Fin n // i ∈ J'} → ℤ := fun i j => C i.val j.val
      let d1 : {i : Fin n // i ∈ J'} → ℕ := fun i => d i.val
      let μ1 : {i : Fin n // i ∈ J'} → ℤ := fun i => μ i.val
      let C2 : {i : Fin n // i ∈ J \ J'} → {i : Fin n // i ∈ J \ J'} → ℤ := fun i j => C i.val j.val
      let d2 : {i : Fin n // i ∈ J \ J'} → ℕ := fun i => d i.val
      let μ2 : {i : Fin n // i ∈ J \ J'} → ℤ := fun i => μ i.val
      ∃ e : TensorProduct ℂ (UqMu C1 d1 q μ1) (UqMu C2 d2 q μ2) ≃ₐ[ℂ] UqMu CJ dJ q μJ,
        (∀ g : Gen {i : Fin n // i ∈ J'},
          e (TensorProduct.tmul ℂ (uqGen C1 d1 q μ1 g) 1) =
            uqGen CJ dJ q μJ (mapGen (fun i => ⟨i.val, hsub i.property⟩) g)) ∧
        (∀ g : Gen {i : Fin n // i ∈ J \ J'},
          e (TensorProduct.tmul ℂ 1 (uqGen C2 d2 q μ2 g)) =
            uqGen CJ dJ q μJ (mapGen (fun i => ⟨i.val, (Finset.mem_sdiff.mp i.property).1⟩) g)) := by
  sorry

end OMA.S_arxiv_2404_02253
