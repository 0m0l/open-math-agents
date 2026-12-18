import Mathlib.Init

/-!
# Rigidity of Morse differentials under a change of metric
Source: https://mathoverflow.net/questions/282262

The final question asks for restrictions on the Morse function or the two metrics
that force the two complexes to agree. Fix the critical points and their orientation
choices. In degree k, the Morse group is free over the integers on critical points of
index k. Thus its differential is represented by a matrix as in MorseComplex below.

A gap between occupied degrees is sufficient for any two Morse–Smale metrics:
if no two adjacent indices both occur, all the boundary matrices are zero.
In fact this is precisely the condition under which the ranks alone force uniqueness
among all square-zero differentials. The converse is algebraic and makes no assertion
that arbitrary such differentials arise from a change of metric on a given manifold.

We also prove rigidity when a continuation chain map is the identity on generators,
and give the exact effect of invertible changes of basis on cycles and boundaries.
-/

namespace OMA.S_mo_282262

/-- Sum of an integer-valued function over `Fin n`: `∑_{i : Fin n} f i`. -/
def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      f ⟨n, Nat.lt_succ_self n⟩

/-- Matrix-vector application `(A v)_i = ∑_j A i j * v j`. -/
def matVec {m n : Nat} (A : Fin m → Fin n → Int) (v : Fin n → Int) : Fin m → Int :=
  fun i => finSum (fun j => A i j * v j)

/-- Matrix multiplication `(A B)_{i,k} = ∑_j A i j * B j k`. -/
def matMul {m n p : Nat} (A : Fin m → Fin n → Int) (B : Fin n → Fin p → Int) :
    Fin m → Fin p → Int :=
  fun i k => finSum (fun j => A i j * B j k)

/-- The `n × n` identity matrix over `ℤ`. -/
def idMat (n : Nat) : Fin n → Fin n → Int :=
  fun i j => if i.val = j.val then 1 else 0

/-- Graded critical-point count `c : Nat → Nat` of a Morse function `f`. -/
abbrev CritProfile := Nat → Nat

/-- A Morse chain complex on a fixed critical-point profile `c`:
    in degree `k`, `d k : C_{k+1} → C_k` is a `c k × c (k + 1)` integer matrix
    satisfying `d k ∘ d (k + 1) = 0`. -/
structure MorseComplex (c : CritProfile) where
  d : (k : Nat) → Fin (c k) → Fin (c (k + 1)) → Int
  d_sq_zero : ∀ (k : Nat) (i : Fin (c k)) (j : Fin (c (k + 2))),
    matMul (d k) (d (k + 1)) i j = 0

/-- A chain map `Φ : C₁ → C₂` between two Morse complexes on the same critical-point profile `c`:
    `Φ_k ∘ d₁,k = d₂,k ∘ Φ_{k+1}` in every degree `k`. -/
structure ChainMap {c : CritProfile} (C₁ C₂ : MorseComplex c) where
  map : (k : Nat) → Fin (c k) → Fin (c k) → Int
  comm : ∀ (k : Nat) (i : Fin (c k)) (j : Fin (c (k + 1))),
    matMul (map k) (C₁.d k) i j = matMul (C₂.d k) (map (k + 1)) i j

/-- Two chain maps `Φ : C₁ → C₂` and `Ψ : C₂ → C₁` form a chain isomorphism
    if `Ψ_k ∘ Φ_k = I` and `Φ_k ∘ Ψ_k = I` in every degree `k`. -/
def IsChainIso {c : CritProfile} {C₁ C₂ : MorseComplex c}
    (Φ : ChainMap C₁ C₂) (Ψ : ChainMap C₂ C₁) : Prop :=
  (∀ (k : Nat) (i j : Fin (c k)), matMul (Ψ.map k) (Φ.map k) i j = idMat (c k) i j) ∧
  (∀ (k : Nat) (i j : Fin (c k)), matMul (Φ.map k) (Ψ.map k) i j = idMat (c k) i j)

/-- A degree-`k` chain `v : C_k` is a cycle if `d_{k-1}(v) = 0` (automatic for `k = 0`). -/
def IsCycle {c : CritProfile} (C : MorseComplex c) : (k : Nat) → (Fin (c k) → Int) → Prop
  | 0, _ => True
  | k + 1, v => ∀ i : Fin (c k), matVec (C.d k) v i = 0

/-- A degree-`k` chain `v : C_k` is a boundary if `v = d_k(w)` for some `w : C_{k+1}`. -/
def IsBoundary {c : CritProfile} (C : MorseComplex c) (k : Nat) (v : Fin (c k) → Int) : Prop :=
  ∃ w : Fin (c (k + 1)) → Int, ∀ i : Fin (c k), matVec (C.d k) w i = v i

/-- Homology equivalence `v ~ w` in `C_k`: `v - w` is a boundary. -/
def Homologous {c : CritProfile} (C : MorseComplex c) (k : Nat)
    (v w : Fin (c k) → Int) : Prop :=
  IsBoundary C k (fun i => v i - w i)

/-- An invertible family of degreewise matrices `(Φ, Ψ)` on a profile `c`
    (modeling a continuation map across metric changes / handle slides). -/
structure InvertibleFamily (c : CritProfile) where
  fwd : (k : Nat) → Fin (c k) → Fin (c k) → Int
  inv : (k : Nat) → Fin (c k) → Fin (c k) → Int
  left_inv : ∀ (k : Nat) (i j : Fin (c k)), matMul (inv k) (fwd k) i j = idMat (c k) i j
  right_inv : ∀ (k : Nat) (i j : Fin (c k)), matMul (fwd k) (inv k) i j = idMat (c k) i j

/-- Conjugated differential `Φ_k ∘ d_k ∘ Ψ_{k+1}` induced by an invertible family `(Φ, Ψ)`. -/
def conjDiff {c : CritProfile} (C : MorseComplex c) (F : InvertibleFamily c) (k : Nat) :
    Fin (c k) → Fin (c (k + 1)) → Int :=
  matMul (matMul (F.fwd k) (C.d k)) (F.inv (k + 1))

/-- A critical-point profile is *lacunary* if no two consecutive degrees both have critical points. -/
def IsLacunary (c : CritProfile) : Prop :=
  ∀ k : Nat, c k = 0 ∨ c (k + 1) = 0

/-- Two Morse complexes on the same profile `c` have identical differentials everywhere. -/
def SameDifferential {c : CritProfile} (C₁ C₂ : MorseComplex c) : Prop :=
  ∀ (k : Nat) (i : Fin (c k)) (j : Fin (c (k + 1))), C₁.d k i j = C₂.d k i j

/-- A Morse complex is *perfect* (zero differential) if `d_k = 0` in every degree `k`. -/
def IsPerfect {c : CritProfile} (C : MorseComplex c) : Prop :=
  ∀ (k : Nat) (i : Fin (c k)) (j : Fin (c (k + 1))), C.d k i j = 0

theorem main :
    (∀ {c : CritProfile} {C₁ C₂ : MorseComplex c} (Φ : ChainMap C₁ C₂) (Ψ : ChainMap C₂ C₁),
      IsChainIso Φ Ψ →
      (∀ (k : Nat) (v : Fin (c k) → Int), IsCycle C₁ k v → IsCycle C₂ k (matVec (Φ.map k) v)) ∧
      (∀ (k : Nat) (v : Fin (c k) → Int), IsBoundary C₁ k v → IsBoundary C₂ k (matVec (Φ.map k) v)) ∧
      (∀ (k : Nat) (v w : Fin (c k) → Int),
        Homologous C₁ k v w → Homologous C₂ k (matVec (Φ.map k) v) (matVec (Φ.map k) w)) ∧
      (∀ (k : Nat) (v : Fin (c k) → Int) (i : Fin (c k)),
        matVec (Ψ.map k) (matVec (Φ.map k) v) i = v i) ∧
      (∀ (k : Nat) (w : Fin (c k) → Int) (i : Fin (c k)),
        matVec (Φ.map k) (matVec (Ψ.map k) w) i = w i)) ∧
    (∀ {c : CritProfile} (C : MorseComplex c) (F : InvertibleFamily c),
      ∃ C' : MorseComplex c,
        (∀ (k : Nat) (i : Fin (c k)) (j : Fin (c (k + 1))), C'.d k i j = conjDiff C F k i j) ∧
        ∃ (Φ : ChainMap C C') (Ψ : ChainMap C' C), IsChainIso Φ Ψ) ∧
    (∀ c : CritProfile, IsLacunary c ↔
      ∀ (C₁ C₂ : MorseComplex c), SameDifferential C₁ C₂) ∧
    (∀ {c : CritProfile} {C₁ C₂ : MorseComplex c} (Φ : ChainMap C₁ C₂),
      (∀ (k : Nat) (i j : Fin (c k)), Φ.map k i j = idMat (c k) i j) →
      SameDifferential C₁ C₂) ∧
    (∀ {c : CritProfile} (C : MorseComplex c) (F : InvertibleFamily c),
      IsPerfect C →
      ∀ (k : Nat) (i : Fin (c k)) (j : Fin (c (k + 1))),
        conjDiff C F k i j = C.d k i j) := by
  sorry

end OMA.S_mo_282262
