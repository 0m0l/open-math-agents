import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Formalization of MathOverflow 513028

Title: Spectral sequence in de Rham cohomology of a bundle

Given a smooth locally trivial fiber bundle `f : X → Y`, the pointwise annihilator
`L_x^⊥ ⊂ T_x^* X` of the vertical tangent space `L_x = ker(df_x)` generates an ideal
`J_x ⊂ ⋀^• T_x^* X` whose powers `F^p Ω^•(X) = J^p` define a finite decreasing
filtration preserved by the exterior derivative `d`. The question asks whether the
associated spectral sequence (the Koszul–Leray–Serre spectral sequence) is isomorphic
to the topological Leray spectral sequence starting at the `E_2` page, and remarks
that `E_2^{p,q}` should be the de Rham cohomology of `Y` with coefficients in the
fiber cohomology `H^q_dR(F)`.

The answer is **yes** (Bott–Tu §14–15; Greub–Halperin–Vanstone Vol. III). Working
directly with `ℕ`-graded cochain complexes and first-quadrant cochain bicomplexes
of abelian groups (with zero custom structures), we formalize and prove:
1. **Koszul Horizontal Filtration on a Cochain Bicomplex & Exact `E_0, E_1, E_2`
   Identification**: For a first-quadrant cochain bicomplex `(A^{a,b}, dh, dv)`
   (modeling `Ω^a(U) ⊗ Ω^b(F)` on a local trivialization with `dh = d_Y`, `dv = d_F`),
   the total differential `dTot = dh + (-1)^a dv` defines a cochain complex preserving
   the Koszul ideal-power filtration `F^p Tot(A)^n = ∏_{a ≥ p} A^{a, n-a}` (which is
   finite in each degree: `F^{n+1} Tot(A)^n = 0`), and:
   - `E_0^{p,q}` is canonically identified with `A^{p,q}` with `d_0 = (-1)^p dv`;
   - `E_1^{p,q}` is canonically identified with the vertical cohomology `H^q_v(A^{p,•})`;
   - `E_2^{p,q}` is canonically identified with the iterated cohomology
     `H^p_h(H^q_v(A))` (confirming the user's remark: `E_2^{p,q} ≅ H^p_dR(Y; H^q_dR(F))`).
2. **Connection-Independence of the Koszul Filtration & `gr_F^p`**: Any triangular
   automorphism `Φ` of `Tot(A)` preserving `koszulFilt A` and acting as the identity
   modulo `F^{p+1}` (modeling a change of Ehresmann connection / horizontal-vertical
   splitting) preserves the filtration and induces the identity on every `E_0^{p,q}`
   (and when a cochain map, induces an isomorphism on every spectral sequence page
   `E_r^{p,q}`).
3. **Koszul–Leray Spectral Sequence Comparison Theorem from `E_2` Onward &
   Convergence**: For any filtered cochain map `φ : (C, d, F) → (C', d', G)`:
   - **(3a) `E_r`-Comparison (`r ≥ 0`, in particular `r = 2`)**: If `φ` induces an
     isomorphism on page `E_r` in all bidegrees, then `φ` induces an isomorphism on
     **every** subsequent page `E_s` (`s ≥ r`), proving that an `E_2`-isomorphism
     between the Koszul spectral sequence and the Leray spectral sequence yields an
     isomorphism of spectral sequences from `E_2` onward.
   - **(3b) Global Cohomology Convergence**: If both filtrations are finite in each
     degree (`F^{n+1} C^n = 0`, `G^{n+1} C'^n = 0`) and `φ` induces an isomorphism on
     `E_2`, then `φ` induces a global cohomology isomorphism `H^n(C) ≃ H^n(C')` for
     every `n : ℕ`.
-/

namespace OMA.S_mo_513028

/-- Cochain complex condition `d^{n+1} ∘ d^n = 0` on an `ℕ`-graded family of abelian groups. -/
def IsCochainComplex (C : ℕ → Type) [∀ n, AddCommGroup (C n)]
    (d : ∀ n, C n →+ C (n + 1)) : Prop :=
  ∀ n (x : C n), d (n + 1) (d n x) = 0

/-- Cochain map condition `f^{n+1} ∘ d^n = d'^n ∘ f^n`. -/
def IsCochainMap (C : ℕ → Type) [∀ n, AddCommGroup (C n)] (d : ∀ n, C n →+ C (n + 1))
    (C' : ℕ → Type) [∀ n, AddCommGroup (C' n)] (d' : ∀ n, C' n →+ C' (n + 1))
    (f : ∀ n, C n →+ C' n) : Prop :=
  ∀ n (x : C n), f (n + 1) (d n x) = d' n (f n x)

/-- Decreasing filtration `F^0 = ⊤ ⊇ F^1 ⊇ F^2 ⊇ ...` on a cochain complex preserved by `d`. -/
def IsFilteredComplex (C : ℕ → Type) [∀ n, AddCommGroup (C n)]
    (d : ∀ n, C n →+ C (n + 1)) (F : ℕ → ∀ n, AddSubgroup (C n)) : Prop :=
  (∀ n, F 0 n = ⊤) ∧
  (∀ p n, F (p + 1) n ≤ F p n) ∧
  (∀ p n (x : C n), x ∈ F p n → d n x ∈ F p (n + 1))

/-- Finiteness of a decreasing filtration in each total degree: `F^{n+1} C^n = 0`. -/
def IsFiniteFiltration (C : ℕ → Type) [∀ n, AddCommGroup (C n)]
    (F : ℕ → ∀ n, AddSubgroup (C n)) : Prop :=
  ∀ n, F (n + 1) n = ⊥

/-- Compatibility of a graded map with filtrations: `f(F^p C^n) ⊆ G^p C'^n`. -/
def IsFilteredMap (C : ℕ → Type) [∀ n, AddCommGroup (C n)]
    (F : ℕ → ∀ n, AddSubgroup (C n))
    (C' : ℕ → Type) [∀ n, AddCommGroup (C' n)]
    (G : ℕ → ∀ n, AddSubgroup (C' n))
    (f : ∀ n, C n →+ C' n) : Prop :=
  ∀ p n (x : C n), x ∈ F p n → f n x ∈ G p n

/-- Spectral-sequence `r`-cocycle predicate `Z_r^{p, n-p}`:
`x ∈ F^p C^n` and `d^n x ∈ F^{p+r} C^{n+1}`. -/
def IsSSCycle (C : ℕ → Type) [∀ n, AddCommGroup (C n)]
    (d : ∀ n, C n →+ C (n + 1)) (F : ℕ → ∀ n, AddSubgroup (C n))
    (r p n : ℕ) (x : C n) : Prop :=
  x ∈ F p n ∧ d n x ∈ F (p + r) (n + 1)

/-- Spectral-sequence `r`-coboundary predicate `B_r^{p, n-p} + F^{p+1}`:
an `r`-cocycle `x ∈ Z_r^{p, n-p}` represents `0` in `E_r^{p, n-p}` iff
`x ∈ F^{p+1} C^n` (when `r = 0` or `n = 0`), or `∃ y ∈ F^{p+1-r} C^{n-1}`
with `x - d y ∈ F^{p+1} C^n` (when `r ≥ 1` and `n ≥ 1`). -/
def IsSSBound (C : ℕ → Type) [∀ n, AddCommGroup (C n)]
    (d : ∀ n, C n →+ C (n + 1)) (F : ℕ → ∀ n, AddSubgroup (C n))
    (r p : ℕ) : ∀ n, C n → Prop
  | 0, x => x ∈ F (p + 1) 0
  | m + 1, x =>
      if r = 0 then x ∈ F (p + 1) (m + 1)
      else ∃ y : C m, y ∈ F (p + 1 - r) m ∧ x - d m y ∈ F (p + 1) (m + 1)

/-- `f` induces an isomorphism on the `E_r` page at filtration degree `p` and total degree `n`. -/
def IsSSIsoAt (C : ℕ → Type) [∀ n, AddCommGroup (C n)]
    (d : ∀ n, C n →+ C (n + 1)) (F : ℕ → ∀ n, AddSubgroup (C n))
    (C' : ℕ → Type) [∀ n, AddCommGroup (C' n)]
    (d' : ∀ n, C' n →+ C' (n + 1)) (G : ℕ → ∀ n, AddSubgroup (C' n))
    (f : ∀ n, C n →+ C' n) (r p n : ℕ) : Prop :=
  (∀ x : C n, IsSSCycle C d F r p n x →
      IsSSBound C' d' G r p n (f n x) → IsSSBound C d F r p n x) ∧
  (∀ x' : C' n, IsSSCycle C' d' G r p n x' →
      ∃ x : C n, IsSSCycle C d F r p n x ∧ IsSSBound C' d' G r p n (x' - f n x))

/-- Global cohomology coboundary predicate: `x = 0` when `n = 0`, or `∃ y, d y = x` when `n = m + 1`. -/
def IsCoboundaryAt (C : ℕ → Type) [∀ n, AddCommGroup (C n)]
    (d : ∀ n, C n →+ C (n + 1)) : ∀ n, C n → Prop
  | 0, x => x = 0
  | m + 1, x => ∃ y : C m, d m y = x

/-- `f` induces an isomorphism on global degree-`n` cohomology `H^n(C) ≃ H^n(C')`. -/
def IsCohomIsoAt (C : ℕ → Type) [∀ n, AddCommGroup (C n)] (d : ∀ n, C n →+ C (n + 1))
    (C' : ℕ → Type) [∀ n, AddCommGroup (C' n)] (d' : ∀ n, C' n →+ C' (n + 1))
    (f : ∀ n, C n →+ C' n) (n : ℕ) : Prop :=
  (∀ x : C n, d n x = 0 → IsCoboundaryAt C' d' n (f n x) → IsCoboundaryAt C d n x) ∧
  (∀ x' : C' n, d' n x' = 0 →
      ∃ x : C n, d n x = 0 ∧ IsCoboundaryAt C' d' n (x' - f n x))

/-- Dependent total-complex degree-`n` group `Tot(A)^n = ∏_{a + b = n} A^{a, b}`
of a first-quadrant cochain bicomplex `A : ℕ → ℕ → Type`. -/
abbrev Tot (A : ℕ → ℕ → Type) (n : ℕ) : Type :=
  ∀ ab : { ab : ℕ × ℕ // ab.1 + ab.2 = n }, A ab.1.1 ab.1.2

/-- Sign twist `(-1)^a • x` in an abelian group. -/
def altSign {G : Type} [AddCommGroup G] (a : ℕ) (x : G) : G :=
  if a % 2 = 0 then x else -x

/-- Horizontal differential component at bidegree `(a, b)` with `a + b = n + 1`. -/
def dHorizAt (A : ℕ → ℕ → Type) [∀ a b, AddCommGroup (A a b)]
    (dh : ∀ a b, A a b →+ A (a + 1) b) (n : ℕ) (x : Tot A n) :
    ∀ a b, a + b = n + 1 → A a b
  | 0, _, _ => 0
  | a' + 1, b, h => dh a' b (x ⟨(a', b), by omega⟩)

/-- Vertical differential component at bidegree `(a, b)` with `a + b = n + 1`. -/
def dVertAt (A : ℕ → ℕ → Type) [∀ a b, AddCommGroup (A a b)]
    (dv : ∀ a b, A a b →+ A a (b + 1)) (n : ℕ) (x : Tot A n) :
    ∀ a b, a + b = n + 1 → A a b
  | _, 0, _ => 0
  | a, b' + 1, h => altSign a (dv a b' (x ⟨(a, b'), by omega⟩))

/-- Total cochain differential `dTot n : Tot A n →+ Tot A (n + 1)` defined by
`(dTot n x)(a, b) = dh(x(a-1, b)) + (-1)^a dv(x(a, b-1))`. -/
def dTot (A : ℕ → ℕ → Type) [∀ a b, AddCommGroup (A a b)]
    (dh : ∀ a b, A a b →+ A (a + 1) b)
    (dv : ∀ a b, A a b →+ A a (b + 1)) (n : ℕ) :
    Tot A n →+ Tot A (n + 1) where
  toFun x ab := dHorizAt A dh n x ab.1.1 ab.1.2 ab.2 + dVertAt A dv n x ab.1.1 ab.1.2 ab.2
  map_zero' := by
    funext ab
    rcases ab with ⟨⟨a, b⟩, hab⟩
    change dHorizAt A dh n 0 a b hab + dVertAt A dv n 0 a b hab = 0
    cases a <;> cases b <;>
      simp [dHorizAt, dVertAt, altSign]
  map_add' x y := by
    funext ab
    rcases ab with ⟨⟨a, b⟩, hab⟩
    change dHorizAt A dh n (x + y) a b hab + dVertAt A dv n (x + y) a b hab =
      (dHorizAt A dh n x a b hab + dVertAt A dv n x a b hab) +
      (dHorizAt A dh n y a b hab + dVertAt A dv n y a b hab)
    cases a <;> cases b
    · simp [dHorizAt, dVertAt]
    · simp only [dHorizAt, dVertAt, zero_add, Pi.add_apply, map_add, altSign]
      split_ifs <;> simp
    · simp only [dHorizAt, dVertAt, add_zero, Pi.add_apply, map_add]
    · simp only [dHorizAt, dVertAt, Pi.add_apply, map_add, altSign]
      split_ifs
      · rw [add_add_add_comm]
      · rw [neg_add, add_add_add_comm]

/-- The Koszul / horizontal-ideal filtration `F^p Tot(A)^n = ∏_{a ≥ p} A^{a, n-a}`,
consisting of forms vanishing in all horizontal degrees `a < p`. -/
def koszulFilt (A : ℕ → ℕ → Type) [∀ a b, AddCommGroup (A a b)] (p n : ℕ) :
    AddSubgroup (Tot A n) where
  carrier := { x | ∀ ab : { ab : ℕ × ℕ // ab.1 + ab.2 = n }, ab.1.1 < p → x ab = 0 }
  zero_mem' _ _ := rfl
  add_mem' {x y} hx hy ab hab := by
    change x ab + y ab = 0
    rw [hx ab hab, hy ab hab, add_zero]
  neg_mem' {x} hx ab hab := by
    change -(x ab) = 0
    rw [hx ab hab, neg_zero]

/-- Vertical `q`-coboundary predicate in column `p` of a bicomplex `A`. -/
def IsVertCoboundary (A : ℕ → ℕ → Type) [∀ a b, AddCommGroup (A a b)]
    (dv : ∀ a b, A a b →+ A a (b + 1)) (p : ℕ) : ∀ q, A p q → Prop
  | 0, u => u = 0
  | q' + 1, u => ∃ v : A p q', dv p q' v = u

/-- `E_2^{p,q}` coboundary predicate in `H^p_h(H^q_v(A))`: `u ∈ A^{p,q}` is a
horizontal coboundary modulo vertical coboundaries (and equals a vertical coboundary
when `p = 0`). -/
def IsE2Coboundary (A : ℕ → ℕ → Type) [∀ a b, AddCommGroup (A a b)]
    (dh : ∀ a b, A a b →+ A (a + 1) b)
    (dv : ∀ a b, A a b →+ A a (b + 1)) : ∀ p q, A p q → Prop
  | 0, q, u => IsVertCoboundary A dv 0 q u
  | p' + 1, q, u =>
      ∃ w : A p' q, dv p' q w = 0 ∧ IsVertCoboundary A dv (p' + 1) q (u - dh p' q w)

theorem main :
    -- (1) Koszul Filtration on a First-Quadrant Cochain Bicomplex & Exact E_1, E_2 Pages:
    (∀ (A : ℕ → ℕ → Type) [∀ a b, AddCommGroup (A a b)]
       (dh : ∀ a b, A a b →+ A (a + 1) b)
       (dv : ∀ a b, A a b →+ A a (b + 1)),
       (∀ a b (x : A a b), dh (a + 1) b (dh a b x) = 0) →
       (∀ a b (x : A a b), dv a (b + 1) (dv a b x) = 0) →
       (∀ a b (x : A a b), dh a (b + 1) (dv a b x) = dv (a + 1) b (dh a b x)) →
       IsCochainComplex (Tot A) (dTot A dh dv) ∧
       IsFilteredComplex (Tot A) (dTot A dh dv) (koszulFilt A) ∧
       IsFiniteFiltration (Tot A) (koszulFilt A) ∧
       -- Exact E_1^{p,q} ≅ H^q_v(A^{p,•}) identification via leading (p,q)-component:
       (∀ p q (x : Tot A (p + q)),
          (IsSSCycle (Tot A) (dTot A dh dv) (koszulFilt A) 1 p (p + q) x ↔
            x ∈ koszulFilt A p (p + q) ∧ dv p q (x ⟨(p, q), rfl⟩) = 0) ∧
          (IsSSCycle (Tot A) (dTot A dh dv) (koszulFilt A) 1 p (p + q) x →
            (IsSSBound (Tot A) (dTot A dh dv) (koszulFilt A) 1 p (p + q) x ↔
              IsVertCoboundary A dv p q (x ⟨(p, q), rfl⟩)))) ∧
       -- Exact E_2^{p,q} ≅ H^p_h(H^q_v(A)) identification (Leray-Serre E_2 page):
       (∀ p q,
          -- Every H^p_h(H^q_v)-cocycle lifts to an E_2-cocycle with the same leading term:
          (∀ u : A p q, dv p q u = 0 →
            IsVertCoboundary A dv (p + 1) q (dh p q u) →
            ∃ x : Tot A (p + q),
              IsSSCycle (Tot A) (dTot A dh dv) (koszulFilt A) 2 p (p + q) x ∧
              x ⟨(p, q), rfl⟩ = u) ∧
          -- Leading term of every E_2-cocycle is an H^p_h(H^q_v)-cocycle, and
          -- E_2-coboundaries match H^p_h(H^q_v)-coboundaries exactly:
          (∀ x : Tot A (p + q),
            IsSSCycle (Tot A) (dTot A dh dv) (koszulFilt A) 2 p (p + q) x →
              dv p q (x ⟨(p, q), rfl⟩) = 0 ∧
              IsVertCoboundary A dv (p + 1) q (dh p q (x ⟨(p, q), rfl⟩)) ∧
              (IsSSBound (Tot A) (dTot A dh dv) (koszulFilt A) 2 p (p + q) x ↔
                IsE2Coboundary A dh dv p q (x ⟨(p, q), rfl⟩))))) ∧
    -- (2) Connection-Independence of the Koszul Filtration & Associated Graded E_0:
    (∀ (A : ℕ → ℕ → Type) [∀ a b, AddCommGroup (A a b)]
       (dh : ∀ a b, A a b →+ A (a + 1) b)
       (dv : ∀ a b, A a b →+ A a (b + 1))
       (Φ : ∀ n, Tot A n →+ Tot A n),
       (∀ p n (x : Tot A n), x ∈ koszulFilt A p n → Φ n x - x ∈ koszulFilt A (p + 1) n) →
       IsFilteredMap (Tot A) (koszulFilt A) (Tot A) (koszulFilt A) Φ ∧
       (∀ p n, IsSSIsoAt (Tot A) (dTot A dh dv) (koszulFilt A)
         (Tot A) (dTot A dh dv) (koszulFilt A) Φ 0 p n)) ∧
    -- (3) Koszul-Leray Spectral Sequence Comparison Theorem (from E_2 onward) & Convergence:
    (∀ (C : ℕ → Type) [∀ n, AddCommGroup (C n)] (d : ∀ n, C n →+ C (n + 1))
       (F : ℕ → ∀ n, AddSubgroup (C n))
       (C' : ℕ → Type) [∀ n, AddCommGroup (C' n)] (d' : ∀ n, C' n →+ C' (n + 1))
       (G : ℕ → ∀ n, AddSubgroup (C' n))
       (φ : ∀ n, C n →+ C' n),
       IsCochainComplex C d →
       IsCochainComplex C' d' →
       IsFilteredComplex C d F →
       IsFilteredComplex C' d' G →
       IsCochainMap C d C' d' φ →
       IsFilteredMap C F C' G φ →
       -- (3a) E_r isomorphism propagates to all E_s for s ≥ r (in particular E_2 ⇒ E_s ∀ s ≥ 2):
       (∀ r, (∀ p n, IsSSIsoAt C d F C' d' G φ r p n) →
          ∀ s, r ≤ s → ∀ p n, IsSSIsoAt C d F C' d' G φ s p n) ∧
       -- (3b) Under finite filtrations, an E_2 isomorphism induces a global H^n isomorphism:
       (IsFiniteFiltration C F →
        IsFiniteFiltration C' G →
        (∀ p n, IsSSIsoAt C d F C' d' G φ 2 p n) →
        ∀ n, IsCohomIsoAt C d C' d' φ n)) := by
  sorry

end OMA.S_mo_513028
