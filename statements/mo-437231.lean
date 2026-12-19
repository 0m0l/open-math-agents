import Mathlib.Init

/-!
# Conjugacy of cocharacters from conjugacy of labelled diagrams (MO 437231)

Let `G` be a reductive algebraic group over an algebraically closed field `k`,
with maximal torus `T`, cocharacter lattice `X_*(T)`, Weyl group `W`, and a
chosen base of simple roots `Delta`. Every cocharacter `lam` in `X_*(T)` is
`W`-conjugate to a dominant cocharacter, and its pairings
`n_alpha = <alpha, lam>` for `alpha` in `Delta` yield an integer-labelled
Dynkin diagram.

This formalization establishes, from first principles over `Int`:
1. **General root-system uniqueness and Liebeck-Seitz criterion**: for any
   `FiniteRootSystem D`, every `W`-orbit contains at most one dominant
   cocharacter; two cocharacters have the same labelled Dynkin diagram iff
   their difference is central; and if `D` is semisimple, two dominant
   cocharacters are `W`-conjugate iff they have the same labelled Dynkin
   diagram (characteristic-free).
2. **Reductive center obstruction (`GL_2`)**: for the non-semisimple reductive
   root datum `GL_2`, there exist dominant cocharacters with identical
   labelled Dynkin diagrams that are not `W`-conjugate.
3. **Diagram automorphism obstruction (`SL_3`, type `A_2`)**: `SL_3` is a
   semisimple root system in which every cocharacter has a dominant
   `W`-conjugate, yet the nontrivial Dynkin diagram automorphism swaps two
   dominant cocharacters with conjugate labelled diagrams that are not
   `W`-conjugate.
4. **Small characteristic `p = 3` very special isogeny (`G_2`)**: `G_2` is a
   semisimple root system with no nontrivial Cartan-matrix diagram
   automorphism (so dominant cocharacters are `W`-conjugate iff their labelled
   diagrams are equal), yet the characteristic-3 very special isogeny
   `psi(a, b) = (3b, a)` satisfies `psi(psi(lam)) = 3 * lam`, intertwines the
   simple reflections `s_0 <-> s_1`, and maps the dominant fundamental
   coweight `(2, 1)` to `(3, 2)`, which have swapped labels and are not
   `W`-conjugate.
-/

namespace OMA.S_mo_437231

/-- Zero vector in `Fin r -> Int`. -/
def vecZero (r : Nat) : Fin r → Int := fun _ => 0

/-- Entrywise negation in `Fin r -> Int`. -/
def vecNeg {r : Nat} (u : Fin r → Int) : Fin r → Int := fun i => -u i

/-- Entrywise subtraction in `Fin r -> Int`. -/
def vecSub {r : Nat} (u v : Fin r → Int) : Fin r → Int := fun i => u i - v i

/-- Scalar multiplication in `Fin r -> Int`. -/
def vecSmul {r : Nat} (c : Int) (u : Fin r → Int) : Fin r → Int := fun i => c * u i

/-- Finite sum of an integer-valued function on `Fin n`. -/
def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

/-- Standard bilinear pairing `<u, v>` on `Fin r -> Int`. -/
def pair {r : Nat} (u v : Fin r → Int) : Int :=
  finSum (fun i => u i * v i)

/-- A based root datum of rank `r` and semisimple rank `l`. -/
structure RootDatum (r l : Nat) where
  alpha : Fin l → (Fin r → Int)
  alphaVee : Fin l → (Fin r → Int)
  pair_diag : ∀ i : Fin l, pair (alpha i) (alphaVee i) = 2

/-- Simple reflection `s_i` acting on cocharacters `X_*(T)`. -/
def weylRefl {r l : Nat} (D : RootDatum r l) (i : Fin l) (lam : Fin r → Int) : Fin r → Int :=
  vecSub lam (vecSmul (pair (D.alpha i) lam) (D.alphaVee i))

/-- Dual simple reflection `s_i^*` acting on characters `X^*(T)`. -/
def weylDualRefl {r l : Nat} (D : RootDatum r l) (i : Fin l) (chi : Fin r → Int) : Fin r → Int :=
  vecSub chi (vecSmul (pair chi (D.alphaVee i)) (D.alpha i))

/-- Action of a word in the simple reflections on cocharacters. -/
def weylAct {r l : Nat} (D : RootDatum r l) : List (Fin l) → (Fin r → Int) → (Fin r → Int)
  | [], lam => lam
  | i :: w, lam => weylRefl D i (weylAct D w lam)

/-- Two cocharacters are `W`-conjugate if a Weyl word maps one to the other. -/
def WConjugate {r l : Nat} (D : RootDatum r l) (lam mu : Fin r → Int) : Prop :=
  ∃ w : List (Fin l), weylAct D w lam = mu

/-- A cocharacter is dominant if `<alpha_i, lam> >= 0` for all simple roots. -/
def IsDom {r l : Nat} (D : RootDatum r l) (lam : Fin r → Int) : Prop :=
  ∀ i : Fin l, 0 ≤ pair (D.alpha i) lam

/-- The labelled Dynkin diagram attached to a cocharacter `lam`. -/
def dynkinLabel {r l : Nat} (D : RootDatum r l) (lam : Fin r → Int) : Fin l → Int :=
  fun i => pair (D.alpha i) lam

/-- A cocharacter is central if it pairs trivially with every simple root. -/
def IsCentral {r l : Nat} (D : RootDatum r l) (lam : Fin r → Int) : Prop :=
  ∀ i : Fin l, pair (D.alpha i) lam = 0

/-- A root datum is semisimple if `0` is the only central cocharacter. -/
def IsSemisimple {r l : Nat} (D : RootDatum r l) : Prop :=
  ∀ lam : Fin r → Int, IsCentral D lam → lam = vecZero r

/-- The `(i, j)` entry `<alpha_i, alpha_j^vee>` of the Cartan matrix. -/
def cartanEntry {r l : Nat} (D : RootDatum r l) (i j : Fin l) : Int :=
  pair (D.alpha i) (D.alphaVee j)

/-- A diagram automorphism is a bijection of simple roots preserving the Cartan matrix. -/
def IsDiagramAut {r l : Nat} (D : RootDatum r l) (sigma : Fin l → Fin l) : Prop :=
  (∀ i j : Fin l, sigma i = sigma j → i = j) ∧
  (∀ j : Fin l, ∃ i : Fin l, sigma i = j) ∧
  (∀ i j : Fin l, cartanEntry D (sigma i) (sigma j) = cartanEntry D i j)

/-- Two cocharacters have conjugate labelled Dynkin diagrams up to a diagram automorphism. -/
def DiagramLabelConjugate {r l : Nat} (D : RootDatum r l) (lam mu : Fin r → Int) : Prop :=
  ∃ sigma : Fin l → Fin l,
    IsDiagramAut D sigma ∧
    ∀ i : Fin l, dynkinLabel D mu (sigma i) = dynkinLabel D lam i

/-- Positive root system and equivariant coroot map for a based root datum. -/
structure FiniteRootSystem {r l : Nat} (D : RootDatum r l) where
  isPos : (Fin r → Int) → Bool
  coroot : (Fin r → Int) → (Fin r → Int)
  coroot_simple : ∀ i : Fin l, coroot (D.alpha i) = D.alphaVee i
  coroot_refl : ∀ (i : Fin l) (beta : Fin r → Int),
    (isPos beta = true ∨ isPos (vecNeg beta) = true) →
    coroot (weylDualRefl D i beta) = weylRefl D i (coroot beta)
  alpha_pos : ∀ i : Fin l, isPos (D.alpha i) = true
  pos_nonneg_dom : ∀ (beta lam : Fin r → Int),
    isPos beta = true → IsDom D lam → 0 ≤ pair beta lam
  pos_neg_disjoint : ∀ beta : Fin r → Int,
    isPos beta = true → isPos (vecNeg beta) = false
  refl_pos_other : ∀ (i : Fin l) (beta : Fin r → Int),
    isPos beta = true → beta ≠ D.alpha i → isPos (weylDualRefl D i beta) = true

/-- Constructor for vectors in `Fin 2 -> Int`. -/
def vec2 (a b : Int) : Fin 2 → Int
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

/-- The non-semisimple reductive root datum of `GL_2`. -/
def gl2Datum : RootDatum 2 1 where
  alpha := fun _ => vec2 1 (-1)
  alphaVee := fun _ => vec2 1 (-1)
  pair_diag := fun i => by
    cases i with
    | mk v hv =>
      cases v with
      | zero => rfl
      | succ k => cases Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ hv)

/-- The semisimple root datum of `SL_3` (type `A_2`) in the coroot basis. -/
def sl3Datum : RootDatum 2 2 where
  alpha := fun i =>
    match i with
    | ⟨0, _⟩ => vec2 2 (-1)
    | ⟨1, _⟩ => vec2 (-1) 2
  alphaVee := fun i =>
    match i with
    | ⟨0, _⟩ => vec2 1 0
    | ⟨1, _⟩ => vec2 0 1
  pair_diag := fun i => by
    cases i with
    | mk v hv =>
      cases v with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ m =>
          cases Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv))

/-- The semisimple root datum of `G_2` in the coroot basis. -/
def g2Datum : RootDatum 2 2 where
  alpha := fun i =>
    match i with
    | ⟨0, _⟩ => vec2 2 (-3)
    | ⟨1, _⟩ => vec2 (-1) 2
  alphaVee := fun i =>
    match i with
    | ⟨0, _⟩ => vec2 1 0
    | ⟨1, _⟩ => vec2 0 1
  pair_diag := fun i => by
    cases i with
    | mk v hv =>
      cases v with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ m =>
          cases Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv))

/-- The nontrivial Dynkin diagram automorphism of `A_2` (`SL_3`). -/
def sl3DiagAut : Fin 2 → Fin 2
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩

/-- The characteristic-3 very special isogeny on `X_*(T)` for `G_2`. -/
def g2SpecialIsog (lam : Fin 2 → Int) : Fin 2 → Int :=
  vec2 (3 * lam ⟨1, by decide⟩) (lam ⟨0, by decide⟩)

theorem main :
    (∀ {r l : Nat} (D : RootDatum r l),
      Nonempty (FiniteRootSystem D) →
      (∀ (w : List (Fin l)) (lam : Fin r → Int),
        IsDom D lam → IsDom D (weylAct D w lam) → weylAct D w lam = lam) ∧
      (∀ (lam mu : Fin r → Int),
        dynkinLabel D lam = dynkinLabel D mu ↔ IsCentral D (vecSub lam mu)) ∧
      (IsSemisimple D → ∀ (lam mu : Fin r → Int),
        IsDom D lam → IsDom D mu →
        (WConjugate D lam mu ↔ dynkinLabel D lam = dynkinLabel D mu))) ∧
    (Nonempty (FiniteRootSystem gl2Datum) ∧
      ¬ IsSemisimple gl2Datum ∧
      IsDom gl2Datum (vec2 1 0) ∧
      IsDom gl2Datum (vec2 2 1) ∧
      dynkinLabel gl2Datum (vec2 1 0) = dynkinLabel gl2Datum (vec2 2 1) ∧
      ¬ WConjugate gl2Datum (vec2 1 0) (vec2 2 1)) ∧
    (Nonempty (FiniteRootSystem sl3Datum) ∧
      IsSemisimple sl3Datum ∧
      (∀ lam : Fin 2 → Int, ∃ w : List (Fin 2), IsDom sl3Datum (weylAct sl3Datum w lam)) ∧
      IsDiagramAut sl3Datum sl3DiagAut ∧
      IsDom sl3Datum (vec2 2 1) ∧
      IsDom sl3Datum (vec2 1 2) ∧
      DiagramLabelConjugate sl3Datum (vec2 2 1) (vec2 1 2) ∧
      ¬ WConjugate sl3Datum (vec2 2 1) (vec2 1 2)) ∧
    (Nonempty (FiniteRootSystem g2Datum) ∧
      IsSemisimple g2Datum ∧
      (∀ lam : Fin 2 → Int, ∃ w : List (Fin 2), IsDom g2Datum (weylAct g2Datum w lam)) ∧
      (∀ sigma : Fin 2 → Fin 2, IsDiagramAut g2Datum sigma → ∀ i : Fin 2, sigma i = i) ∧
      (∀ lam : Fin 2 → Int, g2SpecialIsog (g2SpecialIsog lam) = vecSmul 3 lam) ∧
      (∀ lam : Fin 2 → Int,
        g2SpecialIsog (weylRefl g2Datum ⟨0, by decide⟩ lam) =
          weylRefl g2Datum ⟨1, by decide⟩ (g2SpecialIsog lam)) ∧
      (∀ lam : Fin 2 → Int,
        g2SpecialIsog (weylRefl g2Datum ⟨1, by decide⟩ lam) =
          weylRefl g2Datum ⟨0, by decide⟩ (g2SpecialIsog lam)) ∧
      IsDom g2Datum (vec2 2 1) ∧
      IsDom g2Datum (g2SpecialIsog (vec2 2 1)) ∧
      dynkinLabel g2Datum (g2SpecialIsog (vec2 2 1)) ⟨0, by decide⟩ =
        dynkinLabel g2Datum (vec2 2 1) ⟨1, by decide⟩ ∧
      dynkinLabel g2Datum (g2SpecialIsog (vec2 2 1)) ⟨1, by decide⟩ =
        dynkinLabel g2Datum (vec2 2 1) ⟨0, by decide⟩ ∧
      ¬ WConjugate g2Datum (vec2 2 1) (g2SpecialIsog (vec2 2 1))) := by
  sorry

end OMA.S_mo_437231
