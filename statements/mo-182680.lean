import Mathlib

/-!
# How to take this Grassmann integral?

Source: https://mathoverflow.net/questions/182680
Credit: @bufoproover

Evaluate the displayed two-layer Grassmann integral on the periodic N by N
square lattice. The author wants the resulting state in order to compare it
with the Laughlin state in first quantization; the requested calculation is
the finite integral, not an assertion of exact equality with a Laughlin
wavefunction.

Take N positive, with coordinates from 0 to N - 1 and addition modulo N.
Take one positive horizontal and one positive vertical bond from each site.
In each layer the bond term has its row at the forward endpoint and its
column at the starting site. Its row components are 2, 4 and its column
components are 1, 3. The horizontal block has rows (-i, λ), (-λ, -i),
the vertical block has rows (1, λ), (-λ, -1), and the on-site block in
the same components has rows (0, -2λ), (2λ, 0). Here i is the imaginary
unit, and λ and the two insertion coefficients are complex scalars shared
by the layers. Component and mode labels are shifted down by one in Lean.

At each site the Gaussian factor is multiplied by one plus the product
of the ξ insertion and the χ insertion, in that order. In either layer
the insertion is the sum, for p = 1, 2, of κ_p times auxiliary component p
times the creation operator of mode p. Auxiliary generators and creation
operators all anticommute, and the vacuum is the unit. Use the order
ξ auxiliary, χ auxiliary, ξ physical, χ physical, with lexicographic
site order and then increasing component or mode order within each group.
The Berezin measure extracts the coefficient of the product of all
auxiliary generators in this order, leaving the physical monomials.
This fixes the common normalization left unspecified by proportionality.

An evaluation gives the amplitude for every pair of physical occupation
sets. It is zero unless each site has either no occupied mode in either
layer or one occupied mode in each layer; the two mode choices may differ.
For a paired configuration the amplitude is the product of the two
one-layer signed sums. A one-layer sum is zero for an odd number of
insertions. Otherwise, after reserving the inserted components at the end
in site and mode order, sum over permutations of the auxiliary indices with
that suffix. Multiply the ordered quadratic coefficients of consecutive
pairs in the prefix, weight by the permutation sign and the insertion
coefficients, and divide by the factorial of the number of pairs.
-/

namespace OMA.S_mo_182680

open scoped BigOperators

abbrev Site (N : ℕ) := Fin (N * N)

abbrev Aux (N : ℕ) := Fin (N * N * 4)

abbrev Mode (N : ℕ) := Fin (N * N * 2)

abbrev Generator (N : ℕ) := Fin (2 * (N * N * 4) + 2 * (N * N * 2))

abbrev Grassmann (N : ℕ) := ExteriorAlgebra ℂ (Generator N → ℂ)

variable {N : ℕ}

def auxIndex (layer : Fin 2) (a : Aux N) : Generator N :=
  Fin.castAdd (2 * (N * N * 2)) (finProdFinEquiv (layer, a))

def physIndex (layer : Fin 2) (p : Mode N) : Generator N :=
  Fin.natAdd (2 * (N * N * 4)) (finProdFinEquiv (layer, p))

def modeEquiv (N : ℕ) : (Site N × Fin 2) ≃ Mode N :=
  finProdFinEquiv

def insertionIndex (p : Mode N) : Aux N :=
  let q := (modeEquiv N).symm p
  finProdFinEquiv (q.1, Fin.castAdd 2 q.2)

def blockEntry (M : Matrix (Fin 2) (Fin 2) ℂ) (r c : Fin 4) : ℂ :=
  if r = 1 ∧ c = 0 then M 0 0
  else if r = 1 ∧ c = 2 then M 0 1
  else if r = 3 ∧ c = 0 then M 1 0
  else if r = 3 ∧ c = 2 then M 1 1
  else 0

noncomputable def quadraticMatrix (N : ℕ) [NeZero N] (lam : ℂ) :
    Matrix (Aux N) (Aux N) ℂ :=
  let h : Matrix (Fin 2) (Fin 2) ℂ := !![-Complex.I, lam; -lam, -Complex.I]
  let v : Matrix (Fin 2) (Fin 2) ℂ := !![1, lam; -lam, -1]
  let b : Matrix (Fin 2) (Fin 2) ℂ := !![0, -2 * lam; 2 * lam, 0]
  let site : (Fin N × Fin N) ≃ Site N := finProdFinEquiv
  let aux : (Site N × Fin 4) ≃ Aux N := finProdFinEquiv
  Matrix.of fun a d =>
    let row := aux.symm a
    let col := aux.symm d
    let x := site.symm col.1
    (if row.1 = site (x.1 + 1, x.2) then blockEntry h row.2 col.2 else 0) +
    (if row.1 = site (x.1, x.2 + 1) then blockEntry v row.2 col.2 else 0) +
    (if row.1 = col.1 then blockEntry b row.2 col.2 else 0)

noncomputable def integrand (N : ℕ) [NeZero N] (lam : ℂ) (κ : Fin 2 → ℂ) :
    Grassmann N :=
  let g : Generator N → Grassmann N :=
    fun i => ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ (Generator N) i)
  let C := quadraticMatrix N lam
  let Q : Grassmann N :=
    ∑ l : Fin 2, ∑ a : Aux N, ∑ d : Aux N,
      C a d • (g (auxIndex (N := N) l a) * g (auxIndex (N := N) l d))
  let L : Fin 2 → Site N → Grassmann N := fun l x =>
    ∑ p : Fin 2,
      let m := modeEquiv N (x, p)
      κ p • (g (auxIndex (N := N) l (insertionIndex (N := N) m)) *
        g (physIndex (N := N) l m))
  (∑ k ∈ Finset.range (4 * (N * N) + 1), (Nat.factorial k : ℂ)⁻¹ • Q ^ k) *
    ((List.finRange (N * N)).map (fun x => 1 + L 0 x * L 1 x)).prod

noncomputable def berezinAmplitude (N : ℕ) [NeZero N] (lam : ℂ)
    (κ : Fin 2 → ℂ) (s t : Finset (Mode N)) : ℂ :=
  let allAux : Finset (Aux N) := Finset.univ
  let support :=
    allAux.image (auxIndex (N := N) 0) ∪
    allAux.image (auxIndex (N := N) 1) ∪
    s.image (physIndex (N := N) 0) ∪ t.image (physIndex (N := N) 1)
  (Pi.basisFun ℂ (Generator N)).ExteriorAlgebra.repr (integrand N lam κ) support

noncomputable def pairWeight {α : Type*} (C : Matrix α α ℂ) : List α → ℂ
  | [] => 1
  | [_] => 0
  | a :: d :: rest => C a d * pairWeight C rest

noncomputable def layerAmplitude (N : ℕ) [NeZero N] (lam : ℂ)
    (κ : Fin 2 → ℂ) (s : Finset (Mode N)) : ℂ :=
  if s.card % 2 ≠ 0 then 0 else
    let r := (N * N * 4 - s.card) / 2
    let modes := (List.finRange (N * N * 2)).filter (fun p => decide (p ∈ s))
    let tail := modes.map (insertionIndex (N := N))
    (modes.map (fun p => κ ((modeEquiv N).symm p).2)).prod *
      (∑ σ : Equiv.Perm (Aux N),
        let w := (List.finRange (N * N * 4)).map (fun a => σ a)
        if w.drop (2 * r) = tail then
          ((↑(Equiv.Perm.sign σ) : ℤ) : ℂ) *
            pairWeight (quadraticMatrix N lam) (w.take (2 * r))
        else 0) / (Nat.factorial r : ℂ)

noncomputable def evaluatedAmplitude (N : ℕ) [NeZero N] (lam : ℂ)
    (κ : Fin 2 → ℂ) (s t : Finset (Mode N)) : ℂ := by
  classical
  let count := fun (u : Finset (Mode N)) (x : Site N) =>
    (u.filter (fun p => ((modeEquiv N).symm p).1 = x)).card
  exact if ∀ x : Site N, count s x = count t x ∧ count s x ≤ 1 then
    layerAmplitude N lam κ s * layerAmplitude N lam κ t
  else 0

theorem main :
    ∀ (N : ℕ) [NeZero N] (lam : ℂ) (κ : Fin 2 → ℂ) (s t : Finset (Mode N)),
      berezinAmplitude N lam κ s t = evaluatedAmplitude N lam κ s t := by
  sorry

end OMA.S_mo_182680
