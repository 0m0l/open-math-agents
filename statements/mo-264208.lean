import Mathlib.Topology.Connected.PathConnected

namespace OMA.S_mo_264208

/-!
# MO 264208. Oriented circle foliations on the three-torus

Use the principal circle bundle description given in the question and
the classification of principal circle bundles over the two-torus by
Euler number k. Let Eₖ be one representative for each k, with E₀ the
product. A marked bundle is a diffeomorphism g : Eₖ → T³. We use all
markings, with no assumption that the product suffices. Its leaves are
recorded as the oriented tangent field (unit speed in the flat framing);
this forgets the bundle parametrization. T is the point type of T³.
The topology on fields is the smooth topology.

The marking data use the following classical inputs.
* In the standard presentation of π₁(Eₖ), the commutator of the two
  base lifts is the kth power of the oriented fibre. The displayed
  homology relation is its abelianization transported by the marking.
* For a product marking the fibre homology class is the first column
  of its integral homology matrix. The constant marking is the identity.
* The torus mapping class theorem (Waldhausen, with smooth isotopy in
  dimension three) joins every diffeomorphism to its linear representative
  through diffeomorphisms inducing the same homology matrix. The derivative
  of that representative in flat frames is the same matrix, so the
  velocity field of the parametrized fibre is its first column everywhere.
* Transporting the parametrized vertical field and normalizing is
  continuous for the smooth topology on diffeomorphisms.

We prove that the homology constraint alone forces k = 0. The resulting
path stays in the prescribed isotopy class: each marking on it is isotopic
to the linear marking whose first column is e₁, hence takes every
coordinate fibre to a loop isotopic to the oriented coordinate circle.
Thus imposing the isotopy constraint gives exactly the same set.
-/

abbrev Vec := Fin 3 → ℝ
abbrev Mat := Fin 3 → Fin 3 → ℤ

def alpha : Fin 3 → ℤ := fun i => if i = 0 then 1 else 0

structure Markings (T : Type) (G : ℤ → Type) [TopologicalSpace (G 0)]
    [TopologicalSpace (T → Vec)] where
  fibre : ∀ k, G k → Fin 3 → ℤ
  commutator : ∀ k g i, k * fibre k g i = 0
  velocity : ∀ k, G k → T → Vec
  normalize : Vec → Vec
  H : G 0 → Mat
  column : ∀ g i, fibre 0 g i = H g i 0
  identity : G 0
  idColumn : ∀ i, H identity i 0 = alpha i
  linearize : ∀ g : G 0, ∃ l : G 0,
    JoinedIn {h | H h = H g} l g ∧
    ∀ (x : T) (i : Fin 3), velocity 0 l x i = (H g i 0 : ℝ)
  transport : Continuous (fun g : G 0 => fun x : T => normalize (velocity 0 g x))

variable {T : Type} {G : ℤ → Type} [TopologicalSpace (G 0)] [TopologicalSpace (T → Vec)]

def fields (M : Markings T G) : Set (T → Vec) :=
  {f | ∃ (k : ℤ) (g : G k), M.fibre k g = alpha ∧
    (fun x => M.normalize (M.velocity k g x)) = f}

theorem main :
    ∀ (T : Type) (G : ℤ → Type) [TopologicalSpace (G 0)] [TopologicalSpace (T → Vec)]
      (M : Markings T G),
      (∀ (k : ℤ) (g : G k), M.fibre k g = alpha → k = 0) ∧
      IsPathConnected (fields M) := by
  sorry

end OMA.S_mo_264208
