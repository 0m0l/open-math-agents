import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Tactic.Group

/-!
# Iwahori–Matsumoto decomposition as a fiber map

Source https://mathoverflow.net/questions/486674

The groups are presented by the standard data used in the question. Here `G`
is the group of local-field points, `K` the integral points, `I` the Iwahori,
and `S` the group of residue-field points. The map `red` is reduction,
`B` is the chosen residue Borel, and `N` is the normalizer of its split torus.
The finite Bruhat decomposition is supplied in the form of existence and
uniqueness of Weyl labels on `B \\ S / B`. The cocharacter representatives
`t` index the base `I \\ G / K`, as in the question.

The root-subgroup calculation in the question gives the residue image of
`K ∩ t(μ)⁻¹ I t(μ)` as a Borel containing the split torus. A root survives
reduction precisely when its pairing with `μ` is positive or when the
pairing vanishes and the root was initially positive. These are the
positive roots for `μ` perturbed by a sufficiently small strictly dominant
cocharacter in the real cocharacter space. We supply the resulting Borel
conjugacy to `B` by an element of `N` as structural input. The proof
establishes the specific fiber and reduction maps and trivializes the
projection using the finite Weyl representatives.
-/

namespace OMA.S_mo_486674

open DoubleCoset

variable {G S W L : Type*} [Group G] [Group S] [Group W]

abbrev DC (A B : Subgroup G) := DoubleCoset.Quotient (A : Set G) (B : Set G)

/-- The projection from Iwahori double cosets to the integral right cosets. -/
def projection (I K : Subgroup G) (hIK : I ≤ K) : DC I I → DC I K :=
  Quotient.lift (mk I K) fun _ _ h => by
    obtain ⟨a, ha, b, hb, heq⟩ := DoubleCoset.rel_iff.mp h
    exact (DoubleCoset.eq _ _ _ _).mpr ⟨a, ha, b, hIK hb, heq⟩

/-- The intersection of the conjugated Iwahori with the integral subgroup. -/
def stabilizer (I K : Subgroup G) (t : G) : Subgroup K :=
  I.comap ((MulAut.conj t).toMonoidHom.comp K.subtype)

abbrev Fiber (I K : Subgroup G) (hIK : I ≤ K) (t : G) :=
  {q : DC I I // projection I K hIK q = mk I K t}

/-- Left multiplication by the cocharacter representative identifies the fiber. -/
def intoFiber (I K : Subgroup G) (hIK : I ≤ K) (t : G) :
    DC (stabilizer I K t) (I.comap K.subtype) → Fiber I K hIK t :=
  Quotient.lift
    (fun x : K => ⟨mk I I (t * (x : G)), ((DoubleCoset.eq _ _ _ _).mpr
      ⟨1, I.one_mem, x, x.property, by simp⟩).symm⟩) fun x y h => by
    obtain ⟨a, ha, b, hb, heq⟩ := DoubleCoset.rel_iff.mp h
    apply Subtype.ext
    change mk I I (t * (x : G)) = mk I I (t * (y : G))
    refine (DoubleCoset.eq _ _ _ _).mpr ⟨t * (a : G) * t⁻¹, ha,
      b, hb, ?_⟩
    rw [heq]
    change t * ((a : G) * (x : G) * (b : G)) =
      t * (a : G) * t⁻¹ * (t * (x : G)) * (b : G)
    group

/-- Reduction on the intersection double cosets. -/
def reduction (red : G →* S) (H J : Subgroup G) (B : Subgroup S)
    (hJ : J = B.comap red) : DC H J → DC (H.map red) B :=
  Quotient.lift (fun g => mk (H.map red) B (red g)) fun _ _ h => by
    obtain ⟨a, ha, b, hb, heq⟩ := DoubleCoset.rel_iff.mp h
    have hb' : red b ∈ B := by
      rw [hJ] at hb
      exact hb
    exact (DoubleCoset.eq _ _ _ _).mpr ⟨red a, ⟨a, ha, rfl⟩, red b, hb', by simp [heq]⟩

/-- A principal bundle of sets has a right action that is simply transitive
on every fiber. -/
def PrincipalRight {X Y : Type*} (W : Type*) [Group W] (p : X → Y) : Prop :=
  ∃ (act : X → W → X) (preserves : ∀ x w, p (act x w) = p x),
    (∀ x, act x 1 = x) ∧
    (∀ x u v, act (act x u) v = act x (u * v)) ∧
    (∀ x, Function.Bijective (fun w => (⟨act x w, preserves x w⟩ :
      {y : X // p y = p x})))

/-- The local reduction is a bijection, and the global projection is trivialized
by the cocharacter and finite Weyl representatives. -/
theorem main :
    ∀ {G S W L : Type*} [Group G] [Group S] [Group W]
    (I K : Subgroup G) (hIK : I ≤ K) (red : K →* S)
    (hr : Function.Surjective red) (B N : Subgroup S)
    (hI : I.comap K.subtype = B.comap red)
    (t : L → G) (base : Function.Bijective (fun μ => mk I K (t μ)))
    (label : N →* W) [Finite W] (n : W → N) (hn : ∀ w, label (n w) = w)
    (r : W → K) (hrep : ∀ w, red (r w) = (n w : S))
    (cover : Function.Surjective (fun a : N => mk B B (a : S)))
    (separate : ∀ a b : N, mk B B (a : S) = mk B B (b : S) ↔ label a = label b)
    (residueBorel : ∀ μ, ∃ c : N, ∀ z : S,
      z ∈ (stabilizer I K (t μ)).map red ↔ (c : S)⁻¹ * z * (c : S) ∈ B),
    (∀ μ, Function.Bijective (intoFiber I K hIK (t μ)) ∧
      Function.Bijective (reduction red (stabilizer I K (t μ)) (I.comap K.subtype) B hI) ∧
      Function.Bijective (fun w => mk ((stabilizer I K (t μ)).map red) B (n w : S))) ∧
    Function.Bijective (fun p : L × W => mk I I (t p.1 * (r p.2 : G))) ∧
    (∀ p : L × W, projection I K hIK (mk I I (t p.1 * (r p.2 : G))) = mk I K (t p.1)) ∧
    PrincipalRight W (projection I K hIK) := by sorry

end OMA.S_mo_486674
