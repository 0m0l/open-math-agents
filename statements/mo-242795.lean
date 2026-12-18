import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Formalization of `mo-242795` (Relative Homotopy Groups and Moore Complexes of Simplicial Groups)

MathOverflow 242795 asks:
1. For a simplicial subset `K ⊆ X` and Kan's loop group `GX`, is there a simple relation
   between the relative homotopy group `π_n(X, K)` and the homology `H_{n-1}(N(GX), N)`
   where `N` is the normal closure of `N(GK)` in `N(GX)`?
2. More generally, is there a combinatorial version of `π_n(X, K)` via Moore complexes?

We formalize simplicial groups `SimpGroup`, simplicial subgroups `SimpSubgroup`, Kan's
non-abelian Moore complex `N_n(G) = ⋂_{i > 0} ker d_i`, the combinatorial relative Moore
homotopy groups `π_{k+1}^{rel}(G, H) = Z_{k+1}(G, H) / B_{k+1}(G, H)`, and both the
Moore-level and simplicial-level normal-closure quotients, and state:
1. Non-abelian Moore complex fundamentals: `d_0` preserves `N_*(G)`, `∂² = 1`, and
   `B_n(G) ⊴ N_n(G)` (so `H_n(NG) = Z_n(G) / B_n(G)` is a group for all `n`).
2. Combinatorial model of relative homotopy groups (Question 2): for every simplicial
   subgroup `H ≤ G` (not necessarily normal) and every `k ≥ 0`,
   `B_{k+1}(G, H) = im(∂_{k+2}) · N_{k+1}(H)` is a normal subgroup of
   `Z_{k+1}(G, H) = ∂_{k+1}⁻¹(N_k(H))`, and the resulting relative Moore homotopy groups
   `π_{k+1}^{rel}(G, H)` fit into the long exact sequence of the pair `(G, H)` at all
   three positions (`H_{k+1}(NG)`, `π_{k+1}^{rel}(G, H)`, `H_k(NH)`).
3. Positive case of Question 1: when `H ⊴ G` is a normal simplicial subgroup, the Moore
   functor is exact on `1 → H → G → G/H → 1`, the normal closure equals `N_*(H)`, and
   `π_{k+1}^{rel}(G, H)` is canonically isomorphic to `H_{k+1}(N(G)/N(H))` and
   `H_{k+1}(N(G/H))`.
4. Negative resolution of Question 1 in general: there exists a simplicial group `G` and
   a non-normal simplicial subgroup `H ≤ G` for which the combinatorial relative homotopy
   group `π_1^{rel}(G, H)` has cardinality `2`, while the Moore-level normal-closure
   quotient `H_1(N(G)/N)` has cardinality `4` and the simplicial-level normal-closure
   quotient `H_1(N(G/⟨⟨H⟩⟩))` is trivial (cardinality `1`).
-/

namespace OMA.S_mo_242795

/-- A simplicial group: a sequence of groups equipped with face and degeneracy
    homomorphisms satisfying the six standard simplicial identities. -/
structure SimpGroup where
  obj : Nat → Type
  grp : ∀ n, Group (obj n)
  face : ∀ n, Fin (n + 2) → (obj (n + 1) →* obj n)
  degen : ∀ n, Fin (n + 1) → (obj n →* obj (n + 1))
  face_face :
    ∀ n (i j : Fin (n + 3)) (hij : i.val < j.val) (x : obj (n + 2)),
      face n ⟨i.val, by omega⟩ (face (n + 1) j x) =
        face n ⟨j.val - 1, by omega⟩ (face (n + 1) i x)
  face_degen_lt :
    ∀ n (i : Fin (n + 3)) (j : Fin (n + 2)) (hij : i.val < j.val) (x : obj (n + 1)),
      face (n + 1) i (degen (n + 1) j x) =
        degen n ⟨j.val - 1, by omega⟩ (face n ⟨i.val, by omega⟩ x)
  face_degen_eq :
    ∀ n (j : Fin (n + 1)) (x : obj n),
      face n j.castSucc (degen n j x) = x
  face_degen_succ :
    ∀ n (j : Fin (n + 1)) (x : obj n),
      face n j.succ (degen n j x) = x
  face_degen_gt :
    ∀ n (i : Fin (n + 3)) (j : Fin (n + 2)) (hij : j.val + 1 < i.val) (x : obj (n + 1)),
      face (n + 1) i (degen (n + 1) j x) =
        degen n ⟨j.val, by omega⟩ (face n ⟨i.val - 1, by omega⟩ x)
  degen_degen :
    ∀ n (i j : Fin (n + 1)), i.val ≤ j.val → ∀ (x : obj n),
      degen (n + 1) i.castSucc (degen n j x) =
        degen (n + 1) j.succ (degen n i x)

instance (G : SimpGroup) (n : Nat) : Group (G.obj n) := G.grp n

/-- A simplicial subgroup `H ≤ G`: a family of subgroups closed under all face
    and degeneracy homomorphisms. -/
structure SimpSubgroup (G : SimpGroup) where
  sub : ∀ n, Subgroup (G.obj n)
  face_mem : ∀ n (i : Fin (n + 2)) {x}, x ∈ sub (n + 1) → G.face n i x ∈ sub n
  degen_mem : ∀ n (i : Fin (n + 1)) {x}, x ∈ sub n → G.degen n i x ∈ sub (n + 1)

/-- Kan's non-abelian Moore complex `N_n(G) = ⋂_{i > 0} ker(d_i) ≤ G_n`. -/
def mooreSub (G : SimpGroup) : ∀ n, Subgroup (G.obj n)
  | 0 => ⊤
  | n + 1 => ⨅ (i : Fin (n + 1)), (G.face n i.succ).ker

/-- Moore cycles `Z_n(G) = ker(d_0 : N_n(G) → N_{n-1}(G))` (with `Z_0(G) = G_0`). -/
def mooreCycles (G : SimpGroup) : ∀ n, Subgroup (G.obj n)
  | 0 => ⊤
  | n + 1 => mooreSub G (n + 1) ⊓ (G.face n 0).ker

/-- Moore boundaries `B_n(G) = d_0(N_{n+1}(G)) ≤ G_n`. -/
def mooreBoundaries (G : SimpGroup) (n : Nat) : Subgroup (G.obj n) :=
  (mooreSub G (n + 1)).map (G.face n 0)

/-- Moore complex `N_n(H) = H_n ∩ N_n(G)` of a simplicial subgroup `H ≤ G`. -/
def subMooreSub (G : SimpGroup) (H : SimpSubgroup G) (n : Nat) : Subgroup (G.obj n) :=
  H.sub n ⊓ mooreSub G n

/-- Moore cycles `Z_n(H) = H_n ∩ Z_n(G)` of a simplicial subgroup `H ≤ G`. -/
def subMooreCycles (G : SimpGroup) (H : SimpSubgroup G) (n : Nat) : Subgroup (G.obj n) :=
  H.sub n ⊓ mooreCycles G n

/-- Moore boundaries `B_n(H) = d_0(N_{n+1}(H))` of a simplicial subgroup `H ≤ G`. -/
def subMooreBoundaries (G : SimpGroup) (H : SimpSubgroup G) (n : Nat) : Subgroup (G.obj n) :=
  (subMooreSub G H (n + 1)).map (G.face n 0)

/-- Combinatorial relative Moore cycles `Z_{k+1}(G, H) = {x ∈ N_{k+1}(G) | d_0(x) ∈ N_k(H)}`. -/
def relMooreCycles (G : SimpGroup) (H : SimpSubgroup G) (k : Nat) : Subgroup (G.obj (k + 1)) :=
  mooreSub G (k + 1) ⊓ (subMooreSub G H k).comap (G.face k 0)

/-- Combinatorial relative Moore boundaries `B_{k+1}(G, H) = B_{k+1}(G) ⊔ N_{k+1}(H)`. -/
def relMooreBoundaries (G : SimpGroup) (H : SimpSubgroup G) (k : Nat) : Subgroup (G.obj (k + 1)) :=
  mooreBoundaries G (k + 1) ⊔ subMooreSub G H (k + 1)

/-- The normal closure of a subgroup `S ≤ A` inside `A`. -/
def normalClosureSub {A : Type} [Group A] (S : Subgroup A) : Subgroup A :=
  sInf { N : Subgroup A | N.Normal ∧ S ≤ N }

/-- Moore-level normal closure `N_n = ⟨⟨N_n(H)⟩⟩_{N_n(G)}` embedded in `G_n`. -/
def mooreNormClosAmb (G : SimpGroup) (H : SimpSubgroup G) (n : Nat) : Subgroup (G.obj n) :=
  (normalClosureSub ((H.sub n).subgroupOf (mooreSub G n))).map (mooreSub G n).subtype

/-- Cycles of the Moore-level normal-closure quotient complex `N_*(G) / N_*` in degree `k + 1`. -/
def normClosQuotCycles (G : SimpGroup) (H : SimpSubgroup G) (k : Nat) : Subgroup (G.obj (k + 1)) :=
  mooreSub G (k + 1) ⊓ (mooreNormClosAmb G H k).comap (G.face k 0)

/-- Boundaries of the Moore-level normal-closure quotient complex `N_*(G) / N_*` in degree `k + 1`. -/
def normClosQuotBoundaries (G : SimpGroup) (H : SimpSubgroup G) (k : Nat) :
    Subgroup (G.obj (k + 1)) :=
  mooreBoundaries G (k + 1) ⊔ mooreNormClosAmb G H (k + 1)

/-- Simplicial-level normal closure `⟨⟨H⟩⟩_G` taken levelwise in `G_n`. -/
def simpNormClos (G : SimpGroup) (H : SimpSubgroup G) (n : Nat) : Subgroup (G.obj n) :=
  normalClosureSub (H.sub n)

/-- Preimage in `G_n` of the Moore complex `N_n(G / ⟨⟨H⟩⟩_G)`. -/
def simpNormClosMoore (G : SimpGroup) (H : SimpSubgroup G) : ∀ n, Subgroup (G.obj n)
  | 0 => ⊤
  | n + 1 => ⨅ (i : Fin (n + 1)), (simpNormClos G H n).comap (G.face n i.succ)

/-- Preimage in `G_{k+1}` of `Z_{k+1}(G / ⟨⟨H⟩⟩_G)`. -/
def simpNormClosCycles (G : SimpGroup) (H : SimpSubgroup G) (k : Nat) : Subgroup (G.obj (k + 1)) :=
  simpNormClosMoore G H (k + 1) ⊓ (simpNormClos G H k).comap (G.face k 0)

/-- Preimage in `G_{k+1}` of `B_{k+1}(G / ⟨⟨H⟩⟩_G)`. -/
def simpNormClosBoundaries (G : SimpGroup) (H : SimpSubgroup G) (k : Nat) :
    Subgroup (G.obj (k + 1)) :=
  (simpNormClosMoore G H (k + 2)).map (G.face (k + 1) 0) ⊔ simpNormClos G H (k + 1)

/-- Main theorem for `mo-242795`:
    1. Fundamentals of Kan's non-abelian Moore complex (`d_0(N_{n+1}) ≤ N_n`, `∂² = 1`,
       and `B_n(G) ⊴ N_n(G)`).
    2. Combinatorial relative homotopy groups `π_{k+1}^{rel}(G, H) = Z_{k+1}(G, H) / B_{k+1}(G, H)`
       for any simplicial subgroup `H ≤ G`: normality `B_{k+1}(G, H) ⊴ Z_{k+1}(G, H)` and
       full long exact sequence of the pair `(G, H)` at all three positions.
    3. Exactness of the Moore functor and canonical agreement with normal-closure quotients
       when `H ⊴ G` is a normal simplicial subgroup.
    4. Explicit non-normal counterexample refuting Question 1 in general:
       `|π_1^{rel}(G, H)| = 2`, while `|H_1(N(G)/N)| = 4` and `|H_1(N(G/⟨⟨H⟩⟩))| = 1`. -/
theorem main :
    -- Part 1: Non-abelian Moore complex fundamentals
    (∀ (G : SimpGroup) (n : Nat),
      mooreBoundaries G n ≤ mooreSub G n ∧
      mooreBoundaries G n ≤ mooreCycles G n ∧
      ((mooreBoundaries G n).subgroupOf (mooreSub G n)).Normal) ∧
    -- Part 2: Combinatorial relative homotopy groups & long exact sequence (Question 2)
    (∀ (G : SimpGroup) (H : SimpSubgroup G) (k : Nat),
      relMooreBoundaries G H k ≤ relMooreCycles G H k ∧
      ((relMooreBoundaries G H k).subgroupOf (relMooreCycles G H k)).Normal ∧
      -- Exactness at H_{k+1}(NG)
      (∀ x ∈ mooreCycles G (k + 1),
        x ∈ relMooreBoundaries G H k ↔
          ∃ b ∈ mooreBoundaries G (k + 1), ∃ h ∈ subMooreCycles G H (k + 1), x = b * h) ∧
      -- Exactness at π_{k+1}^{rel}(G, H)
      (∀ x ∈ relMooreCycles G H k,
        G.face k 0 x ∈ subMooreBoundaries G H k ↔
          ∃ y ∈ mooreCycles G (k + 1), ∃ r ∈ relMooreBoundaries G H k, x = y * r) ∧
      -- Exactness at H_k(NH)
      (∀ y ∈ subMooreCycles G H k,
        y ∈ mooreBoundaries G k ↔
          ∃ x ∈ relMooreCycles G H k, G.face k 0 x = y)) ∧
    -- Part 3: Positive case when H ⊴ G is a normal simplicial subgroup
    (∀ (G : SimpGroup) (H : SimpSubgroup G),
      (∀ n, (H.sub n).Normal) →
        -- Exactness of Moore functor N(-) on 1 → H → G → G/H → 1
        (∀ n (g : G.obj n),
          g ∈ simpNormClosMoore G H n →
            ∃ g' ∈ mooreSub G n, g⁻¹ * g' ∈ H.sub n) ∧
        -- Agreement with both Moore-level and simplicial-level normal-closure quotients
        (∀ k,
          normClosQuotCycles G H k = relMooreCycles G H k ∧
          normClosQuotBoundaries G H k = relMooreBoundaries G H k ∧
          (∃ (hN1 : ((relMooreBoundaries G H k).subgroupOf (relMooreCycles G H k)).Normal)
             (hN2 : ((simpNormClosBoundaries G H k).subgroupOf (simpNormClosCycles G H k)).Normal),
            letI := hN1
            letI := hN2
            Nonempty
              ((relMooreCycles G H k ⧸
                  (relMooreBoundaries G H k).subgroupOf (relMooreCycles G H k)) ≃*
               (simpNormClosCycles G H k ⧸
                  (simpNormClosBoundaries G H k).subgroupOf (simpNormClosCycles G H k)))))) ∧
    -- Part 4: Explicit counterexample refuting Question 1 for general non-normal H ≤ G
    (∃ (G : SimpGroup) (H : SimpSubgroup G),
      (∃ (hN : ((relMooreBoundaries G H 0).subgroupOf (relMooreCycles G H 0)).Normal),
        letI := hN
        Nonempty
          ((relMooreCycles G H 0 ⧸
              (relMooreBoundaries G H 0).subgroupOf (relMooreCycles G H 0)) ≃ Fin 2)) ∧
      (∃ (hN : ((normClosQuotBoundaries G H 0).subgroupOf (normClosQuotCycles G H 0)).Normal),
        letI := hN
        Nonempty
          ((normClosQuotCycles G H 0 ⧸
              (normClosQuotBoundaries G H 0).subgroupOf (normClosQuotCycles G H 0)) ≃ Fin 4)) ∧
      (simpNormClosCycles G H 0 ≤ simpNormClosBoundaries G H 0)) := by
  sorry

end OMA.S_mo_242795
