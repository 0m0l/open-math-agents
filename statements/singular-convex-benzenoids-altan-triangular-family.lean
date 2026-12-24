import Mathlib

namespace OMA.S_singular_convex_benzenoids_altan_triangular_family

/- Axial lattice coordinates with a redundant third coordinate.
   Face centres have coordinate sum 2. The two vertex classes have sums 1 and 0.
   Dropping z and recording the class gives the usual two integers and a bit. -/
structure Site where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

def level (v : Site) : ℤ := v.x + v.y + v.z

def down (v : Site) : Finset Site :=
  {⟨v.x - 1, v.y, v.z⟩, ⟨v.x, v.y - 1, v.z⟩, ⟨v.x, v.y, v.z - 1⟩}

def lattice (v w : Site) : Prop :=
  (level v = 1 ∧ w ∈ down v) ∨ (level w = 1 ∧ v ∈ down w)

def corners (f : Site) : Finset Site :=
  {⟨f.x - 1, f.y, f.z⟩, ⟨f.x, f.y - 1, f.z⟩, ⟨f.x, f.y, f.z - 1⟩,
   ⟨f.x - 1, f.y - 1, f.z⟩, ⟨f.x - 1, f.y, f.z - 1⟩, ⟨f.x, f.y - 1, f.z - 1⟩}

def bond (F : Finset Site) (v w : Site) : Prop :=
  lattice v w ∧ ∃ f ∈ F, v ∈ corners f ∧ w ∈ corners f

/- Membership in the finite interior changes across exactly the cycle edges.
   Every honeycomb edge has exactly two incident faces. -/
def rim (F : Finset Site) (v w : Site) : Prop :=
  bond F v w ∧ ∃ f ∉ F, level f = 2 ∧ v ∈ corners f ∧ w ∈ corners f

def isBenzenoid (F : Finset Site) : Prop :=
  (∀ f ∈ F, level f = 2) ∧
  ∃ (n : ℕ) (C : Fin (n + 3) → Site), Function.Injective C ∧
    ∀ v w, rim F v w ↔ ∃ i,
      (v = C i ∧ w = C (finRotate _ i)) ∨ (w = C i ∧ v = C (finRotate _ i))

/- A finite graph specified by its vertices and its adjacency relation. -/
structure Graph (U : Type) where
  verts : Finset U
  adj : U → U → Prop

def benzenoid (F : Finset Site) : Graph Site :=
  ⟨F.biUnion corners, bond F⟩

open Classical in
noncomputable def neighbors {U : Type} (G : Graph U) (v : U) : Finset U :=
  G.verts.filter (G.adj v)

noncomputable def degree (F : Finset Site) (v : Site) : ℕ :=
  (neighbors (benzenoid F) v).card

def tip (F : Finset Site) (v : Site) : Prop := degree F v = 2

def isConvex (F : Finset Site) : Prop :=
  ∀ v w, rim F v w → ¬(degree F v = 3 ∧ degree F w = 3)

/- In a convex patch consecutive tips are one or two rim edges apart. -/
def consecutive (F : Finset Site) (v w : Site) : Prop :=
  v ≠ w ∧ (rim F v w ∨ ∃ u, rim F v u ∧ ¬tip F u ∧ rim F u w)

def cyclicTips {n : ℕ} (F : Finset Site) (H : Fin n → Site) : Prop :=
  Function.Injective H ∧ (∀ v, tip F v ↔ ∃ i, H i = v) ∧
  ∀ i j, consecutive F (H i) (H j) ↔ finRotate n i = j ∨ finRotate n j = i

abbrev AltSite (n : ℕ) := Site ⊕ (Fin n ⊕ Fin n)

def original {n : ℕ} (v : Site) : AltSite n := .inl v
def spoke {n : ℕ} (i : Fin n) : AltSite n := .inr (.inl i)
def outer {n : ℕ} (i : Fin n) : AltSite n := .inr (.inr i)

def altBond {n : ℕ} (F : Finset Site) (H : Fin n → Site) :
    AltSite n → AltSite n → Prop
  | .inl v, .inl w => bond F v w
  | .inl v, .inr (.inl i) => H i = v
  | .inr (.inl i), .inl v => H i = v
  | .inr (.inl i), .inr (.inr j) => i = j ∨ i = finRotate n j
  | .inr (.inr j), .inr (.inl i) => i = j ∨ i = finRotate n j
  | _, _ => False

def altan {n : ℕ} (F : Finset Site) (H : Fin n → Site) : Graph (AltSite n) :=
  ⟨(benzenoid F).verts.disjSum (Finset.univ.disjSum Finset.univ), altBond F H⟩

/- Coordinates off the vertex set are fixed to zero. On the vertex set the
   equations below are the rows of the real adjacency matrix. -/
noncomputable def zeroSpace {U : Type} (G : Graph U) : Submodule ℝ (U → ℝ) where
  carrier := {q | (∀ v, v ∉ G.verts → q v = 0) ∧
    ∀ v ∈ G.verts, ∑ w ∈ neighbors G v, q w = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    constructor
    · intro v hv
      simp [hf v hv, hg v hv]
    · intro v hv
      simp only [Pi.add_apply, Finset.sum_add_distrib, hf' v hv, hg' v hv, add_zero]
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    constructor
    · intro v hv
      simp [hf v hv]
    · intro v hv
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf' v hv, mul_zero]

noncomputable def nullity {U : Type} (G : Graph U) : ℕ :=
  Module.finrank ℝ (zeroSpace G)

/- Subtracting (k,k,k) from the box with bounds 1 and 2k+1 puts the
   centres on level 2. The six extreme rows have lengths k+2 and k
   alternately, counting a corner in both rows. -/
noncomputable def triangularFaces (k : ℕ) : Finset Site :=
  let r := Finset.Icc (1 - (k : ℤ)) ((k : ℤ) + 1)
  ((r ×ˢ (r ×ˢ r)).image (fun p => (⟨p.1, p.2.1, p.2.2⟩ : Site))).filter
    (fun f => level f = 2)

def GraphIso {U V : Type} (G : Graph U) (H : Graph V) : Prop :=
  ∃ e : {v // v ∈ G.verts} ≃ {w // w ∈ H.verts},
    ∀ u v : {w // w ∈ G.verts}, G.adj u.1 v.1 ↔ H.adj (e u).1 (e v).1

theorem main : ∀ (F : Finset Site) (h : ℕ) (H : Fin (h + 2) → Site),
    isBenzenoid F → isConvex F → cyclicTips F H →
    1 ≤ nullity (benzenoid F) →
    nullity (altan F H) = nullity (benzenoid F) + 1 →
    ∃ k : ℕ, 1 ≤ k ∧ GraphIso (benzenoid F) (benzenoid (triangularFaces k)) := by sorry

end OMA.S_singular_convex_benzenoids_altan_triangular_family
