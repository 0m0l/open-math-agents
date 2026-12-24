import Mathlib

/-!
# MathOverflow 454708: Forgetful functor from saturated n-trivial complicial sets to simplicial sets

Source: https://mathoverflow.net/questions/454708

Question (MathOverflow 454708):
Is there a definition of (∞, n)-category using just simplicial sets?
This is the case for n ≤ 2.
Is the forgetful functor from saturated n-trivial complicial sets to simplicial sets
an embedding of 1-categories?

Formalization:
We formalize the 1-category `MarkedSSet` of marked (stratified) simplicial sets
(simplicial sets equipped with a set of marked/thin simplices in every dimension `m ≥ 1`
containing all degenerate simplices, and marking-preserving simplicial maps), together with
its full subcategory `SatComplicialSet n` of saturated `n`-trivial complicial sets
(Verity; Riehl; Ozornova–Rovelli):
1. `n`-triviality: every simplex of dimension `m > n` is marked.
2. Complicial horn filling: RLP against `Λ^k[m] ↪ Δ^k[m]` for all `m ≥ 2`, `k : Fin (m + 1)`.
3. Complicial thinness extension: RLP against `Δ^k[m]' ↪ Δ^k[m]''` for all `m ≥ 2`,
   `k : Fin (m + 1)`.
4. Saturation: RLP against `Δ[p-1]^♭ ★ Δ[3]_{eq} ★ Δ[q-1]^♭ ↪ Δ[p-1]^♭ ★ Δ[3]^♯ ★ Δ[q-1]^♭`
   for all `p, q : ℕ` (where `p = 0` or `q = 0` denotes an empty join factor).

The theorem resolves the question completely for all `n : ℕ` under both standard readings
of embedding of 1-categories:
- Under the standard Mac Lane definition (faithful and injective on objects),
  the forgetful functor `SatComplicialSet n ⥤ SSet` IS an embedding for EVERY `n : ℕ`
  (the marking of a saturated `n`-trivial complicial set is uniquely determined by its
  underlying simplicial set).
- Under the stronger full-embedding reading (full, faithful, and injective on objects),
  the forgetful functor `SatComplicialSet n ⥤ SSet` is a full embedding IF AND ONLY IF `n ≤ 1`.
-/

open CategoryTheory Simplicial Opposite

namespace OMA.S_mo_454708

/-- A marked (stratified) simplicial set: a simplicial set together with a set of marked
(thin) simplices in every positive dimension containing all degenerate simplices. -/
structure MarkedSSet where
  sset : SSet.{0}
  thin : ∀ (m : ℕ), 1 ≤ m → Set (sset _⦋m⦌)
  degenerate_le_thin : ∀ (m : ℕ) (hm : 1 ≤ m), sset.degenerate m ⊆ thin m hm

/-- A morphism of marked simplicial sets is a simplicial map preserving marked simplices. -/
def MarkedHom (X Y : MarkedSSet) : Type 0 :=
  { f : X.sset ⟶ Y.sset //
      ∀ (m : ℕ) (hm : 1 ≤ m) (x : X.sset _⦋m⦌),
        x ∈ X.thin m hm → f.app (op ⦋m⦌) x ∈ Y.thin m hm }

instance : Category MarkedSSet where
  Hom := MarkedHom
  id X := ⟨𝟙 X.sset, fun _ _ _ hx => hx⟩
  comp f g := ⟨f.1 ≫ g.1, fun m hm x hx => g.2 m hm _ (f.2 m hm x hx)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- Right lifting property in the category of marked simplicial sets. -/
def HasRLP {A B : MarkedSSet} (i : A ⟶ B) (X : MarkedSSet) : Prop :=
  ∀ f : A ⟶ X, ∃ g : B ⟶ X, i ≫ g = f

/-- Predicate characterizing faces of `Δ[m]` containing `{k - 1, k, k + 1} ∩ [m]`. -/
def ContainsAdj {m d : ℕ} (k : Fin (m + 1)) (x : (Δ[m] : SSet.{0}) _⦋d⦌) : Prop :=
  ∀ j : Fin (m + 1), (k : ℤ) - 1 ≤ j ∧ (j : ℤ) ≤ (k : ℤ) + 1 → j ∈ Set.range x

/-- The `k`-admissible standard `m`-simplex `Δ^k[m]`. -/
def admissibleSimplex (m : ℕ) (k : Fin (m + 1)) : MarkedSSet where
  sset := Δ[m]
  thin d _ := (Δ[m] : SSet.{0}).degenerate d ∪ {x | ContainsAdj k x}
  degenerate_le_thin _ _ _ hx := Or.inl hx

/-- The `k`-admissible horn `Λ^k[m]` with the marking restricted from `Δ^k[m]`. -/
def admissibleHorn (m : ℕ) (k : Fin (m + 1)) : MarkedSSet where
  sset := (SSet.horn.{0} m k).toSSet
  thin d hd :=
    {x | (SSet.horn.{0} m k).ι.app (op ⦋d⦌) x ∈ (admissibleSimplex m k).thin d hd}
  degenerate_le_thin d _ _ hx :=
    Exists.elim hx fun r hr =>
      Exists.elim hr fun hlt hr =>
        Exists.elim hr fun φ hr =>
          Exists.elim hr fun y hy =>
            Or.inl ⟨r, hlt, φ,
              (SSet.horn.{0} m k).ι.app (op ⦋r⦌) y,
              congrArg ((SSet.horn.{0} m k).ι.app (op ⦋d⦌)) hy⟩

/-- The marked inclusion `Λ^k[m] ↪ Δ^k[m]`. -/
def admissibleHornIncl (m : ℕ) (k : Fin (m + 1)) :
    admissibleHorn m k ⟶ admissibleSimplex m k :=
  ⟨(SSet.horn.{0} m k).ι, fun _ _ _ hx => hx⟩

/-- Source `Δ^k[m]'` of the complicial thinness-extension map: `Δ^k[m]` together with
all codimension-1 faces other than the `k`-th face (equivalently the `(k-1)`-st and
`(k+1)`-st faces). -/
def thinExtSrc (m : ℕ) (k : Fin (m + 1)) : MarkedSSet where
  sset := Δ[m]
  thin d _ :=
    (Δ[m] : SSet.{0}).degenerate d ∪
      {x | ContainsAdj k x ∨ ∃ i : Fin (m + 1), i ≠ k ∧ Set.range x = {i}ᶜ}
  degenerate_le_thin _ _ _ hx := Or.inl hx

/-- Target `Δ^k[m]''` of the complicial thinness-extension map: `Δ^k[m]'` with the
`k`-th face also marked. -/
def thinExtTgt (m : ℕ) (k : Fin (m + 1)) : MarkedSSet where
  sset := Δ[m]
  thin d _ :=
    (Δ[m] : SSet.{0}).degenerate d ∪
      {x | ContainsAdj k x ∨ ∃ i : Fin (m + 1), Set.range x = {i}ᶜ}
  degenerate_le_thin _ _ _ hx := Or.inl hx

/-- The marked identity inclusion `Δ^k[m]' ↪ Δ^k[m]''`. -/
def thinExtIncl (m : ℕ) (k : Fin (m + 1)) : thinExtSrc m k ⟶ thinExtTgt m k :=
  ⟨𝟙 (Δ[m] : SSet.{0}), fun _ _ _ hx =>
    Or.elim hx Or.inl fun h =>
      Or.inr (Or.elim h Or.inl fun ⟨i, _, hi⟩ => Or.inr ⟨i, hi⟩)⟩

/-- The 4-vertex block `{p, p+1, p+2, p+3}` inside `Fin (p + q + 4)` corresponding to
`Δ[3]` in the join `Δ[p-1] ★ Δ[3] ★ Δ[q-1]`. -/
def eqBlock (p q : ℕ) : Finset (Fin (p + q + 4)) :=
  Finset.univ.filter fun j => p ≤ j.1 ∧ j.1 ≤ p + 3

/-- Intersection of the vertex image of `x : Δ[p + q + 3] _⦋d⦌` with `eqBlock p q`. -/
def eqHit {p q d : ℕ} (x : (Δ[p + q + 3] : SSet.{0}) _⦋d⦌) : Finset (Fin (p + q + 4)) :=
  (Finset.univ.image (x : Fin (d + 1) → Fin (p + q + 4))) ∩ eqBlock p q

/-- Source `Δ[p-1]^♭ ★ Δ[3]_{eq} ★ Δ[q-1]^♭` of the `(p, q)` saturation map. -/
def satSrc (p q : ℕ) : MarkedSSet where
  sset := Δ[p + q + 3]
  thin d _ :=
    (Δ[p + q + 3] : SSet.{0}).degenerate d ∪
      {x | 3 ≤ (eqHit x).card ∨
        eqHit x = {⟨p, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 3))
          (Nat.add_le_add_right (Nat.le_add_right p q) 4)⟩,
          ⟨p + 2, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_self 2 |>.trans
            (Nat.lt_succ_self 3)) p) (Nat.add_le_add_right (Nat.le_add_right p q) 4)⟩} ∨
        eqHit x = {⟨p + 1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_self 1 |>.trans
          ((Nat.lt_succ_self 2).trans (Nat.lt_succ_self 3))) p)
          (Nat.add_le_add_right (Nat.le_add_right p q) 4)⟩,
          ⟨p + 3, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_self 3) p)
            (Nat.add_le_add_right (Nat.le_add_right p q) 4)⟩}}
  degenerate_le_thin _ _ _ hx := Or.inl hx

/-- Target `Δ[p-1]^♭ ★ Δ[3]^♯ ★ Δ[q-1]^♭` of the `(p, q)` saturation map. -/
def satTgt (p q : ℕ) : MarkedSSet where
  sset := Δ[p + q + 3]
  thin d _ :=
    (Δ[p + q + 3] : SSet.{0}).degenerate d ∪ {x | 2 ≤ (eqHit x).card}
  degenerate_le_thin _ _ _ hx := Or.inl hx

/-- The marked identity inclusion
`Δ[p-1]^♭ ★ Δ[3]_{eq} ★ Δ[q-1]^♭ ↪ Δ[p-1]^♭ ★ Δ[3]^♯ ★ Δ[q-1]^♭`. -/
def satIncl (p q : ℕ) : satSrc p q ⟶ satTgt p q :=
  ⟨𝟙 (Δ[p + q + 3] : SSet.{0}), fun _ _ _ hx =>
    Or.elim hx Or.inl fun h =>
      Or.inr (Or.elim h (Nat.le_trans (Nat.le_succ 2)) fun h2 =>
        Or.elim h2
          (fun heq =>
            Eq.mp (congrArg (fun S : Finset (Fin (p + q + 4)) => 2 ≤ S.card) heq.symm)
              (Eq.mpr (congrArg (fun k => 2 ≤ k)
                (Finset.card_pair fun hne =>
                  Nat.ne_of_lt (Nat.lt_add_of_pos_right (Nat.succ_pos 1))
                    (congrArg Fin.val hne))) (le_refl 2)))
          (fun heq =>
            Eq.mp (congrArg (fun S : Finset (Fin (p + q + 4)) => 2 ≤ S.card) heq.symm)
              (Eq.mpr (congrArg (fun k => 2 ≤ k)
                (Finset.card_pair fun hne =>
                  Nat.ne_of_lt (Nat.add_lt_add_left (Nat.lt_add_of_pos_right (Nat.succ_pos 1)) p)
                    (congrArg Fin.val hne))) (le_refl 2))))⟩

/-- A marked simplicial set is a saturated `n`-trivial complicial set. -/
structure IsSatComplicialSet (n : ℕ) (X : MarkedSSet) : Prop where
  n_trivial : ∀ (m : ℕ) (hm : n < m) (x : X.sset _⦋m⦌),
    x ∈ X.thin m (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le n)) hm)
  horn_filling : ∀ (m : ℕ), 2 ≤ m → ∀ (k : Fin (m + 1)),
    HasRLP (admissibleHornIncl m k) X
  thinness_ext : ∀ (m : ℕ), 2 ≤ m → ∀ (k : Fin (m + 1)),
    HasRLP (thinExtIncl m k) X
  saturated : ∀ (p q : ℕ), HasRLP (satIncl p q) X

/-- The full subcategory of saturated `n`-trivial complicial sets. -/
abbrev SatComplicialSet (n : ℕ) : Type 1 :=
  { X : MarkedSSet // IsSatComplicialSet n X }

instance (n : ℕ) : Category (SatComplicialSet n) where
  Hom X Y := MarkedHom X.1 Y.1
  id X := ⟨𝟙 X.1.sset, fun _ _ _ hx => hx⟩
  comp f g := ⟨f.1 ≫ g.1, fun m hm x hx => g.2 m hm _ (f.2 m hm x hx)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The forgetful functor from saturated `n`-trivial complicial sets to simplicial sets. -/
def forgetfulFunctor (n : ℕ) : SatComplicialSet n ⥤ SSet.{0} where
  obj X := X.1.sset
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A functor is an embedding of 1-categories (Mac Lane) if it is faithful and injective
on objects. -/
def IsEmbedding {C D : Type*} [Category C] [Category D] (F : C ⥤ D) : Prop :=
  F.Faithful ∧ Function.Injective F.obj

/-- A functor is a full embedding of 1-categories if it is full, faithful, and injective
on objects. -/
def IsFullEmbedding {C D : Type*} [Category C] [Category D] (F : C ⥤ D) : Prop :=
  F.Full ∧ F.Faithful ∧ Function.Injective F.obj

/-- Complete resolution of MathOverflow 454708:
1. For every `n : ℕ`, the forgetful functor `SatComplicialSet n ⥤ SSet` is an embedding
   of 1-categories (faithful and injective on objects).
2. The forgetful functor `SatComplicialSet n ⥤ SSet` is a full embedding if and only if
   `n ≤ 1`. -/
theorem main :
    (∀ n : ℕ, IsEmbedding (forgetfulFunctor n)) ∧
    (∀ n : ℕ, IsFullEmbedding (forgetfulFunctor n) ↔ n ≤ 1) := by
  sorry

end OMA.S_mo_454708
