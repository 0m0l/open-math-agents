import OMAStatements.S_mo_418626
import Mathlib

namespace OMA.S_mo_418626

open AlgebraicGeometry CategoryTheory

universe u

/-- Permutation data in characteristic p, including p = 0. -/
structure Recipe (p : ℕ) where
  n : ℕ
  lower : 5 ≤ n
  odd : Odd n
  modFour : n % 4 = 1
  charDiv : max 1 p ∣ n - 1
  H : Subgroup (Equiv.Perm (Fin n))
  point : ∃ i, ∀ g ∈ H, g i = i
  sign : ∃ g ∈ H, Equiv.Perm.sign g = -1

variable {p : ℕ}

def Realizes (R : Recipe p) (G : Type u) [Group G] : Prop :=
  ∃ π : Subgroup.normalizer (R.H : Set (Equiv.Perm (Fin R.n))) →* G,
    Function.Surjective π ∧ ∀ x, π x = 1 ↔ x.val ∈ R.H

noncomputable def degreeD (R : Recipe p) : ℕ :=
  1 + 2 * max 1 p * R.n * R.H.index ^ 2

noncomputable def branch (R : Recipe p) {K : Type u} [Field K] (t : K) : K :=
  t ^ degreeD R + t + 1

noncomputable def coverPoly (R : Recipe p) {K : Type u} [Field K] (t : K) :
    Polynomial K :=
  Polynomial.X ^ (R.n - 2) *
    (if ringChar K = 2 then Polynomial.X ^ 2 + Polynomial.X + 1
     else Polynomial.X ^ 2 - 1) - Polynomial.C (branch R t)

abbrev Split (R : Recipe p) (K : Type u) [Field K] :=
  (coverPoly R (RatFunc.X : RatFunc K)).SplittingField

abbrev Deck (R : Recipe p) (K : Type u) [Field K] :=
  Split R K ≃ₐ[RatFunc K] Split R K

/-- Distinct labelled roots and the permutation representation on them. -/
structure Label (R : Recipe p) (K : Type u) [Field K] where
  root : Fin R.n → Split R K
  distinct : Function.Injective root
  zero : ∀ i, Polynomial.aeval (root i) (coverPoly R (RatFunc.X : RatFunc K)) = 0
  act : Deck R K →* Equiv.Perm (Fin R.n)
  faithful : Function.Injective act
  action : ∀ g i, g (root i) = root (act g i)

/-- Consequences of the three local permutations used for generation. -/
structure Moves {n : ℕ} (S : Subgroup (Equiv.Perm (Fin n))) : Prop where
  around : ∀ i j, ∃ g ∈ S, g i = j ∧ g ^ n = 1
  middle : ∃ a b, a ≠ b ∧ ∀ i j, i ≠ a → i ≠ b → j ≠ a → j ≠ b →
    ∃ g ∈ S, g a = a ∧ g b = b ∧ g i = j
  swap : ∃ i j, i ≠ j ∧ Equiv.swap i j ∈ S

noncomputable def parameter {K : Type u} [Field K] (a : Option K) : LaurentSeries K :=
  let u : LaurentSeries K := HahnSeries.single (1 : ℤ) (1 : K)
  match a with
  | none => u⁻¹
  | some c => algebraMap K (LaurentSeries K) c + u

abbrev LocalSplit (R : Recipe p) {K : Type u} [Field K] (a : Option K) :=
  (coverPoly R (parameter a)).SplittingField

noncomputable def localDegree (R : Recipe p) {K : Type u} [Field K] (a : Option K) : ℕ :=
  Module.finrank (LaurentSeries K) (LocalSplit R a)

variable {R : Recipe p} {K : Type u} [Field K]

/-- At a zero of h, a nonidentity permutation with a fixed letter
fixes every global element which lands in the Laurent series field. -/
def WitnessAt (B : Label R K) (a : K) : Prop :=
  ∃ (ι : Split R K →+* LocalSplit R (some a)) (g : Deck R K),
    (∀ c : K, ι (algebraMap (RatFunc K) (Split R K) (algebraMap K (RatFunc K) c)) =
      algebraMap (LaurentSeries K) (LocalSplit R (some a)) (algebraMap K (LaurentSeries K) c)) ∧
    ι (algebraMap (RatFunc K) (Split R K) RatFunc.X) =
      algebraMap (LaurentSeries K) (LocalSplit R (some a)) (parameter (some a)) ∧
    (∃ i, B.act g i ≠ i) ∧ (∃ j, B.act g j = j) ∧
    ∀ x : Split R K, (∃ y : LaurentSeries K,
      ι x = algebraMap (LaurentSeries K) (LocalSplit R (some a)) y) → g x = x

structure LocalFacts (B : Label R K) : Prop where
  moves : Moves B.act.range
  many : Set.ncard {a : K | branch R a = 0} = degreeD R
  infinity : localDegree R (none : Option K) = R.n
  zeros : ∀ a : K, branch R a = 0 →
    localDegree R (some a) = R.n - 2 ∧ WitnessAt B a
  others : ∀ a : K, branch R a ≠ 0 → localDegree R (some a) ≤ 2

noncomputable def fixed (B : Label R K) : IntermediateField (RatFunc K) (Split R K) :=
  IntermediateField.fixedField (R.H.comap B.act)

def OverConstants (B : Label R K) (σ : fixed B ≃+* fixed B) : Prop :=
  ∀ c : K, σ (algebraMap (RatFunc K) (fixed B) (algebraMap K (RatFunc K) c)) =
    algebraMap (RatFunc K) (fixed B) (algebraMap K (RatFunc K) c)

def Preserves (B : Label R K) : Prop :=
  ∀ σ : fixed B ≃+* fixed B, OverConstants B σ →
    ∃ τ : RatFunc K ≃ₐ[K] RatFunc K, ∀ x,
      σ (algebraMap (RatFunc K) (fixed B) x) = algebraMap (RatFunc K) (fixed B) (τ x)

def Lifts (B : Label R K) : Prop :=
  ∀ σ : fixed B ≃+* fixed B, OverConstants B σ →
    ∃ g : Deck R K, B.act g ∈ Subgroup.normalizer (R.H : Set (Equiv.Perm (Fin R.n))) ∧
      ∀ x : fixed B, g x.val = (σ x).val

namespace RecipeAux

open Equiv

/-- The fibres of c are the sets of labels on the vertices. -/
private structure Diagram (V B : Type u) where
  c : B → V
  r : V → V → Prop
  asym : ∀ {i j}, r i j → ¬ r j i
  fresh : ∀ x y, ∃ z, c z = c x ∧ z ≠ x ∧ z ≠ y
  onto : Function.Surjective c

variable {V B : Type u} (D : Diagram V B)

private abbrev Points := Option (B ⊕ {a : B × B // D.r (D.c a.1) (D.c a.2)})

private def node (x : B) : Points D := some (.inl x)

private def edge (x y : B) (h : D.r (D.c x) (D.c y)) : Points D :=
  some (.inr ⟨(x, y), h⟩)

private theorem node_inj : Function.Injective (node D) := by
  intro a b h
  exact Sum.inl.inj (Option.some.inj h)

private theorem edge_inj {x y z w : B} {h k}
    (e : edge D x y h = edge D z w k) : x = z ∧ y = w := by
  have t : (x, y) = (z, w) := congrArg Subtype.val (Sum.inr.inj (Option.some.inj e))
  exact Prod.mk.inj t

private theorem edge_eq {x y z w : B} {h k}
    (hx : x = z) (hy : y = w) : edge D x y h = edge D z w k := by
  subst z w
  rfl

private theorem apart {x y : B} (h : D.r (D.c x) (D.c y)) : D.c x ≠ D.c y := by
  intro e
  exact D.asym h (by rw [e] at h ⊢; exact h)

private def Respects (s : Perm B) : Prop :=
  ∀ x y, D.r (D.c x) (D.c y) ↔ D.r (D.c (s x)) (D.c (s y))

private def Keeps (s : Perm B) : Prop := ∀ x, D.c (s x) = D.c x

private theorem kept {s : Perm B} (h : Keeps D s) : Respects D s := by
  intro x y
  rw [h x, h y]

private def induce (s : Perm B) (h : Respects D s) : Perm (Points D) :=
  optionCongr (sumCongr s (subtypeEquiv (prodCongr s s) (fun a => h a.1 a.2)))

private theorem act_node (s : Perm B) (h : Respects D s) (x : B) :
    induce D s h (node D x) = node D (s x) := rfl

private theorem act_edge (s : Perm B) (h : Respects D s) (x y : B) (a) :
    induce D s h (edge D x y a) = edge D (s x) (s y) ((h x y).mp a) := rfl

private theorem act_mul (s t : Perm B) (hs : Respects D s) (ht : Respects D t)
    (h : Respects D (s * t)) :
    induce D (s * t) h = induce D s hs * induce D t ht := by
  apply Equiv.ext
  rintro (_ | (x | ⟨⟨x, y⟩, a⟩)) <;> rfl

private theorem act_one (h : Respects D 1) : induce D 1 h = 1 := by
  apply Equiv.ext
  rintro (_ | (x | ⟨⟨x, y⟩, a⟩)) <;> rfl

private theorem inv_ok {s : Perm B} (h : Respects D s) : Respects D s⁻¹ := by
  intro x y
  simpa using (h (s⁻¹ x) (s⁻¹ y)).symm

private theorem act_inv (s : Perm B) (h : Respects D s) (k : Respects D s⁻¹) :
    induce D s⁻¹ k = (induce D s h)⁻¹ := by
  apply Equiv.ext
  rintro (_ | (x | ⟨⟨x, y⟩, a⟩)) <;> rfl

/-- Independent permutations of the labels, with the induced action on edges. -/
private def blocks : Subgroup (Perm (Points D)) where
  carrier := {a | ∃ (s : Perm B) (h : Keeps D s), induce D s (kept D h) = a}
  one_mem' := ⟨1, fun _ => rfl, act_one D _⟩
  mul_mem' := by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨s * t, fun x => (hs (t x)).trans (ht x), act_mul D s t _ _ _⟩
  inv_mem' := by
    rintro _ ⟨s, hs, rfl⟩
    have h : Keeps D s⁻¹ := by
      intro x
      simpa using (hs (s⁻¹ x)).symm
    exact ⟨s⁻¹, h, act_inv D s _ _⟩

private abbrev Norm {A : Type u} [Group A] (H : Subgroup A) :=
  Subgroup.normalizer (H : Set A)

private theorem cancel_inv (s : Perm B) (x : B) : s (s⁻¹ x) = x :=
  s.apply_symm_apply x

private theorem cancel_perm (s : Perm B) (x : B) : s⁻¹ (s x) = x :=
  s.symm_apply_apply x

private theorem relabel {s : Perm B} (h : Respects D s)
    (hc : ∀ x y, D.c (s x) = D.c (s y) ↔ D.c x = D.c y) :
    induce D s h ∈ Norm (blocks D) := by
  have forward (t : Perm B) (ht : Respects D t)
      (hc' : ∀ x y, D.c (t x) = D.c (t y) ↔ D.c x = D.c y)
      (a : Perm (Points D)) (ha : a ∈ blocks D) :
      induce D t ht * a * (induce D t ht)⁻¹ ∈ blocks D := by
    obtain ⟨b, hb, rfl⟩ := ha
    have k : Keeps D (t * b * t⁻¹) := by
      intro x
      have e := (hc' _ _).mpr (hb (t⁻¹ x))
      simpa only [Perm.mul_apply, cancel_inv] using e
    have m : Respects D (t * b) := fun x y => (kept D hb x y).trans (ht _ _)
    exact ⟨_, k, by rw [act_mul D _ _ m (inv_ok D ht), act_inv D _ ht,
      act_mul D _ _ ht (kept D hb)]⟩
  rw [Subgroup.mem_normalizer_iff]
  intro a
  refine ⟨forward s h hc a, fun ha => ?_⟩
  have k : ∀ x y, D.c (s⁻¹ x) = D.c (s⁻¹ y) ↔ D.c x = D.c y := by
    intro x y
    simpa using (hc (s⁻¹ x) (s⁻¹ y)).symm
  have e := forward s⁻¹ (inv_ok D h) k _ ha
  rw [act_inv D _ h] at e
  simpa [mul_assoc] using e

private theorem swap_keeps [DecidableEq B] (x y : B) (h : D.c x = D.c y) :
    Keeps D (swap x y) := by
  intro z
  by_cases hx : z = x
  · subst z
    simpa using h.symm
  by_cases hy : z = y
  · subst z
    simpa using h
  rw [swap_apply_of_ne_of_ne hx hy]

/-- A fixed label can force only that label, or the star, to be fixed. -/
private def Forces (a b : Points D) : Prop :=
  ∀ g ∈ blocks D, g a = a → g b = b

private theorem force_node (x : B) (z : Points D) (hz : Forces D (node D x) z) :
    z = none ∨ z = node D x := by
  classical
  have aux (b : B) (hb : ∀ (s : Perm B), Keeps D s → s x = x → s b = b) : b = x := by
    by_contra h
    obtain ⟨c, hc, hcb, hcx⟩ := D.fresh b x
    have e := hb (swap b c) (swap_keeps D _ _ hc.symm)
      (swap_apply_of_ne_of_ne (fun e : x = b => h e.symm) hcx.symm)
    rw [swap_apply_left] at e
    exact hcb e
  rcases z with _ | (b | ⟨⟨b, c⟩, h⟩)
  · exact Or.inl rfl
  · right
    apply congrArg (node D)
    apply aux
    intro s hs hx
    exact node_inj D (hz _ ⟨s, hs, rfl⟩ (congrArg (node D) hx))
  · have k (s : Perm B) (hs : Keeps D s) (hx : s x = x) : s b = b ∧ s c = c :=
      edge_inj D (x := s b) (y := s c) (z := b) (w := c)
        (h := (kept D hs b c).mp h) (k := h)
        (hz _ ⟨s, hs, rfl⟩ (congrArg (node D) hx))
    have hb := aux b (fun s hs hx => (k s hs hx).1)
    have hc := aux c (fun s hs hx => (k s hs hx).2)
    exact False.elim (apart D h (congrArg D.c (hb.trans hc.symm)))

private theorem move_force {s : Perm (Points D)} (hs : s ∈ Norm (blocks D))
    {a b : Points D} (h : Forces D a b) : Forces D (s a) (s b) := by
  intro g hg ha
  have hsi := (Norm (blocks D)).inv_mem hs
  have k : s⁻¹ * g * s ∈ blocks D := by
    simpa using ((Subgroup.mem_normalizer_iff.mp hsi) g).mp hg
  have e := h _ k (by simp [Perm.mul_apply, ha])
  simpa [Perm.mul_apply] using congrArg s e

private theorem fixed_star [Nonempty B] {s : Perm (Points D)}
    (hs : s ∈ Norm (blocks D)) : s none = none := by
  have k (x : B) : s none = none ∨ s none = node D x := by
    apply force_node
    have h : Forces D (s⁻¹ (node D x)) none := by
      rintro _ ⟨a, ha, rfl⟩ _
      rfl
    simpa using move_force D hs h
  let x := Classical.arbitrary B
  obtain ⟨y, _, hy, _⟩ := D.fresh x x
  rcases k x with h | h
  · exact h
  rcases k y with e | e
  · exact e
  exact False.elim (hy (node_inj D (e.symm.trans h)))

private theorem endpoints (x y : B) (h : D.r (D.c x) (D.c y)) :
    Forces D (edge D x y h) (node D x) ∧ Forces D (edge D x y h) (node D y) := by
  constructor
  · rintro _ ⟨a, ha, rfl⟩ e
    rw [act_edge] at e
    exact congrArg (node D) (edge_inj D e).1
  · rintro _ ⟨a, ha, rfl⟩ e
    rw [act_edge] at e
    exact congrArg (node D) (edge_inj D e).2

private theorem only_ends (x y : B) (h : D.r (D.c x) (D.c y)) (z : B)
    (k : Forces D (edge D x y h) (node D z)) : z = x ∨ z = y := by
  classical
  by_contra! he
  have fresh : ∃ w, D.c w = D.c z ∧ w ≠ z ∧ w ≠ x ∧ w ≠ y := by
    by_cases hz : D.c z = D.c x
    · obtain ⟨w, hw, hwz, hwx⟩ := D.fresh z x
      exact ⟨w, hw, hwz, hwx, fun e => apart D h (hz.symm.trans
        (hw.symm.trans (congrArg D.c e)))⟩
    · obtain ⟨w, hw, hwz, hwy⟩ := D.fresh z y
      exact ⟨w, hw, hwz, fun e => hz (hw.symm.trans (congrArg D.c e)), hwy⟩
  obtain ⟨w, hw, hwz, hwx, hwy⟩ := fresh
  have ha := swap_keeps D z w hw.symm
  have hfix : induce D (swap z w) (kept D ha) (edge D x y h) = edge D x y h := by
    have hx : swap z w x = x := swap_apply_of_ne_of_ne he.1.symm hwx.symm
    have hy : swap z w y = y := swap_apply_of_ne_of_ne he.2.symm hwy.symm
    rw [act_edge]
    exact edge_eq D hx hy
  have e := k _ ⟨_, ha, rfl⟩ hfix
  rw [act_node, swap_apply_left] at e
  exact hwz (node_inj D e)

private theorem node_image [Nonempty B] {s : Perm (Points D)} (hs : s ∈ Norm (blocks D))
    (x : B) : ∃ y, s (node D x) = node D y := by
  cases e : s (node D x) with
  | none => exact False.elim (by
      have h := s.injective (e.trans (fixed_star D hs).symm)
      cases h)
  | some a =>
    rcases a with y | ⟨⟨y, z⟩, h⟩
    · exact ⟨y, rfl⟩
    change s (node D x) = edge D y z h at e
    have aux (b : B) (hb : Forces D (edge D y z h) (node D b)) :
        node D b = s (node D x) := by
      rw [← e] at hb
      have h' := move_force D ((Norm (blocks D)).inv_mem hs) hb
      rw [cancel_perm] at h'
      rcases force_node D x _ h' with m | m
      · have n := congrArg s m
        rw [cancel_inv, fixed_star D hs] at n
        cases n
      · simpa using congrArg s m
    have k := endpoints D y z h
    exact False.elim (apart D h (congrArg D.c (node_inj D
      ((aux y k.1).trans (aux z k.2).symm))))

private def OnNodes (s : Perm (Points D)) (a : Perm B) : Prop :=
  ∀ x, s (node D x) = node D (a x)

private theorem get_perm [Nonempty B] {s : Perm (Points D)} (hs : s ∈ Norm (blocks D)) :
    ∃ a : Perm B, OnNodes D s a := by
  choose a ha using node_image D hs
  choose b hb using node_image D ((Norm (blocks D)).inv_mem hs)
  have l : Function.LeftInverse b a := by
    intro x
    apply node_inj D
    rw [← hb, ← ha, cancel_perm]
  have r : Function.RightInverse b a := by
    intro x
    apply node_inj D
    rw [← ha, ← hb, cancel_inv]
  exact ⟨⟨a, b, l, r⟩, ha⟩

private theorem same_fibre {s : Perm (Points D)} (hs : s ∈ Norm (blocks D))
    {a : Perm B} (ha : OnNodes D s a) (x y : B) :
    D.c (a x) = D.c (a y) ↔ D.c x = D.c y := by
  classical
  have forward (t : Perm (Points D)) (ht : t ∈ Norm (blocks D)) (b : Perm B)
      (hb : OnNodes D t b) (i j : B) (h : D.c i = D.c j) :
      D.c (b i) = D.c (b j) := by
    let k := swap_keeps D i j h
    let g := induce D (swap i j) (kept D k)
    have hg : g ∈ blocks D := ⟨_, k, rfl⟩
    obtain ⟨q, hq, eq⟩ := ((Subgroup.mem_normalizer_iff.mp ht) g).mp hg
    have e : node D (q (b i)) = node D (b j) := by
      change induce D q (kept D hq) (node D (b i)) = _
      rw [eq, Perm.mul_apply, Perm.mul_apply, ← hb i, cancel_perm]
      change t (induce D (swap i j) (kept D k) (node D i)) = _
      rw [act_node, swap_apply_left, hb j]
    exact (hq (b i)).symm.trans (congrArg D.c (node_inj D e))
  refine ⟨fun h => ?_, forward s hs a ha x y⟩
  have hi : OnNodes D s⁻¹ a⁻¹ := by
    intro i
    apply s.injective
    rw [cancel_inv, ha _, cancel_inv]
  simpa using forward _ ((Norm (blocks D)).inv_mem hs) _ hi _ _ h

private theorem edge_image [Nonempty B] {s : Perm (Points D)} (hs : s ∈ Norm (blocks D))
    {a : Perm B} (ha : OnNodes D s a) (x y : B) (h : D.r (D.c x) (D.c y))
    (hrev : ¬ D.r (D.c (a y)) (D.c (a x))) :
    ∃ k, s (edge D x y h) = edge D (a x) (a y) k := by
  cases e : s (edge D x y h) with
  | none =>
    have t := s.injective (e.trans (fixed_star D hs).symm)
    cases t
  | some z =>
    rcases z with z | ⟨⟨v, w⟩, k⟩
    · change s (edge D x y h) = node D z at e
      have he : s (node D (a⁻¹ z)) = node D z := by rw [ha _, cancel_inv]
      have t := s.injective (e.trans he.symm)
      cases t
    change s (edge D x y h) = edge D v w k at e
    obtain ⟨hx, hy⟩ := endpoints D x y h
    have ex := move_force D hs hx
    have ey := move_force D hs hy
    rw [e, ha x] at ex
    rw [e, ha y] at ey
    have hn : a x ≠ a y := a.injective.ne (fun he => apart D h (congrArg D.c he))
    rcases only_ends D v w k _ ex with hxv | hxw
    · rcases only_ends D v w k _ ey with hyv | hyw
      · exact False.elim (hn (hxv.trans hyv.symm))
      · have hxy : D.r (D.c (a x)) (D.c (a y)) := by rw [hxv, hyw]; exact k
        exact ⟨hxy, edge_eq D (h := k) (k := hxy) hxv.symm hyw.symm⟩
    · rcases only_ends D v w k _ ey with hyv | hyw
      · exact False.elim (hrev (by rw [hyv, hxw]; exact k))
      · exact False.elim (hn (hxw.trans hyw.symm))

/- Vertices have a type and an element of G. The additional isolated vertex
   supplies a transposition which moves no edge. -/

variable {G : Type u} [Group G]

private abbrev Kind (G : Type u) := Option (Bool ⊕ G)
private abbrev Vertex (G : Type u) := Option ((Bool ⊕ G) × G)

private def tag : Vertex G → Kind G
  | none => none
  | some (c, _) => some c

private def move (d : G) : Vertex G → Vertex G
  | none => none
  | some (c, a) => some (c, d * a)

private def link : Vertex G → Vertex G → Prop
  | some (.inl b, a), some (.inr g, t) => a = if b then t * g else t
  | _, _ => False

private theorem link_asym {v w : Vertex G} (h : link v w) : ¬ link w v := by
  rcases v with _ | ⟨b | g, a⟩ <;> rcases w with _ | ⟨c | k, t⟩ <;> simp [link] at *

private theorem move_link (d : G) (v w : Vertex G) : link v w ↔ link (move d v) (move d w) := by
  rcases v with _ | ⟨b | g, a⟩ <;> rcases w with _ | ⟨c | k, t⟩ <;>
    simp [link, move]
  cases b <;> simp [mul_assoc]

private theorem move_mul (d e : G) (v : Vertex G) :
    move (d * e) v = move d (move e v) := by
  rcases v with _ | ⟨c, a⟩ <;> simp [move, mul_assoc]

private theorem move_one (v : Vertex G) : move 1 v = v := by
  rcases v with _ | ⟨c, a⟩ <;> simp [move]

private theorem move_inj (d : G) : Function.Injective (move d) := by
  intro x y e
  simpa only [← move_mul, inv_mul_cancel, move_one] using congrArg (move d⁻¹) e

private theorem no_reverse (f : Vertex G → Vertex G) (t : ∀ v, tag (f v) = tag v)
    {v w : Vertex G} (h : link v w) : ¬ link (f w) (f v) := by
  rcases v with _ | ⟨b | g, a⟩ <;> rcases w with _ | ⟨c | k, z⟩ <;> simp [link] at h
  have hw := t (some (.inr k, z))
  generalize f (some (.inr k, z)) = u at hw ⊢
  rcases u with _ | ⟨b' | g', a'⟩ <;> simp [tag, link] at *

/-- The two copies indexed by booleans are tied together by the colour 1.
    All other colours impose the right multiplication equations. -/
private theorem translations (f : Vertex G → Vertex G)
    (t : ∀ v, tag (f v) = tag v)
    (h : ∀ v w, link v w → link (f v) (f w)) :
    ∃ d, ∀ v, f v = move d v := by
  have hn : f none = none := by
    have e := t none
    cases k : f none with
    | none => rfl
    | some z => simp [k, tag] at e
  have aux (c : Bool ⊕ G) (a : G) : ∃ x, f (some (c, a)) = some (c, x) := by
    have e := t (some (c, a))
    cases k : f (some (c, a)) with
    | none => simp [k, tag] at e
    | some z =>
      obtain ⟨u, y⟩ := z
      simp [k, tag] at e
      exact ⟨y, by rw [e]⟩
  choose b hb using aux
  have left (a g : G) : b (.inl false) a = b (.inr g) a := by
    have e := h (some (.inl false, a)) (some (.inr g, a)) (by simp [link])
    rw [hb, hb] at e
    exact e
  have right (a g : G) : b (.inl true) (a * g) = b (.inr g) a * g := by
    have e := h (some (.inl true, a * g)) (some (.inr g, a)) (by simp [link])
    rw [hb, hb] at e
    exact e
  have same (a : G) : b (.inl true) a = b (.inl false) a := by
    simpa [← left] using right a 1
  have base (g : G) : b (.inl false) g = b (.inl false) 1 * g := by
    simpa [same, ← left] using right 1 g
  refine ⟨b (.inl false) 1, ?_⟩
  rintro (_ | ⟨c | g, a⟩)
  · exact hn
  · cases c <;> rw [hb] <;> simp [move, same, base a]
  · rw [hb, ← left, base a, move]

variable (T : Diagram (Vertex G) B)

private def Shifts (s : Perm (Points T)) (d : G) : Prop :=
  ∃ a : Perm B, OnNodes T s a ∧ ∀ x, T.c (a x) = move d (T.c x)

private theorem shift_unique {s : Perm (Points T)} {d e : G}
    (hd : Shifts T s d) (he : Shifts T s e) : d = e := by
  obtain ⟨a, ha, h⟩ := hd
  obtain ⟨b, hb, k⟩ := he
  obtain ⟨x, hx⟩ := T.onto (some (.inl false, 1))
  have i := node_inj T ((ha x).symm.trans (hb x))
  have u := (h x).symm.trans ((congrArg T.c i).trans (k x))
  simpa [hx, move] using u

private theorem shift_mul {s t : Perm (Points T)} {d e : G}
    (hd : Shifts T s d) (he : Shifts T t e) : Shifts T (s * t) (d * e) := by
  obtain ⟨a, ha, h⟩ := hd
  obtain ⟨b, hb, k⟩ := he
  refine ⟨a * b, ?_, ?_⟩
  · intro x
    rw [Perm.mul_apply, hb x, ha _, Perm.mul_apply]
  · intro x
    rw [Perm.mul_apply, h, k, move_mul]

private theorem shift_one [Nonempty B] {s : Perm (Points T)} (hs : s ∈ Norm (blocks T)) :
    Shifts T s 1 ↔ s ∈ blocks T := by
  constructor
  · rintro ⟨a, ha, hc⟩
    have k : Keeps T a := fun x => (hc x).trans (move_one _)
    refine ⟨a, k, ?_⟩
    apply Equiv.ext
    rintro (_ | (x | ⟨⟨x, y⟩, h⟩))
    · exact (fixed_star T hs).symm
    · exact (ha x).symm
    · have hrev : ¬ T.r (T.c (a y)) (T.c (a x)) := by
        rw [k y, k x]
        exact T.asym h
      obtain ⟨l, e⟩ := edge_image T hs ha x y h hrev
      exact e.symm
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, fun _ => rfl, fun x => (ha x).trans (move_one _).symm⟩

private def BySize : Prop :=
  ∀ v w, Nonempty ({x // T.c x = v} ≃ {x // T.c x = w}) → tag v = tag w

private theorem read_shift [Nonempty B] (hr : ∀ v w, T.r v w ↔ link v w)
    (hc : BySize T) (s : Norm (blocks T)) : ∃ d, Shifts T s.val d := by
  obtain ⟨a, ha⟩ := get_perm T s.property
  choose j hj using T.onto
  let f := fun v => T.c (a (j v))
  have hf (x : B) : T.c (a x) = f (T.c x) :=
    (same_fibre T s.property ha _ _).mpr (hj _).symm
  have ht (v) : tag (f v) = tag v := by
    have k (x : B) : T.c x = v ↔ T.c (a x) = f v := by
      change _ ↔ T.c (a x) = T.c (a (j v))
      rw [same_fibre T s.property ha, hj]
    exact (hc v (f v) ⟨subtypeEquiv a k⟩).symm
  have hl (v w) (h : link v w) : link (f v) (f w) := by
    have hk : T.r (T.c (j v)) (T.c (j w)) := by rw [hj, hj, hr]; exact h
    have rev : ¬ T.r (T.c (a (j w))) (T.c (a (j v))) :=
      fun e => no_reverse f ht h ((hr _ _).mp e)
    obtain ⟨k, _⟩ := edge_image T s.property ha _ _ hk rev
    exact (hr _ _).mp k
  obtain ⟨d, hd⟩ := translations f ht hl
  exact ⟨d, a, ha, fun x => (hf x).trans (hd _)⟩

private def QuotientData {A : Type*} [Group A] (H : Subgroup A) (G : Type u) [Group G] :
    Prop := ∃ π : Norm H →* G, Function.Surjective π ∧ ∀ x, π x = 1 ↔ x.val ∈ H

private theorem quotient_data [Nonempty B] (hr : ∀ v w, T.r v w ↔ link v w)
    (hc : BySize T) (hlift : ∀ d : G, ∃ a : Perm B, ∀ x, T.c (a x) = move d (T.c x)) :
    QuotientData (blocks T) G := by
  choose π hπ using read_shift T hr hc
  have h1 : Shifts T 1 1 := ⟨1, fun _ => rfl, fun x => (move_one _).symm⟩
  let q : Norm (blocks T) →* G := {
    toFun := π
    map_one' := shift_unique T (hπ 1) h1
    map_mul' := fun s t => shift_unique T (hπ (s * t)) (shift_mul T (hπ s) (hπ t)) }
  refine ⟨q, ?_, ?_⟩
  · intro d
    obtain ⟨a, ha⟩ := hlift d
    have h : Respects T a := by
      intro x y
      rw [hr, hr, ha, ha]
      exact move_link d _ _
    have k : ∀ x y, T.c (a x) = T.c (a y) ↔ T.c x = T.c y := by
      intro x y
      rw [ha, ha, (move_inj d).eq_iff]
    let s : Norm (blocks T) := ⟨_, relabel T h k⟩
    exact ⟨s, shift_unique T (hπ s) ⟨a, fun _ => rfl, ha⟩⟩
  · intro s
    change π s = 1 ↔ _
    rw [← shift_one T s.property]
    exact ⟨fun e => e ▸ hπ s, shift_unique T (hπ s)⟩

private theorem isolated_swap (hr : ∀ v w, T.r v w ↔ link v w) [DecidableEq (Points T)] :
    ∃ x y, x ≠ y ∧ swap x y ∈ blocks T := by
  classical
  obtain ⟨x, hx⟩ := T.onto none
  obtain ⟨y, hy, hne, _⟩ := T.fresh x x
  have k := swap_keeps T _ _ hy.symm
  refine ⟨node T x, node T y, (node_inj T).ne hne.symm, swap x y, k, ?_⟩
  apply Equiv.ext
  rintro (_ | (z | ⟨⟨v, w⟩, h⟩))
  · exact (swap_apply_of_ne_of_ne (show (none : Points T) ≠ node T x by simp [node])
      (show (none : Points T) ≠ node T y by simp [node])).symm
  · change induce T (swap x y) (kept T k) (node T z) = swap _ _ (node T z)
    rw [act_node]
    by_cases hzx : z = x
    · subst z
      rw [swap_apply_left, swap_apply_left]
    by_cases hzy : z = y
    · subst z
      rw [swap_apply_right, swap_apply_right]
    rw [swap_apply_of_ne_of_ne hzx hzy,
      swap_apply_of_ne_of_ne ((node_inj T).ne hzx) ((node_inj T).ne hzy)]
  · change induce T (swap x y) (kept T k) (edge T v w h) = swap _ _ (edge T v w h)
    have hl := (hr _ _).mp h
    have hv : T.c v ≠ none := by
      intro e
      rw [e] at hl
      exact hl
    have hw : T.c w ≠ none := by
      intro e
      rw [e] at hl
      cases he : T.c v with
      | none => simp [he, link] at hl
      | some z => rcases z with ⟨c | g, t⟩ <;> simp [he, link] at hl
    have ev : swap x y v = v := swap_apply_of_ne_of_ne
      (fun e => hv (by rw [e, hx])) (fun e => hv (by rw [e, hy, hx]))
    have ew : swap x y w = w := swap_apply_of_ne_of_ne
      (fun e => hw (by rw [e, hx])) (fun e => hw (by rw [e, hy, hx]))
    rw [swap_apply_of_ne_of_ne (show edge T v w h ≠ node T x by simp [edge, node])
      (show edge T v w h ≠ node T y by simp [edge, node])]
    rw [act_edge]
    exact edge_eq T ev ew

/- Distinct positive widths encode the vertex types. A common last coordinate
   gives the required divisibility both for labels and for edges. -/

variable (w : Kind G → ℕ) (m : ℕ)

private abbrev Core := Σ v : Vertex G, Fin (w (tag v) + 1)
private abbrev Names := Core w × Fin m

private def board (hm : 4 ≤ m) : Diagram (Vertex G) (Names w m) where
  c := fun x => x.1.1
  r := link
  asym := link_asym
  fresh := by
    intro x y
    have h : ∃ i : Fin m, i ≠ x.2 ∧ i ≠ y.2 := by
      have pick : ∃ i : ℕ, i < m ∧ i ≠ x.2.val ∧ i ≠ y.2.val := by
        by_cases h₀ : 0 = x.2.val ∨ 0 = y.2.val
        · by_cases h₁ : 1 = x.2.val ∨ 1 = y.2.val
          · exact ⟨2, by omega, by omega, by omega⟩
          · exact ⟨1, by omega, fun e => h₁ (.inl e), fun e => h₁ (.inr e)⟩
        · exact ⟨0, by omega, fun e => h₀ (.inl e), fun e => h₀ (.inr e)⟩
      obtain ⟨i, hi, hx, hy⟩ := pick
      exact ⟨⟨i, hi⟩, fun e => hx (congrArg Fin.val e), fun e => hy (congrArg Fin.val e)⟩
    obtain ⟨i, hi, hj⟩ := h
    exact ⟨(x.1, i), rfl, fun e => hi (congrArg Prod.snd e),
      fun e => hj (congrArg Prod.snd e)⟩
  onto v := ⟨(⟨v, 0⟩, ⟨0, by omega⟩), rfl⟩

variable (hm : 4 ≤ m)

private noncomputable def fibre (v : Vertex G) :
    (Fin (w (tag v) + 1) × Fin m) ≃ {x // (board w m hm).c x = v} := by
  let f : Fin (w (tag v) + 1) × Fin m → {x // (board w m hm).c x = v} :=
    fun p => ⟨(⟨v, p.1⟩, p.2), rfl⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y e
    apply Prod.ext
    · apply Fin.ext
      exact congrArg (fun z : {x // (board w m hm).c x = v} => z.val.1.2.val) e
    · exact congrArg (fun z : {x // (board w m hm).c x = v} => z.val.2) e
  · rintro ⟨⟨⟨u, a⟩, b⟩, h⟩
    change u = v at h
    subst u
    exact ⟨(a, b), rfl⟩

private theorem sizes (hw : Function.Injective w) : BySize (board w m hm) := by
  intro u v h
  obtain ⟨e⟩ := h
  have k := Fintype.card_congr
    ((fibre w m hm u).trans (e.trans (fibre w m hm v).symm))
  simp only [Fintype.card_prod, Fintype.card_fin] at k
  exact hw (Nat.succ.inj (Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) k))

private def coreMove (d : G) : Core w → Core w
  | ⟨none, i⟩ => ⟨none, i⟩
  | ⟨some (c, a), i⟩ => ⟨some (c, d * a), i⟩

private theorem core_inv (d : G) (x : Core w) : coreMove w d⁻¹ (coreMove w d x) = x := by
  rcases x with ⟨_ | ⟨c, a⟩, i⟩
  · rfl
  · exact congrArg (fun y => (⟨some (c, y), i⟩ : Core w)) (inv_mul_cancel_left d a)

private theorem lifts (d : G) :
    ∃ a : Perm (Names w m), ∀ x, (board w m hm).c (a x) = move d ((board w m hm).c x) := by
  let b : Perm (Core w) := {
    toFun := coreMove w d
    invFun := coreMove w d⁻¹
    left_inv := core_inv w d
    right_inv := fun x => by simpa using core_inv w d⁻¹ x }
  refine ⟨prodCongr b (Equiv.refl _), ?_⟩
  rintro ⟨⟨_ | ⟨c, t⟩, i⟩, j⟩ <;> rfl

private abbrev Rows := Core w ⊕ {p : Core w × Names w m // link p.1.1 p.2.1.1}

private def peel : Points (board w m hm) ≃ Option (Rows w m × Fin m) where
  toFun
    | none => none
    | some (.inl (x, i)) => some (.inl x, i)
    | some (.inr ⟨((x, i), y), h⟩) => some (.inr ⟨(x, y), h⟩, i)
  invFun
    | none => none
    | some (.inl x, i) => some (.inl (x, i))
    | some (.inr ⟨(x, y), h⟩, i) => some (.inr ⟨((x, i), y), h⟩)
  left_inv := by
    rintro (_ | (⟨x, i⟩ | ⟨⟨⟨x, i⟩, y⟩, h⟩)) <;> rfl
  right_inv := by
    rintro (_ | ⟨x | ⟨⟨x, y⟩, h⟩, i⟩) <;> rfl

/-- Pulling back the subgroup along a surjection pulls back its normalizer. -/
private theorem pull_norm {A : Type*} {C : Type*} [Group A] [Group C] (H : Subgroup A)
    (f : C →* A) (hf : Function.Surjective f) (x : C) :
    x ∈ Norm (H.comap f) ↔ f x ∈ Norm H := by
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro h a
    obtain ⟨c, rfl⟩ := hf a
    simpa only [SetLike.mem_coe, Subgroup.mem_comap, map_mul, map_inv] using h c
  · intro h c
    simpa only [SetLike.mem_coe, Subgroup.mem_comap, map_mul, map_inv] using h (f c)

private theorem pull_data {A : Type*} {C : Type*} [Group A] [Group C] (H : Subgroup A)
    (f : C →* A) (hf : Function.Surjective f) (h : QuotientData H G) :
    QuotientData (H.comap f) G := by
  obtain ⟨π, hπ, hk⟩ := h
  let g : Norm (H.comap f) →* Norm H := {
    toFun := fun x => ⟨f x.val, (pull_norm H f hf _).mp x.property⟩
    map_one' := Subtype.ext (map_one f)
    map_mul' := fun x y => Subtype.ext (map_mul f x.val y.val) }
  refine ⟨π.comp g, ?_, fun x => hk (g x)⟩
  intro y
  obtain ⟨a, ha⟩ := hπ y
  obtain ⟨c, hc⟩ := hf a.val
  have hm : c ∈ Norm (H.comap f) := (pull_norm H f hf c).mpr (hc.symm ▸ a.property)
  have he : g ⟨c, hm⟩ = a := Subtype.ext hc
  exact ⟨⟨c, hm⟩, (congrArg π he).trans ha⟩

private theorem transport (p : ℕ) {A : Type u} [Fintype A] [DecidableEq A]
    (H : Subgroup (Perm A)) (hfix : ∃ z, ∀ g ∈ H, g z = z)
    (hodd : ∃ x y, x ≠ y ∧ swap x y ∈ H)
    (hq : QuotientData H G) (hsize : ∃ r : ℕ, 0 < r ∧
      Fintype.card A = r * (4 * max 1 p) + 1) :
    ∃ R : Recipe p, Realizes R G := by
  let n := Fintype.card A
  let e := Fintype.equivFin A
  let f : Perm (Fin n) →* Perm A := {
    toFun := fun g => e.trans (g.trans e.symm)
    map_one' := by ext a; simp
    map_mul' := by intro g h; ext a; simp [Perm.mul_apply] }
  have hf : Function.Surjective f := by
    intro a
    refine ⟨e.symm.trans (a.trans e), ?_⟩
    ext i
    simp [f]
  have point : ∃ i, ∀ g ∈ H.comap f, g i = i := by
    obtain ⟨x, hx⟩ := hfix
    refine ⟨e x, ?_⟩
    intro g hg
    simpa [f] using congrArg e (hx (f g) hg)
  have sign : ∃ g ∈ H.comap f, Perm.sign g = -1 := by
    obtain ⟨x, y, hxy, hs⟩ := hodd
    refine ⟨swap (e x) (e y), ?_, Perm.sign_swap (e.injective.ne hxy)⟩
    change f (swap (e x) (e y)) ∈ H
    have h : f (swap (e x) (e y)) = swap x y := by
      ext a
      by_cases hax : a = x
      · subst a; simp [f]
      by_cases hay : a = y
      · subst a; simp [f]
      change e.symm (swap (e x) (e y) (e a)) = _
      rw [swap_apply_of_ne_of_ne (e.injective.ne hax) (e.injective.ne hay),
        swap_apply_of_ne_of_ne hax hay, e.symm_apply_apply]
    rw [h]
    exact hs
  obtain ⟨r, hr, hn⟩ := hsize
  have h : n = (r * max 1 p) * 4 + 1 := by unfold n; rw [hn]; ring
  have hk : 0 < r * max 1 p := Nat.mul_pos hr (by omega)
  have lower : 5 ≤ n := by omega
  have odd : Odd n := ⟨r * max 1 p * 2, by omega⟩
  have modFour : n % 4 = 1 := by omega
  have charDiv : max 1 p ∣ n - 1 := by
    refine ⟨r * 4, ?_⟩
    rw [h, Nat.add_sub_cancel]
    ring
  exact ⟨⟨n, lower, odd, modFour, charDiv, H.comap f, point, sign⟩, pull_data H f hf hq⟩

private theorem construct (p : ℕ) (G : Type u) [Group G] [Finite G] :
    ∃ R : Recipe p, Realizes R G := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  let w : Kind G → ℕ := fun c => (Fintype.equivFin (Kind G) c).val
  have hw : Function.Injective w := fun _ _ h =>
    (Fintype.equivFin (Kind G)).injective (Fin.ext h)
  let m := 4 * max 1 p
  have hm : 4 ≤ m := by unfold m; omega
  let T := board w m hm
  letI : Nonempty (Names w m) := ⟨(⟨none, 0⟩, ⟨0, by omega⟩)⟩
  have hr : ∀ v u, T.r v u ↔ link v u := fun _ _ => Iff.rfl
  have hq := quotient_data T hr (sizes w m hm hw) (lifts w m hm)
  refine transport p (blocks T) ?_ (isolated_swap T hr) hq ?_
  · refine ⟨none, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    rfl
  · letI : Nonempty (Rows w m) := ⟨.inl ⟨none, 0⟩⟩
    refine ⟨Fintype.card (Rows w m), Fintype.card_pos, ?_⟩
    simpa only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_congr (peel w m hm)

end RecipeAux

/-- Part 1. The graph and its permutation blocks. -/
theorem makeRecipe (p : ℕ) (G : Type u) [Group G] [Finite G] :
    ∃ R : Recipe p, Realizes R G := by
  exact RecipeAux.construct p G

section
open Polynomial

-- The exponents and the simple zeros of the branch polynomial.
private theorem dlarge (R : Recipe p) : 2 < degreeD R := by
  have hn := R.lower
  have hi : 0 < R.H.index := by
    change 0 < Nat.card (Equiv.Perm (Fin R.n) ⧸ R.H)
    exact Nat.card_pos
  have hq : 1 ≤ max 1 p := le_max_left _ _
  have h : 2 ≤ 2 * max 1 p * R.n * R.H.index ^ 2 := by
    calc
      _ = 2 * 1 * 1 * 1 ^ 2 := by decide
      _ ≤ _ := by gcongr <;> omega
  unfold degreeD
  omega

private theorem dodd (R : Recipe p) : Even (degreeD R - 1) := by
  refine ⟨max 1 p * R.n * R.H.index ^ 2, ?_⟩
  rw [degreeD, Nat.add_sub_cancel_left]
  ring

private theorem castD (R : Recipe p) (hp : ringChar K = p) :
    ringChar K = 0 ∨ (degreeD R : K) = 1 := by
  by_cases h : ringChar K = 0
  · exact Or.inl h
  right
  have he : ((max 1 p : ℕ) : K) = 0 := by
    rw [← hp,max_eq_right (show 1 ≤ ringChar K by omega)]
    exact CharP.cast_eq_zero K (ringChar K)
  simp only [degreeD, Nat.cast_add, Nat.cast_mul, Nat.cast_one, he, mul_zero, zero_mul,
    add_zero]

private noncomputable def hPoly (R : Recipe p) (K : Type u) [Field K] : K[X] :=
  X ^ degreeD R + X + 1

private theorem degH (R : Recipe p) (K : Type u) [Field K] :
    (hPoly R K).natDegree = degreeD R := by
  have hd := dlarge R
  have hu : (X ^ degreeD R + X : K[X]).natDegree = degreeD R := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    simp only [natDegree_X, natDegree_X_pow]
    omega
  rw [hPoly, natDegree_add_eq_left_of_natDegree_lt, hu]
  rw [natDegree_one, hu]
  omega

private theorem simpleH (R : Recipe p) (hp : ringChar K = p) (a : K)
    (h : branch R a = 0) : (degreeD R : K) * a ^ (degreeD R - 1) + 1 ≠ 0 := by
  intro e
  have hd := dlarge R
  have h₁ : (a ^ (degreeD R - 1)) * a + a + 1 = 0 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    exact h
  have h₂ : ((degreeD R : K) - 1) * a = -(degreeD R : K) := by
    linear_combination (degreeD R : K) * h₁ - a * e
  rcases castD R hp with hz|hD
  · have hx := congrArg (fun x : K => x ^ (degreeD R - 1)) h₂
    rw [mul_pow, (dodd R).neg_pow] at hx
    have h₃ : (degreeD R : K) ^ (degreeD R - 1) * (degreeD R : K) +
        (((degreeD R - 1 : ℕ) : K)) ^ (degreeD R - 1) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      linear_combination ((degreeD R : K) - 1) ^ (degreeD R - 1) * e - (degreeD R : K) * hx
    let N := degreeD R ^ (degreeD R - 1) * degreeD R +
        (degreeD R - 1) ^ (degreeD R - 1)
    have hN : (N : K) = 0 := by
      simpa only [N,Nat.cast_add,Nat.cast_mul,Nat.cast_pow] using h₃
    have hdiv : ringChar K ∣ N := (CharP.cast_eq_zero_iff K (ringChar K) N).mp hN
    have hpos : 0 < N := by
      unfold N
      positivity
    rw [hz, zero_dvd_iff] at hdiv
    exact (Nat.ne_of_gt hpos) hdiv
  · simp [hD] at h₂

private theorem unitCounts (R : Recipe p) (hp : ringChar K = p) :
    (R.n : K) ≠ 0 ∧ ((R.n - 2 : ℕ) : K) ≠ 0 ∧ (degreeD R : K) ≠ 0 := by
  have hn := R.lower
  have hd := dlarge R
  by_cases h : ringChar K = 0
  · have aux (m : ℕ) (hm : 0 < m) : (m : K) ≠ 0 := by
      intro he
      have hdv := (CharP.cast_eq_zero_iff K (ringChar K) m).mp he
      rw [h,zero_dvd_iff] at hdv
      omega
    exact ⟨aux _ (by omega),aux _ (by omega),aux _ (by omega)⟩
  have hd' := (castD R hp).resolve_left h
  have he : ((max 1 p : ℕ) : K) = 0 := by
    rw [← hp,max_eq_right (show 1 ≤ ringChar K by omega)]
    exact CharP.cast_eq_zero K (ringChar K)
  have hn' : (R.n : K) = 1 := by
    obtain ⟨b, hb⟩ := R.charDiv
    have heq : R.n = max 1 p * b + 1 := by omega
    rw [heq, Nat.cast_add, Nat.cast_mul, he]
    simp
  have hm : ((R.n - 2 : ℕ) : K) = -1 := by
    rw [Nat.cast_sub (by omega), hn', Nat.cast_ofNat]
    ring
  rw [hn', hd', hm]
  simp

private theorem atOneModCube (R : Recipe p) {A : Type u} [CommRing A]
    (h : (2 : A) = 0) (y : A) (hy : y ^ 3 = 0) :
    (1 + y) ^ (R.n - 2) * ((1 + y) ^ 2 + (1 + y) + 1) = 1 + y ^ 2 := by
  have hsq : (1 + y) ^ 2 = 1 + y ^ 2 := by linear_combination y * h
  have h4 : (1 + y) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide,pow_mul,hsq]
    linear_combination y ^ 2 * h + y * hy
  have he : R.n - 2 = 4 * (R.n / 4 - 1) + 3 := by
    have hn := R.lower
    have := R.modFour
    omega
  rw [he,pow_add,pow_mul,h4,one_pow,one_mul,show (3 : ℕ) = 2 + 1 by decide,pow_succ,hsq]
  linear_combination (1 + 2 * y + 2 * y ^ 2) * h + (5 + 2 * y + y ^ 2) * hy

private theorem critUnique (m : ℕ) (hm : Odd m) (c x y : K) (hc : c ≠ 0)
    (hx : x ^ m * (x ^ 2 - 1) = c) (hy : y ^ m * (y ^ 2 - 1) = c)
    (he : x ^ 2 = y ^ 2) (h2 : (2 : K) ≠ 0) : x = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hxy|hxy
  · exact hxy
  rw [hxy, hm.neg_pow, neg_sq, neg_mul, hy] at hx
  exact False.elim ((mul_ne_zero h2 hc) (by linear_combination -hx))

private theorem manyRoots (R : Recipe p) [IsAlgClosed K] (hp : ringChar K = p) :
    Set.ncard {a : K | branch R a = 0} = degreeD R := by
  classical
  have h0 : hPoly R K ≠ 0 := by
    intro he
    have h := degH R K
    rw [he,natDegree_zero] at h
    have := dlarge R
    omega
  have hnodup : (hPoly R K).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    rw [count_roots]
    by_contra! hh
    have hd : (X - C a) ^ 2 ∣ hPoly R K :=
      dvd_trans (pow_dvd_pow _ (show 2 ≤ (hPoly R K).rootMultiplicity a by omega))
        (pow_rootMultiplicity_dvd _ _)
    obtain ⟨q,hq⟩ := hd
    have ha : eval a (hPoly R K) = 0 := by rw [hq]; simp
    have he : eval a (derivative (hPoly R K)) = 0 := by
      rw [hq, pow_two, derivative_mul, derivative_mul]
      simp
    have hb : branch R a = 0 := by simpa [hPoly,branch] using ha
    apply simpleH R hp a hb
    simpa [hPoly, derivative_X_pow, mul_comm] using he
  have he : {a : K | branch R a = 0} = ↑(hPoly R K).roots.toFinset := by
    ext a
    rw [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots h0]
    simp [IsRoot,hPoly,branch]
  rw [he, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup hnodup,
    ← (IsAlgClosed.splits (hPoly R K)).natDegree_eq_card_roots, degH]

private theorem degCover (R : Recipe p) (s : K) :
    (coverPoly R s).natDegree = R.n := by
  have hn := R.lower
  have hQ : (if ringChar K = 2 then (X ^ 2 + X + 1 : K[X])
      else X ^ 2 - 1).natDegree = 2 := by
    split
    · have hu : (X ^ 2 + X : K[X]).natDegree = 2 := by
        rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
        simp
      rw [natDegree_add_eq_left_of_natDegree_lt, hu]
      simp [hu]
    · rw [natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
      simp
  have hg : (X ^ (R.n - 2) * (if ringChar K = 2 then (X ^ 2 + X + 1 : K[X])
      else X ^ 2 - 1)).natDegree = R.n := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (fun he => by
      rw [he,natDegree_zero] at hQ
      omega),natDegree_X_pow,hQ]
    omega
  rw [coverPoly,natDegree_sub_eq_left_of_natDegree_lt,hg]
  rw [natDegree_C,hg]
  omega

private theorem coverNZ (R : Recipe p) (s : K) : coverPoly R s ≠ 0 := by
  intro he
  have h := degCover R s
  rw [he,natDegree_zero] at h
  have := R.lower
  omega

private theorem charTwo : ringChar K = 2 ↔ (2 : K) = 0 := by
  have h := CharP.cast_eq_zero_iff K (ringChar K) 2
  rw [Nat.cast_ofNat, Nat.dvd_prime Nat.prime_two] at h
  have hu : ringChar K ≠ 1 := by
    intro he
    have h1 := CharP.cast_eq_zero K (ringChar K)
    rw [he,Nat.cast_one] at h1
    exact one_ne_zero h1
  exact (h.trans (or_iff_right hu)).symm

private theorem charTest {L : Type u} [Field L] (f : K →+* L) :
    ringChar K = 2 ↔ ringChar L = 2 := by
  rw [charTwo,charTwo,← f.injective.eq_iff,map_ofNat,map_zero]

private theorem mapBranch {L : Type u} [Field L] (R : Recipe p) (f : K →+* L) (s : K) :
    f (branch R s) = branch R (f s) := by simp [branch]

private theorem mapCover {L : Type u} [Field L] (R : Recipe p) (f : K →+* L) (s : K) :
    (coverPoly R s).map f = coverPoly R (f s) := by
  have hchar := charTest f
  by_cases h : ringChar L = 2 <;> simp [coverPoly, hchar, h, mapBranch]

private theorem branchNonconst (R : Recipe p) {L : Type u} [Field L] [Algebra K L]
    {s : L} (ht : Transcendental K s) (c : K) : branch R s ≠ algebraMap K L c := by
  intro he
  have eq : aeval s (hPoly R K) = aeval s (C c) := by
    simpa [hPoly,branch] using he
  have heq : hPoly R K = C c := by
    by_contra h
    exact ht ⟨hPoly R K - C c,sub_ne_zero.mpr h,by rw [map_sub,eq,sub_self]⟩
  have hd := congrArg natDegree heq
  rw [degH,natDegree_C] at hd
  have := dlarge R
  omega

-- Any common root with the derivative would be a constant.
-- The branch value at the transcendental parameter rules this out.
private theorem coverSep (R : Recipe p) [IsAlgClosed K] (hp : ringChar K = p) :
    (coverPoly R (RatFunc.X : RatFunc K)).Separable := by
  let E := AlgebraicClosure (RatFunc K)
  let f := coverPoly R (RatFunc.X : RatFunc K)
  let g := coverPoly R (0 : K)
  have hg : derivative g ≠ 0 := by
    have hn := R.lower
    have hd : g.natDegree = R.n := degCover R 0
    have hc : g.coeff R.n ≠ 0 := by
      rw [← hd]
      exact leadingCoeff_ne_zero.mpr (coverNZ R 0)
    intro he
    have hz := congrArg (fun q : K[X] => q.coeff (R.n-1)) he
    change (derivative g).coeff (R.n - 1) = (0 : K[X]).coeff (R.n - 1) at hz
    rw [coeff_derivative,coeff_zero] at hz
    have e : R.n - 1 + 1 = R.n := Nat.sub_add_cancel (by omega)
    have hn0 := (unitCounts R hp).1
    simp only [← Nat.cast_add_one,e] at hz
    simp [hc,hn0] at hz
  have hmap : derivative f = (derivative g).map (algebraMap K (RatFunc K)) := by
    rw [← derivative_map]
    unfold g
    rw [mapCover]
    simp only [f,coverPoly,map_zero,derivative_sub,derivative_C]
  have hdroot (x : E) (h : aeval x (derivative f) = 0) :
      ∃ c : K, algebraMap K E c = x := by
    rw [hmap, aeval_map_algebraMap (RatFunc K)] at h
    have hx : ((derivative g).map (algebraMap K E)).IsRoot x :=
      (eval_map_algebraMap _ _).trans h
    exact (IsAlgClosed.splits (derivative g)).mem_range_of_isRoot hg hx
  have hnocommon (x : E) (h : aeval x f = 0) (h' : aeval x (derivative f) = 0) : False := by
    obtain ⟨c,rfl⟩ := hdroot x h'
    have he : (algebraMap (RatFunc K) E) (branch R RatFunc.X) =
        algebraMap K E (c ^ (R.n - 2) * (if ringChar K = 2 then c ^ 2 + c + 1
          else c ^ 2 - 1)) := by
      have hchar := charTest (algebraMap K (RatFunc K))
      by_cases hc : ringChar (RatFunc K) = 2
      · simp [f, coverPoly,hc,sub_eq_zero] at h
        simpa [hchar,hc] using h.symm
      · simp [f, coverPoly,hc,sub_eq_zero] at h
        simpa [hchar,hc] using h.symm
    rw [IsScalarTower.algebraMap_apply K (RatFunc K) E] at he
    exact branchNonconst R RatFunc.transcendental_X _ ((algebraMap (RatFunc K) E).injective he)
  rw [Polynomial.separable_def]
  apply IsRelPrime.isCoprime
  intro q hq hq'
  rw [Polynomial.isUnit_iff_degree_eq_zero]
  by_contra hdeg
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero E q hdeg
  obtain ⟨b,hb⟩ := hq
  obtain ⟨c,hc⟩ := hq'
  apply hnocommon x
  · unfold f
    rw [hb,map_mul,hx,zero_mul]
  · unfold f
    rw [hc,map_mul,hx,zero_mul]

private abbrev LG (R : Recipe p) (a : Option K) :=
  LocalSplit R a ≃ₐ[LaurentSeries K] LocalSplit R a

private structure Place (B : Label R K) (a : Option K) where
  emb : Split R K →+* LocalSplit R a
  const : ∀ c : K, emb (algebraMap (RatFunc K) (Split R K) (algebraMap K (RatFunc K) c)) =
      algebraMap (LaurentSeries K) (LocalSplit R a) (algebraMap K (LaurentSeries K) c)
  gen : emb (algebraMap (RatFunc K) (Split R K) RatFunc.X) =
      algebraMap (LaurentSeries K) (LocalSplit R a) (parameter a)
  restricts : ∀ σ : LG R a, ∃ g : Deck R K, ∀ x, emb (g x) = σ (emb x)
  zeros : ∀ i, aeval (emb (B.root i)) (coverPoly R (parameter a)) = 0
  size : Nat.card (LG R a) = localDegree R a

private theorem makeLabel (R : Recipe p) (K : Type u) [Field K]
    (hs : (coverPoly R (RatFunc.X : RatFunc K)).Separable) : Nonempty (Label R K) := by
  classical
  let F := RatFunc K
  let E := Split R K
  let f := coverPoly R (RatFunc.X : F)
  let T := f.rootSet E
  have hc : Fintype.card T = R.n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans (degCover R _)
  let e : T ≃ Fin R.n := Fintype.equivFinOfCardEq hc
  have hmem (σ : Deck R K) (x : T) : σ x.val ∈ T := by
    obtain ⟨hf,hx⟩ := mem_rootSet.mp x.property
    exact mem_rootSet.mpr ⟨hf,by rw [aeval_algHom_apply,hx,map_zero]⟩
  let π : Deck R K →* Equiv.Perm T :=
    { toFun := fun σ =>
        { toFun := fun x => ⟨σ x.val,hmem σ x⟩
          invFun := fun x => ⟨σ.symm x.val,hmem σ.symm x⟩
          left_inv := fun x => Subtype.ext (σ.symm_apply_apply _)
          right_inv := fun x => Subtype.ext (σ.apply_symm_apply _) }
      map_one' := by apply Equiv.ext; intro x; exact Subtype.ext rfl
      map_mul' := by intro σ τ; apply Equiv.ext; intro x; exact Subtype.ext rfl }
  have hi : Function.Injective π := by
    intro σ τ h
    let D : Subalgebra F E :=
      { carrier := {x | σ x = τ x}
        zero_mem' := (map_zero σ).trans (map_zero τ).symm
        one_mem' := (map_one σ).trans (map_one τ).symm
        mul_mem' := by
          intro x y hx hy
          change σ x = τ x at hx
          change σ y = τ y at hy
          change σ (x*y) = τ (x*y)
          rw [map_mul,map_mul,hx,hy]
        add_mem' := by
          intro x y hx hy
          change σ x = τ x at hx
          change σ y = τ y at hy
          change σ (x+y) = τ (x+y)
          rw [map_add,map_add,hx,hy]
        algebraMap_mem' := fun a => (σ.commutes a).trans (τ.commutes a).symm }
    have hle : Algebra.adjoin F T ≤ D := by
      apply Algebra.adjoin_le
      intro x hx
      exact congrArg Subtype.val (congrArg (fun g : Equiv.Perm T => g ⟨x,hx⟩) h)
    rw [show Algebra.adjoin F T = ⊤ from IsSplittingField.adjoin_rootSet E f] at hle
    exact AlgEquiv.ext fun x => hle (show x ∈ (⊤ : Subalgebra F E) from trivial)
  let φ := (Equiv.permCongrHom e).toMonoidHom.comp π
  refine ⟨⟨fun i => (e.symm i).val, Subtype.val_injective.comp e.symm.injective, ?_,
    φ,(Equiv.permCongrHom e).injective.comp hi,?_⟩⟩
  · intro i
    exact (mem_rootSet.mp (e.symm i).property).2
  · intro σ i
    change σ (e.symm i).val = (e.symm (e (π σ (e.symm i)))).val
    rw [e.symm_apply_apply]
    rfl

private theorem ratEmbedding (K : Type u) [Field K] [IsAlgClosed K] (a : Option K) :
    ∃ f : RatFunc K →ₐ[K] LaurentSeries K, f RatFunc.X = parameter a := by
  let u : LaurentSeries K := HahnSeries.single (1 : ℤ) (1 : K)
  have hu (c : K) : algebraMap K (LaurentSeries K) c ≠ u := by
    intro h
    have h1 := congrArg (fun s : LaurentSeries K => s.coeff 1) h
    simp [LaurentSeries.algebraMap_apply,u] at h1
  have hnc (c : K) : algebraMap K (LaurentSeries K) c ≠ parameter a := by
    intro h
    cases a with
    | none =>
      change algebraMap K (LaurentSeries K) c = u⁻¹ at h
      exact hu c⁻¹ (by rw [map_inv₀,h,inv_inv])
    | some b =>
      change algebraMap K (LaurentSeries K) c = algebraMap K (LaurentSeries K) b + u at h
      exact hu (c - b) (by rw [map_sub,h,add_sub_cancel_left])
  let ev : K[X] →ₐ[K] LaurentSeries K := aeval (parameter a)
  have hn (q : K[X]) (hq : q ≠ 0) : ev q ≠ 0 := by
    intro hz
    have hroot : (q.map (algebraMap K (LaurentSeries K))).IsRoot (parameter a) :=
      (eval_map_algebraMap _ _).trans hz
    obtain ⟨c,hc⟩ := (IsAlgClosed.splits q).mem_range_of_isRoot hq hroot
    exact hnc c hc
  have hv : nonZeroDivisors K[X] ≤ Submonoid.comap ev (nonZeroDivisors (LaurentSeries K)) := by
    intro q hq
    change ev q ∈ nonZeroDivisors (LaurentSeries K)
    rw [mem_nonZeroDivisors_iff_ne_zero] at hq ⊢
    exact hn q hq
  refine ⟨RatFunc.liftAlgHom ev hv,?_⟩
  have hv' : nonZeroDivisors K[X] ≤
      Submonoid.comap ev.toRingHom (nonZeroDivisors (LaurentSeries K)) := hv
  have hev : ev.toRingHom X = parameter a := by
    change aeval (parameter a) (X : K[X]) = _
    simp
  exact (RatFunc.liftRingHom_X ev.toRingHom hv').trans hev

-- Extend substitution into the local splitting field. Normality gives
-- the restriction of each local automorphism to the global field.
private theorem makePlace [IsAlgClosed K] (B : Label R K)
    (hs : (coverPoly R (RatFunc.X : RatFunc K)).Separable) (a : Option K) :
    Nonempty (Place B a) := by
  let F := RatFunc K
  let L := LaurentSeries K
  let E := Split R K
  let M := LocalSplit R a
  let f := coverPoly R (RatFunc.X : F)
  let q := coverPoly R (parameter a)
  obtain ⟨ι,hι⟩ := ratEmbedding K a
  have hm : f.map ι.toRingHom = q := by
    rw [mapCover]
    exact congrArg (coverPoly R) hι
  have hs' : q.Separable := by
    rw [← hm]
    exact hs.map
  have hsp : (f.map ((algebraMap L M).comp ι.toRingHom)).Splits := by
    rw [← map_map,hm]
    exact SplittingField.splits q
  let : Algebra F M := ((algebraMap L M).comp ι.toRingHom).toAlgebra
  let j : E →ₐ[F] M := IsSplittingField.lift E f hsp
  refine ⟨⟨j.toRingHom,?_,?_,?_,?_,?_⟩⟩
  · intro c
    change j (algebraMap F E (algebraMap K F c)) = _
    rw [j.commutes]
    exact congrArg (algebraMap L M) (ι.commutes c)
  · change j (algebraMap F E RatFunc.X) = _
    rw [j.commutes]
    exact congrArg (algebraMap L M) hι
  · intro σ
    let : Algebra E M := j.toRingHom.toAlgebra
    let : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
    let τ : M ≃ₐ[F] M := { σ.toRingEquiv with
      commutes' := fun x => σ.commutes (ι x) }
    exact ⟨τ.restrictNormal E,fun x => τ.restrictNormal_commutes E x⟩
  · intro i
    change aeval (j (B.root i)) q = 0
    rw [← hm,aeval_def,eval₂_map]
    change aeval (j (B.root i)) f = 0
    rw [aeval_algHom_apply]
    exact (congrArg j (B.zero i)).trans (map_zero j)
  · exact Gal.card_of_separable hs'

private def orbitAt (R : Recipe p) (a : Option K) (r : Fin R.n → LocalSplit R a)
    (i j : Fin R.n) : Prop := ∃ σ : LG R a, σ (r i) = r j

private def fixedAt (R : Recipe p) (a : Option K) (r : Fin R.n → LocalSplit R a)
    (i : Fin R.n) : Prop := ∀ σ : LG R a, σ (r i) = r i

private def infTable (R : Recipe p) (K : Type u) [Field K] : Prop :=
  localDegree R (none : Option K) = R.n ∧
  ∀ r : Fin R.n → LocalSplit R (none : Option K), Function.Injective r →
    (∀ i, aeval (r i) (coverPoly R (parameter (none : Option K))) = 0) →
    ∀ i j, orbitAt R none r i j

private def zeroTable (R : Recipe p) (a : K) : Prop :=
  localDegree R (some a) = R.n - 2 ∧
  ∀ r : Fin R.n → LocalSplit R (some a), Function.Injective r →
    (∀ i, aeval (r i) (coverPoly R (parameter (some a))) = 0) →
    ∃ b c, b ≠ c ∧ fixedAt R (some a) r b ∧ fixedAt R (some a) r c ∧
      ∀ i j, i ≠ b → i ≠ c → j ≠ b → j ≠ c → orbitAt R (some a) r i j

private def doubleTable (R : Recipe p) (a : K) : Prop :=
  ∀ r : Fin R.n → LocalSplit R (some a), Function.Injective r →
    (∀ i, aeval (r i) (coverPoly R (parameter (some a))) = 0) →
    ∃ i j, i ≠ j ∧ orbitAt R (some a) r i j ∧
      ∀ k, k ≠ i → k ≠ j → fixedAt R (some a) r k

-- Transport the orbit statements along a place. At a branch zero the
-- same restriction provides the element required by WitnessAt.
private theorem globalAround {B : Label R K} (pl : Place B none) (h : infTable R K)
    (i j : Fin R.n) : ∃ g ∈ B.act.range, g i = j ∧ g ^ R.n = 1 := by
  obtain ⟨σ,he⟩ := h.2 (pl.emb ∘ B.root) (pl.emb.injective.comp B.distinct) pl.zeros i j
  obtain ⟨g,hg⟩ := pl.restricts σ
  have hpow (m : ℕ) (x : Split R K) : pl.emb ((g ^ m) x) = (σ ^ m) (pl.emb x) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ']
      change pl.emb (g ((g ^ m) x)) = σ ((σ ^ m) (pl.emb x))
      rw [hg, ih]
  refine ⟨B.act g, ⟨g,rfl⟩, B.distinct (pl.emb.injective ?_), ?_⟩
  · rw [← B.action, hg]
    exact he
  · have hw : σ ^ R.n = 1 := by
      rw [← h.1, ← pl.size]
      exact pow_card_eq_one'
    have hg1 : g ^ R.n = 1 := by
      apply AlgEquiv.ext
      intro x
      apply pl.emb.injective
      rw [hpow, hw]
      rfl
    rw [← map_pow, hg1, map_one]

private theorem globalMid {B : Label R K} {a : K} (pl : Place B (some a))
    (h : zeroTable R a) :
    WitnessAt B a ∧ ∃ b c, b ≠ c ∧ ∀ i j, i ≠ b → i ≠ c → j ≠ b → j ≠ c →
      ∃ g ∈ B.act.range, g b = b ∧ g c = c ∧ g i = j := by
  obtain ⟨b,c,hbc,hb,hc,ho⟩ := h.2 (pl.emb ∘ B.root)
    (pl.emb.injective.comp B.distinct) pl.zeros
  have move (i j : Fin R.n) (ib : i ≠ b) (ic : i ≠ c) (jb : j ≠ b) (jc : j ≠ c) :
      ∃ g : Deck R K, B.act g b = b ∧ B.act g c = c ∧ B.act g i = j ∧
        ∀ x : Split R K, (∃ y : LaurentSeries K,
          pl.emb x = algebraMap (LaurentSeries K) (LocalSplit R (some a)) y) → g x = x := by
    obtain ⟨σ,he⟩ := ho i j ib ic jb jc
    obtain ⟨g,hg⟩ := pl.restricts σ
    have aux (u v : Fin R.n) (he : σ (pl.emb (B.root u)) = pl.emb (B.root v)) :
        B.act g u = v := by
      apply B.distinct
      apply pl.emb.injective
      rw [← B.action, hg, he]
    refine ⟨g,aux b b (hb σ),aux c c (hc σ),aux i j he,?_⟩
    rintro x ⟨y,hy⟩
    apply pl.emb.injective
    rw [hg,hy,σ.commutes]
  constructor
  · have pick (s : Finset (Fin R.n)) (hs : s.card < R.n) : ∃ i, i ∉ s := by
      have hh : s ≠ Finset.univ := by
        intro he
        simp [he] at hs
      by_contra! hall
      apply hh
      ext i
      simp [hall i]
    have hl := R.lower
    obtain ⟨i,hi⟩ := pick {b,c} (by
      have := Finset.card_insert_le b ({c} : Finset (Fin R.n))
      simp only [Finset.card_singleton] at this
      omega)
    obtain ⟨j,hj⟩ := pick {b,c,i} (by
      have := Finset.card_insert_le b ({c,i} : Finset (Fin R.n))
      have h1 := Finset.card_insert_le c ({i} : Finset (Fin R.n))
      simp only [Finset.card_singleton] at h1
      omega)
    simp at hi hj
    obtain ⟨g,gb,_,gi,hg⟩ := move i j hi.1 hi.2 hj.1 hj.2.1
    exact ⟨pl.emb,g,pl.const,pl.gen,⟨i,by rw [gi]; exact hj.2.2⟩,⟨b,gb⟩,hg⟩
  · refine ⟨b,c,hbc,?_⟩
    intro i j ib ic jb jc
    obtain ⟨g,gb,gc,gi,_⟩ := move i j ib ic jb jc
    exact ⟨B.act g,⟨g,rfl⟩,gb,gc,gi⟩

private theorem globalSwap {B : Label R K} {a : K} (pl : Place B (some a))
    (h : doubleTable R a) : ∃ i j, i ≠ j ∧ Equiv.swap i j ∈ B.act.range := by
  obtain ⟨i,j,hij,⟨σ,he⟩,hf⟩ := h (pl.emb ∘ B.root)
    (pl.emb.injective.comp B.distinct) pl.zeros
  obtain ⟨g,hg⟩ := pl.restricts σ
  have hgi : B.act g i = j := by
    apply B.distinct
    apply pl.emb.injective
    rw [← B.action, hg]
    exact he
  have rest (k : Fin R.n) (ki : k ≠ i) (kj : k ≠ j) : B.act g k = k := by
    apply B.distinct
    apply pl.emb.injective
    rw [← B.action, hg]
    exact hf k ki kj σ
  have hgj : B.act g j = i := by
    by_contra hj
    have hn : B.act g j ≠ j := fun e => hij ((B.act g).injective (hgi.trans e.symm))
    exact hn ((B.act g).injective (rest _ hj hn))
  refine ⟨i,j,hij,g,?_⟩
  ext k
  by_cases ki : k = i
  · simp [ki,hgi]
  by_cases kj : k = j
  · simp [kj,hgj]
  rw [Equiv.swap_apply_of_ne_of_ne ki kj, rest k ki kj]

private theorem exhaustOrbit {n : ℕ} {G E : Type u} [Group G] [Finite G]
    (r : Fin n → E) (hi : Function.Injective r) (A : G → E → E)
    (s : Finset (Fin n)) (x : Fin n) (_hx : x ∈ s)
    (hdiv : s.card ≤ Nat.card G)
    (hstay : ∀ σ, ∃ j ∈ s, A σ (r x) = r j)
    (hfree : Function.Injective (fun σ => A σ (r x))) :
    Nat.card G = s.card ∧ ∀ j ∈ s, ∃ σ, A σ (r x) = r j := by
  classical
  let := Fintype.ofFinite G
  let t := Finset.univ.image (fun σ => A σ (r x))
  have sub : t ⊆ s.image r := by
    intro z hz
    obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j,hj,he⟩ := hstay σ
    exact Finset.mem_image.mpr ⟨j,hj,he.symm⟩
  have ct : t.card = Nat.card G := by
    rw [Nat.card_eq_fintype_card]
    exact (Finset.card_image_of_injective _ hfree).trans Finset.card_univ
  have cs : (s.image r).card = s.card := Finset.card_image_of_injective _ hi
  have eq : t = s.image r := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [cs,ct]
    exact hdiv
  constructor
  · rw [← ct,eq,cs]
  · intro j hj
    have hh : r j ∈ t := eq.symm ▸ Finset.mem_image_of_mem r hj
    obtain ⟨σ,_,he⟩ := Finset.mem_image.mp hh
    exact ⟨σ,he⟩

private theorem twoBound {n : ℕ} {G E : Type u} [Group G] [Finite G]
    (r : Fin n → E) (hi : Function.Injective r) (A : G → E → E)
    (hai : ∀ σ, Function.Injective (A σ))
    (hfaith : ∀ σ τ, (∀ i, A σ (r i) = A τ (r i)) → σ = τ)
    (hmaps : ∀ σ i, ∃ j, A σ (r i) = r j)
    (i j : Fin n) (hij : i ≠ j)
    (hfix : ∀ k, k ≠ i → k ≠ j → ∀ σ, A σ (r k) = r k) :
    Nat.card G ≤ 2 ∧ (1 < Nat.card G → ∃ σ, A σ (r i) = r j) := by
  classical
  let := Fintype.ofFinite G
  have hpair (σ : G) (k : Fin n) (hk : k = i ∨ k = j) :
      A σ (r k) = r i ∨ A σ (r k) = r j := by
    obtain ⟨l,hl⟩ := hmaps σ k
    by_cases ei : l = i
    · exact Or.inl (hl.trans (congrArg r ei))
    by_cases ej : l = j
    · exact Or.inr (hl.trans (congrArg r ej))
    have ek := hi (hai σ (hl.trans (hfix _ ei ej σ).symm))
    exact False.elim (hk.elim (fun h => ei (ek.symm.trans h)) (fun h => ej (ek.symm.trans h)))
  have hf : Function.Injective (fun σ => A σ (r i)) := by
    intro σ τ he
    apply hfaith
    intro k
    by_cases ki : k = i
    · rw [ki]
      exact he
    by_cases kj : k = j
    · rw [kj]
      have hs : A σ (r j) ≠ A σ (r i) := (hai σ).ne (hi.ne hij.symm)
      have ht : A τ (r j) ≠ A τ (r i) := (hai τ).ne (hi.ne hij.symm)
      have h1 := hpair σ i (.inl rfl)
      have h2 := hpair σ j (.inr rfl)
      have h3 := hpair τ j (.inr rfl)
      change A σ (r i) = A τ (r i) at he
      rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rcases h3 with h3|h3 <;> grind
    rw [hfix k ki kj, hfix k ki kj]
  let t := Finset.univ.image (fun σ => A σ (r i))
  have ct : t.card = Nat.card G := by
    rw [Nat.card_eq_fintype_card]
    exact (Finset.card_image_of_injective _ hf).trans Finset.card_univ
  have hs : t ⊆ {r i,r j} := by
    intro z hz
    obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hz
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hpair σ i (.inl rfl)
  have cs : ({r i,r j} : Finset E).card = 2 := by simp [hi.ne hij]
  constructor
  · rw [← ct,← cs]
    exact Finset.card_le_card hs
  · intro hl
    have heq := Finset.eq_of_subset_of_card_le hs (by rw [cs,ct]; exact hl)
    have hm : r j ∈ t := by rw [heq]; simp
    obtain ⟨σ,_,he⟩ := Finset.mem_image.mp hm
    exact ⟨σ,he⟩

private theorem common_of_sq {f : K[X]} {a : K} (h : (X - C a)^2 ∣ f) :
    f.eval a = 0 ∧ (derivative f).eval a = 0 := by
  obtain ⟨q,rfl⟩ := h
  rw [pow_two,derivative_mul,derivative_mul]
  simp

private theorem sq_of_cube {f : K[X]} {a : K} (h : (X - C a)^3 ∣ f) :
    (X - C a)^2 ∣ derivative f := by
  obtain ⟨q,rfl⟩ := h
  rw [derivative_mul,derivative_pow]
  refine dvd_add (dvd_mul_of_dvd_left ?_ _) (dvd_mul_of_dvd_left ?_ _)
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · exact pow_dvd_pow _ (by decide)

-- Every constant has some simple preimage under the branch polynomial.
private theorem simpleOver (R : Recipe p) [IsAlgClosed K] (hp : ringChar K = p) (c : K) :
    ∃ a : K, branch R a = c ∧ (degreeD R : K) * a ^ (degreeD R - 1) + 1 ≠ 0 := by
  classical
  have hd := dlarge R
  let f := hPoly R K - C c
  have hdeg : f.natDegree = degreeD R := by
    unfold f
    rw [natDegree_sub_eq_left_of_natDegree_lt,degH]
    rw [natDegree_C,degH]
    omega
  have hf : f ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at hdeg
    omega
  have hcard : f.roots.card = degreeD R :=
    (IsAlgClosed.splits f).natDegree_eq_card_roots.symm.trans hdeg
  by_contra! h
  have universal (a : K) (ha : a ∈ f.roots) :
      (degreeD R : K) * a ^ (degreeD R - 1) + 1 = 0 ∧
        ((degreeD R : K) - 1) * a = (degreeD R : K) * (c - 1) := by
    have he : branch R a = c := by
      simpa [f,hPoly,IsRoot,branch,sub_eq_zero] using (mem_roots hf).mp ha
    have h₁ : (a ^ (degreeD R - 1)) * a + a + 1 = c := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      exact he
    have hh := h a he
    refine ⟨hh,?_⟩
    linear_combination (degreeD R : K) * h₁ - a * hh
  obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [hcard]; omega : 0 < f.roots.card)
  obtain ⟨he,he'⟩ := universal a ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp [zero_pow (show degreeD R - 1 ≠ 0 by omega)] at he
  have hu : (degreeD R : K) - 1 ≠ 0 := by
    intro hu
    have hc : c = 1 := by
      rw [hu,zero_mul] at he'
      exact sub_eq_zero.mp ((mul_eq_zero.mp he'.symm).resolve_left (unitCounts R hp).2.2)
    have hz := h 0 (by simp [branch, hc, zero_pow (show degreeD R ≠ 0 by omega)])
    simp [zero_pow (show degreeD R - 1 ≠ 0 by omega)] at hz
  have hall (b : K) (hb : b ∈ f.roots) : b = a :=
    mul_left_cancel₀ hu ((universal b hb).2.trans he'.symm)
  have hbig : 3 ≤ f.rootMultiplicity a := by
    rw [← count_roots,Multiset.count_eq_card.mpr (fun b hb => (hall b hb).symm),hcard]
    omega
  have h3 := dvd_trans (pow_dvd_pow (X - C a) hbig) (pow_rootMultiplicity_dvd _ _)
  have hz := (common_of_sq (sq_of_cube h3)).2
  have heq : (degreeD R : K) * ((degreeD R - 1 : ℕ) : K) * a ^ (degreeD R - 1 - 1) = 0 := by
    simpa [f,hPoly,derivative_X_pow,mul_assoc,mul_left_comm,mul_comm] using hz
  rw [Nat.cast_sub (by omega),Nat.cast_one] at heq
  exact mul_ne_zero (mul_ne_zero (unitCounts R hp).2.2 hu) (pow_ne_zero _ ha0) heq

private theorem oddSub (R : Recipe p) : Odd (R.n - 2) := by
  obtain ⟨m,hm⟩ := R.odd
  have := R.lower
  exact ⟨m-1,by omega⟩

private theorem coverDeriv (R : Recipe p) (a : K) :
    derivative (coverPoly R a) =
      X ^ (R.n - 3) * (C (R.n : K) * X ^ 2 - C ((R.n - 2 : ℕ) : K)) := by
  have hn := R.lower
  have h2 : R.n - 2 + 2 = R.n := by omega
  have h3 : R.n - 2 + 1 = R.n - 1 := by omega
  have h4 : R.n - 1 = R.n - 3 + 2 := by omega
  have h5 : R.n - 2 - 1 = R.n - 3 := by omega
  by_cases hc : ringChar K = 2
  · have he : (((R.n - 1 : ℕ) : K)) = 0 := by
      obtain ⟨m,hm⟩ := R.odd
      rw [hm,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_ofNat,charTwo.mp hc,zero_mul]
    have hneg : (1 : K) = -1 := by linear_combination charTwo.mp hc
    have hq : coverPoly R a = X ^ R.n + X ^ (R.n - 1) - X ^ (R.n - 2) - C (branch R a) := by
      rw [coverPoly,if_pos hc,mul_add,mul_add,mul_one,← pow_succ,← pow_add,h2,h3]
      have hv : (X : K[X]) ^ (R.n - 2) = -X ^ (R.n - 2) := by
        have heq := congrArg (fun v : K => C v * X ^ (R.n - 2)) hneg
        change C (1 : K) * X ^ (R.n - 2) = C (-1 : K) * X ^ (R.n - 2) at heq
        rw [map_neg,map_one,neg_mul,one_mul] at heq
        exact heq
      rw [sub_eq_add_neg _ (X ^ (R.n - 2)),← hv]
    rw [hq,derivative_sub,derivative_sub,derivative_add,derivative_C,
      derivative_X_pow, derivative_X_pow, derivative_X_pow, he, map_zero,h4,h5,pow_add]
    ring
  · have hq : coverPoly R a = X ^ R.n - X ^ (R.n - 2) - C (branch R a) := by
      rw [coverPoly,if_neg hc,mul_sub,mul_one,← pow_add,h2]
    rw [hq,derivative_sub,derivative_sub,derivative_C,derivative_X_pow,derivative_X_pow,
      sub_zero,h4,h5,pow_add]
    ring

private theorem critEq (R : Recipe p) (a x : K) (ha : branch R a ≠ 0)
    (h : (X - C x)^2 ∣ coverPoly R a) :
    x ≠ 0 ∧ (R.n : K) * x ^ 2 = ((R.n - 2 : ℕ) : K) := by
  have hn := R.lower
  obtain ⟨hv,hd⟩ := common_of_sq h
  have hx : x ≠ 0 := by
    intro e
    rw [e,coverPoly,eval_sub,eval_mul,eval_pow,eval_X,zero_pow (show R.n - 2 ≠ 0 by omega),zero_mul,
      eval_C,zero_sub,neg_eq_zero] at hv
    exact ha hv
  rw [coverDeriv,eval_mul,eval_pow,eval_X] at hd
  have hrest := (mul_eq_zero.mp hd).resolve_left (pow_ne_zero _ hx)
  exact ⟨hx,by simpa [sub_eq_zero] using hrest⟩

private theorem uniqueDouble (R : Recipe p) (hp : ringChar K = p) (a x y : K)
    (ha : branch R a ≠ 0) (hx : (X - C x)^2 ∣ coverPoly R a)
    (hy : (X - C y)^2 ∣ coverPoly R a) : x = y := by
  have hsq := mul_left_cancel₀ (unitCounts R hp).1
    ((critEq R a x ha hx).2.trans (critEq R a y ha hy).2.symm)
  by_cases hc : ringChar K = 2
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he|he
    · exact he
    · linear_combination he - y * (charTwo.mp hc)
  apply critUnique _ (oddSub R) (branch R a) x y ha _ _ hsq (mt charTwo.mpr hc)
  · simpa [coverPoly,hc,sub_eq_zero] using (common_of_sq hx).1
  · simpa [coverPoly,hc,sub_eq_zero] using (common_of_sq hy).1

private theorem critOne (R : Recipe p) (hp : ringChar K = p) (a x : K)
    (ha : branch R a ≠ 0) (hx : (X - C x)^2 ∣ coverPoly R a) (hc : ringChar K = 2) :
    x = 1 ∧ branch R a = 1 := by
  have hn := R.lower
  have hs := (critEq R a x ha hx).2
  have h2 := charTwo.mp hc
  rw [Nat.cast_sub (by omega),Nat.cast_ofNat,h2,sub_zero] at hs
  have he : x ^ 2 = (1 : K) ^ 2 :=
    mul_left_cancel₀ (unitCounts R hp).1 (by simpa using hs)
  have h1 : x = 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
    · exact h
    · linear_combination h - h2
  have hval := (common_of_sq hx).1
  rw [h1] at hval
  simp only [coverPoly,if_pos hc,eval_sub,eval_mul,eval_pow,eval_add,eval_X,eval_one,eval_C,
    one_pow,one_mul] at hval
  exact ⟨h1,by linear_combination h2 - hval⟩

-- In characteristic two translate the critical point to zero and
-- compute modulo the cube of the translated variable.
private theorem noTriple (R : Recipe p) (hp : ringChar K = p) (a x : K)
    (ha : branch R a ≠ 0) (h : (X - C x)^3 ∣ coverPoly R a) : False := by
  have hsq := dvd_trans (pow_dvd_pow (X - C x) (show 2 ≤ 3 by decide)) h
  by_cases hc : ringChar K = 2
  · obtain ⟨rfl,hb⟩ := critOne R hp a x ha hsq hc
    let I := Ideal.span ({(X : K[X]) ^ 3} : Set K[X])
    let π := Ideal.Quotient.mk I
    let y := π X
    have hy : y ^ 3 = 0 := by
      rw [show y = π X from rfl,← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have h2 : (2 : K[X] ⧸ I) = 0 := by
      have hea : (1 : K) + 1 = 0 := by linear_combination charTwo.mp hc
      have heq := congrArg (π.comp C) hea
      rw [map_add,map_one,map_zero] at heq
      linear_combination heq
    let e := eval₂RingHom (π.comp C) (1+y)
    have he : e (coverPoly R a) = 0 := by
      obtain ⟨q,hq⟩ := h
      rw [hq,map_mul,map_pow,map_sub]
      simp [e,hy]
    simp only [coverPoly,if_pos hc,hb,map_sub,map_mul,map_pow,map_add,map_one] at he
    have hX : e X = 1 + y := by simp [e]
    rw [hX, atOneModCube R h2 y hy,add_sub_cancel_left] at he
    have hd : (X : K[X]) ^ 3 ∣ X ^ 2 := by
      rw [← Ideal.mem_span_singleton]
      have hπ : π (X ^ 2) = 0 := by rw [map_pow]; exact he
      exact Ideal.Quotient.eq_zero_iff_mem.mp hπ
    have hl := natDegree_le_of_dvd hd (pow_ne_zero _ X_ne_zero)
    simp at hl
  · have hz := (common_of_sq (sq_of_cube h)).2
    obtain ⟨hx,hs⟩ := critEq R a x ha hsq
    rw [coverDeriv, derivative_mul,eval_add,eval_mul,eval_sub,eval_mul,eval_C,eval_pow,eval_X,
      eval_C,hs,sub_self,mul_zero,zero_add,eval_mul,eval_pow,eval_X] at hz
    have hh := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hx)
    have hnc := (unitCounts R hp).1
    have h2 := mt charTwo.mpr hc
    simp [hnc,hx] at hh
    exact h2 (by linear_combination hh)

private theorem someCritical (R : Recipe p) [IsAlgClosed K] (hp : ringChar K = p) :
    ∃ a x : K, branch R a ≠ 0 ∧ (degreeD R : K) * a ^ (degreeD R - 1) + 1 ≠ 0 ∧
      eval x (coverPoly R a) = 0 ∧ eval x (derivative (coverPoly R a)) = 0 := by
  have hn := R.lower
  obtain ⟨hn0,hm0,_⟩ := unitCounts R hp
  by_cases hc : ringChar K = 2
  · have h2 := charTwo.mp hc
    have hz : branch R (0 : K) = 1 := by
      simp [branch,zero_pow (show degreeD R ≠ 0 by have := dlarge R; omega)]
    refine ⟨0,1,by rw [hz]; exact one_ne_zero,?_,?_,?_⟩
    · simp [zero_pow (show degreeD R - 1 ≠ 0 by have := dlarge R; omega)]
    · simp only [coverPoly,if_pos hc,eval_sub,eval_mul,eval_pow,eval_add,eval_X,eval_one,eval_C,
        one_pow,one_mul,hz]
      linear_combination h2
    · rw [coverDeriv,Nat.cast_sub (by omega),Nat.cast_ofNat,h2]
      simp
  have h2 := mt charTwo.mpr hc
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (((R.n - 2 : ℕ) : K) / (R.n : K))
    (show (0 : ℕ) < 2 by decide)
  have hs : (R.n : K) * x ^ 2 = ((R.n - 2 : ℕ) : K) := by
    rw [hx,mul_div_cancel₀ _ hn0]
  have hx0 : x ≠ 0 := by
    intro he
    simp [he] at hs
    exact hm0 hs.symm
  have hx1 : x ^ 2 - 1 ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he,mul_one,Nat.cast_sub (by omega),Nat.cast_ofNat] at hs
    exact h2 (by linear_combination hs)
  obtain ⟨a,ha,hu⟩ := simpleOver R hp (x ^ (R.n - 2) * (x ^ 2 - 1))
  refine ⟨a,x,ha.symm ▸ mul_ne_zero (pow_ne_zero _ hx0) hx1,hu,?_,?_⟩
  · simp [coverPoly,hc,ha]
  · simp [coverDeriv,hs]

section Reduction

variable {A : Type u} [CommRing A] [IsDomain A]

private theorem pairFactor (f : A[X]) (x y : A) (hx : eval x f = 0) (hy : eval y f = 0)
    (hne : x ≠ y) : (X - C x) * (X - C y) ∣ f := by
  obtain ⟨g,hg⟩ := (dvd_iff_isRoot.mpr hx : X - C x ∣ f)
  rw [hg,eval_mul,eval_sub,eval_X,eval_C] at hy
  rw [hg]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr
    ((mul_eq_zero.mp hy).resolve_left (sub_ne_zero.mpr hne.symm)))

private theorem reducePair (ρ : A →+* K) (f : A[X]) (x y : A)
    (hx : eval x f = 0) (hy : eval y f = 0) (hne : x ≠ y) (he : ρ x = ρ y) :
    (X - C (ρ x)) ^ 2 ∣ f.map ρ := by
  obtain ⟨q,hq⟩ := pairFactor f x y hx hy hne
  rw [hq,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_sub,
    map_X,map_C,map_C,← he,pow_two]
  exact dvd_mul_right _ _

private theorem reduceThree (ρ : A →+* K) (f : A[X]) (x y z : A)
    (hx : eval x f = 0) (hy : eval y f = 0) (hz : eval z f = 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (he : ρ x = ρ y) (he' : ρ x = ρ z) :
    (X - C (ρ x)) ^ 3 ∣ f.map ρ := by
  obtain ⟨g,hg⟩ := pairFactor f x y hx hy hxy
  rw [hg,eval_mul,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C] at hz
  have hzg := (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr hxz.symm) (sub_ne_zero.mpr hyz.symm))
  obtain ⟨q,hq⟩ := (dvd_iff_isRoot.mpr hzg : X - C z ∣ g)
  rw [hg,hq,← mul_assoc]
  simp only [Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,← he,← he']
  rw [show (3 : ℕ) = 2 + 1 by decide,pow_succ,pow_two]
  exact dvd_mul_right _ _

private theorem exceptionalPair (R : Recipe p) (hp : ringChar K = p) (a : K)
    (ha : branch R a ≠ 0) (ρ : A →+* K) (f : A[X]) (hf : f.map ρ = coverPoly R a)
    (x : Fin R.n → A) (hi : Function.Injective x) (hz : ∀ i, eval (x i) f = 0) :
    ∃ i j, i ≠ j ∧ ∀ k, k ≠ i → k ≠ j → ∀ l, ρ (x k) = ρ (x l) → k = l := by
  have hn := R.lower
  by_cases hc : ∃ i j, i ≠ j ∧ ρ (x i) = ρ (x j)
  · obtain ⟨i,j,hij,he⟩ := hc
    refine ⟨i,j,hij,?_⟩
    intro k hki hkj l hkl
    by_contra hne
    have h₁ := reducePair ρ f _ _ (hz i) (hz j) (hi.ne hij) he
    have h₂ := reducePair ρ f _ _ (hz k) (hz l) (hi.ne hne) hkl
    rw [hf] at h₁ h₂
    have h₃ := reduceThree ρ f _ _ _ (hz i) (hz j) (hz k) (hi.ne hij)
      (hi.ne hki.symm) (hi.ne hkj.symm) he (uniqueDouble R hp a _ _ ha h₁ h₂)
    rw [hf] at h₃
    exact noTriple R hp a _ ha h₃
  · refine ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp,?_⟩
    exact fun k _ _ l e => Classical.byContradiction fun h => hc ⟨k,l,h,e⟩

private theorem actionBound (R : Recipe p) (hp : ringChar K = p) (a : K)
    (ha : branch R a ≠ 0) (ρ : A →+* K) (f : A[X]) (hf : f.map ρ = coverPoly R a)
    (x : Fin R.n → A) (hi : Function.Injective x) (hz : ∀ i, eval (x i) f = 0)
    {G : Type u} [Group G] [Finite G] (g : G → A → A)
    (hinj : ∀ σ, Function.Injective (g σ))
    (hfaith : ∀ σ τ, (∀ i, g σ (x i) = g τ (x i)) → σ = τ)
    (hmaps : ∀ σ i, ∃ j, g σ (x i) = x j) (hinv : ∀ σ i, ρ (g σ (x i)) = ρ (x i)) :
    Nat.card G ≤ 2 ∧ (1 < Nat.card G →
      ∃ i j, i ≠ j ∧ (∃ σ, g σ (x i) = x j) ∧ ∀ k, k ≠ i → k ≠ j → ∀ σ, g σ (x k) = x k) := by
  obtain ⟨i,j,hij,huniq⟩ := exceptionalPair R hp a ha ρ f hf x hi hz
  have hfix (k) (hki : k ≠ i) (hkj : k ≠ j) (σ) : g σ (x k) = x k := by
    obtain ⟨l,hl⟩ := hmaps σ k
    have he := hinv σ k
    rw [hl] at he
    rw [hl,huniq k hki hkj l he.symm]
  have ht := twoBound x hi g hinj hfaith hmaps i j hij hfix
  exact ⟨ht.1,fun h => ⟨i,j,hij,ht.2 h,hfix⟩⟩

end Reduction

section Scaled

variable {A : Type u} [CommRing A] [IsDomain A]

-- If the product of all conjugates is divisible by the parameter,
-- multiplying their equations bounds the exponent by the group size.
private theorem normBound {G : Type u} [Fintype G] (ρ : A →+* K)
    (e : ℕ) (u : A) (hu : u ≠ 0) (hr : ρ u = 0) (x b c : G → A)
    (hc : ∀ i, ρ (c i) ≠ 0) (hx : ∀ i, x i ^ e * b i = u * c i)
    (hn : u ∣ ∏ i, x i) : e ≤ Fintype.card G := by
  obtain ⟨z,hz⟩ := hn
  have hprod : (∏ i, x i) ^ e * ∏ i, b i = u ^ Fintype.card G * ∏ i, c i := by
    rw [← Finset.prod_pow,← Finset.prod_mul_distrib]
    simp only [hx,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
  by_contra! h
  have he : e = Fintype.card G + (e - Fintype.card G) := by omega
  rw [hz,mul_pow,show u ^ e = u ^ Fintype.card G * u ^ (e - Fintype.card G) by rw [← pow_add,← he],mul_assoc,mul_assoc] at hprod
  have hr' := congrArg ρ (mul_left_cancel₀ (pow_ne_zero _ hu) hprod)
  have hn' : (∏ i, ρ (c i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hc i)
  simp only [map_mul,map_pow,hr,zero_pow (show e - Fintype.card G ≠ 0 by omega),
    zero_mul,map_prod] at hr'
  exact hn' hr'.symm

private theorem scaledUnique (ρ : A →+* K) (e : ℕ) (he : (e : K) ≠ 0)
    (b c : A[X]) (hb : eval 0 (b.map ρ) ≠ 0) (hc : eval 0 (c.map ρ) ≠ 0)
    (x y z : A) (hx : ρ x = 0) (hy : ρ y ≠ 0) (heq : ρ y = ρ z)
    (hy' : y ^ e * eval (x*y) b * eval x c = eval x b * eval (x*y) c)
    (hz' : z ^ e * eval (x*z) b * eval x c = eval x b * eval (x*z) c) : y = z := by
  let f := X ^ e * (b.comp (C x * X)) * C (eval x c) - C (eval x b) * (c.comp (C x * X))
  have hyf : eval y f = 0 := by simp only [f,eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_comp,hy',sub_self]
  have hzf : eval z f = 0 := by simp only [f,eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_comp,hz',sub_self]
  by_contra h
  have hd := (common_of_sq (reducePair ρ f y z hyf hzf h heq)).2
  have hm : f.map ρ =
      X ^ e * C (eval 0 (b.map ρ)) * C (eval 0 (c.map ρ)) -
        C (eval 0 (b.map ρ)) * C (eval 0 (c.map ρ)) := by
    have hm' (p : A[X]) : ρ (eval x p) = eval 0 (p.map ρ) := by
      rw [Polynomial.eval_map,← hx,eval₂_at_apply]
    simp [f,map_comp,hx,hm',comp_zero]
  rw [hm] at hd
  simp [derivative_X_pow,he,hy] at hd
  simp at hb hc
  exact hd.elim hb hc

-- When x divides s, the quotient s/x satisfies a rescaled equation.
-- Its simple residue forces any automorphism fixing x to fix s.
private theorem scaledFree (ρ : A →+* K) (e : ℕ) (he : (e : K) ≠ 0)
    (b c : A[X]) (hb : eval 0 (b.map ρ) ≠ 0) (hc : eval 0 (c.map ρ) ≠ 0)
    (u x s : A) (hx : ρ x = 0) (hs : ρ s = 0)
    (hx0 : x ≠ 0) (hu : x ^ e * eval x b = u * eval x c)
    (hdiv : x ∣ s) (σ : A →+* A) (hσ : ∀ y, ρ (σ y) = ρ y) (hfix : σ x = x)
    (hs₁ : s ^ e * eval s b = u * eval s c)
    (hs₂ : (σ s) ^ e * eval (σ s) b = u * eval (σ s) c) :
    σ s = s := by
  have hscale (v : A) (hv : (x * v) ^ e * eval (x * v) b = u * eval (x * v) c) :
      v ^ e * eval (x*v) b * eval x c = eval x b * eval (x*v) c := by
    apply mul_left_cancel₀ (pow_ne_zero e hx0)
    rw [mul_pow] at hv
    linear_combination eval x c * hv - eval (x*v) c * hu
  obtain ⟨y,rfl⟩ := hdiv
  rw [map_mul,hfix] at hs₂ ⊢
  have hy : ρ y ≠ 0 := by
    intro hz
    have he0 : e ≠ 0 := by rintro rfl; simp at he
    have hh := congrArg ρ (hscale y hs₁)
    have hm (p : A[X]) (v : A) (hv : ρ v = 0) :
        ρ (eval v p) = eval 0 (p.map ρ) := by
      rw [Polynomial.eval_map,← hv,eval₂_at_apply]
    simp only [map_mul,map_pow,hz,zero_pow he0,zero_mul,hm b x hx,hm c (x*y) hs] at hh
    exact mul_ne_zero hb hc hh.symm
  exact congrArg (x * ·) (scaledUnique ρ e he b c hb hc x y (σ y) hx hy (hσ y).symm
    (hscale y hs₁) (hscale (σ y) hs₂)).symm

private theorem largeOrbit {n : ℕ} {G : Type u} [Group G] [Fintype G] (ρ : A →+* K)
    (b c : A[X]) (hb : eval 0 (b.map ρ) ≠ 0) (hc : eval 0 (c.map ρ) ≠ 0)
    (u : A) (hu : u ≠ 0) (hur : ρ u = 0)
    (x : Fin n → A) (hi : Function.Injective x) (s : Finset (Fin n)) (he : (s.card : K) ≠ 0)
    (hsmall : ∀ i ∈ s, ρ (x i) = 0) (hnz : ∀ i ∈ s, x i ≠ 0)
    (heq : ∀ i ∈ s, x i ^ s.card * eval (x i) b = u * eval (x i) c)
    (hdiv : ∀ i ∈ s, ∀ j ∈ s, x i ∣ x j)
    (act : G →* (A ≃+* A)) (hρ : ∀ σ y, ρ (act σ y) = ρ y)
    (hfix : ∀ σ, (∀ i ∈ s, act σ (x i) = x i) → σ = 1)
    (hstay : ∀ σ i, i ∈ s → ∃ j ∈ s, act σ (x i) = x j)
    (hnorm : ∀ i ∈ s, u ∣ ∏ σ, act σ (x i)) :
    Nat.card G = s.card ∧ ∀ i ∈ s, ∀ j ∈ s, ∃ σ, act σ (x i) = x j := by
  classical
  have each (i : Fin n) (h : i ∈ s) :
      Nat.card G = s.card ∧ ∀ j ∈ s, ∃ σ, act σ (x i) = x j := by
    have horb (σ : G) : (act σ (x i)) ^ s.card * eval (act σ (x i)) b =
        u * eval (act σ (x i)) c := by
      obtain ⟨j,hj,hx⟩ := hstay σ i h
      rw [hx]
      exact heq j hj
    have hbound : s.card ≤ Nat.card G := by
      rw [Nat.card_eq_fintype_card]
      apply normBound ρ s.card u hu hur (fun σ => act σ (x i))
        (fun σ => eval (act σ (x i)) b) (fun σ => eval (act σ (x i)) c) _ horb (hnorm i h)
      intro σ
      have hr : ρ (act σ (x i)) = 0 := (hρ σ _).trans (hsmall i h)
      have hm : ρ (eval (act σ (x i)) c) = eval 0 (c.map ρ) := by
        rw [Polynomial.eval_map,← hr,eval₂_at_apply]
      rw [hm]
      exact hc
    have free (σ : G) (hσ : act σ (x i) = x i) : σ = 1 := by
      apply hfix
      intro j hj
      apply scaledFree ρ s.card he b c hb hc u (x i) (x j) (hsmall i h) (hsmall j hj)
        (hnz i h) (heq i h) (hdiv i h j hj) (act σ).toRingHom (hρ σ) hσ (heq j hj)
      obtain ⟨k,hk,hx⟩ := hstay σ j hj
      change act σ (x j) ^ _ * eval (act σ (x j)) b = _ * eval (act σ (x j)) c
      rw [hx]
      exact heq k hk
    apply exhaustOrbit x hi (fun σ => act σ) s i h hbound (fun σ => hstay σ i h)
    intro σ τ hστ
    have h' : act σ (x i) = act τ (x i) := hστ
    apply Eq.symm
    apply inv_mul_eq_one.mp
    apply free
    rw [map_mul]
    change act τ⁻¹ (act σ (x i)) = _
    rw [h']
    change (act τ⁻¹ * act τ) (x i) = _
    rw [← map_mul,inv_mul_cancel,map_one]
    rfl
  have hs : s.Nonempty := Finset.card_pos.mp (by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero] at he
    contradiction)
  obtain ⟨i,h⟩ := hs
  exact ⟨(each i h).1,fun j hj => (each j hj).2⟩

end Scaled

-- Separate the orbit calculation from the construction of the integral
-- closure. The maps i and j embed power series in A and A in M.
section LocalModel

private abbrev PS (K : Type u) [Field K] := PowerSeries K
private abbrev LS (K : Type u) [Field K] := LaurentSeries K
private abbrev AutL (K M : Type u) [Field K] [Field M] [Algebra (LS K) M] :=
  M ≃ₐ[LS K] M

variable {M A : Type u} [Field M] [Algebra (LS K) M] [CommRing A] [IsDomain A]

private structure Model (K M A : Type u) [Field K] [Field M] [Algebra (LS K) M]
    [CommRing A] [IsDomain A] where
  j : A →+* M
  inj : Function.Injective j
  i : PS K →+* A
  ji : ∀ t, j (i t) = algebraMap (LS K) M (algebraMap (PS K) (LS K) t)
  ρ : A →+* K
  red : ∀ t, ρ (i t) = PowerSeries.constantCoeff t
  unit : ∀ t, ρ t ≠ 0 → IsUnit t
  divide : ∀ x y : A, x ≠ 0 → ∀ e : ℕ, e ≠ 0 → x ^ e ∣ y ^ e → x ∣ y
  lift : ∀ f : (PS K)[X], f.Monic → ∀ x : M,
    eval₂ (j.comp i) x f = 0 → ∃ z, j z = x
  act : AutL K M →* (A ≃+* A)
  actj : ∀ σ z, j (act σ z) = σ (j z)
  invariant : ∀ σ z, ρ (act σ z) = ρ z
  descent : ∀ x, (∀ σ, act σ x = x) → ∃ t, i t = x

omit [IsDomain A] in
private theorem redEval {B : Type u} [CommRing B] (ρ : A →+* B) (x : A) (f : A[X]) :
    ρ (eval x f) = eval (ρ x) (f.map ρ) := by
  rw [Polynomial.eval_map,eval₂_at_apply]

private theorem modelNorm [Fintype (AutL K M)] (D : Model K M A) (x : A)
    (hx : D.ρ x = 0) : D.i PowerSeries.X ∣ ∏ σ, D.act σ x := by
  classical
  have h (τ : AutL K M) :
      D.act τ (∏ σ, D.act σ x) = ∏ σ, D.act σ x := by
    rw [map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ (fun σ => by
      change D.act τ (D.act σ x) = D.act (τ * σ) x
      rw [map_mul]
      rfl)
  obtain ⟨t,ht⟩ := D.descent _ h
  have hz : PowerSeries.constantCoeff t = 0 := by
    rw [← D.red,ht,map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : AutL K M)) ((D.invariant _ _).trans hx)
  rw [← ht]
  exact map_dvd D.i (PowerSeries.X_dvd_iff.mpr hz)

private theorem modelLarge [Fintype (AutL K M)] (D : Model K M A)
    {n : ℕ} (b c : A[X]) (hb : eval 0 (b.map D.ρ) ≠ 0) (hc : eval 0 (c.map D.ρ) ≠ 0)
    (x : Fin n → A) (hi : Function.Injective x) (s : Finset (Fin n)) (he : (s.card : K) ≠ 0)
    (hsmall : ∀ i ∈ s, D.ρ (x i) = 0)
    (heq : ∀ i ∈ s, x i ^ s.card * eval (x i) b = D.i PowerSeries.X * eval (x i) c)
    (hfix : ∀ σ, (∀ i ∈ s, D.act σ (x i) = x i) → σ = 1)
    (hstay : ∀ σ i, i ∈ s → ∃ j ∈ s, D.act σ (x i) = x j) :
    Nat.card (AutL K M) = s.card ∧ ∀ i ∈ s, ∀ j ∈ s, ∃ σ, D.act σ (x i) = x j := by
  have hu : D.i PowerSeries.X ≠ 0 := by
    intro h
    have hj := D.ji PowerSeries.X
    rw [h,map_zero] at hj
    exact PowerSeries.X_ne_zero (by
      apply (IsFractionRing.injective (PS K) (LS K))
      apply (algebraMap (LS K) M).injective
      rw [← hj,map_zero,map_zero])
  have he0 : s.card ≠ 0 := fun h => he (by rw [h,Nat.cast_zero])
  have hunit (i) (h : i ∈ s) (p : A[X]) (hp : eval 0 (p.map D.ρ) ≠ 0) :
      IsUnit (eval (x i) p) := by
    apply D.unit
    rw [redEval,hsmall i h]
    exact hp
  have hnz (i) (h : i ∈ s) : x i ≠ 0 := by
    intro hz
    have e := heq i h
    rw [hz,zero_pow he0,zero_mul] at e
    have hne := (hunit i h c hc).ne_zero
    rw [hz] at hne
    exact mul_ne_zero hu hne e.symm
  apply largeOrbit D.ρ b c hb hc _ hu (by rw [D.red,PowerSeries.constantCoeff_X]) x hi s
    he hsmall hnz heq _ D.act D.invariant hfix hstay (fun i h => modelNorm D _ (hsmall i h))
  intro i h j hj
  apply D.divide _ _ (hnz i h) _ he0
  apply (hunit j hj b hb).dvd_mul_right.mp
  rw [heq j hj]
  apply dvd_mul_of_dvd_left
  apply (hunit i h c hc).dvd_mul_right.mp
  rw [← heq i h]
  exact dvd_mul_right _ _

end LocalModel

section Labels

private theorem localSep (R : Recipe p) [IsAlgClosed K] (hp : ringChar K = p)
    (a : Option K) : (coverPoly R (parameter a)).Separable := by
  obtain ⟨ι,hι⟩ := ratEmbedding K a
  have h : (coverPoly R (RatFunc.X : RatFunc K)).map ι.toRingHom = coverPoly R (parameter a) := by
    rw [mapCover]
    exact congrArg (coverPoly R) hι
  rw [← h]
  exact (coverSep R hp).map

private theorem labelled {F M : Type u} [Field F] [Field M] [Algebra F M]
    {n : ℕ} (f : F[X]) [IsSplittingField F M f] (hf : f.Separable) (hn : f.natDegree = n)
    (r : Fin n → M) (hi : Function.Injective r) (hz : ∀ i, aeval (r i) f = 0) :
    (∀ x : M, aeval x f = 0 → ∃ i, x = r i) ∧
    (∀ σ : M ≃ₐ[F] M, ∀ i, ∃ j, σ (r i) = r j) ∧
    (∀ σ τ : M ≃ₐ[F] M, (∀ i, σ (r i) = τ (r i)) → σ = τ) := by
  classical
  have h0 := hf.ne_zero
  let T := f.rootSet M
  have hc : Fintype.card T = n :=
    (card_rootSet_eq_natDegree hf (IsSplittingField.splits M f)).trans hn
  let g : Fin n → T := fun i => ⟨r i,mem_rootSet.mpr ⟨h0,hz i⟩⟩
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨fun _ _ h => hi (congrArg Subtype.val h),by rw [Fintype.card_fin,hc]⟩
  have hall (x : M) (h : aeval x f = 0) : ∃ i, x = r i := by
    obtain ⟨i,he⟩ := hbij.2 ⟨x,mem_rootSet.mpr ⟨h0,h⟩⟩
    exact ⟨i,congrArg Subtype.val he.symm⟩
  refine ⟨hall,fun σ i => hall _ (by rw [aeval_algHom_apply,hz,map_zero]),?_⟩
  intro σ τ he
  let D : Subalgebra F M :=
    { carrier := {x | σ x = τ x}
      zero_mem' := (map_zero σ).trans (map_zero τ).symm
      one_mem' := (map_one σ).trans (map_one τ).symm
      mul_mem' := by
        intro x y hx hy
        change σ x = τ x at hx
        change σ y = τ y at hy
        change σ (x*y) = τ (x*y)
        rw [map_mul,map_mul,hx,hy]
      add_mem' := by
        intro x y hx hy
        change σ x = τ x at hx
        change σ y = τ y at hy
        change σ (x+y) = τ (x+y)
        rw [map_add,map_add,hx,hy]
      algebraMap_mem' := fun a => (σ.commutes a).trans (τ.commutes a).symm }
  have hle : Algebra.adjoin F T ≤ D := by
    apply Algebra.adjoin_le
    intro x hx
    obtain ⟨i,rfl⟩ := hall x (mem_rootSet.mp hx).2
    exact he i
  rw [show Algebra.adjoin F T = ⊤ from IsSplittingField.adjoin_rootSet M f] at hle
  exact AlgEquiv.ext fun x => hle (show x ∈ (⊤ : Subalgebra F M) from trivial)

end Labels

section Counting

variable {A : Type u} [CommRing A] [IsDomain A]

-- Count roots with a specified residue by removing one linear factor
-- at a time before reduction.
private theorem countLift {n : ℕ} (ρ : A →+* K) (x : Fin n → A)
    (hi : Function.Injective x) (a : K) [DecidableEq K]
    (s : Finset (Fin n)) (f : A[X]) (hn : f.map ρ ≠ 0) (hd : (f.map ρ).natDegree ≤ s.card)
    (hz : ∀ i ∈ s, eval (x i) f = 0) :
    (s.filter fun i => ρ (x i) = a).card = (f.map ρ).rootMultiplicity a := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    simp only [Finset.card_empty] at hd
    rw [Finset.filter_empty,Finset.card_empty,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd),
      rootMultiplicity_C]
  | @insert i s hni ih =>
    obtain ⟨g,hg⟩ := (dvd_iff_isRoot.mpr (hz i (by simp)) : X - C (x i) ∣ f)
    rw [hg,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C] at hn hd ⊢
    have hgn : g.map ρ ≠ 0 := right_ne_zero_of_mul hn
    rw [natDegree_mul (X_sub_C_ne_zero _) hgn,natDegree_X_sub_C,
      Finset.card_insert_of_notMem hni] at hd
    have hgz (j) (hj : j ∈ s) : eval (x j) g = 0 := by
      have h := hz j (Finset.mem_insert_of_mem hj)
      rw [hg,eval_mul,eval_sub,eval_X,eval_C] at h
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hi.ne (by
        rintro rfl
        contradiction)))
    have he := ih g hgn (by omega) hgz
    rw [rootMultiplicity_mul hn,rootMultiplicity_X_sub_C,Finset.filter_insert]
    by_cases h : ρ (x i) = a
    · simp [h,hni,he,add_comm]
    · simp [h,Ne.symm h,he]

private theorem smallCount (R : Recipe p) (a : K) (ha : branch R a = 0) :
    (coverPoly R a).rootMultiplicity 0 = R.n - 2 := by
  let q := if ringChar K = 2 then (X ^ 2 + X + 1 : K[X]) else X ^ 2 - 1
  have eq : coverPoly R a = X ^ (R.n - 2) * q := by
    rw [coverPoly,ha,map_zero,sub_zero]
  have hn := coverNZ R a
  rw [eq] at hn ⊢
  have hq : ¬ IsRoot q 0 := by unfold q; split <;> simp [IsRoot]
  rw [rootMultiplicity_mul hn,rootMultiplicity_eq_zero hq,add_zero]
  simpa using rootMultiplicity_X_sub_C_pow (0 : K) (R.n - 2)

private theorem simpleUnit (R : Recipe p) (a : K) (ha : branch R a = 0)
    (x : K) (hx : x ≠ 0) (hd : (X - C x)^2 ∣ coverPoly R a) : False := by
  have hn := R.lower
  obtain ⟨hv,he⟩ := common_of_sq hd
  rw [coverDeriv,eval_mul,eval_pow,eval_X] at he
  rw [coverPoly,ha,map_zero,sub_zero,eval_mul,eval_pow,eval_X] at hv
  have he' : (R.n : K) * x ^ 2 = ((R.n - 2 : ℕ) : K) := by
    simpa [sub_eq_zero] using (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hx)
  rw [Nat.cast_sub (by omega),Nat.cast_ofNat] at he'
  have hq := (mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ hx)
  by_cases hc : ringChar K = 2
  · have h2 := charTwo.mp hc
    have hcast : (R.n : K) = 1 := by
      obtain ⟨m,hm⟩ := R.odd
      rw [hm,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,h2,zero_mul,zero_add,Nat.cast_one]
    simp only [if_pos hc,eval_add,eval_pow,eval_X,eval_one] at hq
    rw [hcast,one_mul] at he'
    apply hx
    linear_combination hq - he'
  · simp only [if_neg hc,eval_sub,eval_pow,eval_X,eval_one,sub_eq_zero] at hq
    rw [hq,mul_one] at he'
    exact hc (charTwo.mpr (by linear_combination he'))

end Counting

section FinitePoly

private noncomputable def qPoly (K A : Type u) [Field K] [CommRing A] : A[X] :=
  if ringChar K = 2 then X ^ 2 + X + 1 else X ^ 2 - 1

private noncomputable def seriesH (R : Recipe p) (a : K) : PS K :=
  (PowerSeries.C a + PowerSeries.X) ^ degreeD R + (PowerSeries.C a + PowerSeries.X) + 1

private noncomputable def seriesF (R : Recipe p) (a : K) : (PS K)[X] :=
  X ^ (R.n - 2) * qPoly K (PS K) - C (seriesH R a)

private theorem seriesMono (R : Recipe p) (a : K) : (seriesF R a).Monic := by
  have hn := R.lower
  have hm : (qPoly K (PS K)).Monic := by
    unfold qPoly
    split
    · apply Monic.add_of_left
      · apply Monic.add_of_left (monic_X_pow _)
        apply degree_lt_degree
        simp
      · apply degree_lt_degree
        rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
    · apply Monic.sub_of_left (monic_X_pow _)
      apply degree_lt_degree
      simp
  apply Monic.sub_of_left ((monic_X_pow _).mul hm)
  apply degree_lt_degree
  rw [natDegree_C,natDegree_mul (pow_ne_zero _ X_ne_zero) hm.ne_zero,natDegree_X_pow]
  omega

private theorem seriesReduce (R : Recipe p) (a : K) :
    (seriesF R a).map PowerSeries.constantCoeff = coverPoly R a := by
  by_cases hc : ringChar K = 2 <;> simp [seriesF,qPoly,hc,seriesH,coverPoly,branch]

private theorem seriesExtend (R : Recipe p) (a : K) :
    (seriesF R a).map (algebraMap (PS K) (LS K)) = coverPoly R (parameter (some a)) := by
  have hc := charTest (algebraMap K (LS K))
  have hC : algebraMap (PS K) (LS K) (PowerSeries.C a) = algebraMap K (LS K) a := by
    rw [LaurentSeries.algebraMap_apply]
    exact PowerSeries.coe_C a
  have hX : algebraMap (PS K) (LS K) PowerSeries.X =
      HahnSeries.single (1 : ℤ) (1 : K) := by
    exact PowerSeries.coe_X
  by_cases h : ringChar (LS K) = 2 <;>
    simp [seriesF,qPoly,hc,h,seriesH,coverPoly,branch,hC,hX,parameter]

private theorem coeffPower (x : PS K) (n : ℕ) :
    PowerSeries.coeff 1 (x ^ n) = (n : K) * (PowerSeries.constantCoeff x) ^ (n - 1) *
      PowerSeries.coeff 1 x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,PowerSeries.coeff_one_mul,ih]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,map_pow,pow_succ,map_mul]
      ring

private theorem seriesLin (R : Recipe p) (a : K) :
    PowerSeries.coeff 1 (seriesH R a) = (degreeD R : K) * a ^ (degreeD R - 1) + 1 := by
  simp [seriesH,coeffPower]

private theorem seriesFactor (R : Recipe p) (a : K) (ha : branch R a = 0)
    (hd : (degreeD R : K) * a ^ (degreeD R - 1) + 1 ≠ 0) :
    ∃ c : PS K, seriesH R a = PowerSeries.X * c ∧ PowerSeries.constantCoeff c ≠ 0 := by
  have hz : PowerSeries.constantCoeff (seriesH R a) = 0 := by
    simpa [seriesH,branch] using ha
  obtain ⟨c,hc⟩ := PowerSeries.X_dvd_iff.mpr hz
  refine ⟨c,hc,?_⟩
  have he := seriesLin R a
  rw [hc,PowerSeries.coeff_one_mul] at he
  simp at he
  exact he.symm ▸ hd

private theorem coeffEval (f : (PS K)[X]) (x : PS K) :
    PowerSeries.coeff 1 (eval x f) =
      eval (PowerSeries.constantCoeff x) (derivative (f.map PowerSeries.constantCoeff)) *
        PowerSeries.coeff 1 x +
      PowerSeries.coeff 1 (eval (PowerSeries.C (PowerSeries.constantCoeff x)) f) := by
  induction f using Polynomial.induction_on' with
  | add f g ih jh => simp only [eval_add,map_add,Polynomial.map_add,ih,jh]; ring
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [eval_mul,eval_C,eval_pow,eval_X,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,
      derivative_mul,derivative_C,derivative_X_pow,zero_mul,zero_add,PowerSeries.coeff_one_mul,
      coeffPower,map_pow]
    simp
    ring

-- At a critical point the linear coefficient of the left hand side
-- vanishes. A simple preimage gives a nonzero coefficient on the right.
private theorem criticalNoLift (R : Recipe p) (a x : K)
    (hd : (degreeD R : K) * a ^ (degreeD R - 1) + 1 ≠ 0)
    (hc : eval x (derivative (coverPoly R a)) = 0)
    (z : PS K) (hz : PowerSeries.constantCoeff z = x) (he : eval z (seriesF R a) = 0) : False := by
  have h := coeffEval (seriesF R a) z
  rw [he,map_zero,seriesReduce,hz,hc,zero_mul,zero_add] at h
  have hm : eval (PowerSeries.C x) (seriesF R a) =
      PowerSeries.C (x ^ (R.n - 2) * eval x (qPoly K K)) - seriesH R a := by
    by_cases h : ringChar K = 2 <;> simp [seriesF,qPoly,h]
  rw [hm,map_sub,seriesLin] at h
  apply hd
  have hz' : PowerSeries.coeff 1 (PowerSeries.C (x ^ (R.n - 2) * eval x (qPoly K K))) = 0 := by
    simp only [PowerSeries.coeff_C,one_ne_zero,if_false]
  rw [hz'] at h
  linear_combination h

end FinitePoly

section FiniteRows

variable {M A : Type u} [Field M] [Algebra (LS K) M] [CommRing A] [IsDomain A]

private theorem finiteRoots (D : Model K M A) (R : Recipe p) (a : K)
    (r : Fin R.n → M) (hz : ∀ i, aeval (r i) (coverPoly R (parameter (some a))) = 0) :
    ∃ x : Fin R.n → A, (∀ i, D.j (x i) = r i) ∧
      (∀ i, eval (x i) ((seriesF R a).map D.i) = 0) := by
  have hv (i : Fin R.n) : eval₂ (D.j.comp D.i) (r i) (seriesF R a) = 0 := by
    have eq : D.j.comp D.i = (algebraMap (LS K) M).comp (algebraMap (PS K) (LS K)) :=
      RingHom.ext D.ji
    have h := hz i
    rw [← seriesExtend,aeval_def,eval₂_map] at h
    rw [eq]
    exact h
  choose x hx using fun i => D.lift _ (seriesMono R a) _ (hv i)
  refine ⟨x,hx,?_⟩
  intro i
  apply D.inj
  rw [redEval,map_map,hx,Polynomial.eval_map,map_zero]
  exact hv i

private theorem finiteMaps (D : Model K M A) {n : ℕ} (r : Fin n → M)
    (hi : Function.Injective r) (x : Fin n → A) (hx : ∀ i, D.j (x i) = r i)
    (hm : ∀ σ : AutL K M, ∀ i, ∃ j, σ (r i) = r j)
    (hf : ∀ σ τ : AutL K M, (∀ i, σ (r i) = τ (r i)) → σ = τ) :
    Function.Injective x ∧ (∀ σ i, ∃ j, D.act σ (x i) = x j) ∧
    (∀ σ τ, (∀ i, D.act σ (x i) = D.act τ (x i)) → σ = τ) := by
  refine ⟨fun i j h => hi (by rw [← hx,← hx,h]),?_,?_⟩
  · intro σ i
    obtain ⟨j,h⟩ := hm σ i
    exact ⟨j,D.inj (by rw [D.actj,hx,hx,h])⟩
  · intro σ τ h
    apply hf
    intro i
    rw [← hx,← D.actj,← D.actj,h]

private theorem finiteRed (D : Model K M A) (R : Recipe p) (a : K) :
    ((seriesF R a).map D.i).map D.ρ = coverPoly R a := by
  rw [map_map,show D.ρ.comp D.i = PowerSeries.constantCoeff from RingHom.ext D.red,seriesReduce]

-- Only the exceptional pair can move. At a critical fibre a trivial
-- group would force a lift of the critical root to the power series ring.
private theorem finiteOther [Finite (AutL K M)] (D : Model K M A)
    (R : Recipe p) (hp : ringChar K = p) (a : K) (ha : branch R a ≠ 0)
    (r : Fin R.n → M) (hi : Function.Injective r)
    (hz : ∀ i, aeval (r i) (coverPoly R (parameter (some a))) = 0)
    (hm : ∀ σ : AutL K M, ∀ i, ∃ j, σ (r i) = r j)
    (hf : ∀ σ τ : AutL K M, (∀ i, σ (r i) = τ (r i)) → σ = τ) :
    Nat.card (AutL K M) ≤ 2 ∧
    (∀ t : K, (degreeD R : K) * a ^ (degreeD R - 1) + 1 ≠ 0 →
      eval t (coverPoly R a) = 0 → eval t (derivative (coverPoly R a)) = 0 →
      ∃ i j, i ≠ j ∧ (∃ σ : AutL K M, σ (r i) = r j) ∧
        ∀ k, k ≠ i → k ≠ j → ∀ σ : AutL K M, σ (r k) = r k) := by
  classical
  obtain ⟨x,hx,he⟩ := finiteRoots D R a r hz
  obtain ⟨hxi,hxm,hxf⟩ := finiteMaps D r hi x hx hm hf
  let f := (seriesF R a).map D.i
  have hr : f.map D.ρ = coverPoly R a := finiteRed D R a
  have hh := actionBound R hp a ha D.ρ f hr x hxi he (fun σ => D.act σ)
    (fun σ => (D.act σ).injective) hxf hxm (fun σ i => D.invariant σ _)
  refine ⟨hh.1,?_⟩
  intro t hd ht hdt
  have hc := countLift D.ρ x hxi t Finset.univ f (by rw [hr]; exact coverNZ R _)
    (by rw [hr,degCover,Finset.card_univ,Fintype.card_fin]) (fun i _ => he i)
  rw [hr] at hc
  obtain ⟨l,hl⟩ := Finset.card_pos.mp (hc.symm ▸
    (rootMultiplicity_pos (coverNZ R a)).mpr ht :
      0 < (Finset.univ.filter fun i => D.ρ (x i) = t).card)
  have hl' := (Finset.mem_filter.mp hl).2
  have hbig : 1 < Nat.card (AutL K M) := by
    by_contra! h
    have hfix (σ : AutL K M) : D.act σ (x l) = x l := by
      have h1 : σ = 1 := by
        let := Fintype.ofFinite (AutL K M)
        by_contra hne
        have hle := Finset.card_le_card (Finset.subset_univ ({σ,1} : Finset (AutL K M)))
        rw [Nat.card_eq_fintype_card] at h
        simp [hne] at hle
        omega
      rw [h1,map_one]
      rfl
    obtain ⟨y,hy⟩ := D.descent _ hfix
    have hred : PowerSeries.constantCoeff y = t := by rw [← D.red,hy,hl']
    apply criticalNoLift R a t hd hdt y hred
    apply (IsFractionRing.injective (PS K) (LS K))
    apply (algebraMap (LS K) M).injective
    rw [← D.ji,← D.ji,redEval,hy,he l,map_zero,map_zero,map_zero]
  obtain ⟨i,j,hij,⟨σ,hσ⟩,hfix⟩ := hh.2 hbig
  refine ⟨i,j,hij,⟨σ,?_⟩,?_⟩
  · rw [← hx,← hx,← D.actj,hσ]
  · intro k hki hkj τ
    rw [← hx,← D.actj,hfix k hki hkj τ]

-- The two unit roots are fixed. The other roots form one free orbit.
private theorem finiteZero [Fintype (AutL K M)] (D : Model K M A)
    (R : Recipe p) (hp : ringChar K = p) (a : K) (ha : branch R a = 0)
    (r : Fin R.n → M) (hi : Function.Injective r)
    (hz : ∀ i, aeval (r i) (coverPoly R (parameter (some a))) = 0)
    (hm : ∀ σ : AutL K M, ∀ i, ∃ j, σ (r i) = r j)
    (hf : ∀ σ τ : AutL K M, (∀ i, σ (r i) = τ (r i)) → σ = τ) :
    Nat.card (AutL K M) = R.n - 2 ∧
    ∃ b c, b ≠ c ∧ (∀ σ : AutL K M, σ (r b) = r b) ∧
      (∀ σ : AutL K M, σ (r c) = r c) ∧
      ∀ i j, i ≠ b → i ≠ c → j ≠ b → j ≠ c → ∃ σ : AutL K M, σ (r i) = r j := by
  classical
  obtain ⟨x,hx,he⟩ := finiteRoots D R a r hz
  obtain ⟨hxi,hxm,hxf⟩ := finiteMaps D r hi x hx hm hf
  let f := (seriesF R a).map D.i
  have hr : f.map D.ρ = coverPoly R a := finiteRed D R a
  let s := Finset.univ.filter fun i => D.ρ (x i) = 0
  have hs : s.card = R.n - 2 := by
    have hc := countLift D.ρ x hxi 0 Finset.univ f (by rw [hr]; exact coverNZ R _)
      (by rw [hr,degCover,Finset.card_univ,Fintype.card_fin]) (fun i _ => he i)
    rw [hr,smallCount R a ha] at hc
    exact hc
  have mem (i) : i ∈ s ↔ D.ρ (x i) = 0 := by simp [s]
  have hfix (i) (hh : i ∉ s) (σ) : D.act σ (x i) = x i := by
    obtain ⟨j,hj⟩ := hxm σ i
    by_contra hne
    have hρ : D.ρ (x i) = D.ρ (x j) := by rw [← hj,D.invariant]
    have hd := reducePair D.ρ f _ _ (he i) (he j) (fun h => hne (hj.trans h.symm)) hρ
    rw [hr] at hd
    exact simpleUnit R a ha _ (mt (mem i).mpr hh) hd
  obtain ⟨c,hc,hc0⟩ := seriesFactor R a ha (simpleH R hp a ha)
  let b := (qPoly K (PS K)).map D.i
  have hb : eval 0 (b.map D.ρ) ≠ 0 := by
    by_cases h : ringChar K = 2 <;> simp [b,qPoly,h]
  have hu : eval 0 ((C (D.i c)).map D.ρ) ≠ 0 := by rw [map_C,eval_C,D.red]; exact hc0
  have hcard : (s.card : K) ≠ 0 := by rw [hs]; exact (unitCounts R hp).2.1
  have eq (i) (_ : i ∈ s) : x i ^ s.card * eval (x i) b =
      D.i PowerSeries.X * eval (x i) (C (D.i c)) := by
    rw [hs,eval_C]
    simpa only [seriesF,hc,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
      map_X,map_C,map_mul,eval_sub,eval_mul,eval_pow,eval_X,eval_C,sub_eq_zero] using he i
  have hf' (σ) (hσ : ∀ i ∈ s, D.act σ (x i) = x i) : σ = 1 := by
    apply hxf
    intro i
    rw [map_one]
    by_cases h : i ∈ s
    · exact hσ i h
    · exact hfix i h σ
  have hstay (σ i) (h : i ∈ s) : ∃ j ∈ s, D.act σ (x i) = x j := by
    obtain ⟨j,hj⟩ := hxm σ i
    exact ⟨j,(mem j).mpr (by rw [← hj,D.invariant]; exact (mem i).mp h),hj⟩
  obtain ⟨hsize,ho⟩ := modelLarge D b _ hb hu x hxi s hcard (fun i => (mem i).mp)
    eq hf' hstay
  have ht : (Finset.univ \ s).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hs]
    have := R.lower
    omega
  obtain ⟨u,v,huv,heq⟩ := Finset.card_eq_two.mp ht
  have hs' (i) : i ∉ s ↔ i = u ∨ i = v := by
    have hmem := Finset.ext_iff.mp heq i
    simpa using hmem
  have fix (k) (hk : k = u ∨ k = v) (σ : AutL K M) : σ (r k) = r k := by
    rw [← hx,← D.actj,hfix k ((hs' k).mpr hk) σ]
  refine ⟨hsize.trans hs,u,v,huv,fix u (.inl rfl),fix v (.inr rfl),?_⟩
  intro i j iu iv ju jv
  obtain ⟨σ,hσ⟩ := ho i (by by_contra h; exact ((hs' i).mp h).elim iu iv)
    j (by by_contra h; exact ((hs' j).mp h).elim ju jv)
  exact ⟨σ,by rw [← hx,← hx,← D.actj,hσ]⟩

end FiniteRows

-- Write D = kn + 1. For a root r at infinity the reciprocal of u^k r
-- satisfies a monic integral equation of the form used in modelLarge.
section InfinityRow

private noncomputable def scaleN (R : Recipe p) := 2 * max 1 p * R.H.index ^ 2

private theorem eqScale (R : Recipe p) : degreeD R = scaleN R * R.n + 1 := by
  unfold scaleN degreeD
  ring

private noncomputable def infH (R : Recipe p) (K : Type u) [Field K] : PS K :=
  1 + PowerSeries.X ^ (degreeD R - 1) + PowerSeries.X ^ degreeD R

private theorem infInverse (R : Recipe p) (K : Type u) [Field K] :
    ∃ b : PS K, infH R K * b = 1 ∧ PowerSeries.constantCoeff b = 1 := by
  have hd := dlarge R
  have hc : PowerSeries.constantCoeff (infH R K) = 1 := by
    simp [infH,zero_pow (show degreeD R - 1 ≠ 0 by omega),zero_pow (show degreeD R ≠ 0 by omega)]
  have hu : IsUnit (infH R K) := PowerSeries.isUnit_iff_constantCoeff.mpr
    (by rw [hc]; exact isUnit_one)
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hu
  refine ⟨b,hb,?_⟩
  simpa only [map_mul,hc,one_mul,map_one] using congrArg PowerSeries.constantCoeff hb

private noncomputable def infC (R : Recipe p) (b : PS K) : (PS K)[X] :=
  let w : PS K := PowerSeries.X ^ scaleN R
  C b * (if ringChar K = 2 then 1 + C w * X + C (w ^ 2) * X ^ 2 else 1 - C (w ^ 2) * X ^ 2)

private theorem infMono (R : Recipe p) (b : PS K) :
    (X ^ R.n - C PowerSeries.X * infC R b).Monic := by
  apply Monic.sub_of_left (monic_X_pow _)
  apply degree_lt_degree
  have hl : (C (PowerSeries.X : PS K) * infC R b).natDegree ≤ 2 := by
    unfold infC
    dsimp only
    split <;> compute_degree!
  exact lt_of_le_of_lt hl (by rw [natDegree_X_pow]; have := R.lower; omega)

variable {M A : Type u} [Field M] [Algebra (LS K) M] [CommRing A] [IsDomain A]

omit [Algebra (LS K) M] in
private theorem infEq (R : Recipe p) (b : PS K) (hb : infH R K * b = 1)
    (g : PS K →+* M) (u : M) (hu : u ≠ 0) (hX : g PowerSeries.X = u)
    (r : M) (hr : r ^ (R.n - 2) * (if ringChar K = 2 then r ^ 2 + r + 1 else r ^ 2 - 1)
      = branch R u⁻¹) :
    r ≠ 0 ∧ (u ^ scaleN R * r)⁻¹ ^ R.n =
      u * eval₂ g (u ^ scaleN R * r)⁻¹ (infC R b) := by
  have hn := R.lower
  have hd := dlarge R
  have hh : u ^ degreeD R * branch R u⁻¹ = g (infH R K) := by
    rw [branch,mul_add,mul_add,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hu),mul_one]
    simp only [infH,map_add,map_one,map_pow,hX]
    have he : u ^ degreeD R * u⁻¹ = u ^ (degreeD R - 1) := by
      calc
        _ = u ^ (degreeD R - 1) * u * u⁻¹ := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
        _ = _ := mul_inv_cancel_right₀ hu _
    rw [he]
  have hh' : u ^ degreeD R * branch R u⁻¹ * g b = 1 := by
    rw [hh,← map_mul,hb,map_one]
  have hr0 : r ≠ 0 := by
    intro e
    rw [← hr,e,zero_pow (show R.n - 2 ≠ 0 by omega),zero_mul,mul_zero,zero_mul] at hh'
    exact zero_ne_one hh'
  refine ⟨hr0,?_⟩
  let w := u ^ scaleN R
  have hw : w ≠ 0 := pow_ne_zero _ hu
  have hx : w * (w * r)⁻¹ = r⁻¹ := by field_simp
  have hx2 : w ^ 2 * ((w * r)⁻¹) ^ 2 = r⁻¹ ^ 2 := by rw [← mul_pow,hx]
  have hr' : r ^ R.n * (if ringChar K = 2 then 1 + r⁻¹ + r⁻¹ ^ 2 else 1 - r⁻¹ ^ 2)
      = branch R u⁻¹ := by
    rw [← hr,show r ^ R.n = r ^ (R.n - 2) * r ^ 2 by rw [← pow_add,Nat.sub_add_cancel (by omega)],
      mul_assoc]
    congr 1
    split <;> field_simp
  have he : eval₂ g (w * r)⁻¹ (infC R b) =
      g b * (if ringChar K = 2 then 1 + r⁻¹ + r⁻¹ ^ 2 else 1 - r⁻¹ ^ 2) := by
    by_cases h : ringChar K = 2 <;>
      simp only [infC,h,if_true,if_false,eval₂_mul,eval₂_C,eval₂_add,eval₂_sub,eval₂_one,
        eval₂_X,eval₂_pow,map_pow,hX] <;> simp only [← show w = u ^ scaleN R from rfl,hx2,hx]
  change (w * r)⁻¹ ^ R.n = u * eval₂ g (w * r)⁻¹ _
  rw [he,inv_pow]
  apply mul_left_cancel₀ (pow_ne_zero R.n (mul_ne_zero hw hr0))
  rw [mul_inv_cancel₀ (pow_ne_zero R.n (mul_ne_zero hw hr0)),mul_pow]
  rw [eqScale,pow_succ,pow_mul,← hr'] at hh'
  unfold w
  linear_combination -hh'

private theorem infinity [Fintype (AutL K M)] (D : Model K M A)
    (R : Recipe p) (hp : ringChar K = p) (r : Fin R.n → M) (hi : Function.Injective r)
    (hz : ∀ i, aeval (r i) (coverPoly R (parameter (none : Option K))) = 0)
    (hm : ∀ σ : AutL K M, ∀ i, ∃ j, σ (r i) = r j)
    (hf : ∀ σ τ : AutL K M, (∀ i, σ (r i) = τ (r i)) → σ = τ) :
    Nat.card (AutL K M) = R.n ∧ ∀ i j, ∃ σ : AutL K M, σ (r i) = r j := by
  obtain ⟨b,hb,hc⟩ := infInverse R K
  let g := D.j.comp D.i
  let u := algebraMap (LS K) M (HahnSeries.single (1 : ℤ) (1 : K))
  have hX : g PowerSeries.X = u := by
    change D.j (D.i PowerSeries.X) = _
    rw [D.ji]
    exact congrArg (algebraMap (LS K) M) PowerSeries.coe_X
  have hu : u ≠ 0 := by simp [u]
  let w := u ^ scaleN R
  have hw : w ≠ 0 := pow_ne_zero _ hu
  have he (i) : (w * r i)⁻¹ ^ R.n = u * eval₂ g (w * r i)⁻¹ (infC R b) := by
    refine (infEq R b hb g u hu hX (r i) ?_).2
    have hchar := charTest (algebraMap K (LS K))
    have hpar : algebraMap (LS K) M (parameter (none : Option K)) = u⁻¹ :=
      map_inv₀ (algebraMap (LS K) M) _
    have hh : algebraMap (LS K) M (branch R (parameter (none : Option K))) = branch R u⁻¹ := by
      rw [mapBranch,hpar]
    by_cases h : ringChar (LS K) = 2 <;>
      simpa [coverPoly,hchar,h,hh,sub_eq_zero] using hz i
  let f := (X ^ R.n - C PowerSeries.X * infC R b)
  have hv (i) : eval₂ g (w * r i)⁻¹ f = 0 := by
    unfold f
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_mul,eval₂_C,hX,he,sub_self]
  choose x hx using fun i => D.lift f (infMono R b) _ (hv i)
  have hxi : Function.Injective x := by
    intro i j h
    apply hi
    apply mul_left_cancel₀ hw
    exact inv_injective (by rw [← hx,← hx,h])
  have ha (σ : AutL K M) (i j) : D.act σ (x i) = x j ↔ σ (r i) = r j := by
    have hw' : σ w = w := by unfold w u; rw [map_pow,σ.commutes]
    rw [← D.inj.eq_iff,D.actj,hx,hx,map_inv₀,map_mul,hw',inv_inj,mul_right_inj' hw]
  have heq (i) : x i ^ R.n = D.i PowerSeries.X * eval (x i) ((infC R b).map D.i) := by
    apply D.inj
    rw [map_pow,hx,map_mul,redEval,hx,map_map,Polynomial.eval_map]
    exact (he i).trans (by rw [← hX]; rfl)
  have hs : (Finset.univ : Finset (Fin R.n)).card = R.n := by simp
  have hsmall (i) : D.ρ (x i) = 0 := by
    have h := congrArg D.ρ (heq i)
    rw [map_pow,map_mul,D.red,PowerSeries.constantCoeff_X,zero_mul] at h
    exact eq_zero_of_pow_eq_zero h
  have hr : eval 0 (((infC R b).map D.i).map D.ρ) ≠ 0 := by
    rw [map_map,show D.ρ.comp D.i = PowerSeries.constantCoeff from RingHom.ext D.red]
    by_cases h : ringChar K = 2 <;> simp [infC,h,hc]
  have hfix (σ) (hσ : ∀ i ∈ (Finset.univ : Finset (Fin R.n)), D.act σ (x i) = x i) : σ = 1 :=
    hf σ 1 (fun i => (ha _ _ _).mp (hσ i (Finset.mem_univ _)))
  have hstay (σ i) (_ : i ∈ (Finset.univ : Finset (Fin R.n))) :
      ∃ j ∈ (Finset.univ : Finset (Fin R.n)), D.act σ (x i) = x j := by
    obtain ⟨j,hj⟩ := hm σ i
    exact ⟨j,Finset.mem_univ _,(ha _ _ _).mpr hj⟩
  obtain ⟨hc',ho⟩ := modelLarge D 1 _ (by simp) hr x hxi Finset.univ
    (by rw [hs]; exact (unitCounts R hp).1) (fun i _ => hsmall i)
    (fun i _ => by rw [hs,eval_one,mul_one,heq]) hfix hstay
  refine ⟨hc'.trans hs,?_⟩
  intro i j
  obtain ⟨σ,hσ⟩ := ho i (Finset.mem_univ _) j (Finset.mem_univ _)
  exact ⟨σ,(ha _ _ _).mp hσ⟩

end InfinityRow

-- Each residue is a constant since the residue extension is algebraic.
-- Invariance follows by testing whether differences are nonunits.
section Construct

private theorem getRed (K A : Type u) [Field K] [IsAlgClosed K] [CommRing A] [IsLocalRing A]
    [Algebra (PS K) A] [Algebra.IsIntegral (PS K) A]
    [IsLocalHom (algebraMap (PS K) A)] :
    ∃ ρ : A →+* K, (∀ t : PS K, ρ (algebraMap (PS K) A t) = PowerSeries.constantCoeff t) ∧
      ∀ y, ρ y ≠ 0 ↔ IsUnit y := by
  let i := algebraMap (PS K) A
  let L := IsLocalRing.ResidueField A
  let q := IsLocalRing.residue A
  let f : K →+* L := (q.comp i).comp PowerSeries.C
  have hc (t : PS K) : q (i t) = f (PowerSeries.constantCoeff t) := by
    change q (i t) = q (i (PowerSeries.C _))
    apply sub_eq_zero.mp
    rw [← map_sub,← map_sub,IsLocalRing.residue_eq_zero_iff]
    show ¬ IsUnit (i _)
    intro hu
    have hh := PowerSeries.isUnit_iff_constantCoeff.mp (isUnit_of_map_unit i _ hu)
    simp at hh
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨y,rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨g,hg,hy⟩ := Algebra.IsIntegral.isIntegral (R := PS K) y
    let h := g.map PowerSeries.constantCoeff
    have hz : (h.map f).IsRoot (q y) := by
      have eq : f.comp PowerSeries.constantCoeff = q.comp i := RingHom.ext fun t => (hc t).symm
      unfold IsRoot h
      rw [map_map,eq,Polynomial.eval_map,← eval₂_map,eval₂_at_apply,Polynomial.eval_map]
      exact (congrArg q hy).trans (map_zero q)
    exact (IsAlgClosed.splits h).mem_range_of_isRoot (hg.map _).ne_zero hz
  let e : K ≃+* L := RingEquiv.ofBijective f ⟨f.injective,hs⟩
  refine ⟨e.symm.toRingHom.comp q,?_,?_⟩
  · intro t
    change e.symm (q (i t)) = _
    rw [hc]
    exact e.symm_apply_apply _
  · intro y
    change e.symm (q y) ≠ 0 ↔ IsUnit y
    rw [map_ne_zero_iff _ e.symm.injective,ne_eq,IsLocalRing.residue_eq_zero_iff]
    exact not_not

private theorem redInvariant {K A : Type u} [Field K] [CommRing A]
    (i : PS K →+* A) (ρ : A →+* K) (hρ : ∀ t, ρ (i t) = PowerSeries.constantCoeff t)
    (hu : ∀ y, ρ y ≠ 0 ↔ IsUnit y) (σ : A ≃+* A) (hσ : ∀ t, σ (i t) = i t)
    (x : A) : ρ (σ x) = ρ x := by
  let t := PowerSeries.C (ρ x)
  have ht : ρ (i t) = ρ x := by rw [hρ,PowerSeries.constantCoeff_C]
  by_contra h
  have h1 : IsUnit (σ (x - i t)) := (hu _).mp (by rw [map_sub,hσ,map_sub,ht]; exact sub_ne_zero.mpr h)
  have h2 := (hu (x - i t)).mpr (by simpa using h1.map σ.symm)
  rw [map_sub,ht,sub_self] at h2
  contradiction

end Construct

-- Lift idempotents across the parameter ideal by Hensel applied to
-- X^2 - X. The derivative at an idempotent squares to one.
section LiftIdempotent

variable {A : Type u} [CommRing A] [IsDomain A]

private theorem liftIdem (J : Ideal A) [HenselianRing A J] (z : A ⧸ J)
    (h : z * (1 - z) = 0) : z = 0 ∨ z = 1 := by
  let π := Ideal.Quotient.mk J
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective z
  let f : A[X] := X ^ 2 - X
  have hm : f.Monic := Monic.sub_of_left (monic_X_pow _) (by simp)
  have hv : eval x f ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [f,eval_sub,eval_pow,eval_X,map_sub,map_pow,hx]
    linear_combination -h
  have hu : IsUnit (π (eval x (derivative f))) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨2 * z - 1,?_⟩
    change Ideal.Quotient.mk J (eval x (derivative f)) * _ = _
    simp only [f,derivative_X_pow,derivative_X,eval_sub,eval_mul,
      eval_pow,eval_X,eval_one,map_sub,map_mul,map_pow,map_one,map_natCast,hx]
    norm_num
    rw [map_ofNat]
    linear_combination -4 * h
  obtain ⟨y,hy,hyx⟩ := HenselianRing.is_henselian f hm x hv hu
  have hπ : Ideal.Quotient.mk J y = z := (Ideal.Quotient.eq.mpr hyx).trans hx
  have hzero : y * (y - 1) = 0 := by
    have he : y ^ 2 - y = 0 := by simpa [f,IsRoot] using hy
    linear_combination he
  rcases mul_eq_zero.mp hzero with e|e
  · left
    rw [← hπ,e,map_zero]
  · right
    rw [← hπ,sub_eq_zero.mp e,map_one]

-- Separate the zero factor of an annihilating polynomial by Bezout.
-- The resulting idempotent detects a unit or a nilpotent element.
private theorem algDichotomy {B : Type u} [CommRing B]
    (φ : K →+* B) (z : B) (f : K[X]) (hf : f ≠ 0) (hz : eval₂ φ z f = 0)
    (hid : ∀ w : B, w * (1-w) = 0 → w = 0 ∨ w = 1) :
    IsUnit z ∨ IsUnit (1-z) := by
  obtain ⟨q,hq,hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf 0
  simp only [map_zero,sub_zero] at hq hnd
  let e := f.rootMultiplicity 0
  have hc : IsCoprime (X : K[X]) q := by
    have hn : eval 0 q ≠ 0 := by
      intro he
      apply hnd
      simpa using (dvd_iff_isRoot.mpr he : X - C 0 ∣ q)
    have hh : (X - C 0) ∣ q - C (eval 0 q) := dvd_iff_isRoot.mpr (by simp [IsRoot])
    rw [map_zero,sub_zero] at hh
    obtain ⟨g,hg⟩ := hh
    have hinv : C ((eval 0 q)⁻¹) * C (eval 0 q) = 1 := by
      rw [← map_mul,inv_mul_cancel₀ hn,map_one]
    refine ⟨-C ((eval 0 q)⁻¹) * g,C ((eval 0 q)⁻¹),?_⟩
    linear_combination C ((eval 0 q)⁻¹) * hg + hinv
  obtain ⟨a,b,hab⟩ := hc.pow_left (m := e+1)
  let ψ := eval₂RingHom φ z
  have ha : ψ a * z ^ (e+1) + ψ b * ψ q = 1 := by
    have hh := congrArg ψ hab
    rw [map_add,map_mul,map_mul,map_pow,map_one] at hh
    simpa only [show ψ X = z by simp [ψ]] using hh
  have hqz : z ^ e * ψ q = 0 := by
    rw [hq,eval₂_mul,eval₂_pow,eval₂_X] at hz
    exact hz
  let w := ψ a * z ^ (e+1)
  have he : w * (1-w) = 0 := by
    unfold w
    rw [show 1 - ψ a * z ^ (e+1) = ψ b * ψ q by linear_combination -ha,pow_succ]
    linear_combination ψ a * z * ψ b * hqz
  rcases hid w he with h|h
  · right
    have hn : IsNilpotent z := by
      refine ⟨e,?_⟩
      change ψ a * z ^ (e+1) = 0 at h
      rw [h,zero_add] at ha
      linear_combination ψ b * hqz - z ^ e * ha
    exact hn.isUnit_one_sub
  · left
    apply isUnit_iff_exists_inv.mpr
    refine ⟨ψ a * z ^ e,?_⟩
    unfold w at h
    rw [pow_succ] at h
    linear_combination h

end LiftIdempotent

-- For a finite free module, congruence and completeness can be
-- checked in the coordinates of a basis.
section FreeComplete

variable {P M : Type u} [CommRing P] [AddCommGroup M] [Module P M]

private theorem coordCriterion {ι : Type u} [Fintype ι] (b : Module.Basis ι P M)
    (J : Ideal P) (m : M) :
    m ∈ J • (⊤ : Submodule P M) ↔ ∀ i, b.repr m i ∈ J := by
  constructor
  · intro h i
    refine Submodule.smul_induction_on (p := fun v => b.repr v i ∈ J) h ?_ ?_
    · intro r hr x hx
      rw [map_smul,Finsupp.smul_apply,smul_eq_mul]
      exact Ideal.mul_mem_right _ _ hr
    · intro x y hx hy
      rw [map_add,Finsupp.add_apply]
      exact J.add_mem hx hy
  · intro h
    rw [← b.sum_repr m]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem_smul (h i) (Submodule.mem_top))

private theorem completeFree (I : Ideal P) (M : Type u) [AddCommGroup M] [Module P M]
    [Module.Finite P M] [Module.Free P M] [IsAdicComplete I P] : IsAdicComplete I M := by
  classical
  let b := Module.Free.chooseBasis P M
  have h (x y : M) (n : ℕ) :
      x ≡ y [SMOD I ^ n • (⊤ : Submodule P M)] ↔
      ∀ i, b.equivFun x i ≡ b.equivFun y i [SMOD I ^ n • (⊤ : Submodule P P)] := by
    have hj : I ^ n • (⊤ : Submodule P P) = I ^ n := by
      change I ^ n • (⊤ : Ideal P) = I ^ n
      rw [Ideal.smul_eq_mul,Ideal.mul_top]
    simp only [SModEq.sub_mem,hj,coordCriterion b,map_sub,Finsupp.sub_apply]
    rfl
  rw [isAdicComplete_iff]
  constructor
  · constructor
    intro x hx
    apply b.equivFun.injective
    rw [map_zero]
    funext i
    apply IsHausdorff.haus' (I := I)
    intro n
    simpa only [map_zero,Pi.zero_apply] using (h x 0 n).mp (hx n) i
  · constructor
    intro f hf
    have he (i) := IsPrecomplete.prec' (I := I) (fun n => b.equivFun (f n) i)
      (fun {m n} hmn => (h (f m) (f n) m).mp (hf hmn) i)
    choose z hz using he
    refine ⟨b.equivFun.symm z,?_⟩
    intro n
    apply (h _ _ _).mpr
    intro i
    rw [b.equivFun.apply_symm_apply]
    exact hz i n

end FreeComplete

-- An integral domain finite free over K[[u]] is local. The quotient
-- by u has only trivial idempotents and units lift modulo u.
private theorem algebraLocal (K A : Type u) [Field K] [CommRing A] [IsDomain A]
    [Algebra (PS K) A] [Algebra.IsIntegral (PS K) A]
    [Module.Finite (PS K) A] [Module.Free (PS K) A] : IsLocalRing A := by
  let I := IsLocalRing.maximalIdeal (PS K)
  let i := algebraMap (PS K) A
  let J := I.map i
  let π := Ideal.Quotient.mk J
  let : IsAdicComplete I (PS K) := by
    unfold I PS
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  let : IsAdicComplete J A := by
    apply (IsAdicComplete.map_algebraMap_iff (S := A) I A).mpr
    exact completeFree I A
  let : HenselianRing A J := IsAdicComplete.henselianRing A J
  let φ := (π.comp i).comp PowerSeries.C
  have hcomp : φ.comp PowerSeries.constantCoeff = π.comp i := by
    apply RingHom.ext
    intro t
    change Ideal.Quotient.mk J (i (PowerSeries.C _)) = Ideal.Quotient.mk J (i t)
    rw [Ideal.Quotient.eq,← map_sub]
    apply Ideal.mem_map_of_mem
    unfold I PS
    rw [PowerSeries.maximalIdeal_eq_span_X,Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
    simp
  have hu (x : A) (hx : IsUnit (π x)) : IsUnit x := by
    obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hx
    obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective v
    have hh : 1 - x * y ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_one,map_mul,hy]
      exact sub_eq_zero.mpr hv.symm
    have hm := IsAdicComplete.le_jacobson_bot J hh
    have hh' := Ideal.mem_jacobson_bot.mp hm (-1)
    rw [show (1 - x * y) * (-1) + 1 = x * y by ring] at hh'
    exact isUnit_of_mul_isUnit_left hh'
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  obtain ⟨g,hg,hx⟩ := Algebra.IsIntegral.isIntegral (R := PS K) x
  have hz : eval₂ φ (π x) (g.map PowerSeries.constantCoeff) = 0 := by
    rw [eval₂_map,hcomp,← eval₂_map,eval₂_at_apply,Polynomial.eval_map]
    exact (congrArg π hx).trans (map_zero π)
  rcases algDichotomy φ (π x) _ (hg.map _).ne_zero hz (liftIdem J) with h|h
  · exact .inl (hu x h)
  · exact .inr (hu _ (by rw [map_sub,map_one]; exact h))

-- Construct the model on the integral closure. Descent uses the
-- Galois fixed field and integral closedness of the power series ring.
section Closure

private theorem createModel (K M : Type u) [Field K] [Field M] [Algebra (LS K) M]
    [FiniteDimensional (LS K) M] [IsGalois (LS K) M] [IsAlgClosed K]
    : ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A),
    Nonempty (Model K M A) := by
  let : Algebra (PS K) M :=
    ((algebraMap (LS K) M).comp (algebraMap (PS K) (LS K))).toAlgebra
  let : IsScalarTower (PS K) (LS K) M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let A := integralClosure (PS K) M
  let j : A →+* M := A.val.toRingHom
  let i := algebraMap (PS K) A
  have inj : Function.Injective j := Subtype.val_injective
  have ji (t : PS K) : j (i t) = algebraMap (LS K) M (algebraMap (PS K) (LS K) t) := rfl
  let : Module.Finite (PS K) A := IsIntegralClosure.finite (PS K) (LS K) M A
  let : Module.IsTorsionFree (PS K) M := by
    constructor
    intro r hr x y h
    have h0 : r ≠ 0 := by
      intro hzero
      apply zero_ne_one (α := PS K)
      apply hr.1
      simp [hzero]
    have hinj : Function.Injective (algebraMap (PS K) M) :=
      (algebraMap (LS K) M).injective.comp (IsFractionRing.injective (PS K) (LS K))
    change r • x = r • y at h
    rw [Algebra.smul_def,Algebra.smul_def] at h
    exact mul_left_cancel₀ ((map_ne_zero_iff _ hinj).mpr h0) h
  let : Module.Free (PS K) A := IsIntegralClosure.module_free (PS K) (LS K) M A
  let : IsLocalRing A := algebraLocal K A
  let : IsLocalHom i := by
    constructor
    intro t ht
    obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp ht
    have h : algebraMap (LS K) M (algebraMap (PS K) (LS K) t) * j z = 1 := by
      rw [← ji,← map_mul,hz,map_one]
    have hinv : (algebraMap (LS K) M (algebraMap (PS K) (LS K) t))⁻¹ = j z := by
      have hn : algebraMap (LS K) M (algebraMap (PS K) (LS K) t) ≠ 0 := by
        intro he
        rw [he,zero_mul] at h
        exact zero_ne_one h
      apply mul_left_cancel₀ hn
      rw [mul_inv_cancel₀ hn,h]
    have hv : IsIntegral (PS K) (algebraMap (PS K) (LS K) t)⁻¹ := by
      apply (isIntegral_algebraMap_iff (algebraMap (LS K) M).injective).mp
      rw [map_inv₀,hinv]
      exact z.property
    obtain ⟨v,hv'⟩ := IsIntegrallyClosed.isIntegral_iff.mp hv
    apply isUnit_iff_exists_inv.mpr
    refine ⟨v,?_⟩
    apply IsFractionRing.injective (PS K) (LS K)
    apply (algebraMap (LS K) M).injective
    rw [map_mul,hv',map_one,map_mul,map_inv₀,map_one,hinv,h]
  obtain ⟨ρ,hρ,hu⟩ := getRed K A
  have hmem (σ : AutL K M) (x : A) : σ (j x) ∈ A :=
    (show IsIntegral (PS K) (j x) from x.property).map
      (σ.restrictScalars (PS K)).toAlgHom
  let act : AutL K M →* (A ≃+* A) :=
    { toFun := fun σ =>
        { toFun := fun x => ⟨σ (j x),hmem σ x⟩
          invFun := fun x => ⟨σ.symm (j x),hmem σ.symm x⟩
          left_inv := fun x => inj (σ.symm_apply_apply (j x))
          right_inv := fun x => inj (σ.apply_symm_apply (j x))
          map_mul' := fun x y => inj ((congrArg σ (map_mul j x y)).trans (map_mul σ _ _))
          map_add' := fun x y => inj ((congrArg σ (map_add j x y)).trans (map_add σ _ _)) }
      map_one' := by apply RingEquiv.ext; intro x; rfl
      map_mul' := by intro σ τ; apply RingEquiv.ext; intro x; rfl }
  have actj (σ x) : j (act σ x) = σ (j x) := rfl
  refine ⟨A,inferInstance,inferInstance,⟨⟨j,inj,i,ji,ρ,hρ,fun t => (hu t).mp,?_,?_,
    act,actj,?_,?_⟩⟩⟩
  · intro x y hx e he h
    obtain ⟨z,hz⟩ := h
    have h0 : j x ≠ 0 := (map_ne_zero_iff j inj).mpr hx
    have heq : (j y / j x) ^ e = j z := by
      rw [div_pow,div_eq_iff (pow_ne_zero _ h0),← map_pow,hz,map_mul,map_pow,mul_comm]
    have hint : IsIntegral (PS K) (j y / j x) := by
      apply IsIntegral.of_pow (Nat.pos_of_ne_zero he)
      rw [heq]
      exact z.property
    refine ⟨⟨_,hint⟩,inj ?_⟩
    rw [map_mul]
    exact (mul_div_cancel₀ (j y) h0).symm
  · intro f hm x hx
    exact ⟨⟨x,show IsIntegral (PS K) x from ⟨f,hm,hx⟩⟩,rfl⟩
  · intro σ x
    exact redInvariant i ρ hρ hu (act σ) (fun t => inj (by rw [actj,ji,σ.commutes])) x
  · intro x hx
    have hfix (σ : AutL K M) : σ (j x) = j x := by rw [← actj,hx]
    have hbot : j x ∈ (⊥ : IntermediateField (LS K) M) := by
      rw [← IsGalois.fixedField_top]
      exact fun σ => hfix σ.val
    obtain ⟨y,hy⟩ := IntermediateField.mem_bot.mp hbot
    have hint : IsIntegral (PS K) y := by
      apply (isIntegral_algebraMap_iff (algebraMap (LS K) M).injective).mp
      rw [hy]
      exact x.property
    obtain ⟨z,hz⟩ := (IsIntegrallyClosed.isIntegral_iff.mp hint)
    exact ⟨z,inj (by rw [ji,hz,hy])⟩

end Closure

-- Apply the model to the three kinds of local splitting fields.
private theorem localModel (R : Recipe p) [IsAlgClosed K] (hp : ringChar K = p)
    (a : Option K) : ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A),
      Nonempty (Model K (LocalSplit R a) A) := by
  let : IsGalois (LS K) (LocalSplit R a) :=
    IsGalois.of_separable_splitting_field (localSep R hp a)
  exact createModel K (LocalSplit R a)

private theorem rowInf (R : Recipe p) [IsAlgClosed K] (hp : ringChar K = p)
    {B : Label R K} (pl : Place B none) : infTable R K := by
  classical
  let a := (none : Option K)
  obtain ⟨A,_,_,⟨D⟩⟩ := localModel R hp a
  let := Fintype.ofFinite (LG R a)
  have row (r : Fin R.n → LocalSplit R a) (hi : Function.Injective r)
      (hz : ∀ i, aeval (r i) (coverPoly R (parameter a)) = 0) :=
    infinity D R hp r hi hz
      (labelled _ (localSep R hp a) (degCover R _) r hi hz).2.1
      (labelled _ (localSep R hp a) (degCover R _) r hi hz).2.2
  exact ⟨pl.size.symm.trans (row (pl.emb ∘ B.root) (pl.emb.injective.comp B.distinct) pl.zeros).1,
    fun r hi hz => (row r hi hz).2⟩

private theorem rowZero (R : Recipe p) [IsAlgClosed K] (hp : ringChar K = p)
    {B : Label R K} (a : K) (ha : branch R a = 0) (pl : Place B (some a)) :
    zeroTable R a := by
  classical
  obtain ⟨A,_,_,⟨D⟩⟩ := localModel R hp (some a)
  let := Fintype.ofFinite (LG R (some a))
  have row (r : Fin R.n → LocalSplit R (some a)) (hi : Function.Injective r)
      (hz : ∀ i, aeval (r i) (coverPoly R (parameter (some a))) = 0) :=
    finiteZero D R hp a ha r hi hz
      (labelled _ (localSep R hp (some a)) (degCover R _) r hi hz).2.1
      (labelled _ (localSep R hp (some a)) (degCover R _) r hi hz).2.2
  exact ⟨pl.size.symm.trans (row (pl.emb ∘ B.root) (pl.emb.injective.comp B.distinct) pl.zeros).1,
    fun r hi hz => (row r hi hz).2⟩

private theorem rowOther (R : Recipe p) [IsAlgClosed K] (hp : ringChar K = p)
    {B : Label R K} (a : K) (ha : branch R a ≠ 0) (pl : Place B (some a)) :
    localDegree R (some a) ≤ 2 ∧
      (∀ t : K, (degreeD R : K) * a ^ (degreeD R - 1) + 1 ≠ 0 →
        eval t (coverPoly R a) = 0 → eval t (derivative (coverPoly R a)) = 0 → doubleTable R a) := by
  classical
  obtain ⟨A,_,_,⟨D⟩⟩ := localModel R hp (some a)
  have row (r : Fin R.n → LocalSplit R (some a)) (hi : Function.Injective r)
      (hz : ∀ i, aeval (r i) (coverPoly R (parameter (some a))) = 0) :=
    finiteOther D R hp a ha r hi hz
      (labelled _ (localSep R hp (some a)) (degCover R _) r hi hz).2.1
      (labelled _ (localSep R hp (some a)) (degCover R _) r hi hz).2.2
  rw [← pl.size]
  exact ⟨(row (pl.emb ∘ B.root) (pl.emb.injective.comp B.distinct) pl.zeros).1,
    fun t hd he hc r hi hz => (row r hi hz).2 t hd he hc⟩

private theorem reduceLocal (R : Recipe p) (K : Type u) [Field K] [IsAlgClosed K]
    (B : Label R K)
    (hpL : ∀ a : Option K, Nonempty (Place B a))
    (hm : Set.ncard {a : K | branch R a = 0} = degreeD R)
    (hi : infTable R K)
    (hz : ∀ a : K, branch R a = 0 → zeroTable R a)
    (hd : ∃ a : K, doubleTable R a)
    (ho : ∀ a : K, branch R a ≠ 0 → localDegree R (some a) ≤ 2) :
    ∃ B : Label R K, LocalFacts B := by
  have hn : {a : K | branch R a = 0}.Nonempty := by
    by_contra he
    have hem : {a : K | branch R a = 0} = ∅ := Set.not_nonempty_iff_eq_empty.mp he
    rw [hem, Set.ncard_empty] at hm
    have := dlarge R
    omega
  have hw (a : K) (ha : branch R a = 0) :=
    globalMid (Classical.choice (hpL (some a))) (hz a ha)
  refine ⟨B,⟨⟨globalAround (Classical.choice (hpL none)) hi,?_,?_⟩,
    hm,hi.1,fun a ha => ⟨(hz a ha).1,(hw a ha).1⟩,ho⟩⟩
  · obtain ⟨a,ha⟩ := hn
    exact (hw a ha).2
  · obtain ⟨a,ha⟩ := hd
    exact globalSwap (Classical.choice (hpL (some a))) ha

end

/-- Part 2. Polynomial, lifts and local degrees. -/
theorem localAnalysis (R : Recipe p) (K : Type u) [Field K] [IsAlgClosed K]
    (hp : ringChar K = p) : ∃ B : Label R K, LocalFacts B := by
  have hs := coverSep R hp
  obtain ⟨B⟩ := makeLabel R K hs
  refine reduceLocal R K B (makePlace B hs) (manyRoots R hp) ?_ ?_ ?_ ?_
  · exact rowInf R hp (Classical.choice (makePlace B hs none))
  · exact fun a ha => rowZero R hp a ha (Classical.choice (makePlace B hs (some a)))
  · obtain ⟨a,t,ha,hd,he,hc⟩ := someCritical R hp
    exact ⟨a,(rowOther R hp a ha (Classical.choice (makePlace B hs (some a)))).2 t hd he hc⟩
  · exact fun a ha => (rowOther R hp a ha (Classical.choice (makePlace B hs (some a)))).1

/-- Part 3. The three local actions force the full symmetric group. -/
theorem generateSymmetric {n : ℕ} {S : Subgroup (Equiv.Perm (Fin n))}
    (hn : Odd n) (m : Moves S) : S = ⊤ := by
  have transport (i j : Fin n) (hs : Equiv.swap i j ∈ S)
      (g : Equiv.Perm (Fin n)) (hg : g ∈ S) : Equiv.swap (g i) (g j) ∈ S := by
    have h : g * Equiv.swap i j = Equiv.swap (g i) (g j) * g := by
      ext x
      by_cases hxi : x = i
      · subst x
        simp
      by_cases hxj : x = j
      · subst x
        simp
      simp [Equiv.swap_apply_def, hxi, hxj]
    simpa only [h, mul_inv_cancel_right] using S.mul_mem (S.mul_mem hg hs) (S.inv_mem hg)
  obtain ⟨a, b, hab, long⟩ := m.middle
  obtain ⟨i, j, hij, hijS⟩ := m.swap
  obtain ⟨f, hf, hfi, _⟩ := m.around i a
  have haf := transport i j hijS f hf
  rw [hfi] at haf
  have hfa : f j ≠ a := by
    rw [← hfi]
    exact f.injective.ne hij.symm
  have start : ∃ c, c ≠ a ∧ c ≠ b ∧ Equiv.swap a c ∈ S := by
    by_cases hfb : f j = b
    · rw [hfb] at haf
      obtain ⟨g, hg, hgb, hpow⟩ := m.around b a
      have hga : g a ≠ b := by
        intro he
        have hsq : (g * g) a = a := by rw [Equiv.Perm.mul_apply, he, hgb]
        have aux (k : ℕ) : ((g * g) ^ k) a = a := by
          induction k with
          | zero => rfl
          | succ k ih => rw [pow_succ, Equiv.Perm.mul_apply, hsq, ih]
        obtain ⟨k, hk⟩ := hn
        have hpow' : g ^ (2 * k + 1) = 1 :=
          (congrArg (fun r : ℕ => g ^ r) hk.symm).trans hpow
        have ht : (g ^ (2 * k + 1)) a = a := by rw [hpow']; rfl
        rw [pow_succ', pow_mul, pow_two, Equiv.Perm.mul_apply, aux, he] at ht
        exact hab ht.symm
      have ha : g a ≠ a := by
        intro h
        exact hab (g.injective (h.trans hgb.symm))
      have ht := transport a b haf g hg
      rw [hgb, Equiv.swap_comm] at ht
      exact ⟨g a, ha, hga, ht⟩
    · exact ⟨f j, hfa, hfb, haf⟩
  obtain ⟨c, hca, hcb, hac⟩ := start
  have star (x : Fin n) (hxb : x ≠ b) : Equiv.swap a x ∈ S := by
    by_cases hxa : x = a
    · subst x
      simp
      exact S.one_mem
    obtain ⟨g, hg, hga, _, hgc⟩ := long c x hca hcb hxa hxb
    simpa only [hga, hgc] using transport a c hac g hg
  have ab : Equiv.swap a b ∈ S := by
    obtain ⟨g, hg, hga, _⟩ := m.around a b
    have hne : g c ≠ b := by rw [← hga]; exact g.injective.ne hca
    have ht := transport a c hac g hg
    rw [hga] at ht
    have hu := transport b (g c) ht (Equiv.swap a (g c)) (star (g c) hne)
    rw [Equiv.swap_apply_of_ne_of_ne hab.symm hne.symm, Equiv.swap_apply_right,
      Equiv.swap_comm] at hu
    exact hu
  have allStar (x : Fin n) : Equiv.swap a x ∈ S := by
    by_cases h : x = b
    · exact h.symm ▸ ab
    · exact star x h
  have every (x y : Fin n) : Equiv.swap x y ∈ S := by
    by_cases hy : y = a
    · rw [hy, Equiv.swap_comm]
      exact allStar x
    by_cases h : y = x
    · subst y
      simp
      exact S.one_mem
    have ht := transport a y (allStar y) (Equiv.swap a x) (allStar x)
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hy h] at ht
    exact ht
  apply top_unique
  intro g _
  exact Equiv.Perm.swap_induction_on (motive := fun h => h ∈ S) g S.one_mem
    (fun _ x y _ ih => S.mul_mem (every x y) ih)

-- A normal subgroup with both a moved and a fixed letter for one element
-- contains a nontrivial even commutator. Apply simplicity inside Aₙ.
section
open Equiv Equiv.Perm

private theorem pl_core {n : ℕ} (hn : 5 ≤ n)
    (N : Subgroup (Perm (Fin n))) [N.Normal]
    (a : Perm (Fin n)) (ha : a ∈ N)
    (hm : ∃ i, a i ≠ i) (hf : ∃ j, a j = j) :
    alternatingGroup (Fin n) ≤ N := by
  obtain ⟨i, hi⟩ := hm
  obtain ⟨j, hj⟩ := hf
  let t := Equiv.swap i j
  let b := a * (t * a⁻¹ * t⁻¹)
  have hb : b ∈ N := N.mul_mem ha (Subgroup.Normal.conj_mem inferInstance _ (N.inv_mem ha) t)
  have hsign : sign b = 1 := by
    simp only [b, map_mul, map_inv]
    rw [mul_comm (sign t) (sign a)⁻¹]
    group
  have hne : b ≠ 1 := by
    intro he
    have h : a * t = t * a := by
      calc
        a * t = b * (t * a) := by unfold b; group
        _ = _ := by rw [he, one_mul]
    have eq := congrArg (fun k : Perm (Fin n) => k j) h
    simp only [mul_apply, hj, t, Equiv.swap_apply_right] at eq
    exact hi eq
  let A := alternatingGroup (Fin n)
  let M := N.comap A.subtype
  have : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simpa using hn)
  have hnt : M ≠ ⊥ := by
    intro he
    let u : A := ⟨b, hsign⟩
    have hu : u ∈ M := hb
    rw [he, Subgroup.mem_bot] at hu
    exact hne (congrArg Subtype.val hu)
  have hM : M.Normal := by
    constructor
    intro x hx y
    exact Subgroup.Normal.conj_mem (inferInstance : N.Normal) x.val hx y.val
  have ht : M = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal M hM).resolve_left hnt
  intro x hx
  have : (⟨x, hx⟩ : A) ∈ M := by rw [ht]; exact Subgroup.mem_top _
  exact this

private theorem pl_fix {L E : Type u} [Field L] [Field E] [Algebra L E]
    {n : ℕ} (hn : 5 ≤ n) (e : (E ≃ₐ[L] E) ≃* Perm (Fin n)) (y : E)
    (ho : ∃ q, sign (e q) = -1 ∧ q y = y) (g : E ≃ₐ[L] E)
    (hm : ∃ i, e g i ≠ i) (hf : ∃ j, e g j = j)
    (hg : ∀ w : E ≃ₐ[L] E, g (w y) = w y) (w : E ≃ₐ[L] E) : w y = y := by
  let N : Subgroup (Perm (Fin n)) :=
    { carrier := {a | ∀ v : E ≃ₐ[L] E, e.symm a (v y) = v y}
      one_mem' := by intro v; rw [map_one]; rfl
      mul_mem' := by
        intro a b ha hb v
        rw [map_mul, AlgEquiv.mul_apply, hb v, ha v]
      inv_mem' := by
        intro a ha v
        rw [map_inv]
        exact (e.symm a).symm_apply_eq.mpr (ha v).symm }
  have : N.Normal := by
    constructor
    intro a ha b v
    have h := ha ((e.symm b)⁻¹ * v)
    rw [AlgEquiv.mul_apply] at h
    rw [map_mul, map_mul, map_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply, h]
    exact (e.symm b).apply_symm_apply _
  have hgn : e g ∈ N := by
    intro v
    rw [e.symm_apply_apply]
    exact hg v
  have heven (a : E ≃ₐ[L] E) (h : sign (e a) = 1) : a y = y := by
    have h' : e a ∈ N := pl_core hn N (e g) hgn hm hf h
    have hu := h' 1
    rw [e.symm_apply_apply] at hu
    exact hu
  rcases Int.units_eq_one_or (sign (e w)) with h|h
  · exact heven w h
  · obtain ⟨q, hq, hqy⟩ := ho
    have h' := heven (w * q) (by rw [map_mul, map_mul, h, hq]; simp)
    rwa [AlgEquiv.mul_apply, hqy] at h'

end

section
open Polynomial
private theorem pl_deg (R : Recipe p) (K : Type u) [Field K] :
    (coverPoly R (RatFunc.X : RatFunc K)).natDegree = R.n := by
  have hn := R.lower
  let Q : (RatFunc K)[X] :=
    if ringChar (RatFunc K) = 2 then X ^ 2 + X + 1 else X ^ 2 - 1
  have hQ : Q.natDegree = 2 := by
    have hx : (X : (RatFunc K)[X]).natDegree < (X ^ 2 : (RatFunc K)[X]).natDegree := by
      simp
    have h : ((X : (RatFunc K)[X]) ^ 2 + X).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt hx, natDegree_X_pow]
    unfold Q
    split
    · have h1 : (1 : (RatFunc K)[X]).natDegree < (X ^ 2 + X : (RatFunc K)[X]).natDegree := by
        rw [natDegree_one, h]
        decide
      rw [natDegree_add_eq_left_of_natDegree_lt h1, h]
    · have h1 : (1 : (RatFunc K)[X]).natDegree < (X ^ 2 : (RatFunc K)[X]).natDegree := by
        simp
      rw [natDegree_sub_eq_left_of_natDegree_lt h1, natDegree_X_pow]
  have hne : Q ≠ 0 := by intro e; rw [e, natDegree_zero] at hQ; omega
  have deg : (X ^ (R.n - 2) * Q).natDegree = R.n := by
    have hpow : (X : (RatFunc K)[X]) ^ (R.n - 2) ≠ 0 := pow_ne_zero _ X_ne_zero
    rw [natDegree_mul hpow hne, natDegree_X_pow, hQ]
    omega
  let b := branch R (RatFunc.X : RatFunc K)
  have hlt : (C b).natDegree < (X ^ (R.n - 2) * Q).natDegree := by
    rw [natDegree_C, deg]
    omega
  exact (natDegree_sub_eq_left_of_natDegree_lt hlt).trans deg

-- The labelled roots account for the full degree, hence give separability.
set_option maxHeartbeats 1200000 in
private theorem pl_galois (B : Label R K) :
    IsGalois (RatFunc K) (Split R K) := by
  classical
  let P := coverPoly R (RatFunc.X : RatFunc K)
  let i := algebraMap (RatFunc K) (Split R K)
  let Q := P.map i
  have hdeg : Q.natDegree = R.n :=
    (natDegree_map_eq_of_injective i.injective P).trans (pl_deg R K)
  have hne : Q ≠ 0 := by
    intro he
    have hn := R.lower
    rw [he, natDegree_zero] at hdeg
    omega
  have hs : Q.Splits := IsSplittingField.splits (Split R K) P
  have hcard : R.n ≤ Q.roots.toFinset.card := by
    let S := Finset.univ.image B.root
    have hsub : S ⊆ Q.roots.toFinset := by
      intro z hz
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, mem_roots hne]
      change (P.map i).eval (B.root a) = 0
      rw [Polynomial.eval_map]
      simpa only [aeval_def] using B.zero a
    have he := Finset.card_le_card hsub
    simpa only [S, Finset.card_image_of_injective _ B.distinct, Finset.card_univ,
      Fintype.card_fin] using he
  have hnod : Q.roots.Nodup := by
    have h : Q.roots.toFinset.card = Q.roots.card := by
      apply le_antisymm (Multiset.toFinset_card_le _)
      rw [← hs.natDegree_eq_card_roots, hdeg]
      exact hcard
    exact Multiset.toFinset_card_eq_card_iff_nodup.mp h
  have hsep : Q.Separable := (nodup_roots_iff_of_splits hne hs).mp hnod
  have hp : P.Separable := (separable_map i).mp hsep
  exact IsGalois.of_separable_splitting_field hp

private theorem pl_field_degree (B : Label R K) (hs : Function.Surjective B.act)
    [IsGalois (RatFunc K) (Split R K)] :
    Module.finrank (RatFunc K) (fixed B) = R.H.index := by
  rw [fixed, IntermediateField.finrank_eq_fixingSubgroup_index,
    IntermediateField.fixingSubgroup_fixedField, Subgroup.index_comap_of_surjective _ hs]

private theorem pl_rational (B : Label R K) [IsGalois (RatFunc K) (Split R K)]
    (y : fixed B) (h : ∀ w : Deck R K, w y.val = y.val) :
    ∃ z, algebraMap (RatFunc K) (fixed B) z = y := by
  have hy : y.val ∈ IntermediateField.fixedField (⊤ : Subgroup (Deck R K)) := by
    rw [IntermediateField.mem_fixedField_iff]
    exact fun g _ => h g
  rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hy
  obtain ⟨z,hz⟩ := hy
  exact ⟨z, Subtype.ext hz⟩
end

section
open Polynomial

private theorem pl_extend {F : Type u} [Field F] [Algebra (RatFunc K) F]
    (h : ∀ σ : F ≃+* F, (∀ c : K, σ (algebraMap (RatFunc K) F
        (algebraMap K (RatFunc K) c)) =
        algebraMap (RatFunc K) F (algebraMap K (RatFunc K) c)) →
      ∃ y, algebraMap (RatFunc K) F y = σ (algebraMap (RatFunc K) F RatFunc.X))
    (σ : F ≃+* F) (hc : ∀ c : K, σ (algebraMap (RatFunc K) F
        (algebraMap K (RatFunc K) c)) =
        algebraMap (RatFunc K) F (algebraMap K (RatFunc K) c)) :
    ∃ τ : RatFunc K ≃ₐ[K] RatFunc K, ∀ x,
      σ (algebraMap (RatFunc K) F x) = algebraMap (RatFunc K) F (τ x) := by
  let i := algebraMap (RatFunc K) F
  have hi := i.injective
  have lift (s : F ≃+* F) (hs : ∀ c : K, s (i (algebraMap K (RatFunc K) c)) =
      i (algebraMap K (RatFunc K) c)) (x : RatFunc K) : ∃ z, i z = s (i x) := by
    obtain ⟨y, hy⟩ := h s hs
    have poly (P : K[X]) : ∃ z, i z = s (i (algebraMap K[X] (RatFunc K) P)) := by
      induction P using Polynomial.induction_on' with
      | add P Q hP hQ =>
        obtain ⟨a, ha⟩ := hP
        obtain ⟨b, hb⟩ := hQ
        exact ⟨a + b, by rw [map_add, ha, hb, map_add, map_add, map_add]⟩
      | monomial n c =>
        refine ⟨algebraMap K (RatFunc K) c * y ^ n, ?_⟩
        rw [← C_mul_X_pow_eq_monomial, map_mul (algebraMap K[X] (RatFunc K)),
          map_pow (algebraMap K[X] (RatFunc K))]
        change i _ = s (i (algebraMap K (RatFunc K) c * RatFunc.X ^ n))
        simp only [map_mul, map_pow, hs]
        rw [hy]
    obtain ⟨a, ha⟩ := poly x.num
    obtain ⟨b, hb⟩ := poly x.denom
    refine ⟨a / b, ?_⟩
    rw [map_div₀, ha, hb, ← map_div₀, ← map_div₀, RatFunc.num_div_denom]
  choose f hf using lift σ hc
  have bij : Function.Bijective f := by
    constructor
    · intro a b he
      apply hi
      apply σ.injective
      rw [← hf, ← hf, he]
    · intro b
      obtain ⟨a, ha⟩ := lift σ.symm (fun c => σ.symm_apply_eq.mpr (hc c).symm) b
      exact ⟨a, hi (by rw [hf, ha, σ.apply_symm_apply])⟩
  refine ⟨{ Equiv.ofBijective f bij with
    map_add' := fun a b => hi (by change i (f _) = i (f a + f b); simp only [hf, map_add])
    map_mul' := fun a b => hi (by change i (f _) = i (f a * f b); simp only [hf, map_mul])
    commutes' := fun c => hi (by change i (f _) = _; rw [hf]; exact hc c) }, fun x => (hf x).symm⟩
end

section
open Polynomial
variable {F : Type u} [Field F] [Algebra (RatFunc K) F]

private noncomputable def pl_flip : K[X][X] →+* K[X][X] :=
  eval₂RingHom (mapRingHom C) (C X)

private theorem pl_flip_C (P : K[X]) : pl_flip (C P) = P.map C := by
  simp [pl_flip]

private theorem pl_flip_X : pl_flip (X : K[X][X]) = C X := by
  simp [pl_flip]

private theorem pl_twice (P : K[X][X]) : pl_flip (pl_flip P) = P := by
  have h : (pl_flip.comp pl_flip : K[X][X] →+* K[X][X]) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · have hh : (pl_flip.comp pl_flip).comp (C : K[X] →+* K[X][X]) = C := by
        apply Polynomial.ringHom_ext
        · intro c
          simp only [RingHom.comp_apply, pl_flip_C, map_C]
        · simp only [RingHom.comp_apply, pl_flip_C, map_X, pl_flip_X]
      exact fun x => DFunLike.congr_fun hh x
    · simp [pl_flip_X, pl_flip_C]
  exact DFunLike.congr_fun h P

private theorem pl_flip_coeff (P : K[X][X]) (i j : ℕ) :
    ((pl_flip P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, coeff_add, hP, hQ]
  | monomial n p =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, pl_flip_C, map_pow, pl_flip_X,
      ← map_pow, coeff_mul_C, coeff_map, C_mul_X_pow_eq_monomial]
    rw [coeff_C_mul]
    simp only [coeff_X_pow, coeff_monomial]
    split_ifs <;> simp_all

private noncomputable def pl_ev (x : F) : K[X][X] →+* F :=
  (aeval x : (RatFunc K)[X] →ₐ[RatFunc K] F).toRingHom.comp
    (mapRingHom (algebraMap K[X] (RatFunc K)))

private theorem pl_ev_C (x : F) (P : K[X]) :
    pl_ev x (C P) = algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) P) := by
  simp [pl_ev]

private theorem pl_ev_X (x : F) : pl_ev (K := K) x X = x := by
  simp [pl_ev]

private theorem pl_turn (σ : F ≃+* F)
    (hc : ∀ c : K, σ (algebraMap (RatFunc K) F (algebraMap K (RatFunc K) c)) =
        algebraMap (RatFunc K) F (algebraMap K (RatFunc K) c))
    (P : K[X][X]) :
    σ (pl_ev (σ.symm (algebraMap (RatFunc K) F RatFunc.X)) (pl_flip P)) =
      pl_ev (σ (algebraMap (RatFunc K) F RatFunc.X)) P := by
  let x := algebraMap (RatFunc K) F RatFunc.X
  let l := σ.toRingHom.comp ((pl_ev (K := K) (σ.symm x)).comp pl_flip)
  let r := pl_ev (K := K) (σ x)
  have h : l.comp C = r.comp C := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [l, r, RingHom.comp_apply, pl_flip_C, map_C, pl_ev_C]
      exact hc c
    · simp only [l, r, RingHom.comp_apply, pl_flip_C, map_X, pl_ev_X, pl_ev_C]
      exact σ.apply_symm_apply x
  have h' : l = r := by
    apply Polynomial.ringHom_ext
    · exact fun x => DFunLike.congr_fun h x
    · simp only [l, r, RingHom.comp_apply, pl_flip_X, pl_ev_C, pl_ev_X]
      rfl
  exact DFunLike.congr_fun h' P
end

section
open Polynomial
variable {F : Type u} [Field F] [Algebra (RatFunc K) F]
    [Algebra.IsSeparable (RatFunc K) F]

-- Clear denominators one monomial at a time. Multiplying by a
-- nonzero scalar keeps the vanishing relation nontrivial.
private theorem pl_clear (P : (RatFunc K)[X]) :
    ∃ (a : K[X]) (U : K[X][X]), a ≠ 0 ∧
      U.map (algebraMap K[X] (RatFunc K)) = C (algebraMap K[X] (RatFunc K) a) * P := by
  let i := algebraMap K[X] (RatFunc K)
  have hi := IsFractionRing.injective K[X] (RatFunc K)
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨a, U, ha, hu⟩ := hP
    obtain ⟨b, V, hb, hv⟩ := hQ
    refine ⟨a*b, C b * U + C a * V, mul_ne_zero ha hb, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, hu, hv,
      _root_.map_mul (algebraMap K[X] (RatFunc K)), _root_.map_mul C]
    ring
  | monomial n c =>
    have hb : c.denom ≠ 0 := RatFunc.denom_ne_zero c
    have hn : i c.denom ≠ 0 := fun h => hb (hi (h.trans (_root_.map_zero i).symm))
    have hc : i c.num = i c.denom * c := by
      rw [mul_comm]
      exact (div_eq_iff hn).mp (RatFunc.num_div_denom c)
    refine ⟨c.denom, C c.num * X ^ n, hb, ?_⟩
    rw [Polynomial.map_mul, Polynomial.map_pow, map_C, map_X,
      ← C_mul_X_pow_eq_monomial]
    change C (i c.num) * X ^ n = C (i c.denom) * (C c * X ^ n)
    rw [hc, _root_.map_mul, mul_assoc]

private theorem pl_relation (x : F) :
    ∃ P : K[X][X], Irreducible P ∧ pl_ev x P = 0 := by
  have hm := minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := RatFunc K) x)
  obtain ⟨a,P,ha,hmap⟩ := pl_clear (minpoly (RatFunc K) x)
  have hi := IsFractionRing.injective K[X] (RatFunc K)
  have hn : algebraMap K[X] (RatFunc K) a ≠ 0 :=
    fun e => ha (hi (e.trans (_root_.map_zero _).symm))
  have hP : P ≠ 0 := by
    intro e
    rw [e, Polynomial.map_zero] at hmap
    have hc : C (algebraMap K[X] (RatFunc K) a) ≠ (0 : (RatFunc K)[X]) := by
      intro e
      exact hn (C_injective (e.trans (_root_.map_zero C).symm))
    exact mul_ne_zero hc hm hmap.symm
  have h : pl_ev x P = 0 := by
    change aeval x (P.map (algebraMap K[X] (RatFunc K))) = 0
    rw [hmap, _root_.map_mul, minpoly.aeval, mul_zero]
  clear hmap
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hP rfl).elim
  | unit u hu => exact ((hu.map (pl_ev x)).ne_zero h).elim
  | mul a b ha hb ih =>
    rw [map_mul, mul_eq_zero] at h
    exact h.elim (fun he => ⟨b, hb, he⟩) (ih ha)

variable [FiniteDimensional (RatFunc K) F]

private theorem pl_degree (x : F) (P : K[X][X]) (hp : Irreducible P)
    (hz : pl_ev x P = 0) :
    P.natDegree ≤ Module.finrank (RatFunc K) F ∧
    (P.map (algebraMap K[X] (RatFunc K))).Separable := by
  let i := algebraMap K[X] (RatFunc K)
  have hi := IsFractionRing.injective K[X] (RatFunc K)
  have hd : P.natDegree ≠ 0 := by
    intro he
    have hc := eq_C_of_natDegree_eq_zero he
    rw [hc, pl_ev_C] at hz
    have hn := (algebraMap (RatFunc K) F).injective (hz.trans (map_zero _).symm)
    have hm := hi (hn.trans (map_zero _).symm)
    exact hp.ne_zero (by rw [hc, hm, map_zero])
  have hprim : P.IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro a ha
    obtain ⟨Q, hQ⟩ := ha
    rcases hp.isUnit_or_isUnit hQ with h|h
    · simpa using h.map (evalRingHom (0 : K[X]))
    · obtain ⟨c, _, hc⟩ := isUnit_iff.mp h
      exact (hd (by rw [hQ, ← hc, ← _root_.map_mul, natDegree_C])).elim
  have hm : Irreducible (P.map i) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).mp hp
  have hdiv : minpoly (RatFunc K) x ∣ P.map i := minpoly.dvd _ _ hz
  have hmin := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := RatFunc K) x)
  have hdvd : P.map i ∣ minpoly (RatFunc K) x := by
    obtain ⟨Q,hQ⟩ := hdiv
    have hu := (hm.isUnit_or_isUnit hQ).resolve_left hmin.not_isUnit
    obtain ⟨u,hu⟩ := hu
    refine ⟨↑u⁻¹, ?_⟩
    rw [hQ, ← hu, mul_assoc, Units.mul_inv, mul_one]
  have hsep : (minpoly (RatFunc K) x).Separable :=
    Algebra.IsSeparable.isSeparable (RatFunc K) x
  constructor
  · have hle := natDegree_le_of_dvd hdvd hmin.ne_zero
    unfold i at hle
    rw [natDegree_map_eq_of_injective hi] at hle
    exact hle.trans (minpoly.natDegree_le _)
  · exact hsep.of_dvd hdvd

-- Apply the same degree argument to the flipped relation and
-- the inverse automorphism. No generation hypothesis is needed.
private theorem pl_bidegree (σ : F ≃+* F)
    (hc : ∀ c : K, σ (algebraMap (RatFunc K) F (algebraMap K (RatFunc K) c)) =
        algebraMap (RatFunc K) F (algebraMap K (RatFunc K) c)) :
    ∃ P : K[X][X], pl_ev (σ (algebraMap (RatFunc K) F RatFunc.X)) P = 0 ∧
      (P.map (algebraMap K[X] (RatFunc K))).Separable ∧
      P.natDegree ≤ Module.finrank (RatFunc K) F ∧
      ∀ i, (P.coeff i).natDegree ≤ Module.finrank (RatFunc K) F := by
  obtain ⟨P, hp, hz⟩ := pl_relation (K := K) (σ (algebraMap (RatFunc K) F RatFunc.X))
  obtain ⟨hdeg,hsep⟩ := pl_degree _ P hp hz
  refine ⟨P, hz, hsep, hdeg, ?_⟩
  have hf : Irreducible (pl_flip P) := by
    let e : K[X][X] ≃+* K[X][X] :=
      { pl_flip with invFun := pl_flip, left_inv := pl_twice, right_inv := pl_twice }
    exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr hp
  have hh := pl_degree (σ.symm (algebraMap (RatFunc K) F RatFunc.X)) (pl_flip P) hf
    (σ.injective (by rw [pl_turn σ hc, hz, map_zero]))
  intro i
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [← pl_flip_coeff, coeff_eq_zero_of_natDegree_lt (hh.1.trans_lt hj), coeff_zero]
end

section
open Polynomial
variable {n : ℕ}

private noncomputable def pl_lin (v : Fin n → K) : K[X] :=
  ∑ j : Fin n, C (v j) * X ^ j.val

private theorem pl_lin_coeff (v : Fin n → K) (j : Fin n) :
    (pl_lin v).coeff j.val = v j := by
  classical
  simp [pl_lin, coeff_C_mul, coeff_X_pow, Fin.val_inj]

private theorem pl_small (v : Fin n → K) (hn : 0 < n) : (pl_lin v).natDegree < n := by
  have h : (pl_lin v).natDegree ≤ n - 1 := by
    unfold pl_lin
    apply natDegree_sum_le_of_forall_le
    intro j _
    apply natDegree_mul_le.trans
    rw [natDegree_C, natDegree_X_pow, zero_add]
    omega
  omega

-- Both inputs have degree < n. The second block can have
-- smaller polynomial degree without changing the matrix size.
private noncomputable def pl_mat (P Q : K[X][X]) (n : ℕ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K[X] :=
  Matrix.of fun i j =>
    let k := (finSumFinEquiv i).val
    Sum.elim (fun a : Fin n => (P * X ^ a.val).coeff k)
      (fun b : Fin n => (Q * X ^ b.val).coeff k) j

private theorem pl_det {d : ℕ} (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K[X])
    (h : ∀ i j, (A i j).natDegree ≤ d) :
    A.det.natDegree ≤ (n + n) * d := by
  classical
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply natDegree_mul_le.trans
  rw [natDegree_intCast, zero_add]
  apply (natDegree_prod_le _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h (σ i) i)

variable {E : Type u} [Field E]

private theorem pl_entry (P : K[X][X]) (f : K[X] →+* E)
    (k : ℕ) (v : Fin n → E) :
    (P.map f * pl_lin v).coeff k =
      ∑ j : Fin n, f ((P * X ^ j.val).coeff k) * v j := by
  unfold pl_lin
  rw [Finset.mul_sum, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm, coeff_C_mul, mul_comm (v j), ← coeff_map,
    Polynomial.map_mul, Polynomial.map_pow, map_X]

private theorem pl_entries (P Q : K[X][X]) (f : K[X] →+* E)
    (v : Fin n ⊕ Fin n → E) (i : Fin n ⊕ Fin n) :
    ((pl_mat P Q n).map f).mulVec v i =
      (P.map f * pl_lin (v ∘ Sum.inl) + Q.map f * pl_lin (v ∘ Sum.inr)).coeff
        (finSumFinEquiv i).val := by
  rw [coeff_add, pl_entry, pl_entry]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, pl_mat]

private theorem pl_trunc (P Q : E[X]) (u v : Fin n → E)
    (hn : 0 < n) (hp : P.natDegree ≤ n) (hq : Q.natDegree ≤ n) :
    (P * pl_lin u + Q * pl_lin v).natDegree < n + n := by
  apply (natDegree_add_le _ _).trans_lt
  exact max_lt (natDegree_mul_le.trans_lt (Nat.add_lt_add_of_le_of_lt hp (pl_small u hn)))
    (natDegree_mul_le.trans_lt (Nat.add_lt_add_of_le_of_lt hq (pl_small v hn)))

private theorem pl_trunc_ext (A B : E[X]) (ha : A.natDegree < n+n)
    (hb : B.natDegree < n+n)
    (he : ∀ i : Fin n ⊕ Fin n, A.coeff (finSumFinEquiv i).val =
      B.coeff (finSumFinEquiv i).val) : A = B := by
  ext k
  by_cases hk : k < n+n
  · obtain ⟨i, hi⟩ := (@finSumFinEquiv n n).surjective ⟨k,hk⟩
    simpa only [hi] using he i
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < k),
      coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < k)]

private theorem pl_kernel (P Q : E[X]) (hn : 0 < n)
    (hp : P.natDegree = n) (hs : IsCoprime P Q)
    (u v : Fin n → E) (hz : P * pl_lin u + Q * pl_lin v = 0) :
    pl_lin u = 0 ∧ pl_lin v = 0 := by
  obtain ⟨a,b,h⟩ := hs
  have hd : P ∣ pl_lin v := by
    refine ⟨a * pl_lin v - b * pl_lin u, ?_⟩
    linear_combination - pl_lin v * h + b * hz
  have hv : pl_lin v = 0 := by
    by_contra hne
    have hle := natDegree_le_of_dvd hd hne
    rw [hp] at hle
    exact (pl_small v hn).not_ge hle
  have hp' : P ≠ 0 := by intro he; rw [he, natDegree_zero] at hp; omega
  rw [hv, mul_zero, add_zero] at hz
  exact ⟨(mul_eq_zero.mp hz).resolve_left hp', hv⟩

private theorem pl_generic (P Q : K[X][X]) (f : K[X] →+* E)
    (hn : 0 < n) (hp : (P.map f).natDegree = n) (hq : (Q.map f).natDegree ≤ n)
    (hs : IsCoprime (P.map f) (Q.map f)) :
    (pl_mat P Q n).det ≠ 0 := by
  classical
  let A := (pl_mat P Q n).map f
  have zero (v : Fin n ⊕ Fin n → E) (hv : A.mulVec v = 0) : v = 0 := by
    have hpoly : P.map f * pl_lin (v ∘ Sum.inl) + Q.map f * pl_lin (v ∘ Sum.inr) = 0 := by
      apply pl_trunc_ext _ _ (pl_trunc _ _ _ _ hn hp.le hq) (by simp; omega)
      intro i
      rw [← pl_entries, coeff_zero]
      exact congrFun hv i
    obtain ⟨hu,hw⟩ := pl_kernel _ _ hn hp hs _ _ hpoly
    funext j
    cases j with
    | inl a =>
      change (v ∘ Sum.inl) a = 0
      rw [← pl_lin_coeff (v ∘ Sum.inl) a, hu, coeff_zero]
    | inr b =>
      change (v ∘ Sum.inr) b = 0
      rw [← pl_lin_coeff (v ∘ Sum.inr) b, hw, coeff_zero]
  have hi : Function.Injective A.mulVec := by
    intro x y he
    exact sub_eq_zero.mp (zero (x-y) (by rw [Matrix.mulVec_sub, he, sub_self]))
  have hdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp hi)
  intro he
  apply hdet.ne_zero
  exact (f.map_det (pl_mat P Q n)).symm.trans ((congrArg f he).trans (map_zero f))

private theorem pl_special (P Q : K[X][X]) (f : K[X] →+* E)
    (hn : 0 < n) (hp : (P.map f).natDegree ≤ n) (hq : (Q.map f).natDegree ≤ n)
    (h : f (pl_mat P Q n).det ≠ 0) : IsCoprime (P.map f) (Q.map f) := by
  classical
  let A := (pl_mat P Q n).map f
  have hdet : IsUnit A.det := by
    apply isUnit_iff_ne_zero.mpr
    exact fun he => h ((f.map_det (pl_mat P Q n)).trans he)
  have hs : Function.Surjective A.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr hdet)
  obtain ⟨v, hv⟩ := hs (fun i => (1 : E[X]).coeff (finSumFinEquiv i).val)
  refine ⟨pl_lin (v ∘ Sum.inl), pl_lin (v ∘ Sum.inr), ?_⟩
  rw [mul_comm _ (P.map f), mul_comm _ (Q.map f)]
  apply pl_trunc_ext _ _ (pl_trunc _ _ _ _ hn hp hq) (by simp; omega)
  intro i
  rw [← pl_entries]
  exact congrFun hv i

-- The determinant has degree at most 2 * n * d. Include the
-- leading coefficient so that reduction preserves the degree.
private theorem pl_obstruction (P : K[X][X])
    (hsep : (P.map (algebraMap K[X] (RatFunc K))).Separable) (d : ℕ)
    (hd : P.natDegree ≤ d) (he : ∀ i, (P.coeff i).natDegree ≤ d) :
    ∃ Q : K[X], Q ≠ 0 ∧ Q.natDegree ≤ 3 * d ^ 2 ∧ ∀ a : K, Q.eval a ≠ 0 →
      P.leadingCoeff.eval a ≠ 0 ∧ (P.map (evalRingHom a)).Separable := by
  let n := P.natDegree
  let f := algebraMap K[X] (RatFunc K)
  let D := (pl_mat P P.derivative n).det
  have hne : P ≠ 0 := by
    intro h
    exact hsep.ne_zero (by simp [h])
  have hd' : ∀ i, (P.derivative.coeff i).natDegree ≤ d := by
    intro i
    rw [coeff_derivative]
    apply natDegree_mul_le.trans
    rw [← Nat.cast_succ, natDegree_natCast, add_zero]
    exact he (i+1)
  have hbound : D.natDegree ≤ (n + n) * d := by
    apply pl_det
    intro i j
    cases j <;> simp only [pl_mat, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      coeff_mul_X_pow'] <;> split <;> first | exact he _ | exact hd' _ | simp
  have hdegree : P.derivative.natDegree ≤ n := (natDegree_derivative_le P).trans (Nat.sub_le _ _)
  have hd2 : d ≤ d ^ 2 := by
    cases d with
    | zero => simp
    | succ m => nlinarith
  by_cases hn : n = 0
  · have hz : P = C P.leadingCoeff := by
      unfold leadingCoeff
      rw [show P.natDegree = 0 from hn]
      exact eq_C_of_natDegree_eq_zero hn
    refine ⟨P.leadingCoeff, leadingCoeff_ne_zero.mpr hne, (he n).trans ?_, ?_⟩
    · nlinarith
    · intro a ha
      refine ⟨ha, ?_⟩
      rw [hz, map_C]
      change IsCoprime (C (P.leadingCoeff.eval a)) _
      refine ⟨C (P.leadingCoeff.eval a)⁻¹, 0, ?_⟩
      rw [zero_mul, add_zero, ← map_mul, inv_mul_cancel₀ ha, map_one]
  have hn' := Nat.pos_of_ne_zero hn
  have hD : D ≠ 0 := by
    apply pl_generic P P.derivative f hn' (natDegree_map_eq_of_injective
      (IsFractionRing.injective K[X] (RatFunc K)) P) (natDegree_map_le.trans hdegree)
    rw [← derivative_map]
    exact hsep
  refine ⟨P.leadingCoeff * D, mul_ne_zero (leadingCoeff_ne_zero.mpr hne) hD, ?_, ?_⟩
  · apply natDegree_mul_le.trans
    apply (Nat.add_le_add (he n) hbound).trans
    change d + (P.natDegree + P.natDegree) * d ≤ 3 * d ^ 2
    have := Nat.mul_le_mul_right d hd
    nlinarith
  · intro a ha
    rw [eval_mul] at ha
    obtain ⟨hl, hr⟩ := mul_ne_zero_iff.mp ha
    refine ⟨hl, ?_⟩
    have hc := pl_special P P.derivative (evalRingHom a) hn' natDegree_map_le
      (natDegree_map_le.trans hdegree) hr
    rw [← derivative_map] at hc
    exact hc
end

section
open Polynomial
private theorem pl_all_lift {L E : Type u} [CommRing L] [Field E]
    (i : L →+* E) (hi : Function.Injective i) (Q : K[X]) (P : E[X]) (hp : P ≠ 0)
    (hd : P.natDegree ≤ Q.natDegree) (hs : Q.Separable) [IsAlgClosed K]
    (lift : ∃ f : K → L, Set.InjOn f {b | Q.eval b = 0} ∧
        ∀ b, Q.eval b = 0 → P.eval (i (f b)) = 0)
    (x : E) (hx : P.eval x = 0) : ∃ y, x = i y := by
  classical
  obtain ⟨f, hf, hroot⟩ := lift
  have hq := hs.ne_zero
  let S := Q.roots.toFinset
  have hm (b : K) : b ∈ S ↔ Q.eval b = 0 := by
    rw [show S = Q.roots.toFinset from rfl, Multiset.mem_toFinset, mem_roots hq]
    rfl
  have hinj : Set.InjOn (i ∘ f) S := by
    intro a ha b hb he
    exact hf ((hm a).mp ha) ((hm b).mp hb) (hi he)
  have eq : S.image (i ∘ f) = P.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, mem_roots hp]
      exact hroot _ ((hm b).mp hb)
    · rw [Finset.card_image_of_injOn hinj, show S = Q.roots.toFinset from rfl,
        Multiset.toFinset_card_of_nodup (nodup_roots hs),
        ← (IsAlgClosed.splits Q).natDegree_eq_card_roots]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hd)
  have he : x ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hp]
    exact hx
  rw [← eq] at he
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp he
  exact ⟨f b, hb.symm⟩

private theorem pl_select (B : Label R K) (hl : LocalFacts B)
    (Q : K[X]) (hq : Q ≠ 0) (hd : Q.natDegree ≤ 3 * R.H.index ^ 2) :
    ∃ a : K, Q.eval a ≠ 0 ∧ WitnessAt B a := by
  classical
  have hn : 3 ≤ 2 * max 1 p * R.n := by
    have hlower := R.lower
    have hp : 1 ≤ max 1 p := le_max_left _ _
    nlinarith [Nat.mul_le_mul_right R.n hp]
  by_contra! h
  have hsub : {a : K | branch R a = 0} ⊆ (Q.roots.toFinset : Set K) := by
    intro a ha
    change a ∈ Q.roots.toFinset
    rw [Multiset.mem_toFinset, mem_roots hq]
    by_contra hne
    exact h _ hne (hl.zeros a ha).2
  have hcard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [hl.many, Set.ncard_coe_finset] at hcard
  have bad := hcard.trans ((Multiset.toFinset_card_le _).trans ((card_roots' Q).trans
    (hd.trans (Nat.mul_le_mul_right _ hn))))
  unfold degreeD at bad
  omega
end

section
open Polynomial
private noncomputable def pl_shift (a : K) : K[X] →+* PowerSeries K :=
  eval₂RingHom PowerSeries.C (PowerSeries.C a + PowerSeries.X)

private theorem pl_reduce (a : K) :
    PowerSeries.constantCoeff.comp (pl_shift a) = evalRingHom a := by
  apply Polynomial.ringHom_ext
  · intro x
    simp [pl_shift]
  · simp [pl_shift]

set_option maxHeartbeats 1200000 in
private theorem pl_bridge (B : Label R K) (a : K)
    (ι : Split R K →+* LocalSplit R (some a)) (g : Deck R K)
    (hc : ∀ c : K, ι (algebraMap (RatFunc K) (Split R K) (algebraMap K (RatFunc K) c)) =
      algebraMap (LaurentSeries K) (LocalSplit R (some a)) (algebraMap K (LaurentSeries K) c))
    (hx : ι (algebraMap (RatFunc K) (Split R K) RatFunc.X) =
      algebraMap (LaurentSeries K) (LocalSplit R (some a)) (parameter (some a)))
    (y : fixed B) (P : K[X][X]) (hz : pl_ev y P = 0) :
    (P.map (((algebraMap (LaurentSeries K) (LocalSplit R (some a))).comp
      (algebraMap (PowerSeries K) (LaurentSeries K))).comp (pl_shift a))).eval
      (ι (g y.val)) = 0 := by
  -- Factor the inclusion of constants through the power series ring.
  have hC (c : K) : algebraMap K (LaurentSeries K) c =
      algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.C c) := rfl
  let j := (algebraMap (LaurentSeries K) (LocalSplit R (some a))).comp
    (algebraMap (PowerSeries K) (LaurentSeries K))
  let f := ι.comp (g.toRingHom.comp (fixed B).val.toRingHom)
  have h : f.comp ((algebraMap (RatFunc K) (fixed B)).comp (algebraMap K[X] (RatFunc K))) =
      j.comp (pl_shift a) := by
    apply Polynomial.ringHom_ext
    · intro c
      change ι (g (algebraMap (RatFunc K) (Split R K) (algebraMap K (RatFunc K) c))) = _
      rw [g.commutes, hc]
      simp [j, pl_shift, hC]
    · change ι (g (algebraMap (RatFunc K) (Split R K) RatFunc.X)) = _
      rw [g.commutes, hx]
      simp [j, pl_shift, parameter, hC]
  have h' : f.comp (pl_ev y) = (evalRingHom (ι (g y.val))).comp
      (mapRingHom (j.comp (pl_shift a))) := by
    apply Polynomial.ringHom_ext
    · intro p
      change f (pl_ev y (C p)) = ((C p).map (j.comp (pl_shift a))).eval (ι (g y.val))
      rw [pl_ev_C, map_C, eval_C]
      exact DFunLike.congr_fun h p
    · change f (pl_ev (K := K) y X) = (X.map (j.comp (pl_shift a))).eval (ι (g y.val))
      rw [pl_ev_X, map_X, eval_X]
      rfl
  have he := DFunLike.congr_fun h' P
  rw [RingHom.comp_apply, hz, map_zero] at he
  exact he.symm
end

section
open Polynomial
private theorem pl_eval_map {A B : Type u} [CommRing A] [CommRing B] (i : A →+* B)
    (F : A[X]) (x : A) : (F.map i).eval (i x) = i (F.eval x) := by
  induction F using Polynomial.induction_on' with
  | add P Q hp hq => simp only [Polynomial.map_add, eval_add, hp, hq, _root_.map_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, eval_mul, eval_C,
      eval_pow, eval_X, _root_.map_mul, _root_.map_pow]

set_option maxHeartbeats 1200000 in
private theorem pl_hensel (F : (PowerSeries K)[X])
    (hl : PowerSeries.constantCoeff F.leadingCoeff ≠ 0)
    (hs : (F.map PowerSeries.constantCoeff).Separable)
    (b : K) (hb : (F.map PowerSeries.constantCoeff).eval b = 0) :
    ∃ z : PowerSeries K, PowerSeries.constantCoeff z = b ∧ F.eval z = 0 := by
  let I := IsLocalRing.maximalIdeal (PowerSeries K)
  have mem (z : PowerSeries K) : z ∈ I ↔ PowerSeries.constantCoeff z = 0 := by
    change ¬ IsUnit z ↔ _
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]
  let c : PowerSeries K := PowerSeries.C b
  have hc : PowerSeries.constantCoeff c = b := by simp [c]
  have hzero : F.eval c ∈ I := by
    rw [mem, ← pl_eval_map, hc]
    exact hb
  have hder : IsUnit (F.derivative.eval c) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, ← pl_eval_map, hc,
      ← derivative_map]
    intro he
    obtain ⟨U, V, H⟩ := hs
    have hbad := congrArg (eval b) H
    simp only [eval_add, eval_mul, hb, he, mul_zero, add_zero, eval_one] at hbad
    exact zero_ne_one hbad
  obtain ⟨u, hu⟩ : IsUnit F.leadingCoeff :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hl)
  let v : PowerSeries K := ↑u⁻¹
  let G := C v * F
  have hv : v * F.leadingCoeff = 1 := by rw [← hu]; exact Units.inv_mul u
  have hG : G.Monic := by
    change (C v * F).leadingCoeff = 1
    rwa [leadingCoeff_mul, leadingCoeff_C]
  have hz : G.eval c ∈ I := by
    unfold G
    rw [eval_mul, eval_C]
    exact I.mul_mem_left _ hzero
  have hd : IsUnit (G.derivative.eval c) := by
    simp only [G, derivative_C_mul, eval_mul, eval_C]
    exact (Units.isUnit _).mul hder
  have : HenselianRing (PowerSeries K) I := by
    unfold I
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  obtain ⟨z, hroot, hmem⟩ := HenselianRing.is_henselian (I := I) G hG c hz
    (hd.map (Ideal.Quotient.mk I))
  refine ⟨z, ?_, ?_⟩
  · rw [mem, map_sub, hc, sub_eq_zero] at hmem
    exact hmem
  · change (C v * F).eval z = 0 at hroot
    rw [eval_mul, eval_C] at hroot
    exact (mul_eq_zero.mp hroot).resolve_left ((Units.isUnit u⁻¹).ne_zero)

private theorem pl_local [IsAlgClosed K] {E : Type u} [Field E] (a : K) (P : K[X][X])
    (hl : P.leadingCoeff.eval a ≠ 0)
    (hs : (P.map (evalRingHom a)).Separable)
    (i : PowerSeries K →+* E) (hi : Function.Injective i)
    (x : E) (hx : (P.map (i.comp (pl_shift a))).eval x = 0) :
    ∃ z, x = i z := by
  let F := P.map (pl_shift a)
  have hQ : F.map PowerSeries.constantCoeff = P.map (evalRingHom a) := by
    unfold F
    rw [map_map, pl_reduce]
  rw [← hQ] at hs
  have hl' : pl_shift a P.leadingCoeff ≠ 0 := by
    intro he
    apply hl
    change evalRingHom a P.leadingCoeff = 0
    rw [← pl_reduce, RingHom.comp_apply, he, map_zero]
  have hlF : PowerSeries.constantCoeff F.leadingCoeff ≠ 0 := by
    rw [show F = P.map (pl_shift a) from rfl, leadingCoeff_map_of_leadingCoeff_ne_zero (pl_shift a) hl',
      ← RingHom.comp_apply, pl_reduce]
    exact hl
  rw [← map_map] at hx
  have hn : F ≠ 0 := by
    intro he
    simp [he] at hlF
  have hne : F.map i ≠ 0 := by
    exact fun h => hn ((map_injective i hi) (h.trans (Polynomial.map_zero i).symm))
  refine pl_all_lift i hi _ (F.map i) hne ?_ hs ?_ x hx
  · rw [natDegree_map_of_leadingCoeff_ne_zero PowerSeries.constantCoeff hlF]
    exact natDegree_map_le
  have choose_lift (b : K) :
      ∃ z : PowerSeries K, PowerSeries.constantCoeff z = b ∧
        ((F.map PowerSeries.constantCoeff).eval b = 0 → F.eval z = 0) := by
    by_cases h : (F.map PowerSeries.constantCoeff).eval b = 0
    · obtain ⟨z,hz,hf⟩ := pl_hensel F hlF hs b h
      exact ⟨z,hz,fun _ => hf⟩
    · exact ⟨PowerSeries.C b, by simp, fun hb => (h hb).elim⟩
  choose f hf hg using choose_lift
  refine ⟨f, ?_, ?_⟩
  · intro b _ c _ he
    exact (hf b).symm.trans ((congrArg PowerSeries.constantCoeff he).trans (hf c))
  · intro b hb
    rw [pl_eval_map, hg b hb, map_zero]
end

section
open Polynomial
private theorem pl_one [IsAlgClosed K] (B : Label R K) (hl : LocalFacts B)
    (hs : Function.Surjective B.act) (σ : fixed B ≃+* fixed B) (hc : OverConstants B σ) :
    ∃ y, algebraMap (RatFunc K) (fixed B) y =
      σ (algebraMap (RatFunc K) (fixed B) RatFunc.X) := by
  have := pl_galois B
  let y := σ (algebraMap (RatFunc K) (fixed B) RatFunc.X)
  obtain ⟨P, hz, hsep, hd, he⟩ := pl_bidegree (K := K) σ hc
  rw [pl_field_degree B hs] at hd he
  obtain ⟨Q, hq, hb, hgood⟩ := pl_obstruction P hsep R.H.index hd he
  obtain ⟨a, ha, ι, g, hι, hx, hm, hf, hg⟩ := pl_select B hl Q hq hb
  obtain ⟨hlead, hsimp⟩ := hgood a ha
  have hfix (w : Deck R K) : g (w y.val) = w y.val := by
    apply hg
    let i := algebraMap (LaurentSeries K) (LocalSplit R (some a))
    let j := algebraMap (PowerSeries K) (LaurentSeries K)
    obtain ⟨z, h⟩ := pl_local a P hlead hsimp (i.comp j)
      (i.injective.comp (IsFractionRing.injective _ _)) _
      (pl_bridge B a ι w hι hx y P hz)
    exact ⟨j z, h⟩
  let e := MulEquiv.ofBijective B.act ⟨B.faithful, hs⟩
  have odd : ∃ q, Equiv.Perm.sign (e q) = -1 ∧ q y.val = y.val := by
    obtain ⟨d, hd, hsign⟩ := R.sign
    obtain ⟨q,rfl⟩ := hs d
    have hy : y.val ∈ IntermediateField.fixedField (R.H.comap B.act) := y.property
    rw [IntermediateField.mem_fixedField_iff] at hy
    refine ⟨q, hsign, ?_⟩
    exact hy q hd
  exact pl_rational B y (pl_fix R.lower e y.val odd g hm hf hfix)
end

/-- Part 4. Preservation of the rational subfield. -/
theorem preserveLine [IsAlgClosed K] (hp : ringChar K = p) (B : Label R K)
    (hl : LocalFacts B) (hs : Function.Surjective B.act) : Preserves B := by
  exact pl_extend (K := K) (F := fixed B) (pl_one B hl hs)

private theorem liftFixed (B : Label R K) (hs : Function.Surjective B.act)
    (σ : fixed B ≃+* fixed B)
    (hσ : ∀ x : RatFunc K, σ (algebraMap (RatFunc K) (fixed B) x) =
      algebraMap (RatFunc K) (fixed B) x) :
    ∃ g : Deck R K, B.act g ∈ Subgroup.normalizer (R.H : Set (Equiv.Perm (Fin R.n))) ∧
      ∀ x : fixed B, g x.val = (σ x).val := by
  let f : fixed B →ₐ[RatFunc K] Split R K := (fixed B).val.comp
    { σ.toRingHom with commutes' := hσ }
  let g := AlgEquiv.ofBijective (f.liftNormal (Split R K))
    (Algebra.IsAlgebraic.algHom_bijective _)
  have hg (x : fixed B) : g x.val = (σ x).val := by
    exact f.liftNormal_commutes (Split R K) x
  refine ⟨g, ?_, hg⟩
  have hf (z : Deck R K) : B.act z ∈ R.H ↔ ∀ x : fixed B, z x.val = x.val := by
    change z ∈ R.H.comap B.act ↔ _
    rw [← IntermediateField.fixingSubgroup_fixedField (R.H.comap B.act)]
    rfl
  rw [Subgroup.mem_normalizer_iff]
  intro h
  obtain ⟨z, rfl⟩ := hs h
  rw [← map_inv, ← map_mul, ← map_mul, hf, hf]
  have hgi (y : Split R K) : g⁻¹ (g y) = y := g.symm_apply_apply y
  constructor
  · intro hz y
    obtain ⟨x, rfl⟩ := σ.surjective y
    rw [← hg, AlgEquiv.mul_apply, hgi, AlgEquiv.mul_apply, hz]
  · intro hz x
    apply g.injective
    have h := hz (σ x)
    rw [← hg, AlgEquiv.mul_apply, hgi, AlgEquiv.mul_apply] at h
    exact h


open Polynomial in
private theorem rigidPolynomial {D : ℕ} (hD : 2 < D) (hd : (D : K) ≠ 0)
    (hcard : Set.ncard {a : K | a ^ D + a + 1 = 0} = D)
    {b c : K} (hb : b ≠ 0)
    (hz : ∀ a : K, a ^ D + a + 1 = 0 → (b*a+c)^D + (b*a+c) + 1 = 0) :
    b = 1 ∧ c = 0 := by
  classical
  let S := {a : K | a ^ D + a + 1 = 0}
  have hfin : S.Finite := Set.finite_of_ncard_ne_zero (by change S.ncard = D at hcard; omega)
  let A : K[X] := (X + C (c / b)) ^ D + C (b / b^D) * X + C ((c+1)/b^D)
  let H : K[X] := X ^ D + X + 1
  have hA : A.natDegree ≤ D := by
    unfold A
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · simp
      · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; omega)
    · simp
  have hH : H.natDegree ≤ D := by
    unfold H
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (by simp only [natDegree_X_pow, natDegree_X]; omega)) (by simp))
  have ha (i : ℕ) (hi : 1 < i) : A.coeff i = (c / b) ^ (D - i) * ↑(D.choose i) := by
    unfold A
    rw [coeff_add, coeff_add, coeff_C_mul, coeff_X, coeff_C,
      coeff_X_add_C_pow]
    simp only [show 1 ≠ i by omega, show i ≠ 0 by omega, if_false, mul_zero, add_zero]
  have hh (i : ℕ) (hi : 1 < i) : H.coeff i = if D = i then 1 else 0 := by
    simp [H, coeff_X_pow, coeff_X, coeff_one, show 1 ≠ i by omega,
      show i ≠ 0 by omega, eq_comm]
  have hlt : (A-H).natDegree < D := by
    have hle := (natDegree_sub_le A H).trans (max_le hA hH)
    refine lt_of_le_of_ne hle ?_
    intro e
    have hnz : A-H ≠ 0 := by intro h; rw [h, natDegree_zero] at e; omega
    apply leadingCoeff_ne_zero.mpr hnz
    change (A-H).coeff (A-H).natDegree = 0
    rw [e, coeff_sub, ha _ (by omega), hh _ (by omega)]
    simp
  have ev (x : K) : A.eval x * b ^ D = (b*x+c)^D + (b*x+c) + 1 := by
    have he : (x + c/b) * b = b*x+c := by rw [add_mul,div_mul_cancel₀ _ hb,mul_comm x b]
    simp only [A, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    rw [add_mul, add_mul, ← mul_pow, he]
    field_simp
    ring
  have heq : A = H := by
    apply sub_eq_zero.mp
    by_contra hn
    have hsub : S ⊆ (A-H).rootSet K := by
      intro x hx
      have h := hz x hx
      have ez := (mul_eq_zero.mp ((ev x).trans h)).resolve_right (pow_ne_zero _ hb)
      rw [mem_rootSet_of_ne hn]
      change x ^ D + x + 1 = 0 at hx
      simpa [A, H, hx] using ez
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (ncard_rootSet_le ..)
    exact (not_lt_of_ge hle) (by change S.ncard = D at hcard; rwa [hcard])
  have hc : c = 0 := by
    have h := ha (D-1) (by omega)
    have hchoose : D.choose (D-1) = D := by
      rw [← Nat.choose_symm (by omega : D-1 ≤ D), show D - (D-1) = 1 by omega,
        Nat.choose_one_right]
    rw [heq, hh _ (by omega), if_neg (by omega : D ≠ D-1),
      show D - (D-1) = 1 by omega, pow_one, hchoose] at h
    exact (div_eq_zero_iff.mp ((mul_eq_zero.mp h.symm).resolve_right hd)).resolve_right hb
  subst c
  rw [heq] at ev
  have hpow : b ^ D = 1 := by simpa [H, show D ≠ 0 by omega] using ev 0
  have h1 := ev 1
  simp only [H, eval_add, eval_one, eval_pow, eval_X, one_pow, mul_one, add_zero, hpow] at h1
  exact ⟨by linear_combination -h1, rfl⟩

private theorem largeD (R : Recipe p) : 2 < degreeD R := by
  have hn := R.lower
  have hi : 0 < R.H.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hh : 1 ≤ R.H.index ^ 2 := one_le_pow₀ hi
  have hl : 1 ≤ max 1 p := le_max_left _ _
  unfold degreeD
  calc
    2 < 1 + 2 * 1 * 5 * 1 := by decide
    _ ≤ _ := by gcongr

private theorem castD_pk015 (R : Recipe p) (hp : ringChar K = p) : (degreeD R : K) ≠ 0 := by
  have : CharP K p := by rw [← hp]; infer_instance
  by_cases h : p = 0
  · rw [Ne, CharP.cast_eq_zero_iff K p]
    intro he
    have he0 : 0 ∣ degreeD R := (congrArg (fun z => z ∣ degreeD R) h).mp he
    rw [zero_dvd_iff] at he0
    have := largeD R
    omega
  · unfold degreeD
    rw [max_eq_right (by omega : 1 ≤ p)]
    simp

open Polynomial in
private theorem degreeCover (R : Recipe p) (t : K) :
    (coverPoly R t).natDegree = R.n := by
  have hn := R.lower
  have hQ : (if ringChar K = 2 then X ^ 2 + X + 1 else X ^ 2 - 1 : K[X]).natDegree = 2 := by
    split
    · rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · simp
      · rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
    · rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  have hQ' : (if ringChar K = 2 then X ^ 2 + X + 1 else X ^ 2 - 1 : K[X]) ≠ 0 :=
    ne_zero_of_natDegree_gt (show 0 < (if ringChar K = 2 then X ^ 2 + X + 1
        else X ^ 2 - 1 : K[X]).natDegree by rw [hQ]; decide)
  unfold coverPoly
  rw [natDegree_sub_C, natDegree_mul (pow_ne_zero _ X_ne_zero) hQ', hQ, natDegree_X_pow]
  omega

open Polynomial in
private theorem irredCover (B : Label R K) (hs : Function.Surjective B.act) (i : Fin R.n) :
    Irreducible (coverPoly R (RatFunc.X : RatFunc K)) := by
  classical
  let m := minpoly (RatFunc K) (B.root i)
  have hi : IsIntegral (RatFunc K) (B.root i) := IsIntegral.of_finite _ _
  have hm : Irreducible m := minpoly.irreducible hi
  have hmem (j : Fin R.n) : B.root j ∈ m.rootSet (Split R K) := by
    obtain ⟨g, hg⟩ := hs (Equiv.swap i j)
    have he : g (B.root i) = B.root j := by rw [B.action, hg, Equiv.swap_apply_left]
    rw [mem_rootSet_of_ne hm.ne_zero, ← he, aeval_algHom_apply]
    simp [m]
  have hcard : R.n ≤ m.natDegree := by
    have hsub : Set.range B.root ⊆ m.rootSet (Split R K) := by
      rintro _ ⟨j, rfl⟩
      exact hmem j
    have h := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (ncard_rootSet_le ..)
    simpa [Set.ncard_range_of_injective B.distinct] using h
  have hdvd : m ∣ coverPoly R (RatFunc.X : RatFunc K) := minpoly.dvd _ _ (B.zero i)
  have hn := R.lower
  have he : Associated m (coverPoly R (RatFunc.X : RatFunc K)) :=
    by
      obtain ⟨q,hq⟩ := hdvd
      have h := degreeCover R (RatFunc.X : RatFunc K)
      rw [hq] at h
      have hq0 : q ≠ 0 := by
        intro hz
        rw [hz, mul_zero, natDegree_zero] at h
        omega
      rw [natDegree_mul hm.ne_zero hq0] at h
      have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
      have hnq : q.coeff 0 ≠ 0 := by
        intro hz
        rw [hz, map_zero] at hqC
        exact hq0 hqC
      have hu : IsUnit q := by rw [hqC]; exact (isUnit_iff_ne_zero.mpr hnq).map C
      exact ⟨hu.unit, by rw [hu.unit_spec, hq]⟩
  exact he.irreducible hm

open Polynomial in
private theorem twistSplits (B : Label R K) (hs : Function.Surjective B.act)
    (σ : fixed B ≃+* fixed B) (τ : RatFunc K ≃ₐ[K] RatFunc K)
    (hσ : ∀ x, σ (algebraMap (RatFunc K) (fixed B) x) =
      algebraMap (RatFunc K) (fixed B) (τ x)) :
    ((coverPoly R (RatFunc.X : RatFunc K)).map
      ((algebraMap (RatFunc K) (Split R K)).comp τ.toRingEquiv.toRingHom)).Splits := by
  obtain ⟨i, hfix⟩ := R.point
  let x : fixed B := ⟨B.root i, by
    rw [fixed, IntermediateField.mem_fixedField_iff]
    intro g hg
    rw [B.action, hfix _ hg]⟩
  let P := coverPoly R (RatFunc.X : RatFunc K)
  have hx : aeval x P = 0 := by
    apply (fixed B).val.injective
    have h : aeval ((fixed B).val x) P = 0 := B.zero i
    rw [aeval_algHom_apply] at h
    exact h.trans (map_zero _).symm
  have he : aeval (σ x).val (P.map τ.toRingEquiv.toRingHom) = 0 := by
    change aeval ((fixed B).val (σ x)) _ = _
    rw [aeval_algHom_apply, ← map_zero (fixed B).val]
    apply congrArg (fixed B).val
    have hhom : (algebraMap (RatFunc K) (fixed B)).comp τ.toRingEquiv.toRingHom =
        σ.toRingHom.comp (algebraMap (RatFunc K) (fixed B)) :=
      RingHom.ext fun y => (hσ y).symm
    rw [aeval_def, eval₂_map, hhom]
    have h := congrArg σ.toRingHom hx
    rw [aeval_def, hom_eval₂, map_zero] at h
    exact h
  have hm : Irreducible (P.map τ.toRingEquiv.toRingHom) := by
    let m := Polynomial.mapEquiv τ.toRingEquiv
    change Irreducible (m P)
    have hir : Irreducible P := irredCover B hs i
    refine ⟨fun h => hir.not_isUnit ?_, ?_⟩
    · simpa using h.map m.symm
    · intro a b h
      have hh : P = m.symm a * m.symm b := by
        simpa using congrArg m.symm h
      rcases hir.isUnit_or_isUnit hh with ha | hb
      · left
        simpa using ha.map m
      · right
        simpa using hb.map m
  rw [← map_map]
  have hi : IsIntegral (RatFunc K) (σ x).val := IsIntegral.of_finite _ _
  obtain ⟨q,hq⟩ := minpoly.dvd _ _ he
  have hu := (hm.isUnit_or_isUnit hq).resolve_left (minpoly.irreducible hi).not_isUnit
  have hdvd : P.map τ.toRingEquiv.toRingHom ∣ minpoly (RatFunc K) (σ x).val := by
    rw [hq]
    exact ⟨↑hu.unit⁻¹, by rw [mul_assoc, show q * ↑hu.unit⁻¹ = 1 from
      hu.unit.mul_inv, mul_one]⟩
  have hn : Normal (RatFunc K) (Split R K) := inferInstance
  have hsplit := hn.splits (σ x).val
  exact hsplit.of_dvd ((minpoly.monic hi).map _).ne_zero (Polynomial.map_dvd _ hdvd)


open Polynomial in
private theorem mapCover_pk015 (R : Recipe p) {L : Type u} [Field L] (e : K →+* L) (t : K) :
    (coverPoly R t).map e = coverPoly R (e t) := by
  have : CharP K (ringChar L) := by
    constructor
    intro n
    rw [← CharP.cast_eq_zero_iff L (ringChar L), ← map_natCast e n,
      ← map_zero e, e.injective.eq_iff]
  have hc : ringChar K = ringChar L := CharP.eq K (ringChar.charP K) this
  simp [coverPoly, branch, hc, apply_ite (Polynomial.map e)]

open Polynomial in
private theorem splitLift {F A : Type u} [Field F] [Field A]
    (P : F[X]) (e : F →+* A) (h : (P.map e).Splits) :
    ∃ f : P.SplittingField →+* A, ∀ x, f (algebraMap F _ x) = e x := by
  let : Algebra F A := e.toAlgebra
  let f := IsSplittingField.lift P.SplittingField P h
  exact ⟨f.toRingHom, fun x => f.commutes x⟩

private theorem semilinearBound {F E A : Type u} [Field F] [Field E] [Field A]
    [Algebra F E] [Algebra F A] [FiniteDimensional F E] [FiniteDimensional F A]
    (φ : F ≃+* F) (f : E →+* A)
    (hf : ∀ x, f (algebraMap F E x) = algebraMap F A (φ x)) :
    Module.finrank F E ≤ Module.finrank F A := by
  let v := Module.finBasis F E
  have hli : LinearIndependent F (fun i => f (v i)) := by
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    have he : ∑ i, (φ.symm (w i)) • v i = 0 := by
      apply f.injective
      simp only [map_sum, Algebra.smul_def, map_mul, hf, RingEquiv.apply_symm_apply, map_zero]
      simpa only [Algebra.smul_def] using hw
    have hi := Fintype.linearIndependent_iff.mp v.linearIndependent _ he i
    exact φ.symm.injective (hi.trans (map_zero φ.symm).symm)
  simpa using hli.fintype_card_le_finrank

open Polynomial in
private theorem compareLocal (B : Label R K) (hs : Function.Surjective B.act)
    (σ : fixed B ≃+* fixed B) (τ : RatFunc K ≃ₐ[K] RatFunc K)
    (hσ : ∀ x, σ (algebraMap (RatFunc K) (fixed B) x) =
      algebraMap (RatFunc K) (fixed B) (τ x))
    (a b : Option K) (e : RatFunc K →ₐ[K] LaurentSeries K)
    (φ : LaurentSeries K ≃+* LaurentSeries K)
    (ha : e RatFunc.X = parameter a)
    (hb : e (τ RatFunc.X) = φ (parameter b)) :
    localDegree R b ≤ localDegree R a := by
  let P := coverPoly R (RatFunc.X : RatFunc K)
  let j := algebraMap (LaurentSeries K) (LocalSplit R a)
  have he : (P.map (j.comp e.toRingHom)).Splits := by
    unfold P
    rw [← map_map, mapCover_pk015]
    change ((coverPoly R (e RatFunc.X)).map j).Splits
    rw [ha]
    exact SplittingField.splits _
  obtain ⟨f,hf⟩ := splitLift P _ he
  have ht := (twistSplits B hs σ τ hσ).map f
  rw [map_map, mapCover_pk015] at ht
  change (coverPoly R (f (algebraMap (RatFunc K) (Split R K) (τ RatFunc.X)))).Splits at ht
  rw [hf] at ht
  change (coverPoly R (j (e (τ RatFunc.X)))).Splits at ht
  rw [hb] at ht
  have hu : ((coverPoly R (parameter b)).map (j.comp φ.toRingHom)).Splits := by
    rw [mapCover_pk015]
    exact ht
  obtain ⟨l,hl⟩ := splitLift _ _ hu
  exact semilinearBound φ l hl


open IntermediateField RatFunc in
private theorem linearDegree (τ : RatFunc K ≃ₐ[K] RatFunc K) :
    (τ X).num.natDegree ≤ 1 ∧ (τ X).denom.natDegree ≤ 1 := by
  let f := τ (X : RatFunc K)
  have ht : Transcendental K f := by
    apply transcendental_iff_injective.mpr
    intro a b he
    apply transcendental_iff_injective.mp (transcendental_X (K := K))
    apply τ.toAlgHom.injective
    change Polynomial.aeval (τ.toAlgHom X) a = Polynomial.aeval (τ.toAlgHom X) b at he
    rwa [Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply] at he
  have htop : K⟮f⟯ = ⊤ := by
    have h : (⊤ : IntermediateField K (RatFunc K)).map τ.toAlgHom = ⊤ := by
      ext y
      simp only [mem_map, mem_top, true_and]
      exact iff_true_intro (τ.surjective y)
    conv_lhs at h => rw [← adjoin_X]
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h
    exact h
  let x : K⟮f⟯ := ⟨X, by rw [htop]; exact mem_top⟩
  have hnc : ¬∃ c, f = C c := by
    rintro ⟨a,h⟩
    apply ht
    rw [h]
    exact isAlgebraic_algebraMap (A := RatFunc K) a
  have aux {P : Polynomial K⟮f⟯} (hir : Irreducible P)
      (hd : P.natDegree = max f.num.natDegree f.denom.natDegree)
      (he : Polynomial.aeval (X : RatFunc K) P = 0) :
      f.num.natDegree ≤ 1 ∧ f.denom.natDegree ≤ 1 := by
    have hx : Polynomial.IsRoot P x := by
      apply (K⟮f⟯).val.injective
      rw [map_zero]
      change (K⟮f⟯).val.toRingHom (Polynomial.eval x P) = 0
      rw [← Polynomial.eval₂_at_apply]
      exact he
    obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr hx
    have hu := (hir.isUnit_or_isUnit hq).resolve_left (Polynomial.irreducible_X_sub_C x).not_isUnit
    have hz : q.natDegree = 0 := by
      have hv : q * ↑hu.unit⁻¹ = 1 := hu.unit.mul_inv
      have hw := congrArg Polynomial.natDegree hv
      rw [Polynomial.natDegree_mul hu.ne_zero (Units.ne_zero _), Polynomial.natDegree_one] at hw
      omega
    rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hu.ne_zero,
      Polynomial.natDegree_X_sub_C, hz, add_zero] at hd
    exact max_le_iff.mp hd.ge
  exact aux (irreducible_minpolyX f hnc) (natDegree_minpolyX f) (minpolyX_aeval_X f)

open RatFunc in
private theorem mobius (τ : RatFunc K ≃ₐ[K] RatFunc K)
    (hdeg : (τ X).num.natDegree ≤ 1 ∧ (τ X).denom.natDegree ≤ 1) :
    (∃ b c : K, b ≠ 0 ∧ τ X = C b * X + C c) ∨
    (∃ a b c : K, b ≠ 0 ∧ τ X = C b / (X - C a) + C c) := by
  have hnc (z : K) : τ X ≠ C z := by
    intro h
    have hx : X = C z := τ.injective (h.trans (τ.commutes z).symm)
    have ht : Transcendental K (X : RatFunc K) := transcendental_X
    rw [hx] at ht
    exact ht (isAlgebraic_algebraMap (A := RatFunc K) z)
  have lin (P : Polynomial K) (hp : P.natDegree ≤ 1) :
      ∃ x y : K, algebraMap (Polynomial K) (RatFunc K) P = C x * X + C y := by
    refine ⟨P.coeff 1, P.coeff 0, ?_⟩
    have he : P = Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) := by
      ext i
      rcases i with _ | (_ | i)
      · simp
      · simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    conv_lhs => rw [he]
    rw [map_add, map_mul]
    rfl
  obtain ⟨A,B,h1⟩ := lin _ hdeg.1
  obtain ⟨U,V,h2⟩ := lin _ hdeg.2
  have h := num_div_denom (τ X)
  rw [h1,h2] at h
  have ht : C U * X + C V ≠ 0 := by
    intro h0
    rw [h0,div_zero] at h
    exact hnc 0 (by rw [map_zero, h])
  by_cases hu : U = 0
  · left
    simp only [hu,map_zero,zero_mul,zero_add] at h ht
    have he : τ X = C (A/V) * X + C (B/V) := by
      rw [← h, map_div₀, map_div₀]
      ring
    refine ⟨_,_,?_,he⟩
    intro hz
    rw [hz, map_zero, zero_mul, zero_add] at he
    exact hnc _ he
  right
  have hU : C U ≠ 0 := fun h0 => hu (C.injective (h0.trans (map_zero C).symm))
  have he : τ X = C ((B - A*V/U)/U) / (X - C (-V/U)) + C (A/U) := by
    have hh : X - C (-V/U) = (C U * X + C V) / C U := by
      rw [map_div₀, map_neg]
      field_simp
      ring
    rw [← h, hh, map_div₀, map_sub, map_div₀, map_mul, map_div₀]
    generalize hx : C U * X + C V = d at ht ⊢
    field_simp
    rw [← hx]
    ring
  refine ⟨_,_,_,?_,he⟩
  intro hz
  rw [hz, map_zero, zero_div, zero_add] at he
  exact hnc _ he

open PowerSeries in
private theorem coordHom {b : K} (hb : b ≠ 0) (c : K) :
    ∃ f : PowerSeries K →ₐ[K] PowerSeries K, f X * (C b + C c * X) = X := by
  let d : PowerSeries K := C b + C c * X
  have hd : constantCoeff d ≠ 0 := by simp [d,hb]
  have ht : HasSubst (X * d⁻¹) := by
    change IsNilpotent (constantCoeff (X * d⁻¹))
    simp
  refine ⟨substAlgHom ht, ?_⟩
  rw [PowerSeries.substAlgHom_X]
  change X * d⁻¹ * d = _
  rw [mul_assoc, PowerSeries.inv_mul_cancel d hd, mul_one]

open PowerSeries in
private theorem seriesExt (l : PowerSeries K →ₐ[K] PowerSeries K) (hl : l X = X) :
    l = AlgHom.id K (PowerSeries K) := by
  have hc (z : K) : l (C z) = C z := l.commutes z
  have step (s : PowerSeries K) : ∃ a : K, ∃ t : PowerSeries K, s = C a + X*t := by
    refine ⟨coeff 0 s, mk (fun i => coeff (i+1) s), ?_⟩
    ext i
    cases i <;> simp
  apply AlgHom.ext
  intro s
  change l s = s
  ext n
  induction n generalizing s with
  | zero =>
    obtain ⟨a,t,rfl⟩ := step s
    rw [map_add, hc, map_mul, hl]
    simp
  | succ n ih =>
    obtain ⟨a,t,rfl⟩ := step s
    rw [map_add, hc, map_mul, hl]
    simp [ih t]

open PowerSeries in
private theorem coordInv {b c : K} (hb : b ≠ 0)
    (f g : PowerSeries K →ₐ[K] PowerSeries K)
    (hf : f X * (C b + C c * X) = X)
    (hg : g X * (C b⁻¹ + C (-c/b) * X) = X) : g.comp f = AlgHom.id _ _ := by
  have h1 : (C b + C c * g X) * (C b⁻¹ + C (-c/b) * X) = 1 := by
    rw [add_mul, mul_assoc, hg, mul_add, ← map_mul, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ hb, show b * (-c/b) = -c by field_simp, map_one, map_neg]
    ring
  have h2 := congrArg g hf
  have hgc (z : K) : g (C z) = C z := g.commutes z
  simp only [map_mul, map_add, hgc] at h2
  apply seriesExt
  change g (f X) = X
  rw [← one_mul (g (f X)), ← h1]
  linear_combination (C b⁻¹ + C (-c/b) * X) * h2 + hg

open PowerSeries in
private theorem changeParam {b : K} (hb : b ≠ 0) (c : K) :
    let u := HahnSeries.single (1 : ℤ) (1 : K)
    let j := algebraMap K (LaurentSeries K)
    ∃ φ : LaurentSeries K ≃+* LaurentSeries K,
      φ u = u / (j b + j c * u) ∧ ∀ x, φ (j x) = j x := by
  dsimp only
  obtain ⟨f,hf⟩ := coordHom hb c
  obtain ⟨g,hg⟩ := coordHom (inv_ne_zero hb) (-c/b)
  have h1 := coordInv hb f g hf hg
  have h2 := coordInv (b := b⁻¹) (c := -c/b) (inv_ne_zero hb) g f hg
    (by rw [inv_inv, show -(-c/b) / b⁻¹ = c by field_simp]; exact hf)
  let e := AlgEquiv.ofAlgHom f g h2 h1
  let φ : LaurentSeries K ≃+* LaurentSeries K :=
    IsFractionRing.ringEquivOfRingEquiv e.toRingEquiv
  let k := algebraMap (PowerSeries K) (LaurentSeries K)
  have hφ (x) : φ (k x) = k (f x) := by
    exact IsFractionRing.ringEquivOfRingEquiv_algebraMap
      (K := LaurentSeries K) (L := LaurentSeries K) e.toRingEquiv x
  have hC (x : K) : k (C x) = algebraMap K (LaurentSeries K) x :=
    (PowerSeries.coe_C x).trans (LaurentSeries.algebraMap_apply K x).symm
  have hX : k X = HahnSeries.single (1 : ℤ) (1 : K) := by
    exact PowerSeries.coe_X
  refine ⟨φ, ?_, fun x => ?_⟩
  · rw [← hX, hφ, ← hC, ← hC, ← map_mul, ← map_add]
    have hnz : (C b + C c * X : PowerSeries K) ≠ 0 := by
      intro h
      have hh := congrArg constantCoeff h
      simp [hb] at hh
    have hk : Function.Injective k := IsFractionRing.injective _ _
    apply (eq_div_iff (show k (C b + C c * X) ≠ 0 from
      fun h => hnz (hk (h.trans (map_zero k).symm)))).mpr
    rw [← map_mul, hf]
  · rw [← hC, hφ, show f (C x) = C x from f.commutes x]

private theorem atFinite (a : K) :
    ∃ e : RatFunc K →ₐ[K] LaurentSeries K, e RatFunc.X = parameter (some a) := by
  let u : LaurentSeries K := HahnSeries.single (1 : ℤ) (1 : K)
  let k := algebraMap (PowerSeries K) (LaurentSeries K)
  let j := algebraMap (Polynomial K) (PowerSeries K)
  have hj : Function.Injective j := by
    intro P Q h
    change (P : PowerSeries K) = (Q : PowerSeries K) at h
    ext n
    simpa using congrArg (PowerSeries.coeff n) h
  have hk : Function.Injective k := IsFractionRing.injective _ _
  have hx : k (j Polynomial.X) = u := by
    change k ((Polynomial.X : Polynomial K) : PowerSeries K) = _
    have hh : ((Polynomial.X : Polynomial K) : PowerSeries K) = PowerSeries.X := by simp
    rw [hh]
    exact PowerSeries.coe_X
  have hC (c : K) : k (j (Polynomial.C c)) = algebraMap K (LaurentSeries K) c := by
    change k ((Polynomial.C c : Polynomial K) : PowerSeries K) = _
    have hh : ((Polynomial.C c : Polynomial K) : PowerSeries K) = PowerSeries.C c := by simp
    rw [hh]
    exact (PowerSeries.coe_C c).trans (LaurentSeries.algebraMap_apply K c).symm
  have ht : Transcendental K u := by
    have heval (P : Polynomial K) : Polynomial.aeval u P = k (j P) := by
      induction P using Polynomial.induction_on' with
      | add P Q hP hQ => rw [map_add, hP, hQ, map_add, map_add]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hx, hC]
    apply transcendental_iff_injective.mpr
    intro P Q h
    rw [heval, heval] at h
    exact hj (hk h)
  have he : Transcendental K (parameter (some a)) := by
    change Transcendental K (algebraMap K (LaurentSeries K) a + u)
    intro h
    apply ht
    simpa only [add_sub_cancel_left] using
      h.sub (isAlgebraic_algebraMap (A := LaurentSeries K) a)
  let f := Polynomial.aeval (R := K) (parameter (some a))
  have hi : Function.Injective f := transcendental_iff_injective.mp he
  have hf : nonZeroDivisors (Polynomial K) ≤
      Submonoid.comap f (nonZeroDivisors (LaurentSeries K)) := by
    intro x hx
    exact mem_nonZeroDivisors_iff_ne_zero.mpr
      (fun h => (mem_nonZeroDivisors_iff_ne_zero.mp hx) (hi (h.trans (map_zero f).symm)))
  refine ⟨RatFunc.liftAlgHom f hf, (RatFunc.liftAlgHom_apply f hf RatFunc.X).trans ?_⟩
  rw [RatFunc.num_X, RatFunc.denom_X, map_one, div_one]
  exact Polynomial.aeval_X _

private theorem localFinite (B : Label R K) (hl : LocalFacts B) (a : K) :
    localDegree R (some a) < R.n := by
  have hn := R.lower
  by_cases ha : branch R a = 0
  · rw [(hl.zeros a ha).1]; omega
  · have := hl.others a ha
    omega

private theorem tauTrivial (hp : ringChar K = p) (B : Label R K)
    (hl : LocalFacts B) (hs : Function.Surjective B.act)
    (σ : fixed B ≃+* fixed B) (τ : RatFunc K ≃ₐ[K] RatFunc K)
    (hσ : ∀ x, σ (algebraMap (RatFunc K) (fixed B) x) =
      algebraMap (RatFunc K) (fixed B) (τ x)) :
    τ.toAlgHom = AlgHom.id K (RatFunc K) := by
  let u : LaurentSeries K := HahnSeries.single (1 : ℤ) (1 : K)
  let j := algebraMap K (LaurentSeries K)
  rcases mobius τ (linearDegree τ) with ⟨b,c,hb,he⟩ | ⟨a,b,c,hb,he⟩
  · have hz (x : K) (hx : branch R x = 0) : branch R (b⁻¹*x + (-c/b)) = 0 := by
      let a := b⁻¹*x + (-c/b)
      have ha : b*a+c = x := by unfold a; field_simp; ring
      obtain ⟨e,hea⟩ := atFinite a
      obtain ⟨φ,hφ,hj⟩ := changeParam (inv_ne_zero hb) (0 : K)
      have hφu : φ u = j b * u := by
        rw [show φ u = u / (j b⁻¹ + j 0 * u) from hφ, map_inv₀, map_zero, zero_mul,
          add_zero, div_inv_eq_mul, mul_comm]
      have hh : e (τ RatFunc.X) = φ (parameter (some (b*a+c))) := by
        rw [he,map_add,map_mul,hea, show e (RatFunc.C b) = j b from e.commutes b,
          show e (RatFunc.C c) = j c from e.commutes c]
        change j b * (j a + u) + j c = φ (j (b*a+c) + u)
        change ∀ z, φ (j z) = j z at hj
        rw [map_add φ, hj (b*a+c), hφu, map_add j (b*a) c, map_mul j b a]
        ring
      have hle := compareLocal B hs σ τ hσ _ _ e φ hea hh
      rw [ha, (hl.zeros x hx).1] at hle
      by_contra h
      have := hl.others a h
      have hn := R.lower
      omega
    obtain ⟨h1,h0⟩ := rigidPolynomial (largeD R) (castD_pk015 R hp) hl.many (inv_ne_zero hb) hz
    have hbone : b = 1 := inv_eq_one.mp h1
    have hcz : c = 0 := by simpa [hbone] using h0
    subst b
    subst c
    have hX : τ RatFunc.X = RatFunc.X := by simpa using he
    have hpoly (P : Polynomial K) :
        τ (algebraMap (Polynomial K) (RatFunc K) P) =
          algebraMap (Polynomial K) (RatFunc K) P := by
      induction P using Polynomial.induction_on' with
      | add P Q hP hQ => rw [map_add, map_add, hP, hQ]
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
        change τ (RatFunc.C a) * τ RatFunc.X ^ n = RatFunc.C a * RatFunc.X ^ n
        rw [hX, show τ (RatFunc.C a) = RatFunc.C a from τ.commutes a]
    apply AlgHom.ext
    intro y
    change τ y = y
    rw [← RatFunc.num_div_denom y, map_div₀, hpoly, hpoly]
  · obtain ⟨e,hea⟩ := atFinite a
    obtain ⟨φ,hφ,_⟩ := changeParam hb c
    have hh : e (τ RatFunc.X) = φ (parameter none) := by
      rw [he,map_add,map_div₀,map_sub,hea, show e (RatFunc.C b) = j b from e.commutes b,
        show e (RatFunc.C c) = j c from e.commutes c,
        show e (RatFunc.C a) = j a from e.commutes a]
      change j b / (j a + u - j a) + j c = φ u⁻¹
      rw [add_sub_cancel_left, map_inv₀, show φ u = u / (j b + j c * u) from hφ,
        inv_div, add_div, mul_div_cancel_right₀ _ (show u ≠ 0 by simp [u])]
    have hle := compareLocal B hs σ τ hσ _ _ e φ hea hh
    rw [hl.infinity] at hle
    exact False.elim ((localFinite B hl a).not_ge hle)


/-- Part 5. The line action and lifting to the normalizer. -/
theorem liftToDeck [IsAlgClosed K] (hp : ringChar K = p) (B : Label R K)
    (hl : LocalFacts B) (hs : Function.Surjective B.act) (ht : Preserves B) :
    Lifts B := by
  intro σ hc
  obtain ⟨τ, hσ⟩ := ht σ hc
  have he := tauTrivial hp B hl hs σ τ hσ
  apply liftFixed B hs σ
  intro x
  rw [hσ, show τ x = x from DFunLike.congr_fun he x]

/- Proof of part 6. Read the final applications in descendCurve for the
main reductions. dcWithConstruction handles the automorphism group and
field descent. dcLineConstruction builds the pointed model by relative
normalization. dcReduceLine separates the projective line from smoothness
of the normalization. dcSmoothResult supplies the needed commutative
algebra over a perfect field. All auxiliary declarations are private. -/
private theorem dcFactor {N : Type*} [Group N] {G : Type*} [Group G]
    {D : Type*} [Group D] (q : N →* G) (hq : Function.Surjective q)
    (ρ : N →* D) (hk : ∀ x, q x = 1 ↔ ρ x = 1) :
    ∃ i : G →* D, Function.Injective i ∧ ∀ x, i (q x) = ρ x := by
  choose s hs using hq
  have eq (x y : N) : q x = q y ↔ ρ x = ρ y := by
    simpa only [map_mul, map_inv, mul_inv_eq_one] using hk (x * y⁻¹)
  let i : G →* D :=
    { toFun := fun g => ρ (s g)
      map_one' := (hk _).mp (hs 1)
      map_mul' := by
        intro g h
        rw [← map_mul]
        exact (eq _ _).mp (by rw [hs, map_mul, hs, hs]) }
  refine ⟨i, ?_, fun x => (eq _ _).mp (hs (q x))⟩
  intro g h he
  exact (hs g).symm.trans (((eq (s g) (s h)).mpr he).trans (hs h))

private theorem dcNormal (B : Label R K) (g : Deck R K)
    (hn : B.act g ∈ Subgroup.normalizer (R.H : Set (Equiv.Perm (Fin R.n)))) :
    g ∈ Subgroup.normalizer (R.H.comap B.act : Set (Deck R K)) := by
  rw [Subgroup.mem_normalizer_iff] at hn ⊢
  intro h
  simpa only [SetLike.mem_coe, Subgroup.mem_comap, map_mul, map_inv] using hn (B.act h)

private theorem dcFixes {L E : Type*} [Field L] [Field E] [Algebra L E]
    (H : Subgroup (E ≃ₐ[L] E)) (g : E ≃ₐ[L] E)
    (hn : g ∈ Subgroup.normalizer (H : Set (E ≃ₐ[L] E)))
    {x : E} (hx : x ∈ IntermediateField.fixedField H) :
    g x ∈ IntermediateField.fixedField H := by
  rw [IntermediateField.mem_fixedField_iff] at hx ⊢
  intro h hh
  have hm := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hn) h).mp hh
  have he := hx _ hm
  rw [inv_inv] at he
  change g.symm (h (g x)) = x at he
  exact g.symm.injective (he.trans (g.symm_apply_apply x).symm)

private noncomputable def dcRestrict {L E : Type*} [Field L] [Field E] [Algebra L E]
    (H : Subgroup (E ≃ₐ[L] E)) (g : E ≃ₐ[L] E)
    (hn : g ∈ Subgroup.normalizer (H : Set (E ≃ₐ[L] E))) :
    IntermediateField.fixedField H ≃+* IntermediateField.fixedField H where
  toFun x := ⟨g x.val, dcFixes H g hn x.property⟩
  invFun x := ⟨g⁻¹ x.val, dcFixes H g⁻¹ (Subgroup.inv_mem _ hn) x.property⟩
  left_inv x := Subtype.ext (g.symm_apply_apply x.val)
  right_inv x := Subtype.ext (g.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add g x.val y.val)
  map_mul' x y := Subtype.ext (map_mul g x.val y.val)

private theorem dcRestriction (B : Label R K) (hs : Function.Surjective B.act) :
    ∃ ρ : Subgroup.normalizer (R.H : Set (Equiv.Perm (Fin R.n))) →*
        (fixed B ≃+* fixed B),
      (∀ a, ρ a = 1 ↔ a.val ∈ R.H) ∧
      ∀ (a : Subgroup.normalizer (R.H : Set (Equiv.Perm (Fin R.n)))) (g : Deck R K), B.act g = a.val →
        ∀ x : fixed B, (ρ a x).val = g x.val := by
  let e := MulEquiv.ofBijective B.act ⟨B.faithful, hs⟩
  let N := Subgroup.normalizer (R.H : Set (Equiv.Perm (Fin R.n)))
  have norm (a : N) : e.symm a.val ∈
      Subgroup.normalizer (R.H.comap B.act : Set (Deck R K)) := by
    apply dcNormal
    change e (e.symm a.val) ∈ N
    rw [e.apply_symm_apply]
    exact a.property
  let ρ : N →* (fixed B ≃+* fixed B) :=
    { toFun := fun a => dcRestrict _ (e.symm a.val) (norm a)
      map_one' := by
        apply RingEquiv.ext
        intro x
        apply Subtype.ext
        change e.symm 1 x.val = x.val
        rw [map_one]
        rfl
      map_mul' := by
        intro a b
        apply RingEquiv.ext
        intro x
        apply Subtype.ext
        change e.symm (a.val * b.val) x.val = e.symm a.val (e.symm b.val x.val)
        rw [map_mul]
        rfl }
  refine ⟨ρ, fun a => ?_, ?_⟩
  · change ρ a = 1 ↔ a.val ∈ R.H
    rw [← e.apply_symm_apply a.val]
    change ρ a = 1 ↔ e.symm a.val ∈ R.H.comap B.act
    rw [← IntermediateField.fixingSubgroup_fixedField (R.H.comap B.act)]
    constructor
    · intro he
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      exact congrArg Subtype.val (RingEquiv.congr_fun he ⟨x, hx⟩)
    · intro hx
      rw [IntermediateField.mem_fixingSubgroup_iff] at hx
      exact RingEquiv.ext (fun x => Subtype.ext (hx x.val x.property))
  · intro a g he x
    change e g = a.val at he
    change e.symm a.val x.val = g x.val
    rw [← he, e.symm_apply_apply]

private theorem dcFieldGroup {G : Type u} [Group G] (hq : Realizes R G)
    (B : Label R K) (hs : Function.Surjective B.act) (hl : Lifts B) :
    ∃ i : G →* (fixed B ≃+* fixed B), Function.Injective i ∧
      (∀ σ : fixed B ≃+* fixed B, OverConstants B σ ↔ ∃ a, i a = σ) ∧
      ∀ a, ∃ g : Deck R K, B.act g ∈ Subgroup.normalizer
        (R.H : Set (Equiv.Perm (Fin R.n))) ∧
        ∀ x : fixed B, (i a x).val = g x.val := by
  obtain ⟨q, hq, hk⟩ := hq
  obtain ⟨ρ, he, ha⟩ := dcRestriction B hs
  obtain ⟨i, hi, eq⟩ := dcFactor q hq ρ (fun x => (hk x).trans (he x).symm)
  have acts (a : G) : ∃ g : Deck R K, B.act g ∈ Subgroup.normalizer
      (R.H : Set (Equiv.Perm (Fin R.n))) ∧
      ∀ x : fixed B, (i a x).val = g x.val := by
    obtain ⟨x, rfl⟩ := hq a
    obtain ⟨g, hg⟩ := hs x.val
    rw [eq]
    exact ⟨g, by rw [hg]; exact x.property, ha x g hg⟩
  refine ⟨i, hi, fun σ => ⟨fun h => ?_, ?_⟩, acts⟩
  · obtain ⟨g, hn, hg⟩ := hl σ h
    let x : Subgroup.normalizer (R.H : Set (Equiv.Perm (Fin R.n))) := ⟨B.act g, hn⟩
    refine ⟨q x, ?_⟩
    rw [eq]
    exact RingEquiv.ext fun y => Subtype.ext ((ha x g rfl y).trans (hg y))
  · rintro ⟨a, rfl⟩ c
    obtain ⟨g, _, hg⟩ := acts a
    apply Subtype.ext
    rw [hg]
    exact g.commutes (algebraMap K (RatFunc K) c)

private theorem dcAutomorphisms {G : Type*} [Group G]
    {D : Type*} [Group D] {T : Type*} [Group T] {S : Type*} [Group S]
    (P : D → T) (hP : Function.Injective P)
    (act : T →* S) (ha : Function.Injective act)
    (i : G →* S) (hi : Function.Injective i)
    (lift : ∀ g, ∃ a, act (P a) = i g)
    (full : ∀ b, ∃ g, i g = act b)
    (hcomp : ∀ a b, P (a * b) = P a * P b) :
    ∃ j : G →* D, Function.Bijective (fun g => P (j g)) := by
  choose j hj using lift
  have inj := ha.comp hP
  have mul (a b) : j (a * b) = j a * j b := by
    apply inj
    simp only [Function.comp_apply, hcomp, map_mul, hj]
  let f : G →* D :=
    { toFun := j
      map_one' := by
        have t := mul 1 1
        rw [one_mul] at t
        calc
          j 1 = (j 1)⁻¹ * (j 1 * j 1) := by group
          _ = (j 1)⁻¹ * j 1 := by rw [← t]
          _ = 1 := inv_mul_cancel _
      map_mul' := mul }
  refine ⟨f, ?_, ?_⟩
  · intro a b h
    exact hi ((hj a).symm.trans ((congrArg act h).trans (hj b)))
  · intro b
    obtain ⟨g, hg⟩ := full b
    exact ⟨g, ha ((hj g).trans hg)⟩

open CategoryTheory.Limits in
private theorem dcPullbackInj {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
    [Epi (pullback.fst f g)] :
    Function.Injective (fun a : Aut (Over.mk f) => (Over.pullback g).mapIso a) := by
  intro a b he
  apply Iso.ext
  ext1
  apply (cancel_epi (pullback.fst f g)).mp
  have h := congrArg (fun x : Aut ((Over.pullback g).obj (Over.mk f)) => x.hom.left) he
  change ((Over.pullback g).map a.hom).left = ((Over.pullback g).map b.hom).left at h
  have proj (c : Aut (Over.mk f)) :
      ((Over.pullback g).map c.hom).left ≫ pullback.fst f g =
        pullback.fst f g ≫ c.hom.left := by
    have e := Over.pullback_map_left g (Over.mk f) (k := c.hom)
    exact (congrArg (fun m => m ≫ pullback.fst (Over.mk f).hom g) e).trans
      (pullback.lift_fst _ _ _)
  exact (proj a).symm.trans
    ((congrArg (fun m => m ≫ pullback.fst f g) h).trans (proj b))

private theorem dcPullbackMul {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
    (a b : Aut (Over.mk f)) :
    (Over.pullback g).mapIso (a * b) =
      (Over.pullback g).mapAut (Over.mk f) a * (Over.pullback g).mapAut (Over.mk f) b :=
  map_mul ((Over.pullback g).mapAut (Over.mk f)) a b

private def dcModel (k : Type u) [Field k] {G : Type u} [Group G]
    (F : Type u) [Field F] [Algebra (RatFunc (AlgebraicClosure k)) F]
    (i : G →* (F ≃+* F)) : Prop :=
  let base := Spec (CommRingCat.of k)
  let extension := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  ∃ (C : Scheme.{u}) (f : C ⟶ base),
    Smooth f ∧ IsProper f ∧ GeometricallyIntegral f ∧
      topologicalKrullDim C = 1 ∧
      Epi (Limits.pullback.fst f extension) ∧
      ∃ act : Aut ((Over.pullback extension).obj (Over.mk f)) →* (F ≃+* F),
        Function.Injective act ∧
        (∀ b (c : AlgebraicClosure k), act b
          (algebraMap (RatFunc (AlgebraicClosure k)) F
            (algebraMap (AlgebraicClosure k) (RatFunc (AlgebraicClosure k)) c)) =
          algebraMap (RatFunc (AlgebraicClosure k)) F
            (algebraMap (AlgebraicClosure k) (RatFunc (AlgebraicClosure k)) c)) ∧
        ∀ a : G, ∃ t : Aut (Over.mk f), act ((Over.pullback extension).mapIso t) = i a

private theorem dcFinish (k : Type u) [Field k] (G : Type u) [Group G] [Finite G]
    (A : Recipe (ringChar k)) (hq : Realizes A G)
    (hgeo : ∀ (L : Type u) [Field L] [IsAlgClosed L], ringChar L = ringChar k →
      ∃ B : Label A L, Function.Surjective B.act ∧ Lifts B)
    (model : ∀ (B : Label A (AlgebraicClosure k)), Function.Surjective B.act →
      Lifts B → ∀ i : G →* (fixed B ≃+* fixed B), Function.Injective i →
      (∀ a, ∃ g : Deck A (AlgebraicClosure k), B.act g ∈ Subgroup.normalizer
        (A.H : Set (Equiv.Perm (Fin A.n))) ∧
        ∀ x : fixed B, (i a x).val = g x.val) → dcModel k (fixed B) i) :
    let base := Spec (CommRingCat.of k)
    let extension := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
    ∃ (C : Scheme.{u}) (f : C ⟶ base),
      Smooth f ∧ IsProper f ∧ GeometricallyIntegral f ∧
        topologicalKrullDim C = 1 ∧
        Function.Injective (fun a : Aut (Over.mk f) => (Over.pullback extension).mapIso a) ∧
        ∃ i : G →* Aut (Over.mk f),
          Function.Bijective (fun g => (Over.pullback extension).mapIso (i g)) := by
  let bc := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  have hchar : ringChar (AlgebraicClosure k) = ringChar k := by
    let : CharP k (ringChar k) := ringChar.charP k
    let : CharP (AlgebraicClosure k) (ringChar (AlgebraicClosure k)) := ringChar.charP _
    have h (n : ℕ) : ringChar (AlgebraicClosure k) ∣ n ↔ ringChar k ∣ n := by
      rw [← CharP.cast_eq_zero_iff (AlgebraicClosure k) (ringChar (AlgebraicClosure k)),
        ← CharP.cast_eq_zero_iff k (ringChar k)]
      let j := algebraMap k (AlgebraicClosure k)
      rw [← map_natCast j, ← map_zero j, j.injective.eq_iff]
    exact Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl)
  obtain ⟨B, hs, hl⟩ := hgeo (AlgebraicClosure k) hchar
  obtain ⟨i, hi, him, hdeck⟩ := dcFieldGroup hq B hs hl
  have hm := model B hs hl i hi hdeck
  obtain ⟨C, f, hsm, hpr, hgi, hdim, hepi, act, ha, hc, lift⟩ := hm
  let : Epi (Limits.pullback.fst f bc) := hepi
  have hP := dcPullbackInj f bc
  refine ⟨C, f, hsm, hpr, hgi, hdim, hP, ?_⟩
  exact dcAutomorphisms (T := Aut ((Over.pullback bc).obj (Over.mk f)))
    (fun a : Aut (Over.mk f) => (Over.pullback bc).mapIso a)
    hP act ha i hi lift (fun b => (him _).mp (hc b)) (dcPullbackMul f bc)

private theorem dcDegree (A : Recipe p) {L : Type u} [Field L] (t : L) :
    (coverPoly A t).natDegree = A.n := by
  have hd : (if ringChar L = 2 then (Polynomial.X : Polynomial L) ^ 2 +
      Polynomial.X + 1 else Polynomial.X ^ 2 - 1).natDegree = 2 := by
    split
    · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt,
          Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · simp
      · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
    · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  unfold coverPoly
  rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_mul,
    Polynomial.natDegree_X_pow, hd, Nat.sub_add_cancel (by have := A.lower; omega)]
  · exact pow_ne_zero _ Polynomial.X_ne_zero
  · intro h
    rw [h, Polynomial.natDegree_zero] at hd
    omega

private theorem dcChar {L M : Type*} [Field L] [Field M] (j : L →+* M) :
    ringChar M = ringChar L := by
  let : CharP L (ringChar L) := ringChar.charP L
  let : CharP M (ringChar M) := ringChar.charP M
  have h (n : ℕ) : ringChar M ∣ n ↔ ringChar L ∣ n := by
    rw [← CharP.cast_eq_zero_iff M (ringChar M), ← CharP.cast_eq_zero_iff L (ringChar L)]
    rw [← map_natCast j, ← map_zero j, j.injective.eq_iff]
  exact Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl)

private theorem dcMapPoly (A : Recipe p) {L M : Type u} [Field L] [Field M]
    (j : L →+* M) (t : L) : (coverPoly A t).map j = coverPoly A (j t) := by
  unfold coverPoly branch
  rw [dcChar j]
  split <;> simp

section DescendFields

variable {T : Type u} [Field T] [Algebra T (Split R K)]

private theorem dcSmallAction (B : Label R K)
    (hT : ∀ z : T, ∃ y, algebraMap T (Split R K) z = algebraMap (RatFunc K) (Split R K) y)
    (D : IntermediateField T (Split R K)) (hD : D = IntermediateField.adjoin T (Set.range B.root)) :
    ∃ r : Deck R K →* (D ≃ₐ[T] D), Function.Injective r ∧
      ∀ (g : Deck R K) (x : D), (r g x).val = g x.val := by
  have fixes (g : Deck R K) (t : T) : g (algebraMap T (Split R K) t) =
      algebraMap T (Split R K) t := by
    obtain ⟨y, hy⟩ := hT t
    rw [hy, g.commutes]
  have stable (g : Deck R K) {x : Split R K} (hx : x ∈ D) : g x ∈ D := by
    let σ : Split R K →ₐ[T] Split R K :=
      { g.toRingEquiv.toRingHom with commutes' := fixes g }
    have h : D ≤ D.comap σ := by
      rw [hD]
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i, rfl⟩
      change g (B.root i) ∈ IntermediateField.adjoin T (Set.range B.root)
      rw [B.action]
      exact IntermediateField.subset_adjoin T _ ⟨_, rfl⟩
    exact h hx
  let r : Deck R K →* (D ≃ₐ[T] D) :=
    { toFun := fun g =>
        { toFun := fun x => ⟨g x.val, stable g x.property⟩
          invFun := fun x => ⟨g.symm x.val, stable g.symm x.property⟩
          left_inv := fun x => Subtype.ext (g.symm_apply_apply x.val)
          right_inv := fun x => Subtype.ext (g.apply_symm_apply x.val)
          map_add' := fun x y => Subtype.ext (map_add g x.val y.val)
          map_mul' := fun x y => Subtype.ext (map_mul g x.val y.val)
          commutes' := fun t => Subtype.ext (fixes g t) }
      map_one' := AlgEquiv.ext fun x => Subtype.ext rfl
      map_mul' := fun g h => AlgEquiv.ext fun x => Subtype.ext rfl }
  refine ⟨r, ?_, fun g x => rfl⟩
  intro g h e
  apply B.faithful
  apply Equiv.ext
  intro i
  apply B.distinct
  rw [← B.action, ← B.action]
  have hx : B.root i ∈ D := hD.symm ▸
    IntermediateField.subset_adjoin T (Set.range B.root) ⟨i, rfl⟩
  exact congrArg (fun a : D ≃ₐ[T] D => (a ⟨B.root i, hx⟩).val) e

end DescendFields

section DescendGalois

variable {T U E : Type u} [Field T] [Field U] [Field E] [Algebra U E]
  [Algebra T E]

private theorem dcSmallerFixed
    (D : IntermediateField T E) (r : (E ≃ₐ[U] E) →* (D ≃ₐ[T] D))
    (hr : ∀ (g : E ≃ₐ[U] E) (x : D), (r g x).val = g x.val)
    (J : Subgroup (E ≃ₐ[U] E)) (x : D) :
    x ∈ IntermediateField.fixedField (J.map r) ↔
      x.val ∈ IntermediateField.fixedField J := by
  rw [IntermediateField.mem_fixedField_iff, IntermediateField.mem_fixedField_iff]
  constructor
  · intro h g hg
    rw [← hr]
    exact congrArg Subtype.val (h (r g) ⟨g, hg, rfl⟩)
  · rintro h _ ⟨g, hg, rfl⟩
    exact Subtype.ext ((hr _ x).trans (h g hg))

private theorem dcGeneration [FiniteDimensional U E] [IsGalois U E]
    (D : IntermediateField T E) [FiniteDimensional T D]
    (r : (E ≃ₐ[U] E) →* (D ≃ₐ[T] D))
    (hinj : Function.Injective r) (hr : ∀ (g : E ≃ₐ[U] E) (x : D), (r g x).val = g x.val)
    (J : Subgroup (E ≃ₐ[U] E)) :
    IntermediateField.adjoin U (Set.range fun x : IntermediateField.fixedField (J.map r) =>
      x.val.val) = IntermediateField.fixedField J := by
  let D₀ := IntermediateField.fixedField (J.map r)
  let S := Set.range fun x : D₀ => x.val.val
  let L := IntermediateField.adjoin U S
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨x, rfl⟩
    exact (dcSmallerFixed D r hr J x.val).mp x.property
  have h : L.fixingSubgroup ≤ J := by
    intro g hg
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg
    have hm : r g ∈ D₀.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      apply Subtype.ext
      rw [hr]
      exact hg x.val (IntermediateField.subset_adjoin U S ⟨⟨x, hx⟩, rfl⟩)
    unfold D₀ at hm
    rw [IntermediateField.fixingSubgroup_fixedField] at hm
    obtain ⟨b, hb, he⟩ := hm
    exact hinj he ▸ hb
  change IntermediateField.fixedField J ≤ L
  rw [← IsGalois.fixedField_fixingSubgroup L]
  intro x hx
  rw [IntermediateField.mem_fixedField_iff] at hx ⊢
  exact fun g hg => hx g (h hg)

end DescendGalois

private theorem dcFixedRank
    {T U E : Type u} [Field T] [Field U] [Field E] [Algebra U E]
    [Algebra T E] [FiniteDimensional U E]
    (D : IntermediateField T E) [FiniteDimensional T D]
    (r : (E ≃ₐ[U] E) →* (D ≃ₐ[T] D))
    (hinj : Function.Injective r)
    (hdeg : Module.finrank T D = Module.finrank U E)
    (J : Subgroup (E ≃ₐ[U] E)) :
    Module.finrank T (IntermediateField.fixedField (J.map r)) =
      Module.finrank U (IntermediateField.fixedField J) := by
  have hcard : Nat.card (J.map r) = Nat.card J :=
    Nat.card_congr (Subgroup.equivMapOfInjective J r hinj).toEquiv.symm
  have he := (Module.finrank_mul_finrank T (IntermediateField.fixedField (J.map r)) D).trans
    (hdeg.trans (Module.finrank_mul_finrank U (IntermediateField.fixedField J) E).symm)
  rw [IntermediateField.finrank_fixedField_eq_card, IntermediateField.finrank_fixedField_eq_card,
    hcard] at he
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos he

/- The equations at the generic point suffice. Multiplication in the
automorphism group reverses the order of categorical composition. -/
private noncomputable def dcSpecMap {F : Type u} [Field F] (s : F →+* F) :
    Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of F) :=
  Spec.map (CommRingCat.ofHom s)

private theorem dcSpecMapComp {F : Type u} [Field F] (s t : F →+* F) :
    dcSpecMap (s.comp t) = dcSpecMap s ≫ dcSpecMap t := by
  change Spec.map (CommRingCat.ofHom t ≫ CommRingCat.ofHom s) = _
  rw [Spec.map_comp]
  rfl

private theorem dcGenericAction {F : Type u} [Field F] {S : Scheme.{u}} (X : Over S)
    (η : Spec (CommRingCat.of F) ⟶ X.left)
    (hη : ∀ (s t : F →+* F), dcSpecMap s ≫ η = dcSpecMap t ≫ η → s = t)
    (hsep : ∀ a b : Aut X, η ≫ a.inv.left = η ≫ b.inv.left → a = b)
    (hgen : ∀ a : Aut X, ∃ s : F →+* F, dcSpecMap s ≫ η = η ≫ a.inv.left) :
    ∃ act : Aut X →* (F ≃+* F), Function.Injective act ∧
      ∀ (a : Aut X) (s : F →+* F),
        (act a).toRingHom = s ↔ dcSpecMap s ≫ η = η ≫ a.inv.left := by
  choose q hq using hgen
  have one : q 1 = RingHom.id F := by
    apply hη
    rw [hq]
    change η ≫ 𝟙 _ = Spec.map (𝟙 (CommRingCat.of F)) ≫ η
    rw [Spec.map_id, Category.id_comp, Category.comp_id]
  have mul (a b : Aut X) : q (a * b) = (q a).comp (q b) := by
    apply hη
    rw [hq, dcSpecMapComp, Category.assoc, hq, ← Category.assoc, hq, Category.assoc]
    rfl
  let act : Aut X →* (F ≃+* F) :=
    { toFun := fun a =>
        { toFun := q a
          invFun := q a⁻¹
          left_inv := fun x => by
            change ((q a⁻¹).comp (q a)) x = x
            rw [← mul, inv_mul_cancel, one]
            rfl
          right_inv := fun x => by
            change ((q a).comp (q a⁻¹)) x = x
            rw [← mul, mul_inv_cancel, one]
            rfl
          map_add' := map_add (q a)
          map_mul' := map_mul (q a) }
      map_one' := RingEquiv.ext fun x => DFunLike.congr_fun one x
      map_mul' := fun a b => RingEquiv.ext fun x => DFunLike.congr_fun (mul a b) x }
  have eq (a : Aut X) : (act a).toRingHom = q a := RingHom.ext fun _ => rfl
  refine ⟨act, ?_, ?_⟩
  · intro a b h
    apply hsep
    rw [← hq, ← hq, ← eq, ← eq b, h]
  · intro a s
    rw [eq, ← hq]
    exact ⟨fun h => by rw [h], fun h => hη _ _ h.symm⟩

/- Extend an action on a generic spectrum through relative normalization.
Here a and b are the two inverse maps on the generic spectrum. -/
private theorem dcNormLift {X Y S : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (g : Y ⟶ S)
    (a b : X ⟶ X) (hab : a ≫ b = 𝟙 X) (hba : b ≫ a = 𝟙 X)
    (ha : a ≫ f = f) (hb : b ≫ f = f) :
    ∃ t : Aut (Over.mk (f.fromNormalization ≫ g)),
      f.toNormalization ≫ t.inv.left = a ≫ f.toNormalization := by
  let j := f.toNormalization
  let p := f.fromNormalization
  have extend (u : X ⟶ X) (hu : u ≫ f = f) :
      ∃ v : f.normalization ⟶ f.normalization, j ≫ v = u ≫ j ∧ v ≫ p = p := by
    have h : f = (u ≫ j) ≫ p := by
      rw [Category.assoc]
      exact (congrArg (fun w => u ≫ w) f.toNormalization_fromNormalization).trans hu |>.symm
    exact ⟨f.normalizationDesc (u ≫ j) p h, f.toNormalization_normalizationDesc _ _ h,
      f.normalizationDesc_comp _ _ h⟩
  have compose (u v : X ⟶ X) (r s : f.normalization ⟶ f.normalization)
      (hu : j ≫ r = u ≫ j) (hv : j ≫ s = v ≫ j)
      (hr : r ≫ p = p) (hs : s ≫ p = p) (he : u ≫ v = 𝟙 X) :
      r ≫ s = 𝟙 f.normalization := by
    apply Scheme.Hom.normalization.hom_ext f _ _ p
    · change j ≫ r ≫ s = j ≫ 𝟙 _
      rw [← Category.assoc, hu, Category.assoc, hv, ← Category.assoc, he,
        Category.id_comp, Category.comp_id]
    · rw [Category.assoc, hs, hr]
    · exact Category.id_comp p
  obtain ⟨r, hr, er⟩ := extend a ha
  obtain ⟨s, hs, es⟩ := extend b hb
  let t : Aut (Over.mk (p ≫ g)) :=
    { hom := Over.homMk s (by change s ≫ p ≫ g = p ≫ g; rw [← Category.assoc, es])
      inv := Over.homMk r (by change r ≫ p ≫ g = p ≫ g; rw [← Category.assoc, er])
      hom_inv_id := by
        ext1
        exact compose b a s r hs hr es er hba
      inv_hom_id := by
        ext1
        exact compose a b r s hr hs er es hab }
  exact ⟨t, hr⟩

private theorem dcEpi (k : Type u) [Field k] {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of k)) :
    Epi (Limits.pullback.fst f
      (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))) :=
  Flat.epi_of_flat_of_surjective _

private def dcPointed (k : Type u) [Field k] {G : Type u} [Group G]
    (F : Type u) [Field F] [Algebra (RatFunc (AlgebraicClosure k)) F]
    (i : G →* (F ≃+* F)) : Prop :=
  let base := Spec (CommRingCat.of k)
  let extension := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  let c := (algebraMap (RatFunc (AlgebraicClosure k)) F).comp
    (algebraMap (AlgebraicClosure k) (RatFunc (AlgebraicClosure k)))
  ∃ (C : Scheme.{u}) (f : C ⟶ base),
    Smooth f ∧ IsProper f ∧ GeometricallyIntegral f ∧ topologicalKrullDim C = 1 ∧
    let X := (Over.pullback extension).obj (Over.mk f)
    ∃ η : Spec (CommRingCat.of F) ⟶ X.left, Mono η ∧
      η ≫ X.hom = Spec.map (CommRingCat.ofHom c) ∧
      (∀ a b : Aut X, η ≫ a.inv.left = η ≫ b.inv.left → a = b) ∧
      (∀ a : Aut X, ∃ s : F →+* F, dcSpecMap s ≫ η = η ≫ a.inv.left) ∧
      ∀ a : G, ∃ t : Aut (Over.mk f),
        dcSpecMap (i a).toRingHom ≫ η = η ≫ ((Over.pullback extension).mapIso t).inv.left

private theorem dcSpecInj {F K : Type u} [Field F] [Field K] (s t : K →+* F)
    (h : Spec.map (CommRingCat.ofHom s) = Spec.map (CommRingCat.ofHom t)) : s = t := by
  have he : CommRingCat.ofHom s = CommRingCat.ofHom t := by
    apply Quiver.Hom.op_inj
    exact Scheme.Spec.map_injective h
  exact congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of F => f.hom) he

private theorem dcPointedModel (k : Type u) [Field k] {G : Type u} [Group G]
    (F : Type u) [Field F] [Algebra (RatFunc (AlgebraicClosure k)) F]
    (i : G →* (F ≃+* F)) (h : dcPointed k F i) : dcModel k F i := by
  let extension := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  let c := (algebraMap (RatFunc (AlgebraicClosure k)) F).comp
    (algebraMap (AlgebraicClosure k) (RatFunc (AlgebraicClosure k)))
  obtain ⟨C, f, hsm, hpr, hgi, hdim, η, hmono, hbase, hsep, hgen, lift⟩ := h
  let X := (Over.pullback extension).obj (Over.mk f)
  have hη (s t : F →+* F) (he : dcSpecMap s ≫ η = dcSpecMap t ≫ η) : s = t :=
    dcSpecInj s t ((cancel_mono η).mp he)
  obtain ⟨act, hinj, ha⟩ := dcGenericAction X η hη hsep hgen
  refine ⟨C, f, hsm, hpr, hgi, hdim, dcEpi k f, act, hinj, ?_, ?_⟩
  · intro b x
    let s := (act b).toRingHom
    have hq : dcSpecMap s ≫ η = η ≫ b.inv.left := (ha b s).mp rfl
    have he : s.comp c = c := by
      apply dcSpecInj
      change Spec.map (CommRingCat.ofHom c ≫ CommRingCat.ofHom s) =
        Spec.map (CommRingCat.ofHom c)
      rw [Spec.map_comp]
      change dcSpecMap s ≫ Spec.map (CommRingCat.ofHom c) = Spec.map (CommRingCat.ofHom c)
      change η ≫ X.hom = Spec.map (CommRingCat.ofHom c) at hbase
      rw [← hbase, ← Category.assoc, hq, Category.assoc, Over.w]
    exact DFunLike.congr_fun he x
  · intro a
    obtain ⟨t, ht⟩ := lift a
    refine ⟨t, RingEquiv.ext fun x => ?_⟩
    exact DFunLike.congr_fun ((ha _ _).mpr ht) x

section SmallerSplittingField

open Polynomial

/- The restriction is onto because any automorphism of the smaller
field permutes the labelled roots. We give the extensionality step
separately so it does not depend on the chosen splitting field. -/
private theorem dcRootExt {T E : Type u} [Field T] [Field E] [Algebra T E]
    {n : ℕ} (x : Fin n → E) (D : IntermediateField T E)
    (hd : D = IntermediateField.adjoin T (Set.range x))
    (y : Fin n → D) (hy : ∀ j, (y j).val = x j)
    (f g : D ≃ₐ[T] D) (h : ∀ j, f (y j) = g (y j)) : f = g := by
  let S : IntermediateField T E :=
    { carrier := {z | ∃ w : D, w.val = z ∧ f w = g w}
      zero_mem' := ⟨0, rfl, by rw [map_zero, map_zero]⟩
      one_mem' := ⟨1, rfl, by rw [map_one, map_one]⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a+b, rfl, by rw [map_add, map_add, ha, hb]⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a*b, rfl, by rw [map_mul, map_mul, ha, hb]⟩
      algebraMap_mem' := fun a => ⟨algebraMap T D a, rfl, by rw [f.commutes, g.commutes]⟩
      inv_mem' := by
        rintro _ ⟨a, rfl, ha⟩
        exact ⟨a⁻¹, rfl, by rw [map_inv₀, map_inv₀, ha]⟩ }
  have hle : D ≤ S := by
    rw [hd]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j, rfl⟩
    exact ⟨y j, hy j, h j⟩
  apply AlgEquiv.ext
  intro a
  obtain ⟨b, hb, he⟩ := hle a.property
  exact (show b = a from Subtype.ext hb) ▸ he

private theorem dcAllRoots (B : Label R K) :
    Set.range B.root = (coverPoly R (RatFunc.X : RatFunc K)).rootSet (Split R K) := by
  let q := coverPoly R (RatFunc.X : RatFunc K)
  have hn : q ≠ 0 := by
    have h : q.natDegree = R.n := dcDegree _ _
    intro hz
    rw [hz, natDegree_zero] at h
    have := R.lower
    omega
  apply Set.eq_of_subset_of_ncard_le
  · rintro _ ⟨i, rfl⟩
    exact (mem_rootSet_of_ne hn).mpr (B.zero i)
  · rw [Set.ncard_range_of_injective B.distinct, Nat.card_fin]
    exact (ncard_rootSet_le _ _).trans (dcDegree R _).le
  · exact Set.toFinite _

variable {T : Type u} [Field T] [Algebra T (Split R K)]

private theorem dcOnto (B : Label R K) (hs : Function.Surjective B.act)
    (q : Polynomial T) (hq : Set.range B.root = q.rootSet (Split R K))
    (hq0 : q ≠ 0)
    (D : IntermediateField T (Split R K)) (hd : D = IntermediateField.adjoin T (Set.range B.root))
    (r : Deck R K →* (D ≃ₐ[T] D))
    (hr : ∀ (g : Deck R K) (x : D), (r g x).val = g x.val) :
    Function.Surjective r := by
  let y : Fin R.n → D := fun i => ⟨B.root i, by
    rw [hd]
    exact IntermediateField.subset_adjoin T _ ⟨i, rfl⟩⟩
  intro f
  have root (i : Fin R.n) : aeval (y i) q = 0 := by
    have hz : aeval (D.val (y i)) q = 0 := by
      apply (mem_rootSet_of_ne hq0).mp
      rw [← hq]
      exact ⟨i, rfl⟩
    rw [aeval_algHom_apply] at hz
    exact D.val.injective (hz.trans (map_zero D.val).symm)
  have perm (i : Fin R.n) : ∃ j, B.root j = (f (y i)).val := by
    change (f (y i)).val ∈ Set.range B.root
    rw [hq, mem_rootSet_of_ne hq0]
    change aeval (D.val (f.toAlgHom (y i))) q = 0
    rw [aeval_algHom_apply, aeval_algHom_apply, root, map_zero, map_zero]
  choose s he using perm
  have hinj : Function.Injective s := by
    intro i j hij
    have e : f (y i) = f (y j) := Subtype.ext (by rw [← he, ← he, hij])
    exact B.distinct (congrArg Subtype.val (f.injective e))
  let σ := Equiv.ofBijective s ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  obtain ⟨g, hg⟩ := hs σ
  refine ⟨g, dcRootExt B.root D hd y (fun _ => rfl) _ _ ?_⟩
  intro j
  apply Subtype.ext
  rw [hr]
  change g (B.root j) = _
  rw [B.action, hg]
  exact he j

end SmallerSplittingField

/- Data for a model of the field over a smaller rational function field. -/
private def dcDescent {T U : Type u} [Field T] [Field U] (j : T →+* U)
    {G F : Type u} [Group G] [Field F] [Algebra U F] (i : G →* (F ≃+* F)) : Prop :=
  ∃ (F₀ : Type u) (_ : Field F₀) (_ : Algebra T F₀),
    FiniteDimensional T F₀ ∧ Algebra.IsSeparable T F₀ ∧
    Module.finrank T F₀ = Module.finrank U F ∧
    ∃ e : F₀ →+* F,
      (∀ t : T, e (algebraMap T F₀ t) = algebraMap U F (j t)) ∧
      IntermediateField.adjoin U (Set.range e) = ⊤ ∧
      ∀ a, ∃ w : F₀ ≃ₐ[T] F₀, ∀ x, e (w x) = i a (e x)

private theorem dcDescentOfRestriction
    {T : Type u} [Field T] (j : T →+* RatFunc K) [Algebra T (Split R K)]
    (hj : ∀ t, algebraMap T (Split R K) t = algebraMap (RatFunc K) (Split R K) (j t))
    (B : Label R K) [FiniteDimensional (RatFunc K) (Split R K)] [IsGalois (RatFunc K) (Split R K)]
    (D : IntermediateField T (Split R K)) [FiniteDimensional T D] [IsGalois T D]
    (r : Deck R K →* (D ≃ₐ[T] D)) (hrb : Function.Bijective r)
    (hr : ∀ (g : Deck R K) (x : D), (r g x).val = g x.val)
    {G : Type u} [Group G] (i : G →* (fixed B ≃+* fixed B))
    (hact : ∀ a, ∃ g : Deck R K, B.act g ∈ Subgroup.normalizer
        (R.H : Set (Equiv.Perm (Fin R.n))) ∧
        ∀ x : fixed B, (i a x).val = g x.val) :
    dcDescent j i := by
  let J := R.H.comap B.act
  let F₀ := IntermediateField.fixedField (J.map r)
  have heq : Module.finrank T D = Module.finrank (RatFunc K) (Split R K) := by
    rw [← IsGalois.card_aut_eq_finrank, ← IsGalois.card_aut_eq_finrank]
    exact Nat.card_congr (Equiv.ofBijective r hrb).symm
  let e : F₀ →+* fixed B :=
    { toFun := fun x => ⟨x.val.val, (dcSmallerFixed D r hr J x.val).mp x.property⟩
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨F₀, inferInstance, inferInstance, inferInstance, inferInstance,
    dcFixedRank D r hrb.1 heq J, e, fun t => Subtype.ext (hj t), ?_, ?_⟩
  · let L := IntermediateField.adjoin (RatFunc K) (Set.range e)
    have sub : fixed B ≤ L.map (fixed B).val := by
      change IntermediateField.fixedField J ≤ _
      rw [← dcGeneration D r hrb.1 hr J]
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨x, rfl⟩
      exact ⟨e x, IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩, rfl⟩
    apply top_unique
    intro y _
    obtain ⟨z, hz, he⟩ := sub y.property
    exact (show z = y from Subtype.ext he) ▸ hz
  · intro a
    obtain ⟨g, hg, he⟩ := hact a
    have hn : r g ∈ Subgroup.normalizer (J.map r : Set (D ≃ₐ[T] D)) := by
      rw [Subgroup.mem_normalizer_iff]
      intro y
      obtain ⟨z, rfl⟩ := hrb.2 y
      have hm (v : Deck R K) : r v ∈ J.map r ↔ v ∈ J := by
        constructor
        · rintro ⟨x, hx, hxv⟩
          exact hrb.1 hxv ▸ hx
        · exact fun h => ⟨v, h, rfl⟩
      rw [← map_inv, ← map_mul, ← map_mul, hm, hm]
      exact (Subgroup.mem_normalizer_iff.mp (dcNormal B g hg)) z
    let w : F₀ ≃ₐ[T] F₀ :=
      { dcRestrict (J.map r) (r g) hn with
        commutes' := fun t => Subtype.ext ((r g).commutes t) }
    refine ⟨w, fun x => Subtype.ext ?_⟩
    rw [he]
    exact hr g x.val

private theorem dcCard {E : Type u} (s : Set E) [Fintype s] :
    Fintype.card s = s.ncard := by
  have hi : Function.Injective (fun x : s => x.val) := fun _ _ h => Subtype.ext h
  have hr : Set.range (fun x : s => x.val) = s := by
    ext x
    exact ⟨by rintro ⟨y, rfl⟩; exact y.property, fun h => ⟨⟨x, h⟩, rfl⟩⟩
  have hc : Fintype.card s = Nat.card s := Nat.card_eq_fintype_card.symm
  exact (hc.trans (Set.ncard_range_of_injective hi).symm).trans
    (congrArg Set.ncard hr)

open Polynomial in
private theorem dcGaloisRoots {T E : Type u} [Field T] [Field E] [Algebra T E]
    (q : Polynomial T) (hq : q ≠ 0) (h : (q.map (algebraMap T E)).Splits)
    (hn : (q.rootSet E).ncard = q.natDegree)
    [IsSplittingField T E q] : IsGalois T E := by
  have hs : q.Separable := by
    apply (card_rootSet_eq_natDegree_iff_of_splits hq h).mp
    exact (dcCard _).trans hn
  exact IsGalois.of_separable_splitting_field hs

open Polynomial in
/- The roots labelled over the larger field already give the smaller
splitting field inside it. Full symmetry makes restriction surjective. -/
private theorem dcDescendBase (B : Label R K) (hs : Function.Surjective B.act)
    {T : Type u} [Field T] (j : T →+* RatFunc K) (s : T) (hj : j s = RatFunc.X)
    {G : Type u} [Group G] (i : G →* (fixed B ≃+* fixed B))
    (hact : ∀ a, ∃ g : Deck R K, B.act g ∈ Subgroup.normalizer
        (R.H : Set (Equiv.Perm (Fin R.n))) ∧
        ∀ x : fixed B, (i a x).val = g x.val) :
    dcDescent j i := by
  let q := coverPoly R s
  let Q := coverPoly R (RatFunc.X : RatFunc K)
  let E := Split R K
  let : Algebra T (Split R K) := ((algebraMap (RatFunc K) (Split R K)).comp j).toAlgebra
  have hj' (t : T) : algebraMap T (Split R K) t =
      algebraMap (RatFunc K) (Split R K) (j t) := rfl
  have q0 : q ≠ 0 := by
    have h : q.natDegree = R.n := dcDegree _ _
    intro hz
    rw [hz, natDegree_zero] at h
    have := R.lower
    omega
  have Q0 : Q ≠ 0 := by
    have h : Q.natDegree = R.n := dcDegree _ _
    intro hz
    rw [hz, natDegree_zero] at h
    have := R.lower
    omega
  have hmap : q.map (algebraMap T (Split R K)) =
      Q.map (algebraMap (RatFunc K) (Split R K)) := by
    change q.map ((algebraMap (RatFunc K) (Split R K)).comp j) = _
    rw [← Polynomial.map_map, show q.map j = Q by rw [dcMapPoly R j s, hj]]
  have hroots : Set.range B.root = q.rootSet (Split R K) := by
    rw [dcAllRoots]
    ext x
    rw [mem_rootSet_of_ne Q0, mem_rootSet_of_ne q0, aeval_def, aeval_def,
      ← Polynomial.eval_map, ← Polynomial.eval_map, hmap]
  have splitQ : (Q.map (algebraMap (RatFunc K) (Split R K))).Splits :=
    IsSplittingField.splits _ _
  have splitq : (q.map (algebraMap T (Split R K))).Splits := hmap.symm ▸ splitQ
  let : IsGalois (RatFunc K) (Split R K) :=
    dcGaloisRoots Q Q0 splitQ (by
      rw [← dcAllRoots B, Set.ncard_range_of_injective B.distinct, Nat.card_fin, dcDegree])
  let : FiniteDimensional (RatFunc K) (Split R K) :=
    IsSplittingField.finiteDimensional _ Q
  let D := IntermediateField.adjoin T (q.rootSet (Split R K))
  have hd : D = IntermediateField.adjoin T (Set.range B.root) := by rw [hroots]
  let : IsSplittingField T D q := IntermediateField.adjoin_rootSet_isSplittingField splitq
  let : FiniteDimensional T D := IsSplittingField.finiteDimensional _ q
  have sep : q.Separable := by
    apply (card_rootSet_eq_natDegree_iff_of_splits q0 splitq).mp
    have hn : (q.rootSet (Split R K)).ncard = q.natDegree := by
      rw [← hroots, Set.ncard_range_of_injective B.distinct, Nat.card_fin, dcDegree]
    exact (dcCard _).trans hn
  let : IsGalois T D := IsGalois.of_separable_splitting_field sep
  obtain ⟨r, hinj, hr⟩ := dcSmallAction B (fun t : T => ⟨j t, hj' t⟩) D hd
  exact dcDescentOfRestriction j hj' B D r ⟨hinj, dcOnto B hs q hroots q0 D hd r hr⟩ hr i hact
open scoped TensorProduct in
/- The multiplication map is onto by generation. Equality of the two
extension degrees then makes it an isomorphism. -/
private theorem dcTensor {T U F₀ F : Type u} [Field T] [Field U] [Field F₀] [Field F]
    [Algebra T U] [Algebra T F₀] [Algebra U F] [FiniteDimensional T F₀]
    [FiniteDimensional U F] (e : F₀ →+* F)
    (he : ∀ t, e (algebraMap T F₀ t) = algebraMap U F (algebraMap T U t))
    (hgen : IntermediateField.adjoin U (Set.range e) = ⊤)
    (hdeg : Module.finrank T F₀ = Module.finrank U F) :
    ∃ q : U ⊗[T] F₀ ≃ₐ[U] F, ∀ y x, q (y ⊗ₜ[T] x) = algebraMap U F y * e x := by
  let : Algebra T F := ((algebraMap U F).comp (algebraMap T U)).toAlgebra
  let : IsScalarTower T U F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : F₀ →ₐ[T] F := { e with commutes' := he }
  let l := Algebra.TensorProduct.lift (IsScalarTower.toAlgHom T U F) f
    (fun _ _ => Commute.all _ _)
  have hl (y : U) (x : F₀) : l (y ⊗ₜ[T] x) = algebraMap U F y * e x :=
    Algebra.TensorProduct.lift_tmul _ _ _ _ _
  let q : U ⊗[T] F₀ →ₐ[U] F :=
    { l.toRingHom with
      commutes' := fun y => by
        change l (y ⊗ₜ[T] (1 : F₀)) = _
        rw [hl, map_one, mul_one] }
  have surj : Function.Surjective q := by
    have hinv (x : F) (hx : x ∈ q.range) : x⁻¹ ∈ q.range := by
      by_cases h : x = 0
      · rw [h, inv_zero]
        exact q.range.zero_mem
      let y : q.range := ⟨x, hx⟩
      have hy : y ≠ 0 := fun heq => h (congrArg Subtype.val heq)
      let m : q.range →ₗ[U] q.range := LinearMap.mulLeft U y
      have hi : Function.Injective m := fun _ _ eq => mul_left_cancel₀ hy eq
      have hs : Function.Surjective m :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := m) rfl).mp hi
      obtain ⟨z, hz⟩ := hs 1
      have hmul : x * z.val = 1 := congrArg Subtype.val hz
      have heq : x⁻¹ = z.val := by
        apply mul_left_cancel₀ h
        rw [mul_inv_cancel₀ h, hmul]
      rw [heq]
      exact z.property
    let L := q.range.toIntermediateField hinv
    have le : IntermediateField.adjoin U (Set.range e) ≤ L := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨x, rfl⟩
      refine ⟨(1 : U) ⊗ₜ[T] x, ?_⟩
      change l ((1 : U) ⊗ₜ[T] x) = _
      rw [hl, map_one, one_mul]
    rw [hgen] at le
    exact fun x => le (IntermediateField.mem_top)
  have hd : Module.finrank U (U ⊗[T] F₀) = Module.finrank U F := by
    rw [Module.finrank_baseChange, hdeg]
  have inj : Function.Injective q :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := q.toLinearMap) hd).mpr surj
  exact ⟨AlgEquiv.ofBijective q ⟨inj, surj⟩, hl⟩

private theorem dcPerfectPrime (k : Type u) [Field k] :
    PerfectField (⊥ : Subfield k) := by
  let P := (⊥ : Subfield k)
  obtain ⟨p, hp⟩ := ExpChar.exists k
  have hp' : ExpChar P p := inferInstance
  let S : Subfield k :=
    { carrier := {x | frobenius k p x = x}
      zero_mem' := map_zero _
      one_mem' := map_one _
      add_mem' := by
        intro x y hx hy
        exact (map_add (frobenius k p) x y).trans (congrArg₂ (· + ·) hx hy)
      neg_mem' := by
        intro x hx
        exact (map_neg (frobenius k p) x).trans (congrArg Neg.neg hx)
      mul_mem' := by
        intro x y hx hy
        exact (map_mul (frobenius k p) x y).trans (congrArg₂ (· * ·) hx hy)
      inv_mem' := by
        intro x hx
        exact (map_inv₀ (frobenius k p) x).trans (congrArg Inv.inv hx) }
  have hperf : PerfectRing P p := by
    apply PerfectRing.ofSurjective
    intro x
    refine ⟨x, Subtype.ext ?_⟩
    exact (show P ≤ S from bot_le) x.property
  exact PerfectRing.toPerfectField P p
/- Identify the geometric morphism from the defining field on one
affine chart by the formula for relative normalization. -/
private theorem dcLocalPre {A T : Type u} [CommRing A] [IsDomain A] [Field T]
    [Algebra A T] [IsFractionRing A T]
    {D : Type u} [Field D] [Algebra T D] [Algebra A D] [IsScalarTower A T D]
    [FiniteDimensional T D] :
    IsPreimmersion (Spec.map (CommRingCat.ofHom (integralClosure A D).val.toRingHom)) := by
  have : IsFractionRing (integralClosure A D) D :=
    integralClosure.isFractionRing_of_finite_extension (A := A) T D
  exact IsPreimmersion.of_isLocalization (nonZeroDivisors (integralClosure A D))

private theorem dcPreOnOpen {Y : Scheme.{u}} {D : Type u} [Field D]
    (f : Spec (CommRingCat.of D) ⟶ Y) (U : Y.affineOpens)
    (h : f ⁻¹ᵁ U.val = ⊤)
    (hp : letI := (f.app U.val).hom.toAlgebra
      IsPreimmersion (Spec.map (CommRingCat.ofHom
        (integralClosure Γ(Y, U.val) Γ(Spec (CommRingCat.of D), f ⁻¹ᵁ U.val)).val.toRingHom))) :
    IsPreimmersion f.toNormalization := by
  let V := f ⁻¹ᵁ U.val
  have hi : IsIso V.ι := by
    unfold V
    rw [h, ← Scheme.topIso_hom]
    infer_instance
  have ht : IsIso V.toSpecΓ := by
    unfold V
    rw [h, ← (isAffineOpen_top _).isoSpec_hom]
    infer_instance
  have : IsPreimmersion (V.ι ≫ f.toNormalization) := by
    unfold V
    rw [f.ι_toNormalization U]
    have compose {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C)
        (ha : IsPreimmersion a) (hb : IsPreimmersion b) : IsPreimmersion (a ≫ b) :=
      IsPreimmersion.comp a b
    have hopen : IsOpenImmersion (f.normalizationOpenCover.f U) :=
      f.normalizationOpenCover.map_prop U
    have oi {X Z : Scheme.{u}} (u : X ⟶ Z) [IsOpenImmersion u] : IsPreimmersion u := by
      infer_instance
    exact compose _ _ (by infer_instance) (compose _ _ hp (oi (f.normalizationOpenCover.f U)))
  have he : f.toNormalization = inv V.ι ≫ V.ι ≫ f.toNormalization := by
    rw [IsIso.inv_hom_id_assoc]
  rw [he]
  infer_instance

private theorem dcChartPre {A B : CommRingCat.{u}} [IsDomain A]
    {T D : Type u} [Field T] [Field D] [Algebra T D] [FiniteDimensional T D]
    (r : A ⟶ B) (v : B ≅ CommRingCat.of D)
    (q : A ⟶ CommRingCat.of T)
    (hq : letI := q.hom.toAlgebra; IsFractionRing A T)
    (hr : r ≫ v.hom = q ≫ CommRingCat.ofHom (algebraMap T D)) :
    letI := r.hom.toAlgebra
    IsPreimmersion (Spec.map (CommRingCat.ofHom (integralClosure A B).val.toRingHom)) := by
  let := q.hom.toAlgebra
  let := r.hom.toAlgebra
  let w : B ≃+* D := v.commRingCatIsoToRingEquiv
  let : Field B := (w.isField (Field.toIsField D)).toField
  let : Algebra T B := (w.symm.toRingHom.comp (algebraMap T D)).toAlgebra
  have : IsScalarTower A T B := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    apply w.injective
    change w (r a) = w (w.symm (algebraMap T D (q a)))
    rw [w.apply_symm_apply]
    exact ConcreteCategory.congr_hom hr a
  let e : B ≃ₐ[T] D :=
    { w with commutes' := fun t => w.apply_symm_apply _ }
  have : FiniteDimensional T B :=
    FiniteDimensional.of_injective e.toLinearMap e.injective
  exact dcLocalPre (A := A) (T := T) (D := B)

private def dcGenericChart {Y : Scheme.{u}} {T : Type u} [Field T]
    (z : Spec (CommRingCat.of T) ⟶ Y) : Prop :=
  ∃ (U : Y.affineOpens) (hu : ⊤ ≤ z ⁻¹ᵁ U.val),
    IsDomain Γ(Y, U.val) ∧
    let q := z.appLE U.val ⊤ hu ≫ (Scheme.ΓSpecIso (CommRingCat.of T)).hom
    letI := q.hom.toAlgebra
    IsFractionRing Γ(Y, U.val) T

private theorem dcPre {Y : Scheme.{u}} {T D : Type u} [Field T] [Field D]
    [Algebra T D] [FiniteDimensional T D]
    (z : Spec (CommRingCat.of T) ⟶ Y) (hz : dcGenericChart z) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap T D)) ≫ z
    IsPreimmersion f.toNormalization := by
  let r := CommRingCat.ofHom (algebraMap T D)
  let s := Spec.map r
  let X := Spec (CommRingCat.of D)
  let f := s ≫ z
  obtain ⟨U, hu, hd, hq⟩ := hz
  have h : f ⁻¹ᵁ U.val = ⊤ := by
    change s ⁻¹ᵁ (z ⁻¹ᵁ U.val) = ⊤
    rw [top_unique hu]
    rfl
  apply dcPreOnOpen f U h
  let i := X.presheaf.mapIso (eqToIso (congrArg Opposite.op h))
  let v := i ≪≫ Scheme.ΓSpecIso (CommRingCat.of D)
  let q := z.appLE U.val ⊤ hu ≫ (Scheme.ΓSpecIso (CommRingCat.of T)).hom
  apply dcChartPre (T := T) (D := D) (f.app U.val) v q hq
  have nat : s.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of D)).hom =
      (Scheme.ΓSpecIso (CommRingCat.of T)).hom ≫ r := by
    apply (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of D)).inv).mp
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc,
      Scheme.ΓSpecIso_inv_naturality, Iso.hom_inv_id_assoc]
  have h' : ⊤ ≤ f ⁻¹ᵁ U.val := h.ge
  have he : f.app U.val ≫ i.hom = f.appLE U.val ⊤ h' := rfl
  have he' : f.appLE U.val ⊤ h' = z.appLE U.val ⊤ hu ≫ s.appTop :=
    (Scheme.Hom.appLE_comp_appLE s z U.val ⊤ ⊤ hu le_rfl).symm
  change f.app U.val ≫ i.hom ≫ (Scheme.ΓSpecIso (CommRingCat.of D)).hom = q ≫ r
  rw [← Category.assoc, he, he', Category.assoc, nat, ← Category.assoc]

private theorem dcProperNormalization {X Y S : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (b : Y ⟶ S)
    [IsProper b] [Smooth (f.fromNormalization ≫ b)] :
    IsProper (f.fromNormalization ≫ b) := by
  apply IsProper.mk

private theorem dcIntegralTarget {X Y : Scheme.{u}} (j : X ⟶ Y)
    [AlgebraicGeometry.IsIntegral X] [QuasiCompact j] [IsSchemeTheoreticallyDominant j] :
    AlgebraicGeometry.IsIntegral Y := by
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  refine ⟨?_, IsSchemeTheoreticallyDominant.isReduced j⟩
  have hirr := (genericPoint_spec X).isIrreducible.image j j.continuous.continuousOn
  have hc := hirr.closure
  rw [Set.image_univ, (IsDominant.denseRange (f := j)).closure_range] at hc
  exact (irreducibleSpace_def Y).mpr hc

open CategoryTheory.Limits in
private theorem dcIntegralTransport {P : Type u} [Field P] {X Y : Scheme.{u}}
    (j : X ⟶ Y) [QuasiCompact j] [IsSchemeTheoreticallyDominant j]
    (b : Y ⟶ Spec (CommRingCat.of P)) (h : GeometricallyIntegral (j ≫ b)) :
    GeometricallyIntegral b := by
  rw [geometricallyIntegral_iff]
  intro L _ y Z fst snd sq
  let p := pullback.fst b y
  have hp : IsPullback p (pullback.snd b y) b y := IsPullback.of_hasPullback b y
  have hq := (IsPullback.of_hasPullback j p).paste_vert hp
  have : AlgebraicGeometry.IsIntegral (pullback j p) :=
    h.geometrically_isIntegral y _ _ hq
  have : IsSchemeTheoreticallyDominant (pullback.snd j p) :=
    IsSchemeTheoreticallyDominant.pullbackSnd j p
  have : AlgebraicGeometry.IsIntegral (pullback b y) := dcIntegralTarget (pullback.snd j p)
  exact AlgebraicGeometry.IsIntegral.of_isIso sq.isoPullback.inv

open scoped TensorProduct in
private theorem dcGenericIntegral (P L : Type u) [Field P] [Field L] [Algebra P L]
    (h : ∀ (M : Type u) [Field M] [Algebra P M], IsDomain (L ⊗[P] M)) :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap P L))) := by
  rw [geometricallyIntegral_iff, geometrically_iff_of_commRing]
  intro M _ _ Z fst snd sq
  have : IsDomain (L ⊗[P] M) := h M
  exact AlgebraicGeometry.IsIntegral.of_isIso ((pullbackSpecIso P L M).inv ≫ sq.isoPullback.inv)

private theorem dcIdentifyStalk {F : Type u} [Field F] {X : Scheme.{u}}
    [AlgebraicGeometry.IsIntegral X] (η : Spec (CommRingCat.of F) ⟶ X)
    [IsDominant η] [SurjectiveOnStalks η] :
    ∃ (x : X) (_ : IsGenericPoint x Set.univ)
      (d : Spec (CommRingCat.of F) ≅ Spec (X.presheaf.stalk x)),
      η = d.hom ≫ X.fromSpecStalk x := by
  let R := CommRingCat.of F
  let x₀ := IsLocalRing.closedPoint R
  let x := η x₀
  have hx : IsGenericPoint x Set.univ := by
    have he : Set.range η = {x} := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact congrArg η (Subsingleton.elim z x₀)
      · rintro rfl
        exact ⟨x₀, rfl⟩
    change closure {x} = Set.univ
    rw [← he, (IsDominant.denseRange (f := η)).closure_range]
  have inj (z : X) (hz : IsGenericPoint z Set.univ)
      (v : X.presheaf.stalk z ⟶ R) : Function.Injective v.hom := by
    have e := hz.eq (genericPoint_spec X)
    subst z
    exact v.hom.injective
  let v := Scheme.stalkClosedPointTo η
  have surj : Function.Surjective v.hom := by
    intro t
    obtain ⟨w, hw⟩ := η.stalkMap_surjective x₀ ((stalkClosedPointIso R).inv t)
    refine ⟨w, ?_⟩
    change (stalkClosedPointIso R).hom ((η.stalkMap x₀) w) = t
    rw [hw]
    exact ConcreteCategory.congr_hom (stalkClosedPointIso R).inv_hom_id t
  let e := RingEquiv.ofBijective v.hom ⟨inj x hx v, surj⟩
  let d := Scheme.Spec.mapIso e.toCommRingCatIso.op
  refine ⟨x, hx, d, ?_⟩
  exact (Scheme.Spec_stalkClosedPointTo_fromSpecStalk η).symm

/- Krull dimension one ascends to a finite surjective cover. The
order on scheme points is the reverse of specialization. -/
private theorem dcOrderDim (X : Scheme.{u}) :
    topologicalKrullDim X = Order.krullDim X := by
  let f : X → TopologicalSpace.IrreducibleCloseds X := fun x =>
    ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  have h (x y : X) : f x ≤ f y ↔ x ≤ y :=
    specializes_iff_closure_subset.symm.trans Scheme.le_iff_specializes.symm
  have hi : Function.Injective f := by
    intro x y e
    exact ((Scheme.le_iff_specializes.mp ((h y x).mp e.ge)).antisymm
      (Scheme.le_iff_specializes.mp ((h x y).mp e.le))).eq
  have hs : Function.Surjective f := by
    intro s
    obtain ⟨x, hx⟩ := QuasiSober.sober s.isIrreducible s.isClosed
    exact ⟨x, SetLike.coe_injective hx.def⟩
  let e : X ≃o TopologicalSpace.IrreducibleCloseds X :=
    { Equiv.ofBijective f ⟨hi, hs⟩ with map_rel_iff' := h _ _ }
  exact (Order.krullDim_eq_of_orderIso e).symm

private theorem dcStrictFinite {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] :
    StrictMono f := by
  intro x y h
  have hs : y ⤳ x := Scheme.le_iff_specializes.mp h.le
  refine lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr (hs.map f.continuous), ?_⟩
  intro hr
  have he := ((Scheme.le_iff_specializes.mp hr).antisymm (hs.map f.continuous)).eq
  let S := f ⁻¹' {f y}
  have : DiscreteTopology S := (f.fiberHomeo (f y)).discreteTopology
  let a : S := ⟨x, he⟩
  let b : S := ⟨y, rfl⟩
  have e : b ⤳ a := Topology.IsInducing.subtypeVal.specializes_iff.mp hs
  exact h.ne (congrArg Subtype.val e.eq.symm)

private theorem dcFiniteDim {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Surjective f]
    (hy : topologicalKrullDim Y = 1) : topologicalKrullDim X = 1 := by
  rw [dcOrderDim] at hy ⊢
  refine le_antisymm ((Order.krullDim_le_of_strictMono f (dcStrictFinite f)).trans hy.le) ?_
  rw [WithBot.one_le_iff_pos, Order.krullDim_pos_iff]
  obtain ⟨a, b, hab⟩ := Order.krullDim_pos_iff.mp
    (show 0 < Order.krullDim Y by rw [hy]; exact zero_lt_one)
  obtain ⟨y, rfl⟩ := f.surjective b
  have hsub : closure {f y} ⊆ f '' closure {y} :=
    closure_minimal (Set.singleton_subset_iff.mpr ⟨y, subset_closure (Set.mem_singleton y), rfl⟩)
      (f.isClosedMap _ isClosed_closure)
  obtain ⟨x, hx, rfl⟩ := hsub (Scheme.le_iff_specializes.mp hab.le).mem_closure
  refine ⟨x, y, lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr
    (specializes_iff_mem_closure.mpr hx), ?_⟩⟩
  intro he
  exact hab.not_ge (Scheme.le_iff_specializes.mpr ((Scheme.le_iff_specializes.mp he).map f.continuous))

open CategoryTheory.Limits in
private theorem dcBaseDimension {W Y S R : Scheme.{u}} (f : W ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] [IsDominant f]
    (b : Y ⟶ S) [IsProper b] (g : R ⟶ S) [Smooth (f.fromNormalization ≫ b)]
    (hd : topologicalKrullDim (pullback b g : Scheme.{u}) = 1) :
    topologicalKrullDim (pullback (f.fromNormalization ≫ b) g : Scheme.{u}) = 1 := by
  have : IsProper (f.fromNormalization ≫ b) := dcProperNormalization f b
  have : IsProper f.fromNormalization := IsProper.of_comp _ b
  have : IsFinite f.fromNormalization :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  have : IsDominant (f.toNormalization ≫ f.fromNormalization) := by
    rw [f.toNormalization_fromNormalization]
    infer_instance
  have : IsDominant f.fromNormalization := IsDominant.of_comp f.toNormalization _
  have : Surjective f.fromNormalization :=
    Surjective.of_universallyClosed_of_isDominant _
  let i := pullbackRightPullbackFstIso b g f.fromNormalization
  exact dcFiniteDim (i.inv ≫ pullback.snd f.fromNormalization (pullback.fst b g)) hd
section ScalarDomain
open scoped TensorProduct

private theorem dcDomainTower {P K T U D F : Type u}
    [Field P] [Field K] [Field T] [Field U] [Field D] [Field F]
    [Algebra P T] [Algebra P K] [Algebra T U] [Algebra T D] [Algebra P D]
    [IsScalarTower P T D] [Algebra U F]
    (j : T ⊗[P] K →ₐ[T] U) (hj : Function.Injective j)
    (q : U ⊗[T] D ≃ₐ[U] F) :
    IsDomain (K ⊗[P] D) := by
  let c := Algebra.TensorProduct.comm P K D
  let a := (Algebra.TensorProduct.cancelBaseChange P T T D K).symm
  let t := Algebra.TensorProduct.map (AlgHom.id T D) j
  have ht : Function.Injective t :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := D) j.toLinearMap hj
  let d := Algebra.TensorProduct.comm T D U
  have : IsDomain (U ⊗[T] D) := Function.Injective.isDomain q q.injective
  have : IsDomain (D ⊗[T] U) := Function.Injective.isDomain d d.injective
  have : IsDomain (D ⊗[T] (T ⊗[P] K)) := Function.Injective.isDomain t ht
  have : IsDomain (D ⊗[P] K) := Function.Injective.isDomain a a.injective
  exact Function.Injective.isDomain c c.injective

/- After clearing a common polynomial denominator, every element
comes from a polynomial in the distinguished indeterminate. -/
private theorem dcClear {P K : Type u} [Field P] [Field K] [Algebra P K]
    (x : RatFunc P ⊗[P] K)
    (φ : Polynomial K →+* RatFunc P ⊗[P] K)
    (hc : ∀ c, φ (Polynomial.C c) = (1 : RatFunc P) ⊗ₜ[P] c)
    (hp : ∀ a : Polynomial P, φ (a.map (algebraMap P K)) =
      (algebraMap (Polynomial P) (RatFunc P) a) ⊗ₜ[P] (1 : K)) :
    ∃ d : Polynomial P, d ≠ 0 ∧ ∃ b : Polynomial K,
      (algebraMap (Polynomial P) (RatFunc P) d ⊗ₜ[P] (1 : K)) * x = φ b := by
  let w : Polynomial P →+* RatFunc P ⊗[P] K :=
    (algebraMap (RatFunc P) (RatFunc P ⊗[P] K)).comp (algebraMap (Polynomial P) (RatFunc P))
  change ∃ d : Polynomial P, d ≠ 0 ∧ ∃ b : Polynomial K, w d * x = φ b
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨1, one_ne_zero, 0, by rw [mul_zero, map_zero]⟩
  | tmul t c =>
    let a := t.num
    let b := t.denom
    have hb : b ≠ 0 := RatFunc.denom_ne_zero t
    have he : algebraMap (Polynomial P) (RatFunc P) a /
        algebraMap (Polynomial P) (RatFunc P) b = t := RatFunc.num_div_denom t
    refine ⟨b, hb, a.map (algebraMap P K) * Polynomial.C c, ?_⟩
    have hb' : algebraMap (Polynomial P) (RatFunc P) b ≠ 0 :=
      RatFunc.algebraMap_ne_zero hb
    have he' : algebraMap (Polynomial P) (RatFunc P) b * t =
        algebraMap (Polynomial P) (RatFunc P) a := by
      exact (mul_comm _ _).trans ((div_eq_iff hb').mp he).symm
    change (algebraMap (Polynomial P) (RatFunc P) b ⊗ₜ[P] (1 : K)) * _ = _
    rw [map_mul, hp, hc, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, he', one_mul, mul_one]
  | add x y hx hy =>
    obtain ⟨d, hd, a, ha⟩ := hx
    obtain ⟨e, he, b, hb⟩ := hy
    refine ⟨d * e, mul_ne_zero hd he, e.map (algebraMap P K) * a +
      d.map (algebraMap P K) * b, ?_⟩
    have h (v : Polynomial P) : φ (v.map (algebraMap P K)) = w v := hp v
    rw [map_mul, mul_add, map_add, map_mul, map_mul, h, h, ← ha, ← hb]
    ring

private theorem dcRationalInjective {P K U : Type u} [Field P] [Field K] [Field U]
    [Algebra P K] [Algebra K U] [Algebra (RatFunc P) U]
    (m : Polynomial K →+* U) (hm : Function.Injective m)
    (hC : ∀ c, m (Polynomial.C c) = algebraMap K U c)
    (hX : algebraMap (RatFunc P) U RatFunc.X = m Polynomial.X)
    (hconst : ∀ p, algebraMap (RatFunc P) U (algebraMap P (RatFunc P) p) =
      algebraMap K U (algebraMap P K p)) :
    ∃ j : RatFunc P ⊗[P] K →ₐ[RatFunc P] U, Function.Injective j ∧
      ∀ c, j (1 ⊗ₜ[P] c) = algebraMap K U c := by
  let : Algebra P U := ((algebraMap K U).comp (algebraMap P K)).toAlgebra
  have : IsScalarTower P K U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower P (RatFunc P) U :=
    IsScalarTower.of_algebraMap_eq (R := P) (S := RatFunc P) (A := U) fun x => (hconst x).symm
  let a : RatFunc P →ₐ[P] RatFunc P ⊗[P] K := Algebra.TensorProduct.includeLeft
  let b : K →ₐ[P] RatFunc P ⊗[P] K := Algebra.TensorProduct.includeRight
  let φ := Polynomial.eval₂RingHom b.toRingHom (a RatFunc.X)
  have hc (c : K) : φ (Polynomial.C c) = (1 : RatFunc P) ⊗ₜ[P] c :=
    by
      change Polynomial.eval₂ b.toRingHom (a RatFunc.X) (Polynomial.C c) = _
      rw [Polynomial.eval₂_C]
      rfl
  have hp (p : Polynomial P) : φ (p.map (algebraMap P K)) =
      algebraMap (Polynomial P) (RatFunc P) p ⊗ₜ[P] (1 : K) := by
    have h : φ.comp (Polynomial.mapRingHom (algebraMap P K)) =
        a.toRingHom.comp (algebraMap (Polynomial P) (RatFunc P)) := by
      apply Polynomial.ringHom_ext
      · intro c
        change φ ((Polynomial.C c).map (algebraMap P K)) =
          a (algebraMap (Polynomial P) (RatFunc P) (Polynomial.C c))
        rw [Polynomial.map_C, hc, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, a.commutes]
        exact b.commutes c
      · change φ ((Polynomial.X : Polynomial P).map (algebraMap P K)) =
          a (algebraMap (Polynomial P) (RatFunc P) Polynomial.X)
        rw [Polynomial.map_X, RatFunc.algebraMap_X]
        change Polynomial.eval₂ b.toRingHom (a RatFunc.X) Polynomial.X = _
        rw [Polynomial.eval₂_X]
    exact DFunLike.congr_fun h p
  let f := IsScalarTower.toAlgHom P K U
  let j := Algebra.TensorProduct.lift (Algebra.ofId (RatFunc P) U) f
    (fun _ _ => Commute.all _ _)
  have hcomp : j.toRingHom.comp φ = m := by
    apply Polynomial.ringHom_ext
    · intro c
      change j (φ (Polynomial.C c)) = _
      rw [hc, Algebra.TensorProduct.lift_tmul, map_one, one_mul, hC]
      rfl
    · change j (φ Polynomial.X) = _
      change j (Polynomial.eval₂ b.toRingHom (a RatFunc.X) Polynomial.X) = _
      rw [Polynomial.eval₂_X]
      change j (algebraMap (RatFunc P) (RatFunc P ⊗[P] K) RatFunc.X) = _
      rw [j.commutes, hX]
  have zero (x) (hx : j x = 0) : x = 0 := by
    obtain ⟨d, hd, p, he⟩ := dcClear x φ hc hp
    have hp0 : p = 0 := by
      apply hm
      rw [map_zero, ← hcomp]
      change j (φ p) = _
      rw [← he, map_mul, hx, mul_zero]
    let t := algebraMap (Polynomial P) (RatFunc P) d
    have ht : t ≠ 0 := fun h => hd ((IsFractionRing.injective (Polynomial P) (RatFunc P))
      (h.trans (map_zero _).symm))
    rw [hp0, map_zero] at he
    change a t * x = 0 at he
    have e := congrArg (fun y => a t⁻¹ * y) he
    simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ ht, map_one, one_mul, mul_zero] using e
  refine ⟨j, fun x y h => sub_eq_zero.mp (zero (x - y) (by rw [map_sub, h, sub_self])), ?_⟩
  intro c
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

end ScalarDomain

section Fractions
open scoped TensorProduct

private theorem dcTensorEmbedding {P K T U D F : Type u}
    [Field P] [Field K] [Field T] [Field U] [Field D] [Field F]
    [Algebra P T] [Algebra P K] [Algebra T U] [Algebra T D] [Algebra P D]
    [IsScalarTower P T D] [Algebra U F] [Algebra K U]
    (j : T ⊗[P] K →ₐ[T] U) (hj : Function.Injective j)
    (hj' : ∀ c : K, j (1 ⊗ₜ[P] c) = algebraMap K U c)
    (e : D →+* F) (q : U ⊗[T] D ≃ₐ[U] F)
    (hq : ∀ y x, q (y ⊗ₜ[T] x) = algebraMap U F y * e x) :
    ∃ m : D ⊗[P] K →+* F, Function.Injective m ∧
      ∀ x c, m (x ⊗ₜ[P] c) = algebraMap U F (algebraMap K U c) * e x := by
  let a := (Algebra.TensorProduct.cancelBaseChange P T T D K).symm
  let t := Algebra.TensorProduct.map (AlgHom.id T D) j
  have ht : Function.Injective t :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := D) j.toLinearMap hj
  let d := Algebra.TensorProduct.comm T D U
  let m := q.toRingEquiv.toRingHom.comp
    (d.toRingEquiv.toRingHom.comp (t.toRingHom.comp a.toRingEquiv.toRingHom))
  refine ⟨m, q.injective.comp (d.injective.comp (ht.comp a.injective)), ?_⟩
  intro x c
  change q (d (t (a (x ⊗ₜ[P] c)))) = _
  rw [Algebra.TensorProduct.cancelBaseChange_symm_tmul,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.comm_tmul, hq, hj']
  rfl

private theorem dcAsFraction {A F : Type u} [CommRing A] [Field F] (m : A →+* F)
    (h : ∀ L : Subfield F, (∀ x, m x ∈ L) → L = ⊤) (x : F) :
    ∃ a b : A, m b ≠ 0 ∧ x * m b = m a := by
  let L : Subfield F :=
    { carrier := {z | ∃ a b : A, m b ≠ 0 ∧ z * m b = m a}
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro y z ⟨a, b, hb, ha⟩ ⟨c, d, hd, hc⟩
        refine ⟨a*d+c*b, b*d, by rw [map_mul]; exact mul_ne_zero hb hd, ?_⟩
        rw [map_mul, map_add, map_mul, map_mul, ← ha, ← hc]
        ring
      neg_mem' := by
        rintro y ⟨a, b, hb, ha⟩
        exact ⟨-a, b, hb, by rw [map_neg, neg_mul, ha]⟩
      mul_mem' := by
        rintro y z ⟨a, b, hb, ha⟩ ⟨c, d, hd, hc⟩
        refine ⟨a*c, b*d, by rw [map_mul]; exact mul_ne_zero hb hd, ?_⟩
        rw [map_mul, map_mul, ← ha, ← hc]
        ring
      inv_mem' := by
        rintro y ⟨a, b, hb, ha⟩
        by_cases hy : y = 0
        · exact ⟨0, 1, by simp, by simp [hy]⟩
        exact ⟨b, a, by rw [← ha]; exact mul_ne_zero hy hb, by rw [← ha, inv_mul_cancel_left₀ hy]⟩ }
  have htop := h L (fun y => ⟨y, 1, by simp, by simp⟩)
  have hx : x ∈ L := by rw [htop]; exact Subfield.mem_top _
  exact hx

private theorem dcFractionGeneration {P K D F : Type u} [Field P] [Field K] [Field D] [Field F]
    [Algebra P D] [Algebra P K] [Algebra (RatFunc K) F]
    (m : D ⊗[P] K →+* F) (e : D →+* F)
    (hm : ∀ x c, m (x ⊗ₜ[P] c) =
      algebraMap (RatFunc K) F (algebraMap K (RatFunc K) c) * e x)
    (hx : ∃ x, e x = algebraMap (RatFunc K) F RatFunc.X)
    (hg : IntermediateField.adjoin (RatFunc K) (Set.range e) = ⊤) :
    ∀ L : Subfield F, (∀ x, m x ∈ L) → L = ⊤ := by
  intro L h
  have hD (x) : e x ∈ L := by
    simpa only [hm, map_one, one_mul] using h (x ⊗ₜ[P] (1 : K))
  have hK (c) : algebraMap (RatFunc K) F (algebraMap K (RatFunc K) c) ∈ L := by
    simpa only [hm, map_one, mul_one] using h ((1 : D) ⊗ₜ[P] c)
  have hX : algebraMap (RatFunc K) F RatFunc.X ∈ L := by
    obtain ⟨x, he⟩ := hx
    rw [← he]
    exact hD x
  have hpoly (p : Polynomial K) : algebraMap (RatFunc K) F
      (algebraMap (Polynomial K) (RatFunc K) p) ∈ L := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, map_add]
      exact L.add_mem hp hq
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, map_mul, map_pow, ← RatFunc.algebraMap_eq_C]
      exact L.mul_mem (hK c) (L.pow_mem hX n)
  have hU (u : RatFunc K) : algebraMap (RatFunc K) F u ∈ L := by
    rw [← RatFunc.num_div_denom u, map_div₀]
    exact L.div_mem (hpoly _) (hpoly _)
  let E : IntermediateField (RatFunc K) F :=
    { L with algebraMap_mem' := hU }
  have he : IntermediateField.adjoin (RatFunc K) (Set.range e) ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨x, rfl⟩
    exact hD x
  rw [hg] at he
  exact top_unique (fun _ _ => he IntermediateField.mem_top)

private theorem dcSpecFraction {A F : Type u} [CommRing A] [Field F] (m : A →+* F)
    (hinj : Function.Injective m)
    (h : ∀ L : Subfield F, (∀ x, m x ∈ L) → L = ⊤) :
    IsDominant (Spec.map (CommRingCat.ofHom m)) ∧
    IsPreimmersion (Spec.map (CommRingCat.ofHom m)) := by
  let : Algebra A F := m.toAlgebra
  have : FaithfulSMul A F := by
    constructor
    intro a b he
    apply hinj
    have e := he (1 : F)
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one] at e
    exact e
  have : IsFractionRing A F := by
    apply IsFractionRing.of_field
    intro x
    obtain ⟨a, b, hb, he⟩ := dcAsFraction m h x
    exact ⟨a, b, (eq_div_iff hb).mpr he⟩
  refine ⟨?_, IsPreimmersion.of_isLocalization (nonZeroDivisors A)⟩
  apply isDominant_of_of_appTop_injective
  let R := CommRingCat.of A
  let S := CommRingCat.of F
  let u := CommRingCat.ofHom m
  let v := (Spec.map u).appTop
  have hv : v = (Scheme.ΓSpecIso R).hom ≫ u ≫ (Scheme.ΓSpecIso S).inv := by
    rw [Scheme.ΓSpecIso_inv_naturality, Iso.hom_inv_id_assoc]
  change Function.Injective (fun x => v x)
  rw [hv]
  intro x y he
  have inj {B C : CommRingCat} (i : B ≅ C) : Function.Injective (fun z => i.hom z) := by
    intro a b h'
    calc
      a = i.inv (i.hom a) := (ConcreteCategory.congr_hom i.hom_inv_id a).symm
      _ = i.inv (i.hom b) := congrArg (fun x => i.inv x) h'
      _ = b := ConcreteCategory.congr_hom i.hom_inv_id b
  exact inj (Scheme.ΓSpecIso R) (hinj (inj (Scheme.ΓSpecIso S).symm he))

end Fractions

section GenericComparison
open scoped TensorProduct
open CategoryTheory.Limits

private theorem dcSpectrumPair {P K D F : Type u}
    [Field P] [Field K] [Field D] [Field F] [Algebra P K] [Algebra P D]
    [Algebra (RatFunc K) F] (e : D →+* F) (m : D ⊗[P] K →+* F)
    (hi : Function.Injective m)
    (hm : ∀ x c, m (x ⊗ₜ[P] c) =
      algebraMap (RatFunc K) F (algebraMap K (RatFunc K) c) * e x)
    (hx : ∃ x, e x = algebraMap (RatFunc K) F RatFunc.X)
    (hg : IntermediateField.adjoin (RatFunc K) (Set.range e) = ⊤) :
    let d := Spec.map (CommRingCat.ofHom (algebraMap P D))
    let w := Spec.map (CommRingCat.ofHom (algebraMap P K))
    let c := (algebraMap (RatFunc K) F).comp (algebraMap K (RatFunc K))
    ∃ φ : Spec (CommRingCat.of F) ⟶ pullback d w,
      IsDominant φ ∧ IsPreimmersion φ ∧
      φ ≫ pullback.fst d w = Spec.map (CommRingCat.ofHom e) ∧
      φ ≫ pullback.snd d w = Spec.map (CommRingCat.ofHom c) := by
  obtain ⟨hdom, hpre⟩ := dcSpecFraction m hi (dcFractionGeneration m e hm hx hg)
  refine ⟨Spec.map (CommRingCat.ofHom m) ≫ (pullbackSpecIso P D K).inv,
    inferInstance, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
    have he : m.comp (Algebra.TensorProduct.includeLeftRingHom (R := P) (A := D) (B := K)) = e := by
      apply RingHom.ext
      intro x
      change m (x ⊗ₜ[P] (1 : K)) = _
      rw [hm, map_one, map_one, one_mul]
    exact congrArg (fun s : D →+* F => Spec.map (CommRingCat.ofHom s)) he
  · rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]
    have he : m.comp (Algebra.TensorProduct.includeRight (R := P) (A := D) (B := K)).toRingHom =
        (algebraMap (RatFunc K) F).comp (algebraMap K (RatFunc K)) := by
      apply RingHom.ext
      intro c
      change m ((1 : D) ⊗ₜ[P] c) = _
      rw [hm, map_one, mul_one]
      rfl
    exact congrArg (fun s : K →+* F => Spec.map (CommRingCat.ofHom s)) he

private theorem dcPointTransfer {Z W N S T U : Scheme.{u}}
    (b : N ⟶ S) (g : T ⟶ S) (h : U ⟶ T) [Flat g] [Flat h]
    (u : W ⟶ N) [QuasiCompact u] [IsSchemeTheoreticallyDominant u] [IsPreimmersion u]
    {d : W ⟶ S} {w : U ⟶ S}
    (hd : u ≫ b = d) (hw : h ≫ g = w)
    (φ : Z ⟶ pullback d w) [IsDominant φ] [IsPreimmersion φ] :
    let C := (Over.pullback g).obj (Over.mk b)
    let X := (Over.pullback h).obj C
    ∃ η : Z ⟶ X.left, IsDominant η ∧ SurjectiveOnStalks η ∧
      η ≫ X.hom = φ ≫ pullback.snd d w ∧
      η ≫ pullback.fst C.hom h ≫ pullback.fst b g = φ ≫ pullback.fst d w ≫ u := by
  let C := (Over.pullback g).obj (Over.mk b)
  let X := (Over.pullback h).obj C
  let p := pullback.fst C.hom h ≫ pullback.fst b g
  have hp : IsPullback p X.hom b (h ≫ g) :=
    (IsPullback.of_hasPullback C.hom h).paste_horiz (IsPullback.of_hasPullback b g)
  have hp' : IsPullback (pullback.fst u p) (pullback.snd u p ≫ X.hom) d w := by
    rw [← hd, ← hw]
    exact (IsPullback.of_hasPullback u p).paste_vert hp
  have : Flat p := by unfold p; infer_instance
  have : IsSchemeTheoreticallyDominant (pullback.snd u p) :=
    IsSchemeTheoreticallyDominant.pullbackSnd u p
  refine ⟨φ ≫ hp'.isoPullback.inv ≫ pullback.snd u p, inferInstance, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, hp'.isoPullback_inv_snd]
  · change (φ ≫ hp'.isoPullback.inv ≫ pullback.snd u p) ≫ p = _
    rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc hp'.isoPullback.inv,
      hp'.isoPullback_inv_fst]

end GenericComparison
section AbsoluteDomain

open scoped TensorProduct

/- Two nonzero alleged zero-divisors over a field extension use just
finitely many basis coefficients. Include their inverses among the
generators before specializing to an algebraically closed field. -/
private theorem dcSpecialize {P K R : Type u} [Field P] [Field K] [IsAlgClosed K]
    [Algebra P K] [CommRing R] [Nontrivial R] [Algebra P R] [Algebra.FiniteType P R] :
    Nonempty (R →ₐ[P] K) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType P (R ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ P m) (Ideal.Quotient.mkₐ_surjective P m)
  have : Module.Finite P (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing P _
  exact ⟨(IsAlgClosed.lift (R := P) (S := R ⧸ m) (M := K)).comp (Ideal.Quotient.mkₐ P m)⟩

private theorem dcCoeffRange {ι : Type u} {M : Type u} [Field M] (a : ι →₀ M) :
    (Set.range a).Finite := by
  refine ((a.support.finite_toSet.image a).insert 0).subset ?_
  rintro _ ⟨i, rfl⟩
  by_cases hi : a i = 0
  · exact Or.inl hi
  exact Or.inr ⟨i, Finsupp.mem_support_iff.mpr hi, rfl⟩

private theorem dcBasisSum {P M D ι : Type u} [Field P] [Field M] [Field D]
    [Algebra P M] [Algebra P D] (b : Module.Basis ι P D) (x : M ⊗[P] D) :
    ∃ a : ι →₀ M, ∑ i ∈ a.support, (a i) ⊗ₜ[P] (b i) = x := by
  let a := (b.baseChange M).repr x
  refine ⟨a, ?_⟩
  have he := (b.baseChange M).linearCombination_repr x
  rw [Finsupp.linearCombination_apply] at he
  change ∑ i ∈ a.support, a i • (b.baseChange M) i = x at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro i _
  rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private theorem dcNonzeroSpecialization
    {P M K D ι : Type u} [Field P] [Field M] [Field K] [Field D]
    [Algebra P M] [Algebra P K] [Algebra P D]
    (b : Module.Basis ι P D) (R : Subalgebra P M)
    (f : R →ₐ[P] K) (a : ι →₀ M) (ha : a ≠ 0)
    (hr : ∀ i, a i ∈ R) (hinv : ∀ i, (a i)⁻¹ ∈ R) :
    Algebra.TensorProduct.map f (AlgHom.id P D)
      (∑ i ∈ a.support, (⟨a i, hr i⟩ : R) ⊗ₜ[P] b i) ≠ 0 := by
  intro hz
  let c : ι → R := fun i => ⟨a i, hr i⟩
  have h : ∑ i ∈ a.support, f (c i) • (b.baseChange K) i = 0 := by
    rw [← hz, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        Algebra.TensorProduct.map_tmul]
    rfl
  have hzero := (linearIndependent_iff'.mp (b.baseChange K).linearIndependent) _ _ h
  apply ha
  ext i
  change a i = 0
  by_contra hi
  have he : c i * (⟨(a i)⁻¹, hinv i⟩ : R) = 1 := Subtype.ext (mul_inv_cancel₀ hi)
  have e := congrArg f he
  rw [map_mul, map_one, hzero i (Finsupp.mem_support_iff.mpr hi), zero_mul] at e
  exact zero_ne_one e

private theorem dcAbsDomain {P K D : Type u} [Field P] [Field K] [Field D]
    [IsAlgClosed K] [Algebra P K] [Algebra P D] (h : IsDomain (K ⊗[P] D))
    (M : Type u) [Field M] [Algebra P M] : IsDomain (M ⊗[P] D) := by
  classical
  let b := Module.Free.chooseBasis P D
  suffices NoZeroDivisors (M ⊗[P] D) by exact NoZeroDivisors.to_isDomain _
  constructor
  intro x y hxy
  by_contra! hne
  obtain ⟨a, rfl⟩ := dcBasisSum b x
  obtain ⟨d, rfl⟩ := dcBasisSum b y
  let S := Set.range a ∪ Set.range d
  let S' := S ∪ (fun z : M => z⁻¹) '' S
  have hS : S.Finite := (dcCoeffRange a).union (dcCoeffRange d)
  let R := Algebra.adjoin P S'
  have : Algebra.FiniteType P R :=
    Algebra.FiniteType.adjoin_of_finite (hS.union (hS.image _))
  obtain ⟨f⟩ := dcSpecialize (P := P) (K := K) (R := R)
  have ha (i) : a i ∈ R := Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))
  have hd (i) : d i ∈ R := Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
  let u := ∑ i ∈ a.support, (⟨a i, ha i⟩ : R) ⊗ₜ[P] (b i)
  let v := ∑ i ∈ d.support, (⟨d i, hd i⟩ : R) ⊗ₜ[P] (b i)
  let g := Algebra.TensorProduct.map R.val (AlgHom.id P D)
  have hg : Function.Injective g :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := D) R.val.toLinearMap
      (fun _ _ h => Subtype.ext h)
  have hzero : u * v = 0 := by
    apply hg
    rw [map_mul, map_zero]
    simp only [u, v, g, map_sum, Algebra.TensorProduct.map_tmul]
    exact hxy
  have h₁ : Algebra.TensorProduct.map f (AlgHom.id P D) u ≠ 0 := by
    apply dcNonzeroSpecialization b R f a _ ha
    · intro i
      exact Algebra.subset_adjoin (Or.inr ⟨a i, Or.inl ⟨i, rfl⟩, rfl⟩)
    · intro he
      apply hne.1
      simp [he]
  have h₂ : Algebra.TensorProduct.map f (AlgHom.id P D) v ≠ 0 := by
    apply dcNonzeroSpecialization b R f d _ hd
    · intro i
      exact Algebra.subset_adjoin (Or.inr ⟨d i, Or.inr ⟨i, rfl⟩, rfl⟩)
    · intro he
      apply hne.2
      simp [he]
  apply mul_ne_zero h₁ h₂
  rw [← map_mul, hzero, map_zero]

end AbsoluteDomain
open scoped TensorProduct in
private theorem dcGenericGI {P K D F : Type u} [Field P] [Field K] [Field D] [Field F]
    [Algebra P K] [IsAlgClosed K] [Algebra (RatFunc P) D] [Algebra (RatFunc K) F]
    [FiniteDimensional (RatFunc P) D] [FiniteDimensional (RatFunc K) F]
    (j : RatFunc P →+* RatFunc K) (hx : j RatFunc.X = RatFunc.X)
    (hc : ∀ x, j (algebraMap P (RatFunc P) x) =
      algebraMap K (RatFunc K) (algebraMap P K x))
    (e : D →+* F) (he : ∀ t, e (algebraMap (RatFunc P) D t) =
      algebraMap (RatFunc K) F (j t))
    (hg : IntermediateField.adjoin (RatFunc K) (Set.range e) = ⊤)
    (hd : Module.finrank (RatFunc P) D = Module.finrank (RatFunc K) F) :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom
      ((algebraMap (RatFunc P) D).comp (algebraMap P (RatFunc P))))) := by
  let T := RatFunc P
  let U := RatFunc K
  let : Algebra T U := j.toAlgebra
  let : Algebra P D := ((algebraMap T D).comp (algebraMap P T)).toAlgebra
  have : IsScalarTower P T D :=
    IsScalarTower.of_algebraMap_eq (R := P) (S := T) (A := D) fun _ => rfl
  obtain ⟨q, _⟩ := dcTensor (T := T) (U := U) e he hg hd
  obtain ⟨m, hm, _⟩ := dcRationalInjective (P := P) (K := K)
    (algebraMap (Polynomial K) U) (IsFractionRing.injective (Polynomial K) U)
    (fun c => by rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C])
    (hx.trans RatFunc.algebraMap_X.symm) hc
  have hdom : IsDomain (K ⊗[P] D) := dcDomainTower m hm q
  apply dcGenericIntegral P D
  intro M _ _
  have : IsDomain (M ⊗[P] D) := dcAbsDomain hdom M
  let t := Algebra.TensorProduct.comm P D M
  exact Function.Injective.isDomain t t.injective

private theorem dcNormGI {P T D : Type u} [Field P] [Field T] [Field D]
    [Algebra P T] [Algebra T D]
    {Y : Scheme.{u}} (b : Y ⟶ Spec (CommRingCat.of P))
    (z : Spec (CommRingCat.of T) ⟶ Y)
    (hz : z ≫ b = Spec.map (CommRingCat.ofHom (algebraMap P T)))
    (f : Spec (CommRingCat.of D) ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (hf : f = Spec.map (CommRingCat.ofHom (algebraMap T D)) ≫ z)
    (h : GeometricallyIntegral (Spec.map (CommRingCat.ofHom
      ((algebraMap T D).comp (algebraMap P T))))) :
    GeometricallyIntegral (f.fromNormalization ≫ b) := by
  have : IsSchemeTheoreticallyDominant f.toNormalization :=
    IsSchemeTheoreticallyDominant.of_isDominant _
  apply dcIntegralTransport f.toNormalization
  rw [← Category.assoc, f.toNormalization_fromNormalization, hf, Category.assoc, hz,
    ← Spec.map_comp]
  exact h

/- A geometric generic stalk supplies all field maps needed for the
automorphism comparison. -/
private theorem dcStalkLift {S : Scheme.{u}} (X : Over S)
    {F : Type u} [Field F] (x : X.left) (hx : IsGenericPoint x Set.univ)
    (i : Spec (CommRingCat.of F) ≅ Spec (X.left.presheaf.stalk x))
    (a : Aut X) :
    ∃ s : F →+* F, dcSpecMap s ≫ i.hom ≫ X.left.fromSpecStalk x =
      (i.hom ≫ X.left.fromSpecStalk x) ≫ a.inv.left := by
  let u : X.left ⟶ X.left := a.inv.left
  have h : u (a.hom.left x) = x := by
    have e : a.hom.left ≫ u = 𝟙 _ := congrArg (fun t : X ⟶ X => t.left) a.hom_inv_id
    change (a.hom.left ≫ u) x = _
    rw [e]
    rfl
  have hspec := (hx.specializes (Set.mem_univ (a.hom.left x))).map u.continuous
  change u x ⤳ u (a.hom.left x) at hspec
  rw [h] at hspec
  let r := Spec.map (u.stalkMap x) ≫ Spec.map (X.left.presheaf.stalkSpecializes hspec)
  have hr : r ≫ X.left.fromSpecStalk x = X.left.fromSpecStalk x ≫ u := by
    unfold r
    rw [Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
  let R := Opposite.op (CommRingCat.of F)
  have hs' : ∃ s : R ⟶ R, Scheme.Spec.map s = i.hom ≫ r ≫ i.inv :=
    Scheme.Spec.map_surjective _
  obtain ⟨s, hs⟩ := hs'
  refine ⟨s.unop.hom, ?_⟩
  change Scheme.Spec.map s ≫ i.hom ≫ X.left.fromSpecStalk x =
    (i.hom ≫ X.left.fromSpecStalk x) ≫ u
  rw [hs, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hr, Category.assoc]

private theorem dcStalkAction {S : Scheme.{u}} (X : Over S)
    [AlgebraicGeometry.IsReduced X.left] [IsSeparated X.hom]
    {F : Type u} [Field F] (η : Spec (CommRingCat.of F) ⟶ X.left)
    (hη : ∃ (x : X.left) (_ : IsGenericPoint x Set.univ)
      (i : Spec (CommRingCat.of F) ≅ Spec (X.left.presheaf.stalk x)),
      η = i.hom ≫ X.left.fromSpecStalk x) :
    Mono η ∧ (∀ a b : Aut X, η ≫ a.inv.left = η ≫ b.inv.left → a = b) ∧
      (∀ a : Aut X, ∃ s : F →+* F, dcSpecMap s ≫ η = η ≫ a.inv.left) := by
  obtain ⟨x, hx, i, rfl⟩ := hη
  refine ⟨inferInstance, ?_, dcStalkLift X x hx i⟩
  intro a b h
  have : IsDominant (X.left.fromSpecStalk x) := by
    constructor
    intro y
    have hx' : x ∈ Set.range (X.left.fromSpecStalk x) :=
      ⟨_, Scheme.fromSpecStalk_closedPoint (X := X.left) (x := x)⟩
    have hy : y ∈ closure ({x} : Set X.left) := by
      rw [show closure ({x} : Set X.left) = Set.univ from hx]
      exact Set.mem_univ y
    exact closure_mono (Set.singleton_subset_iff.mpr hx') hy
  apply Iso.ext_inv
  ext1
  rw [Category.assoc, Category.assoc] at h
  have he := (cancel_epi i.hom).mp h
  exact ext_of_isDominant_of_isSeparated X.hom
    ((Over.w a.inv).trans (Over.w b.inv).symm) (X.left.fromSpecStalk x) he

/- A lift through two consecutive changes of base is determined by
its map to the original normalization and its map to the final base. -/
open CategoryTheory.Limits in
private theorem dcPullbackProjection {S T : Scheme.{u}} (g : T ⟶ S) (Y : Over S)
    (a : Aut Y) :
    ((Over.pullback g).mapIso a).inv.left ≫ pullback.fst Y.hom g =
      pullback.fst Y.hom g ≫ a.inv.left := by
  have e := Over.pullback_map_left g Y (k := a.inv)
  exact (congrArg (fun m => m ≫ pullback.fst Y.hom g) e).trans
    (pullback.lift_fst _ _ _)

open CategoryTheory.Limits in
private theorem dcPullbackAction {S T U Z : Scheme.{u}} (g : T ⟶ S) (h : U ⟶ T)
    (Y : Over S) (a : Aut Y) (v : Z ⟶ Z)
    (η : Z ⟶ ((Over.pullback h).obj ((Over.pullback g).obj Y)).left)
    (hb : v ≫ η ≫ ((Over.pullback h).obj ((Over.pullback g).obj Y)).hom =
       η ≫ ((Over.pullback h).obj ((Over.pullback g).obj Y)).hom)
    (hp : v ≫ η ≫ pullback.fst ((Over.pullback g).obj Y).hom h ≫ pullback.fst Y.hom g =
      η ≫ pullback.fst ((Over.pullback g).obj Y).hom h ≫ pullback.fst Y.hom g ≫ a.inv.left) :
    v ≫ η = η ≫ ((Over.pullback h).mapIso ((Over.pullback g).mapIso a)).inv.left := by
  let P := (Over.pullback g).obj Y
  let X := (Over.pullback h).obj P
  let b : Aut P := (Over.pullback g).mapIso a
  let c : Aut X := (Over.pullback h).mapIso b
  let p := pullback.fst P.hom h
  let q := pullback.fst Y.hom g
  change v ≫ η = η ≫ c.inv.left
  have h₁ : c.inv.left ≫ p = p ≫ b.inv.left := dcPullbackProjection h P b
  have h₂ : b.inv.left ≫ q = q ≫ a.inv.left := dcPullbackProjection g Y a
  have h₃ : p ≫ P.hom = X.hom ≫ h := pullback.condition
  have h₄ : c.inv.left ≫ X.hom = X.hom := Over.w c.inv
  have hs : (v ≫ η) ≫ X.hom = (η ≫ c.inv.left) ≫ X.hom := by
    rw [Category.assoc, Category.assoc, h₄]
    exact hb
  refine pullback.hom_ext (f := P.hom) (g := h) ?_ hs
  refine pullback.hom_ext (f := Y.hom) (g := g) ?_ ?_
  · change ((v ≫ η) ≫ p) ≫ q = ((η ≫ c.inv.left) ≫ p) ≫ q
    rw [Category.assoc η c.inv.left p, h₁, Category.assoc, Category.assoc,
      Category.assoc, Category.assoc, h₂]
    exact hp
  · change ((v ≫ η) ≫ p) ≫ P.hom = ((η ≫ c.inv.left) ≫ p) ≫ P.hom
    rw [Category.assoc, Category.assoc (η ≫ _), h₃, ← Category.assoc, hs, Category.assoc]

private theorem dcSpecSquare {L M : Type u} [Field L] [Field M]
    (s : M →+* M) (e : L →+* M) (t : L →+* L)
    (he : ∀ x, s (e x) = e (t x)) :
    dcSpecMap s ≫ Spec.map (CommRingCat.ofHom e) =
      Spec.map (CommRingCat.ofHom e) ≫ dcSpecMap t := by
  have hst : s.comp e = e.comp t := RingHom.ext he
  unfold dcSpecMap
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun w : L →+* M => Spec.map (CommRingCat.ofHom w)) hst

private theorem dcSpecFixed {L M : Type u} [Field L] [Field M]
    (s : M →+* M) (e : L →+* M) (he : ∀ x, s (e x) = e x) :
    dcSpecMap s ≫ Spec.map (CommRingCat.ofHom e) = Spec.map (CommRingCat.ofHom e) := by
  have hst : s.comp e = e := RingHom.ext he
  unfold dcSpecMap
  rw [← Spec.map_comp]
  exact congrArg (fun w : L →+* M => Spec.map (CommRingCat.ofHom w)) hst

private theorem dcSpecInverse {L : Type u} [Field L] (s : L ≃+* L) :
    dcSpecMap s.toRingHom ≫ dcSpecMap s.symm.toRingHom = 𝟙 _ := by
  have he : s.toRingHom.comp s.symm.toRingHom = RingHom.id _ := RingHom.ext s.apply_symm_apply
  rw [← dcSpecMapComp, he]
  exact Spec.map_id _

private theorem dcNormFieldLift {T F₀ F : Type u} [Field T] [Field F₀] [Field F]
    [Algebra T F₀] {Y S : Scheme.{u}} (f : Spec (CommRingCat.of F₀) ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (b : Y ⟶ S)
    (z : Spec (CommRingCat.of T) ⟶ Y)
    (hf : f = Spec.map (CommRingCat.ofHom (algebraMap T F₀)) ≫ z)
    (e : F₀ →+* F) (σ : F ≃+* F) (w : F₀ ≃ₐ[T] F₀)
    (hw : ∀ x, e (w x) = σ (e x)) :
    ∃ a : Aut (Over.mk (f.fromNormalization ≫ b)),
      dcSpecMap σ.toRingHom ≫ Spec.map (CommRingCat.ofHom e) ≫ f.toNormalization =
        Spec.map (CommRingCat.ofHom e) ≫ f.toNormalization ≫ a.inv.left := by
  have fix (v : F₀ ≃ₐ[T] F₀) : dcSpecMap v.toRingEquiv.toRingHom ≫ f = f := by
    rw [hf, ← Category.assoc, dcSpecFixed _ _ v.commutes]
  obtain ⟨a, ha⟩ := dcNormLift f b _ _ (dcSpecInverse w.toRingEquiv)
    (dcSpecInverse w.symm.toRingEquiv) (fix w) (fix w.symm)
  refine ⟨a, ?_⟩
  rw [ha, ← Category.assoc, dcSpecSquare σ.toRingHom e w.toRingEquiv.toRingHom
    (fun x => (hw x).symm), Category.assoc]

/- Geometric input, without any reference to groups or actions.
The last equality fixes the embedding of the smaller field at the
geometric generic point. -/
open CategoryTheory.Limits in
private def dcGeometry (k : Type u) [Field k] {T F₀ F : Type u} [Field T] [Field F₀]
    [Field F] [Algebra T F₀] (e : F₀ →+* F) (c : AlgebraicClosure k →+* F)
    {S : Scheme.{u}} (g : Spec (CommRingCat.of k) ⟶ S) : Prop :=
  let h := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  ∃ (Y : Scheme.{u}) (b : Y ⟶ S) (z : Spec (CommRingCat.of T) ⟶ Y)
    (f : Spec (CommRingCat.of F₀) ⟶ Y) (_ : QuasiCompact f) (_ : QuasiSeparated f),
    f = Spec.map (CommRingCat.ofHom (algebraMap T F₀)) ≫ z ∧
    let N := Over.mk (f.fromNormalization ≫ b)
    let C := (Over.pullback g).obj N
    let X := (Over.pullback h).obj C
    Smooth N.hom ∧ IsProper N.hom ∧ GeometricallyIntegral N.hom ∧
    topologicalKrullDim C.left = 1 ∧
    ∃ (x : X.left) (_ : IsGenericPoint x Set.univ)
      (d : Spec (CommRingCat.of F) ≅ Spec (X.left.presheaf.stalk x)),
      let η := d.hom ≫ X.left.fromSpecStalk x
      η ≫ X.hom = Spec.map (CommRingCat.ofHom c) ∧
      η ≫ pullback.fst C.hom h ≫ pullback.fst N.hom g =
        Spec.map (CommRingCat.ofHom e) ≫ f.toNormalization

open CategoryTheory.Limits in
private theorem dcFromGeometry (k : Type u) [Field k] {T F₀ F : Type u} [Field T] [Field F₀]
    [Field F] [Algebra T F₀] [Algebra (RatFunc (AlgebraicClosure k)) F]
    {G : Type u} [Group G] (i : G →* (F ≃+* F)) (e : F₀ →+* F)
    {S : Scheme.{u}} (g : Spec (CommRingCat.of k) ⟶ S)
    (hc : ∀ a (x : AlgebraicClosure k), i a (algebraMap (RatFunc (AlgebraicClosure k)) F
      (algebraMap (AlgebraicClosure k) (RatFunc (AlgebraicClosure k)) x)) =
      algebraMap (RatFunc (AlgebraicClosure k)) F
      (algebraMap (AlgebraicClosure k) (RatFunc (AlgebraicClosure k)) x))
    (ht : ∀ a, ∃ w : F₀ ≃ₐ[T] F₀, ∀ x, e (w x) = i a (e x))
    (hgeom : dcGeometry k (T := T) e ((algebraMap (RatFunc (AlgebraicClosure k)) F).comp
      (algebraMap (AlgebraicClosure k) (RatFunc (AlgebraicClosure k)))) g) :
    dcPointed k F i := by
  let c := (algebraMap (RatFunc (AlgebraicClosure k)) F).comp
    (algebraMap (AlgebraicClosure k) (RatFunc (AlgebraicClosure k)))
  let h := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  obtain ⟨Y, b, z, f, hqc, hqs, hf, hsm, hpr, hgi, hdim, x, hx, d, hb, hp⟩ := hgeom
  let N := Over.mk (f.fromNormalization ≫ b)
  let C := (Over.pullback g).obj N
  let X := (Over.pullback h).obj C
  let η := d.hom ≫ X.left.fromSpecStalk x
  have hcsm : Smooth C.hom := by
    change Smooth (pullback.snd N.hom g)
    infer_instance
  have hcpr : IsProper C.hom := by
    change IsProper (pullback.snd N.hom g)
    infer_instance
  have hcgi : GeometricallyIntegral C.hom := by
    change GeometricallyIntegral (pullback.snd N.hom g)
    infer_instance
  have : IsSeparated X.hom := by
    change IsSeparated (pullback.snd C.hom h)
    infer_instance
  have : AlgebraicGeometry.IsReduced X.left := by
    change AlgebraicGeometry.IsReduced (pullback C.hom h)
    infer_instance
  obtain ⟨hm, hsep, hgen⟩ := dcStalkAction X η ⟨x, hx, d, rfl⟩
  refine ⟨C.left, C.hom, hcsm, hcpr, hcgi, hdim, η, hm, hb, hsep, hgen, ?_⟩
  intro a
  obtain ⟨w, hw⟩ := ht a
  obtain ⟨t, he⟩ := dcNormFieldLift f b z hf e (i a) w hw
  refine ⟨(Over.pullback g).mapIso t, dcPullbackAction g h N t _ η ?_ ?_⟩
  · change η ≫ X.hom = Spec.map (CommRingCat.ofHom c) at hb
    rw [hb]
    exact dcSpecFixed (i a).toRingHom c (hc a)
  · change η ≫ pullback.fst C.hom h ≫ pullback.fst N.hom g =
      Spec.map (CommRingCat.ofHom e) ≫ f.toNormalization at hp
    change dcSpecMap (i a).toRingHom ≫ η ≫ pullback.fst C.hom h ≫ pullback.fst N.hom g =
      η ≫ pullback.fst C.hom h ≫ pullback.fst N.hom g ≫ t.inv.left
    rw [← Category.assoc (pullback.fst C.hom h), ← Category.assoc η _ t.inv.left, hp,
      Category.assoc]
    exact he

private theorem dcRationalMap {P K : Type u} [Field P] [Field K] (r : P →+* K) :
    ∃ j : RatFunc P →+* RatFunc K, j RatFunc.X = RatFunc.X ∧
      ∀ x, j (algebraMap P (RatFunc P) x) = algebraMap K (RatFunc K) (r x) := by
  let m := (algebraMap (Polynomial K) (RatFunc K)).comp (Polynomial.mapRingHom r)
  have hm : Function.Injective m :=
    (IsFractionRing.injective (Polynomial K) (RatFunc K)).comp
      (Polynomial.map_injective r r.injective)
  let j : RatFunc P →+* RatFunc K := IsFractionRing.lift hm
  have h (z : Polynomial P) : j (algebraMap (Polynomial P) (RatFunc P) z) =
      algebraMap (Polynomial K) (RatFunc K) (z.map r) :=
    IsFractionRing.lift_algebraMap hm z
  refine ⟨j, ?_, ?_⟩
  · simpa only [Polynomial.map_X, RatFunc.algebraMap_X] using h Polynomial.X
  · intro x
    simpa only [Polynomial.map_C, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
      using h (Polynomial.C x)

private theorem dcAtPrime (k : Type u) [Field k] (A : Recipe (ringChar k))
    (B : Label A (AlgebraicClosure k)) (hs : Function.Surjective B.act)
    {G : Type u} [Group G] (i : G →* (fixed B ≃+* fixed B))
    (hact : ∀ a, ∃ g : Deck A (AlgebraicClosure k), B.act g ∈ Subgroup.normalizer
        (A.H : Set (Equiv.Perm (Fin A.n))) ∧
        ∀ x : fixed B, (i a x).val = g x.val)
    (geom : let P := (⊥ : Subfield k)
      let K := AlgebraicClosure k
      let T := RatFunc P
      let U := RatFunc K
      ∀ (j : T →+* U), j RatFunc.X = RatFunc.X →
        (∀ x : P, j (algebraMap P T x) = algebraMap K U (algebraMap k K x.val)) →
        ∀ (F₀ : Type u) [Field F₀] [Algebra T F₀] [FiniteDimensional T F₀]
          [Algebra.IsSeparable T F₀] (e : F₀ →+* fixed B),
          (∀ t, e (algebraMap T F₀ t) = algebraMap U (fixed B) (j t)) →
          IntermediateField.adjoin U (Set.range e) = ⊤ →
          Module.finrank T F₀ = Module.finrank U (fixed B) →
          dcGeometry k (T := T) e ((algebraMap U (fixed B)).comp (algebraMap K U))
            (Spec.map (CommRingCat.ofHom P.subtype))) :
    dcPointed k (fixed B) i := by
  let P := (⊥ : Subfield k)
  let K := AlgebraicClosure k
  obtain ⟨j, hj, hc⟩ := dcRationalMap ((algebraMap k K).comp P.subtype)
  obtain ⟨F₀, inst, alg, hfd, hsep, hdeg, e, he, hgen, ht⟩ :=
    dcDescendBase B hs j _ hj i hact
  apply dcFromGeometry k i e (Spec.map (CommRingCat.ofHom P.subtype)) _ ht
    (geom j hj hc F₀ e he hgen hdeg)
  intro a x
  obtain ⟨g, _, hg⟩ := hact a
  apply Subtype.ext
  rw [hg]
  exact g.commutes _

/- Scheme construction used in the comparison. The generic point is specified
using dominance and surjectivity on stalks, without chosen actions. -/
open CategoryTheory.Limits in
private def dcCore (k : Type u) [Field k] {P T D F : Type u}
    [Field P] [Field T] [Field D] [Field F] [Algebra P T] [Algebra T D]
    (e : D →+* F) (c : AlgebraicClosure k →+* F)
    (g : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of P)) : Prop :=
  let h := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  ∃ (Y : Scheme.{u}) (b : Y ⟶ Spec (CommRingCat.of P)) (_ : IsProper b)
    (z : Spec (CommRingCat.of T) ⟶ Y),
    z ≫ b = Spec.map (CommRingCat.ofHom (algebraMap P T)) ∧
    let f := Spec.map (CommRingCat.ofHom (algebraMap T D)) ≫ z
    let N := Over.mk (f.fromNormalization ≫ b)
    let C := (Over.pullback g).obj N
    let X := (Over.pullback h).obj C
    Smooth N.hom ∧ topologicalKrullDim C.left = 1 ∧
    ∃ η : Spec (CommRingCat.of F) ⟶ X.left, IsDominant η ∧ SurjectiveOnStalks η ∧
      η ≫ X.hom = Spec.map (CommRingCat.ofHom c) ∧
      η ≫ pullback.fst C.hom h ≫ pullback.fst N.hom g =
        Spec.map (CommRingCat.ofHom e) ≫ f.toNormalization

open CategoryTheory.Limits in
private theorem dcCoreGeometry (k : Type u) [Field k] {P T D F : Type u}
    [Field P] [Field T] [Field D] [Field F] [Algebra P T] [Algebra T D]
    (e : D →+* F) (c : AlgebraicClosure k →+* F)
    (g : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of P))
    (hgi : GeometricallyIntegral (Spec.map (CommRingCat.ofHom
      ((algebraMap T D).comp (algebraMap P T)))))
    (hcore : dcCore k (T := T) e c g) :
    dcGeometry k (T := T) e c g := by
  let h := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  obtain ⟨Y, b, hb, z, hz, hsm, hd, η, hdom, hsurj, hbase, hpoint⟩ := hcore
  let f := Spec.map (CommRingCat.ofHom (algebraMap T D)) ≫ z
  let N := Over.mk (f.fromNormalization ≫ b)
  let C := (Over.pullback g).obj N
  let X := (Over.pullback h).obj C
  have : Smooth (f.fromNormalization ≫ b) := hsm
  have hpr : IsProper N.hom := dcProperNormalization f b
  have hgn : GeometricallyIntegral N.hom := dcNormGI b z hz f rfl hgi
  have : GeometricallyIntegral C.hom := by
    change GeometricallyIntegral (pullback.snd N.hom g)
    infer_instance
  have : AlgebraicGeometry.IsIntegral X.left := by
    change AlgebraicGeometry.IsIntegral (pullback C.hom h)
    infer_instance
  obtain ⟨x, hx, d, he⟩ := dcIdentifyStalk η
  refine ⟨Y, b, z, f, inferInstance, inferInstance, rfl, hsm, hpr, hgn, hd, x, hx, d, ?_⟩
  rw [he] at hbase hpoint
  exact ⟨hbase, hpoint⟩

private def dcConstruction (k : Type u) [Field k] : Prop :=
  let P := (⊥ : Subfield k)
  let K := AlgebraicClosure k
  let T := RatFunc P
  let U := RatFunc K
  PerfectField P →
  ∀ (D F : Type u) [Field D] [Field F] [Algebra T D] [Algebra U F]
    [FiniteDimensional T D] [Algebra.IsSeparable T D] [FiniteDimensional U F]
    (j : T →+* U), j RatFunc.X = RatFunc.X →
    (∀ x : P, j (algebraMap P T x) = algebraMap K U (algebraMap k K x.val)) →
    ∀ e : D →+* F, (∀ t, e (algebraMap T D t) = algebraMap U F (j t)) →
    IntermediateField.adjoin U (Set.range e) = ⊤ →
    Module.finrank T D = Module.finrank U F →
    dcCore k (T := T) e ((algebraMap U F).comp (algebraMap K U))
      (Spec.map (CommRingCat.ofHom P.subtype))

private theorem dcWithConstruction (k : Type u) [Field k] (G : Type u) [Group G] [Finite G]
    (A : Recipe (ringChar k)) (hq : Realizes A G)
    (hgeo : ∀ (L : Type u) [Field L] [IsAlgClosed L], ringChar L = ringChar k →
      ∃ B : Label A L, Function.Surjective B.act ∧ Lifts B)
    (construction : dcConstruction k) :
    let base := Spec (CommRingCat.of k)
    let extension := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
    ∃ (C : Scheme.{u}) (f : C ⟶ base),
      Smooth f ∧ IsProper f ∧ GeometricallyIntegral f ∧
        topologicalKrullDim C = 1 ∧
        Function.Injective (fun a : Aut (Over.mk f) => (Over.pullback extension).mapIso a) ∧
        ∃ i : G →* Aut (Over.mk f),
          Function.Bijective (fun g => (Over.pullback extension).mapIso (i g)) := by
  apply dcFinish k G A hq hgeo
  intro B hs hl i hi hdeck
  apply dcPointedModel k (fixed B) i
  apply dcAtPrime k A B hs i hdeck
  intro _ _ _ _ j hx hc D _ _ _ _ e he hg hd
  let P := (⊥ : Subfield k)
  let K := AlgebraicClosure k
  let : Algebra P K := ((algebraMap k K).comp P.subtype).toAlgebra
  have : FiniteDimensional (RatFunc K) (Split A K) :=
    Polynomial.IsSplittingField.finiteDimensional _ (coverPoly A (RatFunc.X : RatFunc K))
  have : FiniteDimensional (RatFunc K) (fixed B) := by infer_instance
  exact dcCoreGeometry k e _ _ (dcGenericGI (P := P) (K := K) j hx hc e he hg hd)
    (construction (dcPerfectPrime k) D (fixed B) j hx hc e he hg hd)

/- The geometric input here concerns an arbitrary finite separable
extension of the rational function field over the prime subfield. -/
private def dcLine (k : Type u) [Field k] : Prop :=
  let P := (⊥ : Subfield k)
  let T := RatFunc P
  let g := Spec.map (CommRingCat.ofHom P.subtype)
  PerfectField P →
  ∀ (D : Type u) [Field D] [Algebra T D] [FiniteDimensional T D] [Algebra.IsSeparable T D],
    ∃ (Y : Scheme.{u}) (b : Y ⟶ Spec (CommRingCat.of P)) (_ : IsProper b)
      (z : Spec (CommRingCat.of T) ⟶ Y),
      z ≫ b = Spec.map (CommRingCat.ofHom (algebraMap P T)) ∧
      let f := Spec.map (CommRingCat.ofHom (algebraMap T D)) ≫ z
      let N := Over.mk (f.fromNormalization ≫ b)
      let C := (Over.pullback g).obj N
      Smooth N.hom ∧ topologicalKrullDim C.left = 1 ∧ dcGenericChart z

private theorem dcLineConstruction (k : Type u) [Field k] (line : dcLine k) :
    dcConstruction k := by
  let P := (⊥ : Subfield k)
  let K := AlgebraicClosure k
  let T := RatFunc P
  let U := RatFunc K
  intro perf D F _ _ _ _ _ _ _ j hx hc e he hg hd
  let g := Spec.map (CommRingCat.ofHom P.subtype)
  let h := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let : Algebra P K := ((algebraMap k K).comp P.subtype).toAlgebra
  let : Algebra T U := j.toAlgebra
  let : Algebra P D := ((algebraMap T D).comp (algebraMap P T)).toAlgebra
  have : IsScalarTower P T D :=
    IsScalarTower.of_algebraMap_eq (R := P) (S := T) (A := D) fun _ => rfl
  obtain ⟨Y, b, hb, z, hz, hsm, hdim, hpre⟩ := line perf D
  let f := Spec.map (CommRingCat.ofHom (algebraMap T D)) ≫ z
  let N := Over.mk (f.fromNormalization ≫ b)
  have : IsPreimmersion f.toNormalization := dcPre z hpre
  have : IsSchemeTheoreticallyDominant f.toNormalization :=
    IsSchemeTheoreticallyDominant.of_isDominant _
  have h₁ : f.toNormalization ≫ N.hom = Spec.map (CommRingCat.ofHom (algebraMap P D)) := by
    change f.toNormalization ≫ f.fromNormalization ≫ b = _
    rw [← Category.assoc, f.toNormalization_fromNormalization]
    change (Spec.map (CommRingCat.ofHom (algebraMap T D)) ≫ z) ≫ b = _
    rw [Category.assoc, hz, ← Spec.map_comp]
    rfl
  have h₂ : h ≫ g = Spec.map (CommRingCat.ofHom (algebraMap P K)) := by
    unfold h g
    rw [← Spec.map_comp]
    rfl
  obtain ⟨q, hq⟩ := dcTensor (T := T) (U := U) e he hg hd
  obtain ⟨m, hm, hm'⟩ := dcRationalInjective (P := P) (K := K)
    (algebraMap (Polynomial K) U) (IsFractionRing.injective (Polynomial K) U)
    (fun c => by rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C])
    (hx.trans RatFunc.algebraMap_X.symm) hc
  obtain ⟨a, ha, ha'⟩ := dcTensorEmbedding m hm hm' e q hq
  have hx' : ∃ x, e x = algebraMap U F RatFunc.X :=
    ⟨algebraMap T D RatFunc.X, (he _).trans (congrArg (algebraMap U F) hx)⟩
  obtain ⟨φ, hdom, himm, hleft, hright⟩ := dcSpectrumPair e a ha ha' hx' hg
  obtain ⟨η, hdη, hsη, hbη, hpη⟩ := dcPointTransfer N.hom g h f.toNormalization h₁ h₂ φ
  refine ⟨Y, b, hb, z, hz, hsm, hdim, η, hdη, hsη, hbη.trans hright, ?_⟩
  exact hpη.trans ((Category.assoc _ _ _).symm.trans
    (congrArg (fun t => t ≫ f.toNormalization) hleft))

/- Each affine line in the cover must be over the given ground field.
This allows the chart and its map to be changed to the new base together. -/
private def dcAtlas {P : Type u} [Field P] {Y : Scheme.{u}}
    (b : Y ⟶ Spec (CommRingCat.of P)) : Prop :=
  ∀ y : Y, ∃ i : Spec (CommRingCat.of (Polynomial P)) ⟶ Y,
    IsOpenImmersion i ∧ y ∈ Set.range i ∧
      i ≫ b = Spec.map (CommRingCat.ofHom (algebraMap P (Polynomial P)))

private def dcRationalLine (k : Type u) [Field k] : Prop :=
  let P := (⊥ : Subfield k)
  let g := Spec.map (CommRingCat.ofHom P.subtype)
  ∃ (Y : Scheme.{u}) (b : Y ⟶ Spec (CommRingCat.of P)) (_ : IsProper b)
    (z : Spec (CommRingCat.of (RatFunc P)) ⟶ Y),
    z ≫ b = Spec.map (CommRingCat.ofHom (algebraMap P (RatFunc P))) ∧
    IsDominant z ∧ IsPreimmersion z ∧ dcAtlas b ∧ dcGenericChart z ∧ topologicalKrullDim (Limits.pullback b g : Scheme.{u}) = 1

private def dcSmoothNormalization (P : Type u) [Field P] : Prop :=
  PerfectField P →
  ∀ (Y : Scheme.{u}) (b : Y ⟶ Spec (CommRingCat.of P)) [IsProper b]
    (z : Spec (CommRingCat.of (RatFunc P)) ⟶ Y),
    z ≫ b = Spec.map (CommRingCat.ofHom (algebraMap P (RatFunc P))) →
    IsDominant z → IsPreimmersion z → dcAtlas b →
    ∀ (D : Type u) [Field D] [Algebra (RatFunc P) D] [FiniteDimensional (RatFunc P) D]
      [Algebra.IsSeparable (RatFunc P) D],
      let f := Spec.map (CommRingCat.ofHom (algebraMap (RatFunc P) D)) ≫ z
      Smooth (f.fromNormalization ≫ b)

private theorem dcReduceLine (k : Type u) [Field k]
    (line : dcRationalLine k) (sm : dcSmoothNormalization (⊥ : Subfield k)) : dcLine k := by
  let P := (⊥ : Subfield k)
  let g := Spec.map (CommRingCat.ofHom P.subtype)
  obtain ⟨Y, b, hb, z, hz, hdom, hpre, hatlas, hchart, hdim⟩ := line
  intro hp D _ _ _ _
  let f := Spec.map (CommRingCat.ofHom (algebraMap (RatFunc P) D)) ≫ z
  have : IsDominant f := by unfold f; infer_instance
  have hs : Smooth (f.fromNormalization ≫ b) := sm hp Y b z hz hdom hpre hatlas D
  exact ⟨Y, b, hb, z, hz, hs, dcBaseDimension f b g hdim, hchart⟩

private theorem dcFractionChart {Y : Scheme.{u}} {A T : Type u}
    [CommRing A] [IsDomain A] [Field T] [Algebra A T] [IsFractionRing A T]
    (i : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion i] :
    dcGenericChart (Spec.map (CommRingCat.ofHom (algebraMap A T)) ≫ i) := by
  let U := i ''ᵁ ⊤
  have hU : IsAffineOpen U := by
    have eq : U = i.opensRange := by
      ext y
      change y ∈ i '' Set.univ ↔ y ∈ Set.range i
      rw [Set.image_univ]
    rw [eq]
    exact isAffineOpen_opensRange _
  let r := CommRingCat.ofHom (algebraMap A T)
  let s := Spec.map r
  let z := s ≫ i
  have hu : ⊤ ≤ i ⁻¹ᵁ U := by
    intro x _
    exact ⟨x, trivial, rfl⟩
  have hv : ⊤ ≤ z ⁻¹ᵁ U := fun x _ => hu (show s x ∈ (⊤ : (Spec (CommRingCat.of A)).Opens) from trivial)
  let v := (i.appIso ⊤) ≪≫ Scheme.ΓSpecIso (CommRingCat.of A)
  let w : Γ(Y, U) ≃+* A := v.commRingCatIsoToRingEquiv
  refine ⟨⟨U, hU⟩, hv, Function.Injective.isDomain w w.injective, ?_⟩
  let q := z.appLE U ⊤ hv ≫ (Scheme.ΓSpecIso (CommRingCat.of T)).hom
  let := q.hom.toAlgebra
  have nat : s.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of T)).hom =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom ≫ r := by
    apply (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of T)).inv).mp
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc,
      Scheme.ΓSpecIso_inv_naturality, Iso.hom_inv_id_assoc]
  have e : z.appLE U ⊤ hv = i.appLE U ⊤ hu ≫ s.appTop :=
    (Scheme.Hom.appLE_comp_appLE s i U ⊤ ⊤ hu le_rfl).symm
  have eq : q = v.hom ≫ r := by
    unfold q
    rw [e, Category.assoc, nat, ← Category.assoc]
    change _ = ((i.appIso ⊤).hom ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom) ≫ r
    rw [Scheme.Hom.appIso_hom]
    rfl
  exact IsFractionRing.of_ringEquiv_left w (fun x => ConcreteCategory.congr_hom eq x)

private theorem dcFractionDominant {A T : Type u} [CommRing A] [IsDomain A] [Field T]
    [Algebra A T] [IsFractionRing A T] :
    IsDominant (Spec.map (CommRingCat.ofHom (algebraMap A T))) := by
  refine (dcSpecFraction (algebraMap A T) (IsFractionRing.injective A T) ?_).1
  intro L h
  apply top_unique
  intro x _
  obtain ⟨a, b, _, h'⟩ := IsFractionRing.div_surjective A x
  rw [← h']
  exact L.div_mem (h a) (h b)

private theorem dcOpenOrder {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (x y : X) : f x < f y ↔ x < y := by
  have h (a b : X) : f a ≤ f b ↔ a ≤ b := by
    rw [Scheme.le_iff_specializes, Scheme.le_iff_specializes,
      f.isOpenEmbedding.isInducing.specializes_iff]
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, h, h]

private theorem dcLineDim (k : Type u) [Field k] :
    Order.krullDim (Spec (CommRingCat.of (Polynomial k))) = 1 := by
  rw [← dcOrderDim]
  change topologicalKrullDim (PrimeSpectrum (Polynomial k)) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

private theorem dcCoverDim (k : Type u) [Field k] {Y : Scheme.{u}}
    (i : Spec (CommRingCat.of (Polynomial k)) ⟶ Y) [IsOpenImmersion i]
    (cover : ∀ y : Y, ∃ j : Spec (CommRingCat.of (Polynomial k)) ⟶ Y,
      IsOpenImmersion j ∧ y ∈ Set.range j) :
    topologicalKrullDim Y = 1 := by
  rw [dcOrderDim]
  refine le_antisymm (Order.krullDim_le_one_iff.mpr ?_) ?_
  · intro y
    by_contra! h
    obtain ⟨x, hx⟩ := not_isMin_iff.mp h.1
    obtain ⟨z, hz⟩ := not_isMax_iff.mp h.2
    obtain ⟨j, hj, a, rfl⟩ := cover x
    have hy := (Scheme.le_iff_specializes.mp hx.le).mem_open j.isOpenEmbedding.isOpen_range
      (Set.mem_range_self a)
    have hz' := (Scheme.le_iff_specializes.mp hz.le).mem_open j.isOpenEmbedding.isOpen_range hy
    obtain ⟨b, rfl⟩ := hy
    obtain ⟨c, rfl⟩ := hz'
    rcases Order.krullDim_le_one_iff.mp (dcLineDim k).le b with hm | hm
    · exact ((dcOpenOrder j a b).mp hx).not_ge (hm ((dcOpenOrder j a b).mp hx).le)
    · exact ((dcOpenOrder j b c).mp hz).not_ge (hm ((dcOpenOrder j b c).mp hz).le)
  · exact (dcLineDim k).ge.trans
      (Order.krullDim_le_of_strictMono i fun a b h => (dcOpenOrder i a b).mpr h)

open CategoryTheory.Limits in
private theorem dcChangeChart {P k : Type u} [Field P] [Field k] [Algebra P k]
    {Y : Scheme.{u}} (b : Y ⟶ Spec (CommRingCat.of P))
    (i : Spec (CommRingCat.of (Polynomial P)) ⟶ Y) [IsOpenImmersion i]
    (hi : i ≫ b = Spec.map (CommRingCat.ofHom (algebraMap P (Polynomial P)))) :
    let g := Spec.map (CommRingCat.ofHom (algebraMap P k))
    ∃ j : Spec (CommRingCat.of (Polynomial k)) ⟶ pullback b g,
      IsOpenImmersion j ∧ Set.range j = pullback.fst b g ⁻¹' Set.range i := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap P k))
  let p := pullback.fst b g
  let := Polynomial.algebra P k
  let e := (Algebra.TensorProduct.comm P (Polynomial P) k).toRingEquiv.trans
    (Algebra.IsPushout.equiv P k (Polynomial P) (Polynomial k)).toRingEquiv
  let d := (Scheme.Spec.mapIso e.toCommRingCatIso.op) ≪≫
    (pullbackSpecIso P (Polynomial P) k).symm ≪≫
    (pullback.congrHom hi (show g = g from rfl)).symm ≪≫
      (pullbackRightPullbackFstIso b g i).symm
  refine ⟨d.hom ≫ pullback.snd i p, inferInstance, ?_⟩
  have he := Scheme.Hom.opensRange_comp_of_isIso d.hom (pullback.snd i p)
  have e' : Set.range (d.hom ≫ pullback.snd i p) = Set.range (pullback.snd i p) :=
    congrArg (fun U : (pullback b g : Scheme.{u}).Opens => (U : Set (pullback b g : Scheme.{u}))) he
  rw [e']
  exact IsOpenImmersion.range_pullbackSnd i p

open CategoryTheory.Limits in
private theorem dcAtlasDim {P k : Type u} [Field P] [Field k] [Algebra P k]
    {Y : Scheme.{u}} [Nonempty Y] (b : Y ⟶ Spec (CommRingCat.of P)) (h : dcAtlas b) :
    topologicalKrullDim (pullback b (Spec.map (CommRingCat.ofHom (algebraMap P k))) : Scheme.{u}) = 1 := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap P k))
  obtain ⟨i, hi, _, hi'⟩ := h (Classical.arbitrary Y)
  obtain ⟨j, hj, _⟩ := dcChangeChart (k := k) b i hi'
  apply dcCoverDim k j
  intro y
  obtain ⟨a, ha, hy, ha'⟩ := h (pullback.fst b g y)
  obtain ⟨d, hd, he⟩ := dcChangeChart (k := k) b a ha'
  exact ⟨d, hd, he.symm ▸ (show y ∈ pullback.fst b g ⁻¹' Set.range a from hy)⟩

private theorem dcAtlasLine (k : Type u) [Field k]
    (Y : Scheme.{u}) [IrreducibleSpace Y]
    (b : Y ⟶ Spec (CommRingCat.of (⊥ : Subfield k))) [IsProper b] (h : dcAtlas b) :
    dcRationalLine k := by
  let P := (⊥ : Subfield k)
  obtain ⟨i, hi, _, hi'⟩ := h (Classical.arbitrary Y)
  let s := Spec.map (CommRingCat.ofHom (algebraMap (Polynomial P) (RatFunc P)))
  have : IsDominant s := dcFractionDominant
  have : IsPreimmersion s := IsPreimmersion.of_isLocalization (nonZeroDivisors (Polynomial P))
  have : IsDominant i := (isDominant_iff i).mpr
    (i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _))
  refine ⟨Y, b, inferInstance, s ≫ i, ?_, inferInstance, inferInstance, h, dcFractionChart i, dcAtlasDim (k := k) b h⟩
  rw [Category.assoc, hi']
  unfold s
  rw [← Spec.map_comp]
  have e : algebraMap P (RatFunc P) =
      (algebraMap (Polynomial P) (RatFunc P)).comp (algebraMap P (Polynomial P)) :=
    IsScalarTower.algebraMap_eq P (Polynomial P) (RatFunc P)
  rw [e]
  rfl

/- Build the proper base from the grading by total degree. Two variables
suffice. The degree-zero ring and the two affine charts are identified
separately, keeping track of their structure maps. -/
section Plane
open MvPolynomial
private theorem dcProjIrred (P : Type u) [Field P] :
    let G := homogeneousSubmodule (Fin 2) P
    letI : GradedRing G := gradedAlgebra
    IrreducibleSpace (Proj G) := by
  let G := homogeneousSubmodule (Fin 2) P
  let : GradedRing G := gradedAlgebra
  have hp : (⊥ : HomogeneousIdeal G).toIdeal.IsPrime := by
    rw [HomogeneousIdeal.toIdeal_bot]
    exact Ideal.isPrime_bot
  have hn : ¬ HomogeneousIdeal.irrelevant G ≤ ⊥ := by
    intro h
    have h0 : X (R := P) (0 : Fin 2) ∈ (⊥ : HomogeneousIdeal G).toIdeal :=
      h (HomogeneousIdeal.mem_irrelevant_of_mem G (by decide : 0 < 1)
        (isHomogeneous_X P (0 : Fin 2)))
    rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h0
    exact X_ne_zero _ h0
  let x := ProjectiveSpectrum.mk ⊥ hp hn
  have hx : IsGenericPoint x Set.univ := by
    change closure {x} = Set.univ
    rw [← ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure,
      ProjectiveSpectrum.vanishingIdeal_singleton]
    exact ProjectiveSpectrum.zeroLocus_bot G
  exact (irreducibleSpace_def (ProjectiveSpectrum G)).mpr hx.isIrreducible

private theorem dcZeroDegree (P : Type u) [Field P] :
    let G := homogeneousSubmodule (Fin 2) P
    letI : GradedRing G := gradedAlgebra
    Function.Bijective (algebraMap P ↥(G 0)) := by
  let G := homogeneousSubmodule (Fin 2) P
  let : GradedRing G := gradedAlgebra
  constructor
  · intro x y h
    exact C_injective (Fin 2) P (congrArg Subtype.val h)
  · intro a
    have ha : a.val ∈ homogeneousSubmodule (Fin 2) P 0 := a.property
    have he (q : MvPolynomial (Fin 2) P) (h : q ∈ homogeneousSubmodule (Fin 2) P 0) :
        ∃ r, algebraMap P (MvPolynomial (Fin 2) P) r = q := by
      rw [homogeneousSubmodule_zero, Submodule.mem_one] at h
      exact h
    obtain ⟨r, hr⟩ := he a.val ha
    exact ⟨r, Subtype.ext hr⟩

set_option maxHeartbeats 600000 in
private theorem dcProjCover (P : Type u) [Field P] :
    let G := homogeneousSubmodule (Fin 2) P
    letI : GradedRing G := gradedAlgebra
    (⨆ i : Fin 2, Proj.basicOpen G (X i)) = ⊤ := by
  let G := homogeneousSubmodule (Fin 2) P
  let : GradedRing G := gradedAlgebra
  apply Proj.iSup_basicOpen_eq_top' G (fun i : Fin 2 => X i) (fun i => ⟨1, isHomogeneous_X P i⟩)
  let S := Algebra.adjoin ↥(G 0) (Set.range (X (R := P) (σ := Fin 2)))
  apply top_unique
  intro a ha
  clear ha
  change a ∈ S
  induction a using MvPolynomial.induction_on with
  | C a => exact S.algebraMap_mem (algebraMap P ↥(G 0) a)
  | add a b ha hb => exact S.add_mem ha hb
  | mul_X a i ha => exact S.mul_mem ha (Algebra.subset_adjoin (Set.mem_range_self i))

private def dcProjChart (P : Type u) [Field P] : Prop :=
  let G := homogeneousSubmodule (Fin 2) P
  letI : GradedRing G := gradedAlgebra
  ∀ i : Fin 2, ∃ e : HomogeneousLocalization.Away G (X i) ≃+* Polynomial P,
    ∀ a : P, e (HomogeneousLocalization.fromZeroRingHom G (Submonoid.powers (X i))
      (algebraMap P ↥(G 0) a)) = algebraMap P (Polynomial P) a

set_option maxHeartbeats 800000 in
private theorem dcProjectiveBase (P : Type u) [Field P] (h : dcProjChart P) :
    ∃ (Y : Scheme.{u}) (_ : IrreducibleSpace Y) (b : Y ⟶ Spec (CommRingCat.of P)),
      IsProper b ∧ dcAtlas b := by
  let G := homogeneousSubmodule (Fin 2) P
  let : GradedRing G := gradedAlgebra
  let Y := Proj G
  let : IsScalarTower P ↥(G 0) (MvPolynomial (Fin 2) P) :=
    IsScalarTower.of_algebraMap_eq (R := P) (S := ↥(G 0)) (A := MvPolynomial (Fin 2) P)
      fun _ => rfl
  have : Algebra.FiniteType ↥(G 0) (MvPolynomial (Fin 2) P) :=
    Algebra.FiniteType.of_restrictScalars_finiteType P _ _
  let a := RingEquiv.ofBijective (algebraMap P ↥(G 0)) (dcZeroDegree P)
  let b := Proj.toSpecZero G ≫ (Scheme.Spec.mapIso a.toCommRingCatIso.op).hom
  refine ⟨Y, dcProjIrred P, b, by unfold b; infer_instance, ?_⟩
  intro y
  have hy : y ∈ ⨆ i : Fin 2, Proj.basicOpen G (X i) := by
    rw [show (⨆ i : Fin 2, Proj.basicOpen G (X i)) = ⊤ from dcProjCover P]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  obtain ⟨e, he⟩ := h i
  let d := Scheme.Spec.mapIso e.toCommRingCatIso.op
  let j := Proj.awayι G (X i) (isHomogeneous_X P i) (by decide : 0 < 1)
  have hj : IsOpenImmersion j := Proj.instIsOpenImmersionAwayι G (X i) (isHomogeneous_X P i) (by decide : 0 < 1)
  refine ⟨d.hom ≫ j, IsOpenImmersion.comp _ _, ?_, ?_⟩
  · change y ∈ (d.hom ≫ j).opensRange
    rw [Scheme.Hom.opensRange_comp_of_isIso]
    have hh : j.opensRange = Proj.basicOpen G (X i) :=
      Proj.opensRange_awayι G (X i) (isHomogeneous_X P i) (by decide : 0 < 1)
    rw [hh]
    exact hi
  · unfold b j
    rw [Category.assoc]
    rw [Proj.awayι_toSpecZero_assoc G (X i) (isHomogeneous_X P i) (by decide : 0 < 1)]
    change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Spec.map _ ≫ Spec.map (CommRingCat.ofHom a.toRingHom) = _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x n
    exact congrArg (fun p : Polynomial P => p.coeff n) (he x)

private theorem dcProjectiveLine (k : Type u) [Field k]
    (h : dcProjChart (⊥ : Subfield k)) : dcRationalLine k := by
  obtain ⟨Y, hY, b, hb, atlas⟩ := dcProjectiveBase _ h
  exact dcAtlasLine k Y b atlas

end Plane

/- On the chart where coordinate i is invertible, evaluate at 1 in that
coordinate and at the polynomial variable in the other. The scaling
identity checks the inverse in the ordinary localization. -/
section Homogeneous
open MvPolynomial

private theorem dcScale {P B : Type u} [Field P] [CommRing B]
    (v w : MvPolynomial (Fin 2) P →+* B) (r : B)
    (hc : ∀ c, w (C c) = v (C c)) (hx : ∀ i, w (X i) * r = v (X i))
    {a : MvPolynomial (Fin 2) P} {n : ℕ} (ha : a.IsHomogeneous n) :
    w a * r ^ n = v a := by
  have hu (f : MvPolynomial (Fin 2) P →+* B) :
      f = eval₂Hom (f.comp C) (fun i => f (X i)) := by
    ext <;> simp
  have he (f : MvPolynomial (Fin 2) P →+* B) :
      f a = ∑ d ∈ a.support, f (C (coeff d a)) *
        ∏ i ∈ d.support, f (X i) ^ d i := by
    exact (congrArg (fun g : MvPolynomial (Fin 2) P →+* B => g a) (hu f)).trans
      (eval₂_eq _ _ _)
  rw [he w, he v, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hc, mul_assoc, ha.degree_eq_sum_deg_support hd, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  simp only [← mul_pow, hx]

set_option maxHeartbeats 600000 in
private theorem dcDehom (P : Type u) [Field P] : dcProjChart P := by
  let A := MvPolynomial (Fin 2) P
  let G := homogeneousSubmodule (Fin 2) P
  let : GradedRing G := gradedAlgebra
  intro i
  obtain ⟨j, hji, hij⟩ : ∃ j : Fin 2, j ≠ i ∧ ∀ l, l = i ∨ l = j := by
    fin_cases i <;> decide
  let f := X (R := P) i
  let H := HomogeneousLocalization.Away G f
  let L := Localization (Submonoid.powers f)
  let v := algebraMap A L
  let r := v f
  have hr : IsUnit r := IsLocalization.Away.algebraMap_isUnit f
  let u : A →+* Polynomial P := eval₂Hom Polynomial.C
    (fun l => if l = i then 1 else Polynomial.X)
  have huX (l : Fin 2) : u (X l) = if l = i then 1 else Polynomial.X :=
    eval₂Hom_X' Polynomial.C (fun l => if l = i then 1 else Polynomial.X) l
  have huC (a : P) : u (C a) = Polynomial.C a := eval₂Hom_C _ _ _
  have hf : u f = 1 := (huX i).trans (if_pos rfl)
  have hu : IsUnit (u f) := hf.symm ▸ isUnit_one
  let t : L →+* Polynomial P := IsLocalization.Away.lift f hu
  have ht (x : A) : t (v x) = u x := IsLocalization.Away.lift_eq f hu x
  let b : H →+* L :=
    { toFun := HomogeneousLocalization.val
      map_zero' := HomogeneousLocalization.val_zero
      map_one' := HomogeneousLocalization.val_one
      map_add' := HomogeneousLocalization.val_add
      map_mul' := HomogeneousLocalization.val_mul }
  let d := t.comp b
  have hf' : f ∈ G 1 := isHomogeneous_X P i
  have hval (n : ℕ) (a : A) (ha : a ∈ G (n • (1 : ℕ))) :
      b (HomogeneousLocalization.Away.mk G hf' n a ha) * r ^ n = v a := by
    change HomogeneousLocalization.val (HomogeneousLocalization.Away.mk G hf' n a ha) * (v f) ^ n = v a
    rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk'_apply, ← map_pow]
    exact IsLocalization.mk'_spec _ _ _
  let q := HomogeneousLocalization.Away.mk G hf' 1 (X j)
    (by rw [one_smul]; exact isHomogeneous_X P j)
  have hq : b q * r = v (X j) := by
    simpa only [pow_one] using hval 1 (X j) (by rw [one_smul]; exact isHomogeneous_X P j)
  have hd (n : ℕ) (a : A) (ha : a ∈ G (n • (1 : ℕ))) :
      d (HomogeneousLocalization.Away.mk G hf' n a ha) = u a := by
    have e := congrArg t (hval n a ha)
    rw [map_mul, map_pow, show t r = 1 from (ht f).trans hf, one_pow, mul_one, ht] at e
    exact e
  let c := (HomogeneousLocalization.fromZeroRingHom G (Submonoid.powers f)).comp
    (algebraMap P ↥(G 0))
  have hdc (a : P) : d (c a) = Polynomial.C a := by
    have he : b (c a) = v (C a) := Localization.mk_one_eq_algebraMap _
    change t (b (c a)) = _
    rw [he, ht]
    exact eval₂Hom_C _ _ _
  have hdq : d q = Polynomial.X := by
    have e := congrArg t hq
    rw [map_mul, show t r = 1 from (ht f).trans hf, mul_one, ht] at e
    exact e.trans ((huX j).trans (if_neg hji))
  have hs : Function.Surjective d := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, rfl⟩ := hp
      obtain ⟨b', rfl⟩ := hq
      exact ⟨a + b', map_add _ _ _⟩
    | monomial n a =>
      refine ⟨c a * q ^ n, ?_⟩
      rw [map_mul, map_pow, hdc, hdq, Polynomial.C_mul_X_pow_eq_monomial]
  let m := Polynomial.eval₂RingHom (v.comp C) (b q)
  let w := m.comp u
  have hwc (a : P) : w (C a) = v (C a) := by
    change m (u (C a)) = _
    rw [huC]
    simp [m]
  have hwx (l : Fin 2) : w (X l) * r = v (X l) := by
    change m (u (X l)) * _ = _
    rw [huX]
    rcases hij l with e | e
    · rw [if_pos e, map_one, one_mul, e]
    · rw [e, if_neg hji]
      simpa [m] using hq
  have hmd (x : H) : m (d x) = b x := by
    obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective G hf' x
    apply (hr.pow n).mul_right_cancel
    rw [hd, hval]
    have h : IsHomogeneous a n := by simpa [G] using ha
    exact dcScale v w r hwc hwx h
  have hinj : Function.Injective d := by
    intro x y h
    apply (show Function.Injective b from HomogeneousLocalization.val_injective _)
    rw [← hmd, ← hmd, h]
  exact ⟨RingEquiv.ofBijective d ⟨hinj, hs⟩, hdc⟩

end Homogeneous

/- A dominant preimmersion from a field into an affine integral scheme
realizes the fraction ring. Use the stalk at the only point of the source. -/
private theorem dcPreFraction {R T : Type u} [CommRing R] [IsDomain R] [Field T]
    (q : R →+* T)
    [IsDominant (Spec.map (CommRingCat.ofHom q))]
    [IsPreimmersion (Spec.map (CommRingCat.ofHom q))] :
    letI := q.toAlgebra
    IsFractionRing R T := by
  let := q.toAlgebra
  have hinj : Function.Injective q := by
    apply (injective_iff_map_eq_zero q).mpr
    intro a ha
    by_contra h
    have hd : DenseRange (PrimeSpectrum.comap q) :=
      IsDominant.denseRange (f := Spec.map (CommRingCat.ofHom q))
    have hn : (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)).Nonempty :=
      ⟨⟨⊥, Ideal.isPrime_bot⟩, (PrimeSpectrum.mem_basicOpen _ _).mpr h⟩
    obtain ⟨x, hx⟩ := hd.exists_mem_open (PrimeSpectrum.basicOpen a).isOpen hn
    apply (PrimeSpectrum.mem_basicOpen _ _).mp hx
    change q a ∈ x.asIdeal
    rw [ha]
    exact Ideal.zero_mem _
  have : FaithfulSMul R T := (faithfulSMul_iff_algebraMap_injective R T).mpr hinj
  apply IsFractionRing.of_field
  intro x
  have hq : q.SurjectiveOnStalks :=
    ((IsPreimmersion.SpecMap_iff (CommRingCat.ofHom q)).mp inferInstance).2
  let J := (⊥ : Ideal T)
  let I := J.comap q
  have : J.IsPrime := Ideal.isPrime_bot
  have : I.IsPrime := Ideal.comap_isPrime _ _
  let g := Localization.localRingHom I J q rfl
  obtain ⟨y, hy⟩ := hq J inferInstance (algebraMap T (Localization.AtPrime J) x)
  obtain ⟨⟨a, b⟩, he⟩ := IsLocalization.surj I.primeCompl y
  have hb : q b ≠ 0 := b.property
  refine ⟨a, b, (eq_div_iff hb).mpr ?_⟩
  apply IsLocalization.injective (Localization.AtPrime J) J.primeCompl_le_nonZeroDivisors
  have h := congrArg g he
  change g (y * algebraMap R (Localization.AtPrime I) b) =
    g (algebraMap R (Localization.AtPrime I) a) at h
  unfold g at h
  rw [map_mul, Localization.localRingHom_to_map, Localization.localRingHom_to_map, hy] at h
  rw [map_mul]
  exact h

private theorem dcFieldOnChart {T : Type u} [Field T] {Y : Scheme.{u}}
    (z : Spec (CommRingCat.of T) ⟶ Y) [IsDominant z] [IsPreimmersion z]
    (U : Y.affineOpens) [IsDomain Γ(Y, U.val)] (hu : ⊤ ≤ z ⁻¹ᵁ U.val) :
    let q := z.appLE U.val ⊤ hu ≫ (Scheme.ΓSpecIso (CommRingCat.of T)).hom
    letI := q.hom.toAlgebra
    IsFractionRing Γ(Y, U.val) T := by
  let a := z.appLE U.val ⊤ hu
  let q := a ≫ (Scheme.ΓSpecIso (CommRingCat.of T)).hom
  let b := U.property.fromSpec
  have : IsOpenImmersion b := U.property.isOpenImmersion_fromSpec
  have eq : Spec.map a ≫ b = (Spec (CommRingCat.of T)).isoSpec.inv ≫ z := by
    rw [← IsAffineOpen.fromSpec_top]
    exact IsAffineOpen.SpecMap_appLE_fromSpec z U.property (isAffineOpen_top _) hu
  have : IsDominant (Spec.map a ≫ b) := by rw [eq]; infer_instance
  have : IsPreimmersion (Spec.map a ≫ b) := by rw [eq]; infer_instance
  have : IsDominant (Spec.map a) := IsDominant.of_comp_of_isOpenImmersion _ b
  have : IsPreimmersion (Spec.map a) := IsPreimmersion.of_comp _ b
  have : IsDominant (Spec.map q) := by unfold q; rw [Spec.map_comp]; infer_instance
  have : IsPreimmersion (Spec.map q) := by unfold q; rw [Spec.map_comp]; infer_instance
  exact dcPreFraction q.hom

private def dcSmoothDedekind (P : Type u) [Field P] : Prop :=
  PerfectField P →
  ∀ (A : Type u) [CommRing A] [IsDedekindDomain A] [Algebra P A] [Algebra.FiniteType P A],
    Algebra.Smooth P A

private theorem dcSmoothFinite {P A L T : Type u} [Field P] [PerfectField P]
    (sm : dcSmoothDedekind P) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    [Field L] [Field T] [Algebra A T] [IsFractionRing A T] [Algebra T L]
    [Algebra A L] [IsScalarTower A T L] [FiniteDimensional T L] [Algebra.IsSeparable T L]
    (g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of P)) [LocallyOfFiniteType g] :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap A (integralClosure A L))) ≫ g) := by
  let C := integralClosure A L
  obtain ⟨p, hp⟩ := Spec.map_surjective g
  let := p.hom.toAlgebra
  have hft : LocallyOfFiniteType (Spec.map p) := by rw [hp]; infer_instance
  have : Algebra.FiniteType P A := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := p)).mp hft)
  have : Module.Finite A C := IsIntegralClosure.finite A T L C
  have : IsDedekindDomain C := integralClosure.isDedekindDomain A T L
  let : Algebra P C := ((algebraMap A C).comp (algebraMap P A)).toAlgebra
  have : IsScalarTower P A C :=
    IsScalarTower.of_algebraMap_eq (R := P) (S := A) (A := C) (fun _ => rfl)
  have : Algebra.FiniteType P C := Algebra.FiniteType.trans (R := P) (S := A) (A := C) inferInstance inferInstance
  have hsm : Algebra.Smooth P C := sm inferInstance C
  rw [← hp, ← Spec.map_comp]
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr hsm

private theorem dcNormRing {P : Type u} [Field P] [PerfectField P] (sm : dcSmoothDedekind P)
    {A B : CommRingCat.{u}} [IsDomain A] [IsPrincipalIdealRing A]
    {T D : Type u} [Field T] [Field D] [Algebra T D] [FiniteDimensional T D]
    [Algebra.IsSeparable T D]
    (g : Spec A ⟶ Spec (CommRingCat.of P)) [LocallyOfFiniteType g]
    (r : A ⟶ B) (v : B ≅ CommRingCat.of D)
    (q : A ⟶ CommRingCat.of T)
    (hq : letI := q.hom.toAlgebra; IsFractionRing A T)
    (hr : r ≫ v.hom = q ≫ CommRingCat.ofHom (algebraMap T D)) :
    letI := r.hom.toAlgebra
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap A (integralClosure A B))) ≫ g) := by
  let := q.hom.toAlgebra
  let := r.hom.toAlgebra
  let w : B ≃+* D := v.commRingCatIsoToRingEquiv
  let : Field B := (w.isField (Field.toIsField D)).toField
  let : Algebra T B := (w.symm.toRingHom.comp (algebraMap T D)).toAlgebra
  have : IsScalarTower A T B := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    apply w.injective
    change w (r a) = w (w.symm (algebraMap T D (q a)))
    rw [w.apply_symm_apply]
    exact ConcreteCategory.congr_hom hr a
  let e : B ≃ₐ[T] D :=
    { w with commutes' := fun t => w.apply_symm_apply _ }
  have : FiniteDimensional T B :=
    FiniteDimensional.of_injective e.toLinearMap e.injective
  have : Algebra.IsSeparable T B := Algebra.IsSeparable.of_algHom T D e.toAlgHom
  exact dcSmoothFinite (A := A) (T := T) (L := B) sm g

private theorem dcNormAt {P T D : Type u} [Field P] [PerfectField P] (sm : dcSmoothDedekind P)
    [Field T] [Field D] [Algebra T D] [FiniteDimensional T D] [Algebra.IsSeparable T D]
    {Y : Scheme.{u}} (b : Y ⟶ Spec (CommRingCat.of P)) [IsProper b]
    (z : Spec (CommRingCat.of T) ⟶ Y) [IsDominant z] [IsPreimmersion z]
    (U : Y.affineOpens) [IsDomain Γ(Y, U.val)] [IsPrincipalIdealRing Γ(Y, U.val)]
    (hu : ⊤ ≤ z ⁻¹ᵁ U.val) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap T D)) ≫ z
    Smooth (f.normalizationOpenCover.f U ≫ f.fromNormalization ≫ b) := by
  let r := CommRingCat.ofHom (algebraMap T D)
  let s := Spec.map r
  let X := Spec (CommRingCat.of D)
  let f := s ≫ z
  have hq := dcFieldOnChart z U hu
  have h : f ⁻¹ᵁ U.val = ⊤ := by
    change s ⁻¹ᵁ (z ⁻¹ᵁ U.val) = ⊤
    rw [top_unique hu]
    rfl
  change Smooth (f.normalizationOpenCover.f U ≫ f.fromNormalization ≫ b)
  rw [f.ι_fromNormalization_assoc]
  let i := X.presheaf.mapIso (eqToIso (congrArg Opposite.op h))
  let v := i ≪≫ Scheme.ΓSpecIso (CommRingCat.of D)
  let q := z.appLE U.val ⊤ hu ≫ (Scheme.ΓSpecIso (CommRingCat.of T)).hom
  have : IsOpenImmersion U.property.fromSpec := U.property.isOpenImmersion_fromSpec
  let g := U.property.fromSpec ≫ b
  have hg : LocallyOfFiniteType g := by unfold g; infer_instance
  apply dcNormRing (T := T) (D := D) sm g (f.app U.val) v q hq
  have nat : s.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of D)).hom =
      (Scheme.ΓSpecIso (CommRingCat.of T)).hom ≫ r := by
    apply (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of D)).inv).mp
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc,
      Scheme.ΓSpecIso_inv_naturality, Iso.hom_inv_id_assoc]
  have h' : ⊤ ≤ f ⁻¹ᵁ U.val := h.ge
  have he : f.app U.val ≫ i.hom = f.appLE U.val ⊤ h' := rfl
  have he' : f.appLE U.val ⊤ h' = z.appLE U.val ⊤ hu ≫ s.appTop :=
    (Scheme.Hom.appLE_comp_appLE s z U.val ⊤ ⊤ hu le_rfl).symm
  change f.app U.val ≫ i.hom ≫ (Scheme.ΓSpecIso (CommRingCat.of D)).hom = q ≫ r
  rw [← Category.assoc, he, he', Category.assoc, nat, ← Category.assoc]

/- Apply smoothness of a finite type Dedekind algebra on the affine
opens of the relative normalization lying over the chosen line charts. -/
private theorem dcNormSmooth (P : Type u) [Field P] (sm : dcSmoothDedekind P) :
    dcSmoothNormalization P := by
  intro hp Y b hb z _ hdom hpre hatlas D _ _ _ _
  let T := RatFunc P
  let f := Spec.map (CommRingCat.ofHom (algebraMap T D)) ≫ z
  let N := f.normalization
  let m := f.fromNormalization ≫ b
  have hlocal (x : N) : ∃ V : N.affineOpens, x ∈ V.val ∧ Smooth (V.val.ι ≫ m) := by
    obtain ⟨i, hi, hx, _⟩ := hatlas (f.fromNormalization x)
    let U : Y.affineOpens := ⟨i ''ᵁ ⊤, by
      rw [Scheme.Hom.image_top_eq_opensRange]
      exact isAffineOpen_opensRange _⟩
    have he : U.val = i.opensRange := Scheme.Hom.image_top_eq_opensRange i
    have hx' : f.fromNormalization x ∈ U.val := he.symm ▸ hx
    let v := (i.appIso ⊤) ≪≫ Scheme.ΓSpecIso (CommRingCat.of (Polynomial P))
    let w : Γ(Y, U.val) ≃+* Polynomial P := v.commRingCatIsoToRingEquiv
    have : IsDomain Γ(Y, U.val) := Function.Injective.isDomain w w.injective
    have : IsPrincipalIdealRing Γ(Y, U.val) := IsPrincipalIdealRing.of_surjective w.symm w.symm.surjective
    have hu : ⊤ ≤ z ⁻¹ᵁ U.val := by
      obtain ⟨t, ht⟩ := (IsDominant.denseRange (f := z)).exists_mem_open U.val.isOpen
        ⟨f.fromNormalization x, hx'⟩
      intro t' _
      rw [Subsingleton.elim t' t]
      exact ht
    let j := f.normalizationOpenCover.f U
    have hj : IsOpenImmersion j := f.normalizationOpenCover.map_prop U
    have hs : Smooth (j ≫ m) := dcNormAt (D := D) sm b z U hu
    have : IsAffine (f.normalizationOpenCover.X U) := by
      let := (f.app U.val).hom.toAlgebra
      change IsAffine (Spec (CommRingCat.of (integralClosure Γ(Y, U.val)
        Γ(Spec (CommRingCat.of D), f ⁻¹ᵁ U.val))))
      infer_instance
    refine ⟨⟨j.opensRange, isAffineOpen_opensRange j⟩, ?_, ?_⟩
    · change x ∈ (f.normalizationOpenCover.f U).opensRange
      rw [← f.fromNormalization_preimage]
      exact hx'
    · change Smooth (j.opensRange.ι ≫ m)
      rw [← j.isoOpensRange_inv_comp, Category.assoc]
      infer_instance
  choose V hv hv' using hlocal
  have hV : (⨆ x, (V x).val) = ⊤ :=
    top_unique fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hv x⟩
  apply (HasRingHomProperty.iff_of_iSup_eq_top (P := @Smooth) (f := m) V hV).mpr
  intro x
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mp
  let a := m.appLE ⊤ (V x).val (by simp)
  have he : Spec.map a ≫ (isAffineOpen_top _).fromSpec = (V x).property.fromSpec ≫ m :=
    IsAffineOpen.SpecMap_appLE_fromSpec m (isAffineOpen_top _) (V x).property _
  rw [IsAffineOpen.fromSpec_top] at he
  have he' : Spec.map a = ((V x).property.fromSpec ≫ m) ≫ (Spec (CommRingCat.of P)).isoSpec.hom :=
    by rw [← he, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hs := hv' x
  change Smooth (Spec.map a)
  rw [he', ← (V x).property.isoSpec_inv_ι, Category.assoc _ (V x).val.ι m]
  infer_instance

section LocalSmooth
open IsLocalRing
open scoped TensorProduct

/- In the local calculation a parameter cuts out the reduced closed
point. The fiber is a field, even when the residue degree is nontrivial. -/
private theorem dcClosedFiber (R S : Type u) [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [Algebra R S] [Module.Flat R S]
    [IsLocalHom (algebraMap R S)]
    (he : Ideal.map (algebraMap R S) (maximalIdeal R) = maximalIdeal S) :
    IsField (ResidueField R ⊗[R] S) := by
  let K := ResidueField R
  let V := K ⊗[R] S
  let g : S →ₐ[R] V := Algebra.TensorProduct.includeRight
  have hn : Nontrivial V := by unfold V K; infer_instance
  have hs : Function.Surjective g :=
    Algebra.TensorProduct.includeRight_surjective S (residue_surjective (R := R))
  have hk : maximalIdeal S ≤ RingHom.ker g := by
    rw [← he, Ideal.map_le_iff_le_comap]
    intro x hx
    change g (algebraMap R S x) = 0
    rw [g.commutes, IsScalarTower.algebraMap_apply R K V]
    have hz : algebraMap R K x = 0 := (residue_eq_zero_iff x).mpr hx
    rw [hz, map_zero]
  refine ⟨exists_pair_ne V, mul_comm, ?_⟩
  intro a ha
  obtain ⟨x, rfl⟩ := hs a
  have hx : IsUnit x := notMem_maximalIdeal.mp (fun h => ha (hk h))
  exact (hx.map g).exists_right_inv

private theorem dcLocalSmooth (R S : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing S] [IsLocalRing S] [Algebra R S] [Module.Flat R S]
    [Algebra.EssFiniteType R S] [PerfectField (ResidueField R)]
    (he : Ideal.map (algebraMap R S) (maximalIdeal R) = maximalIdeal S) :
    Algebra.FormallySmooth R S := by
  have hl : IsLocalHom (algebraMap R S) :=
    ((local_hom_TFAE (algebraMap R S)).out 0 2).mpr he.le
  let K := ResidueField R
  let V := K ⊗[R] S
  let : Field V := (dcClosedFiber R S he).toField
  have : Algebra.EssFiniteType K V := Algebra.EssFiniteType.baseChange R S K
  have : Algebra.FormallySmooth K V := Algebra.FormallySmooth.of_perfectField
  obtain ⟨s, hs⟩ := Algebra.EssFiniteType.cond (R := R) (S := S)
  let A := Algebra.adjoin R (s : Set S)
  have : Algebra.FiniteType R A := Algebra.FiniteType.adjoin_of_finite s.finite_toSet
  have : Algebra.FinitePresentation R A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let M := (IsUnit.submonoid S).comap (algebraMap A S)
  have : IsLocalization M S := hs
  exact Algebra.FormallySmooth.of_formallySmooth_residueField_tensor M
end LocalSmooth

section Parameter
open IsLocalRing

private theorem dcParameterResidue (P : Type u) [Field P] [PerfectField P]
    (I : Ideal (Polynomial P)) [I.IsPrime] (hx : Polynomial.X ∈ I) :
    PerfectField (ResidueField (Localization.AtPrime I)) := by
  let A := Localization.AtPrime I
  let K := ResidueField A
  let r := algebraMap (Polynomial P) A
  let f := (residue A).comp r
  let g := f.comp Polynomial.C
  have h0 : f Polynomial.X = 0 := (residue_eq_zero_iff _).mpr
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff A I _).mpr hx)
  have hpoly (p : Polynomial P) : ∃ c, f p = g c := by
    induction p using Polynomial.induction_on' with
    | add a b ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨d, hd⟩ := hb
      exact ⟨c + d, by rw [map_add, hc, hd, map_add]⟩
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, h0]
      cases n with
      | zero => exact ⟨c, by rw [pow_zero, mul_one]; rfl⟩
      | succ n => exact ⟨0, by rw [pow_succ, mul_zero, mul_zero, map_zero]⟩
  have hs : Function.Surjective g := by
    intro x
    obtain ⟨y, rfl⟩ := residue_surjective (R := A) x
    obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj I.primeCompl y
    have hb : f b ≠ 0 := ((IsLocalization.map_units A b).map (residue A)).ne_zero
    have he : residue A y * f b = f a :=
      (map_mul (residue A) _ _).symm.trans (congrArg (residue A) h)
    obtain ⟨c, hc⟩ := hpoly a
    obtain ⟨d, hd⟩ := hpoly b
    exact ⟨c / d, by rw [map_div₀, ← hc, ← hd, div_eq_iff hb, he]⟩
  let : Algebra P K := g.toAlgebra
  have : Algebra.IsAlgebraic P K := by
    constructor
    intro x
    obtain ⟨c, rfl⟩ := hs x
    exact (isIntegral_algebraMap (R := P) (A := K) (x := c)).isAlgebraic
  exact Algebra.IsAlgebraic.perfectField P

private theorem dcParameterMap {R S : Type u} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [IsLocalRing S] (f : R →+* S)
    (hf : Function.Injective f) (I : Ideal R) [I.IsPrime] (hi : I = (maximalIdeal S).comap f)
    (hm : I.map f = maximalIdeal S) :
    let A := Localization.AtPrime I
    ∃ g : A →+* S, Function.Injective g ∧
      (∀ x, g (algebraMap R A x) = f x) ∧ (maximalIdeal A).map g = maximalIdeal S := by
  let A := Localization.AtPrime I
  let r := algebraMap R A
  have h (b : I.primeCompl) : IsUnit (f b) := by
    apply notMem_maximalIdeal.mp
    intro hb
    exact b.property (hi.symm ▸ (show b.val ∈ (maximalIdeal S).comap f from hb))
  let g : A →+* S := IsLocalization.lift h
  have e (x : R) : g (r x) = f x := IsLocalization.lift_eq h x
  refine ⟨g, ?_, e, ?_⟩
  · apply (injective_iff_map_eq_zero g).mpr
    intro a ha
    obtain ⟨⟨x, y⟩, hx⟩ := IsLocalization.surj I.primeCompl a
    change a * r y = r x at hx
    have hz : x = 0 := by
      apply hf
      rw [← e, ← hx, map_mul, ha, zero_mul, map_zero]
    rw [hz, map_zero] at hx
    exact (IsLocalization.map_units A y).mul_right_cancel (hx.trans (zero_mul _).symm)
  · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal I A, Ideal.map_map]
    have eg : g.comp r = f := RingHom.ext e
    rw [show g.comp (algebraMap R A) = f from eg, hm]

end Parameter

section ParameterSmooth
open IsLocalRing

/- Send the polynomial variable to a uniformizer. Localize the polynomial
ring at the inverse image of the maximal ideal. The map is flat by
torsion-freeness and its closed fiber is the residue field. -/
private theorem dcDvr (P S : Type u) [Field P] [PerfectField P] [CommRing S]
    [IsDomain S] [IsDiscreteValuationRing S] [Algebra P S] [Algebra.EssFiniteType P S] :
    Algebra.FormallySmooth P S := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible S
  let f := (Polynomial.aeval (R := P) t).toRingHom
  have hinj : Function.Injective f := by
    apply transcendental_iff_injective.mp
    intro ha
    exact ht.not_isUnit (ha.isIntegral.isUnit ht.ne_zero)
  have hX : f Polynomial.X = t := Polynomial.aeval_X t
  let I := (maximalIdeal S).comap f
  have : I.IsPrime := Ideal.comap_isPrime _ _
  have hx : Polynomial.X ∈ I := by
    change f Polynomial.X ∈ maximalIdeal S
    rw [hX]
    exact ht.not_isUnit
  have hm : I.map f = maximalIdeal S := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl) ?_
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp ht,
      Ideal.span_singleton_le_iff_mem, ← hX]
    exact Ideal.mem_map_of_mem _ hx
  let A := Localization.AtPrime I
  obtain ⟨g, hg, he, hm'⟩ := dcParameterMap f hinj I rfl hm
  let : Algebra A S := g.toAlgebra
  have : IsScalarTower P A S := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply P (Polynomial P) A]
    exact ((he _).trans ((Polynomial.aeval (R := P) t).commutes x)).symm
  have : Module.IsTorsionFree A S := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro x y h
    rw [Algebra.smul_def] at h
    exact (mul_eq_zero.mp h).imp_left (fun h' => hg (h'.trans (map_zero g).symm))
  have : Module.Flat A S := by unfold A; infer_instance
  have : PerfectField (ResidueField A) := dcParameterResidue P I hx
  have : Algebra.EssFiniteType A S := Algebra.EssFiniteType.of_comp P A S
  have : Algebra.FormallySmooth A S := dcLocalSmooth A S hm'
  have : Algebra.FormallySmooth (Polynomial P) A :=
    Algebra.FormallySmooth.of_isLocalization I.primeCompl
  have : Algebra.FormallySmooth P A := Algebra.FormallySmooth.comp P (Polynomial P) A
  exact Algebra.FormallySmooth.comp P A S

end ParameterSmooth

/- At the zero prime use smoothness of an essentially finite type field
over a perfect field. All other local rings are discrete valuation rings. -/
private theorem dcSmoothResult (P : Type u) [Field P] : dcSmoothDedekind P := by
  intro hp A _ _ _ _
  have hf : Algebra.FinitePresentation P A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  refine (Algebra.smooth_iff P A).mpr ⟨Algebra.smoothLocus_eq_univ_iff.mp ?_, hf⟩
  apply Set.eq_univ_of_forall
  intro p
  let I := p.asIdeal
  let S := Localization.AtPrime I
  change Algebra.FormallySmooth P S
  have : Algebra.EssFiniteType A S := Algebra.EssFiniteType.of_isLocalization S I.primeCompl
  have : Algebra.EssFiniteType P S := Algebra.EssFiniteType.comp P A S
  by_cases h : I = ⊥
  · have he : IsLocalRing.maximalIdeal S = ⊥ := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal I S]
      exact (congrArg (Ideal.map (algebraMap A S)) h).trans Ideal.map_bot
    let : Field S := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr he).toField
    exact Algebra.FormallySmooth.of_perfectField
  · have : IsDiscreteValuationRing S :=
      @IsDedekindDomainDvr.is_dvr_at_nonzero_prime A _ (inferInstance : IsDomain A)
        inferInstance I h inferInstance
    exact dcDvr P S
/-- Part 6. Descent, normalization, and comparison with geometric automorphisms. -/
theorem descendCurve (k : Type u) [Field k] (G : Type u) [Group G] [Finite G]
    (A : Recipe (ringChar k)) (hq : Realizes A G)
    (hgeo : ∀ (L : Type u) [Field L] [IsAlgClosed L], ringChar L = ringChar k →
      ∃ B : Label A L, Function.Surjective B.act ∧ Lifts B) :
    let base := Spec (CommRingCat.of k)
    let extension := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
    ∃ (C : Scheme.{u}) (f : C ⟶ base),
      Smooth f ∧ IsProper f ∧ GeometricallyIntegral f ∧
        topologicalKrullDim C = 1 ∧
        Function.Injective (fun a : Aut (Over.mk f) => (Over.pullback extension).mapIso a) ∧
        ∃ i : G →* Aut (Over.mk f),
          Function.Bijective (fun g => (Over.pullback extension).mapIso (i g)) := by
  apply dcWithConstruction k G A hq hgeo
  apply dcLineConstruction k
  apply dcReduceLine k
  · apply dcProjectiveLine k
    exact dcDehom _
  · apply dcNormSmooth
    exact dcSmoothResult _

theorem main_proof : type_of% @OMA.S_mo_418626.main.{u} := by
  intro k _ G _ _
  obtain ⟨A, hq⟩ := makeRecipe (ringChar k) G
  have hgeo : ∀ (L : Type u) [Field L] [IsAlgClosed L], ringChar L = ringChar k →
      ∃ B : Label A L, Function.Surjective B.act ∧ Lifts B := by
    intro L _ _ hp
    obtain ⟨B, hl⟩ := localAnalysis A L hp
    have hs : Function.Surjective B.act := by
      intro g
      change g ∈ B.act.range
      rw [generateSymmetric A.odd hl.moves]
      exact Subgroup.mem_top g
    exact ⟨B, hs, liftToDeck hp B hl hs (preserveLine hp B hl hs)⟩
  obtain ⟨C, f, hsm, hpr, hint, hdim, hinj, i, hbi⟩ := descendCurve k G A hq hgeo
  have hi : Function.Bijective i := by
    constructor
    · intro x y h
      apply hbi.1
      exact congrArg (fun a : Aut (Over.mk f) => (Over.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).mapIso a) h
    · intro a
      obtain ⟨x, hx⟩ := hbi.2 ((Over.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).mapIso a)
      exact ⟨x, hinj hx⟩
  refine ⟨C, f, hsm, hpr, hint, hdim, ⟨MulEquiv.ofBijective i hi⟩, hinj, ?_⟩
  intro a
  obtain ⟨x, hx⟩ := hbi.2 a
  exact ⟨i x, hx⟩

end OMA.S_mo_418626
theorem OMA.solution : type_of% @OMA.S_mo_418626.main := OMA.S_mo_418626.main_proof
