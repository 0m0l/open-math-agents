import OMAReductions.R_opg_unions_of_triangle_free_graphs_R1_H2_R1

-- Credit: @longvvy
/-
The mathematical construction follows toktatop, "A candidate solution to
Erdős problem 595", sections 2–8 (review draft 2).
https://github.com/Toktatop/erdos-595/blob/main/Paper/Erdos595-toktatop.md

We give a Mathlib proof, using arbitrary well-orders and Cantor's theorem
in place of estimates on partition cardinals. The assumption on the
size of the continuum in this step will not be needed.
-/

noncomputable section
namespace TriangleUnion

open Function

private lemma repeatValue {A : Type} (f : Set A → A) :
    ∃ i j, i ≠ j ∧ f i = f j := by
  by_contra! h
  exact cantor_injective f fun i j e => by_contra fun n => h i j n e

private lemma orderOn (A : Type) : ∃ _ : LinearOrder A, WellFoundedLT A := by
  let : LinearOrder A := IsWellOrder.linearOrder WellOrderingRel
  exact ⟨this, ⟨IsWellFounded.wf (r := WellOrderingRel)⟩⟩

private lemma larger (A : Type) :
    ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I),
      ∀ f : I → A, ∃ i j, i ≠ j ∧ f i = f j := by
  obtain ⟨o, w⟩ := orderOn (Set A)
  exact ⟨Set A, o, w, repeatValue⟩

-- Recursion with a local postcondition. The previous values are presented
-- only at strictly smaller indices.
private lemma build {J : Type} [LinearOrder J] [WellFoundedLT J] {Y : J → Type}
    (P : ∀ i : J, (∀ j, j < i → Y j) → Y i → Prop)
    (step : ∀ i p, ∃ y, P i p y) :
    ∃ f : ∀ i, Y i, ∀ i, P i (fun j _ => f j) (f i) := by
  choose F hF using step
  refine ⟨wellFounded_lt.fix F, fun i => ?_⟩
  exact (congrArg (P i (fun j _ => wellFounded_lt.fix F j))
    (wellFounded_lt.fix_eq F i)).mpr (hF i _)

-- Thin out the last coordinate. Each candidate endpoint has a transcript
-- of tests and comparison bits. Equal transcripts reconstruct the same
-- choices, by minimality at each stage.
private lemma lastPoint (J A : Type) [LinearOrder J] [WellFoundedLT J] :
    ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I),
    ∀ T : (i : J) → (∀ j : J, j < i → I) → I → A,
    ∃ (f : J → I) (u : I), StrictMono f ∧
      ∀ i, T i (fun j _ => f j) (f i) = T i (fun j _ => f j) u := by
  obtain ⟨I, o, w, big⟩ := larger (J → A × Prop)
  refine ⟨I, o, w, fun T => ?_⟩
  let pool := fun (u : I) (i : J) (p : ∀ j : J, j < i → I) =>
    {z : I | T i p z = T i p u ∧ ∀ j h, p j h < u → p j h < z}
  have mem (u : I) (i : J) (p : ∀ j : J, j < i → I) : u ∈ pool u i p :=
    ⟨rfl, fun _ _ h => h⟩
  have seq (u : I) : ∃ f : J → I, ∀ i,
      f i ∈ pool u i (fun j _ => f j) ∧
      ∀ z ∈ pool u i (fun j _ => f j), f i ≤ z := by
    apply build (Y := fun _ => I) (fun i p y => y ∈ pool u i p ∧ ∀ z ∈ pool u i p, y ≤ z)
    intro i p
    have ne : (pool u i p).Nonempty := ⟨u, mem u i p⟩
    exact ⟨_, wellFounded_lt.min_mem _ ne, fun _ hz =>
      le_of_not_gt (wellFounded_lt.not_lt_min _ hz)⟩
  choose f hf using seq
  let record := fun (u : I) (i : J) => (T i (fun j _ => f u j) u, f u i < u)
  obtain ⟨u, v, ne, e⟩ := big record
  have bit (i : J) : f u i < u ↔ f v i < v := Iff.of_eq (congrArg Prod.snd (congrFun e i))
  have same (i : J) : f u i = f v i := by
    refine wellFounded_lt.induction (C := fun i => f u i = f v i) i ?_
    intro i ih
    have ep : (fun j (_ : j < i) => f u j) = (fun j (_ : j < i) => f v j) :=
      funext fun j => funext fun hj => ih j hj
    have et : T i (fun j _ => f u j) u = T i (fun j _ => f v j) v :=
      congrArg Prod.fst (congrFun e i)
    have eq : pool u i (fun j _ => f u j) = pool v i (fun j _ => f v j) := by
      ext z
      change (T i (fun j _ => f u j) z = T i (fun j _ => f u j) u ∧
                ∀ j, j < i → f u j < u → f u j < z) ↔
             (T i (fun j _ => f v j) z = T i (fun j _ => f v j) v ∧
                ∀ j, j < i → f v j < v → f v j < z)
      rw [et, ep]
      exact and_congr_right fun _ => forall_congr' fun j =>
        forall_congr' fun hj => by rw [bit, ih j hj]
    exact le_antisymm ((hf u i).2 _ (eq.symm ▸ (hf v i).1))
      ((hf v i).2 _ (eq ▸ (hf u i).1))
  have below (i : J) : f u i < u := by
    by_contra hn
    have eu := le_antisymm ((hf u i).2 u (mem _ _ _)) (le_of_not_gt hn)
    have ev := le_antisymm ((hf v i).2 v (mem _ _ _)) (le_of_not_gt (mt (bit i).mpr hn))
    exact ne (eu.symm.trans ((same i).trans ev))
  exact ⟨f u, u, fun {i j} h => (hf u j).1.2 i h (below i), fun i => (hf u i).1.1⟩

private lemma thin1 (J C : Type) [LinearOrder J] [WellFoundedLT J] [Inhabited C] :
    ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I),
    ∀ col : I → C, ∃ (f : J → I) (tone : C), StrictMono f ∧
      ∀ a, col (f a) = tone := by
  obtain ⟨I, o, w, last⟩ := lastPoint J C
  refine ⟨I, o, w, fun col => ?_⟩
  obtain ⟨f, u, hf, hs⟩ := last fun _ _ => col
  exact ⟨f, col u, hf, hs⟩

private lemma thin2 (J C : Type) [LinearOrder J] [WellFoundedLT J] [Inhabited C] :
    ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I),
    ∀ col : I → I → C, ∃ (f : J → I) (tone : C), StrictMono f ∧
      ∀ a b, a < b → col (f a) (f b) = tone := by
  obtain ⟨K, oK, wK, ind⟩ := thin1 J C
  obtain ⟨I, o, w, last⟩ := lastPoint K (K → C)
  refine ⟨I, o, w, fun col => ?_⟩
  obtain ⟨f, u, hf, hs⟩ := last fun i p x a =>
    if ha : a < i then
      col (p a ha) x else default
  obtain ⟨g, d, hg, hd⟩ := ind fun a => col (f a) u
  refine ⟨f ∘ g, d, hf.comp hg, fun a b ha => ?_⟩
  have e := congrFun (hs (g b)) (g a)
  simp only [dif_pos (hg ha)] at e
  exact e.trans (hd a)

private lemma thin3 (J C : Type) [LinearOrder J] [WellFoundedLT J] [Inhabited C] :
    ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I),
    ∀ col : I → I → I → C, ∃ (f : J → I) (tone : C), StrictMono f ∧
      ∀ a b c, a < b → b < c → col (f a) (f b) (f c) = tone := by
  obtain ⟨K, oK, wK, ind⟩ := thin2 J C
  obtain ⟨I, o, w, last⟩ := lastPoint K (K → K → C)
  refine ⟨I, o, w, fun col => ?_⟩
  obtain ⟨f, u, hf, hs⟩ := last fun i p x a b =>
    if ha : a < i then if hb : b < i then
      col (p a ha) (p b hb) x else default else default
  obtain ⟨g, d, hg, hd⟩ := ind fun a b => col (f a) (f b) u
  refine ⟨f ∘ g, d, hf.comp hg, fun a b c ha hb => ?_⟩
  have e := congrFun (congrFun (hs (g c)) (g a)) (g b)
  simp only [dif_pos (hg (ha.trans hb)), dif_pos (hg hb)] at e
  exact e.trans (hd a b ha)

private lemma thin4 (J C : Type) [LinearOrder J] [WellFoundedLT J] [Inhabited C] :
    ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I),
    ∀ col : I → I → I → I → C, ∃ (f : J → I) (tone : C), StrictMono f ∧
      ∀ a b c d, a < b → b < c → c < d → col (f a) (f b) (f c) (f d) = tone := by
  obtain ⟨K, oK, wK, ind⟩ := thin3 J C
  obtain ⟨I, o, w, last⟩ := lastPoint K (K → K → K → C)
  refine ⟨I, o, w, fun col => ?_⟩
  obtain ⟨f, u, hf, hs⟩ := last fun i p x a b c =>
    if ha : a < i then if hb : b < i then if hc : c < i then
      col (p a ha) (p b hb) (p c hc) x else default else default else default
  obtain ⟨g, d, hg, hd⟩ := ind fun a b c => col (f a) (f b) (f c) u
  refine ⟨f ∘ g, d, hf.comp hg, fun a b c d ha hb hc => ?_⟩
  have e := congrFun (congrFun (congrFun (hs (g d)) (g a)) (g b)) (g c)
  simp only [dif_pos (hg (ha.trans (hb.trans hc))), dif_pos (hg (hb.trans hc)), dif_pos (hg hc)] at e
  exact e.trans (hd a b c ha hb)

private abbrev Shade := Set ℕ

-- A table can prescribe an arbitrary subset of I in one row while
-- keeping the response constant.
private lemma row {A I : Type} (t : (A → Set I) → A) :
    ∃ a, ∀ L, ∃ M, t M = a ∧ M a = L := by
  by_contra! h
  choose M hm using h
  exact hm (t M) M rfl rfl

private lemma alphabets (I : Type) [LinearOrder I] [WellFoundedLT I] :
    ∃ A : I → Type, ∀ i, Nonempty (A i ≃ (∀ j, j < i → (A j → Set I) → Shade)) := by
  let F := fun (i : I) (p : ∀ j, j < i → Type) =>
    (∀ j, (h : j < i) → (p j h → Set I) → Shade)
  refine ⟨wellFounded_lt.fix F, fun i => ⟨Equiv.cast ?_⟩⟩
  exact wellFounded_lt.fix_eq F i

-- In the layered directed graph we can specify the outgoing layers of a
-- representative arbitrarily. Its colors to those layers do not depend
-- on the representatives subsequently chosen in them.
private lemma layers (I : Type) [LinearOrder I] [WellFoundedLT I] :
    ∃ (P : Type) (level : P → I) (R : P → P → Prop),
      (∀ x y, R x y → level x < level y) ∧
      ∀ χ : P → P → Shade, ∃ (v : I → Set I → P) (c : I → Set I → I → Shade),
        (∀ i L, level (v i L) = i) ∧
        (∀ i L j M, R (v i L) (v j M) ↔ i < j ∧ j ∈ L) ∧
        ∀ i L j M, i < j → χ (v i L) (v j M) = c i L j := by
  obtain ⟨A, ha⟩ := alphabets I
  let e := fun i => (ha i).some
  let Past := fun i => ∀ j, j < i → A j
  let P := Σ i, Past i × (A i → Set I)
  let R := fun x y : P => ∃ h : x.1 < y.1, y.1 ∈ x.2.2 (y.2.1 x.1 h)
  refine ⟨P, Sigma.fst, R, fun _ _ h => h.choose, fun χ => ?_⟩
  let tab := fun (i : I) (p : Past i) (M : A i → Set I) =>
    (e i).symm fun j h N => χ ⟨j, (fun k hk => p k (hk.trans h)), N⟩ ⟨i, p, M⟩
  obtain ⟨q, hq⟩ := build (Y := A)
    (fun i p a => ∀ L, ∃ M, tab i p M = a ∧ M a = L) (fun i p => row (tab i p))
  choose masks hm hs using hq
  let v := fun i L => (⟨i, (fun j _ => q j), masks i L⟩ : P)
  refine ⟨v, fun i L j => χ (v i L) (v j ∅), fun _ _ => rfl, ?_, ?_⟩
  · intro i L j M
    change (∃ _ : i < j, j ∈ masks i L (q i)) ↔ _
    rw [hs]
    exact exists_prop
  · intro i L j M h
    have eq := (e j).symm.injective
      (show (e j).symm _ = (e j).symm _ from (hm j M).trans (hm j ∅).symm)
    exact congrFun (congrFun (congrFun eq i) h) (masks i L)

-- With a fixed later point t we only need to test the two gaps below t.
private abbrev Paint := (Option Shade) × Prop × Prop

private lemma smallMiss {B J I : Type} (large : ∀ f : J → B, ∃ i j, i ≠ j ∧ f i = f j)
    {u : J → I} (hu : Injective u) {L : Set I} (hs : ∃ f : B → I, L ⊆ Set.range f) :
    ¬ ∀ j, u j ∈ L := by
  intro h
  obtain ⟨f, hf⟩ := hs
  choose g hg using fun j => hf (h j)
  obtain ⟨i, j, n, e⟩ := large g
  exact n (hu ((hg i).symm.trans ((congrArg f e).trans (hg j))))

private abbrev Batch := Set Shade

private lemma indices (J : Type) [LinearOrder J] [WellFoundedLT J]
    (big : ∀ f : J → Batch, ∃ i j, i ≠ j ∧ f i = f j)
    (emb : Batch → J) (hemb : Injective emb) :
    ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I),
    ∀ c : I → Set I → I → Shade,
    ∃ (u : J → I) (t : I) (L : J → J → Set I) (d : Shade),
      StrictMono u ∧ (∀ i, u i < t) ∧
      ∀ i j, i < j → t ∈ L i j ∧ c (u i) (L i j) t = d ∧ c (u i) (L i j) (u j) = d ∧
        ∀ k, i < k → (u k ∈ L i j ↔ j = k) := by
  classical
  let W := ℕ ×ₗ J
  obtain ⟨I, o, w, ram⟩ := thin4 W Paint
  refine ⟨I, o, w, fun c => ?_⟩
  let Good := fun i j k (L : Set I) =>
    (∃ f : Batch → I, L ⊆ Set.range f) ∧ j ∈ L ∧ k ∈ L ∧ c i L j = c i L k
  let F := fun i j k => if h : ∃ L, Good i j k L then h.choose else ∅
  let label := fun i j k => if ∃ L, Good i j k L then some (c i (F i j k) j) else none
  let paint := fun i j k l => (label i j k, j ∈ F i k l, k ∈ F i j l)
  obtain ⟨g, ⟨a, b₁, b₂⟩, hg, hcol⟩ := ram paint
  let atN := fun (n : ℕ) (x : J) => g (toLex (n, x))
  have inc (n) : StrictMono (atN n) :=
    fun _ _ h => hg (Prod.Lex.right n h)
  have sep {m n : ℕ} (h : m < n) (x y : J) : atN m x < atN n y :=
    hg (Prod.Lex.left x y h)
  let x := emb ∅
  let r := atN 0 x
  let s := atN 2 x
  let t := atN 4 x
  have small : ∃ f : Batch → I, F r s t ⊆ Set.range f := by
    unfold F
    split
    · rename_i h
      exact h.choose_spec.1
    · exact ⟨fun _ => t, Set.empty_subset _⟩
  have no₁ : ¬ b₁ := by
    intro h
    apply smallMiss big (inc 1).injective small
    intro y
    have e := hcol (toLex (0, x)) (toLex (1, y)) (toLex (2, x)) (toLex (4, x))
      (Prod.Lex.left _ _ (by decide)) (Prod.Lex.left _ _ (by decide))
      (Prod.Lex.left _ _ (by decide))
    exact (congrArg (fun v : Paint => v.2.1) e).mpr h
  have no₂ : ¬ b₂ := by
    intro h
    apply smallMiss big (inc 3).injective small
    intro y
    have e := hcol (toLex (0, x)) (toLex (2, x)) (toLex (3, y)) (toLex (4, x))
      (Prod.Lex.left _ _ (by decide)) (Prod.Lex.left _ _ (by decide))
      (Prod.Lex.left _ _ (by decide))
    exact (congrArg (fun v : Paint => v.2.2) e).mpr h
  have real : ∃ d, a = some d := by
    let f := atN 1 ∘ emb
    let L := Set.range f
    obtain ⟨i, j, n, e⟩ := repeatValue (fun i => c r L (f i))
    have pair : ∃ y z : J, y < z ∧ Good r (atN 1 y) (atN 1 z) L := by
      rcases lt_or_gt_of_ne (hemb.ne n) with h | h
      · exact ⟨_, _, h, ⟨f, Set.Subset.rfl⟩, ⟨i, rfl⟩, ⟨j, rfl⟩, e⟩
      · exact ⟨_, _, h, ⟨f, Set.Subset.rfl⟩, ⟨j, rfl⟩, ⟨i, rfl⟩, e.symm⟩
    obtain ⟨y, z, h, hg₀⟩ := pair
    have he : label r (atN 1 y) (atN 1 z) = a :=
      congrArg Prod.fst (hcol (toLex (0, x)) (toLex (1, y)) (toLex (1, z)) (toLex (4, x))
        (Prod.Lex.left _ _ (by decide)) (Prod.Lex.right _ h) (Prod.Lex.left _ _ (by decide)))
    unfold label at he
    rw [if_pos (show ∃ M, Good r (atN 1 y) (atN 1 z) M from ⟨L, hg₀⟩)] at he
    exact ⟨_, he.symm⟩
  obtain ⟨d, hd⟩ := real
  refine ⟨atN 0, t, fun i j => F (atN 0 i) (atN 0 j) t, d, inc 0,
    fun i => sep (by decide : 0 < 4) i x, ?_⟩
  intro i j hij
  change t ∈ F (atN 0 i) (atN 0 j) t ∧ _
  have eq : label (atN 0 i) (atN 0 j) t = some d :=
    (congrArg Prod.fst (hcol (toLex (0, i)) (toLex (0, j)) (toLex (4, x)) (toLex (5, x))
      (Prod.Lex.right _ hij) (Prod.Lex.left _ _ (by decide))
      (Prod.Lex.left _ _ (by decide)))).trans hd
  unfold label at eq
  split at eq
  case isFalse => contradiction
  rename_i h
  have ok : Good (atN 0 i) (atN 0 j) t (F (atN 0 i) (atN 0 j) t) := by
    unfold F
    rw [dif_pos h]
    exact h.choose_spec
  have ed := Option.some.inj eq
  refine ⟨ok.2.2.1, ok.2.2.2.symm.trans ed, ed, fun k hik => ⟨?_, fun e => by subst k; exact ok.2.1⟩⟩
  intro hit
  rcases lt_trichotomy j k with hj | hj | hj
  · have e := hcol (toLex (0, i)) (toLex (0, j)) (toLex (0, k)) (toLex (4, x))
      (Prod.Lex.right _ hij) (Prod.Lex.right _ hj) (Prod.Lex.left _ _ (by decide))
    exact (no₂ ((congrArg (fun v : Paint => v.2.2) e).mp hit)).elim
  · exact hj
  · have e := hcol (toLex (0, i)) (toLex (0, k)) (toLex (0, j)) (toLex (4, x))
      (Prod.Lex.right _ hik) (Prod.Lex.right _ hj) (Prod.Lex.left _ _ (by decide))
    exact (no₁ ((congrArg (fun v : Paint => v.2.1) e).mp hit)).elim

private def Clear {P : Type} (R : P → P → Prop) (S : Set P) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x y → R x z → R y z → False

private def Rich {P : Type} (R : P → P → Prop) : Prop :=
  ∀ χ : P → P → Shade, ∃ (z : P) (S : Set P) (d : Shade),
    Clear R S ∧ (∀ x ∈ S, R x z ∧ χ x z = d) ∧
    (∀ x ∈ S, ∀ y ∈ S, R x y → χ x y = d) ∧
    ∀ h : P → ℕ, ∃ x ∈ S, ∃ y ∈ S, R x y ∧ h x = h y

private lemma batchOrder :
    ∃ (J : Type) (_ : LinearOrder J) (_ : WellFoundedLT J) (e : Batch → J),
      Injective e ∧ ∀ f : J → Batch, ∃ i j, i ≠ j ∧ f i = f j := by
  obtain ⟨o, w⟩ := orderOn (Set Batch)
  exact ⟨Set Batch, o, w, fun x => {x}, Set.singleton_injective, repeatValue⟩

-- Pairs i < j form a shift graph. If a coloring separated all consecutive
-- pairs, the sets of colors seen from different first indices would differ.
private lemma auxiliary :
    ∃ (I : Type) (_ : LinearOrder I) (P : Type) (level : P → I) (R : P → P → Prop),
      (∀ x y, R x y → level x < level y) ∧ Rich R := by
  obtain ⟨J, oJ, wJ, emb, he, big⟩ := batchOrder
  obtain ⟨I, o, w, hi⟩ := indices J big emb he
  obtain ⟨P, level, R, lt, rep⟩ := layers I
  refine ⟨I, o, P, level, R, lt, fun χ => ?_⟩
  obtain ⟨v, c, _, edge, col⟩ := rep χ
  obtain ⟨u, t, L, d, hu, ht, ok⟩ := hi c
  let X := fun i j => v (u i) (L i j)
  let S := {x | ∃ i j, i < j ∧ X i j = x}
  have rule {i j k l} (h : i < j) : R (X i j) (X k l) ↔ j = k := by
    rw [show R (X i j) (X k l) ↔ _ from edge _ _ _ _]
    constructor
    · exact fun he => ((ok i j h).2.2.2 k (hu.lt_iff_lt.mp he.1)).mp he.2
    · rintro rfl
      exact ⟨hu h, ((ok i j h).2.2.2 _ h).mpr rfl⟩
  refine ⟨v t ∅, S, d, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, j, h, rfl⟩ _ ⟨k, l, h', rfl⟩ _ ⟨m, n, _, rfl⟩ a b e
    exact h'.ne (((rule h).mp a).symm.trans (((rule h).mp b).trans ((rule h').mp e).symm))
  · rintro _ ⟨i, j, h, rfl⟩
    exact ⟨(edge _ _ _ _).mpr ⟨ht i, (ok i j h).1⟩,
      (col _ _ _ _ (ht i)).trans (ok i j h).2.1⟩
  · rintro _ ⟨i, j, h, rfl⟩ _ ⟨k, l, _, rfl⟩ e
    obtain rfl := (rule h).mp e
    exact (col _ _ _ _ (hu h)).trans (ok i j h).2.2.1
  · intro h
    let Q := fun i => {m : ℕ | ∃ j, i < j ∧ h (X i j) = m}
    have pair : ∃ i j, i < j ∧ Q i = Q j := by
      obtain ⟨i, j, n, e⟩ := big (fun i => ({Q i} : Batch))
      have a := Set.singleton_injective e
      rcases lt_or_gt_of_ne n with b | b
      · exact ⟨_, _, b, a⟩
      · exact ⟨_, _, b, a.symm⟩
    obtain ⟨i, j, hij, e⟩ := pair
    have hit : h (X i j) ∈ Q j := e ▸ (show h (X i j) ∈ Q i from ⟨j, hij, rfl⟩)
    obtain ⟨k, hjk, hk⟩ := hit
    exact ⟨X i j, ⟨i, j, hij, rfl⟩, X j k, ⟨j, k, hjk, rfl⟩, (rule hij).mpr rfl, hk.symm⟩

-- A long coordinate order. Every T-indexed family is bounded. Indeed,
-- one list enumerates all the initial segments together, using its head
-- to select the segment. The first missed point can still be enumerated
-- along with all its predecessors by reserving the empty list.
private def Long (K T : Type) [LinearOrder K] : Prop :=
  ∀ f : T → K, ∃ k, ∀ t, f t < k

private lemma longOrder (T : Type) (t₀ : T) :
    ∃ (K : Type) (_ : LinearOrder K) (_ : WellFoundedLT K), Nonempty K ∧ Long K T := by
  have base : ∃ (B : Type) (_ : LinearOrder B) (_ : WellFoundedLT B) (_ : B),
      ∀ f : List T → B, ¬ Surjective f := by
    obtain ⟨o, w⟩ := orderOn (Set (List T))
    exact ⟨_, o, w, ∅, cantor_surjective⟩
  obtain ⟨B, o, w, b, miss⟩ := base
  let K := {i : B // ∃ g : List T → B, ∀ x, x ≤ i → x ∈ Set.range g}
  let m := wellFounded_lt.min (Set.univ : Set B) ⟨b, trivial⟩
  have least : ∀ x, x ≤ m → x ∈ Set.range (fun _ : List T => m) :=
    fun x h => ⟨[], le_antisymm (le_of_not_gt (wellFounded_lt.not_lt_min _ (Set.mem_univ x))) h⟩
  refine ⟨K, inferInstance, inferInstance, ⟨⟨m, _, least⟩⟩, fun f => ?_⟩
  choose g hg using fun t => (f t).property
  let all : List T → B
    | [] => g t₀ []
    | t :: l => g t l
  have ne : {x | x ∉ Set.range all}.Nonempty := by
    by_contra hn
    exact miss all fun x => by_contra fun h => hn ⟨x, h⟩
  let k := wellFounded_lt.min _ ne
  have out : k ∉ Set.range all := wellFounded_lt.min_mem _ ne
  let cover : List T → B
    | [] => k
    | t :: l => g t l
  have inside (x : B) (hx : x ≤ k) : x ∈ Set.range cover := by
    rcases hx.eq_or_lt with rfl | h
    · exact ⟨[], rfl⟩
    have hit : x ∈ Set.range all := by
      by_contra hn
      exact wellFounded_lt.not_lt_min {y | y ∉ Set.range all} (x := x) hn h
    obtain ⟨l, rfl⟩ := hit
    cases l with
    | nil => exact ⟨[t₀], rfl⟩
    | cons t l => exact ⟨t::l, rfl⟩
  refine ⟨⟨k, cover, inside⟩, fun t => ?_⟩
  change (f t).val < k
  by_contra! h
  obtain ⟨l, hl⟩ := hg t k h
  exact out ⟨t::l, hl⟩

-- Cylinders below a common refinement must agree wherever both have
-- specified a bit. This gives closure even at limit visits.
private def Closed {X : Type} (C : Set (Set X)) (T : Type) [LinearOrder T] : Prop :=
  ∀ (q : T → Prop) (F : ∀ t, q t → Set X),
    (∀ t h, F t h ∈ C) →
    (∀ s hs t ht, s < t → F t ht ⊆ F s hs) →
    ∃ B ∈ C, ∀ t h, B ⊆ F t h

private def Stable {X D : Type} (V : Type) (C : Set (Set X)) (records : Set X → Set D)
    (B W : Set X) : Prop :=
  ∀ E ∈ C, E ⊆ B → ∀ f : X → V,
    ∃ v : V, (∃ x ∈ W, x ∈ E ∧ f x = v) ∧
      records W ⊆ records {x | x ∈ W ∧ x ∈ E ∧ f x = v}

private abbrev Visits (R V : Type) := R ×ₗ (R → V)

-- Visit every possible history in a round before proceeding to the next
-- round. One point survives *all* the cylinder refinements. Its actual
-- history would lose a different record at every round.
private lemma preserve {X R V D : Type} [LinearOrder R] [WellFoundedLT R]
    [LinearOrder (R → V)] [WellFoundedLT (R → V)]
    (large : ∀ f : R → D, ∃ i j, i ≠ j ∧ f i = f j) (v₀ : V)
    (C : Set (Set X)) (hne : ∀ B ∈ C, Set.Nonempty B)
    (closed : Closed C (Visits R V)) (records : Set X → Set D) (mono : Monotone records) :
    ∃ B ∈ C, ∃ W, Stable V C records B W := by
  classical
  by_contra! fail
  let T := Visits R V
  let Y := Set X × (X → V)
  let cut := fun (a : R) (h : R → V) (b : R) => if b < a then h b else v₀
  let visit := fun (a : R) (h : R → V) => toLex (a, cut a h)
  let cell := fun (t : T) (p : ∀ s, s < t → Y) =>
    {x : X | (∀ s hs, x ∈ (p s hs).1) ∧
      ∀ (a : R) (ha : a < (ofLex t).1),
        (p (visit a (ofLex t).2) (Prod.Lex.left _ _ ha)).2 x = (ofLex t).2 a}
  let valid := fun (t : T) (p : ∀ s, s < t → Y) =>
    (∀ s hs, (p s hs).1 ∈ C) ∧
    ∀ s hs u hu, s < u → (p u hu).1 ⊆ (p s hs).1
  let step := fun (t : T) (p : ∀ s, s < t → Y) (y : Y) =>
    valid t p → (y.1 ∈ C ∧ (∀ s hs, y.1 ⊆ (p s hs).1) ∧
      ∀ x ∈ cell t p, x ∈ y.1 →
        ¬ records (cell t p) ⊆ records {z | z ∈ cell t p ∧ z ∈ y.1 ∧ y.2 z = y.2 x})
  have possible (t : T) (p : ∀ s, s < t → Y) : ∃ y, step t p y := by
    by_cases h : valid t p
    · obtain ⟨B, hB, sub⟩ := closed (fun s => s < t) (fun s hs => (p s hs).1) h.1 h.2
      have bad := fail B hB (cell t p)
      unfold Stable at bad
      push Not at bad
      obtain ⟨E, hE, hEB, f, hf⟩ := bad
      exact ⟨(E, f), fun _ => ⟨hE, fun s hs => hEB.trans (sub s hs),
        fun x hx he => hf (f x) ⟨x, hx, he, rfl⟩⟩⟩
    · exact ⟨(∅, fun _ => v₀), fun hv => (h hv).elim⟩
  obtain ⟨F, hF⟩ := build (Y := fun _ => Y) step possible
  have good (t : T) : valid t (fun s _ => F s) := by
    refine wellFounded_lt.induction (C := fun t => valid t (fun s _ => F s)) t ?_
    intro t ih
    exact ⟨fun s hs => (hF s (ih s hs)).1,
      fun s _ u hu hsu => (hF u (ih u hu)).2.1 s hsu⟩
  obtain ⟨B, hB, sub⟩ := closed (fun _ => True) (fun s _ => (F s).1)
    (fun s _ => (hF s (good s)).1) (fun s _ u _ h => (hF u (good u)).2.1 s h)
  obtain ⟨p, hp⟩ := hne B hB
  have all (t : T) : p ∈ (F t).1 := sub t trivial hp
  obtain ⟨hist, hh⟩ := build (Y := fun _ => V)
    (fun (a : R) prev v =>
      (F (toLex (a, fun b => if h : b < a then prev b h else v₀))).2 p = v)
    (fun _ _ => ⟨_, rfl⟩)
  let t := fun a => visit a hist
  have chosen (a : R) : (F (t a)).2 p = hist a := by
    simpa only [t, visit, cut, dite_eq_ite] using hh a
  have prev (a b : R) (h : a < b) : visit a (cut b hist) = t a := by
    have e : cut a (cut b hist) = cut a hist := by
      funext i
      unfold cut
      split
      · rename_i hi
        rw [if_pos (hi.trans h)]
      · rfl
    exact congrArg (fun f => toLex (a, f)) e
  let U := fun a => cell (t a) (fun s _ => F s)
  have rule {x : X} {b : R} (hx : x ∈ U b) (a : R) (h : a < b) :
      (F (t a)).2 x = hist a := by
    have he : (F (visit a (cut b hist))).2 x = cut b hist a := hx.2 a h
    rw [prev a b h, show cut b hist a = hist a from if_pos h] at he
    exact he
  have hit (b : R) : p ∈ U b := by
    refine ⟨fun s _ => all s, fun a h => ?_⟩
    change (F (visit a (cut b hist))).2 p = cut b hist a
    rw [prev a b h, show cut b hist a = hist a from if_pos h, chosen]
  let part := fun a => {x | x ∈ U a ∧ x ∈ (F (t a)).1 ∧ (F (t a)).2 x = (F (t a)).2 p}
  have loss (a : R) : ∃ d ∈ records (U a), d ∉ records (part a) :=
    Set.not_subset.mp ((hF (t a) (good _)).2.2 p (hit a) (all _))
  choose d hd gone using loss
  have diff (a b : R) (h : a < b) : d a ≠ d b := by
    have lt : t a < t b := Prod.Lex.left _ _ h
    have sub' : U b ⊆ part a := by
      intro x hx
      refine ⟨⟨fun s hs => hx.1 s (hs.trans lt), ?_⟩, hx.1 _ lt,
        (rule hx a h).trans (chosen a).symm⟩
      intro i hi
      change (F (visit i (cut a hist))).2 x = cut a hist i
      change i < a at hi
      rw [prev i a hi, show cut a hist i = hist i from if_pos hi]
      exact rule hx i (hi.trans h)
    exact fun e => gone a (e.symm ▸ mono sub' (hd b))
  obtain ⟨a, b, n, e⟩ := large d
  exact (lt_or_gt_of_ne n).elim (fun h => diff a b h e) (fun h => diff b a h e.symm)

private abbrev PathBits (K : Type) := K → Bool

private def cone {K : Type} [LinearOrder K] (i : K) (p : PathBits K) : Set (PathBits K) :=
  {x | ∀ j, j ≤ i → x j = p j}

private def cones (K : Type) [LinearOrder K] : Set (Set (PathBits K)) :=
  {B | ∃ i p, B = cone i p}

private lemma coneNe {K : Type} [LinearOrder K] (B) (h : B ∈ cones K) : Set.Nonempty B := by
  obtain ⟨_, p, rfl⟩ := h
  exact ⟨p, fun _ _ => rfl⟩

private lemma coneClosed {K T : Type} [LinearOrder K] [LinearOrder T]
    (k₀ : K) (long : Long K T) : Closed (cones K) T := by
  classical
  intro q F hf chain
  choose i p eq using hf
  obtain ⟨k, hk⟩ := long (fun t => if h : q t then i t h else k₀)
  have bound (t) (h : q t) : i t h < k := by simpa only [dif_pos h] using hk t
  have agree (s t) (hs : q s) (ht : q t) (j : K) (a : j ≤ i s hs) (b : j ≤ i t ht) :
      p s hs j = p t ht j := by
    rcases lt_trichotomy s t with h | rfl | h
    · have mem := chain s hs t ht h
      rw [eq, eq] at mem
      exact (mem (show p t ht ∈ cone (i t ht) (p t ht) from fun _ _ => rfl) j a).symm
    · rfl
    · have mem := chain t ht s hs h
      rw [eq, eq] at mem
      exact mem (show p s hs ∈ cone (i s hs) (p s hs) from fun _ _ => rfl) j b
  have bit (j : K) : ∃ v, ∀ t ht, j ≤ i t ht → v = p t ht j := by
    by_cases h : ∃ t ht, j ≤ i t ht
    · obtain ⟨s, hs, a⟩ := h
      exact ⟨p s hs j, fun t ht b => agree s t hs ht j a b⟩
    · exact ⟨false, fun t ht b => (h ⟨t, ht, b⟩).elim⟩
  choose x hx using bit
  refine ⟨cone k x, ⟨k, x, rfl⟩, fun t h => ?_⟩
  rw [eq]
  exact fun _ hy j hj => (hy j (hj.trans (bound t h).le)).trans (hx j t h hj)

private lemma coordinates (A D V : Type) (a₀ : A) (d₀ : D) (v₀ : V) :
    ∃ (K : Type) (_ : LinearOrder K) (lab : K → A),
      (∀ i a, ∃ j, i < j ∧ lab j = a) ∧
      ∀ records : Set (PathBits K) → Set D, Monotone records →
        ∃ B ∈ cones K, ∃ W, Stable V (cones K) records B W := by
  obtain ⟨R, oR, wR, large⟩ := larger D
  obtain ⟨r, _, _, _⟩ := large (fun _ => d₀)
  obtain ⟨oH, wH⟩ := orderOn (R → V)
  let T := Visits R V
  let t₀ : T := toLex (r, fun _ => v₀)
  obtain ⟨J, oJ, _, ⟨j₀⟩, long⟩ := longOrder T t₀
  obtain ⟨oA, _⟩ := orderOn A
  let K := J ×ₗ A
  have len : Long K T := by
    intro f
    obtain ⟨j, h⟩ := long (fun t => (ofLex (f t)).1)
    exact ⟨toLex (j, a₀), fun t => Prod.Lex.left _ _ (h t)⟩
  refine ⟨K, inferInstance, fun k => (ofLex k).2, ?_, fun records mono =>
    preserve large v₀ _ coneNe (coneClosed (toLex (j₀, a₀)) len) records mono⟩
  intro i a
  obtain ⟨j, h⟩ := long (fun _ => (ofLex i).1)
  exact ⟨toLex (j, a), Prod.Lex.left _ _ (h t₀), rfl⟩

private def Split {K : Type} [LinearOrder K] (i : K) (p q : PathBits K) : Prop :=
  (∀ k, k < i → p k = q k) ∧ p i = false ∧ q i = true

private lemma halves {K : Type} [LinearOrder K] {B} (hb : B ∈ cones K)
    {A : Type} {lab : K → A} (freq : ∀ i a, ∃ j, i < j ∧ lab j = a) (a : A) :
    ∃ L ∈ cones K, L ⊆ B ∧ ∃ H ∈ cones K, H ⊆ B ∧
      ∀ p ∈ L, ∀ q ∈ H, ∃ i, lab i = a ∧ Split i p q := by
  obtain ⟨i, x, rfl⟩ := hb
  obtain ⟨j, lt, e⟩ := freq i a
  let F := fun (b : Bool) (k : K) => if k = j then b else x k
  have sub (b) : cone j (F b) ⊆ cone i x := fun _ h k hk =>
    (h k (hk.trans lt.le)).trans (if_neg (hk.trans_lt lt).ne)
  refine ⟨_, ⟨j, F false, rfl⟩, sub _, _, ⟨j, F true, rfl⟩, sub _, fun p hp q hq =>
    ⟨j, e, fun k hk => ?_, (hp j le_rfl).trans (if_pos rfl), (hq j le_rfl).trans (if_pos rfl)⟩⟩
  rw [hp k hk.le, hq k hk.le]
  simp only [F, if_neg hk.ne]

section Edges

variable {P K : Type} [LinearOrder K]

-- The first unequal bit fixes a single star across the split. Its center
-- is the projection of every right endpoint.
private def Arc (R : P → P → Prop) (lab : K → P × Set P)
    (x y : P × PathBits K) : Prop :=
  R x.1 y.1 ∧ ∃ i, Split i x.2 y.2 ∧ (lab i).1 = y.1 ∧
    x.1 ∈ (lab i).2 ∧ Clear R (lab i).2

private def graph (R : P → P → Prop) (lab : K → P × Set P) :
    SimpleGraph (P × PathBits K) where
  Adj x y := Arc R lab x y ∨ Arc R lab y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := by
    have ir (x) : ¬ Arc R lab x x := by
      rintro ⟨_, _, ⟨_, hf, ht⟩, _⟩
      exact Bool.false_ne_true (hf.symm.trans ht)
    exact ⟨fun x h => h.elim (ir x) (ir x)⟩

private lemma first {i j : K} {p q r s : PathBits K} (h : Split i p q)
    (h' : Split j r s) (e : ∀ k, p k = q k ↔ r k = s k) : i = j := by
  rcases lt_trichotomy i j with l | l | l
  · exact (Bool.false_ne_true
      (h.2.1.symm.trans (((e i).mpr (h'.1 i l)).trans h.2.2))).elim
  · exact l
  · exact (Bool.false_ne_true
      (h'.2.1.symm.trans (((e j).mp (h.1 j l)).trans h'.2.2))).elim

private lemma before {i j : K} {p q r : PathBits K} (h : Split i p r)
    (h' : Split j q r) (lt : i < j) : Split i p q :=
  ⟨fun k hk => (h.1 k hk).trans (h'.1 k (hk.trans lt)).symm, h.2.1,
    (h'.1 _ lt).trans h.2.2⟩

private lemma common {R : P → P → Prop} {lab : K → P × Set P}
    {x y w : P × PathBits K} {i j : K}
    (a : Arc R lab x y) (b : Split i x.2 w.2) (c : Split j y.2 w.2)
    (center : (lab i).1 = w.1) (n : y.1 ≠ w.1) : i = j := by
  obtain ⟨_, k, hk, ek, _⟩ := a
  rcases lt_trichotomy i j with h | h | h
  · have e := first hk (before b c h) (fun _ => Iff.rfl)
    exact (n (ek.symm.trans ((congrArg (fun l => (lab l).1) e).trans center))).elim
  · exact h
  · have rev := before c b h
    have e := first hk rev (fun _ => eq_comm)
    subst k
    exact (Bool.false_ne_true (rev.2.1.symm.trans hk.2.2)).elim

variable {I : Type} [LinearOrder I] {R : P → P → Prop}
  {level : P → I} {lab : K → P × Set P}

private lemma peel (up : ∀ x y, R x y → level x < level y)
    {n : ℕ} {s} (h : (graph R lab).IsNClique (n+1) s) :
    ∃ w ∈ s, ∃ t : Finset _, t ⊆ s ∧ (graph R lab).IsNClique n t ∧
      ∀ x ∈ t, Arc R lab x w := by
  classical
  obtain ⟨w, hw, maximal⟩ := s.exists_max_image (fun x => level x.1)
    (Finset.card_pos.mp (h.2.symm ▸ Nat.succ_pos n))
  have sub := Finset.erase_subset w s
  refine ⟨w, hw, s.erase w, sub, ⟨?_, by rw [Finset.card_erase_of_mem hw, h.2, Nat.add_sub_cancel]⟩, ?_⟩
  · exact fun _ hx _ hy nxy => h.1 (sub hx) (sub hy) nxy
  · intro x hx
    exact (show Arc R lab x w ∨ Arc R lab w x from
      h.1 (sub hx) hw (Finset.mem_erase.mp hx).1).resolve_right fun a =>
        (maximal x (sub hx)).not_gt (up _ _ a.1)

private lemma free (up : ∀ x y, R x y → level x < level y) :
    (graph R lab).CliqueFree 4 := by
  intro s hs
  obtain ⟨w, _, t, _, ht, aw⟩ := peel up hs
  obtain ⟨z, hz, u, ut, hu, az⟩ := peel up ht
  obtain ⟨y, hy, v, vu, hv, ay⟩ := peel up hu
  obtain ⟨x, hx, _⟩ := peel up hv
  have xy := ay x hx
  have yz := az y hy
  have xz := az x (vu hx)
  obtain ⟨_, i, si, ei, xi, clear⟩ := aw x (ut (vu hx))
  obtain ⟨ry, j, sj, _, yj, _⟩ := aw y (ut hy)
  obtain ⟨rz, k, sk, _, zk, _⟩ := aw z hz
  have ij := common xy si sj ei (fun h => (up _ _ ry).ne (congrArg level h))
  have ik := common xz si sk ei (fun h => (up _ _ rz).ne (congrArg level h))
  subst j k
  exact clear _ xi _ yj _ zk xy.1 xz.1 yz.1

end Edges

private lemma triple {V : Type} {G : SimpleGraph V} {c : V → V → ℕ}
    (sym : ∀ x y, c x y = c y x) {x y z : V} {d : ℕ}
    (a : G.Adj x y) (b : G.Adj x z) (e : G.Adj y z)
    (h : c x y = d) (i : c x z = d) (j : c y z = d) :
    ∃ (s : Finset V) (n : ℕ), G.IsNClique 3 s ∧
      ∀ u ∈ s, ∀ v ∈ s, u ≠ v → c u v = n := by
  classical
  refine ⟨{x, y, z}, d, SimpleGraph.is3Clique_triple_iff.mpr ⟨a, b, e⟩, ?_⟩
  intro u hu v hv ne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | contradiction | assumption | rw [sym]; assumption

-- Record individual colors on ordered pairs of projections. On the left
-- half, partition by all spoke colors simultaneously. A preserved record
-- then supplies both endpoints of a base with the required spoke color.
private lemma force {P : Type} {R : P → P → Prop} (rich : Rich R) :
    ∃ (K : Type) (_ : LinearOrder K) (lab : K → P × Set P),
      ∀ c : P × PathBits K → P × PathBits K → ℕ, (∀ x y, c x y = c y x) →
        ∃ (s : Finset (P × PathBits K)) (n : ℕ), (graph R lab).IsNClique 3 s ∧
          ∀ u ∈ s, ∀ v ∈ s, u ≠ v → c u v = n := by
  obtain ⟨p₀, _⟩ := rich (fun _ _ => ∅)
  obtain ⟨K, o, lab, freq, keep⟩ := coordinates (P × Set P) (P × P × ℕ) (P → ℕ)
    (p₀, ∅) (p₀, p₀, 0) (fun _ => 0)
  refine ⟨K, o, lab, fun c sym => ?_⟩
  let records := fun (U : Set (PathBits K)) => {e : P × P × ℕ |
    ∃ p ∈ U, ∃ q ∈ U, Arc R lab (e.1, p) (e.2.1, q) ∧ c (e.1, p) (e.2.1, q) = e.2.2}
  have mono : Monotone records := by
    rintro _ _ sub _ ⟨p, hp, q, hq, a, b⟩
    exact ⟨p, sub hp, q, sub hq, a, b⟩
  obtain ⟨B, hB, W, stable⟩ := keep records mono
  let palette := fun x y => {n | (x, y, n) ∈ records W}
  obtain ⟨z, S, d, clear, spoke, base, collision⟩ := rich palette
  obtain ⟨L, hL, l, H, hH, h, split⟩ := halves hB freq (z, S)
  obtain ⟨_, ⟨r, hr, hr', _⟩, _⟩ := stable H hH h (fun _ _ => 0)
  let w := (z, r)
  let vector := fun (p : PathBits K) (x : P) => c (x, p) w
  obtain ⟨v, ⟨p₀', hw₀, hl₀, hv⟩, all⟩ := stable L hL l vector
  have ray (x : P) (hx : x ∈ S) (p : PathBits K) (hp : p ∈ L) : Arc R lab (x, p) w := by
    obtain ⟨i, eq, s⟩ := split p hp r hr'
    refine ⟨(spoke x hx).1, i, s, ?_⟩
    rw [eq]
    exact ⟨rfl, hx, clear⟩
  obtain ⟨x, hx, y, hy, a, e⟩ := collision v
  have hit : v x ∈ palette x z :=
    ⟨p₀', hw₀, r, hr, ray x hx _ hl₀, congrFun hv x⟩
  rw [(spoke x hx).2, ← base x hx y hy a] at hit
  obtain ⟨p, ⟨_, hp, ep⟩, q, ⟨_, hq, eq⟩, pq, hpq⟩ := all (show (x, y, v x) ∈ records W from hit)
  exact triple (G := graph R lab) (x := (x, p)) (y := (y, q)) (z := w) sym
    (.inl pq) (.inl (ray x hx _ hp)) (.inl (ray y hy _ hq)) hpq
    (congrFun ep x) ((congrFun eq y).trans e.symm)

-- Assemble the graph before introducing any cardinal arithmetic premise.
private lemma arrow :
    ∃ (V : Type) (G : SimpleGraph V), G.CliqueFree 4 ∧
      ∀ color : V → V → ℕ, (∀ u v, color u v = color v u) →
        ∃ (s : Finset V) (i : ℕ), G.IsNClique 3 s ∧
          ∀ u ∈ s, ∀ v ∈ s, u ≠ v → color u v = i := by
  obtain ⟨I, o, P, level, R, up, rich⟩ := auxiliary
  obtain ⟨K, w, lab, h⟩ := force rich
  exact ⟨_, graph R lab, free up, h⟩

end TriangleUnion
end

theorem OMA.solution : OMA.R_opg_unions_of_triangle_free_graphs_R1_H2_R1.H1 := by
  intro _
  exact TriangleUnion.arrow
