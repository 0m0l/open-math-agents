import OMAStatements.S_mo_457553

namespace OMA.S_mo_457553

noncomputable section

variable {V W K R T : Type}

/- Proof outline

The first factor G satisfies Spec. It obstructs a partition by three-step
neighbourhoods, but the obstruction disappears when we skip any one vertex
at the first step for a designated part. The second factor H reads this
partition from a colouring of the product and implements the reverse
construction after each deletion. See first, Lock.compiled and makeNetwork
for the interfaces and main_proof for the order of the choices.

Paint uses total maps, with properness required only on the indicated set.
Near is the open neighbourhood operator. We iterate it, so the vertices
reached are endpoints of walks of the specified length. -/

def Good (G : SimpleGraph V) (f : V → K) (s : Set V) : Prop :=
  ∀ ⦃x y⦄, x ∈ s → y ∈ s → G.Adj x y → f x ≠ f y

def Paint (G : SimpleGraph V) (K : Type) (s : Set V) : Prop :=
  ∃ f : V → K, Good G f s

def Near (G : SimpleGraph V) (s : Set V) : Set V :=
  {y | ∃ x ∈ s, G.Adj x y}

def OK (G : SimpleGraph V) (R T : Type) (omitAt : R → Set V) : Prop :=
  ∃ p : V → R, ∀ a : R,
    Paint G T (Near G (Near G (Near G {x | p x = a} \ omitAt a)))

structure Spec (G : SimpleGraph V) (R T : Type) : Prop where
  large : ∃ x y, G.Adj x y
  conn : G.Connected
  impossible : ¬ OK G R T (fun _ => ∅)
  repair : ∀ (v : V) (i : R), OK G R T (fun a => {x | a = i ∧ x = v})

def Works (G : SimpleGraph V) (H : SimpleGraph W) (K : Type) : Prop :=
  (¬ Paint (tensorProd G H) K Set.univ) ∧
    ∀ z : V × W, Paint (tensorProd G H) K {z}ᶜ

variable {G : SimpleGraph V} {H : SimpleGraph W}

theorem boundBelow [Fintype K] (G : SimpleGraph V)
    (h : ¬ Paint G K Set.univ) : ↑(Fintype.card K) < G.chromaticNumber := by
  refine lt_of_not_ge fun hle => ?_
  obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
  exact h ⟨fun v => (Fintype.equivFin K).symm (c v),
    fun _ _ _ _ e eq => c.valid e ((Fintype.equivFin K).symm.injective eq)⟩

theorem boundAbove [Fintype K] (G : SimpleGraph V) (s : Set V)
    (h : Paint G K s) : (G.induce s).chromaticNumber ≤ ↑(Fintype.card K) := by
  obtain ⟨f, hf⟩ := h
  refine SimpleGraph.chromaticNumber_le_iff_colorable.mpr
    ⟨SimpleGraph.Coloring.mk (fun v => Fintype.equivFin K (f v.val)) ?_⟩
  intro x y e eq
  exact hf x.property y.property e ((Fintype.equivFin K).injective eq)

theorem exactNumber [Fintype K] (G : SimpleGraph V)
    (h : ¬ Paint G K Set.univ) (v : V) (d : Paint G K {v}ᶜ) :
    G.chromaticNumber = ↑(Fintype.card K + 1) := by
  classical
  obtain ⟨f, hf⟩ := d
  apply le_antisymm
  · rw [← Fintype.card_option]
    refine SimpleGraph.chromaticNumber_le_iff_colorable.mpr
      ⟨SimpleGraph.Coloring.mk (fun x =>
        Fintype.equivFin (Option K) (if x = v then none else some (f x))) ?_⟩
    intro x y e eq
    have z := (Fintype.equivFin (Option K)).injective eq
    by_cases a : x = v
    · have b : y ≠ v := fun b => e.ne (a.trans b.symm)
      simp [a, b] at z
    by_cases b : y = v
    · simp [a, b] at z
    exact hf a b e (by simpa [a, b] using z)
  · have hl := boundBelow G h
    rw [Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt hl

theorem finish [Fintype V] [Fintype W] [Fintype K] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hedge : ∃ x y, G.Adj x y)
    (h : Works G H K) :
    1 < Fintype.card (V × W) ∧ IsVertexCritical (tensorProd G H) := by
  obtain ⟨x, y, e⟩ := hedge
  obtain ⟨w⟩ := ‹Nonempty W›
  refine ⟨Fintype.one_lt_card_iff.mpr
    ⟨(x,w), (y,w), fun he => e.ne (congrArg Prod.fst he)⟩, ?_⟩
  intro z
  exact lt_of_le_of_lt (boundAbove _ _ (h.2 z)) (boundBelow _ h.1)

theorem hasNbr {G : SimpleGraph V} (conn : G.Connected)
    (large : ∃ x y, G.Adj x y) (x : V) : ∃ y, G.Adj x y := by
  obtain ⟨a,b,h⟩ := large
  by_cases hx : x = a
  · exact ⟨b, hx.symm ▸ h⟩
  obtain ⟨p⟩ := conn.preconnected x a
  cases p with
  | nil => exact (hx rfl).elim
  | cons e _ => exact ⟨_,e⟩

def Across (H : SimpleGraph W) (f g : W → K) : Prop :=
  ∀ ⦃w z⦄, H.Adj w z → f w ≠ g z

theorem Across.flip {H : SimpleGraph W} {f g : W → K} (h : Across H f g) :
    Across H g f :=
  fun _ _ e => (h e.symm).symm

def InList (L : W → Set K) (f : W → K) : Prop := ∀ w, f w ∈ L w

/- We need an arbitrarily high ratio of palette size to fold size with
no closed walk of length seven. The latter condition gives two colours
on each ball of radius three. The proof of the ratio bound uses only
counts of finite sets. -/

namespace Wide

open Classical Finset

def OddFree (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b c d e f g⦄, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e →
    G.Adj e f → G.Adj f g → G.Adj g a → False

abbrev LiftV (V : Type) := Option (Fin 4 × V)

def Step (G : SimpleGraph V) : LiftV V → LiftV V → Prop
  | none, none => False
  | none, some (j,_) => j.val = 3
  | some (i,_), none => i.val = 3
  | some (i,x), some (j,y) =>
    G.Adj x y ∧ ((i.val = 0 ∧ j.val = 0) ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val)

def up (G : SimpleGraph V) : SimpleGraph (LiftV V) where
  Adj := Step G
  symm := by
    constructor
    rintro (_|⟨i,x⟩) (_|⟨j,y⟩) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm,by have := h.2; omega⟩
  loopless := by
    constructor
    rintro (_|⟨i,x⟩) h
    · exact h
    · exact h.1.ne rfl

def level : LiftV V → ℕ
  | none => 4
  | some (i,_) => i.val

theorem move {x y : LiftV V} (e : (up G).Adj x y) :
    (level x = 0 ∧ level y = 0) ∨ level x + 1 = level y ∨ level y + 1 = level x := by
  change Step G x y at e
  rcases x with _|⟨i,x⟩ <;> rcases y with _|⟨j,y⟩ <;> simp only [Step,level] at * <;> omega

theorem noTip {a b c d e f g : LiftV V}
    (ab : (up G).Adj a b) (bc : (up G).Adj b c) (cd : (up G).Adj c d)
    (de : (up G).Adj d e) (ef : (up G).Adj e f) (fg : (up G).Adj f g)
    (ga : (up G).Adj g a) : ∃ x, a = some x := by
  cases a with
  | some x => exact ⟨x,rfl⟩
  | none =>
    have aux {x y : LiftV V} (h : (up G).Adj x y) (hx : level x = 4) : level y = 3 := by
      have := move h
      have hy : level y ≤ 4 := by cases y <;> simp [level]
      omega
    have hb := aux ab rfl
    have hg := aux ga.symm rfl
    have hc : level c = 2 ∨ level c = 4 := by have := move bc; omega
    have hf : level f = 2 ∨ level f = 4 := by have := move fg; omega
    have hd : level d = 1 ∨ level d = 3 ∨ level d = 5 := by have := move cd; omega
    have he : level e = 1 ∨ level e = 3 ∨ level e = 5 := by have := move ef; omega
    have := move de
    omega

theorem noOdd (h : OddFree G) : OddFree (up G) := by
  intro a b c d e f g ab bc cd de ef fg ga
  obtain ⟨a',rfl⟩ := noTip ab bc cd de ef fg ga
  obtain ⟨b',rfl⟩ := noTip bc cd de ef fg ga ab
  obtain ⟨c',rfl⟩ := noTip cd de ef fg ga ab bc
  obtain ⟨d',rfl⟩ := noTip de ef fg ga ab bc cd
  obtain ⟨e',rfl⟩ := noTip ef fg ga ab bc cd de
  obtain ⟨f',rfl⟩ := noTip fg ga ab bc cd de ef
  obtain ⟨g',rfl⟩ := noTip ga ab bc cd de ef fg
  exact h ab.1 bc.1 cd.1 de.1 ef.1 fg.1 ga.1

structure Fold (G : SimpleGraph V) (K : Type) (s : ℕ) where
  set : V → Finset K
  size : ∀ v, (set v).card = s
  edge : ∀ ⦃v w⦄, G.Adj v w → Disjoint (set v) (set w)

variable {s : ℕ}

def part (A B C : Finset K) [Fintype K] :=
  ((A ∩ B) ×ˢ (univ : Finset K)) ∪ ((C \ A) ×ˢ A)

theorem part_size [Fintype K] {A B C : Finset K}
    (a : A.card = s) (c : C.card = s) :
    (part A B C).card + (A \ B).card * Fintype.card K =
      s * Fintype.card K + (A \ C).card * s := by
  have h : (C \ A).card = (A \ C).card := by
    rw [card_sdiff, card_sdiff, a, c, inter_comm]
  have d : Disjoint ((A ∩ B) ×ˢ (univ : Finset K)) ((C \ A) ×ˢ A) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp (mem_product.mp hy).1).2 (mem_inter.mp (mem_product.mp hx).1).1
  unfold part
  rw [card_union_of_disjoint d, card_product, card_product, card_univ, h]
  have e : (A ∩ B).card + (A \ B).card = s := by
    rw [add_comm,card_sdiff_add_card_inter,a]
  rw [← a]
  rw [← a] at e
  nlinarith

theorem part_sep [Fintype K] {A B C D E F : Finset K}
    (ad : Disjoint A D) (bf : Disjoint B F) (ce : Disjoint C E) :
    Disjoint (part A B C) (part D E F) := by
  apply disjoint_left.mpr
  rintro ⟨x,y⟩ hx hy
  simp only [part,mem_union,mem_product,mem_inter,mem_sdiff] at hx hy
  rcases hx with ⟨⟨ha,hb⟩,_⟩ | ⟨⟨hc,_⟩,ha⟩ <;>
    rcases hy with ⟨⟨hd,he⟩,_⟩ | ⟨⟨hf,_⟩,hd⟩
  · exact disjoint_left.mp ad ha hd
  · exact disjoint_left.mp bf hb hf
  · exact disjoint_left.mp ce hc he
  · exact disjoint_left.mp ad ha hd

def trim {K : Type} (G : SimpleGraph V) (S : V → Finset K)
    (size : ∀ v, s ≤ (S v).card)
    (edge : ∀ ⦃v w⦄, G.Adj v w → Disjoint (S v) (S w)) : Fold G K s := by
  let em (v : V) := Classical.choice (Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin s) ≤ Fintype.card (S v) by simpa using size v))
  let f (v : V) (i : Fin s) : K := em v i
  let A (v : V) := univ.image (f v)
  have ha (v : V) : A v ⊆ S v := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (em v i).property
  have hb (v : V) : (A v).card = s := by
    have hi : Function.Injective (f v) := fun _ _ h => (em v).injective (Subtype.ext h)
    exact (card_image_of_injective univ hi).trans (by simp)
  exact ⟨A,hb,fun v w e => Disjoint.mono (ha v) (ha w) (edge e)⟩

def coeff (m : ℕ) := m*m + m + 1

abbrev Out (m s : ℕ) [Fintype K] (Y : Finset K) :=
  ((Fin (m*m) × (K × K)) ⊕ (Fin m × (K × K)) ⊕ (K × K)) ⊕
    (Fin s × {k : K // k ∉ Y})

/- Read A, B, C, D from the four levels over one vertex, and Y from
the apex. The weights in this disjoint sum compensate for the losses
in successive intersections. After trimming we gain a uniform amount
on the palette to fold ratio each time we descend a level of iteration. -/

def mix (m s : ℕ) [Fintype K] (Y A B C D : Finset K) : Finset (Out m s Y) :=
  ((univ ×ˢ part A A B).disjSum ((univ ×ˢ part A B C).disjSum (part A C D))).disjSum
    (univ ×ˢ A.subtype (· ∉ Y))

theorem sumSep {α β : Type} {a b : Finset α} {c d : Finset β}
    (e : Disjoint a b) (f : Disjoint c d) : Disjoint (a.disjSum c) (b.disjSum d) := by
  apply disjoint_left.mpr
  rintro (x|x) hx hy
  · exact disjoint_left.mp e (by simpa using hx : x ∈ a) (by simpa using hy)
  · exact disjoint_left.mp f (by simpa using hx : x ∈ c) (by simpa using hy)

theorem mixSize [Fintype K] {m : ℕ} (hm : Fintype.card K ≤ m * s)
    {Y A B C D : Finset K} (a : A.card = s) (b : B.card = s) (c : C.card = s)
    (d : D.card = s) (dy : Disjoint D Y) :
    s * (Fintype.card K * coeff m + s) ≤ (mix m s Y A B C D).card := by
  have h : A ∩ Y ⊆ A \ D := fun x hx =>
    mem_sdiff.mpr ⟨(mem_inter.mp hx).1, fun hd =>
      disjoint_left.mp dy hd (mem_inter.mp hx).2⟩
  have h1 : s ≤ (A \ Y).card + (A \ D).card := by
    have := card_le_card h
    have := card_sdiff_add_card_inter A Y
    omega
  have h2 : A.filter (· ∉ Y) = A \ Y := by ext; simp
  have ab := part_size (B := A) a b
  rw [show (A \ A).card = 0 by simp, zero_mul,add_zero] at ab
  have ac := part_size (B := B) a c
  have ad := part_size (B := C) a d
  simp only [mix, card_disjSum, card_product, card_univ, Fintype.card_fin,
    card_subtype,h2,coeff]
  nlinarith only [congrArg (fun z => m*m*z) ab, congrArg (fun z => m*z) ac, ad,
    Nat.mul_le_mul_left s h1, Nat.mul_le_mul_left (m * (A \ B).card) hm,
    Nat.mul_le_mul_left (A \ C).card hm]

theorem outSize [Fintype K] {Y : Finset K} (m : ℕ) (h : Y.card = s) :
    Fintype.card (Out m s Y) + s*s =
    Fintype.card K * (Fintype.card K * coeff m + s) := by
  have aux : Fintype.card {k : K // k ∉ Y} + s = Fintype.card K := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, h]
    have hc := card_le_univ Y
    omega
  simp only [Out, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,coeff]
  nlinarith only [congrArg (fun z => s*z) aux]

def shrink [Fintype K] {m : ℕ} (hm : Fintype.card K ≤ m * s) (A : Fold (up G) K s) :
    Fold G (Out m s (A.set none)) (s * (Fintype.card K * coeff m + s)) := by
  let f (x : V) (i : Fin 4) := A.set (some (i,x))
  apply trim G (fun x => mix m s (A.set none) (f x 0) (f x 1) (f x 2) (f x 3))
  · intro v
    exact mixSize hm (A.size _) (A.size _) (A.size _) (A.size _) (A.edge rfl)
  intro v w e
  have a : Disjoint (f v 0) (f w 0) := A.edge ⟨e,by decide⟩
  apply sumSep
  · refine sumSep (disjoint_product.mpr (Or.inr ?_))
      (sumSep (disjoint_product.mpr (Or.inr ?_)) ?_)
    · exact part_sep a (A.edge ⟨e,by decide⟩) (A.edge ⟨e,by decide⟩)
    · exact part_sep a (A.edge ⟨e,by decide⟩) (A.edge ⟨e,by decide⟩)
    · exact part_sep a (A.edge ⟨e,by decide⟩) (A.edge ⟨e,by decide⟩)
  · refine disjoint_product.mpr (Or.inr (disjoint_left.mpr ?_))
    intro x hx hy
    exact disjoint_left.mp a (mem_subtype.mp hx) (mem_subtype.mp hy)

def scale (m : ℕ) := m * coeff m + 1

theorem progress {m c k n : ℕ}
    (h : c * scale m + n * s ≤ m * s * scale m)
    (hc : k + s*s = c * (c * coeff m + s)) :
    k * scale m + (n+1) * (s * (c * coeff m + s)) ≤
      m * (s * (c * coeff m + s)) * scale m := by
  have h0 : 0 < scale m := Nat.succ_pos _
  have h1 : c ≤ m * s := le_of_mul_le_mul_right (by omega : c * scale m ≤ m*s*scale m) h0
  have h2 : c * coeff m + s ≤ s * scale m := by
    unfold scale
    nlinarith only [Nat.mul_le_mul_right (coeff m) h1]
  nlinarith only [Nat.mul_le_mul_right (c * coeff m + s) h, Nat.mul_le_mul_left s h2,
    congrArg (fun z => z * scale m) hc]

def Affordable (G : SimpleGraph V) (m n : ℕ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (s : ℕ), 0 < s ∧ Nonempty (Fold G K s) ∧
    Fintype.card K * scale m + n * s ≤ m * s * scale m

theorem force (m : ℕ) : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    OddFree G ∧ ¬ Affordable G m 0 := by
  by_contra bad
  have all (n : ℕ) : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      OddFree G → Affordable G m n := by
    induction n with
    | zero =>
      intro V fv G h
      exact Classical.byContradiction fun no => bad ⟨V,fv,G,h,no⟩
    | succ n ih =>
      intro V fv G h
      obtain ⟨K,fk,s,hs,⟨A⟩,cost⟩ := ih _ (up G) (noOdd h)
      have h1 : Fintype.card K ≤ m*s :=
        le_of_mul_le_mul_right (by omega : Fintype.card K * scale m ≤ m*s*scale m)
          (show 0 < scale m from Nat.succ_pos _)
      exact ⟨Out m s (A.set none),inferInstance,_,by positivity,⟨shrink h1 A⟩,
        progress cost (outSize m (A.size none))⟩
  obtain ⟨K,fk,s,hs,_,cost⟩ := all (m * scale m + 1) Unit ⊥
    (fun _ _ _ _ _ _ _ e => e.elim)
  nlinarith [Nat.zero_le (Fintype.card K * scale m)]

theorem hard (m : ℕ) : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    OddFree G ∧ ∀ (K : Type) [Fintype K] (s : ℕ), 0 < s →
      Fintype.card K ≤ m * s → Fold G K s → False := by
  obtain ⟨V,fv,G,h,no⟩ := force m
  refine ⟨V,fv,G,h,fun K fk s hs size A => no ⟨K,fk,s,hs,⟨A⟩,?_⟩⟩
  simpa using Nat.mul_le_mul_right (scale m) size

def EvenNear (G : SimpleGraph V) (x y : V) : Prop :=
  x = y ∨ ∃ z, G.Adj x z ∧ G.Adj z y

def OddNear (G : SimpleGraph V) (x y : V) : Prop :=
  G.Adj x y ∨ ∃ a b, G.Adj x a ∧ G.Adj a b ∧ G.Adj b y

def Ball (G : SimpleGraph V) (x : V) : Set V :=
  {y | EvenNear G x y ∨ OddNear G x y}

theorem localPaint (h : OddFree G) (x : V) : Paint G Bool (Ball G x) := by
  have five {a b c d e} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
      (de : G.Adj d e) (ea : G.Adj e a) : False := h ab ab.symm ab bc cd de ea
  have tri {a b c} (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) : False :=
    five ab ab.symm ab bc ca
  refine ⟨fun y => decide (EvenNear G x y), ?_⟩
  intro y z hy hz e eq
  have parity : EvenNear G x y ↔ EvenNear G x z := by simpa using eq
  by_cases he : EvenNear G x y
  · have hf := parity.mp he
    rcases he with rfl | ⟨a,ha,hb⟩ <;> rcases hf with rfl | ⟨b,hc,hd⟩
    · exact e.ne rfl
    · exact tri hc hd e.symm
    · exact tri ha hb e
    · exact five ha hb e hd.symm hc.symm
  have h1 := Or.resolve_left hy he
  have h2 := Or.resolve_left hz (mt parity.mpr he)
  rcases h1 with a | ⟨u,v,a,b,c⟩ <;> rcases h2 with d | ⟨w,r,d,f,g⟩
  · exact tri a e d.symm
  · exact five a e g.symm f.symm d.symm
  · exact five a b c e d.symm
  · exact h a b c e g.symm f.symm d.symm

structure Cloud (G : SimpleGraph V) (J : SimpleGraph W) (s : ℕ) where
  put : W → Fin s → V
  clique : ∀ x ⦃i j⦄, i ≠ j → G.Adj (put x i) (put x j)
  join : ∀ ⦃x y⦄, J.Adj x y → ∀ i j, G.Adj (put x i) (put y j)

theorem extract {J : SimpleGraph W} (c : Cloud G J s)
    (h : Paint G K Set.univ) : Nonempty (Fold J K s) := by
  obtain ⟨f,hf⟩ := h
  let p (x : W) (i : Fin s) := f (c.put x i)
  have hi (x) : Function.Injective (p x) := fun _ _ eq =>
    Classical.byContradiction fun ne => hf (Set.mem_univ _) (Set.mem_univ _) (c.clique x ne) eq
  refine ⟨fun x => univ.image (p x),fun x =>
    (card_image_of_injective univ (hi x)).trans (by simp),?_⟩
  intro x y he
  apply disjoint_left.mpr
  intro a hx hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,hj⟩ := mem_image.mp hy
  exact hf (Set.mem_univ _) (Set.mem_univ _) (c.join he i j) hj.symm

end Wide

/- Successive A cliques share a complete neighbour B of complementary
size. All A cliques must use the same colours, contrary to the end edges.
Removing the marked vertex from a B clique lets us interchange two colours
on the rest of the chain. -/

namespace Test

open Classical

abbrev X := Fin 13
abbrev Y (n : ℕ) := Fin (n + 13)
abbrev Pal (n : ℕ) := X ⊕ Y n

inductive Pt (n : ℕ) where
  | a (i : Fin 13) (x : X)
  | b (i : Fin 12) (y : Y n)
  deriving Fintype, DecidableEq

variable {n : ℕ}

def left (n) : Pt n := .b 2 0
def right (n) : Pt n := .b 9 0

def Rel : Pt n → Pt n → Prop
  | .a i x, .a j y =>
    (i = j ∧ x ≠ y) ∨ (i = 0 ∧ x = 0 ∧ j = 12) ∨ (j = 0 ∧ y = 0 ∧ i = 12)
  | .b i x, .b j y => i = j ∧ x ≠ y
  | .a i _, .b j _ => i = j.castSucc ∨ i = j.succ
  | .b j _, .a i _ => i = j.castSucc ∨ i = j.succ

theorem block (f : Pt n → Pal n) (valid : ∀ x y, Rel x y → f x ≠ f y) : False := by
  have cover (j : Fin 12) (c : Pal n) :
      (∃ x, f (.a j.succ x) = c) ∨ ∃ y, f (.b j y) = c := by
    let g : Pal n → Pal n := Sum.elim (fun x => f (.a j.succ x)) (fun y => f (.b j y))
    have inj : Function.Injective g := by
      rintro (x|y) (x'|y') eq
      · by_cases e : x = x'
        · rw [e]
        · exact (valid (.a j.succ x) (.a j.succ x') (Or.inl ⟨rfl,e⟩) eq).elim
      · exact (valid (.a j.succ x) (.b j y') (Or.inr rfl) eq).elim
      · exact (valid (.b j y) (.a j.succ x') (Or.inr rfl) eq).elim
      · by_cases e : y = y'
        · rw [e]
        · exact (valid (.b j y) (.b j y') ⟨rfl,e⟩ eq).elim
    obtain ⟨x|y,h⟩ := Finite.surjective_of_injective inj c
    · exact Or.inl ⟨x,h⟩
    · exact Or.inr ⟨y,h⟩
  have path (i : Fin 13) : ∃ x, f (.a i x) = f (.a 0 0) := by
    induction i using Fin.induction with
    | zero => exact ⟨0,rfl⟩
    | succ j ih =>
      obtain ⟨x,hx⟩ := ih
      rcases cover j (f (.a 0 0)) with ok | ⟨y,hy⟩
      · exact ok
      · exact (valid (.a j.castSucc x) (.b j y) (Or.inl rfl) (hx.trans hy.symm)).elim
  obtain ⟨x,hx⟩ := path 12
  exact valid (.a 0 0) (.a 12 x) (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) hx.symm

def mend (k : Fin 12) : Pt n → Pal n
  | .a i x => if k.val < i.val ∧ x = 0 then .inr 0 else .inl x
  | .b i y => if k.val < i.val ∧ y = 0 then .inl 0 else .inr y

theorem ok (k : Fin 12) {x y : Pt n}
    (hx : x ≠ .b k 0) (hy : y ≠ .b k 0) (e : Rel x y) : mend k x ≠ mend k y := by
  rcases x with ⟨i,x⟩ | ⟨i,x⟩ <;> rcases y with ⟨j,y⟩ | ⟨j,y⟩ <;>
    simp only [Rel, mend, ne_eq, Pt.b.injEq] at * <;>
    split_ifs <;> simp <;> simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at * <;> omega

abbrev ListC := Fin 12
def spare (n : ℕ) (a : Bool) (c : ListC) : Pal n :=
  if a then .inr ⟨c.val + 1,by omega⟩ else .inl ⟨c.val + 1,by omega⟩

def side : Pt n → Bool
  | .a _ _ => true
  | .b _ _ => false

theorem absent (k : Fin 12) (x : Pt n) (c : ListC) : mend k x ≠ spare n (side x) c := by
  cases x <;> simp only [mend,spare,side,if_true,Bool.false_eq_true,if_false] <;>
    split <;> simp

theorem spareInj (n) (b : Bool) : Function.Injective (spare n b) := by
  cases b <;> intro x y <;> simp [spare,Fin.ext_iff]

end Test

/- In every nonempty induced subgraph an edge cover by outgoing lists
of size at most three gives a vertex of degree at most six. -/

namespace Thin

open Classical Finset

variable {U : Type}

def Small (G : SimpleGraph U) : Prop :=
  ∃ out : U → Finset U, (∀ u, (out u).card ≤ 3) ∧
    ∀ ⦃x y⦄, G.Adj x y → y ∈ out x ∨ x ∈ out y

theorem low {G : SimpleGraph U} (s : Finset U) (hne : s.Nonempty) (thin : Small G) :
    ∃ u ∈ s, (s.filter (G.Adj u)).card ≤ 6 := by
  obtain ⟨out,bound,d⟩ := thin
  have h : (∑ x ∈ s, (s.filter (fun y => x ∈ out y)).card) ≤ ∑ _ ∈ s, 3 := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro y _
    rw [← card_filter]
    exact le_trans (card_le_card (show (s.filter (· ∈ out y)) ⊆ out y from
      fun x e => (mem_filter.mp e).2)) (bound y)
  have ha : ∃ x ∈ s, (s.filter (fun y => x ∈ out y)).card ≤ 3 := exists_le_of_sum_le hne h
  obtain ⟨x,hx,a⟩ := ha
  refine ⟨x,hx,?_⟩
  have sub : s.filter (G.Adj x) ⊆ out x ∪ s.filter (fun y => x ∈ out y) := by
    intro y hy
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    exact mem_union.mpr ((d e).imp_right fun h => mem_filter.mpr ⟨hy,h⟩)
  exact le_trans (card_le_card sub)
    (le_trans (card_union_le _ _) (Nat.add_le_add (bound x) a))

theorem fill {G : SimpleGraph U} (thin : Small G) (L : U → Finset K)
    (size : ∀ x, 6 < (L x).card) (s : Finset U) :
    ∃ c : U → K, (∀ x ∈ s, c x ∈ L x) ∧ Good G c (s : Set U) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨x,hx,lowx⟩ := low s hn thin
      obtain ⟨c,hc,v⟩ := ih _ (erase_ssubset hx)
      obtain ⟨k,hk,out⟩ := exists_mem_notMem_of_card_lt_card
        (lt_of_le_of_lt (card_image_le.trans lowx) (size x) :
          ((s.filter (G.Adj x)).image c).card < (L x).card)
      refine ⟨fun y => if y = x then k else c y,?_,?_⟩
      · intro y hy
        dsimp only
        split
        next h => exact h.symm ▸ hk
        next h => exact hc y (mem_erase.mpr ⟨h,hy⟩)
      intro y z hy hz e eq
      dsimp only at eq
      split_ifs at eq with a b b
      · exact e.ne (a.trans b.symm)
      · subst y
        exact out (mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,e⟩,eq.symm⟩)
      · subst z
        exact out (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,e.symm⟩,eq⟩)
      · exact v (mem_erase.mpr ⟨a,hy⟩) (mem_erase.mpr ⟨b,hz⟩) e eq
    · exact ⟨fun u => Classical.choose (card_pos.mp (lt_trans (by decide) (size u))),
        fun x h => (hn ⟨x,h⟩).elim,fun x _ h => (hn ⟨x,h⟩).elim⟩

end Thin

/- The first graph has cliques over a base graph, copies of the chain
test and auxiliary vertices. To colour a set we keep the first kind
over a single ball, miss one mark in each test and extend by lists. -/

namespace Arena

open Test Classical

abbrev Row (W Z U : Type) (s : ℕ) := (W × Fin s) ⊕ (Z × Pt (2*s)) ⊕ U

variable {Z U : Type} {s : ℕ}

def w (x : W) (i : Fin s) : Row W Z U s := .inl (x,i)
def z (b : Z) (x : Pt (2*s)) : Row W Z U s := .inr (.inl (b,x))
def u (y : U) : Row W Z U s := .inr (.inr y)

structure Shape (J : SimpleGraph W) (G : SimpleGraph (Row W Z U s)) where
  ww : ∀ x y i j, G.Adj (w x i) (w y j) ↔ (x = y ∧ i ≠ j) ∨ J.Adj x y
  zz : ∀ b c x y, G.Adj (z b x) (z c y) ↔ b = c ∧ Rel x y
  wz : ∀ x i b y, ¬ G.Adj (w x i) (z b y)
  thin : Thin.Small (G.comap u)
  pick : U → Bool
  extra : U → Option (Z × Pt (2*s))
  zu : ∀ b x v, G.Adj (z b x) (u v) → side x = pick v ∨ extra v = some (b,x)

variable {J : SimpleGraph W} {A : SimpleGraph (Row W Z U s)}

def Shape.cloud (sh : Shape J A) : Wide.Cloud A J s where
  put := w
  clique _ _ _ ne := (sh.ww _ _ _ _).mpr (Or.inl ⟨rfl,ne⟩)
  join _ _ e _ _ := (sh.ww _ _ _ _).mpr (Or.inr e)

def tint (b : Bool) (i : Fin s) : Pal (2*s) :=
  .inr ⟨if b then 13 + i.val else 13 + s + i.val, by split <;> omega⟩

theorem tintEq {b c : Bool} {i j : Fin s} (e : tint b i = tint c j) : b = c ∧ i = j := by
  cases b <;> cases c <;> simp [tint,Fin.ext_iff] at * <;> omega

theorem tintSep (b : Bool) (i : Fin s) (a : Bool) (c : ListC) :
    tint b i ≠ spare (2*s) a c := by
  cases b <;> cases a <;> simp [tint,spare,Fin.ext_iff] <;> omega

def Suitable (J : SimpleGraph W) (S : Set (Row W Z U s)) : Prop :=
  (∀ b, z b (left (2*s)) ∉ S ∨ z b (right (2*s)) ∉ S) ∧
  ∃ x, ∀ y i, w y i ∈ S → y ∈ Wide.Ball J x

theorem extend [Fintype U] (sh : Shape J A) (f : Z → Pt (2*s) → Pal (2*s))
    (bon : ∀ b x c, f b x ≠ spare (2*s) (side x) c) :
    ∃ g : U → Pal (2*s), Good (A.comap u) g Set.univ ∧
      (∀ b x v, A.Adj (z b x) (u v) → f b x ≠ g v) ∧ ∀ b i v, tint b i ≠ g v := by
  let bad (v : U) := (sh.extra v).toFinset.image (fun q => f q.1 q.2)
  let L (v : U) := Finset.univ.image (spare (2*s) (sh.pick v)) \ bad v
  have size (v : U) : 6 < (L v).card := by
    have bd : (bad v).card ≤ 1 := by
      refine Finset.card_image_le.trans ?_
      cases sh.extra v <;> simp
    unfold L
    rw [Finset.card_sdiff,Finset.card_image_of_injective _ (spareInj _ _),Finset.card_univ]
    have le := Finset.card_le_card (show bad v ∩
      Finset.univ.image (spare (2*s) (sh.pick v)) ⊆ bad v from Finset.inter_subset_left)
    have : Fintype.card ListC = 12 := by simp [ListC]
    omega
  obtain ⟨g,hg,ok⟩ := Thin.fill sh.thin L size Finset.univ
  have mem (v : U) := Finset.mem_sdiff.mp (hg v (Finset.mem_univ _))
  refine ⟨g,by simpa using ok,?_,?_⟩
  · intro b x v e
    rcases sh.zu b x v e with h | h
    · obtain ⟨c,_,eq⟩ := Finset.mem_image.mp (mem v).1
      rw [← eq,← h]
      exact bon b x c
    intro he
    exact (mem v).2 (Finset.mem_image.mpr ⟨(b,x),by simp [h],he⟩)
  · intro b i v
    obtain ⟨c,_,eq⟩ := Finset.mem_image.mp (mem v).1
    rw [← eq]
    exact tintSep b i _ c

theorem paint [Fintype U] (sh : Shape J A) (odd : Wide.OddFree J)
    (S : Set (Row W Z U s)) (okS : Suitable J S) : Paint A (Pal (2*s)) S := by
  obtain ⟨miss,root,inside⟩ := okS
  obtain ⟨h,hg⟩ := Wide.localPaint odd root
  have cuts (b : Z) : ∃ k : Fin 12, z b (.b k 0) ∉ S := by
    rcases miss b with hl | hr
    · exact ⟨2,hl⟩
    · exact ⟨9,hr⟩
  choose k hk using cuts
  let f (b : Z) (x : Pt (2*s)) := mend (k b) x
  obtain ⟨g,v,zu,wu⟩ := extend sh f (fun b x c => absent (k b) x c)
  let c : Row W Z U s → Pal (2*s)
    | .inl (x,i) => tint (h x) i
    | .inr (.inl (b,x)) => f b x
    | .inr (.inr y) => g y
  refine ⟨c,?_⟩
  rintro (⟨x,i⟩ | (⟨b,x⟩ | y)) (⟨x',i'⟩ | (⟨b',x'⟩ | y')) hx hy e
  · intro eq
    obtain ⟨he,hi⟩ := tintEq (show tint (h x) i = tint (h x') i' from eq)
    rcases (sh.ww x x' i i').mp e with h' | h'
    · exact h'.2 hi
    · exact hg (inside x i hx) (inside x' i' hy) h' he
  · exact (sh.wz x i b' x' e).elim
  · exact wu _ i _
  · exact (sh.wz x' i' b x e.symm).elim
  · obtain ⟨rfl,hr⟩ := (sh.zz b b' x x').mp e
    exact ok (k b) (fun he => hk b (he ▸ (show z b x ∈ S from hx)))
      (fun he => hk b (he ▸ (show z b x' ∈ S from hy))) hr
  · exact zu b x y' e
  · exact (wu _ i' _).symm
  · exact (zu b' x' y e.symm).symm
  · exact v (Set.mem_univ _) (Set.mem_univ _) e

def Walk3 (G : SimpleGraph V) (x y : V) : Prop :=
  ∃ a b, G.Adj x a ∧ G.Adj a b ∧ G.Adj b y

def Hits (G : SimpleGraph V) (p : V → R) (v : V) (i a : R) (y : V) : Prop :=
  ∃ x b c, p x = a ∧ (a = i → b ≠ v) ∧ G.Adj x b ∧ G.Adj b c ∧ G.Adj c y

structure Board (J : SimpleGraph W) (A : SimpleGraph (Row W Z U s)) (R : Type) where
  shape : Shape J A
  connected : A.Connected
  edge : ∃ x y, A.Adj x y
  L : SimpleGraph U
  hard : ¬ Paint L R Set.univ
  cover : ∀ ⦃x y⦄, L.Adj x y → ∃ b, ∀ t, Walk3 A (u x) (z b t) ∨ Walk3 A (u y) (z b t)
  arrange : ∀ v, ∃ p : Row W Z U s → R, ∃ i : R, ∀ a,
    (∀ b, Hits A p v i a (z b (left (2*s))) → ¬ Hits A p v i a (z b (right (2*s)))) ∧
    ∃ x, ∀ y j, Hits A p v i a (w y j) → y ∈ Wide.Ball J x

theorem impossible (d : Board J A R) : ¬ OK A R (Pal (2*s)) (fun _ => ∅) := by
  rintro ⟨p,hp⟩
  apply d.hard
  refine ⟨fun x => p (u x),?_⟩
  intro x y _ _ e he
  obtain ⟨b,hb⟩ := d.cover e
  obtain ⟨f,hf⟩ := hp (p (u y))
  have reach (t) : z b t ∈ Near A (Near A (Near A {x | p x = p (u y)} \ ∅)) := by
    rcases hb t with ⟨a,c,h1,h2,h3⟩ | ⟨a,c,h1,h2,h3⟩
    · exact ⟨c,⟨a,⟨⟨u x,he,h1⟩,by simp⟩,h2⟩,h3⟩
    · exact ⟨c,⟨a,⟨⟨u y,rfl,h1⟩,by simp⟩,h2⟩,h3⟩
  exact block (fun t => f (z b t))
    (fun i j h => hf (reach i) (reach j) ((d.shape.zz _ _ _ _).mpr ⟨rfl,h⟩))

theorem spec [Fintype U] (odd : Wide.OddFree J) (d : Board J A R) :
    Spec A R (Pal (2*s)) := by
  refine ⟨d.edge,d.connected,impossible d,?_⟩
  intro v r
  obtain ⟨p,i,good⟩ := d.arrange v
  let σ := Equiv.swap i r
  have hs : σ i = r := Equiv.swap_apply_left i r
  refine ⟨fun x => σ (p x), fun a => paint d.shape odd _ ?_⟩
  let S := Near A (Near A (Near A {x | σ (p x) = a} \ {y | a = r ∧ y = v}))
  have step (x) (hx : x ∈ S) : Hits A p v i (σ.symm a) x := by
    obtain ⟨c,⟨b,⟨⟨y,hy,hb⟩,hne⟩,hc⟩,hx⟩ := hx
    refine ⟨y,b,c,σ.eq_symm_apply.mpr hy,fun he hv => hne ⟨?_,hv⟩,hb,hc,hx⟩
    exact (σ.symm_apply_eq.mp he).trans hs
  obtain ⟨miss,x,hx⟩ := good (σ.symm a)
  exact ⟨fun b => or_iff_not_imp_left.mpr fun h hr =>
    miss b (step _ (not_not.mp h)) (step _ hr),
    x,fun y j h => hx y j (step _ h)⟩

end Arena

/- An auxiliary constraint graph for the parts of the partition.
Pins normalize the names. A root chooses a family, and two paths force
a cell of each kind to use its common name. Conversely a specified
pair of cells can be the unique collision among these extra constraints. -/

namespace Circuit

open Classical

variable {F Q : Type} {n : ℕ}

inductive Name (F Q : Type) where
  | reserve (q : Q)
  | off (h : F) (b : Bool)
  | both (h : F)
  | sel (h : F)
  | lo
  | hi
  deriving Fintype

inductive Term (F Q : Type) (n : ℕ) where
  | pin (c : Name F Q)
  | root
  | cell (h : F) (b : Bool) (i : Fin n)
  | gate (h : F) (b : Bool) (j : Fin (n+1))
  | aux (h : F) (b : Bool) (i : Fin n)
  deriving Fintype

open Term Name

def Adm : Term F Q n → Name F Q → Prop
  | .pin c, k => k = c
  | .root, k => ∃ h, k = sel h
  | .cell h b _, k => k = off h b ∨ k = both h
  | .gate h b j, k =>
    (j.val = 0 ∧ k = sel h) ∨ (j.val < n ∧ k = lo) ∨ (0 < j.val ∧ (k = hi ∨ k = off h b))
  | .aux _ _ _, k => k = lo ∨ k = hi

inductive Wire : Term F Q n → Term F Q n → Prop where
  | ban {t k} : ¬ Adm t k → Wire t (pin k)
  | init h b : Wire root (gate h b 0)
  | before h b (i : Fin n) : Wire (gate h b i.castSucc) (aux h b i)
  | after h b (i : Fin n) : Wire (gate h b i.succ) (aux h b i)
  | member h b (i : Fin n) : Wire (cell h b i) (gate h b i.succ)

theorem normal [Fintype F] [Fintype Q] (f : Term F Q n → Name F Q)
    (proper : ∀ ⦃t u⦄, Wire t u → f t ≠ f u) :
    ∃ g : Term F Q n → Name F Q,
      (∀ t, Adm t (g t)) ∧ ∀ t u, g t = g u ↔ f t = f u := by
  let p (k) := f (.pin k)
  have inj : Function.Injective p := by
    intro k l he
    exact Classical.byContradiction fun hn =>
      proper (Wire.ban (t := pin k) (k := l) (fun e => hn (Eq.symm e))) he
  let σ := Equiv.ofBijective p ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨fun t => σ.symm (f t), fun t => ?_,fun _ _ => σ.symm.injective.eq_iff⟩
  by_contra bad
  exact proper (.ban bad) (σ.apply_symm_apply _).symm

theorem forced (g : Term F Q n → Name F Q) (mem : ∀ t, Adm t (g t))
    (ok : ∀ ⦃t u⦄, Wire t u → g t ≠ g u) {h : F} (hh : g root = sel h) (b : Bool) :
    ∃ i, g (cell h b i) = both h := by
  by_contra! hn
  have ind (j : Fin (n+1)) : j.val < n ∧ g (gate h b j) = lo := by
    induction j using Fin.induction with
    | zero =>
      have m := mem (gate h b 0)
      rcases m with ⟨_,he⟩ | he | ⟨lt,_⟩
      · exact (ok (.init h b) (hh.trans he.symm)).elim
      · exact he
      · exact (Nat.lt_irrefl 0 lt).elim
    | succ i ih =>
      have haux : g (aux h b i) = hi :=
        (mem (aux h b i)).resolve_left fun he => ok (.before h b i) (ih.2.trans he.symm)
      have hc : g (cell h b i) = off h b := (mem (cell h b i)).resolve_right (hn i)
      rcases mem (gate h b i.succ) with ⟨e,_⟩ | he | ⟨_,e|e⟩
      · simp at e
      · exact he
      · exact (ok (.after h b i) (e.trans haux.symm)).elim
      · exact (ok (.member h b i) (hc.trans e.symm)).elim
  exact Nat.lt_irrefl n (ind (Fin.last n)).1

theorem collision [Fintype F] [Fintype Q] (f : Term F Q n → Name F Q)
    (ok : ∀ ⦃t u⦄, Wire t u → f t ≠ f u) :
    ∃ h i j, f (cell h false i) = f (cell h true j) := by
  obtain ⟨g,m,e⟩ := normal f ok
  have p : ∀ ⦃t u⦄, Wire t u → g t ≠ g u := fun t u w he => ok w ((e t u).mp he)
  obtain ⟨h,hh⟩ := m root
  obtain ⟨i,hi⟩ := forced g m p hh false
  obtain ⟨j,hj⟩ := forced g m p hh true
  exact ⟨h,i,j,(e _ _).mp (hi.trans hj.symm)⟩

structure Slot (F : Type) (n : ℕ) where
  fam : F
  loc : Bool → Fin n
  deriving Fintype

theorem Slot.ext {F : Type} {n : ℕ} {x y : Slot F n} (hf : x.fam = y.fam) (hl : x.loc = y.loc) : x = y := by
  cases x; cases y; cases hf; cases hl; rfl

variable (s : Slot F n)

def atGate (h : F) (b : Bool) (j : Fin (n+1)) : Name F Q :=
  if h = s.fam then
    if j.val ≤ (s.loc b).val then lo
    else if j.val = (s.loc b).val + 1 then off h b else hi
  else if j.val = 0 then sel h else hi

def label : Term F Q n → Name F Q
  | .pin c => c
  | .root => sel s.fam
  | .cell h b i => if h = s.fam ∧ i = s.loc b then both h else off h b
  | .gate h b j => atGate s h b j
  | .aux h b i => if h = s.fam ∧ i.val ≤ (s.loc b).val then hi else lo

theorem allowed (t : Term F Q n) : Adm t (label s t) := by
  cases t with
  | pin _ => exact rfl
  | root => exact ⟨_,rfl⟩
  | cell h b i => simp only [Adm,label]; split <;> simp
  | aux h b i => simp only [Adm,label]; split <;> simp
  | gate h b j =>
    have zero : (0 : Fin (n+1)).val = 0 := rfl
    simp only [Adm,label,atGate]
    split_ifs <;> simp <;> omega

theorem regular {t v : Term F Q n} (e : Wire t v) : label s t ≠ label s v := by
  cases e with
  | @ban t k h => exact fun eq => h (by rw [← show label s t = k from eq]; exact allowed s t)
  | init h b => simp [label, atGate]; split <;> simp_all [eq_comm]
  | before h b i =>
    simp only [label,atGate,Fin.val_castSucc]
    split_ifs <;> simp_all
  | after h b i =>
    simp only [label,atGate,Fin.val_succ]
    split_ifs <;> simp_all <;> omega
  | member h b i =>
    simp only [label,atGate,Fin.val_succ]
    split_ifs <;> simp_all
    omega

theorem isolated {h : F} {i j : Fin n}
    (e : label s (cell h false i : Term F Q n) = label s (cell h true j)) :
    h = s.fam ∧ i = s.loc false ∧ j = s.loc true ∧
      label s (cell h false i : Term F Q n) = both s.fam := by
  simp only [label] at *
  split_ifs at * <;> simp_all

def Pair (x y : Term F Q n) : Prop :=
  Wire x y ∨ ∃ h i j, x = cell h false i ∧ y = cell h true j

theorem pair_ne {x y : Term F Q n} (h : Pair x y) : x ≠ y := by
  rintro rfl
  rcases h with e | ⟨g,i,j,rfl,he⟩
  · cases e with
    | ban h => exact h rfl
  · cases he

def graph {U : Type} (ι : Term F Q n ↪ U) : SimpleGraph U where
  Adj a b := ∃ x y, Pair x y ∧ ((a = ι x ∧ b = ι y) ∨ (a = ι y ∧ b = ι x))
  symm := by
    constructor
    rintro a b ⟨x,y,h,q⟩
    exact ⟨x,y,h,by tauto⟩
  loopless := by
    constructor
    rintro a ⟨x,y,h,⟨rfl,e⟩|⟨rfl,e⟩⟩
    · exact pair_ne h (ι.injective e)
    · exact pair_ne h (ι.injective e.symm)

theorem fails {U : Type} [Fintype F] [Fintype Q] (ι : Term F Q n ↪ U) :
    ¬ Paint (graph ι) (Name F Q) Set.univ := by
  rintro ⟨f,hf⟩
  have ok : ∀ ⦃x y⦄, Pair x y → f (ι x) ≠ f (ι y) :=
    fun x y h => hf (Set.mem_univ _) (Set.mem_univ _) ⟨x,y,h,Or.inl ⟨rfl,rfl⟩⟩
  obtain ⟨h,i,j,e⟩ := collision (fun t => f (ι t)) (fun _ _ e => ok (Or.inl e))
  exact ok (Or.inr ⟨h,i,j,rfl,rfl⟩) e

end Circuit

namespace Arena

open Circuit Circuit.Name Circuit.Term Test

variable {F Q Z U : Type} {s n : ℕ} {J : SimpleGraph W} {A : SimpleGraph (Row W Z U s)}

/- The slot of v specifies the collision to allow. Any two walks from
equal parts to opposite marks would either violate a wire or have to
use v at exactly the step excluded by the repair. -/

structure Wiring (J : SimpleGraph W) (A : SimpleGraph (Row W Z U s)) (F Q : Type) (n : ℕ) where
  shape : Shape J A
  connected : A.Connected
  edge : ∃ x y, A.Adj x y
  term : Term F Q n ↪ U
  tag : Row W Z U s → Term F Q n
  place : Row W Z U s ≃ Slot F n
  cover : ∀ ⦃x y⦄, Pair x y → ∃ b, ∀ t,
    Walk3 A (u (term x)) (z b t) ∨ Walk3 A (u (term y)) (z b t)
  center : Name F Q → W
  near : ∀ ⦃x y i a⦄, Walk3 A x (w y i) → Adm (tag x) a → y ∈ Wide.Ball J (center a)
  separate : ∀ ⦃b x y l r a⦄, A.Adj x l → A.Adj l r → A.Adj r (z b (left (2*s))) →
    Walk3 A y (z b (right (2*s))) → Adm (tag x) a → Adm (tag y) a →
    Wire (tag x) (tag y) ∨ Wire (tag y) (tag x) ∨
    (tag x = cell (place l).fam false ((place l).loc false) ∧
     tag y = cell (place l).fam true ((place l).loc true))

theorem Wiring.off (d : Wiring J A F Q n)
    (v : Row W Z U s) (a : Name F Q) (b : Z)
    (hl : Hits A (fun x => label (d.place v) (d.tag x)) v (both (d.place v).fam) a
      (z b (left (2*s))))
    (hr : Hits A (fun x => label (d.place v) (d.tag x)) v (both (d.place v).fam) a
      (z b (right (2*s)))) : False := by
  obtain ⟨x,l,r,hx,cut,xl,lr,rl⟩ := hl
  obtain ⟨y,l',r',hy,_,yl,lr',rr⟩ := hr
  have eq := hx.trans hy.symm
  rcases d.separate xl lr rl ⟨l',r',yl,lr',rr⟩
    (show Adm (d.tag x) a from hx ▸ allowed (d.place v) (d.tag x))
    (show Adm (d.tag y) a from hy ▸ allowed (d.place v) (d.tag y)) with
      reg | reg | ⟨h1,h2⟩
  · exact regular _ reg eq
  · exact regular _ reg eq.symm
  dsimp only at hx eq
  rw [h1,h2] at eq
  obtain ⟨h,i,j,c⟩ := isolated _ eq
  rw [h1] at hx
  apply cut (hx.symm.trans c)
  apply d.place.injective
  have loc : (d.place l).loc = (d.place v).loc := funext fun b => by cases b; exact i; exact j
  exact Slot.ext h loc

def Wiring.assemble [Fintype F] [Fintype Q] (d : Wiring J A F Q n) :
    Board J A (Name F Q) where
  shape := d.shape
  connected := d.connected
  edge := d.edge
  L := graph d.term
  hard := fails d.term
  cover := by
    rintro _ _ ⟨t,v,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact d.cover h
    · obtain ⟨b,hb⟩ := d.cover h
      exact ⟨b,fun x => (hb x).symm⟩
  arrange := by
    intro v
    refine ⟨fun x => label (d.place v) (d.tag x),both (d.place v).fam,fun a =>
      ⟨d.off v a,d.center a,?_⟩⟩
    rintro y i ⟨x,b,c,hx,_,e,e',e''⟩
    exact d.near ⟨b,c,e,e',e''⟩ (hx ▸ allowed (d.place v) (d.tag x))

end Arena

/- A regular job represents a wire. A special job shares its marked
endpoint across an entire line of slots. This makes the cost linear
in the side length while there are quadratically many slots. Complete
the allocation by filling every unused slot with a vertex. -/

namespace ArrayNet

open Classical Circuit Circuit.Name Circuit.Term Arena Test

variable {F Q D : Type} {s n : ℕ}

abbrev Tm (F Q : Type) (n : ℕ) := Term F Q n
abbrev Ban (F Q : Type) (n : ℕ) :=
  {q : Tm F Q n × Name F Q // ¬ Adm q.1 q.2}

abbrev Reg (F Q : Type) (n : ℕ) :=
  Ban F Q n ⊕ (F × Bool) ⊕ ((F × Bool) × Fin 3 × Fin n)

abbrev Job (F Q : Type) (n : ℕ) := Reg F Q n ⊕ F × Fin n

def ends : Reg F Q n → Tm F Q n × Tm F Q n
  | .inl p => (p.val.1,pin p.val.2)
  | .inr (.inl (h,b)) => (root, gate h b 0)
  | .inr (.inr ((h,b),k,i)) =>
    if k = 0 then (gate h b i.castSucc, aux h b i) else
    if k = 1 then (gate h b i.succ, aux h b i) else
    (cell h b i, gate h b i.succ)

theorem wired (r : Reg F Q n) : Wire (ends r).1 (ends r).2 := by
  rcases r with p | (⟨h,b⟩ | ⟨⟨h,b⟩,k,i⟩)
  · exact .ban p.property
  · exact .init h b
  · simp only [ends]
    split_ifs
    · exact .before h b i
    · exact .after h b i
    · exact .member h b i

theorem findReg {x y : Tm F Q n} (e : Wire x y) : ∃ r : Reg F Q n, ends r = (x,y) := by
  cases e with
  | ban hk => exact ⟨.inl ⟨(_,_),hk⟩,rfl⟩
  | init h b => exact ⟨.inr (.inl (h,b)),rfl⟩
  | before h b i => exact ⟨.inr (.inr ((h,b),0,i)),rfl⟩
  | after h b i => exact ⟨.inr (.inr ((h,b),1,i)),rfl⟩
  | member h b i => exact ⟨.inr (.inr ((h,b),2,i)),rfl⟩

abbrev Aux (F Q : Type) (s n : ℕ) :=
  Tm F Q n ⊕ (F × Fin n) ⊕ Bool × Job F Q n × Pt (2*s)

abbrev Base (W F Q : Type) (s n : ℕ) := Row W (Job F Q n) (Aux F Q s n) s

def enc : Tm F Q n → Tm F Q 1 × Fin (n+1)
  | .pin c => (pin c,0)
  | .root => (root,0)
  | .cell h b i => (cell h b 0,i.castSucc)
  | .gate h b j => (gate h b 0,j)
  | .aux h b i => (aux h b 0,i.castSucc)

theorem encInj : Function.Injective (enc (F := F) (Q := Q) (n := n)) := by
  intro x y
  cases x <;> cases y <;> simp [enc] <;> tauto

def LinearSize (X : ℕ → Type) [∀ n, Fintype (X n)] : Prop :=
  ∃ m : ℕ, ∀ n, Fintype.card (X n) ≤ m * (n+1)

section
variable {X Y : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Fintype (Y n)]

theorem plus (x : LinearSize X) (y : LinearSize Y) : LinearSize (fun n => X n ⊕ Y n) := by
  obtain ⟨a,ha⟩ := x
  obtain ⟨b,hb⟩ := y
  exact ⟨a+b,fun n => by rw [Fintype.card_sum,add_mul]; exact Nat.add_le_add (ha n) (hb n)⟩

theorem times (D : Type) [Fintype D] (x : LinearSize X) : LinearSize (fun n => D × X n) := by
  obtain ⟨a,ha⟩ := x
  exact ⟨Fintype.card D*a,fun n => by
    rw [Fintype.card_prod,mul_assoc]; exact Nat.mul_le_mul_left _ (ha n)⟩

theorem timesR (x : LinearSize X) (D : Type) [Fintype D] : LinearSize (fun n => X n × D) := by
  obtain ⟨a,ha⟩ := x
  exact ⟨Fintype.card D*a,fun n => by
    rw [Fintype.card_prod,mul_assoc,mul_comm (Fintype.card (X n))]
    exact Nat.mul_le_mul_left _ (ha n)⟩

theorem constSize (D : Type) [Fintype D] : LinearSize (fun _ => D) :=
  ⟨Fintype.card D, fun _ => by rw [Nat.mul_add,mul_one]; exact Nat.le_add_left _ _⟩

theorem finSize : LinearSize (fun n => Fin n) :=
  ⟨1,fun _ => by simp⟩

end

theorem baseSize (W F Q : Type) [Fintype W] [Fintype F] [Fintype Q] (s : ℕ) :
    LinearSize (Base W F Q s) := by
  have t : LinearSize (Tm F Q) := by
    refine ⟨Fintype.card (Tm F Q 1),fun n => ?_⟩
    simpa using Fintype.card_le_of_injective _ (encInj (F := F) (Q := Q) (n := n))
  have ban : LinearSize (Ban F Q) := by
    obtain ⟨m,hm⟩ := timesR t (Name F Q)
    exact ⟨m,fun n => le_trans (Fintype.card_subtype_le _) (hm n)⟩
  have r : LinearSize (Reg F Q) :=
    plus ban (plus (constSize (F × Bool)) (times (F × Bool) (times (Fin 3) finSize)))
  have j : LinearSize (Job F Q) := plus r (times F finSize)
  have p := timesR j (Pt (2*s))
  exact plus (constSize (W × Fin s)) (plus p (plus t (plus (times F finSize) (times Bool p))))

theorem square {X : ℕ → Type} [∀ n, Fintype (X n)] (bound : LinearSize X) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (X n ↪ (Bool → Fin n)) := by
  obtain ⟨m,hm⟩ := bound
  let n := 2*m+1
  refine ⟨n,by omega,Function.Embedding.nonempty_of_card_le ((hm n).trans ?_)⟩
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  unfold n
  nlinarith

def total {X Y : Type} (f : X → Y) (hf : Function.Injective f) :
    X ⊕ {y : Y // y ∉ Set.range f} ≃ Y :=
  (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun y => y ∈ Set.range f))

abbrev Ground (W F Q D : Type) (s n : ℕ) := Row W (Job F Q n) (Aux F Q s n ⊕ D) s

def pack : Base W F Q s n ⊕ D ≃ Ground W F Q D s n :=
  (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumAssoc _ _ _))

def add : Base W F Q s n → Ground W F Q D s n := fun x => pack (.inl x)

theorem allocate [Fintype F] (host : Base W F Q s n → F)
    (e : Base W F Q s n ↪ (Bool → Fin n)) :
    ∃ (D : Type) (_ : Fintype D) (a : Ground W F Q D s n ≃ Slot F n),
      ∀ x, (a (add x)).fam = host x := by
  let f : Base W F Q s n → Slot F n := fun x => ⟨host x,e x⟩
  have inj : Function.Injective f := fun _ _ h => e.injective (congrArg Slot.loc h)
  let D := {y : Slot F n // y ∉ Set.range f}
  refine ⟨D,inferInstance,pack.symm.trans (total f inj),fun x => ?_⟩
  rw [add,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

abbrev UnitV (F Q D : Type) (s n : ℕ) := Aux F Q s n ⊕ D

def firstHalf : Pt s → Prop
  | .a i _ => i.val ≤ 6
  | .b i _ => i.val ≤ 6

def origin (b : Job F Q n) (t : Pt (2*s)) : Tm F Q n :=
  match b with
  | .inl r => if firstHalf t then (ends r).1 else (ends r).2
  | .inr (h,i) => cell h true i

def live (b : Job F Q n) (t : Pt (2*s)) : Prop :=
  match b with
  | .inl _ => True
  | .inr _ => t ≠ left (2*s)

def tm (t : Tm F Q n) : UnitV F Q D s n := .inl (.inl t)
def hub (h : F) (i : Fin n) : UnitV F Q D s n := .inl (.inr (.inl (h,i)))
def arm (b : Bool) (r : Job F Q n) (t : Pt (2*s)) : UnitV F Q D s n :=
  .inl (.inr (.inr (b,r,t)))

def locA (p : Slot F n) : UnitV F Q D s n := tm (cell p.fam false (p.loc false))
def locB (p : Slot F n) : UnitV F Q D s n := hub p.fam (p.loc true)

abbrev Place (W F Q D : Type) (s n : ℕ) := Ground W F Q D s n ≃ Slot F n

def Proper (a : Place W F Q D s n) : Prop :=
  ∀ v, v ≠ u (locA (a v)) ∧ v ≠ u (locB (a v))

inductive Arc (J : SimpleGraph W) (a : Place W F Q D s n) :
    Ground W F Q D s n → Ground W F Q D s n → Prop where
  | ww {x y i j} : (x = y ∧ i ≠ j) ∨ J.Adj x y → Arc J a (w x i) (w y j)
  | zz (b) {x y} : Test.Rel x y → Arc J a (z b x) (z b y)
  | tap (b t) : live b t → Arc J a (u (arm false b t)) (u (tm (origin b t)))
  | span (b t) : live b t → Arc J a (u (arm true b t)) (u (arm false b t))
  | endZ (b t) : live b t → Arc J a (z b t) (u (arm true b t))
  | special (h i) : Arc J a (z (.inr (h,i)) (left (2*s))) (u (hub h i))
  | portA v : Arc J a v (u (locA (a v)))
  | portB v : Arc J a v (u (locB (a v)))

variable {J : SimpleGraph W} {a : Place W F Q D s n}

theorem relFlip {x y : Pt (2*s)} (e : Test.Rel x y) : Test.Rel y x := by
  cases x <;> cases y <;> simp only [Test.Rel] at * <;> grind

theorem relNe {x : Pt (2*s)} : ¬ Test.Rel x x := by
  cases x <;> simp [Test.Rel]
  omega

theorem irrefl (h : Proper a) {x y} (l : Arc J a x y) : x ≠ y := by
  cases l with
  | ww e =>
    simp only [w,ne_eq,Sum.inl.injEq,Prod.mk.injEq]
    rcases e with ⟨_,n⟩ | e
    · exact fun he => n he.2
    · exact fun he => e.ne he.1
  | zz b e =>
    intro he
    simp only [z,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq] at he
    exact relNe (he.2 ▸ e)
  | portA => exact (h _).1
  | portB => exact (h _).2
  | _ => simp [u,arm,tm,z,hub]

def net (J : SimpleGraph W) (a : Place W F Q D s n) (h : Proper a) :
    SimpleGraph (Ground W F Q D s n) where
  Adj x y := Arc J a x y ∨ Arc J a y x
  symm := ⟨fun _ _ e => e.symm⟩
  loopless := ⟨fun _ e => (irrefl h (e.elim id id)) rfl⟩

theorem wwAdj (h : Proper a) (x y i j) :
    (net J a h).Adj (w x i) (w y j) ↔ (x = y ∧ i ≠ j) ∨ J.Adj x y := by
  refine ⟨?_,fun e => Or.inl (.ww e)⟩
  rintro (e|e) <;> cases e with
  | ww e =>
    first | exact e | exact e.imp (fun ⟨hy,n⟩ => ⟨hy.symm,n.symm⟩) (fun l => l.symm)

theorem zzAdj (h : Proper a) (b c x y) :
    (net J a h).Adj (z b x) (z c y) ↔ b = c ∧ Test.Rel x y := by
  refine ⟨?_,?_⟩
  · rintro (e|e) <;> cases e with
    | zz _ e => first | exact ⟨rfl,e⟩ | exact ⟨rfl,relFlip e⟩
  · rintro ⟨rfl,e⟩
    exact Or.inl (.zz b e)

def choices (v : UnitV F Q D s n) : Option (Job F Q n × Pt (2*s)) :=
  match v with
  | .inl (.inr (.inl (h,i))) => some (.inr (h,i),left (2*s))
  | .inl (.inr (.inr (true,b,t))) => some (b,t)
  | _ => none

def parent (v : UnitV F Q D s n) : UnitV F Q D s n :=
  match v with
  | .inl (.inr (.inr (false,b,t))) => tm (origin b t)
  | .inl (.inr (.inr (true,b,t))) => arm false b t
  | _ => v

def out (a : Place W F Q D s n) (v : UnitV F Q D s n) : Finset (UnitV F Q D s n) :=
  {locA (a (u v)),locB (a (u v)),parent v}

theorem narrow (h : Proper a) :
    Thin.Small ((net J a h).comap (u : UnitV F Q D s n → Ground W F Q D s n)) := by
  have f {v y : UnitV F Q D s n} (e : Arc J a (u v) (u y)) : y ∈ out a v := by
    cases e <;> simp [out,parent,arm]
  refine ⟨out a,fun v => ?_,fun _ _ e => Or.imp f f e⟩
  unfold out
  exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
    (le_trans (Finset.card_insert_le _ _) (by simp)) _)

def shape (J : SimpleGraph W) (a : Place W F Q D s n) (h : Proper a)
    (pick : UnitV F Q D s n → Bool)
    (chk : ∀ b t, side t = pick (locA (a (z b t))) ∧ side t = pick (locB (a (z b t)))) :
    Shape J (net J a h) where
  ww := wwAdj h
  zz := zzAdj h
  wz := by
    rintro x i b t (e|e) <;> cases e
  thin := narrow h
  pick := pick
  extra := choices
  zu := by
    rintro b t v (e|e)
    · cases e with
      | endZ => exact Or.inr rfl
      | special => exact Or.inr rfl
      | portA => exact Or.inl (chk _ _).1
      | portB => exact Or.inl (chk _ _).2
    · cases e

variable (J) (h : Proper a)

theorem reachZ (b : Job F Q n) (t : Pt (2*s)) (l : live b t) :
    Walk3 (net J a h) (u (tm (origin b t))) (z b t) :=
  ⟨u (arm false b t), u (arm true b t),Or.inr (.tap b t l),
    Or.inr (.span b t l),Or.inr (.endZ b t l)⟩

theorem reachSpecial (g : F) (i j : Fin n) :
    Walk3 (net J a h) (u (tm (cell g false i))) (z (.inr (g,j)) (left (2*s))) := by
  let p : Slot F n := ⟨g,fun b => if b then j else i⟩
  let v := a.symm p
  have eq : a v = p := a.apply_symm_apply _
  refine ⟨v,u (hub g j),?_,?_,Or.inr (.special g j)⟩
  · have l := Arc.portA (J := J) (a := a) v
    rw [eq] at l
    exact Or.inr l
  · have l := Arc.portB (J := J) (a := a) v
    rw [eq] at l
    exact Or.inl l

theorem allPairs {x y : Tm F Q n} (e : Pair x y) :
    ∃ b, ∀ t, Walk3 (net J a h) (u (tm x)) (z b t) ∨ Walk3 (net J a h) (u (tm y)) (z b t) := by
  rcases e with e | ⟨g,i,j,rfl,rfl⟩
  · obtain ⟨r,hr⟩ := findReg e
    refine ⟨.inl r,fun t => ?_⟩
    have p := reachZ J h (.inl r) t trivial
    simp only [origin,hr] at p
    split at p
    · exact Or.inl p
    · exact Or.inr p
  · refine ⟨.inr (g,j),fun t => ?_⟩
    by_cases ht : t = left (2*s)
    · rw [ht]; exact Or.inl (reachSpecial J h g i j)
    exact Or.inr (reachZ J h (.inr (g,j)) t ht)

theorem stepReach {X : Type} {B : SimpleGraph X} {x y} (l : Walk3 B x y) :
    B.Reachable x y := by
  obtain ⟨v,w,e,f,g⟩ := l
  exact e.reachable.trans (f.reachable.trans g.reachable)

theorem wiredReach {x y : Tm F Q n} (l : Wire x y) :
    (net J a h).Reachable (u (tm x)) (u (tm y)) := by
  obtain ⟨r,hr⟩ := findReg l
  let t : Pt (2*s) := .b 6 0
  let t' : Pt (2*s) := .a 7 0
  have p := stepReach (reachZ J h (.inl r) t trivial)
  have q := stepReach (reachZ J h (.inl r) t' trivial)
  have l1 : origin (.inl r) t = x := by
    simp [origin,t,firstHalf,hr]
  have l2 : origin (.inl r) t' = y := by
    simp [origin,t',firstHalf,hr]
  rw [l1] at p
  rw [l2] at q
  have cross : (net J a h).Adj (z (.inl r) t) (z (.inl r) t') :=
    Or.inl (.zz _ (Or.inr rfl))
  exact p.trans (cross.reachable.trans q.symm)

theorem termReach (t : Tm F Q n) :
    (net J a h).Reachable (u (tm t)) (u (tm (pin lo))) := by
  have pick : ∃ c, ¬ Adm t c := by
    cases t with
    | pin c =>
      by_cases hc : lo = c
      · exact ⟨hi,by simp [Adm,← hc]⟩
      exact ⟨lo,hc⟩
    | root => exact ⟨lo,by simp [Adm]⟩
    | cell => exact ⟨lo,by simp [Adm]⟩
    | aux g => exact ⟨sel g,by simp [Adm]⟩
    | gate h b j => exact ⟨both h,by simp [Adm]⟩
  obtain ⟨c,hc⟩ := pick
  by_cases hl : lo = c
  · subst c; exact wiredReach J h (.ban hc)
  exact (wiredReach J h (.ban hc)).trans (wiredReach J h (.ban hl))

theorem connected : (net J a h).Connected := by
  have r (v : Ground W F Q D s n) :
      (net J a h).Reachable v (u (tm (pin lo))) :=
    (show (net J a h).Adj v (u (locA (a v))) from Or.inl (.portA v)).reachable.trans
      (termReach J h _)
  have ne : Nonempty (Ground W F Q D s n) := ⟨u (tm (pin lo))⟩
  exact ⟨fun x y => (r x).trans (r y).symm⟩

def insertTm : Tm F Q n ↪ UnitV F Q D s n :=
  ⟨tm,fun _ _ e => Sum.inl.inj (Sum.inl.inj e)⟩

structure Routing (J : SimpleGraph W) (F Q : Type) (s n : ℕ) where
  host : Base W F Q s n → F
  safeA : ∀ g i, host (u (.inl (cell g false i))) ≠ g
  safeB : ∀ g i, host (u (.inr (.inl (g,i)))) ≠ g
  kind : F → Bool
  fits : ∀ b t, side t = kind (host (z b t))
  center : Name F Q → W
  tag : ∀ {D : Type}, Place W F Q D s n → Ground W F Q D s n → Tm F Q n

def faces (kind : F → Bool) : UnitV F Q D s n → Bool
  | .inl (.inl (.cell g false _)) => kind g
  | .inl (.inr (.inl (g,_))) => kind g
  | _ => false

variable {J} {d : Routing J F Q s n}

def Routed (d : Routing J F Q s n) (a : Place W F Q D s n) : Prop :=
  ∀ x, (a (add x)).fam = d.host x

theorem Routed.proper (routing : Routed d a) : Proper a := by
  intro v
  constructor
  · intro hv
    have e := routing (u (.inl (cell (a v).fam false ((a v).loc false))))
    apply d.safeA (a v).fam ((a v).loc false)
    rw [← e]
    exact congrArg (fun x => (a x).fam) hv.symm
  · intro hv
    have e := routing (u (.inr (.inl ((a v).fam,(a v).loc true))))
    apply d.safeB (a v).fam ((a v).loc true)
    rw [← e]
    exact congrArg (fun x => (a x).fam) hv.symm

structure Ranges (d : Routing J F Q s n) : Prop where
  near : ∀ {D : Type} {a : Place W F Q D s n} (r : Routed d a) ⦃x y i k⦄,
    Walk3 (net J a r.proper) x (w y i) → Adm (d.tag a x) k → y ∈ Wide.Ball J (d.center k)
  separate : ∀ {D : Type} {a : Place W F Q D s n} (r : Routed d a) ⦃b x y l m k⦄,
    (net J a r.proper).Adj x l → (net J a r.proper).Adj l m →
    (net J a r.proper).Adj m (z b (left (2*s))) →
    Walk3 (net J a r.proper) y (z b (right (2*s))) →
    Adm (d.tag a x) k → Adm (d.tag a y) k →
    Wire (d.tag a x) (d.tag a y) ∨ Wire (d.tag a y) (d.tag a x) ∨
    (d.tag a x = cell (a l).fam false ((a l).loc false) ∧
     d.tag a y = cell (a l).fam true ((a l).loc true))

def realize (r : Routed d a) (hr : Ranges d) :
    Wiring J (net J a r.proper) F Q n where
  shape := shape J a r.proper (faces d.kind) (by
    intro b t
    have eq : (a (z b t)).fam = d.host (z b t) := r (z b t)
    change side t = d.kind (a (z b t)).fam ∧ side t = d.kind (a (z b t)).fam
    rw [eq]
    exact ⟨d.fits b t,d.fits b t⟩)
  connected := connected J r.proper
  edge := ⟨u (tm (pin lo)),_,Or.inl (.portA _)⟩
  term := insertTm
  tag := d.tag a
  place := a
  cover := fun _ _ e => allPairs J r.proper e
  center := d.center
  near := hr.near r
  separate := hr.separate r

/- Coordinates for the allocation. Zone bounds short walks near each
mark. We separate the two zones and track the exceptional routes through
ports and hubs. The resulting walk statements are fromCloud and separate. -/

namespace Layer

abbrev Idx := Fin 6

theorem freshEx (a b c d : Idx) : ∃ e : Idx, e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d := by
  have v := Finset.card_insert_le a ({b,c,d} : Finset Idx)
  have w := Finset.card_insert_le b ({c,d} : Finset Idx)
  have u := Finset.card_insert_le c ({d} : Finset Idx)
  rw [Finset.card_singleton] at u
  obtain ⟨e,_,he⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a,b,c,d} : Finset Idx).card < (Finset.univ : Finset Idx).card by
      rw [Finset.card_univ,Fintype.card_fin]; omega)
  exact ⟨e,by simpa using he⟩

def fresh (a b c d : Idx) := (freshEx a b c d).choose

theorem fresh_ok (a b c d : Idx) :
    fresh a b c d ≠ a ∧ fresh a b c d ≠ b ∧ fresh a b c d ≠ c ∧ fresh a b c d ≠ d :=
  (freshEx a b c d).choose_spec

structure Coord (W : Type) where
  city : W
  band : Idx
  tint : Idx
  top : Idx
  bottom : Idx
  time : Idx
  deriving Fintype

def baseAt (x : W) : Coord W := ⟨x,0,0,0,0,0⟩
def inc (p : Coord W) : Coord W := {p with time := p.time + 1}

theorem inc_ne (p : Coord W) : inc p ≠ p := by
  intro h
  have he : p.time + 1 = p.time := congrArg Coord.time h
  exact (show ∀ a : Idx, a+1 ≠ a by decide) _ he

def lhs (p q : Coord W) : Coord W :=
  {p with top := fresh p.top p.bottom q.top q.bottom, bottom := p.top}
def rhs (p q : Coord W) : Coord W := {q with tint := fresh p.tint q.tint 0 0}

def Zone (p q : Coord W) : Prop :=
  q.city = p.city ∧ q.band = p.band ∧ q.tint = p.tint ∧
  (q.top = p.top ∨ q.bottom = p.top) ∧
  (q.time = p.time ∨ q.time = p.time + 1 ∨ q.time = p.time + 1 + 1 ∨
    q.time = p.time + 1 + 1 + 1 ∨ q.time = p.time + 1 + 1 + 1 + 1)

theorem shifts (p q : Coord W) : ¬ Zone (lhs p q) p ∧ ¬ Zone (lhs p q) q ∧
    ¬ Zone (rhs p q) p ∧ ¬ Zone (rhs p q) q ∧
    ∀ t, Zone (lhs p q) t → ¬ Zone (rhs p q) t := by
  obtain ⟨a,b,c,d⟩ := fresh_ok p.top p.bottom q.top q.bottom
  obtain ⟨e,f,_⟩ := fresh_ok p.tint q.tint 0 0
  simp only [Zone,lhs,rhs]
  grind

theorem later (p : Coord W) : ¬ Zone (inc p) p := by
  have hn : ∀ a : Idx, ¬(a = a+1 ∨ a = a+1+1 ∨ a = a+1+1+1 ∨
      a = a+1+1+1+1 ∨ a = a+1+1+1+1+1) := by decide
  exact fun h => hn p.time h.2.2.2.2

inductive Kind where
  | cycle (par mid : Bool)
  | tap | span | row | col | term | cloud
  deriving Fintype, DecidableEq

structure Fam (W : Type) where
  atC : Coord W
  role : Kind
  aim : Idx
  deriving Fintype

def away (g : Fam W) : Coord W :=
  {g.atC with band := if g.aim = g.atC.band then fresh g.aim 0 0 0 else g.aim}

theorem apart (g : Fam W) : (away g).band ≠ g.atC.band := by
  simp only [away]
  split
  next h => rw [← h]; exact (fresh_ok _ _ _ _).1
  next h => exact h

abbrev N (W : Type) := Name (Fam W) (Coord W)
abbrev Trm (W : Type) (n : ℕ) := Term (Fam W) (Coord W) n
abbrev B (W : Type) (n : ℕ) := Job (Fam W) (Coord W) n
abbrev V0 (W : Type) (s n : ℕ) := Base W (Fam W) (Coord W) s n
abbrev V1 (W D : Type) (s n : ℕ) := Ground W (Fam W) (Coord W) D s n
abbrev A1 (W D : Type) (s n : ℕ) := Place W (Fam W) (Coord W) D s n

variable [Nonempty W]

def pos : N W → Coord W
  | .reserve q => q
  | .both h | .off h _ => h.atC
  | _ => baseAt (Classical.arbitrary W)

def active : N W → Prop
  | .lo | .hi | .sel _ => False
  | _ => True

def home : Trm W n → Coord W
  | .pin k => pos k
  | .cell g _ _ | .gate g _ _ => g.atC
  | _ => baseAt (Classical.arbitrary W)

def warn : Trm W n → Idx
  | .pin (.both g) | .pin (.off g _) | .cell g _ _ | .gate g _ _ => g.aim
  | _ => 0

theorem home_eq {k : N W} {t : Trm W n} (m : Adm t k) (l : active k) :
    pos k = home t := by
  cases t with
  | pin c => exact congrArg pos m
  | root => obtain ⟨_,rfl⟩ := m; cases l
  | cell => rcases m with rfl|rfl <;> rfl
  | gate =>
    rcases m with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,h⟩
    · cases l
    · cases l
    rcases h with rfl|rfl
    · cases l
    · rfl
  | aux => rcases m with rfl|rfl <;> cases l

omit [Nonempty W] in
theorem warning {t : Trm W n} {g : Fam W} {i : Fin n} {k : N W}
    (h : Adm (cell g true i) k) (m : Adm t k) : warn t = g.aim := by
  rcases h with rfl|rfl <;> cases t <;> simp [Adm] at m <;> simp_all [warn] <;> cases m <;> rfl

def start : B W n → Coord W
  | .inl r => lhs (home (ends r).1) (home (ends r).2)
  | .inr (g,_) => inc g.atC

def stop : B W n → Coord W
  | .inl r => rhs (home (ends r).1) (home (ends r).2)
  | .inr (g,_) => away g

def whereAt (b : B W n) (t : Pt (2*s)) : Coord W :=
  if firstHalf t then start b else stop b

def mk (p : Coord W) (k : Kind) (x y z : Idx) : Fam W :=
  ⟨p,k,fresh p.band x y z⟩

omit [Nonempty W] in
theorem mkAvoid (p : Coord W) (k : Kind) (x y z : Idx) :
    (away (mk p k x y z)).band ≠ x ∧ (away (mk p k x y z)).band ≠ y ∧
    (mk p k x y z : Fam W).aim ≠ z := by
  obtain ⟨a,b,c,d⟩ := fresh_ok p.band x y z
  simp [away,mk,a,b,c,d]

def peak (t : Pt (2*s)) : Bool := decide (t = left (2*s) ∨ t = right (2*s))

def termHost (t : Trm W n) : Fam W :=
  match t with
  | .cell g false _ => mk (inc g.atC) .row 0 0 0
  | .cell g true _ => mk g.atC .term (away g).band 0 0
  | _ => mk (home t) .term 0 0 0

def host : V0 W s n → Fam W
  | .inl (x,_) => mk (baseAt x) .cloud 0 0 0
  | .inr (.inl (b,t)) =>
    mk (whereAt b t) (.cycle (side t) (peak t)) (start b).band (stop b).band 0
  | .inr (.inr (.inl t)) => termHost t
  | .inr (.inr (.inr (.inl (g,_)))) => mk (inc g.atC) .col 0 0 0
  | .inr (.inr (.inr (.inr (false,b,t)))) =>
    mk (whereAt b t) .tap (home (origin b t)).band 0 (warn (origin b t))
  | .inr (.inr (.inr (.inr (true,b,t)))) => mk (whereAt b t) .span 0 0 0

def tag (a : A1 W D s n) : V1 W D s n → Trm W n
  | .inr (.inr (.inl (.inl t))) => t
  | v => pin (reserve (a v).fam.atC)

def route (J : SimpleGraph W) (s n : ℕ) : Routing J (Fam W) (Coord W) s n where
  host := host
  safeA g _ e := inc_ne g.atC (congrArg Fam.atC e)
  safeB g _ e := inc_ne g.atC (congrArg Fam.atC e)
  kind g := match g.role with
    | .cycle b _ => b
    | _ => false
  fits _ _ := rfl
  center k := (pos k).city
  tag := tag

variable {a : A1 W D s n}

abbrev Pl (J : SimpleGraph W) (a : A1 W D s n) := Routed (route J s n) a
abbrev Adj (r : Pl J a) := (net J a r.proper).Adj

variable (r : Pl J a)

include r in
theorem hz (b : B W n) (t : Pt (2*s)) : (a (z b t)).fam =
    mk (whereAt b t) (.cycle (side t) (peak t)) (start b).band (stop b).band 0 :=
  r (z b t)

omit [Nonempty W] in
theorem hw [Nonempty W] (r : Pl J a) (x : W) (i : Fin s) : (a (w x i)).fam = mk (baseAt x) .cloud 0 0 0 :=
  r (w x i)

include r in
theorem ht (t : Trm W n) : (a (u (tm t))).fam = termHost t := r (u (.inl t))

omit [Nonempty W] in
theorem hh [Nonempty W] (r : Pl J a) (g : Fam W) (i : Fin n) : (a (u (hub g i))).fam = mk (inc g.atC) .col 0 0 0 :=
  r (u (.inr (.inl (g,i))))

include r in
theorem hx (b : B W n) (t : Pt (2*s)) : (a (u (arm false b t))).fam =
    mk (whereAt b t) .tap (home (origin b t)).band 0 (warn (origin b t)) :=
  r (u (.inr (.inr (false,b,t))))

include r in
theorem hy (b : B W n) (t : Pt (2*s)) : (a (u (arm true b t))).fam =
    mk (whereAt b t) .span 0 0 0 :=
  r (u (.inr (.inr (true,b,t))))

def Hub (g : Fam W) (v : V1 W D s n) : Prop :=
  ∃ i, v = u (tm (cell g false i)) ∨ v = u (hub g i)

def BaseTag (a : A1 W D s n) (v : V1 W D s n) (p : Coord W) : Prop :=
  ∀ k, Adm (tag a v) k → active k ∧ pos k = p

def InZone (a : A1 W D s n) (v : V1 W D s n) (p : Coord W) : Prop :=
  ∀ k, Adm (tag a v) k → active k ∧ Zone p (pos k)

theorem toZone {v : V1 W D s n} {p q} (h : BaseTag a v q) (l : Zone p q) :
    InZone a v p :=
  fun k m => ⟨(h k m).1, (h k m).2.symm ▸ l⟩

theorem stamped {v : V1 W D s n} {p} (h : tag a v = pin (reserve p)) : BaseTag a v p := by
  intro k m
  rw [h] at m
  obtain rfl : k = reserve p := m
  exact ⟨trivial,rfl⟩

include r

theorem baseZ (b : B W n) (t : Pt (2*s)) : BaseTag a (z b t) (whereAt b t) := by
  apply stamped
  change pin (reserve (a (z b t)).fam.atC) = _
  rw [hz r]
  rfl

theorem baseX (b : B W n) (t : Pt (2*s)) (c : Bool) :
    BaseTag a (u (arm c b t)) (whereAt b t) := by
  apply stamped
  change pin (reserve (a (u (arm c b t))).fam.atC) = _
  cases c
  · rw [hx r]; rfl
  · rw [hy r]; rfl

theorem baseH (g : Fam W) (j : Fin n) :
    BaseTag a (u (hub g j)) (inc g.atC) := by
  apply stamped
  change pin (reserve (a (u (hub g j))).fam.atC) = _
  rw [hh r]
  rfl

omit r [Nonempty W] in
theorem hubA (p : Slot (Fam W) n) : Hub p.fam (u (locA p) : V1 W D s n) :=
  ⟨_,Or.inl rfl⟩

omit r [Nonempty W] in
theorem hubB (p : Slot (Fam W) n) : Hub p.fam (u (locB p) : V1 W D s n) :=
  ⟨_,Or.inr rfl⟩

omit r in
theorem baseA (g : Fam W) (i : Fin n) :
    BaseTag a (u (tm (cell g false i))) g.atC := by
  intro k m
  change k = off g false ∨ k = both g at m
  rcases m with rfl | rfl <;> exact ⟨trivial,rfl⟩

theorem port {g : Fam W} {v : V1 W D s n} (h : Hub g v) :
    BaseTag a v g.atC ∨ BaseTag a v (inc g.atC) := by
  obtain ⟨i,rfl|rfl⟩ := h
  · exact Or.inl (baseA _ _)
  · exact Or.inr (baseH r _ _)

theorem hubZone {g : Fam W} {v : V1 W D s n} {p : Coord W} (h : Hub g v)
    (k : Zone p g.atC) (k' : Zone p (inc g.atC)) : InZone a v p := by
  rcases port r h with h|h
  · exact toZone h k
  · exact toZone h k'

theorem zStep {b : B W n} {t : Pt (2*s)} {y : V1 W D s n}
    (e : Adj r (z b t) y) :
    (∃ t', Test.Rel t t' ∧ y = z b t') ∨
    (y = u (arm true b t) ∧ live b t) ∨
    (∃ g i, b = .inr (g,i) ∧ t = left (2*s) ∧ y = u (hub g i)) ∨
    Hub (a (z b t)).fam y := by
  rcases e with e|e
  · cases e with
    | zz _ l => exact Or.inl ⟨_,l,rfl⟩
    | endZ _ _ l => exact Or.inr (Or.inl ⟨rfl,l⟩)
    | special => exact Or.inr (Or.inr (Or.inl ⟨_,_,rfl,rfl,rfl⟩))
    | portA => exact Or.inr (Or.inr (Or.inr (hubA _)))
    | portB => exact Or.inr (Or.inr (Or.inr (hubB _)))
  · cases e with
    | zz _ l => exact Or.inl ⟨_,relFlip l,rfl⟩

theorem xStep {b : B W n} {t : Pt (2*s)} {y : V1 W D s n}
    (e : Adj r (u (arm false b t)) y) :
    (y = u (tm (origin b t)) ∧ live b t) ∨ y = u (arm true b t) ∨
    Hub (a (u (arm false b t))).fam y := by
  rcases e with e|e
  · cases e with
    | tap _ _ l => exact Or.inl ⟨rfl,l⟩
    | portA => exact Or.inr (Or.inr (hubA _))
    | portB => exact Or.inr (Or.inr (hubB _))
  · cases e with
    | span => exact Or.inr (Or.inl rfl)

theorem yStep {b : B W n} {t : Pt (2*s)} {y : V1 W D s n}
    (e : Adj r (u (arm true b t)) y) :
    y = u (arm false b t) ∨ y = z b t ∨ Hub (a (u (arm true b t))).fam y := by
  rcases e with e|e
  · cases e with
    | span => exact Or.inl rfl
    | portA => exact Or.inr (Or.inr (hubA _))
    | portB => exact Or.inr (Or.inr (hubB _))
  · cases e with
    | endZ => exact Or.inr (Or.inl rfl)

theorem tStep {t : Trm W n} {y : V1 W D s n} (e : Adj r (u (tm t)) y) :
    (∃ b x, t = origin b x ∧ live b x ∧ y = u (arm false b x)) ∨
    t = cell (a y).fam false ((a y).loc false) ∨ Hub (a (u (tm t))).fam y := by
  rcases e with e|e
  · cases e with
    | portA => exact Or.inr (Or.inr (hubA _))
    | portB => exact Or.inr (Or.inr (hubB _))
  · cases e with
    | tap _ _ l => exact Or.inl ⟨_,_,rfl,l,rfl⟩
    | portA => exact Or.inr (Or.inl rfl)

theorem hStep {g : Fam W} {i : Fin n} {y : V1 W D s n} (e : Adj r (u (hub g i)) y) :
    y = z (.inr (g,i)) (left (2*s)) ∨
    (g = (a y).fam ∧ i = (a y).loc true) ∨ Hub (a (u (hub g i))).fam y := by
  rcases e with e|e
  · cases e with
    | portA => exact Or.inr (Or.inr (hubA _))
    | portB => exact Or.inr (Or.inr (hubB _))
  · cases e with
    | special => exact Or.inl rfl
    | portB => exact Or.inr (Or.inl ⟨rfl,rfl⟩)

theorem wStep {x : W} {i : Fin s} {y : V1 W D s n} (e : Adj r (w x i) y) :
    (∃ p j, (x = p ∨ J.Adj x p) ∧ y = w p j) ∨ Hub (a (w x i)).fam y := by
  rcases e with e|e
  · cases e with
    | ww h => exact Or.inl ⟨_,_,h.imp_left And.left,rfl⟩
    | portA => exact Or.inr (hubA _)
    | portB => exact Or.inr (hubB _)
  · cases e with
    | ww h => exact Or.inl ⟨_,_,h.imp (fun v => v.1.symm) (fun j => j.symm),rfl⟩

omit r [Nonempty W] in
theorem vertices (v : V1 W D s n) :
    (∃ x i, v = w x i) ∨ (∃ b t, v = z b t) ∨
    (∃ x, v = u (tm x)) ∨ (∃ g i, v = u (hub g i)) ∨
    (∃ b t, v = u (arm false b t)) ∨ (∃ b t, v = u (arm true b t)) ∨
    (∃ d, v = u (.inr d)) := by
  rcases v with ⟨x,i⟩ | (⟨b,t⟩|((v| (⟨g,j⟩|⟨c,b,t⟩))|d))
  · exact .inl ⟨_,_,rfl⟩
  · exact .inr (.inl ⟨_,_,rfl⟩)
  · exact .inr (.inr (.inl ⟨_,rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨_,_,rfl⟩)))
  · cases c
    · exact .inr (.inr (.inr (.inr (.inl ⟨_,_,rfl⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_,_,rfl⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_,rfl⟩)))))

omit r [Nonempty W] in
theorem z0 (p : Coord W) : Zone p p := by simp [Zone]

omit r [Nonempty W] in
theorem z1 (p : Coord W) : Zone p (inc p) := by simp [Zone,inc]

omit r [Nonempty W] in
theorem z2 (p : Coord W) : Zone p (inc (inc p)) := by simp [Zone,inc]

omit r [Nonempty W] in
theorem z3 (p : Coord W) : Zone p (inc (inc (inc p))) := by simp [Zone,inc]

omit r [Nonempty W] in
theorem z4 (p : Coord W) : Zone p (inc (inc (inc (inc p)))) := by simp [Zone,inc]

omit r [Nonempty W] in
theorem neverA (b : Reg (Fam W) (Coord W) n) (g : Fam W) (i : Fin n) :
    (ends b).2 ≠ cell g false i := by
  rcases b with b | (⟨h,t⟩|⟨⟨h,t⟩,m,j⟩) <;> simp [ends]
  split_ifs <;> simp

omit r in
theorem aLayer {b : B W n} {t : Pt (2*s)} {g : Fam W} {i : Fin n}
    (h : cell g false i = origin b t) :
    ∃ q, whereAt b t = lhs g.atC q := by
  rcases b with b | ⟨f,j⟩
  · simp only [origin] at h
    split at h
    next hleft =>
      refine ⟨home (ends b).2, ?_⟩
      rw [whereAt, if_pos hleft, start,← h]
      rfl
    next => exact (neverA b g i h.symm).elim
  · cases h

omit r in
theorem leftAt (g : Fam W) (i : Fin n) :
    whereAt (.inr (g,i) : B W n) (left (2*s)) = inc g.atC := by
  simp [whereAt,left,firstHalf,start]

theorem baseW (x : W) (i : Fin s) : BaseTag a (w x i) (baseAt x) := by
  apply stamped
  change pin (reserve (a (w x i)).fam.atC) = _
  rw [hw r]; rfl

omit r in
theorem freeTag (d : D) : BaseTag a (u (.inr d)) (a (u (.inr d))).fam.atC :=
  stamped rfl

theorem slot1 {x : V1 W D s n}
    (h : ((a x).fam.role ≠ .row)) (h' : (a x).fam.role ≠ .term) :
    BaseTag a x (a x).fam.atC := by
  rcases vertices x with ⟨y,i,rfl⟩|⟨b,t,rfl⟩|⟨t,rfl⟩|⟨g,i,rfl⟩|⟨b,t,rfl⟩|⟨b,t,rfl⟩|⟨d,rfl⟩
  · rw [hw r]; exact baseW r _ _
  · rw [hz r]; exact baseZ r _ _
  · rw [ht r] at h h'
    cases t with
    | cell g c i => cases c; exact (h rfl).elim; exact (h' rfl).elim
    | _ => exact (h' rfl).elim
  · rw [hh r]; exact baseH r _ _
  · rw [hx r]; exact baseX r _ _ _
  · rw [hy r]; exact baseX r _ _ _
  · exact freeTag d

theorem slot2 {x : V1 W D s n} (h : (a x).fam.role ≠ .term) :
    BaseTag a x (a x).fam.atC ∨ ∃ p, (a x).fam.atC = inc p ∧ BaseTag a x p := by
  by_cases hr : (a x).fam.role = .row
  · rcases vertices x with ⟨y,i,rfl⟩|⟨b,t,rfl⟩|⟨t,rfl⟩|⟨g,i,rfl⟩|⟨b,t,rfl⟩|⟨b,t,rfl⟩|⟨d,rfl⟩
    · rw [hw r] at hr; cases hr
    · rw [hz r] at hr; cases hr
    · rw [ht r] at hr ⊢
      cases t with
      | cell g c i =>
        cases c
        · exact Or.inr ⟨_,rfl,baseA _ _⟩
        · cases hr
      | _ => cases hr
    · rw [hh r] at hr; cases hr
    · rw [hx r] at hr; cases hr
    · rw [hy r] at hr; cases hr
    · exact Or.inl (freeTag d)
  exact Or.inl (slot1 r hr h)

omit r [Nonempty W] in
theorem incInj : Function.Injective (inc (W := W)) := by
  rintro ⟨x,a,b,c,d,e⟩ ⟨y,i,j,k,l,m⟩ h
  simpa [inc] using h

theorem fromHub {g : Fam W} {v x : V1 W D s n} (hv : Hub g v) (e : Adj r v x) :
    (a x).fam = g ∨
    (∃ b t i, x = u (arm false b t) ∧ cell g false i = origin b t) ∨
    (∃ i, x = z (.inr (g,i)) (left (2*s))) ∨
    ∃ p, Hub p x ∧ p.atC = inc g.atC ∧ (p.role = .row ∨ p.role = .col) := by
  obtain ⟨i,rfl|rfl⟩ := hv
  · rcases tStep r e with ⟨b,t,h,_,he⟩|h|h
    · exact Or.inr (Or.inl ⟨b,t,i,he,h⟩)
    · exact Or.inl (Term.cell.inj h).1.symm
    · rw [ht r] at h
      exact Or.inr (Or.inr (Or.inr ⟨_,h,rfl,Or.inl rfl⟩))
  · rcases hStep r e with he|h|h
    · exact Or.inr (Or.inr (Or.inl ⟨i,he⟩))
    · exact Or.inl h.1.symm
    · rw [hh r] at h
      exact Or.inr (Or.inr (Or.inr ⟨_,h,rfl,Or.inr rfl⟩))

theorem oneHub {g : Fam W} {v x : V1 W D s n} {p : Coord W}
    (hv : Hub g v) (e : Adj r v x) (ht : g.role ≠ .term)
    (hg : (g.atC = p ∧ g.role ≠ .row) ∨ g.atC = inc p) : InZone a x p := by
  rcases fromHub r hv e with eq|⟨b,t,i,rfl,h⟩|⟨i,rfl⟩|⟨k,h,he,_⟩
  · rcases slot2 r (x := x) (eq.symm ▸ ht) with l | ⟨q,h,l⟩
    · apply toZone l
      rw [eq]
      rcases hg with ⟨hp,_⟩ | hp <;> rw [hp]
      · exact z0 _
      · exact z1 _
    · rcases hg with ⟨hp,nr⟩|hp
      · exact toZone (slot1 r (x := x) (eq.symm ▸ nr) (eq.symm ▸ ht)) (by rw [eq,hp]; exact z0 _)
      have qeq := incInj (h.symm.trans (congrArg Fam.atC eq |>.trans hp))
      exact toZone l (qeq.symm ▸ z0 p)
  · obtain ⟨q,hq⟩ := aLayer h
    apply toZone (baseX r _ _ _)
    rw [hq]
    rcases hg with ⟨hp,_⟩|hp <;> rw [hp] <;> simp [Zone,lhs,inc]
  · apply toZone (baseZ r _ _)
    rw [leftAt]
    rcases hg with ⟨hp,_⟩|hp <;> rw [hp]
    · exact z1 _
    · exact z2 _
  · apply hubZone r h <;> rw [he] <;> rcases hg with ⟨hp,_⟩|hp <;> rw [hp]
    · exact z1 _
    · exact z2 _
    · exact z2 _
    · exact z3 _

def number : Pt (2*s) → ℕ
  | .a i _ => i.val*2
  | .b i _ => i.val*2+1

def focus (b : Bool) : ℕ := if b then 5 else 19

def Close (t : Pt (2*s)) (d : ℕ) : Prop :=
  ∃ b, focus b ≤ number t + d ∧ number t ≤ focus b + d

omit r [Nonempty W] in
theorem central {t : Pt (2*s)} (h : peak t = true) : Close t 0 := by
  simp only [peak,decide_eq_true_eq] at h
  rcases h with rfl|rfl
  · exact ⟨true,by simp [left,focus,number]⟩
  · exact ⟨false,by simp [right,focus,number]⟩

omit r [Nonempty W] in
theorem numStep {t v : Pt (2*s)} (e : Test.Rel t v) (h : 0 < number t)
    (h' : number t < 24) : number v ≤ number t + 1 ∧ number t ≤ number v + 1 := by
  cases t <;> cases v <;> simp only [Test.Rel,number,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at * <;> omega

omit r in
theorem secStep (b : B W n) {d : ℕ} {t v : Pt (2*s)} (e : Test.Rel t v)
    (h : Close t d) (le : d ≤ 2) : Close v (d+1) ∧ whereAt b v = whereAt b t := by
  obtain ⟨c,l,k⟩ := h
  have cf : focus c = 5 ∨ focus c = 19 := by cases c <;> simp [focus]
  obtain ⟨p,q⟩ := numStep e (by omega) (by omega)
  refine ⟨⟨c,by omega⟩,?_⟩
  have iff1 (x : Pt (2*s)) : firstHalf x ↔ number x < 14 := by
    cases x <;> simp only [firstHalf,number] <;> omega
  have same : firstHalf v ↔ firstHalf t := by rw [iff1,iff1]; omega
  simp only [whereAt,same]

theorem localZ {b : B W n} {t : Pt (2*s)} {v : V1 W D s n} {d : ℕ}
    (c : Close t d) (le : d ≤ 2) (e : Adj r (z b t) v) :
    BaseTag a v (whereAt b t) ∨ BaseTag a v (inc (whereAt b t)) := by
  rcases zStep r e with ⟨t',h,rfl⟩ | ⟨rfl,_⟩ | ⟨g,i,rfl,rfl,rfl⟩ | h
  · rw [← (secStep b h c le).2]; exact Or.inl (baseZ r _ _)
  · exact Or.inl (baseX r _ _ _)
  · rw [leftAt]; exact Or.inl (baseH r _ _)
  rw [hz r] at h
  exact port r h

theorem specialFromA {x : V1 W D s n} {b : B W n} {t : Pt (2*s)} {g : Fam W} {i : Fin n}
    (h : cell g false i = origin b t) (e : Adj r (u (arm false b t)) x) :
    InZone a x g.atC := by
  obtain ⟨q,hq⟩ := aLayer h
  rcases xStep r e with ⟨rfl,_⟩|rfl|h'
  · rw [← h]
    exact toZone (baseA _ _) (z0 _)
  · apply toZone (baseX r _ _ _)
    rw [hq]; simp [Zone,lhs]
  · rw [hx r] at h'
    apply hubZone r h' <;> simp [mk,hq,Zone,lhs,inc]

theorem hubWalk {g : Fam W} {v x y : V1 W D s n} {P : Prop}
    (h : Hub g v) (e : Adj r v x) (f : Adj r x y)
    (slot : (a x).fam = g → InZone a y g.atC ∨ P) : InZone a y g.atC ∨ P := by
  rcases fromHub r h e with eq|⟨b,t,i,rfl,ht⟩|⟨i,rfl⟩|⟨k,l,he,wk⟩
  · exact slot eq
  · exact Or.inl (specialFromA r ht f)
  · have l := localZ r (central (t := left (2*s)) (by simp [peak])) (by decide) f
    rw [leftAt] at l
    exact Or.inl (l.elim (fun h => toZone h (z1 _)) (fun h => toZone h (z2 _)))
  · exact Or.inl (oneHub r l f (by rcases wk with w|w <;> rw [w] <;> decide) (Or.inr he))

theorem freeStep {d : D} {y : V1 W D s n} (e : Adj r (u (.inr d)) y) :
    Hub (a (u (.inr d))).fam y := by
  rcases e with e|e
  · cases e with
    | portA => exact hubA _
    | portB => exact hubB _
  · cases e

theorem cycleSlot {x y : V1 W D s n} (h : ∃ k, (a x).fam.role = .cycle k true)
    (f : Adj r x y) : InZone a y (a x).fam.atC := by
  obtain ⟨k,h⟩ := h
  rcases vertices x with ⟨v,i,rfl⟩|⟨b,t,rfl⟩|⟨t,rfl⟩|⟨g,i,rfl⟩|⟨b,t,rfl⟩|⟨b,t,rfl⟩|⟨d,rfl⟩
  · rw [hw r] at h; cases h
  · rw [hz r] at h ⊢
    obtain ⟨_,pe⟩ := Kind.cycle.inj h
    have l := localZ r (central pe) (by decide) f
    exact l.elim (fun h => toZone h (z0 _)) (fun h => toZone h (z1 _))
  · rw [ht r] at h
    cases t with
    | cell _ c => cases c <;> cases h
    | _ => cases h
  · rw [hh r] at h; cases h
  · rw [hx r] at h; cases h
  · rw [hy r] at h; cases h
  · exact hubZone r (freeStep r f) (z0 _) (z1 _)

theorem twoZ {b : B W n} {t : Pt (2*s)} {x y : V1 W D s n}
    (h : Close t 1) (ne : t ≠ left (2*s) ∨ ∀ g i, b ≠ Sum.inr (g,i))
    (e : Adj r (z b t) x) (f : Adj r x y) : InZone a y (whereAt b t) := by
  rcases zStep r e with ⟨t',ht,rfl⟩ | ⟨rfl,_⟩ | ⟨g,i,rfl,rfl,rfl⟩ | l
  · obtain ⟨c,he⟩ := secStep b ht h (by decide)
    rw [← he]
    rcases localZ r c (by decide) f with h|h
    · exact toZone h (z0 _)
    · exact toZone h (z1 _)
  · rcases yStep r f with rfl|rfl|hy'
    · exact toZone (baseX r _ _ _) (z0 _)
    · exact toZone (baseZ r _ _) (z0 _)
    · rw [hy r] at hy'
      exact hubZone r hy' (z0 _) (z1 _)
  · exact (ne.elim (fun h => h rfl) (fun h => h g i rfl)).elim
  · rw [hz r] at l
    exact oneHub r l f (by simp [mk]) (Or.inl ⟨rfl,by simp [mk]⟩)

theorem peakWalk {b : B W n} {t : Pt (2*s)} {x y v : V1 W D s n}
    (h : peak t = true) (e : Adj r (z b t) x) (f : Adj r x y) (l : Adj r y v) :
    InZone a v (whereAt b t) ∨
    (live b t ∧ tag a v = origin b t) ∨
    ∃ g i, b = .inr (g,i) ∧ t = left (2*s) ∧ x = u (hub g i) := by
  rcases zStep r e with ⟨t',ht,rfl⟩ | ⟨rfl,liv⟩ | ex | hub'
  · obtain ⟨c,he⟩ := secStep b ht (central h) (by decide)
    have ne : t' ≠ left (2*s) := by
      simp only [peak,decide_eq_true_eq] at h
      rintro rfl
      rcases h with rfl | rfl <;> simp [left,right,Test.Rel] at ht
    rw [← he]
    exact Or.inl (twoZ r c (Or.inl ne) f l)
  · rcases yStep r f with rfl|rfl|hy'
    · rcases xStep r l with ⟨rfl,_⟩ | rfl | hh'
      · exact Or.inr (Or.inl ⟨liv,rfl⟩)
      · exact Or.inl (toZone (baseX r _ _ _) (z0 _))
      · rw [hx r] at hh'
        exact Or.inl (hubZone r hh' (z0 _) (z1 _))
    · rcases localZ r (central h) (by decide) l with ll|ll
      · exact Or.inl (toZone ll (z0 _))
      · exact Or.inl (toZone ll (z1 _))
    · rw [hy r] at hy'
      exact Or.inl (oneHub r hy' l (by simp [mk]) (Or.inl ⟨rfl,by simp [mk]⟩))
  · exact Or.inr (Or.inr ex)
  · rw [hz r] at hub'
    refine hubWalk r hub' f l (fun eq => Or.inl ?_)
    have goal := cycleSlot r (x := y) (y := v) ⟨side t,by rw [eq]; exact congrArg (Kind.cycle (side t)) h⟩ l
    rw [eq] at goal
    exact goal

theorem fromW {x : W} {i : Fin s} {v y z' : V1 W D s n}
    (h : Hub (a (w x i)).fam v) (e : Adj r v y) (f : Adj r y z') :
    InZone a z' (baseAt x) ∨
    ∃ p j, (x = p ∨ J.Adj x p) ∧ z' = w p j := by
  rw [hw r] at h
  apply hubWalk r h e f
  intro eq
  rcases vertices y with ⟨v,i,rfl⟩|⟨b,t,rfl⟩|⟨t,rfl⟩|⟨g,j,rfl⟩|⟨b,t,rfl⟩|⟨b,t,rfl⟩|⟨d,rfl⟩
  · rw [hw r] at eq
    have he : v = x := congrArg (fun g => g.atC.city) eq
    subst v
    rcases wStep r f with l | l
    · exact Or.inr l
    rw [hw r] at l
    exact Or.inl (hubZone r l (z0 _) (z1 _))
  · rw [hz r] at eq; cases congrArg Fam.role eq
  · rw [ht r] at eq
    have l := congrArg Fam.role eq
    cases t with
    | cell _ c => cases c <;> cases l
    | _ => cases l
  · rw [hh r] at eq; cases congrArg Fam.role eq
  · rw [hx r] at eq; cases congrArg Fam.role eq
  · rw [hy r] at eq; cases congrArg Fam.role eq
  · have l := freeStep r f
    rw [eq] at l
    exact Or.inl (hubZone r l (z0 _) (z1 _))

omit r [Nonempty W] in
theorem ball {x y z w : W}
    (e : x = y ∨ J.Adj x y) (f : y = z ∨ J.Adj y z)
    (l : z = w ∨ J.Adj z w) : x ∈ Wide.Ball J w := by
  rcases e with rfl|e <;> rcases f with rfl|f <;> rcases l with rfl|l
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inl l.symm)
  · exact Or.inr (Or.inl f.symm)
  · exact Or.inl (Or.inr ⟨_,l.symm,f.symm⟩)
  · exact Or.inr (Or.inl e.symm)
  · exact Or.inl (Or.inr ⟨_,l.symm,e.symm⟩)
  · exact Or.inl (Or.inr ⟨_,f.symm,e.symm⟩)
  · exact Or.inr (Or.inr ⟨_,_,l.symm,f.symm,e.symm⟩)

theorem fromCloud {v : V1 W D s n} {k : N W} {x : W} {i : Fin s}
    (h : Walk3 (net J a r.proper) v (w x i)) (m : Adm (tag a v) k) :
    x ∈ Wide.Ball J (pos k).city := by
  obtain ⟨q,p,l',f',e'⟩ := h
  have e := e'.symm
  have f := f'.symm
  have l := l'.symm
  rcases wStep r e with ⟨y,j,h,rfl⟩|h
  · rcases wStep r f with ⟨z',t,h',rfl⟩|h'
    · rcases wStep r l with ⟨y',i',h'',rfl⟩|h''
      · rw [(baseW r _ _ k m).2]; exact ball h h' h''
      rw [hw r] at h''
      rcases port r h'' with s'|s' <;> rw [(s' k m).2] <;> exact ball h h' (Or.inl rfl)
    · rw [hw r] at h'
      have inside := oneHub r (p := baseAt y) h' l (by simp [mk]) (Or.inl ⟨rfl,by simp [mk]⟩)
      rw [(inside k m).2.1]
      exact ball h (Or.inl rfl) (Or.inl rfl)
  · rcases fromW r h f l with inside | ⟨y,j,he,rfl⟩
    · rw [(inside k m).2.1]
      exact Or.inl (Or.inl rfl)
    · rw [(baseW r _ _ k m).2]; exact ball he (Or.inl rfl) (Or.inl rfl)

def Threat (g : Fam W) (k : N W) : Prop :=
  active k ∧ (Zone (away g) (pos k) ∨ k = off g true ∨ k = both g)

omit r in
theorem noHit {g : Fam W} {k : N W} (h : Threat g k)
    (he : (pos k).band ≠ (away g).band) (hn : pos k ≠ g.atC) : False := by
  rcases h.2 with l|rfl|rfl
  · exact he l.2.1
  · exact hn rfl
  · exact hn rfl

omit r in
theorem missZone {g : Fam W} {k : N W} (h : Threat g k)
    (z : Zone (inc g.atC) (pos k)) : False := by
  apply noHit h
  · exact fun he => apart g (he.symm.trans z.2.1)
  · intro eq; rw [eq] at z; exact later _ z

omit r in
theorem reserveHit {v : V1 W D s n} {g : Fam W} {k : N W}
    (h : Threat g k) (m : Adm (tag a v) k) (eq : tag a v = pin (reserve (a v).fam.atC))
    (ne : (away g).band ≠ (a v).fam.atC.band) : False := by
  rw [eq] at m
  obtain rfl : k = reserve (a v).fam.atC := m
  rcases h.2 with p|p|p
  · exact ne p.2.1.symm
  · cases p
  · cases p

theorem tagPos {v : V1 W D s n} {k : N W} (l : active k) (m : Adm (tag a v) k) :
    pos k = (a v).fam.atC ∨ inc (pos k) = (a v).fam.atC := by
  rcases vertices v with ⟨x,i,rfl⟩|⟨b,t,rfl⟩|⟨t,rfl⟩|⟨g,i,rfl⟩|⟨b,t,rfl⟩|⟨b,t,rfl⟩|⟨d,rfl⟩
  · rw [hw r]; exact Or.inl (baseW r x i k m).2
  · rw [hz r]; exact Or.inl (baseZ r b t k m).2
  · rw [ht r, home_eq (t := t) m l]
    cases t with
    | cell _ c => cases c; exact Or.inr rfl; exact Or.inl rfl
    | _ => exact Or.inl rfl
  · rw [hh r]; exact Or.inl (baseH r _ _ k m).2
  · rw [hx r]; exact Or.inl (baseX r _ _ _ k m).2
  · rw [hy r]; exact Or.inl (baseX r _ _ _ k m).2
  · exact Or.inl (freeTag _ k m).2

omit r in
theorem termBand (t : Trm W n) : (termHost t).atC.band = (home t).band := by
  cases t with
  | cell _ c => cases c <;> rfl
  | _ => rfl

omit r in
theorem originBand (b : B W n) (t : Pt (2*s)) :
    (away (termHost (origin b t))).band ≠ (whereAt b t).band := by
  rcases b with b | ⟨g,i⟩
  · have h := apart (termHost (origin (.inl b) t))
    rw [termBand] at h
    simp only [origin,whereAt,start,stop] at *
    split_ifs at * <;> exact h
  · unfold whereAt
    split
    · exact apart (termHost (cell g true i))
    · exact (mkAvoid g.atC .term (away g).band 0 0).1

omit r [Nonempty W] in
theorem prevBand {c q : Coord W} {g : Fam W} (h : inc c = g.atC)
    (he : q = c ∨ inc q = c) : q.band ≠ (away g).band ∧ q ≠ g.atC := by
  have l := apart g
  have a : q.band = c.band := by
    rcases he with rfl | he
    · rfl
    · rw [← he]; rfl
  constructor
  · exact fun e => l (e.symm.trans (a.trans (show (inc c).band = g.atC.band from congrArg Coord.band h)))
  · rw [← h]
    rcases he with rfl | he
    · exact (inc_ne _).symm
    · rw [← he]
      intro hf
      have hi : q.time = q.time + 1 + 1 := congrArg Coord.time hf
      exact (show ∀ i : Idx, i ≠ i+1+1 by decide) _ hi

theorem badPrev {v : V1 W D s n} {g : Fam W} {k : N W} (h : Threat g k)
    (m : Adm (tag a v) k) (prior : inc (a v).fam.atC = g.atC) : False :=
  (prevBand prior (tagPos r h.1 m)).elim (noHit h)

omit r in
theorem outBound (b : B W n) (t u : Pt (2*s)) (j : Kind) :
    (away (mk (whereAt b t) j (start b).band (stop b).band 0)).band ≠
      (whereAt b u).band := by
  obtain ⟨l,h,_⟩ := mkAvoid (whereAt b t) j (start b).band (stop b).band 0
  by_cases hh : firstHalf u
  · simpa only [whereAt,if_pos hh] using l
  · simpa only [whereAt,if_neg hh] using h

theorem badSlot {v x : V1 W D s n} {k : N W} (e : Adj r v x)
    (h : Threat (a v).fam k) (m : Adm (tag a x) k) :
    tag a x = cell (a v).fam false ((a v).loc false) := by
  rcases e with e|e
  · cases e with
    | ww =>
      rw [hw r] at h
      apply False.elim
      refine reserveHit h m rfl ?_
      rw [hw r]
      exact apart _
    | zz b =>
      rw [hz r] at h
      apply False.elim
      refine reserveHit h m rfl ?_
      rw [hz r]
      exact outBound _ _ _ _
    | tap b t =>
      rw [hx r] at h
      have he := home_eq (t := origin b t) m h.1
      obtain ⟨a1,_,a2⟩ := mkAvoid (whereAt b t) .tap (home (origin b t)).band 0 (warn (origin b t))
      exfalso
      rcases h.2 with l|l
      · exact a1 (l.2.1.symm.trans (congrArg Coord.band he))
      exact a2 (warning (i := (a (u (arm false b t))).loc false) l m).symm
    | span b t =>
      exfalso
      refine reserveHit h m rfl ?_
      rw [hx r,hy r]
      exact apart _
    | endZ b t =>
      exfalso
      refine reserveHit h m rfl ?_
      rw [hy r,hz r]
      exact apart _
    | special g i =>
      exfalso
      refine reserveHit h m rfl ?_
      rw [hh r,hz r]
      simp only [mk,leftAt]
      exact apart _
    | portA => rfl
    | portB =>
      exfalso
      refine reserveHit h m rfl ?_
      rw [locB,hh r]
      exact apart _
  · cases e with
    | ww =>
      rw [hw r] at h
      exfalso
      refine reserveHit h m rfl ?_
      rw [hw r]
      exact apart _
    | zz b =>
      rw [hz r] at h
      exfalso
      refine reserveHit h m rfl ?_
      rw [hz r]
      exact outBound _ _ _ _
    | tap b t =>
      exfalso
      refine reserveHit h m rfl ?_
      rw [hx r,ht r]
      exact originBand b t
    | span b t =>
      exfalso
      refine reserveHit h m rfl ?_
      rw [hx r,hy r]
      exact apart _
    | endZ b t =>
      exfalso
      refine reserveHit h m rfl ?_
      rw [hy r,hz r]
      exact apart _
    | special g i =>
      exfalso
      refine reserveHit h m rfl ?_
      rw [hh r,hz r]
      simp only [mk,leftAt]
      exact apart _
    | portA =>
      apply False.elim
      apply badPrev r h m
      rw [locA,ht r]; rfl
    | portB =>
      apply False.elim
      apply badPrev r h m
      rw [locB,hh r]; rfl

theorem specialPath {g : Fam W} {i : Fin n} {v x : V1 W D s n} {k : N W}
    (h : Threat g k) (m : Adm (tag a x) k)
    (e : Adj r (u (hub g i)) v) (f : Adj r v x) :
    tag a x = cell (a v).fam false ((a v).loc false) ∧
    (cell g true i : Trm W n) = cell (a v).fam true ((a v).loc true) := by
  rcases hStep r e with rfl | ⟨rfl,rfl⟩ | he
  · have hv := localZ r (central (t := left (2*s)) (by simp [peak])) (by decide) f
    rw [leftAt] at hv
    have zone : InZone a x (inc g.atC) :=
      hv.elim (fun h => toZone h (z0 _)) (fun h => toZone h (z1 _))
    exact (missZone h (zone k m).2).elim
  · exact ⟨badSlot r f h m,rfl⟩
  · rw [hh r] at he
    have z' := oneHub r (p := inc g.atC) he f (by simp [mk]) (Or.inl ⟨rfl,by simp [mk]⟩)
    exact (missZone h (z' k m).2).elim

theorem rightWalk {b : B W n} {y : V1 W D s n} {k : N W}
    (m : Adm (tag a y) k)
    (e : Walk3 (net J a r.proper) y (z b (right (2*s)))) :
    (active k ∧ Zone (stop b) (pos k)) ∨ tag a y = origin b (right (2*s)) := by
  obtain ⟨q,p,l,f,e⟩ := e
  rcases peakWalk r (t := right (2*s)) (by simp [peak]) e.symm f.symm l.symm with
    h | h | ⟨g,i,_,he,_⟩
  · exact Or.inl (by simpa [whereAt,firstHalf,right] using h k m)
  · exact Or.inr h.2
  · simp [right,left] at he

theorem specialCase {g : Fam W} {i : Fin n} {x y v p : V1 W D s n} {k : N W}
    (m : Adm (tag a x) k) (my : Adm (tag a y) k)
    (e : Adj r x v) (f : Adj r v p)
    (l : Adj r p (z (.inr (g,i)) (left (2*s))))
    (w : Walk3 (net J a r.proper) y (z (.inr (g,i)) (right (2*s)))) :
    tag a x = cell (a v).fam false ((a v).loc false) ∧
    tag a y = cell (a v).fam true ((a v).loc true) := by
  have hr : (active k ∧ Zone (away g) (pos k)) ∨ tag a y = cell g true i := rightWalk r my w
  have th : Threat g k := by
    rcases hr with hz | ht
    · exact ⟨hz.1,Or.inl hz.2⟩
    rw [ht] at my
    exact ⟨by rcases my with rfl|rfl <;> trivial,Or.inr my⟩
  rcases peakWalk r (t := left (2*s)) (by simp [peak]) l.symm f.symm e.symm with
      h | ⟨h,_⟩ | ⟨g',i',he,_,rfl⟩
  · exact (missZone th (by simpa [whereAt,start,left,firstHalf] using (h k m).2)).elim
  · exact (h rfl).elim
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj he)
    obtain ⟨ht,hy⟩ := specialPath r th m f.symm e.symm
    refine ⟨ht,?_⟩
    rcases hr with hz | ty
    · rw [ht] at m
      have hpos := home_eq m hz.1
      have hg := (Term.cell.inj hy).1
      have hpos' : pos k = g.atC := hpos.trans (congrArg Fam.atC hg.symm)
      exact (apart g (hz.2.2.1.symm.trans (congrArg Coord.band hpos'))).elim
    exact ty.trans hy

theorem separate {b : B W n} {x y v p : V1 W D s n} {k : N W}
    (e : Adj r x v) (f : Adj r v p)
    (l : Adj r p (z b (left (2*s)))) (w : Walk3 (net J a r.proper) y (z b (right (2*s))))
    (m : Adm (tag a x) k) (my : Adm (tag a y) k) :
    Wire (tag a x) (tag a y) ∨ Wire (tag a y) (tag a x) ∨
    (tag a x = cell (a v).fam false ((a v).loc false) ∧
     tag a y = cell (a v).fam true ((a v).loc true)) := by
  rcases b with b|⟨g,i⟩
  · have hl : (active k ∧ Zone (lhs (home (ends b).1) (home (ends b).2)) (pos k)) ∨
        tag a x = (ends b).1 := by
      rcases peakWalk r (t := left (2*s)) (by simp [peak]) l.symm f.symm e.symm with
        h | h | ⟨_,_,he,_⟩
      · exact Or.inl (by simpa [whereAt,start,left,firstHalf] using h k m)
      · exact Or.inr (by simpa [origin,left,firstHalf] using h.2)
      · cases he
    have hr : (active k ∧ Zone (rhs (home (ends b).1) (home (ends b).2)) (pos k)) ∨
        tag a y = (ends b).2 := by
      simpa [stop,origin,firstHalf,right] using rightWalk r my w
    obtain ⟨_,b1,c1,_,apart1⟩ := shifts (home (ends b).1) (home (ends b).2)
    rcases hl with hl|hl <;> rcases hr with hr|hr
    · exact (apart1 _ hl.2 hr.2).elim
    · rw [hr] at my
      exact (b1 (home_eq my hl.1 ▸ hl.2)).elim
    · rw [hl] at m
      exact (c1 (home_eq m hr.1 ▸ hr.2)).elim
    · rw [hl,hr]; exact Or.inl (wired b)
  · exact Or.inr (Or.inr (specialCase r m my e f l w))

end Layer

theorem layers (J : SimpleGraph W) [Fintype W] [Nonempty W] :
    ∃ (F Q : Type) (_ : Fintype F) (_ : Fintype Q), ∀ s n : ℕ,
      ∃ d : Routing J F Q s n, Ranges d := by
  refine ⟨Layer.Fam W,Layer.Coord W,inferInstance,inferInstance,fun s n =>
    ⟨Layer.route J s n,?_⟩⟩
  constructor
  · intro D a r x y i k
    exact Layer.fromCloud r
  · intro D a r b x y l m k
    exact Layer.separate r

end ArrayNet

open Classical Circuit ArrayNet in
theorem makeWiring {W : Type} [Fintype W] [Nonempty W] (J : SimpleGraph W)
    (_odd : Wide.OddFree J) :
    ∃ (Z U F Q : Type) (_ : Fintype Z) (_ : Fintype U) (_ : Fintype F) (_ : Fintype Q)
      (s n : ℕ), Fintype.card (Name F Q) ≤ s ∧ 0 < s ∧
      ∃ A : SimpleGraph (Arena.Row W Z U s), Nonempty (Arena.Wiring J A F Q n) := by
  obtain ⟨F,Q,ff,fq,steps⟩ := layers J
  let s := Fintype.card (Name F Q) + 1
  obtain ⟨n,_,⟨e⟩⟩ := square (baseSize W F Q s)
  obtain ⟨d,h⟩ := steps s n
  obtain ⟨D,fd,a,r⟩ := allocate d.host e
  have p : Routed d a := r
  exact ⟨Job F Q n,UnitV F Q D s n,F,Q,inferInstance,inferInstance,ff,fq,s,n,
    Nat.le_succ _,Nat.succ_pos _,net J a p.proper,⟨realize p h⟩⟩

theorem makeBoard {W : Type} [Fintype W] [Nonempty W] (J : SimpleGraph W)
    (odd : Wide.OddFree J) :
    ∃ (Z U R : Type) (_ : Fintype Z) (_ : Fintype U) (_ : Fintype R)
      (s : ℕ) (_ : Nonempty R), Fintype.card R ≤ s ∧ 0 < s ∧
      ∃ A : SimpleGraph (Arena.Row W Z U s), Nonempty (Arena.Board J A R) := by
  obtain ⟨Z,U,F,Q,fz,fu,ff,fq,s,n,bd,ps,A,⟨d⟩⟩ := makeWiring J odd
  exact ⟨Z,U,Circuit.Name F Q,fz,fu,inferInstance,s,⟨.hi⟩,bd,ps,A,⟨d.assemble⟩⟩

theorem first (C : ℕ) (D E : Type) [Fintype D] [Fintype E] :
    ∃ (V R T P : Type) (_ : Fintype V) (_ : Fintype R) (_ : Fintype T) (_ : Fintype P),
      Nonempty R ∧ Nonempty T ∧ Nonempty P ∧
      C * (Fintype.card R + Fintype.card T + 1) ≤ Fintype.card P ∧
      ∃ G : SimpleGraph V, Spec G R T ∧ ¬ Paint G (D × P × E) Set.univ := by
  let m := (30 * C + 1) * Fintype.card D * Fintype.card E + 1
  obtain ⟨W,fw,J,odd,hard⟩ := Wide.hard m
  have nw : Nonempty W := by
    by_contra h
    let _ : IsEmpty W := not_nonempty_iff.mp h
    exact hard Unit 1 (by decide) (by simp [m])
      ⟨fun _ => ∅,fun x => isEmptyElim x,fun x => isEmptyElim x⟩
  obtain ⟨Z,U,R,fz,fu,fr,s,nr,small,hs,A,⟨d⟩⟩ := makeBoard J odd
  let P := Fin ((30 * C + 1) * s)
  have np : Nonempty P := Fin.pos_iff_nonempty.mp (by positivity)
  refine ⟨Arena.Row W Z U s,R,Test.Pal (2*s),P,inferInstance,fr,inferInstance,
    inferInstance,nr,inferInstance,np,?_,A,Arena.spec odd d,?_⟩
  · simp only [Test.Pal, Test.X, Test.Y, Fintype.card_sum, Fintype.card_fin,P]
    nlinarith [Nat.mul_le_mul_left C small]
  intro hp
  obtain ⟨f⟩ := Wide.extract d.shape.cloud hp
  exact hard (D × P × E) s hs (by
    simp only [m,P,Fintype.card_prod,Fintype.card_fin]
    nlinarith) f

/- Lower bound for the product. Adjacent rows are compatible across H.
A trigger in one row forces successively a colour, the beta colours and
then only ink on a clique. A repeated ink on this clique gives a proper
colour for each row reached in three steps. -/

structure Bank (H : SimpleGraph W) (K R T : Type) where
  L : W → Set K
  B : R → Option T → W
  beta : Option T → K
  ink : T ↪ K
  clique : ∀ a ⦃j j'⦄, j ≠ j' → H.Adj (B a j) (B a j')
  allowed : ∀ a j ⦃k⦄, k ∈ L (B a j) → k = beta j ∨ k ∈ Set.range ink

def Trigger (b : Bank H K R T) (f : W → K) (a : R) : Prop :=
  ∃ (P : W) (c : K) (Q : Option T → W),
    (∀ k ∈ b.L P, k = c ∨ ∃ w, H.Adj w P ∧ f w = k) ∧
    ∀ j, H.Adj P (Q j) ∧ H.Adj (Q j) (b.B a j) ∧
      ∀ k ∈ b.L (Q j), k = c ∨ k = b.beta j

def Selects (b : Bank H K R T) : Prop :=
  ∀ f g : W → K, InList b.L f → InList b.L g → Across H f g →
    ∃ a, Trigger b f a

theorem propagate (b : Bank H K R T) (f : V → W → K)
    (valid : ∀ x, InList b.L (f x)) (edge : ∀ ⦃x y⦄, G.Adj x y → Across H (f x) (f y))
    {x y z u : V} (e : G.Adj x y) (e' : G.Adj y z) (e'' : G.Adj z u)
    {a : R} (h : Trigger b (f x) a) (j : Option T) : f u (b.B a j) ∈ Set.range b.ink := by
  obtain ⟨P,c,Q,force,wire⟩ := h
  have one : f y P = c := by
    rcases force _ (valid y P) with eq | ⟨w,hw,eq⟩
    · exact eq
    · exact (edge e hw eq).elim
  obtain ⟨hp,hq,allow⟩ := wire j
  have two : f z (Q j) = b.beta j :=
    (allow _ (valid z _)).resolve_left fun eq => edge e' hp (one.trans eq.symm)
  exact (b.allowed a j (valid u _)).resolve_left fun eq => edge e'' hq (two.trans eq.symm)

theorem repeatPaint [Fintype T] [Nonempty T] (b : Bank H K R T) (f : V → W → K)
    (edge : ∀ ⦃x y⦄, G.Adj x y → Across H (f x) (f y))
    (a : R) (s : Set V) (uses : ∀ x ∈ s, ∀ j, f x (b.B a j) ∈ Set.range b.ink) :
    Paint G T s := by
  classical
  have rep (x : s) : ∃ t : T, ∃ j l, j ≠ l ∧
      f x.val (b.B a j) = b.ink t ∧ f x.val (b.B a l) = b.ink t := by
    choose g hg using uses x.val x.property
    obtain ⟨j,l,hne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
    exact ⟨g j,j,l,hne,(hg j).symm,(hg l).symm.trans (congrArg b.ink eq.symm)⟩
  choose t j l diff left right using rep
  let t0 : T := Classical.arbitrary T
  refine ⟨fun x => if h : x ∈ s then t ⟨x,h⟩ else t0, ?_⟩
  intro x y hx hy e eq
  simp only [dif_pos hx, dif_pos hy] at eq
  let X : s := ⟨x,hx⟩
  let Y : s := ⟨y,hy⟩
  have hcol := (congrArg b.ink eq).trans (left Y).symm
  by_cases h : j X = j Y
  · exact edge e (b.clique a (show l X ≠ j Y by rw [← h]; exact (diff X).symm))
      ((right X).trans hcol)
  · exact edge e (b.clique a h) ((left X).trans hcol)

theorem lower [Fintype T] [Nonempty T] (sp : Spec G R T) (b : Bank H K R T)
    (choice : Selects b) (f : V → W → K) (valid : ∀ x, InList b.L (f x))
    (edge : ∀ ⦃x y⦄, G.Adj x y → Across H (f x) (f y)) : False := by
  have step (x : V) : ∃ a, Trigger b (f x) a := by
    obtain ⟨y,e⟩ := hasNbr sp.conn sp.large x
    exact choice _ _ (valid x) (valid y) (edge e)
  choose p hp using step
  apply sp.impossible
  refine ⟨p, fun a => repeatPaint b f edge a _ ?_⟩
  rintro u ⟨z,⟨y,⟨⟨x,hx,e⟩,_⟩,e'⟩,e''⟩ j
  change p x = a at hx
  subst a
  exact propagate b f valid edge e e' e'' (hp x) j

/- For a deletion the roles implement the reverse translation. Links
describe the edges allowed by the two palettes, including occupations
that are mutually exclusive by the successive neighbourhood conditions. -/

inductive Role (K R T : Type) where
  | fixed (c : K)
  | signal
  | first (a : R)
  | second (a : R) (j : Option T)
  | last (a : R) (j : Option T)
  deriving Fintype

structure Names (K R T : Type) where
  off : R ↪ K
  onC : R → K
  beta : Option T ↪ K
  ink : T ↪ K
  os : ∀ a b, off a ≠ onC b
  ob : ∀ a j, off a ≠ beta j
  fb : ∀ a j, onC a ≠ beta j
  fi : ∀ a t, onC a ≠ ink t
  bi : ∀ j t, beta j ≠ ink t

namespace Names

variable (n : Names K R T)

def pool : Role K R T → Set K
  | .fixed c => {c}
  | .signal => Set.range n.off
  | .first a => {n.off a, n.onC a}
  | .second a j => {n.onC a, n.beta j}
  | .last _ j => insert (n.beta j) (Set.range n.ink)

inductive Link : Role K R T → Role K R T → Prop where
  | sep {x y} : Disjoint (n.pool x) (n.pool y) → Link x y
  | start (a : R) : Link .signal (.first a)
  | mid (a : R) (j : Option T) : Link (.first a) (.second a j)
  | stop (a : R) (j : Option T) : Link (.second a j) (.last a j)
  | endPair (a : R) {j j' : Option T} : j ≠ j' → Link (.last a j) (.last a j')

end Names

structure Layout (H : SimpleGraph W) (K R T : Type) (z : W) where
  names : Names K R T
  role : W → Role K R T
  index : R
  target : ∀ w, role w = .first index → w = z
  links : ∀ ⦃w u⦄, H.Adj w u → names.Link (role w) (role u) ∨ names.Link (role u) (role w)

namespace Layout

variable {z : W} (d : Layout H K R T z) (G : SimpleGraph V) (v : V) (p : V → R)

def one (a : R) : Set V := Near G {x | p x = a} \ {x | a = d.index ∧ x = v}
def two (a : R) : Set V := Near G (d.one G v p a)
def three (a : R) : Set V := Near G (d.two G v p a)

open Classical in
def color (t : R → V → T) (x : V) : Role K R T → K
  | .fixed k => k
  | .signal => d.names.off (p x)
  | .first a => if x ∈ d.one G v p a then d.names.onC a else d.names.off a
  | .second a j => if x ∈ d.two G v p a then d.names.beta j else d.names.onC a
  | .last a j => if x ∈ d.three G v p a then d.names.ink (t a x) else d.names.beta j

variable (t : R → V → T)

theorem mem (x : V) (r : Role K R T) : d.color G v p t x r ∈ d.names.pool r := by
  cases r with
  | fixed k => exact rfl
  | signal => exact ⟨p x,rfl⟩
  | first a => simp only [color, Names.pool]; split <;> simp
  | second a j => simp only [color, Names.pool]; split <;> simp
  | last a j =>
    simp only [color, Names.pool]
    split
    · exact Or.inr ⟨_,rfl⟩
    · exact Or.inl rfl

theorem proper (ht : ∀ a, Good G (t a) (d.three G v p a))
    {x y : V} (e : G.Adj x y) {r s : Role K R T} (h : d.names.Link r s)
    (hy : s = .first d.index → y ≠ v) :
    d.color G v p t x r ≠ d.color G v p t y s := by
  cases h with
  | sep h =>
    intro he
    exact Set.disjoint_left.mp h (d.mem G v p t x _) (he.symm ▸ d.mem G v p t y _)
  | start a =>
    simp only [color]
    split
    · exact d.names.os _ _
    next hn =>
      intro he
      have eq : p x = a := d.names.off.injective he
      exact hn ⟨⟨x,eq,e⟩,fun h => hy (congrArg Role.first h.1) h.2⟩
  | mid a j =>
    simp only [color]
    split
    next hx =>
      rw [if_pos (show y ∈ d.two G v p a from ⟨x,hx,e⟩)]
      exact d.names.fb _ _
    split
    · exact d.names.ob _ _
    · exact d.names.os _ _
  | stop a j =>
    simp only [color]
    split
    next hx =>
      rw [if_pos (show y ∈ d.three G v p a from ⟨x,hx,e⟩)]
      exact d.names.bi _ _
    split
    · exact d.names.fi _ _
    · exact d.names.fb _ _
  | endPair a hne =>
    simp only [color]
    split
    next hx =>
      split
      next hy' => exact fun he => ht a hx hy' e (d.names.ink.injective he)
      · exact (d.names.bi _ _).symm
    split
    · exact d.names.bi _ _
    · exact fun he => hne (d.names.beta.injective he)

include d in
theorem deletion (sp : Spec G R T) :
    Paint (tensorProd G H) K {(v,z)}ᶜ := by
  obtain ⟨p',hp⟩ := sp.repair v d.index
  have h : ∀ a, Paint G T (d.three G v p' a) := hp
  unfold Paint at h
  choose t' ht using h
  refine ⟨fun x => d.color G v p' t' x.1 (d.role x.2), ?_⟩
  rintro ⟨x,w⟩ ⟨y,u⟩ hx hy ⟨e,e'⟩
  rcases d.links e' with l | l
  · exact d.proper G v p' t' ht e l fun hu eq => hy (Prod.ext eq (d.target u hu))
  · exact (d.proper G v p' t' ht e.symm l fun hw eq => hx (Prod.ext eq (d.target w hw))).symm

end Layout

/- The frame turns arbitrary product colourings into list colourings.
If every row had a conflict, its location type and colour would colour G.
Normalize a conflict-free row using repeated patterns, then propagate
the lists and the bound of one exceptional mode per block along walks. -/

namespace Lock

open Classical

abbrev D := Fin 3 × Fin 3 × Fin 10
abbrev Hue := Bool × D
abbrev Alt := Fin 3 ↪ D
abbrev Pos := Hue × Alt

def line (i : Fin 3) : Alt :=
  ⟨fun j => (i,j,0), fun _ _ he => congrArg (fun d => d.2.1) he⟩

def swapTo (x : Pos) (j : Fin 3) : Hue := (!x.1.1, x.2 j)

def Accept (x : Pos) (c : Hue) : Prop := c = x.1 ∨ ∃ j, c = swapTo x j

def Inside (x y : Pos) : Prop :=
  (∃ j, x.1 = swapTo y j) ∨ ∃ j, y.1 = swapTo x j

theorem avoid (d : D) : ∃ u : Alt, ∀ j, d ≠ u j := by
  refine ⟨line (if d.1 = 0 then 1 else 0), fun j he => ?_⟩
  have h := congrArg Prod.fst he
  change d.1 = if d.1 = 0 then 1 else 0 at h
  split at h <;> simp_all

variable {I P : Type}

def Clash (a b : I × Pos) : Prop :=
  if _ : a.1 = b.1 then Inside a.2 b.2 else a.2.1 ≠ b.2.1 ∧ ¬ Inside a.2 b.2

structure Frame (H : SimpleGraph W) (P I : Type) where
  A : P → (I × Pos) → W
  join : ∀ ⦃p q⦄, p ≠ q → ∀ a b, H.Adj (A p a) (A q b)
  within : ∀ p ⦃a b⦄, Clash a b → H.Adj (A p a) (A p b)

abbrev Flag (I : Type) := Option ((I × Pos) × (I × Pos))

def Flaw (F : Frame H P I) (f : W → K) (k : K) : Flag I → Prop
  | none => ∃ p q, p ≠ q ∧ ∃ a b, f (F.A p a) = k ∧ f (F.A q b) = k
  | some (a,b) => Clash a b ∧ ∃ p, f (F.A p a) = k ∧ f (F.A p b) = k

def Sound (F : Frame H P I) (f : W → K) : Prop :=
  ∀ ⦃p q a b⦄, f (F.A p a) = f (F.A q b) → p = q ∧ ¬ Clash a b

theorem detect (F : Frame H P I) (f : W → K) (bad : ¬ Sound F f) :
    ∃ z : Flag I × K, Flaw F f z.2 z.1 := by
  unfold Sound at bad
  push Not at bad
  obtain ⟨p,q,a,b,he,h⟩ := bad
  by_cases hp : p = q
  · subst q
    exact ⟨(some (a,b),_),h rfl,p,rfl,he.symm⟩
  · exact ⟨(none,_),p,q,hp,a,b,rfl,he.symm⟩

theorem correctRow (F : Frame H P I) (f : V → W → K)
    (big : ¬ Paint G (Flag I × K) Set.univ)
    (e : ∀ ⦃x y⦄, G.Adj x y → Across H (f x) (f y)) : ∃ x, Sound F (f x) := by
  by_contra! h
  choose z hz using fun x => detect F (f x) (h x)
  refine big ⟨z, ?_⟩
  intro x y _ _ hxy he
  have u := hz x
  have v := hz y
  rw [← he] at v
  cases h' : (z x).1 with
  | none =>
    rw [h'] at u v
    obtain ⟨p,q,hpq,a,b,ha,hb⟩ := u
    obtain ⟨r,_,_,c,_,hc,_⟩ := v
    by_cases hr : p = r
    · exact e hxy (F.join (hr ▸ hpq.symm : q ≠ r) b c) (hb.trans hc.symm)
    · exact e hxy (F.join hr a c) (ha.trans hc.symm)
  | some ab =>
    obtain ⟨a,b⟩ := ab
    rw [h'] at u v
    obtain ⟨hcl,p,ha,_⟩ := u
    obtain ⟨_,q,_,hb⟩ := v
    by_cases hp : p = q
    · subst q
      exact e hxy (F.within p hcl) (ha.trans hb.symm)
    · exact e hxy (F.join hp a b) (ha.trans hb.symm)

def Many [Fintype I] : Prop := Fintype.card (Pos → Hue) < Fintype.card I

theorem twins [Fintype I] (m : Many (I := I)) {F : Frame H P I} {f : W → K}
    (h : Sound F f) (p : P) (code : (I × Pos) → Hue)
    (hc : ∀ a b, code a = code b → f (F.A p a) = f (F.A p b)) :
    ∃ i j, i ≠ j ∧ (∀ x, f (F.A p (i,x)) = f (F.A p (j,x))) ∧
      ∀ x y, f (F.A p (i,x)) = f (F.A p (i,y)) → x.1 = y.1 := by
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i x => code (i,x)) m
  have same (x) := hc (i,x) (j,x) (congrFun eq x)
  refine ⟨i,j,ne,same,?_⟩
  intro x y he
  by_contra hne
  have hi : ¬ Inside x y := fun e => (h he).2 (by simpa [Clash] using e)
  exact (h (he.trans (same y))).2 (by simp [Clash, ne, hne, hi])

theorem ample [Fintype I] [Fintype K] (m : Many (I := I)) {F : Frame H P I} {f : W → K}
    (h : Sound F f) (p : P) : ∃ g : Hue → I × Pos,
      Function.Injective (fun c => f (F.A p (g c))) := by
  classical
  let r := fun a => f (F.A p a)
  let S := Set.range r
  let u : (I × Pos) → S := fun a => ⟨r a,a,rfl⟩
  rcases le_total (Fintype.card S) (Fintype.card Hue) with hl | hl
  · obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le hl
    obtain ⟨i,_,_,_,sep⟩ := twins m h p (fun a => em (u a))
      (fun a b e => congrArg Subtype.val (em.injective e))
    exact ⟨fun c => (i,c,line 0), fun _ _ e => sep _ _ e⟩
  · obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le hl
    choose g hg using fun c => (em c).property
    refine ⟨g, fun x y e => em.injective (Subtype.ext ?_)⟩
    exact (hg x).symm.trans (e.trans (hg y))

theorem normalize [Fintype I] [Fintype P] (m : Many (I := I))
    {F : Frame H P I} {f : W → P × Hue} (h : Sound F f) :
    ∃ σ : P × Hue ≃ P × Hue, ∀ p, ∃ i j, i ≠ j ∧ ∀ x,
      σ (f (F.A p (i,x))) = (p,x.1) ∧ σ (f (F.A p (j,x))) = (p,x.1) := by
  choose g hg using ample m h
  let enc : P × Hue → P × Hue := fun a => f (F.A a.1 (g a.1 a.2))
  have inj : Function.Injective enc := by
    rintro ⟨p,c⟩ ⟨q,d⟩ eq
    have hp : p = q := (h eq).1
    subst q
    exact Prod.ext rfl (hg p eq)
  let e := Equiv.ofBijective enc ⟨inj,Finite.surjective_of_injective inj⟩
  have tag (p : P) (a) : (e.symm (f (F.A p a))).1 = p :=
    (h (show enc (e.symm (f (F.A p a))) = f (F.A p a) from e.apply_symm_apply _)).1
  have code (p : P) : ∃ i j, i ≠ j ∧ (∀ x, f (F.A p (i,x)) = f (F.A p (j,x))) ∧
      ∀ x y, f (F.A p (i,x)) = f (F.A p (i,y)) → x.1 = y.1 := by
    exact twins m h p (fun a => (e.symm (f (F.A p a))).2)
      (fun a b he => e.symm.injective (Prod.ext ((tag p a).trans (tag p b).symm) he))
  choose i j ne same sep using code
  let norm : P × Hue → P × Hue := fun a => f (F.A a.1 (i a.1,a.2,line 0))
  have hi : Function.Injective norm := by
    rintro ⟨p,c⟩ ⟨q,d⟩ eq
    have hp : p = q := (h eq).1
    subst q
    exact Prod.ext rfl (sep p (c,line 0) (d,line 0) eq)
  let σ := Equiv.ofBijective norm ⟨hi,Finite.surjective_of_injective hi⟩
  refine ⟨σ.symm, fun p => ⟨i p,j p,ne p,fun x => ?_⟩⟩
  rw [← same p x]
  suffices he : σ.symm (f (F.A p (i p,x))) = (p,x.1) from ⟨he,he⟩
  obtain ⟨⟨q,d⟩,eq⟩ := σ.surjective (f (F.A p (i p,x)))
  have hp : q = p := (h eq).1
  subst q
  have hc : d = x.1 := sep p (d,line 0) x eq
  rw [← eq, Equiv.symm_apply_apply, hc]

variable (F : Frame H P I)

def Sync (f g : W → P × Hue) : Prop :=
  ∀ ⦃p q a b⦄, f (F.A p a) = g (F.A q b) → p = q ∧ ¬ Clash a b

def Legal (f : W → P × Hue) : Prop :=
  ∀ p i x, f (F.A p (i,x)) = (p,x.1) ∨ ∃ l, f (F.A p (i,x)) = (p,swapTo x l)

def Fixed (f : W → P × Hue) (p : P) (i : I) : Prop :=
  ∀ x, f (F.A p (i,x)) = (p,x.1)

theorem lists {f g : W → P × Hue} (s : Sync F f g)
    (rich : ∀ p i, ∃ j, i ≠ j ∧ Fixed F g p j) : Legal F f := by
  intro p i x
  obtain ⟨q,c,eq⟩ : ∃ q c, f (F.A p (i,x)) = (q,c) := ⟨_,_,rfl⟩
  obtain ⟨j,ne,ok⟩ := rich q i
  obtain ⟨u,hu⟩ := avoid x.1.2
  obtain ⟨hp,hcl⟩ := s (eq.trans (ok (c,u)).symm)
  subst q
  by_cases he : c = x.1
  · exact Or.inl (by rw [eq,he])
  have hx : Inside x (c,u) := by
    by_contra hno
    exact hcl (by simp [Clash, ne, Ne.symm he, hno])
  rcases hx with ⟨l,hl⟩ | ⟨l,hl⟩
  · exact (hu l (congrArg Prod.snd hl)).elim
  exact Or.inr ⟨l, by rw [eq]; exact congrArg (Prod.mk p) hl⟩

def Displaced (f : W → P × Hue) (p : P) (i : I) (c : Hue) : Prop :=
  ∀ u, f (F.A p (i,c,u)) ≠ (p,c)

theorem displace {f g : W → P × Hue} (s : Sync F f g)
    {p : P} {i : I} {x : Pos} {l : Fin 3} (h : f (F.A p (i,x)) = (p,swapTo x l)) :
    Displaced F g p i (swapTo x l) := by
  intro u he
  apply (s (h.trans he.symm)).2
  simp only [Clash, dite_true]
  exact Or.inr ⟨l,rfl⟩

theorem outColor {f : W → P × Hue} (l : Legal F f) {p : P} {i : I} {c : Hue}
    (h : Displaced F f p i c) (u : Alt) :
    ∃ t, f (F.A p (i,c,u)) = (p,!c.1,u t) :=
  (l p i (c,u)).resolve_left (h u)

theorem spread {f : W → P × Hue} (s : Sync F f f) (l : Legal F f)
    {p : P} {i : I} {c : Hue} (h : Displaced F f p i c) (u : Alt) :
    ∃ t, Displaced F f p i (!c.1,u t) := by
  obtain ⟨t,ht⟩ := outColor F l h u
  exact ⟨t,displace F s (x := (c,u)) (l := t) ht⟩

theorem intersect {f : W → P × Hue} (s : Sync F f f) (l : Legal F f)
    {p : P} {i j : I} (ne : i ≠ j) {b : Bool} {c d : D} (cd : c ≠ d)
    (hc : Displaced F f p i (b,c)) (hd : Displaced F f p j (b,d)) : False := by
  choose t ht using fun k => outColor F l hc (line k)
  let u : Alt := ⟨fun k => line k (t k), fun _ _ h => congrArg Prod.fst h⟩
  obtain ⟨k,hk⟩ := outColor F l hd u
  have he : f (F.A p (i,(b,c),line k)) = f (F.A p (j,(b,d),u)) :=
    (ht k).trans hk.symm
  apply (s he).2
  simp [Clash,ne,Inside,swapTo,cd]

theorem paired {f : W → P × Hue} (s : Sync F f f) (l : Legal F f)
    {p : P} {i j : I} (ne : i ≠ j) {b : Bool} {c d : D}
    (hc : Displaced F f p i (b,c)) (hd : Displaced F f p j (b,d)) : False := by
  obtain ⟨t,ht⟩ := spread F s l hc (line 0)
  obtain ⟨u,hu⟩ := avoid (line 0 t)
  obtain ⟨t',ht'⟩ := spread F s l hd u
  exact intersect F s l ne (hu t') ht ht'

theorem unique {f : W → P × Hue} (s : Sync F f f) (l : Legal F f)
    {p : P} {i j : I} (hi : ¬ Fixed F f p i) (hj : ¬ Fixed F f p j) : i = j := by
  have dev (k : I) (hk : ¬ Fixed F f p k) : ∃ c, Displaced F f p k c := by
    obtain ⟨x,hx⟩ := not_forall.mp hk
    obtain ⟨a,ha⟩ := (l p k x).resolve_left hx
    exact ⟨_,displace F s ha⟩
  obtain ⟨⟨b,c⟩,hc⟩ := dev i hi
  obtain ⟨⟨b',d⟩,hd⟩ := dev j hj
  by_contra ne
  by_cases he : b = b'
  · subst b'
    exact paired F s l ne hc hd
  have he' : (!b) = b' := by cases b <;> cases b' <;> simp_all
  obtain ⟨t,ht⟩ := spread F s l hc (line 0)
  change Displaced F f p i (!b,line 0 t) at ht
  rw [he'] at ht
  exact paired F s l ne ht hd

def Steady (f : W → P × Hue) (bad : P → I) : Prop :=
  Legal F f ∧ ∀ p i, i ≠ bad p → Fixed F f p i

def Spare (I : Type) : Prop := ∀ i j : I, ∃ k, i ≠ k ∧ k ≠ j

theorem pass {f g : W → P × Hue} {bad : P → I}
    (room : Spare I) (s : Sync F f g) (h : Steady F g bad) : Steady F f bad := by
  have l : Legal F f := by
    apply lists F s
    intro p i
    obtain ⟨j,ne,ne'⟩ := room i (bad p)
    exact ⟨j,ne,h.2 p j ne'⟩
  refine ⟨l,fun p i hi x => ?_⟩
  rcases l p i x with d | ⟨a,ha⟩
  · exact d
  exact (displace F s ha (line 0) (h.2 p i hi _)).elim

theorem along {f : V → W → P × Hue} {bad : P → I}
    (room : Spare I) (s : ∀ ⦃x y⦄, G.Adj x y → Sync F (f x) (f y))
    {x y : V} (path : G.Walk x y) (h : Steady F (f y) bad) : Steady F (f x) bad := by
  induction path with
  | nil => exact h
  | cons e _ ih => exact pass F room (s e) (ih h)

theorem uniform [Fintype P] [Fintype I] [Nonempty I] (room : Spare I)
    (m : Many (I := I)) (conn : G.Connected)
    (big : ¬ Paint G (Flag I × (P × Hue)) Set.univ)
    (f : V → W → P × Hue) (edge : ∀ ⦃x y⦄, G.Adj x y → Across H (f x) (f y)) :
    ∃ (g : V → W → P × Hue) (bad : P → I),
      (∀ ⦃x y⦄, G.Adj x y → Across H (g x) (g y)) ∧ ∀ x, Steady F (g x) bad := by
  obtain ⟨r,hr⟩ := correctRow F f big edge
  obtain ⟨σ,hσ⟩ := normalize m hr
  let g : V → W → P × Hue := fun x w => σ (f x w)
  have s : Sync F (g r) (g r) := fun _ _ _ _ e => hr (σ.injective e)
  have l : Legal F (g r) := by
    apply lists F s
    intro p t
    obtain ⟨i,j,ne,h⟩ := hσ p
    by_cases hi : t = i
    · subst t
      exact ⟨j,ne,fun x => (h x).2⟩
    exact ⟨i,hi,fun x => (h x).1⟩
  have exc (p) : ∃ j, ∀ i, i ≠ j → Fixed F (g r) p i := by
    by_cases he : ∃ j, ¬ Fixed F (g r) p j
    · obtain ⟨j,hj⟩ := he
      exact ⟨j,fun i hne => Classical.byContradiction fun hi => hne (unique F s l hi hj)⟩
    exact ⟨Classical.arbitrary I,fun i _ => Classical.byContradiction fun hi => he ⟨i,hi⟩⟩
  choose bad hb using exc
  have e : ∀ ⦃x y⦄, G.Adj x y → Across H (g x) (g y) :=
    fun _ _ h _ _ hw eq => edge h hw (σ.injective eq)
  have sc : ∀ ⦃x y⦄, G.Adj x y → Sync F (g x) (g y) := by
    intro x y h p q a b eq
    have hp : p = q := Classical.byContradiction fun hn => e h (F.join hn a b) eq
    subst q
    exact ⟨rfl,fun cl => e h (F.within p cl) eq⟩
  refine ⟨g,bad,e,fun x => ?_⟩
  obtain ⟨walk⟩ := conn.preconnected x r
  exact along F room sc walk ⟨l,hb⟩

inductive Banned (bad : P → I) : W → P × Hue → Prop where
  | listed {p i x k} :
      (∀ c, Accept x c → k ≠ (p,c)) → Banned bad (F.A p (i,x)) k
  | fixed {p i x k} : i ≠ bad p → k ≠ (p,x.1) → Banned bad (F.A p (i,x)) k
  | block {v w k} : H.Adj v w → (∀ c, c ≠ k → Banned bad w c) → Banned bad v k

theorem banned {bad : P → I} {f g : W → P × Hue} {v : W} {k : P × Hue}
    (e : Across H f g) (a : Steady F f bad) (b : Steady F g bad)
    (no : Banned F bad v k) : f v ≠ k := by
  induction no generalizing f g with
  | @listed p i x k h =>
    intro eq
    rcases a.1 p i x with he | ⟨l,he⟩
    · exact h _ (Or.inl rfl) (eq.symm.trans he)
    · exact h _ (Or.inr ⟨l,rfl⟩) (eq.symm.trans he)
  | fixed h ne => exact fun eq => ne (eq.symm.trans (a.2 _ _ h _))
  | @block v w k h _ ih =>
    intro he
    have hn : g w ≠ k := fun hw => e h (he.trans hw.symm)
    exact ih _ hn e.flip b a rfl

def Network (R T : Type) : Prop :=
  (∀ bad : P → I, ∃ b : Bank H (P × Hue) R T, Selects b ∧
    ∀ w k, k ∉ b.L w → Banned F bad w k) ∧
  ∀ z, Nonempty (Layout H (P × Hue) R T z)

theorem compiled [Fintype P] [Fintype I] [Nonempty I] [Fintype T] [Nonempty T]
    (room : Spare I) (m : Many (I := I)) (sp : Spec G R T)
    (big : ¬ Paint G (Flag I × (P × Hue)) Set.univ)
    (net : Network F R T) : Works G H (P × Hue) := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨f,bad,e,steady⟩ := uniform F room m sp.conn big (fun x w => c (x,w))
      (fun _ _ h _ _ l => hc (Set.mem_univ _) (Set.mem_univ _) ⟨h,l⟩)
    obtain ⟨b,sel,hb⟩ := net.1 bad
    refine lower sp b sel f (fun x w => ?_) e
    obtain ⟨y,hxy⟩ := hasNbr sp.conn sp.large x
    exact Classical.byContradiction fun hn => banned F (e hxy) (steady x) (steady y) (hb w _ hn) rfl
  · rintro ⟨x,w⟩
    obtain ⟨d⟩ := net.2 w
    exact d.deletion G x sp

end Lock

/- Build H by assigning roles for every possible deleted column z.
Keep an edge exactly when the roles support it for every z. This gives
all deletion layouts immediately. The rest of the construction verifies
that the edges retained suffice for the lower bound. -/

namespace Factory

open Classical Lock

variable {P I : Type}

structure ShowPlan (W K R T : Type) where
  index : R
  names : W → Names K R T
  role : W → W → Role K R T
  unique : ∀ z w, role z w = .first index → w = z

def Supports (n : Names K R T) (x y : Role K R T) : Prop :=
  n.Link x y ∨ n.Link y x

theorem Supports.symm {n : Names K R T} {x y} (h : Supports n x y) : Supports n y x := Or.symm h

theorem apart {n : Names K R T} {x y} (h : ∀ k ∈ n.pool x, k ∉ n.pool y) :
    Supports n x y := Or.inl (.sep (Set.disjoint_left.mpr fun _ => h _))

theorem noSelf (n : Names K R T) (i : R) {x} (h : n.Link x x) : False := by
  cases h with
  | sep d =>
    have h : ∃ k, k ∈ n.pool x := by
      cases x with
      | fixed k => exact ⟨k,rfl⟩
      | signal => exact ⟨_,i,rfl⟩
      | first a => exact ⟨_,Or.inl rfl⟩
      | second a j => exact ⟨_,Or.inl rfl⟩
      | last a j => exact ⟨_,Or.inl rfl⟩
    obtain ⟨_,h⟩ := h
    exact Set.disjoint_left.mp d h h
  | endPair _ ne => exact ne rfl

variable (d : ShowPlan W K R T)

def play : SimpleGraph W where
  Adj v w := ∀ z, Supports (d.names z) (d.role z v) (d.role z w)
  symm := ⟨fun _ _ e z => (e z).symm⟩
  loopless := ⟨fun v e => (e v).elim (noSelf _ d.index) (noSelf _ d.index)⟩

def colors (z v : W) : Set K := (d.names z).pool (d.role z v)

theorem plays {v w : W} (h : ∀ z k, k ∈ colors d z v → k ∉ colors d z w) :
    (play d).Adj v w := fun z => apart (h z)

def layout (z : W) : Layout (play d) K R T z where
  names := d.names z
  role := d.role z
  index := d.index
  target := d.unique z
  links := fun _ _ e => e z

variable {d} {c : ShowPlan W (P × Hue) R T}

def Has (c : ShowPlan W (P × Hue) R T) (v : W) (L : Set (P × Hue)) : Prop :=
  ∀ z, colors c z v ⊆ L

def Narrow (L : Set (P × Hue)) : Prop :=
  ∀ p h, ∃ u : Alt, ∀ j, (p,h,u j) ∉ L

def Switched (i : I) (p : P) (x : I × Pos) (k : P × Hue) : Prop :=
  if x.1 = i then ∃ j, k = (p, swapTo x.2 j) else k = (p,x.2.1)

theorem permitted {i : I} {p : P} {x : I × Pos} {k : P × Hue} (h : Switched i p x k) :
    k.1 = p ∧ Accept x.2 k.2 := by
  unfold Switched at h
  split at h
  · obtain ⟨l,rfl⟩ := h
    exact ⟨rfl,Or.inr ⟨l,rfl⟩⟩
  · subst k; exact ⟨rfl,Or.inl rfl⟩

theorem switchSafe {i : I} {p : P} {x y : I × Pos} {k : P × Hue}
    (h : Clash x y) (a : Switched i p x k) (b : Switched i p y k) : False := by
  by_cases he : x.1 = y.1
  · simp only [Clash,dif_pos he] at h
    have different : x.2.1.1 ≠ y.2.1.1 := by
      rcases h with ⟨j,hj⟩|⟨j,hj⟩ <;> simp [hj,swapTo]
    unfold Switched at a b
    rw [he] at a
    split_ifs at a b
    · obtain ⟨j,rfl⟩ := a
      obtain ⟨l,hl⟩ := b
      apply different
      simpa [swapTo] using congrArg Prod.fst (Prod.mk.inj hl).2
    · exact different (congrArg Prod.fst (Prod.mk.inj (a.symm.trans b)).2)
  simp only [Clash,dif_neg he] at h
  unfold Switched at a b
  split at a <;> split at b
  · exact he (by subst i; symm; assumption)
  · obtain ⟨l,hl⟩ := a
    exact h.2 (Or.inr ⟨l,(Prod.mk.inj (b.symm.trans hl)).2⟩)
  · obtain ⟨l,hl⟩ := b
    exact h.2 (Or.inl ⟨l,(Prod.mk.inj (a.symm.trans hl)).2⟩)
  · exact h.1 (Prod.mk.inj (a.symm.trans b)).2

structure Control (c : ShowPlan W (P × Hue) R T) (I : Type) where
  mode : W → I
  A : P → (I × Pos) → W
  ctrl : P
  spare : Spare I
  ok : ∀ z p x k, k ∈ colors c z (A p x) → Switched (mode z) p x k

variable (b : Control c I)

def frame : Frame (play c) P I where
  A := b.A
  join := fun _ _ ne x y => plays _ fun z k l r =>
    ne ((permitted (b.ok z _ x k l)).1.symm.trans (permitted (b.ok z _ y k r)).1)
  within := fun p x y h => plays _ fun z k l r =>
    switchSafe h (b.ok z p x k l) (b.ok z p y k r)

theorem ban {v : W} {L : Set (P × Hue)} (h : Has c v L) (small : Narrow L)
    (bad : P → I) {k : P × Hue} (no : k ∉ L) : Banned (frame b) bad v k := by
  obtain ⟨p,x⟩ := k
  obtain ⟨u,hu⟩ := small p (!x.1)
  obtain ⟨i,_,hne⟩ := b.spare (bad p) (bad p)
  refine Banned.block (w := b.A p (i,x,u)) ?_ (fun _ e => .fixed hne e)
  apply plays
  intro z k l r
  have ht := b.ok z p (i,x,u) k r
  unfold Switched at ht
  split at ht
  · obtain ⟨j,rfl⟩ := ht
    exact hu j (h z l)
  · subst k; exact no (h z l)

def Passive (b : Control c I) (i : I) (v : W) (k : P × Hue) : Prop :=
  ∃ y : W, (play c).Adj v y ∧
    ∃ L : Set (P × Hue), Has c y L ∧ Narrow L ∧
      ∀ u ∈ L, u ≠ k → ∃ x : Pos, u = (b.ctrl,x.1) ∧ (play c).Adj y (b.A b.ctrl (i,x))

theorem disabled {i : I} {v : W} {k : P × Hue} (hp : Passive b i v k)
    (bad : P → I) (ne : i ≠ bad b.ctrl) : Banned (frame b) bad v k := by
  obtain ⟨y,e,L,h,small,f⟩ := hp
  apply Banned.block e
  intro u nu
  by_cases hu : u ∈ L
  · obtain ⟨x,rfl,e'⟩ := f _ hu nu
    exact Banned.block e' (fun _ he => .fixed ne he)
  exact ban b h small bad hu

/- A narrow list can be enforced by the frame. In the mode selected
by the control block, guards exclude the additional colours needed
by the other modes. -/

def Enforced (b : Control c I) (i : I) (v : W) (L : Set (P × Hue)) : Prop :=
  ∃ M, Has c v M ∧ Narrow M ∧
    ∀ k ∈ M, k ∉ L → ∃ j, j ≠ i ∧ Passive b j v k

theorem enforce {i : I} {v : W} {L : Set (P × Hue)}
    (h : Enforced b i v L) (bad : P → I) (e : bad b.ctrl = i) :
    ∀ k, k ∉ L → Banned (frame b) bad v k := by
  obtain ⟨M,lo,narrow,p⟩ := h
  intro k hk
  by_cases hm : k ∈ M
  · obtain ⟨j,ne,hp⟩ := p k hm hk
    exact disabled b hp bad (by rw [e]; exact ne)
  exact ban b lo narrow bad hm

variable {b} {i : I}

def respects (b : Control c I) (i : I) (f : W → P × Hue) : Prop :=
  ∀ w L, Enforced b i w L → f w ∈ L

structure Pulse (W K : Type) where
  node : W
  color : K

def Drives (b : Control c I) (i : I) (p : Pulse W (P × Hue)) (x : W)
    (L : Set (P × Hue)) : Prop :=
  (play c).Adj p.node x ∧ Enforced b i x (insert p.color L)

abbrev Goes (f : W → K) (p : Pulse W K) := f p.node = p.color

theorem driven {f g : W → P × Hue} {p : Pulse W (P × Hue)} {x L}
    (hf : respects b i f) (e : Across (play c) g f) (onP : Goes g p)
    (h : Drives b i p x L) : f x ∈ L :=
  Or.resolve_left (hf x _ h.2) fun eq => e h.1 (onP.trans eq.symm)

def Switch (b : Control c I) (i : I) {α : Type} (p : α → Pulse W (P × Hue))
    (enabled : (W → P × Hue) → Prop) : Prop :=
  ∀ f g, respects b i f → respects b i g → Across (play c) f g → enabled g →
    ∃ j, Goes g (p j)

/- A chain forces a choice in a compatible pair of rows. The auxiliary
vertices connect consecutive gates using two colours. -/

structure Chain (b : Control c I) (i : I) (α : Type) where
  n : ℕ
  index : Fin n ≃ α
  gate : α → W
  aux : α → W
  pulse : α → Pulse W (P × Hue)
  lo : P × Hue
  hi : P × Hue
  go : P × Hue
  auxList : ∀ j, Enforced b i (aux j) {lo,hi}
  gateAux : ∀ j, (play c).Adj (gate j) (aux j)
  prev : ∀ j k, (index.symm j).val + 1 = (index.symm k).val →
    (play c).Adj (gate k) (aux j)
  emit : ∀ j, (play c).Adj (gate j) (pulse j).node
  options : ∀ j, Enforced b i (pulse j).node {go,(pulse j).color}

variable {α : Type}

def Chain.entry (ch : Chain b i α) (j : α) : Set (P × Hue) :=
  {k | k = ch.go ∨
    ((ch.index.symm j).val + 1 < ch.n ∧ k = ch.lo) ∨
    (0 < (ch.index.symm j).val ∧ k = ch.hi)}

theorem Chain.dispatch (ch : Chain b i α) (ha : Nonempty α) {enabled : (W → P × Hue) → Prop}
    (read : ∀ f g, respects b i f → respects b i g → Across (play c) f g →
      enabled g → ∀ j, f (ch.gate j) ∈ ch.entry j) :
    Switch b i ch.pulse enabled := by
  intro f g hf hg e enable
  have enough := read f g hf hg e enable
  by_contra! hn
  have ne (j : α) : f (ch.gate j) ≠ ch.go := by
    intro he
    apply hn j
    exact Or.resolve_left (hg _ _ (ch.options j)) fun eq => e (ch.emit j) (he.trans eq.symm)
  have run (m : ℕ) (hm : m < ch.n) :
      m+1 < ch.n ∧ f (ch.gate (ch.index ⟨m,hm⟩)) = ch.lo := by
    induction m with
    | zero =>
      have he := Or.resolve_left (enough (ch.index ⟨0,hm⟩)) (ne _)
      simpa using he
    | succ m ih =>
      have hl := (ih (by omega)).2
      let j := ch.index ⟨m,by omega⟩
      have high : g (ch.aux j) = ch.hi :=
        Or.resolve_left (hg _ _ (ch.auxList j)) fun eq => e (ch.gateAux j) (hl.trans eq.symm)
      let k := ch.index ⟨m+1,hm⟩
      have he := Or.resolve_left (enough k) (ne _)
      have hne : f (ch.gate k) ≠ ch.hi := fun eq =>
        e (ch.prev j k (by simp [j,k])) (eq.trans high.symm)
      simpa [k] using he.resolve_right (fun h => hne h.2)
  obtain ⟨a⟩ := ha
  have := (ch.index.symm a).isLt
  have := (run (ch.n-1) (by omega)).1
  omega

structure Final (b : Control c I) (i : I) where
  B : R → Option T → W
  beta : Option T → P × Hue
  ink : T ↪ P × Hue
  lastList : ∀ a j, Enforced b i (B a j) (insert (beta j) (Set.range ink))
  clique : ∀ a ⦃j l⦄, j ≠ l → (play c).Adj (B a j) (B a l)

def Tail (l : Final b i) (p : W) (a : R) (k : P × Hue) : Prop :=
  ∀ j, ∃ q, (play c).Adj p q ∧ (play c).Adj q (l.B a j) ∧
    Enforced b i q {k,l.beta j}

def CanFire (l : Final b i) (f : W → P × Hue) : Prop :=
  ∃ p a k, Tail l p a k ∧ ∃ M, Enforced b i p M ∧
    ∀ x ∈ M, x = k ∨ ∃ w, (play c).Adj w p ∧ f w = x

def Blocks (b : Control c I) (i : I) (p : Pulse W (P × Hue)) (v : W)
    (x : P × Hue) : Prop :=
  ∃ u, Drives b i p u {x} ∧ (play c).Adj u v

/- After a group is chosen, choose a row and a column independently.
At their intersection, blockers exclude all but the two required colours.
The ordinary indices have a direct path to the final clique. -/

structure Panel (l : Final b i) (p : Pulse W (P × Hue)) (α : Type) where
  row : α → Pulse W (P × Hue)
  col : α → Pulse W (P × Hue)
  rows : Switch b i row (fun g => Goes g p)
  cols : Switch b i col (fun g => Goes g p)
  first : α → α → W
  signal : W
  pass : R → P × Hue
  exc : P × Hue
  emit : Drives b i p signal (Set.range pass)
  far : ∀ a, a ≠ c.index → ∃ v k, (play c).Adj signal v ∧
    Enforced b i v {pass a,k} ∧ Tail l v a k
  close : ∀ j k, (play c).Adj signal (first j k) ∧ Tail l (first j k) c.index exc ∧
    ∃ M, Enforced b i (first j k) M ∧ ∀ x ∈ M, x = exc ∨ x = pass c.index ∨
      Blocks b i p (first j k) x ∨ Blocks b i (row j) (first j k) x ∨
        Blocks b i (col k) (first j k) x

theorem Panel.fire {l : Final b i} {p : Pulse W (P × Hue)}
    (s : Panel l p α) {f g} (hf : respects b i f) (hg : respects b i g)
    (e : Across (play c) f g) (en : Goes g p) : CanFire l f := by
  obtain ⟨a,he⟩ := driven hf e.flip en s.emit
  by_cases h : a = c.index
  · subst a
    obtain ⟨j,hj⟩ := s.rows f g hf hg e en
    obtain ⟨k,hk⟩ := s.cols f g hf hg e en
    obtain ⟨es,hp,M,hM,cover⟩ := s.close j k
    refine ⟨_,_,_,hp,M,hM,fun x hx => ?_⟩
    have get {q : Pulse W (P × Hue)} (onQ : Goes g q) (bl : Blocks b i q (s.first j k) x) :
        ∃ w, (play c).Adj w (s.first j k) ∧ f w = x := by
      obtain ⟨w,drive,hw⟩ := bl
      exact ⟨w,hw,driven hf e.flip onQ drive⟩
    rcases cover x hx with eq | eq | bl | bl | bl
    · exact Or.inl eq
    · exact Or.inr ⟨_,es,he.symm.trans eq.symm⟩
    · exact Or.inr (get en bl)
    · exact Or.inr (get hj bl)
    · exact Or.inr (get hk bl)
  obtain ⟨v,k,ev,hv,tail⟩ := s.far a h
  refine ⟨v,a,k,tail,_,hv,fun x hx => ?_⟩
  rcases hx with rfl|h'
  · exact Or.inr ⟨_,ev,he.symm⟩
  · exact Or.inl h'

def Runs (b : Control c I) (i : I) : Prop :=
  ∃ l : Final b i, ∃ (G A : Type) (p : G → Pulse W (P × Hue)),
    Switch b i p (fun _ => True) ∧ ∀ j, Nonempty (Panel l (p j) A)

theorem works (h : ∀ i, Runs b i) : Network (frame b) R T := by
  refine ⟨fun bad => ?_, fun z => ⟨layout c z⟩⟩
  let i := bad b.ctrl
  obtain ⟨l,G,A,p,sw,pan⟩ := h i
  let L (w : W) : Set (P × Hue) := {k | ¬ Banned (frame b) bad w k}
  have sub {v S} (he : Enforced b i v S) : L v ⊆ S :=
    fun _ hk => Classical.byContradiction fun no => hk (enforce b he bad rfl _ no)
  let bank : Bank (play c) (P × Hue) R T :=
    ⟨L,l.B,l.beta,l.ink,l.clique,fun a j _ h => sub (l.lastList a j) h⟩
  refine ⟨bank,?_,fun w k hn => Classical.byContradiction hn⟩
  intro f g hf hg e
  have f' : respects b i f := fun w _ l => sub l (hf w)
  have g' : respects b i g := fun w _ l => sub l (hg w)
  obtain ⟨j,hj⟩ := sw f g f' g' e trivial
  obtain ⟨s⟩ := pan j
  obtain ⟨v,a,k,t,M,hm,pin⟩ := s.fire f' g' e hj
  unfold Tail at t
  choose q hq using t
  exact ⟨a,v,k,q,fun x hx => pin x (sub hm hx),fun j =>
    ⟨(hq j).1,(hq j).2.1,fun _ h => sub (hq j).2.2 h⟩⟩

variable {Gx : Type} {n : ℕ}

abbrev Col (P : Type) := P × Hue
abbrev Resp (P R T : Type) := Role (Col P) R T

structure Addr (Gx : Type) (n : ℕ) where
  group : Gx
  xy : Bool → Fin n
  deriving Fintype

def Agree (j : Fin n) (p q : Addr Gx n) : Prop :=
  p.group = q.group ∧ ∀ d, ((p.xy d = j ↔ q.xy d = j) ∧
    ((p.xy d).val < j.val ↔ (q.xy d).val < j.val))

def Limited (f : Addr Gx n → K) : Prop :=
  ∃ j, ∀ p q, Agree j p q → f p = f q

def Light (core L : Set K) : Prop := ∃ k, L ⊆ insert k core

structure Palette (P R T Gx : Type) where
  core : Set (Col P)
  low : Col P
  high : Col P
  go : Col P
  dis : Gx → Col P
  names : Gx → Names (Col P) R T
  beta : Option T ↪ Col P
  ink : T ↪ Col P
  hiLo : high ≠ low
  goLo : go ≠ low
  goHi : go ≠ high
  dg : ∀ g, dis g ≠ go
  dl : ∀ g, dis g ≠ low
  dh : ∀ g, dis g ≠ high
  inside : low ∈ core ∧ high ∈ core ∧ go ∈ core ∧ ∀ g, dis g ∈ core
  bb : ∀ g, (names g).beta = beta
  ii : ∀ g, (names g).ink = ink
  bet : ∀ j, beta j ∈ core

/- Supply will realize the extra columns needed by the switches and
blockers. Its requirements for inactive modes ensure that the links in
the active mode really give edges of H. -/

structure Square (b : Control c I) (i : I) (Gx : Type) (n : ℕ) extends Palette P R T Gx where
  cells : Gx → (Bool → Fin n) → W
  point : W → Addr Gx n
  base : Final b i
  room : Nonempty (Fin n)
  group : Nonempty Gx
  labels : Gx → Set (Col P)
  given : ∀ g j, Enforced b i (cells g j) (labels g)
  ev : ∀ g, dis g ∉ labels g
  clean : ∀ g a, a ≠ c.index → (names g).off a ∉ labels g
  spareOff : ∀ g a, dis g ≠ (names g).off a
  work : ∀ g a, a ≠ c.index → (names g).off a ∈ core ∧ (names g).onC a ∈ core
  st : ∀ z, b.mode z = i → c.names z = names (point z).group
  mainLast : ∀ z, b.mode z = i → ∀ a j, c.role z (base.B a j) = .last a j
  inks : base.ink = ink
  betas : ∀ j, base.beta j = beta j
  legal : ∀ z, b.mode z = i → ∀ g j, colors c z (cells g j) ⊆ labels g
  target : ∀ z, b.mode z = i → ∀ g j, ((point z).group = g ∧ c.role z (cells g j) = .first c.index) ∨
    ((names g).onC c.index ∉ colors c z (cells g j) ∧
      ((point z).group = g → (names g).off c.index ∉ colors c z (cells g j)))
  noTest : ∀ z, b.mode z = i → ∀ g, (point z).group = g →
    ∀ j k, beta k ∉ colors c z (cells g j)
  deny : ∀ g j k, k ∈ labels g → k ≠ (names g).off c.index → k ≠ (names g).onC c.index →
    (∀ z, b.mode z = i → (point z).group = g → k ∉ colors c z (cells g j)) ∨
    ∃ d, ∀ z, b.mode z = i → (point z).group = g →
      (point z).xy d = j d → k ∉ colors c z (cells g j)

abbrev Class := Fin 6

structure Supply (s : Square b i Gx n) where
  sleep : Class → Set W
  internal : ∀ u v, u ≠ v → ∀ x ∈ sleep u, ∀ y ∈ sleep v, ∀ z, b.mode z ≠ i →
    Disjoint (colors c z x) (colors c z y)
  sink : ∀ u, ∀ x ∈ sleep u, ∀ a j z, b.mode z ≠ i →
    Disjoint (colors c z x) (colors c z (s.base.B a j))
  supply : ∀ (u : Class) (g : Gx) (L : Set (Col P)) (f : Addr Gx n → Resp P R T),
    Light s.core L → Limited f → (∀ p, (s.names p.group).pool (f p) ⊆ L) →
    (∀ p, f p ≠ .first c.index) →
    ∃ v ∈ sleep u, Enforced b i v L ∧
      (∀ z, b.mode z = i → c.role z v = f (s.point z)) ∧
      (∀ z, b.mode z ≠ i → ∀ j, Disjoint (colors c z v) (colors c z (s.cells g j)))

variable {s : Square b i Gx n} (o : Supply s)

def Fits (o : Supply s) (u : Class) (v : W) (f : Addr Gx n → Resp P R T) :=
  v ∈ o.sleep u ∧ ∀ z, b.mode z = i → c.role z v = f (s.point z)

def Rest (v : W) (s : Square b i Gx n) (g : Gx) :=
  ∀ z, b.mode z ≠ i → ∀ j, Disjoint (colors c z v) (colors c z (s.cells g j))

theorem supply {L : Set (Col P)} (u : Class) (g : Gx) (f : Addr Gx n → Resp P R T)
    (light : Light s.core L) (lim : Limited f) (good : ∀ p, (s.names p.group).pool (f p) ⊆ L)
    (never : ∀ p, f p ≠ .first c.index) :
    ∃ v, Fits o u v f ∧ Enforced b i v L ∧ Rest v s g := by
  obtain ⟨v,hv,he,hf,hr⟩ := o.supply u g L f light lim good never
  exact ⟨v,⟨hv,hf⟩,he,hr⟩

theorem fixed {L : Set (Col P)} (u : Class) (g : Gx) (f : Addr Gx n → Col P)
    (light : Light s.core L) (lim : Limited f) (good : ∀ p, f p ∈ L) :
    ∃ v, Fits o u v (fun p => .fixed (f p)) ∧ Enforced b i v L ∧ Rest v s g := by
  obtain ⟨j,hj⟩ := lim
  exact supply o u g _ light ⟨j, fun p q e => congrArg Role.fixed (hj p q e)⟩
    (fun p _ h => (show _ = f p from h).symm ▸ good p) (by simp)

variable {o}

theorem join {u v : Class} {x y f g} (a : Fits o u x f) (d : Fits o v y g)
    (ne : u ≠ v) (run : ∀ p, Supports (s.names p.group) (f p) (g p)) :
    (play c).Adj x y := by
  intro z
  by_cases h : b.mode z = i
  · rw [a.2 _ h,d.2 _ h,s.st z h]
    exact run _
  exact Or.inl (.sep (o.internal u v ne _ a.1 _ d.1 z h))

theorem joinFixed {u v : Class} {x y} {f g : Addr Gx n → Col P}
    (a : Fits o u x (fun p => .fixed (f p))) (d : Fits o v y (fun p => .fixed (g p)))
    (ne : u ≠ v) (run : ∀ p, f p ≠ g p) : (play c).Adj x y :=
  join a d ne fun p => apart fun _ hk he => run p ((Eq.symm hk).trans he)

theorem joinTarget {u : Class} {x f g} (a : Fits o u x f) (d : Rest x s g) (j)
    (run : ∀ z, b.mode z = i →
      Supports (c.names z) (f (s.point z)) (c.role z (s.cells g j))) :
    (play c).Adj x (s.cells g j) := by
  intro z
  by_cases h : b.mode z = i
  · rw [a.2 _ h]
    exact run _ h
  exact Or.inl (.sep (d z h j))

theorem coreLight {L U : Set (Col P)} (k : Col P) (h : L ⊆ U) : Light U L :=
  ⟨k,fun _ hx => Or.inr (h hx)⟩

def lit (s : Square b i Gx n) (g : Gx) (onP : Prop) := if onP then s.dis g else s.go

def Flagged (o : Supply s) (g : Gx) (onP : Addr Gx n → Prop) (p : Pulse W (Col P)) : Prop :=
  p.color = s.dis g ∧ Fits o 2 p.node (fun x => .fixed (lit s g (onP x)))

def Enabled (o : Supply s) (q : (W → Col P) → Prop) (g : Gx) (onP : Addr Gx n → Prop) : Prop :=
  (∀ x, onP x) ∨
    ∃ p, Flagged o g onP p ∧ ∀ f, q f → Goes f p

theorem chooseChain (o : Supply s) {m : ℕ} (idx : Fin m ≃ α) (ha : Nonempty α)
    (group : α → Gx) (pick : Addr Gx n → α) (onP : Addr Gx n → Prop)
    (q : (W → Col P) → Prop) (ena : ∀ j, Enabled o q (group j) onP)
    (obs : ∀ j, ∃ l, ∀ x y, Agree l x y →
      (onP x ↔ onP y) ∧ (pick x = j ↔ pick y = j) ∧
        ((idx.symm (pick x)).val < (idx.symm j).val ↔
         (idx.symm (pick y)).val < (idx.symm j).val)) :
    ∃ p : α → Pulse W (Col P), Switch b i p q ∧
      ∀ j, Flagged o (group j) (fun x => onP x ∧ pick x = j) (p j) := by
  let r (j) := (idx.symm j).val
  have ri : Function.Injective r := fun _ _ e => idx.symm.injective (Fin.ext e)
  let gate (j) (x : Addr Gx n) :=
    if onP x then if pick x = j then s.go else if r (pick x) < r j then s.high else s.low
    else s.dis (group j)
  let aux (j) (x : Addr Gx n) := if r (pick x) ≤ r j then s.low else s.high
  let cmd (j) (x : Addr Gx n) := lit s (group j) (onP x ∧ pick x = j)
  let entry (j) : Set (Col P) := {k | k = s.go ∨ (r j + 1 < m ∧ k = s.low) ∨
      (0 < r j ∧ k = s.high)}
  let all (j) : Set (Col P) := {k | k ∈ entry j ∨ ((∃ x, ¬ onP x) ∧ k = s.dis (group j))}
  obtain ⟨lo,hi,go,off⟩ := s.inside
  have chooseG (j : α) : ∃ v, Fits o 0 v (fun p => .fixed (gate j p)) ∧
      Enforced b i v (all j) ∧ Rest v s (group j) := by
    obtain ⟨l,hl⟩ := obs j
    apply fixed o
    · refine coreLight s.low ?_
      rintro k ((rfl|⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩) <;> first | assumption | exact off _
    · refine ⟨l,fun x y h => ?_⟩
      obtain ⟨a,d,e⟩ := hl x y h
      simp only [gate,r,a,d,e]
    intro x
    by_cases hx : onP x
    · apply Or.inl
      simp only [gate,entry,Set.mem_ofPred_eq,if_pos hx]
      split
      · exact Or.inl rfl
      split
      · exact Or.inr (Or.inr ⟨by omega,rfl⟩)
      next hn =>
        have hn' : r (pick x) ≠ r j := fun h => by
          have eq := idx.symm.injective (Fin.ext h)
          contradiction
        have : r (pick x) < m := (idx.symm _).isLt
        exact Or.inr (Or.inl ⟨by omega,rfl⟩)
    · exact Or.inr ⟨⟨x,hx⟩,by simp [gate,hx]⟩
  have chooseA (j : α) : ∃ v, Fits o 1 v (fun p => .fixed (aux j p)) ∧
      Enforced b i v {s.low,s.high} ∧ Rest v s (group j) := by
    obtain ⟨l,hl⟩ := obs j
    apply fixed o
    · apply coreLight s.low
      intro k h
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with rfl|rfl <;> assumption
    · refine ⟨l,fun x y h => ?_⟩
      have e : r (pick x) ≤ r j ↔ r (pick y) ≤ r j := by
        rw [le_iff_lt_or_eq,le_iff_lt_or_eq,ri.eq_iff,ri.eq_iff]
        exact or_congr (hl x y h).2.2 (hl x y h).2.1
      simp only [aux,e]
    · intro x; unfold aux; split <;> simp
  have chooseC (j : α) : ∃ v, Fits o 2 v (fun p => .fixed (cmd j p)) ∧
      Enforced b i v {s.go,s.dis (group j)} ∧ Rest v s (group j) := by
    obtain ⟨l,hl⟩ := obs j
    apply fixed o
    · apply coreLight s.low
      intro k h
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with rfl|rfl
      · exact go
      exact off _
    · exact ⟨l,fun x y h => by simp only [cmd,(hl x y h).1,(hl x y h).2.1]⟩
    · intro x; unfold cmd lit; split <;> simp
  choose g hg eg _ using chooseG
  choose a ha' ea _ using chooseA
  choose v hv ev _ using chooseC
  let out j : Pulse W (Col P) := ⟨v j,s.dis (group j)⟩
  have ga (j : α) : (play c).Adj (g j) (a j) := by
    apply joinFixed (hg j) (ha' j) (by decide)
    intro x
    simp only [gate,aux]
    by_cases eq : pick x = j
    · by_cases hc : onP x <;> simp [eq,hc,s.goLo,s.dl]
    have ne := ri.ne eq
    split_ifs <;> first | exact s.goLo | exact s.goHi | exact s.hiLo | exact s.hiLo.symm | exact s.dl _ | exact s.dh _ | omega
  have adj (j k : α) (eq : r j + 1 = r k) : (play c).Adj (g k) (a j) := by
    apply joinFixed (hg k) (ha' j) (by decide)
    intro x
    simp only [gate,aux]
    split_ifs <;> first | exact s.goLo | exact s.goHi | exact s.hiLo | exact s.hiLo.symm | exact s.dl _ | exact s.dh _ | omega
  have emit (j) : (play c).Adj (g j) (v j) := by
    apply joinFixed (hg j) (hv j) (by decide)
    intro x
    simp only [gate,cmd,lit]
    split_ifs <;> first | exact (s.dg _).symm | exact s.dg _ | exact s.goLo.symm | exact s.goHi.symm | tauto
  let ch : Chain b i α := ⟨m,idx,g,a,out,s.low,s.high,s.go,ea,ga,adj,emit,ev⟩
  refine ⟨out,ch.dispatch ha ?_,fun j => ⟨rfl,hv j⟩⟩
  intro f t hf _ e en j
  rcases hf _ _ (eg j) with mem | ⟨⟨x,no⟩,eq⟩
  · exact mem
  rcases ena j with h | ⟨p,⟨pc,pt⟩,act⟩
  · exact (no (h x)).elim
  have edge : (play c).Adj (g j) p.node := by
    apply joinFixed (hg j) pt (by decide)
    intro y
    simp only [gate,lit]
    split_ifs <;> first | exact (s.dg _).symm | exact s.dg _ | exact (s.dl _).symm | exact (s.dh _).symm
  exact (e edge (eq.trans (pc.symm.trans (act t en).symm))).elim

def selected (g : Gx) (x : Addr Gx n) := x.group = g

def ready (g : Gx) (d : Bool) (j : Fin n) (x : Addr Gx n) :=
  x.group = g ∧ x.xy d = j

theorem simpleGroup {f : Addr Gx n → K} (hn : Nonempty (Fin n))
    (h : ∀ x y : Addr Gx n, x.group = y.group → f x = f y) : Limited f :=
  ⟨Classical.choice hn,fun x y e => h x y e.1⟩

theorem openAll [Fintype Gx] (o : Supply s) :
    ∃ p : Gx → Pulse W (Col P), Switch b i p (fun _ => True) ∧
      ∀ g, Flagged o g (selected g) (p g) := by
  obtain ⟨p,h,f⟩ := chooseChain o (Fintype.equivFin Gx).symm s.group id Addr.group
    (fun _ => True) (fun _ => True) (fun _ => Or.inl (fun _ => trivial))
    (fun j => ⟨Classical.choice s.room,fun x y h => by simp [h.1]⟩)
  exact ⟨p,h,fun g => by unfold selected; simpa using f g⟩

theorem coords {g : Gx} {p : Pulse W (Col P)} (h : Flagged o g (selected g) p) (d : Bool) :
    ∃ q : Fin n → Pulse W (Col P), Switch b i q (fun f => Goes f p) ∧
      ∀ j, Flagged o g (ready g d j) (q j) := by
  refine chooseChain o (Equiv.refl _) s.room (fun _ => g) (fun x => x.xy d)
    (selected g) _ (fun _ => .inr ⟨p,h,fun _ h => h⟩) (fun j => ⟨j,fun x y e => ?_⟩)
  exact ⟨by simp only [selected,e.1],e.2 d⟩

def sign (s : Square b i Gx n) (g : Gx) (p : Addr Gx n) : Resp P R T :=
  if p.group = g then .signal else .fixed (s.dis g)

def fst (s : Square b i Gx n) (g : Gx) (a : R) (p : Addr Gx n) : Resp P R T :=
  if p.group = g then .first a else .fixed ((s.names g).off a)

def snd (s : Square b i Gx n) (g : Gx) (a : R) (j : Option T) (p : Addr Gx n) :
    Resp P R T :=
  if p.group = g then .second a j else .fixed ((s.names g).onC a)

theorem signal {g : Gx} {p : Pulse W (Col P)} (h : Flagged o g (selected g) p) :
    ∃ v, Fits o 3 v (sign s g) ∧ Rest v s g ∧
      Drives b i p v (Set.range (s.names g).off) := by
  have make : ∃ v, Fits o 3 v (sign s g) ∧
      Enforced b i v (insert (s.dis g) (Set.range (s.names g).off)) ∧ Rest v s g := by
    apply supply
    · refine ⟨(s.names g).off c.index,?_⟩
      rintro k (eq|⟨a,rfl⟩)
      · exact Or.inr (eq.symm ▸ s.inside.2.2.2 _)
      by_cases h : a = c.index
      · exact Or.inl (congrArg _ h)
      exact Or.inr (s.work _ _ h).1
    · exact simpleGroup s.room fun x y e => by simp only [sign,e]
    · intro x
      unfold sign
      split
      next he => rw [he]; exact Set.subset_insert _ _
      · exact Set.singleton_subset_iff.mpr (Or.inl rfl)
    · intro x; unfold sign; split <;> simp
  obtain ⟨v,hv,ev,rv⟩ := make
  refine ⟨v,hv,rv,?_,h.1.symm ▸ ev⟩
  apply join h.2 hv (by decide)
  intro x
  unfold sign lit selected
  split
  next he =>
    rw [he]
    exact apart fun k eq mem => by
      obtain ⟨a,ha⟩ := mem
      exact s.spareOff _ a ((Eq.symm eq).trans ha.symm)
  · exact apart fun k eq he => s.dg _ ((Eq.symm he).trans eq)

theorem secondStep (o : Supply s) (g : Gx) (a : R) (j : Option T) :
    ∃ q, Fits o 5 q (snd s g a j) ∧ Rest q s g ∧
      (play c).Adj q (s.base.B a j) ∧ Enforced b i q {(s.names g).onC a,s.base.beta j} := by
  have make : ∃ q, Fits o 5 q (snd s g a j) ∧
      Enforced b i q {(s.names g).onC a,s.base.beta j} ∧ Rest q s g := by
    apply supply
    · refine ⟨(s.names g).onC a,fun k hk => ?_⟩
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hk
      rcases hk with rfl|rfl
      · exact Or.inl rfl
      exact Or.inr (by rw [s.betas]; exact s.bet _)
    · exact simpleGroup s.room fun x y e => by simp only [snd,e]
    · intro x
      unfold snd
      split
      next he => rw [he,Names.pool,s.bb,s.betas]
      · exact Set.singleton_subset_iff.mpr (Or.inl rfl)
    · intro x; unfold snd; split <;> simp
  obtain ⟨q,hq,eq,rq⟩ := make
  refine ⟨q,hq,rq,?_,eq⟩
  intro z
  by_cases hz : b.mode z = i
  · rw [hq.2 z hz,s.mainLast z hz,s.st z hz]
    unfold snd
    split
    · exact Or.inl (.stop _ _)
    apply apart
    intro k hk
    obtain rfl : k = (s.names g).onC a := hk
    rw [Names.pool,s.bb,s.ii,← s.bb g,← s.ii g]
    rintro (he|⟨t,he⟩)
    · exact (s.names g).fb a j he
    · exact (s.names g).fi a t he.symm
  exact Or.inl (.sep (o.sink _ _ hq.1 a j z hz))

theorem otherStep {g : Gx} {v : W} (hv : Fits o 3 v (sign s g)) (a : R) (ha : a ≠ c.index) :
    ∃ w k, (play c).Adj v w ∧ Enforced b i w {(s.names g).off a,k} ∧ Tail s.base w a k := by
  have make : ∃ w, Fits o 4 w (fst s g a) ∧
      Enforced b i w {(s.names g).off a,(s.names g).onC a} ∧ Rest w s g := by
    apply supply
    · apply coreLight s.low
      intro k hk
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hk
      rcases hk with rfl|rfl
      · exact (s.work _ _ ha).1
      exact (s.work _ _ ha).2
    · exact simpleGroup s.room fun x y e => by simp only [fst,e]
    · intro x
      unfold fst
      split
      next he => rw [he,Names.pool]
      · exact Set.singleton_subset_iff.mpr (Or.inl rfl)
    · intro x; unfold fst; split <;> simp [ha]
  obtain ⟨w,hw,ew,_⟩ := make
  refine ⟨w,_,?_,ew,?_⟩
  · apply join hv hw (by decide)
    intro p
    simp only [sign,fst]
    split
    · exact Or.inl (.start _)
    · exact apart fun k e h => s.spareOff g a ((Eq.symm e).trans h)
  intro j
  obtain ⟨q,hq,_,hq',eq⟩ := secondStep o g a j
  refine ⟨q,?_,hq',eq⟩
  apply join hw hq (by decide)
  intro p
  simp only [fst,snd]
  split
  · exact Or.inl (.mid _ _)
  · exact apart fun k e h => (s.names g).os a a ((Eq.symm e).trans h)

theorem signalEdge {g : Gx} {v : W} (hv : Fits o 3 v (sign s g)) (rv : Rest v s g)
    (j) : (play c).Adj v (s.cells g j) := by
  apply joinTarget hv rv
  intro z hz
  unfold sign
  split
  next hg =>
    rcases s.target z hz g j with ⟨_,he⟩|⟨_,he⟩
    · rw [he]; exact Or.inl (.start _)
    apply apart
    intro k hk mem
    rw [s.st _ hz,hg] at hk
    obtain ⟨a,rfl⟩ := hk
    by_cases h : a = c.index
    · subst a; exact he hg mem
    · exact s.clean g a h (s.legal z hz g j mem)
  · exact apart fun k eq mem => s.ev _ ((Eq.mp (congrArg (· ∈ s.labels g)
      (show k = s.dis g from eq))) (s.legal z hz g j mem))

theorem firstTail (o : Supply s) (g : Gx) (j) :
    Tail s.base (s.cells g j) c.index ((s.names g).onC c.index) := by
  intro k
  obtain ⟨q,hq,rq,hq',eq⟩ := secondStep o g c.index k
  refine ⟨q,SimpleGraph.Adj.symm ?_,hq',eq⟩
  apply joinTarget hq rq
  intro z hz
  rcases s.target z hz g j with ⟨h,he⟩|⟨h,_⟩
  · rw [he,snd, if_pos h]
    exact Or.inr (.mid _ _)
  apply apart
  intro u hm mem
  change u ∈ (c.names z).pool (snd s g c.index k (s.point z)) at hm
  rw [s.st _ hz,snd] at hm
  split at hm
  next hg =>
    rw [hg,Names.pool,s.bb] at hm
    rcases hm with rfl|eq'
    · exact h mem
    · exact s.noTest z hz g hg j k (by rwa [← show u = s.beta k from eq'])
  · exact h (by rwa [← show u = _ from hm])

theorem blocker {g : Gx} {p : Pulse W (Col P)} {onP : Addr Gx n → Prop}
    (h : Flagged o g onP p) {k : Col P} (hk : k ∈ s.labels g) {j}
    (no : ∀ z, b.mode z = i → onP (s.point z) → k ∉ colors c z (s.cells g j))
    (lim : ∃ l, ∀ x y, Agree l x y → (onP x ↔ onP y)) :
    Blocks b i p (s.cells g j) k := by
  let f (x) := if onP x then k else s.dis g
  have make : ∃ v, Fits o 3 v (fun x => .fixed (f x)) ∧
      Enforced b i v {s.dis g,k} ∧ Rest v s g := by
    apply fixed
    · refine ⟨k,?_⟩
      intro l hl
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hl
      rcases hl with rfl|rfl
      · exact Or.inr (s.inside.2.2.2 g)
      exact Or.inl rfl
    · obtain ⟨l,hl⟩ := lim
      exact ⟨l,fun x y e => by simp only [f,hl x y e]⟩
    · intro x; unfold f; split <;> simp
  obtain ⟨v,hv,ev,rv⟩ := make
  refine ⟨v,⟨?_,h.1.symm ▸ ev⟩,?_⟩
  · apply joinFixed h.2 hv (by decide)
    intro x
    simp only [lit,f]
    split
    · exact fun eq => s.ev g (eq.symm ▸ hk)
    · exact (s.dg g).symm
  apply joinTarget hv rv
  intro z hz
  apply apart
  intro k' hk'
  obtain rfl : k' = f (s.point z) := hk'
  unfold f
  split
  next h => exact no z hz h
  · exact fun mem => s.ev g (s.legal z hz g j mem)

theorem operates [Fintype Gx] (o : Supply s) : Runs b i := by
  obtain ⟨p,sel,hp⟩ := openAll o
  refine ⟨s.base,Gx,Fin n,p,sel,fun g => ?_⟩
  obtain ⟨rp,rs,hr⟩ := coords (hp g) false
  obtain ⟨cp,cs,hc⟩ := coords (hp g) true
  obtain ⟨v,hv,rv,ev⟩ := signal (hp g)
  let pair (j k : Fin n) (b : Bool) := if b then k else j
  refine ⟨⟨rp,cp,rs,cs,fun j k => s.cells g (pair j k),v,(s.names g).off,
    (s.names g).onC c.index,ev,otherStep hv,fun j k => ?_⟩⟩
  refine ⟨signalEdge hv rv _,firstTail o _ _,_,s.given _ _,fun x hx => ?_⟩
  by_cases hf : x = (s.names g).onC c.index
  · exact Or.inl hf
  by_cases he : x = (s.names g).off c.index
  · exact Or.inr (Or.inl he)
  apply Or.inr
  apply Or.inr
  rcases s.deny g _ x hx he hf with no|⟨d,no⟩
  · exact Or.inl (blocker (hp g) hx no ⟨j,fun p q e => by simp [selected,e.1]⟩)
  cases d
  · exact Or.inr (Or.inl (blocker (hr j) hx (fun z e onP => no z e onP.1 onP.2)
      ⟨j,fun p q e => and_congr (by rw [e.1]) (e.2 false).1⟩))
  · exact Or.inr (Or.inr (blocker (hc k) hx (fun z e onP => no z e onP.1 onP.2)
      ⟨k,fun p q e => and_congr (by rw [e.1]) (e.2 true).1⟩))

theorem realize (b : Control c I) (h : ∀ i, ∃ (Gx : Type) (_ : Fintype Gx) (n : ℕ)
    (s : Square b i Gx n), Nonempty (Supply s)) : Network (frame b) R T := by
  apply works
  intro i
  obtain ⟨_,_,_,_,⟨o⟩⟩ := h i
  exact operates o

/- Each auxiliary role function depends only on the group and how
each coordinate compares to a single index. Factor through this finite
view so the number of requested functions grows at most linearly in n.
The square then has space to realize them all. -/

abbrev View (Gx : Type) := Gx × (Bool → Bool × Bool)

def view (j : Fin n) (x : Addr Gx n) : View Gx :=
  (x.group, fun d => (decide (x.xy d = j),decide ((x.xy d).val < j.val)))

theorem encode {f : Addr Gx n → K} (h : Limited f) [Nonempty K] :
    ∃ (v : View Gx → K) (j : Fin n), ∀ x, f x = v (view j x) := by
  obtain ⟨j,h⟩ := h
  have rep (w : View Gx) : ∃ k, ∀ x, view j x = w → f x = k := by
    by_cases hw : ∃ x, view j x = w
    · obtain ⟨y,rfl⟩ := hw
      refine ⟨f y,fun x eq => h x y ⟨congrArg Prod.fst eq,fun d => ?_⟩⟩
      have e := congrFun (congrArg Prod.snd eq) d
      simpa [view] using e
    exact ⟨Classical.arbitrary K,fun x e => (hw ⟨x,e⟩).elim⟩
  choose v hv using rep
  exact ⟨v,j,fun x => hv _ _ rfl⟩

abbrev CopyId := Fin 6
abbrev Bits := Fin 4
abbrev SortId := Class × CopyId
abbrev Rack := Option SortId × Bits
abbrev Call (I : Type) := I × Rack
abbrev Typ (P : Type) := SortId × Col P
abbrev FixedKey (I P R T : Type) := (P × Pos) ⊕ Call I ⊕ R × Option T
abbrev Key (I P R T : Type) := FixedKey I P R T ⊕ Typ P
abbrev Place (I P R T : Type) (n : ℕ) :=
  I × (FixedKey I P R T ⊕ (Typ P × (Bool → Fin n)))
abbrev Address (I P R T : Type) (n : ℕ) := Addr (Key I P R T) n

def cell (i : I) (g : Key I P R T) (j : Bool → Fin n) : Place I P R T n :=
  match g with
  | .inl h => (i,.inl h)
  | .inr t => (i,.inr (t,j))

def addr [Nonempty (Fin n)] (z : Place I P R T n) : Address I P R T n :=
  match z.2 with
  | .inl h => ⟨.inl h,fun _ => Classical.arbitrary _⟩
  | .inr (t,j) => ⟨.inr t,j⟩

def anc (p : P) (a : I × Pos) : Place I P R T n := (a.1,.inl (.inl (p,a.2)))
def guardAt (i : I) (q : Call I) : Place I P R T n := (i,.inl (.inr (.inl q)))
def lastV (i : I) (a : R) (j : Option T) : Place I P R T n := (i,.inl (.inr (.inr (a,j))))
def reg (i : I) (t : Typ P) (j : Bool → Fin n) : Place I P R T n := (i,.inr (t,j))

abbrev Code (I P R T : Type) :=
  Class × Key I P R T × Col P × (View (Key I P R T) → Resp P R T)

theorem bigSquare (I P R T : Type) [Fintype I] [Fintype P] [Fintype R] [Fintype T] :
    ∃ n : ℕ, Nonempty (Fin n) ∧ Nonempty ((Code I P R T × Fin n) ↪ (Bool → Fin n)) := by
  let _ : Fintype (Key I P R T) := Fintype.ofFinite _
  let _ : Fintype (View (Key I P R T) → Resp P R T) := Fintype.ofFinite _
  let n := Fintype.card (Code I P R T) + 1
  refine ⟨n,⟨⟨0,Nat.succ_pos _⟩⟩,Function.Embedding.nonempty_of_card_le ?_⟩
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin]
  unfold n
  nlinarith

def an (p : P) (x : Pos) : Key I P R T := .inl (.inl (p,x))
def gu (q : Call I) : Key I P R T := .inl (.inr (.inl q))
def cl (a : R) (k : Option T) : Key I P R T := .inl (.inr (.inr (a,k)))

/- Pair the modes by a fixed-point-free involution. A mode supplies
the active auxiliary vertices and final cliques for its partner.
The vertices themselves are also potential deletion targets. -/

structure Stock (I P R T : Type) where
  idx : R
  ctl : P
  other : I → I
  invol : ∀ i, other (other i) = i
  diff : ∀ i, other i ≠ i
  room : Spare I
  pal : I → Palette P R T (Key I P R T)
  rent : I → Call I → Col P
  inj : ∀ {i j q r}, rent i q = rent j r → i = j ∧ q = r
  out : ∀ i q, (rent i q).1 ≠ ctl
  allow : I → Key I P R T → Set (Col P)
  noDis : ∀ i g, (pal i).dis g ∉ allow i g
  noWork : ∀ i g a, a ≠ idx → ((pal i).names g).off a ∉ allow i g
  can : ∀ i g a, (pal i).dis g ≠ ((pal i).names g).off a
  env : ∀ i g a, a ≠ idx → ((pal i).names g).off a ∈ (pal i).core ∧
    ((pal i).names g).onC a ∈ (pal i).core
  guardU : Pos
  guardV : Pos
  left : guardU.1.1 = false
  right : guardV.1.1 = false
  card : ∀ i g, Narrow (allow i g)

namespace Stock

variable (t : Stock I P R T)

def e (i : I) (g : Key I P R T) : Col P := ((t.pal i).names g).off t.idx
def f (i : I) (g : Key I P R T) : Col P := ((t.pal i).names g).onC t.idx

def fees (h : I) (d : Option SortId) : Set (Col P) :=
  {k | ∃ j b, j ≠ t.other h ∧ k = t.rent j (h,d,b)}

def tests (i : I) (j : Option T) : Set (Col P) :=
  insert ((t.pal i).beta j) (Set.range (t.pal i).ink)

def cheap (i : I) (d : Typ P) : Set (Col P) :=
  insert d.2 (t.pal i).core \ t.fees (t.other i) (some d.1)

def pins (i : I) (q : Call I) : Set (Col P) :=
  {t.rent i q,(t.ctl,t.guardU.1),(t.ctl,t.guardV.1)}

def useAt (h : I) (d : Option SortId) (L : Set (Col P)) :=
  L ∪ t.fees h d

def protectedSet (i : I) (g : Key I P R T) : Set (Col P) :=
  match g with
  | .inl (.inl (p,x)) => {k | k.1 = p ∧ Accept x k.2}
  | .inl (.inr (.inl q)) => t.pins i q
  | .inl (.inr (.inr (_,j))) => t.useAt i none (t.tests (t.other i) j)
  | .inr d => t.useAt i (some d.1) (t.cheap (t.other i) d)

structure Valid : Prop where
  goes : ∀ i g, t.e i g ∈ t.allow i g ∧ t.f i g ∈ t.allow i g
  alt : ∀ i p x, ∀ k ∈ ({t.e i (an p x),t.f i (an p x)} : Set _),
    ∃ j, k = (p,swapTo x j)
  deflt : ∀ i p x, (p,x.1) ∈ t.allow i (an p x)
  guardE : ∀ i q, t.e i (gu q) = (t.ctl,t.guardU.1)
  guardF : ∀ i q, t.f i (gu q) = (t.ctl,t.guardV.1)
  guardL : ∀ i q, t.allow i (gu q) = t.pins i q
  lastE : ∀ i a j, t.e i (cl a j) = t.rent i (i,none,0)
  lastF : ∀ i a j, t.f i (cl a j) = t.rent i (i,none,1)
  gridE : ∀ i d, t.e i (.inr d) = t.rent i (i,some d.1,0)
  gridF : ∀ i d, t.f i (.inr d) = t.rent i (i,some d.1,1)
  offGrid : ∀ i d a, t.rent i (i,some d.1,a) ∈ t.allow i (.inr d)
  offRent : ∀ i a j l, t.rent i (i,none,l) ∈ t.allow i (cl a j)
  offLast : ∀ i a j, t.tests (t.other i) j ⊆ t.allow i (cl a j)
  inside : ∀ i d, t.cheap (t.other i) d ⊆ t.allow i (.inr d)
  core : ∀ i j k, t.rent j k ∉ (t.pal i).core
  lo : ∀ i, (t.pal i).low ∈ (t.pal i).core
  nt : ∀ i a j l q, t.rent l q ∉ t.tests i j ∧ t.e i a ≠ (t.pal i).beta j ∧
    t.f i a ≠ (t.pal i).beta j
  betaOut : ∀ i j, ((t.pal i).beta j).1 ≠ t.ctl
  diag : ∀ i j k l, (t.pal i).beta j ≠ t.rent k l
  small : ∀ (h : I × Option SortId) (d : Set (Col P)), Disjoint d (t.fees h.1 h.2) →
    ((∃ j, h.2 = none ∧ d = t.tests (t.other h.1) j) ∨
     (∃ a : Typ P, h.2 = some a.1 ∧ d ⊆ t.cheap (t.other h.1) a)) →
    Narrow (t.useAt h.1 h.2 d)
  copy : ∀ i u g k, ∃ q, k ∉ t.fees (t.other i) (some (u,q)) ∧
    Disjoint (t.fees (t.other i) (some (u,q))) (t.protectedSet i g)

variable {t}

structure Program (t : Stock I P R T) (n : ℕ) where
  role : I → Typ P → (Bool → Fin n) → Address I P R T n → Resp P R T
  ok : ∀ i d j p, ((t.pal i).names p.group).pool (role i d j p) ⊆ t.cheap i d
  different : ∀ i d j p, role i d j p ≠ .first t.idx
  rich : ∀ i u g k (f : Address I P R T n → Resp P R T), Limited f →
    (∀ p, ((t.pal i).names p.group).pool (f p) ⊆ insert k (t.pal i).core) →
    (∀ p, f p ≠ .first t.idx) →
    ∃ (q : CopyId) (j : Bool → Fin n), role i ((u,q),k) j = f ∧ k ∉ t.fees (t.other i) (some (u,q)) ∧
      Disjoint (t.fees (t.other i) (some (u,q))) (t.protectedSet i g)

variable [Nonempty (Fin n)]

def build (ht : Valid t) (e : Code I P R T × Fin n ↪ (Bool → Fin n)) : Program t n := by
  let request := fun (i : I) (d : Typ P) (j : Bool → Fin n)
      (f : Address I P R T n → Resp P R T) =>
    (∃ c l, e (c,l) = j ∧ ∀ p, f p = c.2.2.2 (view l p)) ∧
    (∀ p, ((t.pal i).names p.group).pool (f p) ⊆ t.cheap i d) ∧
    ∀ p, f p ≠ .first t.idx
  let fallback (i : I) : Address I P R T n → Resp P R T := fun _ => .fixed (t.pal i).low
  let run (i d j) := if h : ∃ f, request i d j f then h.choose else fallback i
  have ok (i d j) : (∀ p, ((t.pal i).names p.group).pool (run i d j p) ⊆ t.cheap i d) ∧
      ∀ p, run i d j p ≠ .first t.idx := by
    unfold run
    split
    next h => exact h.choose_spec.2
    refine ⟨fun p l hl => ?_,by simp [fallback]⟩
    obtain rfl : l = (t.pal i).low := hl
    refine ⟨Or.inr (ht.lo i),?_⟩
    rintro ⟨m,a,_,e⟩
    exact ht.core i m _ (e ▸ ht.lo i)
  refine ⟨run,fun i d j => (ok i d j).1,fun i d j => (ok i d j).2,?_⟩
  intro i u g k f lim fits ne
  have nk : Nonempty (Resp P R T) := ⟨.signal⟩
  obtain ⟨v,l,hv⟩ := encode lim
  obtain ⟨q,hk,hq⟩ := ht.copy i u g k
  let c : Code I P R T := (u,g,k,v)
  let j := e (c,l)
  let d : Typ P := ((u,q),k)
  have req : request i d j f := by
    refine ⟨⟨c,l,rfl,hv⟩,fun p x hx => ⟨fits p hx,?_⟩,ne⟩
    rcases fits p hx with eq | hc
    · exact eq.symm ▸ hk
    rintro ⟨m,a,_,e⟩
    exact ht.core i m _ (e ▸ hc)
  refine ⟨q,j,?_,hk,hq⟩
  have hit : ∃ f, request i d j f := ⟨f,req⟩
  change run i d j = f
  rw [show run i d j = hit.choose from dif_pos hit]
  obtain ⟨c',l',eq,h'⟩ := hit.choose_spec.1
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (e.injective (show e (c',l') = e (c,l) from eq))
  exact funext fun p => (h' p).trans (hv p).symm

variable (p : Program t n)

/- At the target assign the distinguished first role, regardless of
the kind of vertex. In the paired mode run the allocated programme.
The other cases use fixed colours. -/

def answer (z x : Place I P R T n) : Resp P R T :=
  if x = z then .first t.idx else
  match x.2 with
  | .inl (.inl (q,y)) =>
    .fixed (if z.1 = x.1 then t.e x.1 (an q y) else (q,y.1))
  | .inl (.inr (.inl a)) =>
    .fixed (if z.1 = x.1 then t.e x.1 (gu a) else t.rent x.1 a)
  | .inl (.inr (.inr (a,j))) =>
    if z.1 = t.other x.1 then .last a j else .fixed ((t.pal (t.other x.1)).beta j)
  | .inr (d,j) =>
    if z.1 = t.other x.1 then p.role z.1 d j (addr z)
    else .fixed (t.rent z.1 (x.1,some d.1,
      if (addr z).xy false = j false then 3 else 2))

def concert : ShowPlan (Place I P R T n) (Col P) R T where
  index := t.idx
  names z := (t.pal z.1).names (addr z).group
  role := answer p
  unique := by
    intro z x h
    unfold answer at h
    split at h
    next e => exact e
    split at h
    · cases h
    · cases h
    · split at h <;> cases h
    · split at h
      · exact (p.different _ _ _ _ h).elim
      · cases h

abbrev HasColor (z x : Place I P R T n) := colors (concert p) z x

theorem self {z : Place I P R T n} {k : Col P} (h : k ∈ HasColor p z z) :
    k = t.e z.1 (addr z).group ∨ k = t.f z.1 (addr z).group := by
  change k ∈ ((t.pal z.1).names (addr z).group).pool (answer p z z) at h
  rw [answer,if_pos rfl] at h
  exact h

def ctlBoard (_ht : Valid t) : Control (concert p) I where
  mode := Prod.fst
  A := anc
  ctrl := t.ctl
  spare := t.room
  ok := by
    rintro z q ⟨i,x⟩ k h
    by_cases he : anc q (i,x) = z
    · subst z
      unfold Switched
      simp only [anc,if_true]
      exact _ht.alt i q x k (self p h)
    change k ∈ ((t.pal z.1).names (addr z).group).pool (answer p z (anc q (i,x))) at h
    rw [answer,if_neg he] at h
    change k = if z.1 = i then t.e i (an q x) else (q,x.1) at h
    unfold Switched
    simp only
    split at h
    next eq =>
      rw [if_pos eq.symm]
      exact _ht.alt i q x k (Or.inl h)
    next ne => rwa [if_neg (Ne.symm ne)]

variable (ht : Valid t)
include ht

theorem guardCases {z : Place I P R T n} {i : I} {q : Call I} {k : Col P}
    (h : k ∈ HasColor p z (guardAt i q)) :
    (z.1 = i ∧ (k = (t.ctl,t.guardU.1) ∨ k = (t.ctl,t.guardV.1))) ∨
    (z.1 ≠ i ∧ k = t.rent i q) := by
  by_cases he : guardAt i q = z
  · subst z
    have e : k = t.e i (gu q) ∨ k = t.f i (gu q) := self p h
    rw [ht.guardE,ht.guardF] at e
    exact Or.inl ⟨rfl,e⟩
  change k ∈ ((t.pal z.1).names (addr z).group).pool (answer p z _) at h
  rw [answer,if_neg he] at h
  change k = if z.1 = i then t.e i (gu q) else t.rent i q at h
  rw [ht.guardE] at h
  split at h
  next e => exact Or.inl ⟨e,Or.inl h⟩
  next e => exact Or.inr ⟨e,h⟩

theorem guardLink (i : I) (q : Call I) (x : Pos) (hx : x.1.1 = false) :
    (play (concert p)).Adj (guardAt i q) (anc t.ctl (i,x)) := by
  refine plays _ (fun z k h h' => ?_)
  have he := (ctlBoard p ht).ok z t.ctl (i,x) k h'
  rcases guardCases p ht h with ⟨h,l⟩|⟨_,l⟩
  · change Switched z.1 _ _ _ at he
    unfold Switched at he
    simp only [if_pos h.symm] at he
    obtain ⟨j,rfl⟩ := he
    have nk : (swapTo x j).1 = false := by
      rcases l with l|l
      · exact (congrArg Prod.fst (Prod.mk.inj l).2).trans t.left
      · exact (congrArg Prod.fst (Prod.mk.inj l).2).trans t.right
    simp [swapTo,hx] at nk
  · exact t.out _ _ ((congrArg Prod.fst l.symm).trans (permitted he).1)

theorem guardBudget {x : Place I P R T n} {i : I} {q : Call I}
    (onP : ∀ z : Place I P R T n, z.1 = i → ∀ k ∈ HasColor p z x, k.1 ≠ t.ctl)
    (offP : ∀ z : Place I P R T n, z.1 ≠ i → t.rent i q ∉ HasColor p z x) :
    Passive (ctlBoard p ht) i x (t.rent i q) := by
  refine ⟨guardAt i q,?_,t.pins i q,?_,by rw [← ht.guardL]; exact t.card _ _,?_⟩
  · refine plays _ fun z k h h' => ?_
    rcases guardCases p ht h' with ⟨eq,l⟩|⟨ne,rfl⟩
    · rcases l with rfl|rfl <;> exact onP z eq _ h rfl
    exact offP z ne h
  · intro z k h
    rcases guardCases p ht h with ⟨_,l⟩|⟨_,l⟩
    · exact Or.inr l
    exact Or.inl l
  intro k l ne
  rcases Or.resolve_left l ne with e|e
  · exact ⟨t.guardU,e,guardLink p ht _ _ _ t.left⟩
  · exact ⟨t.guardV,e,guardLink p ht _ _ _ t.right⟩

omit ht in
theorem lastRun {z : Place I P R T n} {i} (h : z.1 = t.other i) (a j) :
    answer p z (lastV i a j) = .last a j := by
  have ne : lastV i a j ≠ z := fun he =>
    t.diff i (h.symm.trans (congrArg Prod.fst he.symm))
  rw [answer,if_neg ne]
  change (if z.1 = t.other i then Role.last a j else _) = _
  rw [if_pos h]

omit ht in
theorem regRun {z : Place I P R T n} {i} (h : z.1 = t.other i) (d j) :
    answer p z (reg i d j) = p.role (t.other i) d j (addr z) := by
  have ne : reg i d j ≠ z := fun he =>
    t.diff i (h.symm.trans (congrArg Prod.fst he.symm))
  rw [answer,if_neg ne]
  change (if z.1 = t.other i then p.role z.1 d j (addr z) else _) = _
  rw [if_pos h,h]

theorem lastSleep {z : Place I P R T n} {i a j k} (h : z.1 ≠ t.other i)
    (hc : k ∈ HasColor p z (lastV i a j)) :
    k = (t.pal (t.other i)).beta j ∨
      (z = lastV i a j ∧ ∃ b, k = t.rent z.1 (i,none,b)) := by
  by_cases he : lastV i a j = z
  · subst z
    right
    refine ⟨rfl,?_⟩
    have e : k = t.e i (cl a j) ∨ k = t.f i (cl a j) := self p hc
    rw [ht.lastE,ht.lastF] at e
    exact e.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
  change k ∈ ((t.pal z.1).names (addr z).group).pool (answer p z _) at hc
  rw [answer,if_neg he] at hc
  left
  simpa [lastV,h,Names.pool] using hc

theorem regSleep {z : Place I P R T n} {i d j k} (h : z.1 ≠ t.other i)
    (hc : k ∈ HasColor p z (reg i d j)) : ∃ b, k = t.rent z.1 (i,some d.1,b) := by
  by_cases he : reg i d j = z
  · subst z
    have e : k = t.e i (.inr d) ∨ k = t.f i (.inr d) := self p hc
    rw [ht.gridE,ht.gridF] at e
    exact e.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
  change k ∈ ((t.pal z.1).names (addr z).group).pool (answer p z _) at hc
  rw [answer,if_neg he] at hc
  change k ∈ ((t.pal z.1).names (addr z).group).pool
    (if z.1 = t.other i then p.role z.1 d j (addr z) else
      .fixed (t.rent z.1 (i,some d.1, if (addr z).xy false = j false then 3 else 2))) at hc
  rw [if_neg h] at hc
  exact ⟨if (addr z).xy false = j false then 3 else 2,hc⟩

omit ht in
theorem lastLive {z : Place I P R T n} {i a j k} (h : z.1 = t.other i)
    (hc : k ∈ HasColor p z (lastV i a j)) : k ∈ t.tests (t.other i) j := by
  change k ∈ ((t.pal z.1).names (addr z).group).pool (answer p z _) at hc
  rw [lastRun p h,h,Names.pool,(t.pal _).bb,(t.pal _).ii] at hc
  exact hc

omit ht in
theorem regLive {z : Place I P R T n} {i d j k} (h : z.1 = t.other i)
    (hc : k ∈ HasColor p z (reg i d j)) :
    k ∈ ((t.pal (t.other i)).names (addr z).group).pool (p.role (t.other i) d j (addr z)) := by
  change k ∈ ((t.pal z.1).names (addr z).group).pool (answer p z _) at hc
  rw [regRun p h,h] at hc
  exact hc

theorem budget (x : Place I P R T n) (h : I) (d : Option SortId) (L : Set (Col P))
    (live : ∀ z : Place I P R T n, z.1 = t.other h → HasColor p z x ⊆ L)
    (idle : ∀ z : Place I P R T n, z.1 ≠ t.other h → ∀ k ∈ HasColor p z x,
      k.1 ≠ t.ctl ∧ (k ∈ L ∨ ∃ l, k = t.rent z.1 (h,d,l)))
    (dis : Disjoint L (t.fees h d)) (small : Narrow (t.useAt h d L))
    (i : I) (M : Set (Col P)) (inc : L ⊆ M)
    (extra : ∀ l, i ≠ t.other h → t.rent i (h,d,l) ∈ M) :
    Enforced (ctlBoard p ht) i x M := by
  refine ⟨t.useAt h d L,?_,small,?_⟩
  · intro z k hc
    by_cases e : z.1 = t.other h
    · exact Or.inl (live z e hc)
    rcases (idle z e k hc).2 with a|⟨l,rfl⟩
    · exact Or.inl a
    exact Or.inr ⟨_,_,e,rfl⟩
  intro k hk no
  obtain ⟨j,l,ne,rfl⟩ := Or.resolve_left hk (fun he => no (inc he))
  have absent := Set.disjoint_right.mp dis (show t.rent j (h,d,l) ∈ t.fees h d from
    ⟨j,l,ne,rfl⟩)
  refine ⟨j,fun e => no (e.symm ▸ extra l (by rwa [← e])),guardBudget p ht ?_ ?_⟩
  · intro z e k hc
    exact (idle z (by rw [e]; exact ne) k hc).1
  intro z e hc
  by_cases hz : z.1 = t.other h
  · exact absent (live z hz hc)
  rcases (idle z hz _ hc).2 with yes|⟨l',eq⟩
  · exact absent yes
  exact e (t.inj eq).1.symm

theorem lastBudget (h : I) (a : R) (j : Option T) (i : I) (M : Set (Col P))
    (inc : t.tests (t.other h) j ⊆ M)
    (extra : ∀ l, i ≠ t.other h → t.rent i (h,none,l) ∈ M) :
    Enforced (ctlBoard p ht) i (lastV h a j) M := by
  have d : Disjoint (t.tests (t.other h) j) (t.fees h none) := by
    apply Set.disjoint_left.mpr
    rintro k hk ⟨l,b,_,rfl⟩
    exact (ht.nt _ (cl a j) _ _ _).1 hk
  refine budget p ht _ h none (t.tests (t.other h) j)
    (fun _ he _ hk => lastLive p he hk) ?_ d
    (ht.small (h,none) _ d (.inl ⟨j,rfl,rfl⟩)) i M inc extra
  intro z hz k hk
  rcases lastSleep p ht hz hk with rfl|⟨_,l,rfl⟩
  · exact ⟨ht.betaOut _ _,Or.inl (Or.inl rfl)⟩
  exact ⟨t.out _ _,Or.inr ⟨l,rfl⟩⟩

theorem regBudget (h : I) (d : Typ P) (j : Bool → Fin n) (L : Set (Col P))
    (sub : L ⊆ t.cheap (t.other h) d)
    (live : ∀ z : Place I P R T n, z.1 = t.other h → HasColor p z (reg h d j) ⊆ L)
    (i : I) (M : Set (Col P)) (inc : L ⊆ M)
    (extra : ∀ l, i ≠ t.other h → t.rent i (h,some d.1,l) ∈ M) :
    Enforced (ctlBoard p ht) i (reg h d j) M := by
  have dis : Disjoint L (t.fees h (some d.1)) := by
    apply Set.disjoint_left.mpr
    intro k hk
    have hh := (sub hk).2
    rwa [t.invol] at hh
  refine budget p ht _ h (some d.1) L live ?_ dis
    (ht.small (h,some d.1) _ dis (.inr ⟨d,rfl,sub⟩)) i M inc extra
  intro z hz k hk
  obtain ⟨l,rfl⟩ := regSleep p ht hz hk
  exact ⟨t.out _ _,Or.inr ⟨l,rfl⟩⟩

omit ht in
theorem anchorColor (q : P) (i : I) (x : Pos) (z : Place I P R T n)
    {k} (h : k ∈ HasColor p z (anc q (i,x))) :
    k = (q,x.1) ∨ k = t.e i (an q x) ∨ k = t.f i (an q x) := by
  by_cases he : anc q (i,x) = z
  · subst z; exact Or.inr (self p h)
  change k ∈ ((t.pal z.1).names (addr z).group).pool (answer p z _) at h
  rw [answer,if_neg he] at h
  change k = if z.1 = i then t.e i (an q x) else (q,x.1) at h
  split at h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h

theorem anchorList (i : I) (q : P) (x : Pos) :
    Has (concert p) (anc q (i,x)) (t.allow i (an q x)) := by
  intro z k h
  rcases anchorColor p q i x z h with rfl|rfl|rfl
  · exact ht.deflt _ _ _
  · exact (ht.goes _ _).1
  · exact (ht.goes _ _).2

theorem guardList (i : I) (q : Call I) : Has (concert p) (guardAt i q) (t.pins i q) := by
  intro z k h
  rcases guardCases p ht h with ⟨_,e⟩|⟨_,e⟩
  · exact Or.inr e
  exact Or.inl e

theorem envelope (i : I) (g : Key I P R T) (j) :
    Has (concert p) (cell i g j) (t.protectedSet i g) := by
  intro z k h
  rcases g with (⟨q,x⟩|q|⟨a,l⟩)|d
  · exact permitted ((ctlBoard p ht).ok z q (i,x) k h)
  · exact guardList p ht i q z h
  · by_cases e : z.1 = t.other i
    · exact Or.inl (lastLive p (a := a) (j := l) e h)
    rcases lastSleep p ht (a := a) (j := l) e h with rfl|⟨_,m,rfl⟩
    · exact Or.inl (Or.inl rfl)
    exact Or.inr ⟨_,_,e,rfl⟩
  · by_cases e : z.1 = t.other i
    · exact Or.inl (p.ok _ _ _ _ (regLive p (d := d) (j := j) e h))
    obtain ⟨m,rfl⟩ := regSleep p ht (d := d) (j := j) e h
    exact Or.inr ⟨_,_,e,rfl⟩

theorem offers (i : I) (g : Key I P R T) (j) :
    Enforced (ctlBoard p ht) i (cell i g j) (t.allow i g) := by
  rcases g with (⟨q,x⟩|q|⟨a,l⟩)|d
  · exact ⟨_,anchorList p ht i q x,t.card _ _,fun _ hk no => (no hk).elim⟩
  · change Enforced _ _ (guardAt i q) (t.allow i (gu q))
    exact ⟨t.allow i (gu q),by rw [ht.guardL]; exact guardList p ht i q,t.card i (gu q),fun _ hk no => (no hk).elim⟩
  · exact lastBudget p ht i a l i _ (ht.offLast _ _ _) (fun b _ => ht.offRent _ _ _ b)
  · exact regBudget p ht i d j (t.cheap (t.other i) d) Set.Subset.rfl
      (fun _ he _ h => p.ok _ _ _ _ (regLive p he h)) i _ (ht.inside _ _)
      (fun l _ => ht.offGrid _ _ l)

theorem joined (h : I) (a : R) {j l : Option T} (ne : j ≠ l) :
    (play (concert p)).Adj (lastV h a j) (lastV h a l) := by
  intro z
  by_cases e : z.1 = t.other h
  · change Supports _ (answer p z _) (answer p z _)
    rw [lastRun p e,lastRun p e]
    exact Or.inl (.endPair _ ne)
  apply apart
  intro k hx hy
  rcases lastSleep p ht (i := h) (a := a) (j := j) e (z := z) (k := k) hx with
      eq|⟨hz,m,eq⟩ <;>
    rcases lastSleep p ht (i := h) (a := a) (j := l) e (z := z) (k := k) hy with
      eq'|⟨hz',m',eq'⟩
  · exact ne ((t.pal _).beta.injective (eq.symm.trans eq'))
  · exact ht.diag _ _ _ _ (eq.symm.trans eq')
  · exact ht.diag _ _ _ _ (eq'.symm.trans eq)
  · have hh := hz.symm.trans hz'
    simp [lastV,ne] at hh

def finalSet (i : I) : Final (ctlBoard p ht) i where
  B := lastV (t.other i)
  beta := (t.pal i).beta
  ink := (t.pal i).ink
  lastList := fun a j => lastBudget p ht (t.other i) a j i _
    (by rw [t.invol]; exact Set.Subset.rfl) (fun _ ne => (ne (t.invol i).symm).elim)
  clique := fun a _ _ ne => joined p ht _ a ne

omit ht in
theorem groupCell (i : I) (g : Key I P R T) (j : Bool → Fin n) :
    (addr (cell i g j)).group = g := by
  cases g <;> rfl

omit ht in
theorem staticEq {z : Place I P R T n} {i} {h : FixedKey I P R T} (j : Bool → Fin n)
    (hz : z.1 = i) (hg : (addr z).group = .inl h) : cell i (.inl h) j = z := by
  rcases z with ⟨q,r|r⟩
  · obtain rfl : r = h := Sum.inl.inj hg
    exact Prod.ext hz.symm rfl
  · cases hg

omit ht in
theorem gridEq {z : Place I P R T n} {i} {d : Typ P} {j : Bool → Fin n}
    (hz : z.1 = i) (hg : (addr z).group = .inr d)
    (a : (addr z).xy false = j false) (b : (addr z).xy true = j true) : cell i (.inr d) j = z := by
  rcases z with ⟨q,r|⟨r,l⟩⟩
  · cases hg
  · obtain rfl : r = d := Sum.inr.inj hg
    have eq : l = j := funext fun x => by cases x; exact a; exact b
    subst j
    exact Prod.ext hz.symm rfl

def idle (t : Stock I P R T) (i : I) (g : Key I P R T) (y : Bool) :=
  match g with
  | .inl (.inr (.inr (_,j))) => (t.pal (t.other i)).beta j
  | .inl _ => t.e i g
  | .inr d => t.rent i (i,some d.1,if y then 3 else 2)

omit ht in
theorem showIdle {z : Place I P R T n} {i g j} (hz : z.1 = i)
    (ne : cell i g j ≠ z) :
    answer p z (cell i g j) =
      .fixed (idle t i g (decide ((addr z).xy false = j false))) := by
  rw [answer,if_neg ne]
  rcases g with (⟨q,x⟩|q|⟨a,l⟩)|d <;>
    simp [cell,hz,(t.diff i).symm,idle,an,gu]

omit ht in
theorem choices {z : Place I P R T n} {i g j k} (hz : z.1 = i)
    (h : k ∈ HasColor p z (cell i g j)) :
    (cell i g j = z ∧ (k = t.e i g ∨ k = t.f i g)) ∨
      (cell i g j ≠ z ∧ k = idle t i g (decide ((addr z).xy false = j false))) := by
  by_cases he : cell i g j = z
  · subst z
    left
    have hh := self p h
    rw [groupCell,hz] at hh
    exact ⟨rfl,hh⟩
  right
  refine ⟨he,?_⟩
  change k ∈ ((t.pal z.1).names (addr z).group).pool (answer p z _) at h
  rw [showIdle p hz he] at h
  exact h

theorem legal {z : Place I P R T n} {i} (hz : z.1 = i) (g j) :
    HasColor p z (cell i g j) ⊆ t.allow i g := by
  intro k h
  rcases choices p hz h with ⟨_,rfl|rfl⟩|⟨_,rfl⟩
  · exact (ht.goes _ _).1
  · exact (ht.goes _ _).2
  rcases g with (⟨q,x⟩|q|⟨a,l⟩)|d
  · exact (ht.goes _ _).1
  · exact (ht.goes _ _).1
  · exact ht.offLast _ a _ (Or.inl rfl)
  · exact ht.offGrid i d _

theorem target {z : Place I P R T n} {i} (hz : z.1 = i) (g j) :
    ((addr z).group = g ∧ answer p z (cell i g j) = .first t.idx) ∨
    (t.f i g ∉ HasColor p z (cell i g j) ∧
      ((addr z).group = g → t.e i g ∉ HasColor p z (cell i g j))) := by
  by_cases h : cell i g j = z
  · rw [h,answer,if_pos rfl]
    exact Or.inl ⟨by rw [← h]; exact groupCell _ _ _,rfl⟩
  have hh {k} (m : k ∈ HasColor p z (cell i g j)) :=
    ((choices p hz m).resolve_left (fun l => h l.1)).2
  have neq (b : Bool) : t.f i g ≠ idle t i g b := by
    rcases g with (⟨q,x⟩|q|⟨a,l⟩)|d
    · exact (((t.pal i).names (an q x)).os _ _).symm
    · exact (((t.pal i).names (gu q)).os _ _).symm
    · rw [show Sum.inl (.inr (.inr (a,l))) = cl (I := I) (P := P) a l from rfl,ht.lastF]
      exact (ht.diag _ _ _ _).symm
    · rw [ht.gridF]
      intro eq
      have e := (t.inj eq).2
      simp at e
      split at e <;> contradiction
  refine Or.inr ⟨fun m => neq _ (hh m),fun e m => ?_⟩
  have ev := hh m
  cases g with
  | inl f => exact h (staticEq j hz e)
  | inr d =>
    rw [ht.gridE] at ev
    have hy := (t.inj ev).2
    simp at hy
    split at hy <;> contradiction

theorem noTest {z : Place I P R T n} {i} (hz : z.1 = i) (g) (hg : (addr z).group = g)
    (j k) : (t.pal i).beta k ∉ HasColor p z (cell i g j) := by
  intro mem
  have hn := (ht.nt i g k i (i,none,0)).2
  rcases choices p hz mem with ⟨_,e|e⟩|⟨ne,e⟩
  · exact hn.1 e.symm
  · exact hn.2 e.symm
  cases g with
  | inl f => exact ne (staticEq j hz hg)
  | inr d => exact ht.diag _ _ _ _ e

omit ht in
theorem deny (i : I) (g : Key I P R T) (j : Bool → Fin n) (k : Col P)
    (he : k ≠ t.e i g) (hf : k ≠ t.f i g) :
    ∃ d, ∀ z : Place I P R T n, z.1 = i → (addr z).group = g →
      (addr z).xy d = j d → k ∉ HasColor p z (cell i g j) := by
  have idleOnly {z : Place I P R T n} (hz : z.1 = i) (h : k ∈ HasColor p z (cell i g j)) :=
    (choices p hz h).resolve_left fun x => x.2.elim he hf
  cases g with
  | inl f =>
    exact ⟨false,fun _ hz hg _ h => (idleOnly hz h).1 (staticEq j hz hg)⟩
  | inr d =>
    by_cases hk : k = t.rent i (i,some d.1,3)
    · refine ⟨true,fun z hz hg hy h => ?_⟩
      obtain ⟨ne,eq⟩ := idleOnly hz h
      by_cases ha : (addr z).xy false = j false
      · exact ne (gridEq hz hg ha hy)
      simp only [idle,ha,decide_false,Bool.false_eq_true,if_false] at eq
      exact (by decide : (3 : Bits) ≠ 2) (congrArg (fun q => q.2.2) (t.inj (hk.symm.trans eq)).2)
    refine ⟨false,fun z hz _ hx h => hk ?_⟩
    simpa [idle,hx] using (idleOnly hz h).2

def table (i : I) : Square (ctlBoard p ht) i (Key I P R T) n where
  toPalette := t.pal i
  cells := cell i
  point := addr
  base := finalSet p ht i
  room := inferInstance
  group := ⟨gu (i,none,0)⟩
  labels := t.allow i
  given := offers p ht i
  ev := t.noDis i
  clean := t.noWork i
  spareOff := t.can i
  work := t.env i
  st := fun z h => by
    change z.1 = i at h
    subst i
    rfl
  mainLast := fun z h a j => lastRun p (i := t.other i)
    (show z.1 = t.other (t.other i) from (show z.1 = i from h).trans (t.invol i).symm) a j
  inks := rfl
  betas := fun _ => rfl
  legal := fun _ he => legal p ht he
  target := fun _ he => target p ht he
  noTest := fun _ he => noTest p ht he
  deny := fun g j k _ ne nf => Or.inr (deny p i g j k ne nf)

def offSet (t : Stock I P R T) (i : I) (u : Class) : Set (Place I P R T n) :=
  {x | ∃ (d : Typ P) (j : Bool → Fin n), d.1.1 = u ∧ x = reg (t.other i) d j}

theorem idleFee {z : Place I P R T n} {i : I} {d j k} (ne : z.1 ≠ i)
    (h : k ∈ HasColor p z (reg (t.other i) d j)) :
    k ∈ t.fees (t.other i) (some d.1) := by
  have nz : z.1 ≠ t.other (t.other i) := by rwa [t.invol]
  obtain ⟨l,rfl⟩ := regSleep p ht nz h
  exact ⟨_,_,nz,rfl⟩

def serve (i : I) : Supply (table p ht i) where
  sleep := offSet t i
  internal := by
    rintro u v ne _ ⟨d,j,rfl,rfl⟩ _ ⟨d',j',rfl,rfl⟩ z h
    apply Set.disjoint_left.mpr
    intro k hx hy
    obtain ⟨x,l,_,a⟩ := idleFee p ht (i := i) h hx
    obtain ⟨y,m,_,b⟩ := idleFee p ht (i := i) h hy
    have eq := (t.inj (a.symm.trans b)).2
    exact ne (congrArg Prod.fst (Option.some.inj (Prod.mk.inj (Prod.mk.inj eq).2).1))
  sink := by
    rintro u _ ⟨d,j,rfl,rfl⟩ a l z h
    apply Set.disjoint_left.mpr
    intro k hx hy
    obtain ⟨x,m,_,rfl⟩ := idleFee p ht (i := i) h hx
    have hz : z.1 ≠ t.other (t.other i) := by rw [t.invol]; exact h
    rcases lastSleep p ht (a := a) (j := l) hz hy with e|⟨_,k,e⟩
    · exact ht.diag _ _ _ _ e.symm
    · cases (Prod.mk.inj (Prod.mk.inj (t.inj e).2).2).1
  supply := by
    intro u g L f hl lim hk hn
    obtain ⟨k,hk'⟩ := hl
    obtain ⟨q,j,eq,absent,co⟩ := p.rich i u g k f lim (fun x => (hk x).trans hk') hn
    let d : Typ P := ((u,q),k)
    refine ⟨reg (t.other i) d j,⟨d,j,rfl,rfl⟩,?_,?_,?_⟩
    · apply regBudget p ht _ _ _ L _ _ i L Set.Subset.rfl (fun _ e => (e (t.invol i).symm).elim)
      · rw [t.invol]
        intro x hx
        refine ⟨hk' hx,?_⟩
        rcases hk' hx with rfl | hc
        · exact absent
        rintro ⟨l,b,_,he⟩
        exact ht.core i l _ (he ▸ hc)
      · intro z h x hx
        have hl := regLive p h hx
        rw [t.invol,show p.role i d j = f from eq] at hl
        exact hk _ hl
    · intro z h
      have hz : z.1 = t.other (t.other i) := by rw [t.invol]; exact h
      change answer p z _ = _
      rw [regRun p hz,t.invol,show p.role i d j = f from eq]
      rfl
    intro z h l
    exact Set.disjoint_left.mpr fun _ hx hy =>
      Set.disjoint_left.mp co (idleFee p ht (i := i) h hx) (envelope p ht i g l z hy)

omit ht [Nonempty (Fin n)] in
theorem network [Fintype I] [Nonempty I] [Fintype P] [Fintype R] [Fintype T]
    (v : Valid t) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (H : SimpleGraph W)
      (F : Frame H P I), Network F R T := by
  obtain ⟨m,hn,⟨e⟩⟩ := bigSquare I P R T
  let p' := build v e
  let b := ctlBoard p' v
  have fk : Fintype (Key I P R T) := Fintype.ofFinite _
  have fw : Fintype (Place I P R T m) := Fintype.ofFinite _
  let i := Classical.arbitrary I
  exact ⟨_,fw,⟨guardAt i (i,none,0)⟩,_,frame b,
    realize b (fun j => ⟨_,fk,m,table p' v j,⟨serve p' v j⟩⟩)⟩

end Stock

/- Realize the palette hypotheses inside P times Hue. The codebook
uses a number of blocks linear in the sizes of R and T once the modes
are fixed. The first factor can supply that many blocks. -/

namespace Store

abbrev Work (R : Type) := Fin 3 ⊕ (CopyId × Option (Option R))
abbrev Codebook (I R T : Type) :=
  Option ((I × Call I) ⊕ (Option T ⊕ T) ⊕ I × Work R)

def cap (I : Type) [Fintype I] : ℕ :=
  Fintype.card I * (Fintype.card I * (7*6*4+4)) + 10 + Fintype.card I * 30

theorem findBook [Fintype I] [Fintype R] [Fintype T] [Fintype P]
    (h : cap I * (Fintype.card R + Fintype.card T + 1) ≤ Fintype.card P) :
    Nonempty (Codebook I R T ↪ P) := by
  apply Function.Embedding.nonempty_of_card_le
  refine le_trans ?_ h
  simp only [cap,Codebook,Work,Call,Rack,Bits,Class,SortId,CopyId,Fintype.card_option,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  let i := Fintype.card I
  let r := Fintype.card R
  let t := Fintype.card T
  nlinarith only [Nat.zero_le (i*i*r),Nat.zero_le (i*i*t),Nat.zero_le (i*i),
    Nat.zero_le (i*r),Nat.zero_le (i*t),Nat.zero_le i,Nat.zero_le r,Nat.zero_le t]

def chalk : Hue := (true,0,0,0)

def column (q : Fin 10) : Alt :=
  ⟨fun j => (0,j,q),fun _ _ e => congrArg (fun x => x.2.1) e⟩

def shelf (x : Hue) := x.2.2.2

theorem narrowFive {S : Set (Col P)} (x y u v w : Hue)
    (h : ∀ c ∈ S, c.2 = x ∨ c.2 = y ∨ c.2 = u ∨ c.2 = v ∨ c.2 = w) : Narrow S := by
  intro p b
  have size (a b c d e : Fin 10) :
      ({a,b,c,d,e} : Finset (Fin 10)).card < (Finset.univ : Finset (Fin 10)).card := by
    have ha := Finset.card_insert_le a ({b,c,d,e} : Finset (Fin 10))
    have hb := Finset.card_insert_le b ({c,d,e} : Finset (Fin 10))
    have hc := Finset.card_insert_le c ({d,e} : Finset (Fin 10))
    have hd := Finset.card_insert_le d ({e} : Finset (Fin 10))
    rw [Finset.card_singleton] at hd
    rw [Finset.card_univ,Fintype.card_fin]; omega
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (size (shelf x) (shelf y) (shelf u) (shelf v) (shelf w))
  refine ⟨column k,fun j hj => hk ?_⟩
  have same : shelf (b,column k j) = k := rfl
  rcases h _ hj with rfl|rfl|rfl|rfl|rfl <;> simp [same]

theorem narrowTwo {S : Set (Col P)} (y : Hue) (h : ∀ c ∈ S, c.2 = chalk ∨ c.2 = y) :
    Narrow S :=
  narrowFive chalk y y y y fun c m => (h c m).imp_right Or.inl

theorem twoOut (x : Pos) : ∃ i j, i ≠ j ∧ swapTo x i ≠ chalk ∧ swapTo x j ≠ chalk := by
  have inj : Function.Injective (swapTo x) :=
    fun _ _ e => x.2.injective (congrArg Prod.snd e)
  by_cases a : swapTo x 0 = chalk
  · exact ⟨1,2,by decide,
      fun h => (by decide : (1 : Fin 3) ≠ 0) (inj (h.trans a.symm)),
      fun h => (by decide : (2 : Fin 3) ≠ 0) (inj (h.trans a.symm))⟩
  by_cases b : swapTo x 1 = chalk
  · exact ⟨0,2,by decide,a,fun h =>
      (by decide : (2 : Fin 3) ≠ 1) (inj (h.trans b.symm))⟩
  exact ⟨0,1,by decide,a,b⟩

def altE (x : Pos) := (twoOut x).choose
def altF (x : Pos) := (twoOut x).choose_spec.choose

theorem altGood (x : Pos) : swapTo x (altE x) ≠ swapTo x (altF x) ∧
    swapTo x (altE x) ≠ chalk ∧ swapTo x (altF x) ≠ chalk := by
  have h := (twoOut x).choose_spec.choose_spec
  exact ⟨fun e => h.1 (x.2.injective (congrArg Prod.snd e)),h.2⟩

def ua : Pos := ((false,0,0,0),line 0)
def va : Pos := ((false,1,0,0),line 0)

theorem missing {D : Type} (f : D → CopyId) (a b : D) :
    ∃ c : CopyId, c ≠ f a ∧ c ≠ f b := by
  obtain ⟨c,_,h⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({f a,f b} : Finset CopyId).card < (Finset.univ : Finset CopyId).card by
      have := Finset.card_insert_le (f a) ({f b} : Finset CopyId)
      rw [Finset.card_singleton] at this
      rw [Finset.card_univ,Fintype.card_fin]; omega)
  exact ⟨c,by simpa using h⟩

structure Materials (I P R T : Type) where
  idx : R
  phi : Codebook I R T ↪ P
  other : I → I
  invol : ∀ i, other (other i) = i
  diff : ∀ i, other i ≠ i
  spare : Spare I

variable (m : Materials I P R T)

def ctl : P := m.phi none
def rent (i : I) (q : Call I) : Col P := (m.phi (some (.inl (i,q))),chalk)
def test (t : Option T ⊕ T) : Col P := (m.phi (some (.inr (.inl t))),chalk)
def work (i : I) (x : Work R) : Col P := (m.phi (some (.inr (.inr (i,x)))),chalk)
def core (i : I) : Set (Col P) := Set.range (test m) ∪ Set.range (work m i)

def tests (j : Option T) : Set (Col P) :=
  insert (test m (.inl j)) (Set.range (fun t => test m (.inr t)))

theorem byRent {i j q r} (e : rent m i q = rent m j r) : i = j ∧ q = r :=
  Prod.mk.inj (Sum.inl.inj (Option.some.inj (m.phi.injective (congrArg Prod.fst e))))

theorem byTest {x y} (e : test m x = test m y) : x = y :=
  Sum.inl.inj (Sum.inr.inj (Option.some.inj (m.phi.injective (congrArg Prod.fst e))))

theorem byWork {i j x y} (e : work m i x = work m j y) : i = j ∧ x = y :=
  Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Option.some.inj (m.phi.injective (congrArg Prod.fst e)))))

theorem rentCtl (i q) : (rent m i q).1 ≠ ctl m := by
  intro h; cases m.phi.injective h

theorem testCtl (j) : (test m j).1 ≠ ctl m := by
  intro h; cases m.phi.injective h

theorem workCtl (i k) : (work m i k).1 ≠ ctl m := by
  intro h; cases m.phi.injective h

theorem rt (i k j) : rent m i k ≠ test m j := by
  intro h; cases m.phi.injective (congrArg Prod.fst h)

theorem rwk (i k j x) : rent m i k ≠ work m j x := by
  intro h; cases m.phi.injective (congrArg Prod.fst h)

theorem wt (i k j) : work m i k ≠ test m j := by
  intro h; cases m.phi.injective (congrArg Prod.fst h)

theorem testsSub (i j) : tests m j ⊆ core m i := by
  rintro k (rfl|⟨t,rfl⟩)
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inl ⟨_,rfl⟩

theorem white {i k} (h : k ∈ core m i) : k.2 = chalk := by
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl

theorem rentCore (i j q) : rent m j q ∉ core m i := by
  rintro (⟨_,e⟩|⟨_,e⟩)
  · exact rt m _ _ _ e.symm
  · exact rwk m _ _ _ _ e.symm

theorem workCore (i x) : work m i x ∉ core m (m.other i) := by
  rintro (⟨_,e⟩|⟨_,e⟩)
  · exact wt m _ _ _ e.symm
  · exact m.diff _ (byWork m e).1

def fees (i : I) (d : Option SortId) : Set (Col P) :=
  {k | ∃ j b, j ≠ m.other i ∧ k = rent m j (i,d,b)}

def per (i : I) (d : Option SortId) : Set (Col P) :=
  Set.range (fun l => rent m i (i,d,l))

def allow (i : I) : Key I P R T → Set (Col P)
  | .inl (.inl (p,x)) => {k | k.1 = p ∧ Accept x k.2}
  | .inl (.inr (.inl q)) => {rent m i q,(ctl m,ua.1),(ctl m,va.1)}
  | .inl (.inr (.inr (_,j))) => tests m j ∪ per m i none
  | .inr d => insert d.2 (core m (m.other i)) ∪ per m i (some d.1)

def danger (i : I) : Key I P R T → P
  | .inl (.inl (p,_)) => p
  | .inl (.inr (.inl q)) => (rent m i q).1
  | .inl (.inr (.inr _)) => ctl m
  | .inr d => d.2.1

def readW (p : P) : CopyId :=
  match Function.invFun m.phi p with
  | some (.inr (.inr (_,.inr (u,_)))) => u
  | _ => 0

def readR (p : P) : CopyId :=
  match Function.invFun m.phi p with
  | some (.inl (_,_,some (_,u),_)) => u
  | _ => 0

theorem readPhi (a) : Function.invFun m.phi (m.phi a) = a :=
  Function.leftInverse_invFun m.phi.injective a

theorem readWork (i u x) : readW m (work m i (.inr (u,x))).1 = u := by
  simp only [readW,work,readPhi]

theorem readRent (i j d u x) : readR m (rent m i (j,some (d,u),x)).1 = u := by
  simp only [readR,rent,readPhi]

def pair (i : I) : Key I P R T → Col P × Col P
  | .inl (.inl (p,x)) => ((p,swapTo x (altE x)),(p,swapTo x (altF x)))
  | .inl (.inr (.inl _)) => ((ctl m,ua.1),(ctl m,va.1))
  | .inl (.inr (.inr _)) => (rent m i (i,none,0),rent m i (i,none,1))
  | .inr d => (rent m i (i,some d.1,0),rent m i (i,some d.1,1))

theorem pairOk (i : I) (g : Key I P R T) :
    (pair m i g).1 ∈ allow m i g ∧ (pair m i g).2 ∈ allow m i g := by
  rcases g with (⟨p,x⟩|q|⟨a,j⟩)|d
  · exact ⟨⟨rfl,Or.inr ⟨_,rfl⟩⟩,⟨rfl,Or.inr ⟨_,rfl⟩⟩⟩
  · exact ⟨Or.inr (Or.inl rfl),Or.inr (Or.inr rfl)⟩
  · exact ⟨Or.inr ⟨0,rfl⟩,Or.inr ⟨1,rfl⟩⟩
  · exact ⟨Or.inr ⟨0,rfl⟩,Or.inr ⟨1,rfl⟩⟩

theorem pairSep (i : I) (g : Key I P R T) : (pair m i g).1 ≠ (pair m i g).2 := by
  rcases g with (⟨p,x⟩|q|⟨a,j⟩)|d
  · exact fun e => (altGood x).1 (congrArg Prod.snd e)
  · exact fun e => (show ua.1 ≠ va.1 by decide) (congrArg Prod.snd e)
  · intro e
    exact (by decide : (0 : Bits) ≠ 1) (congrArg (fun x => x.2.2) (byRent m e).2)
  · intro e
    exact (by decide : (0 : Bits) ≠ 1) (congrArg (fun x => x.2.2) (byRent m e).2)

theorem pairTest (i : I) (g : Key I P R T) (y) :
    (pair m i g).1 ≠ test m y ∧ (pair m i g).2 ≠ test m y := by
  rcases g with (⟨p,x⟩|q|⟨a,j⟩)|d
  · exact ⟨fun e => (altGood x).2.1 (congrArg Prod.snd e),
      fun e => (altGood x).2.2 (congrArg Prod.snd e)⟩
  · exact ⟨fun e => testCtl m _ (congrArg Prod.fst e.symm),
      fun e => testCtl m _ (congrArg Prod.fst e.symm)⟩
  · exact ⟨rt m _ _ _,rt m _ _ _⟩
  · exact ⟨rt m _ _ _,rt m _ _ _⟩

theorem slim (i : I) (g : Key I P R T) : Narrow (allow m i g) := by
  rcases g with (⟨p,x⟩|q|⟨a,j⟩)|d
  · apply narrowFive x.1 (swapTo x 0) (swapTo x 1) (swapTo x 2) chalk
    rintro c ⟨_,hc|⟨l,h⟩⟩
    · exact Or.inl hc
    fin_cases l
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · apply narrowFive chalk ua.1 va.1 chalk chalk
    intro c h
    change c ∈ ({rent m i q,(ctl m,ua.1),(ctl m,va.1)} : Set _) at h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    exact Or.inr (Or.inr (Or.inl rfl))
  · apply narrowTwo chalk
    rintro c (h|⟨l,rfl⟩)
    · exact Or.inl (white m (testsSub m i j h))
    exact Or.inl rfl
  · apply narrowTwo d.2.2
    rintro c ((hc|h)|⟨l,rfl⟩)
    · exact Or.inr (congrArg Prod.snd hc)
    · exact Or.inl (white m h)
    exact Or.inl rfl

def word (i : I) (g : Key I P R T) (x : Option (Option R)) : Col P :=
  let p := danger m i g
  work m i (.inr ((missing (readW m) p p).choose,x))

theorem wordInj (i g) : Function.Injective (word m i g) :=
  fun _ _ e => (Prod.mk.inj (Sum.inr.inj (byWork m e).2)).2

theorem exclude (i : I) (g : Key I P R T) (x) : word m i g x ∉ allow m i g := by
  have ne : (word m i g x).1 ≠ danger m i g := by
    intro e
    have h := congrArg (readW m) e
    unfold word at h
    exact (missing (readW m) (danger m i g) _).choose_spec.1 ((readWork m _ _ _).symm.trans h)
  have h : word m i g x ∉ core m (m.other i) := workCore m _ _
  have nr (j q) : word m i g x ≠ rent m j q := (rwk m _ _ _ _).symm
  rcases g with (⟨p,y⟩|q|⟨a,j⟩)|d
  · exact fun l => ne l.1
  · rintro (he|he|he)
    · exact ne (congrArg Prod.fst he)
    · exact workCtl m _ _ (congrArg Prod.fst he)
    exact workCtl m _ _ (congrArg Prod.fst (show _ = (ctl m,va.1) from he))
  · rintro (l|⟨_,eq⟩)
    · exact h (testsSub m _ _ l)
    exact nr _ _ eq.symm
  · rintro ((he|l)|⟨_,eq⟩)
    · exact ne (congrArg Prod.fst he)
    · exact h l
    exact nr _ _ eq.symm

def off (i : I) (g : Key I P R T) (a : R) :=
  if a = m.idx then (pair m i g).1 else word m i g (some (some a))

def onC (i : I) (g : Key I P R T) (a : R) :=
  if a = m.idx then (pair m i g).2 else word m i g (some none)

theorem firstNe (i g x) : word m i g x ≠ (pair m i g).1 :=
  fun e => exclude m i g x (e.symm ▸ (pairOk m i g).1)

theorem secondNe (i g x) : word m i g x ≠ (pair m i g).2 :=
  fun e => exclude m i g x (e.symm ▸ (pairOk m i g).2)

theorem offInj (i g) : Function.Injective (off m i g) := by
  intro a b h
  unfold off at h
  split_ifs at h
  · exact ‹a = m.idx›.trans ‹b = m.idx›.symm
  · exact (firstNe m _ _ _ h.symm).elim
  · exact (firstNe m _ _ _ h).elim
  exact Option.some.inj (Option.some.inj (wordInj m i g h))

theorem offOn (i g a b) : off m i g a ≠ onC m i g b := by
  unfold off onC
  split_ifs
  · exact pairSep m _ _
  · exact (firstNe m _ _ _).symm
  · exact secondNe m _ _ _
  exact fun e => by cases Option.some.inj (wordInj m i g e)

theorem offTest (i g a k) : off m i g a ≠ test m k := by
  unfold off
  split
  · exact (pairTest m _ _ _).1
  exact wt m _ _ _

theorem onTest (i g a k) : onC m i g a ≠ test m k := by
  unfold onC
  split
  · exact (pairTest m _ _ _).2
  exact wt m _ _ _

def beta : Option T ↪ Col P :=
  ⟨fun j => test m (.inl j),fun _ _ e => Sum.inl.inj (byTest m e)⟩

def ink : T ↪ Col P :=
  ⟨fun j => test m (.inr j),fun _ _ e => Sum.inr.inj (byTest m e)⟩

def names (i : I) (g : Key I P R T) : Names (Col P) R T where
  off := ⟨off m i g,offInj m i g⟩
  onC := onC m i g
  beta := beta m
  ink := ink m
  os := offOn m i g
  ob := fun a _ => offTest m i g a _
  fb := fun a _ => onTest m i g a _
  fi := fun a _ => onTest m i g a _
  bi := fun _ _ h => by cases byTest m h

def pal (i : I) : Palette P R T (Key I P R T) where
  core := core m i
  low := work m i (.inl 0)
  high := work m i (.inl 1)
  go := work m i (.inl 2)
  dis g := word m i g none
  names := names m i
  beta := beta m
  ink := ink m
  hiLo h := (by decide : (1 : Fin 3) ≠ 0) (Sum.inl.inj (byWork m h).2)
  goLo h := (by decide : (2 : Fin 3) ≠ 0) (Sum.inl.inj (byWork m h).2)
  goHi h := (by decide : (2 : Fin 3) ≠ 1) (Sum.inl.inj (byWork m h).2)
  dg _ h := by cases (byWork m h).2
  dl _ h := by cases (byWork m h).2
  dh _ h := by cases (byWork m h).2
  inside := ⟨Or.inr ⟨_,rfl⟩,Or.inr ⟨_,rfl⟩,Or.inr ⟨_,rfl⟩,fun _ => Or.inr ⟨_,rfl⟩⟩
  bb _ := rfl
  ii _ := rfl
  bet _ := Or.inl ⟨_,rfl⟩

def stock : Stock I P R T where
  idx := m.idx
  ctl := ctl m
  other := m.other
  invol := m.invol
  diff := m.diff
  room := m.spare
  pal := pal m
  rent := rent m
  inj := byRent m
  out := rentCtl m
  allow := allow m
  noDis i g := exclude m i g none
  noWork i g a ne := by
    change off m i g a ∉ _
    rw [off,if_neg ne]
    exact exclude m _ _ _
  can i g a := by
    change word m i g none ≠ off m i g a
    unfold off
    split
    · exact firstNe m _ _ _
    exact fun e => by cases wordInj m i g e
  env i g a ne := by
    change off m i g a ∈ core m i ∧ onC m i g a ∈ core m i
    rw [off,onC,if_neg ne,if_neg ne]
    exact ⟨Or.inr ⟨_,rfl⟩,Or.inr ⟨_,rfl⟩⟩
  guardU := ua
  guardV := va
  left := rfl
  right := rfl
  card := slim m

theorem eEq (i g) : (stock m).e i g = (pair m i g).1 :=
  if_pos (show m.idx = m.idx from rfl)

theorem fEq (i g) : (stock m).f i g = (pair m i g).2 :=
  if_pos (show m.idx = m.idx from rfl)

theorem few : ∀ (h : I × Option SortId) (d : Set (Col P)), Disjoint d ((stock m).fees h.1 h.2) →
    ((∃ j, h.2 = none ∧ d = (stock m).tests ((stock m).other h.1) j) ∨
     (∃ a : Typ P, h.2 = some a.1 ∧ d ⊆ (stock m).cheap ((stock m).other h.1) a)) →
    Narrow ((stock m).useAt h.1 h.2 d) := by
  intro ⟨i,d⟩ s _ u
  rcases u with ⟨j,_,rfl⟩|⟨a,_,ha⟩
  · apply narrowTwo chalk
    rintro k (hk|⟨l,b,_,rfl⟩)
    · exact Or.inl (white m (testsSub m i j hk))
    exact Or.inl rfl
  · apply narrowTwo a.2.2
    rintro k (hk|⟨l,b,_,rfl⟩)
    · rcases (ha hk).1 with eq|he
      · exact Or.inr (congrArg Prod.snd eq)
      exact Or.inl (white m he)
    exact Or.inl rfl

theorem pick : ∀ i u g k, ∃ q, k ∉ (stock m).fees ((stock m).other i) (some (u,q)) ∧
    Disjoint ((stock m).fees ((stock m).other i) (some (u,q))) ((stock m).protectedSet i g) := by
  intro i u g k
  obtain ⟨q,hk,hd⟩ := missing (readR m) k.1 (danger m i g)
  have diff (j : I) (b : Bits) :
      (rent m j (m.other i,some (u,q),b)).1 ≠ danger m i g :=
    fun e => hd ((readRent m j (m.other i) u q b).symm.trans (congrArg (readR m) e))
  refine ⟨q,?_,Set.disjoint_left.mpr ?_⟩
  · rintro ⟨j,b,_,e⟩
    exact hk ((readRent m j (m.other i) u q b).symm.trans
      (congrArg (fun c : Col P => readR m c.1) e.symm))
  rintro c ⟨j,b,_,rfl⟩
  have no {d : Option SortId} :
      rent m j (m.other i,some (u,q),b) ∉ (stock m).fees i d := by
    rintro ⟨l,a,_,eq⟩
    exact m.diff i (Prod.mk.inj (byRent m eq).2).1
  rcases g with (⟨p,x⟩|v|⟨a,l⟩)|z
  · exact fun hx => diff j b hx.1
  · change rent m j (m.other i,some (u,q),b) ∉
      ({rent m i v,(ctl m,ua.1),(ctl m,va.1)} : Set _)
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (e|e|e)
    · exact diff j b (congrArg Prod.fst e)
    · exact rentCtl m _ _ (congrArg Prod.fst e)
    exact rentCtl m _ _ (congrArg Prod.fst e)
  · rintro (h|h)
    · exact rentCore m (m.other i) _ _ (testsSub m (m.other i) l h)
    exact no h
  · rintro (h|h)
    · rcases h.1 with e|he
      · exact diff j b (congrArg Prod.fst e)
      exact rentCore m (m.other i) _ _ he
    exact no h

theorem valid : Stock.Valid (stock m) where
  goes i g := by rw [eEq,fEq]; exact pairOk m i g
  alt i p x k h := by
    rw [eEq,fEq] at h
    rcases h with rfl|h
    · exact ⟨altE x,rfl⟩
    exact ⟨altF x,h⟩
  deflt _ _ _ := ⟨rfl,Or.inl rfl⟩
  guardE i q := eEq m i (gu q)
  guardF i q := fEq m i (gu q)
  guardL _ _ := rfl
  lastE i a j := eEq m i (cl a j)
  lastF i a j := fEq m i (cl a j)
  gridE i d := eEq m i (.inr d)
  gridF i d := fEq m i (.inr d)
  offGrid _ _ a := Or.inr ⟨a,rfl⟩
  offRent _ _ _ l := Or.inr ⟨l,rfl⟩
  offLast _ _ _ := fun _ h => Or.inl h
  inside _ _ := fun _ h => Or.inl h.1
  core := rentCore m
  lo _ := Or.inr ⟨_,rfl⟩
  nt i a j l q := by
    rw [eEq,fEq]
    exact ⟨fun h => rentCore m i l q (testsSub m i j h),pairTest m i a (.inl j)⟩
  betaOut _ j := testCtl m (.inl j)
  diag _ j k l := (rt m k l (.inl j)).symm
  small := few m
  copy := pick m

end Store

abbrev Modes (X : Type) := Bool × Option (Option X)

theorem modeSize (X : Type) [Fintype X] :
    Spare (Modes X) ∧ Fintype.card X < Fintype.card (Modes X) := by
  have n : Fintype.card (Modes X) = 2 * (Fintype.card X + 1 + 1) := by
    simp only [Modes,Fintype.card_prod,Fintype.card_option,Fintype.card_bool]
  refine ⟨?_, by omega⟩
  intro i j
  have s := Finset.card_insert_le i ({j} : Finset (Modes X))
  rw [Finset.card_singleton] at s
  obtain ⟨l,_,hl⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset (Modes X)).card < (Finset.univ : Finset (Modes X)).card by
      rw [Finset.card_univ]; omega)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hl
  exact ⟨l,Ne.symm hl.1,hl.2⟩

def toggle {X : Type} (x : Modes X) : Modes X := (!x.1,x.2)

theorem toggleTwice {X : Type} (x : Modes X) : toggle (toggle x) = x := by
  simp [toggle]

theorem toggleNe {X : Type} (x : Modes X) : toggle x ≠ x := by
  rcases x with ⟨b,j⟩
  cases b <;> simp [toggle]

end Factory

open Classical Lock Factory in
theorem makeNetwork :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I), Spare I ∧ Many (I := I) ∧
    ∃ C : ℕ, ∀ (R T P : Type) [Fintype R] [Fintype T] [Fintype P],
    Nonempty R → Nonempty T → Nonempty P →
    C * (Fintype.card R + Fintype.card T + 1) ≤ Fintype.card P →
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (H : SimpleGraph W)
      (F : Frame H P I), Network F R T := by
  let I := Modes (Pos → Hue)
  obtain ⟨s,m⟩ := modeSize (Pos → Hue)
  refine ⟨I,inferInstance,inferInstance,s,m,Store.cap I,?_⟩
  intro R T P fr ft fp nr _ _ size
  obtain ⟨emb⟩ := Store.findBook (I := I) (R := R) (T := T) (P := P) size
  let t : Store.Materials I P R T := ⟨Classical.choice nr,emb,toggle,toggleTwice,toggleNe,s⟩
  exact Stock.network (Store.valid t)

/- Choose the mode set and the linear bound before constructing G.
Once G fixes R, T and P, construct H and apply the two translations. -/

theorem main_proof :
    ∃ (V₁ V₂ : Type) (_ : Fintype V₁) (_ : Fintype V₂)
      (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂),
      1 < Fintype.card (V₁ × V₂) ∧ IsVertexCritical (tensorProd H₁ H₂) := by
  obtain ⟨I, fi, ni, room, m, C, step⟩ := makeNetwork
  obtain ⟨V, R, T, K, fv, fr, ft, fk, nr, nt, nk, size, G, spec, big⟩ := first C (Lock.Flag I) Lock.Hue
  obtain ⟨W, fw, nw, H, F, h⟩ := step R T K nr nt nk size
  exact ⟨V, W, fv, fw, G, H, finish G H spec.large (Lock.compiled F room m spec big h)⟩

end

end OMA.S_mo_457553
theorem OMA.solution : type_of% @OMA.S_mo_457553.main := OMA.S_mo_457553.main_proof
