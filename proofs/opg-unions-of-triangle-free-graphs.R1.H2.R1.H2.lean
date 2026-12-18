import OMAReductions.R_opg_unions_of_triangle_free_graphs_R1_H2_R1

-- Credit: @longvvy

/-!
# Monochromatic triangles for an arbitrary prescribed color type

Based on toktatop's construction in sections 2–8 of
https://github.com/Toktatop/erdos-595/blob/main/Paper/Erdos595-toktatop.md.
The well-order and first-difference arguments adapt @longvvy's local
formalization for opg-unions-of-triangle-free-graphs.R1.H2.

Given a type κ, we first choose the layers using sets of colors in κ.
The rounds of the construction are then indexed by a power set of the
possible records (two projected vertices and a color). If there were no
monochromatic triangle, each round would discard a different record.
The graph can depend on κ and is fixed before seeing the coloring.
-/

noncomputable section
namespace PaletteTriangle
open Function

/-- A copy equipped with a well-order chosen once and for all. -/
def WO (α : Type) := α

def wrap {α : Type} : α ≃ WO α := Equiv.refl _

instance (α : Type) : LinearOrder (WO α) := by
  classical
  exact linearOrderOfSTO WellOrderingRel

instance (α : Type) : WellFoundedLT (WO α) :=
  ⟨WellOrderingRel.isWellOrder.wf⟩

theorem recurse {J : Type} [LinearOrder J] [WellFoundedLT J] {B : J → Type}
    (step : ∀ i : J, (∀ j, j < i → B j) → B i) :
    ∃ f : ∀ i, B i, ∀ i, f i = step i (fun j _ => f j) :=
  ⟨wellFounded_lt.fix step, fun i => wellFounded_lt.fix_eq step i⟩

def Huge (J A : Type) := WO (Set (J → Bool × A))

instance (J A : Type) : LinearOrder (Huge J A) :=
  inferInstanceAs (LinearOrder (WO (Set (J → Bool × A))))

instance (J A : Type) : WellFoundedLT (Huge J A) :=
  inferInstanceAs (WellFoundedLT (WO (Set (J → Bool × A))))

/-- Make the final argument of a test interchangeable with one fixed point.
The comparisons and test values reconstruct the entire greedy sequence. -/
theorem thin {J A : Type} [LinearOrder J] [WellFoundedLT J]
    (T : ∀ i : J, (∀ j, j < i → Huge J A) → Huge J A → A) :
    ∃ (f : J → Huge J A) (u : Huge J A), StrictMono f ∧
      ∀ i, T i (fun j _ => f j) (f i) = T i (fun j _ => f j) u := by
  classical
  let I := Huge J A
  let ok (u : I) (i : J) (p : ∀ j, j < i → I) : Set I :=
    {z | T i p z = T i p u ∧ ∀ j (h : j < i), p j h < u → p j h < z}
  have eligible (u : I) (i : J) (p : ∀ j, j < i → I) : u ∈ ok u i p :=
    ⟨rfl, fun _ _ h => h⟩
  have seq (u : I) := recurse (B := fun _ : J => I)
    (fun i p => wellFounded_lt.min (ok u i p) ⟨u, eligible u i p⟩)
  choose f hf using seq
  let p (u : I) (i : J) := fun (j : J) (_ : j < i) => f u j
  have good (u : I) (i : J) : f u i ∈ ok u i (p u i) := by
    rw [hf u i]
    exact wellFounded_lt.min_mem _ _
  have least (u : I) (i : J) (z : I) (hz : z ∈ ok u i (p u i)) : f u i ≤ z := by
    rw [hf u i]
    exact le_of_not_gt (wellFounded_lt.not_lt_min _ hz)
  let record (u : I) (i : J) : Bool × A := (decide (f u i < u), T i (p u i) u)
  obtain ⟨u,v,he,huv⟩ : ∃ u v, record u = record v ∧ u ≠ v := by
    by_contra! inj
    exact cantor_injective (fun s : Set (J → Bool × A) => record (wrap s))
      (fun _ _ h => wrap.injective (inj _ _ h))
  have bits (j : J) : f u j < u ↔ f v j < v := by
    simpa [record] using congrArg Prod.fst (congrFun he j)
  have same (i : J) : f u i = f v i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have ep : p u i = p v i := funext fun j => funext fun h => ih j h
      have et : T i (p u i) u = T i (p v i) v := congrArg Prod.snd (congrFun he i)
      have eo : ok u i (p u i) = ok v i (p v i) := by
        ext z
        change (T i (p u i) z = T i (p u i) u ∧ ∀ j < i, f u j < u → f u j < z) ↔
          (T i (p v i) z = T i (p v i) v ∧ ∀ j < i, f v j < v → f v j < z)
        rw [et, ep]
        exact and_congr_right fun _ => forall_congr' fun j => forall_congr' fun h => by
          rw [bits j, ih j h]
      exact le_antisymm (least u i _ (eo.symm ▸ good v i)) (least v i _ (eo ▸ good u i))
  have below (j : J) : f u j < u := by
    by_contra h
    exact huv (((least u j _ (eligible u j _)).antisymm (le_of_not_gt h)).symm.trans
      ((same j).trans ((least v j _ (eligible v j _)).antisymm (le_of_not_gt (mt (bits j).mpr h)))))
  exact ⟨f u, u, fun j i h => (good u i).2 j h (below j), fun i => (good u i).1⟩

section Partition
variable {J C : Type} [LinearOrder J] [WellFoundedLT J] [Inhabited C]

abbrev Two (J C : Type) := Huge (Huge J C) (Huge J C → C)
abbrev Three (J C : Type) := Huge (Two J C) (Two J C → Two J C → C)
abbrev Four (J C : Type) := Huge (Three J C) (Three J C → Three J C → Three J C → C)

theorem pairs (c : Two J C → Two J C → C) :
    ∃ (g : J → Two J C) (d : C), StrictMono g ∧ ∀ i j, i < j → c (g i) (g j) = d := by
  obtain ⟨f,u,hf,e⟩ := thin (J := Huge J C) (A := Huge J C → C)
    (fun i p z x => if h : x < i then c (p x h) z else default)
  obtain ⟨g,v,hg,b⟩ := thin (J := J) (A := C) (fun _ _ x => c (f x) u)
  refine ⟨f ∘ g, c (f v) u, hf.comp hg, fun i j h => Eq.trans ?_ (b i)⟩
  simpa only [comp_apply, dif_pos (hg h)] using! congrFun (e (g j)) (g i)

theorem triples (c : Three J C → Three J C → Three J C → C) :
    ∃ (g : J → Three J C) (d : C), StrictMono g ∧
      ∀ i j k, i < j → j < k → c (g i) (g j) (g k) = d := by
  obtain ⟨f,u,hf,e⟩ := thin (J := Two J C) (A := Two J C → Two J C → C)
    (fun i p z x y => if h : x < i ∧ y < i then c (p x h.1) (p y h.2) z else default)
  obtain ⟨g,d,hg,b⟩ := pairs (J := J) (fun x y => c (f x) (f y) u)
  refine ⟨f ∘ g, d, hf.comp hg, fun i j k h l => Eq.trans ?_ (b i j h)⟩
  simpa only [comp_apply, dif_pos (And.intro (hg (h.trans l)) (hg l))] using!
    congrFun (congrFun (e (g k)) (g i)) (g j)

theorem quadruples (c : Four J C → Four J C → Four J C → Four J C → C) :
    ∃ (g : J → Four J C) (d : C), StrictMono g ∧
      ∀ i j k l, i < j → j < k → k < l → c (g i) (g j) (g k) (g l) = d := by
  obtain ⟨f,u,hf,e⟩ := thin (J := Three J C) (A := Three J C → Three J C → Three J C → C)
    (fun i p z x y w => if h : x < i ∧ y < i ∧ w < i then
      c (p x h.1) (p y h.2.1) (p w h.2.2) z else default)
  obtain ⟨g,d,hg,b⟩ := triples (J := J) (fun x y w => c (f x) (f y) (f w) u)
  refine ⟨f ∘ g, d, hf.comp hg, fun i j k l h m n => Eq.trans ?_ (b i j k h m)⟩
  have a := And.intro (hg (h.trans (m.trans n))) (And.intro (hg (m.trans n)) (hg n))
  simpa only [comp_apply, dif_pos a] using! congrFun (congrFun (congrFun (e (g l)) (g i)) (g j)) (g k)

end Partition

section Layers

variable (κ : Type)

abbrev Palette := Set κ

section Rows
variable {I : Type} [LinearOrder I] [WellFoundedLT I]

/-- Incoming colors are indexed by all masks at all earlier layers. -/
def Mask (i : I) : Type :=
  wellFounded_lt.fix (C := fun _ : I => Type)
    (fun i prev => (∀ j, ∀ h : j < i, prev j h → Palette κ) → I → Prop) i

abbrev Tag (i : I) := ∀ j, j < i → Mask κ j → Palette κ

def rows (i : I) : Mask κ i ≃ (Tag κ i → I → Prop) :=
  Equiv.cast (by unfold Mask; rw [WellFounded.fix_eq]; rfl)

structure Node (I : Type) [LinearOrder I] [WellFoundedLT I] where
  index : I
  prev : ∀ j, j < index → Tag κ j
  mask : Mask κ index

def arc (x y : Node κ I) : Prop :=
  ∃ h : x.index < y.index, rows κ x.index x.mask (y.prev x.index h) y.index

/-- Any attempted assignment of a tag to every mask has a fiber in
which the row indexed by that very tag is completely free. -/
theorem diagonal (i : I) (t : Mask κ i → Tag κ i) :
    ∃ d : Tag κ i, ∀ Y : Set I, ∃ m, t m = d ∧ rows κ i m d = Y := by
  classical
  by_contra! h
  choose Y hY using h
  let m := (rows κ i).symm (fun d => Y d)
  exact hY (t m) m rfl (congrFun ((rows κ i).apply_symm_apply (fun d => Y d)) (t m))

def incoming (c : Node κ I → Node κ I → Palette κ) (i : I)
    (p : ∀ j, j < i → Tag κ j) (m : Mask κ i) : Tag κ i :=
  fun j h s => c ⟨j, fun k hk => p k (hk.trans h), s⟩ ⟨i, p, m⟩

/-- A source may specify an arbitrary set of later neighbors. Their
own choices do not change the color received from that source. -/
theorem freeze (c : Node κ I → Node κ I → Palette κ) :
    ∃ (v : I → Set I → Node κ I) (a : I → Set I → I → Palette κ),
      (∀ i S j T, arc κ (v i S) (v j T) ↔ i < j ∧ j ∈ S) ∧
      ∀ i S j T, i < j → c (v i S) (v j T) = a i S j := by
  classical
  choose pick hp using (fun (i : I) (p : ∀ j, j < i → Tag κ j) => diagonal κ i (incoming κ c i p))
  obtain ⟨d,hd⟩ := recurse (B := Tag κ) pick
  let p (i : I) := fun (j : I) (_ : j < i) => d j
  have ex (i : I) (S : Set I) : ∃ m, incoming κ c i (p i) m = d i ∧ rows κ i m (d i) = S := by
    have e : d i = pick i (p i) := hd i
    rw [e]
    exact hp i (p i) S
  choose m hm hr using ex
  let v (i : I) (S : Set I) : Node κ I := ⟨i, p i, m i S⟩
  refine ⟨v, fun i S j => c (v i S) (v j ∅), ?_, ?_⟩
  · intro i S j T
    change (∃ _ : i < j, rows κ i (m i S) (d i) j) ↔ _
    rw [hr]
    exact ⟨fun ⟨a,b⟩ => ⟨a,b⟩, fun h => ⟨h.1,h.2⟩⟩
  · intro i S j T h
    exact congrArg (fun t : Tag κ j => t i h (m i S)) ((hm j T).trans (hm j ∅).symm)

end Rows

/- We only ask for equal colors to two designated layers. They can
vary from one source to the next. -/
abbrev A := Set (Palette κ)
abbrev Block := WO (Set (A κ))
abbrev Target := ℕ ×ₗ Block κ
abbrev Bits := Prop × Prop × Prop × Prop

def pos (n : ℕ) (b : Block κ) : Target κ := toLex (n,b)

theorem earlier {m n : ℕ} (h : m < n) (a b : Block κ) : pos κ m a < pos κ n b :=
  Prod.Lex.left a b h

theorem within {a b : Block κ} (n : ℕ) (h : a < b) : pos κ n a < pos κ n b :=
  Prod.Lex.right n h

theorem big (f : Block κ → A κ) : ¬ Injective f :=
  fun h => cantor_injective _ (h.comp (wrap (α := Set (A κ))).injective)

def small {I : Type} (S : Set I) := ∃ f : A κ → I, S ⊆ Set.range f

theorem avoids {I : Type} {S : Set I} (h : small κ S) {b : Block κ → I} (hb : Injective b) :
    ¬ ∀ x, b x ∈ S := by
  rintro he
  obtain ⟨f,hf⟩ := h
  choose g hg using fun x => hf (he x)
  exact big κ g (fun x y eq => hb ((hg x).symm.trans ((congrArg f eq).trans (hg y))))

def Partition (I : Type) [LinearOrder I] : Prop :=
  ∀ c : I → I → I → I → Bits, ∃ (g : Target κ → I) (d : Bits), StrictMono g ∧
    ∀ i j k l, i < j → j < k → k < l → c (g i) (g j) (g k) (g l) = d

theorem sparse {I : Type} [LinearOrder I] [Nonempty I] (part : Partition κ I)
    (a : I → Set I → I → Palette κ) :
    ∃ (f : Block κ → I) (t : I) (S : Block κ → Block κ → Set I),
      StrictMono f ∧ (∀ i, f i < t) ∧ ∀ i j, i < j →
        t ∈ S i j ∧ a (f i) (S i j) (f j) = a (f i) (S i j) t ∧
        ∀ k, i < k → (f k ∈ S i j ↔ k = j) := by
  classical
  let Good (i j k : I) (s : Set I) :=
    small κ s ∧ j ∈ s ∧ k ∈ s ∧ a i s j = a i s k
  let win (i j k : I) := ∃ s, Good i j k s
  have pick (i j k : I) : ∃ s, small κ s ∧ (win i j k → Good i j k s) := by
    by_cases h : win i j k
    · obtain ⟨s,hs⟩ := h
      exact ⟨s,hs.1,fun _ => hs⟩
    · exact ⟨∅, ⟨fun _ => Classical.arbitrary I, Set.empty_subset _⟩, fun h' => (h h').elim⟩
  choose F hF spec using pick
  obtain ⟨g,⟨w,b,c,d⟩,hg,e⟩ := part (fun i j k l =>
    (win i j k, j ∈ F i k l, k ∈ F i j l, l ∈ F i j k))
  simp only [Prod.mk.injEq] at e
  let o : Block κ := wrap ∅
  let u := pos κ 0 o
  let v := pos κ 2 o
  let t := pos κ 4 o
  have uv : u < v := earlier κ (by decide : 0 < 2) _ _
  have vt : v < t := earlier κ (by decide : 2 < 4) _ _
  have imb (n : ℕ) : Injective (fun x => g (pos κ n x)) :=
    hg.injective.comp (show StrictMono (pos κ n) from fun _ _ h => within κ n h).injective
  have nb : ¬ b := fun h => avoids κ (hF (g u) (g v) (g t)) (imb 1) fun x =>
    (e u (pos κ 1 x) v t (earlier κ (by decide : 0 < 1) _ _)
      (earlier κ (by decide : 1 < 2) _ _) vt).2.1.mpr h
  have nc : ¬ c := fun h => avoids κ (hF (g u) (g v) (g t)) (imb 3) fun x =>
    (e u v (pos κ 3 x) t uv (earlier κ (by decide : 2 < 3) _ _)
      (earlier κ (by decide : 3 < 4) _ _)).2.2.1.mpr h
  have hw : w := by
    let z (s : A κ) : Block κ := wrap {s}
    let Y := Set.range (fun s => g (pos κ 2 (z s)))
    obtain ⟨x,y,ne,he⟩ : ∃ x y, x ≠ y ∧ a (g u) Y (g (pos κ 2 (z x))) =
        a (g u) Y (g (pos κ 2 (z y))) := by
      by_contra! no
      exact cantor_injective (fun x : A κ => a (g u) Y (g (pos κ 2 (z x))))
        (fun x y h => Classical.byContradiction fun hne => no x y hne h)
    have nz : z x ≠ z y := fun h => ne (Set.singleton_injective (wrap.injective h))
    have ok (s r : A κ) (h : z s < z r)
        (eq : a (g u) Y (g (pos κ 2 (z s))) = a (g u) Y (g (pos κ 2 (z r)))) : w := by
      rw [← (e u (pos κ 2 (z s)) (pos κ 2 (z r)) t (earlier κ (by decide : 0 < 2) _ _)
        (within κ 2 h) (earlier κ (by decide : 2 < 4) _ _)).1]
      exact ⟨Y, ⟨_, Set.Subset.rfl⟩, ⟨s,rfl⟩, ⟨r,rfl⟩, eq⟩
    exact (lt_or_gt_of_ne nz).elim (fun h => ok x y h he) (fun h => ok y x h he.symm)
  let f := fun i => g (pos κ 2 i)
  have low (i : Block κ) : pos κ 2 i < t := earlier κ (by decide : 2 < 4) _ _
  refine ⟨f, g t, fun i j => F (f i) (f j) (g t), fun _ _ h => hg (within κ 2 h),
    fun i => hg (low i), fun i j ij => ?_⟩
  have success : win (f i) (f j) (g t) :=
    (e _ _ t (pos κ 5 o) (within κ 2 ij) (low j) (earlier κ (by decide : 4 < 5) _ _)).1.mpr hw
  obtain ⟨_,hj,ht,eq⟩ := spec _ _ _ success
  refine ⟨ht, eq, fun k ik => ⟨fun hk => ?_, fun h => h.symm ▸ hj⟩⟩
  rcases lt_trichotomy k j with kj | kj | kj
  · exact (nb ((e _ _ _ t (within κ 2 ik) (within κ 2 kj) (low j)).2.1.mp hk)).elim
  · exact kj
  · exact (nc ((e _ _ _ t (within κ 2 ij) (within κ 2 kj) (low k)).2.2.1.mp hk)).elim

/-- A legal star has a triangle-free set of leaves. -/
structure Star {P : Type} (r : P → P → Prop) where
  center : P
  leaves : Set P
  spoke : ∀ i ∈ leaves, r i center
  flat : ∀ x ∈ leaves, ∀ y ∈ leaves, ∀ z ∈ leaves,
    (r x y ∨ r y x) → (r y z ∨ r z y) → (r x z ∨ r z x) → False

def Rich {P : Type} (r : P → P → Prop) : Prop :=
  ∀ c : P → P → Palette κ, ∃ s : Star r, ∀ e : P → κ,
    ∃ x ∈ s.leaves, ∃ y ∈ s.leaves, r x y ∧ e x = e y ∧ c x y = c x s.center

theorem repeated (e : Block κ → Block κ → κ) :
    ∃ i j k, i < j ∧ j < k ∧ e i j = e j k := by
  classical
  let colors (i : Block κ) : Palette κ := {n | ∃ j, i < j ∧ e i j = n}
  have no : ¬ Injective colors := fun h => big κ (fun i => {colors i})
    (fun _ _ he => h (Set.singleton_injective he))
  by_contra! bad
  have sep (i j : Block κ) (ij : i < j) : colors i ≠ colors j := by
    intro he
    have m : e i j ∈ colors i := ⟨j, ij, rfl⟩
    rw [he] at m
    obtain ⟨k, jk, h⟩ := m
    exact bad i j k ij jk h.symm
  exact no (fun i j h => le_antisymm (le_of_not_gt fun l => sep j i l h.symm)
    (le_of_not_gt fun l => sep i j l h))

theorem shift_flat {i j k l m n : Block κ} (ij : i < j) (kl : k < l) (mn : m < n)
    (a : j = k ∨ l = i) (b : l = m ∨ n = k) (c : j = m ∨ n = i) : False := by
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> rcases c with rfl | rfl <;>
    order

theorem rich_arc {I : Type} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (part : Partition κ I) : Rich κ (arc κ (I := I)) := by
  intro c
  obtain ⟨v,a,edge,hc⟩ := freeze κ c
  obtain ⟨f,t,S,hf,low,hs⟩ := sparse κ part a
  let w (i j : Block κ) := v (f i) (S i j)
  let L := {x | ∃ i j : Block κ, i < j ∧ w i j = x}
  have link (i j k l : Block κ) (ij : i < j) : arc κ (w i j) (w k l) ↔ j = k := by
    rw [show arc κ (w i j) (w k l) ↔ _ from edge _ _ _ _, hf.lt_iff_lt]
    exact ⟨fun h => ((hs i j ij).2.2 k h.1).mp h.2 |>.symm,
      fun h => ⟨h ▸ ij, ((hs i j ij).2.2 k (h ▸ ij)).mpr h.symm⟩⟩
  have spokes : ∀ x ∈ L, arc κ x (v t ∅) := by
    rintro _ ⟨i,j,ij,rfl⟩
    exact (edge _ _ _ _).mpr ⟨low i, (hs i j ij).1⟩
  have flat : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L,
      (arc κ x y ∨ arc κ y x) → (arc κ y z ∨ arc κ z y) → (arc κ x z ∨ arc κ z x) → False := by
    rintro _ ⟨i,j,ij,rfl⟩ _ ⟨k,l,kl,rfl⟩ _ ⟨m,n,mn,rfl⟩
    rw [link _ _ _ _ ij, link _ _ _ _ kl, link _ _ _ _ kl, link _ _ _ _ mn,
      link _ _ _ _ ij, link _ _ _ _ mn]
    exact shift_flat κ ij kl mn
  refine ⟨⟨v t ∅, L, spokes, flat⟩, fun e => ?_⟩
  obtain ⟨i,j,k,ij,jk,he⟩ := repeated κ (fun i j => e (w i j))
  exact ⟨w i j, ⟨i,j,ij,rfl⟩, w j k, ⟨j,k,jk,rfl⟩, (link i j j k ij).mpr rfl, he,
    (hc _ _ _ _ (hf ij)).trans ((hs i j ij).2.1.trans (hc _ _ _ _ (low i)).symm)⟩

theorem auxiliary : ∃ (P : Type) (r : P → P → Prop), (∀ x, ¬ r x x) ∧ Rich κ r := by
  let I := Four (Target κ) Bits
  let : Nonempty I := ⟨wrap ∅⟩
  exact ⟨Node κ I, arc κ, fun _ ⟨h,_⟩ => lt_irrefl _ h, rich_arc κ quadruples⟩

end Layers

section Visits

/-- There is one visit for each possible history in each round. -/
abbrev Coord (R L : Type) := R ×ₗ WO (R → L)
abbrev Branch (R L S : Type) := Coord R L → S

variable {R L S D : Type} [LinearOrder R] [Inhabited L]

def cut (h : R → L) (r : R) : R → L := fun s => if s < r then h s else default

def atRound (h : R → L) (r : R) : Coord R L := toLex (r, wrap (cut h r))

theorem before (h : R → L) {s r : R} (hs : s < r) : atRound h s < atRound h r :=
  Prod.Lex.left _ _ hs

theorem cut_twice (h : R → L) {s r : R} (hs : s < r) : atRound (cut h r) s = atRound h s := by
  have he : cut (cut h r) s = cut h s := by
    funext u
    by_cases hu : u < s
    · simp [cut, hu, hu.trans hs]
    · simp [cut, hu]
  unfold atRound
  rw [he]

/-- One cannot force every nonempty child to lose a record, provided
the round indices cannot be injected into the record type. -/
theorem preserve [WellFoundedLT R] (large : ∀ f : R → D, ¬ Injective f)
    (recSet : Set (Branch R L S) → Set D) (mono : Monotone recSet)
    (step : ∀ (i : Coord R L) (W : Set (Branch R L S)),
      (∀ x ∈ W, ∀ y ∈ W, ∀ j < i, x j = y j) →
      ∃ (b : S) (label : Branch R L S → L), ∀ x ∈ W, x i = b →
        ∃ d ∈ recSet W, d ∉ recSet {y | y ∈ W ∧ y i = b ∧ label y = label x}) :
    False := by
  classical
  let X := Branch R L S
  let Action := S × (X → L)
  let cell (i : Coord R L) (past : ∀ j, j < i → Action) : Set X :=
    {x | (∀ j (hj : j < i), x j = (past j hj).1) ∧
      ∀ s (hs : s < (ofLex i).1),
        (past (atRound (wrap.symm (ofLex i).2) s) (Prod.Lex.left _ _ hs)).2 x =
          wrap.symm (ofLex i).2 s}
  have same (i : Coord R L) (p : ∀ j, j < i → Action) :
      ∀ x ∈ cell i p, ∀ y ∈ cell i p, ∀ j < i, x j = y j :=
    fun _ hx _ hy j hj => (hx.1 j hj).trans (hy.1 j hj).symm
  choose b label loss using fun i p => step i (cell i p) (same i p)
  obtain ⟨act,ha⟩ := recurse (B := fun _ : Coord R L => Action)
    (fun i p => (b i p, label i p))
  let W (i : Coord R L) := cell i (fun j _ => act j)
  have lose (i : Coord R L) (x : X) (hx : x ∈ W i) (he : x i = (act i).1) :
      ∃ d ∈ recSet (W i), d ∉ recSet {y | y ∈ W i ∧ y i = (act i).1 ∧
        (act i).2 y = (act i).2 x} := by
    rw [ha i] at he ⊢
    exact loss i _ x hx he
  let x : X := fun i => (act i).1
  obtain ⟨h,hh⟩ := recurse (B := fun _ : R => L) (fun r p =>
    (act (toLex (r, wrap (fun s => if hs : s < r then p s hs else default)))).2 x)
  have history (r : R) : h r = (act (atRound h r)).2 x := by
    simpa only [atRound, cut, dite_eq_ite] using! hh r
  have follows (r : R) : x ∈ W (atRound h r) := by
    refine ⟨fun _ _ => rfl, ?_⟩
    change ∀ s < r, (act (atRound (cut h r) s)).2 x = cut h r s
    intro s hs
    rw [cut_twice h hs, ← history]
    simp [cut, hs]
  choose d present absent using fun r => lose (atRound h r) x (follows r) rfl
  have distinct (s r : R) (hs : s < r) : d s ≠ d r := by
    have sub : W (atRound h r) ⊆ {y | y ∈ W (atRound h s) ∧
        y (atRound h s) = (act (atRound h s)).1 ∧
        (act (atRound h s)).2 y = (act (atRound h s)).2 x} := by
      intro y hy
      have past : ∀ u < r, (act (atRound h u)).2 y = h u := by
        intro u hu
        have a : (act (atRound (cut h r) u)).2 y = cut h r u := hy.2 u hu
        rw [cut_twice h hu] at a
        simpa [cut, hu] using a
      refine ⟨⟨fun j hj => hy.1 j (lt_trans hj (before h hs)), ?_⟩,
        hy.1 _ (before h hs), (past s hs).trans (history s)⟩
      change ∀ u < s, (act (atRound (cut h s) u)).2 y = cut h s u
      intro u hu
      rw [cut_twice h hu, past u (hu.trans hs)]
      simp [cut, hu]
    exact fun eq => absent s (eq.symm ▸ mono sub (present r))
  apply large d
  intro s r he
  exact le_antisymm (le_of_not_gt fun hlt => distinct r s hlt he.symm)
    (le_of_not_gt fun hlt => distinct s r hlt he)

end Visits

section Construction

variable {P K : Type} {r : P → P → Prop} [LinearOrder K]

abbrev SeqOf (r : P → P → Prop) (K : Type) := K → Option (Star r)
abbrev Vertex (r : P → P → Prop) (K : Type) := P × SeqOf r K

/-- The first unequal coordinate places the source on the blank side
and the target at the center of the indicated star. -/
def arrow (x y : Vertex r K) : Prop :=
  ∃ (k : K) (s : Star r), (∀ j < k, x.2 j = y.2 j) ∧ x.2 k = none ∧
    y.2 k = some s ∧ x.1 ∈ s.leaves ∧ y.1 = s.center

theorem project {x y : Vertex r K} (h : arrow x y) : r x.1 y.1 := by
  obtain ⟨_,s,_,_,_,hx,hy⟩ := h
  rw [hy]
  exact s.spoke _ hx

def graph (r : P → P → Prop) (K : Type) [LinearOrder K] : SimpleGraph (Vertex r K) :=
  SimpleGraph.fromRel arrow

theorem projects {x y : Vertex r K} (h : (graph r K).Adj x y) :
    r x.1 y.1 ∨ r y.1 x.1 :=
  ((SimpleGraph.fromRel_adj _ _ _).mp h).2.imp project project

theorem different {x y : Vertex r K} (h : arrow x y) : ∃ k, x.2 k ≠ y.2 k := by
  obtain ⟨k,s,_,a,b,_⟩ := h
  exact ⟨k, by rw [a,b]; simp⟩

theorem across {x y : Vertex r K} {k : K} (before_k : ∀ j < k, x.2 j = y.2 j)
    (diff : x.2 k ≠ y.2 k) (h : arrow x y) :
    ∃ s : Star r, x.2 k = none ∧ y.2 k = some s ∧ x.1 ∈ s.leaves ∧ y.1 = s.center := by
  obtain ⟨i,s,p,a,b,m,n⟩ := h
  rcases lt_trichotomy i k with l | l | l
  · have e := before_k i l
    simp [a,b] at e
  · subst i
    exact ⟨s,a,b,m,n⟩
  · exact (diff (p k l)).elim

theorem crossing {x y : Vertex r K} {k : K} (h : (graph r K).Adj x y)
    (pre : ∀ j < k, x.2 j = y.2 j) (diff : x.2 k ≠ y.2 k) :
    ∃ (u v : Vertex r K) (s : Star r), ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) ∧
      u.2 k = none ∧ v.2 k = some s ∧ u.1 ∈ s.leaves ∧ v.1 = s.center := by
  rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with a | a
  · obtain ⟨s,hs⟩ := across pre diff a
    exact ⟨x,y,s,Or.inl ⟨rfl,rfl⟩,hs⟩
  · obtain ⟨s,hs⟩ := across (fun j l => (pre j l).symm) diff.symm a
    exact ⟨y,x,s,Or.inr ⟨rfl,rfl⟩,hs⟩

/-- At the first split of a clique, all vertices other than the center
must project to leaves of the same star. -/
theorem no_four [WellFoundedLT K] (irr : ∀ i, ¬ r i i) : (graph r K).CliqueFree 4 := by
  classical
  intro T h
  obtain ⟨cl,sz⟩ := h
  let splitAt := {k : K | ∃ x ∈ T, ∃ y ∈ T, x.2 k ≠ y.2 k}
  have exists_split : splitAt.Nonempty := by
    obtain ⟨x,y,z,w,xy,_,_,_,_,_,ht⟩ := Finset.card_eq_four.mp sz
    have mx : x ∈ T := by simp [ht]
    have my : y ∈ T := by simp [ht]
    have a := cl (show x ∈ (T : Set _) from mx) (show y ∈ (T : Set _) from my) xy
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp a).2 with e | e
    · obtain ⟨k,hk⟩ := different e
      exact ⟨k,x,mx,y,my,hk⟩
    · obtain ⟨k,hk⟩ := different e
      exact ⟨k,y,my,x,mx,hk⟩
  let k := wellFounded_lt.min splitAt exists_split
  have pre (x) (hx : x ∈ T) (y) (hy : y ∈ T) : ∀ j < k, x.2 j = y.2 j :=
    fun j hj => Classical.byContradiction fun hn =>
      wellFounded_lt.not_lt_min splitAt (show j ∈ splitAt from ⟨x,hx,y,hy,hn⟩) hj
  obtain ⟨x,hx,y,hy,hxy⟩ : ∃ x ∈ T, ∃ y ∈ T, x.2 k ≠ y.2 k :=
    wellFounded_lt.min_mem splitAt exists_split
  have ne : x ≠ y := fun h => hxy (h ▸ rfl)
  obtain ⟨u,v,s,side,hu,hv,_,hv'⟩ := crossing (cl hx hy ne) (pre _ hx _ hy) hxy
  have mem : u ∈ T ∧ v ∈ T := by
    rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hx,hy⟩
    · exact ⟨hy,hx⟩
  have leaves (z : Vertex r K) (hz : z ∈ T.erase v) : z.1 ∈ s.leaves := by
    obtain ⟨nz,mz⟩ := Finset.mem_erase.mp hz
    have zv := cl mz mem.2 nz
    by_cases same : z.2 k = some s
    · have diff : u.2 k ≠ z.2 k := by rw [hu,same]; simp
      have un : u ≠ z := fun h => diff (h ▸ rfl)
      rcases ((SimpleGraph.fromRel_adj _ _ _).mp (cl mem.1 mz un)).2 with a | a
      · obtain ⟨t,_,ht,_,zt⟩ := across (pre _ mem.1 _ mz) diff a
        have eq : s = t := Option.some.inj (same.symm.trans ht)
        subst t
        have no := projects zv
        rw [zt,hv'] at no
        exact (irr _ (no.elim id id)).elim
      · obtain ⟨_,h0,_⟩ := across (pre _ mz _ mem.1) diff.symm a
        simp [same] at h0
    · have diff : z.2 k ≠ v.2 k := by rwa [hv]
      rcases ((SimpleGraph.fromRel_adj _ _ _).mp zv).2 with a | a
      · obtain ⟨t,_,ht,m,_⟩ := across (pre _ mz _ mem.2) diff a
        have eq : s = t := Option.some.inj (hv.symm.trans ht)
        exact eq.symm ▸ m
      · obtain ⟨_,h0,_⟩ := across (pre _ mem.2 _ mz) diff.symm a
        simp [hv] at h0
  have three : (T.erase v).card = 3 := by rw [Finset.card_erase_of_mem mem.2, sz]
  obtain ⟨a,b,c,ab,ac,bc,he⟩ := Finset.card_eq_three.mp three
  have ma : a ∈ T.erase v := by simp [he]
  have mb : b ∈ T.erase v := by simp [he]
  have mc : c ∈ T.erase v := by simp [he]
  have ta := Finset.mem_of_mem_erase ma
  have tb := Finset.mem_of_mem_erase mb
  have tc := Finset.mem_of_mem_erase mc
  exact s.flat _ (leaves a ma) _ (leaves b mb) _ (leaves c mc)
    (projects (cl ta tb ab)) (projects (cl tb tc bc)) (projects (cl ta tc ac))

end Construction

section Coloring

variable {P K κ : Type} {r : P → P → Prop} [LinearOrder K]

def records (g : Vertex r K → Vertex r K → κ) (W : Set (SeqOf r K)) :
    Set (P × P × κ) :=
  {d | ∃ x ∈ W, ∃ y ∈ W, arrow (d.1,x) (d.2.1,y) ∧ g (d.1,x) (d.2.1,y) = d.2.2}

theorem records_mono (g : Vertex r K → Vertex r K → κ) : Monotone (records g) := by
  rintro W Y sub d ⟨x,hx,y,hy,edge,e⟩
  exact ⟨x,sub hx,y,sub hy,edge,e⟩

variable [Inhabited κ]

/-- In the absence of a monochromatic triangle, split at the current
coordinate using a star for the palettes of all witnessed colors.
Recording the vector of spoke colors then costs at least one record. -/
theorem lose_record (rich : Rich κ r) (g : Vertex r K → Vertex r K → κ)
    (avoid : ∀ x y z, arrow x y → arrow x z → arrow y z →
      g x y = g x z → g x z = g y z → False)
    (k : K) (W : Set (SeqOf r K)) (pre : ∀ x ∈ W, ∀ y ∈ W, ∀ j < k, x j = y j) :
    ∃ (b : Option (Star r)) (label : SeqOf r K → P → κ), ∀ x ∈ W, x k = b →
      ∃ d ∈ records g W, d ∉ records g {y | y ∈ W ∧ y k = b ∧ label y = label x} := by
  classical
  obtain ⟨s,hs⟩ := rich (fun i j => {d | (i,j,d) ∈ records g W})
  by_cases h : ∃ z ∈ W, z k = some s
  · obtain ⟨z,hz,ez⟩ := h
    let w : Vertex r K := (s.center,z)
    let label := fun (x : SeqOf r K) (i : P) => g (i,x) w
    have spoke (x : SeqOf r K) (hx : x ∈ W) (ex : x k = none) (i : P) (hi : i ∈ s.leaves) :
        arrow (i,x) w := ⟨k,s,pre x hx z hz,ex,ez,hi,rfl⟩
    refine ⟨none,label,fun x hx ex => ?_⟩
    obtain ⟨i,hi,j,hj,_,eq,pal⟩ := hs (label x)
    have mem : (i,j,label x i) ∈ records g W :=
      Set.ext_iff.mp pal (label x i) |>.mpr ⟨x,hx,z,hz,spoke x hx ex i hi,rfl⟩
    refine ⟨_,mem,?_⟩
    rintro ⟨u,⟨hu,eu,lu⟩,v,⟨hv,ev,lv⟩,a,b⟩
    exact avoid (i,u) (j,v) w a (spoke u hu eu i hi) (spoke v hv ev j hj)
      (b.trans (congrFun lu i).symm) ((congrFun lu i).trans (eq.trans (congrFun lv j).symm))
  · exact ⟨some s,fun _ _ => default,fun x hx ex => (h ⟨x,hx,ex⟩).elim⟩

abbrev Rounds (κ P : Type) := WO (Set (P × P × κ))
abbrev Places (κ P : Type) := Coord (Rounds κ P) (P → κ)

/-- The obstruction only needs colors on the forward arcs. -/
theorem forced_triangle (rich : Rich κ r)
    (g : Vertex r (Places κ P) → Vertex r (Places κ P) → κ) :
    ∃ x y z, arrow x y ∧ arrow x z ∧ arrow y z ∧
      g x y = g x z ∧ g x z = g y z := by
  by_contra h
  have avoid (x y z) (a : arrow x y) (b : arrow x z) (c : arrow y z)
      (u : g x y = g x z) (v : g x z = g y z) : False :=
    h ⟨x, y, z, a, b, c, u, v⟩
  have large (f : Rounds κ P → P × P × κ) : ¬ Injective f :=
    fun hf => cantor_injective _ (hf.comp (wrap (α := Set (P × P × κ))).injective)
  exact preserve (L := P → κ) (S := Option (Star r)) large (records g) (records_mono g)
    (lose_record rich g avoid)

theorem adjacent {x y : Vertex r K} (a : arrow x y) : (graph r K).Adj x y := by
  obtain ⟨k, hk⟩ := different a
  exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun h => hk (h ▸ rfl), Or.inl a⟩

end Coloring

/-- Turn the three forward edges into an unordered monochromatic clique. -/
theorem clique_of_three {V κ : Type} {G : SimpleGraph V} {x y z : V}
    {c : V → V → κ} (sym : ∀ u v, c u v = c v u)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z)
    (h₁ : c x y = c x z) (h₂ : c x z = c y z) :
    ∃ (s : Finset V) (i : κ), G.IsNClique 3 s ∧
      ∀ u ∈ s, ∀ v ∈ s, u ≠ v → c u v = i := by
  classical
  refine ⟨{x, y, z}, c x z, ⟨?_, Finset.card_eq_three.mpr
    ⟨x, y, z, xy.ne, xz.ne, yz.ne, rfl⟩⟩, ?_⟩
  · intro u hu v hv ne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact (ne rfl).elim | assumption | exact xy.symm | exact xz.symm | exact yz.symm
  · intro u hu v hv ne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    have yx := (sym y x).trans h₁
    have zx := sym z x
    have zy := (sym z y).trans h₂.symm
    have yz' := h₂.symm
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact (ne rfl).elim | rfl | assumption

/-- One graph works for all symmetric colorings into the given type.
Using optional colors lets us make the construction even for an empty palette. -/
theorem exists_graph (κ : Type) :
    ∃ (V : Type) (G : SimpleGraph V), G.CliqueFree 4 ∧
      ∀ c : V → V → κ, (∀ u v, c u v = c v u) →
        ∃ (s : Finset V) (i : κ), G.IsNClique 3 s ∧
          ∀ u ∈ s, ∀ v ∈ s, u ≠ v → c u v = i := by
  obtain ⟨P, r, irr, rich⟩ := auxiliary (Option κ)
  refine ⟨_, graph r (Places (Option κ) P), no_four irr, fun c sym => ?_⟩
  obtain ⟨x, y, z, xy, xz, yz, h₁, h₂⟩ :=
    forced_triangle rich (fun u v => some (c u v))
  exact clique_of_three sym (adjacent xy) (adjacent xz) (adjacent yz)
    (Option.some.inj h₁) (Option.some.inj h₂)

end PaletteTriangle
end

theorem OMA.solution : OMA.R_opg_unions_of_triangle_free_graphs_R1_H2_R1.H2 := by
  intro _ _
  exact PaletteTriangle.exists_graph ℕ
