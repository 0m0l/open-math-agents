import OMAReductions.R_arxiv_2606_12271_R1
import Mathlib

-- Step arxiv-2606.12271.R1.H2: hypothesis H2 of reduction arxiv-2606.12271.R1
-- Credit: @mjkang-estrella
-- Known: https://arxiv.org/abs/2612.36080

/-!
Average degree of edge-Delta-critical loopless multigraphs.  The proof follows the paper
arXiv 2612.36080: Kempe changes, Kierstead paths on four vertices, admissible sequences
(Lemma 4.1), the auxiliary tree (Claim 4.1, Lemma 2.4) and discharging in two rounds.
A colouring of `G - e` is a function to `Option K` that is `none` exactly at `e`.
-/

section Main

open Classical

/-- A loopless multigraph: every edge has two distinct ends. -/
structure MG (V E : Type) where
  p : E → V
  q : E → V
  ne : ∀ f, p f ≠ q f

namespace MG

variable {V E K : Type} (G : MG V E)

/-- The edge `f` is incident with the vertex `v`. -/
def inc (f : E) (v : V) : Prop := G.p f = v ∨ G.q f = v

/-- The end of `f` other than `v`. -/
noncomputable def oth (f : E) (v : V) : V := if G.p f = v then G.q f else G.p f

variable {G}

theorem inc_oth {f : E} {v : V} (h : G.inc f v) : G.inc f (G.oth f v) := by
  unfold oth inc at *; split_ifs <;> simp

theorem oth_ne {f : E} {v : V} (h : G.inc f v) : G.oth f v ≠ v := by
  unfold oth inc at *
  split_ifs with h1
  · rw [← h1]; exact (G.ne f).symm
  · exact h1

theorem two {f : E} {u v w : V} (hu : G.inc f u) (hv : G.inc f v) (huv : u ≠ v)
    (hw : G.inc f w) : w = u ∨ w = v := by
  unfold inc at *
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp_all

theorem oth_eq {f : E} {u v : V} (hv : G.inc f v) (hu : G.inc f u) (huv : u ≠ v) :
    G.oth f v = u := by
  rcases two hu hv huv (inc_oth hv) with h | h
  · exact h
  · exact absurd h (oth_ne hv)

theorem oth_oth {f : E} {v : V} (hv : G.inc f v) : G.oth f (G.oth f v) = v :=
  oth_eq (inc_oth hv) hv (oth_ne hv).symm

variable (G)

/-- Proper partial edge colouring. -/
def Pr (c : E → Option K) : Prop :=
  ∀ f g v a, c f = some a → c g = some a → G.inc f v → G.inc g v → f = g

/-- The colour `a` is missing at `v`. -/
def miss (c : E → Option K) (v : V) (a : K) : Prop := ∀ f, G.inc f v → c f ≠ some a

/-- `S` is a union of `(a,b)`-chains. -/
def Cl (c : E → Option K) (a b : K) (S : V → Prop) : Prop :=
  ∀ f, (c f = some a ∨ c f = some b) → (S (G.p f) ↔ S (G.q f))

/-- Kempe change on `S`. -/
noncomputable def sw (c : E → Option K) (a b : K) (S : V → Prop) : E → Option K :=
  fun f => if S (G.p f) then (c f).map (Equiv.swap a b) else c f

/-- The `(a,b)`-chain of `v`. -/
def comp (c : E → Option K) (a b : K) (v u : V) : Prop :=
  Relation.ReflTransGen
    (fun u w => ∃ f, G.inc f u ∧ G.inc f w ∧ (c f = some a ∨ c f = some b)) v u

variable {G} {c : E → Option K} {a b : K} {S : V → Prop}

theorem Cl.iff (h : G.Cl c a b S) {f : E} {u v : V} (hf : c f = some a ∨ c f = some b)
    (hu : G.inc f u) (hv : G.inc f v) : S u ↔ S v := by
  have := h f hf
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all

theorem map_swap_of_ne {o : Option K} (ha : o ≠ some a) (hb : o ≠ some b) :
    o.map (Equiv.swap a b) = o := by
  cases o with
  | none => rfl
  | some d =>
    simp only [Option.map_some]
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => ha (by rw [h])) (fun h => hb (by rw [h]))]

theorem sw_in (hS : G.Cl c a b S) {f : E} {v : V} (hv : G.inc f v) (h : S v) :
    G.sw c a b S f = (c f).map (Equiv.swap a b) := by
  unfold sw
  split_ifs with h1
  · rfl
  · have : ¬ (c f = some a ∨ c f = some b) := fun h2 =>
      h1 ((hS.iff h2 (Or.inl rfl) hv).2 h)
    push Not at this
    exact (map_swap_of_ne this.1 this.2).symm

theorem sw_out (hS : G.Cl c a b S) {f : E} {v : V} (hv : G.inc f v) (h : ¬ S v) :
    G.sw c a b S f = c f := by
  unfold sw
  split_ifs with h1
  · have : ¬ (c f = some a ∨ c f = some b) := fun h2 =>
      h ((hS.iff h2 (Or.inl rfl) hv).1 h1)
    push Not at this
    exact map_swap_of_ne this.1 this.2
  · rfl

theorem map_swap_some {o : Option K} {d : K} :
    o.map (Equiv.swap a b) = some d ↔ o = some (Equiv.swap a b d) := by
  cases o with
  | none => simp
  | some k =>
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · rintro rfl; simp
    · rintro rfl; simp

theorem sw_other {d : K} (ha : d ≠ a) (hb : d ≠ b) (f : E) :
    G.sw c a b S f = some d ↔ c f = some d := by
  unfold sw
  split_ifs
  · rw [map_swap_some, Equiv.swap_apply_of_ne_of_ne ha hb]
  · rfl

theorem sw_none (f : E) : G.sw c a b S f = none ↔ c f = none := by
  unfold sw; split_ifs <;> simp

theorem sw_pr (hc : G.Pr c) (hS : G.Cl c a b S) : G.Pr (G.sw c a b S) := by
  intro f g v d hf hg hfv hgv
  by_cases h : S v
  · rw [sw_in hS hfv h, map_swap_some] at hf
    rw [sw_in hS hgv h, map_swap_some] at hg
    exact hc f g v _ hf hg hfv hgv
  · rw [sw_out hS hfv h] at hf
    rw [sw_out hS hgv h] at hg
    exact hc f g v _ hf hg hfv hgv

theorem sw_miss_in (hS : G.Cl c a b S) {v : V} (h : S v) (d : K) :
    G.miss (G.sw c a b S) v d ↔ G.miss c v (Equiv.swap a b d) := by
  unfold miss
  refine forall₂_congr fun f hf => ?_
  rw [sw_in hS hf h, Ne, map_swap_some]

theorem sw_miss_out (hS : G.Cl c a b S) {v : V} (h : ¬ S v) (d : K) :
    G.miss (G.sw c a b S) v d ↔ G.miss c v d := by
  unfold miss
  refine forall₂_congr fun f hf => ?_
  rw [sw_out hS hf h]

theorem comp_cl (c : E → Option K) (a b : K) (v : V) : G.Cl c a b (G.comp c a b v) := by
  intro f hf
  exact ⟨fun h => h.tail ⟨f, Or.inl rfl, Or.inr rfl, hf⟩,
    fun h => h.tail ⟨f, Or.inr rfl, Or.inl rfl, hf⟩⟩

theorem comp_min (hS : G.Cl c a b S) {v u : V} (hv : S v) (h : G.comp c a b v u) : S u := by
  induction h with
  | refl => exact hv
  | tail _ h2 ih =>
    obtain ⟨f, h1, h2, h3⟩ := h2
    exact (hS.iff h3 h1 h2).1 ih

theorem comp_refl (c : E → Option K) (a b : K) (v : V) : G.comp c a b v v :=
  Relation.ReflTransGen.refl

theorem comp_symm {v u : V} (h : G.comp c a b v u) : G.comp c a b u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h2 ih =>
    obtain ⟨f, h1, h2, h3⟩ := h2
    exact Relation.ReflTransGen.head ⟨f, h2, h1, h3⟩ ih

theorem comp_trans {v u w : V} (h : G.comp c a b v u) (h' : G.comp c a b u w) :
    G.comp c a b v w := Relation.ReflTransGen.trans h h'

theorem Cl.or {T : V → Prop} (hS : G.Cl c a b S) (hT : G.Cl c a b T) :
    G.Cl c a b (fun v => S v ∨ T v) := fun f hf => or_congr (hS f hf) (hT f hf)

/-- An `(a,b)`-chain has at most two vertices at which `a` or `b` is missing. -/
theorem three [Fintype V] [Fintype E] (hc : G.Pr c) {u v w : V} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w)
    (hu : G.miss c u a ∨ G.miss c u b) (hv : G.miss c v a ∨ G.miss c v b)
    (hw : G.miss c w a ∨ G.miss c w b)
    (h1 : G.comp c a b u v) (h2 : G.comp c a b u w) : False := by
  let H : SimpleGraph V :=
    { Adj := fun s t => s ≠ t ∧ ∃ f, G.inc f s ∧ G.inc f t ∧ (c f = some a ∨ c f = some b)
      symm := ⟨fun s t h => ⟨h.1.symm, by obtain ⟨f, x, y, z⟩ := h.2; exact ⟨f, y, x, z⟩⟩⟩
      loopless := ⟨fun s h => h.1 rfl⟩ }
  have hreach : ∀ t, G.comp c a b u t → H.Reachable u t := by
    intro t ht
    induction ht with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail s t _ h ih =>
      by_cases hst : s = t
      · rw [← hst]; exact ih
      · exact ih.trans (SimpleGraph.Adj.reachable ⟨hst, h⟩)
  let C := H.connectedComponentMk u
  have hCu : u ∈ C.supp := rfl
  have hCv : v ∈ C.supp := SimpleGraph.ConnectedComponent.sound (hreach v h1).symm
  have hCw : w ∈ C.supp := SimpleGraph.ConnectedComponent.sound (hreach w h2).symm
  let H' := H.induce C.supp
  have hconn : H'.Connected := C.connected_toSimpleGraph
  have hcard := hconn.card_vert_le_card_edgeSet_add_one
  have hsum := H'.sum_degrees_eq_twice_card_edges
  -- degree bounds
  have hdeg : ∀ s : C.supp, ∀ A : Finset K, (∀ f, G.inc f s → (c f = some a ∨ c f = some b) →
      ∃ d ∈ A, c f = some d) → H'.degree s ≤ A.card := by
    intro s A hA
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have key : ∀ t : C.supp, t ∈ H'.neighborFinset s → ∃ d ∈ A, ∃ f, G.inc f s ∧ G.inc f t ∧
        c f = some d := by
      intro t ht
      rw [SimpleGraph.mem_neighborFinset] at ht
      obtain ⟨_, f, x, y, z⟩ := (ht : H.Adj s t)
      obtain ⟨d, hd, hd'⟩ := hA f x z
      exact ⟨d, hd, f, x, y, hd'⟩
    haveI : Nonempty K := ⟨a⟩
    choose! g hgA hg using key
    refine Finset.card_le_card_of_injOn g (fun t ht => hgA t ht) ?_
    intro t ht t' ht' htt
    obtain ⟨f, x, y, z⟩ := hg t ht
    obtain ⟨f', x', y', z'⟩ := hg t' ht'
    have hff : f = f' := hc f f' s _ z (by rw [htt]; exact z') x x'
    subst hff
    have n1 : (t : V) ≠ s := by
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at ht
      exact ((ht : H.Adj s t).1).symm
    have n2 : (t' : V) ≠ s := by
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at ht'
      exact ((ht' : H.Adj s t').1).symm
    exact Subtype.ext ((oth_eq x y n1).symm.trans (oth_eq x y' n2))
  have hd2 : ∀ s : C.supp, H'.degree s ≤ 2 := fun s =>
    (hdeg s {a, b} (fun f _ h => by
      rcases h with h | h
      · exact ⟨a, by simp, h⟩
      · exact ⟨b, by simp, h⟩)).trans Finset.card_le_two
  have hd1 : ∀ s : C.supp, (G.miss c s a ∨ G.miss c s b) → H'.degree s ≤ 1 := by
    intro s hs
    rcases hs with hs | hs
    · refine (hdeg s {b} (fun f hf h => ?_)).trans (Finset.card_singleton _).le
      rcases h with h | h
      · exact absurd h (hs f hf)
      · exact ⟨b, by simp, h⟩
    · refine (hdeg s {a} (fun f hf h => ?_)).trans (Finset.card_singleton _).le
      rcases h with h | h
      · exact ⟨a, by simp, h⟩
      · exact absurd h (hs f hf)
  let X : Finset C.supp := {⟨u, hCu⟩, ⟨v, hCv⟩, ⟨w, hCw⟩}
  have hX : X.card = 3 := by
    refine Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> simpa [Subtype.ext_iff]
  have hle : ∑ s, (H'.degree s + if s ∈ X then 1 else 0) ≤ ∑ s : C.supp, 2 := by
    refine Finset.sum_le_sum fun s _ => ?_
    split_ifs with h
    · have : G.miss c s a ∨ G.miss c s b := by
        simp only [X, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl
        · exact hu
        · exact hv
        · exact hw
      have := hd1 s this
      omega
    · exact hd2 s
  have hsum' : ∑ s, H'.degree s = 2 * H'.edgeFinset.card := by convert hsum
  rw [Finset.sum_add_distrib, hsum', Finset.sum_ite_mem, Finset.univ_inter] at hle
  simp only [Finset.sum_const, smul_eq_mul, mul_one, hX, Finset.card_univ] at hle
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hcard
  omega

/-! ### Colourings with one uncoloured edge -/

variable (G) in
/-- `c` is a proper colouring of `G - e`. -/
structure Ho (c : E → Option K) (e : E) : Prop where
  pr : G.Pr c
  none : ∀ f, c f = none ↔ f = e

variable (G K) in
/-- `G` has no colouring with the colours in `K`. -/
def NC : Prop := ∀ c : E → Option K, G.Pr c → ∃ f, c f = none

theorem upd_pr (hc : G.Pr c) {g : E}
    (h : ∀ f v, f ≠ g → G.inc f v → G.inc g v → c f ≠ some a) :
    G.Pr (Function.update c g (some a)) := by
  intro f f' v d h1 h2 h3 h4
  by_cases e1 : f = g <;> by_cases e2 : f' = g
  · rw [e1, e2]
  · subst e1
    rw [Function.update_self] at h1
    rw [Function.update_of_ne e2] at h2
    rw [← h1] at h2
    exact absurd h2 (h f' v e2 h4 h3)
  · subst e2
    rw [Function.update_self] at h2
    rw [Function.update_of_ne e1] at h1
    rw [← h2] at h1
    exact absurd h1 (h f v e1 h3 h4)
  · rw [Function.update_of_ne e1] at h1
    rw [Function.update_of_ne e2] at h2
    exact hc f f' v d h1 h2 h3 h4

theorem upd_none_pr (hc : G.Pr c) (g : E) : G.Pr (Function.update c g none) := by
  intro f f' v d h1 h2 h3 h4
  have e1 : f ≠ g := by rintro rfl; simp at h1
  have e2 : f' ≠ g := by rintro rfl; simp at h2
  rw [Function.update_of_ne e1] at h1
  rw [Function.update_of_ne e2] at h2
  exact hc f f' v d h1 h2 h3 h4

theorem Ho.sw {e : E} (hc : G.Ho c e) (hS : G.Cl c a b S) : G.Ho (G.sw c a b S) e :=
  ⟨sw_pr hc.pr hS, fun f => (sw_none f).trans (hc.none f)⟩

/-- The ends of the uncoloured edge have no common missing colour. -/
theorem noboth (hN : G.NC K) {e : E} {x y : V} (hc : G.Ho c e) (hx : G.inc e x) (hy : G.inc e y)
    (hxy : x ≠ y) (h1 : G.miss c x a) (h2 : G.miss c y a) : False := by
  have hp : G.Pr (Function.update c e (some a)) := by
    refine upd_pr hc.pr fun f v _ hf hv => ?_
    rcases two hx hy hxy hv with rfl | rfl
    · exact h1 f hf
    · exact h2 f hf
  obtain ⟨f, hf⟩ := hN _ hp
  by_cases h : f = e
  · subst h; simp at hf
  · rw [Function.update_of_ne h, hc.none] at hf
    exact h hf

/-- If `a` is missing at `x` and `b` at `y`, the chain of `x` ends at `y`. -/
theorem chain (hN : G.NC K) {e : E} {x y : V} (hc : G.Ho c e) (hx : G.inc e x) (hy : G.inc e y)
    (hxy : x ≠ y) (h1 : G.miss c x a) (h2 : G.miss c y b) : G.comp c a b x y := by
  by_contra h
  have hS := comp_cl (G := G) c a b x
  refine noboth hN (hc.sw hS) hx hy hxy (a := b) ?_ ?_
  · rw [sw_miss_in hS (comp_refl _ _ _ _), Equiv.swap_apply_right]; exact h1
  · rw [sw_miss_out hS h]; exact h2

/-- The basic Kempe change at a vertex `w` away from the uncoloured edge. -/
theorem kswap [Fintype V] [Fintype E] (hN : G.NC K) {e : E} {x y w : V} (hc : G.Ho c e)
    (hx : G.inc e x) (hy : G.inc e y) (hxy : x ≠ y) (h1 : G.miss c x a) (h2 : G.miss c y b)
    (hwx : w ≠ x) (hwy : w ≠ y) (hw : G.miss c w a ∨ G.miss c w b) :
    ∃ c' : E → Option K, G.Ho c' e ∧ (∀ d, d ≠ a → d ≠ b → ∀ f, c' f = some d ↔ c f = some d) ∧
      (∀ f, G.inc f x → c' f = c f) ∧ (∀ f, G.inc f y → c' f = c f) ∧
      (∀ d, G.miss c' w d ↔ G.miss c w (Equiv.swap a b d)) ∧
      (∀ f, G.inc f w → c' f = (c f).map (Equiv.swap a b)) := by
  have hS := comp_cl (G := G) c a b w
  have hch := chain hN hc hx hy hxy h1 h2
  have nx : ¬ G.comp c a b w x := fun h =>
    three hc.pr hwx hwy hxy hw (Or.inl h1) (Or.inr h2) h (comp_trans h hch)
  have ny : ¬ G.comp c a b w y := fun h => nx (comp_trans h (comp_symm hch))
  exact ⟨G.sw c a b (G.comp c a b w), hc.sw hS, fun d hd hd' f => sw_other hd hd' f,
    fun f hf => sw_out hS hf nx, fun f hf => sw_out hS hf ny,
    fun d => sw_miss_in hS (comp_refl _ _ _ _) d, fun f hf => sw_in hS hf (comp_refl _ _ _ _)⟩

end MG

namespace MG

variable {V E K : Type} {G : MG V E} {c : E → Option K} {a b : K}

theorem miss_congr {c c' : E → Option K} {v : V} (h : ∀ f, G.inc f v → c' f = c f) (d : K) :
    G.miss c' v d ↔ G.miss c v d := by
  unfold miss
  exact forall₂_congr fun f hf => by rw [h f hf]

theorem not_miss {v : V} : ¬ G.miss c v a ↔ ∃ f, G.inc f v ∧ c f = some a := by
  unfold miss; push Not; rfl

variable [Fintype V] [Fintype E] [Fintype K]

variable (G) in
/-- The degree of a vertex. -/
noncomputable def deg (v : V) : ℕ := (Finset.univ.filter fun f => G.inc f v).card

variable (G) in
/-- The finite set of colours missing at `v`. -/
noncomputable def Ms (c : E → Option K) (v : V) : Finset K := Finset.univ.filter fun a => G.miss c v a

theorem mem_Ms {v : V} : a ∈ G.Ms c v ↔ G.miss c v a := by simp [Ms]

/-- A set of colours, each seen on an edge at `v` in the finite set `F`, is no larger than `F`. -/
theorem col_le (hc : G.Pr c) (A : Finset K) (F : Finset E)
    (h : ∀ a ∈ A, ∃ f ∈ F, c f = some a) : A.card ≤ F.card := by
  rcases isEmpty_or_nonempty E with hE | hE
  · rw [Finset.eq_empty_of_forall_notMem fun a ha => hE.false (h a ha).choose]
    exact Nat.zero_le _
  choose! g hg hg' using h
  refine Finset.card_le_card_of_injOn g (fun t ht => hg t ht) ?_
  intro t ht t' ht' htt
  have h1 := hg' t ht
  have h2 := hg' t' ht'
  rw [htt, h2] at h1
  exact (Option.some.inj h1).symm

theorem pres_card {e : E} (hc : G.Ho c e) (v : V) :
    (Finset.univ.filter fun a => ¬ G.miss c v a).card
      = (Finset.univ.filter fun f => G.inc f v ∧ f ≠ e).card := by
  apply le_antisymm
  · refine col_le hc.pr _ _ fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    obtain ⟨f, h1, h2⟩ := not_miss.1 ha
    exact ⟨f, ⟨h1, fun h => by rw [(hc.none f).2 h] at h2; simp at h2⟩, h2⟩
  · have : ∀ f ∈ (Finset.univ.filter fun f => G.inc f v ∧ f ≠ e), ∃ a, c f = some a := by
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      exact Option.ne_none_iff_exists'.1 fun h => hf.2 ((hc.none f).1 h)
    rcases isEmpty_or_nonempty K with hK | hK
    · refine (Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun f hf => ?_)).le.trans
        (Nat.zero_le _)
      exact hK.false (this f hf).choose
    choose! g hg using this
    refine Finset.card_le_card_of_injOn g (fun f hf => ?_) ?_
    · have h := hg f hf
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
      exact not_miss.2 ⟨f, hf.1, h⟩
    · intro f hf f' hf' hff
      have h1 := hg f hf
      have h2 := hg f' hf'
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf hf'
      exact hc.pr f f' v _ h1 (hff ▸ h2) hf.1 hf'.1

theorem Ms_add {e : E} (hc : G.Ho c e) (v : V) :
    (G.Ms c v).card + (Finset.univ.filter fun f => G.inc f v ∧ f ≠ e).card = Fintype.card K := by
  rw [← pres_card hc, Ms, Finset.card_filter_add_card_filter_not, Finset.card_univ]

theorem Ms_in {e : E} (hc : G.Ho c e) {v : V} (hv : G.inc e v) :
    (G.Ms c v).card + G.deg v = Fintype.card K + 1 := by
  rw [← Ms_add hc v, add_assoc, deg]
  congr 1
  have : (Finset.univ.filter fun f => G.inc f v ∧ f ≠ e)
      = (Finset.univ.filter fun f => G.inc f v).erase e := by
    ext f; simp [and_comm]
  rw [this, Finset.card_erase_add_one (by simpa using hv)]

theorem Ms_out {e : E} (hc : G.Ho c e) {v : V} (hv : ¬ G.inc e v) :
    (G.Ms c v).card + G.deg v = Fintype.card K := by
  rw [← Ms_add hc v, deg]
  congr 2
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h, fun h' => hv (h' ▸ h)⟩, fun h => h.1⟩

theorem Ms_ge {e : E} (hc : G.Ho c e) (v : V) :
    Fintype.card K ≤ (G.Ms c v).card + G.deg v := by
  by_cases hv : G.inc e v
  · have := Ms_in hc hv; omega
  · exact (Ms_out hc hv).ge

variable (G K) in
/-- No degree exceeds the number of colours. -/
def Dg : Prop := ∀ v, G.deg v ≤ Fintype.card K

theorem ex_miss (hD : G.Dg K) {e : E} (hc : G.Ho c e) {v : V} (hv : G.inc e v) :
    ∃ a, G.miss c v a := by
  have h1 := Ms_in hc hv
  have h2 := hD v
  have : 0 < (G.Ms c v).card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.1 this
  exact ⟨a, mem_Ms.1 ha⟩

/-! ### Kierstead paths on four vertices -/

/-- A Kierstead path `x, e, y, f, z, g, w` whose first colour is missing at `x`. -/
structure Kc (G : MG V E) (c : E → Option K) (e : E) (x y : V) (f : E) (z : V) (g : E) (w : V)
    (α β : K) : Prop where
  ho : G.Ho c e
  hx : G.inc e x
  hy : G.inc e y
  xy : x ≠ y
  fy : G.inc f y
  fz : G.inc f z
  yz : y ≠ z
  gz : G.inc g z
  gw : G.inc g w
  zw : z ≠ w
  wx : w ≠ x
  wy : w ≠ y
  cf : c f = some α
  cg : c g = some β
  ma : G.miss c x α

variable {e f g : E} {x y z w : V} {α β : K}

theorem Kc.fg (h : Kc G c e x y f z g w α β) : f ≠ g := by
  rintro rfl
  rcases two h.fy h.fz h.yz h.gw with h1 | h1
  · exact h.wy h1
  · exact h.zw h1.symm

theorem Kc.ab (h : Kc G c e x y f z g w α β) : α ≠ β := by
  rintro rfl
  exact h.fg (h.ho.pr f g z _ h.cf h.cg h.fz h.gz)

theorem Kc.zx (h : Kc G c e x y f z g w α β) : z ≠ x := by
  rintro rfl
  exact h.ma f h.fz h.cf

theorem Kc.mv (h : Kc G c e x y f z g w α β) {c' : E → Option K} {β' : K} (h0 : G.Ho c' e)
    (h1 : ∀ f, G.inc f x → c' f = c f) (h2 : ∀ f, G.inc f y → c' f = c f)
    (h3 : c' g = some β') : Kc G c' e x y f z g w α β' :=
  { h with ho := h0, cf := (h2 f h.fy).trans h.cf, cg := h3, ma := (miss_congr h1 _).2 h.ma }

theorem k1 (hN : G.NC K) (h : Kc G c e x y f z g w α β) (hb : G.miss c y β)
    (hw : G.miss c w α) : False := by
  have hfe : f ≠ e := fun h' => by have := h.cf; rw [(h.ho.none f).2 h'] at this; simp at this
  have hge : g ≠ e := fun h' => by have := h.cg; rw [(h.ho.none g).2 h'] at this; simp at this
  have hfg := h.fg
  have hab := h.ab
  let c1 := Function.update c g none
  have p1 : G.Pr c1 := upd_none_pr h.ho.pr g
  let c2 := Function.update c1 f (some β)
  have p2 : G.Pr c2 := by
    refine upd_pr p1 fun f' v hf' i1 i2 i3 => ?_
    simp only [c1, Function.update_apply] at i3
    split_ifs at i3 with j
    rcases two h.fy h.fz h.yz i2 with rfl | rfl
    · exact hb f' i1 i3
    · exact j (h.ho.pr f' g _ _ i3 h.cg i1 h.gz)
  let c3 := Function.update c2 e (some α)
  have p3 : G.Pr c3 := by
    refine upd_pr p2 fun f' v hf' i1 i2 i3 => ?_
    simp only [c2, c1, Function.update_apply] at i3
    split_ifs at i3 with j1 j2
    · exact hab (Option.some.inj i3).symm
    · rcases two h.hx h.hy h.xy i2 with rfl | rfl
      · exact h.ma f' i1 i3
      · exact j1 (h.ho.pr f' f _ _ i3 h.cf i1 h.fy)
  have p4 : G.Pr (Function.update c3 g (some α)) := by
    refine upd_pr p3 fun f' v hf' i1 i2 i3 => ?_
    simp only [c3, c2, c1, Function.update_apply] at i3
    split_ifs at i3 with j1 j2
    · subst j1
      rcases two h.hx h.hy h.xy i1 with rfl | rfl <;> rcases two h.gz h.gw h.zw i2 with r | r
      · exact h.zx r.symm
      · exact h.wx r.symm
      · exact h.yz r
      · exact h.wy r.symm
    · exact hab (Option.some.inj i3).symm
    · rcases two h.gz h.gw h.zw i2 with rfl | rfl
      · exact j2 (h.ho.pr f' f _ _ i3 h.cf i1 h.fz)
      · exact hw f' i1 i3
  obtain ⟨f', hf'⟩ := hN _ p4
  simp only [c3, c2, c1, Function.update_apply] at hf'
  split_ifs at hf' with j1 j2 j3
  exact j2 ((h.ho.none f').1 hf')

theorem k2 (hN : G.NC K) (h : Kc G c e x y f z g w α β) (hb : G.miss c x β) {δ : K}
    (h1 : G.miss c y δ) (h2 : G.miss c w δ) (hw : G.miss c w α) : False := by
  have hS := comp_cl (G := G) c β δ x
  have hy := chain hN h.ho h.hx h.hy h.xy hb h1
  have hw' : ¬ G.comp c β δ x w := fun h' =>
    three h.ho.pr h.xy h.wx.symm h.wy.symm (Or.inl hb) (Or.inr h1) (Or.inr h2) hy h'
  have hbd : α ≠ δ := by
    rintro rfl; exact noboth hN h.ho h.hx h.hy h.xy h.ma h1
  have hab := h.ab
  have h' : Kc G (G.sw c β δ (G.comp c β δ x)) e x y f z g w α β :=
    { h with
      ho := h.ho.sw hS
      cf := (sw_other hab hbd f).2 h.cf
      cg := (sw_out hS h.gw hw').trans h.cg
      ma := by
        rw [sw_miss_in hS (comp_refl _ _ _ _), Equiv.swap_apply_of_ne_of_ne hab hbd]; exact h.ma }
  refine k1 hN h' ?_ ?_
  · rw [sw_miss_in hS hy, Equiv.swap_apply_left]; exact h1
  · rw [sw_miss_out hS hw']; exact hw

theorem k3 (hN : G.NC K) (hD : G.Dg K) (h : Kc G c e x y f z g w α β) (hb : G.miss c x β)
    (hw : G.miss c w α) {η : K} (h1 : G.miss c w η) (h2 : η ≠ α)
    (h3 : G.miss c x η ∨ G.miss c y η) : False := by
  rcases h3 with h3 | h3
  · obtain ⟨δ, hd⟩ := ex_miss hD h.ho h.hy
    by_cases hwd : G.miss c w δ
    · exact k2 hN h hb hd hwd hw
    have n1 : α ≠ δ := by rintro rfl; exact hwd hw
    have n2 : β ≠ δ := by rintro rfl; exact noboth hN h.ho h.hx h.hy h.xy hb hd
    have n3 : β ≠ η := by rintro rfl; exact h1 g h.gw h.cg
    obtain ⟨c', r1, r2, r3, r4, r5, r6⟩ :=
      kswap hN h.ho h.hx h.hy h.xy h3 hd h.wx h.wy (Or.inl h1)
    refine k2 hN (h.mv r1 r3 r4 ((r2 β n3 n2 g).2 h.cg)) ((miss_congr r3 _).2 hb)
      ((miss_congr r4 _).2 hd) ?_ ?_
    · rw [r5, Equiv.swap_apply_right]; exact h1
    · rw [r5, Equiv.swap_apply_of_ne_of_ne h2.symm n1]; exact hw
  · exact k2 hN h hb h3 h1 hw

/-- the case in which a colour missing at `y` is missing at `w` -/
theorem k4 (hN : G.NC K) (hD : G.Dg K) (h : Kc G c e x y f z g w α β) (hb : G.miss c x β)
    {δ η : K} (hd : G.miss c y δ) (hwd : G.miss c w δ) (h1 : G.miss c w η) (h2 : η ≠ δ)
    (h3 : G.miss c x η ∨ G.miss c y η) : False := by
  by_cases hw : G.miss c w α
  · exact k2 hN h hb hd hwd hw
  have n1 : η ≠ α := by rintro rfl; exact hw h1
  have n2 : β ≠ δ := by rintro rfl; exact noboth hN h.ho h.hx h.hy h.xy hb hd
  obtain ⟨c', r1, r2, r3, r4, r5, r6⟩ :=
    kswap hN h.ho h.hx h.hy h.xy h.ma hd h.wx h.wy (Or.inr hwd)
  refine k3 hN hD (h.mv r1 r3 r4 ((r2 β h.ab.symm n2 g).2 h.cg)) ((miss_congr r3 _).2 hb)
    (η := η) ?_ ?_ n1 ?_
  · rw [r5, Equiv.swap_apply_left]; exact hwd
  · rw [r5, Equiv.swap_apply_of_ne_of_ne n1 h2]; exact h1
  · rw [miss_congr r3, miss_congr r4]; exact h3

theorem k5 (hN : G.NC K) (hD : G.Dg K) (h : Kc G c e x y f z g w α β) (hb : G.miss c x β)
    {η η' : K} (h1 : G.miss c w η) (h1' : G.miss c w η') (h2 : η ≠ η')
    (h3 : G.miss c x η ∨ G.miss c y η) (h3' : G.miss c x η' ∨ G.miss c y η') : False := by
  rcases h3 with h3 | h3
  · rcases h3' with h3' | h3'
    · obtain ⟨δ, hd⟩ := ex_miss hD h.ho h.hy
      have m1 : η ≠ δ := by rintro rfl; exact noboth hN h.ho h.hx h.hy h.xy h3 hd
      have m2 : η' ≠ δ := by rintro rfl; exact noboth hN h.ho h.hx h.hy h.xy h3' hd
      have n2 : β ≠ δ := by rintro rfl; exact noboth hN h.ho h.hx h.hy h.xy hb hd
      have n3 : β ≠ η := by rintro rfl; exact h1 g h.gw h.cg
      obtain ⟨c', r1, r2, r3, r4, r5, r6⟩ :=
        kswap hN h.ho h.hx h.hy h.xy h3 hd h.wx h.wy (Or.inl h1)
      refine k4 hN hD (h.mv r1 r3 r4 ((r2 β n3 n2 g).2 h.cg)) ((miss_congr r3 _).2 hb)
        ((miss_congr r4 _).2 hd) (η := η') ?_ ?_ m2 (Or.inl ((miss_congr r3 _).2 h3'))
      · rw [r5, Equiv.swap_apply_right]; exact h1
      · rw [r5, Equiv.swap_apply_of_ne_of_ne h2.symm m2]; exact h1'
    · exact k4 hN hD h hb h3' h1' h1 h2 (Or.inl h3)
  · exact k4 hN hD h hb h3 h1 h1' h2.symm h3'

/-- The last vertex of a Kierstead path on four vertices has at most one
missing colour in common with the first two. -/
theorem k6 (hN : G.NC K) (hD : G.Dg K) (h : Kc G c e x y f z g w α β)
    (hb : G.miss c x β ∨ G.miss c y β)
    {η η' : K} (h1 : G.miss c w η) (h1' : G.miss c w η') (h2 : η ≠ η')
    (h3 : G.miss c x η ∨ G.miss c y η) (h3' : G.miss c x η' ∨ G.miss c y η') : False := by
  rcases hb with hb | hb
  · exact k5 hN hD h hb h1 h1' h2 h3 h3'
  have hwa : ¬ G.miss c w α := fun hw => k1 hN h hb hw
  -- nothing missing at `y` is missing at `w`
  have key : ∀ θ, G.miss c w θ → ¬ G.miss c y θ := by
    intro θ ht hy
    have n1 : β ≠ θ := by rintro rfl; exact ht g h.gw h.cg
    obtain ⟨c', r1, r2, r3, r4, r5, r6⟩ :=
      kswap hN h.ho h.hx h.hy h.xy h.ma hy h.wx h.wy (Or.inr ht)
    refine k1 hN (h.mv r1 r3 r4 ((r2 β h.ab.symm n1 g).2 h.cg)) ((miss_congr r4 _).2 hb) ?_
    rw [r5, Equiv.swap_apply_left]; exact ht
  have h3 := h3.resolve_right (key _ h1)
  have h3' := h3'.resolve_right (key _ h1')
  have n1 : β ≠ η := by rintro rfl; exact h1 g h.gw h.cg
  have n2 : β ≠ η' := by rintro rfl; exact h1' g h.gw h.cg
  obtain ⟨c', r1, r2, r3, r4, r5, r6⟩ :=
    kswap hN h.ho h.hx h.hy h.xy h3 hb h.wx h.wy (Or.inl h1)
  refine k4 hN hD (h.mv r1 r3 r4 (β' := η) ?_) ((miss_congr r3 _).2 h3)
    ((miss_congr r4 _).2 hb) (η := η') ?_ ?_ n2.symm (Or.inl ((miss_congr r3 _).2 h3'))
  · rw [r6 g h.gw, h.cg, Option.map_some, Equiv.swap_apply_right]
  · rw [r5, Equiv.swap_apply_right]; exact h1
  · rw [r5, Equiv.swap_apply_of_ne_of_ne h2.symm n2.symm]; exact h1'

theorem k_deg (hN : G.NC K) (hD : G.Dg K) (h : Kc G c e x y f z g w α β)
    (hb : G.miss c x β ∨ G.miss c y β) : Fintype.card K + 1 ≤ G.deg x + G.deg w := by
  obtain ⟨δ, hd⟩ := ex_miss hD h.ho h.hy
  have hdx : δ ∉ G.Ms c x := fun h' => noboth hN h.ho h.hx h.hy h.xy (mem_Ms.1 h') hd
  have h1 := Ms_in h.ho h.hx
  have h2 := Ms_ge h.ho w
  have h3 : (insert δ (G.Ms c x) ∩ G.Ms c w).card ≤ 1 := by
    refine Finset.card_le_one.2 fun η h4 η' h5 => ?_
    by_contra hne
    simp only [Finset.mem_inter, Finset.mem_insert, mem_Ms] at h4 h5
    refine k6 hN hD h hb h4.2 h5.2 hne ?_ ?_
    · rcases h4.1 with rfl | h6
      · exact Or.inr hd
      · exact Or.inl h6
    · rcases h5.1 with rfl | h6
      · exact Or.inr hd
      · exact Or.inl h6
  have h4 := Finset.card_union_add_card_inter (insert δ (G.Ms c x)) (G.Ms c w)
  have h5 := Finset.card_le_univ (insert δ (G.Ms c x) ∪ G.Ms c w)
  rw [Finset.card_insert_of_notMem hdx] at h4
  omega

/-! ### Fans with two and three leaves -/

theorem ne_hole (hc : G.Ho c e) (hf : c f = some a) : f ≠ e := fun h => by
  rw [(hc.none f).2 h] at hf; simp at hf

/-- moving the uncoloured edge from `xy` to `yz` -/
theorem shift (hN : G.NC K) (hc : G.Ho c e) (hx : G.inc e x) (hy : G.inc e y) (hxy : x ≠ y)
    (fy : G.inc f y) (hf : c f = some α) (ma : G.miss c x α) :
    G.Ho (Function.update (Function.update c f none) e (some α)) f := by
  have hfe := ne_hole hc hf
  refine ⟨upd_pr (upd_none_pr hc.pr f) fun f' v hf' i1 i2 i3 => ?_, fun f' => ?_⟩
  · simp only [Function.update_apply] at i3
    split_ifs at i3 with j
    rcases two hx hy hxy i2 with rfl | rfl
    · exact ma f' i1 i3
    · exact j (hc.pr f' f _ _ i3 hf i1 fy)
  · simp only [Function.update_apply]
    split_ifs with j1 j2
    · simp [j1, hfe.symm]
    · simp [j2]
    · simp only [j2, iff_false]
      exact fun h => j1 ((hc.none f').1 h)

theorem fan3a (hN : G.NC K) (hc : G.Ho c e) (hx : G.inc e x) (hy : G.inc e y) (hxy : x ≠ y)
    (fy : G.inc f y) (fz : G.inc f z) (hyz : y ≠ z) (hf : c f = some α) (ma : G.miss c x α)
    (h1 : G.miss c y a) (h2 : G.miss c z a) : False := by
  have hh := shift hN hc hx hy hxy fy hf ma
  have haa : α ≠ a := by rintro rfl; exact h1 f fy hf
  have hzx : z ≠ x := by rintro rfl; exact ma f fz hf
  refine noboth hN hh fy fz hyz (a := a) ?_ ?_
  · intro f' h3 h4
    simp only [Function.update_apply] at h4
    split_ifs at h4 with j1 j2
    · exact haa (Option.some.inj h4)
    · exact h1 f' h3 h4
  · intro f' h3 h4
    simp only [Function.update_apply] at h4
    split_ifs at h4 with j1 j2
    · exact haa (Option.some.inj h4)
    · exact h2 f' h3 h4

theorem fan3b (hN : G.NC K) (hD : G.Dg K) (hc : G.Ho c e) (hx : G.inc e x) (hy : G.inc e y)
    (hxy : x ≠ y) (fy : G.inc f y) (fz : G.inc f z) (hyz : y ≠ z) (hf : c f = some α)
    (ma : G.miss c x α) (h1 : G.miss c x a) (h2 : G.miss c z a) : False := by
  obtain ⟨δ, hd⟩ := ex_miss hD hc hy
  have hzx : z ≠ x := by rintro rfl; exact ma f fz hf
  obtain ⟨c', r1, r2, r3, r4, r5, r6⟩ := kswap hN hc hx hy hxy h1 hd hzx hyz.symm (Or.inl h2)
  refine fan3a hN r1 hx hy hxy fy fz hyz ((r4 f fy).trans hf) ((miss_congr r3 _).2 ma)
    ((miss_congr r4 _).2 hd) ?_
  rw [r5, Equiv.swap_apply_right]; exact h2

theorem fanchain (hN : G.NC K) (hc : G.Ho c e) (hx : G.inc e x) (hy : G.inc e y)
    (hxy : x ≠ y) (fy : G.inc f y) (fz : G.inc f z) (hyz : y ≠ z) (hf : c f = some α)
    (ma : G.miss c x α) (h1 : G.miss c y b) (h2 : G.miss c z a) : G.comp c a b z y := by
  by_contra h
  have hS := comp_cl (G := G) c a b z
  have n1 : α ≠ a := by rintro rfl; exact h2 f fz hf
  have n2 : α ≠ b := by rintro rfl; exact h1 f fy hf
  refine fan3a hN (hc.sw hS) hx hy hxy fy fz hyz ((sw_other n1 n2 f).2 hf) ?_
    ((sw_miss_out hS h _).2 h1) ?_
  · intro f' h3 h4
    exact ma f' h3 ((sw_other n1 n2 f').1 h4)
  · rw [sw_miss_in hS (comp_refl _ _ _ _), Equiv.swap_apply_right]; exact h2

/-- two leaves of a fan, both joined by colours missing at `x` -/
theorem fan4a (hN : G.NC K) (hD : G.Dg K) (hc : G.Ho c e) (hx : G.inc e x) (hy : G.inc e y)
    (hxy : x ≠ y) (fy : G.inc f y) (fz : G.inc f z) (hyz : y ≠ z) (hf : c f = some α)
    (ma : G.miss c x α) (gy : G.inc g y) (gw : G.inc g w) (hyw : y ≠ w) (hg : c g = some β)
    (mb : G.miss c x β) (hzw : z ≠ w) (h1 : G.miss c z a) (h2 : G.miss c w a) : False := by
  obtain ⟨δ, hd⟩ := ex_miss hD hc hy
  have r1 := fanchain hN hc hx hy hxy fy fz hyz hf ma hd h1
  have r2 := fanchain hN hc hx hy hxy gy gw hyw hg mb hd h2
  exact three hc.pr hyz hyw hzw (Or.inr hd) (Or.inl h1) (Or.inl h2) (comp_symm r1) (comp_symm r2)

/-- a fan `x, z, w` at `y` in which the edge to `w` has a colour missing at `x` or at `z` -/
theorem fan4 (hN : G.NC K) (hD : G.Dg K) (hc : G.Ho c e) (hx : G.inc e x) (hy : G.inc e y)
    (hxy : x ≠ y) (fy : G.inc f y) (fz : G.inc f z) (hyz : y ≠ z) (hf : c f = some α)
    (ma : G.miss c x α) (gy : G.inc g y) (gw : G.inc g w) (hyw : y ≠ w) (hg : c g = some β)
    (mb : G.miss c x β ∨ G.miss c z β) (hzw : z ≠ w) (hxw : x ≠ w)
    (h1 : G.miss c w a) : ¬ G.miss c x a ∧ ¬ G.miss c y a ∧ ¬ G.miss c z a := by
  rcases mb with mb | mb
  · exact ⟨fun h => fan3b hN hD hc hx hy hxy gy gw hyw hg mb h h1,
      fun h => fan3a hN hc hx hy hxy gy gw hyw hg mb h h1,
      fun h => fan4a hN hD hc hx hy hxy fy fz hyz hf ma gy gw hyw hg mb hzw h h1⟩
  have hh := shift hN hc hx hy hxy fy hf ma
  have hfe := ne_hole hc hf
  have hge := ne_hole hc hg
  have hgf : g ≠ f := by
    rintro rfl
    rcases two fy fz hyz gw with h | h
    · exact hyw h.symm
    · exact hzw h.symm
  have hzx : z ≠ x := by rintro rfl; exact ma f fz hf
  set c1 := Function.update (Function.update c f none) e (some α) with hc1
  have hg1 : c1 g = some β := by simp [hc1, Function.update_apply, hge, hgf, hg]
  have he1 : c1 e = some α := by simp [hc1]
  -- missing colours after the shift
  have mz : ∀ d, G.miss c z d → G.miss c1 z d := by
    intro d hd f' h3 h4
    simp only [hc1, Function.update_apply] at h4
    split_ifs at h4 with j1 j2
    · subst j1
      rcases two hx hy hxy h3 with r | r
      · exact hzx r
      · exact hyz r.symm
    · exact hd f' h3 h4
  have mza : G.miss c1 z α := by
    intro f' h3 h4
    simp only [hc1, Function.update_apply] at h4
    split_ifs at h4 with j1 j2
    · subst j1
      rcases two hx hy hxy h3 with r | r
      · exact hzx r
      · exact hyz r.symm
    · exact j2 (hc.pr f' f _ _ h4 hf h3 fz)
  have mw : G.miss c1 w a := by
    intro f' h3 h4
    simp only [hc1, Function.update_apply] at h4
    split_ifs at h4 with j1 j2
    · subst j1
      rcases two hx hy hxy h3 with r | r
      · exact hxw r.symm
      · exact hyw r.symm
    · exact h1 f' h3 h4
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_cases haa : a = α
    · subst haa
      exact fan3b hN hD hh fz fy hyz.symm gy gw hyw hg1 (mz _ mb) mza mw
    · refine fan4a hN hD hh fz fy hyz.symm hy hx hxy.symm he1 mza gy gw hyw hg1 (mz _ mb) hxw
        (a := a) ?_ mw
      intro f' h3 h4
      simp only [hc1, Function.update_apply] at h4
      split_ifs at h4 with j1 j2
      · exact haa (Option.some.inj h4).symm
      · exact h f' h3 h4
  · refine fan3a hN hh fz fy hyz.symm gy gw hyw hg1 (mz _ mb) (a := a) ?_ mw
    intro f' h3 h4
    simp only [hc1, Function.update_apply] at h4
    split_ifs at h4 with j1 j2
    · rw [← Option.some.inj h4] at h
      exact h f fy hf
    · exact h f' h3 h4
  · exact fan3b hN hD hh fz fy hyz.symm gy gw hyw hg1 (mz _ mb) (mz _ h) mw

end MG

namespace MG

variable {V E K : Type} {G : MG V E} {c : E → Option K} {a b : K}

variable (G) in
/-- `v'` is the vertex associated with the colour `a` at `v`: either `a` is missing at `v = v'`, or
`a` is on an edge from `v` to `v' ≠ x` with `v'` in the class `S`. -/
def As (S : V → Prop) (x : V) (c : E → Option K) (v : V) (a : K) (v' : V) : Prop :=
  (G.miss c v a ∧ v' = v) ∨
    ∃ g, G.inc g v ∧ G.inc g v' ∧ v' ≠ v ∧ c g = some a ∧ S v' ∧ v' ≠ x

variable (G) in
/-- The colour `a` belongs to the set `B_v(S)`. -/
def B (S : V → Prop) (x : V) (c : E → Option K) (v : V) (a : K) : Prop := ∃ v', G.As S x c v a v'

theorem As_congr {S : V → Prop} {x v v' : V} {c' : E → Option K}
    (h : ∀ f, c' f = some a ↔ c f = some a) : G.As S x c' v a v' ↔ G.As S x c v a v' := by
  simp only [As, miss, ne_eq, h]

theorem B_congr {S : V → Prop} {x v : V} {c' : E → Option K}
    (h : ∀ f, c' f = some a ↔ c f = some a) : G.B S x c' v a ↔ G.B S x c v a := by
  simp only [B, As_congr h]

theorem B_mono {S T : V → Prop} {x v : V} (h : ∀ v, S v → T v) (hB : G.B S x c v a) :
    G.B T x c v a := by
  obtain ⟨v', h1 | ⟨g, h1, h2, h3, h4, h5, h6⟩⟩ := hB
  · exact ⟨v', Or.inl h1⟩
  · exact ⟨v', Or.inr ⟨g, h1, h2, h3, h4, h v' h5, h6⟩⟩

variable [Fintype V] [Fintype E] [Fintype K]

variable (G) in
/-- The multiplicity of the pair `x`, `v`. -/
noncomputable def mu (x v : V) : ℕ := (Finset.univ.filter fun f => G.inc f x ∧ G.inc f v).card

variable (G) in
/-- The number of edges from `v` to vertices outside `S`. -/
noncomputable def ns (S : V → Prop) (v : V) : ℕ :=
  (Finset.univ.filter fun f => G.inc f v ∧ ¬ S (G.oth f v)).card

variable (G K) in
/-- small vertices -/
def Sm (v : V) : Prop := 3 * G.deg v < Fintype.card K + 1

variable (G K) in
/-- vertices that are not high -/
def Lo (v : V) : Prop := 3 * G.deg v < 2 * (Fintype.card K + 1)

theorem Sm_Lo (v : V) (h : G.Sm K v) : G.Lo K v := by unfold Sm Lo at *; omega

theorem B_card {S : V → Prop} {e : E} {x v : V} (hc : G.Ho c e) (hx : G.inc e x) (hxS : S x)
    (hxv : v ≠ x) :
    Fintype.card K + (if G.inc e v then 1 else 0)
      ≤ (Finset.univ.filter fun a => G.B S x c v a).card + G.ns S v + G.mu x v := by
  have h1 : (Finset.univ.filter fun a => ¬ G.B S x c v a).card
      ≤ (Finset.univ.filter fun f => G.inc f v ∧ f ≠ e ∧ (S (G.oth f v) → G.oth f v = x)).card := by
    refine col_le hc.pr _ _ fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    have h2 : ¬ G.miss c v a := fun h => ha ⟨v, Or.inl ⟨h, rfl⟩⟩
    obtain ⟨f, h3, h4⟩ := not_miss.1 h2
    refine ⟨f, ⟨h3, fun h => ?_, fun h => ?_⟩, h4⟩
    · rw [(hc.none f).2 h] at h4; simp at h4
    · by_contra h5
      exact ha ⟨_, Or.inr ⟨f, h3, inc_oth h3, oth_ne h3, h4, h, h5⟩⟩
  have h2 : (Finset.univ.filter fun f => G.inc f v ∧ f ≠ e ∧ (S (G.oth f v) → G.oth f v = x))
      ⊆ (Finset.univ.filter fun f => G.inc f v ∧ ¬ S (G.oth f v)) ∪
        (Finset.univ.filter fun f => G.inc f x ∧ G.inc f v).erase e := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_erase] at hf ⊢
    by_cases h3 : S (G.oth f v)
    · refine Or.inr ⟨hf.2.1, ?_, hf.1⟩
      rw [← hf.2.2 h3]; exact inc_oth hf.1
    · exact Or.inl ⟨hf.1, h3⟩
  have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
  have h4 : ((Finset.univ.filter fun f => G.inc f x ∧ G.inc f v).erase e).card
      + (if G.inc e v then 1 else 0) ≤ G.mu x v := by
    split_ifs with h5
    · rw [Finset.card_erase_add_one (by simp [hx, h5])]; rfl
    · exact Finset.card_le_card (Finset.erase_subset _ _)
  have h5 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
    (fun a => G.B S x c v a)
  rw [Finset.card_univ] at h5
  change _ ≤ _ + (Finset.univ.filter fun f => G.inc f v ∧ ¬ S (G.oth f v)).card + _
  omega

variable {e f g : E} {x y z w : V} {α β : K}

theorem adj_deg (hN : G.NC K) (hc : G.Ho c e) (hx : G.inc e x) (hy : G.inc e y) (hxy : x ≠ y) :
    Fintype.card K + 2 ≤ G.deg x + G.deg y := by
  have h1 := Ms_in hc hx
  have h2 := Ms_in hc hy
  have h3 : Disjoint (G.Ms c x) (G.Ms c y) := Finset.disjoint_left.2 fun a h4 h5 =>
    noboth hN hc hx hy hxy (mem_Ms.1 h4) (mem_Ms.1 h5)
  have h4 := Finset.card_le_univ (G.Ms c x ∪ G.Ms c y)
  rw [Finset.card_union_of_disjoint h3] at h4
  omega

theorem fan3_deg (hN : G.NC K) (hD : G.Dg K) (hc : G.Ho c e) (hx : G.inc e x) (hy : G.inc e y)
    (hxy : x ≠ y) (fy : G.inc f y) (fz : G.inc f z) (hyz : y ≠ z) (hf : c f = some α)
    (ma : G.miss c x α) : 2 * Fintype.card K + 2 ≤ G.deg x + G.deg y + G.deg z := by
  have h1 := Ms_in hc hx
  have h2 := Ms_in hc hy
  have h2' := Ms_ge hc z
  have h3 : Disjoint (G.Ms c x) (G.Ms c y) := Finset.disjoint_left.2 fun a h4 h5 =>
    noboth hN hc hx hy hxy (mem_Ms.1 h4) (mem_Ms.1 h5)
  have h5 : Disjoint (G.Ms c x ∪ G.Ms c y) (G.Ms c z) := Finset.disjoint_left.2 fun a h4 h5 => by
    rcases Finset.mem_union.1 h4 with h4 | h4
    · exact fan3b hN hD hc hx hy hxy fy fz hyz hf ma (mem_Ms.1 h4) (mem_Ms.1 h5)
    · exact fan3a hN hc hx hy hxy fy fz hyz hf ma (mem_Ms.1 h4) (mem_Ms.1 h5)
  have h4 := Finset.card_le_univ (G.Ms c x ∪ G.Ms c y ∪ G.Ms c z)
  rw [Finset.card_union_of_disjoint h5, Finset.card_union_of_disjoint h3] at h4
  omega

/-- Lemma 2.3 (a) of the paper. -/
theorem l23 (hN : G.NC K) (hD : G.Dg K) (hc : G.Ho c e) (hx : G.inc e x) (hy : G.inc e y)
    (hxy : x ≠ y) (hs : G.Sm K x) (fy : G.inc f y) (fz : G.inc f z) (hyz : y ≠ z)
    (hf : c f = some α) (ma : G.miss c x α) :
    ¬ G.Lo K y ∧ ¬ G.Lo K z ∧ (∀ a, G.miss c x a → ¬ G.B (G.Lo K) x c y a) ∧
      (∀ a, G.miss c x a → ¬ G.B (G.Lo K) x c z a) ∧
      (∀ a, G.B (G.Lo K) x c y a → ¬ G.B (G.Lo K) x c z a) := by
  have hDy := hD y
  have hDz := hD z
  have d1 := adj_deg hN hc hx hy hxy
  -- edges at `y` with a colour missing at `x` go to high vertices
  have hyu : ∀ g u a, G.inc g y → G.inc g u → y ≠ u → c g = some a → G.miss c x a →
      ¬ G.Lo K u := by
    intro g u a h1 h2 h3 h4 h5 h6
    have := fan3_deg hN hD hc hx hy hxy h1 h2 h3 h4 h5
    unfold Lo Sm at *; omega
  have hyh : ¬ G.Lo K y := by unfold Lo Sm at *; omega
  have hzh := hyu f z α fy fz hyz hf ma
  have hyB : ∀ a, G.miss c x a → ¬ G.B (G.Lo K) x c y a := by
    rintro a h1 ⟨v', ⟨h2, _⟩ | ⟨g, h2, h3, h4, h5, h6, h7⟩⟩
    · exact noboth hN hc hx hy hxy h1 h2
    · exact hyu g v' a h2 h3 h4.symm h5 h1 h6
  have hzB : ∀ a, G.miss c x a → ¬ G.B (G.Lo K) x c z a := by
    rintro a h1 ⟨v', ⟨h2, _⟩ | ⟨g, h2, h3, h4, h5, h6, h7⟩⟩
    · exact fan3b hN hD hc hx hy hxy fy fz hyz hf ma h1 h2
    · have hv : v' ≠ y := by rintro rfl; exact hyh h6
      have := k_deg hN hD ⟨hc, hx, hy, hxy, fy, fz, hyz, h2, h3, h4.symm, h7, hv, hf, h5, ma⟩
        (Or.inl h1)
      unfold Lo Sm at *; omega
  refine ⟨hyh, hzh, hyB, hzB, ?_⟩
  -- first the case in which the colour is missing at `y`
  have key : ∀ c : E → Option K, G.Ho c e → c f = some α → G.miss c x α → ∀ a, G.miss c y a →
      ¬ G.B (G.Lo K) x c z a := by
    rintro c hc hf ma a h1 ⟨v', ⟨h2, _⟩ | ⟨g, h2, h3, h4, h5, h6, h7⟩⟩
    · exact fan3a hN hc hx hy hxy fy fz hyz hf ma h1 h2
    · have hv : v' ≠ y := by rintro rfl; exact hyh h6
      have := k_deg hN hD ⟨hc, hx, hy, hxy, fy, fz, hyz, h2, h3, h4.symm, h7, hv, hf, h5, ma⟩
        (Or.inr h1)
      unfold Lo Sm at *; omega
  intro β hB1 hB2
  have hxβ : ¬ G.miss c x β := fun h => hyB β h hB1
  obtain ⟨y', ⟨h2, _⟩ | ⟨g, gy, gy', hyy', hg, hlo, hy'x⟩⟩ := hB1
  · exact key c hc hf ma β h2 hB2
  obtain ⟨θ, hθ⟩ := ex_miss hD hc hy
  have hβθ : β ≠ θ := by rintro rfl; exact hθ g gy hg
  -- a colour `δ ≠ α` missing at `x` and `y'`
  obtain ⟨δ, hδα, hδx, hδy⟩ : ∃ δ, δ ≠ α ∧ G.miss c x δ ∧ G.miss c y' δ := by
    by_contra hcon
    push Not at hcon
    have h1 : ((G.Ms c x).erase α).card
        ≤ ((Finset.univ.filter fun f => G.inc f y').erase g).card := by
      refine col_le hc.pr _ _ fun d hd => ?_
      rw [Finset.mem_erase, mem_Ms] at hd
      obtain ⟨f', h3, h4⟩ := not_miss.1 (hcon d hd.1 hd.2)
      refine ⟨f', ?_, h4⟩
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, h3⟩
      rintro rfl
      rw [hg] at h4
      exact hxβ (Option.some.inj h4 ▸ hd.2)
    rw [Finset.card_erase_of_mem (mem_Ms.2 ma), Finset.card_erase_of_mem (by simpa using gy')] at h1
    have h2 := Ms_in hc hx
    have h3 : 0 < G.deg y' := Finset.card_pos.2 ⟨g, by simpa using gy'⟩
    change _ ≤ G.deg y' - 1 at h1
    unfold Lo Sm at *; omega
  have hδθ : δ ≠ θ := by rintro rfl; exact noboth hN hc hx hy hxy hδx hθ
  have hβδ : β ≠ δ := by rintro rfl; exact hxβ hδx
  obtain ⟨c', r1, r2, r3, r4, r5, r6⟩ := kswap hN hc hx hy hxy hδx hθ hy'x hyy' (Or.inl hδy)
  have hg' : c' g = some β := (r4 g gy).trans hg
  have hf' : c' f = some α := (r4 f fy).trans hf
  have hB2' : G.B (G.Lo K) x c' z β := (B_congr (r2 β hβδ hβθ)).2 hB2
  have hθ' : G.miss c' y' θ := by rw [r5, Equiv.swap_apply_right]; exact hδy
  have hθy : G.miss c' y θ := (miss_congr r4 _).2 hθ
  -- recolour `g` with `θ`
  have hge := ne_hole r1 hg'
  have hc2 : G.Ho (Function.update c' g (some θ)) e := by
    refine ⟨upd_pr r1.pr fun f' v _ i1 i2 => ?_, fun f' => ?_⟩
    · rcases two gy gy' hyy'.symm i2 with rfl | rfl
      · exact hθy f' i1
      · exact hθ' f' i1
    · by_cases h : f' = g
      · subst h; simp [hge]
      · rw [Function.update_of_ne h]; exact r1.none f'
  have hfg : f ≠ g := by
    rintro rfl
    rcases two fy fz hyz gy' with h | h
    · exact hyy' h
    · rw [h] at hlo; exact hzh hlo
  refine key _ hc2 ?_ ?_ β ?_ ?_
  · rw [Function.update_of_ne hfg]; exact hf'
  · intro f' h1 h2
    by_cases h : f' = g
    · subst h
      rcases two gy gy' hyy'.symm h1 with r | r
      · exact hxy r
      · exact hy'x r.symm
    · rw [Function.update_of_ne h] at h2
      exact (miss_congr r3 _).2 ma f' h1 h2
  · intro f' h1 h2
    by_cases h : f' = g
    · subst h
      rw [Function.update_self] at h2
      exact hβθ (Option.some.inj h2).symm
    · rw [Function.update_of_ne h] at h2
      exact h (r1.pr f' g y _ h2 hg' h1 gy)
  · obtain ⟨v', ⟨h2, h3⟩ | ⟨g', h2, h3, h4, h5, h6, h7⟩⟩ := hB2'
    · refine ⟨v', Or.inl ⟨fun f' h1 h4 => ?_, h3⟩⟩
      by_cases h : f' = g
      · subst h
        rw [Function.update_self] at h4
        exact hβθ (Option.some.inj h4).symm
      · rw [Function.update_of_ne h] at h4
        exact h2 f' h1 h4
    · refine ⟨v', Or.inr ⟨g', h2, h3, h4, ?_, h6, h7⟩⟩
      rw [Function.update_of_ne]
      · exact h5
      · rintro rfl
        rcases two gy gy' hyy'.symm h2 with r | r
        · exact hyz r.symm
        · exact hzh (r ▸ hlo)

/-- Lemma 2.3 (b) of the paper. -/
theorem l23b (hN : G.NC K) (hD : G.Dg K) (hc : G.Ho c e) (hx : G.inc e x) (hy : G.inc e y)
    (hxy : x ≠ y) (hs : G.Sm K x) (fy : G.inc f y) (fz : G.inc f z) (hyz : y ≠ z)
    (hf : c f = some α) (ma : G.miss c x α) :
    Fintype.card K + 1 ≤ G.ns (G.Lo K) y + G.deg x ∧ Fintype.card K + 1 ≤ G.ns (G.Lo K) z + G.deg x ∧
    2 * Fintype.card K + 2 ≤ G.ns (G.Lo K) y + G.ns (G.Lo K) z + G.deg x + G.mu x y + G.mu x z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := l23 hN hD hc hx hy hxy hs fy fz hyz hf ma
  have m1 := Ms_in hc hx
  have hzx : z ≠ x := by rintro rfl; exact ma f fz hf
  have gen : ∀ v, (∀ a, G.miss c x a → ¬ G.B (G.Lo K) x c v a) → v ≠ x →
      (G.Ms c x).card ≤ G.ns (G.Lo K) v := by
    intro v hv hvx
    refine col_le hc.pr _ _ fun a ha => ?_
    rw [mem_Ms] at ha
    have h6 : ¬ G.miss c v a := fun h => hv a ha ⟨v, Or.inl ⟨h, rfl⟩⟩
    obtain ⟨f', h7, h8⟩ := not_miss.1 h6
    refine ⟨f', ?_, h8⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨h7, fun h9 => hv a ha ⟨_, Or.inr ⟨f', h7, inc_oth h7, oth_ne h7, h8, h9, ?_⟩⟩⟩
    intro h10
    exact ha f' (h10 ▸ inc_oth h7) h8
  have g1 := gen y h3 hxy.symm
  have g2 := gen z h4 hzx
  have b1 := B_card (S := G.Lo K) (v := y) hc hx (Sm_Lo x hs) hxy.symm
  have b2 := B_card (S := G.Lo K) (v := z) hc hx (Sm_Lo x hs) hzx
  rw [if_pos hy] at b1
  have d1 : Disjoint (G.Ms c x) (Finset.univ.filter fun a => G.B (G.Lo K) x c y a) :=
    Finset.disjoint_left.2 fun a h6 h7 => h3 a (mem_Ms.1 h6) (by simpa using h7)
  have d2 : Disjoint (G.Ms c x ∪ Finset.univ.filter fun a => G.B (G.Lo K) x c y a)
      (Finset.univ.filter fun a => G.B (G.Lo K) x c z a) :=
    Finset.disjoint_left.2 fun a h6 h7 => by
      have h7 : G.B (G.Lo K) x c z a := by simpa using h7
      rcases Finset.mem_union.1 h6 with h6 | h6
      · exact h4 a (mem_Ms.1 h6) h7
      · exact h5 a (by simpa using h6) h7
  have hu := Finset.card_le_univ (G.Ms c x ∪ (Finset.univ.filter fun a => G.B (G.Lo K) x c y a)
    ∪ Finset.univ.filter fun a => G.B (G.Lo K) x c z a)
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1] at hu
  refine ⟨by omega, by omega, ?_⟩
  split_ifs at b2 <;> omega

end MG

namespace MG

variable {V E K : Type} {G : MG V E} {c : E → Option K} {a b : K}

theorem upd_same {c : E → Option K} {g : E} {o : Option K} (h1 : c g ≠ some a) (h2 : o ≠ some a)
    (f : E) : Function.update c g o f = some a ↔ c f = some a := by
  by_cases h : f = g
  · subst h; simp [h1, h2]
  · rw [Function.update_of_ne h]

theorem miss_class {c c' : E → Option K} {v : V} (h : ∀ f, c' f = some a ↔ c f = some a) :
    G.miss c' v a ↔ G.miss c v a := by simp only [miss, ne_eq, h]

variable [Fintype V] [Fintype E] [Fintype K]

variable {e f g : E} {x y z w : V} {α β : K}

theorem obs (hc : G.Ho c e) (hx : G.inc e x) (hs : G.Sm K x) (hw : G.Sm K w) (Q : Finset K)
    (hQ : Q.card ≤ G.deg x + 1) {d : K} (hf : G.inc f w) (hfd : c f = some d)
    (hd : G.miss c x d → d ∈ Q) : ∃ l, G.miss c x l ∧ l ∉ Q ∧ G.miss c w l := by
  by_contra hcon
  push Not at hcon
  have h1 : (G.Ms c x \ Q).card ≤ ((Finset.univ.filter fun f => G.inc f w).erase f).card := by
    refine col_le hc.pr _ _ fun l hl => ?_
    rw [Finset.mem_sdiff, mem_Ms] at hl
    obtain ⟨f', h3, h4⟩ := not_miss.1 (hcon l hl.1 hl.2)
    refine ⟨f', ?_, h4⟩
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, h3⟩
    rintro rfl
    rw [hfd] at h4
    obtain rfl := Option.some.inj h4
    exact hl.2 (hd hl.1)
  rw [Finset.card_erase_of_mem (by simpa using hf)] at h1
  have h2 := Ms_in hc hx
  have h3 : 0 < G.deg w := Finset.card_pos.2 ⟨f, by simpa using hf⟩
  have h4 := Finset.le_card_sdiff Q (G.Ms c x)
  change _ ≤ G.deg w - 1 at h1
  unfold Sm at *; omega

theorem obs2 (hN : G.NC K) (hc : G.Ho c e) (hx : G.inc e x) (hy : G.inc e y) (hxy : x ≠ y)
    (hs : G.Sm K x) (hw : G.Sm K w) (hwx : w ≠ x) (hwy : w ≠ y) (Q : Finset K)
    (hQ : Q.card ≤ G.deg x + 1) {d : K} (hf : G.inc f w) (hfd : c f = some d)
    (hd : G.miss c x d → d ∈ Q) {θ : K} (hθ : G.miss c y θ) :
    ∃ c', G.Ho c' e ∧ G.miss c' w θ ∧
      (∀ a, a ≠ θ → (G.miss c x a → a ∈ Q) → ∀ f, c' f = some a ↔ c f = some a) ∧
      (∀ f, G.inc f x → c' f = c f) ∧ (∀ f, G.inc f y → c' f = c f) := by
  obtain ⟨l, h1, h2, h3⟩ := obs hc hx hs hw Q hQ hf hfd hd
  obtain ⟨c', r1, r2, r3, r4, r5, r6⟩ := kswap hN hc hx hy hxy h1 hθ hwx hwy (Or.inl h3)
  refine ⟨c', r1, by rw [r5, Equiv.swap_apply_right]; exact h3, fun a ha ha' => r2 a ?_ ha, r3, r4⟩
  rintro rfl; exact h2 (ha' h1)

/-- one step of type (A1) -/
theorem redA (hN : G.NC K) (hc : G.Ho c e) (hx : G.inc e x) (hy : G.inc e y) (hxy : x ≠ y)
    (hs : G.Sm K x) (hyh : ¬ G.Sm K y) {e1 : E} (hx1 : G.inc e1 x) (he1 : c e1 = some β)
    (hB : G.B (G.Sm K) x c y β) {θ : K} (hθ : G.miss c y θ) (Q : Finset K)
    (hQ : Q.card ≤ G.deg x + 1) :
    ∃ c', G.Ho c' e1 ∧ ∀ a, a ≠ θ → a ≠ β → (G.miss c x a → a ∈ Q) →
      ∀ f, c' f = some a ↔ c f = some a := by
  have fin : ∀ c1, G.Ho c1 e → c1 e1 = some β → G.miss c1 y β →
      ∃ c', G.Ho c' e1 ∧ ∀ a, a ≠ β → ∀ f, c' f = some a ↔ c1 f = some a := by
    intro c1 h1 h2 h3
    refine ⟨_, shift hN h1 hy hx hxy.symm hx1 h2 h3, fun a ha f => ?_⟩
    rw [upd_same, upd_same]
    · rw [h2]; simpa using ha.symm
    · simp
    · rw [Function.update_apply, (h1.none e).2 rfl]; simp
    · simpa using ha.symm
  obtain ⟨y', ⟨h2, _⟩ | ⟨g, gy, gy', hyy', hg, hlo, hy'x⟩⟩ := hB
  · obtain ⟨c', h3, h4⟩ := fin c hc he1 h2
    exact ⟨c', h3, fun a _ h5 _ => h4 a h5⟩
  have hβθ : β ≠ θ := by rintro rfl; exact hθ g gy hg
  have hxβ : ¬ G.miss c x β := fun h => h e1 hx1 he1
  obtain ⟨c1, r1, r2, r3, r4, r5⟩ := obs2 hN hc hx hy hxy hs hlo hy'x hyy' Q hQ gy' hg
    (fun h => absurd h hxβ) hθ
  have hg1 : c1 g = some β := (r5 g gy).trans hg
  have hge := ne_hole r1 hg1
  have hc2 : G.Ho (Function.update c1 g (some θ)) e := by
    refine ⟨upd_pr r1.pr fun f' v _ i1 i2 => ?_, fun f' => ?_⟩
    · rcases two gy gy' hyy'.symm i2 with rfl | rfl
      · exact (miss_congr r5 _).2 hθ f' i1
      · exact r2 f' i1
    · by_cases h : f' = g
      · subst h; simp [hge]
      · rw [Function.update_of_ne h]; exact r1.none f'
  have hg1' : e1 ≠ g := by
    rintro rfl
    rcases two gy gy' hyy'.symm hx1 with h | h
    · exact hxy h
    · exact hy'x h.symm
  obtain ⟨c', h3, h4⟩ := fin _ hc2 (by rw [Function.update_of_ne hg1', r4 e1 hx1]; exact he1) (by
    intro f' h1 h2
    by_cases h : f' = g
    · subst h
      rw [Function.update_self] at h2
      exact hβθ (Option.some.inj h2).symm
    · rw [Function.update_of_ne h] at h2
      exact h (r1.pr f' g y _ h2 hg1 h1 gy))
  refine ⟨c', h3, fun a h5 h6 h7 f' => ?_⟩
  rw [h4 a h6, upd_same, r3 a h5 h7]
  · rw [hg1]; simpa using h6.symm
  · simpa using h5.symm

/-- one step of type (A2) -/
theorem redB (hN : G.NC K) (hD : G.Dg K) (hc : G.Ho c e) (hx : G.inc e x) (hy : G.inc e y)
    (hxy : x ≠ y) (hs : G.Sm K x) {e1 : E} {y1 : V} (hx1 : G.inc e1 x) (hy1 : G.inc e1 y1)
    (hy1x : y1 ≠ x) (hy1y : y1 ≠ y) (he1 : c e1 = some β)
    (fy : G.inc f y) (fz : G.inc f z) (hyz : y ≠ z) (hf : c f = some α) (ma : G.miss c x α)
    (hB : G.B (G.Sm K) x c z β) {θ : K} (hθ : G.miss c y θ) (Q : Finset K)
    (hQ : Q.card ≤ G.deg x + 1) (hαQ : α ∈ Q) :
    ∃ c', G.Ho c' e1 ∧ ∀ a, a ≠ θ → a ≠ β → a ≠ α → (G.miss c x a → a ∈ Q) →
      ∀ f, c' f = some a ↔ c f = some a := by
  have fin : ∀ c1, G.Ho c1 e → c1 e1 = some β → G.miss c1 y β →
      ∃ c', G.Ho c' e1 ∧ ∀ a, a ≠ β → ∀ f, c' f = some a ↔ c1 f = some a := by
    intro c1 h1 h2 h3
    refine ⟨_, shift hN h1 hy hx hxy.symm hx1 h2 h3, fun a ha f => ?_⟩
    rw [upd_same, upd_same]
    · rw [h2]; simpa using ha.symm
    · simp
    · rw [Function.update_apply, (h1.none e).2 rfl]; simp
    · simpa using ha.symm
  by_cases hθβ : θ = β
  · subst hθβ
    obtain ⟨c', h3, h4⟩ := fin c hc he1 hθ
    exact ⟨c', h3, fun a _ h5 _ _ => h4 a h5⟩
  have hxβ : ¬ G.miss c x β := fun h => h e1 hx1 he1
  have hαβ : α ≠ β := by rintro rfl; exact hxβ ma
  have hαθ : α ≠ θ := by rintro rfl; exact hθ f fy hf
  have hzx : z ≠ x := by rintro rfl; exact ma f fz hf
  obtain ⟨hyh, hzh, -, -, -⟩ := l23 hN hD hc hx hy hxy hs fy fz hyz hf ma
  -- Stage 1
  obtain ⟨c1, t, r1, r2, r3, r4, r5⟩ : ∃ c1 t, G.Ho c1 e ∧ (∀ f, G.inc f x → c1 f = c f) ∧
      (∀ f, G.inc f y → c1 f = c f) ∧
      (∀ a, a ≠ θ → a ≠ α → (G.miss c x a → a ∈ Q) → ∀ f, c1 f = some a ↔ c f = some a) ∧
      ((t = z ∧ G.miss c1 z β) ∨ ∃ g, G.inc g z ∧ G.inc g t ∧ t ≠ z ∧ c1 g = some β ∧
        G.Sm K t ∧ t ≠ x ∧ G.miss c1 t θ ∧ G.miss c1 t α) := by
    obtain ⟨t, ⟨h2, _⟩ | ⟨g, gz, gt, htz, hg, hts, htx⟩⟩ := hB
    · exact ⟨c, z, hc, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => Iff.rfl, Or.inl ⟨rfl, h2⟩⟩
    have hty : t ≠ y := by rintro rfl; exact hyh (Sm_Lo _ hts)
    obtain ⟨ca, s1, s2, s3, s4, s5⟩ := obs2 hN hc hx hy hxy hs hts htx hty Q hQ gt hg
      (fun h => absurd h hxβ) hθ
    have hga : ca g = some β := (s3 β (Ne.symm hθβ) (fun h => absurd h hxβ) g).2 hg
    by_cases hta : G.miss ca t α
    · exact ⟨ca, t, s1, s4, s5, fun a h1 _ h3 => s3 a h1 h3,
        Or.inr ⟨g, gz, gt, htz, hga, hts, htx, s2, hta⟩⟩
    obtain ⟨cb, u1, u2, u3, u4, u5, u6⟩ := kswap hN s1 hx hy hxy ((miss_congr s4 _).2 ma)
      ((miss_congr s5 _).2 hθ) htx hty (Or.inr s2)
    have hgb : cb g = some β := (u2 β hαβ.symm (Ne.symm hθβ) g).2 hga
    have hbx : ∀ f, G.inc f x → cb f = c f := fun f hf => (u3 f hf).trans (s4 f hf)
    have hby : ∀ f, G.inc f y → cb f = c f := fun f hf => (u4 f hf).trans (s5 f hf)
    have htb : G.miss cb t α := by rw [u5, Equiv.swap_apply_left]; exact s2
    obtain ⟨cc, v1, v2, v3, v4, v5⟩ := obs2 hN u1 hx hy hxy hs hts htx hty Q hQ gt hgb
      (fun h => absurd ((miss_congr hbx _).1 h) hxβ) ((miss_congr hby _).2 hθ)
    refine ⟨cc, t, v1, fun f hf => (v4 f hf).trans (hbx f hf),
      fun f hf => (v5 f hf).trans (hby f hf), fun a h1 h2 h3 f => ?_,
      Or.inr ⟨g, gz, gt, htz, ?_, hts, htx, v2, ?_⟩⟩
    · rw [v3 a h1 (fun h => h3 ((miss_congr hbx _).1 h)), u2 a h2 h1, s3 a h1 h3]
    · exact (v3 β (Ne.symm hθβ) (fun h => absurd ((miss_congr hbx _).1 h) hxβ) g).2 hgb
    · exact (miss_class (v3 α hαθ fun _ => hαQ)).2 htb
  have hf1 : c1 f = some α := (r3 f fy).trans hf
  have ma1 : G.miss c1 x α := (miss_congr r2 _).2 ma
  have hθ1 : G.miss c1 y θ := (miss_congr r3 _).2 hθ
  have he11 : c1 e1 = some β := (r2 e1 hx1).trans he1
  have htx : t ≠ x := by
    rcases r5 with ⟨h, _⟩ | ⟨g, _, _, _, _, _, h, _⟩
    · rw [h]; exact hzx
    · exact h
  have hty : t ≠ y := by
    rcases r5 with ⟨h, _⟩ | ⟨g, _, _, _, _, h, _⟩
    · rw [h]; exact hyz.symm
    · rintro rfl; exact hyh (Sm_Lo _ h)
  have htm : G.miss c1 t θ ∨ G.miss c1 t β := by
    rcases r5 with ⟨h, h'⟩ | ⟨g, _, _, _, _, _, _, h, _⟩
    · rw [h]; exact Or.inr h'
    · exact Or.inl h
  -- Stage 3
  have hC := comp_cl (G := G) c1 θ β y
  have hCt : G.comp c1 θ β y t := by
    by_contra hnt
    have h2 : G.Ho (G.sw c1 θ β (G.comp c1 θ β y)) e := r1.sw hC
    have h3 := l23 hN hD h2 hx hy hxy hs fy fz hyz ((sw_other hαθ hαβ f).2 hf1)
      ((miss_class (sw_other hαθ hαβ)).2 ma1)
    refine h3.2.2.2.2 β ⟨y, Or.inl ⟨?_, rfl⟩⟩ ?_
    · rw [sw_miss_in hC (comp_refl _ _ _ _), Equiv.swap_apply_right]; exact hθ1
    · refine B_mono Sm_Lo ?_
      rcases r5 with ⟨h, h'⟩ | ⟨g, gz, gt, htz, hg, hts, htx, _⟩
      · subst h
        exact ⟨t, Or.inl ⟨(sw_miss_out hC hnt _).2 h', rfl⟩⟩
      · exact ⟨t, Or.inr ⟨g, gz, gt, htz, (sw_out hC gt hnt).trans hg, hts, htx⟩⟩
  -- Stage 4
  by_cases hCx : G.comp c1 θ β y x
  swap
  · obtain ⟨c', h3, h4⟩ := fin _ (r1.sw hC) ((sw_out hC hx1 hCx).trans he11) (by
      rw [sw_miss_in hC (comp_refl _ _ _ _), Equiv.swap_apply_right]; exact hθ1)
    exact ⟨c', h3, fun a h5 h6 h7 h8 f' => by rw [h4 a h6, sw_other h5 h6, r4 a h5 h7 h8]⟩
  have hee1 : e ≠ e1 := (ne_hole r1 he11).symm
  set c3 := Function.update c1 e1 none with hc3
  have p3 : G.Pr c3 := upd_none_pr r1.pr e1
  have hS := comp_cl (G := G) c3 θ β y
  have mono : ∀ v d, G.miss c1 v d → G.miss c3 v d := by
    intro v d h f' h1 h2
    simp only [hc3, Function.update_apply] at h2
    split_ifs at h2
    exact h f' h1 h2
  have mx : G.miss c3 x β := by
    intro f' h1 h2
    simp only [hc3, Function.update_apply] at h2
    split_ifs at h2 with j
    exact j (r1.pr f' e1 x _ h2 he11 h1 hx1)
  have my1 : G.miss c3 y1 β := by
    intro f' h1 h2
    simp only [hc3, Function.update_apply] at h2
    split_ifs at h2 with j
    exact j (r1.pr f' e1 y1 _ h2 he11 h1 hy1)
  have hor : G.comp c3 θ β y x ∨ G.comp c3 θ β y y1 := by
    by_contra hcon
    push Not at hcon
    refine hcon.1 (comp_min (S := G.comp c3 θ β y) ?_ (comp_refl _ _ _ _) hCx)
    intro f' h1
    by_cases h : f' = e1
    · have : ∀ v, G.inc f' v → ¬ G.comp c3 θ β y v := by
        intro v hv
        rw [h] at hv
        rcases two hx1 hy1 hy1x.symm hv with rfl | rfl
        · exact hcon.1
        · exact hcon.2
      exact iff_of_false (this _ (Or.inl rfl)) (this _ (Or.inr rfl))
    · refine hS f' ?_
      rw [hc3, Function.update_of_ne h]; exact h1
  have p4 := sw_pr (c := c3) p3 hS
  set c4 := G.sw c3 θ β (G.comp c3 θ β y) with hc4
  have n4 : ∀ f', c4 f' = none ↔ f' = e1 ∨ f' = e := by
    intro f'
    rw [hc4, sw_none, hc3, Function.update_apply]
    split_ifs with h
    · simp [h]
    · simp [h, r1.none]
  have my4 : G.miss c4 y β := by
    rw [hc4, sw_miss_in hS (comp_refl _ _ _ _), Equiv.swap_apply_right]; exact mono _ _ hθ1
  have o4 : ∀ a, a ≠ θ → a ≠ β → ∀ f, c4 f = some a ↔ c1 f = some a := by
    intro a h1 h2 f'
    rw [hc4, sw_other h1 h2, hc3, upd_same]
    · rw [he11]; simpa using h2.symm
    · simp
  have mt3 : G.miss c3 t θ ∨ G.miss c3 t β := htm.imp (mono _ _) (mono _ _)
  rcases hor with hSx | hSy1
  swap
  · have nx : ¬ G.comp c3 θ β y x := fun h =>
      three p3 hxy.symm hy1y.symm hy1x.symm (Or.inl (mono _ _ hθ1)) (Or.inr mx) (Or.inr my1) h hSy1
    refine ⟨Function.update c4 e (some β), ⟨upd_pr p4 fun f' v _ i1 i2 => ?_, fun f' => ?_⟩, ?_⟩
    · rcases two hx hy hxy i2 with rfl | rfl
      · exact (sw_miss_out hS nx _).2 mx f' i1
      · exact my4 f' i1
    · by_cases h : f' = e
      · subst h; simp [hee1]
      · rw [Function.update_of_ne h, n4]; simp [h]
    · intro a h5 h6 h7 h8 f'
      rw [upd_same, o4 a h5 h6, r4 a h5 h7 h8]
      · rw [(n4 e).2 (Or.inr rfl)]; simp
      · simpa using h6.symm
  have nt : ¬ G.comp c3 θ β y t := fun h =>
    three p3 hxy.symm hty.symm htx.symm (Or.inl (mono _ _ hθ1)) (Or.inr mx) mt3 hSx h
  have hf4 : c4 f = some α := (o4 α hαθ hαβ f).2 hf1
  have mx4 : G.miss c4 x α := (miss_class (o4 α hαθ hαβ)).2 ma1
  have hfe : f ≠ e := ne_hole hc hf
  have hfe1 : f ≠ e1 := by
    rintro rfl; rw [he1] at hf; exact hαβ (Option.some.inj hf).symm
  rcases r5 with ⟨h, h'⟩ | ⟨g, gz, gt, htz, hg, hts, htx, _, htα⟩
  · subst h
    have mz4 : G.miss c4 t β := (sw_miss_out hS nt _).2 (mono _ _ h')
    have p5 : G.Pr (Function.update c4 f (some β)) := by
      refine upd_pr p4 fun f' v _ i1 i2 => ?_
      rcases two fy fz hyz i2 with rfl | rfl
      · exact my4 f' i1
      · exact mz4 f' i1
    refine ⟨Function.update (Function.update c4 f (some β)) e (some α),
      ⟨upd_pr p5 fun f' v _ i1 i2 i3 => ?_, fun f' => ?_⟩, ?_⟩
    · simp only [Function.update_apply] at i3
      split_ifs at i3 with j
      · exact hαβ (Option.some.inj i3).symm
      · rcases two hx hy hxy i2 with rfl | rfl
        · exact mx4 f' i1 i3
        · exact j (p4 f' f _ _ i3 hf4 i1 fy)
    · by_cases h : f' = e
      · subst h; simp [hee1]
      · rw [Function.update_of_ne h]
        by_cases h2 : f' = f
        · subst h2; simp [hfe1]
        · rw [Function.update_of_ne h2, n4]; simp [h]
    · intro a h5 h6 h7 h8 f'
      rw [upd_same, upd_same, o4 a h5 h6, r4 a h5 h7 h8]
      · rw [hf4]; simpa using h7.symm
      · simpa using h6.symm
      · rw [Function.update_of_ne hfe.symm, (n4 e).2 (Or.inr rfl)]; simp
      · simpa using h7.symm
  · have hge1 : g ≠ e1 := by
      rintro rfl
      rcases two gz gt htz.symm hx1 with h | h
      · exact hzx h.symm
      · exact htx h.symm
    have hge : g ≠ e := ne_hole r1 hg
    have hgf : g ≠ f := by
      rintro rfl; rw [hf1] at hg; exact hαβ (Option.some.inj hg)
    have hg4 : c4 g = some β := by
      rw [hc4, sw_out hS gt nt, hc3, Function.update_of_ne hge1]; exact hg
    have mt4 : G.miss c4 t α := (miss_class (o4 α hαθ hαβ)).2 htα
    have p5 : G.Pr (Function.update c4 g none) := upd_none_pr p4 g
    have p6 : G.Pr (Function.update (Function.update c4 g none) f (some β)) := by
      refine upd_pr p5 fun f' v _ i1 i2 i3 => ?_
      simp only [Function.update_apply] at i3
      split_ifs at i3 with j
      rcases two fy fz hyz i2 with rfl | rfl
      · exact my4 f' i1 i3
      · exact j (p4 f' g _ _ i3 hg4 i1 gz)
    have p7 : G.Pr (Function.update (Function.update (Function.update c4 g none) f (some β)) e
        (some α)) := by
      refine upd_pr p6 fun f' v _ i1 i2 i3 => ?_
      simp only [Function.update_apply] at i3
      split_ifs at i3 with j j'
      · exact hαβ (Option.some.inj i3).symm
      · rcases two hx hy hxy i2 with rfl | rfl
        · exact mx4 f' i1 i3
        · exact j (p4 f' f _ _ i3 hf4 i1 fy)
    refine ⟨Function.update (Function.update (Function.update (Function.update c4 g none) f
      (some β)) e (some α)) g (some α), ⟨upd_pr p7 fun f' v hf'g i1 i2 i3 => ?_, fun f' => ?_⟩, ?_⟩
    · simp only [Function.update_apply] at i3
      split_ifs at i3 with j j'
      · subst j
        rcases two hx hy hxy i1 with rfl | rfl <;> rcases two gz gt htz.symm i2 with r | r
        · exact hzx r.symm
        · exact htx r.symm
        · exact hyz r
        · exact hty r.symm
      · exact hαβ (Option.some.inj i3).symm
      · rcases two gz gt htz.symm i2 with rfl | rfl
        · exact j' (p4 f' f _ _ i3 hf4 i1 fz)
        · exact mt4 f' i1 i3
    · simp only [Function.update_apply]
      split_ifs with j1 j2 j3
      · simp [j1, hge1]
      · simp [j2, hee1]
      · simp [j3, hfe1]
      · rw [n4]; simp [j2]
    · intro a h5 h6 h7 h8 f'
      rw [← r4 a h5 h7 h8, ← o4 a h5 h6]
      simp only [Function.update_apply]
      split_ifs with j1 j2 j3
      · rw [j1, hg4]; simp [h6.symm, h7.symm]
      · rw [j2, (n4 e).2 (Or.inr rfl)]; simp [h7.symm]
      · rw [j3, hf4]; simp [h6.symm, h7.symm]
      · rfl

end MG

namespace MG

/-- One step of an admissible sequence: the edge `e` from `x` to `y` has the colour `b`, which
belongs to the set `B` of the vertex `z`; the step has a label if it is of type (A2). -/
structure St (V E K : Type) where
  e : E
  y : V
  b : K
  lab : Option K
  z : V

variable {V E K : Type} {G : MG V E} {c : E → Option K} {a b : K}
variable [Fintype V] [Fintype E] [Fintype K]

variable (G) in
/-- the condition on one step, taken at the vertex `u` -/
def SOK (x : V) (c : E → Option K) (u : V) (s : St V E K) : Prop :=
  G.inc s.e x ∧ G.inc s.e s.y ∧ s.y ≠ x ∧ c s.e = some s.b ∧ G.B (G.Sm K) x c s.z s.b ∧
    ((s.lab = none ∧ s.z = u) ∨
      ∃ α f, s.lab = some α ∧ G.inc f u ∧ G.inc f s.z ∧ s.z ≠ u ∧ c f = some α ∧ G.miss c x α)

variable (G) in
/-- a chain of steps from `u` to `v` -/
def Ch (x : V) (c : E → Option K) : V → List (St V E K) → V → Prop
  | u, [], v => u = v
  | u, s :: L, v => G.SOK x c u s ∧ Ch x c s.y L v

variable (G) in
/-- admissible sequences -/
structure Adm (x : V) (c : E → Option K) (u : V) (L : List (St V E K)) (v : V) : Prop where
  ch : G.Ch x c u L v
  nv : (u :: L.map St.y).Nodup
  nl : (L.filterMap St.lab).Nodup

variable {e f g : E} {x y z w u v : V} {α β : K} {L A L' : List (St V E K)} {s s' : St V E K}

theorem SOK.congr {c' : E → Option K} (h : G.SOK x c u s)
    (h1 : ∀ f, c' f = some s.b ↔ c f = some s.b)
    (h2 : ∀ α, s.lab = some α → ∀ f, c' f = some α ↔ c f = some α) : G.SOK x c' u s := by
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := h
  refine ⟨k1, k2, k3, (h1 _).2 k4, (B_congr h1).2 k5, ?_⟩
  rcases k6 with k6 | ⟨α, f, l1, l2, l3, l4, l5, l6⟩
  · exact Or.inl k6
  · exact Or.inr ⟨α, f, l1, l2, l3, l4, (h2 α l1 f).2 l5, (miss_class (h2 α l1)).2 l6⟩

theorem Ch.congr {c' : E → Option K} (h : ∀ s ∈ L, ∀ u, G.SOK x c u s → G.SOK x c' u s) :
    ∀ {u}, G.Ch x c u L v → G.Ch x c' u L v := by
  induction L with
  | nil => exact fun h => h
  | cons s L ih =>
    intro u hu
    exact ⟨h s (by simp) u hu.1, ih (fun s' hs' => h s' (by simp [hs'])) hu.2⟩

theorem Ch.split : ∀ {u}, G.Ch x c u (A ++ s :: L) v →
    ∃ u', G.Ch x c u A u' ∧ G.SOK x c u' s ∧ G.Ch x c s.y L v := by
  induction A with
  | nil => exact fun {u} h => ⟨u, rfl, h.1, h.2⟩
  | cons t A ih =>
    intro u h
    obtain ⟨u', h1, h2, h3⟩ := ih h.2
    exact ⟨u', ⟨h.1, h1⟩, h2, h3⟩

theorem Ch.snoc : ∀ {u}, G.Ch x c u A w → G.SOK x c w s → G.Ch x c u (A ++ [s]) s.y := by
  induction A with
  | nil =>
    intro u h h2
    obtain rfl : u = w := h
    exact ⟨h2, rfl⟩
  | cons t A ih => exact fun {u} h h2 => ⟨h.1, ih h.2 h2⟩

theorem Ch.sok (h : G.Ch x c u L v) (hs : s ∈ L) : ∃ u', G.SOK x c u' s := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hs
  obtain ⟨u', _, h2, _⟩ := h.split
  exact ⟨u', h2⟩

theorem SOK.yeq (hc : G.Pr c) (h : G.SOK x c u s) (h' : G.SOK x c v s') (hb : s.b = s'.b) :
    s.e = s'.e ∧ s.y = s'.y := by
  obtain ⟨k1, k2, k3, k4, -⟩ := h
  obtain ⟨l1, l2, l3, l4, -⟩ := h'
  have : s.e = s'.e := hc _ _ x _ k4 (hb ▸ l4) k1 l1
  refine ⟨this, ?_⟩
  rw [← this] at l2
  exact (oth_eq k1 k2 k3).symm.trans (oth_eq k1 l2 l3)

theorem SOK.nmiss (h : G.SOK x c u s) : ¬ G.miss c x s.b := fun h' => h' _ h.1 h.2.2.2.1

theorem SOK.lmiss (h : G.SOK x c u s) (hl : s.lab = some a) : G.miss c x a := by
  rcases h.2.2.2.2.2 with ⟨h1, _⟩ | ⟨α, f, l1, _, _, _, _, l6⟩
  · rw [h1] at hl; simp at hl
  · rw [l1] at hl; exact Option.some.inj hl ▸ l6

theorem Adm.len (h : G.Adm x c u L v) (hx : G.inc e x) (hu : G.inc e u) (hxu : x ≠ u) :
    L.length + 1 ≤ G.deg x := by
  have h1 : (u :: L.map St.y).toFinset ⊆
      (Finset.univ.filter fun f => G.inc f x).image fun f => G.oth f x := by
    intro w hw
    simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rcases hw with rfl | ⟨s, hs, rfl⟩
    · exact ⟨e, hx, oth_eq hx hu hxu.symm⟩
    · obtain ⟨u', k1, k2, k3, -⟩ := h.ch.sok hs
      exact ⟨s.e, k1, oth_eq k1 k2 k3⟩
  have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
  rw [List.toFinset_card_of_nodup h.nv] at h2
  simpa [deg] using h2

theorem Adm.lab_card (L : List (St V E K)) :
    (L.filterMap St.lab).toFinset.card ≤ L.length :=
  (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)

/-- If the colour of a later step is missing at the first vertex, move the uncoloured edge there. -/
theorem jump (hN : G.NC K) (hc : G.Ho c e) (hx : G.inc e x) (hu : G.inc e u) (hxu : x ≠ u)
    (h : G.Adm x c u L v) (hs : s ∈ L) (hθ : G.miss c u s.b) :
    ∃ c' e' u' L', L'.length < L.length ∧ G.Ho c' e' ∧ G.inc e' x ∧ G.inc e' u' ∧ x ≠ u' ∧
      G.Adm x c' u' L' v ∧ (∀ a ∈ L'.filterMap St.lab, a ∈ L.filterMap St.lab) ∧
      ∀ a, G.miss c x a → ∀ f, c' f = some a ↔ c f = some a := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hs
  obtain ⟨u', h1, h2, h3⟩ := h.ch.split
  obtain ⟨k1, k2, k3, k4, -⟩ := id h2
  have same : ∀ a, a ≠ s.b → ∀ f, Function.update (Function.update c s.e none) e (some s.b) f
      = some a ↔ c f = some a := by
    intro a ha f
    rw [upd_same, upd_same]
    · rw [k4]; simpa using ha.symm
    · simp
    · rw [Function.update_apply, (hc.none e).2 rfl]; simp
    · simpa using ha.symm
  have hne : ∀ a, G.miss c x a → a ≠ s.b := by rintro a ha rfl; exact h2.nmiss ha
  have nv := h.nv
  rw [List.map_append, List.map_cons, ← List.cons_append] at nv
  have nv2 := (List.nodup_append.1 nv).2.1
  have nl := h.nl
  rw [List.filterMap_append] at nl
  have nl2 := (List.nodup_append.1 nl).2.1
  refine ⟨_, s.e, s.y, B, by simp; omega, shift hN hc hu hx hxu.symm k1 k4 hθ, k1, k2, k3.symm,
    ⟨h3.congr fun s' hs' w hw => hw.congr (same _ ?_) fun α hα => same _ (hne _ (hw.lmiss hα)),
      nv2, ?_⟩, ?_, fun a ha => same a (hne a ha)⟩
  · intro hb
    have := (hw.yeq hc.pr h2 hb).2
    exact (List.nodup_cons.1 nv2).1 (List.mem_map.2 ⟨s', hs', this⟩)
  · rw [List.filterMap_cons] at nl2
    split at nl2
    · exact nl2
    · exact (List.nodup_cons.1 nl2).2
  · intro a ha
    rw [List.filterMap_append, List.mem_append]
    right
    rw [List.filterMap_cons]
    split
    · exact ha
    · exact List.mem_cons_of_mem _ ha

/-- Cases 1 and 2 in the proof of Lemma 4.1: the first step can be removed. -/
theorem red (hN : G.NC K) (hD : G.Dg K) (hc : G.Ho c e) (hx : G.inc e x) (hu : G.inc e u)
    (hxu : x ≠ u) (hs : G.Sm K x)
    (h : G.Adm x c u (s :: L) v) {θ : K} (hθ : G.miss c u θ) (hθb : ∀ s' ∈ s :: L, θ ≠ s'.b)
    (Q : Finset K) (hQ : Q.card ≤ G.deg x + 1)
    (hQl : ∀ a ∈ (s :: L).filterMap St.lab, a ∈ Q) :
    ∃ c', G.Ho c' s.e ∧ G.inc s.e x ∧ G.inc s.e s.y ∧ x ≠ s.y ∧
      G.Adm x c' s.y L v ∧ (∀ a ∈ L.filterMap St.lab, a ∈ (s :: L).filterMap St.lab) ∧
      ∀ a, G.miss c x a → a ∈ Q → s.lab ≠ some a → ∀ f, c' f = some a ↔ c f = some a := by
  have h1 : G.SOK x c u s := h.ch.1
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := id h1
  have hyh : ¬ G.Sm K u := by
    have := adj_deg hN hc hx hu hxu
    have := hD u
    unfold Sm at *; omega
  have hsu : s.y ≠ u := fun h' => (List.nodup_cons.1 h.nv).1 (by simp [h'])
  obtain ⟨c', r1, r2⟩ : ∃ c', G.Ho c' s.e ∧ ∀ a, a ≠ θ → a ≠ s.b → s.lab ≠ some a →
      (G.miss c x a → a ∈ Q) → ∀ f, c' f = some a ↔ c f = some a := by
    rcases k6 with ⟨l1, l2⟩ | ⟨α, f, l1, l2, l3, l4, l5, l6⟩
    · rw [l2] at k5
      obtain ⟨c', r1, r2⟩ := redA hN hc hx hu hxu hs hyh k1 k4 k5 hθ Q hQ
      exact ⟨c', r1, fun a h1 h2 _ h3 => r2 a h1 h2 h3⟩
    · obtain ⟨c', r1, r2⟩ := redB hN hD hc hx hu hxu hs k1 k2 k3 hsu k4 l2 l3 l4.symm l5 l6 k5 hθ
        Q hQ (hQl α (by simp [l1]))
      exact ⟨c', r1, fun a h1 h2 h4 h3 => r2 a h1 h2 (by rintro rfl; exact h4 l1) h3⟩
  have nb : ∀ a, G.miss c x a → a ≠ s.b := by rintro a ha rfl; exact h1.nmiss ha
  have nt : ∀ a, G.miss c x a → a ≠ θ := by
    rintro a ha rfl; exact noboth hN hc hx hu hxu ha hθ
  have sub : ∀ a ∈ L.filterMap St.lab, a ∈ (s :: L).filterMap St.lab := by
    intro a ha
    rw [List.filterMap_cons]
    split
    · exact ha
    · exact List.mem_cons_of_mem _ ha
  have nv2 := (List.nodup_cons.1 h.nv).2
  refine ⟨c', r1, k1, k2, k3.symm, ⟨h.ch.2.congr fun s' hs' w hw => hw.congr (r2 _ ?_ ?_ ?_ ?_)
    fun α hα => r2 _ (nt _ (hw.lmiss hα)) (nb _ (hw.lmiss hα)) ?_ fun _ => hQl _ (sub _ ?_), nv2, ?_⟩,
    sub, fun a h2 h3 h4 => r2 a (nt a h2) (nb a h2) h4 fun _ => h3⟩
  · exact (hθb s' (by simp [hs'])).symm
  · intro hb
    exact (List.nodup_cons.1 nv2).1 (List.mem_map.2 ⟨s', hs', (hw.yeq hc.pr h1 hb).2⟩)
  · intro hl; exact hw.nmiss (h1.lmiss hl)
  · intro h'; exact absurd h' hw.nmiss
  · intro hl
    have := h.nl
    rw [List.filterMap_cons_some hl] at this
    exact (List.nodup_cons.1 this).1 (List.mem_filterMap.2 ⟨s', hs', hα⟩)
  · exact List.mem_filterMap.2 ⟨s', hs', hα⟩
  · have := h.nl
    rw [List.filterMap_cons] at this
    split at this
    · exact this
    · exact (List.nodup_cons.1 this).2

/-- Lemma 4.1 (a) of the paper. -/
theorem m41a (hN : G.NC K) (hD : G.Dg K) (hs : G.Sm K x) {ρ : K} : ∀ n, ∀ (c : E → Option K) e u
    (L : List (St V E K)), L.length = n → G.Ho c e → G.inc e x → G.inc e u → x ≠ u →
    G.Adm x c u L v → G.miss c x ρ → ρ ∉ L.filterMap St.lab →
    ∃ ψ e', G.Ho ψ e' ∧ G.inc e' x ∧ G.inc e' v ∧ x ≠ v ∧ ∀ f, ψ f = some ρ ↔ c f = some ρ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c e u L hn hc hx hu hxu h hρ hρL
    cases L with
    | nil =>
      obtain rfl : u = v := h.ch
      exact ⟨c, e, hc, hx, hu, hxu, fun _ => Iff.rfl⟩
    | cons s L =>
      obtain ⟨θ, hθ⟩ := ex_miss hD hc hu
      by_cases hj : ∃ s' ∈ s :: L, θ = s'.b
      · obtain ⟨s', hs', rfl⟩ := hj
        obtain ⟨c', e', u', L', r1, r2, r3, r4, r5, r6, r7, r8⟩ := jump hN hc hx hu hxu h hs' hθ
        obtain ⟨ψ, e2, t1, t2, t3, t4, t5⟩ := ih _ (hn ▸ r1) c' e' u' L' rfl r2 r3 r4 r5 r6
          ((miss_class (r8 ρ hρ)).2 hρ) (fun h' => hρL (r7 _ h'))
        exact ⟨ψ, e2, t1, t2, t3, t4, fun f => (t5 f).trans (r8 ρ hρ f)⟩
      · push Not at hj
        have hlen := h.len hx hu hxu
        obtain ⟨c', r2, r3, r4, r5, r6, r7, r8⟩ := red hN hD hc hx hu hxu hs h hθ hj
          (insert ρ ((s :: L).filterMap St.lab).toFinset)
          ((Finset.card_insert_le _ _).trans (by
            have := Adm.lab_card (s :: L); omega)) (fun a ha => by simp only [Finset.mem_insert, List.mem_toFinset]; exact Or.inr ha)
        have hsρ : s.lab ≠ some ρ := fun h' => hρL (by rw [List.filterMap_cons_some h']; simp)
        have same := r8 ρ hρ (by simp) hsρ
        obtain ⟨ψ, e2, t1, t2, t3, t4, t5⟩ := ih L.length (by rw [← hn]; simp) c' s.e s.y L rfl r2
          r3 r4 r5 r6 ((miss_class same).2 hρ) (fun h' => hρL (r7 _ h'))
        exact ⟨ψ, e2, t1, t2, t3, t4, fun f => (t5 f).trans (same f)⟩

/-- The change of colouring used when the colour to be excluded is the first label. -/
theorem relabel (hN : G.NC K) (hc : G.Ho c e) (hx : G.inc e x) (hu : G.inc e u)
    (hxu : x ≠ u) (hs : G.Sm K x) (huh : ¬ G.Sm K u) {γ θ : K} (hγ : G.miss c x γ)
    (hθ : G.miss c u θ) (Q : Finset K) (hQ : Q.card ≤ G.deg x) (hγQ : γ ∈ Q)
    {v0 : V} (h0x : v0 ≠ x) (h0u : v0 ≠ u) (hB : G.B (G.Sm K) x c v0 γ) :
    ∃ c' l, G.Ho c' e ∧ (∀ f, G.inc f x → c' f = c f) ∧ (∀ f, G.inc f u → c' f = c f) ∧
      (∀ a, a ≠ γ → a ≠ θ → (G.miss c x a → a ∈ Q) → ∀ f, c' f = some a ↔ c f = some a) ∧
      G.miss c x l ∧ l ∉ Q ∧ G.B (G.Sm K) x c' v0 l := by
  have hγθ : γ ≠ θ := by rintro rfl; exact noboth hN hc hx hu hxu hγ hθ
  obtain ⟨v', ⟨h2, _⟩ | ⟨g, gz, gt, htz, hg, hts, htx⟩⟩ := hB
  · obtain ⟨c1, r1, r2, r3, r4, r5, r6⟩ := kswap hN hc hx hu hxu hγ hθ h0x h0u (Or.inl h2)
    obtain ⟨l, hl⟩ : ∃ l, l ∈ G.Ms c x \ Q := by
      apply Finset.card_pos.1
      have h1 := Ms_in hc hx
      have h2 := Finset.le_card_sdiff Q (G.Ms c x)
      unfold Sm at hs; omega
    rw [Finset.mem_sdiff, mem_Ms] at hl
    have hlθ : l ≠ θ := by rintro rfl; exact noboth hN hc hx hu hxu hl.1 hθ
    obtain ⟨c2, s1, s2, s3, s4, s5, s6⟩ := kswap hN r1 hx hu hxu ((miss_congr r3 _).2 hl.1)
      ((miss_congr r4 _).2 hθ) h0x h0u (Or.inr (by rw [r5, Equiv.swap_apply_right]; exact h2))
    refine ⟨c2, l, s1, fun f hf => (s3 f hf).trans (r3 f hf), fun f hf => (s4 f hf).trans (r4 f hf),
      fun a h3 h4 h5 f => ?_, hl.1, hl.2, v0, Or.inl ⟨?_, rfl⟩⟩
    · rw [s2 a (by rintro rfl; exact hl.2 (h5 hl.1)) h4, r2 a h3 h4]
    · rw [s5, Equiv.swap_apply_left, r5, Equiv.swap_apply_right]; exact h2
  · have htu : v' ≠ u := by rintro rfl; exact huh hts
    obtain ⟨c1, r1, r2, r3, r4, r5⟩ := obs2 hN hc hx hu hxu hs hts htx htu Q (by omega) gt hg
      (fun _ => hγQ) hθ
    have hg1 := (r3 γ hγθ (fun _ => hγQ) g).2 hg
    obtain ⟨c2, s1, s2, s3, s4, s5, s6⟩ := kswap hN r1 hx hu hxu ((miss_congr r4 _).2 hγ)
      ((miss_congr r5 _).2 hθ) htx htu (Or.inr r2)
    have hg2 : c2 g = some θ := by
      rw [s6 g gt, hg1, Option.map_some, Equiv.swap_apply_left]
    have e2x : ∀ f, G.inc f x → c2 f = c f := fun f hf => (s3 f hf).trans (r4 f hf)
    have e2u : ∀ f, G.inc f u → c2 f = c f := fun f hf => (s4 f hf).trans (r5 f hf)
    obtain ⟨l, l1, l2, l3⟩ := obs s1 hx hs hts Q (by omega) gt hg2 (fun h =>
      absurd ((miss_congr e2x _).1 h) fun h' => noboth hN hc hx hu hxu h' hθ)
    obtain ⟨c3, t1, t2, t3, t4, t5, t6⟩ := kswap hN s1 hx hu hxu l1 ((miss_congr e2u _).2 hθ)
      htx htu (Or.inl l3)
    have l1' := (miss_congr e2x _).1 l1
    refine ⟨c3, l, t1, fun f hf => (t3 f hf).trans (e2x f hf), fun f hf => (t4 f hf).trans (e2u f hf),
      fun a h3 h4 h5 f => ?_, l1', l2, v', Or.inr ⟨g, gz, gt, htz, ?_, hts, htx⟩⟩
    · rw [t2 a (by rintro rfl; exact l2 (h5 l1')) h4, s2 a h3 h4, r3 a h4 h5]
    · rw [t6 g gt, hg2, Option.map_some, Equiv.swap_apply_right]

/-- Lemma 4.1 (b) of the paper, second part. -/
theorem m41b (hN : G.NC K) (hD : G.Dg K) (hs : G.Sm K x) {ρ : K} (hvw : v ≠ w)
    (fv : G.inc f v) (fw : G.inc f w) : ∀ n, ∀ (c : E → Option K) e u
    (L : List (St V E K)), L.length = n → G.Ho c e → G.inc e x → G.inc e u → x ≠ u →
    G.Adm x c u L v → G.miss c x ρ → ρ ∉ L.filterMap St.lab → c f = some ρ →
    ∀ γ, G.miss c x γ → ∀ v0, (v0 = v ∨ v0 = w) → ¬ G.B (G.Sm K) x c v0 γ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c e u L hn hc hx hu hxu h hρ hρL hfρ
    obtain ⟨ψ, e', p1, p2, p3, p4, p5⟩ := m41a hN hD hs _ c e u L rfl hc hx hu hxu h hρ hρL
    obtain ⟨hvh, hwh, -⟩ := l23 hN hD p1 p2 p3 p4 hs fv fw hvw ((p5 f).2 hfρ)
      ((miss_class p5).2 hρ)
    have hhi : ∀ v0, (v0 = v ∨ v0 = w) → ¬ G.Lo K v0 := by rintro v0 (rfl | rfl) <;> assumption
    cases L with
    | nil =>
      obtain rfl : u = v := h.ch
      obtain ⟨-, -, h3, h4, -⟩ := l23 hN hD hc hx hu hxu hs fv fw hvw hfρ hρ
      rintro γ hγ v0 (rfl | rfl) hB
      · exact h3 γ hγ (B_mono Sm_Lo hB)
      · exact h4 γ hγ (B_mono Sm_Lo hB)
    | cons s L =>
      have key : ∀ c : E → Option K, G.Ho c e → G.Adm x c u (s :: L) v → G.miss c x ρ →
          c f = some ρ → ∀ γ, G.miss c x γ → s.lab ≠ some γ → ∀ v0, (v0 = v ∨ v0 = w) →
          ¬ G.B (G.Sm K) x c v0 γ := by
        intro c hc h hρ hfρ γ hγ hsγ v0 hv0 hB
        obtain ⟨θ, hθ⟩ := ex_miss hD hc hu
        by_cases hj : ∃ s' ∈ s :: L, θ = s'.b
        · obtain ⟨s', hs', rfl⟩ := hj
          obtain ⟨c', e', u', L', r1, r2, r3, r4, r5, r6, r7, r8⟩ := jump hN hc hx hu hxu h hs' hθ
          exact ih _ (hn ▸ r1) c' e' u' L' rfl r2 r3 r4 r5 r6
            ((miss_class (r8 ρ hρ)).2 hρ) (fun h' => hρL (r7 _ h')) ((r8 ρ hρ f).2 hfρ) γ
            ((miss_class (r8 γ hγ)).2 hγ) v0 hv0 ((B_congr (r8 γ hγ)).2 hB)
        · push Not at hj
          have hlen := h.len hx hu hxu
          obtain ⟨c', r2, r3, r4, r5, r6, r7, r8⟩ := red hN hD hc hx hu hxu hs h hθ hj
            (insert γ (insert ρ ((s :: L).filterMap St.lab).toFinset))
            ((Finset.card_insert_le _ _).trans (by
              have := Adm.lab_card (s :: L)
              have := Finset.card_insert_le ρ ((s :: L).filterMap St.lab).toFinset
              omega)) (fun a ha => by
                simp only [Finset.mem_insert, List.mem_toFinset]; exact Or.inr (Or.inr ha))
          have hsρ : s.lab ≠ some ρ := fun h' => hρL (by rw [List.filterMap_cons_some h']; simp)
          have same := r8 ρ hρ (by simp) hsρ
          have same' := r8 γ hγ (by simp) hsγ
          exact ih L.length (by rw [← hn]; simp) c' s.e s.y L rfl r2
            r3 r4 r5 r6 ((miss_class same).2 hρ) (fun h' => hρL (r7 _ h')) ((same f).2 hfρ) γ
            ((miss_class same').2 hγ) v0 hv0 ((B_congr same').2 hB)
      intro γ hγ v0 hv0 hB
      by_cases hsγ : s.lab = some γ
      swap
      · exact key c hc h hρ hfρ γ hγ hsγ v0 hv0 hB
      obtain ⟨θ, hθ⟩ := ex_miss hD hc hu
      by_cases hj : ∃ s' ∈ s :: L, θ = s'.b
      · obtain ⟨s', hs', rfl⟩ := hj
        obtain ⟨c', e', u', L', r1, r2, r3, r4, r5, r6, r7, r8⟩ := jump hN hc hx hu hxu h hs' hθ
        exact ih _ (hn ▸ r1) c' e' u' L' rfl r2 r3 r4 r5 r6
          ((miss_class (r8 ρ hρ)).2 hρ) (fun h' => hρL (r7 _ h')) ((r8 ρ hρ f).2 hfρ) γ
          ((miss_class (r8 γ hγ)).2 hγ) v0 hv0 ((B_congr (r8 γ hγ)).2 hB)
      push Not at hj
      have h1 : G.SOK x c u s := h.ch.1
      obtain ⟨f1, l2, l3, l4, l5⟩ : ∃ f1, G.inc f1 u ∧ G.inc f1 s.z ∧ s.z ≠ u ∧ c f1 = some γ := by
        rcases h1.2.2.2.2.2 with ⟨h1, _⟩ | ⟨α, f1, l1, l2, l3, l4, l5, l6⟩
        · rw [h1] at hsγ; simp at hsγ
        · rw [l1] at hsγ; obtain rfl := Option.some.inj hsγ; exact ⟨f1, l2, l3, l4, l5⟩
      obtain ⟨huh, -, hBu, -, -⟩ := l23 hN hD hc hx hu hxu hs l2 l3 l4.symm l5 hγ
      have hlen := h.len hx hu hxu
      have hQm : ∀ a, a ∈ insert ρ ((s :: L).filterMap St.lab).toFinset ↔
          a = ρ ∨ a ∈ (s :: L).filterMap St.lab := by simp only [Finset.mem_insert, List.mem_toFinset, implies_true]
      have hγL : γ ∈ (s :: L).filterMap St.lab := by rw [List.filterMap_cons_some hsγ]; simp
      have hργ : ρ ≠ γ := by rintro rfl; exact hρL hγL
      obtain ⟨c', l, r1, r2, r3, r4, r5, r6, r7⟩ := relabel hN hc hx hu hxu hs
        (fun h' => huh (Sm_Lo _ h')) hγ hθ (insert ρ ((s :: L).filterMap St.lab).toFinset)
        ((Finset.card_insert_le _ _).trans (by have := Adm.lab_card (s :: L); omega))
        ((hQm γ).2 (Or.inr hγL)) (v0 := v0)
        (by rintro rfl; exact hhi _ hv0 (Sm_Lo _ hs))
        (by rintro rfl; exact hBu γ hγ (B_mono Sm_Lo hB)) hB
      rw [hQm] at r6
      push Not at r6
      have nt : ∀ a, G.miss c x a → a ≠ θ := by
        rintro a ha rfl; exact noboth hN hc hx hu hxu ha hθ
      have hρ' := r4 ρ hργ (nt ρ hρ) (fun _ => (hQm ρ).2 (Or.inl rfl))
      refine key c' r1 ⟨⟨?_, h.ch.2.congr fun s' hs' w hw => ?_⟩, h.nv, h.nl⟩
        ((miss_class hρ').2 hρ) ((hρ' f).2 hfρ) l ((miss_congr r2 _).2 r5) ?_ v0 hv0 r7
      · obtain ⟨k1, k2, k3, k4, k5, k6⟩ := id h1
        have sb := r4 s.b (by rintro h'; exact h1.nmiss (h' ▸ hγ)) (hj s (by simp)).symm
          (fun h' => absurd h' h1.nmiss)
        exact ⟨k1, k2, k3, (sb _).2 k4, (B_congr sb).2 k5, Or.inr ⟨γ, f1, hsγ, l2, l3, l4,
          (r3 f1 l2).trans l5, (miss_congr r2 _).2 hγ⟩⟩
      · refine hw.congr (r4 _ ?_ ?_ ?_) fun α hα => r4 _ ?_ ?_ ?_
        · intro h'; exact hw.nmiss (h' ▸ hγ)
        · exact (hj s' (by simp [hs'])).symm
        · intro h'; exact absurd h' hw.nmiss
        · rintro rfl
          have := h.nl
          rw [List.filterMap_cons_some hsγ] at this
          exact (List.nodup_cons.1 this).1 (List.mem_filterMap.2 ⟨s', hs', hα⟩)
        · exact nt _ (hw.lmiss hα)
        · exact fun _ => (hQm _).2 (Or.inr (List.mem_filterMap.2 ⟨s', by simp [hs'], hα⟩))
      · intro h'
        rw [hsγ] at h'
        exact r6.2 (Option.some.inj h' ▸ hγL)

end MG

namespace MG

variable {V E K : Type} {G : MG V E} {c : E → Option K} {a b : K}
variable [Fintype V] [Fintype E] [Fintype K]
variable {e f g : E} {x y z w u v u0 : V} {α β γ ρ : K} {L A L' : List (St V E K)} {s s' : St V E K}

theorem Ch.fin (h : G.Ch x c u L v) (h' : G.Ch x c u L w) : v = w := by
  induction L generalizing u with
  | nil => exact Eq.trans (Eq.symm h) h'
  | cons s L ih => exact ih h.2 h'.2

theorem Ch.last (h : G.Ch x c u L v) : u = v ∨ ∃ s ∈ L, s.y = v := by
  induction L generalizing u with
  | nil => exact Or.inl h
  | cons s L ih =>
    rcases ih h.2 with h1 | ⟨t, h1, h2⟩
    · exact Or.inr ⟨s, by simp, h1⟩
    · exact Or.inr ⟨t, by simp [h1], h2⟩

/-- a colour that is missing at `x` and not a label is present at the end of the sequence -/
theorem pres (hN : G.NC K) (hD : G.Dg K) (hs : G.Sm K x) (hc : G.Ho c e) (hx : G.inc e x)
    (hu : G.inc e u) (hxu : x ≠ u) (h : G.Adm x c u L v) (hρ : G.miss c x ρ)
    (hρL : ρ ∉ L.filterMap St.lab) : ∃ f, G.inc f v ∧ c f = some ρ := by
  obtain ⟨ψ, e', p1, p2, p3, p4, p5⟩ := m41a hN hD hs _ c e u L rfl hc hx hu hxu h hρ hρL
  exact not_miss.1 fun h' => noboth hN p1 p2 p3 p4 ((miss_class p5).2 hρ) ((miss_class p5).2 h')

/-- the vertex `v` is reached from the end `y` of a sequence by an edge of colour `a` -/
theorem cert_hi (hN : G.NC K) (hD : G.Dg K) (hs : G.Sm K x) (hc : G.Ho c e) (hx : G.inc e x)
    (hu : G.inc e u) (hxu : x ≠ u) (h : G.Adm x c u L y) (ha : G.miss c x a)
    (haL : a ∉ L.filterMap St.lab)
    (hv : v = y ∨ ∃ f, c f = some a ∧ G.inc f y ∧ G.inc f v ∧ v ≠ y) :
    ¬ G.Lo K v ∧ ∀ γ, G.miss c x γ → ¬ G.B (G.Sm K) x c v γ := by
  have gen : ∀ f w, c f = some a → G.inc f y → G.inc f w → w ≠ y → ¬ G.Lo K y ∧ ¬ G.Lo K w ∧
      ∀ γ, G.miss c x γ → ∀ v0, (v0 = y ∨ v0 = w) → ¬ G.B (G.Sm K) x c v0 γ := by
    intro f w h1 h2 h3 h4
    obtain ⟨ψ, e', p1, p2, p3, p4, p5⟩ := m41a hN hD hs _ c e u L rfl hc hx hu hxu h ha haL
    obtain ⟨hvh, hwh, -⟩ := l23 hN hD p1 p2 p3 p4 hs h2 h3 h4.symm ((p5 f).2 h1)
      ((miss_class p5).2 ha)
    exact ⟨hvh, hwh, m41b hN hD hs h4.symm h2 h3 _ c e u L rfl hc hx hu hxu h ha haL h1⟩
  rcases hv with rfl | ⟨f, h1, h2, h3, h4⟩
  · obtain ⟨f, h1, h2⟩ := pres hN hD hs hc hx hu hxu h ha haL
    obtain ⟨r1, -, r2⟩ := gen f _ h2 h1 (inc_oth h1) (oth_ne h1)
    exact ⟨r1, fun γ hγ => r2 γ hγ v (Or.inl rfl)⟩
  · obtain ⟨-, r1, r2⟩ := gen f v h1 h2 h3 h4
    exact ⟨r1, fun γ hγ => r2 γ hγ v (Or.inr rfl)⟩

variable (G) in
/-- The auxiliary tree: each vertex of `T` carries the sequence that leads to it. -/
structure Tr (x : V) (c : E → Option K) (u0 : V) (T : Finset V) (P : Finset K)
    (pa : V → List (St V E K)) : Prop where
  root : u0 ∈ T
  adm : ∀ y ∈ T, G.Adm x c u0 (pa y) y
  lab : ∀ y ∈ T, ∀ a ∈ (pa y).filterMap St.lab, a ∈ P
  mem : ∀ y ∈ T, ∀ s ∈ pa y, s.y ∈ T ∧ ∃ y' ∈ T, pa s.y = pa y' ++ [s]
  nx : x ∉ T
  nb : ∀ y ∈ T, ∃ g, G.inc g x ∧ G.inc g y
  pm : ∀ a ∈ P, G.miss c x a

variable (G) in
/-- the set `W` of the paper -/
def W (x : V) (c : E → Option K) (T : Finset V) (P : Finset K) (pa : V → List (St V E K)) (ρ : K)
    (v : V) : Prop :=
  ∃ y ∈ T, ∃ a, (a ∈ P ∨ a = ρ) ∧ a ∉ (pa y).filterMap St.lab ∧ G.miss c x a ∧
    (v = y ∨ ∃ f, c f = some a ∧ G.inc f y ∧ G.inc f v ∧ v ≠ y)

variable {T : Finset V} {P : Finset K} {pa : V → List (St V E K)}

theorem Tr.step (h : G.Tr x c u0 T P pa) (hρ : G.miss c x ρ) (hρP : ρ ∉ P) (hy : y ∈ T)
    (hs : s ∈ pa y) :
    ∃ y' ∈ T, pa s.y = pa y' ++ [s] ∧ (∀ t ∈ pa y', t.y ≠ s.y) ∧ G.SOK x c y' s ∧
    ∃ a, (a ∈ P ∨ a = ρ) ∧ a ∉ (pa y').filterMap St.lab ∧ G.miss c x a ∧
      (s.z = y' ∨ ∃ f, c f = some a ∧ G.inc f y' ∧ G.inc f s.z ∧ s.z ≠ y') := by
  obtain ⟨h1, y', h2, h3⟩ := h.mem y hy s hs
  have h4 := h.adm _ h1
  rw [h3] at h4
  obtain ⟨u', k1, k2, -⟩ := h4.ch.split
  obtain rfl : u' = y' := k1.fin (h.adm _ h2).ch
  refine ⟨u', h2, h3, fun t ht hts => ?_, k2, ?_⟩
  · have := h4.nv
    rw [List.map_append, ← List.cons_append] at this
    exact (List.nodup_append.1 this).2.2 t.y (by simp only [List.mem_cons, List.mem_map]; exact Or.inr ⟨t, ht, rfl⟩) s.y (by simp) hts
  · rcases k2.2.2.2.2.2 with ⟨l1, l2⟩ | ⟨α, f, l1, l2, l3, l4, l5, l6⟩
    · exact ⟨ρ, Or.inr rfl, fun h' => hρP (h.lab _ h2 _ h'), hρ, Or.inl l2⟩
    · refine ⟨α, Or.inl ?_, fun h' => ?_, l6, Or.inr ⟨f, l5, l2, l3, l4⟩⟩
      · refine h.lab _ h1 _ ?_
        rw [h3, List.filterMap_append]; simp [l1]
      · have := h4.nl
        rw [List.filterMap_append] at this
        exact (List.nodup_append.1 this).2.2 α h' α (by simp [l1]) rfl

/-- steps of the tree with the same colour coincide -/
theorem Tr.uniq (h : G.Tr x c u0 T P pa) (hc : G.Pr c) (hy : y ∈ T) (hz : z ∈ T)
    (hs : s ∈ pa y) (hs' : s' ∈ pa z) (hb : s.b = s'.b) : s = s' := by
  obtain ⟨u1, h1⟩ := (h.adm _ hy).ch.sok hs
  obtain ⟨u2, h2⟩ := (h.adm _ hz).ch.sok hs'
  have h3 := (h1.yeq hc h2 hb).2
  obtain ⟨-, y1, -, h4⟩ := h.mem y hy s hs
  obtain ⟨-, y2, -, h5⟩ := h.mem z hz s' hs'
  rw [h3, h5] at h4
  have := List.append_inj_right' h4 rfl
  simpa using this.symm

variable (G) in
/-- every step of colour `b` in the tree has the specified vertex `t` -/
def Good (T : Finset V) (pa : V → List (St V E K)) (b : K) (t : V) : Prop :=
  ∀ y ∈ T, ∀ s ∈ pa y, s.b = b → s.z = t

/-- a sequence for `v` that does not use the colour `b` -/
theorem Tr.av (h : G.Tr x c u0 T P pa) (hc : G.Pr c) (hρ : G.miss c x ρ) (hρP : ρ ∉ P)
    (hv : G.W x c T P pa ρ v) (hg : Good T pa b v) :
    ∃ y ∈ T, ∃ a, (a ∈ P ∨ a = ρ) ∧ a ∉ (pa y).filterMap St.lab ∧ G.miss c x a ∧
      (v = y ∨ ∃ f, c f = some a ∧ G.inc f y ∧ G.inc f v ∧ v ≠ y) ∧ ∀ s ∈ pa y, s.b ≠ b := by
  by_cases hex : ∃ y ∈ T, ∃ s ∈ pa y, s.b = b
  · obtain ⟨y, hy, s, hs, rfl⟩ := hex
    obtain ⟨y', h1, h2, h3, h4, a, h5, h6, h7, h8⟩ := h.step hρ hρP hy hs
    rw [hg y hy s hs rfl] at h8
    refine ⟨y', h1, a, h5, h6, h7, h8, fun t ht hb => h3 t ht ?_⟩
    obtain ⟨u1, k1⟩ := (h.adm _ h1).ch.sok ht
    exact (k1.yeq hc h4 hb).2
  · push Not at hex
    obtain ⟨y, h1, a, h2, h3, h4, h5⟩ := hv
    exact ⟨y, h1, a, h2, h3, h4, h5, hex y h1⟩

/-- the `(c0, l)`-chain of the vertex associated with `c0` at `v` contains `x` -/
theorem chainW (hN : G.NC K) (hD : G.Dg K) (hs : G.Sm K x) (hc : G.Ho c e) (hx : G.inc e x)
    (hu : G.inc e u) (hxu : x ≠ u) (h : G.Adm x c u L y) (ha : G.miss c x a)
    (haL : a ∉ L.filterMap St.lab)
    (hv : v = y ∨ ∃ f, c f = some a ∧ G.inc f y ∧ G.inc f v ∧ v ≠ y) {v' : V} {b l : K}
    (hv' : G.As (G.Sm K) x c v b v') (hbL : ∀ s ∈ L, s.b ≠ b) (hl : G.miss c x l)
    (hlL : l ∉ L.filterMap St.lab) (hla : l ≠ a) : G.comp c b l v' x := by
  by_contra hnx
  have hS := comp_cl (G := G) c b l v'
  have hxb : ¬ G.miss c x b := fun h' =>
    (cert_hi hN hD hs hc hx hu hxu h ha haL hv).2 b h' ⟨v', hv'⟩
  have nb : ∀ d, G.miss c x d → d ≠ b := by rintro d hd rfl; exact hxb hd
  have h1 : G.Adm x (G.sw c b l (G.comp c b l v')) u L y := by
    refine ⟨h.ch.congr fun s hs w hw => hw.congr (sw_other (hbL s hs) ?_) fun α hα =>
      sw_other (nb _ (hw.lmiss hα)) ?_, h.nv, h.nl⟩
    · rintro rfl; exact hw.nmiss hl
    · rintro rfl; exact hlL (List.mem_filterMap.2 ⟨s, hs, hα⟩)
  refine (cert_hi hN hD hs (hc.sw hS) hx hu hxu h1 (a := a) (v := v)
    ((miss_class (sw_other (nb a ha) hla.symm)).2 ha) haL ?_).2 l
    ((sw_miss_out hS hnx l).2 hl) ⟨v', ?_⟩
  · rcases hv with hv | ⟨f, k1, k2, k3, k4⟩
    · exact Or.inl hv
    · exact Or.inr ⟨f, (sw_other (nb a ha) hla.symm f).2 k1, k2, k3, k4⟩
  · rcases hv' with ⟨k1, rfl⟩ | ⟨g, k1, k2, k3, k4, k5, k6⟩
    · refine Or.inl ⟨?_, rfl⟩
      rw [sw_miss_in hS (comp_refl _ _ _ _), Equiv.swap_apply_right]; exact k1
    · refine Or.inr ⟨g, k1, k2, k3, ?_, k5, k6⟩
      rw [sw_in hS k2 (comp_refl _ _ _ _), k4, Option.map_some, Equiv.swap_apply_left]

/-- A Kempe change that avoids `x` and the vertex associated with `b` keeps the tree. -/
theorem Tr.sw (h : G.Tr x c u0 T P pa) {S : V → Prop} (hS : G.Cl c b γ S) (hSx : ¬ S x)
    (hγ : G.miss c x γ) (hγP : γ ∉ P) (hxb : ¬ G.miss c x b) {t t' : V} (hg : Good T pa b t)
    (ht : G.As (G.Sm K) x c t b t') (hSt : ¬ S t') : G.Tr x (G.sw c b γ S) u0 T P pa := by
  have nb : ∀ d, G.miss c x d → d ≠ b := by rintro d hd rfl; exact hxb hd
  have hB : G.B (G.Sm K) x (G.sw c b γ S) t b := by
    refine ⟨t', ?_⟩
    rcases ht with ⟨k1, rfl⟩ | ⟨g, k1, k2, k3, k4, k5, k6⟩
    · exact Or.inl ⟨(sw_miss_out hS hSt _).2 k1, rfl⟩
    · exact Or.inr ⟨g, k1, k2, k3, (sw_out hS k2 hSt).trans k4, k5, k6⟩
  refine ⟨h.root, fun y hy => ⟨(h.adm y hy).ch.congr fun s hs w hw => ?_, (h.adm y hy).nv,
    (h.adm y hy).nl⟩, h.lab, h.mem, h.nx, h.nb, fun a ha => (sw_miss_out hS hSx a).2 (h.pm a ha)⟩
  have hlab : ∀ α, s.lab = some α → ∀ f, G.sw c b γ S f = some α ↔ c f = some α := by
    intro α hα
    refine sw_other (nb _ (hw.lmiss hα)) ?_
    rintro rfl
    exact hγP (h.lab y hy _ (List.mem_filterMap.2 ⟨s, hs, hα⟩))
  by_cases hsb : s.b = b
  · obtain ⟨k1, k2, k3, k4, k5, k6⟩ := id hw
    refine ⟨k1, k2, k3, (sw_out hS k1 hSx).trans k4, ?_, ?_⟩
    · rw [hsb, hg y hy s hs hsb]; exact hB
    · rcases k6 with k6 | ⟨α, f, l1, l2, l3, l4, l5, l6⟩
      · exact Or.inl k6
      · exact Or.inr ⟨α, f, l1, l2, l3, l4, (hlab α l1 f).2 l5, (sw_miss_out hS hSx _).2 l6⟩
  · refine hw.congr (sw_other hsb ?_) hlab
    rintro rfl; exact hw.nmiss hγ

theorem W.sw {S : V → Prop} (hS : G.Cl c b γ S) (hSx : ¬ S x) (hγP : γ ∉ P) (hγρ : γ ≠ ρ)
    (hxb : ¬ G.miss c x b) (h : G.W x c T P pa ρ v) : G.W x (G.sw c b γ S) T P pa ρ v := by
  obtain ⟨y, h1, a, h2, h3, h4, h5⟩ := h
  refine ⟨y, h1, a, h2, h3, (sw_miss_out hS hSx a).2 h4, h5.imp id ?_⟩
  rintro ⟨f, k1, k2⟩
  refine ⟨f, (sw_other ?_ ?_ f).2 k1, k2⟩
  · rintro rfl; exact hxb h4
  · rintro rfl; rcases h2 with h2 | h2
    · exact hγP h2
    · exact hγρ h2

variable (G) in
/-- the standing assumptions on the tree -/
structure Ctx (x : V) (e : E) (u0 : V) (T : Finset V) (P : Finset K) (pa : V → List (St V E K))
    (ρ : K) (c : E → Option K) : Prop where
  hs : G.Sm K x
  hc : G.Ho c e
  hx : G.inc e x
  hu : G.inc e u0
  hxu : x ≠ u0
  tr : G.Tr x c u0 T P pa
  hρ : G.miss c x ρ
  hρP : ρ ∉ P

theorem W.hi (hN : G.NC K) (hD : G.Dg K) (H : G.Ctx x e u0 T P pa ρ c) (h : G.W x c T P pa ρ v) :
    ¬ G.Lo K v ∧ ∀ γ, G.miss c x γ → ¬ G.B (G.Sm K) x c v γ := by
  obtain ⟨y, h1, a, h2, h3, h4, h5⟩ := h
  exact cert_hi hN hD H.hs H.hc H.hx H.hu H.hxu (H.tr.adm y h1) h4 h3 h5

/-- The last part of the proof of Claim 4.1. -/
theorem disj (hN : G.NC K) (hD : G.Dg K) (H : G.Ctx x e u0 T P pa ρ c) (huv : u ≠ v)
    (hu : G.W x c T P pa ρ u) (hv : G.W x c T P pa ρ v) {u' v' : V}
    (hu' : G.As (G.Sm K) x c u b u') (hv' : G.As (G.Sm K) x c v b v') (hg : Good T pa b u)
    (hγ : G.miss c x γ) (hγP : γ ∉ P) (hγρ : γ ≠ ρ) (h1 : u' ≠ u → G.miss c u' γ)
    (h2 : v' ≠ v → G.miss c v' γ) : False := by
  obtain ⟨huh, huB⟩ := hu.hi hN hD H
  obtain ⟨hvh, hvB⟩ := hv.hi hN hD H
  have hxb : ¬ G.miss c x b := fun h' => huB b h' ⟨u', hu'⟩
  have c1 : G.comp c b γ u' x := by
    obtain ⟨y, k1, a, k2, k3, k4, k5, k6⟩ := H.tr.av H.hc.pr H.hρ H.hρP hu hg
    refine chainW hN hD H.hs H.hc H.hx H.hu H.hxu (H.tr.adm y k1) k4 k3 k5 hu' k6 hγ
      (fun h' => hγP (H.tr.lab y k1 _ h')) ?_
    rintro rfl; rcases k2 with k2 | k2
    · exact hγP k2
    · exact hγρ k2
  have mu' : G.miss c u' b ∨ G.miss c u' γ := by
    rcases hu' with ⟨k1, rfl⟩ | ⟨g, k1, k2, k3, k4, k5, k6⟩
    · exact Or.inl k1
    · exact Or.inr (h1 k3)
  have mv' : G.miss c v' b ∨ G.miss c v' γ := by
    rcases hv' with ⟨k1, rfl⟩ | ⟨g, k1, k2, k3, k4, k5, k6⟩
    · exact Or.inl k1
    · exact Or.inr (h2 k3)
  have ux : u' ≠ x := by
    rcases hu' with ⟨k1, rfl⟩ | ⟨g, k1, k2, k3, k4, k5, k6⟩
    · rintro rfl; exact huh (Sm_Lo _ H.hs)
    · exact k6
  have vx : v' ≠ x := by
    rcases hv' with ⟨k1, rfl⟩ | ⟨g, k1, k2, k3, k4, k5, k6⟩
    · rintro rfl; exact hvh (Sm_Lo _ H.hs)
    · exact k6
  have uv' : v' ≠ u' := by
    rintro rfl
    rcases hu' with ⟨k1, k1'⟩ | ⟨g, k1, k2, k3, k4, k5, k6⟩ <;>
      rcases hv' with ⟨l1, l1'⟩ | ⟨g', l1, l2, l3, l4, l5, l6⟩
    · exact huv (k1'.symm.trans l1')
    · exact huh (k1' ▸ Sm_Lo _ l5)
    · exact hvh (l1' ▸ Sm_Lo _ k5)
    · obtain rfl : g = g' := H.hc.pr g g' v' _ k4 l4 k2 l2
      rcases two k1 k2 k3.symm l1 with h | h
      · exact huv h.symm
      · exact l3 h.symm
  have hS := comp_cl (G := G) c b γ v'
  have nSx : ¬ G.comp c b γ v' x := fun h =>
    three H.hc.pr vx uv' ux.symm mv' (Or.inr hγ) mu' h (comp_trans h (comp_symm c1))
  have nSu : ¬ G.comp c b γ v' u' := fun h => nSx (comp_trans h c1)
  have H' : G.Ctx x e u0 T P pa ρ (G.sw c b γ (G.comp c b γ v')) :=
    ⟨H.hs, H.hc.sw hS, H.hx, H.hu, H.hxu, H.tr.sw hS nSx hγ hγP hxb hg hu' nSu,
      (sw_miss_out hS nSx _).2 H.hρ, H.hρP⟩
  refine ((hv.sw hS nSx hγP hγρ hxb).hi hN hD H').2 γ ((sw_miss_out hS nSx _).2 hγ) ⟨v', ?_⟩
  rcases hv' with ⟨k1, rfl⟩ | ⟨g, k1, k2, k3, k4, k5, k6⟩
  · refine Or.inl ⟨?_, rfl⟩
    rw [sw_miss_in hS (comp_refl _ _ _ _), Equiv.swap_apply_right]; exact k1
  · refine Or.inr ⟨g, k1, k2, k3, ?_, k5, k6⟩
    rw [sw_in hS k2 (comp_refl _ _ _ _), k4, Option.map_some, Equiv.swap_apply_left]

variable (G) in
/-- the neighbours of `x` -/
noncomputable def nbr (x : V) : Finset V :=
  (Finset.univ.filter fun f => G.inc f x).image fun f => G.oth f x

theorem nbr_le (x : V) : (G.nbr x).card ≤ G.deg x := Finset.card_image_le

theorem Tr.sub (h : G.Tr x c u0 T P pa) : T ⊆ G.nbr x := by
  intro y hy
  obtain ⟨g, h1, h2⟩ := h.nb y hy
  simp only [nbr, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨g, h1, oth_eq h1 h2 (by rintro rfl; exact h.nx hy)⟩

/-- number of colours seen at a vertex -/
theorem seen_le (hc : G.Pr c) (v : V) (A : Finset K) (h : ∀ a ∈ A, ¬ G.miss c v a) :
    A.card ≤ G.deg v := by
  refine col_le hc _ _ fun a ha => ?_
  obtain ⟨f, h1, h2⟩ := not_miss.1 (h a ha)
  exact ⟨f, by simpa using h1, h2⟩

/-- Claim 4.1 when every step of colour `b` in the tree has the specified vertex `u`. -/
theorem disj3 (hN : G.NC K) (hD : G.Dg K) (H : G.Ctx x e u0 T P pa ρ c)
    (hcard : P.card + 2 ≤ T.card) (huv : u ≠ v)
    (hu : G.W x c T P pa ρ u) (hv : G.W x c T P pa ρ v)
    (hBu : G.B (G.Sm K) x c u b) (hBv : G.B (G.Sm K) x c v b) (hg : Good T pa b u) : False := by
  obtain ⟨u', hu'⟩ := hBu
  obtain ⟨v', hv'⟩ := hBv
  obtain ⟨huh, huB⟩ := hu.hi hN hD H
  have hxb : ¬ G.miss c x b := fun h' => huB b h' ⟨u', hu'⟩
  have hTx := (Finset.card_le_card H.tr.sub).trans (nbr_le x)
  have hsx := H.hs
  -- the available colours
  let U := G.Ms c x \ insert ρ P
  have hUm : ∀ d, d ∈ U ↔ G.miss c x d ∧ d ≠ ρ ∧ d ∉ P := by
    intro d; simp [U, mem_Ms]
  have hU : Fintype.card K ≤ U.card + G.deg x + P.card := by
    have h1 := Ms_in H.hc H.hx
    have h2 := Finset.le_card_sdiff (insert ρ P) (G.Ms c x)
    rw [Finset.card_insert_of_notMem H.hρP] at h2
    change _ ≤ U.card at h2
    omega
  have big : ∀ w, G.Sm K w → ∃ d ∈ U, G.miss c w d := by
    intro w hw
    by_contra hcon
    push Not at hcon
    have := seen_le H.hc.pr w U hcon
    unfold Sm at *; omega
  by_cases hcon : ∃ d ∈ U, (u' ≠ u → G.miss c u' d) ∧ (v' ≠ v → G.miss c v' d)
  · obtain ⟨d, h1, h2, h3⟩ := hcon
    rw [hUm] at h1
    exact disj hN hD H huv hu hv hu' hv' hg h1.1 h1.2.2 h1.2.1 h2 h3
  push Not at hcon
  obtain ⟨g1, a1, a2, a3, a4, a5, a6⟩ : ∃ g, G.inc g u ∧ G.inc g u' ∧ u' ≠ u ∧ c g = some b ∧
      G.Sm K u' ∧ u' ≠ x := by
    rcases hu' with ⟨k1, rfl⟩ | h
    · exfalso
      by_cases hvv : v' = v
      · obtain ⟨d, h1, -⟩ := big x H.hs
        exact (hcon d h1 (fun h => absurd rfl h)).1 hvv
      · rcases hv' with ⟨l1, l2⟩ | ⟨g', l1, l2, l3, l4, l5, l6⟩
        · exact hvv l2
        · obtain ⟨d, h1, h2⟩ := big v' l5
          exact (hcon d h1 (fun h => absurd rfl h)).2 h2
    · exact h
  obtain ⟨g2, b1, b2, b3, b4, b5, b6⟩ : ∃ g, G.inc g v ∧ G.inc g v' ∧ v' ≠ v ∧ c g = some b ∧
      G.Sm K v' ∧ v' ≠ x := by
    rcases hv' with ⟨k1, rfl⟩ | h
    · exfalso
      obtain ⟨d, h1, h2⟩ := big u' a5
      exact (hcon d h1 (fun _ => h2)).1 rfl
    · exact h
  -- a colour of the tree that is missing at both associated vertices
  obtain ⟨y0, hy0, s, hs, hsu, hsv⟩ : ∃ y ∈ T, ∃ s ∈ pa y, G.miss c u' s.b ∧ G.miss c v' s.b := by
    by_contra hno
    push Not at hno
    have h1 : ∀ z ∈ T.erase u0, ∃ s ∈ pa z, s.y = z := by
      intro z hz
      rw [Finset.mem_erase] at hz
      rcases (H.tr.adm z hz.2).ch.last with h | h
      · exact absurd h.symm hz.1
      · exact h
    have hne : Nonempty (St V E K) := by
      have : 0 < (T.erase u0).card := by
        rw [Finset.card_erase_of_mem H.tr.root]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.1 this
      exact ⟨(h1 z hz).choose⟩
    choose! st hst hst' using h1
    let Sb := (T.erase u0).image fun z => (st z).b
    have hSb : Sb.card = T.card - 1 := by
      rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem H.tr.root]
      intro z hz z' hz' h
      have hz1 : z ∈ T.erase u0 := hz
      have hz1' : z' ∈ T.erase u0 := hz'
      have := H.tr.uniq H.hc.pr (Finset.mem_of_mem_erase hz1) (Finset.mem_of_mem_erase hz1')
        (hst z hz1) (hst z' hz1') h
      rw [← hst' z hz1, ← hst' z' hz1', this]
    have hSbm : ∀ d ∈ Sb, ¬ G.miss c x d ∧ (¬ G.miss c u' d ∨ ¬ G.miss c v' d) := by
      intro d hd
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hd
      have hzT := Finset.mem_of_mem_erase hz
      obtain ⟨u1, k1⟩ := (H.tr.adm z hzT).ch.sok (hst z hz)
      refine ⟨k1.nmiss, ?_⟩
      by_contra h'
      push Not at h'
      exact hno z hzT _ (hst z hz) h'.1 h'.2
    have hdis : Disjoint U Sb := Finset.disjoint_left.2 fun d h1 h2 =>
      (hSbm d h2).1 ((hUm d).1 h1).1
    let X1 := (U ∪ Sb).filter fun d => ¬ G.miss c u' d
    let X2 := ((U ∪ Sb).filter fun d => G.miss c u' d)
    have e1 : X2.card + X1.card = (U ∪ Sb).card := Finset.card_filter_add_card_filter_not _
    have e2 : X1.card ≤ G.deg u' := seen_le H.hc.pr u' X1 fun d hd => (Finset.mem_filter.1 hd).2
    have e3 : X2.card ≤ G.deg v' := seen_le H.hc.pr v' X2 fun d hd => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hd
      rcases Finset.mem_union.1 h1 with h1 | h1
      · exact (hcon d h1 (fun _ => h2)).2
      · exact (hSbm d h1).2.resolve_left (fun h => h h2)
    rw [Finset.card_union_of_disjoint hdis] at e1
    unfold Sm at *; omega
  obtain ⟨y', hy', -, k3, k4, a', k5, k6, k7, k8⟩ := H.tr.step H.hρ H.hρP hy0 hs
  obtain ⟨w', hw'⟩ := k4.2.2.2.2.1
  have hWw : G.W x c T P pa ρ s.z := ⟨y', hy', a', k5, k6, k7, k8⟩
  have hgw : Good T pa s.b s.z := fun y2 hy2 s2 hs2 hb => by
    rw [H.tr.uniq H.hc.pr hy2 hy0 hs2 hs hb]
  obtain ⟨hwh, hwB⟩ := hWw.hi hN hD H
  have hxs : ¬ G.miss c x s.b := k4.nmiss
  obtain ⟨d, hdU, hd⟩ : ∃ d ∈ U, G.miss c w' s.b ∨ G.miss c w' d := by
    rcases hw' with ⟨l1, rfl⟩ | ⟨g', l1, l2, l3, l4, l5, l6⟩
    · obtain ⟨d, h1, -⟩ := big x H.hs
      exact ⟨d, h1, Or.inl l1⟩
    · obtain ⟨d, h1, h2⟩ := big w' l5
      exact ⟨d, h1, Or.inr h2⟩
  rw [hUm] at hdU
  obtain ⟨d1, d2, d3⟩ := hdU
  have hwx : w' ≠ x := by
    rcases hw' with ⟨k1, rfl⟩ | ⟨g, k1, k2, k3, k4, k5, k6⟩
    · intro h; exact hwh (h ▸ Sm_Lo _ H.hs)
    · exact k6
  have hch : G.comp c s.b d w' x := by
    obtain ⟨y, k1, a, k2, k3, k4, k5, k6⟩ := H.tr.av H.hc.pr H.hρ H.hρP hWw hgw
    refine chainW hN hD H.hs H.hc H.hx H.hu H.hxu (H.tr.adm y k1) k4 k3 k5 hw' k6 d1
      (fun h' => d3 (H.tr.lab y k1 _ h')) ?_
    rintro rfl; rcases k2 with k2 | k2
    · exact d3 k2
    · exact d2 k2
  have sep : ∀ t, G.Sm K t → G.miss c t s.b → t ≠ x → ¬ G.comp c s.b d t x ∧
      ¬ G.comp c s.b d t w' := by
    intro t ht htm htx
    have htw : t ≠ w' := by
      rintro rfl
      rcases hw' with ⟨l1, l2⟩ | ⟨g', l1, l2, l3, l4, l5, l6⟩
      · exact hwh (l2 ▸ Sm_Lo _ ht)
      · exact htm g' l2 l4
    have : ¬ G.comp c s.b d t x := fun h =>
      three H.hc.pr htx htw hwx.symm (Or.inl htm) (Or.inr d1) hd h (comp_trans h (comp_symm hch))
    exact ⟨this, fun h => this (comp_trans h hch)⟩
  obtain ⟨su1, su2⟩ := sep u' a5 hsu a6
  obtain ⟨sv1, sv2⟩ := sep v' b5 hsv b6
  have hS := (comp_cl (G := G) c s.b d u').or (comp_cl (G := G) c s.b d v')
  have nSx : ¬ (G.comp c s.b d u' x ∨ G.comp c s.b d v' x) := by tauto
  have nSw : ¬ (G.comp c s.b d u' w' ∨ G.comp c s.b d v' w') := by tauto
  have hbs : b ≠ s.b := by rintro h; exact hsu g1 a2 (h ▸ a4)
  have hbd : b ≠ d := by rintro rfl; exact hxb d1
  have H' : G.Ctx x e u0 T P pa ρ (G.sw c s.b d
      (fun t => G.comp c s.b d u' t ∨ G.comp c s.b d v' t)) :=
    ⟨H.hs, H.hc.sw hS, H.hx, H.hu, H.hxu, H.tr.sw hS nSx d1 d3 hxs hgw hw' nSw,
      (sw_miss_out hS nSx _).2 H.hρ, H.hρP⟩
  refine disj hN hD H' huv (hu.sw hS nSx d3 d2 hxs) (hv.sw hS nSx d3 d2 hxs)
    ((As_congr (sw_other hbs hbd)).2 hu') ((As_congr (sw_other hbs hbd)).2 hv') hg
    ((sw_miss_out hS nSx _).2 d1) d3 d2 (fun _ => ?_) (fun _ => ?_)
  · rw [sw_miss_in hS (Or.inl (comp_refl _ _ _ _)), Equiv.swap_apply_right]; exact hsu
  · rw [sw_miss_in hS (Or.inr (comp_refl _ _ _ _)), Equiv.swap_apply_right]; exact hsv

/-- Claim 4.1 of the paper. -/
theorem disj2 (hN : G.NC K) (hD : G.Dg K) (H : G.Ctx x e u0 T P pa ρ c)
    (hcard : P.card + 2 ≤ T.card) (huv : u ≠ v)
    (hu : G.W x c T P pa ρ u) (hv : G.W x c T P pa ρ v)
    (hBu : G.B (G.Sm K) x c u b) (hBv : G.B (G.Sm K) x c v b) : False := by
  by_cases hex : ∃ y ∈ T, ∃ s ∈ pa y, s.b = b
  · obtain ⟨y0, hy0, s, hs, rfl⟩ := hex
    obtain ⟨y', hy', -, k3, k4, a', k5, k6, k7, k8⟩ := H.tr.step H.hρ H.hρP hy0 hs
    have hWw : G.W x c T P pa ρ s.z := ⟨y', hy', a', k5, k6, k7, k8⟩
    have hgw : Good T pa s.b s.z := fun y2 hy2 s2 hs2 hb => by
      rw [H.tr.uniq H.hc.pr hy2 hy0 hs2 hs hb]
    by_cases h : s.z = u
    · exact disj3 hN hD H hcard (h ▸ huv) hWw hv k4.2.2.2.2.1 hBv hgw
    · exact disj3 hN hD H hcard h hWw hu k4.2.2.2.2.1 hBu hgw
  · push Not at hex
    exact disj3 hN hD H hcard huv hu hv hBu hBv fun y hy s hs h => absurd h (hex y hy s hs)

end MG

namespace MG

variable {V E K : Type} {G : MG V E} {c : E → Option K} {a b : K}
variable [Fintype V] [Fintype E] [Fintype K]
variable {e f g : E} {x y z w u v u0 : V} {α β γ ρ : K} {L A L' : List (St V E K)} {s s' : St V E K}
variable {T : Finset V} {P : Finset K} {pa : V → List (St V E K)}

/-- Adding a vertex to the tree. -/
theorem Tr.ext (h : G.Tr x c u0 T P pa) (hy : y ∈ T) (hz : z ∉ T) (hzy : s.y = z)
    (hok : G.SOK x c y s) (P' : Finset K) (hPP : P ⊆ P')
    (hP' : ∀ a ∈ P', G.miss c x a) (hl : ∀ a, s.lab = some a → a ∈ P' ∧
      a ∉ (pa y).filterMap St.lab) :
    G.Tr x c u0 (insert z T) P' (Function.update pa z (pa y ++ [s])) := by
  have old : ∀ y ∈ T, Function.update pa z (pa y ++ [s]) y = pa y := by
    intro y' hy'
    exact Function.update_of_ne (by rintro rfl; exact hz hy') _ _
  have old2 : ∀ y' ∈ T, Function.update pa z (pa y ++ [s]) y' = pa y' := by
    intro y' hy'
    exact Function.update_of_ne (by rintro rfl; exact hz hy') _ _
  have new : Function.update pa z (pa y ++ [s]) z = pa y ++ [s] := Function.update_self _ _ _
  have hu0z : u0 ≠ z := by rintro rfl; exact hz h.root
  refine ⟨Finset.mem_insert_of_mem h.root, ?_, ?_, ?_, ?_, ?_, hP'⟩
  · intro y' hy'
    rcases Finset.mem_insert.1 hy' with rfl | hy'
    · rw [new]
      have hA := h.adm y hy
      refine ⟨hzy ▸ hA.ch.snoc hok, ?_, ?_⟩
      · rw [List.map_append, ← List.cons_append]
        refine List.nodup_append.2 ⟨hA.nv, by simp, ?_⟩
        intro p hp q hq hpq
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq
        rw [hq, hzy] at hpq
        subst hpq
        rcases List.mem_cons.1 hp with hp | hp
        · exact hu0z hp.symm
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
          exact hz (h.mem y hy t ht).1
      · rw [List.filterMap_append]
        refine List.nodup_append.2 ⟨hA.nl, ?_, ?_⟩
        · rcases hs : s.lab with _ | α <;> simp [hs]
        · intro p hp q hq hpq
          subst hpq
          rcases hs : s.lab with _ | α
          · simp [hs] at hq
          · simp only [List.filterMap_cons, hs, List.filterMap_nil, List.mem_singleton] at hq
            subst hq
            exact (hl _ hs).2 hp
    · rw [old2 y' hy']; exact h.adm y' hy'
  · intro y' hy' a ha
    rcases Finset.mem_insert.1 hy' with rfl | hy'
    · rw [new, List.filterMap_append, List.mem_append] at ha
      rcases ha with ha | ha
      · exact hPP (h.lab y hy a ha)
      · rcases hs : s.lab with _ | α
        · simp [hs] at ha
        · simp only [List.filterMap_cons, hs, List.filterMap_nil, List.mem_singleton] at ha
          subst ha
          exact (hl _ hs).1
    · rw [old2 y' hy'] at ha; exact hPP (h.lab y' hy' a ha)
  · intro y' hy' t ht
    have key : ∀ y' ∈ T, ∀ t ∈ pa y', t.y ∈ insert z T ∧ ∃ y'' ∈ insert z T,
        Function.update pa z (pa y ++ [s]) t.y
          = Function.update pa z (pa y ++ [s]) y'' ++ [t] := by
      intro y' hy' t ht
      obtain ⟨h1, y'', h2, h3⟩ := h.mem y' hy' t ht
      exact ⟨Finset.mem_insert_of_mem h1, y'', Finset.mem_insert_of_mem h2, by
        rw [old2 _ h1, old2 _ h2, h3]⟩
    rcases Finset.mem_insert.1 hy' with rfl | hy'
    · rw [new, List.mem_append, List.mem_singleton] at ht
      rcases ht with ht | rfl
      · exact key y hy t ht
      · rw [hzy]
        exact ⟨Finset.mem_insert_self _ _, y, Finset.mem_insert_of_mem hy, by rw [new, old2 y hy]⟩
    · rw [old2 y' hy'] at ht
      exact key y' hy' t ht
  · intro hx
    rcases Finset.mem_insert.1 hx with h1 | h1
    · exact hok.2.2.1 (hzy.trans h1.symm)
    · exact h.nx h1
  · intro y' hy'
    rcases Finset.mem_insert.1 hy' with rfl | hy'
    · exact ⟨s.e, hok.1, hzy ▸ hok.2.1⟩
    · exact h.nb y' hy'

/-- an element `β` of `B v`, `v ∈ W`, on an edge from `x` that leaves the tree, extends the tree -/
theorem W.ext (h : G.Tr x c u0 T P pa) (hcard : P.card + 2 ≤ T.card)
    (hv : G.W x c T P pa ρ v) (hB : G.B (G.Sm K) x c v β) {e1 : E} (h1 : G.inc e1 x)
    (h2 : c e1 = some β) (h3 : G.oth e1 x ∉ T) :
    ∃ T' P' pa', G.Tr x c u0 T' P' pa' ∧ P'.card + 2 ≤ T'.card ∧ T.card < T'.card := by
  obtain ⟨y, hy, a, k2, k3, k4, k5⟩ := hv
  have ct : (insert (G.oth e1 x) T).card = T.card + 1 := Finset.card_insert_of_notMem h3
  rcases k5 with rfl | ⟨f, l1, l2, l3, l4⟩
  · refine ⟨_, P, _, h.ext (s := ⟨e1, G.oth e1 x, β, none, v⟩) hy h3 rfl
      ⟨h1, inc_oth h1, oth_ne h1, h2, hB, Or.inl ⟨rfl, rfl⟩⟩ P (Finset.Subset.refl _) h.pm
      (by simp), by omega, by omega⟩
  · refine ⟨_, insert a P, _, h.ext (s := ⟨e1, G.oth e1 x, β, some a, v⟩) hy h3 rfl
      ⟨h1, inc_oth h1, oth_ne h1, h2, hB, Or.inr ⟨a, f, rfl, l2, l3, l4, l1, k4⟩⟩ (insert a P)
      (Finset.subset_insert _ _) ?_ ?_, ?_, by omega⟩
    · intro d hd
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact k4
      · exact h.pm d hd
    · intro d hd
      obtain rfl : a = d := by simpa using hd
      exact ⟨Finset.mem_insert_self _ _, k3⟩
    · have := Finset.card_insert_le a P
      omega

theorem Tr.init (hN : G.NC K) (hD : G.Dg K) (hc : G.Ho c e) (hx : G.inc e x) (hu : G.inc e u0)
    (hxu : x ≠ u0) : ∃ T P pa, G.Tr x c u0 T P pa ∧ P.card + 2 ≤ T.card := by
  have h0 : G.Tr x c u0 {u0} ∅ (fun _ => ([] : List (St V E K))) := by
    refine ⟨by simp, ?_, by simp, by simp, by simpa using hxu, ?_, by simp⟩
    · intro y hy
      obtain rfl := Finset.mem_singleton.1 hy
      exact ⟨rfl, by simp, by simp⟩
    · intro y hy
      obtain rfl := Finset.mem_singleton.1 hy
      exact ⟨e, hx, hu⟩
  obtain ⟨θ, hθ⟩ := ex_miss hD hc hu
  obtain ⟨e1, h1, h2⟩ := not_miss.1 fun h' => noboth hN hc hx hu hxu h' hθ
  have h3 : G.oth e1 x ≠ u0 := fun h => hθ e1 (h ▸ inc_oth h1) h2
  refine ⟨_, ∅, _, h0.ext (s := ⟨e1, G.oth e1 x, θ, none, u0⟩) (y := u0) (by simp)
    (by simpa using h3) rfl
    ⟨h1, inc_oth h1, oth_ne h1, h2, ⟨u0, Or.inl ⟨hθ, rfl⟩⟩, Or.inl ⟨rfl, rfl⟩⟩ ∅
    (Finset.Subset.refl _) (by simp) (by simp), ?_⟩
  rw [Finset.card_insert_of_notMem (by simpa using h3)]; simp

theorem Tr.max (hN : G.NC K) (hD : G.Dg K) (hc : G.Ho c e) (hx : G.inc e x) (hu : G.inc e u0)
    (hxu : x ≠ u0) : ∃ T P pa, G.Tr x c u0 T P pa ∧ P.card + 2 ≤ T.card ∧
      ∀ T' P' pa', G.Tr x c u0 T' P' pa' → P'.card + 2 ≤ T'.card → T'.card ≤ T.card := by
  by_contra hcon
  push Not at hcon
  have : ∀ n : ℕ, ∃ T P pa, G.Tr x c u0 T P pa ∧ P.card + 2 ≤ T.card ∧ n ≤ T.card := by
    intro n
    induction n with
    | zero =>
      obtain ⟨T, P, pa, h1, h2⟩ := Tr.init hN hD hc hx hu hxu
      exact ⟨T, P, pa, h1, h2, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨T, P, pa, h1, h2, h3⟩ := ih
      obtain ⟨T', P', pa', h4, h5, h6⟩ := hcon T P pa h1 h2
      exact ⟨T', P', pa', h4, h5, by omega⟩
  obtain ⟨T, P, pa, -, -, h⟩ := this (Fintype.card V + 1)
  have := Finset.card_le_univ T
  omega

variable (G K) in
/-- the property of the edges found in Lemma 2.4 -/
def Ed (x : V) (f : E) : Prop :=
  ¬ G.Lo K (G.p f) ∧ ¬ G.Lo K (G.q f) ∧
  2 * Fintype.card K < G.ns (G.Sm K) (G.p f) + G.ns (G.Sm K) (G.q f)
    + 2 * (G.mu x (G.p f) + G.mu x (G.q f)) ∧
  Fintype.card K + 1 ≤ G.ns (G.Lo K) (G.p f) + G.deg x ∧
  Fintype.card K + 1 ≤ G.ns (G.Lo K) (G.q f) + G.deg x ∧
  2 * Fintype.card K + 2 ≤ G.ns (G.Lo K) (G.p f) + G.ns (G.Lo K) (G.q f) + G.deg x
    + G.mu x (G.p f) + G.mu x (G.q f)

/-- Lemma 2.4 of the paper. -/
theorem l24 (hN : G.NC K) (hD : G.Dg K) (hs : G.Sm K x) (hc : G.Ho c e) (hx : G.inc e x) :
    ∃ F : Finset E, Fintype.card K + 3 ≤ F.card + G.deg x + (G.nbr x).card ∧
      ∀ f ∈ F, G.Ed K x f := by
  have hu := inc_oth hx
  have hxu : x ≠ G.oth e x := (oth_ne hx).symm
  set u0 := G.oth e x with hu0
  obtain ⟨T, P, pa, tr, hcard, hmax⟩ := Tr.max hN hD hc hx hu hxu
  have key : ∀ ρ ∈ G.Ms c x \ P, ∃ f, c f = some ρ ∧ G.Ed K x f := by
    intro ρ hρ
    rw [Finset.mem_sdiff, mem_Ms] at hρ
    have H : G.Ctx x e u0 T P pa ρ c := ⟨hs, hc, hx, hu, hxu, tr, hρ.1, hρ.2⟩
    let VE : Finset V := Finset.univ.filter fun v => ∃ y ∈ T, ∃ f, c f = some ρ ∧ G.inc f y ∧
      G.inc f v
    have hVE : ∀ v, v ∈ VE ↔ ∃ y ∈ T, ∃ f, c f = some ρ ∧ G.inc f y ∧ G.inc f v := by
      intro v; simp [VE]
    have hW : ∀ v ∈ VE, G.W x c T P pa ρ v := by
      intro v hv
      obtain ⟨y, hy, f, h1, h2, h3⟩ := (hVE v).1 hv
      refine ⟨y, hy, ρ, Or.inr rfl, fun h => hρ.2 (tr.lab y hy _ h), hρ.1, ?_⟩
      by_cases h : v = y
      · exact Or.inl h
      · exact Or.inr ⟨f, h1, h2, h3, h⟩
    have hTV : T ⊆ VE := by
      intro y hy
      obtain ⟨f, h1, h2⟩ := pres hN hD hs hc hx hu hxu (tr.adm y hy) hρ.1
        (fun h => hρ.2 (tr.lab y hy _ h))
      exact (hVE y).2 ⟨y, hy, f, h2, h1, h1⟩
    -- the number of colours in the union of the sets `B v`
    let Bs : V → Finset K := fun v => Finset.univ.filter fun a => G.B (G.Sm K) x c v a
    have hBs : ∀ v a, a ∈ Bs v ↔ G.B (G.Sm K) x c v a := by intro v a; simp [Bs]
    have hdis : ((VE : Set V)).PairwiseDisjoint Bs := by
      intro u hu' v hv' huv
      refine Finset.disjoint_left.2 fun a h1 h2 => ?_
      exact disj2 hN hD H hcard huv (hW u hu') (hW v hv') ((hBs _ _).1 h1) ((hBs _ _).1 h2)
    have hun : (VE.biUnion Bs).card ≤
        ((T.biUnion fun v => Finset.univ.filter fun f => G.inc f x ∧ G.inc f v).erase e).card := by
      refine col_le hc.pr _ _ fun a ha => ?_
      obtain ⟨v, hv, hva⟩ := Finset.mem_biUnion.1 ha
      rw [hBs] at hva
      obtain ⟨e1, h1, h2⟩ := not_miss.1 fun h => ((hW v hv).hi hN hD H).2 a h hva
      refine ⟨e1, Finset.mem_erase.2 ⟨ne_hole hc h2, Finset.mem_biUnion.2 ⟨G.oth e1 x, ?_, by
        simp [h1, inc_oth h1]⟩⟩, h2⟩
      by_contra h3
      obtain ⟨T', P', pa', h4, h5, h6⟩ := (hW v hv).ext tr hcard hva h1 h2 h3
      exact absurd (hmax T' P' pa' h4 h5) (by omega)
    have hmu : ((T.biUnion fun v => Finset.univ.filter fun f => G.inc f x ∧ G.inc f v)).card
        ≤ ∑ v ∈ T, G.mu x v := Finset.card_biUnion_le
    have hein : e ∈ T.biUnion fun v => Finset.univ.filter fun f => G.inc f x ∧ G.inc f v :=
      Finset.mem_biUnion.2 ⟨u0, tr.root, by simp [hx, hu]⟩
    have hun2 : ∑ v ∈ VE, (Bs v).card + 1 ≤ ∑ v ∈ VE, G.mu x v := by
      rw [← Finset.card_biUnion hdis]
      have h1 := Finset.card_erase_add_one hein
      have h2 : ∑ v ∈ T, G.mu x v ≤ ∑ v ∈ VE, G.mu x v :=
        Finset.sum_le_sum_of_subset hTV
      omega
    have hsum : ∑ v ∈ VE, (Fintype.card K + if G.inc e v then 1 else 0)
        ≤ ∑ v ∈ VE, ((Bs v).card + G.ns (G.Sm K) v + G.mu x v) := by
      refine Finset.sum_le_sum fun v hv => B_card hc hx hs ?_
      rintro rfl
      exact ((hW v hv).hi hN hD H).1 (Sm_Lo _ hs)
    have hone : 1 ≤ ∑ v ∈ VE, if G.inc e v then 1 else 0 := by
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hTV tr.root))
      rw [if_pos hu]
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
    -- the edges of colour `ρ` at the tree
    let Fr : Finset E := Finset.univ.filter fun f => c f = some ρ ∧ ∃ y ∈ T, G.inc f y
    have hFr : ∀ f, f ∈ Fr ↔ c f = some ρ ∧ ∃ y ∈ T, G.inc f y := by intro f; simp [Fr]
    have hex : ∃ f ∈ Fr, 2 * Fintype.card K < G.ns (G.Sm K) (G.p f) + G.ns (G.Sm K) (G.q f)
        + 2 * (G.mu x (G.p f) + G.mu x (G.q f)) := by
      by_contra hno
      push Not at hno
      have h1 : VE = Fr.biUnion fun f => {G.p f, G.q f} := by
        ext v
        rw [hVE, Finset.mem_biUnion]
        constructor
        · rintro ⟨y, hy, f, h1, h2, h3⟩
          refine ⟨f, (hFr f).2 ⟨h1, y, hy, h2⟩, ?_⟩
          rcases h3 with h3 | h3 <;> simp [h3]
        · rintro ⟨f, h1, h2⟩
          obtain ⟨h3, y, hy, h4⟩ := (hFr f).1 h1
          refine ⟨y, hy, f, h3, h4, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          exact h2.imp Eq.symm Eq.symm
      have hd : ((Fr : Set E)).PairwiseDisjoint fun f => ({G.p f, G.q f} : Finset V) := by
        intro f hf f' hf' hff
        refine Finset.disjoint_left.2 fun v h2 h3 => hff ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2 h3
        exact hc.pr f f' v ρ ((hFr f).1 hf).1 ((hFr f').1 hf').1 (h2.imp Eq.symm Eq.symm)
          (h3.imp Eq.symm Eq.symm)
      have h2 : ∑ v ∈ VE, (G.ns (G.Sm K) v + 2 * G.mu x v) ≤ ∑ v ∈ VE, Fintype.card K := by
        rw [h1, Finset.sum_biUnion hd, Finset.sum_biUnion hd]
        refine Finset.sum_le_sum fun f hf => ?_
        rw [Finset.sum_pair (G.ne f), Finset.sum_pair (G.ne f)]
        have := hno f hf
        omega
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at h2
      omega
    obtain ⟨f, hf, hf2⟩ := hex
    obtain ⟨h1, y, hy, h2⟩ := (hFr f).1 hf
    refine ⟨f, h1, ?_⟩
    obtain ⟨ψ, e', p1, p2, p3, p4, p5⟩ := m41a hN hD hs _ c e u0 _ rfl hc hx hu hxu (tr.adm y hy)
      hρ.1 (fun h => hρ.2 (tr.lab y hy _ h))
    have a1 := l23 hN hD p1 p2 p3 p4 hs h2 (inc_oth h2) (oth_ne h2).symm ((p5 f).2 h1)
      ((miss_class p5).2 hρ.1)
    have a2 := l23b hN hD p1 p2 p3 p4 hs h2 (inc_oth h2) (oth_ne h2).symm ((p5 f).2 h1)
      ((miss_class p5).2 hρ.1)
    rcases h2 with h2 | h2
    · have : G.oth f y = G.q f := by simp [oth, h2]
      rw [this, ← h2] at a1 a2
      exact ⟨a1.1, a1.2.1, hf2, a2.1, a2.2.1, a2.2.2⟩
    · have : G.oth f y = G.p f := by
        have := G.ne f
        rw [h2] at this
        simp [oth, this]
      rw [this, ← h2] at a1 a2
      exact ⟨a1.2.1, a1.1, hf2, a2.2.1, a2.1, by have := a2.2.2; omega⟩
  have hE : Nonempty E := ⟨e⟩
  choose! F hF1 hF2 using key
  refine ⟨(G.Ms c x \ P).image F, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn]
    · have h1 := Finset.le_card_sdiff P (G.Ms c x)
      have h2 := Ms_in hc hx
      have h3 := Finset.card_le_card tr.sub
      omega
    · intro a ha b hb hab
      have h1 := hF1 a ha
      have h2 := hF1 b hb
      rw [show F a = F b from hab, h2] at h1
      exact (Option.some.inj h1).symm
  · intro f hf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hf
    exact hF2 a ha

end MG

namespace MG

variable {V E K : Type} {G : MG V E}
variable [Fintype V] [Fintype E] [Fintype K]

/-! ### Discharging -/

variable (G) in
/-- the edges at `v` -/
noncomputable def Ev (v : V) : Finset E := Finset.univ.filter fun f => G.inc f v

theorem mem_Ev {f : E} {v : V} : f ∈ G.Ev v ↔ G.inc f v := by simp [Ev]

theorem sum_inc (g : V → E → ℚ) :
    ∑ v, ∑ f ∈ G.Ev v, g v f = ∑ f, (g (G.p f) f + g (G.q f) f) := by
  have h1 : ∀ v, ∑ f ∈ G.Ev v, g v f = ∑ f, if G.inc f v then g v f else 0 := by
    intro v; rw [Ev, Finset.sum_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.sum_subset (Finset.subset_univ {G.p f, G.q f}), Finset.sum_pair (G.ne f),
    if_pos (show G.inc f (G.p f) from Or.inl rfl), if_pos (show G.inc f (G.q f) from Or.inr rfl)]
  intro v _ hv
  refine if_neg fun h => hv ?_
  rcases h with h | h <;> simp [h]

theorem oth_p (f : E) : G.oth f (G.p f) = G.q f := by simp [oth]

theorem oth_q (f : E) : G.oth f (G.q f) = G.p f := by simp [oth, G.ne f]

theorem flip (F : V → V → ℚ) :
    ∑ v, ∑ f ∈ G.Ev v, F v (G.oth f v) = ∑ v, ∑ f ∈ G.Ev v, F (G.oth f v) v := by
  rw [sum_inc fun v f => F v (G.oth f v), sum_inc fun v f => F (G.oth f v) v]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [oth_p, oth_q]; ring

theorem sum_deg : ∑ v, (G.deg v : ℚ) = 2 * Fintype.card E := by
  have h1 := sum_inc (G := G) fun _ _ => (1 : ℚ)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  calc ∑ v, (G.deg v : ℚ) = ∑ v, ((G.Ev v).card : ℚ) := rfl
    _ = _ := by rw [h1, Finset.card_univ]; ring

variable (G) in
/-- charge offered by a high vertex to a medium one -/
noncomputable def rr (D : ℚ) (v x : V) : ℚ :=
  (G.deg v - 2 * (D + 1) / 3) / (G.deg v + G.deg x - (D + 1))

variable (G K) in
/-- total charge offered to `x` -/
noncomputable def RR (x : V) : ℚ :=
  ∑ f ∈ (G.Ev x).filter fun f => ¬ G.Lo K (G.oth f x), G.rr (Fintype.card K) (G.oth f x) x

variable (G K) in
/-- charge sent along an edge from the high vertex `v` to `x` -/
noncomputable def tt (v x : V) : ℚ :=
  if G.Sm K x then 1
  else (2 * ((Fintype.card K : ℚ) + 1) / 3 - G.deg x) * G.rr (Fintype.card K) v x / G.RR K x

variable (G K) in
/-- every edge can be the only uncoloured one -/
def Cr : Prop := ∀ e, ∃ c : E → Option K, G.Ho c e

theorem Cr.adj (hN : G.NC K) (hC : G.Cr K) {f : E} {u v : V} (hu : G.inc f u) (hv : G.inc f v)
    (huv : u ≠ v) : Fintype.card K + 2 ≤ G.deg u + G.deg v := by
  obtain ⟨c, hc⟩ := hC f
  exact adj_deg hN hc hu hv huv

theorem Lo_q {v : V} : G.Lo K v ↔ (G.deg v : ℚ) < 2 * ((Fintype.card K : ℚ) + 1) / 3 := by
  unfold Lo
  rw [lt_div_iff₀ (by norm_num)]
  constructor
  · intro h
    have : ((3 * G.deg v : ℕ) : ℚ) < ((2 * (Fintype.card K + 1) : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at this; linarith
  · intro h
    have : ((3 * G.deg v : ℕ) : ℚ) < ((2 * (Fintype.card K + 1) : ℕ) : ℚ) := by
      push_cast; linarith
    exact_mod_cast this

theorem Sm_q {v : V} : G.Sm K v ↔ (G.deg v : ℚ) < ((Fintype.card K : ℚ) + 1) / 3 := by
  unfold Sm
  rw [lt_div_iff₀ (by norm_num)]
  constructor
  · intro h
    have : ((3 * G.deg v : ℕ) : ℚ) < ((Fintype.card K + 1 : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at this; linarith
  · intro h
    have : ((3 * G.deg v : ℕ) : ℚ) < ((Fintype.card K + 1 : ℕ) : ℚ) := by
      push_cast; linarith
    exact_mod_cast this

theorem rr_nonneg (hN : G.NC K) (hC : G.Cr K) {f : E} {v x : V} (hv : G.inc f v) (hx : G.inc f x)
    (hvx : v ≠ x) (hvh : ¬ G.Lo K v) : 0 ≤ G.rr (Fintype.card K) v x := by
  have h1 : ((Fintype.card K + 2 : ℕ) : ℚ) ≤ ((G.deg v + G.deg x : ℕ) : ℚ) := by
    exact_mod_cast hC.adj hN hv hx hvx
  push_cast at h1
  rw [Lo_q, not_lt] at hvh
  exact div_nonneg (by linarith) (by linarith)

/-- Claim 3.1 of the paper: a medium vertex is offered enough charge. -/
theorem claim1 (hN : G.NC K) (hD : G.Dg K) (hC : G.Cr K) (hpos : ∀ v, 0 < G.deg v) {x : V}
    (hx : G.Lo K x) (hxm : ¬ G.Sm K x) :
    2 * ((Fintype.card K : ℚ) + 1) / 3 - G.deg x ≤ G.RR K x := by
  set D : ℚ := (Fintype.card K : ℚ) with hDdef
  have hx' := Lo_q.1 hx
  have hxm' : (D + 1) / 3 ≤ G.deg x := not_lt.1 (mt Sm_q.2 hxm)
  have hD' : ∀ v, (G.deg v : ℚ) ≤ D := fun v => by rw [hDdef]; exact_mod_cast hD v
  have hDpos : 0 ≤ D := Nat.cast_nonneg _
  have hne : (G.Ev x).Nonempty := Finset.card_pos.1 (hpos x)
  obtain ⟨e, he, hmin⟩ := Finset.exists_min_image (G.Ev x) (fun f => G.deg (G.oth f x)) hne
  rw [mem_Ev] at he
  set w := G.oth e x with hw
  -- rewrite the offered charge as a sum over all edges at `x`
  let r : E → ℚ := fun f => if G.Lo K (G.oth f x) then 0 else G.rr D (G.oth f x) x
  have hRR : G.RR K x = ∑ f ∈ G.Ev x, r f := by
    rw [RR, Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [r]; split_ifs <;> simp_all
  rw [hRR]
  have hcardx : ((G.Ev x).card : ℚ) = G.deg x := rfl
  have hadj : ∀ f ∈ G.Ev x, D + 2 ≤ (G.deg (G.oth f x) : ℚ) + G.deg x := by
    intro f hf
    rw [mem_Ev] at hf
    rw [hDdef]; exact_mod_cast hC.adj hN (inc_oth hf) hf (oth_ne hf)
  have rnn : ∀ f ∈ G.Ev x, 0 ≤ r f := by
    intro f hf
    simp only [r]
    split_ifs with h
    · exact le_rfl
    · have := hadj f hf
      rw [Lo_q, not_lt] at h
      exact div_nonneg (by linarith) (by linarith)
  -- lower bound for the charge offered along an edge
  have rlow : ∀ f ∈ G.Ev x, ∀ t : ℚ, 0 < t → 0 < (G.deg x : ℚ) - (D + 1) / 3 + t →
      2 * (D + 1) / 3 + t ≤ G.deg (G.oth f x) →
      t / (G.deg x - (D + 1) / 3 + t) ≤ r f := by
    intro f hf t ht ht' h1
    have h2 : ¬ G.Lo K (G.oth f x) := by rw [Lo_q, not_lt]; linarith
    simp only [r, if_neg h2, rr]
    rw [div_le_div_iff₀ ht' (by linarith)]
    nlinarith
  set a : ℚ := (G.deg w : ℚ) - 2 * (D + 1) / 3 with ha
  set q : ℚ := 2 * (D + 1) / 3 - G.deg x with hq
  have hqpos : 0 < q := by linarith
  have hmin' : ∀ f ∈ G.Ev x, (G.deg w : ℚ) ≤ G.deg (G.oth f x) := fun f hf => by
    exact_mod_cast hmin f hf
  by_cases haq : q / 2 ≤ a
  · have h1 : ∑ f ∈ G.Ev x, q / G.deg x ≤ ∑ f ∈ G.Ev x, r f := by
      refine Finset.sum_le_sum fun f hf => ?_
      have h2 := rlow f hf (q / 2) (by linarith) (by linarith) (by linarith [hmin' f hf])
      have h3 : (G.deg x : ℚ) - (D + 1) / 3 + q / 2 = G.deg x / 2 := by rw [hq]; ring
      rw [h3] at h2
      have hx0 : (G.deg x : ℚ) ≠ 0 := by have := hpos x; positivity
      have h4 : q / 2 / (G.deg x / 2) = q / G.deg x := by field_simp
      linarith
    rw [Finset.sum_const, nsmul_eq_mul, hcardx, mul_div_cancel₀] at h1
    · exact h1
    · have := hpos x; positivity
  push Not at haq
  obtain ⟨c, hc⟩ := hC e
  have hwx : w ≠ x := oth_ne he
  have hwi : G.inc e w := inc_oth he
  let S1 := (G.Ev x).filter fun f => ∃ d ∈ G.Ms c w, c f = some d
  have hS1 : (G.Ms c w).card ≤ S1.card := by
    refine col_le hc.pr _ _ fun d hd => ?_
    obtain ⟨f, h1, h2⟩ := not_miss.1 fun h => noboth hN hc hwi he hwx (mem_Ms.1 hd) h
    exact ⟨f, Finset.mem_filter.2 ⟨mem_Ev.2 h1, d, hd, h2⟩, h2⟩
  obtain ⟨S, hSS, hScard⟩ := Finset.exists_subset_card_eq hS1
  have hSE : S ⊆ G.Ev x := hSS.trans (Finset.filter_subset _ _)
  have hSq : (S.card : ℚ) = (D + 1) / 3 - a := by
    have h1 := Ms_in hc hwi
    rw [← hScard] at h1
    have h2 : (S.card : ℚ) + G.deg w = D + 1 := by rw [hDdef]; exact_mod_cast h1
    rw [ha]; linarith
  have haH : 0 < (D + 1) / 3 - a := by have := hD' w; rw [ha]; linarith
  have hS2 : ∀ f ∈ S, (q - a) / ((D + 1) / 3 - a) ≤ r f := by
    intro f hf
    obtain ⟨h1, d, hd, h2⟩ := Finset.mem_filter.1 (hSS hf)
    rw [mem_Ev] at h1
    have h3 := fan3_deg hN hD hc hwi he hwx h1 (inc_oth h1) (oth_ne h1).symm h2 (mem_Ms.1 hd)
    have h4 : 2 * D + 2 ≤ (G.deg w : ℚ) + G.deg x + G.deg (G.oth f x) := by
      rw [hDdef]; exact_mod_cast h3
    have h5 := rlow f (mem_Ev.2 h1) (q - a) (by linarith) (by linarith) (by rw [hq, ha]; linarith)
    have h6 : (G.deg x : ℚ) - (D + 1) / 3 + (q - a) = (D + 1) / 3 - a := by rw [hq]; ring
    rwa [h6] at h5
  have hsumS : q - a ≤ ∑ f ∈ S, r f := by
    have := Finset.card_nsmul_le_sum S r _ hS2
    rw [nsmul_eq_mul, hSq, mul_div_cancel₀ _ haH.ne'] at this
    exact this
  rw [← Finset.sum_sdiff hSE]
  by_cases ha0 : a ≤ 0
  · have : 0 ≤ ∑ f ∈ G.Ev x \ S, r f :=
      Finset.sum_nonneg fun f hf => rnn f (Finset.sdiff_subset hf)
    linarith
  · push Not at ha0
    have hpos2 : 0 < (G.deg x : ℚ) - (D + 1) / 3 + a := by linarith
    have h1 : ∀ f ∈ G.Ev x \ S, a / (G.deg x - (D + 1) / 3 + a) ≤ r f := by
      intro f hf
      have hf' := Finset.sdiff_subset hf
      exact rlow f hf' a ha0 hpos2 (by have := hmin' f hf'; rw [ha]; linarith)
    have h2 := Finset.card_nsmul_le_sum _ r _ h1
    have h3 : ((G.Ev x \ S).card : ℚ) = G.deg x - (D + 1) / 3 + a := by
      have h4 := Finset.card_sdiff_add_card_eq_card hSE
      have h5 : ((G.Ev x \ S).card : ℚ) + S.card = G.deg x := by exact_mod_cast h4
      rw [hSq] at h5; linarith
    rw [nsmul_eq_mul, h3, mul_div_cancel₀ _ hpos2.ne'] at h2
    linarith

/-- a medium vertex receives exactly the charge it needs -/
theorem recv (hN : G.NC K) (hD : G.Dg K) (hC : G.Cr K) (hpos : ∀ v, 0 < G.deg v) {x : V}
    (hx : G.Lo K x) (hxm : ¬ G.Sm K x) :
    ∑ f ∈ (G.Ev x).filter fun f => ¬ G.Lo K (G.oth f x), G.tt K (G.oth f x) x
      = 2 * ((Fintype.card K : ℚ) + 1) / 3 - G.deg x := by
  have h1 := claim1 hN hD hC hpos hx hxm
  have h2 := Lo_q.1 hx
  simp only [tt, if_neg hxm]
  rw [← Finset.sum_div, ← Finset.mul_sum]
  change _ * G.RR K x / G.RR K x = _
  rw [mul_div_cancel_right₀]
  linarith

theorem tt_nonneg (hN : G.NC K) (hD : G.Dg K) (hC : G.Cr K) (hpos : ∀ v, 0 < G.deg v) {f : E}
    {v x : V} (hv : G.inc f v) (hxi : G.inc f x) (hvx : v ≠ x) (hvh : ¬ G.Lo K v)
    (hx : G.Lo K x) : 0 ≤ G.tt K v x := by
  unfold tt
  split_ifs with h
  · exact zero_le_one
  · have h1 := claim1 hN hD hC hpos hx h
    have h2 := Lo_q.1 hx
    exact div_nonneg (mul_nonneg (by linarith) (rr_nonneg hN hC hv hxi hvx hvh)) (by linarith)

theorem tt_le_rr (hN : G.NC K) (hD : G.Dg K) (hC : G.Cr K) (hpos : ∀ v, 0 < G.deg v) {f : E}
    {v x : V} (hv : G.inc f v) (hxi : G.inc f x) (hvx : v ≠ x) (hvh : ¬ G.Lo K v)
    (hx : G.Lo K x) (h : ¬ G.Sm K x) : G.tt K v x ≤ G.rr (Fintype.card K) v x := by
  have h1 := claim1 hN hD hC hpos hx h
  have h2 := Lo_q.1 hx
  have h3 := rr_nonneg hN hC hv hxi hvx hvh
  rw [tt, if_neg h, div_le_iff₀ (by linarith), mul_comm]
  exact mul_le_mul_of_nonneg_left h1 h3

theorem tt_le_one (hN : G.NC K) (hD : G.Dg K) (hC : G.Cr K) (hpos : ∀ v, 0 < G.deg v) {f : E}
    {v x : V} (hv : G.inc f v) (hxi : G.inc f x) (hvx : v ≠ x) (hvh : ¬ G.Lo K v)
    (hx : G.Lo K x) : G.tt K v x ≤ 1 := by
  by_cases h : G.Sm K x
  · rw [tt, if_pos h]
  · refine (tt_le_rr hN hD hC hpos hv hxi hvx hvh hx h).trans ?_
    have h1 : ((Fintype.card K + 2 : ℕ) : ℚ) ≤ ((G.deg v + G.deg x : ℕ) : ℚ) := by
      exact_mod_cast hC.adj hN hv hxi hvx
    push_cast at h1
    rw [Sm_q, not_lt] at h
    rw [rr, div_le_one (by linarith)]
    linarith

/-- Claim 3.2 of the paper: a high vertex can afford what it sends. -/
theorem claim2 (hN : G.NC K) (hD : G.Dg K) (hC : G.Cr K) (hpos : ∀ v, 0 < G.deg v) {v : V}
    (hv : ¬ G.Lo K v) :
    ∑ f ∈ (G.Ev v).filter fun f => G.Lo K (G.oth f v), G.tt K v (G.oth f v)
      ≤ G.deg v - 2 * ((Fintype.card K : ℚ) + 1) / 3 := by
  set D : ℚ := (Fintype.card K : ℚ) with hDdef
  have hv' : 2 * (D + 1) / 3 ≤ G.deg v := not_lt.1 (mt Lo_q.2 hv)
  set L := (G.Ev v).filter fun f => G.Lo K (G.oth f v) with hL
  have hLm : ∀ f, f ∈ L ↔ G.inc f v ∧ G.Lo K (G.oth f v) := by
    intro f; rw [hL, Finset.mem_filter, mem_Ev]
  rcases L.eq_empty_or_nonempty with hLe | hLn
  · rw [hLe, Finset.sum_empty]; linarith
  obtain ⟨e, he, hmin⟩ := Finset.exists_min_image L (fun f => G.deg (G.oth f v)) hLn
  obtain ⟨hev, hex⟩ := (hLm e).1 he
  set x := G.oth e v with hx
  have hxe : G.inc e x := inc_oth hev
  have hxv : x ≠ v := oth_ne hev
  obtain ⟨c, hc⟩ := hC e
  have hadj : D + 2 ≤ (G.deg x : ℚ) + G.deg v := by
    rw [hDdef]; exact_mod_cast hC.adj hN hxe hev hxv
  have hMx := Ms_in hc hxe
  have le1 : ∀ f ∈ L, G.tt K v (G.oth f v) ≤ 1 := by
    intro f hf
    obtain ⟨h1, h2⟩ := (hLm f).1 hf
    exact tt_le_one hN hD hC hpos h1 (inc_oth h1) (oth_ne h1).symm hv h2
  by_cases hcase : ∃ f ∈ L, ∃ d ∈ G.Ms c x, c f = some d
  swap
  · push Not at hcase
    -- the edges with a colour missing at `x` go to high vertices
    have h1 : (G.Ms c x).card ≤ (G.Ev v \ L).card := by
      refine col_le hc.pr _ _ fun d hd => ?_
      obtain ⟨f, h1, h2⟩ := not_miss.1 fun h => noboth hN hc hxe hev hxv (mem_Ms.1 hd) h
      exact ⟨f, Finset.mem_sdiff.2 ⟨mem_Ev.2 h1, fun h => hcase f h d hd h2⟩, h2⟩
    have h2 : (G.Ev v \ L).card + L.card = (G.Ev v).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have h3 : (L.card : ℚ) ≤ G.deg v + G.deg x - (D + 1) := by
      have h4 : L.card + (Fintype.card K + 1) ≤ G.deg v + G.deg x := by
        change _ = G.deg v at h2
        omega
      have h5 : (L.card : ℚ) + (D + 1) ≤ G.deg v + G.deg x := by rw [hDdef]; exact_mod_cast h4
      linarith
    by_cases hxs : G.Sm K x
    · have h4 := Finset.sum_le_card_nsmul L _ 1 le1
      rw [nsmul_eq_mul, mul_one] at h4
      have h5 := Sm_q.1 hxs
      linarith
    · have hxs' : (D + 1) / 3 ≤ G.deg x := not_lt.1 (mt Sm_q.2 hxs)
      have h4 : ∀ f ∈ L, G.tt K v (G.oth f v) ≤
          (G.deg v - 2 * (D + 1) / 3) / (G.deg v + G.deg x - (D + 1)) := by
        intro f hf
        obtain ⟨h5, h6⟩ := (hLm f).1 hf
        have h7 : (G.deg x : ℚ) ≤ G.deg (G.oth f v) := by exact_mod_cast hmin f hf
        have h8 : ¬ G.Sm K (G.oth f v) := by rw [Sm_q, not_lt]; linarith
        refine (tt_le_rr hN hD hC hpos h5 (inc_oth h5) (oth_ne h5).symm hv h6 h8).trans ?_
        exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
      have h5 := Finset.sum_le_card_nsmul L _ _ h4
      rw [nsmul_eq_mul] at h5
      refine h5.trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by linarith), mul_comm]
      exact mul_le_mul_of_nonneg_left h3 (by linarith)
  · obtain ⟨f, hf, d, hd, hfd⟩ := hcase
    obtain ⟨hfv, hfl⟩ := (hLm f).1 hf
    rw [mem_Ms] at hd
    set w := G.oth f v with hw
    have hwf : G.inc f w := inc_oth hfv
    have hwv : w ≠ v := oth_ne hfv
    have hwx : w ≠ x := by rintro h; exact hd f (h ▸ hwf) hfd
    have hwe : ¬ G.inc e w := fun h => (two hxe hev hxv h).elim hwx hwv
    have hMw := Ms_out hc hwe
    have hdis : Disjoint (G.Ms c x) (G.Ms c w) := Finset.disjoint_left.2 fun a h1 h2 =>
      fan3b hN hD hc hxe hev hxv hfv hwf hwv.symm hfd hd (mem_Ms.1 h1) (mem_Ms.1 h2)
    let A := (G.Ev v).filter fun g => g ≠ e ∧ ∃ a ∈ G.Ms c x ∪ G.Ms c w, c g = some a
    have hA : (G.Ms c x ∪ G.Ms c w).card ≤ A.card := by
      refine col_le hc.pr _ _ fun a ha => ?_
      have : ¬ G.miss c v a := by
        intro h
        rcases Finset.mem_union.1 ha with h1 | h1
        · exact noboth hN hc hxe hev hxv (mem_Ms.1 h1) h
        · exact fan3a hN hc hxe hev hxv hfv hwf hwv.symm hfd hd h (mem_Ms.1 h1)
      obtain ⟨g, h1, h2⟩ := not_miss.1 this
      exact ⟨g, Finset.mem_filter.2 ⟨mem_Ev.2 h1, ne_hole hc h2, a, ha, h2⟩, h2⟩
    rw [Finset.card_union_of_disjoint hdis] at hA
    have heA : e ∉ A := fun h => (Finset.mem_filter.1 h).2.1 rfl
    have hAE : insert e A ⊆ G.Ev v := by
      intro g hg
      rcases Finset.mem_insert.1 hg with rfl | hg
      · exact mem_Ev.2 hev
      · exact (Finset.mem_filter.1 hg).1
    have hA2 := Finset.card_insert_of_notMem heA
    have hA3 := Finset.card_sdiff_add_card_eq_card hAE
    change _ = G.deg v at hA3
    have hDv := hD v
    have hDx := hD x
    have hDw := hD w
    have hxs : ¬ G.Sm K x := by unfold Sm Lo at *; omega
    have hws : ¬ G.Sm K w := by unfold Sm Lo at *; omega
    -- the edges of `A` lead to `x`, `w` or high vertices
    have hAh : ∀ g ∈ insert e A, g ∈ L → G.oth g v = x ∨ G.oth g v = w := by
      intro g hg hgL
      by_contra hcon
      push Not at hcon
      rcases Finset.mem_insert.1 hg with rfl | hg
      · exact hcon.1 rfl
      obtain ⟨h1, h2, a, h3, h4⟩ := Finset.mem_filter.1 hg
      rw [mem_Ev] at h1
      have h3' : G.miss c x a ∨ G.miss c w a := by
        rcases Finset.mem_union.1 h3 with h3 | h3
        · exact Or.inl (mem_Ms.1 h3)
        · exact Or.inr (mem_Ms.1 h3)
      have h5 := fun b (hb : G.miss c (G.oth g v) b) =>
        fan4 hN hD hc hxe hev hxv hfv hwf hwv.symm hfd hd h1 (inc_oth h1) (oth_ne h1).symm h4 h3'
          hcon.2.symm hcon.1.symm hb
      have hd1 : Disjoint (G.Ms c x ∪ G.Ms c w) (G.Ms c v) := Finset.disjoint_left.2 fun b hb hb' => by
        rcases Finset.mem_union.1 hb with hb | hb
        · exact noboth hN hc hxe hev hxv (mem_Ms.1 hb) (mem_Ms.1 hb')
        · exact fan3a hN hc hxe hev hxv hfv hwf hwv.symm hfd hd (mem_Ms.1 hb') (mem_Ms.1 hb)
      have hd2 : Disjoint (G.Ms c x ∪ G.Ms c w ∪ G.Ms c v) (G.Ms c (G.oth g v)) :=
        Finset.disjoint_left.2 fun b hb hb' => by
          obtain ⟨k1, k2, k3⟩ := h5 b (mem_Ms.1 hb')
          rcases Finset.mem_union.1 hb with hb | hb
          · rcases Finset.mem_union.1 hb with hb | hb
            · exact k1 (mem_Ms.1 hb)
            · exact k3 (mem_Ms.1 hb)
          · exact k2 (mem_Ms.1 hb)
      have h6 := Finset.card_le_univ (G.Ms c x ∪ G.Ms c w ∪ G.Ms c v ∪ G.Ms c (G.oth g v))
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_union_of_disjoint hdis] at h6
      have h7 := Ms_in hc hev
      have h8 := Ms_ge hc (G.oth g v)
      have h9 := ((hLm g).1 hgL).2
      unfold Lo at *; omega
    -- split the sum
    have sub : ∀ y, G.Lo K y → ¬ G.Sm K y →
        ∑ g ∈ L.filter fun g => G.oth g v = y, G.tt K v (G.oth g v)
          ≤ 2 * (D + 1) / 3 - G.deg y := by
      intro y hy hys
      rw [← recv hN hD hC hpos hy hys]
      have h1 : ∑ g ∈ L.filter fun g => G.oth g v = y, G.tt K v (G.oth g v)
          = ∑ g ∈ L.filter fun g => G.oth g v = y, G.tt K (G.oth g y) y := by
        refine Finset.sum_congr rfl fun g hg => ?_
        obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hg
        obtain ⟨h4, -⟩ := (hLm g).1 h2
        rw [← h3, oth_oth h4]
      rw [h1]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro g hg
        obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hg
        obtain ⟨h4, -⟩ := (hLm g).1 h2
        refine Finset.mem_filter.2 ⟨mem_Ev.2 (h3 ▸ inc_oth h4), ?_⟩
        rw [← h3, oth_oth h4]; exact hv
      · intro g hg _
        obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hg
        rw [mem_Ev] at h2
        exact tt_nonneg hN hD hC hpos (inc_oth h2) h2 (oth_ne h2) h3 hy
    have s1 := sub x hex hxs
    have s2 := sub w hfl hws
    have h1 : ∑ g ∈ L, G.tt K v (G.oth g v)
        = ∑ g ∈ L.filter fun g => G.oth g v = x, G.tt K v (G.oth g v)
        + (∑ g ∈ L.filter fun g => G.oth g v = w, G.tt K v (G.oth g v)
        + ∑ g ∈ L.filter fun g => ¬ (G.oth g v = x ∨ G.oth g v = w), G.tt K v (G.oth g v)) := by
      rw [← Finset.sum_filter_add_sum_filter_not L fun g => G.oth g v = x]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not (L.filter fun g => ¬ G.oth g v = x)
        fun g => G.oth g v = w]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext g
        simp only [Finset.mem_filter]
        constructor
        · exact fun h => ⟨h.1.1, h.2⟩
        · exact fun h => ⟨⟨h.1, fun h' => hwx (h.2.symm.trans h')⟩, h.2⟩
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext g
        simp only [Finset.mem_filter, not_or, and_assoc]
    have h2 := Finset.sum_le_card_nsmul (L.filter fun g => ¬ (G.oth g v = x ∨ G.oth g v = w))
      (fun g => G.tt K v (G.oth g v)) 1 (fun g hg => le1 g (Finset.mem_filter.1 hg).1)
    rw [nsmul_eq_mul, mul_one] at h2
    have h3 : (L.filter fun g => ¬ (G.oth g v = x ∨ G.oth g v = w)).card
        ≤ (G.Ev v \ insert e A).card := by
      refine Finset.card_le_card fun g hg => ?_
      obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hg
      exact Finset.mem_sdiff.2 ⟨mem_Ev.2 ((hLm g).1 h4).1, fun h => h5 (hAh g h h4)⟩
    have h4 : (L.filter fun g => ¬ (G.oth g v = x ∨ G.oth g v = w)).card
        + (2 * Fintype.card K + 2) ≤ G.deg v + G.deg x + G.deg w := by omega
    have h5 : ((L.filter fun g => ¬ (G.oth g v = x ∨ G.oth g v = w)).card : ℚ) + (2 * D + 2)
        ≤ G.deg v + G.deg x + G.deg w := by rw [hDdef]; exact_mod_cast h4
    rw [h1]
    linarith

end MG

namespace MG

variable {V E K : Type} {G : MG V E}
variable [Fintype V] [Fintype E] [Fintype K]

variable (G K) in
/-- what remains at a high vertex after the first round -/
noncomputable def ex (v : V) : ℚ :=
  G.deg v - 2 * ((Fintype.card K : ℚ) + 1) / 3
    - ∑ f ∈ (G.Ev v).filter fun f => G.Lo K (G.oth f v), G.tt K v (G.oth f v)

variable (G K) in
/-- what a high vertex sends along each edge to a high vertex in the second round -/
noncomputable def gg (v : V) : ℚ := G.ex K v / G.ns (G.Lo K) v

theorem ex_nonneg (hN : G.NC K) (hD : G.Dg K) (hC : G.Cr K) (hpos : ∀ v, 0 < G.deg v) {v : V}
    (hv : ¬ G.Lo K v) : 0 ≤ G.ex K v := by
  have := claim2 hN hD hC hpos hv
  unfold ex; linarith

theorem ex_ge (hN : G.NC K) (hD : G.Dg K) (hC : G.Cr K) (hpos : ∀ v, 0 < G.deg v) {v : V}
    (hv : ¬ G.Lo K v) :
    (G.ns (G.Lo K) v : ℚ) - 2 * ((Fintype.card K : ℚ) + 1) / 3 ≤ G.ex K v := by
  have h1 := Finset.sum_le_card_nsmul ((G.Ev v).filter fun f => G.Lo K (G.oth f v))
    (fun f => G.tt K v (G.oth f v)) 1 (fun f hf => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hf
      rw [mem_Ev] at h1
      exact tt_le_one hN hD hC hpos h1 (inc_oth h1) (oth_ne h1).symm hv h2)
  rw [nsmul_eq_mul, mul_one] at h1
  have h2 : ((G.Ev v).filter fun f => G.Lo K (G.oth f v)).card + G.ns (G.Lo K) v = G.deg v := by
    have h3 := Finset.card_filter_add_card_filter_not (s := G.Ev v)
      (fun f => G.Lo K (G.oth f v))
    have h4 : ((G.Ev v).filter fun f => ¬ G.Lo K (G.oth f v)) =
        Finset.univ.filter fun f => G.inc f v ∧ ¬ G.Lo K (G.oth f v) := by
      ext f; simp [Ev]
    rw [h4] at h3; exact h3
  have h3 : (((G.Ev v).filter fun f => G.Lo K (G.oth f v)).card : ℚ) + G.ns (G.Lo K) v
      = G.deg v := by exact_mod_cast h2
  unfold ex; linarith

theorem mu_nbr {x u v : V} (hux : u ≠ x) (hvx : v ≠ x) (huv : u ≠ v) :
    G.mu x u + G.mu x v + (G.nbr x).card ≤ G.deg x + 2 := by
  let F1 := (G.Ev x).filter fun f => G.inc f u
  let F2 := (G.Ev x).filter fun f => G.inc f v
  have e1 : F1.card = G.mu x u := by
    unfold mu; congr 1; ext f; simp [F1, Ev]
  have e2 : F2.card = G.mu x v := by
    unfold mu; congr 1; ext f; simp [F2, Ev]
  have hd : Disjoint F1 F2 := Finset.disjoint_left.2 fun f h1 h2 => by
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
    obtain ⟨-, h5⟩ := Finset.mem_filter.1 h2
    rw [mem_Ev] at h3
    rcases two h3 h4 hux.symm h5 with h | h
    · exact hvx h
    · exact huv h.symm
  have hsub : F1 ∪ F2 ⊆ G.Ev x :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h1 : (G.nbr x \ {u, v}).card ≤ (G.Ev x \ (F1 ∪ F2)).card := by
    refine (Finset.card_le_card (t := (G.Ev x \ (F1 ∪ F2)).image fun f => G.oth f x) ?_).trans
      Finset.card_image_le
    intro y hy
    simp only [Finset.mem_sdiff, nbr, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    obtain ⟨⟨f, hf, rfl⟩, h2, h3⟩ := hy
    refine Finset.mem_image.2 ⟨f, Finset.mem_sdiff.2 ⟨mem_Ev.2 hf, fun h => ?_⟩, rfl⟩
    rcases Finset.mem_union.1 h with h | h
    · exact h2 (oth_eq hf (Finset.mem_filter.1 h).2 hux)
    · exact h3 (oth_eq hf (Finset.mem_filter.1 h).2 hvx)
  have h2 := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_union_of_disjoint hd, e1, e2] at h2
  have h3 := Finset.le_card_sdiff {u, v} (G.nbr x)
  rw [Finset.card_pair huv] at h3
  change _ = G.deg x at h2
  omega

theorem Ed_uniq (hD : G.Dg K) {x x' : V} {f : E} (hs : G.Sm K x) (hs' : G.Sm K x') (h : G.Ed K x f)
    (h' : G.Ed K x' f) : x = x' := by
  by_contra hne
  have key : ∀ v, ¬ G.Lo K v → G.ns (G.Sm K) v + G.mu x v + G.mu x' v ≤ Fintype.card K := by
    intro v hv
    refine le_trans ?_ (hD v)
    have nx : x ≠ v := by rintro rfl; exact hv (Sm_Lo _ hs)
    have nx' : x' ≠ v := by rintro rfl; exact hv (Sm_Lo _ hs')
    have d1 : Disjoint (Finset.univ.filter fun f => G.inc f v ∧ ¬ G.Sm K (G.oth f v))
        (Finset.univ.filter fun f => G.inc f x ∧ G.inc f v) :=
      Finset.disjoint_left.2 fun f h1 h2 => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h1.2 (by rw [oth_eq h1.1 h2.1 nx]; exact hs)
    have d2 : Disjoint ((Finset.univ.filter fun f => G.inc f v ∧ ¬ G.Sm K (G.oth f v)) ∪
        (Finset.univ.filter fun f => G.inc f x ∧ G.inc f v))
        (Finset.univ.filter fun f => G.inc f x' ∧ G.inc f v) :=
      Finset.disjoint_left.2 fun f h1 h2 => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at h1 h2
        have h3 := oth_eq h2.2 h2.1 nx'
        rcases h1 with h1 | h1
        · exact h1.2 (by rw [h3]; exact hs')
        · exact hne ((oth_eq h1.2 h1.1 nx).symm.trans h3)
    unfold ns mu
    rw [← Finset.card_union_of_disjoint d1, ← Finset.card_union_of_disjoint d2]
    refine Finset.card_le_card fun f hf => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hf ⊢
    rcases hf with (hf | hf) | hf
    · exact hf.1
    · exact hf.2
    · exact hf.2
  have h1 := key _ h.1
  have h2 := key _ h.2.1
  have h3 := h.2.2.1
  have h4 := h'.2.2.1
  omega

/-- the charge that an edge of Lemma 2.4 brings to `x` -/
theorem gg_ge (hN : G.NC K) (hD : G.Dg K) (hC : G.Cr K) (hpos : ∀ v, 0 < G.deg v) {v : V} {A : ℚ}
    (hv : ¬ G.Lo K v) (hA : 0 < A) (hAv : A ≤ G.ns (G.Lo K) v) :
    1 - 2 * ((Fintype.card K : ℚ) + 1) / 3 / A + 2 * (G.ns (G.Lo K) v - A) / (3 * A)
      ≤ G.gg K v := by
  have h1 := ex_ge hN hD hC hpos hv
  have h2 : (G.ns (G.Lo K) v : ℚ) ≤ Fintype.card K := by
    have : G.ns (G.Lo K) v ≤ Fintype.card K := by
      refine le_trans (Finset.card_le_card fun f hf => ?_) (hD v)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      exact hf.1
    exact_mod_cast this
  set D : ℚ := (Fintype.card K : ℚ)
  set n : ℚ := (G.ns (G.Lo K) v : ℚ)
  have hn : 0 < n := by linarith
  have h3 : (n - 2 * (D + 1) / 3) / n ≤ G.gg K v := div_le_div_of_nonneg_right h1 hn.le
  refine le_trans ?_ h3
  have h4 : (n - 2 * (D + 1) / 3) / n - (1 - 2 * (D + 1) / 3 / A + 2 * (n - A) / (3 * A))
      = 2 * (n - A) * (D + 1 - n) / (3 * A * n) := by field_simp; ring
  have h5 : 0 ≤ 2 * (n - A) * (D + 1 - n) / (3 * A * n) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  linarith

theorem nbr_two (hN : G.NC K) (hD : G.Dg K) (hC : G.Cr K) (hpos : ∀ v, 0 < G.deg v) (x : V) :
    2 ≤ (G.nbr x).card := by
  obtain ⟨e, he⟩ := Finset.card_pos.1 (hpos x)
  have he : G.inc e x := by simpa using he
  obtain ⟨c, hc⟩ := hC e
  have hxu := (oth_ne he).symm
  obtain ⟨θ, hθ⟩ := ex_miss hD hc (inc_oth he)
  obtain ⟨e1, h1, h2⟩ := not_miss.1 fun h' => noboth hN hc he (inc_oth he) hxu h' hθ
  have h3 : G.oth e x ≠ G.oth e1 x := fun h => hθ e1 (h ▸ inc_oth h1) h2
  rw [← Finset.card_pair h3]
  refine Finset.card_le_card fun y hy => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  simp only [nbr, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hy with rfl | rfl
  · exact ⟨e, he, rfl⟩
  · exact ⟨e1, h1, rfl⟩

/-- the second round gives enough charge to each small vertex -/
theorem round2 (hN : G.NC K) (hD : G.Dg K) (hC : G.Cr K) (hpos : ∀ v, 0 < G.deg v) {x : V}
    (hs : G.Sm K x) : ∃ F : Finset E, (∀ f ∈ F, G.Ed K x f) ∧
      2 * (((Fintype.card K : ℚ) + 1) / 3 - G.deg x) ≤ ∑ f ∈ F, (G.gg K (G.p f) + G.gg K (G.q f)) := by
  obtain ⟨e, he⟩ := Finset.card_pos.1 (hpos x)
  have he : G.inc e x := by simpa using he
  obtain ⟨c, hc⟩ := hC e
  obtain ⟨F, hF, hF'⟩ := l24 hN hD hs hc he
  refine ⟨F, hF', ?_⟩
  have hs' := Sm_q.1 hs
  have hn2 := nbr_two hN hD hC hpos x
  have hnd : (G.nbr x).card ≤ G.deg x := nbr_le x
  have hn2' : (2 : ℚ) ≤ (G.nbr x).card := by exact_mod_cast hn2
  have hnd' : ((G.nbr x).card : ℚ) ≤ G.deg x := by exact_mod_cast hnd
  have hFq : (Fintype.card K : ℚ) + 3 ≤ F.card + G.deg x + (G.nbr x).card := by exact_mod_cast hF
  have hmu : ∀ f ∈ F, ((G.mu x (G.p f) : ℚ) + G.mu x (G.q f) + (G.nbr x).card) ≤ G.deg x + 2 := by
    intro f hf
    have h1 := hF' f hf
    have : G.mu x (G.p f) + G.mu x (G.q f) + (G.nbr x).card ≤ G.deg x + 2 :=
      mu_nbr (by intro h; exact h1.1 (h ▸ Sm_Lo _ hs)) (by intro h; exact h1.2.1 (h ▸ Sm_Lo _ hs))
        (G.ne f)
    exact_mod_cast this
  have hEd : ∀ f ∈ F, ((Fintype.card K : ℚ) + 1 ≤ G.ns (G.Lo K) (G.p f) + G.deg x) ∧
      ((Fintype.card K : ℚ) + 1 ≤ G.ns (G.Lo K) (G.q f) + G.deg x) ∧
      (2 * (Fintype.card K : ℚ) + 2 ≤ G.ns (G.Lo K) (G.p f) + G.ns (G.Lo K) (G.q f) + G.deg x
        + G.mu x (G.p f) + G.mu x (G.q f)) := by
    intro f hf
    obtain ⟨-, -, -, h1, h2, h3⟩ := hF' f hf
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩
  set D : ℚ := (Fintype.card K : ℚ)
  set d : ℚ := (G.deg x : ℚ)
  set n : ℚ := ((G.nbr x).card : ℚ)
  set A : ℚ := D + 1 - d with hA
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hApos : 0 < A := by linarith
  have h1 : ∀ f ∈ F, (2 * ((D + 1) - 3 * d) + 2 * (n - 2)) / (3 * A)
      ≤ G.gg K (G.p f) + G.gg K (G.q f) := by
    intro f hf
    obtain ⟨h2, h3, h4⟩ := hEd f hf
    have h5 := hmu f hf
    have h6 := gg_ge hN hD hC hpos (hF' f hf).1 hApos (by linarith)
    have h7 := gg_ge hN hD hC hpos (hF' f hf).2.1 hApos (by linarith)
    have h8 : (2 * ((D + 1) - 3 * d) + 2 * (n - 2)) / (3 * A) ≤
        (1 - 2 * (D + 1) / 3 / A + 2 * (G.ns (G.Lo K) (G.p f) - A) / (3 * A))
        + (1 - 2 * (D + 1) / 3 / A + 2 * (G.ns (G.Lo K) (G.q f) - A) / (3 * A)) := by
      have h9 : (1 - 2 * (D + 1) / 3 / A + 2 * (G.ns (G.Lo K) (G.p f) - A) / (3 * A))
        + (1 - 2 * (D + 1) / 3 / A + 2 * (G.ns (G.Lo K) (G.q f) - A) / (3 * A))
        = (6 * A - 4 * (D + 1) + 2 * (G.ns (G.Lo K) (G.p f) + G.ns (G.Lo K) (G.q f) - 2 * A))
          / (3 * A) := by field_simp; ring
      rw [h9]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have h2 := Finset.card_nsmul_le_sum F _ _ h1
  rw [nsmul_eq_mul] at h2
  refine le_trans ?_ h2
  have h3 : 0 ≤ (2 * ((D + 1) - 3 * d) + 2 * (n - 2)) / (3 * A) :=
    div_nonneg (by linarith) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show A + 2 - n ≤ F.card by linarith) h3)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have h4 : 0 ≤ (n - 2) * (2 * d - (n - 2)) := mul_nonneg (by linarith) (by linarith)
  have h5 : (A + 2 - n) * (2 * ((D + 1) - 3 * d) + 2 * (n - 2))
      - 2 * ((D + 1) / 3 - d) * (3 * A) = 2 * ((n - 2) * (2 * d - (n - 2))) := by rw [hA]; ring
  linarith

/-- Theorem 1.1 of the paper. -/
theorem avg (hN : G.NC K) (hD : G.Dg K) (hC : G.Cr K) (hpos : ∀ v, 0 < G.deg v) :
    (2 * Fintype.card K + 2) * Fintype.card V ≤ 6 * Fintype.card E := by
  -- small vertices have only high neighbours
  have smhi : ∀ x f, G.Sm K x → G.inc f x → ¬ G.Lo K (G.oth f x) := by
    intro x f hs hf
    have h1 := hC.adj hN hf (inc_oth hf) (oth_ne hf).symm
    unfold Sm Lo at *; omega
  let F : V → V → ℚ := fun v u => if ¬ G.Lo K v ∧ G.Lo K u then G.tt K v u else 0
  have hflip := flip (G := G) F
  -- the charge after the first round
  have h1 : ∀ v, (G.deg v : ℚ) - 2 * ((Fintype.card K : ℚ) + 1) / 3
      = (if G.Lo K v then 0 else G.ex K v)
        + (if G.Sm K v then 2 * ((G.deg v : ℚ) - ((Fintype.card K : ℚ) + 1) / 3) else 0)
        + ∑ f ∈ G.Ev v, F v (G.oth f v) - ∑ f ∈ G.Ev v, F (G.oth f v) v := by
    intro v
    by_cases hv : G.Lo K v
    · have e1 : ∑ f ∈ G.Ev v, F v (G.oth f v) = 0 :=
        Finset.sum_eq_zero fun f _ => if_neg fun h => h.1 hv
      have e2 : ∑ f ∈ G.Ev v, F (G.oth f v) v
          = ∑ f ∈ (G.Ev v).filter fun f => ¬ G.Lo K (G.oth f v), G.tt K (G.oth f v) v := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun f _ => ?_
        simp only [F, hv, and_true]
      rw [e1, e2, if_pos hv]
      by_cases hs : G.Sm K v
      · have e3 : ∑ f ∈ (G.Ev v).filter fun f => ¬ G.Lo K (G.oth f v), G.tt K (G.oth f v) v
            = G.deg v := by
          rw [Finset.filter_true_of_mem fun f hf => smhi v f hs (mem_Ev.1 hf)]
          simp only [tt, if_pos hs, Finset.sum_const, nsmul_eq_mul, mul_one]
          rfl
        rw [e3, if_pos hs]; ring
      · rw [recv hN hD hC hpos hv hs, if_neg hs]; ring
    · have hs : ¬ G.Sm K v := fun h => hv (Sm_Lo _ h)
      have e1 : ∑ f ∈ G.Ev v, F v (G.oth f v)
          = ∑ f ∈ (G.Ev v).filter fun f => G.Lo K (G.oth f v), G.tt K v (G.oth f v) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun f _ => ?_
        simp only [F, hv, not_false_eq_true, true_and]
      have e2 : ∑ f ∈ G.Ev v, F (G.oth f v) v = 0 :=
        Finset.sum_eq_zero fun f _ => if_neg fun h => hv h.2
      rw [e1, e2, if_neg hv, if_neg hs, ex]; ring
  have h2 : ∑ v, ((G.deg v : ℚ) - 2 * ((Fintype.card K : ℚ) + 1) / 3)
      = ∑ v, (if G.Lo K v then 0 else G.ex K v)
        + ∑ v, (if G.Sm K v then 2 * ((G.deg v : ℚ) - ((Fintype.card K : ℚ) + 1) / 3) else 0) := by
    rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, hflip]
    ring
  -- the second round
  let g : V → E → ℚ := fun v f =>
    if ¬ G.Lo K v ∧ ¬ G.Lo K (G.oth f v) then G.gg K v else 0
  have ggn : ∀ v, ¬ G.Lo K v → 0 ≤ G.gg K v := fun v hv =>
    div_nonneg (ex_nonneg hN hD hC hpos hv) (Nat.cast_nonneg _)
  have h3 : ∑ v, ∑ f ∈ G.Ev v, g v f ≤ ∑ v, (if G.Lo K v then 0 else G.ex K v) := by
    refine Finset.sum_le_sum fun v _ => ?_
    split_ifs with hv
    · exact (Finset.sum_eq_zero fun f _ => if_neg fun h => h.1 hv).le
    · have e1 : ∑ f ∈ G.Ev v, g v f = G.ns (G.Lo K) v * G.gg K v := by
        simp only [g, hv, not_false_eq_true, true_and]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 2
        unfold ns
        congr 1
        ext f; simp [Ev]
      rw [e1, gg]
      by_cases h0 : (G.ns (G.Lo K) v : ℚ) = 0
      · rw [h0]; simpa using ex_nonneg hN hD hC hpos hv
      · rw [mul_div_cancel₀ _ h0]
  rw [sum_inc] at h3
  have hr := fun x (hs : G.Sm K x) => round2 hN hD hC hpos hs
  choose! R hR1 hR2 using hr
  have h4 : ∑ x, (if G.Sm K x then 2 * (((Fintype.card K : ℚ) + 1) / 3 - G.deg x) else 0)
      ≤ ∑ f, (g (G.p f) f + g (G.q f) f) := by
    have e1 : ∀ x, (if G.Sm K x then 2 * (((Fintype.card K : ℚ) + 1) / 3 - G.deg x) else 0)
        ≤ ∑ f, if G.Sm K x ∧ f ∈ R x then G.gg K (G.p f) + G.gg K (G.q f) else 0 := by
      intro x
      split_ifs with hs
      · refine (hR2 x hs).trans (le_of_eq ?_)
        simp only [hs, true_and]
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext f; simp) fun _ _ => rfl
      · simp [hs]
    refine (Finset.sum_le_sum fun x _ => e1 x).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun f _ => ?_
    have gn : 0 ≤ g (G.p f) f + g (G.q f) f := by
      refine add_nonneg ?_ ?_ <;> simp only [g] <;> split_ifs with h
      · exact ggn _ h.1
      · exact le_rfl
      · exact ggn _ h.1
      · exact le_rfl
    by_cases hx : ∃ x, G.Sm K x ∧ f ∈ R x
    · obtain ⟨x, hs, hf⟩ := hx
      have hEd := hR1 x hs f hf
      rw [Finset.sum_eq_single x]
      · rw [if_pos ⟨hs, hf⟩]
        simp only [g, oth_p, oth_q]
        rw [if_pos ⟨hEd.1, hEd.2.1⟩, if_pos ⟨hEd.2.1, hEd.1⟩]
      · intro x' _ hne
        exact if_neg fun h => hne (Ed_uniq hD h.1 hs (hR1 x' h.1 f h.2) hEd)
      · simp
    · push Not at hx
      rw [Finset.sum_eq_zero fun x _ => if_neg fun h => hx x h.1 h.2]
      exact gn
  have h5 : ∑ v, (if G.Sm K v then 2 * ((G.deg v : ℚ) - ((Fintype.card K : ℚ) + 1) / 3) else 0)
      = - ∑ x, (if G.Sm K x then 2 * (((Fintype.card K : ℚ) + 1) / 3 - G.deg x) else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_sub_distrib, sum_deg, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, h5] at h2
  have h6 : (2 * (Fintype.card K : ℚ) + 2) * Fintype.card V ≤ 6 * Fintype.card E := by linarith
  exact_mod_cast h6

end MG

end Main

/-! ### The registered statement -/

open OMA.S_arxiv_2606_12271 in
theorem MG.registered : type_of% @OMA.S_arxiv_2606_12271.main := by
  classical
  intro n m ends hne hD2 hcrit
  obtain ⟨-, hno, hsub⟩ := hcrit
  let G : MG (Fin n) (Fin m) := ⟨fun f => (ends f).1, fun f => (ends f).2, hne⟩
  have hinc : ∀ f v, G.inc f v ↔ Incident ends f v := fun f v => Iff.rfl
  -- a proper partial colouring that is total on `s` gives a colouring in the registered sense
  have toCol : ∀ (s : Finset (Fin m)) (c : Fin m → Option (Fin (maxDegree ends))), G.Pr c →
      (∀ f ∈ s, c f ≠ none) → Colorable ends s (maxDegree ends) := by
    intro s c hc hs
    have h1 : ∀ e : {e : Fin m // e ∈ s}, ∃ a, c e.1 = some a := fun e =>
      Option.ne_none_iff_exists'.1 (hs e.1 e.2)
    choose k hk using h1
    refine ⟨k, fun e f v hef he hf hkk => hef (Subtype.ext ?_)⟩
    exact hc e.1 f.1 v _ (hk e) (hkk ▸ hk f) ((hinc _ _).2 he) ((hinc _ _).2 hf)
  have hN : G.NC (Fin (maxDegree ends)) := by
    intro c hc
    by_contra hcon
    push Not at hcon
    exact hno (toCol _ c hc fun f _ => hcon f)
  have hC : G.Cr (Fin (maxDegree ends)) := by
    intro e
    obtain ⟨k, hk⟩ := hsub Finset.univ (Finset.univ.erase e) (by simp)
      (Or.inr fun h => Finset.notMem_erase e _ (h.symm.subset (Finset.mem_univ e)))
    refine ⟨fun f => if h : f ∈ Finset.univ.erase e then some (k ⟨f, h⟩) else none, ?_, ?_⟩
    · intro f g v a hf hg hfv hgv
      beta_reduce at hf hg
      by_contra hfg
      by_cases h1 : f ∈ Finset.univ.erase e
      · by_cases h2 : g ∈ Finset.univ.erase e
        · rw [dif_pos h1] at hf
          rw [dif_pos h2] at hg
          exact hk ⟨f, h1⟩ ⟨g, h2⟩ v (fun h => hfg (congrArg Subtype.val h)) hfv hgv
            ((Option.some.inj hf).trans (Option.some.inj hg).symm)
        · rw [dif_neg h2] at hg; simp at hg
      · rw [dif_neg h1] at hf; simp at hf
    · intro f
      by_cases h : f = e <;> simp [h]
  have hD : G.Dg (Fin (maxDegree ends)) := by
    intro v
    rw [Fintype.card_fin]
    unfold maxDegree MG.deg
    refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun v =>
      ((Finset.univ : Finset (Fin m)).filter fun e => Incident ends e v).card) (Finset.mem_univ v))
    refine congrArg Finset.card ?_
    ext f
    simp [hinc]
  have hpos : ∀ v, 0 < G.deg v := by
    intro v
    by_contra h0
    have h1 : ∀ f, ¬ G.inc f v := by
      intro f hf
      exact h0 (Finset.card_pos.2 ⟨f, by simpa using hf⟩)
    refine hno (hsub (Finset.univ.erase v) Finset.univ (fun e _ => ?_)
      (Or.inl fun h => Finset.notMem_erase v _ (h.symm.subset (Finset.mem_univ v))))
    exact ⟨Finset.mem_erase.2 ⟨fun h => h1 e (Or.inl h), Finset.mem_univ _⟩,
      Finset.mem_erase.2 ⟨fun h => h1 e (Or.inr h), Finset.mem_univ _⟩⟩
  have := MG.avg hN hD hC hpos
  simpa only [Fintype.card_fin] using this

theorem OMA.solution : OMA.R_arxiv_2606_12271_R1.H2 :=
  fun n m ends hl hd hc _ _ _ => MG.registered n m ends hl (by omega) hc
