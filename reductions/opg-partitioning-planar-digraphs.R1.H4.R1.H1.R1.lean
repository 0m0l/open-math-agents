import OMAReductions.R_opg_partitioning_planar_digraphs_R1_H4_R1
import Mathlib

/-!
# Moving a missing color around a transitive triangle

Take a smallest vertex set without an acyclic two-coloring. Leave its
vertex x uncolored. In a transitive triangle x → y → z with x → z,
suppose that x has no further successor and z no further predecessor.
The colors on y and z differ. Move the hole directly to y, or move
it via z to y. The two resulting colorings agree off the triangle
but exchange the colors on x and z. Both colors must occur on both
sides of the hole in each coloring. Consequently y has two external
successors and two external predecessors.
-/

namespace OMA.R_opg_partitioning_planar_digraphs_R1_H4_R1_H1_R1

open OMA.S_opg_partitioning_planar_digraphs
open scoped Classical

/-- The planar density step. Minimum semidegree two gives at least
twice as many edges as vertices, so an undirected triangle is needed.
With directed triangles excluded it is transitive. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V),
    IsOriented G → IsPlanar (SimpleGraph.fromRel G.Adj) →
    (∀ u v w, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj w u)) →
    ∀ S : Set V, S.Nonempty →
    (∀ v ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) →
    (∀ v ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj a v ∧ G.Adj b v) →
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z

/-- The remaining triangle configurations. Whenever the source and
sink are saturated on their respective sides, the middle must have
at least three neighbors in each direction. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V),
    IsOriented G → IsPlanar (SimpleGraph.fromRel G.Adj) →
    (∀ u v w, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj w u)) →
    ∀ S : Set V,
    (∀ v ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) →
    (∀ v ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj a v ∧ G.Adj b v) →
    (∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj y z → G.Adj x z →
      (∀ w ∈ S, G.Adj x w → w = y ∨ w = z) →
      (∀ w ∈ S, G.Adj w z → w = x ∨ w = y) →
      (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ G.Adj y a ∧ G.Adj y b) ∧
      (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ G.Adj a y ∧ G.Adj b y)) →
    ∃ c : V → Fin 2, ∀ i, IsAcyclicOn G {w | w ∈ S ∧ c w = i}

variable {V : Type} {G : Digraph V} {S T : Set V} {v : V}
  {c d : V → Fin 2}

/-- Every vertex on a closed walk is both a source and a target
of a step. This allows a restriction on either end of each arc. -/
lemma prune {r : V → V → Prop} {p : V → Prop}
    (side : (∀ a b, r a b → p a) ∨ (∀ a b, r a b → p b))
    (cy : Relation.TransGen r v v) :
    p v ∧ Relation.TransGen (fun a b => p a ∧ p b ∧ r a b) v v := by
  have aux : ∀ a b, Relation.TransGen r a b →
      ((∀ x y, r x y → p x) → p a) ∧ ((∀ x y, r x y → p y) → p b) ∧
      (p a → p b → Relation.TransGen (fun x y => p x ∧ p y ∧ r x y) a b) := by
    intro a b h
    induction h with
    | single e =>
      exact ⟨fun f => f _ _ e, fun f => f _ _ e, fun ha hb => .single ⟨ha, hb, e⟩⟩
    | tail _ e ih =>
      refine ⟨ih.1, fun f => f _ _ e, fun ha hb => ?_⟩
      have mid := side.elim (fun f => f _ _ e) ih.2.1
      exact (ih.2.2 ha mid).tail ⟨mid, hb, e⟩
  obtain ⟨l, r', lift⟩ := aux v v cy
  have hv := side.elim l r'
  exact ⟨hv, lift hv hv⟩

lemma extend_color (hc : ∀ i, IsAcyclicOn G {w | w ∈ T ∧ c w = i})
    (agree : ∀ w ∈ S, w ≠ v → w ∈ T ∧ d w = c w)
    (safe : (∀ w ∈ S, G.Adj v w → d w ≠ d v) ∨
            (∀ w ∈ S, G.Adj w v → d w ≠ d v)) :
    ∀ i, IsAcyclicOn G {w | w ∈ S ∧ d w = i} := by
  intro i a ha h
  have side : (∀ x y, (x ∈ S ∧ d x = i) ∧ (y ∈ S ∧ d y = i) ∧ G.Adj x y → x ≠ v) ∨
      (∀ x y, (x ∈ S ∧ d x = i) ∧ (y ∈ S ∧ d y = i) ∧ G.Adj x y → y ≠ v) := by
    rcases safe with out | inn
    · left
      rintro _ y ⟨⟨_, e⟩, ⟨hy, f⟩, adj⟩ rfl
      exact out y hy adj (f.trans e.symm)
    · right
      rintro x _ ⟨⟨hx, e⟩, ⟨_, f⟩, adj⟩ rfl
      exact inn x hx adj (e.trans f.symm)
  obtain ⟨hne, path⟩ := prune (p := fun x => x ≠ v) side h
  have lift (w : V) (hw : w ≠ v) (h' : w ∈ S ∧ d w = i) : w ∈ T ∧ c w = i :=
    ⟨(agree w h'.1 hw).1, (agree w h'.1 hw).2.symm.trans h'.2⟩
  apply hc i a (lift a hne ha)
  refine Relation.TransGen.mono ?_ a a path
  rintro x y ⟨hx, hy, hxs, hys, e⟩
  exact ⟨lift x hx hxs, lift y hy hys, e⟩

lemma blocked (bad : ¬ ∃ f : V → Fin 2, ∀ i, IsAcyclicOn G {w | w ∈ S ∧ f w = i})
    (ho : IsOriented G)
    (hc : ∀ i, IsAcyclicOn G {w | w ∈ S \ {v} ∧ c w = i}) (i : Fin 2) :
    (∃ w ∈ S, G.Adj v w ∧ c w = i) ∧ (∃ w ∈ S, G.Adj w v ∧ c w = i) := by
  let f (w : V) := if w = v then i else c w
  have sub : ∀ w ∈ S, w ≠ v → w ∈ S \ {v} ∧ f w = c w :=
    fun w hw h => ⟨⟨hw, h⟩, if_neg h⟩
  constructor
  · by_contra miss
    apply bad
    refine ⟨f, extend_color hc sub (.inl ?_)⟩
    intro w hw e eq
    have hne : w ≠ v := by rintro rfl; exact ho _ _ e e
    exact miss ⟨w, hw, e, by simpa [f, hne] using eq⟩
  · by_contra miss
    apply bad
    refine ⟨f, extend_color hc sub (.inr ?_)⟩
    intro w hw e eq
    have hne : w ≠ v := by rintro rfl; exact ho _ _ e e
    exact miss ⟨w, hw, e, by simpa [f, hne] using eq⟩

lemma shift {a b : V}
    (hc : ∀ i, IsAcyclicOn G {w | w ∈ S \ {a} ∧ c w = i})
    (hd : d a = c b) (rest : ∀ w, w ≠ a → d w = c w)
    (safe : (∀ w ∈ S, G.Adj a w → w ≠ b → c w ≠ c b) ∨
            (∀ w ∈ S, G.Adj w a → w ≠ b → c w ≠ c b))
    (ho : IsOriented G) :
    ∀ i, IsAcyclicOn G {w | w ∈ S \ {b} ∧ d w = i} := by
  apply extend_color (v := a) hc (fun w hw h => ⟨⟨hw.1, h⟩, rest w h⟩)
  rcases safe with out | inn
  · left
    intro w hw e
    rw [rest w (by rintro rfl; exact ho _ _ e e), hd]
    exact out w hw.1 e hw.2
  · right
    intro w hw e
    rw [rest w (by rintro rfl; exact ho _ _ e e), hd]
    exact inn w hw.1 e hw.2

lemma triangle (ho : IsOriented G)
    (bad : ¬ ∃ f : V → Fin 2, ∀ i, IsAcyclicOn G {w | w ∈ S ∧ f w = i})
    {x y z : V} (xy : G.Adj x y) (yz : G.Adj y z) (xz : G.Adj x z)
    (hc : ∀ i, IsAcyclicOn G {w | w ∈ S \ {x} ∧ c w = i})
    (out : ∀ w ∈ S, G.Adj x w → w = y ∨ w = z)
    (inn : ∀ w ∈ S, G.Adj w z → w = x ∨ w = y) :
    (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ G.Adj y a ∧ G.Adj y b) ∧
    (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ G.Adj a y ∧ G.Adj b y) := by
  have diff : c y ≠ c z := by
    intro eq
    obtain ⟨a, ha, ea, ca⟩ := (blocked bad ho hc 0).1
    obtain ⟨b, hb, eb, cb⟩ := (blocked bad ho hc 1).1
    have same (w : V) (hw : w ∈ S) (e : G.Adj x w) : c w = c z :=
      (out w hw e).elim (fun h => h ▸ eq) (congrArg c)
    exact zero_ne_one (ca.symm.trans ((same a ha ea).trans ((same b hb eb).symm.trans cb)))
  have zx : z ≠ x := by rintro rfl; exact ho _ _ xz xz
  have yx : y ≠ x := by rintro rfl; exact ho _ _ xy xy
  let f (w : V) := if w = x then c y else c w
  let g (w : V) := if w = x then c z else c w
  let k (w : V) := if w = z then c y else g w
  have hf : ∀ i, IsAcyclicOn G {w | w ∈ S \ {y} ∧ f w = i} := by
    refine shift hc (if_pos rfl) (fun w h => if_neg h) (.inl ?_) ho
    intro w hw e ne
    rw [(out w hw e).resolve_left ne]
    exact diff.symm
  have hg : ∀ i, IsAcyclicOn G {w | w ∈ S \ {z} ∧ g w = i} := by
    refine shift hc (if_pos rfl) (fun w h => if_neg h) (.inl ?_) ho
    intro w hw e ne
    rw [(out w hw e).resolve_right ne]
    exact diff
  have hk : ∀ i, IsAcyclicOn G {w | w ∈ S \ {y} ∧ k w = i} := by
    refine shift hg (by simp [k, g, yx]) (fun w h => if_neg h) (.inr ?_) ho
    intro w hw e ne
    rw [(inn w hw e).resolve_right ne]
    simpa [g, yx] using diff.symm
  constructor
  · obtain ⟨a, ha, ea, ca⟩ := (blocked bad ho hf (c y)).1
    obtain ⟨b, hb, eb, cb⟩ := (blocked bad ho hk (c z)).1
    have ax : a ≠ x := by rintro rfl; exact ho _ _ xy ea
    have bx : b ≠ x := by rintro rfl; exact ho _ _ xy eb
    have az : a ≠ z := by rintro rfl; exact diff (by simpa [f, ax] using ca.symm)
    have bz : b ≠ z := by rintro rfl; exact diff (by simpa [k] using cb)
    refine ⟨a, ha, b, hb, ?_, az, bz, ea, eb⟩
    intro h
    apply diff
    calc
      c y = f a := ca.symm
      _ = k b := by simp [f, k, g, h, bx, bz]
      _ = c z := cb
  · obtain ⟨a, ha, ea, ca⟩ := (blocked bad ho hf (c z)).2
    obtain ⟨b, hb, eb, cb⟩ := (blocked bad ho hk (c y)).2
    have az : a ≠ z := by rintro rfl; exact ho _ _ yz ea
    have bz : b ≠ z := by rintro rfl; exact ho _ _ yz eb
    have ax : a ≠ x := by rintro rfl; exact diff (by simpa [f] using ca)
    have bx : b ≠ x := by rintro rfl; exact diff (by simpa [k, g, bz] using cb.symm)
    refine ⟨a, ha, b, hb, ?_, ax, bx, ea, eb⟩
    intro h
    apply diff
    calc
      c y = k b := cb.symm
      _ = f a := by simp [k, g, f, h, bx, bz]
      _ = c z := ca

theorem main : H1 → H2 → OMA.R_opg_partitioning_planar_digraphs_R1_H4_R1.H1 := by
  intro density core V _ G _ ho hp _ _ _ _ htri
  by_contra fail
  let bad : Set (Set V) :=
    {S | ¬ ∃ f : V → Fin 2, ∀ i, IsAcyclicOn G {w | w ∈ S ∧ f w = i}}
  have full : Set.univ ∈ bad := by
    change ¬ ∃ f : V → Fin 2, ∀ i, IsAcyclicOn G {w | w ∈ Set.univ ∧ f w = i}
    simpa only [Set.mem_univ, true_and] using fail
  obtain ⟨S, hs, minimal⟩ :=
    Set.Finite.exists_minimalFor Set.ncard bad (Set.toFinite _) ⟨_, full⟩
  change ¬ ∃ f : V → Fin 2, ∀ i, IsAcyclicOn G {w | w ∈ S ∧ f w = i} at hs
  have nonempty : S.Nonempty := by
    by_contra hn
    exact hs ⟨fun _ => 0, fun _ v hv => (hn ⟨v, hv.1⟩).elim⟩
  have del (v : V) (hv : v ∈ S) :
      ∃ c : V → Fin 2, ∀ i, IsAcyclicOn G {w | w ∈ S \ {v} ∧ c w = i} := by
    by_contra he
    have lt := Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr hv)
    exact lt.not_ge (minimal (show S \ {v} ∈ bad from he) lt.le)
  have out : ∀ v ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj v a ∧ G.Adj v b := by
    intro v hv
    obtain ⟨c, hc⟩ := del v hv
    obtain ⟨a, ha, ea, ca⟩ := (blocked hs ho hc 0).1
    obtain ⟨b, hb, eb, cb⟩ := (blocked hs ho hc 1).1
    exact ⟨a, ha, b, hb, fun h => zero_ne_one (ca.symm.trans ((congrArg c h).trans cb)), ea, eb⟩
  have inn : ∀ v ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj a v ∧ G.Adj b v := by
    intro v hv
    obtain ⟨c, hc⟩ := del v hv
    obtain ⟨a, ha, ea, ca⟩ := (blocked hs ho hc 0).2
    obtain ⟨b, hb, eb, cb⟩ := (blocked hs ho hc 1).2
    exact ⟨a, ha, b, hb, fun h => zero_ne_one (ca.symm.trans ((congrArg c h).trans cb)), ea, eb⟩
  apply hs
  apply core V G ho hp htri S out inn (density V G ho hp htri S nonempty out inn)
  intro x hx y _ z _ xy yz xz
  obtain ⟨c, hc⟩ := del x hx
  exact triangle ho hs xy yz xz hc

end OMA.R_opg_partitioning_planar_digraphs_R1_H4_R1_H1_R1
