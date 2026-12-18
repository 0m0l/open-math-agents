-- Credit: @longvvy
import OMAReductions.R_Erdos617_erdos_617_R3
import Mathlib

/-!
# Brooks' Theorem for `Erdos617.erdos_617.R3.H1`

We prove that every `r`-regular graph (`r ≥ 3`) on `r ^ 2 + 1` vertices contains either a
clique or an independent set of size `r + 1`. If it has no `(r + 1)`-clique, Brooks' theorem
gives a proper `r`-colouring, and by pigeonhole some colour class has at least `r + 1` vertices.
-/

namespace OMA.Erdos617R3H1

open Classical SimpleGraph Finset

/-- A proper `r`-colouring of a simple graph `G`. -/
private def IsColoring {V : Type*} (G : SimpleGraph V) (r : ℕ) (c : V → Fin r) : Prop :=
  ∀ u v, G.Adj u v → c u ≠ c v

/-- Existence of a proper `r`-colouring of `G`. -/
private def Colorable {V : Type*} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ c : V → Fin r, IsColoring G r c

/-- `G` contains no clique of cardinality `k`. -/
private def CliqueFreeFin {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ S : Finset V, S.card = k → ¬ G.IsClique (S : Set V)

/-- Induced subgraph on a `Finset`. -/
private abbrev indSub {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    SimpleGraph {x : V // x ∈ S} :=
  G.induce (S : Set V)

private lemma deg_indSub_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (x : {v : V // v ∈ S}) :
    (indSub G S).degree x ≤ G.degree x.1 := by
  classical
  have hsub : ((indSub G S).neighborFinset x).image Subtype.val ⊆ G.neighborFinset x.1 := by
    intro y hy
    rcases mem_image.mp hy with ⟨z, hz, rfl⟩
    rw [mem_neighborFinset] at hz ⊢
    exact hz
  calc
    (indSub G S).degree x = ((indSub G S).neighborFinset x).card := rfl
    _ = (((indSub G S).neighborFinset x).image Subtype.val).card :=
      (card_image_of_injective _ Subtype.coe_injective).symm
    _ ≤ (G.neighborFinset x.1).card := card_le_card hsub
    _ = G.degree x.1 := rfl

private lemma deg_indSub_lt_of_adj_outside {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (x : {v : V // v ∈ S})
    {y : V} (hy : y ∉ S) (hxy : G.Adj x.1 y) :
    (indSub G S).degree x < G.degree x.1 := by
  classical
  have hsub : ((indSub G S).neighborFinset x).image Subtype.val ⊂ G.neighborFinset x.1 := by
    rw [ssubset_iff_of_subset]
    · refine ⟨y, (mem_neighborFinset G x.1 y).mpr hxy, ?_⟩
      intro hmem
      rcases mem_image.mp hmem with ⟨z, _, hz⟩
      exact hy (hz ▸ z.2)
    · intro z hz
      rcases mem_image.mp hz with ⟨w, hw, rfl⟩
      rw [mem_neighborFinset] at hw ⊢
      exact hw
  calc
    (indSub G S).degree x = ((indSub G S).neighborFinset x).card := rfl
    _ = (((indSub G S).neighborFinset x).image Subtype.val).card :=
      (card_image_of_injective _ Subtype.coe_injective).symm
    _ < (G.neighborFinset x.1).card := card_lt_card hsub
    _ = G.degree x.1 := rfl

private lemma cliqueFree_indSub {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hcf : CliqueFreeFin G k) (S : Finset V) :
    CliqueFreeFin (indSub G S) k := by
  intro T hT hcl
  apply hcf (T.image Subtype.val)
  · rw [card_image_of_injective _ Subtype.coe_injective, hT]
  · intro a ha b hb hab
    rcases mem_image.mp ha with ⟨a', ha', rfl⟩
    rcases mem_image.mp hb with ⟨b', hb', rfl⟩
    exact hcl ha' hb' (fun h => hab (congrArg Subtype.val h))

/- ### Part 1: Separations and path avoidance -/

/-- `(c, A)` is a vertex-cut separation of `G`: `A` and `univ \ (insert c A)` are both nonempty,
`c ∉ A`, and there are no edges between `A` and `univ \ (insert c A)`. -/
private def IsSep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : V) (A : Finset V) : Prop :=
  A.Nonempty ∧ c ∉ A ∧ (∃ b : V, b ∉ A ∧ b ≠ c) ∧
    ∀ a ∈ A, ∀ b : V, b ∉ A → b ≠ c → ¬ G.Adj a b

private lemma walk_crosses_into {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c : V} {A : Finset V} (hsep : IsSep G c A) :
    ∀ {x y : V} (p : G.Walk x y), x ∉ A → y ∈ A → c ∈ p.support := by
  intro x y p
  induction p with
  | nil =>
    intro hx hy
    exact False.elim (hx hy)
  | @cons u v w huv p ih =>
    intro hu hw
    by_cases hv : v ∈ A
    · have huc : u = c := by
        by_contra hne
        exact hsep.2.2.2 v hv u hu hne huv.symm
      subst huc
      simp
    · exact List.mem_cons_of_mem u (ih hv hw)

private lemma walk_crosses_out {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c : V} {A : Finset V} (hsep : IsSep G c A)
    {x y : V} (p : G.Walk x y) (hx : x ∈ A) (hy : y ∉ A) :
    c ∈ p.support := by
  have h := walk_crosses_into hsep p.reverse hy hx
  simpa [Walk.support_reverse] using h

/-- A simple path whose endpoints lie outside `A` cannot visit `A` when `c` separates `A`. -/
private lemma path_avoids_sep {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c : V} {A : Finset V} (hsep : IsSep G c A)
    {x y : V} {p : G.Walk x y} (hp : p.IsPath) (hx : x ∉ A) (hy : y ∉ A) :
    ∀ z ∈ p.support, z ∉ A := by
  intro z hz hzA
  have hspec := Walk.take_spec p hz
  set p1 := p.takeUntil z hz
  set p2 := p.dropUntil z hz
  have hc1 : c ∈ p1.support := walk_crosses_into hsep p1 hx hzA
  have hc2 : c ∈ p2.support := walk_crosses_out hsep p2 hzA hy
  have hcz : c ≠ z := fun h => hsep.2.1 (h ▸ hzA)
  have hsupp : p.support = p1.support ++ p2.support.tail := by
    rw [← hspec, Walk.support_append]
  have hnodup : (p1.support ++ p2.support.tail).Nodup := by
    rw [← hsupp]
    exact hp.support_nodup
  have hdisj := (List.nodup_append.mp hnodup).2.2
  have hc2' : c ∈ p2.support.tail := by
    rw [← Walk.cons_tail_support] at hc2
    rcases List.mem_cons.mp hc2 with h | h
    · exact False.elim (hcz h)
    · exact h
  exact hdisj c hc1 c hc2' rfl

/-- If `p : G.Walk x y` stays inside a `Finset S`, it lifts to a walk in `indSub G S`. -/
private lemma reachable_indSub_of_walk {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {x y : V}
    (p : G.Walk x y) (hS : ∀ z ∈ p.support, z ∈ S) :
    (indSub G S).Reachable ⟨x, hS x (Walk.start_mem_support p)⟩
      ⟨y, hS y (Walk.end_mem_support p)⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons u v w huv p ih =>
    have hu : u ∈ S := hS u (by simp)
    have hv : v ∈ S := hS v (by simp [Walk.start_mem_support])
    have hadj : (indSub G S).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
    have htail : ∀ z ∈ p.support, z ∈ S := fun z hz => hS z (List.mem_cons_of_mem u hz)
    exact hadj.reachable.trans (ih htail)

/-- If `G` is connected and `(c, A)` is a separation of `G`, then `univ \ A` is connected. -/
private lemma connected_compl_of_sep {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {c : V} {A : Finset V} (hsep : IsSep G c A) :
    (indSub G (univ \ A)).Connected := by
  have hc_mem : c ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ c, hsep.2.1⟩
  have : Nonempty {x : V // x ∈ univ \ A} := ⟨⟨c, hc_mem⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨w⟩ := hconn x.1 y.1
  let p := w.toPath
  have havoid : ∀ z ∈ p.1.support, z ∉ A :=
    path_avoids_sep hsep p.2 (mem_sdiff.mp x.2).2 (mem_sdiff.mp y.2).2
  have hmem : ∀ z ∈ p.1.support, z ∈ univ \ A := fun z hz =>
    mem_sdiff.mpr ⟨mem_univ z, havoid z hz⟩
  exact reachable_indSub_of_walk p.1 hmem

/-- A disconnected graph on a nonempty finite type admits a nonempty proper subset closed under
adjacency. -/
private lemma exists_clopen_of_not_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Nonempty V] (hnc : ¬ G.Connected) :
    ∃ A : Finset V, A.Nonempty ∧ (univ \ A).Nonempty ∧
      ∀ a ∈ A, ∀ b ∈ univ \ A, ¬ G.Adj a b := by
  classical
  have hnot : ¬ ∀ u v : V, G.Reachable u v := by
    intro h
    exact hnc ⟨h⟩
  push Not at hnot
  obtain ⟨u, v, huv⟩ := hnot
  let A : Finset V := univ.filter (fun x => G.Reachable u x)
  refine ⟨A, ⟨u, by simp [A]⟩, ⟨v, by simp [A, huv]⟩, ?_⟩
  intro a ha b hb hab
  simp only [A, mem_filter, mem_univ, true_and] at ha
  simp only [A, mem_sdiff, mem_univ, mem_filter, true_and] at hb
  exact hb (ha.trans hab.reachable)

/-- If `G - c` is not connected (with `|V| ≥ 3`), there is a separation `(c, A)`. -/
private lemma exists_sep_of_cut {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c : V} (hcard : 2 ≤ (univ.erase c).card)
    (hnc : ¬ (indSub G (univ.erase c)).Connected) :
    ∃ A : Finset V, IsSep G c A := by
  classical
  have : Nonempty {x : V // x ∈ univ.erase c} := by
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (univ.erase c).card)
    exact ⟨⟨x, hx⟩⟩
  obtain ⟨A', hA'ne, hB'ne, hno⟩ := exists_clopen_of_not_connected hnc
  let A : Finset V := A'.image Subtype.val
  refine ⟨A, hA'ne.image _, ?_, ?_, ?_⟩
  · intro hc
    rcases mem_image.mp hc with ⟨x, _, hx⟩
    exact (mem_erase.mp x.2).1 hx
  · rcases hB'ne with ⟨b', hb'⟩
    have hb'_ne : b'.1 ≠ c := (mem_erase.mp b'.2).1
    refine ⟨b'.1, ?_, hb'_ne⟩
    intro hbA
    rcases mem_image.mp hbA with ⟨a', ha', heq⟩
    have hsub : a' = b' := Subtype.ext heq
    exact (mem_sdiff.mp hb').2 (hsub ▸ ha')
  · intro a ha b hb hbc hab
    rcases mem_image.mp ha with ⟨a', ha', rfl⟩
    let b' : {x : V // x ∈ univ.erase c} := ⟨b, mem_erase.mpr ⟨hbc, mem_univ b⟩⟩
    have hb'_mem : b' ∈ univ \ A' := by
      refine mem_sdiff.mpr ⟨mem_univ b', ?_⟩
      intro hbA'
      exact hb (mem_image.mpr ⟨b', hbA', rfl⟩)
    exact hno a' ha' b' hb'_mem hab

/- ### Part 2: Peeling lemma and greedy colouring -/

/-- In a connected finite graph with at least 2 vertices and a root `v`, there is a vertex `x ≠ v`
whose removal keeps the graph connected and which has a neighbor distinct from itself. -/
private lemma exists_peelable_vertex {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (v : V) (hcard : 2 ≤ Fintype.card V) :
    ∃ x : V, x ≠ v ∧ (indSub G (univ.erase x)).Connected ∧ ∃ y : V, y ≠ x ∧ G.Adj x y := by
  classical
  have hne : (univ.erase v).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ v), card_univ]
    omega
  let d : V → ℕ := fun u => G.dist v u
  obtain ⟨x, hx_mem, hxmax⟩ := exists_max_image (univ.erase v) d hne
  have hxv : x ≠ v := (mem_erase.mp hx_mem).1
  have hv_mem : v ∈ univ.erase x := mem_erase.mpr ⟨hxv.symm, mem_univ v⟩
  have hreach : ∀ y : {u : V // u ∈ univ.erase x},
      (indSub G (univ.erase x)).Reachable ⟨v, hv_mem⟩ y := by
    intro y
    obtain ⟨p, hp_len⟩ := hconn.exists_walk_length_eq_dist v y.1
    have hx_not_in : x ∉ p.support := by
      intro hx_in
      have hyx : y.1 ≠ x := (mem_erase.mp y.2).1
      have hlen_lt : (p.takeUntil x hx_in).length < p.length := by
        have hspec := Walk.take_spec p hx_in
        have hsum : (p.takeUntil x hx_in).length + (p.dropUntil x hx_in).length = p.length := by
          rw [← Walk.length_append, hspec]
        have hpos : (p.dropUntil x hx_in).length ≠ 0 := by
          intro h0
          exact hyx (Walk.eq_of_length_eq_zero h0).symm
        omega
      have hdx_le : d x ≤ (p.takeUntil x hx_in).length := G.dist_le (p.takeUntil x hx_in)
      have hdy_eq : d y.1 = p.length := hp_len.symm
      by_cases hyv : y.1 = v
      · have hdv : d y.1 = 0 := by simp [d, hyv]
        omega
      · have hle := hxmax y.1 (mem_erase.mpr ⟨hyv, mem_univ y.1⟩)
        omega
    have hmem : ∀ z ∈ p.support, z ∈ univ.erase x := fun z hz =>
      mem_erase.mpr ⟨fun h => hx_not_in (h ▸ hz), mem_univ z⟩
    exact reachable_indSub_of_walk p hmem
  have : Nonempty {u : V // u ∈ univ.erase x} := ⟨⟨v, hv_mem⟩⟩
  have hconn' : (indSub G (univ.erase x)).Connected :=
    ⟨fun a b => (hreach a).symm.trans (hreach b)⟩
  obtain ⟨w⟩ := hconn x v
  cases w with
  | nil => exact False.elim (hxv rfl)
  | @cons _ y _ hxy _ =>
    exact ⟨x, hxv, hconn', y, hxy.ne.symm, hxy⟩

/-- Along any walk from `u ≠ x` that visits `x`, there is a vertex `y ≠ x` adjacent to `x`
reachable from `u` inside `G - x`. -/
private lemma exists_adj_before_hit {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x : V} :
    ∀ {u v : V} (p : G.Walk u v) (hux : u ≠ x), x ∈ p.support →
      ∃ (y : V) (hyx : y ≠ x),
        (indSub G (univ.erase x)).Reachable ⟨u, mem_erase.mpr ⟨hux, mem_univ u⟩⟩
          ⟨y, mem_erase.mpr ⟨hyx, mem_univ y⟩⟩ ∧ G.Adj y x := by
  intro u v p
  induction p with
  | nil =>
    intro hux hx
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact False.elim (hux hx.symm)
  | @cons a b c hab q ih =>
    intro hax hx
    by_cases hbx : b = x
    · subst hbx
      exact ⟨a, hax, Reachable.refl _, hab⟩
    · simp only [Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hq
      · exact False.elim (hax rfl)
      · obtain ⟨y, hyx, hreach, hadj⟩ := ih hbx hq
        have hab' : (indSub G (univ.erase x)).Adj
            ⟨a, mem_erase.mpr ⟨hax, mem_univ a⟩⟩ ⟨b, mem_erase.mpr ⟨hbx, mem_univ b⟩⟩ := hab
        exact ⟨y, hyx, hab'.reachable.trans hreach, hadj⟩

/-- Greedy colouring: if every connected component has a vertex of degree `< r` and `Δ ≤ r`,
then `G` is `r`-colourable. -/
private lemma colorable_of_every_comp_deg_lt {r : ℕ} (_hr : 1 ≤ r) :
    ∀ n : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = n →
      (∀ x : V, G.degree x ≤ r) →
      (∀ u : V, ∃ v : V, G.Reachable u v ∧ G.degree v < r) →
      Colorable G r := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G hcard hdeg hlt
    classical
    by_cases hemp : IsEmpty V
    · exact ⟨fun x => hemp.elim x, fun x => hemp.elim x⟩
    · rw [not_isEmpty_iff] at hemp
      have hn : 0 < n := hcard ▸ Fintype.card_pos
      obtain ⟨u₀⟩ := hemp
      obtain ⟨x, _, hxdeg⟩ := hlt u₀
      let S := univ.erase x
      have hcardS : Fintype.card {u : V // u ∈ S} = n - 1 := by
        rw [Fintype.card_coe, card_erase_of_mem (mem_univ x), card_univ, hcard]
      have hdegS : ∀ u : {u : V // u ∈ S}, (indSub G S).degree u ≤ r :=
        fun u => (deg_indSub_le G S u).trans (hdeg u.1)
      have hltS : ∀ u : {u : V // u ∈ S},
          ∃ v : {u : V // u ∈ S}, (indSub G S).Reachable u v ∧ (indSub G S).degree v < r := by
        intro u
        obtain ⟨v, huv, hvdeg⟩ := hlt u.1
        obtain ⟨w⟩ := huv
        by_cases hx_in : x ∈ w.support
        · have hux : u.1 ≠ x := (mem_erase.mp u.2).1
          obtain ⟨y, hyx, hreach, hyx_adj⟩ := exists_adj_before_hit w hux hx_in
          have hyS : y ∈ S := mem_erase.mpr ⟨hyx, mem_univ y⟩
          have hy_deg : (indSub G S).degree ⟨y, hyS⟩ < r :=
            (deg_indSub_lt_of_adj_outside G S ⟨y, hyS⟩ (by simp [S]) hyx_adj).trans_le (hdeg y)
          exact ⟨⟨y, hyS⟩, hreach, hy_deg⟩
        · have hvx : v ≠ x := fun h => hx_in (h ▸ Walk.end_mem_support w)
          have hvS : v ∈ S := mem_erase.mpr ⟨hvx, mem_univ v⟩
          have hw_mem : ∀ z ∈ w.support, z ∈ S := fun z hz =>
            mem_erase.mpr ⟨fun h => hx_in (h ▸ hz), mem_univ z⟩
          exact ⟨⟨v, hvS⟩, reachable_indSub_of_walk w hw_mem,
            (deg_indSub_le G S ⟨v, hvS⟩).trans_lt hvdeg⟩
      obtain ⟨c', hc'⟩ := ih (n - 1) (by omega) (indSub G S) hcardS hdegS hltS
      let used : Finset (Fin r) :=
        ((univ : Finset {u : V // u ∈ S}).filter (fun u => G.Adj x u.1)).image c'
      have hused_card : used.card < Fintype.card (Fin r) := by
        have hle1 : used.card ≤ ((univ : Finset {u : V // u ∈ S}).filter (fun u => G.Adj x u.1)).card :=
          card_image_le
        have hle2 : ((univ : Finset {u : V // u ∈ S}).filter (fun u => G.Adj x u.1)).card ≤
            (G.neighborFinset x).card := by
          have hsub : (((univ : Finset {u : V // u ∈ S}).filter (fun u => G.Adj x u.1)).image Subtype.val) ⊆
              G.neighborFinset x := by
            intro z hz
            rcases mem_image.mp hz with ⟨w, hw, rfl⟩
            exact (mem_neighborFinset G x w.1).mpr (mem_filter.mp hw).2
          rw [← card_image_of_injective _ Subtype.coe_injective]
          exact card_le_card hsub
        rw [Fintype.card_fin]
        exact (hle1.trans hle2).trans_lt hxdeg
      obtain ⟨col, hcol⟩ : ∃ col : Fin r, col ∉ used := by
        by_contra hall
        push Not at hall
        have huniv : used = univ := eq_univ_iff_forall.mpr hall
        rw [huniv, card_univ] at hused_card
        exact lt_irrefl _ hused_card
      refine ⟨fun u => if h : u = x then col else c' ⟨u, mem_erase.mpr ⟨h, mem_univ u⟩⟩, ?_⟩
      intro a b hab
      by_cases ha : a = x
      · subst ha
        have hb : b ≠ a := hab.ne.symm
        simp only [dif_neg hb]
        intro heq
        apply hcol
        refine mem_image.mpr ⟨⟨b, mem_erase.mpr ⟨hb, mem_univ b⟩⟩, ?_, heq.symm⟩
        exact mem_filter.mpr ⟨mem_univ _, hab⟩
      · by_cases hb : b = x
        · subst hb
          simp only [dif_neg ha]
          intro heq
          apply hcol
          refine mem_image.mpr ⟨⟨a, mem_erase.mpr ⟨ha, mem_univ a⟩⟩, ?_, heq⟩
          exact mem_filter.mpr ⟨mem_univ _, hab.symm⟩
        · simp only [dif_neg ha, dif_neg hb]
          exact hc' ⟨a, mem_erase.mpr ⟨ha, mem_univ a⟩⟩ ⟨b, mem_erase.mpr ⟨hb, mem_univ b⟩⟩ hab

/- ### Part 3: Cherry colouring -/

/-- Partial extension lemma for a cherry `u ~ v ~ w` with `u ≁ w` and `G - {u, w}` connected. -/
private lemma extend_cherry_coloring {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} (_hr : 1 ≤ r) (hdeg : ∀ x : V, G.degree x ≤ r)
    {u v w : V} (huv : G.Adj u v) (hwv : G.Adj w v) (huw_ne : u ≠ w) :
    ∀ k : ℕ, ∀ (T : Finset V) (c₀ : {x : V // x ∈ T} → Fin r),
      (univ \ T).card = k →
      (huT : u ∈ T) → (hwT : w ∈ T) → v ∉ T →
      (indSub G (univ \ T)).Connected →
      IsColoring (indSub G T) r c₀ →
      c₀ ⟨u, huT⟩ = c₀ ⟨w, hwT⟩ →
      Colorable G r := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro T c₀ hk huT hwT hvT hconnT hc₀ huw_col
    classical
    by_cases hk1 : k ≤ 1
    · have hv_sdiff : v ∈ univ \ T := mem_sdiff.mpr ⟨mem_univ v, hvT⟩
      have hsdiff_eq : univ \ T = {v} := by
        have hpos : 0 < (univ \ T).card := card_pos.mpr ⟨v, hv_sdiff⟩
        have hcard1 : (univ \ T).card = 1 := by omega
        obtain ⟨a, ha⟩ := card_eq_one.mp hcard1
        have hva : v = a := by
          have : v ∈ ({a} : Finset V) := ha ▸ hv_sdiff
          exact mem_singleton.mp this
        subst hva
        exact ha
      have hnb_sub : G.neighborFinset v ⊆ T := by
        intro z hz
        by_contra hzT
        have hzs : z ∈ univ \ T := mem_sdiff.mpr ⟨mem_univ z, hzT⟩
        rw [hsdiff_eq, mem_singleton] at hzs
        exact (G.ne_of_adj ((mem_neighborFinset G v z).mp hz)) hzs.symm
      let nbT : Finset {x : V // x ∈ T} := univ.filter (fun x => G.Adj v x.1)
      let used : Finset (Fin r) := nbT.image c₀
      have hu_nb : (⟨u, huT⟩ : {x : V // x ∈ T}) ∈ nbT :=
        mem_filter.mpr ⟨mem_univ _, huv.symm⟩
      have hw_nb : (⟨w, hwT⟩ : {x : V // x ∈ T}) ∈ nbT :=
        mem_filter.mpr ⟨mem_univ _, hwv.symm⟩
      have hused_eq : used = (nbT.erase ⟨w, hwT⟩).image c₀ := by
        ext col
        simp only [used, mem_image, mem_erase]
        constructor
        · rintro ⟨a, ha, rfl⟩
          by_cases haw : a = ⟨w, hwT⟩
          · subst haw
            refine ⟨⟨u, huT⟩, ⟨fun h => huw_ne (congrArg Subtype.val h), hu_nb⟩, huw_col⟩
          · exact ⟨a, ⟨haw, ha⟩, rfl⟩
        · rintro ⟨a, ⟨_, ha⟩, rfl⟩
          exact ⟨a, ha, rfl⟩
      have hnbT_le : nbT.card ≤ G.degree v := by
        have hsub : nbT.image Subtype.val ⊆ G.neighborFinset v := by
          intro z hz
          rcases mem_image.mp hz with ⟨a, ha, rfl⟩
          exact (mem_neighborFinset G v a.1).mpr (mem_filter.mp ha).2
        rw [← card_image_of_injective nbT Subtype.coe_injective]
        exact card_le_card hsub
      have hused_lt : used.card < Fintype.card (Fin r) := by
        rw [hused_eq, Fintype.card_fin]
        calc
          ((nbT.erase ⟨w, hwT⟩).image c₀).card ≤ (nbT.erase ⟨w, hwT⟩).card := card_image_le
          _ < nbT.card := card_erase_lt_of_mem hw_nb
          _ ≤ G.degree v := hnbT_le
          _ ≤ r := hdeg v
      obtain ⟨col, hcol⟩ : ∃ col : Fin r, col ∉ used := by
        by_contra hall
        push Not at hall
        have huniv : used = univ := eq_univ_iff_forall.mpr hall
        rw [huniv, card_univ] at hused_lt
        exact lt_irrefl _ hused_lt
      refine ⟨fun x => if hx : x ∈ T then c₀ ⟨x, hx⟩ else col, ?_⟩
      intro a b hab
      by_cases ha : a ∈ T
      · by_cases hb : b ∈ T
        · simp only [dif_pos ha, dif_pos hb]
          exact hc₀ ⟨a, ha⟩ ⟨b, hb⟩ hab
        · have hbv : b = v := by
            have : b ∈ univ \ T := mem_sdiff.mpr ⟨mem_univ b, hb⟩
            rw [hsdiff_eq, mem_singleton] at this
            exact this
          subst hbv
          simp only [dif_pos ha, dif_neg hvT]
          intro heq
          apply hcol
          exact mem_image.mpr ⟨⟨a, ha⟩, mem_filter.mpr ⟨mem_univ _, hab.symm⟩, heq⟩
      · have hav : a = v := by
          have : a ∈ univ \ T := mem_sdiff.mpr ⟨mem_univ a, ha⟩
          rw [hsdiff_eq, mem_singleton] at this
          exact this
        subst hav
        have hb : b ∈ T := hnb_sub ((mem_neighborFinset G a b).mpr hab)
        simp only [dif_neg hvT, dif_pos hb]
        intro heq
        apply hcol
        exact mem_image.mpr ⟨⟨b, hb⟩, mem_filter.mpr ⟨mem_univ _, hab⟩, heq.symm⟩
    · have hv_sdiff : v ∈ univ \ T := mem_sdiff.mpr ⟨mem_univ v, hvT⟩
      have hcard_sdiff : 2 ≤ Fintype.card {x : V // x ∈ univ \ T} := by
        rw [Fintype.card_coe]; omega
      obtain ⟨x', hx'v, hconn', y', hy'x', hx'y'⟩ :=
        exists_peelable_vertex hconnT ⟨v, hv_sdiff⟩ (by convert hcard_sdiff)
      have hxT : x'.1 ∉ T := (mem_sdiff.mp x'.2).2
      have hxv : x'.1 ≠ v := fun h => hx'v (Subtype.ext h)
      have hyT : y'.1 ∉ T := (mem_sdiff.mp y'.2).2
      let nbT : Finset {z : V // z ∈ T} := univ.filter (fun z => G.Adj x'.1 z.1)
      let used : Finset (Fin r) := nbT.image c₀
      have hnbT_lt : nbT.card < G.degree x'.1 := by
        have hssub : nbT.image Subtype.val ⊂ G.neighborFinset x'.1 := by
          rw [ssubset_iff_of_subset]
          · refine ⟨y'.1, (mem_neighborFinset G x'.1 y'.1).mpr hx'y', ?_⟩
            intro hmem
            rcases mem_image.mp hmem with ⟨z, _, hz⟩
            exact hyT (hz ▸ z.2)
          · intro z hz
            rcases mem_image.mp hz with ⟨a, ha, rfl⟩
            exact (mem_neighborFinset G x'.1 a.1).mpr (mem_filter.mp ha).2
        rw [← card_image_of_injective nbT Subtype.coe_injective]
        exact card_lt_card hssub
      have hused_lt : used.card < Fintype.card (Fin r) := by
        rw [Fintype.card_fin]
        exact (card_image_le.trans_lt hnbT_lt).trans_le (hdeg x'.1)
      obtain ⟨col, hcol⟩ : ∃ col : Fin r, col ∉ used := by
        by_contra hall
        push Not at hall
        have huniv : used = univ := eq_univ_iff_forall.mpr hall
        rw [huniv, card_univ] at hused_lt
        exact lt_irrefl _ hused_lt
      let T' := insert x'.1 T
      have hcard_sdiff' : (univ \ T').card = k - 1 := by
        have heq : univ \ T' = (univ \ T).erase x'.1 := by
          ext z; simp only [T', mem_sdiff, mem_univ, true_and, mem_insert, mem_erase]; tauto
        rw [heq, card_erase_of_mem x'.2, hk]
      have huT' : u ∈ T' := mem_insert_of_mem huT
      have hwT' : w ∈ T' := mem_insert_of_mem hwT
      have hvT' : v ∉ T' := by
        simp only [T', mem_insert, not_or]
        exact ⟨hxv.symm, hvT⟩
      have hconnT' : (indSub G (univ \ T')).Connected := by
        have hv_sdiff' : v ∈ univ \ T' := mem_sdiff.mpr ⟨mem_univ v, hvT'⟩
        have : Nonempty {z : V // z ∈ univ \ T'} := ⟨⟨v, hv_sdiff'⟩⟩
        refine ⟨fun a b => ?_⟩
        have ha1 : a.1 ∈ univ \ T := by
          have h := mem_sdiff.mp a.2
          exact mem_sdiff.mpr ⟨mem_univ a.1, fun ht => h.2 (mem_insert_of_mem ht)⟩
        have hb1 : b.1 ∈ univ \ T := by
          have h := mem_sdiff.mp b.2
          exact mem_sdiff.mpr ⟨mem_univ b.1, fun ht => h.2 (mem_insert_of_mem ht)⟩
        have hax : (⟨a.1, ha1⟩ : {z : V // z ∈ univ \ T}) ∈ univ.erase x' := by
          refine mem_erase.mpr ⟨?_, mem_univ _⟩
          intro h
          have : a.1 = x'.1 := congrArg Subtype.val h
          exact (mem_sdiff.mp a.2).2 (this ▸ mem_insert_self x'.1 T)
        have hbx : (⟨b.1, hb1⟩ : {z : V // z ∈ univ \ T}) ∈ univ.erase x' := by
          refine mem_erase.mpr ⟨?_, mem_univ _⟩
          intro h
          have : b.1 = x'.1 := congrArg Subtype.val h
          exact (mem_sdiff.mp b.2).2 (this ▸ mem_insert_self x'.1 T)
        obtain ⟨p⟩ := hconn' ⟨⟨a.1, ha1⟩, hax⟩ ⟨⟨b.1, hb1⟩, hbx⟩
        let f : {z : {z : V // z ∈ univ \ T} // z ∈ univ.erase x'} → {z : V // z ∈ univ \ T'} :=
          fun z => ⟨z.1.1, mem_sdiff.mpr ⟨mem_univ z.1.1, by
            simp only [T', mem_insert, not_or]
            refine ⟨?_, (mem_sdiff.mp z.1.2).2⟩
            intro heq
            exact (mem_erase.mp z.2).1 (Subtype.ext heq)⟩⟩
        have hf : ∀ p q, (indSub (indSub G (univ \ T)) (univ.erase x')).Adj p q →
            (indSub G (univ \ T')).Adj (f p) (f q) := fun _ _ h => h
        exact ⟨p.map ⟨f, @hf⟩⟩
      let c₁ : {z : V // z ∈ T'} → Fin r :=
        fun z => if hz : z.1 ∈ T then c₀ ⟨z.1, hz⟩ else col
      have hc₁ : IsColoring (indSub G T') r c₁ := by
        intro a b hab
        by_cases ha : a.1 ∈ T
        · by_cases hb : b.1 ∈ T
          · simp only [c₁, dif_pos ha, dif_pos hb]
            exact hc₀ ⟨a.1, ha⟩ ⟨b.1, hb⟩ hab
          · have hbx : b.1 = x'.1 := (mem_insert.mp b.2).resolve_right hb
            simp only [c₁, dif_pos ha, dif_neg hb]
            intro heq
            apply hcol
            exact mem_image.mpr ⟨⟨a.1, ha⟩, mem_filter.mpr ⟨mem_univ _, hbx ▸ hab.symm⟩, heq⟩
        · have hax : a.1 = x'.1 := (mem_insert.mp a.2).resolve_right ha
          by_cases hb : b.1 ∈ T
          · simp only [c₁, dif_neg ha, dif_pos hb]
            intro heq
            apply hcol
            exact mem_image.mpr ⟨⟨b.1, hb⟩, mem_filter.mpr ⟨mem_univ _, hax ▸ hab⟩, heq.symm⟩
          · have hbx : b.1 = x'.1 := (mem_insert.mp b.2).resolve_right hb
            exact False.elim (hab.ne (Subtype.ext (hax.trans hbx.symm)))
      have huw_col' : c₁ ⟨u, huT'⟩ = c₁ ⟨w, hwT'⟩ := by
        simp only [c₁, dif_pos huT, dif_pos hwT]
        exact huw_col
      exact ih (k - 1) (by omega) T' c₁ hcard_sdiff' huT' hwT' hvT' hconnT' hc₁ huw_col'

private lemma colorable_of_good_cherry {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r) (hdeg : ∀ x : V, G.degree x ≤ r)
    {u v w : V} (huv : G.Adj u v) (hwv : G.Adj w v) (huw_ne : u ≠ w) (huw : ¬ G.Adj u w)
    (hconn : (indSub G (univ \ ({u, w} : Finset V))).Connected) :
    Colorable G r := by
  let T : Finset V := {u, w}
  have huT : u ∈ T := by simp [T]
  have hwT : w ∈ T := by simp [T]
  have hvT : v ∉ T := by
    simp only [T, mem_insert, mem_singleton, not_or]
    exact ⟨huv.ne.symm, hwv.ne.symm⟩
  let c₀ : {x : V // x ∈ T} → Fin r := fun _ => ⟨0, by omega⟩
  have hc₀ : IsColoring (indSub G T) r c₀ := by
    intro a b hab
    have ha := mem_insert.mp a.2
    have hb := mem_insert.mp b.2
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact False.elim (hab.ne (Subtype.ext (ha.trans hb.symm)))
    · rw [mem_singleton] at hb
      exact False.elim (huw (ha ▸ hb ▸ hab))
    · rw [mem_singleton] at ha
      exact False.elim (huw (ha ▸ hb ▸ hab.symm))
    · rw [mem_singleton] at ha hb
      exact False.elim (hab.ne (Subtype.ext (ha.trans hb.symm)))
  exact extend_cherry_coloring hr hdeg huv hwv huw_ne (univ \ T).card T c₀ rfl huT hwT hvT hconn hc₀ rfl

/- ### Part 4: Existence of a good cherry in a 2-connected `r`-regular `K_{r+1}`-free graph -/

private lemma card_ge_of_reg_cliqueFree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} (hreg : ∀ x : V, G.degree x = r)
    (hcf : CliqueFreeFin G (r + 1)) [Nonempty V] :
    r + 2 ≤ Fintype.card V := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have hge1 : r + 1 ≤ Fintype.card V := by
    have hcard : (insert x₀ (G.neighborFinset x₀)).card = r + 1 := by
      rw [card_insert_of_notMem (by simp [mem_neighborFinset]),
        SimpleGraph.card_neighborFinset_eq_degree, hreg x₀]
    exact hcard ▸ card_le_univ _
  by_contra hlt
  have heq : Fintype.card V = r + 1 := by omega
  apply hcf univ (by rw [card_univ, heq])
  intro a _ b _ hab
  have hsub : G.neighborFinset a ⊆ univ.erase a := by
    intro z hz
    exact mem_erase.mpr ⟨(G.ne_of_adj ((mem_neighborFinset G a z).mp hz)).symm, mem_univ z⟩
  have hcard_eq : (G.neighborFinset a).card = (univ.erase a).card := by
    rw [card_erase_of_mem (mem_univ a), card_univ, heq,
      SimpleGraph.card_neighborFinset_eq_degree, hreg a]
    omega
  have hset_eq : G.neighborFinset a = univ.erase a := eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
  have : b ∈ G.neighborFinset a := by
    rw [hset_eq]
    exact mem_erase.mpr ⟨hab.symm, mem_univ b⟩
  exact (mem_neighborFinset G a b).mp this

/-- Helper: a walk inside `univ \ A` avoiding cut vertex `u ∈ A` stays on one side of a separation `(u, X)`. -/
private lemma walk_stays_in_side {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {A X : Finset V} {u : V} (huA : u ∈ A) (hsepX : IsSep H u X) :
    ∀ {a b : {z : V // z ∈ univ \ A}} (_p : (indSub H (univ \ A)).Walk a b),
      (a.1 ∈ X → b.1 ∈ X) ∧ (a.1 ∉ X → b.1 ∉ X) := by
  intro a b p
  induction p with
  | nil => exact ⟨id, id⟩
  | @cons x y z hxy q ih =>
    constructor
    · intro hxX
      apply ih.1
      by_contra hyX
      have hyu : y.1 ≠ u := fun h => (mem_sdiff.mp y.2).2 (h ▸ huA)
      exact hsepX.2.2.2 x.1 hxX y.1 hyX hyu hxy
    · intro hxX
      apply ih.2
      intro hyX
      have hxu : x.1 ≠ u := fun h => (mem_sdiff.mp x.2).2 (h ▸ huA)
      exact hsepX.2.2.2 y.1 hyX x.1 hxX hxu hxy.symm

/-- Helper: along any walk from `a ∈ A` to `b ∉ A` when `(c, A)` is a separation, some vertex in `A`
is adjacent to `c`. -/
private lemma exists_adj_to_cut {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {c : V} {A : Finset V} (hsep : IsSep H c A) :
    ∀ {x y : V} (_p : H.Walk x y), x ∈ A → y ∉ A → ∃ a ∈ A, H.Adj a c := by
  intro x y p
  induction p with
  | nil =>
    intro hx hy
    exact False.elim (hy hx)
  | @cons a b d hab q ih =>
    intro ha hd
    by_cases hb : b ∈ A
    · exact ih hb hd
    · have hbc : b = c := by
        by_contra hne
        exact hsep.2.2.2 a ha b hb hne hab
      exact ⟨a, ha, hbc ▸ hab⟩

/-- Lovász's good-cherry lemma for 2-connected `r`-regular (`r ≥ 3`) `K_{r+1}`-free graphs. -/
private lemma exists_good_cherry {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} (hr : 3 ≤ r)
    (hconn : G.Connected)
    (h2conn : ∀ x : V, (indSub G (univ.erase x)).Connected)
    (hreg : ∀ x : V, G.degree x = r)
    (hcf : CliqueFreeFin G (r + 1)) [Nonempty V] :
    ∃ u v w : V, G.Adj u v ∧ G.Adj w v ∧ u ≠ w ∧ ¬ G.Adj u w ∧
      (indSub G (univ \ ({u, w} : Finset V))).Connected := by
  classical
  have hcard : r + 2 ≤ Fintype.card V := card_ge_of_reg_cliqueFree hreg hcf
  by_cases hcaseA : ∃ u : V, ∀ w : V, w ≠ u → (indSub G (univ \ ({u, w} : Finset V))).Connected
  · obtain ⟨u, hu⟩ := hcaseA
    let S : Finset V := insert u (G.neighborFinset u)
    have hScard : S.card = r + 1 := by
      rw [card_insert_of_notMem (by simp [mem_neighborFinset]),
        SimpleGraph.card_neighborFinset_eq_degree, hreg u]
    have hcompl_ne : (univ \ S).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (subset_univ S), card_univ, hScard]
      omega
    obtain ⟨z, hz⟩ := hcompl_ne
    obtain ⟨p⟩ := hconn u z
    have hcross_gen : ∀ (S0 : Finset V) {a b : V} (q : G.Walk a b),
        a ∈ S0 → b ∉ S0 → ∃ v ∈ S0, ∃ w ∉ S0, G.Adj v w := by
      intro S0 a b q
      induction q with
      | nil => intro ha hb; exact False.elim (hb ha)
      | @cons x y d hxy q ih =>
        intro hx hd
        by_cases hy : y ∈ S0
        · exact ih hy hd
        · exact ⟨x, hx, y, hy, hxy⟩
    have hcross : ∃ v ∈ S, ∃ w ∉ S, G.Adj v w :=
      hcross_gen S p (mem_insert_self u _) (mem_sdiff.mp hz).2
    obtain ⟨v, hvS, w, hwS, hvw⟩ := hcross
    have huv_ne : v ≠ u := by
      intro h
      subst h
      exact hwS (mem_insert_of_mem ((mem_neighborFinset G v w).mpr hvw))
    have huv : G.Adj u v := by
      rcases mem_insert.mp hvS with rfl | h
      · exact False.elim (huv_ne rfl)
      · exact (mem_neighborFinset G u v).mp h
    have huw_ne : u ≠ w := fun h => hwS (h ▸ mem_insert_self u _)
    have huw : ¬ G.Adj u w := fun h => hwS (mem_insert_of_mem ((mem_neighborFinset G u w).mpr h))
    exact ⟨u, v, w, huv, hvw.symm, huw_ne, huw, hu w huw_ne.symm⟩
  · push Not at hcaseA
    obtain ⟨v⟩ := ‹Nonempty V›
    let Hv := univ.erase v
    let H := indSub G Hv
    have hHconn : H.Connected := h2conn v
    have hHcard : Fintype.card {x : V // x ∈ Hv} = Fintype.card V - 1 := by
      rw [Fintype.card_coe, card_erase_of_mem (mem_univ v), card_univ]
    have hHcut : ∃ c : {x : V // x ∈ Hv}, ∃ A : Finset {x : V // x ∈ Hv}, IsSep H c A := by
      obtain ⟨c0, hc0v, hnc⟩ := hcaseA v
      have hc0_mem : c0 ∈ Hv := mem_erase.mpr ⟨hc0v, mem_univ c0⟩
      let c : {x : V // x ∈ Hv} := ⟨c0, hc0_mem⟩
      have hHnc : ¬ (indSub H (univ.erase c)).Connected := by
        intro hc'
        apply hnc
        have heq_ne : (univ \ ({v, c0} : Finset V)).Nonempty := by
          rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ]
          have : ({v, c0} : Finset V).card ≤ 2 := card_le_two
          omega
        obtain ⟨z0, hz0⟩ := heq_ne
        have : Nonempty {z : V // z ∈ univ \ ({v, c0} : Finset V)} := ⟨⟨z0, hz0⟩⟩
        refine ⟨fun a b => ?_⟩
        let toH : {z : V // z ∈ univ \ ({v, c0} : Finset V)} →
            {z : {z : V // z ∈ Hv} // z ∈ univ.erase c} := fun x =>
          let hx1 : x.1 ∈ Hv := mem_erase.mpr ⟨fun h => (mem_sdiff.mp x.2).2 (by simp [h]), mem_univ _⟩
          ⟨⟨x.1, hx1⟩, mem_erase.mpr ⟨fun h => by
            have hval : x.1 = c0 := congrArg Subtype.val h
            exact (mem_sdiff.mp x.2).2 (by simp [hval]), mem_univ _⟩⟩
        obtain ⟨p⟩ := hc' (toH a) (toH b)
        let fromH : {z : {z : V // z ∈ Hv} // z ∈ univ.erase c} →
            {z : V // z ∈ univ \ ({v, c0} : Finset V)} := fun z =>
          ⟨z.1.1, mem_sdiff.mpr ⟨mem_univ _, by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨(mem_erase.mp z.1.2).1, fun h => (mem_erase.mp z.2).1 (Subtype.ext h)⟩⟩⟩
        have hfrom : ∀ p q, (indSub H (univ.erase c)).Adj p q →
            (indSub G (univ \ ({v, c0} : Finset V))).Adj (fromH p) (fromH q) := fun _ _ h => h
        have hpa : fromH (toH a) = a := Subtype.ext rfl
        have hpb : fromH (toH b) = b := Subtype.ext rfl
        rw [← hpa, ← hpb]
        exact ⟨p.map ⟨fromH, @hfrom⟩⟩
      have hcard_er : 2 ≤ (univ.erase c).card := by
        rw [card_erase_of_mem (mem_univ c), card_univ, hHcard]
        omega
      exact ⟨c, exists_sep_of_cut hcard_er hHnc⟩
    let seps : Finset ({x : V // x ∈ Hv} × Finset {x : V // x ∈ Hv}) :=
      univ.filter (fun p => IsSep H p.1 p.2)
    have hseps_ne : seps.Nonempty := by
      rcases hHcut with ⟨c, A, hsep⟩
      exact ⟨(c, A), mem_filter.mpr ⟨mem_univ _, hsep⟩⟩
    obtain ⟨⟨c₁, A₁⟩, h1_mem, h1_min⟩ := exists_min_image seps (fun p => p.2.card) hseps_ne
    have hsep1 : IsSep H c₁ A₁ := (mem_filter.mp h1_mem).2
    let seps2 : Finset ({x : V // x ∈ Hv} × Finset {x : V // x ∈ Hv}) :=
      seps.filter (fun p => Disjoint p.2 (insert c₁ A₁))
    have hseps2_ne : seps2.Nonempty := by
      let B₁ := univ \ insert c₁ A₁
      have hB₁_sep : IsSep H c₁ B₁ := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rcases hsep1.2.2.1 with ⟨b, hb1, hb2⟩
          exact ⟨b, mem_sdiff.mpr ⟨mem_univ b, by simp [mem_insert, hb1, hb2]⟩⟩
        · simp [B₁]
        · rcases hsep1.1 with ⟨a, ha⟩
          exact ⟨a, by simp [B₁, ha], fun h => hsep1.2.1 (h ▸ ha)⟩
        · intro a ha b hb hbc hab
          have ha' := mem_sdiff.mp ha
          simp only [mem_insert, not_or] at ha'
          have hbA1 : b ∈ A₁ := by
            by_contra hbnot
            exact hb (mem_sdiff.mpr ⟨mem_univ b, by simp [mem_insert, hbc, hbnot]⟩)
          exact hsep1.2.2.2 b hbA1 a ha'.2.2 ha'.2.1 hab.symm
      refine ⟨(c₁, B₁), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hB₁_sep⟩, ?_⟩⟩
      exact disjoint_sdiff_self_left
    obtain ⟨⟨c₂, A₂⟩, h2_mem, h2_min⟩ := exists_min_image seps2 (fun p => p.2.card) hseps2_ne
    have hsep2 : IsSep H c₂ A₂ := (mem_filter.mp (mem_filter.mp h2_mem).1).2
    have hdisj21 : Disjoint A₂ (insert c₁ A₁) := (mem_filter.mp h2_mem).2
    have hH_minus_A1 : ∀ u ∈ A₁, (indSub H (univ.erase u)).Connected := by
      intro u hu
      by_contra hnc
      have hcard_er : 2 ≤ (univ.erase u).card := by
        rw [card_erase_of_mem (mem_univ u), card_univ, hHcard]; omega
      obtain ⟨X, hsepX⟩ := exists_sep_of_cut hcard_er hnc
      have hB1_conn : (indSub H (univ \ A₁)).Connected := connected_compl_of_sep hHconn hsep1
      have hc1_B1 : c₁ ∈ univ \ A₁ := mem_sdiff.mpr ⟨mem_univ c₁, hsep1.2.1⟩
      have hside : (∀ z ∈ univ \ A₁, z ∈ X) ∨ (∀ z ∈ univ \ A₁, z ∉ X) := by
        by_cases hcX : c₁ ∈ X
        · left
          intro z hz
          obtain ⟨p⟩ := hB1_conn ⟨c₁, hc1_B1⟩ ⟨z, hz⟩
          exact (walk_stays_in_side hu hsepX p).1 hcX
        · right
          intro z hz
          obtain ⟨p⟩ := hB1_conn ⟨c₁, hc1_B1⟩ ⟨z, hz⟩
          exact (walk_stays_in_side hu hsepX p).2 hcX
      rcases hside with hsub | hdisj
      · let Y := univ \ insert u X
        have hYsub : Y ⊆ A₁.erase u := by
          intro z hz
          have hz' := mem_sdiff.mp hz
          simp only [mem_insert, not_or] at hz'
          refine mem_erase.mpr ⟨hz'.2.1, ?_⟩
          by_contra hzA1
          exact hz'.2.2 (hsub z (mem_sdiff.mpr ⟨mem_univ z, hzA1⟩))
        have hYsep : IsSep H u Y := by
          refine ⟨?_, by simp [Y], ?_, ?_⟩
          · rcases hsepX.2.2.1 with ⟨b, hb1, hb2⟩
            exact ⟨b, mem_sdiff.mpr ⟨mem_univ b, by simp [mem_insert, hb1, hb2]⟩⟩
          · rcases hsepX.1 with ⟨a, ha⟩
            exact ⟨a, by simp [Y, ha], fun h => hsepX.2.1 (h ▸ ha)⟩
          · intro a ha b hb hbu hab
            have ha' := mem_sdiff.mp ha
            simp only [mem_insert, not_or] at ha'
            have hbX : b ∈ X := by
              by_contra hbnot
              exact hb (mem_sdiff.mpr ⟨mem_univ b, by simp [mem_insert, hbu, hbnot]⟩)
            exact hsepX.2.2.2 b hbX a ha'.2.2 ha'.2.1 hab.symm
        have hlt : Y.card < A₁.card := (card_le_card hYsub).trans_lt (card_erase_lt_of_mem hu)
        have hle := h1_min (u, Y) (mem_filter.mpr ⟨mem_univ _, hYsep⟩)
        dsimp only at hle
        omega
      · have hXsub : X ⊆ A₁.erase u := by
          intro z hz
          refine mem_erase.mpr ⟨fun h => hsepX.2.1 (h ▸ hz), ?_⟩
          by_contra hzA1
          exact hdisj z (mem_sdiff.mpr ⟨mem_univ z, hzA1⟩) hz
        have hlt : X.card < A₁.card := (card_le_card hXsub).trans_lt (card_erase_lt_of_mem hu)
        have hle := h1_min (u, X) (mem_filter.mpr ⟨mem_univ _, hsepX⟩)
        dsimp only at hle
        omega
    have hH_minus_A2 : ∀ w ∈ A₂, (indSub H (univ.erase w)).Connected := by
      intro w hw
      by_contra hnc
      have hcard_er : 2 ≤ (univ.erase w).card := by
        rw [card_erase_of_mem (mem_univ w), card_univ, hHcard]; omega
      obtain ⟨X, hsepX⟩ := exists_sep_of_cut hcard_er hnc
      have hB2_conn : (indSub H (univ \ A₂)).Connected := connected_compl_of_sep hHconn hsep2
      have hc2_B2 : c₂ ∈ univ \ A₂ := mem_sdiff.mpr ⟨mem_univ c₂, hsep2.2.1⟩
      have hside : (∀ z ∈ univ \ A₂, z ∈ X) ∨ (∀ z ∈ univ \ A₂, z ∉ X) := by
        by_cases hcX : c₂ ∈ X
        · left
          intro z hz
          obtain ⟨p⟩ := hB2_conn ⟨c₂, hc2_B2⟩ ⟨z, hz⟩
          exact (walk_stays_in_side hw hsepX p).1 hcX
        · right
          intro z hz
          obtain ⟨p⟩ := hB2_conn ⟨c₂, hc2_B2⟩ ⟨z, hz⟩
          exact (walk_stays_in_side hw hsepX p).2 hcX
      rcases hside with hsub | hdisj
      · let Y := univ \ insert w X
        have hYsub : Y ⊆ A₂.erase w := by
          intro z hz
          have hz' := mem_sdiff.mp hz
          simp only [mem_insert, not_or] at hz'
          refine mem_erase.mpr ⟨hz'.2.1, ?_⟩
          by_contra hzA2
          exact hz'.2.2 (hsub z (mem_sdiff.mpr ⟨mem_univ z, hzA2⟩))
        have hYsep : IsSep H w Y := by
          refine ⟨?_, by simp [Y], ?_, ?_⟩
          · rcases hsepX.2.2.1 with ⟨b, hb1, hb2⟩
            exact ⟨b, mem_sdiff.mpr ⟨mem_univ b, by simp [mem_insert, hb1, hb2]⟩⟩
          · rcases hsepX.1 with ⟨a, ha⟩
            exact ⟨a, by simp [Y, ha], fun h => hsepX.2.1 (h ▸ ha)⟩
          · intro a ha b hb hbw hab
            have ha' := mem_sdiff.mp ha
            simp only [mem_insert, not_or] at ha'
            have hbX : b ∈ X := by
              by_contra hbnot
              exact hb (mem_sdiff.mpr ⟨mem_univ b, by simp [mem_insert, hbw, hbnot]⟩)
            exact hsepX.2.2.2 b hbX a ha'.2.2 ha'.2.1 hab.symm
        have hYdisj : Disjoint Y (insert c₁ A₁) :=
          Disjoint.mono_left (hYsub.trans (erase_subset w A₂)) hdisj21
        have hlt : Y.card < A₂.card := (card_le_card hYsub).trans_lt (card_erase_lt_of_mem hw)
        have hle := h2_min (w, Y) (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hYsep⟩, hYdisj⟩)
        dsimp only at hle
        omega
      · have hXsub : X ⊆ A₂.erase w := by
          intro z hz
          refine mem_erase.mpr ⟨fun h => hsepX.2.1 (h ▸ hz), ?_⟩
          by_contra hzA2
          exact hdisj z (mem_sdiff.mpr ⟨mem_univ z, hzA2⟩) hz
        have hXdisj : Disjoint X (insert c₁ A₁) :=
          Disjoint.mono_left (hXsub.trans (erase_subset w A₂)) hdisj21
        have hlt : X.card < A₂.card := (card_le_card hXsub).trans_lt (card_erase_lt_of_mem hw)
        have hle := h2_min (w, X) (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hsepX⟩, hXdisj⟩)
        dsimp only at hle
        omega
    have hc2_not_A1 : c₂ ∉ A₁ := by
      intro hc2A1
      obtain ⟨a₂, ha₂⟩ := hsep2.1
      obtain ⟨b₂, hb₂_not, _⟩ := hsep2.2.2.1
      obtain ⟨p⟩ := hHconn a₂ b₂
      obtain ⟨x, hxA2, hxc2⟩ := exists_adj_to_cut hsep2 p ha₂ hb₂_not
      have hx_not : x ∉ insert c₁ A₁ := disjoint_left.mp hdisj21 hxA2
      simp only [mem_insert, not_or] at hx_not
      exact hsep1.2.2.2 c₂ hc2A1 x hx_not.2 hx_not.1 hxc2.symm
    have hv_adj_A1 : ∃ u' ∈ A₁, G.Adj v u'.1 := by
      by_contra hno
      push Not at hno
      obtain ⟨a₁, ha₁⟩ := hsep1.1
      have ha1_ne : a₁.1 ≠ c₁.1 := fun h => hsep1.2.1 (Subtype.ext h ▸ ha₁)
      have hv_ne : v ≠ c₁.1 := (mem_erase.mp c₁.2).1.symm
      obtain ⟨p⟩ := h2conn c₁.1 ⟨a₁.1, mem_erase.mpr ⟨ha1_ne, mem_univ _⟩⟩
        ⟨v, mem_erase.mpr ⟨hv_ne, mem_univ _⟩⟩
      have hstay : ∀ {x y : {z : V // z ∈ univ.erase c₁.1}}
          (q : (indSub G (univ.erase c₁.1)).Walk x y),
          (∃ a ∈ A₁, a.1 = x.1) → (∃ a ∈ A₁, a.1 = y.1) := by
        intro x y q
        induction q with
        | nil => exact id
        | @cons a b d hab q' ih =>
          rintro ⟨a', ha'A1, ha'eq⟩
          apply ih
          have hbv : b.1 ≠ v := by
            intro h
            exact hno a' ha'A1 (ha'eq ▸ h ▸ hab.symm)
          let b' : {z : V // z ∈ Hv} := ⟨b.1, mem_erase.mpr ⟨hbv, mem_univ _⟩⟩
          have hb'c1 : b' ≠ c₁ := fun h => (mem_erase.mp b.2).1 (congrArg Subtype.val h)
          have hb'A1 : b' ∈ A₁ := by
            by_contra hbnot
            have hadjH : H.Adj a' b' := by
              change G.Adj a'.1 b'.1
              rw [ha'eq]
              exact hab
            exact hsep1.2.2.2 a' ha'A1 b' hbnot hb'c1 hadjH
          exact ⟨b', hb'A1, rfl⟩
      obtain ⟨a', ha'A1, ha'v⟩ := hstay p ⟨a₁, ha₁, rfl⟩
      exact (mem_erase.mp a'.2).1 ha'v
    have hv_adj_A2 : ∃ w' ∈ A₂, G.Adj v w'.1 := by
      by_contra hno
      push Not at hno
      obtain ⟨a₂, ha₂⟩ := hsep2.1
      have ha2_ne : a₂.1 ≠ c₂.1 := fun h => hsep2.2.1 (Subtype.ext h ▸ ha₂)
      have hv_ne : v ≠ c₂.1 := (mem_erase.mp c₂.2).1.symm
      obtain ⟨p⟩ := h2conn c₂.1 ⟨a₂.1, mem_erase.mpr ⟨ha2_ne, mem_univ _⟩⟩
        ⟨v, mem_erase.mpr ⟨hv_ne, mem_univ _⟩⟩
      have hstay : ∀ {x y : {z : V // z ∈ univ.erase c₂.1}}
          (q : (indSub G (univ.erase c₂.1)).Walk x y),
          (∃ a ∈ A₂, a.1 = x.1) → (∃ a ∈ A₂, a.1 = y.1) := by
        intro x y q
        induction q with
        | nil => exact id
        | @cons a b d hab q' ih =>
          rintro ⟨a', ha'A2, ha'eq⟩
          apply ih
          have hbv : b.1 ≠ v := by
            intro h
            exact hno a' ha'A2 (ha'eq ▸ h ▸ hab.symm)
          let b' : {z : V // z ∈ Hv} := ⟨b.1, mem_erase.mpr ⟨hbv, mem_univ _⟩⟩
          have hb'c2 : b' ≠ c₂ := fun h => (mem_erase.mp b.2).1 (congrArg Subtype.val h)
          have hb'A2 : b' ∈ A₂ := by
            by_contra hbnot
            have hadjH : H.Adj a' b' := by
              change G.Adj a'.1 b'.1
              rw [ha'eq]
              exact hab
            exact hsep2.2.2.2 a' ha'A2 b' hbnot hb'c2 hadjH
          exact ⟨b', hb'A2, rfl⟩
      obtain ⟨a', ha'A2, ha'v⟩ := hstay p ⟨a₂, ha₂, rfl⟩
      exact (mem_erase.mp a'.2).1 ha'v
    obtain ⟨u', hu'A1, hvu'⟩ := hv_adj_A1
    obtain ⟨w', hw'A2, hvw'⟩ := hv_adj_A2
    have hw'_not : w' ∉ insert c₁ A₁ := disjoint_left.mp hdisj21 hw'A2
    simp only [mem_insert, not_or] at hw'_not
    have huw_ne : u'.1 ≠ w'.1 := fun h => hw'_not.2 (Subtype.ext h ▸ hu'A1)
    have huw_not_adj : ¬ G.Adj u'.1 w'.1 := hsep1.2.2.2 u' hu'A1 w' hw'_not.2 hw'_not.1
    let K : Finset V := univ \ ({u'.1, w'.1} : Finset V)
    have hc1K : c₁.1 ∈ K := by
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => hsep1.2.1 (Subtype.ext h.symm ▸ hu'A1),
             fun h => hw'_not.1 (Subtype.ext h.symm)⟩
    have hc2K : c₂.1 ∈ K := by
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => hc2_not_A1 (Subtype.ext h ▸ hu'A1),
             fun h => hsep2.2.1 (Subtype.ext h.symm ▸ hw'A2)⟩
    have liftH : ∀ {x y : {z : V // z ∈ Hv}} (p : H.Walk x y)
        (havoid : ∀ z ∈ p.support, z ≠ u' ∧ z ≠ w'),
        (indSub G K).Reachable
          ⟨x.1, mem_sdiff.mpr ⟨mem_univ _, by
            have hx := havoid x (Walk.start_mem_support p)
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h => hx.1 (Subtype.ext h), fun h => hx.2 (Subtype.ext h)⟩⟩⟩
          ⟨y.1, mem_sdiff.mpr ⟨mem_univ _, by
            have hy := havoid y (Walk.end_mem_support p)
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h => hy.1 (Subtype.ext h), fun h => hy.2 (Subtype.ext h)⟩⟩⟩ := by
      intro x y p havoid
      induction p with
      | nil => exact Reachable.refl _
      | @cons a b d hab q ih =>
        have ha := havoid a (by simp)
        have hb := havoid b (by simp [Walk.start_mem_support])
        have haK : a.1 ∈ K := mem_sdiff.mpr ⟨mem_univ _, by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun h => ha.1 (Subtype.ext h), fun h => ha.2 (Subtype.ext h)⟩⟩
        have hbK : b.1 ∈ K := mem_sdiff.mpr ⟨mem_univ _, by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun h => hb.1 (Subtype.ext h), fun h => hb.2 (Subtype.ext h)⟩⟩
        have hadj : (indSub G K).Adj ⟨a.1, haK⟩ ⟨b.1, hbK⟩ := hab
        exact hadj.reachable.trans (ih (fun z hz => havoid z (List.mem_cons_of_mem a hz)))
    have hreach_M : ∀ z : {x : V // x ∈ Hv}, z ∉ A₁ → z ∉ A₂ →
        ∃ hzK : z.1 ∈ K, (indSub G K).Reachable ⟨z.1, hzK⟩ ⟨c₁.1, hc1K⟩ := by
      intro z hz1 hz2
      obtain ⟨w0⟩ := hHconn z c₁
      let p := w0.toPath
      have hav1 : ∀ t ∈ p.1.support, t ∉ A₁ := path_avoids_sep hsep1 p.2 hz1 hsep1.2.1
      have hc1_not_A2 : c₁ ∉ A₂ := fun h => (disjoint_left.mp hdisj21 h) (mem_insert_self c₁ A₁)
      have hav2 : ∀ t ∈ p.1.support, t ∉ A₂ := path_avoids_sep hsep2 p.2 hz2 hc1_not_A2
      have hav : ∀ t ∈ p.1.support, t ≠ u' ∧ t ≠ w' := fun t ht =>
        ⟨fun h => hav1 t ht (h ▸ hu'A1), fun h => hav2 t ht (h ▸ hw'A2)⟩
      exact ⟨_, liftH p.1 hav⟩
    have hreach_A1 : ∀ z : {x : V // x ∈ Hv}, z ∈ A₁ → z ≠ u' →
        ∃ hzK : z.1 ∈ K, (indSub G K).Reachable ⟨z.1, hzK⟩ ⟨c₁.1, hc1K⟩ := by
      intro z hz1 hzu
      have hconn_u := hH_minus_A1 u' hu'A1
      have hc1_ne : c₁ ≠ u' := fun h => hsep1.2.1 (h ▸ hu'A1)
      obtain ⟨w0⟩ := hconn_u ⟨z, mem_erase.mpr ⟨hzu, mem_univ _⟩⟩
        ⟨c₁, mem_erase.mpr ⟨hc1_ne, mem_univ _⟩⟩
      let wH : H.Walk z c₁ := w0.map ⟨Subtype.val, fun h => h⟩
      let p := wH.toPath
      have hp_not_u : ∀ t ∈ p.1.support, t ≠ u' := by
        intro t ht
        have hmem := Walk.support_toPath_subset_support wH ht
        rw [Walk.support_map] at hmem
        rcases List.mem_map.mp hmem with ⟨t', _, rfl⟩
        exact (mem_erase.mp t'.2).1
      have hz_not_A2 : z ∉ A₂ := fun h => (disjoint_left.mp hdisj21 h) (mem_insert_of_mem hz1)
      have hc1_not_A2 : c₁ ∉ A₂ := fun h => (disjoint_left.mp hdisj21 h) (mem_insert_self c₁ A₁)
      have hp_not_A2 : ∀ t ∈ p.1.support, t ∉ A₂ := path_avoids_sep hsep2 p.2 hz_not_A2 hc1_not_A2
      have hav : ∀ t ∈ p.1.support, t ≠ u' ∧ t ≠ w' := fun t ht =>
        ⟨hp_not_u t ht, fun h => hp_not_A2 t ht (h ▸ hw'A2)⟩
      exact ⟨_, liftH p.1 hav⟩
    have hreach_c2_c1 : (indSub G K).Reachable ⟨c₂.1, hc2K⟩ ⟨c₁.1, hc1K⟩ := by
      obtain ⟨_, hr⟩ := hreach_M c₂ hc2_not_A1 hsep2.2.1
      exact hr
    have hreach_A2 : ∀ z : {x : V // x ∈ Hv}, z ∈ A₂ → z ≠ w' →
        ∃ hzK : z.1 ∈ K, (indSub G K).Reachable ⟨z.1, hzK⟩ ⟨c₁.1, hc1K⟩ := by
      intro z hz2 hzw
      have hconn_w := hH_minus_A2 w' hw'A2
      have hc2_ne : c₂ ≠ w' := fun h => hsep2.2.1 (h ▸ hw'A2)
      obtain ⟨w0⟩ := hconn_w ⟨z, mem_erase.mpr ⟨hzw, mem_univ _⟩⟩
        ⟨c₂, mem_erase.mpr ⟨hc2_ne, mem_univ _⟩⟩
      let wH : H.Walk z c₂ := w0.map ⟨Subtype.val, fun h => h⟩
      let p := wH.toPath
      have hp_not_w : ∀ t ∈ p.1.support, t ≠ w' := by
        intro t ht
        have hmem := Walk.support_toPath_subset_support wH ht
        rw [Walk.support_map] at hmem
        rcases List.mem_map.mp hmem with ⟨t', _, rfl⟩
        exact (mem_erase.mp t'.2).1
      have hz_not_A1 : z ∉ A₁ := fun h => (disjoint_left.mp hdisj21 hz2) (mem_insert_of_mem h)
      have hp_not_A1 : ∀ t ∈ p.1.support, t ∉ A₁ := path_avoids_sep hsep1 p.2 hz_not_A1 hc2_not_A1
      have hav : ∀ t ∈ p.1.support, t ≠ u' ∧ t ≠ w' := fun t ht =>
        ⟨fun h => hp_not_A1 t ht (h ▸ hu'A1), hp_not_w t ht⟩
      exact ⟨_, (liftH p.1 hav).trans hreach_c2_c1⟩
    have hreach_H : ∀ z : {x : V // x ∈ Hv}, z ≠ u' → z ≠ w' →
        ∀ hzK : z.1 ∈ K, (indSub G K).Reachable ⟨z.1, hzK⟩ ⟨c₁.1, hc1K⟩ := by
      intro z hzu hzw hzK
      by_cases hz1 : z ∈ A₁
      · obtain ⟨_, hr⟩ := hreach_A1 z hz1 hzu
        exact hr
      · by_cases hz2 : z ∈ A₂
        · obtain ⟨_, hr⟩ := hreach_A2 z hz2 hzw
          exact hr
        · obtain ⟨_, hr⟩ := hreach_M z hz1 hz2
          exact hr
    have hvK : v ∈ K := mem_sdiff.mpr ⟨mem_univ _, by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨(mem_erase.mp u'.2).1.symm, (mem_erase.mp w'.2).1.symm⟩⟩
    have hv_reach : (indSub G K).Reachable ⟨v, hvK⟩ ⟨c₁.1, hc1K⟩ := by
      have hnb_card : ((G.neighborFinset v) \ ({u'.1, w'.1} : Finset V)).card ≥ 1 := by
        rw [card_sdiff]
        have h1 : (({u'.1, w'.1} : Finset V) ∩ G.neighborFinset v).card ≤
            ({u'.1, w'.1} : Finset V).card := card_le_card inter_subset_left
        have h2 : ({u'.1, w'.1} : Finset V).card ≤ 2 := card_le_two
        have h3 : (G.neighborFinset v).card = r := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v]
        omega
      obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < ((G.neighborFinset v) \ ({u'.1, w'.1} : Finset V)).card)
      have hy_sdiff := mem_sdiff.mp hy
      have hvy : G.Adj v y := (mem_neighborFinset G v y).mp hy_sdiff.1
      have hyv : y ≠ v := hvy.ne.symm
      have hyK : y ∈ K := mem_sdiff.mpr ⟨mem_univ _, hy_sdiff.2⟩
      let y' : {x : V // x ∈ Hv} := ⟨y, mem_erase.mpr ⟨hyv, mem_univ _⟩⟩
      have hyu : y' ≠ u' := fun h => by
        have hval : y = u'.1 := congrArg Subtype.val h
        exact hy_sdiff.2 (by simp [hval])
      have hyw : y' ≠ w' := fun h => by
        have hval : y = w'.1 := congrArg Subtype.val h
        exact hy_sdiff.2 (by simp [hval])
      have hadj : (indSub G K).Adj ⟨v, hvK⟩ ⟨y, hyK⟩ := hvy
      exact hadj.reachable.trans (hreach_H y' hyu hyw hyK)
    have hKconn : (indSub G K).Connected := by
      have : Nonempty {z : V // z ∈ K} := ⟨⟨c₁.1, hc1K⟩⟩
      refine ⟨fun a b => ?_⟩
      have hall : ∀ x : {z : V // z ∈ K}, (indSub G K).Reachable x ⟨c₁.1, hc1K⟩ := by
        intro x
        by_cases hxv : x.1 = v
        · have : x = ⟨v, hvK⟩ := Subtype.ext hxv
          rw [this]
          exact hv_reach
        · let x' : {z : V // z ∈ Hv} := ⟨x.1, mem_erase.mpr ⟨hxv, mem_univ _⟩⟩
          have hx_not := (mem_sdiff.mp x.2).2
          simp only [mem_insert, mem_singleton, not_or] at hx_not
          have hxu : x' ≠ u' := fun h => hx_not.1 (congrArg Subtype.val h)
          have hxw : x' ≠ w' := fun h => hx_not.2 (congrArg Subtype.val h)
          exact hreach_H x' hxu hxw x.2
      exact (hall a).trans (hall b).symm
    exact ⟨u'.1, v, w'.1, hvu'.symm, hvw'.symm, huw_ne, huw_not_adj, hKconn⟩

/- ### Part 5: Brooks' Theorem -/

private lemma brooks {r : ℕ} (hr : 3 ≤ r) :
    ∀ n : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = n →
      (∀ x : V, G.degree x ≤ r) →
      CliqueFreeFin G (r + 1) →
      Colorable G r := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G hcard hdeg hcf
    classical
    by_cases hemp : IsEmpty V
    · exact ⟨fun x => hemp.elim x, fun x => hemp.elim x⟩
    · rw [not_isEmpty_iff] at hemp
      by_cases hconn : G.Connected
      · by_cases hlt : ∃ v₀ : V, G.degree v₀ < r
        · obtain ⟨v₀, hv₀⟩ := hlt
          exact colorable_of_every_comp_deg_lt (by omega) n G hcard hdeg
            (fun u => ⟨v₀, hconn u v₀, hv₀⟩)
        · push Not at hlt
          have hreg : ∀ x : V, G.degree x = r := fun x => le_antisymm (hdeg x) (hlt x)
          have hcard_ge : r + 2 ≤ Fintype.card V := card_ge_of_reg_cliqueFree hreg hcf
          by_cases h2conn : ∀ x : V, (indSub G (univ.erase x)).Connected
          · obtain ⟨u, v, w, huv, hwv, huw_ne, huw, hKconn⟩ :=
              exists_good_cherry hr hconn h2conn hreg hcf
            exact colorable_of_good_cherry (by omega) hdeg huv hwv huw_ne huw hKconn
          · push Not at h2conn
            obtain ⟨x, hxnc⟩ := h2conn
            have hcard_er : 2 ≤ (univ.erase x).card := by
              rw [card_erase_of_mem (mem_univ x), card_univ]; omega
            obtain ⟨A, hsep⟩ := exists_sep_of_cut hcard_er hxnc
            let S1 : Finset V := insert x A
            let S2 : Finset V := univ \ A
            have hS1_lt : Fintype.card {z : V // z ∈ S1} < n := by
              rw [Fintype.card_coe, ← hcard]
              obtain ⟨b, hbA, hbx⟩ := hsep.2.2.1
              have hssub : S1 ⊂ univ := by
                rw [ssubset_iff_of_subset (subset_univ _)]
                exact ⟨b, mem_univ b, by simp [S1, mem_insert, hbx, hbA]⟩
              exact card_lt_card hssub
            have hS2_lt : Fintype.card {z : V // z ∈ S2} < n := by
              rw [Fintype.card_coe, ← hcard]
              obtain ⟨a, haA⟩ := hsep.1
              have hssub : S2 ⊂ univ := by
                rw [ssubset_iff_of_subset (subset_univ _)]
                exact ⟨a, mem_univ a, by simp [S2, haA]⟩
              exact card_lt_card hssub
            obtain ⟨c1, hc1⟩ := ih _ hS1_lt (indSub G S1) rfl
              (fun z => (deg_indSub_le G S1 z).trans (hdeg z.1))
              (cliqueFree_indSub hcf S1)
            obtain ⟨c2, hc2⟩ := ih _ hS2_lt (indSub G S2) rfl
              (fun z => (deg_indSub_le G S2 z).trans (hdeg z.1))
              (cliqueFree_indSub hcf S2)
            have hxS1 : x ∈ S1 := mem_insert_self x A
            have hxS2 : x ∈ S2 := mem_sdiff.mpr ⟨mem_univ x, hsep.2.1⟩
            let σ : Equiv.Perm (Fin r) := Equiv.swap (c2 ⟨x, hxS2⟩) (c1 ⟨x, hxS1⟩)
            refine ⟨fun z => if hz : z ∈ A then c1 ⟨z, mem_insert_of_mem hz⟩
                else σ (c2 ⟨z, mem_sdiff.mpr ⟨mem_univ z, hz⟩⟩), ?_⟩
            intro a b hab
            by_cases ha : a ∈ A
            · by_cases hb : b ∈ A
              · simp only [dif_pos ha, dif_pos hb]
                exact hc1 ⟨a, mem_insert_of_mem ha⟩ ⟨b, mem_insert_of_mem hb⟩ hab
              · have hbx : b = x := by
                  by_contra hne
                  exact hsep.2.2.2 a ha b hb hne hab
                subst hbx
                simp only [dif_pos ha, dif_neg hsep.2.1, σ, Equiv.swap_apply_left]
                exact hc1 ⟨a, mem_insert_of_mem ha⟩ ⟨b, hxS1⟩ hab
            · by_cases hb : b ∈ A
              · have hax : a = x := by
                  by_contra hne
                  exact hsep.2.2.2 b hb a ha hne hab.symm
                subst hax
                simp only [dif_neg hsep.2.1, dif_pos hb, σ, Equiv.swap_apply_left]
                exact hc1 ⟨a, hxS1⟩ ⟨b, mem_insert_of_mem hb⟩ hab
              · simp only [dif_neg ha, dif_neg hb]
                intro heq
                exact hc2 ⟨a, mem_sdiff.mpr ⟨mem_univ a, ha⟩⟩
                  ⟨b, mem_sdiff.mpr ⟨mem_univ b, hb⟩⟩ hab (σ.injective heq)
      · obtain ⟨A, hAne, hBne, hno⟩ := exists_clopen_of_not_connected hconn
        let B := univ \ A
        have hA_lt : Fintype.card {z : V // z ∈ A} < n := by
          rw [Fintype.card_coe, ← hcard]
          obtain ⟨b, hb⟩ := hBne
          have hssub : A ⊂ univ := by
            rw [ssubset_iff_of_subset (subset_univ _)]
            exact ⟨b, mem_univ b, (mem_sdiff.mp hb).2⟩
          exact card_lt_card hssub
        have hB_lt : Fintype.card {z : V // z ∈ B} < n := by
          rw [Fintype.card_coe, ← hcard]
          obtain ⟨a, ha⟩ := hAne
          have hssub : B ⊂ univ := by
            rw [ssubset_iff_of_subset (subset_univ _)]
            exact ⟨a, mem_univ a, by simp [B, ha]⟩
          exact card_lt_card hssub
        obtain ⟨c1, hc1⟩ := ih _ hA_lt (indSub G A) rfl
          (fun z => (deg_indSub_le G A z).trans (hdeg z.1))
          (cliqueFree_indSub hcf A)
        obtain ⟨c2, hc2⟩ := ih _ hB_lt (indSub G B) rfl
          (fun z => (deg_indSub_le G B z).trans (hdeg z.1))
          (cliqueFree_indSub hcf B)
        refine ⟨fun z => if hz : z ∈ A then c1 ⟨z, hz⟩
            else c2 ⟨z, mem_sdiff.mpr ⟨mem_univ z, hz⟩⟩, ?_⟩
        intro a b hab
        by_cases ha : a ∈ A
        · by_cases hb : b ∈ A
          · simp only [dif_pos ha, dif_pos hb]
            exact hc1 ⟨a, ha⟩ ⟨b, hb⟩ hab
          · exact False.elim (hno a ha b (mem_sdiff.mpr ⟨mem_univ b, hb⟩) hab)
        · by_cases hb : b ∈ A
          · exact False.elim (hno b hb a (mem_sdiff.mpr ⟨mem_univ a, ha⟩) hab.symm)
          · simp only [dif_neg ha, dif_neg hb]
            exact hc2 ⟨a, mem_sdiff.mpr ⟨mem_univ a, ha⟩⟩
              ⟨b, mem_sdiff.mpr ⟨mem_univ b, hb⟩⟩ hab

/- ### Part 6: Assembly for `Erdos617.erdos_617.R3.H1` -/

private theorem main : OMA.R_Erdos617_erdos_617_R3.H1 := by
  intro r hr V _ _ hcard adj hreg
  classical
  let G : SimpleGraph V :=
    { Adj := fun x y => x ≠ y ∧ adj s(x, y) = true
      symm := ⟨fun x y h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  by_cases hcl : ∃ S : Finset V, S.card = r + 1 ∧ G.IsClique (S : Set V)
  · obtain ⟨S, hScard, hScl⟩ := hcl
    refine ⟨S, true, hScard, ?_⟩
    intro u hu v hv huv
    exact (hScl hu hv huv).2
  · have hcf : CliqueFreeFin G (r + 1) := fun S hS h => hcl ⟨S, hS, h⟩
    obtain ⟨c, hc⟩ := brooks hr (r ^ 2 + 1) G hcard (fun x => by
      apply le_of_eq
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      convert hreg x using 1
      congr 1
      ext y
      simp only [mem_neighborFinset, mem_filter, mem_erase, mem_univ, and_true, G]
      exact ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩) hcf
    have hsum : ∑ i : Fin r, (univ.filter (fun x : V => c x = i)).card = r ^ 2 + 1 := by
      rw [← card_eq_sum_card_fiberwise (f := c) (t := univ) (fun _ _ => mem_univ _), card_univ, hcard]
    have hex : ∃ i : Fin r, r + 1 ≤ (univ.filter (fun x : V => c x = i)).card := by
      by_contra hall
      push Not at hall
      have hle : ∑ i : Fin r, (univ.filter (fun x : V => c x = i)).card ≤ ∑ _i : Fin r, r :=
        sum_le_sum (fun i _ => Nat.le_of_lt_succ (hall i))
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hle
      rw [hsum] at hle
      nlinarith
    obtain ⟨i, hi⟩ := hex
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hi
    refine ⟨S, false, hScard, ?_⟩
    intro u hu v hv huv
    have hu' : c u = i := (mem_filter.mp (hSsub hu)).2
    have hv' : c v = i := (mem_filter.mp (hSsub hv)).2
    have hnot : ¬ G.Adj u v := fun hadj => hc u v hadj (hu'.trans hv'.symm)
    cases h : adj s(u, v)
    · rfl
    · exact False.elim (hnot ⟨huv, h⟩)

end OMA.Erdos617R3H1

theorem OMA.solution : OMA.R_Erdos617_erdos_617_R3.H1 := OMA.Erdos617R3H1.main
