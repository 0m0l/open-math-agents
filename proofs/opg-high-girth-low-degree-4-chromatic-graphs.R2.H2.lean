import OMAReductions.R_opg_high_girth_low_degree_4_chromatic_graphs_R2
import Mathlib

/-!
Color-preserving quartic completion. First double the graph up to four times,
matching corresponding deficient vertices. These new edges need not preserve
girth. Next take binary edge lifts, with a separate bit for each unprotected
edge and no voltage on protected edges. The protected graph is a union of
copies of the starting graph. A short cycle in a lift would project to a
nonbacktracking closed walk. If it uses a new edge, an edge repeats in the
projection, so its supporting graph contains a strictly shorter cycle.
The projected-walk and binary-voltage arguments adapt the formal-papers
EdgeLift development:
https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Combinatorics/SimpleGraph/EdgeLift.lean
-/
namespace OMAQuartic

open SimpleGraph

private def layers {V T : Type} (P : SimpleGraph V) : SimpleGraph (V × T) where
  Adj a b := P.Adj a.1 b.1 ∧ a.2 = b.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => P.irrefl h.1⟩

private def layerIn {V T : Type} (P : SimpleGraph V) (t : T) : P →g layers (T := T) P where
  toFun v := (v,t)
  map_rel' h := ⟨h,rfl⟩

private def layerProj {V T : Type} (P : SimpleGraph V) : layers (T := T) P →g P where
  toFun := Prod.fst
  map_rel' h := h.1

private lemma chain_projection {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}
    (f : F →g G) (hinj : ∀ {a b d}, F.Adj b a → F.Adj b d → f a = f d → a = d)
    {x y : U} (w : F.Walk x y) (hchain : List.IsChain (· ≠ ·) w.edges) :
    List.IsChain (· ≠ ·) (w.map f).edges := by
  induction w with
  | nil => simp
  | @cons a b c h₁ w' ih =>
    cases w' with
    | nil =>
      rw [Walk.map_cons, Walk.map_nil, Walk.edges_cons, Walk.edges_nil]
      exact List.isChain_singleton _
    | @cons _ d _ h₂ w'' =>
      rw [Walk.edges_cons, Walk.edges_cons, List.isChain_cons_cons] at hchain
      have ih' := ih (by rw [Walk.edges_cons]; exact hchain.2)
      rw [Walk.map_cons, Walk.edges_cons] at ih'
      rw [Walk.map_cons, Walk.map_cons, Walk.edges_cons, Walk.edges_cons,
        List.isChain_cons_cons]
      refine ⟨fun heq => ?_, ih'⟩
      rcases Sym2.eq_iff.mp heq with ⟨hab, _⟩ | ⟨had, _⟩
      · exact (f.map_adj h₁).ne hab
      · have had' : a = d := hinj h₁.symm h₂ had
        exact hchain.1 (by rw [had', Sym2.eq_swap])

private lemma girth_le_edge_support {V : Type} (G : SimpleGraph V) [DecidableEq V]
    {v : V} (r : G.Walk v v) (hn : 0 < r.length)
    (hchain : List.IsChain (· ≠ ·) r.edges) :
    G.egirth ≤ (r.edges.toFinset.card : ℕ∞) := by
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (r.edges.toFinset : Set (Sym2 V))
  have hH_le : H ≤ G := fun a b hab => by
    rw [fromEdgeSet_adj, Finset.mem_coe, List.mem_toFinset] at hab
    exact G.mem_edgeSet.mp (r.edges_subset_edgeSet hab.1)
  have hH_edgeSet : H.edgeSet = (r.edges.toFinset : Set (Sym2 V)) := by
    rw [edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    intro e he hdiag
    rw [Finset.mem_coe, List.mem_toFinset] at he
    exact G.not_isDiag_of_mem_edgeSet (r.edges_subset_edgeSet he) hdiag
  have hH_not_acyc : ¬ H.IsAcyclic := by
    intro hHa
    have hrH : ∀ e ∈ r.edges, e ∈ H.edgeSet := fun e he => by
      rw [hH_edgeSet, Finset.mem_coe, List.mem_toFinset]; exact he
    let rH := r.transfer H hrH
    have hchain_rH : List.IsChain (· ≠ ·) rH.edges := by
      rw [Walk.edges_transfer]; exact hchain
    have hp : rH.IsPath := (hHa.isPath_iff_isChain rH).mpr hchain_rH
    have hzero := Walk.Nil.length_eq_zero (Walk.isPath_iff_nil.mp hp)
    rw [Walk.length_transfer] at hzero
    omega
  unfold SimpleGraph.IsAcyclic at hH_not_acyc
  push Not at hH_not_acyc
  obtain ⟨w₀, γ, hγ⟩ := hH_not_acyc
  let _ : Fintype H.edgeSet := Set.Finite.fintype (by
    rw [hH_edgeSet]; exact r.edges.toFinset.finite_toSet)
  have hH_card : H.edgeFinset.card = r.edges.toFinset.card := by
    have hset : H.edgeFinset = r.edges.toFinset := by
      ext e; simp [mem_edgeFinset, hH_edgeSet]
    rw [hset]
  have hγ_le_edges : γ.length ≤ r.edges.toFinset.card := by
    rw [← hH_card]; exact hγ.isTrail.length_le_card_edgeFinset
  exact (hγ.mapLe hH_le).egirth_le_length.trans (by simpa using hγ_le_edges)

private lemma layers_girth {V T : Type} (G : SimpleGraph V) :
    G.egirth ≤ (layers (T := T) G).egirth := by
  classical
  rw [le_egirth]
  intro v w hw
  let r := w.map (layerProj G)
  have hn : 0 < r.length := by simpa [r] using hw.three_le_length.trans_lt' (by decide : 0 < 3)
  have hlocal : ∀ {a b d : V × T}, (layers G).Adj b a → (layers G).Adj b d →
      layerProj G a = layerProj G d → a = d :=
    fun ha hd he => Prod.ext he (ha.2.symm.trans hd.2)
  have hc := chain_projection (layerProj G) @hlocal w hw.isTrail.edges_nodup.isChain
  have bound := girth_le_edge_support G r hn hc
  have card : r.edges.toFinset.card ≤ w.length := by
    simpa [r] using r.edges.toFinset_card_le
  exact bound.trans (by simpa using card)

private def bump {V : Type} (G : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj a b := (layers G).Adj a b ∨
    (a.1 = b.1 ∧ a.2 ≠ b.2 ∧ Nat.card (G.neighborSet a.1) < 4)
  symm := ⟨by
    intro a b h
    rcases h with h | ⟨e, h, hlt⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨e.symm, Ne.symm h, e ▸ hlt⟩⟩
  loopless := ⟨by
    intro a h
    exact h.elim (fun h => G.irrefl h.1) (fun h => h.2.1 rfl)⟩

private lemma bump_layers {V : Type} (G : SimpleGraph V) :
    layers G ≤ bump G := fun _ _ h => Or.inl h

private lemma bump_degree {V : Type} [Finite V] (G : SimpleGraph V) (a : V × Bool) :
    Nat.card ((bump G).neighborSet a) =
      Nat.card (G.neighborSet a.1) + if Nat.card (G.neighborSet a.1) < 4 then 1 else 0 := by
  classical
  let D := {b : Unit // Nat.card (G.neighborSet a.1) < 4}
  let embed : G.neighborSet a.1 ⊕ D → (bump G).neighborSet a := Sum.elim
    (fun z => ⟨(z.1, a.2), Or.inl ⟨z.2, rfl⟩⟩)
    (fun z => ⟨(a.1, !a.2), Or.inr ⟨rfl, by change a.2 ≠ (!a.2); cases a.2 <;> decide, z.2⟩⟩)
  have adj (x : (bump G).neighborSet a) :
      (G.Adj a.1 x.1.1 ∧ a.2 = x.1.2) ∨
      (a.1 = x.1.1 ∧ a.2 ≠ x.1.2 ∧ Nat.card (G.neighborSet a.1) < 4) := x.2
  have hs : Function.Surjective embed := by
    intro x
    rcases adj x with ⟨h, e⟩ | ⟨e, h, d⟩
    · exact ⟨Sum.inl ⟨_,h⟩, Subtype.ext (Prod.ext rfl e)⟩
    · have hnot : (!a.2) = x.1.2 := by
        cases h1 : a.2 <;> cases h2 : x.1.2 <;> simp_all
      exact ⟨Sum.inr ⟨(),d⟩, Subtype.ext (Prod.ext e hnot)⟩
  have hi : Function.Injective embed := by
    intro x y he
    have ef := congrArg (fun z : (bump G).neighborSet a => z.1.1) he
    have es := congrArg (fun z : (bump G).neighborSet a => z.1.2) he
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext ef)
      | inr y => change a.2 = !a.2 at es; cases hh : a.2 <;> simp [hh] at es
    | inr x =>
      cases y with
      | inl y => change (!a.2) = a.2 at es; cases hh : a.2 <;> simp [hh] at es
      | inr y => exact congrArg Sum.inr (Subsingleton.elim _ _)
  rw [← Nat.card_congr (Equiv.ofBijective embed ⟨hi,hs⟩), Nat.card_sum]
  congr 1
  by_cases h : Nat.card (G.neighborSet a.1) < 4
  · rw [if_pos h]
    exact Nat.card_of_subsingleton (⟨(),h⟩ : D)
  · rw [if_neg h]
    let _ : IsEmpty D := ⟨fun x => h x.2⟩
    simp

private lemma bump_color {V : Type} {G : SimpleGraph V} (hc : G.Colorable 4) :
    (bump G).Colorable 4 := by
  obtain ⟨c⟩ := hc
  refine ⟨Coloring.mk (fun v => if v.2 then c v.1 + 1 else c v.1) ?_⟩
  intro a b h
  change (G.Adj a.1 b.1 ∧ a.2 = b.2) ∨ _ at h
  rcases h with ⟨h, e⟩ | ⟨e, h, _⟩
  · rw [e]
    have hn := c.valid h
    cases b.2 <;> simpa using hn
  · have hn : ∀ t : Fin 4, t + 1 ≠ t := by decide
    rw [e]
    cases ha : a.2 <;> cases hb : b.2 <;> simp_all [Ne.symm (hn (c b.1))]

private theorem initial {V : Type} [Finite V] (G : SimpleGraph V) (g : ℕ)
    (hmax : ∀ v, Nat.card (G.neighborSet v) ≤ 4) (hg : (g : ℕ∞) ≤ G.egirth)
    (hc : G.Colorable 4) :
    ∀ d : ℕ, d ≤ 4 → ∃ (W : Type) (_ : Fintype W) (P F : SimpleGraph W),
      P ≤ F ∧ (g : ℕ∞) ≤ P.egirth ∧ F.Colorable 4 ∧ Nonempty (G →g P) ∧
      ∀ v, d ≤ Nat.card (F.neighborSet v) ∧ Nat.card (F.neighborSet v) ≤ 4 := by
  classical
  intro d
  induction d with
  | zero =>
    intro _
    exact ⟨V, Fintype.ofFinite V, G, G, le_rfl, hg, hc, ⟨Hom.id⟩,
      fun v => ⟨Nat.zero_le _, hmax v⟩⟩
  | succ d ih =>
    intro hd
    obtain ⟨W, inst, P, F, hPF, hPg, hFc, ⟨f⟩, hF⟩ := ih (by omega)
    let _ : Fintype W := inst
    refine ⟨W × Bool, inferInstance, layers P, bump F, ?_, hPg.trans (layers_girth P),
      bump_color hFc, ⟨(layerIn P false).comp f⟩, ?_⟩
    · intro a b hab
      exact bump_layers F ⟨hPF hab.1, hab.2⟩
    · intro v
      rw [bump_degree]
      have hv := hF v.1
      split_ifs <;> omega

private def marks {V : Type} (P F : SimpleGraph V) : Set (Sym2 V) :=
  F.edgeSet \ P.edgeSet

private def volt {V : Type} (P F : SimpleGraph V) :
    SimpleGraph (V × (marks P F → Bool)) where
  Adj a b := F.Adj a.1 b.1 ∧ ∀ e : marks P F,
    ((e : Sym2 V) = s(a.1,b.1) → b.2 e = !a.2 e) ∧
    ((e : Sym2 V) ≠ s(a.1,b.1) → b.2 e = a.2 e)
  symm := ⟨fun a b h => ⟨h.1.symm, fun e => ⟨fun he => by
    rw [Sym2.eq_swap] at he
    rw [(h.2 e).1 he, Bool.not_not], fun he => by
    rw [Sym2.eq_swap] at he
    exact ((h.2 e).2 he).symm⟩⟩⟩
  loopless := ⟨fun _ h => F.irrefl h.1⟩

private def voltProj {V : Type} (P F : SimpleGraph V) : volt P F →g F where
  toFun := Prod.fst
  map_rel' h := h.1

private noncomputable def voltNext {V : Type} (P F : SimpleGraph V)
    (a : V × (marks P F → Bool)) (b : V) : V × (marks P F → Bool) :=
  let _ : DecidableEq V := Classical.decEq V
  (b, fun e => if (e : Sym2 V) = s(a.1,b) then !a.2 e else a.2 e)

private lemma volt_adj {V : Type} {P F : SimpleGraph V}
    {a b : V × (marks P F → Bool)} :
    (volt P F).Adj a b ↔ F.Adj a.1 b.1 ∧ b = voltNext P F a b.1 := by
  classical
  constructor
  · intro h
    refine ⟨h.1, Prod.ext rfl (funext fun e => ?_)⟩
    change b.2 e = if (e : Sym2 V) = s(a.1,b.1) then !a.2 e else a.2 e
    split_ifs with he
    · exact (h.2 e).1 he
    · exact (h.2 e).2 he
  · rintro ⟨hab, heq⟩
    refine ⟨hab, fun e => ⟨fun he => ?_, fun he => ?_⟩⟩
    · have h := congrArg (fun z : V × (marks P F → Bool) => z.2 e) heq
      simpa [voltNext, he] using h
    · have h := congrArg (fun z : V × (marks P F → Bool) => z.2 e) heq
      simpa [voltNext, he] using h

private lemma volt_local {V : Type} {P F : SimpleGraph V}
    {a b d : V × (marks P F → Bool)}
    (ha : (volt P F).Adj b a) (hd : (volt P F).Adj b d)
    (he : voltProj P F a = voltProj P F d) : a = d :=
  (volt_adj.mp ha).2.trans (by rw [show a.1 = d.1 from he]; exact (volt_adj.mp hd).2.symm)

private lemma volt_degree {V : Type} (P F : SimpleGraph V) (a : V × (marks P F → Bool)) :
    Nat.card ((volt P F).neighborSet a) = Nat.card (F.neighborSet a.1) := by
  apply Nat.card_congr
  exact {
    toFun := fun b => ⟨b.1.1, (volt_adj.mp b.2).1⟩
    invFun := fun b => ⟨voltNext P F a b.1, volt_adj.mpr ⟨b.2, rfl⟩⟩
    left_inv := fun b => Subtype.ext (volt_adj.mp b.2).2.symm
    right_inv := fun _ => Subtype.ext rfl
  }

private lemma layers_volt {V : Type} {P F : SimpleGraph V} (hPF : P ≤ F) :
    layers P ≤ volt P F := by
  intro a b h
  refine ⟨hPF h.1, fun e => ⟨fun he => ?_, fun _ => ?_⟩⟩
  · exact (e.2.2 (he ▸ P.mem_edgeSet.mpr h.1)).elim
  · rw [h.2]

private lemma volt_color {V : Type} (P F : SimpleGraph V) (hc : F.Colorable 4) :
    (volt P F).Colorable 4 := by
  obtain ⟨c⟩ := hc
  exact ⟨Coloring.mk (fun v => c v.1) (fun h => c.valid h.1)⟩

private lemma xor_cons {α : Type} [DecidableEq α] (b : Bool) (x y : α) (l : List α) :
    Bool.xor (if y = x then !b else b) (decide (l.count y % 2 = 1)) =
      Bool.xor b (decide ((x :: l).count y % 2 = 1)) := by
  rw [List.count_cons]
  by_cases hyx : y = x
  · subst hyx
    simp only [ite_true, beq_self_eq_true]
    rcases Nat.mod_two_eq_zero_or_one (l.count y) with h | h <;>
      cases b <;> simp [h, Nat.add_mod]
  · simp [hyx, Ne.symm hyx]

private lemma voltage {V : Type} {P F : SimpleGraph V} [DecidableEq V]
    {a b : V × (marks P F → Bool)} (w : (volt P F).Walk a b) (e : marks P F) :
    b.2 e = Bool.xor (a.2 e)
      (decide ((w.map (voltProj P F)).edges.count (e : Sym2 V) % 2 = 1)) := by
  induction w with
  | nil => simp
  | @cons a b c hab q ih =>
    have hstep : b.2 e = if (e : Sym2 V) = s(a.1,b.1) then !a.2 e else a.2 e := by
      split_ifs with he
      · exact (hab.2 e).1 he
      · exact (hab.2 e).2 he
    have hedges : ((Walk.cons hab q).map (voltProj P F)).edges =
        s(a.1,b.1) :: (q.map (voltProj P F)).edges := rfl
    rw [ih, hstep, hedges, xor_cons]

private lemma volt_girth {V : Type} {P F : SimpleGraph V} {d : ℕ}
    (hP : ((d+1 : ℕ) : ℕ∞) ≤ P.egirth) (hF : (d : ℕ∞) ≤ F.egirth) :
    ((d+1 : ℕ) : ℕ∞) ≤ (volt P F).egirth := by
  classical
  rw [le_egirth]
  intro a w hw
  let r := w.map (voltProj P F)
  have length_eq : r.length = w.length := Walk.length_map _ _
  have hn : 0 < r.length := by have := hw.three_le_length; omega
  have hc : List.IsChain (· ≠ ·) r.edges :=
    chain_projection (voltProj P F) (fun ha hd he => volt_local ha hd he) w hw.isTrail.edges_nodup.isChain
  have hcard : r.edges.toFinset.card ≤ r.length := by
    simpa using r.edges.toFinset_card_le
  by_cases hp : ∀ e ∈ r.edges, e ∈ P.edgeSet
  · let rP := r.transfer P hp
    have hcp : List.IsChain (· ≠ ·) rP.edges := by simpa [rP] using hc
    have hnp : 0 < rP.length := by simpa [rP] using hn
    have h := hP.trans (girth_le_edge_support P rP hnp hcp)
    rw [show rP.edges = r.edges from Walk.edges_transfer _ _] at h
    exact h.trans (by rw [← length_eq]; exact_mod_cast hcard)
  · push_neg at hp
    obtain ⟨e, he, heP⟩ := hp
    let j : marks P F := ⟨e, r.edges_subset_edgeSet he, heP⟩
    have hcount : r.edges.count e ≠ 1 := by
      intro ht
      have hh := voltage w j
      change a.2 j = Bool.xor (a.2 j) (decide (r.edges.count e % 2 = 1)) at hh
      rw [ht] at hh
      cases hbit : a.2 j <;> simp [hbit] at hh
    have hne : r.edges.toFinset.card ≠ r.length := by
      intro heq
      have hs : ((r.edges : Multiset (Sym2 V)).toFinset).card =
          (r.edges : Multiset (Sym2 V)).card := heq.trans r.length_edges.symm
      have ht := Multiset.toFinset_card_eq_card_iff_nodup.mp hs
      exact hcount (List.nodup_iff_count_eq_one.mp (show r.edges.Nodup from ht) e he)
    have hsmall := Nat.lt_of_le_of_ne hcard hne
    have hd : (d : ℕ∞) ≤ (r.edges.toFinset.card : ℕ∞) :=
      hF.trans (girth_le_edge_support F r hn hc)
    have hd' : d ≤ r.edges.toFinset.card := by exact_mod_cast hd
    exact_mod_cast (show d+1 ≤ w.length by omega)

private theorem raiseGirth {V : Type} (G : SimpleGraph V) (g : ℕ) :
    ∀ d : ℕ, d ≤ g → ∀ (W : Type) [Fintype W] (P F : SimpleGraph W),
      P ≤ F → (g : ℕ∞) ≤ P.egirth → (d : ℕ∞) ≤ F.egirth → F.Colorable 4 →
      (∀ w, Nat.card (F.neighborSet w) = 4) → Nonempty (G →g P) →
      ∃ (X : Type) (_ : Fintype X) (K : SimpleGraph X) (_ : DecidableRel K.Adj),
        K.IsRegularOfDegree 4 ∧ (g : ℕ∞) ≤ K.egirth ∧ K.Colorable 4 ∧ Nonempty (G →g K) := by
  classical
  have build : ∀ k : ℕ, ∀ (d : ℕ), d + k = g →
      ∀ (W : Type) [Fintype W] (P F : SimpleGraph W),
      P ≤ F → (g : ℕ∞) ≤ P.egirth → (d : ℕ∞) ≤ F.egirth → F.Colorable 4 →
      (∀ w, Nat.card (F.neighborSet w) = 4) → Nonempty (G →g P) →
      ∃ (X : Type) (_ : Fintype X) (K : SimpleGraph X) (_ : DecidableRel K.Adj),
        K.IsRegularOfDegree 4 ∧ (g : ℕ∞) ≤ K.egirth ∧ K.Colorable 4 ∧ Nonempty (G →g K) := by
    intro k
    induction k with
    | zero =>
      intro d hd W inst P F hPF hP hF hc hdeg ⟨f⟩
      have de : d = g := by omega
      refine ⟨W, inst, F, Classical.decRel _, ?_, de ▸ hF, hc, ⟨(Hom.ofLE hPF).comp f⟩⟩
      intro w
      rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
      exact hdeg w
    | succ k ih =>
      intro d hd W inst P F hPF hP hF hc hdeg ⟨f⟩
      have hnext : ((d+1 : ℕ) : ℕ∞) ≤ (volt P F).egirth :=
        volt_girth ((by exact_mod_cast (show d+1 ≤ g by omega) : ((d+1 : ℕ) : ℕ∞) ≤ g).trans hP) hF
      let _ : Fintype (marks P F) := Fintype.ofFinite _
      exact ih (d+1) (by omega) (W × (marks P F → Bool)) (layers P) (volt P F)
        (layers_volt hPF) (hP.trans (layers_girth P)) hnext (volt_color P F hc)
        (fun a => (volt_degree P F a).trans (hdeg a.1)) ⟨(layerIn P (fun _ => false)).comp f⟩
  intro d hd W inst P F hPF hP hF hc hdeg hmap
  exact build (g-d) d (by omega) W P F hPF hP hF hc hdeg hmap

end OMAQuartic

theorem OMA.solution : OMA.R_opg_high_girth_low_degree_4_chromatic_graphs_R2.H2 := by
  classical
  intro g V ft G hmax hg hcol
  obtain ⟨W, inst, P, F, hPF, hP, hFcol, hmap, hdeg⟩ :=
    OMAQuartic.initial G g hmax hg hcol 4 (le_refl 4)
  let _ : Fintype W := inst
  exact OMAQuartic.raiseGirth G g 0 (Nat.zero_le g) W P F hPF hP (by simp) hFcol
    (fun v => le_antisymm (hdeg v).2 (hdeg v).1) hmap
