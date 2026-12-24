import OMAStatements.S_mo_324422
import Mathlib.Order.Extension.Linear
import Mathlib.Data.Set.Finite.Basic

/-!
# Total colouring via implications between free colours

A proper edge palette of size Δ+2 leaves two colours at each vertex.
If a free colour a is used at u, an adjacent v with the same free option
must choose its other free colour b. This gives an arc (u,a) → (v,b).
A vertex is bad if two distinct options there are mutually reachable.

H1 concerns edges alone. H2 asks to shrink a nonempty bad set by changing
the edge palette. Neither hypothesis quantifies over vertex colourings.
For a palette with no bad vertex we compare the two reachable sets in
a linear extension of inclusion. The smaller option at each vertex
gives a consistent total colouring.
-/

namespace OMA.R_mo_324422_R2
open Finset
open OMA.S_mo_324422

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
    G.IsRegularOfDegree Δ →
    ∃ c : Sym2 V → Fin (Δ + 2), ∀ e f, e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →
      (∃ v, v ∈ e ∧ v ∈ f) → c e ≠ c f

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
    G.IsRegularOfDegree Δ →
    let proper := fun c : Sym2 V → Fin (Δ + 2) => ∀ e f, e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →
      (∃ v, v ∈ e ∧ v ∈ f) → c e ≠ c f
    let free := fun (c : Sym2 V → Fin (Δ + 2)) (v : V) (a : Fin (Δ + 2)) =>
      ∀ w, G.Adj v w → c s(v,w) ≠ a
    let arc := fun (c : Sym2 V → Fin (Δ + 2)) (p q : V × Fin (Δ + 2)) =>
      G.Adj p.1 q.1 ∧ free c p.1 p.2 ∧ free c q.1 p.2 ∧ free c q.1 q.2 ∧ p.2 ≠ q.2
    let bad := fun c : Sym2 V → Fin (Δ + 2) =>
      {v : V | ∃ a b : Fin (Δ + 2), a ≠ b ∧ free c v a ∧ free c v b ∧
        Relation.ReflTransGen (arc c) (v,a) (v,b) ∧ Relation.ReflTransGen (arc c) (v,b) (v,a)}
    ∀ c, proper c → (bad c).Nonempty → ∃ c', proper c' ∧ bad c' ⊂ bad c

/-- Two free options with no mutual implication suffice, even for infinite graphs. -/
theorem options {V A : Type} (G : SimpleGraph V) (free : V → A → Prop)
    (two : ∀ v, ∃ a b, free v a ∧ free v b ∧ a ≠ b)
    (arc : V × A → V × A → Prop)
    (rule : ∀ u v a b, G.Adj u v → free u a → free v a → free v b →
      a ≠ b → arc (u,a) (v,b))
    (ok : ∀ v a b, a ≠ b → free v a → free v b →
      Relation.ReflTransGen arc (v,a) (v,b) →
      Relation.ReflTransGen arc (v,b) (v,a) → False) :
    ∃ g : V → A, (∀ v, free v (g v)) ∧ ∀ u v, G.Adj u v → g u ≠ g v := by
  classical
  let R (p : V × A) := {q | Relation.ReflTransGen arc p q}
  let key (v : V) (a : A) := toLinearExtension (R (v,a))
  have down (u v : V) (a b : A) (h : arc (u,a) (v,b)) : key v b ≤ key u a := by
    apply toLinearExtension.monotone
    intro q hq
    exact Relation.ReflTransGen.head h hq
  have pick (v : V) : ∃ a b, free v a ∧ free v b ∧ a ≠ b ∧ key v a < key v b := by
    obtain ⟨a,b,ha,hb,ne⟩ := two v
    have diff : key v a ≠ key v b := by
      intro e
      have eq : R (v,a) = R (v,b) := e
      apply ok v a b ne ha hb
      · change (v,b) ∈ R (v,a)
        rw [eq]
        exact Relation.ReflTransGen.refl
      · change (v,a) ∈ R (v,b)
        rw [← eq]
        exact Relation.ReflTransGen.refl
    rcases lt_or_gt_of_ne diff with h|h
    · exact ⟨a,b,ha,hb,ne,h⟩
    · exact ⟨b,a,hb,ha,Ne.symm ne,h⟩
  let g (v : V) := Classical.choose (pick v)
  have spec (v) : ∃ b, free v (g v) ∧ free v b ∧ g v ≠ b ∧ key v (g v) < key v b :=
    Classical.choose_spec (pick v)
  refine ⟨g,fun v => (spec v).choose_spec.1,?_⟩
  intro u v huv eq
  obtain ⟨a,hu,ha,ua,ltu⟩ := spec u
  obtain ⟨b,hv,hb,vb,ltv⟩ := spec v
  have h₁ := down u v (g u) b (rule u v _ _ huv hu (eq.symm ▸ hv) hb
    (fun e => vb (eq.symm.trans e)))
  have h₂ := down v u (g v) a (rule v u _ _ huv.symm hv (eq ▸ hu) ha
    (fun e => ua (eq.trans e)))
  exact (not_lt_of_ge h₂) (lt_trans (lt_of_lt_of_le ltv h₁) ltu)

theorem available {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) (reg : G.IsRegularOfDegree Δ) (c : Sym2 V → Fin (Δ + 2)) (v : V) :
    ∃ a b, (∀ w, G.Adj v w → c s(v,w) ≠ a) ∧
      (∀ w, G.Adj v w → c s(v,w) ≠ b) ∧ a ≠ b := by
  classical
  let used := (G.neighborFinset v).image (fun w => c s(v,w))
  have limit : used.card ≤ Δ := le_trans card_image_le
    (le_of_eq ((G.card_neighborFinset_eq_degree v).trans (reg v)))
  have room : 1 < (univ \ used).card := by
    have h := card_sdiff_add_card_inter univ used
    rw [univ_inter,card_univ,Fintype.card_fin] at h
    omega
  have spare (a) (ha : a ∈ univ \ used) (w : V) (hw : G.Adj v w) : c s(v,w) ≠ a :=
    fun e => (mem_sdiff.mp ha).2 (mem_image.mpr ⟨w,(G.mem_neighborFinset v w).mpr hw,e⟩)
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp room
  exact ⟨a,b,spare a ha,spare b hb,ne⟩

/- Exact extension criterion for a fixed proper edge colouring of a regular graph. -/
set_option maxHeartbeats 600000 in
theorem criterion {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) (reg : G.IsRegularOfDegree Δ) (c : Sym2 V → Fin (Δ + 2))
    (hc : ∀ e f, e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →
      (∃ v, v ∈ e ∧ v ∈ f) → c e ≠ c f) :
    let free := fun (v : V) (a : Fin (Δ + 2)) => ∀ w, G.Adj v w → c s(v,w) ≠ a
    let arc := fun (p q : V × Fin (Δ + 2)) =>
      G.Adj p.1 q.1 ∧ free p.1 p.2 ∧ free q.1 p.2 ∧ free q.1 q.2 ∧ p.2 ≠ q.2
    (∀ v a b, a ≠ b → free v a → free v b →
      Relation.ReflTransGen arc (v,a) (v,b) →
      Relation.ReflTransGen arc (v,b) (v,a) → False) ↔
    ∃ g : V → Fin (Δ + 2), (∀ v, free v (g v)) ∧ ∀ u v, G.Adj u v → g u ≠ g v := by
  classical
  intro free arc
  constructor
  · exact options G free (available G Δ reg c) arc
      (fun _ _ _ _ h hu hv hb hne => ⟨h,hu,hv,hb,hne⟩)
  rintro ⟨g,hg,adj⟩
  have pair (v : V) (a b : Fin (Δ + 2)) (ha : free v a) (hb : free v b)
      (ne : a ≠ b) : g v = a ∨ g v = b := by
    let used := (G.neighborFinset v).image (fun w => c s(v,w))
    have inj : Set.InjOn (fun w => c s(v,w)) ↑(G.neighborFinset v) := by
      intro u hu w hw eq
      by_contra uw
      have vu := (G.mem_neighborFinset v u).mp hu
      have vw := (G.mem_neighborFinset v w).mp hw
      apply hc s(v,u) s(v,w) (G.mem_edgeSet.mpr vu) (G.mem_edgeSet.mpr vw) _
        ⟨v,Sym2.mem_mk_left _ _,Sym2.mem_mk_left _ _⟩ eq
      intro e
      rcases Sym2.eq_iff.mp e with h|h
      · exact uw h.2
      · exact vw.ne h.1
    have exact_size : used.card = Δ := by
      unfold used
      rw [card_image_of_injOn inj,G.card_neighborFinset_eq_degree,reg v]
    have room : (univ \ used).card = 2 := by
      have h := card_sdiff_add_card_inter univ used
      rw [univ_inter,card_univ,Fintype.card_fin,exact_size] at h
      omega
    have outside (z) (hz : free v z) : z ∈ univ \ used := by
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro hit
      obtain ⟨w,hw,eq⟩ := mem_image.mp hit
      exact hz w ((G.mem_neighborFinset v w).mp hw) eq
    have sub : ({a,b} : Finset _) ⊆ univ \ used := by
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact outside _ ha
      · rw [mem_singleton.mp hz]
        exact outside _ hb
    have eq := eq_of_subset_of_card_le sub (by rw [room,card_pair ne])
    have chosen := outside _ (hg v)
    rwa [← eq,mem_insert,mem_singleton] at chosen
  have force (p q) (reach : Relation.ReflTransGen arc p q) :
      g p.1 = p.2 → g q.1 = q.2 := by
    induction reach with
    | refl => exact id
    | @tail y z _ edge ih =>
      intro h
      have hy := ih h
      obtain ⟨e,_,h₁,h₂,ne⟩ := edge
      exact (pair z.1 y.2 z.2 h₁ h₂ ne).resolve_left (fun eq => adj _ _ e (hy.trans eq.symm))
  intro v a b ne ha hb ab ba
  rcases pair v a b ha hb ne with e|e
  · exact ne (e.symm.trans (force _ _ ab e))
  · exact ne ((force _ _ ba e).symm.trans e)

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_324422.main := by
  classical
  intro edges improve V _ G _ Δ reg
  let proper := fun c : Sym2 V → Fin (Δ + 2) => ∀ e f, e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →
      (∃ v, v ∈ e ∧ v ∈ f) → c e ≠ c f
  let free := fun (c : Sym2 V → Fin (Δ + 2)) (v : V) (a : Fin (Δ + 2)) =>
      ∀ w, G.Adj v w → c s(v,w) ≠ a
  let arc := fun (c : Sym2 V → Fin (Δ + 2)) (p q : V × Fin (Δ + 2)) =>
      G.Adj p.1 q.1 ∧ free c p.1 p.2 ∧ free c q.1 p.2 ∧ free c q.1 q.2 ∧ p.2 ≠ q.2
  let bad := fun c : Sym2 V → Fin (Δ + 2) =>
      {v : V | ∃ a b : Fin (Δ + 2), a ≠ b ∧ free c v a ∧ free c v b ∧
        Relation.ReflTransGen (arc c) (v,a) (v,b) ∧ Relation.ReflTransGen (arc c) (v,b) (v,a)}
  let family : Set (Set V) := {S | ∃ c, proper c ∧ bad c = S}
  have fin : family.Finite := (Set.finite_univ (α := V)).powerset.subset
    (fun s _ => Set.subset_univ s)
  obtain ⟨c₀,h₀⟩ := edges V G Δ reg
  have ne : family.Nonempty := ⟨bad c₀,c₀,h₀,rfl⟩
  obtain ⟨S,hS⟩ := fin.exists_minimal ne
  obtain ⟨c,hc,rfl⟩ := hS.1
  have clean : ¬ (bad c).Nonempty := by
    intro ht
    obtain ⟨c',hc',less⟩ := improve V G Δ reg c hc ht
    exact hS.not_lt (show bad c' ∈ family from ⟨c',hc',rfl⟩) less
  obtain ⟨g,hg,adj⟩ := (criterion G Δ reg c hc).mp
    (fun v a b h ha hb ab ba => clean ⟨v,a,b,h,ha,hb,ab,ba⟩)
  refine ⟨⟨g,c,adj,hc,?_⟩⟩
  intro e
  induction e using Sym2.ind with
  | _ u w =>
    intro he v hv
    have hu := (G.mem_edgeSet).mp he
    rcases Sym2.mem_iff.mp hv with rfl|rfl
    · exact hg _ _ hu
    · rw [Sym2.eq_swap]
      exact hg _ _ hu.symm

end OMA.R_mo_324422_R2
