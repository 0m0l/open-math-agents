import OMAStatements.S_arxiv_2402_17255
import Mathlib

section ClassicalSec
open Classical

namespace L2402

variable {V : Type} [Fintype V]

/-! ## Shared definitions -/

/-- `G` with all edges at vertices of `Z` removed (vertex deletion, same vertex type). -/
def delV (G : SimpleGraph V) (Z : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∉ Z ∧ b ∉ Z
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

/-- A connected (hence nonempty) vertex set. -/
def IsConn (G : SimpleGraph V) (X : Finset V) : Prop := (G.induce (X : Set V)).Connected

/-- Two vertex sets touch: they share a vertex or are joined by an edge. -/
def Touch (G : SimpleGraph V) (X Y : Finset V) : Prop :=
  (X ∩ Y).Nonempty ∨ ∃ a ∈ X, ∃ b ∈ Y, G.Adj a b

/-- A bramble: connected, pairwise touching vertex sets. -/
def IsBramble (G : SimpleGraph V) (B : Finset (Finset V)) : Prop :=
  (∀ X ∈ B, IsConn G X) ∧ ∀ X ∈ B, ∀ Y ∈ B, Touch G X Y

/-- `Z` meets every element of `B`. -/
def Covers (B : Finset (Finset V)) (Z : Finset V) : Prop := ∀ X ∈ B, ¬ Disjoint X Z

/-- The order of `B` is at least `t`: every cover has at least `t` vertices. -/
def OrderGE (B : Finset (Finset V)) (t : ℕ) : Prop := ∀ Z : Finset V, Covers B Z → t ≤ Z.card

/-- A path as a nonempty duplicate-free list of consecutively adjacent vertices. -/
def IsPathL (G : SimpleGraph V) (p : List V) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ p.IsChain G.Adj

/-- A cycle as a duplicate-free list of `≥ 3` consecutively adjacent vertices, last adjacent to first. -/
def IsCycL (G : SimpleGraph V) (c : List V) : Prop :=
  3 ≤ c.length ∧ c.Nodup ∧ c.IsChain G.Adj ∧
    ∃ a b, c.head? = some a ∧ c.getLast? = some b ∧ G.Adj b a

/-- An `S`–`T` path: starts in `S`, ends in `T`, meets `S` only at its first and `T` only at its
last vertex. -/
def IsABPath (G : SimpleGraph V) (S T : Finset V) (p : List V) : Prop :=
  IsPathL G p ∧ (∃ a ∈ S, p.head? = some a) ∧ (∃ b ∈ T, p.getLast? = some b) ∧
    (∀ x ∈ p.tail, x ∉ S) ∧ (∀ x ∈ p.dropLast, x ∉ T)

/-- `Pack G [a₁, …, a_r]`: there are vertex-disjoint cycles of lengths `≥ a₁, …, ≥ a_r`
(the first is a cycle of `G`, the rest are found after deleting it). -/
def Pack : SimpleGraph V → List ℕ → Prop
  | _, [] => True
  | G, a :: ls => ∃ c : List V, IsCycL G c ∧ a ≤ c.length ∧ Pack (delV G c.toFinset) ls

/-- Tree decomposition of `G[U]` (bags inside `U`). -/
def IsTD {ι : Type} (G : SimpleGraph V) (U : Finset V) (T : SimpleGraph ι)
    (bag : ι → Finset V) : Prop :=
  T.IsTree ∧ (∀ t, bag t ⊆ U) ∧ (∀ v ∈ U, ∃ t, v ∈ bag t) ∧
    (∀ u ∈ U, ∀ v ∈ U, G.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t) ∧
    (∀ v ∈ U, (T.induce {t | v ∈ bag t}).Connected)

/-- Bellenbaum–Diestel: every bag with more than `K` vertices fails to cover `B`. -/
def Admissible {ι : Type} (B : Finset (Finset V)) (K : ℕ) (bag : ι → Finset V) : Prop :=
  ∀ t, K < (bag t).card → ¬ Covers B (bag t)

/-- Maximum degree at most 3. -/
def Subcubic (F : SimpleGraph V) : Prop := ∀ v, (F.neighborSet v).ncard ≤ 3

/-- `|E(F)| - |non-isolated vertices of F|`. -/
noncomputable def excess (F : SimpleGraph V) : ℤ :=
  (F.edgeSet.ncard : ℤ) - (({v | ∃ w, F.Adj v w} : Set V).ncard : ℤ)

/-- Erdős–Pósa budget. -/
def sFun (A j : ℕ) : ℕ := A * j * (Nat.log 2 j + 1)

/-- Subcubic Erdős–Pósa with constant `A`. -/
def EPProp (A : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] (F : SimpleGraph W) (r : ℕ), Subcubic F →
    ((sFun A r : ℕ) : ℤ) ≤ excess F →
    ∃ c : Fin r → List W, (∀ i, IsCycL F (c i)) ∧ ∀ i j, i ≠ j → List.Disjoint (c i) (c j)

/-- Bramble-order threshold for packing cycles of lengths `ls` (sorted decreasingly). -/
def thr (A : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: ls => a + a / 2 + 4 * sFun A (ls.length + 1) + 8 + thr A ls

/-! ## Group 1: basics -/

namespace basics

theorem chain_tail_notin (G : SimpleGraph V) (Z : Finset V) :
    ∀ l : List V, l.IsChain (delV G Z).Adj → ∀ v ∈ l.tail, v ∉ Z
  | [], _, v, hv => by simp at hv
  | [_], _, v, hv => by simp at hv
  | a :: b :: l, h, v, hv => by
    rw [List.isChain_cons_cons] at h
    simp only [List.tail_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact h.1.2.2
    · exact chain_tail_notin G Z (b :: l) h.2 v hv

theorem chain_delV (G : SimpleGraph V) (Z : Finset V) (l : List V)
    (h : l.IsChain (delV G Z).Adj) : l.IsChain G.Adj :=
  h.imp (fun _ _ hab => hab.1)

theorem mem_head_or_tail (l : List V) (v : V) (hv : v ∈ l) :
    l.head? = some v ∨ v ∈ l.tail := by
  cases l with
  | nil => simp at hv
  | cons a l =>
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv
    · left; rfl
    · right; exact hv

end basics

theorem isCycL_delV (G : SimpleGraph V) (Z : Finset V) (c : List V) (h : IsCycL (delV G Z) c) :
    IsCycL G c ∧ ∀ v ∈ c, v ∉ Z := by
  obtain ⟨h3, hnd, hch, a, b, ha, hb, hab⟩ := h
  refine ⟨⟨h3, hnd, basics.chain_delV G Z c hch, a, b, ha, hb, hab.1⟩, ?_⟩
  intro v hv
  rcases basics.mem_head_or_tail c v hv with h | h
  · rw [ha] at h
    cases h
    exact hab.2.2
  · exact basics.chain_tail_notin G Z c hch v h

theorem isCycL_mono (F G : SimpleGraph V) (hFG : F ≤ G) (c : List V) (h : IsCycL F c) :
    IsCycL G c := by
  obtain ⟨h3, hnd, hch, a, b, ha, hb, hab⟩ := h
  exact ⟨h3, hnd, hch.imp (fun _ _ h => hFG h), a, b, ha, hb, hFG hab⟩

theorem isABPath_delV (G : SimpleGraph V) (Z S T : Finset V) (p : List V) (hSZ : Disjoint S Z)
    (h : IsABPath (delV G Z) S T p) : IsABPath G S T p ∧ ∀ v ∈ p, v ∉ Z := by
  obtain ⟨⟨hne, hnd, hch⟩, ⟨a, haS, ha⟩, hT, hS, hT'⟩ := h
  refine ⟨⟨⟨hne, hnd, basics.chain_delV G Z p hch⟩, ⟨a, haS, ha⟩, hT, hS, hT'⟩, ?_⟩
  intro v hv
  rcases basics.mem_head_or_tail p v hv with h | h
  · rw [ha] at h
    cases h
    exact Finset.disjoint_left.mp hSZ haS
  · exact basics.chain_tail_notin G Z p hch v h

theorem bramble_delV (G : SimpleGraph V) (B : Finset (Finset V)) (hB : IsBramble G B)
    (Z : Finset V) (hZ : ∀ X ∈ B, Disjoint X Z) : IsBramble (delV G Z) B := by
  obtain ⟨hc, ht⟩ := hB
  refine ⟨fun X hX => ?_, fun X hX Y hY => ?_⟩
  · have heq : (delV G Z).induce (X : Set V) = G.induce (X : Set V) := by
      ext u w
      change (delV G Z).Adj u.1 w.1 ↔ G.Adj u.1 w.1
      constructor
      · exact fun h => h.1
      · intro h
        exact ⟨h, Finset.disjoint_left.mp (hZ X hX) u.2, Finset.disjoint_left.mp (hZ X hX) w.2⟩
    unfold IsConn
    rw [heq]
    exact hc X hX
  · rcases ht X hX Y hY with h | ⟨a, ha, b, hb, hab⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, ha, b, hb, hab, Finset.disjoint_left.mp (hZ X hX) ha,
        Finset.disjoint_left.mp (hZ Y hY) hb⟩

theorem bramble_filter (G : SimpleGraph V) (B : Finset (Finset V)) (hB : IsBramble G B)
    (P : Finset V → Prop) : IsBramble G (B.filter P) := by
  obtain ⟨hc, ht⟩ := hB
  refine ⟨fun X hX => hc X (Finset.mem_filter.mp hX).1, fun X hX Y hY => ?_⟩
  exact ht X (Finset.mem_filter.mp hX).1 Y (Finset.mem_filter.mp hY).1

theorem orderGE_rest (B : Finset (Finset V)) (t : ℕ) (hB : OrderGE B t) (P : Finset V → Prop)
    (Z : Finset V) (hZ : Covers (B.filter P) Z) :
    OrderGE (B.filter (fun X => ¬ P X)) (t - Z.card) := by
  intro Z' hZ'
  have hcov : Covers B (Z ∪ Z') := by
    intro X hX hd
    by_cases hP : P X
    · exact hZ X (Finset.mem_filter.mpr ⟨hX, hP⟩)
        (Finset.disjoint_of_subset_right Finset.subset_union_left hd)
    · exact hZ' X (Finset.mem_filter.mpr ⟨hX, hP⟩)
        (Finset.disjoint_of_subset_right Finset.subset_union_right hd)
  have h1 := hB _ hcov
  have h2 := Finset.card_union_le Z Z'
  omega

theorem orderGE_avoid (B : Finset (Finset V)) (t : ℕ) (hB : OrderGE B t) (Z : Finset V) :
    OrderGE (B.filter (fun X => Disjoint X Z)) (t - Z.card) := by
  intro Z' hZ'
  have hcov : Covers B (Z ∪ Z') := by
    intro X hX hd
    by_cases hP : Disjoint X Z
    · exact hZ' X (Finset.mem_filter.mpr ⟨hX, hP⟩)
        (Finset.disjoint_of_subset_right Finset.subset_union_right hd)
    · exact hP (Finset.disjoint_of_subset_right Finset.subset_union_left hd)
  have h1 := hB _ hcov
  have h2 := Finset.card_union_le Z Z'
  omega

theorem orderGE_mono (B B' : Finset (Finset V)) (t t' : ℕ) (hBB : B ⊆ B') (htt : t' ≤ t)
    (hB : OrderGE B t) : OrderGE B' t' := by
  intro Z hZ
  have := hB Z (fun X hX => hZ X (hBB hX))
  omega

/-! ## Group 2: brambles and paths (paper Lemmas 2.2, 4.5) -/

namespace hitcyc

theorem reach_path {W : Type} (G' : SimpleGraph W) (a b : W) (h : G'.Reachable a b) :
    ∃ l : List W, (l ≠ [] ∧ l.Nodup ∧ l.IsChain G'.Adj) ∧ l.head? = some a ∧
      l.getLast? = some b := by
  obtain ⟨w⟩ := h
  refine ⟨w.bypass.support, ⟨w.bypass.support_ne_nil, w.bypass_isPath.support_nodup,
    w.bypass.isChain_adj_support⟩, ?_, ?_⟩
  · rw [w.bypass.support_eq_cons]; rfl
  · rw [List.getLast?_eq_getLast_of_ne_nil w.bypass.support_ne_nil,
      SimpleGraph.Walk.getLast_support]

theorem conn_path (G : SimpleGraph V) (S : Finset V) (hS : IsConn G S) (a b : V) (ha : a ∈ S)
    (hb : b ∈ S) :
    ∃ l : List V, IsPathL G l ∧ l.head? = some a ∧ l.getLast? = some b ∧ ∀ v ∈ l, v ∈ S := by
  obtain ⟨l, ⟨hne, hnd, hch⟩, hh, hl⟩ :=
    reach_path (G.induce (S : Set V)) ⟨a, ha⟩ ⟨b, hb⟩ (hS.preconnected _ _)
  refine ⟨l.map Subtype.val, ⟨fun h => hne (List.map_eq_nil_iff.mp h),
    List.Nodup.map Subtype.val_injective hnd, ?_⟩, by rw [List.head?_map, hh]; rfl,
    by rw [List.getLast?_map, hl]; rfl, ?_⟩
  · exact List.isChain_map_of_isChain (S := G.Adj) Subtype.val (fun x y h => h) hch
  · intro v hv
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
    exact Finset.mem_coe.mp w.2

theorem chain_reach {W : Type} (G' : SimpleGraph W) : ∀ (l : List W) (a b : W),
    l.IsChain G'.Adj → l.head? = some a → l.getLast? = some b → G'.Reachable a b
  | [], a, b, _, h, _ => by simp at h
  | [x], a, b, _, h1, h2 => by
    simp at h1 h2; subst h1; subst h2; rfl
  | x :: y :: l, a, b, hc, h1, h2 => by
    simp only [List.head?_cons, Option.some.injEq] at h1; subst h1
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at h2
    exact (SimpleGraph.Adj.reachable hc.1).trans (chain_reach G' (y :: l) y b hc.2 rfl h2)

theorem chain_delV (G : SimpleGraph V) (Z : Finset V) : ∀ l : List V, l.IsChain G.Adj →
    (∀ v ∈ l, v ∉ Z) → l.IsChain (delV G Z).Adj
  | [], _, _ => List.IsChain.nil
  | [x], _, _ => List.IsChain.singleton x
  | x :: y :: l, hc, hv => by
    rw [List.isChain_cons_cons] at hc ⊢
    exact ⟨⟨hc.1, hv x (by simp), hv y (by simp)⟩,
      chain_delV G Z (y :: l) hc.2 (fun v hv' => hv v (List.mem_cons_of_mem _ hv'))⟩

theorem chain_delV_avoid (G : SimpleGraph V) (Z : Finset V) : ∀ l : List V,
    l.IsChain (delV G Z).Adj → (∀ a ∈ l.head?, a ∉ Z) → ∀ v ∈ l, v ∉ Z
  | [], _, _ => by simp
  | [x], _, h => by simpa using h
  | x :: y :: l, hc, h => by
    rw [List.isChain_cons_cons] at hc
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hc.1.2.1
    · exact chain_delV_avoid G Z (y :: l) hc.2 (by simpa using hc.1.2.2) v hv

theorem touch_conn (G : SimpleGraph V) (X Y : Finset V) (hX : IsConn G X) (hY : IsConn G Y)
    (h : Touch G X Y) : IsConn G (X ∪ Y) := by
  unfold IsConn at *
  rw [Finset.coe_union]
  rcases h with ⟨v, hv⟩ | ⟨a, ha, b, hb, hab⟩
  · rw [Finset.mem_inter] at hv
    exact SimpleGraph.induce_union_connected hX.preconnected hY.preconnected ⟨v, hv.1, hv.2⟩
  · exact SimpleGraph.connected_induce_union hX.preconnected hY.preconnected ha hb hab

theorem conn_reach (G : SimpleGraph V) (S Z : Finset V) (hS : IsConn G S) (hSZ : Disjoint S Z)
    (a b : V) (ha : a ∈ S) (hb : b ∈ S) : (delV G Z).Reachable a b := by
  obtain ⟨l, ⟨-, -, hc⟩, hh, hl, hmem⟩ := conn_path G S hS a b ha hb
  exact chain_reach _ l a b
    (chain_delV G Z l hc (fun v hv => Finset.disjoint_left.mp hSZ (hmem v hv))) hh hl

theorem conn_mem (G : SimpleGraph V) (X : Finset V) (hX : IsConn G X) : ∃ x, x ∈ X := by
  obtain ⟨⟨x, hx⟩⟩ := hX.nonempty
  exact ⟨x, Finset.mem_coe.mp hx⟩

theorem restore (G : SimpleGraph V) (B : Finset (Finset V)) (hB : IsBramble G B) (p : List V)
    (z : V) (hz : p.head? = some z) (X0 : Finset V) (hX0 : X0 ∈ B) (hzX : z ∈ X0)
    (hX0p : ∀ v ∈ p, v ∈ X0 → v = z)
    (X1 : Finset V) (hX1 : X1 ∈ B) (hX1p : ∀ x ∈ p, x ∉ X1) :
    ∃ y, G.Adj z y ∧ y ∉ p ∧ ∀ X ∈ B, (∀ x ∈ p, x ∉ X) →
      ∃ x ∈ X, (delV G p.toFinset).Reachable y x := by
  have hzp : z ∈ p := List.mem_of_mem_head? hz
  obtain ⟨x1, hx1⟩ := conn_mem G X1 (hB.1 X1 hX1)
  have hS := touch_conn G X0 X1 (hB.1 X0 hX0) (hB.1 X1 hX1) (hB.2 X0 hX0 X1 hX1)
  obtain ⟨l, ⟨hne, hnd, hch⟩, hh, hl, hmem⟩ := conn_path G _ hS z x1
    (Finset.mem_union_left _ hzX) (Finset.mem_union_right _ hx1)
  obtain ⟨l', rfl⟩ : ∃ l', l = z :: l' := by
    cases l with
    | nil => simp at hh
    | cons a l' =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      exact ⟨l', by rw [hh]⟩
  have hzx1 : z ≠ x1 := fun h => hX1p z hzp (h ▸ hx1)
  cases l' with
  | nil =>
    simp at hl
    exact absurd hl hzx1
  | cons y l'' =>
    rw [List.isChain_cons_cons] at hch
    have hnd' := List.nodup_cons.mp hnd
    have havoid : ∀ v ∈ y :: l'', v ∉ p := by
      intro v hv hvp
      rcases Finset.mem_union.mp (hmem v (List.mem_cons_of_mem _ hv)) with h0 | h1
      · exact hnd'.1 (by rwa [hX0p v hvp h0] at hv)
      · exact hX1p v hvp h1
    refine ⟨y, hch.1, havoid y (by simp), ?_⟩
    have hyx1 : (delV G p.toFinset).Reachable y x1 := by
      refine chain_reach _ (y :: l'') y x1
        (chain_delV G _ _ hch.2 (fun v hv => by simpa using havoid v hv)) rfl ?_
      rwa [List.getLast?_cons_cons] at hl
    intro X hX hXp
    obtain ⟨x, hx⟩ := conn_mem G X (hB.1 X hX)
    refine ⟨x, hx, hyx1.trans (conn_reach G (X1 ∪ X) p.toFinset
      (touch_conn G X1 X (hB.1 X1 hX1) (hB.1 X hX) (hB.2 X1 hX1 X hX)) ?_ x1 x
      (Finset.mem_union_left _ hx1) (Finset.mem_union_right _ hx))⟩
    rw [Finset.disjoint_left]
    intro v hv hvp
    rw [List.mem_toFinset] at hvp
    rcases Finset.mem_union.mp hv with h | h
    · exact hX1p v hvp h
    · exact hXp v hvp h

theorem truncate {W : Type} (G' : SimpleGraph W) (S : W → Prop) : ∀ l : List W,
    (l ≠ [] ∧ l.Nodup ∧ l.IsChain G'.Adj) → (∃ v ∈ l, S v) →
    ∃ l', (l' ≠ [] ∧ l'.Nodup ∧ l'.IsChain G'.Adj) ∧ l'.head? = l.head? ∧ l' ⊆ l ∧
      ∃ z, S z ∧ ∃ ys, l' = ys ++ [z] ∧ ∀ v ∈ ys, ¬ S v
  | [], _, h => by simp at h
  | a :: l, hp, h => by
    by_cases ha : S a
    · exact ⟨[a], ⟨by simp, by simp, List.IsChain.singleton a⟩, rfl, by simp, a, ha, [], rfl,
        by simp⟩
    · have hl : ∃ v ∈ l, S v := by
        obtain ⟨v, hv, hSv⟩ := h
        rcases List.mem_cons.mp hv with rfl | hv
        · exact absurd hSv ha
        · exact ⟨v, hv, hSv⟩
      have hlne : l ≠ [] := by rintro rfl; simp at hl
      obtain ⟨hne, hnd, hch⟩ := hp
      have hpl : l ≠ [] ∧ l.Nodup ∧ l.IsChain G'.Adj :=
        ⟨hlne, (List.nodup_cons.mp hnd).2, hch.tail⟩
      obtain ⟨l', ⟨hne', hnd', hch'⟩, hh', hsub', z, hz, ys, hys, hysS⟩ := truncate G' S l hpl hl
      refine ⟨a :: l', ⟨by simp, ?_, ?_⟩, rfl, List.cons_subset_cons a hsub', z, hz, a :: ys,
        by rw [hys]; rfl, ?_⟩
      · exact List.nodup_cons.mpr ⟨fun h => (List.nodup_cons.mp hnd).1 (hsub' h), hnd'⟩
      · rw [List.isChain_cons]
        refine ⟨?_, hch'⟩
        intro b hb
        rw [hh'] at hb
        exact (List.isChain_cons.mp hch).1 b hb
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ha
        · exact hysS v hv

theorem extend (G : SimpleGraph V) (p : List V) (hp : IsPathL G p) (z y : V)
    (hz : p.head? = some z) (hzy : G.Adj z y) (hyp : y ∉ p) (X0 : Finset V) (x0 : V)
    (hx0 : x0 ∈ X0) (hX0p : ∀ x ∈ p, x ∉ X0) (hr : (delV G p.toFinset).Reachable y x0) :
    ∃ p' : List V, IsPathL G p' ∧ p ⊆ p' ∧
      ∃ z' ∈ X0, p'.head? = some z' ∧ ∀ v ∈ p', v ∈ X0 → v = z' := by
  obtain ⟨q0, hq0, hq0h, hq0l⟩ := reach_path _ y x0 hr
  obtain ⟨q, ⟨hqne, hqnd, hqch⟩, hqh, -, z', hz'X, ys, hys, hysX⟩ :=
    truncate _ (· ∈ X0) q0 hq0 ⟨x0, List.mem_of_getLast? hq0l, hx0⟩
  rw [hq0h] at hqh
  have hqZ : ∀ v ∈ q, v ∉ p.toFinset :=
    chain_delV_avoid G _ q hqch (by rw [hqh]; intro a ha; simp at ha; subst ha; simpa using hyp)
  have hqG : q.IsChain G.Adj := hqch.imp (fun a b h => h.1)
  refine ⟨q.reverse ++ p, ⟨by simp [hp.1], ?_, ?_⟩, List.subset_append_right _ _, z', hz'X,
    ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨List.nodup_reverse.mpr hqnd, hp.2.1, ?_⟩
    intro a ha b hb hab
    subst hab
    exact hqZ a (List.mem_reverse.mp ha) (List.mem_toFinset.mpr hb)
  · rw [List.isChain_append]
    refine ⟨List.isChain_reverse.mpr (hqG.imp fun a b h => h.symm), hp.2.2, ?_⟩
    intro a ha b hb
    rw [List.getLast?_reverse, hqh] at ha
    rw [hz] at hb
    simp at ha hb
    subst ha; subst hb
    exact hzy.symm
  · rw [List.head?_append, List.head?_reverse, hys]
    simp
  · intro v hv hvX
    rcases List.mem_append.mp hv with hv | hv
    · rw [List.mem_reverse, hys, List.mem_append] at hv
      rcases hv with hv | hv
      · exact absurd hvX (hysX v hv)
      · simpa using hv
    · exact absurd hvX (hX0p v hv)

theorem hit_path_aux (G : SimpleGraph V) (B : Finset (Finset V)) (hB : IsBramble G B) :
    ∀ n, ∀ p : List V, (B.filter (fun X => ∀ x ∈ p, x ∉ X)).card ≤ n → IsPathL G p →
    (∃ X0 ∈ B, ∃ z ∈ X0, p.head? = some z ∧ ∀ v ∈ p, v ∈ X0 → v = z) →
    ∃ p', IsPathL G p' ∧ ∀ X ∈ B, ∃ x ∈ p', x ∈ X := by
  intro n
  induction n with
  | zero =>
    intro p hc hp _
    refine ⟨p, hp, fun X hX => ?_⟩
    by_contra h
    push_neg at h
    have hmem : X ∈ B.filter (fun X => ∀ x ∈ p, x ∉ X) := Finset.mem_filter.mpr ⟨hX, h⟩
    rw [Nat.le_zero, Finset.card_eq_zero] at hc
    rw [hc] at hmem
    simp at hmem
  | succ n ih =>
    intro p hc hp ⟨X0, hX0, z, hzX, hz, hX0p⟩
    by_cases hall : ∀ X ∈ B, ∃ x ∈ p, x ∈ X
    · exact ⟨p, hp, hall⟩
    push_neg at hall
    obtain ⟨X1, hX1, hX1p⟩ := hall
    obtain ⟨y, hzy, hyp, hreach⟩ := restore G B hB p z hz X0 hX0 hzX hX0p X1 hX1 hX1p
    obtain ⟨x1, hx1, hr⟩ := hreach X1 hX1 hX1p
    obtain ⟨p', hp', hsub, z', hz'X, hz', hX1p'⟩ :=
      extend G p hp z y hz hzy hyp X1 x1 hx1 hX1p hr
    refine ih p' ?_ hp' ⟨X1, hX1, z', hz'X, hz', hX1p'⟩
    have hss : B.filter (fun X => ∀ x ∈ p', x ∉ X) ⊂ B.filter (fun X => ∀ x ∈ p, x ∉ X) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨X1, Finset.mem_filter.mpr ⟨hX1, hX1p⟩,
          fun h => (Finset.mem_filter.mp h).2 z' (List.mem_of_mem_head? hz') hz'X⟩
      · intro X hX
        rw [Finset.mem_filter] at hX ⊢
        exact ⟨hX.1, fun x hx => hX.2 x (hsub hx)⟩
    have := Finset.card_lt_card hss
    omega

theorem hit_path (G : SimpleGraph V) (B : Finset (Finset V)) (hB : IsBramble G B)
    (hne : B.Nonempty) : ∃ p, IsPathL G p ∧ ∀ X ∈ B, ∃ x ∈ p, x ∈ X := by
  obtain ⟨X0, hX0⟩ := hne
  obtain ⟨x, hx⟩ := conn_mem G X0 (hB.1 X0 hX0)
  exact hit_path_aux G B hB _ [x] le_rfl ⟨by simp, by simp, List.IsChain.singleton x⟩
    ⟨X0, hX0, x, hx, rfl, by simp⟩

end hitcyc

/-- Lemma 4.5 (path splitting): an initial segment whose met sub-family has order exactly `a`. -/
theorem split_initial (B : Finset (Finset V)) (p : List V) (a : ℕ)
    (hhit : ∀ X ∈ B, ∃ x ∈ p, x ∈ X) (hord : OrderGE B a) :
    ∃ n, OrderGE (B.filter (fun X => ∃ x ∈ p.take n, x ∈ X)) a ∧
      ∃ Z : Finset V, Z.card ≤ a ∧ Covers (B.filter (fun X => ∃ x ∈ p.take n, x ∈ X)) Z := by
  have hex : ∃ n, OrderGE (B.filter (fun X => ∃ x ∈ p.take n, x ∈ X)) a := by
    refine ⟨p.length, ?_⟩
    rw [List.take_length, Finset.filter_true_of_mem hhit]
    exact hord
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases hn : Nat.find hex with _ | k
  · refine ⟨∅, by simp, ?_⟩
    intro X hX
    simp at hX
  · obtain ⟨Z, hZc, hZcard⟩ : ∃ Z : Finset V,
        Covers (B.filter (fun X => ∃ x ∈ p.take k, x ∈ X)) Z ∧ Z.card < a := by
      have := Nat.find_min hex (show k < Nat.find hex by omega)
      unfold OrderGE at this
      push_neg at this
      exact this
    cases hpk : p[k]? with
    | none =>
      refine ⟨Z, by omega, ?_⟩
      intro X hX
      apply hZc
      rw [Finset.mem_filter] at hX ⊢
      refine ⟨hX.1, ?_⟩
      obtain ⟨x, hx, hxX⟩ := hX.2
      rw [List.take_succ, hpk] at hx
      simp at hx
      exact ⟨x, hx, hxX⟩
    | some v =>
      refine ⟨insert v Z, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
      intro X hX
      rw [Finset.mem_filter] at hX
      obtain ⟨x, hx, hxX⟩ := hX.2
      rw [List.take_succ, hpk] at hx
      simp at hx
      rcases hx with hx | rfl
      · have := hZc X (Finset.mem_filter.mpr ⟨hX.1, x, hx, hxX⟩)
        exact fun hd => this (Finset.disjoint_of_subset_right (Finset.subset_insert _ _) hd)
      · rw [Finset.not_disjoint_iff]
        exact ⟨x, hxX, Finset.mem_insert_self _ _⟩

/-- Lemma 2.2: a bramble of order `≥ 3` has a cycle meeting all its elements. -/
theorem hitting_cycle (G : SimpleGraph V) (B : Finset (Finset V)) (hB : IsBramble G B)
    (h3 : OrderGE B 3) : ∃ c : List V, IsCycL G c ∧ ∀ X ∈ B, ∃ x ∈ c, x ∈ X := by
  have hBne : B.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have := h3 ∅ (by intro X hX; simp at hX)
    simp at this
  have hex : ∃ n, ∃ p : List V, IsPathL G p ∧ p.length = n ∧ ∀ X ∈ B, ∃ x ∈ p, x ∈ X := by
    obtain ⟨p, hp, hh⟩ := hitcyc.hit_path G B hB hBne
    exact ⟨_, p, hp, rfl, hh⟩
  obtain ⟨p, hp, hplen, hhit⟩ := Nat.find_spec hex
  have h3p : 3 ≤ p.length := by
    refine le_trans (h3 p.toFinset ?_) (List.toFinset_card_le p)
    intro X hX
    obtain ⟨x, hx, hxX⟩ := hhit X hX
    rw [Finset.not_disjoint_iff]
    exact ⟨x, hxX, List.mem_toFinset.mpr hx⟩
  obtain ⟨hpne, hpnd, hpch⟩ := hp
  obtain ⟨vm, hvm⟩ : ∃ vm, p.getLast? = some vm :=
    ⟨_, List.getLast?_eq_getLast_of_ne_nil hpne⟩
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hvm
  obtain ⟨v1, pt, hp1⟩ := List.exists_cons_of_ne_nil hpne
  have hptne : pt ≠ [] := by rintro rfl; rw [hp1] at h3p; simp at h3p
  have hysne : ys ≠ [] := by rintro rfl; rw [hys] at h3p; simp at h3p
  have hpnd1 : (v1 :: pt).Nodup := hp1 ▸ hpnd
  have hpch1 : (v1 :: pt).IsChain G.Adj := hp1 ▸ hpch
  have hX2 : ∃ X2 ∈ B, ∀ x ∈ pt, x ∉ X2 := by
    by_contra hcon
    push_neg at hcon
    refine Nat.find_min hex (m := pt.length) ?_
      ⟨pt, ⟨hptne, (List.nodup_cons.mp hpnd1).2, hpch1.tail⟩, rfl, hcon⟩
    rw [← hplen, hp1]; simp
  have hX1 : ∃ X1 ∈ B, ∀ x ∈ ys, x ∉ X1 := by
    by_contra hcon
    push_neg at hcon
    have hpnd2 : (ys ++ [vm]).Nodup := hys ▸ hpnd
    have hpch2 : (ys ++ [vm]).IsChain G.Adj := hys ▸ hpch
    refine Nat.find_min hex (m := ys.length) ?_
      ⟨ys, ⟨hysne, (List.nodup_append.mp hpnd2).1, (List.isChain_append.mp hpch2).1⟩, rfl,
        hcon⟩
    rw [← hplen, hys]; simp
  obtain ⟨X1, hX1B, hX1⟩ := hX1
  obtain ⟨X2, hX2B, hX2⟩ := hX2
  have hX1p : ∀ v ∈ p, v ∈ X1 → v = vm := by
    intro v hv hvX
    rw [hys, List.mem_append] at hv
    rcases hv with hv | hv
    · exact absurd hvX (hX1 v hv)
    · simpa using hv
  have hX2p : ∀ v ∈ p, v ∈ X2 → v = v1 := by
    intro v hv hvX
    rw [hp1, List.mem_cons] at hv
    rcases hv with hv | hv
    · exact hv
    · exact absurd hvX (hX2 v hv)
  have hvmX1 : vm ∈ X1 := by
    obtain ⟨x, hx, hxX⟩ := hhit X1 hX1B
    rwa [← hX1p x hx hxX]
  have hv1X2 : v1 ∈ X2 := by
    obtain ⟨x, hx, hxX⟩ := hhit X2 hX2B
    rwa [← hX2p x hx hxX]
  have hv1pt : v1 ∉ pt := (List.nodup_cons.mp hpnd1).1
  have hvmpt : pt.getLast? = some vm := by
    obtain ⟨b, pt', hpt⟩ := List.exists_cons_of_ne_nil hptne
    rw [hp1, hpt, List.getLast?_cons_cons] at hvm
    rw [hpt]; exact hvm
  have hvmv1 : vm ≠ v1 := fun h => hv1pt (h ▸ List.mem_of_getLast? hvmpt)
  have hS := hitcyc.touch_conn G X1 X2 (hB.1 X1 hX1B) (hB.1 X2 hX2B) (hB.2 X1 hX1B X2 hX2B)
  obtain ⟨s, ⟨hsne, hsnd, hsch⟩, hsh, hsl, hsmem⟩ := hitcyc.conn_path G _ hS vm v1
    (Finset.mem_union_left _ hvmX1) (Finset.mem_union_right _ hv1X2)
  obtain ⟨st, rfl⟩ : ∃ st, s = vm :: st := by
    cases s with
    | nil => simp at hsh
    | cons a st =>
      simp only [List.head?_cons, Option.some.injEq] at hsh
      exact ⟨st, by rw [hsh]⟩
  obtain ⟨c0, st', hst⟩ : ∃ c0 st', st = c0 :: st' := by
    cases st with
    | nil => simp at hsl; exact absurd hsl hvmv1
    | cons c0 st' => exact ⟨c0, st', rfl⟩
  have hstl : st.getLast? = some v1 := by rw [hst]; rw [hst, List.getLast?_cons_cons] at hsl; exact hsl
  have hvmst : vm ∉ st := (List.nodup_cons.mp hsnd).1
  refine ⟨st ++ pt, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have h1 : 3 ≤ pt.length + 1 := by rw [hp1] at h3p; simpa using h3p
    rw [List.length_append, hst]
    simp
    omega
  · rw [List.nodup_append]
    refine ⟨(List.nodup_cons.mp hsnd).2, (List.nodup_cons.mp hpnd1).2, ?_⟩
    intro a ha b hb hab
    subst hab
    have hap : a ∈ p := by rw [hp1]; exact List.mem_cons_of_mem _ hb
    rcases Finset.mem_union.mp (hsmem a (List.mem_cons_of_mem _ ha)) with h | h
    · exact hvmst (hX1p a hap h ▸ ha)
    · exact hv1pt (hX2p a hap h ▸ hb)
  · rw [List.isChain_append]
    refine ⟨hsch.tail, hpch1.tail, ?_⟩
    intro a ha b hb
    rw [hstl] at ha
    simp at ha
    subst ha
    exact (List.isChain_cons.mp hpch1).1 b hb
  · refine ⟨c0, vm, by rw [hst]; simp, by simp [hvmpt], ?_⟩
    rw [hst, List.isChain_cons_cons] at hsch
    exact hsch.1
  · intro X hX
    obtain ⟨x, hx, hxX⟩ := hhit X hX
    rw [hp1, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨x, List.mem_append_left _ (List.mem_of_getLast? hstl), hxX⟩
    · exact ⟨x, List.mem_append_right _ hx, hxX⟩


namespace config

theorem not_disj_iff (X : Finset V) (l : List V) :
    ¬ Disjoint X l.toFinset ↔ ∃ x ∈ l, x ∈ X := by
  rw [Finset.not_disjoint_iff]
  simp only [List.mem_toFinset]
  constructor
  · rintro ⟨x, h1, h2⟩; exact ⟨x, h2, h1⟩
  · rintro ⟨x, h1, h2⟩; exact ⟨x, h2, h1⟩

theorem ne_nil_of_orderGE (F : Finset (Finset V)) (l : List V) (t : ℕ) (ht : 1 ≤ t)
    (h : OrderGE (F.filter (fun X => ∃ x ∈ l, x ∈ X)) t) : l ≠ [] := by
  rintro rfl
  have := h ∅ (by
    intro X hX
    simp at hX)
  simp at this
  omega

theorem len_of_orderGE (F : Finset (Finset V)) (l : List V) (t : ℕ)
    (h : OrderGE (F.filter (fun X => ∃ x ∈ l, x ∈ X)) t) : t ≤ l.length := by
  have := h l.toFinset (by
    intro X hX
    rw [Finset.mem_filter] at hX
    exact (not_disj_iff X l).mpr hX.2)
  exact le_trans this (List.toFinset_card_le l)

theorem orderGE_rest' (B : Finset (Finset V)) (t : ℕ) (hB : OrderGE B t)
    (P : Finset V → Prop) [DecidablePred P] (Z : Finset V) (hZ : Covers (B.filter P) Z) :
    OrderGE (B.filter (fun X => ¬ P X)) (t - Z.card) := by
  have := orderGE_rest B t hB P Z (by convert hZ)
  convert this

end config

/-- The configuration `P, P1, P2` of Prop. 5.3 (cut out of a hitting cycle). -/
theorem find_config (G : SimpleGraph V) (B : Finset (Finset V)) (hB : IsBramble G B)
    (a t R : ℕ) (ha : 3 ≤ a) (ht : 1 ≤ t) (hord : OrderGE B (a - 2 + 2 * t + R)) :
    ∃ P P1 P2 : List V, IsPathL G P ∧ IsPathL G P1 ∧ IsPathL G P2 ∧
      List.Disjoint P P1 ∧ List.Disjoint P P2 ∧ List.Disjoint P1 P2 ∧
      (∃ x y, P.getLast? = some x ∧ P1.head? = some y ∧ G.Adj x y) ∧
      (∃ x y, P2.head? = some x ∧ P.head? = some y ∧ G.Adj x y) ∧
      a ≤ P.length + 2 ∧
      OrderGE ((B.filter (fun X => Disjoint X P.toFinset)).filter
        (fun X => ¬ Disjoint X P1.toFinset)) t ∧
      OrderGE ((B.filter (fun X => Disjoint X P.toFinset)).filter
        (fun X => ¬ Disjoint X P2.toFinset)) t ∧
      OrderGE (B.filter (fun X => Disjoint X P.toFinset ∧ Disjoint X P1.toFinset ∧
        Disjoint X P2.toFinset)) R := by
  have h3 : OrderGE B 3 := orderGE_mono B B _ 3 subset_rfl (by omega) hord
  obtain ⟨c, hc, hhit⟩ := hitting_cycle G B hB h3
  obtain ⟨-, hcnd, hcch, a0, b0, hca, hcb, hcab⟩ := hc
  -- the path P
  obtain ⟨n, hPord, Z, hZcard, hZcov⟩ := split_initial B c (a - 2) hhit
    (orderGE_mono B B _ _ subset_rfl (by omega) hord)
  have hPne : c.take n ≠ [] := config.ne_nil_of_orderGE B _ (a - 2) (by omega) hPord
  have hPlen : a - 2 ≤ (c.take n).length := config.len_of_orderGE B _ _ hPord
  have hcPR : c.take n ++ c.drop n = c := List.take_append_drop n c
  have hB1ord : OrderGE (B.filter (fun X => Disjoint X (c.take n).toFinset)) (2 * t + R) := by
    have := config.orderGE_rest' B _ hord (fun X => ∃ x ∈ c.take n, x ∈ X) Z hZcov
    refine orderGE_mono _ _ _ _ ?_ (by omega) this
    intro X hX
    rw [Finset.mem_filter] at hX ⊢
    refine ⟨hX.1, ?_⟩
    by_contra h
    exact hX.2 ((config.not_disj_iff X _).mp h)
  have hit1 : ∀ X ∈ B.filter (fun X => Disjoint X (c.take n).toFinset),
      ∃ x ∈ c.drop n, x ∈ X := by
    intro X hX
    rw [Finset.mem_filter] at hX
    obtain ⟨x, hxc, hxX⟩ := hhit X hX.1
    refine ⟨x, ?_, hxX⟩
    rw [← hcPR, List.mem_append] at hxc
    rcases hxc with h | h
    · exact absurd ⟨x, h, hxX⟩ ((config.not_disj_iff X _).not.mp (not_not.mpr hX.2))
    · exact h
  -- the path P1
  obtain ⟨n1, hP1ord, Z1, hZ1card, hZ1cov⟩ := split_initial _ (c.drop n) t hit1
    (orderGE_mono _ _ _ _ subset_rfl (by omega) hB1ord)
  have hP1ne : (c.drop n).take n1 ≠ [] := config.ne_nil_of_orderGE _ _ t ht hP1ord
  have hR12 : (c.drop n).take n1 ++ (c.drop n).drop n1 = c.drop n := List.take_append_drop n1 _
  have hB2ord : OrderGE ((B.filter (fun X => Disjoint X (c.take n).toFinset)).filter
      (fun X => Disjoint X ((c.drop n).take n1).toFinset)) (t + R) := by
    have := config.orderGE_rest' _ _ hB1ord (fun X => ∃ x ∈ (c.drop n).take n1, x ∈ X) Z1 hZ1cov
    refine orderGE_mono _ _ _ _ ?_ (by omega) this
    intro X hX
    rw [Finset.mem_filter] at hX ⊢
    refine ⟨hX.1, ?_⟩
    by_contra h
    exact hX.2 ((config.not_disj_iff X _).mp h)
  have hit2 : ∀ X ∈ (B.filter (fun X => Disjoint X (c.take n).toFinset)).filter
      (fun X => Disjoint X ((c.drop n).take n1).toFinset),
      ∃ x ∈ ((c.drop n).drop n1).reverse, x ∈ X := by
    intro X hX
    rw [Finset.mem_filter] at hX
    obtain ⟨x, hxc, hxX⟩ := hit1 X hX.1
    refine ⟨x, ?_, hxX⟩
    rw [List.mem_reverse]
    rw [← hR12, List.mem_append] at hxc
    rcases hxc with h | h
    · exact absurd ⟨x, h, hxX⟩ ((config.not_disj_iff X _).not.mp (not_not.mpr hX.2))
    · exact h
  -- the path P2
  obtain ⟨n2, hP2ord, Z2, hZ2card, hZ2cov⟩ := split_initial _ _ t hit2
    (orderGE_mono _ _ _ _ subset_rfl (by omega) hB2ord)
  have hP2ne : (((c.drop n).drop n1).reverse.take n2) ≠ [] :=
    config.ne_nil_of_orderGE _ _ t ht hP2ord
  have hB3ord := config.orderGE_rest' _ _ hB2ord
    (fun X => ∃ x ∈ ((c.drop n).drop n1).reverse.take n2, x ∈ X) Z2 hZ2cov
  have hP2sub : ∀ x ∈ ((c.drop n).drop n1).reverse.take n2, x ∈ (c.drop n).drop n1 := by
    intro x hx
    exact List.mem_reverse.mp (List.mem_of_mem_take hx)
  have hR2ne : (c.drop n).drop n1 ≠ [] := by
    intro h
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hP2ne
    have := hP2sub x hx
    rw [h] at this
    simp at this
  have hP2head : (((c.drop n).drop n1).reverse.take n2).head? = ((c.drop n).drop n1).getLast? := by
    rw [List.head?_take, if_neg, List.head?_reverse]
    intro h0
    apply hP2ne
    simp [h0]
  -- generalize
  generalize hP : c.take n = P at *
  generalize hRl : c.drop n = Rl at *
  generalize hP1 : Rl.take n1 = P1 at *
  generalize hRl2 : Rl.drop n1 = Rl2 at *
  generalize hP2 : Rl2.reverse.take n2 = P2 at *
  subst hcPR hR12
  have hnd1 := List.nodup_append'.mp hcnd
  have hnd2 := List.nodup_append'.mp hnd1.2.1
  have hch1 := List.isChain_append.mp hcch
  have hch2 := List.isChain_append.mp hch1.2.1
  have hRl2rev : Rl2.reverse.IsChain G.Adj := by
    rw [List.isChain_reverse]
    exact hch2.2.1.imp (fun _ _ h => h.symm)
  refine ⟨P, P1, P2, ⟨hPne, hnd1.1, hch1.1⟩, ⟨hP1ne, hnd2.1, hch2.1⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · refine ⟨hP2ne, ?_, ?_⟩
    · rw [← hP2]
      exact (List.nodup_reverse.mpr hnd2.2.1).sublist (List.take_sublist _ _)
    · rw [← hP2]
      exact hRl2rev.take _
  · intro x hx hx1
    exact hnd1.2.2 hx (List.mem_append_left _ hx1)
  · intro x hx hx2
    exact hnd1.2.2 hx (List.mem_append_right _ (hP2sub x hx2))
  · intro x hx1 hx2
    exact hnd2.2.2 hx1 (hP2sub x hx2)
  · have hx := List.getLast?_eq_getLast hPne
    have hy := List.head?_eq_head hP1ne
    refine ⟨_, _, hx, hy, hch1.2.2 _ hx _ ?_⟩
    rw [List.head?_append_of_ne_nil _ hP1ne]
    exact hy
  · refine ⟨b0, a0, ?_, ?_, hcab⟩
    · rw [List.getLast?_append_of_ne_nil P (by simp [hR2ne]),
        List.getLast?_append_of_ne_nil P1 hR2ne] at hcb
      rw [hP2head, hcb]
    · rw [List.head?_append_of_ne_nil _ hPne] at hca
      exact hca
  · omega
  · refine orderGE_mono _ _ _ _ ?_ le_rfl hP1ord
    intro X hX
    rw [Finset.mem_filter] at hX ⊢
    exact ⟨hX.1, (config.not_disj_iff X _).mpr hX.2⟩
  · refine orderGE_mono _ _ _ _ ?_ le_rfl hP2ord
    intro X hX
    rw [Finset.mem_filter, Finset.mem_filter] at hX
    rw [Finset.mem_filter]
    exact ⟨hX.1.1, (config.not_disj_iff X _).mpr hX.2⟩
  · refine orderGE_mono _ _ _ _ ?_ (by omega) hB3ord
    intro X hX
    simp only [Finset.mem_filter] at hX ⊢
    refine ⟨hX.1.1.1, hX.1.1.2, hX.1.2, ?_⟩
    by_contra h
    exact hX.2 ((config.not_disj_iff X _).mp h)

/-! ## Group 3: Menger and Lemma 4.1 -/

namespace MengerAux

/-- Reachability separator. -/
def Sep (G : SimpleGraph V) (A B Z : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, a ∉ Z → b ∉ Z → ¬ (delV G Z).Reachable a b

/-- Reachable from `A \ S` avoiding `S`. -/
def Rch (H : SimpleGraph V) (S A : Finset V) (v : V) : Prop :=
  ∃ a ∈ A, a ∉ S ∧ (delV H S).Reachable a v

theorem reach_closed {H : SimpleGraph V} (C : V → Prop) (hC : ∀ u w, C u → H.Adj u w → C w)
    {a b : V} (ha : C a) (h : H.Reachable a b) : C b := by
  obtain ⟨p⟩ := h
  revert ha
  induction p with
  | nil => exact id
  | cons hadj _ ih => intro ha; exact ih (hC _ _ ha hadj)

theorem reach_not_mem {G : SimpleGraph V} {Z : Finset V} {a v : V}
    (h : (delV G Z).Reachable a v) (ha : a ∉ Z) : v ∉ Z :=
  reach_closed (fun v => v ∉ Z) (fun _ _ _ (h : (delV G Z).Adj _ _) => h.2.2) ha h

theorem delV_mono {H G : SimpleGraph V} (h : H ≤ G) (Z : Finset V) : delV H Z ≤ delV G Z :=
  fun _ _ hab => ⟨h hab.1, hab.2⟩

theorem delV_anti (G : SimpleGraph V) {Z Z' : Finset V} (h : Z ⊆ Z') : delV G Z' ≤ delV G Z :=
  fun _ _ hab => ⟨hab.1, fun ha => hab.2.1 (h ha), fun hb => hab.2.2 (h hb)⟩

theorem sep_symm {G : SimpleGraph V} {A B Z : Finset V} (h : Sep G A B Z) : Sep G B A Z :=
  fun b hb a ha hbZ haZ hr => h a ha b hb haZ hbZ hr.symm

theorem chain_reach (H : SimpleGraph V) (Z : Finset V) : ∀ (p : List V) (h0 : V),
    (h0 :: p).IsChain H.Adj → (∀ v ∈ h0 :: p, v ∉ Z) → ∀ v ∈ h0 :: p, (delV H Z).Reachable h0 v
  | [], h0, _, _, v, hv => by
    simp only [List.mem_singleton] at hv
    subst hv
    exact SimpleGraph.Reachable.refl _
  | h1 :: p, h0, hc, hZ, v, hv => by
    rw [List.isChain_cons_cons] at hc
    have e : (delV H Z).Reachable h0 h1 :=
      SimpleGraph.Adj.reachable ⟨hc.1, hZ h0 (by simp), hZ h1 (by simp)⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact SimpleGraph.Reachable.refl _
    · exact e.trans (chain_reach H Z p h1 hc.2 (fun w hw => hZ w (List.mem_cons_of_mem _ hw)) v hv)

theorem list_reach (H : SimpleGraph V) (Z : Finset V) (p : List V) (hc : p.IsChain H.Adj)
    (hZ : ∀ v ∈ p, v ∉ Z) (a : V) (ha : p.head? = some a) :
    ∀ v ∈ p, (delV H Z).Reachable a v := by
  cases p with
  | nil => simp at ha
  | cons h0 p =>
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    exact chain_reach H Z p h0 hc hZ

/-- A path avoiding a separator contradicts it. -/
theorem sep_hit {G : SimpleGraph V} {A B Z : Finset V} (hS : Sep G A B Z) (p : List V)
    (hp : IsPathL G p) (hA : ∃ a ∈ A, p.head? = some a) (hB : ∃ b ∈ B, p.getLast? = some b) :
    ∃ z ∈ p, z ∈ Z := by
  by_contra hc
  push_neg at hc
  obtain ⟨a, ha, hpa⟩ := hA
  obtain ⟨b, hb, hpb⟩ := hB
  have hr := list_reach G Z p hp.2.2 hc a hpa b (List.mem_of_getLast? hpb)
  exact hS a ha b hb (hc a (List.mem_of_mem_head? hpa)) (hc b (List.mem_of_getLast? hpb)) hr

theorem isPathL_mono {H G : SimpleGraph V} (h : H ≤ G) {p : List V} (hp : IsPathL H p) :
    IsPathL G p :=
  ⟨hp.1, hp.2.1, hp.2.2.imp (fun _ _ hab => h hab)⟩

theorem isABPath_mono {H G : SimpleGraph V} (h : H ≤ G) {A B : Finset V} {p : List V}
    (hp : IsABPath H A B p) : IsABPath G A B p :=
  ⟨isPathL_mono h hp.1, hp.2⟩

/-! Trimming a path to an `A`–`B` path -/

theorem suffA (A : Finset V) : ∀ p : List V, (∃ v ∈ p, v ∈ A) →
    ∃ q l, l ++ q = p ∧ (∃ a ∈ A, q.head? = some a) ∧ ∀ v ∈ q.tail, v ∉ A
  | [], h => by simp at h
  | h :: t, hex => by
    by_cases ht : ∃ v ∈ t, v ∈ A
    · obtain ⟨q, l, hq, h1, h2⟩ := suffA A t ht
      exact ⟨q, h :: l, by simp [hq], h1, h2⟩
    · push_neg at ht
      refine ⟨h :: t, [], rfl, ⟨h, ?_, rfl⟩, ?_⟩
      · obtain ⟨v, hv, hvA⟩ := hex
        rcases List.mem_cons.1 hv with rfl | hv
        · exact hvA
        · exact absurd hvA (ht v hv)
      · simpa using ht

theorem prefB (B : Finset V) : ∀ p : List V, (∃ v ∈ p, v ∈ B) →
    ∃ q r, q ++ r = p ∧ (∃ b ∈ B, q.getLast? = some b) ∧ ∀ v ∈ q.dropLast, v ∉ B
  | [], h => by simp at h
  | h :: t, hex => by
    by_cases hh : h ∈ B
    · exact ⟨[h], t, rfl, ⟨h, hh, rfl⟩, by simp⟩
    · have ht : ∃ v ∈ t, v ∈ B := by
        obtain ⟨v, hv, hvB⟩ := hex
        rcases List.mem_cons.1 hv with rfl | hv
        · exact absurd hvB hh
        · exact ⟨v, hv, hvB⟩
      obtain ⟨q, r, hr, ⟨b, hb, hqb⟩, h2⟩ := prefB B t ht
      cases q with
      | nil => simp at hqb
      | cons c q =>
        refine ⟨h :: c :: q, r, by simp [← hr], ⟨b, hb, by simpa using hqb⟩, ?_⟩
        intro v hv
        rw [List.dropLast_cons₂] at hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact hh
        · exact h2 v hv

theorem trim (G : SimpleGraph V) (A B : Finset V) (p : List V) (hp : IsPathL G p)
    (hA : ∃ a ∈ A, p.head? = some a) (hB : ∃ b ∈ B, p.getLast? = some b) :
    ∃ q, (∀ v ∈ q, v ∈ p) ∧ IsABPath G A B q := by
  obtain ⟨a, ha, hpa⟩ := hA
  obtain ⟨b, hb, hpb⟩ := hB
  obtain ⟨q1, l, hl, ⟨a1, ha1, hq1a⟩, hq1t⟩ :=
    suffA A p ⟨a, List.mem_of_mem_head? hpa, ha⟩
  have hq1ne : q1 ≠ [] := by rintro rfl; simp at hq1a
  have hq1b : q1.getLast? = some b := by
    rw [← hpb, ← hl, List.getLast?_append_of_ne_nil _ hq1ne]
  obtain ⟨q2, r, hr, ⟨b2, hb2, hq2b⟩, hq2d⟩ :=
    prefB B q1 ⟨b, List.mem_of_getLast? hq1b, hb⟩
  cases q2 with
  | nil => simp at hq2b
  | cons d q2 =>
    have hq1 : q1 = d :: (q2 ++ r) := by rw [← hr]; rfl
    subst hq1 hl
    have hsub : List.Sublist (d :: q2) (l ++ d :: (q2 ++ r)) := by
      have : List.Sublist (d :: q2) (d :: (q2 ++ r)) := by
        rw [← List.cons_append]; exact List.sublist_append_left _ _
      exact this.trans (List.sublist_append_right l _)
    have hch : (d :: q2).IsChain G.Adj := by
      have h1 := hp.2.2.right_of_append
      rw [← List.cons_append] at h1
      exact h1.left_of_append
    refine ⟨d :: q2, fun v hv => hsub.subset hv, ⟨by simp, hp.2.1.sublist hsub, hch⟩,
      ⟨a1, ha1, by simpa using hq1a⟩, ⟨b2, hb2, hq2b⟩, ?_, hq2d⟩
    intro v hv
    exact hq1t v (by simp only [List.tail_cons] at hv ⊢; exact List.mem_append_left _ hv)

/-! Base case: no edges -/

theorem menger_base (G : SimpleGraph V) (hG : ∀ u v, ¬ G.Adj u v) (A B : Finset V) (k : ℕ)
    (h : ∀ Z, Sep G A B Z → k ≤ Z.card) :
    ∃ P : Fin k → List V, (∀ i, IsABPath G A B (P i)) ∧
      ∀ i j, i ≠ j → List.Disjoint (P i) (P j) := by
  have hsep : Sep G A B (A ∩ B) := by
    intro a ha b hb haZ _ hr
    have : b = a := reach_closed (H := delV G (A ∩ B)) (fun v => v = a)
      (fun u w _ huw => absurd huw.1 (hG u w)) rfl hr
    subst this
    exact haZ (Finset.mem_inter.2 ⟨ha, hb⟩)
  have hk := h _ hsep
  let e := (A ∩ B).equivFinOfCardEq rfl
  let f : Fin k → V := fun i => (e.symm (Fin.castLE hk i)).1
  have hf : ∀ i, f i ∈ A ∩ B := fun i => (e.symm (Fin.castLE hk i)).2
  have hfi : Function.Injective f := by
    intro i j hij
    have := Subtype.val_injective hij
    exact Fin.castLE_injective hk (e.symm.injective this)
  refine ⟨fun i => [f i], fun i => ?_, fun i j hij => ?_⟩
  · have h1 := Finset.mem_inter.1 (hf i)
    exact ⟨⟨by simp, by simp, List.isChain_singleton _⟩, ⟨f i, h1.1, rfl⟩, ⟨f i, h1.2, rfl⟩,
      by simp, by simp⟩
  · intro v hv1 hv2
    simp only [List.mem_singleton] at hv1 hv2
    exact hij (hfi (hv1.symm.trans hv2))

/-! Separator transfer -/

theorem sepA {G H : SimpleGraph V} {x y : V}
    (hHe : ∀ u w, G.Adj u w → ¬ H.Adj u w → (u = x ∧ w = y) ∨ (u = y ∧ w = x))
    {A B S T : Finset V} (hS : Sep H A B S) (hy : Rch H S B y)
    (hT : Sep H A (insert x S) T) : Sep G A B T := by
  intro a ha b hb haT _ hr
  have haX : a ∉ T ∪ insert x S := by
    intro hm
    rcases Finset.mem_union.1 hm with h1 | h1
    · exact haT h1
    · exact hT a ha a h1 haT haT (SimpleGraph.Reachable.refl _)
  have hSsub : S ⊆ T ∪ insert x S :=
    fun v hv => Finset.mem_union_right _ (Finset.mem_insert_of_mem hv)
  have hTsub : T ⊆ T ∪ insert x S := Finset.subset_union_left
  have haS : a ∉ S := fun h => haX (hSsub h)
  have hC : (delV H (T ∪ insert x S)).Reachable a b := by
    refine reach_closed (H := delV G T) (fun v => (delV H (T ∪ insert x S)).Reachable a v) ?_
      (SimpleGraph.Reachable.refl _) hr
    intro u w hu huw
    have huX : u ∉ T ∪ insert x S := reach_not_mem hu haX
    by_cases hH : H.Adj u w
    · by_cases hw : w ∈ insert x S
      · exfalso
        have hu' : (delV H T).Reachable a u := hu.mono (delV_anti H hTsub)
        exact hT a ha w hw haT huw.2.2
          (hu'.trans (SimpleGraph.Adj.reachable ⟨hH, huw.2.1, huw.2.2⟩))
      · have hwX : w ∉ T ∪ insert x S := by
          intro hm
          rcases Finset.mem_union.1 hm with h1 | h1
          · exact huw.2.2 h1
          · exact hw h1
        exact hu.trans (SimpleGraph.Adj.reachable ⟨hH, huX, hwX⟩)
    · exfalso
      rcases hHe u w huw.1 hH with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact huX (Finset.mem_union_right _ (h1 ▸ Finset.mem_insert_self _ _))
      · obtain ⟨b', hb', hb'S, hrb⟩ := hy
        have hu' : (delV H S).Reachable a y := h1 ▸ hu.mono (delV_anti H hSsub)
        exact hS a ha b' hb' haS hb'S (hu'.trans hrb.symm)
  have hbX : b ∉ T ∪ insert x S := reach_not_mem hC haX
  exact hS a ha b hb haS (fun h => hbX (hSsub h)) (hC.mono (delV_anti H hSsub))

theorem sepB {G H : SimpleGraph V} {x y : V}
    (hHe : ∀ u w, G.Adj u w → ¬ H.Adj u w → (u = x ∧ w = y) ∨ (u = y ∧ w = x))
    {A B S T : Finset V} (hS : Sep H A B S) (hx : Rch H S A x)
    (hT : Sep H (insert y S) B T) : Sep G A B T :=
  sep_symm (sepA (x := y) (y := x) (fun u w h1 h2 => (hHe u w h1 h2).symm) (sep_symm hS) hx
    (sep_symm hT))

theorem exit_edge {G H : SimpleGraph V} {x y : V}
    (hHe : ∀ u w, G.Adj u w → ¬ H.Adj u w → (u = x ∧ w = y) ∨ (u = y ∧ w = x))
    {S : Finset V} {a b : V} (hr : (delV G S).Reachable a b) (hn : ¬ (delV H S).Reachable a b) :
    ∃ u, (delV H S).Reachable a u ∧ (u = x ∨ u = y) := by
  by_contra hne
  apply hn
  refine reach_closed (H := delV G S) (fun v => (delV H S).Reachable a v) ?_
    (SimpleGraph.Reachable.refl _) hr
  intro u w hu huw
  by_cases hH : H.Adj u w
  · exact hu.trans (SimpleGraph.Adj.reachable ⟨hH, huw.2.1, huw.2.2⟩)
  · exfalso
    rcases hHe u w huw.1 hH with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne ⟨u, hu, Or.inl h1⟩
    · exact hne ⟨u, hu, Or.inr h1⟩

/-! The main step -/

theorem core {G H : SimpleGraph V} {x y : V} (hxy : G.Adj x y) (hHG : H ≤ G)
    (hHe : ∀ u w, G.Adj u w → ¬ H.Adj u w → (u = x ∧ w = y) ∨ (u = y ∧ w = x))
    (IH : ∀ (A B : Finset V) (k : ℕ), (∀ Z, Sep H A B Z → k ≤ Z.card) →
      ∃ P : Fin k → List V, (∀ i, IsABPath H A B (P i)) ∧
        ∀ i j, i ≠ j → List.Disjoint (P i) (P j))
    (A B : Finset V) (k : ℕ) (h : ∀ Z, Sep G A B Z → k ≤ Z.card)
    (S : Finset V) (hS : Sep H A B S) (hSk : S.card < k) (hx : Rch H S A x)
    (hy : Rch H S B y) :
    ∃ P : Fin k → List V, (∀ i, IsABPath G A B (P i)) ∧
      ∀ i j, i ≠ j → List.Disjoint (P i) (P j) := by
  have hRR : ∀ v, Rch H S A v → Rch H S B v → False := by
    rintro v ⟨a, ha, haS, hra⟩ ⟨b, hb, hbS, hrb⟩
    exact hS a ha b hb haS hbS (hra.trans hrb.symm)
  have hRS : ∀ {C : Finset V} {v : V}, Rch H S C v → v ∉ S := by
    rintro C v ⟨a, _, haS, hra⟩
    exact reach_not_mem hra haS
  have hxS : x ∉ S := hRS hx
  have hyS : y ∉ S := hRS hy
  have hxy' : x ≠ y := G.ne_of_adj hxy
  obtain ⟨P, hP, hPd⟩ := IH A (insert x S) k (fun T hT => h T (sepA hHe hS hy hT))
  obtain ⟨Q, hQ, hQd⟩ := IH (insert y S) B k (fun T hT => h T (sepB hHe hS hx hT))
  obtain ⟨Lf, hLf⟩ : ∃ Lf : V → Prop, ∀ v, Lf v ↔ (Rch H S A v ∨ v = x) := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨Rt, hRt⟩ : ∃ Rt : V → Prop, ∀ v, Rt v ↔ (Rch H S B v ∨ v ∈ S ∨ v = y) :=
    ⟨_, fun _ => Iff.rfl⟩
  have hLR : ∀ v, Lf v → Rt v → False := by
    intro v h1 h2
    rw [hLf] at h1
    rw [hRt] at h2
    rcases h1 with hv | hv <;> rcases h2 with hv' | hv' | hv'
    · exact hRR v hv hv'
    · exact hRS hv hv'
    · exact hRR v hv (hv' ▸ hy)
    · exact hRR v (hv ▸ hx) hv'
    · exact hxS (hv ▸ hv')
    · exact hxy' (hv.symm.trans hv')
  -- facts about the left paths
  have hPl : ∀ i, ∃ z, (P i).getLast? = some z ∧ z ∈ insert x S := fun i => by
    obtain ⟨z, hz, h1⟩ := (hP i).2.2.1
    exact ⟨z, h1, hz⟩
  choose lst hlst hlstX using hPl
  have hPsplit : ∀ i, (P i).dropLast ++ [lst i] = P i :=
    fun i => List.dropLast_append_getLast? _ (hlst i)
  have hPdl : ∀ i, ∀ v ∈ (P i).dropLast, Rch H S A v := by
    intro i v hv
    obtain ⟨⟨hne, _, hch⟩, ⟨a, ha, hpa⟩, _, _, hdl⟩ := hP i
    have hdlS : ∀ w ∈ (P i).dropLast, w ∉ S :=
      fun w hw hwS => hdl w hw (Finset.mem_insert_of_mem hwS)
    have hha : (P i).dropLast.head? = some a := by
      cases hPi : P i with
      | nil => exact absurd hPi hne
      | cons c t =>
        rw [hPi] at hpa hv
        cases t with
        | nil => simp at hv
        | cons d t => simpa [List.dropLast_cons₂] using hpa
    have haS : a ∉ S := hdlS a (List.mem_of_mem_head? hha)
    exact ⟨a, ha, haS, list_reach H S _ hch.dropLast hdlS a hha v hv⟩
  -- facts about the right paths
  have hQh : ∀ j, ∃ z, (Q j).head? = some z ∧ z ∈ insert y S := fun j => by
    obtain ⟨z, hz, h1⟩ := (hQ j).2.1
    exact ⟨z, h1, hz⟩
  choose hd hhd hhdX using hQh
  have hQt : ∀ j, ∀ v ∈ (Q j).tail, Rch H S B v := by
    intro j v hv
    obtain ⟨⟨hne, _, hch⟩, _, ⟨b, hb, hqb⟩, htl, _⟩ := hQ j
    have htS : ∀ w ∈ (Q j).tail, w ∉ S :=
      fun w hw hwS => htl w hw (Finset.mem_insert_of_mem hwS)
    cases hQj : Q j with
    | nil => exact absurd hQj hne
    | cons c t =>
      rw [hQj] at hv hqb htS hch
      cases t with
      | nil => simp at hv
      | cons d t =>
        simp only [List.tail_cons] at hv htS
        rw [List.getLast?_cons_cons] at hqb
        have r1 := list_reach H S (d :: t) hch.tail htS d rfl
        have hbS : b ∉ S := htS b (List.mem_of_getLast? hqb)
        exact ⟨b, hb, hbS, (r1 b (List.mem_of_getLast? hqb)).symm.trans (r1 v hv)⟩
  have hQR : ∀ j, ∀ v ∈ Q j, Rt v := by
    intro j v hv
    rw [hRt]
    cases hQj : Q j with
    | nil => exact absurd hQj (hQ j).1.1
    | cons c t =>
      have hc : hd j = c := by
        have := hhd j
        rw [hQj] at this
        simpa using this.symm
      rw [hQj] at hv
      rcases List.mem_cons.1 hv with hv | hv
      · have := hhdX j
        rw [hc, ← hv] at this
        rcases Finset.mem_insert.1 this with h1 | h1
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h1)
      · exact Or.inl (hQt j v (by rw [hQj]; exact hv))
  -- matching
  have hdinj : Function.Injective hd := by
    intro j j' hjj
    by_contra hne
    exact hQd j j' hne (List.mem_of_mem_head? (hhd j))
      (by rw [hjj]; exact List.mem_of_mem_head? (hhd j'))
  have hsurj : ∀ z ∈ insert y S, ∃ j, hd j = z := by
    have hsub : Finset.univ.image hd ⊆ insert y S := by
      intro z hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      exact hhdX j
    have hcard : (insert y S).card ≤ (Finset.univ.image hd).card := by
      rw [Finset.card_image_of_injective _ hdinj, Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem hyS]
      omega
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    intro z hz
    rw [← heq] at hz
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hz
    exact ⟨j, hj⟩
  have hlS : ∀ i, lst i ≠ x → lst i ∈ S := fun i h1 => by
    rcases Finset.mem_insert.1 (hlstX i) with h2 | h2
    · exact absurd h2 h1
    · exact h2
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin k → V, ∀ i, τ i = if lst i = x then y else lst i :=
    ⟨_, fun _ => rfl⟩
  have hτX : ∀ i, τ i ∈ insert y S := by
    intro i
    rw [hτ]
    by_cases h1 : lst i = x
    · rw [if_pos h1]; exact Finset.mem_insert_self _ _
    · rw [if_neg h1]; exact Finset.mem_insert_of_mem (hlS i h1)
  choose σ hσ using fun i => hsurj (τ i) (hτX i)
  have hlstinj : Function.Injective lst := by
    intro i i' hii
    by_contra hne
    exact hPd i i' hne (List.mem_of_getLast? (hlst i))
      (by rw [hii]; exact List.mem_of_getLast? (hlst i'))
  have hσinj : Function.Injective σ := by
    intro i i' hii
    have hτe : τ i = τ i' := by rw [← hσ i, ← hσ i', hii]
    apply hlstinj
    rw [hτ, hτ] at hτe
    by_cases h1 : lst i = x <;> by_cases h2 : lst i' = x
    · rw [h1, h2]
    · rw [if_pos h1, if_neg h2] at hτe
      exact absurd (hτe ▸ hlS i' h2) hyS
    · rw [if_neg h1, if_pos h2] at hτe
      exact absurd (hτe ▸ hlS i h1) hyS
    · rw [if_neg h1, if_neg h2] at hτe
      exact hτe
  -- the combined paths
  obtain ⟨L, hL⟩ : ∃ L : Fin k → List V, ∀ i, L i = if lst i = x then P i else (P i).dropLast :=
    ⟨_, fun _ => rfl⟩
  have hLP : ∀ i, ∀ v ∈ L i, v ∈ P i := by
    intro i v hv
    rw [hL] at hv
    split_ifs at hv
    · exact hv
    · rw [← hPsplit i]; exact List.mem_append_left _ hv
  have hLL : ∀ i, ∀ v ∈ L i, Lf v := by
    intro i v hv
    rw [hLf]
    rw [hL] at hv
    split_ifs at hv with h1
    · rw [← hPsplit i] at hv
      rcases List.mem_append.1 hv with hv | hv
      · exact Or.inl (hPdl i v hv)
      · rw [List.mem_singleton] at hv
        exact Or.inr (hv.trans h1)
    · exact Or.inl (hPdl i v hv)
  have hLn : ∀ i, (L i).Nodup := by
    intro i
    have hn := (hP i).1.2.1
    rw [hL]
    split_ifs
    · exact hn
    · rw [← hPsplit i] at hn
      exact (List.nodup_append.1 hn).1
  have hLc : ∀ i, (L i).IsChain G.Adj := by
    intro i
    have hc := (hP i).1.2.2.imp (fun _ _ hab => hHG hab)
    rw [hL]
    split_ifs
    · exact hc
    · exact hc.dropLast
  have hLQ : ∀ i, ∀ u ∈ (L i).getLast?, ∀ w ∈ (Q (σ i)).head?, G.Adj u w := by
    intro i u hu w hw
    have hw' : w = τ i := by
      rw [← hσ i]
      exact (Option.some.inj ((hhd (σ i)).symm.trans hw)).symm
    rw [hL] at hu
    rw [hτ] at hw'
    split_ifs at hu hw' with h1
    · have hu' : u = lst i := Option.some.inj (hu.symm.trans (hlst i))
      rw [hu', hw', h1]
      exact hxy
    · have hc := (hP i).1.2.2
      rw [← hPsplit i] at hc
      have := (List.isChain_append.1 hc).2.2 u hu (lst i) rfl
      rw [hw']
      exact hHG this
  have hRpath : ∀ i, IsPathL G (L i ++ Q (σ i)) := by
    intro i
    refine ⟨by simp [(hQ (σ i)).1.1], ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hLn i, (hQ (σ i)).1.2.1, ?_⟩
      intro a ha b hb hab
      subst hab
      exact hLR a (hLL i a ha) (hQR (σ i) a hb)
    · exact List.IsChain.append (hLc i)
        ((hQ (σ i)).1.2.2.imp (fun _ _ hab => hHG hab)) (hLQ i)
  have hRhead : ∀ i, ∃ a ∈ A, (L i ++ Q (σ i)).head? = some a := by
    intro i
    obtain ⟨a, ha, hpa⟩ := (hP i).2.1
    rw [List.head?_append, hL]
    split_ifs with h1
    · exact ⟨a, ha, by rw [hpa]; rfl⟩
    · cases hdl : (P i).dropLast with
      | nil =>
        have hPi := hPsplit i
        rw [hdl] at hPi
        rw [← hPi] at hpa
        simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hpa
        refine ⟨a, ha, ?_⟩
        rw [hhd (σ i), hσ i, hτ, if_neg h1, hpa]
        rfl
      | cons c t =>
        have hPi := hPsplit i
        rw [hdl] at hPi
        rw [← hPi] at hpa
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hpa
        exact ⟨a, ha, by rw [hpa]; rfl⟩
  have hRlast : ∀ i, ∃ b ∈ B, (L i ++ Q (σ i)).getLast? = some b := by
    intro i
    obtain ⟨b, hb, hqb⟩ := (hQ (σ i)).2.2.1
    exact ⟨b, hb, by rw [List.getLast?_append, hqb]; rfl⟩
  choose R hRsub hR using fun i => trim G A B _ (hRpath i) (hRhead i) (hRlast i)
  refine ⟨R, hR, ?_⟩
  intro i i' hii v hv hv'
  rcases List.mem_append.1 (hRsub i v hv) with h1 | h1 <;>
    rcases List.mem_append.1 (hRsub i' v hv') with h2 | h2
  · exact hPd i i' hii (hLP i v h1) (hLP i' v h2)
  · exact hLR v (hLL i v h1) (hQR _ v h2)
  · exact hLR v (hLL i' v h2) (hQR _ v h1)
  · exact hQd (σ i) (σ i') (fun h => hii (hσinj h)) h1 h2

theorem step {G H : SimpleGraph V} {x y : V} (hxy : G.Adj x y) (hHG : H ≤ G)
    (hHe : ∀ u w, G.Adj u w → ¬ H.Adj u w → (u = x ∧ w = y) ∨ (u = y ∧ w = x))
    (IH : ∀ (A B : Finset V) (k : ℕ), (∀ Z, Sep H A B Z → k ≤ Z.card) →
      ∃ P : Fin k → List V, (∀ i, IsABPath H A B (P i)) ∧
        ∀ i j, i ≠ j → List.Disjoint (P i) (P j))
    (A B : Finset V) (k : ℕ) (h : ∀ Z, Sep G A B Z → k ≤ Z.card) :
    ∃ P : Fin k → List V, (∀ i, IsABPath G A B (P i)) ∧
      ∀ i j, i ≠ j → List.Disjoint (P i) (P j) := by
  by_cases hc : ∀ Z, Sep H A B Z → k ≤ Z.card
  · obtain ⟨P, hP, hPd⟩ := IH A B k hc
    exact ⟨P, fun i => isABPath_mono hHG (hP i), hPd⟩
  push_neg at hc
  obtain ⟨S, hS, hSk⟩ := hc
  have hGS : ¬ Sep G A B S := fun hs => absurd (h S hs) (by omega)
  simp only [Sep, not_forall, not_not] at hGS
  obtain ⟨a, ha, b, hb, haS, hbS, hr⟩ := hGS
  obtain ⟨u, hu, hux⟩ := exit_edge hHe hr (hS a ha b hb haS hbS)
  obtain ⟨u', hu', hux'⟩ := exit_edge hHe hr.symm (fun h => hS a ha b hb haS hbS h.symm)
  have hne : u ≠ u' := by
    rintro rfl
    exact hS a ha b hb haS hbS (hu.trans hu'.symm)
  rcases hux with rfl | rfl <;> rcases hux' with rfl | rfl
  · exact absurd rfl hne
  · exact core hxy hHG hHe IH A B k h S hS hSk ⟨a, ha, haS, hu⟩ ⟨b, hb, hbS, hu'⟩
  · exact core hxy.symm hHG (fun u w h1 h2 => (hHe u w h1 h2).symm) IH A B k h S hS hSk
      ⟨a, ha, haS, hu⟩ ⟨b, hb, hbS, hu'⟩
  · exact absurd rfl hne

theorem menger_ind : ∀ (n : ℕ) (G : SimpleGraph V), G.edgeSet.ncard ≤ n →
    ∀ (A B : Finset V) (k : ℕ), (∀ Z, Sep G A B Z → k ≤ Z.card) →
      ∃ P : Fin k → List V, (∀ i, IsABPath G A B (P i)) ∧
        ∀ i j, i ≠ j → List.Disjoint (P i) (P j) := by
  intro n
  induction n with
  | zero =>
    intro G hG
    apply menger_base G
    intro u v huv
    have : 0 < G.edgeSet.ncard := (Set.ncard_pos).2 ⟨s(u, v), huv⟩
    omega
  | succ n ih =>
    intro G hG
    by_cases hE : ∃ u v, G.Adj u v
    · obtain ⟨x, y, hxy⟩ := hE
      have hlt : (G.deleteEdges {s(x, y)}).edgeSet.ncard < G.edgeSet.ncard := by
        rw [SimpleGraph.edgeSet_deleteEdges]
        exact Set.ncard_diff_singleton_lt_of_mem hxy
      refine step (H := G.deleteEdges {s(x, y)}) hxy (SimpleGraph.deleteEdges_le _) ?_ (ih _ (by omega))
      intro u w huw hn
      rw [SimpleGraph.deleteEdges_adj] at hn
      push_neg at hn
      have := hn huw
      simpa only [Set.mem_singleton_iff, Sym2.eq_iff] using this
    · push_neg at hE
      exact menger_base G hE

end MengerAux

/-- Menger's theorem (vertex version, `S`–`T` paths). -/
theorem menger (G : SimpleGraph V) (S T : Finset V) (k : ℕ)
    (h : ∀ Z : Finset V, (∀ p, IsABPath G S T p → ∃ z ∈ p, z ∈ Z) → k ≤ Z.card) :
    ∃ P : Fin k → List V, (∀ i, IsABPath G S T (P i)) ∧
      ∀ i j, i ≠ j → List.Disjoint (P i) (P j) := by
  have hk : ∀ Z, MengerAux.Sep G S T Z → k ≤ Z.card :=
    fun Z hZ => h Z (fun p hp => MengerAux.sep_hit hZ p hp.1 hp.2.1 hp.2.2.1)
  exact MengerAux.menger_ind _ G le_rfl S T k hk

namespace blink

theorem walk_in_conn (G : SimpleGraph V) (X : Finset V) (hX : IsConn G X) (u v : V)
    (hu : u ∈ X) (hv : v ∈ X) : ∃ w : G.Walk u v, ∀ x ∈ w.support, x ∈ X := by
  obtain ⟨w⟩ := hX.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  have key : ∀ (a b : (X : Set V)) (w : (G.induce (X : Set V)).Walk a b),
      ∃ w' : G.Walk a b, ∀ x ∈ w'.support, x ∈ X := by
    intro a b w
    induction w with
    | nil => exact ⟨SimpleGraph.Walk.nil, by simp⟩
    | @cons a' b' c' h p ih =>
      obtain ⟨w', hw'⟩ := ih
      have h' : G.Adj (a' : V) (b' : V) := h
      refine ⟨SimpleGraph.Walk.cons h' w', ?_⟩
      intro x hx
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with hx | hx
      · rw [hx]; exact a'.2
      · exact hw' x hx
  exact key _ _ w

def Good (G : SimpleGraph V) (S T W : Finset V) (p : List V) : Prop :=
  IsPathL G p ∧ (∃ a ∈ S, p.head? = some a) ∧ (∃ b ∈ T, p.getLast? = some b) ∧ ∀ v ∈ p, v ∈ W

theorem extract (G : SimpleGraph V) (S T W : Finset V) :
    ∀ n (p : List V), p.length = n → Good G S T W p → ∃ q, IsABPath G S T q ∧ ∀ v ∈ q, v ∈ W := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro p hpn hp
  obtain ⟨⟨hne, hnd, hch⟩, ⟨a, haS, hpa⟩, ⟨b, hbT, hpb⟩, hW⟩ := hp
  by_cases h1 : ∃ x ∈ p.tail, x ∈ S
  · obtain ⟨x, hx, hxS⟩ := h1
    obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem (by simpa using hx)
    have hsuf : (x :: l2) <:+ (c :: (l1 ++ x :: l2)) := ⟨c :: l1, by simp⟩
    refine IH (x :: l2).length
      (by rw [← hpn]; simp only [List.length_cons, List.length_append]; omega) (x :: l2) rfl
      ⟨⟨by simp, hnd.sublist hsuf.sublist, hch.suffix hsuf⟩, ⟨x, hxS, rfl⟩, ⟨b, hbT, ?_⟩, ?_⟩
    · rw [← hpb]
      have : c :: (l1 ++ x :: l2) = (c :: l1) ++ (x :: l2) := by simp
      rw [this, List.getLast?_append, List.getLast?_eq_getLast (List.cons_ne_nil x l2),
        Option.some_or]
    · intro v hv
      exact hW v (hsuf.subset hv)
  by_cases h2 : ∃ x ∈ p.dropLast, x ∈ T
  · obtain ⟨x, hx, hxT⟩ := h2
    obtain ⟨l1, l2, hl⟩ := List.append_of_mem hx
    have hp' : p = l1 ++ x :: (l2 ++ [p.getLast hne]) := by
      calc p = p.dropLast ++ [p.getLast hne] := (List.dropLast_append_getLast hne).symm
        _ = l1 ++ x :: (l2 ++ [p.getLast hne]) := by rw [hl]; simp
    generalize p.getLast hne = e at hp'
    have hpeq : l1 ++ [x] ++ (l2 ++ [e]) = p := by rw [hp']; simp
    have hpre : (l1 ++ [x]) <+: p := ⟨l2 ++ [e], hpeq⟩
    have hch' : (l1 ++ [x] ++ (l2 ++ [e])).IsChain G.Adj := by rw [hpeq]; exact hch
    refine IH (l1 ++ [x]).length (by rw [← hpn, hp']; simp) (l1 ++ [x]) rfl
      ⟨⟨by simp, hnd.sublist hpre.sublist, hch'.left_of_append⟩, ⟨a, haS, ?_⟩, ⟨x, hxT, by simp⟩, ?_⟩
    · rw [← hpa, hp']
      simp [List.head?_append]
    · intro v hv
      exact hW v (hpre.subset hv)
  push_neg at h1 h2
  exact ⟨p, ⟨⟨hne, hnd, hch⟩, ⟨a, haS, hpa⟩, ⟨b, hbT, hpb⟩, h1, h2⟩, hW⟩

theorem good_of_walk (G : SimpleGraph V) (S T W : Finset V) (s u : V) (hs : s ∈ S) (hu : u ∈ T)
    (w : G.Walk s u) (hw : ∀ x ∈ w.support, x ∈ W) : Good G S T W w.bypass.support := by
  refine ⟨⟨w.bypass.support_ne_nil, w.bypass_isPath.support_nodup, w.bypass.isChain_adj_support⟩,
    ⟨s, hs, ?_⟩, ⟨u, hu, ?_⟩, ?_⟩
  · rw [← SimpleGraph.Walk.cons_tail_support]
    rfl
  · rw [List.getLast?_eq_getLast w.bypass.support_ne_nil, SimpleGraph.Walk.getLast_support]
  · intro x hx
    exact hw x (w.support_bypass_subset_support hx)

end blink

/-- Lemma 4.1: two sub-brambles of order `≥ t` are linked by `t` disjoint paths. -/
theorem bramble_link (G : SimpleGraph V) (B : Finset (Finset V)) (hB : IsBramble G B)
    (S T : Finset V) (t : ℕ)
    (hS : OrderGE (B.filter (fun X => ¬ Disjoint X S)) t)
    (hT : OrderGE (B.filter (fun X => ¬ Disjoint X T)) t) :
    ∃ Q : Fin t → List V, (∀ i, IsABPath G S T (Q i)) ∧
      ∀ i j, i ≠ j → List.Disjoint (Q i) (Q j) := by
  apply menger G S T t
  intro Z hZ
  by_contra hlt
  push_neg at hlt
  have hS' : ¬ Covers (B.filter (fun X => ¬ Disjoint X S)) Z := fun h => by
    have := hS Z h; omega
  have hT' : ¬ Covers (B.filter (fun X => ¬ Disjoint X T)) Z := fun h => by
    have := hT Z h; omega
  simp only [Covers, not_forall, Finset.mem_filter, not_not] at hS' hT'
  obtain ⟨X1, ⟨hX1B, hX1S⟩, hX1Z⟩ := hS'
  obtain ⟨X2, ⟨hX2B, hX2T⟩, hX2Z⟩ := hT'
  obtain ⟨s, hs1, hsS⟩ := Finset.not_disjoint_iff.mp hX1S
  obtain ⟨u, hu2, huT⟩ := Finset.not_disjoint_iff.mp hX2T
  have key : ∃ w : G.Walk s u, ∀ x ∈ w.support, x ∈ X1 ∪ X2 := by
    rcases hB.2 X1 hX1B X2 hX2B with ⟨y, hy⟩ | ⟨a, ha, b, hb, hab⟩
    · rw [Finset.mem_inter] at hy
      obtain ⟨w1, hw1⟩ := blink.walk_in_conn G X1 (hB.1 X1 hX1B) s y hs1 hy.1
      obtain ⟨w2, hw2⟩ := blink.walk_in_conn G X2 (hB.1 X2 hX2B) y u hy.2 hu2
      refine ⟨w1.append w2, ?_⟩
      intro x hx
      rw [SimpleGraph.Walk.mem_support_append_iff] at hx
      rcases hx with hx | hx
      · exact Finset.mem_union_left _ (hw1 x hx)
      · exact Finset.mem_union_right _ (hw2 x hx)
    · obtain ⟨w1, hw1⟩ := blink.walk_in_conn G X1 (hB.1 X1 hX1B) s a hs1 ha
      obtain ⟨w2, hw2⟩ := blink.walk_in_conn G X2 (hB.1 X2 hX2B) b u hb hu2
      refine ⟨w1.append (SimpleGraph.Walk.cons hab w2), ?_⟩
      intro x hx
      rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_cons,
        List.mem_cons] at hx
      rcases hx with hx | hx | hx
      · exact Finset.mem_union_left _ (hw1 x hx)
      · exact Finset.mem_union_left _ (hx ▸ ha)
      · exact Finset.mem_union_right _ (hw2 x hx)
  obtain ⟨w, hw⟩ := key
  obtain ⟨q, hq, hqW⟩ := blink.extract G S T (X1 ∪ X2) _ _ rfl
    (blink.good_of_walk G S T (X1 ∪ X2) s u hsS huT w hw)
  obtain ⟨z, hzq, hzZ⟩ := hZ q hq
  rcases Finset.mem_union.mp (hqW z hzq) with h | h
  · exact Finset.disjoint_left.mp hX1Z h hzZ
  · exact Finset.disjoint_left.mp hX2Z h hzZ

/-! ## Group 4: the two cases of Prop. 5.3 -/

namespace cases

theorem mem_head_or_tail {l : List V} {a x : V} (h : l.head? = some a) (hx : x ∈ l) :
    x = a ∨ x ∈ l.tail := by
  cases l with
  | nil => simp at hx
  | cons b t =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simpa using hx

theorem mem_last_or_dropLast {l : List V} {b x : V} (h : l.getLast? = some b) (hx : x ∈ l) :
    x = b ∨ x ∈ l.dropLast := by
  have := List.dropLast_append_getLast? b h
  rw [← this] at hx
  simp only [List.mem_append, List.mem_singleton] at hx
  tauto

def pe : List V → List (Sym2 V)
  | a :: b :: t => s(a, b) :: pe (b :: t)
  | _ => []

theorem pe_cons_cons (a b : V) (t : List V) : pe (a :: b :: t) = s(a, b) :: pe (b :: t) := rfl

theorem mem_pe {l : List V} {e : Sym2 V} :
    e ∈ pe l ↔ ∃ k u v, l[k]? = some u ∧ l[k+1]? = some v ∧ e = s(u, v) := by
  induction l with
  | nil => simp [pe]
  | cons a t ih =>
    cases t with
    | nil => simp [pe]
    | cons b t =>
      rw [pe_cons_cons, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨k, u, v, hu, hv, rfl⟩)
        · exact ⟨0, a, b, rfl, rfl, rfl⟩
        · exact ⟨k+1, u, v, by simpa using hu, by simpa using hv, rfl⟩
      · rintro ⟨k, u, v, hu, hv, rfl⟩
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, zero_add,
            List.getElem?_cons_succ] at hu hv
          subst hu; subst hv; left; rfl
        | succ k => right; exact ⟨k, u, v, by simpa using hu, by simpa using hv, rfl⟩

theorem pe_length (l : List V) : (pe l).length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t => rw [pe_cons_cons, List.length_cons, ih]; simp

theorem mem_of_mem_pe {l : List V} {e : Sym2 V} {x : V} (he : e ∈ pe l) (hx : x ∈ e) : x ∈ l := by
  obtain ⟨k, u, v, hu, hv, rfl⟩ := mem_pe.1 he
  rcases Sym2.mem_iff.1 hx with rfl | rfl
  · exact List.mem_of_getElem? hu
  · exact List.mem_of_getElem? hv

theorem pe_nodup {l : List V} (hl : l.Nodup) : (pe l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    cases t with
    | nil => exact List.nodup_nil
    | cons b t =>
      rw [pe_cons_cons, List.nodup_cons]
      refine ⟨fun h => ?_, ih hl.of_cons⟩
      exact (List.nodup_cons.1 hl).1 (mem_of_mem_pe h (Sym2.mem_mk_left a b))

theorem adj_of_mem_pe {G : SimpleGraph V} {l : List V} (hl : l.IsChain G.Adj) {x y : V}
    (h : s(x, y) ∈ pe l) : G.Adj x y := by
  induction l with
  | nil => simp [pe] at h
  | cons a t ih =>
    cases t with
    | nil => simp [pe] at h
    | cons b t =>
      rw [pe_cons_cons, List.mem_cons] at h
      rw [List.isChain_cons_cons] at hl
      rcases h with h | h
      · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hl.1
        · exact hl.1.symm
      · exact ih hl.2 h

theorem idx_inj {l : List V} (hl : l.Nodup) {i j : ℕ} {x : V} (hi : l[i]? = some x)
    (hj : l[j]? = some x) : i = j := by
  have hlt : i < l.length := (List.getElem?_eq_some_iff.1 hi).1
  exact (List.getElem?_inj hlt hl).1 (hi.trans hj.symm)

theorem nbr_idx {l : List V} (hl : l.Nodup) {k : ℕ} {x y : V} (hx : l[k]? = some x)
    (h : s(x, y) ∈ pe l) : l[k+1]? = some y ∨ ∃ m, k = m + 1 ∧ l[m]? = some y := by
  obtain ⟨j, u, v, hu, hv, he⟩ := mem_pe.1 h
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := idx_inj hl hu hx
    subst this
    exact Or.inl hv
  · have := idx_inj hl hv hx
    subst this
    exact Or.inr ⟨j, rfl, hu⟩

theorem pe_ne {l : List V} (hl : l.Nodup) {x y : V} (h : s(x, y) ∈ pe l) : x ≠ y := by
  obtain ⟨j, u, v, hu, hv, he⟩ := mem_pe.1 h
  intro hxy
  subst hxy
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := idx_inj hl hu hv; omega
  · have := idx_inj hl hu hv; omega


structure Cfg (G : SimpleGraph V) (P1 P2 : List V) {t : ℕ} (Q : Fin t → List V) : Prop where
  p1 : IsPathL G P1
  p2 : IsPathL G P2
  d12 : List.Disjoint P1 P2
  hQ : ∀ i, IsABPath G P1.toFinset P2.toFinset (Q i)
  len : ∀ i, 3 ≤ (Q i).length
  dQ : ∀ i j, i ≠ j → List.Disjoint (Q i) (Q j)

section cfg

variable {G : SimpleGraph V} {P1 P2 : List V} {t : ℕ} {Q : Fin t → List V}

theorem Cfg.nd (C : Cfg G P1 P2 Q) (i : Fin t) : (Q i).Nodup := (C.hQ i).1.2.1

theorem Cfg.hd (C : Cfg G P1 P2 Q) (i : Fin t) : ∃ a ∈ P1, (Q i).head? = some a := by
  obtain ⟨a, ha, h⟩ := (C.hQ i).2.1
  exact ⟨a, List.mem_toFinset.1 ha, h⟩

theorem Cfg.lst (C : Cfg G P1 P2 Q) (i : Fin t) : ∃ b ∈ P2, (Q i).getLast? = some b := by
  obtain ⟨b, hb, h⟩ := (C.hQ i).2.2.1
  exact ⟨b, List.mem_toFinset.1 hb, h⟩

theorem Cfg.tl (C : Cfg G P1 P2 Q) (i : Fin t) {x : V} (hx : x ∈ (Q i).tail) : x ∉ P1 :=
  fun h => (C.hQ i).2.2.2.1 x hx (List.mem_toFinset.2 h)

theorem Cfg.dl (C : Cfg G P1 P2 Q) (i : Fin t) {x : V} (hx : x ∈ (Q i).dropLast) : x ∉ P2 :=
  fun h => (C.hQ i).2.2.2.2 x hx (List.mem_toFinset.2 h)

theorem Cfg.memP1 (C : Cfg G P1 P2 Q) (i : Fin t) {x : V} (hx : x ∈ Q i) (h1 : x ∈ P1) :
    (Q i)[0]? = some x := by
  obtain ⟨a, ha, hh⟩ := C.hd i
  rcases mem_head_or_tail hh hx with rfl | h
  · rw [← List.head?_eq_getElem?]; exact hh
  · exact absurd h1 (C.tl i h)

theorem Cfg.memP2 (C : Cfg G P1 P2 Q) (i : Fin t) {x : V} (hx : x ∈ Q i) (h2 : x ∈ P2) :
    (Q i)[(Q i).length - 1]? = some x := by
  obtain ⟨b, hb, hh⟩ := C.lst i
  rcases mem_last_or_dropLast hh hx with rfl | h
  · rw [← List.getLast?_eq_getElem?]; exact hh
  · exact absurd h2 (C.dl i h)

theorem Cfg.intl (C : Cfg G P1 P2 Q) (i : Fin t) {k : ℕ} {x : V} (hk : (Q i)[k]? = some x)
    (h1 : 1 ≤ k) (h2 : k + 2 ≤ (Q i).length) : x ∉ P1 ∧ x ∉ P2 := by
  constructor
  · apply C.tl i
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact List.mem_of_getElem? (l := (Q i).tail) (i := m) (by rw [List.getElem?_tail]; exact hk)
  · apply C.dl i
    refine List.mem_of_getElem? (l := (Q i).dropLast) (i := k) ?_
    rw [List.getElem?_dropLast, if_pos (by omega)]; exact hk

theorem Cfg.idx_intl (C : Cfg G P1 P2 Q) (i : Fin t) {k : ℕ} {x : V} (hk : (Q i)[k]? = some x)
    (h1 : x ∉ P1) (h2 : x ∉ P2) : 1 ≤ k ∧ k + 2 ≤ (Q i).length := by
  have hlt : k < (Q i).length := (List.getElem?_eq_some_iff.1 hk).1
  have hx : x ∈ Q i := List.mem_of_getElem? hk
  obtain ⟨a, ha, hh⟩ := C.hd i
  obtain ⟨b, hb, hl⟩ := C.lst i
  constructor
  · by_contra h0
    have : k = 0 := by omega
    subst this
    rw [← List.head?_eq_getElem?, hh] at hk
    cases hk; exact h1 ha
  · by_contra h0
    have : k = (Q i).length - 1 := by omega
    subst this
    rw [← List.getLast?_eq_getElem?, hl] at hk
    cases hk; exact h2 hb

noncomputable def Es (P1 P2 : List V) {t : ℕ} (Q : Fin t → List V) : Finset (Sym2 V) :=
  (pe P1).toFinset ∪ (pe P2).toFinset ∪ Finset.univ.biUnion (fun i => (pe (Q i)).toFinset)

noncomputable def FF (P1 P2 : List V) {t : ℕ} (Q : Fin t → List V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (↑(Es P1 P2 Q))

theorem FF_adj {x y : V} : (FF P1 P2 Q).Adj x y ↔
    (s(x, y) ∈ pe P1 ∨ s(x, y) ∈ pe P2 ∨ ∃ i, s(x, y) ∈ pe (Q i)) ∧ x ≠ y := by
  unfold FF
  rw [SimpleGraph.fromEdgeSet_adj]
  simp only [Es, Finset.coe_union, Set.mem_union, Finset.mem_coe, List.mem_toFinset,
    Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, or_assoc]

theorem Cfg.adj_P1 (C : Cfg G P1 P2 Q) {k : ℕ} {x y : V} (hk : P1[k]? = some x)
    (h : (FF P1 P2 Q).Adj x y) :
    (P1[k+1]? = some y ∨ ∃ m, k = m + 1 ∧ P1[m]? = some y) ∨
      ∃ j, (Q j)[0]? = some x ∧ (Q j)[1]? = some y := by
  have hx : x ∈ P1 := List.mem_of_getElem? hk
  rcases (FF_adj.1 h).1 with h | h | ⟨j, h⟩
  · exact Or.inl (nbr_idx C.p1.2.1 hk h)
  · exact absurd (mem_of_mem_pe h (Sym2.mem_mk_left x y)) (fun h' => C.d12 hx h')
  · right
    have h0 := C.memP1 j (mem_of_mem_pe h (Sym2.mem_mk_left x y)) hx
    rcases nbr_idx (C.nd j) h0 h with h' | ⟨m, hm, _⟩
    · exact ⟨j, h0, h'⟩
    · omega

theorem Cfg.adj_P2 (C : Cfg G P1 P2 Q) {k : ℕ} {x y : V} (hk : P2[k]? = some x)
    (h : (FF P1 P2 Q).Adj x y) :
    (P2[k+1]? = some y ∨ ∃ m, k = m + 1 ∧ P2[m]? = some y) ∨
      ∃ j m, (Q j)[m+1]? = some x ∧ m + 2 = (Q j).length ∧ (Q j)[m]? = some y := by
  have hx : x ∈ P2 := List.mem_of_getElem? hk
  rcases (FF_adj.1 h).1 with h | h | ⟨j, h⟩
  · exact absurd (mem_of_mem_pe h (Sym2.mem_mk_left x y)) (fun h' => C.d12 h' hx)
  · exact Or.inl (nbr_idx C.p2.2.1 hk h)
  · right
    have h0 := C.memP2 j (mem_of_mem_pe h (Sym2.mem_mk_left x y)) hx
    have hlen := C.len j
    rcases nbr_idx (C.nd j) h0 h with h' | ⟨m, hm, h'⟩
    · have : (Q j).length - 1 + 1 = (Q j).length := by omega
      rw [this] at h'
      simp at h'
    · refine ⟨j, m, ?_, by omega, h'⟩
      rw [← hm]; exact h0

theorem Cfg.adj_int (C : Cfg G P1 P2 Q) {i : Fin t} {k : ℕ} {x y : V} (hk : (Q i)[k]? = some x)
    (h1 : x ∉ P1) (h2 : x ∉ P2) (h : (FF P1 P2 Q).Adj x y) :
    (Q i)[k+1]? = some y ∨ ∃ m, k = m + 1 ∧ (Q i)[m]? = some y := by
  have hx : x ∈ Q i := List.mem_of_getElem? hk
  rcases (FF_adj.1 h).1 with h | h | ⟨j, h⟩
  · exact absurd (mem_of_mem_pe h (Sym2.mem_mk_left x y)) h1
  · exact absurd (mem_of_mem_pe h (Sym2.mem_mk_left x y)) h2
  · have hj : j = i := by
      by_contra hne
      exact C.dQ j i hne (mem_of_mem_pe h (Sym2.mem_mk_left x y)) hx
    subst hj
    exact nbr_idx (C.nd j) hk h


theorem Cfg.le (C : Cfg G P1 P2 Q) : FF P1 P2 Q ≤ G := by
  intro x y h
  rcases (FF_adj.1 h).1 with h | h | ⟨j, h⟩
  · exact adj_of_mem_pe C.p1.2.2 h
  · exact adj_of_mem_pe C.p2.2.2 h
  · exact adj_of_mem_pe (C.hQ j).1.2.2 h

theorem ncard_le_three {F : SimpleGraph V} {v y1 y2 y3 : V}
    (h : ∀ y, F.Adj v y → y = y1 ∨ y = y2 ∨ y = y3) : (F.neighborSet v).ncard ≤ 3 := by
  calc (F.neighborSet v).ncard ≤ (({y1, y2, y3} : Finset V) : Set V).ncard :=
        Set.ncard_le_ncard (fun y hy => by simpa using h y hy) (Finset.finite_toSet _)
    _ = ({y1, y2, y3} : Finset V).card := Set.ncard_coe_finset _
    _ ≤ 3 := Finset.card_le_three

theorem Cfg.subcubic (C : Cfg G P1 P2 Q) : Subcubic (FF P1 P2 Q) := by
  intro v
  by_cases h1 : v ∈ P1
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 h1
    by_cases hj : ∃ j, (Q j)[0]? = some v
    · obtain ⟨j0, hj0⟩ := hj
      apply ncard_le_three (y1 := (P1[k+1]?).getD v) (y2 := (P1[k-1]?).getD v)
        (y3 := ((Q j0)[1]?).getD v)
      intro y hy
      rcases C.adj_P1 hk hy with (h | ⟨m, rfl, h⟩) | ⟨j, h0, h⟩
      · left; simp [h]
      · right; left; simp [h]
      · right; right
        have : j = j0 := by
          by_contra hne
          exact C.dQ j j0 hne (List.mem_of_getElem? h0) (List.mem_of_getElem? hj0)
        subst this; simp [h]
    · apply ncard_le_three (y1 := (P1[k+1]?).getD v) (y2 := (P1[k-1]?).getD v) (y3 := v)
      intro y hy
      rcases C.adj_P1 hk hy with (h | ⟨m, rfl, h⟩) | ⟨j, h0, h⟩
      · left; simp [h]
      · right; left; simp [h]
      · exact absurd ⟨j, h0⟩ hj
  by_cases h2 : v ∈ P2
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 h2
    by_cases hj : ∃ j m, (Q j)[m+1]? = some v ∧ m + 2 = (Q j).length
    · obtain ⟨j0, m0, hj0, hm0⟩ := hj
      apply ncard_le_three (y1 := (P2[k+1]?).getD v) (y2 := (P2[k-1]?).getD v)
        (y3 := ((Q j0)[m0]?).getD v)
      intro y hy
      rcases C.adj_P2 hk hy with (h | ⟨m, rfl, h⟩) | ⟨j, m, h0, hm, h⟩
      · left; simp [h]
      · right; left; simp [h]
      · right; right
        have : j = j0 := by
          by_contra hne
          exact C.dQ j j0 hne (List.mem_of_getElem? h0) (List.mem_of_getElem? hj0)
        subst this
        have : m = m0 := by omega
        subst this; simp [h]
    · apply ncard_le_three (y1 := (P2[k+1]?).getD v) (y2 := (P2[k-1]?).getD v) (y3 := v)
      intro y hy
      rcases C.adj_P2 hk hy with (h | ⟨m, rfl, h⟩) | ⟨j, m, h0, hm, h⟩
      · left; simp [h]
      · right; left; simp [h]
      · exact absurd ⟨j, m, h0, hm⟩ hj
  by_cases hq : ∃ i, v ∈ Q i
  · obtain ⟨i, hi⟩ := hq
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hi
    apply ncard_le_three (y1 := ((Q i)[k+1]?).getD v) (y2 := ((Q i)[k-1]?).getD v) (y3 := v)
    intro y hy
    rcases C.adj_int hk h1 h2 hy with h | ⟨m, rfl, h⟩
    · left; simp [h]
    · right; left; simp [h]
  · apply ncard_le_three (y1 := v) (y2 := v) (y3 := v)
    intro y hy
    exfalso
    rcases (FF_adj.1 hy).1 with h | h | ⟨j, h⟩
    · exact h1 (mem_of_mem_pe h (Sym2.mem_mk_left v y))
    · exact h2 (mem_of_mem_pe h (Sym2.mem_mk_left v y))
    · exact hq ⟨j, mem_of_mem_pe h (Sym2.mem_mk_left v y)⟩


theorem Es_mem {e : Sym2 V} : e ∈ Es P1 P2 Q ↔ e ∈ pe P1 ∨ e ∈ pe P2 ∨ ∃ i, e ∈ pe (Q i) := by
  simp [Es, or_assoc]

theorem Cfg.exc (C : Cfg G P1 P2 Q) : (t : ℤ) - 2 ≤ excess (FF P1 P2 Q) := by
  have hE : (FF P1 P2 Q).edgeSet = ↑(Es P1 P2 Q) := by
    unfold FF
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    refine ⟨fun h => h.1, fun he => ⟨he, ?_⟩⟩
    intro hd
    have hd' : e.IsDiag := hd
    revert he hd'
    refine Sym2.inductionOn e (fun x y => ?_)
    intro he hd
    rw [Sym2.mk_isDiag_iff] at hd
    rw [Finset.mem_coe, Es_mem] at he
    rcases he with h | h | ⟨j, h⟩
    · exact pe_ne C.p1.2.1 h hd
    · exact pe_ne C.p2.2.1 h hd
    · exact pe_ne (C.nd j) h hd
  -- edge count
  have hd1 : Disjoint (pe P1).toFinset (pe P2).toFinset := by
    rw [Finset.disjoint_left]
    refine Sym2.ind (fun x y => ?_)
    intro h1 h2
    rw [List.mem_toFinset] at h1 h2
    exact C.d12 (mem_of_mem_pe h1 (Sym2.mem_mk_left x y)) (mem_of_mem_pe h2 (Sym2.mem_mk_left x y))
  have hd2 : Disjoint ((pe P1).toFinset ∪ (pe P2).toFinset)
      (Finset.univ.biUnion (fun i => (pe (Q i)).toFinset)) := by
    rw [Finset.disjoint_left]
    refine Sym2.ind (fun x y => ?_)
    intro h1 h2
    simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at h1 h2
    obtain ⟨j, hj⟩ := h2
    have hxj := mem_of_mem_pe hj (Sym2.mem_mk_left x y)
    have hyj := mem_of_mem_pe hj (Sym2.mem_mk_right x y)
    have hne := pe_ne (C.nd j) hj
    rcases h1 with h1 | h1
    · have hx := C.memP1 j hxj (mem_of_mem_pe h1 (Sym2.mem_mk_left x y))
      have hy := C.memP1 j hyj (mem_of_mem_pe h1 (Sym2.mem_mk_right x y))
      rw [hx] at hy; exact hne (Option.some.inj hy)
    · have hx := C.memP2 j hxj (mem_of_mem_pe h1 (Sym2.mem_mk_left x y))
      have hy := C.memP2 j hyj (mem_of_mem_pe h1 (Sym2.mem_mk_right x y))
      rw [hx] at hy; exact hne (Option.some.inj hy)
  have hd3 : ((Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint
      (fun i => (pe (Q i)).toFinset) := by
    intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    refine Sym2.ind (fun x y => ?_)
    intro h1 h2
    rw [List.mem_toFinset] at h1 h2
    exact C.dQ i j hij (mem_of_mem_pe h1 (Sym2.mem_mk_left x y))
      (mem_of_mem_pe h2 (Sym2.mem_mk_left x y))
  have hcard : (Es P1 P2 Q).card =
      (P1.length - 1) + (P2.length - 1) + ∑ i, ((Q i).length - 1) := by
    unfold Es
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_biUnion hd3, List.toFinset_card_of_nodup (pe_nodup C.p1.2.1),
      List.toFinset_card_of_nodup (pe_nodup C.p2.2.1), pe_length, pe_length]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [List.toFinset_card_of_nodup (pe_nodup (C.nd i)), pe_length]
  -- vertex count
  let W : Fin t → Finset V := fun i => (Q i).toFinset.filter (fun x => x ∉ P1 ∧ x ∉ P2)
  have hW : ∀ i, (W i).card ≤ (Q i).length - 2 := by
    intro i
    obtain ⟨a, ha, hh⟩ := C.hd i
    obtain ⟨b, hb, hl⟩ := C.lst i
    have haQ : a ∈ (Q i).toFinset := List.mem_toFinset.2 (List.mem_of_mem_head? hh)
    have hbQ : b ∈ (Q i).toFinset.erase a := by
      refine Finset.mem_erase.2 ⟨fun hba => C.d12 ha (hba ▸ hb), ?_⟩
      exact List.mem_toFinset.2 (List.mem_of_mem_getLast? hl)
    have hsub : W i ⊆ ((Q i).toFinset.erase a).erase b := by
      intro x hx
      simp only [W, Finset.mem_filter] at hx
      refine Finset.mem_erase.2 ⟨fun h => hx.2.2 (h ▸ hb), Finset.mem_erase.2
        ⟨fun h => hx.2.1 (h ▸ ha), hx.1⟩⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hbQ, Finset.card_erase_of_mem haQ] at this
    have := List.toFinset_card_le (Q i)
    omega
  let VF : Finset V := P1.toFinset ∪ P2.toFinset ∪ Finset.univ.biUnion W
  have hVsub : ({v | ∃ w, (FF P1 P2 Q).Adj v w} : Set V) ⊆ ↑VF := by
    rintro v ⟨w, hw⟩
    simp only [VF, W, Finset.coe_union, Set.mem_union, Finset.mem_coe, List.mem_toFinset,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    rcases (FF_adj.1 hw).1 with h | h | ⟨j, h⟩
    · exact Or.inl (Or.inl (mem_of_mem_pe h (Sym2.mem_mk_left v w)))
    · exact Or.inl (Or.inr (mem_of_mem_pe h (Sym2.mem_mk_left v w)))
    · by_cases h1 : v ∈ P1
      · exact Or.inl (Or.inl h1)
      by_cases h2 : v ∈ P2
      · exact Or.inl (Or.inr h2)
      exact Or.inr ⟨j, mem_of_mem_pe h (Sym2.mem_mk_left v w), h1, h2⟩
  have hVcard : VF.card ≤ P1.length + P2.length + ∑ i, ((Q i).length - 2) := by
    calc VF.card ≤ (P1.toFinset ∪ P2.toFinset).card + (Finset.univ.biUnion W).card :=
          Finset.card_union_le _ _
      _ ≤ P1.toFinset.card + P2.toFinset.card + ∑ i, (W i).card := by
          gcongr
          · exact Finset.card_union_le _ _
          · exact Finset.card_biUnion_le
      _ ≤ P1.length + P2.length + ∑ i, ((Q i).length - 2) := by
          gcongr with i
          · exact List.toFinset_card_le _
          · exact List.toFinset_card_le _
          · exact hW i
  have hVn : ({v | ∃ w, (FF P1 P2 Q).Adj v w} : Set V).ncard ≤ VF.card := by
    rw [← Set.ncard_coe_finset VF]
    exact Set.ncard_le_ncard hVsub (Finset.finite_toSet _)
  have hsum : ∑ i, ((Q i).length - 1) = ∑ i, ((Q i).length - 2) + t := by
    have : ∑ i : Fin t, ((Q i).length - 1) = ∑ i : Fin t, (((Q i).length - 2) + 1) :=
      Finset.sum_congr rfl (fun i _ => by have := C.len i; omega)
    rw [this, Finset.sum_add_distrib]
    simp
  have hp1 : 1 ≤ P1.length := List.length_pos_iff.2 C.p1.1
  have hp2 : 1 ≤ P2.length := List.length_pos_iff.2 C.p2.1
  unfold excess
  rw [hE, Set.ncard_coe_finset, hcard]
  omega


end cfg

theorem cyc_nbrs {F : SimpleGraph V} {c : List V} (hc : IsCycL F c) {x : V} (hx : x ∈ c) :
    ∃ y z, y ∈ c ∧ z ∈ c ∧ y ≠ z ∧ F.Adj x y ∧ F.Adj x z := by
  obtain ⟨h3, hnd, hch, a, b, ha, hb, hba⟩ := hc
  have hbc : b ∈ c := List.mem_of_mem_getLast? hb
  have hac : a ∈ c := List.mem_of_mem_head? ha
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
  rcases List.eq_nil_or_concat s with rfl | ⟨s', w, rfl⟩
  · simp only [List.nil_append, List.head?_cons, Option.some.injEq] at ha hb hch hnd h3 hbc hac
    subst ha
    cases t with
    | nil => simp at h3
    | cons u t' =>
      cases t' with
      | nil => simp at h3
      | cons v t'' =>
        refine ⟨b, u, hbc, by simp, ?_, hba.symm, (List.isChain_cons_cons.1 hch).1⟩
        rintro rfl
        rw [List.getLast?_cons_cons, List.getLast?_cons_cons] at hb
        have := List.mem_of_mem_getLast? hb
        simp only [List.nodup_cons, List.mem_cons, not_or] at hnd this
        rcases this with h | h
        · exact hnd.2.1.1 h
        · exact hnd.2.1.2 h
  · simp only [List.concat_eq_append, List.append_assoc, List.singleton_append] at hnd hch hb ha hbc hac h3 ⊢
    cases t with
    | nil =>
      have hbx : b = x := (by simpa using hb : x = b).symm
      subst hbx
      have hwx : F.Adj w b := by
        have := hch
        rw [List.isChain_append_cons_cons] at this
        exact this.2.1
      refine ⟨w, a, by simp, hac, ?_, hwx.symm, hba⟩
      cases s' with
      | nil => simp at h3
      | cons v s'' =>
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at ha
        subst ha
        intro hwa
        subst hwa
        simp at hnd
    | cons u t' =>
      rw [List.isChain_append_cons_cons, List.isChain_cons_cons] at hch
      refine ⟨w, u, by simp, by simp, ?_, hch.2.1.symm, hch.2.2.1⟩
      rintro rfl
      rw [List.nodup_append] at hnd
      have := hnd.2.1
      simp at this

section cfg2

variable {G : SimpleGraph V} {P1 P2 : List V} {t : ℕ} {Q : Fin t → List V}

theorem Cfg.fill (C : Cfg G P1 P2 Q) {c : List V} (hc : IsCycL (FF P1 P2 Q) c) (i : Fin t)
    {k : ℕ} {x : V} (hk : (Q i)[k]? = some x) (h1 : x ∉ P1) (h2 : x ∉ P2) (hxc : x ∈ c) :
    ∀ y ∈ Q i, y ∈ c := by
  have hb := C.idx_intl i hk h1 h2
  have step : ∀ m, 1 ≤ m → m + 2 ≤ (Q i).length → (∀ y, (Q i)[m]? = some y → y ∈ c) →
      (∀ y, (Q i)[m-1]? = some y → y ∈ c) ∧ (∀ y, (Q i)[m+1]? = some y → y ∈ c) := by
    intro m hm1 hm2 hpm
    obtain ⟨z, hz⟩ : ∃ z, (Q i)[m]? = some z := ⟨(Q i)[m], List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨u, hu⟩ : ∃ u, (Q i)[m-1]? = some u :=
      ⟨(Q i)[m-1], List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨w, hw⟩ : ∃ w, (Q i)[m+1]? = some w :=
      ⟨(Q i)[m+1], List.getElem?_eq_getElem (by omega)⟩
    have hzc := hpm z hz
    obtain ⟨hz1, hz2⟩ := C.intl i hz hm1 hm2
    obtain ⟨y1, y2, hy1, hy2, hne, ha1, ha2⟩ := cyc_nbrs hc hzc
    have key : ∀ y, (FF P1 P2 Q).Adj z y → y = u ∨ y = w := by
      intro y hy
      rcases C.adj_int hz hz1 hz2 hy with h | ⟨m', hm', h⟩
      · right; rw [hw] at h; exact (Option.some.inj h).symm
      · left
        rw [show m - 1 = m' by omega, h] at hu
        exact Option.some.inj hu
    have huw : u ∈ c ∧ w ∈ c := by
      rcases key y1 ha1 with rfl | rfl <;> rcases key y2 ha2 with rfl | rfl
      · exact absurd rfl hne
      · exact ⟨hy1, hy2⟩
      · exact ⟨hy2, hy1⟩
      · exact absurd rfl hne
    constructor
    · intro y hy; rw [hu] at hy; cases hy; exact huw.1
    · intro y hy; rw [hw] at hy; cases hy; exact huw.2
  have base : ∀ y, (Q i)[k]? = some y → y ∈ c := by
    intro y hy; rw [hk] at hy; cases hy; exact hxc
  have up : ∀ d, k + d < (Q i).length → ∀ y, (Q i)[k + d]? = some y → y ∈ c := by
    intro d
    induction d with
    | zero => intro _; exact base
    | succ d ih =>
      intro hd
      exact (step (k + d) (by omega) (by omega) (ih (by omega))).2
  have down : ∀ d, d ≤ k → ∀ y, (Q i)[k - d]? = some y → y ∈ c := by
    intro d
    induction d with
    | zero => intro _; exact base
    | succ d ih =>
      intro hd
      have := (step (k - d) (by omega) (by omega) (ih (by omega))).1
      rwa [show k - d - 1 = k - (d + 1) by omega] at this
  intro y hy
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hy
  have hmn : m < (Q i).length := (List.getElem?_eq_some_iff.1 hm).1
  by_cases hmk : k ≤ m
  · have := up (m - k) (by omega)
    rw [show k + (m - k) = m by omega] at this
    exact this y hm
  · have := down (k - m) (by omega)
    rw [show k - (k - m) = m by omega] at this
    exact this y hm


end cfg2

theorem idxOf_eq {l : List V} (hl : l.Nodup) {k : ℕ} {y : V} (h : l[k]? = some y) :
    l.idxOf y = k :=
  idx_inj hl (List.getElem?_idxOf (List.mem_of_getElem? h)) h

theorem cyc_max {F : SimpleGraph V} {c : List V} (hc : IsCycL F c) (h : V → ℕ) :
    ∃ x ∈ c, ∃ y z, y ∈ c ∧ z ∈ c ∧ y ≠ z ∧ F.Adj x y ∧ F.Adj x z ∧ h y ≤ h x ∧ h z ≤ h x := by
  have hne : c.toFinset.Nonempty := by
    obtain ⟨a, b, ha, -⟩ := hc.2.2.2
    exact ⟨a, List.mem_toFinset.2 (List.mem_of_mem_head? ha)⟩
  obtain ⟨x, hxc, hmax⟩ := Finset.exists_max_image c.toFinset h hne
  rw [List.mem_toFinset] at hxc
  obtain ⟨y, z, hy, hz, hyz, hxy, hxz⟩ := cyc_nbrs hc hxc
  exact ⟨x, hxc, y, z, hy, hz, hyz, hxy, hxz, hmax y (List.mem_toFinset.2 hy),
    hmax z (List.mem_toFinset.2 hz)⟩

theorem some_fun {l : List V} {m : ℕ} : ∀ u v, l[m]? = some u → l[m]? = some v → u = v := by
  intro u v hu hv; rw [hu] at hv; exact Option.some.inj hv

section cfg3

variable {G : SimpleGraph V} {P1 P2 : List V} {t : ℕ} {Q : Fin t → List V}

theorem Cfg.noCyc0 (C : Cfg G P1 P2 Q) {c : List V} (hc : IsCycL (FF P1 P2 Q) c)
    (hW : ∀ x ∈ c, x ∈ P1 ∨ x ∈ P2) : False := by
  obtain ⟨x, hxc, y, z, hy, hz, hyz, hxy, hxz, hy', hz'⟩ :=
    cyc_max hc (fun x => if x ∈ P1 then P1.idxOf x else P2.idxOf x)
  by_cases hx1 : x ∈ P1
  · have hk : P1[P1.idxOf x]? = some x := List.getElem?_idxOf hx1
    have key : ∀ y ∈ c, (FF P1 P2 Q).Adj x y →
        (if y ∈ P1 then P1.idxOf y else P2.idxOf y) ≤
          (if x ∈ P1 then P1.idxOf x else P2.idxOf x) →
        P1[P1.idxOf x - 1]? = some y := by
      intro y hyc hxy hle
      rw [if_pos hx1] at hle
      rcases C.adj_P1 hk hxy with (h | ⟨m, hm, h⟩) | ⟨j, h0, h⟩
      · have hy1 : y ∈ P1 := List.mem_of_getElem? h
        rw [if_pos hy1, idxOf_eq C.p1.2.1 h] at hle
        omega
      · rw [hm, Nat.add_sub_cancel]; exact h
      · have := C.intl j h le_rfl (C.len j)
        rcases hW y hyc with h' | h'
        · exact absurd h' this.1
        · exact absurd h' this.2
    exact hyz (some_fun y z (key y hy hxy hy') (key z hz hxz hz'))
  · have hx2 : x ∈ P2 := (hW x hxc).resolve_left hx1
    have hk : P2[P2.idxOf x]? = some x := List.getElem?_idxOf hx2
    have key : ∀ y ∈ c, (FF P1 P2 Q).Adj x y →
        (if y ∈ P1 then P1.idxOf y else P2.idxOf y) ≤
          (if x ∈ P1 then P1.idxOf x else P2.idxOf x) →
        P2[P2.idxOf x - 1]? = some y := by
      intro y hyc hxy hle
      rw [if_neg hx1] at hle
      rcases C.adj_P2 hk hxy with (h | ⟨m, hm, h⟩) | ⟨j, m, h0, hm, h⟩
      · have hy2 : y ∈ P2 := List.mem_of_getElem? h
        have hy1 : y ∉ P1 := fun h' => C.d12 h' hy2
        rw [if_neg hy1, idxOf_eq C.p2.2.1 h] at hle
        omega
      · rw [hm, Nat.add_sub_cancel]; exact h
      · have := C.intl j h (by have := C.len j; omega) (by omega)
        rcases hW y hyc with h' | h'
        · exact absurd h' this.1
        · exact absurd h' this.2
    exact hyz (some_fun y z (key y hy hxy hy') (key z hz hxz hz'))


end cfg3

noncomputable def hfun (P1 P2 R : List V) (α β : ℕ) (x : V) : ℕ :=
  if x ∈ P1 then (P1.idxOf x - α) + (α - P1.idxOf x)
  else if x ∈ P2 then (R.length - 1) + ((P2.idxOf x - β) + (β - P2.idxOf x)) else R.idxOf x

section cfg4

variable {G : SimpleGraph V} {P1 P2 : List V} {t : ℕ} {Q : Fin t → List V}

theorem Cfg.noCyc1 (C : Cfg G P1 P2 Q) {c : List V} (hc : IsCycL (FF P1 P2 Q) c) (i0 : Fin t)
    (hW : ∀ x ∈ c, x ∈ P1 ∨ x ∈ P2 ∨ x ∈ Q i0) : False := by
  obtain ⟨a, ha, hah⟩ := C.hd i0
  obtain ⟨b, hb, hbl⟩ := C.lst i0
  have hlen := C.len i0
  have hb1 : b ∉ P1 := fun h => C.d12 h hb
  have hQh : ∀ m y, (Q i0)[m]? = some y →
      hfun P1 P2 (Q i0) (P1.idxOf a) (P2.idxOf b) y = m := by
    intro m y hm
    have hmn : m < (Q i0).length := (List.getElem?_eq_some_iff.1 hm).1
    by_cases h0 : m = 0
    · subst h0
      rw [← List.head?_eq_getElem?, hah] at hm
      cases hm
      simp [hfun, ha]
    by_cases hl : m = (Q i0).length - 1
    · rw [hl, ← List.getLast?_eq_getElem?, hbl] at hm
      cases hm
      simp [hfun, hb1, hb]
      omega
    obtain ⟨h1, h2⟩ := C.intl i0 hm (by omega) (by omega)
    simp only [hfun, if_neg h1, if_neg h2]
    exact idxOf_eq (C.nd i0) hm
  have hint : ∀ y ∈ c, ∀ j, y ∈ Q j → y ∉ P1 → y ∉ P2 → j = i0 := by
    intro y hyc j hyj h1 h2
    by_contra hne
    rcases hW y hyc with h | h | h
    · exact h1 h
    · exact h2 h
    · exact C.dQ j i0 hne hyj h
  obtain ⟨x, hxc, y, z, hy, hz, hyz, hxy, hxz, hy', hz'⟩ :=
    cyc_max hc (hfun P1 P2 (Q i0) (P1.idxOf a) (P2.idxOf b))
  by_cases hx1 : x ∈ P1
  · have hk : P1[P1.idxOf x]? = some x := List.getElem?_idxOf hx1
    have key : ∀ y ∈ c, (FF P1 P2 Q).Adj x y →
        hfun P1 P2 (Q i0) (P1.idxOf a) (P2.idxOf b) y ≤
          hfun P1 P2 (Q i0) (P1.idxOf a) (P2.idxOf b) x →
        (if P1.idxOf x < P1.idxOf a then P1[P1.idxOf x + 1]? = some y
          else P1[P1.idxOf x - 1]? = some y) := by
      intro y hyc hxy hle
      have hfx : hfun P1 P2 (Q i0) (P1.idxOf a) (P2.idxOf b) x =
          (P1.idxOf x - P1.idxOf a) + (P1.idxOf a - P1.idxOf x) := if_pos hx1
      rw [hfx] at hle
      rcases C.adj_P1 hk hxy with (h | ⟨m, hm, h⟩) | ⟨j, h0, h⟩
      · have hy1 : y ∈ P1 := List.mem_of_getElem? h
        have hfy : hfun P1 P2 (Q i0) (P1.idxOf a) (P2.idxOf b) y =
            (P1.idxOf y - P1.idxOf a) + (P1.idxOf a - P1.idxOf y) := if_pos hy1
        rw [hfy, idxOf_eq C.p1.2.1 h] at hle
        split_ifs with hlt
        · exact h
        · omega
      · have hy1 : y ∈ P1 := List.mem_of_getElem? h
        have hfy : hfun P1 P2 (Q i0) (P1.idxOf a) (P2.idxOf b) y =
            (P1.idxOf y - P1.idxOf a) + (P1.idxOf a - P1.idxOf y) := if_pos hy1
        rw [hfy, idxOf_eq C.p1.2.1 h] at hle
        split_ifs with hlt
        · omega
        · rw [hm, Nat.add_sub_cancel]; exact h
      · obtain ⟨h1, h2⟩ := C.intl j h le_rfl (C.len j)
        have hj := hint y hyc j (List.mem_of_getElem? h) h1 h2
        subst hj
        rw [← List.head?_eq_getElem?, hah] at h0
        cases h0
        rw [hQh 1 y h] at hle
        omega
    have ky := key y hy hxy hy'
    have kz := key z hz hxz hz'
    split_ifs at ky kz
    · exact hyz (some_fun y z ky kz)
    · exact hyz (some_fun y z ky kz)
  by_cases hx2 : x ∈ P2
  · have hk : P2[P2.idxOf x]? = some x := List.getElem?_idxOf hx2
    have hfx : hfun P1 P2 (Q i0) (P1.idxOf a) (P2.idxOf b) x =
        ((Q i0).length - 1) + ((P2.idxOf x - P2.idxOf b) + (P2.idxOf b - P2.idxOf x)) := by
      simp only [hfun, if_neg hx1, if_pos hx2]
    have key : ∀ y ∈ c, (FF P1 P2 Q).Adj x y →
        hfun P1 P2 (Q i0) (P1.idxOf a) (P2.idxOf b) y ≤
          hfun P1 P2 (Q i0) (P1.idxOf a) (P2.idxOf b) x →
        (if P2.idxOf x = P2.idxOf b then (Q i0)[(Q i0).length - 2]? = some y
          else if P2.idxOf x < P2.idxOf b then P2[P2.idxOf x + 1]? = some y
          else P2[P2.idxOf x - 1]? = some y) := by
      intro y hyc hxy hle
      rw [hfx] at hle
      rcases C.adj_P2 hk hxy with (h | ⟨m, hm, h⟩) | ⟨j, m, h0, hm, h⟩
      · have hy2 : y ∈ P2 := List.mem_of_getElem? h
        have hy1 : y ∉ P1 := fun h' => C.d12 h' hy2
        have hfy : hfun P1 P2 (Q i0) (P1.idxOf a) (P2.idxOf b) y =
            ((Q i0).length - 1) + ((P2.idxOf y - P2.idxOf b) + (P2.idxOf b - P2.idxOf y)) := by
          simp only [hfun, if_neg hy1, if_pos hy2]
        rw [hfy, idxOf_eq C.p2.2.1 h] at hle
        split_ifs with h1 h2
        · omega
        · exact h
        · omega
      · have hy2 : y ∈ P2 := List.mem_of_getElem? h
        have hy1 : y ∉ P1 := fun h' => C.d12 h' hy2
        have hfy : hfun P1 P2 (Q i0) (P1.idxOf a) (P2.idxOf b) y =
            ((Q i0).length - 1) + ((P2.idxOf y - P2.idxOf b) + (P2.idxOf b - P2.idxOf y)) := by
          simp only [hfun, if_neg hy1, if_pos hy2]
        rw [hfy, idxOf_eq C.p2.2.1 h] at hle
        split_ifs with h1 h2
        · omega
        · omega
        · rw [hm, Nat.add_sub_cancel]; exact h
      · have hlj := C.len j
        obtain ⟨h1, h2⟩ := C.intl j h (by omega) (by omega)
        have hj := hint y hyc j (List.mem_of_getElem? h) h1 h2
        subst hj
        have hxb : x = b := by
          rw [List.getLast?_eq_getElem?, show (Q j).length - 1 = m + 1 by omega, h0] at hbl
          exact Option.some.inj hbl
        subst hxb
        rw [if_pos rfl, show (Q j).length - 2 = m by omega]
        exact h
    have ky := key y hy hxy hy'
    have kz := key z hz hxz hz'
    split_ifs at ky kz
    · exact hyz (some_fun y z ky kz)
    · exact hyz (some_fun y z ky kz)
    · exact hyz (some_fun y z ky kz)
  · have hxQ : x ∈ Q i0 := by
      rcases hW x hxc with h | h | h
      · exact absurd h hx1
      · exact absurd h hx2
      · exact h
    have hk : (Q i0)[(Q i0).idxOf x]? = some x := List.getElem?_idxOf hxQ
    have hfx := hQh _ x hk
    have key : ∀ y ∈ c, (FF P1 P2 Q).Adj x y →
        hfun P1 P2 (Q i0) (P1.idxOf a) (P2.idxOf b) y ≤
          hfun P1 P2 (Q i0) (P1.idxOf a) (P2.idxOf b) x →
        (Q i0)[(Q i0).idxOf x - 1]? = some y := by
      intro y hyc hxy hle
      rw [hfx] at hle
      rcases C.adj_int hk hx1 hx2 hxy with h | ⟨m, hm, h⟩
      · rw [hQh _ y h] at hle; omega
      · rw [hm, Nat.add_sub_cancel]; exact h
    exact hyz (some_fun y z (key y hy hxy hy') (key z hz hxz hz'))


theorem Cfg.cyc (C : Cfg G P1 P2 Q) (q : ℕ) (hq : ∀ i, q + 3 ≤ (Q i).length) {c : List V}
    (hc : IsCycL (FF P1 P2 Q) c) : 2 * q + 6 ≤ c.length := by
  have hmemQ : ∀ x ∈ c, x ∈ P1 ∨ x ∈ P2 ∨ ∃ i, x ∈ Q i := by
    intro x hx
    obtain ⟨y, -, -, -, -, hxy, -⟩ := cyc_nbrs hc hx
    rcases (FF_adj.1 hxy).1 with h | h | ⟨j, h⟩
    · exact Or.inl (mem_of_mem_pe h (Sym2.mem_mk_left x y))
    · exact Or.inr (Or.inl (mem_of_mem_pe h (Sym2.mem_mk_left x y)))
    · exact Or.inr (Or.inr ⟨j, mem_of_mem_pe h (Sym2.mem_mk_left x y)⟩)
  have hfull : ∀ i, (∃ x ∈ c, x ∈ Q i ∧ x ∉ P1 ∧ x ∉ P2) → ∀ y ∈ Q i, y ∈ c := by
    rintro i ⟨x, hxc, hxQ, h1, h2⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hxQ
    exact C.fill hc i hk h1 h2 hxc
  by_cases hij : ∃ i j, i ≠ j ∧ (∃ x ∈ c, x ∈ Q i ∧ x ∉ P1 ∧ x ∉ P2) ∧
      (∃ x ∈ c, x ∈ Q j ∧ x ∉ P1 ∧ x ∉ P2)
  · obtain ⟨i, j, hne, hi, hj⟩ := hij
    have hsub : (Q i).toFinset ∪ (Q j).toFinset ⊆ c.toFinset := by
      intro y hy
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hy
      rw [List.mem_toFinset]
      rcases hy with hy | hy
      · exact hfull i hi y hy
      · exact hfull j hj y hy
    have hdisj : Disjoint (Q i).toFinset (Q j).toFinset := by
      rw [Finset.disjoint_left]
      intro y h1 h2
      rw [List.mem_toFinset] at h1 h2
      exact C.dQ i j hne h1 h2
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup (C.nd i),
      List.toFinset_card_of_nodup (C.nd j), List.toFinset_card_of_nodup hc.2.1] at this
    have := hq i
    have := hq j
    omega
  · exfalso
    by_cases hex : ∃ i, ∃ x ∈ c, x ∈ Q i ∧ x ∉ P1 ∧ x ∉ P2
    · obtain ⟨i0, hi0⟩ := hex
      apply C.noCyc1 hc i0
      intro x hx
      by_cases h1 : x ∈ P1
      · exact Or.inl h1
      by_cases h2 : x ∈ P2
      · exact Or.inr (Or.inl h2)
      right; right
      rcases hmemQ x hx with h | h | ⟨j, hj⟩
      · exact absurd h h1
      · exact absurd h h2
      · by_cases hji : j = i0
        · subst hji; exact hj
        · exact absurd ⟨j, i0, hji, ⟨x, hx, hj, h1, h2⟩, hi0⟩ hij
    · apply C.noCyc0 hc
      intro x hx
      by_cases h1 : x ∈ P1
      · exact Or.inl h1
      by_cases h2 : x ∈ P2
      · exact Or.inr h2
      rcases hmemQ x hx with h | h | ⟨j, hj⟩
      · exact absurd h h1
      · exact absurd h h2
      · exact absurd ⟨j, x, hx, hj, h1, h2⟩ hex

end cfg4

end cases


/-- Case 1: a short `P1`–`P2` path closes a cycle through `P` of length `≥ |P| + 2`. -/
theorem case1_cycle (G : SimpleGraph V) (P P1 P2 Q : List V) (hP : IsPathL G P)
    (hP1 : IsPathL G P1) (hP2 : IsPathL G P2)
    (hd01 : List.Disjoint P P1) (hd02 : List.Disjoint P P2) (hd12 : List.Disjoint P1 P2)
    (hadj1 : ∃ x y, P.getLast? = some x ∧ P1.head? = some y ∧ G.Adj x y)
    (hadj2 : ∃ x y, P2.head? = some x ∧ P.head? = some y ∧ G.Adj x y)
    (hQ : IsABPath G P1.toFinset P2.toFinset Q) (hQP : List.Disjoint Q P) :
    ∃ O : List V, IsCycL G O ∧ P.length + 2 ≤ O.length ∧
      ∀ v ∈ O, v ∈ P ∨ v ∈ P1 ∨ v ∈ P2 ∨ v ∈ Q := by
  obtain ⟨hPne, hPnd, hPch⟩ := hP
  obtain ⟨hP1ne, hP1nd, hP1ch⟩ := hP1
  obtain ⟨hP2ne, hP2nd, hP2ch⟩ := hP2
  obtain ⟨⟨hQne, hQnd, hQch⟩, ⟨a, haP1, hQa⟩, ⟨b, hbP2, hQb⟩, hQt, hQd⟩ := hQ
  rw [List.mem_toFinset] at haP1 hbP2
  have hQt' : ∀ x ∈ Q.tail, x ∉ P1 := fun x hx h => hQt x hx (List.mem_toFinset.2 h)
  have hQd' : ∀ x ∈ Q.dropLast, x ∉ P2 := fun x hx h => hQd x hx (List.mem_toFinset.2 h)
  obtain ⟨x1, y1, hx1, hy1, hxy1⟩ := hadj1
  obtain ⟨x2, y2, hx2, hy2, hxy2⟩ := hadj2
  obtain ⟨A1, B1, rfl⟩ := List.append_of_mem haP1
  obtain ⟨A2, B2, rfl⟩ := List.append_of_mem hbP2
  have hab : a ≠ b := fun h => hd12 haP1 (h ▸ hbP2)
  -- Q has length ≥ 2
  have hQlen : 2 ≤ Q.length := by
    cases Q with
    | nil => simp at hQa
    | cons c t =>
      cases t with
      | nil => simp at hQa hQb; exact absurd (hQa ▸ hQb) hab
      | cons d u => simp
  refine ⟨P ++ (A1 ++ (Q ++ A2.reverse)), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have := List.length_pos_iff.2 hPne
    simp; omega
  · -- nodup
    have hA1 : ∀ v ∈ A1, v ∈ A1 ++ a :: B1 := fun v hv => List.mem_append_left _ hv
    have hA2 : ∀ v ∈ A2, v ∈ A2 ++ b :: B2 := fun v hv => List.mem_append_left _ hv
    have hA1nd : A1.Nodup := (List.nodup_append.1 hP1nd).1
    have hA2nd : A2.Nodup := (List.nodup_append.1 hP2nd).1
    have haA1 : a ∉ A1 := fun h => (List.nodup_append.1 hP1nd).2.2 a h a (by simp) rfl
    have hbA2 : b ∉ A2 := fun h => (List.nodup_append.1 hP2nd).2.2 b h b (by simp) rfl
    rw [List.nodup_append, List.nodup_append, List.nodup_append, List.nodup_reverse]
    refine ⟨hPnd, ⟨hA1nd, ⟨hQnd, hA2nd, ?_⟩, ?_⟩, ?_⟩
    · intro u hu v hv huv
      subst huv
      rw [List.mem_reverse] at hv
      rcases cases.mem_last_or_dropLast hQb hu with h | h
      · exact hbA2 (h ▸ hv)
      · exact hQd' u h (hA2 u hv)
    · intro u hu v hv huv
      subst huv
      simp only [List.mem_append, List.mem_reverse] at hv
      rcases hv with hv | hv
      · rcases cases.mem_head_or_tail hQa hv with h | h
        · exact haA1 (h ▸ hu)
        · exact hQt' u h (hA1 u hu)
      · exact hd12 (hA1 u hu) (hA2 u hv)
    · intro u hu v hv huv
      subst huv
      simp only [List.mem_append, List.mem_reverse] at hv
      rcases hv with hv | hv | hv
      · exact hd01 hu (hA1 u hv)
      · exact hQP hv hu
      · exact hd02 hu (hA2 u hv)
  · -- chain
    have hsymm : ∀ u v, G.Adj u v → G.Adj v u := fun u v h => h.symm
    rw [List.isChain_append, List.isChain_append, List.isChain_append]
    refine ⟨hPch, ⟨hP1ch.left_of_append, ⟨hQch, ?_, ?_⟩, ?_⟩, ?_⟩
    · exact List.isChain_reverse.2 (hP2ch.left_of_append.imp (fun u v h => h.symm))
    · intro u hu v hv
      rw [hQb, Option.mem_some_iff] at hu
      rw [← hu]
      rw [List.head?_reverse] at hv
      exact ((List.isChain_append.1 hP2ch).2.2 v hv b (by simp)).symm
    · intro u hu v hv
      rw [List.head?_append, hQa] at hv
      have hv' : v ∈ (a :: B1).head? := by
        cases hA : Q.head? <;> simp_all
      exact (List.isChain_append.1 hP1ch).2.2 u hu v hv'
    · intro u hu v hv
      rw [hx1, Option.mem_some_iff] at hu
      subst hu
      have : v = y1 := by
        simp only [List.head?_append, hQa] at hv hy1
        cases hA : A1.head? <;> simp_all
      rw [this]; exact hxy1
  · refine ⟨y2, x2, ?_, ?_, hxy2⟩
    · cases P with
      | nil => exact absurd rfl hPne
      | cons c t => simpa using hy2
    · simp only [List.getLast?_append, List.getLast?_reverse, hQb] at hx2 ⊢
      cases A2 <;> simp_all
  · simp; omega
  · intro v hv
    simp only [List.mem_append, List.mem_reverse, List.mem_cons] at hv ⊢
    tauto

/-- Case 2: two paths plus `t` long disjoint connecting paths form a subcubic graph of excess
`≥ t - 2` all of whose cycles are long. -/
theorem case2_graph (G : SimpleGraph V) (P1 P2 : List V) (hP1 : IsPathL G P1)
    (hP2 : IsPathL G P2) (hd : List.Disjoint P1 P2) (t q : ℕ) (Q : Fin t → List V)
    (hQ : ∀ i, IsABPath G P1.toFinset P2.toFinset (Q i)) (hQlen : ∀ i, q + 3 ≤ (Q i).length)
    (hQd : ∀ i j, i ≠ j → List.Disjoint (Q i) (Q j)) :
    ∃ F : SimpleGraph V, F ≤ G ∧ Subcubic F ∧ (t : ℤ) - 2 ≤ excess F ∧
      ∀ c, IsCycL F c → 2 * q + 6 ≤ c.length := by
  have C : cases.Cfg G P1 P2 Q :=
    ⟨hP1, hP2, hd, hQ, fun i => by have := hQlen i; omega, hQd⟩
  exact ⟨cases.FF P1 P2 Q, C.le, C.subcubic, C.exc, fun c hc => C.cyc q hQlen hc⟩

/-! ## Group 5: subcubic Erdős–Pósa -/

namespace shortcyc

theorem exists_first (P : V → Prop) : ∀ l : List V, (∃ y ∈ l, P y) →
    ∃ A w R, l = A ++ w :: R ∧ P w ∧ ∀ z ∈ A, ¬ P z
  | [], h => by simp at h
  | a :: t, h => by
    by_cases ha : P a
    · exact ⟨[], a, t, by simp, ha, by simp⟩
    · obtain ⟨y, hy, hPy⟩ := h
      have hy' : y ∈ t := by
        rcases List.mem_cons.1 hy with rfl | h
        · exact absurd hPy ha
        · exact h
      obtain ⟨A, w, R, rfl, hw, hA⟩ := exists_first P t ⟨y, hy', hPy⟩
      refine ⟨a :: A, w, R, by simp, hw, ?_⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | h
      · exact ha
      · exact hA z h

theorem two_paths_cycle (G : SimpleGraph V) (x : V) (l1 l2 : List V) (h1 : IsPathL G l1)
    (h2 : IsPathL G l2) (hx1 : x ∉ l1) (hx2 : x ∉ l2) (a b : V) (ha : l1.head? = some a)
    (hb : l2.head? = some b) (hab : a ≠ b) (hxa : G.Adj x a) (hxb : G.Adj x b)
    (hmeet : ∃ y ∈ l1, y ∈ l2) : ∃ c, IsCycL G c ∧ c.length ≤ l1.length + l2.length := by
  obtain ⟨A, w, R, hl1, hw2, hA⟩ := exists_first (fun y => y ∈ l2) l1 hmeet
  obtain ⟨s, r, hl2⟩ := List.append_of_mem hw2
  have hn1 := h1.2.1
  have hn2 := h2.2.1
  have hc1 := h1.2.2
  have hc2 := h2.2.2
  rw [hl1] at hn1 hc1 hx1 ha
  rw [hl2] at hn2 hc2 hx2 hb
  have hAs : ¬ (A = [] ∧ s = []) := by
    rintro ⟨rfl, rfl⟩
    simp at ha hb
    exact hab (ha.symm.trans hb)
  refine ⟨x :: (A ++ w :: s.reverse), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have : A.length + s.length ≥ 1 := by
      rcases A with _ | ⟨_, _⟩ <;> rcases s with _ | ⟨_, _⟩ <;> simp_all <;> omega
    simp; omega
  · rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.mem_reverse, not_or]
      refine ⟨fun h => hx1 (by simp [h]), fun h => hx1 (by simp [h]), fun h => hx2 (by simp [h])⟩
    · rw [List.nodup_append]
      have hn1' := List.nodup_append.1 hn1
      have hn2' := List.nodup_append.1 hn2
      refine ⟨hn1'.1, ?_, ?_⟩
      · rw [List.nodup_cons]
        refine ⟨?_, List.nodup_reverse.2 hn2'.1⟩
        intro h
        exact hn2'.2.2 w (List.mem_reverse.1 h) w (by simp) rfl
      · intro z hz z' hz' hzz
        subst hzz
        rcases List.mem_cons.1 hz' with h | h
        · subst h
          exact hn1'.2.2 z hz z (by simp) rfl
        · exact hA z hz (by rw [hl2]; simp [List.mem_reverse.1 h])
  · rw [List.isChain_cons]
    refine ⟨?_, ?_⟩
    · intro y hy
      have : (A ++ w :: s.reverse).head? = (A ++ w :: R).head? := by
        rcases A with _ | ⟨_, _⟩ <;> simp
      rw [this, ha] at hy
      simp only [Option.mem_def, Option.some.injEq] at hy
      subst hy
      exact hxa
    · rw [List.isChain_split]
      refine ⟨(List.isChain_split.1 hc1).1, ?_⟩
      have h3 := (List.isChain_split.1 hc2).1
      have : w :: s.reverse = (s ++ [w]).reverse := by simp
      rw [this, List.isChain_reverse]
      exact h3.imp (fun _ _ h => h.symm)
  · refine ⟨x, b, by simp, ?_, hxb.symm⟩
    rcases s with _ | ⟨s0, s'⟩
    · simp at hb
      subst hb
      simp [List.getLast?_cons]
    · simp at hb
      subst hb
      simp [List.getLast?_cons]
  · rw [hl1, hl2]
    simp
    omega

end shortcyc

namespace shortcyc

/-- Degree. -/
noncomputable def deg (F : SimpleGraph V) (v : V) : ℕ := (F.neighborSet v).ncard

theorem deg_pos_iff (F : SimpleGraph V) (v : V) : 0 < deg F v ↔ ∃ w, F.Adj v w := by
  unfold deg
  rw [Set.ncard_pos]
  rfl

theorem deg_pos_of_adj (F : SimpleGraph V) {v w : V} (h : F.Adj v w) : 0 < deg F v :=
  (deg_pos_iff F v).2 ⟨w, h⟩

theorem three_nbrs (F : SimpleGraph V) {x p : V} (hx : deg F x = 3) (hp : F.Adj x p) :
    ∃ y1 y2, y1 ≠ y2 ∧ y1 ≠ p ∧ y2 ≠ p ∧ F.Adj x y1 ∧ F.Adj x y2 := by
  unfold deg at hx
  obtain ⟨a, b, c, hab, hac, hbc, he⟩ := Set.ncard_eq_three.1 hx
  have hmem : ∀ y, F.Adj x y ↔ y = a ∨ y = b ∨ y = c := by
    intro y
    have : y ∈ F.neighborSet x ↔ y ∈ ({a, b, c} : Set V) := by rw [he]
    simpa using this
  have hp' := (hmem p).1 hp
  rcases hp' with rfl | rfl | rfl
  · exact ⟨b, c, hbc, hab.symm, hac.symm, (hmem b).2 (by simp), (hmem c).2 (by simp)⟩
  · exact ⟨a, c, hac, hab, hbc.symm, (hmem a).2 (by simp), (hmem c).2 (by simp)⟩
  · exact ⟨a, b, hab, hac, hbc, (hmem a).2 (by simp), (hmem b).2 (by simp)⟩

/-- Vertices reachable from `x` by a path of `≤ k` edges avoiding `p`. -/
noncomputable def Dset (H : SimpleGraph V) (k : ℕ) (p x : V) : Finset V :=
  Finset.univ.filter (fun z => 3 ≤ deg H z ∧ ∃ l : List V, IsPathL H l ∧ l.head? = some x ∧
    l.getLast? = some z ∧ l.length ≤ k + 1 ∧ p ∉ l)

theorem self_mem_Dset (H : SimpleGraph V) (hdeg : ∀ v, deg H v = 0 ∨ deg H v = 3) (k : ℕ)
    {p x : V} (hpx : H.Adj p x) : x ∈ Dset H k p x := by
  unfold Dset
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, [x], ?_, rfl, rfl, by simp, ?_⟩
  · have := deg_pos_of_adj H hpx.symm
    rcases hdeg x with h | h <;> omega
  · exact ⟨by simp, by simp, List.isChain_singleton _⟩
  · simpa using hpx.ne

theorem Dset_claim (H : SimpleGraph V) (hdeg : ∀ v, deg H v = 0 ∨ deg H v = 3) :
    ∀ k : ℕ, (∀ c, IsCycL H c → 2 * k + 2 < c.length) → ∀ p x, H.Adj p x →
      2 ^ (k + 1) ≤ (Dset H k p x).card + 1 := by
  intro k
  induction k with
  | zero =>
    intro _ p x hpx
    have := Finset.card_pos.2 ⟨x, self_mem_Dset H hdeg 0 hpx⟩
    rw [zero_add, pow_one]; omega
  | succ k ih =>
    intro hcyc p x hpx
    have hx3 : deg H x = 3 := by
      have := deg_pos_of_adj H hpx.symm
      rcases hdeg x with h | h <;> omega
    obtain ⟨y1, y2, h12, h1p, h2p, hx1, hx2⟩ := three_nbrs H hx3 hpx.symm
    have hcyc' : ∀ c, IsCycL H c → 2 * k + 2 < c.length := by
      intro c hc; have := hcyc c hc; omega
    have hD1 := ih hcyc' x y1 hx1
    have hD2 := ih hcyc' x y2 hx2
    -- membership unpacking
    have hmemD : ∀ y z, z ∈ Dset H k x y → 3 ≤ deg H z ∧ ∃ l : List V, IsPathL H l ∧
        l.head? = some y ∧ l.getLast? = some z ∧ l.length ≤ k + 1 ∧ x ∉ l := by
      intro y z hz
      unfold Dset at hz
      exact (Finset.mem_filter.1 hz).2
    have hxD : ∀ y, x ∉ Dset H k x y := by
      intro y hz
      obtain ⟨_, l, _, _, hl, _, hxl⟩ := hmemD y x hz
      exact hxl (List.mem_of_getLast? hl)
    have hdisj : Disjoint (Dset H k x y1) (Dset H k x y2) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨_, l1, hp1, hh1, hl1, hlen1, hxl1⟩ := hmemD y1 z hz1
      obtain ⟨_, l2, hp2, hh2, hl2, hlen2, hxl2⟩ := hmemD y2 z hz2
      obtain ⟨c, hc, hclen⟩ := two_paths_cycle H x l1 l2 hp1 hp2 hxl1 hxl2 y1 y2 hh1 hh2 h12
        hx1 hx2 ⟨z, List.mem_of_getLast? hl1, List.mem_of_getLast? hl2⟩
      have := hcyc c hc
      omega
    have hsub : ∀ y, H.Adj x y → y ≠ p → Dset H k x y ⊆ Dset H (k + 1) p x := by
      intro y hxy hyp z hz
      obtain ⟨hz3, l, hpl, hhl, hll, hlen, hxl⟩ := hmemD y z hz
      by_cases hp : p ∈ l
      · exfalso
        have hpp : IsPathL H [p] := ⟨by simp, by simp, List.isChain_singleton _⟩
        obtain ⟨c, hc, hclen⟩ := two_paths_cycle H x l [p] hpl hpp hxl
          (by simpa using hpx.ne.symm) y p hhl rfl hyp hxy hpx.symm ⟨p, hp, by simp⟩
        have := hcyc c hc
        simp at hclen
        omega
      · unfold Dset
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hz3, x :: l, ⟨by simp, ?_, ?_⟩, rfl, ?_, by simp; omega, ?_⟩
        · exact List.nodup_cons.2 ⟨hxl, hpl.2.1⟩
        · rw [List.isChain_cons]
          refine ⟨?_, hpl.2.2⟩
          intro y' hy'
          rw [hhl] at hy'
          simp only [Option.mem_def, Option.some.injEq] at hy'
          subst hy'
          exact hxy
        · rw [List.getLast?_cons, hll]
          rfl
        · simp only [List.mem_cons, not_or]
          exact ⟨hpx.ne, hp⟩
    have hins : insert x (Dset H k x y1 ∪ Dset H k x y2) ⊆ Dset H (k + 1) p x := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_union] at hz
      rcases hz with rfl | hz | hz
      · exact self_mem_Dset H hdeg (k + 1) hpx
      · exact hsub y1 hx1 h1p hz
      · exact hsub y2 hx2 h2p hz
    have hcard := Finset.card_le_card hins
    rw [Finset.card_insert_of_notMem (by
      rw [Finset.mem_union, not_or]; exact ⟨hxD y1, hxD y2⟩),
      Finset.card_union_of_disjoint hdisj] at hcard
    rw [pow_succ]
    omega

theorem cubic_cycle (H : SimpleGraph V) (hdeg : ∀ v, deg H v = 0 ∨ deg H v = 3) {p x : V}
    (hpx : H.Adj p x) : ∃ c, IsCycL H c ∧
      c.length ≤ 2 * Nat.log 2 (({v | 3 ≤ deg H v} : Set V).ncard) + 4 := by
  by_contra hcon
  push Not at hcon
  set N := ({v | 3 ≤ deg H v} : Set V).ncard with hN
  have hcyc : ∀ c, IsCycL H c → 2 * (Nat.log 2 N + 1) + 2 < c.length := by
    intro c hc
    have := hcon c hc
    omega
  have hD := Dset_claim H hdeg (Nat.log 2 N + 1) hcyc p x hpx
  have hsub : ((Dset H (Nat.log 2 N + 1) p x : Finset V) : Set V) ⊆ {v | 3 ≤ deg H v} := by
    intro z hz
    unfold Dset at hz
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz
    exact hz.1
  have hle := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset] at hle
  have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
  rw [Nat.succ_eq_add_one] at hlt
  have : 2 ^ (Nat.log 2 N + 1 + 1) = 2 * 2 ^ (Nat.log 2 N + 1) := by rw [pow_succ]; ring
  omega

end shortcyc

namespace shortcyc

/-- Suppress the degree-2 vertex `v` with neighbours `u`, `w`. -/
def supp (F : SimpleGraph V) (v u w : V) : SimpleGraph V where
  Adj x y := (F.Adj x y ∧ x ≠ v ∧ y ≠ v) ∨ (x ≠ y ∧ ((x = u ∧ y = w) ∨ (x = w ∧ y = u)))
  symm := ⟨fun x y h => by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h3, h2⟩
    · exact Or.inr ⟨Ne.symm h1, by tauto⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨h1, _, _⟩ | ⟨h1, _⟩
    · exact F.loopless.irrefl _ h1
    · exact h1 rfl⟩

theorem supp_comm (F : SimpleGraph V) (v u w : V) : supp F v u w = supp F v w u := by
  ext x y
  simp only [supp]
  tauto

theorem cyc_mem_adj (G : SimpleGraph V) (c : List V) (hc : IsCycL G c) (x : V) (hx : x ∈ c) :
    ∃ y, G.Adj x y := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
  obtain ⟨_, _, hch, a, b, ha, hb, hba⟩ := hc
  rcases t with _ | ⟨y, t⟩
  · refine ⟨a, ?_⟩
    simp at hb
    rw [hb]; exact hba
  · refine ⟨y, ?_⟩
    rw [List.isChain_split] at hch
    exact List.isChain_cons_cons.1 hch.2 |>.1

section supp_facts

variable (F : SimpleGraph V) (v u w : V) (hvu : F.Adj v u) (hvw : F.Adj v w) (huw : u ≠ w)
  (hnuw : ¬ F.Adj u w) (hN : ∀ y, F.Adj v y → y = u ∨ y = w)
include hvu hvw huw hnuw hN

theorem supp_nbr_u : (supp F v u w).neighborSet u = insert w (F.neighborSet u \ {v}) := by
  ext y
  simp only [SimpleGraph.mem_neighborSet, supp, Set.mem_insert_iff, Set.mem_sdiff,
    Set.mem_singleton_iff]
  have huv : u ≠ v := hvu.ne.symm
  constructor
  · rintro (⟨h1, _, h3⟩ | ⟨_, h2⟩)
    · exact Or.inr ⟨h1, h3⟩
    · rcases h2 with ⟨_, h⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact absurd h huw
  · rintro (rfl | ⟨h1, h2⟩)
    · exact Or.inr ⟨huw, by simp⟩
    · exact Or.inl ⟨h1, huv, h2⟩

theorem supp_deg_u : deg (supp F v u w) u = deg F u := by
  unfold deg
  rw [supp_nbr_u F v u w hvu hvw huw hnuw hN, Set.ncard_insert_of_notMem]
  · exact Set.ncard_sdiff_singleton_add_one (by exact hvu.symm)
  · simp only [Set.mem_sdiff, SimpleGraph.mem_neighborSet, not_and]
    intro h; exact absurd h hnuw

theorem supp_deg_other (x : V) (hxv : x ≠ v) (hxu : x ≠ u) (hxw : x ≠ w) :
    deg (supp F v u w) x = deg F x := by
  unfold deg
  congr 1
  ext y
  simp only [SimpleGraph.mem_neighborSet, supp]
  constructor
  · rintro (⟨h1, _, _⟩ | ⟨_, h2⟩)
    · exact h1
    · rcases h2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h hxu
      · exact absurd h hxw
  · intro h
    refine Or.inl ⟨h, hxv, ?_⟩
    rintro rfl
    rcases hN x h.symm with h' | h'
    · exact hxu h'
    · exact hxw h'

theorem supp_deg_v : deg (supp F v u w) v = 0 := by
  unfold deg
  rw [Set.ncard_eq_zero]
  ext y
  simp only [SimpleGraph.mem_neighborSet, supp, Set.mem_empty_iff_false, iff_false]
  rintro (⟨_, h, _⟩ | ⟨_, h2⟩)
  · exact h rfl
  · rcases h2 with ⟨h, _⟩ | ⟨h, _⟩
    · exact hvu.ne h
    · exact hvw.ne h

theorem supp_deg (hv2 : deg F v = 2) (x : V) :
    deg (supp F v u w) x = if x = v then 0 else deg F x := by
  split_ifs with hxv
  · subst hxv; exact supp_deg_v F x u w hvu hvw huw hnuw hN
  · by_cases hxu : x = u
    · subst hxu; exact supp_deg_u F v x w hvu hvw huw hnuw hN
    · by_cases hxw : x = w
      · subst hxw
        rw [supp_comm]
        exact supp_deg_u F v x u hvw hvu (Ne.symm huw) (fun h => hnuw h.symm)
          (fun y hy => (hN y hy).symm)
      · exact supp_deg_other F v u w hvu hvw huw hnuw hN x hxv hxu hxw

end supp_facts

theorem supp_adj_cases (F : SimpleGraph V) (v u w : V) {x y : V} (h : (supp F v u w).Adj x y)
    (hn : ¬ F.Adj x y) : (x = u ∧ y = w) ∨ (x = w ∧ y = u) := by
  rcases h with ⟨h1, _, _⟩ | ⟨_, h2⟩
  · exact absurd h1 hn
  · exact h2

theorem lift_chain (F : SimpleGraph V) (v u w : V) (hvu : F.Adj v u) (hvw : F.Adj v w) :
    ∀ l : List V, l.IsChain (supp F v u w).Adj → l.Nodup →
      ∃ m : List V, m.IsChain F.Adj ∧ m.head? = l.head? ∧ m.getLast? = l.getLast? ∧
        (m = l ∨ (u ∈ l ∧ w ∈ l ∧ ∃ A B, l = A ++ B ∧ m = A ++ v :: B))
  | [], _, _ => ⟨[], List.isChain_nil, rfl, rfl, Or.inl rfl⟩
  | [a], _, _ => ⟨[a], List.isChain_singleton _, rfl, rfl, Or.inl rfl⟩
  | a :: b :: t, hch, hnd => by
    rw [List.isChain_cons_cons] at hch
    rw [List.nodup_cons] at hnd
    obtain ⟨m', hm'c, hm'h, hm'l, hm'⟩ := lift_chain F v u w hvu hvw (b :: t) hch.2 hnd.2
    have hm'ne : m' ≠ [] := by
      intro h; rw [h] at hm'h; exact absurd hm'h (by simp)
    by_cases hab : F.Adj a b
    · refine ⟨a :: m', ?_, rfl, ?_, ?_⟩
      · rw [List.isChain_cons]
        refine ⟨?_, hm'c⟩
        intro y hy
        rw [hm'h] at hy
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy; exact hab
      · rw [List.getLast?_cons, hm'l, List.getLast?_cons_cons, List.getLast?_cons]
        simp
      · rcases hm' with h | ⟨hu, hw, A, B, h1, h2⟩
        · exact Or.inl (by rw [h])
        · refine Or.inr ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hw, a :: A, B, ?_, ?_⟩
          · rw [h1]; rfl
          · rw [h2]; rfl
    · have hcase := supp_adj_cases F v u w hch.1 hab
      have hm'eq : m' = b :: t := by
        rcases hm' with h | ⟨hu, hw, _⟩
        · exact h
        · exfalso
          rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hnd.1 hu
          · exact hnd.1 hw
      subst hm'eq
      refine ⟨a :: v :: b :: t, ?_, rfl, by simp, ?_⟩
      · refine List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_ hm'c)
        · rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hvu.symm
          · exact hvw.symm
        · rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact hvw
          · exact hvu
      · refine Or.inr ⟨?_, ?_, [a], b :: t, rfl, rfl⟩
        · rcases hcase with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp
        · rcases hcase with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> simp

theorem cyc_rotate (G : SimpleGraph V) (x : V) (t : List V) (h : IsCycL G (x :: t)) :
    IsCycL G (t ++ [x]) := by
  obtain ⟨hlen, hnd, hch, a, b, ha, hb, hba⟩ := h
  simp only [List.head?_cons, Option.some.injEq] at ha
  subst ha
  have htne : t ≠ [] := by rintro rfl; simp at hlen
  refine ⟨by simp at hlen ⊢; omega, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    rw [List.nodup_cons] at hnd
    refine ⟨hnd.2, by simp, ?_⟩
    intro y hy z hz hyz
    simp at hz; subst hz; subst hyz
    exact hnd.1 hy
  · rw [List.isChain_cons] at hch
    refine List.IsChain.append hch.2 (List.isChain_singleton _) ?_
    intro y hy z hz
    simp at hz; subst hz
    rw [List.getLast?_cons] at hb
    rcases ht : t.getLast? with _ | y'
    · rw [ht] at hy; simp at hy
    · rw [ht] at hy hb
      simp at hy hb
      subst hy; subst hb
      exact hba
  · rcases t with _ | ⟨y, t⟩
    · exact absurd rfl htne
    · refine ⟨y, x, by simp, by simp [List.getLast?_cons], ?_⟩
      rw [List.isChain_cons_cons] at hch
      exact hch.1

theorem filter_rotate_len (P : V → Bool) (x : V) (t : List V) :
    ((t ++ [x]).filter P).length = ((x :: t).filter P).length := by
  rw [List.filter_append, List.length_append]
  rw [List.filter_cons]
  split_ifs <;> simp [*]

end shortcyc

namespace shortcyc

theorem lift_cycle (F : SimpleGraph V) (v u w : V) (hvu : F.Adj v u) (hvw : F.Adj v w)
    (P : V → Bool) (hPv : P v = false) (c' : List V) (hc' : IsCycL (supp F v u w) c')
    (hvc : v ∉ c')
    (hwrap : ∀ a b, c'.head? = some a → c'.getLast? = some b → F.Adj b a) :
    ∃ c, IsCycL F c ∧ (c.filter P).length = (c'.filter P).length := by
  obtain ⟨hlen, hnd, hch, a, b, ha, hb, _⟩ := hc'
  obtain ⟨m, hmc, hmh, hml, hm⟩ := lift_chain F v u w hvu hvw c' hch hnd
  have hwr : ∃ a b, m.head? = some a ∧ m.getLast? = some b ∧ F.Adj b a :=
    ⟨a, b, by rw [hmh, ha], by rw [hml, hb], hwrap a b ha hb⟩
  rcases hm with rfl | ⟨_, _, A, B, rfl, rfl⟩
  · exact ⟨m, ⟨hlen, hnd, hmc, hwr⟩, rfl⟩
  · refine ⟨A ++ v :: B, ⟨?_, ?_, hmc, hwr⟩, ?_⟩
    · simp at hlen ⊢; omega
    · rw [List.nodup_middle, List.nodup_cons]
      exact ⟨hvc, hnd⟩
    · simp [List.filter_append, hPv]

theorem sc_ind : ∀ n : ℕ, ∀ F : SimpleGraph V,
    (Finset.univ.filter (fun x => deg F x = 2)).card = n → (∀ x, deg F x ≤ 3) →
    (∀ x, deg F x ≠ 1) → (∃ a b, F.Adj a b) →
    ∃ c, IsCycL F c ∧ (c.filter (fun v => decide (3 ≤ deg F v))).length ≤
      2 * Nat.log 2 (({v | 3 ≤ deg F v} : Set V).ncard) + 4 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro F hn hsub hmin hE
  by_cases h2 : ∃ v, deg F v = 2
  · obtain ⟨v, hv⟩ := h2
    obtain ⟨u, w, huw, he⟩ := Set.ncard_eq_two.1 (show (F.neighborSet v).ncard = 2 from hv)
    have hmemN : ∀ y, F.Adj v y ↔ y = u ∨ y = w := by
      intro y
      have : y ∈ F.neighborSet v ↔ y ∈ ({u, w} : Set V) := by rw [he]
      simpa using this
    have hvu : F.Adj v u := (hmemN u).2 (Or.inl rfl)
    have hvw : F.Adj v w := (hmemN w).2 (Or.inr rfl)
    by_cases hadj : F.Adj u w
    · refine ⟨[u, v, w], ⟨by simp, ?_, ?_, u, w, rfl, rfl, hadj.symm⟩, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨⟨hvu.ne.symm, huw⟩, hvw.ne, by simp, by simp⟩
      · exact List.IsChain.cons_cons hvu.symm
          (List.IsChain.cons_cons hvw (List.isChain_singleton _))
      · have := List.length_filter_le (fun v => decide (3 ≤ deg F v)) [u, v, w]
        simp only [List.length_cons, List.length_nil] at this
        omega
    · have hN : ∀ y, F.Adj v y → y = u ∨ y = w := fun y h => (hmemN y).1 h
      have hd := supp_deg F v u w hvu hvw huw hadj hN hv
      set F' := supp F v u w with hF'
      have hfil : Finset.univ.filter (fun x => deg F' x = 2) =
          (Finset.univ.filter (fun x => deg F x = 2)).erase v := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hd]
        split_ifs with h
        · simp [h]
        · simp [h]
      have hvmem : v ∈ Finset.univ.filter (fun x => deg F x = 2) := by simp [hv]
      have hcard := Finset.card_erase_of_mem hvmem
      rw [← hfil, hn] at hcard
      have hnpos : 0 < n := by
        rw [← hn]; exact Finset.card_pos.2 ⟨v, hvmem⟩
      have hsub' : ∀ x, deg F' x ≤ 3 := by
        intro x; rw [hd]; split_ifs
        · omega
        · exact hsub x
      have hmin' : ∀ x, deg F' x ≠ 1 := by
        intro x; rw [hd]; split_ifs
        · omega
        · exact hmin x
      have hE' : ∃ a b, F'.Adj a b := ⟨u, w, Or.inr ⟨huw, Or.inl ⟨rfl, rfl⟩⟩⟩
      obtain ⟨c', hc', hbound⟩ := ih (n - 1) (by omega) F' hcard hsub' hmin' hE'
      have hpred : (fun x => decide (3 ≤ deg F' x)) = (fun x => decide (3 ≤ deg F x)) := by
        funext x
        rw [hd]
        split_ifs with h
        · subst h; simp [hv]
        · rfl
      have hset : ({x | 3 ≤ deg F' x} : Set V) = {x | 3 ≤ deg F x} := by
        ext x
        simp only [Set.mem_ofPred_eq, hd]
        split_ifs with h
        · subst h; simp [hv]
        · rfl
      rw [hpred, hset] at hbound
      have hvc : ∀ c : List V, IsCycL F' c → v ∉ c := by
        intro c hc hv'
        obtain ⟨y, hy⟩ := cyc_mem_adj F' c hc v hv'
        have := deg_pos_of_adj F' hy
        rw [hd] at this
        simp at this
      have hPv : decide (3 ≤ deg F v) = false := by simp [hv]
      obtain ⟨hlen, hnd, hch, a, b, ha, hb, hba⟩ := hc'
      by_cases hwr : F.Adj b a
      · obtain ⟨c, hc, hcl⟩ := lift_cycle F v u w hvu hvw (fun v => decide (3 ≤ deg F v)) hPv c'
          ⟨hlen, hnd, hch, a, b, ha, hb, hba⟩ (hvc c' ⟨hlen, hnd, hch, a, b, ha, hb, hba⟩)
          (by
            intro a' b' ha' hb'
            rw [ha'] at ha; rw [hb'] at hb
            simp only [Option.some.injEq] at ha hb
            subst ha; subst hb; exact hwr)
        exact ⟨c, hc, by rw [hcl]; exact hbound⟩
      · rcases c' with _ | ⟨x, _ | ⟨y, t⟩⟩
        · simp at hlen
        · simp at hlen
        have hcyc : IsCycL F' (x :: y :: t) := ⟨hlen, hnd, hch, a, b, ha, hb, hba⟩
        have hrot := cyc_rotate F' x (y :: t) hcyc
        simp only [List.head?_cons, Option.some.injEq] at ha
        subst ha
        have hxy : F.Adj x y := by
          by_contra hxy
          have h1 := supp_adj_cases F v u w (List.isChain_cons_cons.1 hch).1 hxy
          have h2 := supp_adj_cases F v u w hba hwr
          have hyb : y = b := by
            rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
            all_goals first
              | exact h1b.trans h2a.symm
              | exact absurd (h1a.symm.trans h2b) huw
              | exact absurd (h2b.symm.trans h1a) huw
          subst hyb
          rcases t with _ | ⟨z, t⟩
          · simp at hlen
          · rw [List.getLast?_cons_cons, List.getLast?_cons_cons] at hb
            have := List.mem_of_getLast? hb
            rw [List.nodup_cons, List.nodup_cons] at hnd
            exact hnd.2.1 this
        obtain ⟨c, hc, hcl⟩ := lift_cycle F v u w hvu hvw (fun v => decide (3 ≤ deg F v)) hPv (y :: (t ++ [x])) hrot
          (hvc _ hrot)
          (by
            intro a' b' ha' hb'
            simp only [List.head?_cons, Option.some.injEq] at ha'
            subst ha'
            have : (y :: (t ++ [x])).getLast? = some x := by simp [List.getLast?_cons]
            rw [this] at hb'
            simp only [Option.some.injEq] at hb'
            subst hb'
            exact hxy)
        refine ⟨c, hc, ?_⟩
        rw [hcl]
        have := filter_rotate_len (fun v => decide (3 ≤ deg F v)) x (y :: t)
        rw [List.cons_append] at this
        rw [this]
        exact hbound
  · push Not at h2
    have hdeg : ∀ v, deg F v = 0 ∨ deg F v = 3 := by
      intro v
      have := hsub v; have := hmin v; have := h2 v
      omega
    obtain ⟨p, x, hpx⟩ := hE
    obtain ⟨c, hc, hcl⟩ := cubic_cycle F hdeg hpx
    exact ⟨c, hc, le_trans (List.length_filter_le _ _) hcl⟩

end shortcyc

/-- Short cycle (counted in branch vertices) in a subcubic graph of minimum degree `≥ 2`. -/
theorem short_cycle (F : SimpleGraph V) (hF : Subcubic F)
    (hmin : ∀ v, (∃ w, F.Adj v w) → 2 ≤ (F.neighborSet v).ncard) (hE : ∃ u v, F.Adj u v) :
    ∃ c : List V, IsCycL F c ∧
      (c.filter (fun v => decide (3 ≤ (F.neighborSet v).ncard))).length ≤
        2 * Nat.log 2 (({v | 3 ≤ (F.neighborSet v).ncard} : Set V).ncard) + 4 := by
  have hmin' : ∀ x, shortcyc.deg F x ≠ 1 := by
    intro x hx
    have h1 : 0 < shortcyc.deg F x := by omega
    have := hmin x ((shortcyc.deg_pos_iff F x).1 h1)
    unfold shortcyc.deg at hx
    omega
  obtain ⟨c, hc, hb⟩ := shortcyc.sc_ind _ F rfl hF hmin' hE
  exact ⟨c, hc, hb⟩

namespace epsub

/-- Degree as the card of a filter. -/
noncomputable def dg (F : SimpleGraph V) (v : V) : ℕ := (Finset.univ.filter (F.Adj v)).card

theorem ncard_setOf (P : V → Prop) [DecidablePred P] :
    ({v | P v} : Set V).ncard = (Finset.univ.filter P).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  simp

theorem ncard_nbr (F : SimpleGraph V) (v : V) : (F.neighborSet v).ncard = dg F v := by
  unfold dg
  rw [← ncard_setOf]
  rfl

theorem handshake (F : SimpleGraph V) : ∑ v, dg F v = 2 * F.edgeSet.ncard := by
  have h := F.sum_degrees_eq_twice_card_edges
  have h1 : ∀ v, F.degree v = dg F v := by
    intro v
    unfold dg
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have h2 : F.edgeFinset.card = F.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  simp only [h1] at h
  rw [h, h2]

theorem subcubic_mono (F G : SimpleGraph V) (h : F ≤ G) (hG : Subcubic G) : Subcubic F := by
  intro v
  exact (Set.ncard_le_ncard (fun w hw => h hw)).trans (hG v)

theorem excess_le_edges (F : SimpleGraph V) : excess F ≤ F.edgeSet.ncard := by
  unfold excess
  omega

theorem del_edge_ge (F : SimpleGraph V) (e : Sym2 V) (he : e ∈ F.edgeSet) :
    excess F - 1 ≤ excess (F.deleteEdges {e}) := by
  unfold excess
  rw [SimpleGraph.edgeSet_deleteEdges, Set.ncard_diff_singleton_of_mem he]
  have hpos : 0 < F.edgeSet.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨e, he⟩
  have hsub : ({v | ∃ w, (F.deleteEdges {e}).Adj v w} : Set V) ⊆ {v | ∃ w, F.Adj v w} := by
    rintro v ⟨w, hw⟩
    exact ⟨w, (SimpleGraph.deleteEdges_adj.mp hw).1⟩
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

theorem del_leaf (F : SimpleGraph V) (v w : V) (h : F.Adj v w) (h1 : dg F v = 1) :
    excess F ≤ excess (F.deleteEdges {s(v, w)}) := by
  have hiso : ∀ x, ¬ (F.deleteEdges {s(v, w)}).Adj v x := by
    intro x hx
    rw [SimpleGraph.deleteEdges_adj] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have hw : w ∈ Finset.univ.filter (F.Adj v) := by simp [h]
    have hx' : x ∈ Finset.univ.filter (F.Adj v) := by simp [hx1]
    have : x = w := Finset.card_le_one.mp (le_of_eq h1) _ hx' _ hw
    subst this
    simp at hx2
  unfold excess
  have he : s(v, w) ∈ F.edgeSet := h
  rw [SimpleGraph.edgeSet_deleteEdges, Set.ncard_diff_singleton_of_mem he]
  have hpos : 0 < F.edgeSet.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, he⟩
  have hsub : ({u | ∃ x, (F.deleteEdges {s(v, w)}).Adj u x} : Set V) ⊆
      {u | ∃ x, F.Adj u x} \ {v} := by
    rintro u ⟨x, hx⟩
    refine ⟨⟨x, (SimpleGraph.deleteEdges_adj.mp hx).1⟩, ?_⟩
    rintro rfl
    exact hiso x hx
  have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_diff_singleton_of_mem (show v ∈ {u | ∃ x, F.Adj u x} from ⟨w, h⟩)] at h2
  have h3 : 0 < ({u | ∃ x, F.Adj u x} : Set V).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, w, h⟩
  omega

/-- Minimum degree `≥ 2` on non-isolated vertices. -/
def Core (F : SimpleGraph V) : Prop := ∀ v, (∃ w, F.Adj v w) → 2 ≤ (F.neighborSet v).ncard

theorem reduce (s : ℕ) (hs : 1 ≤ s) : ∀ n : ℕ, ∀ F : SimpleGraph V, F.edgeSet.ncard ≤ n →
    (s : ℤ) ≤ excess F → ∃ F' : SimpleGraph V, F' ≤ F ∧ Core F' ∧ excess F' = s := by
  intro n
  induction n with
  | zero =>
    intro F hF hex
    have := excess_le_edges F
    omega
  | succ n ih =>
    intro F hF hex
    by_cases hc : Core F
    · by_cases he : excess F = s
      · exact ⟨F, le_refl _, hc, he⟩
      · have hpos : 0 < F.edgeSet.ncard := by
          have := excess_le_edges F
          omega
        obtain ⟨e, he'⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
        have h1 := del_edge_ge F e he'
        have h2 : (F.deleteEdges {e}).edgeSet.ncard ≤ n := by
          rw [SimpleGraph.edgeSet_deleteEdges, Set.ncard_diff_singleton_of_mem he']
          omega
        obtain ⟨F', hle, hc', hex'⟩ := ih _ h2 (by omega)
        exact ⟨F', hle.trans (SimpleGraph.deleteEdges_le _), hc', hex'⟩
    · unfold Core at hc
      push_neg at hc
      obtain ⟨v, ⟨w, hw⟩, hlt⟩ := hc
      rw [ncard_nbr] at hlt
      have hge : 1 ≤ dg F v := by
        unfold dg
        exact Finset.card_pos.mpr ⟨w, by simp [hw]⟩
      have h1 := del_leaf F v w hw (by omega)
      have he' : s(v, w) ∈ F.edgeSet := hw
      have hpos : 0 < F.edgeSet.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, he'⟩
      have h2 : (F.deleteEdges {s(v, w)}).edgeSet.ncard ≤ n := by
        rw [SimpleGraph.edgeSet_deleteEdges, Set.ncard_diff_singleton_of_mem he']
        omega
      obtain ⟨F', hle, hc', hex'⟩ := ih _ h2 (by omega)
      exact ⟨F', hle.trans (SimpleGraph.deleteEdges_le _), hc', hex'⟩

theorem n3_le (F : SimpleGraph V) (hc : Core F) :
    ((({v | 3 ≤ (F.neighborSet v).ncard} : Set V).ncard : ℕ) : ℤ) ≤ 2 * excess F := by
  have hH := handshake F
  have hpt : ∀ v, 2 * (if (∃ w, F.Adj v w) then 1 else 0) + (if 3 ≤ dg F v then 1 else 0)
      ≤ dg F v := by
    intro v
    have := hc v
    rw [ncard_nbr] at this
    by_cases h1 : ∃ w, F.Adj v w
    · have := this h1
      split_ifs <;> omega
    · split_ifs <;> omega
  have hsum := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => hpt v)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, ← Finset.card_filter,
    hH] at hsum
  unfold excess
  have e1 : ({v | 3 ≤ (F.neighborSet v).ncard} : Set V).ncard =
      (Finset.univ.filter (fun v => 3 ≤ dg F v)).card := by
    rw [← ncard_setOf]
    simp only [ncard_nbr]
  have e2 : ({v | ∃ w, F.Adj v w} : Set V).ncard =
      (Finset.univ.filter (fun v => ∃ w, F.Adj v w)).card := ncard_setOf _
  rw [e1, e2]
  omega

theorem excess_delV (F : SimpleGraph V) (hF : Subcubic F) (S : Finset V)
    (h2 : ∀ u ∈ S, 2 ≤ (S.filter (F.Adj u)).card) :
    excess F - ((S.filter (fun u => 3 ≤ dg F u)).card : ℤ) ≤ excess (delV F S) := by
  have hHF := handshake F
  have hHG := handshake (delV F S)
  have hpt : ∀ v, dg F v + (if v ∈ S then 2 else 0) ≤
      dg (delV F S) v + (S.filter (F.Adj v)).card + (if v ∈ S then dg F v else 0) := by
    intro v
    by_cases hv : v ∈ S
    · simp only [hv, if_true]
      have := h2 v hv
      omega
    · simp only [hv, if_false]
      have hA : Finset.univ.filter ((delV F S).Adj v) =
          (Finset.univ.filter (F.Adj v)).filter (fun w => w ∉ S) := by
        ext w
        simp [delV, hv]
      have hB : S.filter (F.Adj v) =
          (Finset.univ.filter (F.Adj v)).filter (fun w => ¬ (w ∉ S)) := by
        ext w
        simp [and_comm]
      have : dg F v = dg (delV F S) v + (S.filter (F.Adj v)).card := by
        unfold dg
        rw [hA, hB, Finset.card_filter_add_card_filter_not]
      omega
  have hsum := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => hpt v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have e1 : ∑ v, (if v ∈ S then 2 else 0) = 2 * S.card := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
  have e2 : ∑ v, (if v ∈ S then dg F v else 0) = ∑ v ∈ S, dg F v := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have e3 : ∑ v, (S.filter (F.Adj v)).card = ∑ u ∈ S, dg F u := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    unfold dg
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro v _
    simp [F.adj_comm]
  have e4 : ∑ u ∈ S, dg F u ≤ 2 * S.card + (S.filter (fun u => 3 ≤ dg F u)).card := by
    rw [Finset.card_filter, mul_comm, ← smul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro u _
    have := hF u
    rw [ncard_nbr] at this
    split_ifs <;> omega
  rw [e1, e2, e3, hHF, hHG] at hsum
  have hsub1 : ({v | ∃ w, (delV F S).Adj v w} : Set V) ⊆ {v | ∃ w, F.Adj v w} \ (S : Set V) := by
    rintro v ⟨w, hw⟩
    exact ⟨⟨w, hw.1⟩, hw.2.1⟩
  have hsub2 : (S : Set V) ⊆ {v | ∃ w, F.Adj v w} := by
    intro u hu
    have := h2 u hu
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (F.Adj u)).card)
    exact ⟨w, (Finset.mem_filter.mp hw).2⟩
  have hv1 := Set.ncard_le_ncard hsub1 (Set.toFinite _)
  rw [Set.ncard_sdiff hsub2, Set.ncard_coe_finset] at hv1
  have hv2 := Set.ncard_le_ncard hsub2 (Set.toFinite _)
  rw [Set.ncard_coe_finset] at hv2
  unfold excess
  omega

theorem cyc_two (F : SimpleGraph V) (l : List V) (hc : IsCycL F l) (u : V) (hu : u ∈ l) :
    2 ≤ (l.toFinset.filter (F.Adj u)).card := by
  obtain ⟨h3, hnd, hch, a, b, ha, hb, hba⟩ := hc
  have hadj : ∀ j k (hj : j < l.length) (hk : k < l.length), k = j + 1 → F.Adj l[j] l[k] := by
    intro j k hj hk hkj
    subst hkj
    exact hch.getElem j hk
  have hinj : ∀ j k (hj : j < l.length) (hk : k < l.length), l[j] = l[k] → j = k :=
    fun j k hj hk h => hnd.getElem_inj_iff.mp h
  have hA : ∀ j (hj : j < l.length), j = 0 → l[j] = a := by
    intro j hj hj0
    subst hj0
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hj] at ha
    exact Option.some.inj ha
  have hB : ∀ j (hj : j < l.length), j = l.length - 1 → l[j] = b := by
    intro j hj hj0
    subst hj0
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hj] at hb
    exact Option.some.inj hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  suffices h : ∃ x y, x ≠ y ∧ x ∈ l ∧ y ∈ l ∧ F.Adj l[i] x ∧ F.Adj l[i] y by
    obtain ⟨x, y, hxy, hx, hy, hax, hay⟩ := h
    have : 1 < (l.toFinset.filter (F.Adj l[i])).card :=
      Finset.one_lt_card.mpr ⟨x, by simp [hx, hax], y, by simp [hy, hay], hxy⟩
    omega
  by_cases hi0 : i = 0
  · refine ⟨l[1], l[l.length - 1], ?_, List.getElem_mem _, List.getElem_mem _,
      hadj i 1 hi (by omega) (by omega), ?_⟩
    · intro h
      have := hinj _ _ _ _ h
      omega
    · rw [hA i hi hi0, hB (l.length - 1) (by omega) rfl]
      exact hba.symm
  by_cases hil : i = l.length - 1
  · refine ⟨l[i - 1], l[0], ?_, List.getElem_mem _, List.getElem_mem _,
      (hadj (i - 1) i (by omega) hi (by omega)).symm, ?_⟩
    · intro h
      have := hinj _ _ _ _ h
      omega
    · rw [hB i hi hil, hA 0 (by omega) rfl]
      exact hba
  · refine ⟨l[i - 1], l[i + 1], ?_, List.getElem_mem _, List.getElem_mem _,
      (hadj (i - 1) i (by omega) hi (by omega)).symm, hadj i (i + 1) hi (by omega) rfl⟩
    intro h
    have := hinj _ _ _ _ h
    omega

theorem d3_eq (F : SimpleGraph V) (c : List V) (hnd : c.Nodup) :
    (c.filter (fun v => decide (3 ≤ (F.neighborSet v).ncard))).length =
      (c.toFinset.filter (fun u => 3 ≤ dg F u)).card := by
  rw [← List.toFinset_card_of_nodup (hnd.filter _), List.toFinset_filter]
  congr 1
  ext v
  simp [ncard_nbr]

theorem ep_main (r : ℕ) : ∀ F : SimpleGraph V, Subcubic F → ((sFun 64 r : ℕ) : ℤ) ≤ excess F →
    ∃ c : Fin r → List V, (∀ i, IsCycL F (c i)) ∧ ∀ i j, i ≠ j → List.Disjoint (c i) (c j) := by
  induction r with
  | zero =>
    intro F _ _
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ r ih =>
    intro F hF hex
    set s := sFun 64 (r + 1) with hs
    have hs0 : 0 < s := by
      simp only [hs, sFun]
      positivity
    obtain ⟨F2, hle, hcore, hex2⟩ := reduce s (by omega) _ F le_rfl hex
    have hF2 : Subcubic F2 := subcubic_mono F2 F hle hF
    have hedge : ∃ u v, F2.Adj u v := by
      have := excess_le_edges F2
      have hpos : 0 < F2.edgeSet.ncard := by omega
      obtain ⟨e, he⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
      induction e using Sym2.ind with
      | h u v => exact ⟨u, v, he⟩
    obtain ⟨c, hc, hd3⟩ := short_cycle F2 hF2 (fun v hv => hcore v hv) hedge
    have hN := n3_le F2 hcore
    rw [hex2] at hN
    have hdel := excess_delV F2 hF2 c.toFinset
      (fun u hu => cyc_two F2 c hc u (List.mem_toFinset.mp hu))
    rw [← d3_eq F2 c hc.2.1, hex2] at hdel
    -- arithmetic
    set N := ({v | 3 ≤ (F2.neighborSet v).ncard} : Set V).ncard with hNdef
    set d3 := (c.filter (fun v => decide (3 ≤ (F2.neighborSet v).ncard))).length with hd3def
    set m := Nat.log 2 (r + 1) with hm
    have hN' : N ≤ 2 * s := by omega
    have hm' : Nat.log 2 r ≤ m := Nat.log_mono_right (by omega)
    have hr1 : r + 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hm2 : m + 1 ≤ 2 ^ m := m.lt_two_pow_self
    have hprod : (r + 1) * (m + 1) < 2 ^ (2 * m + 1) := by
      calc (r + 1) * (m + 1) ≤ (r + 1) * 2 ^ m := Nat.mul_le_mul_left _ hm2
        _ < 2 ^ (m + 1) * 2 ^ m := Nat.mul_lt_mul_of_pos_right hr1 (by positivity)
        _ = 2 ^ (2 * m + 1) := by rw [← pow_add]; ring_nf
    have h2s : 2 * s < 2 ^ (2 * m + 8) := by
      have e : 2 ^ (2 * m + 8) = 128 * 2 ^ (2 * m + 1) := by
        rw [show 2 * m + 8 = 7 + (2 * m + 1) by ring, pow_add]
        norm_num
      have e' : 2 * s = 128 * ((r + 1) * (m + 1)) := by
        simp only [hs, sFun, hm]
        ring
      rw [e, e']
      omega
    have hlog2s : Nat.log 2 (2 * s) < 2 * m + 8 := Nat.log_lt_of_lt_pow (by omega) h2s
    have hlogN : Nat.log 2 N ≤ Nat.log 2 (2 * s) := Nat.log_mono_right hN'
    have hP : 64 * r * (Nat.log 2 r + 1) ≤ 64 * r * (m + 1) := Nat.mul_le_mul_left _ (by omega)
    have hS : s = 64 * r * (m + 1) + 64 * (m + 1) := by
      simp only [hs, sFun, hm]
      ring
    have harith : ((sFun 64 r : ℕ) : ℤ) ≤ (s : ℤ) - (d3 : ℤ) := by
      simp only [sFun]
      omega
    obtain ⟨c', hc', hd'⟩ := ih (delV F2 c.toFinset)
      (subcubic_mono _ F (fun x y h => hle h.1) hF) (harith.trans hdel)
    have hav : ∀ k, ∀ v ∈ c' k, v ∉ c := fun k v hv hvc =>
      (isCycL_delV F2 _ _ (hc' k)).2 v hv (List.mem_toFinset.mpr hvc)
    refine ⟨(Fin.cons c c' : Fin (r + 1) → List V), ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using isCycL_mono F2 F hle c hc
      | succ j =>
        simp only [Fin.cons_succ]
        exact isCycL_mono F2 F hle _ (isCycL_delV F2 _ _ (hc' j)).1
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j' =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          intro v hv1 hv2
          exact hav j' v hv2 hv1
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          intro v hv1 hv2
          exact hav i' v hv1 hv2
        | succ j' =>
          simp only [Fin.cons_succ]
          exact hd' i' j' (fun h => hij (by rw [h]))

end epsub

/-- Erdős–Pósa for subcubic graphs. -/
theorem ep_subcubic : ∃ A : ℕ, EPProp A :=
  ⟨64, fun _ _ F r hF h => epsub.ep_main r F hF h⟩

/-! ## Group 6: packings -/

namespace pack

theorem cycDel (G : SimpleGraph V) (Z : Finset V) (c : List V) (h : IsCycL G c)
    (hZ : ∀ v ∈ c, v ∉ Z) : IsCycL (delV G Z) c := by
  obtain ⟨h3, hnd, hch, a, b, ha, hb, hab⟩ := h
  refine ⟨h3, hnd, hch.imp_of_mem_imp (fun x y hx hy hxy => ⟨hxy, hZ x hx, hZ y hy⟩),
    a, b, ha, hb, hab, hZ b (List.mem_of_getLast? hb), hZ a (List.mem_of_mem_head? ha)⟩

theorem cycOfDel (G : SimpleGraph V) (Z : Finset V) (cl : List V) (h : IsCycL (delV G Z) cl) :
    IsCycL G cl ∧ ∀ v ∈ cl, v ∉ Z := by
  obtain ⟨h3, hnd, hch, a, b, ha, hb, hab⟩ := h
  refine ⟨⟨h3, hnd, hch.imp (fun x y hxy => hxy.1), a, b, ha, hb, hab.1⟩, ?_⟩
  intro v hv hvZ
  have hlen : 2 ≤ cl.length := by omega
  -- v has a neighbour in c (along the chain or the closing edge)
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  by_cases hk1 : k + 1 < cl.length
  · exact (List.isChain_iff_getElem.mp hch k hk1).2.1 hvZ
  · have hkl : k = cl.length - 1 := by omega
    have : cl.getLast? = some (cl[k]) := by
      rw [List.getLast?_eq_getElem?]; subst hkl; simp
    rw [this] at hb; cases hb
    exact hab.2.1 hvZ

theorem pack_list (G : SimpleGraph V) (ls : List ℕ) (hp : Pack G ls) :
    ∃ cs : List (List V), List.Forall₂ (fun a c => a ≤ c.length) ls cs ∧
      (∀ c ∈ cs, IsCycL G c) ∧ cs.Pairwise List.Disjoint := by
  induction ls generalizing G with
  | nil => exact ⟨[], List.Forall₂.nil, by simp, List.Pairwise.nil⟩
  | cons a ls ih =>
    obtain ⟨c, hc, hl, hp⟩ := hp
    obtain ⟨cs, hf, hcy, hpw⟩ := ih _ hp
    refine ⟨c :: cs, List.Forall₂.cons hl hf, ?_, ?_⟩
    · intro c' hc'
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact hc
      · exact (cycOfDel G _ c' (hcy c' hc')).1
    · refine List.pairwise_cons.mpr ⟨?_, hpw⟩
      intro c' hc' x hx hx'
      exact (cycOfDel G _ c' (hcy c' hc')).2 x hx' (List.mem_toFinset.mpr hx)

/-- The interval `p[m..n]` of a path-like chain is connected. -/
theorem conn_interval (G : SimpleGraph V) (p : List V) (hp : p.IsChain G.Adj) (m : ℕ) :
    ∀ n, m ≤ n → n < p.length →
      (G.induce {x | ∃ k, ∃ hk : k < p.length, p[k] = x ∧ m ≤ k ∧ k ≤ n}).Connected := by
  intro n hmn
  induction n, hmn using Nat.le_induction with
  | base =>
    intro hm
    have hset : {x | ∃ k, ∃ hk : k < p.length, p[k] = x ∧ m ≤ k ∧ k ≤ m} = ({p[m]} : Set V) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, hk, rfl, h1, h2⟩
        have : k = m := by omega
        subst this; rfl
      · rintro rfl; exact ⟨m, hm, rfl, le_refl _, le_refl _⟩
    rw [hset]
    haveI : Nonempty ({p[m]} : Set V) := ⟨⟨p[m], rfl⟩⟩
    refine SimpleGraph.Connected.mk ?_
    intro x y
    have : x = y := Subtype.ext (x.2.trans y.2.symm)
    subst this; rfl
  | succ n hmn ih =>
    intro hn
    have hset : {x | ∃ k, ∃ hk : k < p.length, p[k] = x ∧ m ≤ k ∧ k ≤ n + 1} =
        {x | ∃ k, ∃ hk : k < p.length, p[k] = x ∧ m ≤ k ∧ k ≤ n} ∪ ({p[n+1]} : Set V) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, hk, rfl, h1, h2⟩
        by_cases hkn : k ≤ n
        · exact Or.inl ⟨k, hk, rfl, h1, hkn⟩
        · right
          have : k = n + 1 := by omega
          subst this; rfl
      · rintro (⟨k, hk, rfl, h1, h2⟩ | rfl)
        · exact ⟨k, hk, rfl, h1, by omega⟩
        · exact ⟨n + 1, hn, rfl, by omega, le_refl _⟩
    rw [hset]
    have hsing : (G.induce ({p[n+1]} : Set V)).Preconnected := by
      intro x y
      have : x = y := Subtype.ext (x.2.trans y.2.symm)
      subst this; rfl
    exact SimpleGraph.connected_induce_union (ih (by omega)).preconnected hsing
      (v := p[n]) (w := p[n+1]) ⟨n, by omega, rfl, hmn, le_refl _⟩ rfl
      (List.isChain_iff_getElem.mp hp n hn)

end pack

namespace pack

/-- Branch set of vertex `⟨i, j⟩` of `cycUnion r ℓ`: the single vertex `c_i[j]`, or the tail
`c_i[j..]` when `j = ℓ i - 1`. -/
def br (r : ℕ) (ℓ : Fin r → ℕ) (c : Fin r → List V) (x : Σ i : Fin r, Fin (ℓ i)) : Set V :=
  {v | ∃ k, ∃ hk : k < (c x.1).length, (c x.1)[k] = v ∧ x.2.val ≤ k ∧
    k ≤ (if x.2.val + 1 < ℓ x.1 then x.2.val else (c x.1).length - 1)}

theorem mem_br (r : ℕ) (ℓ : Fin r → ℕ) (c : Fin r → List V) (i : Fin r) (j : Fin (ℓ i))
    (v : V) : v ∈ br r ℓ c ⟨i, j⟩ ↔ ∃ k, ∃ hk : k < (c i).length, (c i)[k] = v ∧ j.val ≤ k ∧
      k ≤ (if j.val + 1 < ℓ i then j.val else (c i).length - 1) := Iff.rfl

theorem br_adj (G : SimpleGraph V) (r : ℕ) (ℓ : Fin r → ℕ)
    (c : Fin r → List V) (hc : ∀ i, IsCycL G (c i)) (hlen : ∀ i, ℓ i ≤ (c i).length)
    (i : Fin r) (j j' : Fin (ℓ i)) (h : (j.val + 1) % ℓ i = j'.val) :
    ∃ a ∈ br r ℓ c ⟨i, j⟩, ∃ b ∈ br r ℓ c ⟨i, j'⟩, G.Adj a b := by
  have hl := hlen i
  have hj2 := j.2
  have hj2' := j'.2
  obtain ⟨h3c, hnd, hch, a, b, ha, hb, hab⟩ := hc i
  by_cases hj : j.val + 1 < ℓ i
  · rw [Nat.mod_eq_of_lt hj] at h
    refine ⟨(c i)[j.val], (mem_br r ℓ c i j _).2 ⟨j.val, by omega, rfl, le_refl _, by simp [hj]⟩,
      (c i)[j.val + 1], (mem_br r ℓ c i j' _).2
        ⟨j.val + 1, by omega, rfl, by omega, by split_ifs <;> omega⟩,
      List.isChain_iff_getElem.mp hch _ (by omega)⟩
  · have hjv : j.val + 1 = ℓ i := by omega
    rw [hjv, Nat.mod_self] at h
    have hb' : (c i)[(c i).length - 1]'(by omega) = b := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hb
      exact Option.some.inj hb
    have ha' : (c i)[0]'(by omega) = a := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ha
      exact Option.some.inj ha
    refine ⟨b, (mem_br r ℓ c i j _).2 ⟨(c i).length - 1, by omega, hb', by omega, by simp [hj]⟩,
      a, (mem_br r ℓ c i j' _).2 ⟨0, by omega, ha', by omega, by split_ifs <;> omega⟩, hab⟩

end pack


theorem pack_of_cycles (G : SimpleGraph V) (ls : List ℕ) (c : Fin ls.length → List V)
    (hc : ∀ i, IsCycL G (c i)) (hlen : ∀ i, ls.get i ≤ (c i).length)
    (hd : ∀ i j, i ≠ j → List.Disjoint (c i) (c j)) : Pack G ls := by
  induction ls generalizing G with
  | nil => trivial
  | cons a ls ih =>
    refine ⟨c 0, hc 0, hlen 0, ?_⟩
    refine ih (delV G (c 0).toFinset) (fun i => c i.succ) ?_ ?_ ?_
    · intro i
      apply pack.cycDel _ _ _ (hc i.succ)
      intro v hv hv0
      exact hd i.succ 0 (Fin.succ_ne_zero i) hv (List.mem_toFinset.mp hv0)
    · intro i; exact hlen i.succ
    · intro i j hij; exact hd _ _ (fun h => hij (Fin.succ_injective _ h))

theorem pack_family (G : SimpleGraph V) (r : ℕ) (ℓ : Fin r → ℕ) (ls : List ℕ)
    (hperm : ls.Perm (List.ofFn ℓ)) (hp : Pack G ls) :
    ∃ c : Fin r → List V, (∀ i, IsCycL G (c i)) ∧ (∀ i, ℓ i ≤ (c i).length) ∧
      ∀ i j, i ≠ j → List.Disjoint (c i) (c j) := by
  obtain ⟨cs, hf, hcy, hpw⟩ := pack.pack_list G ls hp
  obtain ⟨w, hw, hwp⟩ := List.perm_comp_forall₂ hperm.symm hf
  have hlenw : w.length = r := by rw [← hw.length_eq, List.length_ofFn]
  have hpw' : w.Pairwise List.Disjoint := hwp.symm.pairwise hpw (fun h => h.symm)
  refine ⟨fun i => w[i.val]'(by omega), ?_, ?_, ?_⟩
  · intro i; exact hcy _ (hwp.subset (List.getElem_mem _))
  · intro i
    have := (List.forall₂_iff_get.mp hw).2 i.val (by simp) (by omega)
    simpa using this
  · intro i j hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact List.pairwise_iff_getElem.mp hpw' _ _ _ _ h
    · exact (List.pairwise_iff_getElem.mp hpw' _ _ _ _ h).symm

/-- Disjoint long cycles give a `cycUnion` minor (contract arcs of each cycle). -/
theorem cycles_minor (G : SimpleGraph V) (r : ℕ) (ℓ : Fin r → ℕ) (h3 : ∀ i, 3 ≤ ℓ i)
    (c : Fin r → List V) (hc : ∀ i, IsCycL G (c i)) (hlen : ∀ i, ℓ i ≤ (c i).length)
    (hd : ∀ i j, i ≠ j → List.Disjoint (c i) (c j)) :
    OMA.S_arxiv_2402_17255.IsMinor (OMA.S_arxiv_2402_17255.cycUnion r ℓ) G := by
  refine ⟨pack.br r ℓ c, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, j⟩
    have := hlen i
    have := j.2
    exact ⟨(c i)[j.val], (pack.mem_br r ℓ c i j _).2
      ⟨j.val, by omega, rfl, le_refl _, by split_ifs <;> omega⟩⟩
  · rintro ⟨i, j⟩
    have := hlen i
    have := j.2
    have hcon := pack.conn_interval G (c i) (hc i).2.2.1 j.val
      (if j.val + 1 < ℓ i then j.val else (c i).length - 1) (by split_ifs <;> omega)
      (by split_ifs <;> omega)
    exact hcon
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hne
    rw [Set.disjoint_left]
    intro v hv hv'
    obtain ⟨k, hk, rfl, h1, h2⟩ := (pack.mem_br r ℓ c i j _).1 hv
    obtain ⟨k', hk', heq, h1', h2'⟩ := (pack.mem_br r ℓ c i' j' _).1 hv'
    by_cases hii : i = i'
    · subst hii
      have hkk : k' = k := ((hc i).2.1.getElem_inj_iff).mp heq
      subst hkk
      have hjj : j ≠ j' := fun h => hne (by rw [h])
      have := Fin.val_ne_of_ne hjj
      have := hlen i
      have := j.2
      have := j'.2
      split_ifs at h2 h2' <;> omega
    · exact hd i i' hii (List.getElem_mem hk) (heq ▸ List.getElem_mem hk')
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hadj
    rw [OMA.S_arxiv_2402_17255.cycUnion, SimpleGraph.fromRel_adj] at hadj
    obtain ⟨-, hR | hR⟩ := hadj
    · obtain ⟨hii, hjj⟩ := hR
      simp only at hii hjj
      subst hii
      exact pack.br_adj G r ℓ c hc hlen i j j' hjj
    · obtain ⟨hii, hjj⟩ := hR
      simp only at hii hjj
      subst hii
      obtain ⟨a, ha, b, hb, hab⟩ := pack.br_adj G r ℓ c hc hlen _ j' j hjj
      exact ⟨b, hb, a, ha, hab.symm⟩

/-! ## Group 7: main induction (Prop. 5.3) -/

namespace mainclaim

theorem bramble_filter' (G : SimpleGraph V) (B : Finset (Finset V)) (hB : IsBramble G B)
    (P : Finset V → Prop) [DecidablePred P] : IsBramble G (B.filter P) := by
  convert bramble_filter G B hB P

end mainclaim

theorem main_claim (A : ℕ) (hA : EPProp A) (G : SimpleGraph V) (ls : List ℕ)
    (hs : ls.Pairwise (· ≥ ·)) (h3 : ∀ a ∈ ls, 3 ≤ a) (B : Finset (Finset V))
    (hB : IsBramble G B) (hord : OrderGE B (thr A ls)) : Pack G ls := by
  induction ls generalizing G B with
  | nil => exact trivial
  | cons a ls ih =>
    rw [List.pairwise_cons] at hs
    obtain ⟨hsa, hsl⟩ := hs
    have ha3 : 3 ≤ a := h3 a (List.mem_cons_self ..)
    have h3l : ∀ b ∈ ls, 3 ≤ b := fun b hb => h3 b (List.mem_cons_of_mem _ hb)
    have hord' : OrderGE B (a + a / 2 + 4 * sFun A (ls.length + 1) + 8 + thr A ls) := by
      simpa only [thr] using hord
    set s := sFun A (ls.length + 1) with hs_def
    obtain ⟨P, P1, P2, hP, hP1, hP2, hd01, hd02, hd12, hadj1, hadj2, hPlen, hB1, hB2, hB3⟩ :=
      find_config G B hB a (s + 2) (a / 2 + 2 + thr A ls) ha3 (by omega)
        (orderGE_mono B B _ _ (subset_refl _) (by omega) hord')
    have hbrP : IsBramble (delV G P.toFinset) (B.filter (fun X => Disjoint X P.toFinset)) :=
      bramble_delV G _ (mainclaim.bramble_filter' G B hB _) P.toFinset
        (fun X hX => (Finset.mem_filter.1 hX).2)
    obtain ⟨Q, hQ, hQd⟩ := bramble_link (delV G P.toFinset) _ hbrP P1.toFinset P2.toFinset
      (s + 2) hB1 hB2
    have hP1P : Disjoint P1.toFinset P.toFinset := by
      rw [Finset.disjoint_left]
      intro v hv1 hv
      exact hd01 (List.mem_toFinset.1 hv) (List.mem_toFinset.1 hv1)
    have hQG : ∀ i, IsABPath G P1.toFinset P2.toFinset (Q i) ∧ ∀ v ∈ Q i, v ∉ P.toFinset :=
      fun i => isABPath_delV G P.toFinset _ _ (Q i) hP1P (hQ i)
    by_cases hcase : ∃ i, (Q i).length ≤ a / 2 - 2 + 2
    · -- Case 1: a short connecting path closes a long cycle
      obtain ⟨i, hi⟩ := hcase
      have hQP : List.Disjoint (Q i) P := by
        intro v hv hvP
        exact (hQG i).2 v hv (List.mem_toFinset.2 hvP)
      obtain ⟨O, hO, hOlen, hOsub⟩ :=
        case1_cycle G P P1 P2 (Q i) hP hP1 hP2 hd01 hd02 hd12 hadj1 hadj2 (hQG i).1 hQP
      set B4 := (B.filter (fun X => Disjoint X P.toFinset ∧ Disjoint X P1.toFinset ∧
        Disjoint X P2.toFinset)).filter (fun X => Disjoint X (Q i).toFinset) with hB4
      have hB4ord : OrderGE B4 (thr A ls) := by
        have h1 := orderGE_avoid _ _ hB3 (Q i).toFinset
        have h2 : (Q i).toFinset.card ≤ (Q i).length := List.toFinset_card_le _
        exact orderGE_mono B4 B4 _ _ (subset_refl _) (by omega) h1
      have hB4br : IsBramble (delV G O.toFinset) B4 := by
        refine bramble_delV G _
          (mainclaim.bramble_filter' G _ (mainclaim.bramble_filter' G B hB _) _) O.toFinset ?_
        intro X hX
        rw [Finset.mem_filter, Finset.mem_filter] at hX
        obtain ⟨⟨-, hX0, hX1, hX2⟩, hXQ⟩ := hX
        rw [Finset.disjoint_left]
        intro v hvX hvO
        rcases hOsub v (List.mem_toFinset.1 hvO) with h | h | h | h
        · exact Finset.disjoint_left.1 hX0 hvX (List.mem_toFinset.2 h)
        · exact Finset.disjoint_left.1 hX1 hvX (List.mem_toFinset.2 h)
        · exact Finset.disjoint_left.1 hX2 hvX (List.mem_toFinset.2 h)
        · exact Finset.disjoint_left.1 hXQ hvX (List.mem_toFinset.2 h)
      exact ⟨O, hO, by omega, ih (delV G O.toFinset) hsl h3l B4 hB4br hB4ord⟩
    · -- Case 2: many long disjoint connecting paths; use Erdős–Pósa
      push_neg at hcase
      obtain ⟨F, hFG, hFsub, hFex, hFcyc⟩ :=
        case2_graph G P1 P2 hP1 hP2 hd12 (s + 2) (a / 2 - 2) Q (fun i => (hQG i).1)
          (fun i => by have := hcase i; omega) hQd
      have hex : ((sFun A (ls.length + 1) : ℕ) : ℤ) ≤ excess F := by
        rw [← hs_def]; push_cast at hFex; linarith
      obtain ⟨c, hc, hcd⟩ := hA V F (ls.length + 1) hFsub hex
      have hlong : ∀ i, a ≤ (c i).length := by
        intro i
        have := hFcyc (c i) (hc i)
        omega
      refine pack_of_cycles G (a :: ls) c (fun i => isCycL_mono F G hFG _ (hc i)) ?_ hcd
      intro i
      have hmem := List.get_mem (a :: ls) i
      have hle : (a :: ls).get i ≤ a := by
        rcases List.mem_cons.1 hmem with h | h
        · omega
        · exact hsa _ h
      exact le_trans hle (hlong i)

/-! ## Group 8: treewidth duality (Bellenbaum–Diestel), hard direction -/

namespace tdshift

theorem conn_chain (G : SimpleGraph V) : ∀ (a : V) (l : List V), (a :: l).IsChain G.Adj →
    (G.induce {v | v ∈ a :: l}).Connected
  | a, [], _ => by
      have : {v | v ∈ [a]} = ({a} : Set V) := by ext; simp
      rw [this, SimpleGraph.induce_singleton_eq_top]
      haveI : Nonempty ↥({a} : Set V) := ⟨⟨a, rfl⟩⟩
      exact ⟨SimpleGraph.preconnected_top⟩
  | a, b :: l, h => by
      rw [List.isChain_cons_cons] at h
      have h1 := conn_chain G b l h.2
      have : {v | v ∈ a :: b :: l} = ({a, b} : Set V) ∪ {v | v ∈ b :: l} := by
        ext v
        simp only [List.mem_cons, Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        tauto
      rw [this]
      exact SimpleGraph.induce_union_connected
        (SimpleGraph.induce_pair_connected_of_adj h.1).preconnected h1.preconnected ⟨b, by simp⟩

theorem conn_of_path (G : SimpleGraph V) (p : List V) (hp : IsPathL G p) :
    IsConn G p.toFinset := by
  obtain ⟨hne, -, hch⟩ := hp
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  unfold IsConn
  rw [List.coe_toFinset]
  exact conn_chain G a l hch

theorem reach_of_sub {ι : Type} (T : SimpleGraph ι) {S M : Set ι} (hSM : S ⊆ M)
    (hS : (T.induce S).Connected) {x y : ι} (hx : x ∈ S) (hy : y ∈ S) (hxM : x ∈ M)
    (hyM : y ∈ M) : (T.induce M).Reachable ⟨x, hxM⟩ ⟨y, hyM⟩ :=
  (hS.preconnected ⟨x, hx⟩ ⟨y, hy⟩).map (T.induceHomOfLE hSM).toHom

end tdshift

/-- In a tree, the vertex set of the path between `a` and `c`: connected, and inside every
connected set containing `a` and `c`. -/
theorem tree_path_set {ι : Type} (T : SimpleGraph ι) (hT : T.IsTree) (a c : ι) :
    ∃ Pth : Set ι, a ∈ Pth ∧ c ∈ Pth ∧ (T.induce Pth).Connected ∧
      ∀ S : Set ι, a ∈ S → c ∈ S → (T.induce S).Connected → Pth ⊆ S := by
  obtain ⟨p, hp, huniq⟩ := hT.existsUnique_path a c
  refine ⟨{v | v ∈ p.support}, p.start_mem_support, p.end_mem_support,
    p.connected_induce_support, ?_⟩
  intro S haS hcS hS
  obtain ⟨w⟩ := hS.preconnected ⟨a, haS⟩ ⟨c, hcS⟩
  let w' : T.Walk a c := w.map (SimpleGraph.Embedding.induce S).toHom
  have hw' : ∀ v ∈ w'.support, v ∈ S := by
    intro v hv
    have hsupp : w'.support = w.support.map (SimpleGraph.Embedding.induce S).toHom :=
      SimpleGraph.Walk.support_map _ _
    rw [hsupp, List.mem_map] at hv
    obtain ⟨u, _, rfl⟩ := hv
    exact u.2
  have hq := (w'.toPath).2
  have heq : (w'.toPath : T.Walk a c) = p := huniq _ hq
  intro v hv
  apply hw'
  apply w'.support_toPath_subset_support
  rw [heq]
  exact hv

/-- The nodes whose bags meet a connected set form a subtree. -/
theorem td_meet_conn {ι : Type} (G : SimpleGraph V) (U : Finset V) (T : SimpleGraph ι)
    (bag : ι → Finset V) (hT : IsTD G U T bag) (b : Finset V) (hb : IsConn G b) (hbU : b ⊆ U) :
    (T.induce {t | ¬ Disjoint b (bag t)}).Connected := by
  obtain ⟨hTree, hsub, hcov, hedge, hconn⟩ := hT
  have hsubM : ∀ v ∈ b, {t | v ∈ bag t} ⊆ {t | ¬ Disjoint b (bag t)} := by
    intro v hv t ht
    exact Finset.not_disjoint_iff.mpr ⟨v, hv, ht⟩
  obtain ⟨⟨v0, hv0⟩⟩ := hb.nonempty
  obtain ⟨t0, ht0⟩ := hcov v0 (hbU hv0)
  have ht0M : t0 ∈ {t | ¬ Disjoint b (bag t)} := hsubM v0 hv0 ht0
  have reach : ∀ v ∈ b, ∀ t1 t2, v ∈ bag t1 → v ∈ bag t2 → ∀ h1 h2,
      (T.induce {t | ¬ Disjoint b (bag t)}).Reachable ⟨t1, h1⟩ ⟨t2, h2⟩ := by
    intro v hv t1 t2 h1' h2' h1 h2
    exact tdshift.reach_of_sub T (hsubM v hv) (hconn v (hbU hv)) h1' h2' h1 h2
  let Q : ↥(b : Set V) → Prop := fun u => ∀ t (htM : t ∈ {t | ¬ Disjoint b (bag t)}),
    u.1 ∈ bag t → (T.induce {t | ¬ Disjoint b (bag t)}).Reachable ⟨t0, ht0M⟩ ⟨t, htM⟩
  have hQ0 : Q ⟨v0, hv0⟩ := fun t htM ht => reach v0 hv0 t0 t ht0 ht _ _
  have hstep : ∀ u w : (b : Set V), (G.induce (b : Set V)).Adj u w → Q u → Q w := by
    intro u w huw hu t htM ht
    obtain ⟨t', hut', hwt'⟩ := hedge u.1 (hbU u.2) w.1 (hbU w.2) huw
    exact (hu t' (hsubM _ w.2 hwt') hut').trans (reach w.1 w.2 t' t hwt' ht _ _)
  have hwalk : ∀ u w : (b : Set V), (G.induce (b : Set V)).Walk u w → Q u → Q w := by
    intro u w p
    induction p with
    | nil => exact id
    | cons h p ih => exact fun hu => ih (hstep _ _ h hu)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨t0, ht0M⟩, ?_⟩
  rintro ⟨t, htM⟩
  obtain ⟨z, hzb, hzt⟩ := Finset.not_disjoint_iff.mp htM
  obtain ⟨p⟩ := hb.preconnected ⟨v0, hv0⟩ ⟨z, hzb⟩
  exact hwalk _ _ p hQ0 t htM hzt

/-- Bellenbaum–Diestel Lemma 2: shifting a decomposition along disjoint paths. -/
theorem td_shift {ι : Type} (G : SimpleGraph V) (T : SimpleGraph ι) (bag : ι → Finset V)
    (hT : IsTD G Finset.univ T bag) (H X : Finset V) (hXH : X ⊆ H) (s : ι)
    (hs : bag s ∩ H ⊆ X) (path : V → List V)
    (hp : ∀ x ∈ X, IsPathL G (path x) ∧ (path x).head? = some x ∧
      (∃ y ∈ bag s, (path x).getLast? = some y) ∧ ∀ y ∈ (path x).tail, y ∉ H)
    (hdisj : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → List.Disjoint (path x) (path y)) :
    ∃ bag' : ι → Finset V, IsTD G H T bag' ∧ bag' s = X ∧
      (∀ t, (bag' t).card ≤ (bag t).card) ∧ (∀ t, bag' t \ X ⊆ bag t) ∧
      ∀ b : Finset V, IsConn G b → ¬ Disjoint b (bag s) →
        ∀ t, ¬ Disjoint b (bag' t) → ¬ Disjoint b (bag t) := by
  have hT' := hT
  obtain ⟨hTree, hsub, hcov, hedge, hconn⟩ := hT
  choose tx htx using fun x : V => hcov x (Finset.mem_univ x)
  choose Pth hPa hPc hPconn hPmin using fun a : ι => tree_path_set T hTree a s
  have key : ∀ b : Finset V, IsConn G b → ¬ Disjoint b (bag s) → ∀ v ∈ b, ∀ t ∈ Pth (tx v),
      ¬ Disjoint b (bag t) := by
    intro b hb hbs v hv t ht
    have hM := td_meet_conn G Finset.univ T bag hT' b hb (Finset.subset_univ _)
    have hsub' : Pth (tx v) ⊆ {t | ¬ Disjoint b (bag t)} :=
      hPmin (tx v) _ (Finset.not_disjoint_iff.mpr ⟨v, hv, htx v⟩) hbs hM
    exact hsub' ht
  refine ⟨fun t => bag t ∩ H ∪ X.filter (fun x => t ∈ Pth (tx x)), ⟨hTree, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · intro t v hv
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter] at hv
    rcases hv with h | h
    · exact h.2
    · exact hXH h.1
  · intro v hv
    obtain ⟨t, ht⟩ := hcov v (Finset.mem_univ v)
    exact ⟨t, Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ht, hv⟩)⟩
  · intro u hu v hv huv
    obtain ⟨t, h1, h2⟩ := hedge u (Finset.mem_univ u) v (Finset.mem_univ v) huv
    exact ⟨t, Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h1, hu⟩),
      Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h2, hv⟩)⟩
  · intro v hv
    by_cases hvX : v ∈ X
    · have hset : {t | v ∈ bag t ∩ H ∪ X.filter (fun x => t ∈ Pth (tx x))} =
          {t | v ∈ bag t} ∪ Pth (tx v) := by
        ext t
        simp [hv, hvX]
      rw [hset]
      exact SimpleGraph.induce_union_connected (hconn v (Finset.mem_univ v)).preconnected
        (hPconn (tx v)).preconnected ⟨tx v, htx v, hPa (tx v)⟩
    · have hset : {t | v ∈ bag t ∩ H ∪ X.filter (fun x => t ∈ Pth (tx x))} =
          {t | v ∈ bag t} := by
        ext t
        simp [hv, hvX]
      rw [hset]
      exact hconn v (Finset.mem_univ v)
  · ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro (h | h)
      · exact hs (Finset.mem_inter.mpr h)
      · exact h.1
    · intro h
      exact Or.inr ⟨h, hPc (tx x)⟩
  · intro t
    show (bag t ∩ H ∪ X.filter (fun x => t ∈ Pth (tx x))).card ≤ (bag t).card
    have h1 : bag t ∩ H ∪ X.filter (fun x => t ∈ Pth (tx x)) ⊆
        bag t ∩ H ∪ (X.filter (fun x => t ∈ Pth (tx x))).filter (fun x => x ∉ bag t) := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter] at hx ⊢
      by_cases hxt : x ∈ bag t
      · rcases hx with h | h
        · exact Or.inl h
        · exact Or.inl ⟨hxt, hXH h.1⟩
      · rcases hx with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, hxt⟩
    have hex : ∀ x ∈ (X.filter (fun x => t ∈ Pth (tx x))).filter (fun x => x ∉ bag t),
        ∃ y, y ∈ path x ∧ y ∈ bag t := by
      intro x hx
      simp only [Finset.mem_filter] at hx
      have hpc := tdshift.conn_of_path G (path x) (hp x hx.1.1).1
      obtain ⟨y, hy, hys⟩ := (hp x hx.1.1).2.2.1
      have hbs : ¬ Disjoint (path x).toFinset (bag s) :=
        Finset.not_disjoint_iff.mpr ⟨y, List.mem_toFinset.mpr (List.mem_of_getLast? hys), hy⟩
      have hxmem : x ∈ (path x).toFinset :=
        List.mem_toFinset.mpr (List.mem_of_head? (hp x hx.1.1).2.1)
      obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp (key _ hpc hbs x hxmem t hx.1.2)
      exact ⟨z, List.mem_toFinset.mp hz1, hz2⟩
    let g : V → V := fun x => if h : ∃ y, y ∈ path x ∧ y ∈ bag t then h.choose else x
    have hg : ∀ x ∈ (X.filter (fun x => t ∈ Pth (tx x))).filter (fun x => x ∉ bag t),
        g x ∈ path x ∧ g x ∈ bag t := by
      intro x hx
      have hh := hex x hx
      simp only [g, dif_pos hh]
      exact hh.choose_spec
    have hgmaps : Set.MapsTo g
        ((X.filter (fun x => t ∈ Pth (tx x))).filter (fun x => x ∉ bag t) : Finset V)
        (bag t \ H : Finset V) := by
      intro x hx
      have hxF : x ∈ (X.filter (fun x => t ∈ Pth (tx x))).filter (fun x => x ∉ bag t) := hx
      obtain ⟨hgp, hgt⟩ := hg x hxF
      simp only [Finset.mem_filter] at hxF
      refine Finset.mem_sdiff.mpr ⟨hgt, ?_⟩
      obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.mp (hp x hxF.1.1).2.1
      rw [htl] at hgp
      rcases List.mem_cons.mp hgp with h | h
      · rw [h] at hgt
        exact absurd hgt hxF.2
      · apply (hp x hxF.1.1).2.2.2
        rw [htl]
        exact h
    have hginj : Set.InjOn g
        ((X.filter (fun x => t ∈ Pth (tx x))).filter (fun x => x ∉ bag t) : Finset V) := by
      intro x hx y hy hxy
      by_contra hne
      have hx' : x ∈ (X.filter (fun x => t ∈ Pth (tx x))).filter (fun x => x ∉ bag t) := hx
      have hy' : y ∈ (X.filter (fun x => t ∈ Pth (tx x))).filter (fun x => x ∉ bag t) := hy
      have h1 := (hg x hx').1
      have h2 := (hg y hy').1
      simp only [Finset.mem_filter] at hx' hy'
      rw [hxy] at h1
      exact hdisj x hx'.1.1 y hy'.1.1 hne h1 h2
    have hcard := Finset.card_le_card_of_injOn g hgmaps hginj
    calc (bag t ∩ H ∪ X.filter (fun x => t ∈ Pth (tx x))).card
        ≤ (bag t ∩ H ∪ (X.filter (fun x => t ∈ Pth (tx x))).filter (fun x => x ∉ bag t)).card :=
          Finset.card_le_card h1
      _ ≤ (bag t ∩ H).card + ((X.filter (fun x => t ∈ Pth (tx x))).filter
            (fun x => x ∉ bag t)).card := Finset.card_union_le _ _
      _ ≤ (bag t ∩ H).card + (bag t \ H).card := by omega
      _ = (bag t).card := Finset.card_inter_add_card_sdiff _ _
  · intro t v hv
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_filter] at hv
    rcases hv with ⟨h | h, h'⟩
    · exact h.1
    · exact absurd h.1 h'
  · intro b hb hbs t hbt
    obtain ⟨z, hzb, hz⟩ := Finset.not_disjoint_iff.mp hbt
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter] at hz
    rcases hz with h | h
    · exact Finset.not_disjoint_iff.mpr ⟨z, hzb, h.1⟩
    · exact key b hb hbs z hzb t h.2

namespace tdglue

theorem reach_map {α β : Type} {G : SimpleGraph α} {H : SimpleGraph β} (f : α → β)
    (hf : ∀ x y, G.Adj x y → f x = f y ∨ H.Adj (f x) (f y)) {x y : α} (h : G.Reachable x y) :
    H.Reachable (f x) (f y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih =>
    rcases hf _ _ hadj with e | e
    · rw [e]; exact ih
    · exact e.reachable.trans ih

theorem conn_image {α β : Type} {H : SimpleGraph α} {G : SimpleGraph β} (f : H →g G) (S : Set α)
    (h : (H.induce S).Connected) : (G.induce (f '' S)).Connected := by
  refine h.map ⟨fun x => ⟨f x.1, x.1, x.2, rfl⟩, fun {x y} hxy => ?_⟩ ?_
  · simpa using f.map_rel (by simpa using hxy)
  · rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

variable {K : Type} {ι : K → Type}

def glue (T : ∀ k, SimpleGraph (ι k)) (s : ∀ k, ι k) : SimpleGraph (Option (Σ k, ι k)) where
  Adj x y := (∃ k, x = none ∧ y = some ⟨k, s k⟩) ∨ (∃ k, y = none ∧ x = some ⟨k, s k⟩) ∨
    ∃ k a b, x = some ⟨k, a⟩ ∧ y = some ⟨k, b⟩ ∧ (T k).Adj a b
  symm := ⟨fun x y h => by
    rcases h with ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, a, b, h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨k, h1, h2⟩)
    · exact Or.inl ⟨k, h1, h2⟩
    · exact Or.inr (Or.inr ⟨k, b, a, h2, h1, h3.symm⟩)⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, a, b, h1, h2, h3⟩
    · subst h1; simp at h2
    · subst h1; simp at h2
    · subst h1
      simp at h2
      subst h2
      exact (T k).loopless.irrefl _ h3⟩

def emb (T : ∀ k, SimpleGraph (ι k)) (s : ∀ k, ι k) (k : K) : T k →g glue T s where
  toFun a := some ⟨k, a⟩
  map_rel' {a b} h := Or.inr (Or.inr ⟨k, a, b, rfl, rfl, h⟩)

theorem glue_isTree (T : ∀ k, SimpleGraph (ι k)) (s : ∀ k, ι k) (hT : ∀ k, (T k).IsTree) :
    (glue T s).IsTree := by
  have hroot : ∀ x, (glue T s).Reachable none x := by
    rintro (_ | ⟨k, a⟩)
    · exact SimpleGraph.Reachable.refl _
    · have h1 : (glue T s).Adj none (some ⟨k, s k⟩) := Or.inl ⟨k, rfl, rfl⟩
      exact h1.reachable.trans (((hT k).connected (s k) a).map (emb T s k))
  refine ⟨⟨fun x y => (hroot x).symm.trans (hroot y)⟩, ?_⟩
  have key1 : ∀ k, ¬ ((glue T s).deleteEdges {s(none, some ⟨k, s k⟩)}).Reachable none
      (some ⟨k, s k⟩) := by
    intro k h
    have := reach_map (H := (⊥ : SimpleGraph Prop))
      (fun x => x.elim False (fun y => y.1 = k)) ?_ h
    · rw [SimpleGraph.reachable_bot] at this
      simp at this
    · rintro x y hxy
      rw [SimpleGraph.deleteEdges_adj] at hxy
      obtain ⟨hxy, hne⟩ := hxy
      left
      rcases hxy with ⟨l, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨l, a, b, rfl, rfl, -⟩
      · by_cases hl : l = k
        · subst hl; simp at hne
        · simp [hl]
      · by_cases hl : l = k
        · subst hl; simp at hne
        · simp [hl]
      · rfl
  have key3 : ∀ k a b, (T k).Adj a b → ¬ ((glue T s).deleteEdges
      {s(some ⟨k, a⟩, some ⟨k, b⟩)}).Reachable (some ⟨k, a⟩) (some ⟨k, b⟩) := by
    intro k a b hab h
    have := reach_map (H := (T k).deleteEdges {s(a, b)})
      (fun x => x.elim (s k) (fun y => if h : y.1 = k then cast (congrArg ι h) y.2 else s k)) ?_ h
    · have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp (hT k).IsAcyclic hab
      rw [SimpleGraph.isBridge_iff] at hb
      exact hb (by simpa using this)
    · rintro x y hxy
      rw [SimpleGraph.deleteEdges_adj] at hxy
      obtain ⟨hxy, hne⟩ := hxy
      rcases hxy with ⟨l, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨l, c, d, rfl, rfl, hcd⟩
      · left
        by_cases hl : l = k
        · subst hl; simp
        · simp [hl]
      · left
        by_cases hl : l = k
        · subst hl; simp
        · simp [hl]
      · by_cases hl : l = k
        · subst hl
          right
          simp only [Option.elim, dif_pos, cast_eq]
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨hcd, ?_⟩
          intro hm
          apply hne
          simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hm ⊢
          rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨rfl, rfl⟩
        · left; simp [hl]
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro v w hvw
  rcases hvw with ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | ⟨k, a, b, rfl, rfl, hab⟩
  · rw [SimpleGraph.isBridge_iff]; exact key1 k
  · rw [SimpleGraph.isBridge_iff, Sym2.eq_swap, SimpleGraph.reachable_comm]; exact key1 k
  · rw [SimpleGraph.isBridge_iff]; exact key3 k a b hab

def gbag (X : Finset V) (bag : ∀ k, ι k → Finset V) (x : Option (Σ k, ι k)) : Finset V :=
  x.elim X (fun y => bag y.1 y.2)

theorem glue_TD (G : SimpleGraph V) (X : Finset V) (C : K → Finset V)
    (hdisj : ∀ k l, k ≠ l → Disjoint (C k) (C l))
    (hcov : ∀ v, v ∉ X → ∃ k, v ∈ C k) (hcl : ∀ k, ∀ u ∈ C k, ∀ v, G.Adj u v → v ∈ C k ∨ v ∈ X)
    (T : ∀ k, SimpleGraph (ι k)) (bag : ∀ k, ι k → Finset V) (s : ∀ k, ι k)
    (hTD : ∀ k, IsTD G (X ∪ C k) (T k) (bag k)) (hs : ∀ k, bag k (s k) = X) :
    IsTD G Finset.univ (glue T s) (gbag X bag) := by
  refine ⟨glue_isTree T s (fun k => (hTD k).1), fun _ => Finset.subset_univ _, ?_, ?_, ?_⟩
  · intro v _
    by_cases hv : v ∈ X
    · exact ⟨none, hv⟩
    · obtain ⟨k, hk⟩ := hcov v hv
      obtain ⟨a, ha⟩ := (hTD k).2.2.1 v (Finset.mem_union_right _ hk)
      exact ⟨some ⟨k, a⟩, ha⟩
  · intro u _ v _ huv
    by_cases hu : u ∈ X
    · by_cases hv : v ∈ X
      · exact ⟨none, hu, hv⟩
      · obtain ⟨k, hk⟩ := hcov v hv
        have hu' : u ∈ X ∪ C k := by
          rcases hcl k v hk u huv.symm with h | h
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ h
        obtain ⟨a, ha1, ha2⟩ := (hTD k).2.2.2.1 u hu' v (Finset.mem_union_right _ hk) huv
        exact ⟨some ⟨k, a⟩, ha1, ha2⟩
    · obtain ⟨k, hk⟩ := hcov u hu
      have hv' : v ∈ X ∪ C k := by
        rcases hcl k u hk v huv with h | h
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ h
      obtain ⟨a, ha1, ha2⟩ := (hTD k).2.2.2.1 u (Finset.mem_union_right _ hk) v hv' huv
      exact ⟨some ⟨k, a⟩, ha1, ha2⟩
  · intro v _
    by_cases hv : v ∈ X
    · apply SimpleGraph.induce_connected_of_patches none (show v ∈ gbag X bag none from hv)
      rintro (_ | ⟨k, a⟩) ht
      · exact ⟨{none}, Set.singleton_subset_iff.mpr hv, rfl, rfl, SimpleGraph.Reachable.refl _⟩
      · have hsk : s k ∈ {a | v ∈ bag k a} := show v ∈ bag k (s k) by rw [hs k]; exact hv
        have hc : ((glue T s).induce ({none} ∪ (emb T s k) '' {a | v ∈ bag k a})).Connected := by
          refine SimpleGraph.connected_induce_union (v := none) (w := some ⟨k, s k⟩) ?_
            (conn_image (emb T s k) _ ((hTD k).2.2.2.2 v (Finset.mem_union_left _ hv))).preconnected
            rfl ⟨s k, hsk, rfl⟩ (Or.inl ⟨k, rfl, rfl⟩)
          rintro ⟨x, hx⟩ ⟨y, hy⟩
          rw [Set.mem_singleton_iff] at hx hy
          subst hx; subst hy
          exact SimpleGraph.Reachable.refl _
        refine ⟨{none} ∪ (emb T s k) '' {a | v ∈ bag k a}, ?_, Or.inl rfl, Or.inr ⟨a, ht, rfl⟩,
          hc.preconnected _ _⟩
        rintro t (ht' | ⟨b, hb, rfl⟩)
        · rw [Set.mem_singleton_iff] at ht'
          subst ht'
          exact hv
        · exact hb
    · obtain ⟨k, hk⟩ := hcov v hv
      have heq : {t | v ∈ gbag X bag t} = (emb T s k) '' {a | v ∈ bag k a} := by
        ext t
        constructor
        · intro h
          rcases t with _ | ⟨l, b⟩
          · exact absurd h hv
          · have h' : v ∈ bag l b := h
            have hvl : v ∈ C l := by
              rcases Finset.mem_union.mp ((hTD l).2.1 b h') with h1 | h1
              · exact absurd h1 hv
              · exact h1
            by_cases hlk : l = k
            · subst hlk
              exact ⟨b, h', rfl⟩
            · exact absurd hk (Finset.disjoint_left.mp (hdisj l k hlk) hvl)
        · rintro ⟨b', hb', rfl⟩
          exact hb'
      rw [heq]
      exact conn_image _ _ ((hTD k).2.2.2.2 v (Finset.mem_union_right _ hk))

theorem reach_delV_notin (G : SimpleGraph V) (X : Finset V) {v w : V} (hv : v ∉ X)
    (h : (delV G X).Reachable v w) : w ∉ X := by
  obtain ⟨p⟩ := h
  revert hv
  induction p with
  | nil => exact id
  | cons hadj _ ih => exact fun _ => ih hadj.2.2

end tdglue

/-- Gluing decompositions of `G[X ∪ C]` (each with a bag equal to `X`) over the components `C`
of `G - X`. -/
theorem td_glue (G : SimpleGraph V) (X : Finset V) (comps : Finset (Finset V))
    (hdisj : ∀ C ∈ comps, ∀ D ∈ comps, C ≠ D → Disjoint C D)
    (hX : ∀ C ∈ comps, Disjoint C X) (hcov : ∀ v, v ∉ X → ∃ C ∈ comps, v ∈ C)
    (hcl : ∀ C ∈ comps, ∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C ∨ v ∈ X)
    (Pr : Finset V → Prop) (hPX : Pr X)
    (h : ∀ C ∈ comps, ∃ (ι : Type) (T : SimpleGraph ι) (bag : ι → Finset V) (s : ι),
      IsTD G (X ∪ C) T bag ∧ bag s = X ∧ ∀ t, Pr (bag t)) :
    ∃ (ι : Type) (T : SimpleGraph ι) (bag : ι → Finset V),
      IsTD G Finset.univ T bag ∧ ∀ t, Pr (bag t) := by
  choose ι T bag s hTD hs hPr using h
  refine ⟨Option (Σ k : comps, ι k.1 k.2), tdglue.glue (fun k => T k.1 k.2) (fun k => s k.1 k.2),
    tdglue.gbag X (fun k => bag k.1 k.2), ?_, ?_⟩
  · exact tdglue.glue_TD G X (fun k => k.1)
      (fun k l hkl => hdisj _ k.2 _ l.2 (fun h => hkl (Subtype.ext h)))
      (fun v hv => by obtain ⟨C, hC, hvC⟩ := hcov v hv; exact ⟨⟨C, hC⟩, hvC⟩)
      (fun k => hcl _ k.2) _ _ _ (fun k => hTD _ k.2) (fun k => hs _ k.2)
  · rintro (_ | ⟨k, a⟩)
    · exact hPX
    · exact hPr _ k.2 a

theorem components_exist (G : SimpleGraph V) (X : Finset V) :
    ∃ comps : Finset (Finset V),
      (∀ C ∈ comps, IsConn G C ∧ Disjoint C X ∧ ∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C ∨ v ∈ X) ∧
      (∀ C ∈ comps, ∀ D ∈ comps, C ≠ D → Disjoint C D) ∧
      (∀ v, v ∉ X → ∃ C ∈ comps, v ∈ C) := by
  let compF : V → Finset V := fun v => Finset.univ.filter (fun w => (delV G X).Reachable v w)
  have hle : delV G X ≤ G := fun _ _ h => h.1
  have hsame : ∀ v v' w, (delV G X).Reachable v w → (delV G X).Reachable v' w → compF v = compF v' := by
    intro v v' w h1 h2
    ext x
    simp only [compF, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => (h2.trans h1.symm).trans h, fun h => (h1.trans h2.symm).trans h⟩
  refine ⟨(Finset.univ.filter (fun v => v ∉ X)).image compF, ?_, ?_, ?_⟩
  · intro C hC
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hC
    obtain ⟨v, hv, rfl⟩ := hC
    refine ⟨?_, ?_, ?_⟩
    · apply SimpleGraph.induce_connected_of_patches v
        (by simp [compF, SimpleGraph.Reachable.refl])
      intro w hw
      have hw' : (delV G X).Reachable v w := by simpa [compF] using hw
      obtain ⟨p⟩ := hw'
      refine ⟨{x | x ∈ (p.mapLe hle).support}, ?_, by simp, by simp,
        (SimpleGraph.Walk.connected_induce_support _).preconnected _ _⟩
      intro x hx
      have hx' : x ∈ p.support := by simpa using hx
      simp only [compF, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      exact (p.takeUntil x hx').reachable
    · rw [Finset.disjoint_left]
      intro w hw
      have hw' : (delV G X).Reachable v w := by simpa [compF] using hw
      exact tdglue.reach_delV_notin G X hv hw'
    · intro u hu y huy
      have hu' : (delV G X).Reachable v u := by simpa [compF] using hu
      by_cases hy : y ∈ X
      · exact Or.inr hy
      · left
        have hadj : (delV G X).Adj u y := ⟨huy, tdglue.reach_delV_notin G X hv hu', hy⟩
        simpa [compF] using hu'.trans hadj.reachable
  · intro C hC D hD hCD
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hC hD
    obtain ⟨v, _, rfl⟩ := hC
    obtain ⟨v', _, rfl⟩ := hD
    rw [Finset.disjoint_left]
    intro w h1 h2
    apply hCD
    exact hsame v v' w (by simpa [compF] using h1) (by simpa [compF] using h2)
  · intro v hv
    exact ⟨compF v, Finset.mem_image.mpr ⟨v, by simpa using hv, rfl⟩, by simp [compF]⟩

namespace bd

theorem top_bool_isTree : (⊤ : SimpleGraph Bool).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.connected_top, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  simp

theorem top_induce_conn {ι : Type} (S : Set ι) (h : S.Nonempty) :
    ((⊤ : SimpleGraph ι).induce S).Connected := by
  obtain ⟨x, hx⟩ := h
  haveI : Nonempty S := ⟨⟨x, hx⟩⟩
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, inferInstance⟩
  intro a b
  by_cases hab : a = b
  · rw [hab]
  · apply SimpleGraph.Adj.reachable
    simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply, SimpleGraph.top_adj]
    exact fun h => hab (Subtype.ext h)

theorem touch_symm (G : SimpleGraph V) (X Y : Finset V) (h : Touch G X Y) : Touch G Y X := by
  rcases h with h | ⟨a, ha, b, hb, hab⟩
  · left; rwa [Finset.inter_comm]
  · right; exact ⟨b, hb, a, ha, hab.symm⟩

theorem bramble_insert (G : SimpleGraph V) (B : Finset (Finset V)) (hB : IsBramble G B)
    (C : Finset V) (hC : IsConn G C) (hT : ∀ Y ∈ B, Touch G C Y) : IsBramble G (insert C B) := by
  refine ⟨?_, ?_⟩
  · intro Y hY
    rcases Finset.mem_insert.mp hY with h | h
    · rw [h]; exact hC
    · exact hB.1 Y h
  · intro Y hY Z hZ
    rcases Finset.mem_insert.mp hY with h | h <;> rcases Finset.mem_insert.mp hZ with h' | h'
    · rw [h, h']
      obtain ⟨⟨c, hc⟩⟩ := hC.nonempty
      left; exact ⟨c, by simpa using hc⟩
    · rw [h]; exact hT Z h'
    · rw [h']; exact touch_symm G _ _ (hT Y h)
    · exact hB.2 Y h Z h'

theorem caseA (G : SimpleGraph V) (K : ℕ) (B : Finset (Finset V)) (X : Finset V)
    (hXK : X.card ≤ K) (C : Finset V) (hCcl : ∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C ∨ v ∈ X)
    (Y : Finset V) (hY : Y ∈ B) (hYC : ¬ Touch G C Y) :
    ∃ (ι : Type) (T : SimpleGraph ι) (bag : ι → Finset V) (s : ι),
        IsTD G (X ∪ C) T bag ∧ bag s = X ∧ Admissible B K bag := by
  refine ⟨Bool, ⊤, fun t => if t then X else C ∪ X.filter (fun x => ∃ c ∈ C, G.Adj c x), true,
    ⟨top_bool_isTree, ?_, ?_, ?_, ?_⟩, by simp, ?_⟩
  · intro t
    cases t
    · intro v hv
      simp only [Bool.false_eq_true, if_false, Finset.mem_union, Finset.mem_filter] at hv
      simp only [Finset.mem_union]
      tauto
    · simp
  · intro v hv
    simp only [Finset.mem_union] at hv
    rcases hv with hv | hv
    · exact ⟨true, by simpa using hv⟩
    · exact ⟨false, by simp [hv]⟩
  · intro u hu v hv huv
    simp only [Finset.mem_union] at hu hv
    by_cases huC : u ∈ C
    · refine ⟨false, by simp [huC], ?_⟩
      rcases hCcl u huC v huv with h | h
      · simp [h]
      · simp only [Bool.false_eq_true, if_false, Finset.mem_union, Finset.mem_filter]
        exact Or.inr ⟨h, u, huC, huv⟩
    by_cases hvC : v ∈ C
    · refine ⟨false, ?_, by simp [hvC]⟩
      rcases hCcl v hvC u huv.symm with h | h
      · simp [h]
      · simp only [Bool.false_eq_true, if_false, Finset.mem_union, Finset.mem_filter]
        exact Or.inr ⟨h, v, hvC, huv.symm⟩
    · have hu' : u ∈ X := by tauto
      have hv' : v ∈ X := by tauto
      exact ⟨true, by simpa using hu', by simpa using hv'⟩
  · intro v hv
    apply top_induce_conn
    simp only [Finset.mem_union] at hv
    rcases hv with hv | hv
    · exact ⟨true, by simpa using hv⟩
    · exact ⟨false, by simp [hv]⟩
  · intro t ht hcov
    cases t
    · apply hcov Y hY
      rw [Finset.disjoint_left]
      intro y hyY hy
      simp only [Bool.false_eq_true, if_false, Finset.mem_union, Finset.mem_filter] at hy
      apply hYC
      rcases hy with hy | ⟨-, c, hc, hcy⟩
      · left; exact ⟨y, Finset.mem_inter.mpr ⟨hy, hyY⟩⟩
      · right; exact ⟨c, hc, y, hyY, hcy⟩
    · simp only [if_true] at ht
      omega

theorem chain_in (G : SimpleGraph V) (b : Finset V) (hb : IsConn G b) (x w : V) (hx : x ∈ b)
    (hw : w ∈ b) :
    ∃ L : List V, L.Nodup ∧ L.IsChain G.Adj ∧ L.head? = some x ∧ L.getLast? = some w ∧
      ∀ v ∈ L, v ∈ b := by
  obtain ⟨p⟩ := hb.preconnected ⟨x, by simpa using hx⟩ ⟨w, by simpa using hw⟩
  have hq : p.bypass.IsPath := p.bypass_isPath
  refine ⟨p.bypass.support.map Subtype.val, ?_, ?_, ?_, ?_, ?_⟩
  · exact hq.support_nodup.map Subtype.val_injective
  · rw [List.isChain_map]
    exact p.bypass.isChain_adj_support.imp (fun a c h => h)
  · rw [List.head?_map, ← p.bypass.cons_tail_support, List.head?_cons]
    rfl
  · rw [List.getLast?_map, List.getLast?_eq_some_getLast p.bypass.support_ne_nil,
      SimpleGraph.Walk.getLast_support]
    simp
  · intro v hv
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hv
    simpa using a.2

theorem chain_sub {W : Type*} {R : W → W → Prop} {l L : List W} (hc : L.IsChain R)
    (h : l <:+: L) : l.IsChain R := by
  obtain ⟨s, t, rfl⟩ := h
  exact (List.IsChain.left_of_append hc).right_of_append

theorem abpath_of_chain (G : SimpleGraph V) (S T : Finset V) (L : List V) (hn : L.Nodup)
    (hc : L.IsChain G.Adj) (x w : V) (hx : L.head? = some x) (hxS : x ∈ S)
    (hw : L.getLast? = some w) (hwT : w ∈ T) :
    ∃ p, IsABPath G S T p ∧ p <:+: L := by
  have hex : ∃ n, ∃ l : List V, (l <:+: L ∧ (∃ a ∈ S, l.head? = some a) ∧
      (∃ b ∈ T, l.getLast? = some b)) ∧ l.length = n :=
    ⟨_, L, ⟨List.infix_refl L, ⟨x, hxS, hx⟩, ⟨w, hwT, hw⟩⟩, rfl⟩
  obtain ⟨l, ⟨hlL, ⟨a, haS, ha⟩, ⟨b, hbT, hb⟩⟩, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ l' : List V, l' <:+: L → (∃ a ∈ S, l'.head? = some a) →
      (∃ b ∈ T, l'.getLast? = some b) → l.length ≤ l'.length := by
    intro l' h1 h2 h3
    rw [hlen]
    exact Nat.find_min' hex ⟨l', ⟨h1, h2, h3⟩, rfl⟩
  have hne : l ≠ [] := by intro h; rw [h] at ha; simp at ha
  refine ⟨l, ⟨⟨hne, hn.sublist hlL.sublist, chain_sub hc hlL⟩, ⟨a, haS, ha⟩, ⟨b, hbT, hb⟩, ?_, ?_⟩, hlL⟩
  · intro y hy hyS
    obtain ⟨c, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.tail_cons] at hy
    obtain ⟨s, t, hst⟩ := List.append_of_mem hy
    subst hst
    have hsuf : (y :: t) <:+ c :: (s ++ y :: t) := by
      rw [← List.cons_append]; exact List.suffix_append _ _
    have := hmin (y :: t) (hsuf.isInfix.trans hlL) ⟨y, hyS, rfl⟩ ⟨b, hbT, by
      rw [← hb, ← List.cons_append, List.getLast?_append_cons]⟩
    simp at this
    omega
  · intro y hy hyT
    have hl := List.dropLast_append_getLast hne
    obtain ⟨s, t, hst⟩ := List.append_of_mem hy
    rw [hst] at hl
    have hpre : (s ++ [y]) <+: l := by
      rw [← hl]
      exact ⟨t ++ [l.getLast hne], by simp⟩
    have hh : (s ++ [y]).head? = l.head? := by
      rw [← hl]
      cases s <;> simp
    have := hmin (s ++ [y]) (hpre.isInfix.trans hlL) ⟨a, haS, by rw [hh, ha]⟩ ⟨y, hyT, by simp⟩
    have hlen2 := congrArg List.length hl
    simp at hlen2 this
    omega

theorem abpath_in (G : SimpleGraph V) (b S T : Finset V) (hb : IsConn G b) (x w : V)
    (hxb : x ∈ b) (hxS : x ∈ S) (hwb : w ∈ b) (hwT : w ∈ T) :
    ∃ p, IsABPath G S T p ∧ ∀ v ∈ p, v ∈ b := by
  obtain ⟨L, hn, hc, hx, hw, hLb⟩ := chain_in G b hb x w hxb hwb
  obtain ⟨p, hp, hpL⟩ := abpath_of_chain G S T L hn hc x w hx hxS hw hwT
  exact ⟨p, hp, fun v hv => hLb v (hpL.subset hv)⟩

theorem chain_stay (G : SimpleGraph V) (X C : Finset V)
    (hCcl : ∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C ∨ v ∈ X) :
    ∀ (l : List V) (y : V), (y :: l).IsChain G.Adj → y ∈ C → (∀ v ∈ l, v ∉ X) →
      ∀ v ∈ y :: l, v ∈ C := by
  intro l
  induction l with
  | nil => intro y _ hy _ v hv; simp at hv; rw [hv]; exact hy
  | cons z l ih =>
    intro y hch hy hX v hv
    rw [List.isChain_cons_cons] at hch
    have hz : z ∈ C := by
      rcases hCcl y hy z hch.1 with h | h
      · exact h
      · exact absurd h (hX z (by simp))
    rcases List.mem_cons.mp hv with h | h
    · rw [h]; exact hy
    · exact ih z hch.2 hz (fun u hu => hX u (by simp [hu])) v h

theorem tail_not_C (G : SimpleGraph V) (X C W : Finset V)
    (hCcl : ∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C ∨ v ∈ X) (hWC : Disjoint C W) (p : List V)
    (hch : p.IsChain G.Adj) (htX : ∀ y ∈ p.tail, y ∉ X)
    (hlast : ∃ b ∈ W, p.getLast? = some b) : ∀ y ∈ p.tail, y ∉ C := by
  intro y hy hyC
  cases p with
  | nil => simp at hy
  | cons a rest =>
    simp only [List.tail_cons] at hy htX
    obtain ⟨s, t, hst⟩ := List.append_of_mem hy
    subst hst
    have hsuf : (y :: t) <:+ a :: (s ++ y :: t) := by
      rw [← List.cons_append]; exact List.suffix_append _ _
    have hall := chain_stay G X C hCcl t y (hch.suffix hsuf) hyC
      (fun v hv => htX v (by simp [hv]))
    obtain ⟨b, hbW, hb⟩ := hlast
    rw [← List.cons_append, List.getLast?_append_cons] at hb
    have hbmem : b ∈ y :: t := List.mem_of_getLast? hb
    exact Finset.disjoint_left.mp hWC (hall b hbmem) hbW

end bd

/-- Bellenbaum–Diestel claim (∗) for one component `C` of `G - X` (or `G` already has a
`B`-admissible decomposition). -/
theorem bd_component (G : SimpleGraph V) (K : ℕ) (B : Finset (Finset V)) (hB : IsBramble G B)
    (IH : ∀ B' : Finset (Finset V), IsBramble G B' → B.card < B'.card →
      ∃ (ι : Type) (T : SimpleGraph ι) (bag : ι → Finset V),
        IsTD G Finset.univ T bag ∧ Admissible B' K bag)
    (X : Finset V) (hXc : Covers B X) (hXmin : ∀ Z, Covers B Z → X.card ≤ Z.card)
    (hXK : X.card ≤ K) (C : Finset V) (hC : IsConn G C) (hCX : Disjoint C X)
    (hCcl : ∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C ∨ v ∈ X) :
    (∃ (ι : Type) (T : SimpleGraph ι) (bag : ι → Finset V),
        IsTD G Finset.univ T bag ∧ Admissible B K bag) ∨
      ∃ (ι : Type) (T : SimpleGraph ι) (bag : ι → Finset V) (s : ι),
        IsTD G (X ∪ C) T bag ∧ bag s = X ∧ Admissible B K bag := by
  by_cases hT : ∀ Y ∈ B, Touch G C Y
  swap
  · push Not at hT
    obtain ⟨Y, hY, hYC⟩ := hT
    exact Or.inr (bd.caseA G K B X hXK C hCcl Y hY hYC)
  have hCB : C ∉ B := fun h => hXc C h hCX
  have hB' := bd.bramble_insert G B hB C hC hT
  obtain ⟨ι, T, bag, hTD, hadm⟩ :=
    IH (insert C B) hB' (by rw [Finset.card_insert_of_notMem hCB]; omega)
  by_cases hadmB : Admissible B K bag
  · exact Or.inl ⟨ι, T, bag, hTD, hadmB⟩
  right
  simp only [Admissible, not_forall, not_not] at hadmB
  obtain ⟨s, hsK, hsB⟩ := hadmB
  have hsC : Disjoint C (bag s) := by
    by_contra h
    apply hadm s hsK
    intro Y hY
    rcases Finset.mem_insert.mp hY with h' | h'
    · rw [h']; exact h
    · exact hsB Y h'
  obtain ⟨P, hP, hPd⟩ := menger G X (bag s) X.card (by
    intro Z hZ
    apply hXmin
    intro Y hY hYZ
    obtain ⟨x, hxY, hxX⟩ := Finset.not_disjoint_iff.mp (hXc Y hY)
    obtain ⟨w, hwY, hws⟩ := Finset.not_disjoint_iff.mp (hsB Y hY)
    obtain ⟨p, hp, hpY⟩ := bd.abpath_in G Y X (bag s) (hB.1 Y hY) x w hxY hxX hwY hws
    obtain ⟨z, hzp, hzZ⟩ := hZ p hp
    exact Finset.disjoint_left.mp hYZ (hpY z hzp) hzZ)
  have hhead : ∀ i, ∃ a ∈ X, (P i).head? = some a := fun i => (hP i).2.1
  have hheadinj : ∀ i j x, (P i).head? = some x → (P j).head? = some x → i = j := by
    intro i j x hi hj
    by_contra hne
    exact hPd i j hne (List.mem_of_mem_head? hi) (List.mem_of_mem_head? hj)
  have hsurj : ∀ x ∈ X, ∃ i, (P i).head? = some x := by
    let f : Fin X.card → V := fun i => Classical.choose (hhead i)
    have hfX : ∀ i, f i ∈ X := fun i => (Classical.choose_spec (hhead i)).1
    have hfh : ∀ i, (P i).head? = some (f i) := fun i => (Classical.choose_spec (hhead i)).2
    have hinj : Function.Injective f := by
      intro i j hij
      exact hheadinj i j (f i) (hfh i) (by rw [hij]; exact hfh j)
    have himg : Finset.univ.image f = X := by
      apply Finset.eq_of_subset_of_card_le
      · intro v hv
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
        exact hfX i
      · rw [Finset.card_image_of_injective _ hinj]; simp
    intro x hx
    rw [← himg] at hx
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hx
    exact ⟨i, hi ▸ hfh i⟩
  let path : V → List V := fun x =>
    if h : ∃ i, (P i).head? = some x then P (Classical.choose h) else []
  have hpath : ∀ x ∈ X, ∃ i, path x = P i ∧ (P i).head? = some x := by
    intro x hx
    have h := hsurj x hx
    exact ⟨Classical.choose h, by simp only [path, dif_pos h], Classical.choose_spec h⟩
  have hp : ∀ x ∈ X, IsPathL G (path x) ∧ (path x).head? = some x ∧
      (∃ y ∈ bag s, (path x).getLast? = some y) ∧ ∀ y ∈ (path x).tail, y ∉ X ∪ C := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := hpath x hx
    rw [hi]
    obtain ⟨hPi, -, hlast, htail, -⟩ := hP i
    refine ⟨hPi, hix, hlast, ?_⟩
    intro y hy hyH
    rcases Finset.mem_union.mp hyH with h | h
    · exact htail y hy h
    · exact bd.tail_not_C G X C (bag s) hCcl hsC (P i) hPi.2.2 htail hlast y hy h
  have hdisj : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → List.Disjoint (path x) (path y) := by
    intro x hx y hy hxy
    obtain ⟨i, hi, hix⟩ := hpath x hx
    obtain ⟨j, hj, hjy⟩ := hpath y hy
    rw [hi, hj]
    apply hPd i j
    intro hij
    rw [hij, hjy] at hix
    exact hxy (Option.some_injective _ hix).symm
  have hsH : bag s ∩ (X ∪ C) ⊆ X := by
    intro v hv
    rw [Finset.mem_inter, Finset.mem_union] at hv
    rcases hv.2 with h | h
    · exact h
    · exact absurd hv.1 (Finset.disjoint_left.mp hsC h)
  obtain ⟨bag', hTD', hs', hcard, hsub, hmeet⟩ :=
    td_shift G T bag hTD (X ∪ C) X Finset.subset_union_left s hsH path hp hdisj
  refine ⟨ι, T, bag', s, hTD', hs', ?_⟩
  intro t ht hcov
  have hbt : K < (bag t).card := lt_of_lt_of_le ht (hcard t)
  apply hadm t hbt
  intro Y hY
  rcases Finset.mem_insert.mp hY with hYC | hY
  · rw [hYC]
    intro hd
    have hsubX : bag' t ⊆ X := by
      intro v hv
      by_contra hvX
      have hvH := hTD'.2.1 t hv
      have hvC : v ∈ C := by
        rcases Finset.mem_union.mp hvH with h | h
        · exact absurd h hvX
        · exact h
      have hvbt : v ∈ bag t := hsub t (Finset.mem_sdiff.mpr ⟨hv, hvX⟩)
      exact Finset.disjoint_left.mp hd hvC hvbt
    have := Finset.card_le_card hsubX
    omega
  · exact hmeet Y (hB.1 Y hY) (hsB Y hY) t (hcov Y hY)

/-- Every bramble admits an admissible decomposition (downward induction on `B.card`). -/
theorem bd_claim (G : SimpleGraph V) (K : ℕ)
    (h : ∀ B, IsBramble G B → ¬ OrderGE B (K + 1)) (B : Finset (Finset V))
    (hB : IsBramble G B) :
    ∃ (ι : Type) (T : SimpleGraph ι) (bag : ι → Finset V),
      IsTD G Finset.univ T bag ∧ Admissible B K bag := by
  suffices H : ∀ n, ∀ B : Finset (Finset V), IsBramble G B →
      2 ^ Fintype.card V - B.card = n →
      ∃ (ι : Type) (T : SimpleGraph ι) (bag : ι → Finset V),
        IsTD G Finset.univ T bag ∧ Admissible B K bag by
    exact H _ B hB rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hB hn
  have IH : ∀ B' : Finset (Finset V), IsBramble G B' → B.card < B'.card →
      ∃ (ι : Type) (T : SimpleGraph ι) (bag : ι → Finset V),
        IsTD G Finset.univ T bag ∧ Admissible B' K bag := by
    intro B' hB' hlt
    have hle : B'.card ≤ 2 ^ Fintype.card V := by
      have := Finset.card_le_univ B'
      rwa [Fintype.card_finset] at this
    exact ih _ (by omega) B' hB' rfl
  have hnot := h B hB
  simp only [OrderGE, not_forall, not_le] at hnot
  obtain ⟨Z0, hZ0, hZ0c⟩ := hnot
  have hex : ∃ k, ∃ Z : Finset V, Covers B Z ∧ Z.card = k := ⟨_, Z0, hZ0, rfl⟩
  obtain ⟨X, hXc, hXcard⟩ := Nat.find_spec hex
  have hXmin : ∀ Z, Covers B Z → X.card ≤ Z.card := by
    intro Z hZ
    rw [hXcard]
    exact Nat.find_min' hex ⟨Z, hZ, rfl⟩
  have hXK : X.card ≤ K := by
    have := hXmin Z0 hZ0
    omega
  by_cases hglob : ∃ (ι : Type) (T : SimpleGraph ι) (bag : ι → Finset V),
      IsTD G Finset.univ T bag ∧ Admissible B K bag
  · exact hglob
  obtain ⟨comps, hcomp, hdisj, hcov⟩ := components_exist G X
  obtain ⟨ι, T, bag, hTD, hPr⟩ := td_glue G X comps hdisj (fun C hC => (hcomp C hC).2.1) hcov
    (fun C hC => (hcomp C hC).2.2) (fun Y => K < Y.card → ¬ Covers B Y)
    (fun hlt => absurd hlt (by omega)) (fun C hC =>
      (bd_component G K B hB IH X hXc hXmin hXK C (hcomp C hC).1 (hcomp C hC).2.1
        (hcomp C hC).2.2).resolve_left hglob)
  exact ⟨ι, T, bag, hTD, hPr⟩

/-! ## Group 9: arithmetic -/

theorem sorted_perm (l : List ℕ) : ∃ ls : List ℕ, ls.Perm l ∧ ls.Pairwise (· ≥ ·) := by
  refine ⟨l.mergeSort (fun a b => decide (a ≥ b)), List.mergeSort_perm _ _, ?_⟩
  have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≥ b))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l
  exact this.imp (fun h => by simpa using h)

theorem thr_bound (A : ℕ) (ls : List ℕ) :
    (thr A ls : ℝ) ≤ 3 * (ls.sum : ℝ) / 2 + 8 * (ls.length : ℝ) +
      4 * (A : ℝ) * (ls.length : ℝ) ^ 2 * ((Nat.log 2 ls.length : ℕ) + 1 : ℝ) := by
  induction ls with
  | nil => simp [thr]
  | cons a ls ih =>
    simp only [thr, sFun, List.sum_cons, List.length_cons]
    push_cast at ih ⊢
    set n := ls.length with hn
    have hlog : (Nat.log 2 n : ℝ) ≤ (Nat.log 2 (n + 1) : ℝ) := by
      exact_mod_cast Nat.log_mono_right (Nat.le_succ n)
    have hdiv : ((a / 2 : ℕ) : ℝ) ≤ (a : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have : a / 2 * 2 ≤ a := Nat.div_mul_le_self a 2
      exact_mod_cast this
    have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hl0 : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
    have key : (A : ℝ) * (n : ℝ) ^ 2 * ((Nat.log 2 n : ℝ) + 1) ≤
        (A : ℝ) * (n : ℝ) ^ 2 * ((Nat.log 2 (n + 1) : ℝ) + 1) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have key2 : (A : ℝ) * ((n : ℝ) + 1) * ((Nat.log 2 (n + 1) : ℝ) + 1) +
        (A : ℝ) * (n : ℝ) ^ 2 * ((Nat.log 2 (n + 1) : ℝ) + 1) ≤
        (A : ℝ) * ((n : ℝ) + 1) ^ 2 * ((Nat.log 2 (n + 1) : ℝ) + 1) := by
      have h0 : (0 : ℝ) ≤ (A : ℝ) * ((Nat.log 2 (n + 1) : ℝ) + 1) := by positivity
      nlinarith
    linarith

theorem real_bound (A r : ℕ) (hr : 2 ≤ r) :
    8 * (r : ℝ) + 4 * (A : ℝ) * (r : ℝ) ^ 2 * ((Nat.log 2 r : ℕ) + 1 : ℝ) ≤
      (16 + 16 * (A : ℝ)) * (r : ℝ) ^ 2 * Real.log r := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogr : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr2
  set k := Nat.log 2 r with hk
  have hpow : ((2 : ℝ) ^ k) ≤ r := by
    have : 2 ^ k ≤ r := Nat.pow_log_le_self 2 (by omega)
    exact_mod_cast this
  have hklog : (k : ℝ) * Real.log 2 ≤ Real.log r := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkb : (k : ℝ) + 1 ≤ 4 * Real.log r := by nlinarith
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hr0 : (0 : ℝ) ≤ (r : ℝ) ^ 2 := by positivity
  have h1 : 4 * (A : ℝ) * (r : ℝ) ^ 2 * ((k : ℝ) + 1) ≤
      16 * (A : ℝ) * (r : ℝ) ^ 2 * Real.log r := by
    have := mul_le_mul_of_nonneg_left hkb (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hA) hr0)
    nlinarith
  have h2 : 8 * (r : ℝ) ≤ 16 * (r : ℝ) ^ 2 * Real.log r := by
    have : (1 / 2 : ℝ) ≤ Real.log r := by linarith
    have h3 : 8 * (r : ℝ) ≤ 8 * (r : ℝ) ^ 2 := by nlinarith
    nlinarith
  nlinarith

/-! ## Assembly -/

theorem tw_of_no_bramble (G : SimpleGraph V) (k : ℕ)
    (h : ∀ B, IsBramble G B → ¬ OrderGE B (k + 2)) :
    OMA.S_arxiv_2402_17255.HasTreewidthLE G k := by
  have h' : ∀ B, IsBramble G B → ¬ OrderGE B ((k + 1) + 1) := h
  have hemp : IsBramble G (∅ : Finset (Finset V)) := by
    refine ⟨?_, ?_⟩ <;> simp
  obtain ⟨ι, T, bag, ⟨hT, -, hcov, hedge, hconn⟩, hadm⟩ := bd_claim G (k + 1) h' ∅ hemp
  refine ⟨ι, T, bag, hT, fun v => hcov v (Finset.mem_univ v),
    fun u v huv => hedge u (Finset.mem_univ u) v (Finset.mem_univ v) huv,
    fun v => hconn v (Finset.mem_univ v), fun t => ?_⟩
  by_contra hc
  exact hadm t (by omega) (by intro X hX; simp at hX)

end L2402

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_17255.main := by
  obtain ⟨A, hA⟩ := L2402.ep_subcubic
  refine ⟨16 + 16 * (A : ℝ), ?_⟩
  intro r hr ℓ hℓ m G hG
  obtain ⟨ls, hperm, hsort⟩ := L2402.sorted_perm (List.ofFn ℓ)
  have h3 : ∀ a ∈ ls, 3 ≤ a := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (hperm.subset ha)
    exact hℓ i
  have hlen : ls.length = r := by rw [hperm.length_eq, List.length_ofFn]
  have hsum : ls.sum = ∑ i, ℓ i := by rw [hperm.sum_eq, List.sum_ofFn]
  refine ⟨L2402.thr A ls, ?_, ?_⟩
  · apply L2402.tw_of_no_bramble
    intro B hB hord
    apply hG
    have hp := L2402.main_claim A hA G ls hsort h3 B hB
      (L2402.orderGE_mono B B _ _ (subset_refl _) (by omega) hord)
    obtain ⟨c, hc, hl, hd⟩ := L2402.pack_family G r ℓ ls hperm hp
    exact L2402.cycles_minor G r ℓ hℓ c hc hl hd
  · have h1 := L2402.thr_bound A ls
    have h2 := L2402.real_bound A r hr
    rw [hlen, hsum] at h1
    linarith

end ClassicalSec
