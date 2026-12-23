import OMAReductions.R_opg_high_connectivity_no_k_n_R1_H2_R2

/-!
# From a bramble to mutually linked disjoint paths

Take a shortest path among those meeting the greatest number of bramble
members. Its first vertex is essential for some member X. Any missed
member touches X, so we can extend the path through X without revisiting
its tail. Thus one path hits the entire bramble.

On this path cut off the shortest prefix meeting a subfamily of order k.
Adding one vertex raises the order by at most one. The remaining suffix
therefore loses at most k units of order. Starting at order k² we obtain
k disjoint paths. After any deletion of fewer than k vertices each path
still meets a surviving bramble member, and these members all touch.

The inputs left are the treewidth to bramble implication and the wall
extraction problem for these paths in graphs excluding a clique minor.
-/

namespace OMA.R_opg_high_connectivity_no_k_n_R1_H2_R2_H2_R1

open Finset OMA.S_opg_high_connectivity_no_k_n
open scoped Classical

variable {V : Type} {G : SimpleGraph V}

private def Joined (G : SimpleGraph V) (X : Finset V) : Prop :=
  X.Nonempty ∧ ∀ P : V → Prop, (∃ x ∈ X, P x) →
    (∀ x ∈ X, P x → ∀ y ∈ X, G.Adj x y → P y) → ∀ x ∈ X, P x

private def Bramble (G : SimpleGraph V) (B : Finset (Finset V)) : Prop :=
  (∀ X ∈ B, Joined G X) ∧
  ∀ X ∈ B, ∀ Y ∈ B, ∃ x ∈ X, ∃ y ∈ Y, x = y ∨ G.Adj x y

private def Hits (S X : Finset V) : Prop := ∃ v ∈ S, v ∈ X

private def OrderAtLeast (B : Finset (Finset V)) (k : ℕ) : Prop :=
  ∀ S : Finset V, (∀ X ∈ B, Hits S X) → k ≤ S.card

private noncomputable def met (B : Finset (Finset V)) (p : List V) :=
  B.filter fun X => ∃ x ∈ p, x ∈ X

private def Path (G : SimpleGraph V) (p : List V) : Prop := p.Nodup ∧ p.IsChain G.Adj

private lemma extendAt {x y z : V} {a t : List V}
    (hp : Path G (a ++ x :: t)) (hz : z ∈ a ++ [x]) (h : G.Adj z y) :
    ∃ b : List V, Path G (b ++ x :: t) ∧ y ∈ b ++ [x] ∨ y ∈ t := by
  by_cases hy : y ∈ a ++ x :: t
  · refine ⟨a, ?_⟩
    simp only [List.mem_append, List.mem_cons] at hy ⊢
    tauto
  have step (q : List V) (hq : Path G (z :: q)) (hn : y ∉ z :: q) :
      Path G (y :: z :: q) :=
    ⟨List.nodup_cons.mpr ⟨hn, hq.1⟩, .cons_cons h.symm hq.2⟩
  rcases List.mem_append.mp hz with ha | he
  · obtain ⟨s,u,rfl⟩ := List.mem_iff_append.mp ha
    simp only [List.append_assoc, List.cons_append] at hp hy
    have hq : Path G (z :: (u ++ x :: t)) :=
      ⟨hp.1.of_append_right, (List.isChain_append.mp hp.2).2.1⟩
    exact ⟨y :: z :: u, Or.inl ⟨step _ hq (fun hm => hy (List.mem_append_right _ hm)),
      by simp⟩⟩
  · obtain rfl := List.mem_singleton.mp he
    exact ⟨[y], Or.inl ⟨step t ⟨hp.1.of_append_right, (List.isChain_append.mp hp.2).2.1⟩
      (fun hm => hy (List.mem_append_right _ hm)), by simp⟩⟩

private lemma hittingPath {B : Finset (Finset V)} (hb : Bramble G B) :
    ∃ p, Path G p ∧ met B p = B := by
  let F := B.powerset.filter fun D => ∃ p, Path G p ∧ met B p = D
  have hf : F.Nonempty := by
    exact ⟨met B [], mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
      [], ⟨by simp, by simp⟩, rfl⟩⟩
  obtain ⟨D, hd, best⟩ := exists_max_image F Finset.card hf
  obtain ⟨-, p, hp, eq⟩ := mem_filter.mp hd
  have possible : ∃ n, ∃ q : List V, Path G q ∧ met B q = D ∧ q.length = n :=
    ⟨_, p, hp, eq, rfl⟩
  obtain ⟨q,hq,eqQ,len⟩ := Nat.find_spec possible
  refine ⟨q,hq,?_⟩
  have optimal (l : List V) (hl : Path G l) (hsub : met B q ⊆ met B l) :
      met B l = met B q := by
    have hmem : met B l ∈ F :=
      mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), l, hl, rfl⟩
    exact (eq_of_subset_of_card_le hsub (eqQ.symm ▸ best _ hmem)).symm
  apply Subset.antisymm (filter_subset _ _)
  intro Y hY
  change Y ∈ met B q
  by_contra miss
  have absent (u : V) (hu : u ∈ Y) : u ∉ q :=
    fun hm => miss (mem_filter.mpr ⟨hY,u,hm,hu⟩)
  cases q with
  | nil =>
    obtain ⟨y,hy⟩ := (hb.1 Y hY).1
    have he := optimal [y] ⟨by simp, by simp⟩ (by simp [met])
    exact miss (he ▸ (show Y ∈ met B [y] from mem_filter.mpr ⟨hY,y,by simp,hy⟩))
  | cons x t =>
    have essential : ¬ met B (x :: t) ⊆ met B t := by
      intro h
      have he := optimal t ⟨(List.nodup_cons.mp hq.1).2,hq.2.tail⟩ h
      have hmin := Nat.find_min' possible
        (show ∃ q : List V, Path G q ∧ met B q = D ∧ q.length = t.length from
          ⟨t, ⟨(List.nodup_cons.mp hq.1).2,hq.2.tail⟩,he.trans eqQ,rfl⟩)
      rw [← len, List.length_cons] at hmin
      omega
    obtain ⟨X, hx, ht⟩ := not_subset.mp essential
    obtain ⟨hX,u,hu,hux⟩ := mem_filter.mp hx
    have avoid (w : V) (hw : w ∈ X) : w ∉ t :=
      fun hm => ht (mem_filter.mpr ⟨hX,w,hm,hw⟩)
    have ux := (List.mem_cons.mp hu).resolve_right (avoid u hux)
    subst u
    let P (w : V) := ∃ b : List V, Path G (b ++ x :: t) ∧ w ∈ b ++ [x]
    have reach : ∀ w ∈ X, P w := by
      apply (hb.1 X hX).2 P ⟨x,hux,[],hq,by simp⟩
      rintro z _ ⟨a,ha,hz⟩ w hw h
      obtain ⟨b,hb'⟩ := extendAt ha hz h
      exact ⟨b,hb'.resolve_right (avoid w hw)⟩
    obtain ⟨z,hz,y,hy,hzy⟩ := hb.2 X hX Y hY
    have py : P y := by
      rcases hzy with rfl | h
      · exact reach z hz
      obtain ⟨a,ha,hza⟩ := reach z hz
      obtain ⟨b,hb'⟩ := extendAt ha hza h
      exact ⟨b,hb'.resolve_right (fun hm => absent y hy (List.mem_cons_of_mem _ hm))⟩
    obtain ⟨a,ha,hya⟩ := py
    have he := optimal _ ha (by
      intro Z hZ
      obtain ⟨hZ',w,hw,hwZ⟩ := mem_filter.mp hZ
      exact mem_filter.mpr ⟨hZ',w,List.mem_append_right _ hw,hwZ⟩)
    apply miss
    rw [← he]
    refine mem_filter.mpr ⟨hY,y,?_,hy⟩
    simp only [List.mem_append, List.mem_cons] at hya ⊢
    tauto

private lemma splitOrder {B : Finset (Finset V)} {k r : ℕ} (hk : 0 < k) (p : List V)
    (ho : OrderAtLeast (met B p) (k+r)) :
    ∃ i, OrderAtLeast (met B (p.take i)) k ∧ OrderAtLeast (met B (p.drop i)) r := by
  have good : ∃ i, OrderAtLeast (met B (p.take i)) k := by
    refine ⟨p.length, ?_⟩
    rw [List.take_length]
    exact fun S hs => (Nat.le_add_right k r).trans (ho S hs)
  have first := Nat.find_spec good
  have le : Nat.find good ≤ p.length := by
    apply Nat.find_min' good
    rw [List.take_length]
    exact fun S hs => (Nat.le_add_right k r).trans (ho S hs)
  refine ⟨Nat.find good, first, ?_⟩
  intro T ht
  cases he : Nat.find good with
  | zero =>
    rw [he] at first
    have bad := first ∅ (by simp [met])
    simp at bad
    omega
  | succ i =>
    rw [he] at ht
    have prev := Nat.find_min good (show i < Nat.find good by omega)
    unfold OrderAtLeast at prev
    push Not at prev
    obtain ⟨S,hs,lt⟩ := prev
    have hi : i < p.length := by omega
    have bound : k+r ≤ ((insert p[i] S) ∪ T).card := by
      apply ho
      intro X hX
      obtain ⟨hb,x,hx,hxx⟩ := mem_filter.mp hX
      rw [← List.take_append_drop (i+1) p, List.take_succ_eq_append_getElem hi] at hx
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h' | h'
        · obtain ⟨y,hy,hyX⟩ := hs X (mem_filter.mpr ⟨hb,x,h',hxx⟩)
          exact ⟨y,mem_union_left _ (mem_insert_of_mem hy),hyX⟩
        · obtain rfl := List.mem_singleton.mp h'
          exact ⟨_,mem_union_left _ (mem_insert_self _ _),hxx⟩
      · obtain ⟨y,hy,hyX⟩ := ht X (mem_filter.mpr ⟨hb,x,h,hxx⟩)
        exact ⟨y,mem_union_right _ hy,hyX⟩
    have hu := card_union_le (insert p[i] S) T
    have hs' := card_insert_le p[i] S
    omega

private lemma pieces {B : Finset (Finset V)} {k : ℕ} (hk : 0 < k)
    (m : ℕ) (p : List V) (hp : Path G p) (ho : OrderAtLeast (met B p) (k*m)) :
    ∃ P : Fin m → List V,
      (∀ i, Path G (P i) ∧ (∀ x ∈ P i, x ∈ p) ∧ OrderAtLeast (met B (P i)) k) ∧
      ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
  induction m generalizing p with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_comm] at ho
    obtain ⟨n, hn, hr⟩ := splitOrder hk p ho
    have hnd := hp.1
    rw [← List.take_append_drop n p, List.nodup_append] at hnd
    obtain ⟨P,hP,hd⟩ := ih (p.drop n) ⟨hnd.2.1,hp.2.drop n⟩ hr
    refine ⟨Fin.cons (p.take n) P, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        simpa only [Fin.cons_zero] using
          (show Path G (p.take n) ∧ (∀ x ∈ p.take n, x ∈ p) ∧ OrderAtLeast (met B (p.take n)) k
          from ⟨⟨hnd.1,hp.2.take n⟩,fun _ h => List.mem_of_mem_take h,hn⟩)
      | succ i =>
        simp only [Fin.cons_succ]
        exact ⟨(hP i).1,fun x h => List.mem_of_mem_drop ((hP i).2.1 x h),(hP i).2.2⟩
    · intro i j hij x hx hy
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cons_zero,Fin.cons_succ] at hx hy
      · exact hij rfl
      · exact hnd.2.2 x hx x ((hP _).2.1 x hy) rfl
      · exact hnd.2.2 x hy x ((hP _).2.1 x hx) rfl
      · exact hd _ _ (fun eq => hij (congrArg Fin.succ eq)) x hx hy

private def LinkedPaths (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ P : Fin k → List V, (∀ i, (P i).Nodup ∧ (P i).IsChain G.Adj) ∧
    (∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j) ∧
    ∀ S : Finset V, S.card < k → ∃ x ∉ S, ∀ i, ∃ y ∈ P i, y ∉ S ∧
      Relation.ReflTransGen (fun u v => u ∉ S ∧ v ∉ S ∧ G.Adj u v) x y

private lemma survives {B : Finset (Finset V)} {p : List V} {k : ℕ}
    (ho : OrderAtLeast (met B p) k) {S : Finset V} (hs : S.card < k) :
    ∃ X ∈ B, (∀ u ∈ X, u ∉ S) ∧ ∃ y ∈ p, y ∈ X := by
  have hn : ¬ ∀ X ∈ met B p, Hits S X := fun h => hs.not_ge (ho S h)
  push Not at hn
  obtain ⟨X,hX,miss⟩ := hn
  obtain ⟨hb,meet⟩ := mem_filter.mp hX
  exact ⟨X,hb,fun u hu h => miss ⟨u,h,hu⟩,meet⟩

private lemma extract {B : Finset (Finset V)} {k : ℕ} (hk : 0 < k)
    (hb : Bramble G B) (ho : OrderAtLeast B (k*k)) :
    LinkedPaths G k := by
  obtain ⟨p,hp,he⟩ := hittingPath hb
  have hfull : OrderAtLeast (met B p) (k*k) := he.symm ▸ ho
  obtain ⟨P,hP,hd⟩ := pieces hk k p hp hfull
  refine ⟨P,fun i => (hP i).1,hd,?_⟩
  intro S hs
  obtain ⟨X,hX,avoidX,x,_,hx⟩ := survives (hP ⟨0,hk⟩).2.2 hs
  refine ⟨x,avoidX x hx,?_⟩
  let R := Relation.ReflTransGen (fun u v => u ∉ S ∧ v ∉ S ∧ G.Adj u v) x
  have spread (Z : Finset V) (hz : Z ∈ B) (avoid : ∀ z ∈ Z, z ∉ S)
      (start : ∃ z ∈ Z, R z) : ∀ z ∈ Z, R z := by
    apply (hb.1 Z hz).2 R start
    intro u hu h v hv hadj
    exact Relation.ReflTransGen.tail h ⟨avoid u hu,avoid v hv,hadj⟩
  have reach := spread X hX avoidX ⟨x,hx,.refl⟩
  intro i
  obtain ⟨Y,hY,avoidY,y,hy,hyY⟩ := survives (hP i).2.2 hs
  refine ⟨y,hy,avoidY y hyY,spread Y hY avoidY ?_ y hyY⟩
  obtain ⟨u,hu,v,hv,ht⟩ := hb.2 X hX Y hY
  refine ⟨v,hv,?_⟩
  rcases ht with rfl | h
  · exact reach u hu
  · exact Relation.ReflTransGen.tail (reach u hu) ⟨avoidX u hu,avoidY v hv,h⟩

/-- The direction of treewidth duality producing a bramble of large order. -/
def H1 : Prop :=
  ∀ b : ℕ, 0 < b → ∃ w : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (¬ ∃ (t : ℕ) (T : SimpleGraph (Fin t)) (bag : Fin t → Finset V),
      T.IsTree ∧ (∀ i, (bag i).card ≤ w+1) ∧
      (∀ v, (T.induce {i | v ∈ bag i}).Connected) ∧
      (∀ x y, G.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i)) →
    ∃ B, Bramble G B ∧ OrderAtLeast B b

/-- Extract a wall from disjoint paths that all meet a common component
after each small deletion. A clique minor on as many vertices as the
wall is excluded here, since it gives the wall directly. -/
def H2 : Prop :=
  ∀ h : ℕ, 2 ≤ h → Even h → ∃ k : ℕ, 0 < k ∧
    let W := Fin (2*h+2) × Fin (h+1)
    let wall : SimpleGraph W :=
      SimpleGraph.fromRel fun a b =>
        (a.2 = b.2 ∧ a.1.val + 1 = b.1.val) ∨
        (a.1 = b.1 ∧ a.2.val + 1 = b.2.val ∧ (a.1.val + b.2.val) % 2 = 0)
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ¬ IsMinor (⊤ : SimpleGraph W) G → LinkedPaths G k → IsMinor wall G

private lemma minorOfComplete {W : Type} (H : SimpleGraph W)
    (h : IsMinor (⊤ : SimpleGraph W) G) : IsMinor H G := by
  obtain ⟨B,ne,dis,conn,edge⟩ := h
  exact ⟨B,ne,dis,conn,fun i j hij => edge i j ((SimpleGraph.top_adj i j).mpr hij.ne)⟩

theorem main : H1 → H2 → OMA.R_opg_high_connectivity_no_k_n_R1_H2_R2.H2 := by
  intro dual wall h hh even
  obtain ⟨k,hk,build⟩ := wall h hh even
  obtain ⟨w,large⟩ := dual (k*k) (Nat.mul_pos hk hk)
  refine ⟨w,?_⟩
  intro target V inst G wide
  by_cases hc : IsMinor (⊤ : SimpleGraph (Fin (2*h+2) × Fin (h+1))) G
  · exact minorOfComplete target hc
  obtain ⟨B,hB,ho⟩ := large V G wide
  exact build V G hc (extract hk hB ho)

end OMA.R_opg_high_connectivity_no_k_n_R1_H2_R2_H2_R1
