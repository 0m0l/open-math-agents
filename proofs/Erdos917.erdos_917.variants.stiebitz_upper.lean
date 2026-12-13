import FormalConjectures.ErdosProblems.«917»

/-! Edge counts in critical graphs. Formalizes the partition and matching argument of C. Luo, J. Ma and T. Yang, On the maximum number of edges in k-critical graphs, Theorem 1.1 (arXiv:2301.01656). The clique-removal argument uses separating incidence vectors. -/
-- Note: this file no longer proves Theorem 1.1 of Luo, Ma and Yang (OMA.Assemble917.luo_ma_yang and
-- OMA.Assemble917.upper_of_obstruction were removed). It proves only the Stiebitz bound
-- f k n < ex(n, K_{k-1}), by the same partition and matching argument run with a deficit linear in n
-- instead of n^2/(36(k-1)^2). The notes after the section headers below list every change.

/-! The private-neighbor matching of Luo, Ma and Yang, *On the maximum
number of edges in k-critical graphs*, Lemma 2.1 (arXiv:2301.01656). -/
-- Note: OMA.Structural917.palette was rewritten (statement and proof): it now takes an (r+1)-critical
-- graph (no hypothesis 4 ≤ k), colors with Fin r, states properness on every edge other than s(x,y)
-- (instead of on edges whose first vertex avoids both endpoints), and replaces the removed
-- OMA.Removal917.edgeless_color. The proof of private_neighbor was rewritten to use it (statement unchanged).

namespace OMA.Structural917
open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

private theorem palette {r : ℕ} (crit : Erdos917.IsKCritical G (r+1)) {x y : V} (h : G.Adj x y) :
    ∃ c : V → Fin r, c x=c y ∧ (∀ u v, G.Adj u v → s(u,v)≠s(x,y) → c u≠c v) ∧
      ∀ a, ∃ z, G.Adj y z ∧ c z=a := by
  classical
  have kk : G.chromaticNumber = (r:ℕ∞)+1 := by simpa using crit.1.1
  have drop : (G.deleteEdges {s(x,y)}).chromaticNumber < G.chromaticNumber := crit.2 _ h
  rw [kk] at drop
  obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one drop)
  have rest (u v : V) (hu : G.Adj u v) (hn : s(u,v)≠s(x,y)) : c u≠c v :=
    c.valid (deleteEdges_adj.mpr ⟨hu,hn⟩)
  have all (a) : ∃ z, G.Adj y z ∧ c z=a := by
    by_contra! no
    have bad : G.chromaticNumber ≤ r := chromaticNumber_le_iff_colorable.mpr ⟨Coloring.mk (fun z => if z=y then a else c z)
      fun {u v} huv => by
        split_ifs with hu hv hv
        · exact (huv.ne (hu.trans hv.symm)).elim
        · subst hu; exact (no v huv).symm
        · subst hv; exact no u huv.symm
        · exact rest u v huv fun e => by rcases Sym2.eq_iff.mp e with ⟨-,h⟩|⟨h,-⟩ <;> contradiction⟩
    rw [kk] at bad
    exact Nat.not_succ_le_self r (by exact_mod_cast bad)
  obtain ⟨z,hz,ez⟩ := all (c y)
  refine ⟨c,?_,rest,all⟩
  by_contra ne
  refine rest y z hz (fun e => ne ?_) ez.symm
  rcases Sym2.eq_iff.mp e with ⟨rfl,-⟩|⟨-,rfl⟩
  · exact (h.ne rfl).elim
  · exact ez

private theorem private_neighbor (hk : 4≤k) (hG : Erdos917.IsKCritical G k)
    (K W : Finset V) (u : V) (hK : G.IsNClique (k-3) K) (hu : u∉K)
    (hW : ∀ w∈W, G.Adj u w ∧ ∀ x∈K,G.Adj x w) (w : W) :
    (∃ v : V, ∀ z : W, G.Adj v z ↔ w=z) ∧
      ∀ ⦃x⦄, x∈W → x≠w.val → ∀ ⦃y⦄, y∈W → y≠w.val → ¬G.Adj x y := by
  classical
  obtain ⟨r,rfl⟩ : ∃ r, k=r+1 := ⟨k-1,by omega⟩
  obtain ⟨c,uc,rest,all⟩ := palette hG (hW w w.2).1
  have properAt {x y} (xu : x≠u) (xw : x≠w.val) (h : G.Adj x y) : c x ≠ c y :=
    rest x y h fun e => by rcases Sym2.eq_iff.mp e with ⟨h,-⟩|⟨h,-⟩ <;> contradiction
  have good {x y : V} (hx : x∈K) (he : G.Adj x y) : c x ≠ c y :=
    properAt (fun e => hu (e ▸ hx)) ((hW w w.2).2 x hx).ne he
  have inj : Set.InjOn c K := by
    intro x hx y hy e
    by_contra ne
    exact good hx (hK.isClique hx hy ne) e
  have notin : c w ∉ K.image c := by
    rintro he
    obtain ⟨x,hx,ex⟩ := mem_image.mp he
    exact good hx ((hW w w.2).2 x hx) ex
  let used := insert (c w) (K.image c)
  have hcard : usedᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin]
    simp only [used,card_insert_of_notMem notin,card_image_iff.mpr inj,hK.card_eq]
    omega
  obtain ⟨a,ha⟩ := card_eq_one.mp hcard
  have rest {z : V} (hz : z ∈ W) (zw : z ≠ w.val) : c z = a := by
    apply mem_singleton.mp
    rw [← ha]
    apply mem_compl.mpr
    intro hm
    rcases mem_insert.mp hm with ew|eK
    · exact properAt ((hW z hz).1.ne.symm) zw ((hW z hz).1.symm) (ew.trans uc.symm)
    · obtain ⟨x,hx,he⟩ := mem_image.mp eK
      exact good hx ((hW z hz).2 x hx) he
  obtain ⟨v,hv,va⟩ := all a
  constructor
  · refine ⟨v,fun z => ⟨fun hvz => ?_,fun he => he ▸ hv.symm⟩⟩
    by_contra ne
    have zw : z.val≠w.val := fun e => ne (Subtype.ext e.symm)
    exact properAt ((hW z z.2).1.ne.symm) zw hvz.symm ((rest z.2 zw).trans va.symm)
  · intro x hx xw y hy yw hxy
    exact properAt ((hW x hx).1.ne.symm) xw hxy ((rest hx xw).trans (rest hy yw).symm)

theorem matching (hk : 4≤k) (hG : Erdos917.IsKCritical G k) (K W : Finset V)
    (u : V) (hK : G.IsNClique (k-3) K) (hu : u∉K)
    (hW : ∀ w∈W, G.Adj u w ∧ ∀ x∈K,G.Adj x w) :
    ∃ f : W ↪ V, (∀ w z : W, G.Adj (f w) z ↔ w=z) ∧
      (3≤W.card → G.IsIndepSet (W : Set V)) := by
  classical
  have local' := private_neighbor hk hG K W u hK hu hW
  choose f hf using fun w : W => (local' w).1
  have inj : Function.Injective f := by
    intro w z e
    apply (hf w z).mp
    rw [e]
    exact (hf z z).mpr rfl
  refine ⟨⟨f,inj⟩,hf,?_⟩
  intro hsize x hx y hy _ hxy
  have more : ¬W ⊆ {x,y} := by
    intro sub
    have hle := card_le_card sub
    have hh := card_insert_le x ({y} : Finset V)
    simp only [card_singleton] at hh
    omega
  obtain ⟨w,hw,wout⟩ := Finset.not_subset.mp more
  simp only [mem_insert,mem_singleton,not_or] at wout
  exact (local' ⟨w,hw⟩).2 hx (Ne.symm wout.1) hy (Ne.symm wout.2) hxy

/-- Counting the private neighbors, the common neighbors and a set visible
from a single common neighbor gives the inequality used in Theorem 1.1. -/
theorem counting [Fintype V] (hk : 4≤k) (hG : Erdos917.IsKCritical G k)
    (K W Y : Finset V) (u : V) (hK : G.IsNClique (k-3) K) (hu : u∉K)
    (hW : ∀ w∈W, G.Adj u w ∧ ∀ x∈K,G.Adj x w) (w₀ : W)
    (hd : Disjoint W Y) (hY : ∀ y∈Y,G.Adj w₀ y) :
    2*W.card + Y.card ≤ Fintype.card V + 3 := by
  classical
  obtain ⟨f,hf,hind⟩ := matching hk hG K W u hK hu hW
  let R := univ.map f
  have hc : R.card=W.card := by simp [R]
  have hR {v : V} (hv : v∈R) : ∃ z : W, f z=v := by simpa [R] using hv
  have smallW : (R∩W).card≤2 := by
    by_cases h3 : 3≤W.card
    · have he : R∩W=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨r,s⟩ := mem_inter.mp hv
        obtain ⟨z,rfl⟩ := hR r
        have hadj := (hf z z).mpr rfl
        exact (hind h3) s z.2 hadj.ne hadj
      simp [he]
    · have hle := card_le_card (inter_subset_right (s₁:=R) (s₂:=W))
      omega
  have smallY : (R∩Y).card≤1 := by
    let : Nonempty V := ⟨u⟩
    apply card_le_one_iff_subset_singleton.mpr
    refine ⟨f w₀,?_⟩
    intro v hv
    obtain ⟨r,s⟩ := mem_inter.mp hv
    obtain ⟨z,rfl⟩ := hR r
    exact mem_singleton.mpr (congrArg f ((hf z w₀).mp (hY _ s).symm))
  have p := card_le_univ (R ∪ (W ∪ Y))
  have q := card_union_add_card_inter R (W∪Y)
  have w := card_union_of_disjoint hd
  have i : (R∩(W∪Y)).card ≤ (R∩W).card+(R∩Y).card := by
    rw [inter_union_distrib_left]
    exact card_union_le _ _
  omega

end OMA.Structural917

/-! A linear bound on the cost of eliminating almost-spanning-color cliques from a
critical graph. A coloring after one edge is deleted separates its own clique from
all the other members of an edge-disjoint clique packing. -/
-- Note: edgeless_color was removed; the proof of separator was changed to take its coloring from
-- OMA.Structural917.palette. The proof of removal was changed (the edge count of each clique is now
-- bounded via offDiag_card); both statements are unchanged.
namespace OMA.Removal917
open Finset SimpleGraph
open scoped Classical

private def edges {V : Type*} [DecidableEq V] (s : Finset V) : Finset (Sym2 V) :=
  s.offDiag.image (fun p ↦ s(p.1,p.2))

private lemma edge_mem {V : Type*} [DecidableEq V] {s : Finset V} {x y : V} :
    s(x,y) ∈ edges s ↔ x∈s ∧ y∈s ∧ x≠y := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,eq⟩ := mem_image.mp h
    obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp hab
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨ha,hb,ne⟩
    · exact ⟨hb,ha,Ne.symm ne⟩
  · rintro h
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr h,rfl⟩

private lemma separator {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {r : ℕ} (hr : 2≤r) (crit : Erdos917.IsKCritical G (r+1))
    (A : Finset (Finset V)) (cl : ∀ s∈A, G.IsNClique r s)
    (dis : (A:Set (Finset V)).PairwiseDisjoint edges) (s : A) :
    ∃ B : Finset V, ∀ t : A, (t.val ∩ B).card = if t=s then 0 else 1 := by
  classical
  have hs := cl _ s.property
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (show 1<s.val.card by rw [hs.2]; omega)
  obtain ⟨c,eq,ok,-⟩ := OMA.Structural917.palette crit (hs.1 hx hy ne)
  let cs := fun i : s.val => c i
  have sizes : Fintype.card s.val = Fintype.card (Fin r) := by simp [hs.2]
  have miss : ¬Function.Surjective cs := by
    intro sur
    have inj := (Fintype.bijective_iff_surjective_and_card ..).2 ⟨sur,sizes⟩
    exact ne (congrArg Subtype.val (inj.1 (a₁:=⟨x,hx⟩) (a₂:=⟨y,hy⟩) eq))
  unfold Function.Surjective at miss
  push Not at miss
  obtain ⟨z,no⟩ := miss
  let B := univ.filter (fun v : V => c v=z)
  have b (v:V) : v∈B ↔ c v=z := by simp [B]
  refine ⟨B,fun t => ?_⟩
  split
  · rename_i h; subst t
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact no (⟨i,(mem_inter.mp hi).1⟩ : s.val) ((b _).mp (mem_inter.mp hi).2)
  · rename_i diff
    have ht := cl _ t.property
    have ds := dis t.property s.property (fun e => diff (Subtype.ext e))
    let ct := fun i : t.val => c i
    have inj : Function.Injective ct := by
      intro i j ij
      apply Subtype.ext
      by_contra h
      have edge := edge_mem.mpr ⟨i.property,j.property,h⟩
      have exy := edge_mem.mpr ⟨hx,hy,ne⟩
      exact ok _ _ (ht.1 i.property j.property h)
        (fun e => Finset.disjoint_left.mp ds edge (e ▸ exy)) ij
    have bij : Function.Bijective ct := (Fintype.bijective_iff_injective_and_card ..).2
      ⟨inj,by simp [ht.2]⟩
    obtain ⟨i,hi⟩ := bij.2 z
    apply card_eq_one.mpr
    refine ⟨i.val,Finset.ext fun x => ?_⟩
    simp only [mem_inter,mem_singleton,b]
    constructor
    · rintro ⟨xt,xc⟩
      exact congrArg Subtype.val (inj (a₁:=⟨x,xt⟩) (a₂:=i) (xc.trans hi.symm))
    · rintro rfl; exact ⟨i.property,hi⟩

private lemma packing {V : Type*} [Fintype V] [DecidableEq V] {A : Finset (Finset V)}
    (sep : ∀ s : A, ∃ B : Finset V, ∀ t : A, (t.val ∩ B).card = if t=s then 0 else 1) :
    A.card ≤ Fintype.card V+1 := by
  classical
  let row (s:A) : Option V → ℚ := fun v => match v with
    | none => 1
    | some x => if x∈s.val then 1 else 0
  have ind : LinearIndependent ℚ row := by
    apply Fintype.linearIndependent_iff.mpr
    intro w zero i
    have atx (x : Option V) : ∑ j, w j * row j x=0 := by
      simpa [Finset.sum_apply, Pi.smul_apply,smul_eq_mul] using congrFun zero x
    have total : ∑ j, w j=0 := by simpa [row] using atx none
    obtain ⟨B,hB⟩ := sep i
    have sumrow (j:A) : ∑ x ∈ B, row j (some x) = (if j=i then 0 else 1 : ℚ) := by
      change (∑ x ∈ B, if x ∈ j.val then (1:ℚ) else 0)=_
      rw [Finset.sum_boole]
      have eq : B.filter (fun x => x∈j.val) = j.val∩B := by ext; simp [and_comm]
      rw [eq,hB]; split <;> simp
    have Bsum : ∑ j, w j*(∑ x ∈ B, row j (some x))=0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact sum_eq_zero fun x _ => atx (some x)
    simp_rw [sumrow,mul_ite,mul_zero,mul_one] at Bsum
    have restore : (∑ j : A, w j) = (∑ j : A, if j=i then 0 else w j)+w i := by
      have hi : (∑ j : A, if j=i then w j else 0) = w i := by simp
      rw [←hi,←Finset.sum_add_distrib]
      exact sum_congr rfl fun j _ => by by_cases j=i <;> simp [*]
    linarith
  simpa using ind.fintype_card_le_finrank

/-- Removing linearly many edges suffices to destroy every clique of size r in
an (r+1)-critical graph. The constant is uniform in the order. -/
theorem removal {n r : ℕ} (hr : 2≤r) (G : SimpleGraph (Fin n))
    (crit : Erdos917.IsKCritical G (r+1)) :
    ∃ E : Finset (Sym2 (Fin n)), E.card≤(n+1)*r^2 ∧ (G.deleteEdges E).CliqueFree r := by
  classical
  let Fs := (G.cliqueFinset r).powerset.filter (fun A : Finset (Finset (Fin n)) => (A:Set (Finset (Fin n))).PairwiseDisjoint edges)
  have empty : ∅∈Fs := by simp [Fs]
  obtain ⟨A,hA,best⟩ := Fs.exists_max_image Finset.card ⟨∅,empty⟩
  obtain ⟨sub,dis⟩ := mem_filter.mp hA
  have cl (s) (hs : s∈A) := mem_cliqueFinset_iff.mp (mem_powerset.mp sub hs)
  have bound := packing (separator hr crit A cl dis)
  let E := A.biUnion edges
  refine ⟨E, ?_,?_⟩
  · calc
      E.card ≤ ∑ s ∈ A, (edges s).card := card_biUnion_le
      _ ≤ ∑ _ ∈ A, r^2 := sum_le_sum fun s hs => card_image_le.trans (by
        rw [offDiag_card,(cl s hs).card_eq,sq]; exact Nat.sub_le ..)
      _ ≤ (n+1)*r^2 := by simpa using Nat.mul_le_mul_right (r^2) bound
  · intro t ht
    have survivors (s) (hs : s∈A) : Disjoint (edges t) (edges s) := by
      apply Finset.disjoint_left.mpr
      intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        intro old
        obtain ⟨uT,vT,ne⟩ := edge_mem.mp he
        exact (deleteEdges_adj.mp (ht.1 uT vT ne)).2 (mem_biUnion.mpr ⟨s,hs,old⟩)
    have non : t∉A := by
      intro htA
      obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1<t.card by rw [ht.2]; omega)
      have e := edge_mem.mpr ⟨hx,hy,ne⟩
      exact disjoint_left.mp (survivors _ htA) e e
    have larger : insert t A ∈ Fs := by
      apply mem_filter.mpr
      constructor
      · apply mem_powerset.mpr
        exact insert_subset (mem_cliqueFinset_iff.mpr (ht.mono (deleteEdges_le _))) (mem_powerset.mp sub)
      · rw [coe_insert]
        exact dis.insert_of_notMem non (fun s hs => survivors s hs)
    have final := best _ larger
    rw [card_insert_of_notMem non] at final
    omega

end OMA.Removal917

/-! Füredi's stability argument (the maximum-degree neighborhood induction),
as used in Luo–Ma–Yang, Lemma 3.1.  We retain the stronger comparison with
the complete graph on the partition actually constructed. -/
open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace OMA.Stability917

variable {V : Type*}

private def pairs (P : V → V → Prop) (S T : Finset V) : ℕ :=
  ∑ x ∈ S, ∑ y ∈ T, if P x y then 1 else 0

private lemma pairs_swap {P : V → V → Prop} (sym : ∀ x y, P x y ↔ P y x)
    (S T : Finset V) : pairs P S T = pairs P T S := by
  unfold pairs
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => if_congr (sym x y) rfl rfl

private lemma pairs_congr {P Q : V → V → Prop} {S T : Finset V}
    (h : ∀ x ∈ S, ∀ y ∈ T, P x y ↔ Q x y) : pairs P S T = pairs Q S T :=
  sum_congr rfl fun x hx => sum_congr rfl fun y hy => if_congr (h x hx y hy) rfl rfl

private lemma pairs_split (P : V → V → Prop) {A B S : Finset V}
    (dis : Disjoint A B) (cover : A ∪ B = S) :
    pairs P S S = pairs P A A + pairs P A B + pairs P B A + pairs P B B := by
  subst S
  simp only [pairs, sum_union dis, sum_add_distrib]
  omega

private lemma pair_induction (G : SimpleGraph V) (r : ℕ) (S : Finset V)
    (free : ∀ Q ⊆ S, ¬ G.IsNClique (r+1) Q) :
    ∃ c : V → ℕ, (∀ x ∈ S, c x < r) ∧
      pairs G.Adj S S + pairs (fun x y => G.Adj x y ∧ c x = c y) S S ≤
        pairs (fun x y => c x ≠ c y) S S := by
  induction r generalizing S with
  | zero =>
    have hem : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact free {a} (by simpa) (by simp)
    subst S
    exact ⟨fun _ => 0, by simp, by simp [pairs]⟩
  | succ r ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 0, by simp, by simp [pairs]⟩
    obtain ⟨v, hv, hmax⟩ := S.exists_max_image (fun x => (S.filter (G.Adj x)).card) hne
    let A := S.filter (G.Adj v)
    let B := S \ A
    have dis : Disjoint A B := disjoint_sdiff
    have cover : A ∪ B = S := union_sdiff_of_subset (filter_subset _ _)
    have hfree : ∀ Q ⊆ A, ¬G.IsNClique (r+1) Q := by
      intro Q hQ hcl
      apply free (insert v Q) (insert_subset hv (hQ.trans (filter_subset _ _)))
      exact hcl.insert fun x hx => (mem_filter.mp (hQ hx)).2
    obtain ⟨c, hc, hi⟩ := ih A hfree
    let d x := if x ∈ A then c x else r
    have da : ∀ x ∈ A, d x = c x := fun x hx => if_pos hx
    have db : ∀ x ∈ B, d x = r := fun x hx => if_neg (mem_sdiff.mp hx).2
    refine ⟨d, ?_, ?_⟩
    · intro x hx
      by_cases ha : x ∈ A
      · rw [da x ha]; exact (hc x ha).trans (Nat.lt_succ_self _)
      · simp [d, ha]
    let I x y := G.Adj x y ∧ d x = d y
    let K x y := d x ≠ d y
    have iAA : pairs I A A = pairs (fun x y => G.Adj x y ∧ c x = c y) A A :=
      pairs_congr fun x hx y hy => by simp [I, da x hx, da y hy]
    have kAA : pairs K A A = pairs (fun x y => c x ≠ c y) A A :=
      pairs_congr fun x hx y hy => by simp [K, da x hx, da y hy]
    have iAB : pairs I A B = 0 := by
      unfold pairs
      apply sum_eq_zero
      intro x hx
      apply sum_eq_zero
      intro y hy
      simp [I, da x hx, db y hy, (hc x hx).ne]
    have iBB : pairs I B B = pairs G.Adj B B :=
      pairs_congr fun x hx y hy => by simp [I, db x hx, db y hy]
    have kAB : pairs K A B = A.card * B.card := by
      calc
        _ = pairs (fun _ _ => True) A B := pairs_congr fun x hx y hy => by
          simp [K, da x hx, db y hy, (hc x hx).ne]
        _ = _ := by simp [pairs]
    have bound : pairs G.Adj B A + pairs G.Adj B B ≤ A.card * B.card := by
      calc
        _ = pairs G.Adj B S := by
          rw [← cover]
          simp only [pairs, sum_union dis, sum_add_distrib]
        _ ≤ ∑ _x ∈ B, A.card := by
          apply sum_le_sum
          intro x hx
          simpa only [A, card_filter] using hmax x (mem_sdiff.mp hx).1
        _ = _ := by simp [Nat.mul_comm]
    change pairs G.Adj S S + pairs I S S ≤ pairs K S S
    rw [pairs_split G.Adj dis cover, pairs_split I dis cover, pairs_split K dis cover,
      pairs_swap G.adj_comm A B,
      pairs_swap (P := I) (fun x y => and_congr (G.adj_comm x y) eq_comm) B A,
      pairs_swap (P := K) (fun x y => ne_comm) B A,
      iAA, iAB, iBB, kAA, kAB]
    omega

/-- The complete multipartite graph with prescribed class labels. -/
def K {r : ℕ} (c : V → Fin r) : SimpleGraph V := (⊤ : SimpleGraph (Fin r)).comap c

private lemma all_pairs [Fintype V] (G : SimpleGraph V) :
    pairs G.Adj univ univ = 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  simp only [pairs, degree, neighborFinset_eq_filter, card_filter]

/-- The number of edges plus the number internal to the chosen partition is bounded by
the number of edges of the complete multipartite graph on that same partition. -/
theorem partition {V : Type*} [Fintype V] {r : ℕ} (_hr : 0 < r)
    (G : SimpleGraph V) (free : G.CliqueFree (r+1)) :
    ∃ c : V → Fin r, G.edgeFinset.card + (G \ K c).edgeFinset.card ≤ (K c).edgeFinset.card := by
  obtain ⟨c,hc,hi⟩ := pair_induction G r univ (fun Q _ => free Q)
  let d (x : V) : Fin r := ⟨c x, hc x (mem_univ _)⟩
  have inner : pairs (fun x y => G.Adj x y ∧ c x = c y) univ univ =
      pairs (G \ K d).Adj univ univ := pairs_congr fun x _ y _ => by
    simp [K, SimpleGraph.sdiff_adj, SimpleGraph.comap_adj, SimpleGraph.top_adj, d, Fin.ext_iff]
  have outer : pairs (fun x y => c x ≠ c y) univ univ = pairs (K d).Adj univ univ :=
    pairs_congr fun x _ y _ => by simp [K, SimpleGraph.comap_adj, SimpleGraph.top_adj, d, Fin.ext_iff]
  rw [inner, outer, all_pairs, all_pairs, all_pairs] at hi
  refine ⟨d, ?_⟩
  simp only [edgeFinset, ← Set.ncard_eq_toFinset_card'] at hi ⊢
  omega

/-- Exact variance identity for the sizes of the color classes. -/
theorem variance {n r : ℕ} (hr : 0 < r) (c : Fin n → Fin r) :
    (∑ i : Fin r, (((univ.filter fun x => c x = i).card : ℝ) - n / (r:ℝ))^2) +
      2 * ((K c).edgeFinset.card : ℝ) = (1 - 1 / (r:ℝ)) * (n:ℝ)^2 := by
  let w (i : Fin r) := (univ.filter fun x => c x = i).card
  have ws : ∑ i, w i = n := by
    simpa [w] using sum_card_fiberwise_eq_card_filter univ univ c
  have eqpairs : pairs (fun x y => c x = c y) univ univ = ∑ i, (w i)^2 := by
    calc
      _ = ∑ x : Fin n, w (c x) := sum_congr rfl fun x _ => by
        simp only [w, card_filter]
        apply sum_congr rfl
        intro y _
        by_cases h : c x = c y
        · simp [h]
        · simp [h, Ne.symm h]
      _ = ∑ i : Fin r, ∑ x ∈ univ.filter (fun x => c x = i), w (c x) :=
        (sum_fiberwise univ c _).symm
      _ = _ := by
        apply sum_congr rfl
        intro i _
        calc
          _ = ∑ _x ∈ univ.filter (fun x => c x = i), w i :=
            sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
          _ = _ := by simp [w, sq]
  have total : pairs (K c).Adj univ univ + pairs (fun x y => c x = c y) univ univ = n^2 := by
    unfold pairs
    simp only [← sum_add_distrib]
    calc
      _ = ∑ _x : Fin n, ∑ _y : Fin n, (1:ℕ) := by
        apply sum_congr rfl
        intro x _
        apply sum_congr rfl
        intro y _
        by_cases h : c x = c y <;> simp [K, SimpleGraph.comap_adj, SimpleGraph.top_adj, h]
      _ = _ := by simp [sq]
  rw [eqpairs, all_pairs] at total
  have sumw : ∑ i, (w i : ℝ) = n := by exact_mod_cast ws
  have sumsq : 2 * ((K c).edgeFinset.card : ℝ) + ∑ i, (w i : ℝ)^2 = (n:ℝ)^2 := by
    exact_mod_cast total
  change (∑ i, ((w i:ℝ) - _ )^2) + _ = _
  have expnd (a b : ℝ) : (a-b)^2 = a^2 - 2*b*a + b^2 := by ring
  simp_rw [expnd]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sumw, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hr' : (r:ℝ) ≠ 0 := by positivity
  have scalar : -(2*((n:ℝ)/r))*n + (r:ℝ)*((n:ℝ)/r)^2 = -(1/(r:ℝ))*(n:ℝ)^2 := by
    field_simp
    ring
  linear_combination sumsq + scalar

private lemma compare_edges {V : Type*} [Fintype V] (G H : SimpleGraph V) :
    (H \ G).edgeFinset.card + G.edgeFinset.card = H.edgeFinset.card + (G \ H).edgeFinset.card := by
  simp only [edgeFinset_sdiff]
  have ha := card_sdiff_add_card_inter H.edgeFinset G.edgeFinset
  have hb := card_sdiff_add_card_inter G.edgeFinset H.edgeFinset
  rw [inter_comm] at hb
  omega

/-- Starting within `t` edges of the quadratic Turán bound leaves at most `2t` missing
cross-edges and at most `2t` total squared deviation from the mean class size. -/
theorem deficit {n r : ℕ} (hr : 0 < r) (G : SimpleGraph (Fin n)) (free : G.CliqueFree (r+1))
    {t : ℝ} (dense : (1 - 1/(r:ℝ))*(n:ℝ)^2/2 - t ≤ G.edgeFinset.card) :
    ∃ c : Fin n → Fin r, ((K c \ G).edgeFinset.card : ℝ) ≤ 2*t ∧
      (∑ i : Fin r, (((univ.filter fun x => c x = i).card : ℝ) - n/(r:ℝ))^2) ≤ 2*t := by
  obtain ⟨c, cmp⟩ := partition hr G free
  have swap := compare_edges G (K c)
  have hvar := variance hr c
  have hnon : 0 ≤ ∑ i : Fin r, (((univ.filter fun x => c x = i).card : ℝ) - n/(r:ℝ))^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have cr : (G.edgeFinset.card:ℝ) + (G \ K c).edgeFinset.card ≤ (K c).edgeFinset.card := by
    simp only [edgeFinset, ← Set.ncard_eq_toFinset_card'] at cmp ⊢
    exact_mod_cast cmp
  have sr : ((K c \ G).edgeFinset.card:ℝ) + G.edgeFinset.card =
      (K c).edgeFinset.card + (G \ K c).edgeFinset.card := by
    simp only [edgeFinset, ← Set.ncard_eq_toFinset_card'] at swap ⊢
    exact_mod_cast swap
  have ni : 0 ≤ ((G \ K c).edgeFinset.card:ℝ) := Nat.cast_nonneg _
  exact ⟨c, by linarith, by linarith⟩


end OMA.Stability917
end

/-! Trimming the vertices of greatest missing degree in each part, as in
Luo, Ma and Yang, *On the maximum number of edges in k-critical graphs*,
proof of Theorem 1.1. -/

namespace OMA.Trim917
open Finset

private theorem remove_largest {V : Type*} (d : V → ℕ) (b : ℕ) (S : Finset V)
    (hb : b ≤ S.card) :
    ∃ U ⊆ S, U.card+b=S.card ∧ b*U.sup d ≤ ∑ v∈S,d v := by
  classical
  induction b generalizing S with
  | zero => exact ⟨S,Subset.rfl,by simp,by simp⟩
  | succ b ih =>
    obtain ⟨v,hv,top⟩ := S.exists_max_image d (card_pos.mp (by omega))
    have he : (S.erase v).card=S.card-1 := card_erase_of_mem hv
    obtain ⟨U,sub,hc,hw⟩ := ih (S.erase v) (by omega)
    refine ⟨U,sub.trans (erase_subset _ _),by omega,?_⟩
    have e : U.sup d ≤ d v := Finset.sup_le fun x hx => top x (mem_of_mem_erase (sub hx))
    have add := sum_erase_add S d hv
    rw [Nat.succ_mul]
    omega

theorem trim {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (c : V → ι) (d : V → ℕ) (b : ℕ) (hb : ∀ i, b≤(univ.filter (fun v => c v=i)).card) :
    ∃ (U : ι → Finset V) (m : ι → ℕ),
      (∀ i, U i ⊆ univ.filter (fun v => c v=i)) ∧
      (∀ i, (U i).card+b=(univ.filter (fun v => c v=i)).card) ∧
      (∀ i v, v ∈ U i → d v ≤ m i) ∧ b*(∑ i,m i) ≤ ∑ v,d v := by
  classical
  choose U sub cnt bound using fun i => remove_largest d b _ (hb i)
  refine ⟨U,fun i => (U i).sup d,sub,cnt,fun i v hv => le_sup hv,?_⟩
  rw [mul_sum]
  exact (sum_le_sum (fun i _ => bound i)).trans_eq (sum_fiberwise univ c d)

end OMA.Trim917

/-! The integer rounding in Turán's formula is bounded uniformly in the order
when the clique size is fixed. -/
-- Note: rounding was rewritten (statement and proof): it now proves only the lower bound on
-- extremalNumber; the upper-bound conjunct was dropped. The lemma nonnegative was removed.
namespace OMA.Round917
open SimpleGraph Filter
open scoped Topology

theorem rounding (n r : ℕ) (hr : 2≤r) :
    (1-1/(r:ℝ))*(n:ℝ)^2/2-((r:ℝ)^2+1) ≤
      (extremalNumber n (completeGraph (Fin (r+1))) : ℝ) := by
  classical
  have : Nontrivial (Fin (r+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have eq : extremalNumber n (completeGraph (Fin (r+1))) = (turanGraph n r).edgeFinset.card := by
    change extremalNumber n (⊤ : SimpleGraph (Fin (r+1))) = _
    rw [extremalNumber_top,Fintype.card_fin,Nat.add_sub_cancel]
  rw [eq,card_edgeFinset_turanGraph]
  have uR : n%r≤r := (Nat.mod_lt n (by omega)).le
  have un2 : (n%r)^2≤n^2 := Nat.pow_le_pow_left (Nat.mod_le ..) _
  have natlower := Nat.lt_div_mul_add (a:=(n^2-(n%r)^2)*(r-1)) (show 0<2*r by omega)
  generalize (n^2-(n%r)^2)*(r-1)/(2*r) = m at natlower ⊢
  generalize n%r = u at *
  have castlow := (Nat.cast_lt (α:=ℝ)).mpr natlower
  push_cast [Nat.cast_sub un2,Nat.cast_sub (show 1≤r by omega)] at castlow
  have rup : (u:ℝ)^2 ≤ (r:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left uR 2
  have rp : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
  refine le_trans ?_ (Nat.cast_le.mpr (Nat.le_add_right m _))
  field_simp
  nlinarith only [castlow,mul_le_mul_of_nonneg_left rup rp.le,sq_nonneg (u:ℝ),
    mul_nonneg rp.le (sq_nonneg (r:ℝ))]

end OMA.Round917

/-! Finding the clique and the common neighbor set in a nearly complete
multipartite graph, following Luo, Ma and Yang (2023, Theorem 1.1). -/
namespace OMA.Transversal917
open Finset SimpleGraph
open scoped Classical
variable {ι V : Type} [Fintype ι] [Fintype V] [DecidableEq ι] [DecidableEq V]

noncomputable def misses (G : SimpleGraph V) (c : V → ι) (v : V) :=
  univ.filter (fun w => c w ≠ c v ∧ ¬G.Adj v w)

omit [Fintype ι] [DecidableEq V] in
private theorem fail_le (G : SimpleGraph V) (c : V → ι) {i : ι} {U : Finset V}
    (hU : ∀ u ∈ U, c u=i) {v : V} (hv : c v≠i) :
    (U.filter (fun w => ¬G.Adj v w)).card ≤ (misses G c v).card := by
  apply card_le_card
  intro w hw
  obtain ⟨hw₁,hw₂⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨mem_univ _,by rw [hU _ hw₁]; exact ⟨Ne.symm hv,hw₂⟩⟩

theorem transversal [Nonempty V] (G : SimpleGraph V) (c : V → ι)
    (U : ι → Finset V) (m : ι → ℕ)
    (fiber : ∀ i v, v ∈ U i → c v=i)
    (good : ∀ i v, v ∈ U i → (misses G c v).card ≤ m i)
    (size : ∀ i, ∑ j, m j < (U i).card) :
    ∃ x : ι → V, (∀ i, x i ∈ U i) ∧ ∀ i j, i≠j → G.Adj (x i) (x j) := by
  classical
  suffices step : ∀ S : Finset ι, ∃ x : ι → V, (∀ i ∈ S, x i ∈ U i) ∧
      ∀ i ∈ S, ∀ j ∈ S, i≠j → G.Adj (x i) (x j) by
    simpa using step univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary V,by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨x,hx,hadj⟩ := ih
    let F (j : ι) := (U i).filter fun v => ¬G.Adj (x j) v
    have bound := calc
      (S.biUnion F).card ≤ ∑ j ∈ S, (F j).card := card_biUnion_le
      _ ≤ ∑ j ∈ S, m j := sum_le_sum (fun j hj => by
        apply (fail_le G c (fiber i) ?_).trans (good j _ (hx j hj))
        rw [fiber j _ (hx j hj)]
        exact fun h => hi (h ▸ hj))
      _ ≤ ∑ j, m j := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ < (U i).card := size i
    obtain ⟨v,hv,hv'⟩ := not_subset.mp (fun sub : U i ⊆ S.biUnion F => (not_le.mpr bound) (card_le_card sub))
    have connects (j : ι) (hj : j ∈ S) : G.Adj (x j) v := by
      by_contra bad; exact hv' (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hv,bad⟩⟩)
    refine ⟨Function.update x i v,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · simpa using hv
      · simpa [Function.update_of_ne (ne_of_mem_of_not_mem h hi)] using hx j h
    · intro j hj k hk jk
      by_cases ji : j=i
      · subst j
        simpa [Function.update_of_ne jk.symm] using (connects k ((mem_insert.mp hk).resolve_left jk.symm)).symm
      · have hj' := (mem_insert.mp hj).resolve_left ji
        by_cases ki : k=i
        · subst k; simpa [Function.update_of_ne ji] using connects j hj'
        · simpa [Function.update_of_ne ji,Function.update_of_ne ki] using
            hadj j hj' k ((mem_insert.mp hk).resolve_left ki) jk

noncomputable def part (c : V → ι) (i : ι) := univ.filter fun v => c v=i

/-- A quantitative obstruction to almost complete cross-edges, retaining
the sharper contribution of the least missing degree outside the last part. -/
theorem obstruction [Nonempty V] {k : ℕ} (hk : 4≤k) (dim : Fintype.card ι=k-2)
    (G : SimpleGraph V) (crit : Erdos917.IsKCritical G k) (c : V → ι)
    (U : ι → Finset V) (m : ι → ℕ) (o q : ι) (hqo : q≠o)
    (fiber : ∀ i v, v ∈ U i → c v=i)
    (good : ∀ i v, v ∈ U i → (misses G c v).card ≤ m i)
    (size : ∀ i, (∑ j, m j)+1 < (U i).card) :
    (part c o).card ≤ 3+2*((∑ j ∈ univ.erase o,m j)+m q)+m o := by
  classical
  obtain ⟨x,hx,hcl⟩ := transversal G c U m fiber good (fun i => by have := size i; omega)
  have cx (i) := fiber i (x i) (hx i)
  have inj : Function.Injective x := by
    intro i j e; simpa only [cx] using congrArg c e
  let S := univ.erase o
  let P := part c o
  let K := S.image x
  have hK : G.IsNClique (k-3) K := by
    constructor
    · intro v hv w hw ne
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      obtain ⟨j,_,rfl⟩ := mem_image.mp hw
      exact hcl _ _ (fun e => ne (congrArg x e))
    · rw [show K=S.image x from rfl,card_image_of_injective _ inj]
      simp [S,card_erase_of_mem,dim]; omega
  let bset := ((U q).filter fun v => ¬G.Adj (x o) v) ∪ {x q}
  have blim : bset.card ≤ m o+1 := by
    apply (card_union_le ..).trans
    simpa using Nat.add_le_add_right ((fail_le G c (fiber q) (by rw [cx]; exact hqo.symm)).trans (good o _ (hx o))) 1
  have mo : m o ≤ ∑ j, m j := by exact single_le_sum (f:=m) (fun _ _ => Nat.zero_le _) (mem_univ o)
  obtain ⟨u,hu,notbad⟩ := not_subset.mp (fun sub : U q ⊆ bset => by
    have := (card_le_card sub).trans blim; have := size q; omega)
  have cu := fiber q u hu
  have ux : u ≠ x q := by intro e; exact notbad (mem_union_right _ (mem_singleton.mpr e))
  have axu : G.Adj (x o) u := by by_contra h; exact notbad (mem_union_left _ (mem_filter.mpr ⟨hu,h⟩))
  have notK : u∉K := by
    intro mem
    obtain ⟨i,_,e⟩ := mem_image.mp mem
    have eq : i=q := by simpa only [cx,cu] using congrArg c e
    exact ux (eq ▸ e.symm)
  let F (v : V) := P.filter fun w => ¬G.Adj v w
  let blocked := (S.biUnion fun j => F (x j)) ∪ F u
  let W := P \ blocked
  have pf (v) (hv : v∈P) : c v=o := (mem_filter.mp hv).2
  have bcap : blocked.card ≤ (∑ j ∈ S,m j)+m q := by
    apply (card_union_le ..).trans
    apply Nat.add_le_add ((card_biUnion_le).trans (sum_le_sum ?_))
    · exact (fail_le G c pf (cu ▸ hqo)).trans (good q u hu)
    · intro j hj
      exact (fail_le G c pf (by rw [cx]; exact ne_of_mem_erase hj)).trans (good j _ (hx j))
  have ws : P.card ≤ W.card+((∑ j ∈ S,m j)+m q) :=
    (card_le_card_sdiff_add_card (s:=P) (t:=blocked)).trans (Nat.add_le_add_left bcap _)
  have desc (w : V) : w∈W ↔ w∈P ∧ (∀ j∈S,G.Adj (x j) w) ∧ G.Adj u w := by
    simp [W,blocked,F]; tauto
  have xmem : x o∈W := (desc _).mpr ⟨mem_filter.mpr ⟨mem_univ _,cx o⟩,
    fun j hj => hcl j o (ne_of_mem_erase hj),axu.symm⟩
  let Y := (univ \ P).filter fun w => G.Adj (x o) w
  have dis : Disjoint W Y := by
    rw [Finset.disjoint_left]; intro w hw hy
    exact (mem_sdiff.mp (mem_filter.mp hy).1).2 ((desc _).mp hw).1
  have vis (y) (hy : y∈Y) : G.Adj (x o) y := (mem_filter.mp hy).2
  have core (w) (hw : w∈W) : G.Adj u w ∧ ∀ v∈K,G.Adj v w := by
    obtain ⟨_,ha,hb⟩ := (desc _).mp hw
    refine ⟨hb,?_⟩
    intro v hv; obtain ⟨j,hj,rfl⟩ := mem_image.mp hv; exact ha j hj
  have mass := OMA.Structural917.counting hk crit K W Y u hK notK core ⟨x o,xmem⟩ dis vis
  have outside : ((univ \ P).filter (fun w => ¬G.Adj (x o) w)).card ≤ m o := by
    apply (card_le_card ?_).trans (good o _ (hx o))
    intro w hw
    obtain ⟨hn,ha⟩ := mem_filter.mp hw
    have hnp := (mem_sdiff.mp hn).2
    exact mem_filter.mpr ⟨mem_univ _,by rw [cx]; exact ⟨fun e => hnp (mem_filter.mpr ⟨mem_univ _,e⟩),ha⟩⟩
  have sumo := card_filter_add_card_filter_not (s:=univ \ P) (p:=fun w => G.Adj (x o) w)
  have total := card_sdiff_add_card_eq_card (subset_univ P)
  rw [card_univ] at total
  change Y.card+_=_ at sumo
  change P.card ≤ _
  change P.card ≤ 3+2*((∑ j ∈ S,m j)+m q)+m o
  omega

end OMA.Transversal917

/-! Quantify the slack in the proof of the Luo–Ma–Yang density bound. -/
-- Note: this section's declarations parameters and impossible, and the namespace OMA.Scalar917, were
-- removed. A simplified form of the argument of impossible (deficit linear in n, no n^2/(36(r+1)^2)
-- term, and fixed parts o = 0, q = 1 instead of a largest part o and a q minimizing m) is now inside
-- OMA.Assemble917.stiebitz.

/-! Putting together the clique removal, stability and critical-graph
obstruction for Theorem 1.1 of Luo, Ma and Yang. -/
-- Note: this section no longer proves Theorem 1.1 of Luo, Ma and Yang. The declarations extremal,
-- dense_parts, upper_of_obstruction, luo_ma_yang and stiebitz_of_lmy were removed; stiebitz was rewritten
-- (proof) to show directly that, for all large n, no (r+2)-critical graph on n vertices has at least
-- ex(n, K_{r+1}) edges, and to conclude f k n < ex(n, K_{k-1}). missing_sum is unchanged.

namespace OMA.Assemble917
open SimpleGraph Finset Filter
open scoped Classical
open OMA.Transversal917 OMA.Stability917

private theorem missing_sum {n r : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin r) :
    (∑ v, (misses G c v).card) = 2*(K c \ G).edgeFinset.card := by
  have hand := (K c \ G).sum_degrees_eq_twice_card_edges
  simp only [edgeFinset,← Set.ncard_eq_toFinset_card'] at hand ⊢
  rw [← hand]
  apply sum_congr rfl
  intro v _
  unfold misses degree
  rw [neighborFinset_eq_filter]
  congr 1
  ext w
  simp only [mem_filter,mem_univ,true_and,sdiff_adj]
  change (c w ≠ c v ∧ ¬G.Adj v w) ↔ (c v ≠ c w ∧ ¬G.Adj v w)
  exact and_congr_left' ne_comm

theorem stiebitz : type_of% @Erdos917.erdos_917.variants.stiebitz_upper := by
  intro k hk
  obtain ⟨r,rfl⟩ : ∃ r, k=r+2 := ⟨k-2,by omega⟩
  have hr : 2≤r := by omega
  let A := ((r:ℝ)+1)^2+(r:ℝ)^2+2
  let E := 24*(r:ℝ)*A
  filter_upwards [eventually_ge_atTop ⌈(r:ℝ)*(8*E+8)⌉₊,eventually_ge_atTop 1] with n hn n1
  rw [show r+2-1=r+1 by omega]
  have round := OMA.Round917.rounding n r hr
  have r2 : (2:ℝ)≤r := by exact_mod_cast hr
  have rp : (0:ℝ)<r := by linarith
  have ap : 0<A := by positivity
  have ep : 0<E := by positivity
  have nx := Nat.ceil_le.mp hn
  have n1' : (1:ℝ)≤n := by exact_mod_cast n1
  have x8 : 8*E+8 ≤ (n:ℝ)/r := (le_div_iff₀ rp).mpr (by linarith)
  have half : 1/(r:ℝ) ≤ 1/2 := by gcongr
  refine Nat.lt_of_le_pred ?_ (csSup_le' ?_)
  · have : 8*(r:ℝ) ≤ n := by nlinarith
    exact Nat.cast_pos.mp (by nlinarith [mul_le_mul_of_nonneg_right half (sq_nonneg (n:ℝ))] :
      (0:ℝ) < extremalNumber n (completeGraph (Fin (r+1))))
  rintro _ ⟨G,crit,rfl⟩
  apply Nat.le_pred_of_lt
  by_contra! large
  obtain ⟨F,small,free⟩ := OMA.Removal917.removal (r:=r+1) (by omega) G crit
  let H := G.deleteEdges F
  have loss : G.edgeFinset.card ≤ H.edgeFinset.card + F.card := by
    simpa only [H,edgeFinset_deleteEdges] using
      card_le_card_sdiff_add_card (s:=G.edgeFinset) (t:=F)
  have sl : (F.card:ℝ) ≤ ((n:ℝ)+1)*((r:ℝ)+1)^2 := by exact_mod_cast small
  have ls : (G.edgeFinset.card:ℝ) ≤ H.edgeFinset.card + (F.card:ℝ) := by exact_mod_cast loss
  have lg : (extremalNumber n (completeGraph (Fin (r+1))) : ℝ) ≤ G.edgeSet.ncard := by exact_mod_cast large
  obtain ⟨c,hcross,hvar⟩ := deficit (t:=A*((n:ℝ)+1)) (by omega : 0<r) H free
    (by simp only [A,edgeFinset,← Set.ncard_eq_toFinset_card'] at ls ⊢
        linarith [mul_nonneg (sq_nonneg (r:ℝ)) (Nat.cast_nonneg (α:=ℝ) n)])
  have hm : ((∑ v, (misses G c v).card : ℕ):ℝ) ≤ 4*(A*((n:ℝ)+1)) := by
    have cardmon : ((K c \ G).edgeFinset.card:ℝ) ≤ (K c \ H).edgeFinset.card := by
      exact_mod_cast card_le_card (edgeFinset_mono (show K c \ G ≤ K c \ H from fun v w ha => ⟨ha.1,fun e => ha.2 (deleteEdges_le _ e)⟩))
    rw [missing_sum, Nat.cast_mul, Nat.cast_ofNat]
    simp only [edgeFinset,← Set.ncard_eq_toFinset_card'] at cardmon hcross ⊢
    linarith
  let B := (n:ℝ)/r/3
  have hB : B = (n:ℝ)/r/3 := rfl
  have bp : 0<B := by positivity
  have bound₁ : 4*(A*((n:ℝ)+1)) ≤ B*E := by
    have : B*E = 8*A*n := by simp only [B,E]; field_simp; ring
    linarith [mul_nonneg ap.le (sub_nonneg.mpr n1')]
  let b := ⌈B⌉₊
  have blo : B≤(b:ℝ) := Nat.le_ceil _
  have bhi : (b:ℝ)<B+1 := Nat.ceil_lt_add_one bp.le
  have lower (i : Fin r) : (n:ℝ)/r-(B+E) ≤ (part c i).card := by
    have hh : (((part c i).card:ℝ)-(n:ℝ)/r)^2 ≤ 2*(A*((n:ℝ)+1)) := (single_le_sum
      (f:=fun j => (((part c j).card:ℝ)-(n:ℝ)/r)^2) (fun j _ => sq_nonneg _) (mem_univ i)).trans hvar
    linarith [(abs_le_of_sq_le_sq' (show (((part c i).card:ℝ)-(n:ℝ)/r)^2 ≤ (B+E)^2 by
      linarith [mul_pos bp ep,sq_nonneg B,sq_nonneg E,mul_nonneg ap.le (Nat.cast_nonneg (α:=ℝ) n)])
      (by linarith)).1]
  obtain ⟨U,m,sub,cardU,good,hprod⟩ := OMA.Trim917.trim c (fun v => (misses G c v).card) b
    fun i => by exact_mod_cast (by linarith [lower i] : (b:ℝ) ≤ (part c i).card)
  have mcap : ((∑ j,m j : ℕ):ℝ) ≤ E := by
    have mul' : (b:ℝ)*((∑ j,m j : ℕ):ℝ) ≤ (∑ v,(misses G c v).card : ℕ) := by exact_mod_cast hprod
    exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right blo (Nat.cast_nonneg _)).trans
      (mul'.trans (hm.trans bound₁))) bp
  have size (i : Fin r) : (∑ j,m j)+1 < (U i).card := by
    have cu : ((U i).card:ℝ)+b=(part c i).card := by exact_mod_cast cardU i
    exact_mod_cast (by linarith [lower i] : ((∑ j,m j : ℕ):ℝ)+1 < (U i).card)
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let o : Fin r := ⟨0,by omega⟩
  let q : Fin r := ⟨1,by omega⟩
  have qo : q≠o := by simp [o,q]
  have ob := obstruction (k:=r+2) (by omega) (by simp) G crit c U m o q qo
    (fun i v hv => (mem_filter.mp (sub i hv)).2) good size
  have hq := single_le_sum (f:=m) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨qo,mem_univ q⟩)
  have sums := sum_erase_add univ m (mem_univ o)
  have ob' : ((part c o).card:ℝ) ≤ 3+4*((∑ j,m j : ℕ):ℝ) := by exact_mod_cast (show _ ≤ 3+4*∑ j,m j by omega)
  linarith [lower o]

end OMA.Assemble917


theorem OMA.solution : type_of% @Erdos917.erdos_917.variants.stiebitz_upper :=
  OMA.Assemble917.stiebitz
